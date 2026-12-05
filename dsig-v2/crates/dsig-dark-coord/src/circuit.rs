//! Word-parallel XOR circuits. A nonlinear replicated-sharing gate sends one
//! refreshed word per party to its neighbour. shl, shr and public masks are linear.
use dsig_field::rng::XofRng;
use std::array;

pub(crate) trait Bits: Copy + Default {
    fn public(x: u64) -> Self;
    fn xor(self, rhs: Self) -> Self;
    fn mask(self, mask: u64) -> Self;
    fn shl(self, n: u32) -> Self;
    fn shr(self, n: u32) -> Self;
    #[cfg(test)]
    fn rol(self, n: u32) -> Self;
}
impl Bits for u64 {
    fn public(x: u64) -> Self {
        x
    }
    fn xor(self, rhs: Self) -> Self {
        self ^ rhs
    }
    fn mask(self, mask: u64) -> Self {
        self & mask
    }
    fn shl(self, n: u32) -> Self {
        self << n
    }
    fn shr(self, n: u32) -> Self {
        self >> n
    }
    #[cfg(test)]
    fn rol(self, n: u32) -> Self {
        self.rotate_left(n)
    }
}

#[derive(Clone, Copy, Default)]
pub(crate) struct Shares<W>(pub [W; 3]);
impl<W: Bits> Bits for Shares<W> {
    fn public(x: u64) -> Self {
        Self([W::public(x), W::default(), W::default()])
    }
    fn xor(self, rhs: Self) -> Self {
        Self(array::from_fn(|i| self.0[i].xor(rhs.0[i])))
    }
    fn mask(self, m: u64) -> Self {
        Self(self.0.map(|w| w.mask(m)))
    }
    fn shl(self, n: u32) -> Self {
        Self(self.0.map(|w| w.shl(n)))
    }
    fn shr(self, n: u32) -> Self {
        Self(self.0.map(|w| w.shr(n)))
    }
    #[cfg(test)]
    fn rol(self, n: u32) -> Self {
        Self(self.0.map(|w| w.rol(n)))
    }
}
pub(crate) trait Circuit {
    type W: Bits;
    fn and(&mut self, a: Self::W, b: Self::W) -> Self::W;
    fn or(&mut self, a: Self::W, b: Self::W) -> Self::W {
        self.and(a, b).xor(a).xor(b)
    }
    fn select(&mut self, bit: Self::W, yes: Self::W, no: Self::W) -> Self::W {
        let mut mask = bit.mask(1);
        for shift in [1, 2, 4, 8, 16, 32] {
            mask = mask.xor(mask.shl(shift));
        }
        no.xor(self.and(mask, yes.xor(no)))
    }
    /// Parallel prefix carry recurrence. The generate and propagate terms are disjoint.
    fn add(&mut self, a: Self::W, b: Self::W) -> Self::W {
        let mut g = self.and(a, b);
        let initial = a.xor(b);
        let mut p = initial;
        for shift in [1, 2, 4, 8, 16, 32] {
            g = g.xor(self.and(p, g.shl(shift)));
            if shift < 32 {
                p = self.and(p, p.shl(shift));
            }
        }
        initial.xor(g.shl(1))
    }
    fn sub(&mut self, a: Self::W, b: Self::W) -> Self::W {
        // a - b = !(!a + b)
        self.add(a.xor(Self::W::public(u64::MAX)), b)
            .xor(Self::W::public(u64::MAX))
    }
    fn lt(&mut self, a: Self::W, b: Self::W) -> Self::W {
        let diff = self.sub(a, b);
        // Borrow at the most significant bit, including unlike sign bits.
        let adjusted = self.and(a.xor(b), a.xor(diff));
        diff.xor(adjusted).xor(a.xor(b)).shr(63)
    }
    fn eq(&mut self, a: Self::W, b: Self::W) -> Self::W {
        let mut w = a.xor(b);
        for s in [32, 16, 8, 4, 2, 1] {
            w = self.or(w, w.shr(s));
        }
        w.mask(1).xor(Self::W::public(1))
    }
    fn min(&mut self, a: Self::W, b: Self::W) -> Self::W {
        let lt = self.lt(a, b);
        self.select(lt, a, b)
    }
}

pub(crate) struct Clear;
impl Circuit for Clear {
    type W = u64;
    fn and(&mut self, a: u64, b: u64) -> u64 {
        a & b
    }
}

/// A pairwise random tape: AES-128 in counter mode under a key derived from a 32-byte seed by
/// BLAKE3, read in 8 KiB blocks. The tapes draw most of the evaluation's randomness (three
/// words per `AND`, and the triples of the active verification), so they use the hardware block
/// cipher rather than a software sponge.
pub(crate) struct RandTape {
    cipher: aes::Aes128,
    counter: u64,
    block: [u8; 8192],
    used: usize,
}
impl RandTape {
    pub fn from_seed(seed: [u8; 32]) -> Self {
        use aes::cipher::KeyInit;
        let key = blake3::derive_key("dsig-dark-coord replicated tape v1", &seed);
        let mut k = [0u8; 16];
        k.copy_from_slice(&key[..16]);
        Self { cipher: aes::Aes128::new(&k.into()), counter: 0, block: [0; 8192], used: 8192 }
    }
    pub fn next_u64(&mut self) -> u64 {
        if self.used == self.block.len() {
            use aes::cipher::{BlockEncrypt, generic_array::GenericArray};
            let mut blocks = [GenericArray::from([0u8; 16]); 512];
            for b in &mut blocks {
                b[..8].copy_from_slice(&self.counter.to_le_bytes());
                self.counter += 1;
            }
            self.cipher.encrypt_blocks(&mut blocks);
            for (dst, b) in self.block.chunks_exact_mut(16).zip(&blocks) {
                dst.copy_from_slice(b);
            }
            self.used = 0;
        }
        let w = u64::from_le_bytes(self.block[self.used..self.used + 8].try_into().expect("8 bytes"));
        self.used += 8;
        w
    }
    /// Uniform in `Fp`, by rejection on 61-bit words.
    pub fn fp(&mut self) -> dsig_field::Fp {
        loop {
            let v = self.next_u64() & ((1 << 61) - 1);
            if let Some(x) = dsig_field::Fp::from_canonical(v) {
                return x;
            }
        }
    }
    pub fn ext5(&mut self) -> dsig_field::Ext5 {
        dsig_field::Ext5([(); 5].map(|_| self.fp()))
    }
}

/// Each party owns two adjacent components. The runner multiplexes the three
/// roles in one address space. Each edge has a distinct private random tape.
pub(crate) struct Replicated {
    pub tapes: [RandTape; 3],
    pub gates: u64,
    /// Per simulated party `i`: the chain over the components it received, and the chain over
    /// its own component `i`, as [`crate::committee::Physical::complete`] keeps them.
    pub views: [(crate::committee::Chain, crate::committee::Chain); 3],
    /// Completions so far, the index [`Deviation::Open`] counts in.
    pub opens: u64,
    #[cfg(test)]
    pub deviation: Option<Deviation>,
}
/// One deviating message of party `party` in the simulation: its message in the `index`-th
/// word `AND`, `Fp` product or completed opening is XORed with (or, for `Fp`, offset by) `delta`.
#[cfg(test)]
#[derive(Clone, Copy, Debug)]
pub(crate) enum Deviation {
    And { index: u64, party: usize, delta: u64 },
    /// The same deviation in every word `AND` from number `from` on.
    AndFrom { from: u64, party: usize, delta: u64 },
    Fp { index: u64, party: usize, delta: u64 },
    /// The `index`-th multiplication of either kind.
    Mul { index: u64, party: usize, delta: u64 },
    Open { index: u64, party: usize, delta: u64 },
}
impl Replicated {
    pub fn new(rng: &mut XofRng) -> Self {
        Self {
            tapes: array::from_fn(|_| {
                let mut seed = [0; 32];
                rng.fill(&mut seed);
                RandTape::from_seed(seed)
            }),
            gates: 0,
            views: array::from_fn(|_| Default::default()),
            opens: 0,
            #[cfg(test)]
            deviation: None,
        }
    }
    pub fn random(&mut self) -> Shares<u64> {
        Shares(array::from_fn(|i| self.tapes[i].next_u64()))
    }
}
impl Circuit for Replicated {
    type W = Shares<u64>;
    fn and(&mut self, a: Self::W, b: Self::W) -> Self::W {
        let index = self.gates;
        self.gates += 1;
        let r = self.random().0;
        #[allow(unused_mut)]
        let mut z = Shares(array::from_fn(|i| {
            let j = (i + 1) % 3;
            (a.0[i] & (b.0[i] ^ b.0[j])) ^ (a.0[j] & b.0[i]) ^ r[i] ^ r[j]
        }));
        #[cfg(test)]
        match self.deviation {
            Some(Deviation::And { index: k, party, delta } | Deviation::Mul { index: k, party, delta })
                if k == index =>
            {
                z.0[party] ^= delta
            }
            Some(Deviation::AndFrom { from, party, delta }) if index >= from => z.0[party] ^= delta,
            _ => {}
        }
        let _ = index;
        z
    }
}
#[cfg(test)]
pub(crate) fn open(w: Shares<u64>) -> u64 {
    w.0[0] ^ w.0[1] ^ w.0[2]
}
pub(crate) fn share_word(x: u64, rng: &mut XofRng) -> Shares<u64> {
    let a = rng.next_u64();
    let b = rng.next_u64();
    Shares([a, b, x ^ a ^ b])
}

/// Domain-separated fixed word encoding, one rate block, 400 output bits.
#[cfg(test)]
pub(crate) fn seal<C: Circuit>(c: &mut C, words: &[C::W]) -> [C::W; 7] {
    use dsig_field::keccak::{PI_SRC, RC, RHO};
    assert!(words.len() < 17);
    let mut a = [C::W::default(); 25];
    a[..words.len()].copy_from_slice(words);
    a[words.len()] = C::W::public(0x1a);
    a[16] = a[16].xor(C::W::public(1 << 63));
    for &rc in &RC[12..] {
        let cols: [C::W; 5] = array::from_fn(|i| (1..5).fold(a[i], |v, k| v.xor(a[i + 5 * k])));
        for i in 0..25 {
            a[i] = a[i].xor(cols[(i + 4) % 5]).xor(cols[(i + 1) % 5].rol(1));
        }
        let b: [C::W; 25] = array::from_fn(|i| a[PI_SRC[i]].rol(RHO[PI_SRC[i]]));
        for i in 0..25 {
            let row = i / 5 * 5;
            a[i] = b[i].xor(c.and(
                b[row + (i + 1) % 5].xor(C::W::public(u64::MAX)),
                b[row + (i + 2) % 5],
            ));
        }
        a[0] = a[0].xor(C::W::public(rc));
    }
    array::from_fn(|i| if i == 6 { a[i].mask(0xffff) } else { a[i] })
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::keccak::hash_leaf;
    #[test]
    fn full_width_unsigned_arithmetic_and_digest() {
        let mut rng = XofRng::from_seed([31; 32]);
        for _ in 0..32 {
            let mut c = Replicated::new(&mut rng);
            let a = rng.next_u64();
            let b = rng.next_u64();
            let x = share_word(a, &mut rng);
            let y = share_word(b, &mut rng);
            assert_eq!(open(c.lt(x, y)), u64::from(a < b));
            assert_eq!(open(c.add(x, y)), a.wrapping_add(b));
            assert_eq!(open(c.sub(x, y)), a.wrapping_sub(b));
            let hash = seal(&mut c, &[x, y]).map(open);
            let got: Vec<_> = hash.into_iter().flat_map(u64::to_le_bytes).collect();
            assert_eq!(
                got[..50],
                hash_leaf(&[a.to_le_bytes(), b.to_le_bytes()].concat())
            );
        }
    }
}
