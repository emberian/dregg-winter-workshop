//! FIPS 205's address and tweakable hashes on Keccak-256, plus a permutation recorder.

use dsig_field::keccak::{RATE, State, keccak_f};

use super::{DIGEST_CALLS, Digest, Message, N, SEED_TAG, SecretKey};

/// Bytes of an address, and of the prefix `PK.seed | ADRS` before every tweakable payload.
pub const ADRS_LEN: usize = 32;
pub const PREFIX_LEN: usize = N + ADRS_LEN;

pub const WOTS_HASH: u32 = 0;
pub const WOTS_PK: u32 = 1;
pub const TREE: u32 = 2;
pub const FORS_TREE: u32 = 3;
pub const FORS_ROOTS: u32 = 4;
pub const WOTS_PRF: u32 = 5;
pub const FORS_PRF: u32 = 6;
pub const WOTS_ENC: u32 = 7;

/// `ADRS`: layer (bytes 0..4), tree (4..16, the low 8 bytes used), type (16..20), then three
/// type-specific big-endian words (key pair; chain or tree height; hash or tree index).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Adrs([u8; ADRS_LEN]);

impl Adrs {
    pub fn new(layer: u32, tree: u64) -> Self {
        let mut out = [0; ADRS_LEN];
        out[..4].copy_from_slice(&layer.to_be_bytes());
        out[8..16].copy_from_slice(&tree.to_be_bytes());
        Self(out)
    }

    fn word(mut self, at: usize, value: u32) -> Self {
        self.0[at..at + 4].copy_from_slice(&value.to_be_bytes());
        self
    }

    /// `setTypeAndClear`.
    pub fn with_type(mut self, t: u32) -> Self {
        self.0[20..].fill(0);
        self.word(16, t)
    }
    pub fn with_key_pair(self, i: u32) -> Self {
        self.word(20, i)
    }
    pub fn with_chain(self, i: u32) -> Self {
        self.word(24, i)
    }
    pub fn with_tree_height(self, z: u32) -> Self {
        self.word(24, z)
    }
    pub fn with_hash(self, j: u32) -> Self {
        self.word(28, j)
    }
    pub fn with_tree_index(self, j: u32) -> Self {
        self.word(28, j)
    }
    pub fn as_bytes(&self) -> &[u8; ADRS_LEN] {
        &self.0
    }
}

/// Where the permutation inputs of a computation go: nowhere, or a list.
pub trait KeccakTrace {
    fn record(&mut self, state: &State);
}

impl KeccakTrace for () {
    #[inline(always)]
    fn record(&mut self, _: &State) {}
}

impl KeccakTrace for Vec<State> {
    fn record(&mut self, state: &State) {
        self.push(*state);
    }
}

/// Keccak-256 whose every `Keccak-f` input state is reported to a [`KeccakTrace`].
#[derive(Clone, Default)]
pub struct Hasher {
    state: State,
    pos: usize,
}

impl Hasher {
    pub const fn new() -> Self {
        Self { state: [0; 25], pos: 0 }
    }

    #[inline(always)]
    fn xor_byte(&mut self, i: usize, b: u8) {
        self.state[i / 8] ^= (b as u64) << (8 * (i % 8));
    }

    fn permute(&mut self, trace: &mut impl KeccakTrace) {
        trace.record(&self.state);
        keccak_f(&mut self.state);
    }

    pub fn update(&mut self, data: &[u8], trace: &mut impl KeccakTrace) -> &mut Self {
        for &b in data {
            self.xor_byte(self.pos, b);
            self.pos += 1;
            if self.pos == RATE {
                self.permute(trace);
                self.pos = 0;
            }
        }
        self
    }

    pub fn finalize(&self, trace: &mut impl KeccakTrace) -> [u8; 32] {
        let mut s = self.clone();
        s.xor_byte(s.pos, 0x01);
        s.xor_byte(RATE - 1, 0x80);
        s.permute(trace);
        let mut out = [0; 32];
        for (k, o) in out.iter_mut().enumerate() {
            *o = (s.state[k / 8] >> (8 * (k % 8))) as u8;
        }
        out
    }
}

pub fn truncate(full: [u8; 32]) -> Digest {
    full[..N].try_into().unwrap()
}

/// A hasher that has absorbed `PK.seed | ADRS`.
pub fn hasher(pk_seed: &Digest, adrs: &Adrs, t: &mut impl KeccakTrace) -> Hasher {
    let mut h = Hasher::new();
    h.update(pk_seed, t).update(adrs.as_bytes(), t);
    h
}

/// `F`, `H`, `T_l`: `Trunc_n(Keccak256(PK.seed | ADRS | M))`.
pub fn th(pk_seed: &Digest, adrs: &Adrs, m: &[u8], t: &mut impl KeccakTrace) -> Digest {
    let mut h = hasher(pk_seed, adrs, t);
    h.update(m, t);
    truncate(h.finalize(t))
}

/// [`th`] over concatenated digests.
pub fn th_digests(pk_seed: &Digest, adrs: &Adrs, values: &[Digest], t: &mut impl KeccakTrace) -> Digest {
    th(pk_seed, adrs, values.as_flattened(), t)
}

/// `PRF(PK.seed, SK.seed, ADRS)`.
pub fn prf(pk_seed: &Digest, sk_seed: &SecretKey, adrs: &Adrs) -> Digest {
    th(pk_seed, adrs, sk_seed, &mut ())
}

const FRAMED_LEN: usize = 2 + SEED_TAG.len() + 32;

/// `M' = 0x00 | len(ctx) | ctx | M` (pure SLH-DSA framing, context = [`SEED_TAG`]).
pub fn framed(m: &Message) -> [u8; FRAMED_LEN] {
    let mut out = [0; FRAMED_LEN];
    out[1] = SEED_TAG.len() as u8;
    out[2..2 + SEED_TAG.len()].copy_from_slice(SEED_TAG);
    out[2 + SEED_TAG.len()..].copy_from_slice(m);
    out
}

/// `PRF_msg(SK.prf, opt_rand, M') = Trunc_n(Keccak256(SK.prf | opt_rand | M'))`.
pub fn prf_msg(sk_prf: &[u8; 32], opt_rand: &Digest, m: &Message) -> Digest {
    let t = &mut ();
    let mut h = Hasher::new();
    h.update(sk_prf, t).update(opt_rand, t).update(&framed(m), t);
    truncate(h.finalize(t))
}

/// `H_msg` in counter mode: `Keccak256(R | PK.seed | PK.root | M | BE32(i))` for each call.
pub fn h_msg(
    r: &Digest,
    pk_seed: &Digest,
    pk_root: &Digest,
    m: &Message,
    t: &mut impl KeccakTrace,
) -> [u8; 32 * DIGEST_CALLS] {
    let mut z = Hasher::new();
    z.update(r, t).update(pk_seed, t).update(pk_root, t).update(m, t);
    let mut out = [0; 32 * DIGEST_CALLS];
    for (i, call) in out.chunks_exact_mut(32).enumerate() {
        let mut h = z.clone();
        h.update(&(i as u32).to_be_bytes(), t);
        call.copy_from_slice(&h.finalize(t));
    }
    out
}

/// The root a leaf at index `e` and its authentication path reach; `node(z, j, children)`
/// hashes node `j` at height `z`.
pub fn path_fold(leaf: Digest, e: usize, path: &[Digest], mut node: impl FnMut(usize, usize, &[Digest; 2]) -> Digest) -> Digest {
    path.iter().enumerate().fold(leaf, |cur, (z, &sib)| {
        let children = if (e >> z) & 1 == 0 { [cur, sib] } else { [sib, cur] };
        node(z + 1, e >> (z + 1), &children)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn address_layout() {
        let adrs = Adrs::new(2, 0x0102_0304_0506)
            .with_type(FORS_TREE)
            .with_key_pair(0x0708_090a)
            .with_tree_height(0x0b0c_0d0e)
            .with_tree_index(0x0f10_1112);
        let expect: Vec<u8> = [[0, 0, 0, 2], [0; 4], [0, 0, 1, 2], [3, 4, 5, 6], [0, 0, 0, 3], [7, 8, 9, 10], [11, 12, 13, 14], [15, 16, 17, 18]].concat();
        assert_eq!(adrs.as_bytes()[..], expect[..]);
        assert_eq!(adrs.with_type(WOTS_PK).as_bytes()[20..], [0; 12]);
    }

    #[test]
    fn traced_hasher_is_keccak256() {
        let data: Vec<u8> = (0..300u32).map(|i| i as u8).collect();
        let mut trace = Vec::new();
        let mut h = Hasher::new();
        h.update(&data, &mut trace);
        assert_eq!(h.finalize(&mut trace), dsig_field::keccak::keccak256(&data));
        assert_eq!(trace.len(), dsig_field::keccak::permutations(300));
    }
}
