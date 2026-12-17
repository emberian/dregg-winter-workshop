//! Pool5 direct Boolean R1CS compiler. The application must pin the complete
//! plan and bind its own 44 public words. No old verifier or proof is used.
//! The caller owns the private witness and must clear temporary buffers.
//! Unused witness positions are available for independent masking.
//! A wire term reads one word. Each gate checks 64 bit products in parallel.
extern crate alloc;
use self::alloc::{vec, vec::Vec};

pub const START: usize = 49152;
pub const COPY: usize = 53248;
pub const PUBLIC: usize = 53760;
pub const ZERO: usize = 859;
pub const GATES: usize = 1 << 16;
pub const WITNESS: usize = 1 << 17;
pub const TRACE_WORDS: usize = 6176;
pub const PLAN_BYTES: usize = 94966;

#[derive(Clone, Copy, Debug, Default)]
pub struct Term {
    pub word: usize,
    pub tag: u8,
    pub arg: u8,
}

impl Term {
    fn id(word: usize) -> Self {
        Self {
            word,
            tag: 0,
            arg: 0,
        }
    }
    fn rotate(word: usize, left: u8) -> Self {
        let arg = left.wrapping_neg() & 63;
        Self {
            word,
            tag: if arg == 0 { 0 } else { 5 },
            arg,
        }
    }
    pub fn eval(self, trace: &[u64]) -> u64 {
        let x = trace[self.word];
        match self.tag {
            0 => x,
            1 => x << self.arg,
            2 => x >> self.arg,
            3 => 0u64.wrapping_sub(x >> 63),
            5 => x.rotate_right(self.arg as u32),
            _ => unreachable!(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Side {
    pub constant: u64,
    pub terms: Vec<Term>,
}

pub struct Plan {
    pub rc: [u64; 24],
    pub rho: [u8; 25],
    pub address: Vec<usize>,
    pub copies: Vec<(usize, usize)>,
    pub words: Vec<[Side; 3]>,
}

// The final 16 addresses of each complete ordinary block are reserved
// for hiding. This map leaves the public prefix and zero word unchanged.
fn ordinary(i: usize) -> usize {
    let offset = if i < 768 && i % 256 >= 240 {
        860 + 16 * (i / 256) + (i % 16)
    } else {
        i
    };
    START + offset
}

struct Cursor<'a>(&'a [u8]);
impl Cursor<'_> {
    fn read<const N: usize>(&mut self) -> Result<[u8; N], &'static str> {
        let (s, rest) = self.0.split_at_checked(N).ok_or("truncated plan")?;
        self.0 = rest;
        Ok(s.try_into().unwrap())
    }
    fn word(&mut self) -> Result<usize, &'static str> {
        let x = u16::from_le_bytes(self.read()?) as usize;
        if x >= START + 908 || (x >= START && x % 256 >= 240) {
            return Err("address outside program");
        }
        Ok(x)
    }
    fn side(&mut self) -> Result<Side, &'static str> {
        let constant = u64::from_le_bytes(self.read()?);
        let [n] = self.read()?;
        if n > 5 {
            return Err("noncanonical fan-in");
        }
        let mut terms = Vec::with_capacity(n as usize);
        for _ in 0..n {
            let word = self.word()?;
            let [tag, arg] = self.read()?;
            match (tag, arg) {
                (0, 0) | (1 | 2 | 5, 1..=63) | (3, 63) => (),
                _ => return Err("invalid bit map"),
            }
            terms.push(Term { word, tag, arg })
        }
        Ok(Side { constant, terms })
    }
}

fn first(port: usize) -> usize {
    if port < 42 { 0 } else { 12 }
}

impl Plan {
    pub fn parse(bytes: &[u8]) -> Result<Self, &'static str> {
        let mut c = Cursor(bytes);
        if bytes.len() != PLAN_BYTES || &c.read::<8>()? != b"DRGBOOL1" {
            return Err("wrong plan");
        }
        let mut rc = [0; 24];
        for x in &mut rc {
            *x = u64::from_le_bytes(c.read()?);
        }
        let rho = c.read::<25>()?;
        if rho.iter().any(|&x| x >= 64) {
            return Err("rotation outside lane");
        }
        let mut address = Vec::with_capacity(TRACE_WORDS);
        for i in 0..TRACE_WORDS {
            let a = c.word()?;
            if (i <= ZERO && a != ordinary(i)) || (i > ZERO && a >= START) {
                return Err("invalid source address");
            }
            address.push(a);
        }
        let mut copies = Vec::with_capacity(384);
        for _ in 0..384 {
            copies.push((c.word()?, c.word()?));
        }
        let mut words = Vec::with_capacity(2195);
        for _ in 0..2195 {
            words.push([c.side()?, c.side()?, c.side()?]);
        }
        if !c.0.is_empty() {
            return Err("trailing plan bytes");
        }
        Ok(Self {
            rc,
            rho,
            address,
            copies,
            words,
        })
    }

    // Inverse pi chooses source lane i. Theta includes five lanes in
    // each adjacent column, rotating the second column by an extra bit.
    pub(crate) fn b_terms(rho: &[u8; 25], pos: usize, j: usize) -> [Term; 11] {
        let x = (j % 5 + 3 * (j / 5)) % 5;
        let i = x + 5 * (j % 5);
        let r = rho[i];
        core::array::from_fn(|k| match k {
            0 => Term::rotate(pos + i, r),
            1..=5 => Term::rotate(pos + (x + 4) % 5 + 5 * (k - 1), r),
            _ => Term::rotate(pos + (x + 1) % 5 + 5 * (k - 6), r + 1),
        })
    }

    /// Logical witness words addressed anywhere in the three forms.
    /// Unmarked entries may be independently randomized after build.
    pub fn used_words(&self) -> Vec<bool> {
        let mut used = vec![false; GATES];
        self.forms(&[0; 44], |_, _, _, terms| {
            for t in terms {
                used[t.word] = true;
            }
        });
        used
    }

    pub fn build(&self, words: &[u64]) -> Result<Vec<u64>, &'static str> {
        if words.len() != TRACE_WORDS {
            return Err("word count");
        }
        let mut trace = vec![0; WITNESS];
        for (&at, &x) in self.address.iter().zip(words) {
            trace[at] = x
        }
        for &(here, source) in &self.copies {
            trace[here] = trace[source]
        }
        for p in 0..48 {
            for t in first(p)..24 {
                let pos = 1024 * p + 32 * t;
                let b: [u64; 25] = core::array::from_fn(|j| {
                    Self::b_terms(&self.rho, pos, j)
                        .iter()
                        .fold(0, |v, k| v ^ k.eval(&trace))
                });
                for j in 0..25 {
                    let q = 5 * (j / 5);
                    let mut x = b[j] ^ (!b[q + (j + 1) % 5] & b[q + (j + 2) % 5]);
                    if j == 0 {
                        x ^= self.rc[t]
                    }
                    let idx = pos + 32 + j;
                    if (t + 1) % 6 == 0 && trace[idx] != x {
                        return Err("checkpoint mismatch");
                    }
                    trace[idx] = x;
                }
            }
        }
        Ok(trace)
    }

    /// Visit the three affine forms A,B,C for each active gate word.
    /// Padded gates have all-zero forms and are not visited.
    pub fn forms(&self, public: &[u64], mut emit: impl FnMut(usize, usize, u64, &[Term])) {
        assert_eq!(public.len(), 44);
        for p in 0..48 {
            for t in first(p)..24 {
                let pos = 1024 * p + 32 * t;
                let b: [_; 25] = core::array::from_fn(|j| Self::b_terms(&self.rho, pos, j));
                for j in 0..25 {
                    let q = 5 * (j / 5);
                    emit(pos + j, 0, u64::MAX, &b[q + (j + 1) % 5]);
                    emit(pos + j, 1, 0, &b[q + (j + 2) % 5]);
                    let mut c = [Term::id(pos + 32 + j); 12];
                    c[..11].copy_from_slice(&b[j]);
                    emit(pos + j, 2, if j == 0 { self.rc[t] } else { 0 }, &c);
                }
            }
        }
        for (i, row) in self.words.iter().enumerate() {
            for (side, s) in row.iter().enumerate() {
                emit(START + i, side, s.constant, &s.terms)
            }
        }
        for (i, &(here, source)) in self.copies.iter().enumerate() {
            emit(COPY + i, 0, u64::MAX, &[]);
            emit(COPY + i, 1, 0, &[Term::id(here)]);
            emit(COPY + i, 2, 0, &[Term::id(source)]);
        }
        for i in 0..45 {
            emit(PUBLIC + i, 0, u64::MAX, &[]);
            emit(
                PUBLIC + i,
                1,
                0,
                &[Term::id(START + if i == 44 { ZERO } else { i })],
            );
            emit(PUBLIC + i, 2, public.get(i).copied().unwrap_or(0), &[]);
        }
    }

    pub fn gates(&self, trace: &[u64], public: &[u64]) -> Result<Vec<[u64; 3]>, &'static str> {
        if !matches!(trace.len(), GATES | WITNESS) || public.len() != 44 {
            return Err("invalid shape");
        }
        let mut table = vec![[0; 3]; GATES];
        self.forms(public, |i, s, k, v| {
            table[i][s] = v.iter().fold(k, |v, t| v ^ t.eval(trace));
        });
        Ok(table)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use p3_keccak::Keccak256Hash;
    use p3_symmetric::CryptographicHasher;

    /// `P3S03Forms.lean` serializes every side of every nonzero gate of the
    /// Lean graph and pins the digest. The expansion here must be the same
    /// forms in the same order: `u32 gate, u8 side, u64 constant, u8 count`,
    /// then `u32 word, u8 tag, u8 arg` per term, for the statement 1..=44.
    #[test]
    fn forms_are_the_lean_gates() {
        let plan = Plan::parse(include_bytes!(
            "../../../lean/Dreggference/Evm/P3S03Graph.bin"
        ))
        .unwrap();
        let public: Vec<u64> = (1..=44).collect();
        let mut bytes = Vec::new();
        let mut count = 0;
        plan.forms(&public, |gate, side, constant, terms| {
            count += 1;
            bytes.extend((gate as u32).to_le_bytes());
            bytes.push(side as u8);
            bytes.extend(constant.to_le_bytes());
            bytes.push(terms.len() as u8);
            for t in terms {
                bytes.extend((t.word as u32).to_le_bytes());
                bytes.extend([t.tag, t.arg]);
            }
        });
        assert_eq!(count, 3 * (25 * 1080 + 2195 + 384 + 45));
        let digest: [u8; 32] = Keccak256Hash.hash_slice(&bytes);
        assert_eq!(
            digest,
            *include_bytes!("../../../lean/Dreggference/Evm/P3S03Forms.keccak")
        );

        // One changed rotation, constant or word moves the digest.
        let at = bytes.len() / 2;
        bytes[at] ^= 1;
        let other: [u8; 32] = Keccak256Hash.hash_slice(&bytes);
        assert_ne!(other, digest);
    }
}
