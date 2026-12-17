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

#[cfg(all(test, not(workshop_p3)))]
mod tests {
    use super::*;
    use std::path::Path;

    fn read_words(dir: &Path, name: &str) -> Vec<u64> {
        let data = std::fs::read(dir.join(format!("{name}.bin"))).unwrap();
        assert_eq!(data.len() % 8, 0);
        data.chunks_exact(8)
            .map(|s| u64::from_le_bytes(s.try_into().unwrap()))
            .collect()
    }

    #[test]
    #[ignore = "requires p3_native_trace.py fixtures in P3_NATIVE_FIXTURES"]
    fn direct_payment_traces() {
        let dir = std::path::PathBuf::from(std::env::var_os("P3_NATIVE_FIXTURES").unwrap());
        let raw = std::fs::read(dir.join("plan.bin")).unwrap();
        let plan = Plan::parse(&raw).unwrap();
        assert!(Plan::parse(&raw[..raw.len() - 1]).is_err());
        let mut bad = raw.clone();
        bad[8 + 24 * 8] = 64;
        assert!(Plan::parse(&bad).is_err());
        let used = plan.used_words();
        assert_eq!(used.len(), GATES);
        assert_eq!(used.iter().filter(|&&x| x).count(), 29060);
        for (i, &live) in used[START..].iter().enumerate() {
            assert_eq!(live, i < 908 && i % 256 < 240);
        }
        assert_eq!(plan.address[ZERO], START + ZERO);
        for i in 0..44 {
            assert_eq!(plan.address[i], START + i);
        }
        for i in 0..48 {
            assert_eq!(plan.address[240 + 256 * (i / 16) + i % 16], START + 860 + i);
        }
        let mut count = 0;
        plan.forms(&[0; 44], |_, _, _, _| count += 1);
        assert_eq!(count, 3 * (25 * 1080 + 2195 + 384 + 45));
        for name in ["transfer", "partial", "withdraw"] {
            let path = dir.join(name);
            let mut words = read_words(&path, "words");
            let public = read_words(&path, "public");
            let mut trace = plan.build(&words).unwrap();
            assert_eq!(trace, read_words(&path, "trace"));
            let gates = plan.gates(&trace, &public).unwrap();
            assert_eq!(gates.as_flattened(), read_words(&path, "gates"));
            assert!(gates.iter().all(|&[a, b, c]| a & b == c));
            assert!(plan.gates(&trace, &public[1..]).is_err());
            assert!(plan.gates(&trace[..GATES - 1], &public).is_err());
            words[TRACE_WORDS - 1] ^= 1;
            assert!(plan.build(&words).is_err());
            for (j, x) in trace.iter_mut().enumerate() {
                if j >= GATES || !used[j] {
                    *x ^= (j as u64).wrapping_mul(0x9e3779b97f4a7c15) | 1;
                }
            }
            assert_eq!(plan.gates(&trace[..GATES], &public).unwrap(), gates);
            assert_eq!(plan.gates(&trace, &public).unwrap(), gates);
            let altered: Vec<_> = public.iter().map(|&x| !x).collect();
            let got = plan.gates(&trace, &altered).unwrap();
            for (i, &[a, b, c]) in got.iter().enumerate() {
                assert_eq!(
                    (a & b) ^ c,
                    if (PUBLIC..PUBLIC + 44).contains(&i) {
                        u64::MAX
                    } else {
                        0
                    }
                );
            }
            for &(here, _) in &plan.copies {
                trace[here] ^= u64::MAX;
            }
            let got = plan.gates(&trace, &public).unwrap();
            assert!(
                got[COPY..COPY + 384]
                    .iter()
                    .all(|&[a, b, c]| (a & b) ^ c == u64::MAX)
            );
            trace[START + ZERO] = 1;
            let [a, b, c] = plan.gates(&trace, &public).unwrap()[PUBLIC + 44];
            assert_ne!(a & b, c);
        }
    }
}
