// SPDX-License-Identifier: AGPL-3.0-or-later
//! `F_p`, `p = 15 * 2^27 + 1`, and `E = F_p[X]/(X^6 - 31)`, as `SolanaLift.LastProof.Field` has them.

pub const P: u32 = 2_013_265_921;
const P64: u64 = P as u64;

#[inline(always)]
pub fn add(a: u32, b: u32) -> u32 {
    let s = a + b;
    if s >= P { s - P } else { s }
}
#[inline(always)]
pub fn sub(a: u32, b: u32) -> u32 {
    if a >= b { a - b } else { a + P - b }
}
#[inline(always)]
pub fn mul(a: u32, b: u32) -> u32 {
    (a as u64 * b as u64 % P64) as u32
}
pub fn pow(mut b: u32, mut e: u64) -> u32 {
    let mut r = 1;
    while e > 0 {
        if e & 1 == 1 {
            r = mul(r, b);
        }
        b = mul(b, b);
        e >>= 1;
    }
    r
}
pub fn inverse(a: u32) -> u32 {
    pow(a, P64 - 2)
}
/// The root of unity of order `2^i` the verifier's table has.
pub fn root(i: usize) -> u32 {
    pow(pow(31, 15), 1 << (27 - i))
}

/// A fixed factor with `⌊w 2^32 / p⌋`, for a product by two multiplications and no division.
#[derive(Clone, Copy)]
pub struct Fixed(u32, u32);

impl Fixed {
    pub fn new(w: u32) -> Fixed {
        Fixed(w, (((w as u64) << 32) / P64) as u32)
    }
    /// `a w`, for any word `a`.
    #[inline(always)]
    pub fn times(self, a: u32) -> u32 {
        let q = ((a as u64 * self.1 as u64) >> 32) as u32;
        let r = a.wrapping_mul(self.0).wrapping_sub(q.wrapping_mul(P));
        if r >= P { r - P } else { r }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct E(pub [u32; 6]);

impl E {
    pub const ZERO: E = E([0; 6]);
    pub const ONE: E = E([1, 0, 0, 0, 0, 0]);
    pub fn base(a: u32) -> E {
        E([a, 0, 0, 0, 0, 0])
    }
    #[inline(always)]
    pub fn scale(self, a: u32) -> E {
        E(self.0.map(|x| mul(x, a)))
    }
    pub fn bytes(self) -> [u8; 24] {
        let mut out = [0; 24];
        for (o, x) in out.chunks_exact_mut(4).zip(self.0) {
            o.copy_from_slice(&x.to_le_bytes());
        }
        out
    }
}
impl std::ops::Add for E {
    type Output = E;
    #[inline(always)]
    fn add(self, o: E) -> E {
        E(std::array::from_fn(|i| add(self.0[i], o.0[i])))
    }
}
impl std::ops::Sub for E {
    type Output = E;
    #[inline(always)]
    fn sub(self, o: E) -> E {
        E(std::array::from_fn(|i| sub(self.0[i], o.0[i])))
    }
}
impl std::ops::Mul for E {
    type Output = E;
    #[inline(always)]
    fn mul(self, o: E) -> E {
        // A product is below 2^61.82: four fit a word.
        let (a, b) = (self.0.map(u64::from), o.0.map(u64::from));
        let mut out = [0u32; 6];
        for (k, o) in out.iter_mut().enumerate() {
            let (mut low, mut high) = (0u64, 0u64);
            for i in 0..=k {
                low += a[i] * b[k - i];
                if i == 3 {
                    low %= P64;
                }
            }
            for i in k + 1..6 {
                high += a[i] * b[k + 6 - i];
                if i == k + 4 {
                    high %= P64;
                }
            }
            *o = ((low % P64 + 31 * (high % P64)) % P64) as u32;
        }
        E(out)
    }
}
impl std::iter::Sum for E {
    fn sum<I: Iterator<Item = E>>(it: I) -> E {
        it.fold(E::ZERO, |a, b| a + b)
    }
}

/// A sum of elements each times a small number, kept unreduced: fewer than `2^64 / (p s)` terms of factor up to `s`.
#[derive(Clone, Copy, Default)]
pub struct Sum6(pub [u64; 6]);

impl Sum6 {
    #[inline(always)]
    pub fn add(&mut self, e: &E, by: u64) {
        for l in 0..6 {
            self.0[l] += e.0[l] as u64 * by;
        }
    }
    #[inline(always)]
    pub fn join(&mut self, o: &Sum6) {
        for l in 0..6 {
            self.0[l] += o.0[l];
        }
    }
    #[inline(always)]
    pub fn value(&self) -> E {
        E(self.0.map(|x| (x % P64) as u32))
    }
}

/// `2^log` values of a polynomial from its coefficients, on a subgroup or one of its cosets.
pub struct Transform {
    log: usize,
    /// For the pass of half-width `2^h`: the powers below `2^h` of the root of order `2^(h + 1)`, from index `2^h - 1`.
    powers: Vec<Fixed>,
}

/// Elements a pass may touch before the passes below it are done on them: half a megabyte.
const BLOCK: usize = 1 << 17;

impl Transform {
    pub fn new(log: usize) -> Transform {
        let mut powers = vec![Fixed::new(1); (1usize << log).max(1)];
        for h in 0..log {
            let w = root(h + 1);
            let mut x = 1;
            for j in 0..1usize << h {
                powers[(1 << h) - 1 + j] = Fixed::new(x);
                x = mul(x, w);
            }
        }
        Transform { log, powers }
    }

    fn passes(&self, a: &mut [u32], from: usize, to: usize) {
        for h in (to..from).rev() {
            let half = 1usize << h;
            let w = &self.powers[half - 1..2 * half - 1];
            for block in a.chunks_exact_mut(2 * half) {
                let (lo, hi) = block.split_at_mut(half);
                for ((l, r), w) in lo.iter_mut().zip(hi).zip(w) {
                    let (u, v) = (*l, *r);
                    *l = add(u, v);
                    *r = w.times(sub(u, v));
                }
            }
        }
    }

    /// In place of the coefficients `a`, the values at the powers of the root of order `a.len()`: the value at the `i`-th power lies at the
    /// index that is `i` with its bits reversed.
    pub fn run(&self, a: &mut [u32]) {
        assert_eq!(a.len(), 1 << self.log);
        let split = self.log.min(BLOCK.trailing_zeros() as usize);
        self.passes(a, self.log, split);
        for block in a.chunks_exact_mut(1 << split) {
            self.passes(block, split, 0);
        }
    }
}

/// `i` of `log` bits, reversed.
#[inline(always)]
pub fn reversed(i: usize, log: usize) -> usize {
    if log == 0 { 0 } else { i.reverse_bits() >> (usize::BITS as usize - log) }
}
