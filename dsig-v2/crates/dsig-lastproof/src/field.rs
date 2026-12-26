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
        r.min(r.wrapping_sub(P))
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
    // Some two hundred instructions, none of them on vectors: a call is little beside them.
    #[inline(never)]
    fn mul(self, o: E) -> E {
        // A product of residues is below 2^61.82: four fit a word, and a fifth and sixth beside one residue.
        let [a0, a1, a2, a3, a4, a5] = self.0.map(u64::from);
        let [b0, b1, b2, b3, b4, b5] = o.0.map(u64::from);
        let c0 = a0 * b0;
        let c1 = a0 * b1 + a1 * b0;
        let c2 = a0 * b2 + a1 * b1 + a2 * b0;
        let c3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0;
        let c4 = (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1) % P64 + a4 * b0;
        let c5 = (a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2) % P64 + a4 * b1 + a5 * b0;
        // The coefficients of `X^6` and above, which `X^6 = 31` brings down.
        let d0 = ((a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2) % P64 + a5 * b1) % P64;
        let d1 = (a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2) % P64;
        let d2 = (a3 * b5 + a4 * b4 + a5 * b3) % P64;
        let d3 = (a4 * b5 + a5 * b4) % P64;
        let d4 = (a5 * b5) % P64;
        E([
            ((c0 + 31 * d0) % P64) as u32,
            ((c1 + 31 * d1) % P64) as u32,
            ((c2 + 31 * d2) % P64) as u32,
            ((c3 + 31 * d3) % P64) as u32,
            ((c4 + 31 * d4) % P64) as u32,
            (c5 % P64) as u32,
        ])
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

/// Whether the processor has the vectors of 512 bits, and those of 256 with twice the registers, that this crate uses.
#[cfg(target_arch = "x86_64")]
pub fn has_512() -> bool {
    is_x86_feature_detected!("avx512f") && is_x86_feature_detected!("avx512vl") && is_x86_feature_detected!("avx512bw") && is_x86_feature_detected!("avx512dq")
}

/// `f`, compiled for the widest vectors the processor has: what `f` calls must be `#[inline(always)]`, as must `f`.
#[inline(always)]
pub fn wide<R>(f: impl FnOnce() -> R) -> R {
    #[cfg(target_arch = "x86_64")]
    {
        #[target_feature(enable = "avx2")]
        unsafe fn avx2<R>(f: impl FnOnce() -> R) -> R {
            f()
        }
        #[target_feature(enable = "avx512f,avx512vl,avx512bw,avx512dq,avx2")]
        unsafe fn avx512<R>(f: impl FnOnce() -> R) -> R {
            f()
        }
        if has_512() {
            return unsafe { avx512(f) };
        }
        if is_x86_feature_detected!("avx2") {
            return unsafe { avx2(f) };
        }
    }
    f()
}

/// `i` of `log` bits, reversed.
#[inline(always)]
pub fn reversed(i: usize, log: usize) -> usize {
    if log == 0 { 0 } else { i.reverse_bits() >> (usize::BITS as usize - log) }
}
