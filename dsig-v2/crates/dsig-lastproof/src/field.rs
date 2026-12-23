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
    #[inline(always)]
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

/// Fixed factors, one a place.
pub struct Factors {
    w: Vec<u32>,
    q: Vec<u32>,
}

impl Factors {
    pub fn new(w: Vec<u32>) -> Factors {
        let q = w.iter().map(|w| Fixed::new(*w).1).collect();
        Factors { w, q }
    }
    /// The powers of `x` below the `n`-th.
    pub fn powers(x: u32, n: usize) -> Factors {
        Factors::new(std::iter::successors(Some(1), |y| Some(mul(*y, x))).take(n).collect())
    }
}

/// Factors of eight lanes, a cache line.
#[derive(Clone, Copy)]
#[repr(C, align(64))]
struct Line {
    w: [u32; 8],
    q: [u32; 8],
}

impl Line {
    fn new(f: impl Fn(usize) -> u32) -> Line {
        let f: [Fixed; 8] = std::array::from_fn(|j| Fixed::new(f(j)));
        Line { w: f.map(|f| f.0), q: f.map(|f| f.1) }
    }
}

/// Passes made together, so that each place is read and written once: the widest of half-width `2^(h - 1)`, `n` of them, which join
/// the `2^n` places at one distance `l = 2^(h - n)`. Their factors lie in the order they are used: for each eight places in turn, those of
/// the widest pass at that eight and at the ones `l` and more beyond, then those of the next. In a stream of its own a factor does not
/// push out of the first cache the `2^n` streams of places, which with `l` a power of two all want the same few lines there.
struct Step {
    h: usize,
    n: usize,
    lines: Vec<Line>,
}

impl Step {
    fn new(h: usize, n: usize, powers: &[u32]) -> Step {
        let l = 1usize << (h - n);
        let mut lines = vec![];
        for i in (0..l).step_by(8) {
            for p in 0..n {
                let half = 1usize << (h - 1 - p);
                (0..1usize << (n - 1 - p)).for_each(|m| lines.push(Line::new(|j| powers[half - 1 + m * l + i + j])));
            }
        }
        Step { h, n, lines }
    }
}

/// `2^log` values of a polynomial from its coefficients.
pub struct Transform {
    log: usize,
    /// Of few values: for the pass of half-width `2^h`, the powers below `2^h` of the root of order `2^(h + 1)`, from index `2^h - 1`.
    powers: Vec<u32>,
    /// The three widest passes; those on the whole, on blocks of `2^BLOCK` and on blocks of `2^FIRST`, or on the whole where that is less;
    /// and the first three of the six narrowest.
    steps: Vec<Step>,
    /// The powers below the fourth of the root of order eight, and below the second of the root of order four.
    eighth: [Fixed; 4],
    fourth: [Fixed; 2],
}

/// The coset `x` times the roots of order `2^log`: the powers of `x` below `2^(log - 3)`, and the powers below the eighth of the
/// `2^(log - 3)`-th.
pub struct Coset {
    low: Factors,
    high: [Fixed; 8],
}

impl Coset {
    pub fn new(x: u32, log: usize) -> Coset {
        let l = 1usize << log.saturating_sub(3);
        Coset { low: Factors::powers(x, l), high: std::array::from_fn(|m| Fixed::new(pow(x, (m * l) as u64))) }
    }
}

/// Elements a pass may touch before the passes below it are done on them: half a megabyte.
const BLOCK: usize = 17;
/// And 16 or 32 kilobytes.
const FIRST: usize = 12;

/// A residue at a time.
mod one {
    use super::{Fixed, P, Transform};
    pub type V = u32;
    pub const WIDTH: usize = 1;
    #[inline(always)]
    pub unsafe fn load(a: &[u32], i: usize) -> V {
        unsafe { *a.get_unchecked(i) }
    }
    #[inline(always)]
    pub unsafe fn store(x: V, a: &mut [u32], i: usize) {
        unsafe { *a.get_unchecked_mut(i) = x }
    }
    #[inline(always)]
    pub unsafe fn all(x: u32) -> V {
        x
    }
    /// `u - v` as a word below `2 p`, which `times` takes, and `u + v`.
    #[inline(always)]
    pub unsafe fn less(u: V, v: V) -> V {
        u.wrapping_sub(v).wrapping_add(P)
    }
    #[inline(always)]
    pub unsafe fn sum(u: V, v: V) -> V {
        let s = u.wrapping_add(v);
        s.min(s.wrapping_sub(P))
    }
    /// `a w`, for any word `a` and `q = ⌊w 2^32 / p⌋`.
    #[inline(always)]
    pub unsafe fn times(a: V, w: V, q: V) -> V {
        let t = a.wrapping_mul(w).wrapping_sub((((a as u64 * q as u64) >> 32) as u32).wrapping_mul(P));
        t.min(t.wrapping_sub(P))
    }
    /// The three narrowest passes, on the 64 residues that the three before leave as eights.
    #[inline(always)]
    pub unsafe fn finish(t: &Transform, a: &mut [u32]) {
        for x in a.chunks_exact_mut(8) {
            for (half, f) in [(4usize, &t.eighth[..]), (2, &t.fourth[..]), (1, &[])] {
                for j in (0..8).filter(|j| j & half == 0) {
                    let (u, v) = (x[j], x[j + half]);
                    x[j] = unsafe { sum(u, v) };
                    x[j + half] = f.get(j % half).unwrap_or(&Fixed(1, 2)).times(unsafe { less(u, v) });
                }
            }
        }
    }
}

/// Eight residues at a time.
#[cfg(target_arch = "x86_64")]
mod eight {
    use super::{P, Transform};
    use std::arch::x86_64::*;
    pub type V = __m256i;
    pub const WIDTH: usize = 8;
    #[inline]
    #[target_feature(enable = "avx2")]
    pub unsafe fn load(a: &[u32], i: usize) -> V {
        unsafe { _mm256_loadu_si256(a.as_ptr().add(i).cast()) }
    }
    #[inline]
    #[target_feature(enable = "avx2")]
    pub unsafe fn store(x: V, a: &mut [u32], i: usize) {
        unsafe { _mm256_storeu_si256(a.as_mut_ptr().add(i).cast(), x) }
    }
    #[inline]
    #[target_feature(enable = "avx2")]
    pub unsafe fn all(x: u32) -> V {
        _mm256_set1_epi32(x as i32)
    }
    #[inline]
    #[target_feature(enable = "avx2")]
    pub unsafe fn less(u: V, v: V) -> V {
        _mm256_add_epi32(_mm256_sub_epi32(u, v), _mm256_set1_epi32(P as i32))
    }
    #[inline]
    #[target_feature(enable = "avx2")]
    pub unsafe fn sum(u: V, v: V) -> V {
        let s = _mm256_add_epi32(u, v);
        _mm256_min_epu32(s, _mm256_sub_epi32(s, _mm256_set1_epi32(P as i32)))
    }
    #[inline]
    #[target_feature(enable = "avx2")]
    pub unsafe fn times(a: V, w: V, q: V) -> V {
        let p = _mm256_set1_epi32(P as i32);
        // The high halves of the products with `q`: the even lanes', then the odd lanes'.
        let even = _mm256_srli_epi64(_mm256_mul_epu32(a, q), 32);
        let odd = _mm256_mul_epu32(_mm256_srli_epi64(a, 32), _mm256_srli_epi64(q, 32));
        let high = _mm256_blend_epi32(even, odd, 0b1010_1010);
        let t = _mm256_sub_epi32(_mm256_mullo_epi32(a, w), _mm256_mullo_epi32(high, p));
        _mm256_min_epu32(t, _mm256_sub_epi32(t, p))
    }
    /// Rows to columns.
    #[inline]
    #[target_feature(enable = "avx2")]
    fn turned(r: [V; 8]) -> [V; 8] {
        let (a0, a1) = (_mm256_unpacklo_epi32(r[0], r[1]), _mm256_unpackhi_epi32(r[0], r[1]));
        let (a2, a3) = (_mm256_unpacklo_epi32(r[2], r[3]), _mm256_unpackhi_epi32(r[2], r[3]));
        let (a4, a5) = (_mm256_unpacklo_epi32(r[4], r[5]), _mm256_unpackhi_epi32(r[4], r[5]));
        let (a6, a7) = (_mm256_unpacklo_epi32(r[6], r[7]), _mm256_unpackhi_epi32(r[6], r[7]));
        let (b0, b1) = (_mm256_unpacklo_epi64(a0, a2), _mm256_unpackhi_epi64(a0, a2));
        let (b2, b3) = (_mm256_unpacklo_epi64(a1, a3), _mm256_unpackhi_epi64(a1, a3));
        let (b4, b5) = (_mm256_unpacklo_epi64(a4, a6), _mm256_unpackhi_epi64(a4, a6));
        let (b6, b7) = (_mm256_unpacklo_epi64(a5, a7), _mm256_unpackhi_epi64(a5, a7));
        [
            _mm256_permute2x128_si256(b0, b4, 0x20),
            _mm256_permute2x128_si256(b1, b5, 0x20),
            _mm256_permute2x128_si256(b2, b6, 0x20),
            _mm256_permute2x128_si256(b3, b7, 0x20),
            _mm256_permute2x128_si256(b0, b4, 0x31),
            _mm256_permute2x128_si256(b1, b5, 0x31),
            _mm256_permute2x128_si256(b2, b6, 0x31),
            _mm256_permute2x128_si256(b3, b7, 0x31),
        ]
    }
    /// The three narrowest passes, on the 64 residues that the three before leave as eights: rows to columns, and back.
    #[inline]
    #[target_feature(enable = "avx2")]
    pub unsafe fn finish(t: &Transform, a: &mut [u32]) {
        unsafe {
            let e = t.eighth.map(|f| (f.0, f.1));
            let d = t.fourth[1];
            for a in a.chunks_exact_mut(64) {
                let mut x = [_mm256_setzero_si256(); 8];
                for m in 0..8 {
                    x[m] = load(a, 8 * m);
                }
                x = turned(x);
                for m in 0..4 {
                    let (u, v) = (x[m], x[m + 4]);
                    x[m] = sum(u, v);
                    // The first factor is one, and what follows takes residues.
                    x[m + 4] = if m == 0 { minus(u, v) } else { times(less(u, v), all(e[m].0), all(e[m].1)) };
                }
                for m in [0, 1, 4, 5] {
                    let (u, v) = (x[m], x[m + 2]);
                    x[m] = sum(u, v);
                    x[m + 2] = if m % 2 == 0 { minus(u, v) } else { times(less(u, v), all(d.0), all(d.1)) };
                }
                for m in [0, 2, 4, 6] {
                    let (u, v) = (x[m], x[m + 1]);
                    (x[m], x[m + 1]) = (sum(u, v), minus(u, v));
                }
                x = turned(x);
                for m in 0..8 {
                    store(x[m], a, 8 * m);
                }
            }
        }
    }
    #[inline]
    #[target_feature(enable = "avx2")]
    fn minus(u: V, v: V) -> V {
        let d = _mm256_sub_epi32(u, v);
        _mm256_min_epu32(d, _mm256_add_epi32(d, _mm256_set1_epi32(P as i32)))
    }
}

/// The transform, written once for a residue at a time and for eight.
macro_rules! kernels {
    ($(#[$feature:meta])* $name:ident, $ops:ident) => {
        mod $name {
            use super::$ops::*;
            use super::{BLOCK, Coset, FIRST, Line, Step, Transform};

            /// The passes of a step that joins eight places, on the eight that start at `i`.
            #[inline]
            $(#[$feature])*
            unsafe fn joined(mut x: [V; 8], lines: &[Line], i: usize) -> [V; 8] {
                let by = |x: V, line: usize| unsafe { times(x, load(&lines.get_unchecked(line).w, i % 8), load(&lines.get_unchecked(line).q, i % 8)) };
                debug_assert!(lines.len() == 7);
                unsafe {
                    for m in 0..4 {
                        let (u, v) = (x[m], x[m + 4]);
                        (x[m], x[m + 4]) = (sum(u, v), by(less(u, v), m));
                    }
                    for m in [0, 1, 4, 5] {
                        let (u, v) = (x[m], x[m + 2]);
                        (x[m], x[m + 2]) = (sum(u, v), by(less(u, v), 4 + m % 2));
                    }
                    for m in [0, 2, 4, 6] {
                        let (u, v) = (x[m], x[m + 1]);
                        (x[m], x[m + 1]) = (sum(u, v), by(less(u, v), 6));
                    }
                }
                x
            }

            /// A step on one block.
            #[inline]
            $(#[$feature])*
            unsafe fn step(s: &Step, a: &mut [u32]) {
                let l = 1usize << (s.h - s.n);
                assert!(a.len() == l << s.n && s.lines.len() == l / 8 * ((1 << s.n) - 1));
                unsafe {
                    let mut i = 0;
                    match s.n {
                        1 => {
                            while i < l {
                                let f = s.lines.get_unchecked(i / 8);
                                let (u, v) = (load(a, i), load(a, l + i));
                                store(sum(u, v), a, i);
                                store(times(less(u, v), load(&f.w, i % 8), load(&f.q, i % 8)), a, l + i);
                                i += WIDTH;
                            }
                        }
                        2 => {
                            while i < l {
                                let f = s.lines.get_unchecked(i / 8 * 3..i / 8 * 3 + 3);
                                let (x0, x1, x2, x3) = (load(a, i), load(a, l + i), load(a, 2 * l + i), load(a, 3 * l + i));
                                let (u, v) = (sum(x0, x2), sum(x1, x3));
                                let d = times(less(x0, x2), load(&f[0].w, i % 8), load(&f[0].q, i % 8));
                                let e = times(less(x1, x3), load(&f[1].w, i % 8), load(&f[1].q, i % 8));
                                let (w, q) = (load(&f[2].w, i % 8), load(&f[2].q, i % 8));
                                store(sum(u, v), a, i);
                                store(times(less(u, v), w, q), a, l + i);
                                store(sum(d, e), a, 2 * l + i);
                                store(times(less(d, e), w, q), a, 3 * l + i);
                                i += WIDTH;
                            }
                        }
                        _ => {
                            while i < l {
                                let mut x = [all(0); 8];
                                for m in 0..8 {
                                    x[m] = load(a, m * l + i);
                                }
                                x = joined(x, s.lines.get_unchecked(i / 8 * 7..i / 8 * 7 + 7), i);
                                for m in 0..8 {
                                    store(x[m], a, m * l + i);
                                }
                                i += WIDTH;
                            }
                        }
                    }
                }
            }

            /// `a[i] = c[i] x^i` and the three widest passes, in one sweep: place `i + m l` meets the seven others of the same `i`.
            #[inline]
            $(#[$feature])*
            unsafe fn widest(t: &Transform, c: &[u32], on: &Coset, a: &mut [u32]) {
                let l = 1usize << (t.log - 3);
                let (f, fq, lines) = (&on.low.w[..l], &on.low.q[..l], &t.steps[0].lines[..]);
                assert!(c.len() == 8 * l && a.len() == 8 * l && lines.len() == l / 8 * 7);
                unsafe {
                    let mut i = 0;
                    while i < l {
                        let (f, fq) = (load(f, i), load(fq, i));
                        let mut x = [all(0); 8];
                        for m in 0..8 {
                            x[m] = times(times(load(c, m * l + i), f, fq), all(on.high[m].0), all(on.high[m].1));
                        }
                        x = joined(x, lines.get_unchecked(i / 8 * 7..i / 8 * 7 + 7), i);
                        for m in 0..8 {
                            store(x[m], a, m * l + i);
                        }
                        i += WIDTH;
                    }
                }
            }

            $(#[$feature])*
            pub unsafe fn run(t: &Transform, c: &[u32], on: &Coset, a: &mut [u32]) {
                unsafe {
                    widest(t, c, on, a);
                    // The wide passes over the whole, the next within what the second cache holds, the rest within the first.
                    let steps = &t.steps[1..];
                    let (whole, steps) = steps.split_at(steps.partition_point(|s| s.h > BLOCK));
                    let (second, first) = steps.split_at(steps.partition_point(|s| s.h > FIRST));
                    for s in whole {
                        a.chunks_exact_mut(1 << s.h).for_each(|a| step(s, a));
                    }
                    let block = |steps: &[Step]| steps.first().map_or(64, |s| 64.max(1usize << s.h));
                    for a in a.chunks_exact_mut(block(steps)) {
                        for s in second {
                            a.chunks_exact_mut(1 << s.h).for_each(|a| step(s, a));
                        }
                        for a in a.chunks_exact_mut(block(first)) {
                            for s in first {
                                a.chunks_exact_mut(1 << s.h).for_each(|a| step(s, a));
                            }
                            finish(t, a);
                        }
                    }
                }
            }
        }
    };
}

kernels!(by_one, one);
#[cfg(target_arch = "x86_64")]
kernels!(
    #[target_feature(enable = "avx2")]
    by_eight,
    eight
);

impl Transform {
    pub fn new(log: usize) -> Transform {
        let mut powers = vec![1u32; (1usize << log).max(1)];
        for h in 0..log {
            let w = root(h + 1);
            let mut x = 1;
            for j in 0..1usize << h {
                powers[(1 << h) - 1 + j] = x;
                x = mul(x, w);
            }
        }
        let mut steps = vec![];
        if log >= 6 {
            steps.push(Step::new(log, 3, &powers));
            let mut h = log - 3;
            while h > 3 {
                // Three at a time, but for what would leave one alone; none across the size of a block.
                let end = [BLOCK, FIRST, 3].into_iter().find(|b| h > *b && (*b != FIRST || h > FIRST + 1)).unwrap_or(3);
                let n = match h - end {
                    1 => 1,
                    2 | 4 => 2,
                    _ => 3,
                };
                steps.push(Step::new(h, n, &powers));
                h -= n;
            }
            powers.clear();
        }
        let eighth: [Fixed; 4] = std::array::from_fn(|m| Fixed::new(pow(root(3), m as u64)));
        let fourth: [Fixed; 2] = std::array::from_fn(|m| Fixed::new(pow(root(2), m as u64)));
        Transform { log, powers, steps, eighth, fourth }
    }

    /// Into `a`, the values of the polynomial with coefficients `c` on the coset: the value at the coset's `i`-th point lies at the
    /// index that is `i` with its bits reversed.
    pub fn run(&self, c: &[u32], on: &Coset, a: &mut [u32]) {
        assert!(a.len() == 1 << self.log && c.len() == a.len());
        if self.log < 6 {
            for (i, (a, c)) in a.iter_mut().zip(c).enumerate() {
                let l = on.low.w.len();
                *a = on.high[i / l].times(Fixed(on.low.w[i % l], on.low.q[i % l]).times(*c));
            }
            for h in (0..self.log).rev() {
                for block in a.chunks_exact_mut(2 << h) {
                    let (lo, hi) = block.split_at_mut(1 << h);
                    for ((l, r), w) in lo.iter_mut().zip(hi).zip(&self.powers[(1 << h) - 1..]) {
                        (*l, *r) = (add(*l, *r), mul(sub(*l, *r), *w));
                    }
                }
            }
            return;
        }
        #[cfg(target_arch = "x86_64")]
        if is_x86_feature_detected!("avx2") {
            return unsafe { by_eight::run(self, c, on, a) };
        }
        unsafe { by_one::run(self, c, on, a) }
    }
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
        if is_x86_feature_detected!("avx2") {
            return unsafe { avx2(f) };
        }
    }
    f()
}

/// `out[words u + w] = src[dim w + from + u]` for `u < count`: `count` rows of a table kept word by word.
pub fn rows_of(src: &[u32], dim: usize, from: usize, count: usize, out: &mut [u32]) {
    let words = src.len() / dim;
    assert!(from + count <= dim && out.len() >= words * count);
    #[cfg(target_arch = "x86_64")]
    {
        use std::arch::x86_64::*;
        /// Eight words by eight rows at a time; the last eight words take in some of those before where the words make no eights.
        #[target_feature(enable = "avx2")]
        unsafe fn eights(src: &[u32], dim: usize, from: usize, count: usize, words: usize, out: &mut [u32]) {
            unsafe {
                for w in (0..words).step_by(8).map(|w| w.min(words - 8)) {
                    for u in (0..count).step_by(8) {
                        let r: [__m256i; 8] = std::array::from_fn(|m| _mm256_loadu_si256(src.as_ptr().add((w + m) * dim + from + u).cast()));
                        let t = [
                            _mm256_unpacklo_epi32(r[0], r[1]),
                            _mm256_unpackhi_epi32(r[0], r[1]),
                            _mm256_unpacklo_epi32(r[2], r[3]),
                            _mm256_unpackhi_epi32(r[2], r[3]),
                            _mm256_unpacklo_epi32(r[4], r[5]),
                            _mm256_unpackhi_epi32(r[4], r[5]),
                            _mm256_unpacklo_epi32(r[6], r[7]),
                            _mm256_unpackhi_epi32(r[6], r[7]),
                        ];
                        let v = [
                            _mm256_unpacklo_epi64(t[0], t[2]),
                            _mm256_unpackhi_epi64(t[0], t[2]),
                            _mm256_unpacklo_epi64(t[1], t[3]),
                            _mm256_unpackhi_epi64(t[1], t[3]),
                            _mm256_unpacklo_epi64(t[4], t[6]),
                            _mm256_unpackhi_epi64(t[4], t[6]),
                            _mm256_unpacklo_epi64(t[5], t[7]),
                            _mm256_unpackhi_epi64(t[5], t[7]),
                        ];
                        for k in 0..4 {
                            let at = out.as_mut_ptr().add((u + k) * words + w);
                            _mm256_storeu_si256(at.cast(), _mm256_permute2x128_si256(v[k], v[k + 4], 0x20));
                            let at = out.as_mut_ptr().add((u + k + 4) * words + w);
                            _mm256_storeu_si256(at.cast(), _mm256_permute2x128_si256(v[k], v[k + 4], 0x31));
                        }
                    }
                }
            }
        }
        if words >= 8 && count % 8 == 0 && is_x86_feature_detected!("avx2") {
            return unsafe { eights(src, dim, from, count, words, out) };
        }
    }
    for (w, word) in src.chunks_exact(dim).enumerate() {
        for (u, x) in word[from..from + count].iter().enumerate() {
            out[u * words + w] = *x;
        }
    }
}

/// `i` of `log` bits, reversed.
#[inline(always)]
pub fn reversed(i: usize, log: usize) -> usize {
    if log == 0 { 0 } else { i.reverse_bits() >> (usize::BITS as usize - log) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_transform_has_the_values() {
        for log in 0..19usize {
            let n = 1usize << log;
            let c: Vec<u32> = (0..n as u64).map(|i| if i % 7 == 0 { P - 1 } else { (i.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 20) as u32 % P }).collect();
            let (x, mut a) = (1_234_567, vec![0; n]);
            Transform::new(log).run(&c, &Coset::new(x, log), &mut a);
            for i in (0..n).step_by((n / 16).max(1)) {
                let at = mul(x, pow(root(log), i as u64));
                assert_eq!(a[reversed(i, log)], c.iter().rev().fold(0, |s, c| add(mul(s, at), *c)), "{log} {i}");
            }
            // And what the vectors give, a residue at a time.
            let mut b = vec![0; n];
            if log >= 6 {
                unsafe { by_one::run(&Transform::new(log), &c, &Coset::new(x, log), &mut b) };
                assert!(a == b);
            }
        }
    }

    #[test]
    fn rows_are_the_words_across() {
        for words in [3usize, 8, 12, 52, 64] {
            for count in [5usize, 8, 64] {
                let (dim, from) = (72, 8);
                let src: Vec<u32> = (0..(words * dim) as u32).collect();
                let mut out = vec![0; words * count];
                rows_of(&src, dim, from, count, &mut out);
                assert!((0..words * count).all(|i| out[i] == src[i % words * dim + from + i / words]));
            }
        }
    }
}
