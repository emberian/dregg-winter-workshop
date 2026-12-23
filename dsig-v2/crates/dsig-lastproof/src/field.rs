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

/// `2^log` values of a polynomial from its coefficients.
pub struct Transform {
    log: usize,
    /// For the pass of half-width `2^h`: the powers below `2^h` of the root of order `2^(h + 1)`, from index `2^h - 1`.
    powers: Factors,
    /// The powers below the fourth of the root of order eight, and below the second of the root of order four.
    eighth: [Fixed; 4],
    fourth: [Fixed; 2],
    /// For the passes of half-width four and two, each lane's factor and its quotient.
    narrow: ([[u32; 8]; 2], [[u32; 8]; 2]),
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

/// A residue at a time.
mod one {
    use super::P;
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
    /// `(u + v, u - v)`.
    #[inline(always)]
    pub unsafe fn both(u: V, v: V) -> (V, V) {
        let (s, d) = (u.wrapping_add(v), u.wrapping_sub(v));
        (s.min(s.wrapping_sub(P)), d.min(d.wrapping_add(P)))
    }
    /// `a w`, for `q = ⌊w 2^32 / p⌋`.
    #[inline(always)]
    pub unsafe fn times(a: V, w: V, q: V) -> V {
        let t = a.wrapping_mul(w).wrapping_sub((((a as u64 * q as u64) >> 32) as u32).wrapping_mul(P));
        t.min(t.wrapping_sub(P))
    }
    /// The three narrowest passes on the eight residues from `a[i]`: `w` and `q` hold each lane's factor for the passes of half-width
    /// four and two.
    #[inline(always)]
    pub unsafe fn narrow(a: &mut [u32], i: usize, w: &[[u32; 8]; 2], q: &[[u32; 8]; 2]) {
        let x = &mut a[i..i + 8];
        for (h, half) in [4usize, 2, 1].into_iter().enumerate() {
            for j in (0..8).filter(|j| j & half == 0) {
                unsafe {
                    let (s, d) = both(x[j], x[j + half]);
                    x[j] = s;
                    x[j + half] = if h < 2 { times(d, w[h][j + half], q[h][j + half]) } else { d };
                }
            }
        }
    }
}

/// Eight residues at a time.
#[cfg(target_arch = "x86_64")]
mod eight {
    use super::P;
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
    pub unsafe fn both(u: V, v: V) -> (V, V) {
        let p = _mm256_set1_epi32(P as i32);
        let (s, d) = (_mm256_add_epi32(u, v), _mm256_sub_epi32(u, v));
        (_mm256_min_epu32(s, _mm256_sub_epi32(s, p)), _mm256_min_epu32(d, _mm256_add_epi32(d, p)))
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
    #[inline]
    #[target_feature(enable = "avx2")]
    pub unsafe fn narrow(a: &mut [u32], i: usize, w: &[[u32; 8]; 2], q: &[[u32; 8]; 2]) {
        unsafe {
            let x = load(a, i);
            // Half-width four: the two halves of the vector.
            let (s, d) = both(_mm256_permute2x128_si256(x, x, 0x00), _mm256_permute2x128_si256(x, x, 0x11));
            let x = _mm256_blend_epi32(s, times(d, load(&w[0], 0), load(&q[0], 0)), 0b1111_0000);
            // Half-width two: the pairs of each half.
            let (s, d) = both(_mm256_shuffle_epi32(x, 0x44), _mm256_shuffle_epi32(x, 0xEE));
            let x = _mm256_blend_epi32(s, times(d, load(&w[1], 0), load(&q[1], 0)), 0b1100_1100);
            // Half-width one.
            let (s, d) = both(_mm256_shuffle_epi32(x, 0xA0), _mm256_shuffle_epi32(x, 0xF5));
            store(_mm256_blend_epi32(s, d, 0b1010_1010), a, i);
        }
    }
}

/// The transform, written once for a residue at a time and for eight.
macro_rules! kernels {
    ($(#[$feature:meta])* $name:ident, $ops:ident) => {
        mod $name {
            use super::$ops::*;
            use super::{BLOCK, Coset, Transform};

            /// One pass on one block: `(u, v) -> (u + v, (u - v) w)`.
            #[inline]
            $(#[$feature])*
            unsafe fn pass(lo: &mut [u32], hi: &mut [u32], w: &[u32], q: &[u32]) {
                unsafe {
                    let mut i = 0;
                    while i < lo.len() {
                        let (s, d) = both(load(lo, i), load(hi, i));
                        store(s, lo, i);
                        store(times(d, load(w, i), load(q, i)), hi, i);
                        i += WIDTH;
                    }
                }
            }

            /// The passes of half-width from `2^(from - 1)` down to `2^to`, on blocks of `a`.
            #[inline]
            $(#[$feature])*
            unsafe fn passes(t: &Transform, a: &mut [u32], from: usize, to: usize) {
                let mut h = from;
                while h > to {
                    h -= 1;
                    if h < 3 && a.len() >= 8 {
                        // The three narrowest together, eight residues at a time.
                        debug_assert!(h == 2 && to == 0);
                        let mut i = 0;
                        while i < a.len() {
                            unsafe { narrow(a, i, &t.narrow.0, &t.narrow.1) };
                            i += 8;
                        }
                        return;
                    }
                    let (w, q) = t.at(h);
                    for block in a.chunks_exact_mut(2 << h) {
                        let (lo, hi) = block.split_at_mut(1 << h);
                        unsafe {
                            if (1 << h) < WIDTH { super::scalar_pass(lo, hi, w, q) } else { pass(lo, hi, w, q) }
                        }
                    }
                }
            }

            /// `a[i] = c[i] x^i` and the three widest passes, in one sweep: place `i + m l` meets the seven others of the same `i`,
            /// and its factors are those of `i` times a constant of `m`.
            #[inline]
            $(#[$feature])*
            unsafe fn widest(t: &Transform, c: &[u32], on: &Coset, a: &mut [u32]) {
                let l = 1usize << (t.log - 3);
                let (a0, a) = a.split_at_mut(l);
                let (a1, a) = a.split_at_mut(l);
                let (a2, a) = a.split_at_mut(l);
                let (a3, a) = a.split_at_mut(l);
                let (a4, a) = a.split_at_mut(l);
                let (a5, a) = a.split_at_mut(l);
                let (a6, a7) = a.split_at_mut(l);
                let (f, fq) = (&on.low.w[..l], &on.low.q[..l]);
                let ((w2, q2), (w1, q1), (w0, q0)) = (t.at(t.log - 1), t.at(t.log - 2), t.at(t.log - 3));
                unsafe {
                    let mut g = [(all(0), all(0)); 8];
                    for m in 0..8 {
                        g[m] = (all(on.high[m].0), all(on.high[m].1));
                    }
                    let e = [
                        (all(t.eighth[0].0), all(t.eighth[0].1)),
                        (all(t.eighth[1].0), all(t.eighth[1].1)),
                        (all(t.eighth[2].0), all(t.eighth[2].1)),
                        (all(t.eighth[3].0), all(t.eighth[3].1)),
                    ];
                    let d = [(all(t.fourth[0].0), all(t.fourth[0].1)), (all(t.fourth[1].0), all(t.fourth[1].1))];
                    let mut i = 0;
                    while i < l {
                        let (f, fq) = (load(f, i), load(fq, i));
                        let mut x = [all(0); 8];
                        for m in 0..8 {
                            x[m] = times(times(load(&c[m * l..], i), f, fq), g[m].0, g[m].1);
                        }
                        let (w, q) = (load(w2, i), load(q2, i));
                        for m in 0..4 {
                            let (s, y) = both(x[m], x[m + 4]);
                            x[m] = s;
                            x[m + 4] = times(times(y, w, q), e[m].0, e[m].1);
                        }
                        let (w, q) = (load(w1, i), load(q1, i));
                        for m in [0, 1, 4, 5] {
                            let (s, y) = both(x[m], x[m + 2]);
                            x[m] = s;
                            x[m + 2] = times(times(y, w, q), d[m % 2].0, d[m % 2].1);
                        }
                        let (w, q) = (load(w0, i), load(q0, i));
                        for m in [0, 2, 4, 6] {
                            let (s, y) = both(x[m], x[m + 1]);
                            x[m] = s;
                            x[m + 1] = times(y, w, q);
                        }
                        store(x[0], a0, i);
                        store(x[1], a1, i);
                        store(x[2], a2, i);
                        store(x[3], a3, i);
                        store(x[4], a4, i);
                        store(x[5], a5, i);
                        store(x[6], a6, i);
                        store(x[7], a7, i);
                        i += WIDTH;
                    }
                }
            }

            $(#[$feature])*
            pub unsafe fn run(t: &Transform, c: &[u32], on: &Coset, a: &mut [u32]) {
                unsafe {
                    let l = 1usize << (t.log - 3);
                    let done = if t.log > BLOCK {
                        widest(t, c, on, a);
                        t.log - 3
                    } else if l < WIDTH {
                        for m in 0..8 {
                            for i in 0..l {
                                a[m * l + i] = on.high[m].times(super::Fixed(on.low.w[i], on.low.q[i]).times(c[m * l + i]));
                            }
                        }
                        t.log
                    } else {
                        for m in 0..8 {
                            let (g, gq) = (all(on.high[m].0), all(on.high[m].1));
                            let mut i = 0;
                            while i < l {
                                let x = times(times(load(&c[m * l..], i), load(&on.low.w, i), load(&on.low.q, i)), g, gq);
                                store(x, &mut a[m * l..], i);
                                i += WIDTH;
                            }
                        }
                        t.log
                    };
                    // The wide passes over the whole, the rest block by block.
                    let split = done.min(BLOCK);
                    passes(t, a, done, split);
                    for block in a.chunks_exact_mut(1 << split) {
                        passes(t, block, split, 0);
                    }
                }
            }
        }
    };
}

/// A pass too narrow for a vector.
#[inline(always)]
unsafe fn scalar_pass(lo: &mut [u32], hi: &mut [u32], w: &[u32], q: &[u32]) {
    for (((l, r), w), q) in lo.iter_mut().zip(hi).zip(w).zip(q) {
        unsafe {
            let (s, d) = one::both(*l, *r);
            *l = s;
            *r = one::times(d, *w, *q);
        }
    }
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
        let eighth: [Fixed; 4] = std::array::from_fn(|m| Fixed::new(pow(root(3), m as u64)));
        let fourth: [Fixed; 2] = std::array::from_fn(|m| Fixed::new(pow(root(2), m as u64)));
        let lanes = [std::array::from_fn(|j| eighth[j % 4]), std::array::from_fn(|j| fourth[j % 2])];
        Transform { log, powers: Factors::new(powers), eighth, fourth, narrow: (lanes.map(|l: [Fixed; 8]| l.map(|f| f.0)), lanes.map(|l| l.map(|f| f.1))) }
    }

    #[inline(always)]
    fn at(&self, h: usize) -> (&[u32], &[u32]) {
        let half = 1usize << h;
        (&self.powers.w[half - 1..2 * half - 1], &self.powers.q[half - 1..2 * half - 1])
    }

    /// Into `a`, the values of the polynomial with coefficients `c` on the coset: the value at the coset's `i`-th point lies at the
    /// index that is `i` with its bits reversed.
    pub fn run(&self, c: &[u32], on: &Coset, a: &mut [u32]) {
        assert!(a.len() == 1 << self.log && c.len() == a.len());
        if self.log < 3 {
            // Two or four values: the powers of `x` are the coset's first constants.
            a.iter_mut().zip(c).zip(on.high).for_each(|((a, c), g)| *a = g.times(*c));
            for h in (0..self.log).rev() {
                let (w, q) = self.at(h);
                for block in a.chunks_exact_mut(2 << h) {
                    let (lo, hi) = block.split_at_mut(1 << h);
                    unsafe { scalar_pass(lo, hi, w, q) };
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
    #[allow(unused_mut)]
    let mut done = 0;
    #[cfg(target_arch = "x86_64")]
    {
        use std::arch::x86_64::*;
        /// Eight words by eight rows at a time, of the words that make eights.
        #[target_feature(enable = "avx2")]
        unsafe fn eights(src: &[u32], dim: usize, from: usize, count: usize, words: usize, out: &mut [u32]) {
            unsafe {
                for w in (0..words & !7).step_by(8) {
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
        if count % 8 == 0 && is_x86_feature_detected!("avx2") {
            done = words & !7;
            unsafe { eights(src, dim, from, count, words, out) };
        }
    }
    for (w, word) in src.chunks_exact(dim).enumerate().skip(done) {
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
