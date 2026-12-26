// SPDX-License-Identifier: AGPL-3.0-or-later
//! Elements of `E` eight at a time, a coordinate to a vector: folds, sums of products, and the sums of the cells' check.
//!
//! A product of vectors is Montgomery's: `mul(a, b)` is `a b / 2^32`. So a factor is kept times `2^32` and what it multiplies is kept as it
//! is, and the product is again an element as it is. In memory an element is its six residues, as everywhere else.

#[cfg(target_arch = "x86_64")]
use crate::field::wide;
use crate::code::Line;
use crate::field::{E, P, inverse, mul};

const P64: u64 = P as u64;
/// `p^-1` modulo `2^32`.
const INVERSE: u32 = 0x8800_0001;
pub(crate) const R: u32 = ((1u64 << 32) % P64) as u32;

/// `x 2^32`.
pub fn factor(x: E) -> E {
    x.scale(R)
}

/// Eight residues, and what makes products of them.
pub(crate) trait Eight: Copy {
    /// The residues as the multiplier takes them.
    type Split: Copy;
    fn all(x: u32) -> Self;
    fn add(self, o: Self) -> Self;
    fn sub(self, o: Self) -> Self;
    fn split(self) -> Self::Split;
    /// The sum of the products over `2^32`, reduced once: up to six of them.
    fn dot<const N: usize>(pairs: [(Self::Split, Self::Split); N]) -> Self;
    /// A sum of products without end, kept below `p 2^32`: `none`, two more, and the sum over `2^32`.
    type Sums: Copy;
    fn none() -> Self::Sums;
    fn more(s: Self::Sums, a: [(Self::Split, Self::Split); 2]) -> Self::Sums;
    fn done(s: Self::Sums) -> Self;
    /// The eight residues at `p`.
    unsafe fn residues(p: *const u32) -> Self;
    /// The eight elements at `p`, `p + by`, `p + 2 by`, ….
    unsafe fn load(p: *const E, by: usize) -> [Self; 6];
    unsafe fn store(x: [Self; 6], p: *mut E);
    /// The eight residues, to `p`.
    unsafe fn put(self, p: *mut u32);
    /// `f` as a function of its own, compiled for these vectors: what `f` calls must be `#[inline(always)]`, as must `f`. A kernel that is
    /// called from many places is compiled once so, and not again at each of them.
    fn apart<R>(f: impl FnOnce() -> R) -> R;
    /// `f`, a product of elements or as much: `apart` where the eight are an array, whose loops are long code, and in its place for vectors.
    fn product<R>(f: impl FnOnce() -> R) -> R;
}

/// Without vectors of the processor's, or with those the compiler finds.
#[derive(Clone, Copy)]
pub(crate) struct Plain([u32; 8]);

/// `s / 2^32` for `s` below `p 2^32`.
#[inline(always)]
fn over(s: u64) -> u32 {
    let q = (s as u32).wrapping_mul(INVERSE);
    let d = ((s >> 32) as u32).wrapping_sub(((q as u64 * P64) >> 32) as u32);
    d.min(d.wrapping_add(P))
}

impl Eight for Plain {
    type Split = [u32; 8];
    #[inline(always)]
    fn all(x: u32) -> Self {
        Plain([x; 8])
    }
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        Plain(std::array::from_fn(|i| {
            let s = self.0[i] + o.0[i];
            s.min(s.wrapping_sub(P))
        }))
    }
    #[inline(always)]
    fn sub(self, o: Self) -> Self {
        Plain(std::array::from_fn(|i| {
            let d = self.0[i].wrapping_sub(o.0[i]);
            d.min(d.wrapping_add(P))
        }))
    }
    #[inline(always)]
    fn split(self) -> [u32; 8] {
        self.0
    }
    #[inline(always)]
    fn dot<const N: usize>(pairs: [([u32; 8], [u32; 8]); N]) -> Self {
        const { assert!(N <= 6) };
        let top = P64 << 32;
        let part = |from: usize, to: usize| -> [u64; 8] {
            let mut s = [0u64; 8];
            for (a, b) in &pairs[from..to] {
                for i in 0..8 {
                    s[i] += a[i] as u64 * b[i] as u64;
                }
            }
            if to - from > 2 { s.map(|x| x.min(x.wrapping_sub(top))) } else { s }
        };
        let s = if N <= 3 {
            part(0, N)
        } else {
            let (x, y) = (part(0, N / 2), part(N / 2, N));
            std::array::from_fn(|i| {
                let s = x[i] + y[i];
                s.min(s.wrapping_sub(top))
            })
        };
        Plain(s.map(over))
    }
    type Sums = [u64; 8];
    #[inline(always)]
    fn none() -> [u64; 8] {
        [0; 8]
    }
    #[inline(always)]
    fn more(mut s: [u64; 8], [a, b]: [([u32; 8], [u32; 8]); 2]) -> [u64; 8] {
        for i in 0..8 {
            let x = s[i] + a.0[i] as u64 * a.1[i] as u64 + b.0[i] as u64 * b.1[i] as u64;
            s[i] = x.min(x.wrapping_sub(P64 << 32));
        }
        s
    }
    #[inline(always)]
    fn done(s: [u64; 8]) -> Self {
        Plain(s.map(over))
    }
    #[inline(always)]
    unsafe fn residues(p: *const u32) -> Self {
        Plain(unsafe { *p.cast() })
    }
    #[inline(always)]
    unsafe fn load(p: *const E, by: usize) -> [Self; 6] {
        let e: [E; 8] = std::array::from_fn(|i| unsafe { *p.add(i * by) });
        std::array::from_fn(|c| Plain(std::array::from_fn(|i| e[i].0[c])))
    }
    #[inline(always)]
    unsafe fn store(x: [Self; 6], p: *mut E) {
        for i in 0..8 {
            unsafe { *p.add(i) = E(std::array::from_fn(|c| x[c].0[i])) };
        }
    }
    #[inline(always)]
    unsafe fn put(self, p: *mut u32) {
        unsafe { *p.cast::<[u32; 8]>() = self.0 };
    }
    #[inline(never)]
    fn apart<R>(f: impl FnOnce() -> R) -> R {
        f()
    }
    #[inline(always)]
    fn product<R>(f: impl FnOnce() -> R) -> R {
        Self::apart(f)
    }
}

/// With AVX2: to be called only within `wide`, where the processor has it.
#[cfg(target_arch = "x86_64")]
pub(crate) mod avx2 {
    use super::{E, Eight, INVERSE, P};
    use std::arch::x86_64::*;

    #[derive(Clone, Copy)]
    pub struct Avx2(__m256i);

    #[inline(always)]
    fn least(a: __m256i, b: __m256i) -> __m256i {
        unsafe { _mm256_min_epu32(a, b) }
    }

    /// A sum below `2 p 2^32` to one below `p 2^32`: its high word at most, for the low one stays.
    #[inline(always)]
    fn lower(s: __m256i) -> __m256i {
        unsafe { least(s, _mm256_sub_epi32(s, _mm256_set1_epi64x((P as i64) << 32))) }
    }
    #[inline(always)]
    fn sum<const N: usize>(x: &[__m256i; N], from: usize, to: usize) -> __m256i {
        let mut s = x[from];
        for i in from + 1..to {
            s = unsafe { _mm256_add_epi64(s, x[i]) };
        }
        if to - from > 2 { lower(s) } else { s }
    }
    #[inline(always)]
    fn whole<const N: usize>(x: [__m256i; N]) -> __m256i {
        unsafe {
            if N <= 3 { sum(&x, 0, N) } else { lower(_mm256_add_epi64(sum(&x, 0, N / 2), sum(&x, N / 2, N))) }
        }
    }
    /// The even and the odd places' sums over `2^32`.
    #[inline(always)]
    fn over(s0: __m256i, s1: __m256i) -> Avx2 {
        unsafe {
            // The multiples of `p` with their low words.
            let (i, p) = (_mm256_set1_epi32(INVERSE as i32), _mm256_set1_epi32(P as i32));
            let (q0, q1) = (_mm256_mul_epu32(_mm256_mul_epu32(s0, i), p), _mm256_mul_epu32(_mm256_mul_epu32(s1, i), p));
            let s = _mm256_blend_epi32(_mm256_srli_epi64(s0, 32), s1, 0b1010_1010);
            let q = _mm256_blend_epi32(_mm256_srli_epi64(q0, 32), q1, 0b1010_1010);
            Avx2(s).sub(Avx2(q))
        }
    }
    /// The first four coordinates of the elements at `p` and `q`, and the last two.
    #[inline(always)]
    unsafe fn first(p: *const E, q: *const E) -> __m256i {
        unsafe { _mm256_inserti128_si256(_mm256_castsi128_si256(_mm_loadu_si128(p.cast())), _mm_loadu_si128(q.cast()), 1) }
    }
    #[inline(always)]
    unsafe fn last(p: *const E, q: *const E) -> __m256i {
        unsafe {
            let (p, q) = (p.cast::<__m128i>().add(1), q.cast::<__m128i>().add(1));
            _mm256_inserti128_si256(_mm256_castsi128_si256(_mm_loadl_epi64(p)), _mm_loadl_epi64(q), 1)
        }
    }

    impl Eight for Avx2 {
        /// The even places' residues, and the odd ones' each a place lower.
        type Split = (__m256i, __m256i);
        #[inline(always)]
        fn all(x: u32) -> Self {
            Avx2(unsafe { _mm256_set1_epi32(x as i32) })
        }
        #[inline(always)]
        fn add(self, o: Self) -> Self {
            unsafe {
                let s = _mm256_add_epi32(self.0, o.0);
                Avx2(least(s, _mm256_sub_epi32(s, Self::all(P).0)))
            }
        }
        #[inline(always)]
        fn sub(self, o: Self) -> Self {
            unsafe {
                let d = _mm256_sub_epi32(self.0, o.0);
                Avx2(least(d, _mm256_add_epi32(d, Self::all(P).0)))
            }
        }
        #[inline(always)]
        fn split(self) -> Self::Split {
            (self.0, unsafe { _mm256_srli_epi64(self.0, 32) })
        }
        #[inline(always)]
        fn dot<const N: usize>(pairs: [(Self::Split, Self::Split); N]) -> Self {
            const { assert!(N <= 6) };
            unsafe {
                let mut even = [_mm256_setzero_si256(); N];
                let mut odd = even;
                for i in 0..N {
                    let (a, b) = pairs[i];
                    even[i] = _mm256_mul_epu32(a.0, b.0);
                    odd[i] = _mm256_mul_epu32(a.1, b.1);
                }
                over(whole(even), whole(odd))
            }
        }
        type Sums = (__m256i, __m256i);
        #[inline(always)]
        fn none() -> Self::Sums {
            (Self::all(0).0, Self::all(0).0)
        }
        #[inline(always)]
        fn more(s: Self::Sums, [(a, b), (c, d)]: [(Self::Split, Self::Split); 2]) -> Self::Sums {
            unsafe {
                let even = _mm256_add_epi64(_mm256_mul_epu32(a.0, b.0), _mm256_mul_epu32(c.0, d.0));
                let odd = _mm256_add_epi64(_mm256_mul_epu32(a.1, b.1), _mm256_mul_epu32(c.1, d.1));
                (lower(_mm256_add_epi64(s.0, even)), lower(_mm256_add_epi64(s.1, odd)))
            }
        }
        #[inline(always)]
        fn done(s: Self::Sums) -> Self {
            over(s.0, s.1)
        }
        #[inline(always)]
        unsafe fn residues(p: *const u32) -> Self {
            Avx2(unsafe { _mm256_loadu_si256(p.cast()) })
        }
        #[inline(always)]
        unsafe fn load(p: *const E, by: usize) -> [Self; 6] {
            unsafe {
                let (p0, p1, p2, p3) = (p, p.add(by), p.add(2 * by), p.add(3 * by));
                let (p4, p5, p6, p7) = (p.add(4 * by), p.add(5 * by), p.add(6 * by), p.add(7 * by));
                let (a0, a1, a2, a3) = (first(p0, p4), first(p1, p5), first(p2, p6), first(p3, p7));
                let (b0, b1, b2, b3) = (last(p0, p4), last(p1, p5), last(p2, p6), last(p3, p7));
                let (t0, t1) = (_mm256_unpacklo_epi32(a0, a1), _mm256_unpacklo_epi32(a2, a3));
                let (t2, t3) = (_mm256_unpackhi_epi32(a0, a1), _mm256_unpackhi_epi32(a2, a3));
                let (t4, t5) = (_mm256_unpacklo_epi32(b0, b1), _mm256_unpacklo_epi32(b2, b3));
                [
                    Avx2(_mm256_unpacklo_epi64(t0, t1)),
                    Avx2(_mm256_unpackhi_epi64(t0, t1)),
                    Avx2(_mm256_unpacklo_epi64(t2, t3)),
                    Avx2(_mm256_unpackhi_epi64(t2, t3)),
                    Avx2(_mm256_unpacklo_epi64(t4, t5)),
                    Avx2(_mm256_unpackhi_epi64(t4, t5)),
                ]
            }
        }
        #[inline(always)]
        unsafe fn store(x: [Self; 6], p: *mut E) {
            unsafe {
                let (r0, r1) = (_mm256_unpacklo_epi32(x[0].0, x[1].0), _mm256_unpacklo_epi32(x[2].0, x[3].0));
                let (r2, r3) = (_mm256_unpackhi_epi32(x[0].0, x[1].0), _mm256_unpackhi_epi32(x[2].0, x[3].0));
                let (h0, h1) = (_mm256_unpacklo_epi32(x[4].0, x[5].0), _mm256_unpackhi_epi32(x[4].0, x[5].0));
                let a = [_mm256_unpacklo_epi64(r0, r1), _mm256_unpackhi_epi64(r0, r1), _mm256_unpacklo_epi64(r2, r3), _mm256_unpackhi_epi64(r2, r3)];
                let b = [h0, _mm256_unpackhi_epi64(h0, h0), h1, _mm256_unpackhi_epi64(h1, h1)];
                for i in 0..4 {
                    let (x, y) = (p.add(i).cast::<__m128i>(), p.add(i + 4).cast::<__m128i>());
                    _mm_storeu_si128(x, _mm256_castsi256_si128(a[i]));
                    _mm_storel_epi64(x.add(1), _mm256_castsi256_si128(b[i]));
                    _mm_storeu_si128(y, _mm256_extracti128_si256(a[i], 1));
                    _mm_storel_epi64(y.add(1), _mm256_extracti128_si256(b[i], 1));
                }
            }
        }
        #[inline(always)]
        unsafe fn put(self, p: *mut u32) {
            unsafe { _mm256_storeu_si256(p.cast(), self.0) };
        }
        #[inline(always)]
        fn apart<R>(f: impl FnOnce() -> R) -> R {
            #[inline(never)]
            #[target_feature(enable = "avx2")]
            unsafe fn on<R>(f: impl FnOnce() -> R) -> R {
                f()
            }
            // SAFETY: this type is named only where the processor has these vectors.
            unsafe { on(f) }
        }
        #[inline(always)]
        fn product<R>(f: impl FnOnce() -> R) -> R {
            f()
        }
    }
}

/// With vectors of 512 bits: to be called only within `wide`, where the processor has them.
#[cfg(target_arch = "x86_64")]
pub(crate) mod avx512 {
    use super::{E, Eight, INVERSE, P};
    use std::arch::x86_64::*;

    /// Eight residues, each in the low half of a place of 64 bits, so that a product of two is one multiplication.
    #[derive(Clone, Copy)]
    pub struct Avx512(__m512i);

    #[inline(always)]
    fn each(x: u64) -> __m512i {
        unsafe { _mm512_set1_epi64(x as i64) }
    }
    /// A sum below `2 p 2^32` to one below `p 2^32`.
    #[inline(always)]
    fn lower(s: __m512i) -> __m512i {
        unsafe { _mm512_min_epu64(s, _mm512_sub_epi64(s, each((P as u64) << 32))) }
    }
    #[inline(always)]
    fn sum<const N: usize>(x: &[__m512i; N], from: usize, to: usize) -> __m512i {
        let mut s = x[from];
        for i in from + 1..to {
            s = unsafe { _mm512_add_epi64(s, x[i]) };
        }
        if to - from > 2 { lower(s) } else { s }
    }
    /// A sum below `p 2^32`, over `2^32`.
    #[inline(always)]
    fn over(s: __m512i) -> Avx512 {
        unsafe {
            let q = _mm512_mul_epu32(_mm512_mul_epu32(s, each(INVERSE as u64)), each(P as u64));
            let d = _mm512_sub_epi64(_mm512_srli_epi64(s, 32), _mm512_srli_epi64(q, 32));
            Avx512(_mm512_min_epu64(d, _mm512_add_epi64(d, each(P as u64))))
        }
    }

    impl Eight for Avx512 {
        type Split = __m512i;
        #[inline(always)]
        fn all(x: u32) -> Self {
            Avx512(each(x as u64))
        }
        #[inline(always)]
        fn add(self, o: Self) -> Self {
            unsafe {
                let s = _mm512_add_epi64(self.0, o.0);
                Avx512(_mm512_min_epu64(s, _mm512_sub_epi64(s, each(P as u64))))
            }
        }
        #[inline(always)]
        fn sub(self, o: Self) -> Self {
            unsafe {
                let d = _mm512_sub_epi64(self.0, o.0);
                Avx512(_mm512_min_epu64(d, _mm512_add_epi64(d, each(P as u64))))
            }
        }
        #[inline(always)]
        fn split(self) -> Self::Split {
            self.0
        }
        #[inline(always)]
        fn dot<const N: usize>(pairs: [(Self::Split, Self::Split); N]) -> Self {
            const { assert!(N <= 6) };
            unsafe {
                let mut products = [_mm512_setzero_si512(); N];
                for i in 0..N {
                    products[i] = _mm512_mul_epu32(pairs[i].0, pairs[i].1);
                }
                over(if N <= 3 { sum(&products, 0, N) } else { lower(_mm512_add_epi64(sum(&products, 0, N / 2), sum(&products, N / 2, N))) })
            }
        }
        type Sums = __m512i;
        #[inline(always)]
        fn none() -> Self::Sums {
            each(0)
        }
        #[inline(always)]
        fn more(s: Self::Sums, [(a, b), (c, d)]: [(Self::Split, Self::Split); 2]) -> Self::Sums {
            unsafe { lower(_mm512_add_epi64(s, _mm512_add_epi64(_mm512_mul_epu32(a, b), _mm512_mul_epu32(c, d)))) }
        }
        #[inline(always)]
        fn done(s: Self::Sums) -> Self {
            over(s)
        }
        #[inline(always)]
        unsafe fn residues(p: *const u32) -> Self {
            Avx512(unsafe { _mm512_cvtepu32_epi64(_mm256_loadu_si256(p.cast())) })
        }
        #[inline(always)]
        unsafe fn load(p: *const E, by: usize) -> [Self; 6] {
            let e: [E; 8] = std::array::from_fn(|i| unsafe { *p.add(i * by) });
            std::array::from_fn(|c| {
                let x: [u32; 8] = std::array::from_fn(|i| e[i].0[c]);
                unsafe { Self::residues(x.as_ptr()) }
            })
        }
        #[inline(always)]
        unsafe fn store(x: [Self; 6], p: *mut E) {
            let mut out = [[0u32; 8]; 6];
            for c in 0..6 {
                unsafe { x[c].put(out[c].as_mut_ptr()) };
            }
            for i in 0..8 {
                unsafe { *p.add(i) = E(std::array::from_fn(|c| out[c][i])) };
            }
        }
        #[inline(always)]
        unsafe fn put(self, p: *mut u32) {
            unsafe { _mm256_storeu_si256(p.cast(), _mm512_cvtepi64_epi32(self.0)) };
        }
        #[inline(always)]
        fn apart<R>(f: impl FnOnce() -> R) -> R {
            #[inline(never)]
            #[target_feature(enable = "avx512f,avx512vl,avx512bw,avx512dq,avx2")]
            unsafe fn on<R>(f: impl FnOnce() -> R) -> R {
                f()
            }
            // SAFETY: this type is named only where the processor has these vectors.
            unsafe { on(f) }
        }
        #[inline(always)]
        fn product<R>(f: impl FnOnce() -> R) -> R {
            f()
        }
    }
}

/// Eight elements.
pub(crate) type Es<V> = [V; 6];

// What is generic in `V` is loops, not closures given to a library's function: a closure the compiler does not take into its caller is
// compiled without the caller's vectors.
#[inline(always)]
pub(crate) fn all<V: Eight>(x: E) -> Es<V> {
    let mut out = [V::all(x.0[0]); 6];
    for c in 1..6 {
        out[c] = V::all(x.0[c]);
    }
    out
}
#[inline(always)]
pub(crate) fn add<V: Eight>(mut a: Es<V>, b: Es<V>) -> Es<V> {
    for c in 0..6 {
        a[c] = a[c].add(b[c]);
    }
    a
}
#[inline(always)]
pub(crate) fn sub<V: Eight>(mut a: Es<V>, b: Es<V>) -> Es<V> {
    for c in 0..6 {
        a[c] = a[c].sub(b[c]);
    }
    a
}
/// `a` and a base element, to the first coordinate.
#[inline(always)]
fn plus<V: Eight>(mut a: Es<V>, x: V) -> Es<V> {
    a[0] = a[0].add(x);
    a
}
#[inline(always)]
fn split<V: Eight>(a: Es<V>) -> [V::Split; 6] {
    let mut out = [a[0].split(); 6];
    for c in 1..6 {
        out[c] = a[c].split();
    }
    out
}

/// A factor's coordinates, before them the last five times 31: coordinate `k` of `a b` is `Σ_i a_i by[5 + k - i]`.
#[derive(Clone, Copy)]
pub(crate) struct By<V: Eight>([V::Split; 11]);

#[inline(always)]
pub(crate) fn by<V: Eight>(b: Es<V>) -> By<V> {
    V::product(
        #[inline(always)]
        || {
            let c = V::all(mul(31, R)).split();
            let b = split(b);
            let mut out = [b[0]; 11];
            for j in 1..6 {
                out[j - 1] = V::dot([(b[j], c)]).split();
                out[5 + j] = b[j];
            }
            By(out)
        },
    )
}
#[inline(always)]
pub(crate) fn times<V: Eight>(a: Es<V>, b: &By<V>) -> Es<V> {
    V::product(
        #[inline(always)]
        || {
            let (mut out, a, b) = (a, split(a), &b.0);
            for k in 0..6 {
                out[k] = V::dot([(a[0], b[5 + k]), (a[1], b[4 + k]), (a[2], b[3 + k]), (a[3], b[2 + k]), (a[4], b[1 + k]), (a[5], b[k])]);
            }
            out
        },
    )
}
#[inline(always)]
fn square<V: Eight>(a: Es<V>) -> Es<V> {
    V::product(
        #[inline(always)]
        || {
            let c = V::all(mul(31, R)).split();
            let two = split(add(a, a));
            let a = split(a);
            // Those of 3, 4 and 5 times 31.
            let (h3, h4, h5) = (V::dot([(a[3], c)]).split(), V::dot([(a[4], c)]).split(), V::dot([(a[5], c)]).split());
            [
                V::dot([(a[0], a[0]), (two[1], h5), (two[2], h4), (a[3], h3)]),
                V::dot([(two[0], a[1]), (two[2], h5), (two[3], h4)]),
                V::dot([(two[0], a[2]), (a[1], a[1]), (two[3], h5), (a[4], h4)]),
                V::dot([(two[0], a[3]), (two[1], a[2]), (two[4], h5)]),
                V::dot([(two[0], a[4]), (two[1], a[3]), (a[2], a[2]), (a[5], h5)]),
                V::dot([(two[0], a[5]), (two[1], a[4]), (two[2], a[3])]),
            ]
        },
    )
}

/// `f` with the vectors the processor has.
macro_rules! best {
    ($f:ident :: <_ $(, $g:ident)*> ($($x:expr),*)) => {{
        #[cfg(target_arch = "x86_64")]
        if is_x86_feature_detected!("avx2") {
            return wide(#[inline(always)] || $f::<avx2::Avx2 $(, $g)*>($($x),*));
        }
        $f::<Plain $(, $g)*>($($x),*)
    }};
}

/// `f` with the widest vectors the processor has.
macro_rules! widest {
    ($f:ident :: <_> ($($x:expr),*)) => {{
        #[cfg(target_arch = "x86_64")]
        if $crate::field::has_512() {
            return $crate::field::wide(#[inline(always)] || $f::<$crate::lanes::avx512::Avx512>($($x),*));
        }
        #[cfg(target_arch = "x86_64")]
        if is_x86_feature_detected!("avx2") {
            return $crate::field::wide(#[inline(always)] || $f::<$crate::lanes::avx2::Avx2>($($x),*));
        }
        $f::<$crate::lanes::Plain>($($x),*)
    }};
}
pub(crate) use widest;

/// `out[i] = f(i-th eight of each of `x`)`, a short last eight made up with zeros. `x[j]` has `each[j]` elements for one of `out`.
#[inline(always)]
fn map<V: Eight, const N: usize>(x: [&[E]; N], each: [usize; N], out: &mut [E], f: impl Fn([*const E; N]) -> Es<V>) {
    let whole = out.len() & !7;
    for j in 0..N {
        assert!(x[j].len() == each[j] * out.len());
    }
    for i in (0..whole).step_by(8) {
        let mut p = x.map(<[E]>::as_ptr);
        for j in 0..N {
            p[j] = unsafe { p[j].add(i * each[j]) };
        }
        unsafe { V::store(f(p), out.as_mut_ptr().add(i)) };
    }
    if whole < out.len() {
        let last: [[E; 16]; N] = std::array::from_fn(|j| short(&x[j][whole * each[j]..]));
        let mut o = [E::ZERO; 8];
        unsafe { V::store(f(last.each_ref().map(|l| l.as_ptr())), o.as_mut_ptr()) };
        let rest = out.len() - whole;
        out[whole..].copy_from_slice(&o[..rest]);
    }
}
#[inline(always)]
fn short(x: &[E]) -> [E; 16] {
    let mut l = [E::ZERO; 16];
    l[..x.len()].copy_from_slice(x);
    l
}
/// `x`, made up with zeros in `last`.
#[inline(always)]
fn filled<'a>(last: &'a mut [[E; 16]; 2], x: [&[E]; 2]) -> [&'a [E]; 2] {
    *last = x.map(short);
    [&last[0], &last[1]]
}
#[inline(always)]
pub(crate) fn total<V: Eight>(x: Es<V>) -> E {
    let mut o = [E::ZERO; 8];
    unsafe { V::store(x, o.as_mut_ptr()) };
    o.into_iter().sum()
}

/// `out[i] = t[2 i] + (t[2 i + 1] - t[2 i]) r`.
pub fn fold(t: &[E], r: E, out: &mut [E]) {
    #[inline(always)]
    fn go<V: Eight>(t: &[E], r: E, out: &mut [E]) {
        let r = by(all::<V>(factor(r)));
        map([t], [2], out, #[inline(always)] |[p]| unsafe {
            let (x, y) = (V::load(p, 2), V::load(p.add(1), 2));
            add(x, times(sub(y, x), &r))
        });
    }
    best!(go::<_>(t, r, out))
}

/// `out[i n + c] = t[2 i n + c] + (t[(2 i + 1) n + c] - t[2 i n + c]) r` for `c < n`.
pub fn fold_rows(t: &[E], n: usize, r: E, out: &mut [E]) {
    #[inline(always)]
    fn go<V: Eight>(t: &[E], n: usize, r: E, out: &mut [E]) {
        let r = by(all::<V>(factor(r)));
        assert!(t.len() == 2 * out.len() && out.len() % n == 0);
        for (o, t) in out.chunks_exact_mut(n).zip(t.chunks_exact(2 * n)) {
            let (x, y) = t.split_at(n);
            map([x, y], [1, 1], o, #[inline(always)] |[x, y]| unsafe {
                let (x, y) = (V::load(x, 1), V::load(y, 1));
                add(x, times(sub(y, x), &r))
            });
        }
    }
    best!(go::<_>(t, n, r, out))
}

/// `out[i] = t[i] + (to - t[i]) r`.
pub fn between(t: &[E], to: E, r: E, out: &mut [E]) {
    #[inline(always)]
    fn go<V: Eight>(t: &[E], to: E, r: E, out: &mut [E]) {
        let (to, r) = (all::<V>(to), by(all::<V>(factor(r))));
        map([t], [1], out, #[inline(always)] |[p]| {
            let x = unsafe { V::load(p, 1) };
            add(x, times(sub(to, x), &r))
        });
    }
    best!(go::<_>(t, to, r, out))
}

/// `high[i] = t[i] r`, and `t[i]` less that.
pub fn part(t: &mut [E], r: E, high: &mut [E]) {
    #[inline(always)]
    fn go<V: Eight>(t: &mut [E], r: E, high: &mut [E]) {
        let r = by(all::<V>(factor(r)));
        let whole = t.len() & !7;
        assert!(t.len() == high.len());
        for i in (0..whole).step_by(8) {
            unsafe {
                let x = V::load(t.as_ptr().add(i), 1);
                let h = times(x, &r);
                V::store(h, high.as_mut_ptr().add(i));
                V::store(sub(x, h), t.as_mut_ptr().add(i));
            }
        }
        if whole < t.len() {
            let (mut l, mut h) = (short(&t[whole..]), [E::ZERO; 8]);
            unsafe {
                let x = V::load(l.as_ptr(), 1);
                let y = times(x, &r);
                V::store(y, h.as_mut_ptr());
                V::store(sub(x, y), l.as_mut_ptr());
            }
            let rest = t.len() - whole;
            t[whole..].copy_from_slice(&l[..rest]);
            high[whole..].copy_from_slice(&h[..rest]);
        }
    }
    best!(go::<_>(t, r, high))
}

/// `out[i] = t[i] r`.
pub fn scaled(t: &[E], r: E, out: &mut [E]) {
    #[inline(always)]
    fn go<V: Eight>(t: &[E], r: E, out: &mut [E]) {
        let r = by(all::<V>(factor(r)));
        map([t], [1], out, #[inline(always)] |[p]| times(unsafe { V::load(p, 1) }, &r));
    }
    best!(go::<_>(t, r, out))
}

/// `w[i] += g e[i] + Σ_r by[r] low_r[i]`, for `low_r` the `r`-th row of `low`; `by` are factors.
pub fn weighted(w: &mut [E], e: &[E], g: E, by: &[E], low: &[u32]) {
    #[inline(always)]
    fn go<V: Eight>(w: &mut [E], e: &[E], g: E, by: &[E], low: &[u32]) {
        let n = w.len();
        assert!(n % 8 == 0 && e.len() == n && low.len() == by.len() * n);
        let g = self::by(all::<V>(factor(g)));
        let nothing = [V::all(0).split(); 6];
        for i in (0..n).step_by(8) {
            let mut sums = [V::none(); 6];
            for (r, two) in by.chunks(2).enumerate() {
                let at = |r: usize| unsafe { V::residues(low.as_ptr().add(r * n + i)) }.split();
                let (x, a) = (at(2 * r), split(all::<V>(two[0])));
                let (y, b) = if two.len() == 2 { (at(2 * r + 1), split(all::<V>(two[1]))) } else { (x, nothing) };
                for c in 0..6 {
                    sums[c] = V::more(sums[c], [(x, a[c]), (y, b[c])]);
                }
            }
            unsafe {
                let mut out = add(V::load(w.as_ptr().add(i), 1), times(V::load(e.as_ptr().add(i), 1), &g));
                for c in 0..6 {
                    out[c] = out[c].add(V::done(sums[c]));
                }
                V::store(out, w.as_mut_ptr().add(i));
            }
        }
    }
    let n = w.len();
    if n < 8 {
        for (i, (w, e)) in w.iter_mut().zip(e).enumerate() {
            *w = *w + g * *e + by.iter().zip(low.chunks_exact(n)).map(|(b, l)| plain(b.scale(l[i]))).sum();
        }
        return;
    }
    best!(go::<_>(w, e, g, by, low))
}

/// `Σ_i by[t][i] lines[i]` for each `t`, word by word.
pub fn combined(lines: &[Line], by: [&[u32]; 4]) -> [[u32; 16]; 4] {
    #[inline(always)]
    fn go<V: Eight>(lines: &[Line], by: [&[u32]; 4]) -> [[u32; 16]; 4] {
        let mut out = [[0; 16]; 4];
        let nothing = Line([0; 16]);
        for h in 0..2 {
            let mut sums = [V::none(); 4];
            for i in (0..lines.len()).step_by(2) {
                let at = |l: &Line| unsafe { V::residues(l.0.as_ptr().add(8 * h)) }.split();
                let (x, y) = (at(&lines[i]), at(lines.get(i + 1).unwrap_or(&nothing)));
                for t in 0..4 {
                    sums[t] = V::more(sums[t], [(x, V::all(by[t][i]).split()), (y, V::all(*by[t].get(i + 1).unwrap_or(&0)).split())]);
                }
            }
            for t in 0..4 {
                let mut e = [E::ZERO; 8];
                let zero = V::all(0);
                unsafe { V::store([V::done(sums[t]), zero, zero, zero, zero, zero], e.as_mut_ptr()) };
                // The sums lack a `2^32`.
                (0..8).for_each(|i| out[t][8 * h + i] = mul(e[i].0[0], R));
            }
        }
        out
    }
    assert!(by.iter().all(|b| b.len() == lines.len()));
    best!(go::<_>(lines, by))
}

/// `Σ_i f[2 i] w[2 i]` and `Σ_i (f[2 i + 1] - f[2 i]) (w[2 i + 1] - w[2 i])`.
pub fn round2(f: &[E], w: &[E]) -> [E; 2] {
    #[inline(always)]
    fn go<V: Eight>(f: &[E], w: &[E]) -> [E; 2] {
        assert!(f.len() == w.len() && f.len() % 2 == 0);
        let mut sums = [all::<V>(E::ZERO); 2];
        let mut last = [[E::ZERO; 16]; 2];
        for (f, w) in f.chunks(16).zip(w.chunks(16)) {
            let [f, w] = if f.len() == 16 { [f, w] } else { filled(&mut last, [f, w]) };
            let (f, w) = (f.as_ptr(), w.as_ptr());
            let (f0, f1, w0, w1) = unsafe { (V::load(f, 2), V::load(f.add(1), 2), V::load(w, 2), V::load(w.add(1), 2)) };
            sums[0] = add(sums[0], times(f0, &by(w0)));
            sums[1] = add(sums[1], times(sub(f1, f0), &by(sub(w1, w0))));
        }
        // Neither side was a factor's: the products lack a `2^32`.
        [factor(total(sums[0])), factor(total(sums[1]))]
    }
    best!(go::<_>(f, w))
}

/// `out[x] += Σ_i e[i] Π_c (lo_c[i] + x (hi_c[i] - lo_c[i]))` for each `x`, where factor `c` of the pair `i` is `f[(2 i) n + c]` and `f[(2 i + 1) n + c]`,
/// `n` factors a place.
pub fn products(f: &[E], n: usize, e: &[E], out: &mut [E]) {
    #[inline(always)]
    fn go<V: Eight>(f: &[E], n: usize, e: &[E], out: &mut [E]) {
        const MOST: usize = 16;
        assert!(f.len() == 2 * n * e.len() && (1..=MOST).contains(&n) && out.len() <= MOST);
        let mut sums = [all::<V>(E::ZERO); MOST];
        let mut last = vec![E::ZERO; if e.len() % 8 == 0 { 0 } else { 16 * n }];
        for (f, e) in f.chunks(16 * n).zip(e.chunks(8)) {
            let mut e8 = [E::ZERO; 8];
            e8[..e.len()].copy_from_slice(e);
            let f = if e.len() == 8 {
                f.as_ptr()
            } else {
                last[..f.len()].copy_from_slice(f);
                last.as_ptr()
            };
            let e = unsafe { V::load(e8.as_ptr(), 1) };
            let (mut x, mut d) = ([e; MOST], [e; MOST]);
            // Factors times `2^32`, so that a product of them all and `e` is as it is.
            for c in 0..n {
                unsafe {
                    x[c] = V::load(f.add(c), 2 * n);
                    d[c] = sub(V::load(f.add(n + c), 2 * n), x[c]);
                }
            }
            for sum in &mut sums[..out.len()] {
                let mut p = e;
                for c in 0..n {
                    p = times(p, &by(x[c]));
                    x[c] = add(x[c], d[c]);
                }
                *sum = add(*sum, p);
            }
        }
        for (o, s) in out.iter_mut().zip(sums) {
            *o = *o + total(s);
        }
    }
    best!(go::<_>(f, n, e, out))
}

/// `out[i] = Σ_c by[c] digits[64 i + c]`, of any bytes.
pub fn of_digits(digits: &[u8], by: &[E; 64], out: &mut [E]) {
    assert!(digits.len() == 64 * out.len());
    #[cfg(target_arch = "x86_64")]
    if crate::field::has_512() && is_x86_feature_detected!("avx512vnni") {
        return unsafe { dots(digits, by, out) };
    }
    for (o, digits) in out.iter_mut().zip(digits.as_chunks::<64>().0) {
        let mut s = crate::field::Sum6::default();
        digits.iter().zip(by).for_each(|(d, e)| s.add(e, *d as u64));
        *o = s.value();
    }
}

/// `of_digits` by products of bytes: a residue is four digits in base 256, from -128 to 127, and what they sum to stays far below `2^51`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512vl,avx512bw,avx512dq,avx512vnni,avx2")]
unsafe fn dots(digits: &[u8], by: &[E; 64], out: &mut [E]) {
    use std::arch::x86_64::*;
    let mut bytes = [[[0i8; 64]; 4]; 6];
    for (c, e) in by.iter().enumerate() {
        for l in 0..6 {
            let mut x = e.0[l] as i64;
            for b in 0..4 {
                let low = x as i8;
                bytes[l][b][c] = low;
                x = (x - low as i64) >> 8;
            }
            debug_assert!(x == 0, "a residue is below 127.5 * 2^24");
        }
    }
    let by: [[__m512i; 4]; 6] = bytes.map(|l| l.map(|b| unsafe { _mm512_loadu_si512(b.as_ptr().cast()) }));
    for (o, digits) in out.iter_mut().zip(digits.as_chunks::<64>().0) {
        let digits = unsafe { _mm512_loadu_si512(digits.as_ptr().cast()) };
        for (o, by) in o.0.iter_mut().zip(&by) {
            let s: [__m512i; 4] = std::array::from_fn(|b| _mm512_dpbusd_epi32(_mm512_setzero_si512(), digits, by[b]));
            // The four sums side by side.
            let x = _mm512_add_epi32(_mm512_unpacklo_epi32(s[0], s[1]), _mm512_unpackhi_epi32(s[0], s[1]));
            let y = _mm512_add_epi32(_mm512_unpacklo_epi32(s[2], s[3]), _mm512_unpackhi_epi32(s[2], s[3]));
            let z = _mm512_add_epi32(_mm512_unpacklo_epi64(x, y), _mm512_unpackhi_epi64(x, y));
            let z = _mm256_add_epi32(_mm512_castsi512_si256(z), _mm512_extracti64x4_epi64::<1>(z));
            let mut h = [0i32; 4];
            unsafe { _mm_storeu_si128(h.as_mut_ptr().cast(), _mm_add_epi32(_mm256_castsi256_si128(z), _mm256_extracti128_si256::<1>(z))) };
            let sum = h.iter().rev().fold(0i64, |s, h| (s << 8) + *h as i64);
            *o = ((sum + (P64 << 20) as i64) as u64 % P64) as u32;
        }
    }
}

/// What the cells' check sums, for `Z(t) = t (t - 1) (t - 2) (t - 3) (t - 4)`: the coefficients of `X, …, X^5` of
/// `Σ_i e[i] Z(u_i + X (v_i - u_i))`.
///
/// With `y = u - 2` it is `Z = y^5 - 5 y^3 + 4 y`, whose derivatives over the factorials are `5 y^4 - 15 y^2 + 4`, `5 y (2 y^2 - 3)`,
/// `5 (2 y^2 - 1)`, `5 y` and 1; and `e d^m` is a product more for each `m`.
#[derive(Clone, Copy)]
struct Lines<V: Eight>([Es<V>; 5]);

impl<V: Eight> Lines<V> {
    #[inline(always)]
    fn new() -> Self {
        Lines([all(E::ZERO); 5])
    }
    /// `u` and `v` are factors, `e` is not.
    #[inline(always)]
    fn add(&mut self, u: Es<V>, v: Es<V>, e: Es<V>) {
        V::apart(
            #[inline(always)]
            || {
                let d = by(sub(v, u));
                let y = plus(u, V::all(mul(P - 2, R)));
                let y2 = square(y);
                let y4 = square(y2);
                let twice = add(y2, y2);
                // `5 y^4 - 15 y^2 + 4 = 5 (y^4 - 3 y^2) + 4`
                let a = sub(y4, add(twice, y2));
                let a4 = add(a, a);
                let a = plus(add(add(a4, a4), a), V::all(mul(4, R)));
                let y = by(y);
                let e1 = times(e, &d);
                let e2 = times(e1, &d);
                let e3 = times(e2, &d);
                let e4 = times(e3, &d);
                let e5 = times(e4, &d);
                let s = &mut self.0;
                s[0] = add(s[0], times(e1, &by(a)));
                s[1] = add(s[1], times(times(e2, &y), &by(plus(twice, V::all(mul(P - 3, R))))));
                s[2] = add(s[2], times(e3, &by(plus(twice, V::all(mul(P - 1, R))))));
                s[3] = add(s[3], times(e4, &y));
                s[4] = add(s[4], e5);
            },
        )
    }
    #[inline(always)]
    fn done(self) -> [E; 5] {
        let [a, b, c, d, e] = self.0;
        let s = [total(a), total(b), total(c), total(d), total(e)];
        [s[0], s[1].scale(5), s[2].scale(5), s[3].scale(5), s[4]]
    }
}

/// The sums of the cells' check over the pairs of `t`, whose elements are factors: `u_i = t[2 i]`, `v_i = t[2 i + 1]`.
pub fn lines(t: &[E], e: &[E]) -> [E; 5] {
    #[inline(always)]
    fn go<V: Eight>(t: &[E], e: &[E]) -> [E; 5] {
        assert!(t.len() == 2 * e.len());
        let (mut sums, mut last) = (Lines::<V>::new(), [[E::ZERO; 16]; 2]);
        for (t, e) in t.chunks(16).zip(e.chunks(8)) {
            // Cells no equation reads are zero, and so are their folds.
            if t.iter().all(|x| *x == E::ZERO) {
                continue;
            }
            let [t, e] = if t.len() == 16 { [t, e] } else { filled(&mut last, [t, e]) };
            unsafe { sums.add(V::load(t.as_ptr(), 2), V::load(t.as_ptr().add(1), 2), V::load(e.as_ptr(), 1)) };
        }
        sums.done()
    }
    best!(go::<_>(t, e))
}

/// The same over the places of `u`, all of which have `v`.
pub fn lines_to(u: &[E], v: E, e: &[E]) -> [E; 5] {
    #[inline(always)]
    fn go<V: Eight>(u: &[E], v: E, e: &[E]) -> [E; 5] {
        assert!(u.len() == e.len());
        let (mut sums, mut last) = (Lines::<V>::new(), [[E::ZERO; 16]; 2]);
        for (u, e) in u.chunks(8).zip(e.chunks(8)) {
            let [u, e] = if u.len() == 8 { [u, e] } else { filled(&mut last, [u, e]) };
            unsafe { sums.add(V::load(u.as_ptr(), 1), all(v), V::load(e.as_ptr(), 1)) };
        }
        sums.done()
    }
    best!(go::<_>(u, v, e))
}

/// An element that is a factor, as it is.
pub fn plain(x: E) -> E {
    x.scale(inverse(R))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Elements among whose residues zero and the largest are common.
    fn sample(n: usize, seed: u64) -> Vec<E> {
        let mut s = seed;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            match s >> 61 {
                0 => 0,
                1..=3 => P - 1,
                _ => ((s >> 20) % P64) as u32,
            }
        };
        (0..n).map(|_| E(std::array::from_fn(|_| next()))).collect()
    }

    #[test]
    fn as_one_at_a_time() {
        for n in (1..20).chain([64, 100]) {
            let (t, w, e, r) = (sample(2 * n, 1), sample(2 * n, 2), sample(n, 3), sample(2, 4 + n as u64));
            let mut out = vec![E::ZERO; n];
            fold(&t, r[0], &mut out);
            assert!((0..n).all(|i| out[i] == t[2 * i] + (t[2 * i + 1] - t[2 * i]) * r[0]));
            fold_rows(&t, n, r[0], &mut out);
            assert!((0..n).all(|i| out[i] == t[i] + (t[n + i] - t[i]) * r[0]));
            between(&e, r[1], r[0], &mut out);
            assert!((0..n).all(|i| out[i] == e[i] + (r[1] - e[i]) * r[0]));
            scaled(&e, r[0], &mut out);
            assert!((0..n).all(|i| out[i] == e[i] * r[0]));
            let mut low = e.clone();
            part(&mut low, r[0], &mut out);
            assert!((0..n).all(|i| out[i] == e[i] * r[0] && low[i] == e[i] - out[i]));
            for n in [2, 4, 8, 64] {
                let (w, e, by, low) = (sample(n, 5), sample(n, 6), sample(2 * n - 1, 7), sample((2 * n - 1) * n, 8));
                let (mut out, low): (_, Vec<u32>) = (w.clone(), low.iter().map(|e| e.0[0]).collect());
                weighted(&mut out, &e, r[0], &by.iter().map(|b| factor(*b)).collect::<Vec<_>>(), &low);
                let sum = |i: usize| by.iter().zip(low.chunks_exact(n)).map(|(b, l)| b.scale(l[i])).sum::<E>();
                assert!((0..n).all(|i| out[i] == w[i] + r[0] * e[i] + sum(i)));
            }
            let two = [
                (0..n).map(|i| t[2 * i] * w[2 * i]).sum(),
                (0..n).map(|i| (t[2 * i + 1] - t[2 * i]) * (w[2 * i + 1] - w[2 * i])).sum(),
            ];
            assert_eq!(round2(&t, &w), two);

            let digits: Vec<u8> = (0..64 * n).map(|i| (i * i % 7) as u8).collect();
            let by: [E; 64] = sample(64, 10).try_into().unwrap();
            of_digits(&digits, &by, &mut out);
            assert!((0..n).all(|i| out[i] == (0..64).map(|c| by[c].scale(digits[64 * i + c] as u32)).sum()));
            for m in [1, 3, 12] {
                let f = sample(2 * n * m, 9);
                let mut sums = vec![E::ONE; m + 1];
                products(&f.iter().map(|x| factor(*x)).collect::<Vec<_>>(), m, &e, &mut sums);
                for (x, s) in sums.iter().enumerate() {
                    let at = |i: usize, c: usize| f[2 * i * m + c] + (f[(2 * i + 1) * m + c] - f[2 * i * m + c]).scale(x as u32);
                    assert_eq!(*s, E::ONE + (0..n).map(|i| (0..m).fold(e[i], |p, c| p * at(i, c))).sum());
                }
            }

            // The five sums, as the polynomial they are the coefficients of has its values.
            let z = |x: E| (0..5).fold(E::ONE, |p, c| p * (x - E::base(c)));
            let f: Vec<E> = t.iter().map(|x| factor(*x)).collect();
            assert!(f.iter().zip(&t).all(|(f, t)| plain(*f) == *t));
            let u: Vec<E> = f.iter().step_by(2).copied().collect();
            for (sums, to) in [(lines(&f, &e), None), (lines_to(&u, factor(r[1]), &e), Some(r[1]))] {
                for x in 1..7 {
                    let at = |i: usize, x: u32| t[2 * i] + (to.unwrap_or(t[2 * i + 1]) - t[2 * i]).scale(x);
                    let want: E = (0..n).map(|i| e[i] * (z(at(i, x)) - z(at(i, 0)))).sum();
                    assert_eq!(sums.iter().rev().fold(E::ZERO, |s, c| (s + *c).scale(x)), want);
                }
            }
        }
    }
}
