//! The base field `F_p`, `p = 2^61 - 2^54 + 1 = 127 * 2^54 + 1`.
//!
//! `p - 1 = 127 * 2^54`, so `F_p^*` has a cyclic subgroup of order `2^54`: radix-2 evaluation
//! domains up to `2^54` points. Elements are stored canonically (`< p`).
//!
//! Reduction uses no integer multiplication: `x = 2^61 u + 2^54 c1 + c0` and
//! `127 * 2^54 = -1 (mod p)` reduce `x` to `2^54 r + c0 - q` where the quotient `q` comes from a
//! shift-only division by 127 (see [`reduce122`]).

use core::fmt;
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

/// The modulus.
pub const P: u64 = (1 << 61) - (1 << 54) + 1;
/// `2 * P`.
pub const TWO_P: u64 = P << 1;
/// `(P - 1) / 2`, the largest non-negative centered residue.
pub const HALF_P: u64 = (P - 1) / 2;
const MASK54: u64 = (1 << 54) - 1;
const MASK61: u64 = (1 << 61) - 1;

/// The two-adicity of `p - 1`.
pub const TWO_ADICITY: usize = 54;

/// Reduce `x < 2^122` to `[0, p)` without multiplication.
///
/// With `x = 2^54 (128 u + c1) + c0` (`c1 < 2^7`, `c0 < 2^54`) and `s = u + c1`, the quotient
/// `q = u + floor(s / 127)` satisfies `x - q p = 2^54 (s - 127 floor(s/127)) + c0 - q`. The shift
/// cascade under-estimates `floor(s / 127)` by at most a small constant, which only enlarges the
/// remainder `r`; the result before the final conditional subtractions is in `[0, 6p)`.
#[inline(always)]
pub const fn reduce122(x: u128) -> u64 {
    debug_assert!(x < (1u128 << 122));
    let lo = x as u64;
    let c0 = lo & MASK54;
    let c1 = (lo >> 54) & 0x7f;
    let u = (x >> 61) as u64;
    let s = u.wrapping_add(c1);
    let t1 = s.wrapping_add(s >> 7);
    let t2 = t1.wrapping_add(t1 >> 14);
    let t3 = t2.wrapping_add(t2 >> 28);
    let q_sub = t3.wrapping_add(t3 >> 56) >> 7;
    let q = u.wrapping_add(q_sub);
    let r = s.wrapping_add(q_sub).wrapping_sub(q_sub << 7);
    let mut z = (r << 54).wrapping_add(c0).wrapping_add(TWO_P).wrapping_sub(q);
    if z >= TWO_P {
        z = z.wrapping_sub(TWO_P);
    }
    if z >= TWO_P {
        z = z.wrapping_sub(TWO_P);
    }
    if z >= P {
        z = z.wrapping_sub(P);
    }
    z
}

/// Reduce any `x < 2^128`: fold `2^61 = 2^54 - 1 (mod p)` once, then [`reduce122`].
#[inline(always)]
pub const fn reduce128(x: u128) -> u64 {
    let h = x >> 61;
    reduce122((x & MASK61 as u128).wrapping_add(h << 54).wrapping_sub(h))
}

/// Canonical `(a + b) mod P` for canonical `a, b < P`.
#[inline(always)]
pub const fn add_raw(a: u64, b: u64) -> u64 {
    debug_assert!(a < P && b < P);
    let s = a.wrapping_add(b);
    if s >= P { s.wrapping_sub(P) } else { s }
}

/// Canonical `(a - b) mod P` for canonical `a, b < P`.
#[inline(always)]
pub const fn sub_raw(a: u64, b: u64) -> u64 {
    debug_assert!(a < P && b < P);
    if a >= b { a.wrapping_sub(b) } else { a.wrapping_add(P).wrapping_sub(b) }
}

/// Canonical `-a mod P` for canonical `a < P`.
#[inline(always)]
pub const fn neg_raw(a: u64) -> u64 {
    debug_assert!(a < P);
    if a == 0 { 0 } else { P.wrapping_sub(a) }
}

/// Canonical `(a * b) mod P` for canonical `a, b < P`.
#[inline(always)]
pub const fn mul_raw(a: u64, b: u64) -> u64 {
    debug_assert!(a < P && b < P);
    reduce122((a as u128).wrapping_mul(b as u128))
}

/// Canonical embedding `v mod P` for any `i64` (including `i64::MIN`).
#[inline(always)]
pub const fn from_i64_raw(v: i64) -> u64 {
    if v >= 0 {
        reduce122(v as u128)
    } else {
        neg_raw(reduce122(v.unsigned_abs() as u128))
    }
}

/// Canonical embedding `v mod P` for any `i128` (including `i128::MIN`).
#[inline(always)]
pub const fn from_i128_raw(v: i128) -> u64 {
    let r = reduce128(v.unsigned_abs());
    if v < 0 && r != 0 { P.wrapping_sub(r) } else { r }
}

/// Centered signed representative in `[-(P - 1)/2, (P - 1)/2]` for canonical `v < P`.
#[inline(always)]
pub const fn to_centered_raw(v: u64) -> i64 {
    debug_assert!(v < P);
    if v > HALF_P {
        -((P.wrapping_sub(v)) as i64)
    } else {
        v as i64
    }
}

/// An element of `F_p`, canonical.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Fp(u64);

impl Fp {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);
    pub const TWO: Self = Self(2);
    /// `2^-1 mod P`.
    pub const INV_2: Self = Self((P + 1) / 2);
    /// `6^-1 mod P`.
    pub const INV_6: Self = Self::new(6).inverse();
    /// A generator of `F_p^*` (checked in tests: `3^((p-1)/2) != 1` and `3^((p-1)/127) != 1`).
    pub const GENERATOR: Self = Self(3);
    /// Bytes of a canonical encoding.
    pub const BYTES: usize = 8;

    /// Reduce an arbitrary `u64`.
    #[inline(always)]
    pub const fn new(x: u64) -> Self {
        Self(reduce122(x as u128))
    }

    /// Accept only a canonical value.
    #[inline]
    pub const fn from_canonical(x: u64) -> Option<Self> {
        if x < P { Some(Self(x)) } else { None }
    }

    #[inline(always)]
    pub const fn value(self) -> u64 {
        self.0
    }

    #[inline(always)]
    pub const fn from_u128(x: u128) -> Self {
        Self(reduce128(x))
    }

    /// Canonical embedding of any `i64` (including `i64::MIN`).
    #[inline(always)]
    pub const fn from_i64(v: i64) -> Self {
        Self(from_i64_raw(v))
    }

    /// Canonical embedding of any `i128` (including `i128::MIN`).
    #[inline(always)]
    pub const fn from_i128(v: i128) -> Self {
        Self(from_i128_raw(v))
    }

    /// Centered signed representative in `[-(P - 1)/2, (P - 1)/2]`.
    #[inline(always)]
    pub const fn to_centered_i64(self) -> i64 {
        to_centered_raw(self.0)
    }

    #[inline(always)]
    pub const fn add_c(self, rhs: Self) -> Self {
        Self(add_raw(self.0, rhs.0))
    }

    #[inline(always)]
    pub const fn sub_c(self, rhs: Self) -> Self {
        Self(sub_raw(self.0, rhs.0))
    }

    #[inline(always)]
    pub const fn neg_c(self) -> Self {
        Self(neg_raw(self.0))
    }

    #[inline(always)]
    pub const fn mul_c(self, rhs: Self) -> Self {
        Self(mul_raw(self.0, rhs.0))
    }

    /// Overwrite `self` with [`Self::ZERO`] using a volatile write and compiler fence.
    #[inline]
    pub fn zeroize_in_place(&mut self) {
        // SAFETY: `self` is a valid, aligned, writable `&mut Self`.
        unsafe { core::ptr::write_volatile(self, Self::ZERO) };
        core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    }

    pub const fn pow(self, mut e: u64) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        while e > 0 {
            if e & 1 == 1 {
                acc = acc.mul_c(base);
            }
            base = base.mul_c(base);
            e >>= 1;
        }
        acc
    }

    /// `self^-1`, with `0^-1 = 0`, via binary extended GCD exploiting `P = 127 * 2^54 + 1`.
    ///
    /// Because `P ≡ 1 (mod 2^k)` for every `1 <= k <= 54`, dividing any canonical `x < P` by `2^k`
    /// modulo `P` needs only one `u128` multiply-add and right shift with zero post-reduction.
    pub const fn inverse(self) -> Self {
        #[inline(always)]
        const fn div_pow2_le54(x: u64, k: u32) -> u64 {
            let mask = (1u64 << k) - 1;
            let lo = x & mask;
            if lo == 0 {
                x >> k
            } else {
                let m = (1u64 << k) - lo;
                ((x as u128 + (m as u128) * (P as u128)) >> k) as u64
            }
        }
        #[inline(always)]
        const fn div_pow2(mut x: u64, mut k: u32) -> u64 {
            if k == 0 {
                return x;
            }
            if k > 54 {
                x = div_pow2_le54(x, 54);
                k -= 54;
            }
            div_pow2_le54(x, k)
        }

        let mut u = self.0;
        if u <= 1 {
            return self;
        }
        let mut v = P;
        let mut x1 = 1u64;
        let mut x2 = 0u64;
        let tz = u.trailing_zeros();
        if tz > 0 {
            u >>= tz;
            x1 = div_pow2(x1, tz);
        }
        while u != v {
            if u > v {
                u -= v;
                x1 = if x1 >= x2 { x1 - x2 } else { x1 + P - x2 };
                let k = u.trailing_zeros();
                u >>= k;
                x1 = div_pow2(x1, k);
            } else {
                v -= u;
                x2 = if x2 >= x1 { x2 - x1 } else { x2 + P - x1 };
                let k = v.trailing_zeros();
                v >>= k;
                x2 = div_pow2(x2, k);
            }
        }
        Self(x1)
    }

    const TWO_ADIC_GENERATORS: [Fp; TWO_ADICITY + 1] = {
        let mut roots = [Fp::ONE; TWO_ADICITY + 1];
        let mut root = Fp::GENERATOR.pow(127);
        let mut i = TWO_ADICITY + 1;
        while i > 0 {
            i -= 1;
            roots[i] = root;
            root = root.mul_c(root);
        }
        roots
    };

    /// A primitive `2^log_n`-th root of unity.
    pub const fn two_adic_generator(log_n: usize) -> Self {
        assert!(log_n <= TWO_ADICITY);
        Self::TWO_ADIC_GENERATORS[log_n]
    }

    #[inline]
    pub const fn to_bytes(self) -> [u8; 8] {
        self.0.to_le_bytes()
    }

    /// Strict decoding: rejects `>= p`.
    #[inline]
    pub const fn from_bytes(bytes: &[u8; 8]) -> Option<Self> {
        Self::from_canonical(u64::from_le_bytes(*bytes))
    }
}

impl fmt::Debug for Fp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl From<u64> for Fp {
    fn from(x: u64) -> Self {
        Self::new(x)
    }
}

impl From<bool> for Fp {
    fn from(b: bool) -> Self {
        Self(b as u64)
    }
}

impl Add for Fp {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        self.add_c(rhs)
    }
}

impl Sub for Fp {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        self.sub_c(rhs)
    }
}

impl Mul for Fp {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_c(rhs)
    }
}

impl Neg for Fp {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        self.neg_c()
    }
}

impl AddAssign for Fp {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl SubAssign for Fp {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}

impl MulAssign for Fp {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl core::iter::Sum for Fp {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, Add::add)
    }
}

impl core::iter::Product for Fp {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ONE, Mul::mul)
    }
}

/// `sum a_i b_i` with one reduction per 64 products: `64 (p-1)^2 < 2^128`.
pub fn dot(a: &[Fp], b: &[Fp]) -> Fp {
    assert_eq!(a.len(), b.len());
    let mut total = Fp::ZERO;
    for (ca, cb) in a.chunks(64).zip(b.chunks(64)) {
        let mut acc = 0u128;
        for (x, y) in ca.iter().zip(cb) {
            acc = acc.wrapping_add((x.0 as u128).wrapping_mul(y.0 as u128));
        }
        total += Fp::from_u128(acc);
    }
    total
}

/// Pair products over `Fp` with one reduction per 64 pairs (`64 (p-1)^2 < 2^128`).
pub(crate) fn pair_products_fp(a: &[Fp], b: &[Fp]) -> [Fp; 3] {
    assert!(a.len() == b.len() && a.len().is_multiple_of(2));
    let mut total = [Fp::ZERO; 3];
    for (ca, cb) in a.chunks(128).zip(b.chunks(128)) {
        let (mut s0, mut s1, mut s2) = (0u128, 0u128, 0u128);
        for (p, q) in ca.chunks_exact(2).zip(cb.chunks_exact(2)) {
            s0 = s0.wrapping_add((p[0].0 as u128).wrapping_mul(q[0].0 as u128));
            s1 = s1.wrapping_add((p[1].0 as u128).wrapping_mul(q[1].0 as u128));
            let da = p[1].sub_c(p[0]).0 as u128;
            let db = q[1].sub_c(q[0]).0 as u128;
            s2 = s2.wrapping_add(da.wrapping_mul(db));
        }
        total[0] += Fp::from_u128(s0);
        total[1] += Fp::from_u128(s1);
        total[2] += Fp::from_u128(s2);
    }
    total
}

/// `[sum a_{2j} b_{2j}, sum (a_{2j+1} - a_{2j}) (b_{2j+1} - b_{2j})]` over `Fp`.
pub(crate) fn pair_products_c02_fp(a: &[Fp], b: &[Fp]) -> [Fp; 2] {
    assert!(a.len() == b.len() && a.len().is_multiple_of(2));
    let mut total = [Fp::ZERO; 2];
    for (ca, cb) in a.chunks(128).zip(b.chunks(128)) {
        let (mut s0, mut s2) = (0u128, 0u128);
        for (p, q) in ca.chunks_exact(2).zip(cb.chunks_exact(2)) {
            s0 = s0.wrapping_add((p[0].0 as u128).wrapping_mul(q[0].0 as u128));
            let da = p[1].sub_c(p[0]).0 as u128;
            let db = q[1].sub_c(q[0]).0 as u128;
            s2 = s2.wrapping_add(da.wrapping_mul(db));
        }
        total[0] += Fp::from_u128(s0);
        total[1] += Fp::from_u128(s2);
    }
    total
}

/// Maximum cached NTT stage `log_len` (`2^28` domain = `2^27` twiddles max; stages above this
/// fall back to on-the-fly computation).
#[cfg(feature = "std")]
const MAX_CACHED_NTT_LOG_LEN: usize = 28;

/// Precomputed NTT twiddle table `[1, w, w^2, ..., w^(2^(log_len - 1) - 1)]` for stage size
/// `2^log_len`, computed once per stage and cached lock-free for all threads.
#[cfg(feature = "std")]
pub fn ntt_twiddles(log_len: usize) -> &'static [Fp] {
    use std::sync::OnceLock;
    static CACHE: [OnceLock<Vec<Fp>>; MAX_CACHED_NTT_LOG_LEN + 1] =
        [const { OnceLock::new() }; MAX_CACHED_NTT_LOG_LEN + 1];
    assert!((1..=MAX_CACHED_NTT_LOG_LEN).contains(&log_len), "unsupported cached log_len {log_len}");
    CACHE[log_len].get_or_init(|| {
        let half = 1usize << (log_len - 1);
        let w_len = Fp::two_adic_generator(log_len);
        // Never enter the work-stealing `rayon` pool inside `OnceLock::get_or_init`: if multiple
        // pool workers call `ntt_twiddles(log_len)` concurrently (e.g. `domain::encode` when
        // `2^s >= threads`), work-stealing from inside `get_or_init` would steal a sibling task
        // that re-enters the same `OnceLock` on the initializing thread and deadlock.
        if half < (1 << 18) || crate::par::threads() <= 1 {
            let mut tw = Vec::with_capacity(half);
            let mut cur = Fp::ONE;
            for _ in 0..half {
                tw.push(cur);
                cur *= w_len;
            }
            tw
        } else {
            let workers = crate::par::threads().min(half >> 15).max(1);
            let chunk_len = half.div_ceil(workers);
            let mut tw = vec![Fp::ZERO; half];
            std::thread::scope(|s| {
                for (k, chunk) in tw.chunks_mut(chunk_len).enumerate() {
                    let off = k * chunk_len;
                    s.spawn(move || {
                        let mut cur = w_len.pow(off as u64);
                        for slot in chunk {
                            *slot = cur;
                            cur *= w_len;
                        }
                    });
                }
            });
            tw
        }
    })
}

/// In-place radix-2 NTT (natural order in, natural order out) of length `2^k` over the
/// subgroup generated by `Fp::two_adic_generator(k)`.
#[cfg(feature = "std")]
pub fn ntt(values: &mut [Fp]) {
    let n = values.len();
    assert!(n.is_power_of_two());
    bit_reverse_permute(values);
    let mut len = 2;
    let mut log_len = 1usize;
    while len <= n {
        let half = len / 2;
        let twiddles = ntt_twiddles(log_len);
        if n >= (1 << 14) && n / len >= 2 {
            let blocks = n / len;
            let min_blocks = (1usize << 13).div_ceil(len).max(1);
            crate::par::for_each_chunk_mut(values, min_blocks * len, |_, part| {
                for chunk in part.chunks_exact_mut(len) {
                    let (lo, hi) = chunk.split_at_mut(half);
                    for ((a, b), &w) in lo.iter_mut().zip(hi.iter_mut()).zip(twiddles) {
                        let t = *b * w;
                        *b = *a - t;
                        *a += t;
                    }
                }
            });
            let _ = blocks;
        } else if n >= (1 << 14) && half >= (1 << 13) {
            for chunk in values.chunks_exact_mut(len) {
                let (lo, hi) = chunk.split_at_mut(half);
                let workers = crate::par::threads().min(half.div_ceil(1 << 13)).max(1);
                let seg = half.div_ceil(workers);
                crate::par::pool().install(|| {
                    use rayon::prelude::*;
                    lo.par_chunks_mut(seg)
                        .zip(hi.par_chunks_mut(seg))
                        .enumerate()
                        .for_each(|(widx, (lp, hp))| {
                            let tw = &twiddles[widx * seg..widx * seg + lp.len()];
                            for ((a, b), &w) in lp.iter_mut().zip(hp.iter_mut()).zip(tw) {
                                let t = *b * w;
                                *b = *a - t;
                                *a += t;
                            }
                        });
                });
            }
        } else {
            for chunk in values.chunks_exact_mut(len) {
                let (lo, hi) = chunk.split_at_mut(half);
                for ((a, b), &w) in lo.iter_mut().zip(hi.iter_mut()).zip(twiddles) {
                    let t = *b * w;
                    *b = *a - t;
                    *a += t;
                }
            }
        }
        len <<= 1;
        log_len += 1;
    }
}

/// In-place radix-2 NTT (natural order in, natural order out) of length `2^k` over the
/// subgroup generated by `Fp::two_adic_generator(k)`.
///
/// Zero-alloc sequential fallback: twiddles are computed on the fly (`w^j` by repeated
/// multiplication) instead of read from the cached tables of the `std` build.
#[cfg(not(feature = "std"))]
pub fn ntt(values: &mut [Fp]) {
    let n = values.len();
    assert!(n.is_power_of_two());
    bit_reverse_permute(values);
    let mut len = 2;
    let mut log_len = 1usize;
    while len <= n {
        let half = len / 2;
        let w_len = Fp::two_adic_generator(log_len);
        for chunk in values.chunks_exact_mut(len) {
            let (lo, hi) = chunk.split_at_mut(half);
            let mut w = Fp::ONE;
            for (a, b) in lo.iter_mut().zip(hi.iter_mut()) {
                let t = *b * w;
                *b = *a - t;
                *a += t;
                w *= w_len;
            }
        }
        len <<= 1;
        log_len += 1;
    }
}

/// Inverse of [`ntt`].
pub fn intt(values: &mut [Fp]) {
    let n = values.len();
    ntt(values);
    values[1..].reverse();
    let n_inv = Fp::new(n as u64).inverse();
    for v in values.iter_mut() {
        *v *= n_inv;
    }
}

/// Bit-reversal permutation of a power-of-two slice.
pub fn bit_reverse_permute<T>(values: &mut [T]) {
    let n = values.len();
    if n <= 2 {
        return;
    }
    let shift = usize::BITS - n.trailing_zeros();
    for i in 0..n {
        let j = i.reverse_bits() >> shift;
        if i < j {
            values.swap(i, j);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rng::SplitMix64;

    #[test]
    fn reduction_matches_modulo() {
        let mut rng = SplitMix64::new(1);
        let edges = [0u128, 1, P as u128 - 1, P as u128, TWO_P as u128, (P as u128 - 1) * (P as u128 - 1)];
        for &x in &edges {
            assert_eq!(reduce122(x) as u128, x % P as u128, "{x}");
        }
        for _ in 0..200_000 {
            let x = rng.next_u128() >> 6;
            assert_eq!(reduce122(x) as u128, x % P as u128);
            let y = rng.next_u128();
            assert_eq!(reduce128(y) as u128, y % P as u128);
        }
        assert_eq!(reduce128(u128::MAX) as u128, u128::MAX % P as u128);
        for k in 0..=6u128 {
            let x = (k * P as u128) * (P as u128 - 1);
            if x >> 122 == 0 {
                assert_eq!(reduce122(x) as u128, x % P as u128);
            }
        }
    }

    #[test]
    fn generator_and_roots() {
        let g = Fp::GENERATOR;
        assert_ne!(g.pow((P - 1) / 2), Fp::ONE);
        assert_ne!(g.pow((P - 1) / 127), Fp::ONE);
        let w = Fp::two_adic_generator(TWO_ADICITY);
        assert_ne!(w.pow(1 << (TWO_ADICITY - 1)), Fp::ONE);
        assert_eq!(w.pow(1 << TWO_ADICITY), Fp::ONE);
    }

    #[test]
    fn canonical_decoding_rejects_overflow() {
        assert!(Fp::from_bytes(&(P - 1).to_le_bytes()).is_some());
        assert!(Fp::from_bytes(&P.to_le_bytes()).is_none());
        assert!(Fp::from_bytes(&u64::MAX.to_le_bytes()).is_none());
    }

    #[test]
    fn inverse_egcd_matches_fermat_edges_and_random() {
        let mut edges = vec![0u64, 1, 2, 3, 4, P - 1, P - 2, P - 3];
        for shift in 0..61 {
            let v = 1u64 << shift;
            if v < P {
                edges.push(v);
                edges.push(P - v);
            }
        }
        for v in edges {
            let a = Fp::from_canonical(v).unwrap();
            assert_eq!(a.inverse(), a.pow(P - 2), "edge v={v}");
        }
        let mut rng = SplitMix64::new(0x1234_5678);
        for _ in 0..100_000 {
            let a = rng.fp();
            let inv = a.inverse();
            assert_eq!(inv, a.pow(P - 2));
            assert_eq!(a * inv, if a == Fp::ZERO { Fp::ZERO } else { Fp::ONE });
        }
    }

    #[test]
    fn field_laws_and_dot() {
        let mut rng = SplitMix64::new(2);
        for _ in 0..1000 {
            let (a, b) = (rng.fp(), rng.fp());
            assert_eq!(a * a.inverse(), if a == Fp::ZERO { Fp::ZERO } else { Fp::ONE });
            assert_eq!((a - b) + b, a);
            assert_eq!(-(-a), a);
        }
        let xs: Vec<Fp> = (0..300).map(|_| rng.fp()).collect();
        let ys: Vec<Fp> = (0..300).map(|_| rng.fp()).collect();
        let naive = xs.iter().zip(&ys).fold(Fp::ZERO, |s, (x, y)| s + *x * *y);
        assert_eq!(dot(&xs, &ys), naive);
    }

    #[test]
    fn ntt_is_evaluation() {
        let mut rng = SplitMix64::new(3);
        let coeffs: Vec<Fp> = (0..16).map(|_| rng.fp()).collect();
        let mut evals = coeffs.clone();
        ntt(&mut evals);
        let w = Fp::two_adic_generator(4);
        for (i, e) in evals.iter().enumerate() {
            let x = w.pow(i as u64);
            let direct = coeffs.iter().rev().fold(Fp::ZERO, |acc, c| acc * x + *c);
            assert_eq!(*e, direct);
        }
        intt(&mut evals);
        assert_eq!(evals, coeffs);
    }
}
