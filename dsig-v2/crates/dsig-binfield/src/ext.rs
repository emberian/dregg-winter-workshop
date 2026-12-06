//! The 320-bit binary challenge field `E = GF(2^64)[Y] / (Y^5 + Y^2 + 1)`, `|E| = 2^320`.
//!
//! Irreducibility: `Y^5 + Y^2 + 1` is irreducible over `GF(2)`, and `gcd(5, 64) = 1`, so it
//! stays irreducible over `GF(2^64)` (verified directly via Rabin's test in unit tests).
//! Multiplication uses 15 carryless `u64 x u64 -> u128` products accumulated by XOR, folds
//! `Y^5 = Y^2 + 1` in `u128`, and reduces modulo `X^64 + X^4 + X^3 + X + 1` five times.

use core::fmt;
use core::ops::{Add, AddAssign, BitXor, BitXorAssign, Mul, MulAssign, Neg, Sub, SubAssign};
use std::sync::OnceLock;

#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
use crate::clmul::{SimdLevel, simd_level};
use crate::clmul::{clmul_u64, clmul_window};
use crate::gf64::{GF2_64, reduce128};

/// Encoded byte width of a [`BinExt`] element (`5 * 8 = 40` bytes).
pub const BIN_EXT_BYTES: usize = 40;

/// Exact `log2 |E|` in bits (`320.0`).
pub const BIN_FIELD_BITS: f64 = 320.0;

/// An element `c0 + c1 Y + c2 Y^2 + c3 Y^3 + c4 Y^4` of `GF(2^320)`.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct BinExt(pub [GF2_64; 5]);

impl fmt::Debug for BinExt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "BinExt({:?})", self.0.map(|x| x.0))
    }
}

#[inline(always)]
fn fold_y5_unreduced(c: [u128; 9]) -> [u128; 5] {
    // Y^5 = Y^2 + 1; Y^6 = Y^3 + Y; Y^7 = Y^4 + Y^2; Y^8 = Y^3 + Y^2 + 1.
    [
        c[0] ^ c[5] ^ c[8],
        c[1] ^ c[6],
        c[2] ^ c[5] ^ c[7] ^ c[8],
        c[3] ^ c[6] ^ c[8],
        c[4] ^ c[7],
    ]
}

/// The 15-product Karatsuba over `GF(2^64)[Y]/(Y^5+Y^2+1)` on 64-bit words, folded, unreduced.
#[inline(always)]
fn karatsuba5(a: &[GF2_64; 5], b: &[GF2_64; 5], clmul: impl Fn(u64, u64) -> u128) -> [u128; 5] {
    let a = [a[0].0, a[1].0, a[2].0, a[3].0, a[4].0];
    let b = [b[0].0, b[1].0, b[2].0, b[3].0, b[4].0];
    let d = [clmul(a[0], b[0]), clmul(a[1], b[1]), clmul(a[2], b[2]), clmul(a[3], b[3]), clmul(a[4], b[4])];
    let k = |i: usize, j: usize| clmul(a[i] ^ a[j], b[i] ^ b[j]) ^ d[i] ^ d[j];
    fold_y5_unreduced([
        d[0],
        k(0, 1),
        k(0, 2) ^ d[1],
        k(0, 3) ^ k(1, 2),
        k(0, 4) ^ k(1, 3) ^ d[2],
        k(1, 4) ^ k(2, 3),
        k(2, 4) ^ d[3],
        k(3, 4),
        d[4],
    ])
}

// ================================================================================================
// Carryless backends, and the element and slice kernels written once over them
// ================================================================================================

/// A carryless-multiply backend. `Acc` holds the five unreduced 128-bit coefficients of a product
/// after folding `Y^5 = Y^2 + 1`, or an XOR-sum of such products: products are added unreduced and
/// [`Backend::reduce`] reduces each coefficient once. The methods are `#[inline(always)]` and run
/// only inside the backend's `#[target_feature]` entry points (`kernels!`), which supply the ISA.
trait Backend {
    type Acc: Copy;
    unsafe fn zero() -> Self::Acc;
    unsafe fn add(x: Self::Acc, y: Self::Acc) -> Self::Acc;
    /// `a * b` (15 carryless products).
    unsafe fn mul(a: &BinExt, b: &BinExt) -> Self::Acc;
    /// `a * s` for `s` in `GF(2^64)` (5 carryless products).
    unsafe fn mul_gf64(a: &BinExt, s: u64) -> Self::Acc;
    /// `a^2` (5 carryless squares; the cross terms vanish in characteristic two).
    unsafe fn square(a: &BinExt) -> Self::Acc;
    /// Each coefficient modulo `X^64 + X^4 + X^3 + X + 1`.
    unsafe fn reduce(x: Self::Acc) -> BinExt;
}

#[inline(always)]
fn xor_limbs(a: &BinExt, b: &BinExt) -> BinExt {
    BinExt(core::array::from_fn(|k| GF2_64(a.0[k].0 ^ b.0[k].0)))
}

#[inline(always)]
unsafe fn mul_with<K: Backend>(a: &BinExt, b: &BinExt) -> BinExt {
    unsafe { K::reduce(K::mul(a, b)) }
}

#[inline(always)]
unsafe fn mul_gf64_with<K: Backend>(a: &BinExt, s: GF2_64) -> BinExt {
    unsafe { K::reduce(K::mul_gf64(a, s.0)) }
}

#[inline(always)]
unsafe fn square_with<K: Backend>(a: &BinExt) -> BinExt {
    unsafe { K::reduce(K::square(a)) }
}

#[inline(always)]
unsafe fn dot_with<K: Backend>(a: &[BinExt], b: &[BinExt]) -> BinExt {
    unsafe {
        let mut acc = K::zero();
        for (x, y) in a.iter().zip(b) {
            acc = K::add(acc, K::mul(x, y));
        }
        K::reduce(acc)
    }
}

#[inline(always)]
unsafe fn dot_gf64_with<K: Backend>(a: &[BinExt], b: &[GF2_64]) -> BinExt {
    unsafe {
        let mut acc = K::zero();
        for (x, y) in a.iter().zip(b) {
            acc = K::add(acc, K::mul_gf64(x, y.0));
        }
        K::reduce(acc)
    }
}

#[inline(always)]
unsafe fn pair_products_with<K: Backend>(a: &[BinExt], b: &[BinExt]) -> [BinExt; 3] {
    unsafe {
        let (mut c0, mut c1, mut c2) = (K::zero(), K::zero(), K::zero());
        for (p, q) in a.chunks_exact(2).zip(b.chunks_exact(2)) {
            c0 = K::add(c0, K::mul(&p[0], &q[0]));
            c1 = K::add(c1, K::mul(&p[1], &q[1]));
            c2 = K::add(c2, K::mul(&xor_limbs(&p[0], &p[1]), &xor_limbs(&q[0], &q[1])));
        }
        [K::reduce(c0), K::reduce(c1), K::reduce(c2)]
    }
}

#[inline(always)]
unsafe fn fold_with<K: Backend>(src: &[BinExt], r: BinExt, dst: &mut [BinExt]) {
    unsafe {
        for (out, p) in dst.iter_mut().zip(src.chunks_exact(2)) {
            *out = xor_limbs(&p[0], &K::reduce(K::mul(&r, &xor_limbs(&p[0], &p[1]))));
        }
    }
}

#[inline(always)]
unsafe fn scale_with<K: Backend>(s: BinExt, src: &[BinExt], dst: &mut [BinExt]) {
    unsafe {
        for (out, x) in dst.iter_mut().zip(src) {
            *out = K::reduce(K::mul(&s, x));
        }
    }
}

#[inline(always)]
unsafe fn mul_add_with<K: Backend>(s: BinExt, src: &[BinExt], dst: &mut [BinExt]) {
    unsafe {
        for (out, x) in dst.iter_mut().zip(src) {
            *out = xor_limbs(out, &K::reduce(K::mul(&s, x)));
        }
    }
}

#[inline(always)]
unsafe fn pair_products_c02_with<K: Backend>(a: &[BinExt], b: &[BinExt]) -> [BinExt; 2] {
    unsafe {
        let (mut c0, mut c2) = (K::zero(), K::zero());
        for (p, q) in a.chunks_exact(2).zip(b.chunks_exact(2)) {
            c0 = K::add(c0, K::mul(&p[0], &q[0]));
            c2 = K::add(c2, K::mul(&xor_limbs(&p[0], &p[1]), &xor_limbs(&q[0], &q[1])));
        }
        [K::reduce(c0), K::reduce(c2)]
    }
}

#[inline(always)]
unsafe fn pair_products_c02_gf64_with<K: Backend>(a: &[BinExt], b: &[GF2_64]) -> [BinExt; 2] {
    unsafe {
        let (mut c0, mut c2) = (K::zero(), K::zero());
        for (p, q) in a.chunks_exact(2).zip(b.chunks_exact(2)) {
            c0 = K::add(c0, K::mul_gf64(&p[0], q[0].0));
            c2 = K::add(c2, K::mul_gf64(&xor_limbs(&p[0], &p[1]), q[0].0 ^ q[1].0));
        }
        [K::reduce(c0), K::reduce(c2)]
    }
}

#[inline(always)]
unsafe fn pair_dot_diff_with<K: Backend>(
    a0: &[BinExt],
    a1: &[BinExt],
    b0: &[BinExt],
    b1: &[BinExt],
) -> [BinExt; 2] {
    unsafe {
        let (mut c0, mut c2) = (K::zero(), K::zero());
        for i in 0..a0.len() {
            c0 = K::add(c0, K::mul(&a0[i], &b0[i]));
            c2 = K::add(c2, K::mul(&xor_limbs(&a0[i], &a1[i]), &xor_limbs(&b0[i], &b1[i])));
        }
        [K::reduce(c0), K::reduce(c2)]
    }
}

#[inline(always)]
unsafe fn pair_dot_diff_gf64_with<K: Backend>(
    a0: &[BinExt],
    a1: &[BinExt],
    b0: &[GF2_64],
    b1: &[GF2_64],
) -> [BinExt; 2] {
    unsafe {
        let (mut c0, mut c2) = (K::zero(), K::zero());
        for i in 0..a0.len() {
            c0 = K::add(c0, K::mul_gf64(&a0[i], b0[i].0));
            c2 = K::add(c2, K::mul_gf64(&xor_limbs(&a0[i], &a1[i]), b0[i].0 ^ b1[i].0));
        }
        [K::reduce(c0), K::reduce(c2)]
    }
}

#[inline(always)]
unsafe fn weighted_pair_products_with<K: Backend>(
    w: &[BinExt],
    a: &[BinExt],
    b: &[BinExt],
) -> [BinExt; 2] {
    unsafe {
        let (mut c0, mut c2) = (K::zero(), K::zero());
        for ((wj, p), q) in w.iter().zip(a.chunks_exact(2)).zip(b.chunks_exact(2)) {
            let v0 = K::reduce(K::mul(&p[0], &q[0]));
            let v2 = K::reduce(K::mul(&xor_limbs(&p[0], &p[1]), &xor_limbs(&q[0], &q[1])));
            c0 = K::add(c0, K::mul(wj, &v0));
            c2 = K::add(c2, K::mul(wj, &v2));
        }
        [K::reduce(c0), K::reduce(c2)]
    }
}

#[inline(always)]
unsafe fn fold_gf64_with<K: Backend>(src: &[GF2_64], r: BinExt, dst: &mut [BinExt]) {
    unsafe {
        for (out, p) in dst.iter_mut().zip(src.chunks_exact(2)) {
            let mut v = K::reduce(K::mul_gf64(&r, p[0].0 ^ p[1].0));
            v.0[0].0 ^= p[0].0;
            *out = v;
        }
    }
}

#[inline(always)]
unsafe fn fold_pair_with<K: Backend>(src0: &[BinExt], src1: &[BinExt], r: BinExt, dst: &mut [BinExt]) {
    unsafe {
        for i in 0..dst.len() {
            dst[i] = xor_limbs(&src0[i], &K::reduce(K::mul(&r, &xor_limbs(&src0[i], &src1[i]))));
        }
    }
}

#[inline(always)]
unsafe fn fold_pair_gf64_with<K: Backend>(src0: &[GF2_64], src1: &[GF2_64], r: BinExt, dst: &mut [BinExt]) {
    unsafe {
        for i in 0..dst.len() {
            let mut v = K::reduce(K::mul_gf64(&r, src0[i].0 ^ src1[i].0));
            v.0[0].0 ^= src0[i].0;
            dst[i] = v;
        }
    }
}

/// The entry points of one backend: every kernel instantiated under its `#[target_feature]`.
macro_rules! kernels {
    ($m:ident, $backend:ty $(, $feature:literal)?) => {
        mod $m {
            use super::*;

            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn mul(a: &BinExt, b: &BinExt) -> BinExt {
                unsafe { mul_with::<$backend>(a, b) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn mul_gf64(a: &BinExt, s: GF2_64) -> BinExt {
                unsafe { mul_gf64_with::<$backend>(a, s) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn square(a: &BinExt) -> BinExt {
                unsafe { square_with::<$backend>(a) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn dot(a: &[BinExt], b: &[BinExt]) -> BinExt {
                unsafe { dot_with::<$backend>(a, b) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn dot_gf64(a: &[BinExt], b: &[GF2_64]) -> BinExt {
                unsafe { dot_gf64_with::<$backend>(a, b) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn pair_products(a: &[BinExt], b: &[BinExt]) -> [BinExt; 3] {
                unsafe { pair_products_with::<$backend>(a, b) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn fold(src: &[BinExt], r: BinExt, dst: &mut [BinExt]) {
                unsafe { fold_with::<$backend>(src, r, dst) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn scale(s: BinExt, src: &[BinExt], dst: &mut [BinExt]) {
                unsafe { scale_with::<$backend>(s, src, dst) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn mul_add(s: BinExt, src: &[BinExt], dst: &mut [BinExt]) {
                unsafe { mul_add_with::<$backend>(s, src, dst) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn pair_products_c02(a: &[BinExt], b: &[BinExt]) -> [BinExt; 2] {
                unsafe { pair_products_c02_with::<$backend>(a, b) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn pair_products_c02_gf64(a: &[BinExt], b: &[GF2_64]) -> [BinExt; 2] {
                unsafe { pair_products_c02_gf64_with::<$backend>(a, b) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn pair_dot_diff(a0: &[BinExt], a1: &[BinExt], b0: &[BinExt], b1: &[BinExt]) -> [BinExt; 2] {
                unsafe { pair_dot_diff_with::<$backend>(a0, a1, b0, b1) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn pair_dot_diff_gf64(a0: &[BinExt], a1: &[BinExt], b0: &[GF2_64], b1: &[GF2_64]) -> [BinExt; 2] {
                unsafe { pair_dot_diff_gf64_with::<$backend>(a0, a1, b0, b1) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn weighted_pair_products(w: &[BinExt], a: &[BinExt], b: &[BinExt]) -> [BinExt; 2] {
                unsafe { weighted_pair_products_with::<$backend>(w, a, b) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn fold_gf64(src: &[GF2_64], r: BinExt, dst: &mut [BinExt]) {
                unsafe { fold_gf64_with::<$backend>(src, r, dst) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn fold_pair(src0: &[BinExt], src1: &[BinExt], r: BinExt, dst: &mut [BinExt]) {
                unsafe { fold_pair_with::<$backend>(src0, src1, r, dst) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn fold_pair_gf64(src0: &[GF2_64], src1: &[GF2_64], r: BinExt, dst: &mut [BinExt]) {
                unsafe { fold_pair_gf64_with::<$backend>(src0, src1, r, dst) }
            }
        }
    };
}

/// Run a kernel on the best backend of this CPU (detected once, see [`simd_level`]).
macro_rules! dispatch {
    ($f:ident($($arg:expr),*)) => {{
        #[cfg(target_arch = "x86_64")]
        match simd_level() {
            // SAFETY: VPCLMULQDQ and AVX2 were detected.
            SimdLevel::VpclmulAvx2 => return unsafe { vpclmul::$f($($arg),*) },
            // SAFETY: PCLMULQDQ and AVX2 were detected.
            SimdLevel::PclmulAvx2 => return unsafe { pclmul_avx2::$f($($arg),*) },
            // SAFETY: PCLMULQDQ was detected.
            SimdLevel::Pclmul => return unsafe { pclmul::$f($($arg),*) },
            SimdLevel::Portable => {}
        }
        #[cfg(target_arch = "aarch64")]
        if simd_level() == SimdLevel::ArmPmull {
            // SAFETY: PMULL was detected.
            return unsafe { pmull::$f($($arg),*) };
        }
        // SAFETY: the portable backend needs no CPU feature.
        unsafe { portable::$f($($arg),*) }
    }};
}

/// Software carryless products ([`clmul_window`]) and reductions ([`reduce128`]).
struct Portable;

impl Backend for Portable {
    type Acc = [u128; 5];
    #[inline(always)]
    unsafe fn zero() -> Self::Acc {
        [0; 5]
    }
    #[inline(always)]
    unsafe fn add(x: Self::Acc, y: Self::Acc) -> Self::Acc {
        core::array::from_fn(|k| x[k] ^ y[k])
    }
    #[inline(always)]
    unsafe fn mul(a: &BinExt, b: &BinExt) -> Self::Acc {
        karatsuba5(&a.0, &b.0, clmul_window)
    }
    #[inline(always)]
    unsafe fn mul_gf64(a: &BinExt, s: u64) -> Self::Acc {
        a.0.map(|c| clmul_window(c.0, s))
    }
    #[inline(always)]
    unsafe fn square(a: &BinExt) -> Self::Acc {
        let s = a.0.map(|c| clmul_window(c.0, c.0));
        [s[0] ^ s[4], s[3], s[1] ^ s[4], s[3] ^ s[4], s[2]]
    }
    #[inline(always)]
    unsafe fn reduce(x: Self::Acc) -> BinExt {
        BinExt(x.map(|v| GF2_64(reduce128(v))))
    }
}

kernels!(portable, Portable);

#[cfg(target_arch = "x86_64")]
mod x86_simd {
    use core::arch::x86_64::*;

    use super::{Backend, BinExt, GF2_64};
    use crate::gf64::MOD_POLY_LOW;

    /// Two coefficients `a = (h_a X^64 + l_a)` and `b` reduced by shifts, with no carryless
    /// multiply: `h X^64 = g (X^4 + X^3 + X + 1)` with `g = h + (h >> 63) + (h >> 61) + (h >> 60)`
    /// (the bits `h (X^4 + X^3 + X)` pushes past `X^63`, folded once more; they stay below `X^8`).
    /// Returns `[r_a, r_b]`.
    #[inline]
    #[target_feature(enable = "sse2")]
    fn reduce_pair_shifts(a: __m128i, b: __m128i) -> __m128i {
        let l = _mm_unpacklo_epi64(a, b);
        let h = _mm_unpackhi_epi64(a, b);
        let g = _mm_xor_si128(
            _mm_xor_si128(h, _mm_srli_epi64::<63>(h)),
            _mm_xor_si128(_mm_srli_epi64::<61>(h), _mm_srli_epi64::<60>(h)),
        );
        let lg = _mm_xor_si128(l, g);
        let g1 = _mm_xor_si128(_mm_slli_epi64::<1>(g), _mm_slli_epi64::<3>(g));
        _mm_xor_si128(_mm_xor_si128(lg, g1), _mm_slli_epi64::<4>(g))
    }

    /// The five coefficients of an `Acc` reduced by [`reduce_pair_shifts`].
    #[inline]
    #[target_feature(enable = "sse2")]
    fn reduce5_shifts(x: &[__m128i; 5]) -> BinExt {
        let r01 = reduce_pair_shifts(x[0], x[1]);
        let r23 = reduce_pair_shifts(x[2], x[3]);
        let r4 = reduce_pair_shifts(x[4], x[4]);
        let mut out = [0u64; 6];
        // SAFETY: three 16-byte stores at lanes 0, 2 and 4 of a 6-lane array.
        unsafe {
            _mm_storeu_si128(out.as_mut_ptr().cast(), r01);
            _mm_storeu_si128(out.as_mut_ptr().add(2).cast(), r23);
            _mm_storeu_si128(out.as_mut_ptr().add(4).cast(), r4);
        }
        BinExt([GF2_64(out[0]), GF2_64(out[1]), GF2_64(out[2]), GF2_64(out[3]), GF2_64(out[4])])
    }

    #[inline]
    #[target_feature(enable = "pclmulqdq")]
    fn reduce_xmm(x: __m128i) -> GF2_64 {
        let poly = _mm_set_epi64x(0, MOD_POLY_LOW as i64);
        let t1 = _mm_clmulepi64_si128::<0x01>(x, poly);
        let t2 = _mm_clmulepi64_si128::<0x01>(t1, poly);
        GF2_64(_mm_cvtsi128_si64(_mm_xor_si128(_mm_xor_si128(x, t1), t2)) as u64)
    }

    /// Core 15-mul Karatsuba over `GF(2^64)[Y]/(Y^5+Y^2+1)` entirely in XMM registers:
    /// loads directly into XMM (zero GP->XMM transfers), forms all 10 sums with 5 vector XORs,
    /// and uses the GF(2)-cancelled 19-XOR recombination tree.
    macro_rules! mul_unreduced_xmm_body {
        ($a:expr, $b:expr) => {{
            // SAFETY: `a` and `b` are `&[GF2_64; 5]` (40 bytes), `GF2_64` is `#[repr(transparent)]` over `u64`.
            let (a01, a23, a4) = unsafe {
                let ptr = $a.as_ptr().cast::<u64>();
                (
                    _mm_loadu_si128(ptr.cast()),
                    _mm_loadu_si128(ptr.add(2).cast()),
                    _mm_loadl_epi64(ptr.add(4).cast()),
                )
            };
            let (b01, b23, b4) = unsafe {
                let ptr = $b.as_ptr().cast::<u64>();
                (
                    _mm_loadu_si128(ptr.cast()),
                    _mm_loadu_si128(ptr.add(2).cast()),
                    _mm_loadl_epi64(ptr.add(4).cast()),
                )
            };

            let d0 = _mm_clmulepi64_si128::<0x00>(a01, b01);
            let d1 = _mm_clmulepi64_si128::<0x11>(a01, b01);
            let d2 = _mm_clmulepi64_si128::<0x00>(a23, b23);
            let d3 = _mm_clmulepi64_si128::<0x11>(a23, b23);
            let d4 = _mm_clmulepi64_si128::<0x00>(a4, b4);

            let a32 = _mm_shuffle_epi32::<0x4E>(a23);
            let b32 = _mm_shuffle_epi32::<0x4E>(b23);
            let a44 = _mm_unpacklo_epi64(a4, a4);
            let b44 = _mm_unpacklo_epi64(b4, b4);

            let ax_01_23 = _mm_xor_si128(_mm_unpacklo_epi64(a01, a23), _mm_unpackhi_epi64(a01, a23));
            let bx_01_23 = _mm_xor_si128(_mm_unpacklo_epi64(b01, b23), _mm_unpackhi_epi64(b01, b23));
            let ax_02_13 = _mm_xor_si128(a01, a23);
            let bx_02_13 = _mm_xor_si128(b01, b23);
            let ax_03_12 = _mm_xor_si128(a01, a32);
            let bx_03_12 = _mm_xor_si128(b01, b32);
            let ax_04_14 = _mm_xor_si128(a01, a44);
            let bx_04_14 = _mm_xor_si128(b01, b44);
            let ax_24_34 = _mm_xor_si128(a23, a44);
            let bx_24_34 = _mm_xor_si128(b23, b44);

            let p01 = _mm_clmulepi64_si128::<0x00>(ax_01_23, bx_01_23);
            let p23 = _mm_clmulepi64_si128::<0x11>(ax_01_23, bx_01_23);
            let p02 = _mm_clmulepi64_si128::<0x00>(ax_02_13, bx_02_13);
            let p13 = _mm_clmulepi64_si128::<0x11>(ax_02_13, bx_02_13);
            let p03 = _mm_clmulepi64_si128::<0x00>(ax_03_12, bx_03_12);
            let p12 = _mm_clmulepi64_si128::<0x11>(ax_03_12, bx_03_12);
            let p04 = _mm_clmulepi64_si128::<0x00>(ax_04_14, bx_04_14);
            let p14 = _mm_clmulepi64_si128::<0x11>(ax_04_14, bx_04_14);
            let p24 = _mm_clmulepi64_si128::<0x00>(ax_24_34, bx_24_34);
            let p34 = _mm_clmulepi64_si128::<0x11>(ax_24_34, bx_24_34);

            let d01 = _mm_xor_si128(d0, d1);
            let d23 = _mm_xor_si128(d2, d3);
            let d0123 = _mm_xor_si128(d01, d23);
            let p14_23 = _mm_xor_si128(p14, p23);

            [
                _mm_xor_si128(p14_23, d0123),
                _mm_xor_si128(_mm_xor_si128(p01, p24), _mm_xor_si128(d0123, d4)),
                _mm_xor_si128(_mm_xor_si128(p02, p34), _mm_xor_si128(p14_23, _mm_xor_si128(d0, d4))),
                _mm_xor_si128(_mm_xor_si128(p03, p12), _mm_xor_si128(p24, d01)),
                _mm_xor_si128(_mm_xor_si128(p04, p13), _mm_xor_si128(p34, _mm_xor_si128(d01, d2))),
            ]
        }};
    }

    #[inline]
    #[target_feature(enable = "pclmulqdq")]
    fn mul_unreduced_xmm(a: &[GF2_64; 5], b: &[GF2_64; 5]) -> [__m128i; 5] {
        mul_unreduced_xmm_body!(a, b)
    }

    #[inline]
    #[target_feature(enable = "pclmulqdq,avx2")]
    fn mul_unreduced_xmm_avx2(a: &[GF2_64; 5], b: &[GF2_64; 5]) -> [__m128i; 5] {
        mul_unreduced_xmm_body!(a, b)
    }

    /// Reduce all five coefficients with VEX 128-bit shifts (no YMM transition / `vzeroupper`
    /// overhead and exact 16-byte store-to-load forwarding on Zen 3 / Skylake).
    #[inline]
    #[target_feature(enable = "avx2")]
    fn reduce5_shifts_avx2(x: &[__m128i; 5]) -> BinExt {
        #[inline]
        #[target_feature(enable = "avx2")]
        fn red2(a: __m128i, b: __m128i) -> __m128i {
            let l = _mm_unpacklo_epi64(a, b);
            let h = _mm_unpackhi_epi64(a, b);
            let g = _mm_xor_si128(
                _mm_xor_si128(h, _mm_srli_epi64::<63>(h)),
                _mm_xor_si128(_mm_srli_epi64::<61>(h), _mm_srli_epi64::<60>(h)),
            );
            let lg = _mm_xor_si128(l, g);
            let g1 = _mm_xor_si128(_mm_slli_epi64::<1>(g), _mm_slli_epi64::<3>(g));
            _mm_xor_si128(_mm_xor_si128(lg, g1), _mm_slli_epi64::<4>(g))
        }
        let mut out = [0u64; 5];
        // SAFETY: two 16-byte stores into `out[0..4]` and one 64-bit extract into `out[4]`.
        unsafe {
            let r01 = red2(x[0], x[1]);
            let r23 = red2(x[2], x[3]);
            let r4 = red2(x[4], x[4]);
            _mm_storeu_si128(out.as_mut_ptr().cast(), r01);
            _mm_storeu_si128(out.as_mut_ptr().add(2).cast(), r23);
            out[4] = _mm_cvtsi128_si64(r4) as u64;
        }
        BinExt([GF2_64(out[0]), GF2_64(out[1]), GF2_64(out[2]), GF2_64(out[3]), GF2_64(out[4])])
    }

    /// `PCLMULQDQ` on 128-bit registers: one coefficient per register.
    pub(super) struct Pclmul;

    impl Backend for Pclmul {
        type Acc = [__m128i; 5];
        #[inline(always)]
        unsafe fn zero() -> Self::Acc {
            unsafe { [_mm_setzero_si128(); 5] }
        }
        #[inline(always)]
        unsafe fn add(x: Self::Acc, y: Self::Acc) -> Self::Acc {
            unsafe {
                [
                    _mm_xor_si128(x[0], y[0]),
                    _mm_xor_si128(x[1], y[1]),
                    _mm_xor_si128(x[2], y[2]),
                    _mm_xor_si128(x[3], y[3]),
                    _mm_xor_si128(x[4], y[4]),
                ]
            }
        }
        #[inline(always)]
        unsafe fn mul(a: &BinExt, b: &BinExt) -> Self::Acc {
            unsafe { mul_unreduced_xmm(&a.0, &b.0) }
        }
        #[inline(always)]
        unsafe fn mul_gf64(a: &BinExt, s: u64) -> Self::Acc {
            unsafe {
                let vs = _mm_set1_epi64x(s as i64);
                let a01 = _mm_set_epi64x(a.0[1].0 as i64, a.0[0].0 as i64);
                let a23 = _mm_set_epi64x(a.0[3].0 as i64, a.0[2].0 as i64);
                let a4 = _mm_set_epi64x(0, a.0[4].0 as i64);
                [
                    _mm_clmulepi64_si128::<0x00>(a01, vs),
                    _mm_clmulepi64_si128::<0x11>(a01, vs),
                    _mm_clmulepi64_si128::<0x00>(a23, vs),
                    _mm_clmulepi64_si128::<0x11>(a23, vs),
                    _mm_clmulepi64_si128::<0x00>(a4, vs),
                ]
            }
        }
        #[inline(always)]
        unsafe fn square(a: &BinExt) -> Self::Acc {
            unsafe {
                let a01 = _mm_set_epi64x(a.0[1].0 as i64, a.0[0].0 as i64);
                let a23 = _mm_set_epi64x(a.0[3].0 as i64, a.0[2].0 as i64);
                let a4 = _mm_set_epi64x(0, a.0[4].0 as i64);
                let s0 = _mm_clmulepi64_si128::<0x00>(a01, a01);
                let s1 = _mm_clmulepi64_si128::<0x11>(a01, a01);
                let s2 = _mm_clmulepi64_si128::<0x00>(a23, a23);
                let s3 = _mm_clmulepi64_si128::<0x11>(a23, a23);
                let s4 = _mm_clmulepi64_si128::<0x00>(a4, a4);
                [_mm_xor_si128(s0, s4), s3, _mm_xor_si128(s1, s4), _mm_xor_si128(s3, s4), s2]
            }
        }
        #[inline(always)]
        unsafe fn reduce(x: Self::Acc) -> BinExt {
            unsafe { reduce5_shifts(&x) }
        }
    }

    /// VEX 3-operand `PCLMULQDQ` + 256-bit `AVX2` shift reduction (optimal on Zen 2/3 & Haswell–Comet Lake).
    pub(super) struct PclmulAvx2;

    impl Backend for PclmulAvx2 {
        type Acc = [__m128i; 5];
        #[inline(always)]
        unsafe fn zero() -> Self::Acc {
            unsafe { [_mm_setzero_si128(); 5] }
        }
        #[inline(always)]
        unsafe fn add(x: Self::Acc, y: Self::Acc) -> Self::Acc {
            unsafe {
                [
                    _mm_xor_si128(x[0], y[0]),
                    _mm_xor_si128(x[1], y[1]),
                    _mm_xor_si128(x[2], y[2]),
                    _mm_xor_si128(x[3], y[3]),
                    _mm_xor_si128(x[4], y[4]),
                ]
            }
        }
        #[inline(always)]
        unsafe fn mul(a: &BinExt, b: &BinExt) -> Self::Acc {
            unsafe { mul_unreduced_xmm_avx2(&a.0, &b.0) }
        }
        #[inline(always)]
        unsafe fn mul_gf64(a: &BinExt, s: u64) -> Self::Acc {
            unsafe {
                let ptr = a.0.as_ptr().cast::<u64>();
                let vs = _mm_set1_epi64x(s as i64);
                let a01 = _mm_loadu_si128(ptr.cast());
                let a23 = _mm_loadu_si128(ptr.add(2).cast());
                let a4 = _mm_loadl_epi64(ptr.add(4).cast());
                [
                    _mm_clmulepi64_si128::<0x00>(a01, vs),
                    _mm_clmulepi64_si128::<0x11>(a01, vs),
                    _mm_clmulepi64_si128::<0x00>(a23, vs),
                    _mm_clmulepi64_si128::<0x11>(a23, vs),
                    _mm_clmulepi64_si128::<0x00>(a4, vs),
                ]
            }
        }
        #[inline(always)]
        unsafe fn square(a: &BinExt) -> Self::Acc {
            unsafe {
                let ptr = a.0.as_ptr().cast::<u64>();
                let a01 = _mm_loadu_si128(ptr.cast());
                let a23 = _mm_loadu_si128(ptr.add(2).cast());
                let a4 = _mm_loadl_epi64(ptr.add(4).cast());
                let s0 = _mm_clmulepi64_si128::<0x00>(a01, a01);
                let s1 = _mm_clmulepi64_si128::<0x11>(a01, a01);
                let s2 = _mm_clmulepi64_si128::<0x00>(a23, a23);
                let s3 = _mm_clmulepi64_si128::<0x11>(a23, a23);
                let s4 = _mm_clmulepi64_si128::<0x00>(a4, a4);
                [_mm_xor_si128(s0, s4), s3, _mm_xor_si128(s1, s4), _mm_xor_si128(s3, s4), s2]
            }
        }
        #[inline(always)]
        unsafe fn reduce(x: Self::Acc) -> BinExt {
            unsafe { reduce5_shifts_avx2(&x) }
        }
    }

    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    fn reduce_ymm(v: __m256i) -> (GF2_64, GF2_64) {
        let poly2 = _mm256_set_epi64x(0, MOD_POLY_LOW as i64, 0, MOD_POLY_LOW as i64);
        let t1 = _mm256_clmulepi64_epi128::<0x01>(v, poly2);
        let t2 = _mm256_clmulepi64_epi128::<0x01>(t1, poly2);
        let red = _mm256_xor_si256(_mm256_xor_si256(v, t1), t2);
        (GF2_64(_mm256_extract_epi64::<0>(red) as u64), GF2_64(_mm256_extract_epi64::<2>(red) as u64))
    }

    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    fn mul_unreduced_ymm(a: &[GF2_64; 5], b: &[GF2_64; 5]) -> (__m256i, __m256i, __m128i) {
        let (a0, a1, a2, a3, a4) = (a[0].0 as i64, a[1].0 as i64, a[2].0 as i64, a[3].0 as i64, a[4].0 as i64);
        let (b0, b1, b2, b3, b4) = (b[0].0 as i64, b[1].0 as i64, b[2].0 as i64, b[3].0 as i64, b[4].0 as i64);

        let d01 = _mm256_clmulepi64_epi128::<0x00>(_mm256_set_epi64x(0, a1, 0, a0), _mm256_set_epi64x(0, b1, 0, b0));
        let d23 = _mm256_clmulepi64_epi128::<0x00>(_mm256_set_epi64x(0, a3, 0, a2), _mm256_set_epi64x(0, b3, 0, b2));
        let d4_p01 = _mm256_clmulepi64_epi128::<0x00>(
            _mm256_set_epi64x(0, a0 ^ a1, 0, a4),
            _mm256_set_epi64x(0, b0 ^ b1, 0, b4),
        );
        let p02_03 = _mm256_clmulepi64_epi128::<0x00>(
            _mm256_set_epi64x(0, a0 ^ a3, 0, a0 ^ a2),
            _mm256_set_epi64x(0, b0 ^ b3, 0, b0 ^ b2),
        );
        let p04_12 = _mm256_clmulepi64_epi128::<0x00>(
            _mm256_set_epi64x(0, a1 ^ a2, 0, a0 ^ a4),
            _mm256_set_epi64x(0, b1 ^ b2, 0, b0 ^ b4),
        );
        let p13_14 = _mm256_clmulepi64_epi128::<0x00>(
            _mm256_set_epi64x(0, a1 ^ a4, 0, a1 ^ a3),
            _mm256_set_epi64x(0, b1 ^ b4, 0, b1 ^ b3),
        );
        let p23_24 = _mm256_clmulepi64_epi128::<0x00>(
            _mm256_set_epi64x(0, a2 ^ a4, 0, a2 ^ a3),
            _mm256_set_epi64x(0, b2 ^ b4, 0, b2 ^ b3),
        );
        let p34 = _mm_clmulepi64_si128::<0x00>(_mm_set_epi64x(0, a3 ^ a4), _mm_set_epi64x(0, b3 ^ b4));

        let d0 = _mm256_castsi256_si128(d01);
        let d1 = _mm256_extracti128_si256::<1>(d01);
        let d2 = _mm256_castsi256_si128(d23);
        let d3 = _mm256_extracti128_si256::<1>(d23);
        let d4 = _mm256_castsi256_si128(d4_p01);
        let k01 = _mm_xor_si128(_mm256_extracti128_si256::<1>(d4_p01), _mm_xor_si128(d0, d1));
        let k02 = _mm_xor_si128(_mm256_castsi256_si128(p02_03), _mm_xor_si128(d0, d2));
        let k03 = _mm_xor_si128(_mm256_extracti128_si256::<1>(p02_03), _mm_xor_si128(d0, d3));
        let k04 = _mm_xor_si128(_mm256_castsi256_si128(p04_12), _mm_xor_si128(d0, d4));
        let k12 = _mm_xor_si128(_mm256_extracti128_si256::<1>(p04_12), _mm_xor_si128(d1, d2));
        let k13 = _mm_xor_si128(_mm256_castsi256_si128(p13_14), _mm_xor_si128(d1, d3));
        let k14 = _mm_xor_si128(_mm256_extracti128_si256::<1>(p13_14), _mm_xor_si128(d1, d4));
        let k23 = _mm_xor_si128(_mm256_castsi256_si128(p23_24), _mm_xor_si128(d2, d3));
        let k24 = _mm_xor_si128(_mm256_extracti128_si256::<1>(p23_24), _mm_xor_si128(d2, d4));
        let k34 = _mm_xor_si128(p34, _mm_xor_si128(d3, d4));

        let c5 = _mm_xor_si128(k14, k23);
        let c6 = _mm_xor_si128(k24, d3);
        let c58 = _mm_xor_si128(c5, d4);

        let u0 = _mm_xor_si128(d0, c58);
        let u1 = _mm_xor_si128(k01, c6);
        let u2 = _mm_xor_si128(_mm_xor_si128(_mm_xor_si128(k02, d1), c58), k34);
        let u3 = _mm_xor_si128(_mm_xor_si128(_mm_xor_si128(k03, k12), c6), d4);
        let u4 = _mm_xor_si128(_mm_xor_si128(_mm_xor_si128(k04, k13), d2), k34);
        (_mm256_set_m128i(u1, u0), _mm256_set_m128i(u3, u2), u4)
    }

    /// `VPCLMULQDQ` on 256-bit registers: coefficients `(0, 1)` and `(2, 3)` paired, 4 alone.
    pub(super) struct Vpclmul;

    impl Backend for Vpclmul {
        type Acc = (__m256i, __m256i, __m128i);
        #[inline(always)]
        unsafe fn zero() -> Self::Acc {
            unsafe { (_mm256_setzero_si256(), _mm256_setzero_si256(), _mm_setzero_si128()) }
        }
        #[inline(always)]
        unsafe fn add(x: Self::Acc, y: Self::Acc) -> Self::Acc {
            unsafe { (_mm256_xor_si256(x.0, y.0), _mm256_xor_si256(x.1, y.1), _mm_xor_si128(x.2, y.2)) }
        }
        #[inline(always)]
        unsafe fn mul(a: &BinExt, b: &BinExt) -> Self::Acc {
            unsafe { mul_unreduced_ymm(&a.0, &b.0) }
        }
        #[inline(always)]
        unsafe fn mul_gf64(a: &BinExt, s: u64) -> Self::Acc {
            unsafe {
                let sv = _mm256_set_epi64x(0, s as i64, 0, s as i64);
                let a01 = _mm256_set_epi64x(0, a.0[1].0 as i64, 0, a.0[0].0 as i64);
                let a23 = _mm256_set_epi64x(0, a.0[3].0 as i64, 0, a.0[2].0 as i64);
                (
                    _mm256_clmulepi64_epi128::<0x00>(a01, sv),
                    _mm256_clmulepi64_epi128::<0x00>(a23, sv),
                    _mm_clmulepi64_si128::<0x00>(_mm_set_epi64x(0, a.0[4].0 as i64), _mm256_castsi256_si128(sv)),
                )
            }
        }
        #[inline(always)]
        unsafe fn square(a: &BinExt) -> Self::Acc {
            unsafe {
                let v01 = _mm256_set_epi64x(0, a.0[1].0 as i64, 0, a.0[0].0 as i64);
                let v23 = _mm256_set_epi64x(0, a.0[3].0 as i64, 0, a.0[2].0 as i64);
                let s01 = _mm256_clmulepi64_epi128::<0x00>(v01, v01);
                let s23 = _mm256_clmulepi64_epi128::<0x00>(v23, v23);
                let a4 = _mm_set_epi64x(0, a.0[4].0 as i64);
                let s4 = _mm_clmulepi64_si128::<0x00>(a4, a4);
                let s0 = _mm256_castsi256_si128(s01);
                let s1 = _mm256_extracti128_si256::<1>(s01);
                let s2 = _mm256_castsi256_si128(s23);
                let s3 = _mm256_extracti128_si256::<1>(s23);
                (
                    _mm256_set_m128i(s3, _mm_xor_si128(s0, s4)),
                    _mm256_set_m128i(_mm_xor_si128(s3, s4), _mm_xor_si128(s1, s4)),
                    s2,
                )
            }
        }
        #[inline(always)]
        unsafe fn reduce(x: Self::Acc) -> BinExt {
            unsafe {
                let (r0, r1) = reduce_ymm(x.0);
                let (r2, r3) = reduce_ymm(x.1);
                BinExt([r0, r1, r2, r3, reduce_xmm(x.2)])
            }
        }
    }
}

#[cfg(target_arch = "x86_64")]
kernels!(pclmul, x86_simd::Pclmul, "pclmulqdq");
#[cfg(target_arch = "x86_64")]
kernels!(pclmul_avx2, x86_simd::PclmulAvx2, "pclmulqdq,avx2");
#[cfg(target_arch = "x86_64")]
kernels!(vpclmul, x86_simd::Vpclmul, "vpclmulqdq,avx2");

#[cfg(target_arch = "aarch64")]
mod arm_simd {
    use core::arch::aarch64::vmull_p64;

    use super::{Backend, BinExt, GF2_64, karatsuba5};
    use crate::gf64::reduce128;

    /// `PMULL` (`vmull_p64`) products with scalar reductions.
    pub(super) struct Pmull;

    impl Backend for Pmull {
        type Acc = [u128; 5];
        #[inline(always)]
        unsafe fn zero() -> Self::Acc {
            [0; 5]
        }
        #[inline(always)]
        unsafe fn add(x: Self::Acc, y: Self::Acc) -> Self::Acc {
            core::array::from_fn(|k| x[k] ^ y[k])
        }
        #[inline(always)]
        unsafe fn mul(a: &BinExt, b: &BinExt) -> Self::Acc {
            karatsuba5(&a.0, &b.0, |x, y| unsafe { vmull_p64(x, y) })
        }
        #[inline(always)]
        unsafe fn mul_gf64(a: &BinExt, s: u64) -> Self::Acc {
            a.0.map(|c| unsafe { vmull_p64(c.0, s) })
        }
        #[inline(always)]
        unsafe fn square(a: &BinExt) -> Self::Acc {
            let s = a.0.map(|c| unsafe { vmull_p64(c.0, c.0) });
            [s[0] ^ s[4], s[3], s[1] ^ s[4], s[3] ^ s[4], s[2]]
        }
        #[inline(always)]
        unsafe fn reduce(x: Self::Acc) -> BinExt {
            BinExt(x.map(|v| GF2_64(reduce128(v))))
        }
    }
}

#[cfg(target_arch = "aarch64")]
kernels!(pmull, arm_simd::Pmull, "aes");

impl BinExt {
    pub const ZERO: Self = Self([GF2_64::ZERO; 5]);
    pub const ONE: Self = Self([
        GF2_64::ONE,
        GF2_64::ZERO,
        GF2_64::ZERO,
        GF2_64::ZERO,
        GF2_64::ZERO,
    ]);
    pub const Y: Self = Self([
        GF2_64::ZERO,
        GF2_64::ONE,
        GF2_64::ZERO,
        GF2_64::ZERO,
        GF2_64::ZERO,
    ]);

    #[inline(always)]
    pub const fn from_gf64(c: GF2_64) -> Self {
        Self([c, GF2_64::ZERO, GF2_64::ZERO, GF2_64::ZERO, GF2_64::ZERO])
    }

    #[inline(always)]
    pub const fn from_bit(bit: bool) -> Self {
        if bit { Self::ONE } else { Self::ZERO }
    }

    /// Multiply by a `GF(2^64)` scalar (5 carryless muls).
    #[inline(always)]
    pub fn mul_gf64(self, s: GF2_64) -> Self {
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtScalarMul, 1);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 5);
        dispatch!(mul_gf64(&self, s))
    }

    /// `self * c` for a polynomial `c` in `GF(2)[X]` of degree below 8 (a small evaluation node):
    /// shifted copies of each limb, with the at most seven bits above `X^63` folded back by
    /// `X^64 = X^4 + X^3 + X + 1`. No carryless multiply.
    #[inline(always)]
    fn mul_small(self, c: u64) -> Self {
        debug_assert!(c < 1 << 8);
        let (mut lo, mut hi) = ([0u64; 5], [0u64; 5]);
        let mut m = c;
        while m != 0 {
            let k = m.trailing_zeros();
            for l in 0..5 {
                lo[l] ^= self.0[l].0 << k;
                if k != 0 {
                    hi[l] ^= self.0[l].0 >> (64 - k);
                }
            }
            m &= m - 1;
        }
        Self(core::array::from_fn(|l| GF2_64(lo[l] ^ hi[l] ^ (hi[l] << 1) ^ (hi[l] << 3) ^ (hi[l] << 4))))
    }

    #[inline(always)]
    pub fn square(self) -> Self {
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtSquare, 1);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 5);
        dispatch!(square(&self))
    }

    /// `self^(2^(64 * k))`, the Frobenius automorphism over `GF(2^64)`.
    pub fn frobenius(self, k: usize) -> Self {
        let m = &frobenius_matrices()[k % 5];
        let mut out = [0u128; 5];
        for (i, ci) in self.0.iter().enumerate() {
            for (o, mij) in out.iter_mut().zip(&m[i]) {
                *o ^= clmul_u64(ci.0, mij.0);
            }
        }
        Self(out.map(|v| GF2_64(reduce128(v))))
    }

    fn conjugate_product(self) -> Self {
        let a1 = self.frobenius(1);
        let a12 = a1 * a1.frobenius(1);
        a12 * a12.frobenius(2)
    }

    pub fn norm(self) -> GF2_64 {
        (self * self.conjugate_product()).0[0]
    }

    /// Multiplicative inverse (`0^-1 = 0`) via Itoh–Tsujii over `GF(2^64)`.
    pub fn inverse(self) -> Self {
        if self == Self::ZERO {
            return Self::ZERO;
        }
        let conj = self.conjugate_product();
        let n = (self * conj).0[0];
        conj.mul_gf64(n.inverse())
    }

    /// Extract bit `k` (`0..320`) in the canonical `F_2`-basis `X^b * Y^d` (`k = 64*d + b`).
    #[inline(always)]
    pub const fn bit(self, k: usize) -> u64 {
        (self.0[k / 64].0 >> (k % 64)) & 1
    }

    /// Multiply by `X` in `GF(2^64)` on every limb (`X^64 = X^4 + X^3 + X + 1`), zero clmuls.
    #[inline(always)]
    pub const fn mul_x(self) -> Self {
        #[inline(always)]
        const fn mx(v: u64) -> u64 {
            let mask = ((v as i64) >> 63) as u64;
            (v << 1) ^ (mask & crate::gf64::MOD_POLY_LOW)
        }
        Self([
            GF2_64(mx(self.0[0].0)),
            GF2_64(mx(self.0[1].0)),
            GF2_64(mx(self.0[2].0)),
            GF2_64(mx(self.0[3].0)),
            GF2_64(mx(self.0[4].0)),
        ])
    }

    /// Multiply by `Y` modulo `Y^5 + Y^2 + 1`, zero clmuls.
    #[inline(always)]
    pub const fn mul_y(self) -> Self {
        Self([
            self.0[4],
            self.0[0],
            GF2_64(self.0[1].0 ^ self.0[4].0),
            self.0[2],
            self.0[3],
        ])
    }

    /// Construct the `k`-th `F_2`-basis element (`k = 64*d + b`).
    #[inline(always)]
    pub const fn basis(k: usize) -> Self {
        let mut limbs = [GF2_64::ZERO; 5];
        limbs[k / 64] = GF2_64(1u64 << (k % 64));
        Self(limbs)
    }

    #[inline(always)]
    pub fn to_bytes(self) -> [u8; BIN_EXT_BYTES] {
        let mut out = [0u8; BIN_EXT_BYTES];
        for (chunk, c) in out.chunks_exact_mut(8).zip(self.0) {
            chunk.copy_from_slice(&c.to_bytes());
        }
        out
    }

    #[inline(always)]
    pub fn from_bytes(bytes: &[u8; BIN_EXT_BYTES]) -> Self {
        let mut out = [GF2_64::ZERO; 5];
        for (o, chunk) in out.iter_mut().zip(bytes.chunks_exact(8)) {
            *o = GF2_64::from_bytes(chunk.try_into().unwrap());
        }
        Self(out)
    }
}

fn frobenius_matrices() -> &'static [[[GF2_64; 5]; 5]; 5] {
    static TAB: OnceLock<[[[GF2_64; 5]; 5]; 5]> = OnceLock::new();
    TAB.get_or_init(|| {
        let pow_q = |mut a: BinExt| {
            for _ in 0..64 {
                a = a.square();
            }
            a
        };
        let mut table = [[[GF2_64::ZERO; 5]; 5]; 5];
        let mut yqk = BinExt::Y;
        for row in &mut table {
            let mut power = BinExt::ONE;
            for entry in row.iter_mut() {
                *entry = power.0;
                power *= yqk;
            }
            yqk = pow_q(yqk);
        }
        table
    })
}

impl Add for BinExt {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self([
            self.0[0] ^ rhs.0[0],
            self.0[1] ^ rhs.0[1],
            self.0[2] ^ rhs.0[2],
            self.0[3] ^ rhs.0[3],
            self.0[4] ^ rhs.0[4],
        ])
    }
}

impl Sub for BinExt {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        self + rhs
    }
}

impl BitXor for BinExt {
    type Output = Self;
    #[inline(always)]
    fn bitxor(self, rhs: Self) -> Self {
        self + rhs
    }
}

impl Neg for BinExt {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        self
    }
}

impl Mul for BinExt {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 1);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 15);
        dispatch!(mul(&self, &rhs))
    }
}

impl AddAssign for BinExt {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        for (a, b) in self.0.iter_mut().zip(rhs.0) {
            *a ^= b;
        }
    }
}

impl SubAssign for BinExt {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        *self += rhs;
    }
}

impl BitXorAssign for BinExt {
    #[inline(always)]
    fn bitxor_assign(&mut self, rhs: Self) {
        *self += rhs;
    }
}

impl MulAssign for BinExt {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl core::iter::Sum for BinExt {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, Add::add)
    }
}

impl core::iter::Product for BinExt {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ONE, Mul::mul)
    }
}

impl dsig_field::Field for BinExt {
    const ZERO: Self = BinExt::ZERO;
    const ONE: Self = BinExt::ONE;

    #[inline]
    fn inverse(self) -> Self {
        BinExt::inverse(self)
    }

    #[inline(always)]
    fn square(self) -> Self {
        BinExt::square(self)
    }

    #[inline(always)]
    fn domain_node(i: u64) -> Self {
        BinExt::from_gf64(GF2_64(i))
    }

    #[inline(always)]
    fn mul_node(self, i: u64) -> Self {
        if i < 1 << 8 { self.mul_small(i) } else { self.mul_gf64(GF2_64(i)) }
    }

    #[inline]
    fn fold_pairs(src: &[Self], r: Self, dst: &mut [Self]) {
        fold_slice(src, r, dst);
    }

    #[inline]
    fn pair_products(a: &[Self], b: &[Self]) -> [Self; 3] {
        pair_products(a, b)
    }

    #[inline]
    fn pair_products_c02(a: &[Self], b: &[Self]) -> [Self; 2] {
        pair_products_c02(a, b)
    }

    #[inline]
    fn scale_into(s: Self, src: &[Self], dst: &mut [Self]) {
        scale_slice(s, src, dst);
    }

    #[inline]
    fn mul_add_into(s: Self, src: &[Self], dst: &mut [Self]) {
        mul_add_slice(s, src, dst);
    }

    #[inline(always)]
    fn append_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_bytes());
    }

    #[inline(always)]
    fn absorb_bytes(&self, sponge: &mut dsig_field::keccak::Sponge) {
        sponge.absorb(&self.to_bytes());
    }
}

impl dsig_field::FromXof for BinExt {
    #[inline]
    fn from_transcript(transcript: &mut dsig_field::Transcript) -> Self {
        BinExt([(); 5].map(|_| transcript.challenge()))
    }
}

/// `sum_i a_i b_i`, products added unreduced and reduced once at the end.
pub fn dot(a: &[BinExt], b: &[BinExt]) -> BinExt {
    assert_eq!(a.len(), b.len());
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 15 * a.len() as u64);
    dispatch!(dot(a, b))
}

/// `sum_i a_i b_i` with `GF(2^64)` scalars `b_i`: 5 carryless products per element, reduced once.
pub fn dot_gf64(a: &[BinExt], b: &[GF2_64]) -> BinExt {
    assert_eq!(a.len(), b.len());
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 5 * a.len() as u64);
    dispatch!(dot_gf64(a, b))
}

/// `[sum a_{2j} b_{2j}, sum a_{2j+1} b_{2j+1}, sum (a_{2j} + a_{2j+1}) (b_{2j} + b_{2j+1})]` in one
/// pass, each sum reduced once ([`dsig_field::Field::pair_products`]).
pub fn pair_products(a: &[BinExt], b: &[BinExt]) -> [BinExt; 3] {
    assert!(a.len() == b.len() && a.len().is_multiple_of(2));
    dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 3 * (a.len() / 2) as u64);
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 45 * (a.len() / 2) as u64);
    dispatch!(pair_products(a, b))
}

/// `[sum a_{2j} b_{2j}, sum (a_{2j} + a_{2j+1}) (b_{2j} + b_{2j+1})]` in one pass (2 muls/pair).
pub fn pair_products_c02(a: &[BinExt], b: &[BinExt]) -> [BinExt; 2] {
    assert!(a.len() == b.len() && a.len().is_multiple_of(2));
    dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 2 * (a.len() / 2) as u64);
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 30 * (a.len() / 2) as u64);
    dispatch!(pair_products_c02(a, b))
}

/// `[sum a_{2j} b_{2j}, sum (a_{2j} + a_{2j+1}) (b_{2j} + b_{2j+1})]` for `GF(2^64)` right operands.
pub fn pair_products_c02_gf64(a: &[BinExt], b: &[GF2_64]) -> [BinExt; 2] {
    assert!(a.len() == b.len() && a.len().is_multiple_of(2));
    dsig_field::opcount::count(dsig_field::opcount::Op::ExtScalarMul, 2 * (a.len() / 2) as u64);
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 10 * (a.len() / 2) as u64);
    dispatch!(pair_products_c02_gf64(a, b))
}

/// `[sum a0[i] b0[i], sum (a0[i] + a1[i]) (b0[i] + b1[i])]` in one allocation-free SIMD pass.
pub fn pair_dot_diff(a0: &[BinExt], a1: &[BinExt], b0: &[BinExt], b1: &[BinExt]) -> [BinExt; 2] {
    assert!(a0.len() == a1.len() && a0.len() == b0.len() && a0.len() == b1.len());
    dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 2 * a0.len() as u64);
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 30 * a0.len() as u64);
    dispatch!(pair_dot_diff(a0, a1, b0, b1))
}

/// `[sum a0[i] b0[i], sum (a0[i] + a1[i]) (b0[i] + b1[i])]` for `GF(2^64)` `b0, b1`.
pub fn pair_dot_diff_gf64(a0: &[BinExt], a1: &[BinExt], b0: &[GF2_64], b1: &[GF2_64]) -> [BinExt; 2] {
    assert!(a0.len() == a1.len() && a0.len() == b0.len() && a0.len() == b1.len());
    dsig_field::opcount::count(dsig_field::opcount::Op::ExtScalarMul, 2 * a0.len() as u64);
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 10 * a0.len() as u64);
    dispatch!(pair_dot_diff_gf64(a0, a1, b0, b1))
}

/// `[sum w[j] a[2j] b[2j], sum w[j] (a[2j]+a[2j+1]) (b[2j]+b[2j+1])]` with lazy outer accumulation.
pub fn weighted_pair_products(w: &[BinExt], a: &[BinExt], b: &[BinExt]) -> [BinExt; 2] {
    assert!(a.len() == 2 * w.len() && b.len() == 2 * w.len());
    dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 4 * w.len() as u64);
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 60 * w.len() as u64);
    dispatch!(weighted_pair_products(w, a, b))
}

/// Multilinear fold `dst[j] = src[2j] + r (src[2j] + src[2j + 1])` for `GF(2^64)` inputs.
pub fn fold_gf64_slice(src: &[GF2_64], r: BinExt, dst: &mut [BinExt]) {
    assert_eq!(src.len(), 2 * dst.len());
    dsig_field::opcount::count(dsig_field::opcount::Op::ExtScalarMul, dst.len() as u64);
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 5 * dst.len() as u64);
    dispatch!(fold_gf64(src, r, dst))
}

/// Row-pair fold `dst[i] = src0[i] + r (src0[i] + src1[i])`.
pub fn fold_pair_slice(src0: &[BinExt], src1: &[BinExt], r: BinExt, dst: &mut [BinExt]) {
    assert!(src0.len() == dst.len() && src1.len() == dst.len());
    dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, dst.len() as u64);
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 15 * dst.len() as u64);
    dispatch!(fold_pair(src0, src1, r, dst))
}

/// Row-pair fold `dst[i] = src0[i] + r (src0[i] + src1[i])` for `GF(2^64)` rows.
pub fn fold_pair_gf64_slice(src0: &[GF2_64], src1: &[GF2_64], r: BinExt, dst: &mut [BinExt]) {
    assert!(src0.len() == dst.len() && src1.len() == dst.len());
    dsig_field::opcount::count(dsig_field::opcount::Op::ExtScalarMul, dst.len() as u64);
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 5 * dst.len() as u64);
    dispatch!(fold_pair_gf64(src0, src1, r, dst))
}

/// Multilinear fold `dst[j] = src[2j] + r (src[2j] + src[2j + 1])`.
pub fn fold_slice(src: &[BinExt], r: BinExt, dst: &mut [BinExt]) {
    assert_eq!(src.len(), 2 * dst.len());
    dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, dst.len() as u64);
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 15 * dst.len() as u64);
    dispatch!(fold(src, r, dst))
}

/// `dst[i] = s src[i]`.
pub fn scale_slice(s: BinExt, src: &[BinExt], dst: &mut [BinExt]) {
    assert_eq!(src.len(), dst.len());
    dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, dst.len() as u64);
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 15 * dst.len() as u64);
    dispatch!(scale(s, src, dst))
}

/// `dst[i] += s src[i]`.
pub fn mul_add_slice(s: BinExt, src: &[BinExt], dst: &mut [BinExt]) {
    assert_eq!(src.len(), dst.len());
    dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, dst.len() as u64);
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 15 * dst.len() as u64);
    dispatch!(mul_add(s, src, dst))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    fn rand_ext(rng: &mut SplitMix64) -> BinExt {
        BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
    }

    fn schoolbook_mul(a: BinExt, b: BinExt) -> BinExt {
        let mut c = [GF2_64::ZERO; 9];
        for i in 0..5 {
            for j in 0..5 {
                c[i + j] += a.0[i] * b.0[j];
            }
        }
        for k in (5..9).rev() {
            let t = c[k];
            c[k] = GF2_64::ZERO;
            c[k - 3] += t;
            c[k - 5] += t;
        }
        BinExt([c[0], c[1], c[2], c[3], c[4]])
    }

    #[test]
    fn defining_polynomial_is_irreducible_and_laws_hold() {
        // Rabin irreducibility of Y^5 + Y^2 + 1 over GF(2^64): Y^(q^5) = Y and gcd(Y^q + Y, f) = 1.
        let y = BinExt::Y;
        assert_eq!(y.frobenius(1).frobenius(1).frobenius(1).frobenius(1).frobenius(1), y);
        let d = y.frobenius(1) + y;
        assert_ne!(d, BinExt::ZERO);
        assert_ne!(d.norm(), GF2_64::ZERO);
        assert_eq!(d * d.inverse(), BinExt::ONE);

        let mut rng = SplitMix64::new(404);
        for _ in 0..5_000 {
            let (a, b, c) = (rand_ext(&mut rng), rand_ext(&mut rng), rand_ext(&mut rng));
            assert_eq!(a * b, schoolbook_mul(a, b));
            assert_eq!(a.square(), a * a);
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a * (b + c), a * b + a * c);
            assert_eq!(a * a.inverse(), BinExt::ONE);
            assert_eq!(BinExt::from_bytes(&a.to_bytes()), a);
        }
        let xs: Vec<BinExt> = (0..129).map(|_| rand_ext(&mut rng)).collect();
        let ys: Vec<BinExt> = (0..129).map(|_| rand_ext(&mut rng)).collect();
        let gs: Vec<GF2_64> = (0..129).map(|_| GF2_64(rng.next_u64())).collect();
        assert_eq!(dot(&xs, &ys), xs.iter().zip(&ys).map(|(x, y)| *x * *y).sum());
        assert_eq!(dot_gf64(&xs, &gs), xs.iter().zip(&gs).map(|(x, g)| x.mul_gf64(*g)).sum());
        let src: Vec<BinExt> = (0..128).map(|_| rand_ext(&mut rng)).collect();
        let r = rand_ext(&mut rng);
        let mut folded = vec![BinExt::ZERO; 64];
        fold_slice(&src, r, &mut folded);
        for j in 0..64 {
            assert_eq!(folded[j], src[2 * j] + r * (src[2 * j] + src[2 * j + 1]));
        }
    }

    /// Every kernel of every backend this CPU runs, against schoolbook products.
    #[test]
    fn every_backend_kernel_matches_schoolbook() {
        let mut rng = SplitMix64::new(4242);
        let n = 66;
        let a: Vec<BinExt> = (0..n).map(|_| rand_ext(&mut rng)).collect();
        let b: Vec<BinExt> = (0..n).map(|_| rand_ext(&mut rng)).collect();
        let g: Vec<GF2_64> = (0..n).map(|_| GF2_64(rng.next_u64())).collect();
        let s = rand_ext(&mut rng);
        let sum = |it: &mut dyn Iterator<Item = BinExt>| it.fold(BinExt::ZERO, |x, y| x + y);
        let want_dot = sum(&mut a.iter().zip(&b).map(|(x, y)| schoolbook_mul(*x, *y)));
        let want_dot_gf64 = sum(&mut a.iter().zip(&g).map(|(x, y)| schoolbook_mul(*x, BinExt::from_gf64(*y))));
        let want_pairs = [
            sum(&mut (0..n / 2).map(|j| schoolbook_mul(a[2 * j], b[2 * j]))),
            sum(&mut (0..n / 2).map(|j| schoolbook_mul(a[2 * j + 1], b[2 * j + 1]))),
            sum(&mut (0..n / 2).map(|j| schoolbook_mul(a[2 * j] + a[2 * j + 1], b[2 * j] + b[2 * j + 1]))),
        ];
        let want_fold: Vec<BinExt> = (0..n / 2).map(|j| a[2 * j] + schoolbook_mul(s, a[2 * j] + a[2 * j + 1])).collect();
        let want_scale: Vec<BinExt> = b.iter().map(|x| schoolbook_mul(s, *x)).collect();
        let want_mul_add: Vec<BinExt> = a.iter().zip(&want_scale).map(|(x, y)| *x + *y).collect();
        macro_rules! check {
            ($m:ident) => {{
                let name = stringify!($m);
                unsafe {
                    for k in 0..n {
                        assert_eq!($m::mul(&a[k], &b[k]), schoolbook_mul(a[k], b[k]), "{name} mul");
                        assert_eq!($m::mul_gf64(&a[k], g[k]), schoolbook_mul(a[k], BinExt::from_gf64(g[k])), "{name} mul_gf64");
                        assert_eq!($m::square(&a[k]), schoolbook_mul(a[k], a[k]), "{name} square");
                    }
                    assert_eq!($m::dot(&a, &b), want_dot, "{name} dot");
                    assert_eq!($m::dot_gf64(&a, &g), want_dot_gf64, "{name} dot_gf64");
                    assert_eq!($m::pair_products(&a, &b), want_pairs, "{name} pair_products");
                    let mut out = vec![BinExt::ZERO; n / 2];
                    $m::fold(&a, s, &mut out);
                    assert_eq!(out, want_fold, "{name} fold");
                    let mut out = vec![BinExt::ZERO; n];
                    $m::scale(s, &b, &mut out);
                    assert_eq!(out, want_scale, "{name} scale");
                    let mut out = a.clone();
                    $m::mul_add(s, &b, &mut out);
                    assert_eq!(out, want_mul_add, "{name} mul_add");
                    assert_eq!($m::pair_products_c02(&a, &b), [want_pairs[0], want_pairs[2]], "{name} pair_products_c02");
                    let want_c02_gf64 = [
                        sum(&mut (0..n / 2).map(|j| schoolbook_mul(a[2 * j], BinExt::from_gf64(g[2 * j])))),
                        sum(&mut (0..n / 2).map(|j| schoolbook_mul(a[2 * j] + a[2 * j + 1], BinExt::from_gf64(g[2 * j] + g[2 * j + 1])))),
                    ];
                    assert_eq!($m::pair_products_c02_gf64(&a, &g), want_c02_gf64, "{name} pair_products_c02_gf64");
                    let half = n / 2;
                    let want_pdd = [
                        sum(&mut (0..half).map(|i| schoolbook_mul(a[i], b[i]))),
                        sum(&mut (0..half).map(|i| schoolbook_mul(a[i] + a[half + i], b[i] + b[half + i]))),
                    ];
                    assert_eq!($m::pair_dot_diff(&a[..half], &a[half..], &b[..half], &b[half..]), want_pdd, "{name} pair_dot_diff");
                    let want_pdd_gf64 = [
                        sum(&mut (0..half).map(|i| schoolbook_mul(a[i], BinExt::from_gf64(g[i])))),
                        sum(&mut (0..half).map(|i| schoolbook_mul(a[i] + a[half + i], BinExt::from_gf64(g[i] + g[half + i])))),
                    ];
                    assert_eq!($m::pair_dot_diff_gf64(&a[..half], &a[half..], &g[..half], &g[half..]), want_pdd_gf64, "{name} pair_dot_diff_gf64");
                    let want_wpp = [
                        sum(&mut (0..half).map(|j| schoolbook_mul(b[j], schoolbook_mul(a[2 * j], b[2 * j])))),
                        sum(&mut (0..half).map(|j| schoolbook_mul(b[j], schoolbook_mul(a[2 * j] + a[2 * j + 1], b[2 * j] + b[2 * j + 1])))),
                    ];
                    assert_eq!($m::weighted_pair_products(&b[..half], &a, &b), want_wpp, "{name} weighted_pair_products");
                    let want_fg64: Vec<BinExt> = (0..half).map(|j| BinExt::from_gf64(g[2 * j]) + schoolbook_mul(s, BinExt::from_gf64(g[2 * j] + g[2 * j + 1]))).collect();
                    let mut out_fg64 = vec![BinExt::ZERO; half];
                    $m::fold_gf64(&g, s, &mut out_fg64);
                    assert_eq!(out_fg64, want_fg64, "{name} fold_gf64");
                    let want_fp: Vec<BinExt> = (0..half).map(|i| a[i] + schoolbook_mul(s, a[i] + a[half + i])).collect();
                    let mut out_fp = vec![BinExt::ZERO; half];
                    $m::fold_pair(&a[..half], &a[half..], s, &mut out_fp);
                    assert_eq!(out_fp, want_fp, "{name} fold_pair");
                    let want_fpg: Vec<BinExt> = (0..half).map(|i| BinExt::from_gf64(g[i]) + schoolbook_mul(s, BinExt::from_gf64(g[i] + g[half + i]))).collect();
                    let mut out_fpg = vec![BinExt::ZERO; half];
                    $m::fold_pair_gf64(&g[..half], &g[half..], s, &mut out_fpg);
                    assert_eq!(out_fpg, want_fpg, "{name} fold_pair_gf64");
                }
            }};
        }
        check!(portable);
        #[cfg(target_arch = "x86_64")]
        {
            if std::arch::is_x86_feature_detected!("pclmulqdq") {
                check!(pclmul);
            }
            if std::arch::is_x86_feature_detected!("pclmulqdq") && std::arch::is_x86_feature_detected!("avx2") {
                check!(pclmul_avx2);
            }
            if std::arch::is_x86_feature_detected!("vpclmulqdq") && std::arch::is_x86_feature_detected!("avx2") {
                check!(vpclmul);
            }
        }
        #[cfg(target_arch = "aarch64")]
        if simd_level() == SimdLevel::ArmPmull {
            check!(pmull);
        }
        // The dispatched public functions and the field's slice methods.
        assert_eq!(pair_products(&a, &b), want_pairs);
        assert_eq!(<BinExt as dsig_field::Field>::pair_products(&a, &b), want_pairs);
        let mut out = a.clone();
        mul_add_slice(s, &b, &mut out);
        assert_eq!(out, want_mul_add);
    }

    #[test]
    fn small_nodes_multiply_by_shifts() {
        use dsig_field::Field;
        let mut rng = SplitMix64::new(77);
        for _ in 0..200 {
            let v = rand_ext(&mut rng);
            for i in (0u64..256).chain([256, 257, 1 << 40, u64::MAX]) {
                assert_eq!(v.mul_node(i), schoolbook_mul(v, BinExt::domain_node(i)), "node {i}");
            }
        }
        let top = BinExt([GF2_64(u64::MAX); 5]);
        for i in 0u64..256 {
            assert_eq!(top.mul_node(i), schoolbook_mul(top, BinExt::domain_node(i)), "node {i}");
        }
    }

    /// The generic sumcheck engine walks a line by repeated addition only when
    /// `INTEGER_NODES` holds. In characteristic two it must not: adding `hi - lo` again
    /// returns to `lo`, so the engine's multiplication path is the one under test here.
    #[test]
    fn binary_nodes_are_not_integer_steps_and_the_engine_still_matches() {
        use dsig_field::Field;
        use dsig_field::sumcheck::{multivariate_message, product_message};
        const { assert!(!<BinExt as Field>::INTEGER_NODES && !<GF2_64 as Field>::INTEGER_NODES); }
        assert_ne!(BinExt::domain_node(3) + BinExt::ONE, BinExt::domain_node(4));
        let mut rng = SplitMix64::new(90);
        for i in [0u64, 1, 2, 3, 7, 31] {
            let v = rand_ext(&mut rng);
            assert_eq!(v.mul_node(i), v * BinExt::domain_node(i), "mul_node({i})");
        }
        let mut rng = SplitMix64::new(91);
        let tables: Vec<Vec<BinExt>> = (0..3).map(|_| (0..32).map(|_| rand_ext(&mut rng)).collect()).collect();
        let at = |x: u64, f: &dyn Fn(&[BinExt]) -> BinExt| -> BinExt {
            let n = BinExt::domain_node(x);
            (0..16)
                .map(|j| {
                    let v: Vec<BinExt> = tables.iter().map(|t| t[2 * j] + n * (t[2 * j + 1] - t[2 * j])).collect();
                    f(&v)
                })
                .sum()
        };
        let prod = |v: &[BinExt]| v[0] * v[1] * v[2];
        let want: Vec<BinExt> = [0, 2, 3, 4, 5].iter().map(|&x| at(x, &prod)).collect();
        assert_eq!(product_message(&tables, 5), want);
        let rel = |v: &[BinExt]| v[0] * v[1] + v[2];
        let want: Vec<BinExt> = [0, 2].iter().map(|&x| at(x, &rel)).collect();
        assert_eq!(multivariate_message(&tables, 2, &rel), want);
        // The coefficient-form quadratic round in characteristic two (`c1 = claim + c2`).
        let (a, b) = (&tables[0], &tables[1]);
        let claim: BinExt = a.iter().zip(b).map(|(x, y)| *x * *y).sum();
        let msg = dsig_field::sumcheck::quadratic_message(a, b);
        let r = rand_ext(&mut rng);
        let h_r: BinExt = (0..16).map(|j| (a[2 * j] + r * (a[2 * j + 1] - a[2 * j])) * (b[2 * j] + r * (b[2 * j + 1] - b[2 * j]))).sum();
        assert_eq!(dsig_field::sumcheck::quadratic_step(claim, msg, r), h_r);
    }

    /// Libra's powers of two vanish in characteristic two, so a mask over `BinExt` would hide
    /// nothing; the shared module refuses it instead of producing a zero mask sum.
    #[test]
    #[should_panic(expected = "odd characteristic")]
    fn libra_masking_refuses_characteristic_two() {
        struct Constant(BinExt);
        impl dsig_field::libra::LibraMask<BinExt> for Constant {
            fn rounds(&self) -> usize {
                3
            }
            fn eval(&self, _round: usize, y: BinExt) -> BinExt {
                self.0 * y + self.0
            }
        }
        dsig_field::libra::mask_sum(&Constant(BinExt::ONE));
    }
}
