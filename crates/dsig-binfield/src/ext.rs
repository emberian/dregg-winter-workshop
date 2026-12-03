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

#[inline(always)]
fn mul_unreduced_portable(a: &[GF2_64; 5], b: &[GF2_64; 5]) -> [u128; 5] {
    let a = [a[0].0, a[1].0, a[2].0, a[3].0, a[4].0];
    let b = [b[0].0, b[1].0, b[2].0, b[3].0, b[4].0];
    let d = [
        clmul_window(a[0], b[0]),
        clmul_window(a[1], b[1]),
        clmul_window(a[2], b[2]),
        clmul_window(a[3], b[3]),
        clmul_window(a[4], b[4]),
    ];
    let k = |i: usize, j: usize| clmul_window(a[i] ^ a[j], b[i] ^ b[j]) ^ d[i] ^ d[j];
    let c = [
        d[0],
        k(0, 1),
        k(0, 2) ^ d[1],
        k(0, 3) ^ k(1, 2),
        k(0, 4) ^ k(1, 3) ^ d[2],
        k(1, 4) ^ k(2, 3),
        k(2, 4) ^ d[3],
        k(3, 4),
        d[4],
    ];
    fold_y5_unreduced(c)
}

// ================================================================================================
// Whole-function / whole-loop SIMD kernels (`vpclmulqdq+avx2`, `pclmulqdq`, `aarch64 pmull`)
// ================================================================================================

#[cfg(target_arch = "x86_64")]
mod x86_simd {
    use core::arch::x86_64::*;

    use super::{BinExt, GF2_64};
    use crate::gf64::MOD_POLY_LOW;

    #[inline]
    #[target_feature(enable = "pclmulqdq")]
    fn reduce_xmm(x: __m128i, poly: __m128i) -> GF2_64 {
        let t1 = _mm_clmulepi64_si128::<0x01>(x, poly);
        let t2 = _mm_clmulepi64_si128::<0x01>(t1, poly);
        GF2_64(_mm_cvtsi128_si64(_mm_xor_si128(_mm_xor_si128(x, t1), t2)) as u64)
    }

    /// 15-mul Karatsuba over `GF(2^64)[Y]/(Y^5+Y^2+1)` entirely in XMM registers.
    #[inline]
    #[target_feature(enable = "pclmulqdq")]
    fn mul_unreduced_xmm(a: &[GF2_64; 5], b: &[GF2_64; 5]) -> [__m128i; 5] {
        let a01 = _mm_set_epi64x(a[1].0 as i64, a[0].0 as i64);
        let a23 = _mm_set_epi64x(a[3].0 as i64, a[2].0 as i64);
        let a4 = _mm_set_epi64x(0, a[4].0 as i64);
        let b01 = _mm_set_epi64x(b[1].0 as i64, b[0].0 as i64);
        let b23 = _mm_set_epi64x(b[3].0 as i64, b[2].0 as i64);
        let b4 = _mm_set_epi64x(0, b[4].0 as i64);

        let d0 = _mm_clmulepi64_si128::<0x00>(a01, b01);
        let d1 = _mm_clmulepi64_si128::<0x11>(a01, b01);
        let d2 = _mm_clmulepi64_si128::<0x00>(a23, b23);
        let d3 = _mm_clmulepi64_si128::<0x11>(a23, b23);
        let d4 = _mm_clmulepi64_si128::<0x00>(a4, b4);

        let ax01 = _mm_set_epi64x((a[0].0 ^ a[2].0) as i64, (a[0].0 ^ a[1].0) as i64);
        let bx01 = _mm_set_epi64x((b[0].0 ^ b[2].0) as i64, (b[0].0 ^ b[1].0) as i64);
        let ax23 = _mm_set_epi64x((a[0].0 ^ a[4].0) as i64, (a[0].0 ^ a[3].0) as i64);
        let bx23 = _mm_set_epi64x((b[0].0 ^ b[4].0) as i64, (b[0].0 ^ b[3].0) as i64);
        let ax45 = _mm_set_epi64x((a[1].0 ^ a[3].0) as i64, (a[1].0 ^ a[2].0) as i64);
        let bx45 = _mm_set_epi64x((b[1].0 ^ b[3].0) as i64, (b[1].0 ^ b[2].0) as i64);
        let ax67 = _mm_set_epi64x((a[2].0 ^ a[3].0) as i64, (a[1].0 ^ a[4].0) as i64);
        let bx67 = _mm_set_epi64x((b[2].0 ^ b[3].0) as i64, (b[1].0 ^ b[4].0) as i64);
        let ax89 = _mm_set_epi64x((a[3].0 ^ a[4].0) as i64, (a[2].0 ^ a[4].0) as i64);
        let bx89 = _mm_set_epi64x((b[3].0 ^ b[4].0) as i64, (b[2].0 ^ b[4].0) as i64);

        let k01 = _mm_xor_si128(_mm_clmulepi64_si128::<0x00>(ax01, bx01), _mm_xor_si128(d0, d1));
        let k02 = _mm_xor_si128(_mm_clmulepi64_si128::<0x11>(ax01, bx01), _mm_xor_si128(d0, d2));
        let k03 = _mm_xor_si128(_mm_clmulepi64_si128::<0x00>(ax23, bx23), _mm_xor_si128(d0, d3));
        let k04 = _mm_xor_si128(_mm_clmulepi64_si128::<0x11>(ax23, bx23), _mm_xor_si128(d0, d4));
        let k12 = _mm_xor_si128(_mm_clmulepi64_si128::<0x00>(ax45, bx45), _mm_xor_si128(d1, d2));
        let k13 = _mm_xor_si128(_mm_clmulepi64_si128::<0x11>(ax45, bx45), _mm_xor_si128(d1, d3));
        let k14 = _mm_xor_si128(_mm_clmulepi64_si128::<0x00>(ax67, bx67), _mm_xor_si128(d1, d4));
        let k23 = _mm_xor_si128(_mm_clmulepi64_si128::<0x11>(ax67, bx67), _mm_xor_si128(d2, d3));
        let k24 = _mm_xor_si128(_mm_clmulepi64_si128::<0x00>(ax89, bx89), _mm_xor_si128(d2, d4));
        let k34 = _mm_xor_si128(_mm_clmulepi64_si128::<0x11>(ax89, bx89), _mm_xor_si128(d3, d4));

        let c0 = d0;
        let c1 = k01;
        let c2 = _mm_xor_si128(k02, d1);
        let c3 = _mm_xor_si128(k03, k12);
        let c4 = _mm_xor_si128(_mm_xor_si128(k04, k13), d2);
        let c5 = _mm_xor_si128(k14, k23);
        let c6 = _mm_xor_si128(k24, d3);
        let c7 = k34;
        let c8 = d4;

        let c58 = _mm_xor_si128(c5, c8);
        [
            _mm_xor_si128(c0, c58),
            _mm_xor_si128(c1, c6),
            _mm_xor_si128(_mm_xor_si128(c2, c58), c7),
            _mm_xor_si128(_mm_xor_si128(c3, c6), c8),
            _mm_xor_si128(c4, c7),
        ]
    }

    #[target_feature(enable = "pclmulqdq")]
    pub unsafe fn mul_pclmul(a: BinExt, b: BinExt) -> BinExt {
        let u = mul_unreduced_xmm(&a.0, &b.0);
        let poly = _mm_set_epi64x(0, MOD_POLY_LOW as i64);
        BinExt([
            reduce_xmm(u[0], poly),
            reduce_xmm(u[1], poly),
            reduce_xmm(u[2], poly),
            reduce_xmm(u[3], poly),
            reduce_xmm(u[4], poly),
        ])
    }

    #[target_feature(enable = "pclmulqdq")]
    pub unsafe fn square_pclmul(a: BinExt) -> BinExt {
        let a01 = _mm_set_epi64x(a.0[1].0 as i64, a.0[0].0 as i64);
        let a23 = _mm_set_epi64x(a.0[3].0 as i64, a.0[2].0 as i64);
        let a4 = _mm_set_epi64x(0, a.0[4].0 as i64);
        let s0 = _mm_clmulepi64_si128::<0x00>(a01, a01);
        let s1 = _mm_clmulepi64_si128::<0x11>(a01, a01);
        let s2 = _mm_clmulepi64_si128::<0x00>(a23, a23);
        let s3 = _mm_clmulepi64_si128::<0x11>(a23, a23);
        let s4 = _mm_clmulepi64_si128::<0x00>(a4, a4);
        let poly = _mm_set_epi64x(0, MOD_POLY_LOW as i64);
        BinExt([
            reduce_xmm(_mm_xor_si128(s0, s4), poly),
            reduce_xmm(s3, poly),
            reduce_xmm(_mm_xor_si128(s1, s4), poly),
            reduce_xmm(_mm_xor_si128(s3, s4), poly),
            reduce_xmm(s2, poly),
        ])
    }

    #[target_feature(enable = "pclmulqdq")]
    pub unsafe fn mul_gf64_pclmul(a: BinExt, s: GF2_64) -> BinExt {
        let vs = _mm_set_epi64x(s.0 as i64, s.0 as i64);
        let a01 = _mm_set_epi64x(a.0[1].0 as i64, a.0[0].0 as i64);
        let a23 = _mm_set_epi64x(a.0[3].0 as i64, a.0[2].0 as i64);
        let a4 = _mm_set_epi64x(0, a.0[4].0 as i64);
        let poly = _mm_set_epi64x(0, MOD_POLY_LOW as i64);
        BinExt([
            reduce_xmm(_mm_clmulepi64_si128::<0x00>(a01, vs), poly),
            reduce_xmm(_mm_clmulepi64_si128::<0x11>(a01, vs), poly),
            reduce_xmm(_mm_clmulepi64_si128::<0x00>(a23, vs), poly),
            reduce_xmm(_mm_clmulepi64_si128::<0x11>(a23, vs), poly),
            reduce_xmm(_mm_clmulepi64_si128::<0x00>(a4, vs), poly),
        ])
    }

    #[target_feature(enable = "pclmulqdq")]
    pub unsafe fn dot_pclmul(a: &[BinExt], b: &[BinExt]) -> BinExt {
        let mut acc = [_mm_setzero_si128(); 5];
        for (x, y) in a.iter().zip(b) {
            let u = mul_unreduced_xmm(&x.0, &y.0);
            for k in 0..5 {
                acc[k] = _mm_xor_si128(acc[k], u[k]);
            }
        }
        let poly = _mm_set_epi64x(0, MOD_POLY_LOW as i64);
        BinExt([
            reduce_xmm(acc[0], poly),
            reduce_xmm(acc[1], poly),
            reduce_xmm(acc[2], poly),
            reduce_xmm(acc[3], poly),
            reduce_xmm(acc[4], poly),
        ])
    }

    #[target_feature(enable = "pclmulqdq")]
    pub unsafe fn dot_gf64_pclmul(a: &[BinExt], b: &[GF2_64]) -> BinExt {
        let mut acc = [_mm_setzero_si128(); 5];
        for (x, y) in a.iter().zip(b) {
            let vy = _mm_set_epi64x(y.0 as i64, y.0 as i64);
            let x01 = _mm_set_epi64x(x.0[1].0 as i64, x.0[0].0 as i64);
            let x23 = _mm_set_epi64x(x.0[3].0 as i64, x.0[2].0 as i64);
            let x4 = _mm_set_epi64x(0, x.0[4].0 as i64);
            acc[0] = _mm_xor_si128(acc[0], _mm_clmulepi64_si128::<0x00>(x01, vy));
            acc[1] = _mm_xor_si128(acc[1], _mm_clmulepi64_si128::<0x11>(x01, vy));
            acc[2] = _mm_xor_si128(acc[2], _mm_clmulepi64_si128::<0x00>(x23, vy));
            acc[3] = _mm_xor_si128(acc[3], _mm_clmulepi64_si128::<0x11>(x23, vy));
            acc[4] = _mm_xor_si128(acc[4], _mm_clmulepi64_si128::<0x00>(x4, vy));
        }
        let poly = _mm_set_epi64x(0, MOD_POLY_LOW as i64);
        BinExt([
            reduce_xmm(acc[0], poly),
            reduce_xmm(acc[1], poly),
            reduce_xmm(acc[2], poly),
            reduce_xmm(acc[3], poly),
            reduce_xmm(acc[4], poly),
        ])
    }

    #[target_feature(enable = "pclmulqdq")]
    pub unsafe fn fold_slice_pclmul(src: &[BinExt], r: BinExt, dst: &mut [BinExt]) {
        let poly = _mm_set_epi64x(0, MOD_POLY_LOW as i64);
        for (j, out) in dst.iter_mut().enumerate() {
            let lo = src[2 * j];
            let hi = src[2 * j + 1];
            let diff = BinExt([
                GF2_64(lo.0[0].0 ^ hi.0[0].0),
                GF2_64(lo.0[1].0 ^ hi.0[1].0),
                GF2_64(lo.0[2].0 ^ hi.0[2].0),
                GF2_64(lo.0[3].0 ^ hi.0[3].0),
                GF2_64(lo.0[4].0 ^ hi.0[4].0),
            ]);
            let u = mul_unreduced_xmm(&r.0, &diff.0);
            *out = BinExt([
                GF2_64(lo.0[0].0 ^ reduce_xmm(u[0], poly).0),
                GF2_64(lo.0[1].0 ^ reduce_xmm(u[1], poly).0),
                GF2_64(lo.0[2].0 ^ reduce_xmm(u[2], poly).0),
                GF2_64(lo.0[3].0 ^ reduce_xmm(u[3], poly).0),
                GF2_64(lo.0[4].0 ^ reduce_xmm(u[4], poly).0),
            ]);
        }
    }

    // ---- 256-bit VPCLMULQDQ + AVX2 kernels (2 carryless muls per instruction!) ----

    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    fn reduce_ymm(v: __m256i, poly2: __m256i) -> (GF2_64, GF2_64) {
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

    #[target_feature(enable = "vpclmulqdq,avx2")]
    pub unsafe fn mul_vpclmul(a: BinExt, b: BinExt) -> BinExt {
        let (u01, u23, u4) = mul_unreduced_ymm(&a.0, &b.0);
        let poly2 = _mm256_set_epi64x(0, MOD_POLY_LOW as i64, 0, MOD_POLY_LOW as i64);
        let poly = _mm256_castsi256_si128(poly2);
        let (r0, r1) = reduce_ymm(u01, poly2);
        let (r2, r3) = reduce_ymm(u23, poly2);
        let r4 = reduce_xmm(u4, poly);
        BinExt([r0, r1, r2, r3, r4])
    }

    #[target_feature(enable = "vpclmulqdq,avx2")]
    pub unsafe fn square_vpclmul(a: BinExt) -> BinExt {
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
        let u01 = _mm256_set_m128i(s3, _mm_xor_si128(s0, s4));
        let u23 = _mm256_set_m128i(_mm_xor_si128(s3, s4), _mm_xor_si128(s1, s4));
        let poly2 = _mm256_set_epi64x(0, MOD_POLY_LOW as i64, 0, MOD_POLY_LOW as i64);
        let poly = _mm256_castsi256_si128(poly2);
        let (r0, r1) = reduce_ymm(u01, poly2);
        let (r2, r3) = reduce_ymm(u23, poly2);
        let r4 = reduce_xmm(s2, poly);
        BinExt([r0, r1, r2, r3, r4])
    }

    #[target_feature(enable = "vpclmulqdq,avx2")]
    pub unsafe fn mul_gf64_vpclmul(a: BinExt, s: GF2_64) -> BinExt {
        let sv = _mm256_set_epi64x(0, s.0 as i64, 0, s.0 as i64);
        let p01 = _mm256_clmulepi64_epi128::<0x00>(_mm256_set_epi64x(0, a.0[1].0 as i64, 0, a.0[0].0 as i64), sv);
        let p23 = _mm256_clmulepi64_epi128::<0x00>(_mm256_set_epi64x(0, a.0[3].0 as i64, 0, a.0[2].0 as i64), sv);
        let p4 = _mm_clmulepi64_si128::<0x00>(_mm_set_epi64x(0, a.0[4].0 as i64), _mm256_castsi256_si128(sv));
        let poly2 = _mm256_set_epi64x(0, MOD_POLY_LOW as i64, 0, MOD_POLY_LOW as i64);
        let poly = _mm256_castsi256_si128(poly2);
        let (r0, r1) = reduce_ymm(p01, poly2);
        let (r2, r3) = reduce_ymm(p23, poly2);
        let r4 = reduce_xmm(p4, poly);
        BinExt([r0, r1, r2, r3, r4])
    }

    #[target_feature(enable = "vpclmulqdq,avx2")]
    pub unsafe fn dot_vpclmul(a: &[BinExt], b: &[BinExt]) -> BinExt {
        let mut acc01 = _mm256_setzero_si256();
        let mut acc23 = _mm256_setzero_si256();
        let mut acc4 = _mm_setzero_si128();
        for (x, y) in a.iter().zip(b) {
            let (u01, u23, u4) = mul_unreduced_ymm(&x.0, &y.0);
            acc01 = _mm256_xor_si256(acc01, u01);
            acc23 = _mm256_xor_si256(acc23, u23);
            acc4 = _mm_xor_si128(acc4, u4);
        }
        let poly2 = _mm256_set_epi64x(0, MOD_POLY_LOW as i64, 0, MOD_POLY_LOW as i64);
        let poly = _mm256_castsi256_si128(poly2);
        let (r0, r1) = reduce_ymm(acc01, poly2);
        let (r2, r3) = reduce_ymm(acc23, poly2);
        let r4 = reduce_xmm(acc4, poly);
        BinExt([r0, r1, r2, r3, r4])
    }

    #[target_feature(enable = "vpclmulqdq,avx2")]
    pub unsafe fn dot_gf64_vpclmul(a: &[BinExt], b: &[GF2_64]) -> BinExt {
        let mut acc01 = _mm256_setzero_si256();
        let mut acc23 = _mm256_setzero_si256();
        let mut acc4 = _mm_setzero_si128();
        for (x, y) in a.iter().zip(b) {
            let yv = _mm256_set_epi64x(0, y.0 as i64, 0, y.0 as i64);
            acc01 = _mm256_xor_si256(
                acc01,
                _mm256_clmulepi64_epi128::<0x00>(_mm256_set_epi64x(0, x.0[1].0 as i64, 0, x.0[0].0 as i64), yv),
            );
            acc23 = _mm256_xor_si256(
                acc23,
                _mm256_clmulepi64_epi128::<0x00>(_mm256_set_epi64x(0, x.0[3].0 as i64, 0, x.0[2].0 as i64), yv),
            );
            acc4 = _mm_xor_si128(
                acc4,
                _mm_clmulepi64_si128::<0x00>(_mm_set_epi64x(0, x.0[4].0 as i64), _mm256_castsi256_si128(yv)),
            );
        }
        let poly2 = _mm256_set_epi64x(0, MOD_POLY_LOW as i64, 0, MOD_POLY_LOW as i64);
        let poly = _mm256_castsi256_si128(poly2);
        let (r0, r1) = reduce_ymm(acc01, poly2);
        let (r2, r3) = reduce_ymm(acc23, poly2);
        let r4 = reduce_xmm(acc4, poly);
        BinExt([r0, r1, r2, r3, r4])
    }

    #[target_feature(enable = "vpclmulqdq,avx2")]
    pub unsafe fn fold_slice_vpclmul(src: &[BinExt], r: BinExt, dst: &mut [BinExt]) {
        let poly2 = _mm256_set_epi64x(0, MOD_POLY_LOW as i64, 0, MOD_POLY_LOW as i64);
        let poly = _mm256_castsi256_si128(poly2);
        for (j, out) in dst.iter_mut().enumerate() {
            let lo = src[2 * j];
            let hi = src[2 * j + 1];
            let diff = BinExt([
                GF2_64(lo.0[0].0 ^ hi.0[0].0),
                GF2_64(lo.0[1].0 ^ hi.0[1].0),
                GF2_64(lo.0[2].0 ^ hi.0[2].0),
                GF2_64(lo.0[3].0 ^ hi.0[3].0),
                GF2_64(lo.0[4].0 ^ hi.0[4].0),
            ]);
            let (u01, u23, u4) = mul_unreduced_ymm(&r.0, &diff.0);
            let (r0, r1) = reduce_ymm(u01, poly2);
            let (r2, r3) = reduce_ymm(u23, poly2);
            let r4 = reduce_xmm(u4, poly);
            *out = BinExt([
                GF2_64(lo.0[0].0 ^ r0.0),
                GF2_64(lo.0[1].0 ^ r1.0),
                GF2_64(lo.0[2].0 ^ r2.0),
                GF2_64(lo.0[3].0 ^ r3.0),
                GF2_64(lo.0[4].0 ^ r4.0),
            ]);
        }
    }
}

#[cfg(target_arch = "aarch64")]
mod arm_simd {
    use core::arch::aarch64::vmull_p64;

    use super::{BinExt, GF2_64, fold_y5_unreduced};
    use crate::gf64::reduce128;

    #[inline(always)]
    unsafe fn mul_unreduced_arm(a: &[GF2_64; 5], b: &[GF2_64; 5]) -> [u128; 5] {
        let a = [a[0].0, a[1].0, a[2].0, a[3].0, a[4].0];
        let b = [b[0].0, b[1].0, b[2].0, b[3].0, b[4].0];
        unsafe {
            let d = [
                vmull_p64(a[0], b[0]),
                vmull_p64(a[1], b[1]),
                vmull_p64(a[2], b[2]),
                vmull_p64(a[3], b[3]),
                vmull_p64(a[4], b[4]),
            ];
            let k = |i: usize, j: usize| vmull_p64(a[i] ^ a[j], b[i] ^ b[j]) ^ d[i] ^ d[j];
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
    }

    #[target_feature(enable = "aes")]
    pub unsafe fn mul_arm(a: BinExt, b: BinExt) -> BinExt {
        let u = unsafe { mul_unreduced_arm(&a.0, &b.0) };
        BinExt(u.map(|v| GF2_64(reduce128(v))))
    }

    #[target_feature(enable = "aes")]
    pub unsafe fn square_arm(a: BinExt) -> BinExt {
        let s0 = vmull_p64(a.0[0].0, a.0[0].0);
        let s1 = vmull_p64(a.0[1].0, a.0[1].0);
        let s2 = vmull_p64(a.0[2].0, a.0[2].0);
        let s3 = vmull_p64(a.0[3].0, a.0[3].0);
        let s4 = vmull_p64(a.0[4].0, a.0[4].0);
        BinExt([s0 ^ s4, s3, s1 ^ s4, s3 ^ s4, s2].map(|v| GF2_64(reduce128(v))))
    }

    #[target_feature(enable = "aes")]
    pub unsafe fn mul_gf64_arm(a: BinExt, s: GF2_64) -> BinExt {
        let sr = s.0;
        BinExt(a.0.map(|c| GF2_64(reduce128(vmull_p64(c.0, sr)))))
    }

    #[target_feature(enable = "aes")]
    pub unsafe fn dot_arm(a: &[BinExt], b: &[BinExt]) -> BinExt {
        let mut acc = [0u128; 5];
        for (x, y) in a.iter().zip(b) {
            let u = unsafe { mul_unreduced_arm(&x.0, &y.0) };
            for k in 0..5 {
                acc[k] ^= u[k];
            }
        }
        BinExt(acc.map(|v| GF2_64(reduce128(v))))
    }

    #[target_feature(enable = "aes")]
    pub unsafe fn dot_gf64_arm(a: &[BinExt], b: &[GF2_64]) -> BinExt {
        let mut acc = [0u128; 5];
        for (x, y) in a.iter().zip(b) {
            let yr = y.0;
            for k in 0..5 {
                acc[k] ^= vmull_p64(x.0[k].0, yr);
            }
        }
        BinExt(acc.map(|v| GF2_64(reduce128(v))))
    }

    #[target_feature(enable = "aes")]
    pub unsafe fn fold_slice_arm(src: &[BinExt], r: BinExt, dst: &mut [BinExt]) {
        for (j, out) in dst.iter_mut().enumerate() {
            let lo = src[2 * j];
            let hi = src[2 * j + 1];
            let diff = BinExt([
                GF2_64(lo.0[0].0 ^ hi.0[0].0),
                GF2_64(lo.0[1].0 ^ hi.0[1].0),
                GF2_64(lo.0[2].0 ^ hi.0[2].0),
                GF2_64(lo.0[3].0 ^ hi.0[3].0),
                GF2_64(lo.0[4].0 ^ hi.0[4].0),
            ]);
            let u = unsafe { mul_unreduced_arm(&r.0, &diff.0) };
            *out = BinExt([
                GF2_64(lo.0[0].0 ^ reduce128(u[0])),
                GF2_64(lo.0[1].0 ^ reduce128(u[1])),
                GF2_64(lo.0[2].0 ^ reduce128(u[2])),
                GF2_64(lo.0[3].0 ^ reduce128(u[3])),
                GF2_64(lo.0[4].0 ^ reduce128(u[4])),
            ]);
        }
    }
}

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

    /// Multiply by a `GF(2^64)` scalar (5 carryless muls, whole-function SIMD).
    #[inline(always)]
    pub fn mul_gf64(self, s: GF2_64) -> Self {
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtScalarMul, 1);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 5);
        #[cfg(target_arch = "x86_64")]
        match simd_level() {
            SimdLevel::VpclmulAvx2 => return unsafe { x86_simd::mul_gf64_vpclmul(self, s) },
            SimdLevel::PclmulAvx2 | SimdLevel::Pclmul => return unsafe { x86_simd::mul_gf64_pclmul(self, s) },
            SimdLevel::Portable => {}
        }
        #[cfg(target_arch = "aarch64")]
        if simd_level() == SimdLevel::ArmPmull {
            return unsafe { arm_simd::mul_gf64_arm(self, s) };
        }
        let sr = s.0;
        Self(self.0.map(|c| GF2_64(reduce128(clmul_window(c.0, sr)))))
    }

    #[inline(always)]
    pub fn square(self) -> Self {
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtSquare, 1);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 5);
        #[cfg(target_arch = "x86_64")]
        match simd_level() {
            SimdLevel::VpclmulAvx2 => return unsafe { x86_simd::square_vpclmul(self) },
            SimdLevel::PclmulAvx2 | SimdLevel::Pclmul => return unsafe { x86_simd::square_pclmul(self) },
            SimdLevel::Portable => {}
        }
        #[cfg(target_arch = "aarch64")]
        if simd_level() == SimdLevel::ArmPmull {
            return unsafe { arm_simd::square_arm(self) };
        }
        let s0 = clmul_window(self.0[0].0, self.0[0].0);
        let s1 = clmul_window(self.0[1].0, self.0[1].0);
        let s2 = clmul_window(self.0[2].0, self.0[2].0);
        let s3 = clmul_window(self.0[3].0, self.0[3].0);
        let s4 = clmul_window(self.0[4].0, self.0[4].0);
        let c = [s0 ^ s4, s3, s1 ^ s4, s3 ^ s4, s2];
        Self(c.map(|v| GF2_64(reduce128(v))))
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
        #[cfg(target_arch = "x86_64")]
        match simd_level() {
            SimdLevel::VpclmulAvx2 => return unsafe { x86_simd::mul_vpclmul(self, rhs) },
            SimdLevel::PclmulAvx2 | SimdLevel::Pclmul => return unsafe { x86_simd::mul_pclmul(self, rhs) },
            SimdLevel::Portable => {}
        }
        #[cfg(target_arch = "aarch64")]
        if simd_level() == SimdLevel::ArmPmull {
            return unsafe { arm_simd::mul_arm(self, rhs) };
        }
        Self(mul_unreduced_portable(&self.0, &rhs.0).map(|v| GF2_64(reduce128(v))))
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
        self.mul_gf64(GF2_64(i))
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

/// Lazy-reduced dot product `sum_i a_i * b_i` in `BinExt`: keeps unreduced SIMD accumulators in
/// registers across the entire slice and reduces modulo `X^64 + X^4 + X^3 + X + 1` once at the end.
pub fn dot(a: &[BinExt], b: &[BinExt]) -> BinExt {
    assert_eq!(a.len(), b.len());
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 15 * a.len() as u64);
    #[cfg(target_arch = "x86_64")]
    match simd_level() {
        SimdLevel::VpclmulAvx2 => return unsafe { x86_simd::dot_vpclmul(a, b) },
        SimdLevel::PclmulAvx2 | SimdLevel::Pclmul => return unsafe { x86_simd::dot_pclmul(a, b) },
        SimdLevel::Portable => {}
    }
    #[cfg(target_arch = "aarch64")]
    if simd_level() == SimdLevel::ArmPmull {
        return unsafe { arm_simd::dot_arm(a, b) };
    }
    let mut acc = [0u128; 5];
    for (x, y) in a.iter().zip(b) {
        let u = mul_unreduced_portable(&x.0, &y.0);
        for k in 0..5 {
            acc[k] ^= u[k];
        }
    }
    BinExt(acc.map(|v| GF2_64(reduce128(v))))
}

/// Lazy-reduced dot product `sum_i a_i * b_i` with `GF2_64` scalars `b_i`: whole-loop SIMD with
/// 5 carryless muls per element and 5 reductions total at the end.
pub fn dot_gf64(a: &[BinExt], b: &[GF2_64]) -> BinExt {
    assert_eq!(a.len(), b.len());
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 5 * a.len() as u64);
    #[cfg(target_arch = "x86_64")]
    match simd_level() {
        SimdLevel::VpclmulAvx2 => return unsafe { x86_simd::dot_gf64_vpclmul(a, b) },
        SimdLevel::PclmulAvx2 | SimdLevel::Pclmul => return unsafe { x86_simd::dot_gf64_pclmul(a, b) },
        SimdLevel::Portable => {}
    }
    #[cfg(target_arch = "aarch64")]
    if simd_level() == SimdLevel::ArmPmull {
        return unsafe { arm_simd::dot_gf64_arm(a, b) };
    }
    let mut acc = [0u128; 5];
    for (x, y) in a.iter().zip(b) {
        let yr = y.0;
        for k in 0..5 {
            acc[k] ^= clmul_window(x.0[k].0, yr);
        }
    }
    BinExt(acc.map(|v| GF2_64(reduce128(v))))
}

/// Whole-loop SIMD multilinear fold `dst[j] = src[2j] ^ r * (src[2j] ^ src[2j + 1])`.
pub fn fold_slice(src: &[BinExt], r: BinExt, dst: &mut [BinExt]) {
    assert_eq!(src.len(), 2 * dst.len());
    dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, dst.len() as u64);
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 15 * dst.len() as u64);
    #[cfg(target_arch = "x86_64")]
    match simd_level() {
        SimdLevel::VpclmulAvx2 => {
            unsafe { x86_simd::fold_slice_vpclmul(src, r, dst) };
            return;
        }
        SimdLevel::PclmulAvx2 | SimdLevel::Pclmul => {
            unsafe { x86_simd::fold_slice_pclmul(src, r, dst) };
            return;
        }
        SimdLevel::Portable => {}
    }
    #[cfg(target_arch = "aarch64")]
    if simd_level() == SimdLevel::ArmPmull {
        unsafe { arm_simd::fold_slice_arm(src, r, dst) };
        return;
    }
    for (j, out) in dst.iter_mut().enumerate() {
        let lo = src[2 * j];
        let hi = src[2 * j + 1];
        let u = mul_unreduced_portable(&r.0, &(lo ^ hi).0);
        *out = lo ^ BinExt(u.map(|v| GF2_64(reduce128(v))));
    }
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

    /// The generic sumcheck engine walks a line by repeated addition only when
    /// `INTEGER_NODES` holds. In characteristic two it must not: adding `hi - lo` again
    /// returns to `lo`, so the engine's multiplication path is the one under test here.
    #[test]
    fn binary_nodes_are_not_integer_steps_and_the_engine_still_matches() {
        use dsig_field::Field;
        use dsig_field::sumcheck::{multivariate_message, product_message};
        assert!(!<BinExt as Field>::INTEGER_NODES && !<GF2_64 as Field>::INTEGER_NODES);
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
