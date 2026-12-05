// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Exact small-integer GEMM `C = A_T^T * W` with `A_T in i32^{kdim x t}` (stored transposed) and
//! `W in {i8, i32}^{kdim x n}` into `i32` / `i64` accumulators.
//!
//! Uses L1-cache-blocked (`MC = 8`, `NC = 64`, `KC = 256`), register-tiled runtime-dispatched SIMD
//! microkernels:
//! - `x86_64` `avx2`: `4 x 8` `i64` tile via `_mm256_mul_epi32` + `_mm256_add_epi64` (even/odd lanes
//!   interleaved once at store time, zero register spills) and `4 x 16` `i32` tile via `_mm256_mullo_epi32`.
//! - `aarch64` ASIMD: `4 x 8` `i64` tile via `vmlal_s32` / `vmlal_high_s32` (`smlal` / `smlal2`, 16
//!   accumulators in vector registers) and `4 x 16` `i32` tile via `vmlaq_n_s32`.
//! - Scalar fallback for remainder tails and other architectures.

use crate::par::par_map;

/// Output tile dimensions sized so the block accumulator (`8 * 64 * 8 = 4 KiB`) and active `W` panel
/// (`256 * 64 * 4 = 64 KiB` / `16 KiB` for `i8`) stay resident in L1/L2 cache without thrashing.
pub const GEMM_TB: usize = 32;
pub const GEMM_NB: usize = 64;
const GEMM_KC: usize = 256;

/// Marker trait for supported weight element types (`i8`, `u8`, `i16`, `u16`, `i32`, ...).
pub trait WeightElem: Copy + Into<i32> + Sync {}

impl<T: Copy + Into<i32> + Sync> WeightElem for T {}

pub trait Acc: Copy + Default + Send + Sync + 'static {
    fn mac(&mut self, a: i32, w: i32);

    /// Accumulates a `KC`-step panel `at_panel` (`klen x tl`, row-major in `(k, row)`) times `w_panel`
    /// (`klen x nl`, row-major in `(k, col)`) into `acc` (`tl x nl`, row-major).
    fn gemm_panel(acc: &mut [Self], tl: usize, nl: usize, at_panel: &[i32], w_panel: &[i32], klen: usize);
}

impl Acc for i32 {
    #[inline(always)]
    fn mac(&mut self, a: i32, w: i32) {
        *self = self.wrapping_add(a.wrapping_mul(w));
    }

    fn gemm_panel(acc: &mut [Self], tl: usize, nl: usize, at_panel: &[i32], w_panel: &[i32], klen: usize) {
        #[cfg(target_arch = "x86_64")]
        {
            if std::arch::is_x86_feature_detected!("avx2") {
                // SAFETY: `avx2` verified via runtime CPUID; slice bounds checked by caller.
                unsafe {
                    gemm_panel_i32_avx2(acc, tl, nl, at_panel, w_panel, klen);
                }
                return;
            }
        }
        #[cfg(target_arch = "aarch64")]
        {
            if std::arch::is_aarch64_feature_detected!("neon") {
                // SAFETY: ARM ASIMD verified via runtime detection; slice bounds checked by caller.
                unsafe {
                    gemm_panel_i32_asimd(acc, tl, nl, at_panel, w_panel, klen);
                }
                return;
            }
        }
        gemm_panel_scalar(acc, tl, nl, at_panel, w_panel, klen);
    }
}

impl Acc for i64 {
    #[inline(always)]
    fn mac(&mut self, a: i32, w: i32) {
        *self += a as i64 * w as i64;
    }

    fn gemm_panel(acc: &mut [Self], tl: usize, nl: usize, at_panel: &[i32], w_panel: &[i32], klen: usize) {
        #[cfg(target_arch = "x86_64")]
        {
            if std::arch::is_x86_feature_detected!("avx2") {
                // SAFETY: `avx2` verified via runtime CPUID; slice bounds checked by caller.
                unsafe {
                    gemm_panel_i64_avx2(acc, tl, nl, at_panel, w_panel, klen);
                }
                return;
            }
        }
        #[cfg(target_arch = "aarch64")]
        {
            if std::arch::is_aarch64_feature_detected!("neon") {
                // SAFETY: ARM ASIMD verified via runtime detection; slice bounds checked by caller.
                unsafe {
                    gemm_panel_i64_asimd(acc, tl, nl, at_panel, w_panel, klen);
                }
                return;
            }
        }
        gemm_panel_scalar(acc, tl, nl, at_panel, w_panel, klen);
    }
}

fn gemm_panel_scalar<C: Acc>(acc: &mut [C], tl: usize, nl: usize, at_panel: &[i32], w_panel: &[i32], klen: usize) {
    for kk in 0..klen {
        let arow = &at_panel[kk * tl..(kk + 1) * tl];
        let wrow = &w_panel[kk * nl..(kk + 1) * nl];
        for (r, &a) in arow.iter().enumerate() {
            let dst = &mut acc[r * nl..(r + 1) * nl];
            for (c, &w) in dst.iter_mut().zip(wrow) {
                c.mac(a, w);
            }
        }
    }
}

// ============================================================================
// x86_64 AVX2 Register-Tiled Microkernels
// ============================================================================

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn gemm_panel_i64_avx2(acc: &mut [i64], tl: usize, nl: usize, at_panel: &[i32], w_panel: &[i32], klen: usize) {
    use std::arch::x86_64::{
        __m256i, _mm256_add_epi64, _mm256_loadu_si256, _mm256_mul_epi32, _mm256_set1_epi32, _mm256_setzero_si256,
        _mm256_srli_epi64, _mm256_storeu_si256, _mm256_unpackhi_epi64, _mm256_unpacklo_epi64,
    };
    let mut r = 0usize;
    while r + 4 <= tl {
        let mut c = 0usize;
        while c + 8 <= nl {
            // 4 x 8 i64 register tile: `e*` holds columns [0, 2, 4, 6], `o*` holds columns [1, 3, 5, 7].
            let mut e0 = _mm256_setzero_si256();
            let mut o0 = _mm256_setzero_si256();
            let mut e1 = _mm256_setzero_si256();
            let mut o1 = _mm256_setzero_si256();
            let mut e2 = _mm256_setzero_si256();
            let mut o2 = _mm256_setzero_si256();
            let mut e3 = _mm256_setzero_si256();
            let mut o3 = _mm256_setzero_si256();

            let mut ap = at_panel.as_ptr().add(r);
            let mut wp = w_panel.as_ptr().add(c);
            for _ in 0..klen {
                let wv = _mm256_loadu_si256(wp as *const __m256i);
                let wo = _mm256_srli_epi64(wv, 32);

                let a0 = _mm256_set1_epi32(*ap);
                e0 = _mm256_add_epi64(e0, _mm256_mul_epi32(a0, wv));
                o0 = _mm256_add_epi64(o0, _mm256_mul_epi32(a0, wo));

                let a1 = _mm256_set1_epi32(*ap.add(1));
                e1 = _mm256_add_epi64(e1, _mm256_mul_epi32(a1, wv));
                o1 = _mm256_add_epi64(o1, _mm256_mul_epi32(a1, wo));

                let a2 = _mm256_set1_epi32(*ap.add(2));
                e2 = _mm256_add_epi64(e2, _mm256_mul_epi32(a2, wv));
                o2 = _mm256_add_epi64(o2, _mm256_mul_epi32(a2, wo));

                let a3 = _mm256_set1_epi32(*ap.add(3));
                e3 = _mm256_add_epi64(e3, _mm256_mul_epi32(a3, wv));
                o3 = _mm256_add_epi64(o3, _mm256_mul_epi32(a3, wo));

                ap = ap.add(tl);
                wp = wp.add(nl);
            }
            // Interleave [0, 2, 4, 6] and [1, 3, 5, 7] into [0, 1, 2, 3] and [4, 5, 6, 7] per row,
            // and add into `acc`.
            // Note: `_mm256_unpacklo_epi64(e, o)` yields [e0, o0 | e2, o2] = [col0, col1, col4, col5]
            // and `_mm256_unpackhi_epi64(e, o)` yields [e1, o1 | e3, o3] = [col2, col3, col6, col7].
            // Permute 128-bit lanes cleanly via `_mm256_permute2x128_si256`.
            use std::arch::x86_64::_mm256_permute2x128_si256;
            let pairs = [(e0, o0), (e1, o1), (e2, o2), (e3, o3)];
            for (dr, (ev, od)) in pairs.into_iter().enumerate() {
                let lo = _mm256_unpacklo_epi64(ev, od); // [0, 1, 4, 5]
                let hi = _mm256_unpackhi_epi64(ev, od); // [2, 3, 6, 7]
                let v03 = _mm256_permute2x128_si256(lo, hi, 0x20); // [0, 1, 2, 3]
                let v47 = _mm256_permute2x128_si256(lo, hi, 0x31); // [4, 5, 6, 7]
                let dp = acc.as_mut_ptr().add((r + dr) * nl + c);
                let cur0 = _mm256_loadu_si256(dp as *const __m256i);
                let cur1 = _mm256_loadu_si256(dp.add(4) as *const __m256i);
                _mm256_storeu_si256(dp as *mut __m256i, _mm256_add_epi64(cur0, v03));
                _mm256_storeu_si256(dp.add(4) as *mut __m256i, _mm256_add_epi64(cur1, v47));
            }
            c += 8;
        }
        // Remaining columns (< 8) for these 4 rows.
        if c < nl {
            for kk in 0..klen {
                let arow = &at_panel[kk * tl + r..kk * tl + r + 4];
                let wtail = &w_panel[kk * nl + c..(kk + 1) * nl];
                for dr in 0..4 {
                    let a = arow[dr] as i64;
                    let dst = &mut acc[(r + dr) * nl + c..(r + dr + 1) * nl];
                    for (d, &w) in dst.iter_mut().zip(wtail) {
                        *d += a * w as i64;
                    }
                }
            }
        }
        r += 4;
    }
    // Remaining rows (< 4).
    if r < tl {
        for kk in 0..klen {
            let wrow = &w_panel[kk * nl..(kk + 1) * nl];
            for rr in r..tl {
                let a = at_panel[kk * tl + rr] as i64;
                let dst = &mut acc[rr * nl..(rr + 1) * nl];
                for (d, &w) in dst.iter_mut().zip(wrow) {
                    *d += a * w as i64;
                }
            }
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn gemm_panel_i32_avx2(acc: &mut [i32], tl: usize, nl: usize, at_panel: &[i32], w_panel: &[i32], klen: usize) {
    use std::arch::x86_64::{
        __m256i, _mm256_add_epi32, _mm256_loadu_si256, _mm256_mullo_epi32, _mm256_set1_epi32, _mm256_storeu_si256,
    };
    let mut r = 0usize;
    while r + 4 <= tl {
        let mut c = 0usize;
        while c + 16 <= nl {
            let p0 = acc.as_mut_ptr().add(r * nl + c);
            let p1 = acc.as_mut_ptr().add((r + 1) * nl + c);
            let p2 = acc.as_mut_ptr().add((r + 2) * nl + c);
            let p3 = acc.as_mut_ptr().add((r + 3) * nl + c);
            let mut c00 = _mm256_loadu_si256(p0 as *const __m256i);
            let mut c01 = _mm256_loadu_si256(p0.add(8) as *const __m256i);
            let mut c10 = _mm256_loadu_si256(p1 as *const __m256i);
            let mut c11 = _mm256_loadu_si256(p1.add(8) as *const __m256i);
            let mut c20 = _mm256_loadu_si256(p2 as *const __m256i);
            let mut c21 = _mm256_loadu_si256(p2.add(8) as *const __m256i);
            let mut c30 = _mm256_loadu_si256(p3 as *const __m256i);
            let mut c31 = _mm256_loadu_si256(p3.add(8) as *const __m256i);

            let mut ap = at_panel.as_ptr().add(r);
            let mut wp = w_panel.as_ptr().add(c);
            for _ in 0..klen {
                let w0 = _mm256_loadu_si256(wp as *const __m256i);
                let w1 = _mm256_loadu_si256(wp.add(8) as *const __m256i);

                let a0 = _mm256_set1_epi32(*ap);
                c00 = _mm256_add_epi32(c00, _mm256_mullo_epi32(a0, w0));
                c01 = _mm256_add_epi32(c01, _mm256_mullo_epi32(a0, w1));

                let a1 = _mm256_set1_epi32(*ap.add(1));
                c10 = _mm256_add_epi32(c10, _mm256_mullo_epi32(a1, w0));
                c11 = _mm256_add_epi32(c11, _mm256_mullo_epi32(a1, w1));

                let a2 = _mm256_set1_epi32(*ap.add(2));
                c20 = _mm256_add_epi32(c20, _mm256_mullo_epi32(a2, w0));
                c21 = _mm256_add_epi32(c21, _mm256_mullo_epi32(a2, w1));

                let a3 = _mm256_set1_epi32(*ap.add(3));
                c30 = _mm256_add_epi32(c30, _mm256_mullo_epi32(a3, w0));
                c31 = _mm256_add_epi32(c31, _mm256_mullo_epi32(a3, w1));

                ap = ap.add(tl);
                wp = wp.add(nl);
            }
            _mm256_storeu_si256(p0 as *mut __m256i, c00);
            _mm256_storeu_si256(p0.add(8) as *mut __m256i, c01);
            _mm256_storeu_si256(p1 as *mut __m256i, c10);
            _mm256_storeu_si256(p1.add(8) as *mut __m256i, c11);
            _mm256_storeu_si256(p2 as *mut __m256i, c20);
            _mm256_storeu_si256(p2.add(8) as *mut __m256i, c21);
            _mm256_storeu_si256(p3 as *mut __m256i, c30);
            _mm256_storeu_si256(p3.add(8) as *mut __m256i, c31);
            c += 16;
        }
        if c < nl {
            for kk in 0..klen {
                let arow = &at_panel[kk * tl + r..kk * tl + r + 4];
                let wtail = &w_panel[kk * nl + c..(kk + 1) * nl];
                for dr in 0..4 {
                    let a = arow[dr];
                    let dst = &mut acc[(r + dr) * nl + c..(r + dr + 1) * nl];
                    for (d, &w) in dst.iter_mut().zip(wtail) {
                        *d = d.wrapping_add(a.wrapping_mul(w));
                    }
                }
            }
        }
        r += 4;
    }
    if r < tl {
        for kk in 0..klen {
            let wrow = &w_panel[kk * nl..(kk + 1) * nl];
            for rr in r..tl {
                let a = at_panel[kk * tl + rr];
                let dst = &mut acc[rr * nl..(rr + 1) * nl];
                for (d, &w) in dst.iter_mut().zip(wrow) {
                    *d = d.wrapping_add(a.wrapping_mul(w));
                }
            }
        }
    }
}

// ============================================================================
// aarch64 ASIMD Register-Tiled Microkernels
// ============================================================================

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
unsafe fn gemm_panel_i64_asimd(acc: &mut [i64], tl: usize, nl: usize, at_panel: &[i32], w_panel: &[i32], klen: usize) {
    use std::arch::aarch64::{
        vdupq_n_s32, vget_low_s32, vld1q_s32, vld1q_s64, vmlal_high_s32, vmlal_s32, vst1q_s64,
    };
    let mut r = 0usize;
    while r + 4 <= tl {
        let mut c = 0usize;
        while c + 8 <= nl {
            let p0 = acc.as_mut_ptr().add(r * nl + c);
            let p1 = acc.as_mut_ptr().add((r + 1) * nl + c);
            let p2 = acc.as_mut_ptr().add((r + 2) * nl + c);
            let p3 = acc.as_mut_ptr().add((r + 3) * nl + c);

            let mut c00 = vld1q_s64(p0);
            let mut c01 = vld1q_s64(p0.add(2));
            let mut c02 = vld1q_s64(p0.add(4));
            let mut c03 = vld1q_s64(p0.add(6));

            let mut c10 = vld1q_s64(p1);
            let mut c11 = vld1q_s64(p1.add(2));
            let mut c12 = vld1q_s64(p1.add(4));
            let mut c13 = vld1q_s64(p1.add(6));

            let mut c20 = vld1q_s64(p2);
            let mut c21 = vld1q_s64(p2.add(2));
            let mut c22 = vld1q_s64(p2.add(4));
            let mut c23 = vld1q_s64(p2.add(6));

            let mut c30 = vld1q_s64(p3);
            let mut c31 = vld1q_s64(p3.add(2));
            let mut c32 = vld1q_s64(p3.add(4));
            let mut c33 = vld1q_s64(p3.add(6));

            let mut ap = at_panel.as_ptr().add(r);
            let mut wp = w_panel.as_ptr().add(c);
            for _ in 0..klen {
                let w0 = vld1q_s32(wp);
                let w1 = vld1q_s32(wp.add(4));
                let w0l = vget_low_s32(w0);
                let w1l = vget_low_s32(w1);

                let a0 = vdupq_n_s32(*ap);
                let a0l = vget_low_s32(a0);
                c00 = vmlal_s32(c00, a0l, w0l);
                c01 = vmlal_high_s32(c01, a0, w0);
                c02 = vmlal_s32(c02, a0l, w1l);
                c03 = vmlal_high_s32(c03, a0, w1);

                let a1 = vdupq_n_s32(*ap.add(1));
                let a1l = vget_low_s32(a1);
                c10 = vmlal_s32(c10, a1l, w0l);
                c11 = vmlal_high_s32(c11, a1, w0);
                c12 = vmlal_s32(c12, a1l, w1l);
                c13 = vmlal_high_s32(c13, a1, w1);

                let a2 = vdupq_n_s32(*ap.add(2));
                let a2l = vget_low_s32(a2);
                c20 = vmlal_s32(c20, a2l, w0l);
                c21 = vmlal_high_s32(c21, a2, w0);
                c22 = vmlal_s32(c22, a2l, w1l);
                c23 = vmlal_high_s32(c23, a2, w1);

                let a3 = vdupq_n_s32(*ap.add(3));
                let a3l = vget_low_s32(a3);
                c30 = vmlal_s32(c30, a3l, w0l);
                c31 = vmlal_high_s32(c31, a3, w0);
                c32 = vmlal_s32(c32, a3l, w1l);
                c33 = vmlal_high_s32(c33, a3, w1);

                ap = ap.add(tl);
                wp = wp.add(nl);
            }

            vst1q_s64(p0, c00);
            vst1q_s64(p0.add(2), c01);
            vst1q_s64(p0.add(4), c02);
            vst1q_s64(p0.add(6), c03);

            vst1q_s64(p1, c10);
            vst1q_s64(p1.add(2), c11);
            vst1q_s64(p1.add(4), c12);
            vst1q_s64(p1.add(6), c13);

            vst1q_s64(p2, c20);
            vst1q_s64(p2.add(2), c21);
            vst1q_s64(p2.add(4), c22);
            vst1q_s64(p2.add(6), c23);

            vst1q_s64(p3, c30);
            vst1q_s64(p3.add(2), c31);
            vst1q_s64(p3.add(4), c32);
            vst1q_s64(p3.add(6), c33);
            c += 8;
        }
        if c < nl {
            for kk in 0..klen {
                let arow = &at_panel[kk * tl + r..kk * tl + r + 4];
                let wtail = &w_panel[kk * nl + c..(kk + 1) * nl];
                for dr in 0..4 {
                    let a = arow[dr] as i64;
                    let dst = &mut acc[(r + dr) * nl + c..(r + dr + 1) * nl];
                    for (d, &w) in dst.iter_mut().zip(wtail) {
                        *d += a * w as i64;
                    }
                }
            }
        }
        r += 4;
    }
    if r < tl {
        for kk in 0..klen {
            let wrow = &w_panel[kk * nl..(kk + 1) * nl];
            for rr in r..tl {
                let a = at_panel[kk * tl + rr] as i64;
                let dst = &mut acc[rr * nl..(rr + 1) * nl];
                for (d, &w) in dst.iter_mut().zip(wrow) {
                    *d += a * w as i64;
                }
            }
        }
    }
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
unsafe fn gemm_panel_i32_asimd(acc: &mut [i32], tl: usize, nl: usize, at_panel: &[i32], w_panel: &[i32], klen: usize) {
    use std::arch::aarch64::{vld1q_s32, vmlaq_n_s32, vst1q_s32};
    let mut r = 0usize;
    while r + 4 <= tl {
        let mut c = 0usize;
        while c + 16 <= nl {
            let p0 = acc.as_mut_ptr().add(r * nl + c);
            let p1 = acc.as_mut_ptr().add((r + 1) * nl + c);
            let p2 = acc.as_mut_ptr().add((r + 2) * nl + c);
            let p3 = acc.as_mut_ptr().add((r + 3) * nl + c);

            let mut c00 = vld1q_s32(p0);
            let mut c01 = vld1q_s32(p0.add(4));
            let mut c02 = vld1q_s32(p0.add(8));
            let mut c03 = vld1q_s32(p0.add(12));

            let mut c10 = vld1q_s32(p1);
            let mut c11 = vld1q_s32(p1.add(4));
            let mut c12 = vld1q_s32(p1.add(8));
            let mut c13 = vld1q_s32(p1.add(12));

            let mut c20 = vld1q_s32(p2);
            let mut c21 = vld1q_s32(p2.add(4));
            let mut c22 = vld1q_s32(p2.add(8));
            let mut c23 = vld1q_s32(p2.add(12));

            let mut c30 = vld1q_s32(p3);
            let mut c31 = vld1q_s32(p3.add(4));
            let mut c32 = vld1q_s32(p3.add(8));
            let mut c33 = vld1q_s32(p3.add(12));

            let mut ap = at_panel.as_ptr().add(r);
            let mut wp = w_panel.as_ptr().add(c);
            for _ in 0..klen {
                let w0 = vld1q_s32(wp);
                let w1 = vld1q_s32(wp.add(4));
                let w2 = vld1q_s32(wp.add(8));
                let w3 = vld1q_s32(wp.add(12));

                let a0 = *ap;
                c00 = vmlaq_n_s32(c00, w0, a0);
                c01 = vmlaq_n_s32(c01, w1, a0);
                c02 = vmlaq_n_s32(c02, w2, a0);
                c03 = vmlaq_n_s32(c03, w3, a0);

                let a1 = *ap.add(1);
                c10 = vmlaq_n_s32(c10, w0, a1);
                c11 = vmlaq_n_s32(c11, w1, a1);
                c12 = vmlaq_n_s32(c12, w2, a1);
                c13 = vmlaq_n_s32(c13, w3, a1);

                let a2 = *ap.add(2);
                c20 = vmlaq_n_s32(c20, w0, a2);
                c21 = vmlaq_n_s32(c21, w1, a2);
                c22 = vmlaq_n_s32(c22, w2, a2);
                c23 = vmlaq_n_s32(c23, w3, a2);

                let a3 = *ap.add(3);
                c30 = vmlaq_n_s32(c30, w0, a3);
                c31 = vmlaq_n_s32(c31, w1, a3);
                c32 = vmlaq_n_s32(c32, w2, a3);
                c33 = vmlaq_n_s32(c33, w3, a3);

                ap = ap.add(tl);
                wp = wp.add(nl);
            }

            vst1q_s32(p0, c00);
            vst1q_s32(p0.add(4), c01);
            vst1q_s32(p0.add(8), c02);
            vst1q_s32(p0.add(12), c03);

            vst1q_s32(p1, c10);
            vst1q_s32(p1.add(4), c11);
            vst1q_s32(p1.add(8), c12);
            vst1q_s32(p1.add(12), c13);

            vst1q_s32(p2, c20);
            vst1q_s32(p2.add(4), c21);
            vst1q_s32(p2.add(8), c22);
            vst1q_s32(p2.add(12), c23);

            vst1q_s32(p3, c30);
            vst1q_s32(p3.add(4), c31);
            vst1q_s32(p3.add(8), c32);
            vst1q_s32(p3.add(12), c33);
            c += 16;
        }
        if c < nl {
            for kk in 0..klen {
                let arow = &at_panel[kk * tl + r..kk * tl + r + 4];
                let wtail = &w_panel[kk * nl + c..(kk + 1) * nl];
                for dr in 0..4 {
                    let a = arow[dr];
                    let dst = &mut acc[(r + dr) * nl + c..(r + dr + 1) * nl];
                    for (d, &w) in dst.iter_mut().zip(wtail) {
                        *d = d.wrapping_add(a.wrapping_mul(w));
                    }
                }
            }
        }
        r += 4;
    }
    if r < tl {
        for kk in 0..klen {
            let wrow = &w_panel[kk * nl..(kk + 1) * nl];
            for rr in r..tl {
                let a = at_panel[kk * tl + rr];
                let dst = &mut acc[rr * nl..(rr + 1) * nl];
                for (d, &w) in dst.iter_mut().zip(wrow) {
                    *d = d.wrapping_add(a.wrapping_mul(w));
                }
            }
        }
    }
}

/// `C[i][j] = sum_kk at[kk * t + i] * w[kk * n + j]`, row-major `t x n`.
/// The caller guarantees `kdim * max|a| * max|w|` fits the accumulator.
pub fn gemm_at_w<W: WeightElem, C: Acc>(at: &[i32], t: usize, kdim: usize, w: &[W], n: usize) -> Vec<C> {
    assert_eq!(at.len(), kdim * t);
    assert_eq!(w.len(), kdim * n);
    let mut out = vec![C::default(); t * n];
    if t == 0 || n == 0 || kdim == 0 {
        return out;
    }
    let (tb_cnt, nb_cnt) = (t.div_ceil(GEMM_TB), n.div_ceil(GEMM_NB));
    let blocks = par_map(tb_cnt * nb_cnt, |blk| {
        let (tb, nb) = (blk / nb_cnt, blk % nb_cnt);
        let (t0, t1) = (tb * GEMM_TB, ((tb + 1) * GEMM_TB).min(t));
        let (n0, n1) = (nb * GEMM_NB, ((nb + 1) * GEMM_NB).min(n));
        let (tl, nl) = (t1 - t0, n1 - n0);
        let mut acc = vec![C::default(); tl * nl];
        let mut a_pack = vec![0i32; GEMM_KC.min(kdim) * tl];
        let mut w_pack = vec![0i32; GEMM_KC.min(kdim) * nl];
        for k0 in (0..kdim).step_by(GEMM_KC) {
            let klen = GEMM_KC.min(kdim - k0);
            for kk in 0..klen {
                a_pack[kk * tl..(kk + 1) * tl].copy_from_slice(&at[(k0 + kk) * t + t0..(k0 + kk) * t + t1]);
                let wsrc = &w[(k0 + kk) * n + n0..(k0 + kk) * n + n1];
                let wdst = &mut w_pack[kk * nl..(kk + 1) * nl];
                for (d, &s) in wdst.iter_mut().zip(wsrc) {
                    *d = s.into();
                }
            }
            C::gemm_panel(&mut acc, tl, nl, &a_pack[..klen * tl], &w_pack[..klen * nl], klen);
        }
        acc
    });
    for (blk, acc) in blocks.into_iter().enumerate() {
        let (tb, nb) = (blk / nb_cnt, blk % nb_cnt);
        let (t0, n0) = (tb * GEMM_TB, nb * GEMM_NB);
        let nl = (n - n0).min(GEMM_NB);
        for (tt, row) in acc.chunks_exact(nl).enumerate() {
            out[(t0 + tt) * n + n0..(t0 + tt) * n + n0 + nl].copy_from_slice(row);
        }
    }
    out
}

/// Splits row-major `a in [0, 2^(2 * shift))^{rows x cols}` into `[lo | hi]` limbs (`a = hi * 2^shift + lo`)
/// laid out transposed as one `cols x (2 * rows)` operand: row `c` holds `lo[0..rows]` then `hi[0..rows]`.
pub fn split_limbs_transposed(a: &[u64], rows: usize, cols: usize, shift: u32) -> Vec<i32> {
    assert_eq!(a.len(), rows * cols);
    assert!(shift <= 31);
    let mask = (1u64 << shift) - 1;
    let mut out = vec![0i32; 2 * rows * cols];
    for (r, row) in a.chunks_exact(cols).enumerate() {
        for (c, &v) in row.iter().enumerate() {
            debug_assert!(v >> (2 * shift) == 0);
            out[c * 2 * rows + r] = (v & mask) as i32;
            out[c * 2 * rows + rows + r] = (v >> shift) as i32;
        }
    }
    out
}

/// Transposes row-major `rows x cols` into `cols x rows`.
pub fn transpose<T: Copy + Default>(a: &[T], rows: usize, cols: usize) -> Vec<T> {
    assert_eq!(a.len(), rows * cols);
    let mut out = vec![T::default(); rows * cols];
    for (r, row) in a.chunks_exact(cols).enumerate() {
        for (c, &v) in row.iter().enumerate() {
            out[c * rows + r] = v;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gemm_at_w_matches_naive_across_block_edges() {
        let mut s = 7u64;
        let mut rnd = |m: i64| {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((s >> 33) as i64 % (2 * m + 1)) - m
        };
        for (t, kdim, n) in [(1, 1, 1), (33, 17, 257), (2 * GEMM_TB + 3, 270, GEMM_NB + 19), (7, 64, 3), (16, 300, 64)] {
            let a: Vec<i32> = (0..t * kdim).map(|_| rnd(1 << 23) as i32).collect();
            let w: Vec<i8> = (0..kdim * n).map(|_| rnd(127) as i8).collect();
            let at = transpose(&a, t, kdim);
            let c: Vec<i64> = gemm_at_w(&at, t, kdim, &w, n);
            for i in 0..t {
                for j in 0..n {
                    let want: i64 = (0..kdim).map(|l| a[i * kdim + l] as i64 * w[l * n + j] as i64).sum();
                    assert_eq!(c[i * n + j], want, "i64 mismatch at ({i},{j}) for ({t},{kdim},{n})");
                }
            }
            // Also verify `i32` accumulator microkernel with small operands.
            let a32: Vec<i32> = (0..t * kdim).map(|_| rnd(200) as i32).collect();
            let at32 = transpose(&a32, t, kdim);
            let c32: Vec<i32> = gemm_at_w(&at32, t, kdim, &w, n);
            for i in 0..t {
                for j in 0..n {
                    let want: i32 = (0..kdim).map(|l| a32[i * kdim + l] * w[l * n + j] as i32).sum();
                    assert_eq!(c32[i * n + j], want, "i32 mismatch at ({i},{j}) for ({t},{kdim},{n})");
                }
            }
        }
    }

    #[test]
    fn split_limbs_round_trips() {
        let a: Vec<u64> = (0..12u64).map(|i| (i * 0x1234_5678_9ABC) & ((1 << 48) - 1)).collect();
        let st = split_limbs_transposed(&a, 3, 4, 24);
        for r in 0..3 {
            for c in 0..4 {
                let (lo, hi) = (st[c * 6 + r] as u64, st[c * 6 + 3 + r] as u64);
                assert_eq!((hi << 24) + lo, a[r * 4 + c]);
            }
        }
    }
}
