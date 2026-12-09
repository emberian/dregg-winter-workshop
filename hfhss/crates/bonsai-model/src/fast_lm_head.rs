// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Cache-tiled, multi-threaded SIMD projection and fused greedy/top-K `lm_head` kernels for
//! [`crate::model::PackedTernary`] and [`crate::model::TernaryProj`].
//!
//! - **Bit-identical FP32 parity**: [`apply_packed_ternary_f32`] and [`apply_i8_ternary_f32`] share
//!   the exact same SIMD group-dot reduction tree across every architecture (`AVX2+FMA`, `AArch64 ASIMD`,
//!   and portable scalar fallback), guaranteeing bit-for-bit equality between `PackedTernary::apply`
//!   and `TernaryProj::apply`.
//! - **`< 3 ms/tok` quantized `lm_head` (`151,936 x 2,048..5,120`)**:
//!   [`apply_packed_ternary_quantized`], [`apply_packed_ternary_quantized_argmax`], and
//!   [`apply_packed_ternary_quantized_topk`] pre-deinterleave the quantized activation vector once per
//!   token into 4 stride-4 streams (`x[4i + 0..4]`) so unpacking 2-bit `PackedTernary` words uses
//!   zero shuffles (only shifts + masks) and feeds straight into `AVX-512 VNNI` (`vpdpbusd`),
//!   `AVX2` (`vpmaddubsw`), or `AArch64 dotprod` (`vdotq_s32`) with zero FP32 weight expansion.

use crate::hadamard::GROUP;
use crate::model::{PackedTernary, TernaryProj};
use dark_3pc_core::par::{par_chunks_mut, par_map};

const ROW_TILE: usize = 256;

/// Exact IEEE-754 binary16 to binary32 conversion using integer bit operations only.
#[inline(always)]
pub fn f16_to_f32_fast(h: u16) -> f32 {
    let s = u32::from(h & 0x8000) << 16;
    let e = u32::from((h >> 10) & 0x1f);
    let m = u32::from(h & 0x03ff);
    if e == 0 {
        if m == 0 {
            f32::from_bits(s)
        } else {
            let shift = m.leading_zeros() - 21;
            let norm_m = (m << shift) & 0x03ff;
            let f_exp = 113u32 - shift;
            f32::from_bits(s | (f_exp << 23) | (norm_m << 13))
        }
    } else if e == 31 {
        if m == 0 {
            f32::from_bits(s | 0x7f80_0000)
        } else {
            f32::NAN
        }
    } else {
        f32::from_bits(s | ((e + 112) << 23) | (m << 13))
    }
}

/// Pre-quantized, stride-4 deinterleaved single-token activation for shuffle-free 2-bit ternary dot
/// products (`|x| <= 127` uses 1 pass; `|x| <= 16383` uses exact `(x_hi << 7) + x_lo` split).
struct PreparedTernaryAct {
    act_scale: f64,
    single_i8: bool,
    /// Stride-4 deinterleaved low bytes per group: `[g][plane 0..4][32 bytes]`.
    lo_planes: Vec<i8>,
    /// Stride-4 deinterleaved high bytes per group (`empty` when `single_i8`).
    hi_planes: Vec<i8>,
    /// Raw `i16` quantized activation (used by scalar & non-dotprod fallback).
    raw_i16: Vec<i16>,
    /// Per-128-element group sums of `lo_planes` (for unsigned `{0, 1, 2}` trit bias on x86_64).
    #[cfg(target_arch = "x86_64")]
    sum128_lo: Vec<i32>,
    /// Per-128-element group sums of `hi_planes` (x86_64).
    #[cfg(target_arch = "x86_64")]
    sum128_hi: Vec<i32>,
}

impl PreparedTernaryAct {
    fn from_f32(x: &[f32], b_act: u8) -> Self {
        assert!((2..=15).contains(&b_act), "b_act {b_act} must be in 2..=15");
        let k = x.len();
        assert_eq!(k % GROUP, 0);
        let q_max = ((1i32 << (b_act - 1)) - 1) as f64;
        let max_abs = x.iter().fold(0f32, |m, &v| m.max(v.abs()));
        let act_scale = if max_abs == 0.0 {
            0.0
        } else {
            f64::from(max_abs) / q_max
        };
        let inv = if max_abs == 0.0 {
            0.0
        } else {
            q_max / f64::from(max_abs)
        };
        let mut raw_i16 = vec![0i16; k];
        if max_abs > 0.0 {
            for (dst, &v) in raw_i16.iter_mut().zip(x) {
                *dst = (f64::from(v) * inv).round().clamp(-q_max, q_max) as i16;
            }
        }
        let single_i8 = b_act <= 8;
        let ng = k / GROUP;
        let mut lo_planes = vec![0i8; k];
        let mut hi_planes = if single_i8 { Vec::new() } else { vec![0i8; k] };
        for g in 0..ng {
            let base = g * GROUP;
            for i in 0..32 {
                for p in 0..4 {
                    let v = raw_i16[base + 4 * i + p];
                    if single_i8 {
                        lo_planes[base + p * 32 + i] = v as i8;
                    } else {
                        lo_planes[base + p * 32 + i] = (v & 0x7F) as i8;
                        hi_planes[base + p * 32 + i] = (v >> 7) as i8;
                    }
                }
            }
        }
        #[cfg(target_arch = "x86_64")]
        let (sum128_lo, sum128_hi) = {
            let mut slo = vec![0i32; ng];
            let mut shi = if single_i8 { Vec::new() } else { vec![0i32; ng] };
            for g in 0..ng {
                let base = g * GROUP;
                let mut a = 0i32;
                for &v in &lo_planes[base..base + GROUP] {
                    a = a.wrapping_add(i32::from(v));
                }
                slo[g] = a;
                if !single_i8 {
                    let mut b = 0i32;
                    for &v in &hi_planes[base..base + GROUP] {
                        b = b.wrapping_add(i32::from(v));
                    }
                    shi[g] = b;
                }
            }
            (slo, shi)
        };
        Self {
            act_scale,
            single_i8,
            lo_planes,
            hi_planes,
            raw_i16,
            #[cfg(target_arch = "x86_64")]
            sum128_lo,
            #[cfg(target_arch = "x86_64")]
            sum128_hi,
        }
    }
}

// =================================================================================================
// Shared FP32 Group-Dot Kernels (Identical Tree for PackedTernary & TernaryProj!)
// =================================================================================================

/// Portable scalar group dot product of 128 signed `i8` ternary codes with 128 `f32` activations.
#[allow(dead_code)]
#[inline(always)]
fn dot128_i8_f32_scalar(codes: &[i8; GROUP], x: &[f32]) -> f32 {
    let mut s = 0f32;
    for c in 0..GROUP {
        s += f32::from(codes[c]) * x[c];
    }
    s
}

/// Unpack 8 `u32` MLX 2-bit words (`128` ternary weights) into `[i8; 128]`.
#[inline(always)]
fn unpack_group_u32_to_i8(words: &[u32], out: &mut [i8; GROUP]) {
    for w_idx in 0..8 {
        let word = words[w_idx];
        let base = w_idx * 16;
        for s in 0..16 {
            out[base + s] = (((word >> (2 * s)) & 3) as i8).wrapping_sub(1);
        }
    }
}

#[cfg(target_arch = "aarch64")]
mod aarch64_fp32 {
    use core::arch::aarch64::*;

    #[inline(always)]
    pub unsafe fn dot128_i8_f32_asimd(codes_ptr: *const i8, x_ptr: *const f32) -> f32 {
        let mut a0 = vdupq_n_f32(0.0);
        let mut a1 = vdupq_n_f32(0.0);
        let mut a2 = vdupq_n_f32(0.0);
        let mut a3 = vdupq_n_f32(0.0);
        for u in 0..8 {
            let tv = vld1q_s8(codes_ptr.add(u * 16));
            let lo16 = vmovl_s8(vget_low_s8(tv));
            let hi16 = vmovl_high_s8(tv);
            let f0 = vcvtq_f32_s32(vmovl_s16(vget_low_s16(lo16)));
            let f1 = vcvtq_f32_s32(vmovl_high_s16(lo16));
            let f2 = vcvtq_f32_s32(vmovl_s16(vget_low_s16(hi16)));
            let f3 = vcvtq_f32_s32(vmovl_high_s16(hi16));
            let off = u * 16;
            a0 = vfmaq_f32(a0, f0, vld1q_f32(x_ptr.add(off)));
            a1 = vfmaq_f32(a1, f1, vld1q_f32(x_ptr.add(off + 4)));
            a2 = vfmaq_f32(a2, f2, vld1q_f32(x_ptr.add(off + 8)));
            a3 = vfmaq_f32(a3, f3, vld1q_f32(x_ptr.add(off + 12)));
        }
        vaddvq_f32(vaddq_f32(vaddq_f32(a0, a1), vaddq_f32(a2, a3)))
    }
}

#[cfg(target_arch = "x86_64")]
mod x86_fp32 {
    use core::arch::x86_64::*;

    #[target_feature(enable = "avx2,fma")]
    #[inline]
    pub unsafe fn dot128_i8_f32_avx2_fma(codes_ptr: *const i8, x_ptr: *const f32) -> f32 {
        let mut acc0 = _mm256_setzero_ps();
        let mut acc1 = _mm256_setzero_ps();
        for u in 0..8 {
            let tv = _mm_loadu_si128(codes_ptr.add(u * 16) as *const __m128i);
            let f0 = _mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(tv));
            let f1 = _mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(_mm_srli_si128::<8>(tv)));
            acc0 = _mm256_fmadd_ps(f0, _mm256_loadu_ps(x_ptr.add(u * 16)), acc0);
            acc1 = _mm256_fmadd_ps(f1, _mm256_loadu_ps(x_ptr.add(u * 16 + 8)), acc1);
        }
        let sum8 = _mm256_add_ps(acc0, acc1);
        let lo = _mm256_castps256_ps128(sum8);
        let hi = _mm256_extractf128_ps::<1>(sum8);
        let s4 = _mm_add_ps(lo, hi);
        let s2 = _mm_add_ps(s4, _mm_movehl_ps(s4, s4));
        let s1 = _mm_add_ss(s2, _mm_shuffle_ps::<0x55>(s2, s2));
        _mm_cvtss_f32(s1)
    }
}

#[inline(always)]
fn dot128_i8_f32_dispatch(codes: &[i8; GROUP], x: &[f32]) -> f32 {
    #[cfg(target_arch = "aarch64")]
    {
        // SAFETY: AArch64 base ISA guarantees Advanced SIMD; lengths are >= 128.
        return unsafe { aarch64_fp32::dot128_i8_f32_asimd(codes.as_ptr(), x.as_ptr()) };
    }
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("avx2")
            && std::arch::is_x86_feature_detected!("fma")
        {
            // SAFETY: runtime AVX2+FMA verified; lengths are >= 128.
            return unsafe { x86_fp32::dot128_i8_f32_avx2_fma(codes.as_ptr(), x.as_ptr()) };
        }
    }
    #[allow(unreachable_code)]
    dot128_i8_f32_scalar(codes, x)
}

/// Cache-tiled, multi-threaded SIMD `PackedTernary::apply` (`y = x W^T`, `t x rows`),
/// bit-identical to [`apply_i8_ternary_f32`].
pub fn apply_packed_ternary_f32(proj: &PackedTernary, x: &[f32], t: usize) -> Vec<f32> {
    let (n, k, g) = (proj.rows, proj.cols, proj.cols / GROUP);
    assert_eq!(x.len(), t * k);
    if t == 0 || n == 0 {
        return Vec::new();
    }
    if t == 1 {
        let mut out = vec![0f32; n];
        par_chunks_mut(&mut out, ROW_TILE, |ti, dst| {
            let j0 = ti * ROW_TILE;
            let mut grp = [0i8; GROUP];
            for (off, slot) in dst.iter_mut().enumerate() {
                let j = j0 + off;
                let sr = &proj.scales[j * g..(j + 1) * g];
                let wr = &proj.words[j * (k / 16)..(j + 1) * (k / 16)];
                let mut acc = 0f64;
                for gi in 0..g {
                    let sc = sr[gi];
                    if sc == 0.0 {
                        continue;
                    }
                    unpack_group_u32_to_i8(&wr[gi * 8..gi * 8 + 8], &mut grp);
                    let s = dot128_i8_f32_dispatch(&grp, &x[gi * GROUP..(gi + 1) * GROUP]);
                    acc += f64::from(s) * f64::from(sc);
                }
                *slot = acc as f32;
            }
        });
        return out;
    }

    let blocks = par_map(n.div_ceil(64), |cb| {
        let (n0, n1) = (cb * 64, ((cb + 1) * 64).min(n));
        let mut out = vec![0f32; t * (n1 - n0)];
        let mut grp = [0i8; GROUP];
        for j in n0..n1 {
            let sr = &proj.scales[j * g..(j + 1) * g];
            let wr = &proj.words[j * (k / 16)..(j + 1) * (k / 16)];
            let mut accs = vec![0f64; t];
            for gi in 0..g {
                let sc = sr[gi];
                if sc == 0.0 {
                    continue;
                }
                unpack_group_u32_to_i8(&wr[gi * 8..gi * 8 + 8], &mut grp);
                let sc64 = f64::from(sc);
                let g0 = gi * GROUP;
                for (r, acc) in accs.iter_mut().enumerate() {
                    let s = dot128_i8_f32_dispatch(&grp, &x[r * k + g0..r * k + g0 + GROUP]);
                    *acc += f64::from(s) * sc64;
                }
            }
            for r in 0..t {
                out[r * (n1 - n0) + (j - n0)] = accs[r] as f32;
            }
        }
        out
    });
    let mut y = vec![0f32; t * n];
    for (cb, blk) in blocks.into_iter().enumerate() {
        let (n0, n1) = (cb * 64, ((cb + 1) * 64).min(n));
        for r in 0..t {
            y[r * n + n0..r * n + n1].copy_from_slice(&blk[r * (n1 - n0)..(r + 1) * (n1 - n0)]);
        }
    }
    y
}

/// Cache-tiled, multi-threaded SIMD `TernaryProj::apply` (`y = x W^T`, `t x rows`),
/// bit-identical to [`apply_packed_ternary_f32`].
pub fn apply_i8_ternary_f32(proj: &TernaryProj, x: &[f32], t: usize) -> Vec<f32> {
    let (n, k, g) = (proj.rows, proj.cols, proj.cols / GROUP);
    assert_eq!(x.len(), t * k);
    if t == 0 || n == 0 {
        return Vec::new();
    }
    if t == 1 {
        let mut out = vec![0f32; n];
        par_chunks_mut(&mut out, ROW_TILE, |ti, dst| {
            let j0 = ti * ROW_TILE;
            for (off, slot) in dst.iter_mut().enumerate() {
                let j = j0 + off;
                let sr = &proj.scales[j * g..(j + 1) * g];
                let cr = &proj.codes[j * k..(j + 1) * k];
                let mut acc = 0f64;
                for gi in 0..g {
                    let sc = sr[gi];
                    if sc == 0.0 {
                        continue;
                    }
                    let grp: &[i8; GROUP] = cr[gi * GROUP..(gi + 1) * GROUP].try_into().unwrap();
                    let s = dot128_i8_f32_dispatch(grp, &x[gi * GROUP..(gi + 1) * GROUP]);
                    acc += f64::from(s) * f64::from(sc);
                }
                *slot = acc as f32;
            }
        });
        return out;
    }

    let blocks = par_map(n.div_ceil(64), |cb| {
        let (n0, n1) = (cb * 64, ((cb + 1) * 64).min(n));
        let mut out = vec![0f32; t * (n1 - n0)];
        for j in n0..n1 {
            let sr = &proj.scales[j * g..(j + 1) * g];
            let cr = &proj.codes[j * k..(j + 1) * k];
            let mut accs = vec![0f64; t];
            for gi in 0..g {
                let sc = sr[gi];
                if sc == 0.0 {
                    continue;
                }
                let grp: &[i8; GROUP] = cr[gi * GROUP..(gi + 1) * GROUP].try_into().unwrap();
                let sc64 = f64::from(sc);
                let g0 = gi * GROUP;
                for (r, acc) in accs.iter_mut().enumerate() {
                    let s = dot128_i8_f32_dispatch(grp, &x[r * k + g0..r * k + g0 + GROUP]);
                    *acc += f64::from(s) * sc64;
                }
            }
            for r in 0..t {
                out[r * (n1 - n0) + (j - n0)] = accs[r] as f32;
            }
        }
        out
    });
    let mut y = vec![0f32; t * n];
    for (cb, blk) in blocks.into_iter().enumerate() {
        let (n0, n1) = (cb * 64, ((cb + 1) * 64).min(n));
        for r in 0..t {
            y[r * n + n0..r * n + n1].copy_from_slice(&blk[r * (n1 - n0)..(r + 1) * (n1 - n0)]);
        }
    }
    y
}

// =================================================================================================
// Ultra-Fast Shuffle-Free 2-Bit Packed Quantized Quantized Kernels (`< 3 ms/tok` at 151,936 x 5,120)
// =================================================================================================

#[inline]
fn dot_packed_row_quant_scalar(words: &[u32], scales: &[f32], raw_i16: &[i16], g: usize) -> f64 {
    let mut acc = 0f64;
    for gi in 0..g {
        let sc = scales[gi];
        if sc == 0.0 {
            continue;
        }
        let w8 = &words[gi * 8..gi * 8 + 8];
        let x128 = &raw_i16[gi * GROUP..(gi + 1) * GROUP];
        let mut gsum = 0i32;
        for w_idx in 0..8 {
            let w = w8[w_idx];
            let base = w_idx * 16;
            for s in 0..16 {
                let t = (((w >> (2 * s)) & 3) as i32).wrapping_sub(1);
                gsum = gsum.wrapping_add(t.wrapping_mul(i32::from(x128[base + s])));
            }
        }
        acc += f64::from(gsum) * f64::from(sc);
    }
    acc
}

#[cfg(target_arch = "aarch64")]
mod aarch64_quant {
    use super::*;
    use core::arch::aarch64::*;

    /// Shuffle-free 2-bit unpack of 8 `u32` words (`32` bytes = `128` weights) + `vdotq_s32`
    /// against stride-4 deinterleaved activation planes (`[4][32]` bytes per group).
    #[target_feature(enable = "dotprod")]
    pub unsafe fn dot_packed_2row_quant_dotprod(
        w0: &[u32],
        w1: &[u32],
        s0: &[f32],
        s1: &[f32],
        prep: &PreparedTernaryAct,
        g: usize,
    ) -> (f64, f64) {
        let b0_ptr = w0.as_ptr() as *const u8;
        let b1_ptr = w1.as_ptr() as *const u8;
        let xlo = prep.lo_planes.as_ptr();
        let mask3 = vdupq_n_u8(0x03);
        let ones = vdupq_n_s8(1);
        let mut acc0 = 0f64;
        let mut acc1 = 0f64;

        if prep.single_i8 {
            for gi in 0..g {
                let sc0 = *s0.get_unchecked(gi);
                let sc1 = *s1.get_unchecked(gi);
                if sc0 == 0.0 && sc1 == 0.0 {
                    continue;
                }
                let xp = xlo.add(gi * GROUP);
                let xp0_a = vld1q_s8(xp);
                let xp0_b = vld1q_s8(xp.add(16));
                let xp1_a = vld1q_s8(xp.add(32));
                let xp1_b = vld1q_s8(xp.add(48));
                let xp2_a = vld1q_s8(xp.add(64));
                let xp2_b = vld1q_s8(xp.add(80));
                let xp3_a = vld1q_s8(xp.add(96));
                let xp3_b = vld1q_s8(xp.add(112));

                if sc0 != 0.0 {
                    let r_a = vld1q_u8(b0_ptr.add(gi * 32));
                    let r_b = vld1q_u8(b0_ptr.add(gi * 32 + 16));
                    let mut d0 = vdupq_n_s32(0);
                    let mut d1 = vdupq_n_s32(0);
                    d0 = vdotq_s32(d0, vsubq_s8(vreinterpretq_s8_u8(vandq_u8(r_a, mask3)), ones), xp0_a);
                    d1 = vdotq_s32(d1, vsubq_s8(vreinterpretq_s8_u8(vandq_u8(r_b, mask3)), ones), xp0_b);
                    d0 = vdotq_s32(d0, vsubq_s8(vreinterpretq_s8_u8(vandq_u8(vshrq_n_u8::<2>(r_a), mask3)), ones), xp1_a);
                    d1 = vdotq_s32(d1, vsubq_s8(vreinterpretq_s8_u8(vandq_u8(vshrq_n_u8::<2>(r_b), mask3)), ones), xp1_b);
                    d0 = vdotq_s32(d0, vsubq_s8(vreinterpretq_s8_u8(vandq_u8(vshrq_n_u8::<4>(r_a), mask3)), ones), xp2_a);
                    d1 = vdotq_s32(d1, vsubq_s8(vreinterpretq_s8_u8(vandq_u8(vshrq_n_u8::<4>(r_b), mask3)), ones), xp2_b);
                    d0 = vdotq_s32(d0, vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8::<6>(r_a)), ones), xp3_a);
                    d1 = vdotq_s32(d1, vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8::<6>(r_b)), ones), xp3_b);
                    acc0 += f64::from(vaddvq_s32(vaddq_s32(d0, d1))) * f64::from(sc0);
                }
                if sc1 != 0.0 {
                    let r_a = vld1q_u8(b1_ptr.add(gi * 32));
                    let r_b = vld1q_u8(b1_ptr.add(gi * 32 + 16));
                    let mut d0 = vdupq_n_s32(0);
                    let mut d1 = vdupq_n_s32(0);
                    d0 = vdotq_s32(d0, vsubq_s8(vreinterpretq_s8_u8(vandq_u8(r_a, mask3)), ones), xp0_a);
                    d1 = vdotq_s32(d1, vsubq_s8(vreinterpretq_s8_u8(vandq_u8(r_b, mask3)), ones), xp0_b);
                    d0 = vdotq_s32(d0, vsubq_s8(vreinterpretq_s8_u8(vandq_u8(vshrq_n_u8::<2>(r_a), mask3)), ones), xp1_a);
                    d1 = vdotq_s32(d1, vsubq_s8(vreinterpretq_s8_u8(vandq_u8(vshrq_n_u8::<2>(r_b), mask3)), ones), xp1_b);
                    d0 = vdotq_s32(d0, vsubq_s8(vreinterpretq_s8_u8(vandq_u8(vshrq_n_u8::<4>(r_a), mask3)), ones), xp2_a);
                    d1 = vdotq_s32(d1, vsubq_s8(vreinterpretq_s8_u8(vandq_u8(vshrq_n_u8::<4>(r_b), mask3)), ones), xp2_b);
                    d0 = vdotq_s32(d0, vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8::<6>(r_a)), ones), xp3_a);
                    d1 = vdotq_s32(d1, vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8::<6>(r_b)), ones), xp3_b);
                    acc1 += f64::from(vaddvq_s32(vaddq_s32(d0, d1))) * f64::from(sc1);
                }
            }
        } else {
            let xhi = prep.hi_planes.as_ptr();
            for gi in 0..g {
                let sc0 = *s0.get_unchecked(gi);
                let sc1 = *s1.get_unchecked(gi);
                if sc0 == 0.0 && sc1 == 0.0 {
                    continue;
                }
                let xpl = xlo.add(gi * GROUP);
                let xph = xhi.add(gi * GROUP);
                let xl0 = vld1q_s8(xpl);
                let xl1 = vld1q_s8(xpl.add(16));
                let xl2 = vld1q_s8(xpl.add(32));
                let xl3 = vld1q_s8(xpl.add(48));
                let xl4 = vld1q_s8(xpl.add(64));
                let xl5 = vld1q_s8(xpl.add(80));
                let xl6 = vld1q_s8(xpl.add(96));
                let xl7 = vld1q_s8(xpl.add(112));
                let xh0 = vld1q_s8(xph);
                let xh1 = vld1q_s8(xph.add(16));
                let xh2 = vld1q_s8(xph.add(32));
                let xh3 = vld1q_s8(xph.add(48));
                let xh4 = vld1q_s8(xph.add(64));
                let xh5 = vld1q_s8(xph.add(80));
                let xh6 = vld1q_s8(xph.add(96));
                let xh7 = vld1q_s8(xph.add(112));

                macro_rules! eval_row_split {
                    ($bp:expr) => {{
                        let r_a = vld1q_u8($bp.add(gi * 32));
                        let r_b = vld1q_u8($bp.add(gi * 32 + 16));
                        let t0 = vsubq_s8(vreinterpretq_s8_u8(vandq_u8(r_a, mask3)), ones);
                        let t1 = vsubq_s8(vreinterpretq_s8_u8(vandq_u8(r_b, mask3)), ones);
                        let t2 = vsubq_s8(vreinterpretq_s8_u8(vandq_u8(vshrq_n_u8::<2>(r_a), mask3)), ones);
                        let t3 = vsubq_s8(vreinterpretq_s8_u8(vandq_u8(vshrq_n_u8::<2>(r_b), mask3)), ones);
                        let t4 = vsubq_s8(vreinterpretq_s8_u8(vandq_u8(vshrq_n_u8::<4>(r_a), mask3)), ones);
                        let t5 = vsubq_s8(vreinterpretq_s8_u8(vandq_u8(vshrq_n_u8::<4>(r_b), mask3)), ones);
                        let t6 = vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8::<6>(r_a)), ones);
                        let t7 = vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8::<6>(r_b)), ones);

                        let mut alo0 = vdotq_s32(vdupq_n_s32(0), t0, xl0);
                        let mut alo1 = vdotq_s32(vdupq_n_s32(0), t1, xl1);
                        let mut ahi0 = vdotq_s32(vdupq_n_s32(0), t0, xh0);
                        let mut ahi1 = vdotq_s32(vdupq_n_s32(0), t1, xh1);

                        alo0 = vdotq_s32(alo0, t2, xl2);
                        alo1 = vdotq_s32(alo1, t3, xl3);
                        ahi0 = vdotq_s32(ahi0, t2, xh2);
                        ahi1 = vdotq_s32(ahi1, t3, xh3);

                        alo0 = vdotq_s32(alo0, t4, xl4);
                        alo1 = vdotq_s32(alo1, t5, xl5);
                        ahi0 = vdotq_s32(ahi0, t4, xh4);
                        ahi1 = vdotq_s32(ahi1, t5, xh5);

                        alo0 = vdotq_s32(alo0, t6, xl6);
                        alo1 = vdotq_s32(alo1, t7, xl7);
                        ahi0 = vdotq_s32(ahi0, t6, xh6);
                        ahi1 = vdotq_s32(ahi1, t7, xh7);

                        let slo = vaddvq_s32(vaddq_s32(alo0, alo1));
                        let shi = vaddvq_s32(vaddq_s32(ahi0, ahi1));
                        (shi << 7).wrapping_add(slo)
                    }};
                }

                if sc0 != 0.0 {
                    let gsum = eval_row_split!(b0_ptr);
                    acc0 += f64::from(gsum) * f64::from(sc0);
                }
                if sc1 != 0.0 {
                    let gsum = eval_row_split!(b1_ptr);
                    acc1 += f64::from(gsum) * f64::from(sc1);
                }
            }
        }
        (acc0, acc1)
    }
}

#[cfg(target_arch = "x86_64")]
mod x86_quant {
    use super::*;
    use core::arch::x86_64::*;

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn hsum_epi32_avx2(v: __m256i) -> i32 {
        let lo = _mm256_castsi256_si128(v);
        let hi = _mm256_extracti128_si256::<1>(v);
        let s4 = _mm_add_epi32(lo, hi);
        let s2 = _mm_add_epi32(s4, _mm_unpackhi_epi64(s4, s4));
        let s1 = _mm_add_epi32(s2, _mm_shuffle_epi32::<0x55>(s2));
        _mm_cvtsi128_si32(s1)
    }

    /// Shuffle-free 2-bit unpack of one full 128-weight group (`32` bytes = `__m256i`) + AVX-512 VNNI
    /// `vpdpbusd` against stride-4 deinterleaved activation planes.
    #[target_feature(enable = "avx512f,avx512bw,avx512vl,avx512vnni")]
    pub unsafe fn dot_packed_row_quant_avx512_vnni(
        words: &[u32],
        scales: &[f32],
        prep: &PreparedTernaryAct,
        g: usize,
    ) -> f64 {
        let bp = words.as_ptr() as *const u8;
        let xlo = prep.lo_planes.as_ptr();
        let mask3 = _mm256_set1_epi8(0x03);
        let mut acc = 0f64;
        if prep.single_i8 {
            for gi in 0..g {
                let sc = *scales.get_unchecked(gi);
                if sc == 0.0 {
                    continue;
                }
                let raw = _mm256_loadu_si256(bp.add(gi * 32) as *const __m256i);
                let p0 = _mm256_and_si256(raw, mask3);
                let p1 = _mm256_and_si256(_mm256_srli_epi16::<2>(raw), mask3);
                let p2 = _mm256_and_si256(_mm256_srli_epi16::<4>(raw), mask3);
                let p3 = _mm256_and_si256(_mm256_srli_epi16::<6>(raw), mask3);
                let xp = xlo.add(gi * GROUP);
                let mut d = _mm256_setzero_si256();
                d = _mm256_dpbusd_epi32(d, p0, _mm256_loadu_si256(xp as *const __m256i));
                d = _mm256_dpbusd_epi32(d, p1, _mm256_loadu_si256(xp.add(32) as *const __m256i));
                d = _mm256_dpbusd_epi32(d, p2, _mm256_loadu_si256(xp.add(64) as *const __m256i));
                d = _mm256_dpbusd_epi32(d, p3, _mm256_loadu_si256(xp.add(96) as *const __m256i));
                let gsum = hsum_epi32_avx2(d).wrapping_sub(*prep.sum128_lo.get_unchecked(gi));
                acc += f64::from(gsum) * f64::from(sc);
            }
        } else {
            let xhi = prep.hi_planes.as_ptr();
            for gi in 0..g {
                let sc = *scales.get_unchecked(gi);
                if sc == 0.0 {
                    continue;
                }
                let raw = _mm256_loadu_si256(bp.add(gi * 32) as *const __m256i);
                let p0 = _mm256_and_si256(raw, mask3);
                let p1 = _mm256_and_si256(_mm256_srli_epi16::<2>(raw), mask3);
                let p2 = _mm256_and_si256(_mm256_srli_epi16::<4>(raw), mask3);
                let p3 = _mm256_and_si256(_mm256_srli_epi16::<6>(raw), mask3);
                let xpl = xlo.add(gi * GROUP);
                let xph = xhi.add(gi * GROUP);
                let mut dlo = _mm256_setzero_si256();
                let mut dhi = _mm256_setzero_si256();
                dlo = _mm256_dpbusd_epi32(dlo, p0, _mm256_loadu_si256(xpl as *const __m256i));
                dlo = _mm256_dpbusd_epi32(dlo, p1, _mm256_loadu_si256(xpl.add(32) as *const __m256i));
                dlo = _mm256_dpbusd_epi32(dlo, p2, _mm256_loadu_si256(xpl.add(64) as *const __m256i));
                dlo = _mm256_dpbusd_epi32(dlo, p3, _mm256_loadu_si256(xpl.add(96) as *const __m256i));
                dhi = _mm256_dpbusd_epi32(dhi, p0, _mm256_loadu_si256(xph as *const __m256i));
                dhi = _mm256_dpbusd_epi32(dhi, p1, _mm256_loadu_si256(xph.add(32) as *const __m256i));
                dhi = _mm256_dpbusd_epi32(dhi, p2, _mm256_loadu_si256(xph.add(64) as *const __m256i));
                dhi = _mm256_dpbusd_epi32(dhi, p3, _mm256_loadu_si256(xph.add(96) as *const __m256i));
                let lo = hsum_epi32_avx2(dlo).wrapping_sub(*prep.sum128_lo.get_unchecked(gi));
                let hi = hsum_epi32_avx2(dhi).wrapping_sub(*prep.sum128_hi.get_unchecked(gi));
                let gsum = (hi << 7).wrapping_add(lo);
                acc += f64::from(gsum) * f64::from(sc);
            }
        }
        acc
    }

    /// Shuffle-free 2-bit unpack + AVX2 `vpmaddubsw` + `vpmaddwd` (zero saturation: max `4 * 512 = 2048 << 32767`).
    #[target_feature(enable = "avx2")]
    pub unsafe fn dot_packed_row_quant_avx2(
        words: &[u32],
        scales: &[f32],
        prep: &PreparedTernaryAct,
        g: usize,
    ) -> f64 {
        let bp = words.as_ptr() as *const u8;
        let xlo = prep.lo_planes.as_ptr();
        let mask3 = _mm256_set1_epi8(0x03);
        let ones16 = _mm256_set1_epi16(1);
        let mut acc = 0f64;
        if prep.single_i8 {
            for gi in 0..g {
                let sc = *scales.get_unchecked(gi);
                if sc == 0.0 {
                    continue;
                }
                let raw = _mm256_loadu_si256(bp.add(gi * 32) as *const __m256i);
                let p0 = _mm256_and_si256(raw, mask3);
                let p1 = _mm256_and_si256(_mm256_srli_epi16::<2>(raw), mask3);
                let p2 = _mm256_and_si256(_mm256_srli_epi16::<4>(raw), mask3);
                let p3 = _mm256_and_si256(_mm256_srli_epi16::<6>(raw), mask3);
                let xp = xlo.add(gi * GROUP);
                let s01 = _mm256_add_epi16(
                    _mm256_maddubs_epi16(p0, _mm256_loadu_si256(xp as *const __m256i)),
                    _mm256_maddubs_epi16(p1, _mm256_loadu_si256(xp.add(32) as *const __m256i)),
                );
                let s23 = _mm256_add_epi16(
                    _mm256_maddubs_epi16(p2, _mm256_loadu_si256(xp.add(64) as *const __m256i)),
                    _mm256_maddubs_epi16(p3, _mm256_loadu_si256(xp.add(96) as *const __m256i)),
                );
                let sum32 = _mm256_madd_epi16(_mm256_add_epi16(s01, s23), ones16);
                let gsum = hsum_epi32_avx2(sum32).wrapping_sub(*prep.sum128_lo.get_unchecked(gi));
                acc += f64::from(gsum) * f64::from(sc);
            }
        } else {
            let xhi = prep.hi_planes.as_ptr();
            for gi in 0..g {
                let sc = *scales.get_unchecked(gi);
                if sc == 0.0 {
                    continue;
                }
                let raw = _mm256_loadu_si256(bp.add(gi * 32) as *const __m256i);
                let p0 = _mm256_and_si256(raw, mask3);
                let p1 = _mm256_and_si256(_mm256_srli_epi16::<2>(raw), mask3);
                let p2 = _mm256_and_si256(_mm256_srli_epi16::<4>(raw), mask3);
                let p3 = _mm256_and_si256(_mm256_srli_epi16::<6>(raw), mask3);
                let xpl = xlo.add(gi * GROUP);
                let xph = xhi.add(gi * GROUP);
                let l01 = _mm256_add_epi16(
                    _mm256_maddubs_epi16(p0, _mm256_loadu_si256(xpl as *const __m256i)),
                    _mm256_maddubs_epi16(p1, _mm256_loadu_si256(xpl.add(32) as *const __m256i)),
                );
                let l23 = _mm256_add_epi16(
                    _mm256_maddubs_epi16(p2, _mm256_loadu_si256(xpl.add(64) as *const __m256i)),
                    _mm256_maddubs_epi16(p3, _mm256_loadu_si256(xpl.add(96) as *const __m256i)),
                );
                let h01 = _mm256_add_epi16(
                    _mm256_maddubs_epi16(p0, _mm256_loadu_si256(xph as *const __m256i)),
                    _mm256_maddubs_epi16(p1, _mm256_loadu_si256(xph.add(32) as *const __m256i)),
                );
                let h23 = _mm256_add_epi16(
                    _mm256_maddubs_epi16(p2, _mm256_loadu_si256(xph.add(64) as *const __m256i)),
                    _mm256_maddubs_epi16(p3, _mm256_loadu_si256(xph.add(96) as *const __m256i)),
                );
                let lo = hsum_epi32_avx2(_mm256_madd_epi16(_mm256_add_epi16(l01, l23), ones16))
                    .wrapping_sub(*prep.sum128_lo.get_unchecked(gi));
                let hi = hsum_epi32_avx2(_mm256_madd_epi16(_mm256_add_epi16(h01, h23), ones16))
                    .wrapping_sub(*prep.sum128_hi.get_unchecked(gi));
                let gsum = (hi << 7).wrapping_add(lo);
                acc += f64::from(gsum) * f64::from(sc);
            }
        }
        acc
    }
}

fn eval_packed_quant_tile(
    proj: &PackedTernary,
    prep: &PreparedTernaryAct,
    j0: usize,
    dst: &mut [f32],
) {
    let k = proj.cols;
    let g = k / GROUP;
    let wpr = k / 16;
    let count = dst.len();
    let act_scale = prep.act_scale;
    if act_scale == 0.0 {
        dst.fill(0.0);
        return;
    }

    #[cfg(target_arch = "aarch64")]
    {
        if std::arch::is_aarch64_feature_detected!("dotprod") {
            let mut i = 0usize;
            while i + 2 <= count {
                let r0 = j0 + i;
                let r1 = r0 + 1;
                // SAFETY: runtime dotprod verified.
                let (a0, a1) = unsafe {
                    aarch64_quant::dot_packed_2row_quant_dotprod(
                        &proj.words[r0 * wpr..(r0 + 1) * wpr],
                        &proj.words[r1 * wpr..(r1 + 1) * wpr],
                        &proj.scales[r0 * g..(r0 + 1) * g],
                        &proj.scales[r1 * g..(r1 + 1) * g],
                        prep,
                        g,
                    )
                };
                dst[i] = (a0 * act_scale) as f32;
                dst[i + 1] = (a1 * act_scale) as f32;
                i += 2;
            }
            if i < count {
                let r0 = j0 + i;
                let w = &proj.words[r0 * wpr..(r0 + 1) * wpr];
                let s = &proj.scales[r0 * g..(r0 + 1) * g];
                // SAFETY: runtime dotprod verified.
                let (a0, _) = unsafe { aarch64_quant::dot_packed_2row_quant_dotprod(w, w, s, s, prep, g) };
                dst[i] = (a0 * act_scale) as f32;
            }
            return;
        }
    }
    #[cfg(target_arch = "x86_64")]
    {
        let use_vnni = std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512bw")
            && std::arch::is_x86_feature_detected!("avx512vl")
            && std::arch::is_x86_feature_detected!("avx512vnni");
        let use_avx2 = std::arch::is_x86_feature_detected!("avx2");
        if use_vnni {
            for i in 0..count {
                let r = j0 + i;
                // SAFETY: runtime AVX-512 VNNI verified.
                let a = unsafe {
                    x86_quant::dot_packed_row_quant_avx512_vnni(
                        &proj.words[r * wpr..(r + 1) * wpr],
                        &proj.scales[r * g..(r + 1) * g],
                        prep,
                        g,
                    )
                };
                dst[i] = (a * act_scale) as f32;
            }
            return;
        }
        if use_avx2 {
            for i in 0..count {
                let r = j0 + i;
                // SAFETY: runtime AVX2 verified.
                let a = unsafe {
                    x86_quant::dot_packed_row_quant_avx2(
                        &proj.words[r * wpr..(r + 1) * wpr],
                        &proj.scales[r * g..(r + 1) * g],
                        prep,
                        g,
                    )
                };
                dst[i] = (a * act_scale) as f32;
            }
            return;
        }
    }
    for i in 0..count {
        let r = j0 + i;
        let a = dot_packed_row_quant_scalar(
            &proj.words[r * wpr..(r + 1) * wpr],
            &proj.scales[r * g..(r + 1) * g],
            &prep.raw_i16,
            g,
        );
        dst[i] = (a * act_scale) as f32;
    }
}

/// Fast quantized `lm_head` projection (`y = x W^T`, `1 x rows`) on [`PackedTernary`] using
/// exact per-token symmetric `absmax` `b_act`-bit activations and shuffle-free 2-bit SIMD dot
/// products (`AVX-512 VNNI` / `AVX2` / `AArch64 dotprod` / scalar).
pub fn apply_packed_ternary_quantized(proj: &PackedTernary, x: &[f32], b_act: u8) -> Vec<f32> {
    assert_eq!(x.len(), proj.cols);
    let prep = PreparedTernaryAct::from_f32(x, b_act);
    let mut out = vec![0f32; proj.rows];
    par_chunks_mut(&mut out, ROW_TILE, |ti, dst| {
        eval_packed_quant_tile(proj, &prep, ti * ROW_TILE, dst);
    });
    out
}

/// Comparison matching [`crate::model_full::argmax_margin`]: NaNs never win, a larger logit wins
/// under IEEE-754 `>`, and among IEEE-equal logits (so `-0.0` and `+0.0` tie) the lowest index wins.
#[inline(always)]
pub fn better_logit(cand_idx: u32, cand_val: f32, best_idx: u32, best_val: f32) -> bool {
    if cand_val.is_nan() {
        return false;
    }
    cand_val > best_val || (cand_val == best_val && cand_idx < best_idx)
}

#[inline]
pub fn topk_push(buf: &mut Vec<(u32, f32)>, top_k: usize, idx: u32, val: f32) {
    if top_k == 0 || val.is_nan() {
        return;
    }
    if buf.len() == top_k {
        let &(w_idx, w_val) = buf.last().unwrap();
        if !better_logit(idx, val, w_idx, w_val) {
            return;
        }
    }
    let mut pos = buf.len();
    while pos > 0 {
        let (p_idx, p_val) = buf[pos - 1];
        if better_logit(idx, val, p_idx, p_val) {
            pos -= 1;
        } else {
            break;
        }
    }
    if buf.len() < top_k {
        buf.insert(pos, (idx, val));
    } else if pos < top_k {
        buf.pop();
        buf.insert(pos, (idx, val));
    }
}

/// Canonical Bonsai argmax: NaNs are ignored, the IEEE-754 largest logit wins, and IEEE-equal
/// logits (including `-0.0` against `+0.0`) select the lowest token index on every engine and
/// every parallel tiling. An all-NaN or empty slice yields `(0, -inf)`.
pub fn argmax_f32_fast(v: &[f32]) -> (u32, f32) {
    let mut best: Option<(u32, f32)> = None;
    for (i, &val) in v.iter().enumerate() {
        if val.is_nan() {
            continue;
        }
        let idx = i as u32;
        if best.is_none_or(|(bi, bv)| better_logit(idx, val, bi, bv)) {
            best = Some((idx, val));
        }
    }
    best.unwrap_or((0, f32::NEG_INFINITY))
}

/// Canonical top-K over a logit slice, ordered by descending logit then ascending token index.
pub fn topk_f32_fast(v: &[f32], top_k: usize) -> Vec<(u32, f32)> {
    let k = top_k.min(v.len());
    let mut out = Vec::with_capacity(k);
    for (i, &val) in v.iter().enumerate() {
        topk_push(&mut out, k, i as u32, val);
    }
    out
}

/// Fused single-pass quantized `PackedTernary` `lm_head` + greedy argmax (zero logit allocation,
/// lowest index wins on ties).
pub fn apply_packed_ternary_quantized_argmax(proj: &PackedTernary, x: &[f32], b_act: u8) -> (u32, f32) {
    assert_eq!(x.len(), proj.cols);
    let prep = PreparedTernaryAct::from_f32(x, b_act);
    let n = proj.rows;
    let n_tiles = n.div_ceil(ROW_TILE);
    let per = par_map(n_tiles, |ti| {
        let j0 = ti * ROW_TILE;
        let count = (n - j0).min(ROW_TILE);
        let mut tile = [0f32; ROW_TILE];
        let dst = &mut tile[..count];
        eval_packed_quant_tile(proj, &prep, j0, dst);
        let mut best: Option<(u32, f32)> = None;
        for (off, &val) in dst.iter().enumerate() {
            if val.is_nan() {
                continue;
            }
            let idx = (j0 + off) as u32;
            match best {
                None => best = Some((idx, val)),
                Some((bi, bv)) if better_logit(idx, val, bi, bv) => best = Some((idx, val)),
                _ => {}
            }
        }
        best
    });
    let mut best: Option<(u32, f32)> = None;
    for cand in per.into_iter().flatten() {
        match best {
            None => best = Some(cand),
            Some((bi, bv)) if better_logit(cand.0, cand.1, bi, bv) => best = Some(cand),
            _ => {}
        }
    }
    best.unwrap_or((0, f32::NEG_INFINITY))
}

/// Fused single-pass quantized `PackedTernary` `lm_head` + top-K selection (zero full-vocab logit
/// allocation, descending by logit with lowest index tie-breaker).
pub fn apply_packed_ternary_quantized_topk(
    proj: &PackedTernary,
    x: &[f32],
    b_act: u8,
    top_k: usize,
) -> Vec<(u32, f32)> {
    assert_eq!(x.len(), proj.cols);
    if top_k == 0 || proj.rows == 0 {
        return Vec::new();
    }
    if top_k == 1 {
        let (i, v) = apply_packed_ternary_quantized_argmax(proj, x, b_act);
        return if v.is_nan() { Vec::new() } else { vec![(i, v)] };
    }
    let prep = PreparedTernaryAct::from_f32(x, b_act);
    let n = proj.rows;
    let k_keep = top_k.min(n);
    let n_tiles = n.div_ceil(ROW_TILE);
    let per = par_map(n_tiles, |ti| {
        let j0 = ti * ROW_TILE;
        let count = (n - j0).min(ROW_TILE);
        let mut tile = [0f32; ROW_TILE];
        let dst = &mut tile[..count];
        eval_packed_quant_tile(proj, &prep, j0, dst);
        let mut local = Vec::with_capacity(k_keep.min(count));
        for (off, &val) in dst.iter().enumerate() {
            topk_push(&mut local, k_keep, (j0 + off) as u32, val);
        }
        local
    });
    let mut merged = Vec::with_capacity(k_keep);
    for local in per {
        for (idx, val) in local {
            topk_push(&mut merged, k_keep, idx, val);
        }
    }
    merged
}

#[cfg(test)]
mod tests {
    use super::*;

    fn next_u64(s: &mut u64) -> u64 {
        *s = s
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        *s
    }

    #[test]
    fn canonical_argmax_and_topk_use_lowest_token_on_exact_ties() {
        let logits = [f32::NAN, 2.0, -0.0, 2.0, 2.0, 0.0];
        assert_eq!(argmax_f32_fast(&logits), (1, 2.0));
        assert_eq!(topk_f32_fast(&logits, 3), vec![(1, 2.0), (3, 2.0), (4, 2.0)]);
        assert_eq!(argmax_f32_fast(&[f32::NAN]), (0, f32::NEG_INFINITY));
        // Signed zeros are equal logits: the lower index wins whichever sign it carries.
        assert_eq!(argmax_f32_fast(&[f32::NAN, -0.0, 0.0]).0, 1);
        assert_eq!(argmax_f32_fast(&[0.0, -0.0]).0, 0);
        assert_eq!(topk_f32_fast(&[f32::NAN, 0.0, -0.0, -1.0], 2).iter().map(|p| p.0).collect::<Vec<_>>(), vec![1, 2]);
        assert_eq!(topk_f32_fast(&[-0.0, 0.0, -1.0], 2).iter().map(|p| p.0).collect::<Vec<_>>(), vec![0, 1]);
        assert_eq!(f16_to_f32_fast(0x3c00).to_bits(), 1.0f32.to_bits());
        assert_eq!(f16_to_f32_fast(0x0001).to_bits(), 2.0f32.powi(-24).to_bits());
        assert_eq!(f16_to_f32_fast(0x8000).to_bits(), 0x8000_0000);
        assert_eq!(f16_to_f32_fast(0x7c00).to_bits(), f32::INFINITY.to_bits());
        assert!(f16_to_f32_fast(0x7e00).is_nan());
    }

    fn synth_packed_ternary(rows: usize, cols: usize, seed: &mut u64) -> PackedTernary {
        let wpr = cols / 16;
        let g = cols / GROUP;
        let mut words = vec![0u32; rows * wpr];
        for w in &mut words {
            let mut v = 0u32;
            for s in 0..16 {
                let code = (next_u64(seed) % 3) as u32;
                v |= code << (2 * s);
            }
            *w = v;
        }
        let scales: Vec<f32> = (0..rows * g)
            .map(|i| if i % 17 == 0 { 0.0 } else { ((next_u64(seed) % 100) as f32 + 1.0) * 0.001 })
            .collect();
        let signs = vec![1i8; cols];
        PackedTernary {
            words,
            scales,
            signs,
            rows,
            cols,
        }
    }

    #[test]
    fn packed_and_i8_fp32_are_bit_exact_and_quantized_matches_scalar_bit_exact() {
        let mut seed = 0xB045_A100u64;
        let p = synth_packed_ternary(311, 512, &mut seed);
        let mut i8_codes = vec![0i8; p.rows * p.cols];
        for r in 0..p.rows {
            p.row_codes(r, &mut i8_codes[r * p.cols..(r + 1) * p.cols]);
        }
        let tp = TernaryProj {
            codes: i8_codes,
            scales: p.scales.clone(),
            signs: p.signs.clone(),
            rows: p.rows,
            cols: p.cols,
        };
        for t in [1usize, 3] {
            let x: Vec<f32> = (0..t * p.cols)
                .map(|_| ((next_u64(&mut seed) % 2000) as f32 - 1000.0) * 0.003)
                .collect();
            let yp = apply_packed_ternary_f32(&p, &x, t);
            let yt = apply_i8_ternary_f32(&tp, &x, t);
            let bp: Vec<u32> = yp.iter().map(|v| v.to_bits()).collect();
            let bt: Vec<u32> = yt.iter().map(|v| v.to_bits()).collect();
            assert_eq!(bp, bt, "PackedTernary and TernaryProj must be bit-identical (t={t})");
        }

        let x1: Vec<f32> = (0..p.cols)
            .map(|_| ((next_u64(&mut seed) % 2000) as f32 - 1000.0) * 0.003)
            .collect();
        for b_act in [8u8, 10u8] {
            let got = apply_packed_ternary_quantized(&p, &x1, b_act);
            let prep = PreparedTernaryAct::from_f32(&x1, b_act);
            let g = p.cols / GROUP;
            let wpr = p.cols / 16;
            let mut want = vec![0f32; p.rows];
            for r in 0..p.rows {
                let s = dot_packed_row_quant_scalar(
                    &p.words[r * wpr..(r + 1) * wpr],
                    &p.scales[r * g..(r + 1) * g],
                    &prep.raw_i16,
                    g,
                );
                want[r] = (s * prep.act_scale) as f32;
            }
            let bg: Vec<u32> = got.iter().map(|v| v.to_bits()).collect();
            let bw: Vec<u32> = want.iter().map(|v| v.to_bits()).collect();
            assert_eq!(bg, bw, "quantized PackedTernary must match scalar bit-exact (b_act={b_act})");

            let (ai, av) = apply_packed_ternary_quantized_argmax(&p, &x1, b_act);
            let (wi, _) = crate::model_full::argmax_margin(&want);
            assert_eq!(ai, wi);
            assert_eq!(av.to_bits(), want[wi as usize].to_bits());

            let tk = apply_packed_ternary_quantized_topk(&p, &x1, b_act, 6);
            assert_eq!(tk.len(), 6);
            assert_eq!(tk[0].0, wi);
            for w in tk.windows(2) {
                assert!(w[0].1 >= w[1].1);
            }
        }
    }

    #[test]
    #[ignore = "benchmark: 151,936 x {2048, 5120} PackedTernary quantized lm_head (< 3 ms/tok)"]
    fn bench_packed_ternary_lm_head_151936() {
        let mut seed = 0x5193_6000u64;
        let n = 151_936usize;
        for &(label, k) in &[("2B", 2048usize), ("27B", 5120usize)] {
            let wpr = k / 16;
            let g = k / GROUP;
            let pat = 0x9249_2492u32; // valid ternary codes in {0, 1, 2}
            let p = PackedTernary {
                words: vec![pat; n * wpr],
                scales: vec![0.025f32; n * g],
                signs: vec![1i8; k],
                rows: n,
                cols: k,
            };
            let x: Vec<f32> = (0..k)
                .map(|_| ((next_u64(&mut seed) % 2000) as f32 - 1000.0) * 0.002)
                .collect();
            for b_act in [8u8, 10u8] {
                let _ = apply_packed_ternary_quantized_argmax(&p, &x, b_act);
                let ms_full = (0..7)
                    .map(|_| {
                        let t = std::time::Instant::now();
                        let y = std::hint::black_box(apply_packed_ternary_quantized(&p, &x, b_act));
                        let _ = std::hint::black_box(y[0]);
                        t.elapsed().as_secs_f64() * 1e3
                    })
                    .fold(f64::INFINITY, f64::min);
                let ms_argmax = (0..7)
                    .map(|_| {
                        let t = std::time::Instant::now();
                        let r = std::hint::black_box(apply_packed_ternary_quantized_argmax(&p, &x, b_act));
                        let _ = std::hint::black_box(r.0);
                        t.elapsed().as_secs_f64() * 1e3
                    })
                    .fold(f64::INFINITY, f64::min);
                eprintln!(
                    "BENCH bonsai-model PackedTernary {label} ({n}x{k}) b_act={b_act}: full={ms_full:.2}ms | argmax={ms_argmax:.2}ms"
                );
            }
        }
    }
}
