// SPDX-License-Identifier: Apache-2.0 OR MIT
//! High-throughput cache-tiled, multi-threaded SIMD quantized `lm_head` projection
//! (`PTQ1_0` 2-bit base-3 ternary & `Q4_0` 4-bit nibble blocks, `ColMaxNorm7` / `ColMaxNorm8` /
//! `ColSharedExp` & FP32) plus fused greedy argmax and top-K selection.
//!
//! Designed so full-vocabulary client-local `lm_head` (`151,936 x 2,048` and `151,936 x 5,120`)
//! runs at memory-bandwidth speed (`< 3 ms/tok` on desktop/laptop CPUs) directly from packed GGUF
//! block streams with zero FP32 weight expansion and 100% bit-exact parity with the scalar
//! quantized reference.

use rayon::prelude::*;

use crate::bonsai_engine::{BonsaiPtq1Weight, BonsaiWeightQuant};
use crate::gguf_import::{
    decode_ptq1_trit_block, decode_q4_0_block, quantize_activations_absmax, ScaleQuantMode,
    Q4_0_BLOCK_BYTES, Q4_0_BLOCK_ELEMS,
};
use crate::inference::InferenceError;

const COL_TILE: usize = 256;

#[inline]
fn lm_err(msg: impl Into<String>) -> InferenceError {
    InferenceError::Gguf(msg.into())
}

/// Bit-exact IEEE-754 binary16 (`f16`) to binary32 (`f32`) conversion using integer bit ops.
#[inline(always)]
pub(crate) fn f16_to_f32_fast(h: u16) -> f32 {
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

/// Exact division-amortized `ScaleQuantMode::quantize_group` matching `mode.quantize_group(d, s_max, step, q_max)`
/// bit-for-bit: multiplies by precomputed `inv = q_max / s_max` (or exact power-of-2 `1 / step` for
/// `ColSharedExp`), falling back to exact `f64` division only within `1e-12` of a half-integer tie.
#[inline(always)]
fn quantize_group_fast(
    mode: ScaleQuantMode,
    d: f32,
    s_max: f32,
    step: f32,
    q_max: u32,
    inv_mul: f64,
) -> u32 {
    if d <= 0.0 || s_max <= 0.0 || step <= 0.0 {
        return 0;
    }
    let qm_f = f64::from(q_max);
    let approx = f64::from(d) * inv_mul;
    match mode {
        ScaleQuantMode::ColSharedExp(_) => approx.round().clamp(0.0, qm_f) as u32,
        ScaleQuantMode::ColMaxNorm7 | ScaleQuantMode::ColMaxNorm8 => {
            let frac = (approx - approx.floor() - 0.5).abs();
            if frac > 1e-12 {
                approx.round().clamp(0.0, qm_f) as u32
            } else {
                ((f64::from(d) * qm_f) / f64::from(s_max))
                    .round()
                    .clamp(0.0, qm_f) as u32
            }
        }
    }
}

/// Pre-split activation buffers for a single row (`k` elements) so `i16` activations (`|x| <= 16383`,
/// covering all `b_act in 2..=15`) run through 8-bit SIMD dot-product instructions (`vdotq_s32`,
/// `vpdpbusd`, `vpmaddubsw`) with 100% exact integer arithmetic:
/// `x = (x_hi as i32) * 128 + (x_lo as i32)` where `x_lo in [0, 127]` and `x_hi in [-128, 127]`.
/// When `b_act <= 8` (`|x| <= 127`), `single_i8` is set and `x_lo` holds `x as i8` directly (1 pass!).
struct PreparedRowI16 {
    single_i8: bool,
    /// When `single_i8`: signed `x as i8`. Otherwise: low 7-bit `x & 0x7F` (`[0, 127]`).
    x_lo: Vec<i8>,
    /// When `!single_i8`: high signed byte `x >> 7` (`[-128, 127]`). Empty when `single_i8`.
    x_hi: Vec<i8>,
    /// Per-128-element block sums of `x_lo` (for unsigned `{0, 1, 2}` trit bias correction on x86_64).
    #[cfg(target_arch = "x86_64")]
    sum128_lo: Vec<i32>,
    /// Per-128-element block sums of `x_hi` (x86_64).
    #[cfg(target_arch = "x86_64")]
    sum128_hi: Vec<i32>,
    /// Per-32-element block sums of `x_lo` (for unsigned `Q4_0` `vpdpbusd` bias correction on x86_64).
    #[cfg(target_arch = "x86_64")]
    sum32_lo: Vec<i32>,
    /// Per-32-element block sums of `x_hi` (x86_64).
    #[cfg(target_arch = "x86_64")]
    sum32_hi: Vec<i32>,
}

impl PreparedRowI16 {
    fn from_i16(x: &[i16]) -> Self {
        let k = x.len();
        let mut max_abs = 0i32;
        for &v in x {
            max_abs = max_abs.max(i32::from(v).abs());
        }
        let single_i8 = max_abs <= 127;
        let mut x_lo = vec![0i8; k];
        let mut x_hi = if single_i8 { Vec::new() } else { vec![0i8; k] };
        if single_i8 {
            for (dst, &v) in x_lo.iter_mut().zip(x) {
                *dst = v as i8;
            }
        } else {
            for i in 0..k {
                let v = x[i];
                x_lo[i] = (v & 0x7F) as i8;
                x_hi[i] = (v >> 7) as i8;
            }
        }
        #[cfg(target_arch = "x86_64")]
        let (sum128_lo, sum128_hi, sum32_lo, sum32_hi) = {
            let kb128 = k / 128;
            let mut s128_lo = vec![0i32; kb128];
            let mut s128_hi = if single_i8 { Vec::new() } else { vec![0i32; kb128] };
            for bl in 0..kb128 {
                let mut s0 = 0i32;
                for &v in &x_lo[bl * 128..bl * 128 + 128] {
                    s0 = s0.wrapping_add(i32::from(v));
                }
                s128_lo[bl] = s0;
                if !single_i8 {
                    let mut s1 = 0i32;
                    for &v in &x_hi[bl * 128..bl * 128 + 128] {
                        s1 = s1.wrapping_add(i32::from(v));
                    }
                    s128_hi[bl] = s1;
                }
            }
            let kb32 = k / 32;
            let mut s32_lo = vec![0i32; kb32];
            let mut s32_hi = if single_i8 { Vec::new() } else { vec![0i32; kb32] };
            for bl in 0..kb32 {
                let mut s0 = 0i32;
                for &v in &x_lo[bl * 32..bl * 32 + 32] {
                    s0 = s0.wrapping_add(i32::from(v));
                }
                s32_lo[bl] = s0;
                if !single_i8 {
                    let mut s1 = 0i32;
                    for &v in &x_hi[bl * 32..bl * 32 + 32] {
                        s1 = s1.wrapping_add(i32::from(v));
                    }
                    s32_hi[bl] = s1;
                }
            }
            (s128_lo, s128_hi, s32_lo, s32_hi)
        };
        Self {
            single_i8,
            x_lo,
            x_hi,
            #[cfg(target_arch = "x86_64")]
            sum128_lo,
            #[cfg(target_arch = "x86_64")]
            sum128_hi,
            #[cfg(target_arch = "x86_64")]
            sum32_lo,
            #[cfg(target_arch = "x86_64")]
            sum32_hi,
        }
    }
}

/// Build the exact 16-entry quantized integer weight LUT for one `Q4_0` block (`d`, `w_max`, `step`,
/// `q_max`), bit-exact with `gguf_import::quantize_q4_0_columns`.
/// Uses odd symmetry `lut[8 - v] = -lut[8 + v]` (`v in 1..=7`) to halve `f64::round` work.
#[inline(always)]
fn build_q4_0_block_lut_i16(
    mode: ScaleQuantMode,
    d: f32,
    w_max: f32,
    step: f32,
    q_max: u32,
    inv_mul: f64,
) -> [i16; 16] {
    let mut lut = [0i16; 16];
    if d == 0.0 {
        return lut;
    }
    let qm_f = f64::from(q_max);
    let df = f64::from(d);
    let w_max_f = f64::from(w_max);
    let step_f = f64::from(step);
    let d_scaled = df * inv_mul;

    let quant_q = |qv: i32| -> i16 {
        let approx = f64::from(qv) * d_scaled;
        let raw = match mode {
            ScaleQuantMode::ColSharedExp(_) => {
                // step is an exact power of 2 -> d * (1/step) == d / step bit-for-bit.
                let _ = step_f;
                approx
            }
            ScaleQuantMode::ColMaxNorm7 | ScaleQuantMode::ColMaxNorm8 => {
                let frac = (approx.abs() - approx.abs().floor() - 0.5).abs();
                if frac > 1e-12 {
                    approx
                } else {
                    (f64::from(qv) * df * qm_f) / w_max_f
                }
            }
        };
        raw.round().clamp(-qm_f, qm_f) as i16
    };

    // qv = -8 (nibble 0)
    lut[0] = quant_q(-8);
    // qv = 0 (nibble 8) stays 0
    for v in 1..=7i32 {
        let pos = quant_q(v);
        lut[(8 + v) as usize] = pos;
        lut[(8 - v) as usize] = -pos;
    }
    lut
}

/// Build the exact 16-byte `i8` LUT for `Q4_0` under `ScaleQuantMode::ColMaxNorm7`.
#[inline(always)]
fn build_q4_0_block_lut_i8(d: f32, w_max: f32, inv_mul: f64) -> [i8; 16] {
    let mut lut = [0i8; 16];
    if d == 0.0 {
        return lut;
    }
    let df = f64::from(d);
    let w_max_f = f64::from(w_max);
    let d_scaled = df * inv_mul;
    let quant_q = |qv: i32| -> i8 {
        let approx = f64::from(qv) * d_scaled;
        let frac = (approx.abs() - approx.abs().floor() - 0.5).abs();
        let raw = if frac > 1e-12 {
            approx
        } else {
            (f64::from(qv) * df * 127.0) / w_max_f
        };
        raw.round().clamp(-127.0, 127.0) as i8
    };
    lut[0] = quant_q(-8);
    for v in 1..=7i32 {
        let pos = quant_q(v);
        lut[(8 + v) as usize] = pos;
        lut[(8 - v) as usize] = -pos;
    }
    lut
}

/// Scan one `Q4_0` column's `kb` blocks (`kb * 18` bytes) to compute exact `w_max` and validate finiteness.
#[inline]
fn q4_0_column_wmax_and_scales(
    col_raw: &[u8],
    kb: usize,
    col: usize,
    scales: &mut [f32],
) -> Result<f32, InferenceError> {
    let mut w_max = 0f32;
    for bl in 0..kb {
        let blk = &col_raw[bl * Q4_0_BLOCK_BYTES..(bl + 1) * Q4_0_BLOCK_BYTES];
        let d = f16_to_f32_fast(u16::from_le_bytes([blk[0], blk[1]]));
        if !d.is_finite() {
            return Err(lm_err(format!(
                "Q4_0 column {col} block {bl}: scale {d} is not finite"
            )));
        }
        scales[bl] = d;
        if d == 0.0 {
            continue;
        }
        // Max absolute nibble magnitude in {0..=8} over the 16 packed bytes (32 nibbles).
        let max_q = q4_0_block_max_abs_nibble(&blk[2..18]);
        let blk_max = (f32::from(max_q) * d).abs();
        if blk_max > w_max {
            w_max = blk_max;
        }
    }
    Ok(w_max)
}

#[inline(always)]
fn q4_0_block_max_abs_nibble(qs: &[u8]) -> u8 {
    #[cfg(target_arch = "aarch64")]
    {
        // SAFETY: AArch64 base ISA guarantees Advanced SIMD; qs has 16 bytes.
        unsafe {
            use core::arch::aarch64::*;
            let raw = vld1q_u8(qs.as_ptr());
            let mask = vdupq_n_u8(0x0F);
            let eight = vdupq_n_u8(8);
            let lo = vabdq_u8(vandq_u8(raw, mask), eight);
            let hi = vabdq_u8(vshrq_n_u8::<4>(raw), eight);
            return vmaxvq_u8(vmaxq_u8(lo, hi));
        }
    }
    #[allow(unreachable_code)]
    {
        let mut mx = 0u8;
        for &b in qs {
            let a0 = (b & 0x0F).abs_diff(8);
            let a1 = (b >> 4).abs_diff(8);
            mx = mx.max(a0).max(a1);
            if mx == 8 {
                break;
            }
        }
        mx
    }
}

// =================================================================================================
// Portable Bit-Exact Scalar Kernels (PTQ1_0 & Q4_0, ColQuant & FP32)
// =================================================================================================

#[allow(dead_code)]
#[inline]
fn dot_ptq1_col_i16_1row_scalar(
    col_raw: &[u8],
    scales: &[f32],
    x: &[i16],
    kb: usize,
    mode: ScaleQuantMode,
    s_max: f32,
    step: f32,
    q_max: u32,
    inv_mul: f64,
) -> i64 {
    let mut trits = [0i8; 128];
    let mut acc = 0i64;
    for bl in 0..kb {
        let d = scales[bl];
        if d == 0.0 {
            continue;
        }
        let m = i64::from(quantize_group_fast(mode, d, s_max, step, q_max, inv_mul));
        if m == 0 {
            continue;
        }
        decode_ptq1_trit_block(&col_raw[bl * 28..bl * 28 + 26], &mut trits);
        let xr = &x[bl * 128..bl * 128 + 128];
        let mut gsum = 0i32;
        for (&t, &xv) in trits.iter().zip(xr) {
            gsum = gsum.wrapping_add(i32::from(t).wrapping_mul(i32::from(xv)));
        }
        acc = acc.wrapping_add(m.wrapping_mul(i64::from(gsum)));
    }
    acc
}

#[inline]
fn dot_ptq1_col_i16_rows_scalar(
    col_raw: &[u8],
    scales: &[f32],
    x: &[i16],
    k: usize,
    kb: usize,
    mode: ScaleQuantMode,
    s_max: f32,
    step: f32,
    q_max: u32,
    inv_mul: f64,
    acc_i64: &mut [i64],
) {
    let mut trits = [0i8; 128];
    for bl in 0..kb {
        let d = scales[bl];
        if d == 0.0 {
            continue;
        }
        let m = i64::from(quantize_group_fast(mode, d, s_max, step, q_max, inv_mul));
        if m == 0 {
            continue;
        }
        decode_ptq1_trit_block(&col_raw[bl * 28..bl * 28 + 26], &mut trits);
        let k0 = bl * 128;
        for (r, acc) in acc_i64.iter_mut().enumerate() {
            let xr = &x[r * k + k0..r * k + k0 + 128];
            let mut gsum = 0i32;
            for (&t, &xv) in trits.iter().zip(xr) {
                gsum = gsum.wrapping_add(i32::from(t).wrapping_mul(i32::from(xv)));
            }
            *acc = acc.wrapping_add(m.wrapping_mul(i64::from(gsum)));
        }
    }
}

#[inline]
fn dot_q4_0_col_i16_1row_scalar(
    col_raw: &[u8],
    scales: &[f32],
    x: &[i16],
    kb: usize,
    mode: ScaleQuantMode,
    w_max: f32,
    step: f32,
    q_max: u32,
    inv_mul: f64,
) -> i64 {
    let mut acc = 0i64;
    for bl in 0..kb {
        let d = scales[bl];
        if d == 0.0 {
            continue;
        }
        let lut = build_q4_0_block_lut_i16(mode, d, w_max, step, q_max, inv_mul);
        let qs = &col_raw[bl * Q4_0_BLOCK_BYTES + 2..bl * Q4_0_BLOCK_BYTES + Q4_0_BLOCK_BYTES];
        let xr = &x[bl * 32..bl * 32 + 32];
        for j in 0..16 {
            let b = qs[j];
            let w0 = i64::from(lut[(b & 0x0F) as usize]);
            let w1 = i64::from(lut[(b >> 4) as usize]);
            acc = acc
                .wrapping_add(w0.wrapping_mul(i64::from(xr[j])))
                .wrapping_add(w1.wrapping_mul(i64::from(xr[16 + j])));
        }
    }
    acc
}

#[inline]
fn dot_q4_0_col_i16_rows_scalar(
    col_raw: &[u8],
    scales: &[f32],
    x: &[i16],
    k: usize,
    kb: usize,
    mode: ScaleQuantMode,
    w_max: f32,
    step: f32,
    q_max: u32,
    inv_mul: f64,
    acc_i64: &mut [i64],
) {
    for bl in 0..kb {
        let d = scales[bl];
        if d == 0.0 {
            continue;
        }
        let lut = build_q4_0_block_lut_i16(mode, d, w_max, step, q_max, inv_mul);
        let qs = &col_raw[bl * Q4_0_BLOCK_BYTES + 2..bl * Q4_0_BLOCK_BYTES + Q4_0_BLOCK_BYTES];
        let k0 = bl * 32;
        for (r, acc) in acc_i64.iter_mut().enumerate() {
            let xr = &x[r * k + k0..r * k + k0 + 32];
            for j in 0..16 {
                let b = qs[j];
                let w0 = i64::from(lut[(b & 0x0F) as usize]);
                let w1 = i64::from(lut[(b >> 4) as usize]);
                *acc = acc
                    .wrapping_add(w0.wrapping_mul(i64::from(xr[j])))
                    .wrapping_add(w1.wrapping_mul(i64::from(xr[16 + j])));
            }
        }
    }
}

#[allow(dead_code)]
#[inline]
fn dot_ptq1_col_f32_1row_scalar(col_raw: &[u8], x: &[f32], kb: usize) -> f32 {
    let mut trits = [0i8; 128];
    let mut acc = 0f32;
    for bl in 0..kb {
        let blk = &col_raw[bl * 28..(bl + 1) * 28];
        let d = f16_to_f32_fast(u16::from_le_bytes([blk[26], blk[27]]));
        if d == 0.0 {
            continue;
        }
        decode_ptq1_trit_block(&blk[..26], &mut trits);
        let xr = &x[bl * 128..bl * 128 + 128];
        let mut gsum = 0f32;
        for (&t, &xv) in trits.iter().zip(xr) {
            gsum += f32::from(t) * xv;
        }
        acc += d * gsum;
    }
    acc
}

#[allow(dead_code)]
#[inline]
fn dot_ptq1_col_f32_rows_scalar(col_raw: &[u8], x: &[f32], k: usize, kb: usize, col_out: &mut [f32]) {
    let mut trits = [0i8; 128];
    for bl in 0..kb {
        let blk = &col_raw[bl * 28..(bl + 1) * 28];
        let d = f16_to_f32_fast(u16::from_le_bytes([blk[26], blk[27]]));
        if d == 0.0 {
            continue;
        }
        decode_ptq1_trit_block(&blk[..26], &mut trits);
        let k0 = bl * 128;
        for (r, acc) in col_out.iter_mut().enumerate() {
            let xr = &x[r * k + k0..r * k + k0 + 128];
            let mut gsum = 0f32;
            for (&t, &xv) in trits.iter().zip(xr) {
                gsum += f32::from(t) * xv;
            }
            *acc += d * gsum;
        }
    }
}

#[allow(dead_code)]
#[inline]
fn dot_q4_0_col_f32_1row_scalar(col_raw: &[u8], x: &[f32], kb: usize) -> f32 {
    let mut nibs = [0i8; Q4_0_BLOCK_ELEMS];
    let mut acc = 0f32;
    for bl in 0..kb {
        let blk = &col_raw[bl * Q4_0_BLOCK_BYTES..(bl + 1) * Q4_0_BLOCK_BYTES];
        let d = decode_q4_0_block(blk, &mut nibs);
        if d == 0.0 {
            continue;
        }
        let xr = &x[bl * 32..bl * 32 + 32];
        let mut gsum = 0f32;
        for (&q, &xv) in nibs.iter().zip(xr) {
            gsum += f32::from(q) * xv;
        }
        acc += d * gsum;
    }
    acc
}

#[allow(dead_code)]
#[inline]
fn dot_q4_0_col_f32_rows_scalar(col_raw: &[u8], x: &[f32], k: usize, kb: usize, col_out: &mut [f32]) {
    let mut nibs = [0i8; Q4_0_BLOCK_ELEMS];
    for bl in 0..kb {
        let blk = &col_raw[bl * Q4_0_BLOCK_BYTES..(bl + 1) * Q4_0_BLOCK_BYTES];
        let d = decode_q4_0_block(blk, &mut nibs);
        if d == 0.0 {
            continue;
        }
        let k0 = bl * 32;
        for (r, acc) in col_out.iter_mut().enumerate() {
            let xr = &x[r * k + k0..r * k + k0 + 32];
            let mut gsum = 0f32;
            for (&q, &xv) in nibs.iter().zip(xr) {
                gsum += f32::from(q) * xv;
            }
            *acc += d * gsum;
        }
    }
}

// =================================================================================================
// AArch64 ASIMD + DotProd (`vdotq_s32` / `vqtbl1q_s8` nibble-LUT) Kernels
// =================================================================================================

#[cfg(target_arch = "aarch64")]
mod aarch64_kernels {
    use super::*;
    use core::arch::aarch64::*;

    /// 8-bit algebraic unpack of one 26-byte `PTQ1_0` block into 8 `int8x16_t` vectors of trits
    /// `{-1, 0, +1}`, bit-exact with `decode_ptq1_trit_block` using single-cycle `vmulq_u8` + compares.
    #[inline(always)]
    unsafe fn unpack_ptq1_block_i8(packed_ptr: *const u8) -> [int8x16_t; 8] {
        let c86 = vdupq_n_u8(86);
        let c171 = vdupq_n_u8(171);
        let c3 = vdupq_n_u8(3);
        let c9 = vdupq_n_u8(9);

        #[inline(always)]
        unsafe fn to_trits(d: uint8x16_t, c86: uint8x16_t, c171: uint8x16_t) -> int8x16_t {
            vreinterpretq_s8_u8(vsubq_u8(vcltq_u8(d, c86), vcgeq_u8(d, c171)))
        }

        // Strip 0: bytes 0..16 -> 5 planes x 16 trits = coords 0..80.
        let mut d = vld1q_u8(packed_ptr);
        let t0 = to_trits(d, c86, c171);
        d = vmulq_u8(d, c3);
        let t1 = to_trits(d, c86, c171);
        d = vmulq_u8(d, c3);
        let t2 = to_trits(d, c86, c171);
        d = vmulq_u8(d, c3);
        let t3 = to_trits(d, c86, c171);
        d = vmulq_u8(d, c3);
        let t4 = to_trits(d, c86, c171);

        // Strip 1: bytes 16..24 -> 5 planes x 8 trits = coords 80..120.
        let s0 = vld1_u8(packed_ptr.add(16));
        let s1 = vmul_u8(s0, vdup_n_u8(3));
        let d01 = vcombine_u8(s0, s1);
        let t5 = to_trits(d01, c86, c171);
        let d23 = vmulq_u8(d01, c9);
        let t6 = to_trits(d23, c86, c171);

        // Plane 4 of strip 1 (coords 112..120) + planes 0..4 of strip 2 (coords 120..128).
        let s4 = vmul_u8(vget_high_u8(d23), vdup_n_u8(3));
        let b24 = *packed_ptr.add(24);
        let b25 = *packed_ptr.add(25);
        let tail_arr: [u8; 8] = [
            b24,
            b25,
            b24.wrapping_mul(3),
            b25.wrapping_mul(3),
            b24.wrapping_mul(9),
            b25.wrapping_mul(9),
            b24.wrapping_mul(27),
            b25.wrapping_mul(27),
        ];
        let d_last = vcombine_u8(s4, vld1_u8(tail_arr.as_ptr()));
        let t7 = to_trits(d_last, c86, c171);

        [t0, t1, t2, t3, t4, t5, t6, t7]
    }

    /// Dot product of 128 signed `i8` trits with 128 signed `i8` activations using `vdotq_s32` (`sdot`).
    #[target_feature(enable = "dotprod")]
    #[inline]
    unsafe fn dot128_i8_dotprod(t: &[int8x16_t; 8], x_ptr: *const i8) -> i32 {
        let mut a0 = vdupq_n_s32(0);
        let mut a1 = vdupq_n_s32(0);
        a0 = vdotq_s32(a0, t[0], vld1q_s8(x_ptr));
        a1 = vdotq_s32(a1, t[1], vld1q_s8(x_ptr.add(16)));
        a0 = vdotq_s32(a0, t[2], vld1q_s8(x_ptr.add(32)));
        a1 = vdotq_s32(a1, t[3], vld1q_s8(x_ptr.add(48)));
        a0 = vdotq_s32(a0, t[4], vld1q_s8(x_ptr.add(64)));
        a1 = vdotq_s32(a1, t[5], vld1q_s8(x_ptr.add(80)));
        a0 = vdotq_s32(a0, t[6], vld1q_s8(x_ptr.add(96)));
        a1 = vdotq_s32(a1, t[7], vld1q_s8(x_ptr.add(112)));
        vaddvq_s32(vaddq_s32(a0, a1))
    }

    /// Dual `(x_lo, x_hi)` `vdotq_s32` for exact `i16` activations (`|x| <= 16383`) against 128 trits.
    #[target_feature(enable = "dotprod")]
    #[inline]
    unsafe fn dot128_split_dotprod(
        t: &[int8x16_t; 8],
        x_lo: *const i8,
        x_hi: *const i8,
    ) -> i32 {
        let mut lo0 = vdupq_n_s32(0);
        let mut lo1 = vdupq_n_s32(0);
        let mut hi0 = vdupq_n_s32(0);
        let mut hi1 = vdupq_n_s32(0);
        for u in 0..4 {
            let o0 = (2 * u) * 16;
            let o1 = (2 * u + 1) * 16;
            let t0 = t[2 * u];
            let t1 = t[2 * u + 1];
            lo0 = vdotq_s32(lo0, t0, vld1q_s8(x_lo.add(o0)));
            lo1 = vdotq_s32(lo1, t1, vld1q_s8(x_lo.add(o1)));
            hi0 = vdotq_s32(hi0, t0, vld1q_s8(x_hi.add(o0)));
            hi1 = vdotq_s32(hi1, t1, vld1q_s8(x_hi.add(o1)));
        }
        let s_lo = vaddvq_s32(vaddq_s32(lo0, lo1));
        let s_hi = vaddvq_s32(vaddq_s32(hi0, hi1));
        (s_hi << 7).wrapping_add(s_lo)
    }

    /// Base ASIMD fallback (no `dotprod`) for 128 `i8` trits dot `i16` activations.
    #[inline]
    unsafe fn dot128_i16_asimd(t: &[int8x16_t; 8], x_ptr: *const i16) -> i32 {
        let mut a0 = vdupq_n_s32(0);
        let mut a1 = vdupq_n_s32(0);
        for u in 0..8 {
            let tv = t[u];
            let lo16 = vmovl_s8(vget_low_s8(tv));
            let hi16 = vmovl_high_s8(tv);
            let x0 = vld1q_s16(x_ptr.add(u * 16));
            let x1 = vld1q_s16(x_ptr.add(u * 16 + 8));
            a0 = vmlal_s16(a0, vget_low_s16(lo16), vget_low_s16(x0));
            a1 = vmlal_high_s16(a1, lo16, x0);
            a0 = vmlal_s16(a0, vget_low_s16(hi16), vget_low_s16(x1));
            a1 = vmlal_high_s16(a1, hi16, x1);
        }
        vaddvq_s32(vaddq_s32(a0, a1))
    }

    /// 2-column paired `PTQ1_0` `ColQuant` kernel using `vdotq_s32` (reuses `x_lo`/`x_hi` loads across 2 cols!).
    #[target_feature(enable = "dotprod")]
    pub unsafe fn dot_ptq1_2col_prepared_dotprod(
        col0_raw: &[u8],
        col1_raw: &[u8],
        sc0: &[f32],
        sc1: &[f32],
        prep: &PreparedRowI16,
        kb: usize,
        mode: ScaleQuantMode,
        smax0: f32,
        step0: f32,
        inv0: f64,
        smax1: f32,
        step1: f32,
        inv1: f64,
        q_max: u32,
    ) -> (i64, i64) {
        let p0 = col0_raw.as_ptr();
        let p1 = col1_raw.as_ptr();
        let xlo = prep.x_lo.as_ptr();
        let mut acc0 = 0i64;
        let mut acc1 = 0i64;
        if prep.single_i8 {
            for bl in 0..kb {
                let d0 = *sc0.get_unchecked(bl);
                let d1 = *sc1.get_unchecked(bl);
                let m0 = if d0 == 0.0 { 0 } else { i64::from(quantize_group_fast(mode, d0, smax0, step0, q_max, inv0)) };
                let m1 = if d1 == 0.0 { 0 } else { i64::from(quantize_group_fast(mode, d1, smax1, step1, q_max, inv1)) };
                if m0 == 0 && m1 == 0 {
                    continue;
                }
                let xb = xlo.add(bl * 128);
                if m0 != 0 && m1 != 0 {
                    let t0 = unpack_ptq1_block_i8(p0.add(bl * 28));
                    let t1 = unpack_ptq1_block_i8(p1.add(bl * 28));
                    let (mut a0, mut b0, mut a1, mut b1) =
                        (vdupq_n_s32(0), vdupq_n_s32(0), vdupq_n_s32(0), vdupq_n_s32(0));
                    for u in 0..4 {
                        let vx0 = vld1q_s8(xb.add((2 * u) * 16));
                        let vx1 = vld1q_s8(xb.add((2 * u + 1) * 16));
                        a0 = vdotq_s32(a0, t0[2 * u], vx0);
                        b0 = vdotq_s32(b0, t0[2 * u + 1], vx1);
                        a1 = vdotq_s32(a1, t1[2 * u], vx0);
                        b1 = vdotq_s32(b1, t1[2 * u + 1], vx1);
                    }
                    acc0 = acc0.wrapping_add(m0.wrapping_mul(i64::from(vaddvq_s32(vaddq_s32(a0, b0)))));
                    acc1 = acc1.wrapping_add(m1.wrapping_mul(i64::from(vaddvq_s32(vaddq_s32(a1, b1)))));
                } else if m0 != 0 {
                    let t0 = unpack_ptq1_block_i8(p0.add(bl * 28));
                    acc0 = acc0.wrapping_add(m0.wrapping_mul(i64::from(dot128_i8_dotprod(&t0, xb))));
                } else {
                    let t1 = unpack_ptq1_block_i8(p1.add(bl * 28));
                    acc1 = acc1.wrapping_add(m1.wrapping_mul(i64::from(dot128_i8_dotprod(&t1, xb))));
                }
            }
        } else {
            let xhi = prep.x_hi.as_ptr();
            for bl in 0..kb {
                let d0 = *sc0.get_unchecked(bl);
                let d1 = *sc1.get_unchecked(bl);
                let m0 = if d0 == 0.0 { 0 } else { i64::from(quantize_group_fast(mode, d0, smax0, step0, q_max, inv0)) };
                let m1 = if d1 == 0.0 { 0 } else { i64::from(quantize_group_fast(mode, d1, smax1, step1, q_max, inv1)) };
                if m0 == 0 && m1 == 0 {
                    continue;
                }
                let xbl = xlo.add(bl * 128);
                let xbh = xhi.add(bl * 128);
                if m0 != 0 && m1 != 0 {
                    let t0 = unpack_ptq1_block_i8(p0.add(bl * 28));
                    let t1 = unpack_ptq1_block_i8(p1.add(bl * 28));
                    let (mut l0a, mut l0b, mut h0a, mut h0b) =
                        (vdupq_n_s32(0), vdupq_n_s32(0), vdupq_n_s32(0), vdupq_n_s32(0));
                    let (mut l1a, mut l1b, mut h1a, mut h1b) =
                        (vdupq_n_s32(0), vdupq_n_s32(0), vdupq_n_s32(0), vdupq_n_s32(0));
                    for u in 0..4 {
                        let o0 = (2 * u) * 16;
                        let o1 = (2 * u + 1) * 16;
                        let vl0 = vld1q_s8(xbl.add(o0));
                        let vl1 = vld1q_s8(xbl.add(o1));
                        let vh0 = vld1q_s8(xbh.add(o0));
                        let vh1 = vld1q_s8(xbh.add(o1));
                        l0a = vdotq_s32(l0a, t0[2 * u], vl0);
                        l0b = vdotq_s32(l0b, t0[2 * u + 1], vl1);
                        h0a = vdotq_s32(h0a, t0[2 * u], vh0);
                        h0b = vdotq_s32(h0b, t0[2 * u + 1], vh1);
                        l1a = vdotq_s32(l1a, t1[2 * u], vl0);
                        l1b = vdotq_s32(l1b, t1[2 * u + 1], vl1);
                        h1a = vdotq_s32(h1a, t1[2 * u], vh0);
                        h1b = vdotq_s32(h1b, t1[2 * u + 1], vh1);
                    }
                    let g0 = (vaddvq_s32(vaddq_s32(h0a, h0b)) << 7)
                        .wrapping_add(vaddvq_s32(vaddq_s32(l0a, l0b)));
                    let g1 = (vaddvq_s32(vaddq_s32(h1a, h1b)) << 7)
                        .wrapping_add(vaddvq_s32(vaddq_s32(l1a, l1b)));
                    acc0 = acc0.wrapping_add(m0.wrapping_mul(i64::from(g0)));
                    acc1 = acc1.wrapping_add(m1.wrapping_mul(i64::from(g1)));
                } else if m0 != 0 {
                    let t0 = unpack_ptq1_block_i8(p0.add(bl * 28));
                    acc0 = acc0.wrapping_add(m0.wrapping_mul(i64::from(dot128_split_dotprod(&t0, xbl, xbh))));
                } else {
                    let t1 = unpack_ptq1_block_i8(p1.add(bl * 28));
                    acc1 = acc1.wrapping_add(m1.wrapping_mul(i64::from(dot128_split_dotprod(&t1, xbl, xbh))));
                }
            }
        }
        (acc0, acc1)
    }

    #[target_feature(enable = "dotprod")]
    pub unsafe fn dot_ptq1_col_prepared_dotprod(
        col_raw: &[u8],
        scales: &[f32],
        prep: &PreparedRowI16,
        kb: usize,
        mode: ScaleQuantMode,
        s_max: f32,
        step: f32,
        q_max: u32,
        inv_mul: f64,
    ) -> i64 {
        let raw_ptr = col_raw.as_ptr();
        let xlo = prep.x_lo.as_ptr();
        let mut acc = 0i64;
        if prep.single_i8 {
            for bl in 0..kb {
                let d = *scales.get_unchecked(bl);
                if d == 0.0 {
                    continue;
                }
                let m = i64::from(quantize_group_fast(mode, d, s_max, step, q_max, inv_mul));
                if m == 0 {
                    continue;
                }
                let t = unpack_ptq1_block_i8(raw_ptr.add(bl * 28));
                let gsum = dot128_i8_dotprod(&t, xlo.add(bl * 128));
                acc = acc.wrapping_add(m.wrapping_mul(i64::from(gsum)));
            }
        } else {
            let xhi = prep.x_hi.as_ptr();
            for bl in 0..kb {
                let d = *scales.get_unchecked(bl);
                if d == 0.0 {
                    continue;
                }
                let m = i64::from(quantize_group_fast(mode, d, s_max, step, q_max, inv_mul));
                if m == 0 {
                    continue;
                }
                let t = unpack_ptq1_block_i8(raw_ptr.add(bl * 28));
                let gsum = dot128_split_dotprod(&t, xlo.add(bl * 128), xhi.add(bl * 128));
                acc = acc.wrapping_add(m.wrapping_mul(i64::from(gsum)));
            }
        }
        acc
    }

    pub unsafe fn dot_ptq1_col_i16_1row_asimd(
        col_raw: &[u8],
        scales: &[f32],
        x: &[i16],
        kb: usize,
        mode: ScaleQuantMode,
        s_max: f32,
        step: f32,
        q_max: u32,
        inv_mul: f64,
    ) -> i64 {
        let raw_ptr = col_raw.as_ptr();
        let x_ptr = x.as_ptr();
        let mut acc = 0i64;
        for bl in 0..kb {
            let d = *scales.get_unchecked(bl);
            if d == 0.0 {
                continue;
            }
            let m = i64::from(quantize_group_fast(mode, d, s_max, step, q_max, inv_mul));
            if m == 0 {
                continue;
            }
            let t = unpack_ptq1_block_i8(raw_ptr.add(bl * 28));
            let gsum = dot128_i16_asimd(&t, x_ptr.add(bl * 128));
            acc = acc.wrapping_add(m.wrapping_mul(i64::from(gsum)));
        }
        acc
    }

    #[target_feature(enable = "dotprod")]
    pub unsafe fn dot_ptq1_col_rows_dotprod(
        col_raw: &[u8],
        scales: &[f32],
        preps: &[PreparedRowI16],
        kb: usize,
        mode: ScaleQuantMode,
        s_max: f32,
        step: f32,
        q_max: u32,
        inv_mul: f64,
        acc_i64: &mut [i64],
    ) {
        let raw_ptr = col_raw.as_ptr();
        for bl in 0..kb {
            let d = *scales.get_unchecked(bl);
            if d == 0.0 {
                continue;
            }
            let m = i64::from(quantize_group_fast(mode, d, s_max, step, q_max, inv_mul));
            if m == 0 {
                continue;
            }
            let t = unpack_ptq1_block_i8(raw_ptr.add(bl * 28));
            let k0 = bl * 128;
            for (r, acc) in acc_i64.iter_mut().enumerate() {
                let p = &preps[r];
                let gsum = if p.single_i8 {
                    dot128_i8_dotprod(&t, p.x_lo.as_ptr().add(k0))
                } else {
                    dot128_split_dotprod(&t, p.x_lo.as_ptr().add(k0), p.x_hi.as_ptr().add(k0))
                };
                *acc = acc.wrapping_add(m.wrapping_mul(i64::from(gsum)));
            }
        }
    }

    /// `Q4_0` `ColMaxNorm7` using 16-byte `vqtbl1q_s8` nibble-LUT + `vdotq_s32` (`sdot`).
    #[target_feature(enable = "dotprod")]
    pub unsafe fn dot_q4_0_col_maxnorm7_dotprod(
        col_raw: &[u8],
        scales: &[f32],
        prep: &PreparedRowI16,
        kb: usize,
        w_max: f32,
        inv_mul: f64,
    ) -> i64 {
        let raw_ptr = col_raw.as_ptr();
        let xlo = prep.x_lo.as_ptr();
        let mask_0f = vdupq_n_u8(0x0F);
        let mut acc_lo = vdupq_n_s32(0);
        let mut acc_hi = vdupq_n_s32(0);
        let mut total = 0i64;
        if prep.single_i8 {
            for bl in 0..kb {
                let d = *scales.get_unchecked(bl);
                if d == 0.0 {
                    continue;
                }
                let lut_arr = build_q4_0_block_lut_i8(d, w_max, inv_mul);
                let lut = vld1q_s8(lut_arr.as_ptr());
                let qs = vld1q_u8(raw_ptr.add(bl * Q4_0_BLOCK_BYTES + 2));
                let w0 = vqtbl1q_s8(lut, vandq_u8(qs, mask_0f));
                let w1 = vqtbl1q_s8(lut, vshrq_n_u8::<4>(qs));
                let xb = xlo.add(bl * 32);
                acc_lo = vdotq_s32(acc_lo, w0, vld1q_s8(xb));
                acc_lo = vdotq_s32(acc_lo, w1, vld1q_s8(xb.add(16)));
                if (bl & 63) == 63 {
                    total = total.wrapping_add(i64::from(vaddvq_s32(acc_lo)));
                    acc_lo = vdupq_n_s32(0);
                }
            }
            total.wrapping_add(i64::from(vaddvq_s32(acc_lo)))
        } else {
            let xhi = prep.x_hi.as_ptr();
            for bl in 0..kb {
                let d = *scales.get_unchecked(bl);
                if d == 0.0 {
                    continue;
                }
                let lut_arr = build_q4_0_block_lut_i8(d, w_max, inv_mul);
                let lut = vld1q_s8(lut_arr.as_ptr());
                let qs = vld1q_u8(raw_ptr.add(bl * Q4_0_BLOCK_BYTES + 2));
                let w0 = vqtbl1q_s8(lut, vandq_u8(qs, mask_0f));
                let w1 = vqtbl1q_s8(lut, vshrq_n_u8::<4>(qs));
                let xbl = xlo.add(bl * 32);
                let xbh = xhi.add(bl * 32);
                acc_lo = vdotq_s32(acc_lo, w0, vld1q_s8(xbl));
                acc_lo = vdotq_s32(acc_lo, w1, vld1q_s8(xbl.add(16)));
                acc_hi = vdotq_s32(acc_hi, w0, vld1q_s8(xbh));
                acc_hi = vdotq_s32(acc_hi, w1, vld1q_s8(xbh.add(16)));
                if (bl & 63) == 63 {
                    let s_lo = i64::from(vaddvq_s32(acc_lo));
                    let s_hi = i64::from(vaddvq_s32(acc_hi));
                    total = total.wrapping_add((s_hi << 7).wrapping_add(s_lo));
                    acc_lo = vdupq_n_s32(0);
                    acc_hi = vdupq_n_s32(0);
                }
            }
            let s_lo = i64::from(vaddvq_s32(acc_lo));
            let s_hi = i64::from(vaddvq_s32(acc_hi));
            total.wrapping_add((s_hi << 7).wrapping_add(s_lo))
        }
    }

    /// `Q4_0` `ColMaxNorm7` multi-row using `vqtbl1q_s8` nibble-LUT + `vdotq_s32`.
    #[target_feature(enable = "dotprod")]
    pub unsafe fn dot_q4_0_col_maxnorm7_rows_dotprod(
        col_raw: &[u8],
        scales: &[f32],
        preps: &[PreparedRowI16],
        kb: usize,
        w_max: f32,
        inv_mul: f64,
        acc_i64: &mut [i64],
    ) {
        let raw_ptr = col_raw.as_ptr();
        let mask_0f = vdupq_n_u8(0x0F);
        for bl in 0..kb {
            let d = *scales.get_unchecked(bl);
            if d == 0.0 {
                continue;
            }
            let lut_arr = build_q4_0_block_lut_i8(d, w_max, inv_mul);
            let lut = vld1q_s8(lut_arr.as_ptr());
            let qs = vld1q_u8(raw_ptr.add(bl * Q4_0_BLOCK_BYTES + 2));
            let w0 = vqtbl1q_s8(lut, vandq_u8(qs, mask_0f));
            let w1 = vqtbl1q_s8(lut, vshrq_n_u8::<4>(qs));
            let k0 = bl * 32;
            for (r, acc) in acc_i64.iter_mut().enumerate() {
                let p = &preps[r];
                if p.single_i8 {
                    let xb = p.x_lo.as_ptr().add(k0);
                    let mut a = vdupq_n_s32(0);
                    a = vdotq_s32(a, w0, vld1q_s8(xb));
                    a = vdotq_s32(a, w1, vld1q_s8(xb.add(16)));
                    *acc = acc.wrapping_add(i64::from(vaddvq_s32(a)));
                } else {
                    let xbl = p.x_lo.as_ptr().add(k0);
                    let xbh = p.x_hi.as_ptr().add(k0);
                    let mut alo = vdupq_n_s32(0);
                    let mut ahi = vdupq_n_s32(0);
                    alo = vdotq_s32(alo, w0, vld1q_s8(xbl));
                    alo = vdotq_s32(alo, w1, vld1q_s8(xbl.add(16)));
                    ahi = vdotq_s32(ahi, w0, vld1q_s8(xbh));
                    ahi = vdotq_s32(ahi, w1, vld1q_s8(xbh.add(16)));
                    let gsum = (i64::from(vaddvq_s32(ahi)) << 7).wrapping_add(i64::from(vaddvq_s32(alo)));
                    *acc = acc.wrapping_add(gsum);
                }
            }
        }
    }

    /// `PTQ1_0` FP32 dot product for 128 unpacked `i8` trits against `f32` vector using ASIMD `vfmaq_f32`.
    #[inline(always)]
    unsafe fn dot128_f32_asimd(t: &[int8x16_t; 8], x_ptr: *const f32) -> f32 {
        let mut a0 = vdupq_n_f32(0.0);
        let mut a1 = vdupq_n_f32(0.0);
        let mut a2 = vdupq_n_f32(0.0);
        let mut a3 = vdupq_n_f32(0.0);
        for u in 0..8 {
            let tv = t[u];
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

    pub unsafe fn dot_ptq1_col_f32_1row_asimd(col_raw: &[u8], x: &[f32], kb: usize) -> f32 {
        let raw_ptr = col_raw.as_ptr();
        let x_ptr = x.as_ptr();
        let mut acc = 0f32;
        for bl in 0..kb {
            let blk = raw_ptr.add(bl * 28);
            let d = f16_to_f32_fast(u16::from_le_bytes([*blk.add(26), *blk.add(27)]));
            if d == 0.0 {
                continue;
            }
            let t = unpack_ptq1_block_i8(blk);
            acc += d * dot128_f32_asimd(&t, x_ptr.add(bl * 128));
        }
        acc
    }

    pub unsafe fn dot_ptq1_col_f32_rows_asimd(
        col_raw: &[u8],
        x: &[f32],
        k: usize,
        kb: usize,
        col_out: &mut [f32],
    ) {
        let raw_ptr = col_raw.as_ptr();
        let x_ptr = x.as_ptr();
        for bl in 0..kb {
            let blk = raw_ptr.add(bl * 28);
            let d = f16_to_f32_fast(u16::from_le_bytes([*blk.add(26), *blk.add(27)]));
            if d == 0.0 {
                continue;
            }
            let t = unpack_ptq1_block_i8(blk);
            let k0 = bl * 128;
            for (r, acc) in col_out.iter_mut().enumerate() {
                *acc += d * dot128_f32_asimd(&t, x_ptr.add(r * k + k0));
            }
        }
    }

    /// `Q4_0` FP32 1-row dot product using ASIMD nibble unpack + `vfmaq_f32`.
    pub unsafe fn dot_q4_0_col_f32_1row_asimd(col_raw: &[u8], x: &[f32], kb: usize) -> f32 {
        let raw_ptr = col_raw.as_ptr();
        let x_ptr = x.as_ptr();
        let mask_0f = vdupq_n_u8(0x0F);
        let eight = vdupq_n_s8(8);
        let mut acc = 0f32;
        for bl in 0..kb {
            let blk = raw_ptr.add(bl * Q4_0_BLOCK_BYTES);
            let d = f16_to_f32_fast(u16::from_le_bytes([*blk, *blk.add(1)]));
            if d == 0.0 {
                continue;
            }
            let qs = vld1q_u8(blk.add(2));
            let q0 = vsubq_s8(vreinterpretq_s8_u8(vandq_u8(qs, mask_0f)), eight);
            let q1 = vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8::<4>(qs)), eight);
            let xp = x_ptr.add(bl * 32);

            let lo0 = vmovl_s8(vget_low_s8(q0));
            let hi0 = vmovl_high_s8(q0);
            let lo1 = vmovl_s8(vget_low_s8(q1));
            let hi1 = vmovl_high_s8(q1);

            let mut a0 = vmulq_f32(vcvtq_f32_s32(vmovl_s16(vget_low_s16(lo0))), vld1q_f32(xp));
            let mut a1 = vmulq_f32(vcvtq_f32_s32(vmovl_high_s16(lo0)), vld1q_f32(xp.add(4)));
            let mut a2 = vmulq_f32(vcvtq_f32_s32(vmovl_s16(vget_low_s16(hi0))), vld1q_f32(xp.add(8)));
            let mut a3 = vmulq_f32(vcvtq_f32_s32(vmovl_high_s16(hi0)), vld1q_f32(xp.add(12)));

            a0 = vfmaq_f32(a0, vcvtq_f32_s32(vmovl_s16(vget_low_s16(lo1))), vld1q_f32(xp.add(16)));
            a1 = vfmaq_f32(a1, vcvtq_f32_s32(vmovl_high_s16(lo1)), vld1q_f32(xp.add(20)));
            a2 = vfmaq_f32(a2, vcvtq_f32_s32(vmovl_s16(vget_low_s16(hi1))), vld1q_f32(xp.add(24)));
            a3 = vfmaq_f32(a3, vcvtq_f32_s32(vmovl_high_s16(hi1)), vld1q_f32(xp.add(28)));

            acc += d * vaddvq_f32(vaddq_f32(vaddq_f32(a0, a1), vaddq_f32(a2, a3)));
        }
        acc
    }

    pub unsafe fn dot_q4_0_col_f32_rows_asimd(
        col_raw: &[u8],
        x: &[f32],
        k: usize,
        kb: usize,
        col_out: &mut [f32],
    ) {
        let raw_ptr = col_raw.as_ptr();
        let x_ptr = x.as_ptr();
        let mask_0f = vdupq_n_u8(0x0F);
        let eight = vdupq_n_s8(8);
        for bl in 0..kb {
            let blk = raw_ptr.add(bl * Q4_0_BLOCK_BYTES);
            let d = f16_to_f32_fast(u16::from_le_bytes([*blk, *blk.add(1)]));
            if d == 0.0 {
                continue;
            }
            let qs = vld1q_u8(blk.add(2));
            let q0 = vsubq_s8(vreinterpretq_s8_u8(vandq_u8(qs, mask_0f)), eight);
            let q1 = vsubq_s8(vreinterpretq_s8_u8(vshrq_n_u8::<4>(qs)), eight);
            let lo0 = vmovl_s8(vget_low_s8(q0));
            let hi0 = vmovl_high_s8(q0);
            let lo1 = vmovl_s8(vget_low_s8(q1));
            let hi1 = vmovl_high_s8(q1);
            let f0 = vcvtq_f32_s32(vmovl_s16(vget_low_s16(lo0)));
            let f1 = vcvtq_f32_s32(vmovl_high_s16(lo0));
            let f2 = vcvtq_f32_s32(vmovl_s16(vget_low_s16(hi0)));
            let f3 = vcvtq_f32_s32(vmovl_high_s16(hi0));
            let f4 = vcvtq_f32_s32(vmovl_s16(vget_low_s16(lo1)));
            let f5 = vcvtq_f32_s32(vmovl_high_s16(lo1));
            let f6 = vcvtq_f32_s32(vmovl_s16(vget_low_s16(hi1)));
            let f7 = vcvtq_f32_s32(vmovl_high_s16(hi1));
            let k0 = bl * 32;
            for (r, acc) in col_out.iter_mut().enumerate() {
                let xp = x_ptr.add(r * k + k0);
                let mut a0 = vmulq_f32(f0, vld1q_f32(xp));
                let mut a1 = vmulq_f32(f1, vld1q_f32(xp.add(4)));
                let mut a2 = vmulq_f32(f2, vld1q_f32(xp.add(8)));
                let mut a3 = vmulq_f32(f3, vld1q_f32(xp.add(12)));
                a0 = vfmaq_f32(a0, f4, vld1q_f32(xp.add(16)));
                a1 = vfmaq_f32(a1, f5, vld1q_f32(xp.add(20)));
                a2 = vfmaq_f32(a2, f6, vld1q_f32(xp.add(24)));
                a3 = vfmaq_f32(a3, f7, vld1q_f32(xp.add(28)));
                *acc += d * vaddvq_f32(vaddq_f32(vaddq_f32(a0, a1), vaddq_f32(a2, a3)));
            }
        }
    }
}

// =================================================================================================
// x86_64 AVX-512 (VNNI `vpdpbusd` + BW) & AVX2 (`vpmaddubsw` / `vpmaddwd` / `FMA`) Kernels
// =================================================================================================

#[cfg(target_arch = "x86_64")]
mod x86_kernels {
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

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn hsum_ps_avx2(v: __m256) -> f32 {
        let lo = _mm256_castps256_ps128(v);
        let hi = _mm256_extractf128_ps::<1>(v);
        let s4 = _mm_add_ps(lo, hi);
        let s2 = _mm_add_ps(s4, _mm_movehl_ps(s4, s4));
        let s1 = _mm_add_ss(s2, _mm_shuffle_ps::<0x55>(s2, s2));
        _mm_cvtss_f32(s1)
    }

    /// 8-bit unsigned trit unpack (`u8 in {0, 1, 2}` = `trit + 1`) of TWO 26-byte `PTQ1_0` blocks
    /// (col0 in low 128-bit half, col1 in high 128-bit half of each `__m256i`) for AVX2 `vpmaddubsw`!
    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn unpack_ptq1_2blocks_u8_avx2(p0: *const u8, p1: *const u8) -> [__m256i; 8] {
        let flip = _mm256_set1_epi8(-128i8);
        // Unsigned d >= 86  <=>  signed (d ^ 0x80) > (86 ^ 0x80) - 1 = -43
        // Unsigned d >= 171 <=>  signed (d ^ 0x80) > (171 ^ 0x80) - 1 = 42
        let thr85 = _mm256_set1_epi8(-43i8);
        let thr170 = _mm256_set1_epi8(42i8);

        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn to_u8_trits(d: __m256i, flip: __m256i, thr85: __m256i, thr170: __m256i) -> __m256i {
            let ds = _mm256_xor_si256(d, flip);
            let g1 = _mm256_cmpgt_epi8(ds, thr85); // -1 if d >= 86 else 0
            let g2 = _mm256_cmpgt_epi8(ds, thr170); // -1 if d >= 171 else 0
            // 0 - (g1 + g2) = (d >= 86) + (d >= 171) in {0, 1, 2}
            _mm256_sub_epi8(_mm256_setzero_si256(), _mm256_add_epi8(g1, g2))
        }

        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn mul3_u8(d: __m256i) -> __m256i {
            _mm256_add_epi8(d, _mm256_add_epi8(d, d))
        }

        // Strip 0: bytes 0..16 for both columns.
        let mut d = _mm256_set_m128i(
            _mm_loadu_si128(p1 as *const __m128i),
            _mm_loadu_si128(p0 as *const __m128i),
        );
        let t0 = to_u8_trits(d, flip, thr85, thr170);
        d = mul3_u8(d);
        let t1 = to_u8_trits(d, flip, thr85, thr170);
        d = mul3_u8(d);
        let t2 = to_u8_trits(d, flip, thr85, thr170);
        d = mul3_u8(d);
        let t3 = to_u8_trits(d, flip, thr85, thr170);
        d = mul3_u8(d);
        let t4 = to_u8_trits(d, flip, thr85, thr170);

        // Strip 1: bytes 16..24 for both columns.
        let s0_a = _mm_loadl_epi64(p0.add(16) as *const __m128i);
        let s0_b = _mm_loadl_epi64(p1.add(16) as *const __m128i);
        let s1_a = _mm_add_epi8(s0_a, _mm_add_epi8(s0_a, s0_a));
        let s1_b = _mm_add_epi8(s0_b, _mm_add_epi8(s0_b, s0_b));
        let d01 = _mm256_set_m128i(_mm_unpacklo_epi64(s0_b, s1_b), _mm_unpacklo_epi64(s0_a, s1_a));
        let t5 = to_u8_trits(d01, flip, thr85, thr170);
        let d23 = mul3_u8(mul3_u8(d01));
        let t6 = to_u8_trits(d23, flip, thr85, thr170);

        // Plane 4 of strip 1 + strip 2 for both columns.
        let d34 = mul3_u8(d23);
        let s4_a = _mm_srli_si128::<8>(_mm256_castsi256_si128(d34));
        let s4_b = _mm_srli_si128::<8>(_mm256_extracti128_si256::<1>(d34));
        macro_rules! build_tail {
            ($ptr:expr) => {{
                let b24 = *$ptr.add(24);
                let b25 = *$ptr.add(25);
                let v: u64 = u64::from(b24)
                    | (u64::from(b25) << 8)
                    | (u64::from(b24.wrapping_mul(3)) << 16)
                    | (u64::from(b25.wrapping_mul(3)) << 24)
                    | (u64::from(b24.wrapping_mul(9)) << 32)
                    | (u64::from(b25.wrapping_mul(9)) << 40)
                    | (u64::from(b24.wrapping_mul(27)) << 48)
                    | (u64::from(b25.wrapping_mul(27)) << 56);
                _mm_cvtsi64_si128(v as i64)
            }};
        }
        let d_last = _mm256_set_m128i(
            _mm_unpacklo_epi64(s4_b, build_tail!(p1)),
            _mm_unpacklo_epi64(s4_a, build_tail!(p0)),
        );
        let t7 = to_u8_trits(d_last, flip, thr85, thr170);

        [t0, t1, t2, t3, t4, t5, t6, t7]
    }

    /// 2-column paired AVX2 `vpmaddubsw` kernel for `PTQ1_0` (`|trit_u8 * x_i8| <= 256` -> 8 chunks
    /// sum safely in `i16` with max magnitude `4096 << 32767` before ONE `vpmaddwd` to `i32`!).
    #[target_feature(enable = "avx2")]
    pub unsafe fn dot_ptq1_2col_prepared_avx2(
        col0_raw: &[u8],
        col1_raw: &[u8],
        sc0: &[f32],
        sc1: &[f32],
        prep: &PreparedRowI16,
        kb: usize,
        mode: ScaleQuantMode,
        smax0: f32,
        step0: f32,
        inv0: f64,
        smax1: f32,
        step1: f32,
        inv1: f64,
        q_max: u32,
    ) -> (i64, i64) {
        let p0 = col0_raw.as_ptr();
        let p1 = col1_raw.as_ptr();
        let xlo = prep.x_lo.as_ptr();
        let ones16 = _mm256_set1_epi16(1);
        let mut acc0 = 0i64;
        let mut acc1 = 0i64;

        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn hsum_two_halves(v: __m256i) -> (i32, i32) {
            let lo = _mm256_castsi256_si128(v);
            let hi = _mm256_extracti128_si256::<1>(v);
            let sl2 = _mm_add_epi32(lo, _mm_unpackhi_epi64(lo, lo));
            let sl1 = _mm_add_epi32(sl2, _mm_shuffle_epi32::<0x55>(sl2));
            let sh2 = _mm_add_epi32(hi, _mm_unpackhi_epi64(hi, hi));
            let sh1 = _mm_add_epi32(sh2, _mm_shuffle_epi32::<0x55>(sh2));
            (_mm_cvtsi128_si32(sl1), _mm_cvtsi128_si32(sh1))
        }

        if prep.single_i8 {
            for bl in 0..kb {
                let d0 = *sc0.get_unchecked(bl);
                let d1 = *sc1.get_unchecked(bl);
                let m0 = if d0 == 0.0 { 0 } else { i64::from(quantize_group_fast(mode, d0, smax0, step0, q_max, inv0)) };
                let m1 = if d1 == 0.0 { 0 } else { i64::from(quantize_group_fast(mode, d1, smax1, step1, q_max, inv1)) };
                if m0 == 0 && m1 == 0 {
                    continue;
                }
                let tr = unpack_ptq1_2blocks_u8_avx2(p0.add(bl * 28), p1.add(bl * 28));
                let xb = xlo.add(bl * 128);
                let mut sum16 = _mm256_setzero_si256();
                for u in 0..8 {
                    let xv = _mm256_broadcastsi128_si256(_mm_loadu_si128(xb.add(u * 16) as *const __m128i));
                    sum16 = _mm256_add_epi16(sum16, _mm256_maddubs_epi16(tr[u], xv));
                }
                let sum32 = _mm256_madd_epi16(sum16, ones16);
                let (u0, u1) = hsum_two_halves(sum32);
                let bias = *prep.sum128_lo.get_unchecked(bl);
                acc0 = acc0.wrapping_add(m0.wrapping_mul(i64::from(u0.wrapping_sub(bias))));
                acc1 = acc1.wrapping_add(m1.wrapping_mul(i64::from(u1.wrapping_sub(bias))));
            }
        } else {
            let xhi = prep.x_hi.as_ptr();
            for bl in 0..kb {
                let d0 = *sc0.get_unchecked(bl);
                let d1 = *sc1.get_unchecked(bl);
                let m0 = if d0 == 0.0 { 0 } else { i64::from(quantize_group_fast(mode, d0, smax0, step0, q_max, inv0)) };
                let m1 = if d1 == 0.0 { 0 } else { i64::from(quantize_group_fast(mode, d1, smax1, step1, q_max, inv1)) };
                if m0 == 0 && m1 == 0 {
                    continue;
                }
                let tr = unpack_ptq1_2blocks_u8_avx2(p0.add(bl * 28), p1.add(bl * 28));
                let xbl = xlo.add(bl * 128);
                let xbh = xhi.add(bl * 128);
                let mut slo16 = _mm256_setzero_si256();
                let mut shi16 = _mm256_setzero_si256();
                for u in 0..8 {
                    let vl = _mm256_broadcastsi128_si256(_mm_loadu_si128(xbl.add(u * 16) as *const __m128i));
                    let vh = _mm256_broadcastsi128_si256(_mm_loadu_si128(xbh.add(u * 16) as *const __m128i));
                    slo16 = _mm256_add_epi16(slo16, _mm256_maddubs_epi16(tr[u], vl));
                    shi16 = _mm256_add_epi16(shi16, _mm256_maddubs_epi16(tr[u], vh));
                }
                let (lo0, lo1) = hsum_two_halves(_mm256_madd_epi16(slo16, ones16));
                let (hi0, hi1) = hsum_two_halves(_mm256_madd_epi16(shi16, ones16));
                let blo = *prep.sum128_lo.get_unchecked(bl);
                let bhi = *prep.sum128_hi.get_unchecked(bl);
                let g0 = (hi0.wrapping_sub(bhi) << 7).wrapping_add(lo0.wrapping_sub(blo));
                let g1 = (hi1.wrapping_sub(bhi) << 7).wrapping_add(lo1.wrapping_sub(blo));
                acc0 = acc0.wrapping_add(m0.wrapping_mul(i64::from(g0)));
                acc1 = acc1.wrapping_add(m1.wrapping_mul(i64::from(g1)));
            }
        }
        (acc0, acc1)
    }

    /// 4-column AVX-512 VNNI (`vpdpbusd`) kernel for `PTQ1_0` (`u8 in {0, 1, 2}` x `i8` -> `i32`).
    #[target_feature(enable = "avx512f,avx512bw,avx512vl,avx512vnni")]
    pub unsafe fn dot_ptq1_4col_prepared_avx512_vnni(
        raw_cols: [&[u8]; 4],
        scs: [&[f32]; 4],
        prep: &PreparedRowI16,
        kb: usize,
        mode: ScaleQuantMode,
        smax: [f32; 4],
        step: [f32; 4],
        inv: [f64; 4],
        q_max: u32,
    ) -> [i64; 4] {
        let c86 = _mm512_set1_epi8(86u8 as i8);
        let c171 = _mm512_set1_epi8(171u8 as i8);
        let ones = _mm512_set1_epi8(1);
        let xlo = prep.x_lo.as_ptr();
        let mut acc = [0i64; 4];

        #[target_feature(enable = "avx512f,avx512bw")]
        #[inline]
        unsafe fn to_u8_trits_512(d: __m512i, c86: __m512i, c171: __m512i, ones: __m512i) -> __m512i {
            let m1 = _mm512_cmpge_epu8_mask(d, c86);
            let m2 = _mm512_cmpge_epu8_mask(d, c171);
            let v1 = _mm512_maskz_mov_epi8(m1, ones);
            _mm512_mask_add_epi8(v1, m2, v1, ones)
        }

        #[target_feature(enable = "avx512f,avx512bw")]
        #[inline]
        unsafe fn mul3_u8_512(d: __m512i) -> __m512i {
            _mm512_add_epi8(d, _mm512_add_epi8(d, d))
        }

        #[target_feature(enable = "avx512f")]
        #[inline]
        unsafe fn hsum_4quads(v: __m512i) -> [i32; 4] {
            let mut out = [0i32; 4];
            let q0 = _mm512_castsi512_si128(v);
            let q1 = _mm512_extracti32x4_epi32::<1>(v);
            let q2 = _mm512_extracti32x4_epi32::<2>(v);
            let q3 = _mm512_extracti32x4_epi32::<3>(v);
            for (idx, qv) in [q0, q1, q2, q3].into_iter().enumerate() {
                let s2 = _mm_add_epi32(qv, _mm_unpackhi_epi64(qv, qv));
                let s1 = _mm_add_epi32(s2, _mm_shuffle_epi32::<0x55>(s2));
                out[idx] = _mm_cvtsi128_si32(s1);
            }
            out
        }

        let ptrs = [
            raw_cols[0].as_ptr(),
            raw_cols[1].as_ptr(),
            raw_cols[2].as_ptr(),
            raw_cols[3].as_ptr(),
        ];
        macro_rules! build_tail_512 {
            ($ptr:expr) => {{
                let b24 = *$ptr.add(24);
                let b25 = *$ptr.add(25);
                let v: u64 = u64::from(b24)
                    | (u64::from(b25) << 8)
                    | (u64::from(b24.wrapping_mul(3)) << 16)
                    | (u64::from(b25.wrapping_mul(3)) << 24)
                    | (u64::from(b24.wrapping_mul(9)) << 32)
                    | (u64::from(b25.wrapping_mul(9)) << 40)
                    | (u64::from(b24.wrapping_mul(27)) << 48)
                    | (u64::from(b25.wrapping_mul(27)) << 56);
                _mm_cvtsi64_si128(v as i64)
            }};
        }

        for bl in 0..kb {
            let mut m = [0i64; 4];
            let mut any = false;
            for c in 0..4 {
                let d = *scs[c].get_unchecked(bl);
                if d != 0.0 {
                    let qv = i64::from(quantize_group_fast(mode, d, smax[c], step[c], q_max, inv[c]));
                    m[c] = qv;
                    any |= qv != 0;
                }
            }
            if !any {
                continue;
            }
            let bp = [
                ptrs[0].add(bl * 28),
                ptrs[1].add(bl * 28),
                ptrs[2].add(bl * 28),
                ptrs[3].add(bl * 28),
            ];
            // Strip 0: 4 cols x 16 bytes packed into one __m512i
            let lo256 = _mm256_set_m128i(
                _mm_loadu_si128(bp[1] as *const __m128i),
                _mm_loadu_si128(bp[0] as *const __m128i),
            );
            let hi256 = _mm256_set_m128i(
                _mm_loadu_si128(bp[3] as *const __m128i),
                _mm_loadu_si128(bp[2] as *const __m128i),
            );
            let mut d = _mm512_inserti64x4::<1>(_mm512_castsi256_si512(lo256), hi256);
            let t0 = to_u8_trits_512(d, c86, c171, ones);
            d = mul3_u8_512(d);
            let t1 = to_u8_trits_512(d, c86, c171, ones);
            d = mul3_u8_512(d);
            let t2 = to_u8_trits_512(d, c86, c171, ones);
            d = mul3_u8_512(d);
            let t3 = to_u8_trits_512(d, c86, c171, ones);
            d = mul3_u8_512(d);
            let t4 = to_u8_trits_512(d, c86, c171, ones);

            // Strip 1: 4 cols x 8 bytes
            let mut p01_quads = [_mm_setzero_si128(); 4];
            for c in 0..4 {
                let s0 = _mm_loadl_epi64(bp[c].add(16) as *const __m128i);
                let s1 = _mm_add_epi8(s0, _mm_add_epi8(s0, s0));
                p01_quads[c] = _mm_unpacklo_epi64(s0, s1);
            }
            let d01 = _mm512_inserti64x4::<1>(
                _mm512_castsi256_si512(_mm256_set_m128i(p01_quads[1], p01_quads[0])),
                _mm256_set_m128i(p01_quads[3], p01_quads[2]),
            );
            let t5 = to_u8_trits_512(d01, c86, c171, ones);
            let d23 = mul3_u8_512(mul3_u8_512(d01));
            let t6 = to_u8_trits_512(d23, c86, c171, ones);
            let d34 = mul3_u8_512(d23);
            let mut last_quads = [_mm_setzero_si128(); 4];
            last_quads[0] = _mm_unpacklo_epi64(_mm_srli_si128::<8>(_mm512_castsi512_si128(d34)), build_tail_512!(bp[0]));
            last_quads[1] = _mm_unpacklo_epi64(_mm_srli_si128::<8>(_mm512_extracti32x4_epi32::<1>(d34)), build_tail_512!(bp[1]));
            last_quads[2] = _mm_unpacklo_epi64(_mm_srli_si128::<8>(_mm512_extracti32x4_epi32::<2>(d34)), build_tail_512!(bp[2]));
            last_quads[3] = _mm_unpacklo_epi64(_mm_srli_si128::<8>(_mm512_extracti32x4_epi32::<3>(d34)), build_tail_512!(bp[3]));
            let d_last = _mm512_inserti64x4::<1>(
                _mm512_castsi256_si512(_mm256_set_m128i(last_quads[1], last_quads[0])),
                _mm256_set_m128i(last_quads[3], last_quads[2]),
            );
            let t7 = to_u8_trits_512(d_last, c86, c171, ones);
            let tr = [t0, t1, t2, t3, t4, t5, t6, t7];

            let xbl = xlo.add(bl * 128);
            if prep.single_i8 {
                let mut s_acc = _mm512_setzero_si512();
                for u in 0..8 {
                    let xv = _mm512_broadcast_i32x4(_mm_loadu_si128(xbl.add(u * 16) as *const __m128i));
                    s_acc = _mm512_dpbusd_epi32(s_acc, tr[u], xv);
                }
                let sums = hsum_4quads(s_acc);
                let bias = *prep.sum128_lo.get_unchecked(bl);
                for c in 0..4 {
                    acc[c] = acc[c].wrapping_add(m[c].wrapping_mul(i64::from(sums[c].wrapping_sub(bias))));
                }
            } else {
                let xbh = prep.x_hi.as_ptr().add(bl * 128);
                let mut slo = _mm512_setzero_si512();
                let mut shi = _mm512_setzero_si512();
                for u in 0..8 {
                    let vl = _mm512_broadcast_i32x4(_mm_loadu_si128(xbl.add(u * 16) as *const __m128i));
                    let vh = _mm512_broadcast_i32x4(_mm_loadu_si128(xbh.add(u * 16) as *const __m128i));
                    slo = _mm512_dpbusd_epi32(slo, tr[u], vl);
                    shi = _mm512_dpbusd_epi32(shi, tr[u], vh);
                }
                let sum_lo = hsum_4quads(slo);
                let sum_hi = hsum_4quads(shi);
                let blo = *prep.sum128_lo.get_unchecked(bl);
                let bhi = *prep.sum128_hi.get_unchecked(bl);
                for c in 0..4 {
                    let g = (sum_hi[c].wrapping_sub(bhi) << 7).wrapping_add(sum_lo[c].wrapping_sub(blo));
                    acc[c] = acc[c].wrapping_add(m[c].wrapping_mul(i64::from(g)));
                }
            }
        }
        acc
    }

    /// Single-column AVX2 `PTQ1_0` multi-row kernel.
    #[target_feature(enable = "avx2")]
    pub unsafe fn dot_ptq1_col_rows_avx2(
        col_raw: &[u8],
        scales: &[f32],
        preps: &[PreparedRowI16],
        kb: usize,
        mode: ScaleQuantMode,
        s_max: f32,
        step: f32,
        q_max: u32,
        inv_mul: f64,
        acc_i64: &mut [i64],
    ) {
        let p = col_raw.as_ptr();
        let ones16 = _mm_set1_epi16(1);
        for bl in 0..kb {
            let d = *scales.get_unchecked(bl);
            if d == 0.0 {
                continue;
            }
            let m = i64::from(quantize_group_fast(mode, d, s_max, step, q_max, inv_mul));
            if m == 0 {
                continue;
            }
            let tr2 = unpack_ptq1_2blocks_u8_avx2(p.add(bl * 28), p.add(bl * 28));
            let k0 = bl * 128;
            for (r, acc) in acc_i64.iter_mut().enumerate() {
                let pr = &preps[r];
                let xbl = pr.x_lo.as_ptr().add(k0);
                if pr.single_i8 {
                    let mut s16 = _mm_setzero_si128();
                    for u in 0..8 {
                        let t_lo = _mm256_castsi256_si128(tr2[u]);
                        let xv = _mm_loadu_si128(xbl.add(u * 16) as *const __m128i);
                        s16 = _mm_add_epi16(s16, _mm_maddubs_epi16(t_lo, xv));
                    }
                    let s32 = _mm_madd_epi16(s16, ones16);
                    let s2 = _mm_add_epi32(s32, _mm_unpackhi_epi64(s32, s32));
                    let s1 = _mm_add_epi32(s2, _mm_shuffle_epi32::<0x55>(s2));
                    let gsum = _mm_cvtsi128_si32(s1).wrapping_sub(*pr.sum128_lo.get_unchecked(bl));
                    *acc = acc.wrapping_add(m.wrapping_mul(i64::from(gsum)));
                } else {
                    let xbh = pr.x_hi.as_ptr().add(k0);
                    let mut slo16 = _mm_setzero_si128();
                    let mut shi16 = _mm_setzero_si128();
                    for u in 0..8 {
                        let t_lo = _mm256_castsi256_si128(tr2[u]);
                        let vl = _mm_loadu_si128(xbl.add(u * 16) as *const __m128i);
                        let vh = _mm_loadu_si128(xbh.add(u * 16) as *const __m128i);
                        slo16 = _mm_add_epi16(slo16, _mm_maddubs_epi16(t_lo, vl));
                        shi16 = _mm_add_epi16(shi16, _mm_maddubs_epi16(t_lo, vh));
                    }
                    let rlo = _mm_madd_epi16(slo16, ones16);
                    let rhi = _mm_madd_epi16(shi16, ones16);
                    let rlo = _mm_add_epi32(rlo, _mm_unpackhi_epi64(rlo, rlo));
                    let rhi = _mm_add_epi32(rhi, _mm_unpackhi_epi64(rhi, rhi));
                    let lo = _mm_cvtsi128_si32(_mm_add_epi32(rlo, _mm_shuffle_epi32::<0x55>(rlo)))
                        .wrapping_sub(*pr.sum128_lo.get_unchecked(bl));
                    let hi = _mm_cvtsi128_si32(_mm_add_epi32(rhi, _mm_shuffle_epi32::<0x55>(rhi)))
                        .wrapping_sub(*pr.sum128_hi.get_unchecked(bl));
                    let gsum = (hi << 7).wrapping_add(lo);
                    *acc = acc.wrapping_add(m.wrapping_mul(i64::from(gsum)));
                }
            }
        }
    }

    /// `Q4_0` `ColMaxNorm7` using AVX-512 VNNI (`vpshufb` nibble-LUT + `vpdpbusd`).
    #[target_feature(enable = "avx512f,avx512bw,avx512vl,avx512vnni")]
    pub unsafe fn dot_q4_0_col_maxnorm7_avx512_vnni(
        col_raw: &[u8],
        scales: &[f32],
        prep: &PreparedRowI16,
        kb: usize,
        w_max: f32,
        inv_mul: f64,
    ) -> i64 {
        let raw_ptr = col_raw.as_ptr();
        let xlo = prep.x_lo.as_ptr();
        let mask_0f = _mm_set1_epi8(0x0F);
        let bias128 = _mm256_set1_epi8(-128i8);
        let mut total = 0i64;
        if prep.single_i8 {
            for bl in 0..kb {
                let d = *scales.get_unchecked(bl);
                if d == 0.0 {
                    continue;
                }
                let lut_arr = build_q4_0_block_lut_i8(d, w_max, inv_mul);
                let lut = _mm_loadu_si128(lut_arr.as_ptr() as *const __m128i);
                let qs = _mm_loadu_si128(raw_ptr.add(bl * Q4_0_BLOCK_BYTES + 2) as *const __m128i);
                let w0 = _mm_shuffle_epi8(lut, _mm_and_si128(qs, mask_0f));
                let w1 = _mm_shuffle_epi8(lut, _mm_and_si128(_mm_srli_epi16::<4>(qs), mask_0f));
                let w_u8 = _mm256_xor_si256(_mm256_set_m128i(w1, w0), bias128);
                let xv = _mm256_loadu_si256(xlo.add(bl * 32) as *const __m256i);
                let dot = _mm256_dpbusd_epi32(_mm256_setzero_si256(), w_u8, xv);
                let s = hsum_epi32_avx2(dot)
                    .wrapping_sub((*prep.sum32_lo.get_unchecked(bl)).wrapping_mul(128));
                total = total.wrapping_add(i64::from(s));
            }
        } else {
            let xhi = prep.x_hi.as_ptr();
            for bl in 0..kb {
                let d = *scales.get_unchecked(bl);
                if d == 0.0 {
                    continue;
                }
                let lut_arr = build_q4_0_block_lut_i8(d, w_max, inv_mul);
                let lut = _mm_loadu_si128(lut_arr.as_ptr() as *const __m128i);
                let qs = _mm_loadu_si128(raw_ptr.add(bl * Q4_0_BLOCK_BYTES + 2) as *const __m128i);
                let w0 = _mm_shuffle_epi8(lut, _mm_and_si128(qs, mask_0f));
                let w1 = _mm_shuffle_epi8(lut, _mm_and_si128(_mm_srli_epi16::<4>(qs), mask_0f));
                let w_u8 = _mm256_xor_si256(_mm256_set_m128i(w1, w0), bias128);
                let vl = _mm256_loadu_si256(xlo.add(bl * 32) as *const __m256i);
                let vh = _mm256_loadu_si256(xhi.add(bl * 32) as *const __m256i);
                let dlo = hsum_epi32_avx2(_mm256_dpbusd_epi32(_mm256_setzero_si256(), w_u8, vl))
                    .wrapping_sub((*prep.sum32_lo.get_unchecked(bl)).wrapping_mul(128));
                let dhi = hsum_epi32_avx2(_mm256_dpbusd_epi32(_mm256_setzero_si256(), w_u8, vh))
                    .wrapping_sub((*prep.sum32_hi.get_unchecked(bl)).wrapping_mul(128));
                total = total.wrapping_add((i64::from(dhi) << 7).wrapping_add(i64::from(dlo)));
            }
        }
        total
    }

    /// `Q4_0` `ColMaxNorm7` using AVX2 `vpshufb` nibble-LUT + `vpmaddwd` (zero saturation for all `i16` `x`!).
    #[target_feature(enable = "avx2")]
    pub unsafe fn dot_q4_0_col_maxnorm7_avx2(
        col_raw: &[u8],
        scales: &[f32],
        x: &[i16],
        kb: usize,
        w_max: f32,
        inv_mul: f64,
    ) -> i64 {
        let raw_ptr = col_raw.as_ptr();
        let x_ptr = x.as_ptr();
        let mask_0f = _mm_set1_epi8(0x0F);
        let mut acc32 = _mm256_setzero_si256();
        let mut total = 0i64;
        for bl in 0..kb {
            let d = *scales.get_unchecked(bl);
            if d == 0.0 {
                continue;
            }
            let lut_arr = build_q4_0_block_lut_i8(d, w_max, inv_mul);
            let lut = _mm_loadu_si128(lut_arr.as_ptr() as *const __m128i);
            let qs = _mm_loadu_si128(raw_ptr.add(bl * Q4_0_BLOCK_BYTES + 2) as *const __m128i);
            let w0 = _mm256_cvtepi8_epi16(_mm_shuffle_epi8(lut, _mm_and_si128(qs, mask_0f)));
            let w1 = _mm256_cvtepi8_epi16(_mm_shuffle_epi8(
                lut,
                _mm_and_si128(_mm_srli_epi16::<4>(qs), mask_0f),
            ));
            let xp = x_ptr.add(bl * 32);
            acc32 = _mm256_add_epi32(acc32, _mm256_madd_epi16(w0, _mm256_loadu_si256(xp as *const __m256i)));
            acc32 = _mm256_add_epi32(
                acc32,
                _mm256_madd_epi16(w1, _mm256_loadu_si256(xp.add(16) as *const __m256i)),
            );
            if (bl & 63) == 63 {
                total = total.wrapping_add(i64::from(hsum_epi32_avx2(acc32)));
                acc32 = _mm256_setzero_si256();
            }
        }
        total.wrapping_add(i64::from(hsum_epi32_avx2(acc32)))
    }

    #[target_feature(enable = "avx2")]
    pub unsafe fn dot_q4_0_col_maxnorm7_rows_avx2(
        col_raw: &[u8],
        scales: &[f32],
        x: &[i16],
        k: usize,
        kb: usize,
        w_max: f32,
        inv_mul: f64,
        acc_i64: &mut [i64],
    ) {
        let raw_ptr = col_raw.as_ptr();
        let x_ptr = x.as_ptr();
        let mask_0f = _mm_set1_epi8(0x0F);
        for bl in 0..kb {
            let d = *scales.get_unchecked(bl);
            if d == 0.0 {
                continue;
            }
            let lut_arr = build_q4_0_block_lut_i8(d, w_max, inv_mul);
            let lut = _mm_loadu_si128(lut_arr.as_ptr() as *const __m128i);
            let qs = _mm_loadu_si128(raw_ptr.add(bl * Q4_0_BLOCK_BYTES + 2) as *const __m128i);
            let w0 = _mm256_cvtepi8_epi16(_mm_shuffle_epi8(lut, _mm_and_si128(qs, mask_0f)));
            let w1 = _mm256_cvtepi8_epi16(_mm_shuffle_epi8(
                lut,
                _mm_and_si128(_mm_srli_epi16::<4>(qs), mask_0f),
            ));
            let k0 = bl * 32;
            for (r, acc) in acc_i64.iter_mut().enumerate() {
                let xp = x_ptr.add(r * k + k0);
                let s = _mm256_add_epi32(
                    _mm256_madd_epi16(w0, _mm256_loadu_si256(xp as *const __m256i)),
                    _mm256_madd_epi16(w1, _mm256_loadu_si256(xp.add(16) as *const __m256i)),
                );
                *acc = acc.wrapping_add(i64::from(hsum_epi32_avx2(s)));
            }
        }
    }

    #[target_feature(enable = "avx2,fma")]
    #[inline]
    unsafe fn dot_trit_u8_f32_avx2_fma(tr: &[__m256i; 8], x_ptr: *const f32, hi_half: bool) -> f32 {
        let ones = _mm_set1_epi8(1);
        let mut acc0 = _mm256_setzero_ps();
        let mut acc1 = _mm256_setzero_ps();
        for i in 0..8 {
            let t_u8 = if hi_half {
                _mm256_extracti128_si256::<1>(tr[i])
            } else {
                _mm256_castsi256_si128(tr[i])
            };
            let t_s8 = _mm_sub_epi8(t_u8, ones);
            let lo = _mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(t_s8));
            let hi = _mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(_mm_srli_si128::<8>(t_s8)));
            acc0 = _mm256_fmadd_ps(lo, _mm256_loadu_ps(x_ptr.add(i * 16)), acc0);
            acc1 = _mm256_fmadd_ps(hi, _mm256_loadu_ps(x_ptr.add(i * 16 + 8)), acc1);
        }
        hsum_ps_avx2(_mm256_add_ps(acc0, acc1))
    }

    #[target_feature(enable = "avx2,fma")]
    pub unsafe fn dot_ptq1_2col_f32_1row_avx2_fma(
        col0_raw: &[u8],
        col1_raw: &[u8],
        x: &[f32],
        kb: usize,
    ) -> (f32, f32) {
        let p0 = col0_raw.as_ptr();
        let p1 = col1_raw.as_ptr();
        let x_ptr = x.as_ptr();
        let mut acc0 = 0f32;
        let mut acc1 = 0f32;
        for bl in 0..kb {
            let b0 = p0.add(bl * 28);
            let b1 = p1.add(bl * 28);
            let d0 = f16_to_f32_fast(u16::from_le_bytes([*b0.add(26), *b0.add(27)]));
            let d1 = f16_to_f32_fast(u16::from_le_bytes([*b1.add(26), *b1.add(27)]));
            if d0 == 0.0 && d1 == 0.0 {
                continue;
            }
            let tr = unpack_ptq1_2blocks_u8_avx2(b0, b1);
            let xp = x_ptr.add(bl * 128);
            if d0 != 0.0 {
                acc0 += d0 * dot_trit_u8_f32_avx2_fma(&tr, xp, false);
            }
            if d1 != 0.0 {
                acc1 += d1 * dot_trit_u8_f32_avx2_fma(&tr, xp, true);
            }
        }
        (acc0, acc1)
    }

    #[target_feature(enable = "avx2,fma")]
    pub unsafe fn dot_ptq1_col_f32_rows_avx2_fma(
        col_raw: &[u8],
        x: &[f32],
        k: usize,
        kb: usize,
        col_out: &mut [f32],
    ) {
        let p = col_raw.as_ptr();
        let x_ptr = x.as_ptr();
        for bl in 0..kb {
            let b = p.add(bl * 28);
            let d = f16_to_f32_fast(u16::from_le_bytes([*b.add(26), *b.add(27)]));
            if d == 0.0 {
                continue;
            }
            let tr = unpack_ptq1_2blocks_u8_avx2(b, b);
            let k0 = bl * 128;
            for (r, acc) in col_out.iter_mut().enumerate() {
                *acc += d * dot_trit_u8_f32_avx2_fma(&tr, x_ptr.add(r * k + k0), false);
            }
        }
    }

    #[target_feature(enable = "avx2,fma")]
    pub unsafe fn dot_q4_0_col_f32_1row_avx2_fma(col_raw: &[u8], x: &[f32], kb: usize) -> f32 {
        let raw_ptr = col_raw.as_ptr();
        let x_ptr = x.as_ptr();
        let mask_0f = _mm_set1_epi8(0x0F);
        let eight = _mm_set1_epi8(8);
        let mut acc = 0f32;
        for bl in 0..kb {
            let blk = raw_ptr.add(bl * Q4_0_BLOCK_BYTES);
            let d = f16_to_f32_fast(u16::from_le_bytes([*blk, *blk.add(1)]));
            if d == 0.0 {
                continue;
            }
            let qs = _mm_loadu_si128(blk.add(2) as *const __m128i);
            let q0 = _mm_sub_epi8(_mm_and_si128(qs, mask_0f), eight);
            let q1 = _mm_sub_epi8(_mm_and_si128(_mm_srli_epi16::<4>(qs), mask_0f), eight);
            let xp = x_ptr.add(bl * 32);
            let mut a0 = _mm256_mul_ps(_mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(q0)), _mm256_loadu_ps(xp));
            let mut a1 = _mm256_mul_ps(
                _mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(_mm_srli_si128::<8>(q0))),
                _mm256_loadu_ps(xp.add(8)),
            );
            a0 = _mm256_fmadd_ps(
                _mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(q1)),
                _mm256_loadu_ps(xp.add(16)),
                a0,
            );
            a1 = _mm256_fmadd_ps(
                _mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(_mm_srli_si128::<8>(q1))),
                _mm256_loadu_ps(xp.add(24)),
                a1,
            );
            acc += d * hsum_ps_avx2(_mm256_add_ps(a0, a1));
        }
        acc
    }

    #[target_feature(enable = "avx2,fma")]
    pub unsafe fn dot_q4_0_col_f32_rows_avx2_fma(
        col_raw: &[u8],
        x: &[f32],
        k: usize,
        kb: usize,
        col_out: &mut [f32],
    ) {
        let raw_ptr = col_raw.as_ptr();
        let x_ptr = x.as_ptr();
        let mask_0f = _mm_set1_epi8(0x0F);
        let eight = _mm_set1_epi8(8);
        for bl in 0..kb {
            let blk = raw_ptr.add(bl * Q4_0_BLOCK_BYTES);
            let d = f16_to_f32_fast(u16::from_le_bytes([*blk, *blk.add(1)]));
            if d == 0.0 {
                continue;
            }
            let qs = _mm_loadu_si128(blk.add(2) as *const __m128i);
            let q0 = _mm_sub_epi8(_mm_and_si128(qs, mask_0f), eight);
            let q1 = _mm_sub_epi8(_mm_and_si128(_mm_srli_epi16::<4>(qs), mask_0f), eight);
            let f0 = _mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(q0));
            let f1 = _mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(_mm_srli_si128::<8>(q0)));
            let f2 = _mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(q1));
            let f3 = _mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(_mm_srli_si128::<8>(q1)));
            let k0 = bl * 32;
            for (r, acc) in col_out.iter_mut().enumerate() {
                let xp = x_ptr.add(r * k + k0);
                let mut a0 = _mm256_mul_ps(f0, _mm256_loadu_ps(xp));
                let mut a1 = _mm256_mul_ps(f1, _mm256_loadu_ps(xp.add(8)));
                a0 = _mm256_fmadd_ps(f2, _mm256_loadu_ps(xp.add(16)), a0);
                a1 = _mm256_fmadd_ps(f3, _mm256_loadu_ps(xp.add(24)), a1);
                *acc += d * hsum_ps_avx2(_mm256_add_ps(a0, a1));
            }
        }
    }
}

// =================================================================================================
// Tile Evaluation Drivers (Shared by Full-Logits, Fused Argmax, and Fused Top-K!)
// =================================================================================================

#[inline]
fn inv_mul_for_column(mode: ScaleQuantMode, s_max: f32, step: f32, q_max: u32) -> f64 {
    if s_max <= 0.0 || step <= 0.0 {
        return 0.0;
    }
    match mode {
        ScaleQuantMode::ColMaxNorm7 | ScaleQuantMode::ColMaxNorm8 => {
            f64::from(q_max) / f64::from(s_max)
        }
        ScaleQuantMode::ColSharedExp(_) => 1.0 / f64::from(step),
    }
}

/// Evaluate one contiguous tile of output columns `col0..col0 + dst.len()` (`rows == 1`, `ColQuant`).
#[allow(clippy::too_many_arguments)]
fn eval_col_quant_1row_tile(
    weight: &BonsaiPtq1Weight,
    qa_data: &[i16],
    prep: &PreparedRowI16,
    act_scale0: f64,
    mode: ScaleQuantMode,
    col0: usize,
    dst: &mut [f32],
    scales_scratch: &mut [f32],
) -> Result<(), InferenceError> {
    let raw = &weight.raw_blocks;
    #[allow(unused_variables)]
    let count = dst.len();
    if weight.quant == BonsaiWeightQuant::Q4_0 {
        let kb = weight.k / Q4_0_BLOCK_ELEMS;
        let row_stride = kb * Q4_0_BLOCK_BYTES;
        #[cfg(target_arch = "aarch64")]
        let use_dotprod = std::arch::is_aarch64_feature_detected!("dotprod");
        #[cfg(target_arch = "x86_64")]
        let use_avx512_vnni = std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512bw")
            && std::arch::is_x86_feature_detected!("avx512vl")
            && std::arch::is_x86_feature_detected!("avx512vnni");
        #[cfg(target_arch = "x86_64")]
        let use_avx2 = std::arch::is_x86_feature_detected!("avx2");

        for (local_i, out_slot) in dst.iter_mut().enumerate() {
            let col = col0 + local_i;
            let col_raw = &raw[col * row_stride..(col + 1) * row_stride];
            let scales = &mut scales_scratch[..kb];
            let w_max = q4_0_column_wmax_and_scales(col_raw, kb, col, scales)?;
            if w_max == 0.0 {
                *out_slot = 0.0;
                continue;
            }
            let (step, q_max) = mode.column_step(w_max)?;
            let inv_mul = inv_mul_for_column(mode, w_max, step, q_max);
            let acc_i64: i64 = if mode == ScaleQuantMode::ColMaxNorm7 {
                #[cfg(target_arch = "aarch64")]
                {
                    if use_dotprod {
                        // SAFETY: runtime dotprod verified; dims validated.
                        unsafe {
                            aarch64_kernels::dot_q4_0_col_maxnorm7_dotprod(
                                col_raw, scales, prep, kb, w_max, inv_mul,
                            )
                        }
                    } else {
                        dot_q4_0_col_i16_1row_scalar(
                            col_raw, scales, qa_data, kb, mode, w_max, step, q_max, inv_mul,
                        )
                    }
                }
                #[cfg(target_arch = "x86_64")]
                {
                    if use_avx512_vnni {
                        // SAFETY: runtime AVX-512 VNNI verified; dims validated.
                        unsafe {
                            x86_kernels::dot_q4_0_col_maxnorm7_avx512_vnni(
                                col_raw, scales, prep, kb, w_max, inv_mul,
                            )
                        }
                    } else if use_avx2 {
                        // SAFETY: runtime AVX2 verified; dims validated.
                        unsafe {
                            x86_kernels::dot_q4_0_col_maxnorm7_avx2(
                                col_raw, scales, qa_data, kb, w_max, inv_mul,
                            )
                        }
                    } else {
                        dot_q4_0_col_i16_1row_scalar(
                            col_raw, scales, qa_data, kb, mode, w_max, step, q_max, inv_mul,
                        )
                    }
                }
                #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
                {
                    dot_q4_0_col_i16_1row_scalar(
                        col_raw, scales, qa_data, kb, mode, w_max, step, q_max, inv_mul,
                    )
                }
            } else {
                dot_q4_0_col_i16_1row_scalar(
                    col_raw, scales, qa_data, kb, mode, w_max, step, q_max, inv_mul,
                )
            };
            *out_slot = (acc_i64 as f64 * act_scale0 * f64::from(step)) as f32;
        }
        return Ok(());
    }

    // PTQ1_0 fast path
    let kb = weight.k / 128;
    let row_stride = kb * 28;
    let extract_scales = |col_raw: &[u8], dst_sc: &mut [f32]| -> f32 {
        let mut s_max = 0f32;
        for (bl, blk) in col_raw.chunks_exact(28).enumerate() {
            let d = f16_to_f32_fast(u16::from_le_bytes([blk[26], blk[27]]));
            dst_sc[bl] = d;
            if d > s_max {
                s_max = d;
            }
        }
        s_max
    };

    #[cfg(target_arch = "x86_64")]
    {
        let use_avx512_vnni = std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512bw")
            && std::arch::is_x86_feature_detected!("avx512vl")
            && std::arch::is_x86_feature_detected!("avx512vnni");
        let use_avx2 = std::arch::is_x86_feature_detected!("avx2");
        let mut i = 0usize;
        if use_avx512_vnni {
            while i + 4 <= count {
                let c0 = col0 + i;
                let raws = [
                    &raw[c0 * row_stride..(c0 + 1) * row_stride],
                    &raw[(c0 + 1) * row_stride..(c0 + 2) * row_stride],
                    &raw[(c0 + 2) * row_stride..(c0 + 3) * row_stride],
                    &raw[(c0 + 3) * row_stride..(c0 + 4) * row_stride],
                ];
                let (s0, rest) = scales_scratch.split_at_mut(kb);
                let (s1, rest) = rest.split_at_mut(kb);
                let (s2, rest) = rest.split_at_mut(kb);
                let s3 = &mut rest[..kb];
                let smax = [
                    extract_scales(raws[0], s0),
                    extract_scales(raws[1], s1),
                    extract_scales(raws[2], s2),
                    extract_scales(raws[3], s3),
                ];
                let q_max = mode.q_max()?;
                let mut steps = [0f32; 4];
                let mut invs = [0f64; 4];
                for c in 0..4 {
                    if smax[c] > 0.0 {
                        let (st, _) = mode.column_step(smax[c])?;
                        steps[c] = st;
                        invs[c] = inv_mul_for_column(mode, smax[c], st, q_max);
                    }
                }
                // SAFETY: runtime AVX-512 VNNI verified.
                let accs = unsafe {
                    x86_kernels::dot_ptq1_4col_prepared_avx512_vnni(
                        raws,
                        [&*s0, &*s1, &*s2, &*s3],
                        prep,
                        kb,
                        mode,
                        smax,
                        steps,
                        invs,
                        q_max,
                    )
                };
                for c in 0..4 {
                    dst[i + c] = if smax[c] == 0.0 {
                        0.0
                    } else {
                        (accs[c] as f64 * act_scale0 * f64::from(steps[c])) as f32
                    };
                }
                i += 4;
            }
        }
        if use_avx2 {
            while i + 2 <= count {
                let c0 = col0 + i;
                let r0 = &raw[c0 * row_stride..(c0 + 1) * row_stride];
                let r1 = &raw[(c0 + 1) * row_stride..(c0 + 2) * row_stride];
                let (s0, rest) = scales_scratch.split_at_mut(kb);
                let s1 = &mut rest[..kb];
                let sm0 = extract_scales(r0, s0);
                let sm1 = extract_scales(r1, s1);
                let q_max = mode.q_max()?;
                let (st0, inv0) = if sm0 > 0.0 {
                    let (st, _) = mode.column_step(sm0)?;
                    (st, inv_mul_for_column(mode, sm0, st, q_max))
                } else {
                    (0.0, 0.0)
                };
                let (st1, inv1) = if sm1 > 0.0 {
                    let (st, _) = mode.column_step(sm1)?;
                    (st, inv_mul_for_column(mode, sm1, st, q_max))
                } else {
                    (0.0, 0.0)
                };
                // SAFETY: runtime AVX2 verified.
                let (a0, a1) = unsafe {
                    x86_kernels::dot_ptq1_2col_prepared_avx2(
                        r0, r1, s0, s1, prep, kb, mode, sm0, st0, inv0, sm1, st1, inv1, q_max,
                    )
                };
                dst[i] = if sm0 == 0.0 { 0.0 } else { (a0 as f64 * act_scale0 * f64::from(st0)) as f32 };
                dst[i + 1] = if sm1 == 0.0 { 0.0 } else { (a1 as f64 * act_scale0 * f64::from(st1)) as f32 };
                i += 2;
            }
        }
        while i < count {
            let col = col0 + i;
            let col_raw = &raw[col * row_stride..(col + 1) * row_stride];
            let s0 = &mut scales_scratch[..kb];
            let s_max = extract_scales(col_raw, s0);
            if s_max == 0.0 {
                dst[i] = 0.0;
                i += 1;
                continue;
            }
            let (step, q_max) = mode.column_step(s_max)?;
            let inv_mul = inv_mul_for_column(mode, s_max, step, q_max);
            let acc_i64 = if use_avx2 {
                // SAFETY: runtime AVX2 verified.
                unsafe {
                    x86_kernels::dot_ptq1_2col_prepared_avx2(
                        col_raw, col_raw, s0, s0, prep, kb, mode, s_max, step, inv_mul, 0.0, 0.0,
                        0.0, q_max,
                    )
                    .0
                }
            } else {
                dot_ptq1_col_i16_1row_scalar(
                    col_raw, s0, qa_data, kb, mode, s_max, step, q_max, inv_mul,
                )
            };
            dst[i] = (acc_i64 as f64 * act_scale0 * f64::from(step)) as f32;
            i += 1;
        }
        return Ok(());
    }

    #[cfg(target_arch = "aarch64")]
    {
        let use_dotprod = std::arch::is_aarch64_feature_detected!("dotprod");
        let mut i = 0usize;
        if use_dotprod {
            while i + 2 <= count {
                let c0 = col0 + i;
                let r0 = &raw[c0 * row_stride..(c0 + 1) * row_stride];
                let r1 = &raw[(c0 + 1) * row_stride..(c0 + 2) * row_stride];
                let (s0, rest) = scales_scratch.split_at_mut(kb);
                let s1 = &mut rest[..kb];
                let sm0 = extract_scales(r0, s0);
                let sm1 = extract_scales(r1, s1);
                let q_max = mode.q_max()?;
                let (st0, inv0) = if sm0 > 0.0 {
                    let (st, _) = mode.column_step(sm0)?;
                    (st, inv_mul_for_column(mode, sm0, st, q_max))
                } else {
                    (0.0, 0.0)
                };
                let (st1, inv1) = if sm1 > 0.0 {
                    let (st, _) = mode.column_step(sm1)?;
                    (st, inv_mul_for_column(mode, sm1, st, q_max))
                } else {
                    (0.0, 0.0)
                };
                // SAFETY: runtime dotprod verified.
                let (a0, a1) = unsafe {
                    aarch64_kernels::dot_ptq1_2col_prepared_dotprod(
                        r0, r1, s0, s1, prep, kb, mode, sm0, st0, inv0, sm1, st1, inv1, q_max,
                    )
                };
                dst[i] = if sm0 == 0.0 { 0.0 } else { (a0 as f64 * act_scale0 * f64::from(st0)) as f32 };
                dst[i + 1] = if sm1 == 0.0 { 0.0 } else { (a1 as f64 * act_scale0 * f64::from(st1)) as f32 };
                i += 2;
            }
        }
        while i < count {
            let col = col0 + i;
            let col_raw = &raw[col * row_stride..(col + 1) * row_stride];
            let s0 = &mut scales_scratch[..kb];
            let s_max = extract_scales(col_raw, s0);
            if s_max == 0.0 {
                dst[i] = 0.0;
                i += 1;
                continue;
            }
            let (step, q_max) = mode.column_step(s_max)?;
            let inv_mul = inv_mul_for_column(mode, s_max, step, q_max);
            let acc_i64 = if use_dotprod {
                // SAFETY: runtime dotprod verified.
                unsafe {
                    aarch64_kernels::dot_ptq1_col_prepared_dotprod(
                        col_raw, s0, prep, kb, mode, s_max, step, q_max, inv_mul,
                    )
                }
            } else {
                // SAFETY: AArch64 base ISA guarantees Advanced SIMD.
                unsafe {
                    aarch64_kernels::dot_ptq1_col_i16_1row_asimd(
                        col_raw, s0, qa_data, kb, mode, s_max, step, q_max, inv_mul,
                    )
                }
            };
            dst[i] = (acc_i64 as f64 * act_scale0 * f64::from(step)) as f32;
            i += 1;
        }
        return Ok(());
    }

    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    {
        for (i, out_slot) in dst.iter_mut().enumerate() {
            let col = col0 + i;
            let col_raw = &raw[col * row_stride..(col + 1) * row_stride];
            let s0 = &mut scales_scratch[..kb];
            let s_max = extract_scales(col_raw, s0);
            if s_max == 0.0 {
                *out_slot = 0.0;
                continue;
            }
            let (step, q_max) = mode.column_step(s_max)?;
            let inv_mul = inv_mul_for_column(mode, s_max, step, q_max);
            let acc_i64 = dot_ptq1_col_i16_1row_scalar(
                col_raw, s0, qa_data, kb, mode, s_max, step, q_max, inv_mul,
            );
            *out_slot = (acc_i64 as f64 * act_scale0 * f64::from(step)) as f32;
        }
        Ok(())
    }
}

/// Evaluate one contiguous tile of output columns `col0..col0 + dst.len()` (`rows == 1`, FP32).
fn eval_fp32_1row_tile(weight: &BonsaiPtq1Weight, x: &[f32], col0: usize, dst: &mut [f32]) {
    let raw = &weight.raw_blocks;
    #[allow(unused_variables)]
    let count = dst.len();
    if weight.quant == BonsaiWeightQuant::Q4_0 {
        let kb = weight.k / Q4_0_BLOCK_ELEMS;
        let row_stride = kb * Q4_0_BLOCK_BYTES;
        #[cfg(target_arch = "x86_64")]
        let use_avx2_fma = std::arch::is_x86_feature_detected!("avx2")
            && std::arch::is_x86_feature_detected!("fma");
        for (i, out_slot) in dst.iter_mut().enumerate() {
            let col = col0 + i;
            let col_raw = &raw[col * row_stride..(col + 1) * row_stride];
            #[cfg(target_arch = "aarch64")]
            {
                // SAFETY: AArch64 base ISA guarantees Advanced SIMD.
                *out_slot = unsafe { aarch64_kernels::dot_q4_0_col_f32_1row_asimd(col_raw, x, kb) };
                continue;
            }
            #[cfg(target_arch = "x86_64")]
            if use_avx2_fma {
                // SAFETY: runtime AVX2+FMA verified.
                *out_slot = unsafe { x86_kernels::dot_q4_0_col_f32_1row_avx2_fma(col_raw, x, kb) };
                continue;
            }
            #[allow(unreachable_code)]
            {
                *out_slot = dot_q4_0_col_f32_1row_scalar(col_raw, x, kb);
            }
        }
        return;
    }

    let kb = weight.k / 128;
    let row_stride = kb * 28;
    #[cfg(target_arch = "x86_64")]
    {
        let use_avx2_fma = std::arch::is_x86_feature_detected!("avx2")
            && std::arch::is_x86_feature_detected!("fma");
        let mut i = 0usize;
        if use_avx2_fma {
            while i + 2 <= count {
                let c0 = col0 + i;
                let r0 = &raw[c0 * row_stride..(c0 + 1) * row_stride];
                let r1 = &raw[(c0 + 1) * row_stride..(c0 + 2) * row_stride];
                // SAFETY: runtime AVX2+FMA verified.
                let (v0, v1) = unsafe { x86_kernels::dot_ptq1_2col_f32_1row_avx2_fma(r0, r1, x, kb) };
                dst[i] = v0;
                dst[i + 1] = v1;
                i += 2;
            }
            if i < count {
                let c0 = col0 + i;
                let r0 = &raw[c0 * row_stride..(c0 + 1) * row_stride];
                // SAFETY: runtime AVX2+FMA verified.
                dst[i] = unsafe { x86_kernels::dot_ptq1_2col_f32_1row_avx2_fma(r0, r0, x, kb).0 };
            }
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        for (i, out_slot) in dst.iter_mut().enumerate() {
            let col = col0 + i;
            let col_raw = &raw[col * row_stride..(col + 1) * row_stride];
            // SAFETY: AArch64 base ISA guarantees Advanced SIMD.
            *out_slot = unsafe { aarch64_kernels::dot_ptq1_col_f32_1row_asimd(col_raw, x, kb) };
        }
        return;
    }
    #[allow(unreachable_code)]
    for (i, out_slot) in dst.iter_mut().enumerate() {
        let col = col0 + i;
        let col_raw = &raw[col * row_stride..(col + 1) * row_stride];
        *out_slot = dot_ptq1_col_f32_1row_scalar(col_raw, x, kb);
    }
}

/// Transpose column-major `n x rows` into row-major `rows x n`.
fn columns_to_rows(col_major: Vec<f32>, rows: usize, n: usize) -> Vec<f32> {
    if rows == 1 {
        return col_major;
    }
    let mut out = vec![0f32; rows * n];
    for (col, vals) in col_major.chunks_exact(rows).enumerate() {
        for (r, &v) in vals.iter().enumerate() {
            out[r * n + col] = v;
        }
    }
    out
}

// =================================================================================================
// Public Projection + Fused Greedy Argmax & Top-K Entry Points
// =================================================================================================

/// Cache-tiled, multi-threaded SIMD FP32 matmul `Y = X * W^T` (`rows x n`) for `PTQ1_0` and `Q4_0`
/// without materializing an FP32 weight matrix.
pub fn apply_fp32_rows_fast(
    weight: &BonsaiPtq1Weight,
    x: &[f32],
    rows: usize,
) -> Result<Vec<f32>, InferenceError> {
    if x.len() != rows * weight.k {
        return Err(lm_err(format!(
            "{}: input len {} != {}*{}",
            weight.name,
            x.len(),
            rows,
            weight.k
        )));
    }
    if rows == 0 {
        return Ok(Vec::new());
    }
    if rows == 1 {
        let mut out = vec![0f32; weight.n];
        out.par_chunks_mut(COL_TILE).enumerate().for_each(|(ti, chunk)| {
            eval_fp32_1row_tile(weight, x, ti * COL_TILE, chunk);
        });
        return Ok(out);
    }

    let raw = &weight.raw_blocks;
    let k = weight.k;
    let mut col_major = vec![0f32; weight.n * rows];
    if weight.quant == BonsaiWeightQuant::Q4_0 {
        let kb = k / Q4_0_BLOCK_ELEMS;
        let row_stride = kb * Q4_0_BLOCK_BYTES;
        #[cfg(target_arch = "x86_64")]
        let use_avx2_fma = std::arch::is_x86_feature_detected!("avx2")
            && std::arch::is_x86_feature_detected!("fma");
        col_major.par_chunks_mut(rows).enumerate().for_each(|(col, col_out)| {
            let col_raw = &raw[col * row_stride..(col + 1) * row_stride];
            #[cfg(target_arch = "aarch64")]
            {
                // SAFETY: AArch64 base ISA guarantees Advanced SIMD.
                unsafe { aarch64_kernels::dot_q4_0_col_f32_rows_asimd(col_raw, x, k, kb, col_out) };
                return;
            }
            #[cfg(target_arch = "x86_64")]
            if use_avx2_fma {
                // SAFETY: runtime AVX2+FMA verified.
                unsafe { x86_kernels::dot_q4_0_col_f32_rows_avx2_fma(col_raw, x, k, kb, col_out) };
                return;
            }
            #[allow(unreachable_code)]
            dot_q4_0_col_f32_rows_scalar(col_raw, x, k, kb, col_out);
        });
    } else {
        let kb = k / 128;
        let row_stride = kb * 28;
        #[cfg(target_arch = "x86_64")]
        let use_avx2_fma = std::arch::is_x86_feature_detected!("avx2")
            && std::arch::is_x86_feature_detected!("fma");
        col_major.par_chunks_mut(rows).enumerate().for_each(|(col, col_out)| {
            let col_raw = &raw[col * row_stride..(col + 1) * row_stride];
            #[cfg(target_arch = "aarch64")]
            {
                // SAFETY: AArch64 base ISA guarantees Advanced SIMD.
                unsafe { aarch64_kernels::dot_ptq1_col_f32_rows_asimd(col_raw, x, k, kb, col_out) };
                return;
            }
            #[cfg(target_arch = "x86_64")]
            if use_avx2_fma {
                // SAFETY: runtime AVX2+FMA verified.
                unsafe { x86_kernels::dot_ptq1_col_f32_rows_avx2_fma(col_raw, x, k, kb, col_out) };
                return;
            }
            #[allow(unreachable_code)]
            dot_ptq1_col_f32_rows_scalar(col_raw, x, k, kb, col_out);
        });
    }
    Ok(columns_to_rows(col_major, rows, weight.n))
}

/// Cache-tiled, multi-threaded SIMD per-column quantized matmul `Y = X * W^T` (`rows x n`) for
/// both `PTQ1_0` and `Q4_0` under `ColMaxNorm7` / `ColMaxNorm8` / `ColSharedExp`, bit-exact with
/// the scalar reference and requiring zero weight expansion.
pub fn apply_col_quant_rows_fast(
    weight: &BonsaiPtq1Weight,
    x: &[f32],
    rows: usize,
    mode: ScaleQuantMode,
    b_act: u8,
) -> Result<Vec<f32>, InferenceError> {
    let qa = quantize_activations_absmax(x, rows, weight.k, b_act)?;
    if rows == 0 {
        return Ok(Vec::new());
    }

    if rows == 1 {
        let prep = PreparedRowI16::from_i16(&qa.data);
        let act_scale0 = f64::from(qa.act_scales[0]);
        let kb = match weight.quant {
            BonsaiWeightQuant::Ptq1_0 => weight.k / 128,
            BonsaiWeightQuant::Q4_0 => weight.k / Q4_0_BLOCK_ELEMS,
        };
        let scratch_len = kb * 4;
        let mut out = vec![0f32; weight.n];
        out.par_chunks_mut(COL_TILE).enumerate().try_for_each_init(
            || vec![0f32; scratch_len],
            |scales_scratch, (ti, chunk)| -> Result<(), InferenceError> {
                eval_col_quant_1row_tile(
                    weight,
                    &qa.data,
                    &prep,
                    act_scale0,
                    mode,
                    ti * COL_TILE,
                    chunk,
                    scales_scratch,
                )
            },
        )?;
        return Ok(out);
    }

    let preps: Vec<PreparedRowI16> = (0..rows)
        .map(|r| PreparedRowI16::from_i16(&qa.data[r * weight.k..(r + 1) * weight.k]))
        .collect();
    let raw = &weight.raw_blocks;
    let k = weight.k;
    let mut col_major = vec![0f32; weight.n * rows];

    if weight.quant == BonsaiWeightQuant::Q4_0 {
        let kb = k / Q4_0_BLOCK_ELEMS;
        let row_stride = kb * Q4_0_BLOCK_BYTES;
        #[cfg(target_arch = "aarch64")]
        let use_dotprod = std::arch::is_aarch64_feature_detected!("dotprod");
        #[cfg(target_arch = "x86_64")]
        let use_avx2 = std::arch::is_x86_feature_detected!("avx2");

        col_major.par_chunks_mut(rows).enumerate().try_for_each_init(
            || (vec![0i64; rows], vec![0f32; kb]),
            |(acc_i64, scales), (col, col_out)| -> Result<(), InferenceError> {
                let col_raw = &raw[col * row_stride..(col + 1) * row_stride];
                let w_max = q4_0_column_wmax_and_scales(col_raw, kb, col, scales)?;
                if w_max == 0.0 {
                    return Ok(());
                }
                let (step, q_max) = mode.column_step(w_max)?;
                let inv_mul = inv_mul_for_column(mode, w_max, step, q_max);
                acc_i64.fill(0);
                if mode == ScaleQuantMode::ColMaxNorm7 {
                    #[cfg(target_arch = "aarch64")]
                    if use_dotprod {
                        // SAFETY: runtime dotprod verified.
                        unsafe {
                            aarch64_kernels::dot_q4_0_col_maxnorm7_rows_dotprod(
                                col_raw, scales, &preps, kb, w_max, inv_mul, acc_i64,
                            );
                        }
                    } else {
                        dot_q4_0_col_i16_rows_scalar(
                            col_raw, scales, &qa.data, k, kb, mode, w_max, step, q_max, inv_mul,
                            acc_i64,
                        );
                    }
                    #[cfg(target_arch = "x86_64")]
                    if use_avx2 {
                        // SAFETY: runtime AVX2 verified.
                        unsafe {
                            x86_kernels::dot_q4_0_col_maxnorm7_rows_avx2(
                                col_raw, scales, &qa.data, k, kb, w_max, inv_mul, acc_i64,
                            );
                        }
                    } else {
                        dot_q4_0_col_i16_rows_scalar(
                            col_raw, scales, &qa.data, k, kb, mode, w_max, step, q_max, inv_mul,
                            acc_i64,
                        );
                    }
                    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
                    dot_q4_0_col_i16_rows_scalar(
                        col_raw, scales, &qa.data, k, kb, mode, w_max, step, q_max, inv_mul,
                        acc_i64,
                    );
                } else {
                    dot_q4_0_col_i16_rows_scalar(
                        col_raw, scales, &qa.data, k, kb, mode, w_max, step, q_max, inv_mul,
                        acc_i64,
                    );
                }
                for (r, out) in col_out.iter_mut().enumerate() {
                    *out = (acc_i64[r] as f64 * f64::from(qa.act_scales[r]) * f64::from(step)) as f32;
                }
                Ok(())
            },
        )?;
        return Ok(columns_to_rows(col_major, rows, weight.n));
    }

    let kb = k / 128;
    let row_stride = kb * 28;
    #[cfg(target_arch = "aarch64")]
    let use_dotprod = std::arch::is_aarch64_feature_detected!("dotprod");
    #[cfg(target_arch = "x86_64")]
    let use_avx2 = std::arch::is_x86_feature_detected!("avx2");

    col_major.par_chunks_mut(rows).enumerate().try_for_each_init(
        || (vec![0i64; rows], vec![0f32; kb]),
        |(acc_i64, scales), (col, col_out)| -> Result<(), InferenceError> {
            let col_raw = &raw[col * row_stride..(col + 1) * row_stride];
            let mut s_max = 0f32;
            for (bl, blk) in col_raw.chunks_exact(28).enumerate() {
                let d = f16_to_f32_fast(u16::from_le_bytes([blk[26], blk[27]]));
                scales[bl] = d;
                if d > s_max {
                    s_max = d;
                }
            }
            if s_max == 0.0 {
                return Ok(());
            }
            let (step, q_max) = mode.column_step(s_max)?;
            let inv_mul = inv_mul_for_column(mode, s_max, step, q_max);
            acc_i64.fill(0);
            #[cfg(target_arch = "aarch64")]
            if use_dotprod {
                // SAFETY: runtime dotprod verified.
                unsafe {
                    aarch64_kernels::dot_ptq1_col_rows_dotprod(
                        col_raw, scales, &preps, kb, mode, s_max, step, q_max, inv_mul, acc_i64,
                    );
                }
            } else {
                dot_ptq1_col_i16_rows_scalar(
                    col_raw, scales, &qa.data, k, kb, mode, s_max, step, q_max, inv_mul, acc_i64,
                );
            }
            #[cfg(target_arch = "x86_64")]
            if use_avx2 {
                // SAFETY: runtime AVX2 verified.
                unsafe {
                    x86_kernels::dot_ptq1_col_rows_avx2(
                        col_raw, scales, &preps, kb, mode, s_max, step, q_max, inv_mul, acc_i64,
                    );
                }
            } else {
                dot_ptq1_col_i16_rows_scalar(
                    col_raw, scales, &qa.data, k, kb, mode, s_max, step, q_max, inv_mul, acc_i64,
                );
            }
            #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
            dot_ptq1_col_i16_rows_scalar(
                col_raw, scales, &qa.data, k, kb, mode, s_max, step, q_max, inv_mul, acc_i64,
            );
            for (r, out) in col_out.iter_mut().enumerate() {
                *out = (acc_i64[r] as f64 * f64::from(qa.act_scales[r]) * f64::from(step)) as f32;
            }
            Ok(())
        },
    )?;
    Ok(columns_to_rows(col_major, rows, weight.n))
}

/// Deterministic comparison matching `bonsai_engine::argmax_f32`: larger `total_cmp` wins, and on
/// exact ties the higher token index wins (`Iterator::max_by` semantics). NaNs are ignored.
#[inline(always)]
fn better_logit(cand_idx: u32, cand_val: f32, best_idx: u32, best_val: f32) -> bool {
    if cand_val.is_nan() {
        return false;
    }
    match cand_val.total_cmp(&best_val) {
        std::cmp::Ordering::Greater => true,
        std::cmp::Ordering::Equal => cand_idx > best_idx,
        std::cmp::Ordering::Less => false,
    }
}

/// Fast argmax over a logit slice matching `argmax_f32` bit-for-bit (including NaN filtering and
/// tie-breaking).
pub fn argmax_f32_fast(v: &[f32]) -> (u32, f32) {
    let mut has_best = false;
    let mut best_i = 0u32;
    let mut best_v = f32::NEG_INFINITY;
    for (i, &val) in v.iter().enumerate() {
        if val.is_nan() {
            continue;
        }
        if !has_best || better_logit(i as u32, val, best_i, best_v) {
            has_best = true;
            best_i = i as u32;
            best_v = val;
        }
    }
    (best_i, best_v)
}

/// Insert `(idx, val)` into a small descending top-K list (`buf.len() <= top_k`).
#[inline]
fn topk_push(buf: &mut Vec<(u32, f32)>, top_k: usize, idx: u32, val: f32) {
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

/// Fast top-K selection over a logit slice (descending by `(logit.total_cmp, token_id)`, ignoring NaNs).
pub fn topk_f32_fast(v: &[f32], top_k: usize) -> Vec<(u32, f32)> {
    let k = top_k.min(v.len());
    let mut out = Vec::with_capacity(k);
    for (i, &val) in v.iter().enumerate() {
        topk_push(&mut out, k, i as u32, val);
    }
    out
}

/// Fused single-pass quantized `lm_head` (`rows == 1`) + greedy argmax with zero logit-vector
/// allocation (`100%` bit-identical to `argmax_f32_fast(&apply_col_quant_rows_fast(...))`).
pub fn apply_col_quant_argmax_fast(
    weight: &BonsaiPtq1Weight,
    x: &[f32],
    mode: ScaleQuantMode,
    b_act: u8,
) -> Result<(u32, f32), InferenceError> {
    let qa = quantize_activations_absmax(x, 1, weight.k, b_act)?;
    let prep = PreparedRowI16::from_i16(&qa.data);
    let act_scale0 = f64::from(qa.act_scales[0]);
    let kb = match weight.quant {
        BonsaiWeightQuant::Ptq1_0 => weight.k / 128,
        BonsaiWeightQuant::Q4_0 => weight.k / Q4_0_BLOCK_ELEMS,
    };
    let n_tiles = weight.n.div_ceil(COL_TILE);
    let tile_bests: Result<Vec<Option<(u32, f32)>>, InferenceError> = (0..n_tiles)
        .into_par_iter()
        .map_init(
            || (vec![0f32; kb * 4], vec![0f32; COL_TILE]),
            |(scales_scratch, tile_out), ti| {
                let col0 = ti * COL_TILE;
                let count = (weight.n - col0).min(COL_TILE);
                let dst = &mut tile_out[..count];
                eval_col_quant_1row_tile(
                    weight,
                    &qa.data,
                    &prep,
                    act_scale0,
                    mode,
                    col0,
                    dst,
                    scales_scratch,
                )?;
                let mut best: Option<(u32, f32)> = None;
                for (off, &val) in dst.iter().enumerate() {
                    if val.is_nan() {
                        continue;
                    }
                    let idx = (col0 + off) as u32;
                    match best {
                        None => best = Some((idx, val)),
                        Some((bi, bv)) if better_logit(idx, val, bi, bv) => best = Some((idx, val)),
                        _ => {}
                    }
                }
                Ok(best)
            },
        )
        .collect();
    let mut best: Option<(u32, f32)> = None;
    for cand in tile_bests?.into_iter().flatten() {
        match best {
            None => best = Some(cand),
            Some((bi, bv)) if better_logit(cand.0, cand.1, bi, bv) => best = Some(cand),
            _ => {}
        }
    }
    Ok(best.unwrap_or((0, f32::NEG_INFINITY)))
}

/// Fused single-pass quantized `lm_head` (`rows == 1`) + top-K selection with zero full-vocab
/// logit allocation (`100%` bit-identical to `topk_f32_fast(&apply_col_quant_rows_fast(...), top_k)`).
pub fn apply_col_quant_topk_fast(
    weight: &BonsaiPtq1Weight,
    x: &[f32],
    mode: ScaleQuantMode,
    b_act: u8,
    top_k: usize,
) -> Result<Vec<(u32, f32)>, InferenceError> {
    if top_k == 0 {
        return Ok(Vec::new());
    }
    if top_k == 1 {
        let (idx, val) = apply_col_quant_argmax_fast(weight, x, mode, b_act)?;
        return Ok(if val.is_nan() || weight.n == 0 {
            Vec::new()
        } else {
            vec![(idx, val)]
        });
    }
    let qa = quantize_activations_absmax(x, 1, weight.k, b_act)?;
    let prep = PreparedRowI16::from_i16(&qa.data);
    let act_scale0 = f64::from(qa.act_scales[0]);
    let kb = match weight.quant {
        BonsaiWeightQuant::Ptq1_0 => weight.k / 128,
        BonsaiWeightQuant::Q4_0 => weight.k / Q4_0_BLOCK_ELEMS,
    };
    let k_keep = top_k.min(weight.n);
    let n_tiles = weight.n.div_ceil(COL_TILE);
    let tile_topks: Result<Vec<Vec<(u32, f32)>>, InferenceError> = (0..n_tiles)
        .into_par_iter()
        .map_init(
            || (vec![0f32; kb * 4], vec![0f32; COL_TILE]),
            |(scales_scratch, tile_out), ti| {
                let col0 = ti * COL_TILE;
                let count = (weight.n - col0).min(COL_TILE);
                let dst = &mut tile_out[..count];
                eval_col_quant_1row_tile(
                    weight,
                    &qa.data,
                    &prep,
                    act_scale0,
                    mode,
                    col0,
                    dst,
                    scales_scratch,
                )?;
                let mut local = Vec::with_capacity(k_keep.min(count));
                for (off, &val) in dst.iter().enumerate() {
                    topk_push(&mut local, k_keep, (col0 + off) as u32, val);
                }
                Ok(local)
            },
        )
        .collect();
    let mut merged = Vec::with_capacity(k_keep);
    for local in tile_topks? {
        for (idx, val) in local {
            topk_push(&mut merged, k_keep, idx, val);
        }
    }
    Ok(merged)
}

/// Fused single-pass FP32 `lm_head` (`rows == 1`) + greedy argmax (zero full-vocab logit allocation).
pub fn apply_fp32_argmax_fast(
    weight: &BonsaiPtq1Weight,
    x: &[f32],
) -> Result<(u32, f32), InferenceError> {
    if x.len() != weight.k {
        return Err(lm_err(format!(
            "{}: input len {} != {}",
            weight.name,
            x.len(),
            weight.k
        )));
    }
    let n_tiles = weight.n.div_ceil(COL_TILE);
    let tile_bests: Vec<Option<(u32, f32)>> = (0..n_tiles)
        .into_par_iter()
        .map_init(
            || vec![0f32; COL_TILE],
            |tile_out, ti| {
                let col0 = ti * COL_TILE;
                let count = (weight.n - col0).min(COL_TILE);
                let dst = &mut tile_out[..count];
                eval_fp32_1row_tile(weight, x, col0, dst);
                let mut best: Option<(u32, f32)> = None;
                for (off, &val) in dst.iter().enumerate() {
                    if val.is_nan() {
                        continue;
                    }
                    let idx = (col0 + off) as u32;
                    match best {
                        None => best = Some((idx, val)),
                        Some((bi, bv)) if better_logit(idx, val, bi, bv) => best = Some((idx, val)),
                        _ => {}
                    }
                }
                best
            },
        )
        .collect();
    let mut best: Option<(u32, f32)> = None;
    for cand in tile_bests.into_iter().flatten() {
        match best {
            None => best = Some(cand),
            Some((bi, bv)) if better_logit(cand.0, cand.1, bi, bv) => best = Some(cand),
            _ => {}
        }
    }
    Ok(best.unwrap_or((0, f32::NEG_INFINITY)))
}

/// Fused single-pass FP32 `lm_head` (`rows == 1`) + top-K selection (zero full-vocab logit allocation).
pub fn apply_fp32_topk_fast(
    weight: &BonsaiPtq1Weight,
    x: &[f32],
    top_k: usize,
) -> Result<Vec<(u32, f32)>, InferenceError> {
    if x.len() != weight.k {
        return Err(lm_err(format!(
            "{}: input len {} != {}",
            weight.name,
            x.len(),
            weight.k
        )));
    }
    if top_k == 0 {
        return Ok(Vec::new());
    }
    if top_k == 1 {
        let (idx, val) = apply_fp32_argmax_fast(weight, x)?;
        return Ok(if val.is_nan() || weight.n == 0 {
            Vec::new()
        } else {
            vec![(idx, val)]
        });
    }
    let k_keep = top_k.min(weight.n);
    let n_tiles = weight.n.div_ceil(COL_TILE);
    let tile_topks: Vec<Vec<(u32, f32)>> = (0..n_tiles)
        .into_par_iter()
        .map_init(
            || vec![0f32; COL_TILE],
            |tile_out, ti| {
                let col0 = ti * COL_TILE;
                let count = (weight.n - col0).min(COL_TILE);
                let dst = &mut tile_out[..count];
                eval_fp32_1row_tile(weight, x, col0, dst);
                let mut local = Vec::with_capacity(k_keep.min(count));
                for (off, &val) in dst.iter().enumerate() {
                    topk_push(&mut local, k_keep, (col0 + off) as u32, val);
                }
                local
            },
        )
        .collect();
    let mut merged = Vec::with_capacity(k_keep);
    for local in tile_topks {
        for (idx, val) in local {
            topk_push(&mut merged, k_keep, idx, val);
        }
    }
    Ok(merged)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gguf_import::quantize_q4_0_columns;

    fn next_u64(s: &mut u64) -> u64 {
        *s = s
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        *s
    }

    fn synth_q4_0_weight(name: &str, k: usize, n: usize, seed: &mut u64) -> BonsaiPtq1Weight {
        let kb = k / Q4_0_BLOCK_ELEMS;
        let mut raw = vec![0u8; n * kb * Q4_0_BLOCK_BYTES];
        // Valid positive & negative finite f16 scales (including 0.0)
        const SCALES_F16: [u16; 8] = [0x0000, 0x2400, 0x2800, 0x2C00, 0x3000, 0x3400, 0xAC00, 0xB000];
        for col in 0..n {
            for bl in 0..kb {
                let off = (col * kb + bl) * Q4_0_BLOCK_BYTES;
                let sc = SCALES_F16[(next_u64(seed) as usize) % SCALES_F16.len()];
                raw[off..off + 2].copy_from_slice(&sc.to_le_bytes());
                for b in 0..16 {
                    raw[off + 2 + b] = (next_u64(seed) >> 24) as u8;
                }
            }
        }
        BonsaiPtq1Weight {
            name: name.to_string(),
            k,
            n,
            rotated: false,
            quant: BonsaiWeightQuant::Q4_0,
            raw_blocks: raw,
        }
    }

    fn synth_ptq1_weight_local(name: &str, k: usize, n: usize, seed: &mut u64) -> BonsaiPtq1Weight {
        let kb = k / 128;
        let mut raw = vec![0u8; n * kb * 28];
        const SCALES_F16: [u16; 8] = [0x0000, 0x2400, 0x2800, 0x2A00, 0x2C00, 0x3000, 0x3200, 0x3400];
        for col in 0..n {
            for bl in 0..kb {
                let off = (col * kb + bl) * 28;
                for j in 0..26 {
                    raw[off + j] = (next_u64(seed) >> 24) as u8;
                }
                let sc = SCALES_F16[(next_u64(seed) as usize) % SCALES_F16.len()];
                raw[off + 26..off + 28].copy_from_slice(&sc.to_le_bytes());
            }
        }
        BonsaiPtq1Weight {
            name: name.to_string(),
            k,
            n,
            rotated: false,
            quant: BonsaiWeightQuant::Ptq1_0,
            raw_blocks: raw,
        }
    }

    fn synth_x(len: usize, seed: &mut u64) -> Vec<f32> {
        (0..len)
            .map(|_| (((next_u64(seed) >> 40) as f32) / ((1u32 << 24) as f32)) * 6.0 - 3.0)
            .collect()
    }

    #[test]
    fn q4_0_streaming_col_quant_and_fp32_bit_exact_vs_reference() {
        let mut seed = 0x94_0F17u64;
        let w = synth_q4_0_weight("q4.test", 256, 73, &mut seed);
        for rows in [1usize, 3] {
            let x = synth_x(rows * w.k, &mut seed);
            for mode in [
                ScaleQuantMode::ColMaxNorm7,
                ScaleQuantMode::ColMaxNorm8,
                ScaleQuantMode::ColSharedExp(14),
            ] {
                for b_act in [8u8, 10u8] {
                    let got = apply_col_quant_rows_fast(&w, &x, rows, mode, b_act).unwrap();
                    let qa = quantize_activations_absmax(&x, rows, w.k, b_act).unwrap();
                    let qm = quantize_q4_0_columns(&w.raw_blocks, w.k, w.n, mode).unwrap();
                    let mut want = vec![0f32; rows * w.n];
                    for r in 0..rows {
                        let xr = &qa.data[r * w.k..(r + 1) * w.k];
                        let asc = f64::from(qa.act_scales[r]);
                        for col in 0..w.n {
                            let cs = f64::from(qm.col_scales[col]);
                            if cs == 0.0 {
                                continue;
                            }
                            let mut acc = 0i64;
                            if mode == ScaleQuantMode::ColMaxNorm7 {
                                for (kk, &xv) in xr.iter().enumerate() {
                                    acc += i64::from(xv) * i64::from(qm.w8[kk * w.n + col]);
                                }
                            } else {
                                for (kk, &xv) in xr.iter().enumerate() {
                                    acc += i64::from(xv) * i64::from(qm.w16[kk * w.n + col]);
                                }
                            }
                            want[r * w.n + col] = (acc as f64 * asc * cs) as f32;
                        }
                    }
                    let got_bits: Vec<u32> = got.iter().map(|v| v.to_bits()).collect();
                    let want_bits: Vec<u32> = want.iter().map(|v| v.to_bits()).collect();
                    assert_eq!(
                        got_bits, want_bits,
                        "Q4_0 ColQuant mismatch rows={rows} mode={mode:?} b_act={b_act}"
                    );
                }
            }
            let got_fp = apply_fp32_rows_fast(&w, &x, rows).unwrap();
            let kb = w.k / Q4_0_BLOCK_ELEMS;
            let row_stride = kb * Q4_0_BLOCK_BYTES;
            let mut nibs = [0i8; Q4_0_BLOCK_ELEMS];
            let mut max_err = 0f32;
            for col in 0..w.n {
                let col_raw = &w.raw_blocks[col * row_stride..(col + 1) * row_stride];
                for r in 0..rows {
                    let mut acc = 0f32;
                    for bl in 0..kb {
                        let d = decode_q4_0_block(&col_raw[bl * 18..(bl + 1) * 18], &mut nibs);
                        let xr = &x[r * w.k + bl * 32..r * w.k + bl * 32 + 32];
                        let mut gsum = 0f32;
                        for (&q, &xv) in nibs.iter().zip(xr) {
                            gsum += f32::from(q) * xv;
                        }
                        acc += d * gsum;
                    }
                    max_err = max_err.max((got_fp[r * w.n + col] - acc).abs());
                }
            }
            assert!(max_err < 1e-4, "Q4_0 FP32 max_err={max_err} rows={rows}");
        }
    }

    #[test]
    fn ptq1_and_q4_fused_argmax_and_topk_match_full_logits_bit_exact() {
        let mut seed = 0xA9A1_709Cu64;
        for w in [
            synth_ptq1_weight_local("ptq1.lm", 512, 613, &mut seed),
            synth_q4_0_weight("q4.lm", 256, 613, &mut seed),
        ] {
            let x = synth_x(w.k, &mut seed);
            for b_act in [8u8, 10u8] {
                let logits = apply_col_quant_rows_fast(&w, &x, 1, ScaleQuantMode::ColMaxNorm7, b_act).unwrap();
                let (want_idx, want_val) = argmax_f32_fast(&logits);
                let (got_idx, got_val) =
                    apply_col_quant_argmax_fast(&w, &x, ScaleQuantMode::ColMaxNorm7, b_act).unwrap();
                assert_eq!(got_idx, want_idx, "{}: b_act={b_act} argmax idx", w.name);
                assert_eq!(got_val.to_bits(), want_val.to_bits(), "{}: b_act={b_act} argmax val", w.name);

                let want_tk = topk_f32_fast(&logits, 8);
                let got_tk =
                    apply_col_quant_topk_fast(&w, &x, ScaleQuantMode::ColMaxNorm7, b_act, 8).unwrap();
                assert_eq!(got_tk.len(), want_tk.len());
                for ((gi, gv), (wi, wv)) in got_tk.iter().zip(&want_tk) {
                    assert_eq!(gi, wi);
                    assert_eq!(gv.to_bits(), wv.to_bits());
                }
            }
            let fp_logits = apply_fp32_rows_fast(&w, &x, 1).unwrap();
            let (wi, wv) = argmax_f32_fast(&fp_logits);
            let (gi, gv) = apply_fp32_argmax_fast(&w, &x).unwrap();
            assert_eq!(gi, wi);
            assert_eq!(gv.to_bits(), wv.to_bits());
            let want_tk = topk_f32_fast(&fp_logits, 5);
            let got_tk = apply_fp32_topk_fast(&w, &x, 5).unwrap();
            assert_eq!(got_tk.len(), want_tk.len());
            for ((gi, gv), (wi, wv)) in got_tk.iter().zip(&want_tk) {
                assert_eq!(gi, wi);
                assert_eq!(gv.to_bits(), wv.to_bits());
            }
        }
    }

    #[test]
    #[ignore = "benchmark: 151,936 x {2048, 5120} quantized PTQ1_0 & Q4_0 lm_head (< 3 ms/tok)"]
    fn bench_lm_head_151936_2b_and_27b() {
        let mut seed = 0x1519_3600u64;
        for &(label, k) in &[("2B", 2048usize), ("27B", 5120usize)] {
            let n = 151_936usize;
            // Fast synthetic PTQ1_0 fill
            let kb = k / 128;
            let mut raw = vec![0u8; n * kb * 28];
            let mut blk_pat = [0u8; 28];
            for j in 0..26 {
                blk_pat[j] = ((j * 37 + 13) & 0xff) as u8;
            }
            blk_pat[26..28].copy_from_slice(&0x2C00u16.to_le_bytes());
            for chunk in raw.chunks_exact_mut(28) {
                chunk.copy_from_slice(&blk_pat);
            }
            let w = BonsaiPtq1Weight {
                name: format!("lm_head_{label}"),
                k,
                n,
                rotated: false,
                quant: BonsaiWeightQuant::Ptq1_0,
                raw_blocks: raw,
            };
            let x = synth_x(k, &mut seed);
            for b_act in [8u8, 10u8] {
                // Warmup + best-of-7
                let _ = apply_col_quant_argmax_fast(&w, &x, ScaleQuantMode::ColMaxNorm7, b_act).unwrap();
                let ms_full = (0..7)
                    .map(|_| {
                        let t = std::time::Instant::now();
                        let y = std::hint::black_box(
                            apply_col_quant_rows_fast(&w, &x, 1, ScaleQuantMode::ColMaxNorm7, b_act).unwrap(),
                        );
                        let _ = std::hint::black_box(y[0]);
                        t.elapsed().as_secs_f64() * 1e3
                    })
                    .fold(f64::INFINITY, f64::min);
                let ms_argmax = (0..7)
                    .map(|_| {
                        let t = std::time::Instant::now();
                        let r = std::hint::black_box(
                            apply_col_quant_argmax_fast(&w, &x, ScaleQuantMode::ColMaxNorm7, b_act).unwrap(),
                        );
                        let _ = std::hint::black_box(r.0);
                        t.elapsed().as_secs_f64() * 1e3
                    })
                    .fold(f64::INFINITY, f64::min);
                eprintln!(
                    "BENCH PTQ1_0 lm_head {label} ({n}x{k}) b_act={b_act}: full_logits={ms_full:.2}ms | fused_argmax={ms_argmax:.2}ms"
                );
            }
            let ms_fp = (0..5)
                .map(|_| {
                    let t = std::time::Instant::now();
                    let r = std::hint::black_box(apply_fp32_argmax_fast(&w, &x).unwrap());
                    let _ = std::hint::black_box(r.0);
                    t.elapsed().as_secs_f64() * 1e3
                })
                .fold(f64::INFINITY, f64::min);
            eprintln!("BENCH PTQ1_0 lm_head {label} ({n}x{k}) fp32_argmax={ms_fp:.2}ms");
        }
    }
}
