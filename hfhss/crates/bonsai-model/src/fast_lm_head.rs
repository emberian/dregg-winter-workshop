// SPDX-License-Identifier: AGPL-3.0-or-later
//! Single-source cache-tiled, multi-threaded SIMD projection and fused greedy/top-K `lm_head`
//! kernels covering BOTH:
//! - [`crate::model::PackedTernary`] / [`crate::model::TernaryProj`] (4-stream deinterleaved
//!   2-bit words into `AVX-512 VNNI`, `AVX2`, `AArch64 dotprod` `vdotq_s32`, and bit-identical
//!   FP32 `AVX2+FMA` / `AArch64 ASIMD`), AND
//! - Raw GGUF block streams ([`GgufWeightView`]: `PTQ1_0` 28-byte base-3 ternary blocks and
//!   `Q4_0` 18-byte 4-bit nibble blocks under `ColMaxNorm7` / `ColMaxNorm8` / `ColSharedExp`
//!   and FP32) with zero FP32 weight expansion and 100% bit-exact parity with scalar references.
//!
//! Designed so full-vocabulary `lm_head` (`151,936 x 2,048` and `151,936 x 5,120`) runs at
//! memory-bandwidth speed (`< 3 ms/tok` on desktop/laptop CPUs) across both confidential 3PC/RLWE
//! and verifiable whole-token inference paths.

use std::cell::RefCell;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Mutex;

use dark_3pc_core::par::{par_chunks_mut, par_map};
use serde::{Deserialize, Serialize};

use crate::hadamard::GROUP;
use crate::model::{PackedTernary, TernaryProj};

const ROW_TILE: usize = 256;
const MULTIROW_COL_TILE: usize = 32;

/// Number of weights per GGUF `PTQ1_0` block.
pub const PTQ1_0_BLOCK_ELEMS: usize = 128;
/// Encoded byte length of one GGUF `PTQ1_0` block (`26` base-3 trit bytes + `2` `f16` scale bytes).
pub const PTQ1_0_BLOCK_BYTES: usize = 28;
/// Number of weights per GGUF `Q4_0` block.
pub const Q4_0_BLOCK_ELEMS: usize = 32;
/// Encoded byte length of one GGUF `Q4_0` block (`2` `f16` scale bytes + `16` packed nibble bytes).
pub const Q4_0_BLOCK_BYTES: usize = 18;
/// Smallest mantissa bit width `M` accepted by [`ScaleQuantMode::ColSharedExp`].
pub const PTQ1_SHARED_EXP_MIN_BITS: u8 = 11;
/// Largest mantissa bit width `M` accepted by [`ScaleQuantMode::ColSharedExp`].
pub const PTQ1_SHARED_EXP_MAX_BITS: u8 = 14;

thread_local! {
    static SCALES_SCRATCH: RefCell<Vec<f32>> = const { RefCell::new(Vec::new()) };
    static ACC_I64_SCRATCH: RefCell<Vec<i64>> = const { RefCell::new(Vec::new()) };
}

#[inline]
fn with_scales_scratch<R>(len: usize, f: impl FnOnce(&mut [f32]) -> R) -> R {
    SCALES_SCRATCH.with(|cell| {
        let mut buf = cell.borrow_mut();
        if buf.len() < len {
            buf.resize(len, 0.0);
        }
        f(&mut buf[..len])
    })
}

#[inline]
fn with_rows_scratch<R>(rows: usize, kb: usize, f: impl FnOnce(&mut [i64], &mut [f32]) -> R) -> R {
    ACC_I64_SCRATCH.with(|acell| {
        SCALES_SCRATCH.with(|scell| {
            let mut abuf = acell.borrow_mut();
            if abuf.len() < rows {
                abuf.resize(rows, 0);
            }
            let mut sbuf = scell.borrow_mut();
            if sbuf.len() < kb {
                sbuf.resize(kb, 0.0);
            }
            f(&mut abuf[..rows], &mut sbuf[..kb])
        })
    })
}

/// Fallible parallel mutable chunk iteration on `dark_3pc_core::par` with lock-free happy path.
fn try_par_chunks_mut<T: Send>(
    slice: &mut [T],
    chunk_len: usize,
    f: impl Fn(usize, &mut [T]) -> Result<(), String> + Sync,
) -> Result<(), String> {
    let failed = AtomicBool::new(false);
    let first_err: Mutex<Option<String>> = Mutex::new(None);
    par_chunks_mut(slice, chunk_len, |ti, chunk| {
        if failed.load(Ordering::Relaxed) {
            return;
        }
        if let Err(e) = f(ti, chunk) {
            failed.store(true, Ordering::Relaxed);
            let mut g = first_err.lock().unwrap_or_else(|p| p.into_inner());
            if g.is_none() {
                *g = Some(e);
            }
        }
    });
    if let Some(e) = first_err.into_inner().unwrap_or_else(|p| p.into_inner()) {
        return Err(e);
    }
    Ok(())
}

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

// =================================================================================================
// Canonical Logit Argmax & Top-K Helpers + Shared Tiled Fused Drivers
// =================================================================================================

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

fn fused_tiled_argmax(
    n: usize,
    eval_tile: impl Fn(usize, &mut [f32]) -> Result<(), String> + Sync,
) -> Result<(u32, f32), String> {
    if n == 0 {
        return Ok((0, f32::NEG_INFINITY));
    }
    let n_tiles = n.div_ceil(ROW_TILE);
    let per: Vec<Result<Option<(u32, f32)>, String>> = par_map(n_tiles, |ti| {
        let j0 = ti * ROW_TILE;
        let count = (n - j0).min(ROW_TILE);
        let mut tile = [0f32; ROW_TILE];
        let dst = &mut tile[..count];
        eval_tile(j0, dst)?;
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
        Ok(best)
    });
    let mut best: Option<(u32, f32)> = None;
    for res in per {
        if let Some(cand) = res? {
            match best {
                None => best = Some(cand),
                Some((bi, bv)) if better_logit(cand.0, cand.1, bi, bv) => best = Some(cand),
                _ => {}
            }
        }
    }
    Ok(best.unwrap_or((0, f32::NEG_INFINITY)))
}

fn fused_tiled_topk(
    n: usize,
    top_k: usize,
    eval_tile: impl Fn(usize, &mut [f32]) -> Result<(), String> + Sync,
) -> Result<Vec<(u32, f32)>, String> {
    if top_k == 0 || n == 0 {
        return Ok(Vec::new());
    }
    if top_k == 1 {
        let (idx, val) = fused_tiled_argmax(n, eval_tile)?;
        return Ok(if val.is_nan() { Vec::new() } else { vec![(idx, val)] });
    }
    let k_keep = top_k.min(n);
    let n_tiles = n.div_ceil(ROW_TILE);
    let per: Vec<Result<Vec<(u32, f32)>, String>> = par_map(n_tiles, |ti| {
        let j0 = ti * ROW_TILE;
        let count = (n - j0).min(ROW_TILE);
        let mut tile = [0f32; ROW_TILE];
        let dst = &mut tile[..count];
        eval_tile(j0, dst)?;
        let mut local = Vec::with_capacity(k_keep.min(count));
        for (off, &val) in dst.iter().enumerate() {
            topk_push(&mut local, k_keep, (j0 + off) as u32, val);
        }
        Ok(local)
    });
    let mut merged = Vec::with_capacity(k_keep);
    for res in per {
        for (idx, val) in res? {
            topk_push(&mut merged, k_keep, idx, val);
        }
    }
    Ok(merged)
}

// =================================================================================================
// GGUF Quantized Block Types (`PTQ1_0` & `Q4_0`) + Bit-Exact Block Decoders & Scale Quantization
// =================================================================================================

/// Raw GGUF block encoding of a quantized projection tensor.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum GgufWeightQuant {
    /// Native `PTQ1_0` base-3 ternary blocks (`128` weights + `1` `f16` scale = `28 B`).
    #[default]
    Ptq1_0,
    /// Standard GGUF `Q4_0` 4-bit nibble blocks (`32` weights + `1` `f16` scale = `18 B`).
    Q4_0,
}

/// Borrowed view of a raw GGUF `PTQ1_0` or `Q4_0` weight matrix (`n` output columns x `k` inputs).
#[derive(Clone, Copy, Debug)]
pub struct GgufWeightView<'a> {
    pub name: &'a str,
    pub k: usize,
    pub n: usize,
    pub quant: GgufWeightQuant,
    /// Raw column-major GGUF block stream (`PTQ1_0`: `n * (k / 128) * 28 B`; `Q4_0`: `n * (k / 32) * 18 B`).
    pub raw_blocks: &'a [u8],
}

impl<'a> GgufWeightView<'a> {
    #[inline]
    fn validate(&self) -> Result<(), String> {
        let (block_elems, block_bytes, tag) = match self.quant {
            GgufWeightQuant::Ptq1_0 => (PTQ1_0_BLOCK_ELEMS, PTQ1_0_BLOCK_BYTES, "PTQ1_0"),
            GgufWeightQuant::Q4_0 => (Q4_0_BLOCK_ELEMS, Q4_0_BLOCK_BYTES, "Q4_0"),
        };
        if self.k == 0 || self.k % block_elems != 0 {
            return Err(format!(
                "{}: {tag} input width {} must be a positive multiple of {block_elems}",
                self.name, self.k
            ));
        }
        let need = self
            .n
            .checked_mul(self.k / block_elems)
            .and_then(|b| b.checked_mul(block_bytes))
            .ok_or_else(|| format!("{}: {tag} byte size overflow", self.name))?;
        if self.raw_blocks.len() != need {
            return Err(format!(
                "{}: {tag} raw_blocks len {} != expected {need}",
                self.name,
                self.raw_blocks.len()
            ));
        }
        Ok(())
    }
}

/// Per-column scale quantization mode for GGUF `PTQ1_0` / `Q4_0` weights.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum ScaleQuantMode {
    /// Per-column max-normalized `M = 7` integer scales `m_{g,j} in [0..=127]`.
    #[default]
    ColMaxNorm7,
    /// Per-column max-normalized `M = 8` unsigned integer scales `m_{g,j} in [0..=255]`.
    ColMaxNorm8,
    /// Per-column shared-exponent `M`-bit integer scales (`M in 11..=14`; exact for `f16` at `M = 14`).
    ColSharedExp(u8),
}

impl ScaleQuantMode {
    /// Scale mantissa bit width `M`.
    #[inline]
    pub fn bits(self) -> u8 {
        match self {
            Self::ColMaxNorm7 => 7,
            Self::ColMaxNorm8 => 8,
            Self::ColSharedExp(m) => m,
        }
    }

    /// Maximum quantized integer scale `2^M - 1`.
    #[inline]
    pub fn q_max(self) -> Result<u32, String> {
        match self {
            Self::ColMaxNorm7 => Ok(127),
            Self::ColMaxNorm8 => Ok(255),
            Self::ColSharedExp(m)
                if (PTQ1_SHARED_EXP_MIN_BITS..=PTQ1_SHARED_EXP_MAX_BITS).contains(&m) =>
            {
                Ok((1u32 << m) - 1)
            }
            Self::ColSharedExp(m) => Err(format!(
                "ColSharedExp bit width {m} out of supported range {PTQ1_SHARED_EXP_MIN_BITS}..={PTQ1_SHARED_EXP_MAX_BITS}"
            )),
        }
    }

    /// Compute `(col_scale_j, q_max)` for a column whose maximum scale / weight magnitude is `s_max`.
    #[inline]
    pub fn column_step(self, s_max: f32) -> Result<(f32, u32), String> {
        let q_max = self.q_max()?;
        if s_max == 0.0 {
            return Ok((0.0, q_max));
        }
        let step = match self {
            Self::ColMaxNorm7 | Self::ColMaxNorm8 => s_max / (q_max as f32),
            Self::ColSharedExp(m) => {
                let e_max = s_max.log2().floor() as i32;
                2f32.powi(e_max - (i32::from(m) - 1))
            }
        };
        Ok((step, q_max))
    }

    /// Quantize one non-negative group scale `d` in a column with maximum `s_max` and step `step`.
    #[inline]
    pub fn quantize_group(self, d: f32, s_max: f32, step: f32, q_max: u32) -> u32 {
        if d <= 0.0 || s_max <= 0.0 || step <= 0.0 {
            return 0;
        }
        let qm_f = f64::from(q_max);
        match self {
            Self::ColMaxNorm7 | Self::ColMaxNorm8 => {
                ((f64::from(d) * qm_f) / f64::from(s_max))
                    .round()
                    .clamp(0.0, qm_f) as u32
            }
            Self::ColSharedExp(_) => (f64::from(d) / f64::from(step))
                .round()
                .clamp(0.0, qm_f) as u32,
        }
    }
}

/// Per-token symmetric `absmax`-quantized activations (`rows x k`).
#[derive(Clone, Debug, PartialEq)]
pub struct QuantizedActivations {
    pub rows: usize,
    pub k: usize,
    pub b_act: u8,
    pub q_max: i32,
    pub data: Vec<i16>,
    pub act_scales: Vec<f32>,
}

/// Quantize activations `x` (`rows x k`) via exact per-token symmetric `absmax` at `b_act` signed
/// bits (`b_act in 2..=15`), matching `dreggference-node::gguf_import::quantize_activations_absmax`
/// bit-for-bit.
pub fn quantize_activations_absmax(
    x: &[f32],
    rows: usize,
    k: usize,
    b_act: u8,
) -> Result<QuantizedActivations, String> {
    if rows == 0 || k == 0 || x.len() != rows * k {
        return Err(format!(
            "quantize_activations_absmax: bad shape rows={rows} k={k} len={}",
            x.len()
        ));
    }
    if !(2..=15).contains(&b_act) {
        return Err(format!(
            "quantize_activations_absmax: b_act={b_act} outside 2..=15"
        ));
    }
    let q_max = (1i32 << (b_act - 1)) - 1;
    let q_max_f = q_max as f32;
    let mut data = vec![0i16; rows * k];
    let mut act_scales = vec![0f32; rows];
    for r in 0..rows {
        let src = &x[r * k..(r + 1) * k];
        let dst = &mut data[r * k..(r + 1) * k];
        let mut amax = 0f32;
        for &v in src {
            if !v.is_finite() {
                return Err("non-finite activation in quantize_activations_absmax".into());
            }
            amax = amax.max(v.abs());
        }
        if amax == 0.0 {
            act_scales[r] = 0.0;
            continue;
        }
        let scale = amax / q_max_f;
        let inv = q_max_f / amax;
        act_scales[r] = scale;
        for (o, &v) in dst.iter_mut().zip(src.iter()) {
            *o = (v * inv).round().clamp(-q_max_f, q_max_f) as i16;
        }
    }
    Ok(QuantizedActivations {
        rows,
        k,
        b_act,
        q_max,
        data,
        act_scales,
    })
}

/// Decode one 26-byte GGUF `PTQ1_0` base-3 trit block into `128` signed trits in `{-1, 0, +1}`.
#[inline]
pub fn decode_ptq1_trit_block(packed: &[u8], out: &mut [i8; PTQ1_0_BLOCK_ELEMS]) {
    let powers = [1u8, 3, 9, 27, 81];
    let mut idx = 0usize;
    for (strip, planes) in [(&packed[..16], 5usize), (&packed[16..24], 5), (&packed[24..26], 4)] {
        for &power in &powers[..planes] {
            for &b in strip {
                let digit = b.wrapping_mul(power);
                out[idx] = (((u16::from(digit) * 3) >> 8) as i16 - 1) as i8;
                idx += 1;
            }
        }
    }
    debug_assert_eq!(idx, PTQ1_0_BLOCK_ELEMS);
}

/// Decode one 18-byte GGUF `Q4_0` block (`f16` scale + 16 packed nibble bytes) into `32` signed
/// nibbles in `[-8, +7]` and return `d`.
#[inline]
pub fn decode_q4_0_block(blk: &[u8], out: &mut [i8; Q4_0_BLOCK_ELEMS]) -> f32 {
    let d = f16_to_f32_fast(u16::from_le_bytes([blk[0], blk[1]]));
    let qs = &blk[2..18];
    for j in 0..16 {
        let b = qs[j];
        out[j] = ((b & 0x0F) as i8) - 8;
        out[16 + j] = ((b >> 4) as i8) - 8;
    }
    d
}

/// Exact division-amortized `ScaleQuantMode::quantize_group` matching `mode.quantize_group(...)`
/// bit-for-bit.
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

/// Build the exact 16-entry quantized integer weight LUT for one `Q4_0` block.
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

    lut[0] = quant_q(-8);
    for v in 1..=7i32 {
        let pos = quant_q(v);
        lut[(8 + v) as usize] = pos;
        lut[(8 - v) as usize] = -pos;
    }
    lut
}

/// Build the exact 16-byte `i8` LUT for `Q4_0` under `ScaleQuantMode::ColMaxNorm7`.
#[allow(dead_code)]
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

/// Scan one `Q4_0` column's `kb` blocks (`kb * 18` bytes) to compute exact `w_max` and validate finiteness.
#[inline]
fn q4_0_column_wmax_and_scales(
    col_raw: &[u8],
    kb: usize,
    col: usize,
    scales: &mut [f32],
) -> Result<f32, String> {
    let mut w_max = 0f32;
    for bl in 0..kb {
        let blk = &col_raw[bl * Q4_0_BLOCK_BYTES..(bl + 1) * Q4_0_BLOCK_BYTES];
        let d = f16_to_f32_fast(u16::from_le_bytes([blk[0], blk[1]]));
        if !d.is_finite() {
            return Err(format!(
                "Q4_0 column {col} block {bl}: scale {d} is not finite"
            ));
        }
        scales[bl] = d;
        if d == 0.0 {
            continue;
        }
        let max_q = q4_0_block_max_abs_nibble(&blk[2..18]);
        let blk_max = (f32::from(max_q) * d).abs();
        if blk_max > w_max {
            w_max = blk_max;
        }
    }
    Ok(w_max)
}

// =================================================================================================
// Pre-Split Activation Buffers (`PreparedTernaryAct` for 2-Bit Packed & `PreparedRowI16` for GGUF)
// =================================================================================================

/// Pre-quantized, stride-4 deinterleaved single-token activation for shuffle-free 2-bit ternary dot
/// products (`|x| <= 127` uses 1 pass; `|x| <= 16383` uses exact `(x_hi << 7) + x_lo` split).
struct PreparedTernaryAct {
    act_scale: f64,
    #[allow(dead_code)]
    single_i8: bool,
    /// Stride-4 deinterleaved low bytes per group: `[g][plane 0..4][32 bytes]`.
    #[allow(dead_code)]
    lo_planes: Vec<i8>,
    /// Stride-4 deinterleaved high bytes per group (`empty` when `single_i8`).
    #[allow(dead_code)]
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
        let (sum128_lo, sum128_hi) = (
            block_sums_i8(&lo_planes, GROUP),
            if single_i8 { Vec::new() } else { block_sums_i8(&hi_planes, GROUP) },
        );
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

#[cfg(target_arch = "x86_64")]
fn block_sums_i8(src: &[i8], block: usize) -> Vec<i32> {
    src.chunks_exact(block)
        .map(|ch| ch.iter().fold(0i32, |a, &v| a.wrapping_add(i32::from(v))))
        .collect()
}

/// Pre-split linear activation buffers for a single GGUF row (`k` elements) so `i16` activations
/// (`|x| <= 16383`, covering all `b_act in 2..=15`) execute through 8-bit SIMD dot products
/// (`vdotq_s32`, `vpdpbusd`, `vpmaddubsw`) with 100% exact integer arithmetic.
struct PreparedRowI16 {
    #[allow(dead_code)]
    single_i8: bool,
    #[allow(dead_code)]
    x_lo: Vec<i8>,
    #[allow(dead_code)]
    x_hi: Vec<i8>,
    #[cfg(target_arch = "x86_64")]
    sum128_lo: Vec<i32>,
    #[cfg(target_arch = "x86_64")]
    sum128_hi: Vec<i32>,
    #[cfg(target_arch = "x86_64")]
    sum32_lo: Vec<i32>,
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
        let (sum128_lo, sum128_hi, sum32_lo, sum32_hi) = (
            block_sums_i8(&x_lo, PTQ1_0_BLOCK_ELEMS),
            if single_i8 { Vec::new() } else { block_sums_i8(&x_hi, PTQ1_0_BLOCK_ELEMS) },
            block_sums_i8(&x_lo, Q4_0_BLOCK_ELEMS),
            if single_i8 { Vec::new() } else { block_sums_i8(&x_hi, Q4_0_BLOCK_ELEMS) },
        );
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

// =================================================================================================
// Portable Bit-Exact Scalar Kernels (PackedTernary, PTQ1_0 & Q4_0)
// =================================================================================================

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

#[allow(dead_code)]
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
    let mut trits = [0i8; PTQ1_0_BLOCK_ELEMS];
    for bl in 0..kb {
        let d = scales[bl];
        if d == 0.0 {
            continue;
        }
        let m = i64::from(quantize_group_fast(mode, d, s_max, step, q_max, inv_mul));
        if m == 0 {
            continue;
        }
        decode_ptq1_trit_block(&col_raw[bl * PTQ1_0_BLOCK_BYTES..bl * PTQ1_0_BLOCK_BYTES + 26], &mut trits);
        let k0 = bl * PTQ1_0_BLOCK_ELEMS;
        for (r, acc) in acc_i64.iter_mut().enumerate() {
            let xr = &x[r * k + k0..r * k + k0 + PTQ1_0_BLOCK_ELEMS];
            let mut gsum = 0i32;
            for (&t, &xv) in trits.iter().zip(xr) {
                gsum = gsum.wrapping_add(i32::from(t).wrapping_mul(i32::from(xv)));
            }
            *acc = acc.wrapping_add(m.wrapping_mul(i64::from(gsum)));
        }
    }
}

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
    let mut acc = [0i64; 1];
    dot_ptq1_col_i16_rows_scalar(
        col_raw, scales, x, kb * PTQ1_0_BLOCK_ELEMS, kb, mode, s_max, step, q_max, inv_mul, &mut acc,
    );
    acc[0]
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
        let qs = &col_raw[bl * Q4_0_BLOCK_BYTES + 2..(bl + 1) * Q4_0_BLOCK_BYTES];
        let k0 = bl * Q4_0_BLOCK_ELEMS;
        for (r, acc) in acc_i64.iter_mut().enumerate() {
            let xr = &x[r * k + k0..r * k + k0 + Q4_0_BLOCK_ELEMS];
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
    let mut acc = [0i64; 1];
    dot_q4_0_col_i16_rows_scalar(
        col_raw, scales, x, kb * Q4_0_BLOCK_ELEMS, kb, mode, w_max, step, q_max, inv_mul, &mut acc,
    );
    acc[0]
}

#[allow(dead_code)]
#[inline]
fn dot_ptq1_col_f32_rows_scalar(col_raw: &[u8], x: &[f32], k: usize, kb: usize, col_out: &mut [f32]) {
    let mut trits = [0i8; PTQ1_0_BLOCK_ELEMS];
    for bl in 0..kb {
        let blk = &col_raw[bl * PTQ1_0_BLOCK_BYTES..(bl + 1) * PTQ1_0_BLOCK_BYTES];
        let d = f16_to_f32_fast(u16::from_le_bytes([blk[26], blk[27]]));
        if d == 0.0 {
            continue;
        }
        decode_ptq1_trit_block(&blk[..26], &mut trits);
        let k0 = bl * PTQ1_0_BLOCK_ELEMS;
        for (r, acc) in col_out.iter_mut().enumerate() {
            let xr = &x[r * k + k0..r * k + k0 + PTQ1_0_BLOCK_ELEMS];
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
fn dot_ptq1_col_f32_1row_scalar(col_raw: &[u8], x: &[f32], kb: usize) -> f32 {
    let mut out = [0f32; 1];
    dot_ptq1_col_f32_rows_scalar(col_raw, x, kb * PTQ1_0_BLOCK_ELEMS, kb, &mut out);
    out[0]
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
        let k0 = bl * Q4_0_BLOCK_ELEMS;
        for (r, acc) in col_out.iter_mut().enumerate() {
            let xr = &x[r * k + k0..r * k + k0 + Q4_0_BLOCK_ELEMS];
            let mut gsum = 0f32;
            for (&q, &xv) in nibs.iter().zip(xr) {
                gsum += f32::from(q) * xv;
            }
            *acc += d * gsum;
        }
    }
}

#[allow(dead_code)]
#[inline]
fn dot_q4_0_col_f32_1row_scalar(col_raw: &[u8], x: &[f32], kb: usize) -> f32 {
    let mut out = [0f32; 1];
    dot_q4_0_col_f32_rows_scalar(col_raw, x, kb * Q4_0_BLOCK_ELEMS, kb, &mut out);
    out[0]
}

// =================================================================================================
// AArch64 ASIMD + DotProd (`vdotq_s32` / `vqtbl1q_s8` nibble-LUT) Unified Kernels
// =================================================================================================

#[cfg(target_arch = "aarch64")]
mod aarch64_kernels {
    use super::*;
    use core::arch::aarch64::*;

    /// Shared 128-element signed `i8` -> `f32` ASIMD FMA dot product (`[int8x16_t; 8]`).
    #[inline(always)]
    unsafe fn dot128_vecs_f32_asimd(t: &[int8x16_t; 8], x_ptr: *const f32) -> f32 {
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

    #[inline(always)]
    pub unsafe fn dot128_i8_f32_asimd(codes_ptr: *const i8, x_ptr: *const f32) -> f32 {
        let t = [
            vld1q_s8(codes_ptr),
            vld1q_s8(codes_ptr.add(16)),
            vld1q_s8(codes_ptr.add(32)),
            vld1q_s8(codes_ptr.add(48)),
            vld1q_s8(codes_ptr.add(64)),
            vld1q_s8(codes_ptr.add(80)),
            vld1q_s8(codes_ptr.add(96)),
            vld1q_s8(codes_ptr.add(112)),
        ];
        dot128_vecs_f32_asimd(&t, x_ptr)
    }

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

    /// 8-bit algebraic unpack of one 26-byte `PTQ1_0` block into 8 `int8x16_t` vectors of trits
    /// `{-1, 0, +1}`, bit-exact with [`decode_ptq1_trit_block`].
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

        let s0 = vld1_u8(packed_ptr.add(16));
        let s1 = vmul_u8(s0, vdup_n_u8(3));
        let d01 = vcombine_u8(s0, s1);
        let t5 = to_trits(d01, c86, c171);
        let d23 = vmulq_u8(d01, c9);
        let t6 = to_trits(d23, c86, c171);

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

    #[allow(clippy::too_many_arguments)]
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

    #[allow(clippy::too_many_arguments)]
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

    #[allow(clippy::too_many_arguments)]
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

    #[inline]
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
                *acc += d * dot128_vecs_f32_asimd(&t, x_ptr.add(r * k + k0));
            }
        }
    }

    #[inline]
    pub unsafe fn dot_ptq1_col_f32_1row_asimd(col_raw: &[u8], x: &[f32], kb: usize) -> f32 {
        let mut out = [0f32; 1];
        dot_ptq1_col_f32_rows_asimd(col_raw, x, kb * PTQ1_0_BLOCK_ELEMS, kb, &mut out);
        out[0]
    }

    #[inline]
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

    #[inline]
    pub unsafe fn dot_q4_0_col_f32_1row_asimd(col_raw: &[u8], x: &[f32], kb: usize) -> f32 {
        let mut out = [0f32; 1];
        dot_q4_0_col_f32_rows_asimd(col_raw, x, kb * Q4_0_BLOCK_ELEMS, kb, &mut out);
        out[0]
    }
}

// =================================================================================================
// x86_64 AVX-512 (VNNI `vpdpbusd` + BW) & AVX2 (`vpmaddubsw` / `vpmaddwd` / `FMA`) Unified Kernels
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
        hsum_ps_avx2(_mm256_add_ps(acc0, acc1))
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

    /// Shuffle-free 2-bit unpack + AVX2 `vpmaddubsw` + `vpmaddwd`.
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

    #[target_feature(enable = "avx2")]
    #[inline]
    unsafe fn unpack_ptq1_2blocks_u8_avx2(p0: *const u8, p1: *const u8) -> [__m256i; 8] {
        let flip = _mm256_set1_epi8(-128i8);
        let thr85 = _mm256_set1_epi8(-43i8);
        let thr170 = _mm256_set1_epi8(42i8);

        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn to_u8_trits(d: __m256i, flip: __m256i, thr85: __m256i, thr170: __m256i) -> __m256i {
            let ds = _mm256_xor_si256(d, flip);
            let g1 = _mm256_cmpgt_epi8(ds, thr85);
            let g2 = _mm256_cmpgt_epi8(ds, thr170);
            _mm256_sub_epi8(_mm256_setzero_si256(), _mm256_add_epi8(g1, g2))
        }

        #[target_feature(enable = "avx2")]
        #[inline]
        unsafe fn mul3_u8(d: __m256i) -> __m256i {
            _mm256_add_epi8(d, _mm256_add_epi8(d, d))
        }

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

        let s0_a = _mm_loadl_epi64(p0.add(16) as *const __m128i);
        let s0_b = _mm_loadl_epi64(p1.add(16) as *const __m128i);
        let s1_a = _mm_add_epi8(s0_a, _mm_add_epi8(s0_a, s0_a));
        let s1_b = _mm_add_epi8(s0_b, _mm_add_epi8(s0_b, s0_b));
        let d01 = _mm256_set_m128i(_mm_unpacklo_epi64(s0_b, s1_b), _mm_unpacklo_epi64(s0_a, s1_a));
        let t5 = to_u8_trits(d01, flip, thr85, thr170);
        let d23 = mul3_u8(mul3_u8(d01));
        let t6 = to_u8_trits(d23, flip, thr85, thr170);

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

    #[allow(clippy::too_many_arguments)]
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

    #[allow(clippy::too_many_arguments)]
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

    #[allow(clippy::too_many_arguments)]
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

    #[allow(clippy::too_many_arguments)]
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
// PackedTernary & TernaryProj Public Kernels
// =================================================================================================

#[inline(always)]
fn dot128_i8_f32_dispatch(codes: &[i8; GROUP], x: &[f32]) -> f32 {
    #[cfg(target_arch = "aarch64")]
    {
        // SAFETY: AArch64 base ISA guarantees Advanced SIMD; lengths are >= 128.
        return unsafe { aarch64_kernels::dot128_i8_f32_asimd(codes.as_ptr(), x.as_ptr()) };
    }
    #[cfg(target_arch = "x86_64")]
    {
        if std::arch::is_x86_feature_detected!("avx2")
            && std::arch::is_x86_feature_detected!("fma")
        {
            // SAFETY: runtime AVX2+FMA verified; lengths are >= 128.
            return unsafe { x86_kernels::dot128_i8_f32_avx2_fma(codes.as_ptr(), x.as_ptr()) };
        }
    }
    #[allow(unreachable_code)]
    dot128_i8_f32_scalar(codes, x)
}

fn apply_ternary_f32_rows<F>(
    n: usize,
    k: usize,
    scales: &[f32],
    x: &[f32],
    t: usize,
    load_group: F,
) -> Vec<f32>
where
    F: Fn(usize, usize, &mut [i8; GROUP]) + Sync,
{
    let g = k / GROUP;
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
                let sr = &scales[j * g..(j + 1) * g];
                let mut acc = 0f64;
                for gi in 0..g {
                    let sc = sr[gi];
                    if sc == 0.0 {
                        continue;
                    }
                    load_group(j, gi, &mut grp);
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
            let sr = &scales[j * g..(j + 1) * g];
            let mut accs = vec![0f64; t];
            for gi in 0..g {
                let sc = sr[gi];
                if sc == 0.0 {
                    continue;
                }
                load_group(j, gi, &mut grp);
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

/// Cache-tiled, multi-threaded SIMD `PackedTernary::apply` (`y = x W^T`, `t x rows`),
/// bit-identical to [`apply_i8_ternary_f32`].
pub fn apply_packed_ternary_f32(proj: &PackedTernary, x: &[f32], t: usize) -> Vec<f32> {
    let wpr = proj.cols / 16;
    apply_ternary_f32_rows(proj.rows, proj.cols, &proj.scales, x, t, |j, gi, grp| {
        let off = j * wpr + gi * 8;
        unpack_group_u32_to_i8(&proj.words[off..off + 8], grp);
    })
}

/// Cache-tiled, multi-threaded SIMD `TernaryProj::apply` (`y = x W^T`, `t x rows`),
/// bit-identical to [`apply_packed_ternary_f32`].
pub fn apply_i8_ternary_f32(proj: &TernaryProj, x: &[f32], t: usize) -> Vec<f32> {
    let k = proj.cols;
    apply_ternary_f32_rows(proj.rows, k, &proj.scales, x, t, |j, gi, grp| {
        let off = j * k + gi * GROUP;
        grp.copy_from_slice(&proj.codes[off..off + GROUP]);
    })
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
                    aarch64_kernels::dot_packed_2row_quant_dotprod(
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
                let (a0, _) = unsafe { aarch64_kernels::dot_packed_2row_quant_dotprod(w, w, s, s, prep, g) };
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
                    x86_kernels::dot_packed_row_quant_avx512_vnni(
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
                    x86_kernels::dot_packed_row_quant_avx2(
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

/// Fused single-pass quantized `PackedTernary` `lm_head` + greedy argmax (zero logit allocation,
/// lowest index wins on ties).
pub fn apply_packed_ternary_quantized_argmax(proj: &PackedTernary, x: &[f32], b_act: u8) -> (u32, f32) {
    assert_eq!(x.len(), proj.cols);
    let prep = PreparedTernaryAct::from_f32(x, b_act);
    fused_tiled_argmax(proj.rows, |j0, dst| {
        eval_packed_quant_tile(proj, &prep, j0, dst);
        Ok(())
    })
    .expect("infallible PackedTernary argmax")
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
    let prep = PreparedTernaryAct::from_f32(x, b_act);
    fused_tiled_topk(proj.rows, top_k, |j0, dst| {
        eval_packed_quant_tile(proj, &prep, j0, dst);
        Ok(())
    })
    .expect("infallible PackedTernary topk")
}

// =================================================================================================
// GGUF Streaming (`PTQ1_0` & `Q4_0`) Tile Evaluation Drivers & Public Entry Points
// =================================================================================================

#[allow(clippy::too_many_arguments)]
fn eval_col_quant_1row_tile(
    weight: &GgufWeightView<'_>,
    qa_data: &[i16],
    prep: &PreparedRowI16,
    act_scale0: f64,
    mode: ScaleQuantMode,
    col0: usize,
    dst: &mut [f32],
    scales_scratch: &mut [f32],
) -> Result<(), String> {
    let raw = weight.raw_blocks;
    #[allow(unused_variables)]
    let count = dst.len();
    if weight.quant == GgufWeightQuant::Q4_0 {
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
                    let _ = prep;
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
    let kb = weight.k / PTQ1_0_BLOCK_ELEMS;
    let row_stride = kb * PTQ1_0_BLOCK_BYTES;
    let q_max = mode.q_max()?;
    let prep_ptq1_col = |col_raw: &[u8], dst_sc: &mut [f32]| -> Result<(f32, f32, f64), String> {
        let mut s_max = 0f32;
        for (bl, blk) in col_raw.chunks_exact(PTQ1_0_BLOCK_BYTES).enumerate() {
            let d = f16_to_f32_fast(u16::from_le_bytes([blk[26], blk[27]]));
            dst_sc[bl] = d;
            if d > s_max {
                s_max = d;
            }
        }
        if s_max > 0.0 {
            let (st, _) = mode.column_step(s_max)?;
            Ok((s_max, st, inv_mul_for_column(mode, s_max, st, q_max)))
        } else {
            Ok((0.0, 0.0, 0.0))
        }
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
                let (sm0, st0, inv0) = prep_ptq1_col(raws[0], s0)?;
                let (sm1, st1, inv1) = prep_ptq1_col(raws[1], s1)?;
                let (sm2, st2, inv2) = prep_ptq1_col(raws[2], s2)?;
                let (sm3, st3, inv3) = prep_ptq1_col(raws[3], s3)?;
                let smax = [sm0, sm1, sm2, sm3];
                let steps = [st0, st1, st2, st3];
                let invs = [inv0, inv1, inv2, inv3];
                // SAFETY: runtime AVX-512 VNNI verified.
                let accs = unsafe {
                    x86_kernels::dot_ptq1_4col_prepared_avx512_vnni(
                        raws, [&*s0, &*s1, &*s2, &*s3], prep, kb, mode, smax, steps, invs, q_max,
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
                let (sm0, st0, inv0) = prep_ptq1_col(r0, s0)?;
                let (sm1, st1, inv1) = prep_ptq1_col(r1, s1)?;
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
            let (s_max, step, inv_mul) = prep_ptq1_col(col_raw, s0)?;
            if s_max == 0.0 {
                dst[i] = 0.0;
                i += 1;
                continue;
            }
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
                let (sm0, st0, inv0) = prep_ptq1_col(r0, s0)?;
                let (sm1, st1, inv1) = prep_ptq1_col(r1, s1)?;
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
            let (s_max, step, inv_mul) = prep_ptq1_col(col_raw, s0)?;
            if s_max == 0.0 {
                dst[i] = 0.0;
                i += 1;
                continue;
            }
            let acc_i64 = if use_dotprod {
                // SAFETY: runtime dotprod verified; smax1=0.0 takes the exact single-column branch.
                unsafe {
                    aarch64_kernels::dot_ptq1_2col_prepared_dotprod(
                        col_raw, col_raw, s0, s0, prep, kb, mode, s_max, step, inv_mul, 0.0, 0.0,
                        0.0, q_max,
                    )
                    .0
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
        let _ = prep;
        for (i, out_slot) in dst.iter_mut().enumerate() {
            let col = col0 + i;
            let col_raw = &raw[col * row_stride..(col + 1) * row_stride];
            let s0 = &mut scales_scratch[..kb];
            let (s_max, step, inv_mul) = prep_ptq1_col(col_raw, s0)?;
            if s_max == 0.0 {
                *out_slot = 0.0;
                continue;
            }
            let acc_i64 = dot_ptq1_col_i16_1row_scalar(
                col_raw, s0, qa_data, kb, mode, s_max, step, q_max, inv_mul,
            );
            *out_slot = (acc_i64 as f64 * act_scale0 * f64::from(step)) as f32;
        }
        Ok(())
    }
}

fn eval_fp32_1row_tile(weight: &GgufWeightView<'_>, x: &[f32], col0: usize, dst: &mut [f32]) {
    let raw = weight.raw_blocks;
    #[allow(unused_variables)]
    let count = dst.len();
    if weight.quant == GgufWeightQuant::Q4_0 {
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

    let kb = weight.k / PTQ1_0_BLOCK_ELEMS;
    let row_stride = kb * PTQ1_0_BLOCK_BYTES;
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

/// Cache-tiled, multi-threaded SIMD FP32 matmul `Y = X * W^T` (`rows x n`) for raw GGUF `PTQ1_0`
/// and `Q4_0` block streams without materializing an FP32 weight matrix.
pub fn apply_gguf_fp32_rows_fast(
    weight: &GgufWeightView<'_>,
    x: &[f32],
    rows: usize,
) -> Result<Vec<f32>, String> {
    weight.validate()?;
    if x.len() != rows * weight.k {
        return Err(format!(
            "{}: input len {} != {}*{}",
            weight.name,
            x.len(),
            rows,
            weight.k
        ));
    }
    if rows == 0 || weight.n == 0 {
        return Ok(Vec::new());
    }
    if rows == 1 {
        let mut out = vec![0f32; weight.n];
        par_chunks_mut(&mut out, ROW_TILE, |ti, chunk| {
            eval_fp32_1row_tile(weight, x, ti * ROW_TILE, chunk);
        });
        return Ok(out);
    }

    let raw = weight.raw_blocks;
    let k = weight.k;
    let mut col_major = vec![0f32; weight.n * rows];
    let chunk_cols = MULTIROW_COL_TILE.min(weight.n);
    let (kb, row_stride) = match weight.quant {
        GgufWeightQuant::Q4_0 => (k / Q4_0_BLOCK_ELEMS, (k / Q4_0_BLOCK_ELEMS) * Q4_0_BLOCK_BYTES),
        GgufWeightQuant::Ptq1_0 => (k / PTQ1_0_BLOCK_ELEMS, (k / PTQ1_0_BLOCK_ELEMS) * PTQ1_0_BLOCK_BYTES),
    };
    #[cfg(target_arch = "x86_64")]
    let use_avx2_fma = std::arch::is_x86_feature_detected!("avx2")
        && std::arch::is_x86_feature_detected!("fma");
    par_chunks_mut(&mut col_major, chunk_cols * rows, |ti, tile| {
        let col0 = ti * chunk_cols;
        for (local_col, col_out) in tile.chunks_exact_mut(rows).enumerate() {
            let col = col0 + local_col;
            let col_raw = &raw[col * row_stride..(col + 1) * row_stride];
            match weight.quant {
                GgufWeightQuant::Q4_0 => {
                    #[cfg(target_arch = "aarch64")]
                    {
                        // SAFETY: AArch64 base ISA guarantees Advanced SIMD.
                        unsafe { aarch64_kernels::dot_q4_0_col_f32_rows_asimd(col_raw, x, k, kb, col_out) };
                        continue;
                    }
                    #[cfg(target_arch = "x86_64")]
                    if use_avx2_fma {
                        // SAFETY: runtime AVX2+FMA verified.
                        unsafe { x86_kernels::dot_q4_0_col_f32_rows_avx2_fma(col_raw, x, k, kb, col_out) };
                        continue;
                    }
                    #[allow(unreachable_code)]
                    dot_q4_0_col_f32_rows_scalar(col_raw, x, k, kb, col_out);
                }
                GgufWeightQuant::Ptq1_0 => {
                    #[cfg(target_arch = "aarch64")]
                    {
                        // SAFETY: AArch64 base ISA guarantees Advanced SIMD.
                        unsafe { aarch64_kernels::dot_ptq1_col_f32_rows_asimd(col_raw, x, k, kb, col_out) };
                        continue;
                    }
                    #[cfg(target_arch = "x86_64")]
                    if use_avx2_fma {
                        // SAFETY: runtime AVX2+FMA verified.
                        unsafe { x86_kernels::dot_ptq1_col_f32_rows_avx2_fma(col_raw, x, k, kb, col_out) };
                        continue;
                    }
                    #[allow(unreachable_code)]
                    dot_ptq1_col_f32_rows_scalar(col_raw, x, k, kb, col_out);
                }
            }
        }
    });
    Ok(columns_to_rows(col_major, rows, weight.n))
}

/// Cache-tiled, multi-threaded SIMD per-column quantized matmul `Y = X * W^T` (`rows x n`) for
/// raw GGUF `PTQ1_0` and `Q4_0` under `ColMaxNorm7` / `ColMaxNorm8` / `ColSharedExp`, bit-exact
/// with the scalar reference and requiring zero weight expansion.
pub fn apply_gguf_col_quant_rows_fast(
    weight: &GgufWeightView<'_>,
    x: &[f32],
    rows: usize,
    mode: ScaleQuantMode,
    b_act: u8,
) -> Result<Vec<f32>, String> {
    weight.validate()?;
    let qa = quantize_activations_absmax(x, rows, weight.k, b_act)?;
    if rows == 0 || weight.n == 0 {
        return Ok(Vec::new());
    }

    if rows == 1 {
        let prep = PreparedRowI16::from_i16(&qa.data);
        let act_scale0 = f64::from(qa.act_scales[0]);
        let kb = match weight.quant {
            GgufWeightQuant::Ptq1_0 => weight.k / PTQ1_0_BLOCK_ELEMS,
            GgufWeightQuant::Q4_0 => weight.k / Q4_0_BLOCK_ELEMS,
        };
        let scratch_len = kb * 4;
        let mut out = vec![0f32; weight.n];
        try_par_chunks_mut(&mut out, ROW_TILE, |ti, chunk| {
            with_scales_scratch(scratch_len, |scales_scratch| {
                eval_col_quant_1row_tile(
                    weight,
                    &qa.data,
                    &prep,
                    act_scale0,
                    mode,
                    ti * ROW_TILE,
                    chunk,
                    scales_scratch,
                )
            })
        })?;
        return Ok(out);
    }

    let preps: Vec<PreparedRowI16> = (0..rows)
        .map(|r| PreparedRowI16::from_i16(&qa.data[r * weight.k..(r + 1) * weight.k]))
        .collect();
    let raw = weight.raw_blocks;
    let k = weight.k;
    let mut col_major = vec![0f32; weight.n * rows];
    let chunk_cols = MULTIROW_COL_TILE.min(weight.n);

    if weight.quant == GgufWeightQuant::Q4_0 {
        let kb = k / Q4_0_BLOCK_ELEMS;
        let row_stride = kb * Q4_0_BLOCK_BYTES;
        #[cfg(target_arch = "aarch64")]
        let use_dotprod = std::arch::is_aarch64_feature_detected!("dotprod");
        #[cfg(target_arch = "x86_64")]
        let use_avx2 = std::arch::is_x86_feature_detected!("avx2");

        try_par_chunks_mut(&mut col_major, chunk_cols * rows, |ti, tile| {
            let col0 = ti * chunk_cols;
            with_rows_scratch(rows, kb, |acc_i64, scales| {
                for (local_col, col_out) in tile.chunks_exact_mut(rows).enumerate() {
                    let col = col0 + local_col;
                    let col_raw = &raw[col * row_stride..(col + 1) * row_stride];
                    let w_max = q4_0_column_wmax_and_scales(col_raw, kb, col, scales)?;
                    if w_max == 0.0 {
                        continue;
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
                        {
                            let _ = &preps;
                            dot_q4_0_col_i16_rows_scalar(
                                col_raw, scales, &qa.data, k, kb, mode, w_max, step, q_max, inv_mul,
                                acc_i64,
                            );
                        }
                    } else {
                        dot_q4_0_col_i16_rows_scalar(
                            col_raw, scales, &qa.data, k, kb, mode, w_max, step, q_max, inv_mul,
                            acc_i64,
                        );
                    }
                    for (r, out) in col_out.iter_mut().enumerate() {
                        *out = (acc_i64[r] as f64 * f64::from(qa.act_scales[r]) * f64::from(step)) as f32;
                    }
                }
                Ok(())
            })
        })?;
        return Ok(columns_to_rows(col_major, rows, weight.n));
    }

    let kb = k / PTQ1_0_BLOCK_ELEMS;
    let row_stride = kb * PTQ1_0_BLOCK_BYTES;
    #[cfg(target_arch = "aarch64")]
    let use_dotprod = std::arch::is_aarch64_feature_detected!("dotprod");
    #[cfg(target_arch = "x86_64")]
    let use_avx2 = std::arch::is_x86_feature_detected!("avx2");

    try_par_chunks_mut(&mut col_major, chunk_cols * rows, |ti, tile| {
        let col0 = ti * chunk_cols;
        with_rows_scratch(rows, kb, |acc_i64, scales| {
            for (local_col, col_out) in tile.chunks_exact_mut(rows).enumerate() {
                let col = col0 + local_col;
                let col_raw = &raw[col * row_stride..(col + 1) * row_stride];
                let mut s_max = 0f32;
                for (bl, blk) in col_raw.chunks_exact(PTQ1_0_BLOCK_BYTES).enumerate() {
                    let d = f16_to_f32_fast(u16::from_le_bytes([blk[26], blk[27]]));
                    scales[bl] = d;
                    if d > s_max {
                        s_max = d;
                    }
                }
                if s_max == 0.0 {
                    continue;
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
                {
                    let _ = &preps;
                    dot_ptq1_col_i16_rows_scalar(
                        col_raw, scales, &qa.data, k, kb, mode, s_max, step, q_max, inv_mul, acc_i64,
                    );
                }
                for (r, out) in col_out.iter_mut().enumerate() {
                    *out = (acc_i64[r] as f64 * f64::from(qa.act_scales[r]) * f64::from(step)) as f32;
                }
            }
            Ok(())
        })
    })?;
    Ok(columns_to_rows(col_major, rows, weight.n))
}

/// Fused single-pass quantized GGUF `lm_head` (`rows == 1`) + greedy argmax with zero logit-vector
/// allocation (`100%` bit-identical to `argmax_f32_fast(&apply_gguf_col_quant_rows_fast(...))`).
pub fn apply_gguf_col_quant_argmax_fast(
    weight: &GgufWeightView<'_>,
    x: &[f32],
    mode: ScaleQuantMode,
    b_act: u8,
) -> Result<(u32, f32), String> {
    weight.validate()?;
    let qa = quantize_activations_absmax(x, 1, weight.k, b_act)?;
    let prep = PreparedRowI16::from_i16(&qa.data);
    let act_scale0 = f64::from(qa.act_scales[0]);
    let kb = match weight.quant {
        GgufWeightQuant::Ptq1_0 => weight.k / PTQ1_0_BLOCK_ELEMS,
        GgufWeightQuant::Q4_0 => weight.k / Q4_0_BLOCK_ELEMS,
    };
    let scratch_len = kb * 4;
    fused_tiled_argmax(weight.n, |col0, dst| {
        with_scales_scratch(scratch_len, |scales_scratch| {
            eval_col_quant_1row_tile(
                weight,
                &qa.data,
                &prep,
                act_scale0,
                mode,
                col0,
                dst,
                scales_scratch,
            )
        })
    })
}

/// Fused single-pass quantized GGUF `lm_head` (`rows == 1`) + top-K selection with zero full-vocab
/// logit allocation (`100%` bit-identical to `topk_f32_fast(&apply_gguf_col_quant_rows_fast(...), top_k)`).
pub fn apply_gguf_col_quant_topk_fast(
    weight: &GgufWeightView<'_>,
    x: &[f32],
    mode: ScaleQuantMode,
    b_act: u8,
    top_k: usize,
) -> Result<Vec<(u32, f32)>, String> {
    weight.validate()?;
    if top_k == 0 {
        return Ok(Vec::new());
    }
    let qa = quantize_activations_absmax(x, 1, weight.k, b_act)?;
    let prep = PreparedRowI16::from_i16(&qa.data);
    let act_scale0 = f64::from(qa.act_scales[0]);
    let kb = match weight.quant {
        GgufWeightQuant::Ptq1_0 => weight.k / PTQ1_0_BLOCK_ELEMS,
        GgufWeightQuant::Q4_0 => weight.k / Q4_0_BLOCK_ELEMS,
    };
    let scratch_len = kb * 4;
    fused_tiled_topk(weight.n, top_k, |col0, dst| {
        with_scales_scratch(scratch_len, |scales_scratch| {
            eval_col_quant_1row_tile(
                weight,
                &qa.data,
                &prep,
                act_scale0,
                mode,
                col0,
                dst,
                scales_scratch,
            )
        })
    })
}

/// Fused single-pass FP32 GGUF `lm_head` (`rows == 1`) + greedy argmax (zero full-vocab logit allocation).
pub fn apply_gguf_fp32_argmax_fast(
    weight: &GgufWeightView<'_>,
    x: &[f32],
) -> Result<(u32, f32), String> {
    weight.validate()?;
    if x.len() != weight.k {
        return Err(format!("{}: input len {} != {}", weight.name, x.len(), weight.k));
    }
    fused_tiled_argmax(weight.n, |col0, dst| {
        eval_fp32_1row_tile(weight, x, col0, dst);
        Ok(())
    })
}

/// Fused single-pass FP32 GGUF `lm_head` (`rows == 1`) + top-K selection (zero full-vocab logit allocation).
pub fn apply_gguf_fp32_topk_fast(
    weight: &GgufWeightView<'_>,
    x: &[f32],
    top_k: usize,
) -> Result<Vec<(u32, f32)>, String> {
    weight.validate()?;
    if x.len() != weight.k {
        return Err(format!("{}: input len {} != {}", weight.name, x.len(), weight.k));
    }
    if top_k == 0 {
        return Ok(Vec::new());
    }
    fused_tiled_topk(weight.n, top_k, |col0, dst| {
        eval_fp32_1row_tile(weight, x, col0, dst);
        Ok(())
    })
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

    fn synth_x(len: usize, seed: &mut u64) -> Vec<f32> {
        (0..len)
            .map(|_| (((next_u64(seed) >> 40) as f32) / ((1u32 << 24) as f32)) * 6.0 - 3.0)
            .collect()
    }

    fn synth_ptq1_bytes(k: usize, n: usize, seed: &mut u64) -> Vec<u8> {
        let kb = k / PTQ1_0_BLOCK_ELEMS;
        let mut raw = vec![0u8; n * kb * PTQ1_0_BLOCK_BYTES];
        const SCALES_F16: [u16; 8] = [0x0000, 0x2400, 0x2800, 0x2A00, 0x2C00, 0x3000, 0x3200, 0x3400];
        for col in 0..n {
            for bl in 0..kb {
                let off = (col * kb + bl) * PTQ1_0_BLOCK_BYTES;
                for j in 0..26 {
                    raw[off + j] = (next_u64(seed) >> 24) as u8;
                }
                let sc = SCALES_F16[(next_u64(seed) as usize) % SCALES_F16.len()];
                raw[off + 26..off + 28].copy_from_slice(&sc.to_le_bytes());
            }
        }
        raw
    }

    fn synth_q4_0_bytes(k: usize, n: usize, seed: &mut u64) -> Vec<u8> {
        let kb = k / Q4_0_BLOCK_ELEMS;
        let mut raw = vec![0u8; n * kb * Q4_0_BLOCK_BYTES];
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
        raw
    }

    #[test]
    fn canonical_argmax_and_topk_use_lowest_token_on_exact_ties() {
        let logits = [f32::NAN, 2.0, -0.0, 2.0, 2.0, 0.0];
        assert_eq!(argmax_f32_fast(&logits), (1, 2.0));
        assert_eq!(topk_f32_fast(&logits, 3), vec![(1, 2.0), (3, 2.0), (4, 2.0)]);
        assert_eq!(argmax_f32_fast(&[f32::NAN]), (0, f32::NEG_INFINITY));
        assert_eq!(argmax_f32_fast(&[f32::NAN, -0.0, 0.0]).0, 1);
        assert_eq!(argmax_f32_fast(&[0.0, -0.0]).0, 0);
        assert_eq!(
            topk_f32_fast(&[f32::NAN, 0.0, -0.0, -1.0], 2)
                .iter()
                .map(|p| p.0)
                .collect::<Vec<_>>(),
            vec![1, 2]
        );
        assert_eq!(
            topk_f32_fast(&[-0.0, 0.0, -1.0], 2)
                .iter()
                .map(|p| p.0)
                .collect::<Vec<_>>(),
            vec![0, 1]
        );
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
    fn gguf_ptq1_and_q4_0_streaming_col_quant_and_fused_argmax_topk_bit_exact() {
        let mut seed = 0xA9A1_709Cu64;
        let ptq1_raw = synth_ptq1_bytes(512, 613, &mut seed);
        let q4_raw = synth_q4_0_bytes(256, 613, &mut seed);
        let views = [
            GgufWeightView {
                name: "ptq1.lm",
                k: 512,
                n: 613,
                quant: GgufWeightQuant::Ptq1_0,
                raw_blocks: &ptq1_raw,
            },
            GgufWeightView {
                name: "q4.lm",
                k: 256,
                n: 613,
                quant: GgufWeightQuant::Q4_0,
                raw_blocks: &q4_raw,
            },
        ];

        for w in views {
            // 1. Check ColQuant SIMD matches portable scalar bit-for-bit across modes, rows, b_act.
            for rows in [1usize, 3] {
                let x = synth_x(rows * w.k, &mut seed);
                for mode in [
                    ScaleQuantMode::ColMaxNorm7,
                    ScaleQuantMode::ColMaxNorm8,
                    ScaleQuantMode::ColSharedExp(14),
                ] {
                    for b_act in [8u8, 10u8] {
                        let got = apply_gguf_col_quant_rows_fast(&w, &x, rows, mode, b_act).unwrap();
                        let qa = quantize_activations_absmax(&x, rows, w.k, b_act).unwrap();
                        let mut want = vec![0f32; rows * w.n];
                        match w.quant {
                            GgufWeightQuant::Ptq1_0 => {
                                let kb = w.k / PTQ1_0_BLOCK_ELEMS;
                                let stride = kb * PTQ1_0_BLOCK_BYTES;
                                let mut scales = vec![0f32; kb];
                                let mut accs = vec![0i64; rows];
                                for col in 0..w.n {
                                    let col_raw = &w.raw_blocks[col * stride..(col + 1) * stride];
                                    let mut s_max = 0f32;
                                    for (bl, blk) in col_raw.chunks_exact(PTQ1_0_BLOCK_BYTES).enumerate() {
                                        let d = f16_to_f32_fast(u16::from_le_bytes([blk[26], blk[27]]));
                                        scales[bl] = d;
                                        s_max = s_max.max(d);
                                    }
                                    if s_max == 0.0 {
                                        continue;
                                    }
                                    let (step, q_max) = mode.column_step(s_max).unwrap();
                                    let inv = inv_mul_for_column(mode, s_max, step, q_max);
                                    accs.fill(0);
                                    dot_ptq1_col_i16_rows_scalar(
                                        col_raw, &scales, &qa.data, w.k, kb, mode, s_max, step,
                                        q_max, inv, &mut accs,
                                    );
                                    for r in 0..rows {
                                        want[r * w.n + col] =
                                            (accs[r] as f64 * f64::from(qa.act_scales[r]) * f64::from(step)) as f32;
                                    }
                                }
                            }
                            GgufWeightQuant::Q4_0 => {
                                let kb = w.k / Q4_0_BLOCK_ELEMS;
                                let stride = kb * Q4_0_BLOCK_BYTES;
                                let mut scales = vec![0f32; kb];
                                let mut accs = vec![0i64; rows];
                                for col in 0..w.n {
                                    let col_raw = &w.raw_blocks[col * stride..(col + 1) * stride];
                                    let w_max = q4_0_column_wmax_and_scales(col_raw, kb, col, &mut scales).unwrap();
                                    if w_max == 0.0 {
                                        continue;
                                    }
                                    let (step, q_max) = mode.column_step(w_max).unwrap();
                                    let inv = inv_mul_for_column(mode, w_max, step, q_max);
                                    accs.fill(0);
                                    dot_q4_0_col_i16_rows_scalar(
                                        col_raw, &scales, &qa.data, w.k, kb, mode, w_max, step,
                                        q_max, inv, &mut accs,
                                    );
                                    for r in 0..rows {
                                        want[r * w.n + col] =
                                            (accs[r] as f64 * f64::from(qa.act_scales[r]) * f64::from(step)) as f32;
                                    }
                                }
                            }
                        }
                        let got_bits: Vec<u32> = got.iter().map(|v| v.to_bits()).collect();
                        let want_bits: Vec<u32> = want.iter().map(|v| v.to_bits()).collect();
                        assert_eq!(
                            got_bits, want_bits,
                            "{}: ColQuant mismatch rows={rows} mode={mode:?} b_act={b_act}",
                            w.name
                        );
                    }
                }
            }

            // 2. Check fused argmax & top-K match full logits bit-exact for both ColQuant & FP32.
            let x1 = synth_x(w.k, &mut seed);
            for b_act in [8u8, 10u8] {
                let logits = apply_gguf_col_quant_rows_fast(&w, &x1, 1, ScaleQuantMode::ColMaxNorm7, b_act).unwrap();
                let (want_idx, want_val) = argmax_f32_fast(&logits);
                let (got_idx, got_val) =
                    apply_gguf_col_quant_argmax_fast(&w, &x1, ScaleQuantMode::ColMaxNorm7, b_act).unwrap();
                assert_eq!(got_idx, want_idx, "{}: b_act={b_act} argmax idx", w.name);
                assert_eq!(got_val.to_bits(), want_val.to_bits(), "{}: b_act={b_act} argmax val", w.name);

                let want_tk = topk_f32_fast(&logits, 8);
                let got_tk =
                    apply_gguf_col_quant_topk_fast(&w, &x1, ScaleQuantMode::ColMaxNorm7, b_act, 8).unwrap();
                assert_eq!(got_tk.len(), want_tk.len());
                for ((gi, gv), (wi, wv)) in got_tk.iter().zip(&want_tk) {
                    assert_eq!(gi, wi);
                    assert_eq!(gv.to_bits(), wv.to_bits());
                }
            }
            let fp_logits = apply_gguf_fp32_rows_fast(&w, &x1, 1).unwrap();
            let (wi, wv) = argmax_f32_fast(&fp_logits);
            let (gi, gv) = apply_gguf_fp32_argmax_fast(&w, &x1).unwrap();
            assert_eq!(gi, wi);
            assert_eq!(gv.to_bits(), wv.to_bits());
            let want_tk = topk_f32_fast(&fp_logits, 5);
            let got_tk = apply_gguf_fp32_topk_fast(&w, &x1, 5).unwrap();
            assert_eq!(got_tk.len(), want_tk.len());
            for ((gi, gv), (wi, wv)) in got_tk.iter().zip(&want_tk) {
                assert_eq!(gi, wi);
                assert_eq!(gv.to_bits(), wv.to_bits());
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
            let pat = 0x9249_2492u32;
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

    #[test]
    #[ignore = "benchmark: 151,936 x {2048, 5120} GGUF PTQ1_0 quantized lm_head (< 3 ms/tok)"]
    fn bench_gguf_ptq1_lm_head_151936() {
        let mut seed = 0x1519_3600u64;
        for &(label, k) in &[("2B", 2048usize), ("27B", 5120usize)] {
            let n = 151_936usize;
            let kb = k / PTQ1_0_BLOCK_ELEMS;
            let mut raw = vec![0u8; n * kb * PTQ1_0_BLOCK_BYTES];
            let mut blk_pat = [0u8; PTQ1_0_BLOCK_BYTES];
            for j in 0..26 {
                blk_pat[j] = ((j * 37 + 13) & 0xff) as u8;
            }
            blk_pat[26..28].copy_from_slice(&0x2C00u16.to_le_bytes());
            for chunk in raw.chunks_exact_mut(PTQ1_0_BLOCK_BYTES) {
                chunk.copy_from_slice(&blk_pat);
            }
            let w = GgufWeightView {
                name: label,
                k,
                n,
                quant: GgufWeightQuant::Ptq1_0,
                raw_blocks: &raw,
            };
            let x = synth_x(k, &mut seed);
            for b_act in [8u8, 10u8] {
                let _ = apply_gguf_col_quant_argmax_fast(&w, &x, ScaleQuantMode::ColMaxNorm7, b_act).unwrap();
                let ms_full = (0..7)
                    .map(|_| {
                        let t = std::time::Instant::now();
                        let y = std::hint::black_box(
                            apply_gguf_col_quant_rows_fast(&w, &x, 1, ScaleQuantMode::ColMaxNorm7, b_act).unwrap(),
                        );
                        let _ = std::hint::black_box(y[0]);
                        t.elapsed().as_secs_f64() * 1e3
                    })
                    .fold(f64::INFINITY, f64::min);
                let ms_argmax = (0..7)
                    .map(|_| {
                        let t = std::time::Instant::now();
                        let r = std::hint::black_box(
                            apply_gguf_col_quant_argmax_fast(&w, &x, ScaleQuantMode::ColMaxNorm7, b_act).unwrap(),
                        );
                        let _ = std::hint::black_box(r.0);
                        t.elapsed().as_secs_f64() * 1e3
                    })
                    .fold(f64::INFINITY, f64::min);
                eprintln!(
                    "BENCH bonsai-model GGUF PTQ1_0 {label} ({n}x{k}) b_act={b_act}: full={ms_full:.2}ms | argmax={ms_argmax:.2}ms"
                );
            }
            let ms_fp = (0..5)
                .map(|_| {
                    let t = std::time::Instant::now();
                    let r = std::hint::black_box(apply_gguf_fp32_argmax_fast(&w, &x).unwrap());
                    let _ = std::hint::black_box(r.0);
                    t.elapsed().as_secs_f64() * 1e3
                })
                .fold(f64::INFINITY, f64::min);
            eprintln!("BENCH bonsai-model GGUF PTQ1_0 {label} ({n}x{k}) fp32_argmax={ms_fp:.2}ms");
        }
    }
}
