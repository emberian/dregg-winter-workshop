// SPDX-License-Identifier: AGPL-3.0-or-later
//! Thin adapter over [`bonsai_model::fast_lm_head`] binding `dreggference-node`'s
//! [`BonsaiPtq1Weight`], [`ScaleQuantMode`], and [`InferenceError`] onto the single-source
//! SIMD/streaming `PTQ1_0` + `Q4_0` LM-head kernels in `bonsai-model`.

pub use bonsai_model::fast_lm_head::{argmax_f32_fast, topk_f32_fast};
pub(crate) use bonsai_model::fast_lm_head::f16_to_f32_fast;

use bonsai_model::fast_lm_head::{
    apply_gguf_col_quant_argmax_fast, apply_gguf_col_quant_rows_fast,
    apply_gguf_col_quant_topk_fast, apply_gguf_fp32_argmax_fast, apply_gguf_fp32_rows_fast,
    apply_gguf_fp32_topk_fast, GgufWeightQuant, GgufWeightView,
    ScaleQuantMode as BonsaiScaleQuantMode,
};

use crate::bonsai_engine::{BonsaiPtq1Weight, BonsaiWeightQuant};
use crate::gguf_import::ScaleQuantMode;
use crate::inference::InferenceError;

#[inline]
fn as_weight_view(weight: &BonsaiPtq1Weight) -> GgufWeightView<'_> {
    GgufWeightView {
        name: &weight.name,
        k: weight.k,
        n: weight.n,
        quant: match weight.quant {
            BonsaiWeightQuant::Ptq1_0 => GgufWeightQuant::Ptq1_0,
            BonsaiWeightQuant::Q4_0 => GgufWeightQuant::Q4_0,
        },
        raw_blocks: &weight.raw_blocks,
    }
}

#[inline]
fn to_bonsai_scale_mode(mode: ScaleQuantMode) -> BonsaiScaleQuantMode {
    match mode {
        ScaleQuantMode::ColMaxNorm7 => BonsaiScaleQuantMode::ColMaxNorm7,
        ScaleQuantMode::ColMaxNorm8 => BonsaiScaleQuantMode::ColMaxNorm8,
        ScaleQuantMode::ColSharedExp(m) => BonsaiScaleQuantMode::ColSharedExp(m),
    }
}

/// Cache-tiled, multi-threaded SIMD FP32 matmul `Y = X * W^T` (`rows x n`) for `PTQ1_0` and `Q4_0`
/// without materializing an FP32 weight matrix.
pub fn apply_fp32_rows_fast(
    weight: &BonsaiPtq1Weight,
    x: &[f32],
    rows: usize,
) -> Result<Vec<f32>, InferenceError> {
    apply_gguf_fp32_rows_fast(&as_weight_view(weight), x, rows).map_err(InferenceError::Gguf)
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
    apply_gguf_col_quant_rows_fast(
        &as_weight_view(weight),
        x,
        rows,
        to_bonsai_scale_mode(mode),
        b_act,
    )
    .map_err(InferenceError::Gguf)
}

/// Fused single-pass quantized `lm_head` (`rows == 1`) + greedy argmax with zero logit-vector
/// allocation (`100%` bit-identical to `argmax_f32_fast(&apply_col_quant_rows_fast(...))`).
pub fn apply_col_quant_argmax_fast(
    weight: &BonsaiPtq1Weight,
    x: &[f32],
    mode: ScaleQuantMode,
    b_act: u8,
) -> Result<(u32, f32), InferenceError> {
    apply_gguf_col_quant_argmax_fast(&as_weight_view(weight), x, to_bonsai_scale_mode(mode), b_act)
        .map_err(InferenceError::Gguf)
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
    apply_gguf_col_quant_topk_fast(
        &as_weight_view(weight),
        x,
        to_bonsai_scale_mode(mode),
        b_act,
        top_k,
    )
    .map_err(InferenceError::Gguf)
}

/// Fused single-pass FP32 `lm_head` (`rows == 1`) + greedy argmax (zero full-vocab logit allocation).
pub fn apply_fp32_argmax_fast(
    weight: &BonsaiPtq1Weight,
    x: &[f32],
) -> Result<(u32, f32), InferenceError> {
    apply_gguf_fp32_argmax_fast(&as_weight_view(weight), x).map_err(InferenceError::Gguf)
}

/// Fused single-pass FP32 `lm_head` (`rows == 1`) + top-K selection (zero full-vocab logit allocation).
pub fn apply_fp32_topk_fast(
    weight: &BonsaiPtq1Weight,
    x: &[f32],
    top_k: usize,
) -> Result<Vec<(u32, f32)>, InferenceError> {
    apply_gguf_fp32_topk_fast(&as_weight_view(weight), x, top_k).map_err(InferenceError::Gguf)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gguf_import::{
        decode_q4_0_block, quantize_activations_absmax, quantize_q4_0_columns, Q4_0_BLOCK_BYTES,
        Q4_0_BLOCK_ELEMS,
    };

    fn next_u64(s: &mut u64) -> u64 {
        *s = s
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        *s
    }

    fn synth_q4_0_weight(name: &str, k: usize, n: usize, seed: &mut u64) -> BonsaiPtq1Weight {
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
        BonsaiPtq1Weight {
            name: name.to_string(),
            k,
            n,
            rotated: false,
            quant: BonsaiWeightQuant::Q4_0,
            raw_blocks: raw,
        }
    }

    fn synth_x(len: usize, seed: &mut u64) -> Vec<f32> {
        (0..len)
            .map(|_| (((next_u64(seed) >> 40) as f32) / ((1u32 << 24) as f32)) * 6.0 - 3.0)
            .collect()
    }

    #[test]
    fn q4_0_adapter_matches_gguf_import_quantize_q4_0_columns_bit_exact() {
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
}
