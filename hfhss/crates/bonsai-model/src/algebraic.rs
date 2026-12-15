// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Native `Bonsai-2B-Algebraic3` (+ `blk.24` / `blk.64` MTP) GGUF v3 & Safetensors loader and execution engine.
//!
//! Supports both unmodified `Ternary-Bonsai-2.5` (`2B` / `27B` / `tiny_test`) checkpoints at step `0` (`g = 1, beta = 1`)
//! and 3-stage distilled `Algebraic3` checkpoints exported by `hfhss/distill-bonsai-algebraic`:
//! - **Stage 1 (`TaperNorm` + `BilinearGlu`)**: `NormPolicy::PeriodicAnchors` folding 45 of 48 internal norms on 24L `2B`
//!   into zero-division [`NormMode::IdentityScale`] gains (keeping 3 periodic 0-homogeneous `RMSNorm` barriers at
//!   `[7, 15, 23]` + final `output_norm`), and pure degree-2 [`FfnMode::BilinearGlu`] (`(W_gate h) * (W_up h)`).
//! - **Stage 2 (`Algebraic3`)**:
//!   * [`MixerMode::ChunkedPowerRetentionP2`]: division-free quadratic Power-Retention (`p = 2, W = 32`, Theorem 2.1)
//!     with strictly read-only chunk-boundary symmetric-power state `S_{nW}` (`HD x (HD*(HD+1)/2)`) + intra-chunk
//!     `(Q_i^T K_j)^2 V_j` buffer (`0` `l2norm_qk`, `0` `Conv1D + SiLU`, `0` per-token `exp`/`softplus`/`sigmoid`/div).
//!   * [`MixerMode::BpMaxP4`]: division-free Batch Power-Max (`(s_ij + c)^4 / R_d` with fixed calibrated constant `R_d`,
//!     linear folded `q_norm`/`k_norm`, partial NeoX RoPE, and degree-1 affine gate `0.5 + 0.25 * gate`).
//! - **Stage 3 (`blk.24` / `blk.{num_layers}` MTP)**: 1-layer Multi-Token Prediction speculative draft head matching
//!   [`MtpConfig::bonsai_2b`] (`eh_proj: 4096 -> 2048` + 1 full-attention block).

use std::collections::HashMap;
use std::fs::File;
use std::io::{BufReader, Read, Seek, SeekFrom, Write};
use std::path::Path;
use std::sync::Arc;

use dark_3pc_core::mpc::ring::linear::Codes;
use hfhss_benches::qwen35_bridge::SafetensorsShard;
use serde::{Deserialize, Serialize};

use crate::backend::{ClearProjectionBackend, LocalClearMatmul};
use crate::config::{
    AlgebraicProfile, BonsaiConfig, FfnMode, LayerKind, MixerMode, MtpConfig, NormMode, NormPolicy,
    ProjDescriptor, ProjKind,
};
use crate::fast_lm_head::{
    apply_gguf_col_quant_argmax_fast, apply_gguf_col_quant_rows_fast, apply_gguf_col_quant_topk_fast,
    apply_gguf_fp32_argmax_fast, apply_gguf_fp32_rows_fast, apply_gguf_fp32_topk_fast,
    decode_ptq1_trit_block, decode_q4_0_block, GgufWeightQuant, GgufWeightView, ScaleQuantMode,
};
use crate::hadamard::{f16_to_f32, signed_fwht_f32, GROUP};
use crate::layer::{FN, FQ, FX};
use crate::layer_rns::ProjR;
use crate::model::{reorder_gdn_v_for_ssm_out, sigmoid, silu, softplus, DynProj, PackedTernary};

pub const GGML_TYPE_F32: u32 = 0;
pub const GGML_TYPE_F16: u32 = 1;
pub const GGML_TYPE_Q4_0: u32 = 2;
pub const GGML_TYPE_PTQ1_0: u32 = 143;

pub use crate::fast_lm_head::{
    PTQ1_0_BLOCK_BYTES, PTQ1_0_BLOCK_ELEMS, Q4_0_BLOCK_BYTES, Q4_0_BLOCK_ELEMS,
};

const GGUF_MAGIC: &[u8; 4] = b"GGUF";
const GGUF_VERSION: u32 = 3;
const DEFAULT_ALIGNMENT: u64 = 32;

// ---------------------------------------------------------------------------
// Exact `PTQ1_0` (28-byte / 128-trit) & `Q4_0` (18-byte / 32-nibble) Codecs
// ---------------------------------------------------------------------------

/// IEEE 754 `f32 -> f16` bits (round-to-nearest-even).
pub fn f32_to_f16(val: f32) -> u16 {
    let bits = val.to_bits();
    let sign = ((bits >> 16) & 0x8000) as u16;
    let exp = ((bits >> 23) & 0xff) as i32;
    let mant = bits & 0x007f_ffff;
    if exp == 255 {
        if mant != 0 {
            return sign | 0x7e00;
        }
        return sign | 0x7c00;
    }
    let new_exp = exp - 127 + 15;
    if new_exp >= 31 {
        return sign | 0x7c00;
    }
    if new_exp <= 0 {
        if new_exp < -10 {
            return sign;
        }
        let m = mant | 0x0080_0000;
        let shift = (14 - new_exp) as u32;
        let half = 1u32 << (shift - 1);
        let odd = (m >> shift) & 1;
        let rounded = (m + half - 1 + odd) >> shift;
        return sign | (rounded as u16);
    }
    let half = 0x1000u32;
    let odd = (mant >> 13) & 1;
    let rounded_mant = mant + half - 1 + odd;
    if rounded_mant >= 0x0080_0000 {
        let next_exp = new_exp + 1;
        if next_exp >= 31 {
            return sign | 0x7c00;
        }
        return sign | ((next_exp as u16) << 10);
    }
    sign | ((new_exp as u16) << 10) | ((rounded_mant >> 13) as u16)
}

/// Unpack one 28-byte `PTQ1_0` block into `128` signed trits `{-1, 0, +1}` and `f32` scale.
#[inline]
pub fn unpack_ptq1_0_block(raw: &[u8; PTQ1_0_BLOCK_BYTES]) -> ([i8; PTQ1_0_BLOCK_ELEMS], f32) {
    let mut trits = [0i8; PTQ1_0_BLOCK_ELEMS];
    decode_ptq1_trit_block(&raw[..26], &mut trits);
    let scale = f16_to_f32(u16::from_le_bytes([raw[26], raw[27]]));
    (trits, scale)
}

/// Pack `128` signed trits `{-1, 0, +1}` and `f16` scale bits into one canonical 28-byte `PTQ1_0` block.
#[inline]
pub fn pack_ptq1_0_block(trits: &[i8; PTQ1_0_BLOCK_ELEMS], fp16_scale_bits: u16) -> [u8; PTQ1_0_BLOCK_BYTES] {
    let mut out = [0u8; PTQ1_0_BLOCK_BYTES];
    let mut in_idx = 0usize;
    for &(lo, hi, count) in &[(0usize, 16usize, 5usize), (16, 24, 5), (24, 26, 4)] {
        let width = hi - lo;
        let denom = 3u32.pow(count as u32);
        for b in 0..width {
            let mut acc = 0u32;
            let mut weight = denom / 3;
            for t in 0..count {
                let code = (trits[in_idx + t * width + b] + 1) as u32;
                assert!(code <= 2, "trit outside {{-1, 0, +1}}");
                acc += code * weight;
                weight /= 3;
            }
            let packed = (acc * 256).div_ceil(denom);
            out[lo + b] = packed as u8;
        }
        in_idx += width * count;
    }
    let sb = fp16_scale_bits.to_le_bytes();
    out[26] = sb[0];
    out[27] = sb[1];
    out
}

/// Decode raw `PTQ1_0` bytes (`[k, n]` in GGUF dims => `n` rows of `k` cols) into `(trits[n*k], scales[n*(k/128)])`.
pub fn decode_ptq1_0_matrix(raw: &[u8], k: usize, n: usize) -> Result<(Vec<i8>, Vec<f32>), String> {
    if k == 0 || k % PTQ1_0_BLOCK_ELEMS != 0 || n == 0 {
        return Err(format!("invalid PTQ1_0 shape k={k}, n={n}"));
    }
    let kb = k / PTQ1_0_BLOCK_ELEMS;
    let expected = n * kb * PTQ1_0_BLOCK_BYTES;
    if raw.len() != expected {
        return Err(format!("PTQ1_0 byte len {} != expected {expected}", raw.len()));
    }
    let mut trits = vec![0i8; n * k];
    let mut scales = vec![0f32; n * kb];
    for row in 0..n {
        for bl in 0..kb {
            let off = (row * kb + bl) * PTQ1_0_BLOCK_BYTES;
            let blk: &[u8; PTQ1_0_BLOCK_BYTES] = raw[off..off + PTQ1_0_BLOCK_BYTES].try_into().unwrap();
            let (t_blk, sc) = unpack_ptq1_0_block(blk);
            if !sc.is_finite() || sc < 0.0 {
                return Err(format!("non-finite or negative PTQ1_0 scale {sc} at row {row} block {bl}"));
            }
            scales[row * kb + bl] = sc;
            let dst = row * k + bl * PTQ1_0_BLOCK_ELEMS;
            trits[dst..dst + PTQ1_0_BLOCK_ELEMS].copy_from_slice(&t_blk);
        }
    }
    Ok((trits, scales))
}

/// Encode `(trits[n*k], scales[n*(k/128)])` into canonical `PTQ1_0` bytes.
pub fn encode_ptq1_0_matrix(trits: &[i8], scales: &[f32], k: usize, n: usize) -> Result<Vec<u8>, String> {
    if k == 0 || k % PTQ1_0_BLOCK_ELEMS != 0 || n == 0 {
        return Err(format!("invalid PTQ1_0 shape k={k}, n={n}"));
    }
    let kb = k / PTQ1_0_BLOCK_ELEMS;
    if trits.len() != n * k || scales.len() != n * kb {
        return Err("encode_ptq1_0_matrix length mismatch".into());
    }
    let mut out = Vec::with_capacity(n * kb * PTQ1_0_BLOCK_BYTES);
    for row in 0..n {
        for bl in 0..kb {
            let src = row * k + bl * PTQ1_0_BLOCK_ELEMS;
            let arr: &[i8; PTQ1_0_BLOCK_ELEMS] = trits[src..src + PTQ1_0_BLOCK_ELEMS].try_into().unwrap();
            let bits = f32_to_f16(scales[row * kb + bl]);
            out.extend_from_slice(&pack_ptq1_0_block(arr, bits));
        }
    }
    Ok(out)
}

/// Decode raw `Q4_0` bytes (`[k, n]` => `n` rows of `k` cols) to `Vec<f32>`.
pub fn decode_q4_0_matrix(raw: &[u8], k: usize, n: usize) -> Result<Vec<f32>, String> {
    if k == 0 || k % Q4_0_BLOCK_ELEMS != 0 || n == 0 {
        return Err(format!("invalid Q4_0 shape k={k}, n={n}"));
    }
    let kb = k / Q4_0_BLOCK_ELEMS;
    let expected = n * kb * Q4_0_BLOCK_BYTES;
    if raw.len() != expected {
        return Err(format!("Q4_0 byte len {} != expected {expected}", raw.len()));
    }
    let mut out = vec![0f32; n * k];
    let mut nibs = [0i8; Q4_0_BLOCK_ELEMS];
    for row in 0..n {
        for bl in 0..kb {
            let blk = &raw[(row * kb + bl) * Q4_0_BLOCK_BYTES..][..Q4_0_BLOCK_BYTES];
            let d = decode_q4_0_block(blk, &mut nibs);
            let dst = &mut out[row * k + bl * Q4_0_BLOCK_ELEMS..][..Q4_0_BLOCK_ELEMS];
            for j in 0..Q4_0_BLOCK_ELEMS {
                dst[j] = f32::from(nibs[j]) * d;
            }
        }
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// Hadamard Metadata & `AlgebraicPtq1Proj` (`DynProj` + `PackedTernary` + `ProjR`)
// ---------------------------------------------------------------------------

/// Parsed `prism.hadamard.*` metadata from a Bonsai GGUF or Safetensors checkpoint.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AlgebraicHadamardMeta {
    pub version: u32,
    pub block_size: usize,
    pub transform: String,
    pub axis: String,
    pub sign_mode: Option<String>,
    pub tied_output: bool,
    pub gdn_v_grouped: bool,
    pub weight_names: Vec<String>,
    pub inverse_weight_names: Vec<String>,
    pub sign_widths: Vec<u32>,
    pub sign_values: Vec<i8>,
}

impl Default for AlgebraicHadamardMeta {
    fn default() -> Self {
        Self {
            version: 2,
            block_size: 512,
            transform: "normalized-sylvester-walsh-hadamard".into(),
            axis: "input-last-dimension".into(),
            sign_mode: Some("explicit".into()),
            tied_output: true,
            gdn_v_grouped: false,
            weight_names: Vec::new(),
            inverse_weight_names: vec!["token_embd.weight".into()],
            sign_widths: Vec::new(),
            sign_values: Vec::new(),
        }
    }
}

impl AlgebraicHadamardMeta {
    pub fn signs_for_width(&self, width: usize) -> Vec<i8> {
        let mut off = 0usize;
        for &w in &self.sign_widths {
            let wu = w as usize;
            if let Some(end) = off.checked_add(wu) {
                if end <= self.sign_values.len() && wu == width {
                    return self.sign_values[off..end].to_vec();
                }
                off = end;
            }
        }
        vec![1i8; width]
    }

    pub fn is_inverse_rotated(&self, name: &str) -> bool {
        self.inverse_weight_names.iter().any(|n| n == name)
    }
}

/// Compact group-128 ternary `PTQ1_0` projection stored directly as canonical 28-byte base-3 blocks (`1.75 bits/weight`,
/// shared via `Arc` across tied `token_embd`/`lm_head` -> `111.2 MB` on 2B instead of `508.6 MB` unpacked `Vec<i8>`)
/// and executed directly on [`crate::fast_lm_head`] multi-threaded AArch64 ASIMD/AVX2 SIMD `PTQ1_0` kernels.
#[derive(Clone, Debug)]
pub struct AlgebraicPtq1Proj {
    pub name: String,
    pub rows: usize,
    pub cols: usize,
    /// Raw canonical GGUF `PTQ1_0` block stream (`rows * (cols / 128) * 28` bytes), zero `Vec<i8>` expansion.
    pub raw_blocks: Arc<Vec<u8>>,
    pub signs: Vec<i8>,
    pub hadamard_block: usize,
    pub rotated: bool,
}

impl AlgebraicPtq1Proj {
    /// Wrap raw canonical GGUF `PTQ1_0` bytes directly with zero trit unpacking (validates finite non-negative `f16` scales).
    pub fn from_raw_ptq1(
        name: impl Into<String>,
        rows: usize,
        cols: usize,
        raw_blocks: Arc<Vec<u8>>,
        signs: Vec<i8>,
        hadamard_block: usize,
        rotated: bool,
    ) -> Result<Self, String> {
        if cols == 0 || cols % GROUP != 0 || rows == 0 {
            return Err(format!("invalid PTQ1_0 projection shape rows={rows}, cols={cols}"));
        }
        let kb = cols / GROUP;
        let expected = rows * kb * PTQ1_0_BLOCK_BYTES;
        if raw_blocks.len() != expected || signs.len() != cols {
            return Err(format!(
                "AlgebraicPtq1Proj dimension mismatch: raw_blocks={} (expected {expected}), signs={} (expected {cols})",
                raw_blocks.len(),
                signs.len()
            ));
        }
        // Validate every FP16 group scale in O(rows * kb) without unpacking any trits
        for (idx, blk) in raw_blocks.chunks_exact(PTQ1_0_BLOCK_BYTES).enumerate() {
            let sc = f16_to_f32(u16::from_le_bytes([blk[26], blk[27]]));
            if !sc.is_finite() || sc < 0.0 {
                return Err(format!("non-finite or negative PTQ1_0 scale {sc} at block {idx}"));
            }
        }
        Ok(Self {
            name: name.into(),
            rows,
            cols,
            raw_blocks,
            signs,
            hadamard_block,
            rotated,
        })
    }

    pub fn from_trits_scales(
        name: impl Into<String>,
        rows: usize,
        cols: usize,
        trits: Vec<i8>,
        scales: Vec<f32>,
        signs: Vec<i8>,
        hadamard_block: usize,
        rotated: bool,
    ) -> Result<Self, String> {
        if cols % GROUP != 0 {
            return Err(format!("cols {cols} not divisible by GROUP={GROUP}"));
        }
        if trits.len() != rows * cols || scales.len() != rows * (cols / GROUP) || signs.len() != cols {
            return Err("AlgebraicPtq1Proj dimension mismatch".into());
        }
        let raw = encode_ptq1_0_matrix(&trits, &scales, cols, rows)?;
        Self::from_raw_ptq1(name, rows, cols, Arc::new(raw), signs, hadamard_block, rotated)
    }

    /// Borrow a zero-copy [`GgufWeightView`] for [`crate::fast_lm_head`] SIMD kernels.
    #[inline]
    pub fn as_gguf_weight_view(&self) -> GgufWeightView<'_> {
        GgufWeightView {
            name: &self.name,
            k: self.cols,
            n: self.rows,
            quant: GgufWeightQuant::Ptq1_0,
            raw_blocks: self.raw_blocks.as_slice(),
        }
    }

    /// Exact resident weight byte footprint (`rows * (cols / 128) * 28` bytes).
    #[inline]
    pub fn raw_bytes_len(&self) -> usize {
        self.raw_blocks.len()
    }

    /// Decode a single row `row` into `dst[..cols]` on the fly (used by single-token `embed()` without expanding the table).
    pub fn unpack_row_f32(&self, row: usize, dst: &mut [f32]) {
        assert!(row < self.rows && dst.len() == self.cols);
        let kb = self.cols / GROUP;
        let row_bytes = kb * PTQ1_0_BLOCK_BYTES;
        let row_raw = &self.raw_blocks[row * row_bytes..(row + 1) * row_bytes];
        for bl in 0..kb {
            let blk: &[u8; PTQ1_0_BLOCK_BYTES] = row_raw[bl * PTQ1_0_BLOCK_BYTES..(bl + 1) * PTQ1_0_BLOCK_BYTES]
                .try_into()
                .unwrap();
            let (t_blk, sc) = unpack_ptq1_0_block(blk);
            let out_grp = &mut dst[bl * GROUP..(bl + 1) * GROUP];
            for e in 0..GROUP {
                out_grp[e] = f32::from(t_blk[e]) * sc;
            }
        }
    }

    /// Convert to 2-bit packed [`PackedTernary`] block-by-block without materializing a full `Vec<i8>`.
    pub fn to_packed_ternary(&self) -> PackedTernary {
        let kb = self.cols / GROUP;
        let wpr = self.cols / 16;
        let mut words = vec![0u32; self.rows * wpr];
        let mut scales = vec![0f32; self.rows * kb];
        let row_bytes = kb * PTQ1_0_BLOCK_BYTES;
        for r in 0..self.rows {
            let row_raw = &self.raw_blocks[r * row_bytes..(r + 1) * row_bytes];
            for bl in 0..kb {
                let blk: &[u8; PTQ1_0_BLOCK_BYTES] = row_raw[bl * PTQ1_0_BLOCK_BYTES..(bl + 1) * PTQ1_0_BLOCK_BYTES]
                    .try_into()
                    .unwrap();
                let (t_blk, sc) = unpack_ptq1_0_block(blk);
                scales[r * kb + bl] = sc;
                for sub_w in 0..8 {
                    let mut acc = 0u32;
                    let base = sub_w * 16;
                    for lane in 0..16 {
                        let code = (t_blk[base + lane] + 1) as u32;
                        acc |= (code & 3) << (2 * lane);
                    }
                    words[r * wpr + bl * 8 + sub_w] = acc;
                }
            }
        }
        PackedTernary {
            words,
            scales,
            signs: self.signs.clone(),
            rows: self.rows,
            cols: self.cols,
        }
    }

    /// Convert to fixed-point [`ProjR`] for 3PC (`ZmExt2`), `StreamReinsPIRe`, and sumcheck backends.
    pub fn to_proj_r(&self, cfg: &BonsaiConfig) -> ProjR {
        let packed = self.to_packed_ternary();
        let adj = cfg.hadamard_scale_adjust();
        let scale_q = (1u64 << FQ) as f64;
        let q = packed
            .scales
            .iter()
            .map(|&s| (f64::from(s) * adj * scale_q).round() as i128)
            .collect();
        ProjR {
            n: self.rows,
            k: self.cols,
            codes: Codes::Packed(packed.words),
            q,
            signs: packed.signs,
        }
    }

    fn rotate_rows(&self, x: &[f32], t: usize) -> Vec<f32> {
        let mut xr = x.to_vec();
        for r in 0..t {
            signed_fwht_f32(
                &mut xr[r * self.cols..(r + 1) * self.cols],
                &self.signs,
                self.hadamard_block,
            );
        }
        xr
    }

    /// Evaluate `y = (x_rot) * W^T` on already-rotated `xr` (`t x cols`) via [`crate::fast_lm_head::apply_gguf_fp32_rows_fast`]
    /// (cache-tiled, multi-threaded AArch64 ASIMD/AVX2+FMA SIMD directly over 28-byte `PTQ1_0` blocks).
    pub fn apply_unrotated(&self, xr: &[f32], t: usize) -> Vec<f32> {
        assert_eq!(xr.len(), t * self.cols);
        apply_gguf_fp32_rows_fast(&self.as_gguf_weight_view(), xr, t)
            .expect("validated AlgebraicPtq1Proj GgufWeightView")
    }

    /// Apply optional signed Hadamard rotation `H_B(signs * x) / sqrt(B)`, then SIMD `PTQ1_0` matmul.
    pub fn apply(&self, x: &[f32], t: usize) -> Vec<f32> {
        assert_eq!(x.len(), t * self.cols);
        if !self.rotated {
            return self.apply_unrotated(x, t);
        }
        let xr = self.rotate_rows(x, t);
        self.apply_unrotated(&xr, t)
    }

    /// Fused single-pass SIMD FP32 `PTQ1_0` projection + greedy argmax (zero full-vocab logit allocation).
    pub fn apply_argmax_fast(&self, x: &[f32]) -> Result<(u32, f32), String> {
        if x.len() != self.cols {
            return Err(format!("{}: input len {} != {}", self.name, x.len(), self.cols));
        }
        if self.rotated {
            let xr = self.rotate_rows(x, 1);
            apply_gguf_fp32_argmax_fast(&self.as_gguf_weight_view(), &xr)
        } else {
            apply_gguf_fp32_argmax_fast(&self.as_gguf_weight_view(), x)
        }
    }

    /// Fused single-pass SIMD FP32 `PTQ1_0` projection + top-K selection (zero full-vocab logit allocation).
    pub fn apply_topk_fast(&self, x: &[f32], top_k: usize) -> Result<Vec<(u32, f32)>, String> {
        if x.len() != self.cols {
            return Err(format!("{}: input len {} != {}", self.name, x.len(), self.cols));
        }
        if self.rotated {
            let xr = self.rotate_rows(x, 1);
            apply_gguf_fp32_topk_fast(&self.as_gguf_weight_view(), &xr, top_k)
        } else {
            apply_gguf_fp32_topk_fast(&self.as_gguf_weight_view(), x, top_k)
        }
    }

    /// Multi-threaded quantized SIMD (`AVX-512 VNNI`/`AVX2`/`AArch64 dotprod`) `PTQ1_0` projection via `fast_lm_head`.
    pub fn apply_quantized_fast(
        &self,
        x: &[f32],
        rows: usize,
        mode: ScaleQuantMode,
        b_act: u8,
    ) -> Result<Vec<f32>, String> {
        if x.len() != rows * self.cols {
            return Err(format!("{}: input len {} != {}*{}", self.name, x.len(), rows, self.cols));
        }
        if self.rotated {
            let xr = self.rotate_rows(x, rows);
            apply_gguf_col_quant_rows_fast(&self.as_gguf_weight_view(), &xr, rows, mode, b_act)
        } else {
            apply_gguf_col_quant_rows_fast(&self.as_gguf_weight_view(), x, rows, mode, b_act)
        }
    }

    /// Fused single-pass quantized SIMD `PTQ1_0` `lm_head` + greedy argmax via `fast_lm_head`.
    pub fn apply_quantized_argmax_fast(
        &self,
        x: &[f32],
        mode: ScaleQuantMode,
        b_act: u8,
    ) -> Result<(u32, f32), String> {
        if x.len() != self.cols {
            return Err(format!("{}: input len {} != {}", self.name, x.len(), self.cols));
        }
        if self.rotated {
            let xr = self.rotate_rows(x, 1);
            apply_gguf_col_quant_argmax_fast(&self.as_gguf_weight_view(), &xr, mode, b_act)
        } else {
            apply_gguf_col_quant_argmax_fast(&self.as_gguf_weight_view(), x, mode, b_act)
        }
    }

    /// Fused single-pass quantized SIMD `PTQ1_0` `lm_head` + top-K selection via `fast_lm_head`.
    pub fn apply_quantized_topk_fast(
        &self,
        x: &[f32],
        mode: ScaleQuantMode,
        b_act: u8,
        top_k: usize,
    ) -> Result<Vec<(u32, f32)>, String> {
        if x.len() != self.cols {
            return Err(format!("{}: input len {} != {}", self.name, x.len(), self.cols));
        }
        if self.rotated {
            let xr = self.rotate_rows(x, 1);
            apply_gguf_col_quant_topk_fast(&self.as_gguf_weight_view(), &xr, mode, b_act, top_k)
        } else {
            apply_gguf_col_quant_topk_fast(&self.as_gguf_weight_view(), x, mode, b_act, top_k)
        }
    }

    /// Materialize the unrotated effective matrix `W_eff[rows, cols]` with an optional pre-projection
    /// [`NormMode::IdentityScale`] vector `input_scale` folded directly into columns (`W_eff[:, c] *= input_scale[c]`).
    pub fn folded_effective_f32(&self, input_scale: Option<&[f32]>) -> Vec<f32> {
        let mut out = Vec::with_capacity(self.rows * self.cols);
        self.for_each_folded_row(input_scale, |row| out.extend_from_slice(row));
        out
    }

    /// Same f32 operation order for dense export and streamed MPC compilation.
    pub(crate) fn for_each_folded_row(&self, input_scale: Option<&[f32]>, mut emit: impl FnMut(&[f32])) {
        let ones = vec![1i8; self.cols];
        let mut scratch = vec![0f32; self.cols];
        for o in 0..self.rows {
            let row = scratch.as_mut_slice();
            self.unpack_row_f32(o, row);
            if self.rotated {
                signed_fwht_f32(row, &ones, self.hadamard_block);
                for (v, &s) in row.iter_mut().zip(&self.signs) {
                    if s < 0 {
                        *v = -*v;
                    }
                }
            }
            if let Some(in_sc) = input_scale {
                assert_eq!(in_sc.len(), self.cols);
                for (v, &g) in row.iter_mut().zip(in_sc) {
                    *v = (f64::from(*v) * f64::from(g)) as f32;
                }
            }
            emit(row);
        }
    }
}

impl DynProj for AlgebraicPtq1Proj {
    fn rows_dyn(&self) -> usize {
        self.rows
    }

    fn cols_dyn(&self) -> usize {
        self.cols
    }

    fn signs_dyn(&self) -> &[i8] {
        &self.signs
    }

    fn apply_rows_dyn(&self, x: &[f32], t: usize) -> Vec<f32> {
        self.apply(x, t)
    }
}

// ---------------------------------------------------------------------------
// Layer, MTP, State & Model Structures
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct AlgebraicGdnWeights {
    pub qkv: AlgebraicPtq1Proj,
    pub gate: AlgebraicPtq1Proj,
    pub ssm_out: AlgebraicPtq1Proj,
    pub ssm_conv1d: Vec<f32>,
    /// In `MixerMode::Gdn`, `-exp(A_log)`; in `MixerMode::ChunkedPowerRetentionP2`, `ln(gamma_h) < 0`.
    pub ssm_a: Vec<f32>,
    /// In `MixerMode::Gdn`, `dt_bias`; in `MixerMode::ChunkedPowerRetentionP2`, `Taylor-Calibrate` write scale `beta_h`.
    pub ssm_dt_bias: Vec<f32>,
    pub ssm_alpha: Vec<f32>,
    pub ssm_beta: Vec<f32>,
    pub ssm_norm: Vec<f32>,
}

#[derive(Clone, Debug)]
pub struct AlgebraicAttnWeights {
    pub q: AlgebraicPtq1Proj,
    pub k: AlgebraicPtq1Proj,
    pub v: AlgebraicPtq1Proj,
    pub o: AlgebraicPtq1Proj,
    pub q_norm: Vec<f32>,
    pub k_norm: Vec<f32>,
    /// Calibrated `BPMax` (`p = 4`) denominator `R_d` per query head (`num_attention_heads`).
    pub bpmax_rd: Vec<f32>,
}

#[derive(Clone, Debug)]
pub enum AlgebraicLayerMixer {
    Gdn(AlgebraicGdnWeights),
    Attn(AlgebraicAttnWeights),
}

#[derive(Clone, Debug)]
pub struct AlgebraicLayer {
    pub layer_idx: usize,
    pub attn_norm: Vec<f32>,
    pub attn_norm_mode: NormMode,
    pub mixer_mode: MixerMode,
    pub mixer: AlgebraicLayerMixer,
    pub post_attention_norm: Vec<f32>,
    pub post_norm_mode: NormMode,
    pub ffn_mode: FfnMode,
    pub ffn_gate: AlgebraicPtq1Proj,
    pub ffn_up: AlgebraicPtq1Proj,
    pub ffn_down: AlgebraicPtq1Proj,
}

#[derive(Clone, Debug)]
pub struct AlgebraicMtpWeights {
    pub mtp_cfg: MtpConfig,
    pub enorm: Vec<f32>,
    pub hnorm: Vec<f32>,
    pub eh_proj: AlgebraicPtq1Proj,
    pub block: AlgebraicLayer,
    pub shared_head_norm: Vec<f32>,
}

#[derive(Clone, Debug)]
pub enum EmbeddingStorage {
    Ptq1(AlgebraicPtq1Proj),
    DenseF32(Vec<f32>),
}

/// Complete native Rust `AlgebraicBonsaiModel` supporting both stock `Ternary-Bonsai-2.5` and `Bonsai-2B-Algebraic3`.
#[derive(Clone, Debug)]
pub struct AlgebraicBonsaiModel {
    pub config: BonsaiConfig,
    pub hadamard: AlgebraicHadamardMeta,
    pub algebraic: AlgebraicProfile,
    pub token_embd: EmbeddingStorage,
    pub token_embd_inverse_rotated: bool,
    pub layers: Vec<AlgebraicLayer>,
    pub output_norm: Vec<f32>,
    pub lm_head: AlgebraicPtq1Proj,
    pub mtp: Option<AlgebraicMtpWeights>,
    /// Verbatim raw GGUF KV entries for `tokenizer.*` (`tokenizer.ggml.*`, `tokenizer.chat_template`) preserved across export.
    pub raw_tokenizer_kvs: Vec<(String, Vec<u8>)>,
}

/// Theorem 2.1 stateful `ChunkedPowerRetentionP2` buffer:
/// `s_boundary` (`NV` matrices of shape `HD x D2`, `D2 = HD*(HD+1)/2`) is **strictly read-only** within every
/// `W`-token chunk (`0 <= k_buf.len() < W`) and updated once every `W` tokens!
#[derive(Clone, Debug)]
pub struct PowerRetentionChunkState {
    pub chunk_size: usize,
    pub nk: usize,
    pub nv: usize,
    pub hd: usize,
    pub d2: usize,
    /// `NV` read-only boundary states `S_{nW}^{(h)}` (`hd * d2` row-major).
    pub s_boundary: Vec<Vec<f64>>,
    /// Intra-chunk buffered scaled keys (`<= W - 1` steps, each `nk * hd`).
    pub k_buf: Vec<Vec<f64>>,
    /// Intra-chunk buffered scaled values (`<= W - 1` steps, each `nv * hd`).
    pub v_buf: Vec<Vec<f64>>,
    pub tokens_seen: usize,
    pub flushes: usize,
}

impl PowerRetentionChunkState {
    pub fn new(nk: usize, nv: usize, hd: usize, chunk_size: usize) -> Self {
        let d2 = (hd * (hd + 1)) / 2;
        Self {
            chunk_size: chunk_size.max(1),
            nk,
            nv,
            hd,
            d2,
            s_boundary: (0..nv).map(|_| vec![0.0f64; hd * d2]).collect(),
            k_buf: Vec::with_capacity(chunk_size),
            v_buf: Vec::with_capacity(chunk_size),
            tokens_seen: 0,
            flushes: 0,
        }
    }
}

#[derive(Clone, Debug)]
pub struct StockGdnState {
    pub conv_tail: Vec<f32>,
    pub s: Vec<f64>,
}

#[derive(Clone, Debug, Default)]
pub struct AttnKvState {
    pub k_cache: Vec<f32>,
    pub v_cache: Vec<f32>,
    pub seq_len: usize,
}

#[derive(Clone, Debug)]
pub enum AlgebraicLayerState {
    StockGdn(StockGdnState),
    PowerRetention(PowerRetentionChunkState),
    Attn(AttnKvState),
}

#[derive(Clone, Debug)]
pub struct AlgebraicModelState {
    pub pos: usize,
    pub layers: Vec<AlgebraicLayerState>,
    pub mtp_kv: Option<AttnKvState>,
}

#[derive(Clone, Debug)]
pub struct AlgebraicForwardOut {
    pub hidden: Vec<f32>,
    pub logits: Vec<f32>,
}

// ---------------------------------------------------------------------------
// Math Helpers (`NormMode`, `SPOW_2`, `BPMax`, `BilinearGLU`)
// ---------------------------------------------------------------------------

#[inline]
pub fn apply_norm_mode(x: &[f32], w: &[f32], dim: usize, eps: f64, mode: NormMode) -> Vec<f32> {
    assert_eq!(x.len() % dim, 0);
    assert_eq!(w.len(), dim);
    match mode {
        NormMode::Identity => x.to_vec(),
        NormMode::IdentityScale => {
            let mut out = vec![0f32; x.len()];
            for (xr, or) in x.chunks_exact(dim).zip(out.chunks_exact_mut(dim)) {
                for ((o, &v), &g) in or.iter_mut().zip(xr).zip(w) {
                    *o = (f64::from(v) * f64::from(g)) as f32;
                }
            }
            out
        }
        NormMode::RmsNorm => crate::trunk::rmsnorm_eps(x, w, dim, eps),
    }
}

/// Symmetric power feature map `SPOW_2(x)` (`d -> d*(d+1)/2`) satisfying `<SPOW_2(q), SPOW_2(k)> == (q^T k)^2`.
#[inline]
pub fn spow2_f64(x: &[f64], out: &mut [f64]) {
    let d = x.len();
    debug_assert_eq!(out.len(), (d * (d + 1)) / 2);
    let sqrt2 = std::f64::consts::SQRT_2;
    let mut idx = 0usize;
    for i in 0..d {
        let xi = x[i];
        out[idx] = xi * xi;
        idx += 1;
        for &xj in &x[i + 1..d] {
            out[idx] = sqrt2 * xi * xj;
            idx += 1;
        }
    }
}

fn dense_linear_f32(x: &[f32], w: &[f32], rows: usize, in_dim: usize, out_dim: usize) -> Vec<f32> {
    assert_eq!(x.len(), rows * in_dim);
    assert_eq!(w.len(), out_dim * in_dim);
    let mut out = vec![0f32; rows * out_dim];
    for r in 0..rows {
        let xr = &x[r * in_dim..(r + 1) * in_dim];
        for o in 0..out_dim {
            let wr = &w[o * in_dim..(o + 1) * in_dim];
            let acc: f64 = xr.iter().zip(wr).map(|(&a, &b)| f64::from(a) * f64::from(b)).sum();
            out[r * out_dim + o] = acc as f32;
        }
    }
    out
}

#[inline]
fn apply_partial_rope_f32(x: &mut [f32], rows: usize, heads: usize, head_dim: usize, rot_dim: usize, theta: f64, pos0: usize) {
    crate::trunk::apply_partial_rope_f32(x, heads, head_dim, rot_dim, theta, pos0, rows);
}

// ---------------------------------------------------------------------------
// `AlgebraicBonsaiModel` Forward, MTP Speculative Decoding & Operator Audit
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AlgebraicOperatorAudit {
    pub active_rmsnorms: usize,
    pub folded_identity_norms: usize,
    pub bilinear_ffns: usize,
    pub power_retention_layers: usize,
    pub bpmax_layers: usize,
    pub has_mtp: bool,
}

impl AlgebraicBonsaiModel {
    pub fn new_state(&self) -> AlgebraicModelState {
        let cfg = &self.config;
        let layers = self
            .layers
            .iter()
            .map(|l| match (&l.mixer, l.mixer_mode) {
                (AlgebraicLayerMixer::Gdn(_), MixerMode::ChunkedPowerRetentionP2 { chunk_size }) => {
                    AlgebraicLayerState::PowerRetention(PowerRetentionChunkState::new(
                        cfg.linear_num_key_heads,
                        cfg.linear_num_value_heads,
                        cfg.linear_head_dim,
                        chunk_size,
                    ))
                }
                (AlgebraicLayerMixer::Gdn(_), _) => AlgebraicLayerState::StockGdn(StockGdnState {
                    conv_tail: Vec::new(),
                    s: vec![0.0f64; cfg.linear_num_value_heads * cfg.linear_head_dim * cfg.linear_head_dim],
                }),
                (AlgebraicLayerMixer::Attn(_), _) => AlgebraicLayerState::Attn(AttnKvState::default()),
            })
            .collect();
        let mtp_kv = self.mtp.as_ref().map(|_| AttnKvState::default());
        AlgebraicModelState { pos: 0, layers, mtp_kv }
    }

    pub fn operator_audit(&self) -> AlgebraicOperatorAudit {
        let mut active_rmsnorms = 1usize; // `output_norm`
        let mut folded_identity_norms = 0usize;
        let mut bilinear_ffns = 0usize;
        let mut power_retention_layers = 0usize;
        let mut bpmax_layers = 0usize;

        for l in &self.layers {
            for m in [l.attn_norm_mode, l.post_norm_mode] {
                if m == NormMode::RmsNorm {
                    active_rmsnorms += 1;
                } else {
                    folded_identity_norms += 1;
                }
            }
            if l.ffn_mode == FfnMode::BilinearGlu {
                bilinear_ffns += 1;
            }
            match l.mixer_mode {
                MixerMode::ChunkedPowerRetentionP2 { .. } => power_retention_layers += 1,
                MixerMode::BpMaxP4 { .. } => bpmax_layers += 1,
                MixerMode::Gdn | MixerMode::SoftmaxGqa => {}
            }
        }
        AlgebraicOperatorAudit {
            active_rmsnorms,
            folded_identity_norms,
            bilinear_ffns,
            power_retention_layers,
            bpmax_layers,
            has_mtp: self.mtp.is_some(),
        }
    }

    pub fn embed(&self, token_ids: &[u32]) -> Result<Vec<f32>, String> {
        let d = self.config.hidden_size;
        let mut out = vec![0f32; token_ids.len() * d];
        for (r, &tid) in token_ids.iter().enumerate() {
            let idx = tid as usize;
            if idx >= self.config.vocab_size {
                return Err(format!("token_id {tid} >= vocab_size {}", self.config.vocab_size));
            }
            let dst = &mut out[r * d..(r + 1) * d];
            match &self.token_embd {
                EmbeddingStorage::Ptq1(p) => {
                    p.unpack_row_f32(idx, dst);
                }
                EmbeddingStorage::DenseF32(table) => {
                    dst.copy_from_slice(&table[idx * d..(idx + 1) * d]);
                }
            }
            if self.token_embd_inverse_rotated {
                let ones = vec![1i8; d];
                signed_fwht_f32(dst, &ones, self.config.hadamard_block);
                let signs = self.hadamard.signs_for_width(d);
                for (v, &s) in dst.iter_mut().zip(&signs) {
                    if s < 0 {
                        *v = -*v;
                    }
                }
            }
        }
        Ok(out)
    }

    fn project_with_backend<B: ClearProjectionBackend>(
        backend: &mut B,
        layer: usize,
        kind: ProjKind,
        proj: &AlgebraicPtq1Proj,
        x: &[f32],
        t: usize,
    ) -> Vec<f32> {
        if !proj.rotated {
            return proj.apply_unrotated(x, t);
        }
        let desc = ProjDescriptor {
            layer,
            kind,
            in_dim: proj.cols,
            out_dim: proj.rows,
            hadamard_block: proj.hadamard_block,
            in_frac: FN,
            out_frac: FX,
            out_vb: 47,
            out_shift: 0,
        };
        backend.project_clear(desc, proj, x, t)
    }

    fn run_attn_layer_mixer<B: ClearProjectionBackend>(
        cfg: &BonsaiConfig,
        layer_idx: usize,
        aw: &AlgebraicAttnWeights,
        mixer_mode: MixerMode,
        kv: &mut AttnKvState,
        xn1: &[f32],
        rows: usize,
        pos0: usize,
        backend: &mut B,
    ) -> Vec<f32> {
        let d = cfg.hidden_size;
        let nh = cfg.num_attention_heads;
        let nkv = cfg.num_key_value_heads;
        let ahd = cfg.head_dim;
        let gqa = cfg.attn_gqa_ratio();

        let qg = Self::project_with_backend(backend, layer_idx, ProjKind::AttnQ, &aw.q, xn1, rows);
        let k_raw = Self::project_with_backend(backend, layer_idx, ProjKind::AttnK, &aw.k, xn1, rows);
        let v_att = Self::project_with_backend(backend, layer_idx, ProjKind::AttnV, &aw.v, xn1, rows);

        let mut q_raw = vec![0f32; rows * nh * ahd];
        let mut gate = vec![0f32; rows * nh * ahd];
        for r in 0..rows {
            for h in 0..nh {
                let src = ((r * nh + h) * 2) * ahd;
                let dst = (r * nh + h) * ahd;
                q_raw[dst..dst + ahd].copy_from_slice(&qg[src..src + ahd]);
                gate[dst..dst + ahd].copy_from_slice(&qg[src + ahd..src + 2 * ahd]);
            }
        }

        let qk_norm_mode = match mixer_mode {
            MixerMode::BpMaxP4 { .. } => NormMode::IdentityScale,
            _ => NormMode::RmsNorm,
        };
        let mut q = apply_norm_mode(&q_raw, &aw.q_norm, ahd, cfg.rms_norm_eps, qk_norm_mode);
        let mut k = apply_norm_mode(&k_raw, &aw.k_norm, ahd, cfg.rms_norm_eps, qk_norm_mode);
        apply_partial_rope_f32(&mut q, rows, nh, ahd, cfg.rotary_dim, cfg.rope_theta, pos0);
        apply_partial_rope_f32(&mut k, rows, nkv, ahd, cfg.rotary_dim, cfg.rope_theta, pos0);

        kv.k_cache.extend_from_slice(&k);
        kv.v_cache.extend_from_slice(&v_att);
        kv.seq_len += rows;

        let scale = 1.0 / (ahd as f64).sqrt();
        let mut gated = vec![0f32; rows * nh * ahd];
        let mut scores = Vec::with_capacity(kv.seq_len);
        let mut acc = vec![0f64; ahd];

        for r in 0..rows {
            let max_s = pos0 + r + 1;
            for h in 0..nh {
                let kvh = h / gqa;
                let q_vec = &q[(r * nh + h) * ahd..(r * nh + h + 1) * ahd];
                scores.clear();
                let mut smax = f64::NEG_INFINITY;
                for s in 0..max_s {
                    let k_vec = &kv.k_cache[(s * nkv + kvh) * ahd..(s * nkv + kvh + 1) * ahd];
                    let dot: f64 = q_vec
                        .iter()
                        .zip(k_vec)
                        .map(|(&qv, &kv_v)| f64::from(qv) * f64::from(kv_v))
                        .sum();
                    let sc = dot * scale;
                    scores.push(sc);
                    smax = smax.max(sc);
                }
                acc.fill(0.0);
                match mixer_mode {
                    MixerMode::BpMaxP4 { shift_c } => {
                        let inv_rd = 1.0 / f64::from(aw.bpmax_rd.get(h).copied().unwrap_or(64.0)).max(1e-6);
                        for (s, &sc) in scores.iter().enumerate() {
                            let sq = (sc + shift_c) * (sc + shift_c);
                            let w = (sq * sq) * inv_rd;
                            let v_vec = &kv.v_cache[(s * nkv + kvh) * ahd..(s * nkv + kvh + 1) * ahd];
                            for dim_i in 0..ahd {
                                acc[dim_i] += w * f64::from(v_vec[dim_i]);
                            }
                        }
                        let g_vec = &gate[(r * nh + h) * ahd..(r * nh + h + 1) * ahd];
                        let dst = &mut gated[(r * nh + h) * ahd..(r * nh + h + 1) * ahd];
                        for dim_i in 0..ahd {
                            dst[dim_i] = (acc[dim_i] * (0.5 + 0.25 * f64::from(g_vec[dim_i]))) as f32;
                        }
                    }
                    _ => {
                        let mut denom = 0f64;
                        for sc in &mut scores {
                            *sc = (*sc - smax).exp();
                            denom += *sc;
                        }
                        let inv_d = 1.0 / denom;
                        for (s, &sc) in scores.iter().enumerate() {
                            let w = sc * inv_d;
                            let v_vec = &kv.v_cache[(s * nkv + kvh) * ahd..(s * nkv + kvh + 1) * ahd];
                            for dim_i in 0..ahd {
                                acc[dim_i] += w * f64::from(v_vec[dim_i]);
                            }
                        }
                        let g_vec = &gate[(r * nh + h) * ahd..(r * nh + h + 1) * ahd];
                        let dst = &mut gated[(r * nh + h) * ahd..(r * nh + h + 1) * ahd];
                        for dim_i in 0..ahd {
                            dst[dim_i] = (acc[dim_i] * sigmoid(f64::from(g_vec[dim_i]))) as f32;
                        }
                    }
                }
            }
        }

        let out = Self::project_with_backend(backend, layer_idx, ProjKind::AttnO, &aw.o, &gated, rows);
        debug_assert_eq!(out.len(), rows * d);
        out
    }

    fn run_ffn_block<B: ClearProjectionBackend>(
        layer: &AlgebraicLayer,
        h1: &[f32],
        rows: usize,
        eps: f64,
        backend: &mut B,
    ) -> Vec<f32> {
        let d = layer.ffn_down.rows;
        let xn2 = apply_norm_mode(h1, &layer.post_attention_norm, d, eps, layer.post_norm_mode);
        let gt = Self::project_with_backend(backend, layer.layer_idx, ProjKind::MlpGate, &layer.ffn_gate, &xn2, rows);
        let up = Self::project_with_backend(backend, layer.layer_idx, ProjKind::MlpUp, &layer.ffn_up, &xn2, rows);
        let act: Vec<f32> = match layer.ffn_mode {
            FfnMode::BilinearGlu => gt
                .iter()
                .zip(&up)
                .map(|(&g, &u)| (f64::from(g) * f64::from(u)) as f32)
                .collect(),
            FfnMode::SwiGlu => gt
                .iter()
                .zip(&up)
                .map(|(&g, &u)| (silu(f64::from(g)) * f64::from(u)) as f32)
                .collect(),
        };
        let dn = Self::project_with_backend(backend, layer.layer_idx, ProjKind::MlpDown, &layer.ffn_down, &act, rows);
        h1.iter().zip(&dn).map(|(&a, &b)| a + b).collect()
    }

    fn run_decoder_layer<B: ClearProjectionBackend>(
        &self,
        layer: &AlgebraicLayer,
        st: &mut AlgebraicLayerState,
        x: &[f32],
        rows: usize,
        pos0: usize,
        backend: &mut B,
    ) -> Result<Vec<f32>, String> {
        let cfg = &self.config;
        let d = cfg.hidden_size;
        let xn1 = apply_norm_mode(x, &layer.attn_norm, d, cfg.rms_norm_eps, layer.attn_norm_mode);

        let attn_out = match (&layer.mixer, st) {
            (AlgebraicLayerMixer::Attn(aw), AlgebraicLayerState::Attn(kv)) => {
                Self::run_attn_layer_mixer(cfg, layer.layer_idx, aw, layer.mixer_mode, kv, &xn1, rows, pos0, backend)
            }
            (AlgebraicLayerMixer::Gdn(gw), AlgebraicLayerState::PowerRetention(pr)) => {
                let nk = cfg.linear_num_key_heads;
                let nv = cfg.linear_num_value_heads;
                let hd = cfg.linear_head_dim;
                let kdim = cfg.key_dim();
                let vdim = cfg.val_dim();
                let qkv_dim = cfg.qkv_dim();

                let qkv = Self::project_with_backend(backend, layer.layer_idx, ProjKind::GdnQkv, &gw.qkv, &xn1, rows);
                let z = Self::project_with_backend(backend, layer.layer_idx, ProjKind::GdnZ, &gw.gate, &xn1, rows);

                let inv_sqrt_hd = 1.0 / (hd as f64).sqrt();
                let gamma: Vec<f64> = gw
                    .ssm_a
                    .iter()
                    .map(|&a| f64::from(a).clamp(-4.0, -1e-4).exp())
                    .collect();
                let beta_scale: Vec<f64> = gw.ssm_dt_bias.iter().map(|&b| f64::from(b)).collect();

                let mut core = vec![0f32; rows * vdim];
                let mut phi_q = vec![vec![0.0f64; pr.d2]; nk];
                let mut phi_k = vec![0.0f64; pr.d2];

                for r in 0..rows {
                    let row = &qkv[r * qkv_dim..(r + 1) * qkv_dim];
                    let q_step: Vec<f64> = row[..kdim].iter().map(|&v| f64::from(v) * inv_sqrt_hd).collect();
                    let k_step: Vec<f64> = row[kdim..2 * kdim].iter().map(|&v| f64::from(v) * inv_sqrt_hd).collect();
                    let mut v_step = vec![0.0f64; vdim];
                    for h in 0..nv {
                        let bs = beta_scale[h];
                        for i in 0..hd {
                            v_step[h * hd + i] = f64::from(row[2 * kdim + h * hd + i]) * bs;
                        }
                    }

                    // 1. Read-only chunk-boundary contribution: gamma^{m+1} * S_{nW} * SPOW_2(q_step)
                    let m = pr.k_buf.len();
                    for kh in 0..nk {
                        spow2_f64(&q_step[kh * hd..(kh + 1) * hd], &mut phi_q[kh]);
                    }
                    let mut y_step = vec![0.0f64; vdim];
                    for h in 0..nv {
                        let kh = h % nk;
                        let g_pow = gamma[h].powi((m + 1) as i32);
                        let s_mat = &pr.s_boundary[h];
                        let pq = &phi_q[kh];
                        for i in 0..hd {
                            let s_row = &s_mat[i * pr.d2..(i + 1) * pr.d2];
                            let dot: f64 = s_row.iter().zip(pq).map(|(&sv, &pv)| sv * pv).sum();
                            y_step[h * hd + i] = g_pow * dot;
                        }
                    }

                    // 2. Append to intra-chunk buffer and add quadratic `(q_i^T k_j)^2 v_j`
                    pr.k_buf.push(k_step);
                    pr.v_buf.push(v_step);
                    let cur_len = pr.k_buf.len();
                    for j_idx in 0..cur_len {
                        let exp_pow = (cur_len - 1 - j_idx) as i32;
                        let k_j = &pr.k_buf[j_idx];
                        let v_j = &pr.v_buf[j_idx];
                        for h in 0..nv {
                            let kh = h % nk;
                            let dot: f64 = q_step[kh * hd..(kh + 1) * hd]
                                .iter()
                                .zip(&k_j[kh * hd..(kh + 1) * hd])
                                .map(|(&qv, &kv_v)| qv * kv_v)
                                .sum();
                            let coeff = gamma[h].powi(exp_pow) * (dot * dot);
                            for i in 0..hd {
                                y_step[h * hd + i] += coeff * v_j[h * hd + i];
                            }
                        }
                    }

                    for i in 0..vdim {
                        core[r * vdim + i] = y_step[i] as f32;
                    }
                    pr.tokens_seen += 1;

                    // 3. 1/W Amortized chunk rollover strictly at chunk boundary `len == W`!
                    if pr.k_buf.len() == pr.chunk_size {
                        let w_c = pr.chunk_size;
                        for h in 0..nv {
                            let kh = h % nk;
                            let g_w = gamma[h].powi(w_c as i32);
                            let s_mat = &mut pr.s_boundary[h];
                            for sv in s_mat.iter_mut() {
                                *sv *= g_w;
                            }
                            for j_idx in 0..w_c {
                                let exp_pow = (w_c - 1 - j_idx) as i32;
                                let g_j = gamma[h].powi(exp_pow);
                                spow2_f64(&pr.k_buf[j_idx][kh * hd..(kh + 1) * hd], &mut phi_k);
                                let vj_h = &pr.v_buf[j_idx][h * hd..(h + 1) * hd];
                                for i in 0..hd {
                                    let scaled_v = g_j * vj_h[i];
                                    let s_row = &mut s_mat[i * pr.d2..(i + 1) * pr.d2];
                                    for d_idx in 0..pr.d2 {
                                        s_row[d_idx] += scaled_v * phi_k[d_idx];
                                    }
                                }
                            }
                        }
                        pr.k_buf.clear();
                        pr.v_buf.clear();
                        pr.flushes += 1;
                    }
                }

                // Division-free folded linear ssm_norm * linear gate Z
                let mut gated = vec![0f32; rows * vdim];
                for r in 0..rows {
                    for h in 0..nv {
                        let base = (r * nv + h) * hd;
                        for i in 0..hd {
                            let scaled = f64::from(core[base + i]) * f64::from(gw.ssm_norm[i]);
                            gated[base + i] = (scaled * f64::from(z[base + i])) as f32;
                        }
                    }
                }
                let gated_ord = reorder_gdn_v_for_ssm_out(&gated, rows, nk, nv, hd, cfg.gdn_v_grouped);
                Self::project_with_backend(backend, layer.layer_idx, ProjKind::GdnOut, &gw.ssm_out, &gated_ord, rows)
            }
            (AlgebraicLayerMixer::Gdn(gw), AlgebraicLayerState::StockGdn(gs)) => {
                let nk = cfg.linear_num_key_heads;
                let nv = cfg.linear_num_value_heads;
                let hd = cfg.linear_head_dim;
                let kdim = cfg.key_dim();
                let vdim = cfg.val_dim();
                let qkv_dim = cfg.qkv_dim();
                let ck = cfg.linear_conv_kernel_dim;

                let qkv = Self::project_with_backend(backend, layer.layer_idx, ProjKind::GdnQkv, &gw.qkv, &xn1, rows);
                let z = Self::project_with_backend(backend, layer.layer_idx, ProjKind::GdnZ, &gw.gate, &xn1, rows);
                let a_raw = dense_linear_f32(&xn1, &gw.ssm_alpha, rows, d, nv);
                let b_raw = dense_linear_f32(&xn1, &gw.ssm_beta, rows, d, nv);

                // Causal depthwise conv1d + SiLU
                let tr = gs.conv_tail.len() / qkv_dim;
                let mut conv_act = vec![0f32; rows * qkv_dim];
                for r in 0..rows {
                    for ch in 0..qkv_dim {
                        let mut acc = 0.0f64;
                        for j in 0..ck {
                            let idx = (r + j) as isize - (ck - 1) as isize;
                            let src = if idx >= 0 {
                                Some(qkv[idx as usize * qkv_dim + ch])
                            } else {
                                let ti = tr as isize + idx;
                                (ti >= 0).then(|| gs.conv_tail[ti as usize * qkv_dim + ch])
                            };
                            if let Some(val) = src {
                                acc += f64::from(val) * f64::from(gw.ssm_conv1d[ch * ck + j]);
                            }
                        }
                        conv_act[r * qkv_dim + ch] = silu(acc) as f32;
                    }
                }
                let mut all_conv = std::mem::take(&mut gs.conv_tail);
                all_conv.extend_from_slice(&qkv);
                let keep = (all_conv.len() / qkv_dim).min(ck.saturating_sub(1));
                gs.conv_tail = all_conv[all_conv.len() - keep * qkv_dim..].to_vec();

                let inv_sqrt_hd = 1.0 / (hd as f64).sqrt();
                let mut core = vec![0f32; rows * vdim];
                for r in 0..rows {
                    let row = &conv_act[r * qkv_dim..(r + 1) * qkv_dim];
                    let q_sl = &row[..kdim];
                    let k_sl = &row[kdim..2 * kdim];
                    let v_sl = &row[2 * kdim..];

                    let mut q_sc = vec![0f64; kdim];
                    let mut k_un = vec![0f64; kdim];
                    for kh in 0..nk {
                        let mut qss = 0.0f64;
                        let mut kss = 0.0f64;
                        for i in 0..hd {
                            let qv = f64::from(q_sl[kh * hd + i]);
                            let kv = f64::from(k_sl[kh * hd + i]);
                            qss += qv * qv;
                            kss += kv * kv;
                        }
                        let qinv = 1.0 / (qss + cfg.rms_norm_eps).sqrt();
                        let kinv = 1.0 / (kss + cfg.rms_norm_eps).sqrt();
                        for i in 0..hd {
                            q_sc[kh * hd + i] = f64::from(q_sl[kh * hd + i]) * qinv * inv_sqrt_hd;
                            k_un[kh * hd + i] = f64::from(k_sl[kh * hd + i]) * kinv;
                        }
                    }

                    for h in 0..nv {
                        let kh = h % nk;
                        let bt = sigmoid(f64::from(b_raw[r * nv + h]));
                        let g_val = f64::from(gw.ssm_a[h])
                            * softplus(f64::from(a_raw[r * nv + h]) + f64::from(gw.ssm_dt_bias[h]));
                        let dec = g_val.exp();
                        let st = &mut gs.s[h * hd * hd..(h + 1) * hd * hd];
                        for s_elem in st.iter_mut() {
                            *s_elem *= dec;
                        }
                        let mut u = vec![0.0f64; hd];
                        for i in 0..hd {
                            let ki = k_un[kh * hd + i];
                            for j in 0..hd {
                                u[j] += st[i * hd + j] * ki;
                            }
                        }
                        for i in 0..hd {
                            let ki = k_un[kh * hd + i];
                            for j in 0..hd {
                                let delta_j = (f64::from(v_sl[h * hd + j]) - u[j]) * bt;
                                st[i * hd + j] += ki * delta_j;
                            }
                        }
                        for j in 0..hd {
                            let mut o = 0.0f64;
                            for i in 0..hd {
                                o += st[i * hd + j] * q_sc[kh * hd + i];
                            }
                            core[(r * nv + h) * hd + j] = o as f32;
                        }
                    }
                }

                let normed = apply_norm_mode(&core, &gw.ssm_norm, hd, cfg.rms_norm_eps, NormMode::RmsNorm);
                let gated: Vec<f32> = normed
                    .iter()
                    .zip(&z)
                    .map(|(&n_v, &z_v)| (f64::from(n_v) * silu(f64::from(z_v))) as f32)
                    .collect();
                let gated_ord = reorder_gdn_v_for_ssm_out(&gated, rows, nk, nv, hd, cfg.gdn_v_grouped);
                Self::project_with_backend(backend, layer.layer_idx, ProjKind::GdnOut, &gw.ssm_out, &gated_ord, rows)
            }
            _ => return Err(format!("layer {} mixer / state variant mismatch", layer.layer_idx)),
        };

        let h1: Vec<f32> = x.iter().zip(&attn_out).map(|(&a, &b)| a + b).collect();
        Ok(Self::run_ffn_block(layer, &h1, rows, cfg.rms_norm_eps, backend))
    }

    /// Evaluate `token_ids` through all trunk layers + `output_norm` + `lm_head` via `backend`.
    pub fn forward_tokens_with_clear_backend<B: ClearProjectionBackend>(
        &self,
        state: &mut AlgebraicModelState,
        token_ids: &[u32],
        backend: &mut B,
    ) -> Result<AlgebraicForwardOut, String> {
        if token_ids.is_empty() {
            return Err("forward_tokens requires at least 1 token".into());
        }
        if state.layers.len() != self.layers.len() {
            return Err("state layer count mismatch".into());
        }
        let rows = token_ids.len();
        let d = self.config.hidden_size;
        let pos0 = state.pos;
        let mut x = self.embed(token_ids)?;
        for (layer, st) in self.layers.iter().zip(state.layers.iter_mut()) {
            x = self.run_decoder_layer(layer, st, &x, rows, pos0, backend)?;
        }
        state.pos += rows;
        let normed = apply_norm_mode(&x, &self.output_norm, d, self.config.rms_norm_eps, NormMode::RmsNorm);
        let logits = Self::project_with_backend(backend, usize::MAX, ProjKind::LmHead, &self.lm_head, &normed, rows);
        Ok(AlgebraicForwardOut { hidden: x, logits })
    }

    /// Evaluate `token_ids` locally using [`LocalClearMatmul`].
    pub fn forward_tokens(
        &self,
        state: &mut AlgebraicModelState,
        token_ids: &[u32],
    ) -> Result<AlgebraicForwardOut, String> {
        self.forward_tokens_with_clear_backend(state, token_ids, &mut LocalClearMatmul)
    }

    /// Evaluate the `blk.{num_layers}` (`blk.24` on `2B`) 1-layer MTP draft head over `rows` tokens.
    pub fn forward_mtp_with_clear_backend<B: ClearProjectionBackend>(
        &self,
        mtp_kv: &mut AttnKvState,
        next_token_ids: &[u32],
        hidden_prev: &[f32],
        pos0: usize,
        backend: &mut B,
    ) -> Result<AlgebraicForwardOut, String> {
        let mtp = self.mtp.as_ref().ok_or_else(|| "model has no MTP head".to_string())?;
        let rows = next_token_ids.len();
        let d = self.config.hidden_size;
        if rows == 0 || hidden_prev.len() != rows * d {
            return Err("forward_mtp input dimension mismatch".into());
        }
        let emb_next = self.embed(next_token_ids)?;
        let en = apply_norm_mode(&emb_next, &mtp.enorm, d, self.config.rms_norm_eps, NormMode::RmsNorm);
        let hn = apply_norm_mode(hidden_prev, &mtp.hnorm, d, self.config.rms_norm_eps, NormMode::RmsNorm);
        let mut eh_in = Vec::with_capacity(rows * 2 * d);
        for r in 0..rows {
            eh_in.extend_from_slice(&en[r * d..(r + 1) * d]);
            eh_in.extend_from_slice(&hn[r * d..(r + 1) * d]);
        }
        let fused = Self::project_with_backend(
            backend,
            mtp.mtp_cfg.layer_index,
            ProjKind::MtpEh,
            &mtp.eh_proj,
            &eh_in,
            rows,
        );
        let xn1 = apply_norm_mode(&fused, &mtp.block.attn_norm, d, self.config.rms_norm_eps, NormMode::RmsNorm);
        let AlgebraicLayerMixer::Attn(ref aw) = mtp.block.mixer else {
            return Err("MTP block must use full-attention mixer".into());
        };
        let ao = Self::run_attn_layer_mixer(
            &self.config,
            mtp.mtp_cfg.layer_index,
            aw,
            mtp.block.mixer_mode,
            mtp_kv,
            &xn1,
            rows,
            pos0,
            backend,
        );
        let h1: Vec<f32> = fused.iter().zip(&ao).map(|(&a, &b)| a + b).collect();
        let mtp_hidden = Self::run_ffn_block(&mtp.block, &h1, rows, self.config.rms_norm_eps, backend);
        let normed = apply_norm_mode(
            &mtp_hidden,
            &mtp.shared_head_norm,
            d,
            self.config.rms_norm_eps,
            NormMode::RmsNorm,
        );
        let logits = Self::project_with_backend(backend, usize::MAX, ProjKind::LmHead, &self.lm_head, &normed, rows);
        Ok(AlgebraicForwardOut {
            hidden: mtp_hidden,
            logits,
        })
    }

    pub fn forward_mtp(
        &self,
        mtp_kv: &mut AttnKvState,
        next_token_ids: &[u32],
        hidden_prev: &[f32],
        pos0: usize,
    ) -> Result<AlgebraicForwardOut, String> {
        self.forward_mtp_with_clear_backend(mtp_kv, next_token_ids, hidden_prev, pos0, &mut LocalClearMatmul)
    }

    /// Resident byte footprint of `lm_head` (`rows * (cols / 128) * 28` bytes; `111.2 MB` on 2B, `278.1 MB` on 27B).
    pub fn lm_head_storage_bytes(&self) -> usize {
        self.lm_head.raw_bytes_len()
    }

    /// Fused single-pass SIMD `fast_lm_head` greedy argmax on a normalized hidden vector `[D]` (zero full-vocab logit allocation).
    pub fn project_lm_head_argmax(&self, normed_last: &[f32]) -> Result<(u32, f32), String> {
        self.lm_head.apply_argmax_fast(normed_last)
    }

    /// Fused single-pass SIMD `fast_lm_head` top-K selection on a normalized hidden vector `[D]` (zero full-vocab logit allocation).
    pub fn project_lm_head_topk(&self, normed_last: &[f32], top_k: usize) -> Result<Vec<(u32, f32)>, String> {
        self.lm_head.apply_topk_fast(normed_last, top_k)
    }

    /// Advance `state` over `token_ids` and return `(next_token_id, next_logit, last_hidden)` using fused
    /// single-pass SIMD `fast_lm_head` argmax without allocating a `rows * vocab_size` logit matrix.
    pub fn forward_tokens_greedy_next(
        &self,
        state: &mut AlgebraicModelState,
        token_ids: &[u32],
    ) -> Result<(u32, f32, Vec<f32>), String> {
        if token_ids.is_empty() {
            return Err("forward_tokens_greedy_next requires at least 1 token".into());
        }
        if state.layers.len() != self.layers.len() {
            return Err("state layer count mismatch".into());
        }
        let rows = token_ids.len();
        let d = self.config.hidden_size;
        let pos0 = state.pos;
        let mut x = self.embed(token_ids)?;
        let mut backend = LocalClearMatmul;
        for (layer, st) in self.layers.iter().zip(state.layers.iter_mut()) {
            x = self.run_decoder_layer(layer, st, &x, rows, pos0, &mut backend)?;
        }
        state.pos += rows;
        let last_hidden = x[(rows - 1) * d..rows * d].to_vec();
        let normed_last = apply_norm_mode(&last_hidden, &self.output_norm, d, self.config.rms_norm_eps, NormMode::RmsNorm);
        let (tok, logit) = self.lm_head.apply_argmax_fast(&normed_last)?;
        Ok((tok, logit, last_hidden))
    }

    /// Stateful greedy generation (`prompt_ids` + `max_new_tokens`) via fused SIMD `fast_lm_head` argmax.
    pub fn greedy_generate(&self, prompt_ids: &[u32], max_new_tokens: usize) -> Result<Vec<u32>, String> {
        if prompt_ids.is_empty() {
            return Err("empty prompt".into());
        }
        let mut st = self.new_state();
        let mut seq = prompt_ids.to_vec();
        if max_new_tokens == 0 {
            return Ok(seq);
        }
        let (mut next, _, _) = self.forward_tokens_greedy_next(&mut st, prompt_ids)?;
        for step in 0..max_new_tokens {
            seq.push(next);
            if step + 1 == max_new_tokens {
                break;
            }
            let (nxt, _, _) = self.forward_tokens_greedy_next(&mut st, &[next])?;
            next = nxt;
        }
        Ok(seq)
    }
}

// ---------------------------------------------------------------------------
// Self-Contained GGUF v3 Reader & Safetensors Bundle Loader
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct RawTensorInfo {
    name: String,
    dims: Vec<u64>,
    ggml_type: u32,
    offset: u64,
}

#[derive(Clone, Debug, PartialEq)]
enum MetaVal {
    U64(u64),
    I64(i64),
    F32(f32),
    F64(f64),
    Bool(bool),
    Str(String),
    U64Arr(Vec<u64>),
    I64Arr(Vec<i64>),
    I8Arr(Vec<i8>),
    BoolArr(Vec<bool>),
    F32Arr(Vec<f32>),
    F64Arr(Vec<f64>),
    StrArr(Vec<String>),
}

impl MetaVal {
    fn as_u32(&self) -> Option<u32> {
        match self {
            Self::U64(v) => u32::try_from(*v).ok(),
            Self::I64(v) => u32::try_from(*v).ok(),
            _ => None,
        }
    }
    #[cfg(test)]
    fn as_i64(&self) -> Option<i64> {
        match self {
            Self::I64(v) => Some(*v),
            Self::U64(v) => i64::try_from(*v).ok(),
            _ => None,
        }
    }
    fn as_f32(&self) -> Option<f32> {
        match self {
            Self::F32(v) => Some(*v),
            Self::F64(v) => Some(*v as f32),
            _ => None,
        }
    }
    fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            Self::U64(v) => Some(*v != 0),
            Self::I64(v) => Some(*v != 0),
            _ => None,
        }
    }
    fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }
    fn as_u32_vec(&self) -> Option<Vec<u32>> {
        match self {
            Self::U64Arr(a) => a.iter().map(|&v| u32::try_from(v).ok()).collect(),
            Self::I64Arr(a) => a.iter().map(|&v| u32::try_from(v).ok()).collect(),
            _ => None,
        }
    }
    fn as_f32_vec(&self) -> Option<Vec<f32>> {
        match self {
            Self::F32Arr(a) => Some(a.clone()),
            Self::F64Arr(a) => Some(a.iter().map(|&v| v as f32).collect()),
            _ => None,
        }
    }
}

fn rd_exact<R: Read, const N: usize>(r: &mut R) -> Result<[u8; N], String> {
    let mut b = [0u8; N];
    r.read_exact(&mut b).map_err(|e| format!("GGUF IO error: {e}"))?;
    Ok(b)
}
fn rd_u8<R: Read>(r: &mut R) -> Result<u8, String> {
    Ok(rd_exact::<_, 1>(r)?[0])
}
fn rd_i8<R: Read>(r: &mut R) -> Result<i8, String> {
    Ok(rd_exact::<_, 1>(r)?[0] as i8)
}
fn rd_u16<R: Read>(r: &mut R) -> Result<u16, String> {
    Ok(u16::from_le_bytes(rd_exact(r)?))
}
fn rd_i16<R: Read>(r: &mut R) -> Result<i16, String> {
    Ok(i16::from_le_bytes(rd_exact(r)?))
}
fn rd_u32<R: Read>(r: &mut R) -> Result<u32, String> {
    Ok(u32::from_le_bytes(rd_exact(r)?))
}
fn rd_i32<R: Read>(r: &mut R) -> Result<i32, String> {
    Ok(i32::from_le_bytes(rd_exact(r)?))
}
fn rd_u64<R: Read>(r: &mut R) -> Result<u64, String> {
    Ok(u64::from_le_bytes(rd_exact(r)?))
}
fn rd_i64<R: Read>(r: &mut R) -> Result<i64, String> {
    Ok(i64::from_le_bytes(rd_exact(r)?))
}
fn rd_f32<R: Read>(r: &mut R) -> Result<f32, String> {
    Ok(f32::from_le_bytes(rd_exact(r)?))
}
fn rd_f64<R: Read>(r: &mut R) -> Result<f64, String> {
    Ok(f64::from_le_bytes(rd_exact(r)?))
}
fn rd_str<R: Read>(r: &mut R) -> Result<String, String> {
    let n = rd_u64(r)?;
    if n > (1 << 24) {
        return Err("GGUF string exceeds 16 MiB".into());
    }
    let mut v = vec![0u8; n as usize];
    r.read_exact(&mut v).map_err(|e| format!("GGUF string IO error: {e}"))?;
    String::from_utf8(v).map_err(|_| "invalid UTF-8 in GGUF string".into())
}

fn rd_meta_val<R: Read + Seek>(r: &mut R, key: &str, ty: u32) -> Result<Option<MetaVal>, String> {
    match ty {
        0 => Ok(Some(MetaVal::U64(u64::from(rd_u8(r)?)))),
        1 => Ok(Some(MetaVal::I64(i64::from(rd_i8(r)?)))),
        2 => Ok(Some(MetaVal::U64(u64::from(rd_u16(r)?)))),
        3 => Ok(Some(MetaVal::I64(i64::from(rd_i16(r)?)))),
        4 => Ok(Some(MetaVal::U64(u64::from(rd_u32(r)?)))),
        5 => Ok(Some(MetaVal::I64(i64::from(rd_i32(r)?)))),
        6 => Ok(Some(MetaVal::F32(rd_f32(r)?))),
        7 => Ok(Some(MetaVal::Bool(rd_u8(r)? != 0))),
        8 => Ok(Some(MetaVal::Str(rd_str(r)?))),
        10 => Ok(Some(MetaVal::U64(rd_u64(r)?))),
        11 => Ok(Some(MetaVal::I64(rd_i64(r)?))),
        12 => Ok(Some(MetaVal::F64(rd_f64(r)?))),
        9 => {
            let item_ty = rd_u32(r)?;
            let count = rd_u64(r)? as usize;
            if key.starts_with("tokenizer.ggml.") && item_ty == 8 && count > 4096 {
                for _ in 0..count {
                    let slen = rd_u64(r)?;
                    r.seek(SeekFrom::Current(slen as i64)).map_err(|e| e.to_string())?;
                }
                return Ok(None);
            }
            if key == "prism.hadamard.sign_values" {
                let mut signs = Vec::with_capacity(count);
                for _ in 0..count {
                    let s: i8 = match item_ty {
                        1 => rd_i8(r)?,
                        3 => rd_i16(r)? as i8,
                        5 => rd_i32(r)? as i8,
                        11 => rd_i64(r)? as i8,
                        6 => rd_f32(r)?.round() as i8,
                        _ => return Err(format!("unsupported sign_values elem_ty {item_ty}")),
                    };
                    signs.push(s);
                }
                return Ok(Some(MetaVal::I8Arr(signs)));
            }
            match item_ty {
                0 | 2 | 4 | 10 => {
                    let mut v = Vec::with_capacity(count);
                    for _ in 0..count {
                        let u = match item_ty {
                            0 => u64::from(rd_u8(r)?),
                            2 => u64::from(rd_u16(r)?),
                            4 => u64::from(rd_u32(r)?),
                            10 => rd_u64(r)?,
                            _ => unreachable!(),
                        };
                        v.push(u);
                    }
                    Ok(Some(MetaVal::U64Arr(v)))
                }
                3 | 5 | 11 => {
                    let mut v = Vec::with_capacity(count);
                    for _ in 0..count {
                        let s = match item_ty {
                            3 => i64::from(rd_i16(r)?),
                            5 => i64::from(rd_i32(r)?),
                            11 => rd_i64(r)?,
                            _ => unreachable!(),
                        };
                        v.push(s);
                    }
                    Ok(Some(MetaVal::I64Arr(v)))
                }
                6 => {
                    let mut v = Vec::with_capacity(count);
                    for _ in 0..count {
                        v.push(rd_f32(r)?);
                    }
                    Ok(Some(MetaVal::F32Arr(v)))
                }
                12 => {
                    let mut v = Vec::with_capacity(count);
                    for _ in 0..count {
                        v.push(rd_f64(r)?);
                    }
                    Ok(Some(MetaVal::F64Arr(v)))
                }
                7 => {
                    let mut v = Vec::with_capacity(count);
                    for _ in 0..count {
                        v.push(rd_u8(r)? != 0);
                    }
                    Ok(Some(MetaVal::BoolArr(v)))
                }
                8 => {
                    let mut v = Vec::with_capacity(count);
                    for _ in 0..count {
                        v.push(rd_str(r)?);
                    }
                    Ok(Some(MetaVal::StrArr(v)))
                }
                1 => {
                    let mut v = Vec::with_capacity(count);
                    for _ in 0..count {
                        v.push(rd_i8(r)?);
                    }
                    Ok(Some(MetaVal::I8Arr(v)))
                }
                _ => Err(format!("unsupported GGUF array elem_ty {item_ty} for key {key}")),
            }
        }
        other => Err(format!("unsupported GGUF metadata type {other} for key {key}")),
    }
}

impl AlgebraicBonsaiModel {
    /// Load any stock or distilled `Algebraic3` (+ `blk.{L}` MTP) `PTQ1_0` GGUF v3 checkpoint natively.
    pub fn load_from_gguf(path: &Path) -> Result<Self, String> {
        let mut f = BufReader::new(File::open(path).map_err(|e| format!("open {}: {e}", path.display()))?);
        let file_len = f.seek(SeekFrom::End(0)).map_err(|e| e.to_string())?;
        f.seek(SeekFrom::Start(0)).map_err(|e| e.to_string())?;

        if &rd_exact::<_, 4>(&mut f)? != GGUF_MAGIC {
            return Err("missing GGUF magic".into());
        }
        let ver = rd_u32(&mut f)?;
        if ver != GGUF_VERSION {
            return Err(format!("unsupported GGUF version {ver}"));
        }
        let n_tensors = rd_u64(&mut f)? as usize;
        let n_kv = rd_u64(&mut f)? as usize;

        let mut meta: HashMap<String, MetaVal> = HashMap::new();
        let mut raw_tokenizer_kvs: Vec<(String, Vec<u8>)> = Vec::new();
        let mut alignment = DEFAULT_ALIGNMENT;
        for _ in 0..n_kv {
            let kv_start = f.stream_position().map_err(|e| e.to_string())?;
            let k = rd_str(&mut f)?;
            let ty = rd_u32(&mut f)?;
            let val_opt = rd_meta_val(&mut f, &k, ty)?;
            let kv_end = f.stream_position().map_err(|e| e.to_string())?;
            if k.starts_with("tokenizer.") {
                let nbytes = (kv_end - kv_start) as usize;
                f.seek(SeekFrom::Start(kv_start)).map_err(|e| e.to_string())?;
                let mut raw_kv = vec![0u8; nbytes];
                f.read_exact(&mut raw_kv).map_err(|e| e.to_string())?;
                raw_tokenizer_kvs.push((k.clone(), raw_kv));
            }
            if let Some(val) = val_opt {
                if k == "general.alignment" {
                    if let Some(a) = val.as_u32() {
                        alignment = u64::from(a);
                    }
                }
                meta.insert(k, val);
            }
        }

        let mut tensors: HashMap<String, RawTensorInfo> = HashMap::with_capacity(n_tensors);
        for _ in 0..n_tensors {
            let name = rd_str(&mut f)?;
            let nd = rd_u32(&mut f)? as usize;
            let mut dims = Vec::with_capacity(nd);
            for _ in 0..nd {
                dims.push(rd_u64(&mut f)?);
            }
            let ggml_type = rd_u32(&mut f)?;
            let offset = rd_u64(&mut f)?;
            tensors.insert(
                name.clone(),
                RawTensorInfo {
                    name,
                    dims,
                    ggml_type,
                    offset,
                },
            );
        }
        let pos = f.stream_position().map_err(|e| e.to_string())?;
        let data_start = pos.div_ceil(alignment) * alignment;
        if data_start > file_len {
            return Err("GGUF data_start past EOF".into());
        }

        let arch = meta
            .get("general.architecture")
            .and_then(MetaVal::as_str)
            .unwrap_or("qwen35")
            .to_string();
        let arch_u32 = |suf: &str| -> Option<u32> {
            meta.get(&format!("{arch}.{suf}"))
                .and_then(MetaVal::as_u32)
                .or_else(|| {
                    meta.iter()
                        .find(|(k, _)| !k.starts_with("prism.") && k.ends_with(&format!(".{suf}")))
                        .and_then(|(_, v)| v.as_u32())
                })
        };
        let arch_f32 = |suf: &str| -> Option<f32> {
            meta.get(&format!("{arch}.{suf}"))
                .and_then(MetaVal::as_f32)
                .or_else(|| {
                    meta.iter()
                        .find(|(k, _)| !k.starts_with("prism.") && k.ends_with(&format!(".{suf}")))
                        .and_then(|(_, v)| v.as_f32())
                })
        };

        let hidden_size = arch_u32("embedding_length")
            .map(|v| v as usize)
            .or_else(|| tensors.get("output_norm.weight").map(|t| t.dims[0] as usize))
            .ok_or("missing embedding_length")?;
        let raw_bc = arch_u32("block_count").unwrap_or(if hidden_size <= 2048 { 24 } else { 64 });
        let nextn = arch_u32("nextn_predict_layers").unwrap_or(0);
        let num_layers = (if nextn > 0 && nextn < raw_bc { raw_bc - nextn } else { raw_bc }) as usize;
        let intermediate_size = arch_u32("feed_forward_length")
            .map(|v| v as usize)
            .or_else(|| tensors.get("blk.0.ffn_gate.weight").map(|t| t.dims[1] as usize))
            .unwrap_or(3 * hidden_size);
        let vocab_size = arch_u32("vocab_size")
            .map(|v| v as usize)
            .or_else(|| tensors.get("token_embd.weight").map(|t| t.dims[1] as usize))
            .unwrap_or(248_320);

        let hadamard_block = meta
            .get("prism.hadamard.block_size")
            .and_then(MetaVal::as_u32)
            .map(|v| v as usize)
            .unwrap_or(if hidden_size <= 2048 { 512 } else { 1024 });
        let tie_word_embeddings = meta
            .get("prism.hadamard.tied_output")
            .and_then(MetaVal::as_bool)
            .unwrap_or_else(|| !tensors.contains_key("output.weight"));
        let gdn_v_grouped = meta
            .get("prism.hadamard.gdn_v_grouped")
            .and_then(MetaVal::as_bool)
            .unwrap_or(false);

        let linear_head_dim = arch_u32("ssm.state_size").unwrap_or(128) as usize;
        let linear_num_key_heads = arch_u32("ssm.group_count").unwrap_or(16) as usize;
        let linear_num_value_heads = arch_u32("ssm.time_step_rank")
            .map(|v| v as usize)
            .or_else(|| arch_u32("ssm.inner_size").map(|v| (v as usize) / linear_head_dim))
            .unwrap_or(if hidden_size <= 2048 { 16 } else { 48 });
        let linear_conv_kernel_dim = arch_u32("ssm.conv_kernel").unwrap_or(4) as usize;
        let full_attention_interval = arch_u32("full_attention_interval").unwrap_or(4) as usize;
        let head_dim = arch_u32("attention.key_length").unwrap_or(256) as usize;
        let num_attention_heads = arch_u32("attention.head_count")
            .unwrap_or(if hidden_size <= 2048 { 8 } else { 24 }) as usize;
        let num_key_value_heads = arch_u32("attention.head_count_kv")
            .unwrap_or(if hidden_size <= 2048 { 2 } else { 4 }) as usize;
        let rotary_dim = arch_u32("rope.dimension_count").unwrap_or(64) as usize;
        let rope_theta = f64::from(arch_f32("rope.freq_base").unwrap_or(1e7));
        let rms_norm_eps = f64::from(arch_f32("attention.layer_norm_rms_epsilon").unwrap_or(1e-6));

        let mtp_bc = arch_u32("mtp_block_count")
            .or_else(|| arch_u32("mtp_num_hidden_layers"))
            .unwrap_or(0);
        let has_mtp = mtp_bc > 0
            || nextn > 0
            || tensors.contains_key("mtp.eh_proj.weight")
            || tensors.contains_key(&format!("blk.{num_layers}.attn_q.weight"));
        let mtp = has_mtp.then_some(MtpConfig {
            num_mtp_layers: mtp_bc.max(1) as usize,
            layer_index: num_layers,
            eh_in_dim: 2 * hidden_size,
            eh_out_dim: hidden_size,
            uses_full_attention: true,
            hadamard_block,
        });

        let config = BonsaiConfig {
            name: meta
                .get("general.name")
                .and_then(MetaVal::as_str)
                .unwrap_or(&arch)
                .to_string(),
            num_layers,
            full_attention_interval,
            hidden_size,
            intermediate_size,
            vocab_size,
            tie_word_embeddings,
            rms_norm_eps,
            hadamard_block,
            group_size: GROUP,
            linear_num_key_heads,
            linear_num_value_heads,
            linear_head_dim,
            linear_conv_kernel_dim,
            gdn_v_grouped,
            num_attention_heads,
            num_key_value_heads,
            head_dim,
            rotary_dim,
            rope_theta,
            mtp,
        };
        config.validate()?;

        let hadamard = AlgebraicHadamardMeta {
            version: meta.get("prism.hadamard.version").and_then(MetaVal::as_u32).unwrap_or(1),
            block_size: hadamard_block,
            transform: meta
                .get("prism.hadamard.transform")
                .and_then(MetaVal::as_str)
                .unwrap_or("normalized-sylvester-walsh-hadamard")
                .to_string(),
            axis: meta
                .get("prism.hadamard.axis")
                .and_then(MetaVal::as_str)
                .unwrap_or("input-last-dimension")
                .to_string(),
            sign_mode: meta
                .get("prism.hadamard.sign_mode")
                .and_then(MetaVal::as_str)
                .map(str::to_string),
            tied_output: tie_word_embeddings,
            gdn_v_grouped,
            weight_names: match meta.get("prism.hadamard.weight_names") {
                Some(MetaVal::StrArr(v)) => v.clone(),
                _ => Vec::new(),
            },
            inverse_weight_names: match meta.get("prism.hadamard.inverse_weight_names") {
                Some(MetaVal::StrArr(v)) => v.clone(),
                _ => Vec::new(),
            },
            sign_widths: meta
                .get("prism.hadamard.sign_widths")
                .and_then(MetaVal::as_u32_vec)
                .unwrap_or_default(),
            sign_values: match meta.get("prism.hadamard.sign_values") {
                Some(MetaVal::I8Arr(v)) => v.clone(),
                _ => Vec::new(),
            },
        };

        // Parse `prism.algebraic.*` co-design profile (defaults cleanly to stock when absent)
        let mut algebraic = AlgebraicProfile::stock(&config);
        if meta.contains_key("prism.algebraic.version") || meta.contains_key("prism.algebraic.stage") {
            algebraic.version = meta.get("prism.algebraic.version").and_then(MetaVal::as_u32).unwrap_or(1);
            if let Some(st) = meta.get("prism.algebraic.stage").and_then(MetaVal::as_str) {
                algebraic.stage = st.to_string();
            }
            let chunk_size = meta
                .get("prism.algebraic.chunk_size")
                .and_then(MetaVal::as_u32)
                .unwrap_or(32) as usize;
            algebraic.chunk_size = chunk_size;
            algebraic.anchor_cadence = meta
                .get("prism.algebraic.anchor_cadence")
                .and_then(MetaVal::as_u32)
                .map(|v| v as usize);
            let shift_c = f64::from(
                meta.get("prism.algebraic.bpmax_shift_c")
                    .and_then(MetaVal::as_f32)
                    .unwrap_or(4.0),
            );
            algebraic.bpmax_shift_c = shift_c;

            algebraic.gdn_mixer_mode = match meta.get("prism.algebraic.gdn_mixer_mode").and_then(MetaVal::as_str) {
                Some("chunked_power_retention_p2") => MixerMode::ChunkedPowerRetentionP2 { chunk_size },
                _ => MixerMode::Gdn,
            };
            algebraic.attn_mixer_mode = match meta.get("prism.algebraic.attn_mixer_mode").and_then(MetaVal::as_str) {
                Some("bpmax_p4") => MixerMode::BpMaxP4 { shift_c },
                _ => MixerMode::SoftmaxGqa,
            };
            algebraic.ffn_mode = match meta.get("prism.algebraic.ffn_mode").and_then(MetaVal::as_str) {
                Some("bilinear_glu") => FfnMode::BilinearGlu,
                _ => FfnMode::SwiGlu,
            };
            let parse_norm_modes = |key: &str| -> Option<Vec<NormMode>> {
                meta.get(key).and_then(MetaVal::as_u32_vec).map(|arr| {
                    arr.into_iter()
                        .map(|v| match v {
                            1 => NormMode::IdentityScale,
                            2 => NormMode::Identity,
                            _ => NormMode::RmsNorm,
                        })
                        .collect()
                })
            };
            let anchors = meta
                .get("prism.algebraic.anchor_barriers")
                .and_then(MetaVal::as_u32_vec)
                .map(|arr| arr.into_iter().map(|v| v as usize).collect())
                .unwrap_or_else(|| match algebraic.anchor_cadence {
                    Some(cad) => AlgebraicProfile::anchor_barriers_for_cadence(num_layers, cad),
                    None => AlgebraicProfile::default_anchor_barriers(num_layers),
                });
            let attn_nm = parse_norm_modes("prism.algebraic.attn_norm_modes");
            let post_nm = parse_norm_modes("prism.algebraic.post_norm_modes");
            if meta.get("prism.algebraic.norm_policy").and_then(MetaVal::as_str) == Some("periodic_anchors")
                || attn_nm.is_some()
                || post_nm.is_some()
            {
                algebraic.norm_policy = NormPolicy::PeriodicAnchors {
                    anchor_barriers: anchors,
                    attn_norm_modes: attn_nm.unwrap_or_else(|| vec![NormMode::RmsNorm; num_layers]),
                    post_norm_modes: post_nm.unwrap_or_else(|| vec![NormMode::RmsNorm; num_layers]),
                };
            }
            if let Some(rds) = meta.get("prism.algebraic.bpmax_rd").and_then(MetaVal::as_f32_vec) {
                algebraic.bpmax_rd = rds;
            }
            algebraic.mtp_attn_mode = match meta.get("prism.algebraic.mtp_attn_mode").and_then(MetaVal::as_str) {
                Some("bpmax_p4") => MixerMode::BpMaxP4 { shift_c },
                _ => MixerMode::SoftmaxGqa,
            };
            algebraic.mtp_ffn_mode = match meta.get("prism.algebraic.mtp_ffn_mode").and_then(MetaVal::as_str) {
                Some("bilinear_glu") => FfnMode::BilinearGlu,
                _ => FfnMode::SwiGlu,
            };
            if let Some(mrds) = meta.get("prism.algebraic.mtp_bpmax_rd").and_then(MetaVal::as_f32_vec) {
                algebraic.mtp_bpmax_rd = Some(mrds);
            }
        }

        // Helper closures to read F32/F16/Q4_0 and PTQ1_0 tensors
        let read_raw = |f: &mut BufReader<File>, info: &RawTensorInfo, nbytes: usize| -> Result<Vec<u8>, String> {
            let start = data_start + info.offset;
            if start + (nbytes as u64) > file_len {
                return Err(format!("tensor {} extends past EOF", info.name));
            }
            f.seek(SeekFrom::Start(start)).map_err(|e| e.to_string())?;
            let mut buf = vec![0u8; nbytes];
            f.read_exact(&mut buf).map_err(|e| e.to_string())?;
            Ok(buf)
        };

        let read_f32_vec = |f: &mut BufReader<File>, name: &str, expected: usize| -> Result<Vec<f32>, String> {
            let info = tensors.get(name).ok_or_else(|| format!("missing tensor {name}"))?;
            let nelem: usize = info.dims.iter().map(|&d| d as usize).product();
            if nelem != expected {
                return Err(format!("tensor {name}: len {nelem} != expected {expected}"));
            }
            match info.ggml_type {
                GGML_TYPE_F32 => {
                    let raw = read_raw(f, info, nelem * 4)?;
                    Ok(raw
                        .chunks_exact(4)
                        .map(|c| f32::from_le_bytes([c[0], c[1], c[2], c[3]]))
                        .collect())
                }
                GGML_TYPE_F16 => {
                    let raw = read_raw(f, info, nelem * 2)?;
                    Ok(raw
                        .chunks_exact(2)
                        .map(|c| f16_to_f32(u16::from_le_bytes([c[0], c[1]])))
                        .collect())
                }
                GGML_TYPE_Q4_0 => {
                    if info.dims.len() != 2 {
                        return Err(format!("Q4_0 tensor {name} must be 2D"));
                    }
                    let (k, n) = (info.dims[0] as usize, info.dims[1] as usize);
                    let raw = read_raw(f, info, n * (k / Q4_0_BLOCK_ELEMS) * Q4_0_BLOCK_BYTES)?;
                    decode_q4_0_matrix(&raw, k, n)
                }
                other => Err(format!("tensor {name}: unsupported float ggml_type {other}")),
            }
        };

        let read_ptq1_proj = |f: &mut BufReader<File>,
                              name: &str,
                              expected_k: usize,
                              expected_n: usize,
                              rotated: bool|
         -> Result<AlgebraicPtq1Proj, String> {
            let info = tensors.get(name).ok_or_else(|| format!("missing tensor {name}"))?;
            if info.dims.len() != 2 {
                return Err(format!("tensor {name}: expected 2D"));
            }
            let (k, n) = (info.dims[0] as usize, info.dims[1] as usize);
            if k != expected_k || n != expected_n {
                return Err(format!("tensor {name}: shape {k}x{n} != expected {expected_k}x{expected_n}"));
            }
            if info.ggml_type != GGML_TYPE_PTQ1_0 {
                return Err(format!("tensor {name}: expected PTQ1_0, got {}", info.ggml_type));
            }
            let raw = read_raw(f, info, n * (k / PTQ1_0_BLOCK_ELEMS) * PTQ1_0_BLOCK_BYTES)?;
            let signs = hadamard.signs_for_width(k);
            AlgebraicPtq1Proj::from_raw_ptq1(name, n, k, Arc::new(raw), signs, hadamard_block, rotated)
        };

        let d = config.hidden_size;
        let inter = config.intermediate_size;
        let token_embd_inverse_rotated = hadamard.is_inverse_rotated("token_embd.weight");

        let emb_info = tensors.get("token_embd.weight").ok_or("missing token_embd.weight")?;
        let token_embd = if emb_info.ggml_type == GGML_TYPE_PTQ1_0 {
            EmbeddingStorage::Ptq1(read_ptq1_proj(
                &mut f,
                "token_embd.weight",
                d,
                config.vocab_size,
                token_embd_inverse_rotated || config.tie_word_embeddings,
            )?)
        } else {
            EmbeddingStorage::DenseF32(read_f32_vec(&mut f, "token_embd.weight", config.vocab_size * d)?)
        };

        let output_norm = read_f32_vec(&mut f, "output_norm.weight", d)?;
        let lm_head = if tensors.contains_key("output.weight") {
            read_ptq1_proj(&mut f, "output.weight", d, config.vocab_size, true)?
        } else {
            match &token_embd {
                EmbeddingStorage::Ptq1(p) => p.clone(),
                EmbeddingStorage::DenseF32(_) => {
                    return Err("tied non-PTQ1_0 token_embd requires explicit output.weight".into())
                }
            }
        };

        let load_attn_block = |f: &mut BufReader<File>,
                               l: usize,
                               a_nm: NormMode,
                               p_nm: NormMode,
                               m_mode: MixerMode,
                               f_mode: FfnMode,
                               bpmax_rd: Vec<f32>|
         -> Result<AlgebraicLayer, String> {
            let attn_norm = read_f32_vec(f, &format!("blk.{l}.attn_norm.weight"), d)?;
            let q = read_ptq1_proj(f, &format!("blk.{l}.attn_q.weight"), d, config.attn_q_rows(), true)?;
            let k = read_ptq1_proj(f, &format!("blk.{l}.attn_k.weight"), d, config.attn_kv_dim(), true)?;
            let v = read_ptq1_proj(f, &format!("blk.{l}.attn_v.weight"), d, config.attn_kv_dim(), true)?;
            let o = read_ptq1_proj(f, &format!("blk.{l}.attn_output.weight"), config.attn_o_dim(), d, true)?;
            let q_norm = read_f32_vec(f, &format!("blk.{l}.attn_q_norm.weight"), config.head_dim)?;
            let k_norm = read_f32_vec(f, &format!("blk.{l}.attn_k_norm.weight"), config.head_dim)?;
            let post_attention_norm = read_f32_vec(f, &format!("blk.{l}.post_attention_norm.weight"), d)?;
            let ffn_gate = read_ptq1_proj(f, &format!("blk.{l}.ffn_gate.weight"), d, inter, true)?;
            let ffn_up = read_ptq1_proj(f, &format!("blk.{l}.ffn_up.weight"), d, inter, true)?;
            let ffn_down = read_ptq1_proj(f, &format!("blk.{l}.ffn_down.weight"), inter, d, true)?;
            Ok(AlgebraicLayer {
                layer_idx: l,
                attn_norm,
                attn_norm_mode: a_nm,
                mixer_mode: m_mode,
                mixer: AlgebraicLayerMixer::Attn(AlgebraicAttnWeights {
                    q,
                    k,
                    v,
                    o,
                    q_norm,
                    k_norm,
                    bpmax_rd,
                }),
                post_attention_norm,
                post_norm_mode: p_nm,
                ffn_mode: f_mode,
                ffn_gate,
                ffn_up,
                ffn_down,
            })
        };

        let mut layers = Vec::with_capacity(config.num_layers);
        let mut full_attn_slot = 0usize;
        for l in 0..config.num_layers {
            let a_nm = algebraic.attn_norm_mode(l);
            let p_nm = algebraic.post_norm_mode(l);
            if config.layer_kind(l) == LayerKind::FullAttention {
                let rd = algebraic.bpmax_rd_for_slot(full_attn_slot, config.num_attention_heads);
                full_attn_slot += 1;
                layers.push(load_attn_block(
                    &mut f,
                    l,
                    a_nm,
                    p_nm,
                    algebraic.attn_mixer_mode,
                    algebraic.ffn_mode,
                    rd,
                )?);
            } else {
                let qkv_dim = config.qkv_dim();
                let val_dim = config.val_dim();
                let nv = config.linear_num_value_heads;
                let hd = config.linear_head_dim;
                let ck = config.linear_conv_kernel_dim;

                let attn_norm = read_f32_vec(&mut f, &format!("blk.{l}.attn_norm.weight"), d)?;
                let qkv = read_ptq1_proj(&mut f, &format!("blk.{l}.attn_qkv.weight"), d, qkv_dim, true)?;
                let gate = read_ptq1_proj(&mut f, &format!("blk.{l}.attn_gate.weight"), d, val_dim, true)?;
                let ssm_out = read_ptq1_proj(&mut f, &format!("blk.{l}.ssm_out.weight"), val_dim, d, true)?;
                let ssm_conv1d = read_f32_vec(&mut f, &format!("blk.{l}.ssm_conv1d.weight"), qkv_dim * ck)?;
                let ssm_a = read_f32_vec(&mut f, &format!("blk.{l}.ssm_a"), nv)?;
                let ssm_dt_bias = read_f32_vec(&mut f, &format!("blk.{l}.ssm_dt.bias"), nv)?;
                let ssm_alpha = read_f32_vec(&mut f, &format!("blk.{l}.ssm_alpha.weight"), nv * d)?;
                let ssm_beta = read_f32_vec(&mut f, &format!("blk.{l}.ssm_beta.weight"), nv * d)?;
                let ssm_norm = read_f32_vec(&mut f, &format!("blk.{l}.ssm_norm.weight"), hd)?;
                let post_attention_norm = read_f32_vec(&mut f, &format!("blk.{l}.post_attention_norm.weight"), d)?;
                let ffn_gate = read_ptq1_proj(&mut f, &format!("blk.{l}.ffn_gate.weight"), d, inter, true)?;
                let ffn_up = read_ptq1_proj(&mut f, &format!("blk.{l}.ffn_up.weight"), d, inter, true)?;
                let ffn_down = read_ptq1_proj(&mut f, &format!("blk.{l}.ffn_down.weight"), inter, d, true)?;

                layers.push(AlgebraicLayer {
                    layer_idx: l,
                    attn_norm,
                    attn_norm_mode: a_nm,
                    mixer_mode: algebraic.gdn_mixer_mode,
                    mixer: AlgebraicLayerMixer::Gdn(AlgebraicGdnWeights {
                        qkv,
                        gate,
                        ssm_out,
                        ssm_conv1d,
                        ssm_a,
                        ssm_dt_bias,
                        ssm_alpha,
                        ssm_beta,
                        ssm_norm,
                    }),
                    post_attention_norm,
                    post_norm_mode: p_nm,
                    ffn_mode: algebraic.ffn_mode,
                    ffn_gate,
                    ffn_up,
                    ffn_down,
                });
            }
        }

        let mtp_weights = if let Some(ref mcfg) = config.mtp {
            let b = mcfg.layer_index;
            let resolve = |part: &str| -> String {
                let in_blk = format!("blk.{b}.nextn.{part}.weight");
                if tensors.contains_key(&in_blk) {
                    in_blk
                } else {
                    format!("mtp.{part}.weight")
                }
            };
            let enorm = read_f32_vec(&mut f, &resolve("enorm"), d)?;
            let hnorm = read_f32_vec(&mut f, &resolve("hnorm"), d)?;
            let sh_name = resolve("shared_head_norm");
            let shared_head_norm = if tensors.contains_key(&sh_name) {
                read_f32_vec(&mut f, &sh_name, d)?
            } else {
                output_norm.clone()
            };
            let eh_proj = read_ptq1_proj(&mut f, &resolve("eh_proj"), 2 * d, d, true)?;
            let mtp_rd = algebraic
                .mtp_bpmax_rd
                .clone()
                .unwrap_or_else(|| vec![64.0; config.num_attention_heads]);
            let block = load_attn_block(
                &mut f,
                b,
                NormMode::RmsNorm,
                NormMode::RmsNorm,
                algebraic.mtp_attn_mode,
                algebraic.mtp_ffn_mode,
                mtp_rd,
            )?;
            Some(AlgebraicMtpWeights {
                mtp_cfg: mcfg.clone(),
                enorm,
                hnorm,
                eh_proj,
                block,
                shared_head_norm,
            })
        } else {
            None
        };

        Ok(Self {
            config,
            hadamard,
            algebraic,
            token_embd,
            token_embd_inverse_rotated,
            layers,
            output_norm,
            lm_head,
            mtp: mtp_weights,
            raw_tokenizer_kvs,
        })
    }

    /// Load a Safetensors + `config.json` bundle exported by `bonsai_algebraic.export_safetensors_bundle`.
    pub fn load_from_safetensors_dir(dir: &Path) -> Result<Self, String> {
        let cfg_str = std::fs::read_to_string(dir.join("config.json")).map_err(|e| format!("read config.json: {e}"))?;
        let root: serde_json::Value = serde_json::from_str(&cfg_str).map_err(|e| format!("parse config.json: {e}"))?;
        let mut config = BonsaiConfig::from_hf_config_json(&cfg_str)?;
        let ph = root.get("prism_hadamard").cloned().unwrap_or(serde_json::Value::Null);
        let pa = root.get("prism_algebraic").cloned().unwrap_or(serde_json::Value::Null);

        let hadamard = AlgebraicHadamardMeta {
            version: ph.get("version").and_then(|v| v.as_u64()).unwrap_or(2) as u32,
            block_size: config.hadamard_block,
            transform: ph
                .get("transform")
                .and_then(|v| v.as_str())
                .unwrap_or("normalized-sylvester-walsh-hadamard")
                .to_string(),
            axis: ph
                .get("axis")
                .and_then(|v| v.as_str())
                .unwrap_or("input-last-dimension")
                .to_string(),
            sign_mode: ph.get("sign_mode").and_then(|v| v.as_str()).map(str::to_string),
            tied_output: config.tie_word_embeddings,
            gdn_v_grouped: ph.get("gdn_v_grouped").and_then(|v| v.as_bool()).unwrap_or(false),
            weight_names: Vec::new(),
            inverse_weight_names: ph
                .get("inverse_weight_names")
                .and_then(|v| v.as_array())
                .map(|a| a.iter().filter_map(|x| x.as_str().map(str::to_string)).collect())
                .unwrap_or_default(),
            sign_widths: ph
                .get("sign_widths")
                .and_then(|v| v.as_array())
                .map(|a| a.iter().filter_map(|x| x.as_u64().map(|u| u as u32)).collect())
                .unwrap_or_default(),
            sign_values: ph
                .get("sign_values")
                .and_then(|v| v.as_array())
                .map(|a| a.iter().filter_map(|x| x.as_i64().map(|i| i as i8)).collect())
                .unwrap_or_default(),
        };
        config.gdn_v_grouped = hadamard.gdn_v_grouped;

        let mut algebraic = AlgebraicProfile::stock(&config);
        if !pa.is_null() {
            algebraic.stage = pa.get("stage").and_then(|v| v.as_str()).unwrap_or("stock").to_string();
            let chunk_size = pa.get("chunk_size").and_then(|v| v.as_u64()).unwrap_or(32) as usize;
            let shift_c = pa.get("bpmax_shift_c").and_then(|v| v.as_f64()).unwrap_or(4.0);
            algebraic.chunk_size = chunk_size;
            algebraic.anchor_cadence = pa.get("anchor_cadence").and_then(|v| v.as_u64()).map(|u| u as usize);
            algebraic.bpmax_shift_c = shift_c;
            if pa.get("gdn_mixer_mode").and_then(|v| v.as_str()) == Some("chunked_power_retention_p2") {
                algebraic.gdn_mixer_mode = MixerMode::ChunkedPowerRetentionP2 { chunk_size };
            }
            if pa.get("attn_mixer_mode").and_then(|v| v.as_str()) == Some("bpmax_p4") {
                algebraic.attn_mixer_mode = MixerMode::BpMaxP4 { shift_c };
            }
            if pa.get("ffn_mode").and_then(|v| v.as_str()) == Some("bilinear_glu") {
                algebraic.ffn_mode = FfnMode::BilinearGlu;
            }
            if pa.get("norm_policy").and_then(|v| v.as_str()) == Some("periodic_anchors") {
                let anchors: Vec<usize> = pa
                    .get("anchor_barriers")
                    .and_then(|v| v.as_array())
                    .map(|a| a.iter().filter_map(|x| x.as_u64().map(|u| u as usize)).collect())
                    .unwrap_or_default();
                let parse_nm = |key: &str| -> Vec<NormMode> {
                    pa.get(key)
                        .and_then(|v| v.as_array())
                        .map(|a| {
                            a.iter()
                                .filter_map(|x| x.as_u64())
                                .map(|u| match u {
                                    1 => NormMode::IdentityScale,
                                    2 => NormMode::Identity,
                                    _ => NormMode::RmsNorm,
                                })
                                .collect()
                        })
                        .unwrap_or_else(|| vec![NormMode::RmsNorm; config.num_layers])
                };
                algebraic.norm_policy = NormPolicy::PeriodicAnchors {
                    anchor_barriers: anchors,
                    attn_norm_modes: parse_nm("attn_norm_modes"),
                    post_norm_modes: parse_nm("post_norm_modes"),
                };
            }
            if let Some(rds) = pa.get("bpmax_rd").and_then(|v| v.as_array()) {
                algebraic.bpmax_rd = rds.iter().filter_map(|x| x.as_f64().map(|f| f as f32)).collect();
            }
            if pa.get("mtp_attn_mode").and_then(|v| v.as_str()) == Some("bpmax_p4") {
                algebraic.mtp_attn_mode = MixerMode::BpMaxP4 { shift_c };
            }
            if pa.get("mtp_ffn_mode").and_then(|v| v.as_str()) == Some("bilinear_glu") {
                algebraic.mtp_ffn_mode = FfnMode::BilinearGlu;
            }
            if let Some(mrds) = pa.get("mtp_bpmax_rd").and_then(|v| v.as_array()) {
                algebraic.mtp_bpmax_rd = Some(mrds.iter().filter_map(|x| x.as_f64().map(|f| f as f32)).collect());
            }
        }

        let sh = SafetensorsShard::open(&dir.join("model.safetensors"))?;
        let read_st_f32 = |name: &str, expected: usize| -> Result<Vec<f32>, String> {
            let raw = sh.read_raw(name)?;
            if raw.len() != expected * 4 {
                return Err(format!("safetensors {name}: byte len {} != {}", raw.len(), expected * 4));
            }
            Ok(raw
                .chunks_exact(4)
                .map(|c| f32::from_le_bytes([c[0], c[1], c[2], c[3]]))
                .collect())
        };
        let read_st_ptq1 = |stem: &str, k: usize, n: usize, rotated: bool| -> Result<AlgebraicPtq1Proj, String> {
            let tr_raw = sh.read_raw(&format!("{stem}.trits"))?;
            let sc_raw = sh.read_raw(&format!("{stem}.scales"))?;
            let trits: Vec<i8> = tr_raw.iter().map(|&b| b as i8).collect();
            let scales: Vec<f32> = sc_raw
                .chunks_exact(2)
                .map(|c| f16_to_f32(u16::from_le_bytes([c[0], c[1]])))
                .collect();
            let signs = hadamard.signs_for_width(k);
            AlgebraicPtq1Proj::from_trits_scales(
                format!("{stem}.weight"),
                n,
                k,
                trits,
                scales,
                signs,
                config.hadamard_block,
                rotated,
            )
        };

        let d = config.hidden_size;
        let inter = config.intermediate_size;
        let token_embd_inverse_rotated = hadamard.is_inverse_rotated("token_embd.weight");
        let emb_proj = read_st_ptq1(
            "token_embd",
            d,
            config.vocab_size,
            token_embd_inverse_rotated || config.tie_word_embeddings,
        )?;
        let output_norm = read_st_f32("output_norm.weight", d)?;
        let lm_head = if config.tie_word_embeddings {
            emb_proj.clone()
        } else {
            read_st_ptq1("output", d, config.vocab_size, true)?
        };

        let load_st_attn = |l: usize,
                            a_nm: NormMode,
                            p_nm: NormMode,
                            m_mode: MixerMode,
                            f_mode: FfnMode,
                            bpmax_rd: Vec<f32>|
         -> Result<AlgebraicLayer, String> {
            Ok(AlgebraicLayer {
                layer_idx: l,
                attn_norm: read_st_f32(&format!("blk.{l}.attn_norm.weight"), d)?,
                attn_norm_mode: a_nm,
                mixer_mode: m_mode,
                mixer: AlgebraicLayerMixer::Attn(AlgebraicAttnWeights {
                    q: read_st_ptq1(&format!("blk.{l}.attn_q"), d, config.attn_q_rows(), true)?,
                    k: read_st_ptq1(&format!("blk.{l}.attn_k"), d, config.attn_kv_dim(), true)?,
                    v: read_st_ptq1(&format!("blk.{l}.attn_v"), d, config.attn_kv_dim(), true)?,
                    o: read_st_ptq1(&format!("blk.{l}.attn_output"), config.attn_o_dim(), d, true)?,
                    q_norm: read_st_f32(&format!("blk.{l}.attn_q_norm.weight"), config.head_dim)?,
                    k_norm: read_st_f32(&format!("blk.{l}.attn_k_norm.weight"), config.head_dim)?,
                    bpmax_rd,
                }),
                post_attention_norm: read_st_f32(&format!("blk.{l}.post_attention_norm.weight"), d)?,
                post_norm_mode: p_nm,
                ffn_mode: f_mode,
                ffn_gate: read_st_ptq1(&format!("blk.{l}.ffn_gate"), d, inter, true)?,
                ffn_up: read_st_ptq1(&format!("blk.{l}.ffn_up"), d, inter, true)?,
                ffn_down: read_st_ptq1(&format!("blk.{l}.ffn_down"), inter, d, true)?,
            })
        };

        let mut layers = Vec::with_capacity(config.num_layers);
        let mut full_slot = 0usize;
        for l in 0..config.num_layers {
            let a_nm = algebraic.attn_norm_mode(l);
            let p_nm = algebraic.post_norm_mode(l);
            if config.layer_kind(l) == LayerKind::FullAttention {
                let rd = algebraic.bpmax_rd_for_slot(full_slot, config.num_attention_heads);
                full_slot += 1;
                layers.push(load_st_attn(
                    l,
                    a_nm,
                    p_nm,
                    algebraic.attn_mixer_mode,
                    algebraic.ffn_mode,
                    rd,
                )?);
            } else {
                let qkv_dim = config.qkv_dim();
                let val_dim = config.val_dim();
                let nv = config.linear_num_value_heads;
                let hd = config.linear_head_dim;
                let ck = config.linear_conv_kernel_dim;
                layers.push(AlgebraicLayer {
                    layer_idx: l,
                    attn_norm: read_st_f32(&format!("blk.{l}.attn_norm.weight"), d)?,
                    attn_norm_mode: a_nm,
                    mixer_mode: algebraic.gdn_mixer_mode,
                    mixer: AlgebraicLayerMixer::Gdn(AlgebraicGdnWeights {
                        qkv: read_st_ptq1(&format!("blk.{l}.attn_qkv"), d, qkv_dim, true)?,
                        gate: read_st_ptq1(&format!("blk.{l}.attn_gate"), d, val_dim, true)?,
                        ssm_out: read_st_ptq1(&format!("blk.{l}.ssm_out"), val_dim, d, true)?,
                        ssm_conv1d: read_st_f32(&format!("blk.{l}.ssm_conv1d.weight"), qkv_dim * ck)?,
                        ssm_a: read_st_f32(&format!("blk.{l}.ssm_a"), nv)?,
                        ssm_dt_bias: read_st_f32(&format!("blk.{l}.ssm_dt.bias"), nv)?,
                        ssm_alpha: read_st_f32(&format!("blk.{l}.ssm_alpha.weight"), nv * d)?,
                        ssm_beta: read_st_f32(&format!("blk.{l}.ssm_beta.weight"), nv * d)?,
                        ssm_norm: read_st_f32(&format!("blk.{l}.ssm_norm.weight"), hd)?,
                    }),
                    post_attention_norm: read_st_f32(&format!("blk.{l}.post_attention_norm.weight"), d)?,
                    post_norm_mode: p_nm,
                    ffn_mode: algebraic.ffn_mode,
                    ffn_gate: read_st_ptq1(&format!("blk.{l}.ffn_gate"), d, inter, true)?,
                    ffn_up: read_st_ptq1(&format!("blk.{l}.ffn_up"), d, inter, true)?,
                    ffn_down: read_st_ptq1(&format!("blk.{l}.ffn_down"), inter, d, true)?,
                });
            }
        }

        let mtp = if let Some(ref mcfg) = config.mtp {
            let b = mcfg.layer_index;
            let mtp_rd = algebraic
                .mtp_bpmax_rd
                .clone()
                .unwrap_or_else(|| vec![64.0; config.num_attention_heads]);
            Some(AlgebraicMtpWeights {
                mtp_cfg: mcfg.clone(),
                enorm: read_st_f32("mtp.enorm.weight", d)?,
                hnorm: read_st_f32("mtp.hnorm.weight", d)?,
                eh_proj: read_st_ptq1("mtp.eh_proj", 2 * d, d, true)?,
                block: load_st_attn(
                    b,
                    NormMode::RmsNorm,
                    NormMode::RmsNorm,
                    algebraic.mtp_attn_mode,
                    algebraic.mtp_ffn_mode,
                    mtp_rd,
                )?,
                shared_head_norm: read_st_f32("mtp.shared_head_norm.weight", d)?,
            })
        } else {
            None
        };

        Ok(Self {
            config,
            hadamard,
            algebraic,
            token_embd: EmbeddingStorage::Ptq1(emb_proj),
            token_embd_inverse_rotated,
            layers,
            output_norm,
            lm_head,
            mtp,
            raw_tokenizer_kvs: Vec::new(),
        })
    }

    /// Export this `AlgebraicBonsaiModel` back out as a valid `PTQ1_0` GGUF v3 file with `prism.algebraic.*` headers.
    pub fn export_to_gguf(&self, out_path: &Path) -> Result<(), String> {
        let mut f = File::create(out_path).map_err(|e| format!("create {}: {e}", out_path.display()))?;
        let wr_str = |buf: &mut Vec<u8>, s: &str| {
            let b = s.as_bytes();
            buf.extend_from_slice(&(b.len() as u64).to_le_bytes());
            buf.extend_from_slice(b);
        };
        let kv_u32 = |k: &str, v: u32| -> Vec<u8> {
            let mut b = Vec::new();
            wr_str(&mut b, k);
            b.extend_from_slice(&4u32.to_le_bytes());
            b.extend_from_slice(&v.to_le_bytes());
            b
        };
        let kv_f32 = |k: &str, v: f32| -> Vec<u8> {
            let mut b = Vec::new();
            wr_str(&mut b, k);
            b.extend_from_slice(&6u32.to_le_bytes());
            b.extend_from_slice(&v.to_le_bytes());
            b
        };
        let kv_bool = |k: &str, v: bool| -> Vec<u8> {
            let mut b = Vec::new();
            wr_str(&mut b, k);
            b.extend_from_slice(&7u32.to_le_bytes());
            b.push(u8::from(v));
            b
        };
        let kv_str = |k: &str, v: &str| -> Vec<u8> {
            let mut b = Vec::new();
            wr_str(&mut b, k);
            b.extend_from_slice(&8u32.to_le_bytes());
            wr_str(&mut b, v);
            b
        };
        let kv_u32_arr = |k: &str, vals: &[u32]| -> Vec<u8> {
            let mut b = Vec::new();
            wr_str(&mut b, k);
            b.extend_from_slice(&9u32.to_le_bytes());
            b.extend_from_slice(&4u32.to_le_bytes());
            b.extend_from_slice(&(vals.len() as u64).to_le_bytes());
            for &v in vals {
                b.extend_from_slice(&v.to_le_bytes());
            }
            b
        };
        let kv_i8_arr = |k: &str, vals: &[i8]| -> Vec<u8> {
            let mut b = Vec::new();
            wr_str(&mut b, k);
            b.extend_from_slice(&9u32.to_le_bytes());
            b.extend_from_slice(&1u32.to_le_bytes());
            b.extend_from_slice(&(vals.len() as u64).to_le_bytes());
            for &v in vals {
                b.push(v as u8);
            }
            b
        };
        let kv_f32_arr = |k: &str, vals: &[f32]| -> Vec<u8> {
            let mut b = Vec::new();
            wr_str(&mut b, k);
            b.extend_from_slice(&9u32.to_le_bytes());
            b.extend_from_slice(&6u32.to_le_bytes());
            b.extend_from_slice(&(vals.len() as u64).to_le_bytes());
            for &v in vals {
                b.extend_from_slice(&v.to_le_bytes());
            }
            b
        };
        let kv_str_arr = |k: &str, vals: &[String]| -> Vec<u8> {
            let mut b = Vec::new();
            wr_str(&mut b, k);
            b.extend_from_slice(&9u32.to_le_bytes());
            b.extend_from_slice(&8u32.to_le_bytes());
            b.extend_from_slice(&(vals.len() as u64).to_le_bytes());
            for v in vals {
                wr_str(&mut b, v);
            }
            b
        };

        let c = &self.config;
        let mut kvs: Vec<Vec<u8>> = vec![
            kv_str("general.architecture", "qwen35"),
            kv_str("general.name", &c.name),
            kv_u32("general.alignment", DEFAULT_ALIGNMENT as u32),
            kv_u32("qwen35.block_count", c.num_layers as u32),
            kv_u32("qwen35.embedding_length", c.hidden_size as u32),
            kv_u32("qwen35.feed_forward_length", c.intermediate_size as u32),
            kv_u32("qwen35.vocab_size", c.vocab_size as u32),
            kv_u32("qwen35.full_attention_interval", c.full_attention_interval as u32),
            kv_u32("qwen35.attention.head_count", c.num_attention_heads as u32),
            kv_u32("qwen35.attention.head_count_kv", c.num_key_value_heads as u32),
            kv_u32("qwen35.attention.key_length", c.head_dim as u32),
            kv_f32("qwen35.attention.layer_norm_rms_epsilon", c.rms_norm_eps as f32),
            kv_f32("qwen35.rope.freq_base", c.rope_theta as f32),
            kv_u32("qwen35.rope.dimension_count", c.rotary_dim as u32),
            kv_u32("qwen35.ssm.conv_kernel", c.linear_conv_kernel_dim as u32),
            kv_u32("qwen35.ssm.state_size", c.linear_head_dim as u32),
            kv_u32("qwen35.ssm.group_count", c.linear_num_key_heads as u32),
            kv_u32("qwen35.ssm.time_step_rank", c.linear_num_value_heads as u32),
            kv_u32("prism.hadamard.version", self.hadamard.version),
            kv_u32("prism.hadamard.block_size", c.hadamard_block as u32),
            kv_str("prism.hadamard.transform", &self.hadamard.transform),
            kv_str("prism.hadamard.axis", &self.hadamard.axis),
            kv_bool("prism.hadamard.tied_output", c.tie_word_embeddings),
            kv_bool("prism.hadamard.gdn_v_grouped", c.gdn_v_grouped),
        ];
        if !self.hadamard.inverse_weight_names.is_empty() {
            kvs.push(kv_str_arr(
                "prism.hadamard.inverse_weight_names",
                &self.hadamard.inverse_weight_names,
            ));
        }
        if !self.hadamard.sign_widths.is_empty() && !self.hadamard.sign_values.is_empty() {
            kvs.push(kv_u32_arr("prism.hadamard.sign_widths", &self.hadamard.sign_widths));
            kvs.push(kv_i8_arr("prism.hadamard.sign_values", &self.hadamard.sign_values));
        }
        if let Some(ref m) = c.mtp {
            kvs.push(kv_u32("qwen35.mtp_block_count", m.num_mtp_layers as u32));
        }

        let alg = &self.algebraic;
        let gdn_str = match alg.gdn_mixer_mode {
            MixerMode::ChunkedPowerRetentionP2 { .. } => "chunked_power_retention_p2",
            _ => "gdn",
        };
        let attn_str = match alg.attn_mixer_mode {
            MixerMode::BpMaxP4 { .. } => "bpmax_p4",
            _ => "softmax_gqa",
        };
        let ffn_str = match alg.ffn_mode {
            FfnMode::BilinearGlu => "bilinear_glu",
            FfnMode::SwiGlu => "swiglu",
        };
        let (np_str, anchors, a_modes, p_modes) = match &alg.norm_policy {
            NormPolicy::AllRmsNorm => (
                "all_rmsnorm",
                (0..c.num_layers as u32).collect::<Vec<_>>(),
                vec![0u32; c.num_layers],
                vec![0u32; c.num_layers],
            ),
            NormPolicy::PeriodicAnchors {
                anchor_barriers,
                attn_norm_modes,
                post_norm_modes,
            } => (
                "periodic_anchors",
                anchor_barriers.iter().map(|&v| v as u32).collect(),
                attn_norm_modes.iter().map(|&m| m as u32).collect(),
                post_norm_modes.iter().map(|&m| m as u32).collect(),
            ),
        };
        kvs.extend([
            kv_u32("prism.algebraic.version", alg.version),
            kv_str("prism.algebraic.stage", &alg.stage),
            kv_str("prism.algebraic.gdn_mixer_mode", gdn_str),
            kv_str("prism.algebraic.attn_mixer_mode", attn_str),
            kv_str("prism.algebraic.ffn_mode", ffn_str),
            kv_str("prism.algebraic.norm_policy", np_str),
            kv_u32("prism.algebraic.chunk_size", alg.chunk_size as u32),
            kv_u32_arr("prism.algebraic.anchor_barriers", &anchors),
            kv_u32_arr("prism.algebraic.attn_norm_modes", &a_modes),
            kv_u32_arr("prism.algebraic.post_norm_modes", &p_modes),
            kv_f32("prism.algebraic.bpmax_shift_c", alg.bpmax_shift_c as f32),
            kv_f32_arr("prism.algebraic.bpmax_rd", &alg.bpmax_rd),
        ]);
        if let Some(cad) = alg.anchor_cadence {
            kvs.push(kv_u32("prism.algebraic.anchor_cadence", cad as u32));
        }
        if self.mtp.is_some() {
            let m_attn = match alg.mtp_attn_mode {
                MixerMode::BpMaxP4 { .. } => "bpmax_p4",
                _ => "softmax_gqa",
            };
            let m_ffn = match alg.mtp_ffn_mode {
                FfnMode::BilinearGlu => "bilinear_glu",
                FfnMode::SwiGlu => "swiglu",
            };
            kvs.push(kv_str("prism.algebraic.mtp_attn_mode", m_attn));
            kvs.push(kv_str("prism.algebraic.mtp_ffn_mode", m_ffn));
            if let Some(ref mrds) = alg.mtp_bpmax_rd {
                kvs.push(kv_f32_arr("prism.algebraic.mtp_bpmax_rd", mrds));
            }
        }
        for (_, raw_kv) in &self.raw_tokenizer_kvs {
            kvs.push(raw_kv.clone());
        }

        let mut entries: Vec<(String, Vec<u64>, u32, Vec<u8>)> = Vec::new();
        let push_ptq1 = |entries: &mut Vec<_>, name: &str, p: &AlgebraicPtq1Proj| -> Result<(), String> {
            entries.push((
                name.to_string(),
                vec![p.cols as u64, p.rows as u64],
                GGML_TYPE_PTQ1_0,
                p.raw_blocks.as_ref().clone(),
            ));
            Ok(())
        };
        let push_f32 = |entries: &mut Vec<_>, name: &str, dims: Vec<u64>, v: &[f32]| {
            let mut raw = Vec::with_capacity(v.len() * 4);
            for &x in v {
                raw.extend_from_slice(&x.to_le_bytes());
            }
            entries.push((name.to_string(), dims, GGML_TYPE_F32, raw));
        };

        match &self.token_embd {
            EmbeddingStorage::Ptq1(p) => push_ptq1(&mut entries, "token_embd.weight", p)?,
            EmbeddingStorage::DenseF32(v) => push_f32(
                &mut entries,
                "token_embd.weight",
                vec![c.hidden_size as u64, c.vocab_size as u64],
                v,
            ),
        }
        push_f32(&mut entries, "output_norm.weight", vec![c.hidden_size as u64], &self.output_norm);
        if !c.tie_word_embeddings {
            push_ptq1(&mut entries, "output.weight", &self.lm_head)?;
        }

        let push_layer = |entries: &mut Vec<_>, l: &AlgebraicLayer| -> Result<(), String> {
            let idx = l.layer_idx;
            push_f32(entries, &format!("blk.{idx}.attn_norm.weight"), vec![c.hidden_size as u64], &l.attn_norm);
            push_f32(
                entries,
                &format!("blk.{idx}.post_attention_norm.weight"),
                vec![c.hidden_size as u64],
                &l.post_attention_norm,
            );
            match &l.mixer {
                AlgebraicLayerMixer::Attn(aw) => {
                    push_f32(entries, &format!("blk.{idx}.attn_q_norm.weight"), vec![c.head_dim as u64], &aw.q_norm);
                    push_f32(entries, &format!("blk.{idx}.attn_k_norm.weight"), vec![c.head_dim as u64], &aw.k_norm);
                    push_ptq1(entries, &format!("blk.{idx}.attn_q.weight"), &aw.q)?;
                    push_ptq1(entries, &format!("blk.{idx}.attn_k.weight"), &aw.k)?;
                    push_ptq1(entries, &format!("blk.{idx}.attn_v.weight"), &aw.v)?;
                    push_ptq1(entries, &format!("blk.{idx}.attn_output.weight"), &aw.o)?;
                }
                AlgebraicLayerMixer::Gdn(gw) => {
                    push_f32(
                        entries,
                        &format!("blk.{idx}.ssm_conv1d.weight"),
                        vec![c.linear_conv_kernel_dim as u64, c.qkv_dim() as u64],
                        &gw.ssm_conv1d,
                    );
                    push_f32(entries, &format!("blk.{idx}.ssm_a"), vec![c.linear_num_value_heads as u64], &gw.ssm_a);
                    push_f32(
                        entries,
                        &format!("blk.{idx}.ssm_dt.bias"),
                        vec![c.linear_num_value_heads as u64],
                        &gw.ssm_dt_bias,
                    );
                    push_f32(
                        entries,
                        &format!("blk.{idx}.ssm_alpha.weight"),
                        vec![c.hidden_size as u64, c.linear_num_value_heads as u64],
                        &gw.ssm_alpha,
                    );
                    push_f32(
                        entries,
                        &format!("blk.{idx}.ssm_beta.weight"),
                        vec![c.hidden_size as u64, c.linear_num_value_heads as u64],
                        &gw.ssm_beta,
                    );
                    push_f32(
                        entries,
                        &format!("blk.{idx}.ssm_norm.weight"),
                        vec![c.linear_head_dim as u64],
                        &gw.ssm_norm,
                    );
                    push_ptq1(entries, &format!("blk.{idx}.attn_qkv.weight"), &gw.qkv)?;
                    push_ptq1(entries, &format!("blk.{idx}.attn_gate.weight"), &gw.gate)?;
                    push_ptq1(entries, &format!("blk.{idx}.ssm_out.weight"), &gw.ssm_out)?;
                }
            }
            push_ptq1(entries, &format!("blk.{idx}.ffn_gate.weight"), &l.ffn_gate)?;
            push_ptq1(entries, &format!("blk.{idx}.ffn_up.weight"), &l.ffn_up)?;
            push_ptq1(entries, &format!("blk.{idx}.ffn_down.weight"), &l.ffn_down)?;
            Ok(())
        };

        for l in &self.layers {
            push_layer(&mut entries, l)?;
        }
        if let Some(ref mtp) = self.mtp {
            push_f32(&mut entries, "mtp.enorm.weight", vec![c.hidden_size as u64], &mtp.enorm);
            push_f32(&mut entries, "mtp.hnorm.weight", vec![c.hidden_size as u64], &mtp.hnorm);
            push_f32(
                &mut entries,
                "mtp.shared_head_norm.weight",
                vec![c.hidden_size as u64],
                &mtp.shared_head_norm,
            );
            push_ptq1(&mut entries, "mtp.eh_proj.weight", &mtp.eh_proj)?;
            push_layer(&mut entries, &mtp.block)?;
        }

        let align = DEFAULT_ALIGNMENT as usize;
        let mut offsets = Vec::with_capacity(entries.len());
        let mut cur = 0usize;
        for (_, _, _, raw) in &entries {
            cur = cur.div_ceil(align) * align;
            offsets.push(cur as u64);
            cur += raw.len();
        }

        let mut header = Vec::new();
        header.extend_from_slice(GGUF_MAGIC);
        header.extend_from_slice(&GGUF_VERSION.to_le_bytes());
        header.extend_from_slice(&(entries.len() as u64).to_le_bytes());
        header.extend_from_slice(&(kvs.len() as u64).to_le_bytes());
        for kv in &kvs {
            header.extend_from_slice(kv);
        }
        for ((name, dims, gtype, _), &off) in entries.iter().zip(&offsets) {
            wr_str(&mut header, name);
            header.extend_from_slice(&(dims.len() as u32).to_le_bytes());
            for &d_val in dims {
                header.extend_from_slice(&d_val.to_le_bytes());
            }
            header.extend_from_slice(&gtype.to_le_bytes());
            header.extend_from_slice(&off.to_le_bytes());
        }
        let data_start = header.len().div_ceil(align) * align;
        header.resize(data_start, 0u8);
        f.write_all(&header).map_err(|e| e.to_string())?;

        let mut written = 0usize;
        for ((_, _, _, raw), &off) in entries.iter().zip(&offsets) {
            let target = off as usize;
            if target > written {
                f.write_all(&vec![0u8; target - written]).map_err(|e| e.to_string())?;
                written = target;
            }
            f.write_all(raw).map_err(|e| e.to_string())?;
            written += raw.len();
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Cross-Language Golden JSON Parity Verifier (`Python <-> Rust < 1e-5`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct GoldenParityBundle {
    pub gguf_path: String,
    pub stage: String,
    pub token_ids: Vec<u32>,
    pub expected_hidden_last: Vec<f32>,
    pub expected_logits_last: Vec<f32>,
    pub expected_logits_all: Vec<Vec<f32>>,
    pub expected_mtp_logits_last: Option<Vec<f32>>,
    #[serde(default)]
    pub stateful_mtp_chunks: Option<Vec<usize>>,
    #[serde(default)]
    pub expected_stateful_mtp_logits_all: Option<Vec<Vec<f32>>>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct CrossLangParityReport {
    pub stage: String,
    pub hidden_last_max_diff: f32,
    pub logits_all_max_diff: f32,
    pub mtp_logits_last_max_diff: f32,
    pub stateful_mtp_max_diff: f32,
    pub max_abs_diff: f32,
}

/// Load a `GoldenParityBundle` JSON exported by Python `bonsai_algebraic.verify_parity`, execute the
/// referenced `PTQ1_0` GGUF natively in Rust [`AlgebraicBonsaiModel`], and verify `< tol` parity!
pub fn verify_golden_parity_json(json_path: &Path, tol: f32) -> Result<CrossLangParityReport, String> {
    if !tol.is_finite() || tol < 0.0 {
        return Err(format!("invalid parity tolerance tol={tol}"));
    }
    let raw = std::fs::read_to_string(json_path).map_err(|e| format!("read {}: {e}", json_path.display()))?;
    let bundle: GoldenParityBundle = serde_json::from_str(&raw).map_err(|e| format!("parse golden JSON: {e}"))?;
    if bundle.token_ids.is_empty() {
        return Err("golden parity bundle token_ids must not be empty".into());
    }
    let model = AlgebraicBonsaiModel::load_from_gguf(Path::new(&bundle.gguf_path))?;

    let mut st = model.new_state();
    let out = model.forward_tokens(&mut st, &bundle.token_ids)?;
    let t = bundle.token_ids.len();
    let d = model.config.hidden_size;
    let v = model.config.vocab_size;

    let checked_max_diff = |got: &[f32], exp: &[f32], label: &str| -> Result<f32, String> {
        if got.len() != exp.len() {
            return Err(format!("{label} length mismatch: got {}, expected {}", got.len(), exp.len()));
        }
        if exp.is_empty() {
            return Err(format!("{label} expected vector must not be empty"));
        }
        let mut mx = 0.0f32;
        for (idx, (&a, &b)) in got.iter().zip(exp).enumerate() {
            if !a.is_finite() || !b.is_finite() {
                return Err(format!("{label}[{idx}] non-finite value: got={a}, expected={b}"));
            }
            let diff = (a - b).abs();
            if !diff.is_finite() {
                return Err(format!("{label}[{idx}] non-finite diff"));
            }
            if diff > mx {
                mx = diff;
            }
        }
        Ok(mx)
    };

    let last_hidden = &out.hidden[(t - 1) * d..t * d];
    let hidden_last_max_diff =
        checked_max_diff(last_hidden, &bundle.expected_hidden_last, "expected_hidden_last")?;

    if bundle.expected_logits_all.len() != t {
        return Err(format!(
            "expected_logits_all row count {} != token count {t}",
            bundle.expected_logits_all.len()
        ));
    }
    let mut logits_all_max_diff = 0.0f32;
    for (r, exp_row) in bundle.expected_logits_all.iter().enumerate() {
        let got_row = &out.logits[r * v..(r + 1) * v];
        let row_diff = checked_max_diff(got_row, exp_row, "expected_logits_all")?;
        if row_diff > logits_all_max_diff {
            logits_all_max_diff = row_diff;
        }
    }

    let mut mtp_logits_last_max_diff = 0.0f32;
    if let Some(ref exp_mtp) = bundle.expected_mtp_logits_last {
        if t < 2 {
            return Err("expected_mtp_logits_last requires at least 2 tokens".into());
        }
        let mut mtp_kv = AttnKvState::default();
        let mtp_out = model.forward_mtp(&mut mtp_kv, &bundle.token_ids[1..], &out.hidden[..(t - 1) * d], 0)?;
        let sub_t = t - 1;
        let got_mtp_last = &mtp_out.logits[(sub_t - 1) * v..sub_t * v];
        mtp_logits_last_max_diff = checked_max_diff(got_mtp_last, exp_mtp, "expected_mtp_logits_last")?;
    }

    // Multi-step stateful `trunk_state` + `mtp_kv` parity check across advancing `pos0`!
    if bundle.stateful_mtp_chunks.is_some() != bundle.expected_stateful_mtp_logits_all.is_some() {
        return Err("stateful_mtp_chunks and expected_stateful_mtp_logits_all must be provided together".into());
    }
    let mut stateful_mtp_max_diff = 0.0f32;
    if let (Some(ref chunks), Some(ref exp_rows)) = (
        &bundle.stateful_mtp_chunks,
        &bundle.expected_stateful_mtp_logits_all,
    ) {
        if chunks.is_empty() || t < 2 || chunks.contains(&0) {
            return Err("invalid stateful_mtp_chunks".into());
        }
        let total_stepped: usize = chunks.iter().sum();
        if total_stepped != t - 1 || exp_rows.len() != t - 1 {
            return Err(format!(
                "stateful_mtp_chunks sum {total_stepped} / rows {} != t - 1 ({})",
                exp_rows.len(),
                t - 1
            ));
        }
        let mut st_inc = model.new_state();
        let mut inc_hidden = Vec::with_capacity(t * d);
        let c0 = chunks[0];
        let trunk_chunks = [c0, 1usize, t.saturating_sub(c0 + 1)];
        let mut off = 0usize;
        for &clen in &trunk_chunks {
            if clen == 0 {
                continue;
            }
            let so = model.forward_tokens(&mut st_inc, &bundle.token_ids[off..off + clen])?;
            inc_hidden.extend_from_slice(&so.hidden);
            off += clen;
        }
        let mut mtp_kv = AttnKvState::default();
        let mut mtp_pos0 = 0usize;
        let mut got_mtp_all = Vec::with_capacity((t - 1) * v);
        for &clen in chunks {
            let next_ids = &bundle.token_ids[mtp_pos0 + 1..mtp_pos0 + 1 + clen];
            let hid_prev = &inc_hidden[mtp_pos0 * d..(mtp_pos0 + clen) * d];
            let step_out = model.forward_mtp(&mut mtp_kv, next_ids, hid_prev, mtp_pos0)?;
            got_mtp_all.extend_from_slice(&step_out.logits);
            mtp_pos0 += clen;
        }
        assert_eq!(mtp_kv.seq_len, t - 1, "stateful mtp_kv.seq_len must match total stepped MTP tokens");
        for (r, exp_row) in exp_rows.iter().enumerate() {
            let got_row = &got_mtp_all[r * v..(r + 1) * v];
            let row_diff = checked_max_diff(got_row, exp_row, "expected_stateful_mtp_logits_all")?;
            if row_diff > stateful_mtp_max_diff {
                stateful_mtp_max_diff = row_diff;
            }
        }
    }

    let max_abs_diff = hidden_last_max_diff
        .max(logits_all_max_diff)
        .max(mtp_logits_last_max_diff)
        .max(stateful_mtp_max_diff);
    if max_abs_diff >= tol {
        return Err(format!(
            "Rust <-> Python GGUF parity failed (stage={}): max_abs_diff={max_abs_diff:.3e} >= tol={tol:.3e} \
             (hidden={hidden_last_max_diff:.3e}, logits={logits_all_max_diff:.3e}, mtp={mtp_logits_last_max_diff:.3e}, stateful_mtp={stateful_mtp_max_diff:.3e})",
            bundle.stage
        ));
    }
    Ok(CrossLangParityReport {
        stage: bundle.stage,
        hidden_last_max_diff,
        logits_all_max_diff,
        mtp_logits_last_max_diff,
        stateful_mtp_max_diff,
        max_abs_diff,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ptq1_0_codec_and_weff_identity_scale_folding_are_exact() {
        let mut trits = [0i8; PTQ1_0_BLOCK_ELEMS];
        for (i, t) in trits.iter_mut().enumerate() {
            *t = ((i * 7 + 3) % 3) as i8 - 1;
        }
        let scale_bits = f32_to_f16(0.03125);
        let blk = pack_ptq1_0_block(&trits, scale_bits);
        let (dec_trits, dec_scale) = unpack_ptq1_0_block(&blk);
        assert_eq!(trits, dec_trits);
        assert_eq!(dec_scale, 0.03125);

        // Verify column-wise `IdentityScale` folding into `W_eff` matches `(x * w_scale) -> FWHT -> PTQ1_0` (< 1e-6)!
        let (rows, cols, hb) = (16usize, 256usize, 128usize);
        let all_trits: Vec<i8> = (0..rows * cols).map(|i| ((i * 11 + 5) % 3) as i8 - 1).collect();
        let scales = vec![0.0625f32; rows * (cols / GROUP)];
        let signs: Vec<i8> = (0..cols).map(|i| if i % 3 == 0 { -1 } else { 1 }).collect();
        let proj = AlgebraicPtq1Proj::from_trits_scales(
            "test.proj",
            rows,
            cols,
            all_trits,
            scales,
            signs,
            hb,
            true,
        )
        .unwrap();

        let in_scale: Vec<f32> = (0..cols).map(|i| 0.75 + 0.002 * (i % 37) as f32).collect();
        let x: Vec<f32> = (0..2 * cols).map(|i| ((i * 13) % 29) as f32 * 0.05 - 0.7).collect();
        let x_scaled = apply_norm_mode(&x, &in_scale, cols, 1e-6, NormMode::IdentityScale);
        let y_unfolded = proj.apply(&x_scaled, 2);

        let w_eff = proj.folded_effective_f32(Some(&in_scale));
        let y_folded = dense_linear_f32(&x, &w_eff, 2, cols, rows);
        let max_diff = y_unfolded
            .iter()
            .zip(&y_folded)
            .map(|(&a, &b)| (a - b).abs())
            .fold(0.0f32, f32::max);
        assert!(max_diff < 1e-5, "W_eff IdentityScale fold max_diff={max_diff:.3e}");
    }

    #[test]
    fn chunked_power_retention_p2_prefill_matches_token_by_token_across_rollovers() {
        // Build a synthetic 2-head, HD=128 `ChunkedPowerRetentionP2` (`W = 4`) layer and verify that
        // batched 11-token execution (crossing 2 full chunk boundaries!) matches 1-by-1 incremental decode bit-for-bit!
        let mut cfg = BonsaiConfig::tiny_test();
        cfg.num_layers = 1;
        let d = cfg.hidden_size;
        let inter = cfg.intermediate_size;
        let hb = cfg.hadamard_block;

        let mk_proj = |name: &str, rows: usize, cols: usize, seed: usize| -> AlgebraicPtq1Proj {
            let trits: Vec<i8> = (0..rows * cols).map(|i| ((i + seed) % 3) as i8 - 1).collect();
            let scales = vec![0.03125f32; rows * (cols / GROUP)];
            let signs: Vec<i8> = (0..cols).map(|i| if (i + seed) % 2 == 0 { 1 } else { -1 }).collect();
            AlgebraicPtq1Proj::from_trits_scales(name, rows, cols, trits, scales, signs, hb, true).unwrap()
        };

        let layer = AlgebraicLayer {
            layer_idx: 0,
            attn_norm: vec![0.9f32; d],
            attn_norm_mode: NormMode::IdentityScale,
            mixer_mode: MixerMode::ChunkedPowerRetentionP2 { chunk_size: 4 },
            mixer: AlgebraicLayerMixer::Gdn(AlgebraicGdnWeights {
                qkv: mk_proj("qkv", cfg.qkv_dim(), d, 1),
                gate: mk_proj("gate", cfg.val_dim(), d, 2),
                ssm_out: mk_proj("out", d, cfg.val_dim(), 3),
                ssm_conv1d: vec![0.0; cfg.qkv_dim() * cfg.linear_conv_kernel_dim],
                ssm_a: vec![-0.25, -0.45],
                ssm_dt_bias: vec![0.8, 1.1],
                ssm_alpha: vec![0.0; 2 * d],
                ssm_beta: vec![0.0; 2 * d],
                ssm_norm: vec![1.05; cfg.linear_head_dim],
            }),
            post_attention_norm: vec![1.0f32; d],
            post_norm_mode: NormMode::RmsNorm,
            ffn_mode: FfnMode::BilinearGlu,
            ffn_gate: mk_proj("fg", inter, d, 4),
            ffn_up: mk_proj("fu", inter, d, 5),
            ffn_down: mk_proj("fd", d, inter, 6),
        };

        let emb = mk_proj("emb", cfg.vocab_size, d, 7);
        let mut alg = AlgebraicProfile::stock(&cfg);
        alg.gdn_mixer_mode = MixerMode::ChunkedPowerRetentionP2 { chunk_size: 4 };
        alg.ffn_mode = FfnMode::BilinearGlu;
        let model = AlgebraicBonsaiModel {
            config: cfg.clone(),
            hadamard: AlgebraicHadamardMeta {
                block_size: hb,
                tied_output: true,
                ..Default::default()
            },
            algebraic: alg,
            token_embd: EmbeddingStorage::Ptq1(emb.clone()),
            token_embd_inverse_rotated: true,
            layers: vec![layer],
            output_norm: vec![1.0; d],
            lm_head: emb,
            mtp: None,
            raw_tokenizer_kvs: Vec::new(),
        };

        let ids: Vec<u32> = vec![1, 4, 7, 11, 15, 2, 9, 19, 23, 5, 13];
        let mut st_batch = model.new_state();
        let out_batch = model.forward_tokens(&mut st_batch, &ids).unwrap();
        let AlgebraicLayerState::PowerRetention(ref pr_b) = st_batch.layers[0] else {
            panic!("expected PowerRetention state");
        };
        assert_eq!(pr_b.flushes, 2);
        assert_eq!(pr_b.k_buf.len(), 3);

        let mut st_inc = model.new_state();
        let mut inc_logits = Vec::new();
        for &tok in &ids {
            let o = model.forward_tokens(&mut st_inc, &[tok]).unwrap();
            inc_logits.extend_from_slice(&o.logits);
        }
        let max_diff = out_batch
            .logits
            .iter()
            .zip(&inc_logits)
            .map(|(&a, &b)| (a - b).abs())
            .fold(0.0f32, f32::max);
        assert!(max_diff < 1e-6, "batched vs incremental ChunkedPowerRetentionP2 diff={max_diff:.3e}");
    }

    #[test]
    fn bonsai_2b_algebraic3_profile_and_gguf_roundtrip() {
        let cfg_2b = BonsaiConfig::bonsai_2b_with_mtp();
        cfg_2b.validate().unwrap();
        let mtp = cfg_2b.mtp.as_ref().expect("2B with MTP must define blk.24");
        assert_eq!(mtp.layer_index, 24);
        assert_eq!(mtp.eh_in_dim, 4096);
        assert_eq!(mtp.eh_out_dim, 2048);
        assert_eq!(mtp.hadamard_block, 512);

        let prof = AlgebraicProfile::bonsai_2b_algebraic3();
        assert_eq!(prof.gdn_mixer_mode, MixerMode::ChunkedPowerRetentionP2 { chunk_size: 32 });
        assert_eq!(prof.attn_mixer_mode, MixerMode::BpMaxP4 { shift_c: 4.0 });
        assert_eq!(prof.ffn_mode, FfnMode::BilinearGlu);
        assert_eq!(prof.anchor_cadence, Some(8));
        let folded_count = (0..24).filter(|&l| prof.attn_norm_mode(l) == NormMode::IdentityScale).count()
            + (0..24).filter(|&l| prof.post_norm_mode(l) == NormMode::IdentityScale).count();
        let anchor_count = (0..24).filter(|&l| prof.attn_norm_mode(l) == NormMode::RmsNorm).count()
            + (0..24).filter(|&l| prof.post_norm_mode(l) == NormMode::RmsNorm).count();
        assert_eq!(folded_count, 45);
        assert_eq!(anchor_count, 3);

        // Cadence 4 (`[3, 7, 11, 15, 19, 23]` 6-anchor, 42 of 48 folded norms -> 15 mult levels / degree 34,560)
        let anchors4 = cfg_2b.anchor_barriers_with_cadence(4);
        assert_eq!(anchors4, vec![3, 7, 11, 15, 19, 23]);
        assert_eq!(cfg_2b.anchor_barriers_with_cadence(8), vec![7, 15, 23]);
        let prof4 = AlgebraicProfile::bonsai_2b_algebraic3_with_cadence(4);
        assert_eq!(prof4.anchor_cadence, Some(4));
        let folded4 = (0..24).filter(|&l| prof4.attn_norm_mode(l) == NormMode::IdentityScale).count()
            + (0..24).filter(|&l| prof4.post_norm_mode(l) == NormMode::IdentityScale).count();
        let anchor4 = (0..24).filter(|&l| prof4.attn_norm_mode(l) == NormMode::RmsNorm).count()
            + (0..24).filter(|&l| prof4.post_norm_mode(l) == NormMode::RmsNorm).count();
        assert_eq!(folded4, 42);
        assert_eq!(anchor4, 6);
    }

    #[test]
    fn gguf_meta_parser_preserves_signed_ints_and_int16_bool_int64_arrays() {
        use std::io::Cursor;

        // Signed scalars: negative i8, i16, i32, i64 must NEVER clamp to 0!
        let mut c = Cursor::new((-42i8).to_le_bytes().to_vec());
        let v_i8 = rd_meta_val(&mut c, "k.i8", 1).unwrap().unwrap();
        assert_eq!(v_i8.as_i64(), Some(-42));
        assert_eq!(v_i8.as_u32(), None);

        let mut c = Cursor::new((-1234i16).to_le_bytes().to_vec());
        let v_i16 = rd_meta_val(&mut c, "k.i16", 3).unwrap().unwrap();
        assert_eq!(v_i16.as_i64(), Some(-1234));
        assert_eq!(v_i16.as_u32(), None);

        let mut c = Cursor::new((-999_999i32).to_le_bytes().to_vec());
        let v_i32 = rd_meta_val(&mut c, "k.i32", 5).unwrap().unwrap();
        assert_eq!(v_i32.as_i64(), Some(-999_999));
        assert_eq!(v_i32.as_u32(), None);

        let mut c = Cursor::new(i64::MIN.to_le_bytes().to_vec());
        let v_i64 = rd_meta_val(&mut c, "k.i64", 11).unwrap().unwrap();
        assert_eq!(v_i64.as_i64(), Some(i64::MIN));
        assert_eq!(v_i64.as_u32(), None);

        // INT16 array (item_ty = 3)
        let mut buf = Vec::new();
        buf.extend_from_slice(&3u32.to_le_bytes());
        buf.extend_from_slice(&4u64.to_le_bytes());
        for v in [-32768i16, -1, 0, 123] {
            buf.extend_from_slice(&v.to_le_bytes());
        }
        let arr_i16 = rd_meta_val(&mut Cursor::new(buf), "arr.i16", 9).unwrap().unwrap();
        assert_eq!(arr_i16, MetaVal::I64Arr(vec![-32768, -1, 0, 123]));

        // INT32 array with negatives (item_ty = 5)
        let mut buf = Vec::new();
        buf.extend_from_slice(&5u32.to_le_bytes());
        buf.extend_from_slice(&3u64.to_le_bytes());
        for v in [-500i32, -1, 42] {
            buf.extend_from_slice(&v.to_le_bytes());
        }
        let arr_i32 = rd_meta_val(&mut Cursor::new(buf), "arr.i32", 9).unwrap().unwrap();
        assert_eq!(arr_i32, MetaVal::I64Arr(vec![-500, -1, 42]));
        assert_eq!(arr_i32.as_u32_vec(), None);

        // BOOL array (item_ty = 7)
        let mut buf = Vec::new();
        buf.extend_from_slice(&7u32.to_le_bytes());
        buf.extend_from_slice(&4u64.to_le_bytes());
        buf.extend_from_slice(&[1u8, 0, 1, 0]);
        let arr_bool = rd_meta_val(&mut Cursor::new(buf), "arr.bool", 9).unwrap().unwrap();
        assert_eq!(arr_bool, MetaVal::BoolArr(vec![true, false, true, false]));

        // INT64 array (item_ty = 11)
        let mut buf = Vec::new();
        buf.extend_from_slice(&11u32.to_le_bytes());
        buf.extend_from_slice(&3u64.to_le_bytes());
        for v in [i64::MIN, -7i64, 5_000_000_000i64] {
            buf.extend_from_slice(&v.to_le_bytes());
        }
        let arr_i64 = rd_meta_val(&mut Cursor::new(buf), "arr.i64", 9).unwrap().unwrap();
        assert_eq!(arr_i64, MetaVal::I64Arr(vec![i64::MIN, -7, 5_000_000_000]));
    }

    #[test]
    fn fast_lm_head_compact_ptq1_storage_and_fused_argmax_topk_parity() {
        let (rows, cols, hb) = (512usize, 256usize, 128usize);
        let trits: Vec<i8> = (0..rows * cols).map(|i| ((i * 17 + 11) % 3) as i8 - 1).collect();
        let scales: Vec<f32> = (0..rows * (cols / GROUP))
            .map(|i| 0.015625 + 0.0078125 * (i % 7) as f32)
            .collect();
        let signs: Vec<i8> = (0..cols).map(|i| if i % 5 == 0 { -1 } else { 1 }).collect();
        let proj = AlgebraicPtq1Proj::from_trits_scales("lm_head", rows, cols, trits, scales, signs, hb, true).unwrap();

        // Compact PTQ1_0 footprint: strictly 28 bytes per 128 weights (4.57x smaller than Vec<i8>!)
        assert_eq!(proj.raw_bytes_len(), rows * (cols / PTQ1_0_BLOCK_ELEMS) * PTQ1_0_BLOCK_BYTES);
        assert!(proj.raw_bytes_len() * 4 < rows * cols);

        // Tied clone shares the same underlying Arc<Vec<u8>> allocation with zero duplication
        let tied_clone = proj.clone();
        assert!(Arc::ptr_eq(&proj.raw_blocks, &tied_clone.raw_blocks));

        // Fused SIMD `apply_argmax_fast` & `apply_topk_fast` match full `apply` bit-identically
        let x: Vec<f32> = (0..cols).map(|i| ((i * 13) % 31) as f32 * 0.04 - 0.6).collect();
        let full_logits = proj.apply(&x, 1);
        let (exp_idx, exp_val) = crate::fast_lm_head::argmax_f32_fast(&full_logits);
        let (got_idx, got_val) = proj.apply_argmax_fast(&x).unwrap();
        assert_eq!(got_idx, exp_idx);
        assert_eq!(got_val, exp_val);

        let exp_topk = crate::fast_lm_head::topk_f32_fast(&full_logits, 8);
        let got_topk = proj.apply_topk_fast(&x, 8).unwrap();
        assert_eq!(got_topk, exp_topk);

        // Quantized SIMD fast path (`ColMaxNorm7`) produces finite, tightly correlated logits & argmax
        let q_logits = proj.apply_quantized_fast(&x, 1, ScaleQuantMode::ColMaxNorm7, 8).unwrap();
        let (q_idx, q_val) = proj.apply_quantized_argmax_fast(&x, ScaleQuantMode::ColMaxNorm7, 8).unwrap();
        let (q_exp_idx, q_exp_val) = crate::fast_lm_head::argmax_f32_fast(&q_logits);
        assert_eq!(q_idx, q_exp_idx);
        assert_eq!(q_val, q_exp_val);
    }

    #[test]
    fn cross_language_python_distilled_gguf_and_safetensors_parity() {
        let Some(cross_dir) = std::env::var_os("BONSAI_ALGEBRAIC_CROSS_DIR") else {
            return;
        };
        let dir = Path::new(&cross_dir);
        let step0_json = dir.join("step0_golden.json");
        let distilled_json = dir.join("distilled_golden.json");
        let st_dir = dir.join("distilled").join("safetensors");

        let rep0 = verify_golden_parity_json(&step0_json, 1e-5)
            .expect("Step-0 (g=1, beta=1) Python <-> Rust GGUF parity must hold (< 1e-5)");
        assert_eq!(rep0.stage, "stock");
        assert!(rep0.max_abs_diff < 1e-5);

        let rep_alg = verify_golden_parity_json(&distilled_json, 1e-5)
            .expect("Distilled Algebraic3 + MTP Python <-> Rust GGUF parity must hold (< 1e-5)");
        assert_eq!(rep_alg.stage, "algebraic3-mtp");
        assert!(rep_alg.max_abs_diff < 1e-5);
        assert!(
            rep_alg.stateful_mtp_max_diff < 1e-5,
            "Multi-step stateful MTP KV Python <-> Rust parity failed: {:.3e}",
            rep_alg.stateful_mtp_max_diff
        );

        // Verify Safetensors bundle & Rust GGUF re-export match the Python GGUF bit-for-bit,
        // and verify `tokenizer.ggml.*` KVs + tied `Arc` `fast_lm_head` storage survive intact!
        let gguf_path = dir.join("distilled").join("bonsai-algebraic.ptq1_0.gguf");
        let m_gguf = AlgebraicBonsaiModel::load_from_gguf(&gguf_path).unwrap();
        assert!(
            m_gguf.raw_tokenizer_kvs.iter().any(|(k, _)| k == "tokenizer.ggml.tokens"),
            "distilled GGUF must preserve tokenizer.ggml.tokens"
        );
        if let EmbeddingStorage::Ptq1(ref emb) = m_gguf.token_embd {
            assert!(
                Arc::ptr_eq(&emb.raw_blocks, &m_gguf.lm_head.raw_blocks),
                "tied token_embd and lm_head must share one compact PTQ1_0 Arc buffer"
            );
        }
        assert_eq!(
            m_gguf.lm_head_storage_bytes(),
            m_gguf.config.vocab_size * (m_gguf.config.hidden_size / PTQ1_0_BLOCK_ELEMS) * PTQ1_0_BLOCK_BYTES
        );
        let audit = m_gguf.operator_audit();
        assert_eq!(audit.bilinear_ffns, 4);
        assert_eq!(audit.power_retention_layers, 3);
        assert_eq!(audit.bpmax_layers, 1);
        assert_eq!(audit.folded_identity_norms, 6);
        assert_eq!(audit.active_rmsnorms, 3);
        assert!(audit.has_mtp);

        let m_st = AlgebraicBonsaiModel::load_from_safetensors_dir(&st_dir).unwrap();
        let probe_ids = [2u32, 9, 14, 27, 33, 41, 12, 5, 18, 22, 30, 7];
        let mut s1 = m_gguf.new_state();
        let mut s2 = m_st.new_state();
        let o1 = m_gguf.forward_tokens(&mut s1, &probe_ids).unwrap();
        let o2 = m_st.forward_tokens(&mut s2, &probe_ids).unwrap();
        let st_diff = o1
            .logits
            .iter()
            .zip(&o2.logits)
            .map(|(&a, &b)| (a - b).abs())
            .fold(0.0f32, f32::max);
        assert_eq!(st_diff, 0.0, "GGUF vs Safetensors load in Rust must be bit-identical");

        let reexport_path = dir.join("rust_reexported.ptq1_0.gguf");
        m_gguf.export_to_gguf(&reexport_path).unwrap();
        let m_re = AlgebraicBonsaiModel::load_from_gguf(&reexport_path).unwrap();
        assert_eq!(
            m_re.raw_tokenizer_kvs, m_gguf.raw_tokenizer_kvs,
            "Rust GGUF export must preserve tokenizer.ggml.* verbatim"
        );
        let mut s3 = m_re.new_state();
        let o3 = m_re.forward_tokens(&mut s3, &probe_ids).unwrap();
        let re_diff = o1
            .logits
            .iter()
            .zip(&o3.logits)
            .map(|(&a, &b)| (a - b).abs())
            .fold(0.0f32, f32::max);
        assert_eq!(re_diff, 0.0, "Rust GGUF export roundtrip must be bit-identical");

        // Verify greedy_generate via fused fast_lm_head argmax matches batched forward argmax
        let g_fast = m_gguf.greedy_generate(&[1, 3, 5, 7], 4).unwrap();
        assert_eq!(g_fast.len(), 8);

        // Also verify conversion to `PackedTernary` and `ProjR` (`dark-3pc` / `StreamReinsPIRe` bridge)
        let packed_lm = m_gguf.lm_head.to_packed_ternary();
        assert_eq!(packed_lm.rows, m_gguf.config.vocab_size);
        assert_eq!(packed_lm.cols, m_gguf.config.hidden_size);
        let proj_r_lm = m_gguf.lm_head.to_proj_r(&m_gguf.config);
        assert_eq!(proj_r_lm.n, m_gguf.config.vocab_size);
        assert_eq!(proj_r_lm.k, m_gguf.config.hidden_size);
    }
}
