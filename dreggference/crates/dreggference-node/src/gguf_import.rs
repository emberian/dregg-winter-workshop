// SPDX-License-Identifier: Apache-2.0 OR MIT
//! GGUF v3 importer for Ternary Bonsai (`PTQ1_0`, `2B` & `27B` + `blk.64` MTP):
//! transcodes native `PTQ1_0` projection tensors into column-tile `.ptq1` files
//! mapped by [`Ptq1MatrixWorker`], parses `prism.hadamard.*` and Qwen3.5/Bonsai
//! architecture metadata, and produces an [`ImportManifest`] carrying exact
//! per-column requantization scales.
//!
//! The reader seeks over the GGUF header and each tensor in turn; it never loads
//! the whole file at once.
//!
//! # Layout
//!
//! A GGUF `PTQ1_0` tensor with dims `[K, N]` stores `N` output rows, each `K / 128`
//! blocks of `28` bytes: `26` bytes of base-3 packed trits for `128` weights
//! followed by an `f16` group scale `d`. A `.ptq1` file is a sequence of `128 x 128`
//! tiles in `(k-block, column-tile)` order; tile `(bl, bj)` holds the `128` blocks
//! of columns `bj*128 .. bj*128+128` at k-block `bl` followed by one `i8` integer
//! scale `q` per column.
//!
//! # Per-Column Scale Requantization
//!
//! Real Bonsai `PTQ1_0` projection tensors exhibit large cross-column dynamic range
//! (up to `8,880x` across output channels on `27B`), whereas within any single output
//! column `j` the `K / 128` group scales `s_{g,j}` stay tightly clustered (median
//! `1.12x` ratio). Per-tensor quantization `step = max_{g,j}(s_{g,j}) / 127` destroys
//! narrow columns; instead we normalize **each column independently**:
//!
//! - [`ScaleQuantMode::ColMaxNorm7`] (`M = 7`, `[0..=127]`, `.ptq1` `i8` compatible):
//!   `col_scale[j] = s_{max,j} / 127`, `m_{g,j} = round((s_{g,j} / s_{max,j}) * 127)`.
//!   Groups with `m_{g,j} == 0` (including all-zero columns) emit zero trits with
//!   `q = 1` so `trit * q == 0` while preserving court admissibility `1 <= q <= 127`.
//! - [`ScaleQuantMode::ColMaxNorm8`] (`M = 8`, `u8` `[0..=255]`):
//!   `col_scale[j] = s_{max,j} / 255`, `m_{g,j} = round((s_{g,j} / s_{max,j}) * 255)`.
//! - [`ScaleQuantMode::ColSharedExp`] (`M in 11..=14`, lossless `u16` mode):
//!   `e_{max,j} = floor(log2(s_{max,j}))`, `col_scale[j] = 2^{e_{max,j} - (M - 1)}`,
//!   `m_{g,j} = round(s_{g,j} / col_scale[j]) in [0..=2^M - 1]`. At `M = 14`, every
//!   `f16` group scale within 4 octaves (`16x`) of `s_{max,j}` is represented with
//!   **exact zero rounding error**.
//!
//! Post-Hadamard activations are quantized via **exact per-token symmetric `absmax`**
//! ([`quantize_activations_absmax`], `B_act = 10` or `8`), with **zero sigma-clamping**.

use std::fs::File;
use std::io::{BufReader, Read, Seek, SeekFrom, Write};
use std::ops::Range;
use std::path::{Path, PathBuf};

use bonsai_model::{
    AlgebraicProfile, BonsaiConfig, FfnMode, MixerMode, MtpConfig, NormMode, NormPolicy,
};
pub use bonsai_model::fast_lm_head::{
    decode_ptq1_trit_block, decode_q4_0_block, f16_to_f32_fast as f16_to_f32,
    QuantizedActivations, ScaleQuantMode, PTQ1_0_BLOCK_BYTES, PTQ1_0_BLOCK_ELEMS,
    PTQ1_SHARED_EXP_MAX_BITS, PTQ1_SHARED_EXP_MIN_BITS, Q4_0_BLOCK_BYTES, Q4_0_BLOCK_ELEMS,
};
use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::stream_reinspire::{h_matrix_root_ntt, StreamParams};
use dark_pouw::xof::Digest;
use dreggference_wire::receipt::{manifest_root, sha256, ManifestEntry};
use dreggference_wire::col_dispute::TILE;
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use sha2::{Digest as Sha2Digest, Sha256};

use crate::http_node::STREAM_CRS;
use crate::inference::{InferenceError, Ptq1MatrixWorker, SecurityTier, PTQ1_TILE_BYTES};

/// `ggml_type` of `F32`.
pub const GGML_TYPE_F32: u32 = 0;
/// `ggml_type` of `F16`.
pub const GGML_TYPE_F16: u32 = 1;
/// `ggml_type` of `Q4_0` (`32` 4-bit weights + `1` `f16` scale = `18 B`/block).
pub const GGML_TYPE_Q4_0: u32 = 2;
/// `ggml_type` of `PTQ1_0`.
pub const GGML_TYPE_PTQ1_0: u32 = 143;

const GGUF_MAGIC: &[u8; 4] = b"GGUF";
const DEFAULT_ALIGNMENT: u64 = 32;
const MAX_STRING: u64 = 1 << 24;
const MAX_COUNT: u64 = 1 << 22;
const MAX_TENSOR_BYTES: u64 = 1 << 32;

fn bad(msg: impl Into<String>) -> InferenceError {
    InferenceError::Gguf(msg.into())
}

/// One tensor descriptor from the GGUF header.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TensorInfo {
    pub name: String,
    pub dims: Vec<u64>,
    pub ggml_type: u32,
    /// Offset from the start of the tensor-data section.
    pub offset: u64,
}

/// Parsed `prism.hadamard.*` rotation metadata from a Bonsai GGUF header.
///
/// - Version `1` (`Ternary-Bonsai-2.5-27B`): unsigned Sylvester Walsh-Hadamard `H_1024`.
/// - Version `2` (`Ternary-Bonsai-2-2B`): explicit-sign `H_512` with `sign_widths`,
///   `sign_values` (`{-1, +1}`), `inverse_weight_names` (e.g. `["token_embd.weight"]`), and
///   `tied_output`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PrismHadamardMeta {
    pub version: u32,
    pub block_size: u32,
    pub transform: String,
    pub axis: String,
    #[serde(default)]
    pub sign_mode: Option<String>,
    #[serde(default)]
    pub tied_output: bool,
    #[serde(default)]
    pub weight_names: Vec<String>,
    #[serde(default)]
    pub inverse_weight_names: Vec<String>,
    #[serde(default)]
    pub sign_widths: Vec<u32>,
    #[serde(default)]
    pub sign_values: Vec<i8>,
    /// `blk.<l>.ssm_out.weight` keeps its value heads grouped by key head (`kh * ratio + r`)
    /// instead of in the tiled order (`r * key_heads + kh`) every other GDN tensor uses.
    #[serde(default)]
    pub gdn_v_grouped: bool,
}

impl PrismHadamardMeta {
    /// Return the explicit `{-1, +1}` sign vector for input width `width`, if present.
    pub fn signs_for_width(&self, width: usize) -> Option<&[i8]> {
        if self.sign_widths.is_empty() || self.sign_values.is_empty() {
            return None;
        }
        let mut off = 0usize;
        for &w in &self.sign_widths {
            let wu = w as usize;
            let end = off.checked_add(wu)?;
            if end > self.sign_values.len() {
                return None;
            }
            if wu == width {
                return Some(&self.sign_values[off..end]);
            }
            off = end;
        }
        None
    }

    /// Whether explicit per-width signs are configured (`version >= 2` / `sign_mode == "explicit"`).
    pub fn has_explicit_signs(&self) -> bool {
        !self.sign_widths.is_empty() && !self.sign_values.is_empty()
    }

    /// Whether `tensor_name` expects forward-rotated inputs `H(signs * x) / sqrt(block_size)`.
    pub fn is_rotated(&self, tensor_name: &str) -> bool {
        if self.weight_names.is_empty() {
            tensor_name.starts_with("blk.") || tensor_name.starts_with("mtp.")
        } else {
            self.weight_names.iter().any(|n| n == tensor_name)
        }
    }

    /// Whether `tensor_name` stores inverse-rotated rows (e.g. `token_embd.weight` on tied 2B).
    pub fn is_inverse_rotated(&self, tensor_name: &str) -> bool {
        self.inverse_weight_names.iter().any(|n| n == tensor_name)
    }
}

/// Architecture hyperparameters extracted from `<arch>.*` GGUF metadata keys.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct GgufArchMeta {
    pub block_count: Option<u32>,
    pub embedding_length: Option<u32>,
    pub feed_forward_length: Option<u32>,
    pub attention_head_count: Option<u32>,
    pub attention_head_count_kv: Option<u32>,
    pub attention_key_length: Option<u32>,
    pub attention_value_length: Option<u32>,
    pub rms_norm_eps: Option<f32>,
    pub rope_freq_base: Option<f32>,
    pub rope_dimension_count: Option<u32>,
    pub ssm_conv_kernel: Option<u32>,
    pub ssm_state_size: Option<u32>,
    pub ssm_group_count: Option<u32>,
    pub ssm_time_step_rank: Option<u32>,
    pub ssm_inner_size: Option<u32>,
    pub full_attention_interval: Option<u32>,
    pub context_length: Option<u32>,
    pub vocab_size: Option<u32>,
    pub mtp_block_count: Option<u32>,
    /// Trailing blocks of `block_count` that are next-token-prediction (MTP) blocks, not trunk.
    pub nextn_predict_layers: Option<u32>,
}

/// Parsed `prism.algebraic.*` co-design metadata from a distilled `Algebraic3` GGUF v3 header.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct PrismAlgebraicMeta {
    pub version: Option<u32>,
    pub stage: Option<String>,
    pub chunk_size: Option<u32>,
    pub anchor_cadence: Option<u32>,
    pub bpmax_shift_c: Option<f32>,
    pub gdn_mixer_mode: Option<String>,
    pub attn_mixer_mode: Option<String>,
    pub ffn_mode: Option<String>,
    pub norm_policy: Option<String>,
    pub anchor_barriers: Option<Vec<u32>>,
    pub attn_norm_modes: Option<Vec<u32>>,
    pub post_norm_modes: Option<Vec<u32>>,
    pub bpmax_rd: Option<Vec<f32>>,
    pub mtp_attn_mode: Option<String>,
    pub mtp_ffn_mode: Option<String>,
    pub mtp_bpmax_rd: Option<Vec<f32>>,
}

/// Parsed GGUF header: architecture metadata, optional `prism.hadamard.*` rotation metadata,
/// optional `prism.algebraic.*` co-design metadata, and the full tensor table.
#[derive(Clone, Debug)]
pub struct GgufHeader {
    pub architecture: Option<String>,
    pub model_name: Option<String>,
    pub arch_meta: GgufArchMeta,
    pub hadamard: Option<PrismHadamardMeta>,
    pub algebraic: Option<PrismAlgebraicMeta>,
    pub tensors: Vec<TensorInfo>,
    /// Absolute file offset of the tensor-data section.
    pub data_start: u64,
    pub file_len: u64,
}

fn read_exact<R: Read, const N: usize>(r: &mut R) -> Result<[u8; N], InferenceError> {
    let mut b = [0u8; N];
    r.read_exact(&mut b)?;
    Ok(b)
}
fn rd_u8<R: Read>(r: &mut R) -> Result<u8, InferenceError> {
    Ok(read_exact::<_, 1>(r)?[0])
}
fn rd_i8<R: Read>(r: &mut R) -> Result<i8, InferenceError> {
    Ok(read_exact::<_, 1>(r)?[0] as i8)
}
fn rd_u16<R: Read>(r: &mut R) -> Result<u16, InferenceError> {
    Ok(u16::from_le_bytes(read_exact(r)?))
}
fn rd_i16<R: Read>(r: &mut R) -> Result<i16, InferenceError> {
    Ok(i16::from_le_bytes(read_exact(r)?))
}
fn rd_u32<R: Read>(r: &mut R) -> Result<u32, InferenceError> {
    Ok(u32::from_le_bytes(read_exact(r)?))
}
fn rd_i32<R: Read>(r: &mut R) -> Result<i32, InferenceError> {
    Ok(i32::from_le_bytes(read_exact(r)?))
}
fn rd_f32<R: Read>(r: &mut R) -> Result<f32, InferenceError> {
    Ok(f32::from_le_bytes(read_exact(r)?))
}
fn rd_u64<R: Read>(r: &mut R) -> Result<u64, InferenceError> {
    Ok(u64::from_le_bytes(read_exact(r)?))
}
fn rd_i64<R: Read>(r: &mut R) -> Result<i64, InferenceError> {
    Ok(i64::from_le_bytes(read_exact(r)?))
}
fn rd_f64<R: Read>(r: &mut R) -> Result<f64, InferenceError> {
    Ok(f64::from_le_bytes(read_exact(r)?))
}

fn rd_string<R: Read>(r: &mut R) -> Result<String, InferenceError> {
    let n = rd_u64(r)?;
    if n > MAX_STRING {
        return Err(bad("string longer than 16 MiB"));
    }
    let mut v = vec![0u8; n as usize];
    r.read_exact(&mut v)?;
    String::from_utf8(v).map_err(|_| bad("string is not UTF-8"))
}

fn rd_u32_compat<R: Read>(r: &mut R, ty: u32) -> Result<u32, InferenceError> {
    match ty {
        0 => Ok(u32::from(rd_u8(r)?)),
        2 => Ok(u32::from(rd_u16(r)?)),
        4 => rd_u32(r),
        5 => u32::try_from(rd_i32(r)?).map_err(|_| bad("negative integer metadata where u32 expected")),
        10 => u32::try_from(rd_u64(r)?).map_err(|_| bad("u64 metadata overflows u32")),
        11 => u32::try_from(rd_i64(r)?).map_err(|_| bad("i64 metadata overflows u32")),
        other => Err(bad(format!("expected integer metadata, got GGUF type {other}"))),
    }
}

fn rd_f32_compat<R: Read>(r: &mut R, ty: u32) -> Result<f32, InferenceError> {
    match ty {
        6 => rd_f32(r),
        12 => Ok(rd_f64(r)? as f32),
        other => Err(bad(format!("expected float metadata, got GGUF type {other}"))),
    }
}

fn rd_bool_compat<R: Read>(r: &mut R, ty: u32) -> Result<bool, InferenceError> {
    match ty {
        7 => Ok(rd_u8(r)? != 0),
        0 => Ok(rd_u8(r)? != 0),
        4 => Ok(rd_u32(r)? != 0),
        other => Err(bad(format!("expected bool metadata, got GGUF type {other}"))),
    }
}

fn rd_string_array<R: Read>(r: &mut R) -> Result<Vec<String>, InferenceError> {
    let item = rd_u32(r)?;
    let n = rd_u64(r)?;
    if item != 8 {
        return Err(bad(format!("expected string array (elem type 8), got {item}")));
    }
    if n > MAX_COUNT {
        return Err(bad("metadata string array too large"));
    }
    let mut out = Vec::new();
    out.reserve((n as usize).min(4096));
    for _ in 0..n {
        out.push(rd_string(r)?);
    }
    Ok(out)
}

fn rd_u32_array<R: Read>(r: &mut R) -> Result<Vec<u32>, InferenceError> {
    let item = rd_u32(r)?;
    let n = rd_u64(r)?;
    if n > MAX_COUNT {
        return Err(bad("metadata u32 array too large"));
    }
    let mut out = Vec::new();
    out.reserve((n as usize).min(4096));
    for _ in 0..n {
        out.push(rd_u32_compat(r, item)?);
    }
    Ok(out)
}

fn rd_f32_array<R: Read>(r: &mut R) -> Result<Vec<f32>, InferenceError> {
    let item = rd_u32(r)?;
    let n = rd_u64(r)?;
    if n > MAX_COUNT {
        return Err(bad("metadata f32 array too large"));
    }
    let mut out = Vec::new();
    out.reserve((n as usize).min(4096));
    for _ in 0..n {
        out.push(rd_f32_compat(r, item)?);
    }
    Ok(out)
}

fn rd_sign_i8_array<R: Read>(r: &mut R) -> Result<Vec<i8>, InferenceError> {
    let item = rd_u32(r)?;
    let n = rd_u64(r)?;
    if n > MAX_COUNT {
        return Err(bad("metadata sign array too large"));
    }
    let mut out = Vec::new();
    out.reserve((n as usize).min(4096));
    for _ in 0..n {
        let v: i64 = match item {
            1 => i64::from(rd_i8(r)?),
            3 => i64::from(rd_i16(r)?),
            5 => i64::from(rd_i32(r)?),
            11 => rd_i64(r)?,
            6 => rd_f32(r)?.round() as i64,
            12 => rd_f64(r)?.round() as i64,
            other => return Err(bad(format!("unsupported prism.hadamard.sign_values elem type {other}"))),
        };
        if v != -1 && v != 1 {
            return Err(bad(format!("invalid Hadamard sign value {v} (expected -1 or +1)")));
        }
        out.push(v as i8);
    }
    Ok(out)
}

fn skip<R: Seek>(r: &mut R, n: u64) -> Result<(), InferenceError> {
    r.seek(SeekFrom::Current(
        i64::try_from(n).map_err(|_| bad("skip overflow"))?,
    ))?;
    Ok(())
}

fn scalar_size(ty: u32) -> Option<u64> {
    match ty {
        0 | 1 | 7 => Some(1),
        2 | 3 => Some(2),
        4..=6 => Some(4),
        10..=12 => Some(8),
        _ => None,
    }
}

/// Skip a metadata value of GGUF type `ty`.
fn skip_value<R: Read + Seek>(r: &mut R, ty: u32, depth: u32) -> Result<(), InferenceError> {
    if let Some(sz) = scalar_size(ty) {
        return skip(r, sz);
    }
    match ty {
        8 => {
            let n = rd_u64(r)?;
            skip(r, n)
        }
        9 => {
            if depth > 0 {
                return Err(bad("nested metadata arrays are not supported"));
            }
            let item = rd_u32(r)?;
            let n = rd_u64(r)?;
            match (scalar_size(item), item) {
                (Some(sz), _) => skip(
                    r,
                    n.checked_mul(sz).ok_or_else(|| bad("array size overflow"))?,
                ),
                (None, 8) => {
                    for _ in 0..n {
                        let l = rd_u64(r)?;
                        skip(r, l)?;
                    }
                    Ok(())
                }
                _ => Err(bad(format!("unsupported array element type {item}"))),
            }
        }
        other => Err(bad(format!("unsupported metadata value type {other}"))),
    }
}

/// Strip the leading `<arch>.` namespace from a GGUF key if it belongs to a known model field.
fn arch_suffix(key: &str) -> Option<&str> {
    let (_, rest) = key.split_once('.')?;
    match rest {
        "block_count"
        | "embedding_length"
        | "feed_forward_length"
        | "attention.head_count"
        | "attention.head_count_kv"
        | "attention.key_length"
        | "attention.value_length"
        | "attention.layer_norm_rms_epsilon"
        | "rope.freq_base"
        | "rope.dimension_count"
        | "ssm.conv_kernel"
        | "ssm.state_size"
        | "ssm.group_count"
        | "ssm.time_step_rank"
        | "ssm.inner_size"
        | "full_attention_interval"
        | "context_length"
        | "vocab_size"
        | "mtp_block_count"
        | "mtp_num_hidden_layers"
        | "nextn_predict_layers" => Some(rest),
        _ => None,
    }
}

impl GgufHeader {
    /// Parse the header of a GGUF v3 file, leaving `r` positioned arbitrarily.
    pub fn read<R: Read + Seek>(r: &mut R) -> Result<Self, InferenceError> {
        let file_len = r.seek(SeekFrom::End(0))?;
        r.seek(SeekFrom::Start(0))?;
        if &read_exact::<_, 4>(r)? != GGUF_MAGIC {
            return Err(bad("missing GGUF magic"));
        }
        let version = rd_u32(r)?;
        if version != 3 {
            return Err(bad(format!(
                "GGUF version {version} is not supported (need 3)"
            )));
        }
        let n_tensors = rd_u64(r)?;
        let n_kv = rd_u64(r)?;
        if n_tensors > MAX_COUNT || n_kv > MAX_COUNT {
            return Err(bad("implausible tensor or metadata count"));
        }

        let mut alignment = DEFAULT_ALIGNMENT;
        let mut architecture = None;
        let mut model_name = None;
        let mut arch_meta = GgufArchMeta::default();
        let mut hadamard_acc: Option<PrismHadamardMeta> = None;
        let mut algebraic_acc: Option<PrismAlgebraicMeta> = None;

        for _ in 0..n_kv {
            let key = rd_string(r)?;
            let ty = rd_u32(r)?;
            if key == "general.alignment" {
                alignment = u64::from(rd_u32_compat(r, ty)?);
            } else if key == "general.architecture" && ty == 8 {
                architecture = Some(rd_string(r)?);
            } else if key == "general.name" && ty == 8 {
                model_name = Some(rd_string(r)?);
            } else if let Some(hkey) = key.strip_prefix("prism.hadamard.") {
                let hm = hadamard_acc.get_or_insert_with(PrismHadamardMeta::default);
                match (hkey, ty) {
                    ("version", _) => hm.version = rd_u32_compat(r, ty)?,
                    ("block_size", _) => hm.block_size = rd_u32_compat(r, ty)?,
                    ("transform", 8) => hm.transform = rd_string(r)?,
                    ("axis", 8) => hm.axis = rd_string(r)?,
                    ("sign_mode", 8) => hm.sign_mode = Some(rd_string(r)?),
                    ("tied_output", _) => hm.tied_output = rd_bool_compat(r, ty)?,
                    ("gdn_v_grouped", _) => hm.gdn_v_grouped = rd_bool_compat(r, ty)?,
                    ("weight_names", 9) => hm.weight_names = rd_string_array(r)?,
                    ("inverse_weight_names", 9) => hm.inverse_weight_names = rd_string_array(r)?,
                    ("sign_widths", 9) => hm.sign_widths = rd_u32_array(r)?,
                    ("sign_values", 9) => hm.sign_values = rd_sign_i8_array(r)?,
                    _ => skip_value(r, ty, 0)?,
                }
            } else if let Some(akey) = key.strip_prefix("prism.algebraic.") {
                let am = algebraic_acc.get_or_insert_with(PrismAlgebraicMeta::default);
                match (akey, ty) {
                    ("version", _) => am.version = Some(rd_u32_compat(r, ty)?),
                    ("stage", 8) => am.stage = Some(rd_string(r)?),
                    ("chunk_size", _) => am.chunk_size = Some(rd_u32_compat(r, ty)?),
                    ("anchor_cadence", _) => am.anchor_cadence = Some(rd_u32_compat(r, ty)?),
                    ("bpmax_shift_c", _) => am.bpmax_shift_c = Some(rd_f32_compat(r, ty)?),
                    ("gdn_mixer_mode", 8) => am.gdn_mixer_mode = Some(rd_string(r)?),
                    ("attn_mixer_mode", 8) => am.attn_mixer_mode = Some(rd_string(r)?),
                    ("ffn_mode", 8) => am.ffn_mode = Some(rd_string(r)?),
                    ("norm_policy", 8) => am.norm_policy = Some(rd_string(r)?),
                    ("anchor_barriers", 9) => am.anchor_barriers = Some(rd_u32_array(r)?),
                    ("attn_norm_modes", 9) => am.attn_norm_modes = Some(rd_u32_array(r)?),
                    ("post_norm_modes", 9) => am.post_norm_modes = Some(rd_u32_array(r)?),
                    ("bpmax_rd", 9) => am.bpmax_rd = Some(rd_f32_array(r)?),
                    ("mtp_attn_mode", 8) => am.mtp_attn_mode = Some(rd_string(r)?),
                    ("mtp_ffn_mode", 8) => am.mtp_ffn_mode = Some(rd_string(r)?),
                    ("mtp_bpmax_rd", 9) => am.mtp_bpmax_rd = Some(rd_f32_array(r)?),
                    _ => skip_value(r, ty, 0)?,
                }
            } else if let Some(suf) = arch_suffix(&key) {
                match suf {
                    "block_count" => arch_meta.block_count = Some(rd_u32_compat(r, ty)?),
                    "embedding_length" => arch_meta.embedding_length = Some(rd_u32_compat(r, ty)?),
                    "feed_forward_length" => {
                        arch_meta.feed_forward_length = Some(rd_u32_compat(r, ty)?)
                    }
                    "attention.head_count" => {
                        arch_meta.attention_head_count = Some(rd_u32_compat(r, ty)?)
                    }
                    "attention.head_count_kv" => {
                        arch_meta.attention_head_count_kv = Some(rd_u32_compat(r, ty)?)
                    }
                    "attention.key_length" => {
                        arch_meta.attention_key_length = Some(rd_u32_compat(r, ty)?)
                    }
                    "attention.value_length" => {
                        arch_meta.attention_value_length = Some(rd_u32_compat(r, ty)?)
                    }
                    "attention.layer_norm_rms_epsilon" => {
                        arch_meta.rms_norm_eps = Some(rd_f32_compat(r, ty)?)
                    }
                    "rope.freq_base" => arch_meta.rope_freq_base = Some(rd_f32_compat(r, ty)?),
                    "rope.dimension_count" => {
                        arch_meta.rope_dimension_count = Some(rd_u32_compat(r, ty)?)
                    }
                    "ssm.conv_kernel" => arch_meta.ssm_conv_kernel = Some(rd_u32_compat(r, ty)?),
                    "ssm.state_size" => arch_meta.ssm_state_size = Some(rd_u32_compat(r, ty)?),
                    "ssm.group_count" => arch_meta.ssm_group_count = Some(rd_u32_compat(r, ty)?),
                    "ssm.time_step_rank" => {
                        arch_meta.ssm_time_step_rank = Some(rd_u32_compat(r, ty)?)
                    }
                    "ssm.inner_size" => arch_meta.ssm_inner_size = Some(rd_u32_compat(r, ty)?),
                    "full_attention_interval" => {
                        arch_meta.full_attention_interval = Some(rd_u32_compat(r, ty)?)
                    }
                    "context_length" => arch_meta.context_length = Some(rd_u32_compat(r, ty)?),
                    "vocab_size" => arch_meta.vocab_size = Some(rd_u32_compat(r, ty)?),
                    "mtp_block_count" | "mtp_num_hidden_layers" => {
                        arch_meta.mtp_block_count = Some(rd_u32_compat(r, ty)?)
                    }
                    "nextn_predict_layers" => {
                        arch_meta.nextn_predict_layers = Some(rd_u32_compat(r, ty)?)
                    }
                    _ => skip_value(r, ty, 0)?,
                }
            } else {
                skip_value(r, ty, 0)?
            }
        }
        if alignment == 0 || !alignment.is_power_of_two() {
            return Err(bad("alignment is not a power of two"));
        }
        if let Some(ref hm) = hadamard_acc {
            if hm.block_size == 0 || !hm.block_size.is_power_of_two() {
                return Err(bad(format!(
                    "prism.hadamard.block_size {} must be a power of two",
                    hm.block_size
                )));
            }
            if !hm.sign_widths.is_empty() {
                let total: usize = hm.sign_widths.iter().map(|&w| w as usize).sum();
                if total != hm.sign_values.len() {
                    return Err(bad(format!(
                        "prism.hadamard.sign_values len {} != sum(sign_widths) {total}",
                        hm.sign_values.len()
                    )));
                }
            }
        }

        let mut tensors = Vec::new();
        tensors.reserve((n_tensors as usize).min(4096));
        for _ in 0..n_tensors {
            let name = rd_string(r)?;
            let n_dims = rd_u32(r)?;
            if n_dims == 0 || n_dims > 4 {
                return Err(bad(format!("tensor {name}: {n_dims} dimensions")));
            }
            let dims = (0..n_dims)
                .map(|_| rd_u64(r))
                .collect::<Result<Vec<_>, _>>()?;
            let ggml_type = rd_u32(r)?;
            let offset = rd_u64(r)?;
            tensors.push(TensorInfo {
                name,
                dims,
                ggml_type,
                offset,
            });
        }
        let pos = r.stream_position()?;
        let data_start = pos.div_ceil(alignment) * alignment;
        if data_start > file_len {
            return Err(bad("tensor data section starts past the end of the file"));
        }
        Ok(Self {
            architecture,
            model_name,
            arch_meta,
            hadamard: hadamard_acc,
            algebraic: algebraic_acc,
            tensors,
            data_start,
            file_len,
        })
    }

    /// Look up a tensor descriptor by exact GGUF name.
    pub fn find_tensor(&self, name: &str) -> Option<&TensorInfo> {
        self.tensors.iter().find(|t| t.name == name)
    }

    /// Trunk blocks: `block_count` less the trailing `nextn_predict_layers` MTP blocks it counts.
    pub fn trunk_block_count(&self) -> Option<u32> {
        let nextn = self.arch_meta.nextn_predict_layers.unwrap_or(0);
        self.arch_meta
            .block_count
            .map(|bc| if nextn < bc { bc - nextn } else { bc })
    }

    /// GGUF name of the MTP head tensor `part` (`eh_proj`, `enorm`, `hnorm`, `shared_head_norm`)
    /// of the MTP block `blk.<layer>`: `blk.<layer>.nextn.<part>.weight`, or `mtp.<part>.weight`
    /// in files that keep the head outside the block.
    pub fn mtp_tensor_name(&self, layer: usize, part: &str) -> String {
        let in_block = format!("blk.{layer}.nextn.{part}.weight");
        if self.find_tensor(&in_block).is_some() {
            in_block
        } else {
            format!("mtp.{part}.weight")
        }
    }

    /// Whether every projection of the MTP block `blk.<layer>` is stored as `PTQ1_0`.
    pub fn mtp_head_is_ptq1(&self, layer: usize) -> bool {
        let block = ["attn_q", "attn_k", "attn_v", "attn_output", "ffn_gate", "ffn_up", "ffn_down"]
            .map(|part| format!("blk.{layer}.{part}.weight"));
        block
            .iter()
            .chain(std::iter::once(&self.mtp_tensor_name(layer, "eh_proj")))
            .all(|name| self.find_tensor(name).is_some_and(|t| t.ggml_type == GGML_TYPE_PTQ1_0))
    }

    /// Whether every projection of the MTP block `blk.<layer>` is stored in a supported quantized
    /// format (`PTQ1_0` or `Q4_0`), with each fused group (`attn_q+k+v` and `ffn_gate+up`) sharing
    /// one homogeneous quantization type.
    pub fn mtp_head_is_supported(&self, layer: usize) -> bool {
        let is_ok_type = |ty: u32| ty == GGML_TYPE_PTQ1_0 || ty == GGML_TYPE_Q4_0;
        let ty_of = |name: &str| self.find_tensor(name).map(|t| t.ggml_type).filter(|&ty| is_ok_type(ty));
        let Some(q_ty) = ty_of(&format!("blk.{layer}.attn_q.weight")) else { return false };
        let Some(k_ty) = ty_of(&format!("blk.{layer}.attn_k.weight")) else { return false };
        let Some(v_ty) = ty_of(&format!("blk.{layer}.attn_v.weight")) else { return false };
        if q_ty != k_ty || q_ty != v_ty {
            return false;
        }
        let Some(g_ty) = ty_of(&format!("blk.{layer}.ffn_gate.weight")) else { return false };
        let Some(u_ty) = ty_of(&format!("blk.{layer}.ffn_up.weight")) else { return false };
        if g_ty != u_ty {
            return false;
        }
        ty_of(&format!("blk.{layer}.attn_output.weight")).is_some()
            && ty_of(&format!("blk.{layer}.ffn_down.weight")).is_some()
            && ty_of(&self.mtp_tensor_name(layer, "eh_proj")).is_some()
    }

    /// Whether the GGUF includes a `blk.<num_layers>` Multi-Token Prediction block.
    pub fn has_mtp(&self) -> bool {
        if self.arch_meta.mtp_block_count.unwrap_or(0) > 0
            || self.arch_meta.nextn_predict_layers.unwrap_or(0) > 0
        {
            return true;
        }
        if self.find_tensor("mtp.eh_proj.weight").is_some() {
            return true;
        }
        if let Some(bc) = self.trunk_block_count() {
            let probe = format!("blk.{bc}.attn_q.weight");
            if self.find_tensor(&probe).is_some() {
                return true;
            }
        }
        false
    }

    /// Return all `blk.<layer>.ssm_*` per-head GDN gate / norm / conv / out tensors.
    pub fn ssm_gate_tensors(&self, layer: u32) -> Vec<&TensorInfo> {
        let prefix = format!("blk.{layer}.ssm_");
        self.tensors
            .iter()
            .filter(|t| t.name.starts_with(&prefix))
            .collect()
    }

    /// Derive a [`BonsaiConfig`] from this GGUF header's metadata and tensor shapes,
    /// sourcing unset architecture defaults from canonical [`BonsaiConfig::bonsai_2b`] /
    /// [`BonsaiConfig::bonsai_27b`].
    pub fn to_bonsai_config(&self) -> Result<BonsaiConfig, InferenceError> {
        let m = &self.arch_meta;
        let hidden_size = m
            .embedding_length
            .map(|v| v as usize)
            .or_else(|| self.find_tensor("output_norm.weight").map(|t| t.dims[0] as usize))
            .ok_or_else(|| bad("missing embedding_length / output_norm.weight"))?;
        let base_2b = BonsaiConfig::bonsai_2b();
        let defaults = if hidden_size <= base_2b.hidden_size {
            base_2b
        } else {
            BonsaiConfig::bonsai_27b()
        };
        let num_layers = self
            .trunk_block_count()
            .map(|v| v as usize)
            .unwrap_or(defaults.num_layers);
        if num_layers == 0 || num_layers > 1024 {
            return Err(bad(format!("implausible block_count {num_layers} (must be in 1..=1024)")));
        }
        let intermediate_size = m
            .feed_forward_length
            .map(|v| v as usize)
            .or_else(|| {
                self.find_tensor("blk.0.ffn_gate.weight")
                    .and_then(|t| t.dims.get(1).copied())
                    .map(|v| v as usize)
            })
            .unwrap_or(defaults.intermediate_size);
        let vocab_size = m
            .vocab_size
            .map(|v| v as usize)
            .or_else(|| {
                self.find_tensor("token_embd.weight")
                    .and_then(|t| t.dims.get(1).copied())
                    .map(|v| v as usize)
            })
            .or_else(|| {
                self.find_tensor("output.weight")
                    .and_then(|t| t.dims.get(1).copied())
                    .map(|v| v as usize)
            })
            .unwrap_or(defaults.vocab_size);
        let hadamard_block = self
            .hadamard
            .as_ref()
            .map(|h| h.block_size as usize)
            .unwrap_or(defaults.hadamard_block);
        let tie_word_embeddings = self
            .hadamard
            .as_ref()
            .map(|h| h.tied_output)
            .unwrap_or_else(|| self.find_tensor("output.weight").is_none());
        let linear_head_dim = m
            .ssm_state_size
            .map(|v| v as usize)
            .unwrap_or(defaults.linear_head_dim);
        if linear_head_dim == 0 {
            return Err(bad("ssm.state_size must be > 0"));
        }
        let linear_num_key_heads = m
            .ssm_group_count
            .map(|v| v as usize)
            .unwrap_or(defaults.linear_num_key_heads);
        if linear_num_key_heads == 0 {
            return Err(bad("ssm.group_count must be > 0"));
        }
        let linear_num_value_heads = if let Some(v) = m.ssm_time_step_rank {
            v as usize
        } else if let Some(inner) = m.ssm_inner_size {
            let iu = inner as usize;
            if iu == 0 || iu % linear_head_dim != 0 {
                return Err(bad(format!(
                    "ssm.inner_size {iu} must be a positive multiple of ssm.state_size {linear_head_dim}"
                )));
            }
            iu / linear_head_dim
        } else {
            defaults.linear_num_value_heads
        };
        if linear_num_value_heads == 0 {
            return Err(bad("ssm.time_step_rank / linear_num_value_heads must be > 0"));
        }
        let full_attention_interval = m
            .full_attention_interval
            .map(|v| v as usize)
            .unwrap_or(defaults.full_attention_interval);
        let head_dim = m
            .attention_key_length
            .map(|v| v as usize)
            .unwrap_or(defaults.head_dim);
        let num_attention_heads = m
            .attention_head_count
            .map(|v| v as usize)
            .unwrap_or(defaults.num_attention_heads);
        let num_key_value_heads = m
            .attention_head_count_kv
            .map(|v| v as usize)
            .unwrap_or(defaults.num_key_value_heads);
        if hidden_size == 0
            || num_layers == 0
            || intermediate_size == 0
            || vocab_size == 0
            || head_dim == 0
            || num_attention_heads == 0
            || num_key_value_heads == 0
            || full_attention_interval == 0
        {
            return Err(bad("GGUF architecture dimensions must all be > 0"));
        }
        let linear_conv_kernel_dim = m
            .ssm_conv_kernel
            .map(|v| v as usize)
            .unwrap_or(defaults.linear_conv_kernel_dim);
        if linear_conv_kernel_dim == 0 {
            return Err(bad("ssm.conv_kernel must be > 0"));
        }
        let rotary_dim = m
            .rope_dimension_count
            .map(|v| v as usize)
            .unwrap_or(defaults.rotary_dim);
        let rope_theta = m
            .rope_freq_base
            .map(f64::from)
            .unwrap_or(defaults.rope_theta);
        if !rope_theta.is_finite() || rope_theta <= 0.0 {
            return Err(bad(format!("rope.freq_base {rope_theta} must be finite and > 0")));
        }
        let rms_norm_eps = m
            .rms_norm_eps
            .map(f64::from)
            .unwrap_or(defaults.rms_norm_eps);
        if !rms_norm_eps.is_finite() || rms_norm_eps <= 0.0 {
            return Err(bad(format!(
                "attention.layer_norm_rms_epsilon {rms_norm_eps} must be finite and > 0"
            )));
        }
        let mtp = if self.has_mtp() {
            Some(MtpConfig {
                num_mtp_layers: m.mtp_block_count.unwrap_or(1) as usize,
                layer_index: num_layers,
                eh_in_dim: 2 * hidden_size,
                eh_out_dim: hidden_size,
                uses_full_attention: true,
                hadamard_block,
            })
        } else {
            None
        };
        let cfg = BonsaiConfig {
            name: self
                .model_name
                .clone()
                .or_else(|| self.architecture.clone())
                .unwrap_or_else(|| "bonsai".into()),
            num_layers,
            full_attention_interval,
            hidden_size,
            intermediate_size,
            vocab_size,
            tie_word_embeddings,
            rms_norm_eps,
            hadamard_block,
            group_size: defaults.group_size,
            linear_num_key_heads,
            linear_num_value_heads,
            linear_head_dim,
            linear_conv_kernel_dim,
            gdn_v_grouped: self.hadamard.as_ref().is_some_and(|h| h.gdn_v_grouped),
            num_attention_heads,
            num_key_value_heads,
            head_dim,
            rotary_dim,
            rope_theta,
            mtp,
        };
        cfg.validate().map_err(bad)?;
        Ok(cfg)
    }

    /// Derive the [`AlgebraicProfile`] for `cfg` from `prism.algebraic.*` metadata (defaulting to
    /// [`AlgebraicProfile::stock`] when no `prism.algebraic.*` keys are present).
    pub fn to_algebraic_profile(&self, cfg: &BonsaiConfig) -> Result<AlgebraicProfile, InferenceError> {
        let mut algebraic = AlgebraicProfile::stock(cfg);
        let Some(ref am) = self.algebraic else {
            return Ok(algebraic);
        };
        if am.version.is_none() && am.stage.is_none() {
            return Ok(algebraic);
        }
        algebraic.version = am.version.unwrap_or(1);
        if let Some(ref st) = am.stage {
            algebraic.stage = st.clone();
        }
        let chunk_size = am.chunk_size.unwrap_or(32) as usize;
        if chunk_size == 0 {
            return Err(bad("prism.algebraic.chunk_size must be > 0"));
        }
        algebraic.chunk_size = chunk_size;
        algebraic.anchor_cadence = am.anchor_cadence.map(|v| v as usize);
        let shift_c = f64::from(am.bpmax_shift_c.unwrap_or(4.0));
        if !shift_c.is_finite() {
            return Err(bad("prism.algebraic.bpmax_shift_c must be finite"));
        }
        algebraic.bpmax_shift_c = shift_c;

        algebraic.gdn_mixer_mode = match am.gdn_mixer_mode.as_deref() {
            None | Some("gdn") => MixerMode::Gdn,
            Some("chunked_power_retention_p2") => MixerMode::ChunkedPowerRetentionP2 { chunk_size },
            Some(other) => {
                return Err(bad(format!("unsupported prism.algebraic.gdn_mixer_mode '{other}'")));
            }
        };
        algebraic.attn_mixer_mode = match am.attn_mixer_mode.as_deref() {
            None | Some("softmax_gqa") => MixerMode::SoftmaxGqa,
            Some("bpmax_p4") => MixerMode::BpMaxP4 { shift_c },
            Some(other) => {
                return Err(bad(format!("unsupported prism.algebraic.attn_mixer_mode '{other}'")));
            }
        };
        algebraic.ffn_mode = match am.ffn_mode.as_deref() {
            None | Some("swiglu") => FfnMode::SwiGlu,
            Some("bilinear_glu") => FfnMode::BilinearGlu,
            Some(other) => {
                return Err(bad(format!("unsupported prism.algebraic.ffn_mode '{other}'")));
            }
        };
        let parse_norm_modes = |label: &str, raw: &Option<Vec<u32>>| -> Result<Option<Vec<NormMode>>, InferenceError> {
            match raw {
                None => Ok(None),
                Some(arr) => {
                    let mut out = Vec::with_capacity(arr.len());
                    for &v in arr {
                        match v {
                            0 => out.push(NormMode::RmsNorm),
                            1 => out.push(NormMode::IdentityScale),
                            2 => out.push(NormMode::Identity),
                            other => {
                                return Err(bad(format!("invalid {label} entry {other} (expected 0..=2)")));
                            }
                        }
                    }
                    Ok(Some(out))
                }
            }
        };
        let num_layers = cfg.num_layers;
        let anchors: Vec<usize> = match &am.anchor_barriers {
            Some(arr) => arr.iter().map(|&v| v as usize).collect(),
            None => match algebraic.anchor_cadence {
                Some(cad) => AlgebraicProfile::anchor_barriers_for_cadence(num_layers, cad),
                None => AlgebraicProfile::default_anchor_barriers(num_layers),
            },
        };
        let attn_nm = parse_norm_modes("prism.algebraic.attn_norm_modes", &am.attn_norm_modes)?;
        let post_nm = parse_norm_modes("prism.algebraic.post_norm_modes", &am.post_norm_modes)?;
        let all_rms = attn_nm
            .as_ref()
            .is_none_or(|v| v.iter().all(|&m| m == NormMode::RmsNorm))
            && post_nm
                .as_ref()
                .is_none_or(|v| v.iter().all(|&m| m == NormMode::RmsNorm));
        match am.norm_policy.as_deref() {
            None | Some("all_rmsnorm") if all_rms => {
                algebraic.norm_policy = NormPolicy::AllRmsNorm;
            }
            Some("periodic_anchors") | None | Some("all_rmsnorm") => {
                algebraic.norm_policy = NormPolicy::PeriodicAnchors {
                    anchor_barriers: anchors,
                    attn_norm_modes: attn_nm.unwrap_or_else(|| vec![NormMode::RmsNorm; num_layers]),
                    post_norm_modes: post_nm.unwrap_or_else(|| vec![NormMode::RmsNorm; num_layers]),
                };
            }
            Some(other) => {
                return Err(bad(format!("unsupported prism.algebraic.norm_policy '{other}'")));
            }
        }
        if let Some(ref rds) = am.bpmax_rd {
            if rds.iter().any(|&v| !v.is_finite() || v <= 0.0) {
                return Err(bad("prism.algebraic.bpmax_rd entries must be finite and > 0"));
            }
            algebraic.bpmax_rd = rds.clone();
        }
        algebraic.mtp_attn_mode = match am.mtp_attn_mode.as_deref() {
            None | Some("softmax_gqa") => MixerMode::SoftmaxGqa,
            Some("bpmax_p4") => MixerMode::BpMaxP4 { shift_c },
            Some(other) => {
                return Err(bad(format!("unsupported prism.algebraic.mtp_attn_mode '{other}'")));
            }
        };
        algebraic.mtp_ffn_mode = match am.mtp_ffn_mode.as_deref() {
            None | Some("swiglu") => FfnMode::SwiGlu,
            Some("bilinear_glu") => FfnMode::BilinearGlu,
            Some(other) => {
                return Err(bad(format!("unsupported prism.algebraic.mtp_ffn_mode '{other}'")));
            }
        };
        if let Some(ref mrds) = am.mtp_bpmax_rd {
            if mrds.iter().any(|&v| !v.is_finite() || v <= 0.0) {
                return Err(bad("prism.algebraic.mtp_bpmax_rd entries must be finite and > 0"));
            }
            algebraic.mtp_bpmax_rd = Some(mrds.clone());
        }
        Ok(algebraic)
    }

    /// Read an `F32` or `F16` tensor from the GGUF file as a flat `Vec<f32>`.
    pub fn read_f32_tensor<R: Read + Seek>(
        &self,
        r: &mut R,
        name: &str,
    ) -> Result<Vec<f32>, InferenceError> {
        let t = self
            .find_tensor(name)
            .ok_or_else(|| bad(format!("missing tensor '{name}'")))?;
        let nelem: u64 = t
            .dims
            .iter()
            .try_fold(1u64, |acc, &d| acc.checked_mul(d))
            .ok_or_else(|| bad(format!("tensor {name}: element count overflow")))?;
        let start = self
            .data_start
            .checked_add(t.offset)
            .ok_or_else(|| bad("tensor offset overflow"))?;
        match t.ggml_type {
            GGML_TYPE_F32 => {
                let bytes = nelem
                    .checked_mul(4)
                    .ok_or_else(|| bad(format!("tensor {name}: byte size overflow")))?;
                if start.checked_add(bytes).is_none_or(|end| end > self.file_len) {
                    return Err(bad(format!("tensor {name} extends past EOF")));
                }
                r.seek(SeekFrom::Start(start))?;
                let mut raw = vec![0u8; bytes as usize];
                r.read_exact(&mut raw)?;
                Ok(raw
                    .chunks_exact(4)
                    .map(|c| f32::from_le_bytes([c[0], c[1], c[2], c[3]]))
                    .collect())
            }
            GGML_TYPE_F16 => {
                let bytes = nelem
                    .checked_mul(2)
                    .ok_or_else(|| bad(format!("tensor {name}: byte size overflow")))?;
                if start.checked_add(bytes).is_none_or(|end| end > self.file_len) {
                    return Err(bad(format!("tensor {name} extends past EOF")));
                }
                r.seek(SeekFrom::Start(start))?;
                let mut raw = vec![0u8; bytes as usize];
                r.read_exact(&mut raw)?;
                Ok(raw
                    .chunks_exact(2)
                    .map(|c| f16_to_f32(u16::from_le_bytes([c[0], c[1]])))
                    .collect())
            }
            other => Err(bad(format!(
                "tensor {name}: expected F32/F16, got ggml_type {other}"
            ))),
        }
    }

    /// Read raw `PTQ1_0` block bytes for a 2-D tensor `name`, returning `(k, n, raw_rows)`.
    pub fn read_ptq1_bytes<R: Read + Seek>(
        &self,
        r: &mut R,
        name: &str,
    ) -> Result<(usize, usize, Vec<u8>), InferenceError> {
        let t = self
            .find_tensor(name)
            .ok_or_else(|| bad(format!("missing tensor '{name}'")))?;
        if t.ggml_type != GGML_TYPE_PTQ1_0 || t.dims.len() != 2 {
            return Err(bad(format!(
                "tensor {name}: expected 2-D PTQ1_0, got type={} dims={:?}",
                t.ggml_type, t.dims
            )));
        }
        let (k, n) = (t.dims[0], t.dims[1]);
        if k < TILE as u64 || k % TILE as u64 != 0 || n == 0 {
            return Err(bad(format!("tensor {name}: invalid PTQ1_0 shape {k}x{n}")));
        }
        let bytes = (k / TILE as u64)
            .checked_mul(n)
            .and_then(|b| b.checked_mul(PTQ1_0_BLOCK_BYTES as u64))
            .filter(|&b| b <= MAX_TENSOR_BYTES)
            .ok_or_else(|| bad(format!("tensor {name}: implausible size")))?;
        let start = self
            .data_start
            .checked_add(t.offset)
            .ok_or_else(|| bad("tensor offset overflow"))?;
        if start.checked_add(bytes).is_none_or(|end| end > self.file_len) {
            return Err(bad(format!("tensor {name} extends past the end of the file")));
        }
        r.seek(SeekFrom::Start(start))?;
        let mut rows = vec![0u8; bytes as usize];
        r.read_exact(&mut rows)?;
        Ok((k as usize, n as usize, rows))
    }

    /// Read raw `Q4_0` block bytes for a 2-D tensor `name`, returning `(k, n, raw_rows)`.
    pub fn read_q4_0_bytes<R: Read + Seek>(
        &self,
        r: &mut R,
        name: &str,
    ) -> Result<(usize, usize, Vec<u8>), InferenceError> {
        let t = self
            .find_tensor(name)
            .ok_or_else(|| bad(format!("missing tensor '{name}'")))?;
        if t.ggml_type != GGML_TYPE_Q4_0 || t.dims.len() != 2 {
            return Err(bad(format!(
                "tensor {name}: expected 2-D Q4_0, got type={} dims={:?}",
                t.ggml_type, t.dims
            )));
        }
        let (k, n) = (t.dims[0], t.dims[1]);
        if k < Q4_0_BLOCK_ELEMS as u64 || k % Q4_0_BLOCK_ELEMS as u64 != 0 || n == 0 {
            return Err(bad(format!("tensor {name}: invalid Q4_0 shape {k}x{n}")));
        }
        let bytes = (k / Q4_0_BLOCK_ELEMS as u64)
            .checked_mul(n)
            .and_then(|b| b.checked_mul(Q4_0_BLOCK_BYTES as u64))
            .filter(|&b| b <= MAX_TENSOR_BYTES)
            .ok_or_else(|| bad(format!("tensor {name}: implausible Q4_0 size")))?;
        let start = self
            .data_start
            .checked_add(t.offset)
            .ok_or_else(|| bad("tensor offset overflow"))?;
        if start.checked_add(bytes).is_none_or(|end| end > self.file_len) {
            return Err(bad(format!("tensor {name} extends past the end of the file")));
        }
        r.seek(SeekFrom::Start(start))?;
        let mut rows = vec![0u8; bytes as usize];
        r.read_exact(&mut rows)?;
        Ok((k as usize, n as usize, rows))
    }

    /// Read a single row `row_idx` from a 2-D `PTQ1_0` tensor (e.g. one token embedding row).
    pub fn read_ptq1_row<R: Read + Seek>(
        &self,
        r: &mut R,
        name: &str,
        row_idx: usize,
    ) -> Result<(usize, Vec<u8>), InferenceError> {
        let t = self
            .find_tensor(name)
            .ok_or_else(|| bad(format!("missing tensor '{name}'")))?;
        if t.ggml_type != GGML_TYPE_PTQ1_0 || t.dims.len() != 2 {
            return Err(bad(format!("tensor {name}: expected 2-D PTQ1_0")));
        }
        let (k, n) = (t.dims[0] as usize, t.dims[1] as usize);
        if row_idx >= n || k < TILE || k % TILE != 0 {
            return Err(bad(format!(
                "tensor {name}: row {row_idx} out of bounds for {k}x{n}"
            )));
        }
        let row_bytes = (k / TILE) * PTQ1_0_BLOCK_BYTES;
        let off = self
            .data_start
            .checked_add(t.offset)
            .and_then(|base| base.checked_add((row_idx * row_bytes) as u64))
            .ok_or_else(|| bad("row offset overflow"))?;
        if off
            .checked_add(row_bytes as u64)
            .is_none_or(|end| end > self.file_len)
        {
            return Err(bad(format!("tensor {name} row {row_idx} extends past EOF")));
        }
        r.seek(SeekFrom::Start(off))?;
        let mut buf = vec![0u8; row_bytes];
        r.read_exact(&mut buf)?;
        Ok((k, buf))
    }

    /// Read `tokenizer.ggml.tokens` string table on demand (skipped during normal header parsing).
    pub fn read_tokenizer_tokens<R: Read + Seek>(
        r: &mut R,
    ) -> Result<Option<Vec<String>>, InferenceError> {
        r.seek(SeekFrom::Start(0))?;
        if &read_exact::<_, 4>(r)? != GGUF_MAGIC {
            return Err(bad("missing GGUF magic"));
        }
        let version = rd_u32(r)?;
        if version != 3 {
            return Err(bad(format!("unsupported GGUF version {version}")));
        }
        let _n_tensors = rd_u64(r)?;
        let n_kv = rd_u64(r)?;
        if n_kv > MAX_COUNT {
            return Err(bad("implausible metadata count"));
        }
        for _ in 0..n_kv {
            let key = rd_string(r)?;
            let ty = rd_u32(r)?;
            if key == "tokenizer.ggml.tokens" && ty == 9 {
                return Ok(Some(rd_string_array(r)?));
            }
            skip_value(r, ty, 0)?;
        }
        Ok(None)
    }
}

/// Exact `f16` bits of the integer `1 <= q <= 2048`.
fn f16_of_small_int(q: u32) -> u16 {
    let e = 31 - q.leading_zeros();
    (((e + 15) << 10) | ((q << (10 - e)) & 0x3ff)) as u16
}

/// A 26-byte block that decodes to 128 zero trits (via canonical [`bonsai_model::algebraic::pack_ptq1_0_block`]).
fn zero_block() -> [u8; 26] {
    let blk = bonsai_model::algebraic::pack_ptq1_0_block(&[0i8; PTQ1_0_BLOCK_ELEMS], 0);
    blk[..26].try_into().unwrap()
}

/// Decode raw GGUF `PTQ1_0` bytes (`N` rows of `K / 128` blocks) into exact trits (`N x K` row-major)
/// and exact `f32` group scales (`N x (K / 128)` row-major), delegating to canonical
/// [`bonsai_model::algebraic::decode_ptq1_0_matrix`].
pub fn decode_ptq1_f32_blocks(
    rows: &[u8],
    k: usize,
    n: usize,
) -> Result<(Vec<i8>, Vec<f32>), InferenceError> {
    bonsai_model::algebraic::decode_ptq1_0_matrix(rows, k, n).map_err(bad)
}

/// Per-matrix result of per-column scale requantization; error statistics cover non-zero groups.
#[derive(Clone, Debug, PartialEq)]
pub struct ScaleStats {
    pub mode: ScaleQuantMode,
    /// Per-column scale `col_scales[j]` (length `N`). Real output is `col_scales[j] * y_int[j]`.
    pub col_scales: Vec<f32>,
    /// Summary maximum column step `max_j col_scales[j]`.
    pub step: f32,
    pub max_rel_err: f32,
    pub mean_rel_err: f32,
    pub rms_rel_err: f32,
    pub zero_columns: usize,
}

/// Per-column integer-quantized `PTQ1_0` weight matrix supporting `M = 7`, `M = 8` (`u8`),
/// and `M = 11..=14` (`u16` shared-exponent lossless) scales.
#[derive(Clone, Debug)]
pub struct QuantizedPtq1Matrix {
    pub k: usize,
    pub n: usize,
    pub mode: ScaleQuantMode,
    /// Row-major `N x K` signed trits in `{-1, 0, +1}`.
    pub trits: Vec<i8>,
    /// Row-major `N x (K / 128)` integer group scales `m_{g,j}` in `[0..=2^M - 1]`.
    pub group_scales: Vec<u16>,
    /// Per-column scale `col_scales[j]` (`N`), so `W_approx[j, i] = col_scales[j] * group_scales[j, i/128] * trits[j, i]`.
    pub col_scales: Vec<f32>,
    pub stats: ScaleStats,
}

mod direct;
pub use direct::ptq1_with_column_roots;

impl QuantizedPtq1Matrix {
    /// Convert a `ColMaxNorm7` (`M = 7`, `|trit * q| <= 127`) matrix into a `dark_pouw::IntWeight`
    /// carrying the exact per-column `col_scales`.
    pub fn to_int_weight(&self, name: &str) -> Result<IntWeight, InferenceError> {
        if self.mode != ScaleQuantMode::ColMaxNorm7 {
            return Err(bad(format!(
                "to_int_weight requires ColMaxNorm7 (i8 entries in [-127, 127]), got {:?}",
                self.mode
            )));
        }
        let mut w = vec![0i8; self.k * self.n];
        let (col_l1_max, col_l2sq_max, wmax) = self.expand_and_measure(&mut w);
        Ok(IntWeight {
            name: name.to_string(),
            k: self.k,
            n: self.n,
            w,
            col_scale: self.col_scales.clone(),
            lq: 7,
            col_l2sq_max,
            wmax,
            col_l1_max,
            scale_rel_err_rms: f64::from(self.stats.rms_rel_err),
        })
    }

    fn expand_and_measure(&self, w: &mut [i8]) -> (u64, u64, u32) {
        #[cfg(target_arch = "x86_64")]
        if std::is_x86_feature_detected!("ssse3") && std::is_x86_feature_detected!("popcnt") {
            // SAFETY: required CPU features were detected; expand checks the shape.
            if let Some(bounds) = unsafe { direct::expand(self, w) } {
                return bounds;
            }
        }
        let kb = self.k / TILE;
        let mut col_l2sq_max = 0u64;
        let mut col_l1_max = 0u64;
        let mut wmax = 0u32;
        // Write the transpose in panels so the same 128 output cache lines
        // serve a full column tile. Maintain the exact per-column norms.
        const PANEL: usize = 64;
        for start in (0..self.n).step_by(PANEL) {
            let width = (self.n - start).min(PANEL);
            let mut norms = [(0u64, 0u64); PANEL];
            for bl in 0..kb {
                for (x, (l1, l2)) in norms[..width].iter_mut().enumerate() {
                    let col = start + x;
                    let q = self.group_scales[col * kb + bl] as i16;
                    let base = col * self.k + bl * TILE;
                    for (e, &trit) in self.trits[base..base + TILE].iter().enumerate() {
                        let v = i16::from(trit) * q;
                        debug_assert!((-127..=127).contains(&v));
                        let vi = v as i8;
                        w[(bl * TILE + e) * self.n + col] = vi;
                        let a = vi.unsigned_abs() as u64;
                        *l2 += a * a;
                        *l1 += a;
                        wmax = wmax.max(a as u32);
                    }
                }
            }
            for &(l1, l2) in &norms[..width] {
                col_l2sq_max = col_l2sq_max.max(l2);
                col_l1_max = col_l1_max.max(l1);
            }
        }
        (col_l1_max, col_l2sq_max, wmax)
    }

    /// Exact integer matmul `Y_int = X_int * W_int^T` over `i64` for any mode (`M = 7, 8, 11..=14`).
    pub fn matmul_i64(&self, x_int: &[i16], rows: usize) -> Vec<i64> {
        assert_eq!(x_int.len(), rows * self.k);
        let kb = self.k / TILE;
        let mut out = vec![0i64; rows * self.n];
        for r in 0..rows {
            let xr = &x_int[r * self.k..(r + 1) * self.k];
            for col in 0..self.n {
                let mut acc = 0i64;
                for bl in 0..kb {
                    let q = i64::from(self.group_scales[col * kb + bl]);
                    if q == 0 {
                        continue;
                    }
                    let base_t = col * self.k + bl * TILE;
                    let base_x = bl * TILE;
                    let mut gsum = 0i64;
                    for e in 0..TILE {
                        let t = self.trits[base_t + e];
                        if t > 0 {
                            gsum += i64::from(xr[base_x + e]);
                        } else if t < 0 {
                            gsum -= i64::from(xr[base_x + e]);
                        }
                    }
                    acc += q * gsum;
                }
                out[r * self.n + col] = acc;
            }
        }
        out
    }

    /// Evaluate quantized matmul with per-token `absmax` activations and per-column dequantization.
    pub fn apply_quantized_f32(&self, x: &[f32], rows: usize, b_act: u8) -> Result<Vec<f32>, InferenceError> {
        let qa = quantize_activations_absmax(x, rows, self.k, b_act)?;
        let y_int = self.matmul_i64(&qa.data, rows);
        let mut out = vec![0f32; rows * self.n];
        for r in 0..rows {
            let asc = f64::from(qa.act_scales[r]);
            for col in 0..self.n {
                out[r * self.n + col] =
                    (y_int[r * self.n + col] as f64 * asc * f64::from(self.col_scales[col])) as f32;
            }
        }
        Ok(out)
    }
}

/// Quantize raw GGUF `PTQ1_0` bytes (`N` rows of `K / 128` blocks) using per-column scales in `mode`.
pub fn quantize_ptq1_columns(
    rows: &[u8],
    k: usize,
    n: usize,
    mode: ScaleQuantMode,
) -> Result<QuantizedPtq1Matrix, InferenceError> {
    #[cfg(target_arch = "x86_64")]
    let (trits, scales) = direct::decode(rows, k, n)?;
    #[cfg(not(target_arch = "x86_64"))]
    let (trits, scales) = decode_ptq1_f32_blocks(rows, k, n)?;
    let kb = k / TILE;
    let mut group_scales = vec![0u16; n * kb];
    let mut col_scales = vec![0f32; n];
    let mut nonzero_groups = 0usize;
    let mut zero_columns = 0usize;
    let (mut max_rel, mut sum_rel, mut sum_rel_sq) = (0f32, 0f64, 0f64);
    let mut max_step = 0f32;

    for col in 0..n {
        let mut s_max = 0f32;
        for bl in 0..kb {
            s_max = s_max.max(scales[col * kb + bl]);
        }
        if s_max == 0.0 {
            zero_columns += 1;
            col_scales[col] = 0.0;
            continue;
        }
        let (step, q_max) = mode.column_step(s_max).map_err(bad)?;
        col_scales[col] = step;
        max_step = max_step.max(step);
        for bl in 0..kb {
            let d = scales[col * kb + bl];
            if d == 0.0 {
                group_scales[col * kb + bl] = 0;
            } else {
                let m = mode.quantize_group(d, s_max, step, q_max);
                group_scales[col * kb + bl] = m as u16;
                let rel = ((m as f32 * step - d) / d).abs();
                max_rel = max_rel.max(rel);
                sum_rel += f64::from(rel);
                sum_rel_sq += f64::from(rel) * f64::from(rel);
                nonzero_groups += 1;
            }
        }
    }

    let denom = nonzero_groups.max(1) as f64;
    let stats = ScaleStats {
        mode,
        col_scales: col_scales.clone(),
        step: max_step,
        max_rel_err: max_rel,
        mean_rel_err: (sum_rel / denom) as f32,
        rms_rel_err: (sum_rel_sq / denom).sqrt() as f32,
        zero_columns,
    };
    Ok(QuantizedPtq1Matrix {
        k,
        n,
        mode,
        trits,
        group_scales,
        col_scales,
        stats,
    })
}

/// Per-column integer-quantized `Q4_0` weight matrix supporting `ColMaxNorm7` (`i8` in `[-127, 127]`),
/// `ColMaxNorm8` (`i16` in `[-255, 255]`), and `ColSharedExp(11..=14)` (`i16`).
///
/// Matches `dpw::q4_0_quantize_columns` in `dark-pouw/stream-reinspire.cpp` bit-for-bit.
#[derive(Clone, Debug)]
pub struct QuantizedQ4Matrix {
    pub k: usize,
    pub n: usize,
    pub mode: ScaleQuantMode,
    /// Row-major `K x N` signed `i8` entries in `[-127, 127]` when `mode == ColMaxNorm7`.
    pub w8: Vec<i8>,
    /// Row-major `K x N` signed `i16` entries when `mode` is `ColMaxNorm8` or `ColSharedExp(_)`.
    pub w16: Vec<i16>,
    /// Per-column dequantization scales (`N`): `W_approx[k, j] = col_scales[j] * w[k, j]`.
    pub col_scales: Vec<f32>,
    pub stats: ScaleStats,
}

impl QuantizedQ4Matrix {
    /// Convert a `ColMaxNorm7` (`i8` in `[-127, 127]`) `Q4_0` matrix into a `dark_pouw::IntWeight`.
    pub fn to_int_weight(&self, name: &str) -> Result<IntWeight, InferenceError> {
        if self.mode != ScaleQuantMode::ColMaxNorm7 {
            return Err(bad(format!(
                "Q4_0 to_int_weight requires ColMaxNorm7 (i8 entries in [-127, 127]), got {:?}",
                self.mode
            )));
        }
        let mut col_l2sq_max = 0u64;
        let mut col_l1_max = 0u64;
        let mut wmax = 0u32;
        for col in 0..self.n {
            let mut l2 = 0u64;
            let mut l1 = 0u64;
            for kk in 0..self.k {
                let vi = self.w8[kk * self.n + col];
                debug_assert_ne!(vi, i8::MIN);
                let a = vi.unsigned_abs() as u64;
                l2 += a * a;
                l1 += a;
                wmax = wmax.max(a as u32);
            }
            col_l2sq_max = col_l2sq_max.max(l2);
            col_l1_max = col_l1_max.max(l1);
        }
        Ok(IntWeight {
            name: name.to_string(),
            k: self.k,
            n: self.n,
            w: self.w8.clone(),
            col_scale: self.col_scales.clone(),
            lq: 7,
            col_l2sq_max,
            wmax,
            col_l1_max,
            scale_rel_err_rms: f64::from(self.stats.rms_rel_err),
        })
    }
}

/// Quantize raw GGUF `Q4_0` bytes (`N` rows of `K / 32` blocks, `18 B`/block) per output column,
/// bit-for-bit aligned with `dpw::q4_0_quantize_columns` in `dark-pouw/stream-reinspire.cpp`.
pub fn quantize_q4_0_columns(
    rows: &[u8],
    k: usize,
    n: usize,
    mode: ScaleQuantMode,
) -> Result<QuantizedQ4Matrix, InferenceError> {
    if k < Q4_0_BLOCK_ELEMS || k % Q4_0_BLOCK_ELEMS != 0 || n == 0 {
        return Err(bad(format!("shape {k} x {n} is invalid for Q4_0")));
    }
    let kb = k / Q4_0_BLOCK_ELEMS;
    let need = n
        .checked_mul(kb)
        .and_then(|v| v.checked_mul(Q4_0_BLOCK_BYTES))
        .ok_or_else(|| bad("Q4_0 tensor size overflow"))?;
    if rows.len() != need {
        return Err(bad(format!(
            "Q4_0 tensor holds {} bytes, expected {need}",
            rows.len()
        )));
    }
    let q_max = mode.q_max().map_err(bad)?;
    let mut col_scales = vec![0f32; n];
    let mut w8 = if mode == ScaleQuantMode::ColMaxNorm7 {
        vec![0i8; k * n]
    } else {
        Vec::new()
    };
    let mut w16 = if mode == ScaleQuantMode::ColMaxNorm7 {
        Vec::new()
    } else {
        vec![0i16; k * n]
    };

    let mut zero_columns = 0usize;
    let mut nonzero_elems = 0usize;
    let (mut max_rel, mut sum_rel, mut sum_rel_sq) = (0f32, 0f64, 0f64);
    let mut max_step = 0f32;

    for col in 0..n {
        let mut w_max = 0f32;
        for bl in 0..kb {
            let blk = &rows[(col * kb + bl) * Q4_0_BLOCK_BYTES..][..Q4_0_BLOCK_BYTES];
            let d = f16_to_f32(u16::from_le_bytes([blk[0], blk[1]]));
            if !d.is_finite() {
                return Err(bad(format!(
                    "Q4_0 column {col} block {bl}: scale {d} is not finite"
                )));
            }
            let qs = &blk[2..18];
            for &b in qs {
                let q0 = i32::from(b & 0x0F) - 8;
                let q1 = i32::from(b >> 4) - 8;
                let a0 = ((q0 as f32) * d).abs();
                let a1 = ((q1 as f32) * d).abs();
                if a0 > w_max {
                    w_max = a0;
                }
                if a1 > w_max {
                    w_max = a1;
                }
            }
        }
        if w_max == 0.0 {
            zero_columns += 1;
            col_scales[col] = 0.0;
            continue;
        }
        let (step, _) = mode.column_step(w_max).map_err(bad)?;
        col_scales[col] = step;
        max_step = max_step.max(step);
        let qm_f = f64::from(q_max);
        for bl in 0..kb {
            let blk = &rows[(col * kb + bl) * Q4_0_BLOCK_BYTES..][..Q4_0_BLOCK_BYTES];
            let d = f16_to_f32(u16::from_le_bytes([blk[0], blk[1]]));
            if d == 0.0 {
                continue;
            }
            let qs = &blk[2..18];
            let k0 = bl * Q4_0_BLOCK_ELEMS;
            for e in 0..Q4_0_BLOCK_ELEMS {
                let qv = if e < 16 {
                    i32::from(qs[e] & 0x0F) - 8
                } else {
                    i32::from(qs[e - 16] >> 4) - 8
                };
                if qv == 0 {
                    continue;
                }
                let w_val = f64::from(qv) * f64::from(d);
                let raw = match mode {
                    ScaleQuantMode::ColSharedExp(_) => w_val / f64::from(step),
                    ScaleQuantMode::ColMaxNorm7 | ScaleQuantMode::ColMaxNorm8 => {
                        (w_val * qm_f) / f64::from(w_max)
                    }
                };
                let wi = raw.round().clamp(-qm_f, qm_f) as i16;
                if mode == ScaleQuantMode::ColMaxNorm7 {
                    w8[(k0 + e) * n + col] = wi as i8;
                } else {
                    w16[(k0 + e) * n + col] = wi;
                }
                let approx = f64::from(wi) * f64::from(step);
                let rel = ((approx - w_val) / w_val).abs() as f32;
                max_rel = max_rel.max(rel);
                sum_rel += f64::from(rel);
                sum_rel_sq += f64::from(rel) * f64::from(rel);
                nonzero_elems += 1;
            }
        }
    }

    let denom = nonzero_elems.max(1) as f64;
    let stats = ScaleStats {
        mode,
        col_scales: col_scales.clone(),
        step: max_step,
        max_rel_err: max_rel,
        mean_rel_err: (sum_rel / denom) as f32,
        rms_rel_err: (sum_rel_sq / denom).sqrt() as f32,
        zero_columns,
    };
    Ok(QuantizedQ4Matrix {
        k,
        n,
        mode,
        w8,
        w16,
        col_scales,
        stats,
    })
}

/// Transcode `n` GGUF rows of `k / 128` blocks into `.ptq1` column tiles using **per-column
/// max-normalized 7-bit scales** ([`ScaleQuantMode::ColMaxNorm7`], `m_{g,j} in [0..=127]`).
///
/// Groups whose quantized scale rounds to `0` (including all-zero columns such as dead channels
/// in `blk.0.attn_qkv.weight`) emit an all-zero trit block with `q = 1` so `trit * q == 0`
/// while preserving the court invariant `1 <= q <= 127`.
pub fn transcode_tensor(
    rows: &[u8],
    k: usize,
    n: usize,
) -> Result<(Vec<u8>, ScaleStats), InferenceError> {
    if k < TILE || k % TILE != 0 || n == 0 || n % TILE != 0 {
        return Err(bad(format!("shape {k} x {n} is not a multiple of {TILE}")));
    }
    let kb = k / TILE;
    if rows.len() != n * kb * PTQ1_0_BLOCK_BYTES {
        return Err(bad(format!(
            "tensor holds {} bytes, expected {}",
            rows.len(),
            n * kb * PTQ1_0_BLOCK_BYTES
        )));
    }
    let block = |col: usize, bl: usize| {
        &rows[(col * kb + bl) * PTQ1_0_BLOCK_BYTES..][..PTQ1_0_BLOCK_BYTES]
    };
    let scale = |b: &[u8]| f16_to_f32(u16::from_le_bytes([b[26], b[27]]));

    let mut col_scales = vec![0f32; n];
    let mut col_smax = vec![0f32; n];
    let mut zero_columns = 0usize;
    let mut max_step = 0f32;
    for col in 0..n {
        let mut s_max = 0f32;
        for bl in 0..kb {
            let d = scale(block(col, bl));
            if !d.is_finite() || d < 0.0 {
                return Err(bad(format!(
                    "column {col} group {bl}: scale {d} is not a finite non-negative value"
                )));
            }
            s_max = s_max.max(d);
        }
        col_smax[col] = s_max;
        if s_max == 0.0 {
            zero_columns += 1;
            col_scales[col] = 0.0;
        } else {
            let cs = s_max / 127.0;
            col_scales[col] = cs;
            max_step = max_step.max(cs);
        }
    }
    if zero_columns == n {
        return Err(bad("every group scale is zero"));
    }

    let zero = zero_block();
    let mut nonzero_groups = 0usize;
    let (mut max_rel, mut sum_rel, mut sum_rel_sq) = (0f32, 0f64, 0f64);
    let tile_cols = n / TILE;
    let mut out = Vec::with_capacity(kb * tile_cols * PTQ1_TILE_BYTES);

    for bl in 0..kb {
        for bj in 0..tile_cols {
            let mut qs = [0u8; TILE];
            for (c, q_out) in qs.iter_mut().enumerate() {
                let col = bj * TILE + c;
                let b = block(col, bl);
                let d = scale(b);
                let cs = col_scales[col];
                let m = ScaleQuantMode::ColMaxNorm7.quantize_group(d, col_smax[col], cs, 127);
                if d > 0.0 {
                    let rel = ((m as f32 * cs - d) / d).abs();
                    max_rel = max_rel.max(rel);
                    sum_rel += f64::from(rel);
                    sum_rel_sq += f64::from(rel) * f64::from(rel);
                    nonzero_groups += 1;
                }
                let q_tile = if m == 0 {
                    // Represent exact zero group while preserving court invariant 1 <= q <= 127.
                    out.extend_from_slice(&zero);
                    1u32
                } else {
                    out.extend_from_slice(&b[..26]);
                    m
                };
                out.extend_from_slice(&f16_of_small_int(q_tile).to_le_bytes());
                *q_out = q_tile as u8;
            }
            out.extend_from_slice(&qs);
        }
    }

    let denom = nonzero_groups.max(1) as f64;
    Ok((
        out,
        ScaleStats {
            mode: ScaleQuantMode::ColMaxNorm7,
            col_scales,
            step: max_step,
            max_rel_err: max_rel,
            mean_rel_err: (sum_rel / denom) as f32,
            rms_rel_err: (sum_rel_sq / denom).sqrt() as f32,
            zero_columns,
        },
    ))
}

/// Build an [`IntWeight`] from a [`Ptq1MatrixWorker`] attached to explicit per-column scales.
pub fn worker_to_int_weight_with_col_scales(
    worker: &Ptq1MatrixWorker,
    name: &str,
    col_scales: &[f32],
    rms_rel_err: f32,
) -> Result<IntWeight, InferenceError> {
    if col_scales.len() != worker.n_cols as usize {
        return Err(bad(format!(
            "col_scales len {} != n_cols {}",
            col_scales.len(),
            worker.n_cols
        )));
    }
    let mut iw = worker.to_int_weight(name)?;
    iw.col_scale = col_scales.to_vec();
    iw.lq = 7;
    iw.scale_rel_err_rms = f64::from(rms_rel_err);
    Ok(iw)
}

// -----------------------------------------------------------------------------------------------
// Exact Per-Token Symmetric `absmax` Activation Quantization (NO sigma-clamping!)
// & Exact Balanced-Radix Limb Decomposition for Arbitrary `StreamReinsPIRe` Headroom
// -----------------------------------------------------------------------------------------------

/// Quantize post-Hadamard activations `x` (`rows x k`) via **exact per-token symmetric `absmax`**
/// at `b_act` signed bits (`b_act in 2..=15`, recommended `10` (`[-511, 511]`) or `8` (`[-127, 127]`)).
///
/// Delegates to canonical [`bonsai_model::fast_lm_head::quantize_activations_absmax`].
#[inline]
pub fn quantize_activations_absmax(
    x: &[f32],
    rows: usize,
    k: usize,
    b_act: u8,
) -> Result<QuantizedActivations, InferenceError> {
    bonsai_model::fast_lm_head::quantize_activations_absmax(x, rows, k, b_act).map_err(bad)
}

/// Exact balanced-radix decomposition of `rows x k` signed integers in `[-q_max, q_max]` into
/// `n_limbs` limb matrices stacked vertically (`(n_limbs * rows) x k`), each entry in
/// `[-limb_max, limb_max]` with odd base `B = 2 * limb_max + 1`:
/// `data[r, j] == sum_{p=0}^{n_limbs - 1} B^p * limbs[p * rows + r, j]` with **zero error**.
pub fn split_balanced_radix_i8(
    data: &[i16],
    rows: usize,
    k: usize,
    q_max: i32,
    limb_max: i8,
) -> Result<(Vec<i8>, usize, i64), InferenceError> {
    if limb_max <= 0 {
        return Err(bad("limb_max must be in 1..=127"));
    }
    if data.len() != rows * k {
        return Err(bad("split_balanced_radix_i8: length mismatch"));
    }
    let lmax = i64::from(limb_max);
    let base = 2 * lmax + 1;
    let mut n_limbs = 1usize;
    let mut cap = lmax;
    while cap < i64::from(q_max) {
        n_limbs += 1;
        cap = cap
            .checked_mul(base)
            .and_then(|v| v.checked_add(lmax))
            .ok_or_else(|| bad("balanced-radix capacity overflow"))?;
    }
    let mut limbs = vec![0i8; n_limbs * rows * k];
    for r in 0..rows {
        for j in 0..k {
            let mut v = i64::from(data[r * k + j]);
            for p in 0..n_limbs {
                let rem = v.rem_euclid(base);
                let d = if rem > lmax { rem - base } else { rem };
                debug_assert!((-lmax..=lmax).contains(&d));
                limbs[(p * rows + r) * k + j] = d as i8;
                v = (v - d) / base;
            }
            debug_assert_eq!(v, 0, "balanced-radix decomposition did not terminate at 0");
        }
    }
    Ok((limbs, n_limbs, base))
}

/// Recombine `n_limbs` balanced-radix output matrices (`(n_limbs * rows) x n`) back into
/// exact `rows x n` signed `i128` dot products.
pub fn recombine_balanced_radix_i128(
    limb_outputs: &[i64],
    rows: usize,
    n: usize,
    n_limbs: usize,
    base: i64,
) -> Vec<i128> {
    assert_eq!(limb_outputs.len(), n_limbs * rows * n);
    let mut out = vec![0i128; rows * n];
    let mut weight = 1i128;
    for p in 0..n_limbs {
        let slice = &limb_outputs[p * rows * n..(p + 1) * rows * n];
        for (acc, &v) in out.iter_mut().zip(slice.iter()) {
            *acc += weight * i128::from(v);
        }
        weight *= i128::from(base);
    }
    out
}

// -----------------------------------------------------------------------------------------------
// Dispute58 2-Level Court Commitments: `(w_mat_root, h_mat_root)` via Parallel Blockwise NTT
// -----------------------------------------------------------------------------------------------

/// SHA-256 domain separation tags matching `hfhss_wire::col_dispute` `Dispute58` `W` matrix tree.
pub const W_COL_LEAF_DOMAIN: &[u8] = b"DPW/WCOL/CHUNK/v1";
pub const W_COL_NODE_DOMAIN: &[u8] = b"DPW/WCOL/NODE/v1";
pub const W_MAT_LEAF_DOMAIN: &[u8] = b"DPW/WMAT/COL/v1";
pub const W_MAT_NODE_DOMAIN: &[u8] = b"DPW/WMAT/NODE/v1";

#[inline]
pub fn w_col_leaf_digest(group_idx: u32, block_28: &[u8; PTQ1_0_BLOCK_BYTES]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(W_COL_LEAF_DOMAIN);
    h.update(group_idx.to_le_bytes());
    h.update(block_28);
    h.finalize().into()
}

#[inline]
pub fn w_col_node_digest(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(W_COL_NODE_DOMAIN);
    h.update(left);
    h.update(right);
    h.finalize().into()
}

#[inline]
pub fn w_matrix_leaf_digest(col: u32, col_root: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(W_MAT_LEAF_DOMAIN);
    h.update(col.to_le_bytes());
    h.update(col_root);
    h.finalize().into()
}

#[inline]
pub fn w_matrix_node_digest(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(W_MAT_NODE_DOMAIN);
    h.update(left);
    h.update(right);
    h.finalize().into()
}

/// Level-1 SHA-256 Merkle root over one column's `K / 128` 28-byte `PTQ1_0` blocks (zero-padded
/// to the next power of two), byte-identical to `Dispute58` `DOM_WCOL_LEAF` / `DOM_WCOL_NODE`.
pub fn w_col_root(blocks: &[[u8; PTQ1_0_BLOCK_BYTES]]) -> [u8; 32] {
    if blocks.is_empty() {
        return Sha256::digest(W_COL_NODE_DOMAIN).into();
    }
    let sz = blocks.len().next_power_of_two();
    let mut nodes = vec![[0u8; 32]; 2 * sz];
    for (g, blk) in blocks.iter().enumerate() {
        nodes[sz + g] = w_col_leaf_digest(g as u32, blk);
    }
    for i in (1..sz).rev() {
        nodes[i] = w_col_node_digest(&nodes[2 * i], &nodes[2 * i + 1]);
    }
    nodes[1]
}

/// Level-2 SHA-256 Merkle root over all `N` column roots `w_col_root[0..N]` (zero-padded to the
/// next power of two), byte-identical to `Dispute58` `DOM_WMAT_LEAF` / `DOM_WMAT_NODE`.
pub fn w_matrix_root(col_roots: &[[u8; 32]]) -> [u8; 32] {
    if col_roots.is_empty() {
        return Sha256::digest(W_MAT_NODE_DOMAIN).into();
    }
    let sz = col_roots.len().next_power_of_two();
    let mut nodes = vec![[0u8; 32]; 2 * sz];
    for (col, root) in col_roots.iter().enumerate() {
        nodes[sz + col] = w_matrix_leaf_digest(col as u32, root);
    }
    for i in (1..sz).rev() {
        nodes[i] = w_matrix_node_digest(&nodes[2 * i], &nodes[2 * i + 1]);
    }
    nodes[1]
}

/// Compute the 2-level `Dispute58` `(w_mat_root, w_col_roots)` directly from transcoded `.ptq1`
/// column tiles (`128 x 128` tiles), parallelized across all `dim_n` columns with `rayon`.
///
/// Each committed 28-byte block carries the tile's integer scale `q` (the `i8` trailer
/// `tile[3584 + c]` that [`Ptq1MatrixWorker`] multiplies into `Y`) as `i16` LE in bytes `26..28`,
/// which is how `ScaleMode::ColMaxNorm7Int` decodes it. The `.ptq1` block itself stores
/// `f16_of_small_int(q)` there; committing those bytes would make the court read
/// `q = 127` as `0x57F0 = 22512`. Byte-identical to
/// `dispute58::host::build_w_mat_tree_from_ptq1_tiles(tiles, k, n, true)`.
pub fn w_matrix_root_from_ptq1_tiles(
    tiles: &[u8],
    dim_k: usize,
    dim_n: usize,
) -> Result<([u8; 32], Vec<[u8; 32]>), InferenceError> {
    if dim_k < TILE || dim_n == 0 || dim_k % TILE != 0 || dim_n % TILE != 0 {
        return Err(bad(format!("w_matrix_root: shape {dim_k}x{dim_n} is not a multiple of {TILE}")));
    }
    let groups = dim_k / TILE;
    let tile_cols = dim_n / TILE;
    let expected = groups * tile_cols * PTQ1_TILE_BYTES;
    if tiles.len() != expected {
        return Err(bad(format!(
            "w_matrix_root: tile byte len {} != expected {expected}",
            tiles.len()
        )));
    }
    let col_roots: Vec<[u8; 32]> = (0..dim_n)
        .into_par_iter()
        .map(|col| {
            let bj = col / TILE;
            let c = col % TILE;
            let mut col_blocks = Vec::with_capacity(groups);
            for bl in 0..groups {
                let tile_off = (bl * tile_cols + bj) * PTQ1_TILE_BYTES;
                let blk_off = tile_off + c * PTQ1_0_BLOCK_BYTES;
                let mut blk: [u8; PTQ1_0_BLOCK_BYTES] =
                    tiles[blk_off..blk_off + PTQ1_0_BLOCK_BYTES].try_into().unwrap();
                let q = tiles[tile_off + TILE * PTQ1_0_BLOCK_BYTES + c] as i8;
                blk[26..28].copy_from_slice(&i16::from(q).to_le_bytes());
                col_blocks.push(blk);
            }
            w_col_root(&col_blocks)
        })
        .collect();
    let root = w_matrix_root(&col_roots);
    Ok((root, col_roots))
}

/// Complete `Dispute58` model-registration commitments for one matrix: both the 2-level `PTQ1_0`
/// weight commitment (`w_mat_root`) and the 2-level NTT-extracted `H'_W` packing operator
/// commitment (`h_mat_root`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MatrixCourtRoots {
    pub w_mat_root: [u8; 32],
    pub h_mat_root: [u8; 32],
    pub w_col_roots: Vec<[u8; 32]>,
    pub h_col_roots: Vec<[u8; 32]>,
    pub case_a_len: u32,
    pub ring_n: u32,
    pub ell: u32,
    pub z_bits: u32,
}

/// Compute `(w_mat_root, h_mat_root)` for one matrix using parallel `rayon` column hashing for
/// `w_mat_root` and blockwise `O(ell * n^2 log n)` NTT extraction ([`h_matrix_root_ntt`], backed
/// by `extract_h_prime_block_ntt`, never the `O(ell * n^2)` per-row extractor) for `h_mat_root`.
pub fn compute_matrix_court_roots(
    tiles: &[u8],
    iw: &IntWeight,
    params: &StreamParams,
    crs_seed: &Digest,
    layer_id: u64,
) -> Result<MatrixCourtRoots, InferenceError> {
    let (w_res, h_res) = rayon::join(
        || w_matrix_root_from_ptq1_tiles(tiles, iw.k, iw.n),
        || h_matrix_root_ntt(params, crs_seed, layer_id, iw),
    );
    let (w_mat_root, w_col_roots) = w_res?;
    let (h_mat_root, h_col_roots) = h_res?;
    Ok(MatrixCourtRoots {
        w_mat_root,
        h_mat_root,
        w_col_roots,
        h_col_roots,
        case_a_len: (params.ell * params.n) as u32,
        ring_n: params.n as u32,
        ell: params.ell as u32,
        z_bits: params.z_bits,
    })
}

/// Options controlling GGUF import and optional `Dispute58` court root generation.
#[derive(Clone, Copy, Debug)]
pub struct ImportOptions {
    /// When `true`, compute 2-level SHA-256 `Dispute58` `(w_mat_root, h_mat_root)` commitments
    /// using parallel blockwise NTT extraction (`h_matrix_root_ntt`).
    pub compute_court_roots: bool,
    /// Lattice security profile for `h_mat_root` generation (`Everyday80` default).
    pub security: SecurityTier,
    /// Optional test-only `StreamParams` override (`None` in production).
    pub stream_params_override: Option<StreamParams>,
    /// Public CRS seed (`STREAM_CRS` default).
    pub crs_seed: Digest,
}

impl Default for ImportOptions {
    fn default() -> Self {
        Self {
            compute_court_roots: false,
            security: SecurityTier::Everyday80,
            stream_params_override: None,
            crs_seed: STREAM_CRS,
        }
    }
}

impl ImportOptions {
    pub fn stream_params(&self) -> StreamParams {
        self.stream_params_override
            .unwrap_or_else(|| self.security.stream_profile().params())
    }
}

// -----------------------------------------------------------------------------------------------
// Manifest Types & Importer
// -----------------------------------------------------------------------------------------------

/// One matrix written by [`import_gguf`].
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ImportedMatrix {
    pub matrix_idx: u32,
    pub tensor: String,
    pub dim_k: u32,
    pub dim_n: u32,
    /// File name relative to the output directory.
    pub file: String,
    pub weight_root: String,
    /// Optional 2-level SHA-256 `Dispute58` `W` matrix root (`DPW/WMAT/COL/v1`, hex).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub w_mat_root: Option<String>,
    /// Optional 2-level SHA-256 `Dispute58` `H'_W` packing operator root (`DPW/HMAT/COL/v1`, hex).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub h_mat_root: Option<String>,
    /// Length of each `H'_W` row (`ell * n`) committed under `h_mat_root`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub case_a_len: Option<u32>,
    /// Summary maximum per-column step (`max_j col_scales[j]`).
    pub scale_step: f32,
    /// Scale quantization mode used when transcoding this matrix.
    #[serde(default)]
    pub scale_mode: ScaleQuantMode,
    /// Per-column dequantization scales `col_scales[j] = s_{max,j} / (2^M - 1)` (length `dim_n`).
    #[serde(default)]
    pub col_scales: Vec<f32>,
    pub max_scale_rel_err: f32,
    pub mean_scale_rel_err: f32,
    #[serde(default)]
    pub rms_scale_rel_err: f32,
}

/// The import manifest written next to the `.ptq1` files.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ImportManifest {
    pub architecture: Option<String>,
    #[serde(default)]
    pub model_name: Option<String>,
    #[serde(default)]
    pub hadamard: Option<PrismHadamardMeta>,
    #[serde(default)]
    pub has_mtp: bool,
    pub manifest_root: String,
    pub matrices: Vec<ImportedMatrix>,
}

pub const IMPORT_MANIFEST_FILE: &str = "import.json";

impl ImportManifest {
    pub fn load(dir: &Path) -> Result<Self, InferenceError> {
        let raw = std::fs::read(dir.join(IMPORT_MANIFEST_FILE))?;
        serde_json::from_slice(&raw).map_err(|e| bad(format!("{IMPORT_MANIFEST_FILE}: {e}")))
    }

    /// `(K, N, path)` of every matrix in `matrix_idx` order.
    pub fn matrix_specs(&self, dir: &Path) -> Vec<(u32, u32, PathBuf)> {
        self.matrices
            .iter()
            .map(|m| (m.dim_k, m.dim_n, dir.join(&m.file)))
            .collect()
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// Block index of a `blk.<i>.<name>` tensor.
fn layer_of(name: &str) -> Option<u32> {
    name.strip_prefix("blk.")?.split('.').next()?.parse().ok()
}

/// Whether to import `t`: a 2-D `PTQ1_0` projection of a transformer block (including `blk.64` MTP)
/// or an `mtp.*` projection (`mtp.eh_proj.weight`) in `layers`.
fn selected(t: &TensorInfo, layers: &Option<Range<u32>>, mtp_layer: Option<u32>) -> bool {
    if t.ggml_type != GGML_TYPE_PTQ1_0 || t.dims.len() != 2 {
        return false;
    }
    if let Some(l) = layer_of(&t.name) {
        return layers.as_ref().is_none_or(|r| r.contains(&l));
    }
    if t.name.starts_with("mtp.") {
        return match (layers, mtp_layer) {
            (None, _) => true,
            (Some(r), Some(ml)) => r.contains(&ml),
            (Some(_), None) => false,
        };
    }
    false
}

fn file_stem(name: &str) -> String {
    name.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '.' || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

/// Import the `PTQ1_0` projection tensors of `gguf` (blocks in `layers`, or all including `blk.64`
/// / `mtp.*`) into `out_dir`. Matrices are indexed in file order. Returns the manifest, also
/// written as `import.json`.
pub fn import_gguf(
    gguf: &Path,
    out_dir: &Path,
    layers: Option<Range<u32>>,
) -> Result<ImportManifest, InferenceError> {
    import_gguf_with_options(gguf, out_dir, layers, ImportOptions::default())
}

/// Import the `PTQ1_0` projection tensors of `gguf` with explicit [`ImportOptions`], optionally
/// computing 2-level `Dispute58` `(w_mat_root, h_mat_root)` court commitments via parallel
/// blockwise NTT extraction (`--compute-court-roots`).
pub fn import_gguf_with_options(
    gguf: &Path,
    out_dir: &Path,
    layers: Option<Range<u32>>,
    opts: ImportOptions,
) -> Result<ImportManifest, InferenceError> {
    let mut f = BufReader::new(File::open(gguf)?);
    let header = GgufHeader::read(&mut f)?;
    std::fs::create_dir_all(out_dir)?;
    let mtp_layer = header.trunk_block_count();
    let has_mtp = header.has_mtp();
    let picked: Vec<&TensorInfo> = header
        .tensors
        .iter()
        .filter(|t| selected(t, &layers, mtp_layer))
        .collect();
    if picked.is_empty() {
        return Err(bad("no PTQ1_0 projection tensors selected"));
    }
    if picked.len() > dreggference_wire::protocol::MAX_MANIFEST_MATRICES as usize {
        return Err(bad(format!(
            "{} matrices exceed the manifest limit; narrow --layers",
            picked.len()
        )));
    }
    let stream_params = opts.stream_params();
    let mut matrices = Vec::with_capacity(picked.len());
    let mut entries = Vec::with_capacity(picked.len());
    for (idx, t) in picked.iter().enumerate() {
        let (k, n) = (t.dims[0], t.dims[1]);
        let bytes = (k / TILE as u64)
            .checked_mul(n)
            .and_then(|b| b.checked_mul(PTQ1_0_BLOCK_BYTES as u64))
            .filter(|&b| b <= MAX_TENSOR_BYTES)
            .ok_or_else(|| bad(format!("tensor {}: implausible size", t.name)))?;
        let start = header
            .data_start
            .checked_add(t.offset)
            .ok_or_else(|| bad("tensor offset overflow"))?;
        if start
            .checked_add(bytes)
            .is_none_or(|end| end > header.file_len)
        {
            return Err(bad(format!(
                "tensor {} extends past the end of the file",
                t.name
            )));
        }
        f.seek(SeekFrom::Start(start))?;
        let mut rows = vec![0u8; bytes as usize];
        f.read_exact(&mut rows)?;
        let (tiles, stats) = transcode_tensor(&rows, k as usize, n as usize)
            .map_err(|e| bad(format!("tensor {}: {e}", t.name)))?;
        let file = format!("{idx:04}-{}.ptq1", file_stem(&t.name));
        let path = out_dir.join(&file);
        let mut w = tempfile::NamedTempFile::new_in(out_dir)?;
        w.write_all(&tiles)?;
        w.as_file().sync_all()?;
        w.persist(&path).map_err(|e| e.error)?;
        let worker = Ptq1MatrixWorker::from_mmap(1, k as u32, n as u32, &path)?;
        let root = worker.weight_root()?;
        let (w_mat_root, h_mat_root, case_a_len) = if opts.compute_court_roots {
            let iw = worker_to_int_weight_with_col_scales(
                &worker,
                &t.name,
                &stats.col_scales,
                stats.rms_rel_err,
            )?;
            let court = compute_matrix_court_roots(
                &tiles,
                &iw,
                &stream_params,
                &opts.crs_seed,
                idx as u64,
            )?;
            (
                Some(hex(&court.w_mat_root)),
                Some(hex(&court.h_mat_root)),
                Some(court.case_a_len),
            )
        } else {
            (None, None, None)
        };
        entries.push(ManifestEntry {
            matrix_idx: idx as u32,
            dim_k: k as u32,
            dim_n: n as u32,
            matrix_ptq1_root: root,
        });
        matrices.push(ImportedMatrix {
            matrix_idx: idx as u32,
            tensor: t.name.clone(),
            dim_k: k as u32,
            dim_n: n as u32,
            file,
            weight_root: hex(&root),
            w_mat_root,
            h_mat_root,
            case_a_len,
            scale_step: stats.step,
            scale_mode: stats.mode,
            col_scales: stats.col_scales,
            max_scale_rel_err: stats.max_rel_err,
            mean_scale_rel_err: stats.mean_rel_err,
            rms_scale_rel_err: stats.rms_rel_err,
        });
    }
    let root = manifest_root(sha256, &entries)
        .ok_or_else(|| bad("failed to compute the ModelManifest root"))?;
    let manifest = ImportManifest {
        architecture: header.architecture,
        model_name: header.model_name,
        hadamard: header.hadamard,
        has_mtp,
        manifest_root: hex(&root),
        matrices,
    };
    let json = serde_json::to_vec_pretty(&manifest).map_err(|e| bad(e.to_string()))?;
    std::fs::write(out_dir.join(IMPORT_MANIFEST_FILE), json)?;
    Ok(manifest)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Pack 128 signed trits into 26 canonical `PTQ1_0` bytes via `bonsai-model`.
    fn pack_trits(trits: &[i8; 128]) -> [u8; 26] {
        bonsai_model::algebraic::pack_ptq1_0_block(trits, 0)[..26]
            .try_into()
            .unwrap()
    }

    /// Encode a positive finite `f32` into nearest `f16` bits via `bonsai-model`.
    fn f32_to_f16_pos(val: f32) -> u16 {
        assert!(val >= 0.0 && val.is_finite());
        bonsai_model::algebraic::f32_to_f16(val)
    }

    fn lcg(seed: &mut u64) -> u64 {
        *seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        *seed >> 33
    }

    /// `n` rows x `kb` blocks of random trits with per-column varying positive f16 scales,
    /// including an all-zero column and a single zero-scale group.
    fn gguf_rows_with_wide_col_dr(k: usize, n: usize, seed: &mut u64) -> (Vec<u8>, Vec<i8>, Vec<f32>) {
        let kb = k / 128;
        let mut rows = Vec::new();
        let mut trits_all = vec![0i8; k * n]; // input-major K x N
        let mut scales = vec![0f32; n * kb];
        for col in 0..n {
            // Span ~4,000x across columns (simulating Bonsai-27B's 8,880x cross-column DR!)
            // while keeping within-column ratio ~1.0x..2.0x.
            let col_base: f32 = if col == n - 1 {
                0.0 // all-zero dead column (as in real blk.0.attn_qkv.weight)
            } else if col % 7 == 0 {
                0.001 // tiny channel
            } else if col % 7 == 1 {
                4.0 // huge channel (4,000x larger!)
            } else {
                0.05 * (1.0 + (col % 5) as f32 * 0.2)
            };
            for bl in 0..kb {
                let mut t = [0i8; 128];
                for (e, v) in t.iter_mut().enumerate() {
                    *v = (lcg(seed) % 3) as i8 - 1;
                    trits_all[(bl * 128 + e) * n + col] = *v;
                }
                let mut d_bits = if col_base == 0.0 {
                    0u16
                } else {
                    let jitter = 0.75 + 0.5 * ((lcg(seed) % 100) as f32 / 100.0);
                    f32_to_f16_pos(col_base * jitter)
                };
                if col % 5 == 3 && bl == 0 {
                    d_bits = 0; // a zero-scale group whose trits are non-zero
                }
                scales[col * kb + bl] = f16_to_f32(d_bits);
                rows.extend_from_slice(&pack_trits(&t));
                rows.extend_from_slice(&d_bits.to_le_bytes());
            }
        }
        (rows, trits_all, scales)
    }

    fn put_string(v: &mut Vec<u8>, s: &str) {
        v.extend_from_slice(&(s.len() as u64).to_le_bytes());
        v.extend_from_slice(s.as_bytes());
    }

    fn write_gguf_with_meta(
        path: &Path,
        extra_kv: &[u8],
        extra_kv_count: u64,
        tensors: &[(&str, usize, usize)],
        rows: &[Vec<u8>],
    ) {
        let mut h = Vec::new();
        h.extend_from_slice(b"GGUF");
        h.extend_from_slice(&3u32.to_le_bytes());
        h.extend_from_slice(&((tensors.len() + 1) as u64).to_le_bytes());
        h.extend_from_slice(&(4u64 + extra_kv_count).to_le_bytes());
        put_string(&mut h, "general.architecture");
        h.extend_from_slice(&8u32.to_le_bytes());
        put_string(&mut h, "qwen35");
        put_string(&mut h, "tokenizer.chat_template");
        h.extend_from_slice(&8u32.to_le_bytes());
        put_string(&mut h, &"x".repeat(10_000));
        put_string(&mut h, "tokenizer.tokens");
        h.extend_from_slice(&9u32.to_le_bytes());
        h.extend_from_slice(&8u32.to_le_bytes());
        h.extend_from_slice(&3u64.to_le_bytes());
        for s in ["a", "bb", "ccc"] {
            put_string(&mut h, s);
        }
        put_string(&mut h, "tokenizer.scores");
        h.extend_from_slice(&9u32.to_le_bytes());
        h.extend_from_slice(&6u32.to_le_bytes());
        h.extend_from_slice(&5u64.to_le_bytes());
        h.extend_from_slice(&[0u8; 20]);
        h.extend_from_slice(extra_kv);

        let mut data = vec![0u8; 512];
        let mut infos = Vec::new();
        put_string(&mut infos, "output_norm.weight");
        infos.extend_from_slice(&1u32.to_le_bytes());
        infos.extend_from_slice(&128u64.to_le_bytes());
        infos.extend_from_slice(&0u32.to_le_bytes());
        infos.extend_from_slice(&0u64.to_le_bytes());
        for ((name, k, n), r) in tensors.iter().zip(rows) {
            put_string(&mut infos, name);
            infos.extend_from_slice(&2u32.to_le_bytes());
            infos.extend_from_slice(&(*k as u64).to_le_bytes());
            infos.extend_from_slice(&(*n as u64).to_le_bytes());
            infos.extend_from_slice(&GGML_TYPE_PTQ1_0.to_le_bytes());
            infos.extend_from_slice(&(data.len() as u64).to_le_bytes());
            data.extend_from_slice(r);
            while data.len() % 32 != 0 {
                data.push(0);
            }
        }
        h.extend_from_slice(&infos);
        while h.len() % 32 != 0 {
            h.push(0);
        }
        h.extend_from_slice(&data);
        std::fs::write(path, h).unwrap();
    }

    #[test]
    fn direct_commitments_match_transcoded_tiles_and_zero_groups() {
        let mut seed = 991;
        for n in [16, 128, 256, 257] {
            let k = TILE * 3;
            let (mut raw, _, _) = gguf_rows_with_wide_col_dr(k, n, &mut seed);
            // Force one positive group to round to q = 0.
            raw[26..28].copy_from_slice(&1u16.to_le_bytes());
            let (iw, roots) = ptq1_with_column_roots(&raw, k, n, "a+b").unwrap();
            let reference = transcode_tensor(&raw, k, n).ok()
                .map(|(tiles, _)| w_matrix_root_from_ptq1_tiles(&tiles, k, n).unwrap().1);
            assert_eq!(roots, reference);
            assert_eq!(iw.name, "a+b");
            raw.fill(0);
            let (zero, no_root) = ptq1_with_column_roots(&raw, k, n, "empty").unwrap();
            assert!(no_root.is_none());
            assert!(zero.w.iter().all(|&x| x == 0));
        }
    }

    #[cfg(target_arch = "x86_64")]
    #[test]
    fn packed_decode_matches_canonical_for_every_byte_and_tail() {
        let raw: Vec<_> = (0..=255u8).flat_map(|x| {
            let mut b = [x; 28];
            b[26..].copy_from_slice(&u16::from(x).to_le_bytes());
            b
        }).collect();
        assert_eq!(direct::decode(&raw, TILE, 256).unwrap(),
                   decode_ptq1_f32_blocks(&raw, TILE, 256).unwrap());
        assert!(direct::decode(&raw[..27], TILE, 1).is_err());
        let mut nan = [0u8; 28];
        nan[27] = 0x7f;
        assert!(direct::decode(&nan, TILE, 1).is_err());
    }

    #[test]
    fn panel_transpose_preserves_values_and_noise_bounds() {
        let k = 3 * TILE;
        let mut seed = 271;
        for n in [1, 63, 64, 65, 129] {
            let (raw, trits, _) = gguf_rows_with_wide_col_dr(k, n, &mut seed);
            let q = quantize_ptq1_columns(&raw, k, n, ScaleQuantMode::ColMaxNorm7).unwrap();
            let iw = q.to_int_weight("test").unwrap();
            let (mut l1_max, mut l2_max, mut wmax) = (0, 0, 0);
            for j in 0..n {
                let (mut l1, mut l2) = (0u64, 0u64);
                for i in 0..k {
                    let value = trits[i * n + j] * q.group_scales[j * 3 + i / TILE] as i8;
                    assert_eq!(iw.w[i * n + j], value);
                    let abs = u64::from(value.unsigned_abs());
                    l1 += abs;
                    l2 += abs * abs;
                    wmax = wmax.max(abs as u32);
                }
                l1_max = l1_max.max(l1);
                l2_max = l2_max.max(l2);
            }
            assert_eq!((iw.col_l1_max, iw.col_l2sq_max, iw.wmax), (l1_max, l2_max, wmax));
        }
    }

    #[test]
    fn imports_projection_tensors_with_per_column_scales_under_4000x_tensor_dr() {
        let dir = tempfile::tempdir().unwrap();
        let mut seed = 7;
        let specs = [
            ("blk.0.attn_qkv.weight", 256usize, 128usize),
            ("blk.1.ffn_down.weight", 384, 256),
        ];
        let src: Vec<_> = specs
            .iter()
            .map(|&(_, k, n)| gguf_rows_with_wide_col_dr(k, n, &mut seed))
            .collect();
        let gguf = dir.path().join("m.gguf");
        write_gguf_with_meta(
            &gguf,
            &[],
            0,
            &specs,
            &src.iter().map(|s| s.0.clone()).collect::<Vec<_>>(),
        );

        let out = dir.path().join("out");
        let m = import_gguf(&gguf, &out, None).unwrap();
        assert_eq!(m.architecture.as_deref(), Some("qwen35"));
        assert_eq!(m.matrices.len(), 2);
        assert_eq!(m, ImportManifest::load(&out).unwrap());

        for (i, ((_, k, n), (_, trits, scales))) in specs.iter().zip(&src).enumerate() {
            let im = &m.matrices[i];
            assert_eq!((im.dim_k as usize, im.dim_n as usize), (*k, *n));
            assert_eq!(im.scale_mode, ScaleQuantMode::ColMaxNorm7);
            assert_eq!(im.col_scales.len(), *n);
            assert_eq!(im.col_scales[*n - 1], 0.0, "dead zero column has col_scale == 0");

            let w = Ptq1MatrixWorker::from_mmap(1, *k as u32, *n as u32, &out.join(&im.file))
                .unwrap();
            let int_w = w.decode_int_weights().unwrap();
            let kb = k / 128;
            for kk in 0..*k {
                for c in 0..*n {
                    let d = scales[c * kb + kk / 128];
                    let s_max = (0..kb).map(|bl| scales[c * kb + bl]).fold(0f32, f32::max);
                    let q = ScaleQuantMode::ColMaxNorm7.quantize_group(d, s_max, im.col_scales[c], 127) as i16;
                    assert_eq!(
                        int_w[kk * n + c],
                        i16::from(trits[kk * n + c]) * q,
                        "k={kk} col={c}"
                    );
                }
            }
            // Under 4,000x cross-column DR, old per-tensor quantization had >3000% error!
            // Per-column ColMaxNorm7 keeps max_rel_err < 1.5% across every single non-zero group!
            assert!(
                im.max_scale_rel_err < 0.015,
                "per-column max_rel_err={} too high",
                im.max_scale_rel_err
            );
            assert!(
                im.rms_scale_rel_err < 0.006,
                "per-column rms_rel_err={} too high",
                im.rms_scale_rel_err
            );
            assert_eq!(im.weight_root, hex(&w.weight_root().unwrap()));
        }
    }

    #[test]
    fn col_max_norm_8_and_shared_exp_14_lossless_scale_modes() {
        let mut seed = 19;
        let (rows, _, _) = gguf_rows_with_wide_col_dr(512, 128, &mut seed);
        let q7 = quantize_ptq1_columns(&rows, 512, 128, ScaleQuantMode::ColMaxNorm7).unwrap();
        let q8 = quantize_ptq1_columns(&rows, 512, 128, ScaleQuantMode::ColMaxNorm8).unwrap();
        let q12 = quantize_ptq1_columns(&rows, 512, 128, ScaleQuantMode::ColSharedExp(12)).unwrap();
        let q14 = quantize_ptq1_columns(&rows, 512, 128, ScaleQuantMode::ColSharedExp(14)).unwrap();

        assert_eq!(q7.stats.zero_columns, 1);
        assert!(q8.stats.rms_rel_err < q7.stats.rms_rel_err * 0.6);
        assert!(q12.stats.max_rel_err < 1e-3);
        // At M = 14, all within-column ratios <= 2x (< 16x = 4 octaves) are bit-exact f16!
        assert_eq!(
            q14.stats.max_rel_err, 0.0,
            "ColSharedExp(14) must be exact (0.0 error) for <=16x within-column f16 ratios"
        );
        // Verify IntWeight bridge on ColMaxNorm7
        let iw = q7.to_int_weight("test_w").unwrap();
        assert_eq!(iw.col_scale, q7.col_scales);
        assert_eq!((iw.k, iw.n), (512, 128));
    }

    #[test]
    fn nextn_block_is_counted_in_block_count_and_its_quantization_is_checked() {
        let head = ["eh_proj", "enorm", "hnorm", "shared_head_norm"];
        let block = ["attn_q", "attn_k", "attn_v", "attn_output", "ffn_gate", "ffn_up", "ffn_down"];
        let header = |proj_type: u32| GgufHeader {
            architecture: Some("qwen35".into()),
            model_name: None,
            arch_meta: GgufArchMeta {
                block_count: Some(65),
                nextn_predict_layers: Some(1),
                ..GgufArchMeta::default()
            },
            hadamard: None,
            algebraic: None,
            tensors: block
                .iter()
                .map(|part| (format!("blk.64.{part}.weight"), proj_type))
                .chain(head.iter().map(|part| {
                    let ty = if *part == "eh_proj" { proj_type } else { 0 };
                    (format!("blk.64.nextn.{part}.weight"), ty)
                }))
                .map(|(name, ggml_type)| TensorInfo {
                    name,
                    dims: vec![128, 128],
                    ggml_type,
                    offset: 0,
                })
                .collect(),
            data_start: 0,
            file_len: 0,
        };
        // The layout of the 27B release: 64 trunk blocks, then `blk.64` holding the head in Q4_0.
        let q4 = header(GGML_TYPE_Q4_0);
        assert_eq!(q4.trunk_block_count(), Some(64));
        assert!(q4.has_mtp());
        assert_eq!(q4.mtp_tensor_name(64, "eh_proj"), "blk.64.nextn.eh_proj.weight");
        assert!(!q4.mtp_head_is_ptq1(64));
        assert!(q4.mtp_head_is_supported(64));
        assert!(header(GGML_TYPE_PTQ1_0).mtp_head_is_ptq1(64));
        assert!(header(GGML_TYPE_PTQ1_0).mtp_head_is_supported(64));
        assert!(!header(GGML_TYPE_F16).mtp_head_is_supported(64));
        // A head kept outside the block keeps its `mtp.*` names.
        let mut outside = header(GGML_TYPE_PTQ1_0);
        outside.tensors.retain(|t| !t.name.contains(".nextn."));
        assert_eq!(outside.mtp_tensor_name(64, "enorm"), "mtp.enorm.weight");
        assert!(!outside.mtp_head_is_ptq1(64));
        assert!(!outside.mtp_head_is_supported(64));
    }

    #[test]
    fn q4_0_decode_and_column_quantization_handles_signed_scales() {
        // 2 blocks per column (K = 64), 3 columns (col 0 positive d, col 1 negative d, col 2 zero).
        let (k, n) = (64usize, 3usize);
        let mut raw = Vec::with_capacity(n * 2 * Q4_0_BLOCK_BYTES);
        let pos_d: u16 = 0x3800; // +0.5
        let neg_d: u16 = 0xB400; // -0.25
        let zero_d: u16 = 0x0000;
        let blocks_spec = [
            // col 0
            (pos_d, 0xF0u8), // lo nibble = 0 (-8), hi nibble = 15 (+7)
            (neg_d, 0x93u8), // lo nibble = 3 (-5), hi nibble = 9 (+1)
            // col 1
            (neg_d, 0x0Fu8), // lo nibble = 15 (+7), hi nibble = 0 (-8)
            (neg_d, 0x88u8), // all zeros (8 - 8 = 0)
            // col 2 (all-zero column)
            (zero_d, 0xFFu8),
            (zero_d, 0x00u8),
        ];
        for (d_bits, byte_fill) in blocks_spec {
            raw.extend_from_slice(&d_bits.to_le_bytes());
            raw.extend_from_slice(&[byte_fill; 16]);
        }

        let mut nibs = [0i8; Q4_0_BLOCK_ELEMS];
        let d0 = decode_q4_0_block(&raw[..Q4_0_BLOCK_BYTES], &mut nibs);
        assert_eq!(d0, 0.5);
        assert!(nibs[..16].iter().all(|&v| v == -8));
        assert!(nibs[16..].iter().all(|&v| v == 7));

        let q7 = quantize_q4_0_columns(&raw, k, n, ScaleQuantMode::ColMaxNorm7).unwrap();
        assert_eq!(q7.stats.zero_columns, 1);
        assert_eq!(q7.col_scales[2], 0.0);
        // Col 0 max |w| = |-8 * 0.5| = 4.0 -> step = 4.0 / 127.0; entry 0 = -127, entry 16 = +111.
        assert_eq!(q7.w8[0 * n + 0], -127);
        assert_eq!(q7.w8[16 * n + 0], 111);
        // Col 0 block 1: d = -0.25, lo = -5 => +1.25 => round(1.25 * 127 / 4.0) = +40.
        assert_eq!(q7.w8[32 * n + 0], 40);
        // Col 1 block 0: d = -0.25, hi = -8 => +2.0 (max!) => +127, lo = +7 => -1.75 => -111.
        assert_eq!(q7.w8[0 * n + 1], -111);
        assert_eq!(q7.w8[16 * n + 1], 127);
        assert!(q7.w8.iter().all(|&v| v != i8::MIN));

        let iw = q7.to_int_weight("blk.64.test").unwrap();
        assert_eq!(iw.wmax, 127);
        assert_eq!(iw.col_scale, q7.col_scales);

        let q14 = quantize_q4_0_columns(&raw, k, n, ScaleQuantMode::ColSharedExp(14)).unwrap();
        assert!(q14.stats.max_rel_err < 1e-3);
    }

    #[test]
    fn parses_prism_hadamard_v2_and_mtp_blk64_metadata() {
        let dir = tempfile::tempdir().unwrap();
        let mut seed = 11;
        let mut kv = Vec::new();
        let mut kv_cnt = 0u64;
        // Arch fields for 2B-like layout with MTP block
        for (k, v) in [
            ("qwen35.block_count", 4u32),
            ("qwen35.embedding_length", 256),
            ("qwen35.feed_forward_length", 512),
            ("qwen35.attention.head_count", 4),
            ("qwen35.attention.head_count_kv", 2),
            ("qwen35.attention.key_length", 64),
            ("qwen35.rope.dimension_count", 16),
            ("qwen35.ssm.state_size", 128),
            ("qwen35.ssm.group_count", 2),
            ("qwen35.ssm.time_step_rank", 2),
            ("qwen35.full_attention_interval", 4),
            ("prism.hadamard.version", 2),
            ("prism.hadamard.block_size", 128),
        ] {
            put_string(&mut kv, k);
            kv.extend_from_slice(&4u32.to_le_bytes());
            kv.extend_from_slice(&v.to_le_bytes());
            kv_cnt += 1;
        }
        // prism.hadamard.tied_output = true
        put_string(&mut kv, "prism.hadamard.tied_output");
        kv.extend_from_slice(&7u32.to_le_bytes());
        kv.push(1u8);
        kv_cnt += 1;
        // prism.hadamard.sign_mode = "explicit"
        put_string(&mut kv, "prism.hadamard.sign_mode");
        kv.extend_from_slice(&8u32.to_le_bytes());
        put_string(&mut kv, "explicit");
        kv_cnt += 1;
        // prism.hadamard.inverse_weight_names = ["token_embd.weight"]
        put_string(&mut kv, "prism.hadamard.inverse_weight_names");
        kv.extend_from_slice(&9u32.to_le_bytes());
        kv.extend_from_slice(&8u32.to_le_bytes());
        kv.extend_from_slice(&1u64.to_le_bytes());
        put_string(&mut kv, "token_embd.weight");
        kv_cnt += 1;
        // prism.hadamard.sign_widths = [256, 512] (i32 array, type 5, matching real GGUF!)
        put_string(&mut kv, "prism.hadamard.sign_widths");
        kv.extend_from_slice(&9u32.to_le_bytes());
        kv.extend_from_slice(&5u32.to_le_bytes());
        kv.extend_from_slice(&2u64.to_le_bytes());
        kv.extend_from_slice(&256i32.to_le_bytes());
        kv.extend_from_slice(&512i32.to_le_bytes());
        kv_cnt += 1;
        // prism.hadamard.sign_values = 768 alternating +/-1 (i32 array, type 5)
        put_string(&mut kv, "prism.hadamard.sign_values");
        kv.extend_from_slice(&9u32.to_le_bytes());
        kv.extend_from_slice(&5u32.to_le_bytes());
        kv.extend_from_slice(&768u64.to_le_bytes());
        for i in 0..768 {
            let s: i32 = if i % 2 == 0 { 1 } else { -1 };
            kv.extend_from_slice(&s.to_le_bytes());
        }
        kv_cnt += 1;

        let specs = [
            ("blk.0.attn_qkv.weight", 256usize, 128usize),
            ("mtp.eh_proj.weight", 512, 256),
            ("blk.4.attn_q.weight", 256, 256),
        ];
        let rows: Vec<_> = specs
            .iter()
            .map(|&(_, k, n)| gguf_rows_with_wide_col_dr(k, n, &mut seed).0)
            .collect();
        let gguf = dir.path().join("bonsai_mtp.gguf");
        write_gguf_with_meta(&gguf, &kv, kv_cnt, &specs, &rows);

        let mut f = File::open(&gguf).unwrap();
        let hdr = GgufHeader::read(&mut f).unwrap();
        let hm = hdr.hadamard.as_ref().expect("prism.hadamard parsed");
        assert_eq!(hm.version, 2);
        assert_eq!(hm.block_size, 128);
        assert!(hm.tied_output);
        assert!(hm.is_inverse_rotated("token_embd.weight"));
        assert_eq!(hm.signs_for_width(256).unwrap().len(), 256);
        assert_eq!(hm.signs_for_width(512).unwrap().len(), 512);
        assert!(hdr.has_mtp());

        let cfg = hdr.to_bonsai_config().unwrap();
        assert_eq!(cfg.num_layers, 4);
        assert_eq!(cfg.hidden_size, 256);
        assert_eq!(cfg.hadamard_block, 128);
        assert!(cfg.mtp.is_some());
        assert_eq!(cfg.mtp.as_ref().unwrap().layer_index, 4);

        // import_gguf imports blk.0, mtp.eh_proj, and blk.4 MTP tensors!
        let m = import_gguf(&gguf, &dir.path().join("imp"), None).unwrap();
        assert!(m.has_mtp);
        assert_eq!(m.matrices.len(), 3);
        assert!(m.matrices.iter().any(|x| x.tensor == "mtp.eh_proj.weight"));
    }

    #[test]
    fn absmax_activation_quantization_and_balanced_radix_are_exact() {
        // Deliberately include a 12-sigma post-Hadamard spike: absmax preserves it cleanly (NO sigma-clamping!).
        let mut x = vec![0.1f32; 256];
        x[17] = 25.0;
        x[200] = -18.5;
        let qa = quantize_activations_absmax(&x, 2, 128, 10).unwrap();
        assert_eq!(qa.q_max, 511);
        assert_eq!(qa.data[17], 511, "peak must map to +q_max without clipping");
        assert_eq!(qa.data[200], -511, "row-1 peak maps to -q_max independently");

        // Exact balanced-radix split + recombine across tight limb_max (e.g., limb_max = 4 -> base 9)
        for limb_max in [4i8, 16, 127] {
            let (limbs, n_limbs, base) =
                split_balanced_radix_i8(&qa.data, 2, 128, qa.q_max, limb_max).unwrap();
            let limb_i64: Vec<i64> = limbs.iter().map(|&v| i64::from(v)).collect();
            let rec = recombine_balanced_radix_i128(&limb_i64, 2, 128, n_limbs, base);
            for (i, (&orig, &r)) in qa.data.iter().zip(rec.iter()).enumerate() {
                assert_eq!(r, i128::from(orig), "mismatch at {i} for limb_max={limb_max}");
            }
        }
    }

    #[test]
    fn layer_filter_selects_blocks_and_skips_non_projections() {
        let dir = tempfile::tempdir().unwrap();
        let mut seed = 9;
        let specs = [
            ("blk.0.attn_qkv.weight", 128usize, 128usize),
            ("blk.1.ffn_up.weight", 128, 128),
            ("blk.2.ffn_up.weight", 128, 128),
        ];
        let rows: Vec<_> = specs
            .iter()
            .map(|&(_, k, n)| gguf_rows_with_wide_col_dr(k, n, &mut seed).0)
            .collect();
        let gguf = dir.path().join("m.gguf");
        write_gguf_with_meta(&gguf, &[], 0, &specs, &rows);
        let m = import_gguf(&gguf, &dir.path().join("o"), Some(1..3)).unwrap();
        assert_eq!(
            m.matrices
                .iter()
                .map(|x| x.tensor.as_str())
                .collect::<Vec<_>>(),
            ["blk.1.ffn_up.weight", "blk.2.ffn_up.weight"]
        );
        assert!(import_gguf(&gguf, &dir.path().join("o2"), Some(7..9)).is_err());
    }

    #[test]
    fn malformed_files_are_refused() {
        let dir = tempfile::tempdir().unwrap();
        let mut seed = 3;
        let specs = [("blk.0.attn_qkv.weight", 256usize, 128usize)];
        let rows = vec![gguf_rows_with_wide_col_dr(256, 128, &mut seed).0];
        let gguf = dir.path().join("m.gguf");
        write_gguf_with_meta(&gguf, &[], 0, &specs, &rows);
        let good = std::fs::read(&gguf).unwrap();
        let try_bytes = |b: &[u8]| {
            let p = dir.path().join("x.gguf");
            std::fs::write(&p, b).unwrap();
            import_gguf(&p, &dir.path().join("xo"), None).is_err()
        };
        assert!(!try_bytes(&good));
        assert!(try_bytes(&good[..good.len() - 1]), "tensor past EOF");
        let mut v = good.clone();
        v[4] = 2;
        assert!(try_bytes(&v), "wrong version");
        let mut v = good.clone();
        v[0] = b'X';
        assert!(try_bytes(&v), "wrong magic");
        let mut neg_rows = rows[0].clone();
        neg_rows[26..28].copy_from_slice(&0xBC00u16.to_le_bytes()); // f16 -1.0
        write_gguf_with_meta(&gguf, &[], 0, &specs, &[neg_rows]);
        assert!(import_gguf(&gguf, &dir.path().join("neg"), None).is_err());
    }

    #[test]
    fn malformed_arch_hyperparameters_return_err_without_panicking() {
        let mut hdr = GgufHeader {
            architecture: Some("qwen35".into()),
            model_name: Some("bad".into()),
            arch_meta: GgufArchMeta {
                block_count: Some(4),
                embedding_length: Some(256),
                feed_forward_length: Some(512),
                ssm_state_size: Some(0),
                ssm_inner_size: Some(256),
                ..GgufArchMeta::default()
            },
            hadamard: None,
            algebraic: None,
            tensors: Vec::new(),
            data_start: 0,
            file_len: 0,
        };
        assert!(hdr.to_bonsai_config().is_err(), "ssm.state_size == 0 must return Err");

        hdr.arch_meta.ssm_state_size = Some(128);
        hdr.arch_meta.rms_norm_eps = Some(f32::NAN);
        assert!(hdr.to_bonsai_config().is_err(), "NaN rms_norm_eps must return Err");

        hdr.arch_meta.rms_norm_eps = Some(0.0);
        assert!(hdr.to_bonsai_config().is_err(), "zero rms_norm_eps must return Err");

        hdr.arch_meta.rms_norm_eps = Some(-1e-6);
        assert!(hdr.to_bonsai_config().is_err(), "negative rms_norm_eps must return Err");

        hdr.arch_meta.rms_norm_eps = Some(1e-6);
        hdr.arch_meta.rope_freq_base = Some(-10.0);
        assert!(hdr.to_bonsai_config().is_err(), "negative rope_freq_base must return Err");

        hdr.arch_meta.rope_freq_base = Some(1e7);
        hdr.arch_meta.block_count = Some(u32::MAX);
        assert!(hdr.to_bonsai_config().is_err(), "implausible u32::MAX block_count must return Err");
    }

    #[test]
    fn compute_matrix_court_roots_produces_verifiable_w_and_h_merkle_trees() {
        use dark_pouw::stream_reinspire::{
            extract_h_prime_block_ntt, h_col_open_chunk, h_col_verify_chunk, h_matrix_open_col,
            h_matrix_verify_col, H_COL_CHUNK_ELEMS,
        };

        let dir = tempfile::tempdir().unwrap();
        let mut seed = 0xC007_5858u64;
        let specs = [("blk.0.attn_qkv.weight", 256usize, 128usize)];
        let rows = vec![gguf_rows_with_wide_col_dr(256, 128, &mut seed).0];
        let gguf = dir.path().join("court.gguf");
        write_gguf_with_meta(&gguf, &[], 0, &specs, &rows);

        let out = dir.path().join("out");
        let params = StreamParams::insecure_test(64);
        let opts = ImportOptions {
            compute_court_roots: true,
            stream_params_override: Some(params),
            ..ImportOptions::default()
        };
        let m = import_gguf_with_options(&gguf, &out, None, opts).unwrap();
        let im = &m.matrices[0];
        assert!(im.w_mat_root.is_some());
        assert!(im.h_mat_root.is_some());
        assert_eq!(im.case_a_len, Some((params.ell * params.n) as u32));

        // Independently recompute via compute_matrix_court_roots and verify openings on col 0 & 127.
        let tiles = std::fs::read(out.join(&im.file)).unwrap();
        let worker = Ptq1MatrixWorker::from_mmap(1, 256, 128, &out.join(&im.file)).unwrap();
        let iw = worker_to_int_weight_with_col_scales(&worker, &im.tensor, &im.col_scales, im.rms_scale_rel_err).unwrap();
        let roots = compute_matrix_court_roots(&tiles, &iw, &params, &STREAM_CRS, 0).unwrap();
        assert_eq!(hex(&roots.w_mat_root), im.w_mat_root.clone().unwrap());
        assert_eq!(hex(&roots.h_mat_root), im.h_mat_root.clone().unwrap());
        assert_eq!(roots.w_col_roots.len(), 128);
        assert_eq!(roots.h_col_roots.len(), 128);

        let blk0 = extract_h_prime_block_ntt(&params, &STREAM_CRS, 0, &iw, 0).unwrap();
        let total_chunks = (params.ell * params.n / H_COL_CHUNK_ELEMS) as u32;
        for col in [0u32, 31, 63] {
            let (col_root, col_sibs) = h_matrix_open_col(&roots.h_col_roots, col).unwrap();
            assert!(h_matrix_verify_col(&roots.h_mat_root, 128, col, &col_root, &col_sibs));
            let (p116, chunk_sibs) = h_col_open_chunk(&blk0[col as usize], 0).unwrap();
            assert!(h_col_verify_chunk(&col_root, total_chunks, 0, &p116, &chunk_sibs));
        }
    }

    #[test]
    #[ignore = "benchmarks parallel blockwise NTT h_matrix_root + w_matrix_root on real Ternary-Bonsai-2-2B-PTQ1_0.gguf"]
    fn bench_real_bonsai_2b_ntt_court_roots() {
        use std::time::Instant;
        use dark_pouw::stream_reinspire::{
            extract_h_prime_block_ntt, h_col_root, h_matrix_open_col, h_matrix_verify_col,
            StreamServerLayer, StreamSession, Q_STREAM,
        };
        use dark_pouw::xof::SeedSource;

        let gguf = std::env::var("DREGG_BONSAI_GGUF")
            .expect("set DREGG_BONSAI_GGUF=<path to Ternary-Bonsai-2-2B-PTQ1_0.gguf>");
        let mut f = BufReader::new(File::open(&gguf).expect("open gguf"));
        let hdr = GgufHeader::read(&mut f).expect("read header");
        let params = SecurityTier::Everyday80.stream_profile().params();
        assert_eq!((params.n, params.q_bits, params.ell, params.z_bits), (2048, 58, 8, 8));

        let targets = [
            "blk.0.attn_gate.weight", // 2048 x 2048 (1 block)
            "blk.0.attn_qkv.weight",  // 2048 x 6144 (3 blocks)
            "blk.0.ffn_down.weight",  // 6144 x 2048 (1 block)
            "blk.0.ffn_gate.weight",  // 2048 x 6144 (3 blocks)
        ];

        for (idx, name) in targets.iter().enumerate() {
            let (k, n, raw) = hdr.read_ptq1_bytes(&mut f, name).expect("read tensor");
            let (tiles, stats) = transcode_tensor(&raw, k, n).expect("transcode");
            let qm = quantize_ptq1_columns(&raw, k, n, ScaleQuantMode::ColMaxNorm7).expect("quant");
            let iw = qm.to_int_weight(name).expect("int weight");

            let t0 = Instant::now();
            let roots = compute_matrix_court_roots(&tiles, &iw, &params, &STREAM_CRS, idx as u64)
                .expect("compute_matrix_court_roots");
            let dt = t0.elapsed().as_secs_f64();
            let cols_per_s = (n as f64) / dt;
            let h_mib = ((n * params.ell * params.n * 58) / 8) as f64 / (1024.0 * 1024.0);
            eprintln!(
                "NTT_BENCH | {name:24} | {k:4}x{n:4} ({} blk) | wall={dt:.3}s | {cols_per_s:7.1} cols/s | H'_W={h_mib:6.1} MiB ({:.1} MiB/s) | w_mat_root={}.. h_mat_root={}..",
                params.blocks(n),
                h_mib / dt,
                &hex(&roots.w_mat_root)[..16],
                &hex(&roots.h_mat_root)[..16],
            );
            assert_eq!(roots.w_col_roots.len(), n);
            assert_eq!(roots.h_col_roots.len(), n);
            assert_eq!(roots.case_a_len, (params.ell * params.n) as u32);
            let (cr0, sibs0) = h_matrix_open_col(&roots.h_col_roots, 0).unwrap();
            assert!(h_matrix_verify_col(&roots.h_mat_root, n as u32, 0, &cr0, &sibs0));

            // Spot-verify real live StreamServerLayer::respond packing relation on blk.0.attn_gate.weight!
            if idx == 0 {
                let (srv, _mask) =
                    StreamServerLayer::setup(&params, &STREAM_CRS, 0, &iw, 1).expect("setup");
                let sess = StreamSession::new(&params, &STREAM_CRS, 1, &SeedSource::OsEntropy).expect("sess");
                let x = vec![1i8; k];
                let (q, _pend) = sess.encrypt(&srv.public, &x).expect("enc");
                let (resp, rec, _) = srv.respond(&iw, &q, sess.upload()).expect("respond");
                let blk0 = extract_h_prime_block_ntt(&params, &STREAM_CRS, 0, &iw, 0).expect("blk0");
                let ksk_flat: Vec<u64> = sess.upload()[0].b.iter().flatten().copied().collect();
                for col in [0usize, 511, 2047] {
                    let want = (resp.b_star[col] + Q_STREAM - rec.y()[col]) % Q_STREAM;
                    let mut got = 0u128;
                    for (&h, &kb) in blk0[col].iter().zip(ksk_flat.iter()) {
                        got = (got + (h as u128) * (kb as u128)) % (Q_STREAM as u128);
                    }
                    assert_eq!(got as u64, want, "real Bonsai-2-2B H'_W packing mismatch col={col}");
                    assert_eq!(h_col_root(&blk0[col]).unwrap(), roots.h_col_roots[col]);
                }
            }
            let _ = stats;
        }
    }

    #[test]
    fn q4_0_fast_lm_head_matches_gguf_import_quantize_q4_0_columns_bit_exact() {
        use crate::bonsai_engine::{BonsaiPtq1Weight, BonsaiWeightQuant};
        let mut seed = 0x94_0F17u64;
        let next_u64 = |s: &mut u64| -> u64 {
            *s = s
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            *s
        };
        let (k, n) = (256usize, 73usize);
        let kb = k / Q4_0_BLOCK_ELEMS;
        let mut raw = vec![0u8; n * kb * Q4_0_BLOCK_BYTES];
        const SCALES_F16: [u16; 8] = [0x0000, 0x2400, 0x2800, 0x2C00, 0x3000, 0x3400, 0xAC00, 0xB000];
        for col in 0..n {
            for bl in 0..kb {
                let off = (col * kb + bl) * Q4_0_BLOCK_BYTES;
                let sc = SCALES_F16[(next_u64(&mut seed) as usize) % SCALES_F16.len()];
                raw[off..off + 2].copy_from_slice(&sc.to_le_bytes());
                for b in 0..16 {
                    raw[off + 2 + b] = (next_u64(&mut seed) >> 24) as u8;
                }
            }
        }
        let w = BonsaiPtq1Weight {
            name: "q4.test".to_string(),
            k,
            n,
            rotated: false,
            quant: BonsaiWeightQuant::Q4_0,
            raw_blocks: raw,
        };
        for rows in [1usize, 3] {
            let x: Vec<f32> = (0..rows * w.k)
                .map(|_| (((next_u64(&mut seed) >> 40) as f32) / ((1u32 << 24) as f32)) * 6.0 - 3.0)
                .collect();
            for mode in [
                ScaleQuantMode::ColMaxNorm7,
                ScaleQuantMode::ColMaxNorm8,
                ScaleQuantMode::ColSharedExp(14),
            ] {
                for b_act in [8u8, 10u8] {
                    let got = w.apply_col_quant_rows(&x, rows, mode, b_act).unwrap();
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
            let got_fp = w.apply_fp32_rows(&x, rows).unwrap();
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
