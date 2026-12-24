// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fast-weight keys and values from the real `Ternary Bonsai 2.5 27B` embedding table.
//!
//! For a text span with token ids `w_1..w_n` (repository byte-level BPE, `tokenizer.json`):
//!
//! 1. `e_i`: the dequantized `g128` 2-bit embedding row (`q * scale + bias`), inverse-rotated into
//!    model space as the Bonsai runtime does (`x = s_emb * H_1024(row) / 32`).
//! 2. `h = sum_i e_i`, then layer 0's zero-centred `RMSNorm` (`h / rms(h) * (1 + w_ln)`).
//! 3. `z = H_1024(s_qkv * h) / 32`: the rotated basis in which layer 0's `in_proj_qkv` consumes the
//!    residual stream (`s_qkv` = `linear_attn.in_proj_qkv.signs`).
//! 4. Subsampled randomized Hadamard transform: `k = z[I]` for a public pseudorandom index set
//!    `I` of `DK` of the 5120 rotated coordinates.
//! 5. Integer key `round(k * 32 / rms(k))`, clamped to `[-127, 127]` (so `|k|^2 ~ 32^2 DK`).

use std::path::Path;

use hfhss_benches::qwen35_bridge::{QwenBpeTokenizer, SafetensorsShard};

use crate::turboshake::{ds, TurboShake256};
use crate::erasure_attestation::DK;

pub const D_MODEL: usize = 5120;
pub const HADAMARD_BLOCK: usize = 1024;
const GROUP: usize = 128;
const EMBED: &str = "language_model.model.embed_tokens.";
const LAYER0: &str = "language_model.model.layers.0.";
const RMS_EPS: f32 = 1e-6;
/// Target RMS of an integer key; `|k|^2 ~ KEY_RMS^2 DK = 2^18` matches `STEP_DEN`.
pub const KEY_RMS: f32 = 32.0;

fn f32s(raw: &[u8]) -> Vec<f32> {
    raw.chunks_exact(4).map(|b| f32::from_le_bytes([b[0], b[1], b[2], b[3]])).collect()
}

fn u16s(raw: &[u8]) -> Vec<u16> {
    raw.chunks_exact(2).map(|b| u16::from_le_bytes([b[0], b[1]])).collect()
}

fn u32s(raw: &[u8]) -> Vec<u32> {
    raw.chunks_exact(4).map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]])).collect()
}

fn signs(v: &[f32]) -> Vec<bool> {
    v.iter().map(|&s| s < 0.0).collect()
}

pub fn f16_to_f32(h: u16) -> f32 {
    let sign = ((h >> 15) as u32) << 31;
    let exp = ((h >> 10) & 0x1f) as u32;
    let man = (h & 0x3ff) as u32;
    let bits = match (exp, man) {
        (0, 0) => sign,
        (0, _) => {
            let mut e: i32 = 127 - 15 + 1;
            let mut m = man;
            while m & 0x400 == 0 {
                m <<= 1;
                e -= 1;
            }
            sign | ((e as u32) << 23) | ((m & 0x3ff) << 13)
        }
        (31, 0) => sign | 0x7f80_0000,
        (31, _) => sign | 0x7fc0_0000 | (man << 13),
        _ => sign | ((exp + 127 - 15) << 23) | (man << 13),
    };
    f32::from_bits(bits)
}

/// Unnormalized in-place Walsh-Hadamard transform of every `block`-sized chunk.
fn fwht_blocks(x: &mut [f32], block: usize) {
    for blk in x.chunks_exact_mut(block) {
        let mut h = 1;
        while h < block {
            for base in (0..block).step_by(2 * h) {
                for i in base..base + h {
                    let (a, b) = (blk[i], blk[i + h]);
                    blk[i] = a + b;
                    blk[i + h] = a - b;
                }
            }
            h *= 2;
        }
    }
}

/// `x <- H_1024 (s * x) / 32` blockwise.
pub fn signed_rotate(x: &mut [f32], neg: &[bool]) {
    for (v, &n) in x.iter_mut().zip(neg) {
        if n {
            *v = -*v;
        }
    }
    fwht_blocks(x, HADAMARD_BLOCK);
    let norm = 1.0 / (HADAMARD_BLOCK as f32).sqrt();
    x.iter_mut().for_each(|v| *v *= norm);
}

/// Public SRHT index set: `DK` distinct coordinates of `0..D_MODEL`, from a fixed public label.
pub fn srht_indices() -> Vec<usize> {
    let mut h = TurboShake256::new(ds::PUBLIC_A);
    h.absorb(b"hfhss/plastic-memory/srht-index/v1");
    let mut taken = vec![false; D_MODEL];
    let mut out = Vec::with_capacity(DK);
    while out.len() < DK {
        let i = (h.squeeze_u64() % D_MODEL as u64) as usize;
        if !taken[i] {
            taken[i] = true;
            out.push(i);
        }
    }
    out
}

pub fn quantize_key(k: &[f32]) -> Vec<i64> {
    let rms = (k.iter().map(|v| (*v as f64) * (*v as f64)).sum::<f64>() / k.len() as f64).sqrt();
    assert!(rms > 0.0, "zero key");
    k.iter().map(|v| ((*v as f64) * KEY_RMS as f64 / rms).round().clamp(-127.0, 127.0) as i64).collect()
}

pub struct BonsaiKeys {
    tok: QwenBpeTokenizer,
    embed: SafetensorsShard,
    emb_neg: Vec<bool>,
    qkv_neg: Vec<bool>,
    ln_w: Vec<f32>,
    idx: Vec<usize>,
}

impl BonsaiKeys {
    pub fn open(dir: &Path) -> Result<Self, String> {
        let tok = QwenBpeTokenizer::from_file(&dir.join("tokenizer.json"))?;
        let embed = SafetensorsShard::open(&dir.join("embed_tokens.safetensors"))?;
        let layer = SafetensorsShard::open(&dir.join("layer0_real.safetensors"))?;
        let emb_neg = signs(&f32s(&embed.read_raw(&format!("{EMBED}signs"))?));
        let qkv_neg = signs(&f32s(&layer.read_raw(&format!("{LAYER0}linear_attn.in_proj_qkv.signs"))?));
        let ln_w = f32s(&layer.read_raw(&format!("{LAYER0}input_layernorm.weight"))?);
        if emb_neg.len() != D_MODEL || qkv_neg.len() != D_MODEL || ln_w.len() != D_MODEL {
            return Err("unexpected Bonsai tensor widths".into());
        }
        Ok(Self { tok, embed, emb_neg, qkv_neg, ln_w, idx: srht_indices() })
    }

    pub fn encode(&self, text: &str) -> Result<Vec<u32>, String> {
        self.tok.encode(text)
    }

    pub fn token_text(&self, id: u32) -> String {
        self.tok.token_text(id)
    }

    /// Model-space embedding rows (dequantized, inverse-rotated).
    pub fn embed_rows(&self, ids: &[u32]) -> Result<Vec<Vec<f32>>, String> {
        let rows: Vec<usize> = ids.iter().map(|&i| i as usize).collect();
        let words = u32s(&self.embed.read_rows_raw(&format!("{EMBED}weight"), &rows)?);
        let scales = u16s(&self.embed.read_rows_raw(&format!("{EMBED}scales"), &rows)?);
        let biases = u16s(&self.embed.read_rows_raw(&format!("{EMBED}biases"), &rows)?);
        let g = D_MODEL / GROUP;
        let wpr = D_MODEL / 16;
        Ok((0..ids.len())
            .map(|r| {
                let mut row = vec![0f32; D_MODEL];
                for (w, &word) in words[r * wpr..(r + 1) * wpr].iter().enumerate() {
                    for lane in 0..16 {
                        let c = 16 * w + lane;
                        let q = ((word >> (2 * lane)) & 3) as f32;
                        row[c] = q * f16_to_f32(scales[r * g + c / GROUP]) + f16_to_f32(biases[r * g + c / GROUP]);
                    }
                }
                fwht_blocks(&mut row, HADAMARD_BLOCK);
                let norm = 1.0 / (HADAMARD_BLOCK as f32).sqrt();
                for (v, &n) in row.iter_mut().zip(&self.emb_neg) {
                    *v *= if n { -norm } else { norm };
                }
                row
            })
            .collect())
    }

    /// Integer `DK` key of a token-id span (steps 2-5 of the module docs).
    pub fn key_of_ids(&self, ids: &[u32]) -> Result<Vec<i64>, String> {
        if ids.is_empty() {
            return Err("empty span".into());
        }
        let mut h = vec![0f32; D_MODEL];
        for row in self.embed_rows(ids)? {
            for (a, b) in h.iter_mut().zip(row) {
                *a += b;
            }
        }
        let inv = 1.0 / (h.iter().map(|v| v * v).sum::<f32>() / D_MODEL as f32 + RMS_EPS).sqrt();
        for (v, g) in h.iter_mut().zip(&self.ln_w) {
            *v *= inv * (1.0 + g);
        }
        signed_rotate(&mut h, &self.qkv_neg);
        let k: Vec<f32> = self.idx.iter().map(|&i| h[i]).collect();
        Ok(quantize_key(&k))
    }

    pub fn key_of_text(&self, text: &str) -> Result<Vec<i64>, String> {
        self.key_of_ids(&self.encode(text)?)
    }
}
