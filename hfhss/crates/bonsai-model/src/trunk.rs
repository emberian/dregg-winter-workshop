// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical unified Ternary Bonsai 2.5 (`2B` 24-layer, `27B` 64-layer, and synthetic test configs +
//! optional MTP head) trunk, shared tensor-slice/weight-conversion helpers, and config-driven
//! cleartext & 3PC dispatch primitives.
//!
//! Single source of truth for:
//! - Tensor-slice & Safetensors readers ([`f32s`], [`u16s`], [`u32s`], [`signs_i8`],
//!   [`layer_prefix`], [`read_f32_named`], [`read_layer_f32`], [`embed_rows_cfg`]).
//! - Fixed-point / 3PC projection & head helpers ([`qi`], [`proj_r_from_packed`],
//!   [`proj_r_from_packed_cfg`], [`clear_proj_desc`], [`lm_head_desc`],
//!   [`head_rmsnorm_lm_argmax_with_backend`]).
//! - Config-driven cleartext primitives ([`silu`], [`sigmoid`], [`softplus`], [`rmsnorm_eps`],
//!   [`rmsnorm`], [`apply_partial_rope_f64`], [`apply_partial_rope_f32`], [`conv1d_silu_cfg`],
//!   [`l2norm_qk_split_cfg`], [`gated_delta_cfg`], [`gated_rmsnorm_silu_cfg`],
//!   [`swiglu_mlp_clear_traced_cfg`], [`swiglu_mlp_clear_cfg`], [`gdn_layer_clear_cfg`],
//!   [`attn_layer_clear_cfg`]).
//! - Unified multi-layer [`BonsaiTrunk`] + [`TrunkCache`] routing every linear projection through
//!   [`ClearProjectionBackend`] and exposing fused zero-allocation [`crate::fast_lm_head`]
//!   quantized argmax/top-K helpers on [`BonsaiTrunk<PackedTernary>`].

use std::collections::BTreeMap;
use std::path::Path;

use dark_3pc_core::mpc::ring::linear::Codes;
use dark_3pc_core::mpc::ring::{Aw, ZmExt2};
use dark_3pc_core::mpc::Party;
use dark_3pc_core::par::par_map;
use hfhss_benches::qwen35_bridge::SafetensorsShard;

use crate::argmax::{argmax_index, CmpTables};
use crate::backend::{ClearProjectionBackend, LocalClearMatmul, ProjectionBackend};
use crate::config::{BonsaiConfig, ProjDescriptor, ProjKind};
use crate::hadamard::{f16_to_f32, signed_fwht_f32, GROUP};
use crate::layer::{RsqrtSite, FN, FQ, FX};
use crate::layer_rns::{rmsnorm_r_eps, tv, NormSite, ProjR};
use crate::model::{
    reorder_gdn_v_for_ssm_out, AttnRef, Layer0, Mlp, PackedTernary, Proj, EPS,
};
use crate::mtp::{run_mtp_clear, MtpLayer};

const EMBED_PREFIX: &str = "language_model.model.embed_tokens.";

// =================================================================================================
// Shared Tensor-Slice, Safetensors & Fixed-Point Helpers
// =================================================================================================

/// Tensor-name prefix of decoder layer `i` in a HuggingFace / MLX `model.safetensors`.
#[inline]
pub fn layer_prefix(i: usize) -> String {
    format!("language_model.model.layers.{i}.")
}

/// Decode little-endian `f32` slice bytes.
pub fn f32s(raw: &[u8]) -> Vec<f32> {
    raw.chunks_exact(4)
        .map(|b| f32::from_le_bytes([b[0], b[1], b[2], b[3]]))
        .collect()
}

/// Decode little-endian `u16` slice bytes.
pub fn u16s(raw: &[u8]) -> Vec<u16> {
    raw.chunks_exact(2)
        .map(|b| u16::from_le_bytes([b[0], b[1]]))
        .collect()
}

/// Decode little-endian `u32` slice bytes.
pub fn u32s(raw: &[u8]) -> Vec<u32> {
    raw.chunks_exact(4)
        .map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
        .collect()
}

/// Convert float Hadamard rotation signs to `{-1, +1}` `i8` values.
pub fn signs_i8(v: &[f32]) -> Vec<i8> {
    v.iter().map(|&s| if s < 0.0 { -1 } else { 1 }).collect()
}

/// Read an entire `F32` tensor of exactly `n` values from `sh`.
pub fn read_f32_named(sh: &SafetensorsShard, name: &str, n: usize) -> Result<Vec<f32>, String> {
    let v = f32s(&sh.read_raw(name)?);
    if v.len() != n {
        return Err(format!("{name}: {} values, expected {n}", v.len()));
    }
    Ok(v)
}

/// Read decoder layer `layer`'s `F32` tensor `language_model.model.layers.{layer}.{name}` of length `n`.
pub fn read_layer_f32(
    sh: &SafetensorsShard,
    layer: usize,
    name: &str,
    n: usize,
) -> Result<Vec<f32>, String> {
    read_f32_named(sh, &format!("{}{name}", layer_prefix(layer)), n)
}

/// Signed integer quantization `round(v * 2^frac)` shared across `layer_rns`, `attn_rns`, and `trunk`.
#[inline]
pub fn qi(v: f64, frac: u32) -> i128 {
    (v * (2f64).powi(frac as i32)).round() as i128
}

/// Convert a 2-bit [`PackedTernary`] projection into a 3PC [`ProjR`] (applying `scale_adj` to
/// absorb odd-power Hadamard `1 / sqrt(2)` factors such as `H_512` on 2B), returning `(ProjR, f32 scales)`.
pub fn proj_r_from_packed(p: PackedTernary, scale_adj: f64) -> (ProjR, Vec<f32>) {
    let q: Vec<i128> = p
        .scales
        .iter()
        .map(|&s| qi(f64::from(s) * scale_adj, FQ))
        .collect();
    let scales = p.scales;
    let pr = ProjR {
        n: p.rows,
        k: p.cols,
        codes: Codes::Packed(p.words),
        q,
        signs: p.signs,
    };
    (pr, scales)
}

/// Convert a [`PackedTernary`] projection into [`ProjR`] using `cfg.hadamard_scale_adjust()`.
pub fn proj_r_from_packed_cfg(p: PackedTernary, cfg: &BonsaiConfig) -> ProjR {
    proj_r_from_packed(p, cfg.hadamard_scale_adjust()).0
}

/// Construct a cleartext [`ProjDescriptor`] for `(layer, kind, in_dim -> out_dim, hadamard_block)`.
#[inline]
pub fn clear_proj_desc(
    layer: usize,
    kind: ProjKind,
    in_dim: usize,
    out_dim: usize,
    hadamard_block: usize,
) -> ProjDescriptor {
    ProjDescriptor {
        layer,
        kind,
        in_dim,
        out_dim,
        hadamard_block,
        in_frac: FN,
        out_frac: FX,
        out_vb: 47,
        out_shift: 0,
    }
}

/// Canonical 3PC [`ProjDescriptor`] for the vocabulary `LmHead` (`D -> vocab`).
#[inline]
pub fn lm_head_desc(cfg: &BonsaiConfig, vocab: usize, logit_vb: u32) -> ProjDescriptor {
    let f_lm_raw = FN + cfg.hadamard_frot() + FQ;
    ProjDescriptor {
        layer: usize::MAX,
        kind: ProjKind::LmHead,
        in_dim: cfg.hidden_size,
        out_dim: vocab,
        hadamard_block: cfg.hadamard_block,
        in_frac: FN,
        out_frac: f_lm_raw,
        out_vb: logit_vb,
        out_shift: 0,
    }
}

/// Shared 3PC (`ZmExt2`) final RMSNorm -> `LmHead` (`ProjectionBackend`) -> logit truncation ->
/// greedy knockout [`argmax_index`], used identically by both the trunk ([`crate::model_rns`]) and
/// the speculative MTP head ([`crate::mtp`]).
#[allow(clippy::too_many_arguments)]
pub fn head_rmsnorm_lm_argmax_with_backend<B: ProjectionBackend<ZmExt2> + ?Sized>(
    p: &mut Party,
    cfg: &BonsaiConfig,
    rs: &RsqrtSite,
    site: &NormSite,
    norm_w: &[i128],
    lm: &ProjR,
    logit_vb: u32,
    logit_shift: u32,
    last_hidden: &Aw<ZmExt2>,
    tabs: &CmpTables,
    head_stage: &str,
    argmax_stage: &str,
    debug: bool,
    backend: &mut B,
) -> Aw<ZmExt2> {
    p.stage(head_stage);
    let xn = rmsnorm_r_eps(p, rs, site, last_hidden, norm_w, cfg.rms_norm_eps); // 2^FN
    let f_lm_raw = FN + cfg.hadamard_frot() + FQ;
    let desc = lm_head_desc(cfg, lm.n, logit_vb);
    let logits = backend.project(p, desc, lm, &xn, 1);
    let lz = tv(p, &logits, logit_vb, logit_shift);
    if debug {
        p.open_to_client_r::<ZmExt2>("normed", FN, &xn.v);
        p.open_to_client_r::<ZmExt2>("logits", f_lm_raw - logit_shift, &lz.v);
    }
    p.stage(argmax_stage);
    argmax_index(p, tabs, &lz)
}

/// Config-driven 2-bit affine embedding row lookup from `sh` (`language_model.model.embed_tokens.*`),
/// inverse-rotating each row by `signs * H_{cfg.hadamard_block}(row) / sqrt(block)`.
pub fn embed_rows_cfg(
    sh: &SafetensorsShard,
    cfg: &BonsaiConfig,
    ids: &[u32],
) -> Result<Vec<f32>, String> {
    let d = cfg.hidden_size;
    let hb = cfg.hadamard_block;
    let rows: Vec<usize> = ids.iter().map(|&i| i as usize).collect();
    let words = u32s(&sh.read_rows_raw(&format!("{EMBED_PREFIX}weight"), &rows)?);
    let scales = u16s(&sh.read_rows_raw(&format!("{EMBED_PREFIX}scales"), &rows)?);
    let biases = u16s(&sh.read_rows_raw(&format!("{EMBED_PREFIX}biases"), &rows)?);
    let signs = signs_i8(&f32s(&sh.read_raw(&format!("{EMBED_PREFIX}signs"))?));
    if signs.len() != d {
        return Err(format!("embed_tokens.signs: {} values, expected {d}", signs.len()));
    }
    let g = d / GROUP;
    let wpr = d / 16;
    let mut out = vec![0f32; ids.len() * d];
    let ones = vec![1i8; d];
    for r in 0..ids.len() {
        let row = &mut out[r * d..(r + 1) * d];
        for (w, &word) in words[r * wpr..(r + 1) * wpr].iter().enumerate() {
            for lane in 0..16 {
                let c = 16 * w + lane;
                let q = ((word >> (2 * lane)) & 3) as f32;
                row[c] = q * f16_to_f32(scales[r * g + c / GROUP])
                    + f16_to_f32(biases[r * g + c / GROUP]);
            }
        }
        signed_fwht_f32(row, &ones, hb);
        for (v, &s) in row.iter_mut().zip(&signs) {
            if s < 0 {
                *v = -*v;
            }
        }
    }
    Ok(out)
}

// =================================================================================================
// Canonical Scalar, Normalization, Partial RoPE, GDN, GQA & SwiGLU Math Kernels
// =================================================================================================

#[inline]
pub fn silu(x: f64) -> f64 {
    x / (1.0 + (-x).exp())
}

#[inline]
pub fn sigmoid(x: f64) -> f64 {
    1.0 / (1.0 + (-x).exp())
}

#[inline]
pub fn softplus(x: f64) -> f64 {
    if x > 20.0 {
        x
    } else {
        x.exp().ln_1p()
    }
}

/// Exact `f64`-accumulated RMSNorm with explicit `eps`, matching `transformers` / `mlx_lm` bit-for-bit.
pub fn rmsnorm_eps(x: &[f32], w: &[f32], dim: usize, eps: f64) -> Vec<f32> {
    let mut out = vec![0f32; x.len()];
    for (xr, or) in x.chunks_exact(dim).zip(out.chunks_exact_mut(dim)) {
        let inv = 1.0
            / (xr.iter().map(|&v| (v as f64).powi(2)).sum::<f64>() / dim as f64 + eps).sqrt();
        for ((o, &v), &g) in or.iter_mut().zip(xr).zip(w) {
            *o = (v as f64 * inv * g as f64) as f32;
        }
    }
    out
}

/// RMSNorm using the default `1e-6` epsilon ([`EPS`]).
pub fn rmsnorm(x: &[f32], w: &[f32], dim: usize) -> Vec<f32> {
    rmsnorm_eps(x, w, dim, EPS)
}

/// Cosine similarity in `f64`.
pub fn cosine(a: &[f32], b: &[f32]) -> f64 {
    let (mut ab, mut aa, mut bb) = (0f64, 0f64, 0f64);
    for (&x, &y) in a.iter().zip(b) {
        ab += x as f64 * y as f64;
        aa += (x as f64).powi(2);
        bb += (y as f64).powi(2);
    }
    ab / (aa.sqrt() * bb.sqrt()).max(1e-300)
}

/// Canonical partial NeoX RoPE on a single `f64` head vector at `pos`: rotates pairs `(i, i + rot_dim / 2)`
/// for `i < rot_dim / 2` by `pos * theta^(-2i / rot_dim)`, leaving `rot_dim..` untouched.
#[inline]
pub fn apply_partial_rope_f64(x: &mut [f64], pos: usize, rot_dim: usize, theta: f64) {
    let half = rot_dim / 2;
    let p = pos as f64;
    for i in 0..half {
        let a = p * theta.powf(-((2 * i) as f64) / rot_dim as f64);
        let (s, c) = a.sin_cos();
        let (x1, x2) = (x[i], x[i + half]);
        x[i] = x1 * c - x2 * s;
        x[i + half] = x2 * c + x1 * s;
    }
}

/// Canonical partial NeoX RoPE in place over `t x heads x head_dim` `f32` activations for positions `pos0..pos0 + t`.
pub fn apply_partial_rope_f32(
    x: &mut [f32],
    heads: usize,
    head_dim: usize,
    rot_dim: usize,
    theta: f64,
    pos0: usize,
    t: usize,
) {
    if rot_dim == 0 || t == 0 {
        return;
    }
    let half = rot_dim / 2;
    let freq: Vec<f64> = (0..half)
        .map(|i| theta.powf(-((2 * i) as f64) / rot_dim as f64))
        .collect();
    for r in 0..t {
        let p = (pos0 + r) as f64;
        for h in 0..heads {
            let base = (r * heads + h) * head_dim;
            for i in 0..half {
                let (sn, cs) = (p * freq[i]).sin_cos();
                let (x1, x2) = (x[base + i] as f64, x[base + i + half] as f64);
                x[base + i] = (x1 * cs - x2 * sn) as f32;
                x[base + i + half] = (x2 * cs + x1 * sn) as f32;
            }
        }
    }
}

/// Causal depthwise `conv1d + SiLU` over `qkv` (`t x qkv_dim`), optionally continuing and updating a
/// carried `tail` of up to `conv_k - 1` pre-conv rows, and optionally returning pre-SiLU `f64` values.
pub fn conv1d_silu_cfg(
    qkv: &[f32],
    tail: Option<&mut Vec<f32>>,
    conv: &[f32],
    t: usize,
    qkv_dim: usize,
    conv_k: usize,
    mut pre_out: Option<&mut Vec<f64>>,
) -> Vec<f32> {
    let tr = tail.as_ref().map_or(0, |tl| tl.len() / qkv_dim);
    if let Some(pre) = pre_out.as_deref_mut() {
        pre.clear();
        pre.resize(t * qkv_dim, 0.0);
    }
    let mut conv_act = vec![0f32; t * qkv_dim];
    for r in 0..t {
        for ch in 0..qkv_dim {
            let mut acc = 0f64;
            for j in 0..conv_k {
                let idx = (r + j) as isize - (conv_k - 1) as isize;
                let src = if idx >= 0 {
                    Some(qkv[idx as usize * qkv_dim + ch])
                } else if let Some(tl) = tail.as_deref() {
                    let ti = tr as isize + idx;
                    (ti >= 0).then(|| tl[ti as usize * qkv_dim + ch])
                } else {
                    None
                };
                if let Some(x) = src {
                    acc += x as f64 * conv[ch * conv_k + j] as f64;
                }
            }
            if let Some(pre) = pre_out.as_deref_mut() {
                pre[r * qkv_dim + ch] = acc;
            }
            conv_act[r * qkv_dim + ch] = silu(acc) as f32;
        }
    }
    if let Some(tl) = tail {
        let mut all = std::mem::take(tl);
        all.extend_from_slice(qkv);
        let keep = (all.len() / qkv_dim).min(conv_k.saturating_sub(1));
        *tl = all[all.len() - keep * qkv_dim..].to_vec();
    }
    conv_act
}

/// Split `conv_act` (`t x (2 * nk * hd + nv * hd)`) into L2-normalized `(q, k, v)`, scaling `q` by `1 / sqrt(hd)`.
#[allow(clippy::too_many_arguments)]
pub fn l2norm_qk_split_cfg(
    conv_act: &[f32],
    t: usize,
    nk: usize,
    nv: usize,
    hd: usize,
    eps: f64,
    mut q_ss_out: Option<&mut Vec<f64>>,
    mut k_ss_out: Option<&mut Vec<f64>>,
) -> (Vec<f32>, Vec<f32>, Vec<f32>) {
    let key_dim = nk * hd;
    let val_dim = nv * hd;
    let qkv_dim = 2 * key_dim + val_dim;
    let (mut q, mut k, mut v) = (
        vec![0f32; t * key_dim],
        vec![0f32; t * key_dim],
        vec![0f32; t * val_dim],
    );
    let q_scale = 1.0 / (hd as f64).sqrt();
    for r in 0..t {
        let row = &conv_act[r * qkv_dim..(r + 1) * qkv_dim];
        q[r * key_dim..(r + 1) * key_dim].copy_from_slice(&row[..key_dim]);
        k[r * key_dim..(r + 1) * key_dim].copy_from_slice(&row[key_dim..2 * key_dim]);
        v[r * val_dim..(r + 1) * val_dim].copy_from_slice(&row[2 * key_dim..]);
        for h in 0..nk {
            for (which, vec, scale) in [(0usize, &mut q, q_scale), (1usize, &mut k, 1.0)] {
                let s = &mut vec[r * key_dim + h * hd..r * key_dim + (h + 1) * hd];
                let ss = s.iter().map(|&x| (x as f64).powi(2)).sum::<f64>();
                if which == 0 {
                    if let Some(out) = q_ss_out.as_deref_mut() {
                        out.push(ss);
                    }
                } else if let Some(out) = k_ss_out.as_deref_mut() {
                    out.push(ss);
                }
                let inv = 1.0 / (ss + eps).sqrt();
                for x in s.iter_mut() {
                    *x = (*x as f64 * inv * scale) as f32;
                }
            }
        }
    }
    (q, k, v)
}

/// Config-driven stateful Gated-DeltaNet recurrence over `nv` tiled value heads (head `h` pairs
/// with key head `h % nk`), updating `s` (`nv * hd * hd`) in place in parallel across heads.
#[allow(clippy::too_many_arguments)]
pub fn gated_delta_cfg(
    q: &[f32],
    k: &[f32],
    v: &[f32],
    beta: &[f32],
    g: &[f32],
    t: usize,
    nk: usize,
    nv: usize,
    hd: usize,
    s: &mut [f64],
) -> Vec<f32> {
    let key_dim = nk * hd;
    let val_dim = nv * hd;
    let hh = hd * hd;
    assert_eq!(s.len(), nv * hh);
    let per = par_map(nv, |h| {
        let kh = h % nk;
        let mut st = s[h * hh..(h + 1) * hh].to_vec();
        let mut out = vec![0f32; t * hd];
        let mut kv = vec![0f64; hd];
        let mut delta = vec![0f64; hd];
        for r in 0..t {
            let qt = &q[r * key_dim + kh * hd..r * key_dim + (kh + 1) * hd];
            let kt = &k[r * key_dim + kh * hd..r * key_dim + (kh + 1) * hd];
            let vt = &v[r * val_dim + h * hd..r * val_dim + (h + 1) * hd];
            let dec = (g[r * nv + h] as f64).exp();
            let bt = beta[r * nv + h] as f64;
            for x in st.iter_mut() {
                *x *= dec;
            }
            kv.fill(0.0);
            for i in 0..hd {
                let ki = kt[i] as f64;
                let row = &st[i * hd..(i + 1) * hd];
                for j in 0..hd {
                    kv[j] += row[j] * ki;
                }
            }
            for j in 0..hd {
                delta[j] = (vt[j] as f64 - kv[j]) * bt;
            }
            for i in 0..hd {
                let ki = kt[i] as f64;
                let row = &mut st[i * hd..(i + 1) * hd];
                for j in 0..hd {
                    row[j] += ki * delta[j];
                }
            }
            for j in 0..hd {
                let mut o = 0f64;
                for i in 0..hd {
                    o += st[i * hd + j] * qt[i] as f64;
                }
                out[r * hd + j] = o as f32;
            }
        }
        (st, out)
    });
    let mut core = vec![0f32; t * val_dim];
    for (h, (st, out)) in per.into_iter().enumerate() {
        s[h * hh..(h + 1) * hh].copy_from_slice(&st);
        for r in 0..t {
            core[r * val_dim + h * hd..r * val_dim + (h + 1) * hd]
                .copy_from_slice(&out[r * hd..(r + 1) * hd]);
        }
    }
    core
}

/// Per-head gated RMSNorm (`RMSNorm(core, norm_w, eps) * SiLU(z)`), optionally capturing
/// pre-gate normalized values and `SiLU(z)` values for calibration recording.
pub fn gated_rmsnorm_silu_cfg(
    core: &[f32],
    z: &[f32],
    norm_w: &[f32],
    hd: usize,
    eps: f64,
    mut rec: Option<(&mut Vec<f64>, &mut Vec<f64>)>,
) -> Vec<f32> {
    let mut gated = core.to_vec();
    for (cr, zr) in gated.chunks_exact_mut(hd).zip(z.chunks_exact(hd)) {
        let inv = 1.0
            / (cr.iter().map(|&x| (x as f64).powi(2)).sum::<f64>() / hd as f64 + eps).sqrt();
        for ((c, &w), &zg) in cr.iter_mut().zip(norm_w).zip(zr) {
            if let Some((gn, sz)) = rec.as_mut() {
                gn.push(*c as f64 * inv * w as f64);
                sz.push(silu(zg as f64));
            }
            *c = (*c as f64 * inv * w as f64 * silu(zg as f64)) as f32;
        }
    }
    gated
}

/// Full intermediate outputs of a cleartext SwiGLU MLP block (used by [`crate::model::RefOut`]).
pub struct SwiGluOut {
    pub xn2: Vec<f32>,
    pub gate: Vec<f32>,
    pub act: Vec<f32>,
    pub down: Vec<f32>,
    pub y: Vec<f32>,
}

/// Config-driven cleartext post-RMSNorm + SwiGLU MLP routed through `backend`, returning every
/// intermediate (`xn2`, `gate`, `act`, `down`, `y`) and optionally recording calibration sites.
#[allow(clippy::too_many_arguments)]
pub fn swiglu_mlp_clear_traced_cfg<P: Proj, B: ClearProjectionBackend + ?Sized>(
    layer: usize,
    cfg: &BonsaiConfig,
    ln_post: &[f32],
    gate_p: &P,
    up_p: &P,
    down_p: &P,
    h1: &[f32],
    t: usize,
    backend: &mut B,
    rec: &mut Option<&mut Sites>,
) -> SwiGluOut {
    let d = cfg.hidden_size;
    let inter = cfg.intermediate_size;
    let hb = cfg.hadamard_block;
    note(rec, "h1", f64s(h1));
    note(rec, "h1_ss", row_ss(h1, d));
    let xn2 = rmsnorm_eps(h1, ln_post, d, cfg.rms_norm_eps);
    let gate = backend.project_clear_rotated(
        clear_proj_desc(layer, ProjKind::MlpGate, d, inter, hb),
        gate_p,
        &xn2,
        t,
    );
    let up = backend.project_clear_rotated(
        clear_proj_desc(layer, ProjKind::MlpUp, d, inter, hb),
        up_p,
        &xn2,
        t,
    );
    let act: Vec<f32> = gate
        .iter()
        .zip(&up)
        .map(|(&g, &u)| (silu(g as f64) * u as f64) as f32)
        .collect();
    let down = backend.project_clear_rotated(
        clear_proj_desc(layer, ProjKind::MlpDown, inter, d, hb),
        down_p,
        &act,
        t,
    );
    let y: Vec<f32> = h1.iter().zip(&down).map(|(&a, &b)| a + b).collect();
    note(rec, "xn2", f64s(&xn2));
    note(rec, "gate", f64s(&gate));
    note(rec, "up", f64s(&up));
    note(rec, "act", f64s(&act));
    note(rec, "down", f64s(&down));
    note(rec, "y", f64s(&y));
    SwiGluOut { xn2, gate, act, down, y }
}

/// Config-driven cleartext post-RMSNorm + SwiGLU MLP returning `y = h1 + down(SiLU(gate) * up)`.
#[allow(clippy::too_many_arguments)]
pub fn swiglu_mlp_clear_cfg<P: Proj, B: ClearProjectionBackend + ?Sized>(
    layer: usize,
    cfg: &BonsaiConfig,
    ln_post: &[f32],
    gate_p: &P,
    up_p: &P,
    down_p: &P,
    h1: &[f32],
    t: usize,
    backend: &mut B,
    rec: &mut Option<&mut Sites>,
) -> Vec<f32> {
    swiglu_mlp_clear_traced_cfg(layer, cfg, ln_post, gate_p, up_p, down_p, h1, t, backend, rec).y
}

// =================================================================================================
// Calibration Recording Types
// =================================================================================================

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Range {
    pub lo: f64,
    pub hi: f64,
}

impl Range {
    pub fn abs(&self) -> f64 {
        self.lo.abs().max(self.hi.abs())
    }
}

/// Observed `[min, max]` of each named site.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Sites(pub BTreeMap<String, Range>);

impl Sites {
    pub fn note(&mut self, name: &str, vals: impl IntoIterator<Item = f64>) {
        let mut it = vals.into_iter().peekable();
        if it.peek().is_none() {
            return;
        }
        let r = self
            .0
            .entry(name.to_string())
            .or_insert(Range { lo: f64::INFINITY, hi: f64::NEG_INFINITY });
        for v in it {
            assert!(v.is_finite(), "site {name}: non-finite value {v}");
            r.lo = r.lo.min(v);
            r.hi = r.hi.max(v);
        }
    }

    pub fn merge(&mut self, o: &Sites) {
        for (k, r) in &o.0 {
            self.note(k, [r.lo, r.hi]);
        }
    }

    pub fn get(&self, name: &str) -> Option<Range> {
        self.0.get(name).copied()
    }
}

fn note(rec: &mut Option<&mut Sites>, name: &str, vals: impl IntoIterator<Item = f64>) {
    if let Some(s) = rec.as_deref_mut() {
        s.note(name, vals);
    }
}

fn f64s(v: &[f32]) -> impl Iterator<Item = f64> + '_ {
    v.iter().map(|&x| x as f64)
}

fn row_ss(v: &[f32], width: usize) -> Vec<f64> {
    v.chunks_exact(width)
        .map(|c| c.iter().map(|&x| (x as f64).powi(2)).sum())
        .collect()
}

// =================================================================================================
// Config-Driven Cleartext GDN & Full-GQA Layer Dispatch
// =================================================================================================

/// One Gated-DeltaNet decoder layer over `t` new tokens continuing `(tail, s)`, routing every
/// ternary projection through `backend`.
#[allow(clippy::too_many_arguments)]
pub fn gdn_layer_clear_cfg<P: Proj, B: ClearProjectionBackend + ?Sized>(
    layer: usize,
    cfg: &BonsaiConfig,
    m: &Layer0<P>,
    tail: &mut Vec<f32>,
    s: &mut [f64],
    x0: &[f32],
    t: usize,
    backend: &mut B,
    rec: &mut Option<&mut Sites>,
) -> Vec<f32> {
    let d = cfg.hidden_size;
    let hb = cfg.hadamard_block;
    let nk = cfg.linear_num_key_heads;
    let nv = cfg.linear_num_value_heads;
    let hd = cfg.linear_head_dim;
    let val_dim = cfg.val_dim();
    let qkv_dim = cfg.qkv_dim();
    let conv_k = cfg.linear_conv_kernel_dim;
    let eps = cfg.rms_norm_eps;

    note(rec, "x_ss", row_ss(x0, d));
    let xn1 = rmsnorm_eps(x0, &m.ln_in, d, eps);
    let qkv = backend.project_clear_rotated(
        clear_proj_desc(layer, ProjKind::GdnQkv, d, qkv_dim, hb),
        &m.qkv,
        &xn1,
        t,
    );
    let z = backend.project_clear_rotated(
        clear_proj_desc(layer, ProjKind::GdnZ, d, val_dim, hb),
        &m.z,
        &xn1,
        t,
    );
    let a = m.a.apply(&xn1, t);
    let b = m.b.apply(&xn1, t);
    note(rec, "xn1", f64s(&xn1));
    note(rec, "qkv", f64s(&qkv));
    note(rec, "z", f64s(&z));
    note(rec, "a", f64s(&a));
    note(rec, "b", f64s(&b));

    let want_rec = rec.is_some();
    let mut pre = Vec::new();
    let conv_act = conv1d_silu_cfg(
        &qkv,
        Some(tail),
        &m.conv,
        t,
        qkv_dim,
        conv_k,
        want_rec.then_some(&mut pre),
    );
    if want_rec {
        note(rec, "conv", pre.iter().copied());
    }
    note(rec, "conv_act", f64s(&conv_act));

    let (mut q_ss, mut k_ss) = (Vec::new(), Vec::new());
    let (q, k, v) = l2norm_qk_split_cfg(
        &conv_act,
        t,
        nk,
        nv,
        hd,
        eps,
        want_rec.then_some(&mut q_ss),
        want_rec.then_some(&mut k_ss),
    );
    if want_rec {
        note(rec, "q_ss", q_ss);
        note(rec, "k_ss", k_ss);
    }

    let beta: Vec<f32> = b.iter().map(|&x| sigmoid(x as f64) as f32).collect();
    let g: Vec<f32> = (0..t * nv)
        .map(|i| {
            (-(m.a_log[i % nv] as f64).exp() * softplus(a[i] as f64 + m.dt_bias[i % nv] as f64))
                as f32
        })
        .collect();
    note(rec, "beta", f64s(&beta));
    note(rec, "g", f64s(&g));
    if want_rec {
        note(
            rec,
            "v_beta",
            (0..t * val_dim)
                .map(|i| v[i] as f64 * beta[(i / val_dim) * nv + (i % val_dim) / hd] as f64),
        );
        if t >= 2 {
            let lo = (0..nv)
                .map(|h| (1..t).map(|r| g[r * nv + h] as f64).sum::<f64>())
                .fold(f64::INFINITY, f64::min);
            let hi = (nv..t * nv).map(|i| g[i] as f64).fold(f64::NEG_INFINITY, f64::max);
            note(rec, "dlt", [lo, hi]);
        }
    }

    let core = gated_delta_cfg(&q, &k, &v, &beta, &g, t, nk, nv, hd, s);
    note(rec, "core_ss", row_ss(&core, hd));

    let (mut gn, mut sz) = (Vec::new(), Vec::new());
    let gated = gated_rmsnorm_silu_cfg(
        &core,
        &z,
        &m.norm_w,
        hd,
        eps,
        want_rec.then_some((&mut gn, &mut sz)),
    );
    if want_rec {
        note(rec, "gnorm", gn);
        note(rec, "silu_z", sz);
    }
    note(rec, "gated", f64s(&gated));

    let gated_out = reorder_gdn_v_for_ssm_out(&gated, t, nk, nv, hd, m.gdn_v_grouped);
    let attn = backend.project_clear_rotated(
        clear_proj_desc(layer, ProjKind::GdnOut, val_dim, d, hb),
        &m.out,
        &gated_out,
        t,
    );
    note(rec, "attn", f64s(&attn));
    let h1: Vec<f32> = x0.iter().zip(&attn).map(|(&a, &b)| a + b).collect();
    swiglu_mlp_clear_cfg(layer, cfg, &m.ln_post, &m.gate, &m.up, &m.down, &h1, t, backend, rec)
}

/// One full-GQA attention decoder layer over `t` new tokens at positions `pos0..pos0 + t`,
/// appending to `(kc, vc)` and routing every ternary projection through `backend`.
#[allow(clippy::too_many_arguments)]
pub fn attn_layer_clear_cfg<P: Proj, B: ClearProjectionBackend + ?Sized>(
    layer: usize,
    cfg: &BonsaiConfig,
    a: &AttnRef<P>,
    f: &Mlp<P>,
    kc: &mut Vec<f32>,
    vc: &mut Vec<f32>,
    pos0: usize,
    x0: &[f32],
    t: usize,
    backend: &mut B,
    rec: &mut Option<&mut Sites>,
) -> Vec<f32> {
    let d = cfg.hidden_size;
    let hb = cfg.hadamard_block;
    let nh = cfg.num_attention_heads;
    let nkv = cfg.num_key_value_heads;
    let ahd = cfg.head_dim;
    let q_rows = cfg.attn_q_rows();
    let kv_dim = cfg.attn_kv_dim();
    let o_dim = cfg.attn_o_dim();
    let eps = cfg.rms_norm_eps;

    note(rec, "x_ss", row_ss(x0, d));
    let xn = rmsnorm_eps(x0, &a.ln_in, d, eps);
    let qg = backend.project_clear_rotated(
        clear_proj_desc(layer, ProjKind::AttnQ, d, q_rows, hb),
        &a.q,
        &xn,
        t,
    );
    let kp = backend.project_clear_rotated(
        clear_proj_desc(layer, ProjKind::AttnK, d, kv_dim, hb),
        &a.k,
        &xn,
        t,
    );
    let vp = backend.project_clear_rotated(
        clear_proj_desc(layer, ProjKind::AttnV, d, kv_dim, hb),
        &a.v,
        &xn,
        t,
    );
    let (mut q, mut gate) = (vec![0f32; t * o_dim], vec![0f32; t * o_dim]);
    for r in 0..t {
        for h in 0..nh {
            let src = r * q_rows + h * 2 * ahd;
            let dst = r * o_dim + h * ahd;
            q[dst..dst + ahd].copy_from_slice(&qg[src..src + ahd]);
            gate[dst..dst + ahd].copy_from_slice(&qg[src + ahd..src + 2 * ahd]);
        }
    }
    note(rec, "xn1", f64s(&xn));
    note(rec, "q", f64s(&q));
    note(rec, "q_gate", f64s(&gate));
    note(rec, "k", f64s(&kp));
    note(rec, "v", f64s(&vp));
    note(rec, "q_ss", row_ss(&q, ahd));
    note(rec, "k_ss", row_ss(&kp, ahd));

    let mut qn = rmsnorm_eps(&q, &a.q_norm, ahd, eps);
    let mut kn = rmsnorm_eps(&kp, &a.k_norm, ahd, eps);
    apply_partial_rope_f32(&mut qn, nh, ahd, cfg.rotary_dim, cfg.rope_theta, pos0, t);
    apply_partial_rope_f32(&mut kn, nkv, ahd, cfg.rotary_dim, cfg.rope_theta, pos0, t);
    note(rec, "qn", f64s(&qn));
    note(rec, "kn", f64s(&kn));
    kc.extend_from_slice(&kn);
    vc.extend_from_slice(&vp);

    let scale = 1.0 / (ahd as f64).sqrt();
    let group = cfg.attn_gqa_ratio();
    let per = par_map(nh, |h| {
        let kvh = h / group;
        let mut out = vec![0f32; t * ahd];
        let (mut smin, mut smax, mut shmin) = (f64::INFINITY, f64::NEG_INFINITY, 0f64);
        for r in 0..t {
            let qr = &qn[r * o_dim + h * ahd..r * o_dim + (h + 1) * ahd];
            let n = pos0 + r + 1;
            let sc: Vec<f64> = (0..n)
                .map(|p| {
                    let kr = &kc[p * kv_dim + kvh * ahd..p * kv_dim + (kvh + 1) * ahd];
                    qr.iter().zip(kr).map(|(&x, &y)| x as f64 * y as f64).sum::<f64>() * scale
                })
                .collect();
            let mx = sc.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
            let e: Vec<f64> = sc.iter().map(|&s| (s - mx).exp()).collect();
            let z: f64 = e.iter().sum();
            for d_i in 0..ahd {
                let mut o = 0f64;
                for p in 0..n {
                    o += e[p] * vc[p * kv_dim + kvh * ahd + d_i] as f64;
                }
                out[r * ahd + d_i] = (o / z) as f32;
            }
            for &s in &sc {
                smin = smin.min(s);
                smax = smax.max(s);
                shmin = shmin.min(s - mx);
            }
        }
        (out, smin, smax, shmin)
    });
    let mut core = vec![0f32; t * o_dim];
    for (h, (out, smin, smax, shmin)) in per.into_iter().enumerate() {
        for r in 0..t {
            core[r * o_dim + h * ahd..r * o_dim + (h + 1) * ahd]
                .copy_from_slice(&out[r * ahd..(r + 1) * ahd]);
        }
        note(rec, "scores", [smin, smax]);
        note(rec, "scores_shifted", [shmin, 0.0]);
    }
    note(rec, "attn_core", f64s(&core));

    let gated: Vec<f32> = core
        .iter()
        .zip(&gate)
        .map(|(&c, &g)| (c as f64 * sigmoid(g as f64)) as f32)
        .collect();
    note(rec, "gated", f64s(&gated));
    let o = backend.project_clear_rotated(
        clear_proj_desc(layer, ProjKind::AttnO, o_dim, d, hb),
        &a.o,
        &gated,
        t,
    );
    note(rec, "attn", f64s(&o));
    let h1: Vec<f32> = x0.iter().zip(&o).map(|(&a, &b)| a + b).collect();
    swiglu_mlp_clear_cfg(layer, cfg, &f.ln_post, &f.gate, &f.up, &f.down, &h1, t, backend, rec)
}

// =================================================================================================
// Unified Multi-Layer `BonsaiTrunk` (2B 24L, 27B 64L, Tiny Test + MTP + `fast_lm_head`)
// =================================================================================================

/// One decoder block of [`BonsaiTrunk`]: Gated-DeltaNet or full-GQA attention + SwiGLU MLP.
pub enum Block<P = PackedTernary> {
    Gdn(Layer0<P>),
    Attn(AttnRef<P>, Mlp<P>),
}

/// Unified multi-layer cleartext Bonsai trunk covering `Ternary-Bonsai-2-2B` (24L, `H_512`),
/// `Ternary-Bonsai-2.5-27B` (64L, `H_1024`), and synthetic configs, with optional `MtpLayer`
/// speculative draft head and pluggable [`ClearProjectionBackend`] / [`crate::fast_lm_head`] dispatch.
pub struct BonsaiTrunk<P = PackedTernary> {
    pub cfg: BonsaiConfig,
    pub layers: Vec<Block<P>>,
    pub final_norm: Vec<f32>,
    pub lm_head: P,
    pub mtp: Option<MtpLayer<P>>,
    pub shard: Option<SafetensorsShard>,
}

impl<P: Proj> BonsaiTrunk<P> {
    /// Construct an in-memory multi-layer trunk (no Safetensors shard required on disk).
    pub fn from_parts(
        cfg: BonsaiConfig,
        layers: Vec<Block<P>>,
        final_norm: Vec<f32>,
        lm_head: P,
        mtp: Option<MtpLayer<P>>,
    ) -> Self {
        assert_eq!(final_norm.len(), cfg.hidden_size);
        Self { cfg, layers, final_norm, lm_head, mtp, shard: None }
    }

    /// Load layers `0..n_layers` from `dir/model.safetensors` under explicit architecture `cfg`.
    pub fn load_with_cfg(cfg: BonsaiConfig, dir: &Path, n_layers: usize) -> Result<Self, String> {
        cfg.validate()?;
        let sh = SafetensorsShard::open(&dir.join("model.safetensors"))?;
        let mut layers = Vec::with_capacity(n_layers);
        for i in 0..n_layers {
            layers.push(if cfg.is_full_attention(i) {
                Block::Attn(AttnRef::load_cfg(&cfg, &sh, i)?, Mlp::load_cfg(&cfg, &sh, i)?)
            } else {
                Block::Gdn(Layer0::load_layer_cfg(&cfg, &sh, i)?)
            });
        }
        let final_norm = read_f32_named(&sh, "language_model.model.norm.weight", cfg.hidden_size)?;
        let lm_head = P::load_named(&sh, "language_model.lm_head", cfg.vocab_size, cfg.hidden_size)?;
        Ok(Self { cfg, layers, final_norm, lm_head, mtp: None, shard: Some(sh) })
    }

    /// Load layers `0..n_layers` of `Ternary-Bonsai-2.5-27B` from `dir/model.safetensors`.
    pub fn load_as(dir: &Path, n_layers: usize) -> Result<Self, String> {
        let mut cfg = BonsaiConfig::bonsai_27b();
        cfg.gdn_v_grouped = false;
        Self::load_with_cfg(cfg, dir, n_layers)
    }

    /// Look up embedding rows for `ids` from the backing `model.safetensors` shard.
    pub fn embed(&self, ids: &[u32]) -> Result<Vec<f32>, String> {
        let sh = self
            .shard
            .as_ref()
            .ok_or_else(|| "BonsaiTrunk has no backing safetensors shard".to_string())?;
        embed_rows_cfg(sh, &self.cfg, ids)
    }

    /// Run `t` new tokens (`x0`: `t x cfg.hidden_size`) through every trunk layer continuing `cache`,
    /// routing every ternary projection through `backend`.
    #[allow(clippy::too_many_arguments)]
    pub fn forward_chunk_with_backend<B: ClearProjectionBackend + ?Sized>(
        &self,
        cache: &mut TrunkCache,
        x0: &[f32],
        t: usize,
        logits_from: usize,
        keep_residuals: bool,
        mut rec: Option<&mut Recorder>,
        backend: &mut B,
    ) -> ChunkOut {
        let d = self.cfg.hidden_size;
        assert_eq!(x0.len(), t * d);
        assert!(logits_from <= t);
        assert_eq!(
            cache.layers.len(),
            self.layers.len(),
            "cache built for a different number of layers"
        );
        if let Some(r) = rec.as_deref_mut() {
            r.layers.resize(self.layers.len(), Sites::default());
        }
        let pos0 = cache.pos;
        let mut x = x0.to_vec();
        let mut residuals = Vec::new();
        for (i, (b, st)) in self.layers.iter().zip(cache.layers.iter_mut()).enumerate() {
            let mut sites = rec.as_deref_mut().map(|r| &mut r.layers[i]);
            x = match (b, st) {
                (Block::Gdn(l), LayerState::Gdn { tail, s }) => {
                    gdn_layer_clear_cfg(i, &self.cfg, l, tail, s, &x, t, backend, &mut sites)
                }
                (Block::Attn(a, f), LayerState::Attn { k, v }) => {
                    attn_layer_clear_cfg(i, &self.cfg, a, f, k, v, pos0, &x, t, backend, &mut sites)
                }
                _ => panic!("cache layer {i} does not match the model"),
            };
            if keep_residuals {
                residuals.push(x.clone());
            }
        }
        cache.pos += t;
        let normed = rmsnorm_eps(&x, &self.final_norm, d, self.cfg.rms_norm_eps);
        let lm_desc = clear_proj_desc(
            usize::MAX,
            ProjKind::LmHead,
            d,
            self.lm_head.rows(),
            self.cfg.hadamard_block,
        );
        let logits = if logits_from < t {
            backend.project_clear_rotated(lm_desc, &self.lm_head, &normed[logits_from * d..], t - logits_from)
        } else {
            Vec::new()
        };
        if let Some(r) = rec {
            r.fin.note("final_ss", row_ss(&x, d));
            r.fin.note("final_normed", f64s(&normed));
            if t > 0 {
                if logits_from < t {
                    let v = self.lm_head.rows();
                    let last_off = (t - 1 - logits_from) * v;
                    r.fin.note("logits_last", f64s(&logits[last_off..last_off + v]));
                } else {
                    let last_logits = backend.project_clear_rotated(
                        lm_desc,
                        &self.lm_head,
                        &normed[(t - 1) * d..],
                        1,
                    );
                    r.fin.note("logits_last", f64s(&last_logits));
                }
            }
        }
        ChunkOut { hidden: x, normed, residuals, logits }
    }

    /// Run `t` new tokens using [`LocalClearMatmul`].
    pub fn forward_chunk(
        &self,
        cache: &mut TrunkCache,
        x0: &[f32],
        t: usize,
        logits_from: usize,
        keep_residuals: bool,
        rec: Option<&mut Recorder>,
    ) -> ChunkOut {
        self.forward_chunk_with_backend(
            cache,
            x0,
            t,
            logits_from,
            keep_residuals,
            rec,
            &mut LocalClearMatmul,
        )
    }

    /// Full sequence forward from an empty [`TrunkCache`].
    pub fn forward_full(&self, x0: &[f32], t: usize) -> FullRef {
        let mut c = TrunkCache::new(self);
        let o = self.forward_chunk(&mut c, x0, t, t.saturating_sub(1), true, None);
        FullRef { t, final_hidden: o.normed, residuals: o.residuals, logits_last: o.logits }
    }

    /// Execute the optional MTP speculative draft head (`blk.24` / `blk.64`) routed through `backend`.
    pub fn forward_mtp_with_backend<B: ClearProjectionBackend>(
        &self,
        embed_next: &[f32],
        hidden_prev: &[f32],
        t: usize,
        backend: &mut B,
    ) -> Option<(Vec<f32>, Vec<f32>)> {
        let mtp = self.mtp.as_ref()?;
        Some(run_mtp_clear(mtp, &self.lm_head, embed_next, hidden_prev, t, backend))
    }
}

impl BonsaiTrunk<PackedTernary> {
    /// Load all 64 layers of `Ternary-Bonsai-2.5-27B` from `dir/model.safetensors`.
    pub fn load(dir: &Path) -> Result<Self, String> {
        Self::load_as(dir, 64)
    }

    /// Load all 24 layers of `Ternary-Bonsai-2-2B` from `dir/model.safetensors`.
    pub fn load_2b(dir: &Path) -> Result<Self, String> {
        let cfg = BonsaiConfig::bonsai_2b();
        let n = cfg.num_layers;
        Self::load_with_cfg(cfg, dir, n)
    }

    /// Bytes held by the packed 2-bit ternary projections.
    pub fn packed_bytes(&self) -> usize {
        let mut n = self.lm_head.bytes();
        for b in &self.layers {
            n += match b {
                Block::Gdn(m) => [&m.qkv, &m.z, &m.out, &m.gate, &m.up, &m.down]
                    .iter()
                    .map(|p| p.bytes())
                    .sum::<usize>(),
                Block::Attn(a, f) => [&a.q, &a.k, &a.v, &a.o, &f.gate, &f.up, &f.down]
                    .iter()
                    .map(|p| p.bytes())
                    .sum::<usize>(),
            };
        }
        if let Some(mtp) = &self.mtp {
            n += mtp.eh_proj.bytes()
                + mtp.mlp_gate.bytes()
                + mtp.mlp_up.bytes()
                + mtp.mlp_down.bytes();
        }
        n
    }

    /// Fused zero-allocation quantized `final_norm -> H_block -> fast_lm_head` greedy argmax on a
    /// single final hidden vector (`cfg.hidden_size`).
    pub fn lm_head_argmax_quantized(&self, hidden_last: &[f32], b_act: u8) -> (u32, f32) {
        let d = self.cfg.hidden_size;
        assert_eq!(hidden_last.len(), d);
        let mut xr = rmsnorm_eps(hidden_last, &self.final_norm, d, self.cfg.rms_norm_eps);
        signed_fwht_f32(&mut xr, &self.lm_head.signs, self.cfg.hadamard_block);
        self.lm_head.apply_quantized_argmax(&xr, b_act)
    }

    /// Fused zero-allocation quantized `final_norm -> H_block -> fast_lm_head` top-K selection on a
    /// single final hidden vector (`cfg.hidden_size`).
    pub fn lm_head_topk_quantized(
        &self,
        hidden_last: &[f32],
        b_act: u8,
        top_k: usize,
    ) -> Vec<(u32, f32)> {
        let d = self.cfg.hidden_size;
        assert_eq!(hidden_last.len(), d);
        let mut xr = rmsnorm_eps(hidden_last, &self.final_norm, d, self.cfg.rms_norm_eps);
        signed_fwht_f32(&mut xr, &self.lm_head.signs, self.cfg.hadamard_block);
        self.lm_head.apply_quantized_topk(&xr, b_act, top_k)
    }
}

/// Carried state of one layer in [`TrunkCache`].
pub enum LayerState {
    /// `tail`: last `min(pos, conv_k - 1)` pre-conv `qkv` rows; `s`: `nv * hd * hd` recurrent state.
    Gdn { tail: Vec<f32>, s: Vec<f64> },
    /// Normalized, rotated keys and values of every position so far (`pos x attn_kv_dim` each).
    Attn { k: Vec<f32>, v: Vec<f32> },
}

/// Stateful inference cache for [`BonsaiTrunk`] (supports arbitrary `BonsaiConfig` dimensions).
pub struct TrunkCache {
    pub pos: usize,
    pub layers: Vec<LayerState>,
}

impl TrunkCache {
    pub fn new<P>(m: &BonsaiTrunk<P>) -> Self {
        let gdn_elems = m.cfg.gdn_state_elems();
        let layers = m
            .layers
            .iter()
            .map(|b| match b {
                Block::Gdn(_) => LayerState::Gdn { tail: Vec::new(), s: vec![0f64; gdn_elems] },
                Block::Attn(..) => LayerState::Attn { k: Vec::new(), v: Vec::new() },
            })
            .collect();
        Self { pos: 0, layers }
    }
}

/// Per-layer and final sites recorded by [`forward_chunk`].
#[derive(Clone, Debug, Default)]
pub struct Recorder {
    pub layers: Vec<Sites>,
    pub fin: Sites,
}

pub struct ChunkOut {
    /// Output of the last layer (before the final norm), `t x D`.
    pub hidden: Vec<f32>,
    /// The final-normed rows, `t x D`.
    pub normed: Vec<f32>,
    /// Every layer's output (`keep_residuals`), `layers x t x D`.
    pub residuals: Vec<Vec<f32>>,
    /// Logits of rows `logits_from..t`, `vocab_size` each.
    pub logits: Vec<f32>,
}

pub struct FullRef {
    pub t: usize,
    /// Final-normed hidden states, `t x D`.
    pub final_hidden: Vec<f32>,
    /// Output of every layer, `layers x t x D` (`residuals[i]` is layer `i`'s `y`).
    pub residuals: Vec<Vec<f32>>,
    /// Logits of the last token.
    pub logits_last: Vec<f32>,
}

/// Run `t` new tokens (`x0`, `t x m.cfg.hidden_size`) through every layer of `m`, continuing `cache`.
pub fn forward_chunk<P: Proj>(
    m: &BonsaiTrunk<P>,
    cache: &mut TrunkCache,
    x0: &[f32],
    t: usize,
    logits_from: usize,
    keep_residuals: bool,
    rec: Option<&mut Recorder>,
) -> ChunkOut {
    m.forward_chunk(cache, x0, t, logits_from, keep_residuals, rec)
}

/// All layers of `model` over `x0` (`t x model.cfg.hidden_size`) from an empty cache.
pub fn full_forward<P: Proj>(model: &BonsaiTrunk<P>, x0: &[f32], t: usize) -> FullRef {
    model.forward_full(x0, t)
}

/// Index of the largest logit (lowest index on a tie, ignoring NaNs via [`crate::fast_lm_head::better_logit`])
/// and its margin over the runner-up.
pub fn argmax_margin(l: &[f32]) -> (u32, f32) {
    let mut best = 0u32;
    let mut b1 = f32::NEG_INFINITY;
    let mut b2 = f32::NEG_INFINITY;
    for (i, &v) in l.iter().enumerate() {
        if v.is_nan() {
            continue;
        }
        let idx = i as u32;
        if crate::fast_lm_head::better_logit(idx, v, best, b1) {
            b2 = b1;
            b1 = v;
            best = idx;
        } else if v > b2 {
            b2 = v;
        }
    }
    (best, b1 - b2)
}

pub struct Greedy {
    pub ids: Vec<u32>,
    /// Top-1 minus top-2 logit at each generated token.
    pub margins: Vec<f32>,
    pub prefill_s: f64,
    pub decode_s: Vec<f64>,
}

/// Greedy decoding with [`TrunkCache`]: one prefill chunk over the prompt, then one chunk per token.
pub fn greedy_with<P: Proj>(
    model: &BonsaiTrunk<P>,
    prompt_ids: &[u32],
    n_new: usize,
) -> Result<Greedy, String> {
    if prompt_ids.is_empty() {
        return Err("greedy: empty prompt".into());
    }
    let mut c = TrunkCache::new(model);
    let t0 = std::time::Instant::now();
    let x0 = model.embed(prompt_ids)?;
    let o = forward_chunk(model, &mut c, &x0, prompt_ids.len(), prompt_ids.len() - 1, false, None);
    let prefill_s = t0.elapsed().as_secs_f64();
    let (mut ids, mut margins, mut decode_s) = (Vec::new(), Vec::new(), Vec::new());
    let (mut next, mut mg) = argmax_margin(&o.logits);
    for step in 0..n_new {
        ids.push(next);
        margins.push(mg);
        if step + 1 == n_new {
            break;
        }
        let ts = std::time::Instant::now();
        let x = model.embed(&[next])?;
        let o = forward_chunk(model, &mut c, &x, 1, 0, false, None);
        (next, mg) = argmax_margin(&o.logits);
        decode_s.push(ts.elapsed().as_secs_f64());
    }
    Ok(Greedy { ids, margins, prefill_s, decode_s })
}

pub fn greedy<P: Proj>(
    model: &BonsaiTrunk<P>,
    prompt_ids: &[u32],
    n_new: usize,
) -> Result<Vec<u32>, String> {
    Ok(greedy_with(model, prompt_ids, n_new)?.ids)
}
