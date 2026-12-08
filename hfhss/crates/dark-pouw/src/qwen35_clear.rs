// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Cleartext `f32` forward pass of `Qwen/Qwen3.5-0.8B-Base` (24 layers: Gated-DeltaNet blocks and every fourth
//! layer full attention, SwiGLU MLPs, tied LM head), shared by the Dark-PoUW and private-LoRA end-to-end
//! binaries. Weights come from the cached safetensors shard through `hfhss_benches::qwen35_bridge`.

use crate::par::par_map;
use hfhss_benches::qwen35_bridge::{SafetensorsShard, QWEN35_CONV_W, QWEN35_D_FF, QWEN35_D_MODEL, QWEN35_QKV_DIM, QWEN35_RMS_EPS};
use hfhss_benches::{GDN_DIM, GDN_HEADS};

pub const EMBED_TENSOR: &str = "model.language_model.embed_tokens.weight";
pub const FINAL_NORM_TENSOR: &str = "model.language_model.norm.weight";

#[inline]
pub fn silu(x: f32) -> f32 { x / (1.0 + (-x).exp()) }
#[inline]
pub fn sigmoid(x: f32) -> f32 { 1.0 / (1.0 + (-x).exp()) }
#[inline]
pub fn softplus(x: f32) -> f32 { if x > 20.0 { x } else { x.exp().ln_1p() } }

pub fn rmsnorm_zero_centred(x: &[f32], w: &[f32], dim: usize) -> Vec<f32> {
    let mut out = vec![0.0f32; x.len()];
    for (xr, or) in x.chunks_exact(dim).zip(out.chunks_exact_mut(dim)) {
        let inv = 1.0 / (xr.iter().map(|v| v * v).sum::<f32>() / (dim as f32) + QWEN35_RMS_EPS).sqrt();
        for ((o, &v), &g) in or.iter_mut().zip(xr).zip(w) {
            *o = v * inv * (1.0 + g);
        }
    }
    out
}

pub fn proj_f32_rm(x: &[f32], m_tok: usize, w_rm: &[f32], n_out: usize, k_in: usize) -> Vec<f32> {
    let cols = par_map(n_out, |j| {
        let wr = &w_rm[j * k_in..(j + 1) * k_in];
        (0..m_tok).map(|i| x[i * k_in..(i + 1) * k_in].iter().zip(wr).map(|(a, b)| a * b).sum::<f32>()).collect::<Vec<f32>>()
    });
    let mut y = vec![0.0f32; m_tok * n_out];
    for (j, col) in cols.iter().enumerate() {
        for (i, &v) in col.iter().enumerate() {
            y[i * n_out + j] = v;
        }
    }
    y
}

pub enum ClearLayer {
    Gdn {
        ln_w: Vec<f32>, qkv: Vec<f32>, z: Vec<f32>, a_w: Vec<f32>, b_w: Vec<f32>,
        conv_w: Vec<f32>, a_log: Vec<f32>, dt_bias: Vec<f32>, norm_w: Vec<f32>, out_w: Vec<f32>,
        post_ln_w: Vec<f32>, gate_w: Vec<f32>, up_w: Vec<f32>, down_w: Vec<f32>,
    },
    FullAttn {
        ln_w: Vec<f32>, q_w: Vec<f32>, k_w: Vec<f32>, v_w: Vec<f32>, q_norm: Vec<f32>, k_norm: Vec<f32>, o_w: Vec<f32>,
        post_ln_w: Vec<f32>, gate_w: Vec<f32>, up_w: Vec<f32>, down_w: Vec<f32>,
    },
}

impl ClearLayer {
    pub fn load(shard: &SafetensorsShard, layer: usize) -> Result<Self, String> {
        let pfx = format!("model.language_model.layers.{layer}");
        let rd = |s: &str| shard.read_f32(&format!("{pfx}.{s}")).map(|(_, d)| d);
        if layer % 4 != 3 {
            Ok(Self::Gdn {
                ln_w: rd("input_layernorm.weight")?, qkv: rd("linear_attn.in_proj_qkv.weight")?,
                z: rd("linear_attn.in_proj_z.weight")?, a_w: rd("linear_attn.in_proj_a.weight")?,
                b_w: rd("linear_attn.in_proj_b.weight")?, conv_w: rd("linear_attn.conv1d.weight")?,
                a_log: rd("linear_attn.A_log")?, dt_bias: rd("linear_attn.dt_bias")?,
                norm_w: rd("linear_attn.norm.weight")?, out_w: rd("linear_attn.out_proj.weight")?,
                post_ln_w: rd("post_attention_layernorm.weight")?, gate_w: rd("mlp.gate_proj.weight")?,
                up_w: rd("mlp.up_proj.weight")?, down_w: rd("mlp.down_proj.weight")?,
            })
        } else {
            Ok(Self::FullAttn {
                ln_w: rd("input_layernorm.weight")?, q_w: rd("self_attn.q_proj.weight")?,
                k_w: rd("self_attn.k_proj.weight")?, v_w: rd("self_attn.v_proj.weight")?,
                q_norm: rd("self_attn.q_norm.weight")?, k_norm: rd("self_attn.k_norm.weight")?,
                o_w: rd("self_attn.o_proj.weight")?, post_ln_w: rd("post_attention_layernorm.weight")?,
                gate_w: rd("mlp.gate_proj.weight")?, up_w: rd("mlp.up_proj.weight")?, down_w: rd("mlp.down_proj.weight")?,
            })
        }
    }

    /// Computes ONLY the attention/GDN sub-block `h1 = hidden + Mixer(hidden)` (the residual stream entering SwiGLU).
    pub fn forward_mixer(&self, hidden: &[f32], segments: &[(usize, usize)]) -> Vec<f32> {
        self.forward_mixer_with(hidden, segments, &proj_f32_rm)
    }

    /// [`Self::forward_mixer`] with the Gated-DeltaNet projections computed by `proj` (same contract as
    /// [`proj_f32_rm`]: `x` is `m_tok x k_in`, `w_rm` is `n_out x k_in` row-major, output `m_tok x n_out`). The
    /// full-attention branch always uses [`proj_f32_rm`].
    pub fn forward_mixer_with(&self, hidden: &[f32], segments: &[(usize, usize)], proj_f32_rm: &(dyn Fn(&[f32], usize, &[f32], usize, usize) -> Vec<f32> + Sync)) -> Vec<f32> {
        let m_tok = hidden.len() / QWEN35_D_MODEL;
        match self {
            Self::Gdn { ln_w, qkv, z, a_w, b_w, conv_w, a_log, dt_bias, norm_w, out_w, .. } => {
                let x = rmsnorm_zero_centred(hidden, ln_w, QWEN35_D_MODEL);
                let hd = GDN_HEADS * GDN_DIM;
                let (qkv_v, z_v) = (proj_f32_rm(&x, m_tok, qkv, QWEN35_QKV_DIM, QWEN35_D_MODEL), proj_f32_rm(&x, m_tok, z, hd, QWEN35_D_MODEL));
                let (a_v, b_v) = (proj_f32_rm(&x, m_tok, a_w, GDN_HEADS, QWEN35_D_MODEL), proj_f32_rm(&x, m_tok, b_w, GDN_HEADS, QWEN35_D_MODEL));
                let mut core = vec![0.0f32; m_tok * hd];
                let q_scale = 1.0 / (GDN_DIM as f32).sqrt();
                for &(s0, slen) in segments {
                    let mut conv = vec![0.0f32; slen * QWEN35_QKV_DIM];
                    for t in 0..slen {
                        for ch in 0..QWEN35_QKV_DIM {
                            let mut acc = 0.0f32;
                            for kw in 0..QWEN35_CONV_W {
                                if let Some(src) = (t + kw).checked_sub(QWEN35_CONV_W - 1) {
                                    acc += qkv_v[(s0 + src) * QWEN35_QKV_DIM + ch] * conv_w[ch * QWEN35_CONV_W + kw];
                                }
                            }
                            conv[t * QWEN35_QKV_DIM + ch] = silu(acc);
                        }
                    }
                    // heads are independent recurrences: run them in parallel, each into its own buffer
                    let per_head = par_map(GDN_HEADS, |h| {
                        let mut out = vec![0.0f32; slen * GDN_DIM];
                        let mut st = vec![0.0f32; GDN_DIM * GDN_DIM];
                        for t in 0..slen {
                            let row = &conv[t * QWEN35_QKV_DIM..(t + 1) * QWEN35_QKV_DIM];
                            let mut qt = row[h * GDN_DIM..(h + 1) * GDN_DIM].to_vec();
                            let mut kt = row[hd + h * GDN_DIM..hd + (h + 1) * GDN_DIM].to_vec();
                            let vt = &row[2 * hd + h * GDN_DIM..2 * hd + (h + 1) * GDN_DIM];
                            let inv_q = q_scale / (qt.iter().map(|v| v * v).sum::<f32>() + 1e-6).sqrt();
                            for v in &mut qt { *v *= inv_q; }
                            let inv_k = 1.0 / (kt.iter().map(|v| v * v).sum::<f32>() + 1e-6).sqrt();
                            for v in &mut kt { *v *= inv_k; }
                            let idx = (s0 + t) * GDN_HEADS + h;
                            let (bt, dec) = (sigmoid(b_v[idx]), (-a_log[h].exp() * softplus(a_v[idx] + dt_bias[h])).exp());
                            for sv in &mut st { *sv *= dec; }
                            let mut kv = [0.0f32; GDN_DIM];
                            for (i, &ki) in kt.iter().enumerate() {
                                for (acc, &sv) in kv.iter_mut().zip(&st[i * GDN_DIM..(i + 1) * GDN_DIM]) { *acc += sv * ki; }
                            }
                            let delta: [f32; GDN_DIM] = std::array::from_fn(|j| (vt[j] - kv[j]) * bt);
                            for (i, &ki) in kt.iter().enumerate() {
                                for (sv, &dj) in st[i * GDN_DIM..(i + 1) * GDN_DIM].iter_mut().zip(&delta) { *sv += ki * dj; }
                            }
                            let out_h = &mut out[t * GDN_DIM..(t + 1) * GDN_DIM];
                            for (i, &qi) in qt.iter().enumerate() {
                                for (yv, &sv) in out_h.iter_mut().zip(&st[i * GDN_DIM..(i + 1) * GDN_DIM]) { *yv += sv * qi; }
                            }
                        }
                        out
                    });
                    for (h, out) in per_head.iter().enumerate() {
                        for t in 0..slen {
                            core[(s0 + t) * hd + h * GDN_DIM..(s0 + t) * hd + (h + 1) * GDN_DIM].copy_from_slice(&out[t * GDN_DIM..(t + 1) * GDN_DIM]);
                        }
                    }
                }
                for (cr, zr) in core.as_chunks_mut::<GDN_DIM>().0.iter_mut().zip(z_v.as_chunks::<GDN_DIM>().0) {
                    let inv = 1.0 / (cr.iter().map(|v| v * v).sum::<f32>() / (GDN_DIM as f32) + QWEN35_RMS_EPS).sqrt();
                    for ((c, &w), &zg) in cr.iter_mut().zip(norm_w).zip(zr) { *c = w * (*c * inv) * silu(zg); }
                }
                let attn = proj_f32_rm(&core, m_tok, out_w, QWEN35_D_MODEL, hd);
                hidden.iter().zip(&attn).map(|(a, b)| a + b).collect()
            }
            Self::FullAttn { ln_w, q_w, k_w, v_w, q_norm, k_norm, o_w, .. } => {
                forward_full_attn_mixer(hidden, segments, m_tok, ln_w, q_w, k_w, v_w, q_norm, k_norm, o_w)
            }
        }
    }

    pub fn forward_swiglu_clear(&self, h1: &[f32]) -> Vec<f32> {
        let m_tok = h1.len() / QWEN35_D_MODEL;
        let (post_ln_w, gate_w, up_w, down_w) = match self {
            Self::Gdn { post_ln_w, gate_w, up_w, down_w, .. } | Self::FullAttn { post_ln_w, gate_w, up_w, down_w, .. } => (post_ln_w, gate_w, up_w, down_w),
        };
        let x2 = rmsnorm_zero_centred(h1, post_ln_w, QWEN35_D_MODEL);
        let g = proj_f32_rm(&x2, m_tok, gate_w, QWEN35_D_FF, QWEN35_D_MODEL);
        let u = proj_f32_rm(&x2, m_tok, up_w, QWEN35_D_FF, QWEN35_D_MODEL);
        let act: Vec<f32> = g.iter().zip(&u).map(|(&a, &b)| silu(a) * b).collect();
        proj_f32_rm(&act, m_tok, down_w, QWEN35_D_MODEL, QWEN35_D_FF)
    }

    pub fn mlp_weights(&self) -> (&[f32], &[f32], &[f32], &[f32]) {
        match self {
            Self::Gdn { post_ln_w, gate_w, up_w, down_w, .. } | Self::FullAttn { post_ln_w, gate_w, up_w, down_w, .. } => {
                (post_ln_w, gate_w, up_w, down_w)
            }
        }
    }

    /// The SwiGLU activation `silu(gate(x)) * up(x)` entering `down_proj` (`m_tok x d_ff`), `x = RMSNorm(h1)`.
    pub fn mlp_act(&self, h1: &[f32]) -> Vec<f32> {
        let m_tok = h1.len() / QWEN35_D_MODEL;
        let (post_ln_w, gate_w, up_w, _) = self.mlp_weights();
        let x2 = rmsnorm_zero_centred(h1, post_ln_w, QWEN35_D_MODEL);
        let g = proj_f32_rm(&x2, m_tok, gate_w, QWEN35_D_FF, QWEN35_D_MODEL);
        let u = proj_f32_rm(&x2, m_tok, up_w, QWEN35_D_FF, QWEN35_D_MODEL);
        g.iter().zip(&u).map(|(&a, &b)| silu(a) * b).collect()
    }

    /// `down_proj` on an activation from [`Self::mlp_act`].
    pub fn down(&self, act: &[f32]) -> Vec<f32> {
        let m_tok = act.len() / QWEN35_D_FF;
        proj_f32_rm(act, m_tok, self.mlp_weights().3, QWEN35_D_MODEL, QWEN35_D_FF)
    }

    pub fn forward_full(&self, hidden: &[f32], segments: &[(usize, usize)]) -> Vec<f32> {
        let h1 = self.forward_mixer(hidden, segments);
        let y = self.forward_swiglu_clear(&h1);
        h1.iter().zip(&y).map(|(a, b)| a + b).collect()
    }
}

#[allow(clippy::too_many_arguments)]
pub fn forward_full_attn_mixer(
    hidden: &[f32], segments: &[(usize, usize)], m_tok: usize,
    ln_w: &[f32], q_w: &[f32], k_w: &[f32], v_w: &[f32], q_norm: &[f32], k_norm: &[f32], o_w: &[f32],
) -> Vec<f32> {
    let x1 = rmsnorm_zero_centred(hidden, ln_w, QWEN35_D_MODEL);
    let qg = proj_f32_rm(&x1, m_tok, q_w, 4096, QWEN35_D_MODEL);
    let kr = proj_f32_rm(&x1, m_tok, k_w, 512, QWEN35_D_MODEL);
    let vr = proj_f32_rm(&x1, m_tok, v_w, 512, QWEN35_D_MODEL);
    let mut attn_gated = vec![0.0f32; m_tok * 2048];
    let rope64 = |v: &mut [f32], pos: usize| {
        for i in 0..32 {
            let ang = (pos as f32) / (10_000_000.0_f64.powf((2 * i) as f64 / 64.0) as f32);
            let (c, s, x0, x1) = (ang.cos(), ang.sin(), v[i], v[i + 32]);
            v[i] = x0 * c - x1 * s;
            v[i + 32] = x1 * c + x0 * s;
        }
    };
    for &(s0, slen) in segments {
        let (mut q_rot, mut gates, mut k_rot) = (vec![0.0f32; slen * 2048], vec![0.0f32; slen * 2048], vec![0.0f32; slen * 512]);
        for t in 0..slen {
            let qgr = &qg[(s0 + t) * 4096..(s0 + t + 1) * 4096];
            for h in 0..8 {
                let mut qn = rmsnorm_zero_centred(&qgr[h * 512..h * 512 + 256], q_norm, 256);
                rope64(&mut qn, t);
                q_rot[(t * 8 + h) * 256..(t * 8 + h + 1) * 256].copy_from_slice(&qn);
                gates[(t * 8 + h) * 256..(t * 8 + h + 1) * 256].copy_from_slice(&qgr[h * 512 + 256..(h + 1) * 512]);
            }
            let krow = &kr[(s0 + t) * 512..(s0 + t + 1) * 512];
            for kh in 0..2 {
                let mut kn = rmsnorm_zero_centred(&krow[kh * 256..(kh + 1) * 256], k_norm, 256);
                rope64(&mut kn, t);
                k_rot[(t * 2 + kh) * 256..(t * 2 + kh + 1) * 256].copy_from_slice(&kn);
            }
        }
        for t in 0..slen {
            for h in 0..8 {
                let kh = h / 4;
                let qv = &q_rot[(t * 8 + h) * 256..(t * 8 + h + 1) * 256];
                let mut sc: Vec<f32> = (0..=t).map(|tp| qv.iter().zip(&k_rot[(tp * 2 + kh) * 256..(tp * 2 + kh + 1) * 256]).map(|(a, b)| a * b).sum::<f32>() * 0.0625).collect();
                let mx = sc.iter().copied().fold(f32::NEG_INFINITY, f32::max);
                let mut dn = 0.0f32;
                for v in &mut sc { *v = (*v - mx).exp(); dn += *v; }
                let out_h = &mut attn_gated[(s0 + t) * 2048 + h * 256..(s0 + t) * 2048 + (h + 1) * 256];
                for (tp, &wt) in sc.iter().enumerate() {
                    let w = wt / dn;
                    for (o, &vd) in out_h.iter_mut().zip(&vr[(s0 + tp) * 512 + kh * 256..(s0 + tp) * 512 + (kh + 1) * 256]) { *o += w * vd; }
                }
                for (o, &gd) in out_h.iter_mut().zip(&gates[(t * 8 + h) * 256..(t * 8 + h + 1) * 256]) { *o *= sigmoid(gd); }
            }
        }
    }
    let ao = proj_f32_rm(&attn_gated, m_tok, o_w, QWEN35_D_MODEL, 2048);
    hidden.iter().zip(&ao).map(|(a, b)| a + b).collect()
}


/// Indices and values of the `k` largest logits, largest first.
pub fn top_k_indices(logits: &[f32], k: usize) -> Vec<(usize, f32)> {
    let mut idx: Vec<(usize, f32)> = logits.iter().copied().enumerate().collect();
    idx.sort_by(|a, b| b.1.total_cmp(&a.1));
    idx.truncate(k);
    idx
}
