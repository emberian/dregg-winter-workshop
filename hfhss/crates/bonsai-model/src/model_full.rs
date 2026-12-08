//! Cleartext reference of the whole Ternary Bonsai 2.5 27B (64 layers) for the MPC driver: the full-model loader
//! (projections at two bits per weight, [`PackedTernary`]), a stateful forward over token chunks with greedy decoding,
//! and per-layer calibration statistics of every site the layer-0 block sizes a table or a truncation for.
//!
//! Semantics, per the pack's `runtime/runtime.py` (which builds `mlx_lm`'s `qwen3_5.TextModel` and swaps every
//! quantized linear for its Hadamard-folded `Packed` module) and `transformers`' `Qwen3_5DecoderLayer`:
//! - Gated-DeltaNet layers (`i % 4 != 3`): exactly [`reference_forward`]'s layer-0 computation, generalized to a
//!   carried state (the last `CONV_K - 1` pre-conv rows and the per-head `128 x 128` recurrent state), so a chunk
//!   continues the sequence instead of starting it.
//! - Full-attention layers (`i % 4 == 3`): input RMSNorm; `q_proj` (`5120 -> 12288`, per head 256 query rows then
//!   256 output-gate rows); `k_proj`, `v_proj` (`5120 -> 1024`, 4 KV heads); per-head RMSNorm of the query and key with
//!   `q_norm`/`k_norm` (MLX weights, already `1 + w`); partial RoPE on the first 64 of 256 dimensions
//!   (`partial_rotary_factor 0.25`, `theta = 10^7`, non-interleaved halves; text positions make the three mRoPE
//!   sections coincide); causal softmax of `q k^T / 16`, query head `h` reading KV head `h / 6`; the output times
//!   `sigmoid(gate)`; `o_proj` (`6144 -> 5120`). Every one of the four projections reads `H_1024 (signs * x) / 32`.
//! - After the last layer: RMSNorm with `model.norm.weight`, then `lm_head` (`5120 -> 248320`, ternary, Hadamard-folded
//!   like every projection: it reads `H_1024 (signs * x) / 32` with its own 5120 signs).
#![allow(dead_code)]

use crate::model::*;
use dark_3pc_core::par::par_map;
use hfhss_benches::qwen35_bridge::{Json, SafetensorsShard};
use std::collections::BTreeMap;
use std::path::Path;

pub const N_LAYERS: usize = 64;
pub const VOCAB: usize = 248_320;
/// Rotated dimensions per attention head: `partial_rotary_factor 0.25` of 256.
pub const ROT_DIM: usize = 64;
pub const ROPE_THETA: f64 = 10_000_000.0;

pub enum Block<P = PackedTernary> {
    Gdn(Layer0<P>),
    Attn(AttnRef<P>, Mlp<P>),
}

/// The first `layers.len()` decoder layers, the final norm, the head and the open shard (embedding rows are read
/// from it on demand).
pub struct FullModel<P = PackedTernary> {
    pub layers: Vec<Block<P>>,
    pub final_norm: Vec<f32>,
    pub lm_head: P,
    pub shard: SafetensorsShard,
}

impl<P: Proj> FullModel<P> {
    /// Layers `0..n_layers` of `dir/model.safetensors` (`n_layers = N_LAYERS` for the whole model).
    pub fn load_as(dir: &Path, n_layers: usize) -> Result<Self, String> {
        let sh = SafetensorsShard::open(&dir.join("model.safetensors"))?;
        let mut layers = Vec::with_capacity(n_layers);
        for i in 0..n_layers {
            layers.push(if is_full_attention(i) { Block::Attn(AttnRef::load_as(&sh, i)?, Mlp::load_as(&sh, i)?) } else { Block::Gdn(Layer0::load_layer_as(&sh, i)?) });
        }
        let final_norm = read_f32_named(&sh, "language_model.model.norm.weight", D)?;
        let lm_head = P::load_named(&sh, "language_model.lm_head", VOCAB, D)?;
        Ok(Self { layers, final_norm, lm_head, shard: sh })
    }

    pub fn embed(&self, ids: &[u32]) -> Result<Vec<f32>, String> {
        embed_rows_from(&self.shard, ids)
    }
}

impl FullModel<PackedTernary> {
    pub fn load(dir: &Path) -> Result<Self, String> {
        Self::load_as(dir, N_LAYERS)
    }

    /// Bytes held by the packed projections.
    pub fn packed_bytes(&self) -> usize {
        let mut n = self.lm_head.bytes();
        for b in &self.layers {
            n += match b {
                Block::Gdn(m) => [&m.qkv, &m.z, &m.out, &m.gate, &m.up, &m.down].iter().map(|p| p.bytes()).sum::<usize>(),
                Block::Attn(a, f) => [&a.q, &a.k, &a.v, &a.o, &f.gate, &f.up, &f.down].iter().map(|p| p.bytes()).sum::<usize>(),
            };
        }
        n
    }
}

/// Carried state of one layer.
pub enum LayerState {
    /// `tail`: the last `min(pos, CONV_K - 1)` pre-conv `qkv` rows; `s[h * HD * HD + i * HD + j]`: head `h`'s state.
    Gdn { tail: Vec<f32>, s: Vec<f64> },
    /// Normalized, rotated keys and the values of every position so far (`pos x 1024` each).
    Attn { k: Vec<f32>, v: Vec<f32> },
}

pub struct Cache {
    pub pos: usize,
    pub layers: Vec<LayerState>,
}

impl Cache {
    pub fn new<P>(m: &FullModel<P>) -> Self {
        let layers = m
            .layers
            .iter()
            .map(|b| match b {
                Block::Gdn(_) => LayerState::Gdn { tail: Vec::new(), s: vec![0f64; NV * HD * HD] },
                Block::Attn(..) => LayerState::Attn { k: Vec::new(), v: Vec::new() },
            })
            .collect();
        Self { pos: 0, layers }
    }
}

// ------------------------------------------------------------------------------------------------------
// Recording
// ------------------------------------------------------------------------------------------------------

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
        let r = self.0.entry(name.to_string()).or_insert(Range { lo: f64::INFINITY, hi: f64::NEG_INFINITY });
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

/// Per-row sum of squares of `width`-wide rows (the `w` an RMSNorm / L2-norm `rsqrt` site sees, minus its `eps`).
fn row_ss(v: &[f32], width: usize) -> Vec<f64> {
    v.chunks_exact(width).map(|c| c.iter().map(|&x| (x as f64).powi(2)).sum()).collect()
}

// ------------------------------------------------------------------------------------------------------
// Layers
// ------------------------------------------------------------------------------------------------------

fn mlp_chunk<P: Proj>(ln_post: &[f32], gate_p: &P, up_p: &P, down_p: &P, h1: &[f32], t: usize, rec: &mut Option<&mut Sites>) -> Vec<f32> {
    note(rec, "h1", f64s(h1));
    note(rec, "h1_ss", row_ss(h1, D));
    let xn2 = rmsnorm(h1, ln_post, D);
    let gate = gate_p.apply_rotated(&xn2, t);
    let up = up_p.apply_rotated(&xn2, t);
    let act: Vec<f32> = gate.iter().zip(&up).map(|(&g, &u)| (silu(g as f64) * u as f64) as f32).collect();
    let down = down_p.apply_rotated(&act, t);
    let y: Vec<f32> = h1.iter().zip(&down).map(|(&a, &b)| a + b).collect();
    note(rec, "xn2", f64s(&xn2));
    note(rec, "gate", f64s(&gate));
    note(rec, "up", f64s(&up));
    note(rec, "act", f64s(&act));
    note(rec, "down", f64s(&down));
    note(rec, "y", f64s(&y));
    y
}

/// [`gated_delta`] continued from the state `s` (updated in place), heads in parallel; the per-head arithmetic is
/// [`gated_delta`]'s, operation for operation.
fn gated_delta_from(q: &[f32], k: &[f32], v: &[f32], beta: &[f32], g: &[f32], t: usize, s: &mut [f64]) -> Vec<f32> {
    let per = par_map(NV, |h| {
        let kh = h % NK;
        let mut st = s[h * HD * HD..(h + 1) * HD * HD].to_vec();
        let mut out = vec![0f32; t * HD];
        for r in 0..t {
            let qt = &q[r * KEY_DIM + kh * HD..r * KEY_DIM + (kh + 1) * HD];
            let kt = &k[r * KEY_DIM + kh * HD..r * KEY_DIM + (kh + 1) * HD];
            let vt = &v[r * VAL_DIM + h * HD..r * VAL_DIM + (h + 1) * HD];
            let dec = (g[r * NV + h] as f64).exp();
            let bt = beta[r * NV + h] as f64;
            for x in st.iter_mut() {
                *x *= dec;
            }
            let mut kv = [0f64; HD];
            for i in 0..HD {
                for j in 0..HD {
                    kv[j] += st[i * HD + j] * kt[i] as f64;
                }
            }
            let delta: [f64; HD] = std::array::from_fn(|j| (vt[j] as f64 - kv[j]) * bt);
            for i in 0..HD {
                for j in 0..HD {
                    st[i * HD + j] += kt[i] as f64 * delta[j];
                }
            }
            for j in 0..HD {
                let mut o = 0f64;
                for i in 0..HD {
                    o += st[i * HD + j] * qt[i] as f64;
                }
                out[r * HD + j] = o as f32;
            }
        }
        (st, out)
    });
    let mut core = vec![0f32; t * VAL_DIM];
    for (h, (st, out)) in per.into_iter().enumerate() {
        s[h * HD * HD..(h + 1) * HD * HD].copy_from_slice(&st);
        for r in 0..t {
            core[r * VAL_DIM + h * HD..r * VAL_DIM + (h + 1) * HD].copy_from_slice(&out[r * HD..(r + 1) * HD]);
        }
    }
    core
}

/// One Gated-DeltaNet layer over `t` new tokens continuing `tail`/`s`. With an empty state this is
/// [`reference_forward`]`(m, x0, t).y`.
fn gdn_chunk<P: Proj>(m: &Layer0<P>, tail: &mut Vec<f32>, s: &mut [f64], x0: &[f32], t: usize, rec: &mut Option<&mut Sites>) -> Vec<f32> {
    note(rec, "x_ss", row_ss(x0, D));
    let xn1 = rmsnorm(x0, &m.ln_in, D);
    let qkv = m.qkv.apply_rotated(&xn1, t);
    let z = m.z.apply_rotated(&xn1, t);
    let a = m.a.apply(&xn1, t);
    let b = m.b.apply(&xn1, t);
    note(rec, "xn1", f64s(&xn1));
    note(rec, "qkv", f64s(&qkv));
    note(rec, "z", f64s(&z));
    note(rec, "a", f64s(&a));
    note(rec, "b", f64s(&b));
    // causal depthwise conv over the carried rows then the chunk ([`conv_silu`]'s order: tap 0 first)
    let tr = tail.len() / QKV;
    let mut pre = vec![0f64; t * QKV];
    let mut conv_act = vec![0f32; t * QKV];
    for r in 0..t {
        for ch in 0..QKV {
            let mut acc = 0f64;
            for j in 0..CONV_K {
                let idx = (r + j) as isize - (CONV_K - 1) as isize;
                let src = if idx >= 0 {
                    Some(qkv[idx as usize * QKV + ch])
                } else {
                    let ti = tr as isize + idx;
                    (ti >= 0).then(|| tail[ti as usize * QKV + ch])
                };
                if let Some(x) = src {
                    acc += x as f64 * m.conv[ch * CONV_K + j] as f64;
                }
            }
            pre[r * QKV + ch] = acc;
            conv_act[r * QKV + ch] = silu(acc) as f32;
        }
    }
    let mut all = std::mem::take(tail);
    all.extend_from_slice(&qkv);
    let keep = (all.len() / QKV).min(CONV_K - 1);
    *tail = all[all.len() - keep * QKV..].to_vec();
    note(rec, "conv", pre.iter().copied());
    note(rec, "conv_act", f64s(&conv_act));
    let (mut q, mut k, mut v) = (vec![0f32; t * KEY_DIM], vec![0f32; t * KEY_DIM], vec![0f32; t * VAL_DIM]);
    let (mut q_ss, mut k_ss) = (Vec::with_capacity(t * NK), Vec::with_capacity(t * NK));
    for r in 0..t {
        let row = &conv_act[r * QKV..(r + 1) * QKV];
        q[r * KEY_DIM..(r + 1) * KEY_DIM].copy_from_slice(&row[..KEY_DIM]);
        k[r * KEY_DIM..(r + 1) * KEY_DIM].copy_from_slice(&row[KEY_DIM..2 * KEY_DIM]);
        v[r * VAL_DIM..(r + 1) * VAL_DIM].copy_from_slice(&row[2 * KEY_DIM..]);
        for h in 0..NK {
            for (which, vec, scale) in [(0, &mut q, 1.0 / (HD as f64).sqrt()), (1, &mut k, 1.0)] {
                let s = &mut vec[r * KEY_DIM + h * HD..r * KEY_DIM + (h + 1) * HD];
                let ss = s.iter().map(|&x| (x as f64).powi(2)).sum::<f64>();
                if which == 0 { q_ss.push(ss) } else { k_ss.push(ss) }
                let inv = 1.0 / (ss + EPS).sqrt();
                for x in s.iter_mut() {
                    *x = (*x as f64 * inv * scale) as f32;
                }
            }
        }
    }
    note(rec, "q_ss", q_ss);
    note(rec, "k_ss", k_ss);
    let beta: Vec<f32> = b.iter().map(|&x| sigmoid(x as f64) as f32).collect();
    let g: Vec<f32> = (0..t * NV).map(|i| (-(m.a_log[i % NV] as f64).exp() * softplus(a[i] as f64 + m.dt_bias[i % NV] as f64)) as f32).collect();
    note(rec, "beta", f64s(&beta));
    note(rec, "g", f64s(&g));
    note(rec, "v_beta", (0..t * VAL_DIM).map(|i| v[i] as f64 * beta[(i / VAL_DIM) * NV + (i % VAL_DIM) / HD] as f64));
    // decay sums dlt = c_ti - c_si over this chunk's pairs si < ti: the most negative is the whole chunk after its
    // first token, the least negative a single gate
    if t >= 2 {
        let lo = (0..NV).map(|h| (1..t).map(|r| g[r * NV + h] as f64).sum::<f64>()).fold(f64::INFINITY, f64::min);
        let hi = (NV..t * NV).map(|i| g[i] as f64).fold(f64::NEG_INFINITY, f64::max);
        note(rec, "dlt", [lo, hi]);
    }
    let core = gated_delta_from(&q, &k, &v, &beta, &g, t, s);
    note(rec, "core_ss", row_ss(&core, HD));
    let mut gated = core.clone();
    let (mut gn, mut sz) = (Vec::new(), Vec::new());
    let want = rec.is_some();
    for (cr, zr) in gated.chunks_exact_mut(HD).zip(z.chunks_exact(HD)) {
        let inv = 1.0 / (cr.iter().map(|&x| (x as f64).powi(2)).sum::<f64>() / HD as f64 + EPS).sqrt();
        for ((c, &w), &zg) in cr.iter_mut().zip(&m.norm_w).zip(zr) {
            if want {
                gn.push(*c as f64 * inv * w as f64);
                sz.push(silu(zg as f64));
            }
            *c = (*c as f64 * inv * w as f64 * silu(zg as f64)) as f32;
        }
    }
    note(rec, "gnorm", gn);
    note(rec, "silu_z", sz);
    note(rec, "gated", f64s(&gated));
    let gated_out = reorder_gdn_v_for_ssm_out(&gated, t, NK, NV, HD, m.gdn_v_grouped);
    let attn = m.out.apply_rotated(&gated_out, t);
    note(rec, "attn", f64s(&attn));
    let h1: Vec<f32> = x0.iter().zip(&attn).map(|(&a, &b)| a + b).collect();
    mlp_chunk(&m.ln_post, &m.gate, &m.up, &m.down, &h1, t, rec)
}

/// Partial RoPE in place on `heads` heads of 256 per row, positions `pos0..pos0 + t`: dimensions `i` and `i + 32` of the
/// first 64 rotate by `p theta^(-2 i / 64)`.
fn rope(x: &mut [f32], heads: usize, pos0: usize, t: usize) {
    let half = ROT_DIM / 2;
    let freq: Vec<f64> = (0..half).map(|i| ROPE_THETA.powf(-((2 * i) as f64) / ROT_DIM as f64)).collect();
    for r in 0..t {
        let p = (pos0 + r) as f64;
        for h in 0..heads {
            let base = (r * heads + h) * ATTN_HD;
            for i in 0..half {
                let (sn, cs) = (p * freq[i]).sin_cos();
                let (x1, x2) = (x[base + i] as f64, x[base + i + half] as f64);
                x[base + i] = (x1 * cs - x2 * sn) as f32;
                x[base + i + half] = (x2 * cs + x1 * sn) as f32;
            }
        }
    }
}

/// One full-attention layer over `t` new tokens at positions `pos0..`, appending to the key/value cache.
#[allow(clippy::too_many_arguments)]
fn attn_chunk<P: Proj>(a: &AttnRef<P>, f: &Mlp<P>, kc: &mut Vec<f32>, vc: &mut Vec<f32>, pos0: usize, x0: &[f32], t: usize, rec: &mut Option<&mut Sites>) -> Vec<f32> {
    note(rec, "x_ss", row_ss(x0, D));
    let xn = rmsnorm(x0, &a.ln_in, D);
    let qg = a.q.apply_rotated(&xn, t);
    let kp = a.k.apply_rotated(&xn, t);
    let vp = a.v.apply_rotated(&xn, t);
    let (mut q, mut gate) = (vec![0f32; t * ATTN_O_DIM], vec![0f32; t * ATTN_O_DIM]);
    for r in 0..t {
        for h in 0..ATTN_HEADS {
            let src = r * ATTN_Q_ROWS + h * 2 * ATTN_HD;
            let dst = r * ATTN_O_DIM + h * ATTN_HD;
            q[dst..dst + ATTN_HD].copy_from_slice(&qg[src..src + ATTN_HD]);
            gate[dst..dst + ATTN_HD].copy_from_slice(&qg[src + ATTN_HD..src + 2 * ATTN_HD]);
        }
    }
    note(rec, "xn1", f64s(&xn));
    note(rec, "q", f64s(&q));
    note(rec, "q_gate", f64s(&gate));
    note(rec, "k", f64s(&kp));
    note(rec, "v", f64s(&vp));
    note(rec, "q_ss", row_ss(&q, ATTN_HD));
    note(rec, "k_ss", row_ss(&kp, ATTN_HD));
    let mut qn = rmsnorm(&q, &a.q_norm, ATTN_HD);
    let mut kn = rmsnorm(&kp, &a.k_norm, ATTN_HD);
    rope(&mut qn, ATTN_HEADS, pos0, t);
    rope(&mut kn, ATTN_KV_HEADS, pos0, t);
    note(rec, "qn", f64s(&qn));
    note(rec, "kn", f64s(&kn));
    kc.extend_from_slice(&kn);
    vc.extend_from_slice(&vp);
    let scale = 1.0 / (ATTN_HD as f64).sqrt();
    let group = ATTN_HEADS / ATTN_KV_HEADS;
    // per head: output rows, and (min score, max score, min of score - row max)
    let per = par_map(ATTN_HEADS, |h| {
        let kvh = h / group;
        let mut out = vec![0f32; t * ATTN_HD];
        let (mut smin, mut smax, mut shmin) = (f64::INFINITY, f64::NEG_INFINITY, 0f64);
        for r in 0..t {
            let qr = &qn[r * ATTN_O_DIM + h * ATTN_HD..r * ATTN_O_DIM + (h + 1) * ATTN_HD];
            let n = pos0 + r + 1;
            let sc: Vec<f64> = (0..n)
                .map(|p| {
                    let kr = &kc[p * ATTN_KV_DIM + kvh * ATTN_HD..p * ATTN_KV_DIM + (kvh + 1) * ATTN_HD];
                    qr.iter().zip(kr).map(|(&x, &y)| x as f64 * y as f64).sum::<f64>() * scale
                })
                .collect();
            let mx = sc.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
            let e: Vec<f64> = sc.iter().map(|&s| (s - mx).exp()).collect();
            let z: f64 = e.iter().sum();
            for d in 0..ATTN_HD {
                let mut o = 0f64;
                for p in 0..n {
                    o += e[p] * vc[p * ATTN_KV_DIM + kvh * ATTN_HD + d] as f64;
                }
                out[r * ATTN_HD + d] = (o / z) as f32;
            }
            for &s in &sc {
                smin = smin.min(s);
                smax = smax.max(s);
                shmin = shmin.min(s - mx);
            }
        }
        (out, smin, smax, shmin)
    });
    let mut core = vec![0f32; t * ATTN_O_DIM];
    for (h, (out, smin, smax, shmin)) in per.into_iter().enumerate() {
        for r in 0..t {
            core[r * ATTN_O_DIM + h * ATTN_HD..r * ATTN_O_DIM + (h + 1) * ATTN_HD].copy_from_slice(&out[r * ATTN_HD..(r + 1) * ATTN_HD]);
        }
        note(rec, "scores", [smin, smax]);
        note(rec, "scores_shifted", [shmin, 0.0]);
    }
    note(rec, "attn_core", f64s(&core));
    let gated: Vec<f32> = core.iter().zip(&gate).map(|(&c, &g)| (c as f64 * sigmoid(g as f64)) as f32).collect();
    note(rec, "gated", f64s(&gated));
    let o = a.o.apply_rotated(&gated, t);
    note(rec, "attn", f64s(&o));
    let h1: Vec<f32> = x0.iter().zip(&o).map(|(&a, &b)| a + b).collect();
    mlp_chunk(&f.ln_post, &f.gate, &f.up, &f.down, &h1, t, rec)
}

// ------------------------------------------------------------------------------------------------------
// Model
// ------------------------------------------------------------------------------------------------------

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
    /// Logits of rows `logits_from..t`, `VOCAB` each.
    pub logits: Vec<f32>,
}

/// Run `t` new tokens (embeddings `x0`, `t x D`) through every layer, continuing `cache`, then the final norm and the
/// head on rows `logits_from..t`.
pub fn forward_chunk<P: Proj>(m: &FullModel<P>, cache: &mut Cache, x0: &[f32], t: usize, logits_from: usize, keep_residuals: bool, mut rec: Option<&mut Recorder>) -> ChunkOut {
    assert_eq!(x0.len(), t * D);
    assert!(logits_from <= t);
    assert_eq!(cache.layers.len(), m.layers.len(), "cache built for a different number of layers");
    if let Some(r) = rec.as_deref_mut() {
        r.layers.resize(m.layers.len(), Sites::default());
    }
    let pos0 = cache.pos;
    let mut x = x0.to_vec();
    let mut residuals = Vec::new();
    for (i, (b, st)) in m.layers.iter().zip(cache.layers.iter_mut()).enumerate() {
        let mut sites = rec.as_deref_mut().map(|r| &mut r.layers[i]);
        x = match (b, st) {
            (Block::Gdn(l), LayerState::Gdn { tail, s }) => gdn_chunk(l, tail, s, &x, t, &mut sites),
            (Block::Attn(a, f), LayerState::Attn { k, v }) => attn_chunk(a, f, k, v, pos0, &x, t, &mut sites),
            _ => panic!("cache layer {i} does not match the model"),
        };
        if keep_residuals {
            residuals.push(x.clone());
        }
    }
    cache.pos += t;
    let normed = rmsnorm(&x, &m.final_norm, D);
    let logits = if logits_from < t { m.lm_head.apply_rotated(&normed[logits_from * D..], t - logits_from) } else { Vec::new() };
    if let Some(r) = rec {
        r.fin.note("final_ss", row_ss(&x, D));
        r.fin.note("final_normed", f64s(&normed));
        if t > 0 {
            r.fin.note("logits_last", f64s(&m.lm_head.apply_rotated(&normed[(t - 1) * D..], 1)));
        }
    }
    ChunkOut { hidden: x, normed, residuals, logits }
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

/// All layers of `model` over the sequence `x0` (`t x D` embeddings) from the empty state.
pub fn full_forward<P: Proj>(model: &FullModel<P>, x0: &[f32], t: usize) -> FullRef {
    let mut c = Cache::new(model);
    let o = forward_chunk(model, &mut c, x0, t, t.saturating_sub(1), true, None);
    FullRef { t, final_hidden: o.normed, residuals: o.residuals, logits_last: o.logits }
}

/// Index of the largest logit (lowest index on a tie) and its margin over the runner-up.
pub fn argmax_margin(l: &[f32]) -> (u32, f32) {
    let (mut best, mut b1, mut b2) = (0usize, f32::NEG_INFINITY, f32::NEG_INFINITY);
    for (i, &v) in l.iter().enumerate() {
        if v > b1 {
            b2 = b1;
            b1 = v;
            best = i;
        } else if v > b2 {
            b2 = v;
        }
    }
    (best as u32, b1 - b2)
}

pub struct Greedy {
    pub ids: Vec<u32>,
    /// Top-1 minus top-2 logit at each generated token.
    pub margins: Vec<f32>,
    pub prefill_s: f64,
    pub decode_s: Vec<f64>,
}

/// Greedy decoding with the cache: one prefill chunk over the prompt, then one chunk per generated token.
pub fn greedy_with<P: Proj>(model: &FullModel<P>, prompt_ids: &[u32], n_new: usize) -> Result<Greedy, String> {
    if prompt_ids.is_empty() {
        return Err("greedy: empty prompt".into());
    }
    let mut c = Cache::new(model);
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

pub fn greedy<P: Proj>(model: &FullModel<P>, prompt_ids: &[u32], n_new: usize) -> Result<Vec<u32>, String> {
    Ok(greedy_with(model, prompt_ids, n_new)?.ids)
}

// ------------------------------------------------------------------------------------------------------
// Calibration
// ------------------------------------------------------------------------------------------------------

/// Public calibration texts besides `CALIB` (each chat-templated as a user turn): the custodians' tables are public
/// parameters, so they are sized on public text only, never on a client's prompt.
pub const PUBLIC_CALIB_TEXTS: &[(&str, &str)] = &[
    (
        "code",
        "Review this function and say whether it is correct:\n\nfn merge_sorted(a: &[i64], b: &[i64]) -> Vec<i64> {\n    let (mut i, mut j) = (0, 0);\n    let mut out = Vec::with_capacity(a.len() + b.len());\n    while i < a.len() && j < b.len() {\n        if a[i] <= b[j] { out.push(a[i]); i += 1; } else { out.push(b[j]); j += 1; }\n    }\n    out.extend_from_slice(&a[i..]);\n    out.extend_from_slice(&b[j..]);\n    out\n}\n\nThen write a test that merges [1, 4, 9] with [2, 3, 10, 11] and checks the result.",
    ),
    (
        "numbers",
        "Here are the monthly rainfall totals in millimetres for one station over two years: 78.2, 64.9, 55.1, 41.7, 30.3, 12.8, 4.1, 6.6, 19.4, 47.0, 69.5, 88.3, 81.0, 59.2, 61.4, 38.8, 27.5, 15.1, 2.9, 8.0, 22.7, 51.3, 73.6, 92.4. Compute the yearly totals, the wettest and driest month of each year, and the mean of the 24 values, and list the months above 60 mm.",
    ),
    (
        "dialogue",
        "Continue this conversation between a librarian and a visitor.\nVisitor: Hi, I am looking for a book about the history of bridges, ideally with lots of drawings.\nLibrarian: We have a few. Are you interested in a particular period, like Roman aqueducts or modern suspension bridges?\nVisitor: Mostly the nineteenth century, iron and early steel. My grandfather worked on a railway viaduct.\nLibrarian: Then you might like the engineering shelf on the second floor. Do you know which viaduct it was?\nVisitor:",
    ),
];

#[derive(Clone, Debug, PartialEq)]
pub struct LayerCalib {
    pub layer: usize,
    /// `"gdn"` or `"attn"`.
    pub kind: String,
    pub sites: Sites,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Calib {
    pub commit: String,
    /// `(name, tokens)` of every calibration text.
    pub texts: Vec<(String, usize)>,
    pub layers: Vec<LayerCalib>,
    /// `final_ss` (rows entering the final norm), `final_normed`, `logits_last` (each text's last position).
    pub fin: Sites,
}

/// What a recorded site must stay within for the layer-0 block's tables and truncations (`layer.rs`, `Plan::new` and
/// `run_block_tree`), in real units.
#[derive(Clone, Copy, Debug)]
pub enum Bound {
    /// `max |x| < lim`.
    Abs(f64),
    /// `max x < lim`.
    Hi(f64),
    /// `min x > lim`.
    Lo(f64),
}

/// `(site, bound, what sets it)`. The `x_ss`, `h1`, `h1_ss` and MLP entries apply to both layer kinds (the attention
/// layers get the same input RMSNorm and the same MLP); the rest are Gated-DeltaNet sites.
pub const LIMITS: &[(&str, Bound, &str)] = &[
    ("x_ss", Bound::Hi(4.0 - 4.0 / 64.0), "rs_in table top (W = 4)"),
    ("x_ss", Bound::Lo(4.0 / 64.0), "rs_in table floor W/64 (2 Newton steps from rsqrt(W/64) below it)"),
    ("x_ss", Bound::Hi(4096.0), "sum of x0^2 at 2^48 below 2^60 in the 61-bit field"),
    ("xn1", Bound::Abs(64.0), "xn1 truncation vb 58 at 2^52"),
    ("conv", Bound::Abs(64.0), "silu64 window [-64, 64) on the conv output"),
    ("conv_act", Bound::Abs(128.0), "conv SiLU output, 7 integer bits"),
    ("q_ss", Bound::Hi(4096.0 - 64.0), "rs_qk table top (W = 4096)"),
    ("q_ss", Bound::Lo(1.0 / 256.0), "rs_qk output w^-1/2 below 2^4"),
    ("k_ss", Bound::Hi(4096.0 - 64.0), "rs_qk table top (W = 4096)"),
    ("k_ss", Bound::Lo(1.0 / 256.0), "rs_qk output w^-1/2 below 2^4"),
    ("a", Bound::Abs(32.0), "g table window [-32, 32)"),
    ("b", Bound::Abs(32.0), "sigmoid table window [-32, 32)"),
    ("g", Bound::Lo(-64.0), "g spline output, 6 integer bits"),
    ("dlt", Bound::Lo(-4092.0), "decay range check: honest dlt > -4092"),
    ("v_beta", Bound::Abs(64.0), "beta v truncation vb 46 at 2^40"),
    ("core_ss", Bound::Hi(128.0 - 2.0), "rs_g table top (W = 128)"),
    ("core_ss", Bound::Lo(1.0 / 16384.0), "rs_g output w^-1/2 below 2^7"),
    ("gnorm", Bound::Abs(16.0), "gated-norm truncation vb 56 at 2^52"),
    ("z", Bound::Abs(64.0), "silu64 window [-64, 64) on z"),
    ("silu_z", Bound::Abs(128.0), "SiLU(z) output, 7 integer bits"),
    ("gated", Bound::Abs(512.0), "gated truncation vb 49 at 2^40"),
    ("attn", Bound::Abs(64.0), "out_proj truncation vb 47 at 2^41"),
    ("h1", Bound::Abs(64.0), "h20 truncation vb 30 at 2^24"),
    ("h1_ss", Bound::Hi(2048.0 - 32.0), "rs_post table top (W = 2048)"),
    ("h1_ss", Bound::Lo(32.0), "rs_post table floor W/64 (2 Newton steps from rsqrt(W/64) below it)"),
    ("xn2", Bound::Abs(8.0), "xn2 truncation vb 55 at 2^52"),
    ("gate", Bound::Abs(16.0), "silu16 window [-16, 16)"),
    ("up", Bound::Abs(32.0), "up truncation vb 42 at 2^37"),
    ("act", Bound::Abs(32.0), "act truncation vb 49 at 2^44"),
    ("down", Bound::Abs(64.0), "down truncation vb 47 at 2^41"),
];

const SHARED_SITES: &[&str] = &["x_ss", "h1", "h1_ss", "xn2", "gate", "up", "act", "down"];

#[derive(Clone, Debug)]
pub struct Exceed {
    pub layer: usize,
    pub kind: String,
    pub site: &'static str,
    pub observed: f64,
    pub limit: f64,
    pub why: &'static str,
}

impl Calib {
    /// Every (layer, site) whose observed range leaves a layer-0 table window or truncation bound ([`LIMITS`]).
    pub fn exceedances(&self) -> Vec<Exceed> {
        let mut out = Vec::new();
        for l in &self.layers {
            for &(site, bound, why) in LIMITS {
                if l.kind == "attn" && !SHARED_SITES.contains(&site) {
                    continue;
                }
                let Some(r) = l.sites.get(site) else { continue };
                let (bad, observed, limit) = match bound {
                    Bound::Abs(lim) => (r.abs() >= lim, r.abs(), lim),
                    Bound::Hi(lim) => (r.hi >= lim, r.hi, lim),
                    Bound::Lo(lim) => (r.lo <= lim, r.lo, lim),
                };
                if bad {
                    out.push(Exceed { layer: l.layer, kind: l.kind.clone(), site, observed, limit, why });
                }
            }
        }
        out
    }

    /// Every `(layer, site)` of `other` (`None` for the final sites) outside this calibration's range widened by
    /// `factor`: a site this calibration saw only at `>= 0` (sums of squares, `beta`) must keep `max <= factor max` and
    /// `min >= min / factor`; a signed site must keep `max |.| <= factor max |.|`. A site this one never saw is outside.
    pub fn outside(&self, other: &Calib, factor: f64) -> Vec<(Option<usize>, String, String)> {
        let check = |l: Option<usize>, mine: &Sites, theirs: &Sites, out: &mut Vec<(Option<usize>, String, String)>| {
            for (k, r) in &theirs.0 {
                let Some(p) = mine.get(k) else {
                    out.push((l, k.clone(), "not in the public calibration".into()));
                    continue;
                };
                if p.lo >= 0.0 {
                    if r.hi > factor * p.hi {
                        out.push((l, k.clone(), format!("max {:e} > {factor} x public max {:e}", r.hi, p.hi)));
                    }
                    if r.lo < p.lo / factor {
                        out.push((l, k.clone(), format!("min {:e} < public min {:e} / {factor}", r.lo, p.lo)));
                    }
                } else if r.abs() > factor * p.abs() {
                    out.push((l, k.clone(), format!("max |.| {:e} > {factor} x public max |.| {:e}", r.abs(), p.abs())));
                }
            }
        };
        let mut out = Vec::new();
        for lt in &other.layers {
            match self.layers.iter().find(|l| l.layer == lt.layer) {
                Some(lm) => check(Some(lt.layer), &lm.sites, &lt.sites, &mut out),
                None => out.push((Some(lt.layer), "*".into(), "layer not in the public calibration".into())),
            }
        }
        check(None, &self.fin, &other.fin, &mut out);
        out
    }

    pub fn to_json(&self) -> String {
        let num = |v: f64| -> String {
            assert!(v.is_finite());
            format!("{v:e}")
        };
        let sites = |s: &Sites| -> String { format!("{{{}}}", s.0.iter().map(|(k, r)| format!("\"{k}\": [{}, {}]", num(r.lo), num(r.hi))).collect::<Vec<_>>().join(", ")) };
        let mut o = String::from("{\n");
        o += &format!("  \"commit\": \"{}\",\n", esc(&self.commit));
        o += &format!("  \"texts\": [{}],\n", self.texts.iter().map(|(n, t)| format!("{{\"name\": \"{}\", \"tokens\": {t}}}", esc(n))).collect::<Vec<_>>().join(", "));
        o += "  \"site_units\": \"real values; *_ss are per-row sums of squares (D = 5120 for x/h1/final, 128 per GDN head for q/k/core, 256 per attention head for q/k); [min, max] over every row, head and text\",\n";
        o += "  \"layers\": [\n";
        o += &self.layers.iter().map(|l| format!("    {{\"layer\": {}, \"kind\": \"{}\", \"sites\": {}}}", l.layer, l.kind, sites(&l.sites))).collect::<Vec<_>>().join(",\n");
        o += "\n  ],\n";
        o += &format!("  \"final\": {},\n", sites(&self.fin));
        o += "  \"limits_source\": \"layer.rs Plan::new and run_block_tree: layer-0 table windows and truncation bounds in real units\",\n";
        o += "  \"exceedances\": [\n";
        o += &self
            .exceedances()
            .iter()
            .map(|e| format!("    {{\"layer\": {}, \"kind\": \"{}\", \"site\": \"{}\", \"observed\": {}, \"limit\": {}, \"why\": \"{}\"}}", e.layer, e.kind, e.site, num(e.observed), num(e.limit), esc(e.why)))
            .collect::<Vec<_>>()
            .join(",\n");
        o += "\n  ]\n}";
        o
    }

    /// Parse [`Calib::to_json`]'s output, or an object holding it under `"calibration"`.
    pub fn from_json(s: &str) -> Result<Self, String> {
        let root = Json::parse(s.as_bytes())?;
        let c = root.get("calibration").unwrap_or(&root);
        let f = |j: &Json| -> Result<f64, String> {
            match j {
                Json::Num(s) => s.parse::<f64>().map_err(|e| format!("number {s}: {e}")),
                _ => Err("expected a number".into()),
            }
        };
        let sites = |j: &Json| -> Result<Sites, String> {
            let mut s = Sites::default();
            for (k, v) in j.as_obj().ok_or("sites: not an object")? {
                match v.as_arr() {
                    Some([lo, hi]) => {
                        s.0.insert(k.clone(), Range { lo: f(lo)?, hi: f(hi)? });
                    }
                    _ => return Err(format!("site {k}: expected [min, max]")),
                }
            }
            Ok(s)
        };
        let commit = c.get("commit").and_then(Json::as_str).ok_or("missing commit")?.to_string();
        let mut texts = Vec::new();
        for t in c.get("texts").and_then(Json::as_arr).ok_or("missing texts")? {
            texts.push((t.get("name").and_then(Json::as_str).ok_or("text name")?.to_string(), t.get("tokens").and_then(Json::as_u64).ok_or("text tokens")? as usize));
        }
        let mut layers = Vec::new();
        for l in c.get("layers").and_then(Json::as_arr).ok_or("missing layers")? {
            layers.push(LayerCalib {
                layer: l.get("layer").and_then(Json::as_u64).ok_or("layer index")? as usize,
                kind: l.get("kind").and_then(Json::as_str).ok_or("layer kind")?.to_string(),
                sites: sites(l.get("sites").ok_or("layer sites")?)?,
            });
        }
        let fin = sites(c.get("final").ok_or("missing final")?)?;
        Ok(Self { commit, texts, layers, fin })
    }
}

fn esc(s: &str) -> String {
    let mut o = String::new();
    for ch in s.chars() {
        match ch {
            '"' => o += "\\\"",
            '\\' => o += "\\\\",
            c if (c as u32) < 0x20 => o += &format!("\\u{:04x}", c as u32),
            c => o.push(c),
        }
    }
    o
}

/// Run every text from the empty state and record every site of every layer, the final norm's input and the last
/// position's logits. `commit` is left empty for the caller.
pub fn calibrate<P: Proj>(model: &FullModel<P>, texts_ids: &[Vec<u32>]) -> Result<Calib, String> {
    let mut rec = Recorder::default();
    let mut texts = Vec::new();
    for (i, ids) in texts_ids.iter().enumerate() {
        if ids.is_empty() {
            return Err(format!("calibration text {i} is empty"));
        }
        let mut one = Recorder::default();
        let mut c = Cache::new(model);
        let x0 = model.embed(ids)?;
        forward_chunk(model, &mut c, &x0, ids.len(), ids.len(), false, Some(&mut one));
        rec.layers.resize(one.layers.len(), Sites::default());
        for (a, b) in rec.layers.iter_mut().zip(&one.layers) {
            a.merge(b);
        }
        rec.fin.merge(&one.fin);
        texts.push((format!("text{i}"), ids.len()));
    }
    let layers = rec
        .layers
        .into_iter()
        .enumerate()
        .map(|(i, sites)| LayerCalib { layer: i, kind: if is_full_attention(i) { "attn" } else { "gdn" }.to_string(), sites })
        .collect();
    Ok(Calib { commit: String::new(), texts, layers, fin: rec.fin })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    const CALIB: &str = "Calibration text for public activation bounds: The quick brown fox jumps over the lazy dog while a committee of engineers reviews quarterly budgets, renewable energy contracts, and the maintenance schedule for regional rail lines, then drafts a memo summarizing risks, open questions, and next steps for each department.";

    fn dir() -> PathBuf {
        std::env::var("BONSAI27B_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|_| PathBuf::from(std::env::var("HOME").unwrap_or_default()).join("hfhss/models/Ternary-Bonsai-2.5-27B"))
    }

    fn prompt48(dir: &Path) -> Vec<u32> {
        let tok = hfhss_benches::qwen35_bridge::QwenBpeTokenizer::from_file(&dir.join("tokenizer.json")).unwrap();
        let ids = tok.encode_with_specials(&chat_render(None, PROMPT)).unwrap();
        assert!(ids.len() >= 48, "the prompt has {} tokens", ids.len());
        ids[..48].to_vec()
    }

    /// First `(row, col)` where the packed codes differ from the `i8` codes, or a scale/sign/shape mismatch as row
    /// `usize::MAX`.
    fn first_code_mismatch(a: &TernaryProj, p: &PackedTernary) -> Option<(usize, usize)> {
        if (a.rows, a.cols) != (p.rows, p.cols) || a.scales != p.scales || a.signs != p.signs {
            return Some((usize::MAX, 0));
        }
        let mut row = vec![0i8; p.cols];
        for j in 0..p.rows {
            p.row_codes(j, &mut row);
            if let Some(c) = (0..p.cols).find(|&c| row[c] != a.codes[j * a.cols + c]) {
                return Some((j, c));
            }
        }
        None
    }

    #[test]
    #[ignore = "reads the pack's model.safetensors: run on the box with --ignored"]
    fn packed_ternary_codes_match_i8_codes_on_layer0() {
        let d = dir();
        let sh = SafetensorsShard::open(&d.join("model.safetensors")).unwrap();
        let a = Layer0::load_layer(&sh, 0).unwrap();
        let p = Layer0::<PackedTernary>::load_layer_as(&sh, 0).unwrap();
        // the refactored `Layer0::load` (layer0_real.safetensors) reads the same layer 0
        let old = Layer0::load(&d).unwrap();
        for (name, x, y, o) in [
            ("qkv", &a.qkv, &p.qkv, &old.qkv),
            ("z", &a.z, &p.z, &old.z),
            ("out", &a.out, &p.out, &old.out),
            ("gate", &a.gate, &p.gate, &old.gate),
            ("up", &a.up, &p.up, &old.up),
            ("down", &a.down, &p.down, &old.down),
        ] {
            assert_eq!(first_code_mismatch(x, y), None, "{name}: packed codes differ from the i8 codes");
            assert!(x.codes == o.codes && x.scales == o.scales && x.signs == o.signs, "{name}: model.safetensors layer 0 differs from layer0_real");
        }
        assert!(a.ln_in == old.ln_in && a.conv == old.conv && a.a.w == old.a.w && a.norm_w == old.norm_w && a.dt_bias == old.dt_bias);
        // the comparison sees a one-code change
        let mut bad = PackedTernary { words: p.z.words.clone(), scales: p.z.scales.clone(), signs: p.z.signs.clone(), rows: p.z.rows, cols: p.z.cols };
        bad.words[7 * bad.cols / 16 + 3] ^= 1 << 10;
        assert_eq!(first_code_mismatch(&a.z, &bad), Some((7, 3 * 16 + 5)));
        // and the packed apply is the i8 apply, bit for bit
        let t = 3;
        let x: Vec<f32> = (0..t * D).map(|i| ((i * 2654435761usize) % 1000) as f32 / 500.0 - 1.0).collect();
        assert_eq!(Proj::apply_rotated(&p.qkv, &x, t), a.qkv.apply_rotated(&x, t));
        let xi: Vec<f32> = (0..t * I).map(|i| ((i * 40503usize) % 997) as f32 / 498.5 - 1.0).collect();
        assert_eq!(Proj::apply_rotated(&p.down, &xi, t), a.down.apply_rotated(&xi, t));
    }

    #[test]
    #[ignore = "reads the pack's model.safetensors: run on the box with --ignored"]
    fn full_forward_layer0_equals_reference_forward_and_chunks_equal_one_pass() {
        let d = dir();
        let ids = prompt48(&d);
        let t = ids.len();
        // layers 0..4: three Gated-DeltaNet layers and the first full-attention layer
        let m = FullModel::<PackedTernary>::load_as(&d, 4).unwrap();
        let x0 = m.embed(&ids).unwrap();
        assert_eq!(x0, embed_rows(&d, &ids).unwrap(), "embedding rows from model.safetensors differ from embed_tokens.safetensors");
        let full = full_forward(&m, &x0, t);
        let r = reference_forward(&Layer0::load(&d).unwrap(), &x0, t);
        let diff = full.residuals[0].iter().zip(&r.y).map(|(a, b)| (a - b).abs()).fold(0f32, f32::max);
        println!("layer 0: max |full_forward - reference_forward| = {diff:e}");
        assert_eq!(full.residuals[0], r.y, "layer 0 of full_forward differs from reference_forward");
        // the same tokens in three chunks (40, 7, 1) through the cache give the same rows at every layer
        let mut c = Cache::new(&m);
        let mut rows: Vec<Vec<f32>> = vec![Vec::new(); 4];
        for (s, e) in [(0, 40), (40, 47), (47, 48)] {
            let o = forward_chunk(&m, &mut c, &x0[s * D..e * D], e - s, e - s, true, None);
            for (acc, y) in rows.iter_mut().zip(o.residuals) {
                acc.extend(y);
            }
        }
        for i in 0..4 {
            let diff = rows[i].iter().zip(&full.residuals[i]).map(|(a, b)| (a - b).abs()).fold(0f32, f32::max);
            println!("layer {i}: chunked vs one pass max |diff| = {diff:e}");
            assert_eq!(rows[i], full.residuals[i], "layer {i}: chunked forward differs from one pass");
        }
    }

    fn calib_of(sites: &[(&str, f64, f64)]) -> Calib {
        let mut s = Sites::default();
        for &(k, lo, hi) in sites {
            s.note(k, [lo, hi]);
        }
        Calib { commit: String::new(), texts: Vec::new(), layers: vec![LayerCalib { layer: 0, kind: "gdn".into(), sites: s }], fin: Sites::default() }
    }

    #[test]
    fn calib_outside_rejects_ranges_past_the_margin_and_round_trips() {
        let public = calib_of(&[("x_ss", 0.5, 3.0), ("gate", -10.0, 8.0)]);
        assert!(public.outside(&calib_of(&[("x_ss", 0.3, 6.0), ("gate", -20.0, 1.0)]), 2.0).is_empty());
        let names = |o: Vec<(Option<usize>, String, String)>| o.into_iter().map(|(_, s, _)| s).collect::<Vec<_>>();
        assert_eq!(names(public.outside(&calib_of(&[("x_ss", 0.5, 6.1)]), 2.0)), ["x_ss"]);
        assert_eq!(names(public.outside(&calib_of(&[("x_ss", 0.2, 1.0)]), 2.0)), ["x_ss"]);
        assert_eq!(names(public.outside(&calib_of(&[("gate", -20.5, 0.0)]), 2.0)), ["gate"]);
        assert_eq!(names(public.outside(&calib_of(&[("up", 0.0, 1.0)]), 2.0)), ["up"]);
        assert_eq!(Calib::from_json(&public.to_json()).unwrap(), public);
    }

    /// The baseline's greedy ids: `greedy.ids` (schema bonsai27b-plaintext-baseline/v1), else the first `greedy_ids`.
    fn find_greedy_ids(j: &Json) -> Option<Vec<u32>> {
        if let Some(a) = j.get("greedy").and_then(|g| g.get("ids")).and_then(Json::as_arr) {
            return a.iter().map(|v| v.as_u64().map(|x| x as u32)).collect();
        }
        find_greedy_ids_key(j)
    }

    fn find_greedy_ids_key(j: &Json) -> Option<Vec<u32>> {
        if let Some(a) = j.get("greedy_ids").and_then(Json::as_arr) {
            return a.iter().map(|v| v.as_u64().map(|x| x as u32)).collect();
        }
        match j {
            Json::Obj(kv) => kv.iter().find_map(|(_, v)| find_greedy_ids_key(v)),
            Json::Arr(a) => a.iter().find_map(find_greedy_ids_key),
            _ => None,
        }
    }

    /// The whole model: greedy continuation of the 48-token prompt (checked against a one-pass prefill and, when present,
    /// the plaintext baseline), then calibration on `CALIB` and [`PUBLIC_CALIB_TEXTS`] (written as JSON) and, as a check only, the prompt
    /// with its continuation against the public ranges at margin 2.
    #[test]
    #[ignore = "the whole 64-layer model: run on the box with --ignored (env BONSAI27B_COMMIT, optional BONSAI27B_CALIB_OUT, BONSAI27B_NEW)"]
    fn full_model_greedy_and_calibration() {
        let d = dir();
        let commit = std::env::var("BONSAI27B_COMMIT").expect("BONSAI27B_COMMIT: the commit this run is built from");
        let n_new: usize = std::env::var("BONSAI27B_NEW").ok().map(|s| s.parse().unwrap()).unwrap_or(32);
        let tok = hfhss_benches::qwen35_bridge::QwenBpeTokenizer::from_file(&d.join("tokenizer.json")).unwrap();
        let tl = std::time::Instant::now();
        let m = FullModel::load(&d).unwrap();
        let load_s = tl.elapsed().as_secs_f64();
        println!("loaded {} layers in {load_s:.1} s, packed projections {:.2} GB, threads {}", m.layers.len(), m.packed_bytes() as f64 / 1e9, dark_3pc_core::par::num_threads());
        if let Block::Attn(a, _) = &m.layers[3] {
            let mean = |v: &[f32]| v.iter().map(|&x| x as f64).sum::<f64>() / v.len() as f64;
            println!("layer 3 q_norm mean {:.4}, k_norm mean {:.4} (MLX 1 + w: near 1)", mean(&a.q_norm), mean(&a.k_norm));
        }
        let prompt = prompt48(&d);
        let g = greedy_with(&m, &prompt, n_new).unwrap();
        let text: String = g.ids.iter().map(|&i| tok.token_text(i)).collect();
        let dec_mean = g.decode_s.iter().sum::<f64>() / g.decode_s.len().max(1) as f64;
        println!("prefill {} tokens: {:.2} s; decode {:.3} s/token over {} tokens", prompt.len(), g.prefill_s, dec_mean, g.decode_s.len());
        println!("greedy ids: {:?}", g.ids);
        println!("greedy margins: {:?}", g.margins.iter().map(|m| (m * 1000.0).round() / 1000.0).collect::<Vec<_>>());
        println!("greedy text: {text:?}");
        // the cached decode agrees with one pass over prompt + continuation
        let mut seq = prompt.clone();
        seq.extend_from_slice(&g.ids[..n_new - 1]);
        let tp = std::time::Instant::now();
        let mut c = Cache::new(&m);
        let o = forward_chunk(&m, &mut c, &m.embed(&seq).unwrap(), seq.len(), prompt.len() - 1, false, None);
        let onepass_s = tp.elapsed().as_secs_f64();
        let one: Vec<u32> = o.logits.chunks_exact(VOCAB).map(|l| argmax_margin(l).0).collect();
        assert_eq!(one, g.ids, "one-pass argmaxes differ from the cached greedy decode");
        // the plaintext baseline (lane rns-baseline), when present: equal ids up to the first near-tie
        let base_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../validation/results/bonsai27b_plaintext_baseline.json");
        let mut baseline = String::from("null");
        if let Ok(s) = std::fs::read_to_string(&base_path) {
            let b = find_greedy_ids(&Json::parse(s.as_bytes()).unwrap()).expect("baseline file has no greedy_ids");
            let agree = g.ids.iter().zip(&b).take_while(|(x, y)| x == y).count();
            println!("baseline greedy ids agree on the first {agree} of {} tokens", g.ids.len().min(b.len()));
            if agree < g.ids.len().min(b.len()) {
                assert!(g.margins[agree] < 0.1, "first disagreement with the baseline at token {agree}, where our top-1 margin is {} (not a near-tie)", g.margins[agree]);
            }
            baseline = format!("{{\"agree_prefix\": {agree}, \"compared\": {}}}", g.ids.len().min(b.len()));
        } else {
            println!("no plaintext baseline at validation/results/bonsai27b_plaintext_baseline.json yet");
        }
        // calibration on public texts only (the custodians' tables are public; the client's prompt is not)
        let mut pub_ids = vec![tok.encode_with_specials(&chat_render(None, CALIB)).unwrap()];
        for (_, text) in PUBLIC_CALIB_TEXTS {
            pub_ids.push(tok.encode_with_specials(&chat_render(None, text)).unwrap());
        }
        let tc = std::time::Instant::now();
        let mut cal = calibrate(&m, &pub_ids).unwrap();
        let calib_s = tc.elapsed().as_secs_f64();
        cal.commit = commit.clone();
        cal.texts[0].0 = "CALIB (chat template)".into();
        for (i, (name, _)) in PUBLIC_CALIB_TEXTS.iter().enumerate() {
            cal.texts[i + 1].0 = format!("{name} (chat template)");
        }
        // check only, not part of the sizing: the prompt and its continuation against the public ranges at margin 2
        let mut full_seq = prompt.clone();
        full_seq.extend_from_slice(&g.ids);
        let private = calibrate(&m, &[full_seq]).unwrap();
        let outside = cal.outside(&private, 2.0);
        println!("prompt + continuation: {} (layer, site) ranges outside 2x the public calibration", outside.len());
        for (l, site, why) in &outside {
            println!("  layer {l:?} {site}: {why}");
        }
        let check_json = format!(
            "{{\"text\": \"PROMPT first 48 tokens + {n_new} greedy tokens\", \"margin\": 2, \"outside\": [{}]}}",
            outside.iter().map(|(l, s, w)| format!("{{\"layer\": {}, \"site\": \"{s}\", \"why\": \"{}\"}}", l.map_or("null".to_string(), |x| x.to_string()), esc(w))).collect::<Vec<_>>().join(", ")
        );
        let back = Calib::from_json(&cal.to_json()).unwrap();
        assert_eq!(back.layers.len(), cal.layers.len());
        assert_eq!(back.to_json(), cal.to_json(), "Calib JSON does not round-trip");
        let ex = cal.exceedances();
        println!("{} exceedances of layer-0 windows / truncation bounds:", ex.len());
        for e in &ex {
            println!("  layer {:2} {:4} {:8} observed {:>12.4} limit {:>10.4}  ({})", e.layer, e.kind, e.site, e.observed, e.limit, e.why);
        }
        let ids_s = |v: &[u32]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ");
        let out = format!(
            "{{\n\"model\": \"Ternary-Bonsai-2.5-27B (64 layers, MLX pack, packed ternary projections)\",\n\"commit\": \"{commit}\",\n\"greedy\": {{\"prompt_ids\": [{}], \"ids\": [{}], \"text\": \"{}\", \"margins\": [{}], \"one_pass_agrees\": true, \"baseline\": {baseline}}},\n\"timing_s\": {{\"load\": {load_s:.2}, \"prefill_48\": {:.3}, \"decode_per_token_mean\": {dec_mean:.4}, \"one_pass_{}_tokens_with_{}_logit_rows\": {onepass_s:.3}, \"calibration\": {calib_s:.2}, \"threads\": {}}},\n\"private_check\": {check_json},\n\"calibration\": {}\n}}\n",
            ids_s(&prompt),
            ids_s(&g.ids),
            esc(&text),
            g.margins.iter().map(|m| format!("{m:.4}")).collect::<Vec<_>>().join(", "),
            g.prefill_s,
            seq.len(),
            n_new,
            dark_3pc_core::par::num_threads(),
            cal.to_json()
        );
        assert_eq!(Calib::from_json(&out).unwrap(), back);
        let path = std::env::var("BONSAI27B_CALIB_OUT").map(PathBuf::from).unwrap_or_else(|_| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../validation/results/bonsai27b_full_model_calibration.json"));
        std::fs::write(&path, out).unwrap();
        println!("wrote {}", path.display());
    }
}
