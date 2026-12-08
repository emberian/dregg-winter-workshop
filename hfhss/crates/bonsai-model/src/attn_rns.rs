//! The full-attention mixer of Ternary Bonsai 2.5 27B (layers `i % 4 == 3`) on the two-plane path (`ZmExt2 = F_p61 x F_m61`,
//! [`super::mpc::ring`]): input RMSNorm, the `q_proj` / `k_proj` / `v_proj` projections, per-head `q_norm` / `k_norm`,
//! partial RoPE, causal GQA softmax attention against a secret KV cache, the sigmoid output gate, `o_proj` and the
//! residual add. Interface: [`AttnLayer`], [`KvCache2`], [`run_attn_mixer_rns`].
//!
//! ## The model (mlx-lm `Qwen3NextAttention`, which `qwen3_5` uses for its full-attention layers)
//! Per token, `xn = RMSNorm(x) * ln_in` (the pack stores `1 + w`, as for every norm of this MLX conversion), then
//! `q_proj(xn)` (12,288 rows) read per head as `[q_h (256) | gate_h (256)]` (`reshape(.., 24, 512)` then `split(2)`),
//! `k = k_proj(xn)`, `v = v_proj(xn)` (1,024 rows each, 4 KV heads of 256). Each `q_h`, `k_g` is RMS-normalized over
//! its 256 entries and multiplied by `q_norm` / `k_norm`; RoPE (`traditional = False`, `dims = 64` from
//! `partial_rotary_factor = 0.25`, base `1e7`; the `mrope_section` reduces to plain RoPE for text, all three position
//! ids being equal) rotates the pairs `(i, i + 32)`, `i < 32`, by `pos * 1e7^(-2i / 64)` and leaves dimensions
//! `64..256` alone. Query head `h` reads KV head `h / 6`; scores `q.k / 16`, causal, softmax; `o_h = sum_j w_j v_j`;
//! `o * sigmoid(gate)` (the 6,144-wide concatenation of the heads); `o_proj`; `h1 = x + attn`. [`attn_reference`] is
//! that formula in `f64`; [`attn_core_hf`] (test) transcribes the mlx code path literally and the two agree on random
//! inputs (`attn_rns_reference_matches_hf_formula`).
//!
//! ## Fixed point (fraction bits) and the gates
//! | value | scale | how |
//! |---|---|---|
//! | `x0` | `2^24` | input |
//! | `xs` | `2^fxn` | `trunc_rns`; `square`, row sums: `\|x\|^2 + D eps` at `2^(2 fxn)` (`fxn` the largest scale whose sum fits 58 bits over the window) |
//! | `y_in` | `2^fy` | [`rsqrt_wide_r`] (spline seed + Newton steps) |
//! | `xn` | `2^16` | `mul_rows(xs, y_in)` (`\|x y\| <= 1`), `ln_in sqrt(D)` at `2^8` (local), `trunc_rns` |
//! | `q`, `gate`, `k`, `v` | `2^37` | rotation and ternary GEMM on the packed codes (local, as `layer_rns`) |
//! | `q16`, `k16`, `v16` | `2^16` | one `trunc_rns` by 21 |
//! | `y_qk` | `2^fy` | `square`, row sums over 256 (`+ 256 eps`), [`rsqrt_wide_r`] |
//! | `qn`, `kn` | `2^16` | `mul_rows(q16, y_qk)` (`\|q_i y\| <= 1`), RoPE with `16 * norm weight` folded into its public coefficients at `2^fc` (local), `trunc_rns` |
//! | `z = q.k` | `2^32`, i.e. the score `s = z / 16` at `2^36` | `matmul_pair` against the cache |
//! | `m` (row max) | `2^36` | tournament of `max(a, b) = b + relu(a - b)`, relu by `spline_to_v2` to `2^20` (scaled by `2^16` locally) |
//! | `e = exp(s - m)` | `2^20` | `spline_to_v2` of `exp(u)`, `u = (s - m) / 2^j`, then `j` squarings (`j = 0` on layer 3) |
//! | `S = sum_j e_j` | `2^20` | local |
//! | `r = 1 / S` | `2^34` | [`RecipSite`]: seed spline, Newton steps `r (2 - S r)` |
//! | `o' = E V` | `2^36` -> `2^16` | `matmul_pair` of the unnormalized weights and the cached values, `trunc_rns` |
//! | `g' = sigmoid(gate) r` | `2^32` | `spline_to_v2` (`2^20`), `mul_rows` with `r`, `trunc_rns` |
//! | `o = o' g'` | `2^48` -> `2^20` | product, `trunc_rns` |
//! | `attn` | `2^41` -> `2^24` | rotation and `o_proj` GEMM, `trunc_rns` by 17 |
//!
//! `g'` and `o'` are kept apart from `r` and `S` at these scales because a long row has a small `r` and a large `o'`:
//! the earlier form (`r` at `2^24` as the square of an `rsqrt`) lost relative precision as `2^-23 / r`.
//!
//! ## Softmax: a secret row maximum
//! The exponent needs a shift `m` with `s_j - m` inside the exp table's window for every key and the largest term not
//! underflowing. A public shift (the max-free softmax of `dark_attention_3proc`, `c = B` from the score bound) gives
//! `e^(max_j s_j - B)` for the largest term. On layer 3 `B = 41.9` and the row maxima of the prompt lie in
//! `[1.9, 19.5]` (`attn_rns_calibration`), so the largest term of a row would be as small as `e^-40`: every weight of
//! such a row underflows. The shift here is a secret approximate row maximum: a tournament over the row's scores, each
//! node `max(a, b) = b + relu(a - b)` with `relu` read from a `spline_v2` table, all nodes of a tree level in one call
//! (`ceil(log2 n)` levels for an `n`-key row). Softmax is exactly invariant under the shift, so the tournament's error
//! reaches the weights only through the window it moves (the exp error `eps_e` below is bounded over the whole window). Each node errs by at most `eps_relu` (the table's
//! interpolation error around the kink plus the output truncation's two units), so `|m - max_j s_j| <= L eps_relu`
//! with `L = ceil(log2 max_ctx)`; [`AttnPlan::new`] asserts `L eps_relu <= 1` (`0.081` on layer 3).
//!
//! ## Windows
//! A corrupt custodian cannot move an authenticated value without failing a MAC check, so a window that holds for every
//! honest value needs no range check. Two kinds:
//! - Public bounds. Scores: `qn_h = RoPE(16 y q_h * w_q)`, and after at least one Newton step
//!   `y <= 1 / sqrt(|q_h|^2 + 256 eps)` (the step `y (3 - w y^2) / 2` is at most `w^-1/2` for every `y >= 0`) as long as
//!   the seed is below `sqrt(3 / w)`, which holds inside the site's window; so `|qn_h|_2 <= 16 max|w_q| (1 + rho)`
//!   (RoPE is a rotation; `rho` covers its coefficients' rounding and the truncations), likewise `kn`, and
//!   `|s| <= B = 16 max|w_q| max|w_k| (1 + rho)^2` ([`AttnPlan::score_bound`]; `lean/Hfhss/MaxFreeSoftmax.lean`,
//!   `score_in_table`, is this bound for the fixed-point integers). From it: the relu input `a - b` (two scores or
//!   running maxima, each within `(L - 1) eps_relu` of its subset's maximum) lies in `[-(2 B + 2 L eps_relu), 2 B + 2 L eps_relu]`,
//!   inside `[-2^kw, 2^kw - h)`; the exp input
//!   `s - m` in `[-(2 B + L eps_relu), L eps_relu]`, inside `[2 - 2^ke, 2)` (scaled by `2^-j`); `S` at least the largest
//!   term `e^(max - m) >= e^(-L eps_relu) > 1/4` and at most `max_ctx e^(L eps_relu)`, inside the reciprocal's table.
//! - Calibrated ([`AttnCalib`], measured by `attn_rns_calibration` and widened, then the plan's margins): `|x0|^2` (the
//!   residual stream has no public bound), `|q_h|^2` (the public bound `|W_h|_F^2 |xn|^2`, `5.6e6` on layer 3, would put
//!   the typical head six orders of magnitude under the table's resolution) and `|gate|` (the public bound
//!   `max_j |W_j|_2 sqrt(D) max|ln_in|` is `321` on layer 3, measured `9.3`; a sigmoid table that wide errs by about
//!   `6e-4`). These are calibration preconditions as every activation table of `layer_rns` ("nothing in the gate
//!   enforces the window"): outside them `spline_v2` reads a wrapped bucket, without an abort, and the output is wrong
//!   but authenticated: a soundness condition on the inputs, chosen over a range check that would abort on honest data
//!   past the calibration (an abort that depends on the data). The truncations' declared `vb` are privacy accounting
//!   only (`trunc_rns` is exact for any `|x| < M / 2 - 3 2^119`); `x0`, `xn`, `q`, `k`, `v` and `attn` are declared
//!   below `2^7`, `2^7`, `2^8`, `2^8`, `2^8`, `2^7` from the same calibration (measured `56.5`, `88.4`, `15.7`, `15.7`,
//!   `4.8`, `10.3`).
//!
//! The Newton counts of the sites come from an exact-arithmetic simulation (relative `2^-21`); the fixed-point
//! iteration settles within its truncation units of that (about `2^-15` relative at the smallest calibrated `y'`), which
//! the `1e-4` in `rho` covers for the score bound; the relu and exp windows have further slack (`2^7` against
//! `2 B + 2 = 85.8` on layer 3).
//!
//! ## Error of the attention weights
//! With `e_j = e^(s_j - m)`, `w_j = e_j / S`, the computed `e^_j` (`|e^_j - e_j| <= eps_e`: table interpolation and
//! truncations, amplified by the squarings), `S^ = sum_j e^_j` (exact, local) and `r` with `|r S^ - U| <= rho`
//! (`U = 2^54`; Newton residual plus truncations), the weights the output uses are `e^_j r / U`, and
//! `sum_j |e^_j r / U - w_j| <= rho / U + 2 n eps_e / S^` (`lean/Hfhss/RnsAttention.lean`, `softmax_weight_l1`), with
//! `S^ >= e^(-L eps_relu) - n eps_e`. [`AttnPlan::weight_l1_bound`] evaluates it, and the layer-3 test checks the
//! measured weights of every row against it.
//!
//! ## Cache and matrix products
//! [`KvCache2`] keeps `kn` (after norm and RoPE) and `v16` per KV head, authenticated in both planes and pair-held by
//! the evaluators of the fixed dealer [`DA`] (the dealer holds zeros), so a decode step hands over only the new
//! token's rows. `QK^T` is one batched product per KV head (`6t x 256` by `256 x Tc`), `E V` one per KV head
//! (`6t x Tc` by `Tc x 256`), the non-causal entries of `E` authenticated zeros. Two ways to hold the cache ([`KvMode`]):
//! - `Masked` (default): a row is masked once, when appended (`F = Y - B` opened between the evaluators, `B` kept as
//! pair-held shares with MAC shares and as the PCG's replicated components); a product draws fresh masks only for its
//! left operand (`6t x 256` for `QK^T`, `6t x Tc` for `E V`) and takes the products `A B` from the PCG against the stored
//! components ([`Party::mask_append_a`], [`Party::matmul_masked_a`]; same MAC checks, same sacrifice). Per step nothing
//! grows with `Tc x 256`: the correlated material is sized by the product's own output (`QK^T`) or left operand (`E V`).
//! - `Legacy`: the cache is re-masked afresh by [`Party::matmul_pair_r`] in every call (`O(Tc 256)` bytes per step).
//! `BONSAI_KV_LEGACY=1` selects `Legacy` for [`KvCache2::new`]. Every abort is the abort of a gate whose checks are
//! data-independent (MAC checks, sacrifices, the spline's checks); the mixer adds no comparison or range check of its own.

use crate::backend::{LocalShareMatmul, ProjectionBackend};
use crate::config::{BonsaiConfig, ProjDescriptor, ProjKind};
use crate::hadamard::{signed_fwht_f32, GROUP};
use crate::layer::{RsqrtSite, FX};
use crate::layer_rns::{rsqrt_wide_r, ProjR};
use crate::model::{f32s, sigmoid, PackedTernary};
use dark_3pc_core::mpc::ring::linear::{self, Codes};
use dark_3pc_core::mpc::ring::{Arith, AuthRing, Aw, Fm61, Fp61, Plane, ZmExt2};
use dark_3pc_core::mpc::ringmpc::MaskedOperand;
use dark_3pc_core::mpc::rnsgates::Au2Ext;
use dark_3pc_core::mpc::*;
use dark_nonlin::vec_spline3pc::VecSplineTable;
use hfhss_benches::qwen35_bridge::SafetensorsShard;

/// Query heads.
pub const NH: usize = 24;
/// KV heads.
pub const NKV: usize = 4;
/// Query heads per KV head.
pub const GQA: usize = NH / NKV;
/// Head dimension.
pub const AHD: usize = 256;
/// `q_proj` rows: per head the query and the output gate.
pub const QG: usize = 2 * NH * AHD;
/// `k_proj`, `v_proj` rows.
pub const KVD: usize = NKV * AHD;
/// `o_proj` columns.
pub const OD: usize = NH * AHD;
/// Rotary dimensions (`partial_rotary_factor * head_dim`).
pub const ROT: usize = 64;
/// RoPE base.
pub const THETA: f64 = 1e7;
/// The dealer whose evaluators hold the cache and run the attention products.
pub const DA: usize = 0;
/// Scale of the q / k / v after their first truncation, and of `qn`, `kn`.
const FQK: u32 = 16;
/// Scale of the exp outputs `e`, of `S` and of the truncated `E V`.
const FE: u32 = 20;
/// Scale of the gated output `o` and of the `sigmoid` output.
const FO: u32 = 20;

type W = Aw<ZmExt2>;

/// Integer `round(v 2^frac)`.
fn qi(v: f64, frac: u32) -> i128 {
    (v * (2f64).powi(frac as i32)).round() as i128
}

fn ceil_log2(v: f64) -> u32 {
    assert!(v > 0.0);
    v.log2().ceil().max(0.0) as u32
}

/// `language_model.model.layers.{layer}.{name}` of the full MLX checkpoint.
fn tname(layer: usize, name: &str) -> String {
    format!("language_model.model.layers.{layer}.{name}")
}

fn load_proj(sh: &SafetensorsShard, layer: usize, name: &str, rows: usize, cols: usize) -> Result<PackedTernary, String> {
    PackedTernary::load_named(sh, &tname(layer, name), rows, cols)
}

fn load_f32(sh: &SafetensorsShard, layer: usize, name: &str, n: usize) -> Result<Vec<f32>, String> {
    let v = f32s(&sh.read_raw(&tname(layer, name))?);
    if v.len() != n {
        return Err(format!("{name}: {} values, expected {n}", v.len()));
    }
    Ok(v)
}

/// Public weights of one full-attention layer's mixer (27B, 2B, MTP `blk.64`, or synthetic), with its fixed-point plan.
pub struct AttnLayer {
    pub cfg: BonsaiConfig,
    pub layer: usize,
    pub ln_in: Vec<f32>,
    pub q_norm: Vec<f32>,
    pub k_norm: Vec<f32>,
    pub q: ProjR,
    pub k: ProjR,
    pub v: ProjR,
    pub o: ProjR,
    pub q_scales: Vec<f32>,
    pub k_scales: Vec<f32>,
    pub v_scales: Vec<f32>,
    pub o_scales: Vec<f32>,
    pub plan: AttnPlan,
}

fn packed_to_proj_r(p: PackedTernary, scale_adj: f64) -> (ProjR, Vec<f32>) {
    let q: Vec<i128> = p.scales.iter().map(|&s| qi(s as f64 * scale_adj, 16)).collect();
    let scales = p.scales;
    let pr = ProjR { n: p.rows, k: p.cols, codes: Codes::Packed(p.words), q, signs: p.signs };
    (pr, scales)
}

fn apply_proj_r_f32(proj: &ProjR, scales: &[f32], x: &[f32], t: usize, hadamard_block: usize) -> Vec<f32> {
    let (n, k) = (proj.n, proj.k);
    let g = k / GROUP;
    let mut xr = x.to_vec();
    for r in 0..t {
        signed_fwht_f32(&mut xr[r * k..(r + 1) * k], &proj.signs, hadamard_block);
    }
    let mut out = vec![0f32; t * n];
    let mut cr = vec![0i8; k];
    for j in 0..n {
        match &proj.codes {
            Codes::I8(c) => cr.copy_from_slice(&c[j * k..(j + 1) * k]),
            Codes::Packed(words) => {
                let wpr = k / 16;
                for (w, &word) in words[j * wpr..(j + 1) * wpr].iter().enumerate() {
                    for lane in 0..16 {
                        cr[16 * w + lane] = ((word >> (2 * lane)) & 3) as i8 - 1;
                    }
                }
            }
        }
        let sr = &scales[j * g..(j + 1) * g];
        for r in 0..t {
            let xrow = &xr[r * k..(r + 1) * k];
            let mut acc = 0f64;
            for gi in 0..g {
                let mut s = 0f32;
                for c in gi * GROUP..(gi + 1) * GROUP {
                    s += cr[c] as f32 * xrow[c];
                }
                acc += s as f64 * sr[gi] as f64;
            }
            out[r * n + j] = acc as f32;
        }
    }
    out
}

impl AttnLayer {
    /// The layer's `self_attn` and `input_layernorm` tensors from the full 27B checkpoint (`model.safetensors`), with
    /// the plan for contexts of at most `max_ctx` tokens.
    pub fn load(sh: &SafetensorsShard, layer: usize) -> Result<Self, String> {
        Self::load_with(sh, layer, DEFAULT_MAX_CTX, AttnCalib::default())
    }

    pub fn load_with(sh: &SafetensorsShard, layer: usize, max_ctx: usize, cal: AttnCalib) -> Result<Self, String> {
        Self::load_with_cfg(&BonsaiConfig::bonsai_27b(), sh, layer, max_ctx, cal)
    }

    /// Config-driven loader supporting 27B, 2B, or MTP `blk.64` checkpoints.
    pub fn load_with_cfg(cfg: &BonsaiConfig, sh: &SafetensorsShard, layer: usize, max_ctx: usize, cal: AttnCalib) -> Result<Self, String> {
        let is_mtp = cfg.mtp.as_ref().is_some_and(|m| m.layer_index == layer);
        if !is_mtp && !cfg.is_full_attention(layer) {
            return Err(format!("layer {layer} is a linear-attention layer"));
        }
        let ln_in = load_f32(sh, layer, "input_layernorm.weight", cfg.hidden_size)?;
        let q_norm = load_f32(sh, layer, "self_attn.q_norm.weight", cfg.head_dim)?;
        let k_norm = load_f32(sh, layer, "self_attn.k_norm.weight", cfg.head_dim)?;
        let q = load_proj(sh, layer, "self_attn.q_proj", cfg.attn_q_rows(), cfg.hidden_size)?;
        let k = load_proj(sh, layer, "self_attn.k_proj", cfg.attn_kv_dim(), cfg.hidden_size)?;
        let v = load_proj(sh, layer, "self_attn.v_proj", cfg.attn_kv_dim(), cfg.hidden_size)?;
        let o = load_proj(sh, layer, "self_attn.o_proj", cfg.hidden_size, cfg.attn_o_dim())?;
        Ok(Self::from_packed(cfg.clone(), layer, ln_in, q_norm, k_norm, q, k, v, o, max_ctx, cal))
    }

    /// Build from already-loaded or synthetic `PackedTernary` projections (zero cloning of packed words).
    #[allow(clippy::too_many_arguments)]
    pub fn from_packed(
        cfg: BonsaiConfig,
        layer: usize,
        ln_in: Vec<f32>,
        q_norm: Vec<f32>,
        k_norm: Vec<f32>,
        q: PackedTernary,
        k: PackedTernary,
        v: PackedTernary,
        o: PackedTernary,
        max_ctx: usize,
        cal: AttnCalib,
    ) -> Self {
        let plan = AttnPlan::new_cfg(&cfg, &ln_in, &q_norm, &k_norm, &q, &k, max_ctx, cal);
        let adj = cfg.hadamard_scale_adjust();
        let (q, q_scales) = packed_to_proj_r(q, adj);
        let (k, k_scales) = packed_to_proj_r(k, adj);
        let (v, v_scales) = packed_to_proj_r(v, adj);
        let (o, o_scales) = packed_to_proj_r(o, adj);
        Self { cfg, layer, ln_in, q_norm, k_norm, q, k, v, o, q_scales, k_scales, v_scales, o_scales, plan }
    }

    /// Rebuild `self.plan` with a specific [`SoftmaxShiftMode`] (e.g. for A/B round-count evaluation).
    pub fn with_shift_mode(mut self, mode: SoftmaxShiftMode) -> Self {
        self.plan = self.plan.with_shift_mode(mode);
        self
    }
}

// =====================================================================================================================
// f64 reference
// =====================================================================================================================

/// `inv_freq[i] = theta^(-2i / rot_dim)`.
fn inv_freq_cfg(i: usize, rot_dim: usize, theta: f64) -> f64 {
    theta.powf(-((2 * i) as f64) / rot_dim as f64)
}

/// Config-driven partial RoPE of one head vector at position `pos` (`traditional = False`: pairs `(i, i + rot_dim / 2)`).
pub fn rope_f64_cfg(x: &mut [f64], pos: usize, rot_dim: usize, theta: f64) {
    let half = rot_dim / 2;
    for i in 0..half {
        let a = pos as f64 * inv_freq_cfg(i, rot_dim, theta);
        let (c, s) = (a.cos(), a.sin());
        let (x1, x2) = (x[i], x[i + half]);
        x[i] = x1 * c - x2 * s;
        x[i + half] = x2 * c + x1 * s;
    }
}

/// Default 27B/2B (`rot_dim = 64`, `theta = 1e7`) RoPE helper.
pub fn rope_f64(x: &mut [f64], pos: usize) {
    rope_f64_cfg(x, pos, ROT, THETA);
}

fn rms_head(x: &[f64], w: &[f32], eps: f64) -> Vec<f64> {
    let inv = 1.0 / (x.iter().map(|v| v * v).sum::<f64>() / x.len() as f64 + eps).sqrt();
    x.iter().zip(w).map(|(&v, &g)| v * inv * g as f64).collect()
}

/// Every intermediate of the reference mixer over positions `0..t`. Scores and weights are listed per row `(r, h)`
/// (`r` the token, `h` the query head), keys `0..=r`.
pub struct AttnRef {
    pub t: usize,
    pub xn: Vec<f64>,
    /// After norm and RoPE, `t x NH x AHD`.
    pub q: Vec<f64>,
    /// After norm and RoPE, `t x NKV x AHD`.
    pub k: Vec<f64>,
    pub v: Vec<f64>,
    pub gate: Vec<f64>,
    /// Scores `q.k / 16`.
    pub s: Vec<f64>,
    /// Row maxima of `s`.
    pub smax: Vec<f64>,
    pub p: Vec<f64>,
    /// Row sums of `exp(s - smax)`.
    pub ssum: Vec<f64>,
    /// Attention output before the gate, `t x OD`.
    pub o: Vec<f64>,
    pub gated: Vec<f64>,
    pub attn: Vec<f64>,
    pub h1: Vec<f64>,
}

/// Config-driven full-attention GQA core in `f64` (softmax attention layers, every 4th block).
/// Unlike GDN linear attention (whose value heads are tiled over key heads as `h % linear_num_key_heads`),
/// full GQA softmax attention pairs query head `h` with grouped KV head `h / (nh / nkv)`.
#[allow(clippy::type_complexity)]
pub fn attn_core_f64_cfg(cfg: &BonsaiConfig, q_raw: &[f64], k_raw: &[f64], v: &[f64], qn: &[f32], kn: &[f32], t: usize) -> (Vec<f64>, Vec<f64>, Vec<f64>, Vec<f64>, Vec<f64>, Vec<f64>, Vec<f64>) {
    let (nh, nkv, ahd, rot, theta) = (cfg.num_attention_heads, cfg.num_key_value_heads, cfg.head_dim, cfg.rotary_dim, cfg.rope_theta);
    let gqa = nh / nkv;
    let kvd = nkv * ahd;
    let od = nh * ahd;
    let mut q = vec![0f64; t * nh * ahd];
    let mut k = vec![0f64; t * nkv * ahd];
    for r in 0..t {
        for h in 0..nh {
            let o = (r * nh + h) * ahd;
            let mut row = rms_head(&q_raw[o..o + ahd], qn, cfg.rms_norm_eps);
            rope_f64_cfg(&mut row, r, rot, theta);
            q[o..o + ahd].copy_from_slice(&row);
        }
        for g in 0..nkv {
            let o = (r * nkv + g) * ahd;
            let mut row = rms_head(&k_raw[o..o + ahd], kn, cfg.rms_norm_eps);
            rope_f64_cfg(&mut row, r, rot, theta);
            k[o..o + ahd].copy_from_slice(&row);
        }
    }
    let scale = 1.0 / (ahd as f64).sqrt();
    let (mut s, mut smax, mut p, mut ssum) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let mut o = vec![0f64; t * od];
    for r in 0..t {
        for h in 0..nh {
            let g = h / gqa;
            let qh = &q[(r * nh + h) * ahd..(r * nh + h + 1) * ahd];
            let sc: Vec<f64> = (0..=r).map(|j| qh.iter().zip(&k[(j * nkv + g) * ahd..(j * nkv + g + 1) * ahd]).map(|(a, b)| a * b).sum::<f64>() * scale).collect();
            let mx = sc.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
            let ex: Vec<f64> = sc.iter().map(|&x| (x - mx).exp()).collect();
            let sum: f64 = ex.iter().sum();
            for (j, &e) in ex.iter().enumerate() {
                let w = e / sum;
                for i in 0..ahd {
                    o[r * od + h * ahd + i] += w * v[j * kvd + g * ahd + i];
                }
                p.push(w);
            }
            s.extend(sc);
            smax.push(mx);
            ssum.push(sum);
        }
    }
    (q, k, s, smax, p, ssum, o)
}

/// The mixer's core after the projections, in `f64` (27B default geometry).
#[allow(clippy::type_complexity)]
pub fn attn_core_f64(q_raw: &[f64], k_raw: &[f64], v: &[f64], qn: &[f32], kn: &[f32], t: usize) -> (Vec<f64>, Vec<f64>, Vec<f64>, Vec<f64>, Vec<f64>, Vec<f64>, Vec<f64>) {
    attn_core_f64_cfg(&BonsaiConfig::bonsai_27b(), q_raw, k_raw, v, qn, kn, t)
}

/// The reference mixer on `x0` (`t x cfg.hidden_size`, real values) at positions `0..t`.
pub fn attn_reference(w: &AttnLayer, x0: &[f32], t: usize) -> AttnRef {
    let cfg = &w.cfg;
    let (d, nh, ahd, qg, od, hb) = (cfg.hidden_size, cfg.num_attention_heads, cfg.head_dim, cfg.attn_q_rows(), cfg.attn_o_dim(), cfg.hadamard_block);
    let xn = crate::model::rmsnorm(x0, &w.ln_in, d);
    let qg_v = apply_proj_r_f32(&w.q, &w.q_scales, &xn, t, hb);
    let kr = apply_proj_r_f32(&w.k, &w.k_scales, &xn, t, hb);
    let vr = apply_proj_r_f32(&w.v, &w.v_scales, &xn, t, hb);
    let mut q_raw = vec![0f64; t * nh * ahd];
    let mut gate = vec![0f64; t * od];
    for r in 0..t {
        for h in 0..nh {
            for i in 0..ahd {
                q_raw[(r * nh + h) * ahd + i] = qg_v[r * qg + h * 2 * ahd + i] as f64;
                gate[r * od + h * ahd + i] = qg_v[r * qg + h * 2 * ahd + ahd + i] as f64;
            }
        }
    }
    let k_raw: Vec<f64> = kr.iter().map(|&x| x as f64).collect();
    let v: Vec<f64> = vr.iter().map(|&x| x as f64).collect();
    let (q, k, s, smax, p, ssum, o) = attn_core_f64_cfg(cfg, &q_raw, &k_raw, &v, &w.q_norm, &w.k_norm, t);
    let gated: Vec<f64> = o.iter().zip(&gate).map(|(&a, &g)| a * sigmoid(g)).collect();
    let g32: Vec<f32> = gated.iter().map(|&x| x as f32).collect();
    let attn: Vec<f64> = apply_proj_r_f32(&w.o, &w.o_scales, &g32, t, hb).iter().map(|&x| x as f64).collect();
    let h1: Vec<f64> = x0.iter().zip(&attn).map(|(&a, &b)| a as f64 + b).collect();
    AttnRef { t, xn: xn.iter().map(|&x| x as f64).collect(), q, k, v, gate, s, smax, p, ssum, o, gated, attn, h1 }
}

// =====================================================================================================================
// Plan
// =====================================================================================================================

/// Default context bound of the plan (sets the reciprocal's window and the tournament depth).
pub const DEFAULT_MAX_CTX: usize = 4096;

/// Calibrated windows (real units) of the values with no usable public bound (module doc): `|x0|^2` of a token, `|q_h|^2`
/// and `|k_g|^2` of a head, `|gate|`. The plan covers `[lo / 16, 64 hi]` of the squared norms and `4 gate` of the gate.
#[derive(Clone, Copy, Debug)]
pub struct AttnCalib {
    pub x_ss: (f64, f64),
    pub qk_ss: (f64, f64),
    pub gate: f64,
}

impl Default for AttnCalib {
    /// Layer 3 on the 48-token prompt (`attn_rns_calibration`, at 855f794): `|x0|^2` in `[56.5, 3405.5]`, `|q_h|^2`,
    /// `|k_g|^2` in `[35.2, 760.1]`, `|gate| <= 9.26`; each widened by a factor of 2 to 4 before the plan's own margins.
    fn default() -> Self {
        Self { x_ss: (16.0, 8192.0), qk_ss: (8.0, 2048.0), gate: 16.0 }
    }
}

/// An `rsqrt` site for `w` at `2^fw` with `w in [w_lo, w_hi]`: a 4,096-bucket seed table of `max(w, W / 2^c)^-1/2`
/// on `[-W / 2^c, W - W / 2^c)`, `W` the power of two at or above `w_hi`, and as many Newton steps as the `f64`
/// simulation of the seed and the iteration ([`newton_steps`]) needs for a relative error below `2^-21` on the whole
/// range; the floor shift `c in 6..=12` is the one with the fewest steps among those whose every seed converges (a
/// lower floor reaches small `w` with a better seed, but reads the steep part of `w^-1/2` with fewer buckets). The
/// output at `2^fy`.
fn rsqrt_site(w_lo: f64, w_hi: f64, fw: u32, fy: u32) -> RsqrtSite {
    // The table reads [-floor, W - floor - h) (the top bucket's window excluded); floor <= W / 64, h = W / 4096.
    let wl = ceil_log2(w_hi / (1.0 - 1.0 / 64.0 - 1.0 / 4096.0));
    let wmax = (2f64).powi(wl as i32);
    let mut best: Option<(usize, VecSplineTable, f64)> = None;
    for c in 6..=12 {
        let floor = wmax / (2f64).powi(c);
        // The table's output at 2^46 must stay below 2^58: floor^-1/2 < 2^12.
        if floor < (2f64).powi(-24) {
            continue;
        }
        let table = VecSplineTable::from_fn(12, 10, 2, 46, -floor, wmax, move |w: f64| 1.0 / w.max(floor).sqrt());
        if let Some(n) = try_newton_steps(&table, w_lo, w_hi, (2f64).powi(-21)) {
            if best.as_ref().map_or(true, |b| n < b.0) {
                best = Some((n, table, floor));
            }
        }
    }
    let (newton, table, floor) = best.expect("no rsqrt seed table converges on the range");
    // The bound y <= w^-1/2 (module doc, windows) needs at least one step.
    assert!(newton >= 1, "rsqrt site with no Newton step");
    assert!(w_hi <= wmax - floor - wmax / 4096.0);
    let y_int_bits = ((1.0 / w_lo.min(floor).sqrt()).log2().ceil().max(0.0) as u32) + 1;
    let w_val_bits = fw + wl + 1;
    assert!(w_val_bits <= 58, "rsqrt site: w below 2^{wl} at 2^{fw} needs {w_val_bits} bits");
    assert!(2 * fy + 2 * y_int_bits + 1 <= 58, "rsqrt site: y below 2^{y_int_bits} at 2^{fy} overflows the Newton square");
    RsqrtSite { table, fw, w_val_bits, fy, y_int_bits, newton, fwn: fw.min(30) }
}

/// An `rsqrt` site centred on the calibrated range `[c_lo, c_hi]` of `w` (the window `[w_lo, w_hi]` around it): the site
/// reads `w' = w / 4^c` (the same integer at `2^(fw + 2c)`) with `c = round(log2(c_lo c_hi) / 4)`, so that `y' = w'^-1/2 =
/// 2^c y` is near 1 on calibrated inputs. [`rsqrt_wide_r`]'s Newton steps hold `y'^2` at `2^20`, which for `y' << 1`
/// keeps few bits (`y^2 = 3e-4` on `|x0|^2 = 3405` is 303 units, a 0.7% relative error in the fixed point the iteration
/// settles on). Returns the site (its `fy` the largest the Newton square allows, at most `total_cap - c`) and `c`; the
/// caller reads `y` at `2^(fy + c)`.
fn rsqrt_site_centered(w_lo: f64, w_hi: f64, c_lo: f64, c_hi: f64, fw: u32, total_cap: u32) -> (RsqrtSite, u32) {
    let c = ((c_lo * c_hi).log2() / 4.0).round().max(0.0) as u32;
    let k = (4f64).powi(c as i32);
    let probe = rsqrt_site(w_lo / k, w_hi / k, fw + 2 * c, 20);
    let fy = ((57 - 2 * probe.y_int_bits) / 2).min(total_cap - c);
    (RsqrtSite { fy, ..probe }, c)
}

/// Scale of the reciprocal `r = 1 / S`.
pub const FR: u32 = 34;

/// The reciprocal `1 / S` of a row sum `S` at `2^FE`, `S in [s_lo, s_hi]`: a 4,096-bucket seed table of
/// `1 / max(S, W / 2^c)` on `[-W / 2^c, W - W / 2^c)` (`c` the floor shift that needs the fewest steps), then Newton
/// steps `r <- r (2 - S r)` ([`recip_steps`]: relative error below `2^-21` on the whole range). `r` at `2^FR`.
pub struct RecipSite {
    pub table: VecSplineTable,
    pub s_val_bits: u32,
    pub newton: usize,
}

fn recip_site(s_lo: f64, s_hi: f64) -> RecipSite {
    // [-floor, W - floor - h) with floor <= W / 512, h = W / 4096.
    let wl = ceil_log2(s_hi / (1.0 - 1.0 / 512.0 - 1.0 / 4096.0));
    let wmax = (2f64).powi(wl as i32);
    let mut best: Option<(usize, VecSplineTable)> = None;
    for c in 9..=12 {
        let floor = wmax / (2f64).powi(c);
        let table = VecSplineTable::from_fn(12, 10, 2, 46, -floor, wmax, move |w: f64| 1.0 / w.max(floor));
        if let Some(n) = recip_steps(&table, s_lo, s_hi, (2f64).powi(-21)) {
            if best.as_ref().map_or(true, |b| n < b.0) {
                best = Some((n, table));
            }
        }
    }
    let (newton, table) = best.expect("no reciprocal seed table converges");
    let s_val_bits = FE + wl + 1;
    assert!(s_val_bits <= 58);
    RecipSite { table, s_val_bits, newton }
}

/// Newton steps `r <- r (2 - S r)` from the table's seeds until `|S r - 1| <= tol` on a geometric grid of
/// `[s_lo, s_hi]`; `None` if a seed is outside `(0, 2 / S)` (divergence).
pub fn recip_steps(table: &VecSplineTable, s_lo: f64, s_hi: f64, tol: f64) -> Option<usize> {
    let n = 4000;
    let mut worst = 0;
    for i in 0..=n {
        let s = s_lo * (s_hi / s_lo).powf(i as f64 / n as f64);
        let (a, b) = seed_at(table, s);
        for r0 in [a, b] {
            if !(r0 > 0.0 && r0 * s < 2.0) {
                return None;
            }
            let mut r = r0;
            let mut k = 0;
            while (s * r - 1.0).abs() > tol {
                r *= 2.0 - s * r;
                k += 1;
                if k >= 60 {
                    return None;
                }
            }
            worst = worst.max(k);
        }
    }
    Some(worst)
}

/// `1 / S` (module doc): seed spline to `2^FR`, then [`RecipSite::newton`] steps, each `S r` (`2^(FE + FR)`, in `(0, 2)`
/// while the seed is in the convergence region; declared below 4) truncated to `2^20`, `t = 2 - S r`, `r t`
/// (`2^(FR + 20)`, below `8` in real units since `S >= 1/4`; declared below 16) truncated back to `2^FR`.
fn recip(p: &mut Party, site: &RecipSite, s: &W) -> W {
    let mut r = spline_to(p, &site.table, s, FE, site.s_val_bits, FR, 3);
    for _ in 0..site.newton {
        let sr = p.mul_r(s, &r);
        let sr = tv(p, &sr, FE + FR + 2, FE + FR - 20);
        let t = p.add_const_r(&sr.neg(), ZmExt2::from_i128(2i128 << 20));
        let rt = p.mul_r(&r, &t);
        r = tv(p, &rt, FR + 20 + 4, 20);
    }
    r
}

/// The table's value at `w` (both adjacent-bucket readings of the two-sided window, the larger one: the iteration is
/// slowest from the furthest seed below and the overshoot is largest from the furthest above).
fn seed_at(table: &VecSplineTable, w: f64) -> (f64, f64) {
    let xr = ((w - table.x_min) / table.tick()).round() as i64;
    let f = 1i64 << table.frac_bits;
    let (b, low) = ((xr >> table.frac_bits) as usize, xr & (f - 1));
    let y0 = table.decode(table.eval_bucket_fp61(b, low));
    let y1 = table.decode(table.eval_bucket_fp61(b + 1, low - f));
    (y0.min(y1), y0.max(y1))
}

/// [`newton_steps`], `None` where a seed is outside `(0, sqrt(3 / w))` or 60 steps do not reach `tol`.
fn try_newton_steps(table: &VecSplineTable, w_lo: f64, w_hi: f64, tol: f64) -> Option<usize> {
    let n = 4000;
    let mut worst = 0;
    for i in 0..=n {
        let w = w_lo * (w_hi / w_lo).powf(i as f64 / n as f64);
        let (a, b) = seed_at(table, w);
        for y0 in [a, b] {
            if !(y0 > 0.0 && y0 * y0 * w < 3.0) {
                return None;
            }
            let mut y = y0;
            let mut k = 0;
            while ((y * w.sqrt()) - 1.0).abs() > tol {
                y = y * (3.0 - w * y * y) / 2.0;
                k += 1;
                if k >= 60 {
                    return None;
                }
            }
            worst = worst.max(k);
        }
    }
    Some(worst)
}

/// Newton steps `y <- y (3 - w y^2) / 2` from the table's seed until `|y sqrt(w) - 1| <= tol` for every `w` of a
/// geometric grid of `[w_lo, w_hi]` (and both seed readings); panics if a seed diverges.
pub fn newton_steps(table: &VecSplineTable, w_lo: f64, w_hi: f64, tol: f64) -> usize {
    try_newton_steps(table, w_lo, w_hi, tol).expect("an rsqrt seed diverges or does not converge in 60 steps")
}

/// Row-maximum shift strategy for softmax stabilization in [`run_attn_mixer_with_backend`].
///
/// Softmax is invariant under any row shift `m` satisfying `|m - max_j s_j| <= max_err <= 1`.
/// Wide-arity tournaments (`Radix4Tournament`, `Radix8Tournament`, `Radix16Tournament`) collapse 2, 3, or 4
/// binary comparison levels into a single batched degree-1 step spline evaluation (zero post-spline truncation)
/// followed by low-depth polynomial tournament selection over `ZmExt2` with `Ext2` active MACs and zero
/// data-dependent aborts, cutting sequential `attn_max` interactive rounds by `>= 2x`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum SoftmaxShiftMode {
    /// Original `ceil(log2 n)` binary tournament of `max(a, b) = b + relu(a - b)`.
    BinaryTournament,
    /// Wide-arity radix-4 tournament (`ceil(log4 n)` spline levels).
    Radix4Tournament,
    /// Wide-arity radix-8 tournament with radix-16 terminal collapse (`>= 2.2x` fewer rounds across `n = 6..8192`).
    #[default]
    Radix8Tournament,
    /// Wide-arity radix-16 tournament (`ceil(log16 n)` spline levels; `>= 2.5x` fewer rounds at `1k..8k` context).
    Radix16Tournament,
}

impl SoftmaxShiftMode {
    /// Select mode from `BONSAI_SOFTMAX_SHIFT` (`binary` | `radix4` | `radix8` | `radix16`), defaulting to [`Self::Radix8Tournament`].
    pub fn from_env() -> Self {
        match std::env::var("BONSAI_SOFTMAX_SHIFT").ok().as_deref() {
            Some("binary") => Self::BinaryTournament,
            Some("radix4") => Self::Radix4Tournament,
            Some("radix16") => Self::Radix16Tournament,
            _ => Self::Radix8Tournament,
        }
    }

    /// Number of sequential spline levels required for a row of length `n`.
    pub fn spline_levels(self, n: usize) -> usize {
        if n <= 1 {
            return 0;
        }
        let mut cur = n;
        let mut levels = 0;
        while cur > 1 {
            levels += 1;
            cur = match self {
                Self::BinaryTournament => cur.div_ceil(2),
                Self::Radix4Tournament => cur.div_ceil(4),
                Self::Radix8Tournament => {
                    if cur <= 16 {
                        1
                    } else {
                        cur.div_ceil(8)
                    }
                }
                Self::Radix16Tournament => cur.div_ceil(16),
            };
        }
        levels
    }

    /// Effective binary comparison depth accumulated along any root-to-leaf path for a row of length `n`.
    fn effective_binary_depth(self, n: usize) -> usize {
        if n <= 1 {
            return 0;
        }
        let mut cur = n;
        let mut depth = 0;
        while cur > 1 {
            let chunk = match self {
                Self::BinaryTournament => 2,
                Self::Radix4Tournament => cur.min(4),
                Self::Radix8Tournament => {
                    if cur <= 16 {
                        cur
                    } else {
                        8
                    }
                }
                Self::Radix16Tournament => cur.min(16),
            };
            depth += if chunk <= 2 {
                1
            } else if chunk <= 4 {
                2
            } else if chunk <= 8 {
                3
            } else {
                4
            };
            cur = cur.div_ceil(chunk);
        }
        depth
    }
}

/// Score scale during wide-arity max tournament (`2^14`, `2^-14 = 6.1e-5`).
const FX_MAX: u32 = 14;
/// Step-spline output scale (`2^10`, `degree = 1`, `frac_bits = 5`: zero post-spline truncation round).
const FG_STEP: u32 = 10;

/// Build the smooth degree-1 step spline on `[-2^kw, 2^kw)` and certify its exact worst-case pairwise max error.
fn build_step_table(kw: u32) -> (VecSplineTable, f64) {
    let w = (2f64).powi(kw as i32 + 1);
    let h = w / 4096.0;
    let delta_ramp = h;
    let step_fb = (5 + kw.saturating_sub(16)).min(10) as usize;
    let table = VecSplineTable::from_fn(12, step_fb, 1, FG_STEP, -(2f64).powi(kw as i32), w, move |d: f64| {
        (0.5 + d / (2.0 * delta_ramp)).clamp(0.0, 1.0)
    });
    // Exhaustive tick sweep over [-4h, 4h] (both adjacent-bucket readings) + verification outside [-4h, 4h].
    let tick = table.tick();
    let half_ticks = ((4.0 * h) / tick).round() as i64;
    let mut pair_err = 0.0f64;
    let mut overshoot = 0.0f64;
    let mut active_radius = 0.0f64;
    for dt in -half_ticks..=half_ticks {
        let d = dt as f64 * tick;
        let (y0, y1) = seed_at(&table, d);
        for y in [y0, y1] {
            pair_err = pair_err.max((y * d - d.max(0.0)).abs());
            overshoot = overshoot.max((y - 1.0).max(-y).max(0.0));
            if y != 0.0 && y != 1.0 {
                active_radius = active_radius.max(d.abs());
            }
        }
    }
    // Verify constant 0/1 tails outside [-4h, 4h].
    for probe in [-(2f64).powi(kw as i32) + h, -4.5 * h, 4.5 * h, (2f64).powi(kw as i32) - 2.0 * h] {
        let (y0, y1) = seed_at(&table, probe);
        let want = if probe > 0.0 { 1.0 } else { 0.0 };
        assert!((y0 - want).abs() == 0.0 && (y1 - want).abs() == 0.0, "step table tail non-constant at {probe}: ({y0}, {y1})");
    }
    let step_err = pair_err + overshoot * active_radius + 4.0 * (2f64).powi(-(FX_MAX as i32));
    (table, step_err)
}

/// Public parameters of one layer's mixer: tables, sites, bounds and the declared truncation input bounds.
pub struct AttnPlan {
    pub max_ctx: usize,
    pub shift_mode: SoftmaxShiftMode,
    pub ln_in: Vec<i128>,
    pub rs_in: RsqrtSite,
    /// Scale of `x` in the input norm.
    pub fxn: u32,
    /// Centring shifts of the two rsqrt sites ([`rsqrt_site_centered`]): `y` at `2^(fy + c)`.
    pub in_c: u32,
    pub qk_c: u32,
    pub rs_qk: RsqrtSite,
    /// Scale of the RoPE coefficients.
    pub fc: u32,
    pub rs_s: RecipSite,
    pub sigmoid: VecSplineTable,
    pub relu: VecSplineTable,
    /// Degree-1 smooth step spline `I[d >= 0]` at `2^FG_STEP` for wide-arity max tournaments.
    pub step: VecSplineTable,
    /// Certified per-binary-comparison error of [`Self::step`] inside wide-arity tournaments.
    pub step_err: f64,
    pub exp: VecSplineTable,
    /// Squarings after the exp table (`u = (s - m) / 2^exp_sq`).
    pub exp_sq: u32,
    /// Score bound `B` (module doc).
    pub score_bound: f64,
    /// `max_j |gate_j|` from the weights (public, reported).
    pub gate_bound: f64,
    /// sigmoid window `[-2^kg, 2^kg)`.
    pub kg: u32,
    /// The calibration the windows were built from.
    pub cal: AttnCalib,
    /// `max_h |q_h|^2`, `max_g |k_g|^2` from the weights.
    pub qk_ss_bound: f64,
    /// Bound on the tournament's error `|m - max_j s_j|`.
    pub max_err: f64,
    /// relu / step window `[-2^kw, 2^kw)`.
    pub kw: u32,
    /// exp window `[2 - 2^ke, 2)` in `s - m`.
    pub ke: u32,
    /// Sup error of the exp table (in `e`, after the squarings, before truncations).
    pub exp_err: f64,
    /// RoPE coefficient rounding factor `rho`.
    pub rho: f64,
    /// `max(max|w_q|, max|w_k|)`.
    pub norm_max: f64,
}

/// `|W_j|_2^2` of row `j` (rotated basis: the Hadamard rotation is orthonormal).
fn row_norm2(p: &PackedTernary, j: usize, buf: &mut [i8]) -> f64 {
    let g = p.cols / GROUP;
    p.row_codes(j, buf);
    (0..p.cols).map(|c| (buf[c] as f64 * p.scales[j * g + c / GROUP] as f64).powi(2)).sum::<f64>()
}

impl AttnPlan {
    pub fn new(ln_in: &[f32], q_norm: &[f32], k_norm: &[f32], q: &PackedTernary, k: &PackedTernary, max_ctx: usize, cal: AttnCalib) -> Self {
        Self::new_cfg(&BonsaiConfig::bonsai_27b(), ln_in, q_norm, k_norm, q, k, max_ctx, cal)
    }

    pub fn new_cfg(cfg: &BonsaiConfig, ln_in: &[f32], q_norm: &[f32], k_norm: &[f32], q: &PackedTernary, k: &PackedTernary, max_ctx: usize, cal: AttnCalib) -> Self {
        Self::new_cfg_with_mode(cfg, ln_in, q_norm, k_norm, q, k, max_ctx, cal, SoftmaxShiftMode::from_env())
    }

    #[allow(clippy::too_many_arguments)]
    pub fn new_cfg_with_mode(
        cfg: &BonsaiConfig,
        ln_in: &[f32],
        q_norm: &[f32],
        k_norm: &[f32],
        q: &PackedTernary,
        k: &PackedTernary,
        max_ctx: usize,
        cal: AttnCalib,
        shift_mode: SoftmaxShiftMode,
    ) -> Self {
        let (d, nh, nkv, ahd, qg) = (cfg.hidden_size, cfg.num_attention_heads, cfg.num_key_value_heads, cfg.head_dim, cfg.attn_q_rows());
        let sd = (d as f64).sqrt();
        let sahd = (ahd as f64).sqrt();
        let gmax = ln_in.iter().map(|g| g.abs() as f64).fold(0.0, f64::max);
        let xn_norm = sd * gmax;
        let mut buf = vec![0i8; d];
        let gate_bound = (0..qg).filter(|j| j % (2 * ahd) >= ahd).map(|j| row_norm2(q, j, &mut buf)).fold(0.0, f64::max).sqrt() * xn_norm * 1.001;
        let fq = (0..nh).map(|h| (h * 2 * ahd..h * 2 * ahd + ahd).map(|j| row_norm2(q, j, &mut buf)).sum::<f64>()).fold(0.0, f64::max);
        let fk = (0..nkv).map(|g| (g * ahd..(g + 1) * ahd).map(|j| row_norm2(k, j, &mut buf)).sum::<f64>()).fold(0.0, f64::max);
        let qk_ss_bound = fq.max(fk) * xn_norm * xn_norm * 1.001;
        let mq = q_norm.iter().map(|g| g.abs() as f64).fold(0.0, f64::max);
        let mk = k_norm.iter().map(|g| g.abs() as f64).fold(0.0, f64::max);
        let wmin = q_norm.iter().chain(k_norm).map(|g| g.abs() as f64).fold(f64::INFINITY, f64::min).max(1e-3);
        let (rs_qk, qk_c) = rsqrt_site_centered(cal.qk_ss.0 / 16.0, cal.qk_ss.1 * 64.0, cal.qk_ss.0, cal.qk_ss.1, 2 * FQK, 24);
        let nb = ceil_log2(sahd * 2.0f64.sqrt() * mq.max(mk));
        let fc = (58i64 - 16 - (rs_qk.fy + qk_c) as i64 - nb as i64).min(14);
        assert!(fc >= 8, "RoPE coefficients at 2^{fc}: q/k norm weights up to {} leave too few bits", mq.max(mk));
        let fc = fc as u32;
        let rho = 2.0 * (2f64).powi(-(fc as i32)) / (sahd * wmin) + 1e-4;
        let score_bound = sahd * mq * mk * (1.0 + rho).powi(2) + 1e-3;
        // Tournament depth, relu table, and smooth step table for wide-arity tournaments.
        let depth = ceil_log2(max_ctx as f64).max(1);
        // Two partial maxima each within (L - 1) eps of their subsets: |a - b| <= 2 B + 2 max_err <= 2 B + 2
        // (asserted below), inside [-2^kw, 2^kw - h), h = 2^(kw + 1) / 4096.
        let kw = ceil_log2((2.0 * score_bound + 2.0) / (1.0 - 1.0 / 2048.0));
        let relu = VecSplineTable::from_fn(12, 10, 2, 40, -(2f64).powi(kw as i32), (2f64).powi(kw as i32 + 1), |d: f64| d.max(0.0));
        let relu_err = relu.sup_error(|d: f64| d.max(0.0)) + 2.0 * (2f64).powi(-20);
        let (step, step_err) = build_step_table(kw);
        let max_err = match shift_mode {
            SoftmaxShiftMode::BinaryTournament => depth as f64 * relu_err,
            _ => {
                assert!(FX_MAX + 3 * FG_STEP + kw + 4 <= 58, "wide-arity max tournament overflows 58-bit trunc window at kw={kw}");
                shift_mode.effective_binary_depth(max_ctx).max(1) as f64 * step_err + 2.0 * (2f64).powi(-(FX_MAX as i32))
            }
        };
        assert!(max_err <= 1.0, "tournament error bound {max_err} above 1 (window 2^{kw}, mode {shift_mode:?})");
        assert!(2.0 * score_bound + 2.0 * max_err <= (2f64).powi(kw as i32) * (1.0 - 1.0 / 2048.0));
        // exp window [2 - 2^ke, 2) in s - m; the smallest number of squarings whose table error, amplified, is below
        // 2^-16 (the e^2 factor: the largest value the window admits).
        let ke = ceil_log2(2.0 * score_bound + max_err + 2.0 + 1.0);
        let mut pick = None;
        for j in 0..=4u32 {
            let lo = (2.0 - (2f64).powi(ke as i32)) / (2f64).powi(j as i32);
            let width = (2f64).powi(ke as i32 - j as i32);
            let tab = VecSplineTable::from_fn(12, 10, 2, 46, lo, width, |u: f64| u.exp());
            // Absolute error of exp(u)^(2^j) from the table's absolute error, through the squarings' derivative at the
            // window's top (e^(2 - 2 / 2^j) per unit of exp(u)).
            let err = tab.sup_error(|u: f64| u.exp()) * (2f64).powi(j as i32) * (2.0f64).exp().powf(1.0 - 1.0 / (2f64).powi(j as i32));
            if err <= (2f64).powi(-16) {
                pick = Some((j, tab, err));
                break;
            }
        }
        let (exp_sq, exp, exp_err) = pick.unwrap_or_else(|| panic!("no exp table within 2^-16 for the window 2^{ke} with up to 4 squarings"));
        let kg = ceil_log2(4.0 * cal.gate);
        let sigmoid_t = VecSplineTable::from_fn(12, 10, 2, 46, -(2f64).powi(kg as i32), (2f64).powi(kg as i32 + 1), sigmoid);
        // Sites. q / k: |q16|^2 + 256 eps at 2^32; the calibrated lower end of |q_h|^2 (measured above 2^-4 on layer 3)
        // with a 2^4 margin.
        // Input norm: x at 2^fxn so that |x|^2 < 64 hi fits the spline's 58 bits at 2^(2 fxn); y as precise as the
        // product x y (<= 1) times ln_in sqrt(D) (2^8, |xn| < 2^7 calibrated) allows: fxn + fy + 8 + 7 <= 58.
        let fxn = ((57 - ceil_log2(cal.x_ss.1 * 64.0 / (1.0 - 1.0 / 64.0 - 1.0 / 4096.0))) / 2).min(20);
        let (rs_in, in_c) = rsqrt_site_centered(cal.x_ss.0 / 16.0, cal.x_ss.1 * 64.0, cal.x_ss.0, cal.x_ss.1, 2 * fxn, 43 - fxn);
        let s_hi = max_ctx as f64 * max_err.exp() * 1.01;
        let rs_s = recip_site(0.25, s_hi);
        // S^ >= e^-max_err - n eps_e must stay above the reciprocal's 1/4 for the longest row.
        let eps_e = exp_err + 2.0 * (2f64).powi(-(FE as i32)) * (exp_sq as f64 + 1.0) * (2.0f64).exp();
        assert!((-max_err).exp() - max_ctx as f64 * eps_e >= 0.25, "a {max_ctx}-key row's sum can fall under the reciprocal's window");
        // o' = E V at 2^36 below S max|v| < 2^(sbits + 8) must fit trunc_rns's 58 bits.
        assert!(36 + ceil_log2(max_ctx as f64 * 3.0) + 8 <= 58, "max_ctx {max_ctx}: E V at 2^36 does not fit 58 bits");
        Self {
            max_ctx,
            shift_mode,
            ln_in: ln_in.iter().map(|&g| qi(g as f64 * sd, 8)).collect(),
            rs_in,
            fxn,
            in_c,
            qk_c,
            rs_qk,
            fc,
            rs_s,
            sigmoid: sigmoid_t,
            relu,
            step,
            step_err,
            exp,
            exp_sq,
            score_bound,
            gate_bound,
            qk_ss_bound,
            kg,
            cal,
            max_err,
            kw,
            ke,
            exp_err,
            rho,
            norm_max: mq.max(mk),
        }
    }

    /// Return this plan switched to `mode`, recomputing `max_err`, `rs_s`, and re-checking every soundness invariant.
    pub fn with_shift_mode(mut self, mode: SoftmaxShiftMode) -> Self {
        let depth = ceil_log2(self.max_ctx as f64).max(1);
        let relu_err = self.relu.sup_error(|d: f64| d.max(0.0)) + 2.0 * (2f64).powi(-20);
        let max_err = match mode {
            SoftmaxShiftMode::BinaryTournament => depth as f64 * relu_err,
            _ => {
                assert!(FX_MAX + 3 * FG_STEP + self.kw + 4 <= 58, "wide-arity max tournament overflows 58-bit trunc window at kw={}", self.kw);
                mode.effective_binary_depth(self.max_ctx).max(1) as f64 * self.step_err + 2.0 * (2f64).powi(-(FX_MAX as i32))
            }
        };
        assert!(max_err <= 1.0, "tournament error bound {max_err} above 1 (window 2^{}, mode {mode:?})", self.kw);
        assert!(2.0 * self.score_bound + 2.0 * max_err <= (2f64).powi(self.kw as i32) * (1.0 - 1.0 / 2048.0));
        assert!(2.0 * self.score_bound + max_err + 2.0 + 1.0 <= (2f64).powi(self.ke as i32));
        let s_hi = self.max_ctx as f64 * max_err.exp() * 1.01;
        let rs_s = recip_site(0.25, s_hi);
        let eps_e = self.exp_err + 2.0 * (2f64).powi(-(FE as i32)) * (self.exp_sq as f64 + 1.0) * (2.0f64).exp();
        assert!((-max_err).exp() - self.max_ctx as f64 * eps_e >= 0.25, "a {}-key row's sum can fall under the reciprocal's window", self.max_ctx);
        self.shift_mode = mode;
        self.max_err = max_err;
        self.rs_s = rs_s;
        self
    }

    /// `sum_j |w^_j - w_j|` for an `n`-key row: `rho / U + 2 n eps_e / S^` (`softmax_weight_l1`), with `eps_e` the exp
    /// error (table, amplified by the squarings, plus two truncation units per squaring and at the end), `rho / U` the
    /// reciprocal's relative error (Newton tolerance `2^-21`, its last truncation's two units at `2^FR` times
    /// `S^ <= n e^max_err`, and the squared table residue), and `S^ >= e^-max_err - n eps_e`.
    pub fn weight_l1_bound(&self, n: usize) -> f64 {
        let ulp = (2f64).powi(-(FE as i32));
        let eps_e = self.exp_err + 2.0 * ulp * (self.exp_sq as f64 + 1.0) * (2.0f64).exp();
        let s_hi = n as f64 * self.max_err.exp() + n as f64 * eps_e;
        let eps_r = (2f64).powi(-21) + 2.0 * (2f64).powi(-(FR as i32)) * s_hi + 2.0 * (2f64).powi(-20);
        let shat = (-self.max_err).exp() - n as f64 * eps_e;
        assert!(shat > 0.0);
        eps_r + 2.0 * n as f64 * eps_e / shat
    }
}

// =====================================================================================================================
// The mixer
// =====================================================================================================================

/// How the cache is held and read by the two matrix products of a step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KvMode {
    /// `K`, `V` kept as authenticated pair-held shares; every `QK^T` and `E V` masks the whole cache afresh
    /// ([`Party::matmul_pair_r`]), `O(Tc d)` bytes per step.
    Legacy,
    /// Each row is masked once, when appended (`F = Y - B` opened then, `B` kept as pair-held shares and PCG
    /// components); a step opens only its own query / weight masks and takes output-sized correlations
    /// ([`Party::mask_append_a`], [`Party::matmul_masked_a`]).
    Masked,
}

impl KvMode {
    /// [`KvMode::Masked`], or [`KvMode::Legacy`] when `BONSAI_KV_LEGACY` is set (A/B runs of the unchanged binary).
    pub fn from_env() -> Self {
        if std::env::var_os("BONSAI_KV_LEGACY").is_some() {
            KvMode::Legacy
        } else {
            KvMode::Masked
        }
    }
}

/// Per-layer secret KV cache: per KV head, `len x AHD` keys (after norm and RoPE, `2^16`) and values (`2^16`), both planes,
/// pair-held by [`DA`]'s evaluators ([`KvMode::Legacy`]), or held as masked rows ([`KvMode::Masked`]: `mo[g]` the keys,
/// `mo[NKV + g]` the values of KV head `g`).
pub struct KvCache2 {
    pub k: Vec<W>,
    pub v: Vec<W>,
    pub mo: Vec<MaskedOperand<ZmExt2>>,
    mode: KvMode,
    len: usize,
}

impl Default for KvCache2 {
    fn default() -> Self {
        Self::new()
    }
}

impl KvCache2 {
    pub fn new() -> Self {
        Self::with_mode(KvMode::from_env())
    }
    pub fn with_mode(mode: KvMode) -> Self {
        Self::for_config_with_mode(&BonsaiConfig::bonsai_27b(), mode)
    }
    pub fn for_config(cfg: &BonsaiConfig) -> Self {
        Self::for_config_with_mode(cfg, KvMode::from_env())
    }
    pub fn for_config_with_mode(cfg: &BonsaiConfig, mode: KvMode) -> Self {
        let (nkv, ahd) = (cfg.num_key_value_heads, cfg.head_dim);
        let mo = if mode == KvMode::Masked { (0..2 * nkv).map(|_| MaskedOperand::new(ahd)).collect() } else { Vec::new() };
        Self { k: vec![W::default(); nkv], v: vec![W::default(); nkv], mo, mode, len: 0 }
    }
    pub fn mode(&self) -> KvMode {
        self.mode
    }
    pub fn len(&self) -> usize {
        self.len
    }
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
    /// Bytes this custodian stores for the cache (values and MACs).
    pub fn stored_bytes(&self) -> usize {
        match self.mode {
            KvMode::Legacy => self.k.iter().chain(&self.v).map(|w| w.v.len() * 16 + w.m.len() * 32).sum(),
            KvMode::Masked => self.mo.iter().map(|o| o.stored_bytes()).sum(),
        }
    }
}

fn tv(p: &mut Party, x: &W, vb: u32, s: u32) -> W {
    if s == 0 {
        return x.clone();
    }
    ZmExt2::trunc_w(p, x, vb, s, None)
}

fn scale(x: &W, c: i128) -> W {
    let k = ZmExt2::from_i128(c);
    x.scale(k)
}

fn spline_to(p: &mut Party, table: &VecSplineTable, x: &W, in_frac: u32, val_bits: u32, out_frac: u32, out_int_bits: u32) -> W {
    let tables = [table.clone()];
    let spec = SplineSpec { tables: &tables, tab_of: None, in_frac, val_bits };
    (&p.spline_to_v2_ext2(&spec, &x.to_au2_ext(), out_frac, out_int_bits)).into()
}

fn row_sums_w(x: &W, group: usize) -> W {
    x.lin(|v| linear::row_sums::<Fp61>(v, group), |v| linear::row_sums::<Fm61>(v, group))
}

/// Sums of consecutive segments of lengths `lens`.
fn seg_sums(x: &W, lens: &[usize]) -> W {
    let sums = |v: &[u64], add: fn(u64, u64) -> u64| {
        let mut out = Vec::with_capacity(lens.len());
        let mut at = 0;
        for &n in lens {
            out.push(v[at..at + n].iter().copied().fold(0, add));
            at += n;
        }
        out
    };
    x.lin(|v| sums(v, Fp61::add), |v| sums(v, Fm61::add))
}

/// Per row of `ahd` entries: `out_i = a_i x_i + b_i x_partner(i)` (partner `i + rot/2` for `i < rot/2`,
/// `i - rot/2` for `rot/2 <= i < rot`, none above), the RoPE at `pos` with `sqrt(ahd) * w` folded in, at `2^fc`.
struct RopeRow {
    ahd: usize,
    rot: usize,
    a: Vec<i128>,
    b: Vec<i128>,
}

fn rope_row_cfg(pos: usize, w: &[f32], fc: u32, ahd: usize, rot: usize, theta: f64) -> RopeRow {
    let mut a = vec![0i128; ahd];
    let mut b = vec![0i128; rot];
    let sahd = (ahd as f64).sqrt();
    let cs = |i: usize| sahd * w[i] as f64;
    let half = rot / 2;
    for i in 0..half {
        let ang = pos as f64 * inv_freq_cfg(i, rot, theta);
        let (c, s) = (ang.cos(), ang.sin());
        let j = i + half;
        a[i] = qi(cs(i) * c, fc);
        b[i] = qi(-cs(j) * s, fc);
        a[j] = qi(cs(j) * c, fc);
        b[j] = qi(cs(i) * s, fc);
    }
    for i in rot..ahd {
        a[i] = qi(cs(i), fc);
    }
    RopeRow { ahd, rot, a, b }
}

fn rope_apply<F: Plane>(x: &[u64], rows: &[RopeRow]) -> Vec<u64> {
    let mut out = vec![0u64; x.len()];
    let ahd = rows.first().map(|r| r.ahd).unwrap_or(0);
    for (r, rr) in rows.iter().enumerate() {
        let rot = rr.rot;
        let half = rot / 2;
        let xr = &x[r * ahd..(r + 1) * ahd];
        let o = &mut out[r * ahd..(r + 1) * ahd];
        for i in 0..ahd {
            let mut acc = F::mul(F::from_i128(rr.a[i]), xr[i]);
            if i < rot {
                let pi = if i < half { i + half } else { i - half };
                acc = F::add(acc, F::mul(F::from_i128(rr.b[i]), xr[pi]));
            }
            o[i] = acc;
        }
    }
    out
}

/// Retarget the tamper class `alias` of the deviation suite to the primitive's own class `class` for the calls in `f`
/// (so a deviation can name one site of the mixer: `attn_qk_open`, `attn_av_triple`).
fn site_tamper<T>(p: &mut Party, alias: &str, class: &str, f: impl FnOnce(&mut Party) -> T) -> T {
    let hit = p.tamper.as_deref() == Some(alias);
    if hit {
        p.tamper = Some(class.into());
    }
    let r = f(p);
    if hit {
        p.tamper = Some(alias.into());
    }
    r
}

/// Diagnostic hook: called at every custodian with a name, the scale and the value; the tests open the value. Never
/// pass one in a deployment (it opens intermediates).
pub type Trace<'a> = Option<&'a mut dyn FnMut(&mut Party, &str, u32, &W)>;

/// Upper-triangular pair index `(i, j)` with `0 <= i < j < n`.
#[inline]
fn pair_idx(n: usize, i: usize, j: usize) -> usize {
    debug_assert!(i < j && j < n);
    i * n - i * (i + 1) / 2 + (j - i - 1)
}

#[derive(Clone, Copy)]
enum WideSlot {
    Carry(usize),
    R2(usize),
    R4(usize),
    R8(usize),
    R16(usize),
}

/// Extract a single-element wire slice as a length-1 [`W`], or gather indices into a new [`W`].
fn cat_w(parts: &[&W]) -> W {
    let mut out = W::default();
    for part in parts {
        out.extend(part);
    }
    out
}

/// Compute `w0 = g_ab_cd`, `w1 = (g01 << 10) - g_ab_cd`, `w2 = (g23 << 10) - g_ab_cd`,
/// `w3 = one20 - (g01 << 10) - (g23 << 10) + g_ab_cd` (all at `2^(2*FG_STEP)`) for a batch of 4-tuples.
fn quad_branch_weights(p: &mut Party, g01: &W, g23: &W, g_ab_cd: &W) -> (W, W, W, W) {
    let s10 = 1i128 << FG_STEP;
    let g01_20 = scale(g01, s10);
    let g23_20 = scale(g23, s10);
    let w0 = g_ab_cd.clone();
    let w1 = g01_20.sub(g_ab_cd);
    let w2 = g23_20.sub(g_ab_cd);
    let sum012 = g01_20.add(&g23_20).sub(g_ab_cd);
    let w3 = p.add_const_r(&sum012.neg(), ZmExt2::from_i128(1i128 << (2 * FG_STEP)));
    (w0, w1, w2, w3)
}

/// Execute one level of the wide-arity (`Radix4` / `Radix8` / `Radix16`) max-reduction tournament on `vals` at `2^FX_MAX`.
/// Every active arity across all causal rows shares ONE batched degree-1 `step` spline call (zero post-spline truncation)
/// and one batched `mul_r` per multiplication depth (`1` for R2, `2` for R4, `4` for R8, `6` for R16).
fn wide_max_step(p: &mut Party, pl: &AttnPlan, vals: &W, lists: &[Vec<usize>], mode: SoftmaxShiftMode) -> (W, Vec<Vec<usize>>) {
    let (mut carry, mut r2, mut r4, mut r8, mut r16) = (
        Vec::<usize>::new(),
        Vec::<[usize; 2]>::new(),
        Vec::<[usize; 4]>::new(),
        Vec::<[usize; 8]>::new(),
        Vec::<[usize; 16]>::new(),
    );
    let mut row_slots: Vec<Vec<WideSlot>> = Vec::with_capacity(lists.len());
    for l in lists {
        let mut slots = Vec::new();
        if l.len() <= 1 {
            if let Some(&idx) = l.first() {
                slots.push(WideSlot::Carry(carry.len()));
                carry.push(idx);
            }
            row_slots.push(slots);
            continue;
        }
        let cap = match mode {
            SoftmaxShiftMode::Radix4Tournament => 4,
            SoftmaxShiftMode::Radix8Tournament => if l.len() <= 16 { 16 } else { 8 },
            SoftmaxShiftMode::Radix16Tournament => 16,
            SoftmaxShiftMode::BinaryTournament => 2,
        };
        for ch in l.chunks(cap) {
            let last = *ch.last().unwrap();
            match ch.len() {
                1 => {
                    slots.push(WideSlot::Carry(carry.len()));
                    carry.push(ch[0]);
                }
                2 => {
                    slots.push(WideSlot::R2(r2.len()));
                    r2.push([ch[0], ch[1]]);
                }
                3..=4 => {
                    slots.push(WideSlot::R4(r4.len()));
                    r4.push(std::array::from_fn(|k| if k < ch.len() { ch[k] } else { last }));
                }
                5..=8 => {
                    slots.push(WideSlot::R8(r8.len()));
                    r8.push(std::array::from_fn(|k| if k < ch.len() { ch[k] } else { last }));
                }
                9..=16 => {
                    slots.push(WideSlot::R16(r16.len()));
                    r16.push(std::array::from_fn(|k| if k < ch.len() { ch[k] } else { last }));
                }
                _ => unreachable!(),
            }
        }
        row_slots.push(slots);
    }

    let (n2, n4, n8, n16) = (r2.len(), r4.len(), r8.len(), r16.len());
    let total_pairs = n2 + 6 * n4 + 28 * n8 + 120 * n16;
    // Deduplicate identical index pairs (and map self-pairs `a == b` to public constant 0.5 at 2^FG_STEP)
    // created by padding partial causal chunks: 100% public indices (zero secret dependence), cuts causal
    // prefill spline gates by ~37% and avoids unnecessary `GATES_PER_BATCH` round splits.
    let mut uniq_map: std::collections::HashMap<(usize, usize), usize> = std::collections::HashMap::with_capacity(total_pairs);
    let mut uniq_pa = Vec::with_capacity(total_pairs);
    let mut uniq_pb = Vec::with_capacity(total_pairs);
    let mut expand_idx = Vec::with_capacity(total_pairs);
    let mut push_pair = |a: usize, b: usize| {
        if a == b {
            expand_idx.push(usize::MAX);
        } else {
            let idx = *uniq_map.entry((a, b)).or_insert_with(|| {
                let id = uniq_pa.len();
                uniq_pa.push(a);
                uniq_pb.push(b);
                id
            });
            expand_idx.push(idx);
        }
    };
    for &[a, b] in &r2 {
        push_pair(a, b);
    }
    for ch in &r4 {
        for i in 0..4 {
            for j in i + 1..4 {
                push_pair(ch[i], ch[j]);
            }
        }
    }
    for ch in &r8 {
        for i in 0..8 {
            for j in i + 1..8 {
                push_pair(ch[i], ch[j]);
            }
        }
    }
    for ch in &r16 {
        for i in 0..16 {
            for j in i + 1..16 {
                push_pair(ch[i], ch[j]);
            }
        }
    }

    // Single batched degree-1 step spline across all unique pairs (`out_frac == FG_STEP == step.out_bits`: 0 post-spline trunc).
    let uniq_len = uniq_pa.len();
    let mut g_uniq = if uniq_len > 0 {
        let d_all = vals.gather(&uniq_pa).sub(&vals.gather(&uniq_pb));
        spline_to(p, &pl.step, &d_all, FX_MAX, FX_MAX + pl.kw + 1, FG_STEP, 2)
    } else {
        W::default()
    };
    let half10 = p.add_const_r(&W::zeros(1), ZmExt2::from_i128(1i128 << (FG_STEP - 1)));
    g_uniq.extend(&half10);
    for idx in &mut expand_idx {
        if *idx == usize::MAX {
            *idx = uniq_len;
        }
    }
    let g = g_uniq.gather(&expand_idx);

    let off4 = n2;
    let off8 = off4 + 6 * n4;
    let off16 = off8 + 28 * n8;
    let s10 = 1i128 << FG_STEP;
    let s20 = 1i128 << (2 * FG_STEP);
    let one10 = ZmExt2::from_i128(s10);
    let one20 = ZmExt2::from_i128(s20);

    // ---- Round 1 mul_r: pairwise blends + quad pair-products across R2, R4, R8, R16 ----
    let (mut m1_l, mut m1_r) = (Vec::new(), Vec::new());
    // R2: g01 * (x0 - x1)
    let r2_x0: Vec<usize> = r2.iter().map(|c| c[0]).collect();
    let r2_x1: Vec<usize> = r2.iter().map(|c| c[1]).collect();
    let r2_g01 = g.range(0..n2);
    let r2_dx = vals.gather(&r2_x0).sub(&vals.gather(&r2_x1));
    m1_l.push(r2_g01);
    m1_r.push(r2_dx);

    // R4: g01*g23, and cross blends (0,2), (0,3), (1,2), (1,3).
    let (mut r4_g01_i, mut r4_g23_i, mut r4_cg_i, mut r4_cx_i, mut r4_cy_i) = (Vec::with_capacity(n4), Vec::with_capacity(n4), Vec::with_capacity(4 * n4), Vec::with_capacity(4 * n4), Vec::with_capacity(4 * n4));
    for (c, ch) in r4.iter().enumerate() {
        let base = off4 + 6 * c;
        r4_g01_i.push(base + pair_idx(4, 0, 1));
        r4_g23_i.push(base + pair_idx(4, 2, 3));
        for &(i, j) in &[(0usize, 2usize), (0, 3), (1, 2), (1, 3)] {
            r4_cg_i.push(base + pair_idx(4, i, j));
            r4_cx_i.push(ch[i]);
            r4_cy_i.push(ch[j]);
        }
    }
    let r4_g01 = g.gather(&r4_g01_i);
    let r4_g23 = g.gather(&r4_g23_i);
    let r4_cy = vals.gather(&r4_cy_i);
    m1_l.push(r4_g01.clone());
    m1_r.push(r4_g23.clone());
    m1_l.push(g.gather(&r4_cg_i));
    m1_r.push(vals.gather(&r4_cx_i).sub(&r4_cy));

    // R8: 2 quad pair-products + 16 cross blends (0..4) x (4..8).
    let (mut r8_ga_i, mut r8_gb_i, mut r8_cg_i, mut r8_cx_i, mut r8_cy_i) = (Vec::with_capacity(2 * n8), Vec::with_capacity(2 * n8), Vec::with_capacity(16 * n8), Vec::with_capacity(16 * n8), Vec::with_capacity(16 * n8));
    for (c, ch) in r8.iter().enumerate() {
        let base = off8 + 28 * c;
        for q in 0..2 {
            let b = 4 * q;
            r8_ga_i.push(base + pair_idx(8, b, b + 1));
            r8_gb_i.push(base + pair_idx(8, b + 2, b + 3));
        }
        for i in 0..4 {
            for j in 4..8 {
                r8_cg_i.push(base + pair_idx(8, i, j));
                r8_cx_i.push(ch[i]);
                r8_cy_i.push(ch[j]);
            }
        }
    }
    let r8_ga = g.gather(&r8_ga_i);
    let r8_gb = g.gather(&r8_gb_i);
    let r8_cy = vals.gather(&r8_cy_i);
    m1_l.push(r8_ga.clone());
    m1_r.push(r8_gb.clone());
    m1_l.push(g.gather(&r8_cg_i));
    m1_r.push(vals.gather(&r8_cx_i).sub(&r8_cy));

    // R16: 4 quad pair-products + 64 cross blends (0..8) x (8..16).
    let (mut r16_ga_i, mut r16_gb_i, mut r16_cg_i, mut r16_cx_i, mut r16_cy_i) = (Vec::with_capacity(4 * n16), Vec::with_capacity(4 * n16), Vec::with_capacity(64 * n16), Vec::with_capacity(64 * n16), Vec::with_capacity(64 * n16));
    for (c, ch) in r16.iter().enumerate() {
        let base = off16 + 120 * c;
        for q in 0..4 {
            let b = 4 * q;
            r16_ga_i.push(base + pair_idx(16, b, b + 1));
            r16_gb_i.push(base + pair_idx(16, b + 2, b + 3));
        }
        for i in 0..8 {
            for j in 8..16 {
                r16_cg_i.push(base + pair_idx(16, i, j));
                r16_cx_i.push(ch[i]);
                r16_cy_i.push(ch[j]);
            }
        }
    }
    let r16_ga = g.gather(&r16_ga_i);
    let r16_gb = g.gather(&r16_gb_i);
    let r16_cy = vals.gather(&r16_cy_i);
    m1_l.push(r16_ga.clone());
    m1_r.push(r16_gb.clone());
    m1_l.push(g.gather(&r16_cg_i));
    m1_r.push(vals.gather(&r16_cx_i).sub(&r16_cy));

    let m1_l_cat = cat_w(&m1_l.iter().collect::<Vec<_>>());
    let m1_r_cat = cat_w(&m1_r.iter().collect::<Vec<_>>());
    let prod1 = p.mul_r(&m1_l_cat, &m1_r_cat);

    let mut cur = 0usize;
    let m2_24 = scale(&vals.gather(&r2_x1), s10).add(&prod1.range(cur..cur + n2));
    cur += n2;
    let r4_gprod = prod1.range(cur..cur + n4);
    cur += n4;
    let p4 = scale(&r4_cy, s10).add(&prod1.range(cur..cur + 4 * n4));
    cur += 4 * n4;
    let r8_gprod = prod1.range(cur..cur + 2 * n8);
    cur += 2 * n8;
    let p8 = scale(&r8_cy, s10).add(&prod1.range(cur..cur + 16 * n8));
    cur += 16 * n8;
    let r16_gprod = prod1.range(cur..cur + 4 * n16);
    cur += 4 * n16;
    let p16 = scale(&r16_cy, s10).add(&prod1.range(cur..cur + 64 * n16));
    cur += 64 * n16;
    debug_assert_eq!(cur, prod1.len());

    let assemble = |out_r2: W, out_r4: W, out_r8: W, out_r16: W| -> (W, Vec<Vec<usize>>) {
        let out_carry = vals.gather(&carry);
        let c_off = 0usize;
        let r2_off = out_carry.len();
        let r4_off = r2_off + out_r2.len();
        let r8_off = r4_off + out_r4.len();
        let r16_off = r8_off + out_r8.len();
        let next_vals = cat_w(&[&out_carry, &out_r2, &out_r4, &out_r8, &out_r16]);
        let next_lists = row_slots
            .iter()
            .map(|slots| {
                slots
                    .iter()
                    .map(|&s| match s {
                        WideSlot::Carry(i) => c_off + i,
                        WideSlot::R2(i) => r2_off + i,
                        WideSlot::R4(i) => r4_off + i,
                        WideSlot::R8(i) => r8_off + i,
                        WideSlot::R16(i) => r16_off + i,
                    })
                    .collect()
            })
            .collect();
        (next_vals, next_lists)
    };

    if n4 == 0 && n8 == 0 && n16 == 0 {
        let m2 = tv(p, &m2_24, FX_MAX + FG_STEP + pl.kw + 1, FG_STEP);
        return assemble(m2, W::default(), W::default(), W::default());
    }
    let m2_44 = scale(&m2_24, s20);

    // ---- Round 2 mul_r: R4 final blend + quad winner weights for R8 (2/chunk) and R16 (4/chunk) ----
    let (r4_w0, r4_w1, r4_w2, _) = quad_branch_weights(p, &r4_g01, &r4_g23, &r4_gprod);
    let p4_02 = p4.gather(&(0..n4).map(|c| 4 * c).collect::<Vec<_>>());
    let p4_03 = p4.gather(&(0..n4).map(|c| 4 * c + 1).collect::<Vec<_>>());
    let p4_12 = p4.gather(&(0..n4).map(|c| 4 * c + 2).collect::<Vec<_>>());
    let p4_13 = p4.gather(&(0..n4).map(|c| 4 * c + 3).collect::<Vec<_>>());

    // Quad branch weights for all `nq = 2 * n8 + 4 * n16` quads together.
    let nq = 2 * n8 + 4 * n16;
    let q_ga = cat_w(&[&r8_ga, &r16_ga]);
    let q_gb = cat_w(&[&r8_gb, &r16_gb]);
    let q_gprod = cat_w(&[&r8_gprod, &r16_gprod]);
    let (qw0, qw1, qw2, qw3) = quad_branch_weights(p, &q_ga, &q_gb, &q_gprod);
    let (mut qg02_i, mut qg03_i, mut qg12_i, mut qg13_i) = (Vec::with_capacity(nq), Vec::with_capacity(nq), Vec::with_capacity(nq), Vec::with_capacity(nq));
    for c in 0..n8 {
        let base = off8 + 28 * c;
        for q in 0..2 {
            let b = 4 * q;
            qg02_i.push(base + pair_idx(8, b, b + 2));
            qg03_i.push(base + pair_idx(8, b, b + 3));
            qg12_i.push(base + pair_idx(8, b + 1, b + 2));
            qg13_i.push(base + pair_idx(8, b + 1, b + 3));
        }
    }
    for c in 0..n16 {
        let base = off16 + 120 * c;
        for q in 0..4 {
            let b = 4 * q;
            qg02_i.push(base + pair_idx(16, b, b + 2));
            qg03_i.push(base + pair_idx(16, b, b + 3));
            qg12_i.push(base + pair_idx(16, b + 1, b + 2));
            qg13_i.push(base + pair_idx(16, b + 1, b + 3));
        }
    }
    let m2_l = cat_w(&[&r4_w0, &r4_w1, &r4_w2, &qw0, &qw1, &qw2, &qw3]);
    let m2_r = cat_w(&[
        &p4_02.sub(&p4_13),
        &p4_03.sub(&p4_13),
        &p4_12.sub(&p4_13),
        &g.gather(&qg02_i),
        &g.gather(&qg03_i),
        &g.gather(&qg12_i),
        &g.gather(&qg13_i),
    ]);
    let prod2 = p.mul_r(&m2_l, &m2_r);
    let m4_44 = scale(&p4_13, s20)
        .add(&prod2.range(0..n4))
        .add(&prod2.range(n4..2 * n4))
        .add(&prod2.range(2 * n4..3 * n4));

    if n8 == 0 && n16 == 0 {
        let fin = tv(p, &cat_w(&[&m2_44, &m4_44]), FX_MAX + 3 * FG_STEP + pl.kw + 3, 3 * FG_STEP);
        return assemble(fin.range(0..n2), fin.range(n2..n2 + n4), W::default(), W::default());
    }

    let t0 = prod2.range(3 * n4..3 * n4 + nq);
    let t1 = prod2.range(3 * n4 + nq..3 * n4 + 2 * nq);
    let t2 = prod2.range(3 * n4 + 2 * nq..3 * n4 + 3 * nq);
    let t3 = prod2.range(3 * n4 + 3 * nq..3 * n4 + 4 * nq);
    let ql0_30 = t0.add(&t1);
    let ql1_30 = t2.add(&t3);
    let ql2_30 = scale(&qw0, s10).sub(&t0).add(&scale(&qw2, s10).sub(&t2));
    // Single truncation for all quad winner weights (30 -> 10 bits).
    let ql_10 = tv(p, &cat_w(&[&ql0_30, &ql1_30, &ql2_30]), 3 * FG_STEP + 3, 2 * FG_STEP);
    let ql0 = ql_10.range(0..nq);
    let ql1 = ql_10.range(nq..2 * nq);
    let ql2 = ql_10.range(2 * nq..3 * nq);
    let ql3 = p.add_const_r(&ql0.add(&ql1).add(&ql2).neg(), one10);
    // Pack quad weights as `qw[4 * q + k]` at `2^10`.
    let mut qw_all = W::default();
    let qls = [&ql0, &ql1, &ql2, &ql3];
    for q in 0..nq {
        for &ql in &qls {
            qw_all.extend(&ql.range(q..q + 1));
        }
    }

    // ---- Round 3 mul_r: R8 `q_i = sum_j R_j * p_{ij}` + R16 half cross-sums `u_i, v_j` ----
    let (mut r8_ri, mut r8_pij_i, mut r8_pi7_i) = (Vec::with_capacity(12 * n8), Vec::with_capacity(12 * n8), Vec::with_capacity(12 * n8));
    for c in 0..n8 {
        let rq = 2 * c + 1;
        for i in 0..4 {
            let base_p = 16 * c + 4 * i;
            for j in 0..3 {
                r8_ri.push(4 * rq + j);
                r8_pij_i.push(base_p + j);
                r8_pi7_i.push(base_p + 3);
            }
        }
    }
    let (mut r16_u_ri, mut r16_u_gi, mut r16_v_li, mut r16_v_gi) = (Vec::with_capacity(32 * n16), Vec::with_capacity(32 * n16), Vec::with_capacity(32 * n16), Vec::with_capacity(32 * n16));
    for c in 0..n16 {
        let base = off16 + 120 * c;
        for h in 0..2 {
            let lq = 2 * n8 + 4 * c + 2 * h;
            let rq = lq + 1;
            let hb = 8 * h;
            for i in 0..4 {
                for j in 0..4 {
                    let gij = base + pair_idx(16, hb + i, hb + 4 + j);
                    r16_u_ri.push(4 * rq + j);
                    r16_u_gi.push(gij);
                }
            }
            for j in 0..4 {
                for i in 0..4 {
                    let gij = base + pair_idx(16, hb + i, hb + 4 + j);
                    r16_v_li.push(4 * lq + i);
                    r16_v_gi.push(gij);
                }
            }
        }
    }
    let m3_l = cat_w(&[&qw_all.gather(&r8_ri), &qw_all.gather(&r16_u_ri), &qw_all.gather(&r16_v_li)]);
    let m3_r = cat_w(&[&p8.gather(&r8_pij_i).sub(&p8.gather(&r8_pi7_i)), &g.gather(&r16_u_gi), &g.gather(&r16_v_gi)]);
    let prod3 = p.mul_r(&m3_l, &m3_r);

    let r8_p3_sum = row_sums_w(&prod3.range(0..12 * n8), 3);
    let r8_pi7_rows: Vec<usize> = (0..n8).flat_map(|c| (0..4).map(move |i| 16 * c + 4 * i + 3)).collect();
    let q8 = scale(&p8.gather(&r8_pi7_rows), s10).add(&r8_p3_sum); // 4 * n8 at 2^34

    // ---- Round 4 mul_r: R8 final blend + R16 half winner weights A_0..6, B_8..14 ----
    let (mut r8_li, mut r8_qi_i, mut r8_q3_i) = (Vec::with_capacity(3 * n8), Vec::with_capacity(3 * n8), Vec::with_capacity(3 * n8));
    for c in 0..n8 {
        let lq = 2 * c;
        for i in 0..3 {
            r8_li.push(4 * lq + i);
            r8_qi_i.push(4 * c + i);
            r8_q3_i.push(4 * c + 3);
        }
    }
    let (r16_ab_w, r16_ab_uv) = if n16 > 0 {
        let u_sums = row_sums_w(&prod3.range(12 * n8..12 * n8 + 32 * n16), 4); // 8 * n16 at 2^20
        let v_raw = row_sums_w(&prod3.range(12 * n8 + 32 * n16..12 * n8 + 64 * n16), 4); // 8 * n16 at 2^20
        let v_sums = p.add_const_r(&v_raw.neg(), one20);
        let mut wi = Vec::with_capacity(14 * n16);
        let mut uv_w = W::default();
        for c in 0..n16 {
            for h in 0..2 {
                let lq = 2 * n8 + 4 * c + 2 * h;
                let rq = lq + 1;
                let hb = (2 * c + h) * 4;
                for i in 0..4 {
                    wi.push(4 * lq + i);
                }
                uv_w.extend(&u_sums.range(hb..hb + 4));
                for j in 0..3 {
                    wi.push(4 * rq + j);
                }
                uv_w.extend(&v_sums.range(hb..hb + 3));
            }
        }
        (qw_all.gather(&wi), uv_w)
    } else {
        (W::default(), W::default())
    };

    let m4_l = cat_w(&[&qw_all.gather(&r8_li), &r16_ab_w]);
    let m4_r = cat_w(&[&q8.gather(&r8_qi_i).sub(&q8.gather(&r8_q3_i)), &r16_ab_uv]);
    let prod4 = p.mul_r(&m4_l, &m4_r);
    let r8_q3_rows: Vec<usize> = (0..n8).map(|c| 4 * c + 3).collect();
    let m8_44 = scale(&q8.gather(&r8_q3_rows), s10).add(&row_sums_w(&prod4.range(0..3 * n8), 3));

    if n16 == 0 {
        let fin = tv(p, &cat_w(&[&m2_44, &m4_44, &m8_44]), FX_MAX + 3 * FG_STEP + pl.kw + 3, 3 * FG_STEP);
        return assemble(fin.range(0..n2), fin.range(n2..n2 + n4), fin.range(n2 + n4..n2 + n4 + n8), W::default());
    }

    // Truncate R16 half winner weights A_0..6, B_8..14 from 2^30 -> 2^10.
    let ab_10 = tv(p, &prod4.range(3 * n8..3 * n8 + 14 * n16), 3 * FG_STEP + 4, 2 * FG_STEP);
    let mut ab_full = W::default(); // 16 * n16: per chunk A_0..7 then B_8..15 at 2^10
    for half in 0..2 * n16 {
        let seg = ab_10.range(7 * half..7 * half + 7);
        let s7 = row_sums_w(&seg, 7);
        let last = p.add_const_r(&s7.neg(), one10);
        ab_full.extend(&seg);
        ab_full.extend(&last);
    }

    // ---- Round 5 mul_r: R16 `q_i = (p_{i,15} << 10) + sum_{j=0..7} B_j * (p_{i,8+j} - p_{i,15})` ----
    let (mut r16_bi, mut r16_pij_i, mut r16_pi15_i) = (Vec::with_capacity(56 * n16), Vec::with_capacity(56 * n16), Vec::with_capacity(56 * n16));
    for c in 0..n16 {
        for i in 0..8 {
            let base_p = 64 * c + 8 * i;
            for j in 0..7 {
                r16_bi.push(16 * c + 8 + j);
                r16_pij_i.push(base_p + j);
                r16_pi15_i.push(base_p + 7);
            }
        }
    }
    let prod5 = p.mul_r(&ab_full.gather(&r16_bi), &p16.gather(&r16_pij_i).sub(&p16.gather(&r16_pi15_i)));
    let r16_pi15_rows: Vec<usize> = (0..n16).flat_map(|c| (0..8).map(move |i| 64 * c + 8 * i + 7)).collect();
    let q16 = scale(&p16.gather(&r16_pi15_rows), s10).add(&row_sums_w(&prod5, 7)); // 8 * n16 at 2^34

    // ---- Round 6 mul_r + final trunc: R16 `m16_44 = (q_7 << 10) + sum_{i=0..7} A_i * (q_i - q_7)` ----
    let (mut r16_ai, mut r16_qi_i, mut r16_q7_i) = (Vec::with_capacity(7 * n16), Vec::with_capacity(7 * n16), Vec::with_capacity(7 * n16));
    for c in 0..n16 {
        for i in 0..7 {
            r16_ai.push(16 * c + i);
            r16_qi_i.push(8 * c + i);
            r16_q7_i.push(8 * c + 7);
        }
    }
    let prod6 = p.mul_r(&ab_full.gather(&r16_ai), &q16.gather(&r16_qi_i).sub(&q16.gather(&r16_q7_i)));
    let r16_q7_rows: Vec<usize> = (0..n16).map(|c| 8 * c + 7).collect();
    let m16_44 = scale(&q16.gather(&r16_q7_rows), s10).add(&row_sums_w(&prod6, 7));

    let fin = tv(p, &cat_w(&[&m2_44, &m4_44, &m8_44, &m16_44]), FX_MAX + 3 * FG_STEP + pl.kw + 4, 3 * FG_STEP);
    let o2 = fin.range(0..n2);
    let o4 = fin.range(n2..n2 + n4);
    let o8 = fin.range(n2 + n4..n2 + n4 + n8);
    let o16 = fin.range(n2 + n4 + n8..n2 + n4 + n8 + n16);
    assemble(o2, o4, o8, o16)
}

/// Compute authenticated row maxima `m` (at scale `2^fs`) across concatenated score segments `lens`
/// according to `pl.shift_mode` (`Ext2` active-MAC security, zero data-dependent aborts).
pub fn compute_row_max_rns(p: &mut Party, pl: &AttnPlan, z: &W, lens: &[usize], fs: u32) -> W {
    let mut lists: Vec<Vec<usize>> = Vec::with_capacity(lens.len());
    let mut at = 0;
    for &n in lens {
        lists.push((at..at + n).collect());
        at += n;
    }
    if !lists.iter().any(|l| l.len() > 1) {
        return z.gather(&lists.iter().map(|l| l[0]).collect::<Vec<_>>());
    }
    match pl.shift_mode {
        SoftmaxShiftMode::BinaryTournament => {
            let mut vals = z.clone();
            while lists.iter().any(|l| l.len() > 1) {
                let (mut ai, mut bi, mut carry) = (Vec::new(), Vec::new(), Vec::new());
                let mut shape: Vec<(usize, bool)> = Vec::with_capacity(lists.len());
                for l in &lists {
                    let np = l.len() / 2;
                    for k in 0..np {
                        ai.push(l[2 * k]);
                        bi.push(l[2 * k + 1]);
                    }
                    let odd = l.len() % 2 == 1;
                    if odd {
                        carry.push(l[l.len() - 1]);
                    }
                    shape.push((np, odd));
                }
                let (a, b) = (vals.gather(&ai), vals.gather(&bi));
                let d = a.sub(&b);
                let rl = spline_to(p, &pl.relu, &d, fs, fs + pl.kw + 1, 20, pl.kw + 1); // 2^20
                let mx = b.add(&scale(&rl, 1i128 << (fs - 20))); // 2^fs
                let np_total = ai.len();
                let mut next = mx;
                next.extend(&vals.gather(&carry));
                let (mut pi, mut ci) = (0, np_total);
                lists = shape
                    .iter()
                    .map(|&(np, odd)| {
                        let mut l: Vec<usize> = (pi..pi + np).collect();
                        pi += np;
                        if odd {
                            l.push(ci);
                            ci += 1;
                        }
                        l
                    })
                    .collect();
                vals = next;
            }
            vals.gather(&lists.iter().map(|l| l[0]).collect::<Vec<_>>())
        }
        mode => {
            // Downscale once from 2^fs -> 2^FX_MAX, run wide-arity tournament, then lift locally to 2^fs.
            let mut vals = tv(p, z, fs + pl.kw, fs - FX_MAX);
            while lists.iter().any(|l| l.len() > 1) {
                (vals, lists) = wide_max_step(p, pl, &vals, &lists, mode);
            }
            let m_low = vals.gather(&lists.iter().map(|l| l[0]).collect::<Vec<_>>());
            scale(&m_low, 1i128 << (fs - FX_MAX))
        }
    }
}

/// Input RMSNorm, projections (`AttnQ`, `AttnK`, `AttnV`, `AttnO`), q / k norms, partial RoPE, causal GQA softmax
/// attention against `cache`, sigmoid output gate, residual add.
pub fn run_attn_mixer_rns(p: &mut Party, w: &AttnLayer, x0: &Au2Ext, cache: &mut KvCache2, pos0: usize) -> Au2Ext {
    run_attn_mixer_with_backend(p, w, &W::from(x0), cache, pos0, None, &mut LocalShareMatmul).to_au2_ext()
}

/// [`run_attn_mixer_rns`] on an [`Aw`] with diagnostic [`Trace`] and local matmul backend.
pub fn run_attn_mixer_traced(p: &mut Party, w: &AttnLayer, x0: &W, cache: &mut KvCache2, pos0: usize, trace: Trace) -> W {
    run_attn_mixer_with_backend(p, w, x0, cache, pos0, trace, &mut LocalShareMatmul)
}

/// Full-attention mixer routing `q_proj`, `k_proj`, `v_proj`, and `o_proj` through `backend` (works for 27B `H_1024`,
/// 2B `H_512`, MTP `blk.64`, and synthetic configs).
pub fn run_attn_mixer_with_backend<B: ProjectionBackend<ZmExt2> + ?Sized>(
    p: &mut Party,
    w: &AttnLayer,
    x0: &W,
    cache: &mut KvCache2,
    pos0: usize,
    mut trace: Trace,
    backend: &mut B,
) -> W {
    let cfg = &w.cfg;
    let (d, nh, nkv, ahd, rot, theta, hb) = (
        cfg.hidden_size,
        cfg.num_attention_heads,
        cfg.num_key_value_heads,
        cfg.head_dim,
        cfg.rotary_dim,
        cfg.rope_theta,
        cfg.hadamard_block,
    );
    let gqa = nh / nkv;
    let qg_dim = cfg.attn_q_rows();
    let kv_dim = cfg.attn_kv_dim();
    let od = cfg.attn_o_dim();
    let frot = cfg.hadamard_frot();
    let fproj = FQK + frot + 16;
    let f_o_raw = FO + frot + 16;
    let sahd = (ahd as f64).sqrt();
    let sqrt_ahd_bits = ahd.trailing_zeros() / 2;
    let fs = 32 + sqrt_ahd_bits; // score scale: 36 for ahd=256, 35 for ahd=64

    let pl = &w.plan;
    assert_eq!(x0.len() % d, 0);
    let t = x0.len() / d;
    assert!(t > 0);
    assert_eq!(pos0, cache.len(), "attention positions must continue the cache");
    let tc = pos0 + t;
    assert!(tc <= pl.max_ctx, "context {tc} beyond the plan's {}", pl.max_ctx);
    let mut tr = |p: &mut Party, name: &str, frac: u32, v: &W| {
        if let Some(f) = trace.as_mut() {
            f(p, name, frac, v);
        }
    };

    // ---- input RMSNorm ----
    p.stage("attn_rmsnorm_in");
    let eps = w.cfg.rms_norm_eps;
    let fxn = pl.fxn;
    let xs = tv(p, x0, FX + 7, FX - fxn);
    let sq = p.square_r(&xs); // 2^(2 fxn)
    let ss = row_sums_w(&sq, d);
    let wv = p.add_const_r(&ss, ZmExt2::from_i128(qi(d as f64 * eps, 2 * fxn)));
    let y = rsqrt_wide_r(p, &pl.rs_in, &wv); // 2^(fy + in_c)
    let fxy = fxn + pl.rs_in.fy + pl.in_c;
    let prd = p.mul_rows_r(&xs, &y, d); // 2^fxy
    let prd = prd.lin(|v| linear::scale_cols::<Fp61>(v, &pl.ln_in), |v| linear::scale_cols::<Fm61>(v, &pl.ln_in)); // 2^(fxy + 8)
    let xn = tv(p, &prd, fxy + 8 + 7, fxy + 8 - FQK);
    tr(p, "xn", FQK, &xn);

    // ---- projections through ProjectionBackend seam ----
    p.stage("attn_proj");
    let desc_q = ProjDescriptor {
        layer: w.layer,
        kind: ProjKind::AttnQ,
        in_dim: d,
        out_dim: qg_dim,
        hadamard_block: hb,
        in_frac: FQK,
        out_frac: fproj,
        out_vb: fproj + 8,
        out_shift: 0,
    };
    let desc_k = ProjDescriptor {
        layer: w.layer,
        kind: ProjKind::AttnK,
        in_dim: d,
        out_dim: kv_dim,
        hadamard_block: hb,
        in_frac: FQK,
        out_frac: fproj,
        out_vb: fproj + 8,
        out_shift: 0,
    };
    let desc_v = ProjDescriptor {
        layer: w.layer,
        kind: ProjKind::AttnV,
        in_dim: d,
        out_dim: kv_dim,
        hadamard_block: hb,
        in_frac: FQK,
        out_frac: fproj,
        out_vb: fproj + 8,
        out_shift: 0,
    };
    let (qg, kr, vr) = backend.project_triple(p, desc_q, &w.q, desc_k, &w.k, desc_v, &w.v, &xn, t);

    let mut qkv_idx: Vec<usize> = Vec::with_capacity(t * (nh + 2 * nkv) * ahd);
    for r in 0..t {
        for h in 0..nh {
            qkv_idx.extend(r * qg_dim + h * 2 * ahd..r * qg_dim + h * 2 * ahd + ahd);
        }
    }
    let gate_idx: Vec<usize> = (0..t).flat_map(|r| (0..nh).flat_map(move |h| r * qg_dim + h * 2 * ahd + ahd..r * qg_dim + (h + 1) * 2 * ahd)).collect();
    let gate = qg.gather(&gate_idx); // t x od, (r, h, i)
    let mut qkv = qg.gather(&qkv_idx);
    qkv.extend(&kr);
    qkv.extend(&vr);
    tr(p, "gate", fproj, &gate);

    // ---- gate sigmoid ----
    p.stage("attn_gate_sigmoid");
    let sig = spline_to(p, &pl.sigmoid, &gate, fproj, fproj + pl.kg + 1, FO, 1); // 2^20
    tr(p, "sig", FO, &sig);

    // ---- q / k norms and partial RoPE ----
    p.stage("attn_qk_norm");
    let qkv16 = tv(p, &qkv, fproj + 8, fproj - FQK);
    let nq = t * nh * ahd;
    let nk = t * nkv * ahd;
    let qk16 = qkv16.range(0..nq + nk);
    let v16 = qkv16.range(nq + nk..nq + 2 * nk);
    let sq = p.square_r(&qk16); // 2^32
    let ss = row_sums_w(&sq, ahd);
    let wv = p.add_const_r(&ss, ZmExt2::from_i128(qi(ahd as f64 * eps, 2 * FQK)));
    let y = rsqrt_wide_r(p, &pl.rs_qk, &wv); // 2^(fy + qk_c)
    let prd = p.mul_rows_r(&qk16, &y, ahd); // 2^(16 + fy + qk_c)
    let fp = 16 + pl.rs_qk.fy + pl.qk_c + pl.fc;
    let mut rows: Vec<RopeRow> = Vec::with_capacity(t * (nh + nkv));
    for r in 0..t {
        for _h in 0..nh {
            rows.push(rope_row_cfg(pos0 + r, &w.q_norm, pl.fc, ahd, rot, theta));
        }
    }
    for r in 0..t {
        for _g in 0..nkv {
            rows.push(rope_row_cfg(pos0 + r, &w.k_norm, pl.fc, ahd, rot, theta));
        }
    }
    let rot_out = prd.lin(|v| rope_apply::<Fp61>(v, &rows), |v| rope_apply::<Fm61>(v, &rows)); // 2^fp
    let qkn = tv(p, &rot_out, fp + ceil_log2(sahd * 2.0f64.sqrt() * pl.norm_max), fp - FQK); // 2^16
    tr(p, "q", FQK, &qkn.range(0..nq));
    tr(p, "k", FQK, &qkn.range(nq..nq + nk));
    tr(p, "v", FQK, &v16);

    // ---- hand the new rows to the pair, append to the cache ----
    p.stage("attn_kv_append");
    let mut cat = qkn.clone();
    cat.extend(&v16);
    let cat = p.to_pair_r(&cat, DA);
    let qn = cat.range(0..nq);
    let kn = cat.range(nq..nq + nk);
    let vn = cat.range(nq + nk..nq + 2 * nk);
    match cache.mode {
        KvMode::Legacy => {
            for r in 0..t {
                for g in 0..nkv {
                    let o = (r * nkv + g) * ahd;
                    cache.k[g].extend(&kn.range(o..o + ahd));
                    cache.v[g].extend(&vn.range(o..o + ahd));
                }
            }
        }
        KvMode::Masked => {
            let rows_of = |x: &W, g: usize| x.gather(&(0..t).flat_map(|r| (r * nkv + g) * ahd..(r * nkv + g + 1) * ahd).collect::<Vec<_>>());
            let news: Vec<W> = (0..nkv).map(|g| rows_of(&kn, g)).chain((0..nkv).map(|g| rows_of(&vn, g))).collect();
            p.mask_append_a(DA, &news, &mut cache.mo);
        }
    }
    cache.len = tc;

    // ---- scores ----
    p.stage("attn_scores");
    let xs: Vec<W> = (0..nkv).map(|g| qn.gather(&(0..t).flat_map(|r| (0..gqa).flat_map(move |hh| (r * nh + g * gqa + hh) * ahd..(r * nh + g * gqa + hh + 1) * ahd)).collect::<Vec<_>>())).collect();
    let zs = match cache.mode {
        KvMode::Legacy => {
            let ys: Vec<W> = (0..nkv).map(|g| cache.k[g].gather(&(0..ahd * tc).map(|i| (i % tc) * ahd + i / tc).collect::<Vec<_>>())).collect();
            site_tamper(p, "attn_qk_open", "matmul_open", |p| p.matmul_pair_r(DA, &xs, &ys, gqa * t, ahd, tc, false))
        }
        KvMode::Masked => {
            let ks: Vec<&MaskedOperand<ZmExt2>> = cache.mo[..nkv].iter().collect();
            site_tamper(p, "attn_qk_open", "matmul_open", |p| p.matmul_masked_a(DA, &xs, &ks, gqa * t, ahd, tc, true))
        }
    };
    let lens: Vec<usize> = (0..t * nh).map(|rho| pos0 + rho / nh + 1).collect();
    let mut zflat = W::default();
    for z in &zs {
        zflat.extend(z);
    }
    let mut zidx = Vec::with_capacity(lens.iter().sum());
    for r in 0..t {
        for h in 0..nh {
            let (g, hh) = (h / gqa, h % gqa);
            let base = g * gqa * t * tc + (r * gqa + hh) * tc;
            zidx.extend(base..base + pos0 + r + 1);
        }
    }
    let z = zflat.gather(&zidx);
    tr(p, "s", fs, &z);

    // ---- secret row maximum: binary or wide-arity reduced-round tournament ----
    p.stage("attn_max");
    let m = compute_row_max_rns(p, pl, &z, &lens, fs);
    tr(p, "m", fs, &m);

    // ---- exponent ----
    p.stage("attn_exp");
    let row_of: Vec<usize> = lens.iter().enumerate().flat_map(|(rho, &n)| std::iter::repeat(rho).take(n)).collect();
    let xe = z.sub(&m.gather(&row_of)); // s - m at 2^fs
    let j = pl.exp_sq;
    let mut e = if j == 0 {
        spline_to(p, &pl.exp, &xe, fs, fs + pl.ke + 1, FE, 3)
    } else {
        spline_to(p, &pl.exp, &xe, fs + j, fs + pl.ke + 1, 24, 3)
    };
    for k in 0..j {
        let sq = p.square_r(&e); // 2^48
        e = tv(p, &sq, 48 + 6, if k + 1 == j { 48 - FE } else { 24 });
    }
    tr(p, "e", FE, &e);
    let s_sum = seg_sums(&e, &lens); // 2^20
    tr(p, "S", FE, &s_sum);

    // ---- reciprocal of the row sum ----
    p.stage("attn_recip");
    let rcp = recip(p, &pl.rs_s, &s_sum); // 2^FR
    tr(p, "r", FR, &rcp);

    // ---- E V ----
    p.stage("attn_av");
    let ep = p.to_pair_r(&e, DA);
    let mut es: Vec<W> = (0..nkv).map(|_| W::zeros(gqa * t * tc)).collect();
    let mut at = 0;
    for r in 0..t {
        for h in 0..nh {
            let (g, hh) = (h / gqa, h % gqa);
            let n = pos0 + r + 1;
            let base = (r * gqa + hh) * tc;
            es[g].v[base..base + n].copy_from_slice(&ep.v[at..at + n]);
            es[g].m[base..base + n].copy_from_slice(&ep.m[at..at + n]);
            at += n;
        }
    }
    let ou = match cache.mode {
        KvMode::Legacy => site_tamper(p, "attn_av_triple", "pcg_handoff", |p| p.matmul_pair_r(DA, &es, &cache.v, gqa * t, tc, ahd, false)),
        KvMode::Masked => {
            let vs: Vec<&MaskedOperand<ZmExt2>> = cache.mo[nkv..].iter().collect();
            site_tamper(p, "attn_av_triple", "pcg_handoff", |p| p.matmul_masked_a(DA, &es, &vs, gqa * t, tc, ahd, false))
        }
    };
    let mut o_idx = vec![0usize; t * od];
    let mut oflat = W::default();
    for x in &ou {
        oflat.extend(x);
    }
    for r in 0..t {
        for h in 0..nh {
            let (g, hh) = (h / gqa, h % gqa);
            for i in 0..ahd {
                o_idx[r * od + h * ahd + i] = g * gqa * t * ahd + (r * gqa + hh) * ahd + i;
            }
        }
    }
    let ou = oflat.gather(&o_idx); // (r, h, i)
    let sbits = ceil_log2(pl.max_ctx as f64 * 3.0);
    tr(p, "o_raw", 36, &ou);
    let ou16 = tv(p, &ou, 36 + sbits + 8, 20); // 2^16
    tr(p, "o_unnorm", 16, &ou16);

    // ---- normalization and gate ----
    p.stage("attn_gate");
    let gr = p.mul_rows_r(&sig, &rcp, ahd); // 2^(20 + FR)
    let gr = tv(p, &gr, FO + FR + 3, FO + FR - 32); // 2^32
    let o = p.mul_r(&ou16, &gr); // 2^48
    let gated = tv(p, &o, 48 + 9, 48 - FO); // 2^20
    tr(p, "gated", FO, &gated);

    // ---- o_proj (via ProjectionBackend) and residual ----
    p.stage("attn_out");
    let desc_o = ProjDescriptor {
        layer: w.layer,
        kind: ProjKind::AttnO,
        in_dim: od,
        out_dim: d,
        hadamard_block: hb,
        in_frac: FO,
        out_frac: FX,
        out_vb: f_o_raw + 7,
        out_shift: f_o_raw - FX,
    };
    let attn24 = backend.project(p, desc_o, &w.o, &gated, t);
    tr(p, "attn", FX, &attn24);
    let h1 = x0.add(&attn24);
    tr(p, "h1", FX, &h1);
    if p.fire("attn_kv_cache") {
        match cache.mode {
            KvMode::Legacy => cache.k[0].v[0] = ZmExt2::add(cache.k[0].v[0], ZmExt2::from_i128(TAMPER_DELTA as i128)),
            KvMode::Masked => cache.mo[0].shift_mask_share(TAMPER_DELTA as i128),
        }
    }
    p.stage("attn_done");
    h1
}

#[cfg(test)]
mod tests {
    use crate::model::{cosine, embed_rows_from, reference_forward, Layer0, D};
    use super::*;
    use dark_3pc_core::net::{Link, Mesh, Stream};
    use dark_nonlin::rns_trunc::{crt_centered, p61_inv_mod_m61};
    use dark_nonlin::turboshake::turboshake128;
    use std::panic::{catch_unwind, AssertUnwindSafe};
    use std::path::PathBuf;
    use std::sync::{Arc, OnceLock};

    // ---------------------------------------------------------------------------------------------------------------
    // The f64 reference against a literal transcription of the mlx code path
    // ---------------------------------------------------------------------------------------------------------------

    /// `Qwen3NextAttention.__call__` after the projections, transcribed literally: `nn.RMSNorm` per head, `nn.RoPE(64,
    /// traditional=False)` as `x * cos + rotate_half(x) * sin` on the first 64 dimensions with `freqs` concatenated
    /// twice, `repeat_kv` for GQA, scores with an additive `-inf` causal mask, `softmax` as `exp / sum exp`.
    fn attn_core_hf(q_raw: &[f64], k_raw: &[f64], v: &[f64], qn: &[f32], kn: &[f32], t: usize) -> Vec<f64> {
        let norm = |x: &[f64], w: &[f32]| -> Vec<f64> {
            let ms = x.iter().map(|a| a * a).sum::<f64>() / x.len() as f64;
            x.iter().zip(w).map(|(a, &g)| g as f64 * (a / (ms + 1e-6).sqrt())).collect()
        };
        let rope = |x: &[f64], pos: usize| -> Vec<f64> {
            let half = ROT / 2;
            let freqs: Vec<f64> = (0..half).map(|i| 1.0 / THETA.powf((2 * i) as f64 / ROT as f64)).collect();
            let emb: Vec<f64> = freqs.iter().chain(freqs.iter()).map(|f| pos as f64 * f).collect();
            let rot_half: Vec<f64> = (0..ROT).map(|i| if i < half { -x[i + half] } else { x[i - half] }).collect();
            let mut out = x.to_vec();
            for i in 0..ROT {
                out[i] = x[i] * emb[i].cos() + rot_half[i] * emb[i].sin();
            }
            out
        };
        let qh = |r: usize, h: usize| rope(&norm(&q_raw[(r * NH + h) * AHD..(r * NH + h + 1) * AHD], qn), r);
        let kh = |r: usize, g: usize| rope(&norm(&k_raw[(r * NKV + g) * AHD..(r * NKV + g + 1) * AHD], kn), r);
        let mut out = vec![0f64; t * OD];
        for h in 0..NH {
            // repeat_kv: query head h reads kv head h // n_rep.
            let g = h / (NH / NKV);
            for r in 0..t {
                let q = qh(r, h);
                let scores: Vec<f64> = (0..t).map(|j| if j > r { f64::NEG_INFINITY } else { q.iter().zip(&kh(j, g)).map(|(a, b)| a * b).sum::<f64>() * (AHD as f64).powf(-0.5) }).collect();
                let ex: Vec<f64> = scores.iter().map(|s| s.exp()).collect();
                let z: f64 = ex.iter().sum();
                for j in 0..t {
                    for i in 0..AHD {
                        out[r * OD + h * AHD + i] += ex[j] / z * v[j * KVD + g * AHD + i];
                    }
                }
            }
        }
        out
    }

    #[test]
    fn attn_rns_reference_matches_hf_formula() {
        let t = 7;
        let mut s = Stream::new(&[3u8; 32], "attn/ref", 0);
        let mut unif = |n: usize, sd: f64| -> Vec<f64> { (0..n).map(|_| ((s.below(1 << 20) as f64 / (1u64 << 20) as f64) - 0.5) * 3.46 * sd).collect() };
        let q_raw = unif(t * NH * AHD, 2.0);
        let k_raw = unif(t * KVD, 2.0);
        let v = unif(t * KVD, 1.0);
        let qn: Vec<f32> = unif(AHD, 1.0).iter().map(|x| (1.0 + x) as f32).collect();
        let kn: Vec<f32> = unif(AHD, 1.0).iter().map(|x| (1.0 + x) as f32).collect();
        let (_, _, sc, _, p, _, o) = attn_core_f64(&q_raw, &k_raw, &v, &qn, &kn, t);
        let o_hf = attn_core_hf(&q_raw, &k_raw, &v, &qn, &kn, t);
        let err = o.iter().zip(&o_hf).map(|(a, b)| (a - b).abs()).fold(0.0, f64::max);
        assert!(err < 1e-9, "reference and mlx transcription differ by {err}");
        // The inputs exercise the softmax: some row is far from uniform, and the scores are not small.
        assert!(p.iter().cloned().fold(0.0, f64::max) > 0.5, "flat softmax: the comparison would not see a weight error");
        assert!(sc.iter().map(|x| x.abs()).fold(0.0, f64::max) > 2.0);
        eprintln!("reference vs mlx transcription: max |diff| {err:.2e} over {} outputs", o.len());
    }

    /// The site builders' Newton counts are what the `f64` iteration from the table's seeds needs to meet `2^-21` on the
    /// whole range (`rsqrt` and reciprocal sites).
    #[test]
    fn attn_rns_rsqrt_sites_converge() {
        for (lo, hi) in [(0.25, 4096.0 * 2.8), (2f64.powi(-8), 1e5), (1.0 / 16.0, 4096.0 * 64.0)] {
            let s = rsqrt_site(lo, hi, 20, 20);
            let n = newton_steps(&s.table, lo, hi, (2f64).powi(-21));
            assert_eq!(n, s.newton);
            assert!(n > 0);
            eprintln!("rsqrt site [{lo}, {hi}]: {n} Newton steps, y below 2^{}", s.y_int_bits);
        }
        for ctx in [64usize, 4096] {
            let hi = ctx as f64 * 2.8;
            let s = recip_site(0.25, hi);
            assert_eq!(recip_steps(&s.table, 0.25, hi, (2f64).powi(-21)), Some(s.newton));
            eprintln!("reciprocal site [0.25, {hi}]: {} Newton steps", s.newton);
        }
    }

    // ---------------------------------------------------------------------------------------------------------------
    // Model inputs
    // ---------------------------------------------------------------------------------------------------------------

    fn model_dir() -> PathBuf {
        std::env::var("BONSAI27B_DIR").map(PathBuf::from).unwrap_or_else(|_| PathBuf::from(std::env::var("HOME").unwrap_or_default()).join("hfhss/models/Ternary-Bonsai-2.5-27B"))
    }

    fn shard() -> &'static SafetensorsShard {
        static S: OnceLock<SafetensorsShard> = OnceLock::new();
        S.get_or_init(|| {
            let p = model_dir().join("model.safetensors");
            SafetensorsShard::open(&p).unwrap_or_else(|e| panic!("the full checkpoint {} is required: {e}", p.display()))
        })
    }

    fn layer3() -> Arc<AttnLayer> {
        static L: OnceLock<Arc<AttnLayer>> = OnceLock::new();
        L.get_or_init(|| Arc::new(AttnLayer::load(shard(), 3).expect("layer 3"))).clone()
    }

    /// The prompt's token ids (chat template of `model::PROMPT`, 48 tokens), `n` of them; past the prompt, the tokens of
    /// a fixed continuation (`CONTINUATION`) stand for the decoded ones.
    fn prompt_ids(n: usize) -> Vec<u32> {
        const CONTINUATION: &str = "Each custodian holds only a share";
        let tok = hfhss_benches::qwen35_bridge::QwenBpeTokenizer::from_file(&model_dir().join("tokenizer.json")).expect("tokenizer.json in the model dir");
        let mut ids = tok.encode_with_specials(&crate::model::chat_render(None, crate::model::PROMPT)).unwrap();
        ids.extend(tok.encode(CONTINUATION).unwrap());
        assert!(ids.len() >= n, "prompt and continuation have {} tokens", ids.len());
        ids[..n].to_vec()
    }

    /// The true layer-3 input of the prompt's first `n` tokens: embeddings through the `f64` references of layers 0..2.
    fn layer3_input(n: usize) -> Vec<f32> {
        static C: OnceLock<std::sync::Mutex<Vec<(usize, Vec<f32>)>>> = OnceLock::new();
        let c = C.get_or_init(Default::default);
        if let Some((_, x)) = c.lock().unwrap().iter().find(|e| e.0 == n) {
            return x.clone();
        }
        let mut x = embed_rows_from(shard(), &prompt_ids(n)).unwrap();
        for i in 0..3 {
            x = reference_forward(&Layer0::load_layer(shard(), i).unwrap(), &x, n).y;
        }
        c.lock().unwrap().push((n, x.clone()));
        x
    }

    // ---------------------------------------------------------------------------------------------------------------
    // Three custodians
    // ---------------------------------------------------------------------------------------------------------------

    fn seed(tag: &str, i: usize, j: usize) -> [u8; 32] {
        let mut h = [0u8; 32];
        turboshake128(format!("attn-rns/{tag}/{}/{}", i.min(j), i.max(j)).as_bytes(), 0x1F, &mut h);
        h
    }

    /// Three custodians in threads over a temp-dir mesh (as `ringmpc`'s harness). Per custodian: `body`'s result (`None`
    /// on a panic, i.e. an abort).
    fn three<T: Send + 'static>(tag: &str, cfg: impl Fn(&mut Party) + Send + Sync + Clone + 'static, body: impl Fn(&mut Party) -> T + Send + Sync + Clone + 'static) -> Vec<Option<T>> {
        let prev = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            let msg = info.payload().downcast_ref::<String>().cloned().unwrap_or_default();
            if !msg.contains("MAC check with custodian") {
                prev(info);
            }
        }));
        let dir = std::env::temp_dir().join(format!("attn-rns-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let listener = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
        let client = std::thread::spawn(move || {
            let mut links: Vec<Link> = (0..3).map(|_| Link::new(listener.accept().unwrap().0).unwrap()).collect();
            for l in links.iter_mut() {
                while l.recv().is_ok() {}
            }
        });
        let tag = tag.to_string();
        let hs: Vec<_> = (0..3)
            .map(|id| {
                let (dir, tag, body, cfg) = (dir.clone(), tag.clone(), body.clone(), cfg.clone());
                std::thread::spawn(move || {
                    let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed(&tag, id, j) });
                    let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, seed(&tag, id, id + 10));
                    cfg(&mut p);
                    catch_unwind(AssertUnwindSafe(|| {
                        let r = body(&mut p);
                        p.flush();
                        r
                    }))
                    .ok()
                })
            })
            .collect();
        let per: Vec<_> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        client.join().unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::panic::take_hook();
        per
    }

    /// Custodian 0's real inputs at `2^24`, authenticated (`auth3`).
    fn input(p: &mut Party, x: &[f32]) -> W {
        let mine: Vec<(u64, u64)> = x.iter().map(|&v| if p.id == 0 { ZmExt2::from_i128(qi(v as f64, FX)) } else { ZmExt2::zero() }).collect();
        p.auth3_r::<ZmExt2>(&mine)
    }

    /// Open `x` to custodians 0 and 1 (dealer 2), MAC-checked in both planes, as real values at `2^frac`.
    fn open(p: &mut Party, x: &W, frac: u32) -> Option<Vec<f64>> {
        let (z, mz) = p.open_any_r::<ZmExt2>(2, x, "attn_trace");
        if p.id == 2 {
            return None;
        }
        p.record_r::<ZmExt2>(2, &z, &mz);
        let pinv = p61_inv_mod_m61();
        Some(z.iter().map(|&(a, b)| crt_centered(a, b, pinv) as f64 / (2f64).powi(frac as i32)).collect())
    }

    type Opened = Vec<(String, Vec<f64>)>;

    /// One mixer call with every intermediate opened to custodians 0 and 1 (custodian 2 records nothing).
    fn traced(p: &mut Party, w: &AttnLayer, x: &W, cache: &mut KvCache2, pos0: usize, out: &mut Opened) -> W {
        let mut f = |p: &mut Party, name: &str, frac: u32, v: &W| {
            if let Some(o) = open(p, v, frac) {
                out.push((name.to_string(), o));
            }
        };
        run_attn_mixer_traced(p, w, x, cache, pos0, Some(&mut f))
    }

    fn get<'a>(o: &'a Opened, name: &str) -> &'a [f64] {
        &o.iter().rev().find(|e| e.0 == name).unwrap_or_else(|| panic!("no trace {name}")).1
    }

    fn maxerr(a: &[f64], b: &[f64]) -> f64 {
        assert_eq!(a.len(), b.len());
        a.iter().zip(b).map(|(x, y)| (x - y).abs()).fold(0.0, f64::max)
    }

    fn cos64(a: &[f64], b: &[f64]) -> f64 {
        let fa: Vec<f32> = a.iter().map(|&x| x as f32).collect();
        let fb: Vec<f32> = b.iter().map(|&x| x as f32).collect();
        cosine(&fa, &fb)
    }

    /// Rows `r0..r0 + t` of a `width`-wide reference matrix.
    fn rows(v: &[f64], width: usize, r0: usize, t: usize) -> Vec<f64> {
        v[r0 * width..(r0 + t) * width].to_vec()
    }

    /// The scores (or weights) of rows `(r, h)`, `r in r0..r0 + t`, from a reference over positions `0..r0 + t`.
    fn score_rows(v: &[f64], r0: usize, t: usize) -> Vec<f64> {
        let mut out = Vec::new();
        let mut at = 0;
        for r in 0..r0 + t {
            for _h in 0..NH {
                if r >= r0 {
                    out.extend_from_slice(&v[at..at + r + 1]);
                }
                at += r + 1;
            }
        }
        out
    }

    /// Per intermediate: cosine and max error of the opened values against the reference, rows `r0..r0 + t`. Returns
    /// the report lines, the worst row's `l1` weight error over its stated bound, and the cosine of `attn`.
    fn compare(w: &AttnLayer, o: &Opened, rf: &AttnRef, r0: usize, t: usize) -> (Vec<String>, f64, f64) {
        let mut lines = Vec::new();
        let line = |name: &str, got: &[f64], want: &[f64]| -> String { format!("{name:>9}: cos {:.9}  max|err| {:.3e}  max|ref| {:.3e}", cos64(got, want), maxerr(got, want), want.iter().map(|x| x.abs()).fold(0.0, f64::max)) };
        lines.push(line("xn", get(o, "xn"), &rows(&rf.xn, D, r0, t)));
        lines.push(line("gate", get(o, "gate"), &rows(&rf.gate, OD, r0, t)));
        let sig_ref: Vec<f64> = rows(&rf.gate, OD, r0, t).iter().map(|&g| sigmoid(g)).collect();
        lines.push(line("sigmoid", get(o, "sig"), &sig_ref));
        lines.push(line("q", get(o, "q"), &rows(&rf.q, NH * AHD, r0, t)));
        lines.push(line("k", get(o, "k"), &rows(&rf.k, KVD, r0, t)));
        lines.push(line("v", get(o, "v"), &rows(&rf.v, KVD, r0, t)));
        lines.push(line("s", get(o, "s"), &score_rows(&rf.s, r0, t)));
        lines.push(line("m", get(o, "m"), &rf.smax[r0 * NH..(r0 + t) * NH]));
        // e, S, r and the weights against the protocol's own scores s and shift m: what the softmax gates compute from
        // their input (softmax is shift-invariant). The end-to-end weight error against the reference is reported too.
        let (s_ref, m) = (get(o, "s").to_vec(), get(o, "m").to_vec());
        let lens: Vec<usize> = (0..t * NH).map(|rho| r0 + rho / NH + 1).collect();
        let mut e_ref = Vec::new();
        let mut at = 0;
        for (rho, &n) in lens.iter().enumerate() {
            e_ref.extend(s_ref[at..at + n].iter().map(|&s| (s - m[rho]).exp()));
            at += n;
        }
        lines.push(line("e", get(o, "e"), &e_ref));
        let mut s_sum_ref = Vec::new();
        let mut at = 0;
        for &n in &lens {
            s_sum_ref.push(e_ref[at..at + n].iter().sum::<f64>());
            at += n;
        }
        lines.push(line("S", get(o, "S"), &s_sum_ref));
        lines.push(line("r", get(o, "r"), &s_sum_ref.iter().map(|s| 1.0 / s).collect::<Vec<_>>()));
        // The weights the output uses, w^ = e r, per row (l1): against softmax(s) of the protocol's scores (the gate's
        // bound) and against the reference softmax (end to end).
        let (e, rc) = (get(o, "e"), get(o, "r"));
        let p_ref = score_rows(&rf.p, r0, t);
        let (mut worst, mut worst_ratio, mut worst_e2e) = (0f64, 0f64, 0f64);
        let mut at = 0;
        for (rho, &n) in lens.iter().enumerate() {
            let w_own: Vec<f64> = (0..n).map(|j| e_ref[at + j] / s_sum_ref[rho]).collect();
            let l1: f64 = (0..n).map(|j| (e[at + j] * rc[rho] - w_own[j]).abs()).sum();
            worst = worst.max(l1);
            worst_ratio = worst_ratio.max(l1 / w.plan.weight_l1_bound(n));
            worst_e2e = worst_e2e.max((0..n).map(|j| (e[at + j] * rc[rho] - p_ref[at + j]).abs()).sum::<f64>());
            at += n;
        }
        lines.push(format!("  weights: max_row l1 vs softmax(s) {worst:.3e} (ratio to the stated bound {worst_ratio:.3}); vs the reference softmax {worst_e2e:.3e}"));
        let ou = get(o, "o_unnorm");
        let o_norm: Vec<f64> = ou.iter().enumerate().map(|(i, &x)| x * rc[i / AHD]).collect();
        lines.push(line("o", &o_norm, &rows(&rf.o, OD, r0, t)));
        lines.push(line("gated", get(o, "gated"), &rows(&rf.gated, OD, r0, t)));
        lines.push(line("attn", get(o, "attn"), &rows(&rf.attn, D, r0, t)));
        lines.push(line("h1", get(o, "h1"), &rows(&rf.h1, D, r0, t)));
        let ca = cos64(get(o, "attn"), &rows(&rf.attn, D, r0, t));
        // End-to-end tolerances against the reference (the layer-3 runs measure 2.7e-3 on s, 2.0e-3 on attn and h1).
        for (name, got, want) in [("s", get(o, "s").to_vec(), score_rows(&rf.s, r0, t)), ("attn", get(o, "attn").to_vec(), rows(&rf.attn, D, r0, t)), ("h1", get(o, "h1").to_vec(), rows(&rf.h1, D, r0, t))] {
            let e = maxerr(&got, &want);
            assert!(e < 1e-2, "{name}: max |err| {e} against the reference");
        }
        (lines, worst_ratio, ca)
    }

    // ---------------------------------------------------------------------------------------------------------------
    // Layer 3
    // ---------------------------------------------------------------------------------------------------------------

    /// The plan of layer 3 and the reference statistics of the true layer-3 input of the 48-token prompt: every window
    /// of the module doc holds on it (the public bounds by construction, the input norm's calibrated window measured).
    #[test]
    #[ignore = "reads Ternary-Bonsai-2.5-27B model.safetensors: run with --ignored"]
    fn attn_rns_calibration() {
        let w = layer3();
        let pl = &w.plan;
        let t = 48;
        let x = layer3_input(t);
        let rf = attn_reference(&w, &x, t);
        let amax = |v: &[f64]| v.iter().map(|x| x.abs()).fold(0.0, f64::max);
        let nrm2: Vec<f64> = x.chunks(D).map(|r| r.iter().map(|&v| (v as f64).powi(2)).sum()).collect();
        let (n_lo, n_hi) = (nrm2.iter().cloned().fold(f64::INFINITY, f64::min), nrm2.iter().cloned().fold(0.0, f64::max));
        eprintln!("layer 3 plan: B {:.2} (max|q_norm| {:.3}, max|k_norm| {:.3}), relu window 2^{}, exp window 2^{} with {} squarings (table error {:.2e}), tournament error <= {:.3e}", pl.score_bound, w.q_norm.iter().map(|g| g.abs()).fold(0.0, f32::max), w.k_norm.iter().map(|g| g.abs()).fold(0.0, f32::max), pl.kw, pl.ke, pl.exp_sq, pl.exp_err, pl.max_err);
        eprintln!("  public bounds (reported): |gate| {:.2}, |q_h|^2 {:.3e}; sigmoid window 2^{}; Newton steps: in {}, qk {}, 1/S {}", pl.gate_bound, pl.qk_ss_bound, pl.kg, pl.rs_in.newton, pl.rs_qk.newton, pl.rs_s.newton);
        eprintln!("  mean q_norm {:.3}, mean k_norm {:.3}, mean ln_in {:.3}", w.q_norm.iter().sum::<f32>() / AHD as f32, w.k_norm.iter().sum::<f32>() / AHD as f32, w.ln_in.iter().sum::<f32>() / D as f32);
        let xn: Vec<f32> = rf.xn.iter().map(|&v| v as f32).collect();
        let qg = apply_proj_r_f32(&w.q, &w.q_scales, &xn, t, w.cfg.hadamard_block);
        let kr = apply_proj_r_f32(&w.k, &w.k_scales, &xn, t, w.cfg.hadamard_block);
        let vr = apply_proj_r_f32(&w.v, &w.v_scales, &xn, t, w.cfg.hadamard_block);
        let mut qss = Vec::new();
        for r in 0..t {
            for h in 0..NH {
                qss.push(qg[r * QG + h * 2 * AHD..r * QG + h * 2 * AHD + AHD].iter().map(|&v| (v as f64).powi(2)).sum::<f64>());
            }
            for g in 0..NKV {
                qss.push(kr[r * KVD + g * AHD..r * KVD + (g + 1) * AHD].iter().map(|&v| (v as f64).powi(2)).sum::<f64>());
            }
        }
        let qmax = qg.iter().chain(&kr).chain(&vr).map(|v| v.abs() as f64).fold(0.0, f64::max);
        let spread: f64 = {
            let mut at = 0;
            let mut worst = 0f64;
            for r in 0..t {
                for h in 0..NH {
                    let row = &rf.s[at..at + r + 1];
                    worst = worst.max(rf.smax[r * NH + h] - row.iter().cloned().fold(f64::INFINITY, f64::min));
                    at += r + 1;
                }
            }
            worst
        };
        eprintln!("  |x0| max {:.3}, |x0|^2 in [{n_lo:.3}, {n_hi:.3}], |xn| max {:.3}", x.iter().map(|v| v.abs()).fold(0.0, f32::max), amax(&rf.xn));
        eprintln!("  |q|,|k|,|v| raw max {qmax:.3}, |q_h|^2 / |k_g|^2 in [{:.3e}, {:.3e}], |gate| max {:.3}", qss.iter().cloned().fold(f64::INFINITY, f64::min), qss.iter().cloned().fold(0.0, f64::max), amax(&rf.gate));
        eprintln!("  scores: max|s| {:.3}, row max in [{:.3}, {:.3}], widest row spread {spread:.3}; S in [{:.3}, {:.3}]", amax(&rf.s), rf.smax.iter().cloned().fold(f64::INFINITY, f64::min), rf.smax.iter().cloned().fold(f64::NEG_INFINITY, f64::max), rf.ssum.iter().cloned().fold(f64::INFINITY, f64::min), rf.ssum.iter().cloned().fold(0.0, f64::max));
        eprintln!("  |v| max {:.3}, |o| max {:.3}, |gated| max {:.3}, |attn| max {:.3}, |h1| max {:.3}", amax(&rf.v), amax(&rf.o), amax(&rf.gated), amax(&rf.attn), amax(&rf.h1));
        // Public bounds hold.
        assert!(amax(&rf.s) <= pl.score_bound, "a score beyond B");
        assert!(amax(&rf.gate) <= pl.gate_bound, "a gate beyond its public bound");
        assert!(qss.iter().all(|&v| v <= pl.qk_ss_bound));
        // The calibration the plan was built from covers the measured values (its margins come on top).
        let cal = pl.cal;
        let (q_lo, q_hi) = (qss.iter().cloned().fold(f64::INFINITY, f64::min), qss.iter().cloned().fold(0.0, f64::max));
        assert!(n_lo >= cal.x_ss.0 && n_hi <= cal.x_ss.1, "|x0|^2 in [{n_lo}, {n_hi}] outside the calibration {:?}", cal.x_ss);
        assert!(q_lo >= cal.qk_ss.0 && q_hi <= cal.qk_ss.1, "|q_h|^2 in [{q_lo}, {q_hi}] outside the calibration {:?}", cal.qk_ss);
        assert!(amax(&rf.gate) <= cal.gate, "|gate| {} beyond the calibration {}", amax(&rf.gate), cal.gate);
        assert!(qmax < 256.0 && amax(&rf.xn) < 128.0 && amax(&rf.attn) < 128.0 && amax(&rf.v) < 256.0, "a declared truncation bound fails");
        assert!(x.iter().all(|v| v.abs() < 128.0));
    }

    /// The mixer on real layer-3 weights and the true layer-3 input of the prompt's first `T` tokens against the `f64`
    /// reference, every intermediate.
    #[test]
    #[ignore = "reads Ternary-Bonsai-2.5-27B model.safetensors: run with --ignored"]
    fn attn_rns_mixer_matches_reference_layer3() {
        let t = 6;
        let w = layer3();
        let x = layer3_input(t);
        let rf = attn_reference(&w, &x, t);
        let (wc, xc) = (w.clone(), x.clone());
        let r = three("mix", |_| {}, move |p| {
            let xa = input(p, &xc);
            let mut cache = KvCache2::new();
            let mut o = Opened::new();
            traced(p, &wc, &xa, &mut cache, 0, &mut o);
            (p.id != 2).then_some(o)
        });
        let o = r[0].as_ref().expect("custodian 0 aborted").as_ref().unwrap();
        let (lines, ratio, ca) = compare(&w, o, &rf, 0, t);
        for l in &lines {
            eprintln!("{l}");
        }
        assert!(ratio <= 1.0, "weights beyond the stated l1 bound (ratio {ratio})");
        assert!(ca > 0.9999, "attn cosine {ca}");
    }

    /// Prefill of `T` then decode of one token gives the same last row as a prefill of `T + 1` (same weights, same
    /// input), within the two runs' distances to the reference; both against the reference.
    #[test]
    #[ignore = "reads Ternary-Bonsai-2.5-27B model.safetensors: run with --ignored"]
    fn attn_rns_decode_equals_prefill() {
        let t = 5;
        let w = layer3();
        let x = layer3_input(t + 1);
        let rf = attn_reference(&w, &x, t + 1);
        let (wc, xc) = (w.clone(), x.clone());
        let r = three("dec", |_| {}, move |p| {
            let xa = input(p, &xc);
            let mut c1 = KvCache2::new();
            let mut o1 = Opened::new();
            traced(p, &wc, &xa.range(0..t * D), &mut c1, 0, &mut o1);
            let mut od = Opened::new();
            traced(p, &wc, &xa.range(t * D..(t + 1) * D), &mut c1, t, &mut od);
            assert_eq!(c1.len(), t + 1);
            let mut c2 = KvCache2::new();
            let mut o2 = Opened::new();
            traced(p, &wc, &xa, &mut c2, 0, &mut o2);
            (p.id != 2).then_some((od, o2))
        });
        let (od, o2) = r[0].as_ref().expect("custodian 0 aborted").as_ref().unwrap();
        let (ld, rd, cd) = compare(&w, od, &rf, t, 1);
        eprintln!("decode of token {t} after a {t}-token prefill:");
        for l in &ld {
            eprintln!("{l}");
        }
        let h_dec = get(od, "h1");
        let h_pre = &get(o2, "h1")[t * D..];
        let a_dec = get(od, "attn");
        let a_pre = &get(o2, "attn")[t * D..];
        let ref_last = rows(&rf.attn, D, t, 1);
        let (e_dec, e_pre, e_dp) = (maxerr(a_dec, &ref_last), maxerr(a_pre, &ref_last), maxerr(a_dec, a_pre));
        eprintln!("last row attn: decode vs reference {e_dec:.3e}, prefill vs reference {e_pre:.3e}, decode vs prefill {e_dp:.3e} (cos {:.9}); h1 decode vs prefill {:.3e}", cos64(a_dec, a_pre), maxerr(h_dec, h_pre));
        assert!(rd <= 1.0 && cd > 0.9999);
        assert!(cos64(a_dec, a_pre) > 0.9999);
        // The cache read by the decode is the prefill's own K and V: the decode's keys equal the T + 1 prefill's keys.
        let k_dec = get(od, "k");
        let k_pre = &get(o2, "k")[t * KVD..];
        assert!(maxerr(k_dec, k_pre) < 1e-3, "the decode's new key differs from the prefill's");
    }

    /// Scenario of the deviation suite: a 3-token prefill then a 1-token decode; everything opened, in order.
    fn deviate(tag: &str, class: &'static str, who: usize, weaken: &'static str) -> Option<Opened> {
        let w = layer3();
        let x = layer3_input(4);
        let r = three(
            tag,
            move |p: &mut Party| {
                if p.id == who {
                    p.tamper = Some(class.into());
                }
                match weaken {
                    "mac" => p.checks.mac = false,
                    "sacrifice" => p.checks.sacrifice = false,
                    _ => {}
                }
            },
            move |p| {
                let xa = input(p, &x);
                let mut c = KvCache2::new();
                let mut o = Opened::new();
                traced(p, &w, &xa.range(0..3 * D), &mut c, 0, &mut o);
                o.push(("decode".into(), Vec::new()));
                traced(p, &w, &xa.range(3 * D..4 * D), &mut c, 3, &mut o);
                o
            },
        );
        match (&r[0], &r[1], &r[2]) {
            (Some(a), Some(_), Some(_)) => Some(a.clone()),
            _ => None,
        }
    }

    /// The attention-specific sites: a wrong share in the `QK^T` opening (`matmul_open` there, by the lead evaluator), a
    /// bad matrix product share in the checked PCG handoff of `E V`, a wrong KV-cache share carried to the next token
    /// (an evaluator's stored key share). The real checker aborts; with the targeted check off the run completes and an
    /// opened value differs from the honest run with the same seeds.
    #[test]
    #[ignore = "reads Ternary-Bonsai-2.5-27B model.safetensors: run with --ignored"]
    fn attn_rns_rejects_deviations_that_the_weakened_checker_accepts() {
        let honest = deviate("dev", "none", 9, "").expect("the honest run aborted");
        let split = honest.iter().position(|e| e.0 == "decode").unwrap();
        assert!(deviate("dev", "attn_av_triple", DA, "").is_none(), "invalid PCG product handoff accepted");
        for (class, who, weaken) in [("attn_qk_open", (DA + 1) % 3, "mac"), ("attn_kv_cache", (DA + 1) % 3, "mac")] {
            assert!(deviate("dev", class, who, "").is_none(), "{class} by {who}: the real checker did not abort");
            let weak = deviate("dev", class, who, weaken).unwrap_or_else(|| panic!("{class}: the weakened checker ({weaken} off) aborted"));
            let moved: Vec<(usize, &str)> = honest.iter().zip(&weak).enumerate().filter(|(_, (h, w))| h.1 != w.1).map(|(i, (h, _))| (i, h.0.as_str())).collect();
            assert!(!moved.is_empty(), "{class}: the weakened run equals the honest one");
            eprintln!("{class} by custodian {who}: real checker aborts; {weaken} off accepts, moved values {:?}", moved.iter().map(|m| m.1).collect::<Vec<_>>());
            if class == "attn_kv_cache" {
                // Carried: the call that made the deviation is untouched; the next token's scores move.
                assert!(moved.iter().all(|m| m.0 > split), "the cache deviation changed the call that made it");
                assert_eq!(moved[0].1, "s");
            }
            if class == "attn_qk_open" {
                assert_eq!(moved[0].1, "s");
            }
        }
    }

    /// Bytes (online, offline, summed over the custodians) and rounds per stage for a 48-token prefill and one decode
    /// token on layer 3, with the accuracy of both against the reference.
    #[test]
    #[ignore = "reads Ternary-Bonsai-2.5-27B model.safetensors: run with --ignored"]
    fn attn_rns_cost_layer3_prefill48_decode1() {
        let t = 48;
        let w = layer3();
        let x = layer3_input(t + 1);
        let rf = attn_reference(&w, &x, t + 1);
        let (wc, xc) = (w.clone(), x.clone());
        type Snap = std::collections::BTreeMap<String, (u64, u64, u64)>;
        fn snap(p: &Party) -> Snap {
            p.net.stats.iter().map(|(k, s)| (k.clone(), (s.online_sent, s.offline_sent, s.rounds))).collect()
        }
        let r = three("cost", |_| {}, move |p| {
            let xa = input(p, &xc);
            p.stage("input");
            let s0 = snap(p);
            let d0 = p.rns_stat_dist;
            let mut c = KvCache2::new();
            let tp = std::time::Instant::now();
            let h_pre = run_attn_mixer_traced(p, &wc, &xa.range(0..t * D), &mut c, 0, None);
            let ms_pre = tp.elapsed().as_secs_f64() * 1e3;
            p.stage("between");
            let s1 = snap(p);
            let d1 = p.rns_stat_dist;
            let td = std::time::Instant::now();
            let h_dec = run_attn_mixer_traced(p, &wc, &xa.range(t * D..(t + 1) * D), &mut c, t, None);
            let ms_dec = td.elapsed().as_secs_f64() * 1e3;
            p.stage("after");
            let s2 = snap(p);
            let d2 = p.rns_stat_dist;
            let hp = open(p, &h_pre, FX);
            let hd = open(p, &h_dec, FX);
            (s0, s1, s2, d1 - d0, d2 - d1, ms_pre, ms_dec, hp, hd)
        });
        let res: Vec<_> = r.into_iter().map(|x| x.expect("a custodian aborted")).collect();
        let diff = |a: &Snap, b: &Snap| -> Snap {
            b.iter()
                .map(|(k, v)| {
                    let u = a.get(k).copied().unwrap_or_default();
                    (k.clone(), (v.0 - u.0, v.1 - u.1, v.2 - u.2))
                })
                .filter(|(k, v)| k.starts_with("attn") && (v.0 + v.1 + v.2) > 0)
                .collect()
        };
        let mut json = Vec::new();
        for (label, which) in [("prefill48", 0usize), ("decode1", 1)] {
            let mut tot: Snap = Default::default();
            for c in &res {
                let d = if which == 0 { diff(&c.0, &c.1) } else { diff(&c.1, &c.2) };
                for (k, v) in d {
                    let e = tot.entry(k).or_default();
                    e.0 += v.0;
                    e.1 += v.1;
                    e.2 = e.2.max(v.2);
                }
            }
            let (on, off, rounds) = tot.values().fold((0, 0, 0), |a, v| (a.0 + v.0, a.1 + v.1, a.2 + v.2));
            eprintln!("{label}: online {:.3} MB, offline {:.3} MB, rounds {rounds} (per stage the max over custodians), wall {:.1} ms (custodian 0; not a timing run)", on as f64 / 1e6, off as f64 / 1e6, if which == 0 { res[0].5 } else { res[0].6 });
            for (k, v) in &tot {
                eprintln!("  {k:<20} online {:>12} offline {:>12} rounds {:>4}", v.0, v.1, v.2);
            }
            let ntok = if which == 0 { t } else { 1 };
            eprintln!("  per token: {:.3} MB online+offline; rns_stat_dist added {:.3e} (custodian 0)", (on + off) as f64 / 1e6 / ntok as f64, if which == 0 { res[0].3 } else { res[0].4 });
            json.push(format!("\"{label}\":{{\"online_bytes\":{on},\"offline_bytes\":{off},\"rounds\":{rounds},\"stages\":{{{}}}}}", tot.iter().map(|(k, v)| format!("\"{k}\":[{},{},{}]", v.0, v.1, v.2)).collect::<Vec<_>>().join(",")));
        }
        let hp = res[0].7.as_ref().unwrap();
        let hd = res[0].8.as_ref().unwrap();
        let attn_pre: Vec<f64> = hp.iter().zip(&x[..t * D]).map(|(h, &x)| h - x as f64).collect();
        let attn_dec: Vec<f64> = hd.iter().zip(&x[t * D..]).map(|(h, &x)| h - x as f64).collect();
        let (cp, cd) = (cos64(&attn_pre, &rows(&rf.attn, D, 0, t)), cos64(&attn_dec, &rows(&rf.attn, D, t, 1)));
        eprintln!("accuracy: attn cos prefill {cp:.9} (max err {:.3e}), decode {cd:.9} (max err {:.3e})", maxerr(&attn_pre, &rows(&rf.attn, D, 0, t)), maxerr(&attn_dec, &rows(&rf.attn, D, t, 1)));
        eprintln!("ATTN_COST_JSON {{\"layer\":3,{},\"attn_cos_prefill\":{cp},\"attn_cos_decode\":{cd}}}", json.join(","));
        assert!(cp > 0.9999 && cd > 0.9999);
    }

    // ---------------------------------------------------------------------------------------------------------------
    // KV cache modes: masked-once rows against the whole-cache re-masking, on the mixer's own products
    // ---------------------------------------------------------------------------------------------------------------

    /// Pair-held authenticated copy of `vals` (custodian 0's input, `auth3`, handed to `DA`'s evaluators).
    fn pair_input(p: &mut Party, vals: &[(u64, u64)]) -> W {
        let mine: Vec<(u64, u64)> = if p.id == 0 { vals.to_vec() } else { vec![ZmExt2::zero(); vals.len()] };
        let w = p.auth3_r::<ZmExt2>(&mine);
        p.to_pair_r(&w, DA)
    }

    fn rand_vals(tag: &str, step: usize, n: usize) -> Vec<(u64, u64)> {
        let mut s = Stream::new(&[9u8; 32], tag, step as u64);
        (0..n).map(|_| ZmExt2::from_i128(s.below(1 << 16) as i128 - (1 << 15))).collect()
    }

    fn open_raw(p: &mut Party, x: &W) -> Vec<(u64, u64)> {
        let (z, mz) = p.open_any_r::<ZmExt2>(2, x, "kv_ab");
        if p.id != 2 {
            p.record_r::<ZmExt2>(2, &z, &mz);
        }
        z
    }

    type StageBytes = std::collections::BTreeMap<String, (u64, u64, u64)>;

    struct KvOut {
        /// Per step: the legacy and masked `QK^T` and `E V` outputs equal the plaintext products (custodian 0).
        legacy_ok: Vec<bool>,
        masked_ok: Vec<bool>,
        stages: StageBytes,
        stored: (usize, usize),
    }

    /// Preload `pre` rows (blocks of at most 64, appended to both stores without products), then one step per entry of
    /// `steps` (rows per step) through the paths on the same random pair-held operands: `QK^T` (`GQA t x AHD` by `AHD x Tc`)
    /// and `E V` (`GQA t x Tc` by `Tc x AHD`) per KV head, as the mixer calls them. Stages `L{i}` (legacy products), `A{i}`
    /// (masked append), `M{i}` (masked products); `legacy: false` skips the legacy path.
    fn kv_scenario(p: &mut Party, pre: usize, steps: &[usize], legacy: bool, who_shift: Option<usize>) -> KvOut {
        let mut lk: Vec<W> = vec![W::default(); NKV];
        let mut lv: Vec<W> = vec![W::default(); NKV];
        let mut mo: Vec<MaskedOperand<ZmExt2>> = (0..2 * NKV).map(|_| MaskedOperand::new(AHD)).collect();
        let (mut kp, mut vp): (Vec<Vec<(u64, u64)>>, Vec<Vec<(u64, u64)>>) = (vec![Vec::new(); NKV], vec![Vec::new(); NKV]);
        let mut out = KvOut { legacy_ok: Vec::new(), masked_ok: Vec::new(), stages: StageBytes::new(), stored: (0, 0) };
        let cat = |v: &[Vec<(u64, u64)>]| v.concat();
        // New rows `t` of every head under seed index `si`, pair-held and appended to the plaintext copy.
        #[allow(clippy::type_complexity)]
        let ingest = |p: &mut Party, si: usize, t: usize, lk: &mut Vec<W>, lv: &mut Vec<W>, kp: &mut Vec<Vec<(u64, u64)>>, vp: &mut Vec<Vec<(u64, u64)>>| -> (Vec<W>, Vec<W>) {
            let knew: Vec<Vec<(u64, u64)>> = (0..NKV).map(|g| rand_vals(&format!("k{g}"), si, t * AHD)).collect();
            let vnew: Vec<Vec<(u64, u64)>> = (0..NKV).map(|g| rand_vals(&format!("v{g}"), si, t * AHD)).collect();
            p.stage("kv_inputs");
            let kw = pair_input(p, &cat(&knew));
            let vw = pair_input(p, &cat(&vnew));
            let ksl: Vec<W> = (0..NKV).map(|g| kw.range(g * t * AHD..(g + 1) * t * AHD)).collect();
            let vsl: Vec<W> = (0..NKV).map(|g| vw.range(g * t * AHD..(g + 1) * t * AHD)).collect();
            for g in 0..NKV {
                kp[g].extend_from_slice(&knew[g]);
                vp[g].extend_from_slice(&vnew[g]);
                if legacy {
                    lk[g].extend(&ksl[g]);
                    lv[g].extend(&vsl[g]);
                }
            }
            (ksl, vsl)
        };
        let mut len = 0;
        let mut blk = 0;
        while len < pre {
            let t = (pre - len).min(64);
            let (ksl, vsl) = ingest(p, 1000 + blk, t, &mut lk, &mut lv, &mut kp, &mut vp);
            p.stage("kv_preload");
            let news: Vec<W> = ksl.iter().chain(&vsl).cloned().collect();
            p.mask_append_a(DA, &news, &mut mo);
            len += t;
            blk += 1;
        }
        for (si, &t) in steps.iter().enumerate() {
            let tc = len + t;
            let m = GQA * t;
            let (ksl, vsl) = ingest(p, si, t, &mut lk, &mut lv, &mut kp, &mut vp);
            let qv: Vec<Vec<(u64, u64)>> = (0..NKV).map(|g| rand_vals(&format!("q{g}"), si, m * AHD)).collect();
            let ev: Vec<Vec<(u64, u64)>> = (0..NKV).map(|g| rand_vals(&format!("e{g}"), si, m * tc)).collect();
            let xs: Vec<W> = {
                let q = pair_input(p, &cat(&qv));
                (0..NKV).map(|g| q.range(g * m * AHD..(g + 1) * m * AHD)).collect()
            };
            let es: Vec<W> = {
                let e = pair_input(p, &cat(&ev));
                (0..NKV).map(|g| e.range(g * m * tc..(g + 1) * m * tc)).collect()
            };
            let tq: Vec<Vec<(u64, u64)>> = (0..NKV).map(|g| ZmExt2::matmul_fast_w(&qv[g], &kp[g], m, AHD, tc, true)).collect();
            let tv_: Vec<Vec<(u64, u64)>> = (0..NKV).map(|g| ZmExt2::matmul_fast_w(&ev[g], &vp[g], m, tc, AHD, false)).collect();
            let flat = |ws: &[W]| -> W {
                let mut f = W::default();
                for w in ws {
                    f.extend(w);
                }
                f
            };
            let check = |p: &mut Party, zq: &[W], zv: &[W]| -> bool {
                let (a, b) = (open_raw(p, &flat(zq)), open_raw(p, &flat(zv)));
                p.id == 2 || (a == tq.concat() && b == tv_.concat())
            };
            if legacy {
                p.stage(&format!("L{si}"));
                let ys: Vec<W> = (0..NKV).map(|g| lk[g].gather(&(0..AHD * tc).map(|i| (i % tc) * AHD + i / tc).collect::<Vec<_>>())).collect();
                let zq = p.matmul_pair_r(DA, &xs, &ys, m, AHD, tc, false);
                let zv = p.matmul_pair_r(DA, &es, &lv, m, tc, AHD, false);
                p.stage("kv_open");
                out.legacy_ok.push(check(p, &zq, &zv));
            }
            p.stage(&format!("A{si}"));
            let news: Vec<W> = ksl.iter().chain(&vsl).cloned().collect();
            p.mask_append_a(DA, &news, &mut mo);
            if si == 0 {
                if let Some(who) = who_shift {
                    if p.id == who && p.fire("attn_kv_cache") {
                        mo[0].shift_mask_share(TAMPER_DELTA as i128);
                    }
                }
            }
            p.stage(&format!("M{si}"));
            let ks: Vec<&MaskedOperand<ZmExt2>> = mo[..NKV].iter().collect();
            let vs: Vec<&MaskedOperand<ZmExt2>> = mo[NKV..].iter().collect();
            let zq = p.matmul_masked_a(DA, &xs, &ks, m, AHD, tc, true);
            let zv = p.matmul_masked_a(DA, &es, &vs, m, tc, AHD, false);
            p.stage("kv_open");
            out.masked_ok.push(check(p, &zq, &zv));
            len = tc;
        }
        p.stage("kv_end");
        out.stages = p.net.stats.iter().map(|(k, s)| (k.clone(), (s.online_sent, s.offline_sent, s.rounds))).collect();
        out.stored = (lk.iter().chain(&lv).map(|w| w.v.len() * 16 + w.m.len() * 32).sum(), mo.iter().map(|o| o.stored_bytes()).sum());
        out
    }

    /// A prefill and three decode steps (one of two tokens) of the cache's two products: the masked-once path returns
    /// exactly the plaintext products, as the whole-cache re-masking does (bit-exact in the ring: both are exact
    /// products of the same authenticated operands), at every step and on every custodian.
    #[test]
    fn attn_kv_masked_equals_legacy_multistep() {
        let r = three("kvab", |_| {}, |p| kv_scenario(p, 5, &[1, 2, 1, 1], true, None));
        for (i, o) in r.iter().enumerate() {
            let o = o.as_ref().unwrap_or_else(|| panic!("custodian {i} aborted"));
            assert!(o.legacy_ok.iter().all(|&b| b), "custodian {i}: legacy product differs from the plaintext");
            assert!(o.masked_ok.iter().all(|&b| b), "custodian {i}: masked product differs from the plaintext");
            assert_eq!(o.legacy_ok.len(), 4);
        }
    }

    /// Deviations at the masked path's own sites abort under the real checks; with the MAC check off the run completes
    /// with a wrong product: a wrong share in the `Q K^T` opening, a wrong PCG product share (the `E V` hand-off), a
    /// wrong share in the opening `Y - B` of an appended row, a stored mask share changed after the append.
    #[cfg(feature = "fault-injection")]
    #[test]
    fn attn_kv_masked_rejects_deviations() {
        let scenario = |class: &'static str, who: usize, mac_off: bool| {
            three(
                "kvdev",
                move |p: &mut Party| {
                    if p.id == who {
                        p.tamper = Some(class.into());
                    }
                    if mac_off {
                        p.checks.mac = false;
                    }
                },
                move |p| kv_scenario(p, 3, &[1], false, Some(who)),
            )
        };
        for (class, who) in [("matmul_open", (DA + 1) % 3), ("pcg_handoff", DA), ("mask_open", (DA + 1) % 3), ("attn_kv_cache", (DA + 1) % 3)] {
            let real = scenario(class, who, false);
            assert!(real.iter().any(|o| o.is_none()), "{class} by {who}: no custodian aborted");
            if class == "pcg_handoff" {
                continue;
            }
            let weak = scenario(class, who, true);
            let weak: Vec<_> = weak.into_iter().map(|o| o.unwrap_or_else(|| panic!("{class}: the MAC-off run aborted"))).collect();
            assert!(weak.iter().any(|o| o.masked_ok.iter().any(|&b| !b)), "{class}: the MAC-off run returned the honest products");
            eprintln!("{class} by custodian {who}: real checker aborts; MAC off accepts a wrong product");
        }
    }

    /// Bytes per decode step at several context lengths, whole-cache re-masking against masked-once rows (summed over the
    /// three custodians, online + offline). `KV_AB_CTX` (comma list) sets the contexts, default `64,256,1024`. Where the
    /// legacy opening (`4 (GQA AHD + AHD Tc) 16` bytes in one frame) exceeds `MAX_FRAME` it cannot run at all; its bytes
    /// are then extrapolated linearly in `Tc` from the largest context that ran (printed as such).
    #[test]
    #[ignore = "1024-context traffic benchmark: run with --ignored"]
    fn attn_kv_masked_traffic_per_step() {
        let ctxs: Vec<usize> = std::env::var("KV_AB_CTX").ok().map(|v| v.split(',').map(|x| x.trim().parse().unwrap()).collect()).unwrap_or_else(|| vec![64, 256, 1024]);
        let mut prev_ratio = 0.0;
        let mut last_legacy: Option<(usize, u64)> = None;
        for &ctx in &ctxs {
            let legacy = 4 * (GQA * AHD + AHD * (ctx + 1)) * 16 <= dark_3pc_core::net::MAX_FRAME;
            let r = three(&format!("kvbytes{ctx}"), |_| {}, move |p| kv_scenario(p, ctx, &[1], legacy, None));
            let r: Vec<KvOut> = r.into_iter().map(|o| o.expect("a custodian aborted")).collect();
            assert!(r.iter().all(|o| o.legacy_ok.iter().chain(&o.masked_ok).all(|&b| b)));
            let sum = |name: &str| -> (u64, u64) { r.iter().fold((0, 0), |a, o| o.stages.get(name).map_or(a, |s| (a.0 + s.0, a.1 + s.1))) };
            let (l, a, m) = (sum("L0"), sum("A0"), sum("M0"));
            let (mut lt, at, mt) = (l.0 + l.1, a.0 + a.1, m.0 + m.1);
            let mut tag = "measured";
            if legacy {
                last_legacy = Some((ctx, lt));
            } else {
                let (c0, b0) = last_legacy.expect("no legacy context ran");
                lt = (b0 as f64 * (ctx + 1) as f64 / (c0 + 1) as f64) as u64;
                tag = "EXTRAPOLATED (opening exceeds MAX_FRAME)";
            }
            eprintln!(
                "ctx {ctx:>5}: decode step, QK^T + E V of one layer: legacy {:.3} MB [{tag}]; masked {:.3} MB (online {:.3}, offline {:.3}) + append of the new row {:.4} MB; ratio {:.2}x ({:.2}x with the append); stored per custodian: masked {:.1} MB",
                lt as f64 / 1e6, mt as f64 / 1e6, m.0 as f64 / 1e6, m.1 as f64 / 1e6, at as f64 / 1e6, lt as f64 / mt as f64, lt as f64 / (mt + at) as f64, r[0].stored.1 as f64 / 1e6
            );
            eprintln!("KV_AB_JSON {{\"ctx\":{ctx},\"legacy_total\":{lt},\"legacy_measured\":{legacy},\"masked_online\":{},\"masked_offline\":{},\"append_online\":{},\"append_offline\":{}}}", m.0, m.1, a.0, a.1);
            assert!(mt + at < lt, "the masked path moves more bytes than the whole-cache re-masking at context {ctx}");
            let ratio = lt as f64 / (mt + at) as f64;
            assert!(ratio >= prev_ratio * 0.97, "the saving shrinks with the context");
            prev_ratio = ratio;
        }
    }

    // ---------------------------------------------------------------------------------------------------------------
    // Reduced-round wide-arity SoftmaxShiftMode tests (self-contained, no external safetensors required)
    // ---------------------------------------------------------------------------------------------------------------

    fn synth_small_cfg() -> BonsaiConfig {
        BonsaiConfig {
            name: "synthetic-gqa-small".into(),
            num_layers: 4,
            full_attention_interval: 4,
            hidden_size: 256,
            intermediate_size: 512,
            vocab_size: 512,
            tie_word_embeddings: true,
            rms_norm_eps: 1e-6,
            hadamard_block: 128,
            group_size: 128,
            linear_num_key_heads: 2,
            linear_num_value_heads: 4,
            linear_head_dim: 64,
            linear_conv_kernel_dim: 4,
            gdn_v_grouped: false,
            num_attention_heads: 4,
            num_key_value_heads: 2,
            head_dim: 64,
            rotary_dim: 16,
            rope_theta: 1e7,
            mtp: None,
        }
    }

    fn synth_packed_attn(seed: u64, rows: usize, cols: usize, scale: f32) -> PackedTernary {
        assert_eq!(cols % GROUP, 0);
        let mut st = Stream::new(&[seed as u8; 32], "attn/synth", seed);
        let mut words = vec![0u32; rows * (cols / 16)];
        for w in &mut words {
            let mut v = 0u32;
            for slot in 0..16 {
                let code = st.below(3) as u32;
                v |= code << (2 * slot);
            }
            *w = v;
        }
        let scales = vec![scale; rows * (cols / GROUP)];
        let signs: Vec<i8> = (0..cols).map(|_| if st.below(2) == 0 { -1 } else { 1 }).collect();
        PackedTernary { words, scales, signs, rows, cols }
    }

    fn synth_attn_layer(max_ctx: usize, mode: SoftmaxShiftMode) -> AttnLayer {
        let cfg = synth_small_cfg();
        let (d, ahd) = (cfg.hidden_size, cfg.head_dim);
        let ln_in: Vec<f32> = (0..d).map(|i| 0.8 + 0.4 * ((i % 7) as f32 / 6.0)).collect();
        let q_norm: Vec<f32> = (0..ahd).map(|i| 0.9 + 0.3 * ((i % 5) as f32 / 4.0)).collect();
        let k_norm: Vec<f32> = (0..ahd).map(|i| 0.85 + 0.35 * ((i % 6) as f32 / 5.0)).collect();
        let q = synth_packed_attn(11, cfg.attn_q_rows(), d, 0.08);
        let k = synth_packed_attn(12, cfg.attn_kv_dim(), d, 0.08);
        let v = synth_packed_attn(13, cfg.attn_kv_dim(), d, 0.08);
        let o = synth_packed_attn(14, d, cfg.attn_o_dim(), 0.08);
        let cal = AttnCalib { x_ss: (1.0, 2048.0), qk_ss: (0.1, 2048.0), gate: 16.0 };
        AttnLayer::from_packed(cfg, 3, ln_in, q_norm, k_norm, q, k, v, o, max_ctx, cal).with_shift_mode(mode)
    }

    #[test]
    fn attn_rns_wide_radix_row_max_round_reduction_and_bounds() {
        let base_layer = Arc::new(synth_attn_layer(4096, SoftmaxShiftMode::BinaryTournament));
        let fs = 35u32;
        for &n in &[8usize, 16, 48, 64, 256] {
            // Three adversarial score rows of length `n`:
            // 0: sharp peak + near-ties within 0.01..0.05 of max;
            // 1: wide spread across [-B*0.8, +B*0.8];
            // 2: all-equal tie row.
            let b = base_layer.plan.score_bound * 0.8;
            let mut st = Stream::new(&[0x42; 32], "wide-max-scores", n as u64);
            let mut rows_f64: Vec<Vec<f64>> = Vec::with_capacity(3);
            // Row 0: near-tie cluster around +9.5.
            let mut r0 = Vec::with_capacity(n);
            for j in 0..n {
                let v = match j % 9 {
                    0 => 9.50,
                    1 => 9.48,
                    2 => 9.46,
                    3 => 9.51,
                    _ => -5.0 + 14.0 * (st.below(1 << 20) as f64 / (1u64 << 20) as f64),
                };
                r0.push(v);
            }
            rows_f64.push(r0);
            // Row 1: wide spread across [-b, +b].
            let r1: Vec<f64> = (0..n).map(|_| -b + 2.0 * b * (st.below(1 << 20) as f64 / (1u64 << 20) as f64)).collect();
            rows_f64.push(r1);
            // Row 2: uniform tie.
            rows_f64.push(vec![3.25; n]);

            let true_max: Vec<f64> = rows_f64.iter().map(|r| r.iter().copied().fold(f64::NEG_INFINITY, f64::max)).collect();
            let flat: Vec<f64> = rows_f64.iter().flatten().copied().collect();
            let lens = vec![n; rows_f64.len()];

            let mut bin_rounds = 0u64;
            for mode in [
                SoftmaxShiftMode::BinaryTournament,
                SoftmaxShiftMode::Radix4Tournament,
                SoftmaxShiftMode::Radix8Tournament,
                SoftmaxShiftMode::Radix16Tournament,
            ] {
                let plan = Arc::new(synth_attn_layer(4096, mode).plan);
                let flat_c = flat.clone();
                let lens_c = lens.clone();
                let plan_c = plan.clone();
                let res = three(&format!("wmax_{n}_{mode:?}"), |_| {}, move |p| {
                    let mine: Vec<(u64, u64)> = flat_c
                        .iter()
                        .map(|&v| if p.id == 0 { ZmExt2::from_i128(qi(v, fs)) } else { ZmExt2::zero() })
                        .collect();
                    let z = p.auth3_r::<ZmExt2>(&mine);
                    p.stage("attn_max");
                    let m = compute_row_max_rns(p, &plan_c, &z, &lens_c, fs);
                    p.stage("after");
                    let rounds = p.net.stats.get("attn_max").map_or(0, |s| s.rounds);
                    let on_bytes = p.net.stats.get("attn_max").map_or(0, |s| s.online_sent);
                    let off_bytes = p.net.stats.get("attn_max").map_or(0, |s| s.offline_sent);
                    let opened = open(p, &m, fs);
                    (rounds, on_bytes, off_bytes, opened)
                });
                let per: Vec<_> = res.into_iter().map(|o| o.expect("custodian aborted")).collect();
                let rounds = per.iter().map(|x| x.0).max().unwrap();
                let on_b: u64 = per.iter().map(|x| x.1).sum();
                let off_b: u64 = per.iter().map(|x| x.2).sum();
                let got = per[0].3.as_ref().unwrap();
                let worst_err = got.iter().zip(&true_max).map(|(a, b)| (a - b).abs()).fold(0.0, f64::max);
                assert!(
                    worst_err <= plan.max_err,
                    "n={n} mode={mode:?}: worst |m - max| = {worst_err:.4e} > max_err {:.4e}",
                    plan.max_err
                );
                if mode == SoftmaxShiftMode::BinaryTournament {
                    bin_rounds = rounds;
                } else if matches!(mode, SoftmaxShiftMode::Radix8Tournament | SoftmaxShiftMode::Radix16Tournament) {
                    let speedup = bin_rounds as f64 / rounds as f64;
                    assert!(
                        speedup >= 2.0,
                        "n={n} mode={mode:?}: expected >= 2.0x round cut vs BinaryTournament ({bin_rounds} -> {rounds}, {speedup:.2}x)"
                    );
                }
                eprintln!(
                    "attn_max n={n:>3} {mode:<18?} | rounds={rounds:>3} (speedup {:>4.2}x) | spline_levels={} | max|err|={worst_err:.4e} (bound {:.3e}) | online={:.1} KB offline={:.1} KB",
                    if bin_rounds > 0 { bin_rounds as f64 / rounds as f64 } else { 1.0 },
                    mode.spline_levels(n),
                    plan.max_err,
                    on_b as f64 / 1e3,
                    off_b as f64 / 1e3,
                );
            }
        }
    }

    #[test]
    fn attn_rns_wide_radix_mixer_matches_reference() {
        let t = 16usize;
        let cfg = synth_small_cfg();
        let d = cfg.hidden_size;
        let nh = cfg.num_attention_heads;
        let mut st = Stream::new(&[0x77; 32], "wide-mixer-x", 0);
        let x: Vec<f32> = (0..t * d).map(|_| ((st.below(1 << 20) as f64 / (1u64 << 20) as f64) - 0.5) * 4.0).map(|v| v as f32).collect();

        let base = synth_attn_layer(64, SoftmaxShiftMode::BinaryTournament);
        let rf = attn_reference(&base, &x, t);
        let mut bin_max_rounds = 0u64;

        for mode in [
            SoftmaxShiftMode::BinaryTournament,
            SoftmaxShiftMode::Radix4Tournament,
            SoftmaxShiftMode::Radix8Tournament,
            SoftmaxShiftMode::Radix16Tournament,
        ] {
            let w = Arc::new(synth_attn_layer(64, mode));
            let wc = w.clone();
            let xc = x.clone();
            let r = three(&format!("wmix_{mode:?}"), |_| {}, move |p| {
                let xa = input(p, &xc);
                let mut cache = KvCache2::for_config(&wc.cfg);
                let mut o = Opened::new();
                traced(p, &wc, &xa, &mut cache, 0, &mut o);
                let max_rounds = p.net.stats.get("attn_max").map_or(0, |s| s.rounds);
                let tot_rounds: u64 = p.net.stats.iter().filter(|(k, _)| k.starts_with("attn")).map(|(_, s)| s.rounds).sum();
                (max_rounds, tot_rounds, (p.id != 2).then_some(o))
            });
            let per: Vec<_> = r.into_iter().map(|o| o.expect("custodian aborted")).collect();
            let max_rounds = per.iter().map(|x| x.0).max().unwrap();
            let tot_rounds = per.iter().map(|x| x.1).max().unwrap();
            let o = per[0].2.as_ref().unwrap();

            // Verify every row's softmax weights against AttnPlan::weight_l1_bound(n).
            let (s_got, m_got, e_got, r_got) = (get(o, "s"), get(o, "m"), get(o, "e"), get(o, "r"));
            let lens: Vec<usize> = (0..t * nh).map(|rho| rho / nh + 1).collect();
            let mut at = 0usize;
            let mut worst_ratio = 0.0f64;
            for (rho, &n) in lens.iter().enumerate() {
                let ex: Vec<f64> = s_got[at..at + n].iter().map(|&sv| (sv - m_got[rho]).exp()).collect();
                let sum: f64 = ex.iter().sum();
                let l1: f64 = (0..n).map(|j| (e_got[at + j] * r_got[rho] - ex[j] / sum).abs()).sum();
                worst_ratio = worst_ratio.max(l1 / w.plan.weight_l1_bound(n));
                at += n;
            }
            let ca = cos64(get(o, "attn"), &rf.attn);
            let ch = cos64(get(o, "h1"), &rf.h1);
            let ea = maxerr(get(o, "attn"), &rf.attn);
            let eh = maxerr(get(o, "h1"), &rf.h1);
            assert!(worst_ratio <= 1.0, "mode={mode:?}: l1/bound ratio {worst_ratio} > 1");
            assert!(ca > 0.9999 && ch > 0.9999, "mode={mode:?}: cos attn={ca}, h1={ch}");
            assert!(ea < 1e-2 && eh < 1e-2, "mode={mode:?}: max err attn={ea}, h1={eh}");
            if mode == SoftmaxShiftMode::BinaryTournament {
                bin_max_rounds = max_rounds;
            } else if matches!(mode, SoftmaxShiftMode::Radix8Tournament | SoftmaxShiftMode::Radix16Tournament) {
                let cut = bin_max_rounds as f64 / max_rounds as f64;
                assert!(cut >= 2.0, "mode={mode:?}: expected >= 2.0x attn_max round cut ({bin_max_rounds} -> {max_rounds}, {cut:.2}x)");
            }
            eprintln!(
                "wide_mixer t={t} {mode:<18?} | attn_max rounds={max_rounds:>3} ({:>4.2}x cut) | total attn rounds={tot_rounds:>3} | l1/bound={worst_ratio:.4} | attn cos={ca:.8} max|err|={ea:.2e}",
                if bin_max_rounds > 0 { bin_max_rounds as f64 / max_rounds as f64 } else { 1.0 },
            );
        }
    }

    /// Active Ext2 MAC security inside wide-arity `compute_row_max_rns`: tampering with an authenticated
    /// share before or during `Radix8Tournament` / `Radix16Tournament` causes honest custodians to abort,
    /// while disabling the MAC check accepts a corrupted row maximum.
    #[test]
    fn attn_rns_wide_radix_rejects_active_tamper() {
        let fs = 35u32;
        let n = 16usize;
        let scores: Vec<f64> = (0..n).map(|j| -2.0 + 0.75 * j as f64).collect();
        let true_max = scores.iter().copied().fold(f64::NEG_INFINITY, f64::max);
        for mode in [SoftmaxShiftMode::Radix8Tournament, SoftmaxShiftMode::Radix16Tournament] {
            let plan = Arc::new(synth_attn_layer(64, mode).plan);
            let run = |tamper_share: bool, mac_off: bool| {
                let sc = scores.clone();
                let pl = plan.clone();
                let r = three(
                    &format!("wtamp_{mode:?}_{tamper_share}_{mac_off}"),
                    move |p| {
                        if mac_off {
                            p.checks.mac = false;
                        }
                    },
                    move |p| {
                        let mine: Vec<(u64, u64)> = sc
                            .iter()
                            .map(|&v| if p.id == 0 { ZmExt2::from_i128(qi(v, fs)) } else { ZmExt2::zero() })
                            .collect();
                        let mut z = p.auth3_r::<ZmExt2>(&mine);
                        if tamper_share && p.id == 1 {
                            // Corrupt the winning entry's value share by +4.0 without updating its Ext2 MAC.
                            z.v[n - 1] = ZmExt2::add(z.v[n - 1], ZmExt2::from_i128(1i128 << (fs + 2)));
                        }
                        let m = compute_row_max_rns(p, &pl, &z, &[n], fs);
                        open(p, &m, fs)
                    },
                );
                match (&r[0], &r[1], &r[2]) {
                    (Some(Some(v)), Some(_), Some(_)) => Some(v[0]),
                    _ => None,
                }
            };
            let honest = run(false, false).expect("honest wide-radix run aborted");
            assert!((honest - true_max).abs() <= plan.max_err);
            assert!(run(true, false).is_none(), "{mode:?}: real Ext2 MAC checker failed to abort on tampered share");
            let weak = run(true, true).expect("MAC-off control aborted");
            assert!((weak - honest).abs() > 1.0, "{mode:?}: weakened run did not move maximum ({weak} vs {honest})");
        }
    }
}
