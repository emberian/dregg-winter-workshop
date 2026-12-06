// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Division-free `W = 16 / 32` WY-chunked `Gated-DeltaNet` (`GDN`) forward recurrence and exact reverse-mode
//! VJP over `M61` fixed-point shares (plus `f64` oracle and explicit WY block Householder representation).
//!
//! ## Exact Equations (Zero Division by `alpha_t`, Zero Backward Transcendentals)
//! For each value head `h in [0, NV)` reading key head `k_h = h / (NV / NK)` (`3:1` on Bonsai 27B):
//! ```text
//!   S_tilde_t = alpha_t * S_{t-1},    v_hat_t = S_tilde_t^T k_t,
//!   delta_t   = beta_t * (v_t - v_hat_t),
//!   S_t       = S_tilde_t + k_t delta_t^T,    o_t = S_t^T q_t
//! ```
//! Walking backward with state cotangent `G_next` (initialized to `0`):
//! ```text
//!   G_t      = G_next + q_t do_t^T,         dq_t^{(h)} = S_t do_t
//!   d_delta  = G_t^T k_t,                   dv_t = beta_t d_delta,   d_beta = <d_delta, v_t - v_hat_t>
//!   dk_t^(h) = G_t delta_t - S_tilde_t dv_t, G_tilde_t = G_t - k_t dv_t^T = (I - beta_t k_t k_t^T) G_t
//!   dg_t     = <G_tilde_t, S_tilde_t>_F,    G_next <- alpha_t G_tilde_t
//!   da_t     = -exp(A_log) * sig_a * dg_t,  db_t = beta_t (1 - beta_t) d_beta
//! ```
//! Notice `dg_t = <G_tilde_t, S_tilde_t>_F` cancels `alpha_t * alpha_t^{-1}` identically, so there is
//! **zero division by `alpha_t`** even on hard memory resets (`alpha_t == 0`)!
//! Caching `sig_a = sigmoid(a_raw + dt_bias)` during forward also guarantees **zero backward splines**!

use crate::m61::{quant_m61, to_m61, MpcCtx, Sh3};

/// Geometry for a `Gated-DeltaNet` recurrent block.
#[derive(Clone, Copy, Debug)]
pub struct GdnGeom {
    pub batch_seqs: usize,
    pub seq_len: usize,
    pub nk: usize,
    pub nv: usize,
    pub hd: usize,
    /// Chunk width `W` (`16` or `32` at 27B scale; `4` or `8` for tiny tests).
    pub chunk_w: usize,
}

impl GdnGeom {
    #[inline]
    pub fn b_tok(&self) -> usize {
        self.batch_seqs * self.seq_len
    }
    #[inline]
    pub fn key_dim(&self) -> usize {
        self.nk * self.hd
    }
    #[inline]
    pub fn val_dim(&self) -> usize {
        self.nv * self.hd
    }
    #[inline]
    pub fn ratio(&self) -> usize {
        self.nv / self.nk
    }
    #[inline]
    pub fn num_chunks(&self) -> usize {
        self.seq_len.div_ceil(self.chunk_w)
    }
}

/// Cached chunk-boundary state and per-token gates for `f64` GDN backward.
#[derive(Clone, Debug)]
pub struct GdnRecurrentCacheF64 {
    /// Chunk-start states `s_chunks[s][c]` of size `nv * hd * hd`.
    pub s_chunks: Vec<Vec<Vec<f64>>>,
    pub beta: Vec<f64>,
    pub alpha: Vec<f64>,
    pub sig_a: Vec<f64>,
}

/// Backward gradients produced by `f64` GDN recurrence VJP (after `NV -> NK` key-head reduction).
#[derive(Clone, Debug)]
pub struct GdnVjpOutF64 {
    pub d_q: Vec<f64>,
    pub d_k: Vec<f64>,
    pub d_v: Vec<f64>,
    pub d_a: Vec<f64>,
    pub d_b: Vec<f64>,
}

/// Compute `f64` GDN gates `beta = sigmoid(b_raw)`, `sig_a = sigmoid(a_raw + dt_bias)`,
/// `alpha = exp(-exp(a_log) * softplus(a_raw + dt_bias))`.
pub fn gdn_gates_fwd_f64(
    a_raw: &[f64],
    b_raw: &[f64],
    a_log: &[f64],
    dt_bias: &[f64],
    b_tok: usize,
    nv: usize,
) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
    let mut beta = vec![0.0; b_tok * nv];
    let mut alpha = vec![0.0; b_tok * nv];
    let mut sig_a = vec![0.0; b_tok * nv];
    for r in 0..b_tok {
        for h in 0..nv {
            let idx = r * nv + h;
            beta[idx] = 1.0 / (1.0 + (-b_raw[idx]).exp());
            let x = a_raw[idx] + dt_bias[h];
            let sp = if x > 20.0 { x } else { x.exp().ln_1p() };
            sig_a[idx] = 1.0 / (1.0 + (-x).exp());
            alpha[idx] = (-a_log[h].exp() * sp).exp();
        }
    }
    (beta, alpha, sig_a)
}

/// `f64` oracle chunked GDN forward recurrence storing ONLY chunk-start states `S_{cW}`.
pub fn gdn_recurrence_fwd_f64(
    q: &[f64],
    k: &[f64],
    v: &[f64],
    beta: &[f64],
    alpha: &[f64],
    sig_a: &[f64],
    g: GdnGeom,
) -> (Vec<f64>, GdnRecurrentCacheF64) {
    let (key_dim, val_dim, hd, ratio) = (g.key_dim(), g.val_dim(), g.hd, g.ratio());
    let n_chunks = g.num_chunks();
    let mut core = vec![0.0; g.b_tok() * val_dim];
    let mut s_chunks = vec![vec![vec![0.0; g.nv * hd * hd]; n_chunks]; g.batch_seqs];

    for s in 0..g.batch_seqs {
        let mut st = vec![0.0; g.nv * hd * hd];
        for t in 0..g.seq_len {
            if t % g.chunk_w == 0 {
                s_chunks[s][t / g.chunk_w].copy_from_slice(&st);
            }
            let r = s * g.seq_len + t;
            for h in 0..g.nv {
                let kh = h / ratio;
                let dec = alpha[r * g.nv + h];
                let bt = beta[r * g.nv + h];
                let base_s = h * hd * hd;
                for idx in 0..hd * hd {
                    st[base_s + idx] *= dec;
                }
                let mut kv = vec![0.0; hd];
                for i in 0..hd {
                    let ki = k[r * key_dim + kh * hd + i];
                    for j in 0..hd {
                        kv[j] += st[base_s + i * hd + j] * ki;
                    }
                }
                let mut delta = vec![0.0; hd];
                for j in 0..hd {
                    delta[j] = bt * (v[r * val_dim + h * hd + j] - kv[j]);
                }
                for i in 0..hd {
                    let ki = k[r * key_dim + kh * hd + i];
                    for j in 0..hd {
                        st[base_s + i * hd + j] += ki * delta[j];
                    }
                }
                for j in 0..hd {
                    let mut o = 0.0;
                    for i in 0..hd {
                        o += st[base_s + i * hd + j] * q[r * key_dim + kh * hd + i];
                    }
                    core[r * val_dim + h * hd + j] = o;
                }
            }
        }
    }
    (core, GdnRecurrentCacheF64 { s_chunks, beta: beta.to_vec(), alpha: alpha.to_vec(), sig_a: sig_a.to_vec() })
}

/// Division-free `f64` oracle chunked GDN reverse-mode VJP (works identically even when `alpha_t == 0`).
pub fn gdn_recurrence_vjp_f64(
    q: &[f64],
    k: &[f64],
    v: &[f64],
    cache: &GdnRecurrentCacheF64,
    a_log: &[f64],
    d_core: &[f64],
    g: GdnGeom,
) -> GdnVjpOutF64 {
    let (b_tok, key_dim, val_dim, hd, ratio) = (g.b_tok(), g.key_dim(), g.val_dim(), g.hd, g.ratio());
    let n_chunks = g.num_chunks();
    let mut d_q = vec![0.0; b_tok * key_dim];
    let mut d_k = vec![0.0; b_tok * key_dim];
    let mut d_v = vec![0.0; b_tok * val_dim];
    let mut d_a = vec![0.0; b_tok * g.nv];
    let mut d_b = vec![0.0; b_tok * g.nv];

    for s in 0..g.batch_seqs {
        let mut g_state = vec![0.0; g.nv * hd * hd];
        for ch_idx in (0..n_chunks).rev() {
            let t_start = ch_idx * g.chunk_w;
            let len = (g.seq_len - t_start).min(g.chunk_w);
            let mut st_til = vec![vec![0.0; g.nv * hd * hd]; len];
            let mut st_cur = vec![vec![0.0; g.nv * hd * hd]; len];
            let mut v_minus_kv = vec![vec![0.0; val_dim]; len];
            let mut delta_buf = vec![vec![0.0; val_dim]; len];
            let mut st = cache.s_chunks[s][ch_idx].clone();

            for off in 0..len {
                let t = t_start + off;
                let r = s * g.seq_len + t;
                for h in 0..g.nv {
                    let kh = h / ratio;
                    let dec = cache.alpha[r * g.nv + h];
                    let bt = cache.beta[r * g.nv + h];
                    let base_s = h * hd * hd;
                    for idx in 0..hd * hd {
                        st[base_s + idx] *= dec;
                    }
                    st_til[off][base_s..base_s + hd * hd].copy_from_slice(&st[base_s..base_s + hd * hd]);
                    let mut kv = vec![0.0; hd];
                    for i in 0..hd {
                        let ki = k[r * key_dim + kh * hd + i];
                        for j in 0..hd {
                            kv[j] += st[base_s + i * hd + j] * ki;
                        }
                    }
                    for j in 0..hd {
                        let diff = v[r * val_dim + h * hd + j] - kv[j];
                        v_minus_kv[off][h * hd + j] = diff;
                        delta_buf[off][h * hd + j] = bt * diff;
                    }
                    for i in 0..hd {
                        let ki = k[r * key_dim + kh * hd + i];
                        for j in 0..hd {
                            st[base_s + i * hd + j] += ki * delta_buf[off][h * hd + j];
                        }
                    }
                    st_cur[off][base_s..base_s + hd * hd].copy_from_slice(&st[base_s..base_s + hd * hd]);
                }
            }

            for off in (0..len).rev() {
                let t = t_start + off;
                let r = s * g.seq_len + t;
                for h in 0..g.nv {
                    let kh = h / ratio;
                    let base_s = h * hd * hd;
                    // 1. G_t += q_t do_t^T; dq_t^(kh) += S_t do_t (3:1 local reduction)
                    for i in 0..hd {
                        let qi = q[r * key_dim + kh * hd + i];
                        let mut acc_dq = 0.0;
                        for j in 0..hd {
                            let doj = d_core[r * val_dim + h * hd + j];
                            g_state[base_s + i * hd + j] += qi * doj;
                            acc_dq += st_cur[off][base_s + i * hd + j] * doj;
                        }
                        d_q[r * key_dim + kh * hd + i] += acc_dq;
                    }
                    // 2. d_delta = G_t^T k_t; dk_h = G_t delta_t
                    let mut d_delta = vec![0.0; hd];
                    for i in 0..hd {
                        let ki = k[r * key_dim + kh * hd + i];
                        for j in 0..hd {
                            d_delta[j] += g_state[base_s + i * hd + j] * ki;
                        }
                    }
                    let mut dk_h = vec![0.0; hd];
                    for i in 0..hd {
                        let mut acc = 0.0;
                        for j in 0..hd {
                            acc += g_state[base_s + i * hd + j] * delta_buf[off][h * hd + j];
                        }
                        dk_h[i] = acc;
                    }
                    // 3. d_beta, dv
                    let bt = cache.beta[r * g.nv + h];
                    let mut d_bt = 0.0;
                    let mut dv_h = vec![0.0; hd];
                    for j in 0..hd {
                        d_bt += d_delta[j] * v_minus_kv[off][h * hd + j];
                        dv_h[j] = bt * d_delta[j];
                        d_v[r * val_dim + h * hd + j] = dv_h[j];
                    }
                    d_b[r * g.nv + h] = d_bt * bt * (1.0 - bt);
                    // 4. dk_h -= S_tilde_t dv_h (3:1 local reduction); G_tilde_t = G_t - k_t dv_h^T
                    //    dg_t = <G_tilde_t, S_tilde_t>_F (ZERO division by alpha_t!); G_next <- alpha_t G_tilde_t
                    let dec = cache.alpha[r * g.nv + h];
                    let mut dg_t = 0.0;
                    for i in 0..hd {
                        let ki = k[r * key_dim + kh * hd + i];
                        let mut sub_k = 0.0;
                        for j in 0..hd {
                            sub_k += st_til[off][base_s + i * hd + j] * dv_h[j];
                            let gt_ij = g_state[base_s + i * hd + j] - ki * dv_h[j];
                            dg_t += gt_ij * st_til[off][base_s + i * hd + j];
                            g_state[base_s + i * hd + j] = dec * gt_ij;
                        }
                        d_k[r * key_dim + kh * hd + i] += dk_h[i] - sub_k;
                    }
                    d_a[r * g.nv + h] = -a_log[h].exp() * cache.sig_a[r * g.nv + h] * dg_t;
                }
            }
        }
    }

    GdnVjpOutF64 { d_q, d_k, d_v, d_a, d_b }
}

// ---------------------------------------------------------------------------------------------------------
// Explicit WY-Chunked Parallel Block Forward Operator (W = 16 / 32 UT Factorization)
// ---------------------------------------------------------------------------------------------------------

/// Single-head WY-chunked parallel GDN forward over one chunk of length `w` (`f64`), proving exact
/// algebraic equivalence with the sequential delta rule while exposing `W x d` parallel matrix products:
///
/// For `0 <= t < w` with cumulative log-decays `Gamma[t] = prod_{i <= t} alpha_i`,
/// solve `(I + strict_lower(beta_t * (Gamma[t]/Gamma[u]) * <k_t, k_u>)) * T = I` (`T` unit lower-triangular),
/// yielding `U_wy = T * (beta * V)` and `W_wy = T * (beta * Gamma * K)` so:
/// ```text
///   Delta = U_wy - W_wy * S_start   (single W x d x d matrix Beaver product!)
///   O_t   = Gamma[t] * (S_start^T q_t) + sum_{u <= t} (Gamma[t] / Gamma[u]) * <q_t, k_u> * Delta_u
///   S_end = Gamma[w-1] * S_start + sum_{u < w} (Gamma[w-1] / Gamma[u]) * k_u Delta_u^T
/// ```
/// Division-free relative decay factors `rel_gamma(t, u) = prod_{i = u+1..=t} alpha_i` are used so even
/// `alpha_i == 0` stays strictly exact with zero division!
pub fn gdn_wy_chunk_parallel_head_f64(
    s_start: &[f64], // hd x hd
    q_chunk: &[f64], // w x hd
    k_chunk: &[f64], // w x hd
    v_chunk: &[f64], // w x hd
    beta_chunk: &[f64],
    alpha_chunk: &[f64],
    w: usize,
    hd: usize,
) -> (Vec<f64>, Vec<f64>) {
    assert_eq!(s_start.len(), hd * hd);
    // Relative decay table rel[t][u] = prod_{m = u+1..=t} alpha_m (1.0 when u == t; 0 division even if alpha == 0!).
    let mut rel = vec![vec![0.0; w]; w];
    let mut gamma_from_start = vec![0.0; w];
    for t in 0..w {
        gamma_from_start[t] = if t == 0 { alpha_chunk[0] } else { gamma_from_start[t - 1] * alpha_chunk[t] };
        rel[t][t] = 1.0;
        for u in (0..t).rev() {
            rel[t][u] = rel[t][u + 1] * alpha_chunk[u + 1];
        }
    }

    // Build strict lower-triangular matrix M[t][u] = beta_t * rel[t][u] * <k_t, k_u> (u < t)
    // and invert (I + M) by exact forward substitution to get unit lower-triangular T = (I + M)^{-1}.
    let mut t_mat = vec![vec![0.0; w]; w];
    for t in 0..w {
        t_mat[t][t] = 1.0;
        for u in 0..t {
            let mut dot = 0.0;
            for j in 0..hd {
                dot += k_chunk[t * hd + j] * k_chunk[u * hd + j];
            }
            let m_tu = beta_chunk[t] * rel[t][u] * dot;
            for c in 0..=u {
                t_mat[t][c] -= m_tu * t_mat[u][c];
            }
        }
    }

    // U_wy = T * (beta * V), W_wy = T * (beta * gamma_from_start * K)
    let mut u_wy = vec![0.0; w * hd];
    let mut w_wy = vec![0.0; w * hd];
    for t in 0..w {
        for c in 0..=t {
            let tc = t_mat[t][c];
            let bc = beta_chunk[c];
            let bgc = bc * gamma_from_start[c];
            for j in 0..hd {
                u_wy[t * hd + j] += tc * bc * v_chunk[c * hd + j];
                w_wy[t * hd + j] += tc * bgc * k_chunk[c * hd + j];
            }
        }
    }

    // Delta = U_wy - W_wy * S_start  (W x hd)
    let mut delta = vec![0.0; w * hd];
    for t in 0..w {
        for j in 0..hd {
            let mut ws = 0.0;
            for i in 0..hd {
                ws += w_wy[t * hd + i] * s_start[i * hd + j];
            }
            delta[t * hd + j] = u_wy[t * hd + j] - ws;
        }
    }

    // Outputs O_t = gamma_from_start[t] * S_start^T q_t + sum_{u <= t} rel[t][u] * <q_t, k_u> * Delta_u
    let mut out = vec![0.0; w * hd];
    for t in 0..w {
        for j in 0..hd {
            let mut base_o = 0.0;
            for i in 0..hd {
                base_o += s_start[i * hd + j] * q_chunk[t * hd + i];
            }
            out[t * hd + j] = gamma_from_start[t] * base_o;
        }
        for u in 0..=t {
            let mut qk = 0.0;
            for i in 0..hd {
                qk += q_chunk[t * hd + i] * k_chunk[u * hd + i];
            }
            let coeff = rel[t][u] * qk;
            for j in 0..hd {
                out[t * hd + j] += coeff * delta[u * hd + j];
            }
        }
    }

    // Final chunk state S_end = gamma_from_start[w-1] * S_start + sum_{u < w} rel[w-1][u] * k_u Delta_u^T
    let mut s_end = vec![0.0; hd * hd];
    let g_last = gamma_from_start[w - 1];
    for idx in 0..hd * hd {
        s_end[idx] = g_last * s_start[idx];
    }
    for u in 0..w {
        let r_u = rel[w - 1][u];
        for i in 0..hd {
            let ki = r_u * k_chunk[u * hd + i];
            for j in 0..hd {
                s_end[i * hd + j] += ki * delta[u * hd + j];
            }
        }
    }

    (out, s_end)
}

// ---------------------------------------------------------------------------------------------------------
// M61 Secret-Shared GDN Forward + Division-Free Chunked VJP (Bit-Exact Forward/Recompute Parity!)
// ---------------------------------------------------------------------------------------------------------

/// Cached chunk-boundary states and forward gates for `M61` GDN backward.
#[derive(Clone, Debug)]
pub struct GdnRecurrentCacheM61 {
    /// Only chunk-boundary states `S_{cW}` (`batch_seqs x num_chunks x (nv * hd * hd)`).
    pub s_chunks: Vec<Vec<Vec<Sh3>>>,
    pub beta: Vec<Sh3>,
    pub alpha: Vec<Sh3>,
    /// Forward-computed `sigmoid(a_raw + dt_bias)` so backward has ZERO transcendental splines!
    pub sig_a: Vec<Sh3>,
}

/// Backward gradients produced by `M61` GDN recurrence VJP (after `0`-round `NV -> NK` local reduction).
#[derive(Clone, Debug)]
pub struct GdnVjpOutM61 {
    pub d_q: Vec<Sh3>,
    pub d_k: Vec<Sh3>,
    pub d_v: Vec<Sh3>,
    pub d_a: Vec<Sh3>,
    pub d_b: Vec<Sh3>,
}

/// Compute `M61` GDN gates `beta`, `alpha`, and `sig_a = sigmoid(a_raw + dt_bias)` during forward.
pub fn gdn_gates_fwd_m61(
    a_raw: &[Sh3],
    b_raw: &[Sh3],
    a_log: &[f64],
    dt_bias: &[f64],
    b_tok: usize,
    nv: usize,
    ctx: &mut MpcCtx,
    frac: u32,
) -> (Vec<Sh3>, Vec<Sh3>, Vec<Sh3>) {
    let mut beta = vec![Sh3::default(); b_tok * nv];
    let mut alpha = vec![Sh3::default(); b_tok * nv];
    let mut sig_a = vec![Sh3::default(); b_tok * nv];
    for r in 0..b_tok {
        for h in 0..nv {
            let idx = r * nv + h;
            beta[idx] = ctx.sigmoid_m61(b_raw[idx], frac);
            let dtb = quant_m61(dt_bias[h], frac);
            let a_shifted = MpcCtx::add_pub(a_raw[idx], dtb);
            let sp = ctx.softplus_m61(a_shifted, frac);
            sig_a[idx] = ctx.sigmoid_m61(a_shifted, frac);
            let neg_ea = quant_m61(-a_log[h].exp(), frac);
            let g_val = ctx.trunc(MpcCtx::mul_pub(sp, neg_ea), frac);
            alpha[idx] = ctx.exp_neg_m61(g_val, frac);
        }
    }
    (beta, alpha, sig_a)
}

/// Canonical single-step GDN state update in `M61`, shared identically between forward AND intra-chunk
/// backward recomputation to guarantee `0.000e0` bit-exact `M61` gradient parity!
#[inline]
fn gdn_step_m61(
    st: &mut [Sh3],
    k_h: &[Sh3],
    v_h: &[Sh3],
    dec: Sh3,
    bt: Sh3,
    hd: usize,
    ctx: &mut MpcCtx,
    frac: u32,
    out_st_til: Option<&mut [Sh3]>,
    mut out_v_minus_kv: Option<&mut [Sh3]>,
    mut out_delta: Option<&mut [Sh3]>,
) {
    for idx in 0..hd * hd {
        st[idx] = ctx.fmul(st[idx], dec, frac);
    }
    if let Some(til) = out_st_til {
        til.copy_from_slice(st);
    }
    let mut kv = vec![Sh3::default(); hd];
    for j in 0..hd {
        let mut acc = Sh3::default();
        for i in 0..hd {
            acc = MpcCtx::add(acc, ctx.mul_raw(st[i * hd + j], k_h[i]));
        }
        kv[j] = ctx.trunc(acc, frac);
    }
    let mut delta = vec![Sh3::default(); hd];
    for j in 0..hd {
        let diff = MpcCtx::sub(v_h[j], kv[j]);
        delta[j] = ctx.fmul(diff, bt, frac);
        if let Some(ref mut d_out) = out_delta {
            d_out[j] = delta[j];
        }
        if let Some(ref mut vm_out) = out_v_minus_kv {
            vm_out[j] = diff;
        }
    }
    for i in 0..hd {
        let ki = k_h[i];
        for j in 0..hd {
            st[i * hd + j] = MpcCtx::add(st[i * hd + j], ctx.fmul(ki, delta[j], frac));
        }
    }
}

/// `M61` chunked GDN forward recurrence storing ONLY chunk-start states `S_{cW}`.
pub fn gdn_recurrence_fwd_m61(
    q: &[Sh3],
    k: &[Sh3],
    v: &[Sh3],
    beta: &[Sh3],
    alpha: &[Sh3],
    sig_a: &[Sh3],
    g: GdnGeom,
    ctx: &mut MpcCtx,
    frac: u32,
) -> (Vec<Sh3>, GdnRecurrentCacheM61) {
    let (key_dim, val_dim, hd, ratio) = (g.key_dim(), g.val_dim(), g.hd, g.ratio());
    let n_chunks = g.num_chunks();
    let mut core = vec![Sh3::default(); g.b_tok() * val_dim];
    let mut s_chunks = vec![vec![vec![Sh3::default(); g.nv * hd * hd]; n_chunks]; g.batch_seqs];

    for s in 0..g.batch_seqs {
        let mut st = vec![ctx.share_int(0); g.nv * hd * hd];
        for t in 0..g.seq_len {
            if t % g.chunk_w == 0 {
                s_chunks[s][t / g.chunk_w].copy_from_slice(&st);
            }
            let r = s * g.seq_len + t;
            for h in 0..g.nv {
                let kh = h / ratio;
                let base_s = h * hd * hd;
                let k_h = &k[r * key_dim + kh * hd..r * key_dim + (kh + 1) * hd];
                let v_h = &v[r * val_dim + h * hd..r * val_dim + (h + 1) * hd];
                gdn_step_m61(
                    &mut st[base_s..base_s + hd * hd],
                    k_h,
                    v_h,
                    alpha[r * g.nv + h],
                    beta[r * g.nv + h],
                    hd,
                    ctx,
                    frac,
                    None,
                    None,
                    None,
                );
                for j in 0..hd {
                    let mut acc = Sh3::default();
                    for i in 0..hd {
                        acc = MpcCtx::add(acc, ctx.mul_raw(st[base_s + i * hd + j], q[r * key_dim + kh * hd + i]));
                    }
                    core[r * val_dim + h * hd + j] = ctx.trunc(acc, frac);
                }
            }
        }
    }
    (
        core,
        GdnRecurrentCacheM61 {
            s_chunks,
            beta: beta.to_vec(),
            alpha: alpha.to_vec(),
            sig_a: sig_a.to_vec(),
        },
    )
}

/// Division-free, zero-transcendental `M61` chunked GDN reverse-mode VJP:
/// - `dg_t = <G_tilde_t, S_tilde_t>_F` (`0` division by `alpha_t` even at `alpha_t == 0`);
/// - Uses forward-cached `sig_a` so `nonlin_evals` during backward is strictly **`0`**;
/// - Local `0`-round `NV -> NK` (`3:1`) key-head gradient reduction;
/// - Uses the exact same [`gdn_step_m61`] for intra-chunk state recomputation (`0.000e0` bit-exact parity!).
pub fn gdn_recurrence_vjp_m61(
    q: &[Sh3],
    k: &[Sh3],
    v: &[Sh3],
    cache: &GdnRecurrentCacheM61,
    a_log: &[f64],
    d_core: &[Sh3],
    g: GdnGeom,
    ctx: &mut MpcCtx,
    frac: u32,
) -> GdnVjpOutM61 {
    let (b_tok, key_dim, val_dim, hd, ratio) = (g.b_tok(), g.key_dim(), g.val_dim(), g.hd, g.ratio());
    let n_chunks = g.num_chunks();
    let one_sh = MpcCtx::pub_const(to_m61(1i128 << frac));
    let neg_ea_q: Vec<u64> = a_log.iter().map(|&al| quant_m61(-al.exp(), frac)).collect();

    let mut d_q = vec![Sh3::default(); b_tok * key_dim];
    let mut d_k = vec![Sh3::default(); b_tok * key_dim];
    let mut d_v = vec![Sh3::default(); b_tok * val_dim];
    let mut d_a = vec![Sh3::default(); b_tok * g.nv];
    let mut d_b = vec![Sh3::default(); b_tok * g.nv];

    for s in 0..g.batch_seqs {
        let mut g_state = vec![ctx.share_int(0); g.nv * hd * hd];
        for ch_idx in (0..n_chunks).rev() {
            let t_start = ch_idx * g.chunk_w;
            let len = (g.seq_len - t_start).min(g.chunk_w);
            let mut st_til = vec![vec![Sh3::default(); g.nv * hd * hd]; len];
            let mut st_cur = vec![vec![Sh3::default(); g.nv * hd * hd]; len];
            let mut v_minus_kv = vec![vec![Sh3::default(); val_dim]; len];
            let mut delta_buf = vec![vec![Sh3::default(); val_dim]; len];
            let mut st = cache.s_chunks[s][ch_idx].clone();

            for off in 0..len {
                let t = t_start + off;
                let r = s * g.seq_len + t;
                for h in 0..g.nv {
                    let kh = h / ratio;
                    let base_s = h * hd * hd;
                    let k_h = &k[r * key_dim + kh * hd..r * key_dim + (kh + 1) * hd];
                    let v_h = &v[r * val_dim + h * hd..r * val_dim + (h + 1) * hd];
                    gdn_step_m61(
                        &mut st[base_s..base_s + hd * hd],
                        k_h,
                        v_h,
                        cache.alpha[r * g.nv + h],
                        cache.beta[r * g.nv + h],
                        hd,
                        ctx,
                        frac,
                        Some(&mut st_til[off][base_s..base_s + hd * hd]),
                        Some(&mut v_minus_kv[off][h * hd..(h + 1) * hd]),
                        Some(&mut delta_buf[off][h * hd..(h + 1) * hd]),
                    );
                    st_cur[off][base_s..base_s + hd * hd].copy_from_slice(&st[base_s..base_s + hd * hd]);
                }
            }

            for off in (0..len).rev() {
                let t = t_start + off;
                let r = s * g.seq_len + t;
                for h in 0..g.nv {
                    let kh = h / ratio;
                    let base_s = h * hd * hd;
                    // 1. G_t += q_t do_t^T; dq_t^(kh) += S_t do_t (local 3:1 reduction)
                    for i in 0..hd {
                        let qi = q[r * key_dim + kh * hd + i];
                        let mut acc_dq = Sh3::default();
                        for j in 0..hd {
                            let doj = d_core[r * val_dim + h * hd + j];
                            g_state[base_s + i * hd + j] =
                                MpcCtx::add(g_state[base_s + i * hd + j], ctx.fmul(qi, doj, frac));
                            acc_dq = MpcCtx::add(acc_dq, ctx.mul_raw(st_cur[off][base_s + i * hd + j], doj));
                        }
                        d_q[r * key_dim + kh * hd + i] =
                            MpcCtx::add(d_q[r * key_dim + kh * hd + i], ctx.trunc(acc_dq, frac));
                    }
                    // 2. d_delta = G_t^T k_t; dk_h = G_t delta_t
                    let mut d_delta = vec![Sh3::default(); hd];
                    for j in 0..hd {
                        let mut acc = Sh3::default();
                        for i in 0..hd {
                            acc = MpcCtx::add(
                                acc,
                                ctx.mul_raw(g_state[base_s + i * hd + j], k[r * key_dim + kh * hd + i]),
                            );
                        }
                        d_delta[j] = ctx.trunc(acc, frac);
                    }
                    let mut dk_h = vec![Sh3::default(); hd];
                    for i in 0..hd {
                        let mut acc = Sh3::default();
                        for j in 0..hd {
                            acc = MpcCtx::add(
                                acc,
                                ctx.mul_raw(g_state[base_s + i * hd + j], delta_buf[off][h * hd + j]),
                            );
                        }
                        dk_h[i] = ctx.trunc(acc, frac);
                    }
                    // 3. d_beta, dv, db
                    let bt = cache.beta[r * g.nv + h];
                    let mut d_bt = Sh3::default();
                    let mut dv_h = vec![Sh3::default(); hd];
                    for j in 0..hd {
                        d_bt = MpcCtx::add(d_bt, ctx.mul_raw(d_delta[j], v_minus_kv[off][h * hd + j]));
                        dv_h[j] = ctx.fmul(bt, d_delta[j], frac);
                        d_v[r * val_dim + h * hd + j] = dv_h[j];
                    }
                    let d_bt_t = ctx.trunc(d_bt, frac);
                    let one_m_b = MpcCtx::sub(one_sh, bt);
                    let bt_omb = ctx.fmul(bt, one_m_b, frac);
                    d_b[r * g.nv + h] = ctx.fmul(d_bt_t, bt_omb, frac);

                    // 4. dk_h -= S_tilde_t dv_h; G_tilde_t = G_t - k_t dv_h^T
                    //    dg_t = <G_tilde_t, S_tilde_t>_F (ZERO division by alpha_t!); G_next <- alpha_t G_tilde_t
                    //    Truncate dg_row per row i (128 elements) before summing across 128 rows so 27B hd = 128
                    //    cuts accumulator headroom demand by 7 bits and never overflows 2^58!
                    let dec = cache.alpha[r * g.nv + h];
                    let mut dg_t = Sh3::default();
                    for i in 0..hd {
                        let ki = k[r * key_dim + kh * hd + i];
                        let mut sub_k = Sh3::default();
                        let mut dg_row = Sh3::default();
                        for j in 0..hd {
                            let st_ij = st_til[off][base_s + i * hd + j];
                            sub_k = MpcCtx::add(sub_k, ctx.mul_raw(st_ij, dv_h[j]));
                            let gt_ij = MpcCtx::sub(g_state[base_s + i * hd + j], ctx.fmul(ki, dv_h[j], frac));
                            dg_row = MpcCtx::add(dg_row, ctx.mul_raw(gt_ij, st_ij));
                            g_state[base_s + i * hd + j] = ctx.fmul(gt_ij, dec, frac);
                        }
                        dg_t = MpcCtx::add(dg_t, ctx.trunc(dg_row, frac));
                        let dk_tot = MpcCtx::sub(dk_h[i], ctx.trunc(sub_k, frac));
                        d_k[r * key_dim + kh * hd + i] = MpcCtx::add(d_k[r * key_dim + kh * hd + i], dk_tot);
                    }
                    let sa_dg = ctx.fmul(cache.sig_a[r * g.nv + h], dg_t, frac);
                    d_a[r * g.nv + h] = ctx.trunc(MpcCtx::mul_pub(sa_dg, neg_ea_q[h]), frac);
                }
            }
        }
    }
    GdnVjpOutM61 { d_q, d_k, d_v, d_a, d_b }
}
