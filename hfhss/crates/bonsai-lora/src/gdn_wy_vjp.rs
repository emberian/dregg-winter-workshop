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

use crate::m61::{quant_m61, to_m61, MpcCtx, Sh};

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
    pub s_chunks: Vec<Vec<Vec<Sh>>>,
    pub beta: Vec<Sh>,
    pub alpha: Vec<Sh>,
    /// Forward-computed `sigmoid(a_raw + dt_bias)` so backward has ZERO transcendental splines!
    pub sig_a: Vec<Sh>,
}

/// Backward gradients produced by `M61` GDN recurrence VJP (after `0`-round `NV -> NK` local reduction).
#[derive(Clone, Debug)]
pub struct GdnVjpOutM61 {
    pub d_q: Vec<Sh>,
    pub d_k: Vec<Sh>,
    pub d_v: Vec<Sh>,
    pub d_a: Vec<Sh>,
    pub d_b: Vec<Sh>,
}

/// Compute `M61` GDN gates `beta`, `alpha`, and `sig_a = sigmoid(a_raw + dt_bias)` during forward (batched).
pub fn gdn_gates_fwd_m61(
    a_raw: &[Sh],
    b_raw: &[Sh],
    a_log: &[f64],
    dt_bias: &[f64],
    b_tok: usize,
    nv: usize,
    ctx: &mut MpcCtx,
    frac: u32,
) -> (Vec<Sh>, Vec<Sh>, Vec<Sh>) {
    let n = b_tok * nv;
    let a_shifted: Vec<Sh> =
        (0..n).map(|idx| MpcCtx::add_pub(a_raw[idx], quant_m61(dt_bias[idx % nv], frac))).collect();
    // sigmoid(b_raw) and sigmoid(a_shifted) share one spline batch.
    let mut sig_in = b_raw[..n].to_vec();
    sig_in.extend_from_slice(&a_shifted);
    let mut beta = ctx.sigmoid_m61_slice(&sig_in, frac);
    let sig_a = beta.split_off(n);
    let sp = ctx.softplus_m61_slice(&a_shifted, frac);
    let scaled: Vec<Sh> =
        sp.iter().enumerate().map(|(idx, &v)| MpcCtx::mul_pub(v, quant_m61(-a_log[idx % nv].exp(), frac))).collect();
    let g_val = ctx.trunc_slice(&scaled, frac);
    let alpha = ctx.exp_neg_m61_slice(&g_val, frac);
    (beta, alpha, sig_a)
}

/// Per-lane inputs of one GDN time step, gathered for every `(seq, head)` lane (`lane = seq * nv + head`).
struct GdnStepInputs {
    k: Vec<Sh>,
    v: Vec<Sh>,
    dec: Vec<Sh>,
    bt: Vec<Sh>,
}

fn gdn_gather_step(k: &[Sh], v: &[Sh], alpha: &[Sh], beta: &[Sh], g: GdnGeom, t: usize) -> GdnStepInputs {
    let (key_dim, val_dim, hd, ratio) = (g.key_dim(), g.val_dim(), g.hd, g.ratio());
    let lanes = g.batch_seqs * g.nv;
    let mut inp = GdnStepInputs {
        k: Vec::with_capacity(lanes * hd),
        v: Vec::with_capacity(lanes * hd),
        dec: Vec::with_capacity(lanes),
        bt: Vec::with_capacity(lanes),
    };
    for s in 0..g.batch_seqs {
        let r = s * g.seq_len + t;
        for h in 0..g.nv {
            let kh = h / ratio;
            inp.k.extend_from_slice(&k[r * key_dim + kh * hd..r * key_dim + (kh + 1) * hd]);
            inp.v.extend_from_slice(&v[r * val_dim + h * hd..r * val_dim + (h + 1) * hd]);
            inp.dec.push(alpha[r * g.nv + h]);
            inp.bt.push(beta[r * g.nv + h]);
        }
    }
    inp
}

/// Canonical batched GDN state update of every `(seq, head)` lane at one time step, shared identically between
/// forward AND intra-chunk backward recomputation to guarantee `0.000e0` bit-exact `M61` gradient parity.
/// `st` holds `lanes * hd * hd` states. Returns `(S_tilde = alpha * S, v - S_tilde^T k, delta)`.
fn gdn_step_m61(
    st: &mut [Sh],
    inp: &GdnStepInputs,
    hd: usize,
    ctx: &mut MpcCtx,
    frac: u32,
) -> (Vec<Sh>, Vec<Sh>, Vec<Sh>) {
    let lanes = inp.dec.len();
    let hh = hd * hd;
    let dec_rep: Vec<Sh> = (0..lanes * hh).map(|i| inp.dec[i / hh]).collect();
    let st_til = ctx.fmul_slice(st, &dec_rep, frac);
    let (mut ax, mut ay) = (Vec::with_capacity(lanes * hh), Vec::with_capacity(lanes * hh));
    for l in 0..lanes {
        for j in 0..hd {
            for i in 0..hd {
                ax.push(st_til[l * hh + i * hd + j]);
                ay.push(inp.k[l * hd + i]);
            }
        }
    }
    let prods = ctx.mul_raw_slice(&ax, &ay);
    let kv_raw: Vec<Sh> = prods.chunks(hd).map(sum_sh).collect();
    let kv = ctx.trunc_slice(&kv_raw, frac);
    let diff: Vec<Sh> = inp.v.iter().zip(&kv).map(|(&a, &b)| MpcCtx::sub(a, b)).collect();
    let bt_rep: Vec<Sh> = (0..lanes * hd).map(|i| inp.bt[i / hd]).collect();
    let delta = ctx.fmul_slice(&diff, &bt_rep, frac);
    let (mut kx, mut dy) = (Vec::with_capacity(lanes * hh), Vec::with_capacity(lanes * hh));
    for l in 0..lanes {
        for i in 0..hd {
            for j in 0..hd {
                kx.push(inp.k[l * hd + i]);
                dy.push(delta[l * hd + j]);
            }
        }
    }
    let upd = ctx.fmul_slice(&kx, &dy, frac);
    for (idx, s) in st.iter_mut().enumerate() {
        *s = MpcCtx::add(st_til[idx], upd[idx]);
    }
    (st_til, diff, delta)
}

/// `M61` chunked GDN forward recurrence storing ONLY chunk-start states `S_{cW}`.
pub fn gdn_recurrence_fwd_m61(
    q: &[Sh],
    k: &[Sh],
    v: &[Sh],
    beta: &[Sh],
    alpha: &[Sh],
    sig_a: &[Sh],
    g: GdnGeom,
    ctx: &mut MpcCtx,
    frac: u32,
) -> (Vec<Sh>, GdnRecurrentCacheM61) {
    let (key_dim, val_dim, hd, ratio) = (g.key_dim(), g.val_dim(), g.hd, g.ratio());
    let n_chunks = g.num_chunks();
    let hh = hd * hd;
    let seq_state = g.nv * hh;
    let mut core = vec![Sh::default(); g.b_tok() * val_dim];
    let mut s_chunks = vec![vec![vec![Sh::default(); seq_state]; n_chunks]; g.batch_seqs];

    let mut st = vec![Sh::public(0); g.batch_seqs * seq_state];
    for t in 0..g.seq_len {
        if t % g.chunk_w == 0 {
            for s in 0..g.batch_seqs {
                s_chunks[s][t / g.chunk_w].copy_from_slice(&st[s * seq_state..(s + 1) * seq_state]);
            }
        }
        let inp = gdn_gather_step(k, v, alpha, beta, g, t);
        gdn_step_m61(&mut st, &inp, hd, ctx, frac);
        // Read-out core[r, h, j] = trunc(sum_i S[i, j] q[r, kh, i]) for every lane at once.
        let (mut ax, mut ay) = (Vec::with_capacity(st.len()), Vec::with_capacity(st.len()));
        for s in 0..g.batch_seqs {
            let r = s * g.seq_len + t;
            for h in 0..g.nv {
                let base_s = (s * g.nv + h) * hh;
                let kh = h / ratio;
                for j in 0..hd {
                    for i in 0..hd {
                        ax.push(st[base_s + i * hd + j]);
                        ay.push(q[r * key_dim + kh * hd + i]);
                    }
                }
            }
        }
        let prods = ctx.mul_raw_slice(&ax, &ay);
        let sums: Vec<Sh> = prods.chunks(hd).map(sum_sh).collect();
        let out = ctx.trunc_slice(&sums, frac);
        for s in 0..g.batch_seqs {
            let r = s * g.seq_len + t;
            for h in 0..g.nv {
                let src = (s * g.nv + h) * hd;
                core[r * val_dim + h * hd..r * val_dim + (h + 1) * hd].copy_from_slice(&out[src..src + hd]);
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

/// Division-free, zero-transcendental `M61` chunked GDN reverse-mode VJP, batched over every `(seq, head)` lane:
/// - `dg_t = <G_tilde_t, S_tilde_t>_F` (`0` division by `alpha_t` even at `alpha_t == 0`);
/// - Uses forward-cached `sig_a` so `nonlin_evals` during backward is strictly **`0`**;
/// - Local `0`-round `NV -> NK` (`3:1`) key-head gradient reduction;
/// - Uses the exact same [`gdn_step_m61`] for intra-chunk state recomputation (`0.000e0` bit-exact parity!).
pub fn gdn_recurrence_vjp_m61(
    q: &[Sh],
    k: &[Sh],
    v: &[Sh],
    cache: &GdnRecurrentCacheM61,
    a_log: &[f64],
    d_core: &[Sh],
    g: GdnGeom,
    ctx: &mut MpcCtx,
    frac: u32,
) -> GdnVjpOutM61 {
    let (b_tok, key_dim, val_dim, hd, ratio) = (g.b_tok(), g.key_dim(), g.val_dim(), g.hd, g.ratio());
    let n_chunks = g.num_chunks();
    let hh = hd * hd;
    let lanes = g.batch_seqs * g.nv;
    let one_sh = MpcCtx::pub_const(to_m61(1i128 << frac));
    let neg_ea_q: Vec<u64> = a_log.iter().map(|&al| quant_m61(-al.exp(), frac)).collect();

    let mut d_q = vec![Sh::default(); b_tok * key_dim];
    let mut d_k = vec![Sh::default(); b_tok * key_dim];
    let mut d_v = vec![Sh::default(); b_tok * val_dim];
    let mut d_a = vec![Sh::default(); b_tok * g.nv];
    let mut d_b = vec![Sh::default(); b_tok * g.nv];

    let mut g_state = vec![Sh::public(0); lanes * hh];
    // Lane geometry: (seq, head, kv_head, base of the lane state).
    let lane_geo: Vec<(usize, usize, usize, usize)> = (0..lanes).map(|l| (l / g.nv, l % g.nv, (l % g.nv) / ratio, l * hh)).collect();

    for ch_idx in (0..n_chunks).rev() {
        let t_start = ch_idx * g.chunk_w;
        let len = (g.seq_len - t_start).min(g.chunk_w);
        let mut st: Vec<Sh> = Vec::with_capacity(lanes * hh);
        for s in 0..g.batch_seqs {
            st.extend_from_slice(&cache.s_chunks[s][ch_idx]);
        }
        let mut st_til = Vec::with_capacity(len);
        let mut st_cur = Vec::with_capacity(len);
        let mut v_minus_kv = Vec::with_capacity(len);
        let mut delta_buf = Vec::with_capacity(len);
        for off in 0..len {
            let inp = gdn_gather_step(k, v, &cache.alpha, &cache.beta, g, t_start + off);
            let (til, vmk, dl) = gdn_step_m61(&mut st, &inp, hd, ctx, frac);
            st_til.push(til);
            v_minus_kv.push(vmk);
            delta_buf.push(dl);
            st_cur.push(st.clone());
        }

        for off in (0..len).rev() {
            let t = t_start + off;
            let tok = |s: usize| s * g.seq_len + t;
            let do_at = |l: usize, j: usize| {
                let (s, h, _, _) = lane_geo[l];
                d_core[tok(s) * val_dim + h * hd + j]
            };
            let q_at = |l: usize, i: usize| {
                let (s, _, kh, _) = lane_geo[l];
                q[tok(s) * key_dim + kh * hd + i]
            };
            let k_at = |l: usize, i: usize| {
                let (s, _, kh, _) = lane_geo[l];
                k[tok(s) * key_dim + kh * hd + i]
            };

            // 1. G_t += trunc(q_t do_t^T); dq_t^(kh) += trunc(S_t do_t) (local 3:1 reduction).
            let (mut mx, mut my) = (Vec::with_capacity(2 * lanes * hh), Vec::with_capacity(2 * lanes * hh));
            for l in 0..lanes {
                for i in 0..hd {
                    for j in 0..hd {
                        mx.push(q_at(l, i));
                        my.push(do_at(l, j));
                    }
                }
            }
            for l in 0..lanes {
                let base = lane_geo[l].3;
                for i in 0..hd {
                    for j in 0..hd {
                        mx.push(st_cur[off][base + i * hd + j]);
                        my.push(do_at(l, j));
                    }
                }
            }
            let prods = ctx.mul_raw_slice(&mx, &my);
            let mut pre = prods[..lanes * hh].to_vec();
            pre.extend(prods[lanes * hh..].chunks(hd).map(sum_sh));
            let tr = ctx.trunc_slice(&pre, frac);
            for (gs, &v) in g_state.iter_mut().zip(&tr[..lanes * hh]) {
                *gs = MpcCtx::add(*gs, v);
            }
            for l in 0..lanes {
                let (s, _, kh, _) = lane_geo[l];
                for i in 0..hd {
                    let idx = tok(s) * key_dim + kh * hd + i;
                    d_q[idx] = MpcCtx::add(d_q[idx], tr[lanes * hh + l * hd + i]);
                }
            }

            // 2. d_delta = trunc(G_t^T k_t); dk_h = trunc(G_t delta_t): one Beaver batch + one truncation.
            let (mut mx, mut my) = (Vec::with_capacity(2 * lanes * hh), Vec::with_capacity(2 * lanes * hh));
            for l in 0..lanes {
                let base = lane_geo[l].3;
                for j in 0..hd {
                    for i in 0..hd {
                        mx.push(g_state[base + i * hd + j]);
                        my.push(k_at(l, i));
                    }
                }
            }
            for l in 0..lanes {
                let base = lane_geo[l].3;
                for i in 0..hd {
                    for j in 0..hd {
                        mx.push(g_state[base + i * hd + j]);
                        my.push(delta_buf[off][l * hd + j]);
                    }
                }
            }
            let prods = ctx.mul_raw_slice(&mx, &my);
            let sums: Vec<Sh> = prods.chunks(hd).map(sum_sh).collect();
            let tr = ctx.trunc_slice(&sums, frac);
            let (d_delta, dk_h) = tr.split_at(lanes * hd);

            // 3. d_beta (raw dot), dv = trunc(beta * d_delta), beta * (1 - beta): one batch.
            let (mut mx, mut my) = (Vec::with_capacity(2 * lanes * hd + lanes), Vec::with_capacity(2 * lanes * hd + lanes));
            mx.extend_from_slice(d_delta);
            my.extend_from_slice(&v_minus_kv[off]);
            for l in 0..lanes {
                let (s, h, _, _) = lane_geo[l];
                let bt = cache.beta[tok(s) * g.nv + h];
                for j in 0..hd {
                    mx.push(bt);
                    my.push(d_delta[l * hd + j]);
                }
            }
            for l in 0..lanes {
                let (s, h, _, _) = lane_geo[l];
                let bt = cache.beta[tok(s) * g.nv + h];
                mx.push(bt);
                my.push(MpcCtx::sub(one_sh, bt));
            }
            let prods = ctx.mul_raw_slice(&mx, &my);
            let mut pre: Vec<Sh> = prods[..lanes * hd].chunks(hd).map(sum_sh).collect();
            pre.extend_from_slice(&prods[lanes * hd..]);
            let tr = ctx.trunc_slice(&pre, frac);
            let d_bt_t = &tr[..lanes];
            let dv_h = &tr[lanes..lanes + lanes * hd];
            let bt_omb = &tr[lanes + lanes * hd..];
            for l in 0..lanes {
                let (s, h, _, _) = lane_geo[l];
                let dst = tok(s) * val_dim + h * hd;
                d_v[dst..dst + hd].copy_from_slice(&dv_h[l * hd..(l + 1) * hd]);
            }

            // 4. dk_h -= S_tilde_t dv_h; G_tilde_t = G_t - k_t dv_h^T; dg_t = <G_tilde_t, S_tilde_t>_F (row-truncated so
            //    27B hd = 128 never overflows 2^58, ZERO division by alpha_t); G_next <- alpha_t G_tilde_t.
            let (mut mx, mut my) = (Vec::with_capacity(2 * lanes * hh), Vec::with_capacity(2 * lanes * hh));
            for l in 0..lanes {
                let base = lane_geo[l].3;
                for i in 0..hd {
                    for j in 0..hd {
                        mx.push(k_at(l, i));
                        my.push(dv_h[l * hd + j]);
                    }
                }
                for i in 0..hd {
                    for j in 0..hd {
                        mx.push(st_til[off][base + i * hd + j]);
                        my.push(dv_h[l * hd + j]);
                    }
                }
            }
            let prods = ctx.mul_raw_slice(&mx, &my);
            let mut pre = Vec::with_capacity(lanes * (hh + hd));
            for l in 0..lanes {
                pre.extend_from_slice(&prods[2 * l * hh..2 * l * hh + hh]);
            }
            for l in 0..lanes {
                pre.extend(prods[2 * l * hh + hh..2 * (l + 1) * hh].chunks(hd).map(sum_sh));
            }
            let tr = ctx.trunc_slice(&pre, frac);
            let (kdv, sub_k) = tr.split_at(lanes * hh);
            let gt: Vec<Sh> = g_state.iter().zip(kdv).map(|(&gs, &v)| MpcCtx::sub(gs, v)).collect();
            let (mut mx, mut my) = (Vec::with_capacity(2 * lanes * hh), Vec::with_capacity(2 * lanes * hh));
            mx.extend_from_slice(&gt);
            my.extend_from_slice(&st_til[off]);
            for l in 0..lanes {
                let (s, h, _, _) = lane_geo[l];
                let dec = cache.alpha[tok(s) * g.nv + h];
                mx.extend_from_slice(&gt[l * hh..(l + 1) * hh]);
                my.extend(std::iter::repeat_n(dec, hh));
            }
            let prods = ctx.mul_raw_slice(&mx, &my);
            let mut pre: Vec<Sh> = prods[..lanes * hh].chunks(hd).map(sum_sh).collect();
            pre.extend_from_slice(&prods[lanes * hh..]);
            let tr = ctx.trunc_slice(&pre, frac);
            let dg_rows = &tr[..lanes * hd];
            g_state.copy_from_slice(&tr[lanes * hd..]);
            let dg_t: Vec<Sh> = dg_rows.chunks(hd).map(sum_sh).collect();
            for l in 0..lanes {
                let (s, _, kh, _) = lane_geo[l];
                for i in 0..hd {
                    let idx = tok(s) * key_dim + kh * hd + i;
                    let dk_tot = MpcCtx::sub(dk_h[l * hd + i], sub_k[l * hd + i]);
                    d_k[idx] = MpcCtx::add(d_k[idx], dk_tot);
                }
            }

            // 5. d_b = trunc(d_bt * beta (1 - beta)) and sig_a * dg share one batch; d_a = trunc(. * -e^A).
            let mut fx = d_bt_t.to_vec();
            let mut fy = bt_omb.to_vec();
            for l in 0..lanes {
                let (s, h, _, _) = lane_geo[l];
                fx.push(cache.sig_a[tok(s) * g.nv + h]);
                fy.push(dg_t[l]);
            }
            let f = ctx.fmul_slice(&fx, &fy, frac);
            let scaled: Vec<Sh> =
                (0..lanes).map(|l| MpcCtx::mul_pub(f[lanes + l], neg_ea_q[lane_geo[l].1])).collect();
            let da = ctx.trunc_slice(&scaled, frac);
            for l in 0..lanes {
                let (s, h, _, _) = lane_geo[l];
                d_b[tok(s) * g.nv + h] = f[l];
                d_a[tok(s) * g.nv + h] = da[l];
            }
        }
    }
    GdnVjpOutM61 { d_q, d_k, d_v, d_a, d_b }
}

/// Sum of shares (local active-lane u128 accumulation without repeated 264-byte copies).
fn sum_sh(xs: &[Sh]) -> Sh {
    let Some(first) = xs.first() else {
        return Sh::default();
    };
    let nh = xs.iter().map(Sh::active_len).min().unwrap_or(first.active_len());
    let mut acc = [0u128; crate::m61::MAX_HOLDERS];
    for (i, x) in xs.iter().enumerate() {
        let lanes = x.raw_lanes();
        for h in 0..nh {
            acc[h] = acc[h].wrapping_add(lanes[h] as u128);
        }
        if (i & 65535) == 65535 {
            for h in 0..nh {
                acc[h] = crate::m61::fast_m61_reduce128(acc[h]) as u128;
            }
        }
    }
    let mut s = [0u64; crate::m61::MAX_HOLDERS];
    for h in 0..nh {
        s[h] = crate::m61::fast_m61_reduce128(acc[h]);
    }
    Sh::from_raw(nh, s)
}
