// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-transcendental `M61` backward VJPs (and exact `f64` oracles) for all Bonsai 2.5 nonlinearities
//! and attention primitives:
//! - Overflow-free normalized `RMSNorm` and per-head `L2Norm` VJPs (`dx = s * (u - mean(<u, x_hat>) * x_hat)`,
//!   eliminating the cubic `s^3` overflow cliff when `||x|| -> 0`);
//! - `SwiGLU` VJP (`3` batched fixed-point layers = `30` rounds for any width, `0` splines);
//! - `Gated RMSNorm` VJP (width-independent round depth, `0` splines);
//! - Causal depthwise `Conv1D` (`K_conv = 4`) + `SiLU` VJP (`1` round + `0`-round anti-causal taps);
//! - Full `GQA` causal softmax attention + output gate + `QK`-Norm + partial `RoPE` VJP
//!   (`0` `exp`/`recip`/`sigmoid`/`inv_sqrt` in backward);
//! - Cross-entropy loss forward + statically loss-scaled backward.

use crate::m61::{quant_m61, to_m61, MpcCtx, Sh};

// ---------------------------------------------------------------------------------------------------------
// 1. Overflow-Free Normalized RMSNorm VJP (NEVER textbook s^3!)
// ---------------------------------------------------------------------------------------------------------

/// `f64` oracle RMSNorm forward: `s = (mean(x^2) + eps)^(-1/2)`, `x_hat = s * x`, `y = w * x_hat`.
pub fn rmsnorm_fwd_f64(x: &[f64], w: &[f64], b: usize, d: usize, eps: f64) -> (Vec<f64>, Vec<f64>) {
    assert_eq!(x.len(), b * d);
    assert_eq!(w.len(), d);
    let mut y = vec![0.0; b * d];
    let mut inv = vec![0.0; b];
    for r in 0..b {
        let mut ss = 0.0;
        for c in 0..d {
            ss += x[r * d + c] * x[r * d + c];
        }
        let s = (ss / d as f64 + eps).sqrt().recip();
        inv[r] = s;
        for c in 0..d {
            y[r * d + c] = x[r * d + c] * s * w[c];
        }
    }
    (y, inv)
}

/// `f64` oracle normalized RMSNorm VJP: `u = w * dy`, `x_hat = s * x`, `dx = s * (u - (1/D) <u, x_hat> x_hat)`.
pub fn rmsnorm_vjp_f64(x: &[f64], w: &[f64], inv: &[f64], dy: &[f64], b: usize, d: usize) -> Vec<f64> {
    assert_eq!(x.len(), b * d);
    assert_eq!(dy.len(), b * d);
    assert_eq!(inv.len(), b);
    let mut dx = vec![0.0; b * d];
    for r in 0..b {
        let s = inv[r];
        let mut dot = 0.0;
        for c in 0..d {
            let u = dy[r * d + c] * w[c];
            let xh = x[r * d + c] * s;
            dot += u * xh;
        }
        let mean_dot = dot / d as f64;
        for c in 0..d {
            let u = dy[r * d + c] * w[c];
            let xh = x[r * d + c] * s;
            dx[r * d + c] = s * (u - mean_dot * xh);
        }
    }
    dx
}

/// `M61` RMSNorm forward (one batched `inv_sqrt_m61_scaled` for all rows, width-independent round depth: `203` rounds
/// at `D = 5120`), preserving full `2 * frac` sum-of-squares precision.
///
/// Factors out `tz = d.trailing_zeros()` and `d_odd = d >> tz` (e.g., `D = 5120 = 5 * 1024` -> `tz = 10, d_odd = 5`),
/// truncating `ss` by `tz` BEFORE multiplying by `inv_odd_q` so 27B non-power-of-two `D = 5120` never overflows
/// `2^58` even at `rms = 8.0`!
pub fn rmsnorm_fwd_m61(
    x: &[Sh],
    w: &[f64],
    b: usize,
    d: usize,
    eps: f64,
    ctx: &mut MpcCtx,
    frac: u32,
) -> (Vec<Sh>, Vec<Sh>) {
    assert_eq!(x.len(), b * d);
    assert_eq!(w.len(), d);
    assert!(d > 0);
    let tz = d.trailing_zeros();
    let d_odd = d >> tz;
    // For pathological odd dimensions (d_odd > 16), pre-shift ss so ss_shr * inv_odd_q stays << 2^58.
    let odd_pre_shift = if d_odd > 16 { (d_odd.ilog2()).saturating_sub(4) } else { 0 };
    let in_frac = (2 * frac).saturating_sub(odd_pre_shift);
    let wq: Vec<u64> = w.iter().map(|&v| quant_m61(v, frac)).collect();
    let eps_hi = to_m61((eps * (1u64 << in_frac) as f64).round().max(1.0) as i128);
    let inv_odd_sf = if d_odd == 1 {
        0
    } else {
        (11 + (d_odd as f64).log2().ceil() as u32).min(20)
    };
    let inv_odd_q = if d_odd == 1 { 0 } else { quant_m61(1.0 / d_odd as f64, inv_odd_sf) };
    let total_pre_shift = tz + odd_pre_shift;

    let sq = ctx.mul_raw_slice(x, x);
    let ss: Vec<Sh> = sq.chunks(d).map(sum_sh).collect();
    let ss_shr = ctx.trunc_slice(&ss, total_pre_shift);
    let mean_hi = if d_odd == 1 {
        ss_shr
    } else {
        let scaled: Vec<Sh> = ss_shr.iter().map(|&v| MpcCtx::mul_pub(v, inv_odd_q)).collect();
        ctx.trunc_slice(&scaled, inv_odd_sf)
    };
    let ms_hi: Vec<Sh> = mean_hi.iter().map(|&v| MpcCtx::add_pub(v, eps_hi)).collect();
    let inv = ctx.inv_sqrt_m61_scaled_slice(&ms_hi, in_frac, frac);
    let xhat = ctx.fmul_slice(x, &repeat_rows(&inv, d), frac);
    let y = trunc_scaled_cols(ctx, &xhat, &wq, frac);
    (y, inv)
}

/// Overflow-free normalized `M61` RMSNorm VJP (width-independent `58` rounds, `0` `inv_sqrt`s, `0` `s^3` overflow!):
///
/// `dx = s * (u - (1 / D) * <u, x_hat> * x_hat)` where `u = w * dy` and `x_hat = s * x` (`||x_hat||_rms <= 1`).
/// Accumulates `<u, x_hat>` in 64-element blocks (truncated per block so `D = 5120, B = 1, S = 12` never wraps
/// `2^58`) and factors `D = d_odd * 2^tz` to eliminate `1/5120` quantization bias.
pub fn rmsnorm_vjp_m61(
    x: &[Sh],
    w: &[f64],
    inv: &[Sh],
    dy: &[Sh],
    b: usize,
    d: usize,
    ctx: &mut MpcCtx,
    frac: u32,
) -> Vec<Sh> {
    assert_eq!(x.len(), b * d);
    assert_eq!(dy.len(), b * d);
    assert_eq!(inv.len(), b);
    assert!(d > 0);
    let wq: Vec<u64> = w.iter().map(|&v| quant_m61(v, frac)).collect();
    let tz = d.trailing_zeros();
    let d_odd = d >> tz;
    // Keep up to 4 extra fractional bits across the 2^tz shift so tiny dot products stay exact while << 2^58.
    let extra_bits = tz.min(4);
    let blk_trunc = frac.saturating_sub(extra_bits);
    let inv_odd_sf = if d_odd == 1 {
        0
    } else {
        (14 + (d_odd as f64).log2().ceil() as u32).min(22)
    };
    let inv_odd_q = if d_odd == 1 { 0 } else { quant_m61(1.0 / d_odd as f64, inv_odd_sf) };

    const DOT_BLOCK: usize = 64;
    let s_rep = repeat_rows(inv, d);
    // u = trunc(w * dy) and x_hat = trunc(x * s) share one batched truncation.
    let xs = ctx.mul_raw_slice(x, &s_rep);
    let mut pre: Vec<Sh> = dy.iter().enumerate().map(|(i, &v)| MpcCtx::mul_pub(v, wq[i % d])).collect();
    pre.extend_from_slice(&xs);
    let mut u_vec = ctx.trunc_slice(&pre, frac);
    let xhat = u_vec.split_off(b * d);

    let prods = ctx.mul_raw_slice(&u_vec, &xhat);
    let mut blocks = Vec::new();
    let mut block_row = Vec::new();
    for r in 0..b {
        for chunk in prods[r * d..(r + 1) * d].chunks(DOT_BLOCK) {
            blocks.push(sum_sh(chunk));
            block_row.push(r);
        }
    }
    let blocks_t = ctx.trunc_slice(&blocks, blk_trunc);
    let mut dot_hi = vec![Sh::default(); b];
    for (&v, &r) in blocks_t.iter().zip(&block_row) {
        dot_hi[r] = MpcCtx::add(dot_hi[r], v);
    }
    let mean_dot = if d_odd == 1 {
        ctx.trunc_slice(&dot_hi, tz + extra_bits)
    } else {
        let dot_shr = ctx.trunc_slice(&dot_hi, tz);
        let scaled: Vec<Sh> = dot_shr.iter().map(|&v| MpcCtx::mul_pub(v, inv_odd_q)).collect();
        ctx.trunc_slice(&scaled, inv_odd_sf + extra_bits)
    };
    let proj = ctx.fmul_slice(&repeat_rows(&mean_dot, d), &xhat, frac);
    let diff: Vec<Sh> = u_vec.iter().zip(&proj).map(|(&u, &p)| MpcCtx::sub(u, p)).collect();
    ctx.fmul_slice(&s_rep, &diff, frac)
}

// ---------------------------------------------------------------------------------------------------------
// 2. Overflow-Free Normalized Per-Head L2Norm VJP (for GDN Q and K)
// ---------------------------------------------------------------------------------------------------------

/// `f64` oracle per-head L2Norm forward: `s = (sum(x^2) + eps)^(-1/2)`, `y = out_scale * s * x`.
pub fn l2norm_heads_fwd_f64(
    x: &[f64],
    b: usize,
    num_heads: usize,
    head_dim: usize,
    out_scale: f64,
    eps: f64,
) -> (Vec<f64>, Vec<f64>) {
    assert_eq!(x.len(), b * num_heads * head_dim);
    let mut y = vec![0.0; x.len()];
    let mut inv = vec![0.0; b * num_heads];
    for r in 0..b {
        for h in 0..num_heads {
            let base = (r * num_heads + h) * head_dim;
            let mut ss = 0.0;
            for j in 0..head_dim {
                ss += x[base + j] * x[base + j];
            }
            let s = (ss + eps).sqrt().recip();
            inv[r * num_heads + h] = s;
            for j in 0..head_dim {
                y[base + j] = x[base + j] * s * out_scale;
            }
        }
    }
    (y, inv)
}

/// `f64` oracle normalized per-head L2Norm VJP.
pub fn l2norm_heads_vjp_f64(
    x: &[f64],
    inv: &[f64],
    dy: &[f64],
    b: usize,
    num_heads: usize,
    head_dim: usize,
    out_scale: f64,
) -> Vec<f64> {
    assert_eq!(x.len(), b * num_heads * head_dim);
    assert_eq!(dy.len(), x.len());
    let mut dx = vec![0.0; x.len()];
    for r in 0..b {
        for h in 0..num_heads {
            let s = inv[r * num_heads + h];
            let base = (r * num_heads + h) * head_dim;
            let mut dot = 0.0;
            for j in 0..head_dim {
                let u = dy[base + j] * out_scale;
                let xh = x[base + j] * s;
                dot += u * xh;
            }
            for j in 0..head_dim {
                let u = dy[base + j] * out_scale;
                let xh = x[base + j] * s;
                dx[base + j] = s * (u - dot * xh);
            }
        }
    }
    dx
}

/// `M61` per-head L2Norm forward preserving full `2 * frac` sum-of-squares precision before `inv_sqrt`.
pub fn l2norm_heads_fwd_m61(
    x: &[Sh],
    b: usize,
    num_heads: usize,
    head_dim: usize,
    out_scale: f64,
    eps: f64,
    ctx: &mut MpcCtx,
    frac: u32,
) -> (Vec<Sh>, Vec<Sh>) {
    assert_eq!(x.len(), b * num_heads * head_dim);
    let in_frac = 2 * frac;
    let eps_hi = to_m61((eps * (1u64 << in_frac) as f64).round().max(1.0) as i128);
    let sc_q = quant_m61(out_scale, frac);
    let scale_is_one = (out_scale - 1.0).abs() <= 1e-12;
    let sq = ctx.mul_raw_slice(x, x);
    let ss: Vec<Sh> = sq.chunks(head_dim).map(|c| MpcCtx::add_pub(sum_sh(c), eps_hi)).collect();
    let inv = ctx.inv_sqrt_m61_scaled_slice(&ss, in_frac, frac);
    let xh = ctx.fmul_slice(x, &repeat_rows(&inv, head_dim), frac);
    let y = if scale_is_one {
        xh
    } else {
        let scaled: Vec<Sh> = xh.iter().map(|&v| MpcCtx::mul_pub(v, sc_q)).collect();
        ctx.trunc_slice(&scaled, frac)
    };
    (y, inv)
}

/// Overflow-free normalized `M61` per-head L2Norm VJP (all heads batched, `0` `inv_sqrt`, `0` `s^3` overflow).
pub fn l2norm_heads_vjp_m61(
    x: &[Sh],
    inv: &[Sh],
    dy: &[Sh],
    b: usize,
    num_heads: usize,
    head_dim: usize,
    out_scale: f64,
    ctx: &mut MpcCtx,
    frac: u32,
) -> Vec<Sh> {
    assert_eq!(x.len(), b * num_heads * head_dim);
    assert_eq!(dy.len(), x.len());
    let sc_q = quant_m61(out_scale, frac);
    let scale_is_one = (out_scale - 1.0).abs() <= 1e-12;
    let n = x.len();
    let s_rep = repeat_rows(inv, head_dim);
    let xs = ctx.mul_raw_slice(x, &s_rep);
    let (u_vec, xhat) = if scale_is_one {
        (dy.to_vec(), ctx.trunc_slice(&xs, frac))
    } else {
        let mut pre: Vec<Sh> = dy.iter().map(|&v| MpcCtx::mul_pub(v, sc_q)).collect();
        pre.extend_from_slice(&xs);
        let mut u = ctx.trunc_slice(&pre, frac);
        let xh = u.split_off(n);
        (u, xh)
    };
    let prods = ctx.mul_raw_slice(&u_vec, &xhat);
    let dot: Vec<Sh> = prods.chunks(head_dim).map(sum_sh).collect();
    let dot_t = ctx.trunc_slice(&dot, frac);
    let proj = ctx.fmul_slice(&repeat_rows(&dot_t, head_dim), &xhat, frac);
    let diff: Vec<Sh> = u_vec.iter().zip(&proj).map(|(&u, &p)| MpcCtx::sub(u, p)).collect();
    ctx.fmul_slice(&s_rep, &diff, frac)
}

// ---------------------------------------------------------------------------------------------------------
// 3. SwiGLU Forward + Zero-Spline VJP
// ---------------------------------------------------------------------------------------------------------

/// `f64` oracle SwiGLU forward: `s = sigmoid(g)`, `p = g * s`, `act = p * u`. Returns `(act, s)`.
pub fn swiglu_fwd_f64(g: &[f64], u: &[f64]) -> (Vec<f64>, Vec<f64>) {
    assert_eq!(g.len(), u.len());
    let mut act = vec![0.0; g.len()];
    let mut sig = vec![0.0; g.len()];
    for i in 0..g.len() {
        let s = 1.0 / (1.0 + (-g[i]).exp());
        sig[i] = s;
        act[i] = g[i] * s * u[i];
    }
    (act, sig)
}

/// `f64` oracle SwiGLU VJP: `du = d * p`, `dg = (d * u) * (s + p * (1 - s))`.
pub fn swiglu_vjp_f64(g: &[f64], u: &[f64], sig: &[f64], d_act: &[f64]) -> (Vec<f64>, Vec<f64>) {
    assert_eq!(g.len(), u.len());
    let mut dg = vec![0.0; g.len()];
    let mut du = vec![0.0; u.len()];
    for i in 0..g.len() {
        let s = sig[i];
        let p = g[i] * s;
        let sp = s + p * (1.0 - s);
        du[i] = d_act[i] * p;
        dg[i] = d_act[i] * u[i] * sp;
    }
    (dg, du)
}

/// `M61` SwiGLU forward: returns `(act, g_sig)`.
pub fn swiglu_fwd_m61(g: &[Sh], u: &[Sh], ctx: &mut MpcCtx, frac: u32) -> (Vec<Sh>, Vec<Sh>) {
    assert_eq!(g.len(), u.len());
    let sig = ctx.sigmoid_m61_slice(g, frac);
    let p = ctx.fmul_slice(g, &sig, frac);
    let act = ctx.fmul_slice(&p, u, frac);
    (act, sig)
}

/// Zero-spline `M61` SwiGLU VJP (`3` batched fixed-point layers, `0` nonlinearities).
pub fn swiglu_vjp_m61(
    g: &[Sh],
    u: &[Sh],
    sig: &[Sh],
    d_act: &[Sh],
    ctx: &mut MpcCtx,
    frac: u32,
) -> (Vec<Sh>, Vec<Sh>) {
    assert_eq!(g.len(), u.len());
    let one_sh = MpcCtx::pub_const(to_m61(1i128 << frac));
    let mut r1 = ctx.fmul_many(&[(g, sig), (d_act, u)], frac);
    let d_u = r1.pop().unwrap();
    let p = r1.pop().unwrap();
    let one_m_s: Vec<Sh> = sig.iter().map(|&s| MpcCtx::sub(one_sh, s)).collect();
    let mut r2 = ctx.fmul_many(&[(&p, &one_m_s), (d_act, &p)], frac);
    let du = r2.pop().unwrap();
    let t = r2.pop().unwrap();
    let sp: Vec<Sh> = sig.iter().zip(&t).map(|(&s, &v)| MpcCtx::add(s, v)).collect();
    let dg = ctx.fmul_slice(&d_u, &sp, frac);
    (dg, du)
}

// ---------------------------------------------------------------------------------------------------------
// 4. Gated RMSNorm Forward + Zero-Spline VJP (for GDN Post-Core Head Norm * SiLU(z))
// ---------------------------------------------------------------------------------------------------------

/// `f64` oracle Gated RMSNorm forward: per value-head RMSNorm of `core` multiplied by `SiLU(z)`.
/// Returns `(gated_out, core_inv, z_sig)`.
pub fn gated_rmsnorm_fwd_f64(
    core: &[f64],
    z: &[f64],
    norm_w: &[f64],
    b: usize,
    nv: usize,
    hd: usize,
    eps: f64,
) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
    let val_dim = nv * hd;
    assert_eq!(core.len(), b * val_dim);
    assert_eq!(z.len(), b * val_dim);
    assert_eq!(norm_w.len(), hd);
    let (m, core_inv) = rmsnorm_fwd_f64(core, norm_w, b * nv, hd, eps);
    let mut z_sig = vec![0.0; b * val_dim];
    let mut out = vec![0.0; b * val_dim];
    for i in 0..b * val_dim {
        let s = 1.0 / (1.0 + (-z[i]).exp());
        z_sig[i] = s;
        out[i] = m[i] * (z[i] * s);
    }
    (out, core_inv, z_sig)
}

/// `f64` oracle Gated RMSNorm VJP returning `(d_core, d_z)`.
pub fn gated_rmsnorm_vjp_f64(
    core: &[f64],
    z: &[f64],
    norm_w: &[f64],
    core_inv: &[f64],
    z_sig: &[f64],
    dy: &[f64],
    b: usize,
    nv: usize,
    hd: usize,
) -> (Vec<f64>, Vec<f64>) {
    let val_dim = nv * hd;
    let mut d_m = vec![0.0; b * val_dim];
    let mut d_z = vec![0.0; b * val_dim];
    for r in 0..b {
        for h in 0..nv {
            let s_inv = core_inv[r * nv + h];
            for j in 0..hd {
                let idx = r * val_dim + h * hd + j;
                let m = core[idx] * s_inv * norm_w[j];
                let sz = z_sig[idx];
                let pz = z[idx] * sz;
                let spz = sz + pz * (1.0 - sz);
                d_z[idx] = dy[idx] * m * spz;
                d_m[idx] = dy[idx] * pz;
            }
        }
    }
    let d_core = rmsnorm_vjp_f64(core, norm_w, core_inv, &d_m, b * nv, hd);
    (d_core, d_z)
}

/// `M61` Gated RMSNorm forward returning `(gated_out, core_inv, z_sig)`.
pub fn gated_rmsnorm_fwd_m61(
    core: &[Sh],
    z: &[Sh],
    norm_w: &[f64],
    b: usize,
    nv: usize,
    hd: usize,
    eps: f64,
    ctx: &mut MpcCtx,
    frac: u32,
) -> (Vec<Sh>, Vec<Sh>, Vec<Sh>) {
    let val_dim = nv * hd;
    assert_eq!(core.len(), b * val_dim);
    assert_eq!(z.len(), b * val_dim);
    let (m, core_inv) = rmsnorm_fwd_m61(core, norm_w, b * nv, hd, eps, ctx, frac);
    let z_sig = ctx.sigmoid_m61_slice(z, frac);
    let pz = ctx.fmul_slice(z, &z_sig, frac);
    let out = ctx.fmul_slice(&m, &pz, frac);
    (out, core_inv, z_sig)
}

/// Zero-spline `M61` Gated RMSNorm VJP (batched over all heads, `0` nonlinearities, `0` `s^3` overflow).
pub fn gated_rmsnorm_vjp_m61(
    core: &[Sh],
    z: &[Sh],
    norm_w: &[f64],
    core_inv: &[Sh],
    z_sig: &[Sh],
    dy: &[Sh],
    b: usize,
    nv: usize,
    hd: usize,
    ctx: &mut MpcCtx,
    frac: u32,
) -> (Vec<Sh>, Vec<Sh>) {
    let val_dim = nv * hd;
    assert_eq!(core.len(), b * val_dim);
    let one_sh = MpcCtx::pub_const(to_m61(1i128 << frac));
    let wq: Vec<u64> = norm_w.iter().map(|&v| quant_m61(v, frac)).collect();
    let mut r1 = ctx.fmul_many(&[(core, &repeat_rows(core_inv, hd)), (z, z_sig)], frac);
    let pz = r1.pop().unwrap();
    let xh = r1.pop().unwrap();
    let m = trunc_scaled_cols(ctx, &xh, &wq, frac);
    let one_m_sz: Vec<Sh> = z_sig.iter().map(|&s| MpcCtx::sub(one_sh, s)).collect();
    let mut r2 = ctx.fmul_many(&[(&pz, &one_m_sz), (dy, &m), (dy, &pz)], frac);
    let d_m = r2.pop().unwrap();
    let dy_m = r2.pop().unwrap();
    let t = r2.pop().unwrap();
    let spz: Vec<Sh> = z_sig.iter().zip(&t).map(|(&s, &v)| MpcCtx::add(s, v)).collect();
    let d_z = ctx.fmul_slice(&dy_m, &spz, frac);
    let d_core = rmsnorm_vjp_m61(core, norm_w, core_inv, &d_m, b * nv, hd, ctx, frac);
    (d_core, d_z)
}

// ---------------------------------------------------------------------------------------------------------
// 5. Causal Depthwise Conv1D (K_conv = 4) + SiLU Forward + Anti-Causal Zero-Spline VJP
// ---------------------------------------------------------------------------------------------------------

/// `f64` oracle causal depthwise Conv1D + SiLU forward. Returns `(act, conv_pre, conv_sig)`.
pub fn conv1d_silu_fwd_f64(
    x: &[f64],
    conv_w: &[f64],
    batch_seqs: usize,
    seq_len: usize,
    channels: usize,
    conv_k: usize,
) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
    let b_tok = batch_seqs * seq_len;
    assert_eq!(x.len(), b_tok * channels);
    assert_eq!(conv_w.len(), channels * conv_k);
    let mut conv_pre = vec![0.0; b_tok * channels];
    let mut conv_sig = vec![0.0; b_tok * channels];
    let mut act = vec![0.0; b_tok * channels];
    for s in 0..batch_seqs {
        for t in 0..seq_len {
            let row = s * seq_len + t;
            for ch in 0..channels {
                let mut acc = 0.0;
                for kw in 0..conv_k {
                    if let Some(src) = (t + kw).checked_sub(conv_k - 1) {
                        acc += x[(s * seq_len + src) * channels + ch] * conv_w[ch * conv_k + kw];
                    }
                }
                let sg = 1.0 / (1.0 + (-acc).exp());
                conv_pre[row * channels + ch] = acc;
                conv_sig[row * channels + ch] = sg;
                act[row * channels + ch] = acc * sg;
            }
        }
    }
    (act, conv_pre, conv_sig)
}

/// `f64` oracle SiLU + anti-causal depthwise Conv1D VJP.
pub fn conv1d_silu_vjp_f64(
    conv_pre: &[f64],
    conv_sig: &[f64],
    conv_w: &[f64],
    d_act: &[f64],
    batch_seqs: usize,
    seq_len: usize,
    channels: usize,
    conv_k: usize,
) -> Vec<f64> {
    let b_tok = batch_seqs * seq_len;
    let mut d_pre = vec![0.0; b_tok * channels];
    for i in 0..b_tok * channels {
        let s = conv_sig[i];
        let p = conv_pre[i] * s;
        d_pre[i] = d_act[i] * (s + p * (1.0 - s));
    }
    let mut dx = vec![0.0; b_tok * channels];
    for s in 0..batch_seqs {
        for t in 0..seq_len {
            for ch in 0..channels {
                let mut acc = 0.0;
                for kw in 0..conv_k {
                    let dst = t + (conv_k - 1) - kw;
                    if dst < seq_len {
                        acc += d_pre[(s * seq_len + dst) * channels + ch] * conv_w[ch * conv_k + kw];
                    }
                }
                dx[(s * seq_len + t) * channels + ch] = acc;
            }
        }
    }
    dx
}

/// `M61` causal depthwise Conv1D + SiLU forward. Returns `(act, conv_pre, conv_sig)`.
pub fn conv1d_silu_fwd_m61(
    x: &[Sh],
    conv_w: &[f64],
    batch_seqs: usize,
    seq_len: usize,
    channels: usize,
    conv_k: usize,
    ctx: &mut MpcCtx,
    frac: u32,
) -> (Vec<Sh>, Vec<Sh>, Vec<Sh>) {
    let b_tok = batch_seqs * seq_len;
    assert_eq!(x.len(), b_tok * channels);
    assert_eq!(conv_w.len(), channels * conv_k);
    let cw_q: Vec<u64> = conv_w.iter().map(|&v| quant_m61(v, frac)).collect();
    let mut acc_all = vec![Sh::default(); b_tok * channels];
    for s in 0..batch_seqs {
        for t in 0..seq_len {
            let row = s * seq_len + t;
            for ch in 0..channels {
                let mut acc = Sh::default();
                for kw in 0..conv_k {
                    if let Some(src) = (t + kw).checked_sub(conv_k - 1) {
                        acc = MpcCtx::add(
                            acc,
                            MpcCtx::mul_pub(x[(s * seq_len + src) * channels + ch], cw_q[ch * conv_k + kw]),
                        );
                    }
                }
                acc_all[row * channels + ch] = acc;
            }
        }
    }
    let conv_pre = ctx.trunc_slice(&acc_all, frac);
    let conv_sig = ctx.sigmoid_m61_slice(&conv_pre, frac);
    let act = ctx.fmul_slice(&conv_pre, &conv_sig, frac);
    (act, conv_pre, conv_sig)
}

/// Zero-spline `M61` SiLU + anti-causal depthwise Conv1D VJP (`1` round + `0`-round local anti-causal taps!).
pub fn conv1d_silu_vjp_m61(
    conv_pre: &[Sh],
    conv_sig: &[Sh],
    conv_w: &[f64],
    d_act: &[Sh],
    batch_seqs: usize,
    seq_len: usize,
    channels: usize,
    conv_k: usize,
    ctx: &mut MpcCtx,
    frac: u32,
) -> Vec<Sh> {
    let b_tok = batch_seqs * seq_len;
    let one_sh = MpcCtx::pub_const(to_m61(1i128 << frac));
    let cw_q: Vec<u64> = conv_w.iter().map(|&v| quant_m61(v, frac)).collect();
    let p = ctx.fmul_slice(conv_pre, conv_sig, frac);
    let one_m_s: Vec<Sh> = conv_sig.iter().map(|&s| MpcCtx::sub(one_sh, s)).collect();
    let t = ctx.fmul_slice(&p, &one_m_s, frac);
    let sp: Vec<Sh> = conv_sig.iter().zip(&t).map(|(&s, &v)| MpcCtx::add(s, v)).collect();
    let d_pre = ctx.fmul_slice(d_act, &sp, frac);
    // Anti-causal correlation over public conv taps (local), then ONE batched truncation.
    let mut acc_all = vec![Sh::default(); b_tok * channels];
    for s in 0..batch_seqs {
        for t in 0..seq_len {
            for ch in 0..channels {
                let mut acc = Sh::default();
                for kw in 0..conv_k {
                    let dst = t + (conv_k - 1) - kw;
                    if dst < seq_len {
                        acc = MpcCtx::add(
                            acc,
                            MpcCtx::mul_pub(d_pre[(s * seq_len + dst) * channels + ch], cw_q[ch * conv_k + kw]),
                        );
                    }
                }
                acc_all[(s * seq_len + t) * channels + ch] = acc;
            }
        }
    }
    ctx.trunc_slice(&acc_all, frac)
}

// ---------------------------------------------------------------------------------------------------------
// 6. Partial RoPE (Forward + Exact Orthogonal Inverse Pullback, 0 Rounds!)
// ---------------------------------------------------------------------------------------------------------

/// Precomputed `(cos, sin)` tables for partial RoPE over `seq_len` positions and `rotary_dim / 2` pairs.
#[derive(Clone, Debug)]
pub struct RopeTable {
    pub seq_len: usize,
    pub rotary_dim: usize,
    pub cos: Vec<f64>,
    pub sin: Vec<f64>,
}

impl RopeTable {
    pub fn new(seq_len: usize, rotary_dim: usize, theta: f64) -> Self {
        assert_eq!(rotary_dim % 2, 0);
        let half = rotary_dim / 2;
        let mut cos = Vec::with_capacity(seq_len * half);
        let mut sin = Vec::with_capacity(seq_len * half);
        for pos in 0..seq_len {
            for i in 0..half {
                let freq = (pos as f64) * theta.powf(-((2 * i) as f64) / rotary_dim as f64);
                cos.push(freq.cos());
                sin.push(freq.sin());
            }
        }
        Self { seq_len, rotary_dim, cos, sin }
    }

    /// Apply partial RoPE (`inverse = false`) or exact inverse transpose (`inverse = true`) in `f64`
    /// to a single head vector at sequence position `pos`.
    pub fn apply_head_f64(&self, x: &[f64], pos: usize, inverse: bool) -> Vec<f64> {
        let half = self.rotary_dim / 2;
        let mut out = x.to_vec();
        let base = pos * half;
        for i in 0..half {
            let c = self.cos[base + i];
            let s = self.sin[base + i];
            let a = x[i];
            let b = x[i + half];
            if !inverse {
                out[i] = a * c - b * s;
                out[i + half] = a * s + b * c;
            } else {
                out[i] = a * c + b * s;
                out[i + half] = -a * s + b * c;
            }
        }
        out
    }

    /// Apply partial RoPE (`inverse = false`) or its exact inverse transpose (`inverse = true`) on `M61` shares to
    /// a token-major tensor `[token][head][head_dim]` whose token `r` sits at position `r % seq_len`: local
    /// public rotations followed by ONE batched truncation for the whole tensor.
    pub fn apply_tensor_m61(&self, x: &[Sh], num_heads: usize, head_dim: usize, inverse: bool, ctx: &mut MpcCtx, frac: u32) -> Vec<Sh> {
        let half = self.rotary_dim / 2;
        let row = num_heads * head_dim;
        assert_eq!(x.len() % row, 0);
        let mut pre = Vec::with_capacity(x.len() / head_dim * 2 * half);
        for (r, tok) in x.chunks(row).enumerate() {
            let base = (r % self.seq_len) * half;
            for head in tok.chunks(head_dim) {
                for i in 0..half {
                    let cq = quant_m61(self.cos[base + i], frac);
                    let sq = quant_m61(self.sin[base + i], frac);
                    let (a, b) = (head[i], head[i + half]);
                    let (ac, bs) = (MpcCtx::mul_pub(a, cq), MpcCtx::mul_pub(b, sq));
                    let (as_, bc) = (MpcCtx::mul_pub(a, sq), MpcCtx::mul_pub(b, cq));
                    if !inverse {
                        pre.push(MpcCtx::sub(ac, bs));
                        pre.push(MpcCtx::add(as_, bc));
                    } else {
                        pre.push(MpcCtx::add(ac, bs));
                        pre.push(MpcCtx::sub(bc, as_));
                    }
                }
            }
        }
        let rot = ctx.trunc_slice(&pre, frac);
        let mut out = x.to_vec();
        for (hidx, head) in out.chunks_mut(head_dim).enumerate() {
            for i in 0..half {
                head[i] = rot[hidx * 2 * half + 2 * i];
                head[i + half] = rot[hidx * 2 * half + 2 * i + 1];
            }
        }
        out
    }
}

// ---------------------------------------------------------------------------------------------------------
// 7. Full GQA Causal Softmax Attention + QK-Norm + Partial RoPE + Output Gate (Forward + Zero-Transcendental VJP)
// ---------------------------------------------------------------------------------------------------------

/// Geometry of a Bonsai 2.5 Full-Attention (`GQA`) mixer layer.
#[derive(Clone, Copy, Debug)]
pub struct GqaGeom {
    pub batch_seqs: usize,
    pub seq_len: usize,
    pub num_heads: usize,
    pub num_kv_heads: usize,
    pub head_dim: usize,
    pub rotary_dim: usize,
    pub rope_theta: f64,
    pub eps: f64,
}

impl GqaGeom {
    #[inline]
    pub fn b_tok(&self) -> usize {
        self.batch_seqs * self.seq_len
    }
    #[inline]
    pub fn gqa_ratio(&self) -> usize {
        self.num_heads / self.num_kv_heads
    }
}

/// Cached forward residuals for `f64` GQA core backward.
#[derive(Clone, Debug)]
pub struct GqaCacheF64 {
    pub q_raw: Vec<f64>,
    pub gate_raw: Vec<f64>,
    pub k_raw: Vec<f64>,
    pub v_raw: Vec<f64>,
    pub q_inv: Vec<f64>,
    pub k_inv: Vec<f64>,
    pub q_rot: Vec<f64>,
    pub k_rot: Vec<f64>,
    /// Causal softmax attention weights `P[s, h, t, u]` (`batch_seqs * nh * seq_len * seq_len`).
    pub probs: Vec<f64>,
    pub ctx_out: Vec<f64>,
    pub gate_sig: Vec<f64>,
}

/// `f64` oracle GQA forward: `[q | gate]` split -> `QK`-Norm -> partial `RoPE` -> causal `GQA` softmax -> `sigmoid(gate)`.
pub fn gqa_core_fwd_f64(
    q_gate_pre: &[f64],
    k_pre: &[f64],
    v_pre: &[f64],
    q_norm_w: &[f64],
    k_norm_w: &[f64],
    g: GqaGeom,
) -> (Vec<f64>, GqaCacheF64) {
    let b_tok = g.b_tok();
    let (nh, nkv, hd) = (g.num_heads, g.num_kv_heads, g.head_dim);
    let q_dim = nh * hd;
    let kv_dim = nkv * hd;
    assert_eq!(q_gate_pre.len(), b_tok * 2 * q_dim);
    assert_eq!(k_pre.len(), b_tok * kv_dim);
    assert_eq!(v_pre.len(), b_tok * kv_dim);

    // Split interleaved per-head [q_h (hd) | gate_h (hd)]
    let mut q_raw = vec![0.0; b_tok * q_dim];
    let mut gate_raw = vec![0.0; b_tok * q_dim];
    for r in 0..b_tok {
        for h in 0..nh {
            let src = r * (2 * q_dim) + h * (2 * hd);
            let dst = r * q_dim + h * hd;
            q_raw[dst..dst + hd].copy_from_slice(&q_gate_pre[src..src + hd]);
            gate_raw[dst..dst + hd].copy_from_slice(&q_gate_pre[src + hd..src + 2 * hd]);
        }
    }

    // Per-head QK-Norm
    let (q_normed, q_inv) = rmsnorm_fwd_f64(&q_raw, q_norm_w, b_tok * nh, hd, g.eps);
    let (k_normed, k_inv) = rmsnorm_fwd_f64(k_pre, k_norm_w, b_tok * nkv, hd, g.eps);

    // Partial RoPE
    let rope = RopeTable::new(g.seq_len, g.rotary_dim, g.rope_theta);
    let mut q_rot = vec![0.0; b_tok * q_dim];
    let mut k_rot = vec![0.0; b_tok * kv_dim];
    for s in 0..g.batch_seqs {
        for t in 0..g.seq_len {
            let r = s * g.seq_len + t;
            for h in 0..nh {
                let off = r * q_dim + h * hd;
                let rot = rope.apply_head_f64(&q_normed[off..off + hd], t, false);
                q_rot[off..off + hd].copy_from_slice(&rot);
            }
            for kh in 0..nkv {
                let off = r * kv_dim + kh * hd;
                let rot = rope.apply_head_f64(&k_normed[off..off + hd], t, false);
                k_rot[off..off + hd].copy_from_slice(&rot);
            }
        }
    }

    // Causal GQA softmax attention
    let inv_sqrt_hd = 1.0 / (hd as f64).sqrt();
    let ratio = g.gqa_ratio();
    let mut probs = vec![0.0; g.batch_seqs * nh * g.seq_len * g.seq_len];
    let mut ctx_out = vec![0.0; b_tok * q_dim];
    for s in 0..g.batch_seqs {
        for h in 0..nh {
            let kh = h / ratio;
            for t in 0..g.seq_len {
                let rt = s * g.seq_len + t;
                let qv = &q_rot[rt * q_dim + h * hd..rt * q_dim + (h + 1) * hd];
                let mut scores = vec![0.0; t + 1];
                let mut mx = f64::NEG_INFINITY;
                for u in 0..=t {
                    let ru = s * g.seq_len + u;
                    let kv = &k_rot[ru * kv_dim + kh * hd..ru * kv_dim + (kh + 1) * hd];
                    let mut dot = 0.0;
                    for j in 0..hd {
                        dot += qv[j] * kv[j];
                    }
                    let sc = dot * inv_sqrt_hd;
                    scores[u] = sc;
                    if sc > mx {
                        mx = sc;
                    }
                }
                let mut sum_e = 0.0;
                let p_base = ((s * nh + h) * g.seq_len + t) * g.seq_len;
                for u in 0..=t {
                    let e = (scores[u] - mx).exp();
                    probs[p_base + u] = e;
                    sum_e += e;
                }
                for u in 0..=t {
                    probs[p_base + u] /= sum_e;
                }
                for u in 0..=t {
                    let w = probs[p_base + u];
                    let ru = s * g.seq_len + u;
                    let vv = &v_pre[ru * kv_dim + kh * hd..ru * kv_dim + (kh + 1) * hd];
                    let dst = &mut ctx_out[rt * q_dim + h * hd..rt * q_dim + (h + 1) * hd];
                    for j in 0..hd {
                        dst[j] += w * vv[j];
                    }
                }
            }
        }
    }

    // Sigmoid output gate
    let mut gate_sig = vec![0.0; b_tok * q_dim];
    let mut out = vec![0.0; b_tok * q_dim];
    for i in 0..b_tok * q_dim {
        let sg = 1.0 / (1.0 + (-gate_raw[i]).exp());
        gate_sig[i] = sg;
        out[i] = ctx_out[i] * sg;
    }

    let cache = GqaCacheF64 {
        q_raw,
        gate_raw,
        k_raw: k_pre.to_vec(),
        v_raw: v_pre.to_vec(),
        q_inv,
        k_inv,
        q_rot,
        k_rot,
        probs,
        ctx_out,
        gate_sig,
    };
    (out, cache)
}

/// `f64` oracle GQA VJP returning `(d_q_gate_pre, d_k_pre, d_v_pre)`.
pub fn gqa_core_vjp_f64(
    c: &GqaCacheF64,
    q_norm_w: &[f64],
    k_norm_w: &[f64],
    dy: &[f64],
    g: GqaGeom,
) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
    let b_tok = g.b_tok();
    let (nh, nkv, hd) = (g.num_heads, g.num_kv_heads, g.head_dim);
    let q_dim = nh * hd;
    let kv_dim = nkv * hd;
    let ratio = g.gqa_ratio();
    let inv_sqrt_hd = 1.0 / (hd as f64).sqrt();

    // 1. Sigmoid gate VJP
    let mut d_ctx = vec![0.0; b_tok * q_dim];
    let mut d_gate = vec![0.0; b_tok * q_dim];
    for i in 0..b_tok * q_dim {
        let sg = c.gate_sig[i];
        d_ctx[i] = dy[i] * sg;
        d_gate[i] = dy[i] * c.ctx_out[i] * sg * (1.0 - sg);
    }

    // 2. Causal GQA Attention + Softmax VJP + local KV-head reduction
    let mut d_q_rot = vec![0.0; b_tok * q_dim];
    let mut d_k_rot = vec![0.0; b_tok * kv_dim];
    let mut d_v = vec![0.0; b_tok * kv_dim];
    for s in 0..g.batch_seqs {
        for h in 0..nh {
            let kh = h / ratio;
            for t in 0..g.seq_len {
                let rt = s * g.seq_len + t;
                let do_t = &d_ctx[rt * q_dim + h * hd..rt * q_dim + (h + 1) * hd];
                let q_t = &c.q_rot[rt * q_dim + h * hd..rt * q_dim + (h + 1) * hd];
                let p_base = ((s * nh + h) * g.seq_len + t) * g.seq_len;

                let mut dp = vec![0.0; t + 1];
                let mut dot_p_dp = 0.0;
                for u in 0..=t {
                    let p_tu = c.probs[p_base + u];
                    let ru = s * g.seq_len + u;
                    let v_u = &c.v_raw[ru * kv_dim + kh * hd..ru * kv_dim + (kh + 1) * hd];
                    let mut acc = 0.0;
                    for j in 0..hd {
                        acc += do_t[j] * v_u[j];
                        d_v[ru * kv_dim + kh * hd + j] += p_tu * do_t[j];
                    }
                    dp[u] = acc;
                    dot_p_dp += p_tu * acc;
                }
                for u in 0..=t {
                    let p_tu = c.probs[p_base + u];
                    let ds_tu = p_tu * (dp[u] - dot_p_dp) * inv_sqrt_hd;
                    let ru = s * g.seq_len + u;
                    for j in 0..hd {
                        d_q_rot[rt * q_dim + h * hd + j] += ds_tu * c.k_rot[ru * kv_dim + kh * hd + j];
                        d_k_rot[ru * kv_dim + kh * hd + j] += ds_tu * q_t[j];
                    }
                }
            }
        }
    }

    // 3. Inverse partial RoPE
    let rope = RopeTable::new(g.seq_len, g.rotary_dim, g.rope_theta);
    let mut d_q_norm = vec![0.0; b_tok * q_dim];
    let mut d_k_norm = vec![0.0; b_tok * kv_dim];
    for s in 0..g.batch_seqs {
        for t in 0..g.seq_len {
            let r = s * g.seq_len + t;
            for h in 0..nh {
                let off = r * q_dim + h * hd;
                let inv = rope.apply_head_f64(&d_q_rot[off..off + hd], t, true);
                d_q_norm[off..off + hd].copy_from_slice(&inv);
            }
            for kh in 0..nkv {
                let off = r * kv_dim + kh * hd;
                let inv = rope.apply_head_f64(&d_k_rot[off..off + hd], t, true);
                d_k_norm[off..off + hd].copy_from_slice(&inv);
            }
        }
    }

    // 4. QK-Norm VJP
    let d_q_raw = rmsnorm_vjp_f64(&c.q_raw, q_norm_w, &c.q_inv, &d_q_norm, b_tok * nh, hd);
    let d_k_raw = rmsnorm_vjp_f64(&c.k_raw, k_norm_w, &c.k_inv, &d_k_norm, b_tok * nkv, hd);

    // 5. Re-interleave [dq_h | dgate_h]
    let mut d_q_gate = vec![0.0; b_tok * 2 * q_dim];
    for r in 0..b_tok {
        for h in 0..nh {
            let dst = r * (2 * q_dim) + h * (2 * hd);
            let src = r * q_dim + h * hd;
            d_q_gate[dst..dst + hd].copy_from_slice(&d_q_raw[src..src + hd]);
            d_q_gate[dst + hd..dst + 2 * hd].copy_from_slice(&d_gate[src..src + hd]);
        }
    }
    (d_q_gate, d_k_raw, d_v)
}

/// Cached forward residuals for `M61` GQA core backward.
#[derive(Clone, Debug)]
pub struct GqaCacheM61 {
    pub q_raw: Vec<Sh>,
    pub gate_raw: Vec<Sh>,
    pub k_raw: Vec<Sh>,
    pub v_raw: Vec<Sh>,
    pub q_inv: Vec<Sh>,
    pub k_inv: Vec<Sh>,
    pub q_rot: Vec<Sh>,
    pub k_rot: Vec<Sh>,
    pub probs: Vec<Sh>,
    pub ctx_out: Vec<Sh>,
    pub gate_sig: Vec<Sh>,
}

/// `M61` GQA core forward: `QK`-Norm -> partial `RoPE` -> causal softmax -> `sigmoid(gate)`.
pub fn gqa_core_fwd_m61(
    q_gate_pre: &[Sh],
    k_pre: &[Sh],
    v_pre: &[Sh],
    q_norm_w: &[f64],
    k_norm_w: &[f64],
    g: GqaGeom,
    ctx: &mut MpcCtx,
    frac: u32,
) -> (Vec<Sh>, GqaCacheM61) {
    let b_tok = g.b_tok();
    let (nh, nkv, hd) = (g.num_heads, g.num_kv_heads, g.head_dim);
    let q_dim = nh * hd;
    let kv_dim = nkv * hd;
    assert_eq!(q_gate_pre.len(), b_tok * 2 * q_dim);

    let mut q_raw = vec![Sh::default(); b_tok * q_dim];
    let mut gate_raw = vec![Sh::default(); b_tok * q_dim];
    for r in 0..b_tok {
        for h in 0..nh {
            let src = r * (2 * q_dim) + h * (2 * hd);
            let dst = r * q_dim + h * hd;
            q_raw[dst..dst + hd].copy_from_slice(&q_gate_pre[src..src + hd]);
            gate_raw[dst..dst + hd].copy_from_slice(&q_gate_pre[src + hd..src + 2 * hd]);
        }
    }

    let (q_normed, q_inv) = rmsnorm_fwd_m61(&q_raw, q_norm_w, b_tok * nh, hd, g.eps, ctx, frac);
    let (k_normed, k_inv) = rmsnorm_fwd_m61(k_pre, k_norm_w, b_tok * nkv, hd, g.eps, ctx, frac);

    let rope = RopeTable::new(g.seq_len, g.rotary_dim, g.rope_theta);
    let q_rot = rope.apply_tensor_m61(&q_normed, nh, hd, false, ctx, frac);
    let k_rot = rope.apply_tensor_m61(&k_normed, nkv, hd, false, ctx, frac);

    let inv_sqrt_hd_q = quant_m61(1.0 / (hd as f64).sqrt(), frac);
    let rows = causal_rows(g);
    // Scores for every causal (row, key) pair in one Beaver batch + two batched truncations.
    let (mut qx, mut ky) = (Vec::new(), Vec::new());
    for &(s, h, kh, t) in &rows {
        let q_off = (s * g.seq_len + t) * q_dim + h * hd;
        for u in 0..=t {
            let k_off = (s * g.seq_len + u) * kv_dim + kh * hd;
            qx.extend_from_slice(&q_rot[q_off..q_off + hd]);
            ky.extend_from_slice(&k_rot[k_off..k_off + hd]);
        }
    }
    let qk = ctx.mul_raw_slice(&qx, &ky);
    let dots: Vec<Sh> = qk.chunks(hd).map(sum_sh).collect();
    let dot_t = ctx.trunc_slice(&dots, frac);
    let scaled: Vec<Sh> = dot_t.iter().map(|&v| MpcCtx::mul_pub(v, inv_sqrt_hd_q)).collect();
    let scores = ctx.trunc_slice(&scaled, frac);

    // Secret-shared row-wise max tournament over all causal rows at once (ZERO open_raw!).
    let row_lens: Vec<usize> = rows.iter().map(|r| r.3 + 1).collect();
    let mx = ctx.max_rows_m61(&scores, &row_lens);
    let mut shifted = Vec::with_capacity(scores.len());
    let mut off = 0;
    for (ri, &len) in row_lens.iter().enumerate() {
        shifted.extend(scores[off..off + len].iter().map(|&v| MpcCtx::sub(v, mx[ri])));
        off += len;
    }
    let exps = ctx.exp_neg_m61_slice(&shifted, frac);
    let sums = row_sums(&exps, &row_lens);
    let inv_sum = ctx.recip_m61_scaled_slice(&sums, frac, frac);
    let p_flat = ctx.fmul_slice(&exps, &repeat_ragged(&inv_sum, &row_lens), frac);
    let mut probs = vec![Sh::default(); g.batch_seqs * nh * g.seq_len * g.seq_len];
    let mut off = 0;
    for (ri, &len) in row_lens.iter().enumerate() {
        probs[ri * g.seq_len..ri * g.seq_len + len].copy_from_slice(&p_flat[off..off + len]);
        off += len;
    }

    // Context = probs @ V for every (row, j) in one Beaver batch + one truncation.
    let (mut px, mut vy) = (Vec::new(), Vec::new());
    let mut off = 0;
    for &(s, _h, kh, t) in &rows {
        for j in 0..hd {
            for u in 0..=t {
                px.push(p_flat[off + u]);
                vy.push(v_pre[(s * g.seq_len + u) * kv_dim + kh * hd + j]);
            }
        }
        off += t + 1;
    }
    let pv = ctx.mul_raw_slice(&px, &vy);
    let mut accs = Vec::with_capacity(rows.len() * hd);
    let mut off = 0;
    for &(_, _, _, t) in &rows {
        for _ in 0..hd {
            accs.push(sum_sh(&pv[off..off + t + 1]));
            off += t + 1;
        }
    }
    let accs_t = ctx.trunc_slice(&accs, frac);
    let mut ctx_out = vec![Sh::default(); b_tok * q_dim];
    for (ri, &(s, h, _, t)) in rows.iter().enumerate() {
        let dst = (s * g.seq_len + t) * q_dim + h * hd;
        ctx_out[dst..dst + hd].copy_from_slice(&accs_t[ri * hd..(ri + 1) * hd]);
    }
    let gate_sig = ctx.sigmoid_m61_slice(&gate_raw, frac);
    let out = ctx.fmul_slice(&ctx_out, &gate_sig, frac);

    let cache = GqaCacheM61 {
        q_raw,
        gate_raw,
        k_raw: k_pre.to_vec(),
        v_raw: v_pre.to_vec(),
        q_inv,
        k_inv,
        q_rot,
        k_rot,
        probs,
        ctx_out,
        gate_sig,
    };
    (out, cache)
}

/// Zero-transcendental `M61` GQA VJP (`0` `exp`, `0` `recip`, `0` `sigmoid`, `0` `inv_sqrt`!):
/// - Gate VJP (`2` batched fixed-point layers),
/// - Softmax VJP `dS = P * (dP - <P, dP>)` (batched over every causal row and key),
/// - Local GQA KV-head reduction (`0` rounds),
/// - Inverse partial RoPE (`0` rounds),
/// - Normalized `QK`-Norm VJP (`0` `s^3` overflow).
pub fn gqa_core_vjp_m61(
    c: &GqaCacheM61,
    q_norm_w: &[f64],
    k_norm_w: &[f64],
    dy: &[Sh],
    g: GqaGeom,
    ctx: &mut MpcCtx,
    frac: u32,
) -> (Vec<Sh>, Vec<Sh>, Vec<Sh>) {
    let b_tok = g.b_tok();
    let (nh, nkv, hd) = (g.num_heads, g.num_kv_heads, g.head_dim);
    let q_dim = nh * hd;
    let kv_dim = nkv * hd;
    let one_sh = MpcCtx::pub_const(to_m61(1i128 << frac));
    let inv_sqrt_hd_q = quant_m61(1.0 / (hd as f64).sqrt(), frac);

    // 1. Sigmoid gate VJP (0 splines): three independent products share one batch.
    let one_m_sg: Vec<Sh> = c.gate_sig.iter().map(|&s| MpcCtx::sub(one_sh, s)).collect();
    let mut r1 = ctx.fmul_many(&[(dy, &c.gate_sig), (dy, &c.ctx_out), (&c.gate_sig, &one_m_sg)], frac);
    let ds_g = r1.pop().unwrap();
    let dy_o = r1.pop().unwrap();
    let d_ctx = r1.pop().unwrap();
    let d_gate = ctx.fmul_slice(&dy_o, &ds_g, frac);

    // 2. Causal Softmax + Attention VJP (0 exp / 0 recip), batched over every (row, key, j).
    let rows = causal_rows(g);
    let row_lens: Vec<usize> = rows.iter().map(|r| r.3 + 1).collect();
    let mut p_flat = Vec::new();
    for (ri, &len) in row_lens.iter().enumerate() {
        p_flat.extend_from_slice(&c.probs[ri * g.seq_len..ri * g.seq_len + len]);
    }
    // dp[row, u] = <dO_row, V_u> (raw, truncated once) and dV[u] += trunc(p_tu * dO_row): one Beaver batch.
    let (mut mx, mut my) = (Vec::new(), Vec::new());
    let mut dv_idx = Vec::new();
    for &(s, h, kh, t) in &rows {
        let o_off = (s * g.seq_len + t) * q_dim + h * hd;
        for u in 0..=t {
            let v_off = (s * g.seq_len + u) * kv_dim + kh * hd;
            mx.extend_from_slice(&d_ctx[o_off..o_off + hd]);
            my.extend_from_slice(&c.v_raw[v_off..v_off + hd]);
        }
    }
    let n_dp = mx.len();
    let mut off = 0;
    for &(s, h, kh, t) in &rows {
        let o_off = (s * g.seq_len + t) * q_dim + h * hd;
        for u in 0..=t {
            let v_off = (s * g.seq_len + u) * kv_dim + kh * hd;
            for j in 0..hd {
                mx.push(p_flat[off + u]);
                my.push(d_ctx[o_off + j]);
                dv_idx.push(v_off + j);
            }
        }
        off += t + 1;
    }
    let prods = ctx.mul_raw_slice(&mx, &my);
    let mut pre: Vec<Sh> = prods[..n_dp].chunks(hd).map(sum_sh).collect();
    let n_rows_keys = pre.len();
    pre.extend_from_slice(&prods[n_dp..]);
    let tr = ctx.trunc_slice(&pre, frac);
    let dp = &tr[..n_rows_keys];
    let mut d_v = vec![Sh::default(); b_tok * kv_dim];
    for (&v, &idx) in tr[n_rows_keys..].iter().zip(&dv_idx) {
        d_v[idx] = MpcCtx::add(d_v[idx], v);
    }
    let pdp = ctx.mul_raw_slice(&p_flat, dp);
    let dot_t = ctx.trunc_slice(&row_sums(&pdp, &row_lens), frac);
    let diff: Vec<Sh> =
        dp.iter().zip(repeat_ragged(&dot_t, &row_lens)).map(|(&d, t)| MpcCtx::sub(d, t)).collect();
    let ds_raw = ctx.fmul_slice(&p_flat, &diff, frac);
    let ds_scaled: Vec<Sh> = ds_raw.iter().map(|&v| MpcCtx::mul_pub(v, inv_sqrt_hd_q)).collect();
    let ds_sc = ctx.trunc_slice(&ds_scaled, frac);
    // dQ[t] += trunc(ds_tu * K[u]) and dK[u] += trunc(ds_tu * Q[t]): one fixed-point batch.
    let (mut ax, mut ay, mut dq_idx, mut dk_idx) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let mut off = 0;
    for &(s, h, kh, t) in &rows {
        let q_off = (s * g.seq_len + t) * q_dim + h * hd;
        for u in 0..=t {
            let k_off = (s * g.seq_len + u) * kv_dim + kh * hd;
            for j in 0..hd {
                ax.push(ds_sc[off + u]);
                ay.push(c.k_rot[k_off + j]);
                dq_idx.push(q_off + j);
            }
        }
        off += t + 1;
    }
    let n_q = ax.len();
    let mut off = 0;
    for &(s, h, kh, t) in &rows {
        let q_off = (s * g.seq_len + t) * q_dim + h * hd;
        for u in 0..=t {
            let k_off = (s * g.seq_len + u) * kv_dim + kh * hd;
            for j in 0..hd {
                ax.push(ds_sc[off + u]);
                ay.push(c.q_rot[q_off + j]);
                dk_idx.push(k_off + j);
            }
        }
        off += t + 1;
    }
    let qk_terms = ctx.fmul_slice(&ax, &ay, frac);
    let mut d_q_rot = vec![Sh::default(); b_tok * q_dim];
    let mut d_k_rot = vec![Sh::default(); b_tok * kv_dim];
    for (&v, &idx) in qk_terms[..n_q].iter().zip(&dq_idx) {
        d_q_rot[idx] = MpcCtx::add(d_q_rot[idx], v);
    }
    for (&v, &idx) in qk_terms[n_q..].iter().zip(&dk_idx) {
        d_k_rot[idx] = MpcCtx::add(d_k_rot[idx], v);
    }

    // 3. Inverse partial RoPE (local orthogonal 2x2 + one batched truncation per tensor)
    let rope = RopeTable::new(g.seq_len, g.rotary_dim, g.rope_theta);
    let d_q_norm = rope.apply_tensor_m61(&d_q_rot, nh, hd, true, ctx, frac);
    let d_k_norm = rope.apply_tensor_m61(&d_k_rot, nkv, hd, true, ctx, frac);

    // 4. Normalized QK-Norm VJP (0 inv_sqrt, 0 s^3 overflow)
    let d_q_raw = rmsnorm_vjp_m61(&c.q_raw, q_norm_w, &c.q_inv, &d_q_norm, b_tok * nh, hd, ctx, frac);
    let d_k_raw = rmsnorm_vjp_m61(&c.k_raw, k_norm_w, &c.k_inv, &d_k_norm, b_tok * nkv, hd, ctx, frac);

    // 5. Re-interleave [dq_h | dgate_h]
    let mut d_q_gate = vec![Sh::default(); b_tok * 2 * q_dim];
    for r in 0..b_tok {
        for h in 0..nh {
            let dst = r * (2 * q_dim) + h * (2 * hd);
            let src = r * q_dim + h * hd;
            d_q_gate[dst..dst + hd].copy_from_slice(&d_q_raw[src..src + hd]);
            d_q_gate[dst + hd..dst + 2 * hd].copy_from_slice(&d_gate[src..src + hd]);
        }
    }
    (d_q_gate, d_k_raw, d_v)
}

// ---------------------------------------------------------------------------------------------------------
// 8. Cross-Entropy Loss Forward + Loss-Scaled Backward
// ---------------------------------------------------------------------------------------------------------

/// Mean cross-entropy loss and `loss_scale`-scaled gradient w.r.t. logits (`b_tok x vocab`).
pub fn cross_entropy_fwd_bwd_f64(
    logits: &[f64],
    targets: &[usize],
    vocab: usize,
    loss_scale: f64,
) -> (f64, Vec<f64>) {
    let b_tok = targets.len();
    assert_eq!(logits.len(), b_tok * vocab);
    let mut loss = 0.0;
    let mut d_logits = vec![0.0; b_tok * vocab];
    let inv_b = loss_scale / (b_tok as f64);
    for t in 0..b_tok {
        let row = &logits[t * vocab..(t + 1) * vocab];
        let mx = row.iter().copied().fold(f64::NEG_INFINITY, f64::max);
        let mut exps = vec![0.0; vocab];
        let mut sum = 0.0;
        for v in 0..vocab {
            let e = (row[v] - mx).exp();
            exps[v] = e;
            sum += e;
        }
        let tgt = targets[t];
        loss += -(row[tgt] - mx - sum.ln()) / (b_tok as f64);
        for v in 0..vocab {
            let p = exps[v] / sum;
            d_logits[t * vocab + v] = (p - if v == tgt { 1.0 } else { 0.0 }) * inv_b;
        }
    }
    (loss, d_logits)
}

/// Pure `M61` secret-shared cross-entropy loss and loss-scaled `d_logits` (`b_tok x vocab`).
///
/// Zero `open_raw` on logits, probabilities, targets, or gradients: runs a secret-shared `max_m61` tournament,
/// oblivious `exp_neg_m61`, oblivious `recip_m61`, oblivious `ln_m61(sum_e)` (never underflows since
/// `sum_e in [1, vocab]`), secret-shared one-hot target selection, and stays 100% inside `M61` shares!
pub fn cross_entropy_fwd_bwd_m61(
    logits: &[Sh],
    targets: &[usize],
    vocab: usize,
    loss_scale: f64,
    ctx: &mut MpcCtx,
    frac: u32,
) -> (Sh, Vec<Sh>) {
    let b_tok = targets.len();
    assert_eq!(logits.len(), b_tok * vocab);
    let recip_out_frac = (frac + 8).min(26);
    let one_scale_hi = 1u64 << recip_out_frac;
    let inv_b_scale = loss_scale / (b_tok as f64);
    let inv_b_exp = inv_b_scale.abs().max(1.0).log2().ceil() as u32;
    let scale_sf = 56u32.saturating_sub(recip_out_frac + inv_b_exp).min(frac);
    let inv_b_scale_q = quant_m61(inv_b_scale, scale_sf);
    let dlog_trunc_shift = recip_out_frac + scale_sf - frac;
    let inv_b_q = quant_m61(1.0 / (b_tok as f64), frac);

    // Secret-shared max tournament across the vocabulary, all rows at once (0 open_raw!).
    let row_lens = vec![vocab; b_tok];
    let mx = ctx.max_rows_m61(logits, &row_lens);
    let shifted: Vec<Sh> = logits.iter().enumerate().map(|(i, &v)| MpcCtx::sub(v, mx[i / vocab])).collect();
    let exps = ctx.exp_neg_m61_slice(&shifted, frac);
    let sum_e = row_sums(&exps, &row_lens);
    // High-precision reciprocal at out_frac = min(frac + 8, 26) AND keep p_hi at 2^recip_out_frac
    // through the loss-scale multiply so 27B vocab V = 248,320 preserves full probability precision!
    let inv_sum = ctx.recip_m61_scaled_slice(&sum_e, frac, recip_out_frac);
    // ln(sum_e) with sum_e in [1, vocab] never underflows!
    let ln_sum = ctx.ln_m61_slice(&sum_e, frac);

    // Secret-shared one-hot target indicator (keeps targets private from custodians too!)
    let y_bits: Vec<Sh> = (0..b_tok * vocab)
        .map(|i| ctx.share_int(if i % vocab == targets[i / vocab] { 1 } else { 0 }))
        .collect();
    // y * shifted (raw) and exps * inv_sum (fixed-point) share one Beaver batch.
    let mut lx = y_bits.clone();
    lx.extend_from_slice(&exps);
    let mut ly = shifted;
    ly.extend(repeat_ragged(&inv_sum, &row_lens));
    let prods = ctx.mul_raw_slice(&lx, &ly);
    let z_tgt = row_sums(&prods[..b_tok * vocab], &row_lens);
    let p_hi = ctx.trunc_slice(&prods[b_tok * vocab..], frac);
    let pre: Vec<Sh> = p_hi
        .iter()
        .zip(&y_bits)
        .map(|(&p, &y)| MpcCtx::mul_pub(MpcCtx::sub(p, MpcCtx::mul_pub(y, one_scale_hi)), inv_b_scale_q))
        .collect();
    let d_logits = ctx.trunc_slice(&pre, dlog_trunc_shift);
    // loss_t = -(z_tgt - ln(sum_e)) = ln(sum_e) - z_tgt
    let loss_acc = (0..b_tok).fold(Sh::default(), |acc, t| MpcCtx::add(acc, MpcCtx::sub(ln_sum[t], z_tgt[t])));
    let loss_sh = ctx.trunc(MpcCtx::mul_pub(loss_acc, inv_b_q), frac);
    (loss_sh, d_logits)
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

/// Repeat each per-row share `d` times (row-major broadcast).
fn repeat_rows(v: &[Sh], d: usize) -> Vec<Sh> {
    v.iter().flat_map(|&s| std::iter::repeat_n(s, d)).collect()
}

/// Batched `trunc(x[i] * wq[i % d], frac)` for a public per-column scale `wq` (`d = wq.len()`).
fn trunc_scaled_cols(ctx: &mut MpcCtx, xs: &[Sh], wq: &[u64], frac: u32) -> Vec<Sh> {
    let d = wq.len();
    let scaled: Vec<Sh> = xs.iter().enumerate().map(|(i, &v)| MpcCtx::mul_pub(v, wq[i % d])).collect();
    ctx.trunc_slice(&scaled, frac)
}

/// Causal attention rows `(seq, head, kv_head, t)` in `(seq, head, t)` order (row `i` owns keys `0..=t`).
fn causal_rows(g: GqaGeom) -> Vec<(usize, usize, usize, usize)> {
    let ratio = g.gqa_ratio();
    let mut rows = Vec::with_capacity(g.batch_seqs * g.num_heads * g.seq_len);
    for s in 0..g.batch_seqs {
        for h in 0..g.num_heads {
            for t in 0..g.seq_len {
                rows.push((s, h, h / ratio, t));
            }
        }
    }
    rows
}

/// Per-row sums of a ragged row-major tensor.
fn row_sums(vals: &[Sh], row_lens: &[usize]) -> Vec<Sh> {
    let mut out = Vec::with_capacity(row_lens.len());
    let mut off = 0;
    for &len in row_lens {
        out.push(sum_sh(&vals[off..off + len]));
        off += len;
    }
    out
}

/// Broadcast one share per row across that row's ragged length.
fn repeat_ragged(per_row: &[Sh], row_lens: &[usize]) -> Vec<Sh> {
    per_row.iter().zip(row_lens).flat_map(|(&v, &len)| std::iter::repeat_n(v, len)).collect()
}
