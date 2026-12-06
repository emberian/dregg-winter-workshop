// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Self-adjoint Walsh-Hadamard + `g128` public-transpose GEMM backends for confidential Bonsai 2.5 training.
//!
//! ## Zero-Cleartext-Opening Custody Invariant
//! No [`PublicGemmTrainBackend`] implementation calls `open_raw` on secret activations or cotangents or
//! derives quantization shifts from secret activation magnitudes:
//! - [`ClearRefTrainBackend`]: strictly per-party local `M61` share-by-public-weight multiplication (`0` comm);
//! - [`SprayedDropletTrainBackend`]: applies a purely public fixed-point shift `pub_shift`, converts `M61`
//!   shares to 3-party `M31` shares via 1-round uniform-pad masking, sprays **each custodian's own `M31` share**
//!   independently through 1D `DRGBRTH1` Cauchy-Ramp + 2-probe private Freivalds Byzantine rejection, and lifts
//!   the 3-party `M31` output shares back to `M61` without ever reconstructing cleartext activations or outputs;
//! - [`SingleKskMultiAStreamTrainBackend`]: uses a purely public shift, converts `M61` shares to 3-party
//!   `Q_STREAM` shares, performs **split-key RLWE encryption** under additive shares of ONE RLWE secret `s`
//!   (with ONE `ksk` and fresh independent `A_r` per row), verifies 2-probe private Freivalds strictly before
//!   decryption, and runs **Okada-Takagi masked serverless joint decryption** directly back into `M61` shares.

use crate::m61::{quant_m61, to_m61, DetRng, MpcCtx, Sh3};
use bonsai_model::hadamard::signed_fwht_f64;
use dark_pouw::stream_reinspire::{
    expand_a_block, expand_ksk_a, tau, StreamParams, Q_STREAM, STREAM_PROTH_MAX_DELTA_BITS, STREAM_Q_BITS,
    STREAM_Q_FOLD,
};
use dark_pouw::xof::Digest;
use dragons_breath_core::field::{
    centered as center31, fadd as add31, finv as inv31, fmul as mul31, fsub as sub31, lift as lift31, Xof, P as M31,
};
use serde::{Deserialize, Serialize};

/// Exclusive signed integer bound enforced by `M31` sprayed matmuls (`2^30`).
pub const M31_SAFE_RANGE: i128 = 1i128 << 30;
const STREAM_M58: u64 = (1u64 << STREAM_Q_BITS) - 1;

/// Choose fractional precision for a public scalar multiplier `c` so `|c| * 2^sf` retains ~18 bits of
/// mantissa precision even for tiny `m_i * hadamard_scale_adjust` while keeping `|val| * quant(c) << 2^59`.
#[inline]
fn choose_public_scale_frac(max_abs_coeff: f64, min_frac: u32) -> u32 {
    if max_abs_coeff <= 0.0 || !max_abs_coeff.is_finite() {
        return min_frac;
    }
    let exp = max_abs_coeff.log2().ceil() as i32;
    (18 - exp).clamp(min_frac as i32, 36) as u32
}

#[inline]
fn hadamard_frot_and_adj(block: usize) -> (u32, f64) {
    let frot = block.trailing_zeros() / 2;
    let adj = (1u64 << frot) as f64 / (block as f64).sqrt();
    (frot, adj)
}

// ---------------------------------------------------------------------------------------------------------
// Unnormalized self-adjoint block Walsh-Hadamard transform on M61 shares (`0` rounds)
// ---------------------------------------------------------------------------------------------------------

/// In-place unnormalized block Walsh-Hadamard transform on a single row of `M61` shares (`0` rounds).
///
/// - Forward (`apply_signs_before = true`): `H_block (signs * v)` (scales amplitude by `sqrt(block)`).
/// - Backward (`apply_signs_before = false`): `signs * (H_block v)` (exact transpose of forward).
pub fn signed_fwht_sh3(buf: &mut [Sh3], signs: &[i8], block: usize, apply_signs_before: bool) {
    assert!(block.is_power_of_two() && block >= 2, "FWHT block {block} must be a power of 2 >= 2");
    assert_eq!(buf.len(), signs.len());
    assert_eq!(buf.len() % block, 0, "length {} not a multiple of block {block}", buf.len());
    if apply_signs_before {
        for (v, &s) in buf.iter_mut().zip(signs) {
            if s < 0 {
                *v = MpcCtx::neg(*v);
            }
        }
    }
    for blk in buf.chunks_exact_mut(block) {
        let mut h = 1;
        while h < block {
            for base in (0..block).step_by(2 * h) {
                for i in base..base + h {
                    let a = blk[i];
                    let b = blk[i + h];
                    blk[i] = MpcCtx::add(a, b);
                    blk[i + h] = MpcCtx::sub(a, b);
                }
            }
            h <<= 1;
        }
    }
    if !apply_signs_before {
        for (v, &s) in buf.iter_mut().zip(signs) {
            if s < 0 {
                *v = MpcCtx::neg(*v);
            }
        }
    }
}

/// In-place orthonormal adjoint block Walsh-Hadamard pullback in `f64`:
/// `signs * (H_block / sqrt(block)) v` (exact transpose of `signed_fwht_f64`).
pub fn signed_fwht_adjoint_f64(v: &mut [f64], signs: &[i8], block: usize) {
    assert!(block.is_power_of_two() && block >= 2);
    assert_eq!(v.len(), signs.len());
    assert_eq!(v.len() % block, 0);
    let scale = 1.0f64 / (block as f64).sqrt();
    for chunk in v.chunks_exact_mut(block) {
        let mut h = 1;
        while h < block {
            for base in (0..block).step_by(2 * h) {
                for i in base..base + h {
                    let a = chunk[i];
                    let b = chunk[i + h];
                    chunk[i] = a + b;
                    chunk[i + h] = a - b;
                }
            }
            h <<= 1;
        }
        for x in chunk.iter_mut() {
            *x *= scale;
        }
    }
    for (x, &s) in v.iter_mut().zip(signs) {
        if s < 0 {
            *x = -*x;
        }
    }
}

// ---------------------------------------------------------------------------------------------------------
// Public Ternary Projection with Self-Adjoint Hadamard + g128 Group-Scale Factorization
// ---------------------------------------------------------------------------------------------------------

/// Public frozen ternary projection `y = x W_pub^T` with block Walsh-Hadamard rotation (`H_512`, `H_1024`,
/// or arbitrary power of 2) and `g128` (or configurable `group_size`) integer group-scale factorization:
///
/// `W_int[row, col] = codes[row, col] * q_groups[row, col / group_size]`, scaled per output row by `row_means[row]`.
#[derive(Clone, Debug)]
pub struct PublicTernaryProj {
    pub tag: u64,
    pub rows: usize,
    pub cols: usize,
    pub hadamard_block: usize,
    pub group_size: usize,
    pub codes: Vec<i8>,
    pub q_groups: Vec<i16>,
    pub row_means: Vec<f64>,
    pub signs: Vec<i8>,
}

impl PublicTernaryProj {
    pub fn from_ternary_scales(
        tag: u64,
        rows: usize,
        cols: usize,
        hadamard_block: usize,
        group_size: usize,
        codes: Vec<i8>,
        group_scales: &[f32],
        signs: Vec<i8>,
        lq: u32,
    ) -> Self {
        assert!(hadamard_block.is_power_of_two() && hadamard_block >= 2);
        assert_eq!(cols % hadamard_block, 0, "cols {cols} not divisible by hadamard_block {hadamard_block}");
        assert_eq!(cols % group_size, 0, "cols {cols} not divisible by group_size {group_size}");
        let ng = cols / group_size;
        assert_eq!(codes.len(), rows * cols);
        assert_eq!(group_scales.len(), rows * ng);
        assert_eq!(signs.len(), cols);
        assert!(lq >= 1 && lq <= 127);

        let mut row_means = vec![0.0f64; rows];
        let mut q_groups = vec![0i16; rows * ng];
        for i in 0..rows {
            let sr = &group_scales[i * ng..(i + 1) * ng];
            let mean_abs = sr.iter().map(|&s| (s as f64).abs()).sum::<f64>() / (ng as f64);
            let m_i = if mean_abs > 0.0 { mean_abs / (lq as f64) } else { 0.0 };
            row_means[i] = m_i;
            for g in 0..ng {
                q_groups[i * ng + g] = if m_i > 0.0 {
                    ((sr[g] as f64) / m_i).round().clamp(-(lq as f64 * 2.0), lq as f64 * 2.0) as i16
                } else {
                    0
                };
            }
        }
        Self { tag, rows, cols, hadamard_block, group_size, codes, q_groups, row_means, signs }
    }

    pub fn random(
        tag: u64,
        rows: usize,
        cols: usize,
        hadamard_block: usize,
        group_size: usize,
        scale: f64,
        lq: u32,
        rng: &mut DetRng,
    ) -> Self {
        let codes: Vec<i8> = (0..rows * cols).map(|_| (rng.next_u64() % 3) as i8 - 1).collect();
        let signs: Vec<i8> = (0..cols).map(|_| if rng.next_u64() & 1 == 0 { 1 } else { -1 }).collect();
        let ng = cols / group_size;
        let group_scales: Vec<f32> = (0..rows * ng)
            .map(|_| {
                let jitter = if lq == 1 { 1.0 } else { 0.75 + 0.5 * rng.uniform_f64() };
                (scale * jitter) as f32
            })
            .collect();
        Self::from_ternary_scales(tag, rows, cols, hadamard_block, group_size, codes, &group_scales, signs, lq)
    }

    pub fn int_matrix_fwd(&self) -> Vec<i32> {
        let ng = self.cols / self.group_size;
        let mut w = vec![0i32; self.cols * self.rows];
        for i in 0..self.rows {
            for k in 0..self.cols {
                let q = self.q_groups[i * ng + k / self.group_size] as i32;
                w[k * self.rows + i] = self.codes[i * self.cols + k] as i32 * q;
            }
        }
        w
    }

    pub fn int_matrix_bwd(&self) -> Vec<i32> {
        let ng = self.cols / self.group_size;
        let mut w = vec![0i32; self.rows * self.cols];
        for i in 0..self.rows {
            for k in 0..self.cols {
                let q = self.q_groups[i * ng + k / self.group_size] as i32;
                w[i * self.cols + k] = self.codes[i * self.cols + k] as i32 * q;
            }
        }
        w
    }

    pub fn fwd_f64(&self, x: &[f64], b: usize) -> Vec<f64> {
        assert_eq!(x.len(), b * self.cols);
        let ng = self.cols / self.group_size;
        let mut y = vec![0.0f64; b * self.rows];
        let mut xr = vec![0.0f64; self.cols];
        for r in 0..b {
            xr.copy_from_slice(&x[r * self.cols..(r + 1) * self.cols]);
            signed_fwht_f64(&mut xr, &self.signs, self.hadamard_block);
            for i in 0..self.rows {
                let crow = &self.codes[i * self.cols..(i + 1) * self.cols];
                let qrow = &self.q_groups[i * ng..(i + 1) * ng];
                let mut acc = 0.0f64;
                for g in 0..ng {
                    let base = g * self.group_size;
                    let mut gsum = 0.0f64;
                    for u in 0..self.group_size {
                        gsum += crow[base + u] as f64 * xr[base + u];
                    }
                    acc += gsum * qrow[g] as f64;
                }
                y[r * self.rows + i] = acc * self.row_means[i];
            }
        }
        y
    }

    pub fn bwd_f64(&self, dy: &[f64], b: usize) -> Vec<f64> {
        assert_eq!(dy.len(), b * self.rows);
        let ng = self.cols / self.group_size;
        let mut dx = vec![0.0f64; b * self.cols];
        let mut dz = vec![0.0f64; self.cols];
        for r in 0..b {
            dz.fill(0.0);
            for i in 0..self.rows {
                let g_tilde = dy[r * self.rows + i] * self.row_means[i];
                let crow = &self.codes[i * self.cols..(i + 1) * self.cols];
                let qrow = &self.q_groups[i * ng..(i + 1) * ng];
                for g in 0..ng {
                    let gq = g_tilde * qrow[g] as f64;
                    let base = g * self.group_size;
                    for u in 0..self.group_size {
                        dz[base + u] += gq * crow[base + u] as f64;
                    }
                }
            }
            signed_fwht_adjoint_f64(&mut dz, &self.signs, self.hadamard_block);
            dx[r * self.cols..(r + 1) * self.cols].copy_from_slice(&dz);
        }
        dx
    }

    /// Forward public projection on `M61` shares via any [`PublicGemmTrainBackend`].
    pub fn fwd_m61<B: PublicGemmTrainBackend>(
        &self,
        x: &[Sh3],
        b: usize,
        ctx: &mut MpcCtx,
        frac: u32,
        backend: &mut B,
    ) -> Result<Vec<Sh3>, String> {
        assert_eq!(x.len(), b * self.cols);
        let (frot, adj) = hadamard_frot_and_adj(self.hadamard_block);
        let mut xr = x.to_vec();
        for r in 0..b {
            signed_fwht_sh3(&mut xr[r * self.cols..(r + 1) * self.cols], &self.signs, self.hadamard_block, true);
        }
        // Purely public magnitude envelope of rotated activations: frac + frot + 2 bits (0 secret leakage!).
        let pub_mag_bits = frac + frot + 2;
        let w_fwd = self.int_matrix_fwd();
        let raw = backend.public_gemm_m61(self.tag << 1, &xr, &w_fwd, b, self.cols, self.rows, ctx, frac, pub_mag_bits)?;
        let max_c = self.row_means.iter().map(|m| (m * adj).abs()).fold(0.0f64, f64::max);
        let sf = choose_public_scale_frac(max_c, frac);
        let mq: Vec<u64> = self.row_means.iter().map(|&m| quant_m61(m * adj, sf)).collect();
        let mut y = vec![Sh3::default(); b * self.rows];
        for r in 0..b {
            for i in 0..self.rows {
                let norm_raw = ctx.trunc(raw[r * self.rows + i], frot);
                y[r * self.rows + i] = ctx.trunc(MpcCtx::mul_pub(norm_raw, mq[i]), sf);
            }
        }
        Ok(y)
    }

    /// Exact transpose backward projection on `M61` shares via any [`PublicGemmTrainBackend`]:
    /// 1. Local pre-scale by O(1) normalized row ratios `m_i / m_ref` (`0` rounds, full precision);
    /// 2. Public integer transpose GEMM `dz = g_tilde * W_int` using public `loss_scale_shift` envelope;
    /// 3. Local self-adjoint Hadamard pullback `s * (H_H / 2^frot) dz` + global scalar `m_ref * adj` (`0` rounds).
    pub fn bwd_m61<B: PublicGemmTrainBackend>(
        &self,
        dy: &[Sh3],
        b: usize,
        ctx: &mut MpcCtx,
        frac: u32,
        loss_scale_shift: u32,
        backend: &mut B,
    ) -> Result<Vec<Sh3>, String> {
        assert_eq!(dy.len(), b * self.rows);
        let m_ref = self.row_means.iter().map(|m| m.abs()).fold(0.0f64, f64::max);
        if m_ref == 0.0 {
            return Ok(vec![ctx.share_int(0); b * self.cols]);
        }
        let ratio_q: Vec<Option<u64>> = self
            .row_means
            .iter()
            .map(|&m| {
                let r = m / m_ref;
                if (r - 1.0).abs() < 1e-12 { None } else { Some(quant_m61(r, frac)) }
            })
            .collect();
        let mut g_tilde = vec![Sh3::default(); b * self.rows];
        for r in 0..b {
            for i in 0..self.rows {
                g_tilde[r * self.rows + i] = match ratio_q[i] {
                    None => dy[r * self.rows + i],
                    Some(rq) => ctx.trunc(MpcCtx::mul_pub(dy[r * self.rows + i], rq), frac),
                };
            }
        }
        // Purely public magnitude envelope for loss-scaled cotangents (scaled by 2^S / b_tok): 0 secret leakage!
        let pub_mag_bits = frac + loss_scale_shift.saturating_sub(b.max(1).ilog2()) + 1;
        let w_bwd = self.int_matrix_bwd();
        let mut dz = backend.public_gemm_m61(
            (self.tag << 1) | 1,
            &g_tilde,
            &w_bwd,
            b,
            self.rows,
            self.cols,
            ctx,
            frac,
            pub_mag_bits,
        )?;
        let (frot, adj) = hadamard_frot_and_adj(self.hadamard_block);
        let global_c = m_ref * adj;
        let sf = choose_public_scale_frac(global_c, frac);
        let gq = quant_m61(global_c, sf);
        for r in 0..b {
            signed_fwht_sh3(&mut dz[r * self.cols..(r + 1) * self.cols], &self.signs, self.hadamard_block, false);
            for c in 0..self.cols {
                let idx = r * self.cols + c;
                let norm_dz = ctx.trunc(dz[idx], frot);
                dz[idx] = ctx.trunc(MpcCtx::mul_pub(norm_dz, gq), sf);
            }
        }
        Ok(dz)
    }
}

/// Evaluate a stacked pair of projections sharing identical Hadamard signs & block size in ONE forward call.
pub fn stacked_pair_fwd_m61<B: PublicGemmTrainBackend>(
    a: &PublicTernaryProj,
    b_proj: &PublicTernaryProj,
    x: &[Sh3],
    b: usize,
    ctx: &mut MpcCtx,
    frac: u32,
    backend: &mut B,
) -> Result<(Vec<Sh3>, Vec<Sh3>), String> {
    if a.cols != b_proj.cols || a.signs != b_proj.signs || a.hadamard_block != b_proj.hadamard_block {
        let ya = a.fwd_m61(x, b, ctx, frac, backend)?;
        let yb = b_proj.fwd_m61(x, b, ctx, frac, backend)?;
        return Ok((ya, yb));
    }
    let k = a.cols;
    let na = a.rows;
    let nb = b_proj.rows;
    let n_tot = na + nb;
    let (frot, adj) = hadamard_frot_and_adj(a.hadamard_block);
    let mut xr = x.to_vec();
    for r in 0..b {
        signed_fwht_sh3(&mut xr[r * k..(r + 1) * k], &a.signs, a.hadamard_block, true);
    }
    let wa = a.int_matrix_fwd();
    let wb = b_proj.int_matrix_fwd();
    let mut w_stack = vec![0i32; k * n_tot];
    for c in 0..k {
        w_stack[c * n_tot..c * n_tot + na].copy_from_slice(&wa[c * na..(c + 1) * na]);
        w_stack[c * n_tot + na..(c + 1) * n_tot].copy_from_slice(&wb[c * nb..(c + 1) * nb]);
    }
    let stack_tag = (a.tag.wrapping_mul(0x9E37_79B9) ^ b_proj.tag) << 1;
    let pub_mag_bits = frac + frot + 2;
    let raw = backend.public_gemm_m61(stack_tag, &xr, &w_stack, b, k, n_tot, ctx, frac, pub_mag_bits)?;
    let max_a = a.row_means.iter().map(|m| (m * adj).abs()).fold(0.0f64, f64::max);
    let max_b = b_proj.row_means.iter().map(|m| (m * adj).abs()).fold(0.0f64, f64::max);
    let sfa = choose_public_scale_frac(max_a, frac);
    let sfb = choose_public_scale_frac(max_b, frac);
    let ma: Vec<u64> = a.row_means.iter().map(|&m| quant_m61(m * adj, sfa)).collect();
    let mb: Vec<u64> = b_proj.row_means.iter().map(|&m| quant_m61(m * adj, sfb)).collect();
    let mut ya = vec![Sh3::default(); b * na];
    let mut yb = vec![Sh3::default(); b * nb];
    for r in 0..b {
        for i in 0..na {
            let nr = ctx.trunc(raw[r * n_tot + i], frot);
            ya[r * na + i] = ctx.trunc(MpcCtx::mul_pub(nr, ma[i]), sfa);
        }
        for i in 0..nb {
            let nr = ctx.trunc(raw[r * n_tot + na + i], frot);
            yb[r * nb + i] = ctx.trunc(MpcCtx::mul_pub(nr, mb[i]), sfb);
        }
    }
    Ok((ya, yb))
}

/// Exact transpose backward for a stacked pair `[a | b]^T` in ONE public integer GEMM + ONE local Hadamard pullback.
pub fn stacked_pair_bwd_m61<B: PublicGemmTrainBackend>(
    a: &PublicTernaryProj,
    b_proj: &PublicTernaryProj,
    dy_a: &[Sh3],
    dy_b: &[Sh3],
    b: usize,
    ctx: &mut MpcCtx,
    frac: u32,
    loss_scale_shift: u32,
    backend: &mut B,
) -> Result<Vec<Sh3>, String> {
    if a.cols != b_proj.cols || a.signs != b_proj.signs || a.hadamard_block != b_proj.hadamard_block {
        let dxa = a.bwd_m61(dy_a, b, ctx, frac, loss_scale_shift, backend)?;
        let dxb = b_proj.bwd_m61(dy_b, b, ctx, frac, loss_scale_shift, backend)?;
        return Ok(dxa.iter().zip(&dxb).map(|(&u, &v)| MpcCtx::add(u, v)).collect());
    }
    let k = a.cols;
    let na = a.rows;
    let nb = b_proj.rows;
    let n_tot = na + nb;
    let m_ref = a.row_means.iter().chain(&b_proj.row_means).map(|m| m.abs()).fold(0.0f64, f64::max);
    if m_ref == 0.0 {
        return Ok(vec![ctx.share_int(0); b * k]);
    }
    let mk_r = |ms: &[f64]| -> Vec<Option<u64>> {
        ms.iter()
            .map(|&m| {
                let r = m / m_ref;
                if (r - 1.0).abs() < 1e-12 { None } else { Some(quant_m61(r, frac)) }
            })
            .collect()
    };
    let (ra, rb) = (mk_r(&a.row_means), mk_r(&b_proj.row_means));
    let mut g_stack = vec![Sh3::default(); b * n_tot];
    for r in 0..b {
        for i in 0..na {
            g_stack[r * n_tot + i] = match ra[i] {
                None => dy_a[r * na + i],
                Some(rq) => ctx.trunc(MpcCtx::mul_pub(dy_a[r * na + i], rq), frac),
            };
        }
        for i in 0..nb {
            g_stack[r * n_tot + na + i] = match rb[i] {
                None => dy_b[r * nb + i],
                Some(rq) => ctx.trunc(MpcCtx::mul_pub(dy_b[r * nb + i], rq), frac),
            };
        }
    }
    let mut w_stack = Vec::with_capacity(n_tot * k);
    w_stack.extend_from_slice(&a.int_matrix_bwd());
    w_stack.extend_from_slice(&b_proj.int_matrix_bwd());
    let stack_tag = ((a.tag.wrapping_mul(0x9E37_79B9) ^ b_proj.tag) << 1) | 1;
    let pub_mag_bits = frac + loss_scale_shift.saturating_sub(b.max(1).ilog2()) + 1;
    let mut dz = backend.public_gemm_m61(stack_tag, &g_stack, &w_stack, b, n_tot, k, ctx, frac, pub_mag_bits)?;
    let (frot, adj) = hadamard_frot_and_adj(a.hadamard_block);
    let global_c = m_ref * adj;
    let sf = choose_public_scale_frac(global_c, frac);
    let gq = quant_m61(global_c, sf);
    for r in 0..b {
        signed_fwht_sh3(&mut dz[r * k..(r + 1) * k], &a.signs, a.hadamard_block, false);
        for c in 0..k {
            let idx = r * k + c;
            let norm_dz = ctx.trunc(dz[idx], frot);
            dz[idx] = ctx.trunc(MpcCtx::mul_pub(norm_dz, gq), sf);
        }
    }
    Ok(dz)
}

/// Evaluate a stacked triple `[q | k | v]` in ONE forward public GEMM call when Hadamard signs match.
pub fn stacked_triple_fwd_m61<B: PublicGemmTrainBackend>(
    a: &PublicTernaryProj,
    b_proj: &PublicTernaryProj,
    c_proj: &PublicTernaryProj,
    x: &[Sh3],
    b: usize,
    ctx: &mut MpcCtx,
    frac: u32,
    backend: &mut B,
) -> Result<(Vec<Sh3>, Vec<Sh3>, Vec<Sh3>), String> {
    if a.cols != b_proj.cols
        || a.cols != c_proj.cols
        || a.signs != b_proj.signs
        || a.signs != c_proj.signs
        || a.hadamard_block != b_proj.hadamard_block
        || a.hadamard_block != c_proj.hadamard_block
    {
        return Ok((
            a.fwd_m61(x, b, ctx, frac, backend)?,
            b_proj.fwd_m61(x, b, ctx, frac, backend)?,
            c_proj.fwd_m61(x, b, ctx, frac, backend)?,
        ));
    }
    let k = a.cols;
    let (na, nb, nc) = (a.rows, b_proj.rows, c_proj.rows);
    let n_tot = na + nb + nc;
    let (frot, adj) = hadamard_frot_and_adj(a.hadamard_block);
    let mut xr = x.to_vec();
    for r in 0..b {
        signed_fwht_sh3(&mut xr[r * k..(r + 1) * k], &a.signs, a.hadamard_block, true);
    }
    let (wa, wb, wc) = (a.int_matrix_fwd(), b_proj.int_matrix_fwd(), c_proj.int_matrix_fwd());
    let mut w_stack = vec![0i32; k * n_tot];
    for c in 0..k {
        w_stack[c * n_tot..c * n_tot + na].copy_from_slice(&wa[c * na..(c + 1) * na]);
        w_stack[c * n_tot + na..c * n_tot + na + nb].copy_from_slice(&wb[c * nb..(c + 1) * nb]);
        w_stack[c * n_tot + na + nb..(c + 1) * n_tot].copy_from_slice(&wc[c * nc..(c + 1) * nc]);
    }
    let stack_tag = (a.tag.wrapping_mul(31) ^ b_proj.tag.wrapping_mul(17) ^ c_proj.tag) << 1;
    let pub_mag_bits = frac + frot + 2;
    let raw = backend.public_gemm_m61(stack_tag, &xr, &w_stack, b, k, n_tot, ctx, frac, pub_mag_bits)?;
    let max_a = a.row_means.iter().map(|m| (m * adj).abs()).fold(0.0f64, f64::max);
    let max_b = b_proj.row_means.iter().map(|m| (m * adj).abs()).fold(0.0f64, f64::max);
    let max_c = c_proj.row_means.iter().map(|m| (m * adj).abs()).fold(0.0f64, f64::max);
    let sfa = choose_public_scale_frac(max_a, frac);
    let sfb = choose_public_scale_frac(max_b, frac);
    let sfc = choose_public_scale_frac(max_c, frac);
    let ma: Vec<u64> = a.row_means.iter().map(|&m| quant_m61(m * adj, sfa)).collect();
    let mb: Vec<u64> = b_proj.row_means.iter().map(|&m| quant_m61(m * adj, sfb)).collect();
    let mc: Vec<u64> = c_proj.row_means.iter().map(|&m| quant_m61(m * adj, sfc)).collect();
    let mut ya = vec![Sh3::default(); b * na];
    let mut yb = vec![Sh3::default(); b * nb];
    let mut yc = vec![Sh3::default(); b * nc];
    for r in 0..b {
        for i in 0..na {
            let nr = ctx.trunc(raw[r * n_tot + i], frot);
            ya[r * na + i] = ctx.trunc(MpcCtx::mul_pub(nr, ma[i]), sfa);
        }
        for i in 0..nb {
            let nr = ctx.trunc(raw[r * n_tot + na + i], frot);
            yb[r * nb + i] = ctx.trunc(MpcCtx::mul_pub(nr, mb[i]), sfb);
        }
        for i in 0..nc {
            let nr = ctx.trunc(raw[r * n_tot + na + nb + i], frot);
            yc[r * nc + i] = ctx.trunc(MpcCtx::mul_pub(nr, mc[i]), sfc);
        }
    }
    Ok((ya, yb, yc))
}

/// Exact transpose backward for stacked `[q | k | v]^T` in ONE public integer GEMM + ONE local Hadamard pullback.
pub fn stacked_triple_bwd_m61<B: PublicGemmTrainBackend>(
    a: &PublicTernaryProj,
    b_proj: &PublicTernaryProj,
    c_proj: &PublicTernaryProj,
    dy_a: &[Sh3],
    dy_b: &[Sh3],
    dy_c: &[Sh3],
    b: usize,
    ctx: &mut MpcCtx,
    frac: u32,
    loss_scale_shift: u32,
    backend: &mut B,
) -> Result<Vec<Sh3>, String> {
    if a.cols != b_proj.cols
        || a.cols != c_proj.cols
        || a.signs != b_proj.signs
        || a.signs != c_proj.signs
        || a.hadamard_block != b_proj.hadamard_block
        || a.hadamard_block != c_proj.hadamard_block
    {
        let dxa = a.bwd_m61(dy_a, b, ctx, frac, loss_scale_shift, backend)?;
        let dxb = b_proj.bwd_m61(dy_b, b, ctx, frac, loss_scale_shift, backend)?;
        let dxc = c_proj.bwd_m61(dy_c, b, ctx, frac, loss_scale_shift, backend)?;
        return Ok((0..dxa.len()).map(|i| MpcCtx::add(MpcCtx::add(dxa[i], dxb[i]), dxc[i])).collect());
    }
    let k = a.cols;
    let (na, nb, nc) = (a.rows, b_proj.rows, c_proj.rows);
    let n_tot = na + nb + nc;
    let m_ref = a
        .row_means
        .iter()
        .chain(&b_proj.row_means)
        .chain(&c_proj.row_means)
        .map(|m| m.abs())
        .fold(0.0f64, f64::max);
    if m_ref == 0.0 {
        return Ok(vec![ctx.share_int(0); b * k]);
    }
    let mk_r = |ms: &[f64]| -> Vec<Option<u64>> {
        ms.iter()
            .map(|&m| {
                let r = m / m_ref;
                if (r - 1.0).abs() < 1e-12 { None } else { Some(quant_m61(r, frac)) }
            })
            .collect()
    };
    let (ra, rb, rc) = (mk_r(&a.row_means), mk_r(&b_proj.row_means), mk_r(&c_proj.row_means));
    let mut g_stack = vec![Sh3::default(); b * n_tot];
    for r in 0..b {
        for i in 0..na {
            g_stack[r * n_tot + i] = match ra[i] {
                None => dy_a[r * na + i],
                Some(rq) => ctx.trunc(MpcCtx::mul_pub(dy_a[r * na + i], rq), frac),
            };
        }
        for i in 0..nb {
            g_stack[r * n_tot + na + i] = match rb[i] {
                None => dy_b[r * nb + i],
                Some(rq) => ctx.trunc(MpcCtx::mul_pub(dy_b[r * nb + i], rq), frac),
            };
        }
        for i in 0..nc {
            g_stack[r * n_tot + na + nb + i] = match rc[i] {
                None => dy_c[r * nc + i],
                Some(rq) => ctx.trunc(MpcCtx::mul_pub(dy_c[r * nc + i], rq), frac),
            };
        }
    }
    let mut w_stack = Vec::with_capacity(n_tot * k);
    w_stack.extend_from_slice(&a.int_matrix_bwd());
    w_stack.extend_from_slice(&b_proj.int_matrix_bwd());
    w_stack.extend_from_slice(&c_proj.int_matrix_bwd());
    let stack_tag = ((a.tag.wrapping_mul(31) ^ b_proj.tag.wrapping_mul(17) ^ c_proj.tag) << 1) | 1;
    let pub_mag_bits = frac + loss_scale_shift.saturating_sub(b.max(1).ilog2()) + 1;
    let mut dz = backend.public_gemm_m61(stack_tag, &g_stack, &w_stack, b, n_tot, k, ctx, frac, pub_mag_bits)?;
    let (frot, adj) = hadamard_frot_and_adj(a.hadamard_block);
    let global_c = m_ref * adj;
    let sf = choose_public_scale_frac(global_c, frac);
    let gq = quant_m61(global_c, sf);
    for r in 0..b {
        signed_fwht_sh3(&mut dz[r * k..(r + 1) * k], &a.signs, a.hadamard_block, false);
        for c in 0..k {
            let idx = r * k + c;
            let norm_dz = ctx.trunc(dz[idx], frot);
            dz[idx] = ctx.trunc(MpcCtx::mul_pub(norm_dz, gq), sf);
        }
    }
    Ok(dz)
}

/// Public dense projection for tiny non-ternary GDN `a_proj` / `b_proj` (`D -> NV`) and `lm_head` (`D -> V`).
#[derive(Clone, Debug)]
pub struct PublicDenseProj {
    pub rows: usize,
    pub cols: usize,
    pub w: Vec<f64>,
}

impl PublicDenseProj {
    pub fn random(rows: usize, cols: usize, scale: f64, rng: &mut DetRng) -> Self {
        let w = (0..rows * cols).map(|_| rng.normal_f64() * scale).collect();
        Self { rows, cols, w }
    }

    pub fn fwd_f64(&self, x: &[f64], b: usize) -> Vec<f64> {
        let mut y = vec![0.0; b * self.rows];
        for r in 0..b {
            for i in 0..self.rows {
                let mut acc = 0.0;
                for c in 0..self.cols {
                    acc += x[r * self.cols + c] * self.w[i * self.cols + c];
                }
                y[r * self.rows + i] = acc;
            }
        }
        y
    }

    pub fn bwd_f64(&self, dy: &[f64], b: usize) -> Vec<f64> {
        let mut dx = vec![0.0; b * self.cols];
        for r in 0..b {
            for i in 0..self.rows {
                let g = dy[r * self.rows + i];
                for c in 0..self.cols {
                    dx[r * self.cols + c] += g * self.w[i * self.cols + c];
                }
            }
        }
        dx
    }

    pub fn fwd_m61(&self, x: &[Sh3], b: usize, ctx: &mut MpcCtx, frac: u32) -> Vec<Sh3> {
        let wq: Vec<u64> = self.w.iter().map(|&v| quant_m61(v, frac)).collect();
        let mut y = vec![Sh3::default(); b * self.rows];
        for r in 0..b {
            for i in 0..self.rows {
                let mut acc = Sh3::default();
                for c in 0..self.cols {
                    acc = MpcCtx::add(acc, MpcCtx::mul_pub(x[r * self.cols + c], wq[i * self.cols + c]));
                }
                y[r * self.rows + i] = ctx.trunc(acc, frac);
            }
        }
        y
    }

    pub fn bwd_m61(&self, dy: &[Sh3], b: usize, ctx: &mut MpcCtx, frac: u32) -> Vec<Sh3> {
        let wq: Vec<u64> = self.w.iter().map(|&v| quant_m61(v, frac)).collect();
        let mut dx = vec![Sh3::default(); b * self.cols];
        for r in 0..b {
            for c in 0..self.cols {
                let mut acc = Sh3::default();
                for i in 0..self.rows {
                    acc = MpcCtx::add(acc, MpcCtx::mul_pub(dy[r * self.rows + i], wq[i * self.cols + c]));
                }
                dx[r * self.cols + c] = ctx.trunc(acc, frac);
            }
        }
        dx
    }
}

// ---------------------------------------------------------------------------------------------------------
// Pluggable Public-GEMM Training Backend Trait + Audit Stats
// ---------------------------------------------------------------------------------------------------------

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PublicBackendStats {
    pub calls: u64,
    pub total_rows: u64,
    pub spray_poisoners_caught: u64,
    pub spray_honest_blamed: u64,
    pub m31_range_violations: u64,
    pub ksk_count: u64,
    pub horner_chains: u64,
    pub naive_multi_ksk_horner_chains: u64,
    pub stream_tamper_rejected: u64,
    pub stream_sk_reads: u64,
    pub stream_sk_reads_on_tamper: u64,
}

/// Pluggable untrusted-worker public integer GEMM backend for both forward `X * W_int` and
/// backward transpose `G_tilde * W_int^T` over `M61` shares.
///
/// `pub_mag_bits` is a **purely public** architectural magnitude upper bound (never derived from secret values).
pub trait PublicGemmTrainBackend {
    fn name(&self) -> &'static str;

    fn public_gemm_m61(
        &mut self,
        tag: u64,
        x_sh: &[Sh3],
        w_int: &[i32],
        b: usize,
        k: usize,
        n: usize,
        ctx: &mut MpcCtx,
        frac: u32,
        pub_mag_bits: u32,
    ) -> Result<Vec<Sh3>, String>;

    fn stats(&self) -> &PublicBackendStats;
}

// ---------------------------------------------------------------------------------------------------------
// Backend 1: ClearRefTrainBackend (Exact M61 Share-Local Reference — ZERO open_raw!)
// ---------------------------------------------------------------------------------------------------------

/// Deterministic exact `M61` share-local public GEMM backend (`0` communication, `0` rounds, `0` secret openings).
#[derive(Clone, Debug, Default)]
pub struct ClearRefTrainBackend {
    pub stats: PublicBackendStats,
}

impl ClearRefTrainBackend {
    pub fn new() -> Self {
        Self::default()
    }
}

impl PublicGemmTrainBackend for ClearRefTrainBackend {
    fn name(&self) -> &'static str {
        "ClearRefTrainBackend(M61)"
    }

    fn public_gemm_m61(
        &mut self,
        _tag: u64,
        x_sh: &[Sh3],
        w_int: &[i32],
        b: usize,
        k: usize,
        n: usize,
        _ctx: &mut MpcCtx,
        _frac: u32,
        _pub_mag_bits: u32,
    ) -> Result<Vec<Sh3>, String> {
        if x_sh.len() != b * k || w_int.len() != k * n {
            return Err("ClearRefTrainBackend shape mismatch".into());
        }
        let mut out = vec![Sh3::default(); b * n];
        for r in 0..b {
            for c in 0..k {
                let xv = x_sh[r * k + c];
                let wrow = &w_int[c * n..(c + 1) * n];
                let orow = &mut out[r * n..(r + 1) * n];
                for j in 0..n {
                    let w = wrow[j];
                    if w == 0 {
                        continue;
                    } else if w == 1 {
                        orow[j] = MpcCtx::add(orow[j], xv);
                    } else if w == -1 {
                        orow[j] = MpcCtx::sub(orow[j], xv);
                    } else {
                        orow[j] = MpcCtx::add(orow[j], MpcCtx::mul_pub(xv, to_m61(w as i128)));
                    }
                }
            }
        }
        self.stats.calls += 1;
        self.stats.total_rows += b as u64;
        Ok(out)
    }

    fn stats(&self) -> &PublicBackendStats {
        &self.stats
    }
}

// ---------------------------------------------------------------------------------------------------------
// Backend 2: SprayedDropletTrainBackend (Per-Share DRGBRTH1 M31 Spraying — ZERO open_raw!)
// ---------------------------------------------------------------------------------------------------------

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SprayedConfig {
    pub ramp_t: usize,
    pub drop_rate: f64,
    pub byzantine_rate: f64,
    pub target_int_bits: u32,
    pub seed: u64,
}

impl Default for SprayedConfig {
    fn default() -> Self {
        Self {
            ramp_t: 2,
            drop_rate: 0.25,
            byzantine_rate: 0.10,
            target_int_bits: 12,
            seed: 0xD46B_4711,
        }
    }
}

/// Share-linear `DRGBRTH1` `M31` 1D Spot-GPU Cauchy-ramp sprayed public GEMM backend.
///
/// Never reconstructs cleartext activations or cotangents:
/// 1. Computes a **purely public** power-of-2 shift `pub_shift` from `(pub_mag_bits, max_col_l1, target_int_bits)`;
/// 2. Truncates shares via genuine masked [`MpcCtx::trunc`] and converts `M61` shares to 3-party `M31` shares
///    via 1-round uniform-pad [`MpcCtx::convert_m61_to_mod_q`];
/// 3. Each custodian `p in 0..3` independently sprays its own `M31` share matrix through the Cauchy-Ramp
///    spot-GPU fleet with 2-probe private Freivalds verification strictly before peeling;
/// 4. Lifts the 3-party `M31` output shares back to `M61` via [`MpcCtx::convert_m31_to_m61`] and rescales
///    locally by `2^pub_shift`.
#[derive(Clone, Debug)]
pub struct SprayedDropletTrainBackend {
    pub cfg: SprayedConfig,
    pub stats: PublicBackendStats,
    call_seq: u64,
}

impl SprayedDropletTrainBackend {
    pub fn new(cfg: SprayedConfig) -> Self {
        Self { cfg, stats: PublicBackendStats::default(), call_seq: 0 }
    }

    /// Spray a single field matrix `xf` (`b x k` elements in `F_{M31}`) against public `W_int` (`k x n`),
    /// returning `xf * W_int mod M31` (`b x n` in `F_{M31}`) after 2-probe private Freivalds rejection.
    pub fn spray_m31_field_matmul(
        &mut self,
        tag: u64,
        xf: &[u32],
        w_int: &[i32],
        b: usize,
        k: usize,
        n: usize,
    ) -> Result<Vec<u32>, String> {
        if xf.len() != b * k || w_int.len() != k * n {
            return Err("SprayedDropletTrainBackend shape mismatch".into());
        }
        let wf: Vec<u32> = w_int.iter().map(|&v| lift31(v as i64)).collect();

        let k_blocks = if b >= 8 && b % 4 == 0 {
            4
        } else if b >= 2 && b % 2 == 0 {
            2
        } else {
            1
        };
        let rb = b / k_blocks;
        let ramp_t = self.cfg.ramp_t.max(1);
        let total_unknowns = k_blocks + ramp_t;

        self.call_seq += 1;
        let mut xof = Xof::new(&[
            b"bonsai-lora/drgbrth1-1d",
            &self.cfg.seed.to_le_bytes(),
            &tag.to_le_bytes(),
            &self.call_seq.to_le_bytes(),
        ]);

        let masks: Vec<Vec<u32>> = (0..ramp_t).map(|_| (0..rb * k).map(|_| xof.m31()).collect()).collect();

        // Two client-private Freivalds probes r_0, r_1 in M31^N and precomputed W * r_p in M31^K.
        let probes: [Vec<u32>; 2] = std::array::from_fn(|_| (0..n).map(|_| xof.m31()).collect());
        let probe_images: [Vec<u32>; 2] = std::array::from_fn(|p_idx| {
            let pr = &probes[p_idx];
            (0..k)
                .map(|c| {
                    let mut acc = 0u128;
                    let wrow = &wf[c * n..(c + 1) * n];
                    for j in 0..n {
                        acc += (wrow[j] as u128) * (pr[j] as u128);
                    }
                    (acc % (M31 as u128)) as u32
                })
                .collect()
        });

        let drop_pct = (self.cfg.drop_rate.clamp(0.0, 0.70) * 100.0).round() as u64;
        let byz_pct = (self.cfg.byzantine_rate.clamp(0.0, 0.45) * 100.0).round() as u64;
        let n_droplets = (total_unknowns * 6).max(total_unknowns + 16);
        let mut good_rows: Vec<(Vec<u32>, Vec<u32>)> = Vec::with_capacity(total_unknowns);

        for m in 0..n_droplets {
            if good_rows.len() == total_unknowns {
                break;
            }
            let alpha = (1000 + m) as u32;
            let coeffs: Vec<u32> = (0..total_unknowns).map(|j| inv31(sub31(alpha, (j + 1) as u32))).collect();
            let mut q = vec![0u32; rb * k];
            for j in 0..k_blocks {
                let cj = coeffs[j];
                let base = j * rb * k;
                for idx in 0..rb * k {
                    q[idx] = add31(q[idx], mul31(cj, xf[base + idx]));
                }
            }
            for t in 0..ramp_t {
                let ct = coeffs[k_blocks + t];
                for idx in 0..rb * k {
                    q[idx] = add31(q[idx], mul31(ct, masks[t][idx]));
                }
            }

            let roll = xof.below(100);
            if roll < drop_pct {
                continue;
            }
            let is_byz = roll < drop_pct + byz_pct;

            let mut resp = vec![0u32; rb * n];
            for r in 0..rb {
                for c in 0..k {
                    let qv = q[r * k + c] as u64;
                    if qv == 0 {
                        continue;
                    }
                    let wrow = &wf[c * n..(c + 1) * n];
                    let orow = &mut resp[r * n..(r + 1) * n];
                    for j in 0..n {
                        orow[j] = ((orow[j] as u64 + qv * wrow[j] as u64) % (M31 as u64)) as u32;
                    }
                }
            }
            if is_byz {
                let pos = (xof.below((rb * n) as u64)) as usize;
                let delta = 1 + (xof.below(997) as u32);
                resp[pos] = add31(resp[pos], delta);
            }

            // Private 2-probe Freivalds spark check strictly BEFORE peeling.
            let mut pass = true;
            for p_idx in 0..2 {
                let pr = &probes[p_idx];
                let wr = &probe_images[p_idx];
                for r in 0..rb {
                    let mut lhs = 0u128;
                    for j in 0..n {
                        lhs += (resp[r * n + j] as u128) * (pr[j] as u128);
                    }
                    let mut rhs = 0u128;
                    for c in 0..k {
                        rhs += (q[r * k + c] as u128) * (wr[c] as u128);
                    }
                    if (lhs % (M31 as u128)) != (rhs % (M31 as u128)) {
                        pass = false;
                        break;
                    }
                }
                if !pass {
                    break;
                }
            }
            if !pass {
                if is_byz {
                    self.stats.spray_poisoners_caught += 1;
                } else {
                    self.stats.spray_honest_blamed += 1;
                }
                continue;
            }
            good_rows.push((coeffs, resp));
        }

        if good_rows.len() < total_unknowns {
            return Err("SprayedDropletTrainBackend: insufficient droplets survived straggler/Byzantine budget".into());
        }

        // Gauss-Jordan Cauchy inversion over M31
        let d = total_unknowns;
        let mut aug = vec![vec![0u32; 2 * d]; d];
        for i in 0..d {
            for j in 0..d {
                aug[i][j] = good_rows[i].0[j];
            }
            aug[i][d + i] = 1;
        }
        for col in 0..d {
            let piv = (col..d).find(|&r| aug[r][col] != 0).ok_or("singular Cauchy matrix")?;
            aug.swap(col, piv);
            let inv_p = inv31(aug[col][col]);
            for j in col..2 * d {
                aug[col][j] = mul31(aug[col][j], inv_p);
            }
            for r in 0..d {
                if r != col && aug[r][col] != 0 {
                    let f = aug[r][col];
                    for j in col..2 * d {
                        aug[r][j] = sub31(aug[r][j], mul31(f, aug[col][j]));
                    }
                }
            }
        }

        let mut out = vec![0u32; b * n];
        for blk in 0..k_blocks {
            let base = blk * rb * n;
            for idx in 0..rb * n {
                let mut acc = 0u128;
                for i in 0..d {
                    acc += (aug[blk][d + i] as u128) * (good_rows[i].1[idx] as u128);
                }
                out[base + idx] = (acc % (M31 as u128)) as u32;
            }
        }
        Ok(out)
    }

    /// Direct signed integer sprayed matmul with hard `< 2^30` `M31` range guard (for cleartext range tests).
    pub fn spray_exact_int_matmul(
        &mut self,
        tag: u64,
        x_int: &[i64],
        w_int: &[i32],
        b: usize,
        k: usize,
        n: usize,
    ) -> Result<Vec<i64>, String> {
        let mut x_col_max = vec![0i128; k];
        for r in 0..b {
            for c in 0..k {
                let a = (x_int[r * k + c] as i128).abs();
                if a > x_col_max[c] {
                    x_col_max[c] = a;
                }
            }
        }
        for j in 0..n {
            let mut bound = 0i128;
            for c in 0..k {
                bound += (w_int[c * n + j] as i128).abs() * x_col_max[c];
            }
            if bound >= M31_SAFE_RANGE {
                self.stats.m31_range_violations += 1;
                return Err(format!("M31 range guard refused projection tag={tag}: bound {bound} >= 2^30"));
            }
        }
        let xf: Vec<u32> = x_int.iter().map(|&v| lift31(v)).collect();
        let yf = self.spray_m31_field_matmul(tag, &xf, w_int, b, k, n)?;
        Ok(yf.into_iter().map(center31).collect())
    }
}

impl PublicGemmTrainBackend for SprayedDropletTrainBackend {
    fn name(&self) -> &'static str {
        "SprayedDropletTrainBackend(DRGBRTH1-M31-ShareLinear)"
    }

    fn public_gemm_m61(
        &mut self,
        tag: u64,
        x_sh: &[Sh3],
        w_int: &[i32],
        b: usize,
        k: usize,
        n: usize,
        ctx: &mut MpcCtx,
        _frac: u32,
        pub_mag_bits: u32,
    ) -> Result<Vec<Sh3>, String> {
        if x_sh.len() != b * k || w_int.len() != k * n {
            return Err("SprayedDropletTrainBackend shape mismatch".into());
        }
        // 1. Purely PUBLIC shift from public weight L1 norm & public magnitude bound (0 secret bits leaked!).
        let max_col_l1: i128 = (0..n)
            .map(|j| (0..k).map(|c| (w_int[c * n + j] as i128).abs()).sum::<i128>())
            .max()
            .unwrap_or(1)
            .max(1);
        let int_cap = ((1u64 << (self.cfg.target_int_bits - 1)) - 1) as i128;
        let range_cap = ((M31_SAFE_RANGE - 1) / max_col_l1).max(1);
        let eff_cap = int_cap.min(range_cap) as u64;
        if eff_cap == 0 {
            self.stats.m31_range_violations += 1;
            return Err(format!("M31 public column L1 norm {max_col_l1} exceeds 2^30"));
        }
        let avail_bits = 63 - eff_cap.leading_zeros();
        let pub_shift = pub_mag_bits.saturating_sub(avail_bits);

        // 2. Truncate M61 shares by public shift and convert to 3-party M31 additive shares (ZERO open_raw!).
        let mut x_m31_parties = [vec![0u32; b * k], vec![0u32; b * k], vec![0u32; b * k]];
        for (idx, &sh) in x_sh.iter().enumerate() {
            let truncated = ctx.trunc(sh, pub_shift);
            let shares_q = ctx.convert_m61_to_mod_q(truncated, M31 as u64);
            for p in 0..3 {
                x_m31_parties[p][idx] = shares_q[p] as u32;
            }
        }

        // 3. Each custodian independently sprays its OWN M31 share matrix through the untrusted spot-GPU fleet!
        let mut y_m31_parties = [Vec::new(), Vec::new(), Vec::new()];
        for p in 0..3 {
            let party_tag = (tag << 2) ^ (p as u64);
            y_m31_parties[p] = self.spray_m31_field_matmul(party_tag, &x_m31_parties[p], w_int, b, k, n)?;
        }

        // 4. Lift 3-party M31 output shares back into M61 shares (ZERO open_raw!) and rescale by 2^pub_shift.
        let scale_back = to_m61(1i128 << pub_shift);
        let mut out = Vec::with_capacity(b * n);
        for idx in 0..b * n {
            let y_sh = ctx.convert_m31_to_m61([
                y_m31_parties[0][idx] as u64,
                y_m31_parties[1][idx] as u64,
                y_m31_parties[2][idx] as u64,
            ]);
            out.push(if pub_shift == 0 { y_sh } else { MpcCtx::mul_pub(y_sh, scale_back) });
        }
        self.stats.calls += 1;
        self.stats.total_rows += b as u64;
        Ok(out)
    }

    fn stats(&self) -> &PublicBackendStats {
        &self.stats
    }
}

// ---------------------------------------------------------------------------------------------------------
// Backend 3: SingleKskMultiAStreamTrainBackend (58-bit Proth Q_STREAM Split-Key Single-ksk — ZERO open_raw!)
// ---------------------------------------------------------------------------------------------------------

#[inline(always)]
fn addq(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= Q_STREAM { s - Q_STREAM } else { s }
}

#[inline(always)]
fn subq(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + Q_STREAM - b }
}

#[inline(always)]
fn negq(a: u64) -> u64 {
    if a == 0 { 0 } else { Q_STREAM - a }
}

#[inline(always)]
fn mulq(a: u64, b: u64) -> u64 {
    debug_assert!(a < Q_STREAM && b < Q_STREAM);
    let prod = a as u128 * b as u128;
    let x1 = (prod >> STREAM_Q_BITS) as u64;
    let x0 = (prod as u64) & STREAM_M58;
    let y = x1 as u128 * STREAM_Q_FOLD as u128;
    let y_hi = (y >> STREAM_Q_BITS) as u64;
    let t = y_hi * STREAM_Q_FOLD + ((y as u64) & STREAM_M58) + x0;
    let t2 = (t >> STREAM_Q_BITS) * STREAM_Q_FOLD + (t & STREAM_M58);
    if t2 >= Q_STREAM { t2 - Q_STREAM } else { t2 }
}

fn powq(mut b: u64, mut e: u64) -> u64 {
    let mut r = 1u64;
    while e > 0 {
        if e & 1 == 1 {
            r = mulq(r, b);
        }
        b = mulq(b, b);
        e >>= 1;
    }
    r
}

#[inline(always)]
fn res_q(v: i128) -> u64 {
    v.rem_euclid(Q_STREAM as i128) as u64
}

#[inline(always)]
fn center_q(v: u64) -> i64 {
    if v > Q_STREAM / 2 { v as i64 - Q_STREAM as i64 } else { v as i64 }
}

#[derive(Clone, Debug)]
struct NativeNttQ {
    n: usize,
    psi_pow: Vec<u64>,
    psi_inv_pow: Vec<u64>,
    roots_fwd: Vec<u64>,
    roots_inv: Vec<u64>,
    n_inv: u64,
}

impl NativeNttQ {
    fn new(n: usize) -> Self {
        assert!(n.is_power_of_two() && n >= 4);
        assert_eq!((Q_STREAM - 1) % (2 * n as u64), 0);
        let exp = (Q_STREAM - 1) / (2 * n as u64);
        let psi = (2u64..)
            .map(|g| powq(g, exp))
            .find(|&p| powq(p, n as u64) == Q_STREAM - 1)
            .expect("primitive 2n-th root in Q_STREAM");
        let psi_inv = powq(psi, Q_STREAM - 2);
        let omega = mulq(psi, psi);
        let omega_inv = powq(omega, Q_STREAM - 2);
        let mut psi_pow = vec![1u64; n];
        let mut psi_inv_pow = vec![1u64; n];
        for i in 1..n {
            psi_pow[i] = mulq(psi_pow[i - 1], psi);
            psi_inv_pow[i] = mulq(psi_inv_pow[i - 1], psi_inv);
        }
        let mut roots_fwd = vec![1u64; n];
        let mut roots_inv = vec![1u64; n];
        for i in 1..n {
            roots_fwd[i] = mulq(roots_fwd[i - 1], omega);
            roots_inv[i] = mulq(roots_inv[i - 1], omega_inv);
        }
        Self { n, psi_pow, psi_inv_pow, roots_fwd, roots_inv, n_inv: powq(n as u64, Q_STREAM - 2) }
    }

    fn dit_ntt(&self, a: &mut [u64], roots: &[u64]) {
        let n = self.n;
        let mut j = 0usize;
        for i in 1..n {
            let mut bit = n >> 1;
            while j & bit != 0 {
                j ^= bit;
                bit >>= 1;
            }
            j ^= bit;
            if i < j {
                a.swap(i, j);
            }
        }
        let mut len = 2;
        while len <= n {
            let half = len >> 1;
            let step = n / len;
            for start in (0..n).step_by(len) {
                for k in 0..half {
                    let w = roots[k * step];
                    let u = a[start + k];
                    let v = mulq(a[start + k + half], w);
                    a[start + k] = addq(u, v);
                    a[start + k + half] = subq(u, v);
                }
            }
            len <<= 1;
        }
    }

    fn fwd_negacyclic(&self, p: &[u64]) -> Vec<u64> {
        let mut v: Vec<u64> = p.iter().zip(&self.psi_pow).map(|(&c, &w)| mulq(c, w)).collect();
        self.dit_ntt(&mut v, &self.roots_fwd);
        v
    }

    fn inv_negacyclic(&self, hat: &[u64]) -> Vec<u64> {
        let mut v = hat.to_vec();
        self.dit_ntt(&mut v, &self.roots_inv);
        for (i, x) in v.iter_mut().enumerate() {
            *x = mulq(mulq(*x, self.n_inv), self.psi_inv_pow[i]);
        }
        v
    }

    fn mul_poly(&self, a: &[u64], b: &[u64]) -> Vec<u64> {
        let ha = self.fwd_negacyclic(a);
        let hb = self.fwd_negacyclic(b);
        let hc: Vec<u64> = ha.iter().zip(&hb).map(|(&x, &y)| mulq(x, y)).collect();
        self.inv_negacyclic(&hc)
    }

    fn mul_specs(&self, ha: &[u64], hb: &[u64]) -> Vec<u64> {
        let hc: Vec<u64> = ha.iter().zip(hb).map(|(&x, &y)| mulq(x, y)).collect();
        self.inv_negacyclic(&hc)
    }
}

fn decompose_balanced_q(c: u64, z_bits: u32, ell: usize) -> Vec<u64> {
    let base = 1i64 << z_bits;
    let half = base >> 1;
    let mut v = center_q(c);
    let mut digits = Vec::with_capacity(ell);
    for _ in 0..ell {
        let mut d = v.rem_euclid(base);
        if d >= half {
            d -= base;
        }
        digits.push(res_q(d as i128));
        v = (v - d) >> z_bits;
    }
    debug_assert_eq!(v, 0);
    digits
}

fn mul_monomial_add(dst: &mut [u64], src: &[u64], exp: usize) {
    let n = dst.len();
    let e = exp % (2 * n);
    let flip = e >= n;
    let shift = e % n;
    for (i, &c) in src.iter().enumerate() {
        if c == 0 {
            continue;
        }
        let pos = i + shift;
        let (idx, neg) = if pos >= n { (pos - n, !flip) } else { (pos, flip) };
        dst[idx] = if neg { subq(dst[idx], c) } else { addq(dst[idx], c) };
    }
}

fn inv5_powers(n: usize) -> Vec<usize> {
    let two_n = 2 * n;
    let m = n / 2;
    let mut inv5 = 1usize;
    let mut e = m - 1;
    let mut base = 5usize;
    while e > 0 {
        if e & 1 == 1 {
            inv5 = inv5 * base % two_n;
        }
        base = base * base % two_n;
        e >>= 1;
    }
    let mut out = Vec::with_capacity(m);
    let mut h = 1usize;
    for _ in 0..m {
        out.push(h);
        h = h * inv5 % two_n;
    }
    out
}

/// Split-Key Single-`ksk` Multi-`A_r` batched `StreamReinsPIRe` backend over the 58-bit Proth prime `Q_STREAM`.
///
/// - 3 custodians hold additive shares `(s_0, s_1, s_2)` of ONE RLWE secret `s` with ONE Galois key `ksk`;
/// - Each microbatch row `r` uses fresh independent public `A_r` (zero shared-`A` leakage);
/// - Encryption is split-key linear on custodian shares `u_p` (ZERO `open_raw` on `x`!);
/// - Untrusted GPU packs all `B * N` flat `(row, col)` slots into `ceil(B * N / n)` blocks under the single `ksk`;
/// - Pre-decrypt 2-probe private Freivalds gate rejects tampered responses strictly before any secret share access;
/// - Okada-Takagi masked serverless joint decryption recovers `M61` shares of `X * W_int` without opening `y`!
pub struct SingleKskMultiAStreamTrainBackend {
    pub params: StreamParams,
    ntt: NativeNttQ,
    crs: Digest,
    /// 3-party additive NTT shares of `s` and `tau_{-1}(s)` (sum_p s_p == s mod Q_STREAM).
    secret_hat_shares: [Vec<u64>; 3],
    secret_neg1_hat_shares: [Vec<u64>; 3],
    /// Single Galois key `ksk`: public `a_l` and secret-masked `b_l = -a_l s + e_l + g_l tau_5(s)`.
    ksk_a_plus_hat: Vec<Vec<u64>>,
    ksk_b_plus_hat: Vec<Vec<u64>>,
    ksk_a_minus_hat: Vec<Vec<u64>>,
    ksk_b_minus_hat: Vec<Vec<u64>>,
    call_seq: u64,
    rng: DetRng,
    pub inject_tamper_next: bool,
    pub stats: PublicBackendStats,
}

impl SingleKskMultiAStreamTrainBackend {
    pub fn new(params: StreamParams, seed: u64) -> Self {
        assert!(params.executable(), "StreamParams must use 58-bit Q_STREAM");
        let n = params.n;
        let ntt = NativeNttQ::new(n);
        let mut rng = DetRng::new(seed);
        let mut crs = [0u8; 32];
        for chunk in crs.chunks_exact_mut(8) {
            chunk.copy_from_slice(&rng.next_u64().to_le_bytes());
        }
        // Single ternary RLWE secret s split into 3 additive Q_STREAM custodian shares s_0 + s_1 + s_2 = s.
        let secret_q: Vec<u64> = (0..n).map(|_| res_q((rng.next_u64() % 3) as i128 - 1)).collect();
        let mut s_shares = [vec![0u64; n], vec![0u64; n], vec![0u64; n]];
        for c in 0..n {
            let a = rng.next_u64() % Q_STREAM;
            let b = rng.next_u64() % Q_STREAM;
            s_shares[0][c] = a;
            s_shares[1][c] = b;
            s_shares[2][c] = subq(subq(secret_q[c], a), b);
        }
        let secret_hat_shares: [Vec<u64>; 3] = std::array::from_fn(|p| ntt.fwd_negacyclic(&s_shares[p]));
        let secret_neg1_hat_shares: [Vec<u64>; 3] =
            std::array::from_fn(|p| ntt.fwd_negacyclic(&tau(2 * n - 1, &s_shares[p])));

        // Single Galois key ksk = (a_l, b_l)
        let secret_t5 = tau(5, &secret_q);
        let ksk_a = expand_ksk_a(&crs, &params);
        let step = 1u64 << params.z_bits;
        let mut g = 1u64;
        let mut ksk_b = Vec::with_capacity(params.ell);
        for l in 0..params.ell {
            let as_prod = ntt.mul_poly(&ksk_a[l], &secret_q);
            let mut b_l = vec![0u64; n];
            for c in 0..n {
                let e = Self::sample_cbd(&mut rng);
                b_l[c] = addq(addq(negq(as_prod[c]), res_q(e as i128)), mulq(g, secret_t5[c]));
            }
            ksk_b.push(b_l);
            g = mulq(g, step);
        }

        let ksk_a_plus_hat: Vec<Vec<u64>> = ksk_a.iter().map(|p| ntt.fwd_negacyclic(p)).collect();
        let ksk_b_plus_hat: Vec<Vec<u64>> = ksk_b.iter().map(|p| ntt.fwd_negacyclic(p)).collect();
        let ksk_a_minus_hat: Vec<Vec<u64>> =
            ksk_a.iter().map(|p| ntt.fwd_negacyclic(&tau(2 * n - 1, p))).collect();
        let ksk_b_minus_hat: Vec<Vec<u64>> =
            ksk_b.iter().map(|p| ntt.fwd_negacyclic(&tau(2 * n - 1, p))).collect();

        let stats = PublicBackendStats { ksk_count: 1, ..PublicBackendStats::default() };
        Self {
            params,
            ntt,
            crs,
            secret_hat_shares,
            secret_neg1_hat_shares,
            ksk_a_plus_hat,
            ksk_b_plus_hat,
            ksk_a_minus_hat,
            ksk_b_minus_hat,
            call_seq: 0,
            rng,
            inject_tamper_next: false,
            stats,
        }
    }

    #[inline]
    fn sample_cbd(rng: &mut DetRng) -> i64 {
        let bits = rng.next_u64();
        let a = (bits & ((1u64 << 10) - 1)).count_ones() as i64;
        let b = ((bits >> 10) & ((1u64 << 10) - 1)).count_ones() as i64;
        a - b
    }

    /// Core split-key server+verify+masked-decrypt pass over 3-party `Q_STREAM` additive shares `x_q_shares`.
    ///
    /// Returns `(b_star_blocks, a1_blocks, a2_blocks, delta_bits)` after pre-decrypt Freivalds succeeds.
    fn run_split_key_packing(
        &mut self,
        tag: u64,
        x_q_shares: &[Vec<u64>; 3],
        w_int: &[i32],
        b: usize,
        k: usize,
        n_cols: usize,
        delta_bits: u32,
    ) -> Result<(Vec<Vec<u64>>, Vec<Vec<u64>>, Vec<Vec<u64>>), String> {
        let n = self.params.n;
        let k_blocks = k.div_ceil(n);
        let delta = 1u64 << delta_bits;
        if delta_bits > STREAM_PROTH_MAX_DELTA_BITS || Q_STREAM % delta != 1 {
            return Err(format!("Delta = 2^{delta_bits} failed Proth alignment with Q_STREAM"));
        }

        // 1. Split-key encryption: each custodian p computes B_{in,p}^(r) = -s_p * A_r + e_{p,r} + Delta * u_p
        //    strictly on its own shares (ZERO cleartext x!), then sums into the RLWE query B_in^(r).
        self.call_seq += 1;
        let mut a_rows_hat: Vec<Vec<Vec<u64>>> = Vec::with_capacity(b);
        let mut b_in = vec![0u64; b * k];
        for r in 0..b {
            let row_layer = (self.call_seq << 32) ^ (tag << 12) ^ (r as u64);
            let mut row_a_hat = Vec::with_capacity(k_blocks);
            for blk in 0..k_blocks {
                let a_poly = expand_a_block(&self.crs, &self.params, row_layer, blk);
                let a_hat = self.ntt.fwd_negacyclic(&a_poly);
                for p in 0..3 {
                    let sa_p = self.ntt.mul_specs(&a_hat, &self.secret_hat_shares[p]);
                    for c in 0..n {
                        let col = blk * n + c;
                        if col >= k {
                            break;
                        }
                        let e_p = Self::sample_cbd(&mut self.rng);
                        let msg_p = mulq(x_q_shares[p][r * k + col], delta);
                        let share_ct = addq(addq(negq(sa_p[c]), res_q(e_p as i128)), msg_p);
                        b_in[r * k + col] = addq(b_in[r * k + col], share_ct);
                    }
                }
                row_a_hat.push(a_hat);
            }
            a_rows_hat.push(row_a_hat);
        }

        // 2. Untrusted server scan: Y = B_in * W_int mod Q_STREAM (pure integer GEMM, 0 NTTs).
        let mut y_scan = vec![0u64; b * n_cols];
        for r in 0..b {
            for j in 0..n_cols {
                let mut acc = 0u64;
                for c in 0..k {
                    let w = w_int[c * n_cols + j];
                    if w == 0 {
                        continue;
                    }
                    let bv = b_in[r * k + c];
                    let term = if w == 1 {
                        bv
                    } else if w == -1 {
                        negq(bv)
                    } else {
                        mulq(bv, res_q(w as i128))
                    };
                    acc = addq(acc, term);
                }
                y_scan[r * n_cols + j] = acc;
            }
        }

        // Precompute negacyclic weight spectra once across all B rows.
        let mut w_hat = vec![vec![vec![0u64; n]; n_cols]; k_blocks];
        for blk in 0..k_blocks {
            for j in 0..n_cols {
                let mut wp = vec![0u64; n];
                for c in 0..n {
                    let idx = blk * n + c;
                    if idx >= k {
                        break;
                    }
                    let v = w_int[idx * n_cols + j] as i128;
                    if c == 0 {
                        wp[0] = res_q(v);
                    } else {
                        wp[n - c] = res_q(-v);
                    }
                }
                w_hat[blk][j] = self.ntt.fwd_negacyclic(&wp);
            }
        }

        // 3. Single-ksk flat (row, col) ReinsPIRe packing: ceil(B * n_cols / n) blocks under ONE ksk!
        let total_outputs = b * n_cols;
        let num_pack_blocks = total_outputs.div_ceil(n);
        let inv5 = inv5_powers(n);
        let m_chain = n / 2;
        let n_inv = powq(n as u64, Q_STREAM - 2);
        let tamper_now = std::mem::take(&mut self.inject_tamper_next);

        let mut b_stars = Vec::with_capacity(num_pack_blocks);
        let mut a1s = Vec::with_capacity(num_pack_blocks);
        let mut a2s = Vec::with_capacity(num_pack_blocks);

        for pblk in 0..num_pack_blocks {
            let slot_start = pblk * n;
            let slot_end = (slot_start + n).min(total_outputs);
            let slot_count = slot_end - slot_start;

            let mut f_prime = vec![vec![0u64; n]; slot_count];
            for i in 0..slot_count {
                let flat = slot_start + i;
                let r = flat / n_cols;
                let j = flat % n_cols;
                let mut sum_hat = vec![0u64; n];
                for blk in 0..k_blocks {
                    for s in 0..n {
                        sum_hat[s] = addq(sum_hat[s], mulq(a_rows_hat[r][blk][s], w_hat[blk][j][s]));
                    }
                }
                let mut f = self.ntt.inv_negacyclic(&sum_hat);
                for c in &mut f {
                    *c = mulq(*c, n_inv);
                }
                f_prime[i] = f;
            }

            let mut w_plus = vec![vec![0u64; n]; m_chain];
            let mut w_minus = vec![vec![0u64; n]; m_chain];
            for i in 0..slot_count {
                let f_neg = tau(2 * n - 1, &f_prime[i]);
                for k_step in 0..m_chain {
                    let exp = (i * inv5[k_step]) % (2 * n);
                    mul_monomial_add(&mut w_plus[k_step], &f_prime[i], exp);
                    mul_monomial_add(&mut w_minus[k_step], &f_neg, exp);
                }
            }

            let run_single_ksk_chain = |w_k: &[Vec<u64>], a_hats: &[Vec<u64>], b_hats: &[Vec<u64>]| -> (Vec<u64>, Vec<u64>) {
                let mut c0 = vec![0u64; n];
                let mut c1 = vec![0u64; n];
                for k_step in (0..m_chain).rev() {
                    let c0p = tau(5, &c0);
                    let c1p = tau(5, &c1);
                    let mut d_polys = vec![vec![0u64; n]; self.params.ell];
                    for coeff_idx in 0..n {
                        let digs = decompose_balanced_q(c1p[coeff_idx], self.params.z_bits, self.params.ell);
                        for l in 0..self.params.ell {
                            d_polys[l][coeff_idx] = digs[l];
                        }
                    }
                    let mut acc_a_hat = vec![0u64; n];
                    let mut acc_b_hat = vec![0u64; n];
                    for l in 0..self.params.ell {
                        let d_hat = self.ntt.fwd_negacyclic(&d_polys[l]);
                        for s in 0..n {
                            acc_a_hat[s] = addq(acc_a_hat[s], mulq(d_hat[s], a_hats[l][s]));
                            acc_b_hat[s] = addq(acc_b_hat[s], mulq(d_hat[s], b_hats[l][s]));
                        }
                    }
                    let sw_a = self.ntt.inv_negacyclic(&acc_a_hat);
                    let sw_b = self.ntt.inv_negacyclic(&acc_b_hat);
                    for c in 0..n {
                        c0[c] = addq(c0p[c], sw_b[c]);
                        c1[c] = addq(w_k[k_step][c], sw_a[c]);
                    }
                }
                (c0, c1)
            };

            let (c0_plus, a1) = run_single_ksk_chain(&w_plus, &self.ksk_a_plus_hat, &self.ksk_b_plus_hat);
            let (c0_minus, a2) = run_single_ksk_chain(&w_minus, &self.ksk_a_minus_hat, &self.ksk_b_minus_hat);
            self.stats.horner_chains += 1;

            let mut m_mask = vec![0u64; n];
            let mut b_star = vec![0u64; n];
            for i in 0..n {
                m_mask[i] = addq(c0_plus[i], c0_minus[i]);
                let y_i = if i < slot_count { y_scan[slot_start + i] } else { 0 };
                b_star[i] = addq(y_i, m_mask[i]);
            }
            if tamper_now && pblk == 0 {
                b_star[0] = addq(b_star[0], 1);
            }

            // 4. Pre-decrypt 2-probe private Freivalds gate strictly BEFORE any secret share access!
            for _probe in 0..2 {
                let mut rho_vec = vec![0u64; n];
                for v in &mut rho_vec {
                    *v = loop {
                        let cand = self.rng.next_u64() & STREAM_M58;
                        if cand < Q_STREAM {
                            break cand;
                        }
                    };
                }
                let mut lhs = 0u64;
                let mut mask_dot = 0u64;
                for i in 0..n {
                    lhs = addq(lhs, mulq(rho_vec[i], b_star[i]));
                    mask_dot = addq(mask_dot, mulq(rho_vec[i], m_mask[i]));
                }
                let mut scan_dot = 0u64;
                let r_start = slot_start / n_cols;
                let r_end = (slot_end - 1) / n_cols;
                for r in r_start..=r_end {
                    let row_slot_lo = if r == r_start { slot_start % n_cols } else { 0 };
                    let row_slot_hi = if r == r_end { (slot_end - 1) % n_cols } else { n_cols - 1 };
                    for c in 0..k {
                        let mut wr = 0u64;
                        for j in row_slot_lo..=row_slot_hi {
                            let w = w_int[c * n_cols + j];
                            if w == 0 {
                                continue;
                            }
                            let slot_i = (r * n_cols + j) - slot_start;
                            let rv = rho_vec[slot_i];
                            let term = if w == 1 {
                                rv
                            } else if w == -1 {
                                negq(rv)
                            } else {
                                mulq(rv, res_q(w as i128))
                            };
                            wr = addq(wr, term);
                        }
                        scan_dot = addq(scan_dot, mulq(b_in[r * k + c], wr));
                    }
                }
                let rhs = addq(scan_dot, mask_dot);
                if lhs != rhs {
                    self.stats.stream_tamper_rejected += 1;
                    return Err("SingleKskMultiAStreamTrainBackend: pre-decrypt Freivalds check rejected tampered response".into());
                }
            }
            b_stars.push(b_star);
            a1s.push(a1);
            a2s.push(a2);
        }

        self.stats.naive_multi_ksk_horner_chains += (b * n_cols.div_ceil(n)) as u64;
        Ok((b_stars, a1s, a2s))
    }

    /// Direct signed-integer Single-`ksk` Multi-`A_r` test entry point (shares `x_int` into 3 additive `Q_STREAM`
    /// shares, runs split-key RLWE + packing + Freivalds + joint decrypt).
    pub fn eval_exact_int_matmul(
        &mut self,
        tag: u64,
        x_int: &[i64],
        w_int: &[i32],
        b: usize,
        k: usize,
        n_cols: usize,
    ) -> Result<Vec<i64>, String> {
        if x_int.len() != b * k || w_int.len() != k * n_cols {
            return Err("SingleKskMultiAStreamTrainBackend shape mismatch".into());
        }
        let x_max = x_int.iter().map(|v| v.unsigned_abs() as u128).max().unwrap_or(0);
        let col_l1_max: u128 = (0..n_cols)
            .map(|j| (0..k).map(|c| (w_int[c * n_cols + j] as i128).unsigned_abs()).sum::<u128>())
            .max()
            .unwrap_or(1)
            .max(1);
        let msg_bound = (x_max * col_l1_max).max(1);
        let mut delta_bits = STREAM_PROTH_MAX_DELTA_BITS;
        while delta_bits > 16 && (2 * msg_bound + 2) * (1u128 << delta_bits) >= (Q_STREAM as u128) {
            delta_bits -= 1;
        }
        let mut x_q_shares = [vec![0u64; b * k], vec![0u64; b * k], vec![0u64; b * k]];
        for (i, &v) in x_int.iter().enumerate() {
            let vq = res_q(v as i128);
            let a = self.rng.next_u64() % Q_STREAM;
            let b_s = self.rng.next_u64() % Q_STREAM;
            x_q_shares[0][i] = a;
            x_q_shares[1][i] = b_s;
            x_q_shares[2][i] = subq(subq(vq, a), b_s);
        }
        let (b_stars, a1s, a2s) = self.run_split_key_packing(tag, &x_q_shares, w_int, b, k, n_cols, delta_bits)?;

        let n = self.params.n;
        let total_outputs = b * n_cols;
        let delta = 1u64 << delta_bits;
        let half_delta = (delta >> 1) as i128;
        let mut out = vec![0i64; total_outputs];
        for (pblk, ((b_star, a1), a2)) in b_stars.iter().zip(&a1s).zip(&a2s).enumerate() {
            let slot_start = pblk * n;
            let slot_end = (slot_start + n).min(total_outputs);
            let slot_count = slot_end - slot_start;
            self.stats.stream_sk_reads += 1;
            let a1_hat = self.ntt.fwd_negacyclic(a1);
            let a2_hat = self.ntt.fwd_negacyclic(a2);
            let mut phase = b_star.clone();
            for p in 0..3 {
                let p1 = self.ntt.mul_specs(&a1_hat, &self.secret_hat_shares[p]);
                let p2 = self.ntt.mul_specs(&a2_hat, &self.secret_neg1_hat_shares[p]);
                for i in 0..slot_count {
                    phase[i] = addq(phase[i], addq(p1[i], p2[i]));
                }
            }
            for i in 0..slot_count {
                let cp = center_q(phase[i]) as i128;
                let decoded = if cp >= 0 { (cp + half_delta) >> delta_bits } else { -((-cp + half_delta) >> delta_bits) };
                out[slot_start + i] = decoded as i64;
            }
        }
        Ok(out)
    }
}

impl PublicGemmTrainBackend for SingleKskMultiAStreamTrainBackend {
    fn name(&self) -> &'static str {
        "SingleKskMultiAStreamTrainBackend(Q_STREAM-58b-SplitKey)"
    }

    fn public_gemm_m61(
        &mut self,
        tag: u64,
        x_sh: &[Sh3],
        w_int: &[i32],
        b: usize,
        k: usize,
        n: usize,
        ctx: &mut MpcCtx,
        _frac: u32,
        pub_mag_bits: u32,
    ) -> Result<Vec<Sh3>, String> {
        if x_sh.len() != b * k || w_int.len() != k * n {
            return Err("SingleKskMultiAStreamTrainBackend shape mismatch".into());
        }
        // 1. Purely PUBLIC shift targeting signed INT14 inputs (`|x_q| < 2^13`, 0 secret bits leaked!).
        let col_l1_max: u128 = (0..n)
            .map(|j| (0..k).map(|c| (w_int[c * n + j] as i128).unsigned_abs()).sum::<u128>())
            .max()
            .unwrap_or(1)
            .max(1);
        let pub_shift = pub_mag_bits.saturating_sub(13);
        let max_x_pub = 1u128 << 14;
        // Reserve 1 extra bit for Okada-Takagi uniform decryption mask m_y in [-2^24, 2^24).
        let msg_plus_mask_bound = (max_x_pub * col_l1_max + (1u128 << 24)).max(1);
        let mut delta_bits = STREAM_PROTH_MAX_DELTA_BITS;
        while delta_bits > 20 && (2 * msg_plus_mask_bound + 4) * (1u128 << delta_bits) >= (Q_STREAM as u128) {
            delta_bits -= 1;
        }
        let delta = 1u64 << delta_bits;

        // 2. Truncate M61 shares by public shift and convert to 3-party Q_STREAM shares (ZERO open_raw!).
        let mut x_q_shares = [vec![0u64; b * k], vec![0u64; b * k], vec![0u64; b * k]];
        for (idx, &sh) in x_sh.iter().enumerate() {
            let truncated = ctx.trunc(sh, pub_shift);
            let sq = ctx.convert_m61_to_mod_q(truncated, Q_STREAM);
            for p in 0..3 {
                x_q_shares[p][idx] = sq[p];
            }
        }

        // 3. Split-key encryption + GPU scan + Single-ksk flat packing + pre-decrypt Freivalds verification!
        let (b_stars, a1s, a2s) = self.run_split_key_packing(tag, &x_q_shares, w_int, b, k, n, delta_bits)?;

        // 4. Okada-Takagi masked serverless joint decryption directly into M61 shares (ZERO cleartext y_q!).
        let ring_n = self.params.n;
        let total_outputs = b * n;
        let half_delta = (delta >> 1) as i128;
        let scale_back = to_m61(1i128 << pub_shift);
        let mut out = vec![Sh3::default(); total_outputs];

        for (pblk, ((b_star, a1), a2)) in b_stars.iter().zip(&a1s).zip(&a2s).enumerate() {
            let slot_start = pblk * ring_n;
            let slot_end = (slot_start + ring_n).min(total_outputs);
            let slot_count = slot_end - slot_start;
            self.stats.stream_sk_reads += 1;
            let a1_hat = self.ntt.fwd_negacyclic(a1);
            let a2_hat = self.ntt.fwd_negacyclic(a2);

            // Offline correlated decryption masks m_y in [-2^23, 2^23) shared in BOTH M61 and Q_STREAM.
            let mut m_m61 = Vec::with_capacity(slot_count);
            let mut m_q_shares = [vec![0u64; slot_count], vec![0u64; slot_count], vec![0u64; slot_count]];
            for i in 0..slot_count {
                let raw_m = (ctx.rng.next_u64() & ((1u64 << 24) - 1)) as i64 - (1i64 << 23);
                m_m61.push(ctx.share_int(raw_m as i128));
                let mq = res_q(raw_m as i128);
                let s0 = ctx.rng.next_u64() % Q_STREAM;
                let s1 = ctx.rng.next_u64() % Q_STREAM;
                m_q_shares[0][i] = s0;
                m_q_shares[1][i] = s1;
                m_q_shares[2][i] = subq(subq(mq, s0), s1);
            }

            // Each custodian locally computes its masked partial decryption share z_p; sum reveals ONLY y_q + m_y!
            let mut z_masked = vec![0u64; slot_count];
            for p in 0..3 {
                let p1 = self.ntt.mul_specs(&a1_hat, &self.secret_hat_shares[p]);
                let p2 = self.ntt.mul_specs(&a2_hat, &self.secret_neg1_hat_shares[p]);
                for i in 0..slot_count {
                    let mut zp = addq(addq(p1[i], p2[i]), mulq(delta, m_q_shares[p][i]));
                    if p == 0 {
                        zp = addq(zp, b_star[i]);
                    }
                    z_masked[i] = addq(z_masked[i], zp);
                }
            }

            // Round the masked phase by Proth-aligned Delta and subtract [m_y] locally in M61 shares!
            for i in 0..slot_count {
                let cp = center_q(z_masked[i]) as i128;
                let y_plus_m = if cp >= 0 {
                    (cp + half_delta) >> delta_bits
                } else {
                    -((-cp + half_delta) >> delta_bits)
                };
                let y_sh = MpcCtx::sub(MpcCtx::pub_const(to_m61(y_plus_m)), m_m61[i]);
                out[slot_start + i] = if pub_shift == 0 { y_sh } else { MpcCtx::mul_pub(y_sh, scale_back) };
            }
        }
        self.stats.calls += 1;
        self.stats.total_rows += b as u64;
        Ok(out)
    }

    fn stats(&self) -> &PublicBackendStats {
        &self.stats
    }
}
