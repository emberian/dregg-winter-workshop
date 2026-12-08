// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Self-adjoint Walsh-Hadamard + `g128` public-transpose GEMM backends for confidential Bonsai 2.5 training.
//!
//! ## Zero-Cleartext-Opening Custody Invariant
//! No [`PublicGemmTrainBackend`] implementation calls `open_raw` on secret activations or cotangents or
//! derives quantization shifts from secret activation magnitudes:
//! - [`ClearRefTrainBackend`]: strictly per-holder local `M61` share-by-public-weight multiplication (`0` comm);
//! - [`SprayedDropletTrainBackend`]: uses **2-prime 31-bit CRT** (`P1 = 2^31 - 1`, `P2 = 2^31 - 19`,
//!   CRT modulus `P1 * P2 ~ 2^62 > 4 * 2^58`), converts `M61` shares to `N`-holder Shamir `(P1, P2)` shares via
//!   unbiased 1-round uniform-pad masking (`pub_shift = 0` even at 27B `K = 34816, g128 lq = 127`!),
//!   sprays **each holder's shares to a disjoint worker fleet** with CSPRNG 256-bit keys and 2-probe
//!   private Freivalds Byzantine rejection, and lifts `(P1, P2)` output shares back to `M61` via oblivious
//!   Garner CRT without ever opening any secret;
//! - [`SingleKskMultiAStreamTrainBackend`]: enforces `StreamParams::packing_noise_bound` (`delta_bits >= 25`
//!   at `n = 2048` / `>= 26` at `n = 4096`) and `CBD(20)` noise, slices wide `g128` inputs into balanced-radix
//!   planes with collision-free BLAKE3 `A_r` domain separation, verifies `(b_star, m_mask, a1, a2)` via
//!   `DirectStreamSketch` 2-probe `F_{Q_STREAM}` adjoint + exact `(a1, a2)` public Horner checks strictly
//!   before reading `secret_hat_shares` (the RLWE key is degree-`t` Shamir-shared over the `MpcCtx` committee and
//!   the split-key ciphertext is robustly opened), and recovers `[y_q]` via **oblivious `Q_STREAM -> M61` MPC phase
//!   rounding** (`convert_mod_q_to_m61_slice` + `ctx.trunc_slice`, zero smudge noise, zero phase/mask opening!);
//! - [`PackedFountainTrainBackend`]: connects forward & backward public-transpose `PTQ1_0` (`g128` +
//!   Hadamard `H_512`/`H_1024`) projections directly to `share-fountain`'s `N`-holder `PssContext`
//!   (`MuQuotientScrape` `DRG-SCRAPE-FS-v1` Fiat-Shamir verification & Berlekamp-Welch Byzantine liar blame),
//!   `RegimeBSessionMaterial::build_fused_packed_query` (with mandatory `[[0]]_{2d}` degree-blinding and fused
//!   algebraic Hadamard `L(x) = H_block(signs * x)` on forward passes), 58-bit Proth `Q_STREAM`
//!   `StreamServerLayer` + `DirectStreamSketch` pre-decrypt verification (`sk_reads == 0` on tamper), and
//!   `BfvWrapLiftParams` (`Q_STREAM -> M61`) with oblivious batched multi-plane balanced-radix slicing and
//!   dealer-correlated masked `(t, N)` Shamir `<->` packed Shamir conversions (`0` cleartext openings of `x` or `y`;
//!   activations never leave the `MpcCtx` committee's `N`-holder sharing).

use crate::m61::{
    m61_add, m61_from_i128, m61_sub, quant_m61, to_m61, Committee, DetRng, MpcCtx, OpenKind, Sh, ShQ, M61, MAX_HOLDERS,
};
use bonsai_model::hadamard::signed_fwht_f64;
use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::stream_reinspire::{
    expand_a_block, expand_ksk_a, ntt_q_simd, tau, DirectStreamSketch, StreamMaskPublic, StreamParams, StreamQuery,
    StreamServerLayer, Q_STREAM, STREAM_PROTH_MAX_DELTA_BITS, STREAM_Q_BITS, STREAM_Q_FOLD, STREAM_SECRET_CBD_ETA,
};
use dark_pouw::xof::{Digest, SeedSource};
use dragons_breath_core::field::{centered as center31, lift as lift31, P as M31};
use serde::{Deserialize, Serialize};
use share_fountain::packed_pss::mod_to_signed;
use share_fountain::stream_bridge::{add_qstream, mul_qstream, sub_qstream};
pub use share_fountain::WorkerFaultInjection;
use share_fountain::{
    extract_verified_double_sharings, BfvWrapLiftParams, FountainRng, MuQuotientScrape, ProthNtt,
    PssContext, RegimeBSessionMaterial,
};
use std::collections::HashMap;
use std::sync::Arc;
use zeroize::Zeroize;

/// Exclusive signed integer bound for single-limb `M31` (`|y| < 2^30`, exact symmetric `[-2^30 + 1, 2^30 - 1]`).
pub const M31_SAFE_RANGE: i128 = 1i128 << 30;
/// First 31-bit CRT prime (`M31 = 2^31 - 1`).
pub const P31_A: u32 = M31;
/// Second 31-bit CRT prime (`2^31 - 19 = 2,147,483,629`, prime; `P31_A * P31_B ~ 2^62 > 4 * 2^58`).
pub const P31_B: u32 = 2_147_483_629;
/// Modular inverse `P31_A^(-1) mod P31_B` for Garner CRT reconstruction.
pub const INV_P31_A_MOD_P31_B: u64 = 2_028_178_983;
/// Exclusive signed integer bound for 2-prime CRT `(P31_A, P31_B)` matching `M61`'s signed range (`2^58`).
pub const CRT_SAFE_RANGE: i128 = 1i128 << 58;
const STREAM_M58: u64 = (1u64 << STREAM_Q_BITS) - 1;
/// Per-contributor query CBD parameter so the `t + 1` noise contributors of a split-key query sum to
/// `CBD((t + 1) * eta_c) >= CBD(target_eta)`.
fn query_contributor_eta(target_eta: u32, contributors: usize) -> u32 {
    target_eta.div_ceil(contributors as u32)
}

/// Degree-`t` Shamir sharing over `F_{Q_STREAM}` of `v` at the committee points `alpha_h = h + 1` (`h < n`).
fn shamir_share_q(rng: &mut DetRng, v: u64, t: usize, n: usize) -> ShQ {
    let coeffs: Vec<u64> = (0..t).map(|_| rng.below(Q_STREAM)).collect();
    let lanes: Vec<u64> = (0..n)
        .map(|h| {
            let x = (h + 1) as u64;
            let hi = coeffs.iter().rev().fold(0u64, |acc, &c| mulq(addq(acc, c), x));
            addq(hi, v)
        })
        .collect();
    ShQ::from_lanes(&lanes)
}

/// Lagrange weights at `0` over the committee points of `holders` in `F_{Q_STREAM}`.
fn lagrange_zero_q(holders: &[usize]) -> Vec<u64> {
    let xs: Vec<u64> = holders.iter().map(|&h| (h + 1) as u64).collect();
    (0..xs.len())
        .map(|j| {
            let (mut nu, mut de) = (1u64, 1u64);
            for (i, &xi) in xs.iter().enumerate() {
                if i != j {
                    nu = mulq(nu, xi);
                    de = mulq(de, subq(xi, xs[j]));
                }
            }
            mulq(nu, powq(de, Q_STREAM - 2))
        })
        .collect()
}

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
pub fn signed_fwht_sh(buf: &mut [Sh], signs: &[i8], block: usize, apply_signs_before: bool) {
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
        let codes: Vec<i8> = (0..rows * cols).map(|_| rng.below(3) as i8 - 1).collect();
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
        x: &[Sh],
        b: usize,
        ctx: &mut MpcCtx,
        frac: u32,
        backend: &mut B,
    ) -> Result<Vec<Sh>, String> {
        assert_eq!(x.len(), b * self.cols);
        let (frot, adj) = hadamard_frot_and_adj(self.hadamard_block);
        // Purely public magnitude envelope of unrotated activations: frac + 4 bits (generous 4-sigma outlier margin, 0 secret leakage!).
        let pub_mag_bits_unrotated = frac + 4;
        let w_fwd = self.int_matrix_fwd();
        let raw = backend.public_hadamard_fwd_gemm_m61(
            self.tag << 1,
            x,
            &self.signs,
            self.hadamard_block,
            &w_fwd,
            b,
            self.cols,
            self.rows,
            ctx,
            frac,
            pub_mag_bits_unrotated,
        )?;
        let max_c = self.row_means.iter().map(|m| (m * adj).abs()).fold(0.0f64, f64::max);
        let sf = choose_public_scale_frac(max_c, frac);
        let mq: Vec<u64> = self.row_means.iter().map(|&m| quant_m61(m * adj, sf)).collect();
        let cols: Vec<(u64, u32)> = mq.iter().map(|&m| (m, sf)).collect();
        Ok(renorm_cols_m61(ctx, &raw, frot, &cols))
    }

    /// Exact transpose backward projection on `M61` shares via any [`PublicGemmTrainBackend`]:
    /// 1. Local pre-scale by O(1) normalized row ratios `m_i / m_ref` (`0` rounds, full precision);
    /// 2. Public integer transpose GEMM `dz = g_tilde * W_int` using public `loss_scale_shift` envelope;
    /// 3. Local self-adjoint Hadamard pullback `s * (H_H / 2^frot) dz` + global scalar `m_ref * adj` (`0` rounds).
    pub fn bwd_m61<B: PublicGemmTrainBackend>(
        &self,
        dy: &[Sh],
        b: usize,
        ctx: &mut MpcCtx,
        frac: u32,
        loss_scale_shift: u32,
        backend: &mut B,
    ) -> Result<Vec<Sh>, String> {
        assert_eq!(dy.len(), b * self.rows);
        let m_ref = self.row_means.iter().map(|m| m.abs()).fold(0.0f64, f64::max);
        if m_ref == 0.0 {
            return Ok(vec![Sh::public(0); b * self.cols]);
        }
        let ratio_q: Vec<Option<u64>> = self
            .row_means
            .iter()
            .map(|&m| {
                let r = m / m_ref;
                if (r - 1.0).abs() < 1e-12 { None } else { Some(quant_m61(r, frac)) }
            })
            .collect();
        let g_tilde = prescale_cols_m61(ctx, dy, &ratio_q, frac);
        // Purely public magnitude envelope for loss-scaled cotangents (scaled by 2^S / b_tok): generous outlier margin, 0 secret leakage!
        let pub_mag_bits = frac + loss_scale_shift.saturating_sub(b.max(1).ilog2()) + 4;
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
            signed_fwht_sh(&mut dz[r * self.cols..(r + 1) * self.cols], &self.signs, self.hadamard_block, false);
        }
        Ok(renorm_cols_m61(ctx, &dz, frot, &[(gq, sf)]))
    }
}

/// Evaluate a stacked pair of projections sharing identical Hadamard signs & block size in ONE forward call.
pub fn stacked_pair_fwd_m61<B: PublicGemmTrainBackend>(
    a: &PublicTernaryProj,
    b_proj: &PublicTernaryProj,
    x: &[Sh],
    b: usize,
    ctx: &mut MpcCtx,
    frac: u32,
    backend: &mut B,
) -> Result<(Vec<Sh>, Vec<Sh>), String> {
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
    let wa = a.int_matrix_fwd();
    let wb = b_proj.int_matrix_fwd();
    let mut w_stack = vec![0i32; k * n_tot];
    for c in 0..k {
        w_stack[c * n_tot..c * n_tot + na].copy_from_slice(&wa[c * na..(c + 1) * na]);
        w_stack[c * n_tot + na..(c + 1) * n_tot].copy_from_slice(&wb[c * nb..(c + 1) * nb]);
    }
    let stack_tag = (a.tag.wrapping_mul(0x9E37_79B9) ^ b_proj.tag) << 1;
    let pub_mag_bits_unrotated = frac + 4;
    let raw = backend.public_hadamard_fwd_gemm_m61(
        stack_tag,
        x,
        &a.signs,
        a.hadamard_block,
        &w_stack,
        b,
        k,
        n_tot,
        ctx,
        frac,
        pub_mag_bits_unrotated,
    )?;
    let max_a = a.row_means.iter().map(|m| (m * adj).abs()).fold(0.0f64, f64::max);
    let max_b = b_proj.row_means.iter().map(|m| (m * adj).abs()).fold(0.0f64, f64::max);
    let sfa = choose_public_scale_frac(max_a, frac);
    let sfb = choose_public_scale_frac(max_b, frac);
    let ma: Vec<u64> = a.row_means.iter().map(|&m| quant_m61(m * adj, sfa)).collect();
    let mb: Vec<u64> = b_proj.row_means.iter().map(|&m| quant_m61(m * adj, sfb)).collect();
    let cols: Vec<(u64, u32)> = ma.iter().map(|&m| (m, sfa)).chain(mb.iter().map(|&m| (m, sfb))).collect();
    let y = renorm_cols_m61(ctx, &raw, frot, &cols);
    let mut parts = split_cols(&y, &[na, nb]);
    let yb = parts.pop().unwrap();
    Ok((parts.pop().unwrap(), yb))
}

/// Exact transpose backward for a stacked pair `[a | b]^T` in ONE public integer GEMM + ONE local Hadamard pullback.
pub fn stacked_pair_bwd_m61<B: PublicGemmTrainBackend>(
    a: &PublicTernaryProj,
    b_proj: &PublicTernaryProj,
    dy_a: &[Sh],
    dy_b: &[Sh],
    b: usize,
    ctx: &mut MpcCtx,
    frac: u32,
    loss_scale_shift: u32,
    backend: &mut B,
) -> Result<Vec<Sh>, String> {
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
        return Ok(vec![Sh::public(0); b * k]);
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
    let ratios: Vec<Option<u64>> = ra.into_iter().chain(rb).collect();
    let g_stack = prescale_cols_m61(ctx, &interleave_cols(&[(dy_a, na), (dy_b, nb)], b), &ratios, frac);
    let mut w_stack = Vec::with_capacity(n_tot * k);
    w_stack.extend_from_slice(&a.int_matrix_bwd());
    w_stack.extend_from_slice(&b_proj.int_matrix_bwd());
    let stack_tag = ((a.tag.wrapping_mul(0x9E37_79B9) ^ b_proj.tag) << 1) | 1;
    let pub_mag_bits = frac + loss_scale_shift.saturating_sub(b.max(1).ilog2()) + 4;
    let mut dz = backend.public_gemm_m61(stack_tag, &g_stack, &w_stack, b, n_tot, k, ctx, frac, pub_mag_bits)?;
    let (frot, adj) = hadamard_frot_and_adj(a.hadamard_block);
    let global_c = m_ref * adj;
    let sf = choose_public_scale_frac(global_c, frac);
    let gq = quant_m61(global_c, sf);
    for r in 0..b {
        signed_fwht_sh(&mut dz[r * k..(r + 1) * k], &a.signs, a.hadamard_block, false);
    }
    Ok(renorm_cols_m61(ctx, &dz, frot, &[(gq, sf)]))
}

/// Evaluate a stacked triple `[q | k | v]` in ONE forward public GEMM call when Hadamard signs match.
pub fn stacked_triple_fwd_m61<B: PublicGemmTrainBackend>(
    a: &PublicTernaryProj,
    b_proj: &PublicTernaryProj,
    c_proj: &PublicTernaryProj,
    x: &[Sh],
    b: usize,
    ctx: &mut MpcCtx,
    frac: u32,
    backend: &mut B,
) -> Result<(Vec<Sh>, Vec<Sh>, Vec<Sh>), String> {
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
    let (wa, wb, wc) = (a.int_matrix_fwd(), b_proj.int_matrix_fwd(), c_proj.int_matrix_fwd());
    let mut w_stack = vec![0i32; k * n_tot];
    for c in 0..k {
        w_stack[c * n_tot..c * n_tot + na].copy_from_slice(&wa[c * na..(c + 1) * na]);
        w_stack[c * n_tot + na..c * n_tot + na + nb].copy_from_slice(&wb[c * nb..(c + 1) * nb]);
        w_stack[c * n_tot + na + nb..(c + 1) * n_tot].copy_from_slice(&wc[c * nc..(c + 1) * nc]);
    }
    let stack_tag = (a.tag.wrapping_mul(31) ^ b_proj.tag.wrapping_mul(17) ^ c_proj.tag) << 1;
    let pub_mag_bits_unrotated = frac + 4;
    let raw = backend.public_hadamard_fwd_gemm_m61(
        stack_tag,
        x,
        &a.signs,
        a.hadamard_block,
        &w_stack,
        b,
        k,
        n_tot,
        ctx,
        frac,
        pub_mag_bits_unrotated,
    )?;
    let max_a = a.row_means.iter().map(|m| (m * adj).abs()).fold(0.0f64, f64::max);
    let max_b = b_proj.row_means.iter().map(|m| (m * adj).abs()).fold(0.0f64, f64::max);
    let max_c = c_proj.row_means.iter().map(|m| (m * adj).abs()).fold(0.0f64, f64::max);
    let sfa = choose_public_scale_frac(max_a, frac);
    let sfb = choose_public_scale_frac(max_b, frac);
    let sfc = choose_public_scale_frac(max_c, frac);
    let ma: Vec<u64> = a.row_means.iter().map(|&m| quant_m61(m * adj, sfa)).collect();
    let mb: Vec<u64> = b_proj.row_means.iter().map(|&m| quant_m61(m * adj, sfb)).collect();
    let mc: Vec<u64> = c_proj.row_means.iter().map(|&m| quant_m61(m * adj, sfc)).collect();
    let cols: Vec<(u64, u32)> = ma
        .iter()
        .map(|&m| (m, sfa))
        .chain(mb.iter().map(|&m| (m, sfb)))
        .chain(mc.iter().map(|&m| (m, sfc)))
        .collect();
    let y = renorm_cols_m61(ctx, &raw, frot, &cols);
    let mut parts = split_cols(&y, &[na, nb, nc]);
    let yc = parts.pop().unwrap();
    let yb = parts.pop().unwrap();
    Ok((parts.pop().unwrap(), yb, yc))
}

/// Exact transpose backward for stacked `[q | k | v]^T` in ONE public integer GEMM + ONE local Hadamard pullback.
pub fn stacked_triple_bwd_m61<B: PublicGemmTrainBackend>(
    a: &PublicTernaryProj,
    b_proj: &PublicTernaryProj,
    c_proj: &PublicTernaryProj,
    dy_a: &[Sh],
    dy_b: &[Sh],
    dy_c: &[Sh],
    b: usize,
    ctx: &mut MpcCtx,
    frac: u32,
    loss_scale_shift: u32,
    backend: &mut B,
) -> Result<Vec<Sh>, String> {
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
        return Ok(vec![Sh::public(0); b * k]);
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
    let ratios: Vec<Option<u64>> = ra.into_iter().chain(rb).chain(rc).collect();
    let g_stack =
        prescale_cols_m61(ctx, &interleave_cols(&[(dy_a, na), (dy_b, nb), (dy_c, nc)], b), &ratios, frac);
    let mut w_stack = Vec::with_capacity(n_tot * k);
    w_stack.extend_from_slice(&a.int_matrix_bwd());
    w_stack.extend_from_slice(&b_proj.int_matrix_bwd());
    w_stack.extend_from_slice(&c_proj.int_matrix_bwd());
    let stack_tag = ((a.tag.wrapping_mul(31) ^ b_proj.tag.wrapping_mul(17) ^ c_proj.tag) << 1) | 1;
    let pub_mag_bits = frac + loss_scale_shift.saturating_sub(b.max(1).ilog2()) + 4;
    let mut dz = backend.public_gemm_m61(stack_tag, &g_stack, &w_stack, b, n_tot, k, ctx, frac, pub_mag_bits)?;
    let (frot, adj) = hadamard_frot_and_adj(a.hadamard_block);
    let global_c = m_ref * adj;
    let sf = choose_public_scale_frac(global_c, frac);
    let gq = quant_m61(global_c, sf);
    for r in 0..b {
        signed_fwht_sh(&mut dz[r * k..(r + 1) * k], &a.signs, a.hadamard_block, false);
    }
    Ok(renorm_cols_m61(ctx, &dz, frot, &[(gq, sf)]))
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

    pub fn fwd_m61(&self, x: &[Sh], b: usize, ctx: &mut MpcCtx, frac: u32) -> Vec<Sh> {
        let nh = ctx.holders();
        let wq: Vec<u64> = self.w.iter().map(|&v| quant_m61(v, frac)).collect();
        let mut acc_all = Vec::with_capacity(b * self.rows);
        let mut lanes = [0u128; crate::m61::MAX_HOLDERS];
        for r in 0..b {
            let x_row = &x[r * self.cols..(r + 1) * self.cols];
            for i in 0..self.rows {
                let w_row = &wq[i * self.cols..(i + 1) * self.cols];
                lanes[..nh].fill(0);
                for c in 0..self.cols {
                    let wc = w_row[c] as u128;
                    let xl = x_row[c].raw_lanes();
                    for h in 0..nh {
                        lanes[h] = lanes[h].wrapping_add((xl[h] as u128).wrapping_mul(wc));
                    }
                    if (c & 31) == 31 {
                        for h in 0..nh {
                            lanes[h] = crate::m61::fast_m61_reduce128(lanes[h]) as u128;
                        }
                    }
                }
                let mut s = [0u64; crate::m61::MAX_HOLDERS];
                for h in 0..nh {
                    s[h] = crate::m61::fast_m61_reduce128(lanes[h]);
                }
                acc_all.push(Sh::from_raw(nh, s));
            }
        }
        ctx.trunc_slice(&acc_all, frac)
    }

    pub fn bwd_m61(&self, dy: &[Sh], b: usize, ctx: &mut MpcCtx, frac: u32) -> Vec<Sh> {
        let nh = ctx.holders();
        let wq: Vec<u64> = self.w.iter().map(|&v| quant_m61(v, frac)).collect();
        let mut acc_all = vec![Sh::default(); b * self.cols];
        let mut row_lanes = vec![0u128; self.cols * nh];
        for r in 0..b {
            row_lanes.fill(0);
            let dy_row = &dy[r * self.rows..(r + 1) * self.rows];
            for i in 0..self.rows {
                let dl = dy_row[i].raw_lanes();
                let w_row = &wq[i * self.cols..(i + 1) * self.cols];
                for c in 0..self.cols {
                    let wc = w_row[c] as u128;
                    let dst = &mut row_lanes[c * nh..(c + 1) * nh];
                    for h in 0..nh {
                        dst[h] = dst[h].wrapping_add((dl[h] as u128).wrapping_mul(wc));
                    }
                }
                if (i & 31) == 31 {
                    for l in &mut row_lanes {
                        *l = crate::m61::fast_m61_reduce128(*l) as u128;
                    }
                }
            }
            for c in 0..self.cols {
                let mut s = [0u64; crate::m61::MAX_HOLDERS];
                for h in 0..nh {
                    s[h] = crate::m61::fast_m61_reduce128(row_lanes[c * nh + h]);
                }
                acc_all[r * self.cols + c] = Sh::from_raw(nh, s);
            }
        }
        ctx.trunc_slice(&acc_all, frac)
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
        x_sh: &[Sh],
        w_int: &[i32],
        b: usize,
        k: usize,
        n: usize,
        ctx: &mut MpcCtx,
        frac: u32,
        pub_mag_bits: u32,
    ) -> Result<Vec<Sh>, String>;

    /// Forward Hadamard-rotated public GEMM `H_block(signs * X) * W_int`.
    ///
    /// Default implementation applies local 0-round `signed_fwht_sh` on `M61` shares before delegating to
    /// [`Self::public_gemm_m61`]. Backends with fused algebraic Hadamard query packing (such as
    /// [`PackedFountainTrainBackend`] via `RegimeBSessionMaterial`) override this to fuse
    /// `L(x) = H_block(signs * x)` directly inside `build_fused_packed_query` + `gpu_unpack_fused_query`.
    fn public_hadamard_fwd_gemm_m61(
        &mut self,
        tag: u64,
        x_sh: &[Sh],
        signs: &[i8],
        hadamard_block: usize,
        w_int: &[i32],
        b: usize,
        k: usize,
        n: usize,
        ctx: &mut MpcCtx,
        frac: u32,
        pub_mag_bits_unrotated: u32,
    ) -> Result<Vec<Sh>, String> {
        let mut xr = x_sh.to_vec();
        for r in 0..b {
            signed_fwht_sh(&mut xr[r * k..(r + 1) * k], signs, hadamard_block, true);
        }
        let (frot, _) = hadamard_frot_and_adj(hadamard_block);
        self.public_gemm_m61(tag, &xr, w_int, b, k, n, ctx, frac, pub_mag_bits_unrotated + frot)
    }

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
        x_sh: &[Sh],
        w_int: &[i32],
        b: usize,
        k: usize,
        n: usize,
        _ctx: &mut MpcCtx,
        _frac: u32,
        _pub_mag_bits: u32,
    ) -> Result<Vec<Sh>, String> {
        if x_sh.len() != b * k || w_int.len() != k * n {
            return Err("ClearRefTrainBackend shape mismatch".into());
        }
        let mut out = vec![Sh::default(); b * n];
        for r in 0..b {
            let orow = &mut out[r * n..(r + 1) * n];
            for c in 0..k {
                let xv = &x_sh[r * k + c];
                let wrow = &w_int[c * n..(c + 1) * n];
                for j in 0..n {
                    let w = wrow[j];
                    if w == 0 {
                        continue;
                    } else if w == 1 {
                        orow[j].add_assign(xv);
                    } else if w == -1 {
                        orow[j].sub_assign(xv);
                    } else {
                        orow[j].add_scaled_assign(xv, to_m61(w as i128));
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
// Backend 2: SprayedDropletTrainBackend (2-Prime CRT (M31, P31_B) Disjoint-Fleet Spraying — ZERO open_raw!)
// ---------------------------------------------------------------------------------------------------------

#[inline(always)]
fn fold_p31_u64(x: u64, p: u32) -> u32 {
    if p == P31_A {
        let s = (x & 0x7FFF_FFFF).wrapping_add(x >> 31);
        let s2 = (s & 0x7FFF_FFFF).wrapping_add(s >> 31);
        let r = s2 as u32;
        if r >= P31_A { r.wrapping_sub(P31_A) } else { r }
    } else if p == P31_B {
        let s = (x & 0x7FFF_FFFF).wrapping_add((x >> 31).wrapping_mul(19));
        let s2 = (s & 0x7FFF_FFFF).wrapping_add((s >> 31).wrapping_mul(19));
        let mut r = s2 as u32;
        if r >= P31_B { r = r.wrapping_sub(P31_B); }
        if r >= P31_B { r = r.wrapping_sub(P31_B); }
        r
    } else {
        (x % (p as u64)) as u32
    }
}

#[inline(always)]
fn fold_p31_u128(x: u128, p: u32) -> u32 {
    if p == P31_A {
        let lo = (x as u64) & 0x7FFF_FFFF;
        let mid = ((x >> 31) as u64) & 0x7FFF_FFFF;
        let hi1 = ((x >> 62) as u64) & 0x7FFF_FFFF;
        let hi2 = (x >> 93) as u64;
        fold_p31_u64(lo.wrapping_add(mid).wrapping_add(hi1).wrapping_add(hi2), P31_A)
    } else if p == P31_B {
        let mask62 = (1u64 << 62) - 1;
        let lo = (x as u64) & mask62;
        let hi = ((x >> 62) as u64) & mask62;
        let top = (x >> 124) as u64;
        let r0 = fold_p31_u64(lo, P31_B) as u64;
        let r1 = fold_p31_u64(hi, P31_B) as u64;
        let r2 = top.wrapping_mul(130321);
        fold_p31_u64(r0.wrapping_add(r1.wrapping_mul(361)).wrapping_add(r2), P31_B)
    } else {
        (x % (p as u128)) as u32
    }
}

#[inline(always)]
fn add_p31(a: u32, b: u32, p: u32) -> u32 {
    let s = (a as u64).wrapping_add(b as u64);
    (if s >= p as u64 { s.wrapping_sub(p as u64) } else { s }) as u32
}

#[inline(always)]
fn sub_p31(a: u32, b: u32, p: u32) -> u32 {
    if a >= b { a.wrapping_sub(b) } else { (a as u64).wrapping_add(p as u64).wrapping_sub(b as u64) as u32 }
}

#[inline(always)]
fn mul_p31(a: u32, b: u32, p: u32) -> u32 {
    fold_p31_u64((a as u64).wrapping_mul(b as u64), p)
}

fn pow_p31(mut a: u32, mut e: u64, p: u32) -> u32 {
    let mut r = 1u32;
    while e > 0 {
        if e & 1 == 1 {
            r = mul_p31(r, a, p);
        }
        a = mul_p31(a, a, p);
        e >>= 1;
    }
    r
}

#[inline]
fn inv_p31(a: u32, p: u32) -> u32 {
    assert!(a != 0, "inverse of zero mod {p}");
    pow_p31(a, p as u64 - 2, p)
}

#[inline(always)]
fn lift_p31(v: i64, p: u32) -> u32 {
    v.rem_euclid(p as i64) as u32
}

/// Configuration for 2-prime 31-bit CRT `(P31_A, P31_B)` Cauchy-Ramp sprayed public GEMMs.
///
/// `Default::default()` draws a fresh 256-bit OS CSPRNG `session_key` (never a hardcoded constant).
/// Use [`SprayedConfig::deterministic_for_test`] for reproducible unit tests.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SprayedConfig {
    pub ramp_t: usize,
    pub drop_rate: f64,
    pub byzantine_rate: f64,
    /// Legacy single-limb target bits (kept for compatibility; 2-prime CRT achieves `pub_shift = 0` up to `2^58`).
    pub target_int_bits: u32,
    /// 256-bit CSPRNG session key used to derive independent per-holder ramp/probe keys.
    pub session_key: [u8; 32],
    /// Route each holder `h` to a strictly disjoint worker fleet (`worker_fleet_id = h + 1`) so no colluding
    /// worker subset ever observes droplets from more than one holder (`t + 1` holders' shares reconstruct).
    pub disjoint_custodian_fleets: bool,
}

impl Default for SprayedConfig {
    fn default() -> Self {
        let mut session_key = [0u8; 32];
        getrandom::getrandom(&mut session_key).expect("OS CSPRNG getrandom failed for SprayedConfig");
        Self {
            ramp_t: 2,
            drop_rate: 0.25,
            byzantine_rate: 0.10,
            target_int_bits: 12,
            session_key,
            disjoint_custodian_fleets: true,
        }
    }
}

impl SprayedConfig {
    /// Deterministic keyed configuration for reproducible unit/integration tests.
    pub fn deterministic_for_test(seed: u64) -> Self {
        let mut h = blake3::Hasher::new_derive_key("bonsai-lora/sprayed-cfg/test-seed/v2");
        h.update(&seed.to_le_bytes());
        let session_key = *h.finalize().as_bytes();
        Self {
            ramp_t: 2,
            drop_rate: 0.25,
            byzantine_rate: 0.10,
            target_int_bits: 12,
            session_key,
            disjoint_custodian_fleets: true,
        }
    }
}

/// Share-linear 2-Prime 31-bit CRT `(P31_A = 2^31 - 1, P31_B = 2^31 - 19)` `DRGBRTH1` 1D Spot-GPU
/// Cauchy-ramp sprayed public GEMM backend.
///
/// Never reconstructs cleartext activations or cotangents:
/// 1. Enforces the exact 2-prime CRT range guard (`CRT_SAFE_RANGE = 2^58`, with NO dead `.max(1)` clamp!),
///    yielding `pub_shift = 0` (zero input pre-truncation loss!) even at 27B `K = 34816, g128 lq = 127`;
/// 2. Converts `M61` shares into `N`-holder Shamir `(P31_A, P31_B)` shares via unbiased 1-round uniform-pad
///    [`MpcCtx::convert_m61_to_mod_q`];
/// 3. Each holder independently sprays both CRT limbs of its shares under its own BLAKE3-derived key
///    to a **disjoint worker fleet** with 2-probe private Freivalds verification strictly before peeling;
/// 4. Lifts the `N`-holder `(P31_A, P31_B)` output shares directly back to `M61` via oblivious Garner CRT
///    [`MpcCtx::convert_crt2_to_m61`] without opening any secret.
#[derive(Clone, Debug)]
pub struct SprayedDropletTrainBackend {
    pub cfg: SprayedConfig,
    pub stats: PublicBackendStats,
    session_nonce: [u8; 32],
    call_seq: u64,
    /// Public shift selected on the most recent `public_gemm_m61` call (`0` across all 27B `g128` widths).
    pub last_pub_shift: u32,
    /// Worker fleet IDs dispatched per holder (pairwise distinct when `disjoint_custodian_fleets`).
    pub fleet_ids_dispatched: Vec<u64>,
    /// Total 31-bit CRT limbs sprayed across all holders.
    pub crt_limbs_sprayed: u64,
}

impl Drop for SprayedDropletTrainBackend {
    fn drop(&mut self) {
        self.cfg.session_key.zeroize();
        self.session_nonce.zeroize();
    }
}

impl SprayedDropletTrainBackend {
    pub fn new(cfg: SprayedConfig) -> Self {
        let session_nonce = *blake3::keyed_hash(&cfg.session_key, b"bonsai-lora/spray-nonce/default/v2").as_bytes();
        Self {
            cfg,
            stats: PublicBackendStats::default(),
            session_nonce,
            call_seq: 0,
            last_pub_shift: 0,
            fleet_ids_dispatched: Vec::new(),
            crt_limbs_sprayed: 0,
        }
    }

    /// Construct with a fresh OS-CSPRNG `session_nonce` so restarts never reuse Cauchy-Ramp masks.
    pub fn new_ephemeral(cfg: SprayedConfig) -> Result<Self, String> {
        let mut session_nonce = [0u8; 32];
        getrandom::getrandom(&mut session_nonce).map_err(|e| format!("getrandom failed: {e}"))?;
        Ok(Self::with_session_nonce(cfg, session_nonce, 0))
    }

    /// Construct with explicit `(session_nonce, initial_call_seq)` for persisted restart resumption.
    pub fn with_session_nonce(cfg: SprayedConfig, session_nonce: [u8; 32], initial_call_seq: u64) -> Self {
        Self {
            cfg,
            stats: PublicBackendStats::default(),
            session_nonce,
            call_seq: initial_call_seq,
            last_pub_shift: 0,
            fleet_ids_dispatched: Vec::new(),
            crt_limbs_sprayed: 0,
        }
    }

    /// Current monotonic `call_seq` counter (persist alongside `session_nonce` across restarts).
    pub fn call_seq(&self) -> u64 {
        self.call_seq
    }

    /// Spray a single field matrix `xf` (`b x k` elements in `F_prime`) against public `W_int` (`k x n`),
    /// returning `xf * W_int mod prime` (`b x n` in `F_prime`) after 2-probe private Freivalds rejection.
    pub fn spray_prime31_field_matmul(
        &mut self,
        prime: u32,
        party_id: u8,
        limb_id: u8,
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
        let p64 = prime as u64;
        let wf: Vec<u32> = w_int.iter().map(|&v| lift_p31(v as i64, prime)).collect();

        let k_blocks = if b >= 8 && b % 4 == 0 {
            4
        } else if b >= 2 && b % 2 == 0 {
            2
        } else {
            1
        };
        let rb = b / k_blocks;
        // Disjoint fleets give each holder independent collusion isolation; shared fleet raises ramp_t >= 3.
        let min_ramp = if self.cfg.disjoint_custodian_fleets { 2 } else { 3 };
        let ramp_t = self.cfg.ramp_t.max(min_ramp);
        let total_unknowns = k_blocks + ramp_t;

        let worker_fleet_id: u64 = if self.cfg.disjoint_custodian_fleets {
            (party_id as u64) + 1
        } else {
            1
        };
        if self.fleet_ids_dispatched.len() <= party_id as usize {
            self.fleet_ids_dispatched.resize(party_id as usize + 1, 0);
        }
        self.fleet_ids_dispatched[party_id as usize] = worker_fleet_id;

        self.call_seq = self.call_seq.checked_add(1).ok_or("SprayedDropletTrainBackend call_seq overflow")?;
        // Per-holder BLAKE3-256 key + collision-free fixed-width domain-separated CSPRNG stream.
        let mut party_h = blake3::Hasher::new_keyed(&self.cfg.session_key);
        party_h.update(b"bonsai-lora/drgbrth1-crt-1d/v2");
        party_h.update(&self.session_nonce);
        party_h.update(&prime.to_le_bytes());
        party_h.update(&[party_id, limb_id]);
        party_h.update(&worker_fleet_id.to_le_bytes());
        party_h.update(&tag.to_le_bytes());
        party_h.update(&self.call_seq.to_le_bytes());
        let call_key = *party_h.finalize().as_bytes();
        let mut xof = DetRng::from_key(call_key);

        let masks: Vec<Vec<u32>> = (0..ramp_t)
            .map(|_| (0..rb * k).map(|_| xof.below(p64) as u32).collect())
            .collect();

        // Two client-private Freivalds probes r_0, r_1 in F_prime^N and precomputed W * r_p in F_prime^K.
        let probes: [Vec<u32>; 2] = std::array::from_fn(|_| (0..n).map(|_| xof.below(p64) as u32).collect());
        let probe_images: [Vec<u32>; 2] = std::array::from_fn(|p_idx| {
            let pr = &probes[p_idx];
            (0..k)
                .map(|c| {
                    let mut acc = 0u128;
                    let wrow = &wf[c * n..(c + 1) * n];
                    for j in 0..n {
                        acc += (wrow[j] as u128) * (pr[j] as u128);
                    }
                    fold_p31_u128(acc, prime)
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
            let _worker_id = (worker_fleet_id << 32) | (m as u64);
            let alpha = (1000 + m) as u32;
            let coeffs: Vec<u32> = (0..total_unknowns)
                .map(|j| inv_p31(sub_p31(alpha, (j + 1) as u32, prime), prime))
                .collect();
            let mut q = vec![0u32; rb * k];
            for j in 0..k_blocks {
                let cj = coeffs[j];
                let base = j * rb * k;
                for idx in 0..rb * k {
                    q[idx] = add_p31(q[idx], mul_p31(cj, xf[base + idx], prime), prime);
                }
            }
            for t in 0..ramp_t {
                let ct = coeffs[k_blocks + t];
                for idx in 0..rb * k {
                    q[idx] = add_p31(q[idx], mul_p31(ct, masks[t][idx], prime), prime);
                }
            }

            let roll = xof.below(100);
            if roll < drop_pct {
                continue;
            }
            let is_byz = roll < drop_pct + byz_pct;

            let mut resp = vec![0u32; rb * n];
            let mut row_acc = vec![0u64; n];
            for r in 0..rb {
                row_acc.fill(0);
                let mut nz_count = 0usize;
                for c in 0..k {
                    let qv = q[r * k + c] as u64;
                    if qv == 0 {
                        continue;
                    }
                    let wrow = &wf[c * n..(c + 1) * n];
                    for j in 0..n {
                        row_acc[j] = row_acc[j].wrapping_add(qv.wrapping_mul(wrow[j] as u64));
                    }
                    nz_count += 1;
                    if nz_count == 3 {
                        for v in &mut row_acc {
                            *v = fold_p31_u64(*v, prime) as u64;
                        }
                        nz_count = 0;
                    }
                }
                let orow = &mut resp[r * n..(r + 1) * n];
                for j in 0..n {
                    orow[j] = fold_p31_u64(row_acc[j], prime);
                }
            }
            if is_byz {
                let pos = xof.below((rb * n) as u64) as usize;
                let delta = 1 + (xof.below(997) as u32);
                resp[pos] = add_p31(resp[pos], delta, prime);
            }

            // Private 2-probe Freivalds spark check strictly BEFORE peeling (division-free fold).
            let mut pass = true;
            for p_idx in 0..2 {
                let pr = &probes[p_idx];
                let wr = &probe_images[p_idx];
                for r in 0..rb {
                    let mut lhs = 0u128;
                    let r_row = &resp[r * n..(r + 1) * n];
                    for j in 0..n {
                        lhs = lhs.wrapping_add((r_row[j] as u128).wrapping_mul(pr[j] as u128));
                    }
                    let mut rhs = 0u128;
                    let q_row = &q[r * k..(r + 1) * k];
                    for c in 0..k {
                        rhs = rhs.wrapping_add((q_row[c] as u128).wrapping_mul(wr[c] as u128));
                    }
                    if fold_p31_u128(lhs, prime) != fold_p31_u128(rhs, prime) {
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

        // Gauss-Jordan Cauchy inversion over F_prime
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
            let inv_p = inv_p31(aug[col][col], prime);
            for j in col..2 * d {
                aug[col][j] = mul_p31(aug[col][j], inv_p, prime);
            }
            for r in 0..d {
                if r != col && aug[r][col] != 0 {
                    let f = aug[r][col];
                    for j in col..2 * d {
                        aug[r][j] = sub_p31(aug[r][j], mul_p31(f, aug[col][j], prime), prime);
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
                    acc = acc.wrapping_add((aug[blk][d + i] as u128).wrapping_mul(good_rows[i].1[idx] as u128));
                }
                out[base + idx] = fold_p31_u128(acc, prime);
            }
        }
        self.crt_limbs_sprayed += 1;
        Ok(out)
    }

    /// Single-limb `M31` field matmul wrapper (for compatibility & single-limb unit tests).
    pub fn spray_m31_field_matmul(
        &mut self,
        tag: u64,
        xf: &[u32],
        w_int: &[i32],
        b: usize,
        k: usize,
        n: usize,
    ) -> Result<Vec<u32>, String> {
        self.spray_prime31_field_matmul(P31_A, 0, 0, tag, xf, w_int, b, k, n)
    }

    /// Direct signed integer single-limb `M31` sprayed matmul with hard `< 2^30` range guard (for cleartext range tests).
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

    /// Direct signed integer 2-prime CRT `(P31_A, P31_B)` sprayed matmul exact up to `|y| < 2^58`.
    pub fn spray_crt_exact_int_matmul(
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
            if bound >= CRT_SAFE_RANGE {
                self.stats.m31_range_violations += 1;
                return Err(format!("CRT range guard refused projection tag={tag}: bound {bound} >= 2^58"));
            }
        }
        let xa: Vec<u32> = x_int.iter().map(|&v| lift_p31(v, P31_A)).collect();
        let xb: Vec<u32> = x_int.iter().map(|&v| lift_p31(v, P31_B)).collect();
        let ya = self.spray_prime31_field_matmul(P31_A, 0, 0, tag, &xa, w_int, b, k, n)?;
        let yb = self.spray_prime31_field_matmul(P31_B, 0, 1, tag, &xb, w_int, b, k, n)?;
        let m_crt = (P31_A as i128) * (P31_B as i128);
        let half_crt = m_crt / 2;
        let out = ya
            .into_iter()
            .zip(yb)
            .map(|(a, b_val)| {
                let diff = ((b_val as u64 + P31_B as u64 - (a as u64 % P31_B as u64)) % P31_B as u64) as u128;
                let t = (diff * (INV_P31_A_MOD_P31_B as u128)) % (P31_B as u128);
                let rec = (a as i128) + (t as i128) * (P31_A as i128);
                if rec > half_crt { (rec - m_crt) as i64 } else { rec as i64 }
            })
            .collect();
        Ok(out)
    }
}

impl PublicGemmTrainBackend for SprayedDropletTrainBackend {
    fn name(&self) -> &'static str {
        "SprayedDropletTrainBackend(DRGBRTH1-CRT2-31b-DisjointFleet)"
    }

    fn public_gemm_m61(
        &mut self,
        tag: u64,
        x_sh: &[Sh],
        w_int: &[i32],
        b: usize,
        k: usize,
        n: usize,
        ctx: &mut MpcCtx,
        _frac: u32,
        pub_mag_bits: u32,
    ) -> Result<Vec<Sh>, String> {
        if x_sh.len() != b * k || w_int.len() != k * n {
            return Err("SprayedDropletTrainBackend shape mismatch".into());
        }
        // 1. Live 2-prime CRT range guard (NO dead .max(1) clamp!):
        //    CRT_SAFE_RANGE = 2^58 => at 27B K = 34816, g128 lq = 127 (max_col_l1 <= 4.42e6),
        //    range_cap >= 6.5e10 (avail_bits = 35), yielding pub_shift = 0 (ZERO input truncation loss!).
        let max_col_l1: i128 = (0..n)
            .map(|j| (0..k).map(|c| (w_int[c * n + j] as i128).abs()).sum::<i128>())
            .max()
            .unwrap_or(1)
            .max(1);
        let range_cap = (CRT_SAFE_RANGE - 1) / max_col_l1;
        if range_cap == 0 {
            self.stats.m31_range_violations += 1;
            return Err(format!("2-prime CRT public column L1 norm {max_col_l1} exceeds 2^58"));
        }
        let eff_cap = range_cap as u64;
        let avail_bits = 63 - eff_cap.leading_zeros();
        let pub_shift = pub_mag_bits.saturating_sub(avail_bits);
        self.last_pub_shift = pub_shift;

        // 2. Convert M61 shares (with pub_shift == 0 across all 27B widths!) into N-holder Shamir (P31_A, P31_B)
        //    shares. Both CRT limbs come from ONE masked opening per element.
        let truncated = ctx.trunc_slice(x_sh, pub_shift);
        let limbs = ctx.convert_m61_to_mod_qs_slice(&truncated, &[P31_A as u64, P31_B as u64]);
        let nh = ctx.holders();

        // 3. Each holder independently sprays BOTH 31-bit CRT limbs of its own shares to its OWN disjoint worker
        //    fleet. The public GEMM is linear, so holder h's outputs are its Shamir shares of y.
        let mut y_a = Vec::with_capacity(nh);
        let mut y_b = Vec::with_capacity(nh);
        for h in 0..nh {
            let xa: Vec<u32> = limbs[0].iter().map(|s| s.lane(h) as u32).collect();
            let xb: Vec<u32> = limbs[1].iter().map(|s| s.lane(h) as u32).collect();
            y_a.push(self.spray_prime31_field_matmul(P31_A, h as u8, 0, tag, &xa, w_int, b, k, n)?);
            y_b.push(self.spray_prime31_field_matmul(P31_B, h as u8, 1, tag, &xb, w_int, b, k, n)?);
        }

        // 4. Oblivious 2-prime Garner CRT lift back into M61 shares (ZERO open_raw!) and local 2^pub_shift rescale.
        let scale_back = to_m61(1i128 << pub_shift);
        let gather = |ys: &[Vec<u32>], i: usize| ShQ::from_lanes(&ys.iter().map(|v| v[i] as u64).collect::<Vec<_>>());
        let ya: Vec<ShQ> = (0..b * n).map(|i| gather(&y_a, i)).collect();
        let yb: Vec<ShQ> = (0..b * n).map(|i| gather(&y_b, i)).collect();
        let lifted = ctx.convert_crt2_to_m61_slice(&ya, P31_A as u64, &yb, P31_B as u64, INV_P31_A_MOD_P31_B);
        let out: Vec<Sh> =
            lifted.into_iter().map(|y_sh| if pub_shift == 0 { y_sh } else { MpcCtx::mul_pub(y_sh, scale_back) }).collect();
        self.stats.calls += 1;
        self.stats.total_rows += b as u64;
        Ok(out)
    }

    fn stats(&self) -> &PublicBackendStats {
        &self.stats
    }
}

// ---------------------------------------------------------------------------------------------------------
// Backend 3: SingleKskMultiAStreamTrainBackend (58-bit Proth Q_STREAM Split-Key + Oblivious MPC Rounding)
// ---------------------------------------------------------------------------------------------------------

#[inline(always)]
fn addq(a: u64, b: u64) -> u64 {
    let s = a.wrapping_add(b);
    if s >= Q_STREAM { s.wrapping_sub(Q_STREAM) } else { s }
}

#[inline(always)]
fn subq(a: u64, b: u64) -> u64 {
    if a >= b { a.wrapping_sub(b) } else { a.wrapping_add(Q_STREAM.wrapping_sub(b)) }
}

#[inline(always)]
fn negq(a: u64) -> u64 {
    if a == 0 { 0 } else { Q_STREAM.wrapping_sub(a) }
}

#[inline(always)]
fn mulq(a: u64, b: u64) -> u64 {
    debug_assert!(a < Q_STREAM && b < Q_STREAM);
    let prod = (a as u128).wrapping_mul(b as u128);
    let x1 = (prod >> STREAM_Q_BITS) as u64;
    let x0 = (prod as u64) & STREAM_M58;
    let y = (x1 as u128).wrapping_mul(STREAM_Q_FOLD as u128);
    let y_hi = (y >> STREAM_Q_BITS) as u64;
    let t = y_hi.wrapping_mul(STREAM_Q_FOLD).wrapping_add((y as u64) & STREAM_M58).wrapping_add(x0);
    let t2 = (t >> STREAM_Q_BITS).wrapping_mul(STREAM_Q_FOLD).wrapping_add(t & STREAM_M58);
    if t2 >= Q_STREAM { t2.wrapping_sub(Q_STREAM) } else { t2 }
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

fn bernstein_log2(var: f64, l2sq: f64, bound: f64, tau_v: f64) -> f64 {
    let v = var * l2sq;
    if v == 0.0 && bound == 0.0 {
        return f64::NEG_INFINITY;
    }
    1.0 - tau_v * tau_v / (2.0 * (v + bound * tau_v / 3.0)) / std::f64::consts::LN_2
}

fn bernstein_tau(var: f64, l2sq: f64, bound: f64, budget_log2: f64) -> f64 {
    if l2sq == 0.0 || bound == 0.0 {
        return 0.0;
    }
    let (mut lo, mut hi) = (0.0f64, 1.0f64);
    while bernstein_log2(var, l2sq, bound, hi) > budget_log2 {
        hi *= 2.0;
        assert!(hi < 1e30, "bernstein_tau diverged");
    }
    for _ in 0..200 {
        let mid = 0.5 * (lo + hi);
        if bernstein_log2(var, l2sq, bound, mid) > budget_log2 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    hi
}

#[derive(Clone, Debug)]
struct NativeNttQ {
    n: usize,
    tables: Arc<ntt_q_simd::NttQTables>,
    bitrev_n: Vec<usize>,
}

fn build_bitrev(len: usize) -> Vec<usize> {
    let mut rev = vec![0usize; len];
    let bits = len.trailing_zeros();
    for (i, r) in rev.iter_mut().enumerate() {
        *r = i.reverse_bits() >> (usize::BITS - bits);
    }
    rev
}

#[inline(always)]
fn bitrev_permute(a: &mut [u64], bitrev: &[usize]) {
    let n = a.len();
    debug_assert_eq!(n, bitrev.len());
    for i in 0..n {
        let j = bitrev[i];
        if i < j {
            a.swap(i, j);
        }
    }
}

impl NativeNttQ {
    fn new(n: usize) -> Self {
        assert!(n.is_power_of_two() && n >= 4);
        assert_eq!((Q_STREAM - 1) % (2 * n as u64), 0);
        Self {
            n,
            tables: ntt_q_simd::NttQTables::for_degree(n),
            bitrev_n: build_bitrev(n),
        }
    }

    #[inline]
    fn fwd_negacyclic_bitrev_into(&self, p: &[u64], out: &mut [u64]) {
        out.copy_from_slice(p);
        ntt_q_simd::forward_bitrev(out, &self.tables);
    }

    #[inline]
    fn fwd_negacyclic_bitrev(&self, p: &[u64]) -> Vec<u64> {
        let mut v = p.to_vec();
        ntt_q_simd::forward_bitrev(&mut v, &self.tables);
        v
    }

    #[inline]
    fn inv_negacyclic_bitrev_inplace(&self, v: &mut [u64]) {
        ntt_q_simd::inverse_bitrev_scaled(v, &self.tables);
    }

    #[inline]
    fn fwd_negacyclic_into(&self, p: &[u64], out: &mut [u64]) {
        self.fwd_negacyclic_bitrev_into(p, out);
        bitrev_permute(out, &self.bitrev_n);
    }

    fn fwd_negacyclic(&self, p: &[u64]) -> Vec<u64> {
        let mut v = vec![0u64; self.n];
        self.fwd_negacyclic_into(p, &mut v);
        v
    }

    #[inline]
    fn inv_negacyclic_inplace(&self, v: &mut [u64]) {
        bitrev_permute(v, &self.bitrev_n);
        self.inv_negacyclic_bitrev_inplace(v);
    }

    fn inv_negacyclic(&self, hat: &[u64]) -> Vec<u64> {
        let mut v = hat.to_vec();
        self.inv_negacyclic_inplace(&mut v);
        v
    }

    fn mul_poly(&self, a: &[u64], b: &[u64]) -> Vec<u64> {
        let ha = self.fwd_negacyclic_bitrev(a);
        let hb = self.fwd_negacyclic_bitrev(b);
        let mut hc = vec![0u64; self.n];
        ntt_q_simd::pointwise_mul_q(&ha, &hb, &mut hc);
        self.inv_negacyclic_bitrev_inplace(&mut hc);
        hc
    }

    fn mul_specs(&self, ha: &[u64], hb: &[u64]) -> Vec<u64> {
        let mut hc = vec![0u64; self.n];
        ntt_q_simd::pointwise_mul_q(ha, hb, &mut hc);
        self.inv_negacyclic_inplace(&mut hc);
        hc
    }
}

/// Zero-allocation balanced base-`2^z_bits` gadget decomposition directly into `d_polys[0..ell][coeff_idx]`.
#[inline]
fn decompose_balanced_q_col(
    c: u64,
    z_bits: u32,
    ell: usize,
    coeff_idx: usize,
    d_polys: &mut [Vec<u64>],
) -> Result<(), String> {
    if z_bits == 0 || z_bits >= 60 || ell == 0 {
        return Err(format!("invalid gadget parameters z_bits={z_bits}, ell={ell}"));
    }
    let mask = (1i64 << z_bits) - 1;
    let base = 1i64 << z_bits;
    let half = base >> 1;
    let mut v = center_q(c);
    for poly in d_polys.iter_mut().take(ell) {
        let mut d = v & mask;
        if d >= half {
            d -= base;
        }
        poly[coeff_idx] = if d >= 0 { d as u64 } else { Q_STREAM.wrapping_sub((-d) as u64) };
        v = (v - d) >> z_bits;
    }
    if v != 0 {
        return Err(format!(
            "decompose_balanced_q residual {v} != 0 (c={c}, z_bits={z_bits}, ell={ell}): gadget does not cover Q_STREAM"
        ));
    }
    Ok(())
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

/// Adversarial server tamper scenarios used to verify pre-decrypt `DirectStreamSketch` rejection (`sk_reads == 0`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum StreamTamperMode {
    #[default]
    None,
    /// Shift `b_star[0]` by `+1` (server scan corruption).
    BStarPlusOne,
    /// Shift BOTH `b_star[0]` and `m_mask[0]` by `Delta * bias` (bypasses any check trusting server's `m_mask`!).
    BStarAndMaskBias(i64),
    /// Malicious 1-query decryption oracle: returns `a1 = 1, a2 = 0, b_star = 0, m_mask = 0`.
    OracleA1OneZeroRest,
    /// Corrupt `a2[0]` while keeping `b_star` and `a1` valid.
    CorruptA2,
}

#[derive(Clone, Copy, Debug)]
struct StreamSchedule {
    delta_bits: u32,
    total_noise_bound: u64,
    plane_x_max: u128,
    plane_bits: u32,
}

/// Split-Key Single-`ksk` Multi-`A_r` batched `StreamReinsPIRe` backend over the 58-bit Proth prime `Q_STREAM`
/// with **oblivious `Q_STREAM -> M61` MPC phase rounding** and full **`DirectStreamSketch` `(b_star, m_mask, a1, a2)`**
/// pre-decrypt verification.
///
/// Security invariants:
/// - **Zero cleartext phase or mask opening:** NEVER opens `z_masked` or `y + m` in clear. Each holder `h`
///   computes its Shamir share `z_h in Z_{Q_STREAM}` of `Delta * y_q + e_total` from its degree-`t` key share,
///   lifts `[z]` directly into `M61` shares via [`MpcCtx::convert_q_stream_to_m61`], and rounds obliviously with
///   `ctx.trunc`.
///   Zero smudge noise required, zero RLWE noise leaked, zero plaintext bits leaked.
/// - **Zero decryption oracle:** Strictly BEFORE touching `secret_hat_shares`, verifies exact `(a1, a2)` against
///   the public `c1`-only Horner chains AND verifies `b_star` via 2-probe private `DirectStreamSketch` adjoint
///   `<rho, b*> == <rho, B_in W> + <H'^T rho, ksk_b>` (never trusting the server's `m_mask`).
/// - **Verified noise floor + balanced-radix slicing:** Enforces `StreamParams::packing_noise_bound` (`delta_bits >= 25`
///   at `n = 2048` / `>= 26` at `n = 4096`), uses full `CBD(params.cbd_eta())` for `ksk` and
///   `CBD(ceil(20 / (t + 1)))` from each of `t + 1` Shamir-sharing noise contributors (no `t` holders know the
///   total query noise), slices wide `g128` (`lq <= 127`) inputs into exact balanced-radix planes, and
///   derives `A_r` via collision-free BLAKE3-256 keyed XOF over `(crs, session_nonce, params, call_seq, plane, tag, r, blk)`.
pub struct SingleKskMultiAStreamTrainBackend {
    pub params: StreamParams,
    ntt: NativeNttQ,
    crs: Digest,
    session_nonce: [u8; 32],
    /// Committee geometry of the key sharing (must match the `MpcCtx` the backend serves).
    holders: usize,
    t: usize,
    /// Per-holder NTT Shamir shares of `s` and `tau_{-1}(s)` over `F_{Q_STREAM}` (degree `t`).
    secret_hat_shares: Vec<Vec<u64>>,
    secret_neg1_hat_shares: Vec<Vec<u64>>,
    /// Custodians' own uploaded `ksk_b` polynomials (`b_l = -a_l s + e_l + g_l tau_5(s)`), read by the
    /// pre-decrypt `DirectStreamSketch` verifier without ever accessing `secret_hat_shares`.
    ksk_b_raw: Vec<Vec<u64>>,
    /// Single Galois key `ksk`: public `a_l` and uploaded `b_l` in Shoup-precomputed NTT domain
    /// (bit-reversed order for zero-permute server chains, natural order for verifier probe adjoint).
    ksk_a_plus_shoup_br: Vec<ntt_q_simd::ShoupPoly>,
    ksk_b_plus_shoup_br: Vec<ntt_q_simd::ShoupPoly>,
    ksk_a_minus_shoup_br: Vec<ntt_q_simd::ShoupPoly>,
    ksk_b_minus_shoup_br: Vec<ntt_q_simd::ShoupPoly>,
    ksk_a_plus_shoup_nat: Vec<ntt_q_simd::ShoupPoly>,
    ksk_a_minus_shoup_nat: Vec<ntt_q_simd::ShoupPoly>,
    call_seq: u64,
    /// Holder-local streams of the `t + 1` query-noise contributors.
    contributor_rngs: Vec<DetRng>,
    /// Client stream sharing cleartext test inputs (`eval_exact_int_matmul`).
    client_rng: DetRng,
    verifier_rng: DetRng,
    pub inject_tamper_next: bool,
    pub inject_tamper_mode: StreamTamperMode,
    pub last_delta_bits: u32,
    pub last_num_planes: usize,
    pub last_noise_bound: u64,
    pub stats: PublicBackendStats,
}

impl Drop for SingleKskMultiAStreamTrainBackend {
    fn drop(&mut self) {
        self.session_nonce.zeroize();
        for s in &mut self.secret_hat_shares {
            s.zeroize();
        }
        for s in &mut self.secret_neg1_hat_shares {
            s.zeroize();
        }
    }
}

impl SingleKskMultiAStreamTrainBackend {
    /// Deterministic CSPRNG-seeded backend for reproducible tests (`(1, 3, 0)` committee).
    pub fn new(params: StreamParams, seed: u64) -> Self {
        Self::new_for_committee(params, seed, &Committee::three_party())
    }

    /// Deterministic CSPRNG-seeded backend whose RLWE key is Shamir-shared over `committee`.
    pub fn new_for_committee(params: StreamParams, seed: u64, committee: &Committee) -> Self {
        let mut h = blake3::Hasher::new_derive_key("bonsai-lora/stream-backend/test-seed/v2");
        h.update(&seed.to_le_bytes());
        let session_key = *h.finalize().as_bytes();
        let session_nonce = *blake3::keyed_hash(&session_key, b"bonsai-lora/stream-backend/nonce/v2").as_bytes();
        Self::new_with_session_nonce_for(params, session_key, session_nonce, committee)
    }

    /// Ephemeral OS-entropy backend (`getrandom`) generating a fresh 256-bit key & `session_nonce` per session.
    pub fn new_ephemeral(params: StreamParams) -> Result<Self, String> {
        let mut session_key = [0u8; 32];
        let mut session_nonce = [0u8; 32];
        getrandom::getrandom(&mut session_key).map_err(|e| format!("getrandom key failed: {e}"))?;
        getrandom::getrandom(&mut session_nonce).map_err(|e| format!("getrandom nonce failed: {e}"))?;
        Ok(Self::new_with_session_nonce(params, session_key, session_nonce))
    }

    /// Construct with explicit 256-bit `session_key` and unique `session_nonce` (never reuse across restarts!).
    pub fn new_with_session_nonce(params: StreamParams, session_key: [u8; 32], session_nonce: [u8; 32]) -> Self {
        Self::new_with_session_nonce_for(params, session_key, session_nonce, &Committee::three_party())
    }

    /// Construct over `committee` with explicit 256-bit `session_key` and unique `session_nonce`.
    pub fn new_with_session_nonce_for(
        params: StreamParams,
        session_key: [u8; 32],
        session_nonce: [u8; 32],
        committee: &Committee,
    ) -> Self {
        assert!(params.executable(), "StreamParams must use 58-bit Q_STREAM");
        let n = params.n;
        let (holders, t) = (committee.n, committee.t);
        let ntt = NativeNttQ::new(n);
        let master = DetRng::from_key(session_key);
        let mut keygen_rng = master.derive_substream(b"bonsai-lora/stream/keygen/v3");
        let contributor_rngs = (0..=t)
            .map(|h| {
                let mut label = b"bonsai-lora/stream/noise-contributor/v3/".to_vec();
                label.extend_from_slice(&(h as u64).to_le_bytes());
                master.derive_substream(&label)
            })
            .collect();
        let client_rng = master.derive_substream(b"bonsai-lora/stream/client/v3");
        let verifier_rng = master.derive_substream(b"bonsai-lora/stream/verifier/v3");

        let mut crs = [0u8; 32];
        keygen_rng.fill_bytes(&mut crs);

        // Single RLWE secret s from the StreamReinsPIRe session distribution `CBD(STREAM_SECRET_CBD_ETA)`,
        // degree-t Shamir-shared over F_{Q_STREAM} to every holder.
        let secret_q: Vec<u64> =
            (0..n).map(|_| res_q(Self::sample_cbd_eta(&mut keygen_rng, STREAM_SECRET_CBD_ETA) as i128)).collect();
        let mut s_shares = vec![vec![0u64; n]; holders];
        for c in 0..n {
            let sh = shamir_share_q(&mut keygen_rng, secret_q[c], t, holders);
            for h in 0..holders {
                s_shares[h][c] = sh.lane(h);
            }
        }
        let secret_hat_shares: Vec<Vec<u64>> = s_shares.iter().map(|s| ntt.fwd_negacyclic(s)).collect();
        let secret_neg1_hat_shares: Vec<Vec<u64>> =
            s_shares.iter().map(|s| ntt.fwd_negacyclic(&tau(2 * n - 1, s))).collect();
        for s in &mut s_shares {
            s.zeroize();
        }

        // Single Galois key ksk = (a_l, b_l) with full CBD(params.cbd_eta()) lattice error distribution.
        let ksk_eta = params.cbd_eta();
        let secret_t5 = tau(5, &secret_q);
        let ksk_a = expand_ksk_a(&crs, &params);
        let step = 1u64 << params.z_bits;
        let mut g = 1u64;
        let mut ksk_b = Vec::with_capacity(params.ell);
        for l in 0..params.ell {
            let as_prod = ntt.mul_poly(&ksk_a[l], &secret_q);
            let mut b_l = vec![0u64; n];
            for c in 0..n {
                let e = Self::sample_cbd_eta(&mut keygen_rng, ksk_eta);
                b_l[c] = addq(addq(negq(as_prod[c]), res_q(e as i128)), mulq(g, secret_t5[c]));
            }
            ksk_b.push(b_l);
            g = mulq(g, step);
        }

        let ksk_a_plus_shoup_br: Vec<ntt_q_simd::ShoupPoly> = ksk_a
            .iter()
            .map(|p| ntt_q_simd::ShoupPoly::from_canonical(&ntt.fwd_negacyclic_bitrev(p)))
            .collect();
        let ksk_b_plus_shoup_br: Vec<ntt_q_simd::ShoupPoly> = ksk_b
            .iter()
            .map(|p| ntt_q_simd::ShoupPoly::from_canonical(&ntt.fwd_negacyclic_bitrev(p)))
            .collect();
        let ksk_a_minus_shoup_br: Vec<ntt_q_simd::ShoupPoly> = ksk_a
            .iter()
            .map(|p| ntt_q_simd::ShoupPoly::from_canonical(&ntt.fwd_negacyclic_bitrev(&tau(2 * n - 1, p))))
            .collect();
        let ksk_b_minus_shoup_br: Vec<ntt_q_simd::ShoupPoly> = ksk_b
            .iter()
            .map(|p| ntt_q_simd::ShoupPoly::from_canonical(&ntt.fwd_negacyclic_bitrev(&tau(2 * n - 1, p))))
            .collect();
        let ksk_a_plus_shoup_nat: Vec<ntt_q_simd::ShoupPoly> = ksk_a
            .iter()
            .map(|p| ntt_q_simd::ShoupPoly::from_canonical(&ntt.fwd_negacyclic(p)))
            .collect();
        let ksk_a_minus_shoup_nat: Vec<ntt_q_simd::ShoupPoly> = ksk_a
            .iter()
            .map(|p| ntt_q_simd::ShoupPoly::from_canonical(&ntt.fwd_negacyclic(&tau(2 * n - 1, p))))
            .collect();

        let stats = PublicBackendStats { ksk_count: 1, ..PublicBackendStats::default() };
        Self {
            params,
            ntt,
            crs,
            session_nonce,
            holders,
            t,
            secret_hat_shares,
            secret_neg1_hat_shares,
            ksk_b_raw: ksk_b,
            ksk_a_plus_shoup_br,
            ksk_b_plus_shoup_br,
            ksk_a_minus_shoup_br,
            ksk_b_minus_shoup_br,
            ksk_a_plus_shoup_nat,
            ksk_a_minus_shoup_nat,
            call_seq: 0,
            contributor_rngs,
            client_rng,
            verifier_rng,
            inject_tamper_next: false,
            inject_tamper_mode: StreamTamperMode::None,
            last_delta_bits: 0,
            last_num_planes: 0,
            last_noise_bound: 0,
            stats,
        }
    }

    /// Exact centered binomial sample `CBD(eta)` (`var = eta / 2`, works for arbitrary `eta`, e.g., `512`).
    #[inline]
    fn sample_cbd_eta(rng: &mut DetRng, eta: u32) -> i64 {
        let mut acc = 0i64;
        let mut rem = eta;
        while rem >= 64 {
            let a = rng.next_u64();
            let b = rng.next_u64();
            acc += a.count_ones() as i64 - b.count_ones() as i64;
            rem -= 64;
        }
        if rem > 0 {
            let mask = (1u64 << rem) - 1;
            let x = rng.next_u64();
            if rem <= 32 {
                acc += (x & mask).count_ones() as i64 - ((x >> rem) & mask).count_ones() as i64;
            } else {
                let y = rng.next_u64();
                acc += (x & mask).count_ones() as i64 - (y & mask).count_ones() as i64;
            }
        }
        acc
    }

    /// Collision-free cryptographic derivation of public block polynomial `A_{call_seq, plane, tag, row, blk}`
    /// via BLAKE3-256 keyed XOF with unbiased `Q_STREAM` rejection sampling.
    pub fn expand_a_block_train(
        &self,
        call_seq: u64,
        plane_idx: u32,
        tag: u64,
        row_idx: u64,
        blk: u64,
    ) -> Vec<u64> {
        let mut h = blake3::Hasher::new_keyed(&self.crs);
        h.update(b"bonsai-lora/stream-reinspire/a-block/v2");
        h.update(&self.session_nonce);
        h.update(&(self.params.n as u64).to_le_bytes());
        h.update(&self.params.q_bits.to_le_bytes());
        h.update(&self.params.z_bits.to_le_bytes());
        h.update(&(self.params.ell as u64).to_le_bytes());
        h.update(&call_seq.to_le_bytes());
        h.update(&plane_idx.to_le_bytes());
        h.update(&tag.to_le_bytes());
        h.update(&row_idx.to_le_bytes());
        h.update(&blk.to_le_bytes());
        let mut st = DetRng::from_key(*h.finalize().as_bytes());
        (0..self.params.n).map(|_| st.below(Q_STREAM)).collect()
    }

    /// Derive verified `delta_bits` (strictly above `packing_noise_bound + tau_scan`) and exact
    /// balanced-radix plane width `plane_bits`, returning `Err` if parameters cannot achieve `0%` bit-flips.
    fn derive_stream_schedule(
        &self,
        w_int: &[i32],
        b: usize,
        k: usize,
        n_cols: usize,
    ) -> Result<StreamSchedule, String> {
        if b == 0 || k == 0 || n_cols == 0 {
            return Err("SingleKskMultiAStreamTrainBackend: empty shape".into());
        }
        let entries = b.checked_mul(n_cols).ok_or("entries overflow")?;
        let mut col_l1_max = 0u128;
        let mut col_l2sq_max = 0u128;
        let mut w_max = 0u64;
        for j in 0..n_cols {
            let mut l1 = 0u128;
            let mut l2 = 0u128;
            for c in 0..k {
                let aw = (w_int[c * n_cols + j] as i128).unsigned_abs();
                l1 += aw;
                l2 += aw * aw;
                if aw as u64 > w_max {
                    w_max = aw as u64;
                }
            }
            col_l1_max = col_l1_max.max(l1);
            col_l2sq_max = col_l2sq_max.max(l2);
        }
        col_l1_max = col_l1_max.max(1);

        let tau_pack = self.params.packing_noise_bound(entries);
        // t + 1 noise contributors with CBD(eta_c) each sum to CBD((t + 1) eta_c) >= CBD(params.cbd_eta()).
        let contributors = self.t + 1;
        let eta_scan = (contributors as u32 * query_contributor_eta(self.params.cbd_eta(), contributors)) as f64;
        let tau_scan = bernstein_tau(
            eta_scan / 2.0,
            col_l2sq_max as f64,
            eta_scan * (w_max as f64),
            -66.0 - (entries.max(1) as f64).log2(),
        );
        let total_noise = (tau_pack + tau_scan + 2.0).ceil() as u64;

        let mut chosen_delta_bits: Option<u32> = None;
        for db in 4..=STREAM_PROTH_MAX_DELTA_BITS {
            let delta = 1u64 << db;
            if Q_STREAM % delta == 1 && (total_noise as u128) < (delta as u128 / 2) {
                chosen_delta_bits = Some(db);
                break;
            }
        }
        let delta_bits = chosen_delta_bits.ok_or_else(|| {
            format!(
                "SingleKskMultiAStreamTrainBackend: total noise bound {total_noise} exceeds Proth max Delta/2 = 2^{} (n={}, K={}, N={})",
                STREAM_PROTH_MAX_DELTA_BITS - 1,
                self.params.n,
                k,
                n_cols
            )
        })?;

        let half_q = (Q_STREAM / 2) as u128;
        let delta = 1u128 << delta_bits;
        let slack = half_q
            .checked_sub(delta / 2 + total_noise as u128)
            .ok_or("Q_STREAM noise exceeds half-modulus")?;
        let msg_abs_max = (slack / delta).saturating_sub(1);
        if msg_abs_max < 2 {
            return Err(format!(
                "SingleKskMultiAStreamTrainBackend: message headroom {msg_abs_max} exhausted at delta_bits={delta_bits}"
            ));
        }

        let plane_x_max = msg_abs_max / col_l1_max;
        if plane_x_max < 2 {
            return Err(format!(
                "SingleKskMultiAStreamTrainBackend: column L1 norm {col_l1_max} exceeds plane capacity msg_abs_max={msg_abs_max} at delta_bits={delta_bits}"
            ));
        }
        // Choose balanced-radix bit width plane_bits >= 2 such that |digit| <= 2^(plane_bits - 1) <= plane_x_max.
        let plane_bits = (128 - plane_x_max.leading_zeros()).clamp(2, 30);
        debug_assert!((1u128 << (plane_bits - 1)) <= plane_x_max);

        Ok(StreamSchedule {
            delta_bits,
            total_noise_bound: total_noise,
            plane_x_max,
            plane_bits,
        })
    }

    /// Core split-key encrypt -> server scan -> Single-`ksk` packing -> **Full `DirectStreamSketch` + `(a1, a2)`
    /// pre-decrypt verification** over `N`-holder Shamir `Q_STREAM` shares `x_q_shares`.
    ///
    /// Strictly BEFORE returning `(b_stars, a1s, a2s)` (and strictly before ANY read of `secret_hat_shares`
    /// for decryption), verifies BOTH `(a1, a2)` against the public `c1`-only Horner chains AND `b_star` via
    /// 2 private `F_{Q_STREAM}` probes against `(B_in * W_int, H'^T * ksk_b)` without trusting server `m_mask`.
    fn run_split_key_packing(
        &mut self,
        tag: u64,
        plane_idx: u32,
        x_q_shares: &[ShQ],
        w_int: &[i32],
        b: usize,
        k: usize,
        n_cols: usize,
        delta_bits: u32,
        open_ct: &mut dyn FnMut(&[ShQ]) -> Vec<u64>,
    ) -> Result<(Vec<Vec<u64>>, Vec<Vec<u64>>, Vec<Vec<u64>>), String> {
        let n = self.params.n;
        let two_n = 2 * n;
        let k_blocks = k.div_ceil(n);
        let delta = 1u64 << delta_bits;
        if delta_bits > STREAM_PROTH_MAX_DELTA_BITS || Q_STREAM % delta != 1 {
            return Err(format!("Delta = 2^{delta_bits} failed Proth alignment with Q_STREAM"));
        }

        // 1. Split-key encryption: holder h computes its Shamir share ct_h = -s_h * A_r + eps_h + Delta * x_h of
        //    B_in = -s * A_r + e + Delta * x, where eps is the sum of the t + 1 contributors' Shamir-shared CBD noise
        //    (no t holders know e). B_in is an RLWE ciphertext, public by design: it is robustly opened (SCRAPE +
        //    Berlekamp-Welch over F_{Q_STREAM}) with collision-free BLAKE3 A_r derivation (ZERO cleartext x!).
        self.call_seq = self.call_seq.checked_add(1).ok_or("call_seq overflow")?;
        let call_seq = self.call_seq;
        let (holders, t) = (self.holders, self.t);
        let eta_c = query_contributor_eta(self.params.cbd_eta(), t + 1);
        let mut a_rows_hat: Vec<Vec<Vec<u64>>> = Vec::with_capacity(b);
        let mut ct_lanes = vec![[0u64; MAX_HOLDERS]; b * k];
        for r in 0..b {
            let mut row_a_hat = Vec::with_capacity(k_blocks);
            for blk in 0..k_blocks {
                let a_poly = self.expand_a_block_train(call_seq, plane_idx, tag, r as u64, blk as u64);
                let a_hat = self.ntt.fwd_negacyclic(&a_poly);
                for h in 0..holders {
                    let sa_h = self.ntt.mul_specs(&a_hat, &self.secret_hat_shares[h]);
                    for c in 0..n {
                        let col = blk * n + c;
                        if col >= k {
                            break;
                        }
                        let msg_h = mulq(x_q_shares[r * k + col].lane(h), delta);
                        ct_lanes[r * k + col][h] = addq(negq(sa_h[c]), msg_h);
                    }
                }
                row_a_hat.push(a_hat);
            }
            a_rows_hat.push(row_a_hat);
        }
        for lanes in &mut ct_lanes {
            for rng in &mut self.contributor_rngs {
                let e_j = Self::sample_cbd_eta(rng, eta_c);
                let eps = shamir_share_q(rng, res_q(e_j as i128), t, holders);
                for (h, lane) in lanes.iter_mut().enumerate().take(holders) {
                    *lane = addq(*lane, eps.lane(h));
                }
            }
        }
        let cts: Vec<ShQ> = ct_lanes.iter().map(|l| ShQ::from_lanes(&l[..holders])).collect();
        let b_in = open_ct(&cts);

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
        let tamper_mode = if self.inject_tamper_mode != StreamTamperMode::None {
            std::mem::take(&mut self.inject_tamper_mode)
        } else if std::mem::take(&mut self.inject_tamper_next) {
            StreamTamperMode::BStarPlusOne
        } else {
            StreamTamperMode::None
        };

        let mut b_stars = Vec::with_capacity(num_pack_blocks);
        let mut a1s = Vec::with_capacity(num_pack_blocks);
        let mut a2s = Vec::with_capacity(num_pack_blocks);

        for pblk in 0..num_pack_blocks {
            let slot_start = pblk * n;
            let slot_end = (slot_start + n).min(total_outputs);
            let slot_count = slot_end - slot_start;

            // Fast native-Q_STREAM O(n^2 log n) chain_inputs via length-2n DFT in the NTT domain!
            let mut f_hat = vec![vec![0u64; n]; slot_count];
            for i in 0..slot_count {
                let flat = slot_start + i;
                let r = flat / n_cols;
                let j = flat % n_cols;
                let dst = &mut f_hat[i];
                for blk in 0..k_blocks {
                    let ah = &a_rows_hat[r][blk];
                    let wh = &w_hat[blk][j];
                    for s in 0..n {
                        dst[s] = addq(dst[s], mulq(ah[s], wh[s]));
                    }
                }
                for v in dst.iter_mut() {
                    *v = mulq(*v, n_inv);
                }
            }

            let mut wp_hat = vec![vec![0u64; n]; m_chain];
            let mut wm_hat = vec![vec![0u64; n]; m_chain];
            // Since `slot_count <= n` and every index `e = (2r+1) * inv5[k] mod 2n` is ODD, the odd
            // entries of the length-`2n` cyclic DFT equal one half-size length-`n` negacyclic NTT.
            let mut dft_in = vec![0u64; n];
            let mut odd_dft = vec![0u64; n];
            for r in 0..n {
                for i in 0..slot_count {
                    dft_in[i] = f_hat[i][r];
                }
                dft_in[slot_count..].fill(0);
                self.ntt.fwd_negacyclic_into(&dft_in, &mut odd_dft);
                let u = 2 * r + 1;
                for k_step in 0..m_chain {
                    let e = (u * inv5[k_step]) % two_n;
                    debug_assert_eq!(e & 1, 1);
                    let s = e >> 1;
                    wp_hat[k_step][r] = odd_dft[s];
                    wm_hat[k_step][n - 1 - r] = odd_dft[n - 1 - s];
                }
            }
            let w_plus: Vec<Vec<u64>> = wp_hat.iter().map(|h| self.ntt.inv_negacyclic(h)).collect();
            let w_minus: Vec<Vec<u64>> = wm_hat.iter().map(|h| self.ntt.inv_negacyclic(h)).collect();

            // Untrusted server computes (c0_plus, a1) and (c0_minus, a2) via zero-permute AVX2/NEON NTT + Shoup MAC.
            let run_server_chain = |w_k: &[Vec<u64>],
                                    a_hats: &[ntt_q_simd::ShoupPoly],
                                    b_hats: &[ntt_q_simd::ShoupPoly]|
             -> Result<(Vec<u64>, Vec<u64>), String> {
                let mut c0 = vec![0u64; n];
                let mut c1 = vec![0u64; n];
                let mut d_polys = vec![vec![0u64; n]; self.params.ell];
                let mut d_hat = vec![0u64; n];
                let mut acc_a_hat = vec![0u64; n];
                let mut acc_b_hat = vec![0u64; n];
                for k_step in (0..m_chain).rev() {
                    let c0p = tau(5, &c0);
                    let c1p = tau(5, &c1);
                    for coeff_idx in 0..n {
                        decompose_balanced_q_col(
                            c1p[coeff_idx],
                            self.params.z_bits,
                            self.params.ell,
                            coeff_idx,
                            &mut d_polys,
                        )?;
                    }
                    acc_a_hat.fill(0);
                    acc_b_hat.fill(0);
                    for l in 0..self.params.ell {
                        self.ntt.fwd_negacyclic_bitrev_into(&d_polys[l], &mut d_hat);
                        ntt_q_simd::pointwise_mul_shoup_acc_lazy(&mut acc_a_hat, &d_hat, &a_hats[l].w, &a_hats[l].ws62);
                        ntt_q_simd::pointwise_mul_shoup_acc_lazy(&mut acc_b_hat, &d_hat, &b_hats[l].w, &b_hats[l].ws62);
                    }
                    self.ntt.inv_negacyclic_bitrev_inplace(&mut acc_a_hat);
                    self.ntt.inv_negacyclic_bitrev_inplace(&mut acc_b_hat);
                    let wk = &w_k[k_step];
                    for c in 0..n {
                        c0[c] = addq(c0p[c], acc_b_hat[c]);
                        c1[c] = addq(wk[c], acc_a_hat[c]);
                    }
                }
                Ok((c0, c1))
            };

            let (c0_plus, mut a1) = run_server_chain(&w_plus, &self.ksk_a_plus_shoup_br, &self.ksk_b_plus_shoup_br)?;
            let (c0_minus, mut a2) =
                run_server_chain(&w_minus, &self.ksk_a_minus_shoup_br, &self.ksk_b_minus_shoup_br)?;
            self.stats.horner_chains += 1;

            let mut m_mask = vec![0u64; n];
            let mut b_star = vec![0u64; n];
            for i in 0..n {
                m_mask[i] = addq(c0_plus[i], c0_minus[i]);
                let y_i = if i < slot_count { y_scan[slot_start + i] } else { 0 };
                b_star[i] = addq(y_i, m_mask[i]);
            }

            if pblk == 0 {
                match tamper_mode {
                    StreamTamperMode::None => {}
                    StreamTamperMode::BStarPlusOne => {
                        b_star[0] = addq(b_star[0], 1);
                    }
                    StreamTamperMode::BStarAndMaskBias(bias) => {
                        let shift = res_q((bias as i128) * (delta as i128));
                        b_star[0] = addq(b_star[0], shift);
                        m_mask[0] = addq(m_mask[0], shift);
                    }
                    StreamTamperMode::OracleA1OneZeroRest => {
                        a1.fill(0);
                        a1[0] = 1;
                        a2.fill(0);
                        b_star.fill(0);
                        m_mask.fill(0);
                    }
                    StreamTamperMode::CorruptA2 => {
                        a2[0] = addq(a2[0], 1);
                    }
                }
            }

            // 4. Pre-decrypt DirectStreamSketch + exact (a1, a2) verification STRICTLY BEFORE any sk access!
            //    Never trusts server's `m_mask`: verifies BOTH `(a1, a2)` against the public c1-only Horner
            //    chains AND `<rho_t, b*> == <rho_t, B_in W> + <H'^T rho_t, ksk_b>` for 2 fresh private probes!
            if b_star.len() != n
                || a1.len() != n
                || a2.len() != n
                || b_star.iter().chain(&a1).chain(&a2).any(|&v| v >= Q_STREAM)
            {
                self.stats.stream_tamper_rejected += 1;
                return Err("SingleKskMultiAStreamTrainBackend: malformed response shape or non-canonical residue".into());
            }

            let rhos: [Vec<u64>; 2] =
                std::array::from_fn(|_| (0..n).map(|_| self.verifier_rng.below(Q_STREAM)).collect());
            let rho_hats: [Vec<u64>; 2] = std::array::from_fn(|t| self.ntt.fwd_negacyclic(&rhos[t]));
            let rho_shoup: [ntt_q_simd::ShoupPoly; 2] =
                std::array::from_fn(|t| ntt_q_simd::ShoupPoly::from_canonical(&rho_hats[t]));
            let mut c_probe_hat = vec![vec![vec![0u64; n]; self.params.ell]; 2];

            // Public c1-only verifier chain: derives exact expected (a1, a2) AND NTT-domain H'^T rho_t!
            let mut verify_public_chain =
                |w_k: &[Vec<u64>], a_hats: &[ntt_q_simd::ShoupPoly], is_plus: bool| -> Result<Vec<u64>, String> {
                    let mut c1 = vec![0u64; n];
                    let mut d_polys = vec![vec![0u64; n]; self.params.ell];
                    let mut d_hat = vec![0u64; n];
                    let mut d_rev = vec![0u64; n];
                    let mut acc_a_hat = vec![0u64; n];
                    let mut rho0_w = vec![0u64; n];
                    let mut rho0_ws = vec![0u64; n];
                    let mut rho1_w = vec![0u64; n];
                    let mut rho1_ws = vec![0u64; n];
                    let mask_2n = two_n - 1;
                    for k_step in (0..m_chain).rev() {
                        let c1p = tau(5, &c1);
                        for coeff_idx in 0..n {
                            decompose_balanced_q_col(
                                c1p[coeff_idx],
                                self.params.z_bits,
                                self.params.ell,
                                coeff_idx,
                                &mut d_polys,
                            )?;
                        }
                        acc_a_hat.fill(0);
                        let hk_k = inv5[k_step];
                        // Pre-gather permuted probe Shoup weights ONCE across all `ell` gadget limbs!
                        if is_plus {
                            for s in 0..n {
                                let r_idx = (((2 * s + 1).wrapping_mul(hk_k)) & mask_2n) >> 1;
                                rho0_w[s] = rho_shoup[0].w[r_idx];
                                rho0_ws[s] = rho_shoup[0].ws62[r_idx];
                                rho1_w[s] = rho_shoup[1].w[r_idx];
                                rho1_ws[s] = rho_shoup[1].ws62[r_idx];
                            }
                        } else {
                            for s in 0..n {
                                let r_idx = (((2 * (n - 1 - s) + 1).wrapping_mul(hk_k)) & mask_2n) >> 1;
                                rho0_w[s] = rho_shoup[0].w[r_idx];
                                rho0_ws[s] = rho_shoup[0].ws62[r_idx];
                                rho1_w[s] = rho_shoup[1].w[r_idx];
                                rho1_ws[s] = rho_shoup[1].ws62[r_idx];
                            }
                        }
                        for l in 0..self.params.ell {
                            self.ntt.fwd_negacyclic_into(&d_polys[l], &mut d_hat);
                            ntt_q_simd::pointwise_mul_shoup_acc_lazy(
                                &mut acc_a_hat,
                                &d_hat,
                                &a_hats[l].w,
                                &a_hats[l].ws62,
                            );
                            let d_probe: &[u64] = if is_plus {
                                for s in 0..n {
                                    d_rev[s] = d_hat[n - 1 - s];
                                }
                                &d_rev
                            } else {
                                &d_hat
                            };
                            ntt_q_simd::pointwise_mul_shoup_acc_lazy(
                                &mut c_probe_hat[0][l],
                                d_probe,
                                &rho0_w,
                                &rho0_ws,
                            );
                            ntt_q_simd::pointwise_mul_shoup_acc_lazy(
                                &mut c_probe_hat[1][l],
                                d_probe,
                                &rho1_w,
                                &rho1_ws,
                            );
                        }
                        self.ntt.inv_negacyclic_inplace(&mut acc_a_hat);
                        let wk = &w_k[k_step];
                        for c in 0..n {
                            c1[c] = addq(wk[c], acc_a_hat[c]);
                        }
                    }
                    Ok(c1)
                };

            let expected_a1 = verify_public_chain(&w_plus, &self.ksk_a_plus_shoup_nat, true)?;
            let expected_a2 = verify_public_chain(&w_minus, &self.ksk_a_minus_shoup_nat, false)?;
            if a1 != expected_a1 || a2 != expected_a2 {
                self.stats.stream_tamper_rejected += 1;
                return Err(
                    "SingleKskMultiAStreamTrainBackend: pre-decrypt check rejected tampered (a1, a2) packing polynomials"
                        .into(),
                );
            }

            // Verify 2-probe DirectStreamSketch relation <rho_t, b*> == <rho_t, B_in W> + <H'^T rho_t, ksk_b>
            for t in 0..2 {
                let rho_vec = &rhos[t];
                let mut lhs = 0u64;
                for i in 0..n {
                    lhs = addq(lhs, mulq(rho_vec[i], b_star[i]));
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
                let mut pack_dot = 0u64;
                for l in 0..self.params.ell {
                    let c_poly = self.ntt.inv_negacyclic(&c_probe_hat[t][l]);
                    let ksk_l = &self.ksk_b_raw[l];
                    for i in 0..n {
                        pack_dot = addq(pack_dot, mulq(c_poly[i], ksk_l[i]));
                    }
                }
                let rhs = addq(scan_dot, pack_dot);
                if lhs != rhs {
                    self.stats.stream_tamper_rejected += 1;
                    return Err(
                        "SingleKskMultiAStreamTrainBackend: pre-decrypt DirectStreamSketch rejected tampered b_star / m_mask"
                            .into(),
                    );
                }
            }
            let _ = m_mask; // Explicitly unused by verifier (never trusted!)

            b_stars.push(b_star);
            a1s.push(a1);
            a2s.push(a2);
        }

        self.stats.naive_multi_ksk_horner_chains += (b * n_cols.div_ceil(n)) as u64;
        Ok((b_stars, a1s, a2s))
    }

    /// Direct signed-integer Single-`ksk` Multi-`A_r` test entry point with verified `delta_bits` noise floor,
    /// automatic balanced-radix multi-plane slicing, exact rejection-sampled sharing, and pre-decrypt `DirectStreamSketch`.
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
        let sched = self.derive_stream_schedule(w_int, b, k, n_cols)?;
        let delta_bits = sched.delta_bits;
        let plane_bits = sched.plane_bits;
        let x_max = x_int.iter().map(|v| v.unsigned_abs() as u128).max().unwrap_or(0);

        // Slice x_int into exact balanced-radix planes whenever x_max > plane_x_max.
        let mut planes: Vec<Vec<i64>> = Vec::new();
        if x_max <= sched.plane_x_max {
            planes.push(x_int.to_vec());
        } else {
            let base = 1i128 << plane_bits;
            let half = base >> 1;
            let mut rem: Vec<i128> = x_int.iter().map(|&v| v as i128).collect();
            loop {
                let mut digit_plane = Vec::with_capacity(rem.len());
                let mut any_rem = false;
                for v in &mut rem {
                    let hi = (*v + half).div_euclid(base);
                    let d = *v - hi * base;
                    digit_plane.push(d as i64);
                    *v = hi;
                    if hi != 0 {
                        any_rem = true;
                    }
                }
                planes.push(digit_plane);
                if !any_rem {
                    break;
                }
                if planes.len() > 8 {
                    return Err("SingleKskMultiAStreamTrainBackend: input exceeds 8 balanced-radix planes".into());
                }
            }
        }

        self.last_delta_bits = delta_bits;
        self.last_num_planes = planes.len();
        self.last_noise_bound = sched.total_noise_bound;

        let n = self.params.n;
        let total_outputs = b * n_cols;
        let delta = 1u64 << delta_bits;
        let half_delta = (delta >> 1) as i128;
        let mut out_acc = vec![0i128; total_outputs];

        for (plane_idx, x_plane) in planes.iter().enumerate() {
            let (t, holders) = (self.t, self.holders);
            let x_q_shares: Vec<ShQ> =
                x_plane.iter().map(|&v| shamir_share_q(&mut self.client_rng, res_q(v as i128), t, holders)).collect();
            let rec: Vec<usize> = (0..=t).collect();
            let lam = lagrange_zero_q(&rec);
            let mut open_ct = |cts: &[ShQ]| -> Vec<u64> {
                cts.iter().map(|c| rec.iter().zip(&lam).fold(0u64, |acc, (&h, &l)| addq(acc, mulq(l, c.lane(h))))).collect()
            };
            let (b_stars, a1s, a2s) = self.run_split_key_packing(
                tag,
                plane_idx as u32,
                &x_q_shares,
                w_int,
                b,
                k,
                n_cols,
                delta_bits,
                &mut open_ct,
            )?;

            let shift_plane = (plane_idx as u32) * plane_bits;
            for (pblk, ((b_star, a1), a2)) in b_stars.iter().zip(&a1s).zip(&a2s).enumerate() {
                let slot_start = pblk * n;
                let slot_end = (slot_start + n).min(total_outputs);
                let slot_count = slot_end - slot_start;
                self.stats.stream_sk_reads += 1;
                let a1_hat = self.ntt.fwd_negacyclic(a1);
                let a2_hat = self.ntt.fwd_negacyclic(a2);
                let mut phase = b_star.clone();
                for (&h, &l) in rec.iter().zip(&lam) {
                    let p1 = self.ntt.mul_specs(&a1_hat, &self.secret_hat_shares[h]);
                    let p2 = self.ntt.mul_specs(&a2_hat, &self.secret_neg1_hat_shares[h]);
                    for i in 0..slot_count {
                        phase[i] = addq(phase[i], mulq(l, addq(p1[i], p2[i])));
                    }
                }
                for i in 0..slot_count {
                    let cp = center_q(phase[i]) as i128;
                    let decoded = (cp + half_delta).div_euclid(delta as i128);
                    out_acc[slot_start + i] += decoded << shift_plane;
                }
            }
        }
        Ok(out_acc.into_iter().map(|v| v as i64).collect())
    }
}

impl PublicGemmTrainBackend for SingleKskMultiAStreamTrainBackend {
    fn name(&self) -> &'static str {
        "SingleKskMultiAStreamTrainBackend(Q_STREAM-58b-ObliviousMpcRound)"
    }

    fn public_gemm_m61(
        &mut self,
        tag: u64,
        x_sh: &[Sh],
        w_int: &[i32],
        b: usize,
        k: usize,
        n: usize,
        ctx: &mut MpcCtx,
        _frac: u32,
        pub_mag_bits: u32,
    ) -> Result<Vec<Sh>, String> {
        if x_sh.len() != b * k || w_int.len() != k * n {
            return Err("SingleKskMultiAStreamTrainBackend shape mismatch".into());
        }
        if ctx.holders() != self.holders || ctx.committee().t != self.t {
            return Err(format!(
                "SingleKskMultiAStreamTrainBackend: RLWE key shared for (t={}, N={}), MpcCtx has (t={}, N={})",
                self.t,
                self.holders,
                ctx.committee().t,
                ctx.holders()
            ));
        }
        // 1. Derive verified delta_bits >= noise floor (e.g. >= 25 at n=2048, >= 26 at n=4096) & balanced-radix plane width.
        let sched = self.derive_stream_schedule(w_int, b, k, n)?;
        let delta_bits = sched.delta_bits;
        let plane_bits = sched.plane_bits;

        // Public input precision envelope (15 signed magnitude bits + 2 outlier bits = 17 magnitude bits).
        // P balanced-radix planes of width `plane_bits` represent signed values up to ~2^(P * plane_bits - 1),
        // so magnitude `< 2^eff_bits` requires `P * plane_bits >= eff_bits + 1` (1 sign bit!).
        let pub_shift = pub_mag_bits.saturating_sub(15);
        let eff_bits = (pub_mag_bits - pub_shift) + 2;
        let num_planes = (eff_bits + 1).div_ceil(plane_bits).max(1) as usize;
        if num_planes > 6 {
            return Err(format!(
                "SingleKskMultiAStreamTrainBackend: required {num_planes} balanced-radix planes exceeds limit 6"
            ));
        }

        self.last_delta_bits = delta_bits;
        self.last_num_planes = num_planes;
        self.last_noise_bound = sched.total_noise_bound;

        // 2. Truncate M61 shares by public shift and obliviously slice into balanced-radix planes (ZERO open_raw!).
        let mut x_rem: Vec<Sh> = ctx.trunc_slice(x_sh, pub_shift);

        let ring_n = self.params.n;
        let total_outputs = b * n;
        let mut out = vec![Sh::default(); total_outputs];
        let base_pub = to_m61(1i128 << plane_bits);

        for plane_idx in 0..num_planes {
            let x_plane: Vec<Sh> = if plane_idx + 1 == num_planes {
                x_rem.clone()
            } else {
                // Exact balanced-radix digit: d = rem - round(rem / 2^plane_bits) * 2^plane_bits
                // in [-2^(plane_bits - 1), +2^(plane_bits - 1) - 1], zero rounding error (one batched truncation)!
                let hi = ctx.trunc_slice(&x_rem, plane_bits);
                let digits: Vec<Sh> =
                    x_rem.iter().zip(&hi).map(|(&rem, &h)| MpcCtx::sub(rem, MpcCtx::mul_pub(h, base_pub))).collect();
                x_rem = hi;
                digits
            };

            let x_q_shares = ctx.convert_m61_to_mod_q_slice(&x_plane, Q_STREAM);

            // 3. Split-key encrypt -> GPU scan -> Single-ksk packing -> DirectStreamSketch + (a1, a2) verification!
            let mut open_ct = |cts: &[ShQ]| ctx.open_mod_q_batch(OpenKind::ModQ, Q_STREAM, cts);
            let (b_stars, a1s, a2s) = self.run_split_key_packing(
                tag,
                plane_idx as u32,
                &x_q_shares,
                w_int,
                b,
                k,
                n,
                delta_bits,
                &mut open_ct,
            )?;

            // 4. Oblivious Q_STREAM -> M61 MPC Phase Rounding (ZERO cleartext phase opening, ZERO smudge noise!):
            //    Each holder computes its Shamir share z_h in Z_{Q_STREAM} of z = Delta * y_q + e_total;
            //    convert [z] directly into M61 shares and compute [y_q] = ctx.trunc([z], delta_bits)!
            let plane_scale = to_m61(1i128 << ((plane_idx as u32) * plane_bits));
            for (pblk, ((b_star, a1), a2)) in b_stars.iter().zip(&a1s).zip(&a2s).enumerate() {
                let slot_start = pblk * ring_n;
                let slot_end = (slot_start + ring_n).min(total_outputs);
                let slot_count = slot_end - slot_start;
                self.stats.stream_sk_reads += 1;
                let a1_hat = self.ntt.fwd_negacyclic(a1);
                let a2_hat = self.ntt.fwd_negacyclic(a2);

                let mut z_lanes = vec![[0u64; MAX_HOLDERS]; slot_count];
                for h in 0..self.holders {
                    let p1 = self.ntt.mul_specs(&a1_hat, &self.secret_hat_shares[h]);
                    let p2 = self.ntt.mul_specs(&a2_hat, &self.secret_neg1_hat_shares[h]);
                    for i in 0..slot_count {
                        // b_star is public: the constant polynomial adds it on every holder lane.
                        z_lanes[i][h] = addq(addq(p1[i], p2[i]), b_star[i]);
                    }
                }
                let z_q: Vec<ShQ> = z_lanes.iter().map(|l| ShQ::from_lanes(&l[..self.holders])).collect();
                let z_m61 = ctx.convert_mod_q_to_m61_slice(&z_q, Q_STREAM);
                let y_plane = ctx.trunc_slice(&z_m61, delta_bits);
                for (i, &y_plane_sh) in y_plane.iter().enumerate() {
                    let term = if plane_idx == 0 { y_plane_sh } else { MpcCtx::mul_pub(y_plane_sh, plane_scale) };
                    out[slot_start + i] = MpcCtx::add(out[slot_start + i], term);
                }
            }
        }

        if pub_shift > 0 {
            let scale_back = to_m61(1i128 << pub_shift);
            for v in &mut out {
                *v = MpcCtx::mul_pub(*v, scale_back);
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

/// Batched `y[r, c] = trunc(trunc(raw[r, c], frot) * cols[c].0, cols[c].1)` over a row-major tensor whose row
/// width is `cols.len()` (a single entry broadcasts to every column): two batched truncations in total.
fn renorm_cols_m61(ctx: &mut MpcCtx, raw: &[Sh], frot: u32, cols: &[(u64, u32)]) -> Vec<Sh> {
    let n = cols.len();
    let norm = ctx.trunc_slice(raw, frot);
    let scaled: Vec<Sh> = norm.iter().enumerate().map(|(i, &v)| MpcCtx::mul_pub(v, cols[i % n].0)).collect();
    let shifts: Vec<u32> = (0..raw.len()).map(|i| cols[i % n].1).collect();
    ctx.trunc_mixed_slice(&scaled, &shifts)
}

/// Batched optional per-column prescale `trunc(dy * rq, frac)` (`None` columns pass through untouched).
fn prescale_cols_m61(ctx: &mut MpcCtx, dy: &[Sh], ratios: &[Option<u64>], frac: u32) -> Vec<Sh> {
    let n = ratios.len();
    let pre: Vec<Sh> = dy
        .iter()
        .enumerate()
        .map(|(i, &v)| match ratios[i % n] {
            Some(rq) => MpcCtx::mul_pub(v, rq),
            None => v,
        })
        .collect();
    let shifts: Vec<u32> = (0..dy.len()).map(|i| if ratios[i % n].is_some() { frac } else { 0 }).collect();
    ctx.trunc_mixed_slice(&pre, &shifts)
}

/// Interleave per-part row-major tensors `[(t_j, width_j)]` into one `b x sum(width_j)` stacked tensor.
fn interleave_cols(parts: &[(&[Sh], usize)], b: usize) -> Vec<Sh> {
    let mut out = Vec::with_capacity(b * parts.iter().map(|p| p.1).sum::<usize>());
    for r in 0..b {
        for &(t, w) in parts {
            out.extend_from_slice(&t[r * w..(r + 1) * w]);
        }
    }
    out
}

/// Split a row-major stacked tensor into its per-part row-major tensors of the given widths.
fn split_cols(y: &[Sh], widths: &[usize]) -> Vec<Vec<Sh>> {
    let n_tot: usize = widths.iter().sum();
    let b = y.len() / n_tot;
    let mut parts: Vec<Vec<Sh>> = widths.iter().map(|&w| Vec::with_capacity(b * w)).collect();
    for row in y.chunks(n_tot) {
        let mut off = 0;
        for (p, &w) in parts.iter_mut().zip(widths) {
            p.extend_from_slice(&row[off..off + w]);
            off += w;
        }
    }
    parts
}

// ---------------------------------------------------------------------------------------------------------
// Backend 4: PackedFountainTrainBackend (N-Holder Packed Shamir + Regime B Fused Packed StreamReinsPIRe)
// ---------------------------------------------------------------------------------------------------------

/// Configuration for [`PackedFountainTrainBackend`] unifying `bonsai-lora`'s forward & backward
/// public-transpose `PTQ1_0` (`g128` + Hadamard `H_512`/`H_1024`) projections onto `share-fountain`'s
/// `N`-holder Packed Shamir (`PssContext`, `MuQuotientScrape` `DRG-SCRAPE-FS-v1`, Berlekamp-Welch) and
/// Regime B 58-bit Proth `Q_STREAM` `RegimeBSessionMaterial` + `StreamServerLayer` + `DirectStreamSketch` +
/// `BfvWrapLiftParams` (`Q_STREAM -> M61`).
#[derive(Clone, Debug)]
pub struct PackedFountainConfig {
    /// 58-bit Proth `Q_STREAM` `StreamReinsPIRe` ring & gadget parameters.
    pub stream_params: StreamParams,
    /// Total `N`-holder packed Shamir committee size (`2 * d + 2 <= N`, where `d = t_priv + l_pack - 1`).
    pub n_holders: usize,
    /// Packed Shamir slot count `l` (power of 2, `1 <= l <= stream_params.n`).
    pub l_pack: usize,
    /// Packed Shamir privacy threshold `t`.
    pub t_priv: usize,
    /// 256-bit CSPRNG session key (drawn from OS entropy in `Default::default()`).
    pub session_key: [u8; 32],
    /// Simulated straggler/dropout holders omitted from Rotating-King arrivals (`0` = all `N` respond).
    pub shamir_dropouts: usize,
    /// Simulated Byzantine Shamir liars injected right inside fastest-`(deg + 1)` arrivals when active.
    pub shamir_liars: usize,
    /// Inject `shamir_liars` every `shamir_liar_stride` Rotating-King openings (`0` = disabled, `1` = every opening).
    pub shamir_liar_stride: usize,
}

impl Default for PackedFountainConfig {
    fn default() -> Self {
        let mut session_key = [0u8; 32];
        getrandom::getrandom(&mut session_key).expect("OS CSPRNG getrandom failed for PackedFountainConfig");
        Self {
            stream_params: StreamParams::insecure_test(64),
            n_holders: 64,
            l_pack: 16,
            t_priv: 8,
            session_key,
            shamir_dropouts: 0,
            shamir_liars: 0,
            shamir_liar_stride: 0,
        }
    }
}

impl PackedFountainConfig {
    /// Deterministic BLAKE3-keyed configuration for reproducible unit/integration tests.
    pub fn deterministic_for_test(
        seed: u64,
        stream_params: StreamParams,
        n_holders: usize,
        l_pack: usize,
        t_priv: usize,
    ) -> Self {
        let mut h = blake3::Hasher::new_derive_key("bonsai-lora/packed-fountain-cfg/test-seed/v1");
        h.update(&seed.to_le_bytes());
        let session_key = *h.finalize().as_bytes();
        Self {
            stream_params,
            n_holders,
            l_pack,
            t_priv,
            session_key,
            shamir_dropouts: 0,
            shamir_liars: 0,
            shamir_liar_stride: 0,
        }
    }

    /// Validate committee geometry, `Q_STREAM` compatibility, `MuQuotientScrape` dual degree, and
    /// Berlekamp-Welch unique decoding radius across both degree-`d` and degree-`(d + l - 1)` openings.
    pub fn validate(&self) -> Result<(), String> {
        if !self.stream_params.executable() {
            return Err("PackedFountainConfig requires 58-bit Proth Q_STREAM StreamParams".into());
        }
        if !self.l_pack.is_power_of_two() || self.l_pack == 0 || self.l_pack > self.stream_params.n {
            return Err(format!(
                "PackedFountainConfig l_pack={} must be power of 2 in 1..={}",
                self.l_pack, self.stream_params.n
            ));
        }
        let d = self.t_priv + self.l_pack - 1;
        let d2 = 2 * d;
        if d2 + 2 > self.n_holders {
            return Err(format!(
                "PackedFountainConfig requires 2d + 2 <= N for MuQuotientScrape & open_2d (2d+2={}, N={})",
                d2 + 2,
                self.n_holders
            ));
        }
        if self.shamir_dropouts >= self.n_holders {
            return Err("PackedFountainConfig shamir_dropouts >= n_holders".into());
        }
        let responders = self.n_holders - self.shamir_dropouts;
        let deg_high = d + self.l_pack - 1;
        if responders < deg_high + 1 {
            return Err(format!(
                "PackedFountainConfig responders={responders} < deg_high+1={}",
                deg_high + 1
            ));
        }
        let max_e_high = (responders - deg_high - 1) / 2;
        if self.shamir_liars > max_e_high {
            return Err(format!(
                "PackedFountainConfig shamir_liars={} exceeds unique Berlekamp-Welch radius {max_e_high} at deg_high={deg_high} (m={responders})",
                self.shamir_liars
            ));
        }
        Ok(())
    }
}

/// Cryptographic custody & Byzantine fault-recovery audit counters for [`PackedFountainTrainBackend`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PackedFountainAudit {
    /// Cleartext input `x` openings inside the backend (ALWAYS `0`!).
    pub cleartext_x_openings: u64,
    /// Cleartext output `y` openings inside the backend (ALWAYS `0`!).
    pub cleartext_y_openings: u64,
    /// Masked `Sh -> N-holder PSS M61` conversions executed.
    pub masked_input_conversions: u64,
    /// Masked `HighDegreeShare M61 -> Sh` conversions executed (`Degree2dZeroMask`, Trap 2B safe).
    pub masked_output_conversions: u64,
    /// `DRG-SCRAPE-FS-v1` Fiat-Shamir `MuQuotientScrape` dealer double-sharing batch checks executed.
    pub mu_quotient_scrape_checks: u64,
    /// Malicious ceremony dealers rejected by `MuQuotientScrape` with `0` abort.
    pub mu_quotient_malicious_dealers_rejected: u64,
    /// Total `M61` Rotating-King openings executed via `PssContext::rotating_king_open_grief_free`.
    pub king_openings_total: u64,
    /// Optimistic `p50` fastest-`(deg + 1)` Rotating-King openings that passed `DRG-SCRAPE-FS-v1`.
    pub king_optimistic_hits: u64,
    /// Rotating-King openings where `DRG-SCRAPE-FS-v1` caught corruption and Berlekamp-Welch recovered.
    pub bw_fallbacks: u64,
    /// Exact Byzantine Shamir liar holder instances identified & blamed by Berlekamp-Welch.
    pub shamir_liars_caught: u64,
    /// Honest Shamir holders falsely blamed (ALWAYS `0`!).
    pub shamir_honest_blamed: u64,
    /// Fused Algebraic Packed Queries built via `RegimeBSessionMaterial::build_fused_packed_query`.
    pub fused_queries_built: u64,
    /// Confirms mandatory `[[0]]_{2d}` degree-blinding was enforced on every fused query.
    pub zero_2d_blinding_enforced: bool,
    /// Forward projections where `L(x) = H_block(signs * x)` was algebraically fused inside `RegimeBSessionMaterial`.
    pub fused_hadamard_fwd_calls: u64,
    /// Worker RLWE/NTT responses verified via `DirectStreamSketch` + `(a1, a2)` mask digest strictly before decryption.
    pub rlwe_responses_verified: u64,
    /// Packed `BfvWrapLiftParams` (`Q_STREAM -> M61`) share lifts executed.
    pub bfv_wrap_lifts_executed: u64,
    /// Calls that activated oblivious multi-plane balanced-radix slicing (`num_x_planes >= 2` or `num_w_planes >= 2`).
    pub multi_plane_calls: u64,
    /// Balanced-radix input planes used on the most recent call.
    pub last_num_x_planes: usize,
    /// Signed `i8` weight planes used on the most recent call.
    pub last_num_w_planes: usize,
    /// `BfvWrapLiftParams::proth_58b(k_msg)` parameter `k_msg` used on the most recent call.
    pub last_k_msg: u32,
    /// `BfvWrapLiftParams::delta` used on the most recent call.
    pub last_delta: u64,
    /// Exact liar holder IDs blamed on the most recent Berlekamp-Welch recovery.
    pub last_blamed_holders: Vec<usize>,
}

struct CachedFountainLayer {
    w_iw: IntWeight,
    server: StreamServerLayer,
    expected_mask: StreamMaskPublic,
    sketch: DirectStreamSketch,
    a_blocks_ntt: Vec<Vec<u64>>,
    ksk_a_ntt: Vec<Vec<u64>>,
    max_rows: usize,
    fused_l1_cache: HashMap<(usize, usize), u128>,
}

fn hash_i8_weight_plane(tag: u64, w_plane_idx: usize, k_pad: usize, n_pad: usize, w_i8: &[i8]) -> Digest {
    let mut h = blake3::Hasher::new();
    h.update(b"bonsai-lora/packed-fountain/w-plane/v1");
    h.update(&tag.to_le_bytes());
    h.update(&(w_plane_idx as u64).to_le_bytes());
    h.update(&(k_pad as u64).to_le_bytes());
    h.update(&(n_pad as u64).to_le_bytes());
    // Safety: i8 and u8 have identical layout and alignment.
    let bytes: &[u8] = unsafe { std::slice::from_raw_parts(w_i8.as_ptr() as *const u8, w_i8.len()) };
    h.update(bytes);
    *h.finalize().as_bytes()
}

/// Decompose integer weights `w_int` (`k x n`) into padded `(k_pad x n_pad)` `i8` planes (entries strictly in
/// `[-127, 127]`, never `i8::MIN = -128` as required by `StreamLayerParams::derive`).
fn decompose_weight_planes_i8(
    w_int: &[i32],
    k: usize,
    n: usize,
    k_pad: usize,
    n_pad: usize,
) -> Vec<(i128, Vec<i8>)> {
    let mut max_abs = 0i32;
    for &v in w_int {
        max_abs = max_abs.max(v.saturating_abs());
    }
    if max_abs == 0 {
        return Vec::new();
    }
    if max_abs <= 127 {
        let mut w_i8 = vec![0i8; k_pad * n_pad];
        for c in 0..k {
            for j in 0..n {
                w_i8[c * n_pad + j] = w_int[c * n + j] as i8;
            }
        }
        return vec![(1i128, w_i8)];
    }
    // Balanced base-128 decomposition: digits in [-64, 63] (strictly inside [-127, 127]!).
    let mut rem: Vec<i64> = vec![0i64; k_pad * n_pad];
    for c in 0..k {
        for j in 0..n {
            rem[c * n_pad + j] = w_int[c * n + j] as i64;
        }
    }
    let mut planes = Vec::new();
    let mut scale = 1i128;
    loop {
        let mut digit_plane = vec![0i8; k_pad * n_pad];
        let mut any_rem = false;
        let mut any_nz = false;
        for (dst, v) in digit_plane.iter_mut().zip(rem.iter_mut()) {
            let hi = (*v + 64).div_euclid(128);
            let d = *v - hi * 128;
            debug_assert!((-64..=63).contains(&d));
            *dst = d as i8;
            if d != 0 {
                any_nz = true;
            }
            *v = hi;
            if hi != 0 {
                any_rem = true;
            }
        }
        if any_nz {
            planes.push((scale, digit_plane));
        }
        if !any_rem {
            break;
        }
        scale *= 128;
    }
    planes
}

fn build_int_weight_plane(name: String, w_i8: Vec<i8>, k_pad: usize, n_pad: usize) -> IntWeight {
    let mut col_l1_max = 0u64;
    let mut col_l2sq_max = 0u64;
    let mut wmax = 0u32;
    for j in 0..n_pad {
        let mut l1 = 0u64;
        let mut l2 = 0u64;
        for c in 0..k_pad {
            let av = w_i8[c * n_pad + j].unsigned_abs() as u64;
            l1 += av;
            l2 += av * av;
            if av as u32 > wmax {
                wmax = av as u32;
            }
        }
        col_l1_max = col_l1_max.max(l1);
        col_l2sq_max = col_l2sq_max.max(l2);
    }
    IntWeight {
        name,
        k: k_pad,
        n: n_pad,
        w: w_i8,
        col_scale: vec![1.0; n_pad],
        lq: wmax.max(1),
        col_l2sq_max: col_l2sq_max.max(1),
        wmax: wmax.max(1),
        col_l1_max: col_l1_max.max(1),
        scale_rel_err_rms: 0.0,
    }
}

/// Exact deterministic column-L1 upper bound `max_j ||(H_block W[:, j])||_1` for fused Hadamard `L(x) = H_block(signs * x)`.
/// Since `|<H_block(signs * x), W[:, j]>| == |<x, signs * H_block(W[:, j])>| <= |x|_inf * ||H_block(W[:, j])||_1`,
/// this bound is exact with zero approximation.
fn effective_col_l1_max_fused(w_iw: &IntWeight, n_live: usize, hadamard_block: usize) -> u128 {
    if hadamard_block <= 1 {
        return (w_iw.col_l1_max as u128).max(1);
    }
    let k = w_iw.k;
    let n_pad = w_iw.n;
    let mut col_buf = vec![0i64; k];
    let mut max_l1 = 1u128;
    for j in 0..n_live {
        for c in 0..k {
            col_buf[c] = w_iw.w[c * n_pad + j] as i64;
        }
        for chunk in col_buf.chunks_exact_mut(hadamard_block) {
            let mut h = 1;
            while h < hadamard_block {
                for base in (0..hadamard_block).step_by(2 * h) {
                    for i in base..base + h {
                        let a = chunk[i];
                        let b = chunk[i + h];
                        chunk[i] = a + b;
                        chunk[i + h] = a - b;
                    }
                }
                h <<= 1;
            }
        }
        let l1: u128 = col_buf.iter().map(|v| v.unsigned_abs() as u128).sum();
        if l1 > max_l1 {
            max_l1 = l1;
        }
    }
    max_l1
}

/// Fourth [`PublicGemmTrainBackend`]: **`PackedFountainTrainBackend`** unifying `bonsai-lora`'s confidential
/// forward & backward public-transpose `PTQ1_0` (`g128` + Hadamard `H_512`/`H_1024`) projections directly onto
/// `share-fountain`'s `N`-holder Packed Shamir + Regime B `93.3x` Fused Algebraic Packed `StreamReinsPIRe` bridge!
///
/// Protocol & security guarantees:
/// 1. **Zero cleartext openings (`cleartext_x_openings == 0`, `cleartext_y_openings == 0`):**
///    - Input `[x]` (`MpcCtx` `(t, N)` Shamir) -> `N`-holder `PssContext` (`M61`, deg `d`) uses a dealer-correlated
///      `([m], [[m]]_d, [[m]]_{2d})` mask whose packed degrees are `MuQuotientScrape`-verified (`DRG-SCRAPE-FS-v1`),
///      opening only `x + m` through the `MpcCtx` grief-repellent engine (`ctx.open_masked_batch`),
///    - `M61` -> `Q_STREAM` uses exact Mersenne `C_msb` masked conversion opened via
///      `PssContext::rotating_king_open_grief_free` (Berlekamp-Welch Byzantine liar recovery & exact holder blame!),
///    - Output `HighDegreeShare` (`M61`, deg `d + l - 1`) -> `[y]` (`MpcCtx` committee) uses Trap-2B-safe `Degree2dZeroMask`
///      (degree `d + l - 1`) masked conversion opened via `rotating_king_open_grief_free` (Berlekamp-Welch)!
/// 2. **Mandatory `[[0]]_{2d}` degree-blinding & fused Hadamard:**
///    Every RLWE query is constructed via `RegimeBSessionMaterial::build_fused_packed_query` (always enforcing
///    `[[0]]_{2d}` blinding) and unpacked via `gpu_unpack_fused_query`, fusing `L(x) = H_block(signs * x)` on
///    forward `PTQ1_0` projections.
/// 3. **Pre-decrypt RLWE integrity (`sk_reads == 0` on tamper):**
///    Worker responses from `StreamServerLayer::respond` are verified against BOTH certified public masks
///    `(a1, a2)` AND `DirectStreamSketch::verify_row` strictly BEFORE accessing any RLWE secret shares
///    (`holder_u`), rotating retired sketches automatically on rejection.
/// 4. **Oblivious multi-plane balanced-radix slicing & exact `BfvWrapLiftParams` (`Q_STREAM -> M61`):**
///    Whenever `msg_bound * Delta >= Q_STREAM / 2` (or `msg_bound >= 2^{k_msg - 2}`), inputs are obliviously
///    sliced into exact balanced-radix planes in `M61` (`pub_shift == 0`, zero quantization loss!), lifted via
///    `BfvWrapLiftParams::proth_58b(k_msg)` with exact `noise_bound + smudge_bound < max_noise_margin()`.
pub struct PackedFountainTrainBackend {
    pub cfg: PackedFountainConfig,
    pub ctx_m61: PssContext,
    pub ctx_q: PssContext,
    pub ntt: ProthNtt,
    session_nonce: [u8; 32],
    offline_rng: FountainRng,
    verifier_rng: FountainRng,
    king_seq: usize,
    layer_cache: HashMap<(u64, usize, usize, usize, Digest), CachedFountainLayer>,
    /// One-shot RLWE worker fault injector (consumed on the next `StreamServerLayer::respond` call).
    pub inject_worker_fault: WorkerFaultInjection,
    /// One-shot override injecting `k` Byzantine Shamir liars on the very next Rotating-King opening.
    pub inject_shamir_liars_next: usize,
    pub stats: PublicBackendStats,
    pub audit: PackedFountainAudit,
}

impl Drop for PackedFountainTrainBackend {
    fn drop(&mut self) {
        self.cfg.session_key.zeroize();
        self.session_nonce.zeroize();
    }
}

impl PackedFountainTrainBackend {
    /// Construct a validated [`PackedFountainTrainBackend`] from `cfg`.
    pub fn new(cfg: PackedFountainConfig) -> Result<Self, String> {
        cfg.validate()?;
        let session_nonce = *blake3::keyed_hash(&cfg.session_key, b"bonsai-lora/packed-fountain/nonce/v1").as_bytes();
        Self::with_session_nonce(cfg, session_nonce)
    }

    /// Construct with a fresh OS-CSPRNG `session_nonce`.
    pub fn new_ephemeral(cfg: PackedFountainConfig) -> Result<Self, String> {
        cfg.validate()?;
        let mut session_nonce = [0u8; 32];
        getrandom::getrandom(&mut session_nonce).map_err(|e| format!("getrandom failed: {e}"))?;
        Self::with_session_nonce(cfg, session_nonce)
    }

    /// Construct with explicit `(cfg, session_nonce)`.
    pub fn with_session_nonce(cfg: PackedFountainConfig, session_nonce: [u8; 32]) -> Result<Self, String> {
        cfg.validate()?;
        let ctx_m61 = PssContext::new_m61(cfg.n_holders, cfg.l_pack, cfg.t_priv);
        let ctx_q = PssContext::new_q_stream(cfg.n_holders, cfg.l_pack, cfg.t_priv);
        let ntt = ProthNtt::new(cfg.stream_params.n);

        let derive_seed = |label: &[u8]| -> [u8; 32] {
            let mut h = blake3::Hasher::new_keyed(&cfg.session_key);
            h.update(&session_nonce);
            h.update(label);
            *h.finalize().as_bytes()
        };
        let offline_rng = FountainRng::from_seed_32(derive_seed(b"bonsai-lora/packed-fountain/offline/v1"));
        let verifier_rng = FountainRng::from_seed_32(derive_seed(b"bonsai-lora/packed-fountain/verifier/v1"));

        Ok(Self {
            cfg,
            ctx_m61,
            ctx_q,
            ntt,
            session_nonce,
            offline_rng,
            verifier_rng,
            king_seq: 0,
            layer_cache: HashMap::new(),
            inject_worker_fault: WorkerFaultInjection::None,
            inject_shamir_liars_next: 0,
            stats: PublicBackendStats::default(),
            audit: PackedFountainAudit::default(),
        })
    }

    /// Run a committee offline ceremony probe verifying `DRG-SCRAPE-FS-v1` Fiat-Shamir `MuQuotientScrape`
    /// + Cauchy hyper-invertible extraction over `n_dealers` contributors, explicitly catching injected
    /// degree-cheating AND secret-mismatch malicious dealers with `0` abort.
    ///
    /// Returns `(verified_double_sharings_extracted, rejected_dealer_ids)`.
    pub fn verify_ceremony_double_sharing_batch(
        &mut self,
        n_dealers: usize,
        mal_deg_dealers: &[usize],
        mal_mismatch_dealers: &[usize],
    ) -> Result<(usize, Vec<usize>), String> {
        let d = self.ctx_m61.d;
        let d2 = 2 * d;
        let mut dealer_d = Vec::with_capacity(n_dealers);
        let mut dealer_2d = Vec::with_capacity(n_dealers);
        for i in 0..n_dealers {
            let sec: Vec<u64> = (0..self.ctx_m61.l).map(|_| self.offline_rng.next_m61()).collect();
            let (mut sd, mut s2d) = self.ctx_m61.share_double(&sec, &mut self.offline_rng);
            if mal_deg_dealers.contains(&i) {
                sd = self.ctx_m61.share_deg(&sec, d + 1, &mut self.offline_rng);
            } else if mal_mismatch_dealers.contains(&i) {
                let mut sec_evil = sec.clone();
                sec_evil[0] = m61_add(sec_evil[0], 1);
                s2d = self.ctx_m61.share_deg(&sec_evil, d2, &mut self.offline_rng);
            }
            dealer_d.push(sd);
            dealer_2d.push(s2d);
        }
        let out = extract_verified_double_sharings(&self.ctx_m61, &dealer_d, &dealer_2d);
        self.audit.mu_quotient_scrape_checks += 1;
        self.audit.mu_quotient_malicious_dealers_rejected += out.rejected_dealers.len() as u64;
        Ok((out.shares_d.len(), out.rejected_dealers))
    }

    fn next_layer_seed(&self, tag: u64, w_plane_idx: usize, w_digest: &Digest) -> Digest {
        let mut h = blake3::Hasher::new_keyed(&self.cfg.session_key);
        h.update(b"bonsai-lora/packed-fountain/layer-seed/v1");
        h.update(&self.session_nonce);
        h.update(&tag.to_le_bytes());
        h.update(&(w_plane_idx as u64).to_le_bytes());
        h.update(w_digest);
        *h.finalize().as_bytes()
    }

    fn next_sketch_seed(&mut self) -> Digest {
        let mut seed = [0u8; 32];
        self.verifier_rng.fill_bytes(&mut seed);
        seed
    }

    fn ensure_cached_layer(
        &mut self,
        tag: u64,
        w_plane_idx: usize,
        k_pad: usize,
        n_pad: usize,
        w_i8: Vec<i8>,
        rows: usize,
    ) -> Result<(u64, usize, usize, usize, Digest), String> {
        let w_digest = hash_i8_weight_plane(tag, w_plane_idx, k_pad, n_pad, &w_i8);
        let key = (tag, w_plane_idx, k_pad, n_pad, w_digest);

        let needs_full_rebuild = match self.layer_cache.get(&key) {
            None => true,
            Some(c) => c.max_rows < rows,
        };
        if needs_full_rebuild {
            let max_rows = rows.max(self.layer_cache.get(&key).map(|c| c.max_rows).unwrap_or(0));
            let w_iw = build_int_weight_plane(format!("pf-t{tag}-wp{w_plane_idx}"), w_i8, k_pad, n_pad);
            let layer_seed = self.next_layer_seed(tag, w_plane_idx, &w_digest);
            let layer_id = ((tag & 0x0FFF_FFFF_FFFF_FFFF) << 4) | (w_plane_idx as u64 & 0xF);
            let (server, expected_mask) =
                StreamServerLayer::setup(&self.cfg.stream_params, &layer_seed, layer_id, &w_iw, max_rows)
                    .map_err(|e| format!("PackedFountainTrainBackend StreamServerLayer::setup failed: {e:?}"))?;
            let sketch_seed = self.next_sketch_seed();
            let sketch = DirectStreamSketch::build(
                &server.public,
                &w_iw,
                &SeedSource::FixedForBenchmark(&sketch_seed),
            )
            .map_err(|e| format!("PackedFountainTrainBackend DirectStreamSketch::build failed: {e:?}"))?;
            let n_a_blocks = k_pad.div_ceil(self.cfg.stream_params.n);
            let mut a_blocks_ntt = Vec::with_capacity(n_a_blocks);
            for blk in 0..n_a_blocks {
                let mut poly = expand_a_block(&layer_seed, &self.cfg.stream_params, layer_id, blk);
                self.ntt.fwd(&mut poly);
                a_blocks_ntt.push(poly);
            }
            let ksk_a_raw = expand_ksk_a(&layer_seed, &self.cfg.stream_params);
            let mut ksk_a_ntt = Vec::with_capacity(ksk_a_raw.len());
            for mut poly in ksk_a_raw {
                self.ntt.fwd(&mut poly);
                ksk_a_ntt.push(poly);
            }
            self.layer_cache.insert(
                key,
                CachedFountainLayer {
                    w_iw,
                    server,
                    expected_mask,
                    sketch,
                    a_blocks_ntt,
                    ksk_a_ntt,
                    max_rows,
                    fused_l1_cache: HashMap::new(),
                },
            );
        } else if let Some(entry) = self.layer_cache.get(&key) {
            if entry.sketch.is_retired() {
                let sketch_seed = self.next_sketch_seed();
                let entry_mut = self.layer_cache.get_mut(&key).unwrap();
                entry_mut.sketch = DirectStreamSketch::build(
                    &entry_mut.server.public,
                    &entry_mut.w_iw,
                    &SeedSource::FixedForBenchmark(&sketch_seed),
                )
                .map_err(|e| format!("PackedFountainTrainBackend DirectStreamSketch refresh failed: {e:?}"))?;
            }
        }
        Ok(key)
    }

    /// Grief-free `M61` Rotating-King opening via `PssContext::rotating_king_open_grief_free`
    /// (`DRG-SCRAPE-FS-v1` Fiat-Shamir dual-RS check + Berlekamp-Welch Byzantine liar recovery & exact blame).
    fn grief_free_king_open_m61(&mut self, shares: &[u64], deg: usize) -> Result<Vec<u64>, String> {
        let n_h = self.ctx_m61.n;
        assert_eq!(shares.len(), n_h);
        let batch_idx = self.king_seq;
        self.king_seq = self.king_seq.wrapping_add(1);

        // Build arrival order omitting configured straggler/dropout holders (rotated per opening).
        let n_drop = self.cfg.shamir_dropouts;
        let drop_start = (batch_idx * 7) % n_h;
        let mut arrivals: Vec<(usize, u64)> = Vec::with_capacity(n_h - n_drop);
        for offset in 0..n_h {
            let h = (drop_start + offset) % n_h;
            if offset < n_drop {
                continue;
            }
            arrivals.push((h, shares[h]));
        }

        // Inject configured Byzantine Shamir liars right inside the fastest-(deg + 1) arrivals so that
        // optimistic fastest-(deg + 1) interpolation would be poisoned unless SCRAPE + Berlekamp-Welch catches them!
        let k_liars = if self.inject_shamir_liars_next > 0 {
            std::mem::take(&mut self.inject_shamir_liars_next)
        } else if self.cfg.shamir_liars > 0
            && self.cfg.shamir_liar_stride > 0
            && (batch_idx % self.cfg.shamir_liar_stride == 0)
        {
            self.cfg.shamir_liars
        } else {
            0
        };

        let mut expected_liars: Vec<usize> = Vec::with_capacity(k_liars);
        if k_liars > 0 {
            let fast_window = deg + 1;
            let stride = (fast_window / k_liars.max(1)).max(1);
            for j in 0..k_liars {
                let pos = (j * stride) % fast_window;
                if !expected_liars.contains(&arrivals[pos].0) {
                    let delta = 1 + (self.verifier_rng.next_m61() % (M61 - 1));
                    arrivals[pos].1 = m61_add(arrivals[pos].1, delta);
                    expected_liars.push(arrivals[pos].0);
                }
            }
            expected_liars.sort_unstable();
        }

        let res = self
            .ctx_m61
            .rotating_king_open_grief_free(batch_idx, &arrivals, deg)
            .map_err(|e| format!("PackedFountainTrainBackend rotating_king_open_grief_free failed: {e}"))?;

        self.audit.king_openings_total += 1;
        if res.optimistic_hit {
            self.audit.king_optimistic_hits += 1;
            if !expected_liars.is_empty() {
                return Err(format!(
                    "DRG-SCRAPE-FS-v1 failed to detect {} injected Byzantine Shamir liars",
                    expected_liars.len()
                ));
            }
        } else {
            self.audit.bw_fallbacks += 1;
            for &blamed in &res.blamed_holders {
                if expected_liars.contains(&blamed) {
                    self.audit.shamir_liars_caught += 1;
                } else {
                    self.audit.shamir_honest_blamed += 1;
                }
            }
            self.audit.last_blamed_holders = res.blamed_holders;
        }
        Ok(res.slots)
    }

    /// Core unified execution engine for both fused Hadamard forward (`hadamard_block >= 2`) and
    /// un-rotated / backward transpose (`hadamard_block == 1`) public integer GEMMs over `M61` shares.
    fn eval_regime_b_gemm_m61(
        &mut self,
        tag: u64,
        x_sh: &[Sh],
        signs: Option<&[i8]>,
        hadamard_block: usize,
        w_int: &[i32],
        b: usize,
        k: usize,
        n: usize,
        ctx: &mut MpcCtx,
        pub_mag_bits: u32,
    ) -> Result<Vec<Sh>, String> {
        if x_sh.len() != b * k || w_int.len() != k * n {
            return Err("PackedFountainTrainBackend shape mismatch".into());
        }
        if b == 0 || k == 0 || n == 0 {
            return Err("PackedFountainTrainBackend empty shape".into());
        }
        let l = self.ctx_m61.l;
        let n_h = self.ctx_m61.n;
        let deg_d = self.ctx_m61.d;
        let deg_high = self.ctx_m61.deg_high();
        let n_rlwe = self.cfg.stream_params.n;

        // 1. Align dimensions to packed slot size `l` (and `hadamard_block` when fused Hadamard is active).
        let k_align = l.max(hadamard_block);
        let k_pad = k.next_multiple_of(k_align);
        let n_pad = n.next_multiple_of(l);
        let blocks_k = k_pad / l;
        let blocks_out = n_pad / l;

        let signs_pad: Vec<i8> = match signs {
            Some(s) => {
                assert_eq!(s.len(), k);
                let mut v = vec![1i8; k_pad];
                v[..k].copy_from_slice(s);
                v
            }
            None => vec![1i8; k_pad],
        };
        let gain_one = vec![1u64; k_pad];

        // 2. Decompose `w_int` into signed `i8` weight planes (1 plane for all |w| <= 127; balanced base-128 otherwise).
        let w_planes = decompose_weight_planes_i8(w_int, k, n, k_pad, n_pad);
        if w_planes.is_empty() {
            self.stats.calls += 1;
            self.stats.total_rows += b as u64;
            return Ok(vec![Sh::default(); b * n]);
        }
        let num_w_planes = w_planes.len();

        // 3. Pad input `M61` shares `x_sh` (b x k -> b x k_pad) with secret-shared zeros.
        let mut x_pad_sh = vec![Sh::default(); b * k_pad];
        for r in 0..b {
            x_pad_sh[r * k_pad..r * k_pad + k].copy_from_slice(&x_sh[r * k..(r + 1) * k]);
        }

        let mut out_sh = vec![Sh::default(); b * n];
        let mut last_num_x_planes = 1usize;
        let mut last_k_msg = 0u32;
        let mut last_delta = 0u64;
        let mut used_multi_plane = num_w_planes > 1;
        let mut any_fused_hadamard = false;

        let shift59 = 1u64 << 59;
        let m61_mod_q = M61 % Q_STREAM;
        let shift59_mod_q = shift59 % Q_STREAM;
        let cbd_eta = self.cfg.stream_params.cbd_eta();
        let query_cbd_eta = query_contributor_eta(cbd_eta, self.ctx_q.t + 1);

        for (w_plane_idx, (w_scale, w_i8)) in w_planes.into_iter().enumerate() {
            // 4. Retrieve or build cached frozen-weight StreamServerLayer + DirectStreamSketch + NTT A/ksk_a.
            let cache_key = self.ensure_cached_layer(tag, w_plane_idx, k_pad, n_pad, w_i8, b)?;

            let (noise_bound_u128, eff_col_l1_fused, eff_col_l1_plain) = {
                let entry = self.layer_cache.get_mut(&cache_key).unwrap();
                let nb = entry.server.public.noise_bound as u128;
                let l1_f = *entry
                    .fused_l1_cache
                    .entry((n, hadamard_block))
                    .or_insert_with(|| effective_col_l1_max_fused(&entry.w_iw, n, hadamard_block));
                let l1_p = (entry.w_iw.col_l1_max as u128).max(1);
                (nb, l1_f, l1_p)
            };

            // 5. Select largest Proth-aligned `BfvWrapLiftParams::proth_58b(k_msg)` with exact noise + smudge margin.
            let mut chosen_bfv: Option<BfvWrapLiftParams> = None;
            for k_cand in (6..=STREAM_PROTH_MAX_DELTA_BITS).rev() {
                let cand = BfvWrapLiftParams::proth_58b(k_cand);
                if cand.max_noise_margin() > noise_bound_u128.saturating_mul(2).saturating_add(16) {
                    chosen_bfv = Some(cand);
                    break;
                }
            }
            let bfv = chosen_bfv.ok_or_else(|| {
                format!(
                    "PackedFountainTrainBackend: StreamServerLayer noise_bound={noise_bound_u128} exceeds all Proth 58-bit BFV margins"
                )
            })?;
            let slack = bfv.max_noise_margin() - noise_bound_u128;
            let smudge_bound = (slack / 2)
                .min(noise_bound_u128.saturating_mul(8))
                .max(1)
                .min(slack.saturating_sub(1)) as i64;
            debug_assert!(noise_bound_u128 + (smudge_bound as u128) < bfv.max_noise_margin());

            let msg_cap = (1u128 << (bfv.k_msg - 2)) - 1;
            let (active_had_blk, active_signs, active_eff_l1, active_x_base_sh, active_pub_mag_bits) =
                if hadamard_block > 1 && (msg_cap / eff_col_l1_fused) >= 2 {
                    any_fused_hadamard = true;
                    (
                        hadamard_block,
                        signs_pad.clone(),
                        eff_col_l1_fused,
                        x_pad_sh.clone(),
                        pub_mag_bits,
                    )
                } else if hadamard_block > 1 {
                    // Extreme width fallback: apply 0-round local FWHT so eff_col_l1 drops by sqrt(H_block).
                    let mut xr = x_pad_sh.clone();
                    for r in 0..b {
                        signed_fwht_sh(&mut xr[r * k_pad..r * k_pad + k], signs.unwrap(), hadamard_block, true);
                    }
                    let (frot, _) = hadamard_frot_and_adj(hadamard_block);
                    (1usize, vec![1i8; k_pad], eff_col_l1_plain, xr, pub_mag_bits + frot)
                } else {
                    (1usize, vec![1i8; k_pad], eff_col_l1_plain, x_pad_sh.clone(), pub_mag_bits)
                };

            let plane_x_max = msg_cap / active_eff_l1.max(1);
            if plane_x_max < 2 {
                return Err(format!(
                    "PackedFountainTrainBackend: effective column L1 {active_eff_l1} exceeds BFV msg_cap {msg_cap} (k_msg={})",
                    bfv.k_msg
                ));
            }
            // Balanced-radix digit width: |digit| <= 2^(plane_bits - 1) <= plane_x_max.
            let plane_bits = (128 - plane_x_max.leading_zeros()).clamp(2, 24);
            debug_assert!((1u128 << (plane_bits - 1)) <= plane_x_max);
            let eff_mag_bits = active_pub_mag_bits.saturating_add(2);
            let num_x_planes = ((eff_mag_bits + 1).div_ceil(plane_bits) as usize).max(1);
            if num_x_planes > 8 {
                return Err(format!(
                    "PackedFountainTrainBackend: required {num_x_planes} balanced-radix x-planes exceeds limit 8"
                ));
            }
            if num_x_planes > 1 {
                used_multi_plane = true;
            }
            last_num_x_planes = num_x_planes;
            last_k_msg = bfv.k_msg;
            last_delta = bfv.delta as u64;

            let delta_bfv = bfv.delta as u64;
            let shift_bstar = mul_qstream(delta_bfv, 1u64 << (bfv.k_msg - 2));
            let base_pub_m61 = to_m61(1i128 << plane_bits);

            // 6. Oblivious batched balanced-radix slicing in M61 (pub_shift == 0, ZERO open_raw!).
            let mut x_rem = active_x_base_sh;
            for x_plane_idx in 0..num_x_planes {
                let x_plane_sh: Vec<Sh> = if x_plane_idx + 1 == num_x_planes {
                    x_rem.clone()
                } else {
                    let hi = ctx.trunc_slice(&x_rem, plane_bits);
                    let digits: Vec<Sh> = x_rem
                        .iter()
                        .zip(&hi)
                        .map(|(&rem, &h)| MpcCtx::sub(rem, MpcCtx::mul_pub(h, base_pub_m61)))
                        .collect();
                    x_rem = hi;
                    digits
                };

                // 7. Masked Share Conversion `[x_plane]` (MpcCtx (t, N) Shamir, M61) -> packed `[[x_plane]]_{M61, d}`:
                //    the offline dealer supplies `[m]` in the MpcCtx committee together with the packed double sharing
                //    `([[m]]_d, [[m]]_{2d})` (degrees verified by `DRG-SCRAPE-FS-v1` `MuQuotientScrape`); the MpcCtx
                //    holders robustly open ONLY `z = x + m` for the whole tensor in ONE batch, then
                //    `[[x]]_d = encode(z) - [[m]]_d` (0 cleartext opens of x).
                let total_in_blocks = b * blocks_k;
                let (mask_m_sh, dealer_d, dealer_2d) = ctx.deal_pss_input_masks(&self.ctx_m61, total_in_blocks);
                let mu_checker = MuQuotientScrape::from_dealer_batch(&self.ctx_m61, &dealer_d, &dealer_2d);
                self.audit.mu_quotient_scrape_checks += 1;
                for i in 0..dealer_d.len() {
                    if !mu_checker.verify_dealer(&dealer_d[i], &dealer_2d[i]) {
                        self.audit.mu_quotient_malicious_dealers_rejected += 1;
                        return Err(format!("MuQuotientScrape rejected corrupted mask dealer block #{i}"));
                    }
                }
                let masked_x: Vec<Sh> =
                    x_plane_sh.iter().zip(&mask_m_sh).map(|(&x, &m)| MpcCtx::add(x, m)).collect();
                let z_all = ctx.open_masked_batch(OpenKind::Conversion, &masked_x);

                let mut sh_x_m61 = vec![vec![vec![0u64; n_h]; blocks_k]; b];
                for r in 0..b {
                    for blk in 0..blocks_k {
                        let flat_blk = r * blocks_k + blk;
                        let off = r * k_pad + blk * l;
                        let z_evals = self.ctx_m61.encode_public(&z_all[off..off + l]);
                        let d_m = &dealer_d[flat_blk];
                        for i in 0..n_h {
                            sh_x_m61[r][blk][i] = m61_sub(z_evals[i], d_m[i]);
                        }
                    }
                }
                self.audit.masked_input_conversions += total_in_blocks as u64;

                // 8. Exact Mersenne `C_msb` Conversion `[[x_plane]]_{M61, d}` -> `[[x_plane]]_{Q_STREAM, <=2d}`
                //    via grief-free Rotating-King (`DRG-SCRAPE-FS-v1` + Berlekamp-Welch liar recovery!).
                let mut sh_x_q = vec![vec![vec![0u64; n_h]; blocks_k]; b];
                for r in 0..b {
                    for blk in 0..blocks_k {
                        let r_vec: Vec<u64> = (0..l).map(|_| self.offline_rng.next_m61()).collect();
                        let r_q: Vec<u64> = r_vec.iter().map(|&v| v % Q_STREAM).collect();
                        let r_msb: Vec<u64> = r_vec.iter().map(|&v| (v >> 60) & 1).collect();
                        let sh_r_m61 = self.ctx_m61.share_d(&r_vec, &mut self.offline_rng);
                        let sh_r_q = self.ctx_q.share_d(&r_q, &mut self.offline_rng);
                        let sh_rmsb_q = self.ctx_q.share_d(&r_msb, &mut self.offline_rng);

                        let masked_m61: Vec<u64> = (0..n_h)
                            .map(|i| m61_add(m61_add(sh_x_m61[r][blk][i], shift59), sh_r_m61[i]))
                            .collect();
                        let c_slots = self.grief_free_king_open_m61(&masked_m61, deg_d)?;
                        let cq_slots: Vec<u64> = c_slots.iter().map(|&c| c % Q_STREAM).collect();
                        let cbm_slots: Vec<u64> = c_slots.iter().map(|&c| 1 - ((c >> 60) & 1)).collect();
                        let cq_evals = self.ctx_q.encode_public(&cq_slots);
                        let cbm_evals = self.ctx_q.encode_public(&cbm_slots);
                        for i in 0..n_h {
                            let wrap_q = mul_qstream(cbm_evals[i], sh_rmsb_q[i]);
                            let lifted_q = add_qstream(
                                sub_qstream(cq_evals[i], sh_r_q[i]),
                                mul_qstream(m61_mod_q, wrap_q),
                            );
                            sh_x_q[r][blk][i] = sub_qstream(lifted_q, shift59_mod_q);
                        }
                    }
                }

                // 9. Per-row fresh ephemeral `RegimeBSessionMaterial` + `KskUpload` + Holder-Side Fused
                //    Algebraic Packed Query (`build_fused_packed_query`, mandatory `[[0]]_{2d}` blinding!).
                let (a_blocks_ntt, ksk_a_ntt, layer_id) = {
                    let entry = self.layer_cache.get(&cache_key).unwrap();
                    (
                        entry.a_blocks_ntt.clone(),
                        entry.ksk_a_ntt.clone(),
                        entry.server.public.layer,
                    )
                };
                let mut sessions = Vec::with_capacity(b);
                let mut uploads = Vec::with_capacity(b);
                let mut b_in_centered = Vec::with_capacity(b * k_pad);
                for r in 0..b {
                    let (sess, ksk_upload) = RegimeBSessionMaterial::setup_for_stream_layer(
                        self.ctx_q.clone(),
                        self.ctx_m61.clone(),
                        self.ntt.clone(),
                        k_pad,
                        active_had_blk,
                        active_signs.clone(),
                        gain_one.clone(),
                        a_blocks_ntt.clone(),
                        &ksk_a_ntt,
                        self.cfg.stream_params.z_bits,
                        cbd_eta,
                        &mut self.offline_rng,
                    );
                    let pre_q = sess.preprocess_fused_query(query_cbd_eta, &mut self.offline_rng);
                    let holder_msgs = sess.build_fused_packed_query(&sh_x_q[r], delta_bfv, &pre_q);
                    let b_in_mod_q = sess.gpu_unpack_fused_query(&holder_msgs);
                    for &val in &b_in_mod_q {
                        b_in_centered.push(mod_to_signed(val, Q_STREAM));
                    }
                    sessions.push(sess);
                    uploads.push(ksk_upload);
                }
                self.audit.fused_queries_built += b as u64;
                self.audit.zero_2d_blinding_enforced = true;
                self.stats.ksk_count += b as u64;

                // 10. Real 58-bit `Q_STREAM` RLWE/NTT Worker Evaluation (`StreamServerLayer::respond`) +
                //     Mandatory Pre-Decrypt Verification (`DirectStreamSketch` + `(a1, a2)` mask digest,
                //     STRICTLY BEFORE any read of RLWE secret shares `holder_u`!).
                let query = StreamQuery {
                    layer: layer_id,
                    rows: b,
                    k: k_pad,
                    b: b_in_centered,
                };
                let fault = std::mem::take(&mut self.inject_worker_fault);
                let (resp, mask, n_rlwe_blocks) = {
                    let entry = self.layer_cache.get(&cache_key).unwrap();
                    let (mut resp, _rec, mut mask) = entry
                        .server
                        .respond(&entry.w_iw, &query, &uploads)
                        .ok_or_else(|| "PackedFountainTrainBackend: StreamServerLayer::respond returned None".to_string())?;
                    match fault {
                        WorkerFaultInjection::None => {}
                        WorkerFaultInjection::TamperBStar { idx, delta } => {
                            if idx < resp.b_star.len() {
                                resp.b_star[idx] = add_qstream(resp.b_star[idx], delta % Q_STREAM);
                            }
                        }
                        WorkerFaultInjection::TamperMaskA1 { block, coeff, delta } => {
                            if block < mask.a1.len() && coeff < mask.a1[block].len() {
                                mask.a1[block][coeff] = add_qstream(mask.a1[block][coeff], delta % Q_STREAM);
                            }
                        }
                    }

                    // Pre-decrypt integrity gate #1: canonical shapes & residues
                    if resp.rows != b
                        || resp.n_cols != n_pad
                        || resp.b_star.len() != b * n_pad
                        || resp.b_star.iter().any(|&v| v >= Q_STREAM)
                    {
                        self.stats.stream_tamper_rejected += 1;
                        return Err("PackedFountainTrainBackend: malformed worker StreamResponse shape/residue".into());
                    }
                    // Pre-decrypt integrity gate #2: certified public masks (A1, A2)
                    if mask.a1 != entry.expected_mask.a1 || mask.a2 != entry.expected_mask.a2 {
                        self.stats.stream_tamper_rejected += 1;
                        return Err(
                            "PackedFountainTrainBackend: pre-decrypt check rejected tampered public RLWE masks (A1, A2)"
                                .into(),
                        );
                    }
                    // Pre-decrypt integrity gate #3: 2-probe F_{Q_STREAM} DirectStreamSketch (2^-116 soundness!)
                    for r in 0..b {
                        if !entry.sketch.verify_row(
                            &entry.server.public,
                            &query.b[r * k_pad..(r + 1) * k_pad],
                            &resp.b_star[r * n_pad..(r + 1) * n_pad],
                            &uploads[r],
                        ) {
                            self.stats.stream_tamper_rejected += 1;
                            return Err(format!(
                                "PackedFountainTrainBackend: pre-decrypt DirectStreamSketch rejected corrupted worker response on row {r}"
                            ));
                        }
                    }
                    (resp, mask, entry.server.public.blocks())
                };
                self.audit.rlwe_responses_verified += b as u64;

                // 11. GPU-Prepacked `B*_b(alpha_i)` + Packed BFV Decryption & MSB Wrap-Lift (`Q_STREAM -> M61`)!
                //     ONLY reached strictly after ALL pre-decrypt verification gates passed!
                self.stats.stream_sk_reads += (b * n_rlwe_blocks) as u64;
                let total_scale_i128 = w_scale
                    .checked_mul(1i128 << ((x_plane_idx as u32) * plane_bits))
                    .ok_or("PackedFountainTrainBackend plane scale overflow")?;
                let total_scale_m61 = m61_from_i128(total_scale_i128);

                for r in 0..b {
                    let sess = &sessions[r];
                    for jb in 0..n_rlwe_blocks {
                        let blk_start = (jb * n_rlwe) / l;
                        let blk_end = ((jb + 1) * n_rlwe / l).min(blocks_out);
                        if blk_start >= blk_end {
                            continue;
                        }
                        let n_sub = blk_end - blk_start;
                        let mut b_star_packed_blocks = Vec::with_capacity(n_sub);
                        let mut pre_dec_blocks = Vec::with_capacity(n_sub);
                        for blk in blk_start..blk_end {
                            let col_off = r * n_pad + blk * l;
                            let b_shifted: Vec<u64> = (0..l)
                                .map(|s| add_qstream(resp.b_star[col_off + s], shift_bstar))
                                .collect();
                            b_star_packed_blocks.push(sess.gpu_prepack_b_star_block(&b_shifted));
                            pre_dec_blocks.push(sess.preprocess_packed_decrypt(bfv, smudge_bound, &mut self.offline_rng));
                        }
                        let sh_y_high_blocks = sess.packed_decrypt_rlwe_block_to_m61(
                            &b_star_packed_blocks,
                            &mask.a1[jb],
                            &mask.a2[jb],
                            &pre_dec_blocks,
                        );
                        self.audit.bfv_wrap_lifts_executed += n_sub as u64;

                        // 12. Trap-2B-Safe Masked Conversion `HighDegreeShare (M61, deg d+l-1)` -> `[y]` in the MpcCtx
                        //     (t, N) committee: the dealer supplies a `Degree2dZeroMask` `[[u]]_{deg_high}` per block with
                        //     `[u]` in the MpcCtx committee; only `y + u` is opened (Rotating-King, Berlekamp-Welch).
                        let (u_sh_all, u_masks) = ctx.deal_pss_output_masks(&self.ctx_m61, sh_y_high_blocks.len(), deg_high)?;
                        if u_masks.len() != sh_y_high_blocks.len() {
                            return Err("PackedFountainTrainBackend: output mask count mismatch".into());
                        }
                        for (sb, sh_y_high) in sh_y_high_blocks.into_iter().enumerate() {
                            let blk = blk_start + sb;
                            let typed_mask = &u_masks[sb];
                            if typed_mask.shares().len() != n_h {
                                return Err("PackedFountainTrainBackend: output mask share count mismatch".into());
                            }
                            let masked_y: Vec<u64> = (0..n_h)
                                .map(|i| m61_add(sh_y_high.shares()[i], typed_mask.shares()[i]))
                                .collect();
                            let v_slots = self.grief_free_king_open_m61(&masked_y, deg_high)?;
                            self.audit.masked_output_conversions += 1;

                            for s in 0..l {
                                let col = blk * l + s;
                                if col >= n {
                                    break;
                                }
                                let u_sh = u_sh_all[sb * l + s];
                                let y_plane_sh = MpcCtx::sub(MpcCtx::pub_const(v_slots[s]), u_sh);
                                let term = if total_scale_i128 == 1 {
                                    y_plane_sh
                                } else {
                                    MpcCtx::mul_pub(y_plane_sh, total_scale_m61)
                                };
                                out_sh[r * n + col] = MpcCtx::add(out_sh[r * n + col], term);
                            }
                        }
                    }
                }
            }
        }

        if used_multi_plane {
            self.audit.multi_plane_calls += 1;
        }
        if any_fused_hadamard {
            self.audit.fused_hadamard_fwd_calls += 1;
        }
        self.audit.last_num_x_planes = last_num_x_planes;
        self.audit.last_num_w_planes = num_w_planes;
        self.audit.last_k_msg = last_k_msg;
        self.audit.last_delta = last_delta;
        self.stats.calls += 1;
        self.stats.total_rows += b as u64;
        Ok(out_sh)
    }
}

impl PublicGemmTrainBackend for PackedFountainTrainBackend {
    fn name(&self) -> &'static str {
        "PackedFountainTrainBackend(PSS-M61+RegimeB-Q_STREAM-58b)"
    }

    fn public_gemm_m61(
        &mut self,
        tag: u64,
        x_sh: &[Sh],
        w_int: &[i32],
        b: usize,
        k: usize,
        n: usize,
        ctx: &mut MpcCtx,
        _frac: u32,
        pub_mag_bits: u32,
    ) -> Result<Vec<Sh>, String> {
        self.eval_regime_b_gemm_m61(tag, x_sh, None, 1, w_int, b, k, n, ctx, pub_mag_bits)
    }

    fn public_hadamard_fwd_gemm_m61(
        &mut self,
        tag: u64,
        x_sh: &[Sh],
        signs: &[i8],
        hadamard_block: usize,
        w_int: &[i32],
        b: usize,
        k: usize,
        n: usize,
        ctx: &mut MpcCtx,
        _frac: u32,
        pub_mag_bits_unrotated: u32,
    ) -> Result<Vec<Sh>, String> {
        self.eval_regime_b_gemm_m61(
            tag,
            x_sh,
            Some(signs),
            hadamard_block,
            w_int,
            b,
            k,
            n,
            ctx,
            pub_mag_bits_unrotated,
        )
    }

    fn stats(&self) -> &PublicBackendStats {
        &self.stats
    }
}
