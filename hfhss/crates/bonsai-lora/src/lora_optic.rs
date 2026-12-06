// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Shared-mask private rank-`r` LoRA bidirectional monoidal optic over `M61` shares (`p = 2^61 - 1`),
//! generalizing right-cached adapter evaluation into full `fwd` + `vjp` training with step-level mask
//! amortization across microbatches.
//!
//! ## Step-Level Mask Amortization
//! During a `4`-microbatch training step (`B_micro = 256`, `1,024` tokens total), private adapters
//! `(A_priv, B_priv)` stay constant across all `8` uses (`4` forward + `4` backward):
//! 1. Mask and open `(A_active, B_active)` **ONCE per step** via [`LoraAdapterM61::mask_for_step`];
//! 2. Mask activation `x` **ONCE** (shared across sibling projections `[qkv | z]`, `[gate | up]`,
//!    `[q | k | v]` and reused for both `u = x A` and `dA = x^T du`);
//! 3. Mask bottleneck `u` (`B x r`) **ONCE** (reused for both `y = u B` and `dB = u^T g`);
//! 4. Backward (`vjp`) takes only **2 online rounds** per projection:
//!    - Round 1: open `g` once (`B x N`), compute `dB = u^T g` and `du = g B^T` in parallel;
//!    - Round 2: open `du` once (`B x r`), compute `dA = x^T du` and `dx = du A^T` in parallel.

use crate::m61::{quant_m61, DetRng, MaskedMatrix, MpcCtx, Sh};
use bonsai_model::{BonsaiConfig, LayerKind, ProjKind};
use serde::{Deserialize, Serialize};

/// Which Bonsai 2.5 projections carry private rank-`r` LoRA adapters.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum LoraProfile {
    /// Slim Mixer (`qkv, out` on GDN + `q, v` on GQA): `26,476,544` params (`0.109%` of 27B trunk at `r = 16`).
    SlimMixer,
    /// Full Mixer (`qkv, z, out` on GDN + `q, k, v, o` on GQA): `39,583,744` params (`0.163%` of 27B trunk at `r = 16`).
    FullMixer,
    /// All Linear (`qkv, z, out, gate, up, down` on GDN + `q, k, v, o, gate, up, down` on GQA):
    /// `108,789,760` params (`0.447%` of 27B trunk at `r = 16`).
    AllLinear,
}

impl LoraProfile {
    /// Whether `(layer_kind, proj_kind)` has a trainable LoRA adapter under this profile.
    pub fn includes(self, layer_kind: LayerKind, proj: ProjKind) -> bool {
        match (self, layer_kind, proj) {
            // SlimMixer: qkv, out on GDN + q, v on GQA
            (Self::SlimMixer, LayerKind::Gdn, ProjKind::GdnQkv | ProjKind::GdnOut) => true,
            (Self::SlimMixer, LayerKind::FullAttention, ProjKind::AttnQ | ProjKind::AttnV) => true,
            // FullMixer: all mixer projections
            (Self::FullMixer, LayerKind::Gdn, ProjKind::GdnQkv | ProjKind::GdnZ | ProjKind::GdnOut) => true,
            (
                Self::FullMixer,
                LayerKind::FullAttention,
                ProjKind::AttnQ | ProjKind::AttnK | ProjKind::AttnV | ProjKind::AttnO,
            ) => true,
            // AllLinear: all mixer + MLP projections
            (
                Self::AllLinear,
                LayerKind::Gdn,
                ProjKind::GdnQkv
                | ProjKind::GdnZ
                | ProjKind::GdnOut
                | ProjKind::MlpGate
                | ProjKind::MlpUp
                | ProjKind::MlpDown,
            ) => true,
            (
                Self::AllLinear,
                LayerKind::FullAttention,
                ProjKind::AttnQ
                | ProjKind::AttnK
                | ProjKind::AttnV
                | ProjKind::AttnO
                | ProjKind::MlpGate
                | ProjKind::MlpUp
                | ProjKind::MlpDown,
            ) => true,
            _ => false,
        }
    }

    /// Exact trunk parameter count, rank-`r` LoRA parameter count, and per-party `M61` memory breakdown
    /// for any [`BonsaiConfig`] (`bonsai_27b()`, `bonsai_2b()`, `tiny_test()`).
    pub fn budget_for_config(self, cfg: &BonsaiConfig, rank: usize) -> LoraBudgetSummary {
        let d = cfg.hidden_size as u64;
        let i_dim = cfg.intermediate_size as u64;
        let qkv = cfg.qkv_dim() as u64;
        let val = cfg.val_dim() as u64;
        let nv = cfg.linear_num_value_heads as u64;
        let attn_q = cfg.attn_q_rows() as u64;
        let attn_kv = cfg.attn_kv_dim() as u64;
        let attn_o = cfg.attn_o_dim() as u64;
        let r = rank as u64;

        let mut trunk_params = 0u64;
        let mut lora_params = 0u64;
        let mut adapter_count = 0usize;

        for layer in 0..cfg.num_layers {
            let kind = cfg.layer_kind(layer);
            match kind {
                LayerKind::Gdn => {
                    trunk_params += d * qkv + d * val + 2 * d * nv + val * d + 3 * d * i_dim;
                    for (pk, k_in, n_out) in [
                        (ProjKind::GdnQkv, d, qkv),
                        (ProjKind::GdnZ, d, val),
                        (ProjKind::GdnOut, val, d),
                        (ProjKind::MlpGate, d, i_dim),
                        (ProjKind::MlpUp, d, i_dim),
                        (ProjKind::MlpDown, i_dim, d),
                    ] {
                        if self.includes(kind, pk) {
                            lora_params += (k_in + n_out) * r;
                            adapter_count += 1;
                        }
                    }
                }
                LayerKind::FullAttention => {
                    trunk_params += d * attn_q + 2 * d * attn_kv + attn_o * d + 3 * d * i_dim;
                    for (pk, k_in, n_out) in [
                        (ProjKind::AttnQ, d, attn_q),
                        (ProjKind::AttnK, d, attn_kv),
                        (ProjKind::AttnV, d, attn_kv),
                        (ProjKind::AttnO, attn_o, d),
                        (ProjKind::MlpGate, d, i_dim),
                        (ProjKind::MlpUp, d, i_dim),
                        (ProjKind::MlpDown, i_dim, d),
                    ] {
                        if self.includes(kind, pk) {
                            lora_params += (k_in + n_out) * r;
                            adapter_count += 1;
                        }
                    }
                }
            }
        }

        let lora_fraction = lora_params as f64 / (trunk_params.max(1) as f64);
        let weight_bytes_m61 = lora_params * 8;
        let adamw_state_bytes_m61 = lora_params * 24; // w_master (F=30 in same 8B word) + m + v
        let sgd_state_bytes_m61 = lora_params * 16; // w_master + m
        LoraBudgetSummary {
            model_name: cfg.name.clone(),
            profile: self,
            rank,
            num_gdn_layers: cfg.num_gdn_layers(),
            num_gqa_layers: cfg.num_full_attention_layers(),
            adapter_count,
            trunk_params,
            lora_params,
            lora_fraction,
            weight_bytes_m61,
            adamw_state_bytes_m61,
            sgd_state_bytes_m61,
            step_mask_open_bytes_total: weight_bytes_m61,
        }
    }
}

/// Exact parameter & per-holder `M61` memory summary for a `(BonsaiConfig, LoraProfile, rank)` choice.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct LoraBudgetSummary {
    pub model_name: String,
    pub profile: LoraProfile,
    pub rank: usize,
    pub num_gdn_layers: usize,
    pub num_gqa_layers: usize,
    pub adapter_count: usize,
    pub trunk_params: u64,
    pub lora_params: u64,
    pub lora_fraction: f64,
    /// `8 B` per param in `M61` (holds `F_master = 30` with `0 B` extra Error-Feedback RAM).
    pub weight_bytes_m61: u64,
    pub adamw_state_bytes_m61: u64,
    pub sgd_state_bytes_m61: u64,
    /// Total bytes opened across a multi-microbatch step to mask `(A, B)` ONCE.
    pub step_mask_open_bytes_total: u64,
}

// ---------------------------------------------------------------------------------------------------------
// f64 Oracle LoRA Adapter
// ---------------------------------------------------------------------------------------------------------

/// Cleartext `f64` reference rank-`r` LoRA adapter: `y = scale * (x A) B` with `B_0 = 0` initialization.
#[derive(Clone, Debug)]
pub struct LoraAdapterF64 {
    pub k: usize,
    pub r: usize,
    pub n: usize,
    pub scale: f64,
    /// `A` (`k x r`, row-major).
    pub a: Vec<f64>,
    /// `B` (`r x n`, row-major).
    pub b: Vec<f64>,
}

impl LoraAdapterF64 {
    /// Standard LoRA initialization: `A ~ N(0, 1 / sqrt(k))`, `B = 0`.
    pub fn init(k: usize, r: usize, n: usize, scale: f64, rng: &mut DetRng) -> Self {
        let std_a = 1.0 / (k as f64).sqrt();
        let a = (0..k * r).map(|_| rng.normal_f64() * std_a).collect();
        let b = vec![0.0; r * n];
        Self { k, r, n, scale, a, b }
    }

    /// Forward `u = x A` (`b_tok x r`), `y = scale * u B` (`b_tok x n`).
    pub fn fwd(&self, x: &[f64], b_tok: usize) -> (Vec<f64>, Vec<f64>) {
        assert_eq!(x.len(), b_tok * self.k);
        let mut u = vec![0.0; b_tok * self.r];
        for t in 0..b_tok {
            for j in 0..self.r {
                let mut acc = 0.0;
                for c in 0..self.k {
                    acc += x[t * self.k + c] * self.a[c * self.r + j];
                }
                u[t * self.r + j] = acc;
            }
        }
        let mut y = vec![0.0; b_tok * self.n];
        for t in 0..b_tok {
            for j in 0..self.n {
                let mut acc = 0.0;
                for p in 0..self.r {
                    acc += u[t * self.r + p] * self.b[p * self.n + j];
                }
                y[t * self.n + j] = acc * self.scale;
            }
        }
        (u, y)
    }

    /// Exact reverse-mode VJP returning `(dx, da, db)`.
    pub fn vjp(&self, x: &[f64], u: &[f64], dy: &[f64], b_tok: usize) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
        assert_eq!(x.len(), b_tok * self.k);
        assert_eq!(u.len(), b_tok * self.r);
        assert_eq!(dy.len(), b_tok * self.n);
        let mut db = vec![0.0; self.r * self.n];
        let mut du = vec![0.0; b_tok * self.r];
        for t in 0..b_tok {
            for p in 0..self.r {
                let utp = u[t * self.r + p] * self.scale;
                let mut acc_du = 0.0;
                for j in 0..self.n {
                    let g = dy[t * self.n + j];
                    db[p * self.n + j] += utp * g;
                    acc_du += g * self.b[p * self.n + j] * self.scale;
                }
                du[t * self.r + p] = acc_du;
            }
        }
        let mut da = vec![0.0; self.k * self.r];
        let mut dx = vec![0.0; b_tok * self.k];
        for t in 0..b_tok {
            for c in 0..self.k {
                let xtc = x[t * self.k + c];
                let mut acc_dx = 0.0;
                for p in 0..self.r {
                    let d = du[t * self.r + p];
                    da[c * self.r + p] += xtc * d;
                    acc_dx += d * self.a[c * self.r + p];
                }
                dx[t * self.k + c] = acc_dx;
            }
        }
        (dx, da, db)
    }
}

// ---------------------------------------------------------------------------------------------------------
// Shared-Mask Private Rank-r LoRA Monoidal Optic in M61 Shares
// ---------------------------------------------------------------------------------------------------------

/// Step-amortized masked views of `(A_active, B_active)` and their zero-round local transposes `(A^T, B^T)`.
///
/// Built **once per multi-microbatch step** (`4` microbatches = `8` uses: `4` fwd + `4` bwd).
#[derive(Clone, Debug)]
pub struct MaskedAdapterPair {
    pub k: usize,
    pub r: usize,
    pub n: usize,
    pub scale: f64,
    pub a: MaskedMatrix,
    pub a_t: MaskedMatrix,
    pub b: MaskedMatrix,
    pub b_t: MaskedMatrix,
    pub fwd_uses: usize,
    pub bwd_uses: usize,
}

/// Forward residual object `M = (x_masked, u_masked)` of the LoRA monoidal optic `fwd: X -> Y (x) M`.
#[derive(Clone, Debug)]
pub struct LoraForwardResidual {
    pub x_masked: MaskedMatrix,
    pub u_masked: MaskedMatrix,
}

/// Reverse-mode VJP outputs `(dx, da, db)` of the LoRA monoidal optic `rev: M (x) Y' -> X' (x) (A', B')`.
#[derive(Clone, Debug)]
pub struct LoraVjpOutput {
    pub dx: Vec<Sh>,
    pub da: Vec<Sh>,
    pub db: Vec<Sh>,
    /// Number of online MPC rounds spent in LoRA backward (always `2`).
    pub online_rounds: u64,
}

/// Private rank-`r` LoRA adapter in `M61` shares with `F_master = 30` master precision inside the exact same
/// 8-byte `M61` share (`0 B` extra Error-Feedback RAM).
#[derive(Clone, Debug)]
pub struct LoraAdapterM61 {
    pub k: usize,
    pub r: usize,
    pub n: usize,
    pub scale: f64,
    /// `A` master shares at fixed-point `2^frac_master` (`k x r`).
    pub a_master: Vec<Sh>,
    /// `B` master shares at fixed-point `2^frac_master` (`r x n`).
    pub b_master: Vec<Sh>,
    pub frac_master: u32,
}

impl LoraAdapterM61 {
    /// Share an [`LoraAdapterF64`] into `M61` master weights at `2^frac_master`.
    pub fn from_f64(src: &LoraAdapterF64, ctx: &mut MpcCtx, frac_master: u32) -> Self {
        let a_master = src.a.iter().map(|&v| ctx.share_f64(v, frac_master)).collect();
        let b_master = src.b.iter().map(|&v| ctx.share_f64(v, frac_master)).collect();
        Self { k: src.k, r: src.r, n: src.n, scale: src.scale, a_master, b_master, frac_master }
    }

    /// Reconstruct `(A, B)` as `f64` for diagnostics / parity tests.
    pub fn open_to_f64(&self, ctx: &MpcCtx) -> LoraAdapterF64 {
        let a = self.a_master.iter().map(|&s| ctx.open_f64(s, self.frac_master)).collect();
        let b = self.b_master.iter().map(|&s| ctx.open_f64(s, self.frac_master)).collect();
        LoraAdapterF64 { k: self.k, r: self.r, n: self.n, scale: self.scale, a, b }
    }

    /// Truncate master weights `F_master -> F_act` and mask `(A_active, B_active)` **ONCE** for an entire
    /// multi-microbatch step (`4` microbatches => `8` uses from `1` mask opening!).
    pub fn mask_for_step(&self, ctx: &mut MpcCtx, frac_act: u32) -> MaskedAdapterPair {
        Self::mask_many_for_step(&[self], ctx, frac_act).pop().unwrap()
    }

    /// Truncate and mask ALL active adapters in ONE batched truncation + ONE `MatrixMask` opening round!
    pub fn mask_many_for_step(
        adapters: &[&LoraAdapterM61],
        ctx: &mut MpcCtx,
        frac_act: u32,
    ) -> Vec<MaskedAdapterPair> {
        if adapters.is_empty() {
            return Vec::new();
        }
        let total: usize = adapters.iter().map(|ad| ad.a_master.len() + ad.b_master.len()).sum();
        let mut all_master = Vec::with_capacity(total);
        let mut all_shifts = Vec::with_capacity(total);
        let mut any_shift = false;
        for ad in adapters {
            assert!(ad.frac_master >= frac_act);
            let sh = ad.frac_master - frac_act;
            any_shift |= sh > 0;
            all_master.extend_from_slice(&ad.a_master);
            all_master.extend_from_slice(&ad.b_master);
            all_shifts.extend(std::iter::repeat_n(sh, ad.a_master.len() + ad.b_master.len()));
        }
        let active_all = if any_shift {
            ctx.trunc_mixed_slice(&all_master, &all_shifts)
        } else {
            all_master
        };
        let mut specs = Vec::with_capacity(adapters.len() * 2);
        let mut off = 0usize;
        for ad in adapters {
            let la = ad.a_master.len();
            let lb = ad.b_master.len();
            specs.push((&active_all[off..off + la], ad.k, ad.r));
            off += la;
            specs.push((&active_all[off..off + lb], ad.r, ad.n));
            off += lb;
        }
        let mut masked = ctx.mask_matrices_batch(&specs).into_iter();
        adapters
            .iter()
            .map(|ad| {
                let a = masked.next().unwrap();
                let b = masked.next().unwrap();
                let a_t = a.transpose();
                let b_t = b.transpose();
                MaskedAdapterPair {
                    k: ad.k,
                    r: ad.r,
                    n: ad.n,
                    scale: ad.scale,
                    a,
                    a_t,
                    b,
                    b_t,
                    fwd_uses: 0,
                    bwd_uses: 0,
                }
            })
            .collect()
    }

    /// Forward leg of the LoRA monoidal optic using an ALREADY-MASKED activation `x_masked` (`b_tok x k`)
    /// and step-cached [`MaskedAdapterPair`].
    pub fn optic_fwd(
        masks: &mut MaskedAdapterPair,
        x_masked: &MaskedMatrix,
        ctx: &mut MpcCtx,
        frac_act: u32,
    ) -> (Vec<Sh>, LoraForwardResidual) {
        Self::optic_fwd_many(&mut [masks], x_masked, ctx, frac_act).pop().unwrap()
    }

    /// Batched forward leg for sibling adapters sharing ONE `x_masked` (`[qkv, z]`, `[q, k, v]`, `[gate, up]`):
    /// fuses all `u = x A` truncations, all `u` mask openings, all `y = u B` truncations, and all alpha scalings.
    pub fn optic_fwd_many(
        masks: &mut [&mut MaskedAdapterPair],
        x_masked: &MaskedMatrix,
        ctx: &mut MpcCtx,
        frac_act: u32,
    ) -> Vec<(Vec<Sh>, LoraForwardResidual)> {
        if masks.is_empty() {
            return Vec::new();
        }
        let b_tok = x_masked.rows;
        let mut u_raw_all = Vec::new();
        let mut u_lens = Vec::with_capacity(masks.len());
        for m in masks.iter() {
            assert_eq!(x_masked.cols, m.k);
            let u_raw = ctx.matmul_masked_raw(x_masked, &m.a);
            u_lens.push(u_raw.len());
            u_raw_all.extend_from_slice(&u_raw);
        }
        let u_all = ctx.trunc_slice(&u_raw_all, frac_act);
        drop(u_raw_all);

        let mut u_specs = Vec::with_capacity(masks.len());
        let mut off = 0usize;
        for (m, &ulen) in masks.iter().zip(&u_lens) {
            u_specs.push((&u_all[off..off + ulen], b_tok, m.r));
            off += ulen;
        }
        let u_masked_all = ctx.mask_matrices_batch(&u_specs);
        drop(u_all);

        let mut y_raw_all = Vec::new();
        let mut y_lens = Vec::with_capacity(masks.len());
        for (m, um) in masks.iter().zip(&u_masked_all) {
            let y_raw = ctx.matmul_masked_raw(um, &m.b);
            y_lens.push(y_raw.len());
            y_raw_all.extend_from_slice(&y_raw);
        }
        let y_all = ctx.trunc_slice(&y_raw_all, frac_act);
        drop(y_raw_all);

        let mut need_scale_vals = Vec::new();
        let mut scale_flags = Vec::with_capacity(masks.len());
        let mut off = 0usize;
        for (m, &ylen) in masks.iter().zip(&y_lens) {
            if (m.scale - 1.0).abs() > 1e-12 {
                let sq = quant_m61(m.scale, frac_act);
                need_scale_vals.extend(y_all[off..off + ylen].iter().map(|&v| MpcCtx::mul_pub(v, sq)));
                scale_flags.push(true);
            } else {
                scale_flags.push(false);
            }
            off += ylen;
        }
        let scaled_all = if need_scale_vals.is_empty() {
            Vec::new()
        } else {
            ctx.trunc_slice(&need_scale_vals, frac_act)
        };

        let mut out = Vec::with_capacity(masks.len());
        let mut yoff = 0usize;
        let mut soff = 0usize;
        for ((m, um), (&ylen, &sc)) in masks.iter_mut().zip(u_masked_all).zip(y_lens.iter().zip(&scale_flags)) {
            let y = if sc {
                let s = scaled_all[soff..soff + ylen].to_vec();
                soff += ylen;
                s
            } else {
                y_all[yoff..yoff + ylen].to_vec()
            };
            yoff += ylen;
            m.fwd_uses += 1;
            out.push((y, LoraForwardResidual { x_masked: x_masked.clone(), u_masked: um }));
        }
        out
    }

    /// Reverse leg (`VJP`) of the LoRA monoidal optic in **2 online rounds** with fused Round 1 `(dB, du)`
    /// and Round 2 `(dA, dx)` truncations:
    /// - Round 1: open `g_sc = scale * dy` once -> compute `dB = u^T g_sc` AND `du = g_sc B^T` in parallel;
    /// - Round 2: open `du` once -> compute `dA = x^T du` AND `dx = du A^T` in parallel.
    pub fn optic_vjp(
        masks: &mut MaskedAdapterPair,
        res: &LoraForwardResidual,
        dy: &[Sh],
        ctx: &mut MpcCtx,
        frac_act: u32,
    ) -> LoraVjpOutput {
        Self::optic_vjp_many(&mut [masks], &[res], &[dy], ctx, frac_act).pop().unwrap()
    }

    /// Batched reverse leg for sibling adapters sharing the same backward stage (`[gate, up]`, `[qkv, z]`,
    /// `[q, k, v]`): fuses all alpha scalings, Round 1 masks + `(dB, du)` truncations, and Round 2 masks +
    /// `(dA, dx)` truncations into ONE batched pass per stage (2 matrix-masking rounds total for all siblings).
    pub fn optic_vjp_many(
        masks: &mut [&mut MaskedAdapterPair],
        residuals: &[&LoraForwardResidual],
        dys: &[&[Sh]],
        ctx: &mut MpcCtx,
        frac_act: u32,
    ) -> Vec<LoraVjpOutput> {
        assert_eq!(masks.len(), residuals.len());
        assert_eq!(masks.len(), dys.len());
        if masks.is_empty() {
            return Vec::new();
        }
        let m_count = masks.len();

        let mut need_scale = Vec::new();
        let mut scaled_flags = Vec::with_capacity(m_count);
        for (i, m) in masks.iter().enumerate() {
            let b_tok = residuals[i].x_masked.rows;
            assert_eq!(dys[i].len(), b_tok * m.n);
            if (m.scale - 1.0).abs() > 1e-12 {
                let sq = quant_m61(m.scale, frac_act);
                need_scale.extend(dys[i].iter().map(|&v| MpcCtx::mul_pub(v, sq)));
                scaled_flags.push(true);
            } else {
                scaled_flags.push(false);
            }
        }
        let scaled_g = if need_scale.is_empty() {
            Vec::new()
        } else {
            ctx.trunc_slice(&need_scale, frac_act)
        };
        let mut g_slices: Vec<&[Sh]> = Vec::with_capacity(m_count);
        let mut soff = 0usize;
        for i in 0..m_count {
            if scaled_flags[i] {
                let len = dys[i].len();
                g_slices.push(&scaled_g[soff..soff + len]);
                soff += len;
            } else {
                g_slices.push(dys[i]);
            }
        }

        let r0 = ctx.stats.mask_matrix_rounds;
        let g_specs: Vec<(&[Sh], usize, usize)> = (0..m_count)
            .map(|i| (g_slices[i], residuals[i].x_masked.rows, masks[i].n))
            .collect();
        let g_masked = ctx.mask_matrices_batch(&g_specs);
        let mut r1_raw = Vec::new();
        let mut r1_lens = Vec::with_capacity(m_count);
        for i in 0..m_count {
            let u_t = residuals[i].u_masked.transpose();
            let db_raw = ctx.matmul_masked_raw(&u_t, &g_masked[i]);
            let du_raw = ctx.matmul_masked_raw(&g_masked[i], &masks[i].b_t);
            r1_lens.push((db_raw.len(), du_raw.len()));
            r1_raw.extend_from_slice(&db_raw);
            r1_raw.extend_from_slice(&du_raw);
        }
        drop(g_masked);
        let r1_t = ctx.trunc_slice(&r1_raw, frac_act);
        drop(r1_raw);

        let mut dbs = Vec::with_capacity(m_count);
        let mut du_specs = Vec::with_capacity(m_count);
        let mut off = 0usize;
        for (i, &(db_len, du_len)) in r1_lens.iter().enumerate() {
            dbs.push(r1_t[off..off + db_len].to_vec());
            off += db_len;
            du_specs.push((&r1_t[off..off + du_len], residuals[i].x_masked.rows, masks[i].r));
            off += du_len;
        }

        let du_masked = ctx.mask_matrices_batch(&du_specs);
        drop(r1_t);
        let mut r2_raw = Vec::new();
        let mut r2_lens = Vec::with_capacity(m_count);
        for i in 0..m_count {
            let x_t = residuals[i].x_masked.transpose();
            let da_raw = ctx.matmul_masked_raw(&x_t, &du_masked[i]);
            let dx_raw = ctx.matmul_masked_raw(&du_masked[i], &masks[i].a_t);
            r2_lens.push((da_raw.len(), dx_raw.len()));
            r2_raw.extend_from_slice(&da_raw);
            r2_raw.extend_from_slice(&dx_raw);
        }
        drop(du_masked);
        let r2_t = ctx.trunc_slice(&r2_raw, frac_act);
        drop(r2_raw);

        let online_rounds = ctx.stats.mask_matrix_rounds - r0;
        debug_assert_eq!(online_rounds, 2, "LoRA optic VJP must take exactly 2 matrix-masking rounds");

        let mut outs = Vec::with_capacity(m_count);
        let mut off = 0usize;
        for ((m, db), &(da_len, dx_len)) in masks.iter_mut().zip(dbs).zip(&r2_lens) {
            let da = r2_t[off..off + da_len].to_vec();
            off += da_len;
            let dx = r2_t[off..off + dx_len].to_vec();
            off += dx_len;
            m.bwd_uses += 1;
            outs.push(LoraVjpOutput { dx, da, db, online_rounds });
        }
        outs
    }
}

/// Accumulate `src` gradient shares into `dst` (local `0`-round `M61` addition across microbatches).
pub fn accum_grad_sh(dst: &mut [Sh], src: &[Sh]) {
    assert_eq!(dst.len(), src.len());
    for (d, s) in dst.iter_mut().zip(src) {
        d.add_assign(s);
    }
}

/// Accumulate `src` gradient floats into `dst` across microbatches (`f64` oracle).
pub fn accum_grad_f64(dst: &mut [f64], src: &[f64]) {
    assert_eq!(dst.len(), src.len());
    for (d, &s) in dst.iter_mut().zip(src) {
        *d += s;
    }
}
