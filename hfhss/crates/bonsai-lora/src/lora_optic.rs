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

use crate::m61::{quant_m61, DetRng, MaskedMatrix, MpcCtx, Sh3};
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
    pub dx: Vec<Sh3>,
    pub da: Vec<Sh3>,
    pub db: Vec<Sh3>,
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
    pub a_master: Vec<Sh3>,
    /// `B` master shares at fixed-point `2^frac_master` (`r x n`).
    pub b_master: Vec<Sh3>,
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
        let sh = self.frac_master - frac_act;
        let a_act: Vec<Sh3> = ctx.trunc_slice(&self.a_master, sh);
        let b_act: Vec<Sh3> = ctx.trunc_slice(&self.b_master, sh);
        let a = ctx.mask_matrix(&a_act, self.k, self.r);
        let b = ctx.mask_matrix(&b_act, self.r, self.n);
        // Opening A and B happens in parallel in 1 online matrix-masking round.
        ctx.stats.rounds = ctx.stats.rounds.saturating_sub(1);
        ctx.stats.mask_matrix_rounds = ctx.stats.mask_matrix_rounds.saturating_sub(1);
        let a_t = a.transpose();
        let b_t = b.transpose();
        MaskedAdapterPair {
            k: self.k,
            r: self.r,
            n: self.n,
            scale: self.scale,
            a,
            a_t,
            b,
            b_t,
            fwd_uses: 0,
            bwd_uses: 0,
        }
    }

    /// Forward leg of the LoRA monoidal optic using an ALREADY-MASKED activation `x_masked` (`b_tok x k`)
    /// and step-cached [`MaskedAdapterPair`].
    ///
    /// Reuses `x_masked` (shared across sibling projections and saved in [`LoraForwardResidual`]) and masks
    /// the tiny bottleneck `u` (`b_tok x r`) ONCE for both forward `u B` and backward `dB = u^T g`.
    pub fn optic_fwd(
        masks: &mut MaskedAdapterPair,
        x_masked: &MaskedMatrix,
        ctx: &mut MpcCtx,
        frac_act: u32,
    ) -> (Vec<Sh3>, LoraForwardResidual) {
        assert_eq!(x_masked.cols, masks.k);
        let b_tok = x_masked.rows;
        let u = ctx.matmul_masked(x_masked, &masks.a, frac_act);
        let u_masked = ctx.mask_matrix(&u, b_tok, masks.r);
        let mut y = ctx.matmul_masked(&u_masked, &masks.b, frac_act);
        if (masks.scale - 1.0).abs() > 1e-12 {
            let sq = quant_m61(masks.scale, frac_act);
            let scaled: Vec<Sh3> = y.iter().map(|&v| MpcCtx::mul_pub(v, sq)).collect();
            y = ctx.trunc_slice(&scaled, frac_act);
        }
        masks.fwd_uses += 1;
        (y, LoraForwardResidual { x_masked: x_masked.clone(), u_masked })
    }

    /// Reverse leg (`VJP`) of the LoRA monoidal optic in **2 online rounds**:
    /// - Round 1: open `g_sc = scale * dy` once -> compute `dB = u^T g_sc` AND `du = g_sc B^T` in parallel;
    /// - Round 2: open `du` once -> compute `dA = x^T du` AND `dx = du A^T` in parallel.
    pub fn optic_vjp(
        masks: &mut MaskedAdapterPair,
        res: &LoraForwardResidual,
        dy: &[Sh3],
        ctx: &mut MpcCtx,
        frac_act: u32,
    ) -> LoraVjpOutput {
        let b_tok = res.x_masked.rows;
        assert_eq!(dy.len(), b_tok * masks.n);

        // Local 0-round LoRA alpha scaling on cotangent if scale != 1.0.
        let g_sc: Vec<Sh3> = if (masks.scale - 1.0).abs() > 1e-12 {
            let sq = quant_m61(masks.scale, frac_act);
            ctx.trunc_slice(&dy.iter().map(|&v| MpcCtx::mul_pub(v, sq)).collect::<Vec<Sh3>>(), frac_act)
        } else {
            dy.to_vec()
        };

        // Round 1: mask g_sc ONCE -> compute dB = u^T g_sc and du = g_sc B^T in parallel!
        let r0 = ctx.stats.mask_matrix_rounds;
        let g_masked = ctx.mask_matrix(&g_sc, b_tok, masks.n);
        let u_t = res.u_masked.transpose();
        let db = ctx.matmul_masked(&u_t, &g_masked, frac_act);
        let du = ctx.matmul_masked(&g_masked, &masks.b_t, frac_act);

        // Round 2: mask du ONCE -> compute dA = x^T du and dx = du A^T in parallel!
        let du_masked = ctx.mask_matrix(&du, b_tok, masks.r);
        let x_t = res.x_masked.transpose();
        let da = ctx.matmul_masked(&x_t, &du_masked, frac_act);
        let dx = ctx.matmul_masked(&du_masked, &masks.a_t, frac_act);
        let online_rounds = ctx.stats.mask_matrix_rounds - r0;
        debug_assert_eq!(online_rounds, 2, "LoRA optic VJP must take exactly 2 matrix-masking rounds");
        masks.bwd_uses += 1;

        LoraVjpOutput { dx, da, db, online_rounds }
    }
}

/// Accumulate `src` gradient shares into `dst` (local `0`-round `M61` addition across microbatches).
pub fn accum_grad_sh3(dst: &mut [Sh3], src: &[Sh3]) {
    assert_eq!(dst.len(), src.len());
    for (d, &s) in dst.iter_mut().zip(src) {
        *d = MpcCtx::add(*d, s);
    }
}

/// Accumulate `src` gradient floats into `dst` across microbatches (`f64` oracle).
pub fn accum_grad_f64(dst: &mut [f64], src: &[f64]) {
    assert_eq!(dst.len(), src.len());
    for (d, &s) in dst.iter_mut().zip(src) {
        *d += s;
    }
}
