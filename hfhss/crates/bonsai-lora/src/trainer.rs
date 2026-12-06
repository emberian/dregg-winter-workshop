// SPDX-License-Identifier: Apache-2.0 OR MIT
//! End-to-end hybrid Bonsai 2.5 (`GDN + GQA + SwiGLU + Conv1D + Norm`) confidential LoRA training engine
//! supporting:
//! - Both `f64` oracle and `M61` secret-shared forward + reverse-mode VJP across arbitrary [`BonsaiConfig`]s;
//! - Multi-microbatch steps masking LoRA adapters `(A_priv, B_priv)` **once per step**;
//! - Pluggable [`PublicGemmTrainBackend`] (`ClearRef`, `SprayedDroplet` `DRGBRTH1 M31`, `SingleKskMultiAStream` `Q_STREAM`);
//! - [`CheckpointStrategy`] (`FullCache`, Strategy `B2` `(x0, h1)`, Strategy `B1` `x0`-only) with [`RecomputeAudit`];
//! - [`LoraProfile`] (`SlimMixer`, `FullMixer`, `AllLinear`).

use crate::checkpoint::{CheckpointStrategy, RecomputeAudit};
use crate::gdn_wy_vjp::{
    gdn_gates_fwd_f64, gdn_gates_fwd_m61, gdn_recurrence_fwd_f64, gdn_recurrence_fwd_m61, gdn_recurrence_vjp_f64,
    gdn_recurrence_vjp_m61, GdnGeom, GdnRecurrentCacheF64, GdnRecurrentCacheM61,
};
use crate::lora_optic::{
    accum_grad_f64, accum_grad_sh, LoraAdapterF64, LoraAdapterM61, LoraForwardResidual, LoraProfile,
    MaskedAdapterPair,
};
use crate::m61::{quant_m61, DetRng, MpcCtx, PrecisionContract, Sh};
use crate::optim::{AdapterGradF64, AdapterGradM61};
use crate::public_bwd::{
    stacked_pair_bwd_m61, stacked_pair_fwd_m61, stacked_triple_bwd_m61, stacked_triple_fwd_m61, PublicDenseProj,
    PublicGemmTrainBackend, PublicTernaryProj,
};
use crate::vjp::{
    conv1d_silu_fwd_f64, conv1d_silu_fwd_m61, conv1d_silu_vjp_f64, conv1d_silu_vjp_m61, cross_entropy_fwd_bwd_f64,
    cross_entropy_fwd_bwd_m61, gated_rmsnorm_fwd_f64, gated_rmsnorm_fwd_m61, gated_rmsnorm_vjp_f64,
    gated_rmsnorm_vjp_m61, gqa_core_fwd_f64, gqa_core_fwd_m61, gqa_core_vjp_f64, gqa_core_vjp_m61,
    l2norm_heads_fwd_f64, l2norm_heads_fwd_m61, l2norm_heads_vjp_f64, l2norm_heads_vjp_m61, rmsnorm_fwd_f64,
    rmsnorm_fwd_m61, rmsnorm_vjp_f64, rmsnorm_vjp_m61, swiglu_fwd_f64, swiglu_fwd_m61, swiglu_vjp_f64,
    swiglu_vjp_m61, GqaCacheF64, GqaCacheM61, GqaGeom,
};
use bonsai_model::{BonsaiConfig, LayerKind, ProjKind};

// ---------------------------------------------------------------------------------------------------------
// Public Frozen Bonsai 2.5 Hybrid Base Model (GDN + GQA + SwiGLU)
// ---------------------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct MlpBase {
    pub ln_post: Vec<f64>,
    pub gate: PublicTernaryProj,
    pub up: PublicTernaryProj,
    pub down: PublicTernaryProj,
}

#[derive(Clone, Debug)]
pub struct GdnBaseLayer {
    pub ln_in: Vec<f64>,
    pub qkv: PublicTernaryProj,
    pub z: PublicTernaryProj,
    pub a_proj: PublicDenseProj,
    pub b_proj: PublicDenseProj,
    pub conv_w: Vec<f64>,
    pub a_log: Vec<f64>,
    pub dt_bias: Vec<f64>,
    pub norm_w: Vec<f64>,
    pub out: PublicTernaryProj,
    pub mlp: MlpBase,
}

#[derive(Clone, Debug)]
pub struct GqaBaseLayer {
    pub ln_in: Vec<f64>,
    pub q: PublicTernaryProj,
    pub k: PublicTernaryProj,
    pub v: PublicTernaryProj,
    pub q_norm_w: Vec<f64>,
    pub k_norm_w: Vec<f64>,
    pub o: PublicTernaryProj,
    pub mlp: MlpBase,
}

#[derive(Clone, Debug)]
pub enum BaseLayer {
    Gdn(GdnBaseLayer),
    Gqa(GqaBaseLayer),
}

/// Complete frozen public hybrid Bonsai 2.5 trunk (embeddings + hybrid GDN/GQA layers + final norm + LM head).
#[derive(Clone, Debug)]
pub struct BonsaiBaseTrunk {
    pub cfg: BonsaiConfig,
    pub layers: Vec<BaseLayer>,
    pub embed: Vec<f64>,
    pub final_norm: Vec<f64>,
    pub lm_head: PublicDenseProj,
}

impl BonsaiBaseTrunk {
    /// Construct a deterministic synthetic hybrid Bonsai trunk matching `cfg` (supporting `lq = 1` pure ternary
    /// or `lq = 12` 4-bit `g128` group scales, with shared Hadamard signs on `[qkv|z]`, `[q|k|v]`, and `[gate|up]`).
    pub fn random(cfg: BonsaiConfig, lq: u32, seed: u64) -> Self {
        cfg.validate().expect("valid BonsaiConfig");
        let mut rng = DetRng::new(seed);
        let d = cfg.hidden_size;
        let i_dim = cfg.intermediate_size;
        let hb = cfg.hadamard_block;
        let gs = cfg.group_size.min(d).min(i_dim).min(cfg.val_dim()).min(cfg.attn_o_dim());
        let scale_d = 0.25 / (d as f64).sqrt();
        let scale_i = 0.25 / (i_dim as f64).sqrt();
        let scale_v = 0.25 / (cfg.val_dim() as f64).sqrt();
        let scale_o = 0.25 / (cfg.attn_o_dim() as f64).sqrt();

        let mut layers = Vec::with_capacity(cfg.num_layers);
        for l in 0..cfg.num_layers {
            let tag_base = ((l as u64) + 1) * 16;
            let ln_in: Vec<f64> = (0..d).map(|_| 0.9 + 0.2 * rng.uniform_f64()).collect();
            let ln_post: Vec<f64> = (0..d).map(|_| 0.9 + 0.2 * rng.uniform_f64()).collect();
            let gate = PublicTernaryProj::random(tag_base + 5, i_dim, d, hb, gs, scale_d, lq, &mut rng);
            let mut up = PublicTernaryProj::random(tag_base + 6, i_dim, d, hb, gs, scale_d, lq, &mut rng);
            // Match Bonsai 2.5's shared Hadamard sign vector on [gate | up] for single stacked GEMM!
            up.signs = gate.signs.clone();
            let down = PublicTernaryProj::random(tag_base + 7, d, i_dim, hb, gs, scale_i, lq, &mut rng);
            let mlp = MlpBase { ln_post, gate, up, down };

            match cfg.layer_kind(l) {
                LayerKind::Gdn => {
                    let qkv_dim = cfg.qkv_dim();
                    let val_dim = cfg.val_dim();
                    let nv = cfg.linear_num_value_heads;
                    let hd = cfg.linear_head_dim;
                    let conv_k = cfg.linear_conv_kernel_dim;
                    let qkv = PublicTernaryProj::random(tag_base + 1, qkv_dim, d, hb, gs, scale_d, lq, &mut rng);
                    let mut z = PublicTernaryProj::random(tag_base + 2, val_dim, d, hb, gs, scale_d, lq, &mut rng);
                    z.signs = qkv.signs.clone();
                    let out = PublicTernaryProj::random(tag_base + 3, d, val_dim, hb, gs, scale_v, lq, &mut rng);
                    let a_proj = PublicDenseProj::random(nv, d, 0.2 / (d as f64).sqrt(), &mut rng);
                    let b_proj = PublicDenseProj::random(nv, d, 0.2 / (d as f64).sqrt(), &mut rng);
                    let mut conv_w = vec![0.0; qkv_dim * conv_k];
                    for ch in 0..qkv_dim {
                        for kw in 0..conv_k {
                            conv_w[ch * conv_k + kw] = if kw == conv_k - 1 { 0.6 } else { rng.normal_f64() * 0.15 };
                        }
                    }
                    let a_log: Vec<f64> = (0..nv).map(|_| -1.0 + 0.5 * rng.uniform_f64()).collect();
                    let dt_bias: Vec<f64> = (0..nv).map(|_| -0.5 + 0.5 * rng.uniform_f64()).collect();
                    let norm_w: Vec<f64> = (0..hd).map(|_| 0.9 + 0.2 * rng.uniform_f64()).collect();
                    layers.push(BaseLayer::Gdn(GdnBaseLayer {
                        ln_in,
                        qkv,
                        z,
                        a_proj,
                        b_proj,
                        conv_w,
                        a_log,
                        dt_bias,
                        norm_w,
                        out,
                        mlp,
                    }));
                }
                LayerKind::FullAttention => {
                    let q_rows = cfg.attn_q_rows();
                    let kv_dim = cfg.attn_kv_dim();
                    let o_dim = cfg.attn_o_dim();
                    let ahd = cfg.head_dim;
                    let q = PublicTernaryProj::random(tag_base + 1, q_rows, d, hb, gs, scale_d, lq, &mut rng);
                    let mut k = PublicTernaryProj::random(tag_base + 2, kv_dim, d, hb, gs, scale_d, lq, &mut rng);
                    let mut v = PublicTernaryProj::random(tag_base + 3, kv_dim, d, hb, gs, scale_d, lq, &mut rng);
                    k.signs = q.signs.clone();
                    v.signs = q.signs.clone();
                    let o = PublicTernaryProj::random(tag_base + 4, d, o_dim, hb, gs, scale_o, lq, &mut rng);
                    let q_norm_w: Vec<f64> = (0..ahd).map(|_| 0.9 + 0.2 * rng.uniform_f64()).collect();
                    let k_norm_w: Vec<f64> = (0..ahd).map(|_| 0.9 + 0.2 * rng.uniform_f64()).collect();
                    layers.push(BaseLayer::Gqa(GqaBaseLayer {
                        ln_in,
                        q,
                        k,
                        v,
                        q_norm_w,
                        k_norm_w,
                        o,
                        mlp,
                    }));
                }
            }
        }

        let embed: Vec<f64> = (0..cfg.vocab_size * d).map(|_| rng.normal_f64() * 0.4).collect();
        let final_norm: Vec<f64> = (0..d).map(|_| 0.9 + 0.2 * rng.uniform_f64()).collect();
        let lm_head = PublicDenseProj::random(cfg.vocab_size, d, 0.35 / (d as f64).sqrt(), &mut rng);
        Self { cfg, layers, embed, final_norm, lm_head }
    }

    pub fn lookup_embeddings_f64(&self, tokens: &[usize]) -> Vec<f64> {
        let d = self.cfg.hidden_size;
        let mut x = vec![0.0; tokens.len() * d];
        for (t, &tok) in tokens.iter().enumerate() {
            x[t * d..(t + 1) * d].copy_from_slice(&self.embed[tok * d..(tok + 1) * d]);
        }
        x
    }
}

// ---------------------------------------------------------------------------------------------------------
// Per-Layer Private LoRA Collections (Respecting LoraProfile: SlimMixer / FullMixer / AllLinear)
// ---------------------------------------------------------------------------------------------------------

/// Per-layer private LoRA adapters in `f64` (only active slots for the chosen [`LoraProfile`] are `Some`).
#[derive(Clone, Debug)]
pub struct LayerLoraF64 {
    pub layer_kind: LayerKind,
    // GDN mixer slots
    pub gdn_qkv: Option<LoraAdapterF64>,
    pub gdn_z: Option<LoraAdapterF64>,
    pub gdn_out: Option<LoraAdapterF64>,
    // GQA mixer slots
    pub attn_q: Option<LoraAdapterF64>,
    pub attn_k: Option<LoraAdapterF64>,
    pub attn_v: Option<LoraAdapterF64>,
    pub attn_o: Option<LoraAdapterF64>,
    // Shared MLP slots
    pub mlp_gate: Option<LoraAdapterF64>,
    pub mlp_up: Option<LoraAdapterF64>,
    pub mlp_down: Option<LoraAdapterF64>,
}

impl LayerLoraF64 {
    pub fn init_for_layer(
        cfg: &BonsaiConfig,
        layer_kind: LayerKind,
        profile: LoraProfile,
        rank: usize,
        scale: f64,
        rng: &mut DetRng,
    ) -> Self {
        let d = cfg.hidden_size;
        let i_dim = cfg.intermediate_size;
        let mut mk = |pk: ProjKind, k: usize, n: usize| -> Option<LoraAdapterF64> {
            if profile.includes(layer_kind, pk) {
                Some(LoraAdapterF64::init(k, rank, n, scale, rng))
            } else {
                None
            }
        };
        Self {
            layer_kind,
            gdn_qkv: mk(ProjKind::GdnQkv, d, cfg.qkv_dim()),
            gdn_z: mk(ProjKind::GdnZ, d, cfg.val_dim()),
            gdn_out: mk(ProjKind::GdnOut, cfg.val_dim(), d),
            attn_q: mk(ProjKind::AttnQ, d, cfg.attn_q_rows()),
            attn_k: mk(ProjKind::AttnK, d, cfg.attn_kv_dim()),
            attn_v: mk(ProjKind::AttnV, d, cfg.attn_kv_dim()),
            attn_o: mk(ProjKind::AttnO, cfg.attn_o_dim(), d),
            mlp_gate: mk(ProjKind::MlpGate, d, i_dim),
            mlp_up: mk(ProjKind::MlpUp, d, i_dim),
            mlp_down: mk(ProjKind::MlpDown, i_dim, d),
        }
    }

    /// Borrow all active adapters in canonical deterministic order.
    pub fn active_refs(&self) -> Vec<&LoraAdapterF64> {
        let mut out = Vec::new();
        for opt in [
            &self.gdn_qkv,
            &self.gdn_z,
            &self.gdn_out,
            &self.attn_q,
            &self.attn_k,
            &self.attn_v,
            &self.attn_o,
            &self.mlp_gate,
            &self.mlp_up,
            &self.mlp_down,
        ] {
            if let Some(ad) = opt {
                out.push(ad);
            }
        }
        out
    }

    /// Mutably borrow all active adapters in the same canonical order as [`Self::active_refs`].
    pub fn active_muts(&mut self) -> Vec<&mut LoraAdapterF64> {
        let mut out = Vec::new();
        for opt in [
            &mut self.gdn_qkv,
            &mut self.gdn_z,
            &mut self.gdn_out,
            &mut self.attn_q,
            &mut self.attn_k,
            &mut self.attn_v,
            &mut self.attn_o,
            &mut self.mlp_gate,
            &mut self.mlp_up,
            &mut self.mlp_down,
        ] {
            if let Some(ad) = opt {
                out.push(ad);
            }
        }
        out
    }
}

/// Per-layer private LoRA adapters in `M61` master shares (`F_master = 30`).
#[derive(Clone, Debug)]
pub struct LayerLoraM61 {
    pub layer_kind: LayerKind,
    pub gdn_qkv: Option<LoraAdapterM61>,
    pub gdn_z: Option<LoraAdapterM61>,
    pub gdn_out: Option<LoraAdapterM61>,
    pub attn_q: Option<LoraAdapterM61>,
    pub attn_k: Option<LoraAdapterM61>,
    pub attn_v: Option<LoraAdapterM61>,
    pub attn_o: Option<LoraAdapterM61>,
    pub mlp_gate: Option<LoraAdapterM61>,
    pub mlp_up: Option<LoraAdapterM61>,
    pub mlp_down: Option<LoraAdapterM61>,
}

impl LayerLoraM61 {
    pub fn from_f64(src: &LayerLoraF64, ctx: &mut MpcCtx, frac_master: u32) -> Self {
        let mut conv = |opt: &Option<LoraAdapterF64>| opt.as_ref().map(|a| LoraAdapterM61::from_f64(a, ctx, frac_master));
        Self {
            layer_kind: src.layer_kind,
            gdn_qkv: conv(&src.gdn_qkv),
            gdn_z: conv(&src.gdn_z),
            gdn_out: conv(&src.gdn_out),
            attn_q: conv(&src.attn_q),
            attn_k: conv(&src.attn_k),
            attn_v: conv(&src.attn_v),
            attn_o: conv(&src.attn_o),
            mlp_gate: conv(&src.mlp_gate),
            mlp_up: conv(&src.mlp_up),
            mlp_down: conv(&src.mlp_down),
        }
    }

    pub fn active_refs(&self) -> Vec<&LoraAdapterM61> {
        let mut out = Vec::new();
        for opt in [
            &self.gdn_qkv,
            &self.gdn_z,
            &self.gdn_out,
            &self.attn_q,
            &self.attn_k,
            &self.attn_v,
            &self.attn_o,
            &self.mlp_gate,
            &self.mlp_up,
            &self.mlp_down,
        ] {
            if let Some(ad) = opt {
                out.push(ad);
            }
        }
        out
    }

    pub fn active_muts(&mut self) -> Vec<&mut LoraAdapterM61> {
        let mut out = Vec::new();
        for opt in [
            &mut self.gdn_qkv,
            &mut self.gdn_z,
            &mut self.gdn_out,
            &mut self.attn_q,
            &mut self.attn_k,
            &mut self.attn_v,
            &mut self.attn_o,
            &mut self.mlp_gate,
            &mut self.mlp_up,
            &mut self.mlp_down,
        ] {
            if let Some(ad) = opt {
                out.push(ad);
            }
        }
        out
    }

    /// Mask all active adapters of this layer in ONE batched truncation + ONE `MatrixMask` opening!
    pub fn mask_for_step(&self, ctx: &mut MpcCtx, frac_act: u32) -> StepLayerMasks {
        Self::mask_all_layers_for_step(std::slice::from_ref(self), ctx, frac_act).pop().unwrap()
    }

    /// Mask ALL active adapters across ALL layers in ONE batched truncation + ONE `MatrixMask` opening!
    pub fn mask_all_layers_for_step(layers: &[Self], ctx: &mut MpcCtx, frac_act: u32) -> Vec<StepLayerMasks> {
        let mut all_refs: Vec<&LoraAdapterM61> = Vec::new();
        for l in layers {
            for opt in [
                &l.gdn_qkv, &l.gdn_z, &l.gdn_out,
                &l.attn_q, &l.attn_k, &l.attn_v, &l.attn_o,
                &l.mlp_gate, &l.mlp_up, &l.mlp_down,
            ] {
                if let Some(ad) = opt {
                    all_refs.push(ad);
                }
            }
        }
        let mut masked = LoraAdapterM61::mask_many_for_step(&all_refs, ctx, frac_act).into_iter();
        layers
            .iter()
            .map(|l| {
                let mut take = |opt: &Option<LoraAdapterM61>| opt.as_ref().map(|_| masked.next().unwrap());
                StepLayerMasks {
                    gdn_qkv: take(&l.gdn_qkv),
                    gdn_z: take(&l.gdn_z),
                    gdn_out: take(&l.gdn_out),
                    attn_q: take(&l.attn_q),
                    attn_k: take(&l.attn_k),
                    attn_v: take(&l.attn_v),
                    attn_o: take(&l.attn_o),
                    mlp_gate: take(&l.mlp_gate),
                    mlp_up: take(&l.mlp_up),
                    mlp_down: take(&l.mlp_down),
                }
            })
            .collect()
    }
}

/// Step-amortized adapter masks for one layer (created ONCE per multi-microbatch step).
#[derive(Clone, Debug)]
pub struct StepLayerMasks {
    pub gdn_qkv: Option<MaskedAdapterPair>,
    pub gdn_z: Option<MaskedAdapterPair>,
    pub gdn_out: Option<MaskedAdapterPair>,
    pub attn_q: Option<MaskedAdapterPair>,
    pub attn_k: Option<MaskedAdapterPair>,
    pub attn_v: Option<MaskedAdapterPair>,
    pub attn_o: Option<MaskedAdapterPair>,
    pub mlp_gate: Option<MaskedAdapterPair>,
    pub mlp_up: Option<MaskedAdapterPair>,
    pub mlp_down: Option<MaskedAdapterPair>,
}

impl StepLayerMasks {
    pub fn active_refs(&self) -> Vec<&MaskedAdapterPair> {
        let mut out = Vec::new();
        for opt in [
            &self.gdn_qkv,
            &self.gdn_z,
            &self.gdn_out,
            &self.attn_q,
            &self.attn_k,
            &self.attn_v,
            &self.attn_o,
            &self.mlp_gate,
            &self.mlp_up,
            &self.mlp_down,
        ] {
            if let Some(ad) = opt {
                out.push(ad);
            }
        }
        out
    }
}

/// Per-layer gradients in `f64` matching active adapter slots.
#[derive(Clone, Debug)]
pub struct LayerGradsF64 {
    pub gdn_qkv: Option<AdapterGradF64>,
    pub gdn_z: Option<AdapterGradF64>,
    pub gdn_out: Option<AdapterGradF64>,
    pub attn_q: Option<AdapterGradF64>,
    pub attn_k: Option<AdapterGradF64>,
    pub attn_v: Option<AdapterGradF64>,
    pub attn_o: Option<AdapterGradF64>,
    pub mlp_gate: Option<AdapterGradF64>,
    pub mlp_up: Option<AdapterGradF64>,
    pub mlp_down: Option<AdapterGradF64>,
}

impl LayerGradsF64 {
    pub fn zeros_like(l: &LayerLoraF64) -> Self {
        let z = |opt: &Option<LoraAdapterF64>| opt.as_ref().map(|a| AdapterGradF64::zeros(a.k, a.r, a.n));
        Self {
            gdn_qkv: z(&l.gdn_qkv),
            gdn_z: z(&l.gdn_z),
            gdn_out: z(&l.gdn_out),
            attn_q: z(&l.attn_q),
            attn_k: z(&l.attn_k),
            attn_v: z(&l.attn_v),
            attn_o: z(&l.attn_o),
            mlp_gate: z(&l.mlp_gate),
            mlp_up: z(&l.mlp_up),
            mlp_down: z(&l.mlp_down),
        }
    }

    pub fn accum(&mut self, other: &Self) {
        let acc = |dst: &mut Option<AdapterGradF64>, src: &Option<AdapterGradF64>| {
            if let (Some(d), Some(s)) = (dst, src) {
                accum_grad_f64(&mut d.da, &s.da);
                accum_grad_f64(&mut d.db, &s.db);
            }
        };
        acc(&mut self.gdn_qkv, &other.gdn_qkv);
        acc(&mut self.gdn_z, &other.gdn_z);
        acc(&mut self.gdn_out, &other.gdn_out);
        acc(&mut self.attn_q, &other.attn_q);
        acc(&mut self.attn_k, &other.attn_k);
        acc(&mut self.attn_v, &other.attn_v);
        acc(&mut self.attn_o, &other.attn_o);
        acc(&mut self.mlp_gate, &other.mlp_gate);
        acc(&mut self.mlp_up, &other.mlp_up);
        acc(&mut self.mlp_down, &other.mlp_down);
    }

    pub fn active_refs(&self) -> Vec<&AdapterGradF64> {
        let mut out = Vec::new();
        for opt in [
            &self.gdn_qkv,
            &self.gdn_z,
            &self.gdn_out,
            &self.attn_q,
            &self.attn_k,
            &self.attn_v,
            &self.attn_o,
            &self.mlp_gate,
            &self.mlp_up,
            &self.mlp_down,
        ] {
            if let Some(g) = opt {
                out.push(g);
            }
        }
        out
    }
}

/// Per-layer gradients in `M61` shares matching active adapter slots.
#[derive(Clone, Debug)]
pub struct LayerGradsM61 {
    pub gdn_qkv: Option<AdapterGradM61>,
    pub gdn_z: Option<AdapterGradM61>,
    pub gdn_out: Option<AdapterGradM61>,
    pub attn_q: Option<AdapterGradM61>,
    pub attn_k: Option<AdapterGradM61>,
    pub attn_v: Option<AdapterGradM61>,
    pub attn_o: Option<AdapterGradM61>,
    pub mlp_gate: Option<AdapterGradM61>,
    pub mlp_up: Option<AdapterGradM61>,
    pub mlp_down: Option<AdapterGradM61>,
}

impl LayerGradsM61 {
    pub fn zeros_like(l: &LayerLoraM61, ctx: &mut MpcCtx) -> Self {
        let mut z = |opt: &Option<LoraAdapterM61>| opt.as_ref().map(|a| AdapterGradM61::zeros(a.k, a.r, a.n, ctx));
        Self {
            gdn_qkv: z(&l.gdn_qkv),
            gdn_z: z(&l.gdn_z),
            gdn_out: z(&l.gdn_out),
            attn_q: z(&l.attn_q),
            attn_k: z(&l.attn_k),
            attn_v: z(&l.attn_v),
            attn_o: z(&l.attn_o),
            mlp_gate: z(&l.mlp_gate),
            mlp_up: z(&l.mlp_up),
            mlp_down: z(&l.mlp_down),
        }
    }

    pub fn accum(&mut self, other: &Self) {
        let acc = |dst: &mut Option<AdapterGradM61>, src: &Option<AdapterGradM61>| {
            if let (Some(d), Some(s)) = (dst, src) {
                accum_grad_sh(&mut d.da, &s.da);
                accum_grad_sh(&mut d.db, &s.db);
            }
        };
        acc(&mut self.gdn_qkv, &other.gdn_qkv);
        acc(&mut self.gdn_z, &other.gdn_z);
        acc(&mut self.gdn_out, &other.gdn_out);
        acc(&mut self.attn_q, &other.attn_q);
        acc(&mut self.attn_k, &other.attn_k);
        acc(&mut self.attn_v, &other.attn_v);
        acc(&mut self.attn_o, &other.attn_o);
        acc(&mut self.mlp_gate, &other.mlp_gate);
        acc(&mut self.mlp_up, &other.mlp_up);
        acc(&mut self.mlp_down, &other.mlp_down);
    }

    pub fn active_refs(&self) -> Vec<&AdapterGradM61> {
        let mut out = Vec::new();
        for opt in [
            &self.gdn_qkv,
            &self.gdn_z,
            &self.gdn_out,
            &self.attn_q,
            &self.attn_k,
            &self.attn_v,
            &self.attn_o,
            &self.mlp_gate,
            &self.mlp_up,
            &self.mlp_down,
        ] {
            if let Some(g) = opt {
                out.push(g);
            }
        }
        out
    }
}

// ---------------------------------------------------------------------------------------------------------
// f64 Oracle Forward + Backward Engine (GDN + GQA + SwiGLU)
// ---------------------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct MlpCacheF64 {
    h1: Vec<f64>,
    xn2: Vec<f64>,
    inv2: Vec<f64>,
    u_gate: Option<Vec<f64>>,
    u_up: Option<Vec<f64>>,
    g_val: Vec<f64>,
    u_val: Vec<f64>,
    g_sig: Vec<f64>,
    act: Vec<f64>,
    u_down: Option<Vec<f64>>,
}

#[derive(Clone, Debug)]
enum MixerCacheF64 {
    Gdn {
        x0: Vec<f64>,
        xn1: Vec<f64>,
        inv1: Vec<f64>,
        u_qkv: Option<Vec<f64>>,
        u_z: Option<Vec<f64>>,
        z_val: Vec<f64>,
        conv_pre: Vec<f64>,
        conv_sig: Vec<f64>,
        q_raw: Vec<f64>,
        k_raw: Vec<f64>,
        v_raw: Vec<f64>,
        q_inv: Vec<f64>,
        k_inv: Vec<f64>,
        q: Vec<f64>,
        k: Vec<f64>,
        gdn_cache: GdnRecurrentCacheF64,
        core: Vec<f64>,
        core_inv: Vec<f64>,
        z_sig: Vec<f64>,
        gated: Vec<f64>,
        u_out: Option<Vec<f64>>,
    },
    Gqa {
        x0: Vec<f64>,
        xn1: Vec<f64>,
        inv1: Vec<f64>,
        u_q: Option<Vec<f64>>,
        u_k: Option<Vec<f64>>,
        u_v: Option<Vec<f64>>,
        gqa_cache: GqaCacheF64,
        attn_out: Vec<f64>,
        u_o: Option<Vec<f64>>,
    },
}

#[derive(Clone, Debug)]
struct LayerCacheF64 {
    mixer: MixerCacheF64,
    mlp: MlpCacheF64,
}

fn add_vec_f64(a: &[f64], b: &[f64]) -> Vec<f64> {
    a.iter().zip(b).map(|(&x, &y)| x + y).collect()
}

fn layer_fwd_f64(
    cfg: &BonsaiConfig,
    base: &BaseLayer,
    lora: &LayerLoraF64,
    x0: &[f64],
    batch_seqs: usize,
    seq_len: usize,
    chunk_w: usize,
) -> (Vec<f64>, LayerCacheF64) {
    let b_tok = batch_seqs * seq_len;
    let d = cfg.hidden_size;
    let eps = cfg.rms_norm_eps;

    let (h1, mixer_cache, mlp_base) = match base {
        BaseLayer::Gdn(gdn) => {
            let (xn1, inv1) = rmsnorm_fwd_f64(x0, &gdn.ln_in, b_tok, d, eps);
            let mut qkv_pre = gdn.qkv.fwd_f64(&xn1, b_tok);
            let u_qkv = lora.gdn_qkv.as_ref().map(|ad| {
                let (u, y) = ad.fwd(&xn1, b_tok);
                qkv_pre = add_vec_f64(&qkv_pre, &y);
                u
            });
            let mut z_val = gdn.z.fwd_f64(&xn1, b_tok);
            let u_z = lora.gdn_z.as_ref().map(|ad| {
                let (u, y) = ad.fwd(&xn1, b_tok);
                z_val = add_vec_f64(&z_val, &y);
                u
            });
            let a_raw = gdn.a_proj.fwd_f64(&xn1, b_tok);
            let b_raw = gdn.b_proj.fwd_f64(&xn1, b_tok);
            let (conv_act, conv_pre, conv_sig) = conv1d_silu_fwd_f64(
                &qkv_pre,
                &gdn.conv_w,
                batch_seqs,
                seq_len,
                cfg.qkv_dim(),
                cfg.linear_conv_kernel_dim,
            );
            let (key_dim, val_dim, qkv_dim) = (cfg.key_dim(), cfg.val_dim(), cfg.qkv_dim());
            let mut q_raw = vec![0.0; b_tok * key_dim];
            let mut k_raw = vec![0.0; b_tok * key_dim];
            let mut v_raw = vec![0.0; b_tok * val_dim];
            for r in 0..b_tok {
                q_raw[r * key_dim..(r + 1) * key_dim].copy_from_slice(&conv_act[r * qkv_dim..r * qkv_dim + key_dim]);
                k_raw[r * key_dim..(r + 1) * key_dim]
                    .copy_from_slice(&conv_act[r * qkv_dim + key_dim..r * qkv_dim + 2 * key_dim]);
                v_raw[r * val_dim..(r + 1) * val_dim]
                    .copy_from_slice(&conv_act[r * qkv_dim + 2 * key_dim..(r + 1) * qkv_dim]);
            }
            let hd = cfg.linear_head_dim;
            let (q, q_inv) = l2norm_heads_fwd_f64(&q_raw, b_tok, cfg.linear_num_key_heads, hd, 1.0 / (hd as f64).sqrt(), eps);
            let (k, k_inv) = l2norm_heads_fwd_f64(&k_raw, b_tok, cfg.linear_num_key_heads, hd, 1.0, eps);
            let (beta, alpha, sig_a) = gdn_gates_fwd_f64(&a_raw, &b_raw, &gdn.a_log, &gdn.dt_bias, b_tok, cfg.linear_num_value_heads);
            let geom = GdnGeom {
                batch_seqs,
                seq_len,
                nk: cfg.linear_num_key_heads,
                nv: cfg.linear_num_value_heads,
                hd,
                chunk_w,
            };
            let (core, gdn_cache) = gdn_recurrence_fwd_f64(&q, &k, &v_raw, &beta, &alpha, &sig_a, geom);
            let (gated, core_inv, z_sig) =
                gated_rmsnorm_fwd_f64(&core, &z_val, &gdn.norm_w, b_tok, cfg.linear_num_value_heads, hd, eps);
            let mut out_y = gdn.out.fwd_f64(&gated, b_tok);
            let u_out = lora.gdn_out.as_ref().map(|ad| {
                let (u, y) = ad.fwd(&gated, b_tok);
                out_y = add_vec_f64(&out_y, &y);
                u
            });
            let h1 = add_vec_f64(x0, &out_y);
            let mc = MixerCacheF64::Gdn {
                x0: x0.to_vec(),
                xn1,
                inv1,
                u_qkv,
                u_z,
                z_val,
                conv_pre,
                conv_sig,
                q_raw,
                k_raw,
                v_raw,
                q_inv,
                k_inv,
                q,
                k,
                gdn_cache,
                core,
                core_inv,
                z_sig,
                gated,
                u_out,
            };
            (h1, mc, &gdn.mlp)
        }
        BaseLayer::Gqa(gqa) => {
            let (xn1, inv1) = rmsnorm_fwd_f64(x0, &gqa.ln_in, b_tok, d, eps);
            let mut q_pre = gqa.q.fwd_f64(&xn1, b_tok);
            let u_q = lora.attn_q.as_ref().map(|ad| {
                let (u, y) = ad.fwd(&xn1, b_tok);
                q_pre = add_vec_f64(&q_pre, &y);
                u
            });
            let mut k_pre = gqa.k.fwd_f64(&xn1, b_tok);
            let u_k = lora.attn_k.as_ref().map(|ad| {
                let (u, y) = ad.fwd(&xn1, b_tok);
                k_pre = add_vec_f64(&k_pre, &y);
                u
            });
            let mut v_pre = gqa.v.fwd_f64(&xn1, b_tok);
            let u_v = lora.attn_v.as_ref().map(|ad| {
                let (u, y) = ad.fwd(&xn1, b_tok);
                v_pre = add_vec_f64(&v_pre, &y);
                u
            });
            let geom = GqaGeom {
                batch_seqs,
                seq_len,
                num_heads: cfg.num_attention_heads,
                num_kv_heads: cfg.num_key_value_heads,
                head_dim: cfg.head_dim,
                rotary_dim: cfg.rotary_dim,
                rope_theta: cfg.rope_theta,
                eps,
            };
            let (attn_out, gqa_cache) = gqa_core_fwd_f64(&q_pre, &k_pre, &v_pre, &gqa.q_norm_w, &gqa.k_norm_w, geom);
            let mut o_y = gqa.o.fwd_f64(&attn_out, b_tok);
            let u_o = lora.attn_o.as_ref().map(|ad| {
                let (u, y) = ad.fwd(&attn_out, b_tok);
                o_y = add_vec_f64(&o_y, &y);
                u
            });
            let h1 = add_vec_f64(x0, &o_y);
            let mc = MixerCacheF64::Gqa { x0: x0.to_vec(), xn1, inv1, u_q, u_k, u_v, gqa_cache, attn_out, u_o };
            (h1, mc, &gqa.mlp)
        }
    };

    // SwiGLU MLP
    let (xn2, inv2) = rmsnorm_fwd_f64(&h1, &mlp_base.ln_post, b_tok, d, eps);
    let mut g_val = mlp_base.gate.fwd_f64(&xn2, b_tok);
    let u_gate = lora.mlp_gate.as_ref().map(|ad| {
        let (u, y) = ad.fwd(&xn2, b_tok);
        g_val = add_vec_f64(&g_val, &y);
        u
    });
    let mut u_val = mlp_base.up.fwd_f64(&xn2, b_tok);
    let u_up = lora.mlp_up.as_ref().map(|ad| {
        let (u, y) = ad.fwd(&xn2, b_tok);
        u_val = add_vec_f64(&u_val, &y);
        u
    });
    let (act, g_sig) = swiglu_fwd_f64(&g_val, &u_val);
    let mut down_y = mlp_base.down.fwd_f64(&act, b_tok);
    let u_down = lora.mlp_down.as_ref().map(|ad| {
        let (u, y) = ad.fwd(&act, b_tok);
        down_y = add_vec_f64(&down_y, &y);
        u
    });
    let out = add_vec_f64(&h1, &down_y);

    let cache = LayerCacheF64 {
        mixer: mixer_cache,
        mlp: MlpCacheF64 { h1, xn2, inv2, u_gate, u_up, g_val, u_val, g_sig, act, u_down },
    };
    (out, cache)
}

fn layer_bwd_f64(
    cfg: &BonsaiConfig,
    base: &BaseLayer,
    lora: &LayerLoraF64,
    cache: &LayerCacheF64,
    dy: &[f64],
    batch_seqs: usize,
    seq_len: usize,
    chunk_w: usize,
) -> (Vec<f64>, LayerGradsF64) {
    let b_tok = batch_seqs * seq_len;
    let d = cfg.hidden_size;
    let mlp_base = match base {
        BaseLayer::Gdn(g) => &g.mlp,
        BaseLayer::Gqa(g) => &g.mlp,
    };

    // 1. SwiGLU MLP backward
    let mut d_act = mlp_base.down.bwd_f64(dy, b_tok);
    let mlp_down_g = lora.mlp_down.as_ref().map(|ad| {
        let (dx, da, db) = ad.vjp(&cache.mlp.act, cache.mlp.u_down.as_ref().unwrap(), dy, b_tok);
        d_act = add_vec_f64(&d_act, &dx);
        AdapterGradF64 { da, db }
    });
    let (d_g, d_u) = swiglu_vjp_f64(&cache.mlp.g_val, &cache.mlp.u_val, &cache.mlp.g_sig, &d_act);
    let mut d_xn2 = add_vec_f64(&mlp_base.gate.bwd_f64(&d_g, b_tok), &mlp_base.up.bwd_f64(&d_u, b_tok));
    let mlp_gate_g = lora.mlp_gate.as_ref().map(|ad| {
        let (dx, da, db) = ad.vjp(&cache.mlp.xn2, cache.mlp.u_gate.as_ref().unwrap(), &d_g, b_tok);
        d_xn2 = add_vec_f64(&d_xn2, &dx);
        AdapterGradF64 { da, db }
    });
    let mlp_up_g = lora.mlp_up.as_ref().map(|ad| {
        let (dx, da, db) = ad.vjp(&cache.mlp.xn2, cache.mlp.u_up.as_ref().unwrap(), &d_u, b_tok);
        d_xn2 = add_vec_f64(&d_xn2, &dx);
        AdapterGradF64 { da, db }
    });
    let d_h1_mlp = rmsnorm_vjp_f64(&cache.mlp.h1, &mlp_base.ln_post, &cache.mlp.inv2, &d_xn2, b_tok, d);
    let dh1 = add_vec_f64(dy, &d_h1_mlp);

    // 2. Mixer backward
    match (base, &cache.mixer) {
        (
            BaseLayer::Gdn(gdn),
            MixerCacheF64::Gdn {
                x0,
                xn1,
                inv1,
                u_qkv,
                u_z,
                z_val,
                conv_pre,
                conv_sig,
                q_raw,
                k_raw,
                v_raw,
                q_inv,
                k_inv,
                q,
                k,
                gdn_cache,
                core,
                core_inv,
                z_sig,
                gated,
                u_out,
            },
        ) => {
            let mut d_gated = gdn.out.bwd_f64(&dh1, b_tok);
            let gdn_out_g = lora.gdn_out.as_ref().map(|ad| {
                let (dx, da, db) = ad.vjp(gated, u_out.as_ref().unwrap(), &dh1, b_tok);
                d_gated = add_vec_f64(&d_gated, &dx);
                AdapterGradF64 { da, db }
            });
            let hd = cfg.linear_head_dim;
            let (d_core, d_z) =
                gated_rmsnorm_vjp_f64(core, z_val, &gdn.norm_w, core_inv, z_sig, &d_gated, b_tok, cfg.linear_num_value_heads, hd);
            let geom = GdnGeom {
                batch_seqs,
                seq_len,
                nk: cfg.linear_num_key_heads,
                nv: cfg.linear_num_value_heads,
                hd,
                chunk_w,
            };
            let gdn_vjp = gdn_recurrence_vjp_f64(q, k, v_raw, gdn_cache, &gdn.a_log, &d_core, geom);
            let d_q_raw = l2norm_heads_vjp_f64(q_raw, q_inv, &gdn_vjp.d_q, b_tok, cfg.linear_num_key_heads, hd, 1.0 / (hd as f64).sqrt());
            let d_k_raw = l2norm_heads_vjp_f64(k_raw, k_inv, &gdn_vjp.d_k, b_tok, cfg.linear_num_key_heads, hd, 1.0);
            let (key_dim, val_dim, qkv_dim) = (cfg.key_dim(), cfg.val_dim(), cfg.qkv_dim());
            let mut d_conv_act = vec![0.0; b_tok * qkv_dim];
            for r in 0..b_tok {
                d_conv_act[r * qkv_dim..r * qkv_dim + key_dim].copy_from_slice(&d_q_raw[r * key_dim..(r + 1) * key_dim]);
                d_conv_act[r * qkv_dim + key_dim..r * qkv_dim + 2 * key_dim]
                    .copy_from_slice(&d_k_raw[r * key_dim..(r + 1) * key_dim]);
                d_conv_act[r * qkv_dim + 2 * key_dim..(r + 1) * qkv_dim]
                    .copy_from_slice(&gdn_vjp.d_v[r * val_dim..(r + 1) * val_dim]);
            }
            let d_qkv = conv1d_silu_vjp_f64(
                conv_pre,
                conv_sig,
                &gdn.conv_w,
                &d_conv_act,
                batch_seqs,
                seq_len,
                qkv_dim,
                cfg.linear_conv_kernel_dim,
            );
            let mut d_xn1 = add_vec_f64(&gdn.qkv.bwd_f64(&d_qkv, b_tok), &gdn.z.bwd_f64(&d_z, b_tok));
            d_xn1 = add_vec_f64(&d_xn1, &gdn.a_proj.bwd_f64(&gdn_vjp.d_a, b_tok));
            d_xn1 = add_vec_f64(&d_xn1, &gdn.b_proj.bwd_f64(&gdn_vjp.d_b, b_tok));
            let gdn_qkv_g = lora.gdn_qkv.as_ref().map(|ad| {
                let (dx, da, db) = ad.vjp(xn1, u_qkv.as_ref().unwrap(), &d_qkv, b_tok);
                d_xn1 = add_vec_f64(&d_xn1, &dx);
                AdapterGradF64 { da, db }
            });
            let gdn_z_g = lora.gdn_z.as_ref().map(|ad| {
                let (dx, da, db) = ad.vjp(xn1, u_z.as_ref().unwrap(), &d_z, b_tok);
                d_xn1 = add_vec_f64(&d_xn1, &dx);
                AdapterGradF64 { da, db }
            });
            let dx_mix = rmsnorm_vjp_f64(x0, &gdn.ln_in, inv1, &d_xn1, b_tok, d);
            let dx0 = add_vec_f64(&dh1, &dx_mix);
            (
                dx0,
                LayerGradsF64 {
                    gdn_qkv: gdn_qkv_g,
                    gdn_z: gdn_z_g,
                    gdn_out: gdn_out_g,
                    attn_q: None,
                    attn_k: None,
                    attn_v: None,
                    attn_o: None,
                    mlp_gate: mlp_gate_g,
                    mlp_up: mlp_up_g,
                    mlp_down: mlp_down_g,
                },
            )
        }
        (
            BaseLayer::Gqa(gqa),
            MixerCacheF64::Gqa { x0, xn1, inv1, u_q, u_k, u_v, gqa_cache, attn_out, u_o },
        ) => {
            let mut d_attn = gqa.o.bwd_f64(&dh1, b_tok);
            let attn_o_g = lora.attn_o.as_ref().map(|ad| {
                let (dx, da, db) = ad.vjp(attn_out, u_o.as_ref().unwrap(), &dh1, b_tok);
                d_attn = add_vec_f64(&d_attn, &dx);
                AdapterGradF64 { da, db }
            });
            let geom = GqaGeom {
                batch_seqs,
                seq_len,
                num_heads: cfg.num_attention_heads,
                num_kv_heads: cfg.num_key_value_heads,
                head_dim: cfg.head_dim,
                rotary_dim: cfg.rotary_dim,
                rope_theta: cfg.rope_theta,
                eps: cfg.rms_norm_eps,
            };
            let (d_q, d_k, d_v) = gqa_core_vjp_f64(gqa_cache, &gqa.q_norm_w, &gqa.k_norm_w, &d_attn, geom);
            let mut d_xn1 = add_vec_f64(&gqa.q.bwd_f64(&d_q, b_tok), &gqa.k.bwd_f64(&d_k, b_tok));
            d_xn1 = add_vec_f64(&d_xn1, &gqa.v.bwd_f64(&d_v, b_tok));
            let attn_q_g = lora.attn_q.as_ref().map(|ad| {
                let (dx, da, db) = ad.vjp(xn1, u_q.as_ref().unwrap(), &d_q, b_tok);
                d_xn1 = add_vec_f64(&d_xn1, &dx);
                AdapterGradF64 { da, db }
            });
            let attn_k_g = lora.attn_k.as_ref().map(|ad| {
                let (dx, da, db) = ad.vjp(xn1, u_k.as_ref().unwrap(), &d_k, b_tok);
                d_xn1 = add_vec_f64(&d_xn1, &dx);
                AdapterGradF64 { da, db }
            });
            let attn_v_g = lora.attn_v.as_ref().map(|ad| {
                let (dx, da, db) = ad.vjp(xn1, u_v.as_ref().unwrap(), &d_v, b_tok);
                d_xn1 = add_vec_f64(&d_xn1, &dx);
                AdapterGradF64 { da, db }
            });
            let dx_mix = rmsnorm_vjp_f64(x0, &gqa.ln_in, inv1, &d_xn1, b_tok, d);
            let dx0 = add_vec_f64(&dh1, &dx_mix);
            (
                dx0,
                LayerGradsF64 {
                    gdn_qkv: None,
                    gdn_z: None,
                    gdn_out: None,
                    attn_q: attn_q_g,
                    attn_k: attn_k_g,
                    attn_v: attn_v_g,
                    attn_o: attn_o_g,
                    mlp_gate: mlp_gate_g,
                    mlp_up: mlp_up_g,
                    mlp_down: mlp_down_g,
                },
            )
        }
        _ => unreachable!("mismatched base layer and mixer cache"),
    }
}

/// Full `f64` oracle forward + backward over `microbatches` of `(tokens, targets)` (each `batch_seqs * seq_len`).
pub fn forward_backward_f64(
    base: &BonsaiBaseTrunk,
    loras: &[LayerLoraF64],
    microbatches: &[(&[usize], &[usize])],
    batch_seqs: usize,
    seq_len: usize,
    chunk_w: usize,
) -> (f64, Vec<LayerGradsF64>) {
    let n_mb = microbatches.len();
    assert!(n_mb >= 1);
    let b_tok = batch_seqs * seq_len;
    let d = base.cfg.hidden_size;
    let mut total_loss = 0.0;
    let mut accum_grads: Vec<LayerGradsF64> = loras.iter().map(LayerGradsF64::zeros_like).collect();

    for &(tokens, targets) in microbatches {
        let mut h = base.lookup_embeddings_f64(tokens);
        let mut caches = Vec::with_capacity(base.layers.len());
        for l in 0..base.layers.len() {
            let (h_next, c) = layer_fwd_f64(&base.cfg, &base.layers[l], &loras[l], &h, batch_seqs, seq_len, chunk_w);
            h = h_next;
            caches.push(c);
        }
        let (hn, inv_f) = rmsnorm_fwd_f64(&h, &base.final_norm, b_tok, d, base.cfg.rms_norm_eps);
        let logits = base.lm_head.fwd_f64(&hn, b_tok);
        let (mb_loss, d_logits) = cross_entropy_fwd_bwd_f64(&logits, targets, base.cfg.vocab_size, 1.0 / (n_mb as f64));
        total_loss += mb_loss / (n_mb as f64);
        let d_hn = base.lm_head.bwd_f64(&d_logits, b_tok);
        let mut dh = rmsnorm_vjp_f64(&h, &base.final_norm, &inv_f, &d_hn, b_tok, d);
        for l in (0..base.layers.len()).rev() {
            let (dx, g) = layer_bwd_f64(&base.cfg, &base.layers[l], &loras[l], &caches[l], &dh, batch_seqs, seq_len, chunk_w);
            accum_grads[l].accum(&g);
            dh = dx;
        }
    }
    (total_loss, accum_grads)
}

// ---------------------------------------------------------------------------------------------------------
// M61 Confidential Forward + Backward Engine (FullCache, Strategy B2 (x0, h1), Strategy B1 (x0))
// ---------------------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct MlpPreDownCacheM61 {
    h1: Vec<Sh>,
    inv2: Vec<Sh>,
    res_gate: Option<LoraForwardResidual>,
    res_up: Option<LoraForwardResidual>,
    g_val: Vec<Sh>,
    u_val: Vec<Sh>,
    g_sig: Vec<Sh>,
    act: Vec<Sh>,
}

#[derive(Clone, Debug)]
enum MixerPreOutCacheM61 {
    Gdn {
        x0: Vec<Sh>,
        inv1: Vec<Sh>,
        res_qkv: Option<LoraForwardResidual>,
        res_z: Option<LoraForwardResidual>,
        z_val: Vec<Sh>,
        conv_pre: Vec<Sh>,
        conv_sig: Vec<Sh>,
        q_raw: Vec<Sh>,
        k_raw: Vec<Sh>,
        v_raw: Vec<Sh>,
        q_inv: Vec<Sh>,
        k_inv: Vec<Sh>,
        q: Vec<Sh>,
        k: Vec<Sh>,
        gdn_cache: GdnRecurrentCacheM61,
        core: Vec<Sh>,
        core_inv: Vec<Sh>,
        z_sig: Vec<Sh>,
        gated: Vec<Sh>,
    },
    Gqa {
        x0: Vec<Sh>,
        inv1: Vec<Sh>,
        res_q: Option<LoraForwardResidual>,
        res_k: Option<LoraForwardResidual>,
        res_v: Option<LoraForwardResidual>,
        gqa_cache: GqaCacheM61,
        attn_out: Vec<Sh>,
    },
}

enum SavedLayerM61 {
    Full {
        mixer: MixerPreOutCacheM61,
        res_out: Option<LoraForwardResidual>,
        mlp: MlpPreDownCacheM61,
        res_down: Option<LoraForwardResidual>,
    },
    /// Strategy B2: ONLY `(x0, h1)` — skips recomputing BOTH `out_proj`/`o_proj` AND `down_proj`!
    ResidualPairB2 {
        x0: Vec<Sh>,
        h1: Vec<Sh>,
    },
    /// Strategy B1: ONLY `x0` — skips recomputing `down_proj`!
    LayerInputB1 {
        x0: Vec<Sh>,
    },
}

fn add_vec_sh(a: &[Sh], b: &[Sh]) -> Vec<Sh> {
    let mut out = a.to_vec();
    for (x, y) in out.iter_mut().zip(b) {
        x.add_assign(y);
    }
    out
}

fn add_vec_sh_assign(dst: &mut [Sh], src: &[Sh]) {
    for (x, y) in dst.iter_mut().zip(src) {
        x.add_assign(y);
    }
}

/// Forward of mixer up to `gated`/`attn_out` (BEFORE `out_proj`/`o_proj`) — shared identically by forward and B2/B1 recompute!
fn mixer_pre_out_fwd_m61<B: PublicGemmTrainBackend>(
    cfg: &BonsaiConfig,
    base: &BaseLayer,
    masks: &mut StepLayerMasks,
    x0: &[Sh],
    batch_seqs: usize,
    seq_len: usize,
    chunk_w: usize,
    ctx: &mut MpcCtx,
    frac: u32,
    backend: &mut B,
) -> Result<MixerPreOutCacheM61, String> {
    let b_tok = batch_seqs * seq_len;
    let d = cfg.hidden_size;
    let eps = cfg.rms_norm_eps;

    match base {
        BaseLayer::Gdn(gdn) => {
            let (xn1, inv1) = rmsnorm_fwd_m61(x0, &gdn.ln_in, b_tok, d, eps, ctx, frac);
            // Single stacked public GEMM [qkv | z]
            let (mut qkv_pre, mut z_val) = stacked_pair_fwd_m61(&gdn.qkv, &gdn.z, &xn1, b_tok, ctx, frac, backend)?;
            // Mask xn1 ONCE if either qkv or z carries LoRA!
            let xn1_masked = if masks.gdn_qkv.is_some() || masks.gdn_z.is_some() {
                Some(ctx.mask_matrix(&xn1, b_tok, d))
            } else {
                None
            };
            let (res_qkv, res_z) = if let Some(ref xm) = xn1_masked {
                let mut ms: Vec<&mut MaskedAdapterPair> = Vec::with_capacity(2);
                let has_qkv = masks.gdn_qkv.is_some();
                let has_z = masks.gdn_z.is_some();
                if let Some(ref mut m) = masks.gdn_qkv { ms.push(m); }
                if let Some(ref mut m) = masks.gdn_z { ms.push(m); }
                let mut outs = LoraAdapterM61::optic_fwd_many(&mut ms, xm, ctx, frac).into_iter();
                let rq = if has_qkv {
                    let (y, r) = outs.next().unwrap();
                    add_vec_sh_assign(&mut qkv_pre, &y);
                    Some(r)
                } else { None };
                let rz = if has_z {
                    let (y, r) = outs.next().unwrap();
                    add_vec_sh_assign(&mut z_val, &y);
                    Some(r)
                } else { None };
                (rq, rz)
            } else {
                (None, None)
            };

            let a_raw = gdn.a_proj.fwd_m61(&xn1, b_tok, ctx, frac);
            let b_raw = gdn.b_proj.fwd_m61(&xn1, b_tok, ctx, frac);
            let (conv_act, conv_pre, conv_sig) = conv1d_silu_fwd_m61(
                &qkv_pre,
                &gdn.conv_w,
                batch_seqs,
                seq_len,
                cfg.qkv_dim(),
                cfg.linear_conv_kernel_dim,
                ctx,
                frac,
            );
            let (key_dim, val_dim, qkv_dim) = (cfg.key_dim(), cfg.val_dim(), cfg.qkv_dim());
            let mut q_raw = vec![Sh::default(); b_tok * key_dim];
            let mut k_raw = vec![Sh::default(); b_tok * key_dim];
            let mut v_raw = vec![Sh::default(); b_tok * val_dim];
            for r in 0..b_tok {
                q_raw[r * key_dim..(r + 1) * key_dim].copy_from_slice(&conv_act[r * qkv_dim..r * qkv_dim + key_dim]);
                k_raw[r * key_dim..(r + 1) * key_dim]
                    .copy_from_slice(&conv_act[r * qkv_dim + key_dim..r * qkv_dim + 2 * key_dim]);
                v_raw[r * val_dim..(r + 1) * val_dim]
                    .copy_from_slice(&conv_act[r * qkv_dim + 2 * key_dim..(r + 1) * qkv_dim]);
            }
            let hd = cfg.linear_head_dim;
            let (q, q_inv) = l2norm_heads_fwd_m61(
                &q_raw,
                b_tok,
                cfg.linear_num_key_heads,
                hd,
                1.0 / (hd as f64).sqrt(),
                eps,
                ctx,
                frac,
            );
            let (k, k_inv) = l2norm_heads_fwd_m61(&k_raw, b_tok, cfg.linear_num_key_heads, hd, 1.0, eps, ctx, frac);
            let (beta, alpha, sig_a) =
                gdn_gates_fwd_m61(&a_raw, &b_raw, &gdn.a_log, &gdn.dt_bias, b_tok, cfg.linear_num_value_heads, ctx, frac);
            let geom = GdnGeom {
                batch_seqs,
                seq_len,
                nk: cfg.linear_num_key_heads,
                nv: cfg.linear_num_value_heads,
                hd,
                chunk_w,
            };
            let (core, gdn_cache) = gdn_recurrence_fwd_m61(&q, &k, &v_raw, &beta, &alpha, &sig_a, geom, ctx, frac);
            let (gated, core_inv, z_sig) =
                gated_rmsnorm_fwd_m61(&core, &z_val, &gdn.norm_w, b_tok, cfg.linear_num_value_heads, hd, eps, ctx, frac);
            Ok(MixerPreOutCacheM61::Gdn {
                x0: x0.to_vec(),
                inv1,
                res_qkv,
                res_z,
                z_val,
                conv_pre,
                conv_sig,
                q_raw,
                k_raw,
                v_raw,
                q_inv,
                k_inv,
                q,
                k,
                gdn_cache,
                core,
                core_inv,
                z_sig,
                gated,
            })
        }
        BaseLayer::Gqa(gqa) => {
            let (xn1, inv1) = rmsnorm_fwd_m61(x0, &gqa.ln_in, b_tok, d, eps, ctx, frac);
            // Single stacked public GEMM [q | k | v]
            let (mut q_pre, mut k_pre, mut v_pre) =
                stacked_triple_fwd_m61(&gqa.q, &gqa.k, &gqa.v, &xn1, b_tok, ctx, frac, backend)?;
            let xn1_masked = if masks.attn_q.is_some() || masks.attn_k.is_some() || masks.attn_v.is_some() {
                Some(ctx.mask_matrix(&xn1, b_tok, d))
            } else {
                None
            };
            let (res_q, res_k, res_v) = if let Some(ref xm) = xn1_masked {
                let mut ms: Vec<&mut MaskedAdapterPair> = Vec::with_capacity(3);
                let has_q = masks.attn_q.is_some();
                let has_k = masks.attn_k.is_some();
                let has_v = masks.attn_v.is_some();
                if let Some(ref mut m) = masks.attn_q { ms.push(m); }
                if let Some(ref mut m) = masks.attn_k { ms.push(m); }
                if let Some(ref mut m) = masks.attn_v { ms.push(m); }
                let mut outs = LoraAdapterM61::optic_fwd_many(&mut ms, xm, ctx, frac).into_iter();
                let rq = if has_q {
                    let (y, r) = outs.next().unwrap();
                    add_vec_sh_assign(&mut q_pre, &y);
                    Some(r)
                } else { None };
                let rk = if has_k {
                    let (y, r) = outs.next().unwrap();
                    add_vec_sh_assign(&mut k_pre, &y);
                    Some(r)
                } else { None };
                let rv = if has_v {
                    let (y, r) = outs.next().unwrap();
                    add_vec_sh_assign(&mut v_pre, &y);
                    Some(r)
                } else { None };
                (rq, rk, rv)
            } else {
                (None, None, None)
            };
            let geom = GqaGeom {
                batch_seqs,
                seq_len,
                num_heads: cfg.num_attention_heads,
                num_kv_heads: cfg.num_key_value_heads,
                head_dim: cfg.head_dim,
                rotary_dim: cfg.rotary_dim,
                rope_theta: cfg.rope_theta,
                eps,
            };
            let (attn_out, gqa_cache) =
                gqa_core_fwd_m61(&q_pre, &k_pre, &v_pre, &gqa.q_norm_w, &gqa.k_norm_w, geom, ctx, frac);
            Ok(MixerPreOutCacheM61::Gqa { x0: x0.to_vec(), inv1, res_q, res_k, res_v, gqa_cache, attn_out })
        }
    }
}

/// Forward of MLP up to `act` (BEFORE `down_proj`) — shared identically by forward and B2/B1 recompute!
fn mlp_pre_down_fwd_m61<B: PublicGemmTrainBackend>(
    cfg: &BonsaiConfig,
    mlp: &MlpBase,
    masks: &mut StepLayerMasks,
    h1: &[Sh],
    b_tok: usize,
    ctx: &mut MpcCtx,
    frac: u32,
    backend: &mut B,
) -> Result<MlpPreDownCacheM61, String> {
    let d = cfg.hidden_size;
    let (xn2, inv2) = rmsnorm_fwd_m61(h1, &mlp.ln_post, b_tok, d, cfg.rms_norm_eps, ctx, frac);
    let (mut g_val, mut u_val) = stacked_pair_fwd_m61(&mlp.gate, &mlp.up, &xn2, b_tok, ctx, frac, backend)?;
    let xn2_masked = if masks.mlp_gate.is_some() || masks.mlp_up.is_some() {
        Some(ctx.mask_matrix(&xn2, b_tok, d))
    } else {
        None
    };
    let (res_gate, res_up) = if let Some(ref xm) = xn2_masked {
        let mut ms: Vec<&mut MaskedAdapterPair> = Vec::with_capacity(2);
        let has_g = masks.mlp_gate.is_some();
        let has_u = masks.mlp_up.is_some();
        if let Some(ref mut m) = masks.mlp_gate { ms.push(m); }
        if let Some(ref mut m) = masks.mlp_up { ms.push(m); }
        let mut outs = LoraAdapterM61::optic_fwd_many(&mut ms, xm, ctx, frac).into_iter();
        let rg = if has_g {
            let (y, r) = outs.next().unwrap();
            add_vec_sh_assign(&mut g_val, &y);
            Some(r)
        } else { None };
        let ru = if has_u {
            let (y, r) = outs.next().unwrap();
            add_vec_sh_assign(&mut u_val, &y);
            Some(r)
        } else { None };
        (rg, ru)
    } else {
        (None, None)
    };
    let (act, g_sig) = swiglu_fwd_m61(&g_val, &u_val, ctx, frac);
    Ok(MlpPreDownCacheM61 {
        h1: h1.to_vec(),
        inv2,
        res_gate,
        res_up,
        g_val,
        u_val,
        g_sig,
        act,
    })
}

/// Helper to build `LoraForwardResidual` for `out_proj` / `o_proj` / `down_proj` when B2/B1 skipped caching it.
/// Computes ONLY `u = x A` (NEVER calls the public base projection `out_proj` or `down_proj`!).
fn build_lora_residual_only(
    ad_mask: &mut MaskedAdapterPair,
    x: &[Sh],
    b_tok: usize,
    ctx: &mut MpcCtx,
    frac: u32,
) -> LoraForwardResidual {
    let x_masked = ctx.mask_matrix(x, b_tok, ad_mask.k);
    let u = ctx.matmul_masked(&x_masked, &ad_mask.a, frac);
    let u_masked = ctx.mask_matrix(&u, b_tok, ad_mask.r);
    LoraForwardResidual { x_masked, u_masked }
}

/// Output of one confidential multi-microbatch `M61` forward + backward pass.
///
/// The scalar loss stays secret-shared (`loss_sh: Sh` at `2^frac_act`) — ZERO `open_raw` / `open_f64`
/// occurs anywhere inside [`forward_backward_m61`]!
#[derive(Clone, Debug)]
pub struct ForwardBackwardM61Out {
    pub loss_sh: Sh,
    pub grads: Vec<LayerGradsM61>,
    pub recompute_audit: RecomputeAudit,
    /// Step-level adapter masks showing amortization (`fwd_uses`, `bwd_uses` per single mask opening).
    pub step_masks: Vec<StepLayerMasks>,
    /// Nonlinearity evaluations strictly inside the backward pass (excluding B2/B1 forward recompute).
    pub bwd_nonlin_evals_full_cache: u64,
}

/// Full confidential `M61` forward + backward over `microbatches` under any [`PublicGemmTrainBackend`]
/// and any [`CheckpointStrategy`] (`FullCache`, `ResidualPairB2`, `LayerInputB1`).
///
/// Masks private LoRA adapters `(A_priv, B_priv)` **ONCE per multi-microbatch step** across all microbatches!
pub fn forward_backward_m61<B: PublicGemmTrainBackend>(
    base: &BonsaiBaseTrunk,
    loras: &[LayerLoraM61],
    microbatches: &[(&[usize], &[usize])],
    batch_seqs: usize,
    seq_len: usize,
    chunk_w: usize,
    precision: PrecisionContract,
    checkpoint: CheckpointStrategy,
    ctx: &mut MpcCtx,
    backend: &mut B,
) -> Result<ForwardBackwardM61Out, String> {
    let n_mb = microbatches.len();
    assert!(n_mb >= 1);
    let b_tok = batch_seqs * seq_len;
    let d = base.cfg.hidden_size;
    let fa = precision.frac_act;
    let ls_shift = precision.loss_scale_shift;
    let loss_scale = precision.loss_scale_f64();

    // Mask ALL private LoRA adapters ONCE for the entire multi-microbatch step!
    let mut step_masks: Vec<StepLayerMasks> = LayerLoraM61::mask_all_layers_for_step(loras, ctx, fa);
    let mut accum_grads: Vec<LayerGradsM61> = loras.iter().map(|ll| LayerGradsM61::zeros_like(ll, ctx)).collect();
    let mut recompute_audit = RecomputeAudit::default();
    let mut total_loss_sh = Sh::default();
    let mut bwd_nonlin_evals_full_cache = 0u64;

    for &(tokens, targets) in microbatches {
        let x_emb_f64 = base.lookup_embeddings_f64(tokens);
        let mut h: Vec<Sh> = x_emb_f64.iter().map(|&v| ctx.share_f64(v, fa)).collect();
        let mut saved_layers: Vec<SavedLayerM61> = Vec::with_capacity(base.layers.len());

        // --- Forward pass across all trunk layers ---
        for l in 0..base.layers.len() {
            let x0 = h.clone();
            let mixer_pre =
                mixer_pre_out_fwd_m61(&base.cfg, &base.layers[l], &mut step_masks[l], &x0, batch_seqs, seq_len, chunk_w, ctx, fa, backend)?;
            let (h1, res_out) = match (&base.layers[l], &mixer_pre) {
                (BaseLayer::Gdn(gdn), MixerPreOutCacheM61::Gdn { gated, .. }) => {
                    let mut out_y = gdn.out.fwd_m61(gated, b_tok, ctx, fa, backend)?;
                    let res = if let Some(ref mut m) = step_masks[l].gdn_out {
                        let gm = ctx.mask_matrix(gated, b_tok, m.k);
                        let (yl, r) = LoraAdapterM61::optic_fwd(m, &gm, ctx, fa);
                        out_y = add_vec_sh(&out_y, &yl);
                        Some(r)
                    } else {
                        None
                    };
                    (add_vec_sh(&x0, &out_y), res)
                }
                (BaseLayer::Gqa(gqa), MixerPreOutCacheM61::Gqa { attn_out, .. }) => {
                    let mut o_y = gqa.o.fwd_m61(attn_out, b_tok, ctx, fa, backend)?;
                    let res = if let Some(ref mut m) = step_masks[l].attn_o {
                        let am = ctx.mask_matrix(attn_out, b_tok, m.k);
                        let (yl, r) = LoraAdapterM61::optic_fwd(m, &am, ctx, fa);
                        o_y = add_vec_sh(&o_y, &yl);
                        Some(r)
                    } else {
                        None
                    };
                    (add_vec_sh(&x0, &o_y), res)
                }
                _ => unreachable!(),
            };

            let mlp_base = match &base.layers[l] {
                BaseLayer::Gdn(g) => &g.mlp,
                BaseLayer::Gqa(g) => &g.mlp,
            };
            let mlp_pre = mlp_pre_down_fwd_m61(&base.cfg, mlp_base, &mut step_masks[l], &h1, b_tok, ctx, fa, backend)?;
            let mut down_y = mlp_base.down.fwd_m61(&mlp_pre.act, b_tok, ctx, fa, backend)?;
            let res_down = if let Some(ref mut m) = step_masks[l].mlp_down {
                let am = ctx.mask_matrix(&mlp_pre.act, b_tok, m.k);
                let (yl, r) = LoraAdapterM61::optic_fwd(m, &am, ctx, fa);
                down_y = add_vec_sh(&down_y, &yl);
                Some(r)
            } else {
                None
            };
            h = add_vec_sh(&h1, &down_y);

            match checkpoint {
                CheckpointStrategy::FullCache => saved_layers.push(SavedLayerM61::Full {
                    mixer: mixer_pre,
                    res_out,
                    mlp: mlp_pre,
                    res_down,
                }),
                CheckpointStrategy::ResidualPairB2 => saved_layers.push(SavedLayerM61::ResidualPairB2 { x0, h1 }),
                CheckpointStrategy::LayerInputB1 => saved_layers.push(SavedLayerM61::LayerInputB1 { x0 }),
            }
        }

        // --- Final RMSNorm + LM Head + Pure M61 Secret-Shared Cross-Entropy (ZERO open_raw!) ---
        let (hn, inv_f) = rmsnorm_fwd_m61(&h, &base.final_norm, b_tok, d, base.cfg.rms_norm_eps, ctx, fa);
        let logits_sh = base.lm_head.fwd_m61(&hn, b_tok, ctx, fa);
        let (mb_loss_sh, d_logits_sh) = cross_entropy_fwd_bwd_m61(
            &logits_sh,
            targets,
            base.cfg.vocab_size,
            loss_scale / (n_mb as f64),
            ctx,
            fa,
        );
        total_loss_sh = MpcCtx::add(total_loss_sh, mb_loss_sh);

        // --- Reverse-mode pass across all trunk layers ---
        let bwd_nonlin_start = ctx.stats.nonlin_evals;
        let d_hn = base.lm_head.bwd_m61(&d_logits_sh, b_tok, ctx, fa);
        let mut dh = rmsnorm_vjp_m61(&h, &base.final_norm, &inv_f, &d_hn, b_tok, d, ctx, fa);

        for l in (0..base.layers.len()).rev() {
            let saved = saved_layers.pop().unwrap();
            let mlp_base = match &base.layers[l] {
                BaseLayer::Gdn(g) => &g.mlp,
                BaseLayer::Gqa(g) => &g.mlp,
            };

            let (mixer_pre, res_out_opt, mlp_pre, res_down_opt) = match saved {
                SavedLayerM61::Full { mixer, res_out, mlp, res_down } => (mixer, res_out, mlp, res_down),
                SavedLayerM61::ResidualPairB2 { x0, h1 } => {
                    // Recompute MLP pre-down from saved h1 (SKIPS down_proj!)
                    recompute_audit.mlp_gate_up_recomputed += 1;
                    let mlp_pre = mlp_pre_down_fwd_m61(&base.cfg, mlp_base, &mut step_masks[l], &h1, b_tok, ctx, fa, backend)?;
                    let res_down = step_masks[l]
                        .mlp_down
                        .as_mut()
                        .map(|m| build_lora_residual_only(m, &mlp_pre.act, b_tok, ctx, fa));
                    // Recompute Mixer pre-out from saved x0 (SKIPS out_proj / o_proj!)
                    match &base.layers[l] {
                        BaseLayer::Gdn(_) => recompute_audit.gdn_qkv_z_recomputed += 1,
                        BaseLayer::Gqa(_) => recompute_audit.gqa_qkv_recomputed += 1,
                    }
                    let mixer_pre = mixer_pre_out_fwd_m61(
                        &base.cfg,
                        &base.layers[l],
                        &mut step_masks[l],
                        &x0,
                        batch_seqs,
                        seq_len,
                        chunk_w,
                        ctx,
                        fa,
                        backend,
                    )?;
                    let res_out = match &mixer_pre {
                        MixerPreOutCacheM61::Gdn { gated, .. } => step_masks[l]
                            .gdn_out
                            .as_mut()
                            .map(|m| build_lora_residual_only(m, gated, b_tok, ctx, fa)),
                        MixerPreOutCacheM61::Gqa { attn_out, .. } => step_masks[l]
                            .attn_o
                            .as_mut()
                            .map(|m| build_lora_residual_only(m, attn_out, b_tok, ctx, fa)),
                    };
                    (mixer_pre, res_out, mlp_pre, res_down)
                }
                SavedLayerM61::LayerInputB1 { x0 } => {
                    // Recompute Mixer + out_proj/o_proj from x0 to recover h1, then MLP pre-down (STILL skips down_proj!)
                    match &base.layers[l] {
                        BaseLayer::Gdn(_) => {
                            recompute_audit.gdn_qkv_z_recomputed += 1;
                            recompute_audit.gdn_out_recomputed += 1;
                        }
                        BaseLayer::Gqa(_) => {
                            recompute_audit.gqa_qkv_recomputed += 1;
                            recompute_audit.gqa_o_recomputed += 1;
                        }
                    }
                    let mixer_pre = mixer_pre_out_fwd_m61(
                        &base.cfg,
                        &base.layers[l],
                        &mut step_masks[l],
                        &x0,
                        batch_seqs,
                        seq_len,
                        chunk_w,
                        ctx,
                        fa,
                        backend,
                    )?;
                    let (h1, res_out) = match (&base.layers[l], &mixer_pre) {
                        (BaseLayer::Gdn(gdn), MixerPreOutCacheM61::Gdn { gated, .. }) => {
                            let mut out_y = gdn.out.fwd_m61(gated, b_tok, ctx, fa, backend)?;
                            let res = if let Some(ref mut m) = step_masks[l].gdn_out {
                                let gm = ctx.mask_matrix(gated, b_tok, m.k);
                                let (yl, r) = LoraAdapterM61::optic_fwd(m, &gm, ctx, fa);
                                out_y = add_vec_sh(&out_y, &yl);
                                Some(r)
                            } else {
                                None
                            };
                            (add_vec_sh(&x0, &out_y), res)
                        }
                        (BaseLayer::Gqa(gqa), MixerPreOutCacheM61::Gqa { attn_out, .. }) => {
                            let mut o_y = gqa.o.fwd_m61(attn_out, b_tok, ctx, fa, backend)?;
                            let res = if let Some(ref mut m) = step_masks[l].attn_o {
                                let am = ctx.mask_matrix(attn_out, b_tok, m.k);
                                let (yl, r) = LoraAdapterM61::optic_fwd(m, &am, ctx, fa);
                                o_y = add_vec_sh(&o_y, &yl);
                                Some(r)
                            } else {
                                None
                            };
                            (add_vec_sh(&x0, &o_y), res)
                        }
                        _ => unreachable!(),
                    };
                    recompute_audit.mlp_gate_up_recomputed += 1;
                    let mlp_pre = mlp_pre_down_fwd_m61(&base.cfg, mlp_base, &mut step_masks[l], &h1, b_tok, ctx, fa, backend)?;
                    let res_down = step_masks[l]
                        .mlp_down
                        .as_mut()
                        .map(|m| build_lora_residual_only(m, &mlp_pre.act, b_tok, ctx, fa));
                    (mixer_pre, res_out, mlp_pre, res_down)
                }
            };

            // --- 1. SwiGLU MLP Backward (0 nonlinearities!) ---
            let mut d_act = mlp_base.down.bwd_m61(&dh, b_tok, ctx, fa, ls_shift, backend)?;
            let mlp_down_g = if let (Some(ref mut m), Some(res)) = (&mut step_masks[l].mlp_down, res_down_opt.as_ref()) {
                let v = LoraAdapterM61::optic_vjp(m, res, &dh, ctx, fa);
                d_act = add_vec_sh(&d_act, &v.dx);
                Some(AdapterGradM61 { da: v.da, db: v.db })
            } else {
                None
            };
            let (d_g, d_u) = swiglu_vjp_m61(&mlp_pre.g_val, &mlp_pre.u_val, &mlp_pre.g_sig, &d_act, ctx, fa);
            // Single stacked public transpose GEMM [gate | up]^T!
            let mut d_xn2 =
                stacked_pair_bwd_m61(&mlp_base.gate, &mlp_base.up, &d_g, &d_u, b_tok, ctx, fa, ls_shift, backend)?;
            let (mlp_gate_g, mlp_up_g) = {
                let lm = &mut step_masks[l];
                let has_g = lm.mlp_gate.is_some() && mlp_pre.res_gate.is_some();
                let has_u = lm.mlp_up.is_some() && mlp_pre.res_up.is_some();
                let mut ms: Vec<&mut MaskedAdapterPair> = Vec::with_capacity(2);
                let mut rs: Vec<&LoraForwardResidual> = Vec::with_capacity(2);
                let mut dys: Vec<&[Sh]> = Vec::with_capacity(2);
                if has_g {
                    ms.push(lm.mlp_gate.as_mut().unwrap());
                    rs.push(mlp_pre.res_gate.as_ref().unwrap());
                    dys.push(&d_g);
                }
                if has_u {
                    ms.push(lm.mlp_up.as_mut().unwrap());
                    rs.push(mlp_pre.res_up.as_ref().unwrap());
                    dys.push(&d_u);
                }
                let mut outs = LoraAdapterM61::optic_vjp_many(&mut ms, &rs, &dys, ctx, fa).into_iter();
                let gg = if has_g {
                    let v = outs.next().unwrap();
                    add_vec_sh_assign(&mut d_xn2, &v.dx);
                    Some(AdapterGradM61 { da: v.da, db: v.db })
                } else { None };
                let ug = if has_u {
                    let v = outs.next().unwrap();
                    add_vec_sh_assign(&mut d_xn2, &v.dx);
                    Some(AdapterGradM61 { da: v.da, db: v.db })
                } else { None };
                (gg, ug)
            };
            let d_h1_mlp = rmsnorm_vjp_m61(&mlp_pre.h1, &mlp_base.ln_post, &mlp_pre.inv2, &d_xn2, b_tok, d, ctx, fa);
            let dh1 = add_vec_sh(&dh, &d_h1_mlp);

            // --- 2. Mixer Backward (0 nonlinearities!) ---
            let (dx0, layer_g) = match (&base.layers[l], &mixer_pre) {
                (
                    BaseLayer::Gdn(gdn),
                    MixerPreOutCacheM61::Gdn {
                        x0,
                        inv1,
                        res_qkv,
                        res_z,
                        z_val,
                        conv_pre,
                        conv_sig,
                        q_raw,
                        k_raw,
                        v_raw,
                        q_inv,
                        k_inv,
                        q,
                        k,
                        gdn_cache,
                        core,
                        core_inv,
                        z_sig,
                        ..
                    },
                ) => {
                    let mut d_gated = gdn.out.bwd_m61(&dh1, b_tok, ctx, fa, ls_shift, backend)?;
                    let gdn_out_g = if let (Some(ref mut m), Some(res)) = (&mut step_masks[l].gdn_out, res_out_opt.as_ref()) {
                        let v = LoraAdapterM61::optic_vjp(m, res, &dh1, ctx, fa);
                        d_gated = add_vec_sh(&d_gated, &v.dx);
                        Some(AdapterGradM61 { da: v.da, db: v.db })
                    } else {
                        None
                    };
                    let hd = base.cfg.linear_head_dim;
                    let (d_core, d_z) = gated_rmsnorm_vjp_m61(
                        core,
                        z_val,
                        &gdn.norm_w,
                        core_inv,
                        z_sig,
                        &d_gated,
                        b_tok,
                        base.cfg.linear_num_value_heads,
                        hd,
                        ctx,
                        fa,
                    );
                    let geom = GdnGeom {
                        batch_seqs,
                        seq_len,
                        nk: base.cfg.linear_num_key_heads,
                        nv: base.cfg.linear_num_value_heads,
                        hd,
                        chunk_w,
                    };
                    let gdn_vjp = gdn_recurrence_vjp_m61(q, k, v_raw, gdn_cache, &gdn.a_log, &d_core, geom, ctx, fa);
                    let d_q_raw = l2norm_heads_vjp_m61(
                        q_raw,
                        q_inv,
                        &gdn_vjp.d_q,
                        b_tok,
                        base.cfg.linear_num_key_heads,
                        hd,
                        1.0 / (hd as f64).sqrt(),
                        ctx,
                        fa,
                    );
                    let d_k_raw = l2norm_heads_vjp_m61(
                        k_raw,
                        k_inv,
                        &gdn_vjp.d_k,
                        b_tok,
                        base.cfg.linear_num_key_heads,
                        hd,
                        1.0,
                        ctx,
                        fa,
                    );
                    let (key_dim, val_dim, qkv_dim) = (base.cfg.key_dim(), base.cfg.val_dim(), base.cfg.qkv_dim());
                    let mut d_conv_act = vec![Sh::default(); b_tok * qkv_dim];
                    for r in 0..b_tok {
                        d_conv_act[r * qkv_dim..r * qkv_dim + key_dim]
                            .copy_from_slice(&d_q_raw[r * key_dim..(r + 1) * key_dim]);
                        d_conv_act[r * qkv_dim + key_dim..r * qkv_dim + 2 * key_dim]
                            .copy_from_slice(&d_k_raw[r * key_dim..(r + 1) * key_dim]);
                        d_conv_act[r * qkv_dim + 2 * key_dim..(r + 1) * qkv_dim]
                            .copy_from_slice(&gdn_vjp.d_v[r * val_dim..(r + 1) * val_dim]);
                    }
                    let d_qkv = conv1d_silu_vjp_m61(
                        conv_pre,
                        conv_sig,
                        &gdn.conv_w,
                        &d_conv_act,
                        batch_seqs,
                        seq_len,
                        qkv_dim,
                        base.cfg.linear_conv_kernel_dim,
                        ctx,
                        fa,
                    );
                    // Single stacked public transpose GEMM [qkv | z]^T!
                    let mut d_xn1 =
                        stacked_pair_bwd_m61(&gdn.qkv, &gdn.z, &d_qkv, &d_z, b_tok, ctx, fa, ls_shift, backend)?;
                    d_xn1 = add_vec_sh(&d_xn1, &gdn.a_proj.bwd_m61(&gdn_vjp.d_a, b_tok, ctx, fa));
                    d_xn1 = add_vec_sh(&d_xn1, &gdn.b_proj.bwd_m61(&gdn_vjp.d_b, b_tok, ctx, fa));
                    let (gdn_qkv_g, gdn_z_g) = {
                        let lm = &mut step_masks[l];
                        let has_qkv = lm.gdn_qkv.is_some() && res_qkv.is_some();
                        let has_z = lm.gdn_z.is_some() && res_z.is_some();
                        let mut ms: Vec<&mut MaskedAdapterPair> = Vec::with_capacity(2);
                        let mut rs: Vec<&LoraForwardResidual> = Vec::with_capacity(2);
                        let mut dys: Vec<&[Sh]> = Vec::with_capacity(2);
                        if has_qkv {
                            ms.push(lm.gdn_qkv.as_mut().unwrap());
                            rs.push(res_qkv.as_ref().unwrap());
                            dys.push(&d_qkv);
                        }
                        if has_z {
                            ms.push(lm.gdn_z.as_mut().unwrap());
                            rs.push(res_z.as_ref().unwrap());
                            dys.push(&d_z);
                        }
                        let mut outs = LoraAdapterM61::optic_vjp_many(&mut ms, &rs, &dys, ctx, fa).into_iter();
                        let qg = if has_qkv {
                            let v = outs.next().unwrap();
                            add_vec_sh_assign(&mut d_xn1, &v.dx);
                            Some(AdapterGradM61 { da: v.da, db: v.db })
                        } else { None };
                        let zg = if has_z {
                            let v = outs.next().unwrap();
                            add_vec_sh_assign(&mut d_xn1, &v.dx);
                            Some(AdapterGradM61 { da: v.da, db: v.db })
                        } else { None };
                        (qg, zg)
                    };
                    let dx_mix = rmsnorm_vjp_m61(x0, &gdn.ln_in, inv1, &d_xn1, b_tok, d, ctx, fa);
                    (
                        add_vec_sh(&dh1, &dx_mix),
                        LayerGradsM61 {
                            gdn_qkv: gdn_qkv_g,
                            gdn_z: gdn_z_g,
                            gdn_out: gdn_out_g,
                            attn_q: None,
                            attn_k: None,
                            attn_v: None,
                            attn_o: None,
                            mlp_gate: mlp_gate_g,
                            mlp_up: mlp_up_g,
                            mlp_down: mlp_down_g,
                        },
                    )
                }
                (
                    BaseLayer::Gqa(gqa),
                    MixerPreOutCacheM61::Gqa { x0, inv1, res_q, res_k, res_v, gqa_cache, .. },
                ) => {
                    let mut d_attn = gqa.o.bwd_m61(&dh1, b_tok, ctx, fa, ls_shift, backend)?;
                    let attn_o_g = if let (Some(ref mut m), Some(res)) = (&mut step_masks[l].attn_o, res_out_opt.as_ref()) {
                        let v = LoraAdapterM61::optic_vjp(m, res, &dh1, ctx, fa);
                        d_attn = add_vec_sh(&d_attn, &v.dx);
                        Some(AdapterGradM61 { da: v.da, db: v.db })
                    } else {
                        None
                    };
                    let geom = GqaGeom {
                        batch_seqs,
                        seq_len,
                        num_heads: base.cfg.num_attention_heads,
                        num_kv_heads: base.cfg.num_key_value_heads,
                        head_dim: base.cfg.head_dim,
                        rotary_dim: base.cfg.rotary_dim,
                        rope_theta: base.cfg.rope_theta,
                        eps: base.cfg.rms_norm_eps,
                    };
                    let (d_q, d_k, d_v) = gqa_core_vjp_m61(gqa_cache, &gqa.q_norm_w, &gqa.k_norm_w, &d_attn, geom, ctx, fa);
                    // Single stacked public transpose GEMM [q | k | v]^T!
                    let mut d_xn1 = stacked_triple_bwd_m61(
                        &gqa.q, &gqa.k, &gqa.v, &d_q, &d_k, &d_v, b_tok, ctx, fa, ls_shift, backend,
                    )?;
                    let (attn_q_g, attn_k_g, attn_v_g) = {
                        let lm = &mut step_masks[l];
                        let has_q = lm.attn_q.is_some() && res_q.is_some();
                        let has_k = lm.attn_k.is_some() && res_k.is_some();
                        let has_v = lm.attn_v.is_some() && res_v.is_some();
                        let mut ms: Vec<&mut MaskedAdapterPair> = Vec::with_capacity(3);
                        let mut rs: Vec<&LoraForwardResidual> = Vec::with_capacity(3);
                        let mut dys: Vec<&[Sh]> = Vec::with_capacity(3);
                        if has_q {
                            ms.push(lm.attn_q.as_mut().unwrap());
                            rs.push(res_q.as_ref().unwrap());
                            dys.push(&d_q);
                        }
                        if has_k {
                            ms.push(lm.attn_k.as_mut().unwrap());
                            rs.push(res_k.as_ref().unwrap());
                            dys.push(&d_k);
                        }
                        if has_v {
                            ms.push(lm.attn_v.as_mut().unwrap());
                            rs.push(res_v.as_ref().unwrap());
                            dys.push(&d_v);
                        }
                        let mut outs = LoraAdapterM61::optic_vjp_many(&mut ms, &rs, &dys, ctx, fa).into_iter();
                        let qg = if has_q {
                            let v = outs.next().unwrap();
                            add_vec_sh_assign(&mut d_xn1, &v.dx);
                            Some(AdapterGradM61 { da: v.da, db: v.db })
                        } else { None };
                        let kg = if has_k {
                            let v = outs.next().unwrap();
                            add_vec_sh_assign(&mut d_xn1, &v.dx);
                            Some(AdapterGradM61 { da: v.da, db: v.db })
                        } else { None };
                        let vg = if has_v {
                            let v = outs.next().unwrap();
                            add_vec_sh_assign(&mut d_xn1, &v.dx);
                            Some(AdapterGradM61 { da: v.da, db: v.db })
                        } else { None };
                        (qg, kg, vg)
                    };
                    let dx_mix = rmsnorm_vjp_m61(x0, &gqa.ln_in, inv1, &d_xn1, b_tok, d, ctx, fa);
                    (
                        add_vec_sh(&dh1, &dx_mix),
                        LayerGradsM61 {
                            gdn_qkv: None,
                            gdn_z: None,
                            gdn_out: None,
                            attn_q: attn_q_g,
                            attn_k: attn_k_g,
                            attn_v: attn_v_g,
                            attn_o: attn_o_g,
                            mlp_gate: mlp_gate_g,
                            mlp_up: mlp_up_g,
                            mlp_down: mlp_down_g,
                        },
                    )
                }
                _ => unreachable!(),
            };
            accum_grads[l].accum(&layer_g);
            dh = dx0;
        }
        if checkpoint == CheckpointStrategy::FullCache {
            bwd_nonlin_evals_full_cache += ctx.stats.nonlin_evals - bwd_nonlin_start;
        }
    }

    let loss_sh = if n_mb == 1 {
        total_loss_sh
    } else {
        ctx.trunc(MpcCtx::mul_pub(total_loss_sh, quant_m61(1.0 / (n_mb as f64), fa)), fa)
    };

    Ok(ForwardBackwardM61Out {
        loss_sh,
        grads: accum_grads,
        recompute_audit,
        step_masks,
        bwd_nonlin_evals_full_cache,
    })
}

/// Flatten all active `f64` gradients into `(all, dA_only, dB_only)` vectors.
pub fn flatten_grads_f64(grads: &[LayerGradsF64]) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
    let mut all = Vec::new();
    let mut da = Vec::new();
    let mut db = Vec::new();
    for lg in grads {
        for g in lg.active_refs() {
            all.extend_from_slice(&g.da);
            all.extend_from_slice(&g.db);
            da.extend_from_slice(&g.da);
            db.extend_from_slice(&g.db);
        }
    }
    (all, da, db)
}

/// Test-only client-boundary diagnostic that opens and flattens all active `M61` gradients
/// (unscaled by `2^(frac + loss_scale_shift)`) into `(all, dA_only, dB_only)`.
/// Gated under `#[cfg(test)]` so no cleartext gradient-opening helper exists on the public crate API.
#[cfg(test)]
pub(crate) fn open_grads_for_client_test(
    grads: &[LayerGradsM61],
    ctx: &MpcCtx,
    precision: PrecisionContract,
) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
    let denom = ((1u64 << precision.frac_act) as f64) * precision.loss_scale_f64();
    let mut all = Vec::new();
    let mut da = Vec::new();
    let mut db = Vec::new();
    for lg in grads {
        for g in lg.active_refs() {
            for &s in &g.da {
                let v = ctx.open_raw(s) as f64 / denom;
                all.push(v);
                da.push(v);
            }
            for &s in &g.db {
                let v = ctx.open_raw(s) as f64 / denom;
                all.push(v);
                db.push(v);
            }
        }
    }
    (all, da, db)
}

/// Cosine similarity between two equal-length vectors.
pub fn cosine_similarity(a: &[f64], b: &[f64]) -> f64 {
    assert_eq!(a.len(), b.len());
    let (mut dot, mut na, mut nb) = (0.0, 0.0, 0.0);
    for (&x, &y) in a.iter().zip(b) {
        dot += x * y;
        na += x * x;
        nb += y * y;
    }
    if na == 0.0 || nb == 0.0 {
        0.0
    } else {
        dot / (na.sqrt() * nb.sqrt())
    }
}
