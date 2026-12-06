// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Confidential Ternary Bonsai 2.5 (`2B` / `27B`) rank-`r` LoRA fine-tuning engine:
//! - [`m61`]: Mersenne-61 (`p = 2^61 - 1`) 3-party additive sharing, fixed-point precision contract
//!   (`F = 18, S = 12, F_master = 30`), shared-mask matrix Beaver triples, and overflow-audited nonlinearities.
//! - [`public_bwd`]: Self-adjoint Walsh-Hadamard (`H_512` / `H_1024`) + `g128` public-transpose GEMM backends:
//!   [`ClearRefTrainBackend`], [`SprayedDropletTrainBackend`] (`DRGBRTH1` `M31` + `INT12` dynamic scaling +
//!   private Freivalds Byzantine rejection), and [`SingleKskMultiAStreamTrainBackend`] (single-`ksk` multi-`A_r`
//!   over 58-bit Proth `Q_STREAM`).
//! - [`lora_optic`]: Shared-mask private rank-`r` LoRA bidirectional monoidal optic (`fwd` + `2`-round `vjp`)
//!   with step-level mask amortization across microbatches and `SlimMixer` / `FullMixer` / `AllLinear` profiles.
//! - [`vjp`]: Zero-transcendental `M61` backward VJPs (overflow-free normalized `RMSNorm`/`L2Norm`, `SwiGLU`,
//!   `Gated RMSNorm`, anti-causal `Conv1D`, and full `GQA` softmax + partial `RoPE`).
//! - [`gdn_wy_vjp`]: Division-free `W = 16 / 32` WY-chunked `Gated-DeltaNet` recurrence VJP (`dg_t = <G_tilde_t, S_tilde_t>_F`).
//! - [`checkpoint`]: Strategy `B2` `(x0, h1)` and `B1` `x0`-only activation checkpointing + 2B/27B cost model.
//! - [`optim`]: Scale-invariant `M61` `AdamW`, `SGD + Momentum + LoRA+`, and unscaled direct thin `r x r` `LoRA-Muon`.
//! - [`trainer`]: End-to-end hybrid `GDN + GQA + SwiGLU` confidential LoRA training runner.

pub mod checkpoint;
pub mod gdn_wy_vjp;
pub mod lora_optic;
pub mod m61;
pub mod optim;
pub mod public_bwd;
pub mod trainer;
pub mod vjp;

pub use checkpoint::{CheckpointStrategy, CheckpointingCostModel, RecomputeAudit};
pub use gdn_wy_vjp::{
    gdn_gates_fwd_f64, gdn_gates_fwd_m61, gdn_recurrence_fwd_f64, gdn_recurrence_fwd_m61, gdn_recurrence_vjp_f64,
    gdn_recurrence_vjp_m61, gdn_wy_chunk_parallel_head_f64, GdnGeom, GdnRecurrentCacheF64, GdnRecurrentCacheM61,
    GdnVjpOutF64, GdnVjpOutM61,
};
pub use lora_optic::{
    LoraAdapterF64, LoraAdapterM61, LoraBudgetSummary, LoraForwardResidual, LoraProfile, LoraVjpOutput,
    MaskedAdapterPair,
};
pub use m61::{
    DetRng, MaskedMatrix, MpcCtx, MpcStats, PrecisionContract, Sh3, DEFAULT_FRAC_ACT, DEFAULT_FRAC_MASTER,
    DEFAULT_LOSS_SCALE_SHIFT, M61,
};
pub use optim::{
    AdapterGradF64, AdapterGradM61, AdamWOracleF64, M61LoraOptimizer, M61OptimizerConfig,
};
pub use public_bwd::{
    signed_fwht_adjoint_f64, signed_fwht_sh3, stacked_pair_bwd_m61, stacked_pair_fwd_m61, stacked_triple_bwd_m61,
    stacked_triple_fwd_m61, ClearRefTrainBackend, PublicBackendStats, PublicDenseProj, PublicGemmTrainBackend,
    PublicTernaryProj, SingleKskMultiAStreamTrainBackend, SprayedConfig, SprayedDropletTrainBackend, M31_SAFE_RANGE,
};
pub use trainer::{
    cosine_similarity, flatten_grads_f64, flatten_grads_m61, forward_backward_f64, forward_backward_m61, BaseLayer,
    BonsaiBaseTrunk, ForwardBackwardM61Out, GdnBaseLayer, GqaBaseLayer, LayerGradsF64, LayerGradsM61, LayerLoraF64,
    LayerLoraM61, MlpBase, StepLayerMasks,
};
pub use vjp::{
    conv1d_silu_fwd_f64, conv1d_silu_fwd_m61, conv1d_silu_vjp_f64, conv1d_silu_vjp_m61, cross_entropy_fwd_bwd_f64,
    cross_entropy_fwd_bwd_m61, gated_rmsnorm_fwd_f64, gated_rmsnorm_fwd_m61, gated_rmsnorm_vjp_f64,
    gated_rmsnorm_vjp_m61, gqa_core_fwd_f64, gqa_core_fwd_m61, gqa_core_vjp_f64, gqa_core_vjp_m61,
    l2norm_heads_fwd_f64, l2norm_heads_fwd_m61, l2norm_heads_vjp_f64, l2norm_heads_vjp_m61, rmsnorm_fwd_f64,
    rmsnorm_fwd_m61, rmsnorm_vjp_f64, rmsnorm_vjp_m61, swiglu_fwd_f64, swiglu_fwd_m61, swiglu_vjp_f64,
    swiglu_vjp_m61, GqaCacheF64, GqaCacheM61, GqaGeom, RopeTable,
};

#[cfg(test)]
mod tests {
    use super::*;
    use bonsai_model::BonsaiConfig;
    use dark_pouw::stream_reinspire::StreamParams;

    /// Fast 2-layer hybrid GDN (3:1 value:key heads) + GQA (2:1 heads + partial RoPE) + SwiGLU config.
    fn hybrid_micro_config() -> BonsaiConfig {
        BonsaiConfig {
            name: "Bonsai-Hybrid-Micro".into(),
            num_layers: 2,
            full_attention_interval: 2, // layer 0 = GDN, layer 1 = GQA
            hidden_size: 32,
            intermediate_size: 64,
            vocab_size: 32,
            tie_word_embeddings: false,
            rms_norm_eps: 1e-5,
            hadamard_block: 16,
            group_size: 16,
            linear_num_key_heads: 2,
            linear_num_value_heads: 6, // exact 3:1 GDN head ratio!
            linear_head_dim: 8,
            linear_conv_kernel_dim: 4,
            num_attention_heads: 4,
            num_key_value_heads: 2, // 2:1 GQA ratio!
            head_dim: 16,
            rotary_dim: 8,
            rope_theta: 1e7,
            mtp: None,
        }
    }

    fn synth_dataset(vocab: usize, num_mb: usize, batch_seqs: usize, seq_len: usize, seed: u64) -> Vec<(Vec<usize>, Vec<usize>)> {
        let mut rng = DetRng::new(seed);
        let b_tok = batch_seqs * seq_len;
        (0..num_mb)
            .map(|_| {
                let mut toks = vec![0usize; b_tok];
                let mut tgts = vec![0usize; b_tok];
                for s in 0..batch_seqs {
                    let base = (rng.next_u64() as usize) % vocab;
                    for t in 0..seq_len {
                        let tok = (base + t * 3 + (s * 7)) % vocab;
                        let nxt = (tok * 5 + 3 + (t % 4)) % vocab;
                        toks[s * seq_len + t] = tok;
                        tgts[s * seq_len + t] = nxt;
                    }
                }
                (toks, tgts)
            })
            .collect()
    }

    fn init_loras_f64(cfg: &BonsaiConfig, profile: LoraProfile, rank: usize, seed: u64) -> Vec<LayerLoraF64> {
        let mut rng = DetRng::new(seed);
        (0..cfg.num_layers)
            .map(|l| LayerLoraF64::init_for_layer(cfg, cfg.layer_kind(l), profile, rank, 1.0, &mut rng))
            .collect()
    }

    // -----------------------------------------------------------------------------------------------------
    // Test 1: Central Finite-Difference Gradient Check (rel_err < 1e-5) Across EVERY GDN + GQA + SwiGLU +
    //         Conv1D + Norm + RoPE Sub-Block!
    // -----------------------------------------------------------------------------------------------------
    #[test]
    fn finite_difference_gradient_check_hybrid_gdn_gqa_swiglu_conv1d_norm() {
        let cfg = hybrid_micro_config();
        let base = BonsaiBaseTrunk::random(cfg.clone(), 12, 0x1001);
        let mut loras = init_loras_f64(&cfg, LoraProfile::AllLinear, 4, 0x2002);
        // Non-zero B so both dA and dB are non-trivial across all 13 active adapters in layers 0 (GDN) & 1 (GQA).
        let mut rng = DetRng::new(0x3003);
        for ll in &mut loras {
            for ad in ll.active_muts() {
                for b in &mut ad.b {
                    *b = rng.normal_f64() * 0.08;
                }
            }
        }
        let ds = synth_dataset(cfg.vocab_size, 2, 1, 8, 0x4004);
        let mbs: Vec<(&[usize], &[usize])> = ds.iter().map(|(x, y)| (x.as_slice(), y.as_slice())).collect();

        let (_loss, analytic_grads) = forward_backward_f64(&base, &loras, &mbs, 1, 8, 4);
        let eps = 1e-6;
        let mut max_rel_err = 0.0f64;
        let mut checked = 0usize;

        for l in 0..cfg.num_layers {
            let n_ad = loras[l].active_refs().len();
            for ad_idx in 0..n_ad {
                let g_a = analytic_grads[l].active_refs()[ad_idx].da.clone();
                let g_b = analytic_grads[l].active_refs()[ad_idx].db.clone();
                // Pick 3 coordinates each from A and B with non-tiny gradients
                let mut a_indices: Vec<usize> = (0..g_a.len()).collect();
                a_indices.sort_by(|&i, &j| g_a[j].abs().partial_cmp(&g_a[i].abs()).unwrap());
                for &idx in a_indices.iter().take(3) {
                    let orig = loras[l].active_refs()[ad_idx].a[idx];
                    loras[l].active_muts()[ad_idx].a[idx] = orig + eps;
                    let (lp, _) = forward_backward_f64(&base, &loras, &mbs, 1, 8, 4);
                    loras[l].active_muts()[ad_idx].a[idx] = orig - eps;
                    let (lm, _) = forward_backward_f64(&base, &loras, &mbs, 1, 8, 4);
                    loras[l].active_muts()[ad_idx].a[idx] = orig;
                    let num = (lp - lm) / (2.0 * eps);
                    let ana = g_a[idx];
                    let rel = (ana - num).abs() / ana.abs().max(num.abs()).max(1e-7);
                    max_rel_err = max_rel_err.max(rel);
                    checked += 1;
                    assert!(
                        rel < 1e-5,
                        "FD mismatch layer={l} ad={ad_idx} A[{idx}]: ana={ana:.8e} num={num:.8e} rel={rel:.3e}"
                    );
                }

                let mut b_indices: Vec<usize> = (0..g_b.len()).collect();
                b_indices.sort_by(|&i, &j| g_b[j].abs().partial_cmp(&g_b[i].abs()).unwrap());
                for &idx in b_indices.iter().take(3) {
                    let orig = loras[l].active_refs()[ad_idx].b[idx];
                    loras[l].active_muts()[ad_idx].b[idx] = orig + eps;
                    let (lp, _) = forward_backward_f64(&base, &loras, &mbs, 1, 8, 4);
                    loras[l].active_muts()[ad_idx].b[idx] = orig - eps;
                    let (lm, _) = forward_backward_f64(&base, &loras, &mbs, 1, 8, 4);
                    loras[l].active_muts()[ad_idx].b[idx] = orig;
                    let num = (lp - lm) / (2.0 * eps);
                    let ana = g_b[idx];
                    let rel = (ana - num).abs() / ana.abs().max(num.abs()).max(1e-7);
                    max_rel_err = max_rel_err.max(rel);
                    checked += 1;
                    assert!(
                        rel < 1e-5,
                        "FD mismatch layer={l} ad={ad_idx} B[{idx}]: ana={ana:.8e} num={num:.8e} rel={rel:.3e}"
                    );
                }
            }
        }
        assert!(checked >= 78, "expected >= 78 checked params across GDN + GQA + MLP, got {checked}");
        assert!(max_rel_err < 1e-5, "max_rel_err {max_rel_err:.3e} >= 1e-5");
        println!("[T1 FD] checked={checked} params across GDN+GQA+SwiGLU+Conv1D+Norm+RoPE, max_rel_err={max_rel_err:.3e}");
    }

    // -----------------------------------------------------------------------------------------------------
    // Test 2: Bit-Exact 0 Diff Between Full-Cache, Strategy B2 (x0, h1), and Strategy B1 (x0) in M61 Shares
    //         + Structural Proof that B2 Skips BOTH out_proj/o_proj AND down_proj + 0 Backward Nonlinearities!
    // -----------------------------------------------------------------------------------------------------
    #[test]
    fn bit_exact_m61_checkpointing_full_vs_b2_vs_b1_and_zero_bwd_nonlins() {
        let cfg = hybrid_micro_config();
        let base = BonsaiBaseTrunk::random(cfg.clone(), 12, 0x5511);
        let mut loras_f64 = init_loras_f64(&cfg, LoraProfile::AllLinear, 4, 0x5522);
        let mut rng = DetRng::new(0x5533);
        for ll in &mut loras_f64 {
            for ad in ll.active_muts() {
                for b in &mut ad.b {
                    *b = rng.normal_f64() * 0.05;
                }
            }
        }
        let ds = synth_dataset(cfg.vocab_size, 2, 1, 8, 0x5544);
        let mbs: Vec<(&[usize], &[usize])> = ds.iter().map(|(x, y)| (x.as_slice(), y.as_slice())).collect();
        let prec = PrecisionContract::default(); // F=18, S=12, F_master=30

        let run_strategy = |strat: CheckpointStrategy| -> (ForwardBackwardM61Out, i64, Vec<i64>, u64) {
            let mut ctx = MpcCtx::new(0x9999, prec.frac_act);
            let loras_m61: Vec<LayerLoraM61> =
                loras_f64.iter().map(|ll| LayerLoraM61::from_f64(ll, &mut ctx, prec.frac_master)).collect();
            let mut backend = ClearRefTrainBackend::new();
            let out = forward_backward_m61(&base, &loras_m61, &mbs, 1, 8, 4, prec, strat, &mut ctx, &mut backend).unwrap();
            let loss_raw = ctx.open_raw(out.loss_sh);
            let mut raw = Vec::new();
            for lg in &out.grads {
                for g in lg.active_refs() {
                    raw.extend(g.da.iter().map(|&s| ctx.open_raw(s)));
                    raw.extend(g.db.iter().map(|&s| ctx.open_raw(s)));
                }
            }
            let ovf = ctx.audit_overflow_count();
            (out, loss_raw, raw, ovf)
        };

        let (out_full, loss_full, raw_full, ovf_full) = run_strategy(CheckpointStrategy::FullCache);
        let (out_b2, loss_b2, raw_b2, ovf_b2) = run_strategy(CheckpointStrategy::ResidualPairB2);
        let (out_b1, loss_b1, raw_b1, ovf_b1) = run_strategy(CheckpointStrategy::LayerInputB1);

        assert_eq!(ovf_full, 0);
        assert_eq!(ovf_b2, 0);
        assert_eq!(ovf_b1, 0);
        // Zero nonlinearities anywhere inside backward pass!
        assert_eq!(out_full.bwd_nonlin_evals_full_cache, 0, "backward pass must evaluate 0 nonlinearities");

        // Bit-exact M61 integer parity: 0.000e0 diff across EVERY single parameter!
        assert_eq!(raw_full.len(), raw_b2.len());
        let max_diff_b2 = raw_full.iter().zip(&raw_b2).map(|(&a, &b)| (a - b).unsigned_abs()).max().unwrap();
        let max_diff_b1 = raw_full.iter().zip(&raw_b1).map(|(&a, &b)| (a - b).unsigned_abs()).max().unwrap();
        assert_eq!(max_diff_b2, 0, "Strategy B2 must be bit-exact 0 diff vs FullCache, got max_diff={max_diff_b2}");
        assert_eq!(max_diff_b1, 0, "Strategy B1 must be bit-exact 0 diff vs FullCache, got max_diff={max_diff_b1}");
        assert_eq!(loss_full, loss_b2);
        assert_eq!(loss_full, loss_b1);

        // Structural proof: Strategy B2 skips BOTH out_proj/o_proj AND down_proj!
        assert_eq!(out_b2.recompute_audit.gdn_out_recomputed, 0, "B2 must skip GDN out_proj recompute");
        assert_eq!(out_b2.recompute_audit.gqa_o_recomputed, 0, "B2 must skip GQA o_proj recompute");
        assert_eq!(out_b2.recompute_audit.mlp_down_recomputed, 0, "B2 must skip MLP down_proj recompute");
        assert!(out_b2.recompute_audit.gdn_qkv_z_recomputed > 0);
        assert!(out_b2.recompute_audit.gqa_qkv_recomputed > 0);
        assert!(out_b2.recompute_audit.mlp_gate_up_recomputed > 0);

        // Strategy B1 skips down_proj while recomputing out_proj/o_proj
        assert_eq!(out_b1.recompute_audit.mlp_down_recomputed, 0, "B1 must skip MLP down_proj recompute");
        assert!(out_b1.recompute_audit.gdn_out_recomputed > 0);
        assert!(out_b1.recompute_audit.gqa_o_recomputed > 0);
        println!(
            "[T2 Ckpt] max_diff_B2={max_diff_b2} max_diff_B1={max_diff_b1} bwd_nonlins={} B2_recomp={:?}",
            out_full.bwd_nonlin_evals_full_cache, out_b2.recompute_audit
        );
    }

    // -----------------------------------------------------------------------------------------------------
    // Test 3: B_0 = 0 Step-2 cos(dA) > 0.9999 under F=18, S=12 + Multi-Microbatch Step Mask Amortization!
    // -----------------------------------------------------------------------------------------------------
    #[test]
    fn step2_b0_zero_init_da_cosine_gt_0_9999_and_4mb_mask_amortization() {
        let cfg = hybrid_micro_config();
        let base = BonsaiBaseTrunk::random(cfg.clone(), 12, 0x7711);
        // Standard LoRA init: B_0 = 0!
        let mut loras_f64 = init_loras_f64(&cfg, LoraProfile::AllLinear, 4, 0x7722);
        for ll in &loras_f64 {
            for ad in ll.active_refs() {
                assert!(ad.b.iter().all(|&v| v == 0.0), "B_0 must be exact zero at Step 1");
            }
        }
        // 4 microbatches per step => adapters masked ONCE and used 8 times (4 fwd + 4 bwd)!
        let ds = synth_dataset(cfg.vocab_size, 4, 1, 8, 0x7733);
        let mbs: Vec<(&[usize], &[usize])> = ds.iter().map(|(x, y)| (x.as_slice(), y.as_slice())).collect();

        // Step 1 on f64 oracle (moves B from 0 -> O(1e-3), producing tiny Step-2 dA!)
        let (_, g1_f64) = forward_backward_f64(&base, &loras_f64, &mbs, 1, 8, 4);
        let mut opt_f64 = {
            let refs: Vec<&LoraAdapterF64> = loras_f64.iter().flat_map(|l| l.active_refs()).collect();
            AdamWOracleF64::new(&refs, 1e-3, 0.01)
        };
        {
            let mut muts: Vec<&mut LoraAdapterF64> = loras_f64.iter_mut().flat_map(|l| l.active_muts()).collect();
            let grefs: Vec<&AdapterGradF64> = g1_f64.iter().flat_map(|g| g.active_refs()).collect();
            opt_f64.step_adapters(&mut muts, &grefs);
        }

        // Step 2: compare f64 oracle gradients vs M61 (F=18, S=12, F_master=30) with 4-microbatch mask amortization!
        let (_, g2_f64) = forward_backward_f64(&base, &loras_f64, &mbs, 1, 8, 4);
        let (all_f64, da_f64, db_f64) = flatten_grads_f64(&g2_f64);

        let prec = PrecisionContract::default(); // F=18, S=12, F_master=30
        let mut ctx = MpcCtx::new(0x7744, prec.frac_act);
        let loras_m61: Vec<LayerLoraM61> =
            loras_f64.iter().map(|ll| LayerLoraM61::from_f64(ll, &mut ctx, prec.frac_master)).collect();
        let mut backend = ClearRefTrainBackend::new();
        let out_m61 = forward_backward_m61(
            &base,
            &loras_m61,
            &mbs,
            1,
            8,
            4,
            prec,
            CheckpointStrategy::FullCache,
            &mut ctx,
            &mut backend,
        )
        .unwrap();
        let (all_m61, da_m61, db_m61) = flatten_grads_m61(&out_m61.grads, &ctx, prec);

        let cos_all = cosine_similarity(&all_f64, &all_m61);
        let cos_da = cosine_similarity(&da_f64, &da_m61);
        let cos_db = cosine_similarity(&db_f64, &db_m61);

        let ovf = ctx.audit_overflow_count();
        assert_eq!(ovf, 0, "F=18, S=12 must have 0 M61 overflows");
        assert!(cos_da > 0.9999, "Step-2 B_0=0 cos(dA)={cos_da:.6} must exceed 0.9999!");
        assert!(cos_db > 0.9999, "Step-2 cos(dB)={cos_db:.6} must exceed 0.9999!");
        assert!(cos_all > 0.9999, "Step-2 cos(all)={cos_all:.6} must exceed 0.9999!");
        println!(
            "[T3 Step2] F=18,S=12 cos(all)={cos_all:.6} cos(dB)={cos_db:.6} cos(dA)={cos_da:.6} ovf={ovf}"
        );

        // Verify 4-microbatch step mask amortization: every adapter masked ONCE, used 4 fwd + 4 bwd = 8 times!
        for layer_masks in &out_m61.step_masks {
            for m in layer_masks.active_refs() {
                assert_eq!(m.fwd_uses, 4, "expected 4 fwd uses per step mask opening");
                assert_eq!(m.bwd_uses, 4, "expected 4 bwd uses per step mask opening");
            }
        }
    }

    // -----------------------------------------------------------------------------------------------------
    // Test 4: Multi-Step Confidential Loss Convergence Under DRGBRTH1 M31 Spraying With Injected Byzantine
    //         Poisoners (0 Honest Workers Blamed, Final Loss Within < 0.01 of f64 Oracle) + All 3 Optimizers!
    // -----------------------------------------------------------------------------------------------------
    #[test]
    fn multistep_convergence_drgbrth1_m31_byzantine_and_all_three_optimizers() {
        let cfg = hybrid_micro_config();
        let base = BonsaiBaseTrunk::random(cfg.clone(), 1, 0x8811);
        let loras_init = init_loras_f64(&cfg, LoraProfile::AllLinear, 4, 0x8822);
        let ds = synth_dataset(cfg.vocab_size, 2, 1, 8, 0x8833);
        let mbs: Vec<(&[usize], &[usize])> = ds.iter().map(|(x, y)| (x.as_slice(), y.as_slice())).collect();
        let steps = 35usize;
        let prec = PrecisionContract::default(); // F=18, S=12, F_master=30

        // 1. f64 Oracle AdamW baseline
        let mut loras_oracle = loras_init.clone();
        let mut opt_oracle = {
            let refs: Vec<&LoraAdapterF64> = loras_oracle.iter().flat_map(|l| l.active_refs()).collect();
            AdamWOracleF64::new(&refs, 6e-3, 0.01)
        };
        let mut loss0_f64 = 0.0;
        let mut loss_final_f64 = 0.0;
        for step in 0..steps {
            let (loss, grads) = forward_backward_f64(&base, &loras_oracle, &mbs, 1, 8, 4);
            if step == 0 {
                loss0_f64 = loss;
            }
            loss_final_f64 = loss;
            let mut muts: Vec<&mut LoraAdapterF64> = loras_oracle.iter_mut().flat_map(|l| l.active_muts()).collect();
            let grefs: Vec<&AdapterGradF64> = grads.iter().flat_map(|g| g.active_refs()).collect();
            opt_oracle.step_adapters(&mut muts, &grefs);
        }
        assert!(loss_final_f64 < loss0_f64 - 1.5, "f64 oracle should converge strongly: {loss0_f64} -> {loss_final_f64}");

        // 2. Confidential M61 + DRGBRTH1 M31 Spraying (25% stragglers, 10% Byzantine poisoners!) + Strategy B2 + AdamW
        let mut ctx_spray = MpcCtx::new(0x8844, prec.frac_act);
        let mut loras_spray: Vec<LayerLoraM61> =
            loras_init.iter().map(|ll| LayerLoraM61::from_f64(ll, &mut ctx_spray, prec.frac_master)).collect();
        let mut opt_spray = {
            let refs: Vec<&LoraAdapterM61> = loras_spray.iter().flat_map(|l| l.active_refs()).collect();
            M61LoraOptimizer::new(M61OptimizerConfig::adamw(6e-3, 0.01), prec, &refs, &mut ctx_spray)
        };
        let mut spray_backend = SprayedDropletTrainBackend::new(SprayedConfig {
            ramp_t: 2,
            drop_rate: 0.25,
            byzantine_rate: 0.10,
            target_int_bits: 12,
            seed: 0xBEEF_1337,
        });
        let mut loss_final_spray = 0.0;
        for _step in 0..steps {
            let out = forward_backward_m61(
                &base,
                &loras_spray,
                &mbs,
                1,
                8,
                4,
                prec,
                CheckpointStrategy::ResidualPairB2,
                &mut ctx_spray,
                &mut spray_backend,
            )
            .unwrap();
            loss_final_spray = ctx_spray.open_f64(out.loss_sh, prec.frac_act);
            let mut muts: Vec<&mut LoraAdapterM61> = loras_spray.iter_mut().flat_map(|l| l.active_muts()).collect();
            let grefs: Vec<&AdapterGradM61> = out.grads.iter().flat_map(|g| g.active_refs()).collect();
            opt_spray.step_adapters(&mut muts, &grefs, &mut ctx_spray);
        }

        let gap = (loss_final_spray - loss_final_f64).abs();
        let ovf_spray = ctx_spray.audit_overflow_count();
        assert_eq!(ovf_spray, 0, "0 M61 overflows under DRGBRTH1 AdamW");
        assert_eq!(spray_backend.stats.spray_honest_blamed, 0, "0 honest workers blamed");
        assert_eq!(spray_backend.stats.m31_range_violations, 0, "0 M31 range violations");
        assert!(
            spray_backend.stats.spray_poisoners_caught > 100,
            "expected > 100 Byzantine poisoners caught, got {}",
            spray_backend.stats.spray_poisoners_caught
        );
        assert!(
            gap < 0.01,
            "DRGBRTH1 M31 loss ({loss_final_spray:.4}) must match f64 oracle ({loss_final_f64:.4}) within < 0.01 (gap={gap:.5})"
        );

        // 3. Confidential M61 SGD + Momentum + LoRA+ (1 round, 0 InvSqrts!)
        let mut ctx_sgd = MpcCtx::new(0x8855, prec.frac_act);
        let mut loras_sgd: Vec<LayerLoraM61> =
            loras_init.iter().map(|ll| LayerLoraM61::from_f64(ll, &mut ctx_sgd, prec.frac_master)).collect();
        let mut opt_sgd = {
            let refs: Vec<&LoraAdapterM61> = loras_sgd.iter().flat_map(|l| l.active_refs()).collect();
            M61LoraOptimizer::new(M61OptimizerConfig::sgd_lora_plus(0.15, 8.0, 0.9, 0.01), prec, &refs, &mut ctx_sgd)
        };
        let mut clear_sgd = ClearRefTrainBackend::new();
        let mut loss0_sgd = 0.0;
        let mut loss_final_sgd = 0.0;
        let mut opt_inv_sqrt_total = 0u64;
        for step in 0..steps {
            let out = forward_backward_m61(
                &base,
                &loras_sgd,
                &mbs,
                1,
                8,
                4,
                prec,
                CheckpointStrategy::ResidualPairB2,
                &mut ctx_sgd,
                &mut clear_sgd,
            )
            .unwrap();
            let loss_val = ctx_sgd.open_f64(out.loss_sh, prec.frac_act);
            if step == 0 {
                loss0_sgd = loss_val;
            }
            loss_final_sgd = loss_val;
            let inv_before = ctx_sgd.stats.inv_sqrt_calls;
            let mut muts: Vec<&mut LoraAdapterM61> = loras_sgd.iter_mut().flat_map(|l| l.active_muts()).collect();
            let grefs: Vec<&AdapterGradM61> = out.grads.iter().flat_map(|g| g.active_refs()).collect();
            opt_sgd.step_adapters(&mut muts, &grefs, &mut ctx_sgd);
            opt_inv_sqrt_total += ctx_sgd.stats.inv_sqrt_calls - inv_before;
        }
        assert_eq!(opt_inv_sqrt_total, 0, "SGD+Mom+LoRA+ must execute 0 InvSqrt calls");
        assert_eq!(ctx_sgd.audit_overflow_count(), 0);
        assert!(loss_final_sgd < loss0_sgd - 1.0, "SGD+Mom+LoRA+ must converge strongly: {loss0_sgd} -> {loss_final_sgd}");

        // 4. Confidential M61 Unscaled Direct Thin r x r LoRA-Muon (0 Gram 2^(2S) overflows!)
        let mut ctx_muon = MpcCtx::new(0x8866, prec.frac_act);
        let mut loras_muon: Vec<LayerLoraM61> =
            loras_init.iter().map(|ll| LayerLoraM61::from_f64(ll, &mut ctx_muon, prec.frac_master)).collect();
        let num_adapters: u64 = loras_muon.iter().map(|l| l.active_refs().len() as u64).sum();
        let mut opt_muon = {
            let refs: Vec<&LoraAdapterM61> = loras_muon.iter().flat_map(|l| l.active_refs()).collect();
            M61LoraOptimizer::new(M61OptimizerConfig::thin_lora_muon(1.5e-2, 3.0e-2, 0.9, 0.01), prec, &refs, &mut ctx_muon)
        };
        let mut clear_muon = ClearRefTrainBackend::new();
        let mut loss0_muon = 0.0;
        let mut loss_final_muon = 0.0;
        let mut muon_inv_sqrts_per_step = 0u64;
        for step in 0..steps {
            let out = forward_backward_m61(
                &base,
                &loras_muon,
                &mbs,
                1,
                8,
                4,
                prec,
                CheckpointStrategy::ResidualPairB2,
                &mut ctx_muon,
                &mut clear_muon,
            )
            .unwrap();
            let loss_val = ctx_muon.open_f64(out.loss_sh, prec.frac_act);
            if step == 0 {
                loss0_muon = loss_val;
            }
            loss_final_muon = loss_val;
            let inv_before = ctx_muon.stats.inv_sqrt_calls;
            let mut muts: Vec<&mut LoraAdapterM61> = loras_muon.iter_mut().flat_map(|l| l.active_muts()).collect();
            let grefs: Vec<&AdapterGradM61> = out.grads.iter().flat_map(|g| g.active_refs()).collect();
            opt_muon.step_adapters(&mut muts, &grefs, &mut ctx_muon);
            muon_inv_sqrts_per_step = ctx_muon.stats.inv_sqrt_calls - inv_before;
        }
        let ovf_muon = ctx_muon.audit_overflow_count();
        assert_eq!(ovf_muon, 0, "Fixed Thin LoRA-Muon must have 0 M61 overflows!");
        assert_eq!(
            muon_inv_sqrts_per_step,
            2 * num_adapters,
            "Thin LoRA-Muon must use exactly 2 scalar InvSqrts per LoRA adapter (A and B)"
        );
        assert!(
            loss_final_muon < loss0_muon - 0.5,
            "Thin LoRA-Muon must converge cleanly without blowup: {loss0_muon} -> {loss_final_muon}"
        );
        println!(
            "[T4 Conv] f64={loss0_f64:.4}->{loss_final_f64:.4} | DRGBRTH1_AdamW={loss_final_spray:.4} (gap={gap:.5}, poisonCaught={}, honestBlamed={}, ovf={ovf_spray}) | SGD+LoRA+={loss_final_sgd:.4} (invSqrt={opt_inv_sqrt_total}) | ThinMuon={loss_final_muon:.4} (invSqrt/step={muon_inv_sqrts_per_step}, ovf={ovf_muon})",
            spray_backend.stats.spray_poisoners_caught,
            spray_backend.stats.spray_honest_blamed,
        );
    }

    // -----------------------------------------------------------------------------------------------------
    // Test 5: Regression Tests — Near-Zero ||x|| -> 0 RMSNorm & L2Norm VJP (0 Overflows!) +
    //         Division-Free GDN VJP at alpha_t == 0 + WY Parallel Equivalence!
    // -----------------------------------------------------------------------------------------------------
    #[test]
    fn near_zero_rmsnorm_l2norm_zero_overflow_and_alpha_zero_gdn_vjp() {
        let prec = PrecisionContract::default(); // F=18, S=12
        let mut ctx = MpcCtx::new(0xAAAA, prec.frac_act);
        let d = 64;
        let eps = 1e-5;
        let w = vec![1.0; d];

        // Adversarial near-zero activations ||x|| -> 0 (where textbook s^3 ~ 2^25 wraps M61!)
        for scale_x in [1e-4, 1e-5, 0.0] {
            let x_f64: Vec<f64> = (0..d).map(|i| if i % 2 == 0 { scale_x } else { -scale_x }).collect();
            let dy_f64: Vec<f64> = (0..d).map(|i| ((i as f64) * 0.13 - 2.0) * 16.0).collect(); // loss-scaled cotangent!
            let x_sh: Vec<Sh3> = x_f64.iter().map(|&v| ctx.share_f64(v, prec.frac_act)).collect();
            let dy_sh: Vec<Sh3> = dy_f64.iter().map(|&v| ctx.share_f64(v, prec.frac_act)).collect();

            let (_, inv_sh) = rmsnorm_fwd_m61(&x_sh, &w, 1, d, eps, &mut ctx, prec.frac_act);
            let nonlin_before = ctx.stats.nonlin_evals;
            let dx_sh = rmsnorm_vjp_m61(&x_sh, &w, &inv_sh, &dy_sh, 1, d, &mut ctx, prec.frac_act);
            assert_eq!(ctx.stats.nonlin_evals, nonlin_before, "RMSNorm VJP must execute 0 nonlinearities");
            assert_eq!(ctx.audit_overflow_count(), 0, "normalized RMSNorm VJP must have 0 overflows at ||x||={scale_x}");

            let (_, inv_f64) = rmsnorm_fwd_f64(&x_f64, &w, 1, d, eps);
            let dx_f64 = rmsnorm_vjp_f64(&x_f64, &w, &inv_f64, &dy_f64, 1, d);
            let dx_got: Vec<f64> = dx_sh.iter().map(|&s| ctx.open_f64(s, prec.frac_act)).collect();
            assert!(cosine_similarity(&dx_f64, &dx_got) > 0.999, "near-zero RMSNorm VJP parity failed at scale={scale_x}");

            // Same near-zero check on per-head L2Norm VJP
            let (_, l2_inv_sh) = l2norm_heads_fwd_m61(&x_sh, 1, 4, 16, 0.25, eps, &mut ctx, prec.frac_act);
            let l2_dx_sh = l2norm_heads_vjp_m61(&x_sh, &l2_inv_sh, &dy_sh, 1, 4, 16, 0.25, &mut ctx, prec.frac_act);
            assert_eq!(ctx.audit_overflow_count(), 0, "normalized L2Norm VJP must have 0 overflows at ||x||={scale_x}");
            let (_, l2_inv_f64) = l2norm_heads_fwd_f64(&x_f64, 1, 4, 16, 0.25, eps);
            let l2_dx_f64 = l2norm_heads_vjp_f64(&x_f64, &l2_inv_f64, &dy_f64, 1, 4, 16, 0.25);
            let l2_dx_got: Vec<f64> = l2_dx_sh.iter().map(|&s| ctx.open_f64(s, prec.frac_act)).collect();
            assert!(cosine_similarity(&l2_dx_f64, &l2_dx_got) > 0.999);
        }

        // Division-free GDN recurrence VJP at exact alpha_t == 0.0 (hard memory reset)!
        let g = GdnGeom { batch_seqs: 1, seq_len: 8, nk: 2, nv: 6, hd: 8, chunk_w: 4 };
        let mut rng = DetRng::new(0xBBBB);
        let q: Vec<f64> = (0..g.b_tok() * g.key_dim()).map(|_| rng.normal_f64() * 0.3).collect();
        let k: Vec<f64> = (0..g.b_tok() * g.key_dim()).map(|_| rng.normal_f64() * 0.3).collect();
        let v: Vec<f64> = (0..g.b_tok() * g.val_dim()).map(|_| rng.normal_f64() * 0.3).collect();
        let beta: Vec<f64> = (0..g.b_tok() * g.nv).map(|_| 0.2 + 0.6 * rng.uniform_f64()).collect();
        let mut alpha: Vec<f64> = (0..g.b_tok() * g.nv).map(|_| 0.5 + 0.4 * rng.uniform_f64()).collect();
        // Inject exact alpha_t = 0.0 hard resets on step t = 3 and t = 6!
        for h in 0..g.nv {
            alpha[3 * g.nv + h] = 0.0;
            alpha[6 * g.nv + h] = 0.0;
        }
        let sig_a = vec![0.5; g.b_tok() * g.nv];
        let a_log = vec![-0.5; g.nv];
        let d_core: Vec<f64> = (0..g.b_tok() * g.val_dim()).map(|_| rng.normal_f64() * 0.5).collect();

        let (core_f64, cache_f64) = gdn_recurrence_fwd_f64(&q, &k, &v, &beta, &alpha, &sig_a, g);
        let vjp_f64 = gdn_recurrence_vjp_f64(&q, &k, &v, &cache_f64, &a_log, &d_core, g);
        assert!(vjp_f64.d_a.iter().all(|x| x.is_finite()), "f64 d_a must be finite at alpha_t == 0");
        for h in 0..g.nv {
            assert_eq!(vjp_f64.d_a[3 * g.nv + h], 0.0, "dg_t = <G_tilde, alpha*S> == 0 identically at alpha_t == 0");
            assert_eq!(vjp_f64.d_a[6 * g.nv + h], 0.0);
        }

        // Verify explicit WY-chunked parallel block operator matches sequential recurrence identically even at alpha == 0!
        let mut s_start = vec![0.0; g.hd * g.hd];
        for (i, v_s) in s_start.iter_mut().enumerate() {
            *v_s = ((i as f64) * 0.17).sin() * 0.2;
        }
        let w = 4usize;
        let q0: Vec<f64> = (0..w).flat_map(|t| q[t * g.key_dim()..t * g.key_dim() + g.hd].iter().copied()).collect();
        let k0: Vec<f64> = (0..w).flat_map(|t| k[t * g.key_dim()..t * g.key_dim() + g.hd].iter().copied()).collect();
        let v0: Vec<f64> = (0..w).flat_map(|t| v[t * g.val_dim()..t * g.val_dim() + g.hd].iter().copied()).collect();
        let b0: Vec<f64> = (0..w).map(|t| beta[t * g.nv]).collect();
        let a0: Vec<f64> = (0..w).map(|t| alpha[t * g.nv]).collect();
        let (wy_out, wy_s_end) = gdn_wy_chunk_parallel_head_f64(&s_start, &q0, &k0, &v0, &b0, &a0, w, g.hd);
        // Compare against sequential step-by-step from the same s_start
        let mut st = s_start.clone();
        let mut seq_out = vec![0.0; w * g.hd];
        for t in 0..w {
            for x in &mut st {
                *x *= a0[t];
            }
            let mut kv = vec![0.0; g.hd];
            for i in 0..g.hd {
                for j in 0..g.hd {
                    kv[j] += st[i * g.hd + j] * k0[t * g.hd + i];
                }
            }
            for i in 0..g.hd {
                for j in 0..g.hd {
                    st[i * g.hd + j] += k0[t * g.hd + i] * b0[t] * (v0[t * g.hd + j] - kv[j]);
                }
            }
            for j in 0..g.hd {
                for i in 0..g.hd {
                    seq_out[t * g.hd + j] += st[i * g.hd + j] * q0[t * g.hd + i];
                }
            }
        }
        let max_wy_o = wy_out.iter().zip(&seq_out).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
        let max_wy_s = wy_s_end.iter().zip(&st).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
        assert!(max_wy_o < 1e-12, "WY parallel output mismatch: {max_wy_o}");
        assert!(max_wy_s < 1e-12, "WY parallel state mismatch: {max_wy_s}");

        // Same alpha_t == 0 test in M61 shares: 0 overflows, 0 backward nonlinearities!
        let q_sh: Vec<Sh3> = q.iter().map(|&x| ctx.share_f64(x, prec.frac_act)).collect();
        let k_sh: Vec<Sh3> = k.iter().map(|&x| ctx.share_f64(x, prec.frac_act)).collect();
        let v_sh: Vec<Sh3> = v.iter().map(|&x| ctx.share_f64(x, prec.frac_act)).collect();
        let b_sh: Vec<Sh3> = beta.iter().map(|&x| ctx.share_f64(x, prec.frac_act)).collect();
        let a_sh: Vec<Sh3> = alpha.iter().map(|&x| ctx.share_f64(x, prec.frac_act)).collect();
        let sa_sh: Vec<Sh3> = sig_a.iter().map(|&x| ctx.share_f64(x, prec.frac_act)).collect();
        let dc_sh: Vec<Sh3> = d_core.iter().map(|&x| ctx.share_f64(x, prec.frac_act)).collect();
        let (core_sh, cache_sh) = gdn_recurrence_fwd_m61(&q_sh, &k_sh, &v_sh, &b_sh, &a_sh, &sa_sh, g, &mut ctx, prec.frac_act);
        let nl0 = ctx.stats.nonlin_evals;
        let vjp_sh = gdn_recurrence_vjp_m61(&q_sh, &k_sh, &v_sh, &cache_sh, &a_log, &dc_sh, g, &mut ctx, prec.frac_act);
        assert_eq!(ctx.stats.nonlin_evals, nl0, "GDN VJP must use 0 backward nonlinearities");
        assert_eq!(ctx.audit_overflow_count(), 0);
        let core_got: Vec<f64> = core_sh.iter().map(|&s| ctx.open_f64(s, prec.frac_act)).collect();
        assert!(cosine_similarity(&core_f64, &core_got) > 0.9999);
        for h in 0..g.nv {
            assert_eq!(ctx.open_raw(vjp_sh.d_a[3 * g.nv + h]), 0);
            assert_eq!(ctx.open_raw(vjp_sh.d_a[6 * g.nv + h]), 0);
        }
    }

    // -----------------------------------------------------------------------------------------------------
    // Test 6: Self-Adjoint Hadamard H_512 (2B) & H_1024 (27B) + g128 Public-Transpose Exact Adjoint,
    //         Single-ksk Multi-A_r 58-bit Q_STREAM Backend, & Exact 27B/2B/Tiny Profile Budgets!
    // -----------------------------------------------------------------------------------------------------
    #[test]
    fn self_adjoint_h512_h1024_g128_and_single_ksk_multi_a_q_stream_and_27b_budgets() {
        let mut rng = DetRng::new(0xC0DE);
        // 1. Verify exact adjoint <W x, g> == <x, W^T g> for BOTH H_512 (2B) and H_1024 (27B) with g128 scales!
        for (hb, k, n) in [(512usize, 512usize, 64usize), (1024usize, 1024usize, 64usize)] {
            let proj = PublicTernaryProj::random(hb as u64, n, k, hb, 128, 0.04, 12, &mut rng);
            let b = 2;
            let x: Vec<f64> = (0..b * k).map(|_| rng.normal_f64() * 0.5).collect();
            let g: Vec<f64> = (0..b * n).map(|_| rng.normal_f64() * 0.5).collect();
            let y = proj.fwd_f64(&x, b);
            let dx = proj.bwd_f64(&g, b);
            let lhs: f64 = y.iter().zip(&g).map(|(a, b)| a * b).sum();
            let rhs: f64 = x.iter().zip(&dx).map(|(a, b)| a * b).sum();
            assert!((lhs - rhs).abs() < 1e-11, "H_{hb} g128 adjoint mismatch: lhs={lhs} rhs={rhs}");

            // Also verify M61 ClearRef matches f64 oracle for H_512 & H_1024!
            let mut ctx = MpcCtx::new(0xD00D + hb as u64, 18);
            let mut backend = ClearRefTrainBackend::new();
            let x_sh: Vec<Sh3> = x.iter().map(|&v| ctx.share_f64(v, 18)).collect();
            let g_sh: Vec<Sh3> = g.iter().map(|&v| ctx.share_f64(v, 18)).collect();
            let y_sh = proj.fwd_m61(&x_sh, b, &mut ctx, 18, &mut backend).unwrap();
            let dx_sh = proj.bwd_m61(&g_sh, b, &mut ctx, 18, 0, &mut backend).unwrap();
            let y_got: Vec<f64> = y_sh.iter().map(|&s| ctx.open_f64(s, 18)).collect();
            let dx_got: Vec<f64> = dx_sh.iter().map(|&s| ctx.open_f64(s, 18)).collect();
            assert!(cosine_similarity(&y, &y_got) > 0.99999, "H_{hb} fwd M61 mismatch");
            assert!(cosine_similarity(&dx, &dx_got) > 0.99999, "H_{hb} bwd M61 mismatch");
            assert_eq!(ctx.audit_overflow_count(), 0);
        }

        // 2. Verify SingleKskMultiAStreamTrainBackend over 58-bit Proth Q_STREAM:
        //    - ksk_count == 1 regardless of microbatch rows B = 8;
        //    - Flat (row, col) packing runs 1 Horner chain for B=8, N=8, n=64 (8x fewer chains than naive multi-ksk!);
        //    - Exact integer recovery AND pre-decrypt tamper rejection (sk_reads_on_tamper == 0).
        let stream_params = StreamParams::insecure_test(64);
        let mut stream_be = SingleKskMultiAStreamTrainBackend::new(stream_params, 0x58B0);
        assert_eq!(stream_be.stats.ksk_count, 1);
        let (b, k, n_cols) = (8usize, 32usize, 8usize);
        let x_int: Vec<i64> = (0..b * k).map(|i| ((i * 7) % 19) as i64 - 9).collect();
        let w_int: Vec<i32> = (0..k * n_cols).map(|i| ((i * 11) % 3) as i32 - 1).collect();
        let got = stream_be.eval_exact_int_matmul(1, &x_int, &w_int, b, k, n_cols).unwrap();
        for r in 0..b {
            for j in 0..n_cols {
                let want: i64 = (0..k).map(|c| x_int[r * k + c] * w_int[c * n_cols + j] as i64).sum();
                assert_eq!(got[r * n_cols + j], want, "Q_STREAM Single-ksk mismatch at ({r},{j})");
            }
        }
        assert_eq!(stream_be.stats.ksk_count, 1, "must keep exactly 1 ksk across all B rows");
        assert_eq!(stream_be.stats.horner_chains, 1, "B*N=64==n must pack into 1 Horner chain, not B=8!");
        assert_eq!(stream_be.stats.naive_multi_ksk_horner_chains, 8);

        // Tamper injection must be rejected strictly before decryption (0 sk_reads on tampered call)!
        let sk_reads_before = stream_be.stats.stream_sk_reads;
        stream_be.inject_tamper_next = true;
        assert!(stream_be.eval_exact_int_matmul(2, &x_int, &w_int, b, k, n_cols).is_err());
        assert_eq!(stream_be.stats.stream_tamper_rejected, 1);
        assert_eq!(stream_be.stats.stream_sk_reads, sk_reads_before, "secret key must never be read on tampered response");
        assert_eq!(stream_be.stats.stream_sk_reads_on_tamper, 0);

        // Verify SprayedDropletTrainBackend strictly refuses M31 range overflow (>= 2^30) instead of wrapping!
        let mut guard_be = SprayedDropletTrainBackend::new(SprayedConfig::default());
        let big_x = vec![1i64 << 20; 4 * 16];
        let big_w = vec![1i32 << 10; 16 * 4]; // bound = 16 * 2^30 >= 2^30
        assert!(guard_be.spray_exact_int_matmul(99, &big_x, &big_w, 4, 16, 4).is_err());
        assert_eq!(guard_be.stats.m31_range_violations, 1);

        // Verify SingleKskMultiAStreamTrainBackend works end-to-end inside forward_backward_m61!
        {
            let cfg_m = hybrid_micro_config();
            let base_m = BonsaiBaseTrunk::random(cfg_m.clone(), 1, 0x5801);
            let loras_f = init_loras_f64(&cfg_m, LoraProfile::SlimMixer, 4, 0x5802);
            let ds_m = synth_dataset(cfg_m.vocab_size, 1, 1, 4, 0x5803);
            let mbs_m: Vec<(&[usize], &[usize])> = ds_m.iter().map(|(x, y)| (x.as_slice(), y.as_slice())).collect();
            let prec = PrecisionContract::default();
            let mut ctx_s = MpcCtx::new(0x5804, prec.frac_act);
            let loras_s: Vec<LayerLoraM61> =
                loras_f.iter().map(|ll| LayerLoraM61::from_f64(ll, &mut ctx_s, prec.frac_master)).collect();
            let mut stream_e2e = SingleKskMultiAStreamTrainBackend::new(StreamParams::insecure_test(64), 0x5805);
            let out_s = forward_backward_m61(
                &base_m,
                &loras_s,
                &mbs_m,
                1,
                4,
                4,
                prec,
                CheckpointStrategy::FullCache,
                &mut ctx_s,
                &mut stream_e2e,
            )
            .unwrap();
            let (loss_ref, _) = forward_backward_f64(&base_m, &loras_f, &mbs_m, 1, 4, 4);
            let loss_s = ctx_s.open_f64(out_s.loss_sh, prec.frac_act);
            assert!((loss_s - loss_ref).abs() < 1e-2, "Q_STREAM e2e loss {loss_s} vs f64 {loss_ref}");
            assert_eq!(stream_e2e.stats.ksk_count, 1);
            assert!(stream_e2e.stats.horner_chains < stream_e2e.stats.naive_multi_ksk_horner_chains);
            assert_eq!(ctx_s.audit_overflow_count(), 0);
            println!(
                "[T6 Stream] Q_STREAM Single-ksk e2e loss={loss_s:.4} vs f64={loss_ref:.4} | ksk={} horner={} vs naive={} | tamperRej={} skReadsOnTamper={}",
                stream_e2e.stats.ksk_count,
                stream_e2e.stats.horner_chains,
                stream_e2e.stats.naive_multi_ksk_horner_chains,
                stream_be.stats.stream_tamper_rejected,
                stream_be.stats.stream_sk_reads_on_tamper
            );
        }

        // 3. Verify exact 27B, 2B, and tiny_test SlimMixer / AllLinear budgets & Strategy B2/B1 memory model!
        let c27 = BonsaiConfig::bonsai_27b();
        let slim27 = LoraProfile::SlimMixer.budget_for_config(&c27, 16);
        let full27 = LoraProfile::FullMixer.budget_for_config(&c27, 16);
        let all27 = LoraProfile::AllLinear.budget_for_config(&c27, 16);
        assert_eq!(slim27.trunk_params, 24_350_556_160);
        assert_eq!(slim27.lora_params, 26_476_544);
        assert_eq!(full27.lora_params, 39_583_744);
        assert_eq!(all27.lora_params, 108_789_760);

        let cm27 = CheckpointingCostModel::for_config(&c27, 256, 4, 16);
        // Active W=16 GDN chunk scratch = 16 * 48 * 128 * 128 * 8 = 100,663,296 B (~100.7 MB)
        assert_eq!(cm27.active_gdn_chunk_scratch_bytes, 100_663_296);
        // Strategy B2 (x0, h1) = 64 * 256 * 2 * 5120 * 8 = 1,342,177,280 B (~1.342 GB)
        assert_eq!(cm27.ram_b2_bytes, 1_342_177_280);
        // Strategy B1 (x0 only) = 671,088,640 B (~671 MB)
        assert_eq!(cm27.ram_b1_bytes, 671_088_640);
        assert!(cm27.b1_ram_reduction_x > 110.0, "expected >110x RAM cut for B1 on 27B");

        let c2b = BonsaiConfig::bonsai_2b();
        assert!(LoraProfile::SlimMixer.budget_for_config(&c2b, 16).lora_params > 0);
        assert!(LoraProfile::AllLinear.budget_for_config(&c2b, 16).lora_params > 0);

        let ctiny = BonsaiConfig::tiny_test();
        assert!(LoraProfile::SlimMixer.budget_for_config(&ctiny, 16).lora_params > 0);
        assert!(LoraProfile::AllLinear.budget_for_config(&ctiny, 16).lora_params > 0);
    }

    // -----------------------------------------------------------------------------------------------------
    // Test 7: Low-LR (2e-4) Error-Feedback Ablation (F_master = 30 vs F_master = F_act) + tiny_test() E2E!
    // -----------------------------------------------------------------------------------------------------
    #[test]
    fn low_lr_f_master_30_error_feedback_and_bonsai_tiny_test_slim_mixer() {
        // 1. Verify F_master = 30 eliminates low-LR cosine-tail freeze at lr = 2e-5 (where fm = 14 rounds to 0 LSB!)
        let cfg = hybrid_micro_config();
        let base = BonsaiBaseTrunk::random(cfg.clone(), 1, 0xE111);
        let mut loras_init = init_loras_f64(&cfg, LoraProfile::SlimMixer, 4, 0xE222);
        // Simulate cosine-decay tail (adapters already trained with non-zero B ~ 0.05)
        let mut rng_tail = DetRng::new(0xE229);
        for ll in &mut loras_init {
            for ad in ll.active_muts() {
                for b in &mut ad.b {
                    *b = rng_tail.normal_f64() * 0.05;
                }
            }
        }
        let ds = synth_dataset(cfg.vocab_size, 1, 1, 8, 0xE333);
        let mbs: Vec<(&[usize], &[usize])> = ds.iter().map(|(x, y)| (x.as_slice(), y.as_slice())).collect();
        let low_lr = 1e-5; // 1e-5 * 2^16 = 0.65 -> step_lr * 2^16 < 0.35 LSB (freezes fm=16), while 1e-5 * 2^30 = 10,737 LSBs!

        let mut loras_ref = loras_init.clone();
        let mut opt_ref = {
            let refs: Vec<&LoraAdapterF64> = loras_ref.iter().flat_map(|l| l.active_refs()).collect();
            AdamWOracleF64::new(&refs, low_lr, 0.0)
        };
        let mut loss0_ref = 0.0;
        let mut loss_ref = 0.0;
        for step in 0..20 {
            let (l, g) = forward_backward_f64(&base, &loras_ref, &mbs, 1, 8, 4);
            if step == 0 {
                loss0_ref = l;
            }
            loss_ref = l;
            let mut muts: Vec<&mut LoraAdapterF64> = loras_ref.iter_mut().flat_map(|l| l.active_muts()).collect();
            let grefs: Vec<&AdapterGradF64> = g.iter().flat_map(|g| g.active_refs()).collect();
            opt_ref.step_adapters(&mut muts, &grefs);
        }
        assert!(loss_ref < loss0_ref - 5e-4, "f64 oracle must decrease at lr=1e-5");

        let run_low_lr = |fm: u32| -> (f64, f64) {
            let prec = PrecisionContract::new(16, 12, fm).unwrap();
            let mut ctx = MpcCtx::new(0xE444, prec.frac_act);
            let mut loras: Vec<LayerLoraM61> =
                loras_init.iter().map(|ll| LayerLoraM61::from_f64(ll, &mut ctx, prec.frac_master)).collect();
            let mut opt = {
                let refs: Vec<&LoraAdapterM61> = loras.iter().flat_map(|l| l.active_refs()).collect();
                M61LoraOptimizer::new(M61OptimizerConfig::adamw(low_lr, 0.0), prec, &refs, &mut ctx)
            };
            let mut be = ClearRefTrainBackend::new();
            let mut first = 0.0;
            let mut last = 0.0;
            for step in 0..20 {
                let out = forward_backward_m61(
                    &base,
                    &loras,
                    &mbs,
                    1,
                    8,
                    4,
                    prec,
                    CheckpointStrategy::ResidualPairB2,
                    &mut ctx,
                    &mut be,
                )
                .unwrap();
                let loss_val = ctx.open_f64(out.loss_sh, prec.frac_act);
                if step == 0 {
                    first = loss_val;
                }
                last = loss_val;
                let mut muts: Vec<&mut LoraAdapterM61> = loras.iter_mut().flat_map(|l| l.active_muts()).collect();
                let grefs: Vec<&AdapterGradM61> = out.grads.iter().flat_map(|g| g.active_refs()).collect();
                opt.step_adapters(&mut muts, &grefs, &mut ctx);
            }
            assert_eq!(ctx.audit_overflow_count(), 0);
            (first, last)
        };
        let (first_no_ef, loss_no_ef) = run_low_lr(16);
        let (first_ef30, loss_ef30) = run_low_lr(30);
        // Without Error Feedback (fm=16), lr=1e-5 rounds below 1 LSB and freezes early steps!
        assert!((first_no_ef - loss_no_ef).abs() < 1e-4, "fm=16 should stall at lr=1e-5");
        // With F_master=30 inside the same 8B M61 share, training progresses smoothly and matches f64 oracle!
        assert!(loss_ef30 < first_ef30 - 5e-4, "F_master=30 must continue converging at lr=1e-5");
        assert!(
            (loss_ef30 - loss_ref).abs() < (loss_no_ef - loss_ref).abs() * 0.25,
            "F_master=30 ({loss_ef30:.5}) must track f64 oracle ({loss_ref:.5}) >4x tighter than stalled fm=16 ({loss_no_ef:.5})"
        );
        println!(
            "[T7 LowLR] lr=1e-5 f64={loss0_ref:.5}->{loss_ref:.5} | fm=16={first_no_ef:.5}->{loss_no_ef:.5} | F_master=30={first_ef30:.5}->{loss_ef30:.5}"
        );

        // 2. Smoke-test real BonsaiConfig::tiny_test() (4 layers = 3 GDN + 1 GQA, H_128, g128) with SlimMixer!
        let tiny = BonsaiConfig::tiny_test();
        let tiny_base = BonsaiBaseTrunk::random(tiny.clone(), 1, 0xF001);
        let tiny_loras_f64 = init_loras_f64(&tiny, LoraProfile::SlimMixer, 4, 0xF002);
        let prec = PrecisionContract::default();
        let mut ctx = MpcCtx::new(0xF003, prec.frac_act);
        let tiny_loras_m61: Vec<LayerLoraM61> =
            tiny_loras_f64.iter().map(|ll| LayerLoraM61::from_f64(ll, &mut ctx, prec.frac_master)).collect();
        let ds_tiny = synth_dataset(tiny.vocab_size, 1, 1, 4, 0xF004);
        let mbs_tiny: Vec<(&[usize], &[usize])> = ds_tiny.iter().map(|(x, y)| (x.as_slice(), y.as_slice())).collect();
        let mut be = ClearRefTrainBackend::new();
        let out = forward_backward_m61(
            &tiny_base,
            &tiny_loras_m61,
            &mbs_tiny,
            1,
            4,
            4,
            prec,
            CheckpointStrategy::ResidualPairB2,
            &mut ctx,
            &mut be,
        )
        .unwrap();
        assert_eq!(ctx.audit_overflow_count(), 0);
        let tiny_loss = ctx.open_f64(out.loss_sh, prec.frac_act);
        assert!(tiny_loss.is_finite() && tiny_loss > 0.0);
        assert_eq!(out.recompute_audit.gdn_out_recomputed, 0);
        assert_eq!(out.recompute_audit.gqa_o_recomputed, 0);
        assert_eq!(out.recompute_audit.mlp_down_recomputed, 0);
    }

    // -----------------------------------------------------------------------------------------------------
    // Test 8: Genuine Zero-open_raw MPC Primitives Exactness (trunc, bit_decompose, splines, M61<->M31 spray)
    // -----------------------------------------------------------------------------------------------------
    #[test]
    fn genuine_zero_open_raw_mpc_primitives_exactness() {
        let mut ctx = MpcCtx::new(0x1234_5678, 18);
        // 1. Exact masked truncation over positive, negative, zero, and half-way rounding edges
        for &val in &[0i64, 1, -1, 131072, -131072, 131071, -131073, 123_456_789_012, -987_654_321_098] {
            for &sh in &[1u32, 7, 18, 24] {
                let s = ctx.share_int(val as i128);
                let tr = ctx.trunc(s, sh);
                let got = ctx.open_raw(tr);
                let half = 1i128 << (sh - 1);
                let want = ((val as i128 + half).div_euclid(1i128 << sh)) as i64;
                assert_eq!(got, want, "masked trunc mismatch for val={val} shift={sh}: got={got} want={want}");
            }
        }

        // 2. Exact secret-shared comparisons & max over negative and positive values
        for &(a, b) in &[(-500i64, 500i64), (500, -500), (-1000, -1001), (0, 0), (123456, 123457)] {
            let sa = ctx.share_int(a as i128);
            let sb = ctx.share_int(b as i128);
            let lt_sh = ctx.lt_m61(sa, sb);
            let mx_sh = ctx.max_m61(sa, sb);
            let lt = ctx.open_raw(lt_sh);
            let mx = ctx.open_raw(mx_sh);
            assert_eq!(lt, if a < b { 1 } else { 0 });
            assert_eq!(mx, a.max(b));
        }

        // 3. Oblivious inv_sqrt, recip, ln, sigmoid, softplus, exp_neg accuracy vs f64
        for &v in &[0.01f64, 0.25, 1.0, 3.7, 42.5] {
            let sv = ctx.share_f64(v, 18);
            let isq_sh = ctx.inv_sqrt_m61(sv, 18);
            let isq = ctx.open_f64(isq_sh, 18);
            assert!((isq - 1.0 / v.sqrt()).abs() / (1.0 / v.sqrt()) < 2e-4, "inv_sqrt({v}): {isq}");
            let rcp_sh = ctx.recip_m61(sv, 18);
            let rcp = ctx.open_f64(rcp_sh, 18);
            assert!((rcp - 1.0 / v).abs() / (1.0 / v) < 2e-4, "recip({v}): {rcp}");
            let lnv_sh = ctx.ln_m61(sv, 18);
            let lnv = ctx.open_f64(lnv_sh, 18);
            assert!((lnv - v.ln()).abs() < 2e-4, "ln({v}): {lnv} vs {}", v.ln());
        }
        for &z in &[-10.0f64, -3.5, -0.4, 0.0, 0.7, 5.2, 11.0] {
            let sz = ctx.share_f64(z, 18);
            let sg_sh = ctx.sigmoid_m61(sz, 18);
            let sg = ctx.open_f64(sg_sh, 18);
            let want_sg = 1.0 / (1.0 + (-z).exp());
            assert!((sg - want_sg).abs() < 5e-4, "sigmoid({z}): {sg} vs {want_sg}");
            let sp_sh = ctx.softplus_m61(sz, 18);
            let sp = ctx.open_f64(sp_sh, 18);
            let want_sp = if z > 20.0 { z } else { z.exp().ln_1p() };
            assert!((sp - want_sp).abs() < 1e-3, "softplus({z}): {sp} vs {want_sp}");
        }
        for &z in &[-18.0f64, -9.3, -2.1, -0.05, 0.0] {
            let sz = ctx.share_f64(z, 18);
            let ex_sh = ctx.exp_neg_m61(sz, 18);
            let ex = ctx.open_f64(ex_sh, 18);
            let want_ex = z.exp();
            assert!((ex - want_ex).abs() < 5e-4, "exp_neg({z}): {ex} vs {want_ex}");
        }

        // 4. Share-domain M61 -> 3-party M31 -> per-party DRGBRTH1 spray -> M61 exact integer roundtrip!
        let (b, k, n) = (4usize, 16usize, 8usize);
        let x_int: Vec<i64> = (0..b * k).map(|i| ((i * 13) % 41) as i64 - 20).collect();
        let w_int: Vec<i32> = (0..k * n).map(|i| ((i * 7) % 3) as i32 - 1).collect();
        let x_sh: Vec<Sh3> = x_int.iter().map(|&v| ctx.share_int(v as i128)).collect();
        let mut spray = SprayedDropletTrainBackend::new(SprayedConfig {
            ramp_t: 2,
            drop_rate: 0.2,
            byzantine_rate: 0.1,
            target_int_bits: 12,
            seed: 0xABCD,
        });
        // pub_mag_bits = 8 <= avail_bits (10) => pub_shift = 0 => exact integer recovery through 3-party M31 spray!
        let y_sh = spray.public_gemm_m61(7, &x_sh, &w_int, b, k, n, &mut ctx, 18, 8).unwrap();
        for r in 0..b {
            for j in 0..n {
                let want: i64 = (0..k).map(|c| x_int[r * k + c] * w_int[c * n + j] as i64).sum();
                let got = ctx.open_raw(y_sh[r * n + j]);
                assert_eq!(got, want, "Share-linear M61->M31->spray->M61 mismatch at ({r},{j})");
            }
        }
        assert_eq!(ctx.audit_overflow_count(), 0);
        println!("[T8 Primitives] exact masked trunc, bit_decompose, oblivious splines/NR, and 3-party M61<->M31 spray verified!");
    }
}
