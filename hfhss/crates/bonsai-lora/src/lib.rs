// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Confidential Ternary Bonsai 2.5 (`2B` / `27B`) rank-`r` LoRA fine-tuning engine:
//! - [`m61`]: Mersenne-61 (`p = 2^61 - 1`) `(t, N, e)` Shamir sharing with grief-repellent openings (hedged
//!   quorum, `SCRAPE`, Berlekamp-Welch, blame / eviction), fixed-point precision contract
//!   (`F = 18, S = 12, F_master = 30`), shared-mask matrix Beaver triples, and overflow-audited nonlinearities.
//! - [`public_bwd`]: Self-adjoint Walsh-Hadamard (`H_512` / `H_1024`) + `g128` public-transpose GEMM backends:
//!   [`ClearRefTrainBackend`], [`SprayedDropletTrainBackend`] (`DRGBRTH1` `M31` + `INT12` dynamic scaling +
//!   private Freivalds Byzantine rejection), [`SingleKskMultiAStreamTrainBackend`] (single-`ksk` multi-`A_r`
//!   over 58-bit Proth `Q_STREAM`), and [`PackedFountainTrainBackend`] (`share-fountain` `N`-holder Packed Shamir
//!   `MuQuotientScrape` + Berlekamp-Welch + Regime B Fused Algebraic Packed `StreamReinsPIRe` + `BfvWrapLiftParams`).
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
    m61_add, m61_dot, m61_inv, m61_mul, m61_reduce128, m61_sub, BitWords, ByzantineAudit, Committee, DetRng,
    DealerAudit, FaultPlan, MaskedMatrix, MerkleStep, MpcCtx, MpcStats, OpenKind, PrecisionContract, Sh, ShQ, SignedShareAttestation, SlashReceipt, MAX_HOLDERS,
    DEFAULT_FRAC_ACT, DEFAULT_FRAC_MASTER, DEFAULT_LOSS_SCALE_SHIFT, M61,
    SIGNED_OFFSET,
};
pub use optim::{
    AdapterGradF64, AdapterGradM61, AdamWOracleF64, M61LoraOptimizer, M61OptimizerConfig,
};
pub use public_bwd::{
    signed_fwht_adjoint_f64, signed_fwht_sh, stacked_pair_bwd_m61, stacked_pair_fwd_m61, stacked_triple_bwd_m61,
    stacked_triple_fwd_m61, ClearRefTrainBackend, PackedFountainAudit, PackedFountainConfig,
    PackedFountainTrainBackend, PublicBackendStats, PublicDenseProj, PublicGemmTrainBackend, PublicTernaryProj,
    SingleKskMultiAStreamTrainBackend, SprayedConfig, SprayedDropletTrainBackend, StreamTamperMode,
    WorkerFaultInjection, CRT_SAFE_RANGE, INV_P31_A_MOD_P31_B, M31_SAFE_RANGE, P31_A, P31_B,
};
pub use trainer::{
    cosine_similarity, flatten_grads_f64, forward_backward_f64, forward_backward_m61, BaseLayer, BonsaiBaseTrunk,
    ForwardBackwardM61Out, GdnBaseLayer, GqaBaseLayer, LayerGradsF64, LayerGradsM61, LayerLoraF64, LayerLoraM61,
    MlpBase, StepLayerMasks,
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
    use dregg_id::slash::{FraudKind, FraudProofEnvelope};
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
            gdn_v_grouped: false,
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
        let (all_m61, da_m61, db_m61) = trainer::open_grads_for_client_test(&out_m61.grads, &ctx, prec);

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
        let mut spray_cfg = SprayedConfig::deterministic_for_test(0xBEEF_1337);
        spray_cfg.ramp_t = 2;
        spray_cfg.drop_rate = 0.25;
        spray_cfg.byzantine_rate = 0.10;
        let mut spray_backend = SprayedDropletTrainBackend::new(spray_cfg);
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
            let x_sh: Vec<Sh> = x_f64.iter().map(|&v| ctx.share_f64(v, prec.frac_act)).collect();
            let dy_sh: Vec<Sh> = dy_f64.iter().map(|&v| ctx.share_f64(v, prec.frac_act)).collect();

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
        let q_sh: Vec<Sh> = q.iter().map(|&x| ctx.share_f64(x, prec.frac_act)).collect();
        let k_sh: Vec<Sh> = k.iter().map(|&x| ctx.share_f64(x, prec.frac_act)).collect();
        let v_sh: Vec<Sh> = v.iter().map(|&x| ctx.share_f64(x, prec.frac_act)).collect();
        let b_sh: Vec<Sh> = beta.iter().map(|&x| ctx.share_f64(x, prec.frac_act)).collect();
        let a_sh: Vec<Sh> = alpha.iter().map(|&x| ctx.share_f64(x, prec.frac_act)).collect();
        let sa_sh: Vec<Sh> = sig_a.iter().map(|&x| ctx.share_f64(x, prec.frac_act)).collect();
        let dc_sh: Vec<Sh> = d_core.iter().map(|&x| ctx.share_f64(x, prec.frac_act)).collect();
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
            let x_sh: Vec<Sh> = x.iter().map(|&v| ctx.share_f64(v, 18)).collect();
            let g_sh: Vec<Sh> = g.iter().map(|&v| ctx.share_f64(v, 18)).collect();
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
        let low_lr_steps = 30usize;

        let mut loras_ref = loras_init.clone();
        let mut opt_ref = {
            let refs: Vec<&LoraAdapterF64> = loras_ref.iter().flat_map(|l| l.active_refs()).collect();
            AdamWOracleF64::new(&refs, low_lr, 0.0)
        };
        let mut loss0_ref = 0.0;
        let mut loss_ref = 0.0;
        for step in 0..low_lr_steps {
            let (l, g) = forward_backward_f64(&base, &loras_ref, &mbs, 1, 8, 4);
            if step == 0 {
                loss0_ref = l;
            }
            loss_ref = l;
            let mut muts: Vec<&mut LoraAdapterF64> = loras_ref.iter_mut().flat_map(|l| l.active_muts()).collect();
            let grefs: Vec<&AdapterGradF64> = g.iter().flat_map(|g| g.active_refs()).collect();
            opt_ref.step_adapters(&mut muts, &grefs);
        }
        assert!(
            loss_ref < loss0_ref - 5e-4,
            "f64 oracle must decrease at lr=1e-5: {loss0_ref:.6} -> {loss_ref:.6}"
        );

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
            for step in 0..low_lr_steps {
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

        // 4. Share-domain M61 -> Shamir (P31_A, P31_B) -> per-holder DRGBRTH1 spray -> M61 exact integer roundtrip!
        let (b, k, n) = (4usize, 16usize, 8usize);
        let x_int: Vec<i64> = (0..b * k).map(|i| ((i * 13) % 41) as i64 - 20).collect();
        let w_int: Vec<i32> = (0..k * n).map(|i| ((i * 7) % 3) as i32 - 1).collect();
        let x_sh: Vec<Sh> = x_int.iter().map(|&v| ctx.share_int(v as i128)).collect();
        let mut spray_cfg = SprayedConfig::deterministic_for_test(0xABCD);
        spray_cfg.ramp_t = 2;
        spray_cfg.drop_rate = 0.2;
        spray_cfg.byzantine_rate = 0.1;
        let mut spray = SprayedDropletTrainBackend::new(spray_cfg);
        // 2-prime CRT achieves pub_shift = 0 => exact integer recovery through per-holder (P31_A, P31_B) spray!
        let y_sh = spray.public_gemm_m61(7, &x_sh, &w_int, b, k, n, &mut ctx, 18, 8).unwrap();
        assert_eq!(spray.last_pub_shift, 0);
        for r in 0..b {
            for j in 0..n {
                let want: i64 = (0..k).map(|c| x_int[r * k + c] * w_int[c * n + j] as i64).sum();
                let got = ctx.open_raw(y_sh[r * n + j]);
                assert_eq!(got, want, "Share-linear M61->CRT2->spray->M61 mismatch at ({r},{j})");
            }
        }
        assert_eq!(ctx.audit_overflow_count(), 0);
        println!("[T8 Primitives] exact masked trunc, bit_decompose, oblivious splines/NR, and per-holder M61<->CRT2 spray verified!");
    }

    // -----------------------------------------------------------------------------------------------------
    // Test 9: Hostile Audit Security & Correctness — Oblivious Q_STREAM->M61 Phase Rounding, Full
    //         DirectStreamSketch (a1, a2, m_mask, b_star) Oracle Rejection, Collision-Free BLAKE3 A_r,
    //         & Real Everyday80 (n = 2048) Multi-Plane 27B g128 lq=127 Zero Bit-Flips!
    // -----------------------------------------------------------------------------------------------------
    #[test]
    fn audit_stream_oblivious_mpc_rounding_direct_sketch_oracle_reject_and_everyday80_n2048() {
        use dark_pouw::stream_reinspire::{StreamReinsPireProfile, Q_STREAM};

        // 1. Adversarial tamper rejection across ALL 4 oracle/bias attack vectors (sk_reads unchanged == 0 reads on tamper!)
        let mut be64 = SingleKskMultiAStreamTrainBackend::new(StreamParams::insecure_test(64), 0x9001);
        let (b, k, n_cols) = (4usize, 32usize, 8usize);
        let x_int: Vec<i64> = (0..b * k).map(|i| ((i * 7) % 19) as i64 - 9).collect();
        let w_int: Vec<i32> = (0..k * n_cols).map(|i| ((i * 11) % 3) as i32 - 1).collect();
        let mut ctx = MpcCtx::new(0x9002, 18);
        let x_sh: Vec<Sh> = x_int.iter().map(|&v| ctx.share_int(v as i128)).collect();

        for mode in [
            StreamTamperMode::OracleA1OneZeroRest,
            StreamTamperMode::BStarAndMaskBias(42),
            StreamTamperMode::CorruptA2,
            StreamTamperMode::BStarPlusOne,
        ] {
            let sk_before = be64.stats.stream_sk_reads;
            let rej_before = be64.stats.stream_tamper_rejected;
            be64.inject_tamper_mode = mode;
            let res = be64.public_gemm_m61(100, &x_sh, &w_int, b, k, n_cols, &mut ctx, 18, 10);
            assert!(res.is_err(), "tamper mode {mode:?} MUST be rejected by DirectStreamSketch + (a1,a2) check");
            assert_eq!(be64.stats.stream_tamper_rejected, rej_before + 1);
            assert_eq!(
                be64.stats.stream_sk_reads, sk_before,
                "secret key shares MUST NEVER be read on tamper mode {mode:?}"
            );
        }

        // Verify oblivious Q_STREAM->M61 MPC rounding matches exact integer GEMM with 0 overflows!
        let y_sh = be64.public_gemm_m61(101, &x_sh, &w_int, b, k, n_cols, &mut ctx, 18, 10).unwrap();
        for r in 0..b {
            for j in 0..n_cols {
                let want: i64 = (0..k).map(|c| x_int[r * k + c] * w_int[c * n_cols + j] as i64).sum();
                assert_eq!(ctx.open_raw(y_sh[r * n_cols + j]), want);
            }
        }
        assert_eq!(ctx.audit_overflow_count(), 0);

        // 2. Collision-free BLAKE3 A_r derivation (no (tag << 12) ^ r collision & distinct ephemeral sessions!)
        let a_t1_r0 = be64.expand_a_block_train(1, 0, 1, 0, 0);
        let a_t0_r4096 = be64.expand_a_block_train(1, 0, 0, 4096, 0);
        assert_ne!(a_t1_r0, a_t0_r4096, "BLAKE3 A_r must never collide between (tag=1,r=0) and (tag=0,r=4096)");
        let eph1 = SingleKskMultiAStreamTrainBackend::new_ephemeral(StreamParams::insecure_test(64)).unwrap();
        let eph2 = SingleKskMultiAStreamTrainBackend::new_ephemeral(StreamParams::insecure_test(64)).unwrap();
        assert_ne!(
            eph1.expand_a_block_train(1, 0, 7, 0, 0),
            eph2.expand_a_block_train(1, 0, 7, 0, 0),
            "distinct ephemeral sessions must produce distinct A_r blocks"
        );

        // 3. Real production Everyday80 (n = 2048) with 27B K = 17408, g128 lq = 127 worst-case weights:
        //    verifies delta_bits >= 25, multi-plane balanced-radix slicing, 0% RLWE bit-flips, and oracle reject!
        let params_2048 = StreamReinsPireProfile::Everyday80.params();
        let mut be2048 = SingleKskMultiAStreamTrainBackend::new(params_2048, 0x2048);
        let (b2, k2, n2) = (1usize, 17_408usize, 4usize);
        let mut rng = DetRng::new(0x27B0);
        // Simulate signed INT14 activations and worst-case g128 lq = 127 ternary weights!
        let x2: Vec<i64> = (0..b2 * k2).map(|_| rng.below(16_384) as i64 - 8_192).collect();
        let w2: Vec<i32> = (0..k2 * n2)
            .map(|_| {
                let code = rng.below(3) as i32 - 1;
                code * 127
            })
            .collect();

        // Oracle attack at real n = 2048 MUST fail strictly before reading sk shares!
        let sk_before_2048 = be2048.stats.stream_sk_reads;
        be2048.inject_tamper_mode = StreamTamperMode::OracleA1OneZeroRest;
        assert!(be2048.eval_exact_int_matmul(2048, &x2, &w2, b2, k2, n2).is_err());
        assert_eq!(be2048.stats.stream_sk_reads, sk_before_2048);

        // Clean execution at real n = 2048, K = 17408, g128 lq = 127: 0% bit-flips!
        let got2 = be2048.eval_exact_int_matmul(2049, &x2, &w2, b2, k2, n2).unwrap();
        assert!(
            be2048.last_delta_bits >= 25,
            "Everyday80 (n=2048) must enforce delta_bits >= 25, got {}",
            be2048.last_delta_bits
        );
        assert!(
            be2048.last_num_planes >= 2,
            "27B K=17408 g128 lq=127 must activate multi-plane balanced-radix slicing, got {} planes",
            be2048.last_num_planes
        );
        for j in 0..n2 {
            let want: i64 = (0..k2).map(|c| x2[c] * w2[c * n2 + j] as i64).sum();
            assert_eq!(got2[j], want, "Everyday80 (n=2048) K=17408 lq=127 bit-flip at col {j}");
        }

        // Also verify oblivious MPC Q_STREAM->M61 rounding at real n = 2048 (small K = 2048 for quick MPC test)!
        let (bm, km, nm) = (1usize, 512usize, 4usize);
        let xm: Vec<i64> = (0..bm * km).map(|_| rng.below(4096) as i64 - 2048).collect();
        let wm: Vec<i32> = (0..km * nm).map(|_| (rng.below(3) as i32 - 1) * 127).collect();
        let mut ctx2048 = MpcCtx::new(0x2048_1111, 18);
        let xm_sh: Vec<Sh> = xm.iter().map(|&v| ctx2048.share_int(v as i128)).collect();
        let ym_sh = be2048.public_gemm_m61(2050, &xm_sh, &wm, bm, km, nm, &mut ctx2048, 18, 12).unwrap();
        assert!(be2048.last_delta_bits >= 25);
        for j in 0..nm {
            let want: i64 = (0..km).map(|c| xm[c] * wm[c * nm + j] as i64).sum();
            assert_eq!(ctx2048.open_raw(ym_sh[j]), want, "Everyday80 MPC oblivious rounding mismatch col {j}");
        }
        assert_eq!(ctx2048.audit_overflow_count(), 0);
        // Verify Q_STREAM boundary roundtrip exactness at +/- (Q_STREAM - 1)/2
        let half_qs = ((Q_STREAM - 1) / 2) as i64;
        for &z_edge in &[0i64, 1, -1, half_qs, -half_qs, half_qs - 1, -half_qs + 1] {
            let zq = (z_edge as i128).rem_euclid(Q_STREAM as i128) as u64;
            let z_sh = ctx2048.share_mod_q(zq, Q_STREAM);
            let lifted = ctx2048.convert_q_stream_to_m61(z_sh, Q_STREAM);
            assert_eq!(ctx2048.open_raw(lifted), z_edge);
        }
        assert_eq!(ctx2048.audit_overflow_count(), 0);
        println!(
            "[T9 Stream-2048] Everyday80 n=2048 K=17408 lq=127 delta_bits={} planes={} noise_bound={} 0% bit-flips | all 4 oracle/bias tampers rejected with 0 sk_reads!",
            be2048.last_delta_bits, be2048.last_num_planes, be2048.last_noise_bound
        );
    }

    // -----------------------------------------------------------------------------------------------------
    // Test 10: 2-Prime CRT (M31, P31_B) SprayedDropletTrainBackend at 27B K = 34816 g128 lq = 127
    //          (pub_shift == 0, ZERO wraparound, CSPRNG session keys, disjoint fleets, live range guard!)
    // -----------------------------------------------------------------------------------------------------
    #[test]
    fn audit_2prime_crt_sprayed_27b_k34816_g128_zero_shift_and_disjoint_fleets() {
        // 1. OS CSPRNG default session keys are fresh and never hardcoded
        let d1 = SprayedConfig::default();
        let d2 = SprayedConfig::default();
        assert_ne!(d1.session_key, d2.session_key, "SprayedConfig::default() must draw fresh CSPRNG keys");
        assert!(d1.disjoint_custodian_fleets);

        // 2. 27B worst-case FFN [gate|up]^T backward width: K = 34816, g128 lq = 127, huge outlier |x| ~ 2^25
        //    Product reaches ~ 2^47 >> M31 (2^30), yet 2-prime CRT runs with pub_shift == 0 and 0 error!
        let (b, k, n) = (2usize, 34_816usize, 2usize);
        let mut rng = DetRng::new(0x34816);
        let x_int: Vec<i64> = (0..b * k).map(|_| rng.below(1 << 25) as i64 - (1 << 24)).collect();
        let w_int: Vec<i32> = (0..k * n).map(|_| (rng.below(3) as i32 - 1) * 127).collect();

        let mut cfg = SprayedConfig::deterministic_for_test(0xC27B);
        cfg.drop_rate = 0.20;
        cfg.byzantine_rate = 0.10;
        let mut spray = SprayedDropletTrainBackend::new(cfg);
        let mut ctx = MpcCtx::new(0xC27B_0001, 18);
        let x_sh: Vec<Sh> = x_int.iter().map(|&v| ctx.share_int(v as i128)).collect();

        // pub_mag_bits = 26 <= avail_bits (35) => pub_shift == 0 (ZERO input pre-truncation loss!)
        let y_sh = spray.public_gemm_m61(34816, &x_sh, &w_int, b, k, n, &mut ctx, 18, 26).unwrap();
        assert_eq!(spray.last_pub_shift, 0, "2-prime CRT must run 27B K=34816 g128 lq=127 at pub_shift == 0!");
        assert_eq!(spray.fleet_ids_dispatched, vec![1, 2, 3], "holders must spray to strictly disjoint worker fleets");
        assert_eq!(spray.stats.spray_honest_blamed, 0);
        for r in 0..b {
            for j in 0..n {
                let want: i64 = (0..k).map(|c| x_int[r * k + c] * w_int[c * n + j] as i64).sum();
                let got = ctx.open_raw(y_sh[r * n + j]);
                assert_eq!(got, want, "2-prime CRT 27B K=34816 lq=127 mismatch at ({r},{j})");
            }
        }
        assert_eq!(ctx.audit_overflow_count(), 0);

        // 3. Verify live CRT range guard fires on bound >= 2^58 (no dead .max(1) bug!)
        let huge_x = vec![1i64 << 40; 2 * 4];
        let huge_w = vec![1i32 << 20; 4 * 2]; // bound = 4 * 2^60 >= 2^58
        assert!(spray.spray_crt_exact_int_matmul(999, &huge_x, &huge_w, 2, 4, 2).is_err());
        assert_eq!(spray.stats.m31_range_violations, 1);
        println!(
            "[T10 CRT2-27B] K=34816 g128 lq=127 pub_shift={} fleets={:?} poisonCaught={} ovf=0",
            spray.last_pub_shift, spray.fleet_ids_dispatched, spray.stats.spray_poisoners_caught
        );
    }

    // -----------------------------------------------------------------------------------------------------
    // Test 11: Comprehensive 27B-Width Torture Test (D=5120, I=17408, hd=128, V=248,320) + M61 Conversions
    //          + Complete Overflow Audit Coverage on BOTH bit_decompose_m61 AND ctx.trunc!
    // -----------------------------------------------------------------------------------------------------
    #[test]
    fn audit_27b_width_torture_rmsnorm_adamw_muon_sgd_gdn_ce_and_m61_audits() {
        let prec = PrecisionContract::default(); // F=18, S=12, F_master=30
        let fa = prec.frac_act;
        let mut rng = DetRng::new(0x27B_7027);

        // 1. 27B RMSNorm forward + VJP at D = 5120 (non-power-of-two = 5 * 1024) for rms in {0.5, 1.0, 2.0, 4.0}!
        {
            let d = 5120usize;
            let w: Vec<f64> = (0..d).map(|i| 0.8 + 0.4 * ((i % 17) as f64 / 16.0)).collect();
            let base_x: Vec<f64> = (0..d).map(|_| rng.normal_f64()).collect();
            let base_rms = (base_x.iter().map(|v| v * v).sum::<f64>() / d as f64).sqrt();
            // Loss-scaled cotangent at B = 1, S = 12 (|dy| ~ 0.25 * 4096 = 1024!)
            let dy_f64: Vec<f64> = (0..d).map(|_| rng.normal_f64() * 256.0).collect();

            for rms in [0.5f64, 1.0, 2.0, 4.0] {
                let x_f64: Vec<f64> = base_x.iter().map(|&v| v * (rms / base_rms)).collect();
                let (y_ref, inv_ref) = rmsnorm_fwd_f64(&x_f64, &w, 1, d, 1e-5);
                let dx_ref = rmsnorm_vjp_f64(&x_f64, &w, &inv_ref, &dy_f64, 1, d);

                let mut ctx = MpcCtx::new(0x5120 + (rms * 10.0) as u64, fa);
                let x_sh: Vec<Sh> = x_f64.iter().map(|&v| ctx.share_f64(v, fa)).collect();
                let dy_sh: Vec<Sh> = dy_f64.iter().map(|&v| ctx.share_f64(v, fa)).collect();
                let (y_sh, inv_sh) = rmsnorm_fwd_m61(&x_sh, &w, 1, d, 1e-5, &mut ctx, fa);
                let dx_sh = rmsnorm_vjp_m61(&x_sh, &w, &inv_sh, &dy_sh, 1, d, &mut ctx, fa);

                assert_eq!(ctx.audit_overflow_count(), 0, "D=5120 RMSNorm must have 0 overflows at rms={rms}");
                let y_got: Vec<f64> = y_sh.iter().map(|&s| ctx.open_f64(s, fa)).collect();
                let dx_got: Vec<f64> = dx_sh.iter().map(|&s| ctx.open_f64(s, fa)).collect();
                let inv_got = ctx.open_f64(inv_sh[0], fa);
                assert!(
                    (inv_got - inv_ref[0]).abs() / inv_ref[0] < 1e-3,
                    "D=5120 inv mismatch rms={rms}: got={inv_got} ref={}",
                    inv_ref[0]
                );
                assert!(cosine_similarity(&y_ref, &y_got) > 0.99999, "D=5120 fwd cos failed rms={rms}");
                assert!(cosine_similarity(&dx_ref, &dx_got) > 0.99999, "D=5120 vjp cos failed rms={rms}");
            }
        }

        // 2. AdamW at large gradients |g| = 2.0 and 4.0 (previously wrapped M61 at |g| >= 0.5!)
        {
            let mut ctx = MpcCtx::new(0xADA0, fa);
            let ad_f64_init = LoraAdapterF64::init(32, 4, 32, 1.0, &mut rng);
            let mut ad_ref = ad_f64_init.clone();
            let mut ad_m61 = LoraAdapterM61::from_f64(&ad_f64_init, &mut ctx, prec.frac_master);
            let da_f64: Vec<f64> = (0..32 * 4).map(|i| if i % 2 == 0 { 2.0 } else { -4.0 }).collect();
            let db_f64: Vec<f64> = (0..4 * 32).map(|i| if i % 3 == 0 { -2.5 } else { 2.0 }).collect();
            let g_f64 = AdapterGradF64 { da: da_f64.clone(), db: db_f64.clone() };
            let g_m61 = AdapterGradM61 {
                da: da_f64.iter().map(|&v| ctx.share_f64(v * prec.loss_scale_f64(), fa)).collect(),
                db: db_f64.iter().map(|&v| ctx.share_f64(v * prec.loss_scale_f64(), fa)).collect(),
            };
            let mut opt_ref = AdamWOracleF64::new(&[&ad_ref], 1e-3, 0.01);
            let mut opt_m61 = M61LoraOptimizer::new(M61OptimizerConfig::adamw(1e-3, 0.01), prec, &[&ad_m61], &mut ctx);
            for _ in 0..3 {
                opt_ref.step_adapters(&mut [&mut ad_ref], &[&g_f64]);
                opt_m61.step_adapters(&mut [&mut ad_m61], &[&g_m61], &mut ctx);
            }
            assert_eq!(ctx.audit_overflow_count(), 0, "AdamW |g|=2..4 must have 0 overflows");
            let ad_got = ad_m61.open_to_f64(&ctx);
            let max_diff = ad_got
                .a
                .iter()
                .chain(&ad_got.b)
                .zip(ad_ref.a.iter().chain(&ad_ref.b))
                .map(|(a, b)| (a - b).abs())
                .fold(0.0f64, f64::max);
            assert!(max_diff < 1e-4, "AdamW |g|=2..4 max_diff={max_diff:.3e} >= 1e-4");
        }

        // 3. 27B ThinLoraMuon at K = 5120, r = 16 (D * r = 81,920) & K = 17408, r = 4 (69,632), beta = 0.95, |g|_rms = 0.5!
        {
            let mut ctx = MpcCtx::new(0x0001_0000, fa);
            let ad_27b = LoraAdapterF64::init(5120, 16, 16, 1.0, &mut rng);
            let mut ad_m61 = LoraAdapterM61::from_f64(&ad_27b, &mut ctx, prec.frac_master);
            let g_m61 = AdapterGradM61 {
                da: (0..5120 * 16).map(|_| ctx.share_f64(rng.normal_f64() * 0.5 * prec.loss_scale_f64(), fa)).collect(),
                db: (0..16 * 16).map(|_| ctx.share_f64(rng.normal_f64() * 0.5 * prec.loss_scale_f64(), fa)).collect(),
            };
            let mut opt_muon = M61LoraOptimizer::new(
                M61OptimizerConfig::ThinLoraMuon { lr_a: 1e-2, lr_b: 1e-2, momentum: 0.95, weight_decay: 0.01, ns_steps: 2 },
                prec,
                &[&ad_m61],
                &mut ctx,
            );
            opt_muon.step_adapters(&mut [&mut ad_m61], &[&g_m61], &mut ctx);
            assert_eq!(ctx.audit_overflow_count(), 0, "27B ThinLoraMuon (5120x16, beta=0.95, |g|=0.5) must have 0 overflows");

            let ad_i = LoraAdapterF64::init(17_408, 4, 16, 1.0, &mut rng);
            let mut ad_i_m61 = LoraAdapterM61::from_f64(&ad_i, &mut ctx, prec.frac_master);
            let g_i_m61 = AdapterGradM61 {
                da: (0..17_408 * 4).map(|_| ctx.share_f64(rng.normal_f64() * 0.5 * prec.loss_scale_f64(), fa)).collect(),
                db: (0..4 * 16).map(|_| ctx.share_f64(rng.normal_f64() * 0.5 * prec.loss_scale_f64(), fa)).collect(),
            };
            let mut opt_i = M61LoraOptimizer::new(
                M61OptimizerConfig::ThinLoraMuon { lr_a: 1e-2, lr_b: 1e-2, momentum: 0.95, weight_decay: 0.01, ns_steps: 1 },
                prec,
                &[&ad_i_m61],
                &mut ctx,
            );
            opt_i.step_adapters(&mut [&mut ad_i_m61], &[&g_i_m61], &mut ctx);
            assert_eq!(ctx.audit_overflow_count(), 0, "27B ThinLoraMuon (17408x4, beta=0.95, |g|=0.5) must have 0 overflows");
        }

        // 4. SgdMomentumLoraPlus low-LR cosine-tail test (lr_a = 1e-6, below old 1.9e-6 freeze cliff!)
        {
            let mut ctx = MpcCtx::new(0x56D0, fa);
            let ad_init = LoraAdapterF64::init(16, 4, 16, 1.0, &mut rng);
            let mut ad_m61 = LoraAdapterM61::from_f64(&ad_init, &mut ctx, prec.frac_master);
            let g_val = 1.0f64;
            let g_m61 = AdapterGradM61 {
                da: vec![ctx.share_f64(g_val * prec.loss_scale_f64(), fa); 16 * 4],
                db: vec![ctx.share_f64(g_val * prec.loss_scale_f64(), fa); 4 * 16],
            };
            let lr_a = 1e-6;
            let mut opt_sgd = M61LoraOptimizer::new(
                M61OptimizerConfig::sgd_lora_plus(lr_a, 8.0, 0.9, 0.0),
                prec,
                &[&ad_m61],
                &mut ctx,
            );
            opt_sgd.step_adapters(&mut [&mut ad_m61], &[&g_m61], &mut ctx);
            assert_eq!(ctx.audit_overflow_count(), 0);
            let ad_after = ad_m61.open_to_f64(&ctx);
            let delta_a = (ad_init.a[0] - ad_after.a[0]).abs();
            let delta_b = (ad_init.b[0] - ad_after.b[0]).abs();
            assert!((delta_a - lr_a).abs() / lr_a < 1e-2, "SGD low-LR lr_a=1e-6 froze/drifted: delta_a={delta_a:.3e}");
            assert!((delta_b - 8.0 * lr_a).abs() / (8.0 * lr_a) < 1e-2, "SGD low-LR lr_b=8e-6 drifted: delta_b={delta_b:.3e}");
        }

        // 5. 27B GDN VJP hd = 128 torture test (large state s_rms ~ 4.0 and loss-scaled d_core!)
        {
            let g = GdnGeom { batch_seqs: 1, seq_len: 2, nk: 1, nv: 1, hd: 128, chunk_w: 2 };
            let q: Vec<f64> = (0..g.b_tok() * g.key_dim()).map(|_| rng.normal_f64() * 0.2).collect();
            let k: Vec<f64> = (0..g.b_tok() * g.key_dim()).map(|_| rng.normal_f64() * 0.2).collect();
            let v: Vec<f64> = (0..g.b_tok() * g.val_dim()).map(|_| rng.normal_f64() * 12.0).collect(); // drives s_rms ~ 4.0!
            let beta = vec![0.8; g.b_tok() * g.nv];
            let alpha = vec![0.9; g.b_tok() * g.nv];
            let sig_a = vec![0.5; g.b_tok() * g.nv];
            let a_log = vec![-0.5; g.nv];
            // Loss-scaled d_core at B = 16, S = 12 (~256x)
            let d_core: Vec<f64> = (0..g.b_tok() * g.val_dim()).map(|_| rng.normal_f64() * 256.0).collect();

            let (_core_ref, cache_ref) = gdn_recurrence_fwd_f64(&q, &k, &v, &beta, &alpha, &sig_a, g);
            let vjp_ref = gdn_recurrence_vjp_f64(&q, &k, &v, &cache_ref, &a_log, &d_core, g);

            let mut ctx = MpcCtx::new(0x6D128, fa);
            let q_sh: Vec<Sh> = q.iter().map(|&x| ctx.share_f64(x, fa)).collect();
            let k_sh: Vec<Sh> = k.iter().map(|&x| ctx.share_f64(x, fa)).collect();
            let v_sh: Vec<Sh> = v.iter().map(|&x| ctx.share_f64(x, fa)).collect();
            let b_sh: Vec<Sh> = beta.iter().map(|&x| ctx.share_f64(x, fa)).collect();
            let a_sh: Vec<Sh> = alpha.iter().map(|&x| ctx.share_f64(x, fa)).collect();
            let sa_sh: Vec<Sh> = sig_a.iter().map(|&x| ctx.share_f64(x, fa)).collect();
            let dc_sh: Vec<Sh> = d_core.iter().map(|&x| ctx.share_f64(x, fa)).collect();
            let (_core_sh, cache_sh) = gdn_recurrence_fwd_m61(&q_sh, &k_sh, &v_sh, &b_sh, &a_sh, &sa_sh, g, &mut ctx, fa);
            let vjp_sh = gdn_recurrence_vjp_m61(&q_sh, &k_sh, &v_sh, &cache_sh, &a_log, &dc_sh, g, &mut ctx, fa);
            assert_eq!(ctx.audit_overflow_count(), 0, "27B GDN VJP hd=128 must have 0 overflows");
            let da_got: Vec<f64> = vjp_sh.d_a.iter().map(|&s| ctx.open_f64(s, fa)).collect();
            assert!(cosine_similarity(&vjp_ref.d_a, &da_got) > 0.999, "GDN hd=128 d_a mismatch");
        }

        // 6. 27B Cross-Entropy at full V = 248,320 uniform vocab (out_frac = 26 avoids 1-LSB probability collapse!)
        {
            let vocab = 248_320usize;
            let mut ctx = MpcCtx::new(0x248320, fa);
            let sum_e_sh = ctx.share_f64(vocab as f64, fa);
            let inv26_sh = ctx.recip_m61_scaled(sum_e_sh, fa, 26);
            let inv26 = ctx.open_f64(inv26_sh, 26);
            let want_inv = 1.0 / (vocab as f64);
            assert!(
                (inv26 - want_inv).abs() / want_inv < 2e-3,
                "V=248,320 recip_m61_scaled(26) error too high: got={inv26:.6e} want={want_inv:.6e}"
            );

            // Full V = 248,320 cross_entropy_fwd_bwd_m61 on near-uniform logits!
            let logits_f64: Vec<f64> = (0..vocab).map(|v| ((v % 97) as f64 - 48.0) * 0.005).collect();
            let targets = [12_345usize];
            let (loss_ref, dlog_ref) = cross_entropy_fwd_bwd_f64(&logits_f64, &targets, vocab, prec.loss_scale_f64());
            let logits_sh: Vec<Sh> = logits_f64.iter().map(|&x| ctx.share_f64(x, fa)).collect();
            let (loss_sh, dlog_sh) =
                cross_entropy_fwd_bwd_m61(&logits_sh, &targets, vocab, prec.loss_scale_f64(), &mut ctx, fa);
            assert_eq!(ctx.audit_overflow_count(), 0, "V=248,320 cross-entropy must have 0 overflows");
            let loss_got = ctx.open_f64(loss_sh, fa);
            assert!(
                (loss_got - loss_ref).abs() < 2e-3,
                "V=248,320 CE loss mismatch: got={loss_got:.5} ref={loss_ref:.5}"
            );
            // Sample non-target probabilities and target gradient accuracy!
            let dlog_got: Vec<f64> = dlog_sh.iter().map(|&s| ctx.open_f64(s, fa)).collect();
            assert!(
                cosine_similarity(&dlog_ref, &dlog_got) > 0.9999,
                "V=248,320 CE d_logits cosine < 0.9999"
            );
            // Non-target entry sum must stay close to +1 * loss_scale (previously distorted ~5-50% at V=248,320!)
            let non_tgt_sum_got: f64 = dlog_got
                .iter()
                .enumerate()
                .filter(|&(v, _)| v != targets[0])
                .map(|(_, &x)| x)
                .sum();
            let non_tgt_sum_ref: f64 = dlog_ref
                .iter()
                .enumerate()
                .filter(|&(v, _)| v != targets[0])
                .map(|(_, &x)| x)
                .sum();
            let rel_sum_err = (non_tgt_sum_got - non_tgt_sum_ref).abs() / non_tgt_sum_ref.abs();
            assert!(
                rel_sum_err < 0.02,
                "V=248,320 non-target prob sum rel err {rel_sum_err:.4} >= 2% (got={non_tgt_sum_got:.2} ref={non_tgt_sum_ref:.2})"
            );
        }

        // 7. Conversion boundary exactness & full bits[59]|bits[60] overflow detection in BOTH bit_decompose AND trunc!
        {
            use dark_pouw::stream_reinspire::Q_STREAM;
            let mut ctx = MpcCtx::new(0xB17_61, fa);
            let off = SIGNED_OFFSET as i128;

            // convert_m61_to_mod_q across full [-2^58, 2^58 - 1] (including < -2^28!)
            for &x in &[
                0i128,
                1,
                -1,
                -(1i128 << 28) - 1,
                -(1i128 << 57),
                -off,
                off - 1,
            ] {
                let sh = ctx.share_int(x);
                for q in [P31_A as u64, P31_B as u64, Q_STREAM] {
                    let shares_q = ctx.convert_m61_to_mod_q(sh, q);
                    let sum_q = ctx.open_mod_q_client(&shares_q, q);
                    let want_q = x.rem_euclid(q as i128) as u64;
                    assert_eq!(sum_q, want_q, "convert_m61_to_mod_q mismatch x={x} q={q}");
                }
            }

            // convert_m31_to_m61 exact at +2^30 - 1 and -2^30 + 1 (no sign flip!)
            let max31 = (1i64 << 30) - 1;
            for &y in &[0i64, 1, -1, max31, -max31] {
                let yq = (y as i128).rem_euclid(P31_A as i128) as u64;
                let y_sh = ctx.share_mod_q(yq, P31_A as u64);
                let lifted = ctx.convert_m31_to_m61(y_sh);
                assert_eq!(ctx.open_raw(lifted), y, "convert_m31_to_m61 sign flip at y={y}");
            }
            assert_eq!(ctx.audit_overflow_count(), 0);

            // Verify bit_decompose_m61 detects ALL 4 overflow regimes (including bits[60]=1, bits[59]=0 and negatives!)
            let mut expected_ovf = 0u64;
            for &bad_x in &[
                off,             // +2^58 (bit 59 = 1)
                3 * off,         // +3*2^58 (bit 60 = 1, bit 59 = 0!)
                -off - 1,        // -2^58 - 1 (negative overflow, bits 59 & 60 = 1!)
                -(1i128 << 60) + 1, // -2^60 + 1 (deep negative overflow!)
            ] {
                let sh = ctx.share_int(bad_x);
                let _ = ctx.bit_decompose_m61(sh, SIGNED_OFFSET, 59);
                expected_ovf += 1;
                assert_eq!(
                    ctx.audit_overflow_count(),
                    expected_ovf,
                    "bit_decompose_m61 missed overflow at x={bad_x}"
                );
            }

            // Verify ctx.trunc detects ALL 4 overflow regimes too!
            for &bad_x in &[
                off,
                3 * off,
                -off - (1i128 << 18),
                -(1i128 << 60) + 1,
            ] {
                let sh = ctx.share_int(bad_x);
                let _ = ctx.trunc(sh, 18);
                expected_ovf += 1;
                assert_eq!(
                    ctx.audit_overflow_count(),
                    expected_ovf,
                    "ctx.trunc missed overflow at x={bad_x}"
                );
            }
        }
        println!("[T11 27B-Torture] D=5120 RMSNorm (rms 0.5..4.0), AdamW |g|=4, ThinMuon 5120x16 & 17408x4, SGD lr=1e-6, GDN hd=128, V=248,320 CE, & 61-bit trunc/decomp overflow audits ALL PASSED!");
    }

    // -----------------------------------------------------------------------------------------------------
    // Test 12: PackedFountainTrainBackend — Canonical M61 Delegation, H_512/H_1024 + g128 Fused Hadamard
    //          Multi-Plane Regime B, MuQuotientScrape + Pre-Decrypt Tamper (sk_reads == 0), AND Multi-Step
    //          Confidential LoRA Convergence + Berlekamp-Welch Byzantine Shamir Liar Blame (< 0.005 gap)!
    // -----------------------------------------------------------------------------------------------------
    #[test]
    fn packed_fountain_regime_b_lora_vjp_convergence_and_byzantine_blame() {
        // 1. Canonical share-fountain M61 arithmetic delegation sanity (M61, add, sub, mul, reduce128, inv, dot)
        assert_eq!(M61, share_fountain::M61);
        let a_vec = [123_456_789_012u64, M61 - 7, 42u64, (1u64 << 55) + 19];
        let b_vec = [987_654_321_098u64, 13u64, M61 - 1, (1u64 << 54) + 3];
        for (&a, &b) in a_vec.iter().zip(&b_vec) {
            assert_eq!(m61_add(a, b), share_fountain::m61_add(a, b));
            assert_eq!(m61_sub(a, b), share_fountain::m61_sub(a, b));
            assert_eq!(m61_mul(a, b), share_fountain::m61_mul(a, b));
            assert_eq!(m61_mul(a, m61_inv(a)), 1);
            assert_eq!(m61_reduce128((a as u128) * (b as u128)), m61_mul(a, b));
        }
        assert_eq!(m61_dot(&a_vec, &b_vec), share_fountain::m61_dot(&a_vec, &b_vec));

        // 2. Self-adjoint H_512 (2B) & H_1024 (27B) + g128 (lq = 12) forward (fused Hadamard!) & backward transpose
        //    over PackedFountainTrainBackend with multi-plane balanced-radix slicing & 0 cleartext openings!
        {
            let mut rng = DetRng::new(0xF001_0512);
            let mut pf_cfg = PackedFountainConfig::deterministic_for_test(
                0xF001_1024,
                StreamParams::insecure_test(64),
                64,
                16,
                8,
            );
            pf_cfg.shamir_dropouts = 3;
            pf_cfg.shamir_liars = 2;
            pf_cfg.shamir_liar_stride = 19;
            let mut pf_be = PackedFountainTrainBackend::new(pf_cfg).unwrap();

            for (hb, k, n) in [(512usize, 512usize, 32usize), (1024usize, 1024usize, 32usize)] {
                let proj = PublicTernaryProj::random(hb as u64 + 100, n, k, hb, 128, 0.04, 12, &mut rng);
                let b = 2;
                let x: Vec<f64> = (0..b * k).map(|_| rng.normal_f64() * 0.4).collect();
                let g: Vec<f64> = (0..b * n).map(|_| rng.normal_f64() * 0.4).collect();
                let y_ref = proj.fwd_f64(&x, b);
                let dx_ref = proj.bwd_f64(&g, b);

                let mut ctx = MpcCtx::new(0xF002 + hb as u64, 18);
                let x_sh: Vec<Sh> = x.iter().map(|&v| ctx.share_f64(v, 18)).collect();
                let g_sh: Vec<Sh> = g.iter().map(|&v| ctx.share_f64(v, 18)).collect();

                let y_sh = proj.fwd_m61(&x_sh, b, &mut ctx, 18, &mut pf_be).unwrap();
                let dx_sh = proj.bwd_m61(&g_sh, b, &mut ctx, 18, 0, &mut pf_be).unwrap();

                let y_got: Vec<f64> = y_sh.iter().map(|&s| ctx.open_f64(s, 18)).collect();
                let dx_got: Vec<f64> = dx_sh.iter().map(|&s| ctx.open_f64(s, 18)).collect();
                assert!(cosine_similarity(&y_ref, &y_got) > 0.99999, "PackedFountain H_{hb} g128 fwd mismatch");
                assert!(cosine_similarity(&dx_ref, &dx_got) > 0.99999, "PackedFountain H_{hb} g128 bwd mismatch");
                assert_eq!(ctx.audit_overflow_count(), 0);
            }
            assert!(pf_be.audit.fused_hadamard_fwd_calls >= 2, "must fuse H_512 and H_1024 into RegimeBSessionMaterial");
            assert!(pf_be.audit.multi_plane_calls >= 2, "must trigger multi-plane balanced-radix slicing on H_512/H_1024 g128");
            assert!(pf_be.audit.zero_2d_blinding_enforced);
            assert_eq!(pf_be.audit.cleartext_x_openings, 0);
            assert_eq!(pf_be.audit.cleartext_y_openings, 0);
            assert_eq!(pf_be.audit.shamir_honest_blamed, 0);

            // Exact integer parity vs ClearRefTrainBackend on wide g128 lq = 127 (|w_int| > 127, 2 weight planes + 2 x-planes!)
            let (bw, kw, nw) = (2usize, 32usize, 16usize);
            let x_int: Vec<i64> = (0..bw * kw).map(|i| ((i as i64) * 37 % 4096) - 2048).collect();
            let w_int: Vec<i32> = (0..kw * nw).map(|i| (((i % 3) as i32) - 1) * 200).collect(); // |w| = 200 > 127!
            let mut ctx_ex = MpcCtx::new(0xF003, 18);
            let x_ex_sh: Vec<Sh> = x_int.iter().map(|&v| ctx_ex.share_int(v as i128)).collect();
            let mut clear_be = ClearRefTrainBackend::new();
            let y_clear = clear_be.public_gemm_m61(777, &x_ex_sh, &w_int, bw, kw, nw, &mut ctx_ex, 18, 12).unwrap();
            let y_pf = pf_be.public_gemm_m61(777, &x_ex_sh, &w_int, bw, kw, nw, &mut ctx_ex, 18, 12).unwrap();
            assert_eq!(pf_be.audit.last_num_w_planes, 2, "|w|=200 must decompose into 2 balanced base-128 i8 weight planes");
            for idx in 0..bw * nw {
                assert_eq!(ctx_ex.open_raw(y_pf[idx]), ctx_ex.open_raw(y_clear[idx]));
            }
            assert_eq!(ctx_ex.audit_overflow_count(), 0);
        }

        // 3. End-to-End Multi-Step Confidential LoRA Training Convergence (forward_backward_m61 + AdamW + Strategy B2)
        //    over PackedFountainTrainBackend with:
        //    - MuQuotientScrape DRG-SCRAPE-FS-v1 ceremony catching malicious degree & secret-mismatch dealers (0 abort),
        //    - Active straggler dropouts (4) + injected Byzantine Shamir liars (3) caught & blamed by Berlekamp-Welch,
        //    - Live mid-training tampered RLWE worker responses (TamperBStar & TamperMaskA1) rejected with sk_reads == 0!
        let cfg = hybrid_micro_config();
        let base = BonsaiBaseTrunk::random(cfg.clone(), 4, 0xF101);
        let loras_init = init_loras_f64(&cfg, LoraProfile::AllLinear, 4, 0xF102);
        let ds = synth_dataset(cfg.vocab_size, 1, 1, 8, 0xF103);
        let mbs: Vec<(&[usize], &[usize])> = ds.iter().map(|(x, y)| (x.as_slice(), y.as_slice())).collect();
        let steps = 25usize;
        let prec = PrecisionContract::default(); // F=18, S=12, F_master=30

        // 3a. f64 Oracle AdamW baseline
        let mut loras_oracle = loras_init.clone();
        let mut opt_oracle = {
            let refs: Vec<&LoraAdapterF64> = loras_oracle.iter().flat_map(|l| l.active_refs()).collect();
            AdamWOracleF64::new(&refs, 8e-3, 0.01)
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
        assert!(
            loss_final_f64 < loss0_f64 - 1.5,
            "f64 oracle must converge strongly: {loss0_f64:.4} -> {loss_final_f64:.4}"
        );

        // 3b. Confidential M61 + PackedFountainTrainBackend (N=64, l=16, t=8, 4 dropouts, 3 Byzantine Shamir liars!)
        let mut ctx_pf = MpcCtx::new(0xF104, prec.frac_act);
        let mut loras_pf: Vec<LayerLoraM61> =
            loras_init.iter().map(|ll| LayerLoraM61::from_f64(ll, &mut ctx_pf, prec.frac_master)).collect();
        let mut opt_pf = {
            let refs: Vec<&LoraAdapterM61> = loras_pf.iter().flat_map(|l| l.active_refs()).collect();
            M61LoraOptimizer::new(M61OptimizerConfig::adamw(8e-3, 0.01), prec, &refs, &mut ctx_pf)
        };

        let mut pf_cfg = PackedFountainConfig::deterministic_for_test(
            0xF105,
            StreamParams::insecure_test(64),
            64,
            16,
            8,
        );
        pf_cfg.shamir_dropouts = 4; // 60 responders >= deg_high + 1 = 39; BW radius = (60 - 39)/2 = 10 >= 3!
        pf_cfg.shamir_liars = 3;
        pf_cfg.shamir_liar_stride = 47; // periodic Byzantine Shamir liar strikes across both input & output King openings
        let mut pf_backend = PackedFountainTrainBackend::new(pf_cfg).unwrap();

        // Offline MuQuotientScrape DRG-SCRAPE-FS-v1 ceremony probe: must catch degree-cheating AND secret-mismatch dealers!
        let (extracted_cnt, rejected_dealers) = pf_backend
            .verify_ceremony_double_sharing_batch(32, &[3, 14], &[21])
            .unwrap();
        assert_eq!(rejected_dealers, vec![3, 14, 21], "MuQuotientScrape must expel degree + secret-mismatch dealers");
        assert_eq!(extracted_cnt, 32 - 3 - 8, "Cauchy extraction must yield m - t verified double-sharings with 0 abort");

        let mut loss0_pf = 0.0;
        let mut loss_final_pf = 0.0;
        for step in 0..steps {
            // Mid-training RLWE worker tamper injection on steps 5 (TamperBStar) and 15 (TamperMaskA1):
            // must be rejected strictly BEFORE decryption with 0 RLWE secret-key reads!
            if step == 5 || step == 15 {
                let sk_before = pf_backend.stats.stream_sk_reads;
                let rej_before = pf_backend.stats.stream_tamper_rejected;
                pf_backend.inject_worker_fault = if step == 5 {
                    WorkerFaultInjection::TamperBStar { idx: 0, delta: 1 }
                } else {
                    WorkerFaultInjection::TamperMaskA1 { block: 0, coeff: 0, delta: 1 }
                };
                let tampered = forward_backward_m61(
                    &base,
                    &loras_pf,
                    &mbs,
                    1,
                    8,
                    4,
                    prec,
                    CheckpointStrategy::ResidualPairB2,
                    &mut ctx_pf,
                    &mut pf_backend,
                );
                assert!(tampered.is_err(), "tampered RLWE worker response at step {step} MUST be rejected");
                assert_eq!(pf_backend.stats.stream_tamper_rejected, rej_before + 1);
                assert_eq!(
                    pf_backend.stats.stream_sk_reads, sk_before,
                    "secret key shares MUST NEVER be read on tampered worker response at step {step}"
                );
            }

            let out = forward_backward_m61(
                &base,
                &loras_pf,
                &mbs,
                1,
                8,
                4,
                prec,
                CheckpointStrategy::ResidualPairB2,
                &mut ctx_pf,
                &mut pf_backend,
            )
            .unwrap();
            let loss_val = ctx_pf.open_f64(out.loss_sh, prec.frac_act);
            if step == 0 {
                loss0_pf = loss_val;
            }
            loss_final_pf = loss_val;
            let mut muts: Vec<&mut LoraAdapterM61> = loras_pf.iter_mut().flat_map(|l| l.active_muts()).collect();
            let grefs: Vec<&AdapterGradM61> = out.grads.iter().flat_map(|g| g.active_refs()).collect();
            opt_pf.step_adapters(&mut muts, &grefs, &mut ctx_pf);
        }

        let gap = (loss_final_pf - loss_final_f64).abs();
        let ovf = ctx_pf.audit_overflow_count();
        assert_eq!(ovf, 0, "PackedFountainTrainBackend confidential LoRA training must have 0 M61 overflows");
        assert_eq!(pf_backend.audit.cleartext_x_openings, 0, "0 cleartext x openings");
        assert_eq!(pf_backend.audit.cleartext_y_openings, 0, "0 cleartext y openings");
        assert!(pf_backend.audit.zero_2d_blinding_enforced, "mandatory [[0]]_2d blinding must be enforced");
        assert!(pf_backend.audit.fused_queries_built > 0);
        assert!(pf_backend.audit.fused_hadamard_fwd_calls > 0);
        assert!(pf_backend.audit.mu_quotient_scrape_checks > 0);
        assert_eq!(pf_backend.audit.mu_quotient_malicious_dealers_rejected, 3);
        assert!(pf_backend.audit.bw_fallbacks >= 20, "expected >= 20 Berlekamp-Welch liar recoveries, got {}", pf_backend.audit.bw_fallbacks);
        assert!(pf_backend.audit.shamir_liars_caught >= 60, "expected >= 60 Byzantine Shamir liars blamed, got {}", pf_backend.audit.shamir_liars_caught);
        assert_eq!(pf_backend.audit.shamir_honest_blamed, 0, "0 honest Shamir holders falsely blamed");
        assert!(pf_backend.audit.rlwe_responses_verified > 0);
        assert!(pf_backend.audit.bfv_wrap_lifts_executed > 0);
        assert_eq!(pf_backend.stats.stream_tamper_rejected, 2, "both TamperBStar and TamperMaskA1 must be rejected");
        assert_eq!(pf_backend.stats.stream_sk_reads_on_tamper, 0, "0 sk_reads on worker tamper");
        assert!(
            gap < 0.005,
            "PackedFountainTrainBackend final loss ({loss_final_pf:.5}) must match f64 oracle ({loss_final_f64:.5}) within < 0.005 (gap={gap:.6})"
        );
        println!(
            "[T12 PackedFountain] f64={loss0_f64:.4}->{loss_final_f64:.4} | PackedFountain={loss0_pf:.4}->{loss_final_pf:.4} (gap={gap:.6}, ovf={ovf}) | bwFallbacks={} shamirLiarsCaught={} honestBlamed={} | tamperRej={} skReadsOnTamper={} | muScrapeChecks={} fusedHadCalls={} multiPlaneCalls={}",
            pf_backend.audit.bw_fallbacks,
            pf_backend.audit.shamir_liars_caught,
            pf_backend.audit.shamir_honest_blamed,
            pf_backend.stats.stream_tamper_rejected,
            pf_backend.stats.stream_sk_reads_on_tamper,
            pf_backend.audit.mu_quotient_scrape_checks,
            pf_backend.audit.fused_hadamard_fwd_calls,
            pf_backend.audit.multi_plane_calls,
        );
    }

    // -----------------------------------------------------------------------------------------------------
    // Test 13: Packed Kogge-Stone Primitives — Exactness vs Plaintext, Exact Per-Batch Round/Byte Accounting,
    //          Width-Independent Round Depth, and the 1-Round Unbiased Probabilistic Truncation
    // -----------------------------------------------------------------------------------------------------
    #[test]
    fn packed_kogge_stone_batched_rounds_exactness_and_1round_trunc() {
        let mut ctx = MpcCtx::new(0x6B5_0061, 18);
        let mut rng = DetRng::new(0x6B5_0062);
        let n = 1000usize;
        let vals: Vec<i64> = (0..n)
            .map(|i| {
                let bits = 1 + (rng.next_u64() % 57) as u32;
                let v = (rng.next_u64() >> (64 - bits)) as i64;
                if i % 2 == 0 { v } else { -v }
            })
            .collect();
        let sh: Vec<Sh> = vals.iter().map(|&v| ctx.share_int(v as i128)).collect();

        // 1. Exact batched truncation: 9 rounds and 202 B/element/party for the WHOLE batch.
        for &shift in &[1u32, 18, 30, 56] {
            let before = ctx.stats.clone();
            let tr = ctx.trunc_slice(&sh, shift);
            let d = ctx.stats.delta_since(&before);
            assert_eq!(d.rounds, 9, "trunc_slice must cost 9 rounds regardless of batch size");
            assert_eq!(d.comm_bytes_per_party, 202 * n as u64);
            assert_eq!(d.bin_and_words, 12 * n as u64);
            for (i, &t) in tr.iter().enumerate() {
                let want = ((vals[i] as i128 + (1i128 << (shift - 1))).div_euclid(1i128 << shift)) as i64;
                assert_eq!(ctx.open_raw(t), want, "trunc_slice x={} shift={shift}", vals[i]);
            }
        }

        // 2. Batched signed decomposition (9 rounds) and comparisons/max (9/10 rounds) vs plaintext.
        let before = ctx.stats.clone();
        let bits = ctx.bit_decompose_slice(&sh[..64], SIGNED_OFFSET, 59);
        assert_eq!(ctx.stats.delta_since(&before).rounds, 9);
        for (e, &v) in vals[..64].iter().enumerate() {
            let x_off = (v as i128 + SIGNED_OFFSET as i128) as u64;
            for k in 0..59 {
                assert_eq!(ctx.open_raw(bits[e * 59 + k]), ((x_off >> k) & 1) as i64);
            }
        }
        let small: Vec<i64> = vals.iter().map(|&v| v >> 2).collect();
        let a: Vec<Sh> = small[..n / 2].iter().map(|&v| ctx.share_int(v as i128)).collect();
        let b: Vec<Sh> = small[n / 2..].iter().map(|&v| ctx.share_int(v as i128)).collect();
        let before = ctx.stats.clone();
        let mx = ctx.max_m61_slice(&a, &b);
        assert_eq!(ctx.stats.delta_since(&before).rounds, 10);
        for i in 0..n / 2 {
            assert_eq!(ctx.open_raw(mx[i]), small[i].max(small[n / 2 + i]));
        }
        // Ragged row maxima: ceil(log2(max_len)) batched max levels for ALL rows together.
        let row_lens = [1usize, 2, 3, 7, 64, 100, 300, 23];
        let flat: Vec<Sh> = small[..row_lens.iter().sum::<usize>()].iter().map(|&v| ctx.share_int(v as i128)).collect();
        let before = ctx.stats.clone();
        let row_mx = ctx.max_rows_m61(&flat, &row_lens);
        assert_eq!(ctx.stats.delta_since(&before).rounds, 10 * 9, "300-wide rows need 9 tournament levels");
        let mut off = 0;
        for (r, &len) in row_lens.iter().enumerate() {
            let want = small[off..off + len].iter().copied().max().unwrap();
            assert_eq!(ctx.open_raw(row_mx[r]), want);
            off += len;
        }
        assert_eq!(ctx.audit_overflow_count(), 0);

        // 3. 1-round probabilistic truncation: ONE round, 8 B/element, |x_hat - x/2^s| < 2, unbiased mean.
        let x = (7i64 << 16) - 12345; // x / 2^18 = 1.70...
        let reps = 20_000usize;
        let xs = vec![ctx.share_int(x as i128); reps];
        let before = ctx.stats.clone();
        let t1 = ctx.trunc_1round_slice(&xs, 18);
        let d = ctx.stats.delta_since(&before);
        assert_eq!((d.rounds, d.comm_bytes_per_party, d.beaver_mults), (1, 8 * reps as u64, 0));
        let exact = x as f64 / (1u64 << 18) as f64;
        let mean = t1.iter().map(|&s| ctx.open_raw(s) as f64).sum::<f64>() / reps as f64;
        for &s in &t1 {
            assert!((ctx.open_raw(s) as f64 - exact).abs() < 2.0);
        }
        assert!((mean - exact).abs() < 0.02, "1-round trunc mean {mean} vs exact {exact}");
        let neg = ctx.share_int(-(x as i128));
        let tn_sh = ctx.trunc_1round_slice(&[neg], 18)[0];
        let tn = ctx.open_raw(tn_sh);
        assert!(tn == -2 || tn == -1 || tn == 0, "negative 1-round trunc {tn}");

        // 4. Unsigned Z_q -> M61 lift: 1 opening + ceil(log2(32)) = 5 Kogge-Stone + 1 B2A = 7 rounds per batch.
        let q = (1u64 << 31) - 1;
        let u_vals: Vec<u64> = (0..256).map(|_| rng.below(q)).collect();
        let us: Vec<ShQ> = u_vals.iter().map(|&u| ctx.share_mod_q(u, q)).collect();
        let before = ctx.stats.clone();
        let lifted = ctx.convert_unsigned_mod_q_to_m61_slice(&us, q);
        assert_eq!(ctx.stats.delta_since(&before).rounds, 7);
        for (&u, &l) in u_vals.iter().zip(&lifted) {
            assert_eq!(ctx.open_u64(l), u);
        }

        // 5. Round depth of a batched layer is independent of its width (D = 320 vs 27B D = 5120, both 5 * 2^k).
        let rounds_for = |d: usize| -> u64 {
            let mut c = MpcCtx::new(0x5120, 18);
            let mut r = DetRng::new(d as u64);
            let w: Vec<f64> = (0..d).map(|i| 0.8 + 0.4 * ((i % 17) as f64 / 16.0)).collect();
            let x: Vec<Sh> = (0..2 * d).map(|_| c.share_f64(r.normal_f64(), 18)).collect();
            let before = c.stats.rounds;
            let _ = rmsnorm_fwd_m61(&x, &w, 2, d, 1e-5, &mut c, 18);
            assert_eq!(c.audit_overflow_count(), 0);
            c.stats.rounds - before
        };
        let (r320, r5120) = (rounds_for(320), rounds_for(5120));
        assert_eq!(r320, r5120, "RMSNorm round depth must not grow with width");
        assert!(r5120 < 260, "RMSNorm forward rounds {r5120}");
        println!("[T13 Packed] trunc 9 rounds/202 B, decomp 9, max 10, 1-round trunc mean {mean:.4} vs {exact:.4}, RMSNorm fwd {r5120} rounds at D=320 and D=5120");
    }
    // -----------------------------------------------------------------------------------------------------
    // Test 14: (t, N, e) = (3, 13, 2) Native Fountain LoRA Training Under 2 Liars + 2 Dead + 2 Stragglers
    // -----------------------------------------------------------------------------------------------------
    #[test]
    fn native_fountain_t3_n13_e2_liars_dead_stragglers_lora_adamw_bit_identical() {
        let cfg = hybrid_micro_config();
        let base = BonsaiBaseTrunk::random(cfg.clone(), 4, 0xA131);
        let loras_init = init_loras_f64(&cfg, LoraProfile::AllLinear, 4, 0xA132);
        let ds = synth_dataset(cfg.vocab_size, 1, 1, 8, 0xA133);
        let mbs: Vec<(&[usize], &[usize])> = ds.iter().map(|(x, y)| (x.as_slice(), y.as_slice())).collect();
        let steps = 10usize;
        let prec = PrecisionContract::default();

        let mut loras_oracle = loras_init.clone();
        let mut opt_oracle = {
            let refs: Vec<&LoraAdapterF64> = loras_oracle.iter().flat_map(|l| l.active_refs()).collect();
            AdamWOracleF64::new(&refs, 8e-3, 0.01)
        };
        let mut losses_f64 = Vec::with_capacity(steps);
        for _ in 0..steps {
            let (loss, grads) = forward_backward_f64(&base, &loras_oracle, &mbs, 1, 8, 4);
            losses_f64.push(loss);
            let mut muts: Vec<&mut LoraAdapterF64> = loras_oracle.iter_mut().flat_map(|l| l.active_muts()).collect();
            let grefs: Vec<&AdapterGradF64> = grads.iter().flat_map(|g| g.active_refs()).collect();
            opt_oracle.step_adapters(&mut muts, &grefs);
        }

        let pf_backend = || {
            let mut pf_cfg = PackedFountainConfig::deterministic_for_test(0xA134, StreamParams::insecure_test(64), 32, 8, 4);
            pf_cfg.shamir_dropouts = 2;
            pf_cfg.shamir_liars = 2;
            pf_cfg.shamir_liar_stride = 31;
            PackedFountainTrainBackend::new(pf_cfg).unwrap()
        };
        let train = |ctx: &mut MpcCtx, steps: usize| -> (Vec<f64>, PackedFountainTrainBackend) {
            let mut be = pf_backend();
            let mut loras: Vec<LayerLoraM61> =
                loras_init.iter().map(|ll| LayerLoraM61::from_f64(ll, ctx, prec.frac_master)).collect();
            let mut opt = {
                let refs: Vec<&LoraAdapterM61> = loras.iter().flat_map(|l| l.active_refs()).collect();
                M61LoraOptimizer::new(M61OptimizerConfig::adamw(8e-3, 0.01), prec, &refs, ctx)
            };
            let mut losses = Vec::with_capacity(steps);
            for _ in 0..steps {
                let out = forward_backward_m61(
                    &base,
                    &loras,
                    &mbs,
                    1,
                    8,
                    4,
                    prec,
                    CheckpointStrategy::ResidualPairB2,
                    ctx,
                    &mut be,
                )
                .unwrap();
                losses.push(ctx.open_f64(out.loss_sh, prec.frac_act));
                let mut muts: Vec<&mut LoraAdapterM61> = loras.iter_mut().flat_map(|l| l.active_muts()).collect();
                let grefs: Vec<&AdapterGradM61> = out.grads.iter().flat_map(|g| g.active_refs()).collect();
                opt.step_adapters(&mut muts, &grefs, ctx);
            }
            (losses, be)
        };

        // Clean (1, 3, 0) reference run.
        let mut ctx3 = MpcCtx::new(0xA135, prec.frac_act);
        let (losses3, _) = train(&mut ctx3, steps);
        assert_eq!(ctx3.byzantine_audit().values_corrected, 0);

        // (3, 13, 2): 7 vendors (<= 2 holders each, so a whole vendor turning Byzantine is still corrected in-band),
        // holders 4 and 9 dead, 0 and 7 ten times slower, 2 and 11 lying on 3% of EVERY kind of value they send.
        let vendors = vec![0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6];
        let committee = Committee::new(3, 13, 2).unwrap().with_vendors(vendors, 2).unwrap();
        assert!(committee.vendor_compromise_corrected());
        assert_eq!(committee.max_stragglers(), 5);
        assert!(Committee::new(3, 13, 2).unwrap().with_vendors(vec![0; 13], 3).is_err(), "one vendor > t holders");
        assert!(Committee::new(3, 10, 4).is_err(), "N < t + 1 + 2e");
        let faults = FaultPlan {
            dead: vec![4, 9],
            slow: vec![0, 7],
            liars: vec![2, 11],
            lie_per_mille: 30,
            lie_kinds: OpenKind::ALL,
            evict_blamed: false,
            seed: 0xA136,
        };
        let mut bad_faults = faults.clone();
        bad_faults.liars = vec![1, 2, 11];
        assert!(MpcCtx::with_committee(1, prec.frac_act, committee.clone(), bad_faults).is_err(), "3 liars > e");
        let mut ctx13 = MpcCtx::with_committee(0xA137, prec.frac_act, committee.clone(), faults.clone()).unwrap();
        let (losses13, be13) = train(&mut ctx13, steps);

        // Every opened loss is bit-identical to the clean 3-party run: zero aborts, zero retries, zero drift.
        assert_eq!(losses13, losses3, "(3, 13, 2) Byzantine training must be bit-identical to the clean (1, 3, 0) run");
        let gap = (losses13[steps - 1] - losses_f64[steps - 1]).abs();
        assert!(gap < 0.002, "final loss {:.5} vs f64 oracle {:.5} (gap {gap:.6})", losses13[steps - 1], losses_f64[steps - 1]);
        assert!(losses13[steps - 1] < losses13[0] - 0.2, "loss must converge: {:.4} -> {:.4}", losses13[0], losses13[steps - 1]);
        assert_eq!(ctx13.audit_overflow_count(), 0);

        let a = ctx13.byzantine_audit().clone();
        assert_eq!(a.blamed_holders, vec![2, 11], "exactly the two liars are blamed");
        assert!(a.evicted.is_empty());
        for kind in [OpenKind::Beaver, OpenKind::MatrixMask, OpenKind::MaskedSum, OpenKind::BinaryAnd, OpenKind::B2a, OpenKind::Conversion] {
            assert!(a.lies_by_kind[kind as usize] > 0, "liars must strike {kind:?} openings");
            assert!(a.corrected_by_kind[kind as usize] > 0, "{kind:?} openings must be corrected in-band");
        }
        assert!(a.values_corrected > 0 && a.values_corrected <= a.lies_injected);
        assert!(a.slash_receipts.iter().all(|r| r.holder == 2 || r.holder == 11));
        assert!(a.slash_receipts.iter().all(|r| r.sent != r.expected));
        assert_eq!(a.dead_skipped, 2 * a.openings, "both dead holders skipped on every opening");
        assert_eq!(a.stragglers_skipped, 3 * a.openings, "11 live holders, quorum t + 1 + 2e = 8");
        assert!(a.hedged_latency_us * 3 < a.wait_all_latency_us, "hedged quorum must not wait on the 10x stragglers");
        assert_eq!(a.checked_openings, a.openings, "every opening runs SCRAPE / syndrome checks");
        assert_eq!(be13.audit.shamir_honest_blamed, 0);
        assert!(be13.audit.masked_input_conversions > 0 && be13.audit.masked_output_conversions > 0);

        // Eviction: liars lying on every value are blamed on their first opening, slashed, and excluded; the quorum
        // then shrinks to t + 1 + 2 (e - evicted) and the step still matches the clean run bit for bit.
        let mut evict_faults = faults;
        evict_faults.lie_per_mille = 1000;
        evict_faults.evict_blamed = true;
        let mut ctx_ev = MpcCtx::with_committee(0xA138, prec.frac_act, committee, evict_faults).unwrap();
        let (losses_ev, _) = train(&mut ctx_ev, 1);
        assert_eq!(losses_ev[0], losses3[0]);
        let ev = ctx_ev.byzantine_audit();
        assert_eq!(ev.blamed_holders, vec![2, 11]);
        assert_eq!(ev.evicted, vec![2, 11]);
        assert!(ev.slash_receipts.iter().any(|r| r.holder == 2) && ev.slash_receipts.iter().any(|r| r.holder == 11));
        println!(
            "[T14 (3,13,2)] loss {:.4}->{:.4} (f64 {:.4}, gap {gap:.6}) bit-identical to (1,3,0) | openings={} corrected={} lies={} by_kind={:?} | stragglers_skipped={} dead_skipped={} hedged/wait-all latency={}/{} us | receipts={}",
            losses13[0],
            losses13[steps - 1],
            losses_f64[steps - 1],
            a.openings,
            a.values_corrected,
            a.lies_injected,
            a.corrected_by_kind,
            a.stragglers_skipped,
            a.dead_skipped,
            a.hedged_latency_us,
            a.wait_all_latency_us,
            a.slash_receipts.len(),
        );
    }
    // -----------------------------------------------------------------------------------------------------
    // Test 15: (3, 13, 2) Primitives, Z_q Conversions, Sprayed & Split-Key RLWE Backends Under Heavy Lying
    // -----------------------------------------------------------------------------------------------------
    #[test]
    fn tn_e_primitives_and_backends_exact_under_liars_on_every_kind() {
        let committee = Committee::new(3, 13, 2).unwrap();
        let faults = FaultPlan {
            dead: vec![5],
            slow: vec![1],
            liars: vec![3, 12],
            lie_per_mille: 300,
            lie_kinds: OpenKind::ALL,
            evict_blamed: false,
            seed: 0xB0B,
        };
        let mut ctx = MpcCtx::with_committee(0xB0C, 18, committee.clone(), faults).unwrap();
        let mut ctx3 = MpcCtx::new(0xB0D, 18);
        let mut rng = DetRng::new(0xB0E);
        let vals: Vec<i64> = (0..400).map(|i| {
            let v = (rng.next_u64() >> (64 - 40)) as i64;
            if i % 2 == 0 { v } else { -v }
        }).collect();
        let xs: Vec<Sh> = vals.iter().map(|&v| ctx.share_int(v as i128)).collect();
        let xs3: Vec<Sh> = vals.iter().map(|&v| ctx3.share_int(v as i128)).collect();

        let tr = ctx.trunc_slice(&xs, 13);
        for (&v, &t) in vals.iter().zip(&tr) {
            assert_eq!(ctx.open_raw(t), (v + (1 << 12)).div_euclid(1 << 13));
        }
        let ys: Vec<Sh> = xs.iter().rev().copied().collect();
        let lt = ctx.lt_m61_slice(&xs, &ys);
        for (i, &l) in lt.iter().enumerate() {
            assert_eq!(ctx.open_raw(l), (vals[i] < vals[vals.len() - 1 - i]) as i64);
        }
        let bits = ctx.bit_decompose_slice(&xs[..8], SIGNED_OFFSET, 61);
        for (e, &v) in vals[..8].iter().enumerate() {
            let off = (v as i128 + SIGNED_OFFSET as i128) as u64;
            for j in 0..61 {
                assert_eq!(ctx.open_raw(bits[e * 61 + j]) as u64, (off >> j) & 1);
            }
        }
        // Nonlinearities are deterministic exact protocols: bit-identical to the clean 3-party committee.
        let pos: Vec<Sh> = (0..64).map(|i| ctx.share_f64(0.05 + i as f64 * 0.37, 18)).collect();
        let pos3: Vec<Sh> = (0..64).map(|i| ctx3.share_f64(0.05 + i as f64 * 0.37, 18)).collect();
        let sig: Vec<Sh> = (0..64).map(|i| ctx.share_f64(-9.0 + i as f64 * 0.29, 18)).collect();
        let sig3: Vec<Sh> = (0..64).map(|i| ctx3.share_f64(-9.0 + i as f64 * 0.29, 18)).collect();
        let open_all = |c: &MpcCtx, v: &[Sh]| -> Vec<i64> { v.iter().map(|&s| c.open_raw(s)).collect() };
        let r13 = ctx.inv_sqrt_m61_scaled_slice(&pos, 18, 18);
        let r3 = ctx3.inv_sqrt_m61_scaled_slice(&pos3, 18, 18);
        assert_eq!(open_all(&ctx, &r13), open_all(&ctx3, &r3));
        let r13 = ctx.recip_m61_scaled_slice(&pos, 18, 18);
        let r3 = ctx3.recip_m61_scaled_slice(&pos3, 18, 18);
        assert_eq!(open_all(&ctx, &r13), open_all(&ctx3, &r3));
        let r13 = ctx.sigmoid_m61_slice(&sig, 18);
        let r3 = ctx3.sigmoid_m61_slice(&sig3, 18);
        assert_eq!(open_all(&ctx, &r13), open_all(&ctx3, &r3));
        let r13 = ctx.max_rows_m61(&xs[..60], &[20, 25, 15]);
        let r3 = ctx3.max_rows_m61(&xs3[..60], &[20, 25, 15]);
        assert_eq!(open_all(&ctx, &r13), open_all(&ctx3, &r3));

        // M61 <-> Z_q conversions (ModQ openings) and the 2-prime CRT lift.
        let small: Vec<Sh> = vals.iter().take(64).map(|&v| ctx.share_int((v >> 12) as i128)).collect();
        let limbs = ctx.convert_m61_to_mod_qs_slice(&small, &[P31_A as u64, P31_B as u64]);
        for (i, &v) in vals.iter().take(64).enumerate() {
            let y = (v >> 12) as i128;
            assert_eq!(ctx.open_mod_q_client(&limbs[0][i], P31_A as u64), y.rem_euclid(P31_A as i128) as u64);
        }
        let back = ctx.convert_crt2_to_m61_slice(&limbs[0], P31_A as u64, &limbs[1], P31_B as u64, INV_P31_A_MOD_P31_B);
        for (i, &v) in vals.iter().take(64).enumerate() {
            assert_eq!(ctx.open_raw(back[i]), v >> 12);
        }

        // Public GEMM backends over the 13-holder committee: per-holder sprays and Shamir-shared RLWE split key.
        let (b, k, n) = (2usize, 64usize, 16usize);
        let x_int: Vec<i64> = (0..b * k).map(|i| ((i * 29) % 301) as i64 - 150).collect();
        let w_int: Vec<i32> = (0..k * n).map(|i| ((i * 7) % 3) as i32 - 1).collect();
        let x_sh: Vec<Sh> = x_int.iter().map(|&v| ctx.share_int(v as i128)).collect();
        let want: Vec<i64> =
            (0..b * n).map(|idx| (0..k).map(|c| x_int[(idx / n) * k + c] * w_int[c * n + idx % n] as i64).sum()).collect();
        let mut spray = SprayedDropletTrainBackend::new(SprayedConfig::deterministic_for_test(0xB0F));
        let y = spray.public_gemm_m61(1, &x_sh, &w_int, b, k, n, &mut ctx, 18, 9).unwrap();
        assert_eq!(open_all(&ctx, &y), want);
        assert_eq!(spray.fleet_ids_dispatched, (1..=13).collect::<Vec<u64>>(), "13 holders, 13 disjoint fleets");
        let mut stream = SingleKskMultiAStreamTrainBackend::new_for_committee(StreamParams::insecure_test(64), 0xB10, &committee);
        let y = stream.public_gemm_m61(2, &x_sh, &w_int, b, k, n, &mut ctx, 18, 9).unwrap();
        assert_eq!(open_all(&ctx, &y), want);
        let mut stream3 = SingleKskMultiAStreamTrainBackend::new(StreamParams::insecure_test(64), 0xB11);
        assert!(stream3.public_gemm_m61(3, &x_sh, &w_int, b, k, n, &mut ctx, 18, 9).is_err(), "key/committee mismatch");

        assert_eq!(ctx.audit_overflow_count(), 0);
        let a = ctx.byzantine_audit();
        assert_eq!(a.blamed_holders, vec![3, 12]);
        for kind in [OpenKind::Beaver, OpenKind::MaskedSum, OpenKind::BinaryAnd, OpenKind::B2a, OpenKind::ModQ] {
            assert!(a.corrected_by_kind[kind as usize] > 0, "{kind:?} openings must be corrected in-band");
        }
        assert_eq!(a.dead_skipped, a.openings);
        assert_eq!(a.stragglers_skipped, 4 * a.openings, "12 live holders, quorum 8");
        println!("[T15 (3,13,2) primitives] openings={} corrected={} lies={} by_kind={:?}", a.openings, a.values_corrected, a.lies_injected, a.corrected_by_kind);
    }

    // -----------------------------------------------------------------------------------------------------
    // T16: Third-party Ed448 + BLAKE3 Merkle SlashReceipt verification, FraudProofEnvelope export & tamper rejection
    // -----------------------------------------------------------------------------------------------------
    #[test]
    fn falsifier_slash_receipt_third_party_ed448_merkle_verify_and_tamper_reject() {
        // 1. (3, 13, 2) with 2 liars across BOTH prime (M61, P31_A, P31_B) and binary (GF(2^4)) openings, no eviction.
        let committee = Committee::new(3, 13, 2).unwrap();
        let faults = FaultPlan {
            dead: vec![4, 9],
            slow: vec![0, 7],
            liars: vec![2, 11],
            lie_per_mille: 400,
            lie_kinds: OpenKind::ALL,
            evict_blamed: false,
            seed: 0xF160,
        };
        let mut ctx = MpcCtx::with_committee(0xF161, 18, committee.clone(), faults.clone()).unwrap();
        let xs: Vec<Sh> = (0..96).map(|i| ctx.share_f64(-2.0 + 0.05 * i as f64, 18)).collect();
        let ys: Vec<Sh> = (0..96).map(|i| ctx.share_f64(1.5 - 0.03 * i as f64, 18)).collect();
        let _ = ctx.mul_raw_slice(&xs, &ys);
        let _ = ctx.trunc_slice(&xs, 18);
        let _ = ctx.mask_matrix(&xs, 8, 12);
        let limbs = ctx.convert_m61_to_mod_qs_slice(&xs[..48], &[P31_A as u64, P31_B as u64]);
        let _ = ctx.convert_crt2_to_m61_slice(&limbs[0], P31_A as u64, &limbs[1], P31_B as u64, INV_P31_A_MOD_P31_B);

        let roster = ctx.holder_roster().clone();
        let sid = *ctx.session_id();
        let receipts = ctx.byzantine_audit().slash_receipts.clone();
        assert!(receipts.len() >= 8, "expected prime + binary slash receipts, got {}", receipts.len());
        let mut saw_prime = false;
        let mut saw_bin = false;
        for r in &receipts {
            r.verify(&committee, &roster, &sid, &[]).unwrap_or_else(|e| panic!("valid receipt failed verify: {e}"));
            // JSON round-trip check
            let rt: SlashReceipt = serde_json::from_str(&serde_json::to_string(r).unwrap()).unwrap();
            rt.verify(&committee, &roster, &sid, &[]).unwrap();
            if r.field_modulus != 0 {
                saw_prime = true;
            } else {
                saw_bin = true;
            }
        }
        assert!(saw_prime && saw_bin, "must verify both prime-field and GF(2^k) binary receipts");

        // Adversarial tamper matrix on both a prime receipt and a binary receipt.
        let prime_r = receipts.iter().find(|r| r.field_modulus != 0).unwrap().clone();
        let bin_r = receipts.iter().find(|r| r.gf2_k != 0).unwrap().clone();

        for base_r in [&prime_r, &bin_r] {
            // (a) Tampered `sent`
            let mut t = base_r.clone();
            t.sent ^= 1;
            assert!(t.verify(&committee, &roster, &sid, &[]).is_err(), "tampered sent must fail");

            // (b) Tampered `expected`
            let mut t = base_r.clone();
            t.expected ^= 1;
            assert!(t.verify(&committee, &roster, &sid, &[]).is_err(), "tampered expected must fail");

            // (c) Framing an honest holder
            let mut t = base_r.clone();
            t.holder = 1;
            assert!(t.verify(&committee, &roster, &sid, &[]).is_err(), "framed honest holder must fail");

            // (d) Cross-session replay
            let mut bad_sid = sid;
            bad_sid[0] ^= 0xFF;
            assert!(base_r.verify(&committee, &roster, &bad_sid, &[]).is_err(), "cross-session replay must fail");

            // (e) Cross-opening replay
            let mut t = base_r.clone();
            t.opening_seq += 1;
            assert!(t.verify(&committee, &roster, &sid, &[]).is_err(), "cross-opening replay must fail");

            // (f) Forged liar Ed448 signature
            let mut t = base_r.clone();
            t.liar_attestation.signature[0] ^= 0x80;
            assert!(t.verify(&committee, &roster, &sid, &[]).is_err(), "forged liar sig must fail");

            // (g) Forged corroborator Ed448 signature
            let mut t = base_r.clone();
            t.corroborators[0].signature[10] ^= 0x01;
            assert!(t.verify(&committee, &roster, &sid, &[]).is_err(), "forged corroborator sig must fail");

            // (h) Forged Merkle sibling hash
            if !base_r.liar_attestation.merkle_proof.is_empty() {
                let mut t = base_r.clone();
                t.liar_attestation.merkle_proof[0].sibling[0] ^= 0x40;
                assert!(t.verify(&committee, &roster, &sid, &[]).is_err(), "forged merkle sibling must fail");

                let mut t = base_r.clone();
                t.corroborators[0].merkle_proof[0].sibling_is_right = !t.corroborators[0].merkle_proof[0].sibling_is_right;
                assert!(t.verify(&committee, &roster, &sid, &[]).is_err(), "forged merkle direction must fail");
            }

            // (i) Insufficient corroborators (t + e_live < t + 1 + e_live)
            let mut t = base_r.clone();
            t.corroborators.truncate(committee.t + committee.e);
            assert!(t.verify(&committee, &roster, &sid, &[]).is_err(), "insufficient corroborators must fail");

            // (j) Duplicate corroborator holder
            let mut t = base_r.clone();
            t.corroborators[1] = t.corroborators[0].clone();
            assert!(t.verify(&committee, &roster, &sid, &[]).is_err(), "duplicate corroborator must fail");

            // (k) Already-evicted holder cannot corroborate
            let corr_h = base_r.corroborators[0].holder;
            assert!(base_r.verify(&committee, &roster, &sid, &[corr_h]).is_err(), "evicted corroborator must fail");
        }

        // (l) Wrong bit_lane on binary receipt
        let mut t = bin_r.clone();
        t.bit_lane = (t.bit_lane + 1) % 64;
        assert!(t.verify(&committee, &roster, &sid, &[]).is_err(), "wrong bit_lane must fail");

        // (m) FraudProofEnvelope export: the liar's signed attestation is `stmt_a`, the receipt rides in aux_evidence.
        let others = MpcCtx::with_committee(0xF163, 18, committee.clone(), FaultPlan::default()).unwrap().holder_roster().clone();
        for base_r in [&prime_r, &bin_r] {
            let env = base_r.to_fraud_envelope(&roster).unwrap();
            let env = FraudProofEnvelope::from_bytes(&env.to_bytes()).unwrap();
            env.verify().unwrap_or_else(|e| panic!("envelope must verify: {e}"));
            assert_eq!(env.stmt_a.kind, FraudKind::OffCodewordShare);
            assert_eq!(env.stmt_a.round_or_step, base_r.opening_seq);
            assert_eq!(env.stmt_a.session_id, sid);
            assert_eq!(env.stmt_a.accused_operator, roster.member(base_r.holder).unwrap().operator);
            assert!(env.equivocation_b.is_none());
            let back = SlashReceipt::from_fraud_envelope(&env, &roster).unwrap();
            assert_eq!(&back, base_r);
            back.verify(&committee, &roster, &sid, &[]).unwrap();

            let mut t = env.clone();
            t.stmt_a.payload_digest[0] ^= 1;
            assert!(t.verify().is_err(), "tampered payload digest must fail");
            assert!(SlashReceipt::from_fraud_envelope(&t, &roster).is_err());
            let mut t = env.clone();
            t.sig_a.0[100] ^= 1;
            assert!(t.verify().is_err(), "tampered envelope signature must fail");
            let honest = roster.member((base_r.holder + 1) % committee.n).unwrap();
            let t = FraudProofEnvelope { accused_pk: honest.pk, ..env.clone() };
            assert!(t.verify().is_err(), "swapped accused pk must fail");
            let t = FraudProofEnvelope { pq_root: honest.pq_root, ..env.clone() };
            assert!(t.verify().is_err(), "swapped pq root must fail");
            // Rewriting the receipt inside aux_evidence (forged corroborator signature) breaks the conviction.
            let mut forged = base_r.clone();
            forged.corroborators[0].signature[5] ^= 1;
            let t = FraudProofEnvelope { aux_evidence: serde_json::to_vec(&forged).unwrap(), ..env.clone() };
            assert!(t.verify().is_ok(), "aux_evidence is outside the signed statement");
            let r = SlashReceipt::from_fraud_envelope(&t, &roster).unwrap();
            assert!(r.verify(&committee, &roster, &sid, &[]).is_err(), "forged aux evidence must not convict");
            // Re-pointing aux_evidence at another liar's valid receipt fails the envelope binding.
            let other_liar = receipts.iter().find(|r| r.holder != base_r.holder).unwrap();
            let t = FraudProofEnvelope { aux_evidence: serde_json::to_vec(other_liar).unwrap(), ..env.clone() };
            assert!(SlashReceipt::from_fraud_envelope(&t, &roster).is_err(), "aux of another liar must not bind");
            // The same receipt does not export under a roster from another directory.
            assert!(SlashReceipt::from_fraud_envelope(&env, &others).is_err());
            assert!(back.verify(&committee, &others, &sid, &[]).is_err());
        }

        // 2. Eviction replay: chronological verification as liars are evicted one by one.
        let mut ev_faults = faults;
        ev_faults.evict_blamed = true;
        ev_faults.lie_per_mille = 1000;
        let mut ctx_ev = MpcCtx::with_committee(0xF162, 18, committee.clone(), ev_faults).unwrap();
        let xs_ev: Vec<Sh> = (0..32).map(|i| ctx_ev.share_int(i + 1)).collect();
        let _ = ctx_ev.mul_raw_slice(&xs_ev, &xs_ev);
        let _ = ctx_ev.trunc_slice(&xs_ev, 4);
        let ev_roster = ctx_ev.holder_roster().clone();
        let ev_sid = *ctx_ev.session_id();
        let mut ev_receipts = ctx_ev.byzantine_audit().slash_receipts.clone();
        ev_receipts.sort_by_key(|r| r.opening_seq);
        let mut evicted_prior: Vec<usize> = Vec::new();
        let mut i = 0;
        while i < ev_receipts.len() {
            let seq = ev_receipts[i].opening_seq;
            let mut newly = Vec::new();
            while i < ev_receipts.len() && ev_receipts[i].opening_seq == seq {
                ev_receipts[i].verify(&committee, &ev_roster, &ev_sid, &evicted_prior).unwrap();
                newly.push(ev_receipts[i].holder);
                i += 1;
            }
            for h in newly {
                if !evicted_prior.contains(&h) {
                    evicted_prior.push(h);
                }
            }
        }
        assert_eq!(ctx_ev.byzantine_audit().evicted, vec![2, 11]);
    }

    // -----------------------------------------------------------------------------------------------------
    // T17: Client-boundary Byzantine share recovery (M61 & F_q) under corrupted first t+1 lanes
    // -----------------------------------------------------------------------------------------------------
    #[test]
    fn falsifier_client_boundary_byzantine_corruption_recovery_m61_and_mod_q() {
        for (t, n, e) in [(3usize, 13usize, 2usize), (8, 31, 4)] {
            let committee = Committee::new(t, n, e).unwrap();
            let faults = FaultPlan { dead: vec![0], ..FaultPlan::default() };
            let mut ctx = MpcCtx::with_committee(0xF170 + n as u64, 18, committee, faults).unwrap();

            // Corrupt `e` lanes right inside the FIRST `t + 1` non-dead holders (holders 1..=e)!
            let secret: i64 = -123_456_789;
            let sh = ctx.share_int(secret as i128);
            let mut tampered_lanes = sh.lanes().to_vec();
            for h in 1..=e {
                tampered_lanes[h] = m61_add(tampered_lanes[h], 0xDEAD_BEEF + h as u64);
            }
            let tampered_sh = Sh::from_lanes(&tampered_lanes);
            assert_eq!(ctx.open_raw(tampered_sh), secret, "open_raw must recover secret despite {e} corrupted first lanes");

            for q in [P31_A as u64, P31_B as u64, dark_pouw::stream_reinspire::Q_STREAM] {
                let v = 98_765_432 % q;
                let shq = ctx.share_mod_q(v, q);
                let mut qlanes = shq.lanes().to_vec();
                for h in 1..=e {
                    qlanes[h] = (qlanes[h] + 777 * h as u64 + 1) % q;
                }
                let tampered_q = ShQ::from_lanes(&qlanes);
                assert_eq!(
                    ctx.open_mod_q_client(&tampered_q, q),
                    v,
                    "open_mod_q_client(q={q}) must recover secret despite {e} corrupted first lanes"
                );
            }
        }
    }

    // -----------------------------------------------------------------------------------------------------
    // T18: StreamBackend t-mismatch guard, sign-bit boundary, FaultPlan duplicates, & PadLease reclamation
    // -----------------------------------------------------------------------------------------------------
    #[test]
    fn falsifier_stream_t_mismatch_sign_bit_boundary_fault_dups_and_pad_reclamation() {
        // 1. Same N=13, different t (t=3 vs t=2) MUST be rejected by SingleKskMultiAStreamTrainBackend!
        let c_t3 = Committee::new(3, 13, 2).unwrap();
        let c_t2 = Committee::new(2, 13, 2).unwrap();
        let mut stream_t3 = SingleKskMultiAStreamTrainBackend::new_for_committee(StreamParams::insecure_test(64), 0xF180, &c_t3);
        let mut ctx_t2 = MpcCtx::with_committee(0xF181, 18, c_t2, FaultPlan::default()).unwrap();
        let x: Vec<Sh> = (0..16).map(|i| ctx_t2.share_int(i + 1)).collect();
        let w = vec![1i32; 16 * 8];
        let err = stream_t3
            .public_gemm_m61(1, &x, &w, 1, 16, 8, &mut ctx_t2, 18, 9)
            .expect_err("same-N different-t committee mismatch must be rejected");
        assert!(err.contains("t=3") && err.contains("t=2"), "unexpected error: {err}");

        // 2. Tight sign-bit boundary: eff_bits == plane_bits must slice into >= 2 planes (0% RLWE bit-flips).
        let mut ctx3 = MpcCtx::new(0xF182, 18);
        let mut stream3 = SingleKskMultiAStreamTrainBackend::new(StreamParams::insecure_test(64), 0xF183);
        let (b, k, n) = (2usize, 32usize, 8usize);
        let w_big: Vec<i32> = (0..k * n).map(|i| if i % 2 == 0 { 127 } else { -127 }).collect();
        let x_big: Vec<i64> = (0..b * k).map(|i| if i % 2 == 0 { 8000 } else { -8000 }).collect();
        let x_big_sh: Vec<Sh> = x_big.iter().map(|&v| ctx3.share_int(v as i128)).collect();
        let y_sh = stream3.public_gemm_m61(2, &x_big_sh, &w_big, b, k, n, &mut ctx3, 18, 13).unwrap();
        for r in 0..b {
            for j in 0..n {
                let want: i64 = (0..k).map(|c| x_big[r * k + c] * w_big[c * n + j] as i64).sum();
                assert_eq!(ctx3.open_raw(y_sh[r * n + j]), want, "tight sign-bit boundary must have 0 bit-flips");
            }
        }

        // 3. FaultPlan::validate must reject duplicate indices in dead, slow, and liars.
        assert!(FaultPlan { dead: vec![1, 1], ..FaultPlan::default() }.validate(&c_t3).is_err());
        assert!(FaultPlan { slow: vec![2, 2], ..FaultPlan::default() }.validate(&c_t3).is_err());
        assert!(FaultPlan { liars: vec![3, 3], ..FaultPlan::default() }.validate(&c_t3).is_err());

        // 4. OfflineDealer PadLease RAII reclamation: zero unbounded memory growth!
        assert_eq!(ctx3.live_matrix_pad_count(), 0);
        let kept_transpose = {
            let mut last_t = None;
            for iter in 0..40 {
                let m: Vec<Sh> = (0..16).map(|i| ctx3.share_int((iter + i) as i128)).collect();
                let mm = ctx3.mask_matrix(&m, 4, 4);
                if iter == 39 {
                    last_t = Some(mm.transpose());
                }
            }
            // Only the 1 pad referenced by `last_t` should remain live (all 39 earlier dropped pads reclaimed!).
            assert_eq!(ctx3.live_matrix_pad_count(), 1);
            last_t.unwrap()
        };
        assert_eq!(ctx3.live_matrix_pad_count(), 1);
        drop(kept_transpose);
        assert_eq!(ctx3.live_matrix_pad_count(), 0, "all matrix pads must be reclaimed & zeroized on drop");
    }

    // -----------------------------------------------------------------------------------------------------
    // T19: Verifiable Multi-Dealer Preprocessing & Beaver Triple Sacrifice Verification
    // -----------------------------------------------------------------------------------------------------
    #[test]
    fn falsifier_multi_dealer_sharing_and_beaver_triple_sacrifice_byzantine_rejection() {
        let committee = Committee::new(3, 13, 2).unwrap();
        let mut ctx = MpcCtx::with_committee(0xF190, 18, committee, FaultPlan::default()).unwrap();

        // 5 independent dealers contribute batches of 32 shares; dealers 1 and 3 corrupt one share off degree-t.
        let batch_len = 32usize;
        let mut dealer_batches = Vec::new();
        let mut honest_sum = vec![0u64; batch_len];
        for d in 0..5usize {
            let mut batch = Vec::with_capacity(batch_len);
            for i in 0..batch_len {
                let v = ((d as u64 + 1) * 1000 + i as u64 * 17) % M61;
                let mut sh = ctx.share_int(v as i128);
                if (d == 1 && i == 7) || (d == 3 && i == 25) {
                    let mut lanes = sh.lanes().to_vec();
                    lanes[5] = m61_add(lanes[5], 1); // breaks degree-t polynomial!
                    sh = Sh::from_lanes(&lanes);
                } else if d != 1 && d != 3 {
                    honest_sum[i] = m61_add(honest_sum[i], v);
                }
                batch.push(sh);
            }
            dealer_batches.push(batch);
        }
        let (combined, daudit) = ctx.combine_multi_dealer_shares(&dealer_batches).unwrap();
        assert_eq!(daudit.valid_dealers, vec![0, 2, 4]);
        assert_eq!(daudit.blamed_dealers, vec![1, 3]);
        for i in 0..batch_len {
            assert_eq!(ctx.open_u64(combined[i]), honest_sum[i]);
        }

        // Beaver triple sacrifice: 24 candidate pairs, 4 with corrupted c != a * b.
        let corrupt_set = [2usize, 9, 14, 21];
        let mut pairs = Vec::new();
        for i in 0..24usize {
            let a = (i as u64 + 3) * 101;
            let b = (i as u64 + 7) * 211;
            let c_true = m61_mul(a, b);
            let c = if corrupt_set.contains(&i) { m61_add(c_true, 1) } else { c_true };
            let ap = (i as u64 + 19) * 307;
            let bp = (i as u64 + 23) * 401;
            let cp = m61_mul(ap, bp);
            pairs.push((
                (ctx.share_int(a as i128), ctx.share_int(b as i128), ctx.share_int(c as i128)),
                (ctx.share_int(ap as i128), ctx.share_int(bp as i128), ctx.share_int(cp as i128)),
            ));
        }
        let (accepted, baudit) = ctx.verify_beaver_triples_sacrifice(&pairs);
        assert_eq!(baudit.triples_checked, 24);
        assert_eq!(baudit.triples_accepted, 20);
        assert_eq!(baudit.corrupt_triple_indices, corrupt_set.to_vec());
        for (a, b, c) in accepted {
            assert_eq!(m61_mul(ctx.open_u64(a), ctx.open_u64(b)), ctx.open_u64(c));
        }
    }

    // -----------------------------------------------------------------------------------------------------
    // T20: Large (t=8, N=31, e=4) Committee End-to-End Primitives + Training under 4 Liars + 4 Dead + 4 Slow
    // -----------------------------------------------------------------------------------------------------
    #[test]
    fn falsifier_large_committee_t8_n31_e4_end_to_end_training_bit_identical() {
        let committee = Committee::new(8, 31, 4).unwrap();
        assert_eq!(committee.quorum(4), 17);
        assert_eq!(committee.max_stragglers(), 14);
        let faults = FaultPlan {
            dead: vec![0, 10, 20, 30],
            slow: vec![1, 11, 21, 29],
            liars: vec![3, 13, 23, 27],
            lie_per_mille: 80,
            lie_kinds: OpenKind::ALL,
            evict_blamed: false,
            seed: 0xF200,
        };
        let prec = PrecisionContract::default();
        let mut ctx31 = MpcCtx::with_committee(0xF201, prec.frac_act, committee.clone(), faults).unwrap();
        let mut ctx3 = MpcCtx::new(0xF202, prec.frac_act);

        // 1. Primitives bit-identical to (1, 3, 0)
        let pos31: Vec<Sh> = (0..32).map(|i| ctx31.share_f64(0.1 + i as f64 * 0.41, 18)).collect();
        let pos3: Vec<Sh> = (0..32).map(|i| ctx3.share_f64(0.1 + i as f64 * 0.41, 18)).collect();
        let sig31: Vec<Sh> = (0..32).map(|i| ctx31.share_f64(-8.5 + i as f64 * 0.55, 18)).collect();
        let sig3: Vec<Sh> = (0..32).map(|i| ctx3.share_f64(-8.5 + i as f64 * 0.55, 18)).collect();
        let open_all = |c: &MpcCtx, v: &[Sh]| -> Vec<i64> { v.iter().map(|&s| c.open_raw(s)).collect() };
        let (r31, r3) = (ctx31.inv_sqrt_m61_scaled_slice(&pos31, 18, 18), ctx3.inv_sqrt_m61_scaled_slice(&pos3, 18, 18));
        assert_eq!(open_all(&ctx31, &r31), open_all(&ctx3, &r3));
        let (r31, r3) = (ctx31.recip_m61_scaled_slice(&pos31, 18, 18), ctx3.recip_m61_scaled_slice(&pos3, 18, 18));
        assert_eq!(open_all(&ctx31, &r31), open_all(&ctx3, &r3));
        let (r31, r3) = (ctx31.sigmoid_m61_slice(&sig31, 18), ctx3.sigmoid_m61_slice(&sig3, 18));
        assert_eq!(open_all(&ctx31, &r31), open_all(&ctx3, &r3));
        let (r31, r3) = (ctx31.ln_m61_slice(&pos31, 18), ctx3.ln_m61_slice(&pos3, 18));
        assert_eq!(open_all(&ctx31, &r31), open_all(&ctx3, &r3));

        // 2. End-to-end 2-layer hybrid forward + backward + AdamW step bit-identical to (1, 3, 0)!
        let cfg = hybrid_micro_config();
        let base = BonsaiBaseTrunk::random(cfg.clone(), 4, 0xF203);
        let loras_init = init_loras_f64(&cfg, LoraProfile::AllLinear, 4, 0xF204);
        let ds = synth_dataset(cfg.vocab_size, 1, 1, 4, 0xF205);
        let mbs: Vec<(&[usize], &[usize])> = ds.iter().map(|(x, y)| (x.as_slice(), y.as_slice())).collect();

        let run_one = |ctx: &mut MpcCtx| -> (f64, Vec<f64>) {
            let mut loras: Vec<LayerLoraM61> =
                loras_init.iter().map(|ll| LayerLoraM61::from_f64(ll, ctx, prec.frac_master)).collect();
            let mut opt = {
                let refs: Vec<&LoraAdapterM61> = loras.iter().flat_map(|l| l.active_refs()).collect();
                M61LoraOptimizer::new(M61OptimizerConfig::adamw(8e-3, 0.01), prec, &refs, ctx)
            };
            let mut be = ClearRefTrainBackend::new();
            let out = forward_backward_m61(&base, &loras, &mbs, 1, 4, 2, prec, CheckpointStrategy::ResidualPairB2, ctx, &mut be).unwrap();
            let loss = ctx.open_f64(out.loss_sh, prec.frac_act);
            let mut muts: Vec<&mut LoraAdapterM61> = loras.iter_mut().flat_map(|l| l.active_muts()).collect();
            let grefs: Vec<&AdapterGradM61> = out.grads.iter().flat_map(|g| g.active_refs()).collect();
            opt.step_adapters(&mut muts, &grefs, ctx);
            let a0 = loras[0].active_refs()[0].open_to_f64(ctx).a;
            (loss, a0)
        };
        let (loss3, a0_3) = run_one(&mut ctx3);
        let (loss31, a0_31) = run_one(&mut ctx31);
        assert_eq!(loss31, loss3, "(8, 31, 4) loss must be bit-identical to (1, 3, 0)");
        assert_eq!(a0_31, a0_3, "(8, 31, 4) AdamW updated weights must be bit-identical to (1, 3, 0)");
        assert_eq!(ctx31.audit_overflow_count(), 0);

        let a = ctx31.byzantine_audit();
        assert_eq!(a.blamed_holders, vec![3, 13, 23, 27], "exact 4 liars blamed, 0 honest blamed");
        assert_eq!(a.dead_skipped, 4 * a.openings);
        assert_eq!(a.stragglers_skipped, 10 * a.openings, "27 live holders, quorum 17 => 10 stragglers skipped");
        assert_eq!(a.checked_openings, a.openings);
        let roster = ctx31.holder_roster();
        let sid = ctx31.session_id();
        assert!(!a.slash_receipts.is_empty());
        for r in &a.slash_receipts {
            r.verify(&committee, roster, sid, &[]).unwrap_or_else(|e| panic!("(8,31,4) receipt verify failed: {e}"));
        }
        println!(
            "[T20 (8,31,4)] loss={loss31:.5} bit-identical to (1,3,0) | openings={} corrected={} lies={} receipts={}",
            a.openings, a.values_corrected, a.lies_injected, a.slash_receipts.len()
        );
    }
}
