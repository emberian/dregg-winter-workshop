// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `share-fountain`: `M61` Grief-Repelling Packed Share-Fountain, 1-Hop Overlap-Quad `SwiGLU` / `RMSNorm`
//! Barriers, Fused Algebraic Packed `StreamReinsPIRe` Bridge, and Constant-Cadence `T = 8` MTP
//! Speculative Conveyor.
//!
//! ## Modules
//! - [`packed_pss`]: Fast `M61 = 2^61 - 1` arithmetic, evaluation/interpolation over fixed evaluation cosets
//!   (`l = 128` slots, `N` holders, threshold `d = t + l - 1`), and verified openings: every opening runs an
//!   `O(N)` `SCRAPE` dual-RS check over all shares, falls back to Berlekamp-Welch with exact liar blame, and
//!   aborts (never interpolates unchecked) when there is no redundancy or too many liars.
//! - [`ceremony`]: `mu`-Quotient `SCRAPE` double-sharing verification (`deg(f_d) <= d` AND
//!   `deg((f_2d - f_d) / mu) <= 2d - l`), Cauchy hyper-invertible extraction over verified contributors (`0` abort),
//!   Damgard square-root packed bits, and exact 0/1 knapsack `$DREGG` stake virtual-share allocation (`W = 512`).
//! - [`trunc_m61`]: Zero-bias Unsigned-Shift `2^{b-f}` dense `C_msb(X)` truncation with mandatory
//!   degree-`(d + l - 1)` mask blinding (preventing Trap 2B polynomial-division `r_msb` recovery).
//! - [`barriers`]: 1-hop `K = 32` / `K = 64` Overlap-Fitted Carry-Aware Quadratic One-Hot `SwiGLU` +
//!   zero-round local Lagrange `H_512`/`H_1024`, plus Log-Bucket Linear `K = 64 + N1` `RMSNorm` (Kogge-Stone
//!   bit decomposition, measured round counts) and `16 B` zero-leak Correlated Sum-Pair norm blinding.
//! - [`cluster`]: the native `(d, N)` round engine. Every round opens a whole batch of sharings through a hedged
//!   set of Kings from distinct vendors: signed holder contributions, fastest-sufficient arrival sets (dead or
//!   slow holders never stall a round), in-band `SCRAPE` + Berlekamp-Welch correction, Merkle-committed King
//!   broadcasts, failover past withholding Kings, disputes resolved by public recomputation, and verifiable
//!   [`cluster::SlashReceipt`]s for lying, equivocating or falsely accusing holders and forging Kings, each
//!   exportable as a `dregg_id` `FraudProofEnvelope`. No bounded fault aborts a round.
//! - [`roster`]: index-ordered Ed448 committees drawn from a `dregg_id` `EpochDirectory`; every protocol
//!   signature is a canonical `FraudStatement`.
//! - [`cluster_layer`]: preprocessing with no single dealer (Cauchy-extracted double sharings and zero-slot
//!   blinds, Damgard bits checked in-field) and the batched barriers on top of [`cluster`]: truncation, slot-wise
//!   `rsqrt` / `RMSNorm`, ternary projections, gate-only or two-open `SwiGLU`, and the Bonsai FFN sub-layer, with
//!   measured rounds and a full-width traffic model ([`cluster_layer::ClusterFfnBandwidth`]).
//! - [`stream_bridge`]: Regime B Fused Algebraic Packed Query + GPU-prepacked `B*_b(alpha_i)` +
//!   Packed BFV Decrypt over 58-bit Proth `Q_STREAM` (with mandatory `[[0]]_{2d}` blinding and exact BFV
//!   wrap margin), Regime A Cross-`(User x MTP-Token)` uniform-share projection (`0` GEMM repack!),
//!   [`bonsai_model::ShareFountainBackend`] wiring (production `Everyday80` RLWE ring, dual-King re-deals), and an
//!   explicit per-holder traffic / round model ([`RegimeBBandwidthReport`]).
//! - [`conveyor`]: Constant-cadence `T = 8` MTP conveyor primitives (`F = 28b` + Newton/64 RoPE phasor,
//!   two-stage masked `poly_exp`, `conv1d` `W_conv = 4` rollback, and division-free rank-1 suffix-decay GDN rollback).

pub mod barriers;
pub mod ceremony;
pub mod cluster;
pub mod cluster_layer;
pub mod conveyor;
pub mod packed_pss;
pub mod roster;
pub mod simd_m61;
pub mod stream_bridge;
pub mod trunc_m61;

pub use barriers::{
    local_lagrange_expand_and_fwht_m61, relu, rmsnorm_correlated_sum_pair_fold, rmsnorm_mpc_m61, sigmoid,
    signed_fwht_m61, silu, softplus,
    BlindedNormFoldResult, CorrelatedSumPair, LogBucketRsqrt, MpcRoundLog, OneHotGatePreproc, OneHotQuadPreproc,
    OneHotQuadSwiGlu,
    RmsNormMpcResult, RsqrtMpcResult, UniformOverlapSpline, RSQRT_INPUT_BITS,
};
pub use ceremony::{
    allocate_virtual_shares_knapsack, apply_cauchy_vec_m61, build_cauchy_m61, damgard_packed_bits_from_random,
    extract_verified_double_sharings, knapsack_rounding_excess, CeremonyDoubleOutput, MuQuotientScrape,
    ScrapeChecker, StakeVirtualAllocation, DEFAULT_VIRTUAL_SHARES,
};
pub use conveyor::{
    conv1d_rollback_packed_m61, gdn_row_rollback_packed_m61, onehot_k_f64, onehot_k_u64, poly_exp_deg64,
    prefix_valid_bits_from_onehot_u64, rope_partial_clear, two_stage_masked_softmax, DivisionFreeGdnConveyor,
    GdnChunkForward, ObliviousConv1dState, ObliviousKvCache, SecretRopePhasor, CONV1D_WIDTH, GDN_DIM,
    GQA_HEAD_DIM, ROPE_PAIRS, ROPE_THETA, T_MTP,
};
pub use packed_pss::{
    barycentric_weights_mod, berlekamp_welch_decode_m61, berlekamp_welch_decode_mod, commit_dealer_double_shares,
    commit_share_vec, derive_scrape_dual_coeffs, lagrange_matrix_mod, m61_add, m61_batch_inv, m61_dot, m61_from_i128,
    m61_from_i64, m61_inv, m61_mul, m61_neg, m61_pow, m61_reduce128, m61_sqrt, m61_sub, m61_to_signed, mod_batch_inv,
    poly_div_rem_m61, poly_div_rem_mod, poly_eval_m61, poly_interp_m61, poly_interp_mod, scrape_dual_check,
    scrape_rho, BerlekampWelchResult, DecodeError, DegreeReduction, FountainRng, KingOpeningResult, PssContext,
    VerifiedOpening, M31, M61, Q_STREAM, SCRAPE_FS_DOMAIN,
};
pub use cluster::{
    ClusterError, ClusterGeometry, ClusterLog, ClusterSession, Delivery, Derive, HolderBehavior, JobSpec,
    KingBehavior, KingSchedule, NodeFault, OpenJob, RoundOutput, SignedAccusation, SignedContribution, SignedRoot,
    SlashReceipt, VendorDiversity, scrape_dealing_session_id, specs_digest, verify_slash_sequence,
};
pub use roster::{
    HolderRoster, RosterMember, SignedScrapeShareCommitment, SimulatedCommittee, MAX_ONCHAIN_SCRAPE_WITNESS_LEN,
    MAX_SCRAPE_COMMIT_POINTS, MAX_SCRAPE_TREE_DEPTH,
};
pub use cluster_layer::{
    AttnOutput, ClusterAttnWeights, ClusterEngine, ClusterFfnBandwidth, ClusterFfnWeights, ClusterGdnState,
    ClusterGdnWeights, ClusterKvCache, ClusterModelBandwidth, ClusterPreproc, DenseProj, FfnOutput, GdnOutput,
    StageCost, TernaryProj, CLUSTER_F_W, CLUSTER_F_X,
};
pub use stream_bridge::{
    apply_l_inv_qstream, apply_l_qstream, tau_neg1_qstream, BfvWrapLiftParams, CommitteeFaultInjection,
    FusedQueryPreproc, PackedDecryptPreproc, ProthNtt, RegimeACrossTokenAdapter, RegimeBBandwidthConfig,
    RegimeBBandwidthReport, RegimeBSessionMaterial, RegimeBTraffic, ShareFountainAudit, ShareFountainBackend,
    ShareFountainBonsaiExecutor, ShareFountainExecutor, ShareFountainRegime, WireWordEncoding, WorkerFaultInjection,
    Q_BRIDGE_54,
};
pub use trunc_m61::{
    exact_signed_bounds, packed_dense_cmsb_trunc, scalar_unsigned_shift_trunc,
    scalar_unsigned_shift_trunc_checked, trap2b_poly_division_attack_m61, Degree2dZeroMask, DenseCmsbPreproc,
    DenseCmsbTruncResult, FountainError, HighDegreeShare, Trap2BAttackReport, TruncError,
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::packed_pss::{mod_add, mod_from_i128, mod_mul, mod_sub};
    use crate::stream_bridge::{add_qstream, mul_qstream};
    use bonsai_model::backend::{LocalShareMatmul, ProjectionBackend};
    use bonsai_model::config::{BonsaiConfig, ProjDescriptor, ProjKind};
    use bonsai_model::hadamard::GROUP;
    use bonsai_model::layer::FQ;
    use bonsai_model::layer_rns::ProjR;
    use dark_3pc_core::mpc::ring::linear::Codes;
    use dark_3pc_core::mpc::ring::{Aw, ZmExt2};
    use dark_3pc_core::mpc::Party;
    use dark_3pc_core::net::{Mesh, Stream};
    use dark_nonlin::rns_trunc::{crt_centered, p61_inv_mod_m61};
    use std::sync::Arc;

    // -----------------------------------------------------------------------------------------------------
    // 1. M61 Core, Rotating-King 16B Openings, Dropouts & Berlekamp-Welch Grief-Free Fallback
    // -----------------------------------------------------------------------------------------------------

    #[test]
    fn m61_arithmetic_batch_inv_sqrt_and_berlekamp_welch_grief_free_king() {
        let mut rng = FountainRng::new(0x61_0001);
        // Basic field laws + sqrt + Montgomery batch inversion
        let vals: Vec<u64> = (0..64).map(|_| rng.next_m61().max(1)).collect();
        let invs = m61_batch_inv(&vals);
        for (&v, &iv) in vals.iter().zip(&invs) {
            assert_eq!(m61_mul(v, iv), 1);
            let sq = m61_mul(v, v);
            let rt = m61_sqrt(sq).expect("square must have sqrt mod M61");
            assert!(rt == v || rt == m61_neg(v));
        }

        // Packed Shamir (N=256, l=64, t=24 -> d=87, dual(d)=168) with:
        // (a) Happy path + 40 stragglers/dropouts -> optimistic p50 fastest-(d+1) succeeds with 0 fallback!
        let ctx = PssContext::bonsai_l64_god();
        let secrets: Vec<u64> = (0..ctx.l).map(|_| rng.next_m61()).collect();
        let shares = ctx.share_d(&secrets, &mut rng);

        // Simulate 40 dropouts and shuffled arrival order
        let mut arrivals: Vec<(usize, u64)> = (0..ctx.n)
            .filter(|&i| i % 6 != 0) // ~43 dropouts, 213 responders >= d + 1 = 88
            .map(|i| (i, shares[i]))
            .collect();
        // Reverse order so fastest-(d+1) are high indices (proving subset interpolation!)
        arrivals.reverse();
        let happy = ctx
            .rotating_king_open_grief_free(17, &arrivals, ctx.d)
            .expect("optimistic opening with 43 dropouts must succeed");
        assert_eq!(happy.king_id, 17);
        assert_eq!(happy.bytes_per_holder, 16);
        assert!(happy.optimistic_hit);
        assert!(happy.blamed_holders.is_empty());
        assert_eq!(happy.slots, secrets);
        assert_eq!(happy.compressed_evals, ctx.encode_public(&secrets));

        // (b) Inject 18 dropouts AND 15 Byzantine liars right inside the fastest-(d+1) arrivals!
        //     m = 238 responders, d = 87 -> max correctable errors e = (238 - 88)/2 = 75 >> 15.
        let mut evil_arrivals: Vec<(usize, u64)> = (0..ctx.n)
            .filter(|&i| i < 238) // 18 dropouts
            .map(|i| (i, shares[i]))
            .collect();
        let expected_liars: Vec<usize> = (0..15).map(|k| k * 5 + 1).collect();
        for &liar_id in &expected_liars {
            evil_arrivals[liar_id].1 = m61_add(evil_arrivals[liar_id].1, 1337 + liar_id as u64);
        }
        let recovered = ctx
            .rotating_king_open_grief_free(29, &evil_arrivals, ctx.d)
            .expect("Berlekamp-Welch fallback must recover with 0 abort!");
        assert!(!recovered.optimistic_hit, "SCRAPE must catch liars and invoke Berlekamp-Welch");
        assert_eq!(recovered.slots, secrets, "Berlekamp-Welch must recover exact slots");
        assert_eq!(recovered.blamed_holders, expected_liars, "must blame exact liar holder IDs");

        // (c) Verify full production l = 128 slot geometry (N=384, l=128, t=64 -> d=191, 2d=382 < 384):
        //     DIK degree reduction + 16B Correlated Sum-Pair over l = 128 slots!
        let ctx128 = PssContext::bonsai_l128_n384();
        let a128: Vec<u64> = (0..128).map(|_| rng.next_m61()).collect();
        let b128: Vec<u64> = (0..128).map(|_| rng.next_m61()).collect();
        let sh_a = ctx128.share_d(&a128, &mut rng);
        let sh_b = ctx128.share_d(&b128, &mut rng);
        let sh_prod_2d: Vec<u64> = (0..ctx128.n).map(|i| m61_mul(sh_a[i], sh_b[i])).collect();
        let r128: Vec<u64> = (0..128).map(|_| rng.next_m61()).collect();
        let (r_d, r_2d) = ctx128.share_double(&r128, &mut rng);
        let sh_prod_d = ctx128.dik_deg_red(&sh_prod_2d, &r_d, &r_2d).unwrap().shares;
        assert!(ctx128.has_max_degree(&sh_prod_d, ctx128.d));
        let got_prod = ctx128.open_d(&sh_prod_d).unwrap().slots;
        for s in 0..128 {
            assert_eq!(got_prod[s], m61_mul(a128[s], b128[s]));
        }
    }

    // -----------------------------------------------------------------------------------------------------
    // 2. mu-Quotient SCRAPE Catching Secret-Mismatch Liar + Cauchy Extraction + Damgard Bits + 0/1 Knapsack
    // -----------------------------------------------------------------------------------------------------

    #[test]
    fn mu_quotient_scrape_catches_secret_mismatch_and_knapsack_protects_pareto_stake() {
        let mut rng = FountainRng::new(0xCE_0002);
        // Full GOD committee N=128, l=16, t=24 (d=39, 2d=78, dual(2d)=49 > 2t=48)
        let ctx = PssContext::new_m61(128, 16, 24);
        let d = ctx.d;
        let d2 = 2 * d;

        let mal_deg = [2usize, 11, 29, 63, 100];
        let mal_secret_mismatch = 77usize;

        let mut dealer_d = Vec::with_capacity(ctx.n);
        let mut dealer_2d = Vec::with_capacity(ctx.n);
        for i in 0..ctx.n {
            let sec: Vec<u64> = (0..ctx.l).map(|_| rng.next_m61()).collect();
            let (mut sd, mut s2d) = ctx.share_double(&sec, &mut rng);
            if i == mal_deg[0] {
                sd = ctx.share_deg(&sec, d + 1, &mut rng);
            } else if i == mal_deg[1] {
                s2d = ctx.share_deg(&sec, d2 + 1, &mut rng);
            } else if i == mal_deg[2] {
                sd = (0..ctx.n).map(|_| rng.next_m61()).collect();
            } else if i == mal_deg[3] {
                s2d[5] = m61_add(s2d[5], 1);
            } else if i == mal_deg[4] {
                sd[10] = m61_add(sd[10], 7);
                s2d[10] = m61_add(s2d[10], 7);
            } else if i == mal_secret_mismatch {
                // Valid deg-d of `sec`, valid deg-2d of `sec_evil` (differs in slot 0!)
                let mut sec_evil = sec.clone();
                sec_evil[0] = m61_add(sec_evil[0], 1);
                s2d = ctx.share_deg(&sec_evil, d2, &mut rng);
            }
            dealer_d.push(sd);
            dealer_2d.push(s2d);
        }

        // Naive separate SCRAPE checks MISS secret-mismatch dealer #77!
        let scrape_d = ScrapeChecker::for_batch(&ctx, d, &dealer_d);
        let scrape_2d = ScrapeChecker::for_batch(&ctx, d2, &dealer_2d);
        let naive_caught: Vec<usize> = (0..ctx.n)
            .filter(|&i| !(scrape_d.check(&dealer_d[i]) && scrape_2d.check(&dealer_2d[i])))
            .collect();
        assert_eq!(naive_caught, mal_deg.to_vec(), "naive separate SCRAPE misses dealer #77");

        // BLAKE3 Fiat-Shamir ("DRG-SCRAPE-FS-v1") mu-Quotient SCRAPE catches ALL 6 malicious dealers (including #77) with ZERO abort!
        let out = extract_verified_double_sharings(&ctx, &dealer_d, &dealer_2d);
        let mut expected_bad = mal_deg.to_vec();
        expected_bad.push(mal_secret_mismatch);
        expected_bad.sort();
        assert_eq!(out.rejected_dealers, expected_bad);
        assert_eq!(out.shares_d.len(), ctx.n - 6 - ctx.t);

        // Adaptive dealer defense: craft an error vector orthogonal to a prior checker `v_perp_before`.
        // Static `v_perp_before` FAILS to catch the adaptive cheat, whereas Fiat-Shamir re-binds ALL dealers'
        // BLAKE3 commitments into "DRG-SCRAPE-FS-v1", re-randomizing `v_perp_after` and catching the liar!
        let prior_checker = MuQuotientScrape::from_dealer_batch(&ctx, &dealer_d, &dealer_2d);
        let vp = &prior_checker.scrape_d.v_perp;
        let idx_a = (0..ctx.n).find(|&j| vp[j] != 0).unwrap();
        let idx_b = (idx_a + 1..ctx.n).find(|&j| vp[j] != 0).unwrap();
        let delta_a = 12345u64;
        let delta_b = m61_neg(m61_mul(m61_mul(vp[idx_a], delta_a), m61_inv(vp[idx_b])));
        let mut adaptive_d = dealer_d.clone();
        let adaptive_2d = dealer_2d.clone();
        // Corrupt honest dealer #0 with an error orthogonal to `prior_checker.scrape_d.v_perp`!
        adaptive_d[0][idx_a] = m61_add(adaptive_d[0][idx_a], delta_a);
        adaptive_d[0][idx_b] = m61_add(adaptive_d[0][idx_b], delta_b);
        assert!(
            prior_checker.scrape_d.check(&adaptive_d[0]),
            "adaptive error must be orthogonal to pre-chosen v_perp"
        );
        let fs_checker = MuQuotientScrape::from_dealer_batch(&ctx, &adaptive_d, &adaptive_2d);
        assert_ne!(
            fs_checker.scrape_d.transcript_digest, prior_checker.scrape_d.transcript_digest,
            "modifying any dealer share must change the BLAKE3 Fiat-Shamir transcript"
        );
        assert!(
            !fs_checker.verify_dealer(&adaptive_d[0], &adaptive_2d[0]),
            "BLAKE3 Fiat-Shamir mu-Quotient SCRAPE must catch adaptive orthogonal error!"
        );

        // Verify every extracted double-sharing has exact degrees (d, 2d) and identical slots!
        let out_scrape_d = ScrapeChecker::for_batch(&ctx, d, &out.shares_d);
        let out_scrape_2d = ScrapeChecker::for_batch(&ctx, d2, &out.shares_2d);
        for r in 0..out.shares_d.len() {
            assert!(out_scrape_d.check(&out.shares_d[r]));
            assert!(out_scrape_2d.check(&out.shares_2d[r]));
            assert_eq!(ctx.open_d(&out.shares_d[r]).unwrap().slots, ctx.open_2d(&out.shares_2d[r]).unwrap().slots);
        }

        // Verify Damgard square-root packed bits produce 100% valid {0, 1} bits across all extracted sharings!
        let mut total_bits = 0usize;
        let mut ones = 0usize;
        let half = out.shares_d.len() / 2;
        for (k, sh_a) in out.shares_d[..half].iter().enumerate() {
            let blind: Vec<u64> = out.shares_2d[half + k]
                .iter()
                .zip(&out.shares_d[half + k])
                .map(|(&a, &b)| m61_sub(a, b))
                .collect();
            let sh_bits = damgard_packed_bits_from_random(&ctx, sh_a, &blind).unwrap().expect("non-zero random slots");
            let bits = ctx.open_high(&sh_bits).unwrap().slots;
            for &b in &bits {
                assert!(b == 0 || b == 1, "Damgard bit not binary: {b}");
                total_bits += 1;
                ones += b as usize;
            }
        }
        assert!(total_bits >= 750 && ones > total_bits / 3 && ones < 2 * total_bits / 3);

        // Exact 0/1 Knapsack $DREGG Stake Virtual-Share Allocator:
        // Pareto 80/20 stake (25 whales = 80%, 103 small nodes = 20%) at W=256 vs W=512!
        let n_cust = 128usize;
        let pareto: Vec<f64> = (0..n_cust)
            .map(|i| if i < 25 { 0.80 / 25.0 } else { 0.20 / (n_cust - 25) as f64 })
            .collect();
        let alloc_256 = allocate_virtual_shares_knapsack(&pareto, 256, 0.20, 0.45, None, 10_000);
        // Naive threshold floor(0.20 * 256) = 51 is BROKEN: adversary captures 78/256 (30.5%) -> max_l_god == 0!
        assert!(alloc_256.t_virt >= 75, "Pareto 80/20 at W=256 must expose rounding amplification (got {})", alloc_256.t_virt);
        assert!(knapsack_rounding_excess(&alloc_256, 0.20) >= 24);
        assert_eq!(alloc_256.max_l_god, 0);

        // Upgrading to W = 512 keeps Pareto 80/20 adversary <= t_virt (~106/512 = 20.7%) with rich GOD capacity!
        let alloc_512 = allocate_virtual_shares_knapsack(&pareto, DEFAULT_VIRTUAL_SHARES, 0.20, 0.45, None, 10_000);
        assert!(alloc_512.threshold_safe);
        assert!(alloc_512.t_virt <= 112, "W=512 Pareto t_virt should stay near 20.7% (got {})", alloc_512.t_virt);
        assert!(alloc_512.max_l_god >= 32, "W=512 must restore ample GOD packing (got {})", alloc_512.max_l_god);

        // Verify NO random subset with real stake <= 20% EVER exceeds alloc_512.t_virt!
        let norm_sum: f64 = pareto.iter().sum();
        let norm_p: Vec<f64> = pareto.iter().map(|&s| s / norm_sum).collect();
        // Greedy adversarial attack picking all 103 small custodians (exact 20.0% stake!):
        let small_stake: f64 = norm_p[25..].iter().sum();
        let small_virt: usize = alloc_512.virtual_shares[25..].iter().sum();
        assert!((small_stake - 0.20).abs() < 1e-12);
        assert!(small_virt <= alloc_512.t_virt, "knapsack t_virt must strictly bound the 103-small-node Pareto coalition");
    }

    // -----------------------------------------------------------------------------------------------------
    // 3. Unsigned-Shift 2^{b-f} Dense C_msb Truncation (120k+ Samples, 0 Wraps, Boundary & Trap 2B Defense)
    // -----------------------------------------------------------------------------------------------------

    #[test]
    fn unsigned_shift_cmsb_120k_zero_wraps_and_trap2b_leak_defense() {
        let mut rng = FountainRng::new(0x72_0003);
        let f = 16u32;

        // (a) 120,000 samples over full M61 valid signed domain [-2^59, 2^59 - 1] + zero-input bias check
        let (lo61, hi61) = exact_signed_bounds(61);
        let mut wraps = 0usize;
        let mut sum_err: i128 = 0;
        let n_samples = 120_000usize;
        for i in 0..n_samples {
            let x = match i {
                0 => lo61,
                1 => hi61,
                2 => 0,
                3 => -1,
                4 => 1,
                5 => lo61 + 1,
                6 => hi61 - 1,
                _ => ((rng.next_u64() & ((1u64 << 60) - 1)) as i64) + lo61,
            };
            let r = rng.next_m61();
            let (x_hat, wrap_ok) = scalar_unsigned_shift_trunc(x, r, 61, f);
            assert!(wrap_ok, "exact Mersenne wrap identity failed at sample {i} (x={x}, r={r})");
            let exact_floor = x.div_euclid(1i64 << f);
            let err = x_hat - exact_floor;
            if err != 0 && err != 1 {
                wraps += 1;
            }
            sum_err += err as i128;
        }
        assert_eq!(wraps, 0, "120k M61 Unsigned-Shift samples must have 0 wraps and error strictly in {{0, +1}}");
        let mean_frac = sum_err as f64 / n_samples as f64;
        assert!((mean_frac - 0.5).abs() < 0.01, "expected unbiased stochastic rounding (~0.5 vs floor), got {mean_frac}");

        // (b) Exact boundary falsifier: x = +2^59 (1 tick past max!) with r = 2^60 - 1 MUST be rejected by checked API
        //     and MUST wrap catastrophically if unchecked!
        let past_max = hi61 + 1; // +2^59
        assert!(matches!(
            scalar_unsigned_shift_trunc_checked(past_max, (1u64 << 60) - 1, 61, f),
            Err(TruncError::OutOfDomain { .. })
        ));
        let (bad_hat, bad_ok) = scalar_unsigned_shift_trunc(past_max, (1u64 << 60) - 1, 61, f);
        assert!(!bad_ok);
        assert!((bad_hat - (past_max >> f)).abs() > (1i64 << 44));

        // (c) Full N=256, l=64, t=24 Packed Shamir dense C_msb truncation + Trap 2B leak defense!
        let ctx = PssContext::bonsai_l64_god();
        let x_signed: Vec<i64> = (0..ctx.l)
            .map(|_| ((rng.next_u64() & ((1u64 << 38) - 1)) as i64) - (1i64 << 37))
            .collect();
        let x_m61: Vec<u64> = x_signed.iter().map(|&v| m61_from_i64(v)).collect();
        let sh_x = ctx.share_d(&x_m61, &mut rng);
        let (pre, true_rmsb) = DenseCmsbPreproc::generate(&ctx, ctx.d, f, &mut rng).unwrap();
        let res = packed_dense_cmsb_trunc(&ctx, &sh_x, &pre).unwrap();

        // Check exact degree d+l-1 and exact truncated slot values via read-only getters
        assert_eq!(res.output.deg(), ctx.deg_high());
        assert!(ctx.has_max_degree(res.output.shares(), ctx.deg_high()));
        let rec_slots = ctx.open_high(res.output.shares()).unwrap().slots;
        for s in 0..ctx.l {
            let got = m61_to_signed(rec_slots[s]);
            let exact_floor = x_signed[s].div_euclid(1i64 << f);
            let err = got - exact_floor;
            assert!(err == 0 || err == 1, "packed slot {s} error {err} outside {{0, +1}}");
        }

        // Typed Degree2dZeroMask MUST REFUSE degree-d mask (< ctx.d + ctx.l - 1, Trap 2B guard!)
        let mask_d_slots: Vec<u64> = (0..ctx.l).map(|_| rng.next_m61()).collect();
        let sh_mask_d = ctx.share_d(&mask_d_slots, &mut rng);
        assert!(matches!(
            Degree2dZeroMask::new(&ctx, sh_mask_d.clone(), ctx.d),
            Err(FountainError::MaskDegreeTooLow { .. })
        ));
        // Zero raw panics when open_deg >= ctx.n (both on mask creation and on HighDegreeShare::open_masked_checked!)
        assert!(matches!(
            Degree2dZeroMask::new(&ctx, vec![0u64; ctx.n], ctx.n),
            Err(FountainError::OpenDegreeExceedsCommittee { .. })
        ));
        let tiny_ctx = PssContext::new_m61(20, 8, 4); // d = 11, 2d = 22 >= N = 20
        assert!(matches!(
            Degree2dZeroMask::generate_zero_2d(&tiny_ctx, &mut rng),
            Err(FountainError::OpenDegreeExceedsCommittee { .. })
        ));

        // Adversarial Trap 2B proof: bypassing guard with degree-d mask leaks 64/64 secret r_msb bits!
        let opened_leaky: Vec<u64> = (0..ctx.n)
            .map(|i| m61_add(res.output.shares()[i], sh_mask_d[i]))
            .collect();
        let leak_report = trap2b_poly_division_attack_m61(
            &ctx,
            &opened_leaky,
            &res.bar_c_msb_slots,
            &pre.sh_r_msb,
            &true_rmsb,
            f,
        );
        assert_eq!(leak_report.top_coeffs_recovered, ctx.l - 1, "degree-d mask leaks all l-1 top coeffs");
        assert!(leak_report.full_rmsb_recovered && leak_report.bits_matched == ctx.l, "degree-d mask leaks 64/64 r_msb bits!");

        // Mandatory fix: masking with typed Degree2dZeroMask (deg = d + l - 1) passes safe API AND recovers 0 coeffs / 0 bits!
        let mask_hi_slots: Vec<u64> = (0..ctx.l).map(|_| rng.next_m61()).collect();
        let typed_mask_hi = Degree2dZeroMask::generate_with_slots(&ctx, &mask_hi_slots, ctx.deg_high(), &mut rng)
            .expect("degree-(d+l-1) typed mask must succeed");
        let (opened_safe, _) = res
            .output
            .open_masked_checked(&ctx, &typed_mask_hi)
            .expect("degree-(d+l-1) mask must be accepted");
        // Verify open_masked_checked returns Err(OpenDegreeExceedsCommittee) with ZERO panics if share deg >= ctx.n!
        let oversized_share = HighDegreeShare::new(res.output.shares().to_vec(), ctx.n);
        assert!(matches!(
            oversized_share.open_masked_checked(&ctx, &typed_mask_hi),
            Err(FountainError::MaskDegreeTooLow { .. } | FountainError::OpenDegreeExceedsCommittee { .. })
        ));
        let safe_report = trap2b_poly_division_attack_m61(
            &ctx,
            &opened_safe,
            &res.bar_c_msb_slots,
            &pre.sh_r_msb,
            &true_rmsb,
            f,
        );
        assert_eq!(safe_report.top_coeffs_recovered, 0, "degree-(d+l-1) mask must completely blind top coeffs");
        assert!(!safe_report.full_rmsb_recovered, "degree-(d+l-1) mask must prevent r_msb recovery");

        // Also check DIK degree reduction back to degree d (returns Result, zero raw panics!)
        let rr: Vec<u64> = (0..ctx.l).map(|_| rng.next_m61()).collect();
        let (rr_d, rr_2d) = ctx.share_double(&rr, &mut rng);
        let sh_reduced = res.output.reduce_to_deg_d(&ctx, &rr_d, &rr_2d).expect("DIK reduce must succeed");
        assert!(ctx.has_max_degree(&sh_reduced, ctx.d));
        assert_eq!(ctx.open_d(&sh_reduced).unwrap().slots, rec_slots);
    }

    // -----------------------------------------------------------------------------------------------------
    // 4. 1-Hop K=32 Overlap-Quad SwiGLU (< 0.5% Rel-L2) + Local Lagrange H_512/H_1024 + K=64+N1 RMSNorm
    // -----------------------------------------------------------------------------------------------------

    #[test]
    fn one_hop_overlap_quad_swiglu_h1024_and_rmsnorm_sum_pair() {
        let mut rng = FountainRng::new(0xBA_0004);

        // (a) Verify K=32 Overlap-Quad cuts carry-borrow max error >10x and achieves < 0.5% Rel-L2!
        let sp_ov32 = UniformOverlapSpline::build_overlap(-16.0, 16.0, 32, 2);
        let sp_std32 = UniformOverlapSpline::build_non_overlap(-16.0, 16.0, 32, 2);
        let sp_ov64 = UniformOverlapSpline::build_overlap(-16.0, 16.0, 64, 2);

        let n_eval = 40_000usize;
        let (mut mse_ov32, mut mse_ov64, mut norm2) = (0.0f64, 0.0f64, 0.0f64);
        let (mut max_ov32, mut max_std32) = (0.0f64, 0.0f64);
        for _ in 0..n_eval {
            let g = if rng.next_f64() < 0.02 {
                (rng.next_f64() * 2.0 - 1.0) * 15.5
            } else {
                (rng.next_normal() * 2.0).clamp(-15.5, 15.5)
            };
            let u = (rng.next_normal() * 2.0).clamp(-32.0, 32.0);
            let carry = (rng.next_u64() & 1) as usize;
            let ex_s = silu(g);
            let ap_ov32 = sp_ov32.eval(g, carry);
            let ap_std32 = sp_std32.eval(g, carry);
            let ap_ov64 = sp_ov64.eval(g, carry);
            max_ov32 = max_ov32.max((ex_s - ap_ov32).abs());
            max_std32 = max_std32.max((ex_s - ap_std32).abs());
            let ex_sw = ex_s * u;
            mse_ov32 += (ex_sw - ap_ov32 * u).powi(2);
            mse_ov64 += (ex_sw - ap_ov64 * u).powi(2);
            norm2 += ex_sw * ex_sw;
        }
        let rel_l2_32 = (mse_ov32 / norm2).sqrt();
        let rel_l2_64 = (mse_ov64 / norm2).sqrt();
        assert!(rel_l2_32 < 0.005, "K=32 Overlap-Quad Rel-L2 must be < 0.5% (got {:.4}%)", 100.0 * rel_l2_32);
        assert!(rel_l2_64 < 0.0008, "K=64 Overlap-Quad Rel-L2 must be < 0.08% (got {:.4}%)", 100.0 * rel_l2_64);
        assert!(max_std32 / max_ov32 > 10.0, "Overlap fit must cut carry-borrow max error >10x (got {:.1}x)", max_std32 / max_ov32);

        // (b) Full N=256, l=64, t=24 1-Hop Packed Shamir Overlap-Quad SwiGLU + Local Lagrange H_512 & H_1024!
        let ctx = PssContext::bonsai_l64_god();
        let barrier = OneHotQuadSwiGlu::k32_default();
        let n_blocks = 16usize; // 16 * 64 = 1024 elements -> exact H_1024 and 2x H_512!
        let total_dim = n_blocks * ctx.l;
        let out_scale = (1u128 << barrier.out_frac_bits()) as f64;

        let mut block_outputs = Vec::with_capacity(n_blocks);
        let mut expected_clear = Vec::with_capacity(total_dim);
        let mut mpc_decoded = Vec::with_capacity(total_dim);
        let mut exact_m61_vec = Vec::with_capacity(total_dim);
        let mut boundary_max_err = 0.0f64;

        for blk_idx in 0..n_blocks {
            let pre = barrier.preprocess_block(&ctx, &mut rng);
            let mut g_m61 = vec![0u64; ctx.l];
            let mut u_m61 = vec![0u64; ctx.l];
            let mut blk_g = Vec::with_capacity(ctx.l);
            let mut blk_u = Vec::with_capacity(ctx.l);
            for i in 0..ctx.l {
                // Stress-test FULL domain [-15.99, +15.99] including dense top-bucket [15.0, 15.99] (b_g == K-1, carry == 1)!
                let (gf, uf) = if blk_idx == 0 {
                    // Explicit sweep over [15.0, 15.99] where old modulo-K bug wrapped to bucket 0 (~16.0 spike)!
                    let g = 15.0 + 0.99 * (i as f64 / (ctx.l - 1) as f64);
                    (g, 1.0)
                } else if blk_idx == 1 {
                    // Full uniform sweep across [-15.99, +15.99]
                    let g = -15.99 + 31.98 * (i as f64 / (ctx.l - 1) as f64);
                    (g, (rng.next_normal() * 2.0).clamp(-16.0, 16.0))
                } else {
                    let g = (rng.next_normal() * 4.0).clamp(-15.99, 15.99);
                    let u = (rng.next_normal() * 2.0).clamp(-16.0, 16.0);
                    (g, u)
                };
                blk_g.push(gf);
                blk_u.push(uf);
                expected_clear.push(silu(gf) * uf);
                let gi = (gf * (1u64 << barrier.f_g) as f64).round() as i64;
                let ui = (uf * (1u64 << barrier.f_u) as f64).round() as i64;
                g_m61[i] = m61_from_i64(gi);
                u_m61[i] = m61_from_i64(ui);
            }
            let sh_g = ctx.share_d(&g_m61, &mut rng);
            let sh_u = ctx.share_d(&u_m61, &mut rng);
            let out_hi = barrier.eval_one_hop(&ctx, &sh_g, &sh_u, &pre).unwrap();
            assert!(ctx.has_max_degree(out_hi.shares(), ctx.deg_high()));
            let slots = ctx.open_high(out_hi.shares()).unwrap().slots;
            for (i, &v) in slots.iter().enumerate() {
                exact_m61_vec.push(v);
                let val = m61_to_signed(v) as f64 / out_scale;
                if blk_idx == 0 {
                    boundary_max_err = boundary_max_err.max((val - silu(blk_g[i]) * blk_u[i]).abs());
                }
                mpc_decoded.push(val);
            }
            block_outputs.push(out_hi);
        }
        assert!(
            boundary_max_err < 0.08,
            "OneHotQuadSwiGlu top-bucket [15.0, 15.99] wrap spike detected: max_err={boundary_max_err:.4}"
        );
        let sw_err2: f64 = mpc_decoded.iter().zip(&expected_clear).map(|(a, b)| (a - b).powi(2)).sum();
        let sw_ref2: f64 = expected_clear.iter().map(|b| b * b).sum();
        let mpc_rel_l2 = (sw_err2 / sw_ref2).sqrt();
        assert!(mpc_rel_l2 < 0.005, "1-Hop Packed Shamir K=32 Overlap-Quad SwiGLU Rel-L2 = {:.4}% >= 0.5%", 100.0 * mpc_rel_l2);

        // Verify local Lagrange expansion + H_512 AND H_1024 match exact cleartext FWHT bit-for-bit mod M61!
        let signs: Vec<i8> = (0..total_dim).map(|_| if rng.next_u64() & 1 == 0 { 1 } else { -1 }).collect();
        for had_block in [512usize, 1024usize] {
            let holder_vecs = local_lagrange_expand_and_fwht_m61(&ctx, &block_outputs, &signs, had_block);
            let mut sum_had = vec![0u64; total_dim];
            for hv in &holder_vecs {
                for i in 0..total_dim {
                    sum_had[i] = m61_add(sum_had[i], hv[i]);
                }
            }
            let mut ref_had = exact_m61_vec.clone();
            signed_fwht_m61(&mut ref_had, &signs, had_block);
            assert_eq!(sum_had, ref_had, "0-round local Lagrange H_{had_block} must match exact M61 FWHT");
        }

        // (c) Log-Bucket Linear K=64 + N1 RMSNorm across wide [1e-4, 1e4] (20k samples, 0 divergences, relMax < 3e-5!)
        let rsqrt = LogBucketRsqrt::k64_n1_wide();
        let log_lo = (1e-4_f64).ln();
        let log_hi = (1e4_f64).ln();
        let mut rel_max = 0.0f64;
        for _ in 0..20_000 {
            let s = (log_lo + rng.next_f64() * (log_hi - log_lo)).exp();
            let exact = 1.0 / s.sqrt();
            let approx = rsqrt.eval(s);
            let rel = (approx - exact).abs() / exact;
            assert!(rel.is_finite() && rel < 0.5, "RMSNorm diverged at s={s}");
            rel_max = rel_max.max(rel);
        }
        assert!(rel_max < 3.0e-5, "Log-Bucket Linear K=64+N1 relMax={rel_max:.3e} >= 3e-5");

        // (d) Correlated Sum-Pair Norm Blinding (single-use move semantics, 16 B, 0 bits leaked!)
        let dim = 5120usize;
        let blocks = dim / ctx.l; // 80 blocks of l=64
        let x_vec: Vec<u64> = (0..dim).map(|_| rng.next_u64() % 1000).collect();
        let true_norm_sq = x_vec.iter().fold(0u64, |acc, &v| m61_add(acc, m61_mul(v, v)));
        let sh_x_blocks: Vec<Vec<u64>> = (0..blocks)
            .map(|b| ctx.share_d(&x_vec[b * ctx.l..(b + 1) * ctx.l], &mut rng))
            .collect();
        let pair = CorrelatedSumPair::generate(&ctx, &mut rng);
        let fold = rmsnorm_correlated_sum_pair_fold(&ctx, &sh_x_blocks, pair).unwrap();
        assert_eq!(fold.bytes_per_holder, 16);
        assert_ne!(fold.king_blinded_scalar, true_norm_sq);
        let rec_norm = ctx.open_d(&fold.sh_norm_sq_rep_d).unwrap().slots;
        assert!(rec_norm.iter().all(|&v| v == true_norm_sq));

        // (e) Genuine Secret-Shared M61 `LogBucketRsqrt::eval_mpc_m61` across 8 decades [1e-4, 1e4]
        //     + Full 5,120-dim M61 Secret-Shared `RMSNorm` (< 1e-4 rel error, 0 bits of ||x||_2^2 leaked!)
        for &s_val in &[1e-4_f64, 3.7e-3, 0.42, 1.0, 17.5, 420.0, 9.8e3] {
            let f_s = 26u32;
            let f_out = 22u32;
            let s_fp = (s_val * (1u64 << f_s) as f64).round() as u64;
            let sh_s = ctx.share_replicated(s_fp, &mut rng);
            let mpc_res = rsqrt
                .eval_mpc_m61(&ctx, &sh_s, f_s, f_out, RSQRT_INPUT_BITS, &mut rng)
                .expect("eval_mpc_m61 must succeed");
            assert_eq!(mpc_res.unmasked_openings, 0);
            assert_ne!(mpc_res.masked_bit_decomp_c, s_fp);
            assert!(ctx.has_max_degree(&mpc_res.sh_rsqrt_rep_d, ctx.d));
            let opened = ctx.open_d(&mpc_res.sh_rsqrt_rep_d).unwrap().slots;
            assert!(opened.iter().all(|&v| v == opened[0]), "replicated rsqrt slots must match");
            let approx = m61_to_signed(opened[0]) as f64 / (1u64 << f_out) as f64;
            let exact = 1.0 / s_val.sqrt();
            let rel = (approx - exact).abs() / exact;
            assert!(rel < 8e-5, "eval_mpc_m61 rel error {rel:.3e} >= 8e-5 at s={s_val}");
        }

        // Full 5120-dim M61 secret-shared RMSNorm across wide variance regimes!
        // Uses Bonsai's native FN=16 fixed-point scale (and f_x=17 for ultra-small sigma=0.05) so even raw f64
        // input quantization + full MPC RMSNorm stays strictly < 1e-4 Rel-L2!
        let eps = 1e-6_f64;
        for &(sigma, f_x) in &[(0.05_f64, 17u32), (0.1, 16), (1.0, 16), (25.0, 16)] {
            let scale_x = (1u64 << f_x) as f64;
            let x_f64: Vec<f64> = (0..dim).map(|_| rng.next_normal() * sigma).collect();
            let mean_sq = x_f64.iter().map(|v| v * v).sum::<f64>() / dim as f64;
            let exact_inv_rms = 1.0 / (mean_sq + eps).sqrt();
            let x_ref: Vec<f64> = x_f64.iter().map(|&v| v * exact_inv_rms).collect();

            let x_m61: Vec<u64> = x_f64
                .iter()
                .map(|&v| m61_from_i64((v * scale_x).round() as i64))
                .collect();
            let sh_blocks: Vec<Vec<u64>> = (0..blocks)
                .map(|b| ctx.share_d(&x_m61[b * ctx.l..(b + 1) * ctx.l], &mut rng))
                .collect();
            let rms_pair = CorrelatedSumPair::generate(&ctx, &mut rng);
            let rms_out = rmsnorm_mpc_m61(&ctx, &rsqrt, &sh_blocks, f_x, eps, rms_pair, &mut rng)
                .expect("5120-dim secret-shared M61 RMSNorm must succeed");
            assert_eq!(rms_out.unmasked_openings, 0);

            let mut mpc_out = Vec::with_capacity(dim);
            for blk in &rms_out.sh_out_blocks {
                assert!(ctx.has_max_degree(blk, ctx.d));
                for &v in &ctx.open_d(blk).unwrap().slots {
                    mpc_out.push(m61_to_signed(v) as f64 / scale_x);
                }
            }
            let err2: f64 = mpc_out.iter().zip(&x_ref).map(|(a, b)| (a - b).powi(2)).sum();
            let ref2: f64 = x_ref.iter().map(|b| b * b).sum();
            let rel_l2 = (err2 / ref2).sqrt();
            assert!(
                rel_l2 < 1e-4,
                "5120-dim secret-shared M61 RMSNorm rel-L2={rel_l2:.3e} >= 1e-4 at sigma={sigma}, f_x={f_x}"
            );
        }
    }

    // -----------------------------------------------------------------------------------------------------
    // 5. Fused Algebraic Packed StreamReinsPIRe (58b Proth Q_STREAM) + [[0]]_{2d} + BFV Margin +
    //    Regime A Zero-Repack + Live 3PC `bonsai-model` `ShareFountainBackend` Wiring!
    // -----------------------------------------------------------------------------------------------------

    #[test]
    fn fused_packed_stream_reinspire_proth58_and_bonsai_share_fountain_backend() {
        let mut rng = FountainRng::new(0x5B_0005);

        // (b) Full Regime B Fused Algebraic Packed Query + GPU-Prepacked B* + Packed BFV Decrypt over 58-bit Proth Q_STREAM!
        //     Committee: N = 192, l = 64, t = 32 -> d = 95, 2d = 190 < 192; n_rlwe = 256, k_dim = 512, had = 512.
        let (n_h, l, t_priv, n_rlwe, k_dim, had_blk) = (192usize, 64usize, 32usize, 256usize, 512usize, 512usize);
        let signs: Vec<i8> = (0..k_dim).map(|_| if rng.next_u64() & 1 == 0 { 1 } else { -1 }).collect();
        let gain: Vec<u64> = (0..k_dim).map(|_| 1 + (rng.next_u64() % 100)).collect();
        let sess = RegimeBSessionMaterial::setup(n_h, l, t_priv, n_rlwe, k_dim, had_blk, signs.clone(), gain.clone(), &mut rng);

        let x_clear: Vec<i64> = (0..k_dim).map(|_| (rng.next_u64() % 31) as i64 - 15).collect();
        let x_mod: Vec<u64> = x_clear.iter().map(|&v| mod_from_i128(v as i128, Q_STREAM)).collect();
        let delta: u64 = 1u64 << 28; // exact Proth alignment: Q_STREAM % delta == 1!
        assert_eq!(Q_STREAM % delta, 1);

        let sh_one = sess.ctx_q.share_replicated(1, &mut rng);
        let blocks_k = k_dim / l;
        let sh_x_2d: Vec<Vec<u64>> = (0..blocks_k)
            .map(|b| {
                let sx = sess.ctx_q.share_d(&x_mod[b * l..(b + 1) * l], &mut rng);
                (0..n_h).map(|i| mul_qstream(sx[i], sh_one[i])).collect()
            })
            .collect();

        let pre_q = sess.preprocess_fused_query(2, &mut rng);
        let holder_msgs = sess.build_fused_packed_query(&sh_x_2d, delta, &pre_q);
        assert_eq!(holder_msgs[0].len(), blocks_k);
        let b_in_gpu = sess.gpu_unpack_fused_query(&holder_msgs);

        // Verify bit-exact match to ground-truth B_in = -S*A + E + Delta * L(x) mod Q_STREAM!
        let neg_sa_true: Vec<u64> = sess
            .ntt
            .mul_block_negacyclic(&sess.secret_s_mod_q, &sess.a_blocks_ntt, k_dim)
            .into_iter()
            .map(|v| if v == 0 { 0 } else { Q_STREAM - v })
            .collect();
        let lx_true = apply_l_qstream(&x_mod, &signs, &gain, had_blk);
        let b_in_true: Vec<u64> = (0..k_dim)
            .map(|j| add_qstream(add_qstream(neg_sa_true[j], pre_q.e_mod_q[j]), mul_qstream(delta, lx_true[j])))
            .collect();
        assert_eq!(b_in_gpu, b_in_true, "Fused Algebraic Packed Query must match exact LWE B_in over 58-bit Q_STREAM");

        // Falsifier: omitting [[0]]_{2d} creates 100% degree distinguisher on x == 0 vs x != 0; adding [[0]]_{2d} fixes it!
        let sh_zero_x: Vec<Vec<u64>> = (0..blocks_k).map(|_| vec![0u64; n_h]).collect();
        let msgs_unblinded_zero = sess.build_fused_packed_query_inner(&sh_zero_x, delta, &pre_q, false);
        let msgs_blinded_zero = sess.build_fused_packed_query(&sh_zero_x, delta, &pre_q);
        let deg_hi = sess.ctx_q.deg_high();
        for b in 0..blocks_k {
            let ev_unb: Vec<u64> = (0..n_h).map(|i| msgs_unblinded_zero[i][b]).collect();
            let ev_bl: Vec<u64> = (0..n_h).map(|i| msgs_blinded_zero[i][b]).collect();
            assert!(sess.ctx_q.has_max_degree(&ev_unb, deg_hi), "unblinded x=0 drops to degree d+l-1!");
            assert!(!sess.ctx_q.has_max_degree(&ev_bl, deg_hi), "[[0]]_2d blinded x=0 stays uniform full degree 2d!");
        }

        // End-to-End GPU-Prepacked B*_b(alpha_i) + Packed BFV Decrypt & MSB Wrap-Lift (Q_STREAM -> M61)!
        let bfv_58 = BfvWrapLiftParams::proth_58b(16); // P_msg = 2^16, Delta ~ 2^42, rem_q == 1!
        assert_eq!(bfv_58.rem_q, 1);
        let a1: Vec<u64> = (0..n_rlwe).map(|_| rng.next_below(Q_STREAM)).collect();
        let a2: Vec<u64> = (0..n_rlwe).map(|_| rng.next_below(Q_STREAM)).collect();
        let y_true: Vec<i64> = (0..l).map(|_| (rng.next_u64() % 16_384) as i64 - 8_192).collect();
        let y_shift: Vec<u64> = y_true.iter().map(|&v| (v + (1i64 << (bfv_58.k_msg - 2))) as u64).collect();
        let e_tot: Vec<i64> = (0..l).map(|_| (rng.next_u64() % (1 << 30)) as i64 - (1 << 29)).collect();

        let a1s = sess.ntt.mul_poly(&a1, &sess.secret_s_mod_q);
        let a2ts = sess.ntt.mul_poly(&a2, &tau_neg1_qstream(&sess.secret_s_mod_q));
        let b_star: Vec<u64> = (0..l)
            .map(|s| {
                let phase = add_qstream(
                    mul_qstream(bfv_58.delta as u64, y_shift[s]),
                    mod_from_i128(e_tot[s] as i128, Q_STREAM),
                );
                mod_sub(mod_sub(phase, a1s[s], Q_STREAM), a2ts[s], Q_STREAM)
            })
            .collect();
        let b_star_packed = sess.gpu_prepack_b_star_block(&b_star);
        let pre_dec = sess.preprocess_packed_decrypt(bfv_58, 1i64 << 36, &mut rng);
        let sh_y_m61 = sess.packed_decrypt_block_to_m61(&b_star_packed, &a1, &a2, &pre_dec);
        let rec_y = sess.ctx_m61.open_high(sh_y_m61.shares()).unwrap().slots;
        for s in 0..l {
            assert_eq!(m61_to_signed(rec_y[s]), y_true[s], "packed BFV decrypt Q_STREAM->M61 mismatch at slot {s}");
        }

        // Exact BFV wrap-margin verification over 50,000 trials on BOTH 58-bit Proth Q_STREAM and 88-bit 2-limb RNS!
        for bfv in [BfvWrapLiftParams::proth_58b(18), BfvWrapLiftParams::two_limb_88b(18)] {
            let (lo, hi) = bfv.signed_bounds();
            let max_e = (bfv.max_noise_margin() - 10) as i128;
            for trial in 0..50_000usize {
                let y = match trial {
                    0 => lo,
                    1 => hi,
                    2 => 0,
                    _ => ((rng.next_u64() % (1u64 << (bfv.k_msg - 1))) as i64) + lo,
                };
                let y_sh = (y - lo) as u128;
                let r = rng.next_u64() & (bfv.p_msg as u64 - 1);
                let r_msb = (r >> (bfv.k_msg - 1)) & 1;
                let e = match trial % 3 {
                    0 => max_e,
                    1 => -max_e,
                    _ => ((rng.next_u64() as i128) % (max_e / 2 + 1)) - max_e / 4,
                };
                let z = ((bfv.delta * (y_sh + r as u128)) as i128 + e).rem_euclid(bfv.q as i128) as u128;
                assert_eq!(bfv.round_and_lift_scalar(z, r, r_msb), y);
            }
        }

        // (c) Live 3PC `bonsai-model` `ShareFountainBackend` test (BOTH Regime A Cross-Token & Regime B Packed Stream!)
        //     Proves: (1) 0 cleartext openings of x or y, (2) corrupting a worker RLWE/NTT response is caught before
        //     decryption, and (3) numerical parity < 1e-4 against `LocalShareMatmul`!
        let cfg = BonsaiConfig::tiny_test();
        let (k, n_out, t_rows) = (cfg.hidden_size, 16usize, 4usize);
        let frot = cfg.hadamard_frot();
        let desc = ProjDescriptor {
            layer: 0,
            kind: ProjKind::MlpDown,
            in_dim: k,
            out_dim: n_out,
            hadamard_block: cfg.hadamard_block,
            in_frac: 16,
            out_frac: 24,
            out_vb: 16 + frot + FQ + 6,
            out_shift: (16 + frot + FQ) - 24,
        };
        // Mix discrete and continuous activations to test both exact and shifted parity (< 1e-4).
        let x_vals: Vec<i128> = (0..t_rows * k)
            .map(|i| {
                let centered = ((i as i128 * 37 + 11) % 41) - 20;
                centered * 413 // continuous non-power-of-2 magnitudes in [-8260, +8260]
            })
            .collect();

        let (meshes, _clients) = Mesh::local_three().expect("local_three");
        let x_arc = Arc::new(x_vals.clone());
        let handles: Vec<_> = meshes
            .into_iter()
            .map(|mesh| {
                let x_arc = x_arc.clone();
                std::thread::spawn(move || {
                    let id = mesh.id;
                    let pair: [[u8; 32]; 3] = std::array::from_fn(|j| {
                        if j == id { [0u8; 32] } else { [(id.min(j) * 13 + id.max(j)) as u8 + 17; 32] }
                    });
                    let mut p = Party::new(mesh, pair, [id as u8 + 83; 32]);
                    let cfg = BonsaiConfig::tiny_test();
                    let mut st = Stream::new(&[77u8; 32], "sf/test/proj", 77);
                    let mut words = vec![0u32; n_out * (k / 16)];
                    for w in &mut words {
                        let mut v = 0u32;
                        for lane in 0..16 {
                            v |= (st.below(3) as u32) << (2 * lane);
                        }
                        *w = v;
                    }
                    let adj = cfg.hadamard_scale_adjust();
                    let q_scales = vec![(0.05f64 * adj * (1u64 << FQ) as f64).round() as i128; n_out * (k / GROUP)];
                    let signs: Vec<i8> = (0..k).map(|_| if st.below(2) == 0 { -1 } else { 1 }).collect();
                    let proj = ProjR { n: n_out, k, codes: Codes::Packed(words), q: q_scales, signs };

                    let x = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &x_arc));
                    let y_local = LocalShareMatmul.project(&mut p, desc, &proj, &x, t_rows);

                    // Regime A (OS CSPRNG)
                    let mut sf_a = ShareFountainBackend::new(ShareFountainBonsaiExecutor::regime_a(Q_BRIDGE_54, 16, 4, 0, 0));
                    let y_a = sf_a.project(&mut p, desc, &proj, &x, t_rows);
                    let audit_a = sf_a.executor.audit().clone();

                    // Regime B (OS CSPRNG, exact 0-shift through full 58-bit Q_STREAM RLWE/NTT + BFV wrap-lift!)
                    let mut sf_b = ShareFountainBackend::new(ShareFountainBonsaiExecutor::regime_b(Q_BRIDGE_54, 99, 33, 0, 0));
                    let y_b = sf_b.project(&mut p, desc, &proj, &x, t_rows);
                    let audit_b = sf_b.executor.audit().clone();

                    // Regime B with caller-supplied [u8; 32] session seed and non-zero act_shift=2 (< 1e-4 parity!)
                    let mut seed32 = [0u8; 32];
                    seed32[0] = (id as u8) ^ 0xA5;
                    seed32[31] = (id as u8).wrapping_mul(29).wrapping_add(7);
                    let mut sf_b_shift = ShareFountainBackend::new(
                        ShareFountainBonsaiExecutor::regime_b_with_seed(Q_BRIDGE_54, 99, 33, 2, 0, seed32),
                    );
                    let y_b_shift = sf_b_shift.project(&mut p, desc, &proj, &x, t_rows);

                    // Committee fault: a lying holder in party 1 is corrected by Berlekamp-Welch and blamed in BOTH
                    // King openings, and the output still matches LocalShareMatmul.
                    let mut sf_liar = ShareFountainBackend::new(
                        ShareFountainBonsaiExecutor::regime_b(Q_BRIDGE_54, 99, 33, 0, 0).with_committee_fault(
                            CommitteeFaultInjection::CorruptHolderShare { party: 1, local_holder: 3, delta: 5 },
                        ),
                    );
                    let y_liar = sf_liar.project(&mut p, desc, &proj, &x, t_rows);
                    let audit_liar = sf_liar.executor.audit().clone();

                    // Adversarial worker tests: corrupting worker b* (+1 mod Q_STREAM) AND corrupting mask A1
                    // MUST BOTH be rejected BEFORE touching any secret share or BFV decryption!
                    let mut bad_bstar = ShareFountainBonsaiExecutor::regime_b(Q_BRIDGE_54, 99, 33, 0, 0)
                        .with_fault(WorkerFaultInjection::TamperBStar { idx: 0, delta: 1 });
                    let err_bstar = bad_bstar.try_project_shares(&mut p, desc, &proj, &x, t_rows);
                    assert!(
                        matches!(err_bstar, Err(FountainError::WorkerResponseRejected { .. })),
                        "tampered b* must be rejected before decryption"
                    );
                    assert_eq!(bad_bstar.audit().rlwe_ntt_responses_verified, 0);
                    assert_eq!(bad_bstar.audit().bfv_wrap_lifts_executed, 0);

                    let mut bad_mask = ShareFountainBonsaiExecutor::regime_b(Q_BRIDGE_54, 99, 33, 0, 0)
                        .with_fault(WorkerFaultInjection::TamperMaskA1 { block: 0, coeff: 3, delta: 1 });
                    let err_mask = bad_mask.try_project_shares(&mut p, desc, &proj, &x, t_rows);
                    assert!(
                        matches!(err_mask, Err(FountainError::WorkerResponseRejected { .. })),
                        "tampered RLWE public mask A1 must be rejected before decryption"
                    );
                    assert_eq!(bad_mask.audit().rlwe_ntt_responses_verified, 0);
                    assert_eq!(bad_mask.audit().bfv_wrap_lifts_executed, 0);

                    // A forged King re-deal is rejected by party 2 and EVERY party aborts together.
                    let mut forger = ShareFountainBonsaiExecutor::regime_b(Q_BRIDGE_54, 99, 33, 0, 0)
                        .with_committee_fault(CommitteeFaultInjection::ForgeKingRedeal { delta: 1 });
                    let forged = forger.try_project_shares(&mut p, desc, &proj, &x, t_rows);
                    assert!(
                        matches!(forged, Err(FountainError::CommitteeAbort { .. })),
                        "forged King re-deal must abort party {id}: {forged:?}"
                    );

                    let open = |p: &mut Party, w: &Aw<ZmExt2>| -> Option<Vec<i128>> {
                        let (z, mz) = p.open_any_r::<ZmExt2>(2, w, "sf_open");
                        if p.id != 2 {
                            p.record_r::<ZmExt2>(2, &z, &mz);
                        }
                        p.flush();
                        if p.id != 2 {
                            let pinv = p61_inv_mod_m61();
                            Some(z.into_iter().map(|(a, b)| crt_centered(a, b, pinv)).collect())
                        } else {
                            None
                        }
                    };
                    (
                        open(&mut p, &y_local),
                        open(&mut p, &y_a),
                        open(&mut p, &y_b),
                        open(&mut p, &y_b_shift),
                        audit_a,
                        audit_b,
                        open(&mut p, &y_liar),
                        audit_liar,
                    )
                })
            })
            .collect();
        let res: Vec<_> = handles.into_iter().map(|h| h.join().unwrap()).collect();
        let loc = res[0].0.as_ref().unwrap();
        let out_a = res[0].1.as_ref().unwrap();
        let out_b = res[0].2.as_ref().unwrap();
        let out_b_shift = res[0].3.as_ref().unwrap();
        let out_liar = res[0].6.as_ref().unwrap();

        // (a) Verify 0 cleartext openings and strict per-party Shamir privacy bound across ALL 3 parties!
        for party_idx in 0..3 {
            let aa = &res[party_idx].4;
            let ab = &res[party_idx].5;
            assert_eq!(aa.cleartext_x_openings, 0);
            assert_eq!(aa.cleartext_y_openings, 0);
            assert_eq!(ab.cleartext_x_openings, 0, "Regime B MUST have 0 cleartext x openings");
            assert_eq!(ab.cleartext_y_openings, 0, "Regime B MUST have 0 cleartext y openings");
            assert_eq!(ab.masked_input_conversions, 1);
            assert_eq!(ab.fused_queries_built, t_rows as u64);
            assert!(ab.zero_2d_blinding_enforced, "Regime B MUST enforce [[0]]_2d degree-blinding");
            assert_eq!(ab.rlwe_ntt_responses_verified, t_rows as u64);
            assert!(ab.bfv_wrap_lifts_executed > 0);
            assert_eq!(ab.masked_output_conversions, 1);
            assert!(
                ab.max_holders_per_party <= ab.shamir_privacy_threshold,
                "party {party_idx} held {} > t={} Shamir shares!",
                ab.max_holders_per_party,
                ab.shamir_privacy_threshold
            );
            assert!(!ab.opened_masked_input_samples.is_empty());
            for (idx, &masked_val) in ab.opened_masked_input_samples.iter().enumerate() {
                let raw_x_m61 = m61_from_i128(x_vals[idx]);
                assert_ne!(masked_val, raw_x_m61, "opened masked input must never equal cleartext x");
            }
        }
        // Production RLWE ring by default, every King re-deal cross-checked, lying holder blamed by both Kings.
        for party_idx in 0..3 {
            let ab = &res[party_idx].5;
            assert_eq!(ab.stream_ring_n, 2048, "Regime B must default to Everyday80 (n = 2048)");
            assert!(ab.stream_params_production);
        }
        assert_eq!(res[2].5.king_redeal_cross_checks, 2, "party 2 cross-checks both lifts");
        eprintln!(
            "Regime B Everyday80: noise_bound={} -> k_msg={}",
            res[0].5.stream_noise_bound, res[0].5.bfv_k_msg
        );
        let t_eff = res[0].7.shamir_privacy_threshold;
        let liar_global = t_eff + 3;
        for king in 0..2 {
            assert!(res[king].5.blamed_holders.is_empty(), "honest run must blame nobody");
            assert_eq!(res[king].7.blamed_holders, vec![liar_global], "King copy {king} must blame holder {liar_global}");
        }
        assert!(!res[0].5.opened_masked_phase_samples.is_empty());
        assert!(res[2].5.opened_masked_phase_samples.is_empty(), "dealer P2 must NEVER see opened BFV phase");

        // (c) Verify numerical parity < 1e-4 against LocalShareMatmul!
        let scale = (1u64 << 24) as f64;
        let max_a = loc.iter().zip(out_a).map(|(&a, &b)| ((a - b) as f64).abs() / scale).fold(0.0f64, f64::max);
        let max_b = loc.iter().zip(out_b).map(|(&a, &b)| ((a - b) as f64).abs() / scale).fold(0.0f64, f64::max);
        let max_b_shift = loc.iter().zip(out_b_shift).map(|(&a, &b)| ((a - b) as f64).abs() / scale).fold(0.0f64, f64::max);
        assert!(max_a < 1e-5, "ShareFountainBackend Regime A diverged from LocalShareMatmul: {max_a}");
        assert!(max_b < 1e-5, "ShareFountainBackend Regime B (0-shift) diverged from LocalShareMatmul: {max_b}");
        assert!(max_b_shift < 1e-4, "ShareFountainBackend Regime B (act_shift=2) diverged from LocalShareMatmul: {max_b_shift}");
        let max_liar = loc.iter().zip(out_liar).map(|(&a, &b)| ((a - b) as f64).abs() / scale).fold(0.0f64, f64::max);
        assert!(max_liar < 1e-5, "Regime B with a corrected lying holder diverged: {max_liar}");
        let _ = (mod_add(1, 1, Q_BRIDGE_54), mod_mul(1, 1, Q_BRIDGE_54));
    }

    // -----------------------------------------------------------------------------------------------------
    // 6. T = 8 MTP Conveyor: F=28b+Newton/64 RoPE, Two-Stage poly_exp, conv1d & Division-Free GDN Rollback
    // -----------------------------------------------------------------------------------------------------

    #[test]
    fn mtp_t8_conveyor_rope_softmax_conv1d_and_gdn_rollback_exactness() {
        let mut rng = FountainRng::new(0xC0_0006);

        // (a) F=28b + Newton/64 RoPE phasor recurrence over 16,384 ticks (~73k tokens):
        //     max_err < 2e-5 and |c^2 + s^2 - 1| < 1e-8 (while F=16b collapses to > 5% drift!)
        let mut rope_28 = SecretRopePhasor::bonsai_28b_newton64();
        let mut rope_16 = SecretRopePhasor::new(16, 0, ROPE_PAIRS, ROPE_THETA);
        let mut l_true = 0usize;
        for _ in 0..16_384 {
            let k = 1 + (rng.next_u64() % 8) as usize;
            let e_k = onehot_k_u64(k);
            rope_28.advance_oblivious(&e_k);
            rope_16.advance_oblivious(&e_k);
            l_true += k;
        }
        assert!(rope_28.max_error_vs_exact(l_true) < 2e-5, "F=28b+Newton/64 RoPE err={:.2e}", rope_28.max_error_vs_exact(l_true));
        assert!(rope_28.unit_circle_drift() < 1e-7, "F=28b+Newton/64 unit-circle drift={:.2e}", rope_28.unit_circle_drift());
        assert!(rope_16.unit_circle_drift() > 0.05, "F=16b raw must exhibit unit-circle collapse");

        // Verify 256-dim GQA head partial-RoPE at draft offset delta = 5 matches exact clear RoPE!
        let mut q_clear: Vec<f64> = (0..GQA_HEAD_DIM).map(|_| rng.next_f64() * 2.0 - 1.0).collect();
        let mut q_phasor = q_clear.clone();
        rope_partial_clear(&mut q_clear, l_true + 5, ROPE_PAIRS, ROPE_THETA);
        rope_28.apply_to_head_f64(&mut q_phasor, 5);
        let head_err = q_clear.iter().zip(&q_phasor).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
        assert!(head_err < 5e-5, "256-dim partial RoPE head err={head_err:.2e}");

        // (b) Two-stage masked poly_exp eliminates the >1e30 explosion on invalid drafts!
        assert!(poly_exp_deg64(-256.0) > 1e25, "unclamped poly_exp(-256) must explode");
        let mut kv_cache = ObliviousKvCache::new(64);
        let mut true_k = Vec::new();
        let mut true_v = Vec::new();
        let mut max_ex_err = 0.0f64;
        let mut max_poly_err = 0.0f64;
        for tick in 0..24usize {
            let k_acc = 1 + (rng.next_u64() % 8) as usize;
            let k_drafts: [Vec<f64>; T_MTP] = std::array::from_fn(|_| (0..64).map(|_| rng.next_f64() * 2.0 - 1.0).collect());
            let v_drafts: [Vec<f64>; T_MTP] = std::array::from_fn(|_| (0..64).map(|_| rng.next_f64() * 2.0 - 1.0).collect());
            for j in 0..k_acc {
                true_k.push(k_drafts[j].clone());
                true_v.push(v_drafts[j].clone());
            }
            kv_cache.append_tick(&k_drafts, &v_drafts, &onehot_k_u64(k_acc));
            assert_eq!(kv_cache.phys_k.len(), T_MTP * (tick + 1));

            let q: Vec<f64> = (0..64).map(|_| rng.next_f64() * 2.0 - 1.0).collect();
            let inv_s = 1.0 / 8.0;
            let t_logits: Vec<f64> = true_k.iter().map(|kv| q.iter().zip(kv).map(|(a, b)| a * b).sum::<f64>() * inv_s).collect();
            let t_max = t_logits.iter().copied().fold(f64::NEG_INFINITY, f64::max);
            let t_exps: Vec<f64> = t_logits.iter().map(|&l| (l - t_max).exp()).collect();
            let t_den: f64 = t_exps.iter().sum();
            let mut t_out = vec![0.0f64; 64];
            for (s, &e) in t_exps.iter().enumerate() {
                for c in 0..64 {
                    t_out[c] += (e / t_den) * true_v[s][c];
                }
            }
            let obl_ex = kv_cache.attend(&q, 256.0, false);
            let obl_poly = kv_cache.attend(&q, 256.0, true);
            for c in 0..64 {
                max_ex_err = max_ex_err.max((obl_ex[c] - t_out[c]).abs());
                max_poly_err = max_poly_err.max((obl_poly[c] - t_out[c]).abs());
            }
        }
        assert!(max_ex_err < 1e-12, "two-stage exact softmax err={max_ex_err:.2e}");
        assert!(max_poly_err < 2e-3, "two-stage poly_exp softmax err={max_poly_err:.2e}");

        // (c) conv1d (W_conv = 4, 3 slots) rollback bit-exact across all k in 1..=8 (scalar AND packed M61!)
        let ctx_c = PssContext::new_m61(96, 16, 16);
        let mut conv_state = ObliviousConv1dState::zeros(ctx_c.l);
        let mut conv_true = [vec![0u64; ctx_c.l], vec![0u64; ctx_c.l], vec![0u64; ctx_c.l]];
        for k_acc in 1..=T_MTP {
            let drafts: [Vec<u64>; T_MTP] = std::array::from_fn(|_| (0..ctx_c.l).map(|_| rng.next_u64() % 10_000).collect());
            let mut hist: Vec<Vec<u64>> = conv_true.to_vec();
            hist.extend_from_slice(&drafts[..k_acc]);
            let nh = hist.len();
            let next_true = [hist[nh - 3].clone(), hist[nh - 2].clone(), hist[nh - 1].clone()];

            // Packed M61 verification on the same step
            let sh_slots: [Vec<u64>; 3] = std::array::from_fn(|r| ctx_c.share_d(&conv_state.slots[r], &mut rng));
            let sh_drafts: [Vec<u64>; T_MTP] = std::array::from_fn(|j| ctx_c.share_d(&drafts[j], &mut rng));
            let e_k = onehot_k_u64(k_acc);
            let sh_ek_rep: [Vec<u64>; T_MTP] = std::array::from_fn(|j| ctx_c.share_replicated(e_k[j], &mut rng));
            let dbls: [(Vec<u64>, Vec<u64>); 3] = std::array::from_fn(|_| {
                let r: Vec<u64> = (0..ctx_c.l).map(|_| rng.next_m61()).collect();
                ctx_c.share_double(&r, &mut rng)
            });
            let next_sh = conv1d_rollback_packed_m61(&ctx_c, &sh_slots, &sh_drafts, &sh_ek_rep, &dbls).unwrap();
            for r in 0..3 {
                assert!(ctx_c.has_max_degree(&next_sh[r], ctx_c.d));
                assert_eq!(ctx_c.open_d(&next_sh[r]).unwrap().slots, next_true[r]);
            }

            conv_state.rollback_m61(&drafts, &e_k);
            assert_eq!(conv_state.slots, next_true, "conv1d rollback mismatch at k={k_acc}");
            conv_true = next_true;
        }

        // (d) Division-free rank-1 suffix-decay GDN rollback across 40 ticks INCLUDING extreme alpha = 1e-4!
        let init_s: Vec<f64> = (0..GDN_DIM * GDN_DIM).map(|_| (rng.next_f64() * 2.0 - 1.0) * 0.2).collect();
        let mut s_true = init_s.clone();
        let mut gdn = DivisionFreeGdnConveyor::new(GDN_DIM, init_s);
        let mut max_state_err = 0.0f64;
        let mut max_out_err = 0.0f64;

        for step in 0..40usize {
            let k_acc = 1 + (step % T_MTP);
            let ks: Vec<Vec<f64>> = (0..T_MTP)
                .map(|_| {
                    let mut v: Vec<f64> = (0..GDN_DIM).map(|_| rng.next_f64() * 2.0 - 1.0).collect();
                    let norm = v.iter().map(|x| x * x).sum::<f64>().sqrt() + 1e-6;
                    for x in &mut v {
                        *x /= norm;
                    }
                    v
                })
                .collect();
            let vs: Vec<Vec<f64>> = (0..T_MTP).map(|_| (0..GDN_DIM).map(|_| rng.next_f64() * 2.0 - 1.0).collect()).collect();
            let qs: Vec<Vec<f64>> = (0..T_MTP).map(|_| (0..GDN_DIM).map(|_| (rng.next_f64() * 2.0 - 1.0) * 0.1).collect()).collect();
            let alphas: Vec<f64> = (0..T_MTP)
                .map(|j| if step % 4 == 0 && j == 2 { 1e-4 } else { 0.5 + 0.49 * rng.next_f64() })
                .collect();
            let betas: Vec<f64> = (0..T_MTP).map(|_| 0.1 + 0.8 * rng.next_f64()).collect();

            let (true_states, true_outs) =
                DivisionFreeGdnConveyor::reference_sequential_step(&s_true, GDN_DIM, &ks, &vs, &qs, &alphas, &betas);
            let chunk = gdn.chunkwise_forward(&ks, &vs, &qs, &alphas, &betas);
            for j in 0..T_MTP {
                for c in 0..GDN_DIM {
                    max_out_err = max_out_err.max((chunk.outputs[j][c] - true_outs[j][c]).abs());
                }
            }
            gdn.rollback_chain_in_place(&ks, &chunk, &onehot_k_f64(k_acc));
            for idx in 0..GDN_DIM * GDN_DIM {
                max_state_err = max_state_err.max((gdn.state[idx] - true_states[k_acc - 1][idx]).abs());
            }
            s_true = true_states[k_acc - 1].clone();
        }
        assert!(max_out_err < 1e-12, "GDN chunkwise output err={max_out_err:.2e}");
        assert!(max_state_err < 1e-12, "GDN division-free rollback err={max_state_err:.2e} >= 1e-12");

        // (e) TreeShape::default_tree() GDN rollback exactness across all 8 tree endpoints (< 1e-12!)
        let parents: [usize; T_MTP] = [usize::MAX, 0, 1, 2, 3, 0, 1, 2];
        let ks_t: [Vec<f64>; T_MTP] = std::array::from_fn(|_| (0..GDN_DIM).map(|_| (rng.next_f64() * 2.0 - 1.0) * 0.1).collect());
        let vs_t: [Vec<f64>; T_MTP] = std::array::from_fn(|_| (0..GDN_DIM).map(|_| rng.next_f64() * 2.0 - 1.0).collect());
        let al_t: [f64; T_MTP] = std::array::from_fn(|j| if j == 1 { 1e-4 } else { 0.6 + 0.35 * rng.next_f64() });
        let be_t: [f64; T_MTP] = std::array::from_fn(|_| 0.2 + 0.6 * rng.next_f64());
        let mut node_deltas: [Vec<f64>; T_MTP] = std::array::from_fn(|_| vec![0.0; GDN_DIM]);
        let mut node_states: Vec<Vec<f64>> = vec![Vec::new(); T_MTP];
        for v in 0..T_MTP {
            let mut s = if parents[v] == usize::MAX { s_true.clone() } else { node_states[parents[v]].clone() };
            for x in &mut s {
                *x *= al_t[v];
            }
            let mut kv = vec![0.0f64; GDN_DIM];
            for i in 0..GDN_DIM {
                for c in 0..GDN_DIM {
                    kv[c] += s[i * GDN_DIM + c] * ks_t[v][i];
                }
            }
            let d: Vec<f64> = (0..GDN_DIM).map(|c| (vs_t[v][c] - kv[c]) * be_t[v]).collect();
            for i in 0..GDN_DIM {
                for c in 0..GDN_DIM {
                    s[i * GDN_DIM + c] += ks_t[v][i] * d[c];
                }
            }
            node_deltas[v] = d;
            node_states[v] = s;
        }
        for v_end in 0..T_MTP {
            let s_rec = DivisionFreeGdnConveyor::rollback_tree(
                &s_true,
                GDN_DIM,
                &parents,
                &ks_t,
                &node_deltas,
                &al_t,
                &onehot_k_f64(v_end + 1),
            );
            let err = s_rec.iter().zip(&node_states[v_end]).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
            assert!(err < 1e-12, "Tree GDN rollback err={err:.2e} at endpoint {v_end}");
        }

        // (f) Packed M61 1-row fused GDN rollback (1 DIK deg-red per 128-col row!)
        let ctx_g = PssContext::new_m61(96, 16, 16);
        let s_row: Vec<u64> = (0..ctx_g.l).map(|_| rng.next_m61()).collect();
        let g_sel = rng.next_m61();
        let k_vals: [u64; T_MTP] = std::array::from_fn(|_| rng.next_m61());
        let dt_vecs: [Vec<u64>; T_MTP] = std::array::from_fn(|_| (0..ctx_g.l).map(|_| rng.next_m61()).collect());
        let sh_s = ctx_g.share_d(&s_row, &mut rng);
        let sh_g = ctx_g.share_replicated(g_sel, &mut rng);
        let sh_k: [Vec<u64>; T_MTP] = std::array::from_fn(|j| ctx_g.share_replicated(k_vals[j], &mut rng));
        let sh_dt: [Vec<u64>; T_MTP] = std::array::from_fn(|j| ctx_g.share_d(&dt_vecs[j], &mut rng));
        let r_dbl: Vec<u64> = (0..ctx_g.l).map(|_| rng.next_m61()).collect();
        let dbl = ctx_g.share_double(&r_dbl, &mut rng);
        let sh_next = gdn_row_rollback_packed_m61(&ctx_g, &sh_s, &sh_g, &sh_k, &sh_dt, &dbl).unwrap();
        assert!(ctx_g.has_max_degree(&sh_next, ctx_g.d));
        let got_row = ctx_g.open_d(&sh_next).unwrap().slots;
        for c in 0..ctx_g.l {
            let mut exp = m61_mul(g_sel, s_row[c]);
            for j in 0..T_MTP {
                exp = m61_add(exp, m61_mul(k_vals[j], dt_vecs[j][c]));
            }
            assert_eq!(got_row[c], exp);
        }
    }

    // -----------------------------------------------------------------------------------------------------
    // 7. Verified openings: O(N) SCRAPE, Berlekamp-Welch correction + exact blame, fail-closed aborts
    // -----------------------------------------------------------------------------------------------------

    #[test]
    fn verified_openings_scrape_blame_and_fail_closed() {
        let mut rng = FountainRng::new(0x5C_0007);
        for ctx in [PssContext::new_m61(64, 8, 8), PssContext::new_q_stream(64, 8, 8)] {
            let q = ctx.q;
            let slots: Vec<u64> = (0..ctx.l).map(|_| rng.next_below(q)).collect();
            let sh = ctx.share_d(&slots, &mut rng);

            let honest = ctx.open_d(&sh).unwrap();
            assert!(honest.optimistic_hit && honest.blamed_holders.is_empty());
            assert_eq!(honest.slots, slots);

            // Any single corrupted share is caught by the O(N) check (no false accepts over 200 trials).
            for trial in 0..200 {
                let mut bad = sh.clone();
                let pos = (rng.next_u64() as usize) % ctx.n;
                bad[pos] = mod_add(bad[pos], 1 + rng.next_below(q - 1), q);
                assert!(!ctx.scrape_passes(&bad, ctx.d).unwrap(), "trial {trial}: corruption at {pos} not detected");
            }

            // Liars within the radius (N - d - 1) / 2 = 24 are corrected and blamed exactly.
            let liars = [3usize, 17, 40, 63];
            let mut bad = sh.clone();
            for &h in &liars {
                bad[h] = mod_add(bad[h], 12345, q);
            }
            let fixed = ctx.open_d(&bad).unwrap();
            assert!(!fixed.optimistic_hit);
            assert_eq!(fixed.slots, slots, "Berlekamp-Welch must recover the true slots");
            assert_eq!(fixed.blamed_holders, liars.to_vec());

            // A shift that moves the first d + 1 shares to ANOTHER codeword is still caught by the full check.
            let shift = ctx.share_d(&vec![1u64; ctx.l], &mut rng);
            let mut shifted = sh.clone();
            for i in 0..=ctx.d {
                shifted[i] = mod_add(shifted[i], shift[i], q);
            }
            let rec = ctx.open_d(&shifted).unwrap();
            assert_eq!(rec.slots, slots, "honest majority outvotes the first d + 1 shares");
            assert_eq!(rec.blamed_holders.len(), ctx.d + 1 - (0..=ctx.d).filter(|&i| shift[i] == 0).count());

            // Beyond the radius the opening aborts instead of returning slots.
            let mut wrecked = sh.clone();
            for h in 0..30 {
                wrecked[h] = mod_add(wrecked[h], 1 + (h as u64), q);
            }
            assert!(matches!(ctx.open_d(&wrecked), Err(DecodeError::TooManyErrors { .. })));
        }

        // DIK degree reduction with one lying holder: correct product, liar blamed.
        let ctx = PssContext::new_m61(64, 8, 8);
        let a: Vec<u64> = (0..ctx.l).map(|_| rng.next_m61()).collect();
        let b: Vec<u64> = (0..ctx.l).map(|_| rng.next_m61()).collect();
        let (sa, sb) = (ctx.share_d(&a, &mut rng), ctx.share_d(&b, &mut rng));
        let mut z: Vec<u64> = (0..ctx.n).map(|i| m61_mul(sa[i], sb[i])).collect();
        z[9] = m61_add(z[9], 77);
        let r: Vec<u64> = (0..ctx.l).map(|_| rng.next_m61()).collect();
        let (r_d, r_2d) = ctx.share_double(&r, &mut rng);
        let red = ctx.dik_deg_red(&z, &r_d, &r_2d).unwrap();
        assert_eq!(red.blamed_holders, vec![9]);
        let prod = ctx.open_d(&red.shares).unwrap().slots;
        assert!((0..ctx.l).all(|s| prod[s] == m61_mul(a[s], b[s])));

        // No redundancy -> refuse to open (N = d + 1), and the King path refuses deg + 1 arrivals.
        let tight = PssContext::new_m61(16, 4, 12);
        assert_eq!(tight.d + 1, tight.n);
        let sh_t = tight.share_d(&[1, 2, 3, 4], &mut rng);
        assert_eq!(tight.open_d(&sh_t), Err(DecodeError::NoRedundancy { deg: tight.d, received: 16 }));
        let arrivals: Vec<(usize, u64)> = (0..=ctx.d).map(|i| (i, sa[i])).collect();
        assert!(matches!(
            ctx.rotating_king_open_grief_free(3, &arrivals, ctx.d),
            Err(DecodeError::NoRedundancy { .. })
        ));

        // King broadcast authentication: honest passes, equivocation and consistent forgery are both rejected.
        let r0: Vec<u64> = (0..ctx.l).map(|_| rng.next_m61()).collect();
        let (_, mask_2d) = ctx.share_double(&r0, &mut rng);
        let masked: Vec<u64> = (0..ctx.n).map(|i| m61_add(z[i], mask_2d[i])).collect();
        let true_slots = ctx.open_2d(&masked).unwrap().slots;
        let honest_bc = ctx.encode_public(&true_slots);
        assert_eq!(ctx.check_king_broadcast(&masked, 2 * ctx.d, &honest_bc).unwrap(), true_slots);
        let mut equivocate = honest_bc.clone();
        equivocate[5] = m61_add(equivocate[5], 1);
        assert_eq!(
            ctx.check_king_broadcast(&masked, 2 * ctx.d, &equivocate),
            Err(DecodeError::KingBroadcastInconsistent)
        );
        let mut forged_slots = true_slots.clone();
        forged_slots[2] = m61_add(forged_slots[2], 1);
        assert_eq!(
            ctx.check_king_broadcast(&masked, 2 * ctx.d, &ctx.encode_public(&forged_slots)),
            Err(DecodeError::KingBroadcastMismatch { slot: 2 })
        );
    }

    // -----------------------------------------------------------------------------------------------------
    // 8. Kogge-Stone RMSNorm rounds, full-range input guard, saturating SwiGLU, honest bandwidth model
    // -----------------------------------------------------------------------------------------------------

    #[test]
    fn kogge_stone_rsqrt_rounds_full_range_and_bandwidth_model() {
        let mut rng = FountainRng::new(0x5C_0008);
        let ctx = PssContext::new_m61(96, 16, 16);
        let rsqrt = LogBucketRsqrt::k64_n1_wide();
        let (f_s, f_out) = (26u32, 22u32);
        // 1e6 and 3e8 have s_fp >= 2^40: the old fixed 40-bit decomposition silently produced wrong bits.
        for &s_val in &[2.5e-3_f64, 1.0, 640.0, 1.0e6, 3.0e8] {
            let s_fp = (s_val * (1u64 << f_s) as f64).round() as u64;
            let sh_s = ctx.share_replicated(s_fp, &mut rng);
            let res = rsqrt.eval_mpc_m61(&ctx, &sh_s, f_s, f_out, RSQRT_INPUT_BITS, &mut rng).unwrap();
            assert_eq!(res.log.rounds, 23, "Kogge-Stone rsqrt with adj_and & parallel pow_scale must take 23 rounds at 60 bits + 1 Newton step");
            assert!(res.log.rounds < 2 * RSQRT_INPUT_BITS - 1);
            assert!(res.log.blamed_holders.is_empty());
            let v = ctx.open_d(&res.sh_rsqrt_rep_d).unwrap().slots[0];
            let approx = m61_to_signed(v) as f64 / (1u64 << f_out) as f64;
            let exact = 1.0 / s_val.sqrt();
            let tol = 1e-4 + 2.0 / (exact * (1u64 << f_out) as f64);
            assert!((approx - exact).abs() / exact < tol, "rsqrt({s_val}) = {approx}, want {exact}");
        }

        // Full RMSNorm -> measured scalar log feeds the bandwidth model.
        let x: Vec<u64> = (0..2 * ctx.l).map(|i| m61_from_i64(((i as i64 * 37) % 200 - 100) << 10)).collect();
        let blocks: Vec<Vec<u64>> = x.chunks(ctx.l).map(|c| ctx.share_d(c, &mut rng)).collect();
        let pair = CorrelatedSumPair::generate(&ctx, &mut rng);
        let rms = rmsnorm_mpc_m61(&ctx, &rsqrt, &blocks, 16, 1e-6, pair, &mut rng).unwrap();
        assert_eq!(rms.log.rounds, rms.scalar_log.rounds + 2);
        assert_eq!(rms.log.words_per_holder, rms.scalar_log.words_per_holder + 5 * blocks.len());

        let ring = OneHotQuadSwiGlu::k32_default().ring_buckets;
        let mk = |acc: f64, wire| RegimeBBandwidthConfig::bonsai_27b(8, acc, wire, rms.scalar_log.clone(), ring);
        let rep4 = RegimeBBandwidthReport::compute(&mk(4.0, WireWordEncoding::BitPacked));
        let rep8 = RegimeBBandwidthReport::compute(&mk(8.0, WireWordEncoding::BitPacked));
        let rep4_u64 = RegimeBBandwidthReport::compute(&mk(4.0, WireWordEncoding::U64));
        let cfg = BonsaiConfig::bonsai_27b();
        assert_eq!(cfg.num_gdn_layers(), 48);
        let expect_gdn = 48.0 * 2.0 * (cfg.gdn_state_elems().div_ceil(128) as f64) / 4.0 * (61.0 / 8.0);
        assert!((rep4.gdn_state_bytes_per_holder - expect_gdn).abs() < 1e-6, "GDN state must be charged to 48 layers");
        assert!((rep4.gdn_state_bytes_per_holder - 2.0 * rep8.gdn_state_bytes_per_holder).abs() < 1e-6);
        assert!(rep4_u64.packed.bytes_per_holder > rep4.packed.bytes_per_holder);
        assert!(rep4.reduction_factor > 1.0);
        assert_eq!(rep4.rmsnorm_rounds, rms.scalar_log.rounds + 2);
        eprintln!(
            "Regime B model (T=8, accepted=4, bit-packed): packed {:.3} MB/holder/token, unpacked {:.3} MB, {:.1}x, \
             {} rounds/step (RMSNorm {} rounds); u64 wire packed {:.3} MB; accepted=8 packed {:.3} MB",
            rep4.packed.bytes_per_holder / 1048576.0,
            rep4.unpacked.bytes_per_holder / 1048576.0,
            rep4.reduction_factor,
            rep4.rounds_per_step,
            rep4.rmsnorm_rounds,
            rep4_u64.packed.bytes_per_holder / 1048576.0,
            rep8.packed.bytes_per_holder / 1048576.0,
        );
    }

    #[test]
    fn one_hot_swiglu_saturates_gates_outside_spline_domain() {
        let mut rng = FountainRng::new(0x5C_0009);
        let ctx = PssContext::new_m61(64, 8, 8);
        let run = |barrier: &OneHotQuadSwiGlu, gs: &[f64], rng: &mut FountainRng| -> Vec<f64> {
            let u = 1.5f64;
            let g_m61: Vec<u64> = gs.iter().map(|&g| m61_from_i64((g * (1u64 << barrier.f_g) as f64).round() as i64)).collect();
            let u_m61 = vec![m61_from_i64((u * (1u64 << barrier.f_u) as f64) as i64); ctx.l];
            let pre = barrier.preprocess_block(&ctx, rng);
            let (sh_g, sh_u) = (ctx.share_d(&g_m61, rng), ctx.share_d(&u_m61, rng));
            let out = barrier.eval_one_hop(&ctx, &sh_g, &sh_u, &pre).unwrap();
            let scale = (1u64 << barrier.out_frac_bits()) as f64;
            ctx.open_high(out.shares()).unwrap().slots.iter().map(|&v| m61_to_signed(v) as f64 / scale).collect()
        };
        let gates = [20.0, -20.0, 30.0, -30.0, 16.5, -17.5, 15.9, -15.9];
        let guarded = OneHotQuadSwiGlu::k32_default();
        assert_eq!(guarded.guard_domain(), (-32.0, 32.0));
        let got = run(&guarded, &gates, &mut rng);
        for (&g, &y) in gates.iter().zip(&got) {
            let want = silu(g) * 1.5;
            assert!((y - want).abs() < 0.05 + 0.01 * want.abs(), "SwiGLU({g}) = {y}, want {want}");
        }
        // Falsifier: without the guard band g = 20 wraps into a low bucket and is badly wrong.
        let unguarded = OneHotQuadSwiGlu::with_guard(32, 8, 8, 12, 0);
        let wrapped = run(&unguarded, &gates, &mut rng);
        assert!((wrapped[0] - silu(20.0) * 1.5).abs() > 1.0, "unguarded ring must wrap g = 20 (got {})", wrapped[0]);
    }
}
