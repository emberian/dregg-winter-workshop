import Hfhss.Riesel61
import Hfhss.TracedMatrixHss
import Hfhss.CarryRoundingAndFolding
import Hfhss.CryptanalysisFalsifiers
import Hfhss.DarkPouw
import Hfhss.DeepSoundness
import Hfhss.C127OutputSwitch
import Hfhss.C127CoeffGemm
import Hfhss.ThreeCustodianNoise
import Hfhss.ActiveFhe
import Hfhss.ValidationLiftAndRounding
import Hfhss.SettlementSoundness
import Hfhss.ScalarOneHot
import Hfhss.CompactMlweDistributions
import Hfhss.WeightRandomizer
import Hfhss.PcgSacrifice
import Hfhss.RnsBconvBytes
import Hfhss.RnsTruncation
import Hfhss.RnsCompare
import Hfhss.RnsSpline
import Hfhss.RnsAttention
import Hfhss.ReceiverRerandomisation
import Hfhss.BernsteinAndEveryday80
import Hfhss.C127LeveledChain30
import Hfhss.TwoPlane3pcSound
import Hfhss.LpnPouw

import Hfhss.AuthenticatedShares
import Hfhss.BitTruncation
import Hfhss.C127Rescale30
import Hfhss.ErasureHonestModel
import Hfhss.GdnChunk
import Hfhss.GdnForest
import Hfhss.IndCpaDAndVerifyBeforeDecrypt
import Hfhss.LpnDigits
import Hfhss.LpnMask
import Hfhss.MaskBinding
import Hfhss.MaxFreeSoftmax
import Hfhss.RssWeights
import Hfhss.SilentPcgAndRevocation
import Hfhss.Tactics
import Hfhss.VectorSplineAndOneHot
import Hfhss.VerifiableDcfSpline
import Hfhss.VerifiedGates
import Hfhss.ZeroCustodianRlwe
import Hfhss.StreamReinsPire
import Hfhss.ConcreteSecurity.Shipped.StreamReinsPire58
import Hfhss.Dec5Cryptanalysis
import Hfhss.ConsensusTicketSound
import Hfhss.StreamReinsPireGame
import Hfhss.PreDecryptSketch
import Hfhss.ThresholdQuorumPhaseSim
import Dsig.Tactics.StdAxioms

/-!
# Kernel Axiom Audit (`seL4` Verification Bar)

Enforces via `#guard_msgs` during `lake build` that every main theorem across
`Riesel61`, `TracedMatrixHss`, `CarryRoundingAndFolding`, `CryptanalysisFalsifiers`,
and `DeepSoundness` depends exclusively on standard Lean kernel axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero unproved placeholders, zero `Lean.ofReduceBool`,
and zero custom `axiom` declarations.
-/

-- 1. Riesel61: 122-bit multiplier-free reducer, roots of unity, quintic dichotomy, and B61Ext5
#assert_std_axioms Hfhss.mul_lt_p61_sq

#assert_std_axioms Hfhss.mul_lt_two_pow_122

#assert_std_axioms Hfhss.wire_concat_eq_arith_suffix_sums

#assert_std_axioms Hfhss.telescoping_suffix_sum_identity

#assert_std_axioms Hfhss.reduceP61_spec

#assert_std_axioms Hfhss.reduceP61_eq_mod

#assert_std_axioms Hfhss.reduceP61_eq_3way_of_lt_sq

#assert_std_axioms Hfhss.i_p61_sq_add_one_mod

#assert_std_axioms Hfhss.eta127_root_spec

#assert_std_axioms Hfhss.eta127_primitive_order_127

#assert_std_axioms Hfhss.nat_pow5_sub_self_mod5

#assert_std_axioms Hfhss.mod5_eq_one_iff_pow5_mod5_eq_one

#assert_std_axioms Hfhss.p61_sub_one_coprime_5

#assert_std_axioms Hfhss.p61_pow5_sub_one_coprime_5

#assert_std_axioms Hfhss.d_inv5_spec

#assert_std_axioms Hfhss.reduceB61Ext5Deg8_eq_polyRem

#assert_std_axioms Hfhss.reduceB61Ext5Deg8_euclid_identity

-- 2. TracedMatrixHss: Bivariate Gentry-Lee trace, traced-axis HSS, and reversed-column M1
#assert_std_axioms Hfhss.traceMul_eq_matmul_transpose

#assert_std_axioms Hfhss.negacyclic_adjoint

#assert_std_axioms Hfhss.traced_axis_hss_commutes

#assert_std_axioms Hfhss.first_axis_hss_counterexample

#assert_std_axioms Hfhss.reversed_col_dual_readout

#assert_std_axioms Hfhss.reversed_col_rank1_update

-- 3. CarryRoundingAndFolding: Damgard carry, Hole B, Ozaki CRT, Phi81, and adjoint GDN
#assert_std_axioms Hfhss.damgard_divisible_modulus_carry_rounding

#assert_std_axioms Hfhss.hole_b_u64_wrap_counterexample

#assert_std_axioms Hfhss.exact_euclid_quot_rem_unique

#assert_std_axioms Hfhss.symphony_approx_slack_forgery

#assert_std_axioms Hfhss.crt_unique_of_pairwise_coprime

#assert_std_axioms Hfhss.ozaki_crt8_and_crt17_injective

#assert_std_axioms Hfhss.mulPhi81_monomial_reduction_sound

#assert_std_axioms Hfhss.phi81_monomial_constant_term_lookup

#assert_std_axioms Hfhss.adjoint_projected_gdn_step_identity

#assert_std_axioms Hfhss.adjoint_projected_gdn_identity

#assert_std_axioms Hfhss.matInner_outerProd_eq_vecDot_matVec

#assert_std_axioms Hfhss.adjoint_rank1_probe_matvec_step

-- 4. CryptanalysisFalsifiers: Mechanized cryptanalytic attacks & literature refutations
#assert_std_axioms Hfhss.gl8_defining_relations

#assert_std_axioms Hfhss.gl8_pow2_cyclotomic_four_public_roots

#assert_std_axioms Hfhss.gl_pow2_phi_rlwe_projection

#assert_std_axioms Hfhss.okdm_2026_485_sign_erratum

#assert_std_axioms Hfhss.zero_error_halfspace_leakage

#assert_std_axioms Hfhss.wu2025_char2_bug_and_teichmuller_fix

#assert_std_axioms Hfhss.f076_ultraflat_ntru_autocorrelation_leak

-- 5. DarkPouw: Skinny denoising, prime Ozaki CRT, tile bijection, stacked cheater, economic dominance & Freivalds
#assert_std_axioms Hfhss.DarkPouw.skinny_denoise_ring

#assert_std_axioms Hfhss.DarkPouw.skinny_denoise_exact

#assert_std_axioms Hfhss.DarkPouw.prime_ozaki18_crt_injective

#assert_std_axioms Hfhss.DarkPouw.prime8_covers_q40_int8_k5120

#assert_std_axioms Hfhss.DarkPouw.rejects_prime6_fails_q40_int8_k5120

#assert_std_axioms Hfhss.DarkPouw.rejects_pvw2_overflows_int8_k5120

#assert_std_axioms Hfhss.DarkPouw.tier1_6plane_rns_zero_worstcase_failure_k4096

#assert_std_axioms Hfhss.DarkPouw.rejects_prime_ozaki17_insufficient

#assert_std_axioms Hfhss.DarkPouw.marginal_tile_uniform_bijection

#assert_std_axioms Hfhss.DarkPouw.marginal_tile_uniform_bijection_mat

#assert_std_axioms Hfhss.DarkPouw.rejects_identity_units_collapse

#assert_std_axioms Hfhss.DarkPouw.rejects_selfcancel_aligned_seed_independent

#assert_std_axioms Hfhss.DarkPouw.rejects_z256_tile_not_injective

#assert_std_axioms Hfhss.DarkPouw.rejects_composite256_lsb_bias

#assert_std_axioms Hfhss.DarkPouw.stacked_cheater_strictly_beats_naive_zero

#assert_std_axioms Hfhss.DarkPouw.overhead_amgm

#assert_std_axioms Hfhss.DarkPouw.honest_dominates_iff_fee_exceeds_overhead

#assert_std_axioms Hfhss.DarkPouw.public_freivalds_sound_ratProb

#assert_std_axioms Hfhss.DarkPouw.public_freivalds_k18_error_lt_2pow_neg128

#assert_std_axioms Hfhss.DarkPouw.rejects_freivalds_z256_half_error

#assert_std_axioms Hfhss.DarkPouw.rejects_reaction_bit_distinguishes_keys

#assert_std_axioms Hfhss.DarkPouw.native_rns_int4_5planes_and_int8_7planes

#assert_std_axioms Hfhss.DarkPouw.kernel_trick_threshold_r64

-- 6. DeepSoundness: Y⁻¹ conjugation, C127 period trace, CKS26, RatProb adjoint soundness, Riesel series reducer
#assert_std_axioms Hfhss.monoY_mul_conjY_eq_one

#assert_std_axioms Hfhss.Y_mul_neg_Y_pow_pred_eq_one

#assert_std_axioms Hfhss.negMulY_conj_const_eq_dot

#assert_std_axioms Hfhss.negMulY_unconj_const_eq_rev_conv

#assert_std_axioms Hfhss.rejects_unconjugated_negacyclic_rev_conv

#assert_std_axioms Hfhss.c127_coset_trace_matches_pair_formula

#assert_std_axioms Hfhss.c127Y_conj_trace_eq_sum_pair

#assert_std_axioms Hfhss.c127_head_selector_extracts_exact_dot

#assert_std_axioms Hfhss.FinFieldSpec.pow_card_sub_one_eq_one

#assert_std_axioms Hfhss.FinFieldSpec.poly_roots_count_le_deg

#assert_std_axioms Hfhss.p61_is_prime

#assert_std_axioms Hfhss.three_qnr_mod_p61

#assert_std_axioms Hfhss.fp61Sq_card_gt_2_pow_121

#assert_std_axioms Hfhss.fp61Ext5_rabin_bezout_certs

#assert_std_axioms Hfhss.dotE_zero_count_le_pow_pred

#assert_std_axioms Hfhss.adjoint_epoch_soundness_random_vec

#assert_std_axioms Hfhss.adjoint_epoch_soundness_vandermonde

#assert_std_axioms Hfhss.vandermonde_vs_random_vec_strict_gap

#assert_std_axioms Hfhss.rejects_leaked_r_rank1_forgery_prob_one

#assert_std_axioms Hfhss.fp61Sq_epoch_soundness_lt_2_pow_neg121

#assert_std_axioms Hfhss.p61_pow5_gt_2_pow_304

#assert_std_axioms Hfhss.riesel_series_exact_domain

#assert_std_axioms Hfhss.rejects_riesel_series_exact_boundary

#assert_std_axioms Hfhss.rejects_p61_wire_reducer_122bit_truncation

#assert_std_axioms Hfhss.reduce_p61_u128_and_lazy_guard_bounds

#assert_std_axioms Hfhss.ovf127_prefold_sound_and_no_wrap

#assert_std_axioms Hfhss.epoch_replay_binds_claim

#assert_std_axioms Hfhss.sumcheck_complete

#assert_std_axioms Hfhss.sumcheck_quadratic_sound

#assert_std_axioms Hfhss.fp61Sq_sumcheck_sound

-- C127OutputSwitch: q_0 -> q_out switch algebra and the exact worst-case output chain
#assert_std_axioms Hfhss.C127OutputSwitch.switch_decrypts

#assert_std_axioms Hfhss.C127OutputSwitch.delta_divisible

#assert_std_axioms Hfhss.C127OutputSwitch.c127_out_fits_q_out

#assert_std_axioms Hfhss.C127OutputSwitch.q_out_is_38_bits_and_ntt_friendly

#assert_std_axioms Hfhss.C127OutputSwitch.rejects_c127_out_smaller_prime_fails

#assert_std_axioms Hfhss.C127OutputSwitch.rejects_c127_unswitched_noise_exceeds_q_out

-- ThreeCustodianNoise: worst-case correctness of the 3-custodian joint rounding, and its controls
#assert_std_axioms Hfhss.ThreeCustodianNoise.unwrap_exact

#assert_std_axioms Hfhss.ThreeCustodianNoise.lowstep_exact

#assert_std_axioms Hfhss.ThreeCustodianNoise.rejects_lowstep_top_bit_set

#assert_std_axioms Hfhss.ThreeCustodianNoise.joint_round_exact

#assert_std_axioms Hfhss.ThreeCustodianNoise.noiseSum_natAbs_le

#assert_std_axioms Hfhss.ThreeCustodianNoise.worstcase_correct

#assert_std_axioms Hfhss.ThreeCustodianNoise.pt6_3c_worstcase_correct

#assert_std_axioms Hfhss.ThreeCustodianNoise.rejects_pt6_3c_side_condition_k689

#assert_std_axioms Hfhss.ThreeCustodianNoise.rejects_pt6_3c_side_condition_qwen35

#assert_std_axioms Hfhss.ThreeCustodianNoise.rejects_pt6_3c_k689_counterexample

#assert_std_axioms Hfhss.ThreeCustodianNoise.pt6_3c_worstcase_delta21

#assert_std_axioms Hfhss.ThreeCustodianNoise.pt6_3c_worstcase_delta23

#assert_std_axioms Hfhss.ThreeCustodianNoise.rejects_raised_delta_tight

-- ActiveFhe: fingerprint check, flooding
#assert_std_axioms Hfhss.ActiveFhe.fingerprint_residual_indep

#assert_std_axioms Hfhss.ActiveFhe.fingerprint_residual_same

#assert_std_axioms Hfhss.ActiveFhe.fingerprint_forgery_le_one

#assert_std_axioms Hfhss.ActiveFhe.fingerprint_tau_forgery

#assert_std_axioms Hfhss.ActiveFhe.fingerprint_tau_forgery_count

#assert_std_axioms Hfhss.ActiveFhe.fingerprint_tau17_forgery_f229

#assert_std_axioms Hfhss.ActiveFhe.rejects_fingerprint_known_key

#assert_std_axioms Hfhss.ActiveFhe.rejects_fingerprint_known_key_f229

#assert_std_axioms Hfhss.ActiveFhe.rejects_fingerprint_discriminates

#assert_std_axioms Hfhss.ActiveFhe.crt5_nonzero

#assert_std_axioms Hfhss.ActiveFhe.fingerprint_forgery_mod_prime

#assert_std_axioms Hfhss.ActiveFhe.fingerprint_forgery_zq5

#assert_std_axioms Hfhss.ActiveFhe.finCount_tuple_le

#assert_std_axioms Hfhss.ActiveFhe.fingerprint_tau_forgery_zq5

#assert_std_axioms Hfhss.ActiveFhe.zq5_tau17_fraction

#assert_std_axioms Hfhss.ActiveFhe.fingerprint_tau17_forgery_zq5

#assert_std_axioms Hfhss.ActiveFhe.rejects_fingerprint_zq5_multiple

#assert_std_axioms Hfhss.ActiveFhe.q5_factorisation

#assert_std_axioms Hfhss.ActiveFhe.tau17_exceeds_2_pow_128

#assert_std_axioms Hfhss.ActiveFhe.flood_round_correct

#assert_std_axioms Hfhss.ActiveFhe.rejects_flood_out_of_bound

#assert_std_axioms Hfhss.ActiveFhe.postcheck_depends_on_noise

-- ValidationLiftAndRounding: the validation/ share lift and readout rounding, exact windows and controls
#assert_std_axioms Hfhss.ValidationLiftAndRounding.lift_carry_exact

#assert_std_axioms Hfhss.ValidationLiftAndRounding.lift_exact

#assert_std_axioms Hfhss.ValidationLiftAndRounding.lift_wrong_one_past_window_top

#assert_std_axioms Hfhss.ValidationLiftAndRounding.lift_wrong_one_past_window_bottom

#assert_std_axioms Hfhss.ValidationLiftAndRounding.readout_exact

#assert_std_axioms Hfhss.ValidationLiftAndRounding.readout_worstcase

#assert_std_axioms Hfhss.ValidationLiftAndRounding.readout_d128

#assert_std_axioms Hfhss.ValidationLiftAndRounding.readout_d256

#assert_std_axioms Hfhss.ValidationLiftAndRounding.readout_wrong_for_row_of_2pow17_plus_1_at_d256

#assert_std_axioms Hfhss.ValidationLiftAndRounding.lift_open16_onto

#assert_std_axioms Hfhss.ValidationLiftAndRounding.lift_open16_inj

#assert_std_axioms Hfhss.ValidationLiftAndRounding.lift_open27_bij

#assert_std_axioms Hfhss.ValidationLiftAndRounding.lift_opening_without_pad_top_bit_tells_secrets_apart

-- SettlementSoundness: M61 primality (Lucas) and the two-prime integer settlement bound

#assert_std_axioms Hfhss.DarkPouw.Settlement.m61_is_prime

#assert_std_axioms Hfhss.DarkPouw.Settlement.lucas_prime

#assert_std_axioms Hfhss.DarkPouw.Settlement.leg_count_mul_le

#assert_std_axioms Hfhss.DarkPouw.Settlement.settle_integer_gemm_sound

#assert_std_axioms Hfhss.DarkPouw.Settlement.settle_integer_gemm_error_lt_2pow_neg182

#assert_std_axioms Hfhss.DarkPouw.Settlement.rejects_one_prime_leg_accepts_every_probe

#assert_std_axioms Hfhss.DarkPouw.Settlement.rejects_range_check_needed

-- ScalarOneHot: the scalar DPF spline gates' one-hot check over its challenge pair

#assert_std_axioms Hfhss.FinFieldSpec.scalar_one_hot_sound

#assert_std_axioms Hfhss.FinFieldSpec.scalar_one_hot_complete

#assert_std_axioms Hfhss.VectorSpline.scalar_one_hot_sound_fp61_k4096

#assert_std_axioms Hfhss.VectorSpline.rejects_scalar_residual_blend

-- CompactMlweDistributions: the sampled key and noise variances the lattice estimator is fed

#assert_std_axioms Hfhss.CompactMlweDistributions.noise_pmf

#assert_std_axioms Hfhss.CompactMlweDistributions.secret_pmf

#assert_std_axioms Hfhss.CompactMlweDistributions.joint_noise_variance

#assert_std_axioms Hfhss.CompactMlweDistributions.joint_secret_variance

#assert_std_axioms Hfhss.CompactMlweDistributions.one_corrupt_noise_variance

#assert_std_axioms Hfhss.CompactMlweDistributions.one_corrupt_secret_variance

#assert_std_axioms Hfhss.CompactMlweDistributions.rejects_next_mod2_noise_variance

-- ActiveFhe: pair-known authentication, phase wrap decoding, message component check, smudging
#assert_std_axioms Hfhss.ActiveFhe.known_auth_mac_sum

#assert_std_axioms Hfhss.ActiveFhe.known_auth_honest_accepts

#assert_std_axioms Hfhss.ActiveFhe.known_auth_forgery_residual

#assert_std_axioms Hfhss.ActiveFhe.known_auth_forgery_le_one

#assert_std_axioms Hfhss.ActiveFhe.known_auth_mac_only_rejected

#assert_std_axioms Hfhss.ActiveFhe.known_auth_forgery_fp61

#assert_std_axioms Hfhss.ActiveFhe.known_auth_mac_only_rejected_fp61

#assert_std_axioms Hfhss.ActiveFhe.rejects_known_auth_discriminates

#assert_std_axioms Hfhss.ActiveFhe.phase_wrap

#assert_std_axioms Hfhss.ActiveFhe.wrap_decode_window

#assert_std_axioms Hfhss.ActiveFhe.wrap_decode_window_covers_plan

#assert_std_axioms Hfhss.ActiveFhe.rejects_wrap_decode_without_gap

#assert_std_axioms Hfhss.ActiveFhe.msg_component_check

#assert_std_axioms Hfhss.ActiveFhe.msg_components_sum

#assert_std_axioms Hfhss.ActiveFhe.rejects_msg_check_without_range

#assert_std_axioms Hfhss.ActiveFhe.shift_tv_lower

#assert_std_axioms Hfhss.ActiveFhe.shift_tv_lower_ceil

#assert_std_axioms Hfhss.ActiveFhe.smudging_infeasible

#assert_std_axioms Hfhss.ActiveFhe.uniform_shift_count

-- Review follow-ups: general two-prime settlement, the Q5 lift instance, the nu-term counterexample

#assert_std_axioms Hfhss.DarkPouw.Settlement.two_prime_settlement_sound

#assert_std_axioms Hfhss.DarkPouw.Settlement.settle_q5_lift_sound

#assert_std_axioms Hfhss.VectorSpline.rejects_zero_vector_needs_nu

-- review fixes: padded qwen35 counterexamples
#assert_std_axioms Hfhss.ThreeCustodianNoise.noiseSum_append

#assert_std_axioms Hfhss.ThreeCustodianNoise.rejects_pt6_3c_qwen35_counterexamples

-- WeightRandomizer: PTQ1_0-native matrix-rank admissibility & counting bijection

#assert_std_axioms Hfhss.DarkPouw.WeightRandomizer.countP_comp_bijection

#assert_std_axioms Hfhss.DarkPouw.WeightRandomizer.pigeonhole_12_offdiag_perm

#assert_std_axioms Hfhss.DarkPouw.WeightRandomizer.perm_total_offdiag_nnz_le_128

#assert_std_axioms Hfhss.DarkPouw.WeightRandomizer.perm_offdiag_block_hasRankLe_10

#assert_std_axioms Hfhss.DarkPouw.WeightRandomizer.rejects_diag_plus_rank1_offdiag

#assert_std_axioms Hfhss.DarkPouw.WeightRandomizer.diag_plus_rank1_offdiag_hasRankLe_one

#assert_std_axioms Hfhss.DarkPouw.WeightRandomizer.rejects_kronecker_unfolding_rank_one

#assert_std_axioms Hfhss.DarkPouw.WeightRandomizer.kronecker_unfolding_hasRankLe_one

#assert_std_axioms Hfhss.DarkPouw.WeightRandomizer.disjoint_halves_13_edits_rank_le_seven


-- PcgSacrifice: the post-commitment sacrifice of PCG products (pcgcorr.rs)
#assert_std_axioms Hfhss.PcgSacrifice.sacResidual_errors

#assert_std_axioms Hfhss.PcgSacrifice.sacrifice_coin_accepts_le_one

#assert_std_axioms Hfhss.PcgSacrifice.sacrifice_value_only_error_residual_nonzero

#assert_std_axioms Hfhss.PcgSacrifice.sacrifice_accepts_error_chosen_after_coin

#assert_std_axioms Hfhss.PcgSacrifice.sacResidual_errors_linear

#assert_std_axioms Hfhss.PcgSacrifice.weighted_residual_zero_le

#assert_std_axioms Hfhss.PcgSacrifice.sacrifice_mac_test_accepts_le

-- RnsBconvBytes: offset centred lift, byte recomposition and diagonals, u32 and Montgomery bounds of bconv_i8
#assert_std_axioms Hfhss.RnsBconvBytes.offset_recovers_centred

#assert_std_axioms Hfhss.RnsBconvBytes.seven_bytes_recompose

#assert_std_axioms Hfhss.RnsBconvBytes.byte_diagonals

#assert_std_axioms Hfhss.RnsBconvBytes.diagonal_fits_u32

#assert_std_axioms Hfhss.RnsBconvBytes.diagonal_bound_is_tight

#assert_std_axioms Hfhss.RnsBconvBytes.offset_sum_fits_one_reduction

#assert_std_axioms Hfhss.PcgSacrifice.sacrifice_mac_test_accepts_le_entrywise

#assert_std_axioms Hfhss.PcgSacrifice.sacrifice_mac_accepts_error_chosen_after_coin

#assert_std_axioms Hfhss.RnsBconvBytes.byte_diagonals_nat

#assert_std_axioms Hfhss.RnsBconvBytes.word_product_diagonals

-- RnsTruncation: wrap-free pair-seeded truncation over p61 * m61
#assert_std_axioms Hfhss.RnsTruncation.trunc_sound

#assert_std_axioms Hfhss.RnsTruncation.opening_determines

#assert_std_axioms Hfhss.RnsTruncation.opening_stat_dist_deployed

#assert_std_axioms Hfhss.RnsTruncation.range_rns_sound

-- RnsSpline: pair-seeded two-plane spline (exact carry, point check, view statistical distance)
#assert_std_axioms Hfhss.RnsSpline.eval_point_window

#assert_std_axioms Hfhss.RnsSpline.one_tick_exact

#assert_std_axioms Hfhss.RnsSpline.hat_from_opening

#assert_std_axioms Hfhss.RnsSpline.carry_planes_agree

#assert_std_axioms Hfhss.RnsSpline.point_check_hint

#assert_std_axioms Hfhss.RnsSpline.point_check_cubic

#assert_std_axioms Hfhss.RnsSpline.evaluator_view_deployed

#assert_std_axioms Hfhss.RnsSpline.dealer_view_l1

#assert_std_axioms Hfhss.RnsSpline.batch_coin_count

#assert_std_axioms Hfhss.RnsSpline.batch_coin_deployed

#assert_std_axioms Hfhss.RnsSpline.batch_square_identity

#assert_std_axioms Hfhss.RnsSpline.batch_dealer_shift

-- RnsCompare: sarvam's exact comparison with trunc_rns's two-unit error
#assert_std_axioms Hfhss.RnsCompare.greater_exact

#assert_std_axioms Hfhss.RnsCompare.greater_sound

#assert_std_axioms Hfhss.RnsCompare.old_middle_bound_fails

#assert_std_axioms Hfhss.RnsCompare.greater_wrong_with_upward_shift

#assert_std_axioms Hfhss.RnsCompare.greater_wrong_with_two_tick_shift

-- RnsAttention: the softmax normalization of the two-plane attention mixer
#assert_std_axioms Hfhss.RnsAttention.softmax_weight_l1

#assert_std_axioms Hfhss.RnsAttention.weight_l1_needs_the_reciprocal_bound

-- C127CoeffGemm: plaintext-weight matmul as a GEMM over ciphertext coefficients, and gemm_pt.comp arithmetic
#assert_std_axioms Hfhss.C127CoeffGemm.gemm_relation

#assert_std_axioms Hfhss.C127CoeffGemm.gemm_decrypts

#assert_std_axioms Hfhss.C127CoeffGemm.slots_of_gemm

#assert_std_axioms Hfhss.C127CoeffGemm.channel_layout_matmul

#assert_std_axioms Hfhss.C127CoeffGemm.residues_determine_mod_Q

#assert_std_axioms Hfhss.C127CoeffGemm.q0_q1_bezout

#assert_std_axioms Hfhss.C127CoeffGemm.montgomery_words_commute

#assert_std_axioms Hfhss.C127CoeffGemm.offset_weights

#assert_std_axioms Hfhss.C127CoeffGemm.offset_byte_diagonals

#assert_std_axioms Hfhss.C127CoeffGemm.diagonal_fits_u32_until_fold

#assert_std_axioms Hfhss.C127CoeffGemm.fold_bound_is_tight

#assert_std_axioms Hfhss.C127CoeffGemm.fold_fits_one_reduction

#assert_std_axioms Hfhss.C127CoeffGemm.montgomery_restore

-- ActiveFhe: shiftMass support fix, counterexamples, and unconditional smudging TVD bounds
#assert_std_axioms Hfhss.ActiveFhe.shiftMass_eq_l1_half_of_supported

#assert_std_axioms Hfhss.ActiveFhe.out_of_window_weight_breaks_naive_shiftMass

#assert_std_axioms Hfhss.ActiveFhe.wide_uniform_tvd_violates_unbounded_hhide

#assert_std_axioms Hfhss.ActiveFhe.uniform_smudging_tvd_le

#assert_std_axioms Hfhss.ActiveFhe.deployed_rns_trunc_smudging_vb48

#assert_std_axioms Hfhss.ActiveFhe.smudging_infeasible_tvd

-- ReceiverRerandomisation: general R-bilinear matrix & TM-HSS traceMul receiver re-randomisation
#assert_std_axioms Hfhss.ReceiverRerandomisation.rerand_product

#assert_std_axioms Hfhss.ReceiverRerandomisation.rerand_mac

#assert_std_axioms Hfhss.ReceiverRerandomisation.rerand_sacrifice_residual

#assert_std_axioms Hfhss.ReceiverRerandomisation.rerand_shift_uniform

#assert_std_axioms Hfhss.ReceiverRerandomisation.matMulTransposeBilinear

#assert_std_axioms Hfhss.ReceiverRerandomisation.lowerTriBilinear

#assert_std_axioms Hfhss.ReceiverRerandomisation.traceMulBilinear

#assert_std_axioms Hfhss.ReceiverRerandomisation.rerand_zq_matmul_transpose_product

#assert_std_axioms Hfhss.ReceiverRerandomisation.rerand_traceMul_commutes_secret

#assert_std_axioms Hfhss.ReceiverRerandomisation.missing_cross_constant_breaks_matmul_transpose_rerand

-- BernsteinAndEveryday80: Standard128 vs Everyday80 rows, p61 threshold, CRT hints, pack_i16
#assert_std_axioms Hfhss.BernsteinAndEveryday80.all_standard128_rows_valid

#assert_std_axioms Hfhss.BernsteinAndEveryday80.all_everyday80_single_prime_rows_valid

#assert_std_axioms Hfhss.BernsteinAndEveryday80.all_everyday80_dual_fallback_rows_valid

#assert_std_axioms Hfhss.BernsteinAndEveryday80.deployed_row_joint_round_exact

#assert_std_axioms Hfhss.BernsteinAndEveryday80.single_prime_p61_settlement_sound_when_twice_bound_lt_p61

#assert_std_axioms Hfhss.BernsteinAndEveryday80.everyday80_single_prime_row_lt_2pow_neg121

#assert_std_axioms Hfhss.BernsteinAndEveryday80.dual_prime_two_probe_settlement_sound

#assert_std_axioms Hfhss.BernsteinAndEveryday80.standard128_row_settlement_sound

#assert_std_axioms Hfhss.BernsteinAndEveryday80.overflows_single_prime_p61_at_q6_k17408_l127

#assert_std_axioms Hfhss.BernsteinAndEveryday80.aligned_activation_exceeds_bernstein_mbias_at_q4_k17408

#assert_std_axioms Hfhss.BernsteinAndEveryday80.crt_partials_eq_mod_q_hint

#assert_std_axioms Hfhss.BernsteinAndEveryday80.pack_i16_lossless

#assert_std_axioms Hfhss.BernsteinAndEveryday80.pack_i16_dot_lossless

-- C127LeveledChain30: multi-level 30-bit RNS-CKKS chains, Lucas primes, hoisted hybrid key-switching
#assert_std_axioms Hfhss.C127LeveledChain30.deployed_rns30_chains_valid

#assert_std_axioms Hfhss.C127LeveledChain30.all_deployed_rns30_primes_are_prime

#assert_std_axioms Hfhss.C127LeveledChain30.gemm_pt32_phase_invariant

#assert_std_axioms Hfhss.C127LeveledChain30.ct_mul_raw_phase_invariant

#assert_std_axioms Hfhss.C127LeveledChain30.leveled_chain_rescale_invariant

#assert_std_axioms Hfhss.C127LeveledChain30.hybrid_key_switch_error_div_Psp

#assert_std_axioms Hfhss.C127LeveledChain30.unscaled_key_switch_blows_up_without_special_prime

-- TwoPlane3pcSound: Zm zero-divisor MAC vs Ext2 repair, GDN parallel-prefix scan, 2-step Newton rsqrt
#assert_std_axioms Hfhss.TwoPlane3pcSound.product_ring_scalar_mac_zero_divisor_bound

#assert_std_axioms Hfhss.TwoPlane3pcSound.scalar_mac_zero_divisor_forgery

#assert_std_axioms Hfhss.TwoPlane3pcSound.ext2_product_mac_sound

#assert_std_axioms Hfhss.TwoPlane3pcSound.gl2_coupled_mac_sound

#assert_std_axioms Hfhss.TwoPlane3pcSound.affine_step_assoc

#assert_std_axioms Hfhss.TwoPlane3pcSound.gdn_prefix_scan_eq_sequential

#assert_std_axioms Hfhss.TwoPlane3pcSound.gdn_affine_step_matches_delta_rule

#assert_std_axioms Hfhss.TwoPlane3pcSound.gdn_balanced_prefix_48_depth

#assert_std_axioms Hfhss.TwoPlane3pcSound.newton_rsqrt_two_step_residual_bound

#assert_std_axioms Hfhss.TwoPlane3pcSound.newton_rsqrt_two_step_rel_err_bound

#assert_std_axioms Hfhss.TwoPlane3pcSound.newton_rsqrt_two_step_twosided_rel_err_bound

#assert_std_axioms Hfhss.TwoPlane3pcSound.u2_sub_3_no_root_fp61

#assert_std_axioms Hfhss.TwoPlane3pcSound.i2_add_1_no_root_fm61

#assert_std_axioms Hfhss.TwoPlane3pcSound.neg_one_qnr_mod_m61

#assert_std_axioms Hfhss.TwoPlane3pcSound.quad_irreducible_of_no_root

#assert_std_axioms Hfhss.TwoPlane3pcSound.u2_sub_3_irreducible_fp61

#assert_std_axioms Hfhss.TwoPlane3pcSound.i2_add_1_irreducible_fm61

#assert_std_axioms Hfhss.TwoPlane3pcSound.normExt2P61_ne_zero

#assert_std_axioms Hfhss.TwoPlane3pcSound.normExt2M61_ne_zero

#assert_std_axioms Hfhss.TwoPlane3pcSound.p61_sq_gt_two_pow_121_97

#assert_std_axioms Hfhss.TwoPlane3pcSound.ext2_batch_mac_tot_eq_lincomb

#assert_std_axioms Hfhss.TwoPlane3pcSound.ext2_batch_mac_complete

#assert_std_axioms Hfhss.TwoPlane3pcSound.ext2_batch_lincomb_sound_lt_2pow_neg121_97

#assert_std_axioms Hfhss.TwoPlane3pcSound.corrupt_custodian_verify_eq_committed_lincomb

#assert_std_axioms Hfhss.TwoPlane3pcSound.ext2_two_plane_batch_mac_joint_sound

#assert_std_axioms Hfhss.TwoPlane3pcSound.rejects_product_ring_batch_weight_zero_divisor

-- LpnPouw: deterministic 1-pass HRW parallel work distribution & burned-base-fee strict dominance
#assert_std_axioms Hfhss.DarkPouw.LpnPouw.hrw_m_miners_disjoint_zero_duplicate_work

#assert_std_axioms Hfhss.DarkPouw.LpnPouw.shared_best_job_without_hrw_duplicates_all_miners

#assert_std_axioms Hfhss.DarkPouw.LpnPouw.burned_base_fee_strict_dominance

#assert_std_axioms Hfhss.DarkPouw.LpnPouw.zero_base_fee_permits_free_wash_mining

-- GdnChunk & GdnForest: chunk-parallel GDN unrolling and forest recurrence
#assert_std_axioms Hfhss.GdnChunk.state_unrolled

#assert_std_axioms Hfhss.GdnChunk.u_unrolled

#assert_std_axioms Hfhss.GdnChunk.decay_needed_before_contraction

#assert_std_axioms Hfhss.GdnForest.state_unrolled

#assert_std_axioms Hfhss.GdnForest.u_unrolled

#assert_std_axioms Hfhss.GdnForest.sibling_term_changes_u

-- LpnDigits & LpnMask: digit-stacked LPN masking & epoch fold soundness
#assert_std_axioms Hfhss.DarkPouw.LpnDigits.lpn_digits_output_exact

#assert_std_axioms Hfhss.DarkPouw.LpnDigits.lpn_digits_wrong_output_rare

#assert_std_axioms Hfhss.DarkPouw.LpnMask.lpn_wrong_output_rare

#assert_std_axioms Hfhss.DarkPouw.LpnMask.deployed_dual_ok

#assert_std_axioms Hfhss.DarkPouw.LpnMask.deployed_t_minimal

#assert_std_axioms Hfhss.DarkPouw.LpnMask.epoch_fold_sound

-- MaxFreeSoftmax: RoPE norm preservation and score-domain bounds
#assert_std_axioms Hfhss.MaxFreeSoftmax.cauchy_schwarz

#assert_std_axioms Hfhss.MaxFreeSoftmax.score_in_table

#assert_std_axioms Hfhss.MaxFreeSoftmax.projection_in_table

#assert_std_axioms Hfhss.MaxFreeSoftmax.score_out_of_table_without_norm_bound

#assert_std_axioms Hfhss.MaxFreeSoftmax.rope_norm_grows_with_unnormalized_coefficients

-- VerifiableDcfSpline, VectorSplineAndOneHot, AuthenticatedShares, VerifiedGates, BitTruncation
#assert_std_axioms Hfhss.VerifiableDcfSpline.mask_bijection_unique

#assert_std_axioms Hfhss.VerifiableDcfSpline.cyclic_dpf_shifted_lut_identity

#assert_std_axioms Hfhss.VerifiableDcfSpline.b61Ext5_spdz_mac_forgery_bound

#assert_std_axioms Hfhss.VectorSpline.one_hot_sketch_soundness_fp61

#assert_std_axioms Hfhss.AuthShares.mac_stream_forgery_fp61

#assert_std_axioms Hfhss.VerifiedGates.range_check_sound

#assert_std_axioms Hfhss.BitTruncation.bit_trunc_exact

#assert_std_axioms Hfhss.BitTruncation.bit_range_sound

-- IndCpaDAndVerifyBeforeDecrypt & ErasureHonestModel
#assert_std_axioms Hfhss.IndCpaDAndVerifyBeforeDecrypt.verify_before_decrypt_blocks_malformed_ct_oracle

#assert_std_axioms Hfhss.IndCpaDAndVerifyBeforeDecrypt.c127_approx_requires_rounding_or_flooding

#assert_std_axioms Hfhss.ErasureHonestModel.uniform_zero_sum_refresh_hides_target_share

#assert_std_axioms Hfhss.ErasureHonestModel.signed_chained_erasure_blocks_lazy_and_stale

#assert_std_axioms Hfhss.ErasureHonestModel.fp61Ext5_epoch_soundness_lt_2_pow_neg304

#assert_std_axioms Hfhss.ErasureHonestModel.fp61Ext5_sumcheck_sound

-- Zero-custodian constant-term RLWE unmasking (`ZeroCustodianRlwe.lean`)
#assert_std_axioms Hfhss.ZeroCustodian.qRlwe_is_prime

#assert_std_axioms Hfhss.ZeroCustodian.deltaR_mul_q5

#assert_std_axioms Hfhss.ZeroCustodian.mulNegacyclic_const

#assert_std_axioms Hfhss.ZeroCustodian.mask_phase_coeff

#assert_std_axioms Hfhss.ZeroCustodian.evalAt_mulNegacyclic

#assert_std_axioms Hfhss.ZeroCustodian.slot_phase

#assert_std_axioms Hfhss.ZeroCustodian.gadget_reconstruct

#assert_std_axioms Hfhss.ZeroCustodian.gadget_reconstruct_sum

#assert_std_axioms Hfhss.ZeroCustodian.gadgetDigit_range

#assert_std_axioms Hfhss.ZeroCustodian.rlwe_decode_within

#assert_std_axioms Hfhss.ZeroCustodian.zero_custodian_decrypt_exact

#assert_std_axioms Hfhss.ZeroCustodian.std128_mask_budget

#assert_std_axioms Hfhss.ZeroCustodian.ev80_mask_budget

#assert_std_axioms Hfhss.ZeroCustodian.std128_tau_sq

#assert_std_axioms Hfhss.ZeroCustodian.ev80_tau_sq

#assert_std_axioms Hfhss.ZeroCustodian.mask_reaction_none_of_reject

#assert_std_axioms Hfhss.ZeroCustodian.mask_reaction_of_honest

#assert_std_axioms Hfhss.ZeroCustodian.mask_wrong_answer_accept_count

#assert_std_axioms Hfhss.ZeroCustodian.mask_wrong_answer_three_probes

-- `StreamReinsPIRe-PTQ1` block-negacyclic scan, Horner packing, decoding, verdict (`StreamReinsPire.lean`)

#assert_std_axioms Hfhss.StreamReinsPire.scan_extract0

#assert_std_axioms Hfhss.StreamReinsPire.hint_extract0

#assert_std_axioms Hfhss.StreamReinsPire.lwe_phase_eq_hint

#assert_std_axioms Hfhss.StreamReinsPire.scan_phase

#assert_std_axioms Hfhss.StreamReinsPire.mulNegacyclic_basis_sum

#assert_std_axioms Hfhss.StreamReinsPire.ks_exact

#assert_std_axioms Hfhss.StreamReinsPire.step_phase

#assert_std_axioms Hfhss.StreamReinsPire.chain_phase

#assert_std_axioms Hfhss.StreamReinsPire.zc_closed

#assert_std_axioms Hfhss.StreamReinsPire.minus_key_relation

#assert_std_axioms Hfhss.StreamReinsPire.two_mask_phase

#assert_std_axioms Hfhss.StreamReinsPire.two_mask_decrypt

#assert_std_axioms Hfhss.StreamReinsPire.decode_exact

#assert_std_axioms Hfhss.StreamReinsPire.center_of_small

#assert_std_axioms Hfhss.StreamReinsPire.no_wrap

#assert_std_axioms Hfhss.StreamReinsPire.decode_phase

#assert_std_axioms Hfhss.StreamReinsPire.ev80_budget

#assert_std_axioms Hfhss.StreamReinsPire.std128_budget

#assert_std_axioms Hfhss.StreamReinsPire.reject_reads_zero

#assert_std_axioms Hfhss.StreamReinsPire.verdict_secret_independent

#assert_std_axioms Hfhss.StreamReinsPire.leaky_verdict_distinguishes

#assert_std_axioms Hfhss.StreamReinsPire.probe_adjoint

#assert_std_axioms Hfhss.StreamReinsPire.probe_unique

-- 58-bit StreamReinsPIRe primality, noise budgets, and NTT H'_W extractor (`StreamReinsPire.lean`)

#assert_std_axioms Hfhss.StreamReinsPire.qStream58_prime

#assert_std_axioms Hfhss.StreamReinsPire.qStream58_mod_two_pow

#assert_std_axioms Hfhss.StreamReinsPire.ev80_58b_budget

#assert_std_axioms Hfhss.StreamReinsPire.std128_58b_budget

#assert_std_axioms Hfhss.StreamReinsPire.ev80_58b_decode_exact

#assert_std_axioms Hfhss.StreamReinsPire.std128_58b_decode_exact

#assert_std_axioms Hfhss.StreamReinsPire.galoisOddMap_bijective

#assert_std_axioms Hfhss.StreamReinsPire.slotOrbit_bijective

#assert_std_axioms Hfhss.StreamReinsPire.horner_ntt_slot_operator

-- Shipped 58-bit StreamReinsPIRe concrete lattice bounds (`ConcreteSecurity/Shipped/StreamReinsPire58.lean`)

#assert_std_axioms Hfhss.ConcreteSecurity.Shipped.streamEv80_58b.dist

#assert_std_axioms Hfhss.ConcreteSecurity.Shipped.streamEv80_58b.classical.atLeast80

#assert_std_axioms Hfhss.ConcreteSecurity.Shipped.streamEv80_58b.quantum265.atLeast80

#assert_std_axioms Hfhss.ConcreteSecurity.Shipped.streamEv80_58b.quantum

#assert_std_axioms Hfhss.ConcreteSecurity.Shipped.streamEv80_58b_eta512.quantum.atLeast84

#assert_std_axioms Hfhss.ConcreteSecurity.Shipped.streamStd128_58b.classical.atLeast128

#assert_std_axioms Hfhss.ConcreteSecurity.Shipped.streamStd128_58b.quantum.atLeast128

#assert_std_axioms Hfhss.ConcreteSecurity.Shipped.streamStd128_58b_splitOneHonest.quantum.atLeast128

-- December 5 mechanized cryptanalysis & algebraic fixes (`Dec5Cryptanalysis.lean`)

#assert_std_axioms Hfhss.Dec5Cryptanalysis.trap2b_high_deg_backsub_leaks

#assert_std_axioms Hfhss.Dec5Cryptanalysis.full_degree_mask_bijection

#assert_std_axioms Hfhss.Dec5Cryptanalysis.nomai_alg8_zero_corrupts_to_neg_one

#assert_std_axioms Hfhss.Dec5Cryptanalysis.unsigned_shift_trunc_exact

#assert_std_axioms Hfhss.Dec5Cryptanalysis.scrape_separate_secret_mismatch_attack

#assert_std_axioms Hfhss.Dec5Cryptanalysis.mu_quotient_scrape_sound

#assert_std_axioms Hfhss.Dec5Cryptanalysis.chunkBuf_matches_step_gdn

#assert_std_axioms Hfhss.Dec5Cryptanalysis.chunkBuf_fixedpoint_drift_bound

-- Layerless committee-free DPWT consensus soundness (`ConsensusTicketSound.lean`)

#assert_std_axioms Hfhss.ConsensusTicketSound.merkle_verify_sound_or_collision

#assert_std_axioms Hfhss.ConsensusTicketSound.ephemeral_miner_pk_rejected

#assert_std_axioms Hfhss.ConsensusTicketSound.nonzero_eta_rejected_on_one_pass

#assert_std_axioms Hfhss.ConsensusTicketSound.bonded_one_pass_grinding_cap

#assert_std_axioms Hfhss.ConsensusTicketSound.bonded_grinding_cost_lower_bound

#assert_std_axioms Hfhss.ConsensusTicketSound.distinct_sigma_requires_distinct_bonded_pk_or_collision

#assert_std_axioms Hfhss.ConsensusTicketSound.rejects_ephemeral_grinding_without_era_gate

#assert_std_axioms Hfhss.ConsensusTicketSound.asert_work_antitone_in_target

#assert_std_axioms Hfhss.ConsensusTicketSound.asert_halflife_jump_scales_work_down

#assert_std_axioms Hfhss.ConsensusTicketSound.asert_timestamp_jump_no_work_amplification

#assert_std_axioms Hfhss.ConsensusTicketSound.asert_chain_timestamp_jump_bound

#assert_std_axioms Hfhss.ConsensusTicketSound.idle_work_strictly_discounted

#assert_std_axioms Hfhss.ConsensusTicketSound.idle_expected_work_strictly_less

#assert_std_axioms Hfhss.ConsensusTicketSound.rejects_block_count_fork_choice_under_timestamp_jump

#assert_std_axioms Hfhss.ConsensusTicketSound.dpwt_consensus_independent_of_custodian_escrow

#assert_std_axioms Hfhss.ConsensusTicketSound.dpwt_public_verify_sound_or_collision

-- Consolidated StreamReinsPIRe split-key Lagrange wrap, IND-CPA game, Shamir quorum & exact-phase simulation

#assert_std_axioms Hfhss.StreamReinsPire.distinctA_blocks_rotation_cancellation

#assert_std_axioms Hfhss.StreamReinsPire.unaligned_modulus_flips_wrapped_decrypt

#assert_std_axioms Hfhss.StreamReinsPire.delta_aligned_rQ_eq_one_exact_split_decrypt

#assert_std_axioms Hfhss.StreamReinsPire.delta_aligned_wrap_vanishes_mod_ring

#assert_std_axioms Hfhss.StreamReinsPire.m_share_lagrange_wrap_le_one_exact_decrypt

#assert_std_axioms Hfhss.StreamReinsPire.m_share_lagrange_wrap_everyday80_witness

#assert_std_axioms Hfhss.StreamReinsPireGame.stream_reins_pire_ind_cpa_two_hop

#assert_std_axioms Hfhss.StreamReinsPireGame.stream_reins_pire_break_witness

#assert_std_axioms Hfhss.StreamReinsPireGame.stream_reins_pire_ind_cpa_eps

#assert_std_axioms Hfhss.StreamReinsPireGame.uniformShift_fin2

#assert_std_axioms Hfhss.StreamReinsPireGame.tooth_reused_A_e_distinguishes

#assert_std_axioms Hfhss.StreamReinsPireGame.tooth_noiseless_circular_ksk_recovers_key

#assert_std_axioms Hfhss.PreDecryptSketch.public_two_probe_sketch_admits_nonzero_forger

#assert_std_axioms Hfhss.PreDecryptSketch.public_two_probe_sketch_forger_mod5

#assert_std_axioms Hfhss.PreDecryptSketch.public_two_probe_sketch_forger_q_stream

#assert_std_axioms Hfhss.PreDecryptSketch.shamir_t_collusion_perfect_privacy

#assert_std_axioms Hfhss.PreDecryptSketch.shamir_t_collusion_perfect_privacy_q_stream

#assert_std_axioms Hfhss.PreDecryptSketch.scrape_dual_screen_completeness_and_soundness

#assert_std_axioms Hfhss.PreDecryptSketch.berlekamp_welch_inband_unique_decode_and_blame

#assert_std_axioms Hfhss.PreDecryptSketch.vendor_operator_domain_cap_survives_full_break

#assert_std_axioms Hfhss.PreDecryptSketch.reply_mask_pad_budget_sharp

#assert_std_axioms Hfhss.PreDecryptSketch.reply_mask_reuse_leaks_linear_diff

#assert_std_axioms Hfhss.ThresholdQuorumPhaseSim.threshold_quorum_phase_simulation

#assert_std_axioms Hfhss.ThresholdQuorumPhaseSim.threshold_quorum_phase_simulation_q_stream_1_3_1
