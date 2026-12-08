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

/-!
# Kernel Axiom Audit (`seL4` Verification Bar)

Enforces via `#guard_msgs` during `lake build` that every main theorem across
`Riesel61`, `TracedMatrixHss`, `CarryRoundingAndFolding`, `CryptanalysisFalsifiers`,
and `DeepSoundness` depends exclusively on standard Lean kernel axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero unproved placeholders, zero `Lean.ofReduceBool`,
and zero custom `axiom` declarations.
-/

-- 1. Riesel61: 122-bit multiplier-free reducer, roots of unity, quintic dichotomy, and B61Ext5
/-- info: 'Hfhss.mul_lt_p61_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.mul_lt_p61_sq

/-- info: 'Hfhss.mul_lt_two_pow_122' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.mul_lt_two_pow_122

/-- info: 'Hfhss.wire_concat_eq_arith_suffix_sums' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.wire_concat_eq_arith_suffix_sums

/-- info: 'Hfhss.telescoping_suffix_sum_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.telescoping_suffix_sum_identity

/-- info: 'Hfhss.reduceP61_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.reduceP61_spec

/-- info: 'Hfhss.reduceP61_eq_mod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.reduceP61_eq_mod

/-- info: 'Hfhss.reduceP61_eq_3way_of_lt_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.reduceP61_eq_3way_of_lt_sq

/-- info: 'Hfhss.i_p61_sq_add_one_mod' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.i_p61_sq_add_one_mod

/-- info: 'Hfhss.eta127_root_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.eta127_root_spec

/-- info: 'Hfhss.eta127_primitive_order_127' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.eta127_primitive_order_127

/-- info: 'Hfhss.nat_pow5_sub_self_mod5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.nat_pow5_sub_self_mod5

/-- info: 'Hfhss.mod5_eq_one_iff_pow5_mod5_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.mod5_eq_one_iff_pow5_mod5_eq_one

/-- info: 'Hfhss.p61_sub_one_coprime_5' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.p61_sub_one_coprime_5

/-- info: 'Hfhss.p61_pow5_sub_one_coprime_5' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.p61_pow5_sub_one_coprime_5

/-- info: 'Hfhss.d_inv5_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.d_inv5_spec

/-- info: 'Hfhss.reduceB61Ext5Deg8_eq_polyRem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.reduceB61Ext5Deg8_eq_polyRem

/-- info: 'Hfhss.reduceB61Ext5Deg8_euclid_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.reduceB61Ext5Deg8_euclid_identity

-- 2. TracedMatrixHss: Bivariate Gentry-Lee trace, traced-axis HSS, and reversed-column M1
/-- info: 'Hfhss.traceMul_eq_matmul_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.traceMul_eq_matmul_transpose

/-- info: 'Hfhss.negacyclic_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.negacyclic_adjoint

/-- info: 'Hfhss.traced_axis_hss_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.traced_axis_hss_commutes

/-- info: 'Hfhss.first_axis_hss_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.first_axis_hss_counterexample

/-- info: 'Hfhss.reversed_col_dual_readout' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.reversed_col_dual_readout

/-- info: 'Hfhss.reversed_col_rank1_update' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.reversed_col_rank1_update

-- 3. CarryRoundingAndFolding: Damgard carry, Hole B, Ozaki CRT, Phi81, and adjoint GDN
/-- info: 'Hfhss.damgard_divisible_modulus_carry_rounding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.damgard_divisible_modulus_carry_rounding

/-- info: 'Hfhss.hole_b_u64_wrap_counterexample' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.hole_b_u64_wrap_counterexample

/-- info: 'Hfhss.exact_euclid_quot_rem_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.exact_euclid_quot_rem_unique

/-- info: 'Hfhss.symphony_approx_slack_forgery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.symphony_approx_slack_forgery

/-- info: 'Hfhss.crt_unique_of_pairwise_coprime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.crt_unique_of_pairwise_coprime

/-- info: 'Hfhss.ozaki_crt8_and_crt17_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ozaki_crt8_and_crt17_injective

/-- info: 'Hfhss.mulPhi81_monomial_reduction_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.mulPhi81_monomial_reduction_sound

/-- info: 'Hfhss.phi81_monomial_constant_term_lookup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.phi81_monomial_constant_term_lookup

/-- info: 'Hfhss.adjoint_projected_gdn_step_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.adjoint_projected_gdn_step_identity

/-- info: 'Hfhss.adjoint_projected_gdn_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.adjoint_projected_gdn_identity

/-- info: 'Hfhss.matInner_outerProd_eq_vecDot_matVec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.matInner_outerProd_eq_vecDot_matVec

/-- info: 'Hfhss.adjoint_rank1_probe_matvec_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.adjoint_rank1_probe_matvec_step

-- 4. CryptanalysisFalsifiers: Mechanized cryptanalytic attacks & literature refutations
/-- info: 'Hfhss.gl8_defining_relations' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.gl8_defining_relations

/-- info: 'Hfhss.gl8_pow2_cyclotomic_four_public_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.gl8_pow2_cyclotomic_four_public_roots

/-- info: 'Hfhss.gl_pow2_phi_rlwe_projection' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.gl_pow2_phi_rlwe_projection

/-- info: 'Hfhss.okdm_2026_485_sign_erratum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.okdm_2026_485_sign_erratum

/-- info: 'Hfhss.zero_error_halfspace_leakage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.zero_error_halfspace_leakage

/-- info: 'Hfhss.wu2025_char2_bug_and_teichmuller_fix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.wu2025_char2_bug_and_teichmuller_fix

/-- info: 'Hfhss.f076_ultraflat_ntru_autocorrelation_leak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.f076_ultraflat_ntru_autocorrelation_leak

-- 5. DarkPouw: Skinny denoising, prime Ozaki CRT, tile bijection, stacked cheater, economic dominance & Freivalds
/-- info: 'Hfhss.DarkPouw.skinny_denoise_ring' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.skinny_denoise_ring

/-- info: 'Hfhss.DarkPouw.skinny_denoise_exact' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.skinny_denoise_exact

/-- info: 'Hfhss.DarkPouw.prime_ozaki18_crt_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.prime_ozaki18_crt_injective

/-- info: 'Hfhss.DarkPouw.prime8_covers_q40_int8_k5120' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.prime8_covers_q40_int8_k5120

/-- info: 'Hfhss.DarkPouw.rejects_prime6_fails_q40_int8_k5120' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.rejects_prime6_fails_q40_int8_k5120

/-- info: 'Hfhss.DarkPouw.rejects_pvw2_overflows_int8_k5120' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.rejects_pvw2_overflows_int8_k5120

/-- info: 'Hfhss.DarkPouw.tier1_6plane_rns_zero_worstcase_failure_k4096' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.tier1_6plane_rns_zero_worstcase_failure_k4096

/-- info: 'Hfhss.DarkPouw.rejects_prime_ozaki17_insufficient' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.rejects_prime_ozaki17_insufficient

/-- info: 'Hfhss.DarkPouw.marginal_tile_uniform_bijection' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.marginal_tile_uniform_bijection

/-- info: 'Hfhss.DarkPouw.marginal_tile_uniform_bijection_mat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.marginal_tile_uniform_bijection_mat

/-- info: 'Hfhss.DarkPouw.rejects_identity_units_collapse' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.rejects_identity_units_collapse

/-- info: 'Hfhss.DarkPouw.rejects_selfcancel_aligned_seed_independent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.rejects_selfcancel_aligned_seed_independent

/-- info: 'Hfhss.DarkPouw.rejects_z256_tile_not_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.rejects_z256_tile_not_injective

/-- info: 'Hfhss.DarkPouw.rejects_composite256_lsb_bias' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.rejects_composite256_lsb_bias

/-- info: 'Hfhss.DarkPouw.stacked_cheater_strictly_beats_naive_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.stacked_cheater_strictly_beats_naive_zero

/-- info: 'Hfhss.DarkPouw.overhead_amgm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.overhead_amgm

/-- info: 'Hfhss.DarkPouw.honest_dominates_iff_fee_exceeds_overhead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.honest_dominates_iff_fee_exceeds_overhead

/-- info: 'Hfhss.DarkPouw.public_freivalds_sound_ratProb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.public_freivalds_sound_ratProb

/-- info: 'Hfhss.DarkPouw.public_freivalds_k18_error_lt_2pow_neg128' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.public_freivalds_k18_error_lt_2pow_neg128

/-- info: 'Hfhss.DarkPouw.rejects_freivalds_z256_half_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.rejects_freivalds_z256_half_error

/-- info: 'Hfhss.DarkPouw.rejects_reaction_bit_distinguishes_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.rejects_reaction_bit_distinguishes_keys

/-- info: 'Hfhss.DarkPouw.native_rns_int4_5planes_and_int8_7planes' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.native_rns_int4_5planes_and_int8_7planes

/-- info: 'Hfhss.DarkPouw.kernel_trick_threshold_r64' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.kernel_trick_threshold_r64

-- 6. DeepSoundness: Y⁻¹ conjugation, C127 period trace, CKS26, RatProb adjoint soundness, Riesel series reducer
/-- info: 'Hfhss.monoY_mul_conjY_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.monoY_mul_conjY_eq_one

/-- info: 'Hfhss.Y_mul_neg_Y_pow_pred_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.Y_mul_neg_Y_pow_pred_eq_one

/-- info: 'Hfhss.negMulY_conj_const_eq_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.negMulY_conj_const_eq_dot

/-- info: 'Hfhss.negMulY_unconj_const_eq_rev_conv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.negMulY_unconj_const_eq_rev_conv

/-- info: 'Hfhss.rejects_unconjugated_negacyclic_rev_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.rejects_unconjugated_negacyclic_rev_conv

/-- info: 'Hfhss.c127_coset_trace_matches_pair_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.c127_coset_trace_matches_pair_formula

/-- info: 'Hfhss.c127Y_conj_trace_eq_sum_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.c127Y_conj_trace_eq_sum_pair

/-- info: 'Hfhss.c127_head_selector_extracts_exact_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.c127_head_selector_extracts_exact_dot

/-- info: 'Hfhss.FinFieldSpec.pow_card_sub_one_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.FinFieldSpec.pow_card_sub_one_eq_one

/-- info: 'Hfhss.FinFieldSpec.poly_roots_count_le_deg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.FinFieldSpec.poly_roots_count_le_deg

/-- info: 'Hfhss.p61_is_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.p61_is_prime

/-- info: 'Hfhss.three_qnr_mod_p61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.three_qnr_mod_p61

/-- info: 'Hfhss.fp61Sq_card_gt_2_pow_121' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.fp61Sq_card_gt_2_pow_121

/-- info: 'Hfhss.fp61Ext5_rabin_bezout_certs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.fp61Ext5_rabin_bezout_certs

/-- info: 'Hfhss.dotE_zero_count_le_pow_pred' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.dotE_zero_count_le_pow_pred

/-- info: 'Hfhss.adjoint_epoch_soundness_random_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.adjoint_epoch_soundness_random_vec

/-- info: 'Hfhss.adjoint_epoch_soundness_vandermonde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.adjoint_epoch_soundness_vandermonde

/-- info: 'Hfhss.vandermonde_vs_random_vec_strict_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.vandermonde_vs_random_vec_strict_gap

/-- info: 'Hfhss.rejects_leaked_r_rank1_forgery_prob_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.rejects_leaked_r_rank1_forgery_prob_one

/-- info: 'Hfhss.fp61Sq_epoch_soundness_lt_2_pow_neg121' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.fp61Sq_epoch_soundness_lt_2_pow_neg121

/-- info: 'Hfhss.p61_pow5_gt_2_pow_304' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.p61_pow5_gt_2_pow_304

/-- info: 'Hfhss.riesel_series_exact_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.riesel_series_exact_domain

/-- info: 'Hfhss.rejects_riesel_series_exact_boundary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.rejects_riesel_series_exact_boundary

/-- info: 'Hfhss.rejects_p61_wire_reducer_122bit_truncation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Hfhss.rejects_p61_wire_reducer_122bit_truncation

/-- info: 'Hfhss.reduce_p61_u128_and_lazy_guard_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.reduce_p61_u128_and_lazy_guard_bounds

/-- info: 'Hfhss.ovf127_prefold_sound_and_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ovf127_prefold_sound_and_no_wrap

/-- info: 'Hfhss.epoch_replay_binds_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.epoch_replay_binds_claim

/-- info: 'Hfhss.sumcheck_complete' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Hfhss.sumcheck_complete

/-- info: 'Hfhss.sumcheck_quadratic_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.sumcheck_quadratic_sound

/-- info: 'Hfhss.fp61Sq_sumcheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.fp61Sq_sumcheck_sound

-- C127OutputSwitch: q_0 -> q_out switch algebra and the exact worst-case output chain
/-- info: 'Hfhss.C127OutputSwitch.switch_decrypts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.C127OutputSwitch.switch_decrypts

/-- info: 'Hfhss.C127OutputSwitch.delta_divisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.C127OutputSwitch.delta_divisible

/-- info: 'Hfhss.C127OutputSwitch.c127_out_fits_q_out' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.C127OutputSwitch.c127_out_fits_q_out

/-- info: 'Hfhss.C127OutputSwitch.q_out_is_38_bits_and_ntt_friendly' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.C127OutputSwitch.q_out_is_38_bits_and_ntt_friendly

/-- info: 'Hfhss.C127OutputSwitch.rejects_c127_out_smaller_prime_fails' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.C127OutputSwitch.rejects_c127_out_smaller_prime_fails

/-- info: 'Hfhss.C127OutputSwitch.rejects_c127_unswitched_noise_exceeds_q_out' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.C127OutputSwitch.rejects_c127_unswitched_noise_exceeds_q_out

-- ThreeCustodianNoise: worst-case correctness of the 3-custodian joint rounding, and its controls
/-- info: 'Hfhss.ThreeCustodianNoise.unwrap_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ThreeCustodianNoise.unwrap_exact

/-- info: 'Hfhss.ThreeCustodianNoise.lowstep_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ThreeCustodianNoise.lowstep_exact

/-- info: 'Hfhss.ThreeCustodianNoise.rejects_lowstep_top_bit_set' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ThreeCustodianNoise.rejects_lowstep_top_bit_set

/-- info: 'Hfhss.ThreeCustodianNoise.joint_round_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ThreeCustodianNoise.joint_round_exact

/-- info: 'Hfhss.ThreeCustodianNoise.noiseSum_natAbs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ThreeCustodianNoise.noiseSum_natAbs_le

/-- info: 'Hfhss.ThreeCustodianNoise.worstcase_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ThreeCustodianNoise.worstcase_correct

/-- info: 'Hfhss.ThreeCustodianNoise.pt6_3c_worstcase_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ThreeCustodianNoise.pt6_3c_worstcase_correct

/-- info: 'Hfhss.ThreeCustodianNoise.rejects_pt6_3c_side_condition_k689' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ThreeCustodianNoise.rejects_pt6_3c_side_condition_k689

/-- info: 'Hfhss.ThreeCustodianNoise.rejects_pt6_3c_side_condition_qwen35' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ThreeCustodianNoise.rejects_pt6_3c_side_condition_qwen35

/-- info: 'Hfhss.ThreeCustodianNoise.rejects_pt6_3c_k689_counterexample' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Hfhss.ThreeCustodianNoise.rejects_pt6_3c_k689_counterexample

/-- info: 'Hfhss.ThreeCustodianNoise.pt6_3c_worstcase_delta21' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ThreeCustodianNoise.pt6_3c_worstcase_delta21

/-- info: 'Hfhss.ThreeCustodianNoise.pt6_3c_worstcase_delta23' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ThreeCustodianNoise.pt6_3c_worstcase_delta23

/-- info: 'Hfhss.ThreeCustodianNoise.rejects_raised_delta_tight' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ThreeCustodianNoise.rejects_raised_delta_tight

-- ActiveFhe: fingerprint check, flooding
/-- info: 'Hfhss.ActiveFhe.fingerprint_residual_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.fingerprint_residual_indep

/-- info: 'Hfhss.ActiveFhe.fingerprint_residual_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.fingerprint_residual_same

/-- info: 'Hfhss.ActiveFhe.fingerprint_forgery_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.fingerprint_forgery_le_one

/-- info: 'Hfhss.ActiveFhe.fingerprint_tau_forgery' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.fingerprint_tau_forgery

/-- info: 'Hfhss.ActiveFhe.fingerprint_tau_forgery_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.fingerprint_tau_forgery_count

/-- info: 'Hfhss.ActiveFhe.fingerprint_tau17_forgery_f229' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.fingerprint_tau17_forgery_f229

/-- info: 'Hfhss.ActiveFhe.rejects_fingerprint_known_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.rejects_fingerprint_known_key

/-- info: 'Hfhss.ActiveFhe.rejects_fingerprint_known_key_f229' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.rejects_fingerprint_known_key_f229

/-- info: 'Hfhss.ActiveFhe.rejects_fingerprint_discriminates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.rejects_fingerprint_discriminates

/-- info: 'Hfhss.ActiveFhe.crt5_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.crt5_nonzero

/-- info: 'Hfhss.ActiveFhe.fingerprint_forgery_mod_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.fingerprint_forgery_mod_prime

/-- info: 'Hfhss.ActiveFhe.fingerprint_forgery_zq5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.fingerprint_forgery_zq5

/-- info: 'Hfhss.ActiveFhe.finCount_tuple_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.finCount_tuple_le

/-- info: 'Hfhss.ActiveFhe.fingerprint_tau_forgery_zq5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.fingerprint_tau_forgery_zq5

/-- info: 'Hfhss.ActiveFhe.zq5_tau17_fraction' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.zq5_tau17_fraction

/-- info: 'Hfhss.ActiveFhe.fingerprint_tau17_forgery_zq5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.fingerprint_tau17_forgery_zq5

/-- info: 'Hfhss.ActiveFhe.rejects_fingerprint_zq5_multiple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.rejects_fingerprint_zq5_multiple

/-- info: 'Hfhss.ActiveFhe.q5_factorisation' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.q5_factorisation

/-- info: 'Hfhss.ActiveFhe.tau17_exceeds_2_pow_128' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.tau17_exceeds_2_pow_128

/-- info: 'Hfhss.ActiveFhe.flood_round_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.flood_round_correct

/-- info: 'Hfhss.ActiveFhe.rejects_flood_out_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.rejects_flood_out_of_bound

/-- info: 'Hfhss.ActiveFhe.postcheck_depends_on_noise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.postcheck_depends_on_noise

-- ValidationLiftAndRounding: the validation/ share lift and readout rounding, exact windows and controls
/-- info: 'Hfhss.ValidationLiftAndRounding.lift_carry_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ValidationLiftAndRounding.lift_carry_exact

/-- info: 'Hfhss.ValidationLiftAndRounding.lift_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ValidationLiftAndRounding.lift_exact

/-- info: 'Hfhss.ValidationLiftAndRounding.lift_wrong_one_past_window_top' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ValidationLiftAndRounding.lift_wrong_one_past_window_top

/-- info: 'Hfhss.ValidationLiftAndRounding.lift_wrong_one_past_window_bottom' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ValidationLiftAndRounding.lift_wrong_one_past_window_bottom

/-- info: 'Hfhss.ValidationLiftAndRounding.readout_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ValidationLiftAndRounding.readout_exact

/-- info: 'Hfhss.ValidationLiftAndRounding.readout_worstcase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ValidationLiftAndRounding.readout_worstcase

/-- info: 'Hfhss.ValidationLiftAndRounding.readout_d128' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ValidationLiftAndRounding.readout_d128

/-- info: 'Hfhss.ValidationLiftAndRounding.readout_d256' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ValidationLiftAndRounding.readout_d256

/-- info: 'Hfhss.ValidationLiftAndRounding.readout_wrong_for_row_of_2pow17_plus_1_at_d256' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Hfhss.ValidationLiftAndRounding.readout_wrong_for_row_of_2pow17_plus_1_at_d256

/-- info: 'Hfhss.ValidationLiftAndRounding.lift_open16_onto' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ValidationLiftAndRounding.lift_open16_onto

/-- info: 'Hfhss.ValidationLiftAndRounding.lift_open16_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ValidationLiftAndRounding.lift_open16_inj

/-- info: 'Hfhss.ValidationLiftAndRounding.lift_open27_bij' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ValidationLiftAndRounding.lift_open27_bij

/-- info: 'Hfhss.ValidationLiftAndRounding.lift_opening_without_pad_top_bit_tells_secrets_apart' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ValidationLiftAndRounding.lift_opening_without_pad_top_bit_tells_secrets_apart

-- SettlementSoundness: M61 primality (Lucas) and the two-prime integer settlement bound

/-- info: 'Hfhss.DarkPouw.Settlement.m61_is_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.Settlement.m61_is_prime

/-- info: 'Hfhss.DarkPouw.Settlement.lucas_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.Settlement.lucas_prime

/-- info: 'Hfhss.DarkPouw.Settlement.leg_count_mul_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.Settlement.leg_count_mul_le

/-- info: 'Hfhss.DarkPouw.Settlement.settle_integer_gemm_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.Settlement.settle_integer_gemm_sound

/-- info: 'Hfhss.DarkPouw.Settlement.settle_integer_gemm_error_lt_2pow_neg182' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.Settlement.settle_integer_gemm_error_lt_2pow_neg182

/-- info: 'Hfhss.DarkPouw.Settlement.rejects_one_prime_leg_accepts_every_probe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.Settlement.rejects_one_prime_leg_accepts_every_probe

/-- info: 'Hfhss.DarkPouw.Settlement.rejects_range_check_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.Settlement.rejects_range_check_needed

-- ScalarOneHot: the scalar DPF spline gates' one-hot check over its challenge pair

/-- info: 'Hfhss.FinFieldSpec.scalar_one_hot_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.FinFieldSpec.scalar_one_hot_sound

/-- info: 'Hfhss.FinFieldSpec.scalar_one_hot_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.FinFieldSpec.scalar_one_hot_complete

/-- info: 'Hfhss.VectorSpline.scalar_one_hot_sound_fp61_k4096' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VectorSpline.scalar_one_hot_sound_fp61_k4096

/-- info: 'Hfhss.VectorSpline.rejects_scalar_residual_blend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VectorSpline.rejects_scalar_residual_blend

-- CompactMlweDistributions: the sampled key and noise variances the lattice estimator is fed

/-- info: 'Hfhss.CompactMlweDistributions.noise_pmf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.CompactMlweDistributions.noise_pmf

/-- info: 'Hfhss.CompactMlweDistributions.secret_pmf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.CompactMlweDistributions.secret_pmf

/-- info: 'Hfhss.CompactMlweDistributions.joint_noise_variance' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.CompactMlweDistributions.joint_noise_variance

/-- info: 'Hfhss.CompactMlweDistributions.joint_secret_variance' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.CompactMlweDistributions.joint_secret_variance

/-- info: 'Hfhss.CompactMlweDistributions.one_corrupt_noise_variance' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.CompactMlweDistributions.one_corrupt_noise_variance

/-- info: 'Hfhss.CompactMlweDistributions.one_corrupt_secret_variance' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.CompactMlweDistributions.one_corrupt_secret_variance

/-- info: 'Hfhss.CompactMlweDistributions.rejects_next_mod2_noise_variance' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.CompactMlweDistributions.rejects_next_mod2_noise_variance

-- ActiveFhe: pair-known authentication, phase wrap decoding, message component check, smudging
/-- info: 'Hfhss.ActiveFhe.known_auth_mac_sum' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.known_auth_mac_sum

/-- info: 'Hfhss.ActiveFhe.known_auth_honest_accepts' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.known_auth_honest_accepts

/-- info: 'Hfhss.ActiveFhe.known_auth_forgery_residual' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.known_auth_forgery_residual

/-- info: 'Hfhss.ActiveFhe.known_auth_forgery_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.known_auth_forgery_le_one

/-- info: 'Hfhss.ActiveFhe.known_auth_mac_only_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.known_auth_mac_only_rejected

/-- info: 'Hfhss.ActiveFhe.known_auth_forgery_fp61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.known_auth_forgery_fp61

/-- info: 'Hfhss.ActiveFhe.known_auth_mac_only_rejected_fp61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.known_auth_mac_only_rejected_fp61

/-- info: 'Hfhss.ActiveFhe.rejects_known_auth_discriminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.rejects_known_auth_discriminates

/-- info: 'Hfhss.ActiveFhe.phase_wrap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.phase_wrap

/-- info: 'Hfhss.ActiveFhe.wrap_decode_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.wrap_decode_window

/-- info: 'Hfhss.ActiveFhe.wrap_decode_window_covers_plan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.wrap_decode_window_covers_plan

/-- info: 'Hfhss.ActiveFhe.rejects_wrap_decode_without_gap' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.rejects_wrap_decode_without_gap

/-- info: 'Hfhss.ActiveFhe.msg_component_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.msg_component_check

/-- info: 'Hfhss.ActiveFhe.msg_components_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.msg_components_sum

/-- info: 'Hfhss.ActiveFhe.rejects_msg_check_without_range' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.rejects_msg_check_without_range

/-- info: 'Hfhss.ActiveFhe.shift_tv_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.shift_tv_lower

/-- info: 'Hfhss.ActiveFhe.shift_tv_lower_ceil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.shift_tv_lower_ceil

/-- info: 'Hfhss.ActiveFhe.smudging_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.smudging_infeasible

/-- info: 'Hfhss.ActiveFhe.uniform_shift_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.uniform_shift_count

-- Review follow-ups: general two-prime settlement, the Q5 lift instance, the nu-term counterexample

/-- info: 'Hfhss.DarkPouw.Settlement.two_prime_settlement_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.Settlement.two_prime_settlement_sound

/-- info: 'Hfhss.DarkPouw.Settlement.settle_q5_lift_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.Settlement.settle_q5_lift_sound

/-- info: 'Hfhss.VectorSpline.rejects_zero_vector_needs_nu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VectorSpline.rejects_zero_vector_needs_nu

-- review fixes: padded qwen35 counterexamples
/-- info: 'Hfhss.ThreeCustodianNoise.noiseSum_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ThreeCustodianNoise.noiseSum_append

/-- info: 'Hfhss.ThreeCustodianNoise.rejects_pt6_3c_qwen35_counterexamples' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ThreeCustodianNoise.rejects_pt6_3c_qwen35_counterexamples

-- WeightRandomizer: PTQ1_0-native matrix-rank admissibility & counting bijection

/-- info: 'Hfhss.DarkPouw.WeightRandomizer.countP_comp_bijection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.WeightRandomizer.countP_comp_bijection

/-- info: 'Hfhss.DarkPouw.WeightRandomizer.pigeonhole_12_offdiag_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.WeightRandomizer.pigeonhole_12_offdiag_perm

/--
info: 'Hfhss.DarkPouw.WeightRandomizer.perm_total_offdiag_nnz_le_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hfhss.DarkPouw.WeightRandomizer.perm_total_offdiag_nnz_le_128

/--
info: 'Hfhss.DarkPouw.WeightRandomizer.perm_offdiag_block_hasRankLe_10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hfhss.DarkPouw.WeightRandomizer.perm_offdiag_block_hasRankLe_10

/-- info: 'Hfhss.DarkPouw.WeightRandomizer.rejects_diag_plus_rank1_offdiag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.WeightRandomizer.rejects_diag_plus_rank1_offdiag

/-- info: 'Hfhss.DarkPouw.WeightRandomizer.diag_plus_rank1_offdiag_hasRankLe_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.WeightRandomizer.diag_plus_rank1_offdiag_hasRankLe_one

/-- info: 'Hfhss.DarkPouw.WeightRandomizer.rejects_kronecker_unfolding_rank_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.WeightRandomizer.rejects_kronecker_unfolding_rank_one

/-- info: 'Hfhss.DarkPouw.WeightRandomizer.kronecker_unfolding_hasRankLe_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.WeightRandomizer.kronecker_unfolding_hasRankLe_one

/--
info: 'Hfhss.DarkPouw.WeightRandomizer.disjoint_halves_13_edits_rank_le_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hfhss.DarkPouw.WeightRandomizer.disjoint_halves_13_edits_rank_le_seven


-- PcgSacrifice: the post-commitment sacrifice of PCG products (pcgcorr.rs)
/-- info: 'Hfhss.PcgSacrifice.sacResidual_errors' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.PcgSacrifice.sacResidual_errors

/-- info: 'Hfhss.PcgSacrifice.sacrifice_coin_accepts_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.PcgSacrifice.sacrifice_coin_accepts_le_one

/-- info: 'Hfhss.PcgSacrifice.sacrifice_value_only_error_residual_nonzero' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.PcgSacrifice.sacrifice_value_only_error_residual_nonzero

/-- info: 'Hfhss.PcgSacrifice.sacrifice_accepts_error_chosen_after_coin' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.PcgSacrifice.sacrifice_accepts_error_chosen_after_coin

/-- info: 'Hfhss.PcgSacrifice.sacResidual_errors_linear' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.PcgSacrifice.sacResidual_errors_linear

/-- info: 'Hfhss.PcgSacrifice.weighted_residual_zero_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.PcgSacrifice.weighted_residual_zero_le

/-- info: 'Hfhss.PcgSacrifice.sacrifice_mac_test_accepts_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.PcgSacrifice.sacrifice_mac_test_accepts_le

-- RnsBconvBytes: offset centred lift, byte recomposition and diagonals, u32 and Montgomery bounds of bconv_i8
/-- info: 'Hfhss.RnsBconvBytes.offset_recovers_centred' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsBconvBytes.offset_recovers_centred

/-- info: 'Hfhss.RnsBconvBytes.seven_bytes_recompose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsBconvBytes.seven_bytes_recompose

/-- info: 'Hfhss.RnsBconvBytes.byte_diagonals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsBconvBytes.byte_diagonals

/-- info: 'Hfhss.RnsBconvBytes.diagonal_fits_u32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsBconvBytes.diagonal_fits_u32

/-- info: 'Hfhss.RnsBconvBytes.diagonal_bound_is_tight' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.RnsBconvBytes.diagonal_bound_is_tight

/-- info: 'Hfhss.RnsBconvBytes.offset_sum_fits_one_reduction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsBconvBytes.offset_sum_fits_one_reduction

/-- info: 'Hfhss.PcgSacrifice.sacrifice_mac_test_accepts_le_entrywise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.PcgSacrifice.sacrifice_mac_test_accepts_le_entrywise

/-- info: 'Hfhss.PcgSacrifice.sacrifice_mac_accepts_error_chosen_after_coin' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.PcgSacrifice.sacrifice_mac_accepts_error_chosen_after_coin

/-- info: 'Hfhss.RnsBconvBytes.byte_diagonals_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsBconvBytes.byte_diagonals_nat

/-- info: 'Hfhss.RnsBconvBytes.word_product_diagonals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsBconvBytes.word_product_diagonals

-- RnsTruncation: wrap-free pair-seeded truncation over p61 * m61
/-- info: 'Hfhss.RnsTruncation.trunc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsTruncation.trunc_sound

/-- info: 'Hfhss.RnsTruncation.opening_determines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsTruncation.opening_determines

/-- info: 'Hfhss.RnsTruncation.opening_stat_dist_deployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsTruncation.opening_stat_dist_deployed

/-- info: 'Hfhss.RnsTruncation.range_rns_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsTruncation.range_rns_sound

-- RnsSpline: pair-seeded two-plane spline (exact carry, point check, view statistical distance)
/-- info: 'Hfhss.RnsSpline.eval_point_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsSpline.eval_point_window

/-- info: 'Hfhss.RnsSpline.one_tick_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsSpline.one_tick_exact

/-- info: 'Hfhss.RnsSpline.hat_from_opening' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsSpline.hat_from_opening

/-- info: 'Hfhss.RnsSpline.carry_planes_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsSpline.carry_planes_agree

/-- info: 'Hfhss.RnsSpline.point_check_hint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsSpline.point_check_hint

/-- info: 'Hfhss.RnsSpline.point_check_cubic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsSpline.point_check_cubic

/-- info: 'Hfhss.RnsSpline.evaluator_view_deployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsSpline.evaluator_view_deployed

/-- info: 'Hfhss.RnsSpline.dealer_view_l1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsSpline.dealer_view_l1

/-- info: 'Hfhss.RnsSpline.batch_coin_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsSpline.batch_coin_count

/-- info: 'Hfhss.RnsSpline.batch_coin_deployed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsSpline.batch_coin_deployed

/-- info: 'Hfhss.RnsSpline.batch_square_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsSpline.batch_square_identity

/-- info: 'Hfhss.RnsSpline.batch_dealer_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsSpline.batch_dealer_shift

-- RnsCompare: sarvam's exact comparison with trunc_rns's two-unit error
/-- info: 'Hfhss.RnsCompare.greater_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsCompare.greater_exact

/-- info: 'Hfhss.RnsCompare.greater_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsCompare.greater_sound

/-- info: 'Hfhss.RnsCompare.old_middle_bound_fails' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.RnsCompare.old_middle_bound_fails

/-- info: 'Hfhss.RnsCompare.greater_wrong_with_upward_shift' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.RnsCompare.greater_wrong_with_upward_shift

/-- info: 'Hfhss.RnsCompare.greater_wrong_with_two_tick_shift' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.RnsCompare.greater_wrong_with_two_tick_shift

-- RnsAttention: the softmax normalization of the two-plane attention mixer
/-- info: 'Hfhss.RnsAttention.softmax_weight_l1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.RnsAttention.softmax_weight_l1

/-- info: 'Hfhss.RnsAttention.weight_l1_needs_the_reciprocal_bound' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.RnsAttention.weight_l1_needs_the_reciprocal_bound

-- C127CoeffGemm: plaintext-weight matmul as a GEMM over ciphertext coefficients, and gemm_pt.comp arithmetic
/-- info: 'Hfhss.C127CoeffGemm.gemm_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.C127CoeffGemm.gemm_relation

/-- info: 'Hfhss.C127CoeffGemm.gemm_decrypts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.C127CoeffGemm.gemm_decrypts

/-- info: 'Hfhss.C127CoeffGemm.slots_of_gemm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.C127CoeffGemm.slots_of_gemm

/-- info: 'Hfhss.C127CoeffGemm.channel_layout_matmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.C127CoeffGemm.channel_layout_matmul

/-- info: 'Hfhss.C127CoeffGemm.residues_determine_mod_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.C127CoeffGemm.residues_determine_mod_Q

/-- info: 'Hfhss.C127CoeffGemm.q0_q1_bezout' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.C127CoeffGemm.q0_q1_bezout

/-- info: 'Hfhss.C127CoeffGemm.montgomery_words_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.C127CoeffGemm.montgomery_words_commute

/-- info: 'Hfhss.C127CoeffGemm.offset_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.C127CoeffGemm.offset_weights

/-- info: 'Hfhss.C127CoeffGemm.offset_byte_diagonals' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.C127CoeffGemm.offset_byte_diagonals

/-- info: 'Hfhss.C127CoeffGemm.diagonal_fits_u32_until_fold' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.C127CoeffGemm.diagonal_fits_u32_until_fold

/-- info: 'Hfhss.C127CoeffGemm.fold_bound_is_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.C127CoeffGemm.fold_bound_is_tight

/-- info: 'Hfhss.C127CoeffGemm.fold_fits_one_reduction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.C127CoeffGemm.fold_fits_one_reduction

/-- info: 'Hfhss.C127CoeffGemm.montgomery_restore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.C127CoeffGemm.montgomery_restore

-- ActiveFhe: shiftMass support fix, counterexamples, and unconditional smudging TVD bounds
/-- info: 'Hfhss.ActiveFhe.shiftMass_eq_l1_half_of_supported' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.shiftMass_eq_l1_half_of_supported

/-- info: 'Hfhss.ActiveFhe.out_of_window_weight_breaks_naive_shiftMass' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.out_of_window_weight_breaks_naive_shiftMass

/-- info: 'Hfhss.ActiveFhe.wide_uniform_tvd_violates_unbounded_hhide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.wide_uniform_tvd_violates_unbounded_hhide

/-- info: 'Hfhss.ActiveFhe.uniform_smudging_tvd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.uniform_smudging_tvd_le

/-- info: 'Hfhss.ActiveFhe.deployed_rns_trunc_smudging_vb48' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.deployed_rns_trunc_smudging_vb48

/-- info: 'Hfhss.ActiveFhe.smudging_infeasible_tvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ActiveFhe.smudging_infeasible_tvd

-- ReceiverRerandomisation: general R-bilinear matrix & TM-HSS traceMul receiver re-randomisation
/-- info: 'Hfhss.ReceiverRerandomisation.rerand_product' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ReceiverRerandomisation.rerand_product

/-- info: 'Hfhss.ReceiverRerandomisation.rerand_mac' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Hfhss.ReceiverRerandomisation.rerand_mac

/-- info: 'Hfhss.ReceiverRerandomisation.rerand_sacrifice_residual' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ReceiverRerandomisation.rerand_sacrifice_residual

/-- info: 'Hfhss.ReceiverRerandomisation.rerand_shift_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ReceiverRerandomisation.rerand_shift_uniform

/-- info: 'Hfhss.ReceiverRerandomisation.matMulTransposeBilinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ReceiverRerandomisation.matMulTransposeBilinear

/-- info: 'Hfhss.ReceiverRerandomisation.lowerTriBilinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ReceiverRerandomisation.lowerTriBilinear

/-- info: 'Hfhss.ReceiverRerandomisation.traceMulBilinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ReceiverRerandomisation.traceMulBilinear

/-- info: 'Hfhss.ReceiverRerandomisation.rerand_zq_matmul_transpose_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ReceiverRerandomisation.rerand_zq_matmul_transpose_product

/-- info: 'Hfhss.ReceiverRerandomisation.rerand_traceMul_commutes_secret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ReceiverRerandomisation.rerand_traceMul_commutes_secret

/-- info: 'Hfhss.ReceiverRerandomisation.missing_cross_constant_breaks_matmul_transpose_rerand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ReceiverRerandomisation.missing_cross_constant_breaks_matmul_transpose_rerand

-- BernsteinAndEveryday80: Standard128 vs Everyday80 rows, p61 threshold, CRT hints, pack_i16
/-- info: 'Hfhss.BernsteinAndEveryday80.all_standard128_rows_valid' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.BernsteinAndEveryday80.all_standard128_rows_valid

/-- info: 'Hfhss.BernsteinAndEveryday80.all_everyday80_single_prime_rows_valid' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.BernsteinAndEveryday80.all_everyday80_single_prime_rows_valid

/-- info: 'Hfhss.BernsteinAndEveryday80.all_everyday80_dual_fallback_rows_valid' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.BernsteinAndEveryday80.all_everyday80_dual_fallback_rows_valid

/-- info: 'Hfhss.BernsteinAndEveryday80.deployed_row_joint_round_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.BernsteinAndEveryday80.deployed_row_joint_round_exact

/-- info: 'Hfhss.BernsteinAndEveryday80.single_prime_p61_settlement_sound_when_twice_bound_lt_p61' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.BernsteinAndEveryday80.single_prime_p61_settlement_sound_when_twice_bound_lt_p61

/-- info: 'Hfhss.BernsteinAndEveryday80.everyday80_single_prime_row_lt_2pow_neg121' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.BernsteinAndEveryday80.everyday80_single_prime_row_lt_2pow_neg121

/-- info: 'Hfhss.BernsteinAndEveryday80.dual_prime_two_probe_settlement_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.BernsteinAndEveryday80.dual_prime_two_probe_settlement_sound

/-- info: 'Hfhss.BernsteinAndEveryday80.standard128_row_settlement_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.BernsteinAndEveryday80.standard128_row_settlement_sound

/-- info: 'Hfhss.BernsteinAndEveryday80.overflows_single_prime_p61_at_q6_k17408_l127' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.BernsteinAndEveryday80.overflows_single_prime_p61_at_q6_k17408_l127

/-- info: 'Hfhss.BernsteinAndEveryday80.aligned_activation_exceeds_bernstein_mbias_at_q4_k17408' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.BernsteinAndEveryday80.aligned_activation_exceeds_bernstein_mbias_at_q4_k17408

/-- info: 'Hfhss.BernsteinAndEveryday80.crt_partials_eq_mod_q_hint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.BernsteinAndEveryday80.crt_partials_eq_mod_q_hint

/-- info: 'Hfhss.BernsteinAndEveryday80.pack_i16_lossless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.BernsteinAndEveryday80.pack_i16_lossless

/-- info: 'Hfhss.BernsteinAndEveryday80.pack_i16_dot_lossless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.BernsteinAndEveryday80.pack_i16_dot_lossless

-- C127LeveledChain30: multi-level 30-bit RNS-CKKS chains, Lucas primes, hoisted hybrid key-switching
/-- info: 'Hfhss.C127LeveledChain30.deployed_rns30_chains_valid' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.C127LeveledChain30.deployed_rns30_chains_valid

/-- info: 'Hfhss.C127LeveledChain30.all_deployed_rns30_primes_are_prime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.C127LeveledChain30.all_deployed_rns30_primes_are_prime

/-- info: 'Hfhss.C127LeveledChain30.gemm_pt32_phase_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.C127LeveledChain30.gemm_pt32_phase_invariant

/-- info: 'Hfhss.C127LeveledChain30.ct_mul_raw_phase_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.C127LeveledChain30.ct_mul_raw_phase_invariant

/-- info: 'Hfhss.C127LeveledChain30.leveled_chain_rescale_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.C127LeveledChain30.leveled_chain_rescale_invariant

/-- info: 'Hfhss.C127LeveledChain30.hybrid_key_switch_error_div_Psp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.C127LeveledChain30.hybrid_key_switch_error_div_Psp

/-- info: 'Hfhss.C127LeveledChain30.unscaled_key_switch_blows_up_without_special_prime' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.C127LeveledChain30.unscaled_key_switch_blows_up_without_special_prime

-- TwoPlane3pcSound: Zm zero-divisor MAC vs Ext2 repair, GDN parallel-prefix scan, 2-step Newton rsqrt
/-- info: 'Hfhss.TwoPlane3pcSound.product_ring_scalar_mac_zero_divisor_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.product_ring_scalar_mac_zero_divisor_bound

/-- info: 'Hfhss.TwoPlane3pcSound.scalar_mac_zero_divisor_forgery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.scalar_mac_zero_divisor_forgery

/-- info: 'Hfhss.TwoPlane3pcSound.ext2_product_mac_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.ext2_product_mac_sound

/-- info: 'Hfhss.TwoPlane3pcSound.gl2_coupled_mac_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.gl2_coupled_mac_sound

/-- info: 'Hfhss.TwoPlane3pcSound.affine_step_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.affine_step_assoc

/-- info: 'Hfhss.TwoPlane3pcSound.gdn_prefix_scan_eq_sequential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.gdn_prefix_scan_eq_sequential

/-- info: 'Hfhss.TwoPlane3pcSound.gdn_affine_step_matches_delta_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.gdn_affine_step_matches_delta_rule

/-- info: 'Hfhss.TwoPlane3pcSound.gdn_balanced_prefix_48_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.gdn_balanced_prefix_48_depth

/-- info: 'Hfhss.TwoPlane3pcSound.newton_rsqrt_two_step_residual_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.newton_rsqrt_two_step_residual_bound

/-- info: 'Hfhss.TwoPlane3pcSound.newton_rsqrt_two_step_rel_err_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.newton_rsqrt_two_step_rel_err_bound

/-- info: 'Hfhss.TwoPlane3pcSound.newton_rsqrt_two_step_twosided_rel_err_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.newton_rsqrt_two_step_twosided_rel_err_bound

/-- info: 'Hfhss.TwoPlane3pcSound.u2_sub_3_no_root_fp61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.u2_sub_3_no_root_fp61

/-- info: 'Hfhss.TwoPlane3pcSound.i2_add_1_no_root_fm61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.i2_add_1_no_root_fm61

/-- info: 'Hfhss.TwoPlane3pcSound.neg_one_qnr_mod_m61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.neg_one_qnr_mod_m61

/-- info: 'Hfhss.TwoPlane3pcSound.quad_irreducible_of_no_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.quad_irreducible_of_no_root

/-- info: 'Hfhss.TwoPlane3pcSound.u2_sub_3_irreducible_fp61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.u2_sub_3_irreducible_fp61

/-- info: 'Hfhss.TwoPlane3pcSound.i2_add_1_irreducible_fm61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.i2_add_1_irreducible_fm61

/-- info: 'Hfhss.TwoPlane3pcSound.normExt2P61_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.normExt2P61_ne_zero

/-- info: 'Hfhss.TwoPlane3pcSound.normExt2M61_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.normExt2M61_ne_zero

/-- info: 'Hfhss.TwoPlane3pcSound.p61_sq_gt_two_pow_121_97' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.p61_sq_gt_two_pow_121_97

/-- info: 'Hfhss.TwoPlane3pcSound.ext2_batch_mac_tot_eq_lincomb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.ext2_batch_mac_tot_eq_lincomb

/-- info: 'Hfhss.TwoPlane3pcSound.ext2_batch_mac_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.ext2_batch_mac_complete

/-- info: 'Hfhss.TwoPlane3pcSound.ext2_batch_lincomb_sound_lt_2pow_neg121_97' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.ext2_batch_lincomb_sound_lt_2pow_neg121_97

/-- info: 'Hfhss.TwoPlane3pcSound.corrupt_custodian_verify_eq_committed_lincomb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.corrupt_custodian_verify_eq_committed_lincomb

/-- info: 'Hfhss.TwoPlane3pcSound.ext2_two_plane_batch_mac_joint_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.ext2_two_plane_batch_mac_joint_sound

/-- info: 'Hfhss.TwoPlane3pcSound.rejects_product_ring_batch_weight_zero_divisor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.TwoPlane3pcSound.rejects_product_ring_batch_weight_zero_divisor

-- LpnPouw: deterministic 1-pass HRW parallel work distribution & burned-base-fee strict dominance
/-- info: 'Hfhss.DarkPouw.LpnPouw.hrw_m_miners_disjoint_zero_duplicate_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnPouw.hrw_m_miners_disjoint_zero_duplicate_work

/-- info: 'Hfhss.DarkPouw.LpnPouw.shared_best_job_without_hrw_duplicates_all_miners' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnPouw.shared_best_job_without_hrw_duplicates_all_miners

/-- info: 'Hfhss.DarkPouw.LpnPouw.burned_base_fee_strict_dominance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnPouw.burned_base_fee_strict_dominance

/-- info: 'Hfhss.DarkPouw.LpnPouw.zero_base_fee_permits_free_wash_mining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnPouw.zero_base_fee_permits_free_wash_mining

-- GdnChunk & GdnForest: chunk-parallel GDN unrolling and forest recurrence
/-- info: 'Hfhss.GdnChunk.state_unrolled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.GdnChunk.state_unrolled

/-- info: 'Hfhss.GdnChunk.u_unrolled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.GdnChunk.u_unrolled

/-- info: 'Hfhss.GdnChunk.decay_needed_before_contraction' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Hfhss.GdnChunk.decay_needed_before_contraction

/-- info: 'Hfhss.GdnForest.state_unrolled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.GdnForest.state_unrolled

/-- info: 'Hfhss.GdnForest.u_unrolled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.GdnForest.u_unrolled

/-- info: 'Hfhss.GdnForest.sibling_term_changes_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.GdnForest.sibling_term_changes_u

-- LpnDigits & LpnMask: digit-stacked LPN masking & epoch fold soundness
/-- info: 'Hfhss.DarkPouw.LpnDigits.lpn_digits_output_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnDigits.lpn_digits_output_exact

/-- info: 'Hfhss.DarkPouw.LpnDigits.lpn_digits_wrong_output_rare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnDigits.lpn_digits_wrong_output_rare

/-- info: 'Hfhss.DarkPouw.LpnMask.lpn_wrong_output_rare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnMask.lpn_wrong_output_rare

/-- info: 'Hfhss.DarkPouw.LpnMask.deployed_dual_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnMask.deployed_dual_ok

/-- info: 'Hfhss.DarkPouw.LpnMask.deployed_t_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnMask.deployed_t_minimal

/-- info: 'Hfhss.DarkPouw.LpnMask.epoch_fold_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnMask.epoch_fold_sound

-- MaxFreeSoftmax: RoPE norm preservation and score-domain bounds
/-- info: 'Hfhss.MaxFreeSoftmax.cauchy_schwarz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.MaxFreeSoftmax.cauchy_schwarz

/-- info: 'Hfhss.MaxFreeSoftmax.score_in_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.MaxFreeSoftmax.score_in_table

/-- info: 'Hfhss.MaxFreeSoftmax.projection_in_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.MaxFreeSoftmax.projection_in_table

/-- info: 'Hfhss.MaxFreeSoftmax.score_out_of_table_without_norm_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Hfhss.MaxFreeSoftmax.score_out_of_table_without_norm_bound

/-- info: 'Hfhss.MaxFreeSoftmax.rope_norm_grows_with_unnormalized_coefficients' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Hfhss.MaxFreeSoftmax.rope_norm_grows_with_unnormalized_coefficients

-- VerifiableDcfSpline, VectorSplineAndOneHot, AuthenticatedShares, VerifiedGates, BitTruncation
/-- info: 'Hfhss.VerifiableDcfSpline.mask_bijection_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VerifiableDcfSpline.mask_bijection_unique

/-- info: 'Hfhss.VerifiableDcfSpline.cyclic_dpf_shifted_lut_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VerifiableDcfSpline.cyclic_dpf_shifted_lut_identity

/-- info: 'Hfhss.VerifiableDcfSpline.b61Ext5_spdz_mac_forgery_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VerifiableDcfSpline.b61Ext5_spdz_mac_forgery_bound

/-- info: 'Hfhss.VectorSpline.one_hot_sketch_soundness_fp61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VectorSpline.one_hot_sketch_soundness_fp61

/-- info: 'Hfhss.AuthShares.mac_stream_forgery_fp61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.AuthShares.mac_stream_forgery_fp61

/-- info: 'Hfhss.VerifiedGates.range_check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.VerifiedGates.range_check_sound

/-- info: 'Hfhss.BitTruncation.bit_trunc_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.BitTruncation.bit_trunc_exact

/-- info: 'Hfhss.BitTruncation.bit_range_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.BitTruncation.bit_range_sound

-- IndCpaDAndVerifyBeforeDecrypt & ErasureHonestModel
/--
info: 'Hfhss.IndCpaDAndVerifyBeforeDecrypt.verify_before_decrypt_blocks_malformed_ct_oracle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hfhss.IndCpaDAndVerifyBeforeDecrypt.verify_before_decrypt_blocks_malformed_ct_oracle

/--
info: 'Hfhss.IndCpaDAndVerifyBeforeDecrypt.c127_approx_requires_rounding_or_flooding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hfhss.IndCpaDAndVerifyBeforeDecrypt.c127_approx_requires_rounding_or_flooding

/--
info: 'Hfhss.ErasureHonestModel.uniform_zero_sum_refresh_hides_target_share' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hfhss.ErasureHonestModel.uniform_zero_sum_refresh_hides_target_share

/--
info: 'Hfhss.ErasureHonestModel.signed_chained_erasure_blocks_lazy_and_stale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hfhss.ErasureHonestModel.signed_chained_erasure_blocks_lazy_and_stale

/--
info: 'Hfhss.ErasureHonestModel.fp61Ext5_epoch_soundness_lt_2_pow_neg304' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hfhss.ErasureHonestModel.fp61Ext5_epoch_soundness_lt_2_pow_neg304

/-- info: 'Hfhss.ErasureHonestModel.fp61Ext5_sumcheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ErasureHonestModel.fp61Ext5_sumcheck_sound

-- Zero-custodian constant-term RLWE unmasking (`ZeroCustodianRlwe.lean`)
/-- info: 'Hfhss.ZeroCustodian.qRlwe_is_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ZeroCustodian.qRlwe_is_prime

/-- info: 'Hfhss.ZeroCustodian.deltaR_mul_q5' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ZeroCustodian.deltaR_mul_q5

/-- info: 'Hfhss.ZeroCustodian.mulNegacyclic_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ZeroCustodian.mulNegacyclic_const

/-- info: 'Hfhss.ZeroCustodian.mask_phase_coeff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ZeroCustodian.mask_phase_coeff

/-- info: 'Hfhss.ZeroCustodian.evalAt_mulNegacyclic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ZeroCustodian.evalAt_mulNegacyclic

/-- info: 'Hfhss.ZeroCustodian.slot_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ZeroCustodian.slot_phase

/-- info: 'Hfhss.ZeroCustodian.gadget_reconstruct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ZeroCustodian.gadget_reconstruct

/-- info: 'Hfhss.ZeroCustodian.gadget_reconstruct_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ZeroCustodian.gadget_reconstruct_sum

/-- info: 'Hfhss.ZeroCustodian.gadgetDigit_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ZeroCustodian.gadgetDigit_range

/-- info: 'Hfhss.ZeroCustodian.rlwe_decode_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ZeroCustodian.rlwe_decode_within

/-- info: 'Hfhss.ZeroCustodian.zero_custodian_decrypt_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ZeroCustodian.zero_custodian_decrypt_exact

/-- info: 'Hfhss.ZeroCustodian.std128_mask_budget' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ZeroCustodian.std128_mask_budget

/-- info: 'Hfhss.ZeroCustodian.ev80_mask_budget' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ZeroCustodian.ev80_mask_budget

/-- info: 'Hfhss.ZeroCustodian.std128_tau_sq' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ZeroCustodian.std128_tau_sq

/-- info: 'Hfhss.ZeroCustodian.ev80_tau_sq' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ZeroCustodian.ev80_tau_sq

/-- info: 'Hfhss.ZeroCustodian.mask_reaction_none_of_reject' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ZeroCustodian.mask_reaction_none_of_reject

/-- info: 'Hfhss.ZeroCustodian.mask_reaction_of_honest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ZeroCustodian.mask_reaction_of_honest

/-- info: 'Hfhss.ZeroCustodian.mask_wrong_answer_accept_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ZeroCustodian.mask_wrong_answer_accept_count

/-- info: 'Hfhss.ZeroCustodian.mask_wrong_answer_three_probes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ZeroCustodian.mask_wrong_answer_three_probes

-- `StreamReinsPIRe-PTQ1` block-negacyclic scan, Horner packing, decoding, verdict (`StreamReinsPire.lean`)

/-- info: 'Hfhss.StreamReinsPire.scan_extract0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.scan_extract0

/-- info: 'Hfhss.StreamReinsPire.hint_extract0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.hint_extract0

/-- info: 'Hfhss.StreamReinsPire.lwe_phase_eq_hint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.lwe_phase_eq_hint

/-- info: 'Hfhss.StreamReinsPire.scan_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.scan_phase

/-- info: 'Hfhss.StreamReinsPire.mulNegacyclic_basis_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.mulNegacyclic_basis_sum

/-- info: 'Hfhss.StreamReinsPire.ks_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.ks_exact

/-- info: 'Hfhss.StreamReinsPire.step_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.step_phase

/-- info: 'Hfhss.StreamReinsPire.chain_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.chain_phase

/-- info: 'Hfhss.StreamReinsPire.zc_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.zc_closed

/-- info: 'Hfhss.StreamReinsPire.minus_key_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.minus_key_relation

/-- info: 'Hfhss.StreamReinsPire.two_mask_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.two_mask_phase

/-- info: 'Hfhss.StreamReinsPire.two_mask_decrypt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.two_mask_decrypt

/-- info: 'Hfhss.StreamReinsPire.decode_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.decode_exact

/-- info: 'Hfhss.StreamReinsPire.center_of_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.center_of_small

/-- info: 'Hfhss.StreamReinsPire.no_wrap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.no_wrap

/-- info: 'Hfhss.StreamReinsPire.decode_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.decode_phase

/-- info: 'Hfhss.StreamReinsPire.ev80_budget' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.ev80_budget

/-- info: 'Hfhss.StreamReinsPire.std128_budget' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.std128_budget

/-- info: 'Hfhss.StreamReinsPire.reject_reads_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.reject_reads_zero

/-- info: 'Hfhss.StreamReinsPire.verdict_secret_independent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.verdict_secret_independent

/-- info: 'Hfhss.StreamReinsPire.leaky_verdict_distinguishes' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.leaky_verdict_distinguishes

/-- info: 'Hfhss.StreamReinsPire.probe_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.probe_adjoint

/-- info: 'Hfhss.StreamReinsPire.probe_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.probe_unique

-- 58-bit StreamReinsPIRe primality, noise budgets, and NTT H'_W extractor (`StreamReinsPire.lean`)

/-- info: 'Hfhss.StreamReinsPire.qStream58_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.qStream58_prime

/-- info: 'Hfhss.StreamReinsPire.qStream58_mod_two_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.qStream58_mod_two_pow

/-- info: 'Hfhss.StreamReinsPire.ev80_58b_budget' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.ev80_58b_budget

/-- info: 'Hfhss.StreamReinsPire.std128_58b_budget' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.std128_58b_budget

/-- info: 'Hfhss.StreamReinsPire.ev80_58b_decode_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.ev80_58b_decode_exact

/-- info: 'Hfhss.StreamReinsPire.std128_58b_decode_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.std128_58b_decode_exact

/-- info: 'Hfhss.StreamReinsPire.galoisOddMap_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.galoisOddMap_bijective

/-- info: 'Hfhss.StreamReinsPire.slotOrbit_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.slotOrbit_bijective

/-- info: 'Hfhss.StreamReinsPire.horner_ntt_slot_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.StreamReinsPire.horner_ntt_slot_operator

-- Shipped 58-bit StreamReinsPIRe concrete lattice bounds (`ConcreteSecurity/Shipped/StreamReinsPire58.lean`)

/-- info: 'Hfhss.ConcreteSecurity.Shipped.streamEv80_58b.dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ConcreteSecurity.Shipped.streamEv80_58b.dist

/--
info: 'Hfhss.ConcreteSecurity.Shipped.streamEv80_58b.classical.atLeast80' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hfhss.ConcreteSecurity.Shipped.streamEv80_58b.classical.atLeast80

/--
info: 'Hfhss.ConcreteSecurity.Shipped.streamEv80_58b.quantum265.atLeast80' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hfhss.ConcreteSecurity.Shipped.streamEv80_58b.quantum265.atLeast80

/-- info: 'Hfhss.ConcreteSecurity.Shipped.streamEv80_58b.quantum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ConcreteSecurity.Shipped.streamEv80_58b.quantum

/--
info: 'Hfhss.ConcreteSecurity.Shipped.streamEv80_58b_eta512.quantum.atLeast84' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hfhss.ConcreteSecurity.Shipped.streamEv80_58b_eta512.quantum.atLeast84

/--
info: 'Hfhss.ConcreteSecurity.Shipped.streamStd128_58b.classical.atLeast128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hfhss.ConcreteSecurity.Shipped.streamStd128_58b.classical.atLeast128

/--
info: 'Hfhss.ConcreteSecurity.Shipped.streamStd128_58b.quantum.atLeast128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hfhss.ConcreteSecurity.Shipped.streamStd128_58b.quantum.atLeast128

/--
info: 'Hfhss.ConcreteSecurity.Shipped.streamStd128_58b_splitOneHonest.quantum.atLeast128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hfhss.ConcreteSecurity.Shipped.streamStd128_58b_splitOneHonest.quantum.atLeast128

-- December 5 mechanized cryptanalysis & algebraic fixes (`Dec5Cryptanalysis.lean`)

/-- info: 'Hfhss.Dec5Cryptanalysis.trap2b_high_deg_backsub_leaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.Dec5Cryptanalysis.trap2b_high_deg_backsub_leaks

/-- info: 'Hfhss.Dec5Cryptanalysis.full_degree_mask_bijection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.Dec5Cryptanalysis.full_degree_mask_bijection

/-- info: 'Hfhss.Dec5Cryptanalysis.nomai_alg8_zero_corrupts_to_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.Dec5Cryptanalysis.nomai_alg8_zero_corrupts_to_neg_one

/-- info: 'Hfhss.Dec5Cryptanalysis.unsigned_shift_trunc_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.Dec5Cryptanalysis.unsigned_shift_trunc_exact

/--
info: 'Hfhss.Dec5Cryptanalysis.scrape_separate_secret_mismatch_attack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hfhss.Dec5Cryptanalysis.scrape_separate_secret_mismatch_attack

/-- info: 'Hfhss.Dec5Cryptanalysis.mu_quotient_scrape_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.Dec5Cryptanalysis.mu_quotient_scrape_sound

/-- info: 'Hfhss.Dec5Cryptanalysis.chunkBuf_matches_step_gdn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.Dec5Cryptanalysis.chunkBuf_matches_step_gdn

/-- info: 'Hfhss.Dec5Cryptanalysis.chunkBuf_fixedpoint_drift_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.Dec5Cryptanalysis.chunkBuf_fixedpoint_drift_bound

-- Layerless committee-free DPWT consensus soundness (`ConsensusTicketSound.lean`)

/-- info: 'Hfhss.ConsensusTicketSound.merkle_verify_sound_or_collision' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Hfhss.ConsensusTicketSound.merkle_verify_sound_or_collision

/-- info: 'Hfhss.ConsensusTicketSound.ephemeral_miner_pk_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ConsensusTicketSound.ephemeral_miner_pk_rejected

/-- info: 'Hfhss.ConsensusTicketSound.nonzero_eta_rejected_on_one_pass' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Hfhss.ConsensusTicketSound.nonzero_eta_rejected_on_one_pass

/-- info: 'Hfhss.ConsensusTicketSound.bonded_one_pass_grinding_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ConsensusTicketSound.bonded_one_pass_grinding_cap

/-- info: 'Hfhss.ConsensusTicketSound.bonded_grinding_cost_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ConsensusTicketSound.bonded_grinding_cost_lower_bound

/--
info: 'Hfhss.ConsensusTicketSound.distinct_sigma_requires_distinct_bonded_pk_or_collision' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Hfhss.ConsensusTicketSound.distinct_sigma_requires_distinct_bonded_pk_or_collision

/-- info: 'Hfhss.ConsensusTicketSound.rejects_ephemeral_grinding_without_era_gate' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ConsensusTicketSound.rejects_ephemeral_grinding_without_era_gate

/-- info: 'Hfhss.ConsensusTicketSound.asert_work_antitone_in_target' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Hfhss.ConsensusTicketSound.asert_work_antitone_in_target

/-- info: 'Hfhss.ConsensusTicketSound.asert_halflife_jump_scales_work_down' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Hfhss.ConsensusTicketSound.asert_halflife_jump_scales_work_down

/-- info: 'Hfhss.ConsensusTicketSound.asert_timestamp_jump_no_work_amplification' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Hfhss.ConsensusTicketSound.asert_timestamp_jump_no_work_amplification

/-- info: 'Hfhss.ConsensusTicketSound.asert_chain_timestamp_jump_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ConsensusTicketSound.asert_chain_timestamp_jump_bound

/-- info: 'Hfhss.ConsensusTicketSound.idle_work_strictly_discounted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ConsensusTicketSound.idle_work_strictly_discounted

/-- info: 'Hfhss.ConsensusTicketSound.idle_expected_work_strictly_less' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ConsensusTicketSound.idle_expected_work_strictly_less

/-- info: 'Hfhss.ConsensusTicketSound.rejects_block_count_fork_choice_under_timestamp_jump' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.ConsensusTicketSound.rejects_block_count_fork_choice_under_timestamp_jump

/-- info: 'Hfhss.ConsensusTicketSound.dpwt_consensus_independent_of_custodian_escrow' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Hfhss.ConsensusTicketSound.dpwt_consensus_independent_of_custodian_escrow

/-- info: 'Hfhss.ConsensusTicketSound.dpwt_public_verify_sound_or_collision' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.ConsensusTicketSound.dpwt_public_verify_sound_or_collision
