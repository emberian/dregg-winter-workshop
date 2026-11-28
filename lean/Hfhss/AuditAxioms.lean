import Hfhss.Riesel61
import Hfhss.TracedMatrixHss
import Hfhss.CarryRoundingAndFolding
import Hfhss.CryptanalysisFalsifiers

/-!
# Kernel Axiom Audit (`seL4` Verification Bar)

Enforces via `#guard_msgs` during `lake build` that every main theorem across
`Riesel61`, `TracedMatrixHss`, `CarryRoundingAndFolding`, and `CryptanalysisFalsifiers`
depends exclusively on standard Lean kernel axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero unproved placeholders and zero custom `axiom` declarations.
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
