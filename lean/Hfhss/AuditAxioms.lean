import Hfhss.Riesel61
import Hfhss.TracedMatrixHss
import Hfhss.CarryRoundingAndFolding
import Hfhss.CryptanalysisFalsifiers

/-!
# Kernel Axiom Audit (`seL4` Verification Bar)

Runs `#print axioms` on every main theorem across `Riesel61`, `TracedMatrixHss`,
`CarryRoundingAndFolding`, and `CryptanalysisFalsifiers` during `lake build`.
-/

-- 1. Riesel61: 122-bit hardware reducer, roots of unity, quintic dichotomy, and B61Ext5
#print axioms Hfhss.mul_lt_p61_sq
#print axioms Hfhss.mul_lt_two_pow_122
#print axioms Hfhss.wire_concat_eq_arith_suffix_sums
#print axioms Hfhss.telescoping_suffix_sum_identity
#print axioms Hfhss.reduceP61_spec
#print axioms Hfhss.reduceP61_eq_mod
#print axioms Hfhss.reduceP61_eq_3way_of_lt_sq
#print axioms Hfhss.i_p61_sq_add_one_mod
#print axioms Hfhss.eta127_root_spec
#print axioms Hfhss.eta127_primitive_order_127
#print axioms Hfhss.nat_pow5_sub_self_mod5
#print axioms Hfhss.mod5_eq_one_iff_pow5_mod5_eq_one
#print axioms Hfhss.p61_sub_one_coprime_5
#print axioms Hfhss.p61_pow5_sub_one_coprime_5
#print axioms Hfhss.d_inv5_spec
#print axioms Hfhss.reduceB61Ext5Deg8_eq_polyRem
#print axioms Hfhss.reduceB61Ext5Deg8_euclid_identity

-- 2. TracedMatrixHss: Bivariate Gentry-Lee trace, traced-axis HSS, and reversed-column M1
#print axioms Hfhss.traceMul_eq_matmul_transpose
#print axioms Hfhss.negacyclic_adjoint
#print axioms Hfhss.traced_axis_hss_commutes
#print axioms Hfhss.first_axis_hss_counterexample
#print axioms Hfhss.reversed_col_dual_readout
#print axioms Hfhss.reversed_col_rank1_update

-- 3. CarryRoundingAndFolding: Damgard carry, Hole B, Ozaki CRT, Phi81, and adjoint GDN
#print axioms Hfhss.damgard_divisible_modulus_carry_rounding
#print axioms Hfhss.hole_b_u64_wrap_counterexample
#print axioms Hfhss.exact_euclid_quot_rem_unique
#print axioms Hfhss.symphony_approx_slack_forgery
#print axioms Hfhss.crt_unique_of_pairwise_coprime
#print axioms Hfhss.ozaki_crt8_and_crt17_injective
#print axioms Hfhss.mulPhi81_monomial_reduction_sound
#print axioms Hfhss.phi81_monomial_constant_term_lookup
#print axioms Hfhss.adjoint_projected_gdn_step_identity
#print axioms Hfhss.adjoint_projected_gdn_identity
#print axioms Hfhss.matInner_outerProd_eq_vecDot_matVec
#print axioms Hfhss.adjoint_rank1_probe_matvec_step

-- 4. CryptanalysisFalsifiers: Mechanized cryptanalytic attacks & literature refutations
#print axioms Hfhss.gl8_defining_relations
#print axioms Hfhss.gl8_pow2_cyclotomic_four_public_roots
#print axioms Hfhss.gl_pow2_phi_rlwe_projection
#print axioms Hfhss.okdm_2026_485_sign_erratum
#print axioms Hfhss.zero_error_halfspace_leakage
#print axioms Hfhss.wu2025_char2_bug_and_teichmuller_fix
#print axioms Hfhss.f076_ultraflat_ntru_autocorrelation_leak
