import Spec.StreamReinsPire
import Spec.PreDecryptSketch
import Spec.DropletSrpm3
import Spec.Dispute58
import Spec.CourtNoFramingReduction
import Spec.ThresholdQuorumPhaseSim
import Spec.StreamReinsPireGame
import Spec.OnionHybridKemGame
import Dsig.Tactics.StdAxioms

/-!
# Top-Level Formal Specification (`Spec/Top.lean`)

Single authoritative Lean 4 (`v4.36.0`, standalone `Init` core) specification uniting all four cryptographic,
coding-theoretic, onion-routing,
and on-chain settlement pillars of the shipped `(t, N, e)` grief-repellent Shamir + `Ed448` + `Dispute58`
architecture — together with **sharp cryptanalytic attack floors** and compile-time
`#guard_msgs in #print axioms` verification on every headline theorem!
-/

namespace Spec.Top

export Spec.StreamReinsPire (
  Q_STREAM
  STREAM_Q_BITS
  STREAM_Q_FOLD
  IsPrime
  q_stream_decimal
  q_stream_fold_identity
  q_stream_aligned_pow2
  q_stream_pm1_factorization
  q_stream_lucas_base7_cert
  q_stream_is_prime
  q_stream_miller_rabin_64
  sharedA_negacyclic_leaks_plaintext_diff
  sharedA_attack_secret_independent
  distinctA_blocks_rotation_cancellation
  unaligned_modulus_flips_wrapped_decrypt
  delta_aligned_rQ_eq_one_exact_split_decrypt
  delta_aligned_wrap_vanishes_mod_ring
  m_share_lagrange_wrap_le_one_exact_decrypt
  m_share_lagrange_wrap_everyday80_witness
)

export Spec.PreDecryptSketch (
  public_two_probe_sketch_admits_nonzero_forger
  public_two_probe_sketch_forger_mod5
  public_two_probe_sketch_forger_q_stream
  shamir_t_collusion_perfect_privacy
  shamir_t_collusion_perfect_privacy_q_stream
  scrape_dual_screen_completeness_and_soundness
  berlekamp_welch_inband_unique_decode_and_blame
  vendor_operator_domain_cap_survives_full_break
  reply_mask_pad_budget_sharp
  reply_mask_reuse_leaks_linear_diff
)

export Spec.DropletSrpm3 (
  M31
  m31_is_prime
  broadcast_all_droplets_breaks_ramp_privacy
  precommit_gamma_forgery_floor
  disjoint_routing_t_privacy
  cauchy_ramp_disjoint_t_privacy
  bilinear_spark_associativity
  postcommit_freivalds_soundness
  postcommit_freivalds_soundness_m31
  cohort_intersection_random_vs_sticky_separation
  coded_kn_stripe_exact_recovery
)

export Spec.Dispute58 (
  leaf_pair_telescoping_completeness
  leaf_pair_telescoping_completeness_q_stream
  two_round_coarse_fine_no_withholding_completeness
  two_round_court_cheater_always_slashed
  two_round_court_honest_worker_exonerated
  merkle_opening_binding_or_collision
  honest_worker_framing_immunity
  channel_pda_deletion_slash_escape
  unbond_eq_open_races_court
  bond_direct_unbond_extension_prevents_escape
  single_sig_fraud_statement_slashes_honest_floor
  equivocation_or_fault_witness_never_slashes_honest
  bisect_court_false_claim_slashed_or_collision
  bisect_court_honest_worker_exonerated
  bisect_court_false_claim_slashed_of_injective
)

export Spec.CourtNoFraming (
  court_no_framing_reduction
  court_no_framing_reduction_of_injective_rng
  client_chosen_ctx_breaks_no_framing_zero_forgery
  client_chosen_session_nonce_breaks_no_framing_zero_forgery
)

export Spec.ThresholdQuorumPhaseSim (
  threshold_quorum_phase_simulation
  threshold_quorum_phase_simulation_q_stream_1_3_1
)

export Spec.StreamReinsPireGame (
  stream_reins_pire_ind_cpa_two_hop
  stream_reins_pire_break_witness
  stream_reins_pire_ind_cpa_eps
  uniformShift_fin2
  tooth_reused_A_e_distinguishes
  tooth_noiseless_circular_ksk_recovers_key
)

export Spec.OnionHybridKemGame (
  protected_game_advantage
  hybrid_kem_ind_cca_of_mlkem
  hybrid_kem_ind_cca_of_decaf448
  tooth_unframed_combiner_cca_malleable
  tooth_stateless_hello_replays_session_key
  drgblnd1_link_decorrelation
  drgblnd1_bitwise_link_decorrelation
  drgblnd1_real_data_vs_cover
  tooth_unmasked_flag_cover_aad_advantage_one
)

end Spec.Top

/-! ## Compile-Time Axiom Audit (`zero sorryAx`, `zero` custom axioms) -/

section AxiomAudit

#assert_std_axioms Spec.Top.q_stream_aligned_pow2

#assert_std_axioms Spec.Top.q_stream_pm1_factorization

#assert_std_axioms Spec.Top.q_stream_lucas_base7_cert

#assert_std_axioms Spec.Top.q_stream_is_prime

#assert_std_axioms Spec.Top.q_stream_miller_rabin_64

#assert_std_axioms Spec.Top.sharedA_negacyclic_leaks_plaintext_diff

#assert_std_axioms Spec.Top.distinctA_blocks_rotation_cancellation

#assert_std_axioms Spec.Top.unaligned_modulus_flips_wrapped_decrypt

#assert_std_axioms Spec.Top.delta_aligned_rQ_eq_one_exact_split_decrypt

#assert_std_axioms Spec.Top.m_share_lagrange_wrap_le_one_exact_decrypt

#assert_std_axioms Spec.Top.m_share_lagrange_wrap_everyday80_witness

#assert_std_axioms Spec.Top.public_two_probe_sketch_admits_nonzero_forger

#assert_std_axioms Spec.Top.public_two_probe_sketch_forger_mod5

#assert_std_axioms Spec.Top.public_two_probe_sketch_forger_q_stream

#assert_std_axioms Spec.Top.shamir_t_collusion_perfect_privacy

#assert_std_axioms Spec.Top.shamir_t_collusion_perfect_privacy_q_stream

#assert_std_axioms Spec.Top.scrape_dual_screen_completeness_and_soundness

#assert_std_axioms Spec.Top.berlekamp_welch_inband_unique_decode_and_blame

#assert_std_axioms Spec.Top.vendor_operator_domain_cap_survives_full_break

#assert_std_axioms Spec.Top.reply_mask_pad_budget_sharp

#assert_std_axioms Spec.Top.reply_mask_reuse_leaks_linear_diff

#assert_std_axioms Spec.Top.m31_is_prime

#assert_std_axioms Spec.Top.broadcast_all_droplets_breaks_ramp_privacy

#assert_std_axioms Spec.Top.precommit_gamma_forgery_floor

#assert_std_axioms Spec.Top.disjoint_routing_t_privacy

#assert_std_axioms Spec.Top.cauchy_ramp_disjoint_t_privacy

#assert_std_axioms Spec.Top.bilinear_spark_associativity

#assert_std_axioms Spec.Top.postcommit_freivalds_soundness

#assert_std_axioms Spec.Top.postcommit_freivalds_soundness_m31

#assert_std_axioms Spec.Top.cohort_intersection_random_vs_sticky_separation

#assert_std_axioms Spec.Top.coded_kn_stripe_exact_recovery

#assert_std_axioms Spec.Top.leaf_pair_telescoping_completeness

#assert_std_axioms Spec.Top.two_round_coarse_fine_no_withholding_completeness

#assert_std_axioms Spec.Top.two_round_court_cheater_always_slashed

#assert_std_axioms Spec.Top.two_round_court_honest_worker_exonerated

#assert_std_axioms Spec.Top.merkle_opening_binding_or_collision

#assert_std_axioms Spec.Top.honest_worker_framing_immunity

#assert_std_axioms Spec.Top.channel_pda_deletion_slash_escape

#assert_std_axioms Spec.Top.unbond_eq_open_races_court

#assert_std_axioms Spec.Top.bond_direct_unbond_extension_prevents_escape

#assert_std_axioms Spec.Top.single_sig_fraud_statement_slashes_honest_floor

#assert_std_axioms Spec.Top.equivocation_or_fault_witness_never_slashes_honest

#assert_std_axioms Spec.Top.bisect_court_false_claim_slashed_or_collision

#assert_std_axioms Spec.Top.bisect_court_honest_worker_exonerated

#assert_std_axioms Spec.Top.bisect_court_false_claim_slashed_of_injective

#assert_std_axioms Spec.Top.court_no_framing_reduction

#assert_std_axioms Spec.Top.court_no_framing_reduction_of_injective_rng

#assert_std_axioms Spec.Top.client_chosen_ctx_breaks_no_framing_zero_forgery

#assert_std_axioms Spec.Top.client_chosen_session_nonce_breaks_no_framing_zero_forgery

#assert_std_axioms Spec.Top.threshold_quorum_phase_simulation

#assert_std_axioms Spec.Top.threshold_quorum_phase_simulation_q_stream_1_3_1

#assert_std_axioms Spec.Top.stream_reins_pire_ind_cpa_two_hop

#assert_std_axioms Spec.Top.stream_reins_pire_break_witness

#assert_std_axioms Spec.Top.stream_reins_pire_ind_cpa_eps

#assert_std_axioms Spec.Top.uniformShift_fin2

#assert_std_axioms Spec.Top.tooth_reused_A_e_distinguishes

#assert_std_axioms Spec.Top.tooth_noiseless_circular_ksk_recovers_key

#assert_std_axioms Spec.Top.protected_game_advantage

#assert_std_axioms Spec.Top.hybrid_kem_ind_cca_of_mlkem

#assert_std_axioms Spec.Top.hybrid_kem_ind_cca_of_decaf448

#assert_std_axioms Spec.Top.tooth_unframed_combiner_cca_malleable

#assert_std_axioms Spec.Top.tooth_stateless_hello_replays_session_key

#assert_std_axioms Spec.Top.drgblnd1_link_decorrelation

#assert_std_axioms Spec.Top.drgblnd1_bitwise_link_decorrelation

#assert_std_axioms Spec.Top.drgblnd1_real_data_vs_cover

#assert_std_axioms Spec.Top.tooth_unmasked_flag_cover_aad_advantage_one

end AxiomAudit
