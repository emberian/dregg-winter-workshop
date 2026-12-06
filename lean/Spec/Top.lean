import Spec.StreamReinsPire
import Spec.PreDecryptSketch
import Spec.DropletSrpm3
import Spec.Dispute58

/-!
# Top-Level Formal Specification (`Spec/Top.lean`)

Single authoritative Lean 4 (`v4.36.0`, standalone core, zero `sorry`) specification uniting the
four cryptographic, coding-theoretic, and settlement pillars of the architecture — together with
**proved-false literature/design-bug floors** (`EpochPIR` shared-`A` rotation leak, unaligned modulus
wrap-around ULP flips, public 2-probe `DataSeal` forgery, full-droplet ramp broadcast leak,
pre-committed `γ` `SRPM3` forgery, ephemeral `Channel` PDA deletion escape, and `unbond <= open`
court race) and compile-time `#guard_msgs in #print axioms` verification!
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
  three_share_sum_wrap_count_le_two
)

export Spec.PreDecryptSketch (
  public_two_probe_sketch_admits_nonzero_forger
  public_two_probe_sketch_forger_mod5
  pairwise_2of3_hides_probe_under_one_corrupt_vendor
  pairwise_2of3_detects_single_lying_enclave
)

export Spec.DropletSrpm3 (
  broadcast_all_droplets_breaks_ramp_privacy
  precommit_gamma_forgery_floor
  disjoint_routing_t_privacy
  cauchy_ramp_disjoint_t_privacy
  bilinear_spark_associativity
  postcommit_freivalds_soundness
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
)

end Spec.Top

/-! ## Compile-Time Axiom Audit (`zero sorryAx`, `zero` custom axioms) -/

section AxiomAudit

/-- info: 'Spec.StreamReinsPire.q_stream_aligned_pow2' does not depend on any axioms -/
#guard_msgs in
#print axioms Spec.Top.q_stream_aligned_pow2

/-- info: 'Spec.StreamReinsPire.q_stream_pm1_factorization' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Top.q_stream_pm1_factorization

/-- info: 'Spec.StreamReinsPire.q_stream_lucas_base7_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Top.q_stream_lucas_base7_cert

/-- info: 'Spec.StreamReinsPire.q_stream_is_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Top.q_stream_is_prime

/-- info: 'Spec.StreamReinsPire.q_stream_miller_rabin_64' does not depend on any axioms -/
#guard_msgs in
#print axioms Spec.Top.q_stream_miller_rabin_64

/--
info: 'Spec.StreamReinsPire.sharedA_negacyclic_leaks_plaintext_diff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Spec.Top.sharedA_negacyclic_leaks_plaintext_diff

/-- info: 'Spec.StreamReinsPire.distinctA_blocks_rotation_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Top.distinctA_blocks_rotation_cancellation

/-- info: 'Spec.StreamReinsPire.unaligned_modulus_flips_wrapped_decrypt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Top.unaligned_modulus_flips_wrapped_decrypt

/-- info: 'Spec.StreamReinsPire.delta_aligned_rQ_eq_one_exact_split_decrypt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Top.delta_aligned_rQ_eq_one_exact_split_decrypt

/-- info: 'Spec.StreamReinsPire.three_share_sum_wrap_count_le_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Top.three_share_sum_wrap_count_le_two

/--
info: 'Spec.PreDecryptSketch.public_two_probe_sketch_admits_nonzero_forger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Spec.Top.public_two_probe_sketch_admits_nonzero_forger

/-- info: 'Spec.PreDecryptSketch.public_two_probe_sketch_forger_mod5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Top.public_two_probe_sketch_forger_mod5

/-- info: 'Spec.PreDecryptSketch.pairwise_2of3_hides_probe_under_one_corrupt_vendor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Top.pairwise_2of3_hides_probe_under_one_corrupt_vendor

/-- info: 'Spec.PreDecryptSketch.pairwise_2of3_detects_single_lying_enclave' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Spec.Top.pairwise_2of3_detects_single_lying_enclave

/--
info: 'Spec.DropletSrpm3.broadcast_all_droplets_breaks_ramp_privacy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Spec.Top.broadcast_all_droplets_breaks_ramp_privacy

/-- info: 'Spec.DropletSrpm3.precommit_gamma_forgery_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Top.precommit_gamma_forgery_floor

/-- info: 'Spec.DropletSrpm3.disjoint_routing_t_privacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Top.disjoint_routing_t_privacy

/-- info: 'Spec.DropletSrpm3.cauchy_ramp_disjoint_t_privacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Top.cauchy_ramp_disjoint_t_privacy

/-- info: 'Spec.DropletSrpm3.bilinear_spark_associativity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Spec.Top.bilinear_spark_associativity

/-- info: 'Spec.DropletSrpm3.postcommit_freivalds_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Top.postcommit_freivalds_soundness

/-- info: 'Spec.Dispute58.leaf_pair_telescoping_completeness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Top.leaf_pair_telescoping_completeness

/-- info: 'Spec.Dispute58.two_round_coarse_fine_no_withholding_completeness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Top.two_round_coarse_fine_no_withholding_completeness

/-- info: 'Spec.Dispute58.two_round_court_cheater_always_slashed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Top.two_round_court_cheater_always_slashed

/-- info: 'Spec.Dispute58.two_round_court_honest_worker_exonerated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Top.two_round_court_honest_worker_exonerated

/-- info: 'Spec.Dispute58.merkle_opening_binding_or_collision' does not depend on any axioms -/
#guard_msgs in
#print axioms Spec.Top.merkle_opening_binding_or_collision

/-- info: 'Spec.Dispute58.honest_worker_framing_immunity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Top.honest_worker_framing_immunity

/-- info: 'Spec.Dispute58.channel_pda_deletion_slash_escape' does not depend on any axioms -/
#guard_msgs in
#print axioms Spec.Top.channel_pda_deletion_slash_escape

/-- info: 'Spec.Dispute58.unbond_eq_open_races_court' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Top.unbond_eq_open_races_court

/-- info: 'Spec.Dispute58.bond_direct_unbond_extension_prevents_escape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Top.bond_direct_unbond_extension_prevents_escape

end AxiomAudit
