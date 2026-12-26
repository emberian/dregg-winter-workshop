import Dsig.Tactics.StdAxioms
import Coordination.DenominationsMinimax
import Coordination.DenominationsTable

/-! Audit the main results and the intermediate statements printed in the article. -/
open Coordination.Denominations.Minimax

#assert_std_axioms lower_short lower_divisible lower_succ lower_nine
#assert_std_axioms intervalSums greedy_spec linearTargets parityTargets nineTargets
#assert_std_axioms roundVec_get roundVec_sum roundVec_cap roundVec_perm roundVec_mean
#assert_std_axioms assign_spec sample_spec cyclic_grid cyclic_mean cyclic_upper
#assert_std_axioms coupling_lower GridLaw.distance TransportBudget.mean
#assert_std_axioms exact_divisible exact_even four_recipients four_units exact_nine
#assert_std_axioms ten_marginal ten_upper twos_lower ten_transport exact_ten separation
#assert_std_axioms linear_upper parity_upper boundary_lower twos_boundary
#assert_std_axioms zero_iff

-- The ordered field and the rules, laws and couplings with weights in it.
#assert_std_axioms OrderedField.cast_le sum.eq_foldr sum.fiber sum.perm sum.comm
#assert_std_axioms mem_words nodup_words Rule.exists_route Rule.law_mean Rule.ofList Rule.ofList_expect
#assert_std_axioms Law.rule Law.rule_mean Law.rule_law Joint.lower Joint.differ Rule.coupling_lower
#assert_std_axioms Rule.Transport.variation Coupling.joint TransportBudget.rule GridLaw.wasserstein
-- Lower bounds for all rules.
#assert_std_axioms Rule.lower_short Rule.lower_divisible Rule.lower_succ Rule.zero_iff Rule.lower_nine
#assert_std_axioms Rule.lower_six Rule.boundary_lower Rule.twos_boundary Rule.three_needed Rule.ten_unique
-- Optima over all rules.
#assert_std_axioms cyclic_rule linear_rule parity_rule cyclic_wasserstein Exact.optimum
#assert_std_axioms Optimum.mean Optimum.transport_lower optimum_divisible optimum_even
#assert_std_axioms optimum_four_recipients optimum_nine optimum_ten ten_unique optimum_four_units
#assert_std_axioms sixTargets optimum_six
-- Symmetry, certificates and the table.
#assert_std_axioms route_iff Rule.reordered relabel_back relabel_forth perm_relabel
#assert_std_axioms Rule.average_close Rule.average_bound splits_complete demands_complete shape_complete
#assert_std_axioms sweep_sound dual_sound lower_sound tally_sound upper_sound certified_optimum
#assert_std_axioms Cell.sound Row.sound table_size table_optimum Rule.universal table_end three_needed_four
#assert_std_axioms units_needed twos_universal
