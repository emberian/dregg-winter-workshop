import Dsig.Tactics.StdAxioms
import Coordination.DenominationsMinimax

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
