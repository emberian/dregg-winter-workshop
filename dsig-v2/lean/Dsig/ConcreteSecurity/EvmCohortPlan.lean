import Dsig.ConcreteSecurity.BinPcsPlan

/-! Conditional opening bound for the CHP1 fixed-denomination experiment.
This checks the parameters asserted in dreggference-wire's cohort tests.
The assumptions of BinPcsPlan, including proximity, still apply. This
certificate covers neither the payment relation nor the Rust implementation. -/

namespace Dsig.ConcreteSecurity.BinPcsPlan

def evmCohort : Row :=
  ⟨19, .qrom128, 9, [5], 8, 18, 48729, 4117, 634547, 58⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem evmCohort_meets : evmCohort.meets = true := by decide +kernel

theorem evmCohort_opening : evmCohort.OpeningSound :=
  Row.openingSound_of_meets evmCohort_meets

#assert_std_axioms evmCohort_opening

end Dsig.ConcreteSecurity.BinPcsPlan
