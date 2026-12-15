import Dsig.ConcreteSecurity.BinPcsPlan

/-! Exact opening accounting for the bandwidth-oriented d16 JoinSplit.
This instantiates the conditional BinPcs opening theorem, including its
proximity, transcript and base-fold assumptions. It does not certify the
whole JoinSplit protocol or its Rust implementation. -/

namespace Dsig.ConcreteSecurity.BinPcsPlan

def evmJoinSplit : Row :=
  ⟨20, .qrom128, 9, [6], 8, 18, 48729, 4117, 634547, 58⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem evmJoinSplit_meets : evmJoinSplit.meets = true := by decide +kernel

theorem evmJoinSplit_opening : evmJoinSplit.OpeningSound :=
  Row.openingSound_of_meets evmJoinSplit_meets

#assert_std_axioms evmJoinSplit_opening

end Dsig.ConcreteSecurity.BinPcsPlan
