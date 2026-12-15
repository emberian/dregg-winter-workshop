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

/-- First three rows match the expansion experiment at 18 grinding bits.
The last three keep the query counts and cut the nonce search. The rate
cap in Row.shapeOk still applies to the production parameter table. -/
def quarterResearchRows : List Row :=
  [ ⟨20, .qrom128, 10, [6], 8, 18, 34469, 4711, 1033326, 52⟩,
    ⟨20, .qrom128, 11, [6], 8, 18, 24379, 6999, 2181625, 48⟩,
    ⟨20, .qrom128, 12, [6], 8, 18, 17241, 34947, 15452864, 44⟩,
    { evmJoinSplit with powBits := 16 },
    ⟨20, .qrom128, 11, [6], 8, 8, 24379, 6999, 2181625, 48⟩,
    ⟨20, .qrom128, 12, [6], 8, 8, 17241, 34947, 15452864, 44⟩ ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem quarterResearchChecks : quarterResearchRows.all (fun r =>
    r.shape.proximity.isSome && r.levelOk && r.tight &&
    decide (3 + r.shape.wordVars ≤ 256)) = true := by decide +kernel

theorem quarterResearchOpening (r : Row) (hr : r ∈ quarterResearchRows) :
    r.OpeningSound ∧ r.soundness ≤ Frac.twoNeg 128 := by
  have h := List.all_eq_true.mp quarterResearchChecks r hr
  simp only [Row.levelOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Row.openingSound_of_bounds h.1.1.2.1 h.2, h.1.1.2.2⟩

#assert_std_axioms quarterResearchOpening

end Dsig.ConcreteSecurity.BinPcsPlan
