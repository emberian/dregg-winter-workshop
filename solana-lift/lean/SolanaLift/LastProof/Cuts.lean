-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.CutTrace
import SolanaLift.LastProof.CutBounds

/-!
# The verifier's cut positions and the sequence of calls

Read the very cuts recorded by `mainG`. Each non-final piece carries the
byte count that `inCalls` saves after it and restores before the next one.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

/-- The chunked schedules, instantiated with the circuit's column rows. -/
def MultiPlan (p : Plan) : Prop :=
  ∃ q ∈ [plan9, plan10, plan17, plan18, plan19], p = { q with cols := p.cols }

/-- The non-final pieces of the emitted verifier. -/
def pieces (p : Plan) (cap : ByteArray) : List (List Step × Nat) :=
  let b := (built p cap false).2
  let starts := 0 :: b.cuts.toList.map Prod.fst
  (starts.zip b.cuts.toList).map fun (s, c) => ((b.steps.toList.drop s).take (c.1 - s), c.2 - heap)

/-- The final piece. It has no successor and saves no heap. -/
def lastPiece (p : Plan) (cap : ByteArray) : List Step :=
  let b := (built p cap false).2
  let starts := 0 :: b.cuts.toList.map Prod.fst
  let s := starts.getLast?.getD 0
  (b.steps.toList.drop s).take (b.steps.size - s)

def pieceCodes (p : Plan) (cap : ByteArray) : List (Code × Nat) :=
  (pieces p cap).map fun x => (.all (x.1.map Step.code), x.2)

def savedSize (p : Plan) (cap : ByteArray) : Nat :=
  (built p cap false).2.cuts.foldl (fun m c => max m (c.2 - heap)) 0

/-- The cut count determines the invocation bytes, skipping byte two (close). -/
private def orderedCuts (cs : List (Nat × Nat)) : Bool :=
  match cs with
  | [_] => true
  | [c, d] => c.1 ≤ d.1
  | _ => false

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem plans_audited (p : Plan) (cap : ByteArray) (hp : MultiPlan p) :
    (orderedCuts (built p cap false).2.cuts.toList &&
      (pieces p cap).length == p.cuts.length &&
      SavedBound.audit p [] (pieces p cap)) = true := by
  obtain ⟨q, hq, eq⟩ := hp
  unfold pieces
  rw [CutTrace.build_eq, eq]
  generalize p.cols = cols
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> rcases cols with _ | ⟨l, r⟩ <;> kernel_rfl

private theorem plans_ordered (p : Plan) (cap : ByteArray) (hp : MultiPlan p) :
    orderedCuts (built p cap false).2.cuts.toList = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (plans_audited p cap hp)).1).1

/-- There is exactly one non-final call for every cut in the selected plan. -/
theorem pieces_length (p : Plan) (cap : ByteArray) (hp : MultiPlan p) :
    (pieces p cap).length = p.cuts.length :=
  eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (plans_audited p cap hp)).1).2

/-- Every known element and word survives the cut after this prefix. -/
theorem pieces_saved (p : Plan) (cap : ByteArray) (hp : MultiPlan p) (I : Bytes) :
    ∀ done steps count rest, pieces p cap = done ++ (steps, count) :: rest →
      SavedBound count (runV (envOf p cap false) I ((done.map Prod.fst).flatten ++ steps) (initV I)) := by
  intro done steps count rest h
  have a := (Bool.and_eq_true_iff.mp (plans_audited p cap hp)).2
  rw [h] at a
  exact SavedBound.of_audit (envOf p cap false) I done steps rest a

/-- The code at entry is the dispatcher applied to precisely these slices. -/
theorem verifier_first (p : Plan) (cap : ByteArray) (hp : MultiPlan p) :
    (verifier p cap).functions[0]? = some (.seq (inCalls (circuitName p cap) statementBytes (savedSize p cap)
      (pieceCodes p cap) (.all ((lastPiece p cap).map Step.code)) false) [movi r0 0]) := by
  have h := plans_ordered p cap hp
  unfold pieceCodes pieces lastPiece savedSize
  unfold built at h ⊢
  dsimp only [verifier]
  generalize (mainG p (circuitName p cap) rootTable.size).run { marks := false, partsAt := fParts p } = R at h ⊢
  obtain ⟨⟨qs, ends⟩, b⟩ := R
  have hc : b.cuts.isEmpty ≠ true := by
    intro hc
    have e : b.cuts.toList = [] := by simpa using hc
    simp [e, orderedCuts] at h
  dsimp only
  rw [ite_eq_right hc, List.map_map]
  rfl

theorem pieces_flatten (p : Plan) (cap : ByteArray) (hp : MultiPlan p) :
    ((pieces p cap).map Prod.fst).flatten ++ lastPiece p cap = mainSteps p cap false := by
  have h := plans_ordered p cap hp
  unfold pieces lastPiece mainSteps
  generalize (built p cap false).2 = b at h ⊢
  dsimp only
  generalize b.cuts.toList = cs at h ⊢
  unfold orderedCuts at h
  split at h
  · simp [List.take_of_length_le]
  · rename_i c d
    have le : c.1 ≤ d.1 := of_decide_eq_true h
    have hd : b.steps.toList.drop d.1 = (b.steps.toList.drop c.1).drop (d.1 - c.1) := by
      rw [List.drop_drop, Nat.add_sub_of_le le]
    simp [List.take_of_length_le, List.append_assoc]
    rw [hd, List.take_append_drop, List.take_append_drop]
  · contradiction

#assert_std_axioms SolanaLift.LastProof.pieces_length SolanaLift.LastProof.pieces_saved
  SolanaLift.LastProof.verifier_first SolanaLift.LastProof.pieces_flatten

end SolanaLift.LastProof
