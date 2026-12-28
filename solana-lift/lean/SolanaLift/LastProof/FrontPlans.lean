-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Front
import SolanaLift.LastProof.Cuts

/-!
# The first five sections of the cut programs

Check the address bounds once per plan with room for the optional
24-byte message. Validate the five sections against the emitter with
a symbolic circuit name, cap address and optional column positions.
-/

namespace SolanaLift.LastProof.Front

open RowsSpec

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

private def tight (p : Plan) : Bool :=
  decide (5 ≤ p.k) && (decide (p.k ≤ 19) && (decide (p.nch ≤ 12) &&
    (decide (capBytes p < 2 ^ 32) && (decide (proofAt + p.cellsAt + 144 * p.n + 24 + p.bytes + 24 < 2 ^ 64) &&
    (decide (rowsAddr p + 24 * (4 * p.k + 20) ≤ 2 ^ 64) && (decide (colAddr p + 24 ≤ 2 ^ 64) &&
    (decide (readsAddr p + 24 * (2 * (p.k + 5) + 7) + 24 ≤ 2 ^ 64) &&
    decide (wiresAddr p + 24 * ((p.nch + 1) * p.k + 4 * p.nch) + 24 ≤ 2 ^ 64))))))))

private theorem checks : [plan9, plan10, plan17, plan18, plan19].all tight = true := by decide +kernel

private theorem address {a c b d : Nat} (h : d ≤ b + 24) (hmax : a + b + c + 24 ≤ 2 ^ 64) :
    a + d + c ≤ 2 ^ 64 := by omega

theorem dimensions (p : Plan) (hp : MultiPlan p) : Layout p := by
  obtain ⟨q, hq, he⟩ := hp
  have ok := List.all_eq_true.mp checks q hq
  simp only [tight, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ok
  rw [he]
  let r := {q with cols := p.cols}
  have hs : r.hashBytes ≤ q.hashBytes + 24 := by
    change Plan.fe * (6 * (q.k + 5) + 5 * 6 + Plan.hashReads + (if p.cols.isSome then 1 else 0)) ≤ q.hashBytes + 24
    unfold Plan.hashBytes Plan.fe
    split <;> split <;> omega
  have hr : r.readsAt ≤ q.readsAt + 24 := by
    change q.hashAt + r.hashBytes ≤ q.hashAt + q.hashBytes + 24
    omega
  have hw : r.wiresAt ≤ q.wiresAt + 24 := by
    change r.readsAt + 2 * Plan.fe * (q.k + 5) + 7 * Plan.fe ≤ q.readsAt + 2 * Plan.fe * (q.k + 5) + 7 * Plan.fe + 24
    omega
  have hb : r.bytes ≤ q.bytes + 24 := by
    let rs := ((List.range q.rounds.length).map q.roundBytes).sum
    have e : r.roundBytes = q.roundBytes := by funext i; rfl
    unfold Plan.bytes Plan.roundAt
    rw [e]
    have a : r.openAt ≤ q.openAt + 24 := by
      change r.wiresAt + (q.nch + 1) * Plan.fe * q.k + 4 * q.nch * Plan.fe ≤
        q.wiresAt + (q.nch + 1) * Plan.fe * q.k + 4 * q.nch * Plan.fe + 24
      omega
    change r.openAt + rs + 2 * Plan.fe * q.fin ≤ q.openAt + rs + 2 * Plan.fe * q.fin + 24
    omega
  refine ⟨h1,h2,h3,h4,?_,h6,h7,?_,?_⟩
  · change proofAt + q.cellsAt + 144 * q.n + 24 + r.bytes < 2 ^ 64; omega
  · change proofAt + r.readsAt + 24 * (2 * (q.k + 5) + 7) ≤ 2 ^ 64
    exact address hr h8
  · change proofAt + r.wiresAt + 24 * ((q.nch + 1) * q.k + 4 * q.nch) ≤ 2 ^ 64
    exact address hw h9

private noncomputable def fast (p : Plan) (name : List UInt64) (size : Nat) : List Step :=
  (CutTrace.rev ((CutTrace.Fast.mainG p name size).run { marks := false, partsAt := fParts p }).2).steps.toList

private def Prefix (p : Plan) : Prop :=
  ∀ name size, (fast p name size).take (steps p name).length = steps p name

private def withRows (q : Plan) (x y : Nat) : Plan := {q with cols := some (x,y)}

section
set_option maxRecDepth 20000
set_option maxHeartbeats 180000

private theorem pre9 (name : List UInt64) (size : Nat) :
    (fast plan9 name size).take (steps plan9 name).length = steps plan9 name := by kernel_rfl

private theorem pre9Cols (x y : Nat) (name : List UInt64) (size : Nat) :
    (fast (withRows plan9 x y) name size).take (steps (withRows plan9 x y) name).length =
      steps (withRows plan9 x y) name := by kernel_rfl

private theorem pre10 (name : List UInt64) (size : Nat) :
    (fast plan10 name size).take (steps plan10 name).length = steps plan10 name := by kernel_rfl

private theorem pre10Cols (x y : Nat) (name : List UInt64) (size : Nat) :
    (fast (withRows plan10 x y) name size).take (steps (withRows plan10 x y) name).length =
      steps (withRows plan10 x y) name := by kernel_rfl

private theorem pre17 (name : List UInt64) (size : Nat) :
    (fast plan17 name size).take (steps plan17 name).length = steps plan17 name := by kernel_rfl

private theorem pre17Cols (x y : Nat) (name : List UInt64) (size : Nat) :
    (fast (withRows plan17 x y) name size).take (steps (withRows plan17 x y) name).length =
      steps (withRows plan17 x y) name := by kernel_rfl

private theorem pre18 (name : List UInt64) (size : Nat) :
    (fast plan18 name size).take (steps plan18 name).length = steps plan18 name := by kernel_rfl

private theorem pre18Cols (x y : Nat) (name : List UInt64) (size : Nat) :
    (fast (withRows plan18 x y) name size).take (steps (withRows plan18 x y) name).length =
      steps (withRows plan18 x y) name := by kernel_rfl

private theorem pre19 (name : List UInt64) (size : Nat) :
    (fast plan19 name size).take (steps plan19 name).length = steps plan19 name := by kernel_rfl

private theorem pre19Cols (x y : Nat) (name : List UInt64) (size : Nat) :
    (fast (withRows plan19 x y) name size).take (steps (withRows plan19 x y) name).length =
      steps (withRows plan19 x y) name := by kernel_rfl

end

private theorem columns (q : Plan) (empty : q.cols = none) (first : Prefix q)
    (second : ∀ x y : Nat, Prefix (withRows q x y)) (cols : Option (Nat × Nat)) :
    Prefix {q with cols} := by
  rcases cols with _ | ⟨x, y⟩
  · rw [← empty]
    exact first
  · exact second x y

private theorem plans_prefix (p : Plan) (hp : MultiPlan p) : Prefix p := by
  obtain ⟨q, hq, he⟩ := hp
  rw [he]
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact columns plan9 rfl pre9 pre9Cols p.cols
  · exact columns plan10 rfl pre10 pre10Cols p.cols
  · exact columns plan17 rfl pre17 pre17Cols p.cols
  · exact columns plan18 rfl pre18 pre18Cols p.cols
  · exact columns plan19 rfl pre19 pre19Cols p.cols

theorem prefix_eq (p : Plan) (hp : MultiPlan p) (cap : ByteArray) :
    (mainSteps p cap false).take (steps p (circuitName p cap)).length = steps p (circuitName p cap) := by
  unfold mainSteps
  rw [CutTrace.build_eq]
  exact plans_prefix p hp (circuitName p cap) rootTable.size

#assert_std_axioms SolanaLift.LastProof.Front.dimensions SolanaLift.LastProof.Front.prefix_eq

end SolanaLift.LastProof.Front
