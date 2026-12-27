-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.CheckedWeight
import SolanaLift.LastProof.ClosingClaim
import SolanaLift.LastProof.ClosingFrame
import SolanaLift.Whole.KnownRead

/-!
# The operands of the writes to the opening weight

Read the source operands at their point of use. Flatten the call to the
hashing function in exactly the same way as the defined-read check. The
kernel checks the order and kinds of the updates on the cut schedules,
including both choices for the column layout. No check reads the resulting
accumulator or the final comparison.
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist
open SolanaLift.SolanaSquared.Whole (primitiveSteps afterSteps)
open Sections (claimState openingSteps weightAddr)
open CommRingOps

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-- In emission order, a seed, coordinate factors, products added to
the weight and individual batches. Reject other writes, including partial
overlaps. The extra case is excluded by `schedule`. -/
inductive Kind where
  | seed | factor | product | batch | other
  deriving DecidableEq

abbrev Term := Kind × Ext

def update (acc : Ext) (t : Term) : Ext :=
  match t.1 with
  | .seed | .other => t.2
  | .factor => CommRingOps.mul acc t.2
  | .product | .batch => add acc t.2

def read (w : Nat) : Step → Kind × Nat × Nat
  | .copy d a => if d = w then (.seed, a, 0) else (.other, 0, 0)
  | .op .mul d a b => if d = w ∧ a = w then (.factor, b, 0) else (.other, 0, 0)
  | .op .mulAdd d a b => if d = w then (.product, a, b) else (.other, 0, 0)
  | .op .add d a b => if d = w ∧ a = w then (.batch, b, 0) else (.other, 0, 0)
  | _ => (.other, 0, 0)

def observe (s t : VSt) (w : Nat) (r : Kind × Nat × Nat) : Term :=
  (r.1, match r.1 with
    | .seed | .factor | .batch => s.val r.2.1
    | .product => CommRingOps.mul (s.val r.2.1) (s.val r.2.2)
    | .other => t.val w)

private theorem read_val (E : Env) (I : Bytes) (w : Nat) (st : Step) (s : VSt) :
    let t := Step.val1 E I st s
    update (s.val w) (observe s t w (read w st)) = t.val w := by
  cases st with
  | op o d a b =>
    cases o <;> simp only [read] <;> try rfl
    all_goals split <;> first | rfl | skip
    all_goals
      first | (rename_i h; obtain ⟨rfl, rfl⟩ := h) | subst d
      simp only [observe, update, Step.val1, VSt.val, FOp.val, VSt.put_self, Option.getD_some]
  | copy d a =>
    simp only [read]
    split
    · subst d
      simp only [observe, update, Step.val1, VSt.val, VSt.put_self, Option.getD_some]
    · rfl
  | _ => rfl

private theorem away (E : Env) (I : Bytes) (w : Nat) (st : Step) (s : VSt)
    (h : ClosingFrame.flat 0 w st = true) : (Step.val1 E I st s).val w = s.val w := by
  unfold VSt.val
  cases st <;> simp only [ClosingFrame.flat, ClosingFrame.away, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
  all_goals
    simp only [Step.val1]
    first
    | (rw [VSt.put_far _ _ h.2]; rfl)
    | (rw [VSt.put_far _ _ (by omega), VSt.put_far _ _ (by omega)]; rfl)
    | (simp only [VSt.putMany, VSt.need_elts, ite_eq_left h.2]; split <;> first | rfl | omega)

private def kinds (w : Nat) (xs : List Step) : List Kind :=
  xs.filterMap fun st => if ClosingFrame.flat 0 w st then none else some (read w st).1

noncomputable def inputs (E : Env) (I : Bytes) (w : Nat) : List Step → VSt → List Term
  | [], _ => []
  | st :: xs, s =>
    let t := Step.val1 E I st s
    let more := inputs E I w xs t
    if ClosingFrame.flat 0 w st then more else observe s t w (read w st) :: more

private theorem inputs_kinds (E : Env) (I : Bytes) (w : Nat) (xs : List Step) (s : VSt) :
    (inputs E I w xs s).map Prod.fst = kinds w xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons st xs ih =>
    cases h : ClosingFrame.flat 0 w st <;>
      simp [inputs, h, ih, kinds, observe]

private theorem inputs_val (E : Env) (I : Bytes) (w : Nat) (xs : List Step) (s : VSt) :
    (inputs E I w xs s).foldl update (s.val w) = (afterSteps E I s xs).val w := by
  induction xs generalizing s with
  | nil => rfl
  | cons st xs ih =>
    let t := Step.val1 E I st s
    change _ = (afterSteps E I t xs).val w
    rw [← ih, inputs]
    by_cases h : ClosingFrame.flat 0 w st = true
    · rw [ite_eq_left h, away E I w st s h]
    · rw [ite_eq_right h, List.foldl_cons, read_val]

private theorem flatten (E : Env) (I : Bytes) (xs : List Step) (s : VSt) :
    runV E I xs s = afterSteps E I s (primitiveSteps xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons st xs ih =>
    change runV E I xs (Step.val E I st s) = _
    rw [ih]
    unfold primitiveSteps afterSteps
    rw [List.flatMap_cons, List.foldl_append]
    cases st <;> rfl

def program (p : Plan) (cap : ByteArray) := primitiveSteps (ClosingFrame.between p cap)

noncomputable def startState (p : Plan) (cap : ByteArray) (I : Bytes) :=
  runV (envOf p cap false) I (openingSteps p) (claimState p cap I)

noncomputable def actual (p : Plan) (cap : ByteArray) (I : Bytes) :=
  inputs (envOf p cap false) I (weightAddr p cap) (program p cap) (startState p cap I)

def schedule (p : Plan) : List Kind :=
  [.seed] ++ List.replicate p.n .factor ++ List.replicate 7 .product ++ List.replicate (p.rounds.length - 1) .batch

private noncomputable def emitted (p : Plan) (name : List UInt64) :=
  let l := ClosingFrame.fast p name
  primitiveSteps ((l.take (l.length - 3)).drop (ClosingFrame.throughOpening p name).length)

set_option maxRecDepth 35000 in
set_option maxHeartbeats 1200000 in
private theorem static (q : Plan) (hq : q ∈ plans)
    (cols : Option (Nat × Nat)) (name : List UInt64) :
    let p := {q with cols}
    kinds (Sections.EndCheck.weight p) (emitted p name) = schedule p := by
  dsimp only
  simp only [plans, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases cols with _ | ⟨x, y⟩ <;> kernel_rfl

attribute [local irreducible] mainSteps runV beforeClose weightAddr

/-- The code writes the weight once for the seed, once per coordinate,
seven times to add products, and once per non-final batch. -/
theorem actual_schedule_listed {p : Plan} (hp : ClosingFrame.Listed p) (cap : ByteArray) (I : Bytes) :
    (actual p cap I).map Prod.fst = schedule p := by
  have addr : weightAddr p cap = Sections.EndCheck.weight p := by
    have lay := ClosingFrame.layout p hp
    rw [Sections.weightAddr_eq p cap lay, Sections.sentAddr_eq p cap lay]
    rfl
  have eq : program p cap = emitted p (circuitName p cap) := by
    unfold program ClosingFrame.between Sections.beforeLast emitted ClosingFrame.fast mainSteps
    rw [CutTrace.build_eq]
    rfl
  rw [actual, inputs_kinds, addr, eq]
  obtain ⟨q, hq, he⟩ := hp
  rw [he]
  exact static q hq p.cols _

theorem actual_schedule {p : Plan} (hp : MultiPlan p) (cap : ByteArray) (I : Bytes) :
    (actual p cap I).map Prod.fst = schedule p := by
  obtain ⟨q, hq, he⟩ := hp
  exact actual_schedule_listed ⟨q, List.mem_append_right [plan6, plan7, plan8] hq, he⟩ cap I

/-- The recorded operands reproduce exactly the weight used by the
machine. This identity requires no arithmetic oracle or opening check. -/
theorem actual_val_listed {p : Plan} (hp : ClosingFrame.Listed p) (cap : ByteArray) (I : Bytes) :
    (actual p cap I).foldl update ((startState p cap I).val (weightAddr p cap)) =
      (beforeClose p cap I).val (weightAddr p cap) := by
  unfold actual program beforeClose
  rw [inputs_val, (ClosingFrame.split_at p hp cap).1, run_append,
    ClosingFrame.prefix_run p hp cap I, flatten _ _ (ClosingFrame.between p cap)]
  rfl

theorem actual_val {p : Plan} (hp : MultiPlan p) (cap : ByteArray) (I : Bytes) :
    (actual p cap I).foldl update ((startState p cap I).val (weightAddr p cap)) =
      (beforeClose p cap I).val (weightAddr p cap) := by
  obtain ⟨q, hq, he⟩ := hp
  exact actual_val_listed ⟨q, List.mem_append_right [plan6, plan7, plan8] hq, he⟩ cap I

#assert_std_axioms actual_schedule_listed actual_schedule actual_val_listed actual_val

end SolanaLift.LastProof.OpeningRun.Weight
