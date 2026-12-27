-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.OpeningResult

/-!
# The two saved values through the weight calculation

Inspect the write destinations of each step between the opening and the
final multiplication, including the body of the auxiliary hash function.
The body may reuse the opening's temporary tables. Its writes must miss
both the folded claim and the last polynomial evaluation.
-/

namespace SolanaLift.LastProof.OpeningRun
open SolanaLift.Asm
open Sections (beforeLast claimSteps openingSteps claimState pubAt sentAddr)
open Front (claim)

set_option autoImplicit false

def decoded (p : Plan) (cap : ByteArray) (I : Bytes) : Prop :=
  Opening.accepts p OracleView.roots (oracle p I 0) (OracleView.weight p (circuitName p cap) I)
    (OracleView.value p (circuitName p cap) I) (trOf p cap I) = true

namespace ClosingFrame

def away (c s d n : Nat) : Bool :=
  decide (c + 24 ≤ d) && (decide (s + 24 ≤ d) || decide (d + n ≤ s))

/-- Reject unrecognized writes, including nested calls. -/
def flat (c s : Nat) : Step → Bool
  | .op _ d .. | .number d _ | .copy d _ | .dot d .. | .eqPowers d .. => away c s d 24
  | .shift _ d .. => away c s d 48
  | .eqTable d _ n => away c s d (24 * 2 ^ n)
  | _ => false

def safe (c s : Nat) : Step → Bool
  | .part _ body => body.all (flat c s)
  | st => flat c s st

def throughOpening (p : Plan) (name : List UInt64) : List Step :=
  Sections.steps p name ++ claimSteps p ++ openingSteps p

def checks (p : Plan) (name : List UInt64) (l : List Step) : Bool :=
  let n := (throughOpening p name).length
  decide (n + 3 ≤ l.length) &&
    ((l.take (l.length - 3)).drop n).all (safe claim (Sections.EndCheck.sent p))

noncomputable def fast (p : Plan) (name : List UInt64) : List Step :=
  (CutTrace.rev ((CutTrace.Fast.mainG p name rootTable.size).run
    { marks := false, partsAt := fParts p }).2).steps.toList

set_option maxRecDepth 35000 in
set_option maxHeartbeats 600000 in
/-- The check is computed in the kernel with an arbitrary circuit name.
Column offsets are parameters, so both sides of the optional columns
branch are covered. The cut vectors are those of each shipped plan. -/
theorem checked_columns (p : Plan) (hp : p ∈ plans) (cols : Option (Nat × Nat)) (name : List UInt64) :
    let q := {p with cols}
    checks q name (fast q name) = true := by
  dsimp only
  simp only [plans, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases cols with _ | ⟨x, y⟩ <;> kernel_rfl

private theorem fast_eq (p : Plan) (cap : ByteArray) :
    mainSteps p cap false = fast p (circuitName p cap) := by
  unfold mainSteps fast
  rw [CutTrace.build_eq]
  rfl

attribute [local irreducible] checks

/-- A listed program with its original cuts and arbitrary column locations. -/
def Listed (p : Plan) : Prop :=
  ∃ q ∈ plans, p = {q with cols := p.cols}

theorem listed_columns (p : Plan) (hp : p ∈ plans) (cols : Option (Nat × Nat)) :
    Listed {p with cols} := ⟨p, hp, rfl⟩

theorem checked (p : Plan) (hp : Listed p) (cap : ByteArray) :
    checks p (circuitName p cap) (mainSteps p cap false) = true := by
  rw [fast_eq]
  obtain ⟨q, hq, he⟩ := hp
  rw [he]
  exact checked_columns q hq p.cols _

private theorem away_at {c s x d n : Nat} (hx : x = c ∨ x = s) (h : away c s d n = true) :
    x + 24 ≤ d ∨ d + n ≤ x := by
  simp only [away, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  omega

private theorem table_at (σ : VSt) {n d x : Nat} (f : Nat → Dsig.LastProof.Ext.Ext)
    (h : x + 24 ≤ d ∨ d + 24 * n ≤ x) : (σ.putMany d n f).elts x = σ.elts x := by
  simp only [VSt.putMany]
  rw [ite_eq_right (by omega), ite_eq_left h]

private theorem flat_at (E : Env) (I : Bytes) {c s x : Nat} (hx : x = c ∨ x = s)
    (st : Step) (h : flat c s st = true) (σ : VSt) :
    (Step.val1 E I st σ).elts x = σ.elts x := by
  cases st <;> simp only [flat, Bool.false_eq_true] at h
  all_goals
    have apart := away_at hx h
    simp only [Step.val1]
    first
    | (rw [VSt.put_far _ _ apart]; try rfl)
    | (rw [table_at _ _ apart]; try rfl)
    | (rw [VSt.put_far _ _ (by omega), VSt.put_far _ _ (by omega)]; try rfl)

private theorem fold_at {sv : Step → VSt → VSt} {test : Step → Bool} {x : Nat}
    (step : ∀ st, test st = true → ∀ σ, (sv st σ).elts x = σ.elts x)
    (l : List Step) (h : l.all test = true) (σ : VSt) : (runS sv l σ).elts x = σ.elts x := by
  induction l generalizing σ with
  | nil => rfl
  | cons st l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [runS_cons, ih h.2, step st h.1]

private theorem safe_at (E : Env) (I : Bytes) {c s x : Nat} (hx : x = c ∨ x = s)
    (st : Step) (h : safe c s st = true) (σ : VSt) :
    (Step.val E I st σ).elts x = σ.elts x := by
  cases st with
  | part _ body => exact fold_at (flat_at E I hx) body h σ
  | _ =>
    simp only [safe] at h
    exact flat_at E I hx _ h σ

def between (p : Plan) (cap : ByteArray) : List Step :=
  (beforeLast p cap).drop (throughOpening p (circuitName p cap)).length

theorem layout (p : Plan) (hp : Listed p) : Front.Layout p := by
  obtain ⟨q, hq, he⟩ := hp
  have hs : q ∈ [plan6, plan7, plan8] ++ [plan9, plan10, plan17, plan18, plan19] := hq
  rcases List.mem_append.mp hs with h | h
  · rw [he]
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl
    · cases p.cols with
      | none => exact Sections.single_layout plan6 (by simp)
      | some _ =>
        change Front.Layout {plan6 with cols := some (0,0)}
        unfold Front.Layout
        decide +kernel
    · cases p.cols with
      | none => exact Sections.single_layout plan7 (by simp)
      | some _ =>
        change Front.Layout {plan7 with cols := some (0,0)}
        unfold Front.Layout
        decide +kernel
    · cases p.cols with
      | none => exact Sections.single_layout plan8 (by simp)
      | some _ =>
        change Front.Layout {plan8 with cols := some (0,0)}
        unfold Front.Layout
        decide +kernel
  · exact Front.dimensions p ⟨q, h, he⟩

attribute [local irreducible] mainSteps beforeLast sentAddr claimState

/-- The checked destination bounds refer to exactly the part of the
production run that follows the last table read and precedes the test. -/
theorem split_at (p : Plan) (hp : Listed p) (cap : ByteArray) :
    beforeLast p cap = throughOpening p (circuitName p cap) ++ between p cap ∧
    (between p cap).all (safe claim (sentAddr p cap)) = true := by
  have h := checked p hp cap
  simp only [checks, Bool.and_eq_true, decide_eq_true_eq] at h
  let l := throughOpening p (circuitName p cap)
  have fit : l.length ≤ (mainSteps p cap false).length - 3 := Nat.le_sub_of_add_le h.1
  have hl := layout p hp
  obtain ⟨tail, he⟩ := Sections.opening_prefix p cap hl.2.2.1
  change mainSteps p cap false = l ++ tail at he
  have pre : (beforeLast p cap).take l.length = l := by
    unfold beforeLast
    rw [List.take_take]
    rw [Nat.min_eq_left fit, he, List.take_left]
  have join := List.take_append_drop l.length (beforeLast p cap)
  rw [pre] at join
  refine ⟨join.symm, ?_⟩
  rw [Sections.sentAddr_eq p cap hl]
  unfold between beforeLast
  exact h.2

theorem prefix_run (p : Plan) (hp : Listed p) (cap : ByteArray) (I : Bytes) :
    runV (envOf p cap false) I (throughOpening p (circuitName p cap)) (initV I) =
      runV (envOf p cap false) I (openingSteps p) (claimState p cap I) := by
  obtain ⟨tail, h⟩ := Sections.emitted p cap (layout p hp).2.2.1
  unfold throughOpening claimState Sections.publicState
  rw [h, List.take_left]
  simp only [runV_eq, runS_append]

theorem saved (p : Plan) (hp : Listed p) (cap : ByteArray) (I : Bytes) (x : Nat)
    (hx : x = claim ∨ x = sentAddr p cap) :
    (beforeClose p cap I).elts x =
      (runV (envOf p cap false) I (openingSteps p) (claimState p cap I)).elts x := by
  obtain ⟨split, valid⟩ := split_at p hp cap
  unfold beforeClose
  rw [split, ← prefix_run p hp cap I, runV_eq, runS_append, fold_at (safe_at _ _ hx) _ valid]
  rfl

end ClosingFrame

attribute [local irreducible] beforeClose runV claimState sentAddr

/-- The frame is unchanged when the optional columns are enabled. -/
theorem closing_frame_columns (q : Plan) (hq : q ∈ plans) (cols : Option (Nat × Nat))
    (cap : ByteArray) (I : Bytes) :
    let p := {q with cols}
    (beforeClose p cap I).elts (sentAddr p cap) =
      (runV (envOf p cap false) I (openingSteps p) (claimState p cap I)).elts (sentAddr p cap) ∧
    (beforeClose p cap I).elts claim =
      (runV (envOf p cap false) I (openingSteps p) (claimState p cap I)).elts claim := by
  intro p
  have hp : ClosingFrame.Listed p := ClosingFrame.listed_columns q hq cols
  exact ⟨ClosingFrame.saved p hp cap I (sentAddr p cap) (.inr rfl),
    ClosingFrame.saved p hp cap I claim (.inl rfl)⟩

/-- Neither the weight calculation nor any closing batch changes
the last polynomial value or the folded claim, on any input bytes. -/
theorem closing_frame (p : Plan) (hp : p ∈ plans) (cap : ByteArray) (I : Bytes) :
    (beforeClose p cap I).elts (sentAddr p cap) =
      (runV (envOf p cap false) I (openingSteps p) (claimState p cap I)).elts (sentAddr p cap) ∧
    (beforeClose p cap I).elts claim =
      (runV (envOf p cap false) I (openingSteps p) (claimState p cap I)).elts claim :=
  ⟨ClosingFrame.saved p ⟨p, hp, rfl⟩ cap I (sentAddr p cap) (.inr rfl),
    ClosingFrame.saved p ⟨p, hp, rfl⟩ cap I claim (.inl rfl)⟩

/-- An arithmetic write that overlaps either saved room cannot occur
in this part of the emitted verifier, even with a misaligned destination. -/
#tooth no_saved_overwrite : ∀ (p : Plan), p ∈ plans → ∀ (cap : ByteArray) (x d : Nat),
    x = claim ∨ x = sentAddr p cap → d < x + 24 → x < d + 24 → ∀ (op : FOp) (a b : Nat),
    Step.op op d a b ∉ ClosingFrame.between p cap := by
  intro p hp cap x d hx h1 h2 op a b member
  have h := List.all_eq_true.mp (ClosingFrame.split_at p ⟨p, hp, rfl⟩ cap).2 _ member
  simp only [ClosingFrame.safe, ClosingFrame.flat, ClosingFrame.away,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  omega

#assert_std_axioms SolanaLift.LastProof.OpeningRun.ClosingFrame.checked_columns
  SolanaLift.LastProof.OpeningRun.ClosingFrame.split_at SolanaLift.LastProof.OpeningRun.closing_frame
  SolanaLift.LastProof.OpeningRun.closing_frame_columns SolanaLift.LastProof.OpeningRun.no_saved_overwrite

end SolanaLift.LastProof.OpeningRun
