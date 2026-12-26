import Dsig.Logic.WfsSingleRank

/-! The eight-atom example used throughout the article. -/

namespace Dsig.Logic.WfsSingleRank.Worked
open Dsig.Logic.WfsDualRank WfsVal

def program : GroundProgram :=
  ⟨8, [⟨0, [], []⟩, ⟨1, [], [0]⟩, ⟨2, [0], [1]⟩, ⟨3, [4], []⟩, ⟨4, [3], []⟩,
       ⟨5, [], [6]⟩, ⟨6, [], [5]⟩, ⟨7, [5, 2], []⟩]⟩

def answer : Array WfsVal :=
  #[trueVal, falseVal, trueVal, falseVal, falseVal, undefVal, undefVal, undefVal]

def ranks : Array Nat := #[0, 3, 4, 0, 0, 5, 5, 7]

theorem accepts :
    checkSingle program answer ranks = true ∧
    checkSingle program answer #[0, 1, 2, 0, 0, 3, 3, 4] = true ∧
    (checkSingleProfile program answer ranks).2 = 33 := by
  rw [checkSingleProfile_eq]
  decide

private theorem wrong (s : Array WfsVal) (a : Nat)
    (h : trueSet s a ≠ trueSet answer a ∨ falseSet s a ≠ falseSet answer a)
    (k : Array Nat) : checkSingle program s k = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨_, _, ht, hf⟩ := (checkSingle_exact program s).mp ⟨k, he⟩
  obtain ⟨_, _, ht', hf'⟩ := (checkSingle_exact program answer).mp ⟨_, accepts.1⟩
  exact h.elim (fun ne => ne ((ht a).trans (ht' a).symm))
    (fun ne => ne ((hf a).trans (hf' a).symm))

#tooth rejects : ∀ k,
    checkSingle program (answer.set! 3 undefVal |>.set! 4 undefVal) k = false ∧
    checkSingle program (answer.set! 3 trueVal |>.set! 4 trueVal) k = false ∧
    checkSingle program (answer.set! 5 trueVal |>.set! 6 falseVal |>.set! 7 trueVal) k = false := by
  intro k
  exact ⟨wrong _ 3 (by decide) k, wrong _ 3 (by decide) k, wrong _ 5 (by decide) k⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem canonical : canonicalRanks program = ranks := by decide

/-- An atom is true if some rule for it has a true body, false if every rule
for it has a false literal, and undefined otherwise. -/
def fittingValue (P : GroundProgram) (s : Array WfsVal) (a : Nat) : WfsVal :=
  let rules := P.rules.filter fun r => r.head == a
  if rules.any fun r => r.pos.all (trueSet s) && r.neg.all (falseSet s) then trueVal
  else if rules.all fun r => r.pos.any (falseSet s) || r.neg.any (trueSet s) then falseVal
  else undefVal

/-- All arrays of `n` truth values. -/
def valuations : Nat → List (Array WfsVal)
  | 0 => [#[]]
  | n + 1 => (valuations n).flatMap fun s => [trueVal, falseVal, undefVal].map s.push

/-- The interpretations that Fitting's operator maps to themselves. -/
def fittingFixpoints (P : GroundProgram) : List (Array WfsVal) :=
  (valuations P.numAtoms).filter fun s =>
    (List.range P.numAtoms).all fun a => decide (fittingValue P s a = trueVal ∧ trueSet s a ∨
      fittingValue P s a = falseVal ∧ falseSet s a ∨
      fittingValue P s a = undefVal ∧ !trueSet s a ∧ !falseSet s a)

set_option maxRecDepth 100000 in
/-- Nine interpretations pass the tests without the ranks, and one with them. -/
theorem fixpoints : (fittingFixpoints program).length = 9 ∧
    (fittingFixpoints program).filter (fun s => checkSingle program s ranks) = [answer] := by
  decide +kernel

/-- The sets of atoms, as bit masks, that are the least model of their own reduct. -/
def stableModels (P : GroundProgram) : List Nat :=
  (List.range (2 ^ P.numAtoms)).filter fun m =>
    (List.range P.numAtoms).all fun a => gamma P m.testBit a == m.testBit a

/-- The two stable models are `{a, c, y}` and `{a, c, x, z}`. -/
theorem stable : stableModels program =
    [2 ^ 0 + 2 ^ 2 + 2 ^ 6, 2 ^ 0 + 2 ^ 2 + 2 ^ 5 + 2 ^ 7] := by
  decide +kernel

#assert_std_axioms accepts rejects canonical fixpoints stable

end Dsig.Logic.WfsSingleRank.Worked
