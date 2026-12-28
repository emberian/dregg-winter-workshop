-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaJoint

/-!
# Comparing the public words of the candidate joint span

The receiver must obtain the public words from a checked proof of this
entry and reconstruct the opening independently. These comparisons do
not approve a settlement, install a predecessor, authenticate a history
or select a Flow policy. A raw V3 receipt cannot pass the comparison.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint.Caller

set_option autoImplicit false

def frame (s : Settled) (x : Opening) : List Word :=
  s.words ++ (Keep.keccakDg (jointBytes s x)).words

def checkFrame (s : Settled) (x : Opening) (publicWords : List Word) : Bool :=
  decide (publicWords = frame s x)

theorem checkFrame_iff {s : Settled} {x : Opening} {ws : List Word} :
    checkFrame s x ws = true ↔ ws = frame s x := by simp [checkFrame]

theorem frame_length (s : Settled) (x : Opening) : (frame s x).length = 36 := by
  rw [frame, List.length_append, s.words_length]
  rfl

theorem split_frame {s : Settled} {x : Opening} {ws : List Word}
    (h : checkFrame s x ws = true) :
    ws.take 32 = s.words ∧ ws.drop 32 = (Keep.keccakDg (jointBytes s x)).words := by
  rw [checkFrame_iff.mp h, frame, ← s.words_length, List.take_left, List.drop_left]
  exact ⟨rfl, rfl⟩

private theorem digest_eq {x y : Dg} (h : x.words = y.words) : x = y :=
  congrArg (fun ws : List Word => dgAt ws 0) h

/-- When the receiver and the producer agree on the 36 public words
the two openings agree, or there is an explicit Keccak collision. -/
theorem compared {s t : Settled} {x y : Opening} (h : checkFrame t y (frame s x) = true) :
    s.words = t.words ∧ (s = t ∧ x = y ∨ Keep.Clash (jointBytes s x) (jointBytes t y)) := by
  obtain ⟨a, b⟩ := List.append_inj (checkFrame_iff.mp h) (by rw [s.words_length, t.words_length])
  refine ⟨a, ?_⟩
  by_cases same : jointBytes s x = jointBytes t y
  · exact .inl (same_bytes same)
  · exact .inr ⟨same, digest_eq b⟩

/-- The range comparison uses the child instance, physical parts and
rows supplied by the history checker. A zero proved committee selects
the existing entries-only branch and does not identify the prior committee. -/
def checkRange (s : Settled) (x : Opening) (ws : List Word) (child : Dg)
    (ps : List Part) (read : Nat → Option Row) : Bool :=
  checkFrame s x ws && rangeOK s x child ps read &&
    decide (x.raw.toNat ≤ x.first.toNat ∧
      (x.mode = 1#64 → x.sealLog ≠ 0#64 ∧ x.encryption ≠ Dg.zero) ∧
      (s.committee ≠ Dg.zero → s.committee = x.committee))

theorem checkRange_iff {s : Settled} {x : Opening} {ws : List Word} {child : Dg}
    {ps : List Part} {read : Nat → Option Row} :
    checkRange s x ws child ps read = true ↔
      ws = frame s x ∧ rangeOK s x child ps read = true ∧ x.raw.toNat ≤ x.first.toNat ∧
      (x.mode = 1#64 → x.sealLog ≠ 0#64 ∧ x.encryption ≠ Dg.zero) ∧
      (s.committee ≠ Dg.zero → s.committee = x.committee) := by
  simp only [checkRange, Bool.and_eq_true, checkFrame_iff, decide_eq_true_eq, and_assoc]

#tooth accepts_own_frame : ∀ s x, checkFrame s x (frame s x) = true :=
  fun _ _ => checkFrame_iff.mpr rfl

#tooth rejects_v3 : ∀ s x (t : Settled), checkFrame s x t.words = false := by
  intro s x t
  apply Bool.eq_false_iff.mpr
  intro ok
  have len := congrArg List.length (checkFrame_iff.mp ok)
  rw [t.words_length, frame_length] at len
  contradiction

#tooth rejects_extra : ∀ s x w, checkFrame s x (frame s x ++ [w]) = false := by
  intro s x w
  apply Bool.eq_false_iff.mpr
  intro ok
  have len := congrArg List.length (checkFrame_iff.mp ok)
  simp at len

#tooth rejects_changed_public_word : ∀ (s : Settled) (x : Opening) (ws : List Word) (i : Nat),
    ws[i]? ≠ (frame s x)[i]? → checkFrame s x ws = false := by
  intro s x ws i ne
  exact Bool.eq_false_iff.mpr fun ok => ne (congrArg (fun w : List Word => w[i]?) (checkFrame_iff.mp ok))

#tooth rejects_wrong_child : ∀ (s : Settled) (x : Opening) ws child ps read, x.installed ≠ child →
    checkRange s x ws child ps read = false := by
  intro s x ws child ps read ne
  exact Bool.eq_false_iff.mpr fun ok => ne (exact_cut (checkRange_iff.mp ok).2.1).2.1

#tooth rejects_wrong_committee : ∀ (s : Settled) (x : Opening) ws child ps read, s.committee ≠ Dg.zero →
    s.committee ≠ x.committee → checkRange s x ws child ps read = false := by
  intro s x ws child ps read signed ne
  exact Bool.eq_false_iff.mpr fun ok => ne ((checkRange_iff.mp ok).2.2.2.2 signed)

#assert_std_axioms checkFrame_iff frame_length split_frame compared checkRange_iff

end PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint.Caller
