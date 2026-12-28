-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonMasks

/-! # The installed stack encoding preserves kind and one-key match depth -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall.Text (streamByte streamBytes)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

variable {cell : Nat} {m : Heap} {sp : SpongeRel} {V : Val} {x y : SRec}


def frame (k prev cursor : Word) := (k ^^^ (prev <<< 2)) ^^^ (cursor <<< 10)
def frameKind (a : Word) := a <<< 62 >>> 62
def framePrev (a : Word) := a >>> 2 <<< 56 >>> 56

private theorem leftXor (a b : Word) (n : Nat) :
    (a ^^^ b) <<< n = (a <<< n) ^^^ (b <<< n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  by_cases h : i < n <;> simp [h]

private theorem rightXor (a b : Word) (n : Nat) :
    (a ^^^ b) >>> n = (a >>> n) ^^^ (b >>> n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

/-- The index may have any bit pattern. It has no influence on either of
the two low fields used for object lookup. -/
theorem frame_fields {k prev : Word} (cursor : Word)
    (kind : k = 1#64 ∨ k = 2#64) (matchDepth : prev = 0#64 ∨ prev = 1#64) :
    frameKind (frame k prev cursor) = k ∧ framePrev (frame k prev cursor) = prev := by
  have low : (cursor <<< 10) <<< 62 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp
  have mid : (cursor <<< 10) >>> 2 <<< 56 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h : i < 56
    · simp [BitVec.getLsbD_shiftLeft, h]
    · simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, h,
        show 2 + (i - 56) < 10 by omega]
  unfold frameKind framePrev frame
  rw [leftXor, low, rightXor _ _ 2, leftXor _ _ 56, mid]
  rcases kind with rfl|rfl <;> rcases matchDepth with rfl|rfl <;> decide

theorem Wiring.top (w : Wiring cell m sp x y V) (full : cur x 3 ≠ 0#64) :
    (V 280, V 281) = m (cur x 2) ∧ V 283 = frameKind (V 280) ∧
    V 286 = framePrev (V 280) ∧ V 287 = V 280 >>> 10 := by
  have i2 : V 4 = cur x 2 := w.carry 2 (by decide)
  have i3 : V 5 = cur x 3 := w.carry 3 (by decide)
  have h277 :
      bit V 277 = decide (V 5 ≠ 0#64) ∧
      bit V 278 = (bit V 35 && bit V 277) ∧
      bit V 279 = (bit V 24 && bit V 278) ∧
      (bit V 279 = true → (V 280, V 281) = m (V 4)) ∧
      V 282 = V 280 <<< 62 ∧
      V 283 = V 282 >>> 62 ∧
      V 284 = V 280 >>> 2 ∧
      V 285 = V 284 <<< 56 ∧
      V 286 = V 285 >>> 56 ∧
      V 287 = V 280 >>> 10 ∧ True :=
    ((w.source.drop 249).take 10).equations
  obtain ⟨e277, e278, e279, e280, e282, e283, e284, e285, e286, e287, _⟩ := h277
  have read := e280 (by simp [e279, w.guard, e278, w.live, e277, i3, full])
  rw [i2] at read
  exact ⟨read, by rw [e283, e282]; rfl, by rw [e286, e285, e284]; rfl, e287⟩

#assert_std_axioms frame_fields Wiring.top
#print axioms frame_fields
#print axioms Wiring.top
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
