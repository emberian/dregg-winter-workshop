-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonFrames
import PanZk.Zkvm.PublicHttpsJsonBranches

/-! # Stack and match updates on the logged child of the installed scanner -/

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


structure StackStep (m : Heap) (x y : SRec) (V : Val) : Prop where
  push : bit V 326 = (bit V 307 || bit V 308)
  pop : bit V 659 = ((bit V 332 || bit V 350) || (bit V 583 || bit V 584))
  bump : bit V 600 = (bit V 582 && decide (V 283 = 2#64))
  pushed : bit V 326 = true → m (V 328) =
    (frame (if bit V 307 then 1#64 else 2#64) (cur x 4) 0#64, cur x 2)
  bumped : bit V 600 = true →
    m (V 607) = (frame 2#64 (V 286) (V 287 + 1#64), V 281)
  ptr : cur y 2 = if bit V 326 then V 328 else if bit V 659 then V 281
    else if bit V 600 then V 607 else cur x 2
  depth : cur y 3 = if bit V 326 then cur x 3 + 1#64
    else if bit V 659 then cur x 3 - 1#64 else cur x 3
  matched : cur y 4 = if bit V 352 then (if bit V 370 then cur x 4 + 1#64 else cur x 4)
    else if bit V 409 then (if bit V 435 then cur x 4 + 1#64 else cur x 4)
    else if bit V 659 || bit V 582 then V 286 else cur x 4

theorem Wiring.stack (w : Wiring cell m sp x y V) : StackStep m x y V := by
  obtain ⟨_, z, o, t, _⟩ := w.literals
  have out : cur y 2 = V 722 ∧ cur y 3 = V 725 ∧ cur y 4 = V 731 := by
    unfold cur; rw [w.out]; exact ⟨rfl,rfl,rfl⟩
  have i2 : V 4 = cur x 2 := w.carry 2 (by decide)
  have i3 : V 5 = cur x 3 := w.carry 3 (by decide)
  have i4 : V 6 = cur x 4 := w.carry 4 (by decide)
  have h317 :
      V 317 = V 6 <<< 2 ∧
      V 318 = V 25 <<< 10 ∧
      V 319 = V 26 ^^^ V 317 ∧
      V 320 = V 319 ^^^ V 318 ∧
      V 321 = V 6 <<< 2 ∧
      V 322 = V 25 <<< 10 ∧
      V 323 = V 27 ^^^ V 321 ∧
      V 324 = V 323 ^^^ V 322 ∧
      V 325 = (if bit V 307 then V 320 else V 324) ∧
      bit V 326 = (bit V 307 || bit V 308) ∧
      bit V 327 = (bit V 24 && bit V 326) ∧
      (bit V 327 = true → m (V 328) = (V 325, V 4)) ∧ True :=
    ((w.source.drop 289).take 12).equations
  obtain ⟨e317, e318, e319, e320, e321, e322, e323, e324, e325, e326, e327, e328, _⟩ := h317
  have h343 :
      V 343 = V 283 ^^^ V 27 ∧
      bit V 344 = decide (V 343 = 0#64) ∧ True :=
    ((w.source.drop 317).take 2).equations
  obtain ⟨e343, e344, _⟩ := h343
  have h361 :
      V 361 = V 6 + V 26 ∧ True :=
    ((w.source.drop 338).take 1).equations
  obtain ⟨e361, _⟩ := h361
  have h600 :
      bit V 600 = (bit V 582 && bit V 344) ∧
      V 601 = V 287 + V 26 ∧
      V 602 = V 286 <<< 2 ∧
      V 603 = V 601 <<< 10 ∧
      V 604 = V 27 ^^^ V 602 ∧
      V 605 = V 604 ^^^ V 603 ∧
      bit V 606 = (bit V 24 && bit V 600) ∧
      (bit V 606 = true → m (V 607) = (V 605, V 281)) ∧ True :=
    ((w.source.drop 586).take 8).equations
  obtain ⟨e600, e601, e602, e603, e604, e605, e606, e607, _⟩ := h600
  have h613 :
      bit V 613 = (bit V 332 || bit V 350) ∧
      bit V 614 = (bit V 371 || bit V 439) ∧
      bit V 615 = (bit V 583 || bit V 584) ∧ True :=
    ((w.source.drop 600).take 3).equations
  obtain ⟨e613, e614, e615, _⟩ := h613
  have h659 :
      bit V 659 = (bit V 613 || bit V 615) ∧
      V 660 = V 5 - V 26 ∧ True :=
    ((w.source.drop 643).take 2).equations
  obtain ⟨e659, e660, _⟩ := h659
  have h720 :
      V 720 = (if bit V 600 then V 607 else V 4) ∧
      V 721 = (if bit V 659 then V 281 else V 720) ∧
      V 722 = (if bit V 326 then V 328 else V 721) ∧
      V 723 = V 5 + V 26 ∧
      V 724 = (if bit V 659 then V 660 else V 5) ∧
      V 725 = (if bit V 326 then V 723 else V 724) ∧
      bit V 726 = (bit V 659 || bit V 582) ∧
      V 727 = (if bit V 370 then V 361 else V 6) ∧
      V 728 = (if bit V 435 then V 361 else V 6) ∧
      V 729 = (if bit V 726 then V 286 else V 6) ∧
      V 730 = (if bit V 409 then V 728 else V 729) ∧
      V 731 = (if bit V 352 then V 727 else V 730) ∧ True :=
    ((w.source.drop 702).take 12).equations
  obtain ⟨e720, e721, e722, e723, e724, e725, e726, e727, e728, e729, e730, e731, _⟩ := h720
  constructor
  · exact e326
  · rw [e659, e613, e615]
  · simp only [e600, e344, e343, t, BitVec.xor_eq_zero_iff]
  · intro push
    rw [e328 (by rw [e327, w.guard, push]; rfl), e325, e320, e319, e318, e317,
      e324, e323, e322, e321, i2, i4, z, o, t]
    split <;> rfl
  · intro bump
    rw [e607 (by rw [e606, w.guard, bump]; rfl), e605, e604, e603, e602, e601, t, o]
    rfl
  · rw [out.1, e722, e721, e720, i2]
  · rw [out.2.1, e725, e724, e723, e660, i3, o]
  · rw [out.2.2, e731, e730, e729, e728, e727, e726, e361, i4, o]

#assert_std_axioms Wiring.stack
#print axioms Wiring.stack
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
