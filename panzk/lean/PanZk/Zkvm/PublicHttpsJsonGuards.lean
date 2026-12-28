-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonBranches

/-! # Syntax checks enforced before the scanner logs its next call -/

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


structure Guards (m : Heap) (x : SRec) (V : Val) : Prop where
  value : atState m x 0#64 = true → currentByte m x = 123 ∨ currentByte m x = 91 ∨
    currentByte m x = 34 ∨ starts (currentByte m x) = true
  first : atState m x 1#64 = true → currentByte m x = 125 ∨ currentByte m x = 34
  later : atState m x 7#64 = true → currentByte m x = 34
  closeObj : bit V 332 = true → cur x 3 ≠ 0#64 ∧ V 283 = 1#64
  closeArr : bit V 350 = true → cur x 3 ≠ 0#64 ∧ V 283 = 2#64 ∧ V 287 = 0#64
  stack : atState m x 5#64 = true → cur x 3 ≠ 0#64
  afterValue : atState m x 5#64 = true → currentByte m x = 44 ∨
    currentByte m x = 125 ∨ currentByte m x = 93
  endObj : bit V 583 = true → V 283 = 1#64
  endArr : bit V 584 = true → V 283 = 2#64
  colon : atState m x 6#64 = true → currentByte m x = 58

theorem Wiring.guards (w : Wiring cell m sp x y V) : Guards m x V := by
  obtain ⟨_, z, one, two, _⟩ := w.literals
  have b := w.here
  have p := w.branches
  have i3 : V 5 = cur x 3 := w.carry 3 (by decide)
  have b154 : bit V 154 = decide ((V 135).toNat = 123) := w.classify.isLBrace.2
  have b157 : bit V 157 = decide ((V 135).toNat = 125) := w.classify.isRBrace.2
  have b160 : bit V 160 = decide ((V 135).toNat = 91) := w.classify.isLBrack.2
  have b163 : bit V 163 = decide ((V 135).toNat = 93) := w.classify.isRBrack.2
  have b166 : bit V 166 = decide ((V 135).toNat = 34) := w.classify.isQuote.2
  have b172 : bit V 172 = decide ((V 135).toNat = 58) := w.classify.isColon.2
  have b175 : bit V 175 = decide ((V 135).toNat = 44) := w.classify.isComma.2
  have b215 : bit V 215 = starts (V 135).toNat := w.classify.isScalarStart.2
  have h277 :
      bit V 277 = decide (V 5 ≠ 0#64) ∧ True :=
    ((w.source.drop 249).take 1).equations
  obtain ⟨e277, _⟩ := h277
  have h311 :
      bit V 311 = (bit V 154 || bit V 160) ∧
      bit V 312 = (bit V 166 || bit V 215) ∧
      bit V 313 = (bit V 311 || bit V 312) ∧
      bit V 314 = (bit V 24 && bit V 296) ∧
      bit V 315 = !bit V 313 ∧
      bit V 316 = (bit V 314 && bit V 315) ∧
      bit V 316 = false ∧ True :=
    ((w.source.drop 282).take 7).equations
  obtain ⟨e311, e312, e313, e314, e315, e316, t317, _⟩ := h311
  have h334 :
      bit V 334 = (bit V 157 || bit V 166) ∧
      bit V 335 = (bit V 24 && bit V 329) ∧
      bit V 336 = !bit V 334 ∧
      bit V 337 = (bit V 335 && bit V 336) ∧
      bit V 337 = false ∧
      bit V 338 = (bit V 24 && bit V 330) ∧
      bit V 339 = !bit V 166 ∧
      bit V 340 = (bit V 338 && bit V 339) ∧
      bit V 340 = false ∧
      V 341 = V 283 ^^^ V 26 ∧
      bit V 342 = decide (V 341 = 0#64) ∧
      V 343 = V 283 ^^^ V 27 ∧
      bit V 344 = decide (V 343 = 0#64) ∧
      bit V 345 = (bit V 277 && bit V 342) ∧
      bit V 346 = (bit V 24 && bit V 332) ∧
      bit V 347 = !bit V 345 ∧
      bit V 348 = (bit V 346 && bit V 347) ∧
      bit V 348 = false ∧ True :=
    ((w.source.drop 306).take 18).equations
  obtain ⟨e334, e335, e336, e337, t338, e338, e339, e340, t341, e341, e342, e343, e344, e345, e346, e347, e348, t349, _⟩ := h334
  have h353 :
      bit V 353 = (bit V 24 && bit V 350) ∧
      bit V 354 = (bit V 277 && bit V 344) ∧
      bit V 355 = !bit V 354 ∧
      bit V 356 = (bit V 353 && bit V 355) ∧
      bit V 356 = false ∧
      V 357 = V 287 ^^^ V 25 ∧
      bit V 358 = decide (V 357 = 0#64) ∧
      bit V 359 = !bit V 358 ∧
      bit V 360 = (bit V 353 && bit V 359) ∧
      bit V 360 = false ∧ True :=
    ((w.source.drop 328).take 10).equations
  obtain ⟨e353, e354, e355, e356, t357, e357, e358, e359, e360, t361, _⟩ := h353
  have h579 :
      bit V 579 = (bit V 24 && bit V 578) ∧
      bit V 580 = !bit V 277 ∧
      bit V 581 = (bit V 579 && bit V 580) ∧
      bit V 581 = false ∧ True :=
    ((w.source.drop 561).take 4).equations
  obtain ⟨e579, e580, e581, t582, _⟩ := h579
  have h585 :
      bit V 585 = (bit V 175 || bit V 157) ∧
      bit V 586 = (bit V 585 || bit V 163) ∧
      bit V 587 = (bit V 24 && bit V 578) ∧
      bit V 588 = !bit V 586 ∧
      bit V 589 = (bit V 587 && bit V 588) ∧
      bit V 589 = false ∧
      bit V 590 = (bit V 24 && bit V 583) ∧
      V 591 = V 283 ^^^ V 26 ∧
      bit V 592 = decide (V 591 = 0#64) ∧
      bit V 593 = !bit V 592 ∧
      bit V 594 = (bit V 590 && bit V 593) ∧
      bit V 594 = false ∧
      bit V 595 = (bit V 24 && bit V 584) ∧
      V 596 = V 283 ^^^ V 27 ∧
      bit V 597 = decide (V 596 = 0#64) ∧
      bit V 598 = !bit V 597 ∧
      bit V 599 = (bit V 595 && bit V 598) ∧
      bit V 599 = false ∧ True :=
    ((w.source.drop 568).take 18).equations
  obtain ⟨e585, e586, e587, e588, e589, t590, e590, e591, e592, e593, e594, t595, e595, e596, e597, e598, e599, t600, _⟩ := h585
  have h609 :
      bit V 609 = (bit V 24 && bit V 608) ∧
      bit V 610 = !bit V 172 ∧
      bit V 611 = (bit V 609 && bit V 610) ∧
      bit V 611 = false ∧ True :=
    ((w.source.drop 595).take 4).equations
  obtain ⟨e609, e610, e611, t612, _⟩ := h609
  constructor
  · intro h
    simp [e316, e314, w.guard, p.value, h, e315, e313, e311, e312, b154, b160, b166,
      b215, b] at t317
    grind only
  · intro h
    simp [e337, e335, w.guard, p.first, h, e336, e334, b157, b166, b] at t338
    grind only
  · intro h
    simpa [e340, e338, w.guard, p.later, h, e339, b166, b] using t341
  · intro h
    simpa [e348, e346, w.guard, h, e347, e345, e277, i3, e342, e341, one,
      BitVec.xor_eq_zero_iff] using t349
  · intro h
    have kind : cur x 3 ≠ 0#64 ∧ V 283 = 2#64 := by
      simpa [e356, e353, w.guard, h, e355, e354, e277, i3, e344, e343, two,
        BitVec.xor_eq_zero_iff] using t357
    exact ⟨kind.1, kind.2, by
      simpa [e360, e353, w.guard, h, e359, e358, e357, z, BitVec.xor_eq_zero_iff] using t361⟩
  · intro h
    simpa [e581, e579, w.guard, p.afterValue, h, e580, e277, i3] using t582
  · intro h
    simp [e589, e587, w.guard, p.afterValue, h, e588, e586, e585, b175, b157, b163, b] at t590
    grind only
  · intro h
    simpa [e594, e590, w.guard, h, e593, e592, e591, one, BitVec.xor_eq_zero_iff] using t595
  · intro h
    simpa [e599, e595, w.guard, h, e598, e597, e596, two, BitVec.xor_eq_zero_iff] using t600
  · intro h
    simpa [e611, e609, w.guard, p.colon, h, e610, b172, b] using t612

#assert_std_axioms Wiring.guards
#print axioms Wiring.guards
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
