-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonBranches

/-! # Parser state and string mode carried by the unique logged call -/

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


def nextState (s : Word) (V : Val) : Word :=
  if bit V 293 then s
  else if bit V 307 then 1#64
  else if bit V 308 then 2#64
  else if bit V 309 then 3#64
  else if bit V 310 then 4#64
  else if bit V 332 then 5#64
  else if bit V 333 then 3#64
  else if bit V 350 then 5#64
  else if bit V 352 then 0#64
  else if bit V 409 then 6#64
  else if bit V 411 then 5#64
  else if bit V 415 then 3#64
  else if bit V 437 then 5#64
  else if bit V 439 then 4#64
  else if bit V 582 then (if V 283 = 1#64 then 7#64 else 2#64)
  else if bit V 583 || bit V 584 then 5#64
  else 0#64

theorem Wiring.state (w : Wiring cell m sp x y V) : cur y 1 = nextState (cur x 1) V := by
  obtain ⟨_,z,o,t,a,f,g,h,i,_⟩ := w.literals
  have out : cur y 1 = V 719 := by unfold cur; rw [w.out]; rfl
  have i1 : V 3 = cur x 1 := w.carry 1 (by decide)
  have h341 :
      V 341 = V 283 ^^^ V 26 ∧
      bit V 342 = decide (V 341 = 0#64) ∧ True :=
    ((w.source.drop 315).take 2).equations
  obtain ⟨e341, e342, _⟩ := h341
  have h615 :
      bit V 615 = (bit V 583 || bit V 584) ∧ True :=
    ((w.source.drop 602).take 1).equations
  obtain ⟨e615, _⟩ := h615
  have h703 :
      V 703 = (if bit V 342 then V 32 else V 27) ∧
      V 704 = (if bit V 615 then V 30 else V 25) ∧
      V 705 = (if bit V 582 then V 703 else V 704) ∧
      V 706 = (if bit V 439 then V 29 else V 705) ∧
      V 707 = (if bit V 437 then V 30 else V 706) ∧
      V 708 = (if bit V 415 then V 28 else V 707) ∧
      V 709 = (if bit V 411 then V 30 else V 708) ∧
      V 710 = (if bit V 409 then V 31 else V 709) ∧
      V 711 = (if bit V 352 then V 25 else V 710) ∧
      V 712 = (if bit V 350 then V 30 else V 711) ∧
      V 713 = (if bit V 333 then V 28 else V 712) ∧
      V 714 = (if bit V 332 then V 30 else V 713) ∧
      V 715 = (if bit V 310 then V 29 else V 714) ∧
      V 716 = (if bit V 309 then V 28 else V 715) ∧
      V 717 = (if bit V 308 then V 27 else V 716) ∧
      V 718 = (if bit V 307 then V 26 else V 717) ∧
      V 719 = (if bit V 293 then V 3 else V 718) ∧ True :=
    ((w.source.drop 685).take 17).equations
  obtain ⟨e703, e704, e705, e706, e707, e708, e709, e710, e711, e712, e713, e714, e715, e716, e717, e718, e719, _⟩ := h703
  rw [out, e719, e718, e717, e716, e715, e714, e713, e712, e711, e710, e709, e708, e707,
    e706, e705, e704, e703, e615, e342, e341, z, o, t, a, f, g, h, i, i1]
  simp only [nextState, BitVec.xor_eq_zero_iff, decide_eq_true_eq]

def nextMode (mode : Word) (V : Val) : Word :=
  if bit V 309 then 0#64
  else if bit V 333 then 1#64
  else if bit V 415 then
    if bit V 374 then (if bit V 372 then 1#64 else 0#64)
    else if bit V 413 then (if bit V 372 then 3#64 else 2#64)
    else mode
  else mode

theorem Wiring.mode (w : Wiring cell m sp x y V) : cur y 9 = nextMode (cur x 9) V := by
  obtain ⟨_,z,o,t,a,_⟩ := w.literals
  have out : cur y 9 = V 742 := by unfold cur; rw [w.out]; rfl
  have i9 : V 11 = cur x 9 := w.carry 9 (by decide)
  have h736 :
      V 736 = (if bit V 372 then V 26 else V 25) ∧
      V 737 = (if bit V 372 then V 28 else V 27) ∧
      V 738 = (if bit V 413 then V 737 else V 11) ∧
      V 739 = (if bit V 374 then V 736 else V 738) ∧
      V 740 = (if bit V 415 then V 739 else V 11) ∧
      V 741 = (if bit V 333 then V 26 else V 740) ∧
      V 742 = (if bit V 309 then V 25 else V 741) ∧ True :=
    ((w.source.drop 718).take 7).equations
  obtain ⟨e736, e737, e738, e739, e740, e741, e742, _⟩ := h736
  rw [out, e742, e741, e740, e739, e738, e737, e736, z, o, t, a, i9]
  rfl

theorem Wiring.keyStart (w : Wiring cell m sp x y V) (quote : bit V 333 = true) :
    cur y 7 = 0#64 ∧ cur y 8 = 1#64 := by
  obtain ⟨_,z,o,_⟩ := w.literals
  have out : cur y 7 = V 734 ∧ cur y 8 = V 735 := by unfold cur; rw [w.out]; exact ⟨rfl,rfl⟩
  have h734 :
      V 734 = (if bit V 333 then V 25 else V 733) ∧
      V 735 = (if bit V 333 then V 26 else V 427) ∧ True :=
    ((w.source.drop 716).take 2).equations
  obtain ⟨e734, e735, _⟩ := h734
  simp only [out.1, out.2, e734, e735, quote, ite_true, z, o, and_self]

#assert_std_axioms Wiring.state Wiring.mode Wiring.keyStart
#print axioms Wiring.state
#print axioms Wiring.mode
#print axioms Wiring.keyStart
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
