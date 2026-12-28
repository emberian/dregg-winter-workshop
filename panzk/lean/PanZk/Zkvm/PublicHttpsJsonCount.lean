-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonStack

/-! # Capture lifetime and length trap on the actual child record -/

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


/-- The closing delimiter belongs to a container, but the delimiter
after a scalar will be processed again in the parent. -/
def endsHere (x : SRec) (V : Val) :=
  ((bit V 659 && decide (cur x 3 - 1#64 = cur x 11)) ||
    ((bit V 411 || bit V 437) && decide (cur x 3 = cur x 11)))

def otherByte (V : Val) :=
  ((((bit V 659 || (bit V 371 || bit V 439)) || bit V 582) || bit V 608) || bit V 333)

structure CountStep (x y : SRec) (V : Val) : Prop where
  emit : bit V 624 = (bit V 305 ||
    (decide (cur x 10 = 1#64) && ((bit V 296 || otherByte V) || bit V 293)))
  finish : bit V 674 = (decide (cur x 10 = 1#64) && endsHere x V)
  count : cur y 12 = if bit V 624 then cur x 12 + 1#64 else cur x 12
  exactLen : bit V 674 = true → cur y 12 = cur x 16
  found : cur y 10 = if bit V 674 then 2#64 else if bit V 305 then 1#64 else cur x 10
  saved : cur y 11 = if bit V 305 then cur x 3 else cur x 11

private theorem emitLogic (a b c d s t u v z r : Bool) :
    (((a && ((a && b) || c)) || (c && (((((d || s) || (t || u)) || v) || z)))) ||
        (c && r)) =
      ((a && b) || (c && ((a || (((((d || u) || s) || t) || v) || z)) || r))) := by
  cases a <;> cases b <;> cases c <;> simp <;> grind

theorem Wiring.count (w : Wiring cell m sp x y V) : CountStep x y V := by
  obtain ⟨_, _, one, two, _⟩ := w.literals
  have out : cur y 10 = V 699 ∧ cur y 11 = V 700 ∧ cur y 12 = V 656 := by
    unfold cur; rw [w.out]; exact ⟨rfl,rfl,rfl⟩
  have i3 : V 5 = cur x 3 := w.carry 3 (by decide)
  have i10 : V 12 = cur x 10 := w.carry 10 (by decide)
  have i11 : V 13 = cur x 11 := w.carry 11 (by decide)
  have i12 : V 14 = cur x 12 := w.carry 12 (by decide)
  have i16 : V 18 = cur x 16 := w.carry 16 (by decide)
  have h59 :
      V 59 = V 12 ^^^ V 26 ∧
      bit V 60 = decide (V 59 = 0#64) ∧ True :=
    ((w.source.drop 35).take 2).equations
  obtain ⟨e59, e60, _⟩ := h59
  have h305 :
      bit V 305 = (bit V 296 && bit V 304) ∧
      bit V 306 = (bit V 305 || bit V 60) ∧ True :=
    ((w.source.drop 276).take 2).equations
  obtain ⟨e305, e306, _⟩ := h305
  have h612 :
      bit V 612 = (bit V 296 && bit V 306) ∧
      bit V 613 = (bit V 332 || bit V 350) ∧
      bit V 614 = (bit V 371 || bit V 439) ∧
      bit V 615 = (bit V 583 || bit V 584) ∧
      bit V 616 = (bit V 582 || bit V 615) ∧
      bit V 617 = (bit V 613 || bit V 614) ∧
      bit V 618 = (bit V 617 || bit V 616) ∧
      bit V 619 = (bit V 618 || bit V 608) ∧
      bit V 620 = (bit V 619 || bit V 333) ∧
      bit V 621 = (bit V 60 && bit V 620) ∧
      bit V 622 = (bit V 60 && bit V 293) ∧
      bit V 623 = (bit V 612 || bit V 621) ∧
      bit V 624 = (bit V 623 || bit V 622) ∧ True :=
    ((w.source.drop 599).take 13).equations
  obtain ⟨e612, e613, e614, e615, e616, e617, e618, e619, e620, e621, e622, e623, e624, _⟩ := h612
  have h639 :
      V 639 = V 14 + V 26 ∧ True :=
    ((w.source.drop 626).take 1).equations
  obtain ⟨e639, _⟩ := h639
  have h656 :
      V 656 = (if bit V 624 then V 639 else V 14) ∧ True :=
    ((w.source.drop 640).take 1).equations
  obtain ⟨e656, _⟩ := h656
  have h659 :
      bit V 659 = (bit V 613 || bit V 615) ∧
      V 660 = V 5 - V 26 ∧
      bit V 661 = (bit V 60 && bit V 659) ∧
      V 662 = V 660 ^^^ V 13 ∧
      bit V 663 = decide (V 662 = 0#64) ∧
      bit V 664 = (bit V 661 && bit V 663) ∧
      bit V 665 = (bit V 60 && bit V 411) ∧
      V 666 = V 5 ^^^ V 13 ∧
      bit V 667 = decide (V 666 = 0#64) ∧
      bit V 668 = (bit V 665 && bit V 667) ∧
      bit V 669 = (bit V 60 && bit V 437) ∧
      V 670 = V 5 ^^^ V 13 ∧
      bit V 671 = decide (V 670 = 0#64) ∧
      bit V 672 = (bit V 669 && bit V 671) ∧
      bit V 673 = (bit V 664 || bit V 668) ∧
      bit V 674 = (bit V 673 || bit V 672) ∧
      bit V 675 = (bit V 24 && bit V 674) ∧
      V 676 = V 656 ^^^ V 18 ∧
      bit V 677 = decide (V 676 = 0#64) ∧
      bit V 678 = !bit V 677 ∧
      bit V 679 = (bit V 675 && bit V 678) ∧
      bit V 679 = false ∧ True :=
    ((w.source.drop 643).take 22).equations
  obtain ⟨e659, e660, e661, e662, e663, e664, e665, e666, e667, e668, e669, e670, e671, e672, e673, e674, e675, e676, e677, e678, e679, t680, _⟩ := h659
  have h698 :
      V 698 = (if bit V 305 then V 26 else V 12) ∧
      V 699 = (if bit V 674 then V 27 else V 698) ∧
      V 700 = (if bit V 305 then V 5 else V 13) ∧ True :=
    ((w.source.drop 680).take 3).equations
  obtain ⟨e698, e699, e700, _⟩ := h698
  have on' : bit V 60 = decide (cur x 10 = 1#64) := by
    simp only [e60, e59, i10, one, BitVec.xor_eq_zero_iff]
  constructor
  · unfold otherByte
    rw [e624, e623, e622, e621, e620, e619, e618, e617, e616, e612, e306,
      e305, on', e659, e614]
    exact emitLogic _ _ _ _ _ _ _ _ _ _
  · simp only [e674, e673, e672, e671, e670, e669, e668, e667, e666, e665, e664,
      e663, e662, e661, e660, on', one, i3, i11, BitVec.xor_eq_zero_iff, endsHere]
    generalize decide (cur x 10 = 1#64) = c
    cases c <;> simp <;> grind
  · rw [out.2.2, e656, e639, i12, one]
  · intro fin
    rw [out.2.2]
    simpa [e679, e675, w.guard, fin, e678, e677, e676, i16, BitVec.xor_eq_zero_iff] using t680
  · rw [out.1, e699, e698, two, one, i10]
  · rw [out.2.1, e700, i3, i11]

theorem Wiring.fresh (w : Wiring cell m sp x y V) (fresh : cur y 10 = 0#64) :
    cur x 10 = 0#64 ∧ bit V 305 = false ∧ cur y 12 = cur x 12 := by
  have c := w.count
  rw [c.found] at fresh
  split at fresh
  · contradiction
  split at fresh
  · contradiction
  rename_i no
  have no' : bit V 305 = false := by simpa using no
  exact ⟨fresh, no', by simp [c.count, c.emit, no', fresh]⟩

#assert_std_axioms Wiring.count Wiring.fresh
#print axioms Wiring.count
#print axioms Wiring.fresh
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
