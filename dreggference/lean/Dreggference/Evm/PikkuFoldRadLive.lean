-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldRadReduce
import Dreggference.Evm.PikkuFoldTermDot

/-! The memory shared by the Rademacher loop, dual transform and dot product. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 140000

def DualLive (j : Nat) :=
  j < 23 ∨ 178 ≤ j ∧ j < 654 ∨ 990 ≤ j ∧ j < 1054 ∨ 1134 ≤ j ∧ j < 2300
def DualKeep (F G : Mem) := ∀ i, DualLive i → reg G i = reg F i

variable {F G H : Mem} {u w : Vec} {t seed : Nat}

theorem DualKeep.trans (a : DualKeep F G) (b : DualKeep G H) : DualKeep F H :=
  fun i h => (b i h).trans (a i h)

theorem RadFrame.dual (a : RadFrame F G) : DualKeep F G := by
  intro i h
  rcases h with h | h | h | h <;> exact a i (by unfold TerminalSlot;omega) (by omega)
    (by unfold lutSlot;omega) (by unfold hSlot;omega)

theorem CoordFrame.dual (a : CoordFrame F true G) : DualKeep F G := by
  intro i h
  unfold DualLive at h
  exact a i (by change i < 28 ∨ 48 ≤ i ∧ i < 1054 ∨ 1054+64 ≤ i ∧ i < 1118 ∨ 1134 ≤ i;omega)

theorem DotKeep.dual (a : DotKeep F G) : DualKeep F G :=
  fun i h => a i (by unfold DualLive at h;omega)

theorem DualKeep.tables (a : DualKeep F G) (s : CoordTables F) : CoordTables G :=
  ⟨s.pow.move (fun i h l => a i (.inr (.inr (.inr ⟨h,by unfold twBase at l;omega⟩)))),
    s.tw.move (fun i h l => a i (.inr (.inr (.inr ⟨by unfold twBase at h;omega,by unfold scaleBase at l;omega⟩)))),
    s.sc.move (fun i h l => a i (.inr (.inr (.inr ⟨by unfold scaleBase at h;omega,by unfold scaleBase at l;omega⟩))))⟩

theorem DualKeep.front (a : DualKeep F G) (s : Coordinates false u F) : Coordinates false u G := by
  intro i hi
  have eq (j : Nat) (l : j < 2) : reg G (coordBase false+2*i+j) = reg F (coordBase false+2*i+j) :=
    a _ (.inr (.inr (.inl (by simp only [coordBase,Bool.false_eq_true,ite_false];omega))))
  rw [show reg G (coordBase false+2*i) = reg F (coordBase false+2*i) from eq 0 (by decide),
    eq 1 (by decide)]
  exact s i hi

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.DualKeep.tables
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.DualKeep.front
