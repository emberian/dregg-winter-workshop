-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldRadReduce
import Dreggference.Evm.PikkuFoldTermDot

/-! Relate the direct reference dual functional to the indexed 32-term product. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000

def asRows (n : Nat) (f : Nat → Vec) := ((List.range n).map f).toArray
def asRow (a : Array Vec) (i : Nat) := a[i]?.getD Reference.zero
theorem asRow_eq (n : Nat) (f : Nat → Vec) (i : Nat) (hi : i < n) :
    asRow (asRows n f) i = f i := by
  simp [asRow,asRows,hi]

theorem sumK_same (n : Nat) (v w : Nat → Vec) (h : ∀ j, j < n → v j = w j) :
    sumK n v = sumK n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_step,sum_step,ih (fun i hi => h i (by omega)),h n (by omega)]

def dualTerm (u w : Vec) (seed t : Nat) :=
  dualValue (signsFor seed) w t (asRows 32 (coords false u))

theorem dual_term (u w : Vec) (seed t : Nat) :
    dualTerm u w seed t = sumK 32 (dotTerm u (radVector w t seed)) := by
  unfold dualTerm dualValue
  dsimp only
  apply sumK_same
  intro j hj
  rw [show (asRows 32 (coords false u))[j]?.getD Reference.zero = coords false u j from
    asRow_eq 32 (coords false u) j hj]
  unfold dotTerm radVector unreduced rowWeight
  rfl


end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.dual_term
