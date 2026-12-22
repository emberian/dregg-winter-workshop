-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTtSelectors

/-! Extend the clipped negative sum by exactly zero on the unused suffix. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000

def ttNeg (ps : Array Vec) (x s n : Nat) := sumK (2^n) (maskedWeight ps x s n)
def ttFactor (ps : Array Vec) (x s n : Nat) :=
  let v := ttNeg ps x s n
  Reference.sub Reference.one (Reference.add v v)

theorem selected_sum (ps : Array Vec) (x s n : Nat) (hn : n ≤ 4) :
    sumK 16 (selected ps x s n) = ttNeg ps x s n := by
  have go (m : Nat) : sumK m (selected ps x s n) =
      sumK (min m (2^n)) (maskedWeight ps x s n) := by
    induction m with
    | zero => simp only [Nat.zero_min,sumK,List.range_zero,List.foldl_nil]
    | succ m ih =>
      rw [sum_step,ih]
      by_cases h : m < 2^n
      · rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega),sum_step,selected,ite_eq_left h]
      · rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega),selected,ite_eq_right h]
        let z := sumK (2^n) (maskedWeight ps x s n)
        have t : Small z := sum_small _ _
        have q : Reference.add z Reference.zero = tab 8 (get z) := by
          apply tab_ext8
          intro i _
          rw [getZero,Nat.add_zero,Nat.mod_eq_of_lt (t i)]
        rw [q]
        change tab 8 (get z) = z
        have tabId (f : Nat → Nat) : tab 8 (get (tab 8 f)) = tab 8 f :=
          tab_ext8 (fun i hi => tab_get _ _ _ hi)
        dsimp [z]
        generalize 2^n = k
        cases k
        · exact tabId _
        · rw [sum_step];exact tabId _
  rw [go,Nat.min_eq_right (Nat.pow_le_pow_right (by decide) hn : 2^n ≤ 16)]
  rfl


end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.selected_sum
