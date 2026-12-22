-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldCoordPack

/-! Access and shift packed lanes in the unreduced accumulators, with 64-bit component bounds. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def widePack (f : Nat → Nat) := swarPack4 (f 0) (f 1) (f 2) (f 3)
def Fits64 (f : Nat → Nat) := ∀ i, i < 4 → f i < 2^64

theorem wide_fits {f : Nat → Nat} (h : Fits64 f) : widePack f < 2^256 := by
  have l := pack_mono (show f 0 ≤ 2^64-1 by have := h 0 (by decide);omega)
    (show f 1 ≤ 2^64-1 by have := h 1 (by decide);omega)
    (show f 2 ≤ 2^64-1 by have := h 2 (by decide);omega)
    (show f 3 ≤ 2^64-1 by have := h 3 (by decide);omega)
  exact Nat.lt_of_le_of_lt l (by decide)

theorem unpack_wide {f : Nat → Nat} (h : Fits64 f) (i : Nat) (hi : i < 4) :
    lane (widePack f) i = f i := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,widePack,
    pack4_testBit _ _ _ _ (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide))]
  by_cases hb : b < 64
  · rw [decide_eq_true hb,Bool.true_and]
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;>
      simp only [Nat.reduceMul,Nat.zero_add] <;>
      repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)] |
        rw [Nat.add_sub_cancel_left]
  · have le := Nat.lt_of_lt_of_le (h i hi) (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ b))
    simp [hb,Nat.testBit_lt_two_pow le]

theorem mask15_lanes : ∀ i : Fin 4, lane swarMask15_4 i.val = 2^15-1 := by decide +kernel

theorem high_lane (x i : Nat) (hi : i < 4) :
    lane ((x >>> 49) &&& swarMask15_4) i = lane x i / (1 <<< 49) := by
  have s : lane swarMask15_4 i = 2^15-1 :=
    mask15_lanes ⟨i,hi⟩
  apply Nat.eq_of_testBit_eq
  intro b
  have bit : (swarMask15_4.testBit (64*i+b) && decide (b < 64)) = decide (b < 15) := by
    have e := congrArg (fun y : Nat => y.testBit b) s
    simpa only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one,Bool.and_comm] using e
  rw [show (1 <<< 49 : Nat) = 2^49 by decide,← Nat.shiftRight_eq_div_pow]
  simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_and]
  rw [Bool.and_left_comm,Bool.and_comm (decide (b < 64)),bit,
    show 49+(64*i+b) = 64*i+(49+b) by omega, Bool.and_comm]
  simp only [show 49+b < 64 ↔ b < 15 by omega]

theorem wide_high {f : Nat → Nat} (h : Fits64 f) :
    (widePack f >>> 49) &&& swarMask15_4 = widePack (fun i => f i / (1 <<< 49)) := by
  have t : Fits64 (fun i => f i / (1 <<< 49)) :=
    fun i l => Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (h i l)
  apply lanes_eq (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (wide_fits t)
  intro i hi
  rw [high_lane _ _ hi,unpack_wide h _ hi,unpack_wide t _ hi]

theorem wide_mul (a b c d k : Nat) :
    swarPack4 a b c d * k = swarPack4 (a*k) (b*k) (c*k) (d*k) := by
  unfold swarPack4
  simp only [Nat.shiftLeft_eq,Nat.add_mul,Nat.mul_assoc]
  rw [Nat.mul_comm (2^64),Nat.mul_comm (2^128),Nat.mul_comm (2^192)]

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.unpack_wide
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.wide_high
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.wide_mul
