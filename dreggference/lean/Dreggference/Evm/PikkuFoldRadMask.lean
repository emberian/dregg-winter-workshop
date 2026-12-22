-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldWideLanes

/-! The nibble lookup uses wrapping subtraction to select the four independent signed weights. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def nibMask (n : Nat) :=
  ((List.range 4).map fun i => ((n >>> i)%2) <<< (64*i)).sum
def indicators (n : Nat) (b : Bool) (i : Nat) : Nat := if n.testBit i = b then 1 else 0
def nibValue (x y n : Nat) :=
  wadd (wmul x (nibMask 15)) (wmul (wsub y x) (nibMask n))
def nibSelect (x y n i : Nat) := if n.testBit i then y else x

theorem nib_masks : ∀ n : Fin 16,
    nibMask n.val = widePack (indicators n.val true) ∧
    nibMask 15 = nibMask n.val + widePack (indicators n.val false) := by decide +kernel

theorem merge_weights (x y m k : Nat) (hx : x < 2^256) :
    wadd (wmul x (m+k)) (wmul (wsub y x) m) = (x*k+y*m)%2^256 := by
  unfold wadd wmul wsub
  rw [Nat.mod_add_mod,Nat.add_mod_mod, Nat.add_mod (x*(m+k)),Nat.mod_mul_mod,
      ← Nat.add_mod,Nat.mul_add,Nat.add_comm (x*m),Nat.add_assoc,← Nat.add_mul,
      Nat.add_sub_of_le (by omega),Nat.add_mul,Nat.add_left_comm (x*k),
      Nat.mul_add_mod]

theorem nib_value {x y n : Nat} (hx : x < pkfQ49) (hy : y < pkfQ49) (hn : n < 16) :
    nibValue x y n = widePack (nibSelect x y n) := by
  have l : nibMask n = widePack (indicators n true) ∧
      nibMask 15 = nibMask n + widePack (indicators n false) := nib_masks ⟨n,hn⟩
  have fits : Fits64 (nibSelect x y n) := by
    intro i _
    unfold nibSelect
    split
    · exact Nat.lt_trans hy (by decide)
    · exact Nat.lt_trans hx (by decide)
  have pick (i : Nat) : indicators n false i * x + indicators n true i * y = nibSelect x y n i := by
    unfold indicators nibSelect
    cases n.testBit i <;> simp
  rw [nibValue,l.2,merge_weights _ _ _ _ (Nat.lt_trans hx (by decide)),l.1,Nat.mul_comm x,
    Nat.mul_comm y]
  have eq : widePack (indicators n false)*x + widePack (indicators n true)*y =
      widePack (nibSelect x y n) := by
    unfold widePack
    rw [wide_mul,wide_mul,swarPack4_add,pick,pick,pick,pick]
  rw [eq,Nat.mod_eq_of_lt (wide_fits fits)]

def nibOffset (i : Nat) := 248-i/2*8 + i%2*4
def nibAddr (x i : Nat) :=
  let o := nibOffset i
  (if o ≥ 5 then x >>> (o-5) else (x <<< (5-o))%2^256) &&& 480
def nibCode (x i : Nat) := (x >>> nibOffset i)%16

theorem nib_addr (x i : Nat) : nibAddr x i = 32*nibCode x i := by
  unfold nibAddr nibCode
  dsimp only
  rw [Nat.mul_comm,show (32:Nat) = 2^5 by decide,← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro b
  have mb : (480 : Nat).testBit b = decide (5 ≤ b ∧ b < 9) := by
    rw [show (480:Nat) = (2^4-1) <<< 5 by decide,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
    by_cases h : 5 ≤ b
    · simp [h,show b-5 < 4 ↔ b < 9 by omega]
    · simp [h]
  rw [Nat.testBit_and,mb,Nat.testBit_shiftLeft,show (16:Nat) = 2^4 by decide,Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight]
  split
  · rw [Nat.testBit_shiftRight]
    by_cases l : 5 ≤ b ∧ b < 9
    · simp [l.1,l.2,show b-5 < 4 by omega,show nibOffset i-5+b = nibOffset i+(b-5) by omega]
    · by_cases h : 5 ≤ b
      · simp [h,show ¬ b-5 < 4 by omega, show ¬ b < 9 by omega]
      · simp [h]
  · rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    by_cases l : 5 ≤ b ∧ b < 9
    · simp [l.1,l.2,show b-5 < 4 by omega,show b < 256 by omega,
        show 5-nibOffset i ≤ b by omega,show b-(5-nibOffset i) = nibOffset i+(b-5) by omega]
    · by_cases h : 5 ≤ b
      · simp [h,show ¬ b-5 < 4 by omega, show ¬ b < 9 by omega]
      · simp [h]

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.nib_value
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.nib_addr
