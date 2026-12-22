-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTraces

/-! No-wrap conditions for word-level addition, subtraction and field packing. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 750000


variable {v w : Vec} {a b c d : Nat}

theorem q_lt : pkfQ49 < 2^49 := by decide

theorem small_tab (f : Nat → Nat) (h : ∀ i, i < 8 → f i < pkfQ49) : Small (tab 8 f) := by
  intro j
  by_cases hj : j < 8
  · rw [tab_get _ _ _ hj]; exact h j hj
  · rw [empty_slot (by simp [tab]; omega)]
    decide

theorem add_small (a b : Vec) : Small (Reference.add a b) :=
  small_tab _ (fun _ _ => Nat.mod_lt _ (by decide))
theorem sub_small (a b : Vec) : Small (Reference.sub a b) :=
  small_tab _ (fun _ _ => Nat.mod_lt _ (by decide))
theorem mul_small (a b : Vec) : Small (Reference.mul a b) :=
  small_tab _ (fun _ _ => Nat.mod_lt _ (by decide))
theorem scale_small (a : Vec) (x : Nat) : Small (scale a x) :=
  small_tab _ (fun _ _ => Nat.mod_lt _ (by decide))

theorem pack_bound (ha : a < 2*pkfQ49) (hb : b < 2*pkfQ49)
    (hc : c < 2*pkfQ49) (hd : d < 2*pkfQ49) : swarPack4 a b c d < 2^243 :=
  Nat.lt_of_le_of_lt (pack_mono (Nat.le_of_lt ha) (Nat.le_of_lt hb)
    (Nat.le_of_lt hc) (Nat.le_of_lt hd)) (by decide)

theorem half_bound (h : Small v) (j : Nat) : half v j ≤ swarQ49_4 :=
  pack_mono (Nat.le_of_lt (h _)) (Nat.le_of_lt (h _)) (Nat.le_of_lt (h _)) (Nat.le_of_lt (h _))

def wsub (x y : Nat) := (2^256+x-y)%2^256
def flags (s : Nat) := wadd s swarC49_4 &&& swarBit49_4
def normalize (s : Nat) := wsub (wadd s (wmul (flags s >>> 49) pkfQ49C)) (flags s)

private theorem lane_borrow {x : Nat} (_h : x < 2*pkfQ49) :
    let ov := (x + pkfQ49C) &&& (1 <<< 49)
    ov ≤ x + (ov >>> 49) * pkfQ49C := by
  dsimp only
  rw [land_bit49_lane]
  simp only [Nat.shiftLeft_eq,pkfQ49C]
  split
  · rw [Nat.shiftRight_eq_div_pow]; omega
  · exact Nat.zero_le _

private theorem pack_borrow (a b c d w x y z : Nat)
    (h0 : w ≤ a + (w >>> 49)*pkfQ49C)
    (h1 : x ≤ b + (x >>> 49)*pkfQ49C)
    (h2 : y ≤ c + (y >>> 49)*pkfQ49C)
    (h3 : z ≤ d + (z >>> 49)*pkfQ49C) :
    swarPack4 w x y z ≤ swarPack4 a b c d + (swarPack4 w x y z >>> 49)*pkfQ49C := by
  have plus {x y a b : Nat} (p : x ≤ a + (x >>> 49)*pkfQ49C)
      (q : y ≤ b + (y >>> 49)*pkfQ49C) :
      x+y ≤ a+b + ((x+y) >>> 49)*pkfQ49C := by
    simp only [Nat.shiftRight_eq_div_pow,pkfQ49C] at p q ⊢
    omega
  have sh {x a : Nat} (k : Nat) (p : x ≤ a + (x >>> 49)*pkfQ49C) :
      x <<< k ≤ a <<< k + ((x <<< k) >>> 49)*pkfQ49C := by
    simp only [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow] at p ⊢
    have le : x / 2^49 * 2^k ≤ (x*2^k) / 2^49 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2^49),Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have q := Nat.mul_le_mul_right (2^k) p
    rw [Nat.add_mul,Nat.mul_right_comm (x / 2^49)] at q
    exact Nat.le_trans q (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)
  exact plus (plus (plus h0 (sh 64 h1)) (sh 128 h2)) (sh 192 h3)

private theorem flags_safe (ha : a < 2*pkfQ49) (hb : b < 2*pkfQ49)
    (hc : c < 2*pkfQ49) (hd : d < 2*pkfQ49) :
    let s := swarPack4 a b c d
    let ov := (s+swarC49_4) &&& swarBit49_4
    ov ≤ s + (ov >>> 49)*pkfQ49C := by
  have small (x : Nat) (h : x < 2*pkfQ49) : x+pkfQ49C < 1 <<< 64 := by
    unfold pkfQ49C
    have := q_lt
    rw [Nat.shiftLeft_eq];omega
  dsimp only
  rw [show swarC49_4 = swarPack4 pkfQ49C pkfQ49C pkfQ49C pkfQ49C from rfl,
    swarPack4_add, swarBit49_4,
    pack4_land_rep4 _ _ _ _ _ (small _ ha) (small _ hb) (small _ hc) (small _ hd) (by decide)]
  exact pack_borrow _ _ _ _ _ _ _ _ (lane_borrow ha) (lane_borrow hb)
    (lane_borrow hc) (lane_borrow hd)

theorem normalize_eq (ha : a < 2*pkfQ49) (hb : b < 2*pkfQ49)
    (hc : c < 2*pkfQ49) (hd : d < 2*pkfQ49) :
    normalize (swarPack4 a b c d) = swarWrap4Spec (swarPack4 a b c d) := by
  let z := swarPack4 a b c d
  let o := (z+swarC49_4) &&& swarBit49_4
  have hz : z < 2^243 := pack_bound ha hb hc hd
  have he : flags z = o := by
    have : swarC49_4 < 2^243 := by decide
    rw [flags,wadd_small (by omega)]
  have small : o ≤ swarBit49_4 := Nat.and_le_right
  have top : swarBit49_4 < 2^243 := by decide
  have hs : (o >>> 49)*pkfQ49C < 2^243 := by
    rw [Nat.shiftRight_eq_div_pow]; unfold pkfQ49C; omega
  have le : o ≤ z + (o >>> 49)*pkfQ49C := flags_safe ha hb hc hd
  change normalize z = z + (o >>> 49)*pkfQ49C - o
  rw [normalize,he,wmul_small (by omega),wadd_small (by omega),wsub];omega

theorem sub_pack (a b c d w x y z : Nat)
    (ha : w ≤ a) (hb : x ≤ b) (hc : y ≤ c) (hd : z ≤ d) :
    swarPack4 a b c d - swarPack4 w x y z = swarPack4 (a-w) (b-x) (c-y) (d-z) := by
  apply Nat.sub_eq_of_eq_add
  rw [swarPack4_add,Nat.sub_add_cancel ha,Nat.sub_add_cancel hb,Nat.sub_add_cancel hc,
    Nat.sub_add_cancel hd]

theorem plus_eq (hv : Small v) (hw : Small w) (j : Nat) (hj : j+4 ≤ 8) :
    normalize (wadd (half v j) (half w j)) = half (Reference.add v w) j := by
  have eq (i : Nat) : get v i + get w i < 2*pkfQ49 := by have := hv i;have := hw i;omega
  have small : swarQ49_4 + swarQ49_4 < 2^256 := by decide
  rw [wadd_small (Nat.lt_of_le_of_lt (Nat.add_le_add (half_bound hv _) (half_bound hw _)) small)]
  unfold half Reference.add
  rw [swarPack4_add,normalize_eq (eq _) (eq _) (eq _) (eq _),← swarPack4_add,
    show ∀ a b, swarWrap4Spec (a+b) = swarAdd4Spec a b from fun _ _ => rfl,
    swar_add4_exact _ _ _ _ _ _ _ _ (hv _) (hv _) (hv _) (hv _) (hw _) (hw _) (hw _) (hw _)]
  rw [tab_get _ _ _ (by omega),tab_get _ _ _ (by omega),tab_get _ _ _ (by omega),
      tab_get _ _ _ (by omega)]

theorem minus_eq (hv : Small v) (hw : Small w) (j : Nat) (hj : j+4 ≤ 8) :
    normalize (wsub (wadd (half v j) swarQ49_4) (half w j)) = half (Reference.sub v w) j := by
  have small : swarQ49_4 + swarQ49_4 < 2^256 := by decide
  have lv := half_bound hv j
  have lw := half_bound hw j
  have eq : wsub (wadd (half v j) swarQ49_4) (half w j) =
      half v j + swarQ49_4 - half w j := by
    rw [wadd_small (by omega),wsub]; omega
  have step (i : Nat) : get v i + pkfQ49 - get w i < 2*pkfQ49 := by
    have := hv i; have := hw i; omega
  have le (i : Nat) : get w i ≤ get v i + pkfQ49 := by have := hw i;omega
  have ne : normalize (half v j + swarQ49_4 - half w j) =
      swarSub4Spec (half v j) (half w j) := by
    unfold swarSub4Spec half
    rw [show swarQ49_4 = swarPack4 pkfQ49 pkfQ49 pkfQ49 pkfQ49 by rfl,swarPack4_add,
      sub_pack _ _ _ _ _ _ _ _ (le _) (le _) (le _) (le _)]
    exact normalize_eq (step _) (step _) (step _) (step _)
  rw [eq,ne]
  unfold half Reference.sub
  rw [swar_sub4_exact _ _ _ _ _ _ _ _ (hv _) (hv _) (hv _) (hv _) (hw _) (hw _) (hw _) (hw _)]
  rw [tab_get _ _ _ (by omega),tab_get _ _ _ (by omega),tab_get _ _ _ (by omega),
      tab_get _ _ _ (by omega)]
  simp only [Nat.add_comm pkfQ49]

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.plus_eq
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.minus_eq
