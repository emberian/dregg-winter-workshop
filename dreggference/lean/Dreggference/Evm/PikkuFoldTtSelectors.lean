-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTermSums
import Dreggference.Evm.PikkuFoldTtSplit

/-! The clipped 16-bit selector drives a sum of at most sixteen packed interpolation weights. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


abbrev eqBase : Nat := 572
def Interpolants (ps : Array Vec) (s n : Nat) (F : Mem) :=
  ∀ j, j < 2^n → (reg F (eqBase+2*j),reg F (eqBase+2*j+1)) = packK (ttWeight ps s n j)

def maskClip (x s n : Nat) := (x >>> (16*s)) % 2^(2^n)
def maskedWeight (ps : Array Vec) (x s n j : Nat) :=
  if x.testBit (16*s+j) then ttWeight ps s n j else Reference.zero

def selectOp (l j : Nat) :=
  eMul (eAnd (eShr (getVar 24) (pushNat j)) (pushNat 1))
    (eMload (pushNat (0x4780+j*64+l*32)))
def selectSum (l : Nat) :=
  let terms := (List.range 16).map (selectOp l)
  (terms.drop 1).foldl eAdd (terms.headD (pushNat 0))

variable {ps : Array Vec} {F : Mem} {cd : Bytes} {x s n l : Nat}

theorem mask_small (ps : Array Vec) (x s n j : Nat) : Small (maskedWeight ps x s n j) := by
  unfold maskedWeight
  split
  · exact tt_small _ _ _ _
  · exact small_tab _ (fun _ _ => by decide)

theorem select_bit (x s n j : Nat) :
    (maskClip x s n >>> j) &&& 1 = if j < 2^n ∧ x.testBit (16*s+j) then 1 else 0 := by
  have t : (maskClip x s n).testBit j = (decide (j < 2^n) && x.testBit (16*s+j)) := by
    rw [maskClip,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  have eq : (j < 2^n ∧ x.testBit (16*s+j)) ↔
      (maskClip x s n / 2^j) % 2 = 1 := by
    have w := congrArg (fun b => b = true) t
    simpa only [Nat.testBit_eq_decide_div_mod_eq,Bool.and_eq_true,decide_eq_true_eq] using (Iff.of_eq w.symm)
  rw [show ((maskClip x s n >>> j) &&& 1) = (maskClip x s n >>> j)%2 from
    Nat.and_two_pow_sub_one_eq_mod _ 1,Nat.shiftRight_eq_div_pow]
  split
  · exact eq.mp (by assumption)
  · rename_i h
    have ne := mt eq.mpr h
    omega

theorem getZero (i : Nat) : get Reference.zero i = 0 := by
  by_cases h : i < 8
  · exact tab_get 8 i (fun _ => 0) h
  · exact empty_slot (by simp [Reference.zero,tab];omega)

def selected (ps : Array Vec) (x s n j : Nat) :=
  if j < 2^n then maskedWeight ps x s n j else Reference.zero

theorem select_push (p : Interpolants ps s n F) (m : reg F 24 = maskClip x s n)
    (hl : l < 2) (j : Nat) (hj : j < 16) :
    Pushes cd F (selectOp l j) (half (selected ps x s n j) (4*l)) := by
  have t := product (cd := cd)
    (andPush (rightPush (regPush m (by decide)) j (by omega)) (constPush 1 (by decide)))
    (loadAt (constPush (0x4780+j*64+l*32) (by omega)) (i := eqBase+2*j+l) (by unfold eqBase;omega))
  rw [select_bit] at t
  by_cases h : j < 2^n ∧ x.testBit (16*s+j)
  · rw [ite_eq_left h,wmul,Nat.one_mul,Nat.mod_eq_of_lt (reg_lt _ _)] at t
    have v : reg F (eqBase+2*j+l) = half (ttWeight ps s n j) (4*l) := by
      rcases (show l=0 ∨ l=1 by omega) with rfl|rfl
      · exact congrArg Prod.fst (p j h.1)
      · exact congrArg Prod.snd (p j h.1)
    rw [v] at t
    rw [selected,ite_eq_left h.1,maskedWeight,ite_eq_left h.2]
    exact t
  · rw [ite_eq_right h,wmul,Nat.zero_mul,Nat.zero_mod] at t
    have z : selected ps x s n j = Reference.zero := by
      unfold selected maskedWeight
      split
      · rename_i a;exact ite_eq_right (fun b => h ⟨a,b⟩)
      · rfl
    rw [z,half,getZero,getZero,getZero,getZero]
    exact t

theorem selected_small (ps : Array Vec) (x s n j : Nat) : Small (selected ps x s n j) := by
  unfold selected
  split
  · exact mask_small _ _ _ _ _
  · exact small_tab _ (fun _ _ => by decide)

theorem selected_fold (v : Nat → Vec) (sv : ∀ j, Small (v j)) (l n : Nat) (hn : n ≤ 16) :
    (List.range n).foldl (fun a j => wadd a (half (v j) l)) 0 =
      rawRows n (fun j => get (v j)) l := by
  induction n with
  | zero =>
    change 0 = swarPack4 0 0 0 0
    decide +kernel
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih (by omega)]
    exact raw_add (by omega) (fun k _ => sv k) l

theorem select_sum_push (p : Interpolants ps s n F) (m : reg F 24 = maskClip x s n)
    (hl : l < 2) :
    Pushes cd F (selectSum l) (rawRows 16 (fun j => get (selected ps x s n j)) (4*l)) := by
  let v := selected ps x s n
  let js := (List.range 16).drop 1
  have t := Pushes.fold (cd := cd) (f := selectOp l) (term := fun j => half (v j) (4*l)) js
    (fun j h => select_push p m hl j (List.mem_range.mp (List.mem_of_mem_drop h)))
    (select_push p m hl 0 (by decide))
  have z : wadd 0 (half (v 0) (4*l)) = half (v 0) (4*l) := by
    rw [wadd,Nat.zero_add]
    exact Nat.mod_eq_of_lt (pack_lt (selected_small ps x s n 0) (4*l))
  have a := selected_fold v (selected_small ps x s n) (4*l) 16 (by decide)
  rw [show List.range 16 = 0::js by rfl,List.foldl_cons,z] at a
  rw [a] at t
  exact t

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.select_bit
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.select_push
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.select_sum_push
