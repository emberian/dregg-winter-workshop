-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldFieldAdd

/-! Two diagonals in one EVM word. Multiplier products and all partial sums fit before reduction. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {a b : Vec}

def stride : Nat := 2^128

def pairB (b : Vec) (j : Nat) := get b j + get b (j+4)*stride
def column (k : Nat) := (List.range 4).filter fun j => j ≤ k && k < 8+j

def dot (l : List Nat) (a b : Vec) (k h : Nat) :=
  (l.map (fun j => get a (k-j)*get b (j+h))).sum

def combined (l : List Nat) (a b : Vec) (k : Nat) :=
  dot l a b k 0 + dot l a b k 4 * stride

theorem size_col (k : Nat) : (column k).length ≤ 4 := by
  exact (List.length_filter_le _ _).trans (by simp)

theorem dot_bound (ha : Small a) (hb : Small b) (l : List Nat) (k h : Nat) :
    dot l a b k h ≤ l.length * (pkfQ49-1)^2 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons j l ih =>
    rw [dot,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine Nat.add_le_add ih ?_
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (Nat.le_sub_one_of_lt (ha _)) (Nat.le_sub_one_of_lt (hb _))

theorem combined_lt (ha : Small a) (hb : Small b) {l : List Nat} (hl : l.length ≤ 4) (k : Nat) :
    combined l a b k < 2^256 := by
  have h (n : Nat) := Nat.le_trans (dot_bound ha hb l k n) (Nat.mul_le_mul_right _ hl)
  have eq : (4 * (pkfQ49-1)^2)*(1+stride) =
      (4 * (pkfQ49-1)^2) + (4 * (pkfQ49-1)^2)*stride := by rw [Nat.mul_add,Nat.mul_one]
  have bnd : (4 * (pkfQ49-1)^2)*(1+stride) < 2^256 := pkf_mul_bounds.2.1
  rw [eq] at bnd
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (h 0) (Nat.mul_le_mul_right stride (h 4))) bnd

theorem combined_step (a b : Vec) (l : List Nat) (j k : Nat) :
    combined (l ++ [j]) a b k = combined l a b k + get a (k-j) * pairB b j := by
  simp only [combined,dot,List.map_append,List.map_cons,List.map_nil,List.sum_append,
    List.sum_cons,List.sum_nil,Nat.add_zero,pairB,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  ac_rfl

def diagonal (a b : Vec) (k : Nat) := combined (column k) a b k

theorem split_diagonal (ha : Small a) (hb : Small b) (k : Nat) :
    (diagonal a b k &&& (2^128-1)) = dot (column k) a b k 0 ∧
    diagonal a b k >>> 128 = dot (column k) a b k 4 := by
  have small : dot (column k) a b k 0 < 2^128 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (dot_bound ha hb _ _ _)
      (Nat.mul_le_mul_right _ (size_col _))) (by decide)
  unfold diagonal combined stride
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small,
    Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt small,Nat.zero_add]
  exact ⟨rfl,rfl⟩

def coeff (a b : Vec) (k : Nat) :=
  let l := dot (column k) a b k 0
  let h := dot (column (k-4)) a b (k-4) 4
  if k < 4 then l else if k < 11 then l+h else h

theorem coeff_le (ha : Small a) (hb : Small b) (k : Nat) :
    coeff a b k ≤ 8*(pkfQ49-1)^2 := by
  have u (j h : Nat) : dot (column j) a b j h ≤ 4*(pkfQ49-1)^2 :=
    Nat.le_trans (dot_bound ha hb _ _ _) (Nat.mul_le_mul_right _ (size_col _))
  have := u k 0
  have := u (k-4) 4
  dsimp only [coeff]
  split <;> first | omega | (split <;> omega)

def reduceCoeff (a b : Vec) (i : Nat) :=
  (if i == 7 then coeff a b i else coeff a b i + coeff a b (i+8)*pkfW32) % pkfQ49

theorem degree_reduction (ha : Small a) (hb : Small b) (i : Nat) :
    (if i == 7 then coeff a b i else wadd (coeff a b i) (wmul (coeff a b (i+8)) pkfW32)) %
      pkfQ49 = reduceCoeff a b i := by
  have l := coeff_le ha hb i
  have r := coeff_le ha hb (i+8)
  have c := pkf_mul_bounds.2.2.1
  rw [Nat.mul_add,Nat.mul_one] at c
  have h := Nat.lt_of_le_of_lt (Nat.add_le_add l (Nat.mul_le_mul_right pkfW32 r)) c
  rw [wmul_small (by omega),wadd_small (by omega)]; rfl

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.combined_lt
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.combined_step
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.split_diagonal
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.degree_reduction
