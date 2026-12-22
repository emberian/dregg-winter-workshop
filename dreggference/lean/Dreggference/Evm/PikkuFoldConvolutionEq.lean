-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldConvolution

/-! The eleven packed diagonals, realigned and reduced by Y^8 = w32, agree coefficient by coefficient with the independent convolution. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

/-- Which pair of indices contributes and whether it wraps by Y^8. -/
private abbrev Term := Nat × Nat × Bool

private def stripe (k h : Nat) (wrap : Bool) : List Term :=
  (column k).map fun j => (k-j,j+h,wrap)

private def unfolded (k : Nat) (wrap : Bool) :=
  if k < 4 then stripe k 0 wrap
  else if k < 11 then stripe k 0 wrap ++ stripe (k-4) 4 wrap
  else stripe (k-4) 4 wrap

private def emitted (i : Nat) :=
  if i == 7 then unfolded i false else unfolded i false ++ unfolded (i+8) true

private def reference (i : Nat) : List Term :=
  (List.range 8).map fun j => (j,(i+8-j)%8,decide (j>i))

private theorem indices : ∀ i : Fin 8, List.Perm (emitted i.val) (reference i.val) := by
  decide +kernel

private def factor (w : Bool) := if w then pkfW32 else 1
private def term (a b : Vec) (x : Term) := get a x.1 * get b x.2.1 * factor x.2.2

private theorem stripe_sum (k h : Nat) (a b : Vec) (w : Bool) :
    ((stripe k h w).map (term a b)).sum = dot (column k) a b k h * factor w := by
  unfold stripe dot
  generalize column k = l
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,Nat.add_mul]
    rfl

private theorem full_sum (k : Nat) (a b : Vec) (w : Bool) :
    ((unfolded k w).map (term a b)).sum = coeff a b k * factor w := by
  dsimp only [unfolded,coeff]
  split
  · exact stripe_sum _ _ _ _ _
  · split
    · rw [List.map_append,List.sum_append,stripe_sum,stripe_sum,Nat.add_mul]
    · exact stripe_sum _ _ _ _ _

private theorem emitted_sum (i : Nat) (a b : Vec) :
    ((emitted i).map (term a b)).sum % pkfQ49 = reduceCoeff a b i := by
  unfold emitted reduceCoeff
  split
  · rw [full_sum,show factor false = 1 by rfl,Nat.mul_one]
  · rw [List.map_append,List.sum_append,full_sum,full_sum,
      show factor false = 1 by rfl,Nat.mul_one]
    rfl

private theorem ref_sum (i : Nat) (a b : Vec) :
    ((reference i).map (term a b)).sum =
    sum 8 (fun j => get a j * get b ((i+8-j)%8) * (if j>i then pkfW32 else 1)) := by
  unfold reference sum
  rw [List.map_map,List.sum_eq_foldl_nat,List.foldl_map]
  simp only [Function.comp_def,term,factor,decide_eq_true_eq]

theorem coeff_eq (a b : Vec) (i : Nat) (hi : i < 8) :
    reduceCoeff a b i = get (Reference.mul a b) i := by
  have h : List.Perm (emitted i) (reference i) := indices ⟨i,hi⟩
  rw [← emitted_sum, (h.map (term a b)).sum_nat,ref_sum,Reference.mul,tab_get _ _ _ hi]

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.coeff_eq
