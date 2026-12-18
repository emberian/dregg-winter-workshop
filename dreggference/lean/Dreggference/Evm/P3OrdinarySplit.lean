-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3OrdinaryMeaning

/-!
# The ordinary gates' share of the verifier's last check

`NativePaymentSound.closeAt` checks the wiring sumcheck against the constant
`P.constant u g e` and against `mle (dup (P.weight u g e)).tab v` of the
program `P = (P3S03Program.system basis pub).program`. Both split along the
gate bits: the round gates below `64 * start`, the ordinary gates from there
on, and (for the weights) the masks.

* `constant_split`: the constant is `roundConst + ordConst`.
* `weight_split`: at a table point `s :: w`, `s` the share coordinate, the
  extension of the weights is `roundMatrix + ordMatrix + maskMatrix` at `w`.
* `mle_dup`: `dup` repeats every weight on both shares, so its extension does
  not depend on the share coordinate.
-/
namespace Dreggference.Evm.P3OrdinaryTape
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dreggference.Evm.NativePaymentSound Dreggference.Evm.P3S03Program Dreggference.Evm.P3Linear

variable {R : Type} [LawfulIntegralDomain R]

/-- The extension of `dup w` with the share coordinate lowest is the
extension of `w` at the remaining coordinates. -/
theorem mle_dup (w : Nat → R) (s : R) (xs : List R) : mle (dup w).tab (s :: xs) = mle w xs := by
  show mle (foldLow (fun i => w (i / 2)) s) xs = mle w xs
  congr 1
  funext j
  show add (w (2 * j / 2)) (mul s (sub (w ((2 * j + 1) / 2)) (w (2 * j / 2)))) = w j
  rw [show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega, sub_self, mul_zero, add_zero]

/-- The extension of a table is that of its part off a set of indices plus
that of its part on it. -/
theorem mle_ite_split (P : Nat → Prop) [DecidablePred P] (f : Nat → R) (u : List R) :
    add (mle (fun i => if ¬ P i then f i else zero) u)
      (mle (fun i => if P i then f i else zero) u) = mle f u := by
  rw [← mle_add]
  congr 1
  funext i
  by_cases h : P i
  · rw [ite_eq_right (Classical.not_not.2 h), ite_eq_left h, zero_add]
  · rw [ite_eq_left h, ite_eq_right h, add_zero]

theorem mle_horner (a b c : Nat → R) (g : R) (u : List R) :
    mle (fun i => add (a i) (mul g (add (b i) (mul g (c i))))) u =
      add (mle a u) (mul g (add (mle b u) (mul g (mle c u)))) := by
  rw [mle_add, mle_scale, mle_add, mle_scale]

/-- **The constant of the S03 program is the round gates' constant plus the
ordinary gates' constant.** -/
theorem constant_split (basis : Nat → R) (pub : List (BitVec 64)) (u : List R) (g e : R) :
    (system basis pub).program.constant u g e = add (roundConst pub u g) (ordConst pub u g) := by
  unfold roundConst ordConst
  rw [mle_ite_split, mle_horner]
  rfl

theorem regroup_sides (a a' b b' c c' g : R) :
    add (add a a') (mul g (add (add b b') (mul g (add c c')))) =
      add (add a (mul g (add b (mul g c)))) (add a' (mul g (add b' (mul g c')))) := by
  rw [left_distrib g c c', add_add_add_comm b b', left_distrib g, add_add_add_comm a a']

/-- **The extension of the S03 weights at a table point is the round gates'
matrix plus the ordinary gates' matrix plus the masks' matrix**, at the point
without its share coordinate. -/
theorem weight_split (basis : Nat → R) (pub : List (BitVec 64)) (u : List R) (g e s : R)
    (w : List R) :
    mle (dup ((system basis pub).program.weight u g e)).tab (s :: w) =
      add (add (roundMatrix pub u g w) (ordMatrix pub u g w)) (maskMatrix basis u g e w) := by
  rw [mle_dup]
  unfold roundMatrix ordMatrix maskMatrix
  rw [← mle_add, ← mle_add]
  congr 1
  funext j
  unfold roundWeight ordWeight maskWeight
  rw [mle_ite_split, mle_horner]
  show add (add (add (mle _ u) _) (mul g (add (add (mle _ u) _) (mul g (add (mle _ u) _))))) _ = _
  rw [regroup_sides, add_assoc]
  rfl

end Dreggference.Evm.P3OrdinaryTape

open Dreggference.Evm.P3OrdinaryTape in
#assert_std_axioms mle_dup constant_split weight_split
