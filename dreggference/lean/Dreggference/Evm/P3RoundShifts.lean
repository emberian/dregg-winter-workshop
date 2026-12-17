-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3RoundInputs
import Dsig.Piop.TwistOneBit

/-!
# The shift correlations the round evaluators build

`P3EqTable.shifts u v scratch corr` writes, at `corr + 32 s` for `s < 64`, the correlation of the
six bit coordinates `U` (at `u`) and `V` (at `v`) under a rotation by `s`:
`corrC U V s = Σ_z eq(U, z + s mod 64) · eq(V, z)` (`corrC`, with `tab` the equality weights).
It builds the table from the top coordinate down: stage `k` adds coordinate `4 - k` below the
ones before it, from the table of the coordinates above (`corr_even`, `corr_odd`: shift `2 j`
keeps the new bit, shift `2 j + 1` sets it or carries into the old ones).

`corr_base`, `corr_even` and `corr_odd` are the table's first stage and the two halves of each
later stage, exactly as `shifts` computes them (its slots `0xc40` and `0xc60` hold `y (1 + x)` and
`x + y`).
-/

namespace Dreggference.Evm.P3RoundShifts
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dreggference.Evm.P3OrdinaryTape (tab tab_even tab_odd)
open scoped Dreggference.Evm.P3OrdinaryTape
set_option autoImplicit false

/-! ## The correlations -/

section Ring
variable {R : Type} [LawfulCommRing R]

/-- The correlation of two points under a cyclic shift by `s` of the first. -/
def corrC (U V : List R) (s : Nat) : R :=
  sumTo (fun z => mul (tab U ((z + s) % 2 ^ U.length)) (tab V z)) (2 ^ U.length)

theorem mod_two_mul (a n : Nat) (hn : 0 < n) : (2 * a) % (2 * n) = 2 * (a % n) :=
  Nat.mul_mod_mul_left 2 a n

theorem mod_two_mul_one (a n : Nat) (hn : 0 < n) : (2 * a + 1) % (2 * n) = 2 * (a % n) + 1 := by
  have h1 := Nat.div_add_mod a n
  have h2 := Nat.mod_lt a hn
  generalize a / n = q at h1
  generalize a % n = r at h1 h2 ⊢
  subst h1
  rw [show 2 * (n * q + r) + 1 = (2 * r + 1) + (2 * n) * q by
    rw [Nat.mul_add, ← Nat.mul_assoc]; generalize 2 * n * q = t; omega]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem corrC_mod (U V : List R) (s : Nat) : corrC U V (s % 2 ^ U.length) = corrC U V s := by
  unfold corrC
  apply sumTo_congr
  intro z _
  rw [Nat.add_mod_mod]

variable (two : ∀ x : R, add x x = zero)
include two

theorem corr_even (x y : R) (U V : List R) (j : Nat) :
    corrC (x :: U) (y :: V) (2 * j) = mul (add one (add x y)) (corrC U V j) := by
  unfold corrC
  have hn : 0 < 2 ^ U.length := Nat.two_pow_pos _
  rw [List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2, sumTo_double]
  have e0 : ∀ z, mul (tab (x :: U) ((2 * z + 2 * j) % (2 * 2 ^ U.length))) (tab (y :: V) (2 * z)) =
      mul (mul (add one x) (add one y)) (mul (tab U ((z + j) % 2 ^ U.length)) (tab V z)) := fun z => by
    rw [show 2 * z + 2 * j = 2 * (z + j) by omega, mod_two_mul _ _ hn, tab_even, tab_even]
    ac_rfl
  have e1 : ∀ z, mul (tab (x :: U) ((2 * z + 1 + 2 * j) % (2 * 2 ^ U.length))) (tab (y :: V) (2 * z + 1)) =
      mul (mul x y) (mul (tab U ((z + j) % 2 ^ U.length)) (tab V z)) := fun z => by
    rw [show 2 * z + 1 + 2 * j = 2 * (z + j) + 1 by omega, mod_two_mul_one _ _ hn, tab_odd, tab_odd]
    ac_rfl
  rw [sumTo_congr _ fun z _ => e0 z, sumTo_congr _ fun z _ => e1 z, sumTo_mul_left, sumTo_mul_left,
    ← right_distrib]
  congr 1
  -- (1 + x)(1 + y) + x y = 1 + x + y in characteristic two
  simp only [left_distrib, right_distrib, LawfulCommRing.one_mul, LawfulCommRing.mul_one]
  rw [show add (add (add one x) (add y (mul x y))) (mul x y) = add (add one (add x y)) (add (mul x y) (mul x y)) by
    ac_rfl, two, add_zero]

omit two in
theorem corr_odd (x y : R) (U V : List R) (j : Nat) :
    corrC (x :: U) (y :: V) (2 * j + 1) =
      add (mul (mul x (add one y)) (corrC U V j)) (mul (mul y (add one x)) (corrC U V (j + 1))) := by
  unfold corrC
  have hn : 0 < 2 ^ U.length := Nat.two_pow_pos _
  rw [List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2, sumTo_double]
  have e0 : ∀ z, mul (tab (x :: U) ((2 * z + (2 * j + 1)) % (2 * 2 ^ U.length))) (tab (y :: V) (2 * z)) =
      mul (mul x (add one y)) (mul (tab U ((z + j) % 2 ^ U.length)) (tab V z)) := fun z => by
    rw [show 2 * z + (2 * j + 1) = 2 * (z + j) + 1 by omega, mod_two_mul_one _ _ hn, tab_odd, tab_even]
    ac_rfl
  have e1 : ∀ z, mul (tab (x :: U) ((2 * z + 1 + (2 * j + 1)) % (2 * 2 ^ U.length))) (tab (y :: V) (2 * z + 1)) =
      mul (mul y (add one x)) (mul (tab U ((z + (j + 1)) % 2 ^ U.length)) (tab V z)) := fun z => by
    rw [show 2 * z + 1 + (2 * j + 1) = 2 * (z + (j + 1)) by omega, mod_two_mul _ _ hn, tab_even, tab_odd]
    ac_rfl
  rw [sumTo_congr _ fun z _ => e0 z, sumTo_congr _ fun z _ => e1 z, sumTo_mul_left, sumTo_mul_left]

theorem corr_base (x y : R) :
    corrC [x] [y] 0 = add one (add x y) ∧ corrC [x] [y] 1 = add x y := by
  have h0 := corr_even two x y [] [] 0
  have h1 := corr_odd x y [] [] 0
  have c0 : corrC ([] : List R) [] 0 = one := by
    show add zero (mul one one) = one
    rw [zero_add, LawfulCommRing.mul_one]
  have c1 : corrC ([] : List R) [] 1 = one := by
    show add zero (mul one one) = one
    rw [zero_add, LawfulCommRing.mul_one]
  rw [c0, LawfulCommRing.mul_one] at h0
  rw [c0, c1, LawfulCommRing.mul_one, LawfulCommRing.mul_one] at h1
  refine ⟨h0, h1.trans ?_⟩
  simp only [left_distrib, LawfulCommRing.mul_one]
  rw [show add (add x (mul x y)) (add y (mul y x)) = add (add x y) (add (mul x y) (mul x y)) by
    rw [mul_comm y x]; ac_rfl, two, add_zero]

end Ring

#assert_std_axioms corr_even corr_odd corr_base

end Dreggference.Evm.P3RoundShifts
