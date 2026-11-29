import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Hfhss.ConcreteSecurity.Rows

/-!
# The real numbers satisfy `RealLog` (`HfhssReal/RealLog.lean`)

`realLog : RealLog ℝ` takes `log2 = Real.logb 2`, `exp2 x = 2 ^ x` (`Real.rpow`), `pi = Real.pi` and
`e = Real.exp 1`. The laws are Mathlib lemmas; the 15-digit enclosures of `π` and `e` follow from
`Real.pi_gt_d20`, `Real.pi_lt_d20` and `Real.exp_one_near_20`.

With it every statement of `Hfhss.ConcreteSecurity` quantified over `RealLog` specialises to the
real logarithm, `π` and `e` (`HfhssReal/Rows.lean`).

Teeth: the enclosures are tight to one unit of `10^-15` on both sides (`tooth_pi_*`, `tooth_e_*`), and
the natural logarithm, which a careless instance might use, violates `log2 2 = 1`
(`tooth_natural_log_is_not_log2`).
-/

namespace HfhssReal

open Hfhss.ConcreteSecurity

/-- The natural-number cast `RealLog` statements use on `ℝ` is Mathlib's. -/
theorem grind_natCast_eq (n : ℕ) : (@Nat.cast ℝ Lean.Grind.Semiring.natCast n) = (n : ℝ) := rfl

theorem pi_lo : (3141592653589793 : ℝ) < 1000000000000000 * Real.pi := by
  have := Real.pi_gt_d20; norm_num at this ⊢; linarith

theorem pi_hi : (1000000000000000 : ℝ) * Real.pi < 3141592653589794 := by
  have := Real.pi_lt_d20; norm_num at this ⊢; linarith

theorem e_lo : (2718281828459045 : ℝ) < 1000000000000000 * Real.exp 1 := by
  have h := Real.exp_one_near_20
  rw [abs_le] at h
  norm_num at h ⊢; linarith [h.1]

theorem e_hi : (1000000000000000 : ℝ) * Real.exp 1 < 2718281828459046 := by
  have h := Real.exp_one_near_20
  rw [abs_le] at h
  norm_num at h ⊢; linarith [h.2]

/-- The real logarithm to base 2, `2 ^ x`, `π` and `e`. -/
noncomputable def realLog : RealLog ℝ where
  log2 := Real.logb 2
  exp2 := fun x => (2 : ℝ) ^ x
  log2_mul := fun _ _ hx hy => Real.logb_mul hx.ne' hy.ne'
  log2_lt := fun _ _ hx h => Real.logb_lt_logb one_lt_two hx h
  log2_two := Real.logb_self_eq_one one_lt_two
  exp2_pos := fun x => Real.rpow_pos_of_pos two_pos x
  log2_exp2 := fun _ => Real.logb_rpow two_pos (by norm_num)
  pi := Real.pi
  e := Real.exp 1
  pi_gt := by simpa only [grind_natCast_eq, Nat.cast_ofNat] using pi_lo
  pi_lt := by simpa only [grind_natCast_eq, Nat.cast_ofNat] using pi_hi
  e_gt := by simpa only [grind_natCast_eq, Nat.cast_ofNat] using e_lo
  e_lt := by simpa only [grind_natCast_eq, Nat.cast_ofNat] using e_hi

@[simp] theorem realLog_log2 : realLog.log2 = Real.logb 2 := rfl
@[simp] theorem realLog_exp2 (x : ℝ) : realLog.exp2 x = (2 : ℝ) ^ x := rfl
@[simp] theorem realLog_pi : realLog.pi = Real.pi := rfl
@[simp] theorem realLog_e : realLog.e = Real.exp 1 := rfl

/-! ## Teeth -/

/-- `π` is not above `3.141592653589794`: the upper end of the enclosure cannot move down a unit. -/
theorem tooth_pi_not_above : ¬ ((3141592653589794 : ℝ) < 1000000000000000 * Real.pi) := by
  have := pi_hi; intro h; linarith

/-- `π` is above `3.141592653589793`, not merely `3.141592653589792`: the lower end is attained. -/
theorem tooth_pi_not_below : ¬ ((1000000000000000 : ℝ) * Real.pi < 3141592653589793) := by
  have := pi_lo; intro h; linarith

theorem tooth_e_not_above : ¬ ((2718281828459046 : ℝ) < 1000000000000000 * Real.exp 1) := by
  have := e_hi; intro h; linarith

theorem tooth_e_not_below : ¬ ((1000000000000000 : ℝ) * Real.exp 1 < 2718281828459045) := by
  have := e_lo; intro h; linarith

/-- The natural logarithm violates `log2 2 = 1`, so it cannot stand in for `log2`. -/
theorem tooth_natural_log_is_not_log2 : Real.log 2 ≠ 1 := by
  have := Real.log_two_lt_d9; norm_num at this; intro h; linarith

/-- `Real.exp` violates `log2 (exp2 x) = x` at `x = 1`, so it cannot stand in for `exp2`. -/
theorem tooth_exp_is_not_exp2 : Real.logb 2 (Real.exp 1) ≠ 1 := by
  intro h
  have h2 : Real.exp 1 = 2 := by
    have := Real.rpow_logb (b := 2) (x := Real.exp 1) two_pos (by norm_num) (Real.exp_pos 1)
    rw [h, Real.rpow_one] at this; exact this.symm
  have := e_lo; rw [h2] at this; norm_num at this

end HfhssReal
