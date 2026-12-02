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

Controls (`rejects_no_realLog_*`): the laws admit no structure with `π` or `e` at either end of its
15-digit window, with `π = 22/7`, with the natural logarithm as `log2`, or with `Real.exp` as
`exp2`.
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

/-! ## Controls

The laws of `RealLog` pin `π` and `e` to within `10^-15`: no structure has either constant at
either end of its 15-digit window (the first four, values within `10^-15` of the true constants),
so a weakened law (a non-strict bound, or a window one unit wider) would admit a wrong constant
that these reject. `realLog` shows the window is not empty. The last three reject wrong objects
outright: no structure has `π = 22/7`, uses the natural logarithm for `log2`, or uses `Real.exp`
for `exp2`. -/

/-- No `RealLog ℝ` has `π = 3.141592653589793`, the lower end of the window (`π` exceeds it by
    less than `10^-15`). -/
theorem rejects_no_realLog_with_pi_at_lower : ¬ ∃ R : RealLog ℝ, R.pi = 3141592653589793 / 1000000000000000 := by
  rintro ⟨R, hR⟩
  have h := R.pi_gt
  rw [hR] at h
  norm_num at h

/-- No `RealLog ℝ` has `π = 3.141592653589794`, the upper end of the window. -/
theorem rejects_no_realLog_with_pi_at_upper : ¬ ∃ R : RealLog ℝ, R.pi = 3141592653589794 / 1000000000000000 := by
  rintro ⟨R, hR⟩
  have h := R.pi_lt
  rw [hR] at h
  norm_num at h

/-- No `RealLog ℝ` has `e = 2.718281828459045`, the lower end of the window. -/
theorem rejects_no_realLog_with_e_at_lower : ¬ ∃ R : RealLog ℝ, R.e = 2718281828459045 / 1000000000000000 := by
  rintro ⟨R, hR⟩
  have h := R.e_gt
  rw [hR] at h
  norm_num at h

/-- No `RealLog ℝ` has `e = 2.718281828459046`, the upper end of the window. -/
theorem rejects_no_realLog_with_e_at_upper : ¬ ∃ R : RealLog ℝ, R.e = 2718281828459046 / 1000000000000000 := by
  rintro ⟨R, hR⟩
  have h := R.e_lt
  rw [hR] at h
  norm_num at h

/-- No `RealLog ℝ` has `π = 22/7`: `22/7` is outside the enclosure `pi_lt`. -/
theorem rejects_no_realLog_with_pi_22_7 : ¬ ∃ R : RealLog ℝ, R.pi = 22 / 7 := by
  rintro ⟨R, hR⟩
  have h := R.pi_lt
  rw [hR] at h
  norm_num at h

/-- No `RealLog ℝ` uses the natural logarithm: `Real.log 2 ≠ 1` breaks `log2_two`. -/
theorem rejects_no_realLog_with_natural_log : ¬ ∃ R : RealLog ℝ, R.log2 = Real.log := by
  rintro ⟨R, hR⟩
  have h := R.log2_two
  rw [hR] at h
  have := Real.log_two_lt_d9; norm_num at this; linarith

/-- No `RealLog ℝ` pairs `Real.logb 2` with `exp2 = Real.exp`: `log2 (exp2 1) = 1` would force `e = 2`. -/
theorem rejects_no_realLog_with_exp : ¬ ∃ R : RealLog ℝ, R.log2 = Real.logb 2 ∧ R.exp2 = Real.exp := by
  rintro ⟨R, h2, he⟩
  have h := R.log2_exp2 1
  rw [h2, he] at h
  have hx : Real.exp 1 = 2 := by
    have := Real.rpow_logb (b := 2) (x := Real.exp 1) two_pos (by norm_num) (Real.exp_pos 1)
    rw [h, Real.rpow_one] at this; exact this.symm
  have := e_lo; rw [hx] at this; norm_num at this

end HfhssReal
