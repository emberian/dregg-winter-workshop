import DsigReal.Complete

/-!
# `DsigReal.CompleteA0` — the `a = 0` complete formulas satisfy `Law`

`add0` and `dbl0` are Renes–Costello–Batina 2016, Algorithms 7 and 9, for `y² = x³ + b` with the
constant `b3 = 3 b`, over any field, step for step as `Dsig.Curves.Secp256k1.add` and `dbl` compute
them over `Fin p`. `law0 b` proves the identities of `DsigReal.Complete.Law` for them: each is a
polynomial identity modulo the curve equations of the input points (and the slope's defining
equation), checked by `linear_combination` with an explicit certificate. With `rep_add` and
`rep_dbl` this is RCB16 Theorem 1 for secp256k1's formulas.
-/

namespace DsigReal.Complete

set_option autoImplicit false

variable {F : Type*} [Field F]

/-- Renes–Costello–Batina 2016, Algorithm 7 (complete addition, `a = 0`), with `b3 = 3 b`, in the
grouping of `Dsig.Curves.Secp256k1.add`. -/
def add0 (b3 : F) (P Q : Pt F) : Pt F :=
  let t0 := P.X * Q.X
  let t1 := P.Y * Q.Y
  let t2 := P.Z * Q.Z
  let t3 := (P.X + P.Y) * (Q.X + Q.Y) - (t0 + t1)
  let t4 := (P.Y + P.Z) * (Q.Y + Q.Z) - (t1 + t2)
  let y3 := (P.X + P.Z) * (Q.X + Q.Z) - (t0 + t2)
  let x0 := t0 + t0 + t0
  let bz := b3 * t2
  let z3 := t1 + bz
  let t1' := t1 - bz
  let by3 := b3 * y3
  ⟨t3 * t1' - t4 * by3, t1' * z3 + by3 * x0, z3 * t4 + x0 * t3⟩

/-- Renes–Costello–Batina 2016, Algorithm 9 (doubling, `a = 0`), in the grouping of
`Dsig.Curves.Secp256k1.dbl`. -/
def dbl0 (b3 : F) (P : Pt F) : Pt F :=
  let t0 := P.Y * P.Y
  let a2 := t0 + t0
  let a4 := a2 + a2
  let z8 := a4 + a4
  let t1 := P.Y * P.Z
  let t2 := b3 * (P.Z * P.Z)
  let x3 := t2 * z8
  let y3 := t0 + t2
  let z3 := t1 * z8
  let t0' := t0 - (t2 + t2 + t2)
  let xy := P.X * P.Y
  ⟨t0' * xy + t0' * xy, x3 + t0' * y3, z3⟩

/-- The identities of `Law` for these formulas on `y² = x³ + 0 x + b`. -/
theorem law0 (b : F) : Law (0) b (add0 (3 * b)) (dbl0 (3 * b)) where
  add_smul c d A B := by ext <;> simp only [add0, smul_X, smul_Y, smul_Z] <;> ring
  dbl_smul c A := by ext <;> simp only [dbl0, smul_X, smul_Y, smul_Z] <;> ring
  oo := by ext <;> simp only [add0, O] <;> ring
  oa x y := by ext <;> simp only [add0, O, aff, smul_X, smul_Y, smul_Z] <;> ring
  ao x y := by ext <;> simp only [add0, O, aff, smul_X, smul_Y, smul_Z] <;> ring
  ne_X x1 y1 x2 y2 l h1 h2 hx hl := by
    refine mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.2 hx)) ?_
    simp only [add0, aff]
    linear_combination (-3*b*y1 + 2*b*y2 - 3*x1^2*x2*y2 - 3*x1*x2^2*y1 + 3*x1*x2^2*y2 + 2*x2^3*y2 - y1^2*y2 + y1*y2^2 + y2^3) * h1 + (3*b*y1 - 2*b*y2 + 3*x1^3*y1 + x1^3*y2 + 3*x1^2*x2*y1 - 3*x1^2*x2*y2 - 3*x1*x2^2*y1 - y1*y2^2) * h2 - (3*b*y1 + 3*b*y2 + 3*x1^2*x2*y2 + 3*x1*x2^2*y1 + y1^2*y2 + y1*y2^2) * (l * (x1 - x2) + (y1 - y2)) * hl
  ne_Y x1 y1 x2 y2 l h1 h2 hx hl := by
    refine mul_left_cancel₀ (pow_ne_zero 3 (sub_ne_zero.2 hx)) ?_
    simp only [add0, aff]
    linear_combination (3*b^2 + 12*b*x1*x2^2 - 6*b*x2^3 + 3*b*y1^2 - 5*b*y1*y2 - 2*b*y2^2 + 9*x1^2*x2^4 + 3*x1^2*x2*y1*y2 - 15*x1^2*x2*y2^2 - 6*x1*x2^5 + 3*x1*x2^2*y1^2 - 6*x1*x2^2*y1*y2 + 15*x1*x2^2*y2^2 - 2*x2^3*y1*y2 - 2*x2^3*y2^2 + y1^3*y2 - 2*y1^2*y2^2 + 2*y2^4) * h1 + (-3*b^2 + 6*b*x1^3 - 27*b*x1^2*x2 + 15*b*x1*x2^2 + 5*b*y1*y2 - b*y2^2 - 9*x1^5*x2 + 6*x1^4*x2^2 + 2*x1^3*y1*y2 + 2*x1^3*y2^2 + 6*x1^2*x2*y1*y2 - 3*x1^2*x2*y2^2 - 3*x1*x2^2*y1*y2 - y1*y2^3) * h2 + (3*b*y1 + 3*b*y2 + 3*x1^2*x2*y2 + 3*x1*x2^2*y1 + y1^2*y2 + y1*y2^2) * ((l * (x1 - x2))^2 + l * (x1 - x2) * (y1 - y2) + (y1 - y2)^2 - (2 * x1 + x2) * (x1 - x2)^2) * hl
  ne_Z x1 y1 x2 y2 m h1 h2 hm := by
    simp only [add0, aff]
    linear_combination (-y1 - 2*y2) * h1 + (-2*y1 - y2) * h2 - ((m * (x1 - x2))^2 + m * (x1 - x2) * (y1 + y2) + (y1 + y2)^2 - (2 * x1 + x2) * (x1 - x2)^2) * hm
  db_X x y l h hw hl := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hw) ?_
    simp only [add0, aff]
    linear_combination (54*x^4*y + 24*x*y^3) * h - (6*b*y + 6*x^3*y + 2*y^3) * (l * (2 * y) + (3 * x^2 + 0)) * hl
  db_Y x y l h hw hl := by
    refine mul_left_cancel₀ (pow_ne_zero 3 hw) ?_
    simp only [add0, aff]
    linear_combination (72*b*y^3 - 162*x^6*y + 24*y^5) * h + (6*b*y + 6*x^3*y + 2*y^3) * ((l * (2 * y))^2 + l * (2 * y) * (3 * x^2 + 0) + (3 * x^2 + 0)^2 - 3 * x * (2 * y)^2) * hl
  db_Z x y h := by
    simp only [add0, aff]
    linear_combination (-6*y) * h
  op_X x y := by simp only [add0, aff]; ring
  op_Z x y := by simp only [add0, aff]; ring
  op_Y x y l h hl := by
    simp only [add0, aff]
    linear_combination (9*b - 27*x^3 + 9*y^2) * h + ((l * (2 * y))^2 + l * (2 * y) * (3 * x^2 + 0) + (3 * x^2 + 0)^2 - 3 * x * (2 * y)^2) * hl
  dbl_O := by ext <;> simp only [dbl0, O] <;> ring
  dbl_aff x y h := by
    ext
    · simp only [dbl0, add0, aff]
      ring
    · simp only [dbl0, add0, aff]
      linear_combination (18*b) * h
    · simp only [dbl0, add0, aff]
      linear_combination (6*y) * h

end DsigReal.Complete
