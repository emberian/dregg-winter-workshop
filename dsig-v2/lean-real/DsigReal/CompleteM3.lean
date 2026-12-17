import DsigReal.Complete

/-!
# `DsigReal.CompleteM3` — the `a = -3` complete formulas satisfy `Law`

`addM3` and `dblM3` are Renes–Costello–Batina 2016, Algorithms 4 and 6, for `y² = x³ - 3 x + b`,
over any field, step for step as `Dsig.Curves.P256.add` and `dbl` compute them over `Fin p`.
`lawM3 b` proves the identities of `DsigReal.Complete.Law` for them: each is a polynomial identity
modulo the curve equations of the input points (and the slope's defining equation), checked by
`linear_combination` with an explicit certificate. With `rep_add` and `rep_dbl` this is RCB16
Theorem 1 for P-256's formulas.
-/

namespace DsigReal.Complete

set_option autoImplicit false

variable {F : Type*} [Field F]

/-- Renes–Costello–Batina 2016, Algorithm 4 (complete addition, `a = -3`), in the grouping of
`Dsig.Curves.P256.add`. -/
def addM3 (b : F) (P Q : Pt F) : Pt F :=
  let t0 := P.X * Q.X
  let t1 := P.Y * Q.Y
  let t2 := P.Z * Q.Z
  let t3 := (P.X + P.Y) * (Q.X + Q.Y) - (t0 + t1)
  let t4 := (P.Y + P.Z) * (Q.Y + Q.Z) - (t1 + t2)
  let t5 := (P.X + P.Z) * (Q.X + Q.Z) - (t0 + t2)
  let u := t5 - b * t2
  let u3 := u + u + u
  let xa := t1 + u3
  let za := t1 - u3
  let t23 := t2 + t2 + t2
  let v := b * t5 - t23 - t0
  let ya := v + v + v
  let t0a := t0 + t0 + t0 - t23
  ⟨t3 * xa - t4 * ya, xa * za + t0a * ya, t4 * za + t3 * t0a⟩

/-- Renes–Costello–Batina 2016, Algorithm 6 (doubling, `a = -3`), in the grouping of
`Dsig.Curves.P256.dbl`. -/
def dblM3 (b : F) (P : Pt F) : Pt F :=
  let t0 := P.X * P.X
  let t1 := P.Y * P.Y
  let t2 := P.Z * P.Z
  let xy := P.X * P.Y
  let t3 := xy + xy
  let xz := P.X * P.Z
  let z0 := xz + xz
  let yz := P.Y * P.Z
  let t4 := yz + yz
  let t23 := t2 + t2 + t2
  let u := b * t2 - z0
  let y0 := u + u + u
  let xl := t1 - y0
  let yl := t1 + y0
  let v := b * z0 - t23 - t0
  let zl := v + v + v
  let t0l := t0 + t0 + t0 - t23
  let m := t4 * t1
  let m2 := m + m
  ⟨xl * t3 - t4 * zl, xl * yl + t0l * zl, m2 + m2⟩

/-- The identities of `Law` for these formulas on `y² = x³ + -3 x + b`. -/
theorem lawM3 (b : F) : Law (-3) b (addM3 b) (dblM3 b) where
  add_smul c d A B := by ext <;> simp only [addM3, smul_X, smul_Y, smul_Z] <;> ring
  dbl_smul c A := by ext <;> simp only [dblM3, smul_X, smul_Y, smul_Z] <;> ring
  oo := by ext <;> simp only [addM3, O] <;> ring
  oa x y := by ext <;> simp only [addM3, O, aff, smul_X, smul_Y, smul_Z] <;> ring
  ao x y := by ext <;> simp only [addM3, O, aff, smul_X, smul_Y, smul_Z] <;> ring
  ne_X x1 y1 x2 y2 l h1 h2 hx hl := by
    refine mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.2 hx)) ?_
    simp only [addM3, aff]
    linear_combination (-3*b*y1 + 2*b*y2 - 3*x1^2*x2*y2 - 3*x1*x2^2*y1 + 3*x1*x2^2*y2 + 3*x1*y1 + 3*x1*y2 + 2*x2^3*y2 + 6*x2*y1 - 9*x2*y2 - y1^2*y2 + y1*y2^2 + y2^3) * h1 + (3*b*y1 - 2*b*y2 + 3*x1^3*y1 + x1^3*y2 + 3*x1^2*x2*y1 - 3*x1^2*x2*y2 - 3*x1*x2^2*y1 - 12*x1*y1 + 3*x1*y2 + 3*x2*y1 + 3*x2*y2 - y1*y2^2) * h2 - (3*b*y1 + 3*b*y2 + 3*x1^2*x2*y2 + 3*x1*x2^2*y1 - 3*x1*y1 - 6*x1*y2 - 6*x2*y1 - 3*x2*y2 + y1^2*y2 + y1*y2^2) * (l * (x1 - x2) + (y1 - y2)) * hl
  ne_Y x1 y1 x2 y2 l h1 h2 hx hl := by
    refine mul_left_cancel₀ (pow_ne_zero 3 (sub_ne_zero.2 hx)) ?_
    simp only [addM3, aff]
    linear_combination (3*b^2 + 12*b*x1*x2^2 - 12*b*x1 - 6*b*x2^3 - 6*b*x2 + 3*b*y1^2 - 5*b*y1*y2 - 2*b*y2^2 + 9*x1^2*x2^4 - 18*x1^2*x2^2 + 3*x1^2*x2*y1*y2 - 15*x1^2*x2*y2^2 + 9*x1^2 - 6*x1*x2^5 - 12*x1*x2^3 + 3*x1*x2^2*y1^2 - 6*x1*x2^2*y1*y2 + 15*x1*x2^2*y2^2 + 18*x1*x2 - 3*x1*y1^2 + 15*x1*y2^2 + 12*x2^4 - 2*x2^3*y1*y2 - 2*x2^3*y2^2 - 6*x2*y1^2 + 15*x2*y1*y2 - 9*x2*y2^2 + y1^3*y2 - 2*y1^2*y2^2 + 2*y2^4) * h1 + (-3*b^2 + 6*b*x1^3 - 27*b*x1^2*x2 + 15*b*x1*x2^2 + 21*b*x1 - 3*b*x2 + 5*b*y1*y2 - b*y2^2 - 9*x1^5*x2 + 6*x1^4*x2^2 + 3*x1^4 + 42*x1^3*x2 + 2*x1^3*y1*y2 + 2*x1^3*y2^2 - 27*x1^2*x2^2 + 6*x1^2*x2*y1*y2 - 3*x1^2*x2*y2^2 - 45*x1^2 - 3*x1*x2^2*y1*y2 + 27*x1*x2 - 15*x1*y1*y2 - 9*x2^2 + 3*x2*y2^2 - y1*y2^3) * h2 + (3*b*y1 + 3*b*y2 + 3*x1^2*x2*y2 + 3*x1*x2^2*y1 - 3*x1*y1 - 6*x1*y2 - 6*x2*y1 - 3*x2*y2 + y1^2*y2 + y1*y2^2) * ((l * (x1 - x2))^2 + l * (x1 - x2) * (y1 - y2) + (y1 - y2)^2 - (2 * x1 + x2) * (x1 - x2)^2) * hl
  ne_Z x1 y1 x2 y2 m h1 h2 hm := by
    simp only [addM3, aff]
    linear_combination (-y1 - 2*y2) * h1 + (-2*y1 - y2) * h2 - ((m * (x1 - x2))^2 + m * (x1 - x2) * (y1 + y2) + (y1 + y2)^2 - (2 * x1 + x2) * (x1 - x2)^2) * hm
  db_X x y l h hw hl := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hw) ?_
    simp only [addM3, aff]
    linear_combination (54*x^4*y - 108*x^2*y + 24*x*y^3 + 54*y) * h - (6*b*y + 6*x^3*y - 18*x*y + 2*y^3) * (l * (2 * y) + (3 * x^2 + -3)) * hl
  db_Y x y l h hw hl := by
    refine mul_left_cancel₀ (pow_ne_zero 3 hw) ?_
    simp only [addM3, aff]
    linear_combination (72*b*y^3 - 162*x^6*y + 486*x^4*y - 486*x^2*y - 144*x*y^3 + 24*y^5 + 162*y) * h + (6*b*y + 6*x^3*y - 18*x*y + 2*y^3) * ((l * (2 * y))^2 + l * (2 * y) * (3 * x^2 + -3) + (3 * x^2 + -3)^2 - 3 * x * (2 * y)^2) * hl
  db_Z x y h := by
    simp only [addM3, aff]
    linear_combination (-6*y) * h
  op_X x y := by simp only [addM3, aff]; ring
  op_Z x y := by simp only [addM3, aff]; ring
  op_Y x y l h hl := by
    simp only [addM3, aff]
    linear_combination (9*b - 27*x^3 + 9*x + 9*y^2) * h + ((l * (2 * y))^2 + l * (2 * y) * (3 * x^2 + -3) + (3 * x^2 + -3)^2 - 3 * x * (2 * y)^2) * hl
  dbl_O := by ext <;> simp only [dblM3, O] <;> ring
  dbl_aff x y h := by
    ext
    · simp only [dblM3, addM3, aff]
      ring
    · simp only [dblM3, addM3, aff]
      ring
    · simp only [dblM3, addM3, aff]
      linear_combination (6*y) * h

end DsigReal.Complete
