import DsigReal.Complete
import Jaune.EC

/-!
# `DsigReal.JauneJacobian` — Jaune's Jacobian formulas compute the group law on `y² = x³ + b`

Jaune's `secp256k1.recover` multiplies in Jacobian coordinates (`(X : Y : Z)` for the affine
point `(X / Z², Y / Z³)`) with EFD's `dbl-2009-l` (`Jacobian.double`), `add-2007-bl`
(`Jacobian.add`) and `madd-2007-bl` (`Jacobian.mixedAdd`), each with explicit branches for the
identity, equal and opposite points. These formulas are generic in the field; here they run over
a field `F` on a short Weierstrass curve `W` with `a₁ = a₂ = a₃ = a₄ = 0`, `2 ≠ 0` and no point of
order two (`x³ + b` has no root).

`JRep W A P`: the triple `A` represents the point `P` (`Z = 0` for `0`; `Z ≠ 0`, `X = x Z²`,
`Y = y Z³` for `(x, y)`). `rep_double`, `rep_add`, `rep_mixedAdd`: the three formulas carry
representatives of `P` and `Q` to a representative of `P + Q` (of `P + P`). `rep_ofAffine`,
`rep_infinity`, `toAffine_eq` connect them with affine points. Each identity is a
`linear_combination` over the field with the slope's defining equation.
-/

namespace DsigReal.JauneJacobian

open WeierstrassCurve WeierstrassCurve.Affine DsigReal.Complete
open Jaune.EllipticCurve (Jacobian.double Jacobian.add Jacobian.mixedAdd Jacobian.ofAffine
  Jacobian.toAffine Jacobian.infinity Jacobian.isInfinity Jacobian.canonicalize)

set_option autoImplicit false

variable {F : Type} [Field F]

/-- `A` represents `P` in Jacobian coordinates. -/
def JRep (W : WeierstrassCurve.Affine F) (A : Jaune.EllipticCurve.JacobianPoint F) :
    W.Point → Prop
  | .zero => A.z = 0
  | .some x y _ => A.z ≠ 0 ∧ A.x = x * A.z ^ 2 ∧ A.y = y * A.z ^ 3

variable {W : WeierstrassCurve.Affine F}

@[simp] theorem jrep_zero {A : Jaune.EllipticCurve.JacobianPoint F} : JRep W A 0 ↔ A.z = 0 :=
  Iff.rfl

theorem jrep_some {A : Jaune.EllipticCurve.JacobianPoint F} {x y : F} (h : W.Nonsingular x y) :
    JRep W A (.some x y h) ↔ A.z ≠ 0 ∧ A.x = x * A.z ^ 2 ∧ A.y = y * A.z ^ 3 := Iff.rfl

theorem rep_infinity : JRep W (Jacobian.infinity : Jaune.EllipticCurve.JacobianPoint F) 0 := rfl

/-- A representative of a finite point, written out. -/
theorem jrep_some_mk {x y Z : F} (h : W.Nonsingular x y) (hZ : Z ≠ 0) :
    JRep W ⟨x * Z ^ 2, y * Z ^ 3, Z⟩ (.some x y h) := ⟨hZ, rfl, rfl⟩

theorem eq_mk_of_jrep {A : Jaune.EllipticCurve.JacobianPoint F} {x y : F} {h : W.Nonsingular x y}
    (hA : JRep W A (.some x y h)) : A = ⟨x * A.z ^ 2, y * A.z ^ 3, A.z⟩ := by
  obtain ⟨_, hx, hy⟩ := hA
  cases A; simp_all

/-- `y² = x³ + b` over a field with `2 ≠ 0` and no point of order two. -/
structure Short (W : WeierstrassCurve.Affine F) : Prop where
  a₁ : W.a₁ = 0
  a₂ : W.a₂ = 0
  a₃ : W.a₃ = 0
  a₄ : W.a₄ = 0
  two : (2 : F) ≠ 0
  root : ∀ x : F, x ^ 3 + W.a₄ * x + W.a₆ ≠ 0

section Curve

variable [DecidableEq F] (hW : Short W)
include hW

omit [DecidableEq F] in
theorem y_ne_zero {x y : F} (h : W.Equation x y) : y ≠ 0 := fun hy =>
  hW.root _ (root_of hW.a₁ hW.a₂ hW.a₃ h hy)

/-- The tangent slope at a point with `y ≠ -y`. -/
theorem slope_dbl {x y : F} (hy : y ≠ W.negY x y) (hw : 2 * y ≠ 0) :
    W.slope x x y y * (2 * y) = 3 * x ^ 2 := by
  rw [slope_of_Y_ne rfl hy, negY_eq hW.a₁ hW.a₃, hW.a₁, hW.a₂, hW.a₄, show y - -y = 2 * y by ring,
    div_mul_cancel₀ _ hw]
  ring

/-- **Doubling** (`dbl-2009-l`). -/
theorem rep_double {A : Jaune.EllipticCurve.JacobianPoint F} {P : W.Point} (hA : JRep W A P) :
    JRep W (Jacobian.double A) (P + P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def, add_zero]
    have hz : A.z = 0 := hA
    simp [Jacobian.double, Jacobian.isInfinity, hz, Jacobian.infinity]
  · have e := eq_of hW.a₁ hW.a₂ hW.a₃ h.1
    have hy0 := y_ne_zero hW h.1
    have hw : 2 * y ≠ 0 := mul_ne_zero hW.two hy0
    have hne : y ≠ W.negY x y := by
      rw [negY_eq hW.a₁ hW.a₃]; intro h'; exact hw (by linear_combination h')
    have hl := slope_dbl hW hne hw
    rw [Point.add_of_Y_ne hne]
    rw [eq_mk_of_jrep hA]
    obtain ⟨hZ, -, -⟩ := hA
    generalize A.z = Z at hZ ⊢
    have hY : y * Z ^ 3 ≠ 0 := mul_ne_zero hy0 (pow_ne_zero 3 hZ)
    simp only [Jacobian.double, Jacobian.isInfinity, hZ, hY, decide_false, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · show (y * Z ^ 3 + y * Z ^ 3) * Z ≠ 0
      rw [show (y * Z ^ 3 + y * Z ^ 3) * Z = 2 * y * Z ^ 4 by ring]
      exact mul_ne_zero hw (pow_ne_zero 4 hZ)
    · rw [addX_eq hW.a₁ hW.a₂]
      linear_combination (-((W.slope x x y y) * (2 * y) + 3 * x ^ 2) * Z ^ 8) * hl
    · rw [addY_eq hW.a₁ hW.a₂ hW.a₃]
      linear_combination
        (Z ^ 12 * (((W.slope x x y y) * (2 * y)) ^ 2 + (W.slope x x y y) * (2 * y) * (3 * x ^ 2) + (3 * x ^ 2) ^ 2 - 12 * x * y ^ 2)) * hl

omit [DecidableEq F] in
/-- `x₁ = x₂` with `y₁ ≠ y₂` on the curve makes the points opposite. -/
theorem neg_of_ne {x₁ y₁ y₂ : F} (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₁ y₂) (hy : y₁ ≠ y₂) :
    y₁ = W.negY x₁ y₂ := by
  have e₁ := eq_of hW.a₁ hW.a₂ hW.a₃ h₁
  have e₂ := eq_of hW.a₁ hW.a₂ hW.a₃ h₂
  rw [negY_eq hW.a₁ hW.a₃]
  have : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination e₁ - e₂
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) hy
  · linear_combination h

omit hW in
theorem rep_canonicalize {B : Jaune.EllipticCurve.JacobianPoint F} {Q : W.Point}
    (hB : JRep W B Q) : JRep W (Jacobian.canonicalize B) Q := by
  unfold Jacobian.canonicalize Jacobian.isInfinity
  by_cases hz : B.z = 0
  · rcases Q with _ | ⟨x, y, h⟩
    · simp [hz, Jacobian.infinity, ← Point.zero_def]
    · exact absurd hz hB.1
  · simp [hz, hB]

omit [DecidableEq F] hW in
/-- The `Z = 0` test on a representative of a finite point fails. -/
theorem z_ne {A : Jaune.EllipticCurve.JacobianPoint F} {x y : F} {h : W.Nonsingular x y}
    (hA : JRep W A (.some x y h)) : A.z ≠ 0 := hA.1

/-- **Addition** (`add-2007-bl`). -/
theorem rep_add {A B : Jaune.EllipticCurve.JacobianPoint F} {P Q : W.Point} (hA : JRep W A P)
    (hB : JRep W B Q) : JRep W (Jacobian.add A B) (P + Q) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · have hz : A.z = 0 := hA
    rw [← Point.zero_def, zero_add]
    simp only [Jacobian.add, Jacobian.isInfinity, hz, decide_true, ↓reduceIte]
    exact rep_canonicalize hB
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · have hz : B.z = 0 := hB
    rw [← Point.zero_def, add_zero]
    simp only [Jacobian.add, Jacobian.isInfinity, hz, hA.1, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    exact rep_canonicalize hA
  have e₁ := eq_of hW.a₁ hW.a₂ hW.a₃ h₁.1
  have e₂ := eq_of hW.a₁ hW.a₂ hW.a₃ h₂.1
  have hP := hA
  rw [eq_mk_of_jrep hA, eq_mk_of_jrep hB]
  have hZ₁ := hA.1
  have hZ₂ := hB.1
  generalize A.z = Z₁ at hZ₁ ⊢
  generalize B.z = Z₂ at hZ₂ ⊢
  have hK : Z₁ * Z₂ ≠ 0 := mul_ne_zero hZ₁ hZ₂
  simp only [Jacobian.add, Jacobian.isInfinity, hZ₁, hZ₂, decide_false, Bool.false_eq_true,
    ↓reduceIte]
  split_ifs with hu hs
  · -- equal points
    have hx : x₁ = x₂ := by
      have : (x₁ - x₂) * (Z₁ * Z₂) ^ 2 = 0 := by linear_combination hu
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 hK))
    have hy : y₁ = y₂ := by
      have : (y₁ - y₂) * (Z₁ * Z₂) ^ 3 = 0 := by linear_combination hs
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (pow_ne_zero 3 hK))
    subst hx hy
    exact rep_double hW (jrep_some_mk h₁ hZ₁)
  · -- opposite points
    have hx : x₁ = x₂ := by
      have : (x₁ - x₂) * (Z₁ * Z₂) ^ 2 = 0 := by linear_combination hu
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 hK))
    subst hx
    have hy : y₁ ≠ y₂ := by rintro rfl; exact hs (by ring)
    rw [Point.add_of_Y_eq rfl (neg_of_ne hW h₁.1 h₂.1 hy)]
    rfl
  · -- the general case
    have hx : x₁ ≠ x₂ := by rintro rfl; exact hu (by ring)
    rw [Point.add_of_X_ne hx]
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
    have hl : W.slope x₁ x₂ y₁ y₂ * (x₁ - x₂) = y₁ - y₂ := by
      rw [slope_of_X_ne hx, div_mul_cancel₀ _ hd]
    refine ⟨?_, ?_, ?_⟩
    · show ((Z₁ + Z₂) * (Z₁ + Z₂) - Z₁ * Z₁ - Z₂ * Z₂) *
        (x₂ * Z₂ ^ 2 * (Z₁ * Z₁) - x₁ * Z₁ ^ 2 * (Z₂ * Z₂)) ≠ 0
      rw [show ((Z₁ + Z₂) * (Z₁ + Z₂) - Z₁ * Z₁ - Z₂ * Z₂) *
        (x₂ * Z₂ ^ 2 * (Z₁ * Z₁) - x₁ * Z₁ ^ 2 * (Z₂ * Z₂)) =
          2 * (x₂ - x₁) * (Z₁ * Z₂) ^ 3 by ring]
      exact mul_ne_zero (mul_ne_zero hW.two (sub_ne_zero.2 (Ne.symm hx))) (pow_ne_zero 3 hK)
    · rw [addX_eq hW.a₁ hW.a₂]
      linear_combination (4 * (Z₁ * Z₂) ^ 6 * (y₂ - y₁ + (W.slope x₁ x₂ y₁ y₂) * (x₂ - x₁))) * hl
    · rw [addY_eq hW.a₁ hW.a₂ hW.a₃]
      linear_combination (2 * (Z₁ * Z₂) ^ 3 * (x₁ * (2 * (x₂ - x₁) * (Z₁ * Z₂) ^ 3) ^ 2 -
        ((2 * (y₂ - y₁) * (Z₁ * Z₂) ^ 3) ^ 2 - 4 * ((x₂ - x₁) * (Z₁ * Z₂) ^ 2) ^ 3 -
          8 * x₁ * (Z₁ * Z₂) ^ 2 * ((x₂ - x₁) * (Z₁ * Z₂) ^ 2) ^ 2)) -
        (W.slope x₁ x₂ y₁ y₂) * (2 * (x₂ - x₁) * (Z₁ * Z₂) ^ 3) * 4 * (Z₁ * Z₂) ^ 6 * (y₂ - y₁ + (W.slope x₁ x₂ y₁ y₂) * (x₂ - x₁))) * hl

/-- **Mixed addition** (`madd-2007-bl`) of a representative of `P` and the affine point
`q = (x₂, y₂)` of the curve. -/
theorem rep_mixedAdd {a b : F} {A : Jaune.EllipticCurve.JacobianPoint F} {P : W.Point}
    (hA : JRep W A P) {x₂ y₂ : F} (h₂ : W.Nonsingular x₂ y₂) :
    JRep W (Jacobian.mixedAdd A (⟨x₂, y₂⟩ : Jaune.EllipticCurve F a b)) (P + .some x₂ y₂ h₂) := by
  have e₂ := eq_of hW.a₁ hW.a₂ hW.a₃ h₂.1
  have hq : ¬ (x₂ = 0 ∧ y₂ = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hW.root 0 (by rw [hW.a₄]; linear_combination -e₂)
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · have hz : A.z = 0 := hA
    rw [← Point.zero_def, zero_add]
    simp only [Jacobian.mixedAdd, Jacobian.isInfinity, hz, decide_true, ↓reduceIte,
      Jacobian.ofAffine, hq, ↓reduceIte]
    refine ⟨by norm_num, by norm_num, by norm_num⟩
  have e₁ := eq_of hW.a₁ hW.a₂ hW.a₃ h₁.1
  rw [eq_mk_of_jrep hA]
  have hZ₁ := hA.1
  generalize A.z = Z₁ at hZ₁ ⊢
  simp only [Jacobian.mixedAdd, Jacobian.isInfinity, hZ₁, decide_false, Bool.false_eq_true,
    ↓reduceIte, hq]
  split_ifs with hu hs
  · have hx : x₁ = x₂ := by
      have : (x₁ - x₂) * Z₁ ^ 2 = 0 := by linear_combination hu
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 hZ₁))
    have hy : y₁ = y₂ := by
      have : (y₁ - y₂) * Z₁ ^ 3 = 0 := by linear_combination hs
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (pow_ne_zero 3 hZ₁))
    subst hx hy
    exact rep_double hW (jrep_some_mk h₁ hZ₁)
  · have hx : x₁ = x₂ := by
      have : (x₁ - x₂) * Z₁ ^ 2 = 0 := by linear_combination hu
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 hZ₁))
    subst hx
    have hy : y₁ ≠ y₂ := by rintro rfl; exact hs (by ring)
    rw [Point.add_of_Y_eq rfl (neg_of_ne hW h₁.1 h₂.1 hy)]
    rfl
  · have hx : x₁ ≠ x₂ := by rintro rfl; exact hu (by ring)
    rw [Point.add_of_X_ne hx]
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
    have hl : W.slope x₁ x₂ y₁ y₂ * (x₁ - x₂) = y₁ - y₂ := by
      rw [slope_of_X_ne hx, div_mul_cancel₀ _ hd]
    refine ⟨?_, ?_, ?_⟩
    · show (Z₁ + (x₂ * (Z₁ * Z₁) - x₁ * Z₁ ^ 2)) * (Z₁ + (x₂ * (Z₁ * Z₁) - x₁ * Z₁ ^ 2)) -
        Z₁ * Z₁ - (x₂ * (Z₁ * Z₁) - x₁ * Z₁ ^ 2) * (x₂ * (Z₁ * Z₁) - x₁ * Z₁ ^ 2) ≠ 0
      rw [show (Z₁ + (x₂ * (Z₁ * Z₁) - x₁ * Z₁ ^ 2)) * (Z₁ + (x₂ * (Z₁ * Z₁) - x₁ * Z₁ ^ 2)) -
        Z₁ * Z₁ - (x₂ * (Z₁ * Z₁) - x₁ * Z₁ ^ 2) * (x₂ * (Z₁ * Z₁) - x₁ * Z₁ ^ 2) =
          2 * (x₂ - x₁) * Z₁ ^ 3 by ring]
      exact mul_ne_zero (mul_ne_zero hW.two (sub_ne_zero.2 (Ne.symm hx))) (pow_ne_zero 3 hZ₁)
    · rw [addX_eq hW.a₁ hW.a₂]
      linear_combination (4 * Z₁ ^ 6 * (y₂ - y₁ + (W.slope x₁ x₂ y₁ y₂) * (x₂ - x₁))) * hl
    · rw [addY_eq hW.a₁ hW.a₂ hW.a₃]
      linear_combination (2 * Z₁ ^ 3 * (x₁ * (2 * (x₂ - x₁) * Z₁ ^ 3) ^ 2 -
        ((2 * (y₂ - y₁) * Z₁ ^ 3) ^ 2 - 4 * ((x₂ - x₁) * Z₁ ^ 2) ^ 3 -
          8 * x₁ * Z₁ ^ 2 * ((x₂ - x₁) * Z₁ ^ 2) ^ 2)) -
        (W.slope x₁ x₂ y₁ y₂) * (2 * (x₂ - x₁) * Z₁ ^ 3) * 4 * Z₁ ^ 6 * (y₂ - y₁ + (W.slope x₁ x₂ y₁ y₂) * (x₂ - x₁))) * hl

/-- `ofAffine` of a point of the curve represents it. -/
theorem rep_ofAffine {a b : F} {x y : F} (h : W.Nonsingular x y) :
    JRep W (Jacobian.ofAffine (⟨x, y⟩ : Jaune.EllipticCurve F a b)) (.some x y h) := by
  have e := eq_of hW.a₁ hW.a₂ hW.a₃ h.1
  have hq : ¬ (x = 0 ∧ y = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hW.root 0 (by linear_combination -e)
  simp only [Jacobian.ofAffine, hq, ↓reduceIte]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end Curve

variable [DecidableEq F]

/-- `toAffine` of a representative of a finite point is that point. -/
theorem toAffine_eq {a b : F} {A : Jaune.EllipticCurve.JacobianPoint F} {x y : F}
    {h : W.Nonsingular x y} (hA : JRep W A (.some x y h)) :
    (Jacobian.toAffine A : Jaune.EllipticCurve F a b) = ⟨x, y⟩ := by
  rw [eq_mk_of_jrep hA]
  have hZ := hA.1
  generalize A.z = Z at hZ ⊢
  simp only [Jacobian.toAffine, Jacobian.isInfinity, hZ, decide_false, Bool.false_eq_true,
    ↓reduceIte]
  congr 1 <;> field_simp <;> ring

/-- `isInfinity` of a representative is whether the point is `0`. -/
theorem isInfinity_iff {A : Jaune.EllipticCurve.JacobianPoint F} {P : W.Point} (hA : JRep W A P) :
    Jacobian.isInfinity A = true ↔ P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [Jacobian.isInfinity, show A.z = 0 from hA, ← Point.zero_def]
  · simp [Jacobian.isInfinity, hA.1]

end DsigReal.JauneJacobian
