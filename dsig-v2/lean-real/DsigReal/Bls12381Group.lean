import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Dsig.Bls12381.Endo
import Dsig.Bls12381.SmulChain

/-!
# `DsigReal.Bls12381Group` — the specification's `E1` is Mathlib's elliptic curve group

`Dsig.Bls12381.Curve` writes the affine group law of `E1 : y² = x³ + 4` over `Fp = Fin p` as
`Pt.add`, `Pt.neg`, `Pt.smul`, over `Lean.Grind.CommRing`. This module gives `Fp` a Mathlib
`Field` whose ring operations are the same instances and whose inverse is the specification's
`Fp.inv` (`inv_eq` is `rfl`), takes `E1` as a Mathlib Weierstrass curve, and maps its points
(`E1.Point`, an `AddCommGroup`) to the specification's (`toPt`):

* `toPt_injective`, `exists_toPt` (every `Pt` on `E1` is a Mathlib point);
* `toPt_add : toPt (P + Q) = Pt.add (toPt P) (toPt Q)`, `toPt_neg`, and
  `toPt_smul : Pt.smul k (toPt P) = toPt (k • P)`.

With them, `inG1_of_endo`: a point of `E1` with `[xAbs] ([xAbs] P) = -endo P` has `[r] P = O`,
that is `Dsig.Bls12381.EndoG1` (`endoG1`). The proof: the three points `(x, y)`, `(β x, y)`,
`(β² x, y)` of `E1` on the line `Y = y` sum to `O` (`add_endo_endo`); `endo` is additive
(`toPt_endo_add`), so `endo² P = endo (-[xAbs²] P) = [xAbs⁴] P`; hence
`O = P - [xAbs²] P + [xAbs⁴] P = [r] P` (`r_eq`).
-/

namespace DsigReal.Bls12381Group

open Dsig.Bls12381 WeierstrassCurve WeierstrassCurve.Affine

/-! ## `Fp` as a Mathlib field -/

theorem p_natPrime : Nat.Prime p := Nat.prime_def.2 ⟨p_prime.1, p_prime.2⟩

theorem Fp.inv_zero : Fp.inv 0 = 0 := by
  unfold Fp.inv
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [Fin.mul_zero]; decide)), Fp.invPow, powBin_eq]
  exact (congrArg (fun e => (0 : Fp) ^ e) (show p - 2 = (p - 3) + 1 by decide)).trans
    (zero_pow_succ' _)

/-- `Fp` as a field: the ring operations of `Fin p`, the inverse `Fp.inv`. -/
instance : Field Fp :=
  { Fin.instCommRing p with
    inv := Fp.inv
    mul_inv_cancel := fun _ ha => Fp.mul_inv ha
    div := fun a b => a * Fp.inv b
    div_eq_mul_inv := fun _ _ => rfl
    inv_zero := Fp.inv_zero
    exists_pair_ne := ⟨0, 1, by decide⟩
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

theorem inv_eq (a : Fp) : FieldInv.inv a = a⁻¹ := rfl

/-! ## `E1` as a Mathlib Weierstrass curve -/

/-- `E1 : y² = x³ + 4`. -/
def E1 : WeierstrassCurve.Affine Fp := ⟨0, 0, 0, 0, 4⟩

@[simp] theorem E1_a₁ : E1.a₁ = 0 := rfl
@[simp] theorem E1_a₂ : E1.a₂ = 0 := rfl
@[simp] theorem E1_a₃ : E1.a₃ = 0 := rfl
@[simp] theorem E1_a₄ : E1.a₄ = 0 := rfl
@[simp] theorem E1_a₆ : E1.a₆ = 4 := rfl

theorem two_ne_zero' : (2 : Fp) ≠ 0 := by decide

theorem E1_equation_iff (x y : Fp) : E1.Equation x y ↔ Pt.OnCurve b1 (.aff x y) := by
  rw [equation_iff]
  simp only [E1_a₁, E1_a₂, E1_a₃, E1_a₄, E1_a₆, zero_mul, add_zero, Pt.OnCurve, b1]
  constructor <;> intro h <;> linear_combination h

theorem E1_nonsingular {x y : Fp} (h : Pt.OnCurve b1 (.aff x y)) : E1.Nonsingular x y := by
  refine (nonsingular_iff x y).2 ⟨(E1_equation_iff x y).2 h, ?_⟩
  simp only [E1_a₁, E1_a₂, E1_a₃, E1_a₄, zero_mul, add_zero, mul_zero, sub_zero]
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  obtain ⟨hx, hy⟩ := hc
  have hx0 : x = 0 := by
    rcases mul_eq_zero.1 hx.symm with h3 | h3
    · exact absurd h3 (by decide)
    · exact pow_eq_zero_iff (n := 2) (by decide) |>.1 h3
  have hy0 : y = 0 := by
    have : 2 * y = 0 := by linear_combination hy
    rcases mul_eq_zero.1 this with h2 | h2
    · exact absurd h2 two_ne_zero'
    · exact h2
  simp only [Pt.OnCurve, b1, hx0, hy0] at h
  revert h; decide

/-! ## Points -/

/-- A Mathlib point of `E1` as the specification's point. -/
def toPt : E1.Point → Pt Fp
  | .zero => .inf
  | .some x y _ => .aff x y

theorem toPt_zero : toPt 0 = .inf := rfl

theorem toPt_injective : Function.Injective toPt := by
  rintro (_ | ⟨x1, y1, h1⟩) (_ | ⟨x2, y2, h2⟩) h
  · rfl
  · cases h
  · cases h
  · cases h; rfl

theorem toPt_onCurve (P : E1.Point) : Pt.OnCurve b1 (toPt P) := by
  rcases P with _ | ⟨x, y, h⟩
  · trivial
  · exact (E1_equation_iff x y).1 h.1

theorem exists_toPt {P : Pt Fp} (h : Pt.OnCurve b1 P) : ∃ Q : E1.Point, toPt Q = P := by
  rcases P with _ | ⟨x, y⟩
  · exact ⟨0, rfl⟩
  · exact ⟨.some x y (E1_nonsingular h), rfl⟩

theorem toPt_neg (P : E1.Point) : toPt (-P) = Pt.neg (toPt P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp [toPt, Pt.neg, negY]

/-- **Addition.** Mathlib's sum of two points of `E1` is the specification's `Pt.add`. -/
theorem toPt_add (P Q : E1.Point) : toPt (P + Q) = Pt.add (toPt P) (toPt Q) := by
  rcases P with _ | ⟨x1, y1, h1⟩ <;> rcases Q with _ | ⟨x2, y2, h2⟩
  · rfl
  · rfl
  · rfl
  · by_cases hx : x1 = x2
    · subst hx
      by_cases hy : y1 + y2 = 0
      · have hy' : y1 = E1.negY x1 y2 := by simp only [negY, E1_a₁, E1_a₃]; linear_combination hy
        rw [Point.add_of_Y_eq rfl hy']
        simp only [toPt, Pt.add, hy, ↓reduceIte]
      · have hy' : y1 ≠ E1.negY x1 y2 := fun e => hy (by
          simp only [negY, E1_a₁, E1_a₃] at e; linear_combination e)
        rw [Point.add_of_Y_ne hy']
        simp only [toPt, Pt.add, hy, ↓reduceIte, slope_of_Y_ne rfl hy', addY, negAddY, addX, negY,
          E1_a₁, E1_a₂, E1_a₃, E1_a₄, inv_eq, div_eq_mul_inv]
        have e : y1 - (-y1 - 0 * x1 - 0) = 2 * y1 := by ring
        rw [e]
        congr 1 <;> ring
    · rw [Point.add_of_X_ne hx]
      simp only [toPt, Pt.add, hx, ↓reduceIte, slope_of_X_ne hx, addY, negAddY, addX, negY,
        E1_a₁, E1_a₂, E1_a₃, inv_eq, div_eq_mul_inv]
      have e : (x1 - x2)⁻¹ = -(x2 - x1)⁻¹ := by rw [← inv_neg, neg_sub]
      rw [e]
      congr 1 <;> ring

/-- `Pt.smulBits` over `n` bits is the multiple by `k mod 2^n`. -/
theorem toPt_smulBits (Q : E1.Point) :
    ∀ n k, Pt.smulBits (toPt Q) k n = toPt ((k % 2 ^ n) • Q)
  | 0, k => by simp [Pt.smulBits, Nat.mod_one, toPt_zero]
  | n + 1, k => by
    have hk : k % 2 ^ (n + 1) = (k / 2 % 2 ^ n + k / 2 % 2 ^ n) + k % 2 := by
      rw [Nat.pow_succ', Nat.mod_mul]; omega
    rw [Pt.smulBits]
    dsimp only
    rw [toPt_smulBits Q n (k / 2), ← toPt_add, hk]
    split
    · next h => rw [h, ← toPt_add]; congr 1; simp only [add_nsmul, one_nsmul]
    · next h => rw [show k % 2 = 0 by omega]; congr 1; simp only [add_nsmul, add_zero]

/-- **Scalar multiplication.** `Pt.smul k` is Mathlib's `k •` on `E1`. -/
theorem toPt_smul (k : Nat) (Q : E1.Point) : Pt.smul k (toPt Q) = toPt (k • Q) := by
  rw [Pt.smul, toPt_smulBits, Nat.mod_eq_of_lt Nat.lt_log2_self]

/-! ## The endomorphism -/

theorem beta_cube : beta ^ 3 = 1 := by linear_combination (beta - 1) * beta_cube_root

theorem beta_ne_zero : beta ≠ 0 := by decide

theorem beta_inv : beta⁻¹ = beta ^ 2 := by
  rw [inv_eq_of_mul_eq_one_right]; linear_combination beta_cube

/-- `endo` commutes with the affine group law, on every pair of points. -/
theorem endo_add (A B : Pt Fp) : Pt.add (endo A) (endo B) = endo (Pt.add A B) := by
  rcases A with _ | ⟨x1, y1⟩ <;> rcases B with _ | ⟨x2, y2⟩
  · rfl
  · rfl
  · rfl
  · have hb := beta_cube
    by_cases hx : x1 = x2
    · subst hx
      by_cases hy : y1 + y2 = 0
      · simp only [endo, Pt.add, hy, ↓reduceIte]
      · simp only [endo, Pt.add, hy, ↓reduceIte, inv_eq]
        congr 1
        · linear_combination (beta * (3 * (x1 * x1) * (2 * y1)⁻¹) ^ 2) * hb
        · linear_combination (3 * (3 * (x1 * x1) * (2 * y1)⁻¹) * x1 -
            (3 * (x1 * x1) * (2 * y1)⁻¹) ^ 3 * (beta ^ 3 + 1)) * hb
    · have hbx : ¬ (beta * x1 = beta * x2) := fun e => hx (mul_left_cancel₀ beta_ne_zero e)
      simp only [endo, Pt.add, hx, hbx, ↓reduceIte, inv_eq]
      have e : (beta * x2 - beta * x1)⁻¹ = beta ^ 2 * (x2 - x1)⁻¹ := by
        rw [← mul_sub, mul_inv, beta_inv]
      rw [e]
      congr 1
      · linear_combination (beta * ((y2 - y1) * (x2 - x1)⁻¹) ^ 2) * hb
      · linear_combination ((y2 - y1) * (x2 - x1)⁻¹ * (2 * x1 + x2) -
          ((y2 - y1) * (x2 - x1)⁻¹) ^ 3 * (beta ^ 3 + 1)) * hb

/-- `endo` on Mathlib's points. -/
def endoPt : E1.Point → E1.Point
  | .zero => 0
  | .some x y h => .some (beta * x) y (E1_nonsingular (by
      have e := (E1_equation_iff x y).1 h.1
      simp only [Pt.OnCurve] at e ⊢
      rw [e]; linear_combination (-(x * x * x)) * beta_cube))

theorem toPt_endoPt (P : E1.Point) : toPt (endoPt P) = endo (toPt P) := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

/-- `endo` as an additive map of `E1`. -/
def endoHom : E1.Point →+ E1.Point where
  toFun := endoPt
  map_zero' := rfl
  map_add' P Q := toPt_injective (by rw [toPt_add, toPt_endoPt, toPt_endoPt, toPt_endoPt,
    toPt_add, endo_add])

/-- **The three points of `E1` on a horizontal line sum to `O`.** -/
theorem add_endo_endo {x y : Fp} (h : Pt.OnCurve b1 (.aff x y)) :
    Pt.add (Pt.add (.aff x y) (endo (.aff x y))) (endo (endo (.aff x y))) = .inf := by
  have hb := beta_cube_root
  simp only [endo]
  by_cases hx : x = 0
  · subst hx
    have hy0 : y + y ≠ 0 := by
      intro e
      have : 2 * y = 0 := by linear_combination e
      rcases mul_eq_zero.1 this with h2 | h2
      · exact two_ne_zero' h2
      · simp only [Pt.OnCurve, b1, h2] at h; revert h; decide
    rw [mul_zero, mul_zero, Pt.tangent_eq Fp.invLaw (l := 0) (i := FieldInv.inv (y + y))
      (x3 := 0) (y3 := -y) (Fp.mul_inv hy0) (by ring) (by ring) (by ring)]
    exact Pt.cancel_eq rfl (by ring)
  · have hne : beta * x - x ≠ 0 := by
      intro e
      have : (beta - 1) * x = 0 := by linear_combination e
      rcases mul_eq_zero.1 this with h2 | h2
      · exact beta_ne_one (by linear_combination h2)
      · exact hx h2
    rw [Pt.chord_eq Fp.invLaw (l := 0) (i := FieldInv.inv (beta * x - x))
      (x3 := beta * (beta * x)) (y3 := -y) (Fp.mul_inv hne) (by ring)
      (by linear_combination x * hb) (by ring)]
    exact Pt.cancel_eq rfl (by ring)

theorem add_endoPt (P : E1.Point) : P + endoPt P + endoPt (endoPt P) = 0 := by
  apply toPt_injective
  rw [toPt_add, toPt_add, toPt_endoPt, toPt_endoPt, toPt_endoPt, toPt_zero]
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · exact add_endo_endo ((E1_equation_iff x y).1 h.1)

/-! ## The subgroup test -/

/-- **A point of `E1` that passes the endomorphism test is in `G1`.** If `P` is on `E1` and
`[xAbs] ([xAbs] P) = -endo P`, then `[r] P = O`. -/
theorem inG1_of_endo {P : Pt Fp} (hP : Pt.OnCurve b1 P) (h : EndoTest P) : InG1 P := by
  refine ⟨hP, ?_⟩
  obtain ⟨Q, rfl⟩ := exists_toPt hP
  unfold EndoTest at h
  rw [toPt_smul, toPt_smul, ← toPt_endoPt, ← toPt_neg] at h
  have hQ : xAbs • xAbs • Q = -endoHom Q := toPt_injective h
  have h3 := add_endoPt Q
  have hE : endoHom Q = -(xAbs • xAbs • Q) := by rw [hQ, neg_neg]
  have h2 : endoHom (endoHom Q) = xAbs • xAbs • xAbs • xAbs • Q := by
    rw [hE, map_neg, map_nsmul, map_nsmul, hE, smul_neg, smul_neg, neg_neg]
  change Q + endoHom Q + endoHom (endoHom Q) = 0 at h3
  rw [h2, ← neg_neg (endoHom Q), ← hQ] at h3
  rw [toPt_smul, r_eq, ← toPt_zero]
  apply congrArg toPt
  have e4 : xAbs • xAbs • xAbs • xAbs • Q = (xAbs ^ 4) • Q := by
    simp only [smul_smul]; congr 1
  have e2 : xAbs • xAbs • Q = (xAbs ^ 2) • Q := by
    simp only [smul_smul]; congr 1
  rw [e4, e2] at h3
  have e1 : (xAbs ^ 4 - xAbs ^ 2 + 1) • Q + (xAbs ^ 2) • Q = (xAbs ^ 4) • Q + Q := by
    rw [← add_nsmul, ← succ_nsmul]; congr 1
  have e3 : (xAbs ^ 4) • Q + Q = (xAbs ^ 2) • Q := by
    rw [← sub_eq_zero, ← h3]; abel
  exact add_right_cancel (b := (xAbs ^ 2) • Q) (by rw [e1, e3, zero_add])

/-- `Dsig.Bls12381.EndoG1`: the endomorphism test implies `G1` membership on `E1`. -/
theorem endoG1 : EndoG1 := fun _ hP h => inG1_of_endo hP h

end DsigReal.Bls12381Group
