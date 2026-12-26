import Dsig.Bls12381.Endo
import Dsig.Curves.ChordScalar

/-!
# The BLS12-381 endomorphism test in core Lean

The horizontal line through P and its rotation meets the cubic again at the
second rotation. This includes the horizontal tangent at x = 0. Multiplication
by a cube root on the x coordinate preserves the two slope equations.
-/

namespace Dsig.Bls12381.EndoProof
open Lean.Grind Dsig.Curves.Chord Dsig.Curves.Chord.Model
set_option autoImplicit false
attribute [local instance] Semiring.natCast Ring.intCast

section
variable {F : Type} [CommRing F] [FieldInv F] [DecidableEq F]
variable {E : Model F} {t : F}

def turn (t : F) : Pt F → Pt F
  | .inf => .inf
  | .aff x y => .aff (t*x) y

omit [DecidableEq F] in
theorem turn_on (ha : E.a = 0) (ht : t*t+t+1 = 0) {P : Pt F} (h : E.On P) :
    E.On (turn t P) := by
  cases P with
  | inf => trivial
  | aff x y =>
    simp only [turn, On, ha] at *
    grind

theorem turn_plus (ha : E.a = 0) (ht : t*t+t+1 = 0) {P Q : Pt F}
    (h : E.On P) (g : E.On Q) :
    turn t (E.plus P Q) = E.plus (turn t P) (turn t Q) := by
  cases P with
  | inf => rfl
  | aff x y =>
    cases Q with
    | inf => rfl
    | aff u v =>
      by_cases ho : x = u ∧ y+v = 0
      · rw [plus, ite_eq_left ho.1, ite_eq_left ho.2, turn, turn, turn,
          plus, ite_eq_left (congrArg (t*·) ho.1), ite_eq_left ho.2]
      obtain ⟨m, hm⟩ := E.getLine h g ho
      have hl : E.Line (t*x) y (t*u) v (t*t*m) := by
        obtain ⟨h1,h2⟩ := hm
        rw [ha] at h2
        unfold Line
        rw [ha]
        constructor <;> grind
      rw [E.plus_line h hm, turn, turn, E.plus_line (turn_on ha ht h) hl]
      simp only [turn, third, Pt.aff.injEq]
      constructor <;> grind

def rot (ha : E.a = 0) (ht : t*t+t+1 = 0) (P : E.Point) : E.Point :=
  ⟨turn t P.val, turn_on ha ht P.onCurve⟩

theorem horizontal (ha : E.a = 0) (ht : t*t+t+1 = 0) (P : E.Point) :
    P + rot ha ht P = -rot ha ht (rot ha ht P) := by
  apply Model.ext
  change E.plus P.val (turn t P.val) = Pt.neg (turn t (turn t P.val))
  have h := P.onCurve
  cases e : P.val with
  | inf => rfl
  | aff x y =>
    rw [e] at h
    have hl : E.Line x y (t*x) y 0 := by unfold Line; rw [ha]; constructor <;> grind
    rw [turn, E.plus_line h hl]
    simp only [third, turn, Pt.neg, Pt.aff.injEq]
    constructor <;> grind

theorem rot_mul (ha : E.a = 0) (ht : t*t+t+1 = 0) (P : E.Point) (k : Nat) :
    rot ha ht (mul k P) = mul k (rot ha ht P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mul_succ, mul_succ, ← ih]
    exact Model.ext (turn_plus ha ht (mul k P).onCurve P.onCurve)

theorem rot_neg (ha : E.a = 0) (ht : t*t+t+1 = 0) (P : E.Point) :
    rot ha ht (-P) = -rot ha ht P := by
  apply Model.ext
  change turn t (Pt.neg P.val) = Pt.neg (turn t P.val)
  cases P.val <;> rfl

/-- If [d]P is minus the rotation, then [r]P = 0 for r+d = 1+d². -/
theorem test_sound (ha : E.a = 0) (ht : t*t+t+1 = 0) (P : E.Point)
    {d r : Nat} (hr : r+d = 1+d*d) (test : mul d P = -rot ha ht P) : mul r P = 0 := by
  have h2 : mul (d*d) P = rot ha ht (rot ha ht P) := by
    rw [prod_mul, test, mul_neg, ← rot_mul, test, rot_neg, neg_neg]
  have h : mul r P + mul d P = P + rot ha ht (rot ha ht P) := by
    rw [← sum_mul, hr, sum_mul, mul_one, h2]
  have hz := horizontal ha ht P
  have he : P + rot ha ht (rot ha ht P) = -rot ha ht P := by
    apply neg_unique
    rw [← assoc, comm (rot ha ht P), hz, comm, add_neg]
  rw [he, ← test] at h
  exact cancel_right (h.trans (zero_add _).symm)

end

theorem no_root (x : Fp) : x*x*x + 0*x + b1 ≠ 0 := by
  intro h
  have hx : x ≠ 0 := by intro e; subst x; exact absurd h (by decide)
  have e : x^3 = -b1 := by grind
  have hp := Fp.pow_p_sub_one hx
  rw [show p-1 = 3*((p-1)/3) by decide, pow_mul', e, ← powBin_eq] at hp
  exact absurd hp (by decide +kernel)

def curve : Model Fp := ⟨0, b1, Fp.invLaw, by decide, no_root⟩

theorem endoG1 : EndoG1 := by
  intro P h test
  refine ⟨h, ?_⟩
  have hon : curve.On P := by
    cases P <;> simp only [On, Pt.OnCurve, curve] at * <;> grind
  let X : curve.Point := ⟨P,hon⟩
  have ha : curve.a = 0 := rfl
  have he : mul (xAbs*xAbs) X = -rot ha beta_cube_root X := by
    apply Model.ext
    rw [prod_mul, ← smul_eq ha, ← smul_eq ha]
    have heq : endo P = turn beta P := by cases P <;> rfl
    unfold EndoTest at test
    rw [heq] at test
    exact test
  change Pt.smul r X.val = _
  rw [smul_eq ha, test_sound ha beta_cube_root X (r := r) (by decide) he]
  rfl

/-- The standard finite generator exercises the successful branch. -/
theorem generator_test : g1 ≠ .inf ∧ Pt.OnCurve b1 g1 ∧ EndoTest g1 ∧ InG1 g1 :=
  ⟨by decide, by decide +kernel, endoTest_g1, endoG1 _ (by decide +kernel) endoTest_g1⟩

/-- The horizontal tangent at (0,2) does not pass. -/
theorem tangent_rejected : Pt.OnCurve b1 (.aff 0 2) ∧ ¬EndoTest (.aff 0 2) := by
  decide +kernel

end Dsig.Bls12381.EndoProof
