-- SPDX-License-Identifier: AGPL-3.0-or-later
import Jaune.EC
import Dsig.Curves.Chord
import Dsig.Tactics.StdAxioms

/-! # Jacobian steps in the affine model

A finite point has two scaled coordinates with a common nonzero
denominator. Infinity has zero denominator. The proofs treat equal
and opposite points before using the ordinary addition formula. -/
namespace Dreggference.Evm.TxSig.Coordinates
open Jaune Jaune.EllipticCurve Lean.Grind Dsig.Curves.Chord
open Dsig.Bls12381 (Pt FieldInv)
open Dsig.Bls12381.Pt (aff inf)
set_option autoImplicit false
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {F : Type} [CommRing F] [DecidableEq F] [FieldInv F]
variable (E : Model F)

def Represents (A : JacobianPoint F) : Pt F → Prop
  | inf => A.z = 0
  | aff x y => A.z ≠ 0 ∧ A.x = x*A.z*A.z ∧ A.y = y*A.z*A.z*A.z

theorem represents_inf : Represents (Jacobian.infinity : JacobianPoint F) inf := rfl

theorem represents_canonicalize {A : JacobianPoint F} {P : Pt F} (h : Represents A P) :
    Represents (Jacobian.canonicalize A) P := by
  cases P with
  | inf => simp only [Represents, Jacobian.canonicalize, Jacobian.isInfinity, Jacobian.infinity] at *
           simp [h]
  | aff x y =>
    obtain ⟨hz, _, _⟩ := (show A.z ≠ 0 ∧ _ from h)
    simpa [Jacobian.canonicalize, Jacobian.isInfinity, hz] using h

theorem represents_double (ha : E.a = 0) {A : JacobianPoint F} {P : Pt F}
    (on : E.On P) (h : Represents A P) : Represents (Jacobian.double A) (E.plus P P) := by
  cases P with
  | inf =>
    change A.z = 0 at h
    simp [Jacobian.double, Jacobian.isInfinity, h, represents_inf]
  | aff x y =>
    obtain ⟨hz, hx, hy⟩ := h
    have ny := E.y_ne on
    have ny' : A.y ≠ 0 := by rw [hy]; exact E.nz (E.nz (E.nz ny hz) hz) hz
    have n2 := E.nz E.two ny
    have hyy : y+y ≠ 0 := by grind
    have nh : A.y + A.y ≠ 0 := by have := E.nz E.two ny'; grind
    rw [Model.plus, ite_eq_left rfl, ite_eq_right hyy]
    simp only [Jacobian.double, Jacobian.isInfinity, hz, ny', decide_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, Model.third, Represents]
    refine ⟨E.nz nh hz, ?_, ?_⟩ <;> rw [ha, hx, hy] <;>
      have hm := E.div_eq (3 * (x*x)) n2 <;> grind

include E in
private theorem scaled_eq {h x u : F} (hn : h ≠ 0) :
    x*h = u*h ↔ x = u :=
  ⟨fun e => E.cancel hn (by grind), by intro e; rw [e]⟩

set_option maxHeartbeats 1200000 in
theorem represents_add (ha : E.a = 0) {A B : JacobianPoint F} {P Q : Pt F}
    (on : E.On P) (on' : E.On Q) (h : Represents A P) (g : Represents B Q) :
    Represents (Jacobian.add A B) (E.plus P Q) := by
  cases P with
  | inf =>
    change A.z = 0 at h
    simp only [Jacobian.add, Jacobian.isInfinity, h, decide_true, ↓reduceIte, Model.inf_plus]
    exact represents_canonicalize g
  | aff x y =>
    have az := h.1
    cases Q with
    | inf =>
      change B.z = 0 at g
      simp only [Jacobian.add, Jacobian.isInfinity, az, g, decide_false, decide_true,
        Bool.false_eq_true, ↓reduceIte, Model.plus_inf]
      exact represents_canonicalize h
    | aff u v =>
      obtain ⟨bz, bx, by'⟩ := g
      have ax := h.2.1
      have ay := h.2.2
      let w := A.z*B.z
      have nw := E.nz az bz
      have eqx : A.x*(B.z*B.z) = B.x*(A.z*A.z) ↔ x = u := by
        rw [ax, bx, ← scaled_eq E (E.nz nw nw) (x := x) (u := u)]
        constructor <;> intro e <;> grind
      have eqy : A.y*B.z*(B.z*B.z) = B.y*A.z*(A.z*A.z) ↔ y = v := by
        rw [ay, by', ← scaled_eq E (E.nz (E.nz nw nw) nw) (x := y) (u := v)]
        constructor <;> intro e <;> grind
      simp only [Jacobian.add, Jacobian.isInfinity, az, bz, decide_false, Bool.false_eq_true,
        ↓reduceIte, eqx, eqy]
      by_cases e : x = u
      · subst u
        rw [ite_eq_left rfl]
        by_cases f : y = v
        · subst v
          rw [ite_eq_left rfl]
          exact represents_double E ha on h
        · have hy : y + v = 0 := by
            by_cases t : y + v = 0
            · exact t
            · exact (f (E.same_x on on' t)).elim
          rw [ite_eq_right f, Model.plus, ite_eq_left rfl, ite_eq_left hy]
          exact represents_inf
      · rw [ite_eq_right e, Model.plus, ite_eq_right e]
        have nh : B.x*(A.z*A.z) - A.x*(B.z*B.z) ≠ 0 := by
          intro z; exact e (eqx.mp (by grind))
        have nz : (A.z+B.z)*(A.z+B.z) - A.z*A.z - B.z*B.z ≠ 0 := by
          have := E.nz E.two nw; grind
        simp only [Model.third, Represents]
        refine ⟨E.nz nz nh, ?_, ?_⟩ <;> rw [ax, bx] <;>
          simp only [ay, by'] <;>
          have hm := E.div_eq (v-y) (show u-x ≠ 0 by grind) <;> grind

theorem represents_ofAffine {a b : F} {q : EllipticCurve F a b} (on : E.On (aff q.x q.y)) :
    Represents (Jacobian.ofAffine q) (aff q.x q.y) := by
  have hn := E.y_ne on
  have one : (3 : F) - 2 = 1 := by grind
  simp only [Jacobian.ofAffine, hn, and_false, ↓reduceIte, Represents, one, Semiring.mul_one]
  exact ⟨Ne.symm E.field.zero_ne_one, trivial, trivial⟩

/-- With the second denominator one, the common branch of full
addition reduces to the mixed formula. -/
theorem mixed_eq {a b : F} (A : JacobianPoint F) (q : EllipticCurve F a b)
    (on : E.On (aff q.x q.y)) :
    Jacobian.mixedAdd A q = Jacobian.add A (Jacobian.ofAffine q) := by
  have hn := E.y_ne on
  have one : (3 : F) - 2 = 1 := by grind
  have nz := Ne.symm E.field.zero_ne_one
  simp only [Jacobian.mixedAdd, Jacobian.add, Jacobian.ofAffine, hn, and_false, ↓reduceIte,
    Jacobian.canonicalize, Jacobian.isInfinity, one, nz, decide_false, Bool.false_eq_true,
    Semiring.mul_one]
  split
  · rfl
  · split
    · rfl
    · congr 1 <;> grind

theorem represents_mixed (ha : E.a = 0) {A : JacobianPoint F} {P : Pt F}
    {a b : F} {q : EllipticCurve F a b} (on : E.On P) (on' : E.On (aff q.x q.y))
    (h : Represents A P) : Represents (Jacobian.mixedAdd A q) (E.plus P (aff q.x q.y)) := by
  rw [mixed_eq E _ _ on']
  exact represents_add E ha on on' h (represents_ofAffine E on')

#assert_std_axioms represents_double represents_add represents_ofAffine mixed_eq represents_mixed
end Dreggference.Evm.TxSig.Coordinates
