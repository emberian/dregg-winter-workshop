-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.RecoverField
import Dsig.Bls12381.Curve

/-! # The coordinate representation of Jaune's recovery ladder

Lift all three coordinates together. The same comparisons control
the exceptional cases in both representations. -/
namespace Dreggference.Evm.TxSig.Coordinates
open Jaune Jaune.EllipticCurve Dsig.Sidecar.ParityLinkSound
open Dsig.Bls12381 (Pt FieldInv)
set_option autoImplicit false

variable {m : Nat} [NeZero m]

def putJ (A : JacobianPoint (Fin m)) : JacobianPoint (FieldElement m) :=
  ⟨put A.x, put A.y, put A.z⟩

theorem put_infinity : (Jacobian.infinity : JacobianPoint (FieldElement m)) = putJ Jacobian.infinity := by
  simp only [Jacobian.infinity, putJ, put_zero]

theorem put_isInfinity (A : JacobianPoint (Fin m)) :
    Jacobian.isInfinity (putJ A) = Jacobian.isInfinity A := by
  simp only [Jacobian.isInfinity, putJ, put_zero, put_eq]

theorem put_canonicalize (A : JacobianPoint (Fin m)) :
    Jacobian.canonicalize (putJ A) = putJ (Jacobian.canonicalize A) := by
  simp only [Jacobian.canonicalize, put_isInfinity, put_infinity, apply_ite putJ]

theorem put_double (A : JacobianPoint (Fin m)) :
    Jacobian.double (putJ A) = putJ (Jacobian.double A) := by
  simp only [Jacobian.double, put_isInfinity, apply_ite putJ, put_infinity]
  simp only [putJ, put_zero, put_eq, put_add, put_sub, put_mul, put_three]

theorem put_jadd (A B : JacobianPoint (Fin m)) :
    Jacobian.add (putJ A) (putJ B) = putJ (Jacobian.add A B) := by
  simp only [Jacobian.add, put_isInfinity, apply_ite putJ, put_canonicalize, put_double, put_infinity]
  simp only [putJ, put_eq, put_add, put_sub, put_mul]

def putA {a b : Fin m} (P : EllipticCurve (Fin m) a b) : EllipticCurve (FieldElement m) (put a) (put b) :=
  ⟨put P.x, put P.y⟩

theorem put_ofAffine {a b : Fin m} (P : EllipticCurve (Fin m) a b) :
    Jacobian.ofAffine (putA P) = putJ (Jacobian.ofAffine P) := by
  simp only [Jacobian.ofAffine, apply_ite putJ, put_infinity]
  simp only [putA, putJ, put_zero, put_eq, put_three, put_two, put_sub]

theorem put_mixedAdd {a b : Fin m} (A : JacobianPoint (Fin m)) (P : EllipticCurve (Fin m) a b) :
    Jacobian.mixedAdd (putJ A) (putA P) = putJ (Jacobian.mixedAdd A P) := by
  simp only [Jacobian.mixedAdd, put_isInfinity, apply_ite putJ, put_ofAffine, put_canonicalize,
    put_double, put_infinity]
  simp only [putA, putJ, put_zero, put_eq, put_add, put_sub, put_mul]

#assert_std_axioms put_isInfinity put_double put_jadd put_ofAffine put_mixedAdd
end Dreggference.Evm.TxSig.Coordinates
