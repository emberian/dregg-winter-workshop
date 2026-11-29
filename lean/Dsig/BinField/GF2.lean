/-
# `Dsig.BinField.GF2` — the two-element field

`GF2` is `Bool` with `xor` as addition (and subtraction and negation the identity) and `and` as
multiplication.  `Pol GF2` (`Dsig.BinField.Poly`) is `GF(2)[X]`, with the division, gcd and
Bezout of `Dsig.BinField.Quot` and `Dsig.BinField.Irred`.
-/
import Dsig.BinField.Irred

namespace Dsig.BinField

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing

/-- `GF(2)`, a bit. -/
def GF2 : Type := Bool

namespace GF2

instance instDecidableEq : DecidableEq GF2 := inferInstanceAs (DecidableEq Bool)

instance instCommRingOps : CommRingOps GF2 where
  zero := false
  one := true
  add := Bool.xor
  mul := Bool.and
  neg := id
  sub := Bool.xor

instance instLawfulCommRing : LawfulCommRing GF2 where
  add_assoc := fun (a b c : Bool) => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun (a b : Bool) => by cases a <;> cases b <;> rfl
  zero_add := fun (a : Bool) => by cases a <;> rfl
  add_zero := fun (a : Bool) => by cases a <;> rfl
  add_left_neg := fun (a : Bool) => by cases a <;> rfl
  sub_eq_add_neg := fun (a b : Bool) => by cases a <;> cases b <;> rfl
  mul_assoc := fun (a b c : Bool) => by cases a <;> cases b <;> cases c <;> rfl
  mul_comm := fun (a b : Bool) => by cases a <;> cases b <;> rfl
  one_mul := fun (a : Bool) => by cases a <;> rfl
  mul_one := fun (a : Bool) => by cases a <;> rfl
  left_distrib := fun (a b c : Bool) => by cases a <;> cases b <;> cases c <;> rfl
  right_distrib := fun (a b c : Bool) => by cases a <;> cases b <;> cases c <;> rfl

instance instLawfulIntegralDomain : LawfulIntegralDomain GF2 where
  zero_ne_one := Bool.noConfusion
  mul_eq_zero := fun (a b : Bool) h => by
    cases a <;> cases b
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd h Bool.noConfusion

instance instLawfulField : LawfulField GF2 where
  inv := id
  inv_zero := rfl
  mul_inv_cancel := fun (a : Bool) h => by
    cases a
    · exact absurd rfl h
    · rfl

/-- Both elements. -/
def elems : List GF2 := [false, true]

theorem nodup_elems : elems.Nodup := by decide

theorem mem_elems (a : GF2) : a ∈ elems := by
  cases (a : Bool) with
  | false => exact List.mem_cons_self
  | true => exact List.mem_cons_of_mem _ List.mem_cons_self

theorem length_elems : elems.length = 2 ^ 1 := rfl

/-- A bit as an element of `GF2`. -/
def ofBool (b : Bool) : GF2 := b

/-- An element of `GF2` as a bit. -/
def toBool (a : GF2) : Bool := a

theorem ofBool_toBool (a : GF2) : ofBool (toBool a) = a := rfl
theorem ofBool_inj {a b : Bool} : ofBool a = ofBool b ↔ a = b := Iff.rfl
theorem add_ofBool (a b : Bool) : add (ofBool a) (ofBool b) = ofBool (a ^^ b) := rfl
theorem mul_ofBool (a b : Bool) : mul (ofBool a) (ofBool b) = ofBool (a && b) := rfl
theorem neg_ofBool (a : Bool) : neg (ofBool a) = ofBool a := rfl
theorem zero_eq : (zero : GF2) = ofBool false := rfl
theorem one_eq : (one : GF2) = ofBool true := rfl

theorem add_def (a b : GF2) : add a b = Bool.xor a b := rfl
theorem mul_def (a b : GF2) : mul a b = Bool.and a b := rfl
theorem neg_def (a : GF2) : neg a = a := rfl
theorem zero_def : (zero : GF2) = false := rfl
theorem one_def : (one : GF2) = true := rfl

end GF2

end Dsig.BinField
