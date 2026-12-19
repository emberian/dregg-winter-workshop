import Dsig.Sidecar.Prime
import Dsig.Piop.Core

/-!
# `Dsig.Spine.PrimeField` — `Z / q` for a prime `q`, as a `LawfulIntegralDomain`

The integral domain the sum-check reductions of the Piop library need, for any modulus whose
primality the kernel has checked (`Dsig.Sidecar.Prime.IsPrime`, e.g. by a Pocklington chain). It is
the generic form of `Dsig.Piop.Fp61`: canonical representatives below `q`, every operation reduced
modulo `q`. The multiplier's BitZ front (`Dsig.Spine.IntMulBitz`, `q = 2^176 - 233`) argues its
rows' products over it.

* `PrimeModulus q`: the class carrying `IsPrime q`.
* `PField q`: the elements, `CommRingOps`, `LawfulCommRing`, and `LawfulIntegralDomain` (Euclid's
  lemma `IsPrime.dvd_mul` gives no zero divisors).
* `PField.ofNat`: the residue of a natural; `ofNat_add`, `ofNat_mul`: it is a ring map from the
  naturals.
-/

namespace Dsig.Spine.PrimeField

open Dsig.Piop Dsig.Sidecar.Prime

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- `q` is prime. -/
class PrimeModulus (q : Nat) : Prop where
  prime : IsPrime q

variable {q : Nat} [hq : PrimeModulus q]

theorem q_pos : 0 < q := Nat.lt_of_lt_of_le (by decide) hq.prime.two_le

/-- An element of `Z / q`: its canonical representative. -/
structure PField (q : Nat) where
  val : Nat
  isLt : val < q

namespace PField

theorem ext {a b : PField q} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

instance : DecidableEq (PField q) := fun a b =>
  if h : a.val = b.val then isTrue (ext h) else isFalse (fun e => h (congrArg PField.val e))

def ofNat (n : Nat) : PField q := ⟨n % q, Nat.mod_lt n q_pos⟩
def zero : PField q := ofNat 0
def one : PField q := ofNat 1
def add (a b : PField q) : PField q := ofNat (a.val + b.val)
def sub (a b : PField q) : PField q := ofNat (a.val + q - b.val)
def neg (a : PField q) : PField q := ofNat (q - a.val)
def mul (a b : PField q) : PField q := ofNat (a.val * b.val)

theorem ofNat_val (n : Nat) : (ofNat n : PField q).val = n % q := rfl

theorem val_of_lt (a : PField q) : a.val % q = a.val := Nat.mod_eq_of_lt a.isLt

instance instCommRingOps : CommRingOps (PField q) where
  zero := zero
  one := one
  add := add
  mul := mul
  neg := neg
  sub := sub

theorem one_val : (one : PField q).val = 1 % q := rfl

instance instLawfulCommRing : LawfulCommRing (PField q) where
  add_assoc a b c := by
    apply ext
    show (ofNat ((ofNat (a.val + b.val) : PField q).val + c.val) : PField q).val
      = (ofNat (a.val + (ofNat (b.val + c.val) : PField q).val) : PField q).val
    simp only [ofNat_val, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  add_comm a b := by
    apply ext
    show (ofNat (a.val + b.val) : PField q).val = (ofNat (b.val + a.val) : PField q).val
    rw [Nat.add_comm]
  zero_add a := by
    apply ext
    show (ofNat ((ofNat 0 : PField q).val + a.val) : PField q).val = a.val
    simp only [ofNat_val, Nat.zero_mod, Nat.zero_add, val_of_lt]
  add_zero a := by
    apply ext
    show (ofNat (a.val + (ofNat 0 : PField q).val) : PField q).val = a.val
    simp only [ofNat_val, Nat.zero_mod, Nat.add_zero, val_of_lt]
  add_left_neg a := by
    apply ext
    show (ofNat ((ofNat (q - a.val) : PField q).val + a.val) : PField q).val = (ofNat 0 : PField q).val
    simp only [ofNat_val, Nat.zero_mod, Nat.mod_add_mod]
    have := a.isLt
    rw [show q - a.val + a.val = q by omega, Nat.mod_self]
  sub_eq_add_neg a b := by
    apply ext
    show (ofNat (a.val + q - b.val) : PField q).val = (ofNat (a.val + (ofNat (q - b.val) : PField q).val) : PField q).val
    simp only [ofNat_val, Nat.add_mod_mod]
    have := b.isLt
    rw [show a.val + q - b.val = a.val + (q - b.val) by omega]
  mul_assoc a b c := by
    apply ext
    show (ofNat ((ofNat (a.val * b.val) : PField q).val * c.val) : PField q).val
      = (ofNat (a.val * (ofNat (b.val * c.val) : PField q).val) : PField q).val
    simp only [ofNat_val, Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc]
  mul_comm a b := by
    apply ext
    show (ofNat (a.val * b.val) : PField q).val = (ofNat (b.val * a.val) : PField q).val
    rw [Nat.mul_comm]
  one_mul a := by
    apply ext
    show (ofNat ((ofNat 1 : PField q).val * a.val) : PField q).val = a.val
    simp only [ofNat_val, Nat.mod_mul_mod, Nat.one_mul, val_of_lt]
  mul_one a := by
    apply ext
    show (ofNat (a.val * (ofNat 1 : PField q).val) : PField q).val = a.val
    simp only [ofNat_val, Nat.mul_mod_mod, Nat.mul_one, val_of_lt]
  left_distrib a b c := by
    apply ext
    show (ofNat (a.val * (ofNat (b.val + c.val) : PField q).val) : PField q).val
      = (ofNat ((ofNat (a.val * b.val) : PField q).val + (ofNat (a.val * c.val) : PField q).val) : PField q).val
    simp only [ofNat_val, Nat.mul_mod_mod, Nat.add_mod_mod, Nat.mod_add_mod, Nat.left_distrib]
  right_distrib a b c := by
    apply ext
    show (ofNat ((ofNat (a.val + b.val) : PField q).val * c.val) : PField q).val
      = (ofNat ((ofNat (a.val * c.val) : PField q).val + (ofNat (b.val * c.val) : PField q).val) : PField q).val
    simp only [ofNat_val, Nat.mod_mul_mod, Nat.add_mod_mod, Nat.mod_add_mod, Nat.right_distrib]

instance instLawfulIntegralDomain : LawfulIntegralDomain (PField q) where
  zero_ne_one h := by
    have hv : (ofNat 0 : PField q).val = (ofNat 1 : PField q).val := congrArg PField.val h
    simp only [ofNat_val, Nat.zero_mod] at hv
    have h2 := hq.prime.two_le
    rw [Nat.mod_eq_of_lt (by omega : 1 < q)] at hv
    exact absurd hv (by decide)
  mul_eq_zero a b h := by
    have hv : (ofNat (a.val * b.val) : PField q).val = (ofNat 0 : PField q).val := congrArg PField.val h
    simp only [ofNat_val, Nat.zero_mod] at hv
    have hz : ∀ (x : PField q), q ∣ x.val → x = ofNat 0 := fun x hx => by
      apply ext
      obtain ⟨k, hk⟩ := hx
      have := x.isLt
      rw [ofNat_val, Nat.zero_mod]
      by_cases hk0 : k = 0
      · rw [hk, hk0, Nat.mul_zero]
      · have := Nat.mul_le_mul_left q (show 1 ≤ k by omega); omega
    rcases hq.prime.dvd_mul (Nat.dvd_of_mod_eq_zero hv) with ha | hb
    · exact .inl (hz a ha)
    · exact .inr (hz b hb)

theorem ofNat_add (x y : Nat) : (ofNat (x + y) : PField q) = CommRingOps.add (ofNat x) (ofNat y) := by
  apply ext
  show (x + y) % q = (x % q + y % q) % q
  exact Nat.add_mod x y q

theorem ofNat_mul (x y : Nat) : (ofNat (x * y) : PField q) = CommRingOps.mul (ofNat x) (ofNat y) := by
  apply ext
  show (x * y) % q = (x % q * (y % q)) % q
  exact Nat.mul_mod x y q

/-- Two naturals have the same residue exactly when they agree modulo `q`. -/
theorem ofNat_eq_iff (x y : Nat) : (ofNat x : PField q) = ofNat y ↔ x % q = y % q :=
  ⟨fun h => congrArg PField.val h, fun h => ext h⟩

end PField

end Dsig.Spine.PrimeField

#assert_std_axioms Dsig.Spine.PrimeField.PField.instLawfulIntegralDomain Dsig.Spine.PrimeField.PField.ofNat_add
  Dsig.Spine.PrimeField.PField.ofNat_mul Dsig.Spine.PrimeField.PField.ofNat_eq_iff
