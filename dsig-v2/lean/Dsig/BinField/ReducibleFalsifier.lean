/-
# `Dsig.BinField.ReducibleFalsifier` — without irreducibility the quotient has zero divisors

`Y^5 + Y + 1 = (Y^2 + Y + 1)(Y^3 + Y^2 + 1)` over `GF(2)`.  In `GF(2)[Y]/(Y^5 + Y + 1)`, built
exactly like `BinExt320` but with this reducible modulus, the two factors are nonzero and
multiply to zero.  So the domain law of `K.domain` rests on the irreducibility hypothesis, and
Ben-Or's certificates cannot exist for this modulus.
-/
import Dsig.BinField.GF2

namespace Dsig.BinField.ReducibleFalsifier

set_option autoImplicit false

open Dsig.Piop CommRingOps Dsig.BinField

/-- The low coefficients of `Y^5 + Y + 1` over `GF2`. -/
def lowRed : List GF2 := [GF2.ofBool true, GF2.ofBool true, GF2.ofBool false, GF2.ofBool false,
  GF2.ofBool false]

/-- The reducible modulus `Y^5 + Y + 1`. -/
def mRed : Modulus GF2 := ⟨lowRed, by decide⟩

/-- `Y^2 + Y + 1`. -/
def f₂ : K mRed := ⟨[GF2.ofBool true, GF2.ofBool true, GF2.ofBool true, GF2.ofBool false,
  GF2.ofBool false], rfl⟩

/-- `Y^3 + Y^2 + 1`. -/
def f₃ : K mRed := ⟨[GF2.ofBool true, GF2.ofBool false, GF2.ofBool true, GF2.ofBool true,
  GF2.ofBool false], rfl⟩

/-- Two nonzero elements of `GF(2)[Y]/(Y^5 + Y + 1)` whose product is zero. -/
theorem falsifier_reducible_quintic_zero_divisor :
    mul f₂ f₃ = (zero : K mRed) ∧ f₂ ≠ zero ∧ f₃ ≠ zero := by decide

/-- Hence `Y^5 + Y + 1` is not irreducible: `K.domain` would make `f₂ f₃ = 0` force a factor
to vanish. -/
theorem falsifier_reducible_quintic_not_irreducible : ¬ Irreducible mRed.low := fun h => by
  obtain ⟨h0, h2, h3⟩ := falsifier_reducible_quintic_zero_divisor
  rcases (K.domain mRed h).mul_eq_zero f₂ f₃ h0 with h | h
  · exact h2 h
  · exact h3 h

end Dsig.BinField.ReducibleFalsifier
