import Dsig.Spine.IntMulExponent

/-!
# `Dsig.Spine.IntMulCrt` — a `64 x 64 -> 128` product from two exponent checks of 64-bit order

Ember's CRT idea for the multiplier (machine design, section 10.1): `2^128 - 1 = (2^64 - 1)(2^64 + 1)`
with coprime factors, the orders of `GF(2^64)^*` and of the norm-one torus of `GF(2^128)^*`. A
product `a b` of two 64-bit words is below `2^128 - 1`, so the two congruences determine it, with
one exception: a claimed `c = 2^128 - 1` is congruent to `0` modulo both and passes for `a b = 0`.
The parity of the low bit, `c_0 = a_0 b_0` (one AND condition), excludes it: `2^128 - 1` is odd
and a product congruent to it is `0`, which is even.

* `crt_exact`: the two congruences and the parity give `a b = c` over the naturals;
* `crt_roots_exact`: the same from two exponent equalities, `g^(a b) = g^c` for `g` of order
  `2^64 - 1` and `h^(a b) = h^c` for `h` of order `2^64 + 1`, in any two integral domains.

Each exponent equality is what one run of the multiplier's receiver establishes for its group
(`Dsig.Spine.IntMulSound.Plan.chain_count'` with `HasOrder gen M`): for the `2^64 - 1` half that is
the existing chain at `bits = 64`, its generator in `GF(2^64)` embedded in the challenge field;
the torus half needs the same chain over rows meant modulo `2^64 + 1`, whose generator lies in
`GF(2^128)` and is not of the form `2^bits - 1`. The receiver's error is the sum of the two
halves' `errorNumerator`s over their challenge fields (`crtErrorNumerator`): a false product row
makes the input claim of at least one half false, by `crt_roots_exact`, or the parity row false.
-/

namespace Dsig.Spine.IntMulCrt

open Dsig.Piop Dsig.BinField CommRingOps LawfulCommRing
open Dsig.Spine.IntMulExponent

set_option autoImplicit false

/-- The order of `GF(2^64)^*`. -/
def M₁ : Nat := 2 ^ 64 - 1

/-- The order of the norm-one torus of `GF(2^128)^*` over `GF(2^64)`. -/
def M₂ : Nat := 2 ^ 64 + 1

theorem orders_coprime : Nat.Coprime M₁ M₂ := by decide +kernel

theorem orders_mul : M₁ * M₂ = 2 ^ 128 - 1 := by decide +kernel

/-- `(2^64 - 1)^2 < 2^128 - 1`: every product of two words is below the combined order. -/
theorem word_mul_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a * b < M₁ * M₂ := by
  have h : a * b ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hlt : (2 ^ 64 - 1) * (2 ^ 64 - 1) < M₁ * M₂ := by decide +kernel
  omega

/-- **The product from the two congruences and the parity.** For words `a, b < 2^64` and
`c < 2^128`: if `a b ≡ c` modulo `2^64 - 1` and modulo `2^64 + 1`, and the low bit of `c` is the
product of the low bits of `a` and `b`, then `a b = c`. Hypotheses: the bounds by the runs'
widths; `h₁`, `h₂` by the two exponent checks (`crt_roots_exact`); `hpar` by one AND condition
on the three low bits. -/
theorem crt_exact {a b c : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 128)
    (h₁ : a * b % M₁ = c % M₁) (h₂ : a * b % M₂ = c % M₂) (hpar : c % 2 = a % 2 * (b % 2)) :
    a * b = c := by
  have hab := word_mul_lt ha hb
  have hM : M₁ * M₂ = 2 ^ 128 - 1 := orders_mul
  by_cases hcl : c < M₁ * M₂
  · exact Dsig.Compiler.SlabSum.eq_of_mod_eq_of_coprime orders_coprime hab hcl h₁ h₂
  · -- `c = 2^128 - 1`: both residues of `c` are `0`, so `a b` is a multiple of `M₁ M₂` below it.
    have hce : c = M₁ * M₂ := by omega
    subst hce
    have d₁ : M₁ ∣ a * b := Nat.dvd_of_mod_eq_zero (by rw [h₁]; exact Nat.mul_mod_right M₁ M₂)
    have d₂ : M₂ ∣ a * b := Nat.dvd_of_mod_eq_zero (by rw [h₂]; exact Nat.mul_mod_left M₂ M₁)
    have d : M₁ * M₂ ∣ a * b := Nat.Coprime.mul_dvd_of_dvd_of_dvd orders_coprime d₁ d₂
    have h0 : a * b = 0 := Nat.eq_zero_of_dvd_of_lt d hab
    have hodd : M₁ * M₂ % 2 = 1 := by rw [hM]
    have hpar' : a % 2 * (b % 2) = 1 := by rw [← hpar, hodd]
    have hpm : a * b % 2 = 1 := by rw [Nat.mul_mod, hpar']
    rw [h0] at hpm
    exact absurd hpm (by decide)

section Domain

variable {R₁ R₂ : Type} [LawfulIntegralDomain R₁] [LawfulIntegralDomain R₂]

/-- **The product from two exponent checks.** For `g` of order `2^64 - 1` and `h` of order
`2^64 + 1`, in any two integral domains, words `a, b < 2^64` and `c < 2^128`: if
`(g^a)^b = g^c`, `(h^a)^b = h^c` and the low bits satisfy `c_0 = a_0 b_0`, then `a b = c`.
Hypotheses: `hg` by an order certificate of a generator of `GF(2^64)^*` (the factors of
`2^64 - 1`); `hh` by one for a generator of the torus (`2^64 + 1 = 274177 * 67280421310721`); `e₁`,
`e₂` by the two halves' tree arguments (`sum_row_roots`); `hpar` by an AND condition. -/
theorem crt_roots_exact {g : R₁} {h : R₂} (hg : HasOrder g M₁) (hh : HasOrder h M₂)
    {a b c : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 128)
    (e₁ : npow (npow g a) b = npow g c) (e₂ : npow (npow h a) b = npow h c)
    (hpar : c % 2 = a % 2 * (b % 2)) : a * b = c := by
  rw [npow_npow] at e₁ e₂
  exact crt_exact ha hb hc ((exponent_eq_iff_mod hg (by decide) _ _).1 e₁)
    ((exponent_eq_iff_mod hh (by decide) _ _).1 e₂) hpar

end Domain

/-- The receiver's error numerator for the CRT multiplier: each half is one run of the
multiplier's reduction (`errorNumerator` with that half's rows `2^n`, segment `2^m`, mask
`2^mm`, column batching `kb`, groups `G`, products `K` and tree depths `D0`, `D1`), the two over
the same challenge field; a false row makes one half's input false (`crt_roots_exact`), so the
count of accepting challenge tuples is at most the sum over `|S|`. -/
def crtErrorNumerator (n m mm kb₁ kb₂ G K D0₁ D1₁ D0₂ D1₂ : Nat) : Nat :=
  errorNumerator n m mm kb₁ G K D0₁ D1₁ + errorNumerator n m mm kb₂ G K D0₂ D1₂

end Dsig.Spine.IntMulCrt

#assert_std_axioms Dsig.Spine.IntMulCrt.crt_exact Dsig.Spine.IntMulCrt.crt_roots_exact
