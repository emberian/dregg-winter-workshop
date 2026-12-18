import Dsig.BinField.BinExt
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.BinField.K192` — `GF(2^192) = GF(2^64)[Z] / (Z^3 + Z + 1)`

The challenge field of the Everyday80 tier. An element is the list of its three coefficients
`[c₀, c₁, c₂]` in `GF2_64`, `c₀ + c₁ Z + c₂ Z^2`, the Rust `BinExt192([GF2_64; 3])`; the product
is the polynomial product reduced by `Z^3 = Z + 1` (`K mK192`, `Dsig.BinField.Quot`).

`Z^3 + Z + 1` is irreducible over `GF2_64` by Ben-Or's criterion (`irreducible_of_benOr`): for a
cubic only `i = 1` is checked, an inverse of `Z^q - Z` in the quotient, `q = 2^64`. `Z` lies in
`GF(8)`, so `Z^(2^k)` depends on `k mod 3` (`sqIter_period`): `Z^(2^64) = Z^2`, and the kernel
evaluates two squarings, not 64. `xmulIter` (multiplication by a power of `Z` as shifts) is how
the kernel evaluates `Z^(2^k)` and the certificate's product.
-/

namespace Dsig.BinField

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing

/-- `Z^(2^k)` depends on `k mod 3` once `Z^8 = Z`. -/
theorem sqIter_period {R : Type} [CommRingOps R] (a : R) (h : sqIter a 3 = a) :
    ∀ k j, sqIter a (3 * k + j) = sqIter a j
  | 0, j => by rw [Nat.mul_zero, Nat.zero_add]
  | k + 1, j => by
    rw [show 3 * (k + 1) + j = 3 + (3 * k + j) by omega, ← BinExt320.sqIter_add, h,
      sqIter_period a h k j]

section XIter

variable {F : Type} [LawfulCommRing F] (m : Modulus F)

/-- `n` multiplications by `X`: a shift and one reduction each, so the kernel evaluates
`deg m` products in `F` per step rather than a full product in `K m`. -/
def xmulIter : Nat → K m → K m
  | 0, v => v
  | n + 1, v => K.mulX m (xmulIter n v)

theorem mul_npow_X : ∀ (n : Nat) (v : K m), mul (npow (K.X m) n) v = xmulIter m n v
  | 0, v => one_mul v
  | n + 1, v => by
    show mul (mul (K.X m) (npow (K.X m) n)) v = K.mulX m (xmulIter m n v)
    rw [mul_assoc, mul_npow_X n v, K.X_mul]

theorem sqIter_X (k : Nat) : sqIter (K.X m) k = xmulIter m (2 ^ k) one := by
  rw [sqIter_eq, ← mul_npow_X, mul_one]

/-- `v (X^(2^k) - X) = X^(2^k) v - X v`, by shifts. -/
theorem mul_sqIter_X_sub (v : K m) (k : Nat) :
    mul v (sub (sqIter (K.X m) k) (K.X m)) = sub (xmulIter m (2 ^ k) v) (K.mulX m v) := by
  rw [mul_comm, LawfulCommRing.sub_mul, sqIter_eq, mul_npow_X, K.X_mul]

end XIter

/-- `Z^3 + Z + 1` over `GF2_64`. -/
def mK192 : Modulus GF2_64 := ⟨[one, one, zero], by decide⟩

/-- `GF(2^192) = GF(2^64)[Z] / (Z^3 + Z + 1)`. -/
abbrev K192 : Type := K mK192

namespace K192

def Z : K192 := K.X mK192

/-- `a + b Z + c Z^2`. -/
def mk3 (a b c : GF2_64) : K192 := ⟨[a, b, c], rfl⟩

/-- The element `c₀ + c₁ Z + c₂ Z^2` from three words below `2^64`: the Rust
`BinExt192([GF2_64(c₀), GF2_64(c₁), GF2_64(c₂)])`. -/
def ofWords (c₀ c₁ c₂ : Nat) : K192 := mk3 (GF2_64.ofNat c₀) (GF2_64.ofNat c₁) (GF2_64.ofNat c₂)

theorem Z_period : sqIter Z 3 = Z := by
  rw [Z, sqIter_X]; decide +kernel

/-- `(Z^2 - Z) (Z + 1) = 1`, with `Z^(2^64) = Z^2`. -/
theorem cert : mul (mk3 one one zero) (sub (sqIter Z 1) Z) = one := by
  rw [Z, mul_sqIter_X_sub]; decide +kernel

theorem irreducible_mK192 : Irreducible mK192.low :=
  irreducible_of_benOr GF2_64.elems GF2_64.nodup_elems GF2_64.mem_elems 64
    GF2_64.length_elems mK192 fun i h1 h2 => by
      have h2' : 2 * i ≤ 3 := h2
      obtain rfl : i = 1 := by omega
      refine ⟨mk3 one one zero, ?_⟩
      rw [show 64 * 1 = 3 * 21 + 1 from rfl, show K.X mK192 = Z from rfl, sqIter_period Z Z_period]
      exact cert

instance instLawfulIntegralDomain : LawfulIntegralDomain K192 := K.domain mK192 irreducible_mK192

noncomputable def elems : List K192 := K.elems mK192 GF2_64.elems

theorem length_elems : elems.length = 2 ^ 192 := by
  rw [elems, K.length_elems, GF2_64.length_elems, ← Nat.pow_mul]; rfl

theorem nodup_elems : elems.Nodup := K.nodup_elems mK192 GF2_64.nodup_elems

theorem mem_elems (a : K192) : a ∈ elems := K.mem_elems mK192 GF2_64.mem_elems a

end K192

#assert_std_axioms sqIter_period mul_npow_X sqIter_X mul_sqIter_X_sub K192.Z_period K192.cert
  K192.irreducible_mK192 K192.length_elems K192.nodup_elems K192.mem_elems

end Dsig.BinField
