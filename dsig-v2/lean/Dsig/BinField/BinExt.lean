/-
# `Dsig.BinField.BinExt` — `E = GF(2^64)[Y] / (Y^5 + Y^2 + 1)` as a lawful field, `|E| = 2^320`

The model of `BinExt` in `crates/dsig-binfield/src/ext.rs`.  An element is the list of its
five coefficients `[c₀, c₁, c₂, c₃, c₄]` in `GF2_64`, `c₀ + c₁ Y + … + c₄ Y^4`, the Rust
`BinExt(pub [GF2_64; 5])`.  Addition is coefficientwise; multiplication is the polynomial
product of the coefficient lists reduced by `Y^5 = Y^2 + 1` (`K mExt`, `Dsig.BinField.Quot`).
The Rust computes the same product with Karatsuba-style carryless products accumulated in
`u128` and one reduction per limb; the known-answer theorems of `Dsig.BinField.Kat` compare the
two on random inputs, but their equality as functions is not proved here.

`Y^5 + Y^2 + 1` is irreducible over `GF2_64` by Ben-Or's criterion with `q = 2^64`: the
certificates are `Y^q`, `Y^(q^2)` (64 and 128 squarings in `E`, checked by kernel evaluation)
and the inverses of `Y^q - Y` and `Y^(q^2) - Y`.
-/
import Dsig.BinField.GF2_64

namespace Dsig.BinField

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing

/-- The low coefficients of `Y^5 + Y^2 + 1`. -/
def extLow : List GF2_64 := [one, zero, one, zero, zero]

/-- The modulus `Y^5 + Y^2 + 1` over `GF2_64`. -/
def mExt : Modulus GF2_64 := ⟨extLow, by decide⟩

/-- An element of `E = GF(2^64)[Y] / (Y^5 + Y^2 + 1)`: five `GF2_64` coefficients. -/
abbrev BinExt320 : Type := K mExt

namespace BinExt320

/-- The element `c₀ + c₁ Y + c₂ Y^2 + c₃ Y^3 + c₄ Y^4` from five words below `2^64`. -/
def ofWords (c₀ c₁ c₂ c₃ c₄ : Nat) : BinExt320 :=
  ⟨[GF2_64.ofNat c₀, GF2_64.ofNat c₁, GF2_64.ofNat c₂, GF2_64.ofNat c₃, GF2_64.ofNat c₄], rfl⟩

theorem sqIter_add {R : Type} [CommRingOps R] : ∀ (a : R) (m n : Nat),
    sqIter (sqIter a m) n = sqIter a (m + n)
  | _, 0, n => by rw [Nat.zero_add]; rfl
  | a, m + 1, n => by rw [sqIter, sqIter_add (mul a a) m n, Nat.add_right_comm]; rfl

/-! ## Irreducibility of `Y^5 + Y^2 + 1` over `GF2_64` -/

/-- The class of `Y`. -/
def Y : K mExt := K.X mExt

/-- `Y^(2^64) = 1 + Y + Y^3 + Y^4`. -/
def W₁ : K mExt := ofWords 1 1 0 1 1

/-- `Y^(2^128) = 1 + Y^2 + Y^3`. -/
def W₂ : K mExt := ofWords 1 0 1 1 0

/-- `(Y^(2^64) - Y)⁻¹ = Y + Y^3`. -/
def V₁ : K mExt := ofWords 0 1 0 1 0

/-- `(Y^(2^128) - Y)⁻¹ = 1 + Y^2 + Y^3`. -/
def V₂ : K mExt := ofWords 1 0 1 1 0

theorem Y_pow_q : sqIter Y 64 = W₁ := by decide +kernel
theorem W₁_pow_q : sqIter W₁ 64 = W₂ := by decide +kernel
theorem cert₁ : mul V₁ (sub W₁ Y) = one := by decide +kernel
theorem cert₂ : mul V₂ (sub W₂ Y) = one := by decide +kernel

/-- `Y^5 + Y^2 + 1` is irreducible over `GF2_64`. -/
theorem irreducible_mExt : Irreducible mExt.low :=
  irreducible_of_benOr GF2_64.elems GF2_64.nodup_elems GF2_64.mem_elems 64
    GF2_64.length_elems mExt fun i h1 h2 => by
      have h2' : 2 * i ≤ 5 := h2
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
      · refine ⟨V₁, ?_⟩
        rw [show 64 * 1 = 64 from rfl, show K.X mExt = Y from rfl, Y_pow_q]
        exact cert₁
      · refine ⟨V₂, ?_⟩
        rw [show 64 * 2 = 64 + 64 from rfl, ← sqIter_add, show K.X mExt = Y from rfl, Y_pow_q,
          W₁_pow_q]
        exact cert₂

instance instLawfulIntegralDomain : LawfulIntegralDomain BinExt320 :=
  K.domain mExt irreducible_mExt

/-! ## The field -/

/-- All `2^320` elements (never evaluated; `noncomputable`, as `GF2_64.elems`). -/
noncomputable def elems : List BinExt320 := K.elems mExt GF2_64.elems

theorem length_elems : elems.length = 2 ^ 320 := by
  rw [elems, K.length_elems, GF2_64.length_elems, ← Nat.pow_mul,
    show 64 * mExt.low.length = 320 from rfl]

theorem nodup_elems : elems.Nodup := K.nodup_elems mExt GF2_64.nodup_elems

theorem mem_elems (a : BinExt320) : a ∈ elems := K.mem_elems mExt GF2_64.mem_elems a

/-- `BinExt::inverse`: `a^(2^320 - 2)`, and `0⁻¹ = 0` (the Rust computes the same element
through the norm to `GF2_64`). -/
def inv (a : BinExt320) : BinExt320 := if a = zero then zero else powBin a (2 ^ 320 - 2)

/-- `inv` is the data; `elems` enters only the proof, so no compiled code mentions it. -/
instance instLawfulField : LawfulField BinExt320 where
  inv := inv
  inv_zero := by rw [inv, ite_eq_left rfl]
  mul_inv_cancel := (fieldOfFinite elems nodup_elems mem_elems inv (by rw [inv, ite_eq_left rfl])
    (fun a ha => by rw [inv, ite_eq_right ha, powBin_eq, length_elems])).mul_inv_cancel

end BinExt320

end Dsig.BinField
