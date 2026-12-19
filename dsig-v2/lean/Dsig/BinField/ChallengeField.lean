import Dsig.Spine.IntMulOrder192

/-!
# `Dsig.BinField.ChallengeField` — the challenge field of a tier, as a parameter

The binary-field proof system draws its challenges, runs its sum-checks and opens its commitments
in an extension `GF2_64[Y] / (m)` of `GF(2^64)`. A tier fixes the extension: the strict tiers
`GF(2^320) = GF2_64[Y]/(Y^5 + Y^2 + 1)` (`bin320`), Everyday80
`GF(2^192) = GF2_64[Z]/(Z^3 + Z + 1)` (`bin192`). A `ChallengeField` holds what a statement about
the proof system needs of it, so that each statement is made once over `(F : ChallengeField)`
and instantiated at both:

* `m`, the modulus over `GF2_64`, and its irreducibility (`irreducible`, Ben-Or);
* `bits = 64 * deg m`, the field's width (the Rust `ChallengeField::BITS`; `words F = deg m` is
  `WORDS`);
* `generator` with `HasOrder generator (order bits)`, `order bits = 2^bits - 1`
  (`Dsig.Compiler.SlabSum.order`): the multiplier's generator (the Rust generator of
  `dsig_binfield::ChallengeField`), certified by `Dsig.Spine.IntMulOrder` and
  `Dsig.Spine.IntMulOrder192`.

Derived, for every field: the carrier `F.E = K F.m` as an integral domain (`K.domain`) and a
field (`instLawfulField`, `a⁻¹ = a^(2^bits - 2)`), its `2^bits` elements (`elems`,
`length_elems`, `nodup_elems`, `mem_elems`), characteristic two (`char2`), and the multiplier's
order `F.order = 2^bits - 1` (`order_pos`).

`bin320.E` is `BinExt320` and `bin192.E` is `K192` by definition: theorems stated over
`F.E` apply to the existing elements and instances of both.
-/

namespace Dsig.BinField

set_option autoImplicit false
set_option exponentiation.threshold 512

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Spine.IntMulExponent (HasOrder)

/-- The challenge field of a tier: an irreducible extension `GF2_64[Y]/(m)` of `GF(2^64)` of
`bits = 64 * deg m` bits with a generator of its multiplicative group. -/
structure ChallengeField where
  /-- The modulus over `GF2_64`, monic, of degree `m.low.length`. -/
  m : Modulus GF2_64
  /-- The width in bits. -/
  bits : Nat
  bits_eq : bits = 64 * m.low.length
  irreducible : Irreducible m.low
  /-- The multiplier's generator. -/
  generator : K m
  generator_hasOrder : HasOrder generator (Dsig.Compiler.SlabSum.order bits)

namespace ChallengeField

variable (F : ChallengeField)

/-- The field's elements: `deg m` coefficients in `GF2_64`. -/
abbrev E : Type := K F.m

/-- The width in 64-bit words, `deg m` (the Rust `WORDS`). -/
def words : Nat := F.m.low.length

theorem bits_eq_words : F.bits = 64 * F.words := F.bits_eq

instance instLawfulIntegralDomain : LawfulIntegralDomain F.E := K.domain F.m F.irreducible

/-- All `2^bits` elements (never evaluated). -/
noncomputable def elems : List F.E := K.elems F.m GF2_64.elems

theorem length_elems : F.elems.length = 2 ^ F.bits := by
  rw [elems, K.length_elems, GF2_64.length_elems, ← Nat.pow_mul, F.bits_eq]

theorem nodup_elems : F.elems.Nodup := K.nodup_elems F.m GF2_64.nodup_elems

theorem mem_elems (a : F.E) : a ∈ F.elems := K.mem_elems F.m GF2_64.mem_elems a

/-- `a^(2^bits - 2)`, and `0⁻¹ = 0`. -/
def inv (a : F.E) : F.E := if a = zero then zero else powBin a (2 ^ F.bits - 2)

/-- `inv` is the data; `elems` enters only the proof. -/
instance instLawfulField : LawfulField F.E where
  inv := F.inv
  inv_zero := by rw [inv, ite_eq_left rfl]
  mul_inv_cancel := (fieldOfFinite F.elems F.nodup_elems F.mem_elems F.inv
    (by rw [inv, ite_eq_left rfl])
    (fun a ha => by rw [inv, ite_eq_right ha, powBin_eq, length_elems])).mul_inv_cancel

/-- Characteristic two, from `GF2_64`'s: the constants are a ring map. -/
theorem char2 : Dsig.Piop.Twist.Char2 F.E := by
  show add (one : K F.m) one = zero
  have h1 : (one : K F.m) = red F.m (Pol.C one) := rfl
  rw [h1, ← red_add, ← Pol.C_add, Dsig.Spine.IntMulOrder.gf_char2, Pol.C_zero, red_zero]

theorem bits_pos : 0 < F.bits := by
  rw [F.bits_eq]; have := F.m.pos; omega

/-- The order of the multiplicative group, `2^bits - 1`, in whose exponent the multiplier
argues (`Dsig.Compiler.SlabSum.order`). -/
abbrev order : Nat := Dsig.Compiler.SlabSum.order F.bits

theorem order_pos : 0 < F.order := Dsig.Compiler.SlabSum.order_pos F.bits_pos

end ChallengeField

/-- **`GF(2^320) = GF2_64[Y]/(Y^5 + Y^2 + 1)`**, the strict tiers' field: `BinExt320` with the
generator `1 + XY` (`Dsig.Spine.IntMulOrder.generator_hasOrder`). Reducible, so that a statement
over `F` read at `bin320` matches the existing `BinExt320` terms (`bin320.bits` is `320`,
`bin320.E` is `BinExt320`) under the reducible transparency `rw` and `simp` use. -/
abbrev bin320 : ChallengeField where
  m := mExt
  bits := 320
  bits_eq := rfl
  irreducible := BinExt320.irreducible_mExt
  generator := Dsig.Spine.IntMulOrder.generator
  generator_hasOrder := Dsig.Spine.IntMulOrder.generator_hasOrder

/-- **`GF(2^192) = GF2_64[Z]/(Z^3 + Z + 1)`**, Everyday80's field: `K192` with the generator
`X^3 + Z` (`Dsig.Spine.IntMulOrder.F192.generator_hasOrder`). Reducible, as `bin320`. -/
abbrev bin192 : ChallengeField where
  m := mK192
  bits := 192
  bits_eq := rfl
  irreducible := K192.irreducible_mK192
  generator := Dsig.Spine.IntMulOrder.F192.generator
  generator_hasOrder := Dsig.Spine.IntMulOrder.F192.generator_hasOrder

example : bin320.E = BinExt320 := rfl
example : bin192.E = K192 := rfl
example : bin320.words = 5 ∧ bin192.words = 3 := ⟨rfl, rfl⟩
example : bin320.order = 2 ^ 320 - 1 ∧ bin192.order = 2 ^ 192 - 1 := ⟨rfl, rfl⟩
example : bin320.generator = BinExt320.ofWords 1 2 0 0 0 := rfl
example : bin192.generator = K192.ofWords 8 1 0 := rfl
/-- The instances agree with the existing ones of `BinExt320` and `K192`. -/
example : (ChallengeField.instLawfulIntegralDomain bin320 : LawfulIntegralDomain BinExt320)
    = BinExt320.instLawfulIntegralDomain := rfl
example : (ChallengeField.instLawfulIntegralDomain bin192 : LawfulIntegralDomain K192)
    = K192.instLawfulIntegralDomain := rfl

#assert_std_axioms ChallengeField.length_elems ChallengeField.nodup_elems ChallengeField.mem_elems
  ChallengeField.char2 ChallengeField.bits_pos ChallengeField.order_pos
  ChallengeField.instLawfulField bin320 bin192

end Dsig.BinField
