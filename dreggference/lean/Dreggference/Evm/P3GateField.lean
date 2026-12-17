-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.BinField.GF2_64

/-!
The polynomial model of Plonky3 0d80373 binary-field/src/poly192.rs.
The base modulus is X^64 + X^4 + X^3 + X + 1. Dsig proves that field
and supplies the quotient construction and Ben-Or criterion used here.
This is a field and representation proof, separate from correctness of
any optimized multiplication or inversion routine.
-/
namespace Dreggference.Evm.P3GateField
set_option autoImplicit false
open Dsig.Piop CommRingOps LawfulCommRing Dsig.BinField

def cubic : Modulus GF2_64 := ⟨[one, one, zero], by decide⟩
abbrev F := K cubic

def limbs (a b c : GF2_64) : F := ⟨[a, b, c], rfl⟩

-- In the quotient Y^8 = Y, so Y^(2^64) = Y². The only Ben-Or
-- certificate for degree three is (Y² - Y)⁻¹ = 1 + Y.
theorem irreducible : Irreducible cubic.low := by
  apply irreducible_of_benOr GF2_64.elems GF2_64.nodup_elems GF2_64.mem_elems 64
    GF2_64.length_elems cubic
  intro i h₁ h₂
  change 2 * i ≤ 3 at h₂
  obtain rfl : i = 1 := by omega
  refine ⟨limbs one one zero, ?_⟩
  have frob : sqIter (K.X cubic) 64 = limbs zero zero one := by decide +kernel
  rw [show 64 * 1 = 64 from rfl, frob]
  decide +kernel

instance : LawfulIntegralDomain F := K.domain cubic irreducible

noncomputable def elems : List F := K.elems cubic GF2_64.elems
theorem length_elems : elems.length = 2 ^ 192 := by
  rw [elems, K.length_elems, GF2_64.length_elems, ← Nat.pow_mul,
    show 64 * cubic.low.length = 192 from rfl]

theorem nodup_elems : elems.Nodup := K.nodup_elems cubic GF2_64.nodup_elems
theorem mem_elems (a : F) : a ∈ elems := K.mem_elems cubic GF2_64.mem_elems a

def inverse (a : F) : F := if a = zero then zero else powBin a (2 ^ 192 - 2)

instance : LawfulField F where
  inv := inverse
  inv_zero := by rw [inverse, ite_eq_left rfl]
  mul_inv_cancel := (fieldOfFinite elems nodup_elems mem_elems inverse
    (by rw [inverse, ite_eq_left rfl])
    (fun a ha => by rw [inverse, ite_eq_right ha, powBin_eq, length_elems])).mul_inv_cancel

theorem induction_limbs {P : F → Prop} (x : F)
    (step : ∀ a b c, P (limbs a b c)) : P x := by
  obtain ⟨l, h⟩ := x
  change l.length = 3 at h
  match l with
  | [a,b,c] => exact step a b c
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at h

theorem two (x : F) : add x x = zero := by
  apply induction_limbs x
  intro a b c
  have twice (d : GF2_64) : add d d = zero := GF2_64.ext (Nat.xor_self d.val)
  change limbs (add a a) (add b b) (add c c) = zero
  rw [twice, twice, twice]
  rfl

end Dreggference.Evm.P3GateField
#print axioms Dreggference.Evm.P3GateField.irreducible
