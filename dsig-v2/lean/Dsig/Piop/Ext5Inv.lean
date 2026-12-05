/-
# `Dsig.Piop.Ext5Inv` — `Ext5` is a field

`Ext5.inverse` in `crates/dsig-field/src/ext5.rs` is `a^(p^5 - 2)` with `0⁻¹ = 0`. `toK` is an
injective ring map into `K m5`, which is a field (`Dsig.BinField.K.field`, irreducibility
`irreducible_m5`), and its inverse there is the same power, so `mul a (inv a) = one` transfers.
-/
import Dsig.Piop.Ext5Field

namespace Dsig.Piop.Ext5Field

open Dsig.BinField CommRingOps LawfulCommRing

set_option autoImplicit false

/-- `a^(p^5 - 2)`, and `0⁻¹ = 0`. -/
def inv (a : Ext5) : Ext5 := if a = Ext5.zero then Ext5.zero else powBin a (p61 ^ 5 - 2)

theorem toK_npow (a : Ext5) : ∀ n : Nat, toK (npow a n) = npow (toK a) n
  | 0 => toK_one
  | n + 1 => by
    show toK (Ext5.mul a (npow a n)) = mul (toK a) (npow (toK a) n)
    rw [toK_mul, toK_npow a n]

theorem length_K_elems : (K.elems m5 Fp61Elems.elems).length = p61 ^ 5 := by
  rw [K.length_elems, Fp61Elems.length_elems]; rfl

/-- `Ext5` is a field. -/
instance instLawfulField : LawfulField Ext5 where
  inv := inv
  inv_zero := by simp only [inv]; rfl
  mul_inv_cancel a ha := by
    letI hK : LawfulField (K m5) :=
      K.field m5 irreducible_m5 Fp61Elems.elems Fp61Elems.nodup_elems Fp61Elems.mem_elems
    have ha' : a ≠ Ext5.zero := ha
    have hk : toK a ≠ (zero : K m5) := fun h => ha' (toK_inj (h.trans toK_zero.symm))
    have hc := hK.mul_inv_cancel (toK a) hk
    have hinvK : hK.inv (toK a) = npow (toK a) (p61 ^ 5 - 2) := by
      show (if toK a = zero then zero else powBin (toK a) ((K.elems m5 Fp61Elems.elems).length - 2)) = _
      rw [ite_eq_right hk, powBin_eq, length_K_elems]
    apply toK_inj
    show toK (Ext5.mul a (inv a)) = toK Ext5.one
    rw [toK_mul, inv, ite_eq_right ha', powBin_eq, toK_npow, toK_one, ← hinvK]
    exact hc

/-- The falsifier of `inv`: `2 · 2⁻¹ = 1` in `Ext5`, evaluated. -/
theorem two_mul_inv_two :
    Ext5.mul ⟨Fp61.ofNat 2, Fp61.ofNat 0, Fp61.ofNat 0, Fp61.ofNat 0, Fp61.ofNat 0⟩
      (inv ⟨Fp61.ofNat 2, Fp61.ofNat 0, Fp61.ofNat 0, Fp61.ofNat 0, Fp61.ofNat 0⟩) = Ext5.one := by
  decide +kernel

end Dsig.Piop.Ext5Field
