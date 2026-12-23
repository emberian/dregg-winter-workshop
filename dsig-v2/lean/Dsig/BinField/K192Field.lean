-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.BinField.K192
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.BinField.K192Field` — inverses in `GF(2^192)`, and its elements as three words

`K192` is a finite integral domain, so `a^(2^192 - 2)` inverts every nonzero `a`. `ofW3 a b c` is the
element whose coefficients are three 64-bit words; every element is one, of exactly one triple.
-/

namespace Dsig.BinField.K192

set_option autoImplicit false

open Dsig.Piop CommRingOps LawfulCommRing

/-- `BinExt192::inverse`. -/
def inv (a : K192) : K192 := if a = zero then zero else powBin a (2 ^ 192 - 2)

instance instLawfulField : LawfulField K192 where
  inv := inv
  inv_zero := by rw [inv, ite_eq_left rfl]
  mul_inv_cancel := (fieldOfFinite elems nodup_elems mem_elems inv (by rw [inv, ite_eq_left rfl])
    (fun a ha => by rw [inv, ite_eq_right ha, powBin_eq, length_elems])).mul_inv_cancel

/-- `a + b Z + c Z^2` for three words. -/
def ofW3 (a b c : BitVec 64) : K192 := ofWords a.toNat b.toNat c.toNat

theorem gf_ofNat_inj {a b : BitVec 64} (h : GF2_64.ofNat a.toNat = GF2_64.ofNat b.toNat) : a = b := by
  have hv : a.toNat % 2 ^ 64 = b.toNat % 2 ^ 64 := congrArg GF2_64.val h
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hv
  exact BitVec.eq_of_toNat_eq hv

theorem ofW3_inj {a b c a' b' c' : BitVec 64} (h : ofW3 a b c = ofW3 a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  have hl : [GF2_64.ofNat a.toNat, GF2_64.ofNat b.toNat, GF2_64.ofNat c.toNat] =
      [GF2_64.ofNat a'.toNat, GF2_64.ofNat b'.toNat, GF2_64.ofNat c'.toNat] := congrArg Subtype.val h
  simp only [List.cons.injEq, and_true] at hl
  exact ⟨gf_ofNat_inj hl.1, gf_ofNat_inj hl.2.1, gf_ofNat_inj hl.2.2⟩

theorem ofW3_surj (k : K192) : ∃ a b c : BitVec 64, ofW3 a b c = k := by
  obtain ⟨l, hl⟩ := k
  match l, hl with
  | [x, y, z], hl =>
    refine ⟨BitVec.ofNat 64 x.val, BitVec.ofNat 64 y.val, BitVec.ofNat 64 z.val, Subtype.ext ?_⟩
    have g : ∀ v : GF2_64, GF2_64.ofNat (BitVec.ofNat 64 v.val).toNat = v := fun v => by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt, GF2_64.ofNat_val]
    show [GF2_64.ofNat _, GF2_64.ofNat _, GF2_64.ofNat _] = _
    rw [g, g, g]

#assert_std_axioms Dsig.BinField.K192.ofW3_inj Dsig.BinField.K192.ofW3_surj

end Dsig.BinField.K192
