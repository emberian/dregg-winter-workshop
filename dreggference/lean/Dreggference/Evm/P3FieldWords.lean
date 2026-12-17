-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3WideField

/-!
# `F` on machine words

`P3GateField.F` is `GF(2^64)[Y] / (Y^3 + Y + 1)`, stored as a list of three
`GF2_64` coefficients, each a natural number. Compiled code multiplies two of
them through the generic list-polynomial product and remainder, and every
coefficient of `2^63` or more is a GMP number. `FW` holds the same element as
three `UInt64` words in one object, with the coefficient formula of
`P3WideField.mul_limbs` on words (`GF64.hmulU`).

`toF : FW → F` is a bijection (`toF_ofF`, `ofF_toF`) that carries every
operation (`toF_add`, `toF_mul`, `toF_neg`, `toF_sub`, `toF_zero`, `toF_one`),
and the laws of `F` transport to `FW` (`instLawfulIntegralDomain`), so a
computation generic in a ring runs on `FW` and its result is read in `F`
through `toF`.
-/
namespace Dreggference.Evm.P3FieldWords
set_option autoImplicit false
open Dsig.Piop CommRingOps LawfulCommRing Dsig.BinField
open Dreggference.Evm.P3GateField

/-- A coefficient word as an element of `GF(2^64)`. -/
def kw (x : UInt64) : GF2_64 := ⟨x.toNat, x.toNat_lt⟩

theorem kw_inj {x y : UInt64} (h : kw x = kw y) : x = y := by
  apply UInt64.toNat_inj.1
  exact congrArg GF2_64.val h

theorem kw_xor (x y : UInt64) : kw (x ^^^ y) = add (kw x) (kw y) :=
  GF2_64.ext (by rw [GF2_64.add_val]; exact UInt64.toNat_xor x y)

/-- The product of two coefficient words in `GF(2^64)`. -/
def gm (x y : UInt64) : UInt64 := GF64.hmulU y 64 x 0

theorem kw_gm (x y : UInt64) : kw (gm x y) = mul (kw x) (kw y) := by
  apply GF2_64.ext
  rw [GF2_64.mul_val, GF64.rmul_eq_fast]
  unfold GF64.rmulFast
  rw [ite_eq_left ⟨(kw x).isLt, (kw y).isLt⟩]
  simp [kw, gm]

/-- `F` on three words. -/
structure FW where
  a : UInt64
  b : UInt64
  c : UInt64
deriving DecidableEq

instance : CommRingOps FW where
  zero := ⟨0, 0, 0⟩
  one := ⟨1, 0, 0⟩
  add x y := ⟨x.a ^^^ y.a, x.b ^^^ y.b, x.c ^^^ y.c⟩
  neg x := x
  sub x y := ⟨x.a ^^^ y.a, x.b ^^^ y.b, x.c ^^^ y.c⟩
  mul x y :=
    ⟨gm x.a y.a ^^^ (gm x.b y.c ^^^ gm x.c y.b),
     gm x.a y.b ^^^ (gm x.b y.a ^^^ (gm x.b y.c ^^^ (gm x.c y.b ^^^ gm x.c y.c))),
     gm x.a y.c ^^^ (gm x.b y.b ^^^ (gm x.c y.a ^^^ gm x.c y.c))⟩

/-- The element of `F` three words stand for. -/
def toF (x : FW) : F := limbs (kw x.a) (kw x.b) (kw x.c)

theorem toF_add (x y : FW) : toF (add x y) = add (toF x) (toF y) := by
  show limbs (kw (x.a ^^^ y.a)) (kw (x.b ^^^ y.b)) (kw (x.c ^^^ y.c)) = _
  rw [kw_xor, kw_xor, kw_xor]
  rfl

theorem toF_sub (x y : FW) : toF (sub x y) = sub (toF x) (toF y) := by
  show limbs (kw (x.a ^^^ y.a)) (kw (x.b ^^^ y.b)) (kw (x.c ^^^ y.c)) = _
  rw [kw_xor, kw_xor, kw_xor]
  rfl

theorem toF_neg (x : FW) : toF (neg x) = neg (toF x) := rfl

theorem toF_zero : toF zero = zero := rfl

theorem toF_one : toF one = one := by decide

theorem toF_mul (x y : FW) : toF (mul x y) = mul (toF x) (toF y) := by
  show limbs (kw (gm x.a y.a ^^^ (gm x.b y.c ^^^ gm x.c y.b)))
    (kw (gm x.a y.b ^^^ (gm x.b y.a ^^^ (gm x.b y.c ^^^ (gm x.c y.b ^^^ gm x.c y.c)))))
    (kw (gm x.a y.c ^^^ (gm x.b y.b ^^^ (gm x.c y.a ^^^ gm x.c y.c)))) = _
  simp only [kw_xor, kw_gm]
  exact (P3WideField.mul_limbs _ _ _ _ _ _).symm

theorem toF_inj {x y : FW} (h : toF x = toF y) : x = y := by
  have e := congrArg Subtype.val h
  simp only [toF, limbs, List.cons.injEq, and_true] at e
  obtain ⟨ha, hb, hc⟩ := e
  cases x; cases y
  simp only at ha hb hc
  rw [kw_inj ha, kw_inj hb, kw_inj hc]

/-- The words of an element of `F`. -/
def ofF (x : F) : FW :=
  ⟨(x.val.getD 0 zero).val.toUInt64, (x.val.getD 1 zero).val.toUInt64,
    (x.val.getD 2 zero).val.toUInt64⟩

theorem toF_ofF (x : F) : toF (ofF x) = x := by
  obtain ⟨l, hl⟩ := x
  match l, hl with
  | [p, q, r], _ =>
    show limbs (kw p.val.toUInt64) (kw q.val.toUInt64) (kw r.val.toUInt64) = ⟨[p, q, r], _⟩
    have e : ∀ t : GF2_64, kw t.val.toUInt64 = t := fun t =>
      GF2_64.ext (GF64.toNat_toUInt64 t.isLt)
    rw [e, e, e]
    rfl

theorem ofF_toF (x : FW) : ofF (toF x) = x := toF_inj (toF_ofF _)

/-! ## The laws, from `F` -/

instance instLawfulIntegralDomain : LawfulIntegralDomain FW where
  add_assoc a b c := toF_inj (by simp only [toF_add]; exact LawfulCommRing.add_assoc _ _ _)
  add_comm a b := toF_inj (by simp only [toF_add]; exact LawfulCommRing.add_comm _ _)
  zero_add a := toF_inj (by rw [toF_add, toF_zero]; exact LawfulCommRing.zero_add _)
  add_zero a := toF_inj (by rw [toF_add, toF_zero]; exact LawfulCommRing.add_zero _)
  add_left_neg a := toF_inj (by rw [toF_add, toF_neg, toF_zero]; exact LawfulCommRing.add_left_neg _)
  sub_eq_add_neg a b := toF_inj (by
    rw [toF_sub, toF_add, toF_neg]; exact LawfulCommRing.sub_eq_add_neg _ _)
  mul_assoc a b c := toF_inj (by simp only [toF_mul]; exact LawfulCommRing.mul_assoc _ _ _)
  mul_comm a b := toF_inj (by simp only [toF_mul]; exact LawfulCommRing.mul_comm _ _)
  one_mul a := toF_inj (by rw [toF_mul, toF_one]; exact LawfulCommRing.one_mul _)
  mul_one a := toF_inj (by rw [toF_mul, toF_one]; exact LawfulCommRing.mul_one _)
  left_distrib a b c := toF_inj (by
    simp only [toF_mul, toF_add]; exact LawfulCommRing.left_distrib _ _ _)
  right_distrib a b c := toF_inj (by
    simp only [toF_mul, toF_add]; exact LawfulCommRing.right_distrib _ _ _)
  zero_ne_one h := LawfulIntegralDomain.zero_ne_one (R := F) (by rw [← toF_zero, ← toF_one, h])
  mul_eq_zero a b h := by
    have e : mul (toF a) (toF b) = zero := by rw [← toF_mul, h]; rfl
    rcases LawfulIntegralDomain.mul_eq_zero _ _ e with z | z
    · exact .inl (toF_inj (z.trans toF_zero.symm))
    · exact .inr (toF_inj (z.trans toF_zero.symm))

end Dreggference.Evm.P3FieldWords

open Dreggference.Evm.P3FieldWords in
#assert_std_axioms kw_gm toF_add toF_mul toF_one toF_inj toF_ofF instLawfulIntegralDomain
