-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.BinField.ChallengeField
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.BinField.ChallengeFieldAlg` — the challenge field of a tier with `+`, `*` and `grind`

`Dsig.BinField.ChallengeField` is an extension `GF2_64[Y] / (m)` with its field laws
(`ChallengeField.instLawfulField`). This file gives its carrier `F.E` the notation (`+`, `*`, `0`, `1`, ..) and a
`Lean.Grind.Field` of characteristic two, for every `F`, so that a statement about a verifier's arithmetic is written
once and read at `bin320` (five words a value) and at `bin192` (three). The instances of `BinExt320`
(`PanZk.Zkvm.BinExtVole`) are these at `bin320`, so a term over `bin320.E` and one over `BinExt320` are one term.

`F.words` is the number of 64-bit words of a value; `ofLimbs` is the value of a list of words, `c₀ + c₁ Y + ..`, and
`limb l n` the value `n Y^l`. At `bin320`, `ofLimbs` is `BinExt320.ofWords` (`ofLimbs_bin320`).
-/

namespace Dsig.BinField.ChallengeField

open Dsig.Piop CommRingOps

set_option autoImplicit false

variable (F : ChallengeField)

theorem add_self (a : F.E) : add a a = zero := by
  have h := LawfulCommRing.left_distrib a (one : F.E) one
  rw [LawfulCommRing.mul_one, show add (one : F.E) one = zero from F.char2, LawfulCommRing.mul_zero] at h
  exact h.symm

theorem neg_eq (a : F.E) : neg a = a := by
  have h1 : add (neg a) a = zero := LawfulCommRing.add_left_neg a
  have h3 := congrArg (fun z => add z a) (h1.trans (F.add_self a).symm)
  rw [LawfulCommRing.add_assoc, F.add_self, LawfulCommRing.add_zero, LawfulCommRing.zero_add] at h3
  exact h3

def natCastE (n : Nat) : F.E := if n % 2 = 0 then zero else one

def intCastE (i : Int) : F.E := if i % 2 = 0 then zero else one

def zpowE (a : F.E) : Int → F.E
  | .ofNat n => npow a n
  | .negSucc n => LawfulField.inv (npow a (n + 1))

theorem inv_one : LawfulField.inv (one : F.E) = one := by
  have h := LawfulField.mul_inv_cancel (F := F.E) one (fun e => LawfulIntegralDomain.zero_ne_one e.symm)
  rwa [LawfulCommRing.one_mul] at h

theorem inv_inv (a : F.E) : LawfulField.inv (LawfulField.inv a) = a := by
  by_cases ha : a = zero
  · subst ha; rw [LawfulField.inv_zero, LawfulField.inv_zero]
  · have hia : LawfulField.inv a ≠ zero := by
      intro h
      have hm := LawfulField.mul_inv_cancel a ha
      rw [h, LawfulCommRing.mul_zero] at hm
      exact LawfulIntegralDomain.zero_ne_one hm
    have h1 := LawfulField.mul_inv_cancel a ha
    have h2 := LawfulField.mul_inv_cancel (LawfulField.inv a) hia
    have h3 : mul (LawfulField.inv a) a = mul (LawfulField.inv a) (LawfulField.inv (LawfulField.inv a)) := by
      rw [LawfulCommRing.mul_comm (LawfulField.inv a) a, h1, h2]
    exact (LawfulIntegralDomain.mul_left_cancel hia h3).symm

instance instAddE : Add F.E := ⟨add⟩
instance instMulE : Mul F.E := ⟨mul⟩
instance instNegE : Neg F.E := ⟨neg⟩
instance instSubE : Sub F.E := ⟨sub⟩
instance instInvE : Inv F.E := ⟨LawfulField.inv⟩
instance instDivE : Div F.E := ⟨fun a b => mul a (LawfulField.inv b)⟩
instance instNatCastE : NatCast F.E := ⟨F.natCastE⟩
instance instIntCastE : IntCast F.E := ⟨F.intCastE⟩
instance instOfNatE (n : Nat) : OfNat F.E n := ⟨F.natCastE n⟩
instance instNSMulE : SMul Nat F.E := ⟨fun n a => mul (F.natCastE n) a⟩
instance instZSMulE : SMul Int F.E := ⟨fun i a => mul (F.intCastE i) a⟩
instance instNPowE : HPow F.E Nat F.E := ⟨npow⟩
instance instZPowE : HPow F.E Int F.E := ⟨F.zpowE⟩
instance instReprE : Repr F.E := ⟨fun x _ => repr (x.1.map (·.val))⟩
instance instInhabitedE : Inhabited F.E := ⟨zero⟩

instance instGrindSemiringE : Lean.Grind.Semiring F.E where
  add_zero := LawfulCommRing.add_zero
  add_comm := LawfulCommRing.add_comm
  add_assoc := LawfulCommRing.add_assoc
  mul_assoc := LawfulCommRing.mul_assoc
  mul_one := LawfulCommRing.mul_one
  one_mul := LawfulCommRing.one_mul
  left_distrib := LawfulCommRing.left_distrib
  right_distrib := LawfulCommRing.right_distrib
  zero_mul := LawfulCommRing.zero_mul
  mul_zero := LawfulCommRing.mul_zero
  pow_zero _ := rfl
  pow_succ a n := LawfulCommRing.mul_comm a (npow a n)
  ofNat_succ n := by
    show F.natCastE (n + 1) = add (F.natCastE n) one
    unfold natCastE
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1, LawfulCommRing.zero_add]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1, F.add_self]
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul _ _ := rfl

instance instGrindCommSemiringE : Lean.Grind.CommSemiring F.E where
  mul_comm := LawfulCommRing.mul_comm

instance instGrindRingE : Lean.Grind.Ring F.E where
  neg_add_cancel := LawfulCommRing.add_left_neg
  sub_eq_add_neg := LawfulCommRing.sub_eq_add_neg
  neg_zsmul i a := by
    show mul (F.intCastE (-i)) a = neg (mul (F.intCastE i) a)
    rw [F.neg_eq]
    unfold intCastE
    by_cases h : i % 2 = 0 <;> simp [h]
  zsmul_natCast_eq_nsmul n a := by
    show mul (F.intCastE (n : Int)) a = mul (F.natCastE n) a
    unfold intCastE natCastE
    have hiff : ((n : Int) % 2 = 0) ↔ (n % 2 = 0) := by omega
    by_cases h : n % 2 = 0 <;> simp [h, hiff]
  intCast_ofNat n := by
    show F.intCastE (n : Int) = F.natCastE n
    unfold intCastE natCastE
    have hiff : ((n : Int) % 2 = 0) ↔ (n % 2 = 0) := by omega
    by_cases h : n % 2 = 0 <;> simp [h, hiff]
  intCast_neg i := by
    show F.intCastE (-i) = neg (F.intCastE i)
    rw [F.neg_eq]
    unfold intCastE
    by_cases h : i % 2 = 0 <;> simp [h]

instance instGrindCommRingE : Lean.Grind.CommRing F.E where
  mul_comm := LawfulCommRing.mul_comm

instance instGrindFieldE : Lean.Grind.Field F.E where
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := LawfulIntegralDomain.zero_ne_one
  inv_zero := LawfulField.inv_zero
  mul_inv_cancel := @LawfulField.mul_inv_cancel F.E _
  zpow_zero _ := rfl
  zpow_succ a n := by
    show F.zpowE a ((n : Int) + 1) = mul (F.zpowE a (n : Int)) a
    exact LawfulCommRing.mul_comm a (npow a n)
  zpow_neg a i := by
    show F.zpowE a (-i) = LawfulField.inv (F.zpowE a i)
    cases i with
    | ofNat n =>
      cases n with
      | zero => exact F.inv_one.symm
      | succ n => rfl
    | negSucc n =>
      exact (F.inv_inv (npow a (n + 1))).symm

instance instIsCharPE : Lean.Grind.IsCharP F.E 2 where
  ofNat_ext_iff {x y} := by
    show F.natCastE x = F.natCastE y ↔ x % 2 = y % 2
    unfold natCastE
    have hne : (zero : F.E) ≠ one := LawfulIntegralDomain.zero_ne_one
    by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0 <;> simp [hx, hy, hne, Ne.symm hne] <;> omega

theorem zero_def : (0 : F.E) = zero := rfl
theorem one_def : (1 : F.E) = one := rfl
theorem add_def (a b : F.E) : a + b = add a b := rfl
theorem mul_def (a b : F.E) : a * b = mul a b := rfl

/-! ## Words -/

/-- The value `c₀ + c₁ Y + ..` of `words F` words, each below `2^64`: the Rust `E::from_words`. A shorter list is
filled with zero words and a longer one cut. -/
def ofLimbs (ws : List Nat) : F.E :=
  ⟨(List.range F.words).map fun l => GF2_64.ofNat (ws.getD l 0), by rw [List.length_map, List.length_range]; rfl⟩

/-- The value `n Y^l`. -/
def limb (l n : Nat) : F.E := F.ofLimbs ((List.range F.words).map fun j => if j = l then n else 0)

/-- The element `n` of the base field. -/
def base (n : Nat) : F.E := F.limb 0 n

@[simp] theorem words_bin320 : bin320.words = 5 := rfl
@[simp] theorem words_bin192 : bin192.words = 3 := rfl

theorem ofLimbs_bin320 (c₀ c₁ c₂ c₃ c₄ : Nat) :
    bin320.ofLimbs [c₀, c₁, c₂, c₃, c₄] = BinExt320.ofWords c₀ c₁ c₂ c₃ c₄ := rfl

theorem ofLimbs_bin192 (c₀ c₁ c₂ : Nat) : bin192.ofLimbs [c₀, c₁, c₂] = K192.ofWords c₀ c₁ c₂ := rfl

theorem base_bin320 (n : Nat) : bin320.base n = BinExt320.ofWords n 0 0 0 0 := rfl

#assert_std_axioms add_self neg_eq inv_inv instGrindFieldE instIsCharPE ofLimbs_bin320 ofLimbs_bin192

end Dsig.BinField.ChallengeField
