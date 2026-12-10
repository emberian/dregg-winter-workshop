import Dsig.BinField.BinExt
import PanZk.Zkvm.VoleQs

/-! # `PanZk.Zkvm.BinExtVole` — `BinExt320` as a `Grind.Field`, basis embedding, and `VoleHash` extension

Instantiates the concrete MAC field `E = GF(2^64)[Y] / (Y^5 + Y^2 + 1)` (`Dsig.BinField.BinExt320`,
`|E| = 2^320`) used by `crates/panzk-voleith` as a `Lean.Grind.Field` of characteristic `2`, and
proves the concrete algebraic properties that `PanZk.Zkvm.VoleQsRbr` previously carried as
hypotheses:

* `embBinExt320_inj`: the `nΔ`-bit embedding `n ↦ from_words(n)` into `BinExt320` is injective on
  `n < 2^320` (hence on `n < 2^nΔ` for every parameter set with `nΔ ≤ 320`).
* `voleHashExt`: the key-vector extension `H q = Σ_c VoleHash(Q_c) ⊗ basis(c)` of `crates/panzk-
  voleith/src/vole.rs::VoleHash`, expressed both by its `GF(2)`-matrix action on `q : Nat → E` and
  proved bit-for-bit identical to the column-wise tensor sum (`voleHashExt_tensor_eq`).
* `voleHashExt_add`, `voleHashExt_smul`: `E`-linearity of `voleHashExt`.
* `voleHashExt_univ`: `2^-(320 r)` universality over `voleHashKeys blocks r` for every nonzero
  `q : Nat → BinExt320` supported below `L = 320 * (blocks + r)`. -/

namespace PanZk.Zkvm.BinExtVole

open Dsig.Piop Dsig.BinField
open PanZk.Zkvm.VoleQs

set_option autoImplicit false
set_option exponentiation.threshold 512

/-! ## `BinExt320` as a `Lean.Grind.Field` of characteristic 2 -/

private theorem gf2_64_add_self (a : GF2_64) : CommRingOps.add a a = CommRingOps.zero :=
  GF2_64.ext (Nat.xor_self a.val)

private theorem padd_self : ∀ l : List GF2_64, padd l l = List.replicate l.length CommRingOps.zero
  | [] => rfl
  | a :: l => by
    simp only [padd, gf2_64_add_self, padd_self l, List.length_cons, List.replicate_succ]

theorem binExt_add_self (a : BinExt320) : CommRingOps.add a a = CommRingOps.zero :=
  K.ext (by rw [K.add_val, padd_self, a.2]; rfl)

theorem binExt_neg_eq (a : BinExt320) : CommRingOps.neg a = a := by
  have h1 : CommRingOps.add (CommRingOps.neg a) a = CommRingOps.zero := LawfulCommRing.add_left_neg a
  have h2 : CommRingOps.add a a = CommRingOps.zero := binExt_add_self a
  have h3 := congrArg (fun z => CommRingOps.add z a) (h1.trans h2.symm)
  rw [LawfulCommRing.add_assoc, binExt_add_self, LawfulCommRing.add_zero,
    LawfulCommRing.zero_add] at h3
  exact h3

private def natCastBinExt (n : Nat) : BinExt320 :=
  if n % 2 = 0 then CommRingOps.zero else CommRingOps.one

private def intCastBinExt (i : Int) : BinExt320 :=
  if i % 2 = 0 then CommRingOps.zero else CommRingOps.one

private def zpowBinExt (a : BinExt320) : Int → BinExt320
  | .ofNat n => npow a n
  | .negSucc n => LawfulField.inv (npow a (n + 1))

private theorem inv_one_binExt : LawfulField.inv (CommRingOps.one : BinExt320) = CommRingOps.one := by
  have h := LawfulField.mul_inv_cancel (F := BinExt320) CommRingOps.one
    (fun e => LawfulIntegralDomain.zero_ne_one e.symm)
  rwa [LawfulCommRing.one_mul] at h

private theorem inv_inv_binExt (a : BinExt320) :
    LawfulField.inv (LawfulField.inv a) = a := by
  by_cases ha : a = CommRingOps.zero
  · subst ha; rw [LawfulField.inv_zero, LawfulField.inv_zero]
  · have hia : LawfulField.inv a ≠ CommRingOps.zero := by
      intro h
      have hm := LawfulField.mul_inv_cancel a ha
      rw [h, LawfulCommRing.mul_zero] at hm
      exact LawfulIntegralDomain.zero_ne_one hm
    have h1 := LawfulField.mul_inv_cancel a ha
    have h2 := LawfulField.mul_inv_cancel (LawfulField.inv a) hia
    have h3 : CommRingOps.mul (LawfulField.inv a) a =
        CommRingOps.mul (LawfulField.inv a) (LawfulField.inv (LawfulField.inv a)) := by
      rw [LawfulCommRing.mul_comm (LawfulField.inv a) a, h1, h2]
    exact (LawfulIntegralDomain.mul_left_cancel hia h3).symm

instance instAddBinExt320 : Add BinExt320 := ⟨CommRingOps.add⟩
instance instMulBinExt320 : Mul BinExt320 := ⟨CommRingOps.mul⟩
instance instNegBinExt320 : Neg BinExt320 := ⟨CommRingOps.neg⟩
instance instSubBinExt320 : Sub BinExt320 := ⟨CommRingOps.sub⟩
instance instInvBinExt320 : Inv BinExt320 := ⟨LawfulField.inv⟩
instance instDivBinExt320 : Div BinExt320 := ⟨fun a b => CommRingOps.mul a (LawfulField.inv b)⟩
instance instNatCastBinExt320 : NatCast BinExt320 := ⟨natCastBinExt⟩
instance instIntCastBinExt320 : IntCast BinExt320 := ⟨intCastBinExt⟩
instance instOfNatBinExt320 (n : Nat) : OfNat BinExt320 n := ⟨natCastBinExt n⟩
instance instNSMulBinExt320 : SMul Nat BinExt320 := ⟨fun n a => CommRingOps.mul (natCastBinExt n) a⟩
instance instZSMulBinExt320 : SMul Int BinExt320 := ⟨fun i a => CommRingOps.mul (intCastBinExt i) a⟩
instance instNPowBinExt320 : HPow BinExt320 Nat BinExt320 := ⟨npow⟩
instance instZPowBinExt320 : HPow BinExt320 Int BinExt320 := ⟨zpowBinExt⟩

private theorem ofNat_zero_eq : (0 : BinExt320) = CommRingOps.zero := rfl
private theorem ofNat_one_eq : (1 : BinExt320) = CommRingOps.one := rfl

instance instGrindSemiringBinExt320 : Lean.Grind.Semiring BinExt320 where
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
    show natCastBinExt (n + 1) = CommRingOps.add (natCastBinExt n) CommRingOps.one
    unfold natCastBinExt
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1, LawfulCommRing.zero_add]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1, binExt_add_self]
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul _ _ := rfl

instance instGrindCommSemiringBinExt320 : Lean.Grind.CommSemiring BinExt320 where
  mul_comm := LawfulCommRing.mul_comm

instance instGrindRingBinExt320 : Lean.Grind.Ring BinExt320 where
  neg_add_cancel := LawfulCommRing.add_left_neg
  sub_eq_add_neg := LawfulCommRing.sub_eq_add_neg
  neg_zsmul i a := by
    show CommRingOps.mul (intCastBinExt (-i)) a = CommRingOps.neg (CommRingOps.mul (intCastBinExt i) a)
    rw [binExt_neg_eq]
    unfold intCastBinExt
    by_cases h : i % 2 = 0 <;> simp [h]
  zsmul_natCast_eq_nsmul n a := by
    show CommRingOps.mul (intCastBinExt (n : Int)) a = CommRingOps.mul (natCastBinExt n) a
    unfold intCastBinExt natCastBinExt
    have hiff : ((n : Int) % 2 = 0) ↔ (n % 2 = 0) := by omega
    by_cases h : n % 2 = 0 <;> simp [h, hiff]
  intCast_ofNat n := by
    show intCastBinExt (n : Int) = natCastBinExt n
    unfold intCastBinExt natCastBinExt
    have hiff : ((n : Int) % 2 = 0) ↔ (n % 2 = 0) := by omega
    by_cases h : n % 2 = 0 <;> simp [h, hiff]
  intCast_neg i := by
    show intCastBinExt (-i) = CommRingOps.neg (intCastBinExt i)
    rw [binExt_neg_eq]
    unfold intCastBinExt
    by_cases h : i % 2 = 0 <;> simp [h]

instance instGrindCommRingBinExt320 : Lean.Grind.CommRing BinExt320 where
  mul_comm := LawfulCommRing.mul_comm

instance instGrindFieldBinExt320 : Lean.Grind.Field BinExt320 where
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := LawfulIntegralDomain.zero_ne_one
  inv_zero := LawfulField.inv_zero
  mul_inv_cancel := @LawfulField.mul_inv_cancel BinExt320 _
  zpow_zero _ := rfl
  zpow_succ a n := by
    show zpowBinExt a ((n : Int) + 1) = CommRingOps.mul (zpowBinExt a (n : Int)) a
    exact LawfulCommRing.mul_comm a (npow a n)
  zpow_neg a i := by
    show zpowBinExt a (-i) = LawfulField.inv (zpowBinExt a i)
    cases i with
    | ofNat n =>
      cases n with
      | zero => exact inv_one_binExt.symm
      | succ n => rfl
    | negSucc n =>
      exact (inv_inv_binExt (npow a (n + 1))).symm

instance instIsCharPBinExt320 : Lean.Grind.IsCharP BinExt320 2 where
  ofNat_ext_iff {x y} := by
    show natCastBinExt x = natCastBinExt y ↔ x % 2 = y % 2
    unfold natCastBinExt
    have hne : (CommRingOps.zero : BinExt320) ≠ CommRingOps.one := LawfulIntegralDomain.zero_ne_one
    by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0 <;> simp [hx, hy, hne, Ne.symm hne] <;> omega

/-! ## Bit coordinates, basis expansion, and injective embedding (`hemb`) -/

/-- The `l`-th 64-bit limb of `x : BinExt320` as a natural number below `2^64`. -/
def limbOf (x : BinExt320) (l : Nat) : Nat := (x.1.getD l CommRingOps.zero).val

/-- Bit `c < 320` (basis coordinate `X^(c mod 64) Y^(c / 64)`) of `x : BinExt320`. -/
def coord (x : BinExt320) (c : Nat) : Bool := (limbOf x (c / 64)).testBit (c % 64)

/-- Pack `k` little-endian bits into a natural number `< 2^k`. -/
def packBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => packBits k f + (if f k then 2 ^ k else 0)

theorem packBits_lt : ∀ (k : Nat) (f : Nat → Bool), packBits k f < 2 ^ k
  | 0, _ => by simp [packBits]
  | k + 1, f => by
    have ih := packBits_lt k f
    simp only [packBits, Nat.pow_succ]
    split <;> omega

theorem testBit_packBits : ∀ (k : Nat) (f : Nat → Bool) (i : Nat),
    (packBits k f).testBit i = (decide (i < k) && f i)
  | 0, _, _ => by simp [packBits]
  | k + 1, f, i => by
    have hlt := packBits_lt k f
    simp only [packBits]
    by_cases hf : f k = true
    · simp only [hf, ↓reduceIte]
      rw [Nat.add_comm, show 2 ^ k = 2 ^ k * 1 by omega, Nat.testBit_two_pow_mul_add _ hlt]
      by_cases hi : i < k
      · simp [hi, testBit_packBits k f i, show i < k + 1 by omega]
      · by_cases hik : i = k
        · subst hik; simp [hf]
        · have : 0 < i - k := by omega
          have htb : (1 : Nat).testBit (i - k) = false :=
            Nat.testBit_lt_two_pow (Nat.one_lt_two_pow_iff.mpr (by omega))
          simp [hi, show ¬ i < k + 1 by omega, htb]
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, testBit_packBits k f i]
      by_cases hi : i < k
      · simp [hi, show i < k + 1 by omega]
      · by_cases hik : i = k
        · subst hik; simp [hf]
        · simp [hi, show ¬ i < k + 1 by omega]

/-- Build a `BinExt320` element from its 320 `GF(2)` basis coordinates (matching Rust `from_words`). -/
def fromBits (f : Nat → Bool) : BinExt320 :=
  BinExt320.ofWords
    (packBits 64 fun b => f b)
    (packBits 64 fun b => f (64 + b))
    (packBits 64 fun b => f (128 + b))
    (packBits 64 fun b => f (192 + b))
    (packBits 64 fun b => f (256 + b))

/-- Embed an integer `n` into `BinExt320` via its low 320 bits (matching Rust `from_words` /
`decode_delta`). -/
def embBinExt320 (n : Nat) : BinExt320 := fromBits n.testBit

theorem limbOf_ofWords (c0 c1 c2 c3 c4 : Nat) (l : Nat) :
    limbOf (BinExt320.ofWords c0 c1 c2 c3 c4) l =
      match l with
      | 0 => c0 % 2 ^ 64
      | 1 => c1 % 2 ^ 64
      | 2 => c2 % 2 ^ 64
      | 3 => c3 % 2 ^ 64
      | 4 => c4 % 2 ^ 64
      | _ => 0 := by
  match l with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | _ + 5 => rfl

theorem limbOf_ofWords_0 (c0 c1 c2 c3 c4 : Nat) :
    limbOf (BinExt320.ofWords c0 c1 c2 c3 c4) 0 = c0 % 2 ^ 64 := rfl
theorem limbOf_ofWords_1 (c0 c1 c2 c3 c4 : Nat) :
    limbOf (BinExt320.ofWords c0 c1 c2 c3 c4) 1 = c1 % 2 ^ 64 := rfl
theorem limbOf_ofWords_2 (c0 c1 c2 c3 c4 : Nat) :
    limbOf (BinExt320.ofWords c0 c1 c2 c3 c4) 2 = c2 % 2 ^ 64 := rfl
theorem limbOf_ofWords_3 (c0 c1 c2 c3 c4 : Nat) :
    limbOf (BinExt320.ofWords c0 c1 c2 c3 c4) 3 = c3 % 2 ^ 64 := rfl
theorem limbOf_ofWords_4 (c0 c1 c2 c3 c4 : Nat) :
    limbOf (BinExt320.ofWords c0 c1 c2 c3 c4) 4 = c4 % 2 ^ 64 := rfl

theorem coord_fromBits (f : Nat → Bool) (c : Nat) (hc : c < 320) :
    coord (fromBits f) c = f c := by
  unfold coord fromBits
  have hb : c % 64 < 64 := Nat.mod_lt c (by decide)
  obtain h0 | h1 | h2 | h3 | h4 :
      c / 64 = 0 ∨ c / 64 = 1 ∨ c / 64 = 2 ∨ c / 64 = 3 ∨ c / 64 = 4 := by omega
  · rw [h0, limbOf_ofWords_0, Nat.mod_eq_of_lt (packBits_lt 64 _), testBit_packBits,
      decide_eq_true hb, Bool.true_and, show c % 64 = c by omega]
  · rw [h1, limbOf_ofWords_1, Nat.mod_eq_of_lt (packBits_lt 64 _), testBit_packBits,
      decide_eq_true hb, Bool.true_and, show 64 + c % 64 = c by omega]
  · rw [h2, limbOf_ofWords_2, Nat.mod_eq_of_lt (packBits_lt 64 _), testBit_packBits,
      decide_eq_true hb, Bool.true_and, show 128 + c % 64 = c by omega]
  · rw [h3, limbOf_ofWords_3, Nat.mod_eq_of_lt (packBits_lt 64 _), testBit_packBits,
      decide_eq_true hb, Bool.true_and, show 192 + c % 64 = c by omega]
  · rw [h4, limbOf_ofWords_4, Nat.mod_eq_of_lt (packBits_lt 64 _), testBit_packBits,
      decide_eq_true hb, Bool.true_and, show 256 + c % 64 = c by omega]

theorem ext_coord (x y : BinExt320) (h : ∀ c < 320, coord x c = coord y c) : x = y := by
  apply K.ext
  apply List.ext_getElem (x.2.trans y.2.symm)
  intro l h1 h2
  have hl : l < 5 := by
    have hlen : x.1.length = 5 := x.2
    omega
  apply GF2_64.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 64
  · have hc : 64 * l + b < 320 := by omega
    have := h (64 * l + b) hc
    simp only [coord, limbOf, show (64 * l + b) / 64 = l by omega,
      show (64 * l + b) % 64 = b by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Option.getD_some] at this
    exact this
  · have h64 : 64 ≤ b := by omega
    have hpow : 2 ^ 64 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h64
    have hx := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (x.1[l]'h1).isLt hpow)
    have hy := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (y.1[l]'h2).isLt hpow)
    rw [hx, hy]

theorem coord_zero (c : Nat) : coord (0 : BinExt320) c = false := by
  unfold coord limbOf
  have hval : ((List.replicate 5 (CommRingOps.zero : GF2_64)).getD (c / 64) CommRingOps.zero).val = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  change ((List.replicate 5 (CommRingOps.zero : GF2_64)).getD (c / 64) CommRingOps.zero).val.testBit (c % 64) = false
  rw [hval]
  exact Nat.zero_testBit _

theorem padd_getD : ∀ (a b : List GF2_64) (l : Nat),
    (padd a b).getD l CommRingOps.zero =
      CommRingOps.add (a.getD l CommRingOps.zero) (b.getD l CommRingOps.zero)
  | [], b, l => by
    simp only [padd, List.getD_nil]
    exact (LawfulCommRing.zero_add _).symm
  | a :: as, [], l => by
    simp only [padd, List.getD_nil]
    exact (LawfulCommRing.add_zero _).symm
  | a :: as, b :: bs, 0 => rfl
  | a :: as, b :: bs, l + 1 => by
    simp only [padd, List.getD_cons_succ]
    exact padd_getD as bs l

theorem coord_add (x y : BinExt320) (c : Nat) : coord (x + y) c = (coord x c ^^ coord y c) := by
  unfold coord limbOf
  show ((padd x.1 y.1).getD (c / 64) CommRingOps.zero).val.testBit (c % 64) = _
  rw [padd_getD, GF2_64.add_val, Nat.testBit_xor]

theorem fromBits_zero : fromBits (fun _ => false) = 0 := by
  apply ext_coord
  intro c hc
  rw [coord_fromBits _ c hc, coord_zero]

theorem fromBits_xor (f g : Nat → Bool) :
    fromBits (fun c => f c ^^ g c) = fromBits f + fromBits g := by
  apply ext_coord
  intro c hc
  rw [coord_fromBits _ c hc, coord_add, coord_fromBits _ c hc, coord_fromBits _ c hc]

/-- **Injectivity of the `Δ`-bit embedding into `BinExt320`** (discharges `hemb` in
`VoleQsRbr.delta_round` and `delta_round_sha256`). -/
theorem embBinExt320_inj (a b : Nat) (ha : a < 2 ^ 320) (hb : b < 2 ^ 320)
    (h : embBinExt320 a = embBinExt320 b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro c
  by_cases hc : c < 320
  · have h1 := congrArg (fun x => coord x c) h
    simpa only [embBinExt320, coord_fromBits _ c hc] using h1
  · have hpow : 2 ^ 320 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hc)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hpow)]

theorem embBinExt320_inj_lt (nΔ : Nat) (hn : nΔ ≤ 320) (a b : Nat)
    (ha : a < 2 ^ nΔ) (hb : b < 2 ^ nΔ) (h : embBinExt320 a = embBinExt320 b) : a = b :=
  have hpow : 2 ^ nΔ ≤ 2 ^ 320 := Nat.pow_le_pow_right (by decide) hn
  embBinExt320_inj a b (Nat.lt_of_lt_of_le ha hpow) (Nat.lt_of_lt_of_le hb hpow) h

/-- The `c`-th `GF(2)` basis element `X^(c mod 64) Y^(c / 64)` of `BinExt320`. -/
def basis (c : Nat) : BinExt320 := fromBits fun k => decide (k = c)

/-- Finite sum in `BinExt320`. -/
def sumE : Nat → (Nat → BinExt320) → BinExt320
  | 0, _ => 0
  | n + 1, f => sumE n f + f n

/-- Finite XOR of booleans. -/
def xorB : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xorB n f ^^ f n

theorem sumE_add (n : Nat) (f g : Nat → BinExt320) :
    sumE n (fun i => f i + g i) = sumE n f + sumE n g := by
  induction n with
  | zero => simp [sumE]; grind
  | succ n ih => simp only [sumE, ih]; grind

theorem sumE_smul (n : Nat) (a : BinExt320) (f : Nat → BinExt320) :
    sumE n (fun i => a * f i) = a * sumE n f := by
  induction n with
  | zero => simp [sumE]; grind
  | succ n ih => simp only [sumE, ih]; grind

theorem sumE_congr {n : Nat} {f g : Nat → BinExt320} (h : ∀ i < n, f i = g i) :
    sumE n f = sumE n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumE, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumE_zero (n : Nat) (f : Nat → BinExt320) (h : ∀ i < n, f i = 0) : sumE n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumE, ih (fun i hi => h i (by omega)), h n (by omega)]; grind

theorem coord_sumE (n : Nat) (f : Nat → BinExt320) (c : Nat) :
    coord (sumE n f) c = xorB n (fun i => coord (f i) c) := by
  induction n with
  | zero => simp [sumE, xorB, coord_zero]
  | succ n ih => simp only [sumE, xorB, coord_add, ih]

theorem xorB_congr {n : Nat} {f g : Nat → Bool} (h : ∀ i < n, f i = g i) : xorB n f = xorB n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [xorB, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem xorB_false (n : Nat) (f : Nat → Bool) (h : ∀ i < n, f i = false) : xorB n f = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [xorB, ih (fun i hi => h i (by omega)), h n (by omega)]; rfl

theorem xorB_single (n k : Nat) (f : Nat → Bool) (hk : k < n)
    (h : ∀ i < n, i ≠ k → f i = false) : xorB n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [xorB]
    by_cases hn : k = n
    · subst hn; rw [xorB_false k f (fun i hi => h i (by omega) (by omega)), Bool.false_xor]
    · rw [ih (by omega) (fun i hi hne => h i (by omega) hne), h n (by omega) (fun e => hn e.symm),
        Bool.xor_false]

theorem coord_bit_mul (b : Bool) (x : BinExt320) (c : Nat) :
    coord ((bit b : BinExt320) * x) c = (b && coord x c) := by
  cases b
  · have hz : (bit false : BinExt320) * x = 0 := by simp [bit]; grind
    rw [hz, coord_zero]; rfl
  · have ho : (bit true : BinExt320) * x = x := by simp [bit]; grind
    rw [ho]; rfl

theorem sum_coord_basis (x : BinExt320) :
    sumE 320 (fun c => (bit (coord x c) : BinExt320) * basis c) = x := by
  apply ext_coord
  intro k hk
  rw [coord_sumE]
  have h1 : ∀ c < 320, coord ((bit (coord x c) : BinExt320) * basis c) k =
      (coord x c && decide (k = c)) := fun c _ => by
    rw [coord_bit_mul, basis, coord_fromBits _ k hk]
  rw [xorB_congr h1, xorB_single 320 k _ hk (fun c _ hne => by simp [Ne.symm hne])]
  simp

/-! ## `VoleHash` on bit columns and its `E`-linear extension to key vectors -/

/-- The `i`-th 320-bit block of `x0` in a bit vector `Q`. -/
def yBlock (Q : Nat → Bool) (i : Nat) : BinExt320 := fromBits fun k => Q (320 * i + k)

/-- The `j`-th 320-bit block of `x1` (after `blocks` blocks of `x0`) in a bit vector `Q`. -/
def x1Block (blocks : Nat) (Q : Nat → Bool) (j : Nat) : BinExt320 :=
  fromBits fun k => Q (320 * blocks + 320 * j + k)

/-- Inner product `Σ_i rowKey[i] * f (off + i)` in `BinExt320`. -/
def dotE : List BinExt320 → (Nat → BinExt320) → Nat → BinExt320
  | [], _, _ => 0
  | a :: as, f, off => a * f off + dotE as f (off + 1)

theorem dotE_zero (rk : List BinExt320) (off : Nat) : dotE rk (fun _ => 0) off = 0 := by
  induction rk generalizing off with
  | nil => rfl
  | cons a as ih => simp only [dotE, ih]; grind

theorem dotE_add (rk : List BinExt320) (f g : Nat → BinExt320) (off : Nat) :
    dotE rk (fun i => f i + g i) off = dotE rk f off + dotE rk g off := by
  induction rk generalizing off with
  | nil => simp [dotE]; grind
  | cons a as ih => simp only [dotE, ih]; grind

theorem dotE_congr (rk : List BinExt320) (f g : Nat → BinExt320) (off : Nat)
    (h : ∀ i, off ≤ i → i < off + rk.length → f i = g i) :
    dotE rk f off = dotE rk g off := by
  induction rk generalizing off with
  | nil => rfl
  | cons a as ih =>
    simp only [dotE]
    have h0 : f off = g off := h off (Nat.le_refl _) (by simp)
    have hrest : dotE as f (off + 1) = dotE as g (off + 1) :=
      ih (off + 1) fun i hlo hhi => h i (by omega) (by simp only [List.length_cons]; omega)
    rw [h0, hrest]

/-- Row `j` of Rust `vole::VoleHash::hash` on bit column `Q`:
`H(Q)_j = (Σ_{i < blocks} α[j][i] · y_i(Q)) + x1_j(Q)`. -/
def voleHashRow (blocks : Nat) (rowKey : List BinExt320) (Q : Nat → Bool) (j : Nat) : BinExt320 :=
  dotE rowKey (yBlock Q) 0 + x1Block blocks Q j

/-- `vole::VoleHash::hash` with key `α` (one row key per row `j < r`). -/
def voleHashBit (blocks : Nat) (α : List (List BinExt320)) (Q : Nat → Bool) (j : Nat) : BinExt320 :=
  voleHashRow blocks (α.getD j []) Q j

theorem voleHashRow_zero (blocks : Nat) (rk : List BinExt320) (j : Nat) :
    voleHashRow blocks rk (fun _ => false) j = 0 := by
  unfold voleHashRow yBlock x1Block
  have hy : (fun _ : Nat => fromBits (fun _ => false)) = fun _ => (0 : BinExt320) := by
    funext _; exact fromBits_zero
  rw [hy, dotE_zero, fromBits_zero]; grind

theorem voleHashRow_xor (blocks : Nat) (rk : List BinExt320) (Q Q' : Nat → Bool) (j : Nat) :
    voleHashRow blocks rk (fun t => Q t ^^ Q' t) j =
      voleHashRow blocks rk Q j + voleHashRow blocks rk Q' j := by
  unfold voleHashRow yBlock x1Block
  have hy : (fun i => fromBits fun k => Q (320 * i + k) ^^ Q' (320 * i + k)) =
      fun i => fromBits (fun k => Q (320 * i + k)) + fromBits (fun k => Q' (320 * i + k)) := by
    funext i; exact fromBits_xor _ _
  rw [hy, dotE_add, fromBits_xor]; grind

/-- Finite-support linearity of `voleHashBit`: on any bit column `Q` of length `L = 320 * (blocks + r)`,
row `j` is the XOR-sum of the images of basis vectors `e_t` weighted by `Q t`. -/
theorem voleHashRow_lin (blocks : Nat) (rk : List BinExt320) (j : Nat)
    (L : Nat) (hL : rk.length ≤ blocks ∧ 320 * (blocks + j + 1) ≤ L) (Q : Nat → Bool) :
    voleHashRow blocks rk Q j =
      sumE L (fun t => (bit (Q t) : BinExt320) * voleHashRow blocks rk (fun i => decide (i = t)) j) := by
  suffices h : ∀ n, voleHashRow blocks rk (fun i => decide (i < n) && Q i) j =
      sumE n (fun t => (bit (Q t) : BinExt320) * voleHashRow blocks rk (fun i => decide (i = t)) j) by
    have hEq : voleHashRow blocks rk Q j = voleHashRow blocks rk (fun i => decide (i < L) && Q i) j := by
      unfold voleHashRow
      have hdot : dotE rk (yBlock Q) 0 = dotE rk (yBlock (fun i => decide (i < L) && Q i)) 0 := by
        apply dotE_congr
        intro i _ hi
        apply ext_coord
        intro c hc
        simp only [yBlock]
        rw [coord_fromBits _ c hc, coord_fromBits _ c hc,
          decide_eq_true (show 320 * i + c < L by omega), Bool.true_and]
      have hx1 : x1Block blocks Q j = x1Block blocks (fun i => decide (i < L) && Q i) j := by
        apply ext_coord
        intro c hc
        simp only [x1Block]
        rw [coord_fromBits _ c hc, coord_fromBits _ c hc,
          decide_eq_true (show 320 * blocks + 320 * j + c < L by omega), Bool.true_and]
      rw [hdot, hx1]
    rw [hEq]
    exact h L
  intro n
  induction n with
  | zero =>
    have hf : (fun i : Nat => decide (i < 0) && Q i) = fun _ => false := by
      funext i; rw [decide_eq_false (Nat.not_lt_zero i), Bool.false_and]
    rw [hf]
    exact voleHashRow_zero blocks rk j
  | succ n ih =>
    have hsplit : (fun i => decide (i < n + 1) && Q i) =
        fun i => (decide (i < n) && Q i) ^^ (if Q n then decide (i = n) else false) := by
      funext i
      by_cases h1 : i < n
      · have h2 : i < n + 1 := by omega
        have hne : i ≠ n := by omega
        cases Q n <;> simp [h1, h2, hne]
      · by_cases h2 : i = n
        · subst h2; cases Q i <;> simp
        · have h3 : ¬ i < n + 1 := by omega
          cases Q n <;> simp [h1, h2, h3]
    rw [hsplit, voleHashRow_xor, ih, sumE]
    have hterm : voleHashRow blocks rk (fun i => if Q n then decide (i = n) else false) j =
        (bit (Q n) : BinExt320) * voleHashRow blocks rk (fun i => decide (i = n)) j := by
      cases hQn : Q n
      · simp only [Bool.false_eq_true, ↓reduceIte, bit]
        rw [voleHashRow_zero, Lean.Grind.Semiring.zero_mul]
      · simp only [↓reduceIte, bit, Lean.Grind.Semiring.one_mul]
    rw [hterm]

/-- Binary matrix entry `(j, k, t)` of `VoleHash`: bit `k` of row `j` on unit vector `e_t`. -/
def voleHashEntry (blocks : Nat) (α : List (List BinExt320)) (j k t : Nat) : Bool :=
  coord (voleHashBit blocks α (fun i => decide (i = t)) j) k

/-- **Key-vector extension of `VoleHash`** (`H q = Σ_c VoleHash(Q_c) ⊗ basis(c)`):
maps `q : Nat → BinExt320` to `Nat → BinExt320`, putting the `(j, k)`-th tensor coordinate
(`j < r`, `k < 320`) at index `320 * j + k`. -/
def voleHashExt (blocks r : Nat) (α : List (List BinExt320)) (q : Nat → BinExt320) : Nat → BinExt320 :=
  fun idx =>
    if idx < 320 * r then
      sumE (320 * (blocks + r)) fun t =>
        (bit (voleHashEntry blocks α (idx / 320) (idx % 320) t) : BinExt320) * q t
    else 0

/-- `E`-additivity (`hadd` of `VoleQsRbr.kos_line`). -/
theorem voleHashExt_add (blocks r : Nat) (α : List (List BinExt320)) (x y : Nat → BinExt320) :
    voleHashExt blocks r α (fun i => x i + y i) =
      fun i => voleHashExt blocks r α x i + voleHashExt blocks r α y i := by
  funext idx
  unfold voleHashExt
  split
  · rw [← sumE_add]
    apply sumE_congr
    intro t _; grind
  · grind

/-- `E`-homogeneity (`hsmul` of `VoleQsRbr.kos_line`). -/
theorem voleHashExt_smul (blocks r : Nat) (α : List (List BinExt320)) (a : BinExt320)
    (x : Nat → BinExt320) :
    voleHashExt blocks r α (fun i => a * x i) =
      fun i => a * voleHashExt blocks r α x i := by
  funext idx
  unfold voleHashExt
  split
  · rw [← sumE_smul]
    apply sumE_congr
    intro t _; grind
  · grind

/-- **Exact tensor identity (`H q = Σ_c VoleHash(Q_c) ⊗ basis(c)`):**
for every row `j < r`, bit `k < 320`, and basis coordinate `c < 320`, the `c`-th basis coordinate
of `(voleHashExt blocks r α q) (320 * j + k)` equals bit `k` of `voleHashBit blocks α Q_c j`,
where `Q_c t = coord (q t) c` is the `c`-th bit column of `q`. -/
theorem voleHashExt_coord (blocks r : Nat) (α : List (List BinExt320))
    (hα : ∀ j < r, (α.getD j []).length ≤ blocks) (q : Nat → BinExt320)
    (j : Nat) (hj : j < r) (k : Nat) (hk : k < 320) (c : Nat) :
    coord (voleHashExt blocks r α q (320 * j + k)) c =
      coord (voleHashBit blocks α (fun t => coord (q t) c) j) k := by
  have hidx : 320 * j + k < 320 * r := by omega
  have hdiv : (320 * j + k) / 320 = j := by omega
  have hmod : (320 * j + k) % 320 = k := by omega
  unfold voleHashExt
  rw [ite_eq_left hidx, hdiv, hmod, coord_sumE]
  unfold voleHashBit
  rw [voleHashRow_lin blocks (α.getD j []) j (320 * (blocks + r)) ⟨hα j hj, by omega⟩
    (fun t => coord (q t) c), coord_sumE]
  apply xorB_congr
  intro t _
  rw [coord_bit_mul, coord_bit_mul]
  unfold voleHashEntry voleHashBit
  exact Bool.and_comm _ _

/-- Equivalent tensor-sum presentation `H q (320 j + k) = Σ_{c < 320} coord(VoleHash(Q_c)_j, k) · basis(c)`. -/
theorem voleHashExt_tensor_eq (blocks r : Nat) (α : List (List BinExt320))
    (hα : ∀ j < r, (α.getD j []).length ≤ blocks) (q : Nat → BinExt320)
    (j : Nat) (hj : j < r) (k : Nat) (hk : k < 320) :
    voleHashExt blocks r α q (320 * j + k) =
      sumE 320 fun c =>
        (bit (coord (voleHashBit blocks α (fun t => coord (q t) c) j) k) : BinExt320) * basis c := by
  rw [← sum_coord_basis (voleHashExt blocks r α q (320 * j + k))]
  apply sumE_congr
  intro c _
  rw [voleHashExt_coord blocks r α hα q j hj k hk c]

/-- `voleHashExt` maps `q` to `0` iff `VoleHash` maps every bit column `Q_c` (`c < 320`) to `0`
on every row `j < r`. -/
theorem voleHashExt_eq_zero_iff (blocks r : Nat) (α : List (List BinExt320))
    (hα : ∀ j < r, (α.getD j []).length ≤ blocks) (q : Nat → BinExt320) :
    voleHashExt blocks r α q = (fun _ => 0) ↔
      ∀ c < 320, ∀ j < r, voleHashBit blocks α (fun t => coord (q t) c) j = 0 := by
  constructor
  · intro hz c _ j hj
    apply ext_coord
    intro k hk
    rw [coord_zero, ← voleHashExt_coord blocks r α hα q j hj k hk c, congrFun hz (320 * j + k),
      coord_zero]
  · intro hall
    funext idx
    by_cases hidx : idx < 320 * r
    · apply ext_coord
      intro c _
      have hj : idx / 320 < r := by omega
      have hk : idx % 320 < 320 := Nat.mod_lt _ (by decide)
      have hre : 320 * (idx / 320) + idx % 320 = idx := by omega
      rw [← hre, voleHashExt_coord blocks r α hα q _ hj _ hk c,
        hall c (by omega) _ hj, coord_zero, coord_zero]
    · simp [voleHashExt, hidx]

/-! ## Universality of `voleHashExt` (`2^-(320 r)`) -/

/-- All length-`n` lists with entries in `univ`. -/
def kprod {α : Type} (univ : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => univ.flatMap fun x => (kprod univ n).map (x :: ·)

/-- All `r × blocks` `VoleHash` keys over `BinExt320`: `|keys| = (2^320)^(blocks * r)`. Never
evaluated (`noncomputable`: built from `BinExt320.elems`). -/
noncomputable def voleHashKeys (blocks r : Nat) : List (List (List BinExt320)) :=
  kprod (kprod BinExt320.elems blocks) r

private theorem length_flatMap_const {α β : Type} (f : α → List β) (k : Nat)
    (hf : ∀ a, (f a).length = k) : ∀ l : List α, (l.flatMap f).length = l.length * k
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, hf a, length_flatMap_const f k hf l,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem length_kprod {α : Type} (univ : List α) : ∀ n, (kprod univ n).length = univ.length ^ n
  | 0 => rfl
  | n + 1 => by
    rw [kprod, length_flatMap_const _ (kprod univ n).length (fun _ => List.length_map ..),
      length_kprod univ n, Nat.pow_succ, Nat.mul_comm]

theorem mem_kprod_length {α : Type} (univ : List α) :
    ∀ (n : Nat) (l : List α), l ∈ kprod univ n → l.length = n
  | 0, _, h => by simp [kprod] at h; subst h; rfl
  | n + 1, l, h => by
    simp only [kprod, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, _, t, ht, rfl⟩ := h
    simp [mem_kprod_length univ n t ht]

private theorem filter_flatMap_length {α β : Type} (f : α → List β) (P : β → Bool) :
    ∀ l : List α, ((l.flatMap f).filter P).length = (l.map fun a => ((f a).filter P).length).sum
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.filter_append, List.length_append, filter_flatMap_length f P l]; rfl

private theorem filter_map_length {α β : Type} (f : α → β) (P : β → Bool) :
    ∀ l : List α, ((l.map f).filter P).length = (l.filter fun a => P (f a)).length
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.filter_cons]
    cases P (f a) <;> simp [filter_map_length f P l]

private theorem sum_map_le_mul {α : Type} (f : α → Nat) (c : Nat) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ c) → (l.map f).sum ≤ l.length * c
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := h a List.mem_cons_self
    have hl := sum_map_le_mul f c l fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

private theorem sum_swap {α β : Type} (Q : α → β → Bool) :
    ∀ (A : List α) (B : List β),
      (A.map fun a => (B.filter fun b => Q a b).length).sum =
        (B.map fun b => (A.filter fun a => Q a b).length).sum
  | [], B => by
    induction B with
    | nil => rfl
    | cons b B ih =>
      simp only [List.map_nil, List.sum_nil, List.map_cons, List.filter_nil, List.length_nil,
        List.sum_cons, Nat.zero_add] at ih ⊢
      exact ih
  | a :: A, B => by
    simp only [List.map_cons, List.sum_cons, sum_swap Q A B]
    induction B with
    | nil => simp
    | cons b B ih =>
      rw [List.filter_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.filter_cons]
      cases Q a b <;> simp <;> omega

private theorem filter_le_one {α : Type} (l : List α) (hnd : l.Nodup) (P : α → Bool)
    (h2 : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → P x = true → P y = true → False) :
    (l.filter P).length ≤ 1 := by
  generalize hl : l.filter P = m
  have hnd' : m.Nodup := hl ▸ hnd.filter _
  have hmem : ∀ x ∈ m, x ∈ l ∧ P x = true := by
    intro x hx; rw [← hl] at hx; exact List.mem_filter.mp hx
  match m, hnd', hmem with
  | [], _, _ => simp
  | [_], _, _ => simp
  | x :: y :: _, hnd', hmem =>
    exfalso
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
    have hx := hmem x (by simp); have hy := hmem y (by simp)
    exact h2 x hx.1 y hy.1 hnd'.1.1 hx.2 hy.2

private theorem filter_false_nil {α : Type} : ∀ l : List α, l.filter (fun _ => false) = []
  | [] => rfl
  | _ :: l => by simp [filter_false_nil l]

private theorem prod_filter_and {α β : Type} (A : List α) (B : List β) (P : α → Bool) (Q : β → Bool) :
    ((A.flatMap fun a => B.map fun b => (a, b)).filter fun p => P p.1 && Q p.2).length =
      (A.filter P).length * (B.filter Q).length := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, filter_map_length, ih, List.filter_cons]
    cases hp : P a
    · simp only [hp, Bool.false_and, Bool.false_eq_true, ↓reduceIte, filter_false_nil, List.length_nil, Nat.zero_add]
    · simp only [hp, Bool.true_and, ↓reduceIte, List.length_cons, Nat.succ_mul]
      exact Nat.add_comm _ _

private def consAnd {α : Type} (P : α → Bool) (Q : List α → Bool) : List α → Bool
  | a :: rest => P a && Q rest
  | [] => false

private theorem kprod_succ_filter_and {α : Type} (U : List α) (r : Nat) (P : α → Bool) (Q : List α → Bool) :
    ((kprod U (r + 1)).filter (consAnd P Q)).length =
      (U.filter P).length * ((kprod U r).filter Q).length := by
  have h1 := prod_filter_and U (kprod U r) P Q
  rw [← h1, kprod, filter_flatMap_length, filter_flatMap_length]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [filter_map_length, filter_map_length]
  rfl

/-- Single-row linear equation count over `BinExt320^blocks`: if `f (off + i₀) ≠ 0` for some
`i₀ < blocks`, then at most `(2^320)^(blocks - 1)` row keys satisfy `dotE rk f off = target`. -/
theorem dotE_eq_count (f : Nat → BinExt320) :
    ∀ (blocks off i₀ : Nat) (target : BinExt320),
      i₀ < blocks → f (off + i₀) ≠ 0 →
      ((kprod BinExt320.elems blocks).filter fun rk => decide (dotE rk f off = target)).length ≤
        BinExt320.elems.length ^ (blocks - 1)
  | 0, _, _, _, hi0, _ => by omega
  | blocks + 1, off, i₀, target, hi0, hne => by
    rw [kprod, filter_flatMap_length]
    have hmap : (BinExt320.elems.map fun a =>
          (((kprod BinExt320.elems blocks).map (a :: ·)).filter fun rk =>
            decide (dotE rk f off = target)).length) =
        BinExt320.elems.map fun a =>
          ((kprod BinExt320.elems blocks).filter fun tail =>
            decide (a * f off + dotE tail f (off + 1) = target)).length := by
      apply List.map_congr_left
      intro a _
      exact filter_map_length (a :: ·) _ (kprod BinExt320.elems blocks)
    rw [hmap, Nat.add_sub_cancel]
    match i₀ with
    | 0 =>
      rw [sum_swap (fun a tail => decide (a * f off + dotE tail f (off + 1) = target))]
      have h0 : f off ≠ 0 := by simpa only [Nat.add_zero] using hne
      have hbound : ∀ tail ∈ kprod BinExt320.elems blocks,
          (BinExt320.elems.filter fun a => decide (a * f off + dotE tail f (off + 1) = target)).length ≤ 1 := by
        intro tail _
        apply filter_le_one BinExt320.elems BinExt320.nodup_elems
        intro a _ a' _ haa' ha ha'
        simp only [decide_eq_true_eq] at ha ha'
        have hd : (a + a') * f off = 0 := by grind
        have hsum : a + a' ≠ 0 := fun e => haa' (by grind)
        exact absurd (by
          have := congrArg (fun z => z * (f off)⁻¹) hd
          grind : a + a' = 0) hsum
      have hle := sum_map_le_mul _ 1 (kprod BinExt320.elems blocks) hbound
      rw [length_kprod, Nat.mul_one] at hle
      exact hle
    | i₀ + 1 =>
      have hb1 : 1 ≤ blocks := by omega
      have hbound : ∀ a ∈ BinExt320.elems,
          ((kprod BinExt320.elems blocks).filter fun tail =>
            decide (a * f off + dotE tail f (off + 1) = target)).length ≤
            BinExt320.elems.length ^ (blocks - 1) := by
        intro a _
        have hpred : (fun tail : List BinExt320 =>
              decide (a * f off + dotE tail f (off + 1) = target)) =
            (fun tail : List BinExt320 =>
              decide (dotE tail f (off + 1) = target + a * f off)) := by
          funext tail
          have hiff : (a * f off + dotE tail f (off + 1) = target) ↔
              (dotE tail f (off + 1) = target + a * f off) := by constructor <;> intro h <;> grind
          by_cases h : dotE tail f (off + 1) = target + a * f off
          · rw [decide_eq_true (hiff.mpr h), decide_eq_true h]
          · rw [decide_eq_false (fun e => h (hiff.mp e)), decide_eq_false h]
        rw [hpred]
        exact dotE_eq_count f blocks (off + 1) i₀ (target + a * f off) (by omega)
          (by simpa [show off + 1 + i₀ = off + (i₀ + 1) by omega] using hne)
      have hle := sum_map_le_mul _ (BinExt320.elems.length ^ (blocks - 1)) BinExt320.elems hbound
      have hpow : BinExt320.elems.length * BinExt320.elems.length ^ (blocks - 1) =
          BinExt320.elems.length ^ blocks := by
        rw [← Nat.pow_succ', show (blocks - 1).succ = blocks by omega]
      rw [hpow] at hle
      exact hle

/-- Across `r` independent rows of `voleHashKeys`, if some `x0` block `yBlock Q i₀` (`i₀ < blocks`)
is nonzero, at most `((2^320)^(blocks - 1))^r` keys make all `r` rows of `voleHashBit` vanish. -/
theorem voleHashBit_x0_count (blocks : Nat) (Q : Nat → Bool) (i₀ : Nat) (hi₀ : i₀ < blocks)
    (hne : yBlock Q i₀ ≠ 0) :
    ∀ (r offJ : Nat),
      ((kprod (kprod BinExt320.elems blocks) r).filter fun α =>
        decide (∀ j < r, voleHashRow blocks (α.getD j []) Q (offJ + j) = 0)).length ≤
        (BinExt320.elems.length ^ (blocks - 1)) ^ r
  | 0, _ => by simp [kprod]
  | r + 1, offJ => by
    have hcongr : (kprod (kprod BinExt320.elems blocks) (r + 1)).filter
          (fun α => decide (∀ j < r + 1, voleHashRow blocks (α.getD j []) Q (offJ + j) = 0)) =
        (kprod (kprod BinExt320.elems blocks) (r + 1)).filter
          (consAnd (fun rk => decide (voleHashRow blocks rk Q offJ = 0))
            (fun rest => decide (∀ j < r, voleHashRow blocks (rest.getD j []) Q (offJ + 1 + j) = 0))) := by
      apply List.filter_congr
      intro α hα
      cases α with
      | nil => have := mem_kprod_length (kprod BinExt320.elems blocks) (r + 1) [] hα; simp at this
      | cons rk rest =>
        simp only [consAnd]
        have hiff : (∀ j < r + 1, voleHashRow blocks ((rk :: rest).getD j []) Q (offJ + j) = 0) ↔
            (voleHashRow blocks rk Q offJ = 0 ∧
              ∀ j < r, voleHashRow blocks (rest.getD j []) Q (offJ + 1 + j) = 0) := by
          constructor
          · intro h
            refine ⟨by simpa using h 0 (by omega), fun j hj => ?_⟩
            have := h (j + 1) (by omega)
            simpa [show offJ + (j + 1) = offJ + 1 + j by omega] using this
          · rintro ⟨h0, hrest⟩ j hj
            cases j with
            | zero => simpa using h0
            | succ j =>
              have := hrest j (by omega)
              simpa [show offJ + (j + 1) = offJ + 1 + j by omega] using this
        by_cases hL : ∀ j < r + 1, voleHashRow blocks ((rk :: rest).getD j []) Q (offJ + j) = 0
        · obtain ⟨h0, h1⟩ := hiff.mp hL
          rw [decide_eq_true hL, decide_eq_true h0, decide_eq_true h1]; rfl
        · have hnot : ¬ (voleHashRow blocks rk Q offJ = 0 ∧
              ∀ j < r, voleHashRow blocks (rest.getD j []) Q (offJ + 1 + j) = 0) :=
            fun h => hL (hiff.mpr h)
          rw [decide_eq_false hL]
          by_cases h0 : voleHashRow blocks rk Q offJ = 0
          · have h1 : ¬ ∀ j < r, voleHashRow blocks (rest.getD j []) Q (offJ + 1 + j) = 0 :=
              fun h => hnot ⟨h0, h⟩
            rw [decide_eq_true h0, decide_eq_false h1]; rfl
          · rw [decide_eq_false h0]; rfl
    rw [hcongr, kprod_succ_filter_and]
    have hrow : ((kprod BinExt320.elems blocks).filter fun rk =>
          decide (voleHashRow blocks rk Q offJ = 0)).length ≤ BinExt320.elems.length ^ (blocks - 1) := by
      have hp : (fun rk => decide (voleHashRow blocks rk Q offJ = 0)) =
          fun rk => decide (dotE rk (yBlock Q) 0 = x1Block blocks Q offJ) := by
        funext rk
        have hiff : (voleHashRow blocks rk Q offJ = 0) ↔ (dotE rk (yBlock Q) 0 = x1Block blocks Q offJ) := by
          unfold voleHashRow; constructor <;> intro h <;> grind
        by_cases h : dotE rk (yBlock Q) 0 = x1Block blocks Q offJ
        · rw [decide_eq_true (hiff.mpr h), decide_eq_true h]
        · rw [decide_eq_false (fun e => h (hiff.mp e)), decide_eq_false h]
      rw [hp]
      exact dotE_eq_count (yBlock Q) blocks 0 i₀ (x1Block blocks Q offJ) hi₀ (by simpa using hne)
    have ih := voleHashBit_x0_count blocks Q i₀ hi₀ hne r (offJ + 1)
    have hmul := Nat.mul_le_mul hrow ih
    exact Nat.le_trans hmul (Nat.le_of_eq (by rw [Nat.pow_succ, Nat.mul_comm]))

private theorem filter_length_mono {α : Type} (l : List α) (P Q : α → Bool)
    (h : ∀ a ∈ l, P a = true → Q a = true) : (l.filter P).length ≤ (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [List.filter_cons]
    cases hp : P a <;> cases hq : Q a <;> simp
    · omega
    · exact Nat.le_succ_of_le ih'
    · exact absurd (h a (by simp) hp) (by simp [hq])
    · exact ih'

/-- Keys in `voleHashKeys blocks r` have row lengths equal to `blocks`. -/
theorem mem_voleHashKeys_row_len (blocks r : Nat) (α : List (List BinExt320))
    (hα : α ∈ voleHashKeys blocks r) (j : Nat) (hj : j < r) :
    (α.getD j []).length = blocks := by
  induction r generalizing α j with
  | zero => omega
  | succ r ih =>
    simp only [voleHashKeys, kprod, List.mem_flatMap, List.mem_map] at hα
    obtain ⟨rk, hrk, rest, hrest, rfl⟩ := hα
    cases j with
    | zero => exact mem_kprod_length BinExt320.elems blocks rk hrk
    | succ j => exact ih rest hrest j (by omega)

open Classical in
/-- **`2^-(320 r)` universality of `voleHashExt`** (discharges `huniv` in `VoleQsRbr.kos_round`):
for any nonzero `q : Nat → BinExt320` supported below `L = 320 * (blocks + r)`, at most
`|keys| / 2^(320 r)` keys in `voleHashKeys blocks r` send `q` to `0`. -/
theorem voleHashExt_univ (blocks r : Nat) (q : Nat → BinExt320)
    (hsupp : ∀ i, 320 * (blocks + r) ≤ i → q i = 0) (hne : q ≠ fun _ => 0) :
    ((voleHashKeys blocks r).filter fun α => decide (voleHashExt blocks r α q = fun _ => 0)).length *
        2 ^ (320 * r) ≤ (voleHashKeys blocks r).length := by
  -- Find a coordinate `t₀ < L` where `q t₀ ≠ 0`, and a basis index `c₀ < 320` with `coord (q t₀) c₀ = true`.
  have hexT : ∃ t₀ < 320 * (blocks + r), q t₀ ≠ 0 := by
    apply Classical.byContradiction
    intro hno
    apply hne
    funext t
    by_cases ht : t < 320 * (blocks + r)
    · exact Classical.byContradiction fun h => hno ⟨t, ht, h⟩
    · exact hsupp t (by omega)
  obtain ⟨t₀, ht₀, hqt₀⟩ := hexT
  have hexC : ∃ c₀ < 320, coord (q t₀) c₀ = true := by
    apply Classical.byContradiction
    intro hno
    apply hqt₀
    apply ext_coord
    intro c hc
    rw [coord_zero]
    cases h : coord (q t₀) c
    · rfl
    · exact absurd ⟨c, hc, h⟩ hno
  obtain ⟨c₀, hc₀, hQc₀⟩ := hexC
  let Q : Nat → Bool := fun t => coord (q t) c₀
  by_cases hx0 : ∃ i₀ < blocks, yBlock Q i₀ ≠ 0
  · obtain ⟨i₀, hi₀, hyi₀⟩ := hx0
    have hsub : ((voleHashKeys blocks r).filter fun α =>
          decide (voleHashExt blocks r α q = fun _ => 0)).length ≤
        ((voleHashKeys blocks r).filter fun α =>
          decide (∀ j < r, voleHashRow blocks (α.getD j []) Q (0 + j) = 0)).length := by
      apply filter_length_mono
      intro α hα hacc
      simp only [decide_eq_true_eq] at hacc ⊢
      have hlen : ∀ j < r, (α.getD j []).length ≤ blocks := fun j hj =>
        Nat.le_of_eq (mem_voleHashKeys_row_len blocks r α hα j hj)
      have hall := (voleHashExt_eq_zero_iff blocks r α hlen q).mp hacc c₀ hc₀
      intro j hj
      simpa [Nat.zero_add, voleHashBit] using hall j hj
    have hcnt := Nat.le_trans hsub (voleHashBit_x0_count blocks Q i₀ hi₀ hyi₀ r 0)
    have hlenK : (voleHashKeys blocks r).length = (BinExt320.elems.length ^ blocks) ^ r := by
      simp [voleHashKeys, length_kprod]
    rw [hlenK]
    have hmul := Nat.mul_le_mul_right (2 ^ (320 * r)) hcnt
    have hpow2 : 2 ^ (320 * r) = BinExt320.elems.length ^ r := by
      rw [BinExt320.length_elems, ← Nat.pow_mul]
    rw [hpow2] at hmul ⊢
    have hpos : 0 < blocks := Nat.lt_of_le_of_lt (Nat.zero_le i₀) hi₀
    have hsucc : (blocks - 1).succ = blocks := Nat.succ_pred_eq_of_pos hpos
    have hrhs : (BinExt320.elems.length ^ (blocks - 1)) ^ r * BinExt320.elems.length ^ r =
        (BinExt320.elems.length ^ blocks) ^ r := by
      rw [← Nat.mul_pow, ← Nat.pow_succ, hsucc]
    exact Nat.le_trans hmul (Nat.le_of_eq hrhs)
  · -- `x0` is identically zero on column `c₀`, so `t₀` lies in `x1`, making `VoleHash(Q) ≠ 0` for every key!
    have hge : 320 * blocks ≤ t₀ := by
      apply Classical.byContradiction
      intro hlt
      have hi₀ : t₀ / 320 < blocks := by omega
      have hnz : yBlock Q (t₀ / 320) ≠ 0 := by
        intro hz
        have hc := congrArg (fun x => coord x (t₀ % 320)) hz
        rw [yBlock, coord_fromBits _ _ (Nat.mod_lt _ (by decide)), coord_zero,
          show 320 * (t₀ / 320) + t₀ % 320 = t₀ by omega] at hc
        exact absurd hc (by simp [Q, hQc₀])
      exact hx0 ⟨t₀ / 320, hi₀, hnz⟩
    let j₀ := (t₀ - 320 * blocks) / 320
    have hj₀ : j₀ < r := by omega
    have hx1nz : x1Block blocks Q j₀ ≠ 0 := by
      intro hz
      have hc := congrArg (fun x => coord x ((t₀ - 320 * blocks) % 320)) hz
      rw [x1Block, coord_fromBits _ _ (Nat.mod_lt _ (by decide)), coord_zero,
        show 320 * blocks + 320 * j₀ + (t₀ - 320 * blocks) % 320 = t₀ by omega] at hc
      exact absurd hc (by simp [Q, hQc₀])
    have hnil : ((voleHashKeys blocks r).filter fun α =>
          decide (voleHashExt blocks r α q = fun _ => 0)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro α hα hacc
      simp only [decide_eq_true_eq] at hacc
      have hlen : ∀ j < r, (α.getD j []).length ≤ blocks := fun j hj =>
        Nat.le_of_eq (mem_voleHashKeys_row_len blocks r α hα j hj)
      have hj0 := (voleHashExt_eq_zero_iff blocks r α hlen q).mp hacc c₀ hc₀ j₀ hj₀
      have hdot0 : dotE (α.getD j₀ []) (yBlock Q) 0 = 0 := by
        suffices hd : ∀ (ls : List BinExt320) (off : Nat), off + ls.length ≤ blocks →
            dotE ls (yBlock Q) off = 0 by exact hd _ 0 (by simpa using hlen j₀ hj₀)
        intro ls
        induction ls with
        | nil => intro _ _; rfl
        | cons a as ih =>
          intro off hoff
          simp only [dotE, List.length_cons] at hoff ⊢
          have hy0 : yBlock Q off = 0 := Classical.byContradiction fun h => hx0 ⟨off, by omega, h⟩
          rw [hy0, ih (off + 1) (by omega)]; grind
      unfold voleHashBit voleHashRow at hj0
      rw [hdot0] at hj0
      exact hx1nz (by grind)
    rw [hnil]
    simp

end PanZk.Zkvm.BinExtVole
