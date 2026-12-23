-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningMeaning

/-!
# The given bits of a drawn word are its bits

`TransparentOpeningBits.BitsOk` says of a value of the drawn stream that its given bits are bits, that the values for the positions from
`B` on are of the subfield of eight elements, and that the value is the sum of its parts. Over `GF(2^192) = GF(2^64)[Z]/(Z^3 + Z + 1)`
that fixes every given bit: `allBitsOk_bits`, for the drawn values of `TransparentOpeningPlan.rest`, says that the value given for bit
`p` of drawn word `i` is that word's bit, and that the grinding word's bits below the grinding count are zero.

* a value with `b^2 + b = 0` is `0` or `1` (`bool_of`);
* a value with `e^8 = e` is `a + b Z + c Z^2` for bits `a, b, c` (`gf8_of`): with `T(x) = x + x^2 + x^4`, `T(x)^2 = T(x)` where `x^8 = x`, and
  `e = T(e) + Z T(Z^2 e) + Z^2 T(Z e)` for every `e`, since `Z^3 = Z + 1`;
* a chain `b_0 + X (b_1 + X (..))` of such values is the value whose limbs are the numbers of their bits (`chain_bits`);
* the sum the steps compare with the drawn value is then the three words `2^s ν_l + 2^B A_l`, `ν_l` the number of the given bits of word
  `l` from position `s` and `A_l` that of its bits from `B` on; two values of three words below `2^64` are equal only word by word.
-/

namespace PanZk.Zkvm.TransparentOpeningBitsTrue

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentOpeningBits PanZk.Zkvm.TransparentOpeningFoldSteps
open PanZk.Zkvm.TransparentOpeningQueries PanZk.Zkvm.TransparentOpeningWeight PanZk.Zkvm.TransparentOpeningPlan
open PanZk.Zkvm.TransparentOpeningPoints (BaseEmb ofLimb0_mul_left192)
open Dsig.BinField Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Spine (bitsNat bitsNat_lt)

set_option autoImplicit false

local notation "E" => K192

local instance : Add K192 := ChallengeField.instAddE bin192
local instance : Mul K192 := ChallengeField.instMulE bin192
local instance : Neg K192 := ChallengeField.instNegE bin192
local instance : Sub K192 := ChallengeField.instSubE bin192
local instance : NatCast K192 := ChallengeField.instNatCastE bin192
local instance (n : Nat) : OfNat K192 n := ChallengeField.instOfNatE bin192 n
local instance : HPow K192 Nat K192 := ChallengeField.instNPowE bin192
local instance : Lean.Grind.Field K192 := ChallengeField.instGrindFieldE bin192
local instance : Lean.Grind.IsCharP K192 2 := ChallengeField.instIsCharPE bin192

/-- The value of three words. -/
def w3 (a b c : Nat) : E := bin192.ofLimbs [a, b, c]

theorem w3_val (a b c : Nat) : (w3 a b c).1 = [GF2_64.ofNat a, GF2_64.ofNat b, GF2_64.ofNat c] := rfl

/-- `0` or `1`. -/
def bitE (b : Bool) : E := if b then 1 else 0

theorem bitE_w3 (b : Bool) : bitE b = w3 (if b then 1 else 0) 0 0 := by cases b <;> decide +kernel

/-! ## Words of `GF(2^64)` -/

theorem ofNat_val {n : Nat} (h : n < 2 ^ 64) : (GF2_64.ofNat n).val = n := Nat.mod_eq_of_lt h

theorem mulX_of_lt {r : Nat} (h : r < 2 ^ 63) : GF64.mulX r = 2 * r := by
  unfold GF64.mulX GF64.shl64
  have h63 : r.testBit 63 = false := Nat.testBit_lt_two_pow h
  rw [h63, ite_eq_right (by decide), Nat.xor_zero, Nat.shiftLeft_eq, Nat.pow_one]
  have hl : r * 2 < 2 ^ 64 := by omega
  rw [show GF64.mask64 = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hl]
  omega

theorem mulXIter_of_lt : ∀ (s r : Nat), r * 2 ^ s < 2 ^ 64 → GF64.mulXIter s r = r * 2 ^ s
  | 0, r, _ => by rw [Nat.pow_zero, Nat.mul_one]; rfl
  | s + 1, r, h => by
    rw [Nat.pow_succ, ← Nat.mul_assoc] at h
    have h1 : r * 2 ^ s < 2 ^ 64 := by omega
    have h2 : r * 2 ^ s < 2 ^ 63 := by omega
    rw [GF64.mulXIter_succ', mulXIter_of_lt s r h1, mulX_of_lt h2, Nat.pow_succ, Nat.mul_comm 2, Nat.mul_assoc]

/-- A word times `2^s` that does not overflow. -/
theorem mul_two_pow {s n : Nat} (hs : s < 64) (h : n * 2 ^ s < 2 ^ 64) :
    CommRingOps.mul (GF2_64.ofNat (2 ^ s)) (GF2_64.ofNat n) = GF2_64.ofNat (n * 2 ^ s) := by
  have hn : n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right n (Nat.two_pow_pos s)) h
  have hp : 2 ^ s < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hs
  apply GF2_64.ext
  rw [GF2_64.mul_val, ofNat_val hp, ofNat_val hn, ofNat_val h, GF64.rmul_eq_gmul hp hn, GF64.gmul_two_pow hs,
    mulXIter_of_lt s n h]

theorem xor_two_pow_mul (a b k : Nat) (hb : b < 2 ^ k) : (2 ^ k * a) ^^^ b = 2 ^ k * a + b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hb]
  have h0 : (2 ^ k * a).testBit j = if j < k then false else a.testBit (j - k) := by
    have := Nat.testBit_two_pow_mul_add a (Nat.two_pow_pos k) j
    simpa using this
  rw [h0]
  split
  · simp
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp

/-! ## Values of three words -/

theorem add_w3 {a b c a' b' c' : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) (ha' : a' < 2 ^ 64) (hb' : b' < 2 ^ 64)
    (hc' : c' < 2 ^ 64) : w3 a b c + w3 a' b' c' = w3 (a ^^^ a') (b ^^^ b') (c ^^^ c') := by
  apply K.ext
  show padd (w3 a b c).1 (w3 a' b' c').1 = (w3 _ _ _).1
  rw [w3_val, w3_val, w3_val]
  simp only [padd]
  congr 1
  · exact GF2_64.ext (by rw [GF2_64.add_val, ofNat_val ha, ofNat_val ha', ofNat_val (Nat.xor_lt_two_pow ha ha')])
  congr 1
  · exact GF2_64.ext (by rw [GF2_64.add_val, ofNat_val hb, ofNat_val hb', ofNat_val (Nat.xor_lt_two_pow hb hb')])
  congr 1
  · exact GF2_64.ext (by rw [GF2_64.add_val, ofNat_val hc, ofNat_val hc', ofNat_val (Nat.xor_lt_two_pow hc hc')])

/-- A value of three words times `2^s`, none overflowing. -/
theorem pow_mul_w3 {s a b c : Nat} (hs : s < 64) (ha : a * 2 ^ s < 2 ^ 64) (hb : b * 2 ^ s < 2 ^ 64) (hc : c * 2 ^ s < 2 ^ 64) :
    bin192.base (2 ^ s) * w3 a b c = w3 (a * 2 ^ s) (b * 2 ^ s) (c * 2 ^ s) := by
  apply K.ext
  show (CommRingOps.mul (ofLimb0 (GF2_64.ofNat (2 ^ s))) (w3 a b c) : K192).1 = _
  rw [ofLimb0_mul_left192, w3_val, w3_val]
  simp only [List.map_cons, List.map_nil]
  rw [mul_two_pow hs ha, mul_two_pow hs hb, mul_two_pow hs hc]

theorem w3_inj {a b c a' b' c' : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) (ha' : a' < 2 ^ 64) (hb' : b' < 2 ^ 64)
    (hc' : c' < 2 ^ 64) (h : w3 a b c = w3 a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  have h1 := congrArg Subtype.val h
  rw [w3_val, w3_val] at h1
  simp only [List.cons.injEq, and_true] at h1
  obtain ⟨e1, e2, e3⟩ := h1
  have f1 := congrArg GF2_64.val e1
  have f2 := congrArg GF2_64.val e2
  have f3 := congrArg GF2_64.val e3
  rw [ofNat_val ha, ofNat_val ha'] at f1
  rw [ofNat_val hb, ofNat_val hb'] at f2
  rw [ofNat_val hc, ofNat_val hc'] at f3
  exact ⟨f1, f2, f3⟩

#assert_std_axioms mul_two_pow add_w3 pow_mul_w3 w3_inj bitE_w3

/-! ## Bits, and the subfield of eight elements -/

theorem bool_of {b : E} (h : b * b + b = 0) : b = 0 ∨ b = 1 := by
  have h1 : CommRingOps.mul b (b + 1) = CommRingOps.zero := by
    show b * (b + 1) = 0
    grind
  rcases LawfulIntegralDomain.mul_eq_zero b (b + 1) h1 with h2 | h2
  · exact Or.inl h2
  · right
    have h3 : b + 1 = 0 := h2
    grind

/-- `bitE (decide (b = 1))` is `b` for `b` zero or one. -/
theorem bitE_of {b : E} (h : b * b + b = 0) : bitE (decide (b = 1)) = b := by
  rcases bool_of h with h1 | h1
  · subst h1
    have : ¬ ((0 : E) = 1) := by decide +kernel
    simp only [bitE, this, decide_false, Bool.false_eq_true, ↓reduceIte]
  · subst h1
    simp only [bitE, decide_true, ↓reduceIte]

/-- `Z`. -/
def Zv : E := w3 0 1 0

theorem Z_cube : Zv * Zv * Zv = Zv + 1 := by decide +kernel

/-- `T(x) = x + x^2 + x^4`. -/
def T8 (x : E) : E := x + x * x + (x * x) * (x * x)

theorem sqIter3 (x : E) : sqIter x 3 = ((x * x) * (x * x)) * ((x * x) * (x * x)) := rfl

theorem T8_sq {x : E} (h : ((x * x) * (x * x)) * ((x * x) * (x * x)) = x) : T8 x * T8 x + T8 x = 0 := by
  unfold T8
  grind

theorem Z_pow8 : ((Zv * Zv) * (Zv * Zv)) * ((Zv * Zv) * (Zv * Zv)) = Zv := by
  have := Z_cube
  grind

theorem mul_pow8 {x y : E} (hx : ((x * x) * (x * x)) * ((x * x) * (x * x)) = x) (hy : ((y * y) * (y * y)) * ((y * y) * (y * y)) = y) :
    (((x * y) * (x * y)) * ((x * y) * (x * y))) * (((x * y) * (x * y)) * ((x * y) * (x * y))) = x * y := by
  grind

/-- Every value is `T(e) + Z T(Z^2 e) + Z^2 T(Z e)`. -/
theorem dual8 (e : E) : e = T8 e + Zv * T8 (Zv * Zv * e) + Zv * Zv * T8 (Zv * e) := by
  have h := Z_cube
  unfold T8
  grind

/-- The element `a + b Z + c Z^2` of three bits. -/
def g8 (t : Bool × Bool × Bool) : E := w3 (if t.1 then 1 else 0) (if t.2.1 then 1 else 0) (if t.2.2 then 1 else 0)

theorem g8_eq (a b c : Bool) : g8 (a, b, c) = bitE a + Zv * bitE b + Zv * Zv * bitE c := by
  cases a <;> cases b <;> cases c <;> decide +kernel

/-- The bits of a value of the subfield, read from its words. -/
def dec8 (e : E) : Bool × Bool × Bool :=
  (decide ((e.1.getD 0 CommRingOps.zero).val = 1), decide ((e.1.getD 1 CommRingOps.zero).val = 1),
    decide ((e.1.getD 2 CommRingOps.zero).val = 1))

theorem dec8_g8 (t : Bool × Bool × Bool) : dec8 (g8 t) = t := by
  obtain ⟨a, b, c⟩ := t
  cases a <;> cases b <;> cases c <;> decide +kernel

/-- **A value with `e^8 = e` is `a + b Z + c Z^2` for bits.** -/
theorem gf8_of {e : E} (h : sqIter e 3 = e) : g8 (dec8 e) = e := by
  rw [sqIter3] at h
  have hZ := Z_pow8
  have h1 := T8_sq h
  have h2 := T8_sq (mul_pow8 (mul_pow8 hZ hZ) h)
  have h3 := T8_sq (mul_pow8 hZ h)
  have e1 := bitE_of h1
  have e2 := bitE_of h2
  have e3 := bitE_of h3
  have key : e = g8 (decide (T8 e = 1), decide (T8 (Zv * Zv * e) = 1), decide (T8 (Zv * e) = 1)) := by
    rw [g8_eq, e1, e2, e3]
    exact dual8 e
  rw [key, dec8_g8]

#assert_std_axioms bool_of bitE_of Z_cube dual8 g8_eq dec8_g8 gf8_of

/-! ## A chain of bits -/

theorem bit_lt (a : Bool) : (if a then 1 else 0) < 2 := by cases a <;> decide

theorem bit_xor (a : Bool) (n : Nat) : (if a then 1 else 0) ^^^ (n * 2 ^ 1) = (if a then 1 else 0) + 2 * n := by
  rw [Nat.xor_comm, Nat.pow_one, Nat.mul_comm, show (2 : Nat) = 2 ^ 1 from rfl, xor_two_pow_mul _ _ 1 (bit_lt a)]
  omega

theorem zero_one_add (x y : E) : 0 + 1 * x + y = x + y := by grind

/-- **A chain `b_0 + X (b_1 + X (..))` of elements of the subfield is the value whose limbs are the numbers of their bits.** -/
theorem chain_bits : ∀ ts : List (Bool × Bool × Bool), ts.length ≤ 64 →
    (chainVals (F := bin192) (bin192.base 2) (ts.map g8)).getD 0 0 =
      w3 (bitsNat (ts.map (·.1))) (bitsNat (ts.map (·.2.1))) (bitsNat (ts.map (·.2.2)))
  | [], _ => by decide +kernel
  | [t], _ => by
    show g8 t = _
    simp only [List.map_cons, List.map_nil, bitsNat, Nat.mul_zero, Nat.add_zero]
    rfl
  | t :: t' :: ts, h => by
    have ih := chain_bits (t' :: ts) (by simp only [List.length_cons] at h ⊢; omega)
    have hl : (t' :: ts).length ≤ 63 := by simp only [List.length_cons] at h ⊢; omega
    show 0 + 1 * g8 t + bin192.base 2 * (chainVals (F := bin192) (bin192.base 2) ((t' :: ts).map g8)).getD 0 0 = _
    rw [ih, zero_one_add]
    have lt : ∀ f : Bool × Bool × Bool → Bool, bitsNat ((t' :: ts).map f) * 2 ^ 1 < 2 ^ 64 := fun f => by
      have := bitsNat_lt ((t' :: ts).map f)
      rw [List.length_map] at this
      have : 2 ^ (t' :: ts).length ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) hl
      omega
    have lt' : ∀ f : Bool × Bool × Bool → Bool, bitsNat ((t' :: ts).map f) * 2 ^ 1 < 2 ^ 64 := lt
    rw [show bin192.base 2 = bin192.base (2 ^ 1) from rfl, pow_mul_w3 (by decide) (lt _) (lt _) (lt _)]
    obtain ⟨a, b, c⟩ := t
    show w3 (if a then 1 else 0) (if b then 1 else 0) (if c then 1 else 0) + _ = _
    rw [add_w3 (by have := bit_lt a; omega) (by have := bit_lt b; omega) (by have := bit_lt c; omega) (lt' _) (lt' _) (lt' _),
      bit_xor, bit_xor, bit_xor]
    rfl

#assert_std_axioms chain_bits

/-! ## The value the steps compare -/

theorem w3_zero : (0 : E) = w3 0 0 0 := by decide +kernel

theorem limb_0 (n : Nat) : bin192.limb 0 n = w3 n 0 0 := rfl
theorem limb_1 (n : Nat) : bin192.limb 1 n = w3 0 n 0 := rfl
theorem limb_2 (n : Nat) : bin192.limb 2 n = w3 0 0 n := rfl
theorem base_w3 (n : Nat) : bin192.base n = w3 n 0 0 := rfl

theorem ofNat_self (g : GF2_64) : GF2_64.ofNat g.val = g := GF2_64.ext (ofNat_val g.isLt)

theorem mul_w3 (n a b c : Nat) :
    w3 n 0 0 * w3 a b c =
      w3 (CommRingOps.mul (GF2_64.ofNat n) (GF2_64.ofNat a)).val (CommRingOps.mul (GF2_64.ofNat n) (GF2_64.ofNat b)).val
        (CommRingOps.mul (GF2_64.ofNat n) (GF2_64.ofNat c)).val := by
  apply K.ext
  show (CommRingOps.mul (ofLimb0 (GF2_64.ofNat n)) (w3 a b c) : K192).1 = _
  rw [ofLimb0_mul_left192, w3_val, w3_val]
  simp only [List.map_cons, List.map_nil, ofNat_self]

theorem mul_pow_val {ν s : Nat} (hs : s < 64) (h : ν * 2 ^ s < 2 ^ 64) :
    (CommRingOps.mul (GF2_64.ofNat ν) (GF2_64.ofNat (2 ^ s))).val = ν * 2 ^ s := by
  rw [LawfulCommRing.mul_comm, mul_two_pow hs h, ofNat_val h]

theorem mul_zero_val (ν : Nat) : (CommRingOps.mul (GF2_64.ofNat ν) (GF2_64.ofNat 0)).val = 0 := by
  rw [show GF2_64.ofNat 0 = CommRingOps.zero from rfl, LawfulCommRing.mul_zero]; rfl

theorem lt_shift {ν s B : Nat} (hs : s ≤ B) (h : ν < 2 ^ (B - s)) : ν * 2 ^ s < 2 ^ B := by
  have := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos s)
  rwa [← Nat.pow_add, Nat.sub_add_cancel hs] at this

theorem part_lt {ν s B : Nat} (hB : B < 64) (hs : s ≤ B) (h : ν < 2 ^ (B - s)) : ν * 2 ^ s < 2 ^ 64 :=
  Nat.lt_trans (lt_shift hs h) (Nat.pow_lt_pow_right (by decide) hB)

theorem mulc (x y : E) : x * y = y * x := by grind

theorem part0 {ν s B : Nat} (hB : B < 64) (hs : s ≤ B) (h : ν < 2 ^ (B - s)) :
    w3 (2 ^ s) 0 0 * w3 ν 0 0 = w3 (ν * 2 ^ s) 0 0 := by
  rw [mulc, mul_w3, mul_pow_val (by omega) (part_lt hB hs h), mul_zero_val]
theorem part1 {ν s B : Nat} (hB : B < 64) (hs : s ≤ B) (h : ν < 2 ^ (B - s)) :
    w3 0 (2 ^ s) 0 * w3 ν 0 0 = w3 0 (ν * 2 ^ s) 0 := by
  rw [mulc, mul_w3, mul_pow_val (by omega) (part_lt hB hs h), mul_zero_val]
theorem part2 {ν s B : Nat} (hB : B < 64) (hs : s ≤ B) (h : ν < 2 ^ (B - s)) :
    w3 0 0 (2 ^ s) * w3 ν 0 0 = w3 0 0 (ν * 2 ^ s) := by
  rw [mulc, mul_w3, mul_pow_val (by omega) (part_lt hB hs h), mul_zero_val]

/-- **The sum the steps compare with the drawn value**, its parts being numbers of bits. -/
theorem assemble {ν0 ν1 ν2 A0 A1 A2 s0 s1 s2 B : Nat} (hB : B < 64) (h0 : s0 ≤ B) (h1 : s1 ≤ B) (h2 : s2 ≤ B)
    (n0 : ν0 < 2 ^ (B - s0)) (n1 : ν1 < 2 ^ (B - s1)) (n2 : ν2 < 2 ^ (B - s2))
    (a0 : A0 < 2 ^ (64 - B)) (a1 : A1 < 2 ^ (64 - B)) (a2 : A2 < 2 ^ (64 - B)) :
    comb (F := bin192) 0 [w3 ν0 0 0, w3 ν1 0 0, w3 ν2 0 0, w3 A0 A1 A2]
        [bin192.limb 0 (2 ^ s0), bin192.limb 1 (2 ^ s1), bin192.limb 2 (2 ^ s2), bin192.base (2 ^ B)] =
      w3 (2 ^ B * A0 + ν0 * 2 ^ s0) (2 ^ B * A1 + ν1 * 2 ^ s1) (2 ^ B * A2 + ν2 * 2 ^ s2) := by
  have hA : ∀ {A : Nat}, A < 2 ^ (64 - B) → A * 2 ^ B < 2 ^ 64 := fun {A} hA => by
    have := Nat.mul_lt_mul_of_pos_right hA (Nat.two_pow_pos B)
    rwa [← Nat.pow_add, Nat.sub_add_cancel (by omega)] at this
  have hv : ∀ {ν s : Nat}, s ≤ B → ν < 2 ^ (B - s) → ν * 2 ^ s < 2 ^ 64 := fun hs h =>
    Nat.lt_trans (lt_shift hs h) (Nat.pow_lt_pow_right (by decide) hB)
  show (0 : E) + bin192.limb 0 (2 ^ s0) * w3 ν0 0 0 + bin192.limb 1 (2 ^ s1) * w3 ν1 0 0 + bin192.limb 2 (2 ^ s2) * w3 ν2 0 0 +
    bin192.base (2 ^ B) * w3 A0 A1 A2 = _
  have t0 := part_lt hB h0 n0
  have t1 := part_lt hB h1 n1
  have t2 := part_lt hB h2 n2
  have u0 := hA a0
  have u1 := hA a1
  have u2 := hA a2
  have z : 0 < 2 ^ 64 := Nat.two_pow_pos 64
  rw [limb_0, limb_1, limb_2, part0 hB h0 n0, part1 hB h1 n1, part2 hB h2 n2, pow_mul_w3 (by omega) u0 u1 u2, w3_zero,
    add_w3 z z z t0 z z]
  simp only [Nat.zero_xor, Nat.xor_zero]
  rw [add_w3 t0 z z z t1 z]
  simp only [Nat.zero_xor, Nat.xor_zero]
  rw [add_w3 t0 t1 z z z t2]
  simp only [Nat.zero_xor, Nat.xor_zero]
  rw [add_w3 t0 t1 t2 u0 u1 u2]
  have e : ∀ {ν s A : Nat}, s ≤ B → ν < 2 ^ (B - s) → ν * 2 ^ s ^^^ A * 2 ^ B = 2 ^ B * A + ν * 2 ^ s := fun hs h => by
    rw [Nat.xor_comm, Nat.mul_comm _ (2 ^ B), xor_two_pow_mul _ _ _ (lt_shift hs h)]
  rw [e h0 n0, e h1 n1, e h2 n2]

#assert_std_axioms mul_w3 part0 part1 part2 assemble

/-! ## Bits of a word -/

theorem testBit_bitsNat : ∀ (bs : List Bool) (i : Nat), (bitsNat bs).testBit i = bs.getD i false
  | [], i => by simp [bitsNat]
  | b :: bs, 0 => by cases b <;> simp [bitsNat, Nat.testBit_zero] <;> omega
  | b :: bs, i + 1 => by
    rw [Nat.testBit_add_one, show bitsNat (b :: bs) / 2 = bitsNat bs by
      simp only [bitsNat]; cases b <;> simp <;> omega, testBit_bitsNat bs i]
    rfl

theorem bitsNat_falses : ∀ l : List Bool, bitsNat (l.map fun _ => false) = 0
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, bitsNat, bitsNat_falses l]; rfl

/-- Of each value, whether it is one. -/
def decL (vs : List E) : List Bool := vs.map fun v => decide (v = 1)

theorem bitE_g8 (b : Bool) : bitE b = g8 (b, false, false) := by cases b <;> decide +kernel

theorem boolL_bits : ∀ vs : List E, BoolL (F := bin192) vs → vs = (decL vs).map bitE
  | [], _ => rfl
  | v :: vs, h => by
    obtain ⟨h1, h2⟩ := h
    show v :: vs = bitE (decide (v = 1)) :: (decL vs).map bitE
    rw [bitE_of h1, ← boolL_bits vs h2]

theorem subL_bits : ∀ vs : List E, SubL (F := bin192) 3 vs → vs = (vs.map dec8).map g8
  | [], _ => rfl
  | v :: vs, h => by
    obtain ⟨h1, h2⟩ := h
    show v :: vs = g8 (dec8 v) :: (vs.map dec8).map g8
    rw [gf8_of h1, ← subL_bits vs h2]

theorem chain_low {vs : List E} (h : BoolL (F := bin192) vs) (hl : vs.length ≤ 64) :
    (chainVals (F := bin192) (bin192.base 2) vs).getD 0 0 = w3 (bitsNat (decL vs)) 0 0 := by
  have e : vs = ((decL vs).map fun b => (b, false, false)).map g8 := by
    rw [List.map_map]
    conv => lhs; rw [boolL_bits vs h]
    exact List.map_congr_left fun b _ => bitE_g8 b
  conv => lhs; rw [e]
  rw [chain_bits _ (by simp only [List.length_map, decL]; exact hl), List.map_map, List.map_map, List.map_map]
  have e1 : ((fun t : Bool × Bool × Bool => t.1) ∘ fun b : Bool => (b, false, false)) = id := rfl
  have e2 : ((fun t : Bool × Bool × Bool => t.2.1) ∘ fun b : Bool => (b, false, false)) = fun _ => false := rfl
  have e3 : ((fun t : Bool × Bool × Bool => t.2.2) ∘ fun b : Bool => (b, false, false)) = fun _ => false := rfl
  rw [e1, e2, e3, List.map_id, bitsNat_falses]

theorem chain_high {vs : List E} (h : SubL (F := bin192) 3 vs) (hl : vs.length ≤ 64) :
    (chainVals (F := bin192) (bin192.base 2) vs).getD 0 0 =
      w3 (bitsNat ((vs.map dec8).map (·.1))) (bitsNat ((vs.map dec8).map (·.2.1))) (bitsNat ((vs.map dec8).map (·.2.2))) := by
  conv => lhs; rw [subL_bits vs h]
  exact chain_bits _ (by simp only [List.length_map]; exact hl)

/-- What a word equal to `2^B A + ν 2^s` has as its bits. -/
theorem word_bits {wd ν A s B : Nat} (hs : s ≤ B) (hν : ν < 2 ^ (B - s)) (e : wd = 2 ^ B * A + ν * 2 ^ s) :
    (∀ p, s ≤ p → p < B → wd.testBit p = ν.testBit (p - s)) ∧ (∀ p, p < s → wd.testBit p = false) := by
  have hx := lt_shift hs hν
  subst e
  constructor
  · intro p h1 h2
    rw [Nat.testBit_two_pow_mul_add A hx, ite_eq_left_of_eq_true _ _ (eq_true h2), Nat.testBit_mul_two_pow]
    simp [h1]
  · intro p h1
    rw [Nat.testBit_two_pow_mul_add A hx, ite_eq_left_of_eq_true _ _ (eq_true (by omega : p < B)), Nat.testBit_mul_two_pow]
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
    exact Or.inl h1

theorem getD_map' {α β : Type} (f : α → β) (l : List α) (n : Nat) (d : α) : (l.map f).getD n (f d) = f (l.getD n d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> rfl

theorem getD_vals (S : Streams) (f : Nat → At) (n p : Nat) (hp : p < n) :
    (valsAt bin192 S ((List.range n).map f)).getD p 0 = extAt (F := bin192) S (f p).1 (f p).2 := by
  simp only [valsAt, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp, Option.map_some,
    Option.getD_some, Function.comp]

/-- **One word of a drawn value.** Where its given bits from position `s` are bits and the word is `2^B A` plus their number times
`2^s`, each given value is the word's bit, and the word's bits below `s` are zero. -/
theorem low_word {S : Streams} {f : Nat → At} {wd A s B : Nat} (hs : s ≤ B)
    (hb : BoolL (F := bin192) (valsAt bin192 S ((List.range (B - s)).map fun p => f (s + p))))
    (e : wd = 2 ^ B * A + bitsNat (decL (valsAt bin192 S ((List.range (B - s)).map fun p => f (s + p)))) * 2 ^ s) :
    (∀ p, s ≤ p → p < B → extAt (F := bin192) S (f p).1 (f p).2 = bitE (wd.testBit p)) ∧ (∀ p, p < s → wd.testBit p = false) := by
  have hlen : (decL (valsAt bin192 S ((List.range (B - s)).map fun p => f (s + p)))).length = B - s := by
    simp [decL, valsAt]
  have hν := bitsNat_lt (decL (valsAt bin192 S ((List.range (B - s)).map fun p => f (s + p))))
  rw [hlen] at hν
  obtain ⟨w1, w2⟩ := word_bits hs hν e
  refine ⟨fun p h1 h2 => ?_, w2⟩
  rw [w1 p h1 h2, testBit_bitsNat]
  have hp : p - s < B - s := by omega
  have g := getD_vals S (fun p => f (s + p)) (B - s) (p - s) hp
  simp only [show s + (p - s) = p by omega] at g
  rw [← g]
  conv => lhs; rw [boolL_bits _ hb]
  rw [show (0 : E) = bitE false from rfl, getD_map']

#assert_std_axioms chain_low chain_high word_bits low_word

/-! ## A drawn value, and every drawn value of an opening -/

theorem sum_lt {A x B : Nat} (hB : B ≤ 64) (hA : A < 2 ^ (64 - B)) (hx : x < 2 ^ B) : 2 ^ B * A + x < 2 ^ 64 := by
  have h1 : 2 ^ B * A + x < 2 ^ B * (A + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have h2 : 2 ^ B * (A + 1) ≤ 2 ^ B * 2 ^ (64 - B) := Nat.mul_le_mul_left _ hA
  rw [← Nat.pow_add, Nat.add_sub_cancel' hB] at h2
  omega

theorem skipOf_le (sh : Shape) (i : Nat) : skipOf sh i ≤ sh.placeBits := by
  unfold skipOf; split <;> omega

theorem len_vals (S : Streams) (f : Nat → At) (n : Nat) : (valsAt bin192 S ((List.range n).map f)).length = n := by
  simp [valsAt]

theorem len_decL (vs : List E) : (decL vs).length = vs.length := by simp [decL]

/-- **The given bits of one drawn value are its words' bits**, and the bits of a word below its skipped count are zero. -/
theorem bitsAt_bits {S : Streams} {sh : Shape} {L : Layout bin192} {j : Nat} (hB : sh.placeBits < 64) (h : BitsOk S (bitsAt sh L j))
    (l : Nat) (hl : l < 3) :
    (∀ p, skipOf sh (3 * j + l) ≤ p → p < sh.placeBits →
      extAt (F := bin192) S (L.bit (3 * j + l) p).1 (L.bit (3 * j + l) p).2 = bitE ((S 1 (L.drawn + (3 * j + l))).toNat.testBit p)) ∧
    (∀ p, p < skipOf sh (3 * j + l) → (S 1 (L.drawn + (3 * j + l))).toNat.testBit p = false) := by
  let B := sh.placeBits
  let sk : Nat → Nat := fun l => skipOf sh (3 * j + l)
  let lo : Nat → List At := fun l => (List.range (B - sk l)).map fun p => L.bit (3 * j + l) (sk l + p)
  let hi : List At := (List.range (64 - B)).map fun p => L.high j (B + p)
  obtain ⟨hs, hsub, heq⟩ := h
  change SlotsOk S [lo 0, lo 1, lo 2] at hs
  change SubL 3 (valsAt bin192 S hi) at hsub
  change comb (F := bin192) 0 [(chainVals (F := bin192) (bin192.base 2) (valsAt bin192 S (lo 0))).getD 0 0,
      (chainVals (F := bin192) (bin192.base 2) (valsAt bin192 S (lo 1))).getD 0 0,
      (chainVals (F := bin192) (bin192.base 2) (valsAt bin192 S (lo 2))).getD 0 0,
      (chainVals (F := bin192) (bin192.base 2) (valsAt bin192 S hi)).getD 0 0]
    [bin192.limb 0 (2 ^ sk 0), bin192.limb 1 (2 ^ sk 1), bin192.limb 2 (2 ^ sk 2), bin192.base (2 ^ B)] =
      w3 (S 1 (L.drawn + 3 * j)).toNat (S 1 (L.drawn + 3 * j + 1)).toNat (S 1 (L.drawn + 3 * j + 2)).toNat at heq
  obtain ⟨b0, b1, b2, -⟩ := hs
  have hsk : ∀ l, sk l ≤ B := fun l => skipOf_le sh _
  have L64 : ∀ l, (valsAt bin192 S (lo l)).length ≤ 64 := fun l => by rw [len_vals]; omega
  have H64 : (valsAt bin192 S hi).length ≤ 64 := by rw [len_vals]; omega
  rw [chain_low b0 (L64 0), chain_low b1 (L64 1), chain_low b2 (L64 2), chain_high hsub H64] at heq
  have nu : ∀ l, bitsNat (decL (valsAt bin192 S (lo l))) < 2 ^ (B - sk l) := fun l => by
    have := bitsNat_lt (decL (valsAt bin192 S (lo l)))
    rwa [len_decL, len_vals] at this
  have hA : ∀ f : Bool × Bool × Bool → Bool, bitsNat (((valsAt bin192 S hi).map dec8).map f) < 2 ^ (64 - B) := fun f => by
    have := bitsNat_lt (((valsAt bin192 S hi).map dec8).map f)
    rwa [List.length_map, List.length_map, len_vals] at this
  rw [assemble hB (hsk 0) (hsk 1) (hsk 2) (nu 0) (nu 1) (nu 2) (hA _) (hA _) (hA _)] at heq
  have hw : ∀ x : BitVec 64, x.toNat < 2 ^ 64 := fun x => x.isLt
  obtain ⟨e0, e1, e2⟩ := w3_inj (sum_lt (by omega) (hA _) (lt_shift (hsk 0) (nu 0))) (sum_lt (by omega) (hA _) (lt_shift (hsk 1) (nu 1)))
    (sum_lt (by omega) (hA _) (lt_shift (hsk 2) (nu 2))) (hw _) (hw _) (hw _) heq
  match l, hl with
  | 0, _ => exact low_word (f := L.bit (3 * j + 0)) (hsk 0) b0 e0.symm
  | 1, _ => exact low_word (f := L.bit (3 * j + 1)) (hsk 1) b1 e1.symm
  | 2, _ => exact low_word (f := L.bit (3 * j + 2)) (hsk 2) b2 e2.symm

theorem allBitsOk_mem {S : Streams} : ∀ ts : List (BitsAt bin192), AllBitsOk S ts → ∀ t ∈ ts, BitsOk S t
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: ts, ⟨h1, h2⟩, t, ht => by
    rcases List.mem_cons.mp ht with e | e
    · exact e ▸ h1
    · exact allBitsOk_mem ts h2 t e

/-- **The given bits of an opening's drawn words are their bits.** Where the opening's steps accept (`AllBitsOk` of the drawn values
of `rest`), the value given for bit `p` of drawn word `i` is that word's bit, for every word of the drawn values and every position
from the word's skipped count to the places' bits; and the grinding word's bits below the grinding count are zero. -/
theorem allBitsOk_bits {S : Streams} {sh : Shape} {L : Layout bin192} {tc : List (List bin192.E)} {colS colAt : Nat}
    (hB : sh.placeBits < 64) (h : AllBitsOk S (rest sh L tc colS colAt).bits) :
    (∀ i, i < 3 * ((sh.queries + 3) / 3) → ∀ p, skipOf sh i ≤ p → p < sh.placeBits →
      extAt (F := bin192) S (L.bit i p).1 (L.bit i p).2 = if (S 1 (L.drawn + i)).toNat.testBit p then 1 else 0) ∧
    (∀ p, p < skipOf sh 0 → (S 1 L.drawn).toNat.testBit p = false) := by
  have hm : ∀ j, j < (sh.queries + 3) / 3 → BitsOk S (bitsAt sh L j) := fun j hj =>
    allBitsOk_mem _ h _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have word : ∀ i, i < 3 * ((sh.queries + 3) / 3) →
      (∀ p, skipOf sh i ≤ p → p < sh.placeBits →
        extAt (F := bin192) S (L.bit i p).1 (L.bit i p).2 = bitE ((S 1 (L.drawn + i)).toNat.testBit p)) ∧
      (∀ p, p < skipOf sh i → (S 1 (L.drawn + i)).toNat.testBit p = false) := fun i hi => by
    have e : 3 * (i / 3) + i % 3 = i := Nat.div_add_mod i 3
    have r := bitsAt_bits hB (hm (i / 3) (by omega)) (i % 3) (Nat.mod_lt i (by decide))
    rw [e] at r
    exact r
  refine ⟨fun i hi p h1 h2 => (word i hi).1 p h1 h2, fun p hp => ?_⟩
  have := (word 0 (by omega)).2 p hp
  rwa [Nat.add_zero] at this

#assert_std_axioms bitsAt_bits allBitsOk_bits

end PanZk.Zkvm.TransparentOpeningBitsTrue
