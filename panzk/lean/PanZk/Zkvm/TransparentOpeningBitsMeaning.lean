-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningMeaning

/-!
# What the given bits of a drawn value are

`TransparentOpeningBits.BitsOk` says three things of the values a drawn value is taken apart into: `b^2 + b = 0` of each given bit, `e^8 = e`
of each value of the positions above, and that the sum of the parts is the drawn value. Here, over `GF(2^192)`:

* `bool_cases`: a value with `b^2 + b = 0` is zero or one;
* `gf8_cases`: a value with `e^8 = e` is `a + b Z + c Z^2` for bits `a`, `b`, `c`: one bit for each of the value's three words;
* `chain_val3`: the sum of such values by powers of `X`, below the top of a word, is the value whose words are the numbers with those bits;
* `bitsOk_words`: so each word of the drawn value is the number its given bits are the bits of, and
* `bitsAt_meaning`: for a drawn value of an opening (`TransparentOpeningPlan.bitsAt`), the value given for a position is that bit of the
  drawn word, and the word is zero below the positions said to be zero. A place a query reads is thus the drawn word's low bits, and
  the grinding word has its zero bits.
-/

namespace PanZk.Zkvm.TransparentOpeningBitsMeaning

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open PanZk.Zkvm.TransparentClosingSpec (bitc)
open PanZk.Zkvm.TransparentOpeningBits PanZk.Zkvm.TransparentOpeningWeight PanZk.Zkvm.TransparentOpeningFoldSteps
open PanZk.Zkvm.TransparentOpeningQueries (At)
open Dsig.BinField Dsig.Piop

set_option autoImplicit false

variable {F : ChallengeField}

/-- **A value with `b^2 + b = 0` is zero or one.** -/
theorem bool_cases (b : F.E) (h : b * b + b = 0) : b = 0 ∨ b = 1 := by
  have h2 : CommRingOps.mul b (b + 1) = CommRingOps.zero := by
    show b * (b + 1) = 0
    grind
  rcases LawfulIntegralDomain.mul_eq_zero b (b + 1) h2 with h3 | h3
  · exact Or.inl h3
  · refine Or.inr ?_
    have h4 : b + 1 = 0 := h3
    have := F.add_self (1 : F.E)
    have h5 : (1 : F.E) + 1 = 0 := this
    grind

theorem bool_bitc (b : F.E) (h : b * b + b = 0) : ∃ c : Bool, b = bitc c := by
  rcases bool_cases b h with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

/-! ## Over `GF(2^192)`

The instances are those of every challenge field at `bin192`. -/

local instance : Add bin192.E := ChallengeField.instAddE bin192
local instance : Mul bin192.E := ChallengeField.instMulE bin192
local instance : Neg bin192.E := ChallengeField.instNegE bin192
local instance : Sub bin192.E := ChallengeField.instSubE bin192
local instance : NatCast bin192.E := ChallengeField.instNatCastE bin192
local instance : IntCast bin192.E := ChallengeField.instIntCastE bin192
local instance (n : Nat) : OfNat bin192.E n := ChallengeField.instOfNatE bin192 n
local instance : SMul Nat bin192.E := ChallengeField.instNSMulE bin192
local instance : SMul Int bin192.E := ChallengeField.instZSMulE bin192
local instance : HPow bin192.E Nat bin192.E := ChallengeField.instNPowE bin192
local instance : Lean.Grind.Semiring bin192.E := ChallengeField.instGrindSemiringE bin192
local instance : Lean.Grind.CommSemiring bin192.E := ChallengeField.instGrindCommSemiringE bin192
local instance : Lean.Grind.Ring bin192.E := ChallengeField.instGrindRingE bin192
local instance : Lean.Grind.CommRing bin192.E := ChallengeField.instGrindCommRingE bin192
local instance : Lean.Grind.IsCharP bin192.E 2 := ChallengeField.instIsCharPE bin192

/-- `Z^3 = Z + 1` in `GF(2^192)`. -/
theorem Z_cube : (K192.Z : bin192.E) * K192.Z * K192.Z = K192.Z + 1 := by decide +kernel

/-- The trace of `GF(8)`: `y + y^2 + y^4`. -/
def tr8 (y : bin192.E) : bin192.E := y + y * y + (y * y) * (y * y)

/-- Every value is its three traces against the dual basis: `e = Tr(e) + Z Tr(Z^2 e) + Z^2 Tr(Z e)`. -/
theorem tr8_basis (e : bin192.E) :
    e = tr8 e + K192.Z * tr8 (K192.Z * K192.Z * e) + K192.Z * K192.Z * tr8 (K192.Z * e) := by
  have hZ := Z_cube
  have h2 : ∀ a : bin192.E, a + a = 0 := bin192.add_self
  unfold tr8
  generalize (K192.Z : bin192.E) = z at hZ ⊢
  grind

/-- **A value with `e^8 = e` is `a + b Z + c Z^2` for bits `a`, `b`, `c`.** -/
theorem gf8_cases (e : bin192.E) (h : sqIter e 3 = e) :
    ∃ a b c : Bool, e = bitc a + K192.Z * bitc b + K192.Z * K192.Z * bitc c := by
  have hZ := Z_cube
  have h2 : ∀ a : bin192.E, a + a = 0 := bin192.add_self
  have h8 : ((e * e) * (e * e)) * ((e * e) * (e * e)) = e := h
  have tb : ∀ y : bin192.E, ((y * y) * (y * y)) * ((y * y) * (y * y)) = y → tr8 y * tr8 y + tr8 y = 0 := fun y hy => by
    unfold tr8
    grind
  obtain ⟨a, ha⟩ := bool_bitc _ (tb e h8)
  obtain ⟨b, hb⟩ := bool_bitc _ (tb (K192.Z * K192.Z * e) (by generalize (K192.Z : bin192.E) = z at hZ ⊢; grind))
  obtain ⟨c, hc⟩ := bool_bitc _ (tb (K192.Z * e) (by generalize (K192.Z : bin192.E) = z at hZ ⊢; grind))
  refine ⟨a, b, c, ?_⟩
  rw [← ha, ← hb, ← hc]
  exact tr8_basis e

/-! ## Words

A value of `GF(2^192)` is three words, and a product by a value of the base field is word by word. -/

open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open PanZk.Zkvm.TransparentOpeningPoints (G ofLimb0_mul_left192)

theorem red_small (x : Nat) (h : x < 2 ^ 64) : GF64.reduce128 x = x := by
  have h1 : x >>> 64 = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt h
  have h2 : x &&& GF64.mask64 = x := by
    rw [show GF64.mask64 = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt h
  unfold GF64.reduce128
  simp only [h1, h2]
  have e : GF64.shl64 (0 &&& GF64.mask64) 4 ^^^ GF64.shl64 (0 &&& GF64.mask64) 3 ^^^ GF64.shl64 (0 &&& GF64.mask64) 1 ^^^
      (0 &&& GF64.mask64) = 0 := by decide
  have e2 : GF64.shl64 ((0 &&& GF64.mask64) >>> 60 ^^^ (0 &&& GF64.mask64) >>> 61 ^^^ (0 &&& GF64.mask64) >>> 63) 4 ^^^
      GF64.shl64 ((0 &&& GF64.mask64) >>> 60 ^^^ (0 &&& GF64.mask64) >>> 61 ^^^ (0 &&& GF64.mask64) >>> 63) 3 ^^^
      GF64.shl64 ((0 &&& GF64.mask64) >>> 60 ^^^ (0 &&& GF64.mask64) >>> 61 ^^^ (0 &&& GF64.mask64) >>> 63) 1 ^^^
      ((0 &&& GF64.mask64) >>> 60 ^^^ (0 &&& GF64.mask64) >>> 61 ^^^ (0 &&& GF64.mask64) >>> 63) = 0 := by decide
  rw [e, e2, Nat.xor_zero, Nat.xor_zero]

/-- **A product by `X^s` that does not pass the top of a word is a shift.** -/
theorem mul_two_pow (n s : Nat) (hs : s < 64) (h : n <<< s < 2 ^ 64) :
    CommRingOps.mul (GF2_64.ofNat n) (GF2_64.ofNat (2 ^ s)) = GF2_64.ofNat (n <<< s) := by
  have hn : n < 2 ^ 64 := Nat.lt_of_le_of_lt (by rw [Nat.shiftLeft_eq]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos s)) h
  apply GF2_64.ext
  show GF64.rmul (n % 2 ^ 64) (2 ^ s % 2 ^ 64) = (n <<< s) % 2 ^ 64
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hs), Nat.mod_eq_of_lt h, GF64.rmul,
    GF64.clmul_two_pow _ hs, red_small _ h]

theorem two_pow_mul (n s : Nat) (hs : s < 64) (h : n <<< s < 2 ^ 64) :
    CommRingOps.mul (GF2_64.ofNat (2 ^ s)) (GF2_64.ofNat n) = GF2_64.ofNat (n <<< s) := by
  rw [LawfulCommRing.mul_comm, mul_two_pow n s hs h]

theorem ofNat_xor (a b : Nat) : GF2_64.ofNat (a ^^^ b) = CommRingOps.add (GF2_64.ofNat a) (GF2_64.ofNat b) :=
  GF2_64.ext Nat.xor_mod_two_pow

theorem mk3_add (a b c a' b' c' : G) :
    (K192.mk3 a b c : bin192.E) + (K192.mk3 a' b' c' : bin192.E) =
      K192.mk3 (CommRingOps.add a a') (CommRingOps.add b b') (CommRingOps.add c c') := rfl

/-- A product by a value of the base field, word by word. -/
theorem base_mul (c x y z : G) :
    (K192.mk3 c CommRingOps.zero CommRingOps.zero : bin192.E) * K192.mk3 x y z =
      K192.mk3 (CommRingOps.mul c x) (CommRingOps.mul c y) (CommRingOps.mul c z) :=
  Subtype.ext (ofLimb0_mul_left192 c (K192.mk3 x y z))

theorem base_eq (n : Nat) : (bin192.base n : bin192.E) = K192.mk3 (GF2_64.ofNat n) CommRingOps.zero CommRingOps.zero := rfl

theorem ofWords_eq (a b c : Nat) : K192.ofWords a b c = K192.mk3 (GF2_64.ofNat a) (GF2_64.ofNat b) (GF2_64.ofNat c) := rfl

/-- A product by `X^s` of a value whose words do not pass the top is a shift of each word. -/
theorem base_mul_words (s a b c : Nat) (hs : s < 64) (ha : a <<< s < 2 ^ 64) (hb : b <<< s < 2 ^ 64) (hc : c <<< s < 2 ^ 64) :
    (bin192.base (2 ^ s) : bin192.E) * K192.ofWords a b c = K192.ofWords (a <<< s) (b <<< s) (c <<< s) := by
  rw [base_eq, ofWords_eq, ofWords_eq, base_mul, two_pow_mul _ s hs ha, two_pow_mul _ s hs hb, two_pow_mul _ s hs hc]

theorem ofWords_add (a b c a' b' c' : Nat) :
    (K192.ofWords a b c : bin192.E) + K192.ofWords a' b' c' = K192.ofWords (a ^^^ a') (b ^^^ b') (c ^^^ c') := by
  rw [ofWords_eq, ofWords_eq, ofWords_eq, mk3_add, ← ofNat_xor, ← ofNat_xor, ← ofNat_xor]

/-! ## The number a list of bits is -/

/-- The number whose bit `p` is entry `p` of the list. -/
def natOf : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat ^^^ (natOf bs <<< 1)

theorem natOf_lt : ∀ bs : List Bool, natOf bs < 2 ^ bs.length
  | [] => by decide
  | b :: bs => by
    have h1 := natOf_lt bs
    have h2 : natOf bs <<< 1 < 2 ^ (bs.length + 1) := by rw [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    have h3 : b.toNat < 2 ^ (bs.length + 1) :=
      Nat.lt_of_lt_of_le (Bool.toNat_lt b) (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ 1 ≤ 2 ^ (bs.length + 1))
    exact Nat.xor_lt_two_pow h3 h2

theorem natOf_testBit : ∀ (bs : List Bool) (p : Nat), (natOf bs).testBit p = bs.getD p false
  | [], p => by simp [natOf]
  | b :: bs, 0 => by
    show (b.toNat ^^^ (natOf bs <<< 1)).testBit 0 = b
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
    cases b <;> simp
  | b :: bs, p + 1 => by
    show (b.toNat ^^^ (natOf bs <<< 1)).testBit (p + 1) = bs.getD p false
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, ← natOf_testBit bs p]
    cases b <;> simp [Nat.testBit_succ]

theorem natOf_false : ∀ bs : List Bool, natOf (bs.map fun _ => false) = 0
  | [] => rfl
  | _ :: bs => by
    show (false.toNat ^^^ (natOf (bs.map fun _ => false) <<< 1)) = 0
    rw [natOf_false bs]; rfl

/-! ## A chain of bits is a number -/

/-- The value whose three words are the bits of a triple. -/
def val3 (t : Bool × Bool × Bool) : bin192.E := K192.ofWords t.1.toNat t.2.1.toNat t.2.2.toNat

theorem bitc_val3 (b : Bool) : (bitc b : bin192.E) = val3 (b, false, false) := by
  cases b <;> rfl

theorem gf8_val3 : ∀ a b c : Bool, (bitc a : bin192.E) + K192.Z * bitc b + K192.Z * K192.Z * bitc c = val3 (a, b, c) := by
  decide +kernel

/-- **The first index of a chain of bit triples by `X` is the value whose words are the triples' numbers.** -/
theorem chain_val3 : ∀ ts : List (Bool × Bool × Bool), ts.length ≤ 64 →
    (chainVals (bin192.base 2) (ts.map val3)).getD 0 0 =
      K192.ofWords (natOf (ts.map (·.1))) (natOf (ts.map (·.2.1))) (natOf (ts.map (·.2.2)))
  | [], _ => rfl
  | [t], _ => by
    show val3 t = K192.ofWords (t.1.toNat ^^^ (0 <<< 1)) (t.2.1.toNat ^^^ (0 <<< 1)) (t.2.2.toNat ^^^ (0 <<< 1))
    rw [Nat.zero_shiftLeft, Nat.xor_zero, Nat.xor_zero, Nat.xor_zero]
    rfl
  | t :: t' :: ts, h => by
    have hl : (t' :: ts).length ≤ 63 := by simp only [List.length_cons] at h ⊢; omega
    have ih := chain_val3 (t' :: ts) (by omega)
    have lt : ∀ f : Bool × Bool × Bool → Bool, natOf ((t' :: ts).map f) <<< 1 < 2 ^ 64 := fun f => by
      have h1 := natOf_lt ((t' :: ts).map f)
      rw [List.length_map] at h1
      have h2 : 2 ^ (t' :: ts).length ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) hl
      rw [Nat.shiftLeft_eq]
      omega
    have hc : (chainVals (bin192.base 2) ((t :: t' :: ts).map val3)).getD 0 0 =
        0 + 1 * val3 t + bin192.base (2 ^ 1) * (chainVals (bin192.base 2) ((t' :: ts).map val3)).getD 0 0 := rfl
    rw [hc, ih, base_mul_words 1 _ _ _ (by decide) (lt _) (lt _) (lt _)]
    have e2 : ∀ y : bin192.E, (0 : bin192.E) + 1 * val3 t + y = val3 t + y := fun y => by grind
    rw [e2]
    unfold val3
    rw [ofWords_add]
    rfl

theorem chain_bits (bs : List Bool) (h : bs.length ≤ 64) :
    (chainVals (bin192.base 2) (bs.map bitc)).getD 0 0 = K192.ofWords (natOf bs) 0 0 := by
  have e : bs.map (bitc (F := bin192)) = (bs.map fun b => (b, false, false)).map val3 := by
    rw [List.map_map]; exact List.map_congr_left fun b _ => bitc_val3 b
  have e1 : (bs.map fun b => ((b, false, false) : Bool × Bool × Bool)).map (·.1) = bs := by
    rw [List.map_map]; exact List.map_id bs
  have e2 : (bs.map fun b => ((b, false, false) : Bool × Bool × Bool)).map (·.2.1) = bs.map fun _ => false := by simp
  have e3 : (bs.map fun b => ((b, false, false) : Bool × Bool × Bool)).map (·.2.2) = bs.map fun _ => false := by simp
  rw [e, chain_val3 _ (by rw [List.length_map]; exact h), e1, e2, e3, natOf_false]

/-! ## The parts of a drawn value -/

theorem boolL_bits : ∀ vs : List bin192.E, BoolL vs → ∃ bs : List Bool, vs = bs.map bitc
  | [], _ => ⟨[], rfl⟩
  | v :: vs, h => by
    obtain ⟨b, hb⟩ := bool_bitc v h.1
    obtain ⟨bs, hbs⟩ := boolL_bits vs h.2
    exact ⟨b :: bs, by rw [hb, hbs]; rfl⟩

theorem subL_trips : ∀ vs : List bin192.E, SubL 3 vs → ∃ ts : List (Bool × Bool × Bool), vs = ts.map val3
  | [], _ => ⟨[], rfl⟩
  | v :: vs, h => by
    obtain ⟨a, b, c, he⟩ := gf8_cases v h.1
    obtain ⟨ts, hts⟩ := subL_trips vs h.2
    exact ⟨(a, b, c) :: ts, by rw [he, hts, gf8_val3]; rfl⟩

theorem shift_lt (n len s : Nat) (h : n < 2 ^ len) (hs : len + s ≤ 64) : n <<< s < 2 ^ 64 := by
  rw [Nat.shiftLeft_eq]
  have h1 : n * 2 ^ s < 2 ^ len * 2 ^ s := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos s)
  rw [← Nat.pow_add] at h1
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hs)

theorem limb0_mul (s n : Nat) (hs : s < 64) (h : n <<< s < 2 ^ 64) :
    (bin192.limb 0 (2 ^ s) : bin192.E) * K192.ofWords n 0 0 = K192.ofWords (n <<< s) 0 0 := by
  have e := base_mul_words s n 0 0 hs h (by rw [Nat.zero_shiftLeft]; decide) (by rw [Nat.zero_shiftLeft]; decide)
  rw [Nat.zero_shiftLeft] at e
  exact e

theorem limb1_mul (s n : Nat) (hs : s < 64) (h : n <<< s < 2 ^ 64) :
    (bin192.limb 1 (2 ^ s) : bin192.E) * K192.ofWords n 0 0 = K192.ofWords 0 (n <<< s) 0 := by
  rw [Lean.Grind.CommSemiring.mul_comm]
  show (K192.mk3 (GF2_64.ofNat n) CommRingOps.zero CommRingOps.zero : bin192.E) *
    K192.mk3 CommRingOps.zero (GF2_64.ofNat (2 ^ s)) CommRingOps.zero = K192.mk3 CommRingOps.zero (GF2_64.ofNat (n <<< s)) CommRingOps.zero
  rw [base_mul, mul_two_pow n s hs h, LawfulCommRing.mul_zero]

theorem limb2_mul (s n : Nat) (hs : s < 64) (h : n <<< s < 2 ^ 64) :
    (bin192.limb 2 (2 ^ s) : bin192.E) * K192.ofWords n 0 0 = K192.ofWords 0 0 (n <<< s) := by
  rw [Lean.Grind.CommSemiring.mul_comm]
  show (K192.mk3 (GF2_64.ofNat n) CommRingOps.zero CommRingOps.zero : bin192.E) *
    K192.mk3 CommRingOps.zero CommRingOps.zero (GF2_64.ofNat (2 ^ s)) = K192.mk3 CommRingOps.zero CommRingOps.zero (GF2_64.ofNat (n <<< s))
  rw [base_mul, mul_two_pow n s hs h, LawfulCommRing.mul_zero]

theorem ofWords_inj {a b c a' b' c' : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) (ha' : a' < 2 ^ 64)
    (hb' : b' < 2 ^ 64) (hc' : c' < 2 ^ 64) (h : K192.ofWords a b c = K192.ofWords a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  have h1 : [GF2_64.ofNat a, GF2_64.ofNat b, GF2_64.ofNat c] = [GF2_64.ofNat a', GF2_64.ofNat b', GF2_64.ofNat c'] :=
    congrArg Subtype.val h
  simp only [List.cons.injEq, and_true] at h1
  obtain ⟨e1, e2, e3⟩ := h1
  have val : ∀ {x y : Nat}, x < 2 ^ 64 → y < 2 ^ 64 → GF2_64.ofNat x = GF2_64.ofNat y → x = y := fun hx hy e => by
    have := congrArg GF2_64.val e
    rwa [show (GF2_64.ofNat _).val = _ % 2 ^ 64 from rfl, show (GF2_64.ofNat _).val = _ % 2 ^ 64 from rfl, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hy] at this
  exact ⟨val ha ha' e1, val hb hb' e2, val hc hc' e3⟩

/-- **A drawn value's words are its given bits.** Of a value of three drawn words taken apart with the constants of
`TransparentOpeningPlan.bitsAt`: word `l`'s given values are bits `b_l` from position `s_l` up to `B`, the values of the positions from `B`
on are triples of bits, a bit a word, and word `l` is the number with those bits, zero below `s_l`. -/
theorem bitsOk_words (S : Streams) (t : BitsAt bin192) (l0 l1 l2 : List At) (s0 s1 s2 B : Nat)
    (hlow : t.low = [l0, l1, l2])
    (hslot : t.slot = [bin192.limb 0 (2 ^ s0), bin192.limb 1 (2 ^ s1), bin192.limb 2 (2 ^ s2)])
    (hxc : t.xc = bin192.base 2) (htop : t.top = bin192.base (2 ^ B))
    (h0 : s0 + l0.length = B) (h1 : s1 + l1.length = B) (h2 : s2 + l2.length = B) (hB : B + t.high.length = 64) (hB64 : B < 64)
    (h : BitsOk S t) :
    ∃ (b0 b1 b2 : List Bool) (hs : List (Bool × Bool × Bool)),
      valsAt bin192 S l0 = b0.map bitc ∧ valsAt bin192 S l1 = b1.map bitc ∧ valsAt bin192 S l2 = b2.map bitc ∧
      valsAt bin192 S t.high = hs.map val3 ∧
      (S 1 t.word).toNat = (natOf b0 <<< s0) ^^^ (natOf (hs.map (·.1)) <<< B) ∧
      (S 1 (t.word + 1)).toNat = (natOf b1 <<< s1) ^^^ (natOf (hs.map (·.2.1)) <<< B) ∧
      (S 1 (t.word + 2)).toNat = (natOf b2 <<< s2) ^^^ (natOf (hs.map (·.2.2)) <<< B) := by
  obtain ⟨hS, hsub, hsum⟩ := h
  rw [hlow] at hS hsum
  rw [hslot, hxc, htop] at hsum
  obtain ⟨hS0, hS1, hS2, -⟩ := hS
  obtain ⟨b0, e0⟩ := boolL_bits _ hS0
  obtain ⟨b1, e1⟩ := boolL_bits _ hS1
  obtain ⟨b2, e2⟩ := boolL_bits _ hS2
  obtain ⟨hs, eh⟩ := subL_trips _ hsub
  have len : ∀ {l : List At} {b : List Bool}, valsAt bin192 S l = b.map bitc → b.length = l.length := fun e => by
    have := congrArg List.length e
    rw [List.length_map] at this
    rw [← this]; exact List.length_map _
  have n0 := len e0
  have n1 := len e1
  have n2 := len e2
  have nh : hs.length = t.high.length := by
    have := congrArg List.length eh
    rw [List.length_map] at this
    rw [← this]; exact List.length_map _
  have hsum' : ((((0 : bin192.E) + bin192.limb 0 (2 ^ s0) * (chainVals (bin192.base 2) (valsAt bin192 S l0)).getD 0 0) +
      bin192.limb 1 (2 ^ s1) * (chainVals (bin192.base 2) (valsAt bin192 S l1)).getD 0 0) +
      bin192.limb 2 (2 ^ s2) * (chainVals (bin192.base 2) (valsAt bin192 S l2)).getD 0 0) +
      bin192.base (2 ^ B) * (chainVals (bin192.base 2) (valsAt bin192 S t.high)).getD 0 0 = extAt S 1 t.word := hsum
  have lN : ∀ (b : List Bool) (s : Nat), s + b.length = B → natOf b <<< s < 2 ^ 64 := fun b s hb =>
    shift_lt _ _ _ (natOf_lt b) (by omega)
  have lA : ∀ f : Bool × Bool × Bool → Bool, natOf (hs.map f) <<< B < 2 ^ 64 := fun f =>
    shift_lt _ _ _ (natOf_lt _) (by rw [List.length_map]; omega)
  rw [e0, e1, e2, eh, chain_bits b0 (by omega), chain_bits b1 (by omega), chain_bits b2 (by omega), chain_val3 hs (by omega),
    limb0_mul s0 _ (by omega) (lN b0 s0 (by omega)), limb1_mul s1 _ (by omega) (lN b1 s1 (by omega)),
    limb2_mul s2 _ (by omega) (lN b2 s2 (by omega)), base_mul_words B _ _ _ hB64 (lA _) (lA _) (lA _),
    show ∀ x : bin192.E, (0 : bin192.E) + x = x from fun x => by grind, ofWords_add, ofWords_add, ofWords_add, extAt_bin192] at hsum'
  simp only [Nat.xor_zero, Nat.zero_xor] at hsum'
  have x64 : ∀ {x y : Nat}, x < 2 ^ 64 → y < 2 ^ 64 → x ^^^ y < 2 ^ 64 := fun hx hy => Nat.xor_lt_two_pow hx hy
  obtain ⟨w0, w1, w2⟩ := ofWords_inj (x64 (lN b0 s0 (by omega)) (lA _)) (x64 (lN b1 s1 (by omega)) (lA _))
    (x64 (lN b2 s2 (by omega)) (lA _)) (S 1 t.word).isLt (S 1 (t.word + 1)).isLt (S 1 (t.word + 2)).isLt hsum'
  exact ⟨b0, b1, b2, hs, e0, e1, e2, eh, w0.symm, w1.symm, w2.symm⟩

/-- The bits of a word that is a number shifted to position `s` and a number from position `B` on. -/
theorem word_bits (n a s B w : Nat) (hw : w = (n <<< s) ^^^ (a <<< B)) (hn : n < 2 ^ (B - s)) (hsB : s ≤ B) :
    (∀ p, p < s → w.testBit p = false) ∧ (∀ p, s ≤ p → p < B → w.testBit p = n.testBit (p - s)) ∧
      ∀ p, B ≤ p → w.testBit p = a.testBit (p - B) := by
  subst hw
  refine ⟨fun p hp => ?_, fun p h1 h2 => ?_, fun p hp => ?_⟩
  · rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    simp [show ¬ s ≤ p by omega, show ¬ B ≤ p by omega]
  · rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    simp [h1, show ¬ B ≤ p by omega]
  · rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega : B - s ≤ p - s)))]
    simp [hp]

/-! ## The drawn values of an opening -/

open PanZk.Zkvm.TransparentOpeningPlan (Shape Layout bitsAt skipOf)

theorem getD_map_range' {α : Type} (g : Nat → α) (n p : Nat) (d : α) (hp : p < n) : ((List.range n).map g).getD p d = g p := by
  simp [List.getD_eq_getElem?_getD, hp]

theorem getD_map' {α β : Type} (g : α → β) (l : List α) (p : Nat) (d : α) (d' : β) (hp : p < l.length) :
    (l.map g).getD p d' = g (l.getD p d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hp]
  rfl

theorem vals_len {α : Type} (S : Streams) (f : Nat → At) (n : Nat) (b : List α) (g : α → bin192.E)
    (e : valsAt bin192 S ((List.range n).map f) = b.map g) : b.length = n := by
  have := congrArg List.length e
  rw [List.length_map] at this
  rw [← this]
  simp [valsAt]

/-- The value at place `p` of places that hold a list's values. -/
theorem vals_get {α : Type} (S : Streams) (f : Nat → At) (n : Nat) (b : List α) (g : α → bin192.E) (d : α)
    (e : valsAt bin192 S ((List.range n).map f) = b.map g) (p : Nat) (hp : p < n) :
    (extAt S (f p).1 (f p).2 : bin192.E) = g (b.getD p d) := by
  have hl := vals_len S f n b g e
  have h1 := congrArg (fun l => l.getD p 0) e
  have h2 : (valsAt bin192 S ((List.range n).map f)).getD p 0 = extAt S (f p).1 (f p).2 := by
    show (((List.range n).map f).map fun q => (extAt S q.1 q.2 : bin192.E)).getD p 0 = _
    rw [List.map_map]
    exact getD_map_range' _ n p 0 hp
  exact h2.symm.trans (h1.trans (getD_map' g b p d 0 (by omega)))

/-- What is said of drawn word `i`, whose given bits are at `f`: it is zero below position `s`, and its given bits are its bits. -/
def WordBits (S : Streams) (w : Nat) (f : Nat → At) (s B : Nat) : Prop :=
  (∀ p, p < s → w.testBit p = false) ∧
    ∀ p, s ≤ p → p < B → (extAt S (f p).1 (f p).2 : bin192.E) = bitc (w.testBit p)

theorem wordBits_of (S : Streams) (w : Nat) (f : Nat → At) (s B n a : Nat) (b : List Bool) (hsB : s + n = B)
    (e : valsAt bin192 S ((List.range n).map fun p => f (s + p)) = b.map bitc) (hw : w = (natOf b <<< s) ^^^ (a <<< B)) :
    WordBits S w f s B := by
  have hl := vals_len S (fun p => f (s + p)) n b bitc e
  obtain ⟨z, m, -⟩ := word_bits (natOf b) a s B w hw (by have := natOf_lt b; rw [hl] at this; rwa [show B - s = n by omega]) (by omega)
  refine ⟨z, fun p h1 h2 => ?_⟩
  have h3 := vals_get S (fun p => f (s + p)) n b bitc false e (p - s) (by omega)
  rw [show s + (p - s) = p by omega] at h3
  rw [h3, m p h1 h2, natOf_testBit]

theorem skipOf_le (sh : Shape) (i : Nat) : skipOf sh i ≤ sh.placeBits := by
  unfold skipOf
  split
  · exact Nat.min_le_right _ _
  · exact Nat.zero_le _

/-- **What the given values of drawn value `j` of an opening are**: each of its three words is zero below the positions said to be zero
(the grinding word's), the value given for a position below the place's bits is that bit of the word, and the value given for a position
from there on has, word by word, that bit of the three words. -/
def DrawnBits (S : Streams) (sh : Shape) (L : Layout bin192) (j : Nat) : Prop :=
  WordBits S (S 1 (L.drawn + 3 * j)).toNat (L.bit (3 * j)) (skipOf sh (3 * j)) sh.placeBits ∧
  WordBits S (S 1 (L.drawn + 3 * j + 1)).toNat (L.bit (3 * j + 1)) (skipOf sh (3 * j + 1)) sh.placeBits ∧
  WordBits S (S 1 (L.drawn + 3 * j + 2)).toNat (L.bit (3 * j + 2)) (skipOf sh (3 * j + 2)) sh.placeBits ∧
  ∀ p, sh.placeBits ≤ p → p < 64 → (extAt S (L.high j p).1 (L.high j p).2 : bin192.E) =
    val3 ((S 1 (L.drawn + 3 * j)).toNat.testBit p, (S 1 (L.drawn + 3 * j + 1)).toNat.testBit p,
      (S 1 (L.drawn + 3 * j + 2)).toNat.testBit p)

/-- **The given bits of a drawn value are the bits of its three words**, where `BitsOk` holds of it. -/
theorem bitsAt_meaning (S : Streams) (sh : Shape) (L : Layout bin192) (j : Nat) (hB : sh.placeBits < 64)
    (h : BitsOk S (bitsAt sh L j)) : DrawnBits S sh L j := by
  have s0 := skipOf_le sh (3 * j)
  have s1 := skipOf_le sh (3 * j + 1)
  have s2 := skipOf_le sh (3 * j + 2)
  obtain ⟨b0, b1, b2, hs, e0, e1, e2, eh, w0, w1, w2⟩ := bitsOk_words S (bitsAt sh L j)
    ((List.range (sh.placeBits - skipOf sh (3 * j))).map fun p => L.bit (3 * j) (skipOf sh (3 * j) + p))
    ((List.range (sh.placeBits - skipOf sh (3 * j + 1))).map fun p => L.bit (3 * j + 1) (skipOf sh (3 * j + 1) + p))
    ((List.range (sh.placeBits - skipOf sh (3 * j + 2))).map fun p => L.bit (3 * j + 2) (skipOf sh (3 * j + 2) + p))
    (skipOf sh (3 * j)) (skipOf sh (3 * j + 1)) (skipOf sh (3 * j + 2)) sh.placeBits rfl rfl rfl rfl
    (by rw [List.length_map, List.length_range]; omega) (by rw [List.length_map, List.length_range]; omega)
    (by rw [List.length_map, List.length_range]; omega)
    (by show sh.placeBits + ((List.range (64 - sh.placeBits)).map fun p => L.high j (sh.placeBits + p)).length = 64
        rw [List.length_map, List.length_range]; omega) hB h
  refine ⟨wordBits_of S _ _ _ _ _ _ b0 (by omega) e0 w0, wordBits_of S _ _ _ _ _ _ b1 (by omega) e1 w1,
    wordBits_of S _ _ _ _ _ _ b2 (by omega) e2 w2, fun p h1 h2 => ?_⟩
  have eh' : valsAt bin192 S ((List.range (64 - sh.placeBits)).map fun p => L.high j (sh.placeBits + p)) = hs.map val3 := eh
  have h3 := vals_get S (fun p => L.high j (sh.placeBits + p)) _ hs val3 (false, false, false) eh' (p - sh.placeBits) (by omega)
  have hl := vals_len S (fun p => L.high j (sh.placeBits + p)) _ hs val3 eh'
  rw [show sh.placeBits + (p - sh.placeBits) = p by omega] at h3
  have top : ∀ (f : Bool × Bool × Bool → Bool) (w b s : Nat), w = (b <<< s) ^^^ (natOf (hs.map f) <<< sh.placeBits) →
      b < 2 ^ (sh.placeBits - s) → s ≤ sh.placeBits → w.testBit p = f (hs.getD (p - sh.placeBits) (false, false, false)) :=
    fun f w b s hw hb hs' => by
      rw [(word_bits b _ s sh.placeBits w hw hb hs').2.2 p h1, natOf_testBit, getD_map' f hs _ (false, false, false) false (by omega)]
  have lt : ∀ {n : Nat} (b : List Bool) (s : Nat), b.length = n → s + n = sh.placeBits → natOf b < 2 ^ (sh.placeBits - s) :=
    fun b s hb hs' => by have := natOf_lt b; rwa [show sh.placeBits - s = b.length by omega]
  have n0 := vals_len S (fun p => L.bit (3 * j) (skipOf sh (3 * j) + p)) _ b0 bitc e0
  have n1 := vals_len S (fun p => L.bit (3 * j + 1) (skipOf sh (3 * j + 1) + p)) _ b1 bitc e1
  have n2 := vals_len S (fun p => L.bit (3 * j + 2) (skipOf sh (3 * j + 2) + p)) _ b2 bitc e2
  have t0 := top (·.1) (S 1 (L.drawn + 3 * j)).toNat _ _ w0 (lt b0 _ n0 (by omega)) s0
  have t1 := top (·.2.1) (S 1 (L.drawn + 3 * j + 1)).toNat _ _ w1 (lt b1 _ n1 (by omega)) s1
  have t2 := top (·.2.2) (S 1 (L.drawn + 3 * j + 2)).toNat _ _ w2 (lt b2 _ n2 (by omega)) s2
  rw [h3, t0, t1, t2]

theorem allBitsOk_mem {S : Streams} : ∀ (ts : List (BitsAt bin192)), AllBitsOk S ts → ∀ t, t ∈ ts → BitsOk S t
  | [], _, _, ht => absurd ht List.not_mem_nil
  | t :: ts, h, u, hu => by
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h.1
    · exact allBitsOk_mem ts h.2 u hu

/-- **Every drawn value an opening takes apart is its given bits**: of the data `TransparentOpeningPlan.rest` makes for a shape whose places
have fewer than 64 bits. -/
theorem rest_bits (S : Streams) (sh : Shape) (L : Layout bin192) (tc : List (List bin192.E)) (colS colAt : Nat) (hB : sh.placeBits < 64)
    (h : AllBitsOk S (TransparentOpeningPlan.rest sh L tc colS colAt).bits) (j : Nat) (hj : j < (sh.queries + 3) / 3) :
    DrawnBits S sh L j :=
  bitsAt_meaning S sh L j hB (allBitsOk_mem _ h _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))

#assert_std_axioms bool_cases gf8_cases mul_two_pow chain_val3 natOf_testBit bitsOk_words word_bits bitsAt_meaning rest_bits

end PanZk.Zkvm.TransparentOpeningBitsMeaning
