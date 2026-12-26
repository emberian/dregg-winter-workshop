-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabField
import Dreggference.Evm.P3WideField
import Dsig.BinField.GF64Spread

/-!
# `KeccakSlabField.fExtMul` multiplies in `GF(2^192)`: the arithmetic

The contract keeps an element of `P3GateField.F = GF(2^64)[Y] / (Y^3 + Y + 1)` in one word, its three coefficients in 64 bits
each (`rep`), and multiplies with the integer `MUL`. Bits of a factor are split into five classes by their position modulo
5 in a 128-bit slot. In a product of two classes at most 13 bit pairs meet at a position, 26 where a high slot adds two
products, so base 32 digits hold the counts without carry and their parities are the carry-less product's bits
(`Digits`, `class_product`). `slot_product`: the grouped form that the bytecode computes is the carry-less product of the
slots.

A product takes three sets of slots. A set reads only the low 64 bits of each slot (`slotWord_lanes`), so its operands are the
two words themselves for `(a0, a2) (b0, b2)`, and each word turned by a limb, one way or the other (`turn`), for
`(a1, a0) (b1, b0)` and `(a2, a1) (b2, b1)`. The six slots are the coefficients of `a(Y) b(Y)`, the one of `Y^2` in two parts;
`low01` and `low2` fold them by `Y^3 = Y + 1`, two coefficients to a word. `lanes`: the two-lane fold is `reduce128` on each
lane. `mulWord_rep`: on two elements' words the whole computation gives the word of their product.
-/

namespace Dreggference.Evm.KeccakSlab.Mul
open Dreggference.Evm.KeccakSlab
open Dsig.BinField (GF2_64)
open Dsig.BinField.GF64 (reduce128 rmul mask64 clmul_xor_left clmul_xor_right clmul_two_pow reduce128_xor clmul_zero split_top)
set_option autoImplicit false

local notation "cl" => Dsig.BinField.GF64.clmul

/-! ## Base 32 digits -/

def dig : Nat → Nat → Nat
  | 0, z => z % 32
  | k + 1, z => dig k (z / 32)

theorem dig_add : ∀ (k X Y : Nat), (∀ j, dig j X + dig j Y < 32) → dig k (X + Y) = dig k X + dig k Y
  | 0, X, Y, h => by have := h 0; simp only [dig] at *; omega
  | k + 1, X, Y, h => by
    have h0 := h 0
    simp only [dig] at h0 ⊢
    rw [show (X + Y) / 32 = X / 32 + Y / 32 by omega]
    exact dig_add k _ _ fun j => h (j + 1)

theorem testBit_dig (z : Nat) : ∀ k, z.testBit (5 * k) = decide (dig k z % 2 = 1) := by
  intro k
  induction k generalizing z with
  | zero => rw [Nat.mul_zero, Nat.testBit_zero, dig, decide_eq_decide]; omega
  | succ k ih =>
    rw [dig, ← ih, show 5 * (k + 1) = 5 * k + 5 by omega, ← Nat.testBit_div_two_pow]

theorem dig_zero : ∀ k, dig k 0 = 0
  | 0 => rfl
  | k + 1 => dig_zero k

theorem dig_le_one (z : Nat) (hz : ∀ m, z.testBit m = true → m % 5 = 0) : ∀ k, dig k z ≤ 1 := by
  intro k
  induction k generalizing z with
  | zero =>
    simp only [dig]
    have b : ∀ m, 1 ≤ m → m < 5 → z.testBit m = false := fun m h1 h2 => by
      cases h : z.testBit m
      · rfl
      · have := hz m h; omega
    have e : z % 32 = z % 2 := by
      apply Nat.eq_of_testBit_eq; intro m
      rw [show (32 : Nat) = 2 ^ 5 from rfl, Nat.testBit_mod_two_pow, show z % 2 = z % 2 ^ 1 from rfl, Nat.testBit_mod_two_pow]
      by_cases h0 : m < 1
      · simp [h0, show m < 5 by omega]
      · by_cases h5 : m < 5
        · simp [h0, h5, b m (by omega) h5]
        · simp [h0, h5]
    omega
  | succ k ih =>
    simp only [dig]
    refine ih _ fun m hm => ?_
    rw [show (32 : Nat) = 2 ^ 5 from rfl, Nat.testBit_div_two_pow] at hm
    have := hz _ hm; omega

/-- `z` is `2^e` times a number whose base 32 digits are at most `n`, and its bits at the positions `5 k + e` are those of `q`. -/
structure Digits (e n z q : Nat) : Prop where
  dvd : z = 2 ^ e * (z / 2 ^ e)
  le : ∀ k, dig k (z / 2 ^ e) ≤ n
  bit : ∀ k, z.testBit (5 * k + e) = q.testBit (5 * k + e)

theorem Digits.zero (e n : Nat) : Digits e n 0 0 := ⟨by simp, fun k => by rw [Nat.zero_div, dig_zero]; omega, fun _ => rfl⟩

theorem Digits.mono {e n n' z q : Nat} (h : Digits e n z q) (hn : n ≤ n') : Digits e n' z q := ⟨h.dvd, fun k => Nat.le_trans (h.le k) hn, h.bit⟩

theorem Digits.add {e n m z w q r : Nat} (h : Digits e n z q) (g : Digits e m w r) (hs : n + m < 32) : Digits e (n + m) (z + w) (q ^^^ r) := by
  have hp := Nat.two_pow_pos e
  have q1 : (z + w) / 2 ^ e = z / 2 ^ e + w / 2 ^ e := by
    conv => lhs; rw [h.dvd, g.dvd, ← Nat.mul_add]
    exact Nat.mul_div_cancel_left _ hp
  have da : ∀ k, dig k (z / 2 ^ e + w / 2 ^ e) = dig k (z / 2 ^ e) + dig k (w / 2 ^ e) := fun k =>
    dig_add k _ _ fun j => by have := h.le j; have := g.le j; omega
  refine ⟨by rw [q1, Nat.mul_add, ← h.dvd, ← g.dvd], fun k => by rw [q1, da]; exact Nat.add_le_add (h.le k) (g.le k), fun k => ?_⟩
  have b : ∀ x, x.testBit (5 * k + e) = (x / 2 ^ e).testBit (5 * k) := fun x => (Nat.testBit_div_two_pow ..).symm
  rw [Nat.testBit_xor, ← h.bit, ← g.bit, b, b, b, q1, testBit_dig, testBit_dig, testBit_dig, da]
  rcases Nat.mod_two_eq_zero_or_one (dig k (z / 2 ^ e)) with hx | hx <;> rcases Nat.mod_two_eq_zero_or_one (dig k (w / 2 ^ e)) with hy | hy <;>
    simp [Nat.add_mod, hx, hy]

/-- A number with bits only at the positions of class `e`. -/
theorem Digits.sparse {e z : Nat} (he : e < 5) (hz : ∀ m, z.testBit m = true → m % 5 = e) : Digits e 1 z z := by
  refine ⟨?_, dig_le_one _ fun m hm => ?_, fun _ => rfl⟩
  · have : z % 2 ^ e = 0 := by
      apply Nat.eq_of_testBit_eq; intro m
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases h : m < e
      · cases hb : z.testBit m
        · simp
        · have := hz m hb; omega
      · simp [h]
    have := Nat.div_add_mod z (2 ^ e); omega
  · rw [Nat.testBit_div_two_pow] at hm
    have := hz _ hm; omega

/-! ## A product of two classes -/

/-- The positions below 64 of class `c`. -/
def cls (c : Nat) : Nat := classMask 5 64 c

theorem testBit_cls : ∀ c : Fin 5, ∀ m : Fin 64, (cls c.val).testBit m.val = decide (m.val % 5 = c.val) := by decide +kernel
theorem cls_lt : ∀ c : Fin 5, cls c.val < 2 ^ 64 := by decide +kernel
theorem cls_all : cls 0 ^^^ cls 1 ^^^ cls 2 ^^^ cls 3 ^^^ cls 4 = mask64 := by decide +kernel

theorem cls_bit {a c : Nat} (hc : c < 5) {m : Nat} (h : (a &&& cls c).testBit m = true) : m % 5 = c ∧ m < 64 := by
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  have hm : m < 64 := by
    by_cases q : m < 64
    · exact q
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (cls_lt ⟨c, hc⟩) (Nat.pow_le_pow_right (by decide) (by omega)))] at h; simp at h
  have := h.2
  rw [testBit_cls ⟨c, hc⟩ ⟨m, hm⟩] at this
  exact ⟨by simpa using this, hm⟩

theorem class_product {a b c d : Nat} (hc : c < 5) (hd : d < 5) :
    Digits ((c + d) % 5) 13 ((a &&& cls c) * (b &&& cls d)) (cl (a &&& cls c) (b &&& cls d)) ∧
      ∀ m, (cl (a &&& cls c) (b &&& cls d)).testBit m = true → m % 5 = (c + d) % 5 := by
  let A := a &&& cls c
  let B := b &&& cls d
  have hB : B < 2 ^ 64 := Nat.and_lt_two_pow _ (cls_lt ⟨d, hd⟩)
  have key : ∀ n, n ≤ 64 → Digits ((c + d) % 5) ((n + 4 - d) / 5) (A * (B % 2 ^ n)) (cl A (B % 2 ^ n)) ∧
      ∀ m, (cl A (B % 2 ^ n)).testBit m = true → m % 5 = (c + d) % 5 := by
    intro n
    induction n with
    | zero => intro _; rw [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, clmul_zero]; exact ⟨.zero _ _, fun m h => by simp at h⟩
    | succ n ih =>
      intro hn
      obtain ⟨ih, ihb⟩ := ih (by omega)
      have hs := split_top (n := n) (b := B % 2 ^ (n + 1)) (Nat.mod_lt _ (Nat.two_pow_pos _))
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ n)), Nat.testBit_mod_two_pow, show decide (n < n + 1) = true by simp, Bool.true_and] at hs
      cases hb : B.testBit n
      · rw [hb] at hs
        simp only [Bool.false_eq_true, ite_false, Nat.xor_zero] at hs
        rw [hs]; exact ⟨ih.mono (by omega), ihb⟩
      · rw [hb] at hs
        simp only [ite_true] at hs
        have hcl := (cls_bit hd hb).1
        have hadd : B % 2 ^ (n + 1) = B % 2 ^ n + 2 ^ n := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hb
          rw [Nat.mod_pow_succ, hb, Nat.mul_one]
        have bits : ∀ m, (A <<< n).testBit m = true → m % 5 = (c + d) % 5 := fun m hm => by
          rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hm
          have h1 := (cls_bit hc hm.2).1
          have h2 : n ≤ m := by simpa using hm.1
          omega
        have one : Digits ((c + d) % 5) 1 (A * 2 ^ n) (A <<< n) := by
          rw [← Nat.shiftLeft_eq]
          exact .sparse (Nat.mod_lt _ (by decide)) bits
        have s := ih.add one (by omega)
        have e : cl A (B % 2 ^ (n + 1)) = cl A (B % 2 ^ n) ^^^ A <<< n := by rw [hs, clmul_xor_right, clmul_two_pow A (by omega)]
        rw [← Nat.mul_add, ← hadd, ← e] at s
        refine ⟨s.mono (by omega), fun m hm => ?_⟩
        rw [e, Nat.testBit_xor] at hm
        cases h : (cl A (B % 2 ^ n)).testBit m
        · rw [h, Bool.false_xor] at hm; exact bits m hm
        · exact ihb m h
  have := key 64 (Nat.le_refl _)
  rw [Nat.mod_eq_of_lt hB] at this
  exact ⟨this.1.mono (by omega), this.2⟩

/-! ## The slot product -/

theorem clmul_lt {a b : Nat} (ha : a < 2 ^ 64) : cl a b < 2 ^ 127 := by
  have key : ∀ b, b < 2 ^ 64 → cl a b < 2 ^ 127 := by
    have k : ∀ n, n ≤ 64 → ∀ b, b < 2 ^ n → cl a b < 2 ^ 127 := by
      intro n
      induction n with
      | zero => intro _ b hb; rw [show b = 0 by simpa using hb, clmul_zero]; decide
      | succ n ih =>
        intro hn b hb
        rw [split_top hb, clmul_xor_right]
        refine Nat.xor_lt_two_pow (ih (by omega) _ (Nat.mod_lt _ (Nat.two_pow_pos _))) ?_
        split
        · rw [clmul_two_pow a (by omega), Nat.shiftLeft_eq]
          calc a * 2 ^ n < 2 ^ 64 * 2 ^ n := Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos _)
            _ = 2 ^ (64 + n) := (Nat.pow_add ..).symm
            _ ≤ 2 ^ 127 := Nat.pow_le_pow_right (by decide) (by omega)
        · rw [clmul_zero]; decide
    exact k 64 (Nat.le_refl _)
  have low : cl a b = cl a (b % 2 ^ 64) := by
    have hz : ∀ n i acc, i + n ≤ 64 → Dsig.BinField.GF64.clmulLoop a b n i acc = Dsig.BinField.GF64.clmulLoop a (b % 2 ^ 64) n i acc := by
      intro n
      induction n with
      | zero => intro _ _ _; rfl
      | succ n ih =>
        intro i acc h
        have e : ((b >>> i) &&& 1 = 1) ↔ ((b % 2 ^ 64) >>> i) &&& 1 = 1 := by
          have q : ∀ x : Nat, ((x >>> i) &&& 1 = 1) ↔ x.testBit i = true := fun x => by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]; simp
          rw [q, q, Nat.testBit_mod_two_pow, show decide (i < 64) = true by simp; omega, Bool.true_and]
        simp only [Dsig.BinField.GF64.clmulLoop]
        rw [ih (i + 1) _ (by omega)]
        simp only [e]
    exact hz 64 0 0 (by decide)
  rw [low]; exact key _ (Nat.mod_lt _ (by decide))

theorem split_classes {a : Nat} (ha : a < 2 ^ 64) : a = (a &&& cls 0) ^^^ (a &&& cls 1) ^^^ (a &&& cls 2) ^^^ (a &&& cls 3) ^^^ (a &&& cls 4) := by
  simp only [← Nat.and_xor_distrib_left]
  rw [cls_all, show mask64 = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]

/-- The class of `d` that meets class `c` in class `e`. -/
def mate (e c : Nat) : Nat := (e + 5 - c) % 5

/-- **A position's bit of the carry-less product** comes from the five class pairs that meet there. -/
theorem classes_bit {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (p : Nat) :
    (cl a b).testBit p = ((cl (a &&& cls 0) (b &&& cls (mate (p % 5) 0))).testBit p ^^ (cl (a &&& cls 1) (b &&& cls (mate (p % 5) 1))).testBit p ^^
      (cl (a &&& cls 2) (b &&& cls (mate (p % 5) 2))).testBit p ^^ (cl (a &&& cls 3) (b &&& cls (mate (p % 5) 3))).testBit p ^^
      (cl (a &&& cls 4) (b &&& cls (mate (p % 5) 4))).testBit p) := by
  have off : ∀ {c d : Nat}, c < 5 → d < 5 → (c + d) % 5 ≠ p % 5 → (cl (a &&& cls c) (b &&& cls d)).testBit p = false := by
    intro c d hc hd hne
    cases h : (cl (a &&& cls c) (b &&& cls d)).testBit p
    · rfl
    · exact absurd ((class_product hc hd).2 p h).symm hne
  have hp : p % 5 < 5 := Nat.mod_lt _ (by decide)
  have row : ∀ c, c < 5 → (cl (a &&& cls c) b).testBit p = (cl (a &&& cls c) (b &&& cls (mate (p % 5) c))).testBit p := by
    intro c hc
    have e := congrArg (fun x => (cl (a &&& cls c) x).testBit p) (split_classes hb)
    simp only [clmul_xor_right, Nat.testBit_xor] at e
    rw [e]
    have m : mate (p % 5) c < 5 := Nat.mod_lt _ (by decide)
    have r : mate (p % 5) c = 0 ∨ mate (p % 5) c = 1 ∨ mate (p % 5) c = 2 ∨ mate (p % 5) c = 3 ∨ mate (p % 5) c = 4 := by omega
    unfold mate at r m ⊢
    rcases r with r | r | r | r | r <;> rw [r]
    · rw [off hc (d := 1) (by decide) (by omega), off hc (d := 2) (by decide) (by omega), off hc (d := 3) (by decide) (by omega), off hc (d := 4) (by decide) (by omega)]; simp
    · rw [off hc (d := 0) (by decide) (by omega), off hc (d := 2) (by decide) (by omega), off hc (d := 3) (by decide) (by omega), off hc (d := 4) (by decide) (by omega)]; simp
    · rw [off hc (d := 0) (by decide) (by omega), off hc (d := 1) (by decide) (by omega), off hc (d := 3) (by decide) (by omega), off hc (d := 4) (by decide) (by omega)]; simp
    · rw [off hc (d := 0) (by decide) (by omega), off hc (d := 1) (by decide) (by omega), off hc (d := 2) (by decide) (by omega), off hc (d := 4) (by decide) (by omega)]; simp
    · rw [off hc (d := 0) (by decide) (by omega), off hc (d := 1) (by decide) (by omega), off hc (d := 2) (by decide) (by omega), off hc (d := 3) (by decide) (by omega)]; simp
  have e := congrArg (fun x => (cl x b).testBit p) (split_classes ha)
  simp only [clmul_xor_left, Nat.testBit_xor] at e
  rw [e, row 0 (by decide), row 1 (by decide), row 2 (by decide), row 3 (by decide), row 4 (by decide)]

/-- The product of class `c` of `x` and the class of `y` that meets it in output class `e`. -/
def part (x y e c : Nat) : Nat := ((maskW ((e + 5 - c) % 5) &&& y) * (maskW c &&& x)) % 2 ^ 256

/-- One output class before its mask. -/
def group (x y e : Nat) : Nat := part x y e 4 ^^^ (part x y e 3 ^^^ (part x y e 2 ^^^ (part x y e 1 ^^^ part x y e 0)))

/-- **What `setCode` leaves** for the words `x` and `y`. -/
def slotWord (x y : Nat) : Nat :=
  (prodW 4 &&& group x y 4) ^^^ ((prodW 3 &&& group x y 3) ^^^ ((prodW 2 &&& group x y 2) ^^^ ((prodW 1 &&& group x y 1) ^^^ (prodW 0 &&& group x y 0))))

theorem mask_lanes {c : Nat} (hc : c < 5) (v : Nat) : maskW c &&& (lanesM64 &&& v) = maskW c &&& v := by
  have m : ∀ c : Fin 5, maskW c.val &&& lanesM64 = maskW c.val := by decide +kernel
  rw [← Nat.and_assoc, m ⟨c, hc⟩]

theorem part_lanes {c : Nat} (hc : c < 5) (x y e : Nat) : part (lanesM64 &&& x) (lanesM64 &&& y) e c = part x y e c := by
  unfold part; rw [mask_lanes (Nat.mod_lt _ (by decide)), mask_lanes hc]

/-- A set reads the low halves of the slots. -/
theorem slotWord_lanes (x y : Nat) : slotWord (lanesM64 &&& x) (lanesM64 &&& y) = slotWord x y := by
  simp only [slotWord, group, part_lanes (show 0 < 5 by decide), part_lanes (show 1 < 5 by decide), part_lanes (show 2 < 5 by decide),
    part_lanes (show 3 < 5 by decide), part_lanes (show 4 < 5 by decide)]

/-- Two 64-bit numbers in the low halves of the word's slots. -/
def two (a b : Nat) : Nat := a + 2 ^ 128 * b

theorem testBit_two {a : Nat} (ha : a < 2 ^ 128) (b p : Nat) : (two a b).testBit p = if p < 128 then a.testBit p else b.testBit (p - 128) := by
  unfold two; rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ ha]

theorem two_mask {a b c : Nat} (hc : c < 5) (ha : a < 2 ^ 64) : two a b &&& maskW c = two (a &&& cls c) (b &&& cls c) := by
  have hm : maskW c = two (cls c) (cls c) := by
    have : ∀ c : Fin 5, maskW c.val = two (cls c.val) (cls c.val) := by decide +kernel
    exact this ⟨c, hc⟩
  have h1 : a < 2 ^ 128 := Nat.lt_trans ha (by decide)
  have h2 : cls c < 2 ^ 128 := Nat.lt_trans (cls_lt ⟨c, hc⟩) (by decide)
  apply Nat.eq_of_testBit_eq; intro p
  rw [hm, Nat.testBit_and, testBit_two h1, testBit_two h2, testBit_two (Nat.lt_of_le_of_lt Nat.and_le_left h1)]
  split <;> rw [Nat.testBit_and]

/-- Bits of one of the five products of a group, in the group's class. -/
theorem product_bit {a0 a1 b0 b1 c e p : Nat} (hc : c < 5) (he : e < 5) (h0 : a0 < 2 ^ 64) (g0 : b0 < 2 ^ 64) (hp : p < 256)
    (hpe : (if p < 128 then p else p - 128) % 5 = e) :
    (part (two a0 a1) (two b0 b1) e c).testBit p =
      if p < 128 then (cl (a0 &&& cls c) (b0 &&& cls (mate e c))).testBit p
      else (cl (a0 &&& cls c) (b1 &&& cls (mate e c))).testBit (p - 128) ^^ (cl (a1 &&& cls c) (b0 &&& cls (mate e c))).testBit (p - 128) := by
  have hd : (e + 5 - c) % 5 < 5 := Nat.mod_lt _ (by decide)
  have hcd : (c + (e + 5 - c) % 5) % 5 = e := by omega
  unfold part
  rw [Nat.and_comm (maskW ((e + 5 - c) % 5)), Nat.and_comm (maskW c), two_mask hd g0, two_mask hc h0]
  show _ = if p < 128 then (cl (a0 &&& cls c) (b0 &&& cls ((e + 5 - c) % 5))).testBit p else _
  unfold mate
  generalize (e + 5 - c) % 5 = d at *
  have p1 := (class_product (a := a0) (b := b0) hc hd).1
  have p2 := (class_product (a := a0) (b := b1) hc hd).1
  have p3 := (class_product (a := a1) (b := b0) hc hd).1
  have lt : ∀ x k : Nat, k < 5 → x &&& cls k < 2 ^ 64 := fun x k hk => Nat.and_lt_two_pow _ (cls_lt ⟨k, hk⟩)
  have small : (a0 &&& cls c) * (b0 &&& cls d) < 2 ^ 128 := by
    have := Nat.mul_lt_mul'' (lt a0 c hc) (lt b0 d hd); rwa [← Nat.pow_add] at this
  rw [hcd] at p1 p2 p3
  generalize a0 &&& cls c = A0 at *
  generalize a1 &&& cls c = A1 at *
  generalize b0 &&& cls d = B0 at *
  generalize b1 &&& cls d = B1 at *
  have e1 : two B0 B1 * two A0 A1 = two (A0 * B0) (A0 * B1 + A1 * B0 + 2 ^ 128 * (A1 * B1)) := by
    unfold two
    generalize 2 ^ 128 = q
    simp only [Nat.add_mul, Nat.mul_add]
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]; omega
  rw [e1, Nat.testBit_mod_two_pow, show decide (p < 256) = true by simpa using hp, Bool.true_and, testBit_two small]
  split
  · next h =>
    rw [ite_eq_left h] at hpe
    have := p1.bit (p / 5)
    rwa [show 5 * (p / 5) + e = p by omega] at this
  · next h =>
    rw [ite_eq_right h] at hpe
    have := (p2.add p3 (by decide)).bit ((p - 128) / 5)
    rw [show 5 * ((p - 128) / 5) + e = p - 128 by omega, Nat.testBit_xor] at this
    rw [← this]
    have r : ∀ x y : Nat, (x + 2 ^ 128 * y).testBit (p - 128) = x.testBit (p - 128) := fun x y => by
      have m := congrArg (fun z => z.testBit (p - 128)) (Nat.add_mul_mod_self_left x (2 ^ 128) y)
      simpa only [Nat.testBit_mod_two_pow, show decide (p - 128 < 128) = true by simp; omega, Bool.true_and] using m
    exact r _ _

theorem prodW_bit : ∀ e : Fin 5, ∀ p : Fin 256, (prodW e.val).testBit p.val = decide ((if p.val < 128 then p.val else p.val - 128) % 5 = e.val) := by
  decide +kernel
theorem prodW_lt : ∀ e : Fin 5, prodW e.val < 2 ^ 256 := by decide +kernel

theorem bool5 (a b c d e : Bool) : (e ^^ (d ^^ (c ^^ (b ^^ a)))) = (a ^^ b ^^ c ^^ d ^^ e) := by
  revert a b c d e; decide
theorem bool10 (a b c d e f g h i j : Bool) : ((e ^^ j) ^^ ((d ^^ i) ^^ ((c ^^ h) ^^ ((b ^^ g) ^^ (a ^^ f))))) =
    ((a ^^ b ^^ c ^^ d ^^ e) ^^ (f ^^ g ^^ h ^^ i ^^ j)) := by
  revert a b c d e f g h i j; decide +kernel
theorem nat4 (a b c d : Nat) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by ac_rfl

theorem group_bit {a0 a1 b0 b1 e p : Nat} (he : e < 5) (h0 : a0 < 2 ^ 64) (h1 : a1 < 2 ^ 64) (g0 : b0 < 2 ^ 64) (g1 : b1 < 2 ^ 64) (hp : p < 256)
    (hpe : (if p < 128 then p else p - 128) % 5 = e) : (group (two a0 a1) (two b0 b1) e).testBit p = (two (cl a0 b0) (cl a0 b1 ^^^ cl a1 b0)).testBit p := by
  have t := fun c (hc : c < 5) => product_bit (a1 := a1) (b1 := b1) hc he h0 g0 hp hpe
  simp only [group, Nat.testBit_xor,
    t 0 (by decide), t 1 (by decide), t 2 (by decide), t 3 (by decide), t 4 (by decide), testBit_two (Nat.lt_trans (clmul_lt h0) (show 2 ^ 127 < 2 ^ 128 by decide))]
  by_cases h : p < 128
  · simp only [h, ite_true] at hpe ⊢
    rw [classes_bit h0 g0, hpe]
    exact bool5 _ _ _ _ _
  · simp only [h, ite_false] at hpe ⊢
    rw [classes_bit h0 g1, classes_bit h1 g0, hpe]
    exact bool10 _ _ _ _ _ _ _ _ _ _

theorem slotWord_lt (x y : Nat) : slotWord x y < 2 ^ 256 := by
  have m := fun e (he : e < 5) g => Nat.lt_of_le_of_lt (Nat.and_le_left (n := prodW e) (m := g)) (prodW_lt ⟨e, he⟩)
  exact Nat.xor_lt_two_pow (m 4 (by decide) _) (Nat.xor_lt_two_pow (m 3 (by decide) _) (Nat.xor_lt_two_pow (m 2 (by decide) _) (Nat.xor_lt_two_pow (m 1 (by decide) _)
    (m 0 (by decide) _))))

theorem two_lt {a b : Nat} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) : two a b < 2 ^ 256 := by unfold two; omega

/-- **The slot product is the carry-less product of the slots**: `x0 y0` in the low one, `x0 y1 + x1 y0` in the high one. -/
theorem slot_product {a0 a1 b0 b1 : Nat} (h0 : a0 < 2 ^ 64) (h1 : a1 < 2 ^ 64) (g0 : b0 < 2 ^ 64) (g1 : b1 < 2 ^ 64) :
    slotWord (two a0 a1) (two b0 b1) = two (cl a0 b0) (cl a0 b1 ^^^ cl a1 b0) := by
  have wide : ∀ {a b : Nat}, a < 2 ^ 64 → cl a b < 2 ^ 128 := fun h => Nat.lt_trans (clmul_lt h) (by decide)
  apply Nat.eq_of_testBit_eq; intro p
  by_cases hp : p < 256
  · have hc : (if p < 128 then p else p - 128) % 5 < 5 := Nat.mod_lt _ (by decide)
    have g := group_bit hc h0 h1 g0 g1 hp rfl
    have m := fun e (he : e < 5) => prodW_bit ⟨e, he⟩ ⟨p, hp⟩
    simp only at m
    simp only [slotWord, Nat.testBit_xor, Nat.testBit_and,
      m 0 (by decide), m 1 (by decide), m 2 (by decide), m 3 (by decide), m 4 (by decide)]
    rw [← g]
    have r : ∀ q, q < 5 → q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := fun q hq => by omega
    generalize (if p < 128 then p else p - 128) % 5 = q at *
    rcases r q hc with rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (slotWord_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (two_lt (wide h0) (Nat.xor_lt_two_pow (wide h0) (wide h1))) (Nat.pow_le_pow_right (by decide) (by omega)))]

/-! ## The fold -/

/-- `x (X^4 + X^3 + X + 1)` in each lane. -/
def spread (x : Nat) : Nat := ((x <<< 1) % 2 ^ 256 ^^^ ((x <<< 3) % 2 ^ 256 ^^^ (x <<< 4) % 2 ^ 256)) ^^^ x

/-- **What `red2Code` leaves** for the word `t`. -/
def redLanes (t : Nat) : Nat :=
  let y := spread (lanesM64 &&& (t >>> 64))
  (lanesM64 &&& t) ^^^ ((lanesM64 &&& y) ^^^ spread (lanesM4 &&& (y >>> 64)))

theorem spread_lt {x : Nat} (h : x < 2 ^ 256) : spread x < 2 ^ 256 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))) h

theorem redLanes_lt (t : Nat) : redLanes t < 2 ^ 256 := by
  have m : ∀ v, lanesM64 &&& v < 2 ^ 256 := fun v => Nat.lt_of_le_of_lt Nat.and_le_left (by decide +kernel)
  exact Nat.xor_lt_two_pow (m _) (Nat.xor_lt_two_pow (m _) (spread_lt (Nat.lt_of_le_of_lt Nat.and_le_left (by decide +kernel))))

/-- Two `xor`-linear maps that agree on the powers of two below `2^N` agree below `2^N`. -/
theorem lin_ext {f g : Nat → Nat} (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y) (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y) :
    ∀ N, (∀ i, i < N → f (2 ^ i) = g (2 ^ i)) → ∀ a, a < 2 ^ N → f a = g a
  | 0, _, a, ha => by
    rw [show a = 0 by simpa using ha]
    have z : ∀ h : Nat → Nat, (∀ x y, h (x ^^^ y) = h x ^^^ h y) → h 0 = 0 := fun h hh => by have := hh 0 0; rw [Nat.xor_self] at this; rw [this, Nat.xor_self]
    rw [z f hf, z g hg]
  | n + 1, hb, a, ha => by
    have ih := lin_ext hf hg n (fun i hi => hb i (by omega)) (a % 2 ^ n) (Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [split_top ha, hf, hg, ih]
    split
    · rw [hb n (by omega)]
    · have z : ∀ h : Nat → Nat, (∀ x y, h (x ^^^ y) = h x ^^^ h y) → h 0 = 0 := fun h hh => by have := hh 0 0; rw [Nat.xor_self] at this; rw [this, Nat.xor_self]
      rw [z f hf, z g hg]

theorem redLanes_xor (a b : Nat) : redLanes (a ^^^ b) = redLanes a ^^^ redLanes b := by
  simp only [redLanes, spread, Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_left, Nat.shiftLeft_xor_distrib, Nat.xor_mod_two_pow]
  ac_rfl

/-- **The fold reduces both lanes.** -/
theorem lanes {a b : Nat} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) : redLanes (two a b) = two (reduce128 a) (reduce128 b) := by
  have l := lin_ext (f := redLanes) (g := fun w => reduce128 (w % 2 ^ 128) ^^^ (reduce128 (w >>> 128) <<< 128)) redLanes_xor
    (fun x y => by
      show reduce128 ((x ^^^ y) % 2 ^ 128) ^^^ (reduce128 ((x ^^^ y) >>> 128) <<< 128) = _
      rw [Nat.xor_mod_two_pow, Nat.shiftRight_xor_distrib, reduce128_xor, reduce128_xor, Nat.shiftLeft_xor_distrib]
      exact nat4 _ _ _ _) 256 (fun i hi => by
        have : ∀ i : Fin 256, redLanes (2 ^ i.val) = reduce128 (2 ^ i.val % 2 ^ 128) ^^^ (reduce128 (2 ^ i.val >>> 128) <<< 128) := by decide +kernel
        exact this ⟨i, hi⟩) (two a b) (two_lt ha hb)
  rw [l]
  have e1 : two a b % 2 ^ 128 = a := by unfold two; omega
  have e2 : two a b >>> 128 = b := by rw [Nat.shiftRight_eq_div_pow]; unfold two; omega
  have r : reduce128 a < 2 ^ 128 := Nat.lt_trans (Dsig.BinField.GF64.reduce128_lt a) (by decide)
  simp only [e1, e2]
  apply Nat.eq_of_testBit_eq; intro p
  rw [testBit_two r, Nat.testBit_xor, Nat.testBit_shiftLeft]
  split
  · next h => simp [show ¬ 128 ≤ p by omega]
  · next h =>
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le r (Nat.pow_le_pow_right (by decide) (show 128 ≤ p by omega)))]
    simp [show 128 ≤ p by omega]

/-! ## The product of two words -/

/-- Three 64-bit limbs in one word. -/
def three (a b c : Nat) : Nat := a + 2 ^ 64 * (b + 2 ^ 64 * c)

theorem testBit_three {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (c p : Nat) :
    (three a b c).testBit p = if p < 64 then a.testBit p else if p < 128 then b.testBit (p - 64) else c.testBit (p - 128) := by
  unfold three
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ ha]
  split
  · rfl
  · rw [Nat.add_comm b, Nat.testBit_two_pow_mul_add _ hb]
    by_cases h : p < 128
    · simp [h, show p - 64 < 64 by omega]
    · simp [h, show ¬ p - 64 < 64 by omega, show p - 64 - 64 = p - 128 by omega]

theorem three_lt {a b c : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) : three a b c < 2 ^ 192 := by unfold three; omega

theorem high {x n p : Nat} (h : x < 2 ^ n) (hp : n ≤ p) : x.testBit p = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hp))

theorem m64_bit (p : Nat) : m64.testBit p = decide (p < 64) := Nat.testBit_two_pow_sub_one ..
theorem m128_bit (p : Nat) : m128.testBit p = decide (p < 128) := Nat.testBit_two_pow_sub_one ..

/-- What `turnCode` pushes for the word `v`. -/
def turn (v down up : Nat) : Nat := (v <<< up) % 2 ^ 256 ||| v >>> down

section
variable {a b c : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64)
include ha hb hc

theorem lanes_three : lanesM64 &&& three a b c = two a c := by
  apply Nat.eq_of_testBit_eq; intro p
  rw [testBit_two (Nat.lt_trans ha (by decide))]
  simp only [lanesM64, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, m64_bit, testBit_three ha hb]
  by_cases h1 : p < 64
  · simp [h1, show p < 128 by omega]
  · by_cases h2 : p < 128
    · simp [h1, h2, show ¬ 128 ≤ p by omega, high ha (show 64 ≤ p by omega)]
    · by_cases h3 : p < 192
      · simp [h1, h2, show 128 ≤ p by omega, show p - 128 < 64 by omega]
      · simp [h1, h2, show ¬ p - 128 < 64 by omega, high hc (show 64 ≤ p - 128 by omega)]

theorem lanes_turn_down : lanesM64 &&& turn (three a b c) 64 128 = two b a := by
  apply Nat.eq_of_testBit_eq; intro p
  rw [testBit_two (Nat.lt_trans hb (by decide))]
  simp only [turn, lanesM64, Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, m64_bit, testBit_three ha hb]
  by_cases h1 : p < 64
  · simp [h1, show p < 128 by omega, show ¬ 128 ≤ p by omega, show ¬ 64 + p < 64 by omega, show 64 + p < 128 by omega]
  · by_cases h2 : p < 128
    · simp [h1, h2, show ¬ 128 ≤ p by omega, high hb (show 64 ≤ p by omega)]
    · by_cases h3 : p < 192
      · simp [h1, h2, show 128 ≤ p by omega, show p - 128 < 64 by omega, show p < 256 by omega, show ¬ 64 + p < 64 by omega, show ¬ 64 + p < 128 by omega,
          high hc (show 64 ≤ 64 + p - 128 by omega)]
      · simp [h1, h2, show ¬ p - 128 < 64 by omega, high ha (show 64 ≤ p - 128 by omega)]

theorem lanes_turn_up : lanesM64 &&& turn (three a b c) 128 64 = two c b := by
  apply Nat.eq_of_testBit_eq; intro p
  rw [testBit_two (Nat.lt_trans hc (by decide))]
  simp only [turn, lanesM64, Nat.testBit_or, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, m64_bit, testBit_three ha hb]
  by_cases h1 : p < 64
  · simp [h1, show p < 128 by omega, show ¬ 64 ≤ p by omega, show ¬ 128 + p < 64 by omega, show ¬ 128 + p < 128 by omega]
  · by_cases h2 : p < 128
    · simp [h1, h2, show ¬ 128 ≤ p by omega, high hc (show 64 ≤ p by omega)]
    · by_cases h3 : p < 192
      · simp [h1, h2, show 128 ≤ p by omega, show 64 ≤ p by omega, show p - 128 < 64 by omega, show p < 256 by omega, show ¬ p - 64 < 64 by omega, show p - 64 < 128 by omega,
          show p - 64 - 64 = p - 128 by omega, show ¬ 128 + p < 64 by omega, show ¬ 128 + p < 128 by omega, high hc (show 64 ≤ p by omega)]
      · simp [h1, h2, show ¬ p - 128 < 64 by omega, high hb (show 64 ≤ p - 128 by omega)]

end

/-- The coefficients of `1` and `Y`, before the fold in `X`, from the sets `(a0, a2) (b0, b2)`, `(a1, a0) (b1, b0)` and `(a2, a1) (b2, b1)`. -/
def low01 (sc sa sb : Nat) : Nat := (m128 &&& sc) ^^^ ((sb >>> 128) ^^^ ((m128 <<< 128) &&& (sa ^^^ (sb ^^^ (sb <<< 128) % 2 ^ 256))))
/-- The coefficient of `Y^2`, before the fold in `X`. -/
def low2 (sc sa sb : Nat) : Nat := (m128 &&& (sa ^^^ sb)) ^^^ (sc >>> 128)
/-- The packed word from the lanes `(r0, r1)` and `(r2, 0)`. -/
def pack (r q : Nat) : Nat := (q <<< 128) % 2 ^ 256 ||| ((m64 &&& r) ||| r >>> 64)

/-- What `mulCode` makes of its three sets. -/
def join (sc sa sb : Nat) : Nat := pack (redLanes (low01 sc sa sb)) (redLanes (low2 sc sa sb))

/-- **What `fExtMul` stores at `rER`**, for the words at `rEA` and `rEB`. -/
def mulWord (a b : Nat) : Nat := join (slotWord a b) (slotWord (turn a 64 128) (turn b 64 128)) (slotWord (turn a 128 64) (turn b 128 64))

theorem mulWord_lt (a b : Nat) : mulWord a b < 2 ^ 256 :=
  Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_left (by decide))
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (redLanes_lt _)))

theorem two_xor {a b c d : Nat} (ha : a < 2 ^ 128) (hc : c < 2 ^ 128) : two a b ^^^ two c d = two (a ^^^ c) (b ^^^ d) := by
  apply Nat.eq_of_testBit_eq; intro p
  rw [Nat.testBit_xor, testBit_two ha, testBit_two hc, testBit_two (Nat.xor_lt_two_pow ha hc)]
  split <;> rw [Nat.testBit_xor]

theorem two_zero (a : Nat) : two a 0 = a := by unfold two; omega
theorem xor_two {a c : Nat} (d : Nat) (ha : a < 2 ^ 128) (hc : c < 2 ^ 128) : a ^^^ two c d = two (a ^^^ c) d := by
  have := two_xor (b := 0) (d := d) ha hc
  rwa [two_zero, Nat.zero_xor] at this

theorem two_low {a b : Nat} (ha : a < 2 ^ 128) : m128 &&& two a b = a := by
  rw [Nat.and_comm, show m128 = 2 ^ 128 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; unfold two; omega
theorem two_high {a b : Nat} (ha : a < 2 ^ 128) : two a b >>> 128 = b := by rw [Nat.shiftRight_eq_div_pow]; unfold two; omega
theorem two_shl {a : Nat} (b : Nat) (ha : a < 2 ^ 128) : (two a b <<< 128) % 2 ^ 256 = two 0 a := by rw [Nat.shiftLeft_eq]; unfold two; omega
theorem two_up {a b : Nat} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) : (m128 <<< 128) &&& two a b = two 0 b := by
  apply Nat.eq_of_testBit_eq; intro p
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, m128_bit, testBit_two ha, testBit_two (by decide)]
  by_cases h1 : p < 128
  · simp [h1, show ¬ 128 ≤ p by omega]
  · by_cases h2 : p - 128 < 128
    · simp [h1, h2, show 128 ≤ p by omega]
    · simp [h1, h2, high hb (show 128 ≤ p - 128 by omega)]

theorem pack_two {r0 r1 r2 : Nat} (k0 : r0 < 2 ^ 64) (k1 : r1 < 2 ^ 64) (k2 : r2 < 2 ^ 64) : pack (two r0 r1) (two r2 0) = three r0 r1 r2 := by
  have kk : r0 < 2 ^ 128 := Nat.lt_trans k0 (by decide)
  apply Nat.eq_of_testBit_eq; intro p
  rw [pack, two_shl 0 (Nat.lt_trans k2 (by decide))]
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, testBit_two kk, testBit_two (show 0 < 2 ^ 128 by decide), testBit_three k0 k1, m64_bit, Nat.zero_testBit]
  by_cases h1 : p < 64
  · simp [h1, show p < 128 by omega, show 64 + p < 128 by omega, high k0 (show 64 ≤ 64 + p by omega)]
  · by_cases h2 : p < 128
    · simp [h1, h2, show ¬ 64 + p < 128 by omega, show 64 + p - 128 = p - 64 by omega]
    · simp [h1, h2, show ¬ 64 + p < 128 by omega, high k1 (show 64 ≤ 64 + p - 128 by omega)]

/-- **The three sets give the product**, folded by `Y^3 = Y + 1` and then in `X`. -/
theorem join_two {p q r s u v : Nat} (hp : p < 2 ^ 128) (hq : q < 2 ^ 128) (hr : r < 2 ^ 128) (hs : s < 2 ^ 128) (hu : u < 2 ^ 128) (hv : v < 2 ^ 128) :
    join (two p q) (two r s) (two u v) = three (reduce128 (p ^^^ v)) (reduce128 (s ^^^ (v ^^^ u))) (reduce128 ((r ^^^ u) ^^^ q)) := by
  have x : ∀ {a b : Nat}, a < 2 ^ 128 → b < 2 ^ 128 → a ^^^ b < 2 ^ 128 := fun h g => Nat.xor_lt_two_pow h g
  have rl := Dsig.BinField.GF64.reduce128_lt
  have z : 0 < 2 ^ 128 := by decide
  have t1 : low01 (two p q) (two r s) (two u v) = two (p ^^^ v) (s ^^^ (v ^^^ u)) := by
    rw [low01, two_low hp, two_high hu, two_shl v hu, two_xor hu z, two_xor hr (x hu z), two_up (x hr (x hu z)) (x hs (x hv hu)), xor_two _ hv z, xor_two _ hp (x hv z), Nat.xor_zero]
  have t2 : low2 (two p q) (two r s) (two u v) = two ((r ^^^ u) ^^^ q) 0 := by
    rw [low2, two_xor hr hu, two_low (x hr hu), two_high hp, two_zero]
  rw [join, t1, t2, lanes (x hp hv) (x hs (x hv hu)), lanes (x (x hr hu) hq) z, show reduce128 0 = 0 by decide, pack_two (rl _) (rl _) (rl _)]

theorem mulWord_three {a0 a1 a2 b0 b1 b2 : Nat} (h0 : a0 < 2 ^ 64) (h1 : a1 < 2 ^ 64) (h2 : a2 < 2 ^ 64) (g0 : b0 < 2 ^ 64) (g1 : b1 < 2 ^ 64) (g2 : b2 < 2 ^ 64) :
    mulWord (three a0 a1 a2) (three b0 b1 b2) = three (reduce128 (cl a0 b0 ^^^ (cl a2 b1 ^^^ cl a1 b2)))
      (reduce128 ((cl a1 b0 ^^^ cl a0 b1) ^^^ ((cl a2 b1 ^^^ cl a1 b2) ^^^ cl a2 b2))) (reduce128 ((cl a1 b1 ^^^ cl a2 b2) ^^^ (cl a0 b2 ^^^ cl a2 b0))) := by
  have w : ∀ {a b : Nat}, a < 2 ^ 64 → cl a b < 2 ^ 128 := fun h => Nat.lt_trans (clmul_lt h) (by decide)
  have x : ∀ {a b : Nat}, a < 2 ^ 128 → b < 2 ^ 128 → a ^^^ b < 2 ^ 128 := fun h g => Nat.xor_lt_two_pow h g
  have sc : slotWord (three a0 a1 a2) (three b0 b1 b2) = two (cl a0 b0) (cl a0 b2 ^^^ cl a2 b0) := by
    rw [← slotWord_lanes, lanes_three h0 h1 h2, lanes_three g0 g1 g2, slot_product h0 h2 g0 g2]
  have sa : slotWord (turn (three a0 a1 a2) 64 128) (turn (three b0 b1 b2) 64 128) = two (cl a1 b1) (cl a1 b0 ^^^ cl a0 b1) := by
    rw [← slotWord_lanes, lanes_turn_down h0 h1 h2, lanes_turn_down g0 g1 g2, slot_product h1 h0 g1 g0]
  have sb : slotWord (turn (three a0 a1 a2) 128 64) (turn (three b0 b1 b2) 128 64) = two (cl a2 b2) (cl a2 b1 ^^^ cl a1 b2) := by
    rw [← slotWord_lanes, lanes_turn_up h0 h1 h2, lanes_turn_up g0 g1 g2, slot_product h2 h1 g2 g1]
  rw [mulWord, sc, sa, sb, join_two (w h0) (x (w h0) (w h2)) (w h1) (x (w h1) (w h0)) (w h2) (x (w h2) (w h1))]

/-! ## The field -/

open Dsig.Piop CommRingOps
open Dreggference.Evm.P3GateField (F limbs induction_limbs)

/-- **The word of an element**: its coefficients, 64 bits each. -/
def rep (x : F) : Nat := three (P3WideField.coeff x 0).val (P3WideField.coeff x 1).val (P3WideField.coeff x 2).val

theorem rep_limbs (a b c : GF2_64) : rep (limbs a b c) = three a.val b.val c.val := rfl

theorem rep_lt (x : F) : rep x < 2 ^ 192 := three_lt (GF2_64.isLt _) (GF2_64.isLt _) (GF2_64.isLt _)

theorem rep_zero : rep zero = 0 := rfl
theorem rep_one : rep one = 1 := rfl

/-- Addition is `XOR`. -/
theorem rep_add (x y : F) : rep (add x y) = rep x ^^^ rep y := by
  apply induction_limbs x; intro a0 a1 a2
  apply induction_limbs y; intro b0 b1 b2
  rw [P3WideField.add_limbs, rep_limbs, rep_limbs, rep_limbs]
  apply Nat.eq_of_testBit_eq; intro p
  rw [Nat.testBit_xor, testBit_three a0.isLt a1.isLt, testBit_three b0.isLt b1.isLt, testBit_three (GF2_64.isLt _) (GF2_64.isLt _)]
  simp only [GF2_64.add_val, Nat.testBit_xor]
  split
  · rfl
  · split <;> rfl

/-- **`fExtMul` multiplies.** -/
theorem mulWord_rep (x y : F) : mulWord (rep x) (rep y) = rep (mul x y) := by
  apply induction_limbs x; intro a0 a1 a2
  apply induction_limbs y; intro b0 b1 b2
  rw [P3WideField.mul_limbs, rep_limbs, rep_limbs, rep_limbs, mulWord_three a0.isLt a1.isLt a2.isLt b0.isLt b1.isLt b2.isLt]
  simp only [reduce128_xor, GF2_64.add_val, GF2_64.mul_val, rmul]
  congr 1 <;> ac_rfl

theorem rep_inj {x y : F} (h : rep x = rep y) : x = y := by
  revert h
  apply induction_limbs x; intro a0 a1 a2
  apply induction_limbs y; intro b0 b1 b2
  rw [rep_limbs, rep_limbs]
  intro h
  have := a0.isLt; have := a1.isLt; have := a2.isLt; have := b0.isLt; have := b1.isLt; have := b2.isLt
  unfold three at h
  rw [GF2_64.ext (show a0.val = b0.val by omega), GF2_64.ext (show a1.val = b1.val by omega), GF2_64.ext (show a2.val = b2.val by omega)]

#assert_std_axioms slotWord_lanes slot_product lanes join_two mulWord_lt mulWord_rep rep_add rep_inj

end Dreggference.Evm.KeccakSlab.Mul
