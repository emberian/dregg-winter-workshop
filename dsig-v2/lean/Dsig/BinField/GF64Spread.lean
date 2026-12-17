/-
# `Dsig.BinField.GF64Spread` — the `GF2_64` product as one integer product

The kernel evaluates `rmul a b = reduce128 (clmul a b)` (`Dsig.BinField.GF64Words`) one bit of
`b` per step, and each integer operation with GMP. This module computes the same product with a
constant number of integer operations, written as the `Nat` functions (`Nat.mul`, `Nat.land`,
`Nat.xor`, shifts) the kernel computes without unfolding instances.

* `spread x` moves bit `i` of `x` to bit `8 i` for `i < 128` (`testBit_spread`) and carries
  `xor` to `xor` (`spread_xor`).
* `clmul_spread`: for `a, b < 2^64`, bit `8 k` of the integer product `spread a * spread b` is
  bit `k` of `clmul a b`. In base `256` the product's digit `k` is the number of pairs `i + j = k`
  with bit `i` of `a` and bit `j` of `b` set, at most `64`, so no digit carries into the next
  (`dig_add`) and its parity is the carryless product's bit (`clmul_spread_aux`, by induction on
  the bits of `b` alongside `clmul_xor_right`).
* `redS` is `reduce128` with every shift multiplied by `8` and every mask spread
  (`redS_spread`), so `redS (mulP (spread a) (spread b)) = spread (rmul a b)`
  (`redS_mulP_spread`), where `mulP z w = (z * w) &&& fullMask`. `redS` is `xor`-linear
  (`redS_xor`), so a sum of products needs one reduction.

`Dsig.Spine.IntMulOrder` evaluates powers in `GF(2^320)` on spread words.
-/
import Dsig.BinField.GF64Words

namespace Dsig.BinField

set_option autoImplicit false

namespace GF64

/-- Bits `0..n-1` of `x`, bit `i` moved to bit `8 i`. -/
def spreadN : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => 2 ^ 8 * spreadN n (x / 2) + x % 2

/-- Bits `0..127` of `x`, bit `i` moved to bit `8 i`. -/
def spread (x : Nat) : Nat := spreadN 128 x

theorem testBit_spreadN : ∀ (n x m : Nat), (spreadN n x).testBit m =
    (decide (m % 8 = 0) && decide (m / 8 < n) && x.testBit (m / 8))
  | 0, x, m => by simp [spreadN]
  | n + 1, x, m => by
    rw [spreadN, Nat.testBit_two_pow_mul_add _ (show x % 2 < 2 ^ 8 by omega)]
    split
    · rename_i hm
      rw [show x % 2 = x % 2 ^ 1 from rfl, Nat.testBit_mod_two_pow]
      by_cases h0 : m = 0
      · subst h0; simp
      · have h1 : ¬ m < 1 := by omega
        have h2 : ¬ m % 8 = 0 := by omega
        simp [h1, h2]
    · rename_i hm
      rw [testBit_spreadN n (x / 2) (m - 8), Nat.testBit_div_two]
      have e1 : (m - 8) % 8 = m % 8 := by omega
      have e2 : (m - 8) / 8 + 1 = m / 8 := by omega
      have e3 : decide ((m - 8) / 8 < n) = decide (m / 8 < n + 1) := by
        rw [decide_eq_decide]; omega
      rw [e1, e2, e3]

theorem testBit_spread (x m : Nat) : (spread x).testBit m =
    (decide (m % 8 = 0) && decide (m / 8 < 128) && x.testBit (m / 8)) := testBit_spreadN 128 x m

theorem spread_xor (x y : Nat) : spread (x ^^^ y) = spread x ^^^ spread y := by
  apply Nat.eq_of_testBit_eq; intro m
  simp only [testBit_spread, Nat.testBit_xor]
  cases decide (m % 8 = 0) <;> cases decide (m / 8 < 128) <;> simp

theorem spread_zero : spread 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro m
  simp [testBit_spread]

/-! ## Masks -/

/-- `spread (2^64 - 1)`: bit `8 i` for `i < 64`. -/
def lowMask : Nat := (2 ^ 512 - 1) / 255

/-- `spread (2^128 - 1)`: bit `8 i` for `i < 128`. -/
def fullMask : Nat := (2 ^ 1024 - 1) / 255

theorem lowMask_eq : lowMask = spread mask64 := by decide +kernel

theorem fullMask_eq : fullMask = spread (2 ^ 128 - 1) := by decide +kernel

theorem testBit_lowMask (m : Nat) :
    lowMask.testBit m = (decide (m % 8 = 0) && decide (m / 8 < 64)) := by
  rw [lowMask_eq, testBit_spread, mask64, Nat.testBit_two_pow_sub_one]
  by_cases h : m / 8 < 64
  · simp [h, show m / 8 < 128 by omega]
  · simp [h]

theorem testBit_fullMask (m : Nat) :
    fullMask.testBit m = (decide (m % 8 = 0) && decide (m / 8 < 128)) := by
  rw [fullMask_eq, testBit_spread, Nat.testBit_two_pow_sub_one]
  simp

/-! ## `reduce128` on spread words -/

theorem spread_and_mask64 (x : Nat) : spread (x &&& mask64) = spread x &&& lowMask := by
  apply Nat.eq_of_testBit_eq; intro m
  simp only [testBit_spread, Nat.testBit_and, testBit_lowMask, mask64, Nat.testBit_two_pow_sub_one]
  by_cases h0 : m % 8 = 0 <;> by_cases h1 : m / 8 < 64
  · simp [h0, h1, show m / 8 < 128 by omega]
  all_goals simp [h0, h1]

theorem spread_hi (x : Nat) :
    spread ((x >>> 64) &&& mask64) = (spread x >>> 512) &&& lowMask := by
  apply Nat.eq_of_testBit_eq; intro m
  simp only [testBit_spread, Nat.testBit_and, Nat.testBit_shiftRight, testBit_lowMask, mask64,
    Nat.testBit_two_pow_sub_one]
  have e1 : (512 + m) % 8 = m % 8 := by omega
  have e2 : (512 + m) / 8 = 64 + m / 8 := by omega
  rw [e1, e2]
  by_cases h0 : m % 8 = 0 <;> by_cases h1 : m / 8 < 64
  · simp [h0, h1, show m / 8 < 128 by omega, show 64 + m / 8 < 128 by omega]
  all_goals simp [h0, h1]

theorem spread_shl64 (h k : Nat) :
    spread (shl64 h k) = (spread h <<< (8 * k)) &&& lowMask := by
  apply Nat.eq_of_testBit_eq; intro m
  simp only [shl64, testBit_spread, Nat.testBit_and, Nat.testBit_shiftLeft, testBit_lowMask, mask64,
    Nat.testBit_two_pow_sub_one]
  by_cases h0 : m % 8 = 0 <;> by_cases h1 : m / 8 < 64
  · have e1 : (m - 8 * k) % 8 = 0 := by omega
    have e2 : (m - 8 * k) / 8 = m / 8 - k := by omega
    have e3 : decide (m ≥ 8 * k) = decide (m / 8 ≥ k) := by rw [decide_eq_decide]; omega
    rw [e1, e2, e3]
    simp [h0, h1, show m / 8 < 128 by omega, show m / 8 - k < 128 by omega]
  all_goals simp [h0, h1]

theorem spread_shr {h : Nat} (hh : h < 2 ^ 64) (k : Nat) :
    spread (h >>> k) = spread h >>> (8 * k) := by
  apply Nat.eq_of_testBit_eq; intro m
  simp only [testBit_spread, Nat.testBit_shiftRight]
  have e1 : (8 * k + m) % 8 = m % 8 := by omega
  have e2 : (8 * k + m) / 8 = k + m / 8 := by omega
  rw [e1, e2]
  by_cases h1 : k + m / 8 < 128
  · simp [h1, show m / 8 < 128 by omega]
  · have hp : 2 ^ 64 ≤ 2 ^ (k + m / 8) := Nat.pow_le_pow_right (by decide) (by omega)
    simp [h1, Nat.testBit_lt_two_pow (show h < 2 ^ (k + m / 8) by omega)]

/-- `hi ⊕ (hi << 1) ⊕ (hi << 3) ⊕ (hi << 4)` below bit `64`, on spread words: the fold of
`reduce128`. The operations are written as the `Nat` functions the kernel computes directly. -/
def foldS (h : Nat) : Nat :=
  Nat.xor (Nat.xor (Nat.xor (Nat.land (Nat.shiftLeft h 32) lowMask)
    (Nat.land (Nat.shiftLeft h 24) lowMask)) (Nat.land (Nat.shiftLeft h 8) lowMask)) h

/-- `reduce128` on spread words: every shift by `k` is a shift by `8 k`, every mask spread. -/
def redS (z : Nat) : Nat :=
  let hi := Nat.land (Nat.shiftRight z 512) lowMask
  Nat.xor (Nat.xor (Nat.land z lowMask) (foldS hi))
    (foldS (Nat.xor (Nat.xor (Nat.shiftRight hi 480) (Nat.shiftRight hi 488))
      (Nat.shiftRight hi 504)))

private instance : Std.Associative (α := Nat) (· ^^^ ·) := ⟨Nat.xor_assoc⟩
private instance : Std.Commutative (α := Nat) (· ^^^ ·) := ⟨Nat.xor_comm⟩

theorem foldS_xor (x y : Nat) : foldS (x ^^^ y) = foldS x ^^^ foldS y := by
  show ((((x ^^^ y) <<< 32) &&& lowMask) ^^^ (((x ^^^ y) <<< 24) &&& lowMask) ^^^
    (((x ^^^ y) <<< 8) &&& lowMask)) ^^^ (x ^^^ y) = _
  simp only [Nat.shiftLeft_xor_distrib, Nat.and_xor_distrib_right]
  show _ = ((((x <<< 32) &&& lowMask) ^^^ ((x <<< 24) &&& lowMask) ^^^
    ((x <<< 8) &&& lowMask)) ^^^ x) ^^^
    ((((y <<< 32) &&& lowMask) ^^^ ((y <<< 24) &&& lowMask) ^^^ ((y <<< 8) &&& lowMask)) ^^^ y)
  ac_rfl

/-- `redS` is `xor`-linear, so a sum of products is reduced once. -/
theorem redS_xor (x y : Nat) : redS (x ^^^ y) = redS x ^^^ redS y := by
  have e : ∀ z, redS z = ((z &&& lowMask) ^^^ foldS ((z >>> 512) &&& lowMask)) ^^^
      foldS (((((z >>> 512) &&& lowMask) >>> 480) ^^^ (((z >>> 512) &&& lowMask) >>> 488)) ^^^
        (((z >>> 512) &&& lowMask) >>> 504)) := fun _ => rfl
  rw [e, e, e]
  simp only [Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right, foldS_xor]
  ac_rfl

theorem redS_spread (x : Nat) : redS (spread x) = spread (reduce128 x) := by
  obtain ⟨H, hH⟩ : ∃ H, (x >>> 64) &&& mask64 = H := ⟨_, rfl⟩
  have hhi : H < 2 ^ 64 := hH ▸ and_mask_lt _
  obtain ⟨O, hO⟩ : ∃ O, (H >>> 60) ^^^ (H >>> 61) ^^^ (H >>> 63) = O := ⟨_, rfl⟩
  have eH : spread H = (spread x >>> 512) &&& lowMask := by rw [← hH, spread_hi]
  have eO : spread O = (spread H >>> (8 * 60)) ^^^ (spread H >>> (8 * 61)) ^^^
      (spread H >>> (8 * 63)) := by
    rw [← hO, spread_xor, spread_xor, spread_shr hhi, spread_shr hhi, spread_shr hhi]
  have e : reduce128 x = (x &&& mask64) ^^^ (shl64 H 4 ^^^ shl64 H 3 ^^^ shl64 H 1 ^^^ H) ^^^
      (shl64 O 4 ^^^ shl64 O 3 ^^^ shl64 O 1 ^^^ O) := by
    rw [← hO, ← hH]; rfl
  rw [e]
  simp only [spread_xor, spread_and_mask64, spread_shl64, eO, eH]
  rfl

/-! ## The carryless product on spread words -/

/-- Base-`256` digit `k` of `z`. -/
def dig : Nat → Nat → Nat
  | 0, z => z % 256
  | k + 1, z => dig k (z / 256)

/-- Digits add when no digit sum reaches the base. -/
theorem dig_add : ∀ (k X Y : Nat), (∀ j, dig j X + dig j Y < 256) →
    dig k (X + Y) = dig k X + dig k Y
  | 0, X, Y, h => by
    have := h 0
    simp only [dig] at this ⊢
    omega
  | k + 1, X, Y, h => by
    have h0 := h 0
    simp only [dig] at h0 ⊢
    rw [show (X + Y) / 256 = X / 256 + Y / 256 by omega]
    exact dig_add k _ _ fun j => h (j + 1)

theorem dig_zero : ∀ k, dig k 0 = 0
  | 0 => rfl
  | k + 1 => dig_zero k

theorem testBit_eight_mul (z : Nat) : ∀ k, z.testBit (8 * k) = decide (dig k z % 2 = 1) := by
  intro k
  induction k generalizing z with
  | zero =>
    show z.testBit 0 = decide (z % 256 % 2 = 1)
    rw [Nat.testBit_zero, Nat.mod_mod_of_dvd z (by decide : 2 ∣ 256)]
  | succ k ih =>
    rw [show 8 * (k + 1) = 8 * k + 8 by omega, Nat.testBit_add, ih]
    rfl

/-- A word whose set bits are at multiples of `8` has base-`256` digits `0` and `1`. -/
theorem dig_le_one (z : Nat) (hz : ∀ m, z.testBit m = true → m % 8 = 0) :
    ∀ k, dig k z ≤ 1 := by
  intro k
  induction k generalizing z with
  | zero =>
    show z % 2 ^ 8 ≤ 1
    have : z % 2 ^ 8 < 2 ^ 1 := Nat.lt_pow_two_of_testBit _ fun i hi => by
      rw [Nat.testBit_mod_two_pow]
      by_cases h8 : i < 8
      · cases hb : z.testBit i
        · simp
        · have := hz i hb; omega
      · simp [h8]
    omega
  | succ k ih =>
    exact ih (z / 256) fun m hm => by
      rw [show z / 256 = z / 2 ^ 8 from rfl, Nat.testBit_div_two_pow] at hm
      have := hz _ hm; omega

theorem clmul_zero (a : Nat) : clmul a 0 = 0 := by
  have h := clmul_xor_right a 0 0
  rw [Nat.xor_self, Nat.xor_self] at h
  exact h

/-- `b < 2^(n+1)` is `b % 2^n` plus bit `n`. -/
theorem split_top {n b : Nat} (hb : b < 2 ^ (n + 1)) :
    b = b % 2 ^ n ^^^ (if b.testBit n then 2 ^ n else 0) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow]
  by_cases hj : j < n
  · have : (if b.testBit n = true then 2 ^ n else 0).testBit j = false := by
      split <;> simp [Nat.testBit_two_pow]; omega
    simp [hj, this]
  · by_cases hjn : j = n
    · subst hjn; cases b.testBit j <;> simp
    · have hp : 2 ^ (n + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      have hj' : b.testBit j = false := Nat.testBit_lt_two_pow (by omega)
      have : (if b.testBit n = true then 2 ^ n else 0).testBit j = false := by
        split <;> simp [Nat.testBit_two_pow]; omega
      simp [hj, hj', this]

theorem testBit_one (i : Nat) : (1 : Nat).testBit i = decide (i = 0) := by
  cases i with
  | zero => rfl
  | succ i => rw [Nat.testBit_add]; simp

theorem testBit_add_two_pow {x j : Nat} (hx : x < 2 ^ j) (m : Nat) :
    (x + 2 ^ j).testBit m = if m < j then x.testBit m else decide (m = j) := by
  rw [Nat.add_comm, show 2 ^ j + x = 2 ^ j * 1 + x by rw [Nat.mul_one],
    Nat.testBit_two_pow_mul_add _ hx]
  split
  · rfl
  · rename_i hm
    rw [testBit_one, decide_eq_decide]
    omega

theorem spread_split {n b : Nat} (hn : n < 128) (hb : b < 2 ^ (n + 1)) :
    spread b = spread (b % 2 ^ n) + (if b.testBit n then 2 ^ (8 * n) else 0) := by
  have hlo : spread (b % 2 ^ n) < 2 ^ (8 * n) := Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [testBit_spread, Nat.testBit_mod_two_pow]
    simp [show ¬ i / 8 < n by omega]
  have hbit : ∀ q, n < q → b.testBit q = false := fun q hq =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hq))
  apply Nat.eq_of_testBit_eq; intro m
  have hr : (spread (b % 2 ^ n) + (if b.testBit n then 2 ^ (8 * n) else 0)).testBit m =
      if m < 8 * n then (spread (b % 2 ^ n)).testBit m
      else (b.testBit n && decide (m = 8 * n)) := by
    by_cases hc : b.testBit n = true
    · rw [ite_eq_left hc, testBit_add_two_pow hlo, hc, Bool.true_and]
    · rw [ite_eq_right hc, Nat.add_zero]
      split
      · rfl
      · rename_i hm
        rw [Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega)))]
        simp [hc]
  rw [hr, testBit_spread]
  split
  · rename_i hm
    rw [testBit_spread, Nat.testBit_mod_two_pow]
    simp [show m / 8 < n by omega]
  · rename_i hm
    by_cases he : m = 8 * n
    · subst he
      simp [show 8 * n / 8 = n by omega, hn]
    · by_cases h0 : m % 8 = 0
      · rw [hbit (m / 8) (by omega)]; simp [he]
      · simp [h0, he]

theorem testBit_add_eight_mul {X Y : Nat} (h : ∀ j, dig j X + dig j Y < 256) (k : Nat) :
    (X + Y).testBit (8 * k) = (X.testBit (8 * k) ^^ Y.testBit (8 * k)) := by
  rw [testBit_eight_mul, testBit_eight_mul, testBit_eight_mul, dig_add k X Y h]
  rcases Nat.mod_two_eq_zero_or_one (dig k X) with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one (dig k Y) with hy | hy <;>
    simp [Nat.add_mod, hx, hy]

theorem spread_shiftLeft_bits (a n m : Nat) (hm : (spread a <<< (8 * n)).testBit m = true) :
    m % 8 = 0 := by
  rw [Nat.testBit_shiftLeft, testBit_spread] at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  omega

/-- Bit `8 k` of `spread a * spread b` is bit `k` of `clmul a b`, and every base-`256` digit of
the product is at most the number of bits of `b`. -/
theorem clmul_spread_aux {a : Nat} (ha : a < 2 ^ 64) : ∀ n, n ≤ 64 → ∀ b, b < 2 ^ n →
    (∀ k, dig k (spread a * spread b) ≤ n) ∧
      ∀ k, k < 128 → (spread a * spread b).testBit (8 * k) = (clmul a b).testBit k
  | 0, _, b, hb => by
    have : b = 0 := by rw [Nat.pow_zero] at hb; omega
    subst this
    rw [spread_zero, Nat.mul_zero, clmul_zero]
    exact ⟨fun k => by rw [dig_zero]; exact Nat.le_refl 0, fun k _ => by simp⟩
  | n + 1, hn, b, hb => by
    obtain ⟨ihd, ihb⟩ :=
      clmul_spread_aux ha n (by omega) (b % 2 ^ n) (Nat.mod_lt _ (Nat.two_pow_pos n))
    have hsplit := spread_split (n := n) (by omega) hb
    have hcl : clmul a b = clmul a (b % 2 ^ n) ^^^ (if b.testBit n then a <<< n else 0) := by
      conv => lhs; rw [split_top hb]
      rw [clmul_xor_right]
      congr 1
      split
      · exact clmul_two_pow a (by omega)
      · exact clmul_zero a
    obtain ⟨Y, hY⟩ : ∃ Y, (if b.testBit n then spread a <<< (8 * n) else 0) = Y :=
      ⟨_, rfl⟩
    have hP : spread a * spread b = spread a * spread (b % 2 ^ n) + Y := by
      rw [hsplit, Nat.mul_add, ← hY]
      split
      · rw [Nat.shiftLeft_eq]
      · rw [Nat.mul_zero]
    have hYbits : ∀ m, Y.testBit m = true → m % 8 = 0 := by
      intro m hm
      rw [← hY] at hm
      split at hm
      · exact spread_shiftLeft_bits a n m hm
      · simp at hm
    have hYd := dig_le_one Y hYbits
    have hsum : ∀ j, dig j (spread a * spread (b % 2 ^ n)) + dig j Y < 256 := fun j => by
      have := ihd j; have := hYd j; omega
    refine ⟨fun k => ?_, fun k hk => ?_⟩
    · rw [hP, dig_add k _ _ hsum]; have := ihd k; have := hYd k; omega
    · rw [hP, testBit_add_eight_mul hsum, ihb k hk, hcl, Nat.testBit_xor]
      congr 1
      rw [← hY]
      split
      · rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, testBit_spread]
        by_cases hkn : n ≤ k
        · rw [show (8 * k - 8 * n) % 8 = 0 by omega, show (8 * k - 8 * n) / 8 = k - n by omega]
          simp [hkn, show 8 * n ≤ 8 * k by omega, show k - n < 128 by omega]
        · simp [hkn, show ¬ 8 * n ≤ 8 * k by omega]
      · simp

/-- **The carryless product as an integer product.** -/
theorem clmul_spread {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (spread a * spread b) &&& fullMask = spread (clmul a b) := by
  have h := (clmul_spread_aux ha 64 (Nat.le_refl _) b hb).2
  apply Nat.eq_of_testBit_eq; intro m
  rw [Nat.testBit_and, testBit_fullMask, testBit_spread]
  by_cases h0 : m % 8 = 0
  · obtain ⟨q, rfl⟩ : ∃ q, m = 8 * q := ⟨m / 8, by omega⟩
    rw [show 8 * q / 8 = q by omega]
    by_cases h1 : q < 128
    · rw [h q h1]; simp [h1]
    · simp [h1]
  · simp [h0]

/-- The carryless product on spread words: one integer product and one mask. -/
def mulP (z w : Nat) : Nat := Nat.land (Nat.mul z w) fullMask

theorem mulP_spread {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    mulP (spread a) (spread b) = spread (clmul a b) := clmul_spread ha hb

/-- **The `GF2_64` product on spread words.** -/
theorem redS_mulP_spread {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    redS (mulP (spread a) (spread b)) = spread (rmul a b) := by
  rw [mulP_spread ha hb, redS_spread]; rfl

end GF64

end Dsig.BinField
