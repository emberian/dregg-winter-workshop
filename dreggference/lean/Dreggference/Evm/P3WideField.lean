-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.RowRadix
import Dreggference.Evm.P3GateField
import Dreggference.Evm.P3Wide
import Dsig.Tactics.StdAxioms

/-!
# The packed words of `P3Wide` are the field `P3GateField.F`

`P3Wide` keeps an element of `F = GF(2^64)[Y]/(Y^3 + Y + 1)` in one 256-bit word.
Its three coefficients `a₀ a₁ a₂ : GF2_64` are first mapped into the tower
`GF(2^32)[T]/(T^2 + T + X^25)` by `RowRadix.encode 64` (the wire basis
`X ↦ wire`, `RowRadix.wire_root`), giving two GF32 planes each, and each GF32
plane is spread one bit per byte (`RowRadix.Packed`). Byte `d` of the word holds
the degree-`d` coefficients of the six planes: bit `2k` the first plane of `aₖ`,
bit `2k+1` the second (`word`, `rep`). This is the layout `P3Wide.readPacked`
writes (each limb's `pack64`, shifted by `2k`) and `P3Wide.cubic` reads (its
three masks at shifts `2k + side % 2`).
-/

namespace Dreggference.Evm.P3WideField
set_option autoImplicit false
open Dreggference.Evm.RowRadix

/-! ## Byte-spaced bits -/

theorem bytes_succ (n : Nat) (f : Nat → Nat) : bytes (n+1) f = 2^(8*n) * f n + bytes n f := by
  change bytes n f + f n * B^n = _
  rw [show B^n = 2^(8*n) by rw [Nat.pow_mul]; rfl, Nat.add_comm, Nat.mul_comm]

theorem bytes_lt {f : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → f i < 256) → bytes n f < 2^(8*n)
  | 0, _ => by simp [bytes, total]
  | n+1, h => by
    have p := bytes_lt (n := n) (fun i hi => h i (by omega))
    have q := Nat.mul_le_mul_left (2^(8*n)) (show f n ≤ 255 from Nat.le_of_lt_succ (h n (by omega)))
    rw [bytes_succ, Nat.mul_add 8 n 1, Nat.pow_add]
    omega

theorem testBit_bytes {f : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → f i < 256) → ∀ j,
    (bytes n f).testBit j = (decide (j < 8*n) && (f (j/8)).testBit (j%8))
  | 0, _, j => by simp [bytes, total]
  | n+1, h, j => by
    rw [bytes_succ, Nat.testBit_two_pow_mul_add _ (bytes_lt (fun i hi => h i (by omega))),
      testBit_bytes (fun i hi => h i (by omega))]
    by_cases hj : j < 8*n
    · simp [hj, show j < 8*(n+1) by omega]
    · rw [ite_eq_right hj]
      by_cases hj' : j < 8*(n+1)
      · have e : j / 8 = n := by omega
        have e2 : j % 8 = j - 8*n := by omega
        simp [hj', e, e2]
      · simp only [hj', decide_false, Bool.false_and]
        apply Nat.testBit_lt_two_pow
        calc f n < 2^8 := h n (by omega)
          _ ≤ 2^(j - 8*n) := Nat.pow_le_pow_right (by decide) (by omega)

/-- A word whose set bits are all at multiples of eight below 256. -/
def Sparse (x : Nat) : Prop := ∀ j, x.testBit j = true → j % 8 = 0 ∧ j < 256

theorem testBit_bit {v : Nat} (hv : v ≤ 1) (r : Nat) : v.testBit r = (decide (r = 0) && v.testBit 0) := by
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl
  · simp
  · cases r <;> simp [Nat.testBit_succ]

theorem Packed.sparse {x : Nat} (hx : Packed x) : Sparse x := by
  obtain ⟨a, ha, rfl⟩ := hx
  intro j hj
  rw [pack, testBit_bytes (fun i hi => Nat.lt_of_le_of_lt (ha i hi) (by decide))] at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  rw [testBit_bit (ha _ (by omega))] at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  omega

theorem Sparse.packed {x : Nat} (hx : Sparse x) : Packed x := by
  refine ⟨fun i => if x.testBit (8*i) then 1 else 0, fun i _ => by dsimp only; split <;> omega, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  rw [pack, testBit_bytes (fun i _ => by split <;> omega)]
  by_cases hj : j % 8 = 0 ∧ j < 256
  · have e : 8 * (j / 8) = j := by omega
    have hl : j < 8 * 32 := by omega
    rw [e, hj.1]
    cases h : x.testBit j <;> simp [hl]
  · have rhs : (decide (j < 8*32) &&
        (if x.testBit (8*(j/8)) = true then 1 else 0).testBit (j % 8)) = false := by
      by_cases h1 : j < 256
      · have : j % 8 ≠ 0 := by omega
        rw [testBit_bit (by split <;> omega)]; simp [this]
      · simp [show ¬ j < 8*32 by omega]
    rw [rhs]
    cases h : x.testBit j
    · rfl
    · exact absurd (hx j h) hj

theorem packed_iff (x : Nat) : Packed x ↔ Sparse x := ⟨Packed.sparse, Sparse.packed⟩

theorem testBit_W (j : Nat) : W.testBit j = decide (j % 8 = 0 ∧ j < 256) := by
  rw [show W = bytes 32 (fun _ => 1) by decide +kernel,
    testBit_bytes (fun _ _ => by decide)]
  rw [testBit_bit (by decide)]
  by_cases h : j % 8 = 0 <;> by_cases h' : j < 256 <;> simp [h, h'] <;> omega

theorem packed_W_and (z : Nat) : Packed (W &&& z) := by
  apply Sparse.packed
  intro j hj
  rw [Nat.testBit_and, testBit_W] at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  exact hj.1

/-! ## Six planes in one word -/

/-- Three tower coefficients in one word: the first plane of coefficient `k` at bit `2k` of
each byte, the second at bit `2k+1`. -/
def wordT (u0 u1 u2 : Tower) : Nat :=
  u0.1 ^^^ (u0.2 <<< 1) ^^^ (u1.1 <<< 2) ^^^ (u1.2 <<< 3) ^^^ (u2.1 <<< 4) ^^^ (u2.2 <<< 5)

theorem shift_bit {P : Nat} (hP : Sparse P) {c s j : Nat} (hc : c < 8) (hs : s < 8) (hj : j % 8 = 0) :
    (P <<< c).testBit (s + j) = (decide (s = c) && P.testBit j) := by
  rw [Nat.testBit_shiftLeft]
  by_cases e : s = c
  · subst e; simp [show s + j - s = j by omega]
  · simp only [e, decide_false, Bool.false_and]
    by_cases h : c ≤ s + j
    · simp only [ge_iff_le, h, decide_true, Bool.true_and]
      cases hb : P.testBit (s + j - c)
      · rfl
      · have := (hP _ hb).1; omega
    · simp [h]

theorem shift_bit0 {P : Nat} (hP : Sparse P) {s j : Nat} (hs : s < 8) (hj : j % 8 = 0) :
    P.testBit (s + j) = (decide (s = 0) && P.testBit j) := by
  rw [← shift_bit hP (by decide) hs hj, Nat.shiftLeft_zero]

theorem Sparse.testBit_of {P : Nat} (hP : Sparse P) {j : Nat} (h : ¬ (j % 8 = 0 ∧ j < 256)) :
    P.testBit j = false := by
  cases hb : P.testBit j
  · rfl
  · exact absurd (hP j hb) h

/-- `W &&& (wordT … >>> s)` selects plane `s`. -/
theorem plane_eq {u0 u1 u2 : Tower} (h0 : Valid u0) (h1 : Valid u1) (h2 : Valid u2)
    (s : Nat) (hs : s < 6) :
    W &&& (wordT u0 u1 u2 >>> s) =
      if s = 0 then u0.1 else if s = 1 then u0.2 else if s = 2 then u1.1 else
      if s = 3 then u1.2 else if s = 4 then u2.1 else u2.2 := by
  have a0 := Packed.sparse h0.1; have b0 := Packed.sparse h0.2
  have a1 := Packed.sparse h1.1; have b1 := Packed.sparse h1.2
  have a2 := Packed.sparse h2.1; have b2 := Packed.sparse h2.2
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, testBit_W, Nat.testBit_shiftRight]
  by_cases hj : j % 8 = 0 ∧ j < 256
  · have hs8 : s < 8 := by omega
    simp only [wordT, Nat.testBit_xor, shift_bit0 a0 hs8 hj.1,
      shift_bit b0 (c := 1) (by decide) hs8 hj.1, shift_bit a1 (c := 2) (by decide) hs8 hj.1,
      shift_bit b1 (c := 3) (by decide) hs8 hj.1, shift_bit a2 (c := 4) (by decide) hs8 hj.1,
      shift_bit b2 (c := 5) (by decide) hs8 hj.1, hj]
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [hj, decide_false, Bool.false_and]
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Sparse.testBit_of, *]

/-- The planes `P3Wide.cubic side` masks out, for `side` 0, 1 and 2 (the sum of both). -/
theorem planes {u0 u1 u2 : Tower} (h0 : Valid u0) (h1 : Valid u1) (h2 : Valid u2) :
    let w := wordT u0 u1 u2
    W &&& (w >>> 0) = u0.1 ∧ W &&& (w >>> 2) = u1.1 ∧ W &&& (w >>> 4) = u2.1 ∧
    W &&& (w >>> 1) = u0.2 ∧ W &&& (w >>> 3) = u1.2 ∧ W &&& (w >>> 5) = u2.2 ∧
    W &&& (((w >>> 1) ^^^ w) >>> 0) = u0.2 ^^^ u0.1 ∧
    W &&& (((w >>> 1) ^^^ w) >>> 2) = u1.2 ^^^ u1.1 ∧
    W &&& (((w >>> 1) ^^^ w) >>> 4) = u2.2 ^^^ u2.1 := by
  intro w
  have p (s : Nat) (hs : s < 6) := plane_eq h0 h1 h2 s hs
  have mix (k : Nat) : W &&& (((w >>> 1) ^^^ w) >>> k) = (W &&& (w >>> (k+1))) ^^^ (W &&& (w >>> k)) := by
    rw [Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_left, ← Nat.shiftRight_add,
      Nat.add_comm 1 k]
  refine ⟨p 0 (by decide), p 2 (by decide), p 4 (by decide), p 1 (by decide), p 3 (by decide),
    p 5 (by decide), ?_, ?_, ?_⟩
  · rw [mix, p 1 (by decide), p 0 (by decide)]; rfl
  · rw [mix, p 3 (by decide), p 2 (by decide)]; rfl
  · rw [mix, p 5 (by decide), p 4 (by decide)]; rfl

/-! ## The cubic product on planes -/

theorem mask_eq : P3Wide.mask = W := rfl
theorem modulus_eq : P3Wide.modulus = M := by decide

/-- What `P3Wide.cubic` computes from the three planes `P` and `Q` it masked out: six
`MULMOD`s (three products and three Karatsuba cross products), combined before masking. -/
def karat (P0 P1 P2 Q0 Q1 Q2 : Nat) : Nat :=
  let d0 := P0 * Q0 % P3Wide.modulus
  let d1 := P1 * Q1 % P3Wide.modulus
  let d2 := P2 * Q2 % P3Wide.modulus
  let q01 := (P0 ^^^ P1) * (Q0 ^^^ Q1) % P3Wide.modulus
  let q02 := (P0 ^^^ P2) * (Q0 ^^^ Q2) % P3Wide.modulus
  let q12 := (P1 ^^^ P2) * (Q1 ^^^ Q2) % P3Wide.modulus
  let e := d0 ^^^ q12
  (P3Wide.mask &&& ((d1 ^^^ e) ^^^ d2)) ^^^
    ((((P3Wide.mask &&& (d1 ^^^ (d0 ^^^ q02))) <<< 4) % 2 ^ 256) ^^^
      (((P3Wide.mask &&& (e ^^^ q01)) <<< 2) % 2 ^ 256))

/-- Coefficients of the product in `GF(2^32)[Y]/(Y^3 + Y + 1)`, schoolbook. -/
def prod0 (P0 P1 P2 Q0 Q1 Q2 : Nat) : Nat := mul32 P0 Q0 ^^^ mul32 P1 Q2 ^^^ mul32 P2 Q1
def prod1 (P0 P1 P2 Q0 Q1 Q2 : Nat) : Nat :=
  mul32 P0 Q1 ^^^ mul32 P1 Q0 ^^^ mul32 P1 Q2 ^^^ mul32 P2 Q1 ^^^ mul32 P2 Q2
def prod2 (P0 P1 P2 Q0 Q1 Q2 : Nat) : Nat :=
  mul32 P0 Q2 ^^^ mul32 P1 Q1 ^^^ mul32 P2 Q0 ^^^ mul32 P2 Q2

theorem Packed.le_W {x : Nat} (hx : Packed x) : x ≤ W := by
  rw [← Packed.mask hx]; exact Nat.and_le_right

theorem shift_mod {x : Nat} (hx : Packed x) {k : Nat} (hk : k ≤ 7) : (x <<< k) % 2 ^ 256 = x <<< k := by
  apply Nat.mod_eq_of_lt
  rw [Nat.shiftLeft_eq]
  have h1 : x < 2 ^ 249 := Nat.lt_of_le_of_lt (Packed.le_W hx) (by decide)
  calc x * 2 ^ k < 2 ^ 249 * 2 ^ k := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos k)
    _ = 2 ^ (249 + k) := (Nat.pow_add 2 249 k).symm
    _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)

theorem xor_swap (a b c : Nat) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc, Nat.xor_comm a b, Nat.xor_assoc]

theorem xor_cancel (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem cross {a b c d : Nat} (ha : Packed a) (hb : Packed b) (hc : Packed c) (hd : Packed d) :
    mul32 (a ^^^ b) (c ^^^ d) = mul32 a c ^^^ mul32 a d ^^^ mul32 b c ^^^ mul32 b d := by
  rw [mul32_xor ha hb (hc.xor hd), mul32_xor_right ha hc hd, mul32_xor_right hb hc hd]
  simp only [Nat.xor_assoc]

theorem karat_eq {P0 P1 P2 Q0 Q1 Q2 : Nat} (p0 : Packed P0) (p1 : Packed P1) (p2 : Packed P2)
    (q0 : Packed Q0) (q1 : Packed Q1) (q2 : Packed Q2) :
    karat P0 P1 P2 Q0 Q1 Q2 = prod0 P0 P1 P2 Q0 Q1 Q2 ^^^ (prod1 P0 P1 P2 Q0 Q1 Q2 <<< 2) ^^^
      (prod2 P0 P1 P2 Q0 Q1 Q2 <<< 4) := by
  have m (a b : Nat) : W &&& (a * b % M) = mul32 a b := Nat.and_comm _ _
  have pk (a b : Nat) : Packed (W &&& (a * b % M)) := packed_W_and _
  simp only [karat, mask_eq, modulus_eq, Nat.and_xor_distrib_left, m]
  rw [shift_mod (by simp only [← m, ← Nat.and_xor_distrib_left]; exact packed_W_and _) (by decide),
    shift_mod (by simp only [← m, ← Nat.and_xor_distrib_left]; exact packed_W_and _) (by decide)]
  rw [cross p0 p1 q0 q1, cross p0 p2 q0 q2, cross p1 p2 q1 q2]
  simp only [prod0, prod1, prod2, Nat.xor_assoc, Nat.xor_comm, xor_swap, xor_cancel, Nat.xor_self,
    Nat.zero_xor]

/-! ## Linearity over packed words -/

theorem bytes_succ_xor {a : Nat → Nat} (ha : bits a) {n : Nat} (hn : n < 32) :
    bytes (n+1) a = bytes n a ^^^ (if a n = 1 then B^n else 0) := by
  have hlt : ∀ i, i < n → a i < 256 := fun i hi => Nat.lt_of_le_of_lt (ha i (by omega)) (by decide)
  rw [bytes_succ]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_two_pow_mul_add _ (bytes_lt hlt), Nat.testBit_xor]
  have hB : B ^ n = 2 ^ (8 * n) := by rw [Nat.pow_mul]; rfl
  by_cases hj : j < 8 * n
  · rw [ite_eq_left hj]
    have : (if a n = 1 then B ^ n else 0).testBit j = false := by
      split
      · rw [hB, Nat.testBit_two_pow]; simp; omega
      · simp
    rw [this, Bool.xor_false]
  · rw [ite_eq_right hj, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bytes_lt hlt)
      (Nat.pow_le_pow_right (by decide) (by omega))), Bool.false_xor]
    rcases (show a n = 0 ∨ a n = 1 by have := ha n hn; omega) with h | h
    · simp [h]
    · rw [h, ite_eq_left rfl, hB, Nat.testBit_two_pow, testBit_bit (by decide)]
      by_cases e : j = 8 * n
      · subst e; simp
      · simp [show j - 8 * n ≠ 0 by omega, Ne.symm e]

theorem packed_bytes {a : Nat → Nat} (ha : bits a) {n : Nat} (hn : n ≤ 32) : Packed (bytes n a) := by
  apply Sparse.packed
  intro j hj
  rw [testBit_bytes (fun i hi => Nat.lt_of_le_of_lt (ha i (by omega)) (by decide))] at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  rw [testBit_bit (ha _ (by omega))] at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  omega

theorem packed_pow {n : Nat} (hn : n < 32) : Packed (B ^ n) := by
  apply Sparse.packed
  intro j hj
  rw [show B ^ n = 2 ^ (8 * n) by rw [Nat.pow_mul]; rfl, Nat.testBit_two_pow] at hj
  simp at hj; omega

theorem packed_zero : Packed 0 := Sparse.packed (fun j h => by simp at h)

/-- Two maps that send `XOR` of packed words to `XOR` and agree on the 32 one-byte words
`B^i` agree on every packed word. -/
theorem packed_ext (f g : Nat → Nat)
    (hf : ∀ x y, Packed x → Packed y → f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, Packed x → Packed y → g (x ^^^ y) = g x ^^^ g y)
    (hb : ∀ i, i < 32 → f (B ^ i) = g (B ^ i)) : ∀ x, Packed x → f x = g x := by
  have zero_of (h : Nat → Nat) (hh : ∀ x y, Packed x → Packed y → h (x ^^^ y) = h x ^^^ h y) :
      h 0 = 0 := by
    have := hh 0 0 packed_zero packed_zero
    rw [Nat.xor_self] at this
    rw [this, Nat.xor_self]
  intro x hx
  obtain ⟨a, ha, rfl⟩ := hx
  have key : ∀ n, n ≤ 32 → f (bytes n a) = g (bytes n a) := by
    intro n
    induction n with
    | zero => intro _; exact (zero_of f hf).trans (zero_of g hg).symm
    | succ n ih =>
      intro hn
      have hp : Packed (if a n = 1 then B ^ n else 0) := by
        split
        · exact packed_pow (by omega)
        · exact packed_zero
      rw [bytes_succ_xor ha (by omega), hf _ _ (packed_bytes ha (by omega)) hp,
        hg _ _ (packed_bytes ha (by omega)) hp, ih (by omega)]
      congr 1
      split
      · exact hb n (by omega)
      · exact (zero_of f hf).trans (zero_of g hg).symm
  exact key 32 (Nat.le_refl _)

/-! ## Multiplication by `X^25` -/

/-- What `P3Wide.byCoeff` computes: every plane times `X^25` in GF(2^32). -/
def byCoeffNat (h : Nat) : Nat :=
  let g := h >>> 56
  (((((g <<< 16) % 2 ^ 256) ^^^ (((g <<< 24) % 2 ^ 256) ^^^ ((g <<< 56) % 2 ^ 256))) ^^^ g) ^^^
    ((h <<< 200) % 2 ^ 256))

theorem byCoeff_xor (a b : Nat) : byCoeffNat (a ^^^ b) = byCoeffNat a ^^^ byCoeffNat b := by
  simp only [byCoeffNat, Nat.shiftRight_xor_distrib, Nat.shiftLeft_xor_distrib, Nat.xor_mod_two_pow]
  simp only [Nat.xor_assoc, Nat.xor_comm, xor_swap]

set_option maxRecDepth 10000 in
theorem byCoeff_basis : ∀ i : Fin 32, ∀ k : Fin 3,
    byCoeffNat (B ^ i.val <<< (2 * k.val)) = mul32 (B ^ i.val) (B ^ 25) <<< (2 * k.val) := by
  decide +kernel

theorem packed_coeff : Packed (B ^ 25) := packed_pow (by decide)

theorem byCoeff_shift {C : Nat} (hC : Packed C) (k : Nat) (hk : k < 3) :
    byCoeffNat (C <<< (2 * k)) = mul32 C (B ^ 25) <<< (2 * k) := by
  refine packed_ext (fun C => byCoeffNat (C <<< (2 * k))) (fun C => mul32 C (B ^ 25) <<< (2 * k))
    (fun x y _ _ => by simp only [Nat.shiftLeft_xor_distrib, byCoeff_xor])
    (fun x y hx hy => by simp only [mul32_xor hx hy packed_coeff, Nat.shiftLeft_xor_distrib])
    (fun i hi => byCoeff_basis ⟨i, hi⟩ ⟨k, hk⟩) C hC

theorem byCoeff_eq {C0 C1 C2 : Nat} (h0 : Packed C0) (h1 : Packed C1) (h2 : Packed C2) :
    byCoeffNat (C0 ^^^ (C1 <<< 2) ^^^ (C2 <<< 4)) =
      mul32 C0 (B ^ 25) ^^^ (mul32 C1 (B ^ 25) <<< 2) ^^^ (mul32 C2 (B ^ 25) <<< 4) := by
  rw [byCoeff_xor, byCoeff_xor, show C0 = C0 <<< (2 * 0) from (Nat.shiftLeft_zero).symm,
    byCoeff_shift h0 0 (by decide), byCoeff_shift h1 1 (by decide), byCoeff_shift h2 2 (by decide)]
  rfl

/-! ## GF(2^64) in the tower -/

open Dsig.BinField (GF2_64)
open Dsig.BinField.GF64 (rmul rmul_xor_left rmul_xor_right lin_ext)

theorem towerAdd_eq (u v : Tower) : towerAdd u v = (u.1 ^^^ v.1, u.2 ^^^ v.2) := rfl

theorem encode_xor : ∀ (n x y : Nat), encode n (x ^^^ y) = towerAdd (encode n x) (encode n y)
  | 0, _, _ => by simp [encode, towerAdd]
  | n+1, x, y => by
    simp only [encode, Nat.testBit_xor, encode_xor n x y]
    cases x.testBit n <;> cases y.testBit n <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
        ↓reduceIte, Bool.false_eq_true, towerAdd_eq] <;>
      (apply Prod.ext <;> simp only [Nat.xor_assoc, Nat.xor_comm, xor_swap, Nat.xor_self, Nat.zero_xor])

theorem encode_pow (i : Nat) : ∀ n, encode n (2 ^ i) = if i < n then wirePow i else (0, 0)
  | 0 => by simp [encode]
  | n+1 => by
    rw [encode, encode_pow i n, Nat.testBit_two_pow]
    by_cases e : i = n
    · subst e
      rw [ite_eq_left (by simp), ite_eq_right (Nat.lt_irrefl i), ite_eq_left (Nat.lt_succ_self i)]
      exact Prod.ext (Nat.zero_xor _) (Nat.zero_xor _)
    · rw [ite_eq_right (by simpa using e)]
      by_cases h : i < n
      · simp [h, show i < n + 1 by omega]
      · simp [h, show ¬ i < n + 1 by omega]

/-- `X^k` modulo `X^64 + X^4 + X^3 + X + 1` for `k ≤ 126`, in two folds, as `wireReduced`. -/
def once (k : Nat) : Nat :=
  if k < 64 then 2 ^ k else (2 ^ (k-60) ^^^ 2 ^ (k-61)) ^^^ (2 ^ (k-63) ^^^ 2 ^ (k-64))

def red (k : Nat) : Nat :=
  if k < 64 then 2 ^ k else (once (k-60) ^^^ once (k-61)) ^^^ (once (k-63) ^^^ once (k-64))

/-- `reduce128` on each monomial `X^k`, `k < 127`: the kernel's only evaluation for `rmul_basis`. -/
theorem reduce128_pow : ∀ k : Fin 127, Dsig.BinField.GF64.reduce128 (2 ^ k.val) = red k.val := by
  decide +kernel

/-- Products of basis monomials, from `clmul a (2^j) = a <<< j`: the product of `X^i` and `X^j` is
`reduce128 (2^(i+j))`, so the kernel checks 127 monomials instead of 4,096 products. -/
theorem rmul_basis : ∀ i j : Fin 64, rmul (2 ^ i.val) (2 ^ j.val) = red (i.val + j.val) := by
  intro i j
  rw [Dsig.BinField.GF64.rmul, Dsig.BinField.GF64.clmul_two_pow _ j.isLt, Nat.shiftLeft_eq,
    ← Nat.pow_add]
  exact reduce128_pow ⟨i.val + j.val, by omega⟩

theorem encode_once {k : Nat} (hk : k ≤ 66) : encode 64 (once k) = wireOnce k := by
  unfold once wireOnce
  split
  · rename_i h; rw [encode_pow, ite_eq_left h]
  · simp only [encode_xor, encode_pow]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]

theorem encode_red {k : Nat} (hk : k ≤ 126) : encode 64 (red k) = wireReduced k := by
  unfold red wireReduced
  split
  · rename_i h; rw [encode_pow, ite_eq_left h]
  · simp only [encode_xor, encode_once (show k - 60 ≤ 66 by omega), encode_once (show k - 61 ≤ 66 by omega),
      encode_once (show k - 63 ≤ 66 by omega), encode_once (show k - 64 ≤ 66 by omega)]

/-- One tower coefficient as a word: first plane at bit 0 of each byte, second at bit 1. -/
def J (u : Tower) : Nat := wordT u (0, 0) (0, 0)

theorem valid_zero : Valid (0, 0) := ⟨packed_zero, packed_zero⟩

theorem J_add (u v : Tower) : J (towerAdd u v) = J u ^^^ J v := by
  simp only [J, wordT, towerAdd_eq, Nat.shiftLeft_xor_distrib, Nat.zero_shiftLeft, Nat.xor_zero]
  simp only [Nat.xor_assoc, Nat.xor_comm, xor_swap]

theorem J_inj {u v : Tower} (hu : Valid u) (hv : Valid v) (h : J u = J v) : u = v := by
  have p0u := plane_eq hu valid_zero valid_zero 0 (by decide)
  have p1u := plane_eq hu valid_zero valid_zero 1 (by decide)
  have p0v := plane_eq hv valid_zero valid_zero 0 (by decide)
  have p1v := plane_eq hv valid_zero valid_zero 1 (by decide)
  simp only [↓reduceIte, Nat.one_ne_zero] at p0u p1u p0v p1v
  unfold J at h
  rw [h] at p0u p1u
  exact Prod.ext (p0u.symm.trans p0v) (p1u.symm.trans p1v)

theorem tower_basis (i j : Nat) (hi : i < 64) (hj : j < 64) :
    encode 64 (rmul (2 ^ i) (2 ^ j)) = towerMul (wirePow i) (wirePow j) := by
  rw [rmul_basis ⟨i, hi⟩ ⟨j, hj⟩, encode_red (by simp; omega)]
  exact (basis_products ⟨i, hi⟩ ⟨j, hj⟩).symm

theorem encode_rmul {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    encode 64 (rmul a b) = towerMul (encode 64 a) (encode 64 b) := by
  have row : ∀ i, i < 64 → ∀ b, b < 2 ^ 64 →
      J (encode 64 (rmul (2 ^ i) b)) = J (towerMul (wirePow i) (encode 64 b)) := by
    intro i hi
    refine lin_ext (fun b => J (encode 64 (rmul (2 ^ i) b)))
      (fun b => J (towerMul (wirePow i) (encode 64 b))) ?_ ?_ ?_
    · intro x y _ _; simp only [rmul_xor_right, encode_xor, J_add]
    · intro x y _ _
      simp only [encode_xor, tower_add_mul (encode_valid ..) (encode_valid ..) (wire_valid i), J_add]
    · intro j hj
      rw [tower_basis i j hi hj, encode_pow, ite_eq_left hj]
  have all : J (encode 64 (rmul a b)) = J (towerMul (encode 64 a) (encode 64 b)) := by
    refine lin_ext (fun a => J (encode 64 (rmul a b))) (fun a => J (towerMul (encode 64 a) (encode 64 b)))
      ?_ ?_ ?_ a ha
    · intro x y _ _; simp only [rmul_xor_left, encode_xor, J_add]
    · intro x y _ _
      simp only [encode_xor, tower_mul_add (encode_valid ..) (encode_valid ..) (encode_valid ..), J_add]
    · intro i hi
      rw [row i hi b hb, encode_pow, ite_eq_left hi]
  exact J_inj (encode_valid ..) ((encode_valid ..).mul (encode_valid ..)) all

/-! ## The field `F` -/

open Dsig.Piop CommRingOps LawfulCommRing
open Dreggference.Evm.P3GateField (F limbs cubic induction_limbs)

/-- A coefficient of `GF(2^64)` in the tower. -/
def tw (a : GF2_64) : Tower := encode 64 a.val

theorem tw_valid (a : GF2_64) : Valid (tw a) := encode_valid _ _

theorem tw_add (a b : GF2_64) : tw (add a b) = towerAdd (tw a) (tw b) := encode_xor 64 a.val b.val

theorem tw_mul (a b : GF2_64) : tw (mul a b) = towerMul (tw a) (tw b) :=
  encode_rmul a.isLt b.isLt

theorem tw_inj {a b : GF2_64} (h : tw a = tw b) : a = b := by
  apply GF2_64.ext
  rw [← wire_roundtrip a.val a.isLt, ← wire_roundtrip b.val b.isLt]
  exact congrArg (decode 64) h

/-- Coefficient `k` of an element of `F`. -/
def coeff (x : F) (k : Nat) : GF2_64 := x.1.getD k zero

/-- **The packed word of an element of `F`**: coefficient `k` in the tower, first plane at
bit `2k` of each byte, second plane at bit `2k + 1`. -/
def rep (x : F) : Nat := wordT (tw (coeff x 0)) (tw (coeff x 1)) (tw (coeff x 2))

theorem rep_limbs (a b c : GF2_64) : rep (limbs a b c) = wordT (tw a) (tw b) (tw c) := rfl

theorem gneg (a : GF2_64) : neg a = a := rfl
theorem gtwo (a : GF2_64) : add a a = zero := GF2_64.ext (Nat.xor_self a.val)
theorem gleft (a b c : GF2_64) : add a (add b c) = add b (add a c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

/-- Multiplication in `F`, coefficient by coefficient (`Y^3 = Y + 1`). -/
theorem mul_limbs (a0 a1 a2 b0 b1 b2 : GF2_64) :
    mul (limbs a0 a1 a2) (limbs b0 b1 b2) = limbs (add (mul a0 b0) (add (mul a1 b2) (mul a2 b1)))
      (add (mul a0 b1) (add (mul a1 b0) (add (mul a1 b2) (add (mul a2 b1) (mul a2 b2)))))
      (add (mul a0 b2) (add (mul a1 b1) (add (mul a2 b0) (mul a2 b2)))) := by
  apply Dsig.BinField.K.ext
  change Dsig.BinField.modg cubic.low (Dsig.BinField.pmul [a0, a1, a2] [b0, b1, b2]) = _
  simp only [Dsig.BinField.pmul, Dsig.BinField.psmul, Dsig.BinField.padd, Dsig.BinField.modg,
    Dsig.BinField.mulXmod, Dsig.BinField.addHead, cubic, List.length, limbs,
    List.replicate_succ, List.replicate_zero, List.getLastD_cons, List.getLastD_nil,
    List.dropLast_cons_cons, List.dropLast_singleton, gneg, LawfulCommRing.mul_zero,
    LawfulCommRing.mul_one, LawfulCommRing.add_zero, LawfulCommRing.zero_add]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [add_assoc, add_comm, gleft]

theorem add_limbs (a0 a1 a2 b0 b1 b2 : GF2_64) :
    add (limbs a0 a1 a2) (limbs b0 b1 b2) = limbs (add a0 b0) (add a1 b1) (add a2 b2) := rfl

theorem wordT_xor (u0 u1 u2 v0 v1 v2 : Tower) :
    wordT (towerAdd u0 v0) (towerAdd u1 v1) (towerAdd u2 v2) = wordT u0 u1 u2 ^^^ wordT v0 v1 v2 := by
  simp only [wordT, towerAdd_eq, Nat.shiftLeft_xor_distrib]
  simp only [Nat.xor_assoc, Nat.xor_comm, xor_swap]

/-- **Stage A.** Addition in `F` is `XOR` of packed words. -/
theorem rep_add (x y : F) : rep (add x y) = rep x ^^^ rep y := by
  apply induction_limbs x; intro a0 a1 a2
  apply induction_limbs y; intro b0 b1 b2
  rw [add_limbs, rep_limbs, rep_limbs, rep_limbs, tw_add, tw_add, tw_add, wordT_xor]

theorem rep_inj {x y : F} (h : rep x = rep y) : x = y := by
  revert h
  apply induction_limbs x; intro a0 a1 a2
  apply induction_limbs y; intro b0 b1 b2
  intro h
  rw [rep_limbs, rep_limbs] at h
  have v (a : GF2_64) := tw_valid a
  have p (s : Nat) (hs : s < 6) := (plane_eq (v a0) (v a1) (v a2) s hs).symm.trans
    (h ▸ plane_eq (v b0) (v b1) (v b2) s hs)
  have e0 : tw a0 = tw b0 := Prod.ext (by simpa using p 0 (by decide)) (by simpa using p 1 (by decide))
  have e1 : tw a1 = tw b1 := Prod.ext (by simpa using p 2 (by decide)) (by simpa using p 3 (by decide))
  have e2 : tw a2 = tw b2 := Prod.ext (by simpa using p 4 (by decide)) (by simpa using p 5 (by decide))
  rw [tw_inj e0, tw_inj e1, tw_inj e2]

theorem Packed.lt {x : Nat} (hx : Packed x) : x < 2 ^ 249 :=
  Nat.lt_of_le_of_lt (Packed.le_W hx) (by decide)

theorem shift_lt {x : Nat} (hx : Packed x) {k : Nat} (hk : k ≤ 7) : x <<< k < 2 ^ 256 := by
  rw [← shift_mod hx hk]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem wordT_lt {u0 u1 u2 : Tower} (h0 : Valid u0) (h1 : Valid u1) (h2 : Valid u2) :
    wordT u0 u1 u2 < 2 ^ 256 := by
  unfold wordT
  have z (x : Nat) (hx : Packed x) : x < 2 ^ 256 := by
    have := shift_lt hx (k := 0) (by decide); rwa [Nat.shiftLeft_zero] at this
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow
    (Nat.xor_lt_two_pow (z _ h0.1) (shift_lt h0.2 (by decide))) (shift_lt h1.1 (by decide)))
    (shift_lt h1.2 (by decide))) (shift_lt h2.1 (by decide))) (shift_lt h2.2 (by decide))

/-- Every packed word is a 256-bit word. -/
theorem rep_lt (x : F) : rep x < 2 ^ 256 := wordT_lt (tw_valid _) (tw_valid _) (tw_valid _)

/-! ## `P3Wide.times` computes the product -/

/-- What `P3Wide.cubic side` leaves on the stack, for words `x` (at memory 0) and `y` (at 32):
the planes of `side` (0 the first, 1 the second, 2 their sum) of both, multiplied. -/
def cubicNat (side x y : Nat) : Nat :=
  let X := if side = 2 then (x >>> 1) ^^^ x else x
  let Y := if side = 2 then (y >>> 1) ^^^ y else y
  let t := side % 2
  karat (P3Wide.mask &&& (X >>> t)) (P3Wide.mask &&& (X >>> (2 + t)))
    (P3Wide.mask &&& (X >>> (4 + t))) (P3Wide.mask &&& (Y >>> t))
    (P3Wide.mask &&& (Y >>> (2 + t))) (P3Wide.mask &&& (Y >>> (4 + t)))

/-- What `P3Wide.productFn` stores at memory 64. -/
def productNat (x y : Nat) : Nat :=
  let R0 := cubicNat 0 x y
  let R1 := cubicNat 1 x y
  let R2 := cubicNat 2 x y
  (byCoeffNat R1 ^^^ ((R0 ^^^ R2) <<< 1) % 2 ^ 256) ^^^ R0

section Product
variable {u0 u1 u2 v0 v1 v2 : Tower}

theorem cubic_side0 (h0 : Valid u0) (h1 : Valid u1) (h2 : Valid u2) (g0 : Valid v0) (g1 : Valid v1)
    (g2 : Valid v2) :
    cubicNat 0 (wordT u0 u1 u2) (wordT v0 v1 v2) = karat u0.1 u1.1 u2.1 v0.1 v1.1 v2.1 := by
  obtain ⟨a0, a2, a4, -, -, -, -, -, -⟩ := planes h0 h1 h2
  obtain ⟨b0, b2, b4, -, -, -, -, -, -⟩ := planes g0 g1 g2
  show karat (W &&& (wordT u0 u1 u2 >>> 0)) (W &&& (wordT u0 u1 u2 >>> 2))
    (W &&& (wordT u0 u1 u2 >>> 4)) (W &&& (wordT v0 v1 v2 >>> 0)) (W &&& (wordT v0 v1 v2 >>> 2))
    (W &&& (wordT v0 v1 v2 >>> 4)) = _
  rw [a0, a2, a4, b0, b2, b4]

theorem cubic_side1 (h0 : Valid u0) (h1 : Valid u1) (h2 : Valid u2) (g0 : Valid v0) (g1 : Valid v1)
    (g2 : Valid v2) :
    cubicNat 1 (wordT u0 u1 u2) (wordT v0 v1 v2) = karat u0.2 u1.2 u2.2 v0.2 v1.2 v2.2 := by
  obtain ⟨-, -, -, a1, a3, a5, -, -, -⟩ := planes h0 h1 h2
  obtain ⟨-, -, -, b1, b3, b5, -, -, -⟩ := planes g0 g1 g2
  show karat (W &&& (wordT u0 u1 u2 >>> 1)) (W &&& (wordT u0 u1 u2 >>> 3))
    (W &&& (wordT u0 u1 u2 >>> 5)) (W &&& (wordT v0 v1 v2 >>> 1)) (W &&& (wordT v0 v1 v2 >>> 3))
    (W &&& (wordT v0 v1 v2 >>> 5)) = _
  rw [a1, a3, a5, b1, b3, b5]

theorem cubic_side2 (h0 : Valid u0) (h1 : Valid u1) (h2 : Valid u2) (g0 : Valid v0) (g1 : Valid v1)
    (g2 : Valid v2) :
    cubicNat 2 (wordT u0 u1 u2) (wordT v0 v1 v2) =
      karat (u0.2 ^^^ u0.1) (u1.2 ^^^ u1.1) (u2.2 ^^^ u2.1) (v0.2 ^^^ v0.1) (v1.2 ^^^ v1.1)
        (v2.2 ^^^ v2.1) := by
  obtain ⟨-, -, -, -, -, -, a0, a2, a4⟩ := planes h0 h1 h2
  obtain ⟨-, -, -, -, -, -, b0, b2, b4⟩ := planes g0 g1 g2
  show karat (W &&& (((wordT u0 u1 u2 >>> 1) ^^^ wordT u0 u1 u2) >>> 0))
    (W &&& (((wordT u0 u1 u2 >>> 1) ^^^ wordT u0 u1 u2) >>> 2))
    (W &&& (((wordT u0 u1 u2 >>> 1) ^^^ wordT u0 u1 u2) >>> 4))
    (W &&& (((wordT v0 v1 v2 >>> 1) ^^^ wordT v0 v1 v2) >>> 0))
    (W &&& (((wordT v0 v1 v2 >>> 1) ^^^ wordT v0 v1 v2) >>> 2))
    (W &&& (((wordT v0 v1 v2 >>> 1) ^^^ wordT v0 v1 v2) >>> 4)) = _
  rw [a0, a2, a4, b0, b2, b4]

theorem packed_prod0 {P0 P1 P2 Q0 Q1 Q2 : Nat} (p0 : Packed P0) (p1 : Packed P1) (p2 : Packed P2)
    (q0 : Packed Q0) (q1 : Packed Q1) (q2 : Packed Q2) : Packed (prod0 P0 P1 P2 Q0 Q1 Q2) :=
  ((p0.mul q0).xor (p1.mul q2)).xor (p2.mul q1)

theorem packed_prod1 {P0 P1 P2 Q0 Q1 Q2 : Nat} (p0 : Packed P0) (p1 : Packed P1) (p2 : Packed P2)
    (q0 : Packed Q0) (q1 : Packed Q1) (q2 : Packed Q2) : Packed (prod1 P0 P1 P2 Q0 Q1 Q2) :=
  ((((p0.mul q1).xor (p1.mul q0)).xor (p1.mul q2)).xor (p2.mul q1)).xor (p2.mul q2)

theorem packed_prod2 {P0 P1 P2 Q0 Q1 Q2 : Nat} (p0 : Packed P0) (p1 : Packed P1) (p2 : Packed P2)
    (q0 : Packed Q0) (q1 : Packed Q1) (q2 : Packed Q2) : Packed (prod2 P0 P1 P2 Q0 Q1 Q2) :=
  (((p0.mul q2).xor (p1.mul q1)).xor (p2.mul q0)).xor (p2.mul q2)

/-- The final combination in `P3Wide.productFn`, on planes already multiplied. -/
theorem assemble {L0 L1 L2 H0 H1 H2 X0 X1 X2 : Nat} (l0 : Packed L0) (l1 : Packed L1)
    (l2 : Packed L2) (h0 : Packed H0) (h1 : Packed H1) (h2 : Packed H2) (x0 : Packed X0)
    (x1 : Packed X1) (x2 : Packed X2) :
    (byCoeffNat (H0 ^^^ (H1 <<< 2) ^^^ (H2 <<< 4)) ^^^
      (((L0 ^^^ (L1 <<< 2) ^^^ (L2 <<< 4)) ^^^ (X0 ^^^ (X1 <<< 2) ^^^ (X2 <<< 4))) <<< 1) % 2 ^ 256) ^^^
      (L0 ^^^ (L1 <<< 2) ^^^ (L2 <<< 4)) =
    wordT (L0 ^^^ mul32 H0 (B ^ 25), L0 ^^^ X0) (L1 ^^^ mul32 H1 (B ^ 25), L1 ^^^ X1)
      (L2 ^^^ mul32 H2 (B ^ 25), L2 ^^^ X2) := by
  rw [byCoeff_eq h0 h1 h2]
  simp only [Nat.shiftLeft_xor_distrib, Nat.xor_mod_two_pow, ← Nat.shiftLeft_add, Nat.reduceAdd]
  rw [shift_mod l0 (by decide), shift_mod l1 (by decide), shift_mod l2 (by decide),
    shift_mod x0 (by decide), shift_mod x1 (by decide), shift_mod x2 (by decide)]
  simp only [wordT, Nat.shiftLeft_xor_distrib]
  simp only [Nat.xor_assoc, Nat.xor_comm, xor_swap]

theorem mul32_xor3 {a b c z : Nat} (ha : Packed a) (hb : Packed b) (hc : Packed c) (hz : Packed z) :
    mul32 (a ^^^ b ^^^ c) z = mul32 a z ^^^ mul32 b z ^^^ mul32 c z := by
  rw [mul32_xor (ha.xor hb) hc hz, mul32_xor ha hb hz]

theorem comp0 (h0 : Valid u0) (h1 : Valid u1) (h2 : Valid u2) (g0 : Valid v0) (g1 : Valid v1)
    (g2 : Valid v2) :
    towerAdd (towerMul u0 v0) (towerAdd (towerMul u1 v2) (towerMul u2 v1)) =
      (prod0 u0.1 u1.1 u2.1 v0.1 v1.1 v2.1 ^^^ mul32 (prod0 u0.2 u1.2 u2.2 v0.2 v1.2 v2.2) (B ^ 25),
       prod0 u0.1 u1.1 u2.1 v0.1 v1.1 v2.1 ^^^
         prod0 (u0.2 ^^^ u0.1) (u1.2 ^^^ u1.1) (u2.2 ^^^ u2.1) (v0.2 ^^^ v0.1) (v1.2 ^^^ v1.1)
           (v2.2 ^^^ v2.1)) := by
  simp only [prod0]
  rw [mul32_xor3 (h0.2.mul g0.2) (h1.2.mul g2.2) (h2.2.mul g1.2) packed_coeff]
  apply Prod.ext <;> simp only [towerAdd_eq, towerMul] <;>
    simp only [Nat.xor_assoc, Nat.xor_comm, xor_swap]

theorem mul32_xor4 {a b c d z : Nat} (ha : Packed a) (hb : Packed b) (hc : Packed c) (hd : Packed d)
    (hz : Packed z) : mul32 (a ^^^ b ^^^ c ^^^ d) z = mul32 a z ^^^ mul32 b z ^^^ mul32 c z ^^^ mul32 d z := by
  rw [mul32_xor ((ha.xor hb).xor hc) hd hz, mul32_xor3 ha hb hc hz]

theorem mul32_xor5 {a b c d e z : Nat} (ha : Packed a) (hb : Packed b) (hc : Packed c) (hd : Packed d)
    (he : Packed e) (hz : Packed z) :
    mul32 (a ^^^ b ^^^ c ^^^ d ^^^ e) z = mul32 a z ^^^ mul32 b z ^^^ mul32 c z ^^^ mul32 d z ^^^ mul32 e z := by
  rw [mul32_xor (((ha.xor hb).xor hc).xor hd) he hz, mul32_xor4 ha hb hc hd hz]

theorem comp1 (h0 : Valid u0) (h1 : Valid u1) (h2 : Valid u2) (g0 : Valid v0) (g1 : Valid v1)
    (g2 : Valid v2) :
    towerAdd (towerMul u0 v1) (towerAdd (towerMul u1 v0) (towerAdd (towerMul u1 v2)
      (towerAdd (towerMul u2 v1) (towerMul u2 v2)))) =
      (prod1 u0.1 u1.1 u2.1 v0.1 v1.1 v2.1 ^^^ mul32 (prod1 u0.2 u1.2 u2.2 v0.2 v1.2 v2.2) (B ^ 25),
       prod1 u0.1 u1.1 u2.1 v0.1 v1.1 v2.1 ^^^
         prod1 (u0.2 ^^^ u0.1) (u1.2 ^^^ u1.1) (u2.2 ^^^ u2.1) (v0.2 ^^^ v0.1) (v1.2 ^^^ v1.1)
           (v2.2 ^^^ v2.1)) := by
  simp only [prod1]
  rw [mul32_xor5 (h0.2.mul g1.2) (h1.2.mul g0.2) (h1.2.mul g2.2) (h2.2.mul g1.2) (h2.2.mul g2.2)
    packed_coeff]
  apply Prod.ext <;> simp only [towerAdd_eq, towerMul] <;>
    simp only [Nat.xor_assoc, Nat.xor_comm, xor_swap]

theorem comp2 (h0 : Valid u0) (h1 : Valid u1) (h2 : Valid u2) (g0 : Valid v0) (g1 : Valid v1)
    (g2 : Valid v2) :
    towerAdd (towerMul u0 v2) (towerAdd (towerMul u1 v1) (towerAdd (towerMul u2 v0) (towerMul u2 v2))) =
      (prod2 u0.1 u1.1 u2.1 v0.1 v1.1 v2.1 ^^^ mul32 (prod2 u0.2 u1.2 u2.2 v0.2 v1.2 v2.2) (B ^ 25),
       prod2 u0.1 u1.1 u2.1 v0.1 v1.1 v2.1 ^^^
         prod2 (u0.2 ^^^ u0.1) (u1.2 ^^^ u1.1) (u2.2 ^^^ u2.1) (v0.2 ^^^ v0.1) (v1.2 ^^^ v1.1)
           (v2.2 ^^^ v2.1)) := by
  simp only [prod2]
  rw [mul32_xor4 (h0.2.mul g2.2) (h1.2.mul g1.2) (h2.2.mul g0.2) (h2.2.mul g2.2) packed_coeff]
  apply Prod.ext <;> simp only [towerAdd_eq, towerMul] <;>
    simp only [Nat.xor_assoc, Nat.xor_comm, xor_swap]

theorem productNat_wordT (h0 : Valid u0) (h1 : Valid u1) (h2 : Valid u2) (g0 : Valid v0)
    (g1 : Valid v1) (g2 : Valid v2) :
    productNat (wordT u0 u1 u2) (wordT v0 v1 v2) =
      wordT (towerAdd (towerMul u0 v0) (towerAdd (towerMul u1 v2) (towerMul u2 v1)))
        (towerAdd (towerMul u0 v1) (towerAdd (towerMul u1 v0) (towerAdd (towerMul u1 v2)
          (towerAdd (towerMul u2 v1) (towerMul u2 v2)))))
        (towerAdd (towerMul u0 v2) (towerAdd (towerMul u1 v1) (towerAdd (towerMul u2 v0)
          (towerMul u2 v2)))) := by
  dsimp only [productNat]
  rw [cubic_side0 h0 h1 h2 g0 g1 g2, cubic_side1 h0 h1 h2 g0 g1 g2, cubic_side2 h0 h1 h2 g0 g1 g2,
    karat_eq h0.1 h1.1 h2.1 g0.1 g1.1 g2.1, karat_eq h0.2 h1.2 h2.2 g0.2 g1.2 g2.2,
    karat_eq (h0.2.xor h0.1) (h1.2.xor h1.1) (h2.2.xor h2.1) (g0.2.xor g0.1) (g1.2.xor g1.1)
      (g2.2.xor g2.1),
    comp0 h0 h1 h2 g0 g1 g2, comp1 h0 h1 h2 g0 g1 g2, comp2 h0 h1 h2 g0 g1 g2]
  exact assemble (packed_prod0 h0.1 h1.1 h2.1 g0.1 g1.1 g2.1) (packed_prod1 h0.1 h1.1 h2.1 g0.1 g1.1 g2.1)
    (packed_prod2 h0.1 h1.1 h2.1 g0.1 g1.1 g2.1) (packed_prod0 h0.2 h1.2 h2.2 g0.2 g1.2 g2.2)
    (packed_prod1 h0.2 h1.2 h2.2 g0.2 g1.2 g2.2) (packed_prod2 h0.2 h1.2 h2.2 g0.2 g1.2 g2.2)
    (packed_prod0 (h0.2.xor h0.1) (h1.2.xor h1.1) (h2.2.xor h2.1) (g0.2.xor g0.1) (g1.2.xor g1.1)
      (g2.2.xor g2.1))
    (packed_prod1 (h0.2.xor h0.1) (h1.2.xor h1.1) (h2.2.xor h2.1) (g0.2.xor g0.1) (g1.2.xor g1.1)
      (g2.2.xor g2.1))
    (packed_prod2 (h0.2.xor h0.1) (h1.2.xor h1.1) (h2.2.xor h2.1) (g0.2.xor g0.1) (g1.2.xor g1.1)
      (g2.2.xor g2.1))

end Product

/-- **Stage B, arithmetic.** What `P3Wide.productFn` computes from the packed words of `x` and
`y` is the packed word of `x * y` in `F`. -/
theorem product_rep (x y : F) : productNat (rep x) (rep y) = rep (mul x y) := by
  apply induction_limbs x; intro a0 a1 a2
  apply induction_limbs y; intro b0 b1 b2
  rw [mul_limbs, rep_limbs, rep_limbs, rep_limbs]
  simp only [tw_add, tw_mul]
  exact productNat_wordT (tw_valid a0) (tw_valid a1) (tw_valid a2) (tw_valid b0) (tw_valid b1)
    (tw_valid b2)


/-! ## The words `P3Wide.readPacked` writes -/

theorem spread_wire : P3Wide.spread 0xad3bdf55 = wire.1 ∧ P3Wide.spread 0x3bfecd82 = wire.2 := by
  decide +kernel

theorem coeff_eq : P3Wide.coeff = B ^ 25 := by decide

/-- A packed word and a packed word moved up one bit share no set bit, so `OR` is `XOR`. -/
theorem or_shift_one {x y : Nat} (hx : Sparse x) (hy : Sparse y) : x ||| (y <<< 1) = x ^^^ (y <<< 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_xor]
  cases hxj : x.testBit j <;> cases hyj : (y <<< 1).testBit j
  · rfl
  · rfl
  · rfl
  · exfalso
    rw [Nat.testBit_shiftLeft] at hyj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hyj
    have a := hx j hxj
    have b := hy (j - 1) hyj.2
    omega

/-- **`P3Wide.nextPower` multiplies by the wire generator** on the word of a tower coefficient. -/
theorem nextPower_J {u : Tower} (hu : Valid u) : P3Wide.nextPower (J u) = J (towerMul u wire) := by
  obtain ⟨w1, w2⟩ := spread_wire
  have ha : J u &&& P3Wide.mask = u.1 := by
    have := plane_eq hu valid_zero valid_zero 0 (by decide)
    rw [Nat.shiftRight_zero] at this
    rw [mask_eq, Nat.and_comm]; simpa [J] using this
  have hb : (J u >>> 1) &&& P3Wide.mask = u.2 := by
    have := plane_eq hu valid_zero valid_zero 1 (by decide)
    rw [mask_eq, Nat.and_comm]; simpa [J] using this
  have f (k j : Nat) : (k * j % P3Wide.modulus) &&& P3Wide.mask = mul32 k j := by
    rw [modulus_eq, mask_eq]; rfl
  have hw : Valid wire := ⟨packed_spread _, packed_spread _⟩
  have comm : mul32 (B ^ 25) (mul32 u.2 wire.2) = mul32 (mul32 u.2 wire.2) (B ^ 25) := by
    unfold mul32; rw [Nat.mul_comm]
  simp only [P3Wide.nextPower, ha, hb, f, w1, w2, coeff_eq, comm]
  rw [or_shift_one (Packed.sparse ((hu.1.mul hw.1).xor ((hu.2.mul hw.2).mul packed_coeff)))
    (Packed.sparse ((hu.1.mul hw.1).xor ((hu.1.xor hu.2).mul (hw.1.xor hw.2))))]
  simp only [J, wordT, towerMul, Nat.zero_shiftLeft, Nat.xor_zero]

/-- The array `P3Wide.columns` after `n` of its steps: `J (wirePow k)` at every index `k ≤ n`. -/
theorem columns_steps : ∀ n : Nat,
    let xs := (List.range n).foldl (fun xs _ => xs.push (P3Wide.nextPower xs.back!)) #[1]
    xs.size = n + 1 ∧ xs.back! = J (wirePow n) ∧ ∀ k, k < n + 1 → xs[k]! = J (wirePow k)
  | 0 => by
    refine ⟨rfl, by decide, fun k hk => ?_⟩
    rw [show k = 0 by omega]; decide
  | n + 1 => by
    obtain ⟨hs, hb, hk⟩ := columns_steps n
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hs hb hk ⊢
    generalize (List.range n).foldl (fun xs _ => xs.push (P3Wide.nextPower xs.back!)) #[1] = xs at hs hb hk ⊢
    have hnext : P3Wide.nextPower xs.back! = J (wirePow (n + 1)) := by
      rw [hb, nextPower_J (wire_valid n)]; rfl
    refine ⟨by rw [Array.size_push, hs], by rw [Array.back!_push, hnext], fun k hk' => ?_⟩
    rw [getElem!_pos (xs.push _) k (by rw [Array.size_push, hs]; omega)]
    by_cases e : k < n + 1
    · rw [Array.getElem_push_lt (by omega), ← getElem!_pos xs k (by omega), hk k e]
    · have : k = xs.size := by omega
      subst this
      rw [Array.getElem_push_eq, hnext, hs]

/-- The words `P3Wide.readPacked`'s tables are built from: `columns[i]` is `X^i` in the tower, as a
word. `nextPower_J` gives each step, so nothing is evaluated. -/
theorem columns_eq : ∀ i : Fin 64, P3Wide.columns[i.val]! = J (wirePow i.val) :=
  fun i => (columns_steps 63).2.2 i.val i.isLt

theorem pack64_prefix (x : Nat) : ∀ n, n ≤ 64 →
    (List.range n).foldl (fun a i => if x.testBit i then a ^^^ P3Wide.columns[i]! else a) 0 =
      J (encode n x)
  | 0, _ => by simp [encode, J, wordT]
  | n+1, h => by
    rw [List.range_succ, List.foldl_append, pack64_prefix x n (by omega), List.foldl_cons,
      List.foldl_nil, encode]
    split
    · rw [J_add, columns_eq ⟨n, by omega⟩]
    · rfl

/-- `P3Wide.pack64`, the table generator of `readPacked`, is the tower coefficient as a word. -/
theorem pack64_eq (x : Nat) : P3Wide.pack64 x = J (encode 64 x) := pack64_prefix x 64 (Nat.le_refl _)

/-- **Stage A, layout.** The packed word of `limbs a b c` is the `pack64` of each limb shifted by
`2k`, as `P3Wide.readPacked` assembles a three-limb field element. -/
theorem rep_pack64 (a b c : GF2_64) :
    rep (limbs a b c) =
      P3Wide.pack64 a.val ^^^ (P3Wide.pack64 b.val <<< 2) ^^^ (P3Wide.pack64 c.val <<< 4) := by
  rw [rep_limbs, pack64_eq, pack64_eq, pack64_eq]
  simp only [wordT, J, tw, Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, Nat.zero_shiftLeft,
    Nat.xor_zero, Nat.reduceAdd]
  simp only [Nat.xor_assoc]

#assert_std_axioms rep_add rep_inj rep_lt product_rep rep_pack64

end Dreggference.Evm.P3WideField
