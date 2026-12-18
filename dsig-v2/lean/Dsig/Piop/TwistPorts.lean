-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.Core

/-!
# `Dsig.Piop.TwistPorts` — a vectorized port's word indicator by carry matrices

A Twist memory port (Binary Jolt §2.5, §5.3) reads or writes the words `A, A + 1, ..., A + n - 1`
while the prover commits only the base `A`, as one-hot digits: digit `i` of width `w_i` is a
vector `e_i` with `e_i v = [A_i = v]`. At the end of Twist's sum-checks the verifier needs the
indicator of each word `A + ℓ` at a random point, which for one address factors over the digits
as `Π_i f_i (digit i)` (`f_i = eq(r_i, ·)`). Adding `ℓ` carries between digits, so it does not
factor; the carry matrix of digit `i`,

  `Λ_i[a][b] = Σ_v e_i v · [⌊(v + ℓ_i + a) / 2^{w_i}⌋ = b] · f_i ((v + ℓ_i + a) % 2^{w_i})`,

is linear in `e_i`, and the `[c][0]` entry of the product `Λ_1 ⋯ Λ_d` (`chainEntry`, a sum over
the carries between digits) is, on one-hot digits:

* `chainEntry_eq_walk`: the value of the carry walk (`walk`): `f_i` at each new digit of the
  sum, the carry passed up, and zero if a carry leaves the top digit;
* `walk_eq_digits`: that walk is `Π_i f_i (digit i of A + ℓ + c)` when `A + ℓ + c < 2^W` and zero
  otherwise (`W` the digits' total width, `A` and `ℓ` the numbers the digit lists spell).

So the verifier's indicator of every word of a port is a product of matrices each linear in one
committed digit, of degree `d` in the committed bits as for one address, and a word past the end
of memory drops out (Binary Jolt Lemma 5.4). `dsig-twist/src/shared.rs` (`Factors`,
`reduction_summand`) evaluates exactly this chain, with the weights over the offsets folded into
the starting row.

Everything is over a `LawfulCommRing` and arbitrary digit functions `f_i`; `Nat` arithmetic gives
the digits.
-/

namespace Dsig.Piop.TwistPorts

set_option autoImplicit false

open CommRingOps LawfulCommRing

variable {R : Type} [LawfulCommRing R]

/-- One digit of a port: its width `w`, the offset's digit `l`, the committed vector `e` (one-hot
at the base's digit for an honest prover) and the verifier's function `f` of the digit's new
value. -/
structure Digit (R : Type) where
  w : Nat
  l : Nat
  e : Nat → R
  f : Nat → R

/-- `Σ_{v < n} g v`. -/
def vsum (g : Nat → R) : Nat → R
  | 0 => zero
  | n + 1 => add (vsum g n) (g n)

/-- The carry matrix's entry `[a][b]`: `Σ_{v < 2^w} e v · [carry out = b] · f (new digit)`. -/
def Digit.entry (D : Digit R) (a b : Nat) : R :=
  vsum (fun v => if (v + D.l + a) / 2 ^ D.w = b then mul (D.e v) (D.f ((v + D.l + a) % 2 ^ D.w)) else zero)
    (2 ^ D.w)

/-- The `[c][b]` entry of the product of the digits' matrices, low digit first: a sum over the
carries between consecutive digits, the carry out of the last digit `b` (`b = 0`: the word's
indicator, `b = 1`: the overflow). -/
def chainEntry : List (Digit R) → Nat → Nat → R
  | [], c, b => if c = b then one else zero
  | D :: Ds, c, b => add (mul (D.entry c 0) (chainEntry Ds 0 b)) (mul (D.entry c 1) (chainEntry Ds 1 b))

/-- The carry walk over digits paired with the base's digits: `f` at each new digit, the carry
passed up, zero unless the carry out of the top digit is `b`. -/
def walk : List (Digit R × Nat) → Nat → Nat → R
  | [], c, b => if c = b then one else zero
  | (D, a) :: ps, c, b => mul (D.f ((a + D.l + c) % 2 ^ D.w)) (walk ps ((a + D.l + c) / 2 ^ D.w) b)

/-- Digit `D` is one-hot at `a`, and both `a` and the offset digit fit the width. -/
def OneHotAt (D : Digit R) (a : Nat) : Prop :=
  a < 2 ^ D.w ∧ D.l < 2 ^ D.w ∧ ∀ v, D.e v = if v = a then one else zero

theorem vsum_zero_of (g : Nat → R) : ∀ n, (∀ v, v < n → g v = zero) → vsum g n = zero
  | 0, _ => rfl
  | n + 1, h => by
    simp only [vsum]
    rw [vsum_zero_of g n (fun v hv => h v (Nat.lt_succ_of_lt hv)), h n (Nat.lt_succ_self n), add_zero]

/-- A sum whose terms vanish except at `a < n` is its `a`-th term. -/
theorem vsum_single (g : Nat → R) (a : Nat) (h : ∀ v, v ≠ a → g v = zero) : ∀ n, a < n → vsum g n = g a
  | 0, ha => absurd ha (Nat.not_lt_zero a)
  | n + 1, ha => by
    simp only [vsum]
    by_cases hn : a = n
    · subst hn
      rw [vsum_zero_of g a (fun v hv => h v (Nat.ne_of_lt hv)), zero_add]
    · rw [vsum_single g a h n (by omega), h n (Ne.symm hn), add_zero]

/-- With a one-hot digit at `a`, the matrix entry `[c][b]` is `f` of the new digit when the carry
out is `b`, zero otherwise. -/
theorem entry_oneHot (D : Digit R) (a c b : Nat) (h : OneHotAt D a) :
    D.entry c b = if (a + D.l + c) / 2 ^ D.w = b then D.f ((a + D.l + c) % 2 ^ D.w) else zero := by
  obtain ⟨ha, _, he⟩ := h
  unfold Digit.entry
  rw [vsum_single _ a (fun v hv => by simp [he v, hv, zero_mul]) _ ha]
  simp [he a, one_mul]

/-- The carry out of a digit with incoming carry at most one is at most one. -/
theorem carry_le_one (D : Digit R) (a c : Nat) (h : OneHotAt D a) (hc : c ≤ 1) : (a + D.l + c) / 2 ^ D.w ≤ 1 := by
  obtain ⟨ha, hl, _⟩ := h
  have hpos : 0 < 2 ^ D.w := Nat.two_pow_pos _
  have : a + D.l + c < 2 * 2 ^ D.w := by omega
  have hlt : (a + D.l + c) / 2 ^ D.w < 2 := (Nat.div_lt_iff_lt_mul hpos).2 this
  omega

/-- **The carry chain is the carry walk.** On one-hot digits, the `[c][b]` entry of the product of
the carry matrices (`c ≤ 1`) is the value of the carry walk from `c` to `b`. -/
theorem chainEntry_eq_walk (b : Nat) : ∀ (ps : List (Digit R × Nat)), (∀ p ∈ ps, OneHotAt p.1 p.2) →
    ∀ c, c ≤ 1 → chainEntry (ps.map Prod.fst) c b = walk ps c b
  | [], _, c, _ => rfl
  | (D, a) :: ps, h, c, hc => by
    have hD : OneHotAt D a := h (D, a) (List.mem_cons_self ..)
    have hps : ∀ p ∈ ps, OneHotAt p.1 p.2 := fun p hp => h p (List.mem_cons_of_mem _ hp)
    simp only [List.map_cons, chainEntry, walk]
    rw [entry_oneHot D a c 0 hD, entry_oneHot D a c 1 hD, chainEntry_eq_walk b ps hps 0 (Nat.zero_le _),
      chainEntry_eq_walk b ps hps 1 (Nat.le_refl _)]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (carry_le_one D a c hD hc) with h0 | h1
    · rw [h0, if_pos rfl, if_neg Nat.zero_ne_one, zero_mul, add_zero]
    · rw [h1, if_neg (Nat.succ_ne_zero 0), if_pos rfl, zero_mul, zero_add]

/-- The total width of the digits. -/
def width : List (Digit R × Nat) → Nat
  | [] => 0
  | (D, _) :: ps => D.w + width ps

/-- The base the digits spell, low digit first. -/
def base : List (Digit R × Nat) → Nat
  | [] => 0
  | (D, a) :: ps => a + 2 ^ D.w * base ps

/-- The offset the digits spell. -/
def offset : List (Digit R × Nat) → Nat
  | [] => 0
  | (D, _) :: ps => D.l + 2 ^ D.w * offset ps

/-- `Π_i f_i (digit i of x)`, digit `i` of width `w_i`, low first. -/
def digitProd : List (Digit R × Nat) → Nat → R
  | [], _ => one
  | (D, _) :: ps, x => mul (D.f (x % 2 ^ D.w)) (digitProd ps (x / 2 ^ D.w))

/-- **The carry walk is the indicator of the word.** It is `Π_i f_i (digit i of A + ℓ + c)` when
`(A + ℓ + c) / 2^W = b` and zero otherwise: with `b = 0` the word, which drops out past the end
of memory; with `b = 1` the overflow. -/
theorem walk_eq_digits (b : Nat) : ∀ (ps : List (Digit R × Nat)) (c : Nat),
    walk ps c b = if (base ps + offset ps + c) / 2 ^ width ps = b then digitProd ps (base ps + offset ps + c) else zero
  | [], c => by
    simp [walk, base, offset, width, digitProd]
  | (D, a) :: ps, c => by
    have hpos : 0 < 2 ^ D.w := Nat.two_pow_pos _
    -- The sum is `s + 2^w (B + L)` with `s = a + l + c` the low digit's sum.
    have hx : base ((D, a) :: ps) + offset ((D, a) :: ps) + c = (a + D.l + c) + 2 ^ D.w * (base ps + offset ps) := by
      simp only [base, offset]; rw [Nat.mul_add]; omega
    have hmod : (base ((D, a) :: ps) + offset ((D, a) :: ps) + c) % 2 ^ D.w = (a + D.l + c) % 2 ^ D.w := by
      rw [hx, Nat.add_mul_mod_self_left]
    have hdiv : (base ((D, a) :: ps) + offset ((D, a) :: ps) + c) / 2 ^ D.w
        = base ps + offset ps + (a + D.l + c) / 2 ^ D.w := by
      rw [hx, Nat.add_mul_div_left _ _ hpos]; omega
    -- The carry out of the top digit: divide by `2^w`, then by `2^W`.
    have htop : (base ((D, a) :: ps) + offset ((D, a) :: ps) + c) / 2 ^ width ((D, a) :: ps)
        = (base ps + offset ps + (a + D.l + c) / 2 ^ D.w) / 2 ^ width ps := by
      show _ / 2 ^ (D.w + width ps) = _
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hdiv]
    rw [show walk ((D, a) :: ps) c b = mul (D.f ((a + D.l + c) % 2 ^ D.w)) (walk ps ((a + D.l + c) / 2 ^ D.w) b) from rfl,
      walk_eq_digits b ps]
    by_cases ht : (base ps + offset ps + (a + D.l + c) / 2 ^ D.w) / 2 ^ width ps = b
    · rw [if_pos ht, if_pos (htop.trans ht)]
      show _ = mul (D.f ((base ((D, a) :: ps) + offset ((D, a) :: ps) + c) % 2 ^ D.w))
        (digitProd ps ((base ((D, a) :: ps) + offset ((D, a) :: ps) + c) / 2 ^ D.w))
      rw [hmod, hdiv]
    · rw [if_neg ht, if_neg (fun h => ht (htop.symm.trans h)), mul_zero]

/-- **The carry matrices give the port's word indicator.** On one-hot digits of the base `A` and an
offset `ℓ` (digit by digit, each below its width), the `[0][0]` entry of the product of the carry
matrices is `Π_i f_i (digit i of A + ℓ)` when `A + ℓ < 2^W`, and zero when the word is past the end
of memory. With `f_i = eq(r_i, ·)` this is `eq(r, A + ℓ)` (or zero). -/
theorem chainEntry_word (ps : List (Digit R × Nat)) (h : ∀ p ∈ ps, OneHotAt p.1 p.2) :
    chainEntry (ps.map Prod.fst) 0 0 =
      if base ps + offset ps < 2 ^ width ps then digitProd ps (base ps + offset ps) else zero := by
  rw [chainEntry_eq_walk 0 ps h 0 (Nat.zero_le _), walk_eq_digits 0 ps 0, Nat.add_zero]
  by_cases hlt : base ps + offset ps < 2 ^ width ps
  · rw [if_pos ((Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).2 hlt), if_pos hlt]
  · rw [if_neg (fun h => hlt ((Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 h)), if_neg hlt]

/-- **The overflow entry.** The `[0][1]` entry is nonzero only when `A + ℓ` reaches past `2^W`
(it is then `f` at the low digits of the sum): `dsig-twist`'s overflow instance requires it to
vanish on every cycle at `ℓ = n - 1`. -/
theorem chainEntry_overflow (ps : List (Digit R × Nat)) (h : ∀ p ∈ ps, OneHotAt p.1 p.2)
    (hfit : base ps + offset ps < 2 ^ width ps) : chainEntry (ps.map Prod.fst) 0 1 = zero := by
  rw [chainEntry_eq_walk 1 ps h 0 (Nat.zero_le _), walk_eq_digits 1 ps 0, Nat.add_zero,
    if_neg (by rw [(Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).2 hfit]; exact Nat.zero_ne_one)]

end Dsig.Piop.TwistPorts
