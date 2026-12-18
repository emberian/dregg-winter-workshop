import Dsig.Curves.Limbs

/-!
# `Dsig.Curves.Fp25519` — multiplication modulo `2^255 - 19` as an `SLBC` fragment

`fieldMul a b base` multiplies two field elements held as four 64-bit words each (any value below
`2^256`, so inputs need not be reduced) and leaves a product congruent modulo `p = 2^255 - 19` in
four fresh words, again below `2^256`. It has no carry chain: the prover writes the quotient and
the remainder of `a * b` by `p` as advice, and two sum rows of the multiplier
(`Dsig.Compiler.SlabSum.SumRow`) check `a * b = q p + r` over the integers.

* **Row M**, modulo the multiplier's order `2^320 - 1`: `a b ≡ p q + r`, one product of two
  256-bit runs against two runs.
* **Row N**, exact: the same equation modulo `2^200`. Modulo `2^200`, `a b` depends only on the
  partial products `a_lo b_lo + 2^128 (a_lo b_hi + a_hi b_lo)` of the 128-bit halves taken to 72
  bits (`mul_low`), and `p q ≡ -19 q`, so the row is
  `a_lo b_lo + 2^128 (a_lo' b_hi' + a_hi' b_lo') + 19 q' = r' + 2^200 t` over runs of 128, 72 and
  200 bits and a carry `t` of 74 bits; neither side reaches the order.

Both sides of `a b = p q + r` are below `(2^320 - 1) 2^200`, which is coprime to the order, so the
two congruences make it an equation (`Dsig.Compiler.SlabSum.eq_of_row_and_low`).

Words from `base`: `r` (four), `q` (five, 258 bits), `t` (two, 74 bits). The witness is the hint
`mulModHint` on the eight input words; the rows check it.

`fieldMul_sound`: every witness trace on which the fragment's rows hold has
`val a * val b = val out + p * q`. The words of `out` are `fieldMulOut base`.
-/

namespace Dsig.Curves.Fp25519

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl Dsig.Curves
open Dsig.Compiler.SlabSum (BitRun ProdTerm LinTerm SumRow wordsVal negWeight order)

set_option autoImplicit false
set_option exponentiation.threshold 1024

/-- The field prime. -/
def p : Nat := 2 ^ 255 - 19

def W (i : Nat) : SlabLin := SlabLin.word i
def Z : SlabLin := SlabLin.zero

/-- Value of four words. -/
def val4 (w : Nat → BitVec 64) (x0 x1 x2 x3 : Nat) : Nat := limbVal w [W x0, W x1, W x2, W x3]

/-! ## Layout (offsets from `base`) -/

/-- Number of words one `fieldMul` uses, from `base`. -/
def fieldMulWords : Nat := 11

/-- The output words of `fieldMul … base`: the remainder `r`. -/
def fieldMulOut (base : Nat) : List Nat := [base, base + 1, base + 2, base + 3]

/-- The quotient `q`, 258 bits in five words. -/
def qWords (base : Nat) : List Nat := [base + 4, base + 5, base + 6, base + 7, base + 8]

/-- The carry `t` of row N, 74 bits in two words. -/
def tWords (base : Nat) : List Nat := [base + 9, base + 10]

/-- Hint kind of the field multiplication: word `k` of `r` (`k < 4`), `q` (`4 <= k < 9`) or `t`
(`9 <= k < 11`) for the eight argument words `a ++ b`. -/
def mulModHint : Nat := 6

/-! ## The rows -/

def run (words : List Nat) (bits : Nat) : BitRun := ⟨words, bits⟩

/-- Row M: `a b ≡ p q + r (mod 2^320 - 1)`. -/
def rowM (a b : List Nat) (base : Nat) : SumRow :=
  ⟨[⟨1, run a 256, run b 256⟩], [⟨p, run (qWords base) 258⟩, ⟨1, run (fieldMulOut base) 256⟩]⟩

/-- Row N: `a_lo b_lo + 2^128 (a_lo' b_hi' + a_hi' b_lo') ≡ r' + 2^200 t - 19 q'`, the primes the
low 72 or 200 bits. -/
def rowN (a b : List Nat) (base : Nat) : SumRow :=
  ⟨[⟨1, run (a.take 2) 128, run (b.take 2) 128⟩, ⟨2 ^ 128, run (a.take 2) 72, run (b.drop 2) 72⟩,
      ⟨2 ^ 128, run (a.drop 2) 72, run (b.take 2) 72⟩],
    [⟨1, run (fieldMulOut base) 200⟩, ⟨2 ^ 200, run (tWords base) 74⟩,
      ⟨negWeight 320 19, run ((qWords base).take 4) 200⟩]⟩

/-- **The field multiplication fragment.** Inputs: the words `a` and `b` (four each). -/
def fieldMul (a b : List Nat) (base : Nat) : Piece :=
  ⟨[], [.sum (rowM a b base), .sum (rowN a b base)],
    (List.range 11).map fun k => (base + k, .hint mulModHint ((a ++ b).map W) k)⟩

/-! ## Soundness -/

section Sound

variable (w : Nat → BitVec 64)

@[simp] theorem eval_W (i : Nat) : (W i).eval w = w i := eval_word w i
@[simp] theorem eval_Z : Z.eval w = 0#64 := rfl
theorem cinVal_Z : cinVal w Z = 0 := cinVal_zero w
theorem cinOk_Z : CinOk w Z := cinOk_zero w

theorem limbVal_snocZ (xs : List SlabLin) : limbVal w (xs ++ [Z]) = limbVal w xs := by
  rw [limbVal_append]; simp

/-- Adding `ys` at limb `k` of `xs` through a carry chain on `xs.drop k ++ [0]`. -/
theorem accum_sound (xs ys : List SlabLin) (k base : Nat) (hk : k ≤ xs.length)
    (hl : ys.length ≤ xs.length - k + 1)
    (h : (addChain (xs.drop k ++ [Z]) ys base).1.Sat w) :
    limbVal w (xs.take k ++ (addChain (xs.drop k ++ [Z]) ys base).2) =
      limbVal w xs + 2 ^ (64 * k) * limbVal w ys := by
  have hc := addChain_sound (by simpa using hl) h
  rw [limbVal_snocZ] at hc
  rw [limbVal_append, List.length_take, Nat.min_eq_left hk, ← hc, limbVal_take_drop w xs k hk]
  grind

/-- `a b` modulo `M K` from the halves, when `M^2` is a multiple of `M K`: only the low `K`
part of the cross terms counts. -/
theorem mul_low (A0 A1 B0 B1 M K L : Nat) (hM : M * M = M * K * L) :
    (A0 + M * A1) * (B0 + M * B1) % (M * K) =
      (A0 * B0 + M * ((A0 % K) * (B1 % K) + (A1 % K) * (B0 % K))) % (M * K) := by
  have expand : (A0 + M * A1) * (B0 + M * B1) =
      A0 * B0 + M * (A0 * B1 + A1 * B0) + M * K * (L * (A1 * B1)) := by
    have e0 : (A0 + M * A1) * (B0 + M * B1) = A0 * B0 + M * (A0 * B1 + A1 * B0) + M * M * (A1 * B1) := by
      grind
    rw [e0, hM, Nat.mul_assoc (M * K) L]
  have hx : (A0 * B1 + A1 * B0) % K = ((A0 % K) * (B1 % K) + (A1 % K) * (B0 % K)) % K := by
    rw [Nat.add_mod, Nat.mul_mod A0, Nat.mul_mod A1, ← Nat.add_mod]
  have hm : ∀ X Y : Nat, X % K = Y % K → (M * X) % (M * K) = (M * Y) % (M * K) := by
    intro X Y h
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h]
  rw [expand, Nat.add_mul_mod_self_left, Nat.add_mod, hm _ _ hx, ← Nat.add_mod]

/-- Four words are their low two plus `2^128` times their high two. -/
theorem wordsVal_four (x0 x1 x2 x3 : Nat) :
    wordsVal w [x0, x1, x2, x3] = wordsVal w [x0, x1] + 2 ^ 128 * wordsVal w [x2, x3] := by
  simp only [Dsig.Compiler.SlabSum.wordsVal_cons, Dsig.Compiler.SlabSum.wordsVal_nil]
  have : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
  rw [this]; grind

theorem wordsVal_five (x0 x1 x2 x3 x4 : Nat) :
    wordsVal w [x0, x1, x2, x3, x4] = wordsVal w [x0, x1, x2, x3] + 2 ^ 256 * wordsVal w [x4] := by
  simp only [Dsig.Compiler.SlabSum.wordsVal_cons, Dsig.Compiler.SlabSum.wordsVal_nil]
  have : (2 : Nat) ^ 256 = 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * 2 ^ 64 := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  rw [this]; grind

theorem run_val (words : List Nat) (bits : Nat) : (run words bits).val w = wordsVal w words % 2 ^ bits := rfl

/-- **Soundness of `fieldMul`.** On every witness trace that satisfies the fragment's rows, the
output words `fieldMulOut base` hold a value `r` with `a * b = r + p * q` for `q` the value of
the quotient's 258 bits (`a`, `b` any four-word values): the output is `a * b` modulo `p`, up to a
multiple of `p` below `2^256`. -/
theorem fieldMul_sound {a0 a1 a2 a3 b0 b1 b2 b3 base : Nat}
    (h : (fieldMul [a0, a1, a2, a3] [b0, b1, b2, b3] base).Sat w) :
    ∃ k, val4 w a0 a1 a2 a3 * val4 w b0 b1 b2 b3 =
      val4 w base (base + 1) (base + 2) (base + 3) + p * k := by
  have hM : (rowM [a0, a1, a2, a3] [b0, b1, b2, b3] base).Sat 320 w :=
    h.2 (.sum _) (List.mem_cons_self ..)
  have hN : (rowN [a0, a1, a2, a3] [b0, b1, b2, b3] base).Sat 320 w :=
    h.2 (.sum _) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  -- The values.
  obtain ⟨A0, hA0⟩ : ∃ v, v = wordsVal w [a0, a1] := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ v, v = wordsVal w [a2, a3] := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ v, v = wordsVal w [b0, b1] := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ v, v = wordsVal w [b2, b3] := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ v, v = wordsVal w (fieldMulOut base) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ v, v = wordsVal w (qWords base) % 2 ^ 258 := ⟨_, rfl⟩
  obtain ⟨Q4, hQ4⟩ : ∃ v, v = wordsVal w ((qWords base).take 4) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ v, v = wordsVal w (tWords base) % 2 ^ 74 := ⟨_, rfl⟩
  have lA0 : A0 < 2 ^ 128 := hA0 ▸ Dsig.Compiler.SlabSum.wordsVal_lt w [a0, a1]
  have lA1 : A1 < 2 ^ 128 := hA1 ▸ Dsig.Compiler.SlabSum.wordsVal_lt w [a2, a3]
  have lB0 : B0 < 2 ^ 128 := hB0 ▸ Dsig.Compiler.SlabSum.wordsVal_lt w [b0, b1]
  have lB1 : B1 < 2 ^ 128 := hB1 ▸ Dsig.Compiler.SlabSum.wordsVal_lt w [b2, b3]
  have lR : R < 2 ^ 256 := hR ▸ Dsig.Compiler.SlabSum.wordsVal_lt w (fieldMulOut base)
  have lQ : Q < 2 ^ 258 := hQ ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
  have lT : T < 2 ^ 74 := hT ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
  have eA : wordsVal w [a0, a1, a2, a3] = A0 + 2 ^ 128 * A1 := by rw [wordsVal_four, hA0, hA1]
  have eB : wordsVal w [b0, b1, b2, b3] = B0 + 2 ^ 128 * B1 := by rw [wordsVal_four, hB0, hB1]
  have l4 : ∀ x0 x1 x2 x3 : Nat, wordsVal w [x0, x1, x2, x3] < 2 ^ 256 := fun x0 x1 x2 x3 => by
    have := Dsig.Compiler.SlabSum.wordsVal_lt w [x0, x1, x2, x3]
    simpa using this
  have lA : A0 + 2 ^ 128 * A1 < 2 ^ 256 := eA ▸ l4 a0 a1 a2 a3
  have lB : B0 + 2 ^ 128 * B1 < 2 ^ 256 := eB ▸ l4 b0 b1 b2 b3
  have hva : wordsVal w [a0, a1, a2, a3] % 2 ^ 256 = A0 + 2 ^ 128 * A1 := by
    rw [Nat.mod_eq_of_lt (l4 _ _ _ _), eA]
  have hvb : wordsVal w [b0, b1, b2, b3] % 2 ^ 256 = B0 + 2 ^ 128 * B1 := by
    rw [Nat.mod_eq_of_lt (l4 _ _ _ _), eB]
  have hvr : wordsVal w (fieldMulOut base) % 2 ^ 256 = R := by
    rw [Nat.mod_eq_of_lt (hR ▸ lR), hR]
  -- `q` modulo `2^200` is its low four words modulo `2^200`.
  have eQ : Q % 2 ^ 200 = Q4 % 2 ^ 200 := by
    rw [hQ, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide)), hQ4]
    simp only [qWords, List.take_succ_cons, List.take_zero]
    rw [wordsVal_five]
    rw [show (2 : Nat) ^ 256 = 2 ^ 200 * 2 ^ 56 by rw [← Nat.pow_add], Nat.mul_assoc,
      Nat.add_mul_mod_self_left]
  -- Row M: `a b ≡ p q + r` modulo the order.
  have rM : ((A0 + 2 ^ 128 * A1) * (B0 + 2 ^ 128 * B1)) % order 320 = (p * Q + R) % order 320 := by
    have := hM
    simp only [SumRow.Sat, rowM, Dsig.Compiler.SlabSum.prodsVal_cons, Dsig.Compiler.SlabSum.prodsVal_nil,
      Dsig.Compiler.SlabSum.linsVal_cons, Dsig.Compiler.SlabSum.linsVal_nil, run_val, hva, hvb, hvr,
      ← hQ] at this
    simpa only [Nat.one_mul, Nat.add_zero] using this
  -- Row N: exact, `P + 19 q' = r' + 2^200 t`.
  obtain ⟨P, hP⟩ : ∃ v, v = A0 * B0 + 2 ^ 128 * ((A0 % 2 ^ 72) * (B1 % 2 ^ 72) + (A1 % 2 ^ 72) * (B0 % 2 ^ 72)) :=
    ⟨_, rfl⟩
  have rN : P + 19 * (Q4 % 2 ^ 200) = R % 2 ^ 200 + 2 ^ 200 * T := by
    have := hN
    simp only [SumRow.Sat, rowN, Dsig.Compiler.SlabSum.prodsVal_cons, Dsig.Compiler.SlabSum.prodsVal_nil,
      Dsig.Compiler.SlabSum.linsVal_cons, Dsig.Compiler.SlabSum.linsVal_nil, run_val,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, ← hA0, ← hA1, ← hB0,
      ← hB1, ← hR, ← hT, ← hQ4, Nat.mod_eq_of_lt lA0, Nat.mod_eq_of_lt lB0] at this
    have e : (1 * (A0 * B0) + (2 ^ 128 * (A0 % 2 ^ 72 * (B1 % 2 ^ 72)) +
        (2 ^ 128 * (A1 % 2 ^ 72 * (B0 % 2 ^ 72)) + 0))) = P := by rw [hP]; omega
    rw [e, show 1 * (R % 2 ^ 200) + (2 ^ 200 * T + (negWeight 320 19 * (Q4 % 2 ^ 200) + 0)) =
      (R % 2 ^ 200 + 2 ^ 200 * T) + negWeight 320 19 * (Q4 % 2 ^ 200) by grind] at this
    have hs := Dsig.Compiler.SlabSum.sat_neg (by decide) this
    -- Both sides are below the order.
    have l72 : ∀ x y : Nat, x % 2 ^ 72 * (y % 2 ^ 72) < 2 ^ 144 := fun x y => by
      have := Nat.mul_lt_mul'' (Nat.mod_lt x (Nat.two_pow_pos 72)) (Nat.mod_lt y (Nat.two_pow_pos 72))
      rwa [← Nat.pow_add] at this
    have lab : A0 * B0 < 2 ^ 256 := by
      have := Nat.mul_lt_mul'' lA0 lB0; rwa [← Nat.pow_add] at this
    have lP : P < 2 ^ 274 := by
      have h1 := l72 A0 B1
      have h2 := l72 A1 B0
      have h3 : 2 ^ 128 * (A0 % 2 ^ 72 * (B1 % 2 ^ 72) + A1 % 2 ^ 72 * (B0 % 2 ^ 72)) < 2 ^ 128 * 2 ^ 145 :=
        Nat.mul_lt_mul_of_pos_left (by
          have : (2 : Nat) ^ 145 = 2 ^ 144 + 2 ^ 144 := by rw [Nat.pow_succ]
          omega) (Nat.two_pow_pos _)
      rw [← Nat.pow_add] at h3
      have : (2 : Nat) ^ 256 + 2 ^ 273 ≤ 2 ^ 274 := by decide
      omega
    have lq : 19 * (Q4 % 2 ^ 200) < 2 ^ 205 := by
      have := Nat.mod_lt Q4 (Nat.two_pow_pos 200)
      have : (19 : Nat) * 2 ^ 200 ≤ 2 ^ 205 := by decide
      omega
    have lr : R % 2 ^ 200 + 2 ^ 200 * T < 2 ^ 275 := by
      have := Nat.mod_lt R (Nat.two_pow_pos 200)
      have h2 : 2 ^ 200 * T < 2 ^ 200 * 2 ^ 74 := Nat.mul_lt_mul_of_pos_left lT (Nat.two_pow_pos _)
      rw [← Nat.pow_add] at h2
      have : (2 : Nat) ^ 200 + 2 ^ 274 ≤ 2 ^ 275 := by decide
      omega
    have ho : (2 : Nat) ^ 275 < order 320 := by decide +kernel
    rwa [Nat.mod_eq_of_lt (show P + 19 * (Q4 % 2 ^ 200) < order 320 by omega),
      Nat.mod_eq_of_lt (show R % 2 ^ 200 + 2 ^ 200 * T < order 320 by omega)] at hs
  -- Modulo `2^200`: `a b ≡ p q + r`.
  have low : ((A0 + 2 ^ 128 * A1) * (B0 + 2 ^ 128 * B1)) % 2 ^ 200 = (p * Q + R) % 2 ^ 200 := by
    have e200 : (2 : Nat) ^ 200 = 2 ^ 128 * 2 ^ 72 := by rw [← Nat.pow_add]
    have hsq : (2 : Nat) ^ 128 * 2 ^ 128 = 2 ^ 128 * 2 ^ 72 * 2 ^ 56 := by
      simp only [← Nat.pow_add]
    have hl := mul_low A0 A1 B0 B1 (2 ^ 128) (2 ^ 72) (2 ^ 56) hsq
    rw [← e200, ← hP] at hl
    -- `p q + r + 19 q = 2^255 q + r ≡ r` and `P + 19 q ≡ r`, modulo `2^200`.
    have hp : p * Q + R + 19 * Q = 2 ^ 200 * (2 ^ 55 * Q) + R := by
      have : p + 19 = 2 ^ 255 := by decide +kernel
      rw [show 2 ^ 200 * (2 ^ 55 * Q) = 2 ^ 255 * Q by rw [← Nat.mul_assoc, ← Nat.pow_add], ← this]
      grind
    have h1 : (P + 19 * Q) % 2 ^ 200 = R % 2 ^ 200 := by
      have hq : P + 19 * Q = (P + 19 * (Q4 % 2 ^ 200)) + 2 ^ 200 * (19 * (Q / 2 ^ 200)) := by
        have := Nat.mod_add_div Q (2 ^ 200)
        rw [← eQ]
        omega
      rw [hq, Nat.add_mul_mod_self_left, rN, Nat.add_mul_mod_self_left, Nat.mod_mod]
    have h2 : (p * Q + R + 19 * Q) % 2 ^ 200 = R % 2 ^ 200 := by
      rw [hp, Nat.add_comm, Nat.add_mul_mod_self_left]
    rw [hl]
    exact Dsig.Compiler.SlabSum.mod_add_right_cancel (h1.trans h2.symm)
  -- The two congruences make an equation.
  have eq : (A0 + 2 ^ 128 * A1) * (B0 + 2 ^ 128 * B1) = p * Q + R := by
    apply Dsig.Compiler.SlabSum.eq_of_row_and_low _ _ rM low
    · have h := Nat.mul_lt_mul'' lA lB
      have e : (2 : Nat) ^ 256 * 2 ^ 256 ≤ order 320 * 2 ^ 200 := by decide +kernel
      exact Nat.lt_of_lt_of_le h e
    · have h1 : p * Q ≤ p * (2 ^ 258 - 1) := Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt lQ)
      have e : p * (2 ^ 258 - 1) + 2 ^ 256 ≤ order 320 * 2 ^ 200 := by decide +kernel
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt h1 lR) e
  refine ⟨Q, ?_⟩
  have va : val4 w a0 a1 a2 a3 = A0 + 2 ^ 128 * A1 := by
    rw [val4, ← eA, show [W a0, W a1, W a2, W a3] = wordsLin [a0, a1, a2, a3] from rfl, limbVal_wordsLin_eq]
  have vb : val4 w b0 b1 b2 b3 = B0 + 2 ^ 128 * B1 := by
    rw [val4, ← eB, show [W b0, W b1, W b2, W b3] = wordsLin [b0, b1, b2, b3] from rfl, limbVal_wordsLin_eq]
  have vr : val4 w base (base + 1) (base + 2) (base + 3) = R := by
    rw [val4, hR, show [W base, W (base + 1), W (base + 2), W (base + 3)] = wordsLin (fieldMulOut base) from rfl,
      limbVal_wordsLin_eq]
  rw [va, vb, vr, eq, Nat.add_comm]

theorem fieldMul_mod {a0 a1 a2 a3 b0 b1 b2 b3 base : Nat}
    (h : (fieldMul [a0, a1, a2, a3] [b0, b1, b2, b3] base).Sat w) :
    val4 w base (base + 1) (base + 2) (base + 3) % p =
      val4 w a0 a1 a2 a3 * val4 w b0 b1 b2 b3 % p := by
  obtain ⟨k, hk⟩ := fieldMul_sound w h
  rw [hk, Nat.add_mul_mod_self_left]

end Sound

/-- The two sides of `a * b = q * p + r` for four-word `a`, `b`, a `q` of 258 bits and a
four-word `r` are below `(2^320 - 1) * 2^200`. -/
theorem p25519_sides_lt {a b q r : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (hq : q < 2 ^ 258)
    (hr : r < 2 ^ 256) :
    a * b < order 320 * 2 ^ 200 ∧ q * p + r < order 320 * 2 ^ 200 := by
  have h1 : a * b < 2 ^ 256 * 2 ^ 256 := Nat.mul_lt_mul'' ha hb
  have h2 : q * p ≤ 2 ^ 258 * p := Nat.mul_le_mul_right _ (Nat.le_of_lt hq)
  have e1 : (2 : Nat) ^ 256 * 2 ^ 256 ≤ order 320 * 2 ^ 200 := by decide +kernel
  have e2 : (2 : Nat) ^ 258 * p + 2 ^ 256 ≤ order 320 * 2 ^ 200 := by decide +kernel
  exact ⟨Nat.lt_of_lt_of_le h1 e1, Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt h2 hr) e2⟩

/-- A quotient of a four-word product by `p` fits its 258 bits, so every pair of four-word
values has a satisfying witness for row M. -/
theorem quotient_fits {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) : a * b / p < 2 ^ 258 := by
  have h1 : a * b < 2 ^ 256 * 2 ^ 256 := Nat.mul_lt_mul'' ha hb
  have : (2 : Nat) ^ 256 * 2 ^ 256 ≤ 2 ^ 258 * p := by decide +kernel
  exact Nat.div_lt_of_lt_mul (Nat.mul_comm (2 ^ 258) p ▸ Nat.lt_of_lt_of_le h1 this)

end Dsig.Curves.Fp25519
