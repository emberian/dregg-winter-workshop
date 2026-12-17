/-
# `Dsig.Spine.IntMulExponent` — integer multiplication of committed words, argued in the exponent

The relation of one multiplication row of `dsig_slab::intmul::IntMulCo` and the algebra its
argument rests on. A row names three runs of committed bits, `a` (`la` bits), `b` (`lb` bits) and
`c` (`lc` bits), read in place from 64-bit words, and enforces

  `bitsVal a la * bitsVal b lb = bitsVal c lc`   over the natural numbers.

With `g` of multiplicative order `M` (`2^320 - 1` in `GF(2^320)`), the prover exhibits three
product trees over leaves that are `1` or a public or derived power:

* base tree: `prod_s sel a_s (g^(w 2^s)) = g^(w a)` with `w = 2^(lb-1)` (`leafProd_pow_weight`);
* variable-base tree: `prod_i sel b_i ((g^a)^(2^i)) = (g^a)^b` (`leafProd_pow`);
* product tree: `prod_s sel c_s (g^(2^s)) = g^c`.

`row_exact` is the statement the argument reduces to: the variable-base root equals the product
root exactly when the integer relation holds, provided `2^(la+lb) <= M + 1` and `2^lc <= M`
(for `M = 2^320 - 1`: `la + lb <= 320`, `lc <= 319`), so neither side reaches the order.

The variable-base leaves of bit `i` are powers `2^i` of the base, which a sum-check over rows
cannot reach at degree two. `twisted_leaf_column` is the step that removes the power: `j`
squarings of the row-weighted sum of a leaf column equal the same sum with every weight squared
`j` times and the leaf `sel b (g^(a 2^i))` replaced by `1 + b (g^(a 2^(i+j)) + 1)`. With
`i + j = lb - 1` every column refers to the one base `g^(a 2^(lb-1))`, the root of the base tree,
and the squarings fall on the verifier's public weights and on a public masked value, never on a
hidden one (`masked_twist`).

`HasOrder g M` is a hypothesis here. For the generator the Rust uses it is discharged by
computation against the factorization of `2^320 - 1`
(`dsig_slab::intmul::verify_generator_order`, run by the test
`generator_has_order_2_320_minus_1`); it is not a Lean theorem.

The error of the reduction itself (root comparison, the three trees' layer sum-checks, the
column batching, the twisted sum-check, the gather onto the word segment) is the sum of the
per-challenge degrees in `errorNumerator`, over `2^320`; each summand is an instance of
`Dsig.Piop.Twist.sumcheck_sound` or of one linear or multilinear coincidence. That composition
is stated in the Rust module documentation and is not mechanised here.
-/
import Dsig.Piop.TwistChar2
import Dsig.BinField.Algebra

namespace Dsig.Spine.IntMulExponent

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.BinField CommRingOps LawfulCommRing

/-! ## Bits and leaves -/

/-- The number whose `n` low bits are `bit 0 .. bit (n-1)`. -/
def bitsVal (bit : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => bitsVal bit n + (if bit n then 2 ^ n else 0)

theorem bitsVal_lt (bit : Nat → Bool) : ∀ n, bitsVal bit n < 2 ^ n
  | 0 => by simp [bitsVal]
  | n + 1 => by
    have ih := bitsVal_lt bit n
    rw [bitsVal, Nat.pow_succ]
    split <;> omega

variable {R : Type}

/-- A product-tree leaf: `v` when the bit is set, `1` otherwise. -/
def sel [CommRingOps R] (b : Bool) (v : R) : R := if b then v else one

/-- The product of the first `n` leaves `sel (bit i) (base i)`. -/
def leafProd [CommRingOps R] (bit : Nat → Bool) (base : Nat → R) : Nat → R
  | 0 => one
  | n + 1 => mul (leafProd bit base n) (sel (bit n) (base n))

section Ring

variable [LawfulCommRing R]

theorem npow_one (n : Nat) : npow (one : R) n = one := by
  induction n with
  | zero => rfl
  | succ n ih => rw [npow, ih, one_mul]

theorem npow_npow (f : R) (a : Nat) : ∀ b, npow (npow f a) b = npow f (a * b)
  | 0 => rfl
  | b + 1 => by rw [npow, npow_npow f a b, ← npow_add, Nat.mul_succ, Nat.add_comm]

/-- A tree whose leaf `i` is `1` or `f^(w 2^i)` has root `f^(w * bits)`. -/
theorem leafProd_pow_weight (f : R) (w : Nat) (bit : Nat → Bool) :
    ∀ n, leafProd bit (fun i => npow f (w * 2 ^ i)) n = npow f (w * bitsVal bit n)
  | 0 => rfl
  | n + 1 => by
    rw [leafProd, leafProd_pow_weight f w bit n, bitsVal, sel]
    split
    · rw [← npow_add, Nat.mul_add]
    · rw [mul_one, Nat.add_zero]

/-- A tree whose leaf `i` is `1` or `f^(2^i)` has root `f^bits`. -/
theorem leafProd_pow (f : R) (bit : Nat → Bool) (n : Nat) :
    leafProd bit (fun i => npow f (2 ^ i)) n = npow f (bitsVal bit n) := by
  have h := leafProd_pow_weight f 1 bit n
  simpa only [Nat.one_mul] using h

end Ring

/-! ## Exactness below the order -/

/-- `g` has multiplicative order `M`: `g^k = 1` exactly for the multiples of `M`. -/
def HasOrder [CommRingOps R] (g : R) (M : Nat) : Prop := ∀ k, npow g k = one ↔ M ∣ k

section Domain

variable [LawfulIntegralDomain R]

theorem npow_ne_zero_of_order {g : R} {M : Nat} (h : HasOrder g M) (hM : 0 < M) :
    ∀ m, npow g m ≠ zero := by
  intro m hz
  have h1 : npow g (m * M) = one := (h (m * M)).2 (Nat.dvd_mul_left M m)
  have h2 : npow g (m * M) = zero := by
    rw [← npow_npow, hz]
    exact npow_zero_left M hM
  exact LawfulIntegralDomain.zero_ne_one (R := R) (h2.symm.trans h1)

private theorem npow_inj_le {g : R} {M : Nat} (h : HasOrder g M) (hM : 0 < M) {m n : Nat}
    (hmn : m ≤ n) (hn : n < M) (he : npow g m = npow g n) : m = n := by
  have hsplit : npow g n = mul (npow g m) (npow g (n - m)) := by
    rw [← npow_add]; congr 1; omega
  have hone : npow g (n - m) = one := by
    apply LawfulIntegralDomain.mul_left_cancel (npow_ne_zero_of_order h hM m)
    rw [mul_one, ← hsplit, he]
  have hdvd : M ∣ n - m := (h (n - m)).1 hone
  have : n - m = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

/-- Powers of an element of order `M` with exponents below `M` are distinct. -/
theorem npow_inj_of_lt {g : R} {M : Nat} (h : HasOrder g M) {m n : Nat}
    (hm : m < M) (hn : n < M) (he : npow g m = npow g n) : m = n := by
  have hM : 0 < M := by omega
  rcases Nat.le_total m n with hle | hle
  · exact npow_inj_le h hM hle hn he
  · exact (npow_inj_le h hM hle hm he.symm).symm

/-- Multiplication in the exponent is exact below the order. -/
theorem mul_in_exponent_exact {g : R} {M : Nat} (h : HasOrder g M) {a b c : Nat}
    (hab : a * b < M) (hc : c < M) : npow (npow g a) b = npow g c ↔ a * b = c := by
  rw [npow_npow]
  exact ⟨npow_inj_of_lt h hab hc, fun e => by rw [e]⟩

private theorem pred_mul_pred_lt {A B : Nat} (hA : 2 ≤ A) (hB : 2 ≤ B) {a b : Nat}
    (ha : a < A) (hb : b < B) : a * b + 2 < A * B := by
  obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
  obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  have h1 : a * b ≤ A' * B' := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (A' + 1) * (B' + 1) = A' * B' + A' + B' + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  omega

/-- **The row.** For bit runs of `la`, `lb` and `lc` bits with `2^(la+lb) <= M + 1` and
`2^lc <= M`, the variable-base root over the base root equals the product root exactly when
the integer product relation holds. Hypotheses: `h` by the generator's order certificate;
`hcap`, `hc` by the shape check of `IntMulCo::new` (`a_bits + b_bits <= 320`,
`c_bits <= 319`); `hla`, `hlb` by the same check (no empty operand). -/
theorem row_exact {g : R} {M : Nat} (h : HasOrder g M) (abit bbit cbit : Nat → Bool)
    {la lb lc : Nat} (hla : 0 < la) (hlb : 0 < lb)
    (hcap : 2 ^ (la + lb) ≤ M + 1) (hc : 2 ^ lc ≤ M) :
    leafProd bbit (fun i => npow (leafProd abit (fun s => npow g (2 ^ s)) la) (2 ^ i)) lb
        = leafProd cbit (fun s => npow g (2 ^ s)) lc
      ↔ bitsVal abit la * bitsVal bbit lb = bitsVal cbit lc := by
  rw [leafProd_pow, leafProd_pow, leafProd_pow]
  have ha := bitsVal_lt abit la
  have hb := bitsVal_lt bbit lb
  have hcl := bitsVal_lt cbit lc
  have hA : 2 ≤ 2 ^ la := by
    obtain ⟨k, rfl⟩ : ∃ k, la = k + 1 := ⟨la - 1, by omega⟩
    rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
  have hB : 2 ≤ 2 ^ lb := by
    obtain ⟨k, rfl⟩ : ∃ k, lb = k + 1 := ⟨lb - 1, by omega⟩
    rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
  have hprod := pred_mul_pred_lt hA hB ha hb
  rw [← Nat.pow_add] at hprod
  exact mul_in_exponent_exact h (by omega) (by omega)

end Domain

/-! ## The Frobenius step -/

section Twist

variable [LawfulCommRing R]

/-- `sum_{x < N} f x`. -/
def sumTo [CommRingOps R] (f : Nat → R) : Nat → R
  | 0 => zero
  | n + 1 => add (sumTo f n) (f n)

theorem sq_add (h2 : Char2 R) (x y : R) : mul (add x y) (add x y) = add (mul x x) (mul y y) := by
  rw [left_distrib, right_distrib, right_distrib, mul_comm y x, add_assoc,
    ← add_assoc (mul x y), add_self_char2 h2, zero_add]

theorem sqIter_add_char2 (h2 : Char2 R) : ∀ (j : Nat) (x y : R),
    sqIter (add x y) j = add (sqIter x j) (sqIter y j)
  | 0, _, _ => rfl
  | j + 1, x, y => by rw [sqIter, sq_add h2, sqIter_add_char2 h2 j, sqIter, sqIter]

theorem sqIter_mul : ∀ (j : Nat) (x y : R), sqIter (mul x y) j = mul (sqIter x j) (sqIter y j)
  | 0, _, _ => rfl
  | j + 1, x, y => by
    rw [sqIter, show mul (mul x y) (mul x y) = mul (mul x x) (mul y y) by
      rw [mul_assoc, Dsig.BinField.mul_left_comm' y x y, ← mul_assoc], sqIter_mul j, sqIter, sqIter]

theorem sqIter_zero' : ∀ j : Nat, sqIter (zero : R) j = zero
  | 0 => rfl
  | j + 1 => by rw [sqIter, zero_mul, sqIter_zero' j]

theorem sqIter_one' : ∀ j : Nat, sqIter (one : R) j = one
  | 0 => rfl
  | j + 1 => by rw [sqIter, one_mul, sqIter_one' j]

theorem sqIter_sumTo (h2 : Char2 R) (j : Nat) (f : Nat → R) :
    ∀ N, sqIter (sumTo f N) j = sumTo (fun x => sqIter (f x) j) N
  | 0 => sqIter_zero' j
  | N + 1 => by rw [sumTo, sqIter_add_char2 h2, sqIter_sumTo h2 j f N, sumTo]

/-- `j` squarings of a leaf `sel b (f^(w 2^i))` give the leaf of bit `i + j`, written as the
degree-two expression in the bit and the base that the sum-check uses. -/
theorem sqIter_leaf (h2 : Char2 R) (f : R) (w i j : Nat) (b : Bool) :
    sqIter (sel b (npow f (w * 2 ^ i))) j
      = add one (mul (if b then one else zero) (add (npow f (w * 2 ^ (i + j))) one)) := by
  cases b
  · show sqIter (one : R) j = _
    rw [sqIter_one']
    show one = add one (mul zero _)
    rw [zero_mul, add_zero]
  · show sqIter (npow f (w * 2 ^ i)) j = add one (mul one _)
    rw [sqIter_eq, npow_npow, Nat.mul_assoc, ← Nat.pow_add, one_mul,
      add_comm (npow f (w * 2 ^ (i + j))) one, add_cancel_left_char2 h2]

/-- **The Frobenius step.** `j` squarings of the row-weighted sum of the leaf column of bit `i`
are the sum, with every weight squared `j` times, of `1 + b (g^(a 2^(i+j)) + 1)`. With
`i + j = lb - 1` the right-hand side refers, for every column, to the one base
`g^(a 2^(lb-1))`; its summand has degree two in the bit and the base. -/
theorem twisted_leaf_column (h2 : Char2 R) (g : R) (e : Nat → R) (a : Nat → Nat)
    (bit : Nat → Bool) (i j N : Nat) :
    sqIter (sumTo (fun x => mul (e x) (sel (bit x) (npow g (a x * 2 ^ i)))) N) j
      = sumTo (fun x => mul (sqIter (e x) j)
          (add one (mul (if bit x then one else zero) (add (npow g (a x * 2 ^ (i + j))) one)))) N := by
  rw [sqIter_sumTo h2]
  congr 1
  funext x
  rw [sqIter_mul, sqIter_leaf h2]

/-- The column value is sent as `sHat = s + q` with `q` a committed mask. The verifier squares
the public `sHat`; the squarings of `q` are a linear functional of the mask's committed bits
with public coefficients, so no hidden field element is ever squared. -/
theorem masked_twist (h2 : Char2 R) (s q : R) (j : Nat) :
    sqIter s j = add (sqIter (add s q) j) (sqIter q j) := by
  rw [sqIter_add_char2 h2, add_assoc, add_self_char2 h2, add_zero]

end Twist

/-! ## Rows wider than the order: the exponent modulo the order, completed by a second modulus

A product of two 256-bit words against `q * p + r` does not fit below the order `M = 2^320 - 1`,
so its tree roots agree exactly when the two sides agree modulo `M` (`exponent_eq_iff_mod`).
Both sides are below `M * N` for `N = 2^200`, which is coprime to `M`, so agreement modulo `N`
as well makes them equal (`eq_of_mod_eq_of_coprime`, `wide_row_exact`). Modulo `2^200` the two
sides depend on the low 200 bits of the operands only, and those partial products do fit below
the order, so that congruence is a relation of the first kind, with a quotient word. This is
the relation of a multiplication modulo `2^255 - 19` that needs no carry rows: the words of
`q`, `r` and the quotient are its only advice. It is stated here; no coprocessor row runs it
yet. -/

section Wide

variable [LawfulIntegralDomain R]

/-- With no bound on the exponents, two powers of an element of order `M` are equal exactly when
the exponents are congruent modulo `M`. -/
theorem exponent_eq_iff_mod {g : R} {M : Nat} (h : HasOrder g M) (hM : 0 < M) (u v : Nat) :
    npow g u = npow g v ↔ u % M = v % M := by
  have hgM : npow g M = one := (h M).2 (Nat.dvd_refl M)
  have red : ∀ w, npow g w = npow g (w % M) := fun w => by
    have hw : npow g w = npow g (w % M + M * (w / M)) := by rw [Nat.mod_add_div]
    rw [hw, npow_add, ← npow_npow, hgM, npow_one, mul_one]
  constructor
  · intro he
    rw [red u, red v] at he
    exact npow_inj_of_lt h (Nat.mod_lt u hM) (Nat.mod_lt v hM) he
  · intro he
    rw [red u, red v, he]

end Wide

/-- Two numbers below `M * N` that agree modulo coprime `M` and `N` are equal. -/
theorem eq_of_mod_eq_of_coprime {M N u v : Nat} (hc : Nat.Coprime M N) (hu : u < M * N)
    (hv : v < M * N) (hM : u % M = v % M) (hN : u % N = v % N) : u = v := by
  have key : ∀ {x y : Nat}, y ≤ x → x < M * N → x % M = y % M → x % N = y % N → x = y := by
    intro x y hle hx h1 h2
    have d1 : M ∣ x - y := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h1)
    have d2 : N ∣ x - y := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h2)
    have d : M * N ∣ x - y := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc d1 d2
    have : x - y = 0 := Nat.eq_zero_of_dvd_of_lt d (by omega)
    omega
  rcases Nat.le_total v u with hle | hle
  · exact key hle hu hM hN
  · exact (key hle hv hM.symm hN.symm).symm

/-- **The wide row.** If the tree roots of `a * b` and of `c` agree and the two numbers agree
modulo `N`, coprime to the order, then they are equal as soon as both are below `M * N`.
Hypotheses: `h` by the generator's order certificate; `hc` by `coprime_order_two_pow` for the
power of two the row uses; the bounds by the row's bit widths; `hroot` by the row's tree
argument; `hlow` by the row's relation on the low bits. -/
theorem wide_row_exact {R : Type} [LawfulIntegralDomain R] {g : R} {M N : Nat} (h : HasOrder g M)
    (hM : 0 < M) (hc : Nat.Coprime M N) {a b c : Nat} (hab : a * b < M * N) (hcb : c < M * N)
    (hroot : npow (npow g a) b = npow g c) (hlow : (a * b) % N = c % N) : a * b = c := by
  rw [npow_npow] at hroot
  exact eq_of_mod_eq_of_coprime hc hab hcb ((exponent_eq_iff_mod h hM _ _).1 hroot) hlow

set_option exponentiation.threshold 1024 in
/-- The order `2^320 - 1` is coprime to `2^200`. -/
theorem coprime_order_two_pow : Nat.Coprime (2 ^ 320 - 1) (2 ^ 200) := by decide +kernel

set_option exponentiation.threshold 1024 in
/-- The two sides of `a * b = q * p + r` for four-word `a`, `b`, a `q` of 258 bits and a
four-word `r`, with `p = 2^255 - 19`, are below `(2^320 - 1) * 2^200`. -/
theorem p25519_sides_lt {a b q r : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (hq : q < 2 ^ 258)
    (hr : r < 2 ^ 256) :
    a * b < (2 ^ 320 - 1) * 2 ^ 200 ∧ q * (2 ^ 255 - 19) + r < (2 ^ 320 - 1) * 2 ^ 200 := by
  have h1 : a * b < 2 ^ 256 * 2 ^ 256 := Nat.mul_lt_mul'' ha hb
  have h2 : q * (2 ^ 255 - 19) ≤ 2 ^ 258 * (2 ^ 255 - 19) := Nat.mul_le_mul_right _ (Nat.le_of_lt hq)
  have e1 : (2 : Nat) ^ 256 * 2 ^ 256 ≤ (2 ^ 320 - 1) * 2 ^ 200 := by decide +kernel
  have e2 : (2 : Nat) ^ 258 * (2 ^ 255 - 19) + 2 ^ 256 ≤ (2 ^ 320 - 1) * 2 ^ 200 := by decide +kernel
  exact ⟨Nat.lt_of_lt_of_le h1 e1,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt h2 hr) e2⟩

/-! ## The error numerator -/

/-- Challenges of one product-tree GKR of depth `k` over `n` row variables, weighted by degree:
layer `l` runs `n + l` cubic rounds and one line challenge. -/
def treeNumerator (n : Nat) : Nat → Nat
  | 0 => 0
  | l + 1 => treeNumerator n l + (3 * (n + l) + 1)

/-- The numerator of the reduction's error over `2^320` for `2^n` rows on a segment of `2^m`
words with trees of depth `ka`, `kb`, `kc`: the root point, the three trees, the column
batching, the twisted sum-check, the bit point, the gather's batching and rounds, and the mask
reduction's batching and rounds. -/
def errorNumerator (n m ka kb kc : Nat) : Nat :=
  n + treeNumerator n ka + treeNumerator n kb + treeNumerator n kc + kb + 3 * n
    + max ka (max kb kc) + 2 + 2 * m + 1 + 2 * (kb + 9)

#guard errorNumerator 20 34 8 8 9 < 2 ^ 11

end Dsig.Spine.IntMulExponent
