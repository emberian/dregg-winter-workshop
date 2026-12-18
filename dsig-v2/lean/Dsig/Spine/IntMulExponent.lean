/-
# `Dsig.Spine.IntMulExponent` — sums of products of committed bit runs, argued in the exponent

The algebra under `dsig_slab::intmul::IntMulCo`. A row (`Dsig.Compiler.SlabSum.SumRow`) names
runs of committed bits read in place from 64-bit words and means

  `sum_k weight_k * a_k * b_k  ≡  sum_j weight_j * c_j   (mod 2^bits - 1)`

in the challenge field of `bits` bits. With `g` of multiplicative order `M` (`2^bits - 1` in
`GF(2^bits)`), the prover exhibits product
trees over leaves that are `1` or a public or derived power:

* base trees, one per product: `prod_s sel a_s (g^(u 2^s)) = g^(u a)` with `u = weight 2^(lb-1)`
  (`leafProd_pow_weight`);
* the variable-base tree, its leaves grouped by product:
  `prod_i sel b_i ((g^(weight a))^(2^i)) = (g^(weight a))^b` (`leafProd_pow`);
* the linear tree, its leaves grouped by run: `prod_s sel c_s (g^(weight 2^s)) = g^(weight c)`.

`sum_row_roots` is the statement the argument reduces to: the variable-base root equals the
linear root exactly when the two sums are congruent modulo `M`, and `sumRow_sat_iff_roots` says
that for the bits of a `SumRow` on a witness this is `SumRow.Sat`. `row_exact` is the special
case of one product of widths `2^(la+lb) <= M + 1` against one run of `2^lc <= M`, where neither
side reaches the order and the congruence is `a * b = c` over the naturals
(`Dsig.Compiler.SlabSum.SumRow.exact` in general).

The variable-base leaves of bit `i` are powers `2^i` of the base, which a sum-check over rows
cannot reach at degree two. `twisted_leaf_column` is the step that removes the power: `j`
squarings of the row-weighted sum of a leaf column equal the same sum with every weight squared
`j` times and the leaf `sel b (g^(a 2^i))` replaced by `1 + b (g^(a 2^(i+j)) + 1)`. With
`i + j = lb - 1` every column of a product refers to the one base `g^(a 2^(lb-1))`, the root of
that product's base tree, and the squarings fall on the verifier's public weights and on a
public masked value, never on a hidden one (`masked_twist`).

`HasOrder g M` is a hypothesis here. For the generators the Rust uses it is a field of
`Dsig.BinField.ChallengeField` (`1 + X Y` in `GF(2^320)`, `Dsig.Spine.IntMulOrder.generator_hasOrder`;
`X^3 + Z` in `GF(2^192)`, `Dsig.Spine.IntMulOrder.F192.generator_hasOrder`), from the
factorization of `2^bits - 1` with a primality certificate for each factor and the cofactor
powers evaluated by the kernel.

The error of the reduction itself is `errorNumerator` over the field's size `2^bits`. Each of its summands is the
round-by-round bound of one step proved in `Dsig.Spine.IntMulSound.Steps`,
`Dsig.Spine.IntMulSound.Tree` and `Dsig.Spine.IntMulSound.Bits` (root, the two batched tree
GKRs, columns and Frobenius step, bit batching with the mask claims and the two gathers);
`Dsig.Spine.IntMulSound.Compose` chains them into one counted statement about the receiver.
-/
import Dsig.Piop.TwistChar2
import Dsig.BinField.Algebra
import Dsig.Compiler.SlabSum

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
`hcap`, `hc` by the shape check of `IntMulCo::new` (`a_bits + b_bits <= bits`,
`c_bits <= bits - 1`); `hla`, `hlb` by the same check (no empty operand). -/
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
as well makes them equal (`Dsig.Compiler.SlabSum.eq_of_mod_eq_of_coprime`, `wide_row_exact`).
Modulo `2^200` the two sides depend on the low 200 bits of the operands only, and a sum of
partial products of those bits fits below the order, so that congruence is an exact row with a
quotient run. `Dsig.Curves.Fp25519.fieldMul` is a multiplication modulo `2^255 - 19` built this
way: two rows, and the words of `q`, `r` and the quotient as its only advice. -/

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

/-- **The wide row.** If the tree roots of `a * b` and of `c` agree and the two numbers agree
modulo `N`, coprime to the order, then they are equal as soon as both are below `M * N`.
Hypotheses: `h` by the generator's order certificate; `hc` by `Dsig.Compiler.SlabSum.coprime_order_two_pow` for
the power of two the row uses; the bounds by the row's bit widths; `hroot` by the row's tree
argument; `hlow` by the row's relation on the low bits. -/
theorem wide_row_exact {R : Type} [LawfulIntegralDomain R] {g : R} {M N : Nat} (h : HasOrder g M)
    (hM : 0 < M) (hc : Nat.Coprime M N) {a b c : Nat} (hab : a * b < M * N) (hcb : c < M * N)
    (hroot : npow (npow g a) b = npow g c) (hlow : (a * b) % N = c % N) : a * b = c := by
  rw [npow_npow] at hroot
  exact Dsig.Compiler.SlabSum.eq_of_mod_eq_of_coprime hc hab hcb ((exponent_eq_iff_mod h hM _ _).1 hroot) hlow

/-! ## Sum rows

The variable-base tree multiplies, over every product term, the leaves `sel b_i (base^(2^i))`
with `base` the root of that term's base tree; the linear tree multiplies, over every run, the
leaves `sel c_s (g^(weight 2^s))`. A tree's root is the product of its leaves, grouped here by
term. -/

/-- A product term as the trees see it: its weight, the bits of `a` and their count, the bits of
`b` and their count. -/
abbrev ProdBits := Nat × (Nat → Bool) × Nat × (Nat → Bool) × Nat

/-- A linear term as the trees see it: its weight, its bits and their count. -/
abbrev LinBits := Nat × (Nat → Bool) × Nat

/-- `sum_k weight_k * a_k * b_k`. -/
def prodSum : List ProdBits → Nat
  | [] => 0
  | (u, abit, la, bbit, lb) :: ts => u * (bitsVal abit la * bitsVal bbit lb) + prodSum ts

/-- `sum_j weight_j * c_j`. -/
def linSum : List LinBits → Nat
  | [] => 0
  | (u, cbit, lc) :: ts => u * bitsVal cbit lc + linSum ts

/-- The root of the variable-base tree. -/
def varRoot [CommRingOps R] (g : R) : List ProdBits → R
  | [] => one
  | (u, abit, la, bbit, lb) :: ts =>
    mul (leafProd bbit (fun i => npow (leafProd abit (fun s => npow g (u * 2 ^ s)) la) (2 ^ i)) lb)
      (varRoot g ts)

/-- The root of the linear tree. -/
def linRoot [CommRingOps R] (g : R) : List LinBits → R
  | [] => one
  | (u, cbit, lc) :: ts => mul (leafProd cbit (fun s => npow g (u * 2 ^ s)) lc) (linRoot g ts)

section SumRing

variable [LawfulCommRing R]

theorem varRoot_pow (g : R) : ∀ ts : List ProdBits, varRoot g ts = npow g (prodSum ts)
  | [] => rfl
  | (u, abit, la, bbit, lb) :: ts => by
    rw [varRoot, leafProd_pow_weight, leafProd_pow, npow_npow, varRoot_pow g ts, ← npow_add, prodSum,
      Nat.mul_assoc]

theorem linRoot_pow (g : R) : ∀ ts : List LinBits, linRoot g ts = npow g (linSum ts)
  | [] => rfl
  | (u, cbit, lc) :: ts => by
    rw [linRoot, leafProd_pow_weight, linRoot_pow g ts, ← npow_add, linSum]

end SumRing

/-- **The row, in general.** The variable-base root equals the linear root exactly when the
weighted products and the weighted runs are congruent modulo the order. Hypothesis `h` by the
generator's order certificate. -/
theorem sum_row_roots {R : Type} [LawfulIntegralDomain R] {g : R} {M : Nat} (h : HasOrder g M)
    (hM : 0 < M) (ps : List ProdBits) (ls : List LinBits) :
    varRoot g ps = linRoot g ls ↔ prodSum ps % M = linSum ls % M := by
  rw [varRoot_pow, linRoot_pow]
  exact exponent_eq_iff_mod h hM _ _

open Dsig.Compiler.SlabSum in
/-- The bits of a number, read back, are the number modulo the power of two. -/
theorem bitsVal_testBit (v : Nat) : ∀ n, bitsVal (fun s => v.testBit s) n = v % 2 ^ n
  | 0 => by simp [bitsVal, Nat.mod_one]
  | n + 1 => by
    rw [bitsVal, bitsVal_testBit v n, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    have : v / 2 ^ n % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases hb : v / 2 ^ n % 2 = 1
    · simp [hb]
    · have h0 : v / 2 ^ n % 2 = 0 := by omega
      simp [h0]

section SumRow

open Dsig.Compiler.SlabSum

/-- The bits of a run on a witness. -/
def runBit (w : Nat → BitVec 64) (r : BitRun) : Nat → Bool := fun s => (wordsVal w r.words).testBit s

theorem bitsVal_runBit (w : Nat → BitVec 64) (r : BitRun) : bitsVal (runBit w r) r.bits = r.val w :=
  bitsVal_testBit _ _

/-- A row's product terms as the trees see them on a witness. -/
def prodBits (w : Nat → BitVec 64) (t : ProdTerm) : ProdBits :=
  (t.weight, runBit w t.a, t.a.bits, runBit w t.b, t.b.bits)

def linBits (w : Nat → BitVec 64) (t : LinTerm) : LinBits := (t.weight, runBit w t.run, t.run.bits)

theorem prodSum_prodBits (w : Nat → BitVec 64) : ∀ ts : List ProdTerm,
    prodSum (ts.map (prodBits w)) = prodsVal w ts
  | [] => rfl
  | t :: ts => by
    rw [List.map_cons, prodBits, prodSum, bitsVal_runBit, bitsVal_runBit, prodSum_prodBits w ts,
      prodsVal_cons]

theorem linSum_linBits (w : Nat → BitVec 64) : ∀ ts : List LinTerm,
    linSum (ts.map (linBits w)) = linsVal w ts
  | [] => rfl
  | t :: ts => by
    rw [List.map_cons, linBits, linSum, bitsVal_runBit, linSum_linBits w ts, linsVal_cons]

/-- **A sum row is the equality of its two tree roots.** For a generator of order `2^bits - 1`,
the root of the variable-base tree over the row's product terms equals the root of the linear
tree over its runs, both on the bits the witness `w` holds, exactly when the row is satisfied in
the field of `bits` bits. Hypothesis `h` by the generator's order certificate
(`Dsig.BinField.ChallengeField.generator_hasOrder`). -/
theorem sumRow_sat_iff_roots {R : Type} [LawfulIntegralDomain R] {g : R} {bits : Nat} (hb : 0 < bits)
    (h : HasOrder g (order bits)) (row : SumRow) (w : Nat → BitVec 64) :
    varRoot g (row.prods.map (prodBits w)) = linRoot g (row.lins.map (linBits w)) ↔ row.Sat bits w := by
  rw [sum_row_roots h (order_pos hb), prodSum_prodBits, linSum_linBits]
  exact Iff.rfl

end SumRow

/-! ## The error numerator -/

/-- Challenges of `D` layers of a batched tree GKR over `T` trees and `n` row variables,
weighted by degree: layer `l` draws the batching challenge (`T - 1`: the batched claim has degree
`T - 1` in it), runs `n + l` cubic rounds and one line challenge. -/
def batchNumerator (T n : Nat) : Nat → Nat
  | 0 => 0
  | l + 1 => batchNumerator T n l + ((T - 1) + 3 * (n + l) + 1)

/-- The numerator of the reduction's error over the field's size for `2^n` rows, `G` row groups, `K`
products over all groups, a segment of `2^m` words, a mask segment of `2^mm` words, `kb` column
batching coordinates, and batched tree GKRs of `D0` layers (the variable-base and linear trees
of every group, `2 G` trees) and `D1` layers (the `K` base trees), summed in protocol order (the
step's bound in `Dsig.Spine.IntMulSound` in brackets): the root point `n` (`rootRed_degSum`), the
first batched GKR (`batchTreeRed_degSum`), the column batching `kb` and the Frobenius sum-check
`3 n` (`colRed_degSum`), the second batched GKR, the bit batching `2 K + 2 G` (its target over
`2 K + 2 G + 1` claims has that degree in `η`), the six quadratic bit rounds, the `m` and `mm`
quadratic word rounds of the two gathers (`bitRed_degSum`). -/
def errorNumerator (n m mm kb G K D0 D1 : Nat) : Nat :=
  n + batchNumerator (2 * G) n D0 + (kb + 3 * n) + batchNumerator K n D1
    + (2 * K + 2 * G) + 2 * 6 + 2 * m + 2 * mm

#guard errorNumerator 5 12 12 10 2 32 9 4 = 643

end Dsig.Spine.IntMulExponent
