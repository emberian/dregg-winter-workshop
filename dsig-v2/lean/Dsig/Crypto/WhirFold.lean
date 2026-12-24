-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.WhirAlgebra
import Dsig.Piop.SpanRlc

/-!
# `Dsig.Crypto.WhirFold` — folding a word, and what a codeword near the fold comes from

A word on the `2 h` powers of `w` is `f(x) = f_even(x^2) + x f_odd(x^2)` with `evenW`, `oddW` words
on the `h` powers of `w^2`, and its fold at `r` is `f_even + r f_odd` (`foldW_eq`). The codeword of
coefficients `c` folds to the codeword of `foldC r c` (`foldW_cw`).

`LineMut w n D A g0 g1 z` is mutual agreement of the two words `g0`, `g1` under the coefficient
`z`, for the code of `D` coefficients on the `n` powers of `w` at agreement `A`: wherever
`g0 + z g1` agrees with a codeword on at least `A` points, both words agree with codewords on all
of those points. It is `Dsig.Crypto.LiftWhir.LineMutual` on words indexed by the exponent.

* `line_split`: under it, a codeword `V` within the agreement of `g0 + z g1` is `u0 + z u1` for
  codewords agreeing with `g0` and `g1` on at least `A` common points.
* `lift_step`: so a codeword `u` within the agreement of one fold of `f` is the fold `foldC r U` of
  a codeword `U` of twice the coefficients that agrees with `f` on twice as many points.
* `GoodFold`: mutual agreement at every fold of a round; `lift_fold`: under it, a codeword within
  the agreement of the round's folded word is the fold of a codeword within the agreement of the
  round's word.
* `pairList_of_list`: the pairs of codewords agreeing together with two words are the codewords,
  of twice the coefficients on twice the points, agreeing with the word the two make.

The agreement of a codeword is counted on the points of the domain; the points are distinct
(`ptsInj`) when `w` generates a group of `2^d` elements (`IsGen`) in a field of odd characteristic.
-/

namespace Dsig.Crypto.Whir

open Dsig.Piop CommRingOps LawfulCommRing UniPoly

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [LawfulField F] [DecidableEq F]

/-! ## Domains -/

/-- `w` has order `2^d`, `d ≥ 1`: its `2^(d-1)`-th power is `-1`. -/
structure IsGen (w : F) (d : Nat) : Prop where
  pos : 1 ≤ d
  half : ringPow w (2 ^ (d - 1)) = neg one

/-- The first `n` powers of `w` are distinct. -/
def PtsInj (w : F) (n : Nat) : Prop := ∀ i j, i < n → j < n → ringPow w i = ringPow w j → i = j

omit [DecidableEq F] in
theorem ringPow_add (w : F) (a b : Nat) : ringPow w (a + b) = mul (ringPow w a) (ringPow w b) := by
  induction a with
  | zero => rw [Nat.zero_add]; simp only [ringPow, one_mul]
  | succ a ih => rw [Nat.succ_add]; simp only [ringPow, ih, mul_assoc]

omit [DecidableEq F] in
theorem ringPow_mul (w : F) (a b : Nat) : ringPow w (a * b) = ringPow (ringPow w a) b := by
  induction b with
  | zero => simp only [Nat.mul_zero, ringPow]
  | succ b ih => rw [Nat.mul_succ, ringPow_add, ih]; simp only [ringPow]; rw [mul_comm]

omit [DecidableEq F] in
theorem ringPow_sq (w : F) (j : Nat) : ringPow (mul w w) j = mul (ringPow w j) (ringPow w j) := by
  induction j with
  | zero => simp only [ringPow, mul_one]
  | succ j ih => simp only [ringPow, ih]; field_alg

omit [DecidableEq F] in
/-- The squared generator's `2^n`-th power. -/
theorem ringPow_sq_pow (w : F) (n : Nat) : ringPow (mul w w) (2 ^ n) = ringPow w (2 ^ (n + 1)) := by
  rw [ringPow_sq, ← ringPow_add, Nat.pow_succ, Nat.mul_two]

omit [DecidableEq F] in
theorem isGen_sq {w : F} {d : Nat} (h : IsGen w (d + 2)) : IsGen (mul w w) (d + 1) := by
  refine ⟨by omega, ?_⟩
  have hh : ringPow w (2 ^ (d + 1)) = neg one := h.half
  show ringPow (mul w w) (2 ^ d) = neg one
  rw [ringPow_sq_pow]; exact hh

omit [DecidableEq F] in
/-- The generator of the domain after `e` folds. -/
theorem isGen_pow {w : F} {d e : Nat} (h : IsGen w (d + e)) (hd : 1 ≤ d) : IsGen (ringPow w (2 ^ e)) d := by
  refine ⟨hd, ?_⟩
  rw [← ringPow_mul, ← Nat.pow_add]
  have : e + (d - 1) = d + e - 1 := by omega
  rw [this]; exact h.half

omit [DecidableEq F] in
theorem neg_one_ne_one (h2 : (add one one : F) ≠ zero) : neg (one : F) ≠ one := by
  intro h
  apply h2
  have : add (one : F) one = add one (neg one) := by rw [h]
  rw [this, add_right_neg]

omit [DecidableEq F] in
theorem gen_ne_zero {w : F} {d : Nat} (h : IsGen w d) : w ≠ zero := by
  intro hw0
  have hh := h.half
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ (d - 1) = k + 1 := ⟨2 ^ (d - 1) - 1, by have := Nat.two_pow_pos (d - 1); omega⟩
  rw [hk, hw0] at hh
  simp only [ringPow, zero_mul] at hh
  have h1 : (one : F) = zero := by rw [← neg_neg (one : F), ← hh, neg_zero]
  exact LawfulIntegralDomain.zero_ne_one h1.symm

omit [DecidableEq F] in
theorem ringPow_ne_zero {w : F} {d : Nat} (h : IsGen w d) (j : Nat) : ringPow w j ≠ zero := by
  induction j with
  | zero => exact fun h1 => LawfulIntegralDomain.zero_ne_one h1.symm
  | succ j ih => exact LawfulIntegralDomain.mul_ne_zero (gen_ne_zero h) ih

omit [DecidableEq F] in
/-- A generator of order `2^d` has no smaller exponent to `1`. -/
theorem pow_eq_one_zero (h2 : (add one one : F) ≠ zero) :
    ∀ (d : Nat) (w : F), IsGen w d → ∀ k, k < 2 ^ d → ringPow w k = one → k = 0 := by
  intro d
  induction d with
  | zero => intro w h; exact absurd h.pos (by omega)
  | succ d ih =>
    intro w h k hk h1
    have hhalf : ringPow w (2 ^ d) = neg one := h.half
    cases d with
    | zero =>
      match k, hk with
      | 0, _ => rfl
      | 1, _ => exact absurd (hhalf.symm.trans h1) (neg_one_ne_one h2)
    | succ d =>
      have hg := isGen_sq h
      by_cases hlt : k < 2 ^ (d + 1)
      · exact ih (mul w w) hg k hlt (by rw [ringPow_sq, h1, mul_one])
      · exfalso
        have hk2 : k - 2 ^ (d + 1) < 2 ^ (d + 1) := by rw [Nat.pow_succ] at hk; omega
        have e : k = 2 ^ (d + 1) + (k - 2 ^ (d + 1)) := by omega
        have h3 : ringPow (mul w w) (k - 2 ^ (d + 1)) = one := by
          have h4 : ringPow (mul w w) k = one := by rw [ringPow_sq, h1, mul_one]
          rw [e, ringPow_add, ringPow_sq w (2 ^ (d + 1)), hhalf] at h4
          simpa only [neg_mul, one_mul, neg_neg] using h4
        have h5 := ih (mul w w) hg _ hk2 h3
        have hk' : k = 2 ^ (d + 1) := by omega
        rw [hk'] at h1
        exact neg_one_ne_one h2 (hhalf.symm.trans h1)

omit [DecidableEq F] in
/-- In odd characteristic the `2^d` powers of a generator are distinct. -/
theorem ptsInj_of_isGen {w : F} {d : Nat} (h : IsGen w d) (h2 : (add one one : F) ≠ zero) :
    PtsInj w (2 ^ d) := by
  intro i j hi hj hij
  have key : ∀ a b, a < b → b < 2 ^ d → ringPow w a = ringPow w b → False := by
    intro a b hab hb he
    have e : b = a + (b - a) := by omega
    rw [e, ringPow_add] at he
    have h1 : ringPow w (b - a) = one := by
      apply LawfulIntegralDomain.mul_left_cancel (ringPow_ne_zero h a)
      rw [← he, mul_one]
    have := pow_eq_one_zero h2 d w h (b - a) (by omega) h1
    omega
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (key i j h hj hij).elim
  · exact h
  · exact (key j i h hi hij.symm).elim

omit [DecidableEq F] in
/-- One point is distinct. -/
theorem ptsInj_one (w : F) : PtsInj w 1 := by
  intro i j hi hj _; omega

/-! ## Agreement -/

/-- The points of the first `n` powers of `w` where the word `f` has the codeword's value. -/
def agree (w : F) (n : Nat) (f : Nat → F) (u : List F) : Nat :=
  (List.range n).countP fun j => decide (f j = evalCoeffs u (ringPow w j))

/-- Two coefficient lists of `D` entries with the same value at `D` distinct points are equal. -/
theorem eq_of_evals (w : F) (n : Nat) (hinj : PtsInj w n) (D : Nat) (hD : 1 ≤ D) (u v : List F)
    (hu : u.length = D) (hv : v.length = D)
    (h : D ≤ (List.range n).countP fun j => decide (evalCoeffs u (ringPow w j) = evalCoeffs v (ringPow w j))) :
    u = v := by
  have hS : ((List.range n).map (ringPow w)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (List.nodup_range (n := n)).imp_of_mem
      (fun {a b} ha hb hne he => hne (hinj a b (List.mem_range.mp ha) (List.mem_range.mp hb) he))
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
  apply SpanRlc.eq_of_rlc_roots k u v hu hv _ hS
  have hc : (((List.range n).map (ringPow w)).filter fun r => decide (SpanRlc.rlc u r = SpanRlc.rlc v r)).length
      = (List.range n).countP fun j => decide (evalCoeffs u (ringPow w j) = evalCoeffs v (ringPow w j)) := by
    rw [List.filter_map, List.length_map, List.countP_eq_length_filter]; rfl
  omega

/-! ## One fold -/

/-- `(f(x) + f(-x)) / 2` at `x = w^j`, as a word on the powers of `w^2`. -/
def evenW (h : Nat) (f : Nat → F) (j : Nat) : F := mul inv2 (add (f j) (f (j + h)))

/-- `(f(x) - f(-x)) / (2 x)` at `x = w^j`, as a word on the powers of `w^2`. -/
def oddW (w : F) (h : Nat) (f : Nat → F) (j : Nat) : F :=
  mul (mul inv2 (LawfulField.inv (ringPow w j))) (sub (f j) (f (j + h)))

omit [DecidableEq F] in
theorem foldW_eq (w : F) (h : Nat) (r : F) (f : Nat → F) (j : Nat) :
    foldW w h r f j = add (evenW h f j) (mul r (oddW w h f j)) := rfl

omit [DecidableEq F] in
theorem two_inv2 (h2 : (add one one : F) ≠ zero) : mul (add one one) (inv2 : F) = one :=
  LawfulField.mul_inv_cancel _ h2

omit [DecidableEq F] in
theorem split_alg (a b x xi i2 : F) (hx : mul x xi = one) (ht : mul (add one one) i2 = one) :
    a = add (mul i2 (add a b)) (mul x (mul (mul i2 xi) (sub a b)))
      ∧ b = sub (mul i2 (add a b)) (mul x (mul (mul i2 xi) (sub a b))) := by
  constructor
  · have e : add (mul i2 (add a b)) (mul x (mul (mul i2 xi) (sub a b)))
        = add (mul (mul (add one one) i2) a) (mul (sub (mul x xi) one) (mul i2 (sub a b))) := by field_alg
    rw [e, hx, ht, sub_self, zero_mul, add_zero, one_mul]
  · have e : sub (mul i2 (add a b)) (mul x (mul (mul i2 xi) (sub a b)))
        = sub (mul (mul (add one one) i2) b) (mul (sub (mul x xi) one) (mul i2 (sub a b))) := by field_alg
    rw [e, hx, ht, sub_self, zero_mul, sub_zero, one_mul]

omit [DecidableEq F] in
theorem unsplit_alg (a b x xi i2 : F) (hx : mul x xi = one) (ht : mul (add one one) i2 = one) :
    mul i2 (add (add a (mul x b)) (sub a (mul x b))) = a
      ∧ mul (mul i2 xi) (sub (add a (mul x b)) (sub a (mul x b))) = b := by
  constructor
  · have e : mul i2 (add (add a (mul x b)) (sub a (mul x b))) = mul (mul (add one one) i2) a := by field_alg
    rw [e, ht, one_mul]
  · have e : mul (mul i2 xi) (sub (add a (mul x b)) (sub a (mul x b)))
        = mul (mul (mul (add one one) i2) (mul x xi)) b := by field_alg
    rw [e, ht, hx, one_mul, one_mul]

omit [DecidableEq F] in
theorem fold_alg (Ee Eo x xi i2 r : F) (hx : mul x xi = one) (ht : mul (add one one) i2 = one) :
    add (mul i2 (add (add Ee (mul x Eo)) (add Ee (mul (neg x) Eo))))
      (mul r (mul (mul i2 xi) (sub (add Ee (mul x Eo)) (add Ee (mul (neg x) Eo))))) = add Ee (mul r Eo) := by
  have e : add (mul i2 (add (add Ee (mul x Eo)) (add Ee (mul (neg x) Eo))))
      (mul r (mul (mul i2 xi) (sub (add Ee (mul x Eo)) (add Ee (mul (neg x) Eo)))))
      = add (mul (mul (add one one) i2) Ee) (mul r (mul (mul (mul (add one one) i2) (mul x xi)) Eo)) := by
    field_alg
  rw [e, hx, ht, one_mul, one_mul, one_mul]

omit [DecidableEq F] in
/-- The point opposite `w^j` in a domain of `2^(d+1)` points. -/
theorem ringPow_add_half {w : F} {d : Nat} (hw : IsGen w (d + 1)) (j : Nat) :
    ringPow w (j + 2 ^ d) = neg (ringPow w j) := by
  rw [ringPow_add, (show ringPow w (2 ^ d) = neg one from hw.half), mul_neg, mul_one]

omit [DecidableEq F] in
/-- The word is its two halves: `f(x) = f_even(x^2) + x f_odd(x^2)`, `f(-x) = f_even(x^2) - x f_odd(x^2)`. -/
theorem word_split {w : F} {d : Nat} (hw : IsGen w (d + 1)) (h2 : (add one one : F) ≠ zero) (f : Nat → F) (j : Nat) :
    f j = add (evenW (2 ^ d) f j) (mul (ringPow w j) (oddW w (2 ^ d) f j))
      ∧ f (j + 2 ^ d) = sub (evenW (2 ^ d) f j) (mul (ringPow w j) (oddW w (2 ^ d) f j)) :=
  split_alg (f j) (f (j + 2 ^ d)) (ringPow w j) (LawfulField.inv (ringPow w j)) inv2
    (LawfulField.mul_inv_cancel _ (ringPow_ne_zero hw j)) (two_inv2 h2)

omit [DecidableEq F] in
/-- The codeword of `c` folds to the codeword of `foldC r c`. -/
theorem foldW_cw {w : F} {d : Nat} (hw : IsGen w (d + 1)) (h2 : (add one one : F) ≠ zero) (c : List F) (r : F) (j : Nat) :
    foldW w (2 ^ d) r (fun i => evalCoeffs c (ringPow w i)) j = evalCoeffs (foldC r c) (ringPow (mul w w) j) := by
  have hx := LawfulField.mul_inv_cancel _ (ringPow_ne_zero hw j)
  have ht := two_inv2 (F := F) h2
  have hsq : mul (neg (ringPow w j)) (neg (ringPow w j)) = mul (ringPow w j) (ringPow w j) := by field_alg
  simp only [foldW]
  rw [ringPow_add_half hw, ringPow_sq, evalCoeffs_even_odd c (ringPow w j),
    evalCoeffs_even_odd c (neg (ringPow w j)), hsq, foldC_eq_lin, evalCoeffs_lin _ _ _ _ (length_evenC_oddC c)]
  exact fold_alg _ _ _ _ _ r hx ht

/-- **Mutual agreement** of the words `g0`, `g1` under the coefficient `z`, for the code of `D`
coefficients on the first `n` powers of `w`, at agreement `A`. -/
def LineMut (w : F) (n D A : Nat) (g0 g1 : Nat → F) (z : F) : Prop :=
  ∀ u : List F, u.length = D →
    A ≤ (List.range n).countP (fun j => decide (add (g0 j) (mul z (g1 j)) = evalCoeffs u (ringPow w j))) →
    ∃ u0 u1 : List F, u0.length = D ∧ u1.length = D ∧
      ∀ j, j < n → add (g0 j) (mul z (g1 j)) = evalCoeffs u (ringPow w j) →
        g0 j = evalCoeffs u0 (ringPow w j) ∧ g1 j = evalCoeffs u1 (ringPow w j)

/-- The points where `g0` and `g1` both have their codeword's value. -/
def agree2 (w : F) (n : Nat) (g0 g1 : Nat → F) (u0 u1 : List F) : Nat :=
  (List.range n).countP fun j =>
    decide (g0 j = evalCoeffs u0 (ringPow w j)) && decide (g1 j = evalCoeffs u1 (ringPow w j))

/-- Under mutual agreement, a codeword within the agreement of `g0 + z g1` is `u0 + z u1` for
codewords that agree with `g0` and `g1` on at least `A` common points. -/
theorem line_split (w : F) (n : Nat) (hinj : PtsInj w n) (D A : Nat) (hD : 1 ≤ D) (hDA : D ≤ A)
    (g0 g1 : Nat → F) (z : F) (hmut : LineMut w n D A g0 g1 z)
    (V : List F) (hV : V.length = D) (hA : A ≤ agree w n (fun j => add (g0 j) (mul z (g1 j))) V) :
    ∃ u0 u1 : List F, u0.length = D ∧ u1.length = D ∧ V = lin u0 z u1 ∧ A ≤ agree2 w n g0 g1 u0 u1 := by
  obtain ⟨u0, u1, h0, h1, hag⟩ := hmut V hV hA
  have hl := h0.trans h1.symm
  refine ⟨u0, u1, h0, h1, ?_, ?_⟩
  · apply eq_of_evals w n hinj D hD V (lin u0 z u1) hV (by rw [length_lin _ _ _ hl, h0])
    refine Nat.le_trans (Nat.le_trans hDA hA) ?_
    apply List.countP_mono_left
    intro j hj hp
    simp only [decide_eq_true_eq] at hp ⊢
    obtain ⟨e0, e1⟩ := hag j (List.mem_range.mp hj) hp
    rw [evalCoeffs_lin _ _ _ _ hl, ← hp, ← e0, ← e1]
  · refine Nat.le_trans hA ?_
    apply List.countP_mono_left
    intro j hj hp
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hp ⊢
    exact hag j (List.mem_range.mp hj) hp

/-- The coefficient list whose even entries are `u0` and odd entries `u1` (of one length). -/
def interleave : List F → List F → List F
  | a :: as, b :: bs => a :: b :: interleave as bs
  | _, _ => []

omit [DecidableEq F] in
theorem length_interleave (u0 u1 : List F) (h : u0.length = u1.length) :
    (interleave u0 u1).length = 2 * u0.length := by
  match u0, u1, h with
  | [], [], _ => simp [interleave]
  | a :: as, b :: bs, h =>
    have ih := length_interleave as bs (by simpa using h)
    simp only [interleave, List.length_cons, ih]; omega

omit [DecidableEq F] in
theorem foldC_interleave (r : F) (u0 u1 : List F) (h : u0.length = u1.length) :
    foldC r (interleave u0 u1) = lin u0 r u1 := by
  match u0, u1, h with
  | [], [], _ => rfl
  | a :: as, b :: bs, h =>
    have ih := foldC_interleave r as bs (by simpa using h)
    simp only [lin] at ih
    simp only [interleave, foldC, lin, List.zipWith_cons_cons, ih]

omit [DecidableEq F] in
theorem evalCoeffs_interleave (u0 u1 : List F) (h : u0.length = u1.length) (x : F) :
    evalCoeffs (interleave u0 u1) x = add (evalCoeffs u0 (mul x x)) (mul x (evalCoeffs u1 (mul x x))) := by
  match u0, u1, h with
  | [], [], _ => simp only [interleave, evalCoeffs, mul_zero, add_zero]
  | a :: as, b :: bs, h =>
    have ih := evalCoeffs_interleave as bs (by simpa using h) x
    simp only [interleave, evalCoeffs, ih]
    field_alg

omit [DecidableEq F] in
theorem evenC_interleave (u0 u1 : List F) (h : u0.length = u1.length) : evenC (interleave u0 u1) = u0 := by
  match u0, u1, h with
  | [], [], _ => rfl
  | a :: as, b :: bs, h =>
    simp only [interleave, evenC, evenC_interleave as bs (by simpa using h)]

omit [DecidableEq F] in
theorem oddC_interleave (u0 u1 : List F) (h : u0.length = u1.length) : oddC (interleave u0 u1) = u1 := by
  match u0, u1, h with
  | [], [], _ => rfl
  | a :: as, b :: bs, h =>
    simp only [interleave, oddC, oddC_interleave as bs (by simpa using h)]

/-- Two codewords that agree with the halves of `f` on `a` common points of the folded domain
make a codeword that agrees with `f` on `2 a` points. -/
theorem agree_interleave {w : F} {d : Nat} (hw : IsGen w (d + 1)) (h2 : (add one one : F) ≠ zero)
    (f : Nat → F) (u0 u1 : List F) (h : u0.length = u1.length) :
    2 * agree2 (mul w w) (2 ^ d) (evenW (2 ^ d) f) (oddW w (2 ^ d) f) u0 u1
      ≤ agree w (2 ^ (d + 1)) f (interleave u0 u1) := by
  have key : ∀ j, (decide (evenW (2 ^ d) f j = evalCoeffs u0 (ringPow (mul w w) j))
        && decide (oddW w (2 ^ d) f j = evalCoeffs u1 (ringPow (mul w w) j))) = true →
      f j = evalCoeffs (interleave u0 u1) (ringPow w j)
        ∧ f (j + 2 ^ d) = evalCoeffs (interleave u0 u1) (ringPow w (j + 2 ^ d)) := by
    intro j hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨s1, s2⟩ := word_split hw h2 f j
    have hsq : mul (neg (ringPow w j)) (neg (ringPow w j)) = mul (ringPow w j) (ringPow w j) := by field_alg
    rw [ringPow_add_half hw, evalCoeffs_interleave _ _ h, evalCoeffs_interleave _ _ h, hsq, ← ringPow_sq,
      ← hp.1, ← hp.2]
    exact ⟨s1, s2.trans (by field_alg)⟩
  unfold agree agree2
  rw [Nat.pow_succ, Nat.mul_two, List.range_add, List.countP_append, List.countP_map, Nat.two_mul]
  refine Nat.add_le_add (List.countP_mono_left fun j _ hp => ?_) (List.countP_mono_left fun j _ hp => ?_)
  · simp only [decide_eq_true_eq]; exact (key j hp).1
  · simp only [Function.comp, decide_eq_true_eq]; rw [Nat.add_comm]; exact (key j hp).2

/-- **One fold back.** Under mutual agreement at `r`, a codeword `u` of `D` coefficients within
agreement `A` of the fold of `f` is the fold of a codeword `U` of `2 D` coefficients that agrees
with `f` on at least `2 A` points. -/
theorem lift_step {w : F} {d : Nat} (hw : IsGen w (d + 1)) (h2 : (add one one : F) ≠ zero)
    (D A : Nat) (hD : 1 ≤ D) (hDA : D ≤ A) (f : Nat → F) (r : F)
    (hmut : LineMut (mul w w) (2 ^ d) D A (evenW (2 ^ d) f) (oddW w (2 ^ d) f) r)
    (u : List F) (hu : u.length = D) (hA : A ≤ agree (mul w w) (2 ^ d) (foldW w (2 ^ d) r f) u) :
    ∃ U : List F, U.length = 2 * D ∧ foldC r U = u ∧ 2 * A ≤ agree w (2 ^ (d + 1)) f U := by
  have hinj : PtsInj (mul w w) (2 ^ d) := by
    cases d with
    | zero => exact ptsInj_one _
    | succ d => exact ptsInj_of_isGen (isGen_sq hw) h2
  obtain ⟨u0, u1, h0, h1, hu01, hag⟩ :=
    line_split (mul w w) (2 ^ d) hinj D A hD hDA (evenW (2 ^ d) f) (oddW w (2 ^ d) f) r hmut u hu hA
  have hl := h0.trans h1.symm
  refine ⟨interleave u0 u1, ?_, ?_, ?_⟩
  · rw [length_interleave _ _ hl, h0]
  · rw [foldC_interleave _ _ _ hl, hu01]
  · exact Nat.le_trans (Nat.mul_le_mul_left 2 hag) (agree_interleave hw h2 f u0 u1 hl)

/-! ## The folds of a round -/

/-- Mutual agreement at every fold made so far of a round that folds a word on `2^(dk + e)` points:
the fold with `e` folds still to make, the one being made included, is for the code of `Dk 2^(e-1)`
coefficients on `2^(dk + e - 1)` points at agreement `A 2^(e-1)`. -/
def GoodFold (dk Dk A : Nat) : Nat → F → (Nat → F) → List F → Prop
  | _, _, _, [] => True
  | 0, _, _, _ :: _ => True
  | e + 1, w, f, r :: rs =>
    LineMut (mul w w) (2 ^ (dk + e)) (Dk * 2 ^ e) (A * 2 ^ e) (evenW (2 ^ (dk + e)) f) (oddW w (2 ^ (dk + e)) f) r
      ∧ GoodFold dk Dk A e (mul w w) (foldW w (2 ^ (dk + e)) r f) rs

omit [DecidableEq F] in
theorem foldWs_snoc (w : F) (d : Nat) (rs : List F) (r : F) (f : Nat → F) (hd : rs.length < d) :
    foldWs w d (rs ++ [r]) f
      = foldW (ringPow w (2 ^ rs.length)) (2 ^ (d - rs.length - 1)) r (foldWs w d rs f) := by
  induction rs generalizing w d f with
  | nil =>
    simp only [List.nil_append, foldWs, List.length_nil, Nat.pow_zero, Nat.sub_zero, ringPow, mul_one]
  | cons r0 rs ih =>
    simp only [List.length_cons] at hd
    simp only [List.cons_append, foldWs, List.length_cons]
    rw [ih (mul w w) (d - 1) _ (by omega), ringPow_sq_pow]
    have e1 : d - 1 - rs.length - 1 = d - (rs.length + 1) - 1 := by omega
    rw [e1]

/-- One more fold: mutual agreement at the new challenge, for the word folded so far. -/
theorem goodFold_snoc (dk Dk A e : Nat) (w : F) (f : Nat → F) (rs : List F) (r : F) (hj : rs.length < e) :
    GoodFold dk Dk A e w f (rs ++ [r]) ↔
      GoodFold dk Dk A e w f rs ∧
        LineMut (ringPow w (2 ^ (rs.length + 1))) (2 ^ (dk + (e - rs.length - 1)))
          (Dk * 2 ^ (e - rs.length - 1)) (A * 2 ^ (e - rs.length - 1))
          (evenW (2 ^ (dk + (e - rs.length - 1))) (foldWs w (dk + e) rs f))
          (oddW (ringPow w (2 ^ rs.length)) (2 ^ (dk + (e - rs.length - 1))) (foldWs w (dk + e) rs f)) r := by
  induction rs generalizing e w f with
  | nil =>
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by simp only [List.length_nil] at hj; omega⟩
    have e1 : e + 1 - 0 - 1 = e := by omega
    have p2 : ringPow w 2 = mul w w := by simp only [ringPow, mul_one]
    have p1 : ringPow w 1 = w := by simp only [ringPow, mul_one]
    simp only [List.nil_append, GoodFold, List.length_nil, and_true, true_and, Nat.zero_add, Nat.pow_zero,
      Nat.pow_one, e1, foldWs, p1, p2]
  | cons r0 rs ih =>
    simp only [List.length_cons] at hj
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have hj' : rs.length < e := by omega
    have e1 : e + 1 - (rs.length + 1) - 1 = e - rs.length - 1 := by omega
    have e2 : dk + (e + 1) - 1 = dk + e := by omega
    simp only [List.cons_append, GoodFold, List.length_cons, foldWs, e1, e2]
    rw [ih e (mul w w) _ hj', and_assoc, ringPow_sq_pow, ringPow_sq_pow]

theorem lift_fold_aux (dk Dk A : Nat) (hDk : 1 ≤ Dk) (hDA : Dk ≤ A) (h2 : (add one one : F) ≠ zero) :
    ∀ (e : Nat) (w : F) (f : Nat → F) (rs : List F), (1 ≤ e → IsGen w (dk + e)) → rs.length = e →
      GoodFold dk Dk A e w f rs →
      ∀ V : List F, V.length = Dk →
        A ≤ agree (ringPow w (2 ^ e)) (2 ^ dk) (foldWs w (dk + e) rs f) V →
        ∃ U : List F, U.length = Dk * 2 ^ e ∧ A * 2 ^ e ≤ agree w (2 ^ (dk + e)) f U ∧ foldCs rs U = V := by
  intro e
  induction e with
  | zero =>
    intro w f rs _ hrs _ V hV hA
    have hnil : rs = [] := List.length_eq_zero_iff.mp hrs
    subst hnil
    have p1 : ringPow w 1 = w := by simp only [ringPow, mul_one]
    refine ⟨V, by simpa using hV, ?_, rfl⟩
    simpa only [foldWs, Nat.pow_zero, p1, Nat.mul_one, Nat.add_zero] using hA
  | succ e ih =>
    intro w f rs hw hrs hg V hV hA
    match rs, hrs, hg, hA with
    | r :: rs, hrs, hg, hA =>
      have hrs' : rs.length = e := by simpa using hrs
      have hw1 : IsGen w (dk + e + 1) := hw (by omega)
      obtain ⟨hmut, hg'⟩ := hg
      have hw' : 1 ≤ e → IsGen (mul w w) (dk + e) := by
        intro he
        obtain ⟨d', hd'⟩ : ∃ d', dk + e = d' + 1 := ⟨dk + e - 1, by omega⟩
        rw [hd'] at hw1 ⊢
        exact isGen_sq hw1
      have hA' : A ≤ agree (ringPow (mul w w) (2 ^ e)) (2 ^ dk)
          (foldWs (mul w w) (dk + e) rs (foldW w (2 ^ (dk + e)) r f)) V := by
        rw [ringPow_sq_pow]; exact hA
      obtain ⟨U', hU', hag', hf'⟩ := ih (mul w w) _ rs hw' hrs' hg' V hV hA'
      obtain ⟨U, hU, hfU, hag⟩ := lift_step hw1 h2 (Dk * 2 ^ e) (A * 2 ^ e)
        (Nat.mul_pos hDk (Nat.two_pow_pos e)) (Nat.mul_le_mul_right _ hDA) f r hmut U' hU' hag'
      refine ⟨U, ?_, ?_, ?_⟩
      · rw [hU, Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm 2]
      · rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (A * 2 ^ e) 2]; exact hag
      · show foldCs rs (foldC r U) = V
        rw [hfU, hf']

/-- **The folds of a round back.** Under mutual agreement at every fold, a codeword `V` of `Dk`
coefficients within agreement `A` of the round's folded word is the fold `foldCs rs U` of a
codeword `U` of `Dk 2^e` coefficients that agrees with the round's word on at least `A 2^e`
points. -/
theorem lift_fold (dk Dk A : Nat) (hDk : 1 ≤ Dk) (hDA : Dk ≤ A) (h2 : (add one one : F) ≠ zero) :
    ∀ (e : Nat) (w : F) (f : Nat → F) (rs : List F), IsGen w (dk + e) → rs.length = e →
      GoodFold dk Dk A e w f rs →
      ∀ V : List F, V.length = Dk →
        A ≤ agree (ringPow w (2 ^ e)) (2 ^ dk) (foldWs w (dk + e) rs f) V →
        ∃ U : List F, U.length = Dk * 2 ^ e ∧ A * 2 ^ e ≤ agree w (2 ^ (dk + e)) f U ∧ foldCs rs U = V :=
  fun e w f rs hw => lift_fold_aux dk Dk A hDk hDA h2 e w f rs (fun _ => hw)

/-! ## Lists -/

/-- Every word has at most `l` codewords of `D` coefficients within agreement `A` on the first
`n` powers of `w`: a list `J` holds them all. -/
def ListBound (w : F) (n D A l : Nat) : Prop :=
  ∀ f : Nat → F, ∃ J : List (List F), J.length ≤ l ∧
    ∀ u : List F, u.length = D → A ≤ agree w n f u → u ∈ J

/-- Every two words have at most `l` pairs of codewords of `D` coefficients agreeing with both on
`A` common points. -/
def PairListBound (w : F) (n D A l : Nat) : Prop :=
  ∀ g0 g1 : Nat → F, ∃ J : List (List F × List F), J.length ≤ l ∧
    ∀ u0 u1 : List F, u0.length = D → u1.length = D → A ≤ agree2 w n g0 g1 u0 u1 → (u0, u1) ∈ J

/-- The pairs agreeing with two words on the powers of `w^2` are codewords of twice the
coefficients agreeing with one word on the powers of `w`. -/
theorem pairList_of_list {w : F} {d : Nat} (hw : IsGen w (d + 1)) (h2 : (add one one : F) ≠ zero)
    (D A l : Nat) (h : ListBound w (2 ^ (d + 1)) (2 * D) (2 * A) l) :
    PairListBound (mul w w) (2 ^ d) D A l := by
  intro g0 g1
  let f : Nat → F := fun i =>
    if i < 2 ^ d then add (g0 i) (mul (ringPow w i) (g1 i))
    else sub (g0 (i - 2 ^ d)) (mul (ringPow w (i - 2 ^ d)) (g1 (i - 2 ^ d)))
  have hf : ∀ j, j < 2 ^ d → evenW (2 ^ d) f j = g0 j ∧ oddW w (2 ^ d) f j = g1 j := by
    intro j hj
    have hx := LawfulField.mul_inv_cancel _ (ringPow_ne_zero hw j)
    have ht := two_inv2 (F := F) h2
    have f1 : f j = add (g0 j) (mul (ringPow w j) (g1 j)) := by simp only [f, hj, ite_true]
    have f2 : f (j + 2 ^ d) = sub (g0 j) (mul (ringPow w j) (g1 j)) := by
      have hn : ¬ (j + 2 ^ d < 2 ^ d) := by omega
      simp only [f, hn, ite_false, Nat.add_sub_cancel]
    simp only [evenW, oddW, f1, f2]
    exact unsplit_alg _ _ _ _ _ hx ht
  obtain ⟨J, hJ, hmem⟩ := h f
  refine ⟨J.map (fun U => (evenC U, oddC U)), by simpa using hJ, ?_⟩
  intro u0 u1 h0 h1 hag
  have hl := h0.trans h1.symm
  have hU : interleave u0 u1 ∈ J := by
    apply hmem _ (by rw [length_interleave _ _ hl, h0])
    refine Nat.le_trans ?_ (agree_interleave hw h2 f u0 u1 hl)
    apply Nat.mul_le_mul_left
    refine Nat.le_trans hag ?_
    apply List.countP_mono_left
    intro j hj hp
    obtain ⟨a, b⟩ := hf j (List.mem_range.mp hj)
    rw [a, b]; exact hp
  exact List.mem_map.mpr ⟨_, hU, by rw [evenC_interleave _ _ hl, oddC_interleave _ _ hl]⟩

#assert_std_axioms lift_fold goodFold_snoc line_split isGen_pow ptsInj_of_isGen pairList_of_list foldW_cw eq_of_evals

end Dsig.Crypto.Whir
