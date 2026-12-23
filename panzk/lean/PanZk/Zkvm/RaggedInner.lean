-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.HiddenRagged

/-! The ragged inner sum. After the outer sum-check every region `m` of a regions
batch is left with a claim on its own cube of `n_m = 6 + word_vars_m` variables:
its step weight against its segment, `Σ_x W_m(x) M_m(x)`, is its sides'
`A_m + γ B_m + γ² C_m` less the constants. The regions' claims are one sum-check
over the cube of the longest. Region `m` is weighed by `g^m`, `g = γ³`; its
weight is placed on the zero suffix of the large cube and its segment repeated,
so one suffix selector survives in the product and the individual degree is two.

* `cube`: the sum over the large cube is the regions' own sums by powers of `g`.
* `terminal`: at a point `r` the summand is, by powers of `g`, each region's
  suffix selector at `r` times its weight and its segment at its prefix of `r`.
  Every region's point is a prefix of the one point.
* `valid`: two factors a term, so a round is two coefficients.
* `rlc_sides`, `gamma_count`: the regions' claims by powers of `γ³` are their
  sides, three a region, by powers of `γ`; sides that are not the true ones agree
  with them for at most `3 K - 1` of any distinct `γ`. -/

namespace PanZk.Zkvm.RaggedInner
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Piop.PointerLink (ind placed mle_placed)
open Dsig.Spine (rlc)
open HiddenRagged (repeatLow)

set_option autoImplicit false
variable {R : Type} [LawfulField R]

/-- One region of the inner batch: its variables, and by position of its cube
its step weight and its segment. -/
structure Region (R : Type) where
  n : Nat
  w : Nat → R
  m : Nat → R

/-- What the zero-suffix selector of a region of `n` variables is at `r`. -/
def suffix (n : Nat) (r : List R) : R := mle (ind 0) (r.drop n)

theorem pad_eval (n : Nat) (r : List R) (h : n ≤ r.length) (f : Nat → R) :
    mle (placed n 0 f) r = mul (mle f (r.take n)) (suffix n r) := by
  have e := mle_placed n 0 f (r.take n) (r.drop n) (by simp [Nat.min_eq_left h]) (Nat.dvd_zero _)
  rw [List.take_append_drop, Nat.zero_div] at e
  exact e

theorem repeat_eval (n : Nat) (r : List R) (h : n ≤ r.length) (f : Nat → R) :
    mle (repeatLow n f) r = mle f (r.take n) := by
  conv => lhs; rw [← List.take_append_drop n r, Twist.mle_append, List.length_take, Nat.min_eq_left h]
  refine Eq.trans ?_ (mle_const (mle f (r.take n)) (r.drop n))
  apply mle_congr
  intro u _
  refine mle_congr _ fun x hx => ?_
  rw [List.length_take, Nat.min_eq_left h] at hx
  rw [repeatLow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

/-- The batch's terms: region `m` by `a g^m`, its weight placed on the zero
suffix and its segment repeated. -/
def terms (g : R) : R → List (Region R) → List (Term R)
  | _, [] => []
  | a, q :: qs =>
    (a, [Factor.full (placed q.n 0 q.w), Factor.full (repeatLow q.n q.m)]) :: terms g (mul a g) qs

theorem valid (g a : R) (qs : List (Region R)) :
    TermsValid (terms g a qs) ∧ ∀ t ∈ terms g a qs, ∀ i, termDeg t i ≤ 2 := by
  induction qs generalizing a with
  | nil => simp [terms, TermsValid]
  | cons q qs ih =>
    obtain ⟨hv, hd⟩ := ih (mul a g)
    constructor
    · intro t ht f hf
      rw [terms, List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> exact Factor.full_valid _
      · exact hv t ht f hf
    · intro t ht i
      rw [terms, List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp [termDeg, Factor.full]
      · exact hd _ ht _

private theorem sum_split (f : Nat → R) (a : Nat) :
    ∀ k, sumTo f (a + k) = add (sumTo f a) (sumTo (fun l => f (a + l)) k)
  | 0 => (add_zero _).symm
  | k + 1 => by
    show add (sumTo f (a + k)) (f (a + k)) = add (sumTo f a) (add (sumTo (fun l => f (a + l)) k) (f (a + k)))
    rw [sum_split f a k, add_assoc]

/-- A table that is zero past its first `2^n` entries sums to its sum over them. -/
theorem sum_low (n N : Nat) (h : n ≤ N) (f : Nat → R) :
    sumTo (fun x => if x < 2 ^ n then f x else zero) (2 ^ N) = sumTo f (2 ^ n) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ N = 2 ^ n + k :=
    ⟨2 ^ N - 2 ^ n, by have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega⟩
  rw [hk, sum_split, sumTo_congr (2 ^ n) (fun x hx => ite_eq_left hx),
    sumTo_eq_zero k (fun i _ => ite_eq_right (by omega)), add_zero]

/-- A region's own sum: its step weight against its segment over its cube. -/
def own (q : Region R) : R := sumTo (fun x => mul (q.w x) (q.m x)) (2 ^ q.n)

/-- **The sum.** Over the cube of `N` variables, which has room for every
region, the batch sums to the regions' own sums by powers of `g`. -/
theorem cube (g a : R) (qs : List (Region R)) (N : Nat) (hN : ∀ q ∈ qs, q.n ≤ N) :
    cubeSum (terms g a qs) N = mul a (rlc g (qs.map own)) := by
  induction qs generalizing a with
  | nil => simp [terms, cubeSum, evalTerms, rlc, UniPoly.evalCoeffs, LawfulCommRing.mul_zero,
      sumTo_eq_zero _ (fun _ _ => rfl)]
  | cons q qs ih =>
    have eq (x : Nat) : evalTerms (terms g a (q :: qs)) x =
        add (mul a (if x < 2 ^ q.n then mul (q.w x) (q.m x) else zero))
          (evalTerms (terms g (mul a g) qs) x) := by
      simp only [terms, evalTerms, prodAt, Factor.full, mul_one, placed, Nat.zero_le, true_and,
        Nat.zero_add, Nat.sub_zero, repeatLow]
      by_cases hx : x < 2 ^ q.n
      · simp only [hx, ite_true, Nat.mod_eq_of_lt hx]
      · simp [hx, LawfulCommRing.mul_zero, zero_mul, zero_add]
    have ih' := ih (mul a g) (fun x hx => hN x (List.mem_cons_of_mem _ hx))
    unfold cubeSum at ih' ⊢
    rw [sumTo_congr _ (fun x _ => eq x), sumTo_add, sumTo_mul_left,
      sum_low q.n N (hN q List.mem_cons_self), ih']
    simp only [List.map_cons, rlc, UniPoly.evalCoeffs, own]
    field_alg

/-- What a region leaves at the point `r`: its suffix selector there, times its
weight and its segment at its own prefix of `r`. -/
def answer (r : List R) (q : Region R) : R :=
  mul (suffix q.n r) (mul (mle q.w (r.take q.n)) (mle q.m (r.take q.n)))

/-- **The final check.** At a point `r` of at least every region's variables the
summand is the regions' answers by powers of `g`. -/
theorem terminal (g a : R) (qs : List (Region R)) (r : List R) (hr : ∀ q ∈ qs, q.n ≤ r.length) :
    evalMle (terms g a qs) r = mul a (rlc g (qs.map (answer r))) := by
  induction qs generalizing a with
  | nil => exact (LawfulCommRing.mul_zero a).symm
  | cons q qs ih =>
    have h := hr q List.mem_cons_self
    simp only [terms, evalMle, prodMle, Factor.full, mul_one, pad_eval q.n r h, repeat_eval q.n r h,
      ih (mul a g) (fun x hx => hr x (List.mem_cons_of_mem _ hx)), List.map_cons, rlc,
      UniPoly.evalCoeffs, answer]
    field_alg

/-- The regions' claims by powers of `γ³`, each its three sides by `1, γ, γ²`,
are the sides, three a region, by powers of `γ`. -/
theorem rlc_sides (γ : R) : ∀ ts : List (R × R × R),
    rlc (mul (mul γ γ) γ) (ts.map fun t => add t.1 (add (mul γ t.2.1) (mul (mul γ γ) t.2.2))) =
      rlc γ (ts.flatMap fun t => [t.1, t.2.1, t.2.2])
  | [] => rfl
  | t :: ts => by
    have ih := rlc_sides γ ts
    simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append, rlc,
      UniPoly.evalCoeffs] at ih ⊢
    rw [ih]
    field_alg

/-- **Batching.** Sides that are not the true ones agree with them, by powers of
`γ`, for at most one less than their number of any distinct `γ`. -/
theorem gamma_count [DecidableEq R] (S : List R) (hS : S.Nodup) (claimed truth : List R)
    (hlen : claimed.length = truth.length) (hne : claimed ≠ truth) :
    (S.filter fun γ => decide (rlc γ truth = rlc γ claimed)).length ≤ claimed.length - 1 :=
  Dsig.Spine.batch_bad_challenges_le claimed truth hlen hne S hS

#assert_std_axioms pad_eval repeat_eval valid sum_low cube terminal rlc_sides gamma_count
end PanZk.Zkvm.RaggedInner
