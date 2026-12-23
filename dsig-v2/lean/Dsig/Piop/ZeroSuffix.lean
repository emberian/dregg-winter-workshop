-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.PointerLinkParts
import Dsig.Piop.TwistOneBit
import Dsig.Tactics.FieldAlg
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Piop.ZeroSuffix` — a summand of fewer variables inside a longer sum-check

A sum-check over `N` variables can carry a summand that has `n ≤ N` of them: its first factor (a
weight) is placed on the zero suffix of the cube and every other factor is repeated along the
variables past `n`. Over the cube the summand is then its own sum; at a point `r` it is its value at
the prefix `r.take n` times the selector of the zero suffix; and it has the factors it had, so its
degree in a variable is what it was. Summands so placed share the rounds of one sum-check, each
ending at a prefix of the one point, and none of them needs a coin of its own.

* `repeatLow`, `suffix`; `pad_eval`, `repeat_eval`: a placed table and a repeated table at a point.
  `sum_low`: a table that is zero past its first `2^n` entries sums to its sum over them.
* `padTerms n ts`: the terms `ts` so placed. `padTerms_cube`: their sum over the cube of `N ≥ n`
  variables is the sum of `ts` over its own; `padTerms_mle`: at `r` they are `suffix n r` times `ts` at
  `r.take n`; `padTerms_valid`, `padTerms_deg`: they are terms of the degree `ts` had.
* `cubeSum_range`, `evalMle_range`: the terms of several summands, one after another.
-/

namespace Dsig.Piop.ZeroSuffix

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Piop.PointerLink (ind placed mle_placed)

set_option autoImplicit false

variable {R : Type} [LawfulField R]

/-- A table of `2^n` entries repeated along every variable past `n`. -/
def repeatLow (n : Nat) (f : Nat → R) (x : Nat) : R := f (x % 2 ^ n)

/-- The selector of the zero suffix past `n` variables, at `r`: `Π_{j ≥ n} (1 - r_j)`. -/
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

/-- A table that is zero past its first `2^n` entries sums to its sum over them. -/
theorem sum_low (n N : Nat) (h : n ≤ N) (f : Nat → R) :
    sumTo (fun x => if x < 2 ^ n then f x else zero) (2 ^ N) = sumTo f (2 ^ n) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ N = 2 ^ n + k :=
    ⟨2 ^ N - 2 ^ n, by have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega⟩
  rw [hk, sumTo_add_len, sumTo_congr (2 ^ n) (fun x hx => ite_eq_left hx),
    sumTo_eq_zero k (fun i _ => ite_eq_right (by omega)), add_zero]

/-! ## Terms -/

/-- A term's factors, the first placed on the zero suffix and the others repeated. -/
def padFactors (n : Nat) : List (Factor R) → List (Factor R)
  | [] => []
  | f :: fs => Factor.full (placed n 0 f.tab) :: fs.map fun g => Factor.full (repeatLow n g.tab)

/-- The terms `ts` of `n` variables inside a longer sum-check. -/
def padTerms (n : Nat) (ts : List (Term R)) : List (Term R) := ts.map fun t => (t.1, padFactors n t.2)

theorem prodAt_repeat (n x : Nat) : ∀ fs : List (Factor R),
    prodAt (fs.map fun g => Factor.full (repeatLow n g.tab)) x = prodAt fs (x % 2 ^ n)
  | [] => rfl
  | f :: fs => by
    show mul (f.tab (x % 2 ^ n)) (prodAt (fs.map fun g => Factor.full (repeatLow n g.tab)) x)
      = mul (f.tab (x % 2 ^ n)) (prodAt fs (x % 2 ^ n))
    rw [prodAt_repeat n x fs]

theorem prodAt_pad (n x : Nat) : ∀ fs : List (Factor R), fs ≠ [] →
    prodAt (padFactors n fs) x = if x < 2 ^ n then prodAt fs x else zero
  | [], h => absurd rfl h
  | f :: fs, _ => by
    show mul (if 0 ≤ x ∧ x < 0 + 2 ^ n then f.tab (x - 0) else zero)
      (prodAt (fs.map fun g => Factor.full (repeatLow n g.tab)) x) = _
    rw [prodAt_repeat]
    by_cases hx : x < 2 ^ n
    · rw [ite_eq_left hx, ite_eq_left (show 0 ≤ x ∧ x < 0 + 2 ^ n from ⟨Nat.zero_le _, by omega⟩),
        Nat.sub_zero, Nat.mod_eq_of_lt hx]
      rfl
    · rw [ite_eq_right hx, ite_eq_right (show ¬ (0 ≤ x ∧ x < 0 + 2 ^ n) from fun h => hx (by omega)),
        LawfulCommRing.zero_mul]

theorem evalTerms_pad (n x : Nat) : ∀ ts : List (Term R), (∀ t ∈ ts, t.2 ≠ []) →
    evalTerms (padTerms n ts) x = if x < 2 ^ n then evalTerms ts x else zero
  | [], _ => by
    by_cases hx : x < 2 ^ n
    · rw [ite_eq_left hx]; rfl
    · rw [ite_eq_right hx]; rfl
  | t :: ts, h => by
    show add (mul t.1 (prodAt (padFactors n t.2) x)) (evalTerms (padTerms n ts) x) = _
    rw [prodAt_pad n x t.2 (h t List.mem_cons_self),
      evalTerms_pad n x ts (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))]
    by_cases hx : x < 2 ^ n
    · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx]; rfl
    · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hx, LawfulCommRing.mul_zero, add_zero]

/-- **The sum.** Over a cube with room for them, the placed terms sum to the terms' own sum. -/
theorem padTerms_cube (n N : Nat) (h : n ≤ N) (ts : List (Term R)) (hne : ∀ t ∈ ts, t.2 ≠ []) :
    cubeSum (padTerms n ts) N = cubeSum ts n := by
  unfold cubeSum
  rw [sumTo_congr _ (fun x _ => evalTerms_pad n x ts hne)]
  exact sum_low n N h (evalTerms ts)

theorem prodMle_repeat (n : Nat) (r : List R) (h : n ≤ r.length) : ∀ fs : List (Factor R),
    prodMle (fs.map fun g => Factor.full (repeatLow n g.tab)) r = prodMle fs (r.take n)
  | [] => rfl
  | f :: fs => by
    show mul (mle (repeatLow n f.tab) r) (prodMle (fs.map fun g => Factor.full (repeatLow n g.tab)) r)
      = mul (mle f.tab (r.take n)) (prodMle fs (r.take n))
    rw [repeat_eval n r h, prodMle_repeat n r h fs]

theorem prodMle_pad (n : Nat) (r : List R) (h : n ≤ r.length) : ∀ fs : List (Factor R), fs ≠ [] →
    prodMle (padFactors n fs) r = mul (suffix n r) (prodMle fs (r.take n))
  | [], hne => absurd rfl hne
  | f :: fs, _ => by
    show mul (mle (placed n 0 f.tab) r) (prodMle (fs.map fun g => Factor.full (repeatLow n g.tab)) r)
      = mul (suffix n r) (mul (mle f.tab (r.take n)) (prodMle fs (r.take n)))
    rw [pad_eval n r h, prodMle_repeat n r h fs]
    field_alg

/-- **The end.** At a point `r` the placed terms are the selector of the zero suffix times the terms
at their prefix of `r`. -/
theorem padTerms_mle (n : Nat) (r : List R) (h : n ≤ r.length) : ∀ ts : List (Term R), (∀ t ∈ ts, t.2 ≠ []) →
    evalMle (padTerms n ts) r = mul (suffix n r) (evalMle ts (r.take n))
  | [], _ => (LawfulCommRing.mul_zero _).symm
  | t :: ts, hne => by
    show add (mul t.1 (prodMle (padFactors n t.2) r)) (evalMle (padTerms n ts) r)
      = mul (suffix n r) (add (mul t.1 (prodMle t.2 (r.take n))) (evalMle ts (r.take n)))
    rw [prodMle_pad n r h t.2 (hne t List.mem_cons_self),
      padTerms_mle n r h ts (fun t' ht' => hne t' (List.mem_cons_of_mem _ ht'))]
    field_alg

theorem mem_padFactors (n : Nat) (fs : List (Factor R)) (f : Factor R) (hf : f ∈ padFactors n fs) :
    ∃ tab, f = Factor.full tab := by
  cases fs with
  | nil => simp [padFactors] at hf
  | cons g gs =>
    simp only [padFactors, List.mem_cons, List.mem_map] at hf
    rcases hf with rfl | ⟨g', _, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem padTerms_valid (n : Nat) (ts : List (Term R)) : TermsValid (padTerms n ts) := by
  intro t ht f hf
  obtain ⟨t₀, _, rfl⟩ := List.mem_map.mp ht
  obtain ⟨tab, rfl⟩ := mem_padFactors n t₀.2 f hf
  exact Factor.full_valid tab

theorem padFactors_length (n : Nat) : ∀ fs : List (Factor R), (padFactors n fs).length = fs.length
  | [] => rfl
  | f :: fs => by simp [padFactors]

/-- The placed terms have the factors the terms had: a bound on their number bounds the degree. -/
theorem padTerms_deg (n D : Nat) (ts : List (Term R)) (h : ∀ t ∈ ts, t.2.length ≤ D) :
    ∀ t ∈ padTerms n ts, ∀ i, termDeg t i ≤ D := by
  intro t ht i
  obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  show (padFactors n t₀.2).length ≤ D
  rw [padFactors_length]
  exact h t₀ ht₀

/-! ## Several summands -/

theorem evalTerms_append : ∀ (a b : List (Term R)) (x : Nat),
    evalTerms (a ++ b) x = add (evalTerms a x) (evalTerms b x)
  | [], _, _ => (zero_add _).symm
  | t :: a, b, x => by
    show add _ (evalTerms (a ++ b) x) = add (add _ (evalTerms a x)) _
    rw [evalTerms_append a b x, add_assoc]

theorem evalMle_append : ∀ (a b : List (Term R)) (rs : List R),
    evalMle (a ++ b) rs = add (evalMle a rs) (evalMle b rs)
  | [], _, _ => (zero_add _).symm
  | t :: a, b, rs => by
    show add _ (evalMle (a ++ b) rs) = add (add _ (evalMle a rs)) _
    rw [evalMle_append a b rs, add_assoc]

/-- The terms of `K` summands, one after another, sum over a cube to the sum of their sums. -/
theorem cubeSum_range (g : Nat → List (Term R)) (N : Nat) : ∀ K,
    cubeSum ((List.range K).flatMap g) N = sumTo (fun k => cubeSum (g k) N) K
  | 0 => by
    unfold cubeSum
    exact sumTo_eq_zero _ fun _ _ => rfl
  | K + 1 => by
    have e : cubeSum ((List.range K).flatMap g ++ g K) N
        = add (cubeSum ((List.range K).flatMap g) N) (cubeSum (g K) N) := by
      unfold cubeSum
      rw [← sumTo_add]
      exact sumTo_congr _ fun x _ => evalTerms_append _ _ x
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, e,
      cubeSum_range g N K]
    rfl

/-- At a point they are the sum of their values. -/
theorem evalMle_range (g : Nat → List (Term R)) (r : List R) : ∀ K,
    evalMle ((List.range K).flatMap g) r = sumTo (fun k => evalMle (g k) r) K
  | 0 => rfl
  | K + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      evalMle_append, evalMle_range g r K]
    rfl

#assert_std_axioms pad_eval repeat_eval sum_low padTerms_cube padTerms_mle padTerms_valid padTerms_deg
  cubeSum_range evalMle_range

end Dsig.Piop.ZeroSuffix
