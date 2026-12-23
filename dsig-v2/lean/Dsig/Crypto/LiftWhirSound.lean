-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.Core
import Dsig.Piop.SpanRlc
import Dsig.Tactics.FieldAlg
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Crypto.LiftWhirSound` — a lifted opening reduces to WHIR on the combined row

`dsig_whir::lift` (LiftWHIR, Zhang, Zhang, Wei, Qin and Deng, ePrint 2026/1561) commits to a table
as `m` rows of `k` coefficients, each row encoded alone on a domain `L`, and carries the rows'
values at out-of-domain points `αs` drawn after the commitment. To open at a point, the prover
sends the rows' values `v`; the verifier draws a row challenge `r` and a combining challenge `γ`,
and WHIR runs on the combined word `sum_i r_i f_i` with the claims on `sum_i r_i U_i` that `r`
makes of `v` and of the commitment's values. This file proves that reduction, for any field, with
every excluded challenge counted. The names follow the paper's Appendix A.

* `collide_count_le`, `collide_all_count_le`, `deepBad_count_le`, `separates_of_not_deepBad`
  (Lemma A.7, first half): two different candidates have the same row values at one point for at
  most `k - 1` points, so of the `|S|^s` choices of `s` points at most `C(|J|, 2) (k - 1)^s` fail
  to separate a list `J` of candidates (`two_mul_length_pairs` counts the pairs). Separating
  points leave at most one candidate with any given values.
* `mutual_cons`, `mutual_single`, `notMutual_count_le`: mutual agreement of `m` rows under
  independent coefficients follows from mutual agreement on lines. If every line has at most `e`
  exceptional coefficients, at most `(m - 1) e |S|^(m-1) + |S|^(m-1)` of the `|S|^m` row
  challenges are exceptional.
* `folded_candidate` (Lemma A.6): under mutual agreement, a polynomial within the agreement of
  the combined word is `sum_i r_i U_i` for a candidate `U`. `honest_combined_word` is the
  converse fact an honest prover uses: the combined word of codewords is the codeword of the
  combined row, so nothing is encoded during the opening.
* `rowBad_count_le` (Lemma A.7, second half, and the evaluation claim): at most `|J| |S|^(m-1)`
  row challenges let a candidate through whose row values differ from the claimed ones.
* `gammaBad_count_le` (Lemma A.5): at most `|J| (n - 1)` combining challenges, for `n` claims.
* `lift_sound`, `lift_sound_pinned` (Theorem A.9): outside those sets, what WHIR establishes
  about the combined word is that the one candidate with the commitment's out-of-domain values
  has the row values the prover sent, for every claim; the verifier's own check of those values
  is then the claimed evaluation of that candidate.

Over a field of `q` elements with all challenges drawn from it, the counts are the terms of
`dsig_whir::schedule` for a lifted plan: `C(l, 2) ((k - 1) / q)^s` for the out-of-domain points,
`(m - 1) err* + (l + 1) / q` for the row challenge and `l (n - 1) / q` for the combination, with
`l` the size of the candidate list and `err*` the exceptional fraction of a line.

Two facts enter as hypotheses, in the form the theorems that give them have. The list `J` holds
every candidate (`hJ`); its size is bounded by the Johnson bound for interleaved words. The
exceptional coefficients of a line number at most `e` (`hline`), which for Reed–Solomon codes up
to the Johnson radius is Dao, Kominers and Thaler's theorem (ePrint 2026/2056, Theorem 5.12;
`ReedSolomon.johnson_lineMCA_probability` in ArkLib).
-/

namespace Dsig.Crypto.LiftWhir

open Dsig.Piop CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## Counting over tuples of challenges -/

section Counting

variable {A B : Type}

/-- `S^n`. The head coordinate varies fastest: the tuples over one tail are consecutive, so a
count over `S^(n+1)` is a sum over tails of a count over heads. -/
def tuples (S : List A) : Nat → List (List A)
  | 0 => [[]]
  | n + 1 => (tuples S n).flatMap fun t => S.map fun a => a :: t

theorem countP_tuples_succ (S : List A) (n : Nat) (P : List A → Bool) :
    (tuples S (n + 1)).countP P = ((tuples S n).map fun t => S.countP fun a => P (a :: t)).sum := by
  simp only [tuples, List.countP_flatMap]
  congr 1
  apply List.map_congr_left
  intro t _
  simp [List.countP_map, Function.comp_def]

theorem sum_map_le (l : List B) (f g : B → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem sum_map_const (l : List B) (c : Nat) : (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem sum_map_add (l : List B) (f g : B → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_mul_right (l : List B) (f : B → Nat) (c : Nat) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

/-- A sum of `c` over the members that satisfy `p`. -/
theorem sum_map_ite (l : List B) (p : B → Bool) (c : Nat) :
    (l.map fun x => if p x = true then c else 0).sum = l.countP p * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
    cases p a <;> simp [Nat.add_mul, Nat.add_comm]

theorem length_tuples (S : List A) : ∀ n, (tuples S n).length = S.length ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [tuples, List.length_flatMap, List.length_map]
    rw [sum_map_const, length_tuples S n, Nat.pow_succ]

theorem countP_or_le (l : List B) (p q : B → Bool) :
    l.countP (fun x => p x || q x) ≤ l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

theorem countP_mono (l : List B) (p q : B → Bool) (h : ∀ x ∈ l, p x = true → q x = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    have ih' := ih fun x hx => h x (by simp [hx])
    have ha := h a (by simp)
    cases hp : p a
    · simp; omega
    · rw [ha hp]; simp; omega

/-- **Union bound.** When each of the events `bad e` holds on at most `c / d` of the members of
`l`, some event of `es` holds on at most `|es| c / d` of them. -/
theorem countP_any_le {E : Type} (l : List B) (es : List E) (bad : E → B → Bool) (c d : Nat)
    (h : ∀ e ∈ es, l.countP (bad e) * d ≤ c) :
    l.countP (fun x => es.any fun e => bad e x) * d ≤ es.length * c := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have h1 := h e (by simp)
    have h2 := ih fun e' he' => h e' (by simp [he'])
    have h3 := Nat.mul_le_mul_right d (countP_or_le l (bad e) (fun x => es.any fun e => bad e x))
    rw [Nat.add_mul] at h3
    simp only [List.any_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The unordered pairs of a list. -/
def pairs : List A → List (A × A)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairs xs

theorem mem_pairs : ∀ (l : List A) (p : A × A), p ∈ pairs l → p.1 ∈ l ∧ p.2 ∈ l
  | [], p, h => by simp [pairs] at h
  | x :: xs, p, h => by
    simp only [pairs, List.mem_append, List.mem_map] at h
    rcases h with ⟨y, hy, rfl⟩ | h
    · exact ⟨by simp, by simp [hy]⟩
    · have := mem_pairs xs p h
      exact ⟨by simp [this.1], by simp [this.2]⟩

theorem mem_pairs_or : ∀ (l : List A) (x y : A), x ∈ l → y ∈ l → x ≠ y →
    (x, y) ∈ pairs l ∨ (y, x) ∈ pairs l
  | [], _, _, hx, _, _ => by simp at hx
  | a :: l, x, y, hx, hy, hne => by
    simp only [pairs, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hne
      · exact Or.inl (Or.inl ⟨y, hy', rfl⟩)
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr (Or.inl ⟨x, hx', rfl⟩)
      · rcases mem_pairs_or l x y hx' hy' hne with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)

/-- A list of `l` members has `l (l - 1) / 2` pairs. -/
theorem two_mul_length_pairs : ∀ l : List A, 2 * (pairs l).length = l.length * (l.length - 1)
  | [] => rfl
  | x :: xs => by
    have ih := two_mul_length_pairs xs
    simp only [pairs, List.length_append, List.length_map, List.length_cons, Nat.add_sub_cancel]
    rw [Nat.mul_add, ih]
    cases xs.length with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, Nat.add_mul (n + 1) 1 (n + 1), Nat.mul_comm (n + 1) n,
        Nat.add_mul n 1 (n + 1)]
      omega

/-- A predicate that at most one member of a list without repetition satisfies. -/
theorem countP_le_one (S : List A) (hS : S.Nodup) (p : A → Bool)
    (huniq : ∀ a b, a ∈ S → b ∈ S → p a = true → p b = true → a = b) : S.countP p ≤ 1 := by
  induction S with
  | nil => simp
  | cons a S ih =>
    have hnd := List.nodup_cons.mp hS
    have ih' := ih hnd.2 fun x y hx hy => huniq x y (by simp [hx]) (by simp [hy])
    simp only [List.countP_cons]
    cases hp : p a
    · simp; exact ih'
    · have hz : S.countP p = 0 := by
        apply List.countP_eq_zero.mpr
        intro b hb hpb
        have : a = b := huniq a b (by simp) (by simp [hb]) hp hpb
        exact hnd.1 (this ▸ hb)
      simp [hz]

end Counting

/-! ## Linear forms in the row challenge -/

section Linear

variable {F : Type}

/-- `sum_i r_i w_i`. -/
def dot [CommRingOps F] : List F → List F → F
  | a :: r, d :: w => add (mul a d) (dot r w)
  | _, _ => zero

theorem lin_unique [LawfulIntegralDomain F] {x y a b h h' : F} (hxy : x ≠ y)
    (e1 : add (mul h x) a = add (mul h y) b) (e2 : add (mul h' x) a = add (mul h' y) b) : h = h' := by
  have key : mul (sub h h') (sub x y)
      = sub (sub (add (mul h x) a) (add (mul h y) b)) (sub (add (mul h' x) a) (add (mul h' y) b)) := by
    field_alg
  rw [e1, e2, sub_self, sub_self, sub_self] at key
  rcases LawfulIntegralDomain.mul_eq_zero _ _ key with h0 | h0
  · exact eq_of_sub_eq_zero h0
  · exact absurd (eq_of_sub_eq_zero h0) hxy

variable [LawfulIntegralDomain F] [DecidableEq F]

/-- **One hyperplane.** Two different vectors of `n` values have the same combination under at
most `|S|^(n-1)` of the `|S|^n` coefficient vectors. -/
theorem dot_eq_count_le (S : List F) (hS : S.Nodup) :
    ∀ (a b : List F), a.length = b.length → a ≠ b →
      (tuples S a.length).countP (fun r => decide (dot r a = dot r b)) * S.length
        ≤ S.length ^ a.length
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | x :: a, y :: b, hl, hne => by
    have hl' : a.length = b.length := by simpa using hl
    rw [List.length_cons, countP_tuples_succ]
    by_cases hxy : x = y
    · subst hxy
      have hab : a ≠ b := fun h => hne (by rw [h])
      have ih := dot_eq_count_le S hS a b hl' hab
      have hstep : ∀ t ∈ tuples S a.length,
          S.countP (fun h => decide (dot (h :: t) (x :: a) = dot (h :: t) (x :: b)))
            = if decide (dot t a = dot t b) = true then S.length else 0 := by
        intro t _
        by_cases ht : dot t a = dot t b
        · have hd : decide (dot t a = dot t b) = true := decide_eq_true ht
          rw [hd]
          simp only [↓reduceIte]
          apply List.countP_eq_length.mpr
          intro h _
          exact decide_eq_true (by simp only [dot]; rw [ht])
        · have hd : decide (dot t a = dot t b) = false := decide_eq_false ht
          rw [hd]
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply List.countP_eq_zero.mpr
          intro h _ hd
          exact ht (add_left_cancel (of_decide_eq_true hd))
      rw [List.map_congr_left hstep, sum_map_ite, Nat.pow_succ]
      exact Nat.mul_le_mul_right S.length ih
    · have h1 : ∀ t ∈ tuples S a.length,
          S.countP (fun h => decide (dot (h :: t) (x :: a) = dot (h :: t) (y :: b))) ≤ 1 := by
        intro t _
        apply countP_le_one S hS
        intro h h' _ _ e1 e2
        exact lin_unique hxy (of_decide_eq_true e1) (of_decide_eq_true e2)
      have hsum := sum_map_le (tuples S a.length) _ (fun _ => 1) h1
      rw [sum_map_const, length_tuples, Nat.mul_one] at hsum
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul_right S.length hsum

/-- Lists of vectors that differ somewhere: under at most `|S|^(m-1)` coefficient vectors do all
their combinations agree. -/
theorem rows_eq_count_le (S : List F) (hS : S.Nodup) (m : Nat) :
    ∀ (vs cs : List (List F)), vs.length = cs.length → (∀ v ∈ vs, v.length = m) →
      (∀ c ∈ cs, c.length = m) → vs ≠ cs →
      (tuples S m).countP (fun r => decide (vs.map (dot r) = cs.map (dot r))) * S.length
        ≤ S.length ^ m
  | [], [], _, _, _, hne => absurd rfl hne
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | v :: vs, c :: cs, hl, hv, hc, hne => by
    by_cases hvc : v = c
    · subst hvc
      have hne' : vs ≠ cs := fun h => hne (by rw [h])
      have ih := rows_eq_count_le S hS m vs cs (by simpa using hl)
        (fun x hx => hv x (by simp [hx])) (fun x hx => hc x (by simp [hx])) hne'
      refine Nat.le_trans (Nat.mul_le_mul_right S.length (countP_mono _ _ _ ?_)) ih
      intro r _ h
      have h' := of_decide_eq_true h
      simp only [List.map_cons, List.cons.injEq] at h'
      exact decide_eq_true h'.2
    · have hvm : v.length = m := hv v (by simp)
      have hcm : c.length = m := hc c (by simp)
      have hd := dot_eq_count_le S hS v c (by rw [hvm, hcm]) hvc
      rw [hvm] at hd
      refine Nat.le_trans (Nat.mul_le_mul_right S.length (countP_mono _ _ _ ?_)) hd
      intro r _ h
      have h' := of_decide_eq_true h
      simp only [List.map_cons, List.cons.injEq] at h'
      exact decide_eq_true h'.1

end Linear

/-! ## The combined row -/

section Combined

variable {F : Type}

/-- `(1, x, x^2, ...)`, `k` entries: the weights of an evaluation at `x`. -/
def powers [CommRingOps F] (x : F) : Nat → List F
  | 0 => []
  | k + 1 => one :: (powers x k).map (mul x)

/-- `sum_i r_i U_i`, a row of `k` coefficients. -/
def comb [CommRingOps F] (k : Nat) : List F → List (List F) → List F
  | r :: rs, u :: us => List.zipWith add (u.map (mul r)) (comb k rs us)
  | _, _ => List.replicate k zero

variable [LawfulCommRing F]

theorem dot_map_mul_right (x : F) : ∀ (u w : List F), dot u (w.map (mul x)) = mul x (dot u w)
  | [], _ => by simp [dot, mul_zero]
  | _ :: _, [] => by simp [dot, mul_zero]
  | a :: u, d :: w => by
    simp only [List.map_cons, dot, dot_map_mul_right x u w]
    field_alg

theorem dot_map_mul_left (x : F) : ∀ (u w : List F), dot (u.map (mul x)) w = mul x (dot u w)
  | [], _ => by simp [dot, mul_zero]
  | _ :: _, [] => by simp [dot, mul_zero]
  | a :: u, d :: w => by
    simp only [List.map_cons, dot, dot_map_mul_left x u w]
    field_alg

/-- An evaluation is the combination by the powers of the point. -/
theorem dot_powers (x : F) : ∀ (u : List F), dot u (powers x u.length) = UniPoly.evalCoeffs u x
  | [] => rfl
  | a :: u => by
    simp only [List.length_cons, powers, dot, UniPoly.evalCoeffs, dot_map_mul_right, dot_powers x u]
    field_alg

theorem dot_replicate_zero (k : Nat) : ∀ (w : List F), dot (List.replicate k zero) w = zero := by
  induction k with
  | zero => intro w; simp [dot]
  | succ k ih =>
    intro w
    cases w with
    | nil => simp [dot, List.replicate_succ]
    | cons d w =>
      simp only [List.replicate_succ, dot, ih w]
      field_alg

theorem dot_zipWith_add : ∀ (a b w : List F), a.length = b.length →
    dot (List.zipWith add a b) w = add (dot a w) (dot b w)
  | [], [], _, _ => by simp [dot, add_zero]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: a, y :: b, [], _ => by simp [dot, add_zero]
  | x :: a, y :: b, d :: w, h => by
    simp only [List.zipWith_cons_cons, dot, dot_zipWith_add a b w (by simpa using h)]
    field_alg

theorem length_comb (k : Nat) : ∀ (r : List F) (U : List (List F)), (∀ u ∈ U, u.length = k) →
    (comb k r U).length = k
  | [], _, _ => by simp [comb]
  | _ :: _, [], _ => by simp [comb]
  | r :: rs, u :: us, h => by
    simp only [comb, List.length_zipWith, List.length_map,
      length_comb k rs us (fun x hx => h x (by simp [hx])), h u (by simp), Nat.min_self]

/-- **Linearity.** A linear form of the combined row is the combination of the rows' forms. -/
theorem dot_comb (k : Nat) (w : List F) : ∀ (r : List F) (U : List (List F)),
    r.length = U.length → (∀ u ∈ U, u.length = k) →
    dot (comb k r U) w = dot r (U.map fun u => dot u w)
  | [], [], _, _ => by simp [comb, dot, dot_replicate_zero]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | r :: rs, u :: us, hl, h => by
    have hlen : (u.map (mul r)).length = (comb k rs us).length := by
      rw [List.length_map, h u (by simp), length_comb k rs us (fun x hx => h x (by simp [hx]))]
    simp only [comb, List.map_cons, dot]
    rw [dot_zipWith_add _ _ w hlen, dot_map_mul_left,
      dot_comb k w rs us (by simpa using hl) (fun x hx => h x (by simp [hx]))]

/-- The combined row at a point is the combination of the rows' values there. -/
theorem eval_comb (k : Nat) (x : F) (r : List F) (U : List (List F))
    (hl : r.length = U.length) (h : ∀ u ∈ U, u.length = k) :
    UniPoly.evalCoeffs (comb k r U) x = dot r (U.map fun u => UniPoly.evalCoeffs u x) := by
  have h1 := dot_comb k (powers x k) r U hl h
  have hk := length_comb k r U h
  have h2 := dot_powers x (comb k r U)
  rw [hk] at h2
  rw [← h2, h1]
  congr 1
  apply List.map_congr_left
  intro u hu
  have := dot_powers x u
  rw [h u hu] at this
  exact this

end Combined

/-! ## Out-of-domain values pin one candidate -/

section Pinning

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- Two different coefficient lists of length `n` have the same value at no more than `n - 1`
of any distinct points. -/
theorem evalCoeffs_eq_count_le (S : List F) (hS : S.Nodup) (n : Nat) (a b : List F)
    (ha : a.length = n) (hb : b.length = n) (hne : a ≠ b) :
    S.countP (fun x => decide (UniPoly.evalCoeffs a x = UniPoly.evalCoeffs b x)) ≤ n - 1 := by
  have hn : 1 ≤ n := by
    cases a with
    | nil =>
      cases b with
      | nil => exact absurd rfl hne
      | cons y b => simp at hb; omega
    | cons x a => simp at ha; omega
  have hroots := SpanRlc.rlc_roots_le (n - 1) a b (by omega) (by omega) hne S hS
  rw [← List.countP_eq_length_filter] at hroots
  exact hroots

/-- The values of a candidate's rows at `α`. -/
def deepVec (U : List (List F)) (α : F) : List F := U.map fun u => UniPoly.evalCoeffs u α

/-- Two candidates have the same row values at `α`. -/
def collide (U V : List (List F)) (α : F) : Bool := decide (deepVec U α = deepVec V α)

theorem collide_comm (U V : List (List F)) (α : F) : collide U V α = collide V U α :=
  decide_eq_decide.mpr ⟨Eq.symm, Eq.symm⟩

/-- Two different candidates, rows of `k` coefficients, collide at no more than `k - 1` of any
distinct points: some row differs, and its two polynomials agree at fewer than `k` points. -/
theorem collide_count_le (k : Nat) (S : List F) (hS : S.Nodup) :
    ∀ (U V : List (List F)), (∀ u ∈ U, u.length = k) → (∀ v ∈ V, v.length = k) →
      U.length = V.length → U ≠ V → S.countP (collide U V) ≤ k - 1
  | [], [], _, _, _, hne => absurd rfl hne
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | u :: U, v :: V, hU, hV, hl, hne => by
    by_cases huv : u = v
    · subst huv
      have hne' : U ≠ V := fun h => hne (by rw [h])
      have ih := collide_count_le k S hS U V (fun x hx => hU x (by simp [hx]))
        (fun x hx => hV x (by simp [hx])) (by simpa using hl) hne'
      refine Nat.le_trans (countP_mono S _ _ ?_) ih
      intro α _ h
      have h' := of_decide_eq_true h
      simp only [deepVec, List.map_cons, List.cons.injEq] at h'
      exact decide_eq_true h'.2
    · have hroots := evalCoeffs_eq_count_le S hS k u v (hU u (by simp)) (hV v (by simp)) huv
      refine Nat.le_trans (countP_mono S _ _ ?_) hroots
      intro α _ h
      have h' := of_decide_eq_true h
      simp only [deepVec, List.map_cons, List.cons.injEq] at h'
      exact decide_eq_true h'.1

/-- Two different candidates collide at every one of `s` independent points for at most
`(k - 1)^s` of the `|S|^s` choices of the points. -/
theorem collide_all_count_le (k : Nat) (S : List F) (hS : S.Nodup) (U V : List (List F))
    (hU : ∀ u ∈ U, u.length = k) (hV : ∀ v ∈ V, v.length = k) (hl : U.length = V.length)
    (hne : U ≠ V) : ∀ s, (tuples S s).countP (fun αs => αs.all (collide U V)) ≤ (k - 1) ^ s
  | 0 => by simp [tuples]
  | s + 1 => by
    rw [countP_tuples_succ]
    have hstep : ∀ t ∈ tuples S s, S.countP (fun a => (a :: t).all (collide U V))
        ≤ if t.all (collide U V) = true then k - 1 else 0 := by
      intro t _
      cases ht : t.all (collide U V)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.le_zero_eq]
        apply List.countP_eq_zero.mpr
        intro a _ ha
        simp [List.all_cons, ht] at ha
      · simp only [↓reduceIte]
        refine Nat.le_trans (countP_mono S _ _ ?_) (collide_count_le k S hS U V hU hV hl hne)
        intro a _ ha
        simp only [List.all_cons, Bool.and_eq_true] at ha
        exact ha.1
    refine Nat.le_trans (sum_map_le _ _ _ hstep) ?_
    rw [sum_map_ite, Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (collide_all_count_le k S hS U V hU hV hl hne s)

/-- The points `αs` separate the candidates of `J`: two with the same row values at every point
are the same candidate. So whatever values a commitment carries, at most one candidate has them. -/
def Separates (J : List (List (List F))) (αs : List F) : Prop :=
  ∀ U ∈ J, ∀ V ∈ J, αs.all (collide U V) = true → U = V

/-- Some two different candidates have the same row values at every point. -/
def deepBad (J : List (List (List F))) (αs : List F) : Bool :=
  (pairs J).any fun p => decide (p.1 ≠ p.2) && αs.all (collide p.1 p.2)

theorem separates_of_not_deepBad (J : List (List (List F))) (αs : List F)
    (h : deepBad J αs = false) : Separates J αs := by
  intro U hU V hV hc
  apply Classical.byContradiction
  intro hne
  have hbad : deepBad J αs = true := by
    apply List.any_eq_true.mpr
    rcases mem_pairs_or J U V hU hV hne with hp | hp
    · exact ⟨(U, V), hp, by simp [hne, hc]⟩
    · refine ⟨(V, U), hp, ?_⟩
      have hc' : αs.all (collide V U) = true := by
        rw [← hc]
        apply List.all_congr rfl
        intro α
        exact collide_comm V U α
      have hne' : V ≠ U := fun e => hne e.symm
      simp [hne', hc']
  rw [h] at hbad
  exact Bool.noConfusion hbad

/-- **Pinning.** Among the `|S|^s` choices of `s` out-of-domain points, at most
`C(|J|, 2) (k - 1)^s` fail to separate a list `J` of candidates with rows of `k` coefficients. -/
theorem deepBad_count_le (m k : Nat) (S : List F) (hS : S.Nodup) (J : List (List (List F)))
    (hJ : ∀ U ∈ J, U.length = m ∧ ∀ u ∈ U, u.length = k) (s : Nat) :
    (tuples S s).countP (deepBad J) ≤ (pairs J).length * (k - 1) ^ s := by
  have h := countP_any_le (tuples S s) (pairs J)
    (fun p αs => decide (p.1 ≠ p.2) && αs.all (collide p.1 p.2)) ((k - 1) ^ s) 1 (by
      intro p hp
      rw [Nat.mul_one]
      have hm := mem_pairs J p hp
      by_cases hpe : p.1 = p.2
      · have hz : (tuples S s).countP
            (fun αs => decide (p.1 ≠ p.2) && αs.all (collide p.1 p.2)) = 0 := by
          apply List.countP_eq_zero.mpr
          intro αs _ hb
          simp [hpe] at hb
        rw [hz]
        exact Nat.zero_le _
      · refine Nat.le_trans (countP_mono _ _ _ ?_)
          (collide_all_count_le k S hS p.1 p.2 (hJ p.1 hm.1).2 (hJ p.2 hm.2).2
            (by rw [(hJ p.1 hm.1).1, (hJ p.2 hm.2).1]) hpe s)
        intro αs _ hb
        simp only [Bool.and_eq_true] at hb
        exact hb.2)
  rw [Nat.mul_one] at h
  exact h

end Pinning

/-! ## The row challenge and the combining challenge -/

section Challenges

variable {F C : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- Some candidate whose values are not the claimed ones has every claimed value once both are
combined by `r`. `val U` lists, claim after claim, the vector of the rows' values. -/
def rowBad (J : List C) (val : C → List (List F)) (cl : List (List F)) (r : List F) : Bool :=
  J.any fun U => decide (val U ≠ cl) && decide ((val U).map (dot r) = cl.map (dot r))

/-- Some candidate that misses a combined claim meets the claims' combination by powers of `γ`. -/
def gammaBad (J : List C) (val : C → List (List F)) (cl : List (List F)) (r : List F) (γ : F) :
    Bool :=
  J.any fun U => decide ((val U).map (dot r) ≠ cl.map (dot r)) &&
    decide (UniPoly.evalCoeffs ((val U).map (dot r)) γ = UniPoly.evalCoeffs (cl.map (dot r)) γ)

/-- **The row challenge.** With `n` claims on `m` rows, at most `|J| |S|^(m-1)` of the `|S|^m`
row challenges let a candidate with other values through. -/
theorem rowBad_count_le (S : List F) (hS : S.Nodup) (m n : Nat) (J : List C)
    (val : C → List (List F)) (cl : List (List F))
    (hval : ∀ U ∈ J, (val U).length = n ∧ ∀ v ∈ val U, v.length = m)
    (hcl : cl.length = n ∧ ∀ c ∈ cl, c.length = m) :
    (tuples S m).countP (rowBad J val cl) * S.length ≤ J.length * S.length ^ m := by
  apply countP_any_le (tuples S m) J
    (fun U r => decide (val U ≠ cl) && decide ((val U).map (dot r) = cl.map (dot r)))
  intro U hU
  by_cases he : val U = cl
  · have hz : (tuples S m).countP
        (fun r => decide (val U ≠ cl) && decide ((val U).map (dot r) = cl.map (dot r))) = 0 := by
      apply List.countP_eq_zero.mpr
      intro r _ hb
      simp [he] at hb
    rw [hz, Nat.zero_mul]
    exact Nat.zero_le _
  · refine Nat.le_trans (Nat.mul_le_mul_right S.length (countP_mono _ _ _ ?_))
      (rows_eq_count_le S hS m (val U) cl (by rw [(hval U hU).1, hcl.1]) (hval U hU).2 hcl.2 he)
    intro r _ hb
    simp only [Bool.and_eq_true] at hb
    exact hb.2

/-- **The combining challenge.** With `n` claims, at most `|J| (n - 1)` of any distinct
challenges let a candidate that misses a combined claim through. -/
theorem gammaBad_count_le (S : List F) (hS : S.Nodup) (n : Nat) (J : List C)
    (val : C → List (List F)) (cl : List (List F)) (r : List F)
    (hval : ∀ U ∈ J, (val U).length = n) (hcl : cl.length = n) :
    S.countP (gammaBad J val cl r) ≤ J.length * (n - 1) := by
  have h := countP_any_le S J
    (fun U γ => decide ((val U).map (dot r) ≠ cl.map (dot r)) &&
      decide (UniPoly.evalCoeffs ((val U).map (dot r)) γ = UniPoly.evalCoeffs (cl.map (dot r)) γ))
    (n - 1) 1 (by
      intro U hU
      rw [Nat.mul_one]
      by_cases he : (val U).map (dot r) = cl.map (dot r)
      · have hz : S.countP (fun γ => decide ((val U).map (dot r) ≠ cl.map (dot r)) &&
            decide (UniPoly.evalCoeffs ((val U).map (dot r)) γ
              = UniPoly.evalCoeffs (cl.map (dot r)) γ)) = 0 := by
          apply List.countP_eq_zero.mpr
          intro γ _ hb
          simp [he] at hb
        rw [hz]
        exact Nat.zero_le _
      · refine Nat.le_trans (countP_mono _ _ _ ?_)
          (evalCoeffs_eq_count_le S hS n _ _ (by rw [List.length_map, hval U hU])
            (by rw [List.length_map, hcl]) he)
        intro γ _ hb
        simp only [Bool.and_eq_true] at hb
        exact hb.2)
  rw [Nat.mul_one] at h
  exact h

/-- Outside the two events, a candidate that meets the combination of the combined claims has
exactly the claimed values. -/
theorem claimed_of_accept (J : List C) (val : C → List (List F)) (cl : List (List F))
    (r : List F) (γ : F) (hr : rowBad J val cl r = false) (hγ : gammaBad J val cl r γ = false)
    (U : C) (hU : U ∈ J)
    (hacc : UniPoly.evalCoeffs ((val U).map (dot r)) γ = UniPoly.evalCoeffs (cl.map (dot r)) γ) :
    val U = cl := by
  apply Classical.byContradiction
  intro hne
  by_cases hd : (val U).map (dot r) = cl.map (dot r)
  · have hb : rowBad J val cl r = true := List.any_eq_true.mpr ⟨U, hU, by simp [hne, hd]⟩
    rw [hr] at hb
    exact Bool.noConfusion hb
  · have hb : gammaBad J val cl r γ = true := List.any_eq_true.mpr ⟨U, hU, by simp [hd, hacc]⟩
    rw [hγ] at hb
    exact Bool.noConfusion hb

end Challenges

/-! ## Mutual agreement of the rows, and the candidates of the combined word -/

section Mutual

variable {F : Type} [LawfulField F] [DecidableEq F]

/-- The combined word `sum_i r_i f_i` at `x`. -/
def wcomb (r : List F) (fs : List (F → F)) (x : F) : F := dot r (fs.map fun f => f x)

omit [DecidableEq F] in
theorem wcomb_cons (h : F) (t : List F) (f : F → F) (fs : List (F → F)) (x : F) :
    wcomb (h :: t) (f :: fs) x = add (mul h (f x)) (wcomb t fs x) := rfl

/-- Every row agrees at `x` with the codeword of its candidate row. -/
def agreeAt : List (F → F) → List (List F) → F → Bool
  | f :: fs, u :: us, x => decide (f x = UniPoly.evalCoeffs u x) && agreeAt fs us x
  | [], [], _ => true
  | _, _, _ => false

theorem agreeAt_map : ∀ (fs : List (F → F)) (U : List (List F)) (x : F), agreeAt fs U x = true →
    (fs.map fun f => f x) = U.map fun u => UniPoly.evalCoeffs u x
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [agreeAt] at h
  | _ :: _, [], _, h => by simp [agreeAt] at h
  | f :: fs, u :: us, x, h => by
    simp only [agreeAt, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, h.1, agreeAt_map fs us x h.2]

/-- **Mutual agreement** of the rows `fs` under the coefficients `r`, at agreement `A` with
polynomials of `k` coefficients on the domain `L`: wherever the combined word agrees with a
codeword on at least `A` points, every row agrees with a codeword on all of those points. -/
def Mutual (L : List F) (A k : Nat) (fs : List (F → F)) (r : List F) : Prop :=
  ∀ u : List F, u.length = k →
    A ≤ L.countP (fun x => decide (wcomb r fs x = UniPoly.evalCoeffs u x)) →
    ∃ U : List (List F), (U.length = fs.length ∧ ∀ w ∈ U, w.length = k) ∧
      ∀ x ∈ L, wcomb r fs x = UniPoly.evalCoeffs u x → agreeAt fs U x = true

/-- Mutual agreement of two words on the line `z g1 + g0`. -/
def LineMutual (L : List F) (A k : Nat) (g0 g1 : F → F) (z : F) : Prop :=
  ∀ u : List F, u.length = k →
    A ≤ L.countP (fun x => decide (add (mul z (g1 x)) (g0 x) = UniPoly.evalCoeffs u x)) →
    ∃ u0 u1 : List F, u0.length = k ∧ u1.length = k ∧
      ∀ x ∈ L, add (mul z (g1 x)) (g0 x) = UniPoly.evalCoeffs u x →
        g0 x = UniPoly.evalCoeffs u0 x ∧ g1 x = UniPoly.evalCoeffs u1 x

theorem mutual_nil (L : List F) (A k : Nat) : Mutual L A k [] [] := by
  intro u _ _
  exact ⟨[], ⟨rfl, by intro w hw; simp at hw⟩, by intro x _ _; rfl⟩

omit [DecidableEq F] in
theorem scale_back (a b c : F) (h : mul a b = one) : mul b (add (mul a c) zero) = c := by
  have e : mul b (add (mul a c) zero) = mul (mul a b) c := by field_alg
  rw [e, h, one_mul]

/-- One row under a nonzero coefficient: the row is the word divided by the coefficient. -/
theorem mutual_single (L : List F) (A k : Nat) (f : F → F) (h : F) (hne : h ≠ zero) :
    Mutual L A k [f] [h] := by
  intro u hu _
  refine ⟨[u.map (mul (LawfulField.inv h))], ⟨rfl, ?_⟩, ?_⟩
  · intro w hw
    simp only [List.mem_singleton] at hw
    rw [hw, List.length_map, hu]
  · intro x _ hd
    have hd' : add (mul h (f x)) zero = UniPoly.evalCoeffs u x := hd
    simp only [agreeAt, Bool.and_true, decide_eq_true_eq]
    rw [UniPoly.evalCoeffs_scale, ← hd']
    exact (scale_back h (LawfulField.inv h) (f x) (LawfulField.mul_inv_cancel h hne)).symm

/-- One more row: mutual agreement on the line through the new row and the combination of the
others, and mutual agreement of the others. -/
theorem mutual_cons (L : List F) (A k : Nat) (f : F → F) (fs : List (F → F)) (h : F) (t : List F)
    (hline : LineMutual L A k (wcomb t fs) f h) (htail : Mutual L A k fs t) :
    Mutual L A k (f :: fs) (h :: t) := by
  intro u hu hA
  have hA' : A ≤ L.countP
      (fun x => decide (add (mul h (f x)) (wcomb t fs x) = UniPoly.evalCoeffs u x)) := hA
  obtain ⟨u0, u1, hu0, hu1, hboth⟩ := hline u hu hA'
  have hA0 : A ≤ L.countP (fun x => decide (wcomb t fs x = UniPoly.evalCoeffs u0 x)) := by
    refine Nat.le_trans hA' (countP_mono L _ _ ?_)
    intro x hx hd
    exact decide_eq_true (hboth x hx (of_decide_eq_true hd)).1
  obtain ⟨U', ⟨hlen, hshape⟩, hag⟩ := htail u0 hu0 hA0
  refine ⟨u1 :: U', ⟨by simp [hlen], ?_⟩, ?_⟩
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact hu1
    · exact hshape w hw'
  · intro x hx hd
    have hb := hboth x hx hd
    simp only [agreeAt, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hb.2, hag x hx hb.1⟩

theorem arith_step (P s e n c : Nat) (h : c ≤ n * e * P + P) :
    P * s * e + c * s ≤ (n + 1) * e * (P * s) + P * s := by
  have h2 := Nat.mul_le_mul_right s h
  have e1 : (n * e * P + P) * s = n * e * (P * s) + P * s := by rw [Nat.add_mul, Nat.mul_assoc]
  have e2 : (n + 1) * e * (P * s) = n * e * (P * s) + e * (P * s) := by
    rw [Nat.add_mul n 1 e, Nat.one_mul, Nat.add_mul]
  have e3 : P * s * e = e * (P * s) := Nat.mul_comm _ _
  rw [e1] at h2
  rw [e2, e3]
  omega

open Classical in
/-- **From lines to rows.** If on every line at most `e` of the coefficients in `S` are without
mutual agreement, then of the `|S|^m` coefficient vectors for `m` rows at most
`(m - 1) e |S|^(m-1) + |S|^(m-1)` are: one line for each row but the last, and the last row's
coefficient zero. -/
theorem notMutual_count_le (L : List F) (A k e : Nat) (S : List F) (hS : S.Nodup)
    (hline : ∀ g0 g1 : F → F, S.countP (fun z => decide (¬ LineMutual L A k g0 g1 z)) ≤ e) :
    ∀ (fs : List (F → F)) (f : F → F),
      (tuples S (fs.length + 1)).countP (fun r => decide (¬ Mutual L A k (f :: fs) r))
        ≤ fs.length * e * S.length ^ fs.length + S.length ^ fs.length
  | [], f => by
    rw [List.length_nil, countP_tuples_succ]
    simp only [tuples, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      Nat.zero_mul, Nat.pow_zero, Nat.zero_add]
    refine Nat.le_trans (countP_mono S _ (fun a => decide (a = zero)) ?_)
      (countP_le_one S hS _ ?_)
    · intro a _ hd
      apply decide_eq_true
      apply Classical.byContradiction
      intro hne
      exact (of_decide_eq_true hd) (mutual_single L A k f a hne)
    · intro a b _ _ ha hb
      rw [of_decide_eq_true ha, of_decide_eq_true hb]
  | f' :: fs, f => by
    have ih := notMutual_count_le L A k e S hS hline fs f'
    rw [List.length_cons, countP_tuples_succ]
    have hstep : ∀ t ∈ tuples S (fs.length + 1),
        S.countP (fun a => decide (¬ Mutual L A k (f :: f' :: fs) (a :: t)))
          ≤ e + (if decide (¬ Mutual L A k (f' :: fs) t) = true then S.length else 0) := by
      intro t _
      by_cases hm : Mutual L A k (f' :: fs) t
      · have hd : decide (¬ Mutual L A k (f' :: fs) t) = false := decide_eq_false (not_not_intro hm)
        rw [hd]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        refine Nat.le_trans (countP_mono S _ _ ?_) (hline (wcomb t (f' :: fs)) f)
        intro a _ hd'
        apply decide_eq_true
        intro hl
        exact (of_decide_eq_true hd') (mutual_cons L A k f (f' :: fs) a t hl hm)
      · have hd : decide (¬ Mutual L A k (f' :: fs) t) = true := decide_eq_true hm
        rw [hd]
        simp only [↓reduceIte]
        exact Nat.le_trans List.countP_le_length (Nat.le_add_left _ _)
    refine Nat.le_trans (sum_map_le _ _ _ hstep) ?_
    rw [sum_map_add, sum_map_const, sum_map_ite, length_tuples, Nat.pow_succ]
    exact arith_step _ _ _ _ _ ih

/-- **The candidates of the combined word.** Under mutual agreement, with the agreement `A` at
least the dimension `k`, a polynomial that agrees with the combined word on `A` points is the
combination `sum_i r_i U_i` of a candidate `U` whose rows agree with the committed rows on `A`
common points. -/
theorem folded_candidate (L : List F) (hL : L.Nodup) (A k : Nat) (hk : 1 ≤ k) (hA : k ≤ A)
    (fs : List (F → F)) (r : List F) (hr : r.length = fs.length) (hmut : Mutual L A k fs r)
    (u : List F) (hu : u.length = k)
    (hclose : A ≤ L.countP (fun x => decide (wcomb r fs x = UniPoly.evalCoeffs u x))) :
    ∃ U : List (List F), (U.length = fs.length ∧ ∀ w ∈ U, w.length = k) ∧
      A ≤ L.countP (agreeAt fs U) ∧ u = comb k r U := by
  obtain ⟨U, hshape, hag⟩ := hmut u hu hclose
  refine ⟨U, hshape, ?_, ?_⟩
  · exact Nat.le_trans hclose (countP_mono L _ _ fun x hx hd => hag x hx (of_decide_eq_true hd))
  · have hcount : A ≤ L.countP
        (fun x => decide (SpanRlc.rlc u x = SpanRlc.rlc (comb k r U) x)) := by
      refine Nat.le_trans hclose (countP_mono L _ _ ?_)
      intro x hx hd
      have hw := of_decide_eq_true hd
      have hrows := agreeAt_map fs U x (hag x hx hw)
      apply decide_eq_true
      show UniPoly.evalCoeffs u x = UniPoly.evalCoeffs (comb k r U) x
      rw [eval_comb k x r U (by rw [hr, hshape.1]) hshape.2, ← hrows, ← hw]
      rfl
    rw [List.countP_eq_length_filter] at hcount
    exact SpanRlc.eq_of_rlc_roots (k - 1) u (comb k r U) (by omega)
      (by rw [length_comb k r U hshape.2]; omega) L hL (by omega)

omit [DecidableEq F] in
/-- The codeword of the combined row is the combined word of the rows' codewords: an honest
prover's combined word is a codeword with nothing encoded anew. -/
theorem honest_combined_word (k : Nat) (r : List F) (U : List (List F))
    (hl : r.length = U.length) (hU : ∀ u ∈ U, u.length = k) (x : F) :
    wcomb r (U.map fun u => fun y => UniPoly.evalCoeffs u y) x
      = UniPoly.evalCoeffs (comb k r U) x := by
  rw [eval_comb k x r U hl hU]
  simp [wcomb, List.map_map, Function.comp_def]

end Mutual

/-! ## The reduction -/

section Reduction

variable {F : Type} [LawfulField F] [DecidableEq F]

/-- The values a candidate gives a list of linear claims: for every weight vector, the vector of
its rows' forms. -/
def matVal (ws : List (List F)) (U : List (List F)) : List (List F) :=
  ws.map fun w => U.map fun u => dot u w

omit [DecidableEq F] in
theorem matVal_powers (k : Nat) (αs : List F) (U : List (List F)) (hU : ∀ u ∈ U, u.length = k) :
    matVal (αs.map fun α => powers α k) U = αs.map fun α => deepVec U α := by
  simp only [matVal, List.map_map, deepVec]
  apply List.map_congr_left
  intro α _
  apply List.map_congr_left
  intro u hu
  have h := dot_powers α u
  rw [hU u hu] at h
  exact h

/-- **Soundness of the lifted opening.**

`fs` are the committed rows as words on the domain `L`, and `J` holds every candidate: every
matrix of rows of `k` coefficients whose codewords agree with `fs` on `A` common points. The
claims are linear, with weight vectors `qs` (the evaluation claims on a row) followed by the
powers of the out-of-domain points `αs`; `cl` lists the claimed vectors of row values, for `qs`
and then for `αs` (the commitment's values). After the row challenge `r` and the combining
challenge `γ`, WHIR on the combined word yields a polynomial `u` of `k` coefficients that agrees
with the combined word on `A` points and meets the claims combined by `r` and by powers of `γ`.

Then, when `r` has mutual agreement and neither challenge is in its excluded set, `u` is the
combination of a candidate of `J`, and that candidate has every claimed row value. -/
theorem lift_sound (L : List F) (hL : L.Nodup) (A k : Nat) (hk : 1 ≤ k) (hA : k ≤ A)
    (fs : List (F → F)) (J : List (List (List F)))
    (hJ : ∀ U : List (List F), (U.length = fs.length ∧ ∀ w ∈ U, w.length = k) →
      A ≤ L.countP (agreeAt fs U) → U ∈ J)
    (qs : List (List F)) (αs : List F) (cl : List (List F))
    (r : List F) (hr : r.length = fs.length) (γ : F)
    (hmut : Mutual L A k fs r)
    (hrow : rowBad J (matVal (qs ++ αs.map fun α => powers α k)) cl r = false)
    (hγ : gammaBad J (matVal (qs ++ αs.map fun α => powers α k)) cl r γ = false)
    (u : List F) (hu : u.length = k)
    (hclose : A ≤ L.countP (fun x => decide (wcomb r fs x = UniPoly.evalCoeffs u x)))
    (hacc : UniPoly.evalCoeffs ((qs ++ αs.map fun α => powers α k).map fun w => dot u w) γ
      = UniPoly.evalCoeffs (cl.map (dot r)) γ) :
    ∃ U ∈ J, u = comb k r U ∧ matVal (qs ++ αs.map fun α => powers α k) U = cl := by
  obtain ⟨U, hshape, hjoint, hcomb⟩ := folded_candidate L hL A k hk hA fs r hr hmut u hu hclose
  have hUJ := hJ U hshape hjoint
  refine ⟨U, hUJ, hcomb, ?_⟩
  apply claimed_of_accept J _ cl r γ hrow hγ U hUJ
  rw [← hacc, hcomb]
  simp only [matVal, List.map_map]
  congr 1
  apply List.map_congr_left
  intro w _
  exact (dot_comb k w r U (by rw [hr, hshape.1]) hshape.2).symm

/-- **The lifted opening proves the evaluation, of the one pinned candidate.**

As `lift_sound`, with the claimed values split into the row values `vs` the prover sent for the
claims and the values `cs` the commitment carries for its out-of-domain points, and with points
that separate the candidates. The candidate `U` then has the commitment's out-of-domain values,
it is the only candidate with them, and for every claim its rows' values are the ones sent: so a
check `dot q1 v = y` of sent values by the verifier is the statement `q1ᵀ U q2 = y` about `U`. -/
theorem lift_sound_pinned (L : List F) (hL : L.Nodup) (A k : Nat) (hk : 1 ≤ k) (hA : k ≤ A)
    (fs : List (F → F)) (J : List (List (List F)))
    (hJ : ∀ U : List (List F), (U.length = fs.length ∧ ∀ w ∈ U, w.length = k) →
      A ≤ L.countP (agreeAt fs U) → U ∈ J)
    (hJk : ∀ U ∈ J, ∀ w ∈ U, w.length = k)
    (qs : List (List F)) (αs : List F) (vs cs : List (List F)) (hvs : vs.length = qs.length)
    (hsep : Separates J αs)
    (r : List F) (hr : r.length = fs.length) (γ : F)
    (hmut : Mutual L A k fs r)
    (hrow : rowBad J (matVal (qs ++ αs.map fun α => powers α k)) (vs ++ cs) r = false)
    (hγ : gammaBad J (matVal (qs ++ αs.map fun α => powers α k)) (vs ++ cs) r γ = false)
    (u : List F) (hu : u.length = k)
    (hclose : A ≤ L.countP (fun x => decide (wcomb r fs x = UniPoly.evalCoeffs u x)))
    (hacc : UniPoly.evalCoeffs ((qs ++ αs.map fun α => powers α k).map fun w => dot u w) γ
      = UniPoly.evalCoeffs ((vs ++ cs).map (dot r)) γ) :
    ∃ U ∈ J, u = comb k r U ∧ matVal qs U = vs ∧ (αs.map fun α => deepVec U α) = cs ∧
      ∀ V ∈ J, (αs.map fun α => deepVec V α) = cs → V = U := by
  obtain ⟨U, hUJ, hcomb, hval⟩ :=
    lift_sound L hL A k hk hA fs J hJ qs αs (vs ++ cs) r hr γ hmut hrow hγ u hu hclose hacc
  have hsplit : matVal qs U ++ matVal (αs.map fun α => powers α k) U = vs ++ cs := by
    rw [← hval]
    simp [matVal]
  have hparts := List.append_inj hsplit (by simp [matVal, hvs])
  have hdeep : (αs.map fun α => deepVec U α) = cs := by
    rw [← matVal_powers k αs U (hJk U hUJ)]
    exact hparts.2
  refine ⟨U, hUJ, hcomb, hparts.1, hdeep, ?_⟩
  intro V hV hVc
  apply hsep V hV U hUJ
  apply List.all_eq_true.mpr
  intro α hα
  have hm := List.map_inj_left.mp (hVc.trans hdeep.symm) α hα
  exact decide_eq_true hm

end Reduction

#assert_std_axioms countP_tuples_succ length_tuples countP_any_le countP_le_one dot_eq_count_le
  rows_eq_count_le dot_powers dot_comb eval_comb two_mul_length_pairs collide_count_le
  collide_all_count_le separates_of_not_deepBad deepBad_count_le rowBad_count_le
  gammaBad_count_le claimed_of_accept mutual_single mutual_cons notMutual_count_le
  folded_candidate honest_combined_word lift_sound lift_sound_pinned

end Dsig.Crypto.LiftWhir
