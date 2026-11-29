import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.Basic
import Dsig.Tooth

/-!
# Reed-Solomon codes: unique decoding and mutual correlated agreement

`IsCodeword dom k c`: `c` is the evaluation on the `n` distinct points `dom` of a polynomial of
degree less than `k`, a codeword of `RS[F, dom, k]` (dimension `k`, rate `k / n`).

Proved here:

* `eq_of_card_agree`: two codewords that agree on `k` points are equal;
* `eq_of_close` (unique decoding): if `2 e + k ≤ n`, two codewords that each agree with a word on
  at least `n - e` points are equal;
* `badChallenges_card_le` (mutual correlated agreement on lines, the argument of WHIR Lemma 4.10):
  under `BCIKS20_Thm4_1`, if `2 e + k ≤ n` at most `n` challenges `α` are *bad* for a pair
  `u₀, u₁`, where bad means that some set of at least `n - e` points carries a codeword agreeing
  with `u₀ + α u₁` but not both `u₀` and `u₁` agree with codewords there.

Assumed: `BCIKS20_Thm4_1`, the correlated agreement theorem of Ben-Sasson, Carmon, Ishai,
Kopparty and Saraf in the unique-decoding range.
-/

open Polynomial Finset

namespace DsigReal.ReedSolomon

section

variable {F : Type*} [Field F] {n : ℕ}

/-- `c ∈ RS[F, dom, k]`. -/
def IsCodeword (dom : Fin n ↪ F) (k : ℕ) (c : Fin n → F) : Prop :=
  ∃ p : F[X], p.degree < k ∧ ∀ i, c i = p.eval (dom i)

theorem IsCodeword.add {dom : Fin n ↪ F} {k : ℕ} {c c' : Fin n → F} (h : IsCodeword dom k c)
    (h' : IsCodeword dom k c') : IsCodeword dom k (c + c') := by
  obtain ⟨p, hp, hc⟩ := h
  obtain ⟨p', hp', hc'⟩ := h'
  exact ⟨p + p', lt_of_le_of_lt (degree_add_le _ _) (max_lt hp hp'), fun i => by simp [hc, hc']⟩

theorem IsCodeword.smul {dom : Fin n ↪ F} {k : ℕ} {c : Fin n → F} (a : F) (h : IsCodeword dom k c) :
    IsCodeword dom k (a • c) := by
  obtain ⟨p, hp, hc⟩ := h
  exact ⟨a • p, lt_of_le_of_lt (degree_smul_le a p) hp, fun i => by simp [hc, eval_smul, smul_eq_mul]⟩

variable [DecidableEq F]

/-- The points where two words agree. -/
def agreeSet (u v : Fin n → F) : Finset (Fin n) := univ.filter fun i => u i = v i

/-- Two codewords that agree on at least `k` points are equal. -/
theorem eq_of_card_agree {dom : Fin n ↪ F} {k : ℕ} {c c' : Fin n → F} (h : IsCodeword dom k c)
    (h' : IsCodeword dom k c') (hk : k ≤ #(agreeSet c c')) : c = c' := by
  obtain ⟨p, hp, hc⟩ := h
  obtain ⟨p', hp', hc'⟩ := h'
  have hd : (p - p').degree < k := lt_of_le_of_lt (degree_sub_le _ _) (max_lt hp hp')
  have h0 : p - p' = 0 := by
    by_contra hne
    have hnat : (p - p').natDegree < k := by
      rw [degree_eq_natDegree hne] at hd; exact_mod_cast hd
    refine hne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((agreeSet c c').map dom) ?_ ?_)
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      have := (Finset.mem_filter.mp hi).2
      rw [hc, hc'] at this
      simp [this]
    · rw [Finset.card_map]; omega
  funext i
  rw [hc, hc', sub_eq_zero.mp h0]

theorem card_inter_ge (A B : Finset (Fin n)) : #A + #B ≤ n + #(A ∩ B) := by
  have h := card_union_add_card_inter A B
  have hu : #(A ∪ B) ≤ n := by simpa using card_le_univ (A ∪ B)
  omega

/-- **Unique decoding.** If `2 e + k ≤ n`, at most one codeword agrees with a word on at least
`n - e` points. -/
theorem eq_of_close {dom : Fin n ↪ F} {k e : ℕ} (hek : 2 * e + k ≤ n) {w c c' : Fin n → F}
    (h : IsCodeword dom k c) (h' : IsCodeword dom k c') (hc : n - e ≤ #(agreeSet w c))
    (hc' : n - e ≤ #(agreeSet w c')) : c = c' := by
  refine eq_of_card_agree h h' ?_
  have hsub : agreeSet w c ∩ agreeSet w c' ⊆ agreeSet c c' := by
    intro i hi
    simp only [agreeSet, mem_inter, mem_filter, mem_univ, true_and] at hi ⊢
    rw [← hi.1, hi.2]
  have := card_inter_ge (agreeSet w c) (agreeSet w c')
  have := card_le_card hsub
  omega

end

/-- One error past the unique-decoding radius, `2 e + k = n + 1`: over `ZMod 3` on the points
`0, 1`, the constant codewords `0` and `1` of `RS[ZMod 3, {0, 1}, 1]` each agree with the word
`(0, 1)` on `n - e = 1` point. -/
#tooth eq_of_close_fails_one_past :
    ∃ (dom : Fin 2 ↪ ZMod 3) (w c c' : Fin 2 → ZMod 3), 2 * 1 + 1 = 2 + 1 ∧ IsCodeword dom 1 c ∧
      IsCodeword dom 1 c' ∧ 2 - 1 ≤ #(agreeSet w c) ∧ 2 - 1 ≤ #(agreeSet w c') ∧ c ≠ c' := by
  refine ⟨⟨fun i => (i : ZMod 3), by decide⟩, ![0, 1], fun _ => 0, fun _ => 1, rfl,
    ⟨0, by simp, fun i => by simp⟩, ⟨1, by simp, fun i => by simp⟩, by decide, by decide, ?_⟩
  intro h
  have := congrFun h 0
  exact absurd this (by decide)

/-! ## Correlated agreement -/

open Classical in
/-- **Named hypothesis (not proved here).** Ben-Sasson, Carmon, Ishai, Kopparty, Saraf,
"Proximity Gaps for Reed-Solomon Codes" (ePrint 2020/654), Theorem 4.1, correlated agreement
over lines in the unique-decoding range. Their code `RS[F_q, D, k]` has polynomials of degree at
most `k` and rate `ρ = (k + 1) / n`; here `k` is the dimension, so their `δ ≤ (1 - ρ)/2` with
`e = ⌊δ n⌋` is `2 e + k ≤ n`. Statement: if more than `n` challenges `z` put `u₀ + z u₁` within
`e` errors of the code, there are codewords `v₀, v₁` with `(u₀, u₁) = (v₀, v₁)` outside at most
`e` points. Their proof runs the Berlekamp-Welch decoder over `F_q(Z)` and divides with the
Polishchuk-Spielman lemma (their Lemma 4.3, in the form corrected in Appendix D). -/
def BCIKS20_Thm4_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (dom : Fin n ↪ F) (k e : ℕ), 2 * e + k ≤ n →
    ∀ u₀ u₁ : Fin n → F,
      n < #(univ.filter fun z : F => ∃ c, IsCodeword dom k c ∧ n - e ≤ #(agreeSet (u₀ + z • u₁) c)) →
      ∃ v₀ v₁, IsCodeword dom k v₀ ∧ IsCodeword dom k v₁ ∧
        n - e ≤ #(univ.filter fun i => u₀ i = v₀ i ∧ u₁ i = v₁ i)

open Classical in
/-- Challenges `α` that break mutual correlated agreement for `u₀, u₁` at agreement size `a`:
some set `S` of at least `a` points carries a codeword agreeing with `u₀ + α u₁`, and not both
`u₀` and `u₁` agree with codewords on `S` (WHIR, Definition 4.9, for the generator `(1, α)`). -/
noncomputable def badChallenges {F : Type} [Field F] [Fintype F] {n : ℕ} (dom : Fin n ↪ F)
    (k a : ℕ) (u₀ u₁ : Fin n → F) : Finset F :=
  univ.filter fun α => ∃ S : Finset (Fin n), a ≤ #S ∧
    (∃ c, IsCodeword dom k c ∧ ∀ i ∈ S, c i = u₀ i + α * u₁ i) ∧
    ¬ ((∃ c, IsCodeword dom k c ∧ ∀ i ∈ S, c i = u₀ i) ∧ (∃ c, IsCodeword dom k c ∧ ∀ i ∈ S, c i = u₁ i))

/-- **Mutual correlated agreement on lines.** Under `BCIKS20_Thm4_1`, if `2 e + k ≤ n` at most
`n` challenges are bad at any agreement size `a ≥ n - e`. Either at most `n` challenges are close at all, or the theorem gives
codewords `v₀, v₁` agreeing with `u₀, u₁` off a set `D` of at most `e` points; a bad challenge
then forces `u₀ + α u₁ = v₀ + α v₁` at some point of `D`, and each point of `D` admits at most
one such `α`. -/
theorem badChallenges_card_le (hBC : BCIKS20_Thm4_1) {F : Type} [Field F] [Fintype F] {n : ℕ}
    (dom : Fin n ↪ F) {k e a : ℕ} (hek : 2 * e + k ≤ n) (ha : n - e ≤ a) (u₀ u₁ : Fin n → F) :
    #(badChallenges dom k a u₀ u₁) ≤ n := by
  classical
  set close := univ.filter fun z : F => ∃ c, IsCodeword dom k c ∧ n - e ≤ #(agreeSet (u₀ + z • u₁) c)
  have hbad_close : badChallenges dom k a u₀ u₁ ⊆ close := by
    intro α hα
    simp only [badChallenges, mem_filter, mem_univ, true_and] at hα
    obtain ⟨S, hS, ⟨c, hc, hcS⟩, _⟩ := hα
    simp only [close, mem_filter, mem_univ, true_and]
    refine ⟨c, hc, le_trans (le_trans ha hS) (card_le_card fun i hi => ?_)⟩
    simp only [agreeSet, mem_filter, mem_univ, true_and, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (hcS i hi).symm
  by_cases hn : #close ≤ n
  · exact le_trans (card_le_card hbad_close) hn
  have hlt : n < #close := by omega
  obtain ⟨v₀, v₁, hv₀, hv₁, hT⟩ := hBC F n dom k e hek u₀ u₁ (by convert hlt)
  set T := univ.filter fun i => u₀ i = v₀ i ∧ u₁ i = v₁ i
  -- every bad challenge meets the disagreement set `Tᶜ` at a point where the line through
  -- `(u₀, u₁)` crosses the line through `(v₀, v₁)`
  have hwit : ∀ α ∈ badChallenges dom k a u₀ u₁, ∃ i ∈ Tᶜ, u₀ i + α * u₁ i = v₀ i + α * v₁ i := by
    intro α hα
    simp only [badChallenges, mem_filter, mem_univ, true_and] at hα
    obtain ⟨S, hS, ⟨c, hc, hcS⟩, hnot⟩ := hα
    have hline : IsCodeword dom k (v₀ + α • v₁) := hv₀.add (hv₁.smul α)
    have hST : k ≤ #(agreeSet c (v₀ + α • v₁)) := by
      have hsub : S ∩ T ⊆ agreeSet c (v₀ + α • v₁) := by
        intro i hi
        simp only [mem_inter, T, mem_filter, mem_univ, true_and] at hi
        simp only [agreeSet, mem_filter, mem_univ, true_and, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hcS i hi.1, hi.2.1, hi.2.2]
      have := card_inter_ge S T
      have := card_le_card hsub
      omega
    have hceq := eq_of_card_agree hc hline hST
    by_contra hall
    push Not at hall
    apply hnot
    have hSsub : ∀ i ∈ S, i ∈ T := by
      intro i hi
      by_contra hiT
      exact hall i (mem_compl.mpr hiT) (by
        have := hcS i hi
        rw [hceq] at this
        simpa [smul_eq_mul] using this.symm)
    refine ⟨⟨v₀, hv₀, fun i hi => ?_⟩, ⟨v₁, hv₁, fun i hi => ?_⟩⟩
    · have := hSsub i hi; simp only [T, mem_filter, mem_univ, true_and] at this; exact this.1.symm
    · have := hSsub i hi; simp only [T, mem_filter, mem_univ, true_and] at this; exact this.2.symm
  rcases (badChallenges dom k a u₀ u₁).eq_empty_or_nonempty with hempty | ⟨α₀, hα₀⟩
  · rw [hempty]; simp
  have : Nonempty (Fin n) := by
    obtain ⟨i, _, _⟩ := hwit α₀ hα₀
    exact ⟨i⟩
  choose! f hfmem hfeq using hwit
  have hinj : Set.InjOn f (badChallenges dom k a u₀ u₁ : Set F) := by
    intro α hα β hβ hfab
    have h1 := hfeq α hα
    have h2 := hfeq β hβ
    rw [hfab] at h1
    have hiT := hfmem β hβ
    simp only [T, mem_compl, mem_filter, mem_univ, true_and, not_and_or] at hiT
    by_contra hne
    have hd : (α - β) * (u₁ (f β) - v₁ (f β)) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp hd with h | h
    · exact hne (sub_eq_zero.mp h)
    · have e1 : u₁ (f β) = v₁ (f β) := sub_eq_zero.mp h
      have e0 : u₀ (f β) = v₀ (f β) := by rw [e1] at h2; exact add_right_cancel h2
      rcases hiT with h | h <;> contradiction
  have hcard := card_le_card_of_injOn f (fun α hα => hfmem α hα) hinj
  have hTc : #Tᶜ ≤ e := by
    rw [card_compl, Fintype.card_fin]; omega
  omega

end DsigReal.ReedSolomon
