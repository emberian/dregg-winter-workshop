import Dsig.Verifier.BinPcsCCols

/-! # The compiled sort of the drawn fiber indices is `dedupSorted ∘ mergeSort`

`BinPcsC.sortGo` (exported as `bp_sort_queries`) pushes the distinct words among `Q` words of the
word list, increasing, by taking each time the least word at or above a bound (`minGe`).
`BinPcsVerify.queryPhase` sorts the drawn stage-`0` fiber indices with
`dedupSorted (qIdx.mergeSort (· ≤ ·))` (`v.sort_unstable(); v.dedup()`).

* `minGe_model`: at the model instance `minGe` is the left fold of `minStep` over the words;
  `minFold_spec`: that fold is the least word at or above the bound (or the start value when no
  word is at or above it).
* `sortGo_filter`: from any bound `lb`, `sortGo` pushes the members of
  `dedupSorted (mergeSort …)` that are at least `lb`.
* **`sortGo_model`**: from the bound `0`, with as many steps as words, `sortGo` pushes exactly
  `dedupSorted ((qs.map UInt64.toNat).mergeSort (· ≤ ·))`, for any words below `2^63` (the drawn
  indices are below `2^queryBits ≤ 2^63`).

The list facts used (`eq_of_lt_mem_iff`: two strictly increasing lists with the same members are
equal; `mem_dedupSorted`, `pairwise_dedupSorted`, `length_dedupSorted_le`) are proved here. -/

namespace Dsig.Verifier.BinPcsCQuerySort

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCLoops
open Dsig.Verifier.BinPcsCCols (toNat_small ofNat_add)
open Dsig.Spine.BinPcsVerify
open Dsig.Emit.Duplex (Permutation)

/-! ## Strictly increasing lists and `dedupSorted` -/

/-- Two strictly increasing lists with the same members are equal. -/
theorem eq_of_lt_mem_iff : ∀ {l₁ l₂ : List Nat}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).2 (by simp)) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).1 (by simp)) (by simp)
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      rcases List.mem_cons.1 ((h a).1 (by simp)) with e | ha
      · exact e
      rcases List.mem_cons.1 ((h b).2 (by simp)) with e | hb
      · exact e.symm
      have := h₂.1 a ha; have := h₁.1 b hb; omega
    subst hab
    rw [eq_of_lt_mem_iff h₁.2 h₂.2 (fun x => ?_)]
    constructor
    · intro hx
      have hne : x ≠ a := by have := h₁.1 x hx; omega
      rcases List.mem_cons.1 ((h x).1 (List.mem_cons_of_mem _ hx)) with e | e
      · exact absurd e hne
      · exact e
    · intro hx
      have hne : x ≠ a := by have := h₂.1 x hx; omega
      rcases List.mem_cons.1 ((h x).2 (List.mem_cons_of_mem _ hx)) with e | e
      · exact absurd e hne
      · exact e

theorem ds_cons_cons (a b : Nat) (t : List Nat) :
    dedupSorted (a :: b :: t) = if a == b then dedupSorted (b :: t) else a :: dedupSorted (b :: t) := by
  rw [dedupSorted]

theorem ds_nil : dedupSorted [] = [] := by
  rw [dedupSorted]; intro _ _ _ h; simp at h

theorem ds_single (a : Nat) : dedupSorted [a] = [a] := by
  rw [dedupSorted]; intro _ _ _ h; simp at h

theorem mem_dedupSorted : ∀ (l : List Nat) (x : Nat), x ∈ dedupSorted l ↔ x ∈ l
  | [], _ => by rw [ds_nil]
  | [a], _ => by rw [ds_single]
  | a :: b :: t, x => by
    have ih := mem_dedupSorted (b :: t) x
    rw [ds_cons_cons]
    split
    · next h =>
      have e : a = b := beq_iff_eq.1 h
      subst e
      rw [ih]; simp
    · rw [List.mem_cons, ih]; simp

theorem length_dedupSorted_le : ∀ l : List Nat, (dedupSorted l).length ≤ l.length
  | [] => by rw [ds_nil]; exact Nat.le_refl _
  | [a] => by rw [ds_single]; exact Nat.le_refl _
  | a :: b :: t => by
    have ih := length_dedupSorted_le (b :: t)
    rw [ds_cons_cons]
    split
    · simp only [List.length_cons] at ih ⊢; omega
    · simp only [List.length_cons] at ih ⊢; omega

/-- `dedupSorted` of a sorted list is strictly increasing. -/
theorem pairwise_dedupSorted : ∀ l : List Nat, l.Pairwise (· ≤ ·) → (dedupSorted l).Pairwise (· < ·)
  | [], _ => by rw [ds_nil]; exact List.Pairwise.nil
  | [a], _ => by rw [ds_single]; exact List.pairwise_singleton _ a
  | a :: b :: t, h => by
    have h' := List.pairwise_cons.1 h
    have ih := pairwise_dedupSorted (b :: t) h'.2
    rw [ds_cons_cons]
    split
    · exact ih
    · next hne =>
      have hne : a ≠ b := fun e => hne (by rw [e]; exact beq_self_eq_true b)
      have hab := h'.1 b (by simp)
      rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, ih⟩
      rw [mem_dedupSorted] at hx
      rcases List.mem_cons.1 hx with e | hx
      · omega
      · have := (List.pairwise_cons.1 h'.2).1 x hx; omega

/-- The model's sorted queries without repeats, strictly increasing. -/
theorem pairwise_sorted (qs : List Nat) : (dedupSorted (qs.mergeSort (· ≤ ·))).Pairwise (· < ·) := by
  apply pairwise_dedupSorted
  have := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) qs
  exact this.imp (fun h => by simpa using h)

theorem mem_sorted (qs : List Nat) (x : Nat) : x ∈ dedupSorted (qs.mergeSort (· ≤ ·)) ↔ x ∈ qs := by
  rw [mem_dedupSorted, List.mem_mergeSort]

/-- The members of a strictly increasing list from `lb` on: its least such member `m`, then
those from `m + 1` on. -/
theorem filter_ge_cons (L : List Nat) (hL : L.Pairwise (· < ·)) (lb m : Nat) (hm : m ∈ L)
    (hlb : lb ≤ m) (hmin : ∀ x ∈ L, lb ≤ x → m ≤ x) :
    L.filter (fun x => decide (lb ≤ x)) = m :: L.filter (fun x => decide (m + 1 ≤ x)) := by
  apply eq_of_lt_mem_iff (hL.filter _)
  · rw [List.pairwise_cons]
    refine ⟨fun x hx => ?_, hL.filter _⟩
    simp only [List.mem_filter, decide_eq_true_eq] at hx; omega
  · intro x
    simp only [List.mem_filter, List.mem_cons, decide_eq_true_eq]
    constructor
    · rintro ⟨hx, hlx⟩
      by_cases e : x = m
      · exact Or.inl e
      · exact Or.inr ⟨hx, by have := hmin x hx hlx; omega⟩
    · rintro (e | ⟨hx, h⟩)
      · subst e; exact ⟨hm, hlb⟩
      · exact ⟨hx, by omega⟩

/-! ## The least word at or above a bound -/

/-- `minGe`'s step. -/
def minStep (lb a w : UInt64) : UInt64 := if lb ≤ w && w < a then w else a

/-- The fold of `minStep` from `best`: at most `best`, either `best` or a word at or above `lb`,
and at most every word at or above `lb`. -/
theorem minFold_spec (lb : UInt64) : ∀ (ws : List UInt64) (best : UInt64),
    (ws.foldl (minStep lb) best).toNat ≤ best.toNat ∧
    (ws.foldl (minStep lb) best = best ∨ (ws.foldl (minStep lb) best ∈ ws ∧ lb ≤ ws.foldl (minStep lb) best)) ∧
    ∀ w ∈ ws, lb ≤ w → ws.foldl (minStep lb) best ≤ w
  | [], best => by simp
  | w :: ws, best => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := minFold_spec lb ws (minStep lb best w)
    generalize ws.foldl (minStep lb) (minStep lb best w) = r at h1 h2 h3 ⊢
    by_cases hc : (decide (lb ≤ w) && decide (w < best)) = true
    · have hs : minStep lb best w = w := by simp only [minStep, hc, ↓reduceIte]
      rw [hs] at h1 h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hc2 := UInt64.lt_iff_toNat_lt.1 hc.2
      refine ⟨by omega, ?_, ?_⟩
      · right
        rcases h2 with e | ⟨hm, hl⟩
        · rw [e]; exact ⟨by simp, hc.1⟩
        · exact ⟨List.mem_cons_of_mem _ hm, hl⟩
      · intro x hx hlx
        rcases List.mem_cons.1 hx with e | hx
        · rw [e]; exact UInt64.le_iff_toNat_le.2 h1
        · exact h3 x hx hlx
    · have hc' : (decide (lb ≤ w) && decide (w < best)) = false := by simpa using hc
      have hs : minStep lb best w = best := by simp only [minStep, hc', Bool.false_eq_true, ↓reduceIte]
      rw [hs] at h1 h2
      refine ⟨h1, ?_, ?_⟩
      · rcases h2 with e | ⟨hm, hl⟩
        · exact Or.inl e
        · exact Or.inr ⟨List.mem_cons_of_mem _ hm, hl⟩
      · intro x hx hlx
        rcases List.mem_cons.1 hx with e | hx
        · subst e
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
          have h4 : ¬ x.toNat < best.toNat := fun h => hc hlx (UInt64.lt_iff_toNat_lt.2 h)
          exact UInt64.le_iff_toNat_le.2 (by omega)
        · exact h3 x hx hlx

variable [Permutation] (words : List Nat) (pf : Proof) (claims : List (List E × E))

local notation "W" => V words pf claims

/-- **`minGe` at the model** over the words `qs` of the word list (from `pre.length`): the fold of
`minStep` over them. -/
theorem minGe_model (t0 : Tok) (pre qs X : List UInt64) (hws : t0.ws = pre ++ qs ++ X)
    (hl : pre.length + qs.length < 2 ^ 64) (lb best : UInt64) :
    minGe (H := W) t0 (UInt64.ofNat pre.length) lb 0 (UInt64.ofNat qs.length) best =
      qs.foldl (minStep lb) best := by
  have hF : ∀ i n a, minGe (H := W) t0 (UInt64.ofNat pre.length) lb i n a =
      if 0 < n then minGe (H := W) t0 (UInt64.ofNat pre.length) lb (i + 1) (n - 1)
        (minStep lb a (Ops.getW (H := W) t0 (UInt64.ofNat pre.length + i))) else a := by
    intro i n a; rw [minGe]; rfl
  rw [acc_loop (fun i n a => minGe (H := W) t0 (UInt64.ofNat pre.length) lb i n a)
    (fun i a => minStep lb a (Ops.getW (H := W) t0 (UInt64.ofNat pre.length + i))) hF qs.length 0 best
    (by simp; omega), UInt64.toNat_zero, ← List.range_eq_range']
  have hmap : (List.range qs.length).map
      (fun j => Ops.getW (H := W) t0 (UInt64.ofNat pre.length + UInt64.ofNat j)) = qs := by
    apply List.ext_getElem (by simp)
    intro j _ h2
    rw [List.getElem_map, List.getElem_range, m_getW, ofNat_add, toNat_small (by omega), hws,
      List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left h2, List.getElem?_eq_getElem h2,
      Option.getD_some]
  conv => rhs; rw [← hmap]
  rw [List.foldl_map]

/-- The model's sorted queries of the words `qs`. -/
abbrev sortedQ (qs : List UInt64) : List Nat := dedupSorted ((qs.map UInt64.toNat).mergeSort (· ≤ ·))

omit [Permutation] in
theorem maxW_toNat : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl

/-- **The compiled sort from a bound**: from the bound `lb`, with at least as many steps as there
are members of `sortedQ qs` at or above `lb`, `sortGo` pushes those members, increasing. -/
theorem sortGo_filter (t0 : Tok) (pre qs X : List UInt64) (hws : t0.ws = pre ++ qs ++ X)
    (hq : ∀ q ∈ qs, q.toNat < 2 ^ 63) (hl : pre.length + qs.length < 2 ^ 40) :
    ∀ (n : Nat) (lb : UInt64) (tk : Tok), n < 2 ^ 40 →
      ((sortedQ qs).filter (fun x => decide (lb.toNat ≤ x))).length ≤ n →
      sortGo (H := W) t0 (UInt64.ofNat pre.length) (UInt64.ofNat qs.length) lb (UInt64.ofNat n) tk =
        { tk with ws := tk.ws ++ ((sortedQ qs).filter (fun x => decide (lb.toNat ≤ x))).map UInt64.ofNat }
  | 0, lb, tk, _, hn => by
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hn), sortGo]
    simp only [not_lt_zero', ↓reduceDIte, List.map_nil, List.append_nil]
  | n + 1, lb, tk, hn, hlen => by
    obtain ⟨hp, hsub⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    have hmem : ∀ x, x ∈ sortedQ qs ↔ ∃ q ∈ qs, q.toNat = x := by
      intro x; rw [mem_sorted, List.mem_map]
    rw [sortGo]
    simp only [hp, ↓reduceDIte]
    rw [minGe_model words pf claims t0 pre qs X hws (by omega)]
    obtain ⟨_, h2, h3⟩ := minFold_spec lb qs 0xffffffffffffffff
    generalize qs.foldl (minStep lb) 0xffffffffffffffff = m at h2 h3 ⊢
    by_cases hA : ∃ q ∈ qs, lb ≤ q
    · obtain ⟨q, hq0, hlq⟩ := hA
      have hmq := UInt64.le_iff_toNat_le.1 (h3 q hq0 hlq)
      have hq1 := hq q hq0
      have hne : m ≠ 0xffffffffffffffff := fun e => by rw [e, maxW_toNat] at hmq; omega
      have hm : m ∈ qs ∧ lb ≤ m := h2.resolve_left hne
      have hfil := filter_ge_cons (sortedQ qs) (pairwise_sorted _) lb.toNat m.toNat
        ((hmem _).2 ⟨m, hm.1, rfl⟩) (UInt64.le_iff_toNat_le.1 hm.2)
        (fun x hx hlx => by
          obtain ⟨q', hq', e⟩ := (hmem x).1 hx
          subst e
          exact UInt64.le_iff_toNat_le.1 (h3 q' hq' (UInt64.le_iff_toNat_le.2 hlx)))
      rw [hfil] at hlen ⊢
      have hbeq : (m == 0xffffffffffffffff) = false := by
        rw [beq_eq_false_iff_ne]; exact hne
      have hm1 : (m + 1).toNat = m.toNat + 1 := BinPcsCCoins.toNat_succ (by omega)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      simp only [List.length_cons] at hlen
      rw [hsub, m_pushW, sortGo_filter t0 pre qs X hws hq hl n (m + 1) _ (by omega) (by rw [hm1]; omega), hm1]
      simp only [List.map_cons, UInt64.ofNat_toNat, List.append_assoc, List.cons_append, List.nil_append]
    · have hfil : (sortedQ qs).filter (fun x => decide (lb.toNat ≤ x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        obtain ⟨q', hq', e⟩ := (hmem x).1 hx
        subst e
        simp only [decide_eq_true_eq]
        exact fun h => hA ⟨q', hq', UInt64.le_iff_toNat_le.2 h⟩
      have hm : m = 0xffffffffffffffff := h2.resolve_right (fun h => hA ⟨m, h.1, h.2⟩)
      subst hm
      rw [hfil]
      simp

/-- **The compiled sort of the drawn fiber indices is the model's**: from the bound `0` with as
many steps as words, `sortGo` pushes `dedupSorted (mergeSort …)` of the words `qs` of the word
list from `pre.length`, for words below `2^63`. -/
theorem sortGo_model (t0 : Tok) (pre qs X : List UInt64) (hws : t0.ws = pre ++ qs ++ X)
    (hq : ∀ q ∈ qs, q.toNat < 2 ^ 63) (hl : pre.length + qs.length < 2 ^ 40) (tk : Tok) :
    sortGo (H := W) t0 (UInt64.ofNat pre.length) (UInt64.ofNat qs.length) 0 (UInt64.ofNat qs.length) tk =
      { tk with ws := tk.ws ++ (dedupSorted ((qs.map UInt64.toNat).mergeSort (· ≤ ·))).map UInt64.ofNat } := by
  have hlen : (sortedQ qs).length ≤ qs.length := by
    have := length_dedupSorted_le ((qs.map UInt64.toNat).mergeSort (· ≤ ·))
    rw [List.length_mergeSort, List.length_map] at this
    exact this
  have h0 : (sortedQ qs).filter (fun x => decide ((0 : UInt64).toNat ≤ x)) = sortedQ qs :=
    List.filter_eq_self.2 (fun x _ => by simp)
  rw [sortGo_filter words pf claims t0 pre qs X hws hq hl qs.length 0 tk (by omega) (by rw [h0]; exact hlen), h0]

#assert_std_axioms eq_of_lt_mem_iff pairwise_dedupSorted minFold_spec minGe_model sortGo_filter sortGo_model

end Dsig.Verifier.BinPcsCQuerySort
