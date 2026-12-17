import Dsig.Crypto.OpeningShipped
import Dsig.Spine.Sumcheck
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Crypto.BankFold`

The check of a hiding run's bank queries as the verifier makes it. Every check of a coprocessor's
verifier in the hiding mode (`Dsig.Crypto.HiddenAlgebra.query_iff`), and each product's two
equations (`HiddenAlgebra.productCheck`), is a linear query on the mask bank: `Σ_s c_s bank_s`
equals a value the verifier computed from what was sent. `dsig_slab::zk::fold_bank_queries` draws
one challenge `λ` after every query is fixed and checks a single word claim, query `i` weighted by
`λ^i`; the uniform opening answers that one claim. A Step that verifies a hiding child in-circuit
makes the same check (`PanZk.Zkvm.CycleSeal`, "A hiding child continued by another party").

Everything is over a commutative ring `F` (`Lean.Grind.CommRing`, the setting of
`Dsig.Spine.Sumcheck` and the verifier models), a field where a count of roots is stated.

## What is proved

* `folded`: the folded residual `Σ_i λ^i (form_i(bank) - value_i)`, the Horner evaluation at `λ` of
  the queries' residuals (`horner`).
* `folded_of_all`: when every query holds, the folded claim holds at every `λ`.
* `fold_sound`: over a field, when some query fails, the folded claim holds for at most `n - 1` of
  any list of distinct challenges, `n` the number of queries (`OpeningShipped.coeffs_zero_of_roots`).
  Over `GF(2^64)^5` that is at most `(n - 1) / 2^320` of the challenges.
* The claim the code builds. `addTerms`, `foldLoop`, `foldClaim` transcribe the loop of
  `fold_bank_queries` (each slot's coefficient `Σ_i λ^i c_(i,s)` accumulated term by term, the
  value `Σ_i λ^i v_i`, zero coefficients dropped); `limbTerms`, `packed`, `wordClaim` the spread of
  each slot over its five words (`bank_word_index(5 s + l)`, weight `coeff · y^l`).
  `foldClaim_form`: the claim's form is `Σ_i λ^i form_i`; `foldClaim_residual`: its residual is
  `folded`. `wordClaim_residual`: on the committed words it is `folded` on the bank they pack.
  `wordClaim_sound`: a failing query passes the word claim for at most `n - 1` challenges. The
  only hypothesis is the slot bound the code checks.
* The word claim in the opening's sum-check (section below), and `wordMle_wordClaim`: the term
  `V~(r')` the verifier adds is `Σ_i λ^i form_i(E)` with `E_s = Σ_l y^l eq(r', bank word 5 s + l)`,
  one Horner step per query, the form an in-circuit verifier of a hiding child computes.
* `example`s over `GF(4)`: two failing queries whose fold holds at one challenge (the bound is
  met), and the claim's residual against the fold with a repeated slot.

## What stays outside

* That the opening's word claim is checked against the committed bank: `UniformPlan::verify_bound`.
-/

namespace Dsig.Crypto.BankFold

set_option autoImplicit false

open Lean.Grind

section Fold

variable {F : Type} [CommRing F]

/-- `Σ_(t ∈ ts) f t`. -/
def lsum {α : Type} (ts : List α) (f : α → F) : F := ts.foldr (fun t acc => f t + acc) 0

theorem lsum_nil {α : Type} (f : α → F) : lsum [] f = 0 := rfl

theorem lsum_cons {α : Type} (t : α) (ts : List α) (f : α → F) : lsum (t :: ts) f = f t + lsum ts f := rfl

theorem lsum_append {α : Type} (f : α → F) (a b : List α) : lsum (a ++ b) f = lsum a f + lsum b f := by
  induction a with
  | nil => simp only [List.nil_append, lsum_nil]; grind
  | cons t a ih => rw [List.cons_append, lsum_cons, lsum_cons, ih]; grind

theorem lsum_congr {α : Type} (f g : α → F) : ∀ ts : List α, (∀ t ∈ ts, f t = g t) → lsum ts f = lsum ts g
  | [], _ => rfl
  | t :: ts, h => by
    rw [lsum_cons, lsum_cons, h t (List.mem_cons_self ..),
      lsum_congr f g ts (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))]

theorem lsum_mul_left {α : Type} (c : F) (f : α → F) :
    ∀ ts : List α, lsum ts (fun t => c * f t) = c * lsum ts f
  | [] => by simp only [lsum_nil]; grind
  | t :: ts => by rw [lsum_cons, lsum_cons, lsum_mul_left c f ts]; grind

theorem lsum_add {α : Type} (f g : α → F) :
    ∀ ts : List α, lsum ts (fun t => f t + g t) = lsum ts f + lsum ts g
  | [] => by simp only [lsum_nil]; grind
  | t :: ts => by rw [lsum_cons, lsum_cons, lsum_cons, lsum_add f g ts]; grind

theorem lsum_zero {α : Type} : ∀ ts : List α, lsum ts (fun _ => (0 : F)) = 0
  | [] => rfl
  | t :: ts => by rw [lsum_cons, lsum_zero ts]; grind

/-- One bank query: the coefficient of each bank slot it reads, and the value it claims. -/
structure Query (F : Type) where
  terms : List (Nat × F)
  value : F

/-- The linear form `Σ_(s, c) c * bank s` of a query. -/
def Query.form (q : Query F) (bank : Nat → F) : F := lsum q.terms (fun t => t.2 * bank t.1)

/-- The residual of a query on a bank: its form less its value. -/
def Query.residual (q : Query F) (bank : Nat → F) : F := q.form bank - q.value

/-- `r_0 + λ (r_1 + λ (r_2 + ..))`. -/
def horner : List F → F → F
  | [], _ => 0
  | r :: rs, x => r + x * horner rs x

/-- The folded residual of the queries at `λ`: query `i` weighted by `λ^i`. -/
def folded (qs : List (Query F)) (bank : Nat → F) (lam : F) : F :=
  horner (qs.map (·.residual bank)) lam

theorem horner_zero (x : F) : ∀ rs : List F, (∀ r ∈ rs, r = 0) → horner rs x = 0
  | [], _ => rfl
  | r :: rs, h => by
    simp only [horner]
    rw [h r (List.mem_cons_self ..), horner_zero x rs (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))]
    grind

/-- **Completeness.** When every query holds of the bank, the folded claim holds at every `λ`. -/
theorem folded_of_all (qs : List (Query F)) (bank : Nat → F) (h : ∀ q ∈ qs, q.residual bank = 0)
    (lam : F) : folded qs bank lam = 0 := by
  apply horner_zero
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  exact h q hq

open Dsig.Crypto.ZkSumcheckChar2 (psum)

theorem psum_succ_shift (f : Nat → F) : ∀ n, psum (n + 1) f = f 0 + psum n (fun i => f (i + 1))
  | 0 => by simp only [psum]; grind
  | n + 1 => by
    have ih := psum_succ_shift f n
    show psum (n + 1) f + f (n + 1) = f 0 + (psum n (fun i => f (i + 1)) + f (n + 1))
    rw [ih]; grind

/-- Horner as a sum: `horner rs x = Σ_(i < |rs|) rs_i x^i`. -/
theorem horner_eq_psum (x : F) : ∀ rs : List F,
    horner rs x = psum rs.length (fun i => rs.getD i 0 * x ^ i)
  | [] => rfl
  | r :: rs => by
    simp only [horner, List.length_cons]
    rw [horner_eq_psum x rs, psum_succ_shift]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [← Dsig.Crypto.ZkSumcheckChar2.psum_mul_left]
    have h0 := Semiring.pow_zero x
    rw [Dsig.Crypto.ZkSumcheckChar2.psum_congr rs.length (fun i => rs.getD i 0 * x ^ (i + 1))
      (fun i => x * (rs.getD i 0 * x ^ i)) (fun i _ => by have := Semiring.pow_succ x i; grind)]
    grind

end Fold

section Sound

variable {F : Type} [Field F] [DecidableEq F]

set_option linter.unusedSectionVars false

open Dsig.Crypto.ZkSumcheckChar2 (psum)

theorem getD_mem {S : List F} {i : Nat} (hi : i < S.length) : S.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

theorem nodup_getD_lt : ∀ {S : List F}, S.Nodup → ∀ {i j : Nat}, i < j → j < S.length →
    S.getD i 0 ≠ S.getD j 0
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | a :: S, hS, i, j, hij, hj => by
    have hnd := List.nodup_cons.mp hS
    match i, j, hij with
    | 0, j' + 1, _ =>
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      intro h
      exact hnd.1 (h ▸ getD_mem (by simpa using hj))
    | i' + 1, j' + 1, hij =>
      simp only [List.getD_cons_succ]
      exact nodup_getD_lt hnd.2 (by omega) (by simpa using hj)

/-- Entries at two positions of a list without repeats differ. -/
theorem nodup_getD_ne {S : List F} (hS : S.Nodup) {i j : Nat} (hi : i < S.length) (hj : j < S.length)
    (hij : i ≠ j) : S.getD i 0 ≠ S.getD j 0 := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact nodup_getD_lt hS h hj
  · exact fun e => nodup_getD_lt hS h hi e.symm

/-- **Soundness.** When some query fails on the bank, the folded claim holds for at most `n - 1`
of any list of distinct challenges, `n` the number of queries. Every query is fixed before `λ` is
drawn, so a bank that fails a query passes the folded check for at most `n - 1` values of `λ`. -/
theorem fold_sound (qs : List (Query F)) (bank : Nat → F) (h : ∃ q ∈ qs, q.residual bank ≠ 0)
    (S : List F) (hS : S.Nodup) :
    (S.filter fun lam => decide (folded qs bank lam = 0)).length ≤ qs.length - 1 := by
  obtain ⟨q, hq, hne⟩ := h
  have hpos : 0 < qs.length := List.length_pos_of_mem hq
  refine Nat.le_of_not_gt fun hlen => ?_
  obtain ⟨T, hTdef⟩ : ∃ T, T = S.filter (fun lam => decide (folded qs bank lam = 0)) := ⟨_, rfl⟩
  rw [← hTdef] at hlen
  have hT : T.Nodup := hTdef ▸ hS.filter _
  have hroot : ∀ lam ∈ T, folded qs bank lam = 0 := fun lam hl => by
    rw [hTdef] at hl
    simpa using (List.mem_filter.mp hl).2
  let rs := qs.map (·.residual bank)
  have hz := Dsig.Crypto.OpeningShipped.coeffs_zero_of_roots qs.length (fun i => rs.getD i 0)
    (fun j => T.getD j 0) (fun i j hi hj hij => nodup_getD_ne hT (by omega) (by omega) hij)
    (fun j hj => by
      have hm : T.getD j 0 ∈ T := getD_mem (by omega)
      have := hroot _ hm
      unfold folded at this
      rw [horner_eq_psum] at this
      simpa [rs] using this)
  obtain ⟨k, hk, hqk⟩ := List.getElem_of_mem hq
  have := hz k hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [rs] using hk)] at this
  simp only [rs, List.getElem_map, hqk, Option.getD_some] at this
  exact hne this

end Sound

section Claim

variable {F : Type} [CommRing F]

/-- `slot_coeffs[slot] ^= pow * c` for each term `(slot, c)` of one query (`^=` is the field's
addition). -/
def addTerms (p : F) : (Nat → F) → List (Nat × F) → Nat → F
  | cf, [] => cf
  | cf, t :: ts => addTerms p (fun s => if s = t.1 then cf s + p * t.2 else cf s) ts

/-- The loop of `fold_bank_queries` over the queries in order, from the state
`(slot_coeffs, value, pow)`: each query's terms at weight `pow`, `value ^= pow * q.value`,
`pow *= lambda`. -/
def foldLoop (lam : F) : (Nat → F) × F × F → List (Query F) → (Nat → F) × F × F
  | st, [] => st
  | (cf, v, p), q :: qs => foldLoop lam (addTerms p cf q.terms, v + p * q.value, p * lam) qs

/-- The claim on the bank `fold_bank_queries` makes, slot by slot: each slot below `numSlots`
whose coefficient is not zero, with that coefficient, and the folded value. -/
def foldClaim [DecidableEq F] (lam : F) (numSlots : Nat) (qs : List (Query F)) : Query F :=
  let st := foldLoop lam (fun _ => 0, 0, 1) qs
  ⟨((List.range numSlots).filter (fun s => st.1 s ≠ 0)).map (fun s => (s, st.1 s)), st.2.1⟩

/-- The terms of one slot as `fold_bank_queries` pushes them: the bank words at `idx base`,
`idx (base + 1)`, .. (`ReservedLayout::bank_word_index(5 slot + limb)`), with the weights
`w`, `w y`, `w y^2`, .. (`w = w.mul_y()`). -/
def limbTerms (idx : Nat → Nat) (y : F) : Nat → F → Nat → List (Nat × F)
  | _, _, 0 => []
  | base, w, k + 1 => (idx base, w) :: limbTerms idx y (base + 1) (w * y) k

/-- A slot of `GF(2^320)` from its words: `Σ_l y^l word_(base + l)` (`BinExt` limb `l` is the
coefficient of `y^l`; `fill_committed_table` writes limb `l` of slot `s` at
`bank_word_index(5 s + l)`). -/
def packed (idx : Nat → Nat) (y : F) (words : Nat → F) : Nat → Nat → F
  | _, 0 => 0
  | base, k + 1 => words (idx base) + y * packed idx y words (base + 1) k

/-- The word claim the opening is asked to check: every term of `foldClaim`, spread over the
slot's five words. -/
def wordClaim [DecidableEq F] (idx : Nat → Nat) (y lam : F) (numSlots : Nat) (qs : List (Query F)) :
    Query F :=
  let c := foldClaim lam numSlots qs
  ⟨c.terms.flatMap (fun t => limbTerms idx y (5 * t.1) t.2 5), c.value⟩

/-- The form of the slots `L` with coefficients `cf`. -/
def slotForm (L : List Nat) (cf bank : Nat → F) : F := lsum L (fun s => cf s * bank s)

theorem slotForm_filter [DecidableEq F] (L : List Nat) (cf bank : Nat → F) :
    lsum ((L.filter (fun s => cf s ≠ 0)).map (fun s => (s, cf s))) (fun t => t.2 * bank t.1)
      = slotForm L cf bank := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    unfold slotForm at ih ⊢
    by_cases hs : cf s = 0
    · simp only [List.filter_cons, hs, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, lsum_cons]
      rw [ih]; grind
    · simp only [List.filter_cons, hs, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
        List.map_cons, lsum_cons]
      rw [ih]

/-- One update of one slot `k` in `L` (no repeats): the form gains `x * bank k`. -/
theorem slotForm_update (L : List Nat) (hL : L.Nodup) (cf bank : Nat → F) (k : Nat) (hk : k ∈ L)
    (x : F) :
    slotForm L (fun s => if s = k then cf s + x else cf s) bank = slotForm L cf bank + x * bank k := by
  induction L with
  | nil => cases hk
  | cons s L ih =>
    have hnd := List.nodup_cons.mp hL
    simp only [slotForm, lsum_cons] at ih ⊢
    by_cases hs : s = k
    · subst hs
      have hrest : lsum L (fun s' => (if s' = s then cf s' + x else cf s') * bank s')
          = lsum L (fun s' => cf s' * bank s') :=
        lsum_congr _ _ L fun s' hs' => by
          have : s' ≠ s := fun h => hnd.1 (h ▸ hs')
          simp only [this, ↓reduceIte]
      simp only [↓reduceIte]
      rw [hrest]; grind
    · have hk' : k ∈ L := by
        rcases List.mem_cons.mp hk with h | h
        · exact absurd h.symm hs
        · exact h
      simp only [hs, ↓reduceIte]
      rw [ih hnd.2 hk']; grind

theorem slotForm_addTerms (N : Nat) (p : F) (bank : Nat → F) :
    ∀ (ts : List (Nat × F)) (cf : Nat → F), (∀ t ∈ ts, t.1 < N) →
      slotForm (List.range N) (addTerms p cf ts) bank
        = slotForm (List.range N) cf bank + p * lsum ts (fun t => t.2 * bank t.1)
  | [], cf, _ => by simp only [addTerms, lsum_nil]; grind
  | t :: ts, cf, h => by
    simp only [addTerms]
    rw [slotForm_addTerms N p bank ts _ (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')),
      slotForm_update _ List.nodup_range cf bank t.1 (List.mem_range.mpr (h t (List.mem_cons_self ..))),
      lsum_cons]
    grind

/-- The loop's invariant, form and value apart: from a state, the slot form gains `pow` times the
Horner sum of the queries' forms, and the value `pow` times that of their values. -/
theorem foldLoop_spec (N : Nat) (lam : F) (bank : Nat → F) :
    ∀ (qs : List (Query F)) (cf : Nat → F) (v p : F), (∀ q ∈ qs, ∀ t ∈ q.terms, t.1 < N) →
      slotForm (List.range N) (foldLoop lam (cf, v, p) qs).1 bank
          = slotForm (List.range N) cf bank + p * horner (qs.map (·.form bank)) lam ∧
        (foldLoop lam (cf, v, p) qs).2.1 = v + p * horner (qs.map (·.value)) lam
  | [], cf, v, p, _ => by simp only [foldLoop, List.map_nil, horner]; constructor <;> grind
  | q :: qs, cf, v, p, h => by
    simp only [foldLoop]
    obtain ⟨h1, h2⟩ := foldLoop_spec N lam bank qs _ _ _ (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    rw [h1, h2, slotForm_addTerms N p bank q.terms cf (h q (List.mem_cons_self ..))]
    simp only [List.map_cons, horner, Query.form]
    constructor <;> grind

theorem horner_sub (x : F) : ∀ (a b : List F), a.length = b.length →
    horner a x - horner b x = horner (List.zipWith (· - ·) a b) x
  | [], [], _ => by simp only [horner, List.zipWith_nil_left]; grind
  | a :: as, b :: bs, h => by
    simp only [horner, List.zipWith_cons_cons]
    rw [← horner_sub x as bs (by simpa using h)]; grind

/-- **The claim's form is the fold of the forms**, and its value the fold of the values. -/
theorem foldClaim_form [DecidableEq F] (lam : F) (numSlots : Nat) (qs : List (Query F))
    (h : ∀ q ∈ qs, ∀ t ∈ q.terms, t.1 < numSlots) (bank : Nat → F) :
    (foldClaim lam numSlots qs).form bank = horner (qs.map (·.form bank)) lam ∧
      (foldClaim lam numSlots qs).value = horner (qs.map (·.value)) lam := by
  obtain ⟨h1, h2⟩ := foldLoop_spec numSlots lam bank qs (fun _ => 0) 0 1 h
  have hz : slotForm (List.range numSlots) (fun _ => (0 : F)) bank = 0 :=
    (lsum_congr _ (fun _ => 0) _ fun _ _ => by grind).trans (lsum_zero _)
  refine ⟨?_, ?_⟩
  · show lsum ((((List.range numSlots).filter (fun s => (foldLoop lam (fun _ => 0, 0, 1) qs).1 s ≠ 0)).map
      (fun s => (s, (foldLoop lam (fun _ => 0, 0, 1) qs).1 s)))) (fun t => t.2 * bank t.1) = _
    rw [slotForm_filter, h1, hz, Semiring.one_mul, Semiring.add_comm, Semiring.add_zero]
  · show (foldLoop lam (fun _ => 0, 0, 1) qs).2.1 = _
    rw [h2, Semiring.one_mul, Semiring.add_comm, Semiring.add_zero]

theorem zip_residual (bank : Nat → F) : ∀ qs : List (Query F),
    List.zipWith (· - ·) (qs.map (·.form bank)) (qs.map (·.value)) = qs.map (fun q => q.form bank - q.value)
  | [] => rfl
  | q :: qs => by
    simp only [List.map_cons, List.zipWith_cons_cons]
    rw [zip_residual bank qs]

/-- **The claim is the fold.** When every term names a slot below `numSlots` (`fold_bank_queries`
returns an error otherwise), the residual of the claim it returns, `Σ_s coeff_s bank_s - value`,
is the folded residual `Σ_i λ^i (form_i(bank) - value_i)`. -/
theorem foldClaim_residual [DecidableEq F] (lam : F) (numSlots : Nat) (qs : List (Query F))
    (h : ∀ q ∈ qs, ∀ t ∈ q.terms, t.1 < numSlots) (bank : Nat → F) :
    (foldClaim lam numSlots qs).residual bank = folded qs bank lam := by
  obtain ⟨h1, h2⟩ := foldClaim_form lam numSlots qs h bank
  show (foldClaim lam numSlots qs).form bank - (foldClaim lam numSlots qs).value
    = horner (qs.map (fun q => q.form bank - q.value)) lam
  rw [h1, h2, horner_sub lam _ _ (by simp), zip_residual]

theorem form_limbTerms (idx : Nat → Nat) (y : F) (words : Nat → F) :
    ∀ (k base : Nat) (w : F), lsum (limbTerms idx y base w k) (fun t => t.2 * words t.1)
      = w * packed idx y words base k
  | 0, _, w => by simp only [limbTerms, packed, lsum_nil]; grind
  | k + 1, base, w => by
    simp only [limbTerms, packed, lsum_cons]
    rw [form_limbTerms idx y words k (base + 1) (w * y)]; grind

/-- The five words of each slot read back the slot: the claim on the words has the form of the
slot claim on the packed bank. -/
theorem form_spread (idx : Nat → Nat) (y : F) (words : Nat → F) :
    ∀ ts : List (Nat × F),
      lsum (ts.flatMap (fun t => limbTerms idx y (5 * t.1) t.2 5)) (fun t => t.2 * words t.1)
        = lsum ts (fun t => t.2 * packed idx y words (5 * t.1) 5)
  | [] => rfl
  | t :: ts => by
    rw [List.flatMap_cons, lsum_append, form_spread idx y words ts, form_limbTerms, lsum_cons]

/-- **The word claim's form is the fold of the forms on the packed bank.** -/
theorem wordClaim_form [DecidableEq F] (idx : Nat → Nat) (y lam : F) (numSlots : Nat)
    (qs : List (Query F)) (h : ∀ q ∈ qs, ∀ t ∈ q.terms, t.1 < numSlots) (words : Nat → F) :
    (wordClaim idx y lam numSlots qs).form words
      = horner (qs.map (·.form (fun s => packed idx y words (5 * s) 5))) lam := by
  rw [← (foldClaim_form lam numSlots qs h _).1]
  simp only [Query.form, wordClaim, form_spread]

/-- **The word claim is the fold.** The claim `fold_bank_queries` hands the opening, on the
committed words, has the folded residual of the queries on the bank those words pack. -/
theorem wordClaim_residual [DecidableEq F] (idx : Nat → Nat) (y lam : F) (numSlots : Nat)
    (qs : List (Query F)) (h : ∀ q ∈ qs, ∀ t ∈ q.terms, t.1 < numSlots) (words : Nat → F) :
    (wordClaim idx y lam numSlots qs).residual words
      = folded qs (fun s => packed idx y words (5 * s) 5) lam := by
  rw [← foldClaim_residual lam numSlots qs h]
  simp only [Query.residual, Query.form, wordClaim, form_spread]

end Claim

/-- **Soundness of the word claim.** When some query fails on the bank the committed words pack,
the word claim `fold_bank_queries` returns holds for at most `n - 1` of any list of distinct
challenges. Hypothesis `h`: every term names a slot below `numSlots`, which `fold_bank_queries`
checks (it returns `ZkSlabError::Masks` otherwise). -/
theorem wordClaim_sound {F : Type} [Field F] [DecidableEq F] (idx : Nat → Nat) (y : F) (numSlots : Nat)
    (qs : List (Query F)) (h : ∀ q ∈ qs, ∀ t ∈ q.terms, t.1 < numSlots) (words : Nat → F)
    (hfail : ∃ q ∈ qs, q.residual (fun s => packed idx y words (5 * s) 5) ≠ 0)
    (S : List F) (hS : S.Nodup) :
    (S.filter fun lam => decide ((wordClaim idx y lam numSlots qs).residual words = 0)).length
      ≤ qs.length - 1 := by
  have hc : ∀ lam, (wordClaim idx y lam numSlots qs).residual words
      = folded qs (fun s => packed idx y words (5 * s) 5) lam :=
    fun lam => wordClaim_residual idx y lam numSlots qs h words
  simp only [hc]
  exact fold_sound qs _ hfail S hS

/-! ## The word claim in the opening's sum-check

`verify_inner` (`crates/dsig-binfield/src/pcs.rs`, the path of `UniformPlan::verify_bound`) takes
a word claim `Σ_j w_j P(i_j) = value` beside `K` evaluation claims: the sum-check's sum gains
`η^K value` (`sigma ^= cur_eta * wc.value`) and its weight `η^K V`, `V(y) = Σ_(j : i_j = y) w_j`
on the cube, whose multilinear extension the verifier evaluates at the sum-check's point `r'`
(`w_eval ^= cur_eta * wc.mle(&r_prime)`). The batch of the `K` claims and the word claim at `η` is
`foldClaim η` of the claims followed by the word claim, so `foldClaim_residual` and `fold_sound`
bound a false word claim by `K` values of `η`.

* `mleGo` transcribes `WordClaim::mle` (the trie on the sorted indices: split on the top bit,
  `lo + r_b (hi - lo)`, which is `lo ^ (r_b * (lo ^ hi))` in characteristic 2); `mleGo_eq` and
  `mle_eq_wordMle`: it is `wordMle r ts = Σ_j w_j eqAt(r, i_j)` (`Spine.Sumcheck.eqAt`, an entry of
  `poly::eq_table`).
* `cube_weight`: `Σ_(y < N) g(y) V(y) = Σ_j w_j g(i_j)` when every index is below `N`. At `g = P`
  it is the word claim's part of the sum the sum-check proves; at `g = eqAt r` it says
  `wordMle r` is the multilinear extension of `V` at `r` (`wordMle_cube`). -/

section WordTerm

variable {F : Type} [CommRing F]

/-- `eq(r, idx)` on the coordinates below `b`. -/
def eqBits (r : List F) : Nat → Nat → F
  | 0, _ => 1
  | b + 1, idx => eqBits r b idx * (if idx.testBit b then r.getD b 0 else 1 - r.getD b 0)

/-- `WordClaim::mle`'s `go(terms, bits, r)`: no terms is `0`; at `bits = 0` the weights' sum; else
the terms split on bit `bits - 1` (`partition_point` on the sorted indices) and
`lo + r[bits - 1] (hi - lo)`. -/
def mleGo (r : List F) : Nat → List (Nat × F) → F
  | _, [] => 0
  | 0, ts => lsum ts Prod.snd
  | b + 1, ts =>
    mleGo r b (ts.filter fun t => !t.1.testBit b)
      + r.getD b 0 * (mleGo r b (ts.filter fun t => t.1.testBit b) - mleGo r b (ts.filter fun t => !t.1.testBit b))

/-- `V~(r) = Σ_j w_j eq(r, i_j)`. -/
def wordMle (r : List F) (ts : List (Nat × F)) : F :=
  lsum ts (fun t => t.2 * Dsig.Spine.Sumcheck.eqAt r t.1)

/-- The claim's weight at cube point `y`: the weights of the terms at `y` (repeats add). -/
def wordWeight (ts : List (Nat × F)) (y : Nat) : F := lsum ts (fun t => if t.1 = y then t.2 else 0)

theorem lsum_filter {α : Type} (p : α → Bool) (f : α → F) :
    ∀ ts : List α, lsum ts f = lsum (ts.filter p) f + lsum (ts.filter fun t => !p t) f
  | [] => by simp only [List.filter_nil, lsum_nil]; grind
  | t :: ts => by
    have ih := lsum_filter p f ts
    cases hp : p t <;> simp only [List.filter_cons, hp, Bool.not_false, Bool.not_true, ↓reduceIte,
      lsum_cons, Bool.false_eq_true] <;> rw [ih] <;> grind

theorem mleGo_zero (r : List F) (ts : List (Nat × F)) : mleGo r 0 ts = lsum ts Prod.snd := by
  cases ts <;> rfl

theorem mleGo_succ (r : List F) (b : Nat) (ts : List (Nat × F)) :
    mleGo r (b + 1) ts = mleGo r b (ts.filter fun t => !t.1.testBit b)
      + r.getD b 0 * (mleGo r b (ts.filter fun t => t.1.testBit b) - mleGo r b (ts.filter fun t => !t.1.testBit b)) := by
  cases ts with
  | nil => simp only [mleGo, List.filter_nil]; grind
  | cons _ _ => rfl

/-- **The trie is the sum.** `WordClaim::mle`'s recursion on `b` bits is
`Σ_j w_j eq(r, i_j)` on those bits. -/
theorem mleGo_eq (r : List F) : ∀ (b : Nat) (ts : List (Nat × F)),
    mleGo r b ts = lsum ts (fun t => t.2 * eqBits r b t.1)
  | 0, ts => by
    rw [mleGo_zero]
    exact lsum_congr _ _ ts fun t _ => by simp only [eqBits]; grind
  | b + 1, ts => by
    rw [mleGo_succ, mleGo_eq r b, mleGo_eq r b,
      lsum_filter (fun t => t.1.testBit b) (fun t => t.2 * eqBits r (b + 1) t.1) ts]
    have hhi : lsum (ts.filter fun t => t.1.testBit b) (fun t => t.2 * eqBits r (b + 1) t.1)
        = r.getD b 0 * lsum (ts.filter fun t => t.1.testBit b) (fun t => t.2 * eqBits r b t.1) := by
      rw [← lsum_mul_left]
      exact lsum_congr _ _ _ fun t ht => by
        have hb : t.1.testBit b = true := (List.mem_filter.mp ht).2
        simp only [eqBits, hb, ↓reduceIte]; grind
    have hlo : lsum (ts.filter fun t => !t.1.testBit b) (fun t => t.2 * eqBits r (b + 1) t.1)
        = (1 - r.getD b 0) * lsum (ts.filter fun t => !t.1.testBit b) (fun t => t.2 * eqBits r b t.1) := by
      rw [← lsum_mul_left]
      exact lsum_congr _ _ _ fun t ht => by
        have hb : t.1.testBit b = false := by simpa using (List.mem_filter.mp ht).2
        simp only [eqBits, hb, Bool.false_eq_true, ↓reduceIte]; grind
    rw [hhi, hlo]
    grind

/-- `eq` on a list from position `k`, the factor of position `k` first. -/
def eqFrom : List F → Nat → Nat → F
  | [], _, _ => 1
  | x :: l, k, idx => (if idx.testBit k then x else 1 - x) * eqFrom l (k + 1) idx

theorem eqAt_foldl (idx : Nat) : ∀ (l : List F) (k : Nat) (acc : F),
    (l.zipIdx k).foldl (fun acc (x, i) => acc * if idx.testBit i then x else 1 - x) acc
      = acc * eqFrom l k idx
  | [], _, acc => by simp only [List.zipIdx_nil, List.foldl_nil, eqFrom]; grind
  | x :: l, k, acc => by
    rw [List.zipIdx_cons, List.foldl_cons, eqAt_foldl idx l (k + 1)]
    simp only [eqFrom]; grind

theorem eqBits_cons (x : F) (l : List F) : ∀ (b idx : Nat),
    eqBits (x :: l) (b + 1) idx = (if idx.testBit 0 then x else 1 - x) * eqBits l b (idx / 2)
  | 0, idx => by simp only [eqBits, List.getD_cons_zero]; grind
  | b + 1, idx => by
    rw [eqBits, eqBits_cons x l b idx, eqBits]
    simp only [List.getD_cons_succ, Nat.testBit_succ]
    grind

theorem eqFrom_eq (idx : Nat) : ∀ (l : List F) (k : Nat), eqFrom l k idx = eqBits l l.length (idx / 2 ^ k)
  | [], _ => rfl
  | x :: l, k => by
    rw [eqFrom, eqFrom_eq idx l (k + 1), List.length_cons, eqBits_cons, Nat.testBit_div_two_pow,
      Nat.zero_add, Nat.div_div_eq_div_mul, ← Nat.pow_succ]

/-- `Spine.Sumcheck.eqAt r idx` is `eqBits` on all of `r`'s coordinates. -/
theorem eqAt_eq_eqBits (r : List F) (idx : Nat) :
    Dsig.Spine.Sumcheck.eqAt r idx = eqBits r r.length idx := by
  unfold Dsig.Spine.Sumcheck.eqAt
  rw [eqAt_foldl idx r 0 1, eqFrom_eq, Nat.pow_zero, Nat.div_one]
  grind

/-- **`WordClaim::mle` is `wordMle`** on a point of `bits` coordinates (`r.len()` in the Rust). -/
theorem mle_eq_wordMle (r : List F) (ts : List (Nat × F)) : mleGo r r.length ts = wordMle r ts := by
  rw [mleGo_eq]
  exact lsum_congr _ _ ts fun t _ => by rw [eqAt_eq_eqBits]

theorem lsum_range_single (N j : Nat) (c : F) :
    lsum (List.range N) (fun y => if j = y then c else 0) = if j < N then c else 0 := by
  induction N with
  | zero => simp only [List.range_zero, lsum_nil, Nat.not_lt_zero, ↓reduceIte]
  | succ N ih =>
    rw [List.range_succ]
    unfold lsum at *
    rw [List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil]
    have hfold : ∀ (l : List Nat) (z : F), l.foldr (fun t acc => (if j = t then c else 0) + acc) z
        = l.foldr (fun t acc => (if j = t then c else 0) + acc) 0 + z := by
      intro l z
      induction l with
      | nil => simp only [List.foldr_nil]; grind
      | cons a l ihl => simp only [List.foldr_cons]; rw [ihl]; grind
    rw [hfold, ih]
    by_cases hjN : j < N
    · simp only [hjN, ↓reduceIte, show j < N + 1 by omega, show j ≠ N by omega]; grind
    · by_cases hj : j = N
      · simp only [hj, Nat.lt_irrefl, ↓reduceIte, Nat.lt_add_one]; grind
      · simp only [hjN, hj, ↓reduceIte, show ¬ j < N + 1 by omega]; grind

/-- **The claim's weight on the cube.** For any `g`, `Σ_(y < N) g(y) V(y) = Σ_j w_j g(i_j)` when
every index is below `N`. -/
theorem cube_weight (g : Nat → F) (N : Nat) :
    ∀ ts : List (Nat × F), (∀ t ∈ ts, t.1 < N) →
      lsum (List.range N) (fun y => g y * wordWeight ts y) = lsum ts (fun t => t.2 * g t.1)
  | [], _ => by
    simp only [wordWeight, lsum_nil]
    exact (lsum_congr _ (fun _ => 0) _ fun _ _ => by grind).trans
      (by induction List.range N with | nil => rfl | cons a l ih => rw [lsum_cons, ih]; grind)
  | t :: ts, h => by
    have ih := cube_weight g N ts (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
    have ht := h t (List.mem_cons_self ..)
    simp only [wordWeight, lsum_cons] at ih ⊢
    rw [lsum_congr _ (fun y => (if t.1 = y then g t.1 * t.2 else 0)
        + g y * lsum ts (fun t' => if t'.1 = y then t'.2 else 0)) _ (fun y _ => by
          by_cases hy : t.1 = y
          · simp only [hy, ↓reduceIte]; grind
          · simp only [hy, ↓reduceIte]; grind),
      lsum_add, lsum_range_single, ih]
    simp only [ht, ↓reduceIte]
    grind

/-- **`wordMle` is the multilinear extension of the claim's weight**: on a point of `n`
coordinates and indices below `2^n`, `Σ_(y < 2^n) V(y) eq(r, y)`. -/
theorem wordMle_cube (r : List F) (ts : List (Nat × F)) (h : ∀ t ∈ ts, t.1 < 2 ^ r.length) :
    wordMle r ts
      = lsum (List.range (2 ^ r.length)) (fun y => Dsig.Spine.Sumcheck.eqAt r y * wordWeight ts y) := by
  rw [cube_weight _ _ ts h]
  rfl

/-- **The word claim's term in the sum-check, as a fold.** The `V~(r')` the verifier adds for the
claim `fold_bank_queries` returns is `Σ_i λ^i form_i(E)` with `E_s = Σ_l y^l eq(r', bank word
5 s + l)`: one Horner step per query on the forms at `E`, which an in-circuit verifier of a hiding
child computes without building the claim's terms. -/
theorem wordMle_wordClaim [DecidableEq F] (idx : Nat → Nat) (y lam : F) (numSlots : Nat)
    (qs : List (Query F)) (h : ∀ q ∈ qs, ∀ t ∈ q.terms, t.1 < numSlots) (r : List F) :
    wordMle r (wordClaim idx y lam numSlots qs).terms
      = horner (qs.map (·.form (fun s => packed idx y (Dsig.Spine.Sumcheck.eqAt r) (5 * s) 5))) lam :=
  wordClaim_form idx y lam numSlots qs h (Dsig.Spine.Sumcheck.eqAt r)

-- Over `Int`: the trie and the sum agree on a repeated index (both `18`).
#guard mleGo ([2, 3] : List Int) 2 [(1, 5), (3, 7), (1, 1)] == 18
#guard wordMle ([2, 3] : List Int) [(1, 5), (3, 7), (1, 1)] == 18

end WordTerm

open Dsig.Crypto.OpeningMask (G4)

/-- Two queries over `GF(4)` that both fail (residuals `1` and `w`, one slot) whose fold holds at
`λ = w^2`: a failing bank can pass at a challenge, and `fold_sound` bounds how many. -/
example :
    let qs : List (Query G4) := [⟨[(0, 1)], 0⟩, ⟨[(0, G4.w)], 0⟩]
    let bank : Nat → G4 := fun _ => 1
    (∀ q ∈ qs, q.residual bank ≠ 0) ∧ folded qs bank G4.w2 = 0 := by
  decide

/-- `foldClaim` on two queries over `GF(4)`, the second naming one slot twice: the claim's
residual is the folded residual at `λ = w`, and it is not zero. -/
example :
    let qs : List (Query G4) := [⟨[(0, 1), (1, G4.w)], G4.w⟩, ⟨[(1, 1), (1, G4.w)], 1⟩]
    let bank : Nat → G4 := fun s => if s = 0 then G4.w else 1
    (foldClaim G4.w 2 qs).residual bank = folded qs bank G4.w ∧ folded qs bank G4.w ≠ 0 := by
  decide

#assert_std_axioms lsum_append lsum_congr lsum_mul_left lsum_add lsum_zero horner_zero folded_of_all
#assert_std_axioms horner_eq_psum nodup_getD_ne fold_sound slotForm_filter slotForm_update
#assert_std_axioms slotForm_addTerms foldLoop_spec horner_sub foldClaim_form foldClaim_residual
#assert_std_axioms form_limbTerms form_spread wordClaim_form wordClaim_residual wordClaim_sound
#assert_std_axioms lsum_filter mleGo_zero mleGo_succ mleGo_eq eqAt_foldl eqBits_cons eqFrom_eq
#assert_std_axioms eqAt_eq_eqBits mle_eq_wordMle lsum_range_single cube_weight wordMle_cube
#assert_std_axioms wordMle_wordClaim

end Dsig.Crypto.BankFold
