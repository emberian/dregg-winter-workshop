import Dsig.Piop.Core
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

## What is proved

* `folded`: the folded residual `Σ_i λ^i (form_i(bank) - value_i)`, the Horner evaluation at `λ` of
  the queries' residuals (`UniPoly.eval`).
* `folded_of_all`: when every query holds, the folded claim holds at every `λ`.
* `fold_sound`: when some query fails, the folded claim holds for at most `n - 1` of any list of
  distinct challenges, `n` the number of queries (`schwartzZippel_roots_le_deg`). Over
  `GF(2^64)^5` that is at most `(n - 1) / 2^320` of the challenges.
* An `example`: two failing queries whose folded claim holds at one challenge, so
  the bound `n - 1` is not loose by construction.
* The claim the code builds. `addTerms`, `foldLoop`, `foldClaim` transcribe the loop of
  `fold_bank_queries` (each slot's coefficient `Σ_i λ^i c_(i,s)` accumulated term by term, the
  value `Σ_i λ^i v_i`, zero coefficients dropped); `limbTerms`, `packed`, `wordClaim` the spread of
  each slot over its five words (`bank_word_index(5 s + l)`, weight `coeff · y^l`).
  `foldClaim_residual`: the claim's residual is `folded`. `wordClaim_residual`: on the committed
  words it is `folded` on the bank they pack. `wordClaim_sound`: so a failing query passes the
  word claim for at most `n - 1` challenges. The only hypothesis is the slot bound the code checks.

## What stays outside

* That the opening's word claim is checked against the committed bank: `UniformPlan::verify_bound`.
-/

namespace Dsig.Crypto.BankFold

set_option autoImplicit false

open Dsig.Piop

/-- One bank query: the coefficient of each bank slot it reads, and the value it claims. -/
structure Query (R : Type) where
  terms : List (Nat × R)
  value : R

variable {R : Type}

/-- The linear form `Σ_(s, c) c * bank s` of a query. -/
def Query.form [CommRingOps R] (q : Query R) (bank : Nat → R) : R :=
  q.terms.foldr (fun t acc => CommRingOps.add (CommRingOps.mul t.2 (bank t.1)) acc) CommRingOps.zero

/-- The residual of a query on a bank: its form less its value. -/
def Query.residual [CommRingOps R] (q : Query R) (bank : Nat → R) : R :=
  CommRingOps.sub (q.form bank) q.value

/-- The folded residual of the queries at `λ`: query `i` weighted by `λ^i`. -/
def folded [CommRingOps R] (qs : List (Query R)) (bank : Nat → R) (lam : R) : R :=
  (UniPoly.mk (qs.map (·.residual bank))).eval lam

variable [LawfulIntegralDomain R]

theorem evalCoeffs_eq_zero_of_all : ∀ (cs : List R) (x : R),
    (∀ c ∈ cs, c = CommRingOps.zero) → UniPoly.evalCoeffs cs x = CommRingOps.zero
  | [], _, _ => rfl
  | c :: cs, x, h => by
    simp only [UniPoly.evalCoeffs]
    rw [h c (List.mem_cons_self ..),
      evalCoeffs_eq_zero_of_all cs x (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')),
      LawfulCommRing.mul_zero, LawfulCommRing.zero_add]

/-- **Completeness.** When every query holds of the bank, the folded claim holds at every `λ`. -/
theorem folded_of_all (qs : List (Query R)) (bank : Nat → R)
    (h : ∀ q ∈ qs, q.residual bank = CommRingOps.zero) (lam : R) :
    folded qs bank lam = CommRingOps.zero := by
  apply evalCoeffs_eq_zero_of_all
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  exact h q hq

/-- **Soundness.** When some query fails on the bank, the folded claim holds for at most `n - 1`
of any list of distinct challenges, `n` the number of queries. Every query is fixed before `λ` is
drawn, so a bank that fails a query passes the folded check for at most `n - 1` values of `λ`. -/
theorem fold_sound [DecidableEq R] (qs : List (Query R)) (bank : Nat → R)
    (h : ∃ q ∈ qs, q.residual bank ≠ CommRingOps.zero) (S : List R) (hS : S.Nodup) :
    (S.filter fun lam => decide (folded qs bank lam = CommRingOps.zero)).length ≤ qs.length - 1 := by
  obtain ⟨q, hq, hne⟩ := h
  have hpos : 0 < qs.length := List.length_pos_of_mem hq
  apply schwartzZippel_roots_le_deg (qs.length - 1) ⟨qs.map (·.residual bank)⟩ S hS
  · simp only [List.length_map]; omega
  · exact ⟨q.residual bank, List.mem_map_of_mem hq, hne⟩

/-! ## The word claim `fold_bank_queries` returns -/

section Claim

/-- `slot_coeffs[slot] ^= pow * c` for each term `(slot, c)` of one query (`^=` is the field's
addition). -/
def addTerms (p : R) : (Nat → R) → List (Nat × R) → Nat → R
  | cf, [] => cf
  | cf, t :: ts => addTerms p
      (fun s => if s = t.1 then CommRingOps.add (cf s) (CommRingOps.mul p t.2) else cf s) ts

/-- The loop of `fold_bank_queries` over the queries in order, from the state
`(slot_coeffs, value, pow)`: each query's terms at weight `pow`, `value ^= pow * q.value`,
`pow *= lambda`. -/
def foldLoop (lam : R) : (Nat → R) × R × R → List (Query R) → (Nat → R) × R × R
  | st, [] => st
  | (cf, v, p), q :: qs => foldLoop lam
      (addTerms p cf q.terms, CommRingOps.add v (CommRingOps.mul p q.value), CommRingOps.mul p lam) qs

/-- The claim on the bank `fold_bank_queries` makes, slot by slot: each slot below `numSlots`
whose coefficient is not zero, with that coefficient, and the folded value. -/
def foldClaim [DecidableEq R] (lam : R) (numSlots : Nat) (qs : List (Query R)) : Query R :=
  let st := foldLoop lam (fun _ => CommRingOps.zero, CommRingOps.zero, CommRingOps.one) qs
  ⟨((List.range numSlots).filter (fun s => st.1 s ≠ CommRingOps.zero)).map (fun s => (s, st.1 s)),
    st.2.1⟩

/-- The terms of one slot as `fold_bank_queries` pushes them: the bank words at `idx base`,
`idx (base + 1)`, .. (`ReservedLayout::bank_word_index(5 slot + limb)`), with the weights
`w`, `w y`, `w y^2`, .. (`w = w.mul_y()`). -/
def limbTerms (idx : Nat → Nat) (y : R) : Nat → R → Nat → List (Nat × R)
  | _, _, 0 => []
  | base, w, k + 1 => (idx base, w) :: limbTerms idx y (base + 1) (CommRingOps.mul w y) k

/-- A slot of `GF(2^320)` from its words: `sum_l y^l word_(base + l)` (`BinExt` limb `l` is the
coefficient of `y^l`; `fill_committed_table` writes limb `l` of slot `s` at
`bank_word_index(5 s + l)`). -/
def packed (idx : Nat → Nat) (y : R) (words : Nat → R) : Nat → Nat → R
  | _, 0 => CommRingOps.zero
  | base, k + 1 => CommRingOps.add (words (idx base)) (CommRingOps.mul y (packed idx y words (base + 1) k))

/-- The word claim the opening is asked to check: every term of `foldClaim`, spread over the
slot's five words. -/
def wordClaim [DecidableEq R] (idx : Nat → Nat) (y lam : R) (numSlots : Nat) (qs : List (Query R)) :
    Query R :=
  let c := foldClaim lam numSlots qs
  ⟨c.terms.flatMap (fun t => limbTerms idx y (5 * t.1) t.2 5), c.value⟩

end Claim

section ClaimProofs

open CommRingOps LawfulCommRing

/-- The linear form of a list of terms. -/
def formOf (ts : List (Nat × R)) (bank : Nat → R) : R :=
  ts.foldr (fun t acc => add (mul t.2 (bank t.1)) acc) zero

theorem form_eq (q : Query R) (bank : Nat → R) : q.form bank = formOf q.terms bank := rfl

theorem formOf_append (a b : List (Nat × R)) (bank : Nat → R) :
    formOf (a ++ b) bank = add (formOf a bank) (formOf b bank) := by
  induction a with
  | nil => simp only [formOf, List.nil_append, List.foldr_nil, zero_add]
  | cons t a ih =>
    simp only [formOf, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, add_assoc]

/-- The form of the slots `L` with coefficients `cf`. -/
def slotForm (L : List Nat) (cf bank : Nat → R) : R := formOf (L.map (fun s => (s, cf s))) bank

theorem slotForm_filter [DecidableEq R] (L : List Nat) (cf bank : Nat → R) :
    formOf ((L.filter (fun s => cf s ≠ zero)).map (fun s => (s, cf s))) bank = slotForm L cf bank := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    unfold slotForm at ih ⊢
    by_cases hs : cf s = zero
    · simp only [List.filter_cons, hs, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, formOf, List.foldr_cons]
      simp only [formOf] at ih
      rw [ih, zero_mul, zero_add]
    · simp only [List.filter_cons, hs, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
        List.map_cons, formOf, List.foldr_cons]
      simp only [formOf] at ih
      rw [ih]

/-- One update of one slot `k` in `L` (no repeats): the form gains `x * bank k`. -/
theorem slotForm_update (L : List Nat) (hL : L.Nodup) (cf bank : Nat → R) (k : Nat) (hk : k ∈ L)
    (x : R) :
    slotForm L (fun s => if s = k then add (cf s) x else cf s) bank
      = add (slotForm L cf bank) (mul x (bank k)) := by
  induction L with
  | nil => cases hk
  | cons s L ih =>
    have hnd := List.nodup_cons.mp hL
    simp only [slotForm, List.map_cons, formOf, List.foldr_cons] at ih ⊢
    by_cases hs : s = k
    · subst hs
      have hrest : (L.map (fun s' => (s', if s' = s then add (cf s') x else cf s'))) =
          L.map (fun s' => (s', cf s')) := by
        apply List.map_congr_left
        intro s' hs'
        have : s' ≠ s := fun h => hnd.1 (h ▸ hs')
        simp only [this, ↓reduceIte]
      simp only [↓reduceIte]
      rw [hrest, right_distrib, add_assoc, add_comm (mul x (bank s)), ← add_assoc]
    · have hk' : k ∈ L := by
        rcases List.mem_cons.mp hk with h | h
        · exact absurd h.symm hs
        · exact h
      simp only [hs, ↓reduceIte]
      rw [ih hnd.2 hk', add_assoc]

theorem slotForm_addTerms (N : Nat) (p : R) (bank : Nat → R) :
    ∀ (ts : List (Nat × R)) (cf : Nat → R), (∀ t ∈ ts, t.1 < N) →
      slotForm (List.range N) (addTerms p cf ts) bank
        = add (slotForm (List.range N) cf bank) (mul p (formOf ts bank))
  | [], cf, _ => by simp only [addTerms, formOf, List.foldr_nil, mul_zero, add_zero]
  | t :: ts, cf, h => by
    simp only [addTerms]
    rw [slotForm_addTerms N p bank ts _ (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')),
      slotForm_update _ List.nodup_range cf bank t.1 (List.mem_range.mpr (h t (List.mem_cons_self ..)))]
    simp only [formOf, List.foldr_cons]
    rw [left_distrib, mul_assoc, add_assoc]

/-- The loop's invariant: the claim's residual from a state is that state's residual plus `pow`
times the folded residual of the queries still to come. -/
theorem foldLoop_residual (N : Nat) (lam : R) (bank : Nat → R) :
    ∀ (qs : List (Query R)) (cf : Nat → R) (v p : R), (∀ q ∈ qs, ∀ t ∈ q.terms, t.1 < N) →
      sub (slotForm (List.range N) (foldLoop lam (cf, v, p) qs).1 bank) (foldLoop lam (cf, v, p) qs).2.1
        = add (sub (slotForm (List.range N) cf bank) v) (mul p (folded qs bank lam))
  | [], cf, v, p, _ => by
    simp only [foldLoop, folded, List.map_nil, UniPoly.eval, UniPoly.evalCoeffs, mul_zero, add_zero]
  | q :: qs, cf, v, p, h => by
    simp only [foldLoop]
    rw [foldLoop_residual N lam bank qs _ _ _ (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')),
      slotForm_addTerms N p bank q.terms cf (h q (List.mem_cons_self ..))]
    simp only [folded, List.map_cons, UniPoly.eval, UniPoly.evalCoeffs, Query.residual, form_eq]
    rw [← add_sub_sub_comm, ← mul_sub, add_assoc, mul_assoc, ← left_distrib]

/-- **The claim is the fold.** When every term names a slot below `numSlots` (`fold_bank_queries`
returns an error otherwise), the residual of the claim it returns, `sum_s coeff_s bank_s - value`,
is the folded residual `sum_i lambda^i (form_i(bank) - value_i)`. -/
theorem foldClaim_residual [DecidableEq R] (lam : R) (numSlots : Nat) (qs : List (Query R))
    (h : ∀ q ∈ qs, ∀ t ∈ q.terms, t.1 < numSlots) (bank : Nat → R) :
    (foldClaim lam numSlots qs).residual bank = folded qs bank lam := by
  have := foldLoop_residual numSlots lam bank qs (fun _ => zero) zero one h
  simp only [Query.residual, foldClaim, form_eq]
  rw [slotForm_filter, this]
  have hz : slotForm (List.range numSlots) (fun _ => (zero : R)) bank = zero := by
    unfold slotForm formOf
    generalize List.range numSlots = L
    induction L with
    | nil => rfl
    | cons s L ih => simp only [List.map_cons, List.foldr_cons, zero_mul, zero_add]; exact ih
  rw [hz, sub_zero, zero_add, one_mul]

theorem formOf_limbTerms (idx : Nat → Nat) (y : R) (words : Nat → R) :
    ∀ (k base : Nat) (w : R), formOf (limbTerms idx y base w k) words = mul w (packed idx y words base k)
  | 0, _, w => by simp only [limbTerms, packed, formOf, List.foldr_nil, mul_zero]
  | k + 1, base, w => by
    have ih := formOf_limbTerms idx y words k (base + 1) (mul w y)
    simp only [formOf] at ih
    simp only [limbTerms, packed, formOf, List.foldr_cons]
    rw [ih, left_distrib, mul_assoc]

/-- The five words of each slot read back the slot: the claim on the words has the form of the
slot claim on the packed bank. -/
theorem formOf_spread (idx : Nat → Nat) (y : R) (words : Nat → R) :
    ∀ ts : List (Nat × R),
      formOf (ts.flatMap (fun t => limbTerms idx y (5 * t.1) t.2 5)) words
        = formOf ts (fun s => packed idx y words (5 * s) 5)
  | [] => rfl
  | t :: ts => by
    rw [List.flatMap_cons, formOf_append, formOf_spread idx y words ts, formOf_limbTerms]
    rfl

/-- **The word claim is the fold.** The claim `fold_bank_queries` hands the opening, on the
committed words, has the folded residual of the queries on the bank those words pack. -/
theorem wordClaim_residual [DecidableEq R] (idx : Nat → Nat) (y lam : R) (numSlots : Nat)
    (qs : List (Query R)) (h : ∀ q ∈ qs, ∀ t ∈ q.terms, t.1 < numSlots) (words : Nat → R) :
    (wordClaim idx y lam numSlots qs).residual words
      = folded qs (fun s => packed idx y words (5 * s) 5) lam := by
  rw [← foldClaim_residual lam numSlots qs h]
  simp only [Query.residual, wordClaim, form_eq, formOf_spread]

end ClaimProofs

/-- **Soundness of the word claim.** When some query fails on the bank the committed words pack,
the word claim `fold_bank_queries` returns holds for at most `n - 1` of any list of distinct
challenges. Hypothesis `h`: every term names a slot below `numSlots`, which `fold_bank_queries`
checks (it returns `ZkSlabError::Masks` otherwise). -/
theorem wordClaim_sound [DecidableEq R] (idx : Nat → Nat) (y : R) (numSlots : Nat)
    (qs : List (Query R)) (h : ∀ q ∈ qs, ∀ t ∈ q.terms, t.1 < numSlots) (words : Nat → R)
    (hfail : ∃ q ∈ qs, q.residual (fun s => packed idx y words (5 * s) 5) ≠ CommRingOps.zero)
    (S : List R) (hS : S.Nodup) :
    (S.filter fun lam => decide ((wordClaim idx y lam numSlots qs).residual words = CommRingOps.zero)).length
      ≤ qs.length - 1 := by
  have hc : ∀ lam, (wordClaim idx y lam numSlots qs).residual words
      = folded qs (fun s => packed idx y words (5 * s) 5) lam :=
    fun lam => wordClaim_residual idx y lam numSlots qs h words
  simp only [hc]
  exact fold_sound qs _ hfail S hS

/-- Two queries that both fail (residuals `1` and `-1` over `F_(2^61-1)`, one slot) whose folded
claim holds at `λ = 1`: a failing bank can pass at a challenge, and `fold_sound` bounds how many. -/
example :
    let qs : List (Query Fp61) := [⟨[(0, CommRingOps.one)], CommRingOps.zero⟩,
      ⟨[(0, CommRingOps.one)], CommRingOps.add CommRingOps.one CommRingOps.one⟩]
    let bank : Nat → Fp61 := fun _ => CommRingOps.one
    (∀ q ∈ qs, q.residual bank ≠ CommRingOps.zero) ∧
      folded qs bank CommRingOps.one = CommRingOps.zero := by
  decide

/-- `foldClaim` on two queries, the second naming one slot twice, over `F_(2^61-1)`: the
claim's residual is the folded residual at `λ = 2`, and both are not zero. -/
example :
    let two : Fp61 := CommRingOps.add CommRingOps.one CommRingOps.one
    let qs : List (Query Fp61) := [⟨[(0, CommRingOps.one), (1, two)], two⟩,
      ⟨[(1, CommRingOps.one), (1, CommRingOps.one)], CommRingOps.one⟩]
    let bank : Nat → Fp61 := fun s => if s = 0 then two else CommRingOps.one
    (foldClaim two 2 qs).residual bank = folded qs bank two ∧
      folded qs bank two ≠ CommRingOps.zero := by
  decide

#assert_std_axioms evalCoeffs_eq_zero_of_all folded_of_all fold_sound
#assert_std_axioms formOf_append slotForm_filter slotForm_update slotForm_addTerms foldLoop_residual
#assert_std_axioms foldClaim_residual formOf_limbTerms formOf_spread wordClaim_residual wordClaim_sound

end Dsig.Crypto.BankFold
