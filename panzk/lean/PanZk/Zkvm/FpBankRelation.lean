import PanZk.Zkvm.FpPcs
import Dsig.Spine.Batch
import Dsig.Tactics.FieldAlg
import Dsig.Tactics.StdAxioms

/-! # What a parent must enforce about a hiding child's mask bank

A hiding SemVM child commits one pad per mask slot. Each check of each
coprocessor run of the child's verifier becomes a *query*: slot coefficients
`a` and a public value `b`, computed from the transcript, with the check
holding exactly when `Σ_s pad s · a s = b`. The native verifier folds all
queries with powers of one challenge `λ` and the opening proves the single
folded equation.

A parent that verifies the child inside its own proof receives a claimed
coefficient vector and value as advice, and its opening check establishes
`Opened pads A B` for that advice. This file states, over any field and any
list of queries:

* `derived_fold_forces_queries`: if the parent derives the *whole* vector and
  the value from the queries, an opening leaves at most `|queries| - 1`
  challenges at which some query can fail;
* `unpinned_slot_admits_any_value`: if the parent leaves one slot with a
  nonzero pad underived, the opening equation can be met for every claimed
  value, whatever the queries are.

`pinnedSlots` lists the slots the registered q22 book compares with the
transcript today (`FpBank.checkSchedule` and `FpPcs.batchTail`): the last two
slots of each product-bearing run and the `2 · bits` claim-batch pads. The
closing `#guard` counts them for the first registered grammar.

Scope. The queries here are an abstract list. No theorem in this file relates
`foldCoeff` to `dsig_slab::zk::fold_bank_queries` or to an emitted region; the
file fixes the relation a book has to enforce and what follows from enforcing
part of it. -/

namespace PanZk.Zkvm.FpBankRelation

open Dsig.Piop Dsig.Spine Dsig.Crypto.RingSwitchSubfield CommRingOps LawfulCommRing

set_option autoImplicit false

variable {R : Type}

/-- Slot coefficients and the public value of one check. -/
abbrev Query (R : Type) := (Nat → R) × R

/-- `Σ_{s < n} pad s · a s`. -/
def dot [LawfulIntegralDomain R] (n : Nat) (pads a : Nat → R) : R :=
  rsum n (fun s => mul (pads s) (a s))

/-- The check a query stands for, on the committed pads. -/
def Query.Holds [LawfulIntegralDomain R] (n : Nat) (pads : Nat → R) (q : Query R) : Prop :=
  dot n pads q.1 = q.2

/-- The folded coefficient of slot `s`: `Σ_i λ^i a_i s`. -/
def foldCoeff [LawfulIntegralDomain R] (lam : R) (qs : List (Query R)) (s : Nat) : R :=
  rlc lam (qs.map fun q => q.1 s)

/-- The folded value: `Σ_i λ^i b_i`. -/
def foldValue [LawfulIntegralDomain R] (lam : R) (qs : List (Query R)) : R :=
  rlc lam (qs.map Prod.snd)

/-- What a sound opening of the word query `(A, B)` establishes. -/
def Opened [LawfulIntegralDomain R] (n : Nat) (pads A : Nat → R) (B : R) : Prop :=
  dot n pads A = B

/-- Folding the coefficients and then contracting with the pads is folding
the contracted queries. -/
theorem dot_fold [LawfulIntegralDomain R] (n : Nat) (pads : Nat → R) (lam : R)
    (qs : List (Query R)) :
    dot n pads (foldCoeff lam qs) = rlc lam (qs.map fun q => dot n pads q.1) := by
  have h := rlc_rsum_scale lam n pads (qs.map Prod.fst)
  simpa only [dot, foldCoeff, List.map_map, Function.comp_def] using h.symm

private theorem subCoeffs_map [LawfulIntegralDomain R] (f g : Query R → R) :
    ∀ qs : List (Query R),
      UniPoly.subCoeffs (qs.map f) (qs.map g) = qs.map fun q => sub (f q) (g q)
  | [] => rfl
  | q :: qs => by
    simp only [List.map_cons, UniPoly.subCoeffs, subCoeffs_map f g qs]

/-- The polynomial in `λ` whose coefficients are the defects of the queries. -/
def defect [LawfulIntegralDomain R] (n : Nat) (pads : Nat → R) (qs : List (Query R)) : UniPoly R :=
  ⟨qs.map fun q => sub (dot n pads q.1) q.2⟩

/-- The folded equation holds at `λ` exactly when `λ` is a root of the defect
polynomial. -/
theorem opened_fold_iff [LawfulIntegralDomain R] (n : Nat) (pads : Nat → R) (lam : R)
    (qs : List (Query R)) :
    Opened n pads (foldCoeff lam qs) (foldValue lam qs) ↔
      (defect n pads qs).eval lam = zero := by
  have heval : (defect n pads qs).eval lam =
      sub (rlc lam (qs.map fun q => dot n pads q.1)) (rlc lam (qs.map Prod.snd)) := by
    unfold defect UniPoly.eval
    rw [← subCoeffs_map (fun q => dot n pads q.1) Prod.snd qs, UniPoly.evalCoeffs_sub]
    rfl
  rw [heval, LawfulIntegralDomain.sub_eq_zero_iff, ← dot_fold]
  rfl

/-- **Deriving the whole query suffices.** If some check of the child fails
on the committed pads, then among any set `S` of distinct challenges at most
`|queries| - 1` let the folded equation hold. The hypothesis is about the
pads alone. Nothing is assumed about the opening or the prover. -/
theorem derived_fold_forces_queries [LawfulIntegralDomain R] [DecidableEq R]
    (n : Nat) (pads : Nat → R) (qs : List (Query R)) (S : List R) (hS : S.Nodup)
    (hbad : ∃ q ∈ qs, ¬ q.Holds n pads) :
    (S.filter fun lam =>
      decide (dot n pads (foldCoeff lam qs) = foldValue lam qs)).length ≤ qs.length - 1 := by
  obtain ⟨q, hq, hfail⟩ := hbad
  have hpos : 0 < qs.length := List.length_pos_of_mem hq
  have hfilter : (S.filter fun lam =>
        decide (dot n pads (foldCoeff lam qs) = foldValue lam qs)) =
      S.filter fun lam => decide ((defect n pads qs).eval lam = zero) := by
    refine List.filter_congr fun lam _ => ?_
    exact decide_eq_decide.mpr (opened_fold_iff n pads lam qs)
  rw [hfilter]
  refine schwartzZippel_roots_le_deg (qs.length - 1) (defect n pads qs) S hS ?_ ?_
  · simp only [defect, List.length_map]
    omega
  · refine ⟨sub (dot n pads q.1) q.2, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
    intro hz
    exact hfail ((LawfulIntegralDomain.sub_eq_zero_iff _ _).mp hz)

private theorem rsum_update [LawfulIntegralDomain R] (f : Nat → R) (s : Nat) (d : R) :
    ∀ n, s < n →
      rsum n (fun t => if t = s then add (f t) d else f t) = add (rsum n f) d
  | 0, h => absurd h (Nat.not_lt_zero s)
  | n + 1, h => by
    show add (rsum n (fun t => if t = s then add (f t) d else f t))
        (if n = s then add (f n) d else f n) = add (add (rsum n f) (f n)) d
    by_cases hn : n = s
    · have hlow : rsum n (fun t => if t = s then add (f t) d else f t) = rsum n f :=
        rsum_congr n _ _ fun i hi => by
          have hne : i ≠ s := by omega
          simp [hne]
      rw [hlow]
      simp only [hn, ↓reduceIte]
      field_alg
    · have hlt : s < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (fun e => hn e.symm)
      rw [rsum_update f s d n hlt]
      simp only [hn, ↓reduceIte]
      field_alg

/-- **Leaving one slot underived leaves the value free.** Take any
coefficient vector `A` (for instance the true fold), a slot `s` with a
nonzero pad, and any value `B`. Some vector that agrees with `A` at every
other slot opens to `B`. -/
theorem unpinned_slot_admits_any_value [LawfulField R]
    (n : Nat) (pads A : Nat → R) (s : Nat) (hs : s < n) (hpad : pads s ≠ zero) (B : R) :
    ∃ A' : Nat → R, (∀ t, t ≠ s → A' t = A t) ∧ Opened n pads A' B := by
  let d : R := mul (LawfulField.inv (pads s)) (sub B (dot n pads A))
  refine ⟨fun t => if t = s then add (A t) d else A t, fun t ht => by simp [ht], ?_⟩
  have hterm : ∀ t, mul (pads t) (if t = s then add (A t) d else A t) =
      if t = s then add (mul (pads t) (A t)) (mul (pads s) d) else mul (pads t) (A t) := by
    intro t
    by_cases ht : t = s <;> simp [ht, left_distrib]
  have hsum : dot n pads (fun t => if t = s then add (A t) d else A t) =
      add (dot n pads A) (mul (pads s) d) := by
    unfold dot
    rw [show (fun t => mul (pads t) (if t = s then add (A t) d else A t)) =
        fun t => if t = s then add (mul (pads t) (A t)) (mul (pads s) d)
          else mul (pads t) (A t) from funext hterm]
    exact rsum_update (fun t => mul (pads t) (A t)) s (mul (pads s) d) n hs
  have hcancel : mul (pads s) d = sub B (dot n pads A) := by
    show mul (pads s) (mul (LawfulField.inv (pads s)) (sub B (dot n pads A))) = _
    rw [← mul_assoc, LawfulField.mul_inv_cancel (pads s) hpad, one_mul]
  show dot n pads _ = B
  rw [hsum, hcancel]
  exact add_sub_cancel_left (dot n pads A) B

/-- The slots whose coefficient the registered parallel book compares with a
value it computes from the transcript: for each product-bearing run its
final opens and ties pair (`FpBank.checkSchedule`), and the `2 · bits`
claim-batch pads at the end of the bank (`FpPcs.batchTail`). -/
def pinnedSlots (g : FpPcs.Grammar) : List Nat :=
  let step := fun (acc : Nat × List Nat) (r : FpBank.Run) =>
    let stop := acc.1 + r.slots
    (stop, if r.products = 0 then acc.2 else acc.2 ++ [stop - 2, stop - 1])
  (g.runs.foldl step (0, [])).2 ++
    (List.range (2 * g.bits)).map (· + (g.masks - 2 * g.bits))

/-- Agreement on the pinned slots, as the registered book enforces it,
places no condition on the opened value: for every claimed value there is an
accepted vector, provided one slot outside the pinned list carries a nonzero
pad. Whether the child's queries hold does not enter. -/
theorem pinned_agreement_admits_any_value [LawfulField R]
    (g : FpPcs.Grammar) (pads A : Nat → R) (s : Nat) (hs : s < g.masks)
    (hfree : s ∉ pinnedSlots g) (hpad : pads s ≠ zero) (B : R) :
    ∃ A' : Nat → R, (∀ t ∈ pinnedSlots g, A' t = A t) ∧ Opened g.masks pads A' B := by
  obtain ⟨A', hagree, hopen⟩ := unpinned_slot_admits_any_value g.masks pads A s hs hpad B
  exact ⟨A', fun t ht => hagree t (fun e => hfree (e ▸ ht)), hopen⟩

-- The first q22 leaf's grammar as `panzk/recorded-shapes` wrote it on 24 December 2026: 60 of its 2353 slots are pinned (its regions batch,
-- which holds the entry's rows and the nine aligned-sponge companions' as regions, is its one
-- run of the word-row family with products).
-- An example of the definitions above, which any change of the leaf leaves as it is.
#guard (FpPcs.grammar "22 190\n1 137 14 14 2 2\n2 40 1 1 2 5\n2 45 1 1 2 5\n3 104 17 9 3 2\n3 44 3 3 3 2\n3 42 3 3 3 2\n4 79 2 2 4 1\n5 1084 12 2 29 8\n7 519 0 13 13 1\n8 56 0 2 3 59\n").map
    (fun g => ((pinnedSlots g).length, g.masks)) == some (60, 2353)

#assert_std_axioms dot_fold opened_fold_iff derived_fold_forces_queries
#assert_std_axioms unpinned_slot_admits_any_value pinned_agreement_admits_any_value

end PanZk.Zkvm.FpBankRelation
