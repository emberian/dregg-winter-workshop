import Dsig.Spine.OpeningFs
import Dsig.ConcreteSecurity.BinPcsLevels
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.OpeningLevels` — the opening with a rate per level, round by round

**Status: archived on purpose (ember, 2026-12-17). Keep; do not purge.** Nothing in the prover or
verifier calls this construction, and that is intended: it is an opening with a rate per level, an
interesting construction we want to analyse over time, not now. It was worked out, stated and priced
on 2026-12-17: sound with the boundary link described here; a gain of 0 to 7% on the bytes-and-time
score against the single-rate rows (`docs/notes/hyperparameters.md`, per-level rates), which did not
justify a second opening path in Rust. A zero-caller research module is not dead code in this
repository: leave it building, and extend it when the question is reopened.

The shape, the per-round errors and the accounting are in `Dsig.ConcreteSecurity.BinPcsLevels`
(its module docs give the protocol: segments of one rate each, and between two segments a new
oracle, an out-of-domain point, the earlier segment's query round, whose folded values become
constraints on the new polynomial, and a combination coin). This module states what each round
needs and proves what follows.

**Rounds of one segment.** A segment is a single-rate `BinPcs` opening of its own row, so its fold
rounds and its query round are `OpeningRounds.FoldRoundSound` and `QueryRoundSound` at the segment's
shape, with `foldN` of that shape as the numerators. For a segment before the last, the final
polynomial of those statements is the coefficient list of the new oracle's list member that matches
the out-of-domain answer, and the query check is that this member meets the folded values at the
query points. `level_of_rounds` turns them, segment by segment, into `[CWYZ26]`'s union form
(`OpeningRounds.CWYZ26_of_rounds`); `foldNums_sum` sums the numerators of every segment to at most
the segments' `mcaNum`s.

**The new rounds, proved.**

* `ood_collisions_le`: for list members that are pairwise different polynomials of degree at most
  `d`, at most `C(l, 2) · d` points of the field make two of them agree (`length_pairs`);
  `ood_unique`: off those points, at most one member matches any answer. This is the
  out-of-domain round's error `oodErr` (charged at `l^2 · d`).
* `combine_roots_le`: two claim lists of length `t + 2` (the running claim, the out-of-domain answer
  and `t` folded values) that differ are combined by `Σ γ^i` into equal values at at most `t + 1`
  coins `γ`. This is the combination round's error `combErr` per list member.

**One segment is the opening of today.** `errs_single`: the per-round errors of a one-segment row
are `OpeningFs.errOf` of that row, round for round; `fsBound_single`: the per-level Fiat–Shamir
bound `levelFsBound` of a one-segment row is `OpeningFs.fsBound`.

What is assumed, and who discharges it: `FoldRoundSound` and `QueryRoundSound` at each segment's
shape (`[CWYZ26]` Theorem 4.10 per fold at that segment's code, and the agreement-set bound behind
(4.13) at that segment's rate; not in the tree, as for the single-rate opening), and that the fold
carries the boundary's evaluation constraints (`[CWYZ26]` Theorem 5.1, linear claims; the per-level
sum-check weight is the ring switch's plus `γ`-combined eq-weights at `(Ŵ_i(z))_i`). The per-level
oracle verifier and its state function (the analogue of `OpeningIop` and `OpeningFs.openStateFs`)
are not written: no prover or verifier of this protocol exists yet.
-/

namespace Dsig.Spine.OpeningLevels

set_option autoImplicit false
set_option exponentiation.threshold 1024

open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.Spine Dsig.Spine.OpeningRbr Dsig.Spine.OpeningRounds
open Dsig.Piop.Twist (degSum)
open Dsig.ConcreteSecurity (Frac)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.ConcreteSecurity.BinPcsLevels

abbrev E := BinExt320

/-! ## The out-of-domain round -/

/-- The unordered pairs of a list, each once, earlier member first. -/
def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | u :: us => us.map (u, ·) ++ pairs us

theorem length_pairs {α : Type} : ∀ us : List α, (pairs us).length * 2 = us.length * (us.length - 1)
  | [] => rfl
  | u :: us => by
    have ih := length_pairs us
    simp only [pairs, List.length_append, List.length_map, List.length_cons, Nat.add_sub_cancel]
    cases us with
    | nil => simp [pairs]
    | cons v vs =>
      simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [Nat.add_mul, ih]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega

theorem evalCoeffs_zero_of_all_zero (x : E) :
    ∀ cs : List E, (∀ c ∈ cs, c = zero) → UniPoly.evalCoeffs cs x = zero :=
  fun cs h => UniPoly.evalCoeffs_eq_zero_of_all_zero x cs h

/-- Two polynomials of at most `d + 1` coefficients that differ somewhere agree at at most `d` points
of a list without repeats. -/
theorem agree_le (S : List E) (hS : S.Nodup) (d : Nat) (u v : UniPoly E)
    (hu : u.coeffs.length ≤ d + 1) (hv : v.coeffs.length ≤ d + 1) (hne : ∃ x, u.eval x ≠ v.eval x) :
    (S.filter fun z => decide (u.eval z = v.eval z)).length ≤ d := by
  have hlen : (u.sub v).coeffs.length ≤ d + 1 := by
    have := UniPoly.subCoeffs_length_le u.coeffs v.coeffs
    show (UniPoly.subCoeffs u.coeffs v.coeffs).length ≤ d + 1
    omega
  have hnz : ∃ c ∈ (u.sub v).coeffs, c ≠ zero := by
    cases hb : (u.sub v).coeffs.all (fun c => decide (c = zero)) with
    | false => exact exists_ne_zero_of_all_false _ hb
    | true =>
      exfalso
      obtain ⟨x, hx⟩ := hne
      apply hx
      apply LawfulCommRing.eq_of_sub_eq_zero
      rw [← UniPoly.eval_sub]
      exact UniPoly.evalCoeffs_eq_zero_of_all_zero x _
        (fun c hc => of_decide_eq_true (List.all_eq_true.mp hb c hc))
  have hroots := schwartzZippel_roots_le_deg d (u.sub v) S hS hlen hnz
  refine Nat.le_trans (Nat.le_of_eq ?_) hroots
  congr 1
  exact List.filter_congr fun z _ => by
    rw [UniPoly.eval_sub]
    exact decide_eq_decide.mpr (LawfulIntegralDomain.sub_eq_zero_iff _ _).symm

/-- **The out-of-domain point.** For list members that pairwise differ as functions, each with at
most `d + 1` coefficients, at most `C(l, 2) · d` points of `S` make two members agree. -/
theorem ood_collisions_le (S : List E) (hS : S.Nodup) (d : Nat) (us : List (UniPoly E))
    (hlen : ∀ u ∈ us, u.coeffs.length ≤ d + 1)
    (hdist : ∀ p ∈ pairs us, ∃ x, p.1.eval x ≠ p.2.eval x) :
    (S.filter fun z => (pairs us).any fun p => decide (p.1.eval z = p.2.eval z)).length ≤
      (pairs us).length * d := by
  have h := length_filter_any_mul_le S (pairs us) (fun p z => decide (p.1.eval z = p.2.eval z)) 1 d
    (fun p hp => by
      rw [Nat.mul_one]
      have hmem : p.1 ∈ us ∧ p.2 ∈ us := pairs_mem us p hp
      exact agree_le S hS d p.1 p.2 (hlen _ hmem.1) (hlen _ hmem.2) (hdist p hp))
  rwa [Nat.mul_one] at h
where
  pairs_mem : ∀ (us : List (UniPoly E)) (p : UniPoly E × UniPoly E), p ∈ pairs us → p.1 ∈ us ∧ p.2 ∈ us
    | [], _, h => by simp [pairs] at h
    | u :: us, p, h => by
      simp only [pairs, List.mem_append, List.mem_map] at h
      rcases h with ⟨v, hv, rfl⟩ | h
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hv⟩
      · have := pairs_mem us p h
        exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩

/-- **Off a collision, at most one member matches the answer.** If no two members agree at `z`,
at most one of them takes the value `β` there. -/
theorem ood_unique (z β : E) : ∀ (us : List (UniPoly E)),
    (∀ p ∈ pairs us, p.1.eval z ≠ p.2.eval z) → (us.filter fun u => decide (u.eval z = β)).length ≤ 1
  | [], _ => by simp
  | u :: us, h => by
    have hrest : ∀ p ∈ pairs us, p.1.eval z ≠ p.2.eval z := fun p hp =>
      h p (by simp only [pairs, List.mem_append]; exact Or.inr hp)
    have ih := ood_unique z β us hrest
    rw [List.filter_cons]
    by_cases hu : u.eval z = β
    · have hnone : us.filter (fun v => decide (v.eval z = β)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun v hv hvb => ?_
        have hp : (u, v) ∈ pairs (u :: us) := by
          simp only [pairs, List.mem_append, List.mem_map]
          exact Or.inl ⟨v, hv, rfl⟩
        exact h (u, v) hp (by rw [hu]; exact (of_decide_eq_true hvb).symm)
      simp [hu, hnone]
    · simp [hu, ih]

/-! ## The combination coin -/

theorem eq_of_subCoeffs_all_zero : ∀ (a b : List E), a.length = b.length →
    (∀ c ∈ UniPoly.subCoeffs a b, c = zero) → a = b
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    simp only [UniPoly.subCoeffs, List.mem_cons, forall_eq_or_imp] at h
    rw [(LawfulIntegralDomain.sub_eq_zero_iff x y).mp h.1,
      eq_of_subCoeffs_all_zero xs ys (by simpa using hl) h.2]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- **The combination coin.** The running claim, the out-of-domain answer and the folded values
(`claimed`, length `t + 2`) and a list member's true values (`truth`, the same length) are combined
as `Σ γ^i ·`; if they differ, the combined values agree at at most `t + 1` coins of `S`. -/
theorem combine_roots_le (S : List E) (hS : S.Nodup) (claimed truth : List E)
    (hl : claimed.length = truth.length) (hne : claimed ≠ truth) :
    (S.filter fun γ => decide ((⟨claimed⟩ : UniPoly E).eval γ = (⟨truth⟩ : UniPoly E).eval γ)).length ≤
      claimed.length - 1 := by
  have hlen : (UniPoly.sub ⟨claimed⟩ ⟨truth⟩ : UniPoly E).coeffs.length ≤ (claimed.length - 1) + 1 := by
    have := UniPoly.subCoeffs_length_le claimed truth
    show (UniPoly.subCoeffs claimed truth).length ≤ _
    cases claimed with
    | nil => exact absurd (List.length_eq_zero_iff.mp hl.symm).symm hne
    | cons _ _ => simp only [List.length_cons] at this hl ⊢; omega
  have hnz : ∃ c ∈ (UniPoly.sub ⟨claimed⟩ ⟨truth⟩ : UniPoly E).coeffs, c ≠ zero := by
    cases hb : (UniPoly.sub ⟨claimed⟩ ⟨truth⟩ : UniPoly E).coeffs.all (fun c => decide (c = zero)) with
    | false => exact exists_ne_zero_of_all_false _ hb
    | true =>
      exact absurd (eq_of_subCoeffs_all_zero claimed truth hl
        (fun c hc => of_decide_eq_true (List.all_eq_true.mp hb c hc))) hne
  refine Nat.le_trans (Nat.le_of_eq ?_) (schwartzZippel_roots_le_deg _ _ S hS hlen hnz)
  congr 1
  exact List.filter_congr fun z _ => by
    rw [UniPoly.eval_sub]
    exact decide_eq_decide.mpr (LawfulIntegralDomain.sub_eq_zero_iff _ _).symm

/-! ## Segment by segment -/

/-- **The union form at every segment, from its rounds.** For each segment `s` with the query check
`accepts s` of a fixed proof and list `trueFinals s` within the segment's list bound, sound rounds
(`FoldRoundSound` at the segment's numerators `lr.foldNums s`, `QueryRoundSound`) without a Merkle
collision give `CWYZ26_AffineBaseFoldSound` at the segment's shape (`CWYZ26_of_rounds`). -/
theorem level_of_rounds (lr : LevelRow)
    (accepts : Nat → List (E × E) → List E → List Nat → Bool)
    (trueFinals : Nat → List (List (E × E) → List E)) (merkleCollision : Prop)
    (hl : ∀ s, (trueFinals s).length ≤ (lr.segs.getD s noRow).shape.listBound)
    (h : ∀ s, ¬ merkleCollision → ∃ bad goodFib,
      FoldRoundSound (M := Unit) (lr.segs.getD s noRow).shape (lr.foldNums s) (trueFinals s)
        (fun tx fin q => accepts s (tx.map Prod.snd) fin q) bad goodFib ∧
      QueryRoundSound (lr.segs.getD s noRow).shape (trueFinals s) bad goodFib) :
    ∀ s, CWYZ26_AffineBaseFoldSound bin320 (lr.segs.getD s noRow).shape (accepts s) (trueFinals s) merkleCollision :=
  fun s => CWYZ26_of_rounds _ (accepts s) (trueFinals s) merkleCollision (hl s) (h s)

/-- `Σ_s` over a list of rows. -/
def sumRows (f : Row → Nat) (rs : List Row) : Nat := (rs.map f).sum

/-- **The per-round numerators of every segment sum to at most the segments' `mcaNum`s.** -/
theorem foldNums_sum (lr : LevelRow) :
    ((List.range lr.segs.length).map fun s =>
        degSum (lr.foldNums s) 0 (lr.segs.getD s noRow).shape.totalFolds).sum ≤
      ((List.range lr.segs.length).map fun s => (lr.segs.getD s noRow).shape.mcaNum).sum := by
  generalize List.range lr.segs.length = ss
  induction ss with
  | nil => exact Nat.le_refl _
  | cons s ss ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (foldN_sum _) ih

/-! ## One segment is the opening of today -/

theorem map_range_congr {β : Type} (n : Nat) (f g : Nat → β) (h : ∀ i, i < n → f i = g i) :
    (List.range n).map f = (List.range n).map g :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

/-- **The per-round errors of a one-segment row are the single-rate ones**, round for round, when
its final variables are at most its word variables (`Row.shapeOk` gives it). -/
theorem errs_single (r : Row) (N : Nat → Nat) (hf : r.finalVars ≤ r.shape.wordVars) :
    (⟨[r]⟩ : LevelRow).errs (fun _ => N) =
      (List.range (OpeningIop.openRounds r)).map (OpeningFs.errOf r N) := by
  have htf : BinPcsVerify.totalFolds r + r.finalVars = BinPcsVerify.wordVars r := by
    show r.shape.wordVars - r.shape.finalVars + r.finalVars = r.shape.wordVars
    show r.shape.wordVars - r.finalVars + r.finalVars = r.shape.wordVars
    omega
  have hR : OpeningIop.openRounds r =
      1 + (BinPcsVerify.totalFolds r + (r.finalVars + 1)) := by
    unfold OpeningIop.openRounds; omega
  rw [hR, List.range_add, List.range_add, List.range_succ]
  unfold LevelRow.errs
  simp only [LevelRow.head, List.headD, errsGo, List.map_append, List.map_map, List.map_cons,
    List.map_nil]
  rw [List.range_succ (n := r.finalVars)]
  simp only [List.range_zero, List.map_nil, List.nil_append, List.singleton_append, List.map_append,
    List.map_cons, List.cons.injEq, List.append_assoc]
  have hT : BinPcsVerify.totalFolds r = r.shape.totalFolds := rfl
  have hW : BinPcsVerify.wordVars r = r.shape.wordVars := rfl
  refine ⟨?_, ?_⟩
  · unfold OpeningFs.errOf; simp [ringErr, listOf]
  congr 1
  · unfold foldErrs
    refine map_range_congr _ _ _ fun j hj => ?_
    have h0 : ¬ (1 + j = 0) := by omega
    have h1 : 1 + j ≤ BinPcsVerify.totalFolds r := by omega
    simp only [Function.comp_apply, OpeningFs.errOf, h0, h1, ↓reduceIte, foldErr, listOf,
      show 1 + j - 1 = j by omega]
  congr 1
  · refine map_range_congr _ _ _ fun j hj => ?_
    have h0 : ¬ (1 + (BinPcsVerify.totalFolds r + j) = 0) := by omega
    have h1 : ¬ (1 + (BinPcsVerify.totalFolds r + j) ≤ BinPcsVerify.totalFolds r) := by omega
    have h2 : 1 + (BinPcsVerify.totalFolds r + j) ≤ BinPcsVerify.wordVars r := by omega
    simp only [Function.comp_apply, OpeningFs.errOf, h0, h1, h2, ↓reduceIte, tailErr, listOf]
  · have h0 : ¬ (1 + (BinPcsVerify.totalFolds r + r.finalVars) = 0) := by omega
    have h1 : ¬ (1 + (BinPcsVerify.totalFolds r + r.finalVars) ≤ BinPcsVerify.totalFolds r) := by omega
    have h2 : ¬ (1 + (BinPcsVerify.totalFolds r + r.finalVars) ≤ BinPcsVerify.wordVars r) := by omega
    simp only [Function.comp_apply, OpeningFs.errOf, h0, h1, h2, ↓reduceIte, queryErr]

/-- The largest of a list of errors. -/
def listMax (es : List Frac) : Frac := es.foldl Frac.max 0

theorem maxErr_eq_listMax (err : Nat → Frac) : ∀ n,
    OpeningFs.maxErr err n = listMax ((List.range n).map err)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, listMax, List.foldl_append, ← listMax,
      ← maxErr_eq_listMax err n]
    rfl

/-- The per-level rounds and verifier calls: every round of `errs`; `2^20` calls per query of
every segment, as `OpeningFs.verifierCalls` counts for one. -/
def rounds (lr : LevelRow) (N : Nat → Nat → Nat) : Nat := (lr.errs N).length
def verifierCalls (lr : LevelRow) : Nat := 2 ^ 20 * (1 + (lr.segs.map Row.queries).sum)

/-- The per-level Fiat–Shamir bound, `OpeningFs.fsBound`'s form over `errs`, at the digest width
of the first segment's target. -/
def levelFsBound (lr : LevelRow) (Q : Nat) (N : Nat → Nat → Nat) : Frac :=
  ⟨Q + rounds lr N, 1, Nat.one_pos⟩ * listMax (lr.errs N) +
    ⟨4 * (Q + verifierCalls lr) ^ 2, 2 ^ (8 * (lr.segs.headD noRow).target.digestBytes),
      Nat.two_pow_pos _⟩

/-- **A one-segment row's per-level bound is the single-rate bound.** -/
theorem fsBound_single (r : Row) (Q : Nat) (N : Nat → Nat) (hf : r.finalVars ≤ r.shape.wordVars) :
    levelFsBound ⟨[r]⟩ Q (fun _ => N) = OpeningFs.fsBound r Q (OpeningFs.errOf r N) := by
  unfold levelFsBound OpeningFs.fsBound rounds verifierCalls OpeningFs.verifierCalls
  rw [errs_single r N hf, maxErr_eq_listMax, List.length_map, List.length_range]
  simp

#assert_std_axioms length_pairs ood_collisions_le ood_unique combine_roots_le level_of_rounds
  foldNums_sum errs_single fsBound_single

end Dsig.Spine.OpeningLevels
