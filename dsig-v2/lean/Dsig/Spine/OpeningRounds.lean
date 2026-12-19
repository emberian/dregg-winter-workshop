import Dsig.Spine.OpeningRbr
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.OpeningRounds` — the opening's fold, query and ring-switch rounds, one at a time

`CWYZ26_AffineBaseFoldSound` (`Dsig.Spine.Batch`) states the folds' proximity as a union: one set
`badFold` of whole fold-coin tuples, at most `mcaNum / q^2` of them. A round-by-round argument needs
the same content per round, as a state on transcript prefixes. This module states it so, and
proves what follows from it.

* `foldN p j`: `[CWYZ26]` Theorem 4.10's numerator at fold round `j` (level `j + 1` of
  `BinPcsAffine.mcaSum`, whose sum is `mcaNum`).
* `FoldRoundSound p N trueFinals accQ bad goodFib` (**assumed**): `bad` is false on the empty
  transcript; from every prefix of fewer than `totalFolds` fold rounds on which `bad` is false,
  whatever the prover's next message, at most `N j` of the `q^2` coin pairs of round `j` make it
  true (the accounting's `N j` is `foldN p j`); and on a full fold transcript on which `bad` is
  false, an accept of the query check `accQ` with a final polynomial of the verifier's length that
  is no list member's fold has every query in `goodFib`. The messages (type `M`) are whatever the prover sends during the fold rounds
  (in the oracle protocol, the later-stage oracles), so `bad` may read the oracles committed so far
  and no later ones.
* `QueryRoundSound p trueFinals bad goodFib` (**assumed**): off `bad`, for a final polynomial that
  is no member's fold, `goodFib` is at most an `agreement / 2^20` fraction of the stage-`0` fibers.
* `foldN_sum`: the per-round numerators sum to at most `mcaNum` at every shape (a lemma about
  `mcaSum`'s fold, `foldl_opt_sum`, not an evaluation of a row).
* `CWYZ26_of_rounds`: the two, at the numerators `foldN`, for the query check of a fixed proof,
  imply `CWYZ26_AffineBaseFoldSound` (with `badFold` the fold tuples whose transcript ends bad,
  counted by `rbr_count_adaptive`), so the union form is a consequence of the per-round form and
  the list bound.
* `FoldRoundSound_of_rejects`, `QueryRoundSound_of_rejects`: both are met by a query check that
  accepts nothing, so neither is unsatisfiable by its form.
* `ring_switch_split`: the ring switch's bad coins separate into
  `η` values (batching, at most `K - 1`) and, for each other `η`, `α` values (at most `319`); off
  both, the ring-switched claim differs from the member's true sum.

What proves the two assumptions: `[CWYZ26]` Theorem 4.10 (bound (4.13) at level `j + 1`, under the
hypotheses `Row.meets` checks) for `FoldRoundSound`'s per-round count, with `bad` the event that the
fold so far has correlated agreement without a common explainer; the link from `foldPair`,
`finalCodeword` and the query walk to the polynomial fold for its query clause and for
`QueryRoundSound` (`BinPcsVerifySound`'s module docs list the steps). Nothing in the tree
discharges them.
-/

namespace Dsig.Spine.OpeningRounds

set_option autoImplicit false

open Dsig.BinField Dsig.Piop CommRingOps Dsig.Crypto.RingSwitchSubfield
open Dsig.Spine Dsig.Spine.OpeningRbr
open Dsig.Piop.Twist (tuples rbr_count degSum length_filter_mono)
open Dsig.ConcreteSecurity (Frac words)

abbrev E := BinExt320

set_option exponentiation.threshold 1024

theorem length_coins2 : (coinPairs BinExt320.elems BinExt320.elems).length = 2 ^ 640 := by
  rw [length_coinPairs, BinExt320.length_elems, ← Nat.pow_add]

/-! ## The folds' per-round errors -/

/-- The summand of `BinPcsAffine.mcaSum` at fold round `j` (level `j + 1`). -/
def levelN (w r f c m bigD j : Nat) : Nat :=
  ((Dsig.ConcreteSecurity.BinPcsAffine.level w r f c (j + 1)).bind fun nda =>
    Dsig.ConcreteSecurity.BinPcsAffine.levelBound nda.1 nda.2.1 nda.2.2 m bigD).getD 0

/-- **Theorem 4.10's numerator at fold round `j`**: `N_{j+1}` with `ε_{j+1} ≤ N_{j+1} / q^2`, `0`
when the shape's proximity analysis fails. `BinPcsAffine.mcaSum` adds these over the fold rounds
when every level's bound exists; `mcaNum` is that sum. The round hypotheses below take the per-round
numerators `N` as a parameter, this is the instance the accounting charges. -/
def foldN (p : BinPcsShape) (j : Nat) : Nat :=
  if p.proximity.isSome then levelN p.wordVars p.logInvRate p.finalVars p.agreement p.mcaM p.mcaD j
  else 0

/-- `Σ_{i < n+1} f (s + i)` splits off its last term. -/
theorem degSum_snoc (f : Nat → Nat) : ∀ (s n : Nat), degSum f s (n + 1) = degSum f s n + f (s + n)
  | s, 0 => by simp [degSum]
  | s, n + 1 => by
    rw [degSum, degSum_snoc f (s + 1) n, degSum, show s + 1 + n = s + (n + 1) by omega]
    omega

/-- A left fold that adds a term per index while every term exists, and gives up otherwise, sums
the terms: the shape of `BinPcsAffine.mcaSum`. -/
theorem foldl_opt_sum (step : Option Nat → Nat → Option Nat) (g : Nat → Nat)
    (hnone : ∀ i, step none i = none) (hsome : ∀ s i v, step (some s) i = some v → v = s + g i) :
    ∀ (n s0 s : Nat), (List.range n).foldl step (some s0) = some s → s = s0 + degSum g 0 n
  | 0, s0, s, h => by
    simp only [List.range_zero, List.foldl_nil, Option.some.injEq] at h
    simp [h, degSum]
  | n + 1, s0, s, h => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    cases hf : (List.range n).foldl step (some s0) with
    | none => rw [hf, hnone] at h; cases h
    | some s' =>
      rw [hf] at h
      rw [hsome s' n s h, foldl_opt_sum step g hnone hsome n s0 s' hf, degSum_snoc, Nat.zero_add,
        Nat.add_assoc]

/-- **The per-round numerators sum to `mcaNum`**, at every shape: when the proximity analysis
holds, `BinPcsAffine.mcaSum` is the sum of the levels' bounds `foldN p j` over the fold rounds;
otherwise every `foldN p j` is `0`. -/
theorem foldN_sum (p : BinPcsShape) : degSum (foldN p) 0 p.totalFolds ≤ p.mcaNum := by
  cases hp : p.proximity with
  | none =>
    have h0 : foldN p = fun _ => 0 := funext fun j => by simp [foldN, hp]
    have hz : ∀ s n, degSum (fun _ => 0) s n = 0 := fun s n => by
      induction n generalizing s with
      | zero => rfl
      | succ n ih => simp [degSum, ih]
    rw [h0, hz]
    exact Nat.zero_le _
  | some lm =>
    obtain ⟨l, mca⟩ := lm
    have hN : BinPcsShape.mcaNum p = mca := by unfold BinPcsShape.mcaNum; rw [hp]
    have hf : foldN p = levelN p.wordVars p.logInvRate p.finalVars p.agreement p.mcaM p.mcaD :=
      funext fun j => by simp [foldN, hp]
    have hm : Dsig.ConcreteSecurity.BinPcsAffine.mcaSum p.wordVars p.logInvRate p.finalVars
        p.agreement p.mcaM p.mcaD = some mca := by
      unfold BinPcsShape.proximity Dsig.ConcreteSecurity.BinPcsAffine.proximity at hp
      split at hp
      · cases hp
      · split at hp
        · rename_i hm
          simp only [Option.some.injEq, Prod.mk.injEq] at hp
          rw [hm, hp.2]
        · cases hp
    unfold Dsig.ConcreteSecurity.BinPcsAffine.mcaSum at hm
    have := foldl_opt_sum _ (levelN p.wordVars p.logInvRate p.finalVars p.agreement p.mcaM p.mcaD)
      (fun i => by simp) (fun s i v hv => by
        split at hv
        · rename_i s' n d a hs hl
          cases hs
          show v = s + ((Dsig.ConcreteSecurity.BinPcsAffine.level p.wordVars p.logInvRate p.finalVars
            p.agreement (i + 1)).bind fun nda =>
              Dsig.ConcreteSecurity.BinPcsAffine.levelBound nda.1 nda.2.1 nda.2.2 p.mcaM p.mcaD).getD 0
          rw [hl, Option.bind_some]
          cases hb : Dsig.ConcreteSecurity.BinPcsAffine.levelBound n d a p.mcaM p.mcaD with
          | none => rw [hb] at hv; cases hv
          | some b =>
            rw [hb] at hv
            simp only [Option.map_some, Option.some.injEq] at hv
            simp only [Option.getD_some]
            omega
        · cases hv)
      _ 0 mca hm
    rw [hN, hf]
    show degSum _ 0 (p.wordVars - p.finalVars) ≤ mca
    omega

/-! ## The named round hypotheses -/

/-- **Named hypothesis: the fold rounds, round by round (`[CWYZ26]` Theorem 4.10 per fold).**
For prover messages of type `M`, list members whose folds are `trueFinals`, and a query check
`accQ` on a fold transcript (its messages and coin pairs), a final polynomial and query indices:

* `bad` is false on the empty transcript;
* from every fold-transcript prefix of fewer than `totalFolds` rounds on which `bad` is false,
  whatever message the prover sends next, at most `N j` of the `q^2` coin pairs of round `j` make
  `bad` true (`FlipBound`; the accounting's `N j` is `foldN p j`);
* on a fold transcript of `totalFolds` rounds on which `bad` is false, if `accQ` accepts a final
  polynomial of `2^finalVars + 1` coefficients that is no member's fold at the transcript's coins,
  every query index is in `goodFib`.

Assumed. What would prove it: Theorem 4.10 (bound (4.13)) at level `j + 1`, with `bad` the event
that some fold so far has correlated agreement without a common explainer, and the link from the
query walk to the polynomial fold. Nothing in the tree discharges it. -/
def FoldRoundSound {M : Type} (p : BinPcsShape) (N : Nat → Nat) (trueFinals : List (List (E × E) → List E))
    (accQ : List (M × (E × E)) → List E → List Nat → Bool)
    (bad : List (M × (E × E)) → Bool) (goodFib : List (M × (E × E)) → List E → Nat → Bool) : Prop :=
  bad [] = false ∧
  FlipBound (coinPairs BinExt320.elems BinExt320.elems) bad p.totalFolds N ∧
  ∀ tx fin qIdx, tx.length = p.totalFolds → fin.length = 2 ^ p.finalVars + 1 →
    (∀ tf ∈ trueFinals, fin ≠ tf (tx.map Prod.snd)) → bad tx = false → accQ tx fin qIdx = true →
    qIdx.all (goodFib tx fin) = true

/-- **Named hypothesis: the query round's good fibers.** On a fold transcript of `totalFolds`
rounds on which `bad` is false, for a final polynomial that is no member's fold, at most an
`agreement / 2^20` fraction of the stage-`0` fibers is in `goodFib`.

Assumed. What would prove it: the agreement set of the committed word with the codewords the folds
reach (the Johnson-radius argument of `[CWYZ26]` §4 behind (4.13)), with `goodFib` the fibers whose
query walk passes. With `fiber_queries_agreement_le` it bounds the last round's flip
(`OpeningFs.query_count`). Nothing in the tree discharges it. -/
def QueryRoundSound {M : Type} (p : BinPcsShape) (trueFinals : List (List (E × E) → List E))
    (bad : List (M × (E × E)) → Bool) (goodFib : List (M × (E × E)) → List E → Nat → Bool) : Prop :=
  ∀ tx fin, tx.length = p.totalFolds → bad tx = false →
    (∀ tf ∈ trueFinals, fin ≠ tf (tx.map Prod.snd)) →
    (List.range p.numFibers).countP (goodFib tx fin) * 2 ^ 20 ≤ p.agreement * p.numFibers

/-- `FoldRoundSound` is met by a query check that accepts nothing. -/
theorem FoldRoundSound_of_rejects {M : Type} (p : BinPcsShape) (N : Nat → Nat)
    (trueFinals : List (List (E × E) → List E)) :
    FoldRoundSound (M := M) p N trueFinals (fun _ _ _ => false) (fun _ => false) (fun _ _ _ => false) := by
  refine ⟨rfl, fun _ _ _ _ => ?_, fun _ _ _ _ _ _ _ h => Bool.noConfusion h⟩
  rw [List.filter_eq_nil_iff.mpr fun _ _ h => Bool.noConfusion h]
  exact Nat.zero_le _

theorem QueryRoundSound_of_rejects {M : Type} (p : BinPcsShape)
    (trueFinals : List (List (E × E) → List E)) :
    QueryRoundSound (M := M) p trueFinals (fun _ => false) (fun _ _ _ => false) := by
  intro _ _ _ _ _
  rw [List.countP_eq_zero.mpr fun _ _ h => Bool.noConfusion h, Nat.zero_mul]
  exact Nat.zero_le _

/-! ## The union form follows -/

theorem transcriptOf_const {C : Type} : ∀ (cs done : List C),
    transcriptOf (fun _ => ()) done cs = cs.map ((), ·)
  | [], _ => rfl
  | c :: cs, done => by simp only [transcriptOf, List.map_cons, transcriptOf_const cs]

/-- **`[CWYZ26]`'s union form from the per-round form.** For the query check `accepts` of a fixed
proof, if the list is within the bound and, without a Merkle collision, the fold rounds and the
query round are sound round by round (`FoldRoundSound`, `QueryRoundSound` with no prover messages),
then `CWYZ26_AffineBaseFoldSound` holds: `badFold` is the fold tuples whose transcript ends bad,
counted by `rbr_count_adaptive` and `foldN_sum`; `goodFib` is the round hypothesis's, at a final
polynomial that is no member's fold and a full fold transcript, and empty otherwise. -/
theorem CWYZ26_of_rounds (p : BinPcsShape)
    (accepts : List (E × E) → List E → List Nat → Bool)
    (trueFinals : List (List (E × E) → List E)) (merkleCollision : Prop)
    (hl : trueFinals.length ≤ p.listBound)
    (h : ¬ merkleCollision → ∃ bad goodFib,
      FoldRoundSound (M := Unit) p (foldN p) trueFinals (fun tx fin q => accepts (tx.map Prod.snd) fin q) bad goodFib ∧
      QueryRoundSound p trueFinals bad goodFib) :
    CWYZ26_AffineBaseFoldSound bin320 p accepts trueFinals merkleCollision := by
  refine ⟨hl, fun hmc finalOf => ?_⟩
  obtain ⟨bad, goodFib, ⟨hb0, hflip, hq⟩, hcount⟩ := h hmc
  let toTx : List (E × E) → List (Unit × (E × E)) := fun rf => rf.map ((), ·)
  have hsnd : ∀ rf, (toTx rf).map Prod.snd = rf := fun rf => by simp [toTx, Function.comp_def]
  let good : List (E × E) → Bool := fun rf =>
    decide (rf.length = p.totalFolds) && trueFinals.all fun tf => decide (finalOf rf ≠ tf rf)
  refine ⟨fun rf => bad (toTx rf), fun rf => if good rf then goodFib (toTx rf) (finalOf rf) else fun _ => false,
    fun rf qIdx hlen hfl hnot hacc => ?_, ?_, fun rf hb => ?_⟩
  · cases hbad : bad (toTx rf) with
    | true => exact Or.inl hbad
    | false =>
      right
      have hgood : good rf = true := by
        simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨hlen, fun tf htf => hnot tf htf⟩
      simp only [hgood, ↓reduceIte]
      exact hq (toTx rf) (finalOf rf) qIdx (by simp [toTx, hlen]) hfl
        (fun tf htf => by rw [hsnd]; exact hnot tf htf) hbad
        (show accepts ((toTx rf).map Prod.snd) (finalOf rf) qIdx = true by rw [hsnd]; exact hacc)
  · have hc := rbr_count_adaptive (coinPairs BinExt320.elems BinExt320.elems) bad p.totalFolds (foldN p) hflip hb0 (fun _ => ())
    rw [length_coins2] at hc
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans hc (Nat.mul_le_mul_right _
      (Nat.le_trans (foldN_sum p) (Nat.le_of_eq (BinPcsShape.mcaNumAt_320 p).symm))))
    congr 2
    exact List.filter_congr fun cs _ => by rw [transcriptOf_const]
  · by_cases hg : good rf = true
    · dsimp only
      rw [show (if good rf = true then goodFib (toTx rf) (finalOf rf) else fun _ => false) =
          goodFib (toTx rf) (finalOf rf) by simp [hg]]
      have hg' := hg
      simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hg'
      exact hcount (toTx rf) (finalOf rf) (by simp [toTx, hg'.1]) hb
        (fun tf htf => by rw [hsnd]; exact hg'.2 tf htf)
    · dsimp only
      rw [show (if good rf = true then goodFib (toTx rf) (finalOf rf) else fun _ => false) =
          fun _ => false by simp [hg], List.countP_eq_zero.mpr fun _ _ h => Bool.noConfusion h, Nat.zero_mul]
      exact Nat.zero_le _

/-! ## The ring switch, split into its two coins -/

/-- **The batching and ring-switch coins, separately.** If the column checks pass and some claim
is false on the committed table, there are bad `η` values (at most `K - 1`) and, for each `η` not
among them, bad `α` values (at most `319`), such that off both the ring-switched claim differs from
the table's true sum. `binPcs_ring_switch_bad` is the union of the two over the pairs. -/
theorem ring_switch_split (wordVars : Nat) (wTable : Nat → GF2_64)
    (claims : List (Claim E)) (hclLen : ∀ cl ∈ claims, cl.1.length = 6 + wordVars)
    (laneEvals : Nat → Nat → E) (Tsum0 : E → E → E)
    (hT0 : ∀ η α, Tsum0 η α =
      query 320 (2 ^ wordVars) (fun k y => extBit (combinedHiWeight wordVars claims η y) k)
        (fun y => ofLimb0 (wTable y)) α)
    (hcols : ((List.range claims.length).all fun i =>
      let cl := claims.getD i ([], zero)
      decide (laneDot (cl.1.take 6) (laneEvals i) = cl.2)) = true)
    (hfalse : ∃ cl ∈ claims, ¬ cl.Holds (committedBitTable wTable)) :
    ∃ (badEta : E → Bool) (badAlpha : E → E → Bool),
      (BinExt320.elems.filter badEta).length ≤ claims.length - 1 ∧
      (∀ η, badEta η = false → (BinExt320.elems.filter (badAlpha η)).length ≤ 319) ∧
      ∀ η α, badEta η = false → badAlpha η α = false →
        sigma 320 (fun k => ofLimb0 (packedRow (combinedProverLane claims.length laneEvals η) k)) α ≠
          Tsum0 η α := by
  let S := BinExt320.elems
  obtain ⟨clBad, hmemBad, hnotHold⟩ := hfalse
  obtain ⟨i₀, hi₀, rfl⟩ := List.getElem_of_mem hmemBad
  have hcol_i₀ : laneDot (claims[i₀].1.take 6) (laneEvals i₀) = claims[i₀].2 := by
    have hall := List.all_eq_true.mp hcols i₀ (List.mem_range.mpr hi₀)
    rw [getD_eq_getElem_claim claims hi₀] at hall
    exact of_decide_eq_true hall
  have hz_i₀ : 6 ≤ claims[i₀].1.length := by
    rw [hclLen claims[i₀] (List.getElem_mem hi₀)]; omega
  obtain ⟨u₀, hu₀, hlaneNe⟩ :=
    exists_bad_lane_of_false_claim wTable claims[i₀].1 claims[i₀].2 (laneEvals i₀) hz_i₀ hcol_i₀ hnotHold
  let claimedU := (List.range claims.length).map fun i => laneEvals i u₀
  let truthU := claims.map fun cl => trueLane wTable (cl.1.drop 6) u₀
  have hctLen : claimedU.length = truthU.length := by
    rw [List.length_map, List.length_range, List.length_map]
  have hctNe : claimedU ≠ truthU := by
    intro heq
    have hget : claimedU[i₀]'(by rw [List.length_map, List.length_range]; exact hi₀) =
        truthU[i₀]'(by rw [List.length_map]; exact hi₀) := by simp [heq]
    simp only [claimedU, truthU, List.getElem_map, List.getElem_range] at hget
    exact hlaneNe hget
  let badEta : E → Bool := fun η => decide (rlc η truthU = rlc η claimedU)
  have hEta : (S.filter badEta).length ≤ claims.length - 1 := by
    have hb := batch_bad_challenges_le claimedU truthU hctLen hctNe S BinExt320.nodup_elems
    rwa [List.length_map, List.length_range] at hb
  let badAlpha : E → E → Bool := fun η α =>
    decide (sigma 320 (fun k => ofLimb0 (packedRow (combinedProverLane claims.length laneEvals η) k)) α =
      query 320 (2 ^ wordVars) (fun k y => extBit (combinedHiWeight wordVars claims η y) k)
        (fun y => ofLimb0 (wTable y)) α)
  have hAlpha : ∀ η, badEta η = false → (S.filter (badAlpha η)).length ≤ 319 := by
    intro η hη
    have hneEta : rlc η claimedU ≠ rlc η truthU := fun e => (of_decide_eq_false hη) e.symm
    have htrueComb : rlc η truthU =
        rsum (2 ^ wordVars) (fun y =>
          mul (ind ((wTable y).val.testBit u₀)) (combinedHiWeight wordVars claims η y)) := by
      have hmap : truthU =
          (claims.map fun cl y => eqCube (cl.1.drop 6) (lsbBits wordVars y)).map
            (fun w => rsum (2 ^ wordVars) (fun y => mul (ind ((wTable y).val.testBit u₀)) (w y))) := by
        rw [List.map_map]
        refine List.map_congr_left fun cl hcl => ?_
        have hwv : (cl.1.drop 6).length = wordVars := by
          rw [List.length_drop, hclLen cl hcl]; omega
        rw [trueLane_eq_rsum, hwv]
        rfl
      rw [hmap, rlc_rsum_scale]
      refine rsum_congr (2 ^ wordVars) _ _ fun y _ => ?_
      unfold combinedHiWeight
      rw [List.map_map]
      rfl
    apply binPcs_ring_switch_sound bin320 wordVars wTable (combinedHiWeight wordVars claims η)
      (combinedProverLane claims.length laneEvals η)
    exact ⟨u₀, hu₀, by rw [← htrueComb]; exact hneEta⟩
  refine ⟨badEta, badAlpha, hEta, hAlpha, fun η α _ hα => ?_⟩
  rw [hT0]
  exact of_decide_eq_false hα

#assert_std_axioms foldN_sum FoldRoundSound_of_rejects QueryRoundSound_of_rejects CWYZ26_of_rounds
  ring_switch_split

end Dsig.Spine.OpeningRounds
