-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.BinPcsQueryGeneric
import Dsig.Tactics.StdAxioms

/-!
# Evidence carried by each accepted canopy query

The length check prevents `zip` dropping a trailing index. With at least one
fold stage, the first Merkle path checks the original index against the number
of fibers. No hypothesis on the hash function is needed for this range check.
-/

namespace Dsig.Spine.BinPcsQueryGeneric

open Dsig.BinField (ChallengeField)
open Dsig.Emit.Duplex (Permutation)
open Dsig.Spine.BinPcsVerify (Bytes MerkleSuite twBases)

variable {F : ChallengeField} [Permutation]
  {ms : MerkleSuite} {p : BinPcsShape} {c : Nat} {root : Bytes} {pf : PathsProof F}
  {η α : F.E} {rs : List (F.E × F.E)} {fin : List F.E} {qs : List Nat}

/-- Extract a checked opening for each index, including repeated indices. -/
theorem baseFoldOfG_checked_query (stages : 0 < p.folds.length)
    (ok : baseFoldOfG ms p c root pf η α rs fin qs = true) {q : Nat} (hq : q ∈ qs) :
    q < p.numFibers ∧ canopiesOk ms p c root pf = true ∧
    ∃ op ∈ pf.queries, queryPathsOk ms p c pf.canopies q op = true ∧
      queryFoldsOk p (twBases p.d0 (p.wordVars + 1)) rs fin q op.base op.fibers = true := by
  unfold baseFoldOfG queryPhaseG at ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨_, len⟩, hc⟩, all⟩ := ok
  have mem : q ∈ (qs.zip pf.queries).map Prod.fst := by
    rwa [List.map_fst_zip (Nat.le_of_eq len)]
  obtain ⟨⟨u, op⟩, hz, he⟩ := List.mem_map.mp mem
  change u = q at he
  subst u
  have both := List.all_eq_true.mp all _ hz
  simp only [Bool.and_eq_true] at both
  obtain ⟨path, fold⟩ := both
  refine ⟨?_, hc, op, (List.of_mem_zip hz).2, path, fold⟩
  have first := List.all_eq_true.mp path 0 (List.mem_range.mpr stages)
  simp only [BinPcsPaths.queryOk, heightOf, shiftOf, List.take_zero, List.sum_nil,
    Nat.sub_zero, Nat.pow_zero, Nat.div_one, Bool.and_eq_true, decide_eq_true_eq] at first
  exact first.1.1

/-- Even one out-of-range query precludes acceptance, independent of the other paths. -/
theorem baseFoldOfG_rejects_out_of_range (stages : 0 < p.folds.length)
    {q : Nat} (hq : q ∈ qs) (bad : p.numFibers ≤ q) :
    baseFoldOfG ms p c root pf η α rs fin qs = false := by
  exact Bool.eq_false_iff.mpr fun ok => Nat.not_lt_of_ge bad (baseFoldOfG_checked_query stages ok hq).1

#assert_std_axioms baseFoldOfG_checked_query baseFoldOfG_rejects_out_of_range

end Dsig.Spine.BinPcsQueryGeneric
