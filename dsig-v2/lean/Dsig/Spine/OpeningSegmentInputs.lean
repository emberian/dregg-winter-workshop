-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningCommitInputs
import Dsig.Spine.OpeningRootWidths
import Dsig.Spine.OpeningTapeLayout

/-!
# Commitment locations in a verified tape

The statement root ends the statement segment. Each subsequent root
starts the pair of blocks immediately after the preceding stages.
-/
namespace Dsig.Spine.OpeningFs.Query.Unrecovered
open Dsig.Emit Dsig.Spine.FiatShamir Dsig.Spine.FiatShamir.Lazy
open Dsig.Spine.OpeningIop Dsig.Spine.BinPcsVerify
open Dsig.Spine.OpeningFs.Query.Schedule
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem tapeEdges_eq_edges (p : S → S) (bs : Tape) (s : S) :
    tapeEdges p bs s = edges p bs s := by
  induction bs generalizing s with
  | nil => rfl
  | cons a bs ih =>
    obtain ⟨_,_⟩ := a
    simp only [edges,tapeEdges,ih]

theorem tape_sub (r : Row) (pre : Nat) (A : Strategy Output)
    (p pinv : S → S) (he : eligible r pre (A.run p pinv).1) :
    ∀ e ∈ tapeEdges p (tape r (A.run p pinv).1) {},
      e ∈ ((finish (verifier r pre) A).run p pinv).2 := by
  rw [verifier_log r pre A p pinv he,tapeEdges_eq_edges]
  intro e hm
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hm))

private theorem fold_count (r : Row) (pf : Proof) (is : List Nat) :
    (is.flatMap (foldRoundBlocks r pf)).length = 2 * is.length := by
  induction is with
  | nil => rfl
  | cons a is ih =>
    rw [List.flatMap_cons, List.length_append, foldRoundBlocks_length, ih, List.length_cons]
    omega

theorem stage_block (r : Row) (hr : r.shapeOk = true) (o : Output)
    (seg : TapeSegments r o) (s : Nat) (hs : 0 < s) (lt : s < r.folds.length) :
    let j := (r.folds.take s).sum
    let k := seg.stmtTape.length + seg.lanesTape.length + 2*j
    ∀ hk : k < (tape r o).length, ((tape r o)[k]'hk).2 =
      ((digWords r.target.digestBytes (o.pf.roots.getD (s-1) [])).map UInt64.ofNat ++
        (roundWords o.pf true j).map UInt64.ofNat).take 16 := by
  intro j k hk
  have facts := shape_facts r hr
  have pos := facts.2.2.2.2.1
  have stage := (stageStartIdx_eq_some_iff r pos j s).mpr ⟨hs,lt,rfl⟩
  have hj : j < totalFolds r := by
    have lt' := take_sum_strict_mono r.folds pos lt (Nat.le_refl _)
    rw [List.take_length] at lt'
    unfold j; omega
  obtain ⟨rest,cut⟩ : ∃ rest, List.range (totalFolds r) = List.range j ++ j::rest := by
    rw [show totalFolds r = j+1+(totalFolds r - (j+1)) by omega, List.range_add,List.range_succ]
    simp only [List.append_assoc,List.singleton_append]
    exact ⟨_,rfl⟩
  let pref := seg.stmtTape ++ seg.lanesTape ++ (List.range j).flatMap (foldRoundBlocks r o.pf)
  have len : pref.length = k := by
    simp only [pref,List.length_append,fold_count,List.length_range,k]
  obtain ⟨tail,splitTape⟩ : ∃ tail, tape r o = pref ++ (foldRoundBlocks r o.pf j ++ tail) := by
    rw [seg.tape_eq,seg.fold_eq,cut,List.flatMap_append,List.flatMap_cons]
    simp only [pref,List.append_assoc]
    exact ⟨_,rfl⟩
  simp only [splitTape, List.getElem_append_right (Nat.le_of_eq len), len, Nat.sub_self,
    foldRoundBlocks,stage,List.cons_append,List.getElem_cons_zero]

theorem segment_absorbed (r : Row) (hr : r.shapeOk = true) (o : Output)
    (p pinv : S → S) (B : Strategy Output)
    (left : ∀ x, pinv (p x) = x) (right : ∀ y, p (pinv y) = y)
    (clean : hit (badTest r.target.digestBytes) p pinv B [] = false)
    (sub : ∀ e ∈ tapeEdges p (tape r o) {}, e ∈ (B.run p pinv).2)
    (hw : WellFormed r o) (acc : Accepts p r o)
    (seg : TapeSegments r o) (t : Nat) (ht : t < (tape r o).length)
    (le : seg.stmtTape.length ≤ t+1) :
    let x := ((tapeStates p (tape r o) {})[t]'(by rw [tapeStates_length]; exact ht)).2.1
    let seen := Absorbed r.target.digestBytes (B.run p pinv).2 x
    seen o.root ∧ ∀ s, 0 < s → s < r.folds.length →
      seg.stmtTape.length + seg.lanesTape.length + 2 * (r.folds.take s).sum ≤ t →
      seen (o.pf.roots.getD (s-1) []) := by
  obtain ⟨root,roots⟩ := accepts_roots_length r o p hw acc
  constructor
  · apply statement_absorbed r o p pinv B left right clean sub seg.stmtTape
      (seg.lanesTape ++ seg.foldTape ++ seg.finalTape ++ seg.tailTape ++ seg.nonceTape)
      _ seg.stmt_len_ge seg.stmt_init_16 seg.stmt_words root t ht le
    rw [seg.tape_eq]
    simp only [List.append_assoc]
  · intro s hs lt prior
    have h := seg.stmt_len_ge
    exact stage_absorbed r o p pinv B left right clean sub _ (roots s hs lt) _ t
      (by omega) prior ht _ (stage_block r hr o seg s hs lt (by omega))

#assert_std_axioms tape_sub stage_block segment_absorbed
end Dsig.Spine.OpeningFs.Query.Unrecovered
