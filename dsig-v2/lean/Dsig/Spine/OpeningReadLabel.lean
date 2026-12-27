-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningVerifierBound

/-!
# Reading an opening message at the first exposure of the next input

Given the decoded proof fields and the locations of the absorbed roots,
recover the entire visible prefix. The selector has only the past log.
The statement and stage roots may first occur in different calls.
-/
namespace Dsig.Spine.OpeningFs.Query.Schedule
open Dsig.Emit Dsig.Spine.FiatShamir Dsig.Spine.FiatShamir.Lazy
open Dsig.Emit.Duplex Dsig.Spine.OpeningIop Dsig.Spine.BinPcsVerify
open Dsig.Spine.OpeningExtract (extract0)
open Dsig.Spine.OpeningFs.Query.Unrecovered Dsig.Piop CommRingOps
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A digest occurs in the payload of an input at or before the start.
The predicate uses only the input bytes, including for that start. -/
def Absorbed (db : Nat) (L : Log) (x : S) (d : Bytes) : Prop :=
  ∃ e ∈ L, birth L e.1 ≤ birth L x ∧
    ∀ n, birth L e.1 ≤ n → d ∈ extraTargets db (L.take n).reverse e

theorem absorbed_before (db : Nat) (p pinv : S → S) (B : Strategy Output)
    (left : ∀ x, pinv (p x) = x) (right : ∀ y, p (pinv y) = y)
    (clean : hit (badTest db) p pinv B [] = false) (x : S) (d : Bytes)
    (seen : Absorbed db (B.run p pinv).2 x d)
    (u : S) (hu : ∃ e ∈ (B.run p pinv).2, e.1 = u)
    (forward : ((steps p pinv B)[birth (B.run p pinv).2 u]'(by rw [steps_length]; exact birth_lt hu)).1 = false)
    (digest : (output (p u)).take db = d) :
    birth (B.run p pinv).2 u < birth (B.run p pinv).2 x := by
  obtain ⟨e,hm,le,decode⟩ := seen
  apply Nat.lt_of_lt_of_le _ le
  exact extraTarget_birth_lt db p pinv B left right clean (List.mem_iff_getElem.mp hm)
    hu forward digest (fun n h => decode n (Nat.le_of_lt h)) (decode _ (Nat.le_refl _))

def partialProof (r : Row) (pf : Proof) (j : Nat) : Proof :=
  { emptyProof with
    lanes := pf.lanes
    sumcheck := pf.sumcheck.take j
    terms := pf.terms.take j
    final := if 1 + totalFolds r ≤ j then pf.final else []
    nonce := if 1 + wordVars r ≤ j then pf.nonce else 0 }

def readTrial (r : Row) (l : Log) (i : Nat) (claims : List (Claim E)) (root : Bytes)
    (stageRoot : Nat → Bytes) (pfAt : Nat → Proof) (markOut : Nat → S) : FieldTrial :=
  let db := r.target.digestBytes
  let o : Nat → Oracles := fun j s pos =>
    if stageRound r s = j ∧ 0 < s ∧ s < r.folds.length then
      extractStage db r s l.reverse (stageRoot s) pos
    else zero
  ⟨extract0 db r l.reverse root, claims,
    (List.range i).map fun j => ((pfAt j,o j),fieldCoin r j (markOut j)), (pfAt i,o i)⟩

theorem readTrial_eq_label (r : Row) (hr : r.shapeOk = true) (pre : Nat) (A : Strategy Output)
    (p pinv : S → S) (left : ∀ x, pinv (p x) = x) (right : ∀ y, p (pinv y) = y)
    (clean : badAfter r.target.digestBytes p pinv (verifier r pre) A = false)
    (i : Nat) (hi : i < openRounds r)
    (stageRoot : Nat → Bytes) (pfAt : Nat → Proof) (markOut : Nat → S) :
    let o := (A.run p pinv).1
    let L := ((finish (verifier r pre) A).run p pinv).2
    let x := (startInputs r o p).getD i {}
    (∀ j, j ≤ i → pfAt j = partialProof r o.pf j) →
    (∀ j, j < i → markOut j = p ((startInputs r o p).getD j {})) →
    Absorbed r.target.digestBytes L x o.root →
    (∀ s, 0 < s → s < r.folds.length → stageRound r s ≤ i →
      stageRoot s = o.pf.roots.getD (s-1) [] ∧ Absorbed r.target.digestBytes L x (stageRoot s)) →
    readTrial r (prior L x) i o.claims o.root stageRoot pfAt markOut =
      label r A p pinv (traceOracles r pre A p pinv) i := by
  intro o L x proof coins root roots
  let B := finish (verifier r pre) A
  let db := r.target.digestBytes
  let O := traceOracles r pre A p pinv
  let T := fsTx p r o O
  have good := (hit_badTest_of_badAfter db p pinv (verifier r pre) A clean).1
  have hdb : db ≤ 48 := by unfold db; cases r.target <;> decide
  let n := birth L x
  have nL : n ≤ L.length := by
    unfold n birth
    exact List.findIdx_le_length
  have hfull : L.take L.length = L := List.take_length
  have prior_eq : (prior L x).reverse = L.take n := by simp only [prior,List.reverse_reverse]; rfl
  have h0 : extract0 db r (prior L x).reverse o.root = extracted r A p pinv := by
    have hLA : L.take (A.run p pinv).2.length = (A.run p pinv).2 := by
      unfold L
      rw [finish_run]
      exact List.take_left
    have le : (A.run p pinv).2.length ≤ L.length := by
      unfold L
      rw [finish_run]
      simp
    rw [prior_eq]
    apply Eq.trans (extract0_prefix_eq db p pinv B left right good hdb nL r o.root
      (absorbed_before db p pinv B left right good x o.root root))
    have h := extract0_prefix_eq db p pinv B left right good hdb le r o.root
      (fun _ hu hf he => root_born_in_A db p pinv left right (verifier r pre) A clean hu hf he)
    rw [hLA] at h
    exact h.symm
  letI := Duplex.Permutation.of p
  have len : T.length = openRounds r := by
    have h := (@length_coinsBound_rs (Duplex.Permutation.of p) (.turboShake db) r o.pf
      (@stmtTranscript (Duplex.Permutation.of p) r o)).trans (shape_facts r hr).1
    simp only [T,fsTx,coinsBoundP,length_fsTxOf,openRounds]
    unfold db at h
    omega
  let oracle : Nat → Oracles := fun j s pos =>
    if stageRound r s = j ∧ 0 < s ∧ s < r.folds.length then
      extractStage db r s (prior L x).reverse (stageRoot s) pos
    else zero
  have msg (j : Nat) (hj : j ≤ i) : (pfAt j,oracle j) = msgAt (visible r T) j := by
    have ht : msgAt T j = (o.pf,O) := msgAt_fsTxOf _ _ _ _ (by change j < T.length; omega)
    rw [msgAt, visible_entry]
    change (pfAt j,oracle j) = (proofAt r T j, _)
    rw [proofAt, ht, proof j hj]
    refine Prod.ext rfl ?_
    funext s pos
    change oracle j s pos = if stageRound r s = j then O s pos else zero
    simp only [O,traceOracles,extractOracles,oracle]
    by_cases hs : stageRound r s = j ∧ 0 < s ∧ s < r.folds.length
    · obtain ⟨he,ha⟩ := roots s hs.2.1 hs.2.2 (by omega)
      have eq := extractStage_prefix_eq db p pinv B left right good hdb nL r s (stageRoot s)
        (absorbed_before db p pinv B left right good x _ ha)
      rw [ite_eq_left hs, ite_eq_left hs.1, ite_eq_left hs.2, prior_eq, eq, hfull, he]
    · rw [ite_eq_right hs]
      split
      · split
        · exact False.elim (hs ⟨by assumption,by assumption⟩)
        · rfl
      · rfl
  change FieldTrial.mk (extract0 db r (prior L x).reverse o.root) o.claims
    ((List.range i).map fun j => ((pfAt j,oracle j),fieldCoin r j (markOut j))) (pfAt i,oracle i) =
    FieldTrial.mk (extracted r A p pinv) o.claims ((visible r T).take i) (msgAt (visible r T) i)
  rw [msg i (Nat.le_refl _), h0]
  congr 1
  · apply List.ext_getElem
    · simp [visible,len,Nat.min_eq_left (Nat.le_of_lt hi)]
    · intro j hj hk
      have ji : j < i := by simpa using hj
      have same := starts_reply r hr o p O j (by omega)
      rw [reply,ite_eq_left (show j ≤ wordVars r by unfold openRounds at hi; omega)] at same
      rw [List.getElem_map,List.getElem_range,List.getElem_take]
      rw [msg j (Nat.le_of_lt ji),coins j ji,same]
      change (msgAt (visible r T) j,coinAt T j) = _
      rw [← visible_coin r T j,msgAt,coinAt,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [visible,len]; omega)]
      rfl

#assert_std_axioms absorbed_before readTrial_eq_label
end Dsig.Spine.OpeningFs.Query.Schedule
