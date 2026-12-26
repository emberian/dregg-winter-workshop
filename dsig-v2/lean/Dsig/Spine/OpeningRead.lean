import Dsig.Spine.OpeningIop

/-!
# `Dsig.Spine.OpeningRead` — the oracles an accepted query phase opens

`OpeningIop.iopAccepts_fsTxOf` takes the oracles the protocol is about as `x0` and `o`, with
`BindsTo`: the fibers the query phase opens are those oracles at their positions. This module reads
the oracles off the opening itself. Stage `0`'s fibers sit at the positions of the sorted,
deduplicated queries' blocks, and each later stage's fibers at the blocks of its own deduplicated
positions (`rebuildGo`); the positions of a stage are distinct (`blocks_pairwise_lt`), so the value
at each opened position is defined, and the rest are zero.

* `x0Of r pf qIdx` and `oraclesAt r pf rFold qIdx`: stage `0`'s word and the later stages' oracles
  as the opening gives them; `oraclesOf` reads the later stages from `rebuildGo`'s list.
* `stagesAre_rebuildGo`: every later stage `rebuildGo` returns is `oraclesOf` at its positions.
* `bindsTo_opened`: where the query phase accepts, `BindsTo` holds of those oracles.
* `iopAccepts_opened`: where the bound verifier accepts, the proof's transcript with those oracles is
  accepted by the oracle verifier.

The oracles are read at one choice of coins. That two accepting choices read the same value at every
position both open is the Merkle binding, which fails only on `BinPcsBinding.MerkleCollision`; the
word a prover's permutation queries commit to, read off its query log, is `OpeningExtract.extract0`.
-/

namespace Dsig.Spine.OpeningIop

set_option autoImplicit false

open Dsig.BinField Dsig.Piop CommRingOps Dsig.Emit Dsig.Crypto.RingSwitchSubfield
open Dsig.Spine Dsig.Spine.BinPcsVerify
open Dsig.Emit.Duplex (Permutation)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

/-! ## Reading a list of positions and values -/

/-- The value at position `p` of a list of positions and values, `d` where there is none. -/
def lookupD {α : Type} (d : α) (l : List (Nat × α)) (p : Nat) : α := (l.lookup p).getD d

theorem map_lookupD_zip {α : Type} (d : α) :
    ∀ (ps : List Nat) (vs : List α), ps.Nodup → ps.length = vs.length → ps.map (lookupD d (ps.zip vs)) = vs
  | [], [], _, _ => rfl
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl
  | p :: ps, v :: vs, hn, hl => by
    have hp : p ∉ ps := (List.nodup_cons.1 hn).1
    have ih := map_lookupD_zip d ps vs (List.nodup_cons.1 hn).2 (by simpa using hl)
    simp only [List.map_cons, List.zip_cons_cons]
    congr 1
    · simp [lookupD, List.lookup]
    · refine Eq.trans ?_ ih
      apply List.map_congr_left
      intro q hq
      have hqp : (q == p) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun e => hp (e ▸ hq)
      simp [lookupD, List.lookup, hqp]

/-! ## Positions of a stage -/

theorem length_fill : ∀ (ps : List Nat) (known : List (Nat × E)) (sent : List E), (fill ps known sent).length = ps.length
  | [], _, _ => rfl
  | p :: ps, known, sent => by
    simp only [fill]
    split
    · split <;> simp [length_fill]
    · simp [length_fill]

theorem length_blocks (k : Nat) : ∀ qs : List Nat, (qs.flatMap (block k)).length = qs.length * 2 ^ k
  | [] => by simp
  | q :: qs => by
    simp only [List.flatMap_cons, List.length_append, length_blocks k qs, List.length_cons, block,
      List.length_map, List.length_range, Nat.add_mul, Nat.one_mul]
    exact Nat.add_comm _ _

/-- The blocks of strictly increasing fibers are strictly increasing. -/
theorem blocks_pairwise_lt (k : Nat) (qs : List Nat) (h : qs.Pairwise (· < ·)) :
    (qs.flatMap (block k)).Pairwise (· < ·) := by
  rw [List.pairwise_flatMap]
  refine ⟨fun q _ => ?_, h.imp fun {a b} hab => ?_⟩
  · rw [List.pairwise_map]
    exact (List.pairwise_lt_range).imp fun hij => by omega
  · intro x hx y hy
    simp only [block, List.mem_map, List.mem_range] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, _, rfl⟩ := hy
    have : (a + 1) * 2 ^ k ≤ b * 2 ^ k := Nat.mul_le_mul_right _ hab
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-! ## The later stages' oracles -/

/-- The oracles of the later stages `rebuildGo` returns: stage `s` is its fibers at the blocks of its
positions, zero elsewhere; stages it does not return are zero. -/
def oraclesOf : List Nat → Nat → List (List Nat × List E) → Oracles
  | k :: ks, s, (qs, fibers) :: rest => fun s' =>
    if s' = s then lookupD zero ((qs.flatMap (block k)).zip fibers) else oraclesOf ks (s + 1) rest s'
  | _, _, _ => fun _ _ => zero

theorem oraclesOf_self (k : Nat) (ks : List Nat) (s : Nat) (qs : List Nat) (fibers : List E)
    (rest : List (List Nat × List E)) :
    oraclesOf (k :: ks) s ((qs, fibers) :: rest) s = lookupD zero ((qs.flatMap (block k)).zip fibers) :=
  ite_eq_left rfl

theorem oraclesOf_ne (k : Nat) (ks : List Nat) (s : Nat) (qs : List Nat) (fibers : List E)
    (rest : List (List Nat × List E)) (s' : Nat) (h : s' ≠ s) :
    oraclesOf (k :: ks) s ((qs, fibers) :: rest) s' = oraclesOf ks (s + 1) rest s' :=
  ite_eq_right h

/-- `StagesAre` from stage `s` on reads the oracles of those stages only. -/
theorem stagesAre_congr : ∀ (ks : List Nat) (s : Nat) (st : List (List Nat × List E)) (o o' : Oracles),
    (∀ s', s ≤ s' → o s' = o' s') → StagesAre o ks s st → StagesAre o' ks s st
  | [], _, _, _, _, _, _ => trivial
  | _ :: _, _, [], _, _, _, _ => trivial
  | k :: ks, s, (qs, fibers) :: rest, o, o', he, ⟨h1, h2⟩ =>
    ⟨by rw [h1, he s (Nat.le_refl s)],
      stagesAre_congr ks (s + 1) rest o o' (fun s' hs' => he s' (by omega)) h2⟩

/-- **Every later stage the query phase rebuilds is its oracle at its positions.** -/
theorem stagesAre_rebuildGo (tws : Subspaces) (fc : Array (E × E)) (pf : Proof) :
    ∀ (ks : List Nat) (s step : Nat) (prev : List Nat) (folds : List E)
      (stages : List (List Nat × List E)) (lastQ : List Nat) (lastFolds : List E),
      prev.Pairwise (· < ·) →
      rebuildGo tws fc pf ks s step prev folds = .ok (stages, lastQ, lastFolds) →
      StagesAre (oraclesOf ks s stages) ks s stages
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | k :: ks, s, step, prev, folds, stages, lastQ, lastFolds, hprev, h => by
    rw [rebuildGo] at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i st lq lf hinner
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hnext : (dedupSorted (prev.map (· >>> k))).Pairwise (· < ·) :=
          dedupSorted_pairwise _ (shift_pairwise k prev hprev)
        have hnodup : ((dedupSorted (prev.map (· >>> k))).flatMap (block k)).Nodup :=
          (blocks_pairwise_lt k _ hnext).imp Nat.ne_of_lt
        refine ⟨?_, ?_⟩
        · rw [oraclesOf_self]
          exact (map_lookupD_zip zero _ _ hnodup (by rw [length_fill])).symm
        · exact stagesAre_congr ks (s + 1) st _ _
            (fun s' hs' => (oraclesOf_ne k ks s _ _ st s' (by omega)).symm)
            (stagesAre_rebuildGo tws fc pf ks (s + 1) (step + k) _ _ st lq lf hnext hinner)

/-! ## The oracles of an opening -/

/-- Stage `0`'s word as the opening gives it: the base fibers at the blocks of the sorted,
deduplicated queries. -/
def x0Of (r : Row) (pf : Proof) (qIdx : List Nat) : Nat → GF2_64 :=
  lookupD zero (((dedupSorted (qIdx.mergeSort (· ≤ ·))).flatMap (block (r.folds.headD 0))).zip
    (pf.openings.headD default).base)

/-- The later stages' oracles as the opening gives them, by the fold challenges `rFold`. -/
def oraclesAt (r : Row) (pf : Proof) (rFold : List (E × E)) (qIdx : List Nat) : Oracles :=
  let tws := twBases (d0 r) (wordVars r + 1)
  let fc := rFold.toArray
  let qs := dedupSorted (qIdx.mergeSort (· ≤ ·))
  let f0 := r.folds.headD 0
  let op0 := pf.openings.headD default
  match rebuildGo tws fc pf r.folds.tail 1 f0 qs
      ((qs.zip (chunks (2 ^ f0) op0.base)).map fun (q, f) => foldFiber tws fc q f0 0 (f.map ofLimb0)) with
  | .ok (stages, _, _) => oraclesOf r.folds.tail 1 stages
  | .error _ => fun _ _ => zero

/-- An accepted query phase opens a base fiber of `2^f0` symbols at each query. -/
theorem queryPhase_base_length [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (pf : Proof)
    (rFold : List (E × E)) (fin : List E) (qIdx : List Nat) (hq : queryPhase ms r root pf rFold fin qIdx = .ok ()) :
    (pf.openings.headD default).base.length = (dedupSorted (qIdx.mergeSort (· ≤ ·))).length * 2 ^ (r.folds.headD 0) := by
  unfold queryPhase at hq
  dsimp only at hq
  split at hq
  · cases hq
  split at hq
  · cases hq
  rename_i h2
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at h2
  exact h2.1

/-- **The opened fibers are the oracles read off the opening.** Where the query phase accepts, its
base fibers are `x0Of` at their positions and every later fiber it rebuilds is `oraclesAt`'s. -/
theorem bindsTo_opened [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (pf : Proof)
    (rFold : List (E × E)) (fin : List E) (qIdx : List Nat) (hq : queryPhase ms r root pf rFold fin qIdx = .ok ()) :
    BindsTo r pf (x0Of r pf qIdx) (oraclesAt r pf rFold qIdx) rFold qIdx := by
  unfold BindsTo
  dsimp only
  refine ⟨?_, fun stages lastQ lastFolds hreb => ?_⟩
  · have hnodup : ((dedupSorted (qIdx.mergeSort (· ≤ ·))).flatMap (block (r.folds.headD 0))).Nodup :=
      (blocks_pairwise_lt _ _ (sorted_queries qIdx)).imp Nat.ne_of_lt
    exact (map_lookupD_zip zero _ _ hnodup
      (by rw [length_blocks, queryPhase_base_length ms r root pf rFold fin qIdx hq])).symm
  · have hst := stagesAre_rebuildGo _ _ pf _ 1 _ _ _ stages lastQ lastFolds (sorted_queries qIdx) hreb
    unfold oraclesAt
    dsimp only
    split
    · rename_i st lq lf heq
      cases hreb.symm.trans heq
      exact hst
    · rename_i e heq
      cases hreb.symm.trans heq

/-- **The transcript of an accepted proof is accepted with the oracles it opens.** Where the bound
verifier accepts, the proof's transcript at the coins it drew, with stage `0`'s word and the later
oracles read off its opening at those coins, has `openRounds r` rounds and `iopAccepts` holds of it. -/
theorem iopAccepts_opened [Permutation] (ms : MerkleSuite) (r : Row) (hfv : r.folds.sum + r.finalVars = wordVars r)
    (root : Bytes) (claims : List (Claim E)) (pf : Proof) (t : Transcript)
    (hacc : verifyBound ms r root claims pf t = .ok ()) :
    let rFold := (coinsBound ms r pf t).rs.take (totalFolds r)
    let qIdx := (coinsBound ms r pf t).qIdx
    (fsTxOf pf (oraclesAt r pf rFold qIdx) (coinsBound ms r pf t)).length = openRounds r ∧
      iopAccepts r (x0Of r pf qIdx) claims (fsTxOf pf (oraclesAt r pf rFold qIdx) (coinsBound ms r pf t)) = true := by
  obtain ⟨_, _, _, _, _, _, _, hq⟩ := (verifyBound_ok_iff ms r root claims pf t).mp hacc
  exact iopAccepts_fsTxOf ms r hfv root claims pf t _ _ hacc (bindsTo_opened ms r root pf _ pf.final _ hq)

#assert_std_axioms map_lookupD_zip stagesAre_rebuildGo bindsTo_opened iopAccepts_opened

end Dsig.Spine.OpeningIop
