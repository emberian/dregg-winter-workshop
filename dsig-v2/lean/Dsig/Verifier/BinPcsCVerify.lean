import Dsig.Verifier.BinPcsCFinalWhole
import Dsig.Verifier.BinPcsCAlgebra

/-! # The compiled query phase and the compiled verifier decide as `BinPcsVerify`

* `queryPhase_eq`: `BinPcsVerify.queryPhase`'s verdict is the proof's shape, stage `0`'s Merkle
  check and `stagesOk` on the stages after `0` (in the order the compiled code checks them).
* **`queryStages_model`**: at the model instance (`instModel`, any `Permutation`), the compiled
  query phase (`BinPcsC.queryStages`, export `bp_query_stages`) keeps the evaluation's verdict
  exactly when `queryPhase` accepts, given the final check's statement `FinalCheckSpec`.
* **`verifyBoundC_model`**: the compiled verifier's branch without a word claim
  (`BinPcsC.verifyBoundC`) is not refused exactly when `BinPcsVerify.verifyAt` accepts at the
  coins `coinsFrom` draws from the transcript the statement's binding leaves, for every Merkle
  suite of a wire width, every row with `rowOk`, every claim list a machine holds and every proof
  `decodeProof` returns. The entry's theorems (`BinPcsCWords.verifyBoundAll_model`,
  `BinPcsCBare.verifyBoundAll_bare_model`) instantiate the binding. -/

namespace Dsig.Verifier.BinPcsCVerify

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCLoops
open Dsig.Verifier.BinPcsCCols (toNat_small ofNat_add)
open Dsig.Verifier.BinPcsCTwiddle (rowWords)
open Dsig.Verifier.BinPcsCFits (Fits)
open Dsig.Verifier.BinPcsCQuery (stagesOk FinalCheckSpec)
open Dsig.Verifier.BinPcsCFinalAt (twBasesGo_length twBasesGo_tw twBases_facts)
open Dsig.Verifier.BinPcsCFinalCheck (finOf pushExts_model)
open Dsig.Verifier.BinPcsCFinalWhole (finalCheck_model)
open Dsig.Spine.BinPcsVerify
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.Emit.Duplex (Permutation)

/-! ## The model's verdict on the query phase -/

/-- Stage `0`'s folds (`queryPhase`'s `folds0`) of the sorted fiber indices `qs`. -/
abbrev folds0Of (tws : Subspaces) (fc : Array (E × E)) (pf : Proof) (f0 : Nat) (qs : List Nat) : List E :=
  (qs.zip (chunks (2 ^ f0) (pf.openings.headD default).base)).map fun x => foldFiber tws fc x.1 f0 0 (x.2.map ofLimb0)

/-- Stage `0`'s Merkle verdict (`queryPhase`'s check against the commitment root). -/
abbrev root0Of [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (pf : Proof) (qs : List Nat) : Bool :=
  decide (rootFromOpening ms 0 (d0 r - r.folds.headD 0)
    ((qs.zip (chunks (2 ^ r.folds.headD 0) (pf.openings.headD default).base)).map
      fun x => (x.1, hashLeafGf ms 0 x.1 x.2)) (pf.openings.headD default).sibs = some root)

/-- **`queryPhase`'s verdict, in the compiled code's order**: an opening a stage, stage `0`'s
shape (`2^f0` base symbols a fiber, no extension symbols), its Merkle check against the root,
then `stagesOk` on the stages after `0` from stage `0`'s folds, with the final check `finOf` of
the final codeword. -/
theorem queryPhase_eq [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (pf : Proof) (rFold : List (E × E))
    (fin : List E) (qIdx : List Nat) (hrf : rFold.length = totalFolds r) :
    (queryPhase ms r root pf rFold fin qIdx).isOk =
      (pf.openings.length == r.folds.length &&
        (pf.openings.headD default).base.length == (dedupSorted (qIdx.mergeSort (· ≤ ·))).length * 2 ^ r.folds.headD 0 &&
        (pf.openings.headD default).ext.isEmpty &&
        root0Of ms r root pf (dedupSorted (qIdx.mergeSort (· ≤ ·))) &&
        stagesOk ms (twBases (d0 r) (wordVars r + 1)) rFold.toArray pf
          (finOf (finalCodeword r (twBases (d0 r) (wordVars r + 1)) fin)) r.folds.tail 1 (d0 r - r.folds.headD 0)
          (r.folds.headD 0) (dedupSorted (qIdx.mergeSort (· ≤ ·)))
          (folds0Of (twBases (d0 r) (wordVars r + 1)) rFold.toArray pf (r.folds.headD 0)
            (dedupSorted (qIdx.mergeSort (· ≤ ·))))) := by
  unfold queryPhase stagesOk
  simp only [hrf, bne_self_eq_false, Bool.or_false]
  by_cases h1 : pf.openings.length = r.folds.length
  · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
    by_cases h2 : (pf.openings.headD default).base.length = (dedupSorted (qIdx.mergeSort (· ≤ ·))).length *
        2 ^ r.folds.headD 0
    · by_cases h3 : (pf.openings.headD default).ext.isEmpty = true
      · simp only [h2, h3, bne_self_eq_false, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, Bool.true_and]
        cases hr : rebuildGo (twBases (d0 r) (wordVars r + 1)) rFold.toArray pf r.folds.tail 1 (r.folds.headD 0)
            (dedupSorted (qIdx.mergeSort (· ≤ ·)))
            (folds0Of (twBases (d0 r) (wordVars r + 1)) rFold.toArray pf (r.folds.headD 0)
              (dedupSorted (qIdx.mergeSort (· ≤ ·)))) with
        | error e => simp [Except.isOk, Except.toBool]
        | ok v =>
          obtain ⟨st, lq, lf⟩ := v
          simp only []
          by_cases hm : root0Of ms r root pf (dedupSorted (qIdx.mergeSort (· ≤ ·))) = true
          · have hm' := of_decide_eq_true hm
            simp only [hm, Bool.true_and]
            rw [if_neg (by intro h; rw [hm', bne_self_eq_false] at h; exact Bool.false_ne_true h)]
            cases merkleGo ms pf r.folds.tail 1 (d0 r - r.folds.headD 0) st with
            | error e => simp [Except.isOk, Except.toBool]
            | ok u =>
              simp only []
              split
              · rename_i hc; exact hc.symm
              · rename_i hc; simp only [Bool.not_eq_true] at hc; exact hc.symm
          · have hm' := fun h => hm (decide_eq_true h)
            simp only [Bool.not_eq_true] at hm
            simp only [hm, Bool.false_and]
            rw [if_pos (by rw [bne_iff_ne]; exact hm')]
            simp [Except.isOk, Except.toBool]
      · simp only [Bool.not_eq_true] at h3
        simp only [h2, h3, bne_self_eq_false, Bool.not_false, Bool.or_true, ↓reduceIte, Bool.and_false,
          Bool.false_and]
        rfl
    · have h2' : ((pf.openings.headD default).base.length != (dedupSorted (qIdx.mergeSort (· ≤ ·))).length *
          2 ^ r.folds.headD 0) = true := bne_iff_ne.2 h2
      simp only [h2', Bool.true_or, ↓reduceIte, beq_eq_false_iff_ne.2 h2, Bool.false_and]
      rfl
  · simp [h1, Except.isOk, Except.toBool]

/-! ## List facts -/

theorem mem_sorted_queries (qIdx : List Nat) (q : Nat) (h : q ∈ dedupSorted (qIdx.mergeSort (· ≤ ·))) : q ∈ qIdx :=
  List.mem_mergeSort.1 (BinPcsCQuery.mem_ds_sub _ _ h)

theorem length_sorted_queries (qIdx : List Nat) : (dedupSorted (qIdx.mergeSort (· ≤ ·))).length ≤ qIdx.length :=
  Nat.le_trans (BinPcsCQuery.length_ds_le _) (Nat.le_of_eq (List.length_mergeSort _))

theorem map_range_getD {α β : Type} (g : α → β) (l : List α) (d : α) :
    (List.range l.length).map (fun j => g (l.getD j d)) = l.map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < l.length := by simpa using h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-! ## The compiled query phase -/

section model

variable [Permutation] (ms : MerkleSuite) (r : Row) (pf : Proof) (claims : List (List E × E)) {Xw : List Nat}

local notation "W" => V (descriptorWords ms r ++ Xw) pf claims

omit [Permutation] in
/-- Stage `0`'s base symbols as the proof's values `pext 4 j`. -/
theorem pext4_eq (j : Nat) (hj : j < 2 ^ 64) :
    pextM pf 4 (UInt64.ofNat j) = ofLimb0 ((pf.openings.headD default).base.getD j zero) := by
  have hh : (pf.openings.headD default) = pf.openings.getD 0 default := by cases pf.openings <;> rfl
  rw [hh]
  simp [pextM, toNat_small hj]

theorem fold0_eq (hr : RowOk r) : fold W 0 = UInt64.ofNat (r.folds.headD 0) := by
  apply UInt64.toNat_inj.1
  have := hr.f0
  have := hr.d0
  rw [fold_model (Xw := Xw) ms r pf claims hr 0 (by have := hr.nst1; simp; omega), toNat_small (by omega)]
  show r.folds.getD 0 0 = _
  cases r.folds <;> rfl

theorem d0_eq (hr : RowOk r) : BinPcsC.d0 W = UInt64.ofNat (d0 r) := by
  apply UInt64.toNat_inj.1
  have hd0e : Spine.BinPcsVerify.d0 r = r.bitVars - 6 + r.logInvRate := rfl
  rw [d0_model (Xw := Xw) ms r pf claims hr, toNat_small (by have := hr.d0; omega), hd0e]

theorem wv1_eq (hr : RowOk r) : BinPcsC.wordVars W + 1 = UInt64.ofNat (wordVars r + 1) := by
  rw [← BinPcsCSigma.ofNat_add_one]; congr 1
  apply UInt64.toNat_inj.1
  have hwve : Spine.BinPcsVerify.wordVars r = r.bitVars - 6 := rfl
  rw [wordVars_model (Xw := Xw) ms r pf claims hr, toNat_small (by have := hr.bv70; omega)]; exact hwve.symm

theorem nStages_eq (hr : RowOk r) : nStages W = UInt64.ofNat r.folds.length := by
  apply UInt64.toNat_inj.1
  rw [nStages_model (Xw := Xw) ms r pf claims hr, toNat_small (by have := hr.nst; omega)]

/-- **The compiled query phase decides as `queryPhase`.** At the model instance over any
`Permutation`, with the twiddle table `rowWords (d0 r) (twBases …)` from word `pre.length`, the
fold challenges `rFold` (one pair per fold round) at scratch entries `c0 + 2 + 2 rr`,
`c0 + 3 + 2 rr`, the sorted drawn fiber indices `dedupSorted (qIdx.mergeSort …)` from word `qb`
and the commitment root the digest `rh` names, `queryStages` keeps the evaluation's verdict
exactly when `queryPhase` accepts.

Hypotheses: `RowOk r` and `Fits pf` (`wordsOk` and `decodeProof`), `ms` of a wire width; the
drawn indices below `2^(d0 - f0)` (`challengeIndex`); the token's layout and list lengths, which
`verifyBoundC_model` establishes from `algebra`, `twTable`, `msortGo` and `dedupGo`; and
`FinalCheckSpec` at the model's final check (`finalCheck_model`). -/
theorem queryStages_model (hr : RowOk r) (hfit : Fits pf) (hdb : ms.db ∈ digestWidths) (root : Bytes)
    (rFold : List (E × E)) (hrf : rFold.length = totalFolds r) (qIdx : List Nat)
    (hq24 : qIdx.length < 2 ^ 24) (hqlt : ∀ q ∈ qIdx, q < 2 ^ (d0 r - r.folds.headD 0))
    (pre : List UInt64) (hpre : pre.length < 2 ^ 40)
    (hfin : FinalCheckSpec ms r pf claims Xw pre (d0 r) (twBases (d0 r) (wordVars r + 1)).toList
      (finOf (finalCodeword r (twBases (d0 r) (wordVars r + 1)) pf.final)))
    (c0 : Nat) (hc0 : c0 + 3 + 2 * totalFolds r < 2 ^ 40) (tk : Tok) (X : List UInt64)
    (hws : tk.ws = pre ++ rowWords (d0 r) (twBases (d0 r) (wordVars r + 1)).toList ++ X)
    (hco : ∀ rr < totalFolds r, c0 + 3 + 2 * rr < tk.s.length ∧
      tk.s.getD (c0 + 2 + 2 * rr) zero = (rFold.toArray.getD rr (zero, zero)).1 ∧
      tk.s.getD (c0 + 3 + 2 * rr) zero = (rFold.toArray.getD rr (zero, zero)).2)
    (qb : Nat) (hqs : ∀ i < (dedupSorted (qIdx.mergeSort (· ≤ ·))).length,
      tk.ws.getD (qb + i) 0 = UInt64.ofNat ((dedupSorted (qIdx.mergeSort (· ≤ ·))).getD i 0))
    (hqbl : qb + (dedupSorted (qIdx.mergeSort (· ≤ ·))).length ≤ tk.ws.length)
    (rh : UInt64) (hrh : rh.toNat < tk.ds.length) (hroot : tk.ds.getD rh.toNat [] = root)
    (hs : tk.s.length < 2 ^ 39) (hwd : tk.ws.length + tk.ds.length < 2 ^ 54) :
    (queryStages (H := W) (UInt64.ofNat c0) (UInt64.ofNat pre.length) (UInt64.ofNat qb)
        (UInt64.ofNat (dedupSorted (qIdx.mergeSort (· ≤ ·))).length) rh tk).ok =
      (tk.ok && (queryPhase ms r root pf rFold pf.final qIdx).isOk) := by
  rw [queryPhase_eq ms r root pf rFold pf.final qIdx hrf]
  have hql := length_sorted_queries qIdx
  have hqlt' : ∀ q ∈ dedupSorted (qIdx.mergeSort (· ≤ ·)), q < 2 ^ (d0 r - r.folds.headD 0) :=
    fun q hq => hqlt q (mem_sorted_queries qIdx q hq)
  generalize dedupSorted (qIdx.mergeSort (· ≤ ·)) = qs at *
  obtain ⟨hLl, hL⟩ := twBases_facts r
  generalize hLd : (twBases (d0 r) (wordVars r + 1)).toList = L at *
  have hLa : twBases (d0 r) (wordVars r + 1) = L.toArray := by rw [← hLd, Array.toArray_toList]
  rw [hLa] at hfin ⊢
  have hd0e : Spine.BinPcsVerify.d0 r = r.bitVars - 6 + r.logInvRate := rfl
  have hwve : Spine.BinPcsVerify.wordVars r = r.bitVars - 6 := rfl
  have htfe : Spine.BinPcsVerify.totalFolds r = r.bitVars - 6 - r.finalVars := rfl
  have hd064 := hr.d0
  have hcons : r.folds = r.folds.headD 0 :: r.folds.tail := by
    have := hr.nst1; cases h : r.folds with
    | nil => rw [h] at this; simp at this
    | cons a l => rfl
  generalize hf0 : r.folds.headD 0 = f0 at *
  have hk16 : f0 ≤ 16 := hr.folds f0 (by rw [hcons]; exact List.mem_cons_self)
  have hsum : f0 + r.folds.tail.sum = totalFolds r := by
    have := hr.sum; rw [hcons, List.sum_cons] at this; rw [htfe]; exact this
  have hf0d : f0 ≤ d0 r := by have := hr.fv; omega
  have hk2 : 2 ^ f0 ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hk16
  have hq64 : ∀ q ∈ qs, q * 2 ^ f0 < 2 ^ 63 := by
    intro q hq
    have h1 := hqlt' q hq
    have h2 : 2 ^ (d0 r - f0) * 2 ^ f0 = 2 ^ d0 r := by rw [← Nat.pow_add]; congr 1; omega
    have h3 : 2 ^ d0 r ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos f0)
    omega
  have hqlt64 : ∀ q ∈ qs, q < 2 ^ 64 := fun q hq => by
    have := hq64 q hq; have := Nat.le_mul_of_pos_right q (Nat.two_pow_pos f0); omega
  -- the opening of stage 0
  have hh0 : (pf.openings.headD default) = pf.openings.getD 0 default := by cases pf.openings <;> rfl
  have hop : pf.openings.getD 0 default ∈ pf.openings ∨ pf.openings.getD 0 default = default := by
    rw [List.getD_eq_getElem?_getD]
    cases h : pf.openings[0]? with
    | none => exact Or.inr rfl
    | some o => exact Or.inl (List.mem_of_getElem? h)
  have hobnd : (pf.openings.headD default).base.length ≤ 2 ^ 20 ∧ (pf.openings.headD default).ext.length ≤ 2 ^ 20 ∧
      (pf.openings.headD default).sibs.length ≤ 2 ^ 20 := by
    rw [hh0]
    rcases hop with h | h
    · exact hfit.opens _ h
    · rw [h]; exact ⟨by decide, by decide, by decide⟩
  generalize hB : (pf.openings.headD default).base = B at *
  have hqmB : qs.length * 2 ^ f0 < 2 ^ 41 := by have := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_of_le_of_lt hql hq24)) hk2; omega
  -- the shape check
  unfold queryStages
  dsimp only
  rw [fold0_eq (Xw := Xw) ms r pf claims hr, hf0, nStages_eq (Xw := Xw) ms r pf claims hr, BinPcsCMerkle.shl_ofNat' (by omega) (by omega)]
  obtain ⟨hpw4, hpw5⟩ := BinPcsCQuery.m_pword45 (Xw := Xw) ms r pf claims 0 (by decide)
  rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl] at hpw4 hpw5
  have hpw05 : Ops.pword W 0 5 = UInt64.ofNat pf.openings.length := rfl
  have hcond : (Ops.pword W 0 5 == UInt64.ofNat r.folds.length && Ops.pword W 4 0 == UInt64.ofNat (qs.length * 2 ^ f0) &&
      Ops.pword W 5 0 == 0) = (pf.openings.length == r.folds.length && B.length == qs.length * 2 ^ f0 &&
        (pf.openings.headD default).ext.isEmpty) := by
    rw [hpw05, hpw4, hpw5, ← hh0, hB, BinPcsCClimb.beq_ofNat (by have := hfit.openings; omega) (by have := hr.nst; omega),
      BinPcsCClimb.beq_ofNat (by omega) (by omega), BinPcsCClimb.beq0_ofNat (by omega)]
    cases (pf.openings.headD default).ext <;> simp
  rw [hcond]
  by_cases hsh : (pf.openings.length == r.folds.length && B.length == qs.length * 2 ^ f0 &&
      (pf.openings.headD default).ext.isEmpty) = true
  · rw [if_pos hsh]
    simp only [Bool.and_eq_true, beq_iff_eq] at hsh
    obtain ⟨⟨h1, h2⟩, h3⟩ := hsh
    rw [d0_eq (Xw := Xw) ms r pf claims hr, BinPcsCClimb.sub_ofNat hf0d (by omega)]
    -- stage 0's Merkle check
    have hsplit := BinPcsCQuery.ws_split tk.ws qb (qs.map UInt64.ofNat) (fun i hi => by
      simp only [List.length_map] at hi
      rw [hqs i hi, BinPcsCStages.getD_at _ _ _ hi, BinPcsCStages.getD_at _ _ _ (by simpa using hi), List.getElem_map])
      (by simp; omega)
    obtain ⟨ws1, ds1, hms, hb1⟩ := BinPcsCMerkle.merkleStage_model (descriptorWords ms r ++ Xw) pf claims 0 (d0 r - f0) f0 0
      (by decide) (by omega) (by omega) (by simp only [BinPcsCClimb.sibsOf]; rw [← hh0]; omega) (tk.ws.take qb)
      (qs.map UInt64.ofNat) (tk.ws.drop (qb + (qs.map UInt64.ofNat).length)) tk hsplit (by simp; omega)
      (by simp; omega) (by omega) rh hrh
    simp only [List.length_take, List.length_map, Nat.min_eq_left (show qb ≤ tk.ws.length by omega)] at hms
    rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl] at hms
    rw [hms]
    have hroot0 : decide (BinPcsCMerkle.stageRootOk (descriptorWords ms r ++ Xw) pf 0 (d0 r - f0) 0 f0 (qs.map UInt64.ofNat) tk.s
        (tk.ds.getD rh.toNat [])) = root0Of ms r root pf qs := by
      unfold root0Of BinPcsCMerkle.stageRootOk
      rw [hroot, hf0, suiteW_descriptorWords ms r Xw hdb,
        ← BinPcsCMerkle.leaves_eq_model ms pf tk.s 0 f0 qs hqlt64 (by rw [hB]; exact h2)]
      simp only [BinPcsCClimb.sibsOf, hh0]
    rw [hroot0]
    generalize hok : (tk.ok && root0Of ms r root pf qs) = okv
    -- stage 0's symbols, as elements
    simp only [m_len, m_lenW]
    rw [pushExts_model (descriptorWords ms r ++ Xw) pf claims 4 (qs.length * 2 ^ f0) _ (by omega)]
    have hpush : (List.range (qs.length * 2 ^ f0)).map (fun j => pextM pf 4 (UInt64.ofNat j)) = B.map ofLimb0 := by
      rw [← h2, ← map_range_getD ofLimb0 B zero]
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      rw [pext4_eq pf j (by omega), hB]
    rw [hpush]
    simp only [List.length_append]
    rw [wv1_eq (Xw := Xw) ms r pf claims hr, ← hLl, BinPcsCFold.sub1_ofNat hr.nst1 (by have := hr.nst; omega)]
    -- stage 0's folds
    have hfg := BinPcsCStages.foldsGo_model (descriptorWords ms r ++ Xw) pf claims (d0 r) (by omega) L hL (by omega) pre hpre
      c0 f0 0 rFold.toArray hk16 (by omega) (by omega) qb tk.s.length qs
      (fun j => ((B.map ofLimb0).drop (j * 2 ^ f0)).take (2 ^ f0))
      (fun q hq => by have := hq64 q hq; omega)
      (fun j hj => by
        have hjk := BinPcsCStages.mul_succ_le (p := 2 ^ f0) hj
        simp only [List.length_take, List.length_drop, List.length_map]; omega)
      (by omega) (by omega) qs.length 0
      { tr := tk.tr, s := tk.s ++ B.map ofLimb0, ws := tk.ws ++ ws1, last := tk.last, ok := okv, ds := tk.ds ++ ds1 }
      (X ++ ws1) (by omega) (by rw [hws]; simp)
      (by simp only [List.length_append]; omega)
      (fun j hj => by
        show (tk.ws ++ ws1).getD _ _ = _
        rw [BinPcsCClimb.getD_append_left _ _ _ _ (by omega)]; exact hqs j hj)
      (fun j hj x hx => by
        show (tk.s ++ B.map ofLimb0).getD _ _ = _
        have hjk := BinPcsCStages.mul_succ_le (p := 2 ^ f0) hj
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt hx, List.getElem?_drop]
        congr 2; omega)
      (by simp only [List.length_append, List.length_map]; omega)
      (fun rr _ h2r => by
        obtain ⟨a1, a2, a3⟩ := hco rr (by omega)
        refine ⟨by simp only [List.length_append]; omega, ?_, ?_⟩
        · show (tk.s ++ _).getD _ _ = _; rw [BinPcsCClimb.getD_append_left _ _ _ _ (by omega), a2]
        · show (tk.s ++ _).getD _ _ = _; rw [BinPcsCClimb.getD_append_left _ _ _ _ (by omega), a3])
      (by
        simp only [List.length_append, List.length_map]
        have : qs.length * 2 ^ (f0 + 1) = qs.length * 2 ^ f0 * 2 := by rw [Nat.pow_succ, Nat.mul_assoc]
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show f0 + 1 ≤ 17 by omega)
        omega)
      (by simp only [List.length_append]; omega)
    obtain ⟨s2, ws2, hwl2, hsl2, hfe, hfv⟩ := hfg
    rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl] at hfe
    rw [hfe]
    simp only [Nat.zero_add] at hfv
    -- the stages after 0
    have hk1 : qs.length * 2 ^ (f0 + 1) = qs.length * 2 ^ f0 * 2 := by rw [Nat.pow_succ, Nat.mul_assoc]
    have hfl0 := BinPcsCQuery.length_zip_chunks (2 ^ f0) (Nat.two_pow_pos f0)
      (fun q f => foldFiber L.toArray rFold.toArray q f0 0 (f.map ofLimb0)) qs B h2
    have hst := BinPcsCQuery.stagesC_model (Xw := Xw) ms r pf claims hr hfit L hL (by omega) pre hpre c0 (totalFolds r) rFold.toArray
      hc0 (by have := hr.bv70; omega) _ hfin (r.folds.drop 1) 1 (d0 r - f0) f0 qb (tk.ws.length + ws1.length) qs
      (folds0Of L.toArray rFold.toArray pf f0 qs)
      { tr := tk.tr, s := tk.s ++ B.map ofLimb0 ++ s2, ws := tk.ws ++ ws1 ++ ws2, last := tk.last, ok := okv,
        ds := tk.ds ++ ds1 }
      (X ++ ws1 ++ ws2) rfl (Nat.le_refl 1)
      (by rw [List.drop_one]; omega) (by rw [List.drop_one]; have := hr.fv; omega) (by omega)
      (by rw [List.drop_one]; have := hr.fv; omega) hqlt'
      (by rw [hws]; simp)
      (fun rr hrr => by
        obtain ⟨a1, a2, a3⟩ := hco rr hrr
        refine ⟨by simp only [List.length_append]; omega, ?_, ?_⟩
        · show (tk.s ++ B.map ofLimb0 ++ s2).getD _ _ = _
          rw [List.append_assoc, BinPcsCClimb.getD_append_left _ _ _ _ (by omega), a2]
        · show (tk.s ++ B.map ofLimb0 ++ s2).getD _ _ = _
          rw [List.append_assoc, BinPcsCClimb.getD_append_left _ _ _ _ (by omega), a3])
      (fun i hi => by
        show (tk.ws ++ ws1 ++ ws2).getD _ _ = _
        rw [List.append_assoc, BinPcsCClimb.getD_append_left _ _ _ _ (by omega)]; exact hqs i hi)
      (by simp only [List.length_append]; omega) hqlt64 (by omega)
      (fun i hi => by
        show ((tk.ws ++ ws1 ++ ws2).getD _ 0).toNat < (tk.s ++ B.map ofLimb0 ++ s2).length
        have hA := BinPcsCClimb.getD_append_at (tk.ws ++ ws1) ws2 [] 0 i (by omega)
        simp only [List.append_nil, List.length_append] at hA
        rw [hA]
        have := (hfv i (by omega)).1
        simp only [List.length_append] at this ⊢
        omega)
      (fun i hi => by
        show (tk.s ++ B.map ofLimb0 ++ s2).getD ((tk.ws ++ ws1 ++ ws2).getD _ 0).toNat zero = _
        have hA := BinPcsCClimb.getD_append_at (tk.ws ++ ws1) ws2 [] 0 i (by omega)
        simp only [List.append_nil, List.length_append] at hA
        rw [hA]
        refine (hfv i (by omega)).2.trans ?_
        unfold folds0Of
        rw [hB, BinPcsCQuery.getD_zip_chunks (2 ^ f0) (Nat.two_pow_pos f0)
          (fun q f => foldFiber L.toArray rFold.toArray q f0 0 (f.map ofLimb0)) zero qs B h2 i hi,
          ← List.map_drop, ← List.map_take])
      (by simp only [List.length_append]; omega)
      (by unfold folds0Of; rw [hB]; exact hfl0)
      (by
        simp only [List.length_append, List.length_map, List.length_drop]
        have := hr.nst
        omega)
      (by simp only [List.length_append, List.length_drop]; have := hr.nst; omega)
    simp only [List.length_drop] at hst
    rw [show UInt64.ofNat 1 = (1 : UInt64) from rfl] at hst
    rw [hst, suiteW_descriptorWords ms r Xw hdb, List.drop_one, ← hok]
    simp only [h1, h2, h3, beq_self_eq_true, Bool.true_and, Bool.and_assoc]
  · simp only [Bool.not_eq_true] at hsh
    rw [if_neg (by rw [hsh]; decide), BinPcsCClimb.m_refuse]
    simp only [hsh, Bool.false_and, Bool.and_false]

end model

/-! ## The compiled verifier -/

theorem sampleQueries_lt [Permutation] (bits : Nat) :
    ∀ (n : Nat) (t : Transcript), ∀ q ∈ (Spine.BinPcsVerify.sampleQueries bits n t).1, q < 2 ^ bits
  | 0, _, q, hq => by simp [Spine.BinPcsVerify.sampleQueries] at hq
  | n + 1, t, q, hq => by
    simp only [Spine.BinPcsVerify.sampleQueries, List.mem_cons] at hq
    rcases hq with rfl | hq
    · unfold Transcript.challengeIndex
      dsimp only
      split
      · exact Nat.two_pow_pos _
      · exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact sampleQueries_lt bits n _ q hq

theorem isOk_iff_unit {ε : Type} (e : Except ε Unit) : e.isOk = true ↔ e = .ok () := by
  cases e <;> simp [Except.isOk, Except.toBool]

/-- `verifyAt`'s verdict at the coins `c` on claims and a proof of the row's shape: the checks
before the query phase, then `queryPhase`. -/
theorem verifyAt_isOk [Permutation] (ms : MerkleSuite) (r : Row) (root : Bytes) (claims : List (List E × E))
    (pf : Proof) (c : Coins) (hcb : claimsBad r claims = false) (hsb : shapeBad r claims pf = false) :
    (verifyAt ms r root claims pf c).isOk =
      (decide (colsOk claims pf = true ∧ sumcheckOk r claims pf c = true ∧
          (r.powBits = 0 → pf.nonce = 0) ∧ c.powWord % 2 ^ r.powBits = 0 ∧ pf.canopies = []) &&
        (queryPhase ms r root pf (c.rs.take (totalFolds r)) pf.final c.qIdx).isOk) := by
  apply Bool.eq_iff_iff.2
  rw [isOk_iff_unit, verifyAt_ok_iff, Bool.and_eq_true, decide_eq_true_iff, isOk_iff_unit]
  simp only [hcb, hsb, true_and, and_assoc]

section entry

variable [Permutation] (ms : MerkleSuite) (r : Row) (pf : Proof) (claims : List (List E × E)) {Xw : List Nat}

local notation "W" => V (descriptorWords ms r ++ Xw) pf claims

variable (Xw) in
/-- The compiled verifier after its checks before the query phase (`verifyBoundC`'s and
`verifyBoundWC`'s common part): the twiddle table, the drawn indices sorted and without repeats,
the query phase. -/
def tailC (c0 w0 rh : UInt64) (t : Tok) : Tok :=
  let tb := Ops.lenW (H := W) t
  let t := twTable (H := W) t
  let t := msortGo (H := W) (w0 + 1) (queries W) t
  let qb := Ops.lenW (H := W) t
  let t := dedupGo (H := W) t (qb - queries W) 0 (queries W) t
  queryStages (H := W) c0 tb qb (Ops.lenW (H := W) t - qb) rh t

theorem verifyBoundC_eq (rh : UInt64) (tk : Tok) :
    verifyBoundC (H := W) rh tk = if wordsOk W && room (H := W) tk && claimsOk W && shapeOk W then
      tailC ms r pf claims Xw (Ops.len (H := W) (bindC (H := W) rh tk)) (Ops.lenW (H := W) (bindC (H := W) rh tk)) rh
        (algebra (H := W) (bindC (H := W) rh tk))
      else refuse (H := W) tk := rfl

/-- **The compiled verifier's part after the checks before the query phase decides as
`queryPhase`.** At the model instance over any `Permutation`, on a row with `rowOk`, a suite of a
wire width, a proof `decodeProof` returns with the row's final length, and the token the checks
before the query phase leave (`BinPcsCAlgebra.algebra_model`: the coins `c` pushed after the
token's scratch list, the grinding word and the drawn indices after its word list, any verdict
`ok1`): `tailC` keeps `ok1` exactly when `queryPhase` accepts at those coins. -/
theorem tail_model (hr : rowOk r = true) (hdb : ms.db ∈ digestWidths) (bytes : Bytes)
    (hdec : decodeProof ms.db bytes = some pf) (root : Bytes) (tk : Tok) (hl : tk.s.length < 2 ^ 29)
    (hw : tk.ws.length < 2 ^ 29) (hds : tk.ds.length < 2 ^ 29) (rh : UInt64) (hrh : rh.toNat < tk.ds.length)
    (hroot : tk.ds.getD rh.toNat [] = root) (c : Coins) (hcrs : c.rs.length = r.bitVars - 6)
    (hql : c.qIdx.length = r.queries) (hqlt : ∀ q ∈ c.qIdx, q < 2 ^ (d0 r - r.folds.headD 0))
    (hfinal : pf.final.length = 2 ^ r.finalVars + 1) (tr' : Transcript) (last' : UInt64) (sx : List E)
    (wsx : List UInt64) (hsxl : sx.length < 2 ^ 26) (hwxl : wsx.length = 4160) (ok1 : Bool) :
    (tailC ms r pf claims Xw (UInt64.ofNat tk.s.length) (UInt64.ofNat tk.ws.length) rh
      { tr := tr', s := tk.s ++ c.eta :: c.alpha :: BinPcsCCoins.pairsFlat c.rs ++ sx,
        ws := tk.ws ++ (c.powWord :: c.qIdx).map UInt64.ofNat ++ wsx, last := last', ok := ok1, ds := tk.ds }).ok =
      (ok1 && (queryPhase ms r root pf (c.rs.take (totalFolds r)) pf.final c.qIdx).isOk) := by
  have hr' := RowOk.of hr
  have hfit := BinPcsCFits.decodeProof_fits ms.db bytes pf hdec
  unfold tailC
  simp only []
  have hrq := hr'.q
  have hqq : r.queries * r.queries ≤ 2 ^ 48 :=
    Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hrq) (Nat.le_of_lt hrq)) (by decide)
  have hcrs' : c.rs.length = r.bitVars - 6 := hcrs
  have htf : totalFolds r ≤ r.bitVars - 6 := by
    show r.bitVars - 6 - r.finalVars ≤ _; omega
  obtain ⟨hLl, -⟩ := twBases_facts r
  have hrwl := BinPcsCTwiddle.rowWords_length (d0 r) (twBases (d0 r) (wordVars r + 1)).toList
  rw [hLl] at hrwl
  have hd0e : Spine.BinPcsVerify.d0 r = r.bitVars - 6 + r.logInvRate := rfl
  have hwve : Spine.BinPcsVerify.wordVars r = r.bitVars - 6 := rfl
  have hrwb : (wordVars r + 1) * (d0 r + 1) ≤ 65 * 64 :=
    Nat.mul_le_mul (by have := hr'.bv70; omega) (by have := hr'.d0; omega)
  -- the twiddle table
  generalize hP : tk.ws ++ List.map UInt64.ofNat (c.powWord :: c.qIdx) ++ wsx = P at *
  have hPl : P.length = tk.ws.length + 1 + r.queries + 4160 := by rw [← hP]; simp [hql, hwxl]; omega
  rw [BinPcsCTwiddle.twTable_model (Xw := Xw) ms r hr pf claims _ (by show P.length < _; omega)]
  generalize hR : rowWords (Spine.BinPcsVerify.d0 r) (twBases (Spine.BinPcsVerify.d0 r) (Spine.BinPcsVerify.wordVars r + 1)).toList = R at hrwl
  generalize hT2 : ({ tr := tr', s := tk.s ++ c.eta :: c.alpha :: BinPcsCCoins.pairsFlat c.rs ++ sx, ws := P ++ R, last := last', ok := ok1, ds := tk.ds } : Tok) = T2
  have hT2ws : T2.ws = P ++ R := by rw [← hT2]
  have hT2s : T2.s = tk.s ++ c.eta :: c.alpha :: BinPcsCCoins.pairsFlat c.rs ++ sx := by rw [← hT2]
  have hT2ok : T2.ok = ok1 := by rw [← hT2]
  have hT2ds : T2.ds = tk.ds := by rw [← hT2]
  have htb : ({ tr := tr', s := tk.s ++ c.eta :: c.alpha :: BinPcsCCoins.pairsFlat c.rs ++ sx, ws := P, last := last', ok := ok1, ds := tk.ds } : Tok).ws.length = P.length := rfl
  rw [m_lenW _ _ _ ({ tr := tr', s := tk.s ++ c.eta :: c.alpha :: BinPcsCCoins.pairsFlat c.rs ++ sx, ws := P, last := last', ok := ok1, ds := tk.ds } : Tok), htb]
  -- the drawn indices sorted, without repeats
  have hw0 : UInt64.ofNat tk.ws.length + 1 = UInt64.ofNat (tk.ws.length + 1) := BinPcsCClimb.ofNat_p1 _
  have hqW : queries W = UInt64.ofNat r.queries := by
    apply UInt64.toNat_inj.1; rw [queries_model (Xw := Xw) ms r pf claims hr', toNat_small (by omega)]
  rw [hw0, hqW]
  obtain ⟨mid, hms, hmidl, hdd⟩ := BinPcsCQuerySort.sortQ_model (descriptorWords ms r ++ Xw) pf claims T2
    (tk.ws ++ [UInt64.ofNat c.powWord]) (c.qIdx.map UInt64.ofNat) (wsx ++ R)
    (by rw [hT2ws, ← hP]; simp) (by rw [hT2ws]; simp only [List.length_append, List.length_map, hql]; omega)
  simp only [List.length_append, List.length_singleton, List.length_map, hql] at hms hdd hmidl
  rw [hms]
  have hlw3 : Ops.lenW (H := W) ({ T2 with ws := T2.ws ++ mid } : Tok) = UInt64.ofNat (T2.ws.length + mid.length) := by
    rw [m_lenW, List.length_append]
  rw [hlw3, hdd]
  have hsq : BinPcsCQuerySort.sortedQ (c.qIdx.map UInt64.ofNat) = dedupSorted (c.qIdx.mergeSort (· ≤ ·)) := by
    unfold BinPcsCQuerySort.sortedQ
    congr 2
    rw [List.map_map]
    conv => rhs; rw [← List.map_id c.qIdx]
    apply List.map_congr_left
    intro q hq
    have := hqlt q hq
    have := hr'.d0
    have : 2 ^ (d0 r - r.folds.headD 0) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [Function.comp, id]; rw [toNat_small (by omega)]
  rw [hsq]
  generalize hsqd : dedupSorted (c.qIdx.mergeSort (· ≤ ·)) = sq
  have hsql : sq.length ≤ r.queries := by rw [← hsqd, ← hql]; exact length_sorted_queries _
  have hlw4 : Ops.lenW (H := W) ({ T2 with ws := T2.ws ++ mid ++ sq.map UInt64.ofNat } : Tok) -
      UInt64.ofNat (T2.ws.length + mid.length) = UInt64.ofNat sq.length := by
    rw [m_lenW, show (T2.ws ++ mid ++ sq.map UInt64.ofNat).length = (T2.ws.length + mid.length) + sq.length by
      simp [Nat.add_assoc], BinPcsCClimb.sub_ofNat (Nat.le_add_right _ _) (by simp [hT2ws]; omega),
      Nat.add_sub_cancel_left]
  rw [hlw4]
  -- the query phase
  have hq := queryStages_model (Xw := Xw) ms r pf claims hr' hfit hdb root (c.rs.take (totalFolds r))
    (by simp [hcrs']; omega) c.qIdx (by omega) hqlt P (by omega)
    (finalCheck_model (Xw := Xw) ms r pf claims hr' hfinal P (by omega)) tk.s.length
    (by have := hr'.bv70; omega) { T2 with ws := T2.ws ++ mid ++ sq.map UInt64.ofNat } (mid ++ sq.map UInt64.ofNat)
    (by show T2.ws ++ mid ++ _ = _; rw [hT2ws, hR]; simp)
    (fun rr hrr => by
      obtain ⟨a1, a2⟩ := BinPcsCAlgebra.coin_at tk.s sx c.eta c.alpha c.rs rr (by omega)
      have hg : (c.rs.take (totalFolds r)).toArray.getD rr (zero, zero) = c.rs.getD rr (zero, zero) := by
        rw [BinPcsCTwiddle.array_getD_toList, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_take, if_pos hrr]
      show _ < T2.s.length ∧ T2.s.getD _ zero = _ ∧ T2.s.getD _ zero = _
      rw [hT2s, hg]
      refine ⟨by simp [BinPcsCCoins.pairsFlat_length, hcrs']; omega, a1, ?_⟩
      rw [show tk.s.length + 3 + 2 * rr = tk.s.length + 2 + 2 * rr + 1 by omega, a2])
    (T2.ws.length + mid.length)
    (by
      rw [hsqd]
      intro i hi
      show (T2.ws ++ mid ++ _).getD _ 0 = _
      have hA := BinPcsCClimb.getD_append_at (T2.ws ++ mid) (sq.map UInt64.ofNat) [] 0 i (by simpa using hi)
      simp only [List.append_nil, List.length_append] at hA
      rw [hA, BinPcsCStages.getD_at _ _ _ (by simpa using hi), BinPcsCStages.getD_at _ _ _ hi, List.getElem_map])
    (by rw [hsqd]; show _ ≤ (T2.ws ++ mid ++ _).length; simp only [List.length_append, List.length_map]; omega)
    rh (by show rh.toNat < T2.ds.length; rw [hT2ds]; exact hrh) (by show T2.ds.getD _ _ = _; rw [hT2ds]; exact hroot)
    (by show T2.s.length < _; rw [hT2s]; simp [BinPcsCCoins.pairsFlat_length, hcrs']; have := hr'.bv70; omega)
    (by
      show (T2.ws ++ mid ++ _).length + T2.ds.length < _
      simp only [List.length_append, List.length_map, hT2ws, hT2ds, hPl]
      omega)
  rw [hsqd] at hq
  rw [hq]
  show (T2.ok && _) = _
  rw [hT2ok]

/-- **The compiled verifier decides as `BinPcsVerify.verifyAt` at the coins of its binding.** At
the model instance over any `Permutation`, for every Merkle suite of a wire width, every row with
`rowOk` (every row a descriptor names), every claim list a machine holds, every proof
`decodeProof` returns (`BinPcsProof::from_bytes`, the named precondition the Rust discharges),
every token with lists shorter than `2^29` (the Rust starts from empty lists and the root), the
root the digest `rh` names, every statement that starts with the row's descriptor (`Xw` the words
after it) and the transcript `T` the statement's binding leaves on claims the code takes (`hb`,
given by `BinPcsCWords.bindC_inProof` inside a proof and `BinPcsCBare.bindC_bare` for a bare
opening): `verifyBoundC` keeps `ok` exactly when it was set and `verifyAt` accepts at the coins
`coinsFrom` draws from `T`. The final codeword's check is proved on both of its branches
(`BinPcsCFinalWhole.finalCheck_model`). -/
theorem verifyBoundC_model (hr : rowOk r = true) (hdb : ms.db ∈ digestWidths) (bytes : Bytes)
    (hdec : decodeProof ms.db bytes = some pf) (hcs : claims.length < 2 ^ 64 ∧ ∀ cl ∈ claims, cl.1.length < 2 ^ 64)
    (root : Bytes) (tk : Tok) (hl : tk.s.length < 2 ^ 29) (hw : tk.ws.length < 2 ^ 29) (hds : tk.ds.length < 2 ^ 29)
    (rh : UInt64) (hrh : rh.toNat < tk.ds.length) (hroot : tk.ds.getD rh.toNat [] = root) (T : Transcript)
    (hb : claimsBad r claims = false → bindC (H := W) rh tk = { tk with tr := T }) :
    (verifyBoundC (H := W) rh tk).ok = (tk.ok && (verifyAt ms r root claims pf (coinsFrom ms r pf T)).isOk) := by
  rw [verifyBoundC_eq, BinPcsCCoins.wordsOk_model (Xw := Xw) pf claims ms r hr,
    BinPcsCAlgebra.room_true (Xw := Xw) ms r pf claims tk (by omega) (by omega),
    BinPcsCChecks.claimsOk_model (Xw := Xw) ms r hr pf claims hcs.1 hcs.2,
    BinPcsCFits.shapeOk_model_of_decode (Xw := Xw) ms r hr claims ms.db bytes pf hdec hcs.1]
  cases hcb : claimsBad r claims
  · cases hsb : shapeBad r claims pf
    · simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
      rw [verifyAt_isOk ms r root claims pf _ hcb hsb, hb hcb]
      have hfinal : pf.final.length = 2 ^ r.finalVars + 1 := by
        have h := hsb
        simp only [shapeBad, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
        exact h.1.2
      obtain ⟨tk0, htk0⟩ : ∃ tk0 : Tok, tk0 = { tk with tr := T } := ⟨_, rfl⟩
      rw [← htk0]
      have hl0 : tk0.s.length < 2 ^ 29 := by rw [htk0]; exact hl
      have hw0 : tk0.ws.length < 2 ^ 29 := by rw [htk0]; exact hw
      have hds0 : tk0.ds.length < 2 ^ 29 := by rw [htk0]; exact hds
      have hrh0 : rh.toNat < tk0.ds.length := by rw [htk0]; exact hrh
      have hroot0 : tk0.ds.getD rh.toNat [] = root := by rw [htk0]; exact hroot
      have hok0 : tk0.ok = tk.ok := by rw [htk0]
      have htr0 : tk0.tr = T := by rw [htk0]
      obtain ⟨tr', last', sx, wsx, hsxl, hwxl, he⟩ := BinPcsCAlgebra.algebra_model (Xw := Xw) ms r pf claims hr hdb bytes hdec hcs
        hcb hsb tk0 hl0 hw0
      rw [htr0] at he
      have hcrs := (BinPcsCAlgebra.coinsFrom_facts ms r pf hr T).1
      have hql : (coinsFrom ms r pf T).qIdx.length = r.queries := by
        rw [BinPcsCCoins.coinsFrom_eq (pf := pf)]; exact BinPcsCCoins.sampleQueries_length _ _ _
      have hqlt : ∀ q ∈ (coinsFrom ms r pf T).qIdx, q < 2 ^ (d0 r - r.folds.headD 0) := by
        rw [BinPcsCCoins.coinsFrom_eq (pf := pf)]; exact sampleQueries_lt _ _ _
      rw [he, m_len, m_lenW, tail_model ms r pf claims hr hdb bytes hdec root tk0 hl0 hw0 hds0 rh hrh0 hroot0 _ hcrs hql hqlt
        hfinal tr' last' sx wsx hsxl hwxl, Bool.and_assoc, hok0]
    · simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, BinPcsCClimb.m_refuse]
      simp [verifyAt, hcb, hsb, Except.isOk, Except.toBool]
  · simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, BinPcsCClimb.m_refuse]
    simp [verifyAt, hcb, Except.isOk, Except.toBool]

end entry

#assert_std_axioms queryPhase_eq mem_sorted_queries length_sorted_queries
  map_range_getD pext4_eq fold0_eq d0_eq wv1_eq nStages_eq queryStages_model sampleQueries_lt
  isOk_iff_unit verifyAt_isOk verifyBoundC_eq tail_model verifyBoundC_model

end Dsig.Verifier.BinPcsCVerify
