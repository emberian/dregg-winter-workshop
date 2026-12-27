-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningMarkPos
import Dsig.Spine.OpeningClaimCount

/-!
# Reading a fixed number of claims from the past permutation log

Recover the statement suffix and lane words, then read the completed
folds, sum-check messages and terminal nonce. Earlier replies come from
the marked blocks. The current reply is never part of the input.
-/

namespace Dsig.Spine.OpeningFs.Query.Unrecovered

open Dsig.Emit Dsig.Emit.Duplex Dsig.BinField Dsig.Piop CommRingOps
open Dsig.Spine Dsig.Spine.BinPcsVerify Dsig.Spine.FiatShamir Dsig.Spine.FiatShamir.Lazy
open Dsig.Spine.OpeningIop Dsig.Spine.OpeningFs Dsig.Spine.OpeningFs.Query
open Dsig.Spine.OpeningFs.Query.Schedule
open Dsig.Spine.OpeningExtract (capacity zeroCapacity xorBytes extract0)
open Dsig.Spine.OpeningExtractHonest
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem decode_lanes_eq (ls : List (List E)) (h64 : ∀ a ∈ ls, a.length = 64) :
    (List.range ls.length).map (fun k =>
      decodeExts 64 (((ls.flatMap extWords).map UInt64.ofNat).drop (320 * k))) = ls := by
  suffices aux : ∀ (xs : List (List E)) (tail : List UInt64), (∀ a ∈ xs, a.length = 64) →
      (List.range xs.length).map (fun k =>
        decodeExts 64 (((xs.flatMap extWords).map UInt64.ofNat ++ tail).drop (320 * k))) = xs by
    simpa only [List.append_nil] using aux ls [] h64
  intro xs
  induction xs with
  | nil => intro _ _; rfl
  | cons a xs ih =>
    intro tail hall
    have ha : a.length = 64 := hall a List.mem_cons_self
    have h320 : ((extWords a).map UInt64.ofNat).length = 320 := by
      rw [List.length_map, ext_length, ha]
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero,
      List.drop_zero, List.flatMap_cons, List.map_append, List.append_assoc]
    have hhead : decodeExts 64 ((extWords a).map UInt64.ofNat ++ ((xs.flatMap extWords).map UInt64.ofNat ++ tail)) = a := by
      rw [← ha]; exact decodeExts_extWords a _
    rw [hhead]
    congr 1
    apply Eq.trans _ (ih tail (fun b hb => hall b (List.mem_cons_of_mem _ hb)))
    apply List.map_congr_left
    intro k _
    ·
      simp only [Function.comp_def]
      congr 1
      rw [show 320 * (k + 1) = 320 + 320 * k by omega, ← List.drop_drop, List.drop_left' h320]

private theorem decode_roundWords_true (pf : Proof) (j : Nat) (tail : List UInt64) :
    let ws := (roundWords pf true j).map UInt64.ofNat ++ tail
    (decodeExt ws, decodeExt (ws.drop 5)) = pf.sumcheck.getD j (zero, zero) ∧
    (decodeExt (ws.drop 10), decodeExt (ws.drop 15)) = pf.terms.getD j (zero, zero) := by
  intro ws
  have h5 (x : E) : ((limbWords x).map UInt64.ofNat).length = 5 := by
    rw [List.length_map, limbWords, List.length_map]; exact x.2
  have hws : ws = (limbWords (pf.sumcheck.getD j (zero, zero)).1).map UInt64.ofNat ++
      ((limbWords (pf.sumcheck.getD j (zero, zero)).2).map UInt64.ofNat ++
      ((limbWords (pf.terms.getD j (zero, zero)).1).map UInt64.ofNat ++
      ((limbWords (pf.terms.getD j (zero, zero)).2).map UInt64.ofNat ++ tail))) := by
    simp only [ws, roundWords, ↓reduceIte, extWords, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.append_assoc]
  have hd5 : ws.drop 5 = (limbWords (pf.sumcheck.getD j (zero, zero)).2).map UInt64.ofNat ++
      ((limbWords (pf.terms.getD j (zero, zero)).1).map UInt64.ofNat ++
      ((limbWords (pf.terms.getD j (zero, zero)).2).map UInt64.ofNat ++ tail)) := by
    rw [hws, List.drop_left' (h5 _)]
  have hd10 : ws.drop 10 = (limbWords (pf.terms.getD j (zero, zero)).1).map UInt64.ofNat ++
      ((limbWords (pf.terms.getD j (zero, zero)).2).map UInt64.ofNat ++ tail) := by
    rw [show (10 : Nat) = 5 + 5 by decide, ← List.drop_drop, hd5, List.drop_left' (h5 _)]
  have hd15 : ws.drop 15 = (limbWords (pf.terms.getD j (zero, zero)).2).map UInt64.ofNat ++ tail := by
    rw [show (15 : Nat) = 10 + 5 by decide, ← List.drop_drop, hd10, List.drop_left' (h5 _)]
  rw [hd5, hd10, hd15, hws, decodeExt_limbWords, decodeExt_limbWords, decodeExt_limbWords, decodeExt_limbWords]
  exact ⟨rfl, rfl⟩

private theorem decode_roundWords_false (pf : Proof) (j : Nat) (tail : List UInt64) :
    let ws := (roundWords pf false j).map UInt64.ofNat ++ tail
    (decodeExt ws, decodeExt (ws.drop 5)) = pf.sumcheck.getD j (zero, zero) := by
  intro ws
  have h5 (x : E) : ((limbWords x).map UInt64.ofNat).length = 5 := by
    rw [List.length_map, limbWords, List.length_map]; exact x.2
  have hws : ws = (limbWords (pf.sumcheck.getD j (zero, zero)).1).map UInt64.ofNat ++
      ((limbWords (pf.sumcheck.getD j (zero, zero)).2).map UInt64.ofNat ++ tail) := by
    simp only [ws, roundWords, Bool.false_eq_true, ↓reduceIte, extWords, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_append, List.append_assoc]
  have hd5 : ws.drop 5 = (limbWords (pf.sumcheck.getD j (zero, zero)).2).map UInt64.ofNat ++ tail := by
    rw [hws, List.drop_left' (h5 _)]
  rw [hd5, hws, decodeExt_limbWords, decodeExt_limbWords]

private theorem decodeFoldRound_eq (r : Row) (pf : Proof) (j : Nat) :
    let bs := foldRoundBlocks r pf j
    let res := decodeFoldRound r j (bs.getD 0 (false, [])).2 (bs.getD 1 (false, [])).2
    res.2.1 = pf.sumcheck.getD j (zero, zero) ∧ res.2.2 = pf.terms.getD j (zero, zero) := by
  intro bs res
  have hjoin : (bs.getD 0 (false, [])).2 ++ (bs.getD 1 (false, [])).2 =
      (match stageStartIdx r j with
        | some s => (digWords r.target.digestBytes (pf.roots.getD (s - 1) [])).map UInt64.ofNat
        | none => []) ++ (roundWords pf true j).map UInt64.ofNat := by
    unfold bs foldRoundBlocks
    dsimp only
    exact List.take_append_drop 16 _
  unfold res decodeFoldRound
  dsimp only
  rw [hjoin]
  cases h : stageStartIdx r j with
  | none =>
    simp only [List.nil_append]
    simpa only [List.append_nil] using decode_roundWords_true pf j []
  | some s =>
    have hprelen : ((digWords r.target.digestBytes (pf.roots.getD (s - 1) [])).map UInt64.ofNat).length =
        r.target.digestBytes / 8 := by
      simp [digWords]
    simp only [List.drop_left' hprelen]
    simpa only [List.append_nil] using decode_roundWords_true pf j []

/-! ## Main theorem: `parseK r K` satisfies `Schedule.Reads` -/

theorem parseK_eq_label (r : Row) (hr : r.shapeOk = true) (pre : Nat) (K : Nat)
    (A : Strategy Output) (p pinv : S → S)
    (left : ∀ x, pinv (p x) = x) (right : ∀ y, p (pinv y) = y)
    (clean : badAfter r.target.digestBytes p pinv (verifier r pre) A = false)
    (he : eligible r pre (A.run p pinv).1)
    (acc : Accepts p r (A.run p pinv).1)
    (hK : (A.run p pinv).1.claims.length = K)
    (hnonce : (A.run p pinv).1.pf.nonce < 2 ^ 64) :
    Reads r pre A (merkleCont r) (traceOracles r pre A) (parseK r K) p pinv := by
  let o := (A.run p pinv).1
  let B := finish (verifier r pre) A
  let L := (B.run p pinv).2
  let db := r.target.digestBytes
  have hdb : db ≤ 48 := by unfold db; cases r.target <;> decide
  have hdvd8 : 8 ∣ db := by unfold db; cases r.target <;> decide
  have hsf := shape_facts r hr
  have hpos := hsf.2.2.2.2.1
  have hcl : claimsBad r o.claims = false := he.2.2.1
  have hsh : shapeBad r o.claims o.pf = false := he.2.2.2.1
  have hwf : WellFormed r o := he.2.1
  have hcl_facts := claims_facts r o.claims hcl
  have hK1 : 1 ≤ K := by
    rw [← hK]
    simp only [claimsBad, Bool.or_eq_false_iff, List.isEmpty_eq_false_iff] at hcl
    cases hc : o.claims with
    | nil => exact absurd hc hcl.1.1
    | cons _ _ => simp
  have hK1024 : K ≤ 1024 := hK ▸ hcl_facts.1
  have hshape : o.pf.lanes.length = K ∧ o.pf.sumcheck.length = wordVars r ∧
      o.pf.terms.length = totalFolds r ∧ o.pf.final.length = 2 ^ r.finalVars + 1 := by
    simp only [shapeBad, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hsh
    exact ⟨hsh.1.1.1.1.1.trans hK, hsh.1.1.1.1.2, hsh.1.1.2, hsh.1.2⟩
  have hroots_len := accepts_roots_length r o p hwf acc
  have good := (hit_badTest_of_badAfter db p pinv (verifier r pre) A clean).1
  have hsub := tape_sub r pre A p pinv he
  let seg := buildTapeSegments r o hr hwf hcl hsh
  let ts := tapeStates p (tape r o) {}
  have hts_len : ts.length = (tape r o).length := tapeStates_length _ _ _
  intro i hi
  let m := markPos r seg.stmtTape.length K i
  have Kpos : 1 ≤ o.claims.length := (accepts_count r o p acc).1
  have hcount : o.claims.length = K := hK
  have hm_lt : m < (tape r o).length := by
    simpa only [m, hcount] using markPos_lt_tape r hr o seg Kpos i hi
  have hm_ts : m < ts.length := by rw [hts_len]; exact hm_lt
  let x := (startInputs r o p).getD i {}
  have hx_eq : x = (ts[m]'hm_ts).2.1 := by
    simpa only [x, m, hcount,ts] using startInputs_eq_markPos r hr o p seg Kpos i hi
  let chain := (ts.take m).map (fun t => (t.1, some t.2.2)) ++ [((ts[m]'hm_ts).1, none)]
  have hwalk : walkChain (prior L x) x = some chain := by
    rw [hx_eq]
    exact walkChain_tape db p pinv B left right good (tape r o) (tape_short _ _) hsub m hm_ts
  have hchain_len : chain.length = m + 1 := by
    simp only [chain, List.length_append, List.length_map, List.length_take, List.length_singleton]
    omega
  have hchain_blocks : chain.map Prod.fst = ((tape r o).take (m + 1)).map Prod.snd := by
    have hts_take : (ts.take m).map Prod.fst ++ [(ts[m]'hm_ts).1] = ((tape r o).take (m + 1)).map Prod.snd := by
      have xt : ts.take (m + 1) = ts.take m ++ [ts[m]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hm_ts, Option.toList_some]
      rw [← List.map_singleton, ← List.map_append, ← xt,
        List.map_take, tapeStates_blocks, List.map_take]

    simpa only [chain, List.map_append, List.map_map, Function.comp_def, List.map_singleton] using hts_take
  have hdetect : detectRound r (chain.map Prod.fst) = some i := by
    rw [hchain_blocks]
    simpa only [m,hcount] using detectRound_markPos r hr o seg Kpos i hi
  have hstmtCnt : chain.length - 20 * K - afterRound0Blocks r i = seg.stmtTape.length := by
    rw [hchain_len]; unfold m markPos; omega
  have hnot_short : ¬ (chain.length ≤ 20 * K + afterRound0Blocks r i) := by
    have := seg.stmt_len_ge; rw [hchain_len]; unfold m markPos; omega
  have hchain_get_block : ∀ idx (hidx : idx < m + 1),
      (chain.getD idx ([], none)).1 = ((tape r o)[idx]'(by omega)).2 := by
    intro idx hidx
    have hidx' : idx < (chain.map Prod.fst).length := by rw [List.length_map, hchain_len]; exact hidx
    have h1 : (chain.getD idx ([], none)).1 = (chain.map Prod.fst)[idx]'hidx' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hchain_len]; exact hidx),
        Option.getD_some, List.getElem_map]
    rw [h1]
    simp only [hchain_blocks, List.getElem_map, List.getElem_take]
  have hchain_get_out : ∀ idx (hidx : idx < m),
      (chain.getD idx ([], none)).2 = some (p (ts[idx]'(by omega)).2.1) := by
    intro idx hidx
    have hlt_take : idx < ((ts.take m).map fun t => (t.1, some t.2.2)).length := by
      rw [List.length_map, List.length_take]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hchain_len]; omega), Option.getD_some]
    simp only [chain, List.getElem_append_left hlt_take, List.getElem_map, List.getElem_take]
    exact congrArg some (tapeStates_getElem_arg p (tape r o) {} idx (by omega)).2.1
  -- Segment slices of `chain`
  let stmtCnt := seg.stmtTape.length
  let lanesCnt := 20 * K
  let stmtChain := chain.take stmtCnt
  let laneChain := (chain.drop stmtCnt).take lanesCnt
  let afterChain := chain.drop (stmtCnt + lanesCnt)
  have hlanes_len : seg.lanesTape.length = lanesCnt := by rw [seg.lanes_len, hK]
  have hfold_len : seg.foldTape.length = 2 * totalFolds r := by rw [seg.fold_eq, foldTape_length]
  have hstmt_blocks : stmtChain.map Prod.fst = seg.stmtTape.map Prod.snd := by
    rw [List.map_take, hchain_blocks, ← List.map_take, List.take_take,
      Nat.min_eq_left (show stmtCnt ≤ m + 1 by unfold stmtCnt m markPos; omega),
      seg.tape_eq]
    simp only [List.append_assoc]
    rw [List.take_left]
  have hlane_blocks : laneChain.map Prod.fst = seg.lanesTape.map Prod.snd := by
    rw [List.map_take, List.map_drop, hchain_blocks, ← List.map_drop, ← List.map_take,
      List.drop_take, List.take_take,
      Nat.min_eq_left (show lanesCnt ≤ m + 1 - stmtCnt by unfold stmtCnt lanesCnt m markPos; omega),
      seg.tape_eq]
    simp only [List.append_assoc]
    rw [List.drop_left, List.take_left' hlanes_len]
  have hafter_blocks : afterChain.map Prod.fst =
      ((seg.foldTape ++ seg.finalTape ++ seg.tailTape ++ seg.nonceTape).take (afterRound0Blocks r i)).map Prod.snd := by
    rw [List.map_drop, hchain_blocks, ← List.map_drop, List.drop_take,
      show m + 1 - (stmtCnt + lanesCnt) = afterRound0Blocks r i by unfold m markPos stmtCnt lanesCnt; omega,
      seg.tape_eq]
    simp only [List.append_assoc]
    rw [← List.append_assoc seg.stmtTape seg.lanesTape,
      List.drop_left' (by rw [List.length_append, hlanes_len])]

  -- Decode statement: `claims` and `root`
  let stmtWords := (stmtChain.map Prod.fst).flatten
  let stmtLen := (10 + r.folds.length) + 1 + 5 * (r.bitVars + 1) * K + db / 8
  have hdesc_len : (descriptorWords (.turboShake db) r).length = 10 + r.folds.length := by
    simp [descriptorWords]; omega
  have hclaims_w_len : (o.claims.flatMap claimWords).length = 5 * (r.bitVars + 1) * K := by
    have aux : ∀ cs : List (Claim E), (∀ cl ∈ cs, cl.1.length = r.bitVars) →
        (cs.flatMap claimWords).length = 5 * (r.bitVars + 1) * cs.length := by
      intro cs; induction cs with
      | nil => intro _; simp
      | cons c cs ih =>
        intro hall
        have hc := hall c List.mem_cons_self
        have h5 : c.2.1.length = 5 := c.2.2
        rw [List.flatMap_cons, List.length_append, claimWords, List.length_append, ext_length, hc,
          limbWords, List.length_map, h5, ih (fun cl hcl => hall cl (List.mem_cons_of_mem _ hcl)),
          List.length_cons]
        rw [Nat.mul_succ (5 * (r.bitVars + 1))]; omega
    rw [aux o.claims hcl_facts.2, hK]
  have hdig_len : (digWords db o.root).length = db / 8 := by simp [digWords]
  have hstmt_words_eq : stmtWords =
      (initial ++ o.pre.map UInt64.ofNat) ++ (statement r o).map UInt64.ofNat := by
    unfold stmtWords
    rw [hstmt_blocks, seg.stmt_words, List.map_append, List.append_assoc]
  have hstmt_tail_len : ((statement r o).map UInt64.ofNat).length = stmtLen := by
    rw [List.length_map, statement]
    simp only [List.length_append, List.length_singleton, MerkleSuite.db, hclaims_w_len]
    rw [hdesc_len,hdig_len]

  have hstmt_ge : stmtLen ≤ stmtWords.length := by
    rw [hstmt_words_eq, List.length_append, hstmt_tail_len]; omega
  have hstSlice : stmtWords.drop (stmtWords.length - stmtLen) = (statement r o).map UInt64.ofNat := by
    rw [hstmt_words_eq, List.length_append, hstmt_tail_len, Nat.add_sub_cancel, List.drop_left]
  have hclaims_eq : decodeClaims r.bitVars K (stmtWords.drop (stmtWords.length - stmtLen) |>.drop (10 + r.folds.length + 1)) =
      o.claims := by
    rw [hstSlice, statement]
    simp only [List.map_append,List.map_singleton, List.append_assoc]
    have hpre_l : ((descriptorWords (.turboShake db) r).map UInt64.ofNat ++ [UInt64.ofNat o.claims.length]).length =
        10 + r.folds.length + 1 := by
      rw [List.length_append, List.length_map, List.length_singleton, hdesc_len]
    rw [← List.append_assoc ((descriptorWords (.turboShake db) r).map UInt64.ofNat) [UInt64.ofNat o.claims.length],
      List.drop_left' hpre_l, ← hK]
    exact decodeClaims_flatMap r.bitVars o.claims _ hcl_facts.2
  have hroot_eq : decodeDigest db ((stmtWords.drop (stmtWords.length - stmtLen)).drop
      (10 + r.folds.length + 1 + 5 * (r.bitVars + 1) * K)) = o.root := by
    rw [hstSlice, statement]
    simp only [List.map_append,List.map_singleton, List.append_assoc]
    have hpre_l : (((descriptorWords (.turboShake db) r).map UInt64.ofNat ++ [UInt64.ofNat o.claims.length]) ++
        (o.claims.flatMap claimWords).map UInt64.ofNat).length =
        10 + r.folds.length + 1 + 5 * (r.bitVars + 1) * K := by
      simp only [List.length_append, List.length_map, List.length_singleton, hdesc_len, hclaims_w_len]
    rw [← List.append_assoc ((descriptorWords (.turboShake db) r).map UInt64.ofNat) [UInt64.ofNat o.claims.length],
      ← List.append_assoc (((descriptorWords (.turboShake db) r).map UInt64.ofNat ++ [UInt64.ofNat o.claims.length]))
        ((o.claims.flatMap claimWords).map UInt64.ofNat),
      List.drop_left' hpre_l]
    simpa only [List.append_nil, MerkleSuite.db] using
      decodeDigest_digWords db hdvd8 o.root hroots_len.1 []
  -- Decode `lanes`
  have hlanes_eq : (List.range K).map (fun k => decodeExts 64 (((laneChain.map Prod.fst).flatten).drop (320 * k))) =
      o.pf.lanes := by
    rw [hlane_blocks, seg.lanes_words, ← hshape.1]
    exact decode_lanes_eq o.pf.lanes hwf.1
  -- Helper: `afterChain.getD idx` block for `idx < afterRound0Blocks r i`
  have hafter_block_at : ∀ idx (hidx : idx < afterRound0Blocks r i),
      (afterChain.getD idx ([], none)).1 =
        ((seg.foldTape ++ seg.finalTape ++ seg.tailTape ++ seg.nonceTape)[idx]'(by
          have z : (tape r o).length =
              seg.stmtTape.length + seg.lanesTape.length + (seg.foldTape ++ seg.finalTape ++ seg.tailTape ++ seg.nonceTape).length := by
            rw [seg.tape_eq]; simp only [List.length_append]; omega
          have y := hm_lt
          unfold m markPos at y
          unfold lanesCnt at hlanes_len
          omega)).2 := by




    intro idx hidx
    have hidx' : idx < (afterChain.map Prod.fst).length := by
      rw [List.length_map]; simp only [afterChain, List.length_drop, hchain_len]; unfold m markPos stmtCnt lanesCnt; omega
    have h1 : (afterChain.getD idx ([], none)).1 = (afterChain.map Prod.fst)[idx]'hidx' := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_map] at hidx'; exact hidx'),
        Option.getD_some, List.getElem_map]
    rw [h1]
    simp only [hafter_blocks, List.getElem_map, List.getElem_take]
  -- Decode fold rounds `0 .. min i (totalFolds r) - 1`
  let nFolds := min i (totalFolds r)
  have hfold_block_at : ∀ j (hj : j < nFolds) (off : Nat) (hoff : off < 2),
      (afterChain.getD (2 * j + off) ([], none)).1 = ((foldRoundBlocks r o.pf j).getD off (false, [])).2 := by
    intro j hj off hoff
    have hlt_af : 2 * j + off < afterRound0Blocks r i := by
      unfold afterRound0Blocks; split; · omega
      split <;> omega
    rw [hafter_block_at (2 * j + off) hlt_af]
    have hlt_f : 2 * j + off < seg.foldTape.length := by rw [hfold_len]; omega
    simp only [List.append_assoc, List.getElem_append_left hlt_f]
    have hsplit : List.range (totalFolds r) = List.range j ++ j :: (List.range (totalFolds r - (j + 1))).map (· + (j + 1)) := by
      conv => lhs; rw [show totalFolds r = j + 1 + (totalFolds r - (j + 1)) by omega, List.range_add, List.range_succ]
      simp only [List.append_assoc, List.singleton_append]
      congr 2; exact List.map_congr_left fun t _ => by omega
    have hpref_len : ((List.range j).flatMap (foldRoundBlocks r o.pf)).length = 2 * j := by
      have aux : ∀ xs : List Nat, (xs.flatMap (foldRoundBlocks r o.pf)).length = 2 * xs.length := by
        intro xs; induction xs with
        | nil => rfl
        | cons a xs ih => rw [List.flatMap_cons, List.length_append, foldRoundBlocks_length, ih, List.length_cons]; omega
      rw [aux, List.length_range]
    have hfeq : seg.foldTape = (List.range j).flatMap (foldRoundBlocks r o.pf) ++
        (foldRoundBlocks r o.pf j ++ ((List.range (totalFolds r - (j + 1))).map (· + (j + 1))).flatMap (foldRoundBlocks r o.pf)) := by
      rw [seg.fold_eq, hsplit, List.flatMap_append, List.flatMap_cons]
    simp only [hfeq, List.getElem_append_right (show ((List.range j).flatMap (foldRoundBlocks r o.pf)).length ≤ 2 * j + off by omega),
      hpref_len, Nat.add_sub_cancel_left,
      List.getElem_append_left (show off < (foldRoundBlocks r o.pf j).length by rw [foldRoundBlocks_length]; exact hoff),
      List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show off < (foldRoundBlocks r o.pf j).length by rw [foldRoundBlocks_length]; exact hoff),
      Option.getD_some]
  let foldDecoded := (List.range nFolds).map fun j =>
    decodeFoldRound r j (afterChain.getD (2 * j) ([], none)).1 (afterChain.getD (2 * j + 1) ([], none)).1
  have hfoldSC_eq : foldDecoded.map (fun d => d.2.1) = o.pf.sumcheck.take nFolds := by
    apply List.ext_getElem
    · simp [foldDecoded, hshape.2.1]; omega
    · intro j hj1 hj2
      have hj : j < nFolds := by simpa [foldDecoded] using hj1
      rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_take]
      have hb0 := hfold_block_at j hj 0 (by decide)
      have hb1 := hfold_block_at j hj 1 (by decide)
      rw [Nat.add_zero] at hb0
      rw [hb0, hb1, (decodeFoldRound_eq r o.pf j).1, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hterms_eq : foldDecoded.map (fun d => d.2.2) = o.pf.terms.take i := by
    apply List.ext_getElem
    · simp only [foldDecoded, List.length_map, List.length_range, List.length_take, hshape.2.2.1, nFolds]
    · intro j hj1 hj2
      have hj : j < nFolds := by simpa [foldDecoded] using hj1
      rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_take]
      have hb0 := hfold_block_at j hj 0 (by decide)
      have hb1 := hfold_block_at j hj 1 (by decide)
      rw [Nat.add_zero] at hb0
      rw [hb0, hb1, (decodeFoldRound_eq r o.pf j).2, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
  -- Decode `final`, `tailSC0`, `tailSCMore`, `sumcheck`, `nonce`
  let finalBlockCnt := 5 * (2 ^ r.finalVars / 16) + 1
  let finalWords := (((afterChain.drop (2 * totalFolds r)).take finalBlockCnt).map Prod.fst).flatten
  have hfinal_words_eq : 1 + totalFolds r ≤ i →
      finalWords = (extWords o.pf.final ++ roundWords o.pf false (totalFolds r)).map UInt64.ofNat := by
    intro hi_fin
    have hgt_f : ¬ (i ≤ totalFolds r) := by omega
    have haf_ge : 2 * totalFolds r + finalBlockCnt ≤ afterRound0Blocks r i := by
      unfold afterRound0Blocks; rw [ite_eq_right hgt_f]; split <;> omega
    have hbl : ((afterChain.drop (2 * totalFolds r)).take finalBlockCnt).map Prod.fst =
        seg.finalTape.map Prod.snd := by
      rw [List.map_take, List.map_drop, hafter_blocks, ← List.map_drop, ← List.map_take,
        List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      simp only [List.append_assoc]
      rw [List.drop_left' hfold_len, List.take_left' seg.final_len]
    unfold finalWords
    rw [hbl, seg.final_words]
  have hfinalPoly_eq : 1 + totalFolds r ≤ i → decodeExts (2 ^ r.finalVars + 1) finalWords = o.pf.final := by
    intro hi_fin
    rw [hfinal_words_eq hi_fin, List.map_append, ← hshape.2.2.2]
    exact decodeExts_extWords o.pf.final _
  have htailSC0_eq : 1 + totalFolds r ≤ i →
      let tw := finalWords.drop (5 * (2 ^ r.finalVars + 1))
      (decodeExt tw, decodeExt (tw.drop 5)) = o.pf.sumcheck[totalFolds r]'(by omega) := by
    intro hi_fin tw
    have hew : ((extWords o.pf.final).map UInt64.ofNat).length = 5 * (2 ^ r.finalVars + 1) := by
      rw [List.length_map, ext_length, hshape.2.2.2]
    have htw : tw = (roundWords o.pf false (totalFolds r)).map UInt64.ofNat := by
      unfold tw; rw [hfinal_words_eq hi_fin, List.map_append, List.drop_left' hew]
    rw [htw]
    have hdec := decode_roundWords_false o.pf (totalFolds r) []
    simp only [List.append_nil] at hdec
    rw [hdec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  let nExtraTails := if 1 + totalFolds r < i then min (i - (1 + totalFolds r)) (r.finalVars - 1) else 0
  let tailSCMore := (List.range nExtraTails).map fun t =>
    let b := (afterChain.getD (2 * totalFolds r + finalBlockCnt + t) ([], none)).1
    (decodeExt b, decodeExt (b.drop 5))
  have htailSCMore_eq : 1 + totalFolds r < i →
      tailSCMore = (o.pf.sumcheck.drop (totalFolds r + 1)).take nExtraTails := by
    intro hi_gt
    have hn_le : nExtraTails ≤ r.finalVars - 1 := by unfold nExtraTails; rw [ite_eq_left hi_gt]; omega
    apply List.ext_getElem
    · simp only [tailSCMore, List.length_map, List.length_range, List.length_take, List.length_drop,
        hshape.2.1]; omega
    · intro t ht1 ht2
      have ht : t < nExtraTails := by simpa [tailSCMore] using ht1
      have hlt_af : 2 * totalFolds r + finalBlockCnt + t < afterRound0Blocks r i := by
        unfold nExtraTails at ht
        unfold afterRound0Blocks
        rw [ite_eq_left hi_gt] at ht
        rw [ite_eq_right (by omega)]
        split <;> omega
      rw [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
        hafter_block_at _ hlt_af]
      have hblk : ((seg.foldTape ++ seg.finalTape ++ seg.tailTape ++ seg.nonceTape)[2 * totalFolds r + finalBlockCnt + t]'(by
          simp only [List.length_append, hfold_len, seg.final_len, seg.tail_eq, List.length_map,
            List.length_range, seg.nonce_eq, List.length_singleton]; omega)).2 =
          (roundWords o.pf false (totalFolds r + 1 + t)).map UInt64.ofNat := by
        simp only [List.append_assoc]
        simp only [List.getElem_append_right (show seg.foldTape.length ≤ 2 * totalFolds r + finalBlockCnt + t by omega),
          hfold_len, show 2 * totalFolds r + finalBlockCnt + t - 2 * totalFolds r = finalBlockCnt + t by omega]
        simp only [List.getElem_append_right (show seg.finalTape.length ≤ finalBlockCnt + t by rw [seg.final_len]; omega),
          seg.final_len, show finalBlockCnt + t - (5 * (2 ^ r.finalVars / 16) + 1) = t by omega]
        rw [List.getElem_append_left (by rw [seg.tail_eq, List.length_map, List.length_range]; omega)]




        simp only [seg.tail_eq, List.getElem_map, List.getElem_range]
      rw [hblk]
      have hdec := decode_roundWords_false o.pf (totalFolds r + 1 + t) []
      simp only [List.append_nil] at hdec
      rw [hdec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  let sumcheck := foldDecoded.map (fun d => d.2.1) ++
    (if 1 + totalFolds r ≤ i then
      let tw := finalWords.drop (5 * (2 ^ r.finalVars + 1))
      [(decodeExt tw, decodeExt (tw.drop 5))]
    else []) ++ tailSCMore
  have hsumcheck_eq : sumcheck = o.pf.sumcheck.take i := by
    unfold sumcheck
    rw [hfoldSC_eq]
    by_cases hle : 1 + totalFolds r ≤ i
    · rw [ite_eq_left hle]
      dsimp only
      rw [htailSC0_eq hle]
      have hnF : nFolds = totalFolds r := Nat.min_eq_right (by omega)
      rw [hnF]
      by_cases hlt : 1 + totalFolds r < i
      · rw [htailSCMore_eq hlt]
        have htake1 : o.pf.sumcheck.take (totalFolds r) ++ [o.pf.sumcheck[totalFolds r]'(by omega)] =
            o.pf.sumcheck.take (totalFolds r + 1) := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
        rw [htake1]
        have hne : nExtraTails = min (i - (totalFolds r + 1)) (r.finalVars - 1) := by
          unfold nExtraTails; rw [ite_eq_left hlt]; congr 1; omega
        rw [hne]
        apply List.ext_getElem
        · simp only [List.length_append, List.length_take, List.length_drop, hshape.2.1]; omega
        · intro k hk1 hk2
          by_cases hk : k < totalFolds r + 1
          · rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take, List.getElem_take]
          · rw [List.getElem_append_right (by rw [List.length_take]; omega), List.getElem_take,
              List.getElem_drop, List.getElem_take]
            simp only [List.length_take, Nat.min_eq_left (show totalFolds r + 1 ≤ o.pf.sumcheck.length by omega)]
            congr 1; omega
      · have hieq : i = totalFolds r + 1 := by omega
        have hne0 : nExtraTails = 0 := by unfold nExtraTails; rw [ite_eq_right hlt]
        have htm : tailSCMore = [] := by simp [tailSCMore, hne0]
        rw [htm, List.append_nil]
        refine Eq.trans ?_ (congrArg (fun n => o.pf.sumcheck.take n) hieq.symm)
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
    · have hne0 : nExtraTails = 0 := by unfold nExtraTails; rw [ite_eq_right (by omega)]
      have htm : tailSCMore = [] := by simp [tailSCMore, hne0]
      have hnF : nFolds = i := Nat.min_eq_left (by omega)
      rw [ite_eq_right hle, htm, List.append_nil, List.append_nil, hnF]
  have hnonce_eq : 1 + wordVars r ≤ i →
      ((afterChain.getD (afterChain.length - 1) ([], none)).1.getD 0 0).toNat = o.pf.nonce := by
    intro hi_q
    have hiq : i = 1 + wordVars r := by unfold openRounds at hi; omega
    have haf_len : afterChain.length = afterRound0Blocks r i := by
      simp only [afterChain, List.length_drop, hchain_len]; unfold m markPos stmtCnt lanesCnt; omega
    have haf_pos : 0 < afterRound0Blocks r i := by
      unfold afterRound0Blocks; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [haf_len, hafter_block_at (afterRound0Blocks r i - 1) (by omega)]
    have hidx_eq : afterRound0Blocks r i - 1 =
        (seg.foldTape ++ seg.finalTape ++ seg.tailTape).length := by
      unfold afterRound0Blocks
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [List.length_append, hfold_len, seg.final_len, seg.tail_eq, List.length_map, List.length_range]
      omega
    rw [List.getElem_append_right (by omega)]
    simp only [hidx_eq, Nat.sub_self, seg.nonce_eq, List.getElem_cons_zero, List.getD_cons_zero,
      UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt hnonce
  -- Define `stageRoot`, `pfAt`, `markOut` matching `parseK`
  let stageRoot : Nat → Bytes := fun s =>
    if 0 < s ∧ s < r.folds.length then
      let j := (r.folds.take s).sum
      if j < nFolds then
        let b1 := (afterChain.getD (2 * j) ([], none)).1
        decodeDigest db b1
      else []
    else []
  let finalPoly := if 1 + totalFolds r ≤ i then decodeExts (2 ^ r.finalVars + 1) finalWords else []
  let nonce := if 1 + wordVars r ≤ i then
    ((afterChain.getD (afterChain.length - 1) ([], none)).1.getD 0 0).toNat else 0
  let pfAt : Nat → Proof := fun j =>
    { emptyProof with
      lanes := (List.range K).map fun k => decodeExts 64 (((laneChain.map Prod.fst).flatten).drop (320 * k))
      sumcheck := sumcheck.take j
      terms := (foldDecoded.map fun d => d.2.2).take j
      final := if 1 + totalFolds r ≤ j then finalPoly else []
      nonce := if 1 + wordVars r ≤ j then nonce else 0 }
  let markOut : Nat → S := fun j =>
    if j = 0 then (laneChain.getD (lanesCnt - 1) ([], none)).2.getD {}
    else if j ≤ totalFolds r then (afterChain.getD (2 * j - 1) ([], none)).2.getD {}
    else (afterChain.getD (2 * totalFolds r + finalBlockCnt - 1 + (j - (1 + totalFolds r))) ([], none)).2.getD {}
  -- Rewrite `parseK` directly to `some (readTrial ...)`
  have hparse_eq : parseK r K (prior L x) x =
      some (readTrial r (prior L x) i o.claims o.root stageRoot pfAt markOut) := by
    unfold parseK
    rw [ite_eq_right (by omega), hwalk]
    dsimp only
    rw [hdetect]
    dsimp only
    rw [ite_eq_right (fun h => h hi), ite_eq_right hnot_short]

    simp only [hstmtCnt]
    change (if stmtWords.length < stmtLen then none else _) = _
    rw [ite_eq_right (by omega)]

    rw [hclaims_eq, hroot_eq]
    rfl
  change parseK r K (prior L x) x = some (label r A p pinv (traceOracles r pre A p pinv) i)
  rw [hparse_eq]
  apply congrArg some
  -- Now apply `Schedule.readTrial_eq_label`!
  have habs := segment_absorbed r hr o p pinv B left right good hsub hwf acc seg m hm_lt
    (by unfold m markPos; omega)
  refine readTrial_eq_label r hr pre A p pinv left right clean i hi stageRoot pfAt markOut ?_ ?_ ?_ ?_
  · -- `∀ j ≤ i, pfAt j = partialProof r o.pf j`
    intro j hj
    unfold pfAt partialProof
    rw [hlanes_eq, hsumcheck_eq, hterms_eq, List.take_take, List.take_take,
      Nat.min_eq_left hj]
    have hfin : (if 1 + totalFolds r ≤ j then finalPoly else []) =
        if 1 + totalFolds r ≤ j then o.pf.final else [] := by
      by_cases h : 1 + totalFolds r ≤ j
      · simp only [h, ↓reduceIte, finalPoly, show 1 + totalFolds r ≤ i by omega, hfinalPoly_eq (by omega)]
      · simp only [h, ↓reduceIte]
    have hnon : (if 1 + wordVars r ≤ j then nonce else 0) =
        if 1 + wordVars r ≤ j then o.pf.nonce else 0 := by
      by_cases h : 1 + wordVars r ≤ j
      · simp only [h, ↓reduceIte, nonce, show 1 + wordVars r ≤ i by omega, hnonce_eq (by omega)]
      · simp only [h, ↓reduceIte]
    rw [hfin, hnon]
  · -- `∀ j < i, markOut j = p ((startInputs r o p).getD j {})`
    intro j hj
    have hj_open : j < openRounds r := Nat.lt_trans hj hi
    have hmj_lt_m : markPos r stmtCnt K j < m := markPos_strict_mono r hr stmtCnt K hj hi
    have hmj_tape : markPos r stmtCnt K j < (tape r o).length := by omega
    have hsj : (startInputs r o p).getD j {} = (ts[markPos r stmtCnt K j]'(by rw [hts_len]; exact hmj_tape)).2.1 := by
      simpa only [stmtCnt, hcount, ts] using startInputs_eq_markPos r hr o p seg (by omega) j hj_open
    rw [hsj]
    have hget_chain := hchain_get_out (markPos r stmtCnt K j) hmj_lt_m
    unfold markOut
    by_cases hj0 : j = 0
    · subst hj0
      rw [ite_eq_left rfl]
      have hidx : markPos r stmtCnt K 0 = stmtCnt + (lanesCnt - 1) := by
        unfold markPos afterRound0Blocks lanesCnt; rw [ite_eq_left (Nat.zero_le _)]; omega
      have hlc : laneChain.getD (lanesCnt - 1) ([], none) = chain.getD (stmtCnt + (lanesCnt - 1)) ([], none) := by
        simp only [laneChain, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt (show lanesCnt - 1 < lanesCnt by unfold lanesCnt; omega),
          List.getElem?_drop]
      rw [hlc, ← hidx, hget_chain, Option.getD_some]
    · rw [ite_eq_right hj0]
      by_cases hjf : j ≤ totalFolds r
      · rw [ite_eq_left hjf]
        have hidx : markPos r stmtCnt K j = stmtCnt + lanesCnt + (2 * j - 1) := by
          unfold markPos afterRound0Blocks lanesCnt; rw [ite_eq_left hjf]; omega
        have hac : afterChain.getD (2 * j - 1) ([], none) = chain.getD (stmtCnt + lanesCnt + (2 * j - 1)) ([], none) := by
          simp only [afterChain, List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [hac, ← hidx, hget_chain, Option.getD_some]
      · rw [ite_eq_right hjf]
        have hjw : j ≤ wordVars r := by unfold openRounds at hi; omega
        have hidx : markPos r stmtCnt K j =
            stmtCnt + lanesCnt + (2 * totalFolds r + finalBlockCnt - 1 + (j - (1 + totalFolds r))) := by
          unfold markPos afterRound0Blocks lanesCnt finalBlockCnt
          rw [ite_eq_right hjf, ite_eq_left hjw]; omega
        have hac : afterChain.getD (2 * totalFolds r + finalBlockCnt - 1 + (j - (1 + totalFolds r))) ([], none) =
            chain.getD (stmtCnt + lanesCnt + (2 * totalFolds r + finalBlockCnt - 1 + (j - (1 + totalFolds r)))) ([], none) := by
          simp only [afterChain, List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [hac, ← hidx, hget_chain, Option.getD_some]
  · -- `Absorbed db L x o.root`
    change Absorbed db L x o.root
    rw [hx_eq]
    exact habs.1
  · -- `∀ s, 0 < s → s < r.folds.length → stageRound r s ≤ i → stageRoot s = o.pf.roots.getD (s-1) [] ∧ Absorbed ...`
    intro s hs0 hslt hsr
    let j := (r.folds.take s).sum
    have hj_lt_tf : j < totalFolds r := by
      have := take_sum_strict_mono r.folds hpos hslt (Nat.le_refl _)
      rw [List.take_length] at this
      unfold j; omega
    have hj_lt_nF : j < nFolds := by unfold stageRound at hsr; unfold nFolds; omega
    have hstIdx : stageStartIdx r j = some s := (stageStartIdx_eq_some_iff r hpos j s).mpr ⟨hs0, hslt, rfl⟩
    have hsr_eq : stageRoot s = o.pf.roots.getD (s - 1) [] := by
      unfold stageRoot
      rw [ite_eq_left ⟨hs0, hslt⟩]
      dsimp only
      rw [ite_eq_left hj_lt_nF]
      have hb0 := hfold_block_at j hj_lt_nF 0 (by decide)
      rw [Nat.add_zero] at hb0
      rw [hb0]
      unfold foldRoundBlocks
      dsimp only
      rw [hstIdx]
      dsimp only
      have hdl : ((digWords db (o.pf.roots.getD (s - 1) [])).map UInt64.ofNat).length ≤ 16 := by
        simp only [List.length_map, digWords, List.length_range]; omega
      rw [List.take_append, List.take_of_length_le hdl]
      exact decodeDigest_digWords db hdvd8 (o.pf.roots.getD (s - 1) []) (hroots_len.2 s hs0 hslt) _
    refine ⟨hsr_eq, ?_⟩
    change Absorbed db L x (stageRoot s)
    rw [hsr_eq, hx_eq]
    apply habs.2 s hs0 hslt
    have hle : 2 * j + 2 ≤ afterRound0Blocks r i := by
      unfold stageRound at hsr
      unfold afterRound0Blocks
      split; · omega
      split <;> omega
    unfold m markPos
    rw [seg.lanes_len, hcount]
    omega

#assert_std_axioms parseK_eq_label
end Dsig.Spine.OpeningFs.Query.Unrecovered
