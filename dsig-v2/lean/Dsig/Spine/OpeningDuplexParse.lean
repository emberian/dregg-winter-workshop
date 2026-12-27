-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.OpeningMerkleBind
import Dsig.Spine.OpeningDuplexWalk
import Dsig.Spine.OpeningLocations

/-!
# Word-to-field decoders and fixed-`K` duplex route parser (`parseK`)

1. `decodeExt`, `decodeExts`, `decodeClaim`, `decodeClaims`, and `decodeDigest` invert the
   opening transcript's word encodings (`decodeExt_limbWords`, `decodeExts_extWords`,
   `decodeClaim_claimWords`, `decodeClaims_flatMap`, `wordsBytes_digWords`,
   `decodeDigest_digWords`).
2. `stageStartIdx` identifies stage-boundary fold rounds, `decodeFoldRound` decodes each fold
   round's two blocks, and `parseK r K : Route` walks a duplex chain back to `zeroCapacity`,
   detects the round index, slices out statement/lanes/folds/final/tail/nonce words and prior
   coins, and constructs the `FieldTrial` matching `Schedule.readTrial`.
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

/-! ## Word-to-field, claim, and digest decoders with exact roundtrips -/

def decodeExt (ws : List UInt64) : E :=
  BinExt320.ofWords
    (ws.getD 0 0).toNat (ws.getD 1 0).toNat (ws.getD 2 0).toNat
    (ws.getD 3 0).toNat (ws.getD 4 0).toNat

def decodeExts (n : Nat) (ws : List UInt64) : List E :=
  (List.range n).map fun j => decodeExt (ws.drop (5 * j))

def decodeClaim (bitVars : Nat) (ws : List UInt64) : Claim E :=
  (decodeExts bitVars ws, decodeExt (ws.drop (5 * bitVars)))

def decodeClaims (bitVars K : Nat) (ws : List UInt64) : List (Claim E) :=
  (List.range K).map fun j => decodeClaim bitVars (ws.drop (5 * (bitVars + 1) * j))

def decodeDigest (db : Nat) (ws : List UInt64) : Bytes :=
  (wordsBytes (ws.take (db / 8))).take db

theorem decodeExt_limbWords (a : E) (tail : List UInt64) :
    decodeExt ((limbWords a).map UInt64.ofNat ++ tail) = a := by
  obtain ⟨xs, hxs⟩ := a
  have h5 : xs.length = 5 := hxs
  match xs, h5, hxs with
  | [x0, x1, x2, x3, x4], _, _ =>
    have hgf (v : GF2_64) : GF2_64.ofNat (UInt64.ofNat v.val).toNat = v := by
      obtain ⟨n, hn⟩ := v
      unfold GF2_64.ofNat
      simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]
    simp only [decodeExt, limbWords, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.getD_cons_zero, List.getD_cons_succ, BinExt320.ofWords, hgf]
    rfl

theorem decodeExts_extWords :
    ∀ (as : List E) (tail : List UInt64),
      decodeExts as.length ((extWords as).map UInt64.ofNat ++ tail) = as
  | [], tail => rfl
  | a :: as, tail => by
    have h5 : ((limbWords a).map UInt64.ofNat).length = 5 := by
      rw [List.length_map, limbWords, List.length_map]; exact a.2
    unfold decodeExts
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.mul_zero, List.drop_zero, extWords, List.flatMap_cons, List.map_append, List.append_assoc]
    rw [decodeExt_limbWords a _]
    congr 1
    have hstep : ∀ j, (((limbWords a).map UInt64.ofNat ++ ((extWords as).map UInt64.ofNat ++ tail)).drop (5 * (j + 1))) =
        ((extWords as).map UInt64.ofNat ++ tail).drop (5 * j) := by
      intro j
      rw [show 5 * (j + 1) = 5 + 5 * j by omega, ← List.drop_drop, List.drop_left' h5]
    conv => rhs; rw [← decodeExts_extWords as tail]
    unfold decodeExts
    exact List.map_congr_left fun j _ => by
      change decodeExt (((limbWords a).map UInt64.ofNat ++ ((extWords as).map UInt64.ofNat ++ tail)).drop (5 * (j + 1))) = _
      exact congrArg decodeExt (hstep j)

theorem decodeClaim_claimWords (bitVars : Nat) (cl : Claim E) (hcl : cl.1.length = bitVars)
    (tail : List UInt64) :
    decodeClaim bitVars ((claimWords cl).map UInt64.ofNat ++ tail) = cl := by
  have hew : ((extWords cl.1).map UInt64.ofNat).length = 5 * bitVars := by
    rw [List.length_map, ext_length, hcl]
  unfold decodeClaim claimWords
  simp only [List.map_append, List.append_assoc]
  have h1 : decodeExts bitVars ((extWords cl.1).map UInt64.ofNat ++ ((limbWords cl.2).map UInt64.ofNat ++ tail)) = cl.1 := by
    rw [← hcl]; exact decodeExts_extWords cl.1 _
  have h2 : decodeExt (((extWords cl.1).map UInt64.ofNat ++ ((limbWords cl.2).map UInt64.ofNat ++ tail)).drop (5 * bitVars)) = cl.2 := by
    rw [List.drop_left' hew]; exact decodeExt_limbWords cl.2 tail
  rw [h1, h2]

theorem decodeClaims_flatMap (bitVars : Nat) :
    ∀ (cs : List (Claim E)) (tail : List UInt64),
      (∀ cl ∈ cs, cl.1.length = bitVars) →
      decodeClaims bitVars cs.length ((cs.flatMap claimWords).map UInt64.ofNat ++ tail) = cs
  | [], tail, _ => rfl
  | cl :: cs, tail, hcs => by
    have hcl : cl.1.length = bitVars := hcs cl List.mem_cons_self
    have h5 : cl.2.1.length = 5 := cl.2.2
    have hlen : ((claimWords cl).map UInt64.ofNat).length = 5 * (bitVars + 1) := by
      rw [List.length_map, claimWords, List.length_append, ext_length, hcl, limbWords, List.length_map, h5]
      omega
    unfold decodeClaims
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.mul_zero, List.drop_zero, List.flatMap_cons, List.map_append, List.append_assoc]
    rw [decodeClaim_claimWords bitVars cl hcl _]
    congr 1
    have hstep : ∀ j, (((claimWords cl).map UInt64.ofNat ++ ((cs.flatMap claimWords).map UInt64.ofNat ++ tail)).drop
        (5 * (bitVars + 1) * (j + 1))) =
        ((cs.flatMap claimWords).map UInt64.ofNat ++ tail).drop (5 * (bitVars + 1) * j) := by
      intro j
      rw [Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' hlen]
    conv => rhs; rw [← decodeClaims_flatMap bitVars cs tail (fun c hc => hcs c (List.mem_cons_of_mem _ hc))]
    unfold decodeClaims
    exact List.map_congr_left fun j _ => by
      change decodeClaim bitVars (((claimWords cl).map UInt64.ofNat ++
        ((cs.flatMap claimWords).map UInt64.ofNat ++ tail)).drop (5 * (bitVars + 1) * (j + 1))) = _
      exact congrArg (decodeClaim bitVars) (hstep j)

private theorem leNat_lt_two_pow : ∀ (bs : Bytes), leNat bs < 2 ^ (8 * bs.length)
  | [] => by simp [leNat]
  | b :: bs => by
    have ih := leNat_lt_two_pow bs
    have hb := b.toNat_lt
    simp only [leNat, List.foldr_cons, List.length_cons]
    change b.toNat + 256 * leNat bs < 2 ^ (8 * (bs.length + 1))
    rw [show 8 * (bs.length + 1) = 8 + 8 * bs.length by omega, Nat.pow_add]
    have : 2 ^ 8 = 256 := by decide
    omega

private theorem le64_leNat_eight (bs : Bytes) (h : bs.length = 8) : le64 (leNat bs) = bs := by
  match bs, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    have hbyte (a : UInt8) : a.toNat < 256 := a.toNat_lt
    have h0 := hbyte b0; have h1 := hbyte b1; have h2 := hbyte b2; have h3 := hbyte b3
    have h4 := hbyte b4; have h5 := hbyte b5; have h6 := hbyte b6; have h7 := hbyte b7
    simp only [le64, leNat, List.range, List.range.loop, List.map_cons, List.map_nil,
      List.foldr_cons, List.foldr_nil, List.cons.injEq, and_true, Nat.shiftRight_eq_div_pow,
      Nat.toUInt8]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat']; omega)

theorem wordsBytes_digWords (db : Nat) (hdvd : 8 ∣ db) (bs : Bytes) (hbs : bs.length = db) :
    wordsBytes ((digWords db bs).map UInt64.ofNat) = bs := by
  obtain ⟨m, rfl⟩ := hdvd
  have hdiv : 8 * m / 8 = m := by omega
  unfold digWords
  rw [hdiv]
  clear hdiv
  induction m generalizing bs with
  | zero => exact (List.length_eq_zero_iff.mp (by simpa using hbs)).symm
  | succ m ih =>
    have h8 : (bs.take 8).length = 8 := by rw [List.length_take, hbs]; omega
    have hlt : leNat (bs.take 8) < 2 ^ 64 := by
      have := leNat_lt_two_pow (bs.take 8); rw [h8] at this; exact this
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, wordsBytes]
    have hhead : wordBytes (UInt64.ofNat (leNat ((bs.drop (8 * 0)).take 8))) = bs.take 8 := by
      rw [Nat.mul_zero, List.drop_zero, wordBytes_eq_le64, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt hlt, le64_leNat_eight _ h8]
    rw [hhead, List.map_map, List.map_map]
    have htail' : ((List.range m).map ((UInt64.ofNat ∘ fun i => leNat ((bs.drop (8 * i)).take 8)) ∘ Nat.succ)) =
        ((List.range m).map fun i => leNat (((bs.drop 8).drop (8 * i)).take 8)).map UInt64.ofNat := by
      rw [List.map_map]
      exact List.map_congr_left fun i _ => by
        simp only [Function.comp_def, List.drop_drop, show 8 * (i + 1) = 8 + 8 * i by omega]
    rw [htail', ih (bs.drop 8) (by rw [List.length_drop, hbs]; omega), List.take_append_drop]

theorem decodeDigest_digWords (db : Nat) (hdvd : 8 ∣ db) (bs : Bytes) (hbs : bs.length = db)
    (tail : List UInt64) :
    decodeDigest db ((digWords db bs).map UInt64.ofNat ++ tail) = bs := by
  have hlen : ((digWords db bs).map UInt64.ofNat).length = db / 8 := by
    rw [List.length_map, digWords, List.length_map, List.length_range]
  unfold decodeDigest
  rw [List.take_left' hlen, wordsBytes_digWords db hdvd bs hbs, List.take_of_length_le (by omega)]

/-! ## Stage-start index helper and `parseK` -/

/-- If fold round `j` (`0 ≤ j < totalFolds r`) is the first fold round of stage `s` (`1 ≤ s < r.folds.length`),
return `some s`, else `none`. -/
def stageStartIdx (r : Row) (j : Nat) : Option Nat :=
  (List.range r.folds.length).find? fun s => 0 < s && (r.folds.take s).sum == j

/-- Decode a fold round `j` (`0 ≤ j < totalFolds r`) from its 2 blocks `(b1, b2)` (`b1 ++ b2` has
`20` words if not stage-start, or `db/8 + 20` words if stage-start): returns `(optStageRoot, sc_j, term_j)`. -/
def decodeFoldRound (r : Row) (j : Nat) (b1 b2 : Block) : Option (Nat × Bytes) × (E × E) × (E × E) :=
  let db := r.target.digestBytes
  let ws := b1 ++ b2
  match stageStartIdx r j with
  | some s =>
    let rt := decodeDigest db ws
    let rw := ws.drop (db / 8)
    (some (s, rt), (decodeExt rw, decodeExt (rw.drop 5)), (decodeExt (rw.drop 10), decodeExt (rw.drop 15)))
  | none =>
    (none, (decodeExt ws, decodeExt (ws.drop 5)), (decodeExt (ws.drop 10), decodeExt (ws.drop 15)))

/-- Decode `parseK`: given fixed public claim count `K`, prior log `l` (most-recent-first),
and fresh forward input `x`, walk the duplex chain back to `zeroCapacity`, detect the round `i`,
slice out statement/lanes/folds/final/tails/nonce and prior coins, and build `FieldTrial` matching
`Schedule.visible`. -/
def parseK (r : Row) (K : Nat) : Route := fun l x =>
  if K = 0 ∨ 1024 < K then none
  else
    let db := r.target.digestBytes
    match walkChain l x with
    | none => none
    | some chain =>
      match detectRound r (chain.map Prod.fst) with
      | none => none
      | some i =>
        if ¬ (i < openRounds r) then none
        else
          let afterCnt := afterRound0Blocks r i
          let lanesCnt := 20 * K
          if chain.length ≤ lanesCnt + afterCnt then none
          else
            let stmtCnt := chain.length - lanesCnt - afterCnt
            let stmtChain := chain.take stmtCnt
            let laneChain := (chain.drop stmtCnt).take lanesCnt
            let afterChain := chain.drop (stmtCnt + lanesCnt)
            let stmtWords := (stmtChain.map Prod.fst).flatten
            let stmtLen := (10 + r.folds.length) + 1 + 5 * (r.bitVars + 1) * K + db / 8
            if stmtWords.length < stmtLen then none
            else
              let stSlice := stmtWords.drop (stmtWords.length - stmtLen)
              let claimsOff := 10 + r.folds.length + 1
              let claims := decodeClaims r.bitVars K (stSlice.drop claimsOff)
              let root := decodeDigest db (stSlice.drop (claimsOff + 5 * (r.bitVars + 1) * K))
              let laneWords := (laneChain.map Prod.fst).flatten
              let lanes := (List.range K).map fun k => decodeExts 64 (laneWords.drop (320 * k))
              -- Decode fold rounds `0 .. min i (totalFolds r) - 1`
              let nFolds := min i (totalFolds r)
              let foldDecoded := (List.range nFolds).map fun j =>
                let b1 := (afterChain.getD (2 * j) ([], none)).1
                let b2 := (afterChain.getD (2 * j + 1) ([], none)).1
                decodeFoldRound r j b1 b2
              let foldSC := foldDecoded.map fun d => d.2.1
              let terms := foldDecoded.map fun d => d.2.2
              let stageRoot : Nat → Bytes := fun s =>
                if 0 < s ∧ s < r.folds.length then
                  let j := (r.folds.take s).sum
                  if j < nFolds then
                    let b1 := (afterChain.getD (2 * j) ([], none)).1
                    decodeDigest db b1
                  else []
                else []
              -- Decode final + tail rounds when `i ≥ 1 + totalFolds r`
              let finalBlockCnt := 5 * (2 ^ r.finalVars / 16) + 1
              let finalWords := ((afterChain.drop (2 * totalFolds r)).take finalBlockCnt |>.map Prod.fst).flatten
              let finalPoly := if 1 + totalFolds r ≤ i then decodeExts (2 ^ r.finalVars + 1) finalWords else []
              let tailSC0 := if 1 + totalFolds r ≤ i then
                let tw := finalWords.drop (5 * (2 ^ r.finalVars + 1))
                [(decodeExt tw, decodeExt (tw.drop 5))]
              else []
              let nExtraTails := if 1 + totalFolds r < i then min (i - (1 + totalFolds r)) (r.finalVars - 1) else 0
              let tailSCMore := (List.range nExtraTails).map fun t =>
                let b := (afterChain.getD (2 * totalFolds r + finalBlockCnt + t) ([], none)).1
                (decodeExt b, decodeExt (b.drop 5))
              let sumcheck := foldSC ++ tailSC0 ++ tailSCMore
              let nonce := if 1 + wordVars r ≤ i then
                ((afterChain.getD (afterChain.length - 1) ([], none)).1.getD 0 0).toNat
              else 0
              -- Extract `x0` and stage oracles from `l.reverse`
              let lChron := l.reverse
              let x0 := extract0 db r lChron root
              let oracleAt : Nat → Oracles := fun j s pos =>
                if stageRound r s = j ∧ 0 < s ∧ s < r.folds.length then
                  extractStage db r s lChron (stageRoot s) pos
                else zero
              let pfAt : Nat → Proof := fun j =>
                { emptyProof with
                  lanes := lanes
                  sumcheck := sumcheck.take j
                  terms := terms.take j
                  final := if 1 + totalFolds r ≤ j then finalPoly else []
                  nonce := if 1 + wordVars r ≤ j then nonce else 0 }
              -- Output state of marked round `j < i` in `chain`:
              let markOut : Nat → S := fun j =>
                if j = 0 then (laneChain.getD (lanesCnt - 1) ([], none)).2.getD {}
                else if j ≤ totalFolds r then (afterChain.getD (2 * j - 1) ([], none)).2.getD {}
                else (afterChain.getD (2 * totalFolds r + finalBlockCnt - 1 + (j - (1 + totalFolds r))) ([], none)).2.getD {}
              let pref : OpTx := (List.range i).map fun j =>
                ((pfAt j, oracleAt j), fieldCoin r j (markOut j))
              let curMsg : OpMsg := (pfAt i, oracleAt i)
              some ⟨x0, claims, pref, curMsg⟩

#assert_std_axioms decodeExt_limbWords decodeExts_extWords decodeClaim_claimWords
  decodeClaims_flatMap wordsBytes_digWords decodeDigest_digWords
end Dsig.Spine.OpeningFs.Query.Unrecovered
