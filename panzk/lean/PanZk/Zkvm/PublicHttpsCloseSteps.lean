-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsRecords

/-! # The record advice read by the response opener

The ordinary record contracts give a decryption. Here we follow the same calls
with any successful closed decryption from that position. At a header we read
the type from the advice. Across the chunks we retain the equality between
that cell and the carried type, alongside the existing `RecSoFar` invariant.
Only the tag region advances the advice pointer.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Close

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.WordCompile (ShiftOp)
open PanZk.WitnessedCall PanZk.WitnessedCall.RecordBook

set_option autoImplicit false
set_option maxRecDepth 4096

/-- The advice cell for the last opened record and the full header of every
record, including both length bytes. -/
def Checked (mem : Heap) (adv : BitVec 64) (recs : List Bytes) : Prop :=
  (∃ i, recs.length = i + 1 ∧ (mem (adv + BitVec.ofNat 64 (6 * i))).2 = 21#64) ∧
  ∀ r ∈ recs, r.take 5 = [23, 3, 3, (r.length - 5) / 256, (r.length - 5) % 256]

def FromHeader (mem : Heap) (p : BitVec 64) (cs : List (BitVec 64)) (s : Bytes) : Prop :=
  ∀ recs plain, RecordsAt mem p recs →
    appStream realPrimitives true s (cw cs iSeq).toNat recs = some plain →
    Checked mem (cw cs iAdv) recs

def root : RegionContract := fun mem a0 _ _ _ =>
  ∀ s recs plain, Secret32 s → (List.range 4).map (adviceWord mem a0) = leWords 4 s →
    RecordsAt mem (adviceWord mem a0 14) recs →
    appStream realPrimitives true s 0 recs = some plain →
    Checked mem (adviceWord mem a0 17) recs

def start : RegionContract := fun mem a0 _ cs _ =>
  ∀ s, Secret32 s → KeyIn cs s → FromHeader mem a0 cs s

def insideRecord (mem : Heap) (a0 : BitVec 64) (cs : List (BitVec 64)) (s : Bytes) : Prop :=
  (mem (cw cs iAdv)).2 = cw cs iTyp → FromHeader mem (hdrCell a0 cs) cs s

def chunk (H : Hash8) : RegionContract := fun mem a0 a1 cs _ =>
  ∀ s dg0, Secret32 s → KeyIn cs s → RecSoFar H mem a0 cs s dg0 → 0 < a1.toNat →
    a1.toNat + (cw cs iY).toNat / 64 = ctCells (cw cs iCt).toNat / 4 →
    insideRecord mem a0 cs s

def finish (H : Hash8) : RegionContract := fun mem a0 _ cs _ =>
  ∀ s dg0, Secret32 s → KeyIn cs s → RecSoFar H mem a0 cs s dg0 →
    (cw cs iY).toNat = 16 * ctCells (cw cs iCt).toNat →
    insideRecord mem a0 cs s

def contracts (H : Hash8) : BookContracts recordBook := fun i =>
  if i = ridRoot then root
  else if i = ridKdf then kdfC
  else if i = ridStart then start
  else if i = ridChunk then chunk H
  else finish H

/-- Recover the secret of this opening from the very words given to the KDF. -/
theorem root_region (H : Hash8) :
    RegionSatisfiesContract recordBook (spongeOf H) (contracts H) rootSrc := by
  apply regionSatisfiesContract_of_opsBWP0 recordBook (spongeOf H) (contracts H) _ (by decide +kernel)
    (by decide +kernel)
  intro mem a0 a1 fuelIn
  sop_bvcgen (kernel)
  rw [show rootSrc.regionId = ridRoot by decide +kernel]
  change root mem a0 a1 [] v100
  have hk := hcall55 rfl
  change kdfC mem v64 v64 _ v92 at hk
  simp only [kdfC, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero] at hk
  have ht := hcall58 rfl
  change start mem v31 v64 _ v95 at ht
  intro s recs plain hs hw hr ha
  have eq : bytesOfWords [v3, v4, v7, v8] = s := by
    rw [← bytesOfWords_leWords4 s hs.1 hs.2, ← hw]
    show _ = bytesOfWords [adviceWord mem a0 0, adviceWord mem a0 1, adviceWord mem a0 2, adviceWord mem a0 3]
    rw [adviceWord_zero, adviceWord_one]
    rfl
  rw [eq] at hk
  exact ht s hs (by
    show [v11, v12, v15, v16, v19, v20] ++ [v23, v24, v27, v28] = _
    exact hk) recs plain hr ha

/-- As in `RecordBook.start_post`, use the checked header and first block to
enter `RecSoFar`. A closed opening has a first record with a nonzero header.
Here we also keep the second word read at the advice pointer. -/
private theorem start_step (H : Hash8) (mem : Heap) (a0 a1 ret : BitVec 64) (x : Nat → BitVec 64)
    (hdr ct l typ : BitVec 64) (hm : mem a0 = (hdr, ct))
    (ht : (mem (x 22)).2 = typ)
    (htrapL : ((((neZeroMask64 (197399#64 ^^^ (ShiftOp.sll 24).eval ((ShiftOp.srl 8).eval (ct + 16#64)) ^^^
      (ShiftOp.sll 32).eval ((ct + 16#64) &&& 255#64) ^^^ hdr) ||| ~~~ltuMask64 ct 65520#64) |||
      ~~~((isZeroMask64 (typ ^^^ 21#64) ||| isZeroMask64 (typ ^^^ 22#64)) ||| isZeroMask64 (typ ^^^ 23#64))) |||
      ~~~ltuMask64 l ct) &&& ~~~isZeroMask64 hdr).getLsbD 0 = false)
    (w : Nat → BitVec 64) (hsat : PanZk.Zkvm.SemVmChaCha.chachaBlock.val.Sat w)
    (hin : ∀ i < 14, w i = [x 0, x 1, x 2, x 3, (ShiftOp.sll 32).eval (x 4), x 5 ^^^ bswap64W (x 6), 0#64, 0#64,
      0#64, 0#64, 0#64, 0#64, 0#64, 0#64].getD i 0#64)
    (h0 h1 h2 : BitVec 64)
    (hpoly : (h0, h1, h2) = polyStepW 0#64 0#64 0#64 (w 174 &&& 1152921487695413247#64)
      (w 175 &&& 1152921487695413244#64)
      ((w 175 &&& 1152921487695413244#64) + (ShiftOp.srl 2).eval (w 175 &&& 1152921487695413244#64)) hdr 0#64)
    (retc : BitVec 64)
    (hcall : (~~~isZeroMask64 hdr).getLsbD 0 = true →
      chunk H mem (a0 + 1#64) ((ShiftOp.srl 6).eval (ct + 63#64))
        (startCarry x ct l typ hdr ((ShiftOp.sll 32).eval (x 4)) (x 5 ^^^ bswap64W (x 6)) h0 h1 h2
          (w 174 &&& 1152921487695413247#64) (w 175 &&& 1152921487695413244#64) (w 176) (w 177)) retc) :
    start mem a0 a1 ((List.range 51).map x) ret := by
  intro s hs hkey recs plain hr ha
  have hz : hdr ≠ 0#64 := by
    cases recs with
    | nil => simp [appStream] at ha
    | cons r rs =>
      have he : hdrWord r = hdr := congrArg Prod.fst (hr.1.2.2.2.1.symm.trans hm)
      exact he ▸ appStream_headers hr ha r (List.mem_cons_self ..)
  simp only [isZeroMask64, neZeroMask64, ltuMask64, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
    maskOf_bit0, BitVec.xor_eq_zero_iff, decide_true, Bool.true_and, Nat.zero_lt_succ, ne_eq] at htrapL hcall
  have hx : ∀ k < 51, cw ((List.range 51).map x) k = x k := fun k hk => cw_range x 51 k hk
  simp only [hz, decide_false, Bool.not_false, Bool.and_true, Bool.or_eq_false_iff, Bool.not_eq_false',
    decide_eq_false_iff_not, decide_eq_true_eq, Decidable.not_not] at htrapL
  obtain ⟨⟨⟨hh, hctb⟩, htyp⟩, hlt⟩ := htrapL
  have hct : ct.toNat < 2 ^ 16 - 16 := by simpa using hctb
  have htyp' : typ = 21#64 ∨ typ = 22#64 ∨ typ = 23#64 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at htyp
    rcases htyp with (h | h) | h <;> simp [h]
  have hrec := start_recSoFar H mem a0 x s hs hkey hdr ct l typ hm hct hlt htyp' (hh.symm.trans (hdrWord_eq ct hct))
    w hsat hin h0 h1 h2 hpoly
  generalize hCd : startCarry x ct l typ hdr ((ShiftOp.sll 32).eval (x 4)) (x 5 ^^^ bswap64W (x 6)) h0 h1 h2
    (w 174 &&& 1152921487695413247#64) (w 175 &&& 1152921487695413244#64) (w 176) (w 177) = C at hrec hcall
  have eC : ∀ k < 23, cw C k = x k := fun k hk => hCd ▸ startCarry_lt _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk
  have eY : cw C iY = 0#64 := by rw [← hCd]; rfl
  have eCt : cw C iCt = ct := by rw [← hCd]; rfl
  have hcount : ((ShiftOp.srl 6).eval (ct + 63#64)).toNat + (cw C iY).toNat / 64 = ctCells (cw C iCt).toNat / 4 := by
    rw [eY, eCt, srl_eval _ _ (by decide), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat, show (6 : UInt8).toNat = 6 from rfl, ctCells]
    omega
  have hpos : 0 < ((ShiftOp.srl 6).eval (ct + 63#64)).toNat := by
    have := hcount
    rw [eY, eCt] at this
    simp only [ctCells, BitVec.toNat_zero, Nat.zero_div, Nat.add_zero] at this
    have : l.toNat < ct.toNat := hlt
    omega
  have hC := hcall (by simp [hz]) s (cws ((List.range 51).map x) iDg 4) hs
    (keyIn_congr _ _ s hkey (fun i hi _ => by rw [eC i (by omega), hx i (by omega)])) hrec hpos hcount
  have hhc : hdrCell (a0 + 1#64) C = a0 := by
    unfold hdrCell
    rw [eY]
    simp only [BitVec.toNat_zero, Nat.zero_div, Nat.add_zero]
    exact BitVec.add_sub_cancel a0 1#64
  have e2 : ∀ k < 23, cw C k = cw ((List.range 51).map x) k := fun k hk => (eC k hk).trans (hx k (by omega)).symm
  have eTyp : cw C iTyp = typ := by rw [← hCd]; rfl
  have h := hC (by rw [eC iAdv (by decide), eTyp]; exact ht)
  rw [hhc] at h
  unfold FromHeader at h
  rw [e2 iSeq (by decide), e2 iAdv (by decide)] at h
  exact h recs plain hr ha

set_option maxHeartbeats 4000000 in
theorem start_region (H : Hash8) :
    RegionSatisfiesContract recordBook (spongeOf H) (contracts H) recStartSrc := by
  unfold recStartSrc
  refine regionSatisfiesContract_regionC _ _ _ _ _ _ _ _ ?_
  refine regionSatisfiesContract_of_carried _ _ _ _ (by decide +kernel) rfl ?_
  intro mem a0 a1 fuelIn x
  sop_bvcgen (kernel)
  change start mem a0 a1 ((List.range 51).map x) v247
  exact start_step H mem a0 a1 v247 x v55 v56 v57 v58 rfl rfl htrap58 w98 hsat98 hin98 v215 v218 v221 rfl
    v247 (fun h => hcallT181 h rfl)


/-- The two chunk exits both preserve the advice and type. Reuse
`chunk_recSoFar` for the block, and `hp_next` for the common header. -/
private theorem chunk_step (H : Hash8) (mem : Heap) (a0 a1 ret : BitVec 64) (x : Nat → BitVec 64)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64)
    (hm0 : mem a0 = (c0, c1)) (hm1 : mem (a0 + 1#64) = (c2, c3)) (hm2 : mem (a0 + 2#64) = (c4, c5))
    (hm3 : mem (a0 + 3#64) = (c6, c7))
    (w : Nat → BitVec 64) (hsat : PanZk.Zkvm.SemVmChaCha.chachaBlock.val.Sat w)
    (hin : ∀ i < 14, w i = [x 0, x 1, x 2, x 3, x 34 ^^^ x 36, x 35, c0, c1, c2, c3, c4, c5, c6, c7].getD i 0#64)
    (g1 g2 g3 g4 : BitVec 64 × BitVec 64 × BitVec 64)
    (hg1 : g1 = polyCellW x (x 23, x 24, x 25) (x 37) c0 c1) (hg2 : g2 = polyCellW x g1 (x 37 + 16#64) c2 c3)
    (hg3 : g3 = polyCellW x g2 (x 37 + 32#64) c4 c5) (hg4 : g4 = polyCellW x g3 (x 37 + 48#64) c6 c7)
    (e0 e1 e2 e3 d0 d1 d2 d3 : BitVec 64)
    (hh1 : [e0, e1, e2, e3] = H [x 11, x 12, x 13, x 14, c0, c1, c2, c3])
    (hh2 : [d0, d1, d2, d3] = H [e0, e1, e2, e3, c4, c5, c6, c7])
    (htrap : (neZeroMask64 (chunkBadW mem x (fun t => w (174 + t)) [c0, c1, c2, c3, c4, c5, c6, c7])).getLsbD 0 = false)
    (r1 r2 : BitVec 64)
    (hmore : (neZeroMask64 (a1 - 1#64)).getLsbD 0 = true →
      chunk H mem (a0 + 4#64) (a1 - 1#64) (chunkCarry x d0 d1 d2 d3 g4.1 g4.2.1 g4.2.2 (w 181)
        (chunkTypW mem x fun t => w (174 + t)) (muxVal64 (isZeroMask64 (x 37)) (w 174) (x 46))) r1)
    (hlast : (isZeroMask64 (a1 - 1#64)).getLsbD 0 = true →
      finish H mem (a0 + 4#64) 0#64 (chunkCarry x d0 d1 d2 d3 g4.1 g4.2.1 g4.2.2 (w 181)
        (chunkTypW mem x fun t => w (174 + t)) (muxVal64 (isZeroMask64 (x 37)) (w 174) (x 46))) r2) :
    chunk H mem a0 a1 ((List.range 51).map x) ret := by
  intro s dg0 hs hkey hR ha1 hcount
  have hx : ∀ k < 51, cw ((List.range 51).map x) k = x k := fun k hk => cw_range x 51 k hk
  have hb := hR.1
  have hb2 := hR.2.1
  have hb3 := hR.2.2.1
  simp (disch := decide) only [hx] at hcount hb hb2 hb3
  simp only [iY, iCt] at hcount hb hb2 hb3
  have hrec := chunk_recSoFar H mem a0 a1 x s dg0 hs hkey hR ha1 hcount c0 c1 c2 c3 c4 c5 c6 c7 hm0 hm1 hm2 hm3
    w hsat hin g1 g2 g3 g4 hg1 hg2 hg3 hg4 e0 e1 e2 e3 d0 d1 d2 d3 hh1 hh2
    (RecordKdf.eq_zero_of_neZero_bit _ htrap)
  generalize hCd : chunkCarry x d0 d1 d2 d3 g4.1 g4.2.1 g4.2.2 (w 181) (chunkTypW mem x fun t => w (174 + t))
    (muxVal64 (isZeroMask64 (x 37)) (w 174) (x 46)) = C at hrec hmore hlast
  have hKI : KeyIn C s := keyIn_congr _ _ s hkey (fun i hi _ => by
    rw [← hCd, chunkCarry_lt11 _ _ _ _ _ _ _ _ _ _ _ i hi, hx i (by omega)])
  have eY : cw C iY = x 37 + 64#64 := by rw [← hCd]; rfl
  have eCt : cw C iCt = x 31 := by rw [← hCd]; rfl
  have hyb : (x 37).toNat < 2 ^ 20 := by unfold ctCells at hb2; omega
  have hY : (x 37 + 64#64).toNat = (x 37).toNat + 64 := by
    have e : (x 37 + 64#64).toNat = ((x 37).toNat + 64) % 2 ^ 64 := BitVec.toNat_add _ _
    omega
  have hhc : hdrCell (a0 + 4#64) C = hdrCell a0 ((List.range 51).map x) := by
    unfold hdrCell
    rw [eY, hY, hx _ (by decide)]
    exact hp_next a0 _
  have transfer : insideRecord mem (a0 + 4#64) C s → insideRecord mem a0 ((List.range 51).map x) s := by
    unfold insideRecord FromHeader
    rw [hhc, ← hCd]
    exact id
  have e1 : (a1 - 1#64).toNat = (2 ^ 64 - 1 + a1.toNat) % 2 ^ 64 := BitVec.toNat_sub _ _
  have ha : a1.toNat < 2 ^ 64 := a1.isLt
  by_cases hm : a1.toNat = 1
  · -- the last chunk: `rec_end`
    have hz : (isZeroMask64 (a1 - 1#64)).getLsbD 0 = true := by
      rw [isZero_bit, decide_eq_true_iff]
      apply BitVec.eq_of_toNat_eq
      rw [e1, hm]
      rfl
    have h := hlast hz s dg0 hs hKI hrec (by
      rw [eY, eCt, hY]; unfold ctCells at hcount ⊢; omega)
    exact transfer h
  · -- more chunks: `chunk`
    have hnz : (neZeroMask64 (a1 - 1#64)).getLsbD 0 = true := by
      simp only [neZeroMask64, maskOf_bit0, decide_eq_true_iff]
      intro h0
      have := congrArg BitVec.toNat h0
      rw [e1] at this
      simp only [BitVec.toNat_zero] at this
      omega
    have h := hmore hnz s dg0 hs hKI hrec (by omega) (by
      rw [eY, eCt, hY]; unfold ctCells at hcount ⊢; omega)
    exact transfer h

set_option maxHeartbeats 4000000 in
theorem chunk_region (H : Hash8) :
    RegionSatisfiesContract recordBook (spongeOf H) (contracts H) chunkSrc := by
  unfold chunkSrc
  refine regionSatisfiesContract_regionC _ _ _ _ _ _ _ _ ?_
  refine regionSatisfiesContract_of_carried _ _ _ _ (by decide +kernel) rfl ?_
  intro mem a0 a1 fuelIn x
  sop_bvcgen (kernel)
  change chunk H mem a0 a1 ((List.range 51).map x) v1376
  have hh1 : [v327, v328, v329, v330] = H [x 11, x 12, x 13, x 14, v54, v55, v58, v59] := by
    simpa [spongeOf] using hhash239
  have hh2 : [v331, v332, v333, v334] = H [v327, v328, v329, v330, v62, v63, v66, v67] := by
    simpa [spongeOf] using hhash240
  exact chunk_step H mem a0 a1 v1376 x v54 v55 v58 v59 v62 v63 v66 v67 rfl rfl rfl rfl w12 hsat12 hin12
    (v135, v136, v137) (v198, v199, v200) (v261, v262, v263) (v324, v325, v326) rfl rfl rfl rfl
    v327 v328 v329 v330 v331 v332 v333 v334 hh1 hh2 htrap1257 v1374 v1375
    (fun h => hcallT1273 h rfl) (fun h => hcallT1274 h rfl)


#assert_std_axioms root_region start_region chunk_region
end PanZk.Zkvm.SolanaSquared.PublicHttps.Close
