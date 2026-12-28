-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonWords
import PanZk.Zkvm.PublicHttpsJsonEof

/-! # Output of the installed JSON reader

Continuation rules for the two inline sequences in region 28. A disabled
hash has no semantic obligation. The same byte sequence indexes the
checked length and the chain of asked blocks, including a truncated chain.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.MlDsaBook (lowW bwp_lowW)
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW Comp Asked IsComp hashD muxD muxD_bwp chain ChainIn)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall (Bytes ByteRange)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {H : Comp} {Q : Asked} {sp : SpongeRel} {mem : Heap} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {goal : U → Nat → ESt → Prop}

/-- The byte emission block from `byteIdx` through `emittedAfterEmit`. -/
theorem emit_bwp (hs : IsComp H Q sp) {doEmit : W .mask} {b capPos curWord wordsEmitted
    maxWords zero one seven : U} {wordsAcc : DW} {len : Word} {s : Bytes}
    (he : doEmit.id < n) (hb : b.id < n) (hp : capPos.id < n) (hw : curWord.id < n)
    (hc : wordsEmitted.id < n) (hr : maxWords.id < n) (hz : zero.id < n)
    (h1 : one.id < n) (h7 : seven.id < n) (ha : wordsAcc.Lt n)
    (vz : V zero.id = 0#64) (v1 : V one.id = 1#64) (v7 : V seven.id = 7#64)
    (byte : (V b.id).toNat < 256)
    (space : (V doEmit.id).getLsbD 0 = true → (V capPos.id).toNat + 1 < 2^64)
    (packedIn : Packing H Q len (V maxWords.id) (V capPos.id) (V curWord.id)
      (V wordsEmitted.id) (wordsAcc.v V) s)
    (k : DW → U → U → U → SemM U)
    (next : ∀ (a : DW) (w p c : U) n' es', n ≤ n' → a.Lt n' → w.id < n' → p.id < n' →
      c.id < n' → Packing H Q len (V maxWords.id) (V p.id) (V w.id) (V c.id) (a.v V)
        (if (V doEmit.id).getLsbD 0 then s ++ [(V b.id).toNat] else s) →
      SemBWP mem sp CallOk V g true n' es' (k a w p c) goal) :
    SemBWP mem sp CallOk V g true n es (do
      let byteIdx ← lowW 3 capPos
      let shiftedB ← shlByte b byteIdx
      let curWordWithB ← curWord ^w shiftedB
      let capPos1 ← capPos +w one
      let wordFull ← byteIdx === seven
      let hasRoom ← wordsEmitted <w maxWords
      let doPushFull ← (← doEmit &&w wordFull) &&w hasRoom
      let accPushed ← withGuard doPushFull (hashD wordsAcc ⟨curWordWithB, zero, zero, zero⟩)
      let accAfterEmit ← muxD doPushFull accPushed wordsAcc
      let curWordAfterEmit ← muxW doEmit (← muxW wordFull zero curWordWithB) curWord
      let capPosAfterEmit ← muxW doEmit capPos1 capPos
      let emittedPlus1 ← wordsEmitted +w one
      let emittedAfterEmit ← muxW doPushFull emittedPlus1 wordsEmitted
      k accAfterEmit curWordAfterEmit capPosAfterEmit emittedAfterEmit) goal := by
  refine (bwp_lowW (by decide) hp).step ?_
  intro idx _ _ _ ⟨_, hi, vi⟩
  refine (shlByte_bwp (by omega) hi).step ?_
  intro shifted _ _ _ ⟨_, _, vb⟩
  mstep added va
  mstep inc vinc
  mstep full vf
  mstep room vr
  mstep fill vfill
  mstep push vpush
  refine (guardedHash hs (by omega) (ha.mono (by omega))
    ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩).step ?_
  intro out _ _ _ ⟨_, hout, hv⟩
  refine (muxD_bwp (by omega) hout (ha.mono (by omega))).step ?_
  intro a _ _ _ ⟨_, hacc, vacc⟩
  mstep reset vreset
  mstep w vw
  mstep p vp
  mstep bumped vbump
  mstep c vc
  refine next a w p c _ _ (by omega) (hacc.mono (by omega)) (by omega) (by omega) (by omega) ?_
  have eq : (V full.id).getLsbD 0 = true ↔ (V capPos.id).toNat % 8 = 7 := by
    rw [vf, v7, maskOf_getLsbD_zero, decide_eq_true_eq, ← BitVec.toNat_inj, vi]
    rfl
  have pushEq : (V push.id).getLsbD 0 = true ↔ (V doEmit.id).getLsbD 0 = true ∧
      (V capPos.id).toNat % 8 = 7 ∧ (V wordsEmitted.id).toNat < (V maxWords.id).toNat := by
    simp only [vpush, vfill, vr, BitVec.getLsbD_and, maskOf_getLsbD_zero, Bool.and_eq_true,
      decide_eq_true_eq, eq, and_assoc]
  rw [vp, vw, vc, vacc]
  cases onByte : (V doEmit.id).getLsbD 0 with
  | false =>
    have noPush := mt pushEq.mp (fun t => Bool.false_ne_true (onByte.symm.trans t.1))
    simpa only [ite_eq_right noPush, Bool.false_eq_true, ite_false] using packedIn
  | true =>
    have val : V added.id = V curWord.id ^^^ (V b.id <<< (8 * ((V capPos.id).toNat % 8))) := by
      rw [va, vb, vi, show 2^3 = 8 by decide, Nat.mod_mod]
    have step := packedIn.emit (V b.id) byte (space onByte) (next := out.v V) (by
      intro h
      have hash := hv (pushEq.mpr ⟨onByte, h⟩)
      simpa only [DW.v, vz, val] using hash)
    simp only [onByte, true_and] at pushEq
    simpa only [ite_true, vinc, vbump, v1, vreset, vz, val, eq, pushEq] using step

#assert_std_axioms emit_bwp
#print axioms emit_bwp

/-- A completed capture, including every query that produced the digest. -/
def Captured (H : Comp) (Q : Asked) (len room : Word) (acc : Dg) (raw : Bytes) : Prop :=
  let bs := blocks room (len :: allWords raw)
  raw.length = len.toNat ∧ ByteRange raw ∧ acc = chain H bs ∧ ChainIn H Q Dg.zero bs

/-- The length check and possible partial block, through `emitted'`.
After the first completion the digest, rather than the reset scratch
word, records the full capture up to the caller's quota. -/
theorem finish_bwp (hs : IsComp H Q sp) {capFinish : W .mask} {capPosAfterEmit curWordAfterEmit
    emittedAfterEmit maxWords valLen zero one : U} {accAfterEmit : DW} {s : Bytes}
    (hf : capFinish.id < n) (hp : capPosAfterEmit.id < n) (hw : curWordAfterEmit.id < n)
    (hc : emittedAfterEmit.id < n) (hr : maxWords.id < n) (hl : valLen.id < n)
    (hz : zero.id < n) (h1 : one.id < n) (ha : accAfterEmit.Lt n)
    (vz : V zero.id = 0#64)
    (packedIn : Packing H Q (V valLen.id) (V maxWords.id) (V capPosAfterEmit.id)
      (V curWordAfterEmit.id) (V emittedAfterEmit.id) (accAfterEmit.v V) s)
    (k : DW → U → U → SemM U)
    (next : ∀ (a : DW) (w c : U) n' es', n ≤ n' → a.Lt n' → w.id < n' → c.id < n' →
      (if (V capFinish.id).getLsbD 0 then Captured H Q (V valLen.id) (V maxWords.id) (a.v V) s
        else Packing H Q (V valLen.id) (V maxWords.id) (V capPosAfterEmit.id)
          (V w.id) (V c.id) (a.v V) s) →
      SemBWP mem sp CallOk V g true n' es' (k a w c) goal) :
    SemBWP mem sp CallOk V g true n es (do
      withGuard capFinish (requireEqW capPosAfterEmit valLen)
      let finRem ← lowW 3 capPosAfterEmit
      let doFlushFin ← (← capFinish &&w (← neZeroW finRem)) &&w (← emittedAfterEmit <w maxWords)
      let accFlushed ← withGuard doFlushFin (hashD accAfterEmit ⟨curWordAfterEmit, zero, zero, zero⟩)
      let wordsAcc' ← muxD doFlushFin accFlushed accAfterEmit
      let curWord' ← muxW capFinish zero curWordAfterEmit
      let emittedFinPlus1 ← emittedAfterEmit +w one
      let emitted' ← muxW doFlushFin emittedFinPlus1 emittedAfterEmit
      k wordsAcc' curWord' emitted') goal := by
  refine bwp_withGuard_bind hf fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, checked⟩
  refine (bwp_lowW (by decide) (by omega)).step ?_
  intro rem _ _ _ ⟨_, _, vr⟩
  mstep partialW vp
  mstep anyPartial vap
  mstep fits vfits
  mstep flush vf
  refine (guardedHash hs (by omega) (ha.mono (by omega))
    ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩).step ?_
  intro out _ _ _ ⟨_, hout, hv⟩
  refine (muxD_bwp (by omega) hout (ha.mono (by omega))).step ?_
  intro a _ _ _ ⟨_, hacc, vacc⟩
  mstep w vw
  mstep bumped vbump
  mstep c vc
  refine next a w c _ _ (by omega) (hacc.mono (by omega)) (by omega) (by omega) ?_
  have remEq : V rem.id ≠ 0#64 ↔ (V capPosAfterEmit.id).toNat % 8 ≠ 0 := by
    simp only [ne_eq, ← BitVec.toNat_inj, vr] <;> rfl
  have flushEq : (V flush.id).getLsbD 0 = true ↔ (V capFinish.id).getLsbD 0 = true ∧
      (V capPosAfterEmit.id).toNat % 8 ≠ 0 ∧ (V emittedAfterEmit.id).toNat < (V maxWords.id).toNat := by
    simp only [vf, vap, vp, vfits, BitVec.getLsbD_and, maskOf_getLsbD_zero, Bool.and_eq_true,
      decide_eq_true_eq, remEq, and_assoc]
  split
  · rename_i fin
    refine packedIn.finish (checked (by rw [fin]; rfl)) ?_
    split
    · rename_i p
      rw [vacc, ite_eq_left (flushEq.mpr ⟨fin, p⟩)]
      simpa only [DW.v, vz] using hv (flushEq.mpr ⟨fin, p⟩)
    · rename_i np
      rw [vacc, ite_eq_right (fun h => np (flushEq.mp h).2)]
  · rename_i openCap
    have nf := mt flushEq.mp (fun t => openCap t.1)
    rw [vc, vw, vacc, ite_eq_right nf, ite_eq_right nf, ite_eq_right openCap]
    exact packedIn

#assert_std_axioms finish_bwp
#print axioms finish_bwp

end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
