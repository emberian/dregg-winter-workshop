-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonAtPath
import PanZk.Zkvm.PublicHttpsJsonString

/-! # Exact key comparison in the directory's JSON call

The position may exceed the pinned length. In that case the arbitrary
byte returned by the block selector cannot create a match.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word DW)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook (U readBlockByte)
open PanZk.Zkvm.SolanaSquared.PublicHttps (readBlockByte_bwp)
open PanZk.Zkvm.SolanaSquared.PublicHttps.Json (InString StringCheck)
open PanZk.WitnessedCall (Bytes jsonLex ser)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {mem : Heap} {sp : SpongeRel} {CallOk : SRec → Prop} {g : W .mask}
  {V : Nat → Word} {es : ESt} {n : Nat} {key seen : Bytes} {p : Word}

/-- The selected byte matters only before the end of the pinned key. -/
theorem keySelect_bwp {d : DW} {i : U} (seg : SegAt mem p (.key key))
    (hd : d.Lt n) (hi : i.id < n) (blk : d.v V = keyBlock mem p) :
    SemBWP mem sp CallOk V g true n es (readBlockByte d i) (fun out n' _ =>
      n ≤ n' ∧ out.id < n' ∧ ((V i.id).toNat < (mem p).2.toNat →
        (V out.id).toNat = key.getD (V i.id).toNat 0)) := by
  by_cases bound : (V i.id).toNat < (mem p).2.toNat
  · refine (keyByte_bwp seg hd hi blk bound).weaken ?_
    exact fun _ _ _ _ h => ⟨h.1, h.2.1, fun _ => h.2.2⟩
  · refine (readBlockByte_bwp hd hi).weaken ?_
    exact fun _ _ _ _ h => ⟨h.1, h.2.1, fun bad => (bound bad).elim⟩

/-- At the live pinned segment, the full-match mask tests the decoded
key on a closing quote, and a character extends both the comparison
prefix and the literal decoder. -/
def KeyResult (key seen : Bytes) (b next : Word) (full : Bool) : Prop :=
  if b.toNat = 34 then
    (full = true ↔ seen = key) ∧ jsonLex (34 :: seen ++ [34]) = some (ser (.str seen))
  else
    KeyPrefix key (seen ++ [b.toNat]) next ∧ InString (seen ++ [b.toNat]) (seen ++ [b.toNat]) false

private theorem bit_not (w : Word) : (~~~w).getLsbD 0 = !w.getLsbD 0 := by simp

/-- Continuation rule from `s3Char` through `keyFullMatch`. The state-3
guard supplies `checked`, and the block selection supplies `want`. -/
theorem keyCompare_bwp {a3 s3Close isKeyM notEscM backslash depthEqMd1 hasSeg : W .mask}
    {keyPos keyOk segTag segParam b wantSegByte one zero : U}
    (ha : a3.id < n) (hs : s3Close.id < n) (hk : isKeyM.id < n) (he : notEscM.id < n)
    (hb : backslash.id < n) (hd : depthEqMd1.id < n) (hg : hasSeg.id < n)
    (hi : keyPos.id < n) (ho : keyOk.id < n) (ht : segTag.id < n) (hl : segParam.id < n)
    (hc : b.id < n) (hw : wantSegByte.id < n) (h1 : one.id < n) (h0 : zero.id < n)
    (va : (V a3.id).getLsbD 0 = true) (vk : (V isKeyM.id).getLsbD 0 = true)
    (ve : (V notEscM.id).getLsbD 0 = true) (vd : (V depthEqMd1.id).getLsbD 0 = true)
    (vg : (V hasSeg.id).getLsbD 0 = true) (v1 : V one.id = 1#64) (v0 : V zero.id = 0#64)
    (vb : (V backslash.id).getLsbD 0 = decide ((V b.id).toNat = 92))
    (vs : (V s3Close.id).getLsbD 0 = decide ((V b.id).toNat = 34))
    (seg : SegAt mem p (.key key)) (header : (V segTag.id, V segParam.id) = mem p)
    (checked : StringCheck 1#64 (V b.id).toNat)
    (want : (V keyPos.id).toNat < (mem p).2.toNat →
      (V wantSegByte.id).toNat = key.getD (V keyPos.id).toNat 0)
    (cursor : (V keyPos.id).toNat = seen.length)
    (pref : KeyPrefix key seen (V keyOk.id)) (decoded : InString seen seen false)
    {goal : U → Nat → ESt → Prop} (k : W .mask → W .mask → U → W .mask → SemM U)
    (after : ∀ (ch kc : W .mask) (ok : U) (full : W .mask) n' es', n ≤ n' →
      ch.id < n' → kc.id < n' → ok.id < n' → full.id < n' →
      (V kc.id).getLsbD 0 = !decide ((V b.id).toNat = 34) →
      KeyResult key seen (V b.id) (V ok.id) ((V full.id).getLsbD 0) →
      SemBWP mem sp CallOk V g true n' es' (k ch kc ok full) goal) :
    SemBWP mem sp CallOk V g true n es (do
      let s3Char ← a3 &&w (← ~w s3Close)
      let s3KeyChar ← s3Char &&w isKeyM
      let notBs ← ~w backslash
      let rawKeyByte ← notEscM &&w notBs
      let keyByteOk ← (← rawKeyByte &&w (← keyPos <w segParam)) &&w (← b === wantSegByte)
      let keyOkNz ← neZeroW keyOk
      let keyOkNext3 ← muxW (← s3KeyChar &&w keyOkNz) (← muxW keyByteOk one zero) keyOk
      let keyFullMatch ← (← keyOkNz &&w (← keyPos === segParam)) &&w
        (← depthEqMd1 &&w (← hasSeg &&w (← segTag === one)))
      k s3Char s3KeyChar keyOkNext3 keyFullMatch) goal := by
  mstep notClose vnc
  mstep ch vch
  mstep kc vkc
  mstep notBs vnb
  mstep raw vraw
  mstep beforeLen vlt
  mstep candidate vcan
  mstep eqByte veq
  mstep byteOk vok
  mstep nz vnz
  mstep update vup
  mstep bit vbit
  mstep ok vnext
  mstep atLen vat
  mstep keyLen vlen
  mstep tag vtag
  mstep present vp
  mstep atDepth vdepth
  mstep full vfull
  have keyChar : (V kc.id).getLsbD 0 = !decide ((V b.id).toNat = 34) := by
    simp only [vkc, vch, vnc, BitVec.getLsbD_and, va, vk, bit_not, vs,
      Bool.true_and, Bool.and_true]
  refine after ch kc ok full _ _ (by omega) (by omega) (by omega) (by omega) (by omega) keyChar ?_
  obtain ⟨size, _, head, _⟩ := seg
  have tagOne : V segTag.id = 1#64 := congrArg Prod.fst (header.trans head)
  have sizeEq : (mem p).2.toNat = key.length := by
    rw [head]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show key.length < 2^64 by omega)]
  have param : (V segParam.id).toNat = key.length := by rw [← sizeEq, ← header]
  have rawByte := checked.key rfl
  have lex := checked.step decoded
  simp only [show (1#64).getLsbD 1 = false from rfl, Bool.false_eq_true, ite_false,
    ite_eq_right rawByte] at lex
  unfold KeyResult
  split
  · rename_i endKey
    rw [ite_eq_left endKey, endKey] at lex
    refine ⟨?_, lex⟩
    have test : V keyPos.id = V segParam.id ↔ seen.length = key.length := by
      rw [← BitVec.toNat_inj, cursor, param]
    simpa only [vfull, vlen, vdepth, vnz, vat, vp, vtag, v1, tagOne, vd, vg,
      BitVec.getLsbD_and, maskOf_getLsbD_zero, Bool.and_eq_true, decide_eq_true_eq,
      test, eq_self, and_true, true_and] using pref.close
  · rename_i more
    rw [ite_eq_right more] at lex
    refine ⟨?_, lex⟩
    rw [sizeEq, cursor] at want
    have charBit : (V kc.id).getLsbD 0 = true := by
      simp only [vkc, vch, vnc, BitVec.getLsbD_and, va, vk, bit_not, vs, decide_eq_false more]
      rfl
    have byteBit : (V byteOk.id).getLsbD 0 = true ↔
        seen.length < key.length ∧ V b.id = V wantSegByte.id := by
      simp only [vok, vcan, vraw, vnb, vlt, veq, ve, vb, bit_not, BitVec.getLsbD_and,
        maskOf_getLsbD_zero, decide_eq_false rawByte, cursor, param, Bool.and_eq_true,
        decide_eq_true_eq, eq_self, true_and, Bool.not_false]
    simpa only [vnext, vup, vnz, vbit, charBit, byteBit, BitVec.getLsbD_and,
      maskOf_getLsbD_zero, Bool.and_eq_true, true_and, decide_eq_true_eq, v1, v0]
      using pref.step (V b.id) (V wantSegByte.id) want

#assert_std_axioms keySelect_bwp keyCompare_bwp
#print axioms keyCompare_bwp

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
