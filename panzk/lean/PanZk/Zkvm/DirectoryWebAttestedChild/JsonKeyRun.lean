-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonKey
import PanZk.Zkvm.PublicHttpsJsonFinal

/-! # The pinned key and the actual adjacent scanner call

When reading a top-level key at the single requested segment, the
comparison is against the bytes at the pinned pointer. On a closing
quote the child's match depth is one exactly for the decoded key.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp dwAt)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.Zkvm.SolanaSquared.PublicHttps
open PanZk.Zkvm.SolanaSquared.PublicHttps.Json
open PanZk.WitnessedCall (Bytes ser jsonLex)
open PanZk.WitnessedCall.Text (streamByte)

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private theorem keyNot (w : Word) : (~~~w).getLsbD 0 = !w.getLsbD 0 := by simp

private theorem boundedMux {mem : Heap} {sp : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g c : W .mask} {gv : Bool} {n : Nat} {es : ESt} {x y : U} :
    SemBWP mem sp CallOk V g gv n es (muxW c x y) (fun out n' _ => out.id < n') :=
  ⟨fun _ _ _ _ _ _ => Nat.lt_succ_self n⟩

local macro "keySkip" : tactic => `(tactic| (
  refine SemBWP.step (P := fun _ _ _ => True) ⟨fun _ _ _ _ _ _ => True.intro⟩ ?_
  intro _ _ _ _ _))

local macro "keyAnd" w:ident h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_andW (by jsonIdx) (by jsonIdx))).step ?_
  intro $w _ _ _ ⟨_, _, _, $h⟩))

local macro "keyOr" w:ident h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_orW (by jsonIdx) (by jsonIdx))).step ?_
  intro $w _ _ _ ⟨_, _, _, $h⟩))

local macro "keyMux" w:ident h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_muxW (by jsonIdx) (by jsonIdx) (by jsonIdx))).step ?_
  intro $w _ _ _ ⟨_, _, _, $h⟩))

open Lean Meta Elab Tactic in
elab "keyBeforeNext" : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  unless tgt.isAppOfArity ``SemBWP 11 do throwError "expected scanner WP"
  let term := tgt.getAppArgs[9]!.consumeMData.headBeta
  unless term.isAppOfArity ``Bind.bind 6 do
    evalTactic (← `(tactic| dsimp only))
    return
  let op := term.getAppArgs[4]!.consumeMData
  if op.getAppFn.isConstOf ``jsonNextStateW then throwError "next state"
  evalTactic (← `(tactic| keySkip))

variable {big : SemBook} {cell : Nat} {H : Comp} {Q : Asked}
  {mem : Heap} {sp : SpongeRel} {r : SRec}

/-- One top-level key byte, observed at the next call. No assumption
about the next comparison bit, path depth, or contents of the key block
is needed beyond the current segment and prefix invariants. -/
theorem key_next (hb : HasPublicHttps big cell) (hs : IsComp H Q sp)
    (hd : BookSem big mem sp r) (hr : r.region = 28#64) (ok : r.status = 0#64)
    (st : r.carry.getD 1 0#64 = 3#64) (isKey : r.carry.getD 9 0#64 = 1#64)
    (depth : r.carry.getD 3 0#64 = 1#64) (md : r.carry.getD 4 0#64 = 0#64)
    (segments : r.carry.getD 6 0#64 = 1#64) {key seen : Bytes}
    (segment : SegAt mem (r.carry.getD 5 0#64) (.key key))
    (cursor : (r.carry.getD 7 0#64).toNat = seen.length)
    (prefixOK : KeyPrefix key seen (r.carry.getD 8 0#64)) (decoded : InString seen seen false) :
    let b := streamByte mem (r.carry.getD 0 0#64) r.arg0.toNat
    ∃ child, BookSem big mem sp child ∧ child.region = 28#64 ∧ child.status = 0#64 ∧
      (if b = 34 then
        child.carry.getD 4 0#64 = (if seen = key then 1#64 else 0#64) ∧
          jsonLex (34 :: seen ++ [34]) = some (ser (.str seen))
       else
        child.carry.getD 7 0#64 = r.carry.getD 7 0#64 + 1#64 ∧
        KeyPrefix key (seen ++ [b]) (child.carry.getD 8 0#64) ∧
        InString (seen ++ [b]) (seen ++ [b]) false) := by
  have checked := string_of_run hb hs hd hr ok st
  rw [isKey] at checked
  have neof : r.arg0 ≠ r.arg1 := by
    intro e
    have h := EndCheck.complete (eof_of_run hb hs hd hr ok e)
    dsimp only at h
    rw [st] at h
    rcases h with h | h <;> contradiction
  refine of_run hb hd hr ok _ ?_
  intro V es v0 v1 vc
  jsonInputs
  jsonLit zero vz 0
  jsonLit one v1' 1
  jsonLit two v2 2
  jsonLit three v3 3
  jsonLit four v4 4
  jsonLit five v5 5
  jsonLit six v6 6
  jsonLit seven v7 7
  mstep eq he
  mstep ne hn
  refine (checkEof_bwp hs (by omega) (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by constructor <;> dsimp [dwAt] <;> omega)
    (by dsimp; omega) vz v1' v2 v4 v5).step ?_
  intro ⟨sk, st4, st5, found⟩ _ _ _ ⟨_, bsk, b4, b5, _, _, _, s5, _, _⟩
  dsimp only at bsk b4 b5 s5 ⊢
  have activeBit : (V ne.id).getLsbD 0 = true := by
    change V eq.id = maskOf (decide (V 0 = V 1)) at he
    simp [hn, he, v0, v1, neof]
  refine bwp_withGuard_bind (by omega) fun _ _ _ _ _ => ?_
  refine (readStreamByte_bwp (by dsimp; omega) (by dsimp; omega)).weaken ?_
  intro b _ _ _ ⟨_, _, byte⟩
  replace byte := byte (by rw [activeBit]; rfl)
  mstep inc incVal
  refine (byteClass_bwp (by omega) (by omega) (by omega) v1' v5).step ?_
  intro f n₀ _ _ ⟨_, cf⟩
  have wires : 25 ≤ n₀ := by omega
  obtain ⟨_, ws⟩ := cf.isWS
  obtain ⟨_, slash⟩ := cf.isBackslash
  obtain ⟨_, quote⟩ := cf.isQuote
  obtain ⟨_, _⟩ := cf.isRBrack
  mstep m0 h0
  mstep m1 h1
  mstep m2 h2
  mstep m3 h3
  mstep m6 h6
  mstep m7 h7
  change (V b.id).toNat = streamByte mem (V (2+0)) (V 0).toNat at byte
  rw [vc 0 (by decide), v0] at byte
  have state := (vc 1 (by decide)).trans st
  have matchZero := (vc 4 (by decide)).trans md
  have plen := (vc 6 (by decide)).trans segments
  have dep := (vc 3 (by decide)).trans depth
  have flags := (vc 9 (by decide)).trans isKey
  mstep hasSeg vseg
  mstep md2 vmd2
  mstep offset voff
  mstep addr vaddr
  keyAnd readCond vread
  have has : (V hasSeg.id).getLsbD 0 = true := by
    simp only [vseg, matchZero, plen, maskOf_getLsbD_zero]
    rfl
  have enabled : (V readCond.id).getLsbD 0 = true := by
    rw [vread, BitVec.getLsbD_and, activeBit, has]; rfl
  have address : V addr.id = r.carry.getD 5 0#64 := by
    simp [vaddr, voff, vmd2, matchZero, vc 5 (by decide)]
  refine bwp_withGuard_bind (by jsonIdx) fun _ _ _ _ _ => ?_
  refine (bwp_consReadW (by dsimp only [W.toConsPtr]; omega)).weaken ?_
  intro ⟨tag, param⟩ _ _ _ ⟨_, btag, bparam, head, _⟩
  dsimp only at btag bparam head ⊢
  have header : (V tag.id, V param.id) = mem (r.carry.getD 5 0#64) := by
    have h := head (by rw [enabled]; rfl)
    rw [← address]
    exact Prod.ext h.1 h.2
  mstep keyPtr vkptr
  refine bwp_withGuard_bind (by jsonIdx) fun _ _ _ _ _ => ?_
  refine (readLinearD_bwp (by jsonIdx)).weaken ?_
  intro d _ _ _ ⟨_, bd, vd⟩
  have kb : d.v V = keyBlock mem (r.carry.getD 5 0#64) := by
    rw [vd (by rw [enabled]; rfl), vkptr, address]
    rfl
  refine (keySelect_bwp segment bd (by dsimp; omega) kb).step ?_
  intro desired _ _ _ ⟨_, _, wanted⟩
  iterate 4 keySkip
  try dsimp only
  keyOr a ha
  keyOr d1 hd'
  keyOr c hc
  keyOr e hein
  keyOr j hj
  keyAnd skip hskip
  mstep noskip hnoskip
  keyAnd active hactive
  iterate 21 keySkip
  keyAnd a1 ha1
  keyAnd a7 ha7
  keyOr a17 ha17
  keySkip
  keyAnd s17Quote v17
  iterate 7 keySkip
  keyAnd a2 ha2
  keySkip
  refine (SemBWP.of_semWP (wp_notW (by jsonIdx))).step ?_
  intro notBracket _ _ _ ⟨_, _, _, vnb⟩
  keyAnd elem velem
  keySkip
  refine (SemBWP.of_semWP (wp_addW
    (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) wires) (by jsonIdx)) (by jsonIdx))).step ?_
  intro md1 _ _ _ ⟨_, _, _, vmd1⟩
  refine (SemBWP.of_semWP (wp_eqW
    (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) wires) (by jsonIdx)) (by jsonIdx))).step ?_
  intro atDepth _ _ _ ⟨_, _, _, vdep⟩
  iterate 5 keySkip
  keyAnd a3 ha3
  refine (SemBWP.of_semWP (wp_bit0W
    (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) wires) (by jsonIdx)))).step ?_
  intro keyM _ _ _ ⟨_, _, _, keyV⟩
  refine (SemBWP.of_semWP (wp_shrW
    (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) wires) (by jsonIdx)))).step ?_
  intro shift _ _ _ ⟨_, _, _, shiftV⟩
  refine (SemBWP.of_semWP (wp_bit0W (by jsonIdx))).step ?_
  intro esc _ _ _ ⟨_, _, _, escV⟩
  refine (SemBWP.of_semWP (wp_notW (by jsonIdx))).step ?_
  intro notEsc _ _ _ ⟨_, _, _, notEscV⟩
  iterate 20 keySkip
  keyAnd plain plainV
  keyAnd close closeV
  keyAnd keyClose keyCloseV
  iterate 4 keySkip
  have onStr : (V a3.id).getLsbD 0 = true := by
    simp only [ha3, hactive, hnoskip, hskip, hj, hc, ha, hd', hein, h0, h1, h2, h3, s5,
      h6, h7, vz, v1', v2, v3, v6, v7, BitVec.getLsbD_and, BitVec.getLsbD_or,
      keyNot, activeBit, maskOf_getLsbD_zero, state]
    rfl
  have keyBit : (V keyM.id).getLsbD 0 = true := by
    rw [keyV, maskOf_getLsbD_zero]; exact congrArg (fun w : Word => w.getLsbD 0) flags
  have unescaped : (V notEsc.id).getLsbD 0 = true := by
    simp only [notEscV, keyNot, escV, maskOf_getLsbD_zero, shiftV, flags]
    rfl
  have depBit : (V atDepth.id).getLsbD 0 = true := by
    simp only [vdep, dep, vmd1, matchZero, v1', maskOf_getLsbD_zero]
    rfl
  have closeBit : (V close.id).getLsbD 0 = decide ((V b.id).toNat = 34) := by
    simp only [closeV, plainV, BitVec.getLsbD_and, quote, onStr, unescaped, Bool.true_and]
  rw [← byte] at checked
  rw [← vc 7 (by decide)] at cursor
  rw [← vc 8 (by decide)] at prefixOK
  refine keyCompare_bwp (by jsonIdx) (by jsonIdx) (by jsonIdx) (by jsonIdx)
    (by jsonIdx) (by jsonIdx) (by jsonIdx)
    (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) wires) (by jsonIdx))
    (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) wires) (by jsonIdx))
    (by jsonIdx) (by jsonIdx) (by jsonIdx) (by jsonIdx) (by jsonIdx) (by jsonIdx)
    onStr keyBit unescaped depBit has v1' vz slash closeBit segment header checked wanted
    cursor prefixOK decoded _ ?_
  intro ch kc nextOk full _ _ _ _ _ _ _ charBit result
  repeat keyBeforeNext
  iterate 8 keySkip
  refine boundedMux.step ?_
  intro arrMatch _ _ _ _
  refine (SemBWP.of_semWP (wp_muxW (by jsonIdx) (by jsonIdx)
    (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) wires) (by jsonIdx)))).step ?_
  intro matched _ _ _ ⟨_, _, _, matchedV⟩
  refine boundedMux.step ?_
  intro reset _ _ _ _
  keyMux objMatch objV
  keyMux nextMatch nextV
  refine (SemBWP.of_semWP (wp_addW
    (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) wires) (by jsonIdx)) (by jsonIdx))).step ?_
  intro pos1 _ _ _ ⟨_, _, _, posV⟩
  refine (SemBWP.of_semWP (wp_muxW (by jsonIdx) (by jsonIdx)
    (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) wires) (by jsonIdx)))).step ?_
  intro advance _ _ _ ⟨_, _, _, advanceV⟩
  keyMux newPos newPosV
  keyMux newOk newOkV
  repeat jsonBeforeSelf
  jsonLit selfW hself ridJsonExtract
  refine bwp_withGuard_bind (by jsonIdx) fun _ _ es' _ _ => ?_
  refine (adjacent_bwp (by rw [activeBit]; rfl)).weaken ?_
  intro _ _ _ _ ⟨child, run, cr, cs, _, cc, look⟩
  refine SemBWP.pure fun _ _ _ => ?_
  rw [look selfW.id (by jsonIdx), hself] at cr
  refine ⟨child, run, cr, cs, ?_⟩
  have off1 : (V m1.id).getLsbD 0 = false := by
    rw [h1, maskOf_getLsbD_zero, v1']; exact decide_eq_false (by rw [state]; decide)
  have off2 : (V m2.id).getLsbD 0 = false := by
    rw [h2, maskOf_getLsbD_zero, v2]; exact decide_eq_false (by rw [state]; decide)
  have off7 : (V m7.id).getLsbD 0 = false := by
    rw [h7, maskOf_getLsbD_zero, v7]; exact decide_eq_false (by rw [state]; decide)
  have noQuote : (V s17Quote.id).getLsbD 0 = false := by
    simp only [v17, ha17, ha1, ha7, BitVec.getLsbD_and, BitVec.getLsbD_or,
      off1, off7, Bool.and_false, Bool.or_false, Bool.false_and]
  have noElem : (V elem.id).getLsbD 0 = false := by
    simp only [velem, ha2, BitVec.getLsbD_and, off2,
      Bool.and_false, Bool.false_and]
  have keyEnd : (V keyClose.id).getLsbD 0 = decide ((V b.id).toNat = 34) := by
    rw [keyCloseV, BitVec.getLsbD_and, keyBit, Bool.and_true, closeBit]
  try dsimp only
  rw [← byte, cc]
  unfold KeyResult at result
  split
  · rename_i q
    rw [ite_eq_left q] at result
    refine ⟨?_, result.2⟩
    change es'.v nextMatch.id = _
    rw [look nextMatch.id (by jsonIdx), nextV, ite_eq_right (by rw [noElem]; decide), objV,
      ite_eq_left (by rw [keyEnd, decide_eq_true_eq]; exact q), matchedV, vmd1,
      matchZero, v1']
    by_cases same : seen = key
    · rw [ite_eq_left (result.1.mpr same), ite_eq_left same]; rfl
    · rw [ite_eq_right (mt result.1.mp same), ite_eq_right same]
  · rename_i nq
    rw [ite_eq_right nq] at result
    have nc : (V kc.id).getLsbD 0 = true := by rw [charBit, decide_eq_false nq]; rfl
    have ho : child.carry.getD 8 0#64 = V nextOk.id := by
      rw [cc]
      change es'.v newOk.id = _
      rw [look newOk.id (by jsonIdx), newOkV, ite_eq_right (by rw [noQuote]; decide)]
    refine ⟨?_, ?_, result.2⟩
    · change es'.v newPos.id = _
      rw [look newPos.id (by jsonIdx), newPosV, ite_eq_right (by rw [noQuote]; decide),
        advanceV, ite_eq_left nc, posV, v1']
      exact congrArg (· + 1#64) (vc 7 (by decide))
    · rw [cc] at ho
      rw [ho]
      exact result.1

#assert_std_axioms key_next
#print axioms key_next

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
