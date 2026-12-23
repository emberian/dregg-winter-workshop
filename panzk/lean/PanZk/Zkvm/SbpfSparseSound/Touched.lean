-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfSparseSound.Statement
import PanZk.Zkvm.SbpfChipletSound.Dict

/-!
# `PanZk.Zkvm.SbpfSparseSound.Touched`: `sbpf_touched` ties the touched words to one digest

`touched_rows`: an execution of the sparse book's `R_6` over `n` rows gives `n` touched words in increasing order, each
with a mapped address and the records of its values before and after the run (`RowOk`), whose chain is the digest returned.
-/

namespace PanZk.Zkvm.SbpfSparseSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SbpfSparse
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfZkExec
open PanZk.Zkvm.GigacircuitSparseRam (RunEnv Spec Any cellW spec_bind spec_mono spec_pure spec_const spec_xor spec_and
  spec_or spec_add spec_shl spec_ltu spec_isZero spec_neZero spec_bit0 spec_mux spec_addK spec_emit any_emitE any_emit
  spec_extToWords spec_callNext spec_hashAlloc spec_consAlloc evalSrc_spec maskBit)
open PanZk.Zkvm.SbpfWordSem (Dig Cell Bytes Cfg alignW alignW_toNat alignW_add and7_toNat ramOk inputBase stackBase heapBase
  frameSize inStack inRegion)
open PanZk.Zkvm.SbpfChipletSound

set_option autoImplicit false

/-- What one lane has checked and hashed, and where it goes: the next row, or the record of the digest. -/
def TouchedLane (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (H : Dig → Dig → Dig) (cfg : Cfg) (idx n prev : BitVec 64)
    (d : Dig) (recBase recEnd ret : BitVec 64) : Prop :=
  ∃ t : Touched, RowOk mem cfg recBase recEnd idx.toNat t ∧ (idx ≠ 0#64 → prev.toNat < t.addr.toNat) ∧
    Queried H sponge (d, (t.addr, t.before, t.after, idx)) ∧
    if (idx + 1#64).toNat < n.toNat then
      RunsTo b mem sponge K (BitVec.ofNat 64 rDict) (idx + 1#64) n
        ([t.addr] ++ words (H d (t.addr, t.before, t.after, idx)) ++ [recBase, recEnd]) ret
    else rec4 mem ret = H d (t.addr, t.before, t.after, idx)

section
variable {E : RunEnv}

private theorem spec_isK (hi : Nat) (k : BitVec 64) :
    Spec E (do let c ← SP.const k; let x ← SP.xor hi c; SP.isZero x) fun n => E.w n = maskOf (decide (E.w hi = k)) :=
  spec_bind (spec_const _) fun c => spec_bind (spec_xor _ _) fun x => spec_mono (spec_isZero _) fun n h1 h2 h3 => by
    rw [h1, h2, h3]; simp only [BitVec.xor_eq_zero_iff]

private theorem spec_not (a : Nat) : Spec E (SP.not a) fun n => E.w n = ~~~E.w a := spec_emit _

private theorem spec_shr (a : Nat) (s : UInt8) :
    Spec E (SP.shr a s) fun n => E.w n = (PanZk.Zkvm.WordCompile.ShiftOp.srl s).eval (E.w a) := spec_emit _

end

private theorem cell0 (mem : Heap) (p : BitVec 64) : cellW mem p 0 = (mem p).1 := by simp [cellW]
private theorem cell1 (mem : Heap) (p : BitVec 64) : cellW mem p 1 = (mem p).2 := by simp [cellW]
private theorem cell2 (mem : Heap) (p : BitVec 64) : cellW mem p 2 = (mem (p + 1#64)).1 := rfl
private theorem cell3 (mem : Heap) (p : BitVec 64) : cellW mem p 3 = (mem (p + 1#64)).2 := rfl

private theorem mask_zero {b : Bool} : maskOf b = 0#64 ↔ b = false := by cases b <;> decide

theorem touched_wp {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {H : Dig → Dig → Dig} (hH : IsHash H sponge)
    {cfg : Cfg} (hf : Fits cfg) (hg4 : cfg.gaps = true → cfg.stackLen.toNat % 4096 = 0)
    (l1 : (mem (sbpfCfgCell + 1#64)).1.getLsbD 0 = cfg.gaps) (l2 : (mem (sbpfCfgCell + 1#64)).2 = cfg.stackLen)
    (l3 : mem (sbpfCfgCell + 2#64) = (cfg.heapLen, cfg.inputLen))
    {idx n prev recBase recEnd ret : BitVec 64} {d : Dig} (hb : IsRegion b touchedSrc)
    (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 rDict) idx n ([prev] ++ words d ++ [recBase, recEnd]) ret) :
    TouchedLane b mem sponge K H cfg idx n prev d recBase recEnd ret := by
  have hid : touchedSrc.regionId = rDict := by
    unfold touchedSrc; rw [PanZk.Zkvm.TransparentRun.regionC_regionId]
  rw [← hid] at h
  obtain ⟨hlen, fi, rs, _, e1, e3, hq⟩ := h.inv hb
  have hq := fun q h => (hq q h).1
  rw [← e1]
  unfold touchedSrc at e3 hq ⊢
  refine evalSrc_spec (Q := TouchedLane b mem sponge K H cfg idx n prev d recBase recEnd) (by decide +kernel)
    (by simp [words]) e3 hq ?_
  clear e1 e3 hq hlen h hid
  intro w hin
  have h0 : w 0 = idx := hin 0 (by decide)
  have h1 : w 1 = n := hin 1 (by decide)
  have c0 : w (2 + 0) = prev := hin 2 (by decide)
  have c1 : w (2 + (1 + 0)) = d.1 := hin 3 (by decide)
  have c2 : w (2 + (1 + 1)) = d.2.1 := hin 4 (by decide)
  have c3 : w (2 + (1 + 2)) = d.2.2.1 := hin 5 (by decide)
  have c4 : w (2 + (1 + 3)) = d.2.2.2 := hin 6 (by decide)
  have c19 : w (2 + 5) = recBase := hin 7 (by decide)
  have c21 : w (2 + 6) = recEnd := hin 8 (by decide)
  clear hin
  simp only [SP.arg0, SP.arg1, SP.carryIn, List.mapM_pure, pure_bind,
    show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ]
  -- the record, and the last record of its address
  refine spec_bind (spec_const _) fun one => spec_bind (spec_const _) fun z => spec_bind (spec_shl _ _) fun s1 =>
    spec_bind (spec_add _ _) fun c => spec_bind (spec_readCellsSP _ _ _) fun sw => spec_bind (spec_const _) fun km =>
    spec_bind (spec_and _ _) fun addr => spec_bind (spec_shl _ _) fun s2 => spec_bind (spec_add _ _) fun lastAt =>
    spec_bind (spec_readCellsSP _ _ _) fun lw => ?_
  -- the region the address is in
  refine spec_bind (spec_const _) fun kl => spec_bind (spec_readCellsSP _ _ _) fun lay => spec_bind (spec_bit0 _) fun gapped =>
    spec_bind (spec_shr _ _) fun hi => spec_bind (spec_const _) fun k2 => spec_bind (spec_and _ _) fun lo =>
    spec_bind (spec_isK _ _) fun inS => spec_bind (spec_isK _ _) fun inH => spec_bind (spec_isK _ _) fun inI =>
    spec_bind (spec_and _ _) fun gap => spec_bind (spec_mux _ _ _) fun m1 => spec_bind (spec_mux _ _ _) fun len0 =>
    spec_bind (spec_shl _ _) fun s3 => spec_bind (spec_mux _ _ _) fun len => spec_bind (spec_bit0 _) fun tag =>
    spec_bind (spec_addK _ _) fun lo7 => spec_bind (spec_ltu _ _) fun whole => ?_
  -- the disjuncts of `unmapped`
  refine spec_bind (spec_or _ _) fun o1 => spec_bind (spec_or _ _) fun o2 => spec_bind (spec_isZero _) fun u1 =>
    spec_bind (spec_xor _ _) fun x1 => spec_bind (spec_isZero _) fun u2 => spec_bind (spec_ltu _ _) fun lt1 =>
    spec_bind (spec_isZero _) fun u3 => spec_bind (spec_const _) fun k4 => spec_bind (spec_and _ _) fun a4 =>
    spec_bind (spec_neZero _) fun n4 => spec_bind (spec_and _ _) fun u4 => spec_bind (spec_not _) fun ni =>
    spec_bind (spec_and _ _) fun u5 => spec_bind (spec_const _) fun k6 => spec_bind (spec_and _ _) fun a6 =>
    spec_bind (spec_neZero _) fun u6 => spec_bind (spec_orAllSP _) fun unmapped => ?_
  -- the trap
  refine spec_bind (spec_neZero _) fun nz => spec_bind (spec_ltu _ _) fun lp => spec_bind (spec_isZero _) fun zp =>
    spec_bind (spec_and _ _) fun t2 => spec_bind (spec_ltu _ _) fun t3 => spec_bind (spec_ltu _ _) fun l4 =>
    spec_bind (spec_isZero _) fun t4 => spec_bind (spec_neqWordsSP _ _) fun t5 => spec_bind (spec_orAllSP _) fun t =>
    spec_bind (GigacircuitSparseRam.spec_trapIf _) fun _ => ?_
  -- the digest, and the next lane
  refine spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun nD => spec_bind (spec_addK _ _) fun i1 =>
    spec_bind (spec_ltu _ _) fun more => spec_bind (spec_const _) fun self =>
    spec_bind (spec_callNext _ _ _ _ _) fun r => spec_bind (spec_isZero _) fun fin => spec_bind (spec_hashAlloc _ _ _ _ _) fun top =>
    spec_mono (spec_mux _ _ _) fun ret => ?_
  intro eret etop efin er eself emore ei1 eD
    htrap et et5 et4 el4 et3 et2 ezp elp enz eunm eu6 ea6 ek6 eu5 eni eu4 en4 ea4 ek4 eu3 elt1 eu2 ex1 eu1 eo2 eo1
    ewhole elo7 etag elen es3 elen0 em1 egap einI einH einS elo ek2 ehi egapped elay ekl elw elast es2 eaddr ekm esw ec es1 ez eone
  obtain ⟨x0, x1', x2, x3, rfl, eD⟩ := eD
  dsimp only [List.getD_cons_zero, List.getD_cons_succ, RunEnv.w, RunEnv.heap] at *
  have on1 : (w one).getLsbD 0 = true := by rw [eone]; rfl
  -- the words read
  have hc : w c = recBase + BitVec.ofNat 64 (2 * idx.toNat) := by
    rw [ec, es1, c19, h0]
    rfl
  have sw0 := esw.2 0 z (by decide); have sw1 := esw.2 1 z (by decide); have sw2 := esw.2 2 z (by decide)
  rw [ite_eq_left on1] at sw0 sw1 sw2
  rw [cell0] at sw0; rw [cell1] at sw1; rw [cell2] at sw2
  have lw0 := elw.2 0 z (by decide); have lw1 := elw.2 1 z (by decide); have lw3 := elw.2 3 z (by decide)
  rw [ite_eq_left on1] at lw0 lw1 lw3
  rw [cell0] at lw0; rw [cell1] at lw1; rw [cell3] at lw3
  have la0 := elay.2 0 z (by decide); have la1 := elay.2 1 z (by decide); have la2 := elay.2 2 z (by decide)
  have la3 := elay.2 3 z (by decide)
  rw [ite_eq_left on1, ekl] at la0 la1 la2 la3
  rw [cell0] at la0; rw [cell1, l2] at la1
  rw [cell2, BitVec.add_assoc, show (1#64 + 1#64 : BitVec 64) = 2#64 from rfl, l3] at la2
  rw [cell3, BitVec.add_assoc, show (1#64 + 1#64 : BitVec 64) = 2#64 from rfl, l3] at la3
  -- the disjuncts are off
  have hoff := orAll_off et htrap
  have hu := orAll_off eunm (hoff unmapped (by simp))
  have T1 := hu u1 (by simp); have T2 := hu u2 (by simp); have T3 := hu u3 (by simp); have T4 := hu u4 (by simp)
  have T5 := hu u5 (by simp); have T6 := hu u6 (by simp)
  have S2 := hoff t2 (by simp); have S3 := hoff t3 (by simp); have S4 := hoff t4 (by simp); have S5 := hoff t5 (by simp)
  clear hoff hu eunm et htrap
  generalize hkey : (mem (w c)).1 = key at sw0
  generalize hpre : (mem (w c)).2 = pre at sw1
  generalize hlink : (mem (w c + 1#64)).1 = link at sw2
  have va : w addr = alignW key := by rw [eaddr, sw0, ekm]; rfl
  have vhi : w hi = alignW key >>> 32 := by rw [ehi, va]; rfl
  have vlo : w lo = alignW key &&& 0xFFFFFFF8#64 := by rw [elo, va, ek2]
  simp only [vhi] at einS einH einI
  have vgapped : w gapped = maskOf cfg.gaps := by rw [egapped, la0, l1]
  have vtag : w tag = maskOf (key.getLsbD 0) := by rw [etag, sw0]
  rw [einS, vgapped, SysM.andM] at egap
  -- the word is mapped
  have hkok : KeyOk cfg key := by
    refine key_mapped hf hg4 _ _ _ _ (w len) rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [elen, elen0, em1, egap, einS, einH, es3, la1, la2, la3, maskBit]
      rfl
    · simp only [eu1, eo2, eo1, einS, einH, einI, SysM.orM, maskBit, decide_eq_false_iff_not, mask_zero, Bool.not_eq_false] at T1
      exact T1
    · simp only [eu2, ex1, vtag, ewhole, elo7, vlo, maskBit, decide_eq_false_iff_not, BitVec.xor_eq_zero_iff] at T2
      exact fun h => T2 (congrArg maskOf h)
    · simp only [eu3, elt1, vlo, maskBit, decide_eq_false_iff_not, mask_zero] at T3
      simpa using T3
    · intro hg
      simp only [eu4, egap, en4, ea4, ek4, vlo, SysM.andM, maskBit, hg, Bool.true_and, decide_eq_false_iff_not, ne_eq,
        Decidable.not_not] at T4
      exact T4
    · intro ht
      simp only [eu5, vtag, eni, einI, SysM.notM, SysM.andM, maskBit, ht, Bool.true_and] at T5
      simpa using T5
    · simp only [eu6, ea6, ek6, sw0, maskBit, decide_eq_false_iff_not, ne_eq, Decidable.not_not] at T6
      exact T6
  -- the last record
  have vlast : w lastAt = recBase + link <<< 1 := by rw [elast, es2, sw2, c19]; rfl
  simp only [et3, vlast, c19, maskBit, decide_eq_false_iff_not] at S3
  simp only [et4, el4, vlast, c21, maskBit, decide_eq_false_iff_not, mask_zero, Decidable.not_not] at S4
  simp only [et5, maskBit, List.zip_cons_cons, List.zip_nil_right, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
    bne_eq_false_iff_eq, lw0, lw3, sw0, ez] at S5
  rw [vlast] at S5
  have hj : recBase + BitVec.ofNat 64 (2 * ((link <<< 1).toNat / 2)) = recBase + link <<< 1 ∧
      recBase.toNat + 2 * ((link <<< 1).toNat / 2) = (recBase + link <<< 1).toNat := by
    have h2 : (link <<< 1).toNat % 2 = 0 := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have e : 2 * ((link <<< 1).toNat / 2) = (link <<< 1).toNat := by omega
    rw [e]
    refine ⟨by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], ?_⟩
    have := (link <<< 1).isLt; have := recBase.isLt
    rw [BitVec.toNat_add] at S3 ⊢
    omega
  refine ⟨⟨alignW key, pre, (mem (recBase + link <<< 1)).2⟩, ⟨key, rfl, hkok, ?_, _, by rw [hj.2]; exact S4, ?_, ?_⟩, ?_, ?_⟩
  · rw [← hc]; exact Prod.ext hkey hpre
  · rw [hj.1]; exact Prod.ext S5.1 rfl
  · rw [hj.1]; exact S5.2
  · intro hne
    simp only [et2, enz, ezp, elp, h0, c0, va, SysM.andM, maskBit, ne_eq, hne, not_false_eq_true, decide_true, Bool.true_and,
      decide_eq_false_iff_not, mask_zero, Decidable.not_not] at S2
    exact S2
  -- the digest
  obtain ⟨eD, qD⟩ := eD on1
  have b1 : dig4 w addr (sw.getD 1 z) (lw.getD 1 z) 0 = (alignW key, pre, (mem (recBase + link <<< 1)).2, idx) := by
    unfold dig4; rw [va, sw1, lw1, vlast, h0]
  have b3 : dig4 w (2 + (1 + 0)) (2 + (1 + 1)) (2 + (1 + 2)) (2 + (1 + 3)) = d := by unfold dig4; rw [c1, c2, c3, c4]
  rw [b1, b3] at eD qD
  refine ⟨qD, ?_⟩
  dsimp only
  simp only [ei1, h0, h1] at emore
  by_cases hm : (idx + 1#64).toNat < n.toNat
  · rw [ite_eq_left hm]
    rw [decide_eq_true hm] at emore
    have hb1 : (w more).getLsbD 0 = true := by rw [emore]; rfl
    rw [eret, ite_eq_left hb1]
    obtain ⟨f, fo, hcall⟩ := er hb1
    have hcall := RunsTo.of_call hcall
    rw [eself, ei1, h0, h1] at hcall
    rw [← eD, ← va, ← c19, ← c21]
    exact hcall
  · rw [ite_eq_right hm]
    rw [decide_eq_false hm] at emore
    have hb1 : (w more).getLsbD 0 = false := by rw [emore]; rfl
    have hf1 : (w fin).getLsbD 0 = true := by simp only [efin, emore]; rfl
    obtain ⟨g1, g2⟩ := etop hf1
    rw [eret, hb1, ite_eq_right (by decide), ← eD]
    unfold rec4 dig4
    rw [g1, g2]; rfl

/-- The execution from row `idx` on. -/
theorem touched_from {b : SemBook} {mem : Heap} {sponge : SpongeRel} {H : Dig → Dig → Dig} (hH : IsHash H sponge)
    {cfg : Cfg} (hf : Fits cfg) (hg4 : cfg.gaps = true → cfg.stackLen.toNat % 4096 = 0)
    (l1 : (mem (sbpfCfgCell + 1#64)).1.getLsbD 0 = cfg.gaps) (l2 : (mem (sbpfCfgCell + 1#64)).2 = cfg.stackLen)
    (l3 : mem (sbpfCfgCell + 2#64) = (cfg.heapLen, cfg.inputLen)) (hb : IsRegion b touchedSrc) {n recBase recEnd : BitVec 64} :
    ∀ {K : Nat} {idx prev ret : BitVec 64} {d : Dig}, idx.toNat < n.toNat →
      RunsTo b mem sponge K (BitVec.ofNat 64 rDict) idx n ([prev] ++ words d ++ [recBase, recEnd]) ret →
      ∃ rows : List Touched, rows.length = n.toNat - idx.toNat ∧ rec4 mem ret = rowChain H idx.toNat d rows ∧
        (∀ x ∈ rowBlocks H idx.toNat d rows, Queried H sponge x) ∧ rows.Pairwise (fun s t => s.addr.toNat < t.addr.toNat) ∧
        (idx ≠ 0#64 → ∀ t ∈ rows, prev.toNat < t.addr.toNat) ∧
        ∀ k t, rows[k]? = some t → RowOk mem cfg recBase recEnd (idx.toNat + k) t
  | 0, _, _, _, _, _, h => by obtain ⟨_, _, _, h, _⟩ := h; exact absurd h (Nat.not_lt_zero _)
  | K + 1, idx, prev, ret, d, hi, h => by
    obtain ⟨t, hrow, hprev, q1, hnext⟩ := touched_wp hH hf hg4 l1 l2 l3 hb h
    have hn := n.isLt
    have hidx : BitVec.ofNat 64 idx.toNat = idx := by simp
    have e1 : (idx + 1#64).toNat = idx.toNat + 1 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rw [e1] at hnext
    by_cases hm : idx.toNat + 1 < n.toNat
    · rw [ite_eq_left hm] at hnext
      obtain ⟨rows, g1, g2, g4, g6, g7, g8⟩ := touched_from hH hf hg4 l1 l2 l3 hb (by rw [e1]; exact hm) hnext
      rw [e1] at g1 g2 g4 g8
      have g7 := g7 fun h => by rw [h] at e1; simp at e1
      refine ⟨t :: rows, by rw [List.length_cons, g1]; omega, ?_, ?_, List.pairwise_cons.2 ⟨g7, g6⟩, ?_, ?_⟩
      · simp only [rowChain, rowBlock, hidx]; exact g2
      · simp only [rowBlocks, rowBlock, hidx, List.mem_cons, forall_eq_or_imp]; exact ⟨q1, g4⟩
      · intro h0 s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact hprev h0
        · exact Nat.lt_trans (hprev h0) (g7 s hs)
      · intro k s hk
        cases k with
        | zero => rw [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; exact hrow
        | succ k =>
          rw [List.getElem?_cons_succ] at hk
          rw [show idx.toNat + (k + 1) = idx.toNat + 1 + k by omega]
          exact g8 k s hk
    · rw [ite_eq_right hm] at hnext
      refine ⟨[t], by simp only [List.length_singleton]; omega, ?_, ?_, List.pairwise_singleton _ _, ?_, ?_⟩
      · simp only [rowChain, rowBlock, hidx]; exact hnext
      · simp only [rowBlocks, rowBlock, hidx, List.mem_singleton, forall_eq]; exact q1
      · intro h0 s hs; rw [List.mem_singleton.1 hs]; exact hprev h0
      · intro k s hk
        cases k with
        | zero => rw [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; exact hrow
        | succ k => simp at hk

/-- **The touched words.** -/
theorem touched_rows {b : SemBook} {mem : Heap} {sponge : SpongeRel} {H : Dig → Dig → Dig} (hH : IsHash H sponge)
    {cfg : Cfg} (hf : Fits cfg) (hg4 : cfg.gaps = true → cfg.stackLen.toNat % 4096 = 0)
    (l1 : (mem (sbpfCfgCell + 1#64)).1.getLsbD 0 = cfg.gaps) (l2 : (mem (sbpfCfgCell + 1#64)).2 = cfg.stackLen)
    (l3 : mem (sbpfCfgCell + 2#64) = (cfg.heapLen, cfg.inputLen)) (hb : IsRegion b touchedSrc) {n recBase recEnd : BitVec 64}
    {K : Nat} {prev ret : BitVec 64} (hn : 0 < n.toNat)
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rDict) 0#64 n ([prev] ++ words zeroD ++ [recBase, recEnd]) ret) :
    ∃ rows : List Touched, rows.length = n.toNat ∧ rec4 mem ret = rowChain H 0 zeroD rows ∧
      (∀ x ∈ rowBlocks H 0 zeroD rows, Queried H sponge x) ∧ rows.Pairwise (fun s t => s.addr.toNat < t.addr.toNat) ∧
      ∀ k t, rows[k]? = some t → RowOk mem cfg recBase recEnd k t := by
  obtain ⟨rows, g1, g2, g4, g6, _, g8⟩ := touched_from hH hf hg4 l1 l2 l3 hb (idx := 0#64) hn h
  refine ⟨rows, g1, g2, g4, g6, fun k t hk => ?_⟩
  have := g8 k t hk
  rwa [show (0#64 : BitVec 64).toNat + k = k from Nat.zero_add k] at this

end PanZk.Zkvm.SbpfSparseSound

#assert_std_axioms PanZk.Zkvm.SbpfSparseSound.touched_rows
