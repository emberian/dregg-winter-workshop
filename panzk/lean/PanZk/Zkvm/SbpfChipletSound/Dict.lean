-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.SpCommon

/-!
# `PanZk.Zkvm.SbpfChipletSound.Dict`: `R_6` ties the touched words to the two memory digests

A row of `sbpf_ram_dict` reads the record of one touched word: its value before the run, and the last
record of the same address, whose value is the one after it. `key_mapped`: the word is mapped, whole or cut
by the end of the input. `dict_rows`: an execution over `n` rows gives `n` touched words in increasing
order whose chains are the returned digests. `dict_ram`: their records are the table a run starts from.
`dict_final`: the memory a run ends with has the values after it, and is unchanged elsewhere.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfZkExec
open PanZk.Zkvm.GigacircuitSparseRam (RunEnv Spec Any cellW spec_bind spec_mono spec_pure spec_const spec_xor spec_and
  spec_or spec_add spec_shl spec_ltu spec_isZero spec_neZero spec_bit0 spec_mux spec_addK spec_emit any_emitE any_emit
  spec_extToWords spec_callNext spec_hashAlloc spec_consAlloc evalSrc_spec maskBit)
open PanZk.Zkvm.SbpfWordSem (Dig Cell Bytes Cfg alignW alignW_toNat alignW_add and7_toNat ramOk inputBase stackBase heapBase
  frameSize inStack inRegion)

set_option autoImplicit false

/-! ## The word is mapped -/

private theorem bit_nat (x : BitVec 64) (i : Nat) : x.getLsbD i = decide (x.toNat / 2 ^ i % 2 = 1) := by
  rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]

/-- The low half of an aligned address. -/
private theorem low_nat (key : BitVec 64) : (alignW key &&& 0xFFFFFFF8#64).toNat = (alignW key).toNat % 2 ^ 32 := by
  have e : alignW key &&& 0xFFFFFFF8#64 = alignW key &&& 0xFFFFFFFF#64 := by
    unfold SbpfWordSem.alignW
    rw [BitVec.and_assoc, BitVec.and_assoc]
    congr 1
  rw [e, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 32

/-- **What a row checks of an address.** `key` is a record's address, `a` its word, `len` the length of
the region the high half of `a` names, doubled where every frame of the stack is followed by an unmapped one. -/
theorem key_mapped {cfg : Cfg} {key : BitVec 64} (hf : Fits cfg) (hg4 : cfg.gaps = true → cfg.stackLen.toNat % 4096 = 0)
    (inS inH inI gap : Bool) (len : BitVec 64) (hS : inS = decide (alignW key >>> 32 = 2#64))
    (hH : inH = decide (alignW key >>> 32 = 3#64)) (hI : inI = decide (alignW key >>> 32 = 4#64))
    (hgap : gap = (inS && cfg.gaps))
    (hlen : len = if gap then cfg.stackLen <<< 1 else if inS then cfg.stackLen else if inH then cfg.heapLen else cfg.inputLen)
    (h1 : (inS || inH || inI) = true)
    (h2 : decide (((alignW key &&& 0xFFFFFFF8#64) + 7#64).toNat < len.toNat) ≠ key.getLsbD 0)
    (h3 : (alignW key &&& 0xFFFFFFF8#64).toNat < len.toNat) (h4 : gap = true → (alignW key &&& 0xFFFFFFF8#64) &&& 4096#64 = 0#64)
    (h5 : key.getLsbD 0 = true → inI = true) (h6 : key &&& 6#64 = 0#64) : KeyOk cfg key := by
  have hlow := low_nat key
  generalize hlo : alignW key &&& 0xFFFFFFF8#64 = lo at *
  have hA := alignW_toNat key
  have hkey := congrArg BitVec.toNat (alignW_add key)
  rw [BitVec.toNat_add, and7_toNat] at hkey
  have h7 := and7_toNat key
  have hlt := (alignW key).isLt
  have hkl := key.isLt
  have b1 : key.getLsbD 1 = false := by
    have := congrArg (fun v : BitVec 64 => v.getLsbD 1) h6
    simpa [BitVec.getLsbD_and] using this
  have b2 : key.getLsbD 2 = false := by
    have := congrArg (fun v : BitVec 64 => v.getLsbD 2) h6
    simpa [BitVec.getLsbD_and] using this
  rw [bit_nat, decide_eq_false_iff_not] at b1 b2
  have hhi : ∀ k : Nat, k < 2 ^ 32 → (alignW key >>> 32 = BitVec.ofNat 64 k ↔ (alignW key).toNat / 2 ^ 32 = k) := fun k hk => by
    rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide))]
  have e2 := hhi 2 (by decide); have e3 := hhi 3 (by decide); have e4 := hhi 4 (by decide)
  change (alignW key >>> 32 = 2#64 ↔ _) at e2
  change (alignW key >>> 32 = 3#64 ↔ _) at e3
  change (alignW key >>> 32 = 4#64 ↔ _) at e4
  have ib : inputBase.toNat = 0x400000000 := rfl
  have sb : stackBase.toNat = 0x200000000 := rfl
  have hb : heapBase.toNat = 0x300000000 := rfl
  have l7 : (lo + 7#64).toNat = lo.toNat + 7 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  rw [l7] at h2
  have hs := hf.stack; have hg := hf.gapped; have hh := hf.heap; have hi := hf.input
  unfold KeyOk
  cases ht : key.getLsbD 0 with
  | true =>
    rw [ht] at h2 h5
    have h5 := h5 rfl
    subst hI
    have h5 := e4.1 (of_decide_eq_true h5)
    have n2 : ¬ alignW key >>> 32 = 2#64 := fun h => by rw [e2] at h; omega
    have n3 : ¬ alignW key >>> 32 = 3#64 := fun h => by rw [e3] at h; omega
    subst hgap hS hH
    simp only [n2, n3, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hlen
    subst hlen
    have h2 : ¬ lo.toNat + 7 < cfg.inputLen.toNat := fun h => h2 (decide_eq_true h)
    rw [bit_nat, decide_eq_true_eq] at ht
    rw [ite_eq_left rfl]
    refine ⟨by omega, ?_, by omega, by omega⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  | false =>
    rw [ht] at h2
    have h2 : lo.toNat + 7 < len.toNat := by simpa using h2
    rw [bit_nat, decide_eq_false_iff_not] at ht
    rw [ite_eq_right (by decide)]
    have hk : key = alignW key := BitVec.eq_of_toNat_eq (by omega)
    refine ⟨hk, ?_⟩
    have hkn : key.toNat = (alignW key).toNat := congrArg BitVec.toNat hk
    unfold SbpfWordSem.ramOk
    simp only [Bool.or_eq_true]
    subst hS hH hI
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with (h | h) | h
    · refine .inl (.inl ?_)
      have hv := e2.1 h
      simp only [h, decide_true, Bool.true_and] at hgap
      subst hgap
      have hsub : (key - stackBase).toNat = key.toNat - 0x200000000 := by rw [BitVec.toNat_sub, sb]; omega
      unfold SbpfWordSem.inStack
      cases hgp : cfg.gaps with
      | true =>
        rw [hgp] at hlen h4
        simp only [↓reduceIte] at hlen
        have hS4 := hg4 hgp
        have hS2 := hg hgp
        have hln : len.toNat = 2 * cfg.stackLen.toNat := by
          rw [hlen, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
        have b12 : lo.getLsbD 12 = false := by
          have := congrArg (fun v : BitVec 64 => v.getLsbD 12) (h4 rfl)
          simpa [BitVec.getLsbD_and] using this
        rw [bit_nat, decide_eq_false_iff_not] at b12
        simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, hsub, sb, SbpfWordSem.frameSize]
        refine ⟨by omega, ⟨by omega, by omega⟩, by omega⟩
      | false =>
        rw [hgp] at hlen
        simp only [h, decide_true, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
        subst hlen
        simp only [SbpfWordSem.inRegion, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, hsub, sb]
        omega
    · have hv := e3.1 h
      have n2 : ¬ alignW key >>> 32 = 2#64 := fun h => by rw [e2] at h; omega
      simp only [n2, decide_false, Bool.false_and] at hgap
      subst hgap
      simp only [h, show ¬ (3#64 : BitVec 64) = 2#64 by decide, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hlen
      subst hlen
      refine .inr ?_
      have hsub : (key - heapBase).toNat = key.toNat - 0x300000000 := by rw [BitVec.toNat_sub, hb]; omega
      simp only [SbpfWordSem.inRegion, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, hsub, hb]
      omega
    · have hv := e4.1 h
      have n2 : ¬ alignW key >>> 32 = 2#64 := fun h => by rw [e2] at h; omega
      have n3 : ¬ alignW key >>> 32 = 3#64 := fun h => by rw [e3] at h; omega
      simp only [n2, decide_false, Bool.false_and] at hgap
      subst hgap
      simp only [n2, n3, decide_false, Bool.false_eq_true, ↓reduceIte] at hlen
      subst hlen
      refine .inl (.inr ?_)
      have hsub : (key - inputBase).toNat = key.toNat - 0x400000000 := by rw [BitVec.toNat_sub, ib]; omega
      simp only [SbpfWordSem.inRegion, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, hsub, ib]
      omega

/-- The mapped bytes of a touched word, counted from its address alone. -/
theorem keyLen_eq {cfg : Cfg} {key : BitVec 64} (hf : Fits cfg) (h : KeyOk cfg key) :
    keyLen cfg key = wordLen cfg.inputLen (alignW key) := by
  unfold KeyOk at h
  unfold keyLen wordLen
  have ib : inputBase.toNat = 0x400000000 := rfl
  cases ht : key.getLsbD 0 with
  | true =>
    rw [ht, ite_eq_left rfl] at h
    rw [ite_eq_left rfl, ite_eq_left ⟨h.1, h.2.2.2⟩]
  | false =>
    rw [ht, ite_eq_right (by decide)] at h
    rw [ite_eq_right (by decide), ite_eq_right]
    rintro ⟨h1, h2⟩
    obtain ⟨hk, hr⟩ := h
    rw [← hk] at h1 h2
    have hs := hf.stack; have hg := hf.gapped; have hh := hf.heap
    have sb : stackBase.toNat = 0x200000000 := rfl
    have hb : heapBase.toNat = 0x300000000 := rfl
    have := key.isLt
    simp only [SbpfWordSem.ramOk, SbpfWordSem.inStack, SbpfWordSem.inRegion, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, BitVec.le_def, BitVec.toNat_sub, SbpfWordSem.frameSize] at hr
    rcases hr with (hr | hr) | hr
    · split at hr
      · rename_i hgap
        have := hg hgap
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        obtain ⟨q1, ⟨q2, q3⟩, q4⟩ := hr
        replace q3 := of_decide_eq_true q3; replace q4 := of_decide_eq_true q4
        omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        omega
    · omega
    · omega

theorem holds8_iff {cfg : Cfg} {key v : BitVec 64} {m : Bytes} (hf : Fits cfg) (h : KeyOk cfg key) :
    Holds8 cfg m key v ↔ HasWord cfg.inputLen m (alignW key) v := by
  unfold Holds8 HasWord
  rw [keyLen_eq hf h]
  exact ⟨fun g k hk => (g k hk).symm, fun g k hk => (g k hk).symm⟩

/-! ## One row -/

/-- The words a row carries: the address before it, the two digests, the ten words of the two products, and
the three constants of the run. -/
def dictCarry (prev : BitVec 64) (d e : Dig) (p : List (BitVec 64)) (recBase pChal recEnd : BitVec 64) : List (BitVec 64) :=
  [prev] ++ words d ++ words e ++ p ++ [recBase, pChal, recEnd]

/-- What a row has checked of record `i` of the table, of the touched word `t`. -/
def RowOk (mem : Heap) (cfg : Cfg) (recBase recEnd : BitVec 64) (i : Nat) (t : Touched) : Prop :=
  ∃ key, alignW key = t.addr ∧ KeyOk cfg key ∧ mem (recBase + BitVec.ofNat 64 (2 * i)) = (key, t.before) ∧
    ∃ j : Nat, recBase.toNat + 2 * j < recEnd.toNat ∧ mem (recBase + BitVec.ofNat 64 (2 * j)) = (key, t.after) ∧
      (mem (recBase + BitVec.ofNat 64 (2 * j) + 1#64)).2 = 0#64

/-- What one lane has checked and hashed, and where it goes: the next row, or the record of the digests. -/
def DictLane (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (H : Dig → Dig → Dig) (cfg : Cfg) (idx n prev : BitVec 64)
    (d e : Dig) (recBase pChal recEnd top : BitVec 64) : Prop :=
  ∃ t : Touched, RowOk mem cfg recBase recEnd idx.toNat t ∧ (idx ≠ 0#64 → prev.toNat < t.addr.toNat) ∧
    Queried H sponge (d, (t.addr, t.before, idx, 1#64)) ∧ Queried H sponge (e, (t.addr, t.after, idx, 2#64)) ∧
    if (idx + 1#64).toNat < n.toNat then ∃ p : List (BitVec 64), p.length = 10 ∧
      RunsTo b mem sponge K (BitVec.ofNat 64 rDict) (idx + 1#64) n
        (dictCarry t.addr (H d (t.addr, t.before, idx, 1#64)) (H e (t.addr, t.after, idx, 2#64)) p recBase pChal recEnd) top
    else rec4 mem (mem (mem top).1).1 = H d (t.addr, t.before, idx, 1#64) ∧
      rec4 mem (mem (mem top).1).2 = H e (t.addr, t.after, idx, 2#64)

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

theorem dict_wp {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {H : Dig → Dig → Dig} (hH : IsHash H sponge)
    {cfg : Cfg} (hf : Fits cfg) (hg4 : cfg.gaps = true → cfg.stackLen.toNat % 4096 = 0)
    (l1 : (mem (sbpfCfgCell + 1#64)).1.getLsbD 0 = cfg.gaps) (l2 : (mem (sbpfCfgCell + 1#64)).2 = cfg.stackLen)
    (l3 : mem (sbpfCfgCell + 2#64) = (cfg.heapLen, cfg.inputLen))
    {idx n prev recBase pChal recEnd ret : BitVec 64} {d e : Dig} {p : List (BitVec 64)} (hp : p.length = 10)
    (hb : IsRegion b dictSrc)
    (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 rDict) idx n (dictCarry prev d e p recBase pChal recEnd) ret) :
    DictLane b mem sponge K H cfg idx n prev d e recBase pChal recEnd ret := by
  have hid : dictSrc.regionId = rDict := by
    unfold dictSrc; rw [PanZk.Zkvm.TransparentRun.regionC_regionId]
  rw [← hid] at h
  obtain ⟨hlen, fi, rs, _, e1, e3, hq⟩ := h.inv hb
  have hq := fun q h => (hq q h).1
  rw [← e1]
  unfold dictSrc at e3 hq ⊢
  refine evalSrc_spec (Q := DictLane b mem sponge K H cfg idx n prev d e recBase pChal recEnd) (by decide +kernel)
    (by simp [dictCarry, words, hp]) e3 hq ?_
  clear e1 e3 hq hlen h hid
  intro w hin
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, rfl⟩ : ∃ p0 p1 p2 p3 p4 p5 p6 p7 p8 p9, p = [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9] := by
    match p, hp with
    | [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9], _ => exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  have h0 : w 0 = idx := hin 0 (by decide)
  have h1 : w 1 = n := hin 1 (by decide)
  have c0 : w (2 + 0) = prev := hin 2 (by decide)
  have c1 : w (2 + (1 + 0)) = d.1 := hin 3 (by decide)
  have c2 : w (2 + (1 + 1)) = d.2.1 := hin 4 (by decide)
  have c3 : w (2 + (1 + 2)) = d.2.2.1 := hin 5 (by decide)
  have c4 : w (2 + (1 + 3)) = d.2.2.2 := hin 6 (by decide)
  have c5 : w (2 + (5 + 0)) = e.1 := hin 7 (by decide)
  have c6 : w (2 + (5 + 1)) = e.2.1 := hin 8 (by decide)
  have c7 : w (2 + (5 + 2)) = e.2.2.1 := hin 9 (by decide)
  have c8 : w (2 + (5 + 3)) = e.2.2.2 := hin 10 (by decide)
  have c19 : w (2 + 19) = recBase := hin 21 (by decide)
  have c20 : w (2 + 20) = pChal := hin 22 (by decide)
  have c21 : w (2 + 21) = recEnd := hin 23 (by decide)
  clear hin
  simp only [SP.arg0, SP.arg1, SP.carryIn, List.mapM_pure, pure_bind,
    show List.range 4 = [0, 1, 2, 3] from rfl, show List.range 5 = [0, 1, 2, 3, 4] from rfl, List.map_cons, List.map_nil,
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
  -- the products say nothing here
  refine spec_bind (spec_readCellsSP _ _ _) fun _ => spec_bind (any_emitE _ rfl) fun alpha => spec_bind (any_emitE _ rfl) fun gamma =>
    spec_bind (any_emitE _ rfl) fun alpha2 => spec_bind (any_emitE _ rfl) fun _ => spec_bind (any_ramFactorSbpfSP _ _ _ _ _) fun _ =>
    spec_bind (any_emitE _ rfl) fun _ => spec_bind (spec_extToWords _) fun nPreP => spec_bind (any_emitE _ rfl) fun _ =>
    spec_bind (any_ramFactorSbpfSP _ _ _ _ _) fun _ => spec_bind (any_emitE _ rfl) fun _ =>
    spec_bind (spec_extToWords _) fun nPostP => ?_
  -- the digests, and the next lane
  refine spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun nPreD => spec_bind (spec_const _) fun two =>
    spec_bind (spec_ts12SP hH _ _ _ _ _ _ _ _ _) fun nPostD => spec_bind (spec_addK _ _) fun i1 =>
    spec_bind (spec_ltu _ _) fun more => spec_bind (spec_isZero _) fun fin => spec_bind (spec_const _) fun self =>
    spec_bind (spec_callNext _ _ _ _ _) fun r => spec_bind (spec_hashAlloc _ _ _ _ _) fun hpr =>
    spec_bind (spec_hashAlloc _ _ _ _ _) fun hpo => spec_bind (spec_consAlloc _ _ _) fun pD =>
    spec_bind (any_packExt5SP _ _) fun _ => spec_bind (any_packExt5SP _ _) fun _ => spec_bind (any_emit _) fun pP =>
    spec_bind (spec_consAlloc _ _ _) fun top => spec_mono (spec_mux _ _ _) fun ret => ?_
  intro eret etop _ _ _ epD ehpo ehpr er eself efin emore ei1 ePostD etwo ePreD ePostP _ _ _ ePreP _ _ _ _ _ _ _
    htrap et et5 et4 el4 et3 et2 ezp elp enz eunm eu6 ea6 ek6 eu5 eni eu4 en4 ea4 ek4 eu3 elt1 eu2 ex1 eu1 eo2 eo1
    ewhole elo7 etag elen es3 elen0 em1 egap einI einH einS elo ek2 ehi egapped elay ekl elw elast es2 eaddr ekm esw ec es1 ez eone
  obtain ⟨x0, x1', x2, x3, rfl, ePreD⟩ := ePreD
  obtain ⟨y0, y1, y2, y3, rfl, ePostD⟩ := ePostD
  obtain ⟨q1, rfl⟩ := ePreP
  obtain ⟨q2, rfl⟩ := ePostP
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
  -- the digests
  obtain ⟨ePreD, qPreD⟩ := ePreD on1
  obtain ⟨ePostD, qPostD⟩ := ePostD on1
  have b1 : dig4 w addr (sw.getD 1 z) 0 one = (alignW key, pre, idx, 1#64) := by
    unfold dig4; rw [va, sw1, h0, eone]
  have b2 : dig4 w addr (lw.getD 1 z) 0 two = (alignW key, (mem (recBase + link <<< 1)).2, idx, 2#64) := by
    unfold dig4; rw [va, lw1, vlast, h0, etwo]
  have b3 : dig4 w (2 + (1 + 0)) (2 + (1 + 1)) (2 + (1 + 2)) (2 + (1 + 3)) = d := by unfold dig4; rw [c1, c2, c3, c4]
  have b4 : dig4 w (2 + (5 + 0)) (2 + (5 + 1)) (2 + (5 + 2)) (2 + (5 + 3)) = e := by unfold dig4; rw [c5, c6, c7, c8]
  rw [b1, b3] at ePreD qPreD
  rw [b2, b4] at ePostD qPostD
  refine ⟨qPreD, qPostD, ?_⟩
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
    refine ⟨[w q1, w (q1 + 1), w (q1 + 2), w (q1 + 3), w (q1 + 4), w q2, w (q2 + 1), w (q2 + 2), w (q2 + 3), w (q2 + 4)], rfl, ?_⟩
    rw [← ePreD, ← ePostD]
    rw [← va, ← c19, ← c20, ← c21]
    exact hcall
  · rw [ite_eq_right hm]
    rw [decide_eq_false hm] at emore
    have hb1 : (w more).getLsbD 0 = false := by rw [emore]; rfl
    have hf1 : (w fin).getLsbD 0 = true := by simp only [efin, emore]; rfl
    rw [eret, hb1, ite_eq_right (by decide), etop hf1]
    dsimp only
    rw [epD hf1]
    dsimp only
    obtain ⟨g1, g2⟩ := ehpr hf1
    obtain ⟨g3, g4⟩ := ehpo hf1
    rw [← ePreD, ← ePostD]
    unfold rec4 dig4
    rw [g1, g2, g3, g4]
    exact ⟨rfl, rfl⟩

/-! ## The rows -/

/-- The execution from row `idx` on. -/
theorem dict_from {b : SemBook} {mem : Heap} {sponge : SpongeRel} {H : Dig → Dig → Dig} (hH : IsHash H sponge)
    {cfg : Cfg} (hf : Fits cfg) (hg4 : cfg.gaps = true → cfg.stackLen.toNat % 4096 = 0)
    (l1 : (mem (sbpfCfgCell + 1#64)).1.getLsbD 0 = cfg.gaps) (l2 : (mem (sbpfCfgCell + 1#64)).2 = cfg.stackLen)
    (l3 : mem (sbpfCfgCell + 2#64) = (cfg.heapLen, cfg.inputLen)) (hb : IsRegion b dictSrc) {n recBase pChal recEnd : BitVec 64} :
    ∀ {K : Nat} {idx prev top : BitVec 64} {d e : Dig} {p : List (BitVec 64)}, p.length = 10 → idx.toNat < n.toNat →
      RunsTo b mem sponge K (BitVec.ofNat 64 rDict) idx n (dictCarry prev d e p recBase pChal recEnd) top →
      ∃ rows : List Touched, rows.length = n.toNat - idx.toNat ∧
        rec4 mem (mem (mem top).1).1 = chainT H 1#64 idx.toNat d (rows.map fun t => (t.addr, t.before)) ∧
        rec4 mem (mem (mem top).1).2 = chainT H 2#64 idx.toNat e (rows.map fun t => (t.addr, t.after)) ∧
        (∀ x ∈ chainBlocks H 1#64 idx.toNat d (rows.map fun t => (t.addr, t.before)), Queried H sponge x) ∧
        (∀ x ∈ chainBlocks H 2#64 idx.toNat e (rows.map fun t => (t.addr, t.after)), Queried H sponge x) ∧
        rows.Pairwise (fun s t => s.addr.toNat < t.addr.toNat) ∧
        (idx ≠ 0#64 → ∀ t ∈ rows, prev.toNat < t.addr.toNat) ∧
        ∀ k t, rows[k]? = some t → RowOk mem cfg recBase recEnd (idx.toNat + k) t
  | 0, _, _, _, _, _, _, _, _, h => by obtain ⟨_, _, _, h, _⟩ := h; exact absurd h (Nat.not_lt_zero _)
  | K + 1, idx, prev, top, d, e, p, hp, hi, h => by
    obtain ⟨t, hrow, hprev, q1, q2, hnext⟩ := dict_wp hH hf hg4 l1 l2 l3 hp hb h
    have hn := n.isLt
    have hidx : BitVec.ofNat 64 idx.toNat = idx := by simp
    have e1 : (idx + 1#64).toNat = idx.toNat + 1 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rw [e1] at hnext
    by_cases hm : idx.toNat + 1 < n.toNat
    · rw [ite_eq_left hm] at hnext
      obtain ⟨p', hp', hrun⟩ := hnext
      obtain ⟨rows, g1, g2, g3, g4, g5, g6, g7, g8⟩ := dict_from hH hf hg4 l1 l2 l3 hb hp' (by rw [e1]; exact hm) hrun
      rw [e1] at g1 g2 g3 g4 g5 g8
      have g7 := g7 fun h => by rw [h] at e1; simp at e1
      refine ⟨t :: rows, by rw [List.length_cons, g1]; omega, ?_, ?_, ?_, ?_, List.pairwise_cons.2 ⟨g7, g6⟩, ?_, ?_⟩
      · simp only [List.map_cons, chainT, hidx]; exact g2
      · simp only [List.map_cons, chainT, hidx]; exact g3
      · simp only [List.map_cons, chainBlocks, hidx, List.mem_cons, forall_eq_or_imp]; exact ⟨q1, g4⟩
      · simp only [List.map_cons, chainBlocks, hidx, List.mem_cons, forall_eq_or_imp]; exact ⟨q2, g5⟩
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
      refine ⟨[t], by simp only [List.length_singleton]; omega, ?_, ?_, ?_, ?_, List.pairwise_singleton _ _, ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, chainT, hidx]; exact hnext.1
      · simp only [List.map_cons, List.map_nil, chainT, hidx]; exact hnext.2
      · simp only [List.map_cons, List.map_nil, chainBlocks, hidx, List.mem_singleton, forall_eq]; exact q1
      · simp only [List.map_cons, List.map_nil, chainBlocks, hidx, List.mem_singleton, forall_eq]; exact q2
      · intro h0 s hs; rw [List.mem_singleton.1 hs]; exact hprev h0
      · intro k s hk
        cases k with
        | zero => rw [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; exact hrow
        | succ k => simp at hk

/-- **The dictionary.** -/
theorem dict_rows {b : SemBook} {mem : Heap} {sponge : SpongeRel} {H : Dig → Dig → Dig} (hH : IsHash H sponge)
    {cfg : Cfg} (hf : Fits cfg) (hg4 : cfg.gaps = true → cfg.stackLen.toNat % 4096 = 0)
    (l1 : (mem (sbpfCfgCell + 1#64)).1.getLsbD 0 = cfg.gaps) (l2 : (mem (sbpfCfgCell + 1#64)).2 = cfg.stackLen)
    (l3 : mem (sbpfCfgCell + 2#64) = (cfg.heapLen, cfg.inputLen)) (hb : IsRegion b dictSrc) {n recBase pChal recEnd : BitVec 64}
    {K : Nat} {prev top : BitVec 64} {p : List (BitVec 64)} (hp : p.length = 10) (hn : 0 < n.toNat)
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rDict) 0#64 n (dictCarry prev zeroD zeroD p recBase pChal recEnd) top) :
    ∃ rows : List Touched, rows.length = n.toNat ∧
      rec4 mem (mem (mem top).1).1 = chainT H 1#64 0 zeroD (rows.map fun t => (t.addr, t.before)) ∧
      rec4 mem (mem (mem top).1).2 = chainT H 2#64 0 zeroD (rows.map fun t => (t.addr, t.after)) ∧
      (∀ x ∈ chainBlocks H 1#64 0 zeroD (rows.map fun t => (t.addr, t.before)), Queried H sponge x) ∧
      (∀ x ∈ chainBlocks H 2#64 0 zeroD (rows.map fun t => (t.addr, t.after)), Queried H sponge x) ∧
      rows.Pairwise (fun s t => s.addr.toNat < t.addr.toNat) ∧
      ∀ k t, rows[k]? = some t → RowOk mem cfg recBase recEnd k t := by
  obtain ⟨rows, g1, g2, g3, g4, g5, g6, _, g8⟩ := dict_from hH hf hg4 l1 l2 l3 hb hp (idx := 0#64) hn h
  refine ⟨rows, g1, g2, g3, g4, g5, g6, fun k t hk => ?_⟩
  have := g8 k t hk
  rwa [show (0#64 : BitVec 64).toNat + k = k from Nat.zero_add k] at this

/-! ## The dictionary and the RAM table -/

private theorem mem_some {R : Nat → SbpfRam.Rec} {key v : BitVec 64} : ∀ {i : Nat}, SbpfRam.mem R i key = some v →
    ∃ k < i, (R k).addr = key ∧ (R k).after = v
  | 0, h => by cases h
  | i + 1, h => by
    simp only [SbpfRam.mem] at h
    split at h
    · rename_i e; exact ⟨i, Nat.lt_succ_self i, e, Option.some.inj h⟩
    · obtain ⟨k, h1, h2⟩ := mem_some h; exact ⟨k, Nat.lt_succ_of_lt h1, h2⟩

private theorem mem_of_lt {R : Nat → SbpfRam.Rec} {k : Nat} : ∀ {i : Nat}, k < i → ∃ v, SbpfRam.mem R i (R k).addr = some v
  | 0, h => absurd h (Nat.not_lt_zero k)
  | i + 1, h => by
    simp only [SbpfRam.mem]
    by_cases e : (R i).addr = (R k).addr
    · exact ⟨_, ite_eq_left e⟩
    · rw [ite_eq_right e]
      exact mem_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) fun h => e (by rw [h]))

/-- The key of a row, and its record. -/
private theorem row_rec {mem : Heap} {cfg : Cfg} {recBase recEnd : BitVec 64} {k : Nat} {t : Touched}
    (h : RowOk mem cfg recBase recEnd k t) : alignW (recOf mem recBase k).addr = t.addr ∧ KeyOk cfg (recOf mem recBase k).addr ∧
      (recOf mem recBase k).after = t.before := by
  obtain ⟨key, h1, h2, h3, _⟩ := h
  unfold recOf
  dsimp only
  rw [h3]
  exact ⟨h1, h2, rfl⟩

section
variable {mem : Heap} {cfg : Cfg} {recBase recEnd n : BitVec 64} {rows : List Touched}

/-- **No word is touched under two records**: the rows' addresses increase, so the first `n` records have `n` addresses. -/
theorem dict_distinct (hlen : rows.length = n.toNat) (hsort : rows.Pairwise (fun s t => s.addr.toNat < t.addr.toNat))
    (hrow : ∀ k t, rows[k]? = some t → RowOk mem cfg recBase recEnd k t) : SbpfRam.Distinct (recOf mem recBase) n.toNat := by
  have get : ∀ k, (hk : k < n.toNat) → ∃ t, rows[k]? = some t := fun k hk => ⟨rows[k]'(by omega), List.getElem?_eq_getElem _⟩
  intro i j hi hj e
  obtain ⟨s, hs⟩ := get i hi
  obtain ⟨t, ht⟩ := get j hj
  have h1 := (row_rec (hrow i s hs)).1
  have h2 := (row_rec (hrow j t ht)).1
  rw [e, h2] at h1
  have hp := List.pairwise_iff_getElem.1 hsort
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hs
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 ht
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := hp i j hi' hj' h; rw [h1] at this; omega
  · exact h
  · have := hp j i hj' hi' h; rw [h1] at this; omega

/-- **The table a run starts from.** `n` is the header's count. -/
theorem dict_ram {m₀ : Bytes} (hf : Fits cfg) (hpos : 1 < recBase.toNat) (hnd : (mem 9#64).1 = n)
    (hfit : recBase.toNat + 2 * n.toNat < 2 ^ 64) (hlen : rows.length = n.toNat)
    (hsort : rows.Pairwise (fun s t => s.addr.toNat < t.addr.toNat))
    (hrow : ∀ k t, rows[k]? = some t → RowOk mem cfg recBase recEnd k t)
    (hm : ∀ t ∈ rows, HasWord cfg.inputLen m₀ t.addr t.before) :
    RamAt mem cfg m₀ recBase (recBase + BitVec.ofNat 64 (2 * n.toNat)) m₀ := by
  have get : ∀ k, (hk : k < n.toNat) → ∃ t, rows[k]? = some t ∧ t ∈ rows := fun k hk =>
    ⟨rows[k]'(by omega), List.getElem?_eq_getElem _, List.getElem_mem _⟩
  refine ⟨hpos, .inr ⟨n.toNat, n.toNat, by rw [hnd], Nat.le_refl _, ?_, dict_distinct hlen hsort hrow, ?_, ?_, fun _ _ => rfl⟩⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · intro i h1 h2; omega
  · intro key v hv
    obtain ⟨k, hk, h1, h2⟩ := mem_some hv
    obtain ⟨t, ht, htm⟩ := get k hk
    obtain ⟨g1, g2, g3⟩ := row_rec (hrow k t ht)
    rw [h1] at g1 g2
    refine ⟨g2, (holds8_iff hf g2).2 ?_⟩
    rw [g1, ← h2, g3]
    exact hm t htm

/-- **The memory a run ends with** has every touched word's value after the run, and is `m₀` elsewhere. -/
theorem dict_final {m₀ m : Bytes} (hf : Fits cfg) (hnd : (mem 9#64).1 = n) (hle : recBase.toNat ≤ recEnd.toNat)
    (hlen : rows.length = n.toNat) (hrow : ∀ k t, rows[k]? = some t → RowOk mem cfg recBase recEnd k t)
    (hr : RamAt mem cfg m₀ recBase recEnd m) :
    (∀ t ∈ rows, HasWord cfg.inputLen m t.addr t.after) ∧ ∀ a, (∀ t ∈ rows, t.addr ≠ alignW a) → m a = m₀ a := by
  rcases hr.table with h | ⟨nd, i, hn, hi, ho, hd, hl, hm, hrest⟩
  · omega
  rw [hnd] at hn
  subst hn
  constructor
  · intro t ht
    obtain ⟨k, hk⟩ := List.getElem?_of_mem ht
    obtain ⟨key, h1, h2, _, j, h4, h5, h6⟩ := hrow k t hk
    have hk' := (List.getElem?_eq_some_iff.1 hk).1
    have hj : j < i := by omega
    have a1 : (recOf mem recBase j).addr = key := by unfold recOf; dsimp only; rw [h5]
    have a2 : (recOf mem recBase j).after = t.after := by unfold recOf; dsimp only; rw [h5]
    have a3 : (recOf mem recBase j).next = 0 := by unfold recOf; dsimp only; rw [h6]; rfl
    have := SbpfRam.final_is_memory hd hl (by omega) hi hj a3
    rw [a1, a2] at this
    have := (holds8_iff hf h2).1 (hm _ _ this).2
    rwa [h1] at this
  · intro a ha
    -- Every record names a word of the dictionary.
    have key : ∀ k, k < i → ∃ k' < n.toNat, (recOf mem recBase k').addr = (recOf mem recBase k).addr := by
      intro k
      induction k using Nat.strongRecOn with
      | _ k ih =>
        intro hk
        by_cases h : k < n.toNat
        · exact ⟨k, h, rfl⟩
        · obtain ⟨p1, p2, _⟩ := hl k (by omega) hk
          obtain ⟨k', h1, h2⟩ := ih _ p1 (by omega)
          exact ⟨k', h1, h2.trans p2⟩
    refine hrest a fun ky v hv => ?_
    obtain ⟨k, hk, h1, _⟩ := mem_some hv
    obtain ⟨k', h2, h3⟩ := key k hk
    have ht : rows[k']? = some (rows[k']'(by omega)) := List.getElem?_eq_getElem _
    have h4 := (row_rec (hrow k' _ ht)).1
    rw [h3, h1] at h4
    rw [h4]
    exact ha _ (List.getElem_mem _)

/-- With no touched word the table is empty: a run over it leaves memory as it was. -/
theorem ram_empty (m₀ : Bytes) (hpos : 1 < recBase.toNat) (hnd : (mem 9#64).1 = 0#64) :
    RamAt mem cfg m₀ recBase recBase m₀ := by
  refine ⟨hpos, .inr ⟨0, 0, by rw [hnd]; rfl, Nat.le_refl _, rfl, ?_, ?_, ?_, fun _ _ => rfl⟩⟩
  · intro i _ h; exact absurd h (Nat.not_lt_zero _)
  · intro i _ h; exact absurd h (Nat.not_lt_zero _)
  · intro key v h; cases h

theorem ram_empty_final {m₀ m : Bytes} (h : RamAt mem cfg m₀ recBase recBase m) : m = m₀ := by
  rcases h.table with h | ⟨nd, i, _, _, ho, _, _, _, hrest⟩
  · exact absurd h (Nat.lt_irrefl _)
  · obtain rfl : i = 0 := by omega
    exact funext fun a => hrest a fun _ _ h => by cases h

end

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.key_mapped
  PanZk.Zkvm.SbpfChipletSound.keyLen_eq
  PanZk.Zkvm.SbpfChipletSound.dict_rows
  PanZk.Zkvm.SbpfChipletSound.dict_ram
  PanZk.Zkvm.SbpfChipletSound.dict_final
  PanZk.Zkvm.SbpfChipletSound.ram_empty
  PanZk.Zkvm.SbpfChipletSound.ram_empty_final
