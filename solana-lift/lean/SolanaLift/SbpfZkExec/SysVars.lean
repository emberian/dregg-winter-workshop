-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SbpfZkExec.SysSlices

/-!
# Syscalls: units, stack height, return data, sysvars

`sol_log_64_`, `sol_log_compute_units_`, `sol_get_stack_height`, `sol_set_return_data`,
`sol_get_return_data`, `sol_get_clock_sysvar`, `sol_get_rent_sysvar` and `sol_get_sysvar`: where
the word machine's syscall continues, the reference handler continues in a related state.
-/

namespace SolanaLift.SbpfZkExec

open PanZk.Zkvm
open Trjitt

set_option autoImplicit false

section

variable {cfg : SbpfWordSem.Cfg} {ro : SbpfWordSem.Bytes} {sc : SbpfWordSem.SysCfg}
  {c : SvmSyscalls.SyscallCfg} {s s' : SbpfWordSem.St} {st : Sbpf.VmState}

theorem logUnits_refines (hok : CfgOk cfg) (h : StRel cfg ro s st)
    (hs : SbpfWordSem.sysLogUnits cfg s = some s') :
    ∃ st', SvmSyscalls.solanaBuiltinSyscallHandler c SvmSyscalls.SYS_SOL_LOG_COMPUTE_UNITS st =
      .cont st' ∧ StRel cfg ro s' st' := by
  obtain ⟨s1, hc, hr⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨st1, e, h1, _, _⟩ := h.consume hok (cost := 100) rfl hc
  refine ⟨st1.setReg 0 0, ?_, h1.ret0 rfl hr⟩
  syscall_simp [e]

theorem log64_refines (hok : CfgOk cfg) (h : StRel cfg ro s st)
    (hs : SbpfWordSem.sysLogUnits cfg s = some s') :
    ∃ st', SvmSyscalls.solanaBuiltinSyscallHandler c SvmSyscalls.SYS_SOL_LOG_64 st =
      .cont st' ∧ StRel cfg ro s' st' := by
  obtain ⟨s1, hc, hr⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨st1, e, h1, _, _⟩ := h.consume hok (cost := 100) rfl hc
  refine ⟨st1.setReg 0 0, ?_, h1.ret0 rfl hr⟩
  syscall_simp [e]

theorem stackHeight_refines (hok : CfgOk cfg) (hsc : SysCfgRel sc c) (h : StRel cfg ro s st)
    (hs : SbpfWordSem.sysStackHeight cfg sc s = some s') :
    ∃ st', SvmSyscalls.solanaBuiltinSyscallHandler c SvmSyscalls.SYS_SOL_GET_STACK_HEIGHT st =
      .cont st' ∧ StRel cfg ro s' st' := by
  obtain ⟨s1, hc, hr⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨st1, e, h1, _, _⟩ := h.consume hok (cost := 100) rfl hc
  refine ⟨st1.setReg 0 c.stackHeight.toUInt64, ?_, h1.ret0 hsc.stackHeight hr⟩
  syscall_simp [e]

/-! ## Return data -/

theorem retProgOr_refines (b : ByteArray) :
    byteList (if b.size == 32 then b else SvmSyscalls.zeroPubkey32) =
      SbpfWordSem.retProgOr (byteList b) := by
  simp only [SbpfWordSem.retProgOr, byteList_length, beq_iff_eq]
  split
  · rfl
  · rw [byteList, byteArray_toList]; decide

theorem setRet_refines (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (h : StRel cfg ro s st)
    (hs : SbpfWordSem.sysSetRet cfg ro s = some s') :
    ∃ st', SvmSyscalls.solanaBuiltinSyscallHandler c SvmSyscalls.SYS_SOL_SET_RETURN_DATA st =
      .cont st' ∧ StRel cfg ro s' st' := by
  have r1 : (st.getReg 1).toBitVec = s.regs 1 := h.reg_bv (r := 1) (by decide)
  have r2 : (st.getReg 2).toBitVec = s.regs 2 := h.reg_bv (r := 2) (by decide)
  obtain ⟨s1, hc, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨st1, e, h1, hm, _⟩ := h.consume hok (cost := st.getReg 2 / 250 + 100)
    (by rw [← r2]; rfl) hc
  simp only [Option.ite_none_left_eq_some] at hs
  obtain ⟨hn, hs⟩ := hs
  obtain ⟨bs, hb, hr⟩ := Option.bind_eq_some_iff.mp hs
  rw [← r1, ← r2] at hb
  obtain ⟨b, eb, hbs⟩ := readGuestSlice_refines hok hgaps hframe h1.mem hb
  have hn' : ¬ st.getReg 2 > SvmSyscalls.MAX_RETURN_DATA := by
    rw [← r2] at hn
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]
    exact hn
  refine ⟨_, ?_, StRel.ret0 (st := { st1 with returnData := b, returnProgramId := if
    st1.returnProgramId.size == 32 then st1.returnProgramId else SvmSyscalls.zeroPubkey32 })
    (v := 0) ?_ rfl hr⟩
  · syscall_simp [e, hn', eb]
  · refine { h1 with retData := hbs, retProg := ?_ }
    have := retProgOr_refines st1.returnProgramId
    rw [show byteList st1.returnProgramId = s1.retProg from h1.retProg] at this
    exact this

theorem getRet_refines (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (h : StRel cfg ro s st)
    (hs : SbpfWordSem.sysGetRet cfg s = some s') :
    ∃ st', SvmSyscalls.solanaBuiltinSyscallHandler c SvmSyscalls.SYS_SOL_GET_RETURN_DATA st =
      .cont st' ∧ StRel cfg ro s' st' := by
  have r1 : (st.getReg 1).toBitVec = s.regs 1 := h.reg_bv (r := 1) (by decide)
  have r2 : (st.getReg 2).toBitVec = s.regs 2 := h.reg_bv (r := 2) (by decide)
  have r3 : (st.getReg 3).toBitVec = s.regs 3 := h.reg_bv (r := 3) (by decide)
  obtain ⟨s1, hc, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨st1, e, h1, hm, _⟩ := h.consume hok (cost := 100) rfl hc
  have hrd : byteList st1.returnData = s1.retData := h1.retData
  have hav : st1.returnData.size.toUInt64.toBitVec = BitVec.ofNat 64 s1.retData.length := by
    rw [← hrd, byteList_length]; rfl
  have hlen : (if st1.returnData.size.toUInt64 < st.getReg 2 then st1.returnData.size.toUInt64
      else st.getReg 2).toBitVec =
      (if BitVec.ofNat 64 s1.retData.length < s.regs 2 then BitVec.ofNat 64 s1.retData.length
        else s.regs 2) := by
    simp only [UInt64.lt_iff_toBitVec_lt, hav, r2]
    split
    · exact hav
    · exact r2
  have hle : (if st1.returnData.size.toUInt64 < st.getReg 2 then st1.returnData.size.toUInt64
      else st.getReg 2).toNat ≤ st1.returnData.size := by
    have hsz : st1.returnData.size.toUInt64.toNat ≤ st1.returnData.size := Nat.mod_le _ _
    split
    · exact hsz
    · next hlt =>
      rw [UInt64.lt_iff_toNat_lt] at hlt
      omega
  simp only at hs
  rw [← hlen] at hs
  generalize hL : (if st1.returnData.size.toUInt64 < st.getReg 2 then st1.returnData.size.toUInt64
      else st.getReg 2) = len at hs hle
  split at hs
  · next h0 =>
    have h0' : len = 0 := u64_ext h0
    refine ⟨_, ?_, h1.ret0 hav hs⟩
    syscall_simp [e, hL, h0']
  · next h0 =>
    have h0' : ¬ len = 0 := fun x => h0 (by rw [x]; rfl)
    obtain ⟨s2, hc2, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨st2, e2, h2, hm2, _⟩ := h1.consume hok (cost := (len + 32) / 250) rfl hc2
    obtain ⟨m1, hw1, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨m2, hw2, hr⟩ := Option.bind_eq_some_iff.mp hs
    have hrd2 : byteList st2.returnData = s2.retData := h2.retData
    have hrp2 : byteList st2.returnProgramId = s2.retProg := h2.retProg
    have hsz2 : st2.returnData.size = st1.returnData.size := by
      rw [← byteList_length, ← byteList_length, hrd2, hrd, (consume_eq_some hc2).2]
    rw [← r1] at hw1
    rw [← r3, ← hrp2, ← retProgOr_refines] at hw2
    obtain ⟨g1, eg1, hg1⟩ := blitGuestSliceFrom_refines (src := st2.returnData) (off := 0)
      (n := len) hok hgaps hframe h2.mem
      (by rw [List.length_take, ← hrd2, byteList_length, hsz2]; exact Nat.min_eq_left hle)
      (by omega) (by rw [List.drop_zero, hrd2]; rfl) hw1
    obtain ⟨g2, eg2, hg2⟩ := writeGuestSlice_refines hok hgaps hframe hg1 hw2
    refine ⟨_, ?_, (h2.withMem hg2).ret0 hav hr⟩
    simp only [beq_iff_eq] at eg2
    syscall_simp [e, hL, h0',
      e2, eg1, eg2]

/-! ## Sysvars -/

theorem sysvarFind_refines (id : ByteArray) : ∀ t : SvmSyscalls.SysvarTable,
    SbpfWordSem.sysvarFind (t.map fun kd => (byteList kd.1, byteList kd.2)) (byteList id) =
      (t.find id).map byteList
  | [] => rfl
  | (k, d) :: rest => by
    simp only [List.map_cons, SbpfWordSem.sysvarFind, SvmSyscalls.SysvarTable.find, byteList_inj,
      beq_iff_eq]
    split
    · rfl
    · exact sysvarFind_refines id rest

theorem sysvarOutOk_refines (hsc : SysCfgRel sc c) (out : UInt64) :
    SvmSyscalls.sysvarOutOk c out = SbpfWordSem.sysvarOutOk sc out.toBitVec := by
  rw [SvmSyscalls.sysvarOutOk, SbpfWordSem.sysvarOutOk, hsc.checkAligned, hsc.paramAddrRestrict]
  rfl

theorem byteList_zeroBytes (n : Nat) :
    byteList (SvmSyscalls.zeroBytes n) = List.replicate n 0#8 := by
  simp [byteList, byteArray_toList, SvmSyscalls.zeroBytes]

theorem sysvarWrite_refines (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (h : StRel cfg ro s st)
    {dst r0 : UInt64} {b : ByteArray} {m : SbpfWordSem.Bytes} {w : Word}
    (hw : SbpfWordSem.writeSlice cfg s.mem dst.toBitVec (byteList b) = some m)
    (h0 : r0.toBitVec = w) (hr : SbpfWordSem.ret0 { s with mem := m } w = some s') :
    ∃ st', SvmSyscalls.sysvarWrite c st dst b r0 = .cont st' ∧ StRel cfg ro s' st' := by
  obtain ⟨g, eg, hg⟩ := writeGuestSlice_refines hok hgaps hframe h.mem hw
  exact ⟨_, by rw [SvmSyscalls.sysvarWrite, eg], (h.withMem hg).ret0 h0 hr⟩

theorem typed_refines (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (hsc : SysCfgRel sc c)
    (h : StRel cfg ro s st) {id : ByteArray} {idl : SbpfWordSem.ByteList} (hid : byteList id = idl)
    {size n : Nat} (hsn : size ≤ n) (hn : n < 2 ^ 64) {cost : UInt64} {w : Word}
    (hw : cost.toBitVec = w) (hs : SbpfWordSem.sysTyped cfg sc idl size n w s = some s') :
    ∃ st', SvmSyscalls.typedSysvar c id size n cost st = .cont st' ∧ StRel cfg ro s' st' := by
  have r1 : (st.getReg 1).toBitVec = s.regs 1 := h.reg_bv (r := 1) (by decide)
  obtain ⟨s1, hc, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨st1, e, h1, hm, _⟩ := h.consume hok hw hc
  simp only [Option.ite_none_left_eq_some] at hs
  obtain ⟨hg, hs⟩ := hs
  obtain ⟨d, hd, hs⟩ := Option.bind_eq_some_iff.mp hs
  simp only [Option.ite_none_left_eq_some] at hs
  obtain ⟨hsz, hs⟩ := hs
  obtain ⟨m, hwm, hr⟩ := Option.bind_eq_some_iff.mp hs
  rw [← hid, ← hsc.sysvars, sysvarFind_refines] at hd
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hd
  have hsz' : b.size = size := by rw [byteList_length] at hsz; exact Decidable.not_not.mp hsz
  have hnn : n.toUInt64.toNat = n := Nat.mod_eq_of_lt hn
  rw [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_true', Bool.not_eq_false,
    Bool.not_eq_false, ← r1] at hg
  rw [← r1, ← byteList_zeroBytes, ← byteList_append] at hwm
  have hl : (byteList (b ++ SvmSyscalls.zeroBytes (n - size))).length = n := by
    rw [byteList_append, List.length_append, byteList_length, hsz', byteList_zeroBytes,
      List.length_replicate]
    omega
  have hin : (SbpfWordSem.canWrite cfg (st.getReg 1).toBitVec n.toUInt64.toNat ||
      SbpfWordSem.roOk cfg (st.getReg 1).toBitVec n.toUInt64.toNat) = true := by
    rw [hnn, SbpfWordSem.canWrite]
    rw [SbpfWordSem.writeSlice, hl] at hwm
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, Option.ite_none_right_eq_some] at hwm
      simp [hwm.1]
  have ha := hostAligned_refines (n := n.toUInt64) hok hgaps hframe h1.mem hsc hin
    (by rw [hnn]; exact hg.2)
  obtain ⟨st', e', h'⟩ := sysvarWrite_refines hok hgaps hframe h1 hwm rfl hr
  refine ⟨st', ?_, h'⟩
  rw [SvmSyscalls.typedSysvar, e]
  simp only [sysvarOutOk_refines hsc, hg.1, ha, hb, hsz', Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
  exact e'

theorem rent_refines (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (hsc : SysCfgRel sc c)
    (h : StRel cfg ro s st)
    (hs : SbpfWordSem.sysTyped cfg sc SbpfWordSem.sysvarRentId 17 24 124#64 s = some s') :
    ∃ st', SvmSyscalls.solanaBuiltinSyscallHandler c SvmSyscalls.SYS_SOL_GET_RENT_SYSVAR st =
      .cont st' ∧ StRel cfg ro s' st' :=
  typed_refines hok hgaps hframe hsc h (id := SvmSyscalls.SYSVAR_RENT_ID)
    (by rw [byteList, byteArray_toList]; decide) (by decide) (by decide) (cost := 124) rfl hs

theorem clock_refines (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (hsc : SysCfgRel sc c)
    (h : StRel cfg ro s st)
    (hs : SbpfWordSem.sysTyped cfg sc SbpfWordSem.sysvarClockId 40 40 140#64 s = some s') :
    ∃ st', SvmSyscalls.solanaBuiltinSyscallHandler c SvmSyscalls.SYS_SOL_GET_CLOCK_SYSVAR st =
      .cont st' ∧ StRel cfg ro s' st' :=
  typed_refines hok hgaps hframe hsc h (id := SvmSyscalls.SYSVAR_CLOCK_ID)
    (by rw [byteList, byteArray_toList]; decide) (by decide) (by decide) (cost := 140) rfl hs

theorem getVar_refines (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (hsc : SysCfgRel sc c)
    (h : StRel cfg ro s st) (hs : SbpfWordSem.sysGetVar cfg sc ro s = some s') :
    ∃ st', SvmSyscalls.solanaBuiltinSyscallHandler c SvmSyscalls.SYS_SOL_GET_SYSVAR st =
      .cont st' ∧ StRel cfg ro s' st' := by
  have r1 : (st.getReg 1).toBitVec = s.regs 1 := h.reg_bv (r := 1) (by decide)
  have r2 : (st.getReg 2).toBitVec = s.regs 2 := h.reg_bv (r := 2) (by decide)
  have r3 : (st.getReg 3).toBitVec = s.regs 3 := h.reg_bv (r := 3) (by decide)
  have r4 : (st.getReg 4).toBitVec = s.regs 4 := h.reg_bv (r := 4) (by decide)
  show ∃ st', SvmSyscalls.getSysvar c st = .cont st' ∧ StRel cfg ro s' st'
  simp only [SbpfWordSem.sysGetVar, ← r1, ← r2, ← r3, ← r4] at hs
  obtain ⟨s1, hc, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨st1, e, h1, hm, _⟩ := h.consume hok
    (cost := 100 + SvmSyscalls.memOpCuCost (st.getReg 4))
    (by rw [UInt64.toBitVec_add, memOpCost_refines]; rfl) hc
  simp only [Option.ite_none_left_eq_some] at hs
  obtain ⟨hg, hcw, hs⟩ := hs
  obtain ⟨idl, hidl, hs⟩ := Option.bind_eq_some_iff.mp hs
  simp only [Option.ite_none_left_eq_some] at hs
  obtain ⟨hov, hs⟩ := hs
  have hg' := Bool.not_eq_false _ ▸ (Bool.not_eq_true' _ ▸ hg)
  have hcw' := canWriteGuestSlice_refines (n := st.getReg 4) hok hgaps hframe h1.mem
    (Bool.not_eq_false _ ▸ (Bool.not_eq_true' _ ▸ hcw))
  obtain ⟨id, eid, rfl⟩ := readGuestSlice_refines (n := 32) hok hgaps hframe h1.mem hidl
  have hsum : (st.getReg 3 + st.getReg 4).toNat = (st.getReg 3).toNat + (st.getReg 4).toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (Nat.not_le.mp hov)
  have hov' : ¬ st.getReg 3 + st.getReg 4 < st.getReg 3 := by
    rw [UInt64.lt_iff_toNat_lt, hsum]; omega
  rw [← hsc.sysvars, sysvarFind_refines] at hs
  simp only [SvmSyscalls.getSysvar, e, sysvarOutOk_refines hsc, hg', hcw', eid, hov', hsum,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hf : c.sysvars.find id with
  | none =>
    rw [hf] at hs
    exact ⟨_, rfl, h1.ret0 rfl hs⟩
  | some d =>
    rw [hf] at hs
    simp only [Option.map_some, byteList_length] at hs
    change (if d.size < (st.getReg 3).toNat + (st.getReg 4).toNat then _ else _) = _ at hs
    split at hs
    · next hlt =>
      simp only [hlt, ↓reduceIte]
      exact ⟨_, rfl, h1.ret0 rfl hs⟩
    · next hlt =>
      simp only [hlt, ↓reduceIte]
      obtain ⟨m, hwm, hr⟩ := Option.bind_eq_some_iff.mp hs
      refine sysvarWrite_refines hok hgaps hframe h1 ?_ rfl hr
      rw [byteList_extract, Nat.add_sub_cancel_left]
      exact hwm

end

end SolanaLift.SbpfZkExec
