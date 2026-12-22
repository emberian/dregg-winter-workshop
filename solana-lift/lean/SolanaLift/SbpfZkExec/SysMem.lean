-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SbpfZkExec.SysSlices

/-!
# `sol_memcpy_`, `sol_memmove_`, `sol_memset_`, `sol_memcmp_`

Where the word machine's memory syscall continues, the reference handler continues in a related
state.
-/

namespace SolanaLift.SbpfZkExec

open PanZk.Zkvm
open Trjitt

set_option autoImplicit false

/-! ## Comparison -/

/-- The handler's comparison of two slices is the word machine's of their bytes. -/
theorem compareBytesDiffAt_eq (a b : ByteArray) : ∀ (n i j : Nat), i + n ≤ a.size → j + n ≤ b.size →
    (SvmSyscalls.compareBytesDiffAt a i b j n).toUInt32.toBitVec =
      SbpfWordSem.cmpDiff (((byteList a).drop i).take n) (((byteList b).drop j).take n) := by
  have cons : ∀ (c : ByteArray) (i n : Nat), i < c.size → ((byteList c).drop i).take (n + 1) =
      (c.get! i).toBitVec :: ((byteList c).drop (i + 1)).take n := by
    intro c i n h
    have hl : i < (byteList c).length := by rw [byteList_length]; exact h
    have hg := byteList_getElem? c i
    simp only [h, ↓reduceIte, List.getElem?_eq_getElem hl, Option.some.injEq] at hg
    rw [List.drop_eq_getElem_cons hl, List.take_succ_cons, hg]
  intro n
  unfold SvmSyscalls.compareBytesDiffAt
  induction n with
  | zero => intro i j _ _; rfl
  | succ n ih =>
    intro i j hi hj
    rw [cons a i n (by omega), cons b j n (by omega)]
    simp only [SvmSyscalls.compareBytesDiffAt.go, SbpfWordSem.cmpDiff]
    by_cases e : a.get! i = b.get! j
    · simp only [e, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
      exact ih _ _ (by omega) (by omega)
    · have e1 : (a.get! i != b.get! j) = true := bne_iff_ne.mpr e
      have e2 : (a.get! i).toBitVec ≠ (b.get! j).toBitVec := fun h => e (UInt8.toBitVec_inj.mp h)
      simp only [e1, e2, ↓reduceIte, ne_eq, not_false_eq_true]
      rfl

theorem byteList_le32Bytes (v : UInt32) :
    byteList (SvmSyscalls.le32Bytes v) = SbpfWordSem.leBytes (v.toBitVec.setWidth 64) 4 := by
  have e : byteList (SvmSyscalls.le32Bytes v) = [v.toUInt8.toBitVec, (v >>> 8).toUInt8.toBitVec,
      (v >>> 16).toUInt8.toBitVec, (v >>> 24).toUInt8.toBitVec] := by
    simp [byteList, byteArray_toList, SvmSyscalls.le32Bytes]
  have b : ∀ (k : Nat) (u : UInt32), k < 4 → u.toBitVec = v.toBitVec >>> (8 * k) →
      u.toUInt8.toBitVec = ((v.toBitVec.setWidth 64) >>> (8 * k)).setWidth 8 := by
    intro k u hk hu
    have : u.toUInt8.toBitVec = u.toBitVec.setWidth 8 := rfl
    rw [this, hu]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 : 8 * k + i < 64 := by omega
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, h1, decide_true, Bool.true_and]
  rw [e, b 0 v (by decide) rfl, b 1 (v >>> 8) (by decide) rfl, b 2 (v >>> 16) (by decide) rfl,
    b 3 (v >>> 24) (by decide) rfl]
  rfl

/-! ## The four syscalls -/

section

variable {cfg : SbpfWordSem.Cfg} {ro : SbpfWordSem.Bytes} {sc : SbpfWordSem.SysCfg}
  {c : SvmSyscalls.SyscallCfg} {s s1 : SbpfWordSem.St} {st : Sbpf.VmState}

/-- A slice read and written elsewhere: the handler's resolve and blit. -/
theorem copy_refines (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) {mem mem' : SbpfWordSem.Bytes}
    {m : Sbpf.GuestMem} (hrel : MemRel cfg mem ro m) {dst src n : UInt64}
    {bs : SbpfWordSem.ByteList}
    (hr : SbpfWordSem.readSlice cfg mem ro src.toBitVec n.toNat = some bs)
    (hw : SbpfWordSem.writeSlice cfg mem dst.toBitVec bs = some mem') :
    ∃ buf off m', SvmSyscalls.resolveReadSlice c.vm m src n = some (buf, off) ∧
      SvmSyscalls.blitGuestSliceFrom c.vm m dst buf off n = some m' ∧ MemRel cfg mem' ro m' := by
  obtain ⟨buf, off, h1, h2, h3⟩ := resolveReadSlice_refines hok hgaps hframe hrel hr
  have hlen : bs.length = n.toNat := by
    rw [← h3, List.length_take, List.length_drop, byteList_length]
    omega
  obtain ⟨m', h4, h5⟩ :=
    blitGuestSliceFrom_refines hok hgaps hframe hrel hlen h2 h3.symm hw
  exact ⟨buf, off, m', h1, h4, h5⟩

theorem memcpy_refines (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (h : StRel cfg ro s st)
    (hs : SbpfWordSem.sysCopy cfg ro true s = some s1) :
    ∃ st1, SvmSyscalls.solanaBuiltinSyscallHandler c SvmSyscalls.SYS_SOL_MEMCPY st = .cont st1 ∧
      StRel cfg ro s1 st1 := by
  have r1 : (st.getReg 1).toBitVec = s.regs 1 := h.reg_bv (r := 1) (by decide)
  have r2 : (st.getReg 2).toBitVec = s.regs 2 := h.reg_bv (r := 2) (by decide)
  have r3 : (st.getReg 3).toBitVec = s.regs 3 := h.reg_bv (r := 3) (by decide)
  simp only [SbpfWordSem.sysCopy, ← r1, ← r2, ← r3] at hs
  obtain ⟨sc1, hc, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨stc, e, hst, _, _⟩ := h.consume hok (memOpCost_refines _) hc
  simp only [Option.ite_none_left_eq_some] at hs
  obtain ⟨hov, hs⟩ := hs
  obtain ⟨bs, hr, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨mem', hw, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨buf, off, m', e1, e2, hm⟩ := copy_refines hok hgaps hframe hst.mem hr hw
  have hno : ¬ (0 < st.getReg 3 ∧
      SvmSyscalls.absDiffU64 (st.getReg 1) (st.getReg 2) < st.getReg 3) := by
    rintro ⟨h0, h1⟩
    refine hov ⟨trivial, ?_, ?_⟩
    · intro hz
      rw [show st.getReg 3 = 0 from UInt64.toBitVec_inj.mp hz] at h0
      exact absurd h0 (by decide)
    · rw [UInt64.lt_iff_toBitVec_lt] at h1
      unfold SvmSyscalls.absDiffU64 at h1
      by_cases hle : (st.getReg 2).toBitVec ≤ (st.getReg 1).toBitVec
      · have hle' : st.getReg 1 ≥ st.getReg 2 := hle
        simp only [hle', ↓reduceIte] at h1
        simp only [hle, ↓reduceIte]
        exact h1
      · have hle' : ¬ st.getReg 1 ≥ st.getReg 2 := hle
        simp only [hle', ↓reduceIte] at h1
        simp only [hle, ↓reduceIte]
        exact h1
  refine ⟨_, ?_, (hst.withMem hm).ret0 (v := 0) rfl hs⟩
  syscall_simp [e, hno, e1, e2]

theorem memmove_refines (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (h : StRel cfg ro s st)
    (hs : SbpfWordSem.sysCopy cfg ro false s = some s1) :
    ∃ st1, SvmSyscalls.solanaBuiltinSyscallHandler c SvmSyscalls.SYS_SOL_MEMMOVE st = .cont st1 ∧
      StRel cfg ro s1 st1 := by
  have r1 : (st.getReg 1).toBitVec = s.regs 1 := h.reg_bv (r := 1) (by decide)
  have r2 : (st.getReg 2).toBitVec = s.regs 2 := h.reg_bv (r := 2) (by decide)
  have r3 : (st.getReg 3).toBitVec = s.regs 3 := h.reg_bv (r := 3) (by decide)
  simp only [SbpfWordSem.sysCopy, ← r1, ← r2, ← r3, Bool.false_eq_true, false_and,
    ↓reduceIte] at hs
  obtain ⟨sc1, hc, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨stc, e, hst, _, _⟩ := h.consume hok (memOpCost_refines _) hc
  obtain ⟨bs, hr, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨mem', hw, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨buf, off, m', e1, e2, hm⟩ := copy_refines hok hgaps hframe hst.mem hr hw
  refine ⟨_, ?_, (hst.withMem hm).ret0 (v := 0) rfl hs⟩
  syscall_simp [e, e1, e2]

theorem memset_refines (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (h : StRel cfg ro s st)
    (hs : SbpfWordSem.sysSet cfg s = some s1) :
    ∃ st1, SvmSyscalls.solanaBuiltinSyscallHandler c SvmSyscalls.SYS_SOL_MEMSET st = .cont st1 ∧
      StRel cfg ro s1 st1 := by
  have r1 : (st.getReg 1).toBitVec = s.regs 1 := h.reg_bv (r := 1) (by decide)
  have r2 : (st.getReg 2).toBitVec = s.regs 2 := h.reg_bv (r := 2) (by decide)
  have r3 : (st.getReg 3).toBitVec = s.regs 3 := h.reg_bv (r := 3) (by decide)
  simp only [SbpfWordSem.sysSet, ← r1, ← r2, ← r3] at hs
  obtain ⟨sc1, hc, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨stc, e, hst, _, _⟩ := h.consume hok (memOpCost_refines _) hc
  obtain ⟨mem', hw, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨m', e1, hm⟩ :=
    fillGuestSlice_refines hok hgaps hframe hst.mem (st.getReg 2).toUInt8 hw
  refine ⟨_, ?_, (hst.withMem hm).ret0 (v := 0) rfl hs⟩
  syscall_simp [e, e1]

theorem memcmp_refines (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (hsc : SysCfgRel sc c)
    (h : StRel cfg ro s st) (hs : SbpfWordSem.sysCmp cfg sc ro s = some s1) :
    ∃ st1, SvmSyscalls.solanaBuiltinSyscallHandler c SvmSyscalls.SYS_SOL_MEMCMP st = .cont st1 ∧
      StRel cfg ro s1 st1 := by
  have r1 : (st.getReg 1).toBitVec = s.regs 1 := h.reg_bv (r := 1) (by decide)
  have r2 : (st.getReg 2).toBitVec = s.regs 2 := h.reg_bv (r := 2) (by decide)
  have r3 : (st.getReg 3).toBitVec = s.regs 3 := h.reg_bv (r := 3) (by decide)
  have r4 : (st.getReg 4).toBitVec = s.regs 4 := h.reg_bv (r := 4) (by decide)
  simp only [SbpfWordSem.sysCmp, ← r1, ← r2, ← r3, ← r4] at hs
  obtain ⟨sc1, hc, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨stc, e, hst, _, _⟩ := h.consume hok (memOpCost_refines _) hc
  obtain ⟨as, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨bs, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨mem', hw, hs⟩ := Option.bind_eq_some_iff.mp hs
  simp only [Option.ite_none_right_eq_some] at hs
  obtain ⟨hal, hs⟩ := hs
  obtain ⟨ba, oa, a1, a2, a3⟩ := resolveReadSlice_refines hok hgaps hframe hst.mem ha
  obtain ⟨bb, ob, b1, b2, b3⟩ := resolveReadSlice_refines hok hgaps hframe hst.mem hb
  have hcan := writeSlice_canWrite hw
  rw [← a3, ← b3, ← compareBytesDiffAt_eq ba bb _ _ _ a2 b2, ← byteList_le32Bytes] at hw
  obtain ⟨m', e1, hm⟩ := writeGuestSlice_refines hok hgaps hframe hst.mem hw
  have hal' : SvmSyscalls.hostAligned c stc.mem (st.getReg 4) 4 4 = true := by
    refine hostAligned_refines hok hgaps hframe hst.mem hsc ?_ hal
    have hl : ∀ v, (SbpfWordSem.leBytes v 4).length = (4 : UInt64).toNat := fun _ => rfl
    rw [hl] at hcan
    rw [hcan, Bool.true_or]
  refine ⟨_, ?_, (hst.withMem hm).ret0 (v := 0) rfl hs⟩
  syscall_simp [e, a1, b1, e1, hal']

end

end SolanaLift.SbpfZkExec
