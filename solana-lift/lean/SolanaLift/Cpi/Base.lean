-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.Run
import SolanaLift.Cpi.Kept
import SolanaLift.SbpfZkExec.Sys
import SolanaLift.Refine.RunSyscalls

/-!
# The syscalls a caller computes for itself

`memLogBase` is the word machine's `builtinSys` on the memory and log syscalls, a comparison writing its
result below the input. `memLog_sysRel` and `memLog_baseRel` are the two hypotheses `runRec_refines` has
about a caller's other syscalls, for it: trjitt's handler does what the word machine does, and the
runtime's does what trjitt's does and keeps the layout of memory.
-/

namespace SolanaLift.Cpi
open PanZk.Zkvm Trjitt Svm Svm.Sys
open SolanaLift.SbpfZkExec (StRel CfgOk SysRel SysCfgRel)

set_option autoImplicit false

/-! ## The runtime's side -/

open Trjitt.SvmSyscalls in
/-- The runtime's handler at a memory or log syscall, successful, keeps the layout. -/
theorem memLog_layout {f : FeatureSet} {c : MemCfg} (hv : c.vasAdjust = false) {invoke : Invoker} {key : UInt32}
    (hk : key ∈ Refine.memLogKeys) {S S' : Svm.VmState} {env env' : InvokeCtx}
    (h : syscallHandler f c invoke key S env = .exit S' env') : Shape S'.mem S.mem := by
  have run : ∀ {name : String} {sc : Syscall}, syscallByKey f false key = some name →
      byName? invoke name = some sc → (∀ a b x d e, Kept (sc a b x d e)) → Shape S'.mem S.mem := by
    intro name sc hn ht keep
    unfold syscallHandler at h
    simp only [UInt32.ofNat_toNat, hn, ht] at h
    unfold Sys.invoke at h
    generalize hr : (sc _ _ _ _ _).run.run { vm := S, ctx := env, memCfg := c } = r at h
    obtain ⟨a, st⟩ := r
    cases a with
    | error e => cases h
    | ok u =>
      injection h with _ h1 _
      rw [← h1]
      exact (keep _ _ _ _ _ _ _ _ hv hr).1
  simp only [Refine.memLogKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact run (Refine.key_memcpy f) rfl Kept.memcpy
  · exact run (Refine.key_log f) rfl Kept.log
  · exact run (Refine.key_memmove f) rfl Kept.memmove
  · exact run (Refine.key_memset f) rfl Kept.memset
  · exact run (Refine.key_memcmp f) rfl Kept.memcmp
  · exact run (Refine.key_log64 f) rfl Kept.log64
  · exact run (Refine.key_logComputeUnits f) rfl Kept.logComputeUnits
  · exact run (Refine.key_logPubkey f) rfl Kept.logPubkey

/-- **The caller's own syscalls on the runtime.** -/
theorem memLog_baseRel {p : Program} {c : Trjitt.SvmSyscalls.SyscallCfg} (hcr : Refine.CfgRel c.vm p)
    (hal : c.checkAligned = true) (hv : p.vasAdjust = false) (f : FeatureSet) (invoke : Invoker) :
    BaseRel p (Refine.memLogHandler c) (syscallHandler f p.memCfg invoke) := by
  intro key j S env _ hs
  have h := Refine.keyRel_memLog hcr hal f invoke key j S env hs trivial
  have on : ∀ j', Refine.memLogHandler c key j = .cont j' → key ∈ Refine.memLogKeys := by
    intro j' e
    unfold Refine.memLogHandler Refine.restrict at e
    split at e
    · assumption
    · cases e
  revert h on
  cases Refine.memLogHandler c key j with
  | halt x _ => intro h _; cases x <;> first | exact h | trivial
  | cont j' =>
    rintro ⟨S', env', hx, rfl, hrel, -⟩ on
    exact ⟨S', hx, hrel, memLog_layout hv (on j' rfl) hx⟩

/-! ## The word machine's side -/

/-- `builtinSys` on the memory and log syscalls; a comparison writes its result below the input. -/
def memLogBase (cfg : SbpfWordSem.Cfg) (sc : SbpfWordSem.SysCfg) (ro : SbpfWordSem.Bytes) : SbpfWordSem.Sys :=
  fun h s =>
    if UInt32.ofBitVec h ∈ Refine.memLogKeys ∧
        (h = SbpfWordSem.sysMemcmp → (s.regs 4).toNat < SbpfWordSem.inputBase.toNat) then
      SbpfWordSem.builtinSys cfg sc ro h s
    else none

/-- A comparison's result slot below the input is on the stack or the heap. -/
theorem cmpSlot_of {cfg : SbpfWordSem.Cfg} {ro : SbpfWordSem.Bytes} {sc : SbpfWordSem.SysCfg}
    {c : Trjitt.SvmSyscalls.SyscallCfg} (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) {s s' : SbpfWordSem.St} {j : Sbpf.VmState}
    (hrel : StRel cfg ro s j) (lo : (s.regs 4).toNat < SbpfWordSem.inputBase.toNat)
    (h : SbpfWordSem.sysCmp cfg sc ro s = some s') : Refine.cmpSlot c.vm j = true := by
  unfold SbpfWordSem.sysCmp at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨s1, h1, a, -, b, -, m, h4, -⟩ := h
  have hm : s1.mem = s.mem := by rw [(SbpfZkExec.consume_eq_some h1).2]
  rw [hm] at h4
  have r4 : (j.getReg 4).toBitVec = s.regs 4 := hrel.reg_bv (r := 4) (by decide)
  rw [← r4] at h4 lo
  obtain ⟨d, o, hl, -, -, -⟩ := SbpfZkExec.writeSlice_refines (n := 4) hok hgaps hframe hrel.mem (by decide)
    (by simp [SbpfWordSem.leBytes]) h4
  unfold Refine.cmpSlot
  rw [hl]
  unfold Trjitt.SvmSyscalls.locateWrite at hl
  split at hl
  · cases hl; rfl
  split at hl
  · rename_i off hoff
    rw [SbpfZkExec.offsetOf_eq_len hrel.mem.input_vaddr hrel.mem.input_size] at hoff
    split at hoff
    · rename_i hin
      simp only [SbpfWordSem.inRegion, Bool.and_eq_true, decide_eq_true_eq] at hin
      have := hin.1
      rw [BitVec.le_def] at this
      omega
    · cases hoff
  split at hl
  · cases hl; rfl
  split at hl
  · cases hl
  · rw [hrel.mem.ext] at hl
    simp [Trjitt.Sbpf.findExtRegionIdx, Trjitt.Sbpf.findExtRegionIdxGo] at hl

theorem memLog_sysRel {cfg : SbpfWordSem.Cfg} {ro : SbpfWordSem.Bytes} {sc : SbpfWordSem.SysCfg}
    {c : Trjitt.SvmSyscalls.SyscallCfg} (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (hsc : SysCfgRel sc c) :
    SysRel cfg ro (memLogBase cfg sc ro) (Refine.memLogHandler c) := by
  intro h s s' j hrel hs
  unfold memLogBase at hs
  split at hs
  case isFalse => cases hs
  rename_i hk
  obtain ⟨j', e, hr⟩ := SbpfZkExec.builtinSys_refines hok hgaps hframe hsc h s s' j hrel hs
  refine ⟨j', ?_, hr⟩
  unfold Refine.memLogHandler Refine.restrict Refine.cmpOnFrame
  rw [ite_eq_left hk.1, ite_eq_right, e]
  rintro ⟨e1, e2⟩
  have e1 : h = SbpfWordSem.sysMemcmp := by
    have := congrArg UInt32.toBitVec e1
    exact this
  subst e1
  have hs' : SbpfWordSem.sysCmp cfg sc ro s = some s' := by
    simpa [SbpfWordSem.builtinSys, SbpfWordSem.sysMemcmp, SbpfWordSem.sysAbort, SbpfWordSem.sysPanic,
      SbpfWordSem.sysLog, SbpfWordSem.sysLog64, SbpfWordSem.sysLogComputeUnits, SbpfWordSem.sysMemcpy,
      SbpfWordSem.sysMemmove, SbpfWordSem.sysMemset] using hs
  rw [cmpSlot_of hok hgaps hframe hrel (hk.2 rfl) hs'] at e2
  cases e2

end SolanaLift.Cpi

#assert_std_axioms SolanaLift.Cpi.memLog_baseRel SolanaLift.Cpi.memLog_sysRel
