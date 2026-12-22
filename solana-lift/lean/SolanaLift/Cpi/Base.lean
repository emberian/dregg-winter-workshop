-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.Run
import SolanaLift.Cpi.Kept
import SolanaLift.SbpfZkExec.Sys
import SolanaLift.Refine.LiftKeys

/-!
# The syscalls a caller computes for itself

`callerBase` is the word machine's `builtinSys` on the memory and log syscalls and `sol_get_stack_height`.
`caller_sysRel` and `caller_baseRel` are the two hypotheses `runRec_refines` has about a caller's other
syscalls, for it: trjitt's handler does what the word machine does, and the runtime's does what trjitt's does
and keeps the layout of memory. The second is about a run at the stack height the configuration answers, whose
input lies on the host where the configuration says up to a multiple of 4 (`Refine.HostAgrees`: what
`sol_memcmp_` checks of a result slot in the input).
-/

namespace SolanaLift.Cpi
open PanZk.Zkvm Trjitt Svm Svm.Sys
open SolanaLift.SbpfZkExec (StRel CfgOk SysRel SysCfgRel)
open Trjitt.SvmSyscalls (SYS_SOL_GET_STACK_HEIGHT solanaBuiltinSyscallHandler)

set_option autoImplicit false

/-- The syscalls a caller computes for itself. -/
def callerKeys : List UInt32 := Refine.memLogKeys ++ [SYS_SOL_GET_STACK_HEIGHT]

/-- trjitt's built-in handler under the configuration `c`, on `callerKeys`. -/
def callerHandler (c : Trjitt.SvmSyscalls.SyscallCfg) : Sbpf.SyscallHandler :=
  Refine.restrict callerKeys (solanaBuiltinSyscallHandler c)

/-! ## The runtime's side -/

open Trjitt.SvmSyscalls in
/-- The runtime's handler at one of them, successful, keeps the layout. -/
theorem caller_layout {f : FeatureSet} {c : MemCfg} (hv : c.vasAdjust = false) {invoke : Invoker} {key : UInt32}
    (hk : key ∈ callerKeys) {S S' : Svm.VmState} {env env' : InvokeCtx}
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
  simp only [callerKeys, Refine.memLogKeys, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact run (Refine.key_memcpy f) rfl Kept.memcpy
  · exact run (Refine.key_log f) rfl Kept.log
  · exact run (Refine.key_memmove f) rfl Kept.memmove
  · exact run (Refine.key_memset f) rfl Kept.memset
  · exact run (Refine.key_memcmp f) rfl Kept.memcmp
  · exact run (Refine.key_log64 f) rfl Kept.log64
  · exact run (Refine.key_logComputeUnits f) rfl Kept.logComputeUnits
  · exact run (Refine.key_logPubkey f) rfl Kept.logPubkey
  · exact run (Refine.key_stackHeight f) rfl Kept.getStackHeight

/-- Where a region lies on the host is part of the input's layout. -/
theorem dstHost_layout {a b : Memory} (h : a.input.map meta_ = b.input.map meta_) (d : SvmSyscalls.SliceDst) :
    Refine.dstHost a d = Refine.dstHost b d := by
  have key : ∀ i : Nat, (a.input[i]?.map (fun r : InputRegion => r.hostBase)).getD 0 =
      (b.input[i]?.map (fun r : InputRegion => r.hostBase)).getD 0 := fun i => by
    have := congrArg (fun x : Array (Nat × Nat × Nat × Bool × Nat) =>
      (x[i]?.map (fun r : Nat × Nat × Nat × Bool × Nat => r.2.2.2.2)).getD 0) h
    simpa only [Array.getElem?_map, Option.map_map, Function.comp_def, meta_] using this
  cases d with
  | input => exact key 0
  | ext k => exact key (k + 1)
  | _ => rfl

/-- **The caller's own syscalls on the runtime.** -/
theorem caller_baseRel {p : Program} {c : Trjitt.SvmSyscalls.SyscallCfg} (hcr : Refine.CfgRel c.vm p)
    (hal : c.checkAligned = true) (hv : p.vasAdjust = false) (f : FeatureSet) (invoke : Invoker) {L : Memory}
    (host : Refine.HostAgrees c L) :
    BaseRel L c.stackHeight p (callerHandler c) (syscallHandler f p.memCfg invoke) := by
  intro key j S env _ hs hh hi
  unfold callerHandler Refine.restrict
  by_cases hk : key ∈ callerKeys
  case neg => rw [ite_eq_right hk]; trivial
  rw [ite_eq_left hk]
  have hS : Refine.HostAgrees c S.mem := ⟨by rw [dstHost_layout hi]; exact host.input,
    fun k => by rw [dstHost_layout hi]; exact host.ext k⟩
  have h : match solanaBuiltinSyscallHandler c key j with
      | .cont j' => ∃ S' env', syscallHandler f p.memCfg invoke key S env = .exit S' env' ∧ env = env' ∧
          Refine.StateRel p j' { S' with cu := min S'.cu S.cu } ∧ S'.mem.resizeDelta = S.mem.resizeDelta
      | .halt .ok _ => False
      | .halt _ _ => True := by
    have hk' := hk
    simp only [callerKeys, Refine.memLogKeys, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hk'
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Refine.memcpy_keyRel hcr f invoke j S env hs trivial
    · exact Refine.log_keyRel hcr f invoke j S env hs trivial
    · exact Refine.memmove_keyRel hcr f invoke j S env hs trivial
    · exact Refine.memset_keyRel hcr f invoke j S env hs trivial
    · exact Refine.memcmp_host hcr hal f invoke env hs hS
    · exact Refine.log64_keyRel f invoke j S env hs trivial
    · exact Refine.logComputeUnits_keyRel f invoke j S env hs trivial
    · exact Refine.logPubkey_keyRel hcr f invoke j S env hs trivial
    · exact Refine.stackHeight_keyRel f invoke j S env hs hh
  revert h
  cases solanaBuiltinSyscallHandler c key j with
  | halt x _ => intro h; cases x <;> first | exact h | trivial
  | cont j' =>
    rintro ⟨S', env', hx, rfl, hrel, -⟩
    exact ⟨S', hx, hrel, caller_layout hv hk hx⟩

/-! ## The word machine's side -/

/-- `builtinSys` on the syscalls a caller computes for itself. -/
def callerBase (cfg : SbpfWordSem.Cfg) (sc : SbpfWordSem.SysCfg) (ro : SbpfWordSem.Bytes) : SbpfWordSem.Sys :=
  fun h s => if UInt32.ofBitVec h ∈ callerKeys then SbpfWordSem.builtinSys cfg sc ro h s else none

theorem caller_sysRel {cfg : SbpfWordSem.Cfg} {ro : SbpfWordSem.Bytes} {sc : SbpfWordSem.SysCfg}
    {c : Trjitt.SvmSyscalls.SyscallCfg} (hok : CfgOk cfg) (hgaps : c.vm.enableStackFrameGaps = cfg.gaps)
    (hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize) (hsc : SysCfgRel sc c) :
    SysRel cfg ro (callerBase cfg sc ro) (callerHandler c) := by
  intro h s s' j hrel hs
  unfold callerBase at hs
  split at hs
  case isFalse => cases hs
  rename_i hk
  obtain ⟨j', e, hr⟩ := SbpfZkExec.builtinSys_refines hok hgaps hframe hsc h s s' j hrel hs
  exact ⟨j', by unfold callerHandler Refine.restrict; rw [ite_eq_left hk, e], hr⟩

end SolanaLift.Cpi

#assert_std_axioms SolanaLift.Cpi.caller_baseRel SolanaLift.Cpi.caller_sysRel
