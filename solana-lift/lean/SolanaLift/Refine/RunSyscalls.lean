import SolanaLift.Refine.SyscallKeys
import SolanaLift.Refine.Execute
import SolanaLift.Path.Lift

/-!
# Runs that make memory and log syscalls reach `Svm.bpfExecute`

trjitt's handler for lifted paths is `memLogHandler`: its built-in handler on
the keys of `memLogKeys`, every other key stopping the program. It meets the
symbolic executor's assumption (`sysOk_memLog`), so `SolanaLift.Path.path_run`
applies to it.

Against the runtime's `Svm.syscallHandler` the handler that meets
`HandlerRel` is `memLogRel p` (`handlerRel_memLog`): the same, gated
(`gate`) so that on a gapped stack it continues only from states whose stack
is one 4 KiB frame long, where trjitt's slice helpers translate the stack as
the runtime does. A run under `memLogHandler` from such a state is a run under
`memLogRel p` (`runFuel_memLogRel`); trjitt's harness gives a program a stack
of one frame exactly when it has no internal calls (`entryStackSize`).

* `run_memLog`: a trjitt run under `memLogHandler` that halts with `.ok` is a
  completed `Svm.run` under the runtime's handler, with the context unchanged,
  a related end state and the account-growth total kept.
* `bpfExecute_of_path`: `Svm.bpfExecute` of a certified program whose lifted
  path makes these syscalls, with the run hypothesis in the form `path_run`
  concludes.
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf Trjitt.SvmSyscalls

set_option autoImplicit false

/-- The syscalls whose runtime bodies are proved to match trjitt's. -/
def memLogKeys : List UInt32 :=
  [SYS_SOL_MEMCPY, SYS_SOL_LOG, SYS_SOL_MEMMOVE, SYS_SOL_MEMSET, SYS_SOL_LOG_64,
    SYS_SOL_LOG_COMPUTE_UNITS, SYS_SOL_LOG_PUBKEY]

/-- trjitt's built-in handler on `memLogKeys`. -/
def memLogHandler : SyscallHandler := restrict memLogKeys solanaBuiltinSyscallHandler

/-- The symbolic executor's assumption holds of `memLogHandler`. -/
theorem sysOk_memLog : Decompile.Sym.SysOk memLogHandler :=
  sysOk_restrict Decompile.Sym.sys_ok_builtin (by decide) (by decide)

/-- `memLogHandler`, gated by the stack layout of program `p`. -/
def memLogRel (p : Svm.Program) : SyscallHandler :=
  restrict memLogKeys (gate p.stackGaps solanaBuiltinSyscallHandler)

theorem keyRel_memLog {p : Svm.Program} (hv : p.vasAdjust = false) (f : Svm.FeatureSet)
    (invoke : Svm.Invoker) (key : UInt32) :
    KeyRel p Eq key (memLogRel p) (Svm.syscallHandler f p.memCfg invoke) := by
  refine keyRel_restrict (fun k hk => ?_) key
  simp only [memLogKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
  have weak {k : UInt32} (h : KeyRel p Eq k solanaBuiltinSyscallHandler
      (Svm.syscallHandler f p.memCfg invoke)) :
      KeyRelOn (fun j _ => StackLow p j) p Eq k solanaBuiltinSyscallHandler (Svm.syscallHandler f p.memCfg invoke) :=
    fun j s env hs _ => h j s env hs trivial
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact keyRel_gate (memcpy_keyRel hv f invoke)
  · exact keyRel_gate (log_keyRel f invoke)
  · exact keyRel_gate (memmove_keyRel hv f invoke)
  · exact keyRel_gate (memset_keyRel hv f invoke)
  · exact keyRel_gate (weak (log64_keyRel f invoke))
  · exact keyRel_gate (weak (logComputeUnits_keyRel f invoke))
  · exact keyRel_gate (logPubkey_keyRel f invoke)

/-- **The handlers agree** (`HandlerRel`) for every program without account
    growth on stores, every feature set, invoker and context `c`, which the
    runtime's handler leaves as it was. -/
theorem handlerRel_memLog {p : Svm.Program} (hv : p.vasAdjust = false) (f : Svm.FeatureSet)
    (invoke : Svm.Invoker) (c : Svm.InvokeCtx) :
    HandlerRel p (· = c) (memLogRel p) (Svm.syscallHandler f p.memCfg invoke) :=
  handlerRel_of_keyRel (keyRel_memLog hv f invoke) (fun _ _ ha hb => hb ▸ ha)

/-- trjitt's built-in handler keeps the stack's length. -/
theorem memLog_stack (key : UInt32) (t t' : VmState) (h : memLogHandler key t = .cont t') :
    t'.mem.stack.data.size = t.mem.stack.data.size := by
  unfold memLogHandler restrict at h
  split at h
  · exact (solanaBuiltin_invariants key t t' h).1.2.1.symm
  · cases h

/-- **A run under `memLogHandler` is a run under `memLogRel p`** from a state
    whose stack is one frame long, or for a program without stack gaps. -/
theorem runFuel_memLogRel {prog : VerifiedProgram} {p : Svm.Program} {fuel : Nat} {j out : VmState}
    {c : ExitCode} (hlow : StackLow p j) (h : runFuel prog memLogHandler fuel j = .halt c out) :
    runFuel prog (memLogRel p) fuel j = .halt c out :=
  runFuel_transfer (N := j.mem.stack.data.size) memLog_stack
    (fun key t ht => by
      unfold memLogRel memLogHandler restrict gate
      split
      · rw [ite_eq_left (by rw [ht]; exact hlow)]
      · rfl)
    fuel j c out rfl h

/-- **A lifted run with memory and log syscalls is a completed `Svm.run`.**
    From related states, a trjitt run under `memLogHandler` that halts with
    `.ok` is a run of the runtime's interpreter under its own syscall handler
    that completes with the context `c` unchanged, in a related state, with
    the account-growth total kept.

    Who discharges the hypotheses: `hp` is the program certificate's
    (`RuntimeCertificate.progRel`); `hs` the start state (`start_rel`);
    `hlow` the program's layout (no stack gaps, or no internal calls, see
    `scenarioVm_stack`); `hr` the lifted run (`SolanaLift.Path.path_run`
    with `sysOk_memLog`). -/
theorem run_memLog {prog : VerifiedProgram} {p : Svm.Program} (hp : ProgRel prog p)
    (f : Svm.FeatureSet) (invoke : Svm.Invoker) (c : Svm.InvokeCtx) {fuel : Nat}
    {j out : VmState} {s : Svm.VmState} (hs : StateRel p j s) (hlow : StackLow p j)
    (hr : runFuel prog memLogHandler fuel j = .halt .ok out) :
    ∃ s', Svm.run p (Svm.syscallHandler f p.memCfg invoke) s c = .exit s' c ∧ StateRel p out s' ∧
      s'.mem.resizeDelta = s.mem.resizeDelta := by
  obtain ⟨s', c', hrun, hc, hrel, hres⟩ :=
    run_keyRel hp (keyRel_memLog hp.vas f invoke) (I := (· = c)) (fun _ _ ha hb => hb ▸ ha) hs rfl
      (runFuel_memLogRel hlow hr)
  subst hc
  exact ⟨s', hrun, hrel, hres⟩

/-- The stack `scenarioVm` gives a program is `entryStackSize` long: one
    4 KiB frame exactly when the program has no internal calls. -/
theorem scenarioVm_stack (loaded : LoadedElf) (prog : VerifiedProgram) (b : ByteArray) (cu : Int64)
    (r2 : UInt64) :
    (MainnetBench.scenarioVm loaded prog b cu r2).mem.stack.data.size =
      Path.entryStackSize loaded prog := by
  simp only [MainnetBench.scenarioVm, Path.entryStackSize]
  exact zeroByteArray_size _

/-- The meter after `N` units, read through trjitt's signed counter. -/
theorem cu_sub {c N : Nat} {x : Int64} (hc : c < 2 ^ 63) (hN : N ≤ c)
    (h : x.toInt = (Int64.ofInt (c : Int)).toInt - N) :
    x = Int64.ofInt (c : Int) - OfNat.ofNat N := by
  apply Int64.toInt_inj.mp
  rw [h, Int64.toInt_sub, Int64.toInt_ofInt, Int64.toInt_ofNat,
    Int.bmod_eq_of_le (n := (c : Int)) (by simp) (by simp [Int64.size]; omega),
    Int.bmod_eq_of_le (n := (N : Int)) (by simp) (by simp [Int64.size]; omega),
    Int.bmod_eq_of_le (by simp; omega) (by simp; omega)]

set_option maxHeartbeats 1000000 in
/-- **`Svm.bpfExecute` of a certified program whose lifted path makes memory
    and log syscalls.** As `bpfExecute_of_run`, with the run under
    `memLogHandler` and stated as `SolanaLift.Path.path_run` concludes it:
    for every instruction-data address, from some fuel `k` on the run halts
    with `.ok` in a state with `r0 = 0`, `N` units spent and the input region
    holding `B'`.

    Who discharges the hypotheses: `ok`, `input`, `regions`, `small` the
    serialized layout (`serialize_legacy`); `hcu`, `heap`, `heapMax`,
    `budget` the invocation's budget; `hlow` the program (sBPF v0 has stack
    gaps, so it is a program without internal calls, `entryStackSize = 4096`);
    `run` the path (`path_run` with `sysOk_memLog`, whose final expressions
    evaluate to 0 in `r0` and to `B'` on the input); `back` the read-back
    (`deserialize_frame`). -/
theorem bpfExecute_of_path (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) {t : Svm.TxnCtx} {instr : Svm.InstrInfo}
    {sr : Svm.Serialized}
    (ok : Svm.serializeParameters (Svm.SerializeCfg.ofFeatures env.features) t instr false = .ok sr)
    (input : sr.inputRegions t instr = #[wholeInput sr.buffer])
    (regions : sr.regions = #[wholeRegion sr.buffer.size]) (small : sr.buffer.size < 2 ^ 32)
    (cu N : Nat) (hcu : cu < 2 ^ 63) (heap : 32768 ≤ env.heapSize)
    (heapMax : env.heapSize ≤ Svm.heapMax) (budget : Svm.heapCost env.heapSize + N ≤ cu)
    (hlow : (rc.loaded.toProgram env.features).stackGaps = false ∨
      Path.entryStackSize rc.image rc.prog ≤ 4096)
    {B' : ByteArray} {t' : Svm.TxnCtx} (size : B'.size = sr.buffer.size)
    (run : ∀ r2 : UInt64, ∃ out : VmState, ∃ k : Nat, (∀ F, runFuel rc.prog memLogHandler (k + F)
        (MainnetBench.scenarioVm rc.image rc.prog sr.buffer
          (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)) r2) = .halt .ok out) ∧
      out.regs[0]! = 0 ∧
      out.cu.toInt = (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)).toInt - N ∧
      out.mem.input.data.size = B'.size ∧
      ∀ i, i < B'.size → out.mem.input.data.get! i = B'.get! i)
    (back : Svm.deserializeParameters (Svm.SerializeCfg.ofFeatures env.features) t instr false
      sr.preLens B' = (.ok (), t')) :
    Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
      ⟨t', cu - Svm.heapCost env.heapSize - N, .ok ()⟩ := by
  refine (bpfExecute_of_runWith invoke env rc (keyRel_memLog rc.progRel.vas env.features invoke)
    ok input regions small cu N hcu heap heapMax budget 0 size ?_ (fun _ => back)).trans (ite_eq_left rfl)
  obtain ⟨out, k, hk, r0, left, hsz, hbytes⟩ := run _
  refine ⟨out, k + 0, runFuel_memLogRel ?_ (hk 0), r0, cu_sub (by omega) (by omega) left,
    ba_ext hsz (fun i hi => hbytes i (by omega))⟩
  unfold StackLow
  rw [scenarioVm_stack]
  exact hlow

end SolanaLift.Refine
