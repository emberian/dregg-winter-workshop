import SolanaLift.Refine.SyscallKeys
import SolanaLift.Refine.Execute
import SolanaLift.Path.Lift

/-!
# Runs that make memory and log syscalls reach `Svm.bpfExecute`

trjitt's handler for lifted paths is `memLogHandler c`: its built-in handler under the
syscall configuration `c` on the keys of `memLogKeys`, every other key stopping the
program. It meets the symbolic executor's assumption on the executor keys it keeps
(`sysOk_memLog`, `memLogSymKeys`), so `Sym.run_sound` applies to it for a context whose keys
are those (`sol_memcmp_`, which the executor also has a rule for, waits for its key relation),
and against the runtime's `Svm.syscallHandler`
it meets `HandlerRel` (`handlerRel_memLog`) whenever `c` translates slices as the runtime
does for the program (`CfgRel`, which the program certificate gives for
`SyscallCfg.ofProgram`): trjitt's slice helpers translate a v0 stack across its frame
gaps, so this holds for a stack of any length.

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

/-- trjitt's built-in handler under the configuration `c`, on `memLogKeys`. -/
def memLogHandler (c : SyscallCfg) : SyscallHandler :=
  restrict memLogKeys (solanaBuiltinSyscallHandler c)

/-- The executor's syscall keys whose runtime bodies are proved to match trjitt's
    (`sol_memcmp_` joins when a `memcmp_keyRel` exists). -/
def memLogSymKeys : List UInt32 := [SYS_SOL_MEMCPY, SYS_SOL_MEMMOVE, SYS_SOL_MEMSET, SYS_SOL_LOG]

/-- The symbolic executor's assumption holds of `memLogHandler` on `memLogSymKeys`. -/
theorem sysOk_memLog (c : SyscallCfg) :
    Decompile.Sym.SysOkOn memLogSymKeys c.vm (memLogHandler c) :=
  sysOk_restrict (Decompile.Sym.sys_ok_builtin_on _ c) (by
    intro k hk
    simp only [memLogSymKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [memLogKeys])

theorem keyRel_memLog {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p)
    (hv : p.vasAdjust = false) (f : Svm.FeatureSet) (invoke : Svm.Invoker) (key : UInt32) :
    KeyRel p Eq key (memLogHandler c) (Svm.syscallHandler f p.memCfg invoke) := by
  refine keyRel_restrict (fun k hk => ?_) key
  simp only [memLogKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact memcpy_keyRel hcr hv f invoke
  · exact log_keyRel hcr f invoke
  · exact memmove_keyRel hcr hv f invoke
  · exact memset_keyRel hcr hv f invoke
  · exact log64_keyRel f invoke
  · exact logComputeUnits_keyRel f invoke
  · exact logPubkey_keyRel hcr f invoke

/-- **The handlers agree** (`HandlerRel`) for every program without account
    growth on stores, every configuration translating slices as the runtime
    does for it, every feature set, invoker and context `ctx`, which the
    runtime's handler leaves as it was. -/
theorem handlerRel_memLog {p : Svm.Program} {c : SyscallCfg} (hcr : CfgRel c.vm p)
    (hv : p.vasAdjust = false) (f : Svm.FeatureSet) (invoke : Svm.Invoker) (ctx : Svm.InvokeCtx) :
    HandlerRel p (· = ctx) (memLogHandler c) (Svm.syscallHandler f p.memCfg invoke) :=
  handlerRel_of_keyRel (keyRel_memLog hcr hv f invoke) (fun _ _ ha hb => hb ▸ ha)

/-- **A lifted run with memory and log syscalls is a completed `Svm.run`.**
    From related states, a trjitt run under `memLogHandler` of the program's own
    configuration that halts with `.ok` is a run of the runtime's interpreter under
    its own syscall handler that completes with the context `ctx` unchanged, in a
    related state, with the account-growth total kept.

    Who discharges the hypotheses: `hp` is the program certificate's
    (`RuntimeCertificate.progRel`); `hv` the feature set (the copy and set keys are proved for a
    runtime without `virtual_address_space_adjustments`); `hs` the start state (`start_rel`);
    `hr` the lifted run (`Sym.run_sound` with `sysOk_memLog`, for a context whose keys are `memLogSymKeys`). -/
theorem run_memLog {prog : VerifiedProgram} {p : Svm.Program} (hp : ProgRel prog p)
    (hv : p.vasAdjust = false)
    (f : Svm.FeatureSet) (invoke : Svm.Invoker) (ctx : Svm.InvokeCtx) {fuel : Nat}
    {j out : VmState} {s : Svm.VmState} (hs : StateRel p j s)
    (hr : runFuel prog (memLogHandler (.ofProgram prog)) fuel j = .halt .ok out) :
    ∃ s', Svm.run p (Svm.syscallHandler f p.memCfg invoke) s ctx = .exit s' ctx ∧
      StateRel p out s' ∧ s'.mem.resizeDelta = s.mem.resizeDelta := by
  obtain ⟨s', c', hrun, hc, hrel, hres⟩ :=
    run_keyRel hp (keyRel_memLog (c := .ofProgram prog) hp.cfgRel hv f invoke) (I := (· = ctx))
      (fun _ _ ha hb => hb ▸ ha) hs rfl hr
  subst hc
  exact ⟨s', hrun, hrel, hres⟩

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
    `budget` the invocation's budget; `run` the path (`Sym.run_sound` with `sysOk_memLog` on a context with keys `memLogSymKeys`, whose final expressions
    evaluate to 0 in `r0` and to `B'` on the input); `back` the read-back
    (`deserialize_frame`); `hvas` the feature set: the single copied buffer is the runtime's
    input only without `virtual_address_space_adjustments`. -/
theorem bpfExecute_of_path (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) {t : Svm.TxnCtx} {instr : Svm.InstrInfo}
    {sr : Svm.Serialized}
    (ok : Svm.serializeParameters (Svm.SerializeCfg.ofFeatures env.features) t instr false = .ok sr)
    (input : sr.inputRegions t instr = #[wholeInput sr.buffer])
    (regions : sr.regions = #[wholeRegion sr.buffer.size]) (small : sr.buffer.size < 2 ^ 32)
    (cu N : Nat) (hcu : cu < 2 ^ 63) (heap : 32768 ≤ env.heapSize)
    (heapMax : env.heapSize ≤ Svm.heapMax) (budget : Svm.heapCost env.heapSize + N ≤ cu)
    {B' : ByteArray} {t' : Svm.TxnCtx} (size : B'.size = sr.buffer.size)
    (run : ∀ r2 : UInt64, ∃ out : VmState, ∃ k : Nat, (∀ F, runFuel rc.prog (memLogHandler (.ofProgram rc.prog)) (k + F)
        (MainnetBench.scenarioVm rc.image rc.prog sr.buffer
          (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)) r2) = .halt .ok out) ∧
      out.regs[0]! = 0 ∧
      out.cu.toInt = (Int64.ofInt ((cu - Svm.heapCost env.heapSize : Nat) : Int)).toInt - N ∧
      out.mem.input.data.size = B'.size ∧
      ∀ i, i < B'.size → out.mem.input.data.get! i = B'.get! i)
    (back : Svm.deserializeParameters (Svm.SerializeCfg.ofFeatures env.features) t instr false
      sr.preLens B' = (.ok (), t'))
    (hvas : (Svm.SerializeCfg.ofFeatures env.features).vasAdjust = false) :
    Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
      ⟨t', cu - Svm.heapCost env.heapSize - N, .ok ()⟩ := by
  refine (bpfExecute_of_runWith invoke env rc (keyRel_memLog (c := .ofProgram rc.prog) rc.progRel.cfgRel hvas env.features invoke)
    ok input regions small cu N hcu heap heapMax budget 0 size ?_ (fun _ => back)).trans (ite_eq_left rfl)
  obtain ⟨out, k, hk, r0, left, hsz, hbytes⟩ := run _
  exact ⟨out, k + 0, hk 0, r0, cu_sub (by omega) (by omega) left,
    ba_ext hsz (fun i hi => hbytes i (by omega))⟩

end SolanaLift.Refine
