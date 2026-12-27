-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.Base
import SolanaLift.Cpi.Callee

/-!
# An instruction that invokes other programs, from its run and its callees

`invoking_refines`: a certified program is run by the word machine on the runtime's serialized input,
computing the memory and log syscalls and its stack height itself and taking its invocations from a tape of call records. If
the join accepts every record, in order, and every callee is `Discharged` (a System transfer, an admitted
circuit, or what the deployed bytecode does), then `Svm.bpfExecute` of the instruction, under the
runtime's own executor for what it invokes, has the outcome the run's end state gives.

`invoking_discharged` closes the recursion: such an instruction is itself a discharged callee.
-/

namespace SolanaLift.SbpfZkExec
open PanZk.Zkvm Trjitt Svm SolanaLift.Cpi
open SolanaLift.Refine (RuntimeCertificate wholeInput wholeRegion)

set_option autoImplicit false

/-- The word machine's run of an instruction, set against the runtime's: the program, its input and
configuration, the records of its invocations and what they left. -/
structure InvokingRun (env : ExecEnv) (free : Nat) {elf : ByteArray} (rc : RuntimeCertificate env.features elf)
    (t : TxnCtx) (instr : InstrInfo) (cu : Nat) (sr : Serialized) (cfg : SbpfWordSem.Cfg) (tape : List (SbpfWordSem.CallRecord × Callee))
    (last : InvokeCtx) (s' : SbpfWordSem.St) : Prop where
  /-- The runtime's input is one copied buffer. -/
  serialized : serializeParameters (SerializeCfg.ofFeatures env.features) t instr false = .ok sr
  input : sr.inputRegions t instr = #[wholeInput sr.buffer]
  regions : sr.regions = #[wholeRegion sr.buffer.size]
  small : sr.buffer.size < 2 ^ 32
  noVas : env.features.active .virtual_address_space_adjustments = false
  cu_lt : cu < 2 ^ 63
  heap : 32768 ≤ env.heapSize
  heapMax : env.heapSize ≤ Svm.heapMax
  budget : cfg.budget.toNat + heapCost env.heapSize = cu
  /-- The configuration is the program's. -/
  between : Between cfg rc.prog.cfg (rc.loaded.toProgram env.features).memCfg
  cfgRel : CfgRel cfg rc.prog
  run : ∃ (code : Word → Word) (sc : SbpfWordSem.SysCfg) (c : SvmSyscalls.SyscallCfg) (j : Sbpf.VmState)
      (L : Memory) (fuel : Nat),
    ProgOk cfg code rc.prog ∧ SysCfgRel sc c ∧ c.vm = rc.prog.cfg ∧ c.checkAligned = true ∧
    -- The depth it answers is the instruction's, and the input buffer is aligned on the host.
    c.stackHeight = t.stackHeight ∧ c.inputHostBase % 4 = 0 ∧
    (j = MainnetBench.scenarioVm rc.image rc.prog sr.buffer (Int64.ofInt (cfg.budget.toNat : Int))
        (UInt64.ofNat (if env.features.active .provide_instruction_data_offset_in_vm_r2 then
          sr.instrDataAddr else 0)) ∨
      j = Refine.fullRoVm rc sr.buffer (Int64.ofInt (cfg.budget.toNat : Int))
        (UInt64.ofNat (if env.features.active .provide_instruction_data_offset_in_vm_r2 then
          sr.instrDataAddr else 0))) ∧
    MemLayout cfg j.mem ∧ j.pc < 2 ^ 64 ∧
    Shape L (entryMemory rc.loaded env.heapSize sr.buffer t.resizeDelta) ∧
    joins L (rc.loaded.toProgram env.features).memCfg cfg.budget.toNat (entryCtx env t instr sr)
      (tape.map fun x => (x.1, x.2.answer)) = some last ∧
    SbpfWordSem.runRec cfg code (guestRo j.mem) isInvoke (callerBase cfg sc (guestRo j.mem)) fuel
      (initSt cfg.gaps j) (tape.map (·.1)) = some s'
  /-- What answers for each callee. -/
  callees : ∀ x ∈ tape, Discharged env free x.2

theorem invoking_refines {env : ExecEnv} {free : Nat} {elf : ByteArray} {rc : RuntimeCertificate env.features elf}
    {t : TxnCtx} {instr : InstrInfo} {cu : Nat} {sr : Serialized} {cfg : SbpfWordSem.Cfg}
    {tape : List (SbpfWordSem.CallRecord × Callee)} {last : InvokeCtx} {s' : SbpfWordSem.St}
    (r : InvokingRun env free rc t instr cu sr cfg tape last s') :
    bpfExecute (executeInstrN (free + 1) env) env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
      returned env.features sr.preLens instr cfg last.txn s' := by
  obtain ⟨code, sc, c, j, L, fuel, prog, hsc, hvm, hal, hheight, hhost, hj, hmem, hpc, hL, hjoin, run⟩ := r.run
  have hgaps : c.vm.enableStackFrameGaps = cfg.gaps := by rw [hvm]; exact r.between.gaps
  have hframe : c.vm.stackFrameSize = SbpfWordSem.frameSize := by rw [hvm]; exact r.between.frame
  have hcr : Refine.CfgRel c.vm (rc.loaded.toProgram env.features) := by rw [hvm]; exact rc.progRel.cfgRel
  -- There are no further input regions, so where they would lie does not matter.
  let c' : SvmSyscalls.SyscallCfg := { c with extHostBase := #[] }
  have hsc' : SysCfgRel sc c' := { hsc with }
  have host : Refine.HostAgrees c' L := by
    have e := fun d => dstHost_layout hL.input d
    refine ⟨by rw [e]; exact hhost.symm, fun k => ?_⟩
    rw [e]
    rfl
  have height : c'.stackHeight = t.stackHeight := hheight
  refine bpfExecute_of_tape _ env rc r.serialized r.input r.regions r.small r.noVas cu r.heap r.heapMax
    r.between r.cfgRel prog r.budget hj hmem hpc (caller_sysRel (c := c') r.between.ok hgaps hframe hsc')
    (height ▸ caller_baseRel (c := c') hcr hal r.noVas env.features _ host) (tape := tape.map fun x => (x.1, x.2.answer)) ?_ hL hjoin
    (by simpa [List.map_map, Function.comp_def] using run)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact ⟨(r.callees y hy).answers, (r.callees y hy).keeps⟩

/-- **The recursion closes**: an instruction whose run invokes discharged callees is a discharged callee of
whoever invoked it. -/
theorem invoking_discharged {env : ExecEnv} {free : Nat} {elf : ByteArray}
    {rc : RuntimeCertificate env.features elf} {t t₁ : TxnCtx} {instr : InstrInfo} {pk : Pubkey} {cu : Nat}
    {sr : Serialized} {cfg : SbpfWordSem.Cfg} {tape : List (SbpfWordSem.CallRecord × Callee)} {last : InvokeCtx}
    {s' : SbpfWordSem.St} (push : t.push instr = .ok t₁)
    (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none)
    (prog : t₁.programKey? instr = some pk) (plain : precompiles.contains pk = false)
    (dep : Refine.Deployed env t₁ instr elf)
    (r : InvokingRun env free rc { t₁ with returnData := {} } instr cu sr cfg tape last s')
    (ok : (returned env.features sr.preLens instr cfg last.txn s').result = .ok ())
    (stack : (returned env.features sr.preLens instr cfg last.txn s').txn.stack = t₁.stack)
    (lam : (returned env.features sr.preLens instr cfg last.txn s').txn.instrLamports instr = t.instrLamports instr) :
    let o := returned env.features sr.preLens instr cfg last.txn s'
    Discharged env (free + 1) ⟨t, instr, cu, { o with txn := { o.txn with stack := t.stack } }⟩ :=
  .bytecode rc push noSysvar prog plain dep (invoking_refines r) ok stack lam

end SolanaLift.SbpfZkExec

#assert_std_axioms SolanaLift.SbpfZkExec.invoking_refines SolanaLift.SbpfZkExec.invoking_discharged
