-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.Run
import SolanaLift.SbpfZkExec.Init
import SolanaLift.Refine.Execute

/-!
# An instruction executed by a run of the word machine

`bpfExecute_of_tape`: for a certified program on the runtime's serialized input, a run of the word
machine from the runtime's entry state, with its own invocations joined, is `Svm.bpfExecute` of the
instruction: the units, and the accounts read back from the input bytes the run left, or the program's
error code. It is what the caller of an invocation needs of a callee, and what the transaction needs of
the caller.
-/

namespace SolanaLift.Cpi
open PanZk.Zkvm Trjitt Svm
open SolanaLift.SbpfZkExec (StRel CfgOk ProgOk SysRel MemLayout initSt guestRo ofByteList)
open SolanaLift.Refine (RuntimeCertificate wholeInput wholeRegion)

set_option autoImplicit false

/-- The input bytes a run left. -/
def inputOf (cfg : SbpfWordSem.Cfg) (s : SbpfWordSem.St) : ByteArray :=
  ofByteList (SbpfWordSem.readBytes s.mem SbpfWordSem.inputBase cfg.inputLen.toNat)

/-- What the runtime makes of the state `s` a program returned in, on the accounts `t`. -/
def returned (f : FeatureSet) (preLens : Array Nat) (instr : InstrInfo) (cfg : SbpfWordSem.Cfg) (t : TxnCtx)
    (s : SbpfWordSem.St) : InstrOutcome :=
  let cu := cfg.budget.toNat - s.cu.toNat
  if s.regs 0 = 0#64 then
    let r := deserializeParameters (SerializeCfg.ofFeatures f) t instr false preLens (inputOf cfg s)
    { txn := r.2, cu, result := .ofExcept r.1 }
  else { txn := t, cu, result := .fail (programError (s.regs 0).toNat) }

/-- The runtime's memory when a program starts on a copied input. -/
def entryMemory (l : Elf.Loaded) (heapSize : Nat) (input : ByteArray) (resize : Int) : Memory where
  rodata := l.image.extract 0 l.rodataSz
  stack := Bytes.zeros stackMax
  heap := Bytes.zeros heapSize
  input := #[wholeInput input]
  resizeDelta := resize

def entryCtx (env : ExecEnv) (t : TxnCtx) (instr : InstrInfo) (sr : Serialized) : InvokeCtx where
  features := env.features
  txn := t
  instr := instr
  isDeprecated := false
  sysvars := env.sysvars
  epochStakes := env.epochStakes
  accMetas := sr.metas
  regions := sr.regions

theorem inputOf_eq {cfg : SbpfWordSem.Cfg} {ro : SbpfWordSem.Bytes} {p : Program} {s : SbpfWordSem.St}
    {j : Sbpf.VmState} {S : Svm.VmState} (h1 : StRel cfg ro s j) (h2 : Refine.StateRel p j S)
    (h0 : 0 < S.mem.input.size) : S.mem.input[0].data = inputOf cfg s := by
  have hd : j.mem.input.data = S.mem.input[0].data := (h2.mem.input 0 h0).data
  rw [← hd]
  have sz : (inputOf cfg s).size = cfg.inputLen.toNat := by
    show ((SbpfWordSem.readBytes _ _ _).map UInt8.ofBitVec).toArray.size = _
    simp [SbpfWordSem.readBytes]
  refine ba_ext (by rw [sz, h1.mem.input_size]) fun i hi => ?_
  have hi' : i < cfg.inputLen.toNat := by rw [← h1.mem.input_size]; exact hi
  apply UInt8.toBitVec_inj.mp
  rw [h1.mem.input_bytes i hi, ba_get _ _ (by rw [sz]; exact hi')]
  simp [inputOf, ofByteList, ByteArray.getElem_eq_getElem_data, SbpfWordSem.readBytes]

set_option maxHeartbeats 1000000 in
theorem bpfExecute_of_tape (invoke : Invoker) (env : ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) {t : TxnCtx} {instr : InstrInfo} {sr : Serialized}
    (ok : serializeParameters (SerializeCfg.ofFeatures env.features) t instr false = .ok sr)
    (input : sr.inputRegions t instr = #[wholeInput sr.buffer])
    (regions : sr.regions = #[wholeRegion sr.buffer.size]) (small : sr.buffer.size < 2 ^ 32)
    (hvas : env.features.active .virtual_address_space_adjustments = false)
    (cu : Nat) (heap : 32768 ≤ env.heapSize) (heapMax : env.heapSize ≤ Svm.heapMax)
    {cfg : SbpfWordSem.Cfg} {code : SbpfWordSem.Word → SbpfWordSem.Word} {base : SbpfWordSem.Sys}
    {tsys : Sbpf.SyscallHandler}
    (hb : Between cfg rc.prog.cfg (rc.loaded.toProgram env.features).memCfg)
    (hcfg : SbpfZkExec.CfgRel cfg rc.prog) (hprog : ProgOk cfg code rc.prog)
    (budget : cfg.budget.toNat + heapCost env.heapSize = cu) {j : Sbpf.VmState}
    (hj : j = MainnetBench.scenarioVm rc.image rc.prog sr.buffer (Int64.ofInt (cfg.budget.toNat : Int))
        (UInt64.ofNat (if env.features.active .provide_instruction_data_offset_in_vm_r2 then
          sr.instrDataAddr else 0)) ∨
      j = Refine.fullRoVm rc sr.buffer (Int64.ofInt (cfg.budget.toNat : Int))
        (UInt64.ofNat (if env.features.active .provide_instruction_data_offset_in_vm_r2 then
          sr.instrDataAddr else 0)))
    (hmem : MemLayout cfg j.mem) (hpc : j.pc < 2 ^ 64) (hsys : SysRel cfg (guestRo j.mem) base tsys)
    {L : Memory}
    (hbase : BaseRel L t.stackHeight (rc.loaded.toProgram env.features) tsys
      (syscallHandler env.features (rc.loaded.toProgram env.features).memCfg invoke))
    {tape : List (SbpfWordSem.CallRecord × Invoker)} (hans : ∀ x ∈ tape, Sim.Answers x.2 invoke ∧ KeepsStack x.2)
    (hL : Shape L (entryMemory rc.loaded env.heapSize sr.buffer t.resizeDelta)) {env' : InvokeCtx}
    (hjoin : joins L (rc.loaded.toProgram env.features).memCfg cfg.budget.toNat (entryCtx env t instr sr) tape =
      some env') {fuel : Nat} {s' : SbpfWordSem.St}
    (run : SbpfWordSem.runRec cfg code (guestRo j.mem) isInvoke base fuel (initSt cfg.gaps j) (tape.map (·.1)) =
      some s') :
    bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
      returned env.features sr.preLens instr cfg env'.txn s' := by
  have hbud := hb.ok.budget
  have start : Refine.StateRel (rc.loaded.toProgram env.features) j
      ((rc.loaded.toProgram env.features).initState cfg.budget.toNat
        { rodata := rc.loaded.image.extract 0 rc.loaded.rodataSz, stack := Svm.Bytes.zeros Svm.stackMax,
          heap := Svm.Bytes.zeros env.heapSize, input := #[wholeInput sr.buffer], resizeDelta := t.resizeDelta }
        (UInt64.ofNat (if env.features.active .provide_instruction_data_offset_in_vm_r2 then
          sr.instrDataAddr else 0))) := by
    rcases hj with rfl | rfl
    · exact Refine.start_rel rc cfg.budget.toNat hbud env.heapSize heap
        (by unfold Svm.heapMax at heapMax; omega) (wholeInput sr.buffer) sr.buffer rfl rfl rfl
        (Nat.le_refl _) small _ t.resizeDelta
    · exact Refine.start_rel_fullRo rc cfg.budget.toNat hbud env.heapSize heap
        (by unfold Svm.heapMax at heapMax; omega) (wholeInput sr.buffer) sr.buffer rfl rfl rfl
        (Nat.le_refl _) small _ t.resizeDelta
  have w0 : StRel cfg (guestRo j.mem) (initSt cfg.gaps j) j := by
    refine SbpfZkExec.initSt_rel hb.ok hmem (by rcases hj with rfl | rfl <;> rfl) hpc ?_ (by rcases hj with rfl | rfl <;> rfl)
    rcases hj with rfl | rfl <;> (
      show (Int64.ofInt _).toInt = _
      rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by simp [Int64.size]; omega)])
  obtain ⟨S', j', hrun, h1, h2, h3⟩ := runRec_refines hb hcfg hprog rc.progRel hvas hsys hbase w0 start
    (env := entryCtx env t instr sr) rfl hans rfl hL hjoin run
  -- The run's end, in the runtime's terms.
  obtain ⟨h0, -⟩ := Refine.input_first h2.mem
  have hbuf := inputOf_eq h1 h2 h0
  have hz : sr.regions.zip S'.mem.input = #[(wholeRegion sr.buffer.size, S'.mem.input[0])] := by
    rw [regions]; exact Refine.zip_singleton _ _ h0
  have pull : pullAccounts sr.regions instr env'.txn S'.mem = env'.txn := by
    rw [pull_flat (by rw [regions]; simp [flatRegions, wholeRegion]), ← h3.resize]
  have size : (inputOf cfg s').size = sr.buffer.size := by
    have e := (hL.input.symm.trans h3.input : _)
    have := congrArg (·[0]?) e
    simp only [entryMemory, Array.getElem?_map, Array.getElem?_eq_getElem h0] at this
    simp [meta_, wholeInput] at this
    rw [← hbuf, ← this.2.1]
  have after : sr.bufferAfter S'.mem.input = inputOf cfg s' := by
    unfold Serialized.bufferAfter
    rw [hz]
    simp only [wholeRegion]
    simp
    rw [hbuf, Refine.copySlice_full _ _ size.symm]
  have left : S'.cu = cfg.budget.toNat - s'.cu.toNat := cu_of h1 h2
  have status : (S'.getReg 0).toNat = (s'.regs 0).toNat := StRel.at_reg h1 h2 0 (by decide)
  have h1' : ¬ heapCost env.heapSize > cu := by omega
  have h2' : ¬ env.heapSize > Svm.heapMax := by omega
  have hc : cu - heapCost env.heapSize = cfg.budget.toNat := by omega
  unfold entryCtx at hrun
  by_cases hs : s'.regs 0 = 0#64
  · have z : (S'.getReg 0).toNat = 0 := by rw [status, hs]; rfl
    simp only [bpfExecute, ok, pure_bind, Id.run, h1', h2', ite_false, input, hc, hrun, bpfReturn, pull, z,
      ne_eq, not_true_eq_false, after, left, returned, hs, ite_true]
    rfl
  · have z : ¬ (s'.regs 0).toNat = 0 := by
      intro e; exact hs (BitVec.eq_of_toNat_eq e)
    simp only [bpfExecute, ok, pure_bind, Id.run, h1', h2', ite_false, input, hc, hrun, bpfReturn, pull, z,
      ne_eq, not_false_eq_true, ite_true, left, returned, hs, status]
    rfl

end SolanaLift.Cpi

#assert_std_axioms SolanaLift.Cpi.bpfExecute_of_tape
