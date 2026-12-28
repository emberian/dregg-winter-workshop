-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralSyscalls
import SolanaLift.SolanaSquaredSbpfGeneralRuntime
import SolanaLift.SolanaSquaredSbpfGeneralReceipt

/-!
# Sparse evidence to a Solana bank outcome

The loader, instruction, entry bytes, bank rent and budget are checked on
the input side. The conclusion computes all bytes given to deserialization
from the sparse columns. Deserialization errors remain observable.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open PanZk.Zkvm PanZk.Zkvm.SemBookWP Trjitt Svm SolanaLift.Cpi SolanaLift.SbpfZkExec
open SolanaLift.Refine (RuntimeCertificate wholeInput wholeRegion)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked IsComp headD50)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence (programNameSpec compToH)

set_option autoImplicit false

namespace Rent

theorem from_run {cfg : SbpfWordSem.Cfg} {code : Word → Word} {ro : SbpfWordSem.Bytes}
    {prog : Sbpf.VerifiedProgram} {p : Program} {base : SbpfWordSem.Sys} {sys : Sbpf.SyscallHandler}
    {h : SyscallHandler InvokeCtx} {ctx : InvokeCtx} {s out : SbpfWordSem.St}
    {j : Sbpf.VmState} {S : Svm.VmState} {fuel : Nat}
    (ok : CfgOk cfg) (cfgRel : SbpfZkExec.CfgRel cfg prog) (good : ProgOk cfg code prog)
    (hp : Refine.ProgRel prog p) (flat : p.vasAdjust = false)
    (rel : SysRel cfg ro base sys) (handles_ : Handles p ctx sys h S.mem)
    (start : StRel cfg ro s j) (st : Refine.StateRel p j S)
    (run : SbpfWordSem.run cfg code ro base fuel s = some out) :
    ∃ S' j', Svm.run p h S ctx = .exit S' ctx ∧ StRel cfg ro out j' ∧
      Refine.StateRel p j' S' ∧ Shape S.mem S'.mem := by
  obtain ⟨j', hr, hr'⟩ := SbpfZkExec.run_refines ok cfgRel good rel _ _ _ _ start run
  obtain ⟨S', exe, st', layout⟩ := run_go hp flat handles_ _ _ _ _ _ st (Shape.refl _) (Nat.le_refl _) hr
  exact ⟨S', j', exe, hr', st', layout.symm⟩

/-- Fixed-context version of Cpi.bpfExecute_of_tape. After replay, only
the ordinary small-step machine is needed. -/
theorem bpfExecute_of_run (invoke : Invoker) (env : ExecEnv) {elf : ByteArray}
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
    (hbase : Handles (rc.loaded.toProgram env.features) (entryCtx env t instr sr) tsys
      (syscallHandler env.features (rc.loaded.toProgram env.features).memCfg invoke)
      (entryMemory rc.loaded env.heapSize sr.buffer t.resizeDelta))
    {fuel : Nat} {s' : SbpfWordSem.St}
    (run : SbpfWordSem.run cfg code (guestRo j.mem) base fuel (initSt cfg.gaps j) = some s') :
    bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
      returned env.features sr.preLens instr cfg t s' := by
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
  obtain ⟨S', j', hrun, h1, h2, h3⟩ := from_run hb.ok hcfg hprog rc.progRel hvas hsys hbase w0 start run
  -- The run's end, in the runtime's terms.
  obtain ⟨h0, -⟩ := Refine.input_first h2.mem
  have hbuf := inputOf_eq h1 h2 h0
  have hz : sr.regions.zip S'.mem.input = #[(wholeRegion sr.buffer.size, S'.mem.input[0])] := by
    rw [regions]; exact Refine.zip_singleton _ _ h0
  have pull : pullAccounts sr.regions instr t S'.mem = t := by
    rw [pull_flat (by rw [regions]; simp [flatRegions, wholeRegion]), ← h3.resize]
    rfl
  have size : (inputOf cfg s').size = sr.buffer.size := by
    have e : (entryMemory rc.loaded env.heapSize sr.buffer t.resizeDelta).input.map meta_ =
        S'.mem.input.map meta_ := h3.input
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

end Rent

variable {env : ExecEnv} {t : TxnCtx} {instr : InstrInfo} {d : DeployedSparse env} {c : Call}

theorem Entry.executes_rent (e : Entry d c t instr) (bank : Rent.Bank env)
    (allowed : ∀ r ∈ c.tape, Rent.Allowed env r) (pf : (d.statement c).Proves) :
    Executes d c t instr := by
  obtain ⟨sr, ser⟩ := e.serialized
  have st := e.states ser
  obtain ⟨_, _, j, _, _, _, _, _, _, hj, hmem, hpc, hro, init, before, _⟩ := st.entry
  let cfg := (d.statement c).cfg 200000#64
  let sys := Rent.config env d.rc.prog
  let sc := sysCfgOf sys
  obtain ⟨fuel, s', run, zero, cu, after, rest⟩ := pf.2 200000#64 sc (guestRo j.mem)
    (guestBytes cfg.gaps j.mem) (initSt cfg.gaps j) e.units rfl rfl hro before
      ⟨init.r0, init.regs, init.pc, init.cu, init.frames, init.mem⟩
  have ends : Ends (d.statement c) (entryBytes env d.rc sr (d.statement c) 200000#64) s' := by
    refine ⟨zero, cu, after, ?_⟩
    unfold entryBytes
    rcases hj with rfl | rfl <;> exact rest
  have replay := Rent.nil_run (Rent.replay_run (prog := d.rc.prog) bank allowed run)
  have cache : Refine.SysvarCtx sys (entryCtx env t instr sr) :=
    ⟨Refine.find_tableOf env.sysvars, bank.coherent, rfl, rfl⟩
  have host : Refine.HostAgrees sys (entryMemory d.rc.loaded env.heapSize sr.buffer t.resizeDelta) :=
    ⟨rfl, fun _ => rfl⟩
  have hsys := Rent.sysRel (ro := guestRo j.mem) (c := sys) st.between.ok st.between.gaps
    st.between.frame (sysCfgOf_rel (fun _ => rfl))
  have hbase := Rent.handles (c := sys) d.rc.progRel.cfgRel rfl e.legacy.noVas bank.enabled
    cache e.height host (executeInstrN 1 env)
  have exe := Rent.bpfExecute_of_run (executeInstrN 1 env) env d.rc ser.ok ser.input ser.regions
    st.small e.legacy.noVas 200000 st.heap st.heapMax st.between st.cfgRel st.prog st.units
    hj hmem hpc hsys hbase replay
  exact ⟨sr, ser, exe.trans (returned_eq e ser ends)⟩

/-- No rent facts are needed when the tape is empty. -/
def TapeOk (env : ExecEnv) (c : Call) : Prop :=
  c.tape = [] ∨ Rent.Bank env ∧ ∀ r ∈ c.tape, Rent.Allowed env r

theorem Receipt.executes {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
    (r : Receipt H mem sponge c) (hs : IsComp H Q sponge)
    (named : headD50 (programNameSpec r.img) = d.name H) (e : Entry d c t instr)
    (tape : TapeOk env c) :
    Executes d c t instr ∨ d.NameClash H r.img ∨
      SbpfChipletSound.Clash (compToH H) sponge
        (SbpfSparseSound.sparseBlocks (d.statement c) (compToH H) SbpfChipletSound.zeroD) := by
  apply (r.proves d hs named).imp_left
  intro pf
  rcases tape with empty | ⟨bank, records⟩
  · exact e.executes empty pf
  · exact e.executes_rent bank records pf

#assert_std_axioms Rent.bpfExecute_of_run Entry.executes_rent Receipt.executes

end SolanaLift.SolanaSquared.SbpfGeneral
