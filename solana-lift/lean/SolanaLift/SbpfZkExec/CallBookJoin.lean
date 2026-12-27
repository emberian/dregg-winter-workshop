-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SbpfZkExec.CpiJoin
import PanZk.Zkvm.SbpfChipletSound.WholeBook
import PanZk.Zkvm.SbpfSparseSound.WholeBook
import PanZk.Zkvm.SbpfSysvarRecord

/-!
# A proved statement of the execution book is the runtime's execution

`PanZk.Zkvm.SbpfChipletSound.Stmt.Proves` is what an accepted proof of the execution book gives about its
statement: a run of the word machine, its invocations answered by the statement's call records. `StatesRun`
says the statement is that of an instruction of the runtime: the program's code and layout, the serialized
input, the entry registers, the joined records of its invocations, and that it asked for no sysvar (what a record of such a question is worth is
`PanZk.Zkvm.SbpfSysvarRecord`). `proved_invoking_refines`: then
`Svm.bpfExecute` of the instruction has the outcome the statement's result and touched words give.
`callBook_invoking_refines`: the same from an execution of the book with the statement's settled root.
`sparseCallBook_invoking_refines`: and from one of the book over the opened part of the program.
-/

namespace SolanaLift.SbpfZkExec
open PanZk.Zkvm PanZk.Zkvm.SbpfChipletSound Trjitt Svm SolanaLift.Cpi
open PanZk.Zkvm.SbpfSysvarRecord (isInvocation asksRuntime withRuntime runRec_asks)
open SolanaLift.Refine (RuntimeCertificate wholeInput wholeRegion)

set_option autoImplicit false

/-! ## The book's syscalls are the caller's own -/

/-- A run is a run under any syscalls that do at least as much. -/
theorem runRec_mono {cfg : SbpfWordSem.Cfg} {code : Word → Word} {ro : SbpfWordSem.Bytes} {rec : BitVec 32 → Bool}
    {base base' : SbpfWordSem.Sys} (hb : ∀ h s s', base h s = some s' → base' h s = some s') :
    ∀ (fuel : Nat) (s s' : SbpfWordSem.St) (tape : List SbpfWordSem.CallRecord),
      SbpfWordSem.runRec cfg code ro rec base fuel s tape = some s' →
      SbpfWordSem.runRec cfg code ro rec base' fuel s tape = some s'
  | 0, _, _, _, h => by cases h
  | n + 1, s, s', tape, h => by
    have sys : ∀ o k t t', SbpfWordSem.tapeSys cfg ro rec base o k t = some t' →
        SbpfWordSem.tapeSys cfg ro rec base' o k t = some t' := by
      intro o k t t' e
      unfold SbpfWordSem.tapeSys at e ⊢
      split at e
      · rename_i hr; rw [ite_eq_left hr]; exact e
      · rename_i hr; rw [ite_eq_right hr]; exact hb _ _ _ e
    have step : ∀ out, SbpfWordSem.step cfg code ro (SbpfWordSem.tapeSys cfg ro rec base tape.head?) s = some out →
        SbpfWordSem.step cfg code ro (SbpfWordSem.tapeSys cfg ro rec base' tape.head?) s = some out := by
      intro out e
      unfold SbpfWordSem.step at e ⊢
      split at e
      case isFalse => cases e
      rename_i hc
      rw [ite_eq_left hc]
      obtain ⟨i, hd, hx⟩ := Option.bind_eq_some_iff.mp e
      rw [hd]
      show SbpfWordSem.exec cfg ro _ i s = some out
      cases i with
      | callSyscall k =>
        obtain ⟨t, h1, h2⟩ := Option.map_eq_some_iff.mp hx
        exact Option.map_eq_some_iff.mpr ⟨t, sys _ _ _ _ h1, h2⟩
      | _ => exact hx
    unfold SbpfWordSem.runRec at h ⊢
    cases hst : SbpfWordSem.step cfg code ro (SbpfWordSem.tapeSys cfg ro rec base tape.head?) s with
    | none => rw [hst] at h; cases h
    | some out =>
      rw [hst] at h
      rw [step _ hst]
      cases out with
      | cont t => exact runRec_mono hb n _ _ _ h
      | exit t => exact h

theorem isInvocation_eq : isInvocation = isInvoke := by
  funext h
  unfold isInvocation isInvoke abiOf
  by_cases h1 : h = 0xa22b9c85#32
  · simp [h1]
  · by_cases h2 : h = 0xd7449092#32 <;> simp [h1, h2]

/-- The syscalls the book serves are among those a caller computes for itself. -/
theorem served_caller {cfg : SbpfWordSem.Cfg} {sc : SbpfWordSem.SysCfg} {ro : SbpfWordSem.Bytes} {h : BitVec 32}
    {s s' : SbpfWordSem.St} (e : servedSys cfg sc ro h s = some s') : callerBase cfg sc ro h s = some s' := by
  unfold servedSys at e
  split at e
  case isFalse => cases e
  rename_i hv
  have hk : UInt32.ofBitVec h ∈ callerKeys := by
    unfold Served at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold callerBase
  rw [ite_eq_left hk, e]

/-- A run that asks for no sysvar is one with records of its invocations. -/
theorem runRec_invokes {cfg : SbpfWordSem.Cfg} {code : Word → Word} {sc : SbpfWordSem.SysCfg} {ro : SbpfWordSem.Bytes} {fuel : Nat} {s s' : SbpfWordSem.St}
    {tape : List SbpfWordSem.CallRecord} (only : ∀ r ∈ tape, isInvocation r.hash = true)
    (h : SbpfWordSem.runRec cfg code ro isRecorded (servedSys cfg sc ro) fuel s tape = some s') :
    SbpfWordSem.runRec cfg code ro isInvoke (callerBase cfg sc ro) fuel s tape = some s' := by
  have h := runRec_asks (ask := fun _ _ => none) fuel s s' tape (fun r m => .inl (only r m)) h
  rw [List.filter_eq_self.2 only, isInvocation_eq] at h
  refine runRec_mono (fun k t t' e => ?_) _ _ _ _ h
  unfold withRuntime at e
  split at e
  · cases e
  · exact served_caller e

/-! ## The weld -/

/-- `st`, under the compute budget `budget`, is the statement of an instruction's run: the runtime's side as
in `InvokingRun`, with the statement in place of the run. -/
structure StatesRun (env : ExecEnv) (free : Nat) {elf : ByteArray} (rc : RuntimeCertificate env.features elf)
    (t : TxnCtx) (instr : InstrInfo) (cu : Nat) (sr : Serialized) (st : Stmt) (budget : Word)
    (tape : List (SbpfWordSem.CallRecord × Callee)) (last : InvokeCtx) : Prop where
  /-- The runtime's input is one copied buffer. -/
  serialized : serializeParameters (SerializeCfg.ofFeatures env.features) t instr false = .ok sr
  input : sr.inputRegions t instr = #[wholeInput sr.buffer]
  regions : sr.regions = #[wholeRegion sr.buffer.size]
  small : sr.buffer.size < 2 ^ 32
  noVas : env.features.active .virtual_address_space_adjustments = false
  cu_lt : cu < 2 ^ 63
  heap : 32768 ≤ env.heapSize
  heapMax : env.heapSize ≤ Svm.heapMax
  units : budget.toNat + heapCost env.heapSize = cu
  /-- The units the statement names are within the budget. -/
  covers : st.cuUsed.toNat ≤ budget.toNat
  /-- The statement's layout is the program's. -/
  between : Between (st.cfg budget) rc.prog.cfg (rc.loaded.toProgram env.features).memCfg
  cfgRel : CfgRel (st.cfg budget) rc.prog
  /-- Its code is the program's. -/
  prog : ProgOk (st.cfg budget) st.codeWord rc.prog
  /-- Its invocation depth is the instruction's. -/
  height : st.height = t.stackHeight.toUInt64.toBitVec
  /-- Its entry state is the runtime's, its touched words those of the entry memory, its records the tape's. -/
  entry : ∃ (sc : SbpfWordSem.SysCfg) (c : SvmSyscalls.SyscallCfg) (j : Sbpf.VmState) (L : Memory),
    SysCfgRel sc c ∧ c.vm = rc.prog.cfg ∧ c.checkAligned = true ∧ c.stackHeight = t.stackHeight ∧
    c.inputHostBase % 4 = 0 ∧
    (j = MainnetBench.scenarioVm rc.image rc.prog sr.buffer (Int64.ofInt (budget.toNat : Int))
        (UInt64.ofNat (if env.features.active .provide_instruction_data_offset_in_vm_r2 then
          sr.instrDataAddr else 0)) ∨
      j = Refine.fullRoVm rc sr.buffer (Int64.ofInt (budget.toNat : Int))
        (UInt64.ofNat (if env.features.active .provide_instruction_data_offset_in_vm_r2 then
          sr.instrDataAddr else 0))) ∧
    MemLayout (st.cfg budget) j.mem ∧ j.pc < 2 ^ 64 ∧ st.RoIs (guestRo j.mem) ∧
    st.Starts (guestBytes st.gaps j.mem) (initSt st.gaps j) ∧
    (∀ w ∈ st.dict, HasWord st.inputLen (guestBytes st.gaps j.mem) w.addr w.before) ∧
    Shape L (entryMemory rc.loaded env.heapSize sr.buffer t.resizeDelta) ∧
    joins L (rc.loaded.toProgram env.features).memCfg budget.toNat (entryCtx env t instr sr)
      (tape.map fun x => (x.1, x.2.answer)) = some last
  records : st.tape = tape.map (·.1)
  /-- All of them invocations. -/
  invokes : ∀ r ∈ st.tape, isInvocation r.hash = true
  /-- What answers for each callee. -/
  callees : ∀ x ∈ tape, Discharged env free x.2

/-- What a statement says of the state its run ends in: `r0`, the units, the touched words after the run, and
that every other byte is the entry memory's. -/
structure Ends (st : Stmt) (m : SbpfWordSem.Bytes) (s' : SbpfWordSem.St) : Prop where
  exitCode : s'.regs 0 = st.exitCode
  cu : s'.cu = st.cuUsed
  after : ∀ w ∈ st.dict, HasWord st.inputLen s'.mem w.addr w.after
  rest : ∀ a, (∀ w ∈ st.dict, w.addr ≠ SbpfWordSem.alignW a) → s'.mem a = m a

/-- The entry memory of an instruction, as the word machine sees it. -/
def entryBytes (env : ExecEnv) {elf : ByteArray} (rc : RuntimeCertificate env.features elf) (sr : Serialized) (st : Stmt)
    (budget : Word) : SbpfWordSem.Bytes :=
  guestBytes st.gaps (MainnetBench.scenarioVm rc.image rc.prog sr.buffer (Int64.ofInt (budget.toNat : Int))
    (UInt64.ofNat (if env.features.active .provide_instruction_data_offset_in_vm_r2 then
      sr.instrDataAddr else 0))).mem

section
variable {env : ExecEnv} {free : Nat} {elf : ByteArray} {rc : RuntimeCertificate env.features elf} {t : TxnCtx}
  {instr : InstrInfo} {cu : Nat} {sr : Serialized} {st : Stmt} {budget : Word}
  {tape : List (SbpfWordSem.CallRecord × Callee)} {last : InvokeCtx}

/-- **A proved statement of an instruction's run is that run.** -/
theorem StatesRun.invoking (r : StatesRun env free rc t instr cu sr st budget tape last) (pf : st.Proves) :
    ∃ s', InvokingRun env free rc t instr cu sr (st.cfg budget) tape last s' ∧ Ends st (entryBytes env rc sr st budget) s' := by
  obtain ⟨sc, c, j, L, hsc, hvm, hal, hheight, hhost, hj, hmem, hpc, hro, hst, hbefore, hL, hjoin⟩ := r.entry
  obtain ⟨fuel, s', hrun, h0, h1, h2, h3⟩ := pf.2 budget sc (guestRo j.mem) (guestBytes st.gaps j.mem) (initSt st.gaps j)
    r.covers (by rw [← hsc.stackHeight, hheight, r.height]) (by rw [← hsc.inputHostBase]; exact hhost) hro hbefore hst
  have hrun := runRec_invokes r.invokes hrun
  rw [r.records] at hrun
  refine ⟨s', ?_, h0, h1, h2, ?_⟩
  · exact { serialized := r.serialized, input := r.input, regions := r.regions, small := r.small, noVas := r.noVas,
            cu_lt := r.cu_lt, heap := r.heap, heapMax := r.heapMax, budget := r.units, between := r.between,
            cfgRel := r.cfgRel, callees := r.callees
            run := ⟨st.codeWord, sc, c, j, L, fuel, r.prog, hsc, hvm, hal, hheight, hhost, hj, hmem, hpc, hL, hjoin, hrun⟩ }
  · unfold entryBytes
    rcases hj with rfl | rfl
    · exact h3
    · exact h3

/-- **A proved statement is `Svm.bpfExecute`**, for an instruction whose invocations are joined and whose
callees are discharged: the runtime's outcome is the one the statement's end state gives. -/
theorem proved_invoking_refines (r : StatesRun env free rc t instr cu sr st budget tape last) (pf : st.Proves) :
    ∃ s', bpfExecute (executeInstrN (free + 1) env) env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
        returned env.features sr.preLens instr (st.cfg budget) last.txn s' ∧
      Ends st (entryBytes env rc sr st budget) s' := by
  obtain ⟨s', h, e⟩ := r.invoking pf
  exact ⟨s', invoking_refines h, e⟩

/-- **An execution of the sBPF book is `Svm.bpfExecute`.** The book's entry region ran without a trap on less
than `2 ^ 31` fuel and returned the settled root of `st`, the statement of an instruction of the runtime.
Then the runtime's outcome is the one the statement's end state gives, or the blocks the trace hashed and
the verifier's exhibit a collision or a zero digest. -/
theorem callBook_invoking_refines {mem : SemBookWP.Heap} {sponge : SemBookWP.SpongeRel}
    {H : SbpfWordSem.Dig → SbpfWordSem.Dig → SbpfWordSem.Dig} (hH : IsHash H sponge) (sized : st.Sized)
    {a0 a1 fi ret fo : Word} (hfuel : fi.toNat < 2 ^ 31)
    (h : SemVmRefine.BookSem SbpfCallRegions.callBook mem sponge ⟨0#64, a0, a1, fi, ret, fo, 0#64, []⟩)
    (hroot : rec4 mem ret = st.root H) (r : StatesRun env free rc t instr cu sr st budget tape last) :
    (∃ s', bpfExecute (executeInstrN (free + 1) env) env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
        returned env.features sr.preLens instr (st.cfg budget) last.txn s' ∧
      Ends st (entryBytes env rc sr st budget) s') ∨ Broken H sponge (st.blocks H) :=
  (callBook_run_sound hH st sized hfuel h hroot).imp (proved_invoking_refines r) id

/-- **An execution of the sparse sBPF book is `Svm.bpfExecute`**, by the same statement: the book opens the part of the
program the run touches, and its root is over the program's Merkle tree and a salt (`sparseRoot`). -/
theorem sparseCallBook_invoking_refines {mem : SemBookWP.Heap} {sponge : SemBookWP.SpongeRel}
    {H : SbpfWordSem.Dig → SbpfWordSem.Dig → SbpfWordSem.Dig} (hH : IsHash H sponge) (sized : st.Sized)
    {a0 a1 fi ret fo : Word} (hfuel : fi.toNat < 2 ^ 31)
    (h : SemVmRefine.BookSem SbpfSparse.sparseCallBook mem sponge ⟨0#64, a0, a1, fi, ret, fo, 0#64, []⟩)
    {salt : SbpfWordSem.Dig} (hroot : rec4 mem ret = SbpfSparseSound.sparseRoot st H salt) (r : StatesRun env free rc t instr cu sr st budget tape last) :
    (∃ s', bpfExecute (executeInstrN (free + 1) env) env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
        returned env.features sr.preLens instr (st.cfg budget) last.txn s' ∧
      Ends st (entryBytes env rc sr st budget) s') ∨ Clash H sponge (SbpfSparseSound.sparseBlocks st H salt) :=
  (SbpfSparseSound.sparseCallBook_run_sound hH st sized hfuel h hroot).imp (proved_invoking_refines r) id

end

/-- **The recursion closes**: an instruction with a proved statement is a discharged callee of whoever
invoked it, when its outcome is a success that pops. -/
theorem proved_invoking_discharged {env : ExecEnv} {free : Nat} {elf : ByteArray} {rc : RuntimeCertificate env.features elf}
    {t t₁ : TxnCtx} {instr : InstrInfo} {pk : Pubkey} {cu : Nat} {sr : Serialized} {st : Stmt} {budget : Word}
    {tape : List (SbpfWordSem.CallRecord × Callee)} {last : InvokeCtx} (push : t.push instr = .ok t₁)
    (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none)
    (prog : t₁.programKey? instr = some pk) (plain : precompiles.contains pk = false)
    (dep : Refine.Deployed env t₁ instr elf)
    (r : StatesRun env free rc { t₁ with returnData := {} } instr cu sr st budget tape last) (pf : st.Proves)
    (good : ∀ s', Ends st (entryBytes env rc sr st budget) s' →
      let o := returned env.features sr.preLens instr (st.cfg budget) last.txn s'
      o.result = .ok () ∧ o.txn.stack = t₁.stack ∧ o.txn.instrLamports instr = t.instrLamports instr) :
    ∃ s', Ends st (entryBytes env rc sr st budget) s' ∧
      let o := returned env.features sr.preLens instr (st.cfg budget) last.txn s'
      Discharged env (free + 1) ⟨t, instr, cu, { o with txn := { o.txn with stack := t.stack } }⟩ := by
  obtain ⟨s', h, e⟩ := r.invoking pf
  obtain ⟨g1, g2, g3⟩ := good s' e
  exact ⟨s', e, invoking_discharged push noSysvar prog plain dep h g1 g2 g3⟩

end SolanaLift.SbpfZkExec

#assert_std_axioms SolanaLift.SbpfZkExec.proved_invoking_refines SolanaLift.SbpfZkExec.callBook_invoking_refines
  SolanaLift.SbpfZkExec.sparseCallBook_invoking_refines
  SolanaLift.SbpfZkExec.proved_invoking_discharged
