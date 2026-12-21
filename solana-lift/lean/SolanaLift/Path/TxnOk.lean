import SolanaLift.Path.Txn
import SolanaLift.Path.Plan

/-!
# A transaction whose program succeeds on a plan of segment instances, to `Svm.executeTxn`

`bpfExecute_of_chain` says what `Svm.bpfExecute` returns for an instruction whose run is a plan
of the executor's instances. This file takes it, on mainnet's mapped input layout, through the
runtime's dispatch and the top-level instruction to `Svm.executeTxn`, for a transaction whose
other instructions are ComputeBudget instructions:

* `bpfExecute_of_mappedChain`: the serialization facts of `bpfExecute_of_chain` from the
  instruction's shape (`serialize_mapped`), the space being the instruction's aligned buffer.
* `executeTxn_of_chain`: **a successful transaction.** When the program's read-back of the last
  instance's state (`spaceReturn`: the accounts pulled from the regions after direct mapping, then
  `deserializeParameters` of the buffer) succeeds with the instruction's lamports unchanged and its
  owners kept, and the accounts pass the check after execution, `Svm.executeTxn` executes the
  transaction with no error and stores those accounts.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf SolanaLift.Refine Trjitt.Decompile.Sym

set_option autoImplicit false

/-- What `bpfExecute_of_mappedChain` says of a template: the plan descriptions `ds` with the
    budget `budget`. A generated plan of a recorded run states it of its own descriptions. -/
abbrev PlanExecutes (ds : List Desc) (budget : Nat) : Prop :=
  ∀ (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) (slots : rc.prog.insns.size = rc.prog.numSlots)
    {sh : RunShape} {known : List (Nat × UInt8)} {segs : List Seg}
    (hchain : chain (liftCtx rc.image rc.prog sh known) budget (slotWords (tableOf env.sysvars)).length
      (runSt rc.prog sh []) ds = .ok segs)
    {S : Shape} {W : Nat → Bool} (htpl : sh.regions = S.mapped W) (hok : sh.ok S.size = true)
    (hknownS : known = S.known) (hregs : sh.regs = entryRegs (r2Of env.features S))
    (hstack : sh.stack ≤ Svm.stackMax) (hheap : sh.heap ≤ env.heapSize)
    (fm : Mapped env.features)
    (hco : env.sysvars.Coherent) (hgs : env.features.active .get_sysvar_syscall_enabled = true)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {pk : Svm.Pubkey} (htop : t.stackHeight = 1)
    (count : instr.accounts.size ≤ Svm.maxInstrAccounts) (prog : t.programKey? instr = some pk)
    (res : Resolves t instr)
    (hS : Shape.of (.ofFeatures env.features) t instr = S)
    (hW : ∀ k, k < instr.accounts.size → canChange t instr k = W k)
    (hcache : ∀ sh ∈ slotSysvars, ∃ d, env.sysvars.byId sh.id = some d ∧ d.size = sh.size)
    {xs : List (List UInt64)}
    (hconds : ∀ J ∈ planOf (slotWords (tableOf env.sysvars))
      (spaceEnv rc.prog (legacyBuf (.ofFeatures env.features) t instr pk) (slotWords (tableOf env.sysvars)))
      segs xs, ∀ c ∈ J.conds, c.holds J.ρ)
    {sr : Svm.Serialized}
    (hser : Svm.serializeParameters (.ofFeatures env.features) t instr false = .ok sr)
    {I : Inst} {rest : List Inst}
    (hplan : planOf (slotWords (tableOf env.sysvars))
      (spaceEnv rc.prog (legacyBuf (.ofFeatures env.features) t instr pk) (slotWords (tableOf env.sysvars)))
      segs xs = I :: rest)
    (cu : Nat) (hcu : cu < 2 ^ 63) (heapMax : env.heapSize ≤ Svm.heapMax)
    (hbud : Svm.heapCost env.heapSize + budget ≤ cu),
    Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
      spaceReturn (.ofFeatures env.features) sr t instr (sr.inputRegions t instr)
        (fun i => finalBytes (liftCtx rc.image rc.prog sh known) (planLast I rest).out.st
          (planLast I rest).ρ (sh.regions[i]!).size i)
        (((planLast I rest).out.st.regs[0]!).eval (planLast I rest).ρ)
        (cu - Svm.heapCost env.heapSize - (planLast I rest).out.st.used)

set_option maxHeartbeats 1000000 in
/-- **A plan on the instruction's mapped input is `Svm.bpfExecute`.** As
    `bpfExecute_fail_of_mappedLane`: the serialization (`hser`), its regions and the space (the
    instruction's aligned buffer `legacyBuf`) come from the instruction's shape (`hS`, `hW`) and
    the template's (`htpl`, `hok`, `hknownS`, `hregs`).

    Who discharges the hypotheses: `hchain`, `htpl`, `hok`, `hknownS`, `hregs`, `hstack`, the
    template, computed once; `hconds`, the instances' circuits and the plan's wiring; `hser`,
    `hplan`, computations the receiver makes on the instruction; `count`, `prog`, `res`, `hS`,
    `hW`, the instruction against the template; `hcache`, `hco`, `hgs`, `fm`, the bank; `htop`,
    the transaction's executor (a top-level instruction runs at stack height 1); `hcu`,
    `heapMax`, `hbud`, `hheap`, the invocation. -/
theorem bpfExecute_of_mappedChain {ds : List Desc} {budget : Nat} : PlanExecutes ds budget := by
  intro invoke env elf rc slots sh known segs hchain S W htpl hok hknownS hregs hstack hheap fm hco hgs t instr pk htop count prog res hS hW hcache xs hconds sr hser I rest hplan cu hcu heapMax hbud
  obtain ⟨sr', ok, mo, addr, -⟩ := serialize_mapped (.ofFeatures env.features) fm.vas fm.direct t instr
    pk count prog res
  rw [hser] at ok
  cases ok
  have hsize : (legacyBuf (.ofFeatures env.features) t instr pk).size = S.size := by
    rw [legacyBuf_size, hS]
  have hok' : sh.ok (legacyBuf (.ofFeatures env.features) t instr pk).size = true := by
    rw [hsize]; exact hok
  have small := (ok_parts hok).2.2.2.1
  have hlen : (Shape.of (.ofFeatures env.features) t instr).accounts.length = instr.accounts.size :=
    posList_length _ _ _
  have hsh : sh.regions = (sr.inputRegions t instr).map regionShape := by
    rw [mo.shape, htpl, ← hS]
    exact Shape.mapped_congr _ (fun k hk => (hW k (by omega)).symm)
  have hregs' : sh.regs = entryRegs (UInt64.ofNat
      (if env.features.active .provide_instruction_data_offset_in_vm_r2 then sr.instrDataAddr else 0)) := by
    rw [hregs, r2Of, addr, ← hS, Shape.ixOff, legacyRecords_size',
      show 16 + recsSize (Shape.of (.ofFeatures env.features) t instr).accounts =
        8 + recsSize (posList t instr instr.accounts.size) + 8 by
          rw [show (Shape.of (.ofFeatures env.features) t instr).accounts =
            posList t instr instr.accounts.size from rfl]; omega]
  have hknown : ∀ j v, Decompile.Sym.lookup known j = some v →
      (legacyBuf (.ofFeatures env.features) t instr pk).get! j = v := by
    intro j v h
    rw [hknownS, ← hS] at h
    exact legacyBuf_known _ t instr pk count prog res j v h
  obtain ⟨I', rest', hp', h⟩ := bpfExecute_of_chain invoke env rc slots hchain hconds hcache hser
    (mo.laid (by omega)) hsh mo.space hok' hregs' hstack hheap hknown hco hgs htop cu hcu heapMax hbud
  rw [hplan] at hp'
  cases hp'
  exact h

set_option maxHeartbeats 2000000 in
/-- **A successful transaction of a planned program, to `Svm.executeTxn`.** For a transaction
    that the runtime admits against `bank` (unseen by its status cache, its fee payer validating
    with `L` left, its accounts loading), whose instructions other than `m` are ComputeBudget
    instructions and whose instruction `m` names a deployed program with a runtime certificate,
    on a bank with mainnet's mapped input layout: if the program's run on the instruction is a plan
    whose chain computes from the template (`hchain`) and whose instances' conditions hold
    (`hconds`), and the runtime's read-back of the last instance's state (`hO`: `spaceReturn` of
    its final region bytes, register 0 and units) succeeds with `T₂`, keeping the instruction's
    lamports and the accounts' owners, then `Svm.executeTxn` executes the transaction with no
    error, `T₂`'s accounts after it.

    Who discharges the hypotheses: the template (`hchain`, `htpl`, `hok`, `hknownS`, `hregs`,
    `hstack`, `slots`, `rc`), once; `hconds`, the instances' circuits (`pathCircuit_sound`, their
    atoms the instruction's buffer, the bank's sysvar words and link words the plan's wiring makes
    the previous instance's values); `hser`, `hplan`, `hO`, `hst`, `hlam`, `keys`, `trace`,
    `owners`, `hcheck`, the receiver, by evaluating the runtime's serialization and read-back on
    the instruction and the last instance's output words; `admit`, `unseen`, `hfee`, `hload`,
    `hsys`, `budgetIxs`, `hix`, `room`, `hcu₀`, `hcu₁`, the bank and the transaction; `dep`,
    `prog`, `plain`, the bank's program accounts; `fm`, `hco`, `hgs`, `hcache`, the bank;
    `count`, `res`, `hS`, `hW`, the instruction against the template; `hheap`, `hcu`, `heapMax`,
    `hbud`, the compute budget. -/
theorem executeTxn_of_chain (bank : Svm.Bank) (tx : Svm.Txn) (a : Svm.Admitted)
    (admit : Svm.admitTxn bank tx = .ok a)
    (unseen : (a.nonce.isNone && bank.alreadyProcessed tx) = false) {L : Nat}
    (hfee : (if tx.isWritableInMessage 0 then
        Svm.validateFeePayer bank a.rent (a.before[0]?.getD Svm.emptyAccount)
          (min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1))
      else .error .accountNotFound) = .ok L)
    (hload : (Svm.loadAccounts bank tx a.keys (a.instructionContext tx L).accounts
      a.budget.loadedAccountsDataSizeLimit).2 = .ok ())
    (hsys : a.keys.findIdx? (· = Svm.Pubkey.sysvarInstructions) = none)
    {ix : Svm.CompiledInstr} {m : Nat} (hix : tx.instrs[m]? = some ix)
    (budgetIxs : ∀ j c, j ≠ m → tx.instrs[j]? = some c →
      BudgetIx (a.instructionContext tx L) (tx.instrInfo a.writable c))
    (room : tx.instrs.size ≤ Svm.maxInstructionTraceLength)
    (hcu₀ : Svm.computeBudgetUnits * m ≤ a.budget.unitLimit)
    {elf : ByteArray} (rc : RuntimeCertificate bank.features elf) {pk : Svm.Pubkey}
    (prog : (a.instructionContext tx L).programKey? (tx.instrInfo a.writable ix) = some pk)
    (plain : Svm.precompiles.contains pk = false)
    (dep : Deployed (a.executionEnv bank (a.instructionContext tx L).accounts)
      (a.instructionContext tx L) (tx.instrInfo a.writable ix) elf)
    (slots : rc.prog.insns.size = rc.prog.numSlots)
    {sh : RunShape} {known : List (Nat × UInt8)} {budget : Nat} {ds : List Desc} {segs : List Seg}
    (hchain : chain (liftCtx rc.image rc.prog sh known) budget (slotWords (tableOf bank.sysvars)).length
      (runSt rc.prog sh []) ds = .ok segs)
    {S : Shape} {W : Nat → Bool} (htpl : sh.regions = S.mapped W) (hok : sh.ok S.size = true)
    (hknownS : known = S.known) (hregs : sh.regs = entryRegs (r2Of bank.features S))
    (hstack : sh.stack ≤ Svm.stackMax) (hheap : sh.heap ≤ a.budget.heapSize)
    (fm : Mapped bank.features) (hco : bank.sysvars.Coherent)
    (hgs : bank.features.active .get_sysvar_syscall_enabled = true)
    (count : (tx.instrInfo a.writable ix).accounts.size ≤ Svm.maxInstrAccounts)
    (res : Resolves (a.instructionContext tx L) (tx.instrInfo a.writable ix))
    (hS : Shape.of (.ofFeatures bank.features) (a.instructionContext tx L) (tx.instrInfo a.writable ix) = S)
    (hW : ∀ k, k < (tx.instrInfo a.writable ix).accounts.size →
      canChange (a.instructionContext tx L) (tx.instrInfo a.writable ix) k = W k)
    (hcache : ∀ sh ∈ slotSysvars, ∃ d, bank.sysvars.byId sh.id = some d ∧ d.size = sh.size)
    {xs : List (List UInt64)}
    (hconds : ∀ J ∈ planOf (slotWords (tableOf bank.sysvars))
      (spaceEnv rc.prog (legacyBuf (.ofFeatures bank.features) (a.instructionContext tx L)
        (tx.instrInfo a.writable ix) pk) (slotWords (tableOf bank.sysvars))) segs xs,
      ∀ c ∈ J.conds, c.holds J.ρ)
    {sr : Svm.Serialized}
    (hser : Svm.serializeParameters (.ofFeatures bank.features)
      (cleared (ranFrom tx a.writable (a.instructionContext tx L) 0 m) (tx.instrInfo a.writable ix) m)
      (tx.instrInfo a.writable ix) false = .ok sr)
    {I : Inst} {rest : List Inst}
    (hplan : planOf (slotWords (tableOf bank.sysvars))
      (spaceEnv rc.prog (legacyBuf (.ofFeatures bank.features) (a.instructionContext tx L)
        (tx.instrInfo a.writable ix) pk) (slotWords (tableOf bank.sysvars))) segs xs = I :: rest)
    {T₂ : Svm.TxnCtx} {cu' : Nat}
    (hO : spaceReturn (.ofFeatures bank.features) sr
      (cleared (ranFrom tx a.writable (a.instructionContext tx L) 0 m) (tx.instrInfo a.writable ix) m)
      (tx.instrInfo a.writable ix)
      (sr.inputRegions (cleared (ranFrom tx a.writable (a.instructionContext tx L) 0 m)
        (tx.instrInfo a.writable ix) m) (tx.instrInfo a.writable ix))
      (fun i => finalBytes (liftCtx rc.image rc.prog sh known) (planLast I rest).out.st
        (planLast I rest).ρ (sh.regions[i]!).size i)
      (((planLast I rest).out.st.regs[0]!).eval (planLast I rest).ρ)
      (a.budget.unitLimit - Svm.computeBudgetUnits * m - Svm.heapCost a.budget.heapSize -
        (planLast I rest).out.st.used) = ⟨T₂, cu', .ok ()⟩)
    (hst : T₂.stack = (pushed (ranFrom tx a.writable (a.instructionContext tx L) 0 m)
      (tx.instrInfo a.writable ix) m).stack)
    (hlam : T₂.instrLamports (tx.instrInfo a.writable ix) =
      (ranFrom tx a.writable (a.instructionContext tx L) 0 m).instrLamports (tx.instrInfo a.writable ix))
    (keys : T₂.keys = a.keys) (trace : T₂.trace.size = m + 1)
    (owners : ∀ j : Nat, (T₂.accounts[j]?.map fun (p : Svm.Account) => p.owner) =
      (a.instructionContext tx L).accounts[j]?.map fun (p : Svm.Account) => p.owner)
    (hcu₁ : Svm.computeBudgetUnits * (tx.instrs.size - (m + 1)) ≤ cu')
    (hcheck : Svm.checkAfter bank a.rent a.keys a.writable a.before T₂.accounts L = .ok ())
    (hcu : a.budget.unitLimit - Svm.computeBudgetUnits * m < 2 ^ 63)
    (heapMax : a.budget.heapSize ≤ Svm.heapMax)
    (hbud : Svm.heapCost a.budget.heapSize + budget ≤ a.budget.unitLimit - Svm.computeBudgetUnits * m) :
    ∃ t', Svm.executeTxn bank tx = .ok (executedOk bank tx a L t'
        (cu' - Svm.computeBudgetUnits * (tx.instrs.size - (m + 1)))) ∧ t'.accounts = T₂.accounts := by
  let ctx := a.instructionContext tx L
  let instr := tx.instrInfo a.writable ix
  let env := a.executionEnv bank ctx.accounts
  let tm := ranFrom tx a.writable ctx 0 m
  let cu₀ := a.budget.unitLimit - Svm.computeBudgetUnits * m
  have hm : m < tx.instrs.size := by
    rcases Nat.lt_or_ge m tx.instrs.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hix; cases hix
  obtain ⟨facc, fkeys, -, ftr⟩ := ranFrom_fields tx a.writable ctx 0 m
  have top : TopLevel tm := TopLevel.ranFrom (t := ctx)
    ⟨rfl, (by show (0 : Nat) < Svm.maxInstructionTraceLength; decide), hsys⟩ 0 m
    (by show ctx.trace.size + m < _; rw [show ctx.trace.size = 0 from rfl]; omega)
  have same : Same ctx (cleared tm instr m) := ⟨facc, fkeys⟩
  have sameP : Same ctx (pushed tm instr m) := ⟨facc, fkeys⟩
  have prog' : (pushed tm instr m).programKey? instr = some pk := by rw [sameP.programKey]; exact prog
  have hd := dispatch_deployed (Svm.executeInstrN 4 env) env rc prog' plain (dep.congr sameP.accounts sameP.keys) cu₀
  have hb := bpfExecute_of_mappedChain (Svm.executeInstrN 4 env) env rc slots hchain htpl hok hknownS
    hregs hstack hheap fm hco hgs (t := cleared tm instr m) rfl count (by rw [same.programKey]; exact prog)
    (same.resolves res) (by rw [same.shape]; exact hS) (fun k hk => by rw [same.canChange]; exact hW k hk)
    hcache (by rw [same.legacyBuf]; exact hconds) hser (by rw [same.legacyBuf]; exact hplan) cu₀ hcu
    heapMax hbud
  have hdisp : Svm.dispatch (Svm.executeInstrN 4 env) env (pushed tm instr m) instr cu₀ = ⟨T₂, cu', .ok ()⟩ := by
    rw [hd]
    exact hb.trans hO
  have key : (tm.programKey? instr).isSome = true := by
    rw [show tm.programKey? instr = ctx.programKey? instr from (⟨facc, fkeys⟩ : Same ctx tm).programKey instr,
      prog]; rfl
  have leaf := executeTopLevel_of_dispatch env tm instr cu₀ m top.stack key top.trace top.noSysvar hdisp
    hst hlam
  obtain ⟨t', ht, hacc⟩ := executeAdmitted_leaf bank tx a hfee hload hsys hix budgetIxs room hcu₀ leaf rfl
    keys trace owners hcu₁ hcheck
  exact ⟨t', by rw [executeTxn_admitted bank tx a admit unseen]; exact ht, hacc⟩

end SolanaLift.Path
