import SolanaLift.Path.Bridge
import SolanaLift.Refine.DataLeaf

/-!
# A transaction whose program fails on a lifted path, to `Svm.executeTxn`

`bpfExecute_fail_of_mappedLane` says what `Svm.bpfExecute` does with an instruction of a
template's shape when a lane of the template's failing path is satisfied. This file carries
that through the runtime's dispatch, the top-level instruction and the instruction loop to
`Svm.executeTxn`, for a transaction whose instructions before the failing one are
ComputeBudget instructions (the shape of slot 482,658,242's transactions 104, 244, 528 and 56:
the failing program's instruction first).

* `Deployed`: the program account of a deployed program, owned by BPFLoader2 (holding the ELF)
  or by the upgradeable loader (its program-data account, deployed before this slot, holding
  it); `dispatch_deployed`: dispatch runs `Svm.bpfExecute` of the certified program.
* `executeTopLevel_of_failedDispatch`: a top-level instruction whose dispatch fails fails with
  the same error and units.
* `executeAdmitted_fail`, `executeTxn_fail`: an admitted transaction whose instruction `m`
  fails after ComputeBudget instructions is executed with `instructionError m e`.
* `executeTxn_of_failLane`: **the milestone statement.** For every transaction of the template
  (every input of its shape) whose lane is satisfied, `Svm.executeTxn` executes it with the
  instruction error of the lane's exit code and the units the path charged.

The context congruences (`Same`) move the facts about the instruction's input from the
transaction's start to where the loop reaches it: they read only accounts and keys.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf SolanaLift.Refine

set_option autoImplicit false

/-! ## Facts that read only the accounts and keys -/

/-- Two transaction contexts with the same accounts and keys. -/
structure Same (t t' : Svm.TxnCtx) : Prop where
  accounts : t'.accounts = t.accounts
  keys : t'.keys = t.keys

theorem Same.legacyRecord {t t' : Svm.TxnCtx} (h : Same t t') (instr : Svm.InstrInfo) (i : Nat) :
    legacyRecord t' instr i = legacyRecord t instr i := by
  simp only [SolanaLift.Refine.legacyRecord, h.accounts, h.keys]

theorem Same.legacyRecords {t t' : Svm.TxnCtx} (h : Same t t') (instr : Svm.InstrInfo) :
    ∀ n, SolanaLift.Refine.legacyRecords t' instr n = SolanaLift.Refine.legacyRecords t instr n
  | 0 => rfl
  | n + 1 => by
    show SolanaLift.Refine.legacyRecords t' instr n ++ _ = SolanaLift.Refine.legacyRecords t instr n ++ _
    rw [h.legacyRecords instr n, h.legacyRecord]

theorem Same.legacyPtrs {t t' : Svm.TxnCtx} (h : Same t t') (instr : Svm.InstrInfo) :
    ∀ n, SolanaLift.Refine.legacyPtrs t' instr n = SolanaLift.Refine.legacyPtrs t instr n
  | 0 => rfl
  | n + 1 => by
    show SolanaLift.Refine.legacyPtrs t' instr n ++ _ = SolanaLift.Refine.legacyPtrs t instr n ++ _
    rw [h.legacyPtrs instr n]
    simp only [legacyAddr, h.legacyRecords]

theorem Same.legacyBuf {t t' : Svm.TxnCtx} (h : Same t t') (cfg : Svm.SerializeCfg)
    (instr : Svm.InstrInfo) (pk : Svm.Pubkey) :
    Path.legacyBuf cfg t' instr pk = Path.legacyBuf cfg t instr pk := by
  simp only [Path.legacyBuf, legacyTail, h.legacyRecords, h.legacyPtrs]

theorem Same.shape {t t' : Svm.TxnCtx} (h : Same t t') (cfg : Svm.SerializeCfg) (instr : Svm.InstrInfo) :
    Shape.of cfg t' instr = Shape.of cfg t instr := by
  have e : posOf t' instr = posOf t instr := by
    funext i
    simp only [posOf, acctOf, h.accounts]
  simp only [Shape.of, posList, e]

theorem Same.canChange {t t' : Svm.TxnCtx} (h : Same t t') (instr : Svm.InstrInfo) :
    Path.canChange t' instr = Path.canChange t instr := by
  funext k
  simp only [Path.canChange, Svm.TxnCtx.canDataBeChanged, Svm.TxnCtx.instrAccount?,
    Svm.TxnCtx.programKey?, h.accounts, h.keys]

theorem Same.resolves {t t' : Svm.TxnCtx} (h : Same t t') {instr : Svm.InstrInfo}
    (r : Resolves t instr) : Resolves t' instr := by
  intro i hi hd
  rw [h.accounts, h.keys]
  exact r i hi hd

theorem Same.programKey {t t' : Svm.TxnCtx} (h : Same t t') (instr : Svm.InstrInfo) :
    t'.programKey? instr = t.programKey? instr := by
  simp only [Svm.TxnCtx.programKey?, h.keys]

theorem Same.executableAccount {t t' : Svm.TxnCtx} (h : Same t t') (env : Svm.ExecEnv) (k : Svm.Pubkey) :
    env.executableAccount t' k = env.executableAccount t k := by
  simp only [Svm.ExecEnv.executableAccount, h.accounts, h.keys]

/-! ## Dispatch of a deployed program -/

/-- The program account of a deployed program whose ELF is `elf`: a BPFLoader2 account holding
    the ELF, or an upgradeable program whose program-data account was deployed before this slot
    and holds it after its metadata.

    Discharged by: the bank's accounts at the program's address (and its program data). -/
inductive Deployed (env : Svm.ExecEnv) (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (elf : ByteArray) :
    Prop where
  | v2 (pa : ProgramAccount t instr elf)
  | v3 (p pda : Svm.Account) (pd : Svm.Pubkey) (slot : Nat) (auth : Option Svm.Pubkey)
      (hp : t.accounts[instr.programIdx]? = some p) (owner : p.owner = Svm.Pubkey.bpfLoaderUpgradeable)
      (hprog : Svm.LoaderState.decode p.data = some (.program pd))
      (hpda : env.executableAccount t pd = some pda)
      (powner : pda.owner = Svm.Pubkey.bpfLoaderUpgradeable)
      (hmeta : Svm.programdataMetadataSize ≤ pda.data.size)
      (hdata : Svm.LoaderState.decode pda.data = some (.programData slot auth))
      (hslot : slot < env.slot)
      (helf : pda.data.extract Svm.programdataMetadataSize pda.data.size = elf)

theorem Deployed.same {env : Svm.ExecEnv} {t t' : Svm.TxnCtx} {instr : Svm.InstrInfo} {elf : ByteArray}
    (d : Deployed env t instr elf) (h : Same t t') : Deployed env t' instr elf := by
  cases d with
  | v2 pa => exact .v2 ⟨by rw [h.accounts]; exact pa.account⟩
  | v3 p pda pd slot auth hp owner hprog hpda powner hmeta hdata hslot helf =>
    exact .v3 p pda pd slot auth (by rw [h.accounts]; exact hp) owner hprog
      (by rw [h.executableAccount]; exact hpda) powner hmeta hdata hslot helf

theorem upgradeable_ne_native : Svm.Pubkey.bpfLoaderUpgradeable ≠ Svm.Pubkey.nativeLoader := by decide
theorem upgradeable_ne_deprecated : Svm.Pubkey.bpfLoaderUpgradeable ≠ Svm.Pubkey.bpfLoaderDeprecated := by
  decide

/-- **Dispatch runs the certified program.** For a deployed program whose key is not a
    precompile, `Svm.dispatch` is `Svm.bpfExecute` of the certified program on the transaction
    with its return data cleared. -/
theorem dispatch_deployed (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) {t : Svm.TxnCtx} {instr : Svm.InstrInfo}
    {pk : Svm.Pubkey} (prog : t.programKey? instr = some pk)
    (plain : Svm.precompiles.contains pk = false) (d : Deployed env t instr elf) (cu : Nat) :
    Svm.dispatch invoke env t instr cu =
      Svm.bpfExecute invoke env { t with returnData := {} } instr cu
        ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false := by
  cases d with
  | v2 pa => exact dispatch_certified invoke env rc prog plain pa cu
  | v3 p pda pd slot auth hp owner hprog hpda powner hmeta hdata hslot helf =>
    have prog' : Svm.TxnCtx.programKey? { t with returnData := {} } instr = some pk := prog
    have ready : Svm.readyProgram env.features pda =
        some ⟨rc.loaded, rc.loaded.toProgram env.features⟩ := by
      have hm : ¬ pda.data.size < Svm.programdataMetadataSize := by omega
      simp [Svm.readyProgram, Svm.loadProgram, powner, hm, hdata, helf, rc.load, rc.valid,
        Except.toOption]
    have hpda' : env.executableAccount { t with returnData := {} } pd = some pda := hpda
    have hm : ¬ pda.data.size < Svm.programdataMetadataSize := by omega
    have image : Svm.ExecEnv.bpfImage? env { t with returnData := {} } p = some pda := by
      simp [Svm.ExecEnv.bpfImage?, owner, hprog, hpda', hm, hdata, hslot]
    have loader : Svm.bpfLoaderExecute invoke env { t with returnData := {} } instr cu =
        Svm.bpfExecute invoke env { t with returnData := {} } instr cu
          ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false := by
      simp [Svm.bpfLoaderExecute, prog', hp, owner, upgradeable_ne_native,
        upgradeable_ne_deprecated, image, Svm.executeImage, ready]
    have plain' : pk ∉ Svm.precompiles := by simpa using plain
    have mem : Svm.Pubkey.bpfLoaderUpgradeable ∈ Svm.bpfLoaders := by decide
    simp [Svm.dispatch, prog, hp, plain', owner, upgradeable_ne_native, mem, loader]

/-! ## A failing top-level instruction -/

/-- **A top-level instruction around a failed dispatch** fails with dispatch's error and units.
    Hypotheses as `executeTopLevel_of_dispatch`. -/
theorem executeTopLevel_of_failedDispatch (env : Svm.ExecEnv) (t : Svm.TxnCtx)
    (instr : Svm.InstrInfo) (cu index : Nat) (top : TopLevel t)
    (hkey : (t.programKey? instr).isSome = true) {o : Svm.InstrOutcome} {e : Svm.InstrError}
    (hd : Svm.dispatch (Svm.executeInstrN 4 env) env (pushed t instr index) instr cu = o)
    (hfail : o.result = .fail e) :
    (Svm.executeTopLevel env t instr cu index).result = .fail e ∧
      (Svm.executeTopLevel env t instr cu index).cu = o.cu := by
  have push : (t.beginTopLevel instr index).push instr = .ok (pushed t instr index) := by
    have hk : ¬ t.keys[instr.programIdx]? = none := by
      intro h
      rw [show t.programKey? instr = t.keys[instr.programIdx]? from rfl, h] at hkey
      cases hkey
    have tr : ¬ Svm.maxInstructionTraceLength < t.trace.size + 1 := by have := top.trace; omega
    simp [Svm.TxnCtx.push, Svm.TxnCtx.programKey?, hk, Svm.TxnCtx.beginTopLevel, top.stack, tr,
      Svm.TxnCtx.markCurrentInstr, top.noSysvar, pushed, Svm.maxInstructionStackDepth]
    rfl
  show (Svm.executeInstrN (Svm.maxInstructionStackDepth - (t.beginTopLevel instr index).stack.length)
    env (t.beginTopLevel instr index) instr cu).result = _ ∧
    (Svm.executeInstrN (Svm.maxInstructionStackDepth - (t.beginTopLevel instr index).stack.length)
    env (t.beginTopLevel instr index) instr cu).cu = _
  rw [show (t.beginTopLevel instr index).stack = [] from top.stack,
    show Svm.maxInstructionStackDepth - ([] : List Svm.InstrFrame).length = 4 + 1 from rfl,
    Svm.executeInstrN, push]
  simp only [hd]
  obtain ⟨ot, ocu, ores⟩ := o
  simp only at hfail
  subst hfail
  simp

/-! ## The transaction -/

/-- The record of a transaction whose instruction loop stopped with the transaction `T` and
    `cu` units left. -/
def executedRunOf (bank : Svm.Bank) (tx : Svm.Txn) (a : Svm.Admitted) (L : Nat) (T : Svm.TxnCtx)
    (cu : Nat) : Svm.ExecutedTxn :=
  { admitted := a, signatureFee := tx.signatureFee, feePayerLamports := L,
    loadedDataSize := (Svm.loadAccounts bank tx a.keys (a.instructionContext tx L).accounts
      a.budget.loadedAccountsDataSizeLimit).1,
    after := T.accounts, cuLeft := cu, returnData := T.returnData }

/-- **A transaction whose instruction `m` fails after ComputeBudget instructions.** For an
    admitted transaction with a fee payer that validates with `L` left and accounts that load:
    if instruction `m`, run where the loop reaches it, fails at the top level with `e`, then
    `Svm.executeAdmitted` executes the transaction with `instructionError m e`, keeping what the
    failed instruction left (the commit charges the fee and rolls the rest back).

    Discharged by: `hfee`, `hload`, the bank and the transaction (evaluations of `Svm`
    definitions); `budgetIxs`, the transaction's instructions before `m`; `leaf`, `hfail`, the
    failing instruction (`executeTxn_of_failLane` gives them from a lane). -/
theorem executeAdmitted_fail (bank : Svm.Bank) (tx : Svm.Txn) (a : Svm.Admitted) {L : Nat}
    (hfee : (if tx.isWritableInMessage 0 then
        Svm.validateFeePayer bank a.rent (a.before[0]?.getD Svm.emptyAccount)
          (min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1))
      else .error .accountNotFound) = .ok L)
    (hload : (Svm.loadAccounts bank tx a.keys (a.instructionContext tx L).accounts
      a.budget.loadedAccountsDataSizeLimit).2 = .ok ())
    (hsys : a.keys.findIdx? (· = Svm.Pubkey.sysvarInstructions) = none)
    {ix : Svm.CompiledInstr} {m : Nat} (hix : tx.instrs[m]? = some ix)
    (budgetIxs : ∀ j c, j < m → tx.instrs[j]? = some c →
      BudgetIx (a.instructionContext tx L) (tx.instrInfo a.writable c))
    (room : m < Svm.maxInstructionTraceLength)
    (hcu₀ : Svm.computeBudgetUnits * m ≤ a.budget.unitLimit)
    {o : Svm.InstrOutcome} {e : Svm.InstrError}
    (leaf : Svm.executeTopLevel (a.executionEnv bank (a.instructionContext tx L).accounts)
      (ranFrom tx a.writable (a.instructionContext tx L) 0 m) (tx.instrInfo a.writable ix)
      (a.budget.unitLimit - Svm.computeBudgetUnits * m) m = o)
    (hfail : o.result = .fail e) :
    Svm.executeAdmitted bank tx a =
      .ok (.executed (executedRunOf bank tx a L o.txn o.cu) (some (.instructionError m e))) := by
  have hm : m < tx.instrs.size := by
    rcases Nat.lt_or_ge m tx.instrs.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hix; cases hix
  have tr₀ : (a.instructionContext tx L).trace.size = 0 := rfl
  have before := runInstructions_budget (a.executionEnv bank (a.instructionContext tx L).accounts) tx
    a.writable (a.instructionContext tx L) 0 rfl hsys a.budget.unitLimit m
    (tx.instrs.size - m) (by rw [tr₀]; omega) hcu₀ (fun j hj => by
      rw [Nat.zero_add]
      exact ⟨tx.instrs[j], Array.getElem?_eq_getElem (by omega),
        budgetIxs j _ hj (Array.getElem?_eq_getElem (by omega))⟩)
  rw [Nat.zero_add] at before
  have loop : Svm.runInstructions (a.executionEnv bank (a.instructionContext tx L).accounts) tx
      a.writable (a.instructionContext tx L) a.budget.unitLimit 0 tx.instrs.size =
      ⟨o.txn, o.cu, .error (.failed (m, e))⟩ := by
    rw [show tx.instrs.size = (tx.instrs.size - m) + m by omega, before,
      show tx.instrs.size - m = tx.instrs.size - m - 1 + 1 by omega]
    simp only [Svm.runInstructions, hix, leaf, hfail]
    rfl
  unfold Svm.executeAdmitted
  simp only [hfee, hload, loop]
  rfl

/-- `executeAdmitted_fail` from the transaction: an admitted transaction the status cache has
    not seen. -/
theorem executeTxn_fail (bank : Svm.Bank) (tx : Svm.Txn) (a : Svm.Admitted)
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
    (budgetIxs : ∀ j c, j < m → tx.instrs[j]? = some c →
      BudgetIx (a.instructionContext tx L) (tx.instrInfo a.writable c))
    (room : m < Svm.maxInstructionTraceLength)
    (hcu₀ : Svm.computeBudgetUnits * m ≤ a.budget.unitLimit)
    {o : Svm.InstrOutcome} {e : Svm.InstrError}
    (leaf : Svm.executeTopLevel (a.executionEnv bank (a.instructionContext tx L).accounts)
      (ranFrom tx a.writable (a.instructionContext tx L) 0 m) (tx.instrInfo a.writable ix)
      (a.budget.unitLimit - Svm.computeBudgetUnits * m) m = o)
    (hfail : o.result = .fail e) :
    Svm.executeTxn bank tx =
      .ok (.executed (executedRunOf bank tx a L o.txn o.cu) (some (.instructionError m e))) := by
  rw [executeTxn_admitted bank tx a admit unseen]
  exact executeAdmitted_fail bank tx a hfee hload hsys hix budgetIxs room hcu₀ leaf hfail

/-! ## The milestone -/

set_option maxHeartbeats 2000000 in
/-- **A transaction of a failing template, from its lane to `Svm.executeTxn`.** For every
    transaction that the runtime admits against `bank` (unseen by its status cache, its fee payer
    validating with `L` left, its accounts loading), whose instructions before `m` are ComputeBudget
    instructions and whose instruction `m` names a deployed program with a runtime certificate,
    on a bank with mainnet's mapped input layout: if the instruction's input has the template's
    shape and a lane of the template's failing path is satisfied with the path's atoms on the
    instruction's aligned buffer and the bank's sysvar words as its public words, then `Svm.executeTxn` executes the
    transaction with the instruction error of instruction `m`, the program error of the lane's
    exit code, `L` left to the fee payer and the units the path charged.

    The template (one per lifted path, shared by every transaction of its shape): the certified
    program (`rc`, `slots`), the executor's run (`ran`), its exit circuit and lane form (`hc`,
    `hL`), the shape (`sh`, `S`, `W`) with `htpl`, `hok`, `hknownS`, `hregs`, `hstack`, all
    computations on the template, checked once (`decide` or the compiled lift).

    Who discharges the rest: `hs`, `hp`, what the proof system's verifier establishes of the lane;
    `hcache`, the receiver, of the bank's sysvar cache (each sysvar the lift reads held at its
    size; the path's sysvar words are then `slotWords` of the cache, `svRel_slot`); `hco`,
    `Svm.SlotBank.sysvars_coherent` for a slot's bank; `hgs`, the bank's feature set;
    `hreq`, the hash coprocessor's and curve sidecar's proofs over the published requests
    (`ReqsHold`); `hin`, `hcode`, the receiver, of the public words against the transaction's accounts and the
    bank's sysvar cache (the
    aligned buffer `legacyBuf` is a function of the instruction's accounts, keys and data:
    `shape_bytes`); `admit`, `unseen`, `hfee`, `hload`, `hsys`, `budgetIxs`, `hix`, `room`, `hcu₀`,
    the bank and the transaction (evaluations of `Svm` definitions on the bank state the block
    proof carries); `dep`, `prog`, `plain`, the bank's program accounts; `fm`, the bank's feature
    set; `count`, `res`, transaction loading; `hS`, `hW`, the instruction's shape and its accounts'
    owners against the template's; `hheap`, `hcu`, `heapMax`, `hbud`, the compute budget. -/
theorem executeTxn_of_failLane (bank : Svm.Bank) (tx : Svm.Txn) (a : Svm.Admitted)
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
    (budgetIxs : ∀ j c, j < m → tx.instrs[j]? = some c →
      BudgetIx (a.instructionContext tx L) (tx.instrInfo a.writable c))
    (room : m < Svm.maxInstructionTraceLength)
    (hcu₀ : Svm.computeBudgetUnits * m ≤ a.budget.unitLimit)
    {elf : ByteArray} (rc : RuntimeCertificate bank.features elf) {pk : Svm.Pubkey}
    (prog : (a.instructionContext tx L).programKey? (tx.instrInfo a.writable ix) = some pk)
    (plain : Svm.precompiles.contains pk = false)
    (dep : Deployed (a.executionEnv bank (a.instructionContext tx L).accounts)
      (a.instructionContext tx L) (tx.instrInfo a.writable ix) elf)
    (slots : rc.prog.insns.size = rc.prog.numSlots)
    {sh : RunShape} {known : List (Nat × UInt8)} {gs : List UInt64} {budget fuel : Nat}
    {hints rest : List Bool} {final : Decompile.Sym.St} {conds : List Decompile.Sym.Cond}
    (ran : Decompile.Sym.run (liftCtx rc.image rc.prog sh known) none (fun _ => false) budget fuel
      (runSt rc.prog sh gs) hints [] = .ok (.exit final, rest, conds))
    {c : Dsig.Compiler.SlabCircuit.SlabCircuit}
    (hc : pathCircuit? (exitSpec rc.prog.version final conds) = some c)
    {c3 : Dsig.Compiler.SlabCall.Circuit} {forms : List Dsig.Compiler.SlabLinElim.PortForm}
    {kept : Array Nat} (hL : laneForm c = some (c3, forms, kept))
    {w f : Nat → BitVec 64} (hs : c3.Sat [] w) {pub : List (BitVec 64)}
    (hp : forms.map (·.eval w f) = pub ++ [1#64])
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
    (hin : AtomsHold pub (spaceEnv rc.prog (legacyBuf (.ofFeatures bank.features)
      (a.instructionContext tx L) (tx.instrInfo a.writable ix) pk) (slotWords (tableOf bank.sysvars)))
      (exitSpec rc.prog.version final conds).atoms)
    (hreq : ReqsHold svmCrypto pub (exitSpec rc.prog.version final conds))
    (hcode : ((exitSpec rc.prog.version final conds).outputs pub).getD 0 0#64 ≠ 0#64)
    (hcu : a.budget.unitLimit - Svm.computeBudgetUnits * m < 2 ^ 63)
    (heapMax : a.budget.heapSize ≤ Svm.heapMax)
    (hbud : Svm.heapCost a.budget.heapSize + budget ≤ a.budget.unitLimit - Svm.computeBudgetUnits * m) :
    ∃ r : Svm.ExecutedTxn,
      Svm.executeTxn bank tx = .ok (.executed r (some (.instructionError m
        (Svm.programError (((exitSpec rc.prog.version final conds).outputs pub).getD 0 0#64).toNat)))) ∧
      r.admitted = a ∧ r.feePayerLamports = L ∧
      r.cuLeft = a.budget.unitLimit - Svm.computeBudgetUnits * m - Svm.heapCost a.budget.heapSize -
        final.used := by
  let ctx := a.instructionContext tx L
  let instr := tx.instrInfo a.writable ix
  let env := a.executionEnv bank ctx.accounts
  let tm := ranFrom tx a.writable ctx 0 m
  let cu₀ := a.budget.unitLimit - Svm.computeBudgetUnits * m
  obtain ⟨facc, fkeys, -, ftr⟩ := ranFrom_fields tx a.writable ctx 0 m
  have top : TopLevel tm := TopLevel.ranFrom (t := ctx)
    ⟨rfl, (by show (0 : Nat) < Svm.maxInstructionTraceLength; decide), hsys⟩ 0 m
    (by show ctx.trace.size + m < _; rw [show ctx.trace.size = 0 from rfl]; omega)
  have same : Same ctx (cleared tm instr m) := ⟨facc, fkeys⟩
  have sameP : Same ctx (pushed tm instr m) := ⟨facc, fkeys⟩
  have prog' : (pushed tm instr m).programKey? instr = some pk := by rw [sameP.programKey]; exact prog
  have hd := dispatch_deployed (Svm.executeInstrN 4 env) env rc prog' plain (dep.same sameP) cu₀
  have fail := bpfExecute_fail_of_mappedLane (Svm.executeInstrN 4 env) env rc slots ran hc hL hs hp
    htpl hok hknownS hregs hstack hheap fm hco hgs (t := cleared tm instr m) rfl count
    (by rw [same.programKey]; exact prog) (same.resolves res) (by rw [same.shape]; exact hS)
    (fun k hk => by rw [same.canChange]; exact hW k hk)
    (svRel_slot (fun sh hm => by
      obtain ⟨d, hd, hs⟩ := hcache sh hm
      exact ⟨d, by rw [find_tableOf]; exact hd, hs⟩) rfl rfl)
    (by rw [same.legacyBuf]; exact hin) hreq hcode
    cu₀ hcu heapMax hbud
  have key : (tm.programKey? instr).isSome = true := by
    rw [show tm.programKey? instr = ctx.programKey? instr from (⟨facc, fkeys⟩ : Same ctx tm).programKey instr,
      prog]; rfl
  obtain ⟨tres, tcu⟩ := executeTopLevel_of_failedDispatch env tm instr cu₀ m top key hd fail.1
  refine ⟨_, executeTxn_fail bank tx a admit unseen hfee hload hsys hix budgetIxs room hcu₀ rfl tres,
    rfl, rfl, ?_⟩
  show (Svm.executeTopLevel env tm instr cu₀ m).cu = _
  rw [tcu, fail.2]
  rfl

end SolanaLift.Path
