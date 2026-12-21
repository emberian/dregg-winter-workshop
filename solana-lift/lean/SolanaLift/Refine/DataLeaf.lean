import SolanaLift.Refine.Bank
import SolanaLift.Refine.SystemTransfer

/-!
# Leaves that change only account data, from the instruction to the bank

A program run that changes nothing but bytes inside its accounts' data (a
token transfer, a mint, a burn, most of what real programs do to accounts
they own) is read back by the runtime as `writeBack`: each account of the
instruction with its data replaced by its record's bytes in the buffer the
program left (`deserialize_frame`), and `bpfExecute_of_run` turns the run into
`Svm.bpfExecute`'s result. This file carries that result to the bank, for any
number of accounts and any certified program, in the transaction shape real
blocks have: the leaf's instruction among ComputeBudget instructions.

* `writeBack_map`, `writeBack_fields`: the write-back touches only data.
* `dataLeaf_executeTopLevel`: such an instruction at the top level succeeds,
  with its accounts written back, the instruction recorded and the stack
  popped.
* `dataLeaf_executeAdmitted`: a transaction whose instructions are the leaf
  and ComputeBudget instructions, in any order, executes without error and
  stores the leaf's accounts written back (`executeAdmitted_leaf`).
* `dataLeaf_commit`: its commit is a run of changes from the bank's state to
  the next bank's: the leaf's, the fee payer's and no-ops
  (`commit_of_after`).
-/

namespace SolanaLift.Refine

set_option autoImplicit false

/-! ## The write-back changes only data -/

theorem setAccount_stack (t : Svm.TxnCtx) (idx : Nat) (v : Svm.Account) :
    (t.setAccount idx v).stack = t.stack := rfl

theorem writeBack_stack (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (buf : ByteArray)
    (a : Nat → Svm.Account) : ∀ i, (writeBack t instr buf a i).stack = t.stack
  | 0 => rfl
  | i + 1 => writeBack_stack t instr buf a i

theorem writeBack_trace (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (buf : ByteArray)
    (a : Nat → Svm.Account) : ∀ i, (writeBack t instr buf a i).trace = t.trace
  | 0 => rfl
  | i + 1 => writeBack_trace t instr buf a i

/-- The write-back depends on the transaction only through its accounts. -/
theorem writeBack_congr {t t' : Svm.TxnCtx} (h : t'.accounts = t.accounts) (instr : Svm.InstrInfo)
    (buf : ByteArray) (a : Nat → Svm.Account) :
    ∀ i, (writeBack t' instr buf a i).accounts = (writeBack t instr buf a i).accounts
  | 0 => h
  | i + 1 => by
    show (writeBack t' instr buf a i).accounts.set! _ _ = (writeBack t instr buf a i).accounts.set! _ _
    rw [writeBack_congr h instr buf a i]

/-- Replacing an account by one with the same value of `f` keeps `f` of every entry. -/
theorem setAccount_map {β : Type} (f : Svm.Account → β) {t : Svm.TxnCtx} {idx : Nat}
    {a v : Svm.Account} (hacc : t.accounts[idx]? = some a) (hv : f v = f a) (j : Nat) :
    ((t.setAccount idx v).accounts[j]?.map f) = t.accounts[j]?.map f := by
  rw [setAccount_get v hacc]
  split
  · rename_i h
    subst h
    rw [hacc]
    simp [hv]
  · rfl

/-- Every entry keeps every field `f` that does not read the data through the
    write-back. -/
theorem writeBack_map {β : Type} (f : Svm.Account → β)
    (hf : ∀ (x : Svm.Account) (d : ByteArray), f { x with data := d } = f x)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {buf : ByteArray} {a : Nat → Svm.Account} {n : Nat}
    (hacc : ∀ i, i < n → t.accounts[idxOf instr i]? = some (a i))
    (distinct : ∀ j m, j < m → m < n → idxOf instr j ≠ idxOf instr m) :
    ∀ i, i ≤ n → ∀ j : Nat,
      ((writeBack t instr buf a i).accounts[j]?.map f) = t.accounts[j]?.map f := by
  intro i
  induction i with
  | zero => intro _ j; rfl
  | succ i ih =>
    intro hi j
    rw [writeBack, setAccount_map f (v := { a i with data := recordData buf (recOff a i) (a i).data.size })
      (writeBack_get (buf := buf) hacc distinct i i (Nat.le_refl i) (by omega)) (hf _ _), ih (by omega)]

/-- Every entry keeps its lamports through the write-back. -/
theorem writeBack_lamports {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {buf : ByteArray}
    {a : Nat → Svm.Account} {n : Nat}
    (hacc : ∀ i, i < n → t.accounts[idxOf instr i]? = some (a i))
    (distinct : ∀ j m, j < m → m < n → idxOf instr j ≠ idxOf instr m) :
    ∀ i, i ≤ n → ∀ j : Nat,
      ((writeBack t instr buf a i).accounts[j]?.map fun (x : Svm.Account) => x.lamports) =
        t.accounts[j]?.map fun (x : Svm.Account) => x.lamports :=
  writeBack_map (fun x => x.lamports) (fun _ _ => rfl) hacc distinct

/-- Every entry keeps its lamports and owner through the write-back, and its
    data size when each record's data bytes have the account's size. -/
theorem writeBack_fields {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {buf : ByteArray}
    {a : Nat → Svm.Account} {n : Nat}
    (hacc : ∀ i, i < n → t.accounts[idxOf instr i]? = some (a i))
    (distinct : ∀ j m, j < m → m < n → idxOf instr j ≠ idxOf instr m)
    (sizes : ∀ i, i < n → (recordData buf (recOff a i) (a i).data.size).size = (a i).data.size) :
    ∀ i, i ≤ n → ∀ j : Nat,
      ((writeBack t instr buf a i).accounts.getD j default).lamports =
          (t.accounts.getD j default).lamports ∧
        ((writeBack t instr buf a i).accounts.getD j default).data.size =
          (t.accounts.getD j default).data.size ∧
        ((writeBack t instr buf a i).accounts.getD j default).owner =
          (t.accounts.getD j default).owner := by
  intro i
  induction i with
  | zero => intro _ j; exact ⟨rfl, rfl, rfl⟩
  | succ i ih =>
    intro hi j
    have cur := writeBack_get (buf := buf) hacc distinct i i (Nat.le_refl i) (by omega)
    obtain ⟨l, s, o⟩ := ih (by omega) j
    rw [writeBack]
    simp only [Array.getD_eq_getD_getElem?] at l s o ⊢
    rw [setAccount_get _ cur]
    by_cases e : idxOf instr i = j
    · subst e
      rw [ite_eq_left rfl]
      rw [cur] at l s o
      simp only [Option.getD_some] at l s o ⊢
      exact ⟨l, (sizes i (by omega)).trans s, o⟩
    · rw [ite_eq_right e]
      exact ⟨l, s, o⟩

/-- Account `m`'s entry after the write-back holds its new data. -/
theorem writeBack_written {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {buf : ByteArray}
    {a : Nat → Svm.Account} {n : Nat}
    (hacc : ∀ i, i < n → t.accounts[idxOf instr i]? = some (a i))
    (distinct : ∀ j m, j < m → m < n → idxOf instr j ≠ idxOf instr m) :
    ∀ i, i ≤ n → ∀ m, m < i → (writeBack t instr buf a i).accounts[idxOf instr m]? =
      some { a m with data := recordData buf (recOff a m) (a m).data.size } := by
  intro i
  induction i with
  | zero => intro _ m hm; omega
  | succ i ih =>
    intro hi m hm
    rw [writeBack, setAccount_get _ (writeBack_get (buf := buf) hacc distinct i i (Nat.le_refl i) (by omega))]
    by_cases e : m = i
    · subst e; rw [ite_eq_left rfl]
    · have lt : m < i := by omega
      rw [ite_eq_right (fun h => distinct m i lt (by omega) h.symm)]
      exact ih (by omega) m lt

/-- Entries no account of the instruction names are untouched. -/
theorem writeBack_other {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {buf : ByteArray}
    {a : Nat → Svm.Account} (j : Nat) :
    ∀ i, (∀ m, m < i → idxOf instr m ≠ j) → (writeBack t instr buf a i).accounts[j]? = t.accounts[j]? := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro h
    rw [writeBack]
    show (((writeBack t instr buf a i).accounts.set! _ _))[j]? = _
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, ite_eq_right (h i (by omega)),
      ih (fun m hm => h m (by omega))]

/-! ## At the top level -/

set_option maxHeartbeats 1000000 in
/-- **A data-only instruction at the top level.** For an instruction whose
    positions are all first references resolving to `a i`, sent at the top
    level to a certified deployed program (`Deployed`) whose key is not a
    precompile: if `Svm.bpfExecute` of the program on the transaction as the
    loader receives it (`cleared`) returns that transaction with its accounts
    written back, then `Svm.executeTopLevel` succeeds with that result, the
    instruction recorded and the stack popped.

    Program-independent: `hrun` is what a leaf proves (for the token leaves,
    `bpfExecute_of_run` with `deserialize_frame`). -/
theorem dataLeaf_executeTopLevel (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) {t : Svm.TxnCtx} {instr : Svm.InstrInfo}
    {pk : Svm.Pubkey} (prog : t.programKey? instr = some pk)
    (plain : Svm.precompiles.contains pk = false) (dep : Deployed env t instr elf)
    (top : TopLevel t) (cu index : Nat) {a : Nat → Svm.Account}
    (fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (a i))
    {B' : ByteArray} {cu' : Nat}
    (hrun : Svm.bpfExecute (Svm.executeInstrN 4 env) env (cleared t instr index) instr cu
        ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
      ⟨writeBack (cleared t instr index) instr B' a instr.accounts.size, cu', .ok ()⟩) :
    Svm.executeTopLevel env t instr cu index =
      ⟨{ writeBack (cleared t instr index) instr B' a instr.accounts.size with stack := [] }, cu',
        .ok ()⟩ := by
  have hd := dispatch_deployed (Svm.executeInstrN 4 env) env rc
    (t := pushed t instr index) prog plain (dep.congr rfl rfl) cu
  rw [hrun] at hd
  have key : (t.programKey? instr).isSome = true := by rw [prog]; rfl
  have hacc' : ∀ i, i < instr.accounts.size →
      (cleared t instr index).accounts[idxOf instr i]? = some (a i) := hacc
  rw [executeTopLevel_of_dispatch env t instr cu index top.stack key top.trace top.noSysvar hd
    (writeBack_stack _ _ _ _ _)
    (instrLamports_congr instr fun j =>
      writeBack_lamports hacc' (fresh_distinct fresh) _ (Nat.le_refl _) j)]

/-! ## The program data the bank supplies -/

/-- **The program data of an upgradeable program the transaction names.** When the instruction
    context holds the program at position `i`, the transaction does not list its program-data
    account `pd`, and the bank holds that account with lamports, the execution environment of the
    transaction finds it: the `hpda` of `Deployed.v3`. -/
theorem executableAccount_held (a : Svm.Admitted) (bank : Svm.Bank) (tx : Svm.Txn) (L : Nat)
    {i : Nat} {p pda : Svm.Account} {pd : Svm.Pubkey}
    (hp : (a.instructionContext tx L).accounts[i]? = some p)
    (owner : p.owner = Svm.Pubkey.bpfLoaderUpgradeable)
    (state : Svm.LoaderState.decode p.data = some (.program pd)) (unlisted : pd ∉ a.keys)
    (held : bank.account pd = some pda) (funded : pda.lamports ≠ 0) :
    (a.executionEnv bank (a.instructionContext tx L).accounts).executableAccount
      (a.instructionContext tx L) pd = some pda := by
  have none_ : (a.instructionContext tx L).keys.findIdx? (· = pd) = none := by
    rw [Array.findIdx?_eq_none_iff]
    intro x hx
    simp only [decide_eq_false_iff_not]
    rintro rfl
    exact unlisted hx
  have here : (pd, pda) ∈ (a.executionEnv bank (a.instructionContext tx L).accounts).executables := by
    simp only [Svm.Admitted.executionEnv, Array.mem_filterMap]
    exact ⟨p, Array.mem_of_getElem? hp, by simp [Svm.programDataOf, owner, state, unlisted, held]⟩
  have only : ∀ q ∈ (a.executionEnv bank (a.instructionContext tx L).accounts).executables,
      q.1 = pd → q = (pd, pda) := by
    intro q hq e
    simp only [Svm.Admitted.executionEnv, Array.mem_filterMap] at hq
    obtain ⟨x, -, hx⟩ := hq
    simp only [bind, Option.bind_eq_some_iff] at hx
    obtain ⟨k, -, hx⟩ := hx
    split at hx
    · simp at hx
    · simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at hx
      obtain ⟨v, hv, eq⟩ := hx
      subst eq
      have key : k = pd := e
      subst key
      rw [held] at hv
      cases hv
      rfl
  have found : (a.executionEnv bank (a.instructionContext tx L).accounts).executables.find? (·.1 = pd) =
      some (pd, pda) := by
    cases h : (a.executionEnv bank (a.instructionContext tx L).accounts).executables.find? (·.1 = pd) with
    | none =>
      rw [Array.find?_eq_none] at h
      exact absurd (by simp) (h _ here)
    | some q =>
      rw [only q (Array.mem_of_find?_eq_some h) (by simpa using Array.find?_some h)]
  simp [Svm.ExecEnv.executableAccount, none_, found, funded]

/-! ## The transaction -/

set_option maxHeartbeats 2000000 in
/-- **A transaction of one data-only instruction among ComputeBudget
    instructions.** For an admitted transaction with a fee payer that
    validates with `L` left and accounts that load, whose instruction `m` is a
    data-only instruction to a certified program (as in
    `dataLeaf_executeTopLevel`, with each record's data keeping its account's
    size) and whose other instructions are ComputeBudget instructions:
    `Svm.executeAdmitted` executes it without error and stores the
    instruction context's accounts written back.

    `hrun` is the leaf's run where the loop reaches it: after the `m`
    ComputeBudget instructions before it (`ranFrom`, which keeps the accounts,
    keys and growth total of the instruction context), with their units
    charged. `hcu₀`, `hcu₁`: the meter covers the ComputeBudget instructions
    before and after the leaf. The check after execution passes by
    `checkAfter_of_start`: the write-back keeps every account's lamports,
    owner and size. -/
theorem dataLeaf_executeAdmitted (bank : Svm.Bank) (tx : Svm.Txn) (a : Svm.Admitted) {elf : ByteArray}
    (rc : RuntimeCertificate bank.features elf) {L : Nat}
    (hfee : (if tx.isWritableInMessage 0 then
        Svm.validateFeePayer bank a.rent (a.before[0]?.getD Svm.emptyAccount)
          (min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1))
      else .error .accountNotFound) = .ok L)
    (hload : (Svm.loadAccounts bank tx a.keys (a.instructionContext tx L).accounts
      a.budget.loadedAccountsDataSizeLimit).2 = .ok ())
    (hsize : a.before.size = a.keys.size) (hpos : 0 < a.before.size)
    (hsys : a.keys.findIdx? (· = Svm.Pubkey.sysvarInstructions) = none)
    {ix : Svm.CompiledInstr} {m : Nat} (hix : tx.instrs[m]? = some ix)
    (budgetIxs : ∀ j c, j ≠ m → tx.instrs[j]? = some c →
      BudgetIx (a.instructionContext tx L) (tx.instrInfo a.writable c))
    (room : tx.instrs.size ≤ Svm.maxInstructionTraceLength)
    {pk : Svm.Pubkey}
    (prog : (a.instructionContext tx L).programKey? (tx.instrInfo a.writable ix) = some pk)
    (plain : Svm.precompiles.contains pk = false)
    (dep : Deployed (a.executionEnv bank (a.instructionContext tx L).accounts)
      (a.instructionContext tx L) (tx.instrInfo a.writable ix) elf)
    {acc : Nat → Svm.Account}
    (fresh : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      Svm.Serialize.duplicateOf (tx.instrInfo a.writable ix).accounts i
        ((tx.instrInfo a.writable ix).accounts.getD i default) = none)
    (hacc : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      (a.instructionContext tx L).accounts[idxOf (tx.instrInfo a.writable ix) i]? = some (acc i))
    {B' : ByteArray} {cu' : Nat}
    (sizes : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      (recordData B' (recOff acc i) (acc i).data.size).size = (acc i).data.size)
    (hcu₀ : Svm.computeBudgetUnits * m ≤ a.budget.unitLimit)
    (hrun : Svm.bpfExecute (Svm.executeInstrN 4 (a.executionEnv bank (a.instructionContext tx L).accounts))
        (a.executionEnv bank (a.instructionContext tx L).accounts)
        (cleared (ranFrom tx a.writable (a.instructionContext tx L) 0 m) (tx.instrInfo a.writable ix) m)
        (tx.instrInfo a.writable ix) (a.budget.unitLimit - Svm.computeBudgetUnits * m)
        ⟨rc.loaded, rc.loaded.toProgram bank.features⟩ false =
      ⟨writeBack (cleared (ranFrom tx a.writable (a.instructionContext tx L) 0 m)
          (tx.instrInfo a.writable ix) m)
        (tx.instrInfo a.writable ix) B' acc (tx.instrInfo a.writable ix).accounts.size, cu', .ok ()⟩)
    (hcu₁ : Svm.computeBudgetUnits * (tx.instrs.size - (m + 1)) ≤ cu') :
    ∃ t', Svm.executeAdmitted bank tx a = .ok (executedOk bank tx a L t'
        (cu' - Svm.computeBudgetUnits * (tx.instrs.size - (m + 1)))) ∧
      t'.accounts = (writeBack (a.instructionContext tx L) (tx.instrInfo a.writable ix) B' acc
        (tx.instrInfo a.writable ix).accounts.size).accounts := by
  let ctx := a.instructionContext tx L
  let instr := tx.instrInfo a.writable ix
  let n := instr.accounts.size
  have hm : m < tx.instrs.size := by
    rcases Nat.lt_or_ge m tx.instrs.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hix; cases hix
  obtain ⟨facc, fkeys, -, ftr⟩ := ranFrom_fields tx a.writable ctx 0 m
  let tm := ranFrom tx a.writable ctx 0 m
  have top : TopLevel tm := TopLevel.ranFrom ⟨rfl, (by show (0 : Nat) < Svm.maxInstructionTraceLength; decide), hsys⟩ 0 m (by
    show ctx.trace.size + m < _
    rw [show ctx.trace.size = 0 from rfl]; omega)
  have prog' : tm.programKey? instr = some pk := by
    show tm.keys[instr.programIdx]? = _; rw [fkeys]; exact prog
  have hacc' : ∀ i, i < n → tm.accounts[idxOf instr i]? = some (acc i) := by
    intro i hi; rw [facc]; exact hacc i hi
  have leaf := dataLeaf_executeTopLevel (a.executionEnv bank ctx.accounts) rc prog' plain (dep.congr facc fkeys) top
    (a.budget.unitLimit - Svm.computeBudgetUnits * m) m fresh hacc' hrun
  let W := writeBack (cleared tm instr m) instr B' acc n
  have hacc'' : ∀ i, i < n → (cleared tm instr m).accounts[idxOf instr i]? = some (acc i) := hacc'
  have wacc : W.accounts = (writeBack ctx instr B' acc n).accounts :=
    writeBack_congr (t' := cleared tm instr m) facc instr B' acc n
  have hctx := instructionContext_accounts a tx L hsize hsys
  obtain ⟨t', exec, after⟩ := executeAdmitted_leaf bank tx a hfee hload hsys hix budgetIxs room hcu₀ leaf rfl
    (by show W.keys = _; rw [(writeBack_keys (cleared tm instr m) instr B' acc n).1]; exact fkeys)
    (by show W.trace.size = _; rw [writeBack_trace]; show (tm.trace.push _).size = _
        rw [Array.size_push, ftr, show ctx.trace.size = 0 from rfl, Nat.zero_add])
    (fun q => by
      show (W.accounts[q]?.map _) = _
      rw [writeBack_map (fun p : Svm.Account => p.owner) (fun _ _ => rfl) hacc'' (fresh_distinct fresh) n
        (Nat.le_refl n) q]
      show (tm.accounts[q]?.map _) = _
      rw [facc])
    hcu₁
    (checkAfter_of_start bank a L _ hpos (fun i _ => by
      show ((W.accounts).getD i default).lamports = _ ∧ _
      rw [wacc]
      have f := writeBack_fields (t := ctx) (buf := B') hacc (fresh_distinct fresh) sizes _ (Nat.le_refl _) i
      rw [show ctx.accounts = a.before.set! 0 (paidPayer a L) from hctx] at f
      exact f))
  exact ⟨t', exec, after.trans wacc⟩

/-! ## The bank -/

/-- A leaf account the bank holds keeps its lamports through a data change,
    so its commit change is `leafChange`. -/
theorem commitAt_leafChange (b : Svm.SlotBank) {acc : Nat → Svm.Account} {k : Nat → Svm.Pubkey}
    (B' : ByteArray) {i : Nat} (held : b.account (k i) = some (acc i)) (live : (acc i).lamports ≠ 0) :
    commitAt b (k i) { acc i with data := recordData B' (recOff acc i) (acc i).data.size } =
      leafChange acc k B' i := by
  rw [commitAt, held, stored_live (show ({ acc i with
    data := recordData B' (recOff acc i) (acc i).data.size } : Svm.Account).lamports ≠ 0 from live)]
  rfl

/-- A leaf account whose record keeps its data makes no change at commit. -/
theorem commitAt_kept (b : Svm.SlotBank) {v : Svm.Account} {k : Svm.Pubkey} (held : b.account k = v.stored?) :
    (commitAt b k v).old = (commitAt b k v).new := by
  show (b.account k).map ofSvm = v.stored?.map ofSvm
  rw [held]

set_option maxHeartbeats 2000000 in
/-- **A data-only leaf in the bank.** For a transaction the runtime admits
    against bank `b` (unseen by its status cache), whose instruction `m` is a
    data-only instruction to a certified program and whose other instructions
    are ComputeBudget instructions (as in `dataLeaf_executeAdmitted`), its
    accounts at addresses `k i`: `Svm.executeTxn` executes it without error;
    committing it is a run of its changes from the bank's state to the next
    bank's state; the bank holds each of the leaf's accounts other than the
    fee payer as the instruction found it; each writable account's change is
    `commitAt` of the account with its record's data; and every change is the
    fee payer's, leaves its account as it was, or is one of those. An account
    of the instruction may be the fee payer (an authority that signs and
    pays): its change is the fee payer's. When the instruction leaves the fee
    payer's data as it was, the fee payer's change is `commitAt` of the fee
    payer charged (`paidPayer`).

    `commitAt_leafChange` turns the change of a held account with lamports
    into `leafChange`; `commitAt_kept` makes the change of one whose record
    kept its data a no-op. -/
theorem dataLeaf_commit (b : Svm.SlotBank) (tx : Svm.Txn) (a : Svm.Admitted) {elf : ByteArray}
    (rc : RuntimeCertificate b.features elf) (admit : Svm.admitTxn b.toBank tx = .ok a)
    (unseen : (a.nonce.isNone && b.toBank.alreadyProcessed tx) = false) {L : Nat}
    (hfee : (if tx.isWritableInMessage 0 then
        Svm.validateFeePayer b.toBank a.rent (a.before[0]?.getD Svm.emptyAccount)
          (min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1))
      else .error .accountNotFound) = .ok L)
    (hload : (Svm.loadAccounts b.toBank tx a.keys (a.instructionContext tx L).accounts
      a.budget.loadedAccountsDataSizeLimit).2 = .ok ())
    (hsys : a.keys.findIdx? (· = Svm.Pubkey.sysvarInstructions) = none)
    {ix : Svm.CompiledInstr} {m : Nat} (hix : tx.instrs[m]? = some ix)
    (budgetIxs : ∀ j c, j ≠ m → tx.instrs[j]? = some c →
      BudgetIx (a.instructionContext tx L) (tx.instrInfo a.writable c))
    (room : tx.instrs.size ≤ Svm.maxInstructionTraceLength)
    {pk : Svm.Pubkey}
    (prog : (a.instructionContext tx L).programKey? (tx.instrInfo a.writable ix) = some pk)
    (plain : Svm.precompiles.contains pk = false)
    (dep : Deployed (a.executionEnv b.toBank (a.instructionContext tx L).accounts)
      (a.instructionContext tx L) (tx.instrInfo a.writable ix) elf)
    {acc : Nat → Svm.Account} {k : Nat → Svm.Pubkey}
    (fresh : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      Svm.Serialize.duplicateOf (tx.instrInfo a.writable ix).accounts i
        ((tx.instrInfo a.writable ix).accounts.getD i default) = none)
    (hacc : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      (a.instructionContext tx L).accounts[idxOf (tx.instrInfo a.writable ix) i]? = some (acc i))
    (hkey : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      a.keys[idxOf (tx.instrInfo a.writable ix) i]? = some (k i))
    {B' : ByteArray} {cu' : Nat}
    (sizes : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      (recordData B' (recOff acc i) (acc i).data.size).size = (acc i).data.size)
    (hcu₀ : Svm.computeBudgetUnits * m ≤ a.budget.unitLimit)
    (hrun : Svm.bpfExecute
        (Svm.executeInstrN 4 (a.executionEnv b.toBank (a.instructionContext tx L).accounts))
        (a.executionEnv b.toBank (a.instructionContext tx L).accounts)
        (cleared (ranFrom tx a.writable (a.instructionContext tx L) 0 m) (tx.instrInfo a.writable ix) m)
        (tx.instrInfo a.writable ix) (a.budget.unitLimit - Svm.computeBudgetUnits * m)
        ⟨rc.loaded, rc.loaded.toProgram b.features⟩ false =
      ⟨writeBack (cleared (ranFrom tx a.writable (a.instructionContext tx L) 0 m)
          (tx.instrInfo a.writable ix) m)
        (tx.instrInfo a.writable ix) B' acc (tx.instrInfo a.writable ix).accounts.size, cu', .ok ()⟩)
    (hcu₁ : Svm.computeBudgetUnits * (tx.instrs.size - (m + 1)) ≤ cu') :
    ∃ r : Svm.ExecutedTxn,
      Svm.executeTxn b.toBank tx = .ok (.executed r none) ∧
      PanZk.Solana.run (stateOf b.account) (txnChanges b r) =
        some (stateOf (b.commitAccounts tx.numSignatures (.executed r none)).account) ∧
      (∀ i, i < (tx.instrInfo a.writable ix).accounts.size → idxOf (tx.instrInfo a.writable ix) i ≠ 0 →
        b.account (k i) = (acc i).stored?) ∧
      (∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
        a.writable[idxOf (tx.instrInfo a.writable ix) i]? = some true →
        commitAt b (k i) { acc i with data := recordData B' (recOff acc i) (acc i).data.size } ∈
          txnChanges b r) ∧
      (∀ c ∈ txnChanges b r, c.key = keyOf (a.keys.getD 0 default) ∨ c.old = c.new ∨
        ∃ i, i < (tx.instrInfo a.writable ix).accounts.size ∧
          c = commitAt b (k i) { acc i with data := recordData B' (recOff acc i) (acc i).data.size }) ∧
      ((∀ i, i < (tx.instrInfo a.writable ix).accounts.size → idxOf (tx.instrInfo a.writable ix) i = 0 →
          recordData B' (recOff acc i) (acc i).data.size = (acc i).data) →
        (∀ c ∈ txnChanges b r, c.key = keyOf (a.keys.getD 0 default) →
          c = commitAt b (a.keys.getD 0 default) (paidPayer a L)) ∧
        (a.writable[0]? = some true →
          commitAt b (a.keys.getD 0 default) (paidPayer a L) ∈ txnChanges b r)) := by
  obtain ⟨hk, hbefore, -⟩ := admitTxn_ok admit
  have hsize : a.before.size = a.keys.size := by rw [hbefore, Array.size_map]
  have payer : (a.before[0]?.getD Svm.emptyAccount).lamports ≠ 0 := by
    split at hfee
    · exact (validateFeePayer_ok hfee).1
    · cases hfee
  have hpos : 0 < a.before.size := by
    rcases Nat.eq_zero_or_pos a.before.size with e | p
    · exfalso; apply payer; rw [Array.getElem?_eq_none (by omega)]; rfl
    · exact p
  obtain ⟨t', exec, hafter⟩ := dataLeaf_executeAdmitted b.toBank tx a rc hfee hload hsize hpos hsys hix
    budgetIxs room prog plain dep fresh hacc sizes hcu₀ hrun hcu₁
  have ctx := instructionContext_accounts a tx L hsize hsys
  have written := writeBack_written (buf := B') hacc (fresh_distinct fresh) _ (Nat.le_refl _)
  obtain ⟨r, exec', runC, mem, cls, payerOf, payerIn⟩ := commit_of_after b tx a admit unseen exec
    (idx := idxOf (tx.instrInfo a.writable ix)) hkey
    (fun i hi => by rw [hafter]; exact written i hi)
    (fun j z hm => by
      rw [hafter, writeBack_other j _ hm, ctx, set!_get? _ _ _ _ hpos, ite_eq_right (Ne.symm z)])
  refine ⟨r, exec', runC, fun i hi hne => ?_, mem, cls, fun kept => ?_⟩
  · have hv := hacc i hi
    rw [ctx, set!_get? _ _ _ _ hpos, ite_eq_right (Ne.symm hne), hbefore, Array.getElem?_map,
      hkey i hi] at hv
    have hv' : (b.account (k i)).getD Svm.emptyAccount = acc i := Option.some.inj hv
    rw [← hv', get_stored]
  · -- The fee payer's account after: the instruction context's, its data kept.
    have ctx0 : (a.instructionContext tx L).accounts[0]? = some (paidPayer a L) := by
      rw [ctx, set!_get? _ _ _ _ hpos, ite_eq_left rfl]
    have at0 : t'.accounts[0]? = some (paidPayer a L) := by
      rw [hafter]
      by_cases hm : ∃ m, m < (tx.instrInfo a.writable ix).accounts.size ∧ idxOf (tx.instrInfo a.writable ix) m = 0
      · obtain ⟨m, hm, e⟩ := hm
        have w := written m hm
        rw [e, kept m hm e] at w
        have h := hacc m hm
        rw [e, ctx0] at h
        rw [w, ← Option.some.inj h]
      · rw [writeBack_other 0 _ (fun m h e => hm ⟨m, h, e⟩), ctx0]
    refine ⟨fun c hc hk0 => ?_, fun hw => payerIn _ at0 hw⟩
    obtain ⟨v, hv, rfl⟩ := payerOf c hc hk0
    rw [at0] at hv
    cases hv
    rfl

end SolanaLift.Refine
