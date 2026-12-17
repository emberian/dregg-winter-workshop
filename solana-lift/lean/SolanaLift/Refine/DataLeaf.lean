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
* `runInstructions_budget`: a run of ComputeBudget instructions in the
  instruction loop charges 150 units each and changes no account (`ranFrom`).
* `dataLeaf_executeAdmitted`: a transaction whose instructions are the leaf
  and ComputeBudget instructions, in any order, executes without error and
  stores the leaf's accounts written back.
* `dataLeaf_commit`: its commit is a run of changes from the bank's state to
  the next bank's: the leaf's, the fee payer's and no-ops.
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
    level to a certified program in a BPFLoader2 account whose key is not a
    precompile: if `Svm.bpfExecute` of the program on the transaction as the
    loader receives it (`cleared`) returns that transaction with its accounts
    written back, then `Svm.executeTopLevel` succeeds with that result, the
    instruction recorded and the stack popped.

    Program-independent: `hrun` is what a leaf proves (for the token leaves,
    `bpfExecute_of_run` with `deserialize_frame`). -/
theorem dataLeaf_executeTopLevel (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) {t : Svm.TxnCtx} {instr : Svm.InstrInfo}
    {pk : Svm.Pubkey} (prog : t.programKey? instr = some pk)
    (plain : Svm.precompiles.contains pk = false) (pa : ProgramAccount t instr elf)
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
  have pa' : ProgramAccount (pushed t instr index) instr elf := ⟨pa.account⟩
  have hd := dispatch_certified (Svm.executeInstrN 4 env) env rc
    (t := pushed t instr index) prog plain pa' cu
  rw [hrun] at hd
  have key : (t.programKey? instr).isSome = true := by rw [prog]; rfl
  have hacc' : ∀ i, i < instr.accounts.size →
      (cleared t instr index).accounts[idxOf instr i]? = some (a i) := hacc
  rw [executeTopLevel_of_dispatch env t instr cu index top.stack key top.trace top.noSysvar hd
    (writeBack_stack _ _ _ _ _)
    (instrLamports_congr instr fun j =>
      writeBack_lamports hacc' (fresh_distinct fresh) _ (Nat.le_refl _) j)]

/-! ## ComputeBudget instructions around the leaf -/

/-- A ComputeBudget instruction as the runtime holds it: the program's key and
    its account, owned by the native loader.

    Discharged by: the transaction's key list and the bank's builtin account. -/
structure BudgetIx (t : Svm.TxnCtx) (instr : Svm.InstrInfo) : Prop where
  prog : t.programKey? instr = some Svm.Pubkey.computeBudgetProgram
  acct : (t.accounts[instr.programIdx]?.map fun (p : Svm.Account) => p.owner) =
    some Svm.Pubkey.nativeLoader

theorem BudgetIx.account {t : Svm.TxnCtx} {instr : Svm.InstrInfo} (h : BudgetIx t instr) :
    ∃ p, t.accounts[instr.programIdx]? = some p ∧ p.owner = Svm.Pubkey.nativeLoader :=
  Option.map_eq_some_iff.1 h.acct

/-- A `BudgetIx` depends on the transaction only through its keys and the
    owners of its accounts. -/
theorem BudgetIx.congr {t t' : Svm.TxnCtx} {instr : Svm.InstrInfo} (hk : t'.keys = t.keys)
    (ho : ∀ j : Nat, (t'.accounts[j]?.map fun (p : Svm.Account) => p.owner) =
      t.accounts[j]?.map fun (p : Svm.Account) => p.owner)
    (h : BudgetIx t instr) : BudgetIx t' instr :=
  ⟨by show t'.keys[instr.programIdx]? = _; rw [hk]; exact h.prog, by rw [ho]; exact h.acct⟩

/-- The transaction after `k` top-level instructions from position `i` that
    changed no account. -/
def ranFrom (tx : Svm.Txn) (w : Array Bool) (t : Svm.TxnCtx) (i : Nat) : Nat → Svm.TxnCtx
  | 0 => t
  | k + 1 => ran (ranFrom tx w t i k) (tx.instrInfo w (tx.instrs.getD (i + k) default)) (i + k)

theorem ranFrom_fields (tx : Svm.Txn) (w : Array Bool) (t : Svm.TxnCtx) (i : Nat) :
    ∀ k, (ranFrom tx w t i k).accounts = t.accounts ∧ (ranFrom tx w t i k).keys = t.keys ∧
      (ranFrom tx w t i k).resizeDelta = t.resizeDelta ∧
      (ranFrom tx w t i k).trace.size = t.trace.size + k
  | 0 => ⟨rfl, rfl, rfl, rfl⟩
  | k + 1 => by
    obtain ⟨a, b, c, d⟩ := ranFrom_fields tx w t i k
    refine ⟨a, b, c, ?_⟩
    show ((ranFrom tx w t i k).trace.push _).size = _
    rw [Array.size_push, d, Nat.add_assoc]

theorem ranFrom_stack (tx : Svm.Txn) (w : Array Bool) {t : Svm.TxnCtx} (i : Nat) (h : t.stack = []) :
    ∀ k, (ranFrom tx w t i k).stack = []
  | 0 => h
  | _ + 1 => rfl

/-- **ComputeBudget instructions in the instruction loop.** From a top-level
    context, `k` ComputeBudget instructions at positions `i ..< i + k` each
    charge `Svm.computeBudgetUnits` and leave the accounts as they were. -/
theorem runInstructions_budget (env : Svm.ExecEnv) (tx : Svm.Txn) (w : Array Bool) (t : Svm.TxnCtx)
    (i : Nat) (hstack : t.stack = [])
    (hsys : t.keys.findIdx? (· = Svm.Pubkey.sysvarInstructions) = none) (cu : Nat) :
    ∀ k fuel, t.trace.size + k ≤ Svm.maxInstructionTraceLength →
      Svm.computeBudgetUnits * k ≤ cu →
      (∀ j, j < k → ∃ c, tx.instrs[i + j]? = some c ∧ BudgetIx t (tx.instrInfo w c)) →
      Svm.runInstructions env tx w t cu i (fuel + k) =
        Svm.runInstructions env tx w (ranFrom tx w t i k) (cu - Svm.computeBudgetUnits * k) (i + k) fuel
  | 0, _, _, _, _ => rfl
  | k + 1, fuel, room, hcu, hb => by
    rw [Nat.mul_succ] at hcu
    obtain ⟨c, hc, bud⟩ := hb k (by omega)
    obtain ⟨acc, keys, -, tr⟩ := ranFrom_fields tx w t i k
    have ih := runInstructions_budget env tx w t i hstack hsys cu k (fuel + 1) (by omega) (by omega)
      (fun j hj => hb j (by omega))
    have top : TopLevel (ranFrom tx w t i k) :=
      ⟨ranFrom_stack tx w i hstack k, by rw [tr]; omega, by rw [keys]; exact hsys⟩
    have bud' : BudgetIx (ranFrom tx w t i k) (tx.instrInfo w c) :=
      bud.congr keys (fun j => by rw [acc])
    have step := computeBudget_executeTopLevel env (ranFrom tx w t i k) (tx.instrInfo w c)
      (cu - Svm.computeBudgetUnits * k) (i + k) top bud'.prog bud'.account (by omega)
    have e : ranFrom tx w t i (k + 1) = ran (ranFrom tx w t i k) (tx.instrInfo w c) (i + k) := by
      show ran _ (tx.instrInfo w (tx.instrs.getD (i + k) default)) _ = _
      rw [Array.getD_eq_getD_getElem?, hc]
      rfl
    rw [show fuel + (k + 1) = fuel + 1 + k by omega, ih,
      runInstructions_step env tx w _ _ _ fuel hc step, e, Nat.mul_succ,
      show cu - Svm.computeBudgetUnits * k - Svm.computeBudgetUnits =
        cu - (Svm.computeBudgetUnits * k + Svm.computeBudgetUnits) by omega,
      show i + k + 1 = i + (k + 1) by omega]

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
    (pa : ProgramAccount (a.instructionContext tx L) (tx.instrInfo a.writable ix) elf)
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
  have hm : m < tx.instrs.size := by
    rcases Nat.lt_or_ge m tx.instrs.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hix; cases hix
  generalize hK : tx.instrs.size - (m + 1) = K at hcu₁ ⊢
  let ctx := a.instructionContext tx L
  let instr := tx.instrInfo a.writable ix
  let env := a.executionEnv bank ctx.accounts
  let n := instr.accounts.size
  obtain ⟨facc, fkeys, -, ftr⟩ := ranFrom_fields tx a.writable ctx 0 m
  have tr₀ : ctx.trace.size = 0 := rfl
  -- The ComputeBudget instructions before the leaf.
  have before := runInstructions_budget env tx a.writable ctx 0 rfl hsys a.budget.unitLimit m (K + 1)
    (by rw [tr₀]; omega) hcu₀ (fun j hj => by
      rw [Nat.zero_add]
      exact ⟨tx.instrs[j], Array.getElem?_eq_getElem (by omega),
        budgetIxs j _ (by omega) (Array.getElem?_eq_getElem (by omega))⟩)
  rw [Nat.zero_add] at before
  -- The leaf.
  let tm := ranFrom tx a.writable ctx 0 m
  have top : TopLevel tm := ⟨ranFrom_stack tx a.writable 0 rfl m, by rw [ftr, tr₀]; omega,
    by rw [fkeys]; exact hsys⟩
  have prog' : tm.programKey? instr = some pk := by
    show tm.keys[instr.programIdx]? = _; rw [fkeys]; exact prog
  have hacc' : ∀ i, i < n → tm.accounts[idxOf instr i]? = some (acc i) := by
    intro i hi; rw [facc]; exact hacc i hi
  have leaf := dataLeaf_executeTopLevel env rc prog' plain ⟨by rw [facc]; exact pa.account⟩ top
    (a.budget.unitLimit - Svm.computeBudgetUnits * m) m fresh hacc' hrun
  -- The ComputeBudget instructions after it.
  let W := writeBack (cleared tm instr m) instr B' acc n
  have hacc'' : ∀ i, i < n → (cleared tm instr m).accounts[idxOf instr i]? = some (acc i) := hacc'
  have wkeys := (writeBack_keys (cleared tm instr m) instr B' acc n).1
  have wacc : W.accounts = (writeBack ctx instr B' acc n).accounts :=
    writeBack_congr (t' := cleared tm instr m) facc instr B' acc n
  have after := runInstructions_budget env tx a.writable { W with stack := [] } (m + 1) rfl
    (by show W.keys.findIdx? _ = none; rw [wkeys]; show tm.keys.findIdx? _ = none; rw [fkeys]; exact hsys)
    cu' K 0
    (by
      show W.trace.size + K ≤ _
      rw [writeBack_trace]
      show (tm.trace.push _).size + K ≤ _
      rw [Array.size_push, ftr, tr₀]; omega)
    hcu₁ (fun j hj => by
      refine ⟨tx.instrs[m + 1 + j], Array.getElem?_eq_getElem (by omega), ?_⟩
      refine (budgetIxs (m + 1 + j) _ (by omega) (Array.getElem?_eq_getElem (by omega))).congr
        (by show W.keys = ctx.keys; rw [wkeys]; exact fkeys) (fun q => ?_)
      show (W.accounts[q]?.map _) = _
      rw [writeBack_map (fun p : Svm.Account => p.owner) (fun _ _ => rfl) hacc'' (fresh_distinct fresh) n
        (Nat.le_refl n) q]
      show (tm.accounts[q]?.map _) = _
      rw [facc])
  rw [Nat.zero_add] at after
  have loop : Svm.runInstructions env tx a.writable ctx a.budget.unitLimit 0 tx.instrs.size =
      ⟨ranFrom tx a.writable { W with stack := [] } (m + 1) K, cu' - Svm.computeBudgetUnits * K,
        .ok ()⟩ := by
    rw [show tx.instrs.size = K + 1 + m by omega, before, runInstructions_step env tx a.writable _ _ m K hix leaf,
      after]
    rfl
  obtain ⟨wfacc, -, -, -⟩ := ranFrom_fields tx a.writable { W with stack := [] } (m + 1) K
  have final : (ranFrom tx a.writable { W with stack := [] } (m + 1) K).accounts =
      (writeBack ctx instr B' acc n).accounts := wfacc.trans wacc
  have hctx := instructionContext_accounts a tx L hsize hsys
  have check := checkAfter_of_start bank a L
    (ranFrom tx a.writable { W with stack := [] } (m + 1) K).accounts hpos
    (fun i _ => by
      rw [final]
      have f := writeBack_fields (t := ctx) (buf := B') hacc (fresh_distinct fresh) sizes _ (Nat.le_refl _) i
      rw [show ctx.accounts = a.before.set! 0 (paidPayer a L) from hctx] at f
      exact f)
  exact ⟨_, executeAdmitted_of_run bank tx a hfee hload loop check, final⟩

/-! ## The bank -/

/-- The change the commit makes for account `i` of a data-only leaf. -/
def leafChange (acc : Nat → Svm.Account) (k : Nat → Svm.Pubkey) (B' : ByteArray) (i : Nat) :
    PanZk.Solana.Change :=
  ⟨keyOf (k i), some (ofSvm (acc i)),
    some (ofSvm { acc i with data := recordData B' (recOff acc i) (acc i).data.size })⟩

set_option maxHeartbeats 2000000 in
/-- **A data-only leaf in the bank.** For a transaction the runtime admits
    against bank `b` (unseen by its status cache), whose instruction `m` is a
    data-only instruction to a certified program and whose other instructions
    are ComputeBudget instructions (as in `dataLeaf_executeAdmitted`), at
    addresses `k i`, those other than the fee payer live: `Svm.executeTxn`
    executes it without error; committing it is a run of its changes from the
    bank's state to the next bank's state; the bank holds each of the leaf's
    accounts other than the fee payer before; each such writable account's
    change, its data replaced by its record's bytes, is among the changes; and
    every change is the fee payer's, leaves its account as it was, or is one of
    those. An account of the instruction may be the fee payer (an authority
    that signs and pays): its change is the fee payer's. -/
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
    (pa : ProgramAccount (a.instructionContext tx L) (tx.instrInfo a.writable ix) elf)
    {acc : Nat → Svm.Account} {k : Nat → Svm.Pubkey}
    (fresh : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      Svm.Serialize.duplicateOf (tx.instrInfo a.writable ix).accounts i
        ((tx.instrInfo a.writable ix).accounts.getD i default) = none)
    (hacc : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      (a.instructionContext tx L).accounts[idxOf (tx.instrInfo a.writable ix) i]? = some (acc i))
    (hkey : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      a.keys[idxOf (tx.instrInfo a.writable ix) i]? = some (k i))
    (live : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      idxOf (tx.instrInfo a.writable ix) i ≠ 0 → (acc i).lamports ≠ 0)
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
        b.account (k i) = some (acc i)) ∧
      (∀ i, i < (tx.instrInfo a.writable ix).accounts.size → idxOf (tx.instrInfo a.writable ix) i ≠ 0 →
        a.writable[idxOf (tx.instrInfo a.writable ix) i]? = some true →
        leafChange acc k B' i ∈ txnChanges b r) ∧
      (∀ c ∈ txnChanges b r, c.key = keyOf (a.keys.getD 0 default) ∨ c.old = c.new ∨
        ∃ i, i < (tx.instrInfo a.writable ix).accounts.size ∧ idxOf (tx.instrInfo a.writable ix) i ≠ 0 ∧
          c = leafChange acc k B' i) := by
  obtain ⟨hk, hbefore, -⟩ := admitTxn_ok admit
  have distinctKeys := admissionKeys_distinct hk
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
    budgetIxs room prog plain pa fresh hacc sizes hcu₀ hrun hcu₁
  have ctx := instructionContext_accounts a tx L hsize hsys
  have distinct := fresh_distinct fresh
  -- The bank holds each of the leaf's accounts.
  have before_at : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      idxOf (tx.instrInfo a.writable ix) i ≠ 0 →
      a.before[idxOf (tx.instrInfo a.writable ix) i]? = some (acc i) := by
    intro i hi hne
    have h := hacc i hi
    rw [ctx, set!_get? _ _ _ _ hpos, ite_eq_right (Ne.symm hne)] at h
    exact h
  have bank : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      idxOf (tx.instrInfo a.writable ix) i ≠ 0 → b.account (k i) = some (acc i) := by
    intro i hi hne
    have hv := before_at i hi hne
    rw [hbefore, Array.getElem?_map, hkey i hi] at hv
    have hv' : (b.account (k i)).getD Svm.emptyAccount = acc i := Option.some.inj hv
    cases e : b.account (k i) with
    | none => rw [e] at hv'; exact absurd (by rw [← hv']; rfl) (live i hi hne)
    | some u => rw [e] at hv'; rw [← hv']; rfl
  -- The accounts after.
  let W := writeBack (a.instructionContext tx L) (tx.instrInfo a.writable ix) B' acc
    (tx.instrInfo a.writable ix).accounts.size
  have written := writeBack_written (buf := B') hacc distinct _ (Nat.le_refl _)
  let r := executedRun b.toBank tx a L t' (cu' - Svm.computeBudgetUnits * (tx.instrs.size - (m + 1)))
  have after : r.after = W.accounts := hafter
  have stored : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      idxOf (tx.instrInfo a.writable ix) i ≠ 0 →
      ({ acc i with data := recordData B' (recOff acc i) (acc i).data.size } : Svm.Account).stored? =
        some { acc i with data := recordData B' (recOff acc i) (acc i).data.size } :=
    fun i hi hne => stored_live (live i hi hne)
  refine ⟨r, ?_, commitAccounts_run b _ r distinctKeys, bank, ?_, ?_⟩
  · rw [executeTxn_admitted b.toBank tx a admit unseen, exec]
    rfl
  · intro i hi hne hw
    rw [txnChanges, mem_commitChanges]
    have hlt : idxOf (tx.instrInfo a.writable ix) i < a.keys.size := by
      rcases Nat.lt_or_ge (idxOf (tx.instrInfo a.writable ix) i) a.keys.size with h | h
      · exact h
      · have hk₁ := hkey i hi
        rw [Array.getElem?_eq_none h] at hk₁; cases hk₁
    refine ⟨idxOf (tx.instrInfo a.writable ix) i, hlt, ?_⟩
    rw [show r.admitted = a from rfl, after, commitChange_of (hkey i hi) (written i hi) hw, bank i hi hne,
      stored i hi hne]
    exact List.mem_singleton_self _
  · intro c hc
    rw [txnChanges, mem_commitChanges] at hc
    obtain ⟨j, hj, hc⟩ := hc
    obtain ⟨kk, v, hk', hv, rfl⟩ := mem_commitChange hc
    change a.keys[j]? = some kk at hk'
    change r.after[j]? = some v at hv
    rw [after] at hv
    by_cases z : j = 0
    · subst z
      left
      show keyOf kk = keyOf (a.keys.getD 0 default)
      rw [Array.getD_eq_getD_getElem?, hk']
      rfl
    by_cases hm : ∃ m, m < (tx.instrInfo a.writable ix).accounts.size ∧
        idxOf (tx.instrInfo a.writable ix) m = j
    · obtain ⟨m, hm, rfl⟩ := hm
      rw [written m hm] at hv
      cases hv
      rw [hkey m hm] at hk'
      cases hk'
      right; right
      refine ⟨m, hm, z, ?_⟩
      rw [bank m hm z, stored m hm z]
      rfl
    · have hm' : ∀ m, m < (tx.instrInfo a.writable ix).accounts.size →
          idxOf (tx.instrInfo a.writable ix) m ≠ j := fun m h e => hm ⟨m, h, e⟩
      have untouched : W.accounts[j]? = (a.instructionContext tx L).accounts[j]? :=
        writeBack_other j _ hm'
      rw [untouched, ctx, set!_get? _ _ _ _ hpos, ite_eq_right (Ne.symm z), hbefore, Array.getElem?_map,
        hk'] at hv
      right; left
      show (b.account kk).map ofSvm = v.stored?.map ofSvm
      have hv' : (b.account kk).getD Svm.emptyAccount = v := Option.some.inj hv
      rw [← hv', get_stored]

end SolanaLift.Refine
