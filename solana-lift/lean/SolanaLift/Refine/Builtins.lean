import SolanaLift.Refine.Transaction

/-!
# Builtin instructions as leaves

Most mainnet transactions begin with instructions to the ComputeBudget
program. At execution time the runtime does nothing with them but charge 150
compute units (their requests were read during admission, `Svm.Txn.readBudget`).

* `ran`: the transaction after a top-level instruction that changed no
  account: the instruction in the trace, the return data cleared.
* `computeBudget_executeTopLevel`: a top-level ComputeBudget instruction with
  150 units available succeeds, charges 150 units and changes no account.
* `TopLevel.ran`: the next instruction again finds a top-level context.

* `BudgetIx`, `ranFrom`, `runInstructions_budget`: a run of ComputeBudget
  instructions in the instruction loop charges 150 units each and changes no
  account.
* `executeAdmitted_leaf`: a transaction whose instructions are one leaf and
  ComputeBudget instructions, in any order, executes without error and
  stores the accounts the leaf left, when those pass the check after
  execution. Program-independent: `dataLeaf_executeAdmitted` and
  `systemTransfer_executeAdmitted` are its instances.
-/

namespace SolanaLift.Refine

set_option autoImplicit false

/-- The transaction after a top-level instruction that changed no account. -/
def ran (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (index : Nat) : Svm.TxnCtx :=
  { t with returnData := {}, trace := t.trace.push { instr, stackHeight := 1 }, currentIdx := index,
           stack := [] }

theorem computeBudget_not_precompile :
    Svm.Pubkey.computeBudgetProgram ∉ Svm.precompiles := by decide

theorem computeBudget_not_loader : Svm.Pubkey.computeBudgetProgram ∉ Svm.bpfLoaders := by decide

/-- **A ComputeBudget instruction at the top level** charges
    `Svm.computeBudgetUnits` and changes no account.

    Discharged by: the transaction (the program key and its native-loader
    account), the meter, and `TopLevel`. -/
theorem computeBudget_executeTopLevel (env : Svm.ExecEnv) (t : Svm.TxnCtx) (instr : Svm.InstrInfo)
    (cu index : Nat) (top : TopLevel t)
    (prog : t.programKey? instr = some Svm.Pubkey.computeBudgetProgram)
    (acct : ∃ p, t.accounts[instr.programIdx]? = some p ∧ p.owner = Svm.Pubkey.nativeLoader)
    (hcu : Svm.computeBudgetUnits ≤ cu) :
    Svm.executeTopLevel env t instr cu index =
      ⟨ran t instr index, cu - Svm.computeBudgetUnits, .ok ()⟩ := by
  obtain ⟨p, hp, howner⟩ := acct
  have hd : Svm.dispatch (Svm.executeInstrN 4 env) env (pushed t instr index) instr cu =
      ⟨{ pushed t instr index with returnData := {} }, cu - Svm.computeBudgetUnits, .ok ()⟩ := by
    have prog' : (pushed t instr index).programKey? instr = some Svm.Pubkey.computeBudgetProgram :=
      prog
    have hp' : (pushed t instr index).accounts[instr.programIdx]? = some p := hp
    have enough : ¬ Svm.computeBudgetUnits > cu := Nat.not_lt.2 hcu
    simp [Svm.dispatch, prog', hp', computeBudget_not_precompile, howner, computeBudget_not_loader,
      Svm.consumeCu, enough]
  have key : (t.programKey? instr).isSome = true := by rw [prog]; rfl
  rw [executeTopLevel_of_dispatch env t instr cu index top.stack key top.trace top.noSysvar hd rfl
    rfl]
  rfl

/-- After such an instruction the transaction is again a top-level context,
    while the trace has room. -/
theorem TopLevel.ran {t : Svm.TxnCtx} (top : TopLevel t) (instr : Svm.InstrInfo) (index : Nat)
    (room : t.trace.size + 1 < Svm.maxInstructionTraceLength) : TopLevel (ran t instr index) :=
  ⟨rfl, by show (t.trace.push _).size < _; rw [Array.size_push]; exact room, top.noSysvar⟩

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


/-- The context where the loop reaches instruction `m` after `m` instructions
    that changed no account is a top-level context, while the trace has room. -/
theorem TopLevel.ranFrom {tx : Svm.Txn} {w : Array Bool} {t : Svm.TxnCtx} (top : TopLevel t) (i m : Nat)
    (room : t.trace.size + m < Svm.maxInstructionTraceLength) : TopLevel (ranFrom tx w t i m) := by
  obtain ⟨-, keys, -, tr⟩ := ranFrom_fields tx w t i m
  exact ⟨ranFrom_stack tx w i top.stack m, by rw [tr]; exact room, by rw [keys]; exact top.noSysvar⟩

set_option maxHeartbeats 1000000 in
/-- **A transaction of one instruction among ComputeBudget instructions.** For
    an admitted transaction with a fee payer that validates with `L` left and
    accounts that load, whose instructions other than `m` are ComputeBudget
    instructions: if instruction `m`, run where the loop reaches it (after
    the ComputeBudget instructions before it, `ranFrom`, with their units
    charged), succeeds at the top level with `T`, a top-level context with
    the transaction's keys, its trace one longer, and every account's owner
    kept, and `T`'s accounts pass the check after execution, then
    `Svm.executeAdmitted` executes the transaction without error and stores
    `T`'s accounts.

    Program-independent: the leaves supply `leaf` (`dataLeaf_executeTopLevel`,
    `systemTransfer_executeTopLevel`) and `hcheck` (`checkAfter_of_start`,
    `checkAfter_of_moved`). `hcu₀`, `hcu₁`: the meter covers the ComputeBudget
    instructions before and after it. -/
theorem executeAdmitted_leaf (bank : Svm.Bank) (tx : Svm.Txn) (a : Svm.Admitted) {L : Nat}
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
    {T : Svm.TxnCtx} {cu' : Nat}
    (leaf : Svm.executeTopLevel (a.executionEnv bank (a.instructionContext tx L).accounts)
      (ranFrom tx a.writable (a.instructionContext tx L) 0 m) (tx.instrInfo a.writable ix)
      (a.budget.unitLimit - Svm.computeBudgetUnits * m) m = ⟨T, cu', .ok ()⟩)
    (stack : T.stack = []) (keys : T.keys = a.keys) (trace : T.trace.size = m + 1)
    (owners : ∀ j : Nat, (T.accounts[j]?.map fun (p : Svm.Account) => p.owner) =
      (a.instructionContext tx L).accounts[j]?.map fun (p : Svm.Account) => p.owner)
    (hcu₁ : Svm.computeBudgetUnits * (tx.instrs.size - (m + 1)) ≤ cu')
    (hcheck : Svm.checkAfter bank a.rent a.keys a.writable a.before T.accounts L = .ok ()) :
    ∃ t', Svm.executeAdmitted bank tx a = .ok (executedOk bank tx a L t'
        (cu' - Svm.computeBudgetUnits * (tx.instrs.size - (m + 1)))) ∧
      t'.accounts = T.accounts := by
  have hm : m < tx.instrs.size := by
    rcases Nat.lt_or_ge m tx.instrs.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hix; cases hix
  generalize hK : tx.instrs.size - (m + 1) = K at hcu₁ ⊢
  have tr₀ : (a.instructionContext tx L).trace.size = 0 := rfl
  have before := runInstructions_budget (a.executionEnv bank (a.instructionContext tx L).accounts) tx
    a.writable (a.instructionContext tx L) 0 rfl hsys a.budget.unitLimit m (K + 1)
    (by rw [tr₀]; omega) hcu₀ (fun j hj => by
      rw [Nat.zero_add]
      exact ⟨tx.instrs[j], Array.getElem?_eq_getElem (by omega),
        budgetIxs j _ (by omega) (Array.getElem?_eq_getElem (by omega))⟩)
  rw [Nat.zero_add] at before
  have after := runInstructions_budget (a.executionEnv bank (a.instructionContext tx L).accounts) tx
    a.writable T (m + 1) stack (by rw [keys]; exact hsys) cu' K 0 (by rw [trace]; omega) hcu₁
    (fun j hj => ⟨tx.instrs[m + 1 + j], Array.getElem?_eq_getElem (by omega),
      (budgetIxs (m + 1 + j) _ (by omega) (Array.getElem?_eq_getElem (by omega))).congr keys owners⟩)
  rw [Nat.zero_add] at after
  have loop : Svm.runInstructions (a.executionEnv bank (a.instructionContext tx L).accounts) tx
      a.writable (a.instructionContext tx L) a.budget.unitLimit 0 tx.instrs.size =
      ⟨ranFrom tx a.writable T (m + 1) K, cu' - Svm.computeBudgetUnits * K, .ok ()⟩ := by
    rw [show tx.instrs.size = K + 1 + m by omega, before, runInstructions_step _ tx a.writable _ _ m K hix leaf,
      after]
    rfl
  obtain ⟨facc, -, -, -⟩ := ranFrom_fields tx a.writable T (m + 1) K
  exact ⟨_, executeAdmitted_of_run bank tx a hfee hload loop (by rw [facc]; exact hcheck), facc⟩

end SolanaLift.Refine
