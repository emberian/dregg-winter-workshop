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

With `runInstructions_step` these compose with a program leaf such as
`transfer_executeTopLevel` into the instruction loop of a real transaction.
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

end SolanaLift.Refine
