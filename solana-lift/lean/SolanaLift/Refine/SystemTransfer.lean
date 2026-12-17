import SolanaLift.Refine.Builtins
import SolanaLift.Refine.Records
import SolanaLift.Refine.Bank

/-!
# The System program's Transfer as a leaf of the runtime

The System program is built into the runtime: its logic is `Svm`'s own
`Svm.System.execute`, not bytecode. A real block's System transfers move
lamports from a signing, data-free, system-owned account to another account.

* `setLamports_ok`: the account rule `Svm.TxnCtx.setLamports` succeeds and
  replaces the lamports, when the program owns the account or adds to it.
* `systemTransfer_execute`: `System.execute` of a two-account Transfer moves
  the amount.
* `instrLamports_two`: the lamport sum the runtime balances over a
  two-account instruction.
* `systemTransfer_executeTopLevel`: at the top level, the instruction
  succeeds, charges 150 compute units, and leaves the account table with the
  two balances moved.
* `systemTransfer_commit`: a transaction of that instruction among
  ComputeBudget instructions executes without error and its commit is a run
  of changes: the two balances moved (`commitAt`), the fee payer's, and
  no-ops. The rent rule for each moved balance
  (`Svm.staticRentTransitionAllowed`) is a hypothesis, which the bank's rent
  sysvar and the two balances decide.
-/

namespace SolanaLift.Refine

set_option autoImplicit false

/-! ## The account rule for lamports -/

/-- **`setLamports` succeeds** on a writable account the program owns, or one
    whose lamports do not decrease, and replaces the lamports. -/
theorem setLamports_ok {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {i : Nat} {ia : Svm.InstrAccount}
    {a : Svm.Account} (L : Nat) (hia : instr.accounts[i]? = some ia)
    (hacc : t.accounts[ia.indexInTxn]? = some a)
    (own : t.isOwnedByCurrentProgram instr i = true ∨ a.lamports ≤ L) (wr : ia.isWritable = true) :
    t.setLamports instr i L = .ok (t.setAccount ia.indexInTxn { a with lamports := L }) := by
  have hacct := instrAcct_of hia hacc
  have hw : Svm.TxnCtx.isWritableIdx instr i = true := by
    simp [Svm.TxnCtx.isWritableIdx, hia, wr]
  have guard : ¬ (t.isOwnedByCurrentProgram instr i = false ∧ L < a.lamports) := by
    rintro ⟨h₁, h₂⟩
    rcases own with h | h
    · rw [h] at h₁; cases h₁
    · omega
  unfold Svm.TxnCtx.setLamports
  by_cases e : a.lamports = L
  · subst e
    have eta : ({ a with lamports := a.lamports } : Svm.Account) = a := rfl
    rw [eta, setAccount_self hacc]
    simp [hacct, hw]
    rfl
  · simp [hacct, hw, guard, e]
    rfl

/-! ## System's Transfer -/

namespace SysM
open Svm.System

theorem bind_ok {α β : Type} (x : M α) (g : α → M β) {s s' : Svm.TxnCtx × Svm.InstrInfo} {a : α}
    (h : x.run.run s = (.ok a, s')) : (x >>= g).run.run s = (g a).run.run s' := by
  simp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.run, StateT.bind, StateT.run,
    ExceptT.bindCont] at h ⊢
  rw [h]

theorem txn_run (t : Svm.TxnCtx) (i : Svm.InstrInfo) : (txn).run.run (t, i) = (.ok t, (t, i)) := rfl
theorem instr_run (t : Svm.TxnCtx) (i : Svm.InstrInfo) : (instr).run.run (t, i) = (.ok i, (t, i)) :=
  rfl

theorem requireAccts_run (n : Nat) (t : Svm.TxnCtx) (i : Svm.InstrInfo) (h : n ≤ i.accounts.size) :
    (requireAccts n).run.run (t, i) = (.ok (), (t, i)) := by
  have : ¬ i.accounts.size < n := by omega
  simp [requireAccts, bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont, StateT.bind,
    StateT.run, instr, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, Functor.map, StateT.map, pure, ExceptT.pure, StateT.pure, this]

theorem isSigner_run (j : Nat) (t : Svm.TxnCtx) (i : Svm.InstrInfo) (ia : Svm.InstrAccount)
    (h : i.accounts[j]? = some ia) : (isSigner j).run.run (t, i) = (.ok ia.isSigner, (t, i)) := by
  simp [isSigner, bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont, StateT.bind,
    StateT.run, instr, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, Functor.map, StateT.map, pure, ExceptT.pure, StateT.pure, h]

theorem acctAt_run (j : Nat) (t : Svm.TxnCtx) (i : Svm.InstrInfo) (idx : Nat) (a : Svm.Account)
    (h : t.instrAcct? i j = some (idx, a)) : (acctAt j).run.run (t, i) = (.ok a, (t, i)) := by
  simp [acctAt, bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont, StateT.bind,
    StateT.run, txn, instr, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift,
    MonadLift.monadLift, ExceptT.lift, Functor.map, StateT.map, pure, ExceptT.pure, StateT.pure, h]

theorem setLamports_run (j L : Nat) (t t' : Svm.TxnCtx) (i : Svm.InstrInfo)
    (h : t.setLamports i j L = .ok t') :
    (Svm.System.setLamports j L).run.run (t, i) = (.ok (), (t', i)) := by
  simp [Svm.System.setLamports, lift, setTxn, bind, ExceptT.bind, ExceptT.mk, ExceptT.run,
    ExceptT.bindCont, StateT.bind, StateT.run, txn, instr, get, getThe, MonadStateOf.get,
    StateT.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, StateT.map, pure,
    ExceptT.pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, h]

end SysM

set_option maxHeartbeats 1000000 in
/-- **System's Transfer moves the amount.** For a two-account Transfer whose
    first account signs, holds no data, is owned by the System program and has
    the amount, and whose second account can take it without overflow, both
    writable and distinct: `Svm.System.execute` succeeds and replaces the two
    balances. -/
theorem systemTransfer_execute (senv : Svm.System.Env) (t : Svm.TxnCtx) (instr : Svm.InstrInfo)
    {amt : Nat} {a₀ a₁ : Svm.Account}
    (dec : Svm.System.decode instr.data = some (.transfer amt))
    (count : instr.accounts.size = 2)
    (prog : t.programKey? instr = some Svm.Pubkey.systemProgram)
    (signer : (instr.accounts.getD 0 default).isSigner = true)
    (w₀ : (instr.accounts.getD 0 default).isWritable = true)
    (w₁ : (instr.accounts.getD 1 default).isWritable = true)
    (acc₀ : t.accounts[idxOf instr 0]? = some a₀) (acc₁ : t.accounts[idxOf instr 1]? = some a₁)
    (ne : idxOf instr 0 ≠ idxOf instr 1)
    (empty : a₀.data.size = 0) (owned : a₀.owner = Svm.Pubkey.systemProgram)
    (funds : amt ≤ a₀.lamports) (fits : a₁.lamports + amt < 2 ^ 64) :
    (Svm.System.execute senv instr.data).run.run (t, instr) =
      (.ok (), ((t.setAccount (idxOf instr 0) { a₀ with lamports := a₀.lamports - amt }).setAccount
        (idxOf instr 1) { a₁ with lamports := a₁.lamports + amt }, instr)) := by
  have hia₀ := getD_get? instr.accounts 0 (by omega)
  have hia₁ := getD_get? instr.accounts 1 (by omega)
  have hacct₀ := instrAcct_of hia₀ acc₀
  have own₀ : t.isOwnedByCurrentProgram instr 0 = true := by
    simp [Svm.TxnCtx.isOwnedByCurrentProgram, hacct₀, prog, owned]
  have set₀ := setLamports_ok (a₀.lamports - amt) hia₀ acc₀ (.inl own₀) w₀
  have acc₁' : (t.setAccount (idxOf instr 0) { a₀ with lamports := a₀.lamports - amt }).accounts[
      idxOf instr 1]? = some a₁ := by
    rw [setAccount_get _ acc₀, ite_eq_right ne]; exact acc₁
  have hacct₁ := instrAcct_of hia₁ acc₁'
  have set₁ := setLamports_ok (a₁.lamports + amt) hia₁ acc₁' (.inr (by omega)) w₁
  -- checkedSub 0 amt
  have sub : (Svm.System.checkedSub 0 amt).run.run (t, instr) =
      (.ok (), (t.setAccount (idxOf instr 0) { a₀ with lamports := a₀.lamports - amt }, instr)) := by
    unfold Svm.System.checkedSub
    rw [SysM.bind_ok _ _ (SysM.acctAt_run 0 t instr _ a₀ hacct₀)]
    have : ¬ amt > a₀.lamports := by omega
    simp only [this, ite_false]
    exact SysM.setLamports_run 0 _ t _ instr set₀
  have add : (Svm.System.checkedAdd 1 amt).run.run
      (t.setAccount (idxOf instr 0) { a₀ with lamports := a₀.lamports - amt }, instr) =
      (.ok (), ((t.setAccount (idxOf instr 0) { a₀ with lamports := a₀.lamports - amt }).setAccount
        (idxOf instr 1) { a₁ with lamports := a₁.lamports + amt }, instr)) := by
    unfold Svm.System.checkedAdd
    rw [SysM.bind_ok _ _ (SysM.acctAt_run 1 _ instr _ a₁ hacct₁)]
    have : ¬ a₁.lamports + amt ≥ 2 ^ 64 := by omega
    simp only [this, ite_false]
    exact SysM.setLamports_run 1 _ _ _ instr set₁
  have verified : (Svm.System.transferVerified amt 0 1).run.run (t, instr) =
      (.ok (), ((t.setAccount (idxOf instr 0) { a₀ with lamports := a₀.lamports - amt }).setAccount
        (idxOf instr 1) { a₁ with lamports := a₁.lamports + amt }, instr)) := by
    unfold Svm.System.transferVerified
    rw [SysM.bind_ok _ _ (SysM.acctAt_run 0 t instr _ a₀ hacct₀)]
    have c₁ : ¬ a₀.data.size ≠ 0 := by omega
    have c₂ : ¬ amt > a₀.lamports := by omega
    simp only [c₁, c₂, ite_false]
    rw [SysM.bind_ok _ _ sub]
    exact add
  have xfer : (Svm.System.transfer amt 0 1).run.run (t, instr) =
      (.ok (), ((t.setAccount (idxOf instr 0) { a₀ with lamports := a₀.lamports - amt }).setAccount
        (idxOf instr 1) { a₁ with lamports := a₁.lamports + amt }, instr)) := by
    unfold Svm.System.transfer
    rw [SysM.bind_ok _ _ (SysM.isSigner_run 0 t instr _ hia₀)]
    simp only [signer, Bool.not_true, Bool.false_eq_true, ite_false]
    exact verified
  unfold Svm.System.execute
  simp only [dec]
  rw [SysM.bind_ok _ _ (SysM.requireAccts_run 2 t instr (by omega))]
  exact xfer

/-! ## The lamport balance of a two-account instruction -/

theorem accounts_two (instr : Svm.InstrInfo) (count : instr.accounts.size = 2) :
    instr.accounts = #[instr.accounts.getD 0 default, instr.accounts.getD 1 default] := by
  apply Array.ext
  · simp [count]
  · intro i h₁ h₂
    simp at h₂
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [Array.getD_eq_getD_getElem?, count]

/-- The lamports the runtime balances over a two-account instruction naming
    two distinct accounts: their sum. -/
theorem instrLamports_two (t : Svm.TxnCtx) (instr : Svm.InstrInfo)
    (count : instr.accounts.size = 2) (ne : idxOf instr 0 ≠ idxOf instr 1) :
    t.instrLamports instr =
      ((t.accounts[idxOf instr 0]?.map fun (x : Svm.Account) => x.lamports).getD 0) +
        ((t.accounts[idxOf instr 1]?.map fun (x : Svm.Account) => x.lamports).getD 0) := by
  unfold Svm.TxnCtx.instrLamports
  rw [accounts_two instr count]
  dsimp only
  rw [← Array.forIn_toList]
  have ne' := Ne.symm ne
  simp only [idxOf, Array.getD_eq_getD_getElem?] at ne' ⊢
  simp [ne', Id.run]
  rfl

/-! ## At the top level -/

theorem system_not_precompile : Svm.Pubkey.systemProgram ∉ Svm.precompiles := by decide
theorem system_not_loader : Svm.Pubkey.systemProgram ∉ Svm.bpfLoaders := by decide
theorem system_ne_computeBudget : Svm.Pubkey.systemProgram ≠ Svm.Pubkey.computeBudgetProgram := by
  decide

/-- The System program's environment as `Svm.dispatch` builds it. -/
abbrev sysEnv (env : Svm.ExecEnv) : Svm.System.Env where
  sysvars := env.sysvars
  lastBlockhash := env.lastBlockhash
  allowPrefund := env.features.active Svm.Feature.create_account_allow_prefund

/-- The transaction as a builtin program receives it: pushed, return data cleared. -/
abbrev cleared (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (index : Nat) : Svm.TxnCtx :=
  { pushed t instr index with returnData := {} }

/-- The transaction after the top-level System transfer: the two balances
    moved, the instruction in the trace, the return data cleared. -/
def afterSystemTransfer (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (index : Nat) (a₀ a₁ : Svm.Account)
    (amt : Nat) : Svm.TxnCtx :=
  { (t.setAccount (idxOf instr 0) { a₀ with lamports := a₀.lamports - amt }).setAccount
      (idxOf instr 1) { a₁ with lamports := a₁.lamports + amt } with
    returnData := {}, trace := t.trace.push { instr, stackHeight := 1 }, currentIdx := index,
    stack := [] }

set_option maxHeartbeats 1000000 in
/-- **A System transfer at the top level.** For a two-account System Transfer
    of `amt` lamports from a signing, data-free, system-owned account that holds
    them to a distinct account that can take them, both writable, sent at the
    top level to the System program (an account of the native loader) with 150
    compute units available: `Svm.executeTopLevel` succeeds, charges
    `Svm.System.computeUnits`, and leaves the account table with the two
    balances moved.

    Discharged by: the transaction (`dec`, the account flags, the distinct
    positions, the program key and its native-loader account) and the bank
    (the two accounts' owner, data, lamports). -/
theorem systemTransfer_executeTopLevel (env : Svm.ExecEnv) (t : Svm.TxnCtx) (instr : Svm.InstrInfo)
    (cu index : Nat) (top : TopLevel t) {amt : Nat} {a₀ a₁ : Svm.Account}
    (dec : Svm.System.decode instr.data = some (.transfer amt))
    (count : instr.accounts.size = 2)
    (prog : t.programKey? instr = some Svm.Pubkey.systemProgram)
    (acct : ∃ p, t.accounts[instr.programIdx]? = some p ∧ p.owner = Svm.Pubkey.nativeLoader)
    (signer : (instr.accounts.getD 0 default).isSigner = true)
    (w₀ : (instr.accounts.getD 0 default).isWritable = true)
    (w₁ : (instr.accounts.getD 1 default).isWritable = true)
    (acc₀ : t.accounts[idxOf instr 0]? = some a₀) (acc₁ : t.accounts[idxOf instr 1]? = some a₁)
    (ne : idxOf instr 0 ≠ idxOf instr 1)
    (empty : a₀.data.size = 0) (owned : a₀.owner = Svm.Pubkey.systemProgram)
    (funds : amt ≤ a₀.lamports) (fits : a₁.lamports + amt < 2 ^ 64)
    (hcu : Svm.System.computeUnits ≤ cu) :
    Svm.executeTopLevel env t instr cu index =
      ⟨afterSystemTransfer t instr index a₀ a₁ amt, cu - Svm.System.computeUnits, .ok ()⟩ := by
  obtain ⟨p, hp, howner⟩ := acct
  have exec := systemTransfer_execute (t := cleared t instr index) (sysEnv env) instr dec count prog signer
    w₀ w₁ acc₀ acc₁ ne empty owned funds fits
  have hd : Svm.dispatch (Svm.executeInstrN 4 env) env (pushed t instr index) instr cu =
      ⟨((cleared t instr index).setAccount (idxOf instr 0) { a₀ with lamports := a₀.lamports - amt }).setAccount
        (idxOf instr 1) { a₁ with lamports := a₁.lamports + amt }, cu - Svm.System.computeUnits,
        .ok ()⟩ := by
    have prog' : (pushed t instr index).programKey? instr = some Svm.Pubkey.systemProgram := prog
    have hp' : (pushed t instr index).accounts[instr.programIdx]? = some p := hp
    have enough : ¬ Svm.System.computeUnits > cu := Nat.not_lt.2 hcu
    simp [Svm.dispatch, prog', hp', system_not_precompile, howner, system_not_loader,
      system_ne_computeBudget, Svm.consumeCu, enough]
    erw [exec]
    rfl
  have key : (t.programKey? instr).isSome = true := by rw [prog]; rfl
  have lam : ((((cleared t instr index).setAccount (idxOf instr 0) { a₀ with lamports := a₀.lamports - amt }).setAccount
      (idxOf instr 1) { a₁ with lamports := a₁.lamports + amt })).instrLamports instr =
      t.instrLamports instr := by
    have acc₁' : ((cleared t instr index).setAccount (idxOf instr 0) { a₀ with lamports := a₀.lamports - amt }).accounts[
        idxOf instr 1]? = some a₁ := by
      rw [setAccount_get _ (show (cleared t instr index).accounts[idxOf instr 0]? = some a₀ from acc₀), ite_eq_right ne]
      exact acc₁
    have acc₀' : (cleared t instr index).accounts[idxOf instr 0]? = some a₀ := acc₀
    rw [instrLamports_two _ instr count ne, instrLamports_two t instr count ne,
      setAccount_get _ acc₁', setAccount_get _ acc₁', setAccount_get _ acc₀', acc₀, acc₁]
    simp only [Ne.symm ne, ite_true, ite_false, Option.map_some, Option.getD_some]
    omega
  rw [executeTopLevel_of_dispatch env t instr cu index top.stack key top.trace top.noSysvar hd rfl lam]
  rfl

/-! ## The transaction and the bank -/

/-- A sum over a duplicate-free list in which `f` and `g` differ only at two
    of its members, where they add up the same. -/
theorem sum_map_two {l : List Nat} (nd : l.Nodup) {s r : Nat} (hs : s ∈ l) (hr : r ∈ l) (ne : s ≠ r)
    {f g : Nat → Nat} (same : ∀ j, j ≠ s → j ≠ r → f j = g j) (moved : f s + f r = g s + g r) :
    (l.map f).sum = (l.map g).sum := by
  have hr' : r ∈ l.erase s := (List.mem_erase_of_ne (Ne.symm ne)).2 hr
  have p : l.Perm (s :: r :: (l.erase s).erase r) :=
    (List.perm_cons_erase hs).trans (List.Perm.cons s (List.perm_cons_erase hr'))
  have rest : ∀ j ∈ (l.erase s).erase r, f j = g j := by
    intro j hj
    obtain ⟨jr, hj⟩ := (nd.erase s).mem_erase_iff.1 hj
    obtain ⟨js, -⟩ := nd.mem_erase_iff.1 hj
    exact same j js jr
  rw [(p.map f).sum_nat, (p.map g).sum_nat]
  simp only [List.map_cons, List.sum_cons, List.map_congr_left rest]
  omega

/-- The account table after the transfer: the two balances moved. -/
theorem afterSystemTransfer_get {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {index : Nat} {a₀ a₁ : Svm.Account}
    {amt : Nat} (acc₀ : t.accounts[idxOf instr 0]? = some a₀) (acc₁ : t.accounts[idxOf instr 1]? = some a₁)
    (ne : idxOf instr 0 ≠ idxOf instr 1) (j : Nat) :
    (afterSystemTransfer t instr index a₀ a₁ amt).accounts[j]? =
      if idxOf instr 1 = j then some { a₁ with lamports := a₁.lamports + amt }
      else if idxOf instr 0 = j then some { a₀ with lamports := a₀.lamports - amt } else t.accounts[j]? := by
  have acc₁' : (t.setAccount (idxOf instr 0) { a₀ with lamports := a₀.lamports - amt }).accounts[
      idxOf instr 1]? = some a₁ := by
    rw [setAccount_get _ acc₀, ite_eq_right ne]; exact acc₁
  show ((t.setAccount (idxOf instr 0) _).setAccount (idxOf instr 1) _).accounts[j]? = _
  rw [setAccount_get _ acc₁', setAccount_get _ acc₀]

set_option maxHeartbeats 4000000 in
/-- **A System transfer in the bank.** For a transaction the runtime admits
    against bank `b` (unseen by its status cache) whose instruction `m` is a
    System Transfer of `amt` lamports between two distinct writable accounts,
    from a signing, data-free, system-owned account `a₀` at `k₀` that holds
    them to an account `a₁` at `k₁` that can take them, and whose other
    instructions are ComputeBudget instructions, with a fee payer that
    validates and accounts that load: `Svm.executeTxn` executes it without
    error; committing it is a run of its changes from the bank's state to the
    next bank's; the two accounts' changes, their balances moved, are among
    them (`commitAt`: the bank's account before, the moved account after,
    none if it is left empty); and every change is the fee payer's, a no-op,
    or one of those two. The sender may be the fee payer: its change is then
    the fee payer's, fee and transfer together.

    Hypotheses beyond the instruction's (`dec`, the flags, the program key
    and its native-loader account, the accounts as the instruction context
    holds them; discharged by the transaction and the bank): `hfee`, `hload`
    (evaluations of `Svm.validateFeePayer` and `Svm.loadAccounts`), `hsys`,
    `budgetIxs`, `room`, the meter, and `rent₀`, `rent₁`: the runtime's rent
    rule for an account whose size did not change
    (`Svm.staticRentTransitionAllowed`) allows each balance's move. -/
theorem systemTransfer_commit (b : Svm.SlotBank) (tx : Svm.Txn) (a : Svm.Admitted)
    (admit : Svm.admitTxn b.toBank tx = .ok a)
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
    {amt : Nat} {a₀ a₁ : Svm.Account} {k₀ k₁ : Svm.Pubkey}
    (dec : Svm.System.decode (tx.instrInfo a.writable ix).data = some (.transfer amt))
    (count : (tx.instrInfo a.writable ix).accounts.size = 2)
    (prog : (a.instructionContext tx L).programKey? (tx.instrInfo a.writable ix) =
      some Svm.Pubkey.systemProgram)
    (acct : ∃ p, (a.instructionContext tx L).accounts[(tx.instrInfo a.writable ix).programIdx]? = some p ∧
      p.owner = Svm.Pubkey.nativeLoader)
    (signer : ((tx.instrInfo a.writable ix).accounts.getD 0 default).isSigner = true)
    (w₀ : ((tx.instrInfo a.writable ix).accounts.getD 0 default).isWritable = true)
    (w₁ : ((tx.instrInfo a.writable ix).accounts.getD 1 default).isWritable = true)
    (acc₀ : (a.instructionContext tx L).accounts[idxOf (tx.instrInfo a.writable ix) 0]? = some a₀)
    (acc₁ : (a.instructionContext tx L).accounts[idxOf (tx.instrInfo a.writable ix) 1]? = some a₁)
    (key₀ : a.keys[idxOf (tx.instrInfo a.writable ix) 0]? = some k₀)
    (key₁ : a.keys[idxOf (tx.instrInfo a.writable ix) 1]? = some k₁)
    (ne : idxOf (tx.instrInfo a.writable ix) 0 ≠ idxOf (tx.instrInfo a.writable ix) 1)
    (empty : a₀.data.size = 0) (owned : a₀.owner = Svm.Pubkey.systemProgram)
    (funds : amt ≤ a₀.lamports) (fits : a₁.lamports + amt < 2 ^ 64)
    (rent₀ : Svm.staticRentTransitionAllowed a.rent a₀.lamports (a₀.lamports - amt) a₀.data.size
      (b.features.active .relax_post_exec_min_balance_check) = true)
    (rent₁ : Svm.staticRentTransitionAllowed a.rent a₁.lamports (a₁.lamports + amt) a₁.data.size
      (b.features.active .relax_post_exec_min_balance_check) = true)
    (budget : Svm.computeBudgetUnits * (tx.instrs.size - 1) + Svm.System.computeUnits ≤
      a.budget.unitLimit) :
    ∃ r : Svm.ExecutedTxn,
      Svm.executeTxn b.toBank tx = .ok (.executed r none) ∧
      PanZk.Solana.run (stateOf b.account) (txnChanges b r) =
        some (stateOf (b.commitAccounts tx.numSignatures (.executed r none)).account) ∧
      commitAt b k₀ { a₀ with lamports := a₀.lamports - amt } ∈ txnChanges b r ∧
      commitAt b k₁ { a₁ with lamports := a₁.lamports + amt } ∈ txnChanges b r ∧
      (∀ c ∈ txnChanges b r, c.key = keyOf (a.keys.getD 0 default) ∨ c.old = c.new ∨
        c = commitAt b k₀ { a₀ with lamports := a₀.lamports - amt } ∨
        c = commitAt b k₁ { a₁ with lamports := a₁.lamports + amt }) := by
  have cb : Svm.computeBudgetUnits = 150 := rfl
  have cs : Svm.System.computeUnits = 150 := rfl
  rw [cb, cs] at budget
  have hm : m < tx.instrs.size := by
    rcases Nat.lt_or_ge m tx.instrs.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hix; cases hix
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
  have hctx := instructionContext_accounts a tx L hsize hsys
  -- The instruction where the loop reaches it.
  obtain ⟨facc, fkeys, -, ftr⟩ := ranFrom_fields tx a.writable (a.instructionContext tx L) 0 m
  have top : TopLevel (ranFrom tx a.writable (a.instructionContext tx L) 0 m) :=
    TopLevel.ranFrom ⟨rfl, (by show (0 : Nat) < Svm.maxInstructionTraceLength; decide), hsys⟩ 0 m (by
      rw [show (a.instructionContext tx L).trace.size = 0 from rfl]; omega)
  have leaf := systemTransfer_executeTopLevel (a.executionEnv b.toBank (a.instructionContext tx L).accounts)
    (ranFrom tx a.writable (a.instructionContext tx L) 0 m) (tx.instrInfo a.writable ix)
    (a.budget.unitLimit - Svm.computeBudgetUnits * m) m top dec count
    (by show (ranFrom _ _ _ _ _).keys[_]? = _; rw [fkeys]; exact prog)
    (by rw [facc]; exact acct) signer w₀ w₁ (by rw [facc]; exact acc₀) (by rw [facc]; exact acc₁) ne
    empty owned funds fits (by rw [cb, cs]; omega)
  -- What it leaves.
  have get := afterSystemTransfer_get (index := m) (amt := amt)
    (t := ranFrom tx a.writable (a.instructionContext tx L) 0 m) (by rw [facc]; exact acc₀)
    (by rw [facc]; exact acc₁) ne
  rw [facc] at get
  have hlt : ∀ j, (a.instructionContext tx L).accounts[j]?.isSome = true → j < a.keys.size := by
    intro j h
    rcases Nat.lt_or_ge j a.keys.size with l | g
    · exact l
    · rw [hctx, Array.getElem?_eq_none (by rw [Array.size_set!]; omega)] at h; cases h
  have lt₀ : idxOf (tx.instrInfo a.writable ix) 0 < a.keys.size := hlt _ (by rw [acc₀]; rfl)
  have lt₁ : idxOf (tx.instrInfo a.writable ix) 1 < a.keys.size := hlt _ (by rw [acc₁]; rfl)
  have startD : ∀ j, ((a.before.set! 0 (paidPayer a L)).getD j default) =
      ((a.instructionContext tx L).accounts.getD j default) := fun j => by rw [hctx]
  have afterD : ∀ j, ((afterSystemTransfer (ranFrom tx a.writable (a.instructionContext tx L) 0 m)
      (tx.instrInfo a.writable ix) m a₀ a₁ amt).accounts.getD j default) =
      if idxOf (tx.instrInfo a.writable ix) 1 = j then { a₁ with lamports := a₁.lamports + amt }
      else if idxOf (tx.instrInfo a.writable ix) 0 = j then { a₀ with lamports := a₀.lamports - amt }
      else (a.instructionContext tx L).accounts.getD j default := by
    intro j
    simp only [Array.getD_eq_getD_getElem?, get j]
    split
    · rfl
    · split <;> rfl
  have start₀ : (a.instructionContext tx L).accounts.getD (idxOf (tx.instrInfo a.writable ix) 0) default = a₀ := by
    rw [Array.getD_eq_getD_getElem?, acc₀]; rfl
  have start₁ : (a.instructionContext tx L).accounts.getD (idxOf (tx.instrInfo a.writable ix) 1) default = a₁ := by
    rw [Array.getD_eq_getD_getElem?, acc₁]; rfl
  -- The check after execution.
  have wr₀ : a.writable.getD (idxOf (tx.instrInfo a.writable ix) 0) false = true := by
    have ixs : 1 < ix.accounts.size := by
      have := count; simp [Svm.Txn.instrInfo] at this; omega
    exact (instrInfo_writable tx a.writable ix 0 (by omega)).symm.trans w₀
  have wr₁ : a.writable.getD (idxOf (tx.instrInfo a.writable ix) 1) false = true := by
    have ixs : 1 < ix.accounts.size := by
      have := count; simp [Svm.Txn.instrInfo] at this; omega
    exact (instrInfo_writable tx a.writable ix 1 (by omega)).symm.trans w₁
  have check := checkAfter_of_fields b.toBank a L
    (afterSystemTransfer (ranFrom tx a.writable (a.instructionContext tx L) 0 m)
      (tx.instrInfo a.writable ix) m a₀ a₁ amt).accounts hpos
    (fun j _ => by
      rw [afterD, startD]
      split
      · rename_i e; subst e; rw [start₁]; exact ⟨rfl, rfl⟩
      · split
        · rename_i e; subst e; rw [start₀]; exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩)
    (fun j _ _ => by
      rw [afterD, startD]
      split
      · rename_i e; subst e; rw [start₁]; exact .inr rent₁
      · split
        · rename_i e; subst e; rw [start₀]; exact .inr rent₀
        · exact .inl rfl)
    (by
      apply sum_map_two ((List.nodup_range).filter _)
        (List.mem_filter.2 ⟨List.mem_range.2 lt₀, wr₀⟩) (List.mem_filter.2 ⟨List.mem_range.2 lt₁, wr₁⟩) ne
      · intro j h₀ h₁
        rw [afterD, startD, ite_eq_right (Ne.symm h₁), ite_eq_right (Ne.symm h₀)]
      · rw [afterD, afterD, startD, startD, ite_eq_right (Ne.symm ne), ite_eq_left rfl, ite_eq_left rfl,
          start₀, start₁]
        show a₀.lamports + a₁.lamports = (a₀.lamports - amt) + (a₁.lamports + amt)
        omega)
  obtain ⟨t', exec, hafter⟩ := executeAdmitted_leaf b.toBank tx a hfee hload hsys hix budgetIxs room
    (by rw [cb]; omega) leaf rfl
    (by show (ranFrom tx a.writable (a.instructionContext tx L) 0 m).keys = _; rw [fkeys]; rfl)
    (by show ((ranFrom tx a.writable (a.instructionContext tx L) 0 m).trace.push _).size = _
        rw [Array.size_push, ftr, show (a.instructionContext tx L).trace.size = 0 from rfl, Nat.zero_add])
    (fun j => by
      rw [get]
      split
      · rename_i e; subst e; rw [acc₁]; rfl
      · split
        · rename_i e; subst e; rw [acc₀]; rfl
        · rfl)
    (by rw [cb, cs]; omega) check
  -- The commit.
  obtain ⟨r, exec', runC, mem, cls, -, -⟩ := commit_of_after b tx a admit unseen exec (n := 2)
    (idx := fun i => idxOf (tx.instrInfo a.writable ix) i) (k := fun i => if i = 0 then k₀ else k₁)
    (new := fun i => if i = 0 then { a₀ with lamports := a₀.lamports - amt }
      else { a₁ with lamports := a₁.lamports + amt })
    (fun i hi => by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact key₀
      · exact key₁)
    (fun i hi => by
      rw [hafter, get]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rw [ite_eq_right (Ne.symm ne), ite_eq_left rfl]; rfl
      · rw [ite_eq_left rfl]; rfl)
    (fun j z hm => by
      rw [hafter, get, ite_eq_right (hm 1 (by decide)), ite_eq_right (hm 0 (by decide)), hctx,
        set!_get? _ _ _ _ hpos, ite_eq_right (Ne.symm z)])
  refine ⟨r, exec', runC, mem 0 (by decide) (getD_true wr₀), mem 1 (by decide) (getD_true wr₁), ?_⟩
  intro c hc
  rcases cls c hc with h | h | ⟨i, hi, rfl⟩
  · exact .inl h
  · exact .inr (.inl h)
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))

end SolanaLift.Refine
