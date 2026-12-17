import SolanaLift.Refine.Builtins
import SolanaLift.Refine.Records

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

end SolanaLift.Refine
