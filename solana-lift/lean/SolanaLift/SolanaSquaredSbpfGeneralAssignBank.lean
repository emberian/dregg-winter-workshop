-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralAssign

/-! From the posted wallet to executeTxn. The bank provides admission
(in particular the lifetime and rent sysvar), a fresh status-cache entry,
the actual wallet and System account, and successful account loading.
Fee validation, the native instruction and the post-execution check are
proved here. A change of owner precludes relying on the relaxed rent
exception. -/

namespace SolanaLift.SolanaSquared.SbpfGeneral.Assign.Request

open Svm SolanaLift.Refine
set_option autoImplicit false

variable (r : Request)

structure Loaded (bank : Bank) (a : Admitted) (sys : Account) : Prop where
  admitted : admitTxn bank r.message = .ok a
  unseen : (a.nonce.isNone && bank.alreadyProcessed r.message) = false
  payer : bank.account r.payer = some (wallet (r.balance + 5000))
  system : bank.account Pubkey.systemProgram = some sys
  native : sys.owner = Pubkey.nativeLoader
  rent : rentExemptMinimum a.rent 0 ≤ 128 * 2575
  load : (loadAccounts bank r.message a.keys (a.instructionContext r.message r.balance).accounts
    a.budget.loadedAccountsDataSizeLimit).2 = .ok ()

variable {bank : Bank} {a : Admitted} {sys : Account}

private theorem post_exempt {n : Nat} (pos : n ≠ 0) (rent : RentSysvar)
    (paid : rentExemptMinimum rent 0 ≤ n) (pre : RentState) (old : Nat) (relax : Bool) :
    rentTransitionAllowed pre
      (postRentState n 0 (rentExemptMinimum rent 0) pre old relax) = true := by
  simp [postRentState, Nat.not_lt.mpr paid, rentState, pos, paid, rentTransitionAllowed]

theorem debit (b : Bank) (rent : RentSysvar) (positive : r.balance ≠ 0)
    (paid : rentExemptMinimum rent 0 ≤ r.balance) :
    validateFeePayer b rent (wallet (r.balance + 5000)) r.message.signatureFee = .ok r.balance := by
  rw [fee]
  have enough : ¬ 5000 > r.balance + 5000 := by omega
  simp [validateFeePayer, wallet, show ByteArray.empty.size = 0 from rfl, enough,
    staticRentTransitionAllowed, post_exempt positive rent paid]

theorem balanced (b : Bank) (rent : RentSysvar) (system : Account)
    (free : r.payer ∉ reservedKeys) (positive : r.balance ≠ 0)
    (paid : rentExemptMinimum rent 0 ≤ r.balance) :
    checkAfter b rent r.message.staticKeys r.locks #[wallet (r.balance + 5000), system]
      (r.finished system).accounts r.balance = .ok () := by
  rw [(r.privileges free).1]
  have indices : (List.range r.message.staticKeys.size).filter
      (fun i => #[true, false].getD i false) = [0] := rfl
  unfold checkAfter
  simp only [indices, List.all_cons, List.all_nil, Bool.and_true, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero, ↓reduceIte]
  have after : (r.finished system).accounts.getD 0 default = r.changed := rfl
  simp only [after, changed, wallet, show ByteArray.empty.size = 0 from rfl,
    post_exempt positive rent paid, Bool.or_true, Bool.not_true, Bool.false_eq_true,
    ne_eq, not_true_eq_false, ↓reduceIte]

private theorem keys_of_admission (admitted : admitTxn bank r.message = .ok a) :
    a.keys = r.message.staticKeys := by
  have h := (admitTxn_ok admitted).1
  unfold Txn.admissionKeys at h
  simp only [show r.message.format.isV0 = false from rfl, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, show ∀ slot hashes account, r.message.lookupKeys slot hashes account = .ok #[] from
      fun _ _ _ => rfl, bind, Except.bind, Array.append_empty, pure, Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact (Except.ok.inj h).symm

set_option maxHeartbeats 800000 in
theorem bank_run (input : r.Loaded bank a sys)
    (free : r.payer ∉ reservedKeys) (fresh : r.owner ≠ Pubkey.systemProgram)
    (rent : 128 * 2575 ≤ r.balance) :
    executeTxn bank r.message = .ok (executedOk bank r.message a r.balance (r.finished sys) 2850) ∧
    a.before = #[wallet (r.balance + 5000), sys] ∧ a.writable = #[true, false] ∧
    a.budget.priorityFee = 0 ∧ r.message.signatureFee = 5000 := by
  obtain ⟨_, old, wr, budget⟩ := admitTxn_ok input.admitted
  have keys := r.keys_of_admission input.admitted
  rw [keys] at old wr
  have before : a.before = #[wallet (r.balance + 5000), sys] := by
    rw [old]
    simp [message, input.payer, input.system]
  have cheap : a.budget = { unitLimit := 3000 } := by
    have eq : (r.message.readBudget >>= fun p => p.resolve r.message) =
        .ok { unitLimit := 3000 } := by
      have read : r.message.readBudget = .ok (.instructions {}) := by rfl'
      rw [read]
      change BudgetRequest.sanitize {} r.message = _
      have cheapOnly : (r.message.instrs.filter fun ix =>
          (r.message.staticKeys[ix.programIdx]?.map cheapBuiltins.contains).getD false) =
          r.message.instrs := by
        apply Array.filter_eq_self.mpr
        intro ix hi
        have : ix = r.ix := by simpa [message] using hi
        rw [this]; rfl
      unfold BudgetRequest.sanitize
      simp only [cheapOnly]
      <;> rfl
    exact Except.ok.inj (budget.symm.trans eq)
  have start : a.instructionContext r.message r.balance = r.charged sys := by
    have accounts := instructionContext_accounts a r.message r.balance
      (by rw [before, keys]; rfl) (by rw [keys]; exact r.noSysvar free)
    rw [paidPayer, before] at accounts
    change (a.instructionContext r.message r.balance).accounts = #[wallet r.balance, sys] at accounts
    have instrData : (a.instructionContext r.message r.balance).txnInstrData = #[data r.owner] := by
      change r.message.instrs.map CompiledInstr.data = _
      simp [message, ix]
    suffices ∀ t : TxnCtx, t.keys = r.message.staticKeys → t.accounts = #[wallet r.balance, sys] →
        t.txnInstrData = #[data r.owner] →
        t = { r.charged sys with
          resizeDelta := t.resizeDelta, returnData := t.returnData
          stack := t.stack, trace := t.trace, currentIdx := t.currentIdx } from
      this (a.instructionContext r.message r.balance) keys accounts instrData
    rintro ⟨_,_,_,_,_,_,_,_⟩ hk ha hi
    dsimp only at hk ha hi
    subst_vars
    rfl
  have paid := Nat.le_trans input.rent rent
  have positive : r.balance ≠ 0 := by omega
  have locks : a.writable = r.locks := wr
  refine ⟨?_, before, locks.trans (r.privileges free).1, by rw [cheap]; rfl, r.fee⟩
  rw [executeTxn_admitted bank _ _ input.admitted input.unseen]
  refine executeAdmitted_of_run bank r.message a ?_ input.load ?_ ?_
  · have paidFee := r.debit bank a.rent positive paid
    rw [r.fee] at paidFee
    rw [before, cheap, r.fee, if_pos (show r.message.isWritableInMessage 0 = true from rfl),
      show (#[wallet (r.balance + 5000), sys][0]?).getD emptyAccount = wallet (r.balance + 5000) from rfl,
      show min (5000 + ({unitLimit := 3000} : ComputeBudget).priorityFee) (2^64 - 1) = 5000 by decide]
    exact paidFee
  · rw [start, cheap, locks]
    let env := a.executionEnv bank (r.charged sys).accounts
    exact runInstructions_step env r.message r.locks (r.charged sys) 3000 0 0
      (ix := r.ix) rfl (r.top env sys input.native free fresh 3000 (by decide))
  · rw [keys, locks, before]
    exact r.balanced bank a.rent sys free positive paid

#assert_std_axioms debit balanced bank_run

end SolanaLift.SolanaSquared.SbpfGeneral.Assign.Request
