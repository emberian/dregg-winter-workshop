import SolanaLift.Refine.Instruction
import Svm.Spec.Txn.Execute

/-!
# From a top-level instruction to the transaction

`Svm.executeAdmitted` charges the fee payer, loads the accounts, runs the
instructions, and then checks that no writable account became rent paying
and that the writable accounts' lamports add up as before (`Svm.checkAfter`).

* `checkAfter_of_fields`, program-independent: if every account ends with
  the data size and owner it had when the instructions started, each
  writable balance stays or moves as the rent rule allows, and the writable
  balances add up as at the start, the check after execution passes;
  `checkAfter_of_start` is the case of unchanged balances.
* `executeAdmitted_of_run`, program-independent: a transaction whose fee
  payer validates, whose accounts load, whose instruction loop succeeds and
  whose result passes the check is `executed` without error, and its `after`
  accounts are the loop's. `runInstructions_step` and `runInstructions_done`
  compose the loop from one top-level result per instruction.
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf SolanaLift SolanaLift.Transfer PanZk.Solana
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound

set_option autoImplicit false

/-! ## The check after execution -/

/-- An account whose lamports and size did not change makes an allowed rent
    transition. `hr`: under the relaxed rule, an account that counted as rent
    exempt before is treated as unchanged. -/
theorem rent_same (lam size min : Nat) (relax relaxed : Bool)
    (hr : relax = true → Svm.preRentState lam size min relax = .rentExempt → relaxed = true) :
    Svm.rentTransitionAllowed (Svm.preRentState lam size min relax)
      (Svm.postRentState lam size min (Svm.preRentState lam size min relax) lam relaxed) = true := by
  by_cases h0 : lam = 0
  · simp [Svm.preRentState, Svm.postRentState, Svm.rentState, Svm.rentTransitionAllowed, h0]
  · by_cases h1 : lam ≥ min
    · simp [Svm.preRentState, Svm.postRentState, Svm.rentState, Svm.rentTransitionAllowed, h0, h1,
        Nat.not_lt.2 h1]
    · cases relax
      · simp [Svm.preRentState, Svm.postRentState, Svm.rentState, Svm.rentTransitionAllowed, h0, h1]
      · have pre : Svm.preRentState lam size min true = .rentExempt := by
          simp [Svm.preRentState, Svm.rentState, h0, h1]
        have := hr rfl pre
        subst this
        rw [pre]
        simp [Svm.postRentState, Svm.rentTransitionAllowed, h0, Nat.lt_of_not_ge h1]

/-- The fee payer as the instructions find it. -/
def paidPayer (a : Svm.Admitted) (L : Nat) : Svm.Account :=
  { (a.before[0]?.getD Svm.emptyAccount) with lamports := L }

/-- Without an instructions sysvar among the keys, the accounts the
    instructions start from are the accounts before with the fee payer
    charged. -/
theorem instructionContext_accounts (a : Svm.Admitted) (tx : Svm.Txn) (L : Nat)
    (hsize : a.before.size = a.keys.size)
    (hsys : a.keys.findIdx? (· = Svm.Pubkey.sysvarInstructions) = none) :
    (a.instructionContext tx L).accounts = a.before.set! 0 (paidPayer a L) := by
  rw [Array.findIdx?_eq_none_iff] at hsys
  unfold Svm.Admitted.instructionContext paidPayer
  apply Array.ext
  · simp
  · intro i h₁ h₂
    rw [Array.getElem_mapIdx]
    have lt : i < a.keys.size := by
      simp only [Array.size_mapIdx, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at h₁
      omega
    have ne : ¬ a.keys.getD i default = Svm.Pubkey.sysvarInstructions := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem lt]
      have := hsys a.keys[i] (Array.getElem_mem lt)
      simpa using this
    rw [ite_eq_right ne]

/-- Under the relaxed rule the post-execution state reads `pre = rentExempt`
    itself, so a relaxed flag that also requires it is the same flag. -/
theorem postRentState_relaxed (l s mn pl : Nat) (p : Svm.RentState) (r : Bool) :
    Svm.postRentState l s mn p pl (r && decide (p = .rentExempt)) = Svm.postRentState l s mn p pl r := by
  unfold Svm.postRentState
  by_cases h : p = .rentExempt <;> simp [h]

/-- **Accounts that keep their size and owner pass the check after execution
    when the rent rule and the lamport sum hold.** `after` is compared with
    the accounts the instructions started from (the accounts before, with
    the fee payer charged): every account keeps its data size and owner;
    each writable account keeps its lamports or makes a transition the rent
    rule allows (`Svm.staticRentTransitionAllowed`, the runtime's rule for an
    account whose size did not change); and the writable accounts' lamports
    add up as when the instructions started. -/
theorem checkAfter_of_fields (bank : Svm.Bank) (a : Svm.Admitted) (L : Nat) (after : Array Svm.Account)
    (hpos : 0 < a.before.size)
    (fields : ∀ i, i < a.keys.size →
      (after.getD i default).data.size = ((a.before.set! 0 (paidPayer a L)).getD i default).data.size ∧
      (after.getD i default).owner = ((a.before.set! 0 (paidPayer a L)).getD i default).owner)
    (rent : ∀ i, i < a.keys.size → a.writable.getD i false = true →
      (after.getD i default).lamports = ((a.before.set! 0 (paidPayer a L)).getD i default).lamports ∨
      Svm.staticRentTransitionAllowed a.rent ((a.before.set! 0 (paidPayer a L)).getD i default).lamports
        (after.getD i default).lamports ((a.before.set! 0 (paidPayer a L)).getD i default).data.size
        (bank.features.active .relax_post_exec_min_balance_check) = true)
    (sum : (((List.range a.keys.size).filter fun i => a.writable.getD i false).map fun i =>
        ((a.before.set! 0 (paidPayer a L)).getD i default).lamports).sum =
      (((List.range a.keys.size).filter fun i => a.writable.getD i false).map fun i =>
        (after.getD i default).lamports).sum) :
    Svm.checkAfter bank a.rent a.keys a.writable a.before after L = .ok () := by
  -- The start accounts against the accounts before.
  have start : ∀ i, ((a.before.set! 0 (paidPayer a L)).getD i default).lamports =
        (if i = 0 then L else (a.before.getD i default).lamports) ∧
      ((a.before.set! 0 (paidPayer a L)).getD i default).data.size =
        (a.before.getD i default).data.size ∧
      ((a.before.set! 0 (paidPayer a L)).getD i default).owner = (a.before.getD i default).owner := by
    intro i
    simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds, hpos, ite_true]
    by_cases hi : i = 0
    · subst hi
      simp [paidPayer, Array.getElem?_eq_getElem hpos]
    · rw [ite_eq_right (Ne.symm hi), ite_eq_right hi]
      exact ⟨rfl, rfl, rfl⟩
  unfold Svm.checkAfter
  have rentOk : ((List.range a.keys.size).filter fun i => a.writable.getD i false).all (fun i =>
      a.keys.getD i default = Svm.Pubkey.incinerator ||
        Svm.rentTransitionAllowed
          (Svm.preRentState (if i = 0 then L else (a.before.getD i default).lamports)
            (a.before.getD i default).data.size
            (Svm.rentExemptMinimum a.rent (a.before.getD i default).data.size)
            (bank.features.active .relax_post_exec_min_balance_check))
          (Svm.postRentState (after.getD i default).lamports (after.getD i default).data.size
            (Svm.rentExemptMinimum a.rent (after.getD i default).data.size)
            (Svm.preRentState (if i = 0 then L else (a.before.getD i default).lamports)
              (a.before.getD i default).data.size
              (Svm.rentExemptMinimum a.rent (a.before.getD i default).data.size)
              (bank.features.active .relax_post_exec_min_balance_check))
            (if i = 0 then L else (a.before.getD i default).lamports)
            (bank.features.active .relax_post_exec_min_balance_check &&
              decide ((a.before.getD i default).data.size ≥ (after.getD i default).data.size) &&
              decide (Svm.preRentState (if i = 0 then L else (a.before.getD i default).lamports)
                (a.before.getD i default).data.size
                (Svm.rentExemptMinimum a.rent (a.before.getD i default).data.size)
                (bank.features.active .relax_post_exec_min_balance_check) = .rentExempt) &&
              decide ((a.before.getD i default).owner = (after.getD i default).owner)))) = true := by
    rw [List.all_eq_true]
    intro i hi
    have lt : i < a.keys.size := List.mem_range.1 (List.mem_filter.1 hi).1
    have wr : a.writable.getD i false = true := (List.mem_filter.1 hi).2
    obtain ⟨sz, ow⟩ := fields i lt
    obtain ⟨sl, ss, so⟩ := start i
    rw [sz, ss, ow, so]
    simp only [ge_iff_le, Nat.le_refl, decide_true, Bool.and_true]
    rcases rent i lt wr with l | r
    · rw [l, sl, rent_same _ _ _ _ _ (fun hr hp => by rw [hp, hr]; simp), Bool.or_true]
    · rw [sl, ss] at r
      unfold Svm.staticRentTransitionAllowed at r
      rw [postRentState_relaxed, r, Bool.or_true]
  have sum' : (((List.range a.keys.size).filter fun i => a.writable.getD i false).map fun i =>
        if i = 0 then L else (a.before.getD i default).lamports).sum =
      (((List.range a.keys.size).filter fun i => a.writable.getD i false).map fun i =>
        (after.getD i default).lamports).sum := by
    rw [← sum]
    congr 1
    apply List.map_congr_left
    intro i _
    exact (start i).1.symm
  simp only [rentOk, sum', Bool.not_true, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false]

/-- **Accounts that keep their lamports, size and owner pass the check after
    execution.** `after` is compared with the accounts the instructions
    started from (the accounts before, with the fee payer charged). -/
theorem checkAfter_of_start (bank : Svm.Bank) (a : Svm.Admitted) (L : Nat) (after : Array Svm.Account)
    (hpos : 0 < a.before.size)
    (h : ∀ i, i < a.keys.size →
      (after.getD i default).lamports = ((a.before.set! 0 (paidPayer a L)).getD i default).lamports ∧
      (after.getD i default).data.size =
        ((a.before.set! 0 (paidPayer a L)).getD i default).data.size ∧
      (after.getD i default).owner = ((a.before.set! 0 (paidPayer a L)).getD i default).owner) :
    Svm.checkAfter bank a.rent a.keys a.writable a.before after L = .ok () :=
  checkAfter_of_fields bank a L after hpos (fun i hi => (h i hi).2) (fun i hi _ => .inl (h i hi).1) (by
    congr 1
    apply List.map_congr_left
    intro i hi
    exact ((h i (List.mem_range.1 (List.mem_filter.1 hi).1)).1).symm)

/-! ## The instruction loop -/

/-- The record of a transaction whose instructions succeeded and passed the
    check: the fee, the fee payer's balance, and the accounts after. -/
def executedRun (bank : Svm.Bank) (tx : Svm.Txn) (a : Svm.Admitted) (L : Nat) (t' : Svm.TxnCtx)
    (cu' : Nat) : Svm.ExecutedTxn :=
  { admitted := a, signatureFee := tx.signatureFee, feePayerLamports := L,
    loadedDataSize := (Svm.loadAccounts bank tx a.keys (a.instructionContext tx L).accounts
      a.budget.loadedAccountsDataSizeLimit).1,
    after := t'.accounts, cuLeft := cu', returnData := t'.returnData }

/-- The outcome `executedRun` without an error. -/
def executedOk (bank : Svm.Bank) (tx : Svm.Txn) (a : Svm.Admitted) (L : Nat) (t' : Svm.TxnCtx)
    (cu' : Nat) : Svm.TxnOutcome :=
  .executed (executedRun bank tx a L t' cu') none

/-- One instruction of the loop: an instruction that succeeds at the top level
    hands its transaction and meter to the next. -/
theorem runInstructions_step (env : Svm.ExecEnv) (tx : Svm.Txn) (w : Array Bool) (t : Svm.TxnCtx)
    (cu i fuel : Nat) {ix : Svm.CompiledInstr} (h : tx.instrs[i]? = some ix) {t' : Svm.TxnCtx}
    {cu' : Nat}
    (hrun : Svm.executeTopLevel env t (tx.instrInfo w ix) cu i = ⟨t', cu', .ok ()⟩) :
    Svm.runInstructions env tx w t cu i (fuel + 1) = Svm.runInstructions env tx w t' cu' (i + 1) fuel := by
  simp [Svm.runInstructions, h, hrun]

/-- The loop ends with success where the instructions end. -/
theorem runInstructions_done (env : Svm.ExecEnv) (tx : Svm.Txn) (w : Array Bool) (t : Svm.TxnCtx)
    (cu i fuel : Nat) (h : tx.instrs[i]? = none) :
    Svm.runInstructions env tx w t cu i fuel = ⟨t, cu, .ok ()⟩ := by
  cases fuel <;> simp [Svm.runInstructions, h]

/-- **A transaction whose instructions all succeed.** If the fee payer
    validates with balance `L` left, the accounts load, the instruction loop
    ends with success and its accounts pass the check after execution, the
    transaction is executed without error and stores the loop's accounts.

    Discharged by: `hfee`, `hload` from the bank and the transaction (fee
    payer validation and account loading are evaluations of `Svm`
    definitions); `hloop` by the instructions' leaves, composed with
    `runInstructions_step` and `runInstructions_done`; `hcheck` by
    `checkAfter_of_start`. -/
theorem executeAdmitted_of_run (bank : Svm.Bank) (tx : Svm.Txn) (a : Svm.Admitted) {L : Nat}
    (hfee : (if tx.isWritableInMessage 0 then
        Svm.validateFeePayer bank a.rent (a.before[0]?.getD Svm.emptyAccount)
          (min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1))
      else .error .accountNotFound) = .ok L)
    (hload : (Svm.loadAccounts bank tx a.keys (a.instructionContext tx L).accounts
      a.budget.loadedAccountsDataSizeLimit).2 = .ok ())
    {t' : Svm.TxnCtx} {cu' : Nat}
    (hloop : Svm.runInstructions (a.executionEnv bank (a.instructionContext tx L).accounts) tx
      a.writable (a.instructionContext tx L) a.budget.unitLimit 0 tx.instrs.size =
        ⟨t', cu', .ok ()⟩)
    (hcheck : Svm.checkAfter bank a.rent a.keys a.writable a.before t'.accounts L = .ok ()) :
    Svm.executeAdmitted bank tx a = .ok (executedOk bank tx a L t' cu') := by
  unfold Svm.executeAdmitted
  simp only [hfee, hload, hloop, hcheck]
  rfl

/-- An admitted transaction the status cache has not seen is executed by
    `Svm.executeAdmitted`. -/
theorem executeTxn_admitted (bank : Svm.Bank) (tx : Svm.Txn) (a : Svm.Admitted)
    (admit : Svm.admitTxn bank tx = .ok a)
    (unseen : (a.nonce.isNone && bank.alreadyProcessed tx) = false) :
    Svm.executeTxn bank tx = Svm.executeAdmitted bank tx a := by
  simp [Svm.executeTxn, admit, unseen]

end SolanaLift.Refine
