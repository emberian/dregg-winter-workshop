import SolanaLift.Refine.Instruction
import Svm.Spec.Txn.Execute

/-!
# From a top-level instruction to the transaction

`Svm.executeAdmitted` charges the fee payer, loads the accounts, runs the
instructions, and then checks that no writable account became rent paying
and that the writable accounts' lamports add up as before (`Svm.checkAfter`).

* `checkAfter_of_start`, program-independent: if every account ends with the
  lamports, data size and owner it had when the instructions started, the
  check after execution passes.
* `executeAdmitted_of_run`, program-independent: a transaction whose fee
  payer validates, whose accounts load, whose instruction loop succeeds and
  whose result passes the check is `executed` without error, and its `after`
  accounts are the loop's. `runInstructions_step` and `runInstructions_done`
  compose the loop from one top-level result per instruction.
* `transfer_executeAdmitted`: for a one-instruction owner `Transfer`, the
  transaction is executed without error; its `after` accounts are the
  accounts before, with the fee payer charged and the source's and
  destination's data replaced; the leaf's published effect is those two data
  changes. The fee payer's change is the third write of the transaction and
  is not part of the leaf's effect.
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

/-! ## One instruction -/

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

/-- **A one-instruction transaction**: `executeAdmitted_of_run` with the loop
    of one step. -/
theorem executeAdmitted_one (bank : Svm.Bank) (tx : Svm.Txn) (a : Svm.Admitted)
    {ix : Svm.CompiledInstr} (hin : tx.instrs = #[ix]) {L : Nat}
    (hfee : (if tx.isWritableInMessage 0 then
        Svm.validateFeePayer bank a.rent (a.before[0]?.getD Svm.emptyAccount)
          (min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1))
      else .error .accountNotFound) = .ok L)
    (hload : (Svm.loadAccounts bank tx a.keys (a.instructionContext tx L).accounts
      a.budget.loadedAccountsDataSizeLimit).2 = .ok ())
    {t' : Svm.TxnCtx} {cu' : Nat}
    (hrun : Svm.executeTopLevel (a.executionEnv bank (a.instructionContext tx L).accounts)
      (a.instructionContext tx L) (tx.instrInfo a.writable ix) a.budget.unitLimit 0 =
        ⟨t', cu', .ok ()⟩)
    (hcheck : Svm.checkAfter bank a.rent a.keys a.writable a.before t'.accounts L = .ok ()) :
    Svm.executeAdmitted bank tx a = .ok (executedOk bank tx a L t' cu') := by
  refine executeAdmitted_of_run bank tx a hfee hload ?_ hcheck
  rw [hin, show (#[ix] : Array Svm.CompiledInstr).size = 0 + 1 from rfl,
    runInstructions_step _ _ _ _ _ _ _ (by rw [hin]; rfl) hrun]
  exact runInstructions_done _ _ _ _ _ _ _ (by rw [hin]; rfl)

/-- An admitted transaction the status cache has not seen is executed by
    `Svm.executeAdmitted`. -/
theorem executeTxn_admitted (bank : Svm.Bank) (tx : Svm.Txn) (a : Svm.Admitted)
    (admit : Svm.admitTxn bank tx = .ok a)
    (unseen : (a.nonce.isNone && bank.alreadyProcessed tx) = false) :
    Svm.executeTxn bank tx = Svm.executeAdmitted bank tx a := by
  simp [Svm.executeTxn, admit, unseen]

/-! ## The Transfer transaction -/

/-- Replacing an entry by an account with the same lamports, data size and
    owner changes none of the three anywhere in the table. -/
theorem set!_fields (B : Array Svm.Account) (j : Nat) (a v : Svm.Account) (hB : B[j]? = some a)
    (hl : v.lamports = a.lamports) (hs : v.data.size = a.data.size) (ho : v.owner = a.owner)
    (i : Nat) :
    ((B.set! j v).getD i default).lamports = (B.getD i default).lamports ∧
      ((B.set! j v).getD i default).data.size = (B.getD i default).data.size ∧
      ((B.set! j v).getD i default).owner = (B.getD i default).owner := by
  have lt : j < B.size := by
    rcases Nat.lt_or_ge j B.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hB; cases hB
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds, lt, ite_true]
  by_cases e : j = i
  · subst e
    rw [ite_eq_left rfl, hB]
    exact ⟨hl, hs, ho⟩
  · rw [ite_eq_right e]
    exact ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **A one-instruction owner `Transfer` transaction, as the runtime executes
    it.** For a step `(s, x, t)` of the registered Transfer relation, an
    admitted transaction whose only instruction is an owner `Transfer` on the
    images of `s`, a fee payer that validates with `L` lamports left, and
    accounts that load: `Svm.executeAdmitted` returns `executed` without
    error; the accounts it stores are the accounts before with the fee payer
    holding `L` and the data of the source and the destination replaced; and
    the leaf's published effect is the source's and destination's change.

    Hypotheses: `hfee`, `hload` (evaluations of `Svm.validateFeePayer` and
    `Svm.loadAccounts` on the bank's accounts); `hsize`, `hpos` (hold of
    every `Svm.admitTxn` result, which maps the keys to accounts);
    `hsys` (the key list has no instructions sysvar); `TransferCall`,
    `TransferRules`, `ProgramAccount` on the instruction context; and the
    compute budget's limits. -/
theorem transfer_executeAdmitted {s x tt : List Word} (rel : Relation transferStep ports s x tt)
    (bank : Svm.Bank) (tx : Svm.Txn) (a : Svm.Admitted) {elf : ByteArray}
    (rc : RuntimeCertificate bank.features elf) (tc : Decompile.SplToken.Certificate elf)
    {ix : Svm.CompiledInstr} (hin : tx.instrs = #[ix])
    {L : Nat}
    (hfee : (if tx.isWritableInMessage 0 then
        Svm.validateFeePayer bank a.rent (a.before[0]?.getD Svm.emptyAccount)
          (min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1))
      else .error .accountNotFound) = .ok L)
    (hload : (Svm.loadAccounts bank tx a.keys (a.instructionContext tx L).accounts
      a.budget.loadedAccountsDataSizeLimit).2 = .ok ())
    (hsize : a.before.size = a.keys.size) (hpos : 0 < a.before.size)
    (hsys : a.keys.findIdx? (· = Svm.Pubkey.sysvarInstructions) = none)
    {pk k₀ k₁ k₂ : Svm.Pubkey} {a₀ a₁ a₂ : Svm.Account} {n : UInt64}
    (prog : (a.instructionContext tx L).programKey? (tx.instrInfo a.writable ix) = some pk)
    (call : TransferCall (a.instructionContext tx L) (tx.instrInfo a.writable ix) k₀ k₁ k₂ a₀ a₁ a₂
      (view s x) n)
    (src : AccountWords k₀ a₀ (view s x) srcW) (dst : AccountWords k₁ a₁ (view s x) dstW)
    (rules : TransferRules (a.instructionContext tx L) (tx.instrInfo a.writable ix) pk a₂)
    (pa : ProgramAccount (a.instructionContext tx L) (tx.instrInfo a.writable ix) elf)
    (hcu : a.budget.unitLimit < 2 ^ 63) (heap : 32768 ≤ a.budget.heapSize)
    (heapMax : a.budget.heapSize ≤ Svm.heapMax)
    (budget : Svm.heapCost a.budget.heapSize + 76 ≤ a.budget.unitLimit) :
    ∃ d₀ d₁ t',
      Svm.executeAdmitted bank tx a = .ok (executedOk bank tx a L t'
        (a.budget.unitLimit - Svm.heapCost a.budget.heapSize - 76)) ∧
      t'.accounts = ((a.before.set! 0 (paidPayer a L)).set!
        ((tx.instrInfo a.writable ix).accounts.getD 0 default).indexInTxn { a₀ with data := d₀ }).set!
        ((tx.instrInfo a.writable ix).accounts.getD 1 default).indexInTxn { a₁ with data := d₁ } ∧
      effect s tt = ⟨[⟨keyOf k₀, some (ofSvm a₀), some (ofSvm { a₀ with data := d₀ })⟩,
        ⟨keyOf k₁, some (ofSvm a₁), some (ofSvm { a₁ with data := d₁ })⟩]⟩ := by
  obtain ⟨d₀, d₁, run, eff, sz₀, sz₁⟩ := transfer_executeTopLevel rel
    (a.executionEnv bank (a.instructionContext tx L).accounts) rc tc prog call src dst rules pa
    ⟨rfl, (by show (0 : Nat) < Svm.maxInstructionTraceLength; decide), hsys⟩ a.budget.unitLimit hcu
    heap heapMax budget 0
  have ctx := instructionContext_accounts a tx L hsize hsys
  have count := call.count
  have ne₀₁ := fresh_ne (tx.instrInfo a.writable ix).accounts 1 0 (by decide) (by omega)
    (call.fresh 1 (by decide))
  have acc₀ := call.acc₀
  have acc₁ := call.acc₁
  rw [ctx] at acc₀ acc₁
  have acc₁' : ((a.before.set! 0 (paidPayer a L)).set!
      ((tx.instrInfo a.writable ix).accounts.getD 0 default).indexInTxn { a₀ with data := d₀ })[
        ((tx.instrInfo a.writable ix).accounts.getD 1 default).indexInTxn]? = some a₁ := by
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, ite_eq_right ne₀₁]
    exact acc₁
  have accounts : (afterTransfer (a.instructionContext tx L) (tx.instrInfo a.writable ix) 0 a₀ a₁ d₀
      d₁).accounts = ((a.before.set! 0 (paidPayer a L)).set!
        ((tx.instrInfo a.writable ix).accounts.getD 0 default).indexInTxn { a₀ with data := d₀ }).set!
        ((tx.instrInfo a.writable ix).accounts.getD 1 default).indexInTxn { a₁ with data := d₁ } := by
    show (((a.instructionContext tx L).accounts.set! _ _).set! _ _) = _
    rw [ctx]
  have check := checkAfter_of_start bank a L (afterTransfer (a.instructionContext tx L)
    (tx.instrInfo a.writable ix) 0 a₀ a₁ d₀ d₁).accounts hpos (fun i _ => by
    rw [accounts]
    obtain ⟨l₁, s₁, o₁⟩ := set!_fields _ _ a₁ { a₁ with data := d₁ } acc₁' rfl
      (sz₁.trans dst.size.symm) rfl i
    obtain ⟨l₀, s₀, o₀⟩ := set!_fields _ _ a₀ { a₀ with data := d₀ } acc₀ rfl
      (sz₀.trans src.size.symm) rfl i
    exact ⟨l₁.trans l₀, s₁.trans s₀, o₁.trans o₀⟩)
  exact ⟨d₀, d₁, _, executeAdmitted_one bank tx a hin hfee hload run check, accounts, eff⟩

end SolanaLift.Refine
