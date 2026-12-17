import SolanaLift.Refine.Bank
import SolanaLift.Refine.SystemTransfer

/-!
# Leaves that change only account data, from the instruction to the bank

A program run that changes nothing but bytes inside its accounts' data (a
token transfer, a mint, a burn, most of what real programs do to accounts
they own) is read back by the runtime as `writeBack`: each account of the
instruction with its data replaced by its record's bytes in the buffer the
program left (`deserialize_frame`), and `bpfExecute_of_run` turns the run into
`Svm.bpfExecute`'s result. This file carries that result to the top level of
the transaction, for any number of accounts and any certified program:

* `writeBack_stack`, `writeBack_lamports`, `writeBack_fields`: the write-back
  touches only data.
* `dataLeaf_executeTopLevel`: such an instruction at the top level succeeds,
  with its accounts written back, the instruction recorded and the stack
  popped.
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

/-- Every entry of the table keeps its lamports through the write-back. -/
theorem writeBack_lamports {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {buf : ByteArray}
    {a : Nat → Svm.Account} {n : Nat}
    (hacc : ∀ i, i < n → t.accounts[idxOf instr i]? = some (a i))
    (distinct : ∀ j m, j < m → m < n → idxOf instr j ≠ idxOf instr m) :
    ∀ i, i ≤ n → ∀ j : Nat,
      ((writeBack t instr buf a i).accounts[j]?.map fun (x : Svm.Account) => x.lamports) =
        t.accounts[j]?.map fun (x : Svm.Account) => x.lamports := by
  intro i
  induction i with
  | zero => intro _ j; rfl
  | succ i ih =>
    intro hi j
    rw [writeBack, setAccount_lamports (v := { a i with data := recordData buf (recOff a i) (a i).data.size })
      (writeBack_get (buf := buf) hacc distinct i i (Nat.le_refl i) (by omega)) rfl, ih (by omega)]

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

/-! ## The transaction -/

set_option maxHeartbeats 1000000 in
/-- **A transaction whose one instruction is data-only.** For an admitted
    transaction with a fee payer that validates with `L` left and accounts
    that load, whose only instruction is a data-only instruction to a
    certified program (as in `dataLeaf_executeTopLevel`, with each record's
    data keeping its account's size): `Svm.executeAdmitted` executes it
    without error and stores the instruction context's accounts written back.

    The check after execution passes by `checkAfter_of_start`: the write-back
    keeps every account's lamports, owner and size. -/
theorem dataLeaf_executeAdmitted (bank : Svm.Bank) (tx : Svm.Txn) (a : Svm.Admitted) {elf : ByteArray}
    (rc : RuntimeCertificate bank.features elf) {ix : Svm.CompiledInstr} (hin : tx.instrs = #[ix])
    {L : Nat}
    (hfee : (if tx.isWritableInMessage 0 then
        Svm.validateFeePayer bank a.rent (a.before[0]?.getD Svm.emptyAccount)
          (min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1))
      else .error .accountNotFound) = .ok L)
    (hload : (Svm.loadAccounts bank tx a.keys (a.instructionContext tx L).accounts
      a.budget.loadedAccountsDataSizeLimit).2 = .ok ())
    (hsize : a.before.size = a.keys.size) (hpos : 0 < a.before.size)
    (hsys : a.keys.findIdx? (· = Svm.Pubkey.sysvarInstructions) = none)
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
    (hrun : Svm.bpfExecute (Svm.executeInstrN 4 (a.executionEnv bank (a.instructionContext tx L).accounts))
        (a.executionEnv bank (a.instructionContext tx L).accounts)
        (cleared (a.instructionContext tx L) (tx.instrInfo a.writable ix) 0) (tx.instrInfo a.writable ix)
        a.budget.unitLimit ⟨rc.loaded, rc.loaded.toProgram bank.features⟩ false =
      ⟨writeBack (cleared (a.instructionContext tx L) (tx.instrInfo a.writable ix) 0)
        (tx.instrInfo a.writable ix) B' acc (tx.instrInfo a.writable ix).accounts.size, cu', .ok ()⟩) :
    Svm.executeAdmitted bank tx a = .ok (executedOk bank tx a L
      { writeBack (cleared (a.instructionContext tx L) (tx.instrInfo a.writable ix) 0)
          (tx.instrInfo a.writable ix) B' acc (tx.instrInfo a.writable ix).accounts.size with
        stack := [] } cu') := by
  have top : TopLevel (a.instructionContext tx L) :=
    ⟨rfl, (by show (0 : Nat) < Svm.maxInstructionTraceLength; decide), hsys⟩
  have run := dataLeaf_executeTopLevel (a.executionEnv bank (a.instructionContext tx L).accounts) rc
    prog plain pa top a.budget.unitLimit 0 fresh hacc hrun
  have ctx := instructionContext_accounts a tx L hsize hsys
  have hacc' : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      (cleared (a.instructionContext tx L) (tx.instrInfo a.writable ix) 0).accounts[
        idxOf (tx.instrInfo a.writable ix) i]? = some (acc i) := hacc
  have check := checkAfter_of_start bank a L
    (writeBack (cleared (a.instructionContext tx L) (tx.instrInfo a.writable ix) 0)
      (tx.instrInfo a.writable ix) B' acc (tx.instrInfo a.writable ix).accounts.size).accounts hpos
    (fun i _ => by
      have f := writeBack_fields (buf := B') hacc' (fresh_distinct fresh) sizes _ (Nat.le_refl _) i
      have e : (cleared (a.instructionContext tx L) (tx.instrInfo a.writable ix) 0).accounts =
          a.before.set! 0 (paidPayer a L) := ctx
      rw [e] at f
      exact f)
  exact executeAdmitted_one bank tx a hin hfee hload run check

/-! ## The bank -/

/-- The change the commit makes for account `i` of a data-only leaf. -/
def leafChange (acc : Nat → Svm.Account) (k : Nat → Svm.Pubkey) (B' : ByteArray) (i : Nat) :
    PanZk.Solana.Change :=
  ⟨keyOf (k i), some (ofSvm (acc i)),
    some (ofSvm { acc i with data := recordData B' (recOff acc i) (acc i).data.size })⟩

set_option maxHeartbeats 2000000 in
/-- **A data-only leaf in the bank.** For a transaction the runtime admits
    against bank `b` (unseen by its status cache), whose one instruction is a
    data-only instruction to a certified program (as in
    `dataLeaf_executeAdmitted`), at addresses `k i`, those other than the fee
    payer live: `Svm.executeTxn` executes it without error; committing it is a
    run of its changes from the bank's state to the next bank's state; the
    bank holds each of the leaf's accounts other than the fee payer before;
    each such writable account's change, its data replaced by its record's
    bytes, is among the changes; and every change is the fee payer's, leaves
    its account as it was, or is one of those. An account of the instruction
    may be the fee payer (an authority that signs and pays): its change is the
    fee payer's. -/
theorem dataLeaf_commit (b : Svm.SlotBank) (tx : Svm.Txn) (a : Svm.Admitted) {elf : ByteArray}
    (rc : RuntimeCertificate b.features elf) (admit : Svm.admitTxn b.toBank tx = .ok a)
    (unseen : (a.nonce.isNone && b.toBank.alreadyProcessed tx) = false)
    {ix : Svm.CompiledInstr} (hin : tx.instrs = #[ix]) {L : Nat}
    (hfee : (if tx.isWritableInMessage 0 then
        Svm.validateFeePayer b.toBank a.rent (a.before[0]?.getD Svm.emptyAccount)
          (min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1))
      else .error .accountNotFound) = .ok L)
    (hload : (Svm.loadAccounts b.toBank tx a.keys (a.instructionContext tx L).accounts
      a.budget.loadedAccountsDataSizeLimit).2 = .ok ())
    (hsys : a.keys.findIdx? (· = Svm.Pubkey.sysvarInstructions) = none)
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
    (hrun : Svm.bpfExecute
        (Svm.executeInstrN 4 (a.executionEnv b.toBank (a.instructionContext tx L).accounts))
        (a.executionEnv b.toBank (a.instructionContext tx L).accounts)
        (cleared (a.instructionContext tx L) (tx.instrInfo a.writable ix) 0) (tx.instrInfo a.writable ix)
        a.budget.unitLimit ⟨rc.loaded, rc.loaded.toProgram b.features⟩ false =
      ⟨writeBack (cleared (a.instructionContext tx L) (tx.instrInfo a.writable ix) 0)
        (tx.instrInfo a.writable ix) B' acc (tx.instrInfo a.writable ix).accounts.size, cu', .ok ()⟩) :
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
  have exec := dataLeaf_executeAdmitted b.toBank tx a rc hin hfee hload hsize hpos hsys prog plain pa
    fresh hacc sizes hrun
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
  let W := writeBack (cleared (a.instructionContext tx L) (tx.instrInfo a.writable ix) 0)
    (tx.instrInfo a.writable ix) B' acc (tx.instrInfo a.writable ix).accounts.size
  have hacc' : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      (cleared (a.instructionContext tx L) (tx.instrInfo a.writable ix) 0).accounts[
        idxOf (tx.instrInfo a.writable ix) i]? = some (acc i) := hacc
  have written := writeBack_written (buf := B') hacc' distinct _ (Nat.le_refl _)
  let r := executedRun b.toBank tx a L { W with stack := [] } cu'
  have after : r.after = W.accounts := rfl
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
    change W.accounts[j]? = some v at hv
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
