import SolanaLift.Refine.DataLeaf

/-!
# The Transfer leaf in the bank

`transfer_commit` joins the SPL Token owner `Transfer` leaf to the bank as an
instance of `dataLeaf_commit`, in the transaction shape real blocks have: the
`Transfer` among ComputeBudget instructions. For a step of the emitted
Transfer circuit and a transaction the runtime model admits against a bank:

* `Svm.executeTxn` executes it without error, and committing it is a run of
  its changes from the bank's state to the next bank's;
* the bank holds the source and the destination as the step's images;
* both changes of the leaf's published effect are among the commit's;
* every other change is the fee payer's, or leaves its account as it was
  (the authority's, when it does not pay); the fee payer's change is
  `commitAt` of the fee payer charged.
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf SolanaLift SolanaLift.Transfer PanZk.Solana
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound

set_option autoImplicit false

set_option maxHeartbeats 4000000 in
/-- **The Transfer leaf in the bank.** For a step `(s, x, tt)` of the
    registered Transfer relation and a transaction the runtime admits against
    bank `b` (unseen by its status cache) whose instruction `m` is an owner
    `Transfer` on the images of `s` and whose other instructions are
    ComputeBudget instructions, with a fee payer that validates and accounts
    that load: `Svm.executeTxn` executes it without error; committing it is a
    run of its changes from the bank's state to the state of the bank after
    the commit; the bank holds the source and the destination as the step's
    images; both changes of the leaf's published effect are among the
    commit's; and every other change is the fee payer's or leaves its account
    as it was.

    The instance of `dataLeaf_commit` at `transfer_effect`. Hypotheses beyond
    the leaf's (`TransferCall`, `TransferRules`, `Deployed`, discharged
    by the transaction and the bank's program account): `hfee`, `hload`
    (evaluations of `Svm.validateFeePayer` and `Svm.loadAccounts`), `hsys` (no
    instructions sysvar among the keys), `budgetIxs`, `room`, and the compute
    budget's limits, and `hvas`: the bank's feature set, without
    `virtual_address_space_adjustments` (the leaf is proved for the copied single-buffer input). -/
theorem transfer_commit {s x tt : List Word} (rel : Relation transferStep ports s x tt)
    (b : Svm.SlotBank) (tx : Svm.Txn) (a : Svm.Admitted) {elf : ByteArray}
    (rc : RuntimeCertificate b.features elf) (tc : Decompile.SplToken.Certificate elf)
    (hvas : b.features.active .virtual_address_space_adjustments = false)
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
    {pk k₀ k₁ k₂ : Svm.Pubkey} {a₀ a₁ a₂ : Svm.Account} {n : UInt64}
    (prog : (a.instructionContext tx L).programKey? (tx.instrInfo a.writable ix) = some pk)
    (call : TransferCall (a.instructionContext tx L) (tx.instrInfo a.writable ix) k₀ k₁ k₂ a₀ a₁ a₂
      (view s x) n)
    (src : AccountWords k₀ a₀ (view s x) srcW) (dst : AccountWords k₁ a₁ (view s x) dstW)
    (rules : TransferRules (a.instructionContext tx L) (tx.instrInfo a.writable ix) pk a₂)
    (dep : Deployed (a.executionEnv b.toBank (a.instructionContext tx L).accounts)
      (a.instructionContext tx L) (tx.instrInfo a.writable ix) elf)
    (hcu : a.budget.unitLimit < 2 ^ 63) (heap : 32768 ≤ a.budget.heapSize)
    (heapMax : a.budget.heapSize ≤ Svm.heapMax)
    (budget : Svm.heapCost a.budget.heapSize + 76 + Svm.computeBudgetUnits * (tx.instrs.size - 1) ≤
      a.budget.unitLimit) :
    ∃ r : Svm.ExecutedTxn,
      Svm.executeTxn b.toBank tx = .ok (.executed r none) ∧
      run (stateOf b.account) (txnChanges b r) =
        some (stateOf (b.commitAccounts tx.numSignatures (.executed r none)).account) ∧
      b.account k₀ = some a₀ ∧ b.account k₁ = some a₁ ∧
      (∀ c ∈ (effect s tt).changes, c ∈ txnChanges b r) ∧
      (∀ c ∈ txnChanges b r,
        c ∈ (effect s tt).changes ∨ c.key = keyOf (a.keys.getD 0 default) ∨ c.old = c.new) ∧
      (∀ c ∈ txnChanges b r, c.key = keyOf (a.keys.getD 0 default) →
        c = commitAt b (a.keys.getD 0 default) (paidPayer a L)) ∧
      (a.writable[0]? = some true →
        commitAt b (a.keys.getD 0 default) (paidPayer a L) ∈ txnChanges b r) := by
  have count := call.count
  have cb : Svm.computeBudgetUnits = 150 := rfl
  have hm : m < tx.instrs.size := by
    rcases Nat.lt_or_ge m tx.instrs.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hix; cases hix
  rw [cb] at budget
  -- The leaf where the loop reaches it.
  obtain ⟨facc, fkeys, fres, -⟩ := ranFrom_fields tx a.writable (a.instructionContext tx L) 0 m
  have call' := TransferCall.of_accounts
    (t' := cleared (ranFrom tx a.writable (a.instructionContext tx L) 0 m) (tx.instrInfo a.writable ix) m)
    facc fkeys call
  have rules' : TransferRules
      (cleared (ranFrom tx a.writable (a.instructionContext tx L) 0 m) (tx.instrInfo a.writable ix) m)
      (tx.instrInfo a.writable ix) pk a₂ :=
    ⟨rules.writable₀, rules.writable₁, rules.program,
      by show (ranFrom tx a.writable (a.instructionContext tx L) 0 m).resizeDelta ≤ _
         rw [fres]; exact rules.growth,
      rules.authLamports⟩
  have prog' : (cleared (ranFrom tx a.writable (a.instructionContext tx L) 0 m)
      (tx.instrInfo a.writable ix) m).programKey? (tx.instrInfo a.writable ix) = some pk := by
    show (ranFrom tx a.writable (a.instructionContext tx L) 0 m).keys[_]? = _
    rw [fkeys]; exact prog
  have heapEnv : (a.executionEnv b.toBank (a.instructionContext tx L).accounts).heapSize =
      a.budget.heapSize := rfl
  obtain ⟨B', run, eff, sizes, kept₂⟩ := transfer_effect rel
    (Svm.executeInstrN 4 (a.executionEnv b.toBank (a.instructionContext tx L).accounts))
    (a.executionEnv b.toBank (a.instructionContext tx L).accounts) rc tc prog' call' src dst rules'
    (a.budget.unitLimit - Svm.computeBudgetUnits * m) (by omega) heap heapMax
    (by rw [heapEnv, cb]; omega) hvas
  -- The fee payer is a system account; the source and the destination are not it.
  obtain ⟨hk, hbefore, -⟩ := admitTxn_ok admit
  have hsize : a.before.size = a.keys.size := by rw [hbefore, Array.size_map]
  have payer : (a.before[0]?.getD Svm.emptyAccount).lamports ≠ 0 ∧
      (a.before[0]?.getD Svm.emptyAccount).owner = Svm.Pubkey.systemProgram := by
    split at hfee
    · exact validateFeePayer_ok hfee
    · cases hfee
  have hpos : 0 < a.before.size := by
    rcases Nat.eq_zero_or_pos a.before.size with e | p
    · exfalso; apply payer.1; rw [Array.getElem?_eq_none (by omega)]; rfl
    · exact p
  have ctx := instructionContext_accounts a tx L hsize hsys
  have hacc : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      (a.instructionContext tx L).accounts[idxOf (tx.instrInfo a.writable ix) i]? =
        some (transferAcc a₀ a₁ a₂ i) := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact call.acc₀
    · exact call.acc₁
    · exact call.acc₂
  have hkey : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size →
      a.keys[idxOf (tx.instrInfo a.writable ix) i]? = some (transferAcc k₀ k₁ k₂ i) := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact call.key₀
    · exact call.key₁
    · exact call.key₂
  obtain ⟨own₀, own₁⟩ := owner_of_relation rel src dst
  have notPayer : ∀ i, i < 3 → (transferAcc a₀ a₁ a₂ i).owner = Svm.Pubkey.tokenProgram →
      idxOf (tx.instrInfo a.writable ix) i ≠ 0 := by
    intro i hi own e
    have h := hacc i (by omega)
    rw [e, ctx, set!_get? _ _ _ _ hpos, ite_eq_left rfl] at h
    have := congrArg Svm.Account.owner (Option.some.inj h)
    exact token_ne_system (own.symm.trans (this.symm.trans payer.2))
  have ne₀ := notPayer 0 (by decide) own₀
  have ne₁ := notPayer 1 (by decide) own₁
  obtain ⟨l₀, l₁⟩ := relation_live rel
  have live₀ : a₀.lamports ≠ 0 := by rw [src.lamports]; omega
  have live₁ : a₁.lamports ≠ 0 := by rw [dst.lamports]; omega
  -- The source and destination are writable.
  have ixs : 2 < ix.accounts.size := by
    have := call.count; simp [Svm.Txn.instrInfo] at this; omega
  have wr₀ := rules.writable₀
  rw [instrInfo_writable tx a.writable ix 0 (by omega)] at wr₀
  have wr₁ := rules.writable₁
  rw [instrInfo_writable tx a.writable ix 1 (by omega)] at wr₁
  obtain ⟨r, exec, runC, held, mem, cls, payerOf⟩ := dataLeaf_commit b tx a rc admit unseen hfee hload hsys hix
    budgetIxs room prog (rules.program ▸ token_not_precompile) dep (fun i hi => call.fresh i (by omega))
    hacc hkey sizes (by rw [cb]; omega) run (by rw [heapEnv, cb]; omega)
  have bank₀ : b.account k₀ = some a₀ := by
    rw [show k₀ = transferAcc k₀ k₁ k₂ 0 from rfl, held 0 (by omega) ne₀]
    exact stored_live live₀
  have bank₁ : b.account k₁ = some a₁ := by
    rw [show k₁ = transferAcc k₀ k₁ k₂ 1 from rfl, held 1 (by omega) ne₁]
    exact stored_live live₁
  have leaf₀ := commitAt_leafChange b B' (acc := transferAcc a₀ a₁ a₂) (k := transferAcc k₀ k₁ k₂)
    (i := 0) bank₀ live₀
  have leaf₁ := commitAt_leafChange b B' (acc := transferAcc a₀ a₁ a₂) (k := transferAcc k₀ k₁ k₂)
    (i := 1) bank₁ live₁
  have kept₂' : recordData B' (recOff (transferAcc a₀ a₁ a₂) 2) (transferAcc a₀ a₁ a₂ 2).data.size =
      (transferAcc a₀ a₁ a₂ 2).data := kept₂
  have kept : ∀ i, i < (tx.instrInfo a.writable ix).accounts.size → idxOf (tx.instrInfo a.writable ix) i = 0 →
      recordData B' (recOff (transferAcc a₀ a₁ a₂) i) (transferAcc a₀ a₁ a₂ i).data.size =
        (transferAcc a₀ a₁ a₂ i).data := by
    intro i hi z
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact absurd z ne₀
    · exact absurd z ne₁
    · exact kept₂'
  obtain ⟨payerIs, payerIn⟩ := payerOf kept
  refine ⟨r, exec, runC, bank₀, bank₁, ?_, ?_, payerIs, payerIn⟩
  · rw [eff]
    intro c hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · rw [← leaf₀]; exact mem 0 (by omega) (getD_true wr₀)
    · rw [← leaf₁]; exact mem 1 (by omega) (getD_true wr₁)
  · intro c hc
    rcases cls c hc with h | h | ⟨i, hi, rfl⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · left; rw [leaf₀, eff]; simp
      · left; rw [leaf₁, eff]; simp
      · rw [kept₂']
        by_cases z : idxOf (tx.instrInfo a.writable ix) 2 = 0
        · right; left
          show keyOf (transferAcc k₀ k₁ k₂ 2) = keyOf (a.keys.getD 0 default)
          rw [Array.getD_eq_getD_getElem?, ← z, hkey 2 (by omega)]
          rfl
        · right; right
          exact commitAt_kept b (held 2 (by omega) z)

end SolanaLift.Refine
