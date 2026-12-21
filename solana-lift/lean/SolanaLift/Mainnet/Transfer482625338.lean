import SolanaLift.Refine.TransferBank
import SolanaLift.Mainnet.Step482625338

/-!
# The Transfer leaf on a transaction mainnet executed

`tx66_commit` is `transfer_commit` on mainnet slot 482,625,338, transaction
66 (`SolanaLift.Mainnet.Tx482625338`): for every bank that admits that
transaction and holds its fee payer and its two token accounts as mainnet
recorded them before it, Svm executes it without error; committing it is a
run of changes from the bank's state to the next bank's; and those changes
are exactly mainnet's recorded writes, the source's, the destination's and
the fee payer's (from the accounts before to the accounts mainnet recorded
after), and no-ops.

Every hypothesis of `transfer_commit` that the transaction and the recorded
accounts decide is discharged here: the circuit step (`relation_of_accepts`
on the recorded images), the key list admission reads and its writable
flags, the compute budget, the fee payer's validation
(`validateFeePayer_txn`), the instruction's accounts and data, the account
words and the program's account rules. What stays a hypothesis is what only
the bank decides: that it admits the transaction (`admit`) unseen by its
status cache (`unseen`), that its accounts load (`hload`), that it holds the
three accounts as recorded, that its feature set is the slot's in what the
input layout depends on (`fm`: the runtime maps each account's data as its
own region), that it holds the token program's ELF (the program account
and the program-data account of the upgradeable loader, as mainnet has held
them since slot 419,472,000), that its rent
sysvar makes an empty account of 28,827,387 lamports rent exempt (`exempt`),
and the authority's data length and lamports; and the two certificates of
the ELF (`rc`, `tc`), which `solana-lift-replay` checks on
`programs/spl_token.so`.
-/

namespace SolanaLift.Mainnet
open Trjitt Trjitt.Sbpf SolanaLift SolanaLift.Transfer SolanaLift.Refine PanZk.Solana
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## What admission reads from the transaction -/

/-- Admission's key list is the transaction's static keys, in any bank. -/
theorem admissionKeys_txn (bank : Svm.Bank) : txn.admissionKeys bank = .ok txn.staticKeys := by
  have look : ∀ s h a, txn.lookupKeys s h a = .ok #[] := fun _ _ _ => rfl
  unfold Svm.Txn.admissionKeys
  have big : ¬ txn.staticKeys.size > Svm.maxTxnAccounts := by decide +kernel
  simp only [look, show txn.format.isV0 = false from rfl, Bool.false_and, Bool.false_eq_true, ite_false,
    bind, Except.bind, Array.append_empty, big, pure, Except.pure]
  split
  · rename_i h
    exact absurd h (by decide +kernel)
  · rfl

/-- The fee payer, the destination and the source are writable; the
    authority and the program are not. -/
theorem writable_txn : (Array.range txn.staticKeys.size).map (txn.isWritable txn.staticKeys) =
    #[true, false, true, true, false] := by decide +kernel

/-- No compute budget instruction: 200,000 units, the default heap, no
    priority fee. -/
theorem budget_txn : ((txn.readBudget >>= fun p => p.resolve txn).toOption.map
    fun b => (b.unitLimit, b.heapSize, b.priorityFee)) = some (200000, 32768, 0) := by decide +kernel

/-- **The fee payer validates**, paying the two signatures' fee, when its
    balance after it is rent exempt. -/
theorem validateFeePayer_txn (bank : Svm.Bank) (rent : Svm.RentSysvar)
    (exempt : Svm.rentExemptMinimum rent 0 ≤ 28827387) :
    Svm.validateFeePayer bank rent feePayerBefore (min (txn.signatureFee + 0) (2 ^ 64 - 1)) =
      .ok 28827387 := by
  have fee : min (txn.signatureFee + 0) (2 ^ 64 - 1) = 10000 := by decide +kernel
  have allowed : Svm.staticRentTransitionAllowed rent 28837387 (28837387 - 10000) 0
      (bank.features.active .relax_post_exec_min_balance_check) = true := by
    unfold Svm.staticRentTransitionAllowed Svm.preRentState Svm.postRentState Svm.rentState
    generalize Svm.rentExemptMinimum rent 0 = mn at exempt
    have h₁ : 28837387 ≥ mn := by omega
    have h₂ : 28837387 - 10000 ≥ mn := by omega
    simp [h₁, h₂, Svm.rentTransitionAllowed]
  rw [fee]
  unfold Svm.validateFeePayer
  simp only [feePayerBefore, ByteArray.size_empty, ite_true, show (28837387 : Nat) ≠ 0 by decide,
    ite_false, ne_eq, not_true_eq_false, show ¬ (0 > 28837387) by decide,
    show ¬ (10000 > 28837387 - 0) by decide, Bool.false_or, decide_false, allowed, Bool.not_true]
  rfl

/-! ## The commit -/

set_option maxHeartbeats 4000000 in
/-- **Mainnet slot 482,625,338, transaction 66, in the bank.** For every
    bank `b` that admits the transaction (unseen by its status cache), whose
    accounts load, holding the fee payer, the source and the destination as
    mainnet recorded them before the transaction and the token program under
    the upgradeable loader (its ELF certified by `rc` and `tc`), whose rent sysvar makes the fee payer's
    balance after the fee rent exempt, and whose authority account is not a
    multisignature account and fits the runtime's limits: `Svm.executeTxn`
    executes the transaction without error; committing it is a run of its
    changes from the bank's state to the next bank's; the source's, the
    destination's and the fee payer's changes, from the accounts recorded
    before to the accounts mainnet recorded after, are among them; and every
    change is one of those three or leaves its account as it was.

    `fm`, the bank's feature set: `virtual_address_space_adjustments` and
    `account_data_direct_mapping` are active. Mainnet activated them at slots 473,472,000 and
    473,904,000, before this slot, so the runtime mapped the input as a metadata region and a
    data region per account, and it is on those regions that the bytecode is run here. -/
theorem tx66_commit (b : Svm.SlotBank) (a : Svm.Admitted) {elf : ByteArray}
    (rc : RuntimeCertificate b.features elf) (tc : Decompile.SplToken.Certificate elf)
    (fm : Path.Mapped b.features)
    (admit : Svm.admitTxn b.toBank txn = .ok a)
    (unseen : (a.nonce.isNone && b.toBank.alreadyProcessed txn) = false)
    (hload : (Svm.loadAccounts b.toBank txn a.keys (a.instructionContext txn 28827387).accounts
      a.budget.loadedAccountsDataSizeLimit).2 = .ok ())
    (heldPayer : b.account feePayer = some feePayerBefore)
    (exempt : Svm.rentExemptMinimum a.rent 0 ≤ 28827387)
    (heldSource : b.account sourceKey = some source)
    (heldDestination : b.account destinationKey = some destination)
    {program programData : Svm.Account} {programDataKey : Svm.Pubkey} {deployedAt : Nat}
    {upgradeAuthority : Option Svm.Pubkey}
    (heldProgram : b.account tokenProgramKey = some program)
    (programOwner : program.owner = Svm.Pubkey.bpfLoaderUpgradeable)
    (programState : Svm.LoaderState.decode program.data = some (.program programDataKey))
    (notListed : programDataKey ∉ txn.staticKeys)
    (heldData : b.account programDataKey = some programData) (dataFunded : programData.lamports ≠ 0)
    (dataOwner : programData.owner = Svm.Pubkey.bpfLoaderUpgradeable)
    (dataMeta : Svm.programdataMetadataSize ≤ programData.data.size)
    (dataState : Svm.LoaderState.decode programData.data = some (.programData deployedAt upgradeAuthority))
    (deployedBefore : deployedAt < b.toBank.slot)
    (dataElf : programData.data.extract Svm.programdataMetadataSize programData.data.size = elf)
    (authOrdinary : ((b.account authority).getD Svm.emptyAccount).data.size ≠ 355)
    (authSize : ((b.account authority).getD Svm.emptyAccount).data.size ≤ Svm.maxPermittedDataLength)
    (authLamports : ((b.account authority).getD Svm.emptyAccount).lamports < 2 ^ 64) :
    ∃ r : Svm.ExecutedTxn,
      Svm.executeTxn b.toBank txn = .ok (.executed r none) ∧
      run (stateOf b.account) (txnChanges b r) =
        some (stateOf (b.commitAccounts txn.numSignatures (.executed r none)).account) ∧
      (⟨keyOf sourceKey, some (ofSvm source), some (ofSvm sourceAfter)⟩ : Change) ∈ txnChanges b r ∧
      (⟨keyOf destinationKey, some (ofSvm destination), some (ofSvm destinationAfter)⟩ : Change) ∈
        txnChanges b r ∧
      (⟨keyOf feePayer, some (ofSvm feePayerBefore), some (ofSvm feePayerAfter)⟩ : Change) ∈
        txnChanges b r ∧
      (∀ c ∈ txnChanges b r, c = ⟨keyOf sourceKey, some (ofSvm source), some (ofSvm sourceAfter)⟩ ∨
        c = ⟨keyOf destinationKey, some (ofSvm destination), some (ofSvm destinationAfter)⟩ ∨
        c = ⟨keyOf feePayer, some (ofSvm feePayerBefore), some (ofSvm feePayerAfter)⟩ ∨
        c.old = c.new) := by
  obtain ⟨hk, hbefore, hwr, hbud⟩ := admitTxn_ok admit
  have keys : a.keys = txn.staticKeys := by
    rw [admissionKeys_txn] at hk
    exact (Except.ok.inj hk).symm
  have wr : a.writable = #[true, false, true, true, false] := by rw [hwr, keys]; exact writable_txn
  have bud : a.budget.unitLimit = 200000 ∧ a.budget.heapSize = 32768 ∧ a.budget.priorityFee = 0 := by
    have h := congrArg (fun r : Except Svm.TxnError Svm.ComputeBudget =>
      r.toOption.map fun b => (b.unitLimit, b.heapSize, b.priorityFee)) hbud
    rw [budget_txn] at h
    simp [Except.toOption] at h
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  -- The fee payer validates.
  have payer0 : a.before[0]?.getD Svm.emptyAccount = feePayerBefore := by
    rw [hbefore, Array.getElem?_map, keys, show txn.staticKeys[0]? = some feePayer from rfl]
    simp only [Option.map_some, Option.getD_some]
    rw [show b.toBank.account feePayer = b.account feePayer from rfl, heldPayer]; rfl
  have hfee : (if txn.isWritableInMessage 0 then
        Svm.validateFeePayer b.toBank a.rent (a.before[0]?.getD Svm.emptyAccount)
          (min (txn.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1))
      else .error .accountNotFound) = .ok 28827387 := by
    rw [show txn.isWritableInMessage 0 = true by decide +kernel, ite_eq_left rfl, payer0, bud.2.2]
    exact validateFeePayer_txn b.toBank a.rent exempt
  have hsize : a.before.size = a.keys.size := by rw [hbefore, Array.size_map]
  have hsys : a.keys.findIdx? (· = Svm.Pubkey.sysvarInstructions) = none := by
    rw [keys]; decide +kernel
  have payer : (a.before[0]?.getD Svm.emptyAccount).lamports ≠ 0 := by
    split at hfee
    · exact (validateFeePayer_ok hfee).1
    · cases hfee
  have hpos : 0 < a.before.size := by
    rcases Nat.eq_zero_or_pos a.before.size with e | p
    · exfalso; apply payer; rw [Array.getElem?_eq_none (by omega)]; rfl
    · exact p
  have ctx := instructionContext_accounts a txn 28827387 hsize hsys
  have held : ∀ j k, j ≠ 0 → txn.staticKeys[j]? = some k →
      (a.instructionContext txn 28827387).accounts[j]? = some ((b.account k).getD Svm.emptyAccount) := by
    intro j k hj hkj
    rw [ctx, set!_get? _ _ _ _ hpos, ite_eq_right (Ne.symm hj), hbefore, Array.getElem?_map, keys, hkj]
    rfl
  -- The authority as the bank holds it, and the step's published words.
  have heldAuth := held 1 authority (by decide) rfl
  generalize hauth : (b.account authority).getD Svm.emptyAccount = auth at heldAuth authOrdinary authSize authLamports
  have small : auth.data.size < 2 ^ 64 := by unfold Svm.maxPermittedDataLength at authSize; omega
  have rel := relation_of_accepts state_length rfl (accepts (n := auth.data.size) authOrdinary small)
  -- The account words.
  have viewState : ∀ i, i < 62 → view state (pub auth.data.size) i = at! state i := fun i hi => by
    unfold view; rw [ite_eq_left hi]
  have src : AccountWords sourceKey source (view state (pub auth.data.size)) srcW :=
    accountWords_of (fun j hj => by
      rw [Nat.zero_add, viewState j (by omega), state_at j (by omega), ite_eq_left hj])
      (by decide +kernel) (by decide)
  have dst : AccountWords destinationKey destination (view state (pub auth.data.size)) dstW :=
    accountWords_of (fun j hj => by
      rw [viewState _ (by omega), state_at _ (by omega), ite_eq_right (by omega),
        show 31 + j - 31 = j by omega])
      (by decide +kernel) (by decide)
  -- The instruction as the runtime holds it.
  have i₀ : ((txn.instrInfo a.writable ix).accounts.getD 0 default).indexInTxn = 3 := by
    rw [wr]; decide +kernel
  have i₁ : ((txn.instrInfo a.writable ix).accounts.getD 1 default).indexInTxn = 2 := by
    rw [wr]; decide +kernel
  have i₂ : ((txn.instrInfo a.writable ix).accounts.getD 2 default).indexInTxn = 1 := by
    rw [wr]; decide +kernel
  have call : TransferCall (a.instructionContext txn 28827387) (txn.instrInfo a.writable ix) sourceKey
      destinationKey authority source destination auth (view state (pub auth.data.size))
      (UInt64.ofNat auth.data.size) := {
    count := by simp [Svm.Txn.instrInfo, ix]
    fresh := by rw [wr]; decide +kernel
    acc₀ := by rw [i₀, held 3 sourceKey (by decide) rfl, heldSource]; rfl
    acc₁ := by rw [i₁, held 2 destinationKey (by decide) rfl, heldDestination]; rfl
    acc₂ := by rw [i₂]; exact heldAuth
    key₀ := by rw [i₀]; show a.keys[3]? = _; rw [keys]; rfl
    key₁ := by rw [i₁]; show a.keys[2]? = _; rw [keys]; rfl
    key₂ := by rw [i₂]; show a.keys[1]? = _; rw [keys]; rfl
    signer := by rw [wr]; decide +kernel
    authSize := authSize
    authLen := rfl
    authLenWord := rfl
    authKey := fun i hi => by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
    ixSize := by rw [wr]; decide +kernel
    ixLen := by rw [wr]; decide +kernel
    tag := by rw [wr]; decide +kernel
    amount := rfl }
  have rules : TransferRules (a.instructionContext txn 28827387) (txn.instrInfo a.writable ix)
      Svm.Pubkey.tokenProgram auth :=
    ⟨by rw [wr]; decide +kernel, by rw [wr]; decide +kernel, rfl,
      by show (0 : Int) ≤ _; decide, authLamports⟩
  have hprogAcc : (a.instructionContext txn 28827387).accounts[4]? = some program := by
    rw [held 4 tokenProgramKey (by decide) rfl, heldProgram]; rfl
  have dep : Deployed (a.executionEnv b.toBank (a.instructionContext txn 28827387).accounts)
      (a.instructionContext txn 28827387) (txn.instrInfo a.writable ix) elf :=
    .v3 program programData programDataKey deployedAt upgradeAuthority hprogAcc programOwner programState
      (executableAccount_held a b.toBank txn _ hprogAcc programOwner programState
        (by rw [keys]; exact notListed) heldData dataFunded)
      dataOwner dataMeta dataState deployedBefore dataElf
  have prog : (a.instructionContext txn 28827387).programKey? (txn.instrInfo a.writable ix) =
      some Svm.Pubkey.tokenProgram := by
    show a.keys[4]? = _
    rw [keys, ← tokenProgramKey_eq]; rfl
  obtain ⟨r, exec, runC, -, -, effIn, cls, payerIs, payerIn⟩ :=
    transfer_commit rel b txn a rc tc (.inr fm) admit unseen hfee hload hsys
    (m := 0) rfl
    (fun j c hj h => by
      rw [Array.getElem?_eq_none (by show 1 ≤ j; omega)] at h; cases h)
    (by decide) prog call src dst rules dep
    (by rw [bud.1]; decide) (by rw [bud.2.1]; exact Nat.le_refl _) (by rw [bud.2.1]; decide)
    (by rw [bud.1, bud.2.1]; decide +kernel)
  rw [after_eq, effect_recorded] at effIn cls
  -- The fee payer's change is mainnet's.
  have payerChange : commitAt b (a.keys.getD 0 default) (paidPayer a 28827387) =
      ⟨keyOf feePayer, some (ofSvm feePayerBefore), some (ofSvm feePayerAfter)⟩ := by
    have k0 : a.keys.getD 0 default = feePayer := by rw [keys]; rfl
    rw [commitAt, k0, heldPayer, paidPayer, payer0]
    rfl
  refine ⟨r, exec, runC, effIn _ (List.mem_cons_self ..), effIn _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
    payerChange ▸ payerIn (by rw [wr]; rfl), fun c hc => ?_⟩
  rcases cls c hc with h | h | h
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr (.inl ((payerIs c hc h).trans payerChange)))
  · exact .inr (.inr (.inr h))

end SolanaLift.Mainnet
