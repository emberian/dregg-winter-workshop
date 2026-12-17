import SolanaLift.Refine.TransferBank
import SolanaLift.Mainnet.Step482625338

/-!
# The Transfer leaf on a transaction mainnet executed

`tx66_commit` is `transfer_commit` on mainnet slot 482,625,338, transaction
66 (`SolanaLift.Mainnet.Tx482625338`): for every bank that admits that
transaction and holds its two token accounts as mainnet recorded them before
it, Svm executes it without error; committing it is a run of changes from the
bank's state to the next bank's; the source's and the destination's changes,
from the recorded accounts before to the accounts mainnet recorded after, are
among them; and every other change is the fee payer's or a no-op.

Every hypothesis of `transfer_commit` that the transaction and the recorded
accounts decide is discharged here: the circuit step (`relation_of_accepts`
on the recorded images), the key list admission reads and its writable
flags, the compute budget, the instruction's accounts and data, the account
words and the program's account rules. What stays a hypothesis is what only
the bank decides: that it admits the transaction (`admit`) unseen by its
status cache (`unseen`), that its fee payer validates (`hfee`) and its
accounts load (`hload`), that it holds the two token accounts as recorded and
the token program's ELF, and the authority's data length and lamports; and
the two certificates of the ELF (`rc`, `tc`), which `solana-lift-replay`
checks on `programs/spl_token.so`.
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

/-- No compute budget instruction: 200,000 units and the default heap. -/
theorem budget_txn : ((txn.readBudget >>= fun p => p.resolve txn).toOption.map
    fun b => (b.unitLimit, b.heapSize)) = some (200000, 32768) := by decide +kernel

/-! ## The commit -/

set_option maxHeartbeats 4000000 in
/-- **Mainnet slot 482,625,338, transaction 66, in the bank.** For every
    bank `b` that admits the transaction (unseen by its status cache), with a
    fee payer that validates and accounts that load, holding the source and
    the destination token accounts as mainnet recorded them before the
    transaction and the token program's ELF (certified by `rc` and `tc`),
    whose authority account is not a multisignature account and fits the
    runtime's limits: `Svm.executeTxn` executes the transaction without
    error; committing it is a run of its changes from the bank's state to
    the next bank's; the source's and the destination's changes, from the
    accounts recorded before to the accounts mainnet recorded after, are
    among them; and every change is one of those two, the fee payer's, or
    leaves its account as it was. -/
theorem tx66_commit (b : Svm.SlotBank) (a : Svm.Admitted) {elf : ByteArray}
    (rc : RuntimeCertificate b.features elf) (tc : Decompile.SplToken.Certificate elf)
    (admit : Svm.admitTxn b.toBank txn = .ok a)
    (unseen : (a.nonce.isNone && b.toBank.alreadyProcessed txn) = false) {L : Nat}
    (hfee : (if txn.isWritableInMessage 0 then
        Svm.validateFeePayer b.toBank a.rent (a.before[0]?.getD Svm.emptyAccount)
          (min (txn.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1))
      else .error .accountNotFound) = .ok L)
    (hload : (Svm.loadAccounts b.toBank txn a.keys (a.instructionContext txn L).accounts
      a.budget.loadedAccountsDataSizeLimit).2 = .ok ())
    (heldSource : b.account sourceKey = some source)
    (heldDestination : b.account destinationKey = some destination)
    (heldProgram : ∃ p, b.account tokenProgramKey = some p ∧ p.owner = Svm.Pubkey.bpfLoader ∧ p.data = elf)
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
      (∀ c ∈ txnChanges b r, c = ⟨keyOf sourceKey, some (ofSvm source), some (ofSvm sourceAfter)⟩ ∨
        c = ⟨keyOf destinationKey, some (ofSvm destination), some (ofSvm destinationAfter)⟩ ∨
        c.key = keyOf feePayer ∨ c.old = c.new) := by
  obtain ⟨hk, hbefore, hwr, hbud⟩ := admitTxn_ok admit
  have keys : a.keys = txn.staticKeys := by
    rw [admissionKeys_txn] at hk
    exact (Except.ok.inj hk).symm
  have wr : a.writable = #[true, false, true, true, false] := by rw [hwr, keys]; exact writable_txn
  have bud : a.budget.unitLimit = 200000 ∧ a.budget.heapSize = 32768 := by
    have h := congrArg (fun r : Except Svm.TxnError Svm.ComputeBudget =>
      r.toOption.map fun b => (b.unitLimit, b.heapSize)) hbud
    rw [budget_txn] at h
    simp [Except.toOption] at h
    exact ⟨h.1.symm, h.2.symm⟩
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
  have ctx := instructionContext_accounts a txn L hsize hsys
  have held : ∀ j k, j ≠ 0 → txn.staticKeys[j]? = some k →
      (a.instructionContext txn L).accounts[j]? = some ((b.account k).getD Svm.emptyAccount) := by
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
  have call : TransferCall (a.instructionContext txn L) (txn.instrInfo a.writable ix) sourceKey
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
  have rules : TransferRules (a.instructionContext txn L) (txn.instrInfo a.writable ix)
      Svm.Pubkey.tokenProgram auth :=
    ⟨by rw [wr]; decide +kernel, by rw [wr]; decide +kernel, rfl,
      by show (0 : Int) ≤ _; decide, authLamports⟩
  obtain ⟨p, hp, howner, hdata⟩ := heldProgram
  have pa : ProgramAccount (a.instructionContext txn L) (txn.instrInfo a.writable ix) elf :=
    ⟨⟨p, by rw [show (txn.instrInfo a.writable ix).programIdx = 4 from rfl, held 4 tokenProgramKey
      (by decide) rfl, hp]; rfl, howner, hdata⟩⟩
  have prog : (a.instructionContext txn L).programKey? (txn.instrInfo a.writable ix) =
      some Svm.Pubkey.tokenProgram := by
    show a.keys[4]? = _
    rw [keys, ← tokenProgramKey_eq]; rfl
  obtain ⟨r, exec, runC, -, -, effIn, cls⟩ := transfer_commit rel b txn a rc tc admit unseen hfee hload hsys
    (m := 0) rfl
    (fun j c hj h => by
      rw [Array.getElem?_eq_none (by show 1 ≤ j; omega)] at h; cases h)
    (by decide) prog call src dst rules pa
    (by rw [bud.1]; decide) (by rw [bud.2]; exact Nat.le_refl _) (by rw [bud.2]; decide)
    (by rw [bud.1, bud.2]; decide +kernel)
  rw [after_eq, effect_recorded] at effIn cls
  refine ⟨r, exec, runC, effIn _ (List.mem_cons_self ..), effIn _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
    fun c hc => ?_⟩
  rcases cls c hc with h | h | h
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · right; right; left
    rw [h, keys]; rfl
  · exact .inr (.inr (.inr h))

end SolanaLift.Mainnet
