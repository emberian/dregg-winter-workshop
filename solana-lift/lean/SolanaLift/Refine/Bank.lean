import SolanaLift.Refine.Transaction
import SolanaLift.Refine.Commit
import SolanaLift.Refine.Admit

/-!
# The Transfer leaf in the bank

`transfer_commit` joins the Transfer leaf to the bank. For a step of the
emitted Transfer circuit and a transaction that the runtime model admits
against a bank, whose only instruction is an owner `Transfer` on the step's
accounts:

* `Svm.executeTxn` executes it without error;
* committing it (`Svm.SlotBank.commitAccounts`) is a run of its changes from
  the bank's state to the next bank's state (`commitAccounts_run`);
* both changes of the leaf's published effect are among those changes;
* every other change is the fee payer's, or leaves its account as it was.

So the leaf's effect plus the fee payer's charge is everything the
transaction does to the bank. The key list's facts come from admission
(`admitTxn_ok`), not from hypotheses.
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf SolanaLift SolanaLift.Transfer PanZk.Solana
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound

set_option autoImplicit false

/-! ## Facts the proof uses -/

/-- A fee payer that validates holds lamports and is a system account. -/
theorem validateFeePayer_ok {bank : Svm.Bank} {rent : Svm.RentSysvar} {acct : Svm.Account}
    {fee L : Nat} (h : Svm.validateFeePayer bank rent acct fee = .ok L) :
    acct.lamports ≠ 0 ∧ acct.owner = Svm.Pubkey.systemProgram := by
  unfold Svm.validateFeePayer at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i h₁ h₂
      exact ⟨h₁, by simpa using h₂⟩

theorem token_ne_system : Svm.Pubkey.tokenProgram ≠ Svm.Pubkey.systemProgram := by decide

theorem set!_get? {α : Type} (xs : Array α) (i j : Nat) (v : α) (hi : i < xs.size) :
    (xs.set! i v)[j]? = if i = j then some v else xs[j]? := by
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  simp [hi]

/-- An instruction position's writable flag is the transaction's flag for
    its key. -/
theorem instrInfo_writable (tx : Svm.Txn) (w : Array Bool) (ix : Svm.CompiledInstr) (i : Nat)
    (hi : i < ix.accounts.size) :
    ((tx.instrInfo w ix).accounts.getD i default).isWritable =
      w.getD ((tx.instrInfo w ix).accounts.getD i default).indexInTxn false := by
  simp [Svm.Txn.instrInfo, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_eq_getElem hi]

theorem getD_true {w : Array Bool} {i : Nat} (h : w.getD i false = true) : w[i]? = some true := by
  rw [Array.getD_eq_getD_getElem?] at h
  cases e : w[i]? with
  | none => rw [e] at h; cases h
  | some v => rw [e] at h; cases h; rfl

theorem mem_commitChanges {b : Svm.SlotBank} {keys : Array Svm.Pubkey} {w : Array Bool}
    {after : Array Svm.Account} {c : Change} :
    ∀ n, c ∈ commitChanges b keys w after n ↔ ∃ i, i < n ∧ c ∈ commitChange b keys w after i := by
  intro n
  induction n with
  | zero => simp [commitChanges]
  | succ n ih =>
    simp only [commitChanges, List.mem_append, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_or_ge i n with lt | ge
      · exact .inl ⟨i, lt, h⟩
      · rw [show i = n by omega] at h; exact .inr h

theorem mem_commitChange {b : Svm.SlotBank} {keys : Array Svm.Pubkey} {w : Array Bool}
    {after : Array Svm.Account} {c : Change} {i : Nat} (h : c ∈ commitChange b keys w after i) :
    ∃ k x, keys[i]? = some k ∧ after[i]? = some x ∧
      c = ⟨keyOf k, (b.account k).map ofSvm, x.stored?.map ofSvm⟩ := by
  unfold commitChange at h
  split at h
  · rename_i k x hk hx _
    exact ⟨k, x, hk, hx, List.mem_singleton.1 h⟩
  · cases h

theorem commitChange_of {b : Svm.SlotBank} {keys : Array Svm.Pubkey} {w : Array Bool}
    {after : Array Svm.Account} {i : Nat} {k : Svm.Pubkey} {x : Svm.Account}
    (hk : keys[i]? = some k) (hx : after[i]? = some x) (hw : w[i]? = some true) :
    commitChange b keys w after i = [⟨keyOf k, (b.account k).map ofSvm, x.stored?.map ofSvm⟩] := by
  simp [commitChange, hk, hx, hw]

theorem stored_live {a : Svm.Account} (h : a.lamports ≠ 0) : a.stored? = some a := by
  simp [Svm.Account.stored?, h]

/-! ## The commit, account by account -/

/-- The change the commit makes at address `k` for an account the
    transaction left as `v`: the bank's account before, `v` after (none when
    `v` holds no lamports). -/
def commitAt (b : Svm.SlotBank) (k : Svm.Pubkey) (v : Svm.Account) : Change :=
  ⟨keyOf k, (b.account k).map ofSvm, v.stored?.map ofSvm⟩

set_option maxHeartbeats 1000000 in
/-- **The commit of an executed transaction, account by account.** For a
    transaction the runtime admits against bank `b` (unseen by its status
    cache) and executes without error, leaving the accounts `new i` at
    positions `idx i` (`i < n`, addresses `k i`) and every other position but
    the fee payer's as it was: `Svm.executeTxn` executes it; committing it is
    a run of its changes from the bank's state to the next bank's state; the
    change at each writable position `idx i` is `commitAt b (k i) (new i)`;
    and every change is the fee payer's, a no-op, or one of those.

    Program-independent: a leaf supplies `exec` (its transaction theorem) and
    what its instruction left (`hnew`, `hother`). -/
theorem commit_of_after (b : Svm.SlotBank) (tx : Svm.Txn) (a : Svm.Admitted)
    (admit : Svm.admitTxn b.toBank tx = .ok a)
    (unseen : (a.nonce.isNone && b.toBank.alreadyProcessed tx) = false) {L : Nat} {t' : Svm.TxnCtx}
    {cu' : Nat} (exec : Svm.executeAdmitted b.toBank tx a = .ok (executedOk b.toBank tx a L t' cu'))
    {n : Nat} {idx : Nat → Nat} {k : Nat → Svm.Pubkey} {new : Nat → Svm.Account}
    (hkey : ∀ i, i < n → a.keys[idx i]? = some (k i))
    (hnew : ∀ i, i < n → t'.accounts[idx i]? = some (new i))
    (hother : ∀ j, j ≠ 0 → (∀ i, i < n → idx i ≠ j) → t'.accounts[j]? = a.before[j]?) :
    ∃ r : Svm.ExecutedTxn,
      Svm.executeTxn b.toBank tx = .ok (.executed r none) ∧
      run (stateOf b.account) (txnChanges b r) =
        some (stateOf (b.commitAccounts tx.numSignatures (.executed r none)).account) ∧
      (∀ i, i < n → a.writable[idx i]? = some true → commitAt b (k i) (new i) ∈ txnChanges b r) ∧
      (∀ c ∈ txnChanges b r, c.key = keyOf (a.keys.getD 0 default) ∨ c.old = c.new ∨
        ∃ i, i < n ∧ c = commitAt b (k i) (new i)) := by
  obtain ⟨hk, hbefore, -⟩ := admitTxn_ok admit
  have distinctKeys := admissionKeys_distinct hk
  let r := executedRun b.toBank tx a L t' cu'
  refine ⟨r, ?_, commitAccounts_run b _ r distinctKeys, ?_, ?_⟩
  · rw [executeTxn_admitted b.toBank tx a admit unseen, exec]
    rfl
  · intro i hi hw
    rw [txnChanges, mem_commitChanges]
    have hlt : idx i < a.keys.size := by
      rcases Nat.lt_or_ge (idx i) a.keys.size with h | h
      · exact h
      · have hk₁ := hkey i hi
        rw [Array.getElem?_eq_none h] at hk₁; cases hk₁
    refine ⟨idx i, hlt, ?_⟩
    rw [show r.admitted = a from rfl, show r.after = t'.accounts from rfl,
      commitChange_of (hkey i hi) (hnew i hi) hw]
    exact List.mem_singleton_self _
  · intro c hc
    rw [txnChanges, mem_commitChanges] at hc
    obtain ⟨j, hj, hc⟩ := hc
    obtain ⟨kk, v, hk', hv, rfl⟩ := mem_commitChange hc
    change a.keys[j]? = some kk at hk'
    change t'.accounts[j]? = some v at hv
    by_cases hm : ∃ i, i < n ∧ idx i = j
    · obtain ⟨i, hi, rfl⟩ := hm
      rw [hnew i hi] at hv
      cases hv
      rw [hkey i hi] at hk'
      cases hk'
      exact .inr (.inr ⟨i, hi, rfl⟩)
    by_cases z : j = 0
    · subst z
      left
      show keyOf kk = keyOf (a.keys.getD 0 default)
      rw [Array.getD_eq_getD_getElem?, hk']
      rfl
    · right; left
      rw [hother j z (fun i h e => hm ⟨i, h, e⟩), hbefore, Array.getElem?_map, hk'] at hv
      show (b.account kk).map ofSvm = v.stored?.map ofSvm
      have hv' : (b.account kk).getD Svm.emptyAccount = v := Option.some.inj hv
      rw [← hv', get_stored]

/-! ## The join -/

set_option maxHeartbeats 2000000 in
/-- **The Transfer leaf in the bank.** For a step `(s, x, t)` of the
    registered Transfer relation and a transaction the runtime admits against
    bank `b` (unseen by its status cache), whose only instruction is an owner
    `Transfer` on the images of `s`, with a fee payer that validates and
    accounts that load: `Svm.executeTxn` executes it without error; committing
    it is a run of its changes from the bank's state to the state of the bank
    after the commit; both changes of the leaf's published effect are among
    those changes; and every other change is the fee payer's or leaves its
    account as it was.

    Hypotheses beyond the leaf's (`TransferCall`, `TransferRules`,
    `ProgramAccount`, discharged by the transaction and the bank's program
    account): `hfee`, `hload` (evaluations of `Svm.validateFeePayer` and
    `Svm.loadAccounts`), `hsys` (no instructions sysvar among the keys), and
    the compute budget's limits. -/
theorem transfer_commit {s x tt : List Word} (rel : Relation transferStep ports s x tt)
    (b : Svm.SlotBank) (tx : Svm.Txn) (a : Svm.Admitted) {elf : ByteArray}
    (rc : RuntimeCertificate b.features elf) (tc : Decompile.SplToken.Certificate elf)
    (admit : Svm.admitTxn b.toBank tx = .ok a)
    (unseen : (a.nonce.isNone && b.toBank.alreadyProcessed tx) = false)
    {ix : Svm.CompiledInstr} (hin : tx.instrs = #[ix]) {L : Nat}
    (hfee : (if tx.isWritableInMessage 0 then
        Svm.validateFeePayer b.toBank a.rent (a.before[0]?.getD Svm.emptyAccount)
          (min (tx.signatureFee + a.budget.priorityFee) (2 ^ 64 - 1))
      else .error .accountNotFound) = .ok L)
    (hload : (Svm.loadAccounts b.toBank tx a.keys (a.instructionContext tx L).accounts
      a.budget.loadedAccountsDataSizeLimit).2 = .ok ())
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
    ∃ r : Svm.ExecutedTxn,
      Svm.executeTxn b.toBank tx = .ok (.executed r none) ∧
      run (stateOf b.account) (txnChanges b r) =
        some (stateOf (b.commitAccounts tx.numSignatures (.executed r none)).account) ∧
      (∀ c ∈ (effect s tt).changes, c ∈ txnChanges b r) ∧
      (∀ c ∈ txnChanges b r,
        c ∈ (effect s tt).changes ∨ c.key = keyOf (a.keys.getD 0 default) ∨ c.old = c.new) := by
  obtain ⟨hk, hbefore, -⟩ := admitTxn_ok admit
  have distinct := admissionKeys_distinct hk
  have hsize : a.before.size = a.keys.size := by rw [hbefore, Array.size_map]
  -- The fee payer.
  have payer : (a.before[0]?.getD Svm.emptyAccount).lamports ≠ 0 ∧
      (a.before[0]?.getD Svm.emptyAccount).owner = Svm.Pubkey.systemProgram := by
    split at hfee
    · exact validateFeePayer_ok hfee
    · cases hfee
  have hpos : 0 < a.before.size := by
    rcases Nat.eq_zero_or_pos a.before.size with e | p
    · exfalso
      apply payer.1
      rw [Array.getElem?_eq_none (by omega)]
      rfl
    · exact p
  obtain ⟨d₀, d₁, t', exec, hafter, eff⟩ := transfer_executeAdmitted rel b.toBank tx a rc tc hin hfee
    hload hsize hpos hsys prog call src dst rules pa hcu heap heapMax budget
  -- The leaf's two accounts in the key list.
  have count := call.count
  have ctx := instructionContext_accounts a tx L hsize hsys
  have acc₀ := call.acc₀
  have acc₁ := call.acc₁
  rw [ctx] at acc₀ acc₁
  have key₀ : a.keys[((tx.instrInfo a.writable ix).accounts.getD 0 default).indexInTxn]? = some k₀ :=
    call.key₀
  have key₁ : a.keys[((tx.instrInfo a.writable ix).accounts.getD 1 default).indexInTxn]? = some k₁ :=
    call.key₁
  have ne₀₁ := fresh_ne (tx.instrInfo a.writable ix).accounts 1 0 (by decide) (by omega)
    (call.fresh 1 (by decide))
  have ixs : 2 < ix.accounts.size := by
    have := call.count; simp [Svm.Txn.instrInfo] at this; omega
  have wr₀ := rules.writable₀
  rw [instrInfo_writable tx a.writable ix 0 (by omega)] at wr₀
  have wr₁ := rules.writable₁
  rw [instrInfo_writable tx a.writable ix 1 (by omega)] at wr₁
  replace wr₀ := getD_true wr₀
  replace wr₁ := getD_true wr₁
  generalize ((tx.instrInfo a.writable ix).accounts.getD 0 default).indexInTxn = i₀
    at acc₀ key₀ ne₀₁ wr₀ hafter
  generalize ((tx.instrInfo a.writable ix).accounts.getD 1 default).indexInTxn = i₁
    at acc₁ key₁ ne₀₁ wr₁ hafter
  obtain ⟨own₀, own₁⟩ := owner_of_relation rel src dst
  obtain ⟨live₀, live₁⟩ := relation_live rel
  have lam₀ : a₀.lamports ≠ 0 := by rw [src.lamports]; omega
  have lam₁ : a₁.lamports ≠ 0 := by rw [dst.lamports]; omega
  have ne₀ : i₀ ≠ 0 := by
    intro e
    rw [e, set!_get? _ _ _ _ hpos, ite_eq_left rfl] at acc₀
    have := congrArg Svm.Account.owner (Option.some.inj acc₀)
    exact token_ne_system (own₀.symm.trans (this.symm.trans payer.2))
  have ne₁ : i₁ ≠ 0 := by
    intro e
    rw [e, set!_get? _ _ _ _ hpos, ite_eq_left rfl] at acc₁
    have := congrArg Svm.Account.owner (Option.some.inj acc₁)
    exact token_ne_system (own₁.symm.trans (this.symm.trans payer.2))
  rw [set!_get? _ _ _ _ hpos, ite_eq_right (Ne.symm ne₀)] at acc₀
  rw [set!_get? _ _ _ _ hpos, ite_eq_right (Ne.symm ne₁)] at acc₁
  have lt₀ : i₀ < a.before.size := by
    rcases Nat.lt_or_ge i₀ a.before.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at acc₀; cases acc₀
  have lt₁ : i₁ < a.before.size := by
    rcases Nat.lt_or_ge i₁ a.before.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at acc₁; cases acc₁
  -- The bank holds the two accounts.
  have bank_at : ∀ (i : Nat) (k : Svm.Pubkey) (v : Svm.Account), a.keys[i]? = some k →
      a.before[i]? = some v → v.lamports ≠ 0 → b.account k = some v := by
    intro i k v hk' hv hl
    rw [hbefore, Array.getElem?_map, hk'] at hv
    have hv' : (b.account k).getD Svm.emptyAccount = v := Option.some.inj hv
    cases e : b.account k with
    | none => rw [e] at hv'; exact absurd (by rw [← hv']; rfl) hl
    | some u => rw [e] at hv'; rw [← hv']; rfl
  have bank₀ := bank_at _ _ _ key₀ acc₀ lam₀
  have bank₁ := bank_at _ _ _ key₁ acc₁ lam₁
  -- The accounts after, position by position.
  have after_at : ∀ i, t'.accounts[i]? =
      if i₁ = i then some { a₁ with data := d₁ } else if i₀ = i then some { a₀ with data := d₀ }
      else if 0 = i then some (paidPayer a L) else a.before[i]? := by
    intro i
    rw [hafter, set!_get? _ _ _ _ (by rw [Array.size_set!, Array.size_set!]; exact lt₁),
      set!_get? _ _ _ _ (by rw [Array.size_set!]; exact lt₀), set!_get? _ _ _ _ hpos]
  have src_change : (⟨keyOf k₀, some (ofSvm a₀), some (ofSvm { a₀ with data := d₀ })⟩ : Change) ∈
      txnChanges b (executedRun b.toBank tx a L t'
        (a.budget.unitLimit - Svm.heapCost a.budget.heapSize - 76)) := by
    rw [txnChanges, mem_commitChanges]
    refine ⟨i₀, show i₀ < a.keys.size by rw [← hsize]; exact lt₀, ?_⟩
    have ha : t'.accounts[i₀]? = some { a₀ with data := d₀ } := by
      rw [after_at, ite_eq_right (Ne.symm ne₀₁), ite_eq_left rfl]
    rw [show (executedRun b.toBank tx a L t' _).after = t'.accounts from rfl,
      show (executedRun b.toBank tx a L t' _).admitted = a from rfl,
      commitChange_of key₀ ha wr₀, bank₀, stored_live (show ({ a₀ with data := d₀ } : Svm.Account).lamports ≠ 0 from lam₀)]
    exact List.mem_singleton_self _
  have dst_change : (⟨keyOf k₁, some (ofSvm a₁), some (ofSvm { a₁ with data := d₁ })⟩ : Change) ∈
      txnChanges b (executedRun b.toBank tx a L t'
        (a.budget.unitLimit - Svm.heapCost a.budget.heapSize - 76)) := by
    rw [txnChanges, mem_commitChanges]
    refine ⟨i₁, show i₁ < a.keys.size by rw [← hsize]; exact lt₁, ?_⟩
    have ha : t'.accounts[i₁]? = some { a₁ with data := d₁ } := by
      rw [after_at, ite_eq_left rfl]
    rw [show (executedRun b.toBank tx a L t' _).after = t'.accounts from rfl,
      show (executedRun b.toBank tx a L t' _).admitted = a from rfl,
      commitChange_of key₁ ha wr₁, bank₁, stored_live (show ({ a₁ with data := d₁ } : Svm.Account).lamports ≠ 0 from lam₁)]
    exact List.mem_singleton_self _
  refine ⟨executedRun b.toBank tx a L t' (a.budget.unitLimit - Svm.heapCost a.budget.heapSize - 76),
    ?_, commitAccounts_run b _ _ distinct, ?_, ?_⟩
  · rw [executeTxn_admitted b.toBank tx a admit unseen, exec]
    rfl
  · rw [eff]
    intro c hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · exact src_change
    · exact dst_change
  · intro c hc
    rw [txnChanges, mem_commitChanges] at hc
    obtain ⟨i, hi, hc⟩ := hc
    obtain ⟨k, v, hk', hv, rfl⟩ := mem_commitChange hc
    change a.keys[i]? = some k at hk'
    change t'.accounts[i]? = some v at hv
    rw [after_at] at hv
    by_cases e₁ : i₁ = i
    · subst e₁
      rw [ite_eq_left rfl] at hv
      cases hv
      rw [key₁] at hk'; cases hk'
      left; rw [eff, bank₁, stored_live (show ({ a₁ with data := d₁ } : Svm.Account).lamports ≠ 0 from lam₁)]
      simp
    · rw [ite_eq_right e₁] at hv
      by_cases e₀ : i₀ = i
      · subst e₀
        rw [ite_eq_left rfl] at hv
        cases hv
        rw [key₀] at hk'; cases hk'
        left; rw [eff, bank₀, stored_live (show ({ a₀ with data := d₀ } : Svm.Account).lamports ≠ 0 from lam₀)]
        simp
      · rw [ite_eq_right e₀] at hv
        by_cases ez : 0 = i
        · subst ez
          right; left
          show keyOf k = keyOf (a.keys.getD 0 default)
          rw [Array.getD_eq_getD_getElem?, hk']
          rfl
        · rw [ite_eq_right ez] at hv
          right; right
          show (b.account k).map ofSvm = v.stored?.map ofSvm
          rw [hbefore, Array.getElem?_map, hk'] at hv
          rw [← Option.some.inj hv]
          exact congrArg (Option.map ofSvm) (get_stored b k).symm

end SolanaLift.Refine
