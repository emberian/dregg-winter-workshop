import SolanaLift.Refine.Transaction
import SolanaLift.Refine.Commit
import SolanaLift.Refine.Admit

/-!
# The commit of an executed transaction

`commit_of_after` joins any leaf's transaction theorem to the bank. For a
transaction that the runtime model admits against a bank and executes
without error, leaving known accounts at known positions:

* `Svm.executeTxn` executes it without error;
* committing it (`Svm.SlotBank.commitAccounts`) is a run of its changes from
  the bank's state to the next bank's state (`commitAccounts_run`);
* the change at each written position is `commitAt`: the bank's account
  before, the account the transaction left after;
* every other change is the fee payer's, or leaves its account as it was.

The key list's facts come from admission (`admitTxn_ok`), not from
hypotheses. The leaves' bank theorems (`dataLeaf_commit`, `checked_commit`,
`transfer_commit`, `systemTransfer_commit`) are its instances.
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
    every change is the fee payer's, a no-op, or one of those; and the fee
    payer's change is `commitAt` of the fee payer's address and the account
    the transaction left there.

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
        ∃ i, i < n ∧ c = commitAt b (k i) (new i)) ∧
      (∀ c ∈ txnChanges b r, c.key = keyOf (a.keys.getD 0 default) →
        ∃ v, t'.accounts[0]? = some v ∧ c = commitAt b (a.keys.getD 0 default) v) ∧
      (∀ v, t'.accounts[0]? = some v → a.writable[0]? = some true →
        commitAt b (a.keys.getD 0 default) v ∈ txnChanges b r) := by
  obtain ⟨hk, hbefore, hwr, -⟩ := admitTxn_ok admit
  have distinctKeys := admissionKeys_distinct hk
  let r := executedRun b.toBank tx a L t' cu'
  refine ⟨r, ?_, commitAccounts_run b _ r distinctKeys, ?_, ?_, ?_, ?_⟩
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
  · intro c hc hkey0
    rw [txnChanges, mem_commitChanges] at hc
    obtain ⟨j, hj, hc⟩ := hc
    obtain ⟨kk, v, hk', hv, rfl⟩ := mem_commitChange hc
    change a.keys[j]? = some kk at hk'
    change t'.accounts[j]? = some v at hv
    have pos : 0 < a.keys.size := by
      rcases Nat.eq_zero_or_pos a.keys.size with e | p
      · rw [Array.getElem?_eq_none (by omega)] at hk'; cases hk'
      · exact p
    have k0 : a.keys[0]? = some (a.keys.getD 0 default) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem pos]; rfl
    have same : kk = a.keys.getD 0 default := keyOf_injective hkey0
    have j0 : j = 0 := by
      rcases Nat.eq_zero_or_pos j with h | h
      · exact h
      · exact absurd (by rw [k0, hk', same]) (distinctKeys 0 j h hj)
    subst j0
    exact ⟨v, hv, by rw [same]; rfl⟩
  · intro v hv hw
    rw [txnChanges, mem_commitChanges]
    have pos : 0 < a.keys.size := by
      have ws : a.writable.size = a.keys.size := by rw [hwr]; simp
      rcases Nat.eq_zero_or_pos a.keys.size with e | p
      · rw [Array.getElem?_eq_none (by omega)] at hw; cases hw
      · exact p
    refine ⟨0, pos, ?_⟩
    have k0 : a.keys[0]? = some (a.keys.getD 0 default) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem pos]; rfl
    rw [show r.admitted = a from rfl, show r.after = t'.accounts from rfl, commitChange_of k0 hv hw]
    exact List.mem_singleton_self _

end SolanaLift.Refine
