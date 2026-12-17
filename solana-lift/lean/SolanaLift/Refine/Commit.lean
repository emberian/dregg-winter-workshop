import SolanaLift.Refine.Account
import Svm.Spec.Block

/-!
# Committing a transaction, as the consensus statement's changes

The consensus side states a bank step as `PanZk.Solana.run`: a list of
changes, each naming an address, the account it held and the account it
holds after, applied in order to a state `Bytes → Option Account`. The
runtime model commits a successful transaction by `Svm.SlotBank.put` of each
writable account (`Svm.SlotBank.commitAccounts`, `commitStep`).

* `stateOf`: a bank's live accounts as the consensus side's state.
* `commitChanges`: the change of each writable account of the transaction,
  in key order, from the bank's account to the transaction's result.
* `commit_run`: applying those changes to the bank's state gives the state of
  the bank the runtime commits, when the transaction's keys are distinct
  (admission rejects a transaction naming an address twice).
* `commitAccounts_run`, `commit_account`: the same for `commitAccounts` and
  for `Svm.SlotBank.commit` of an outcome executed without error.
* `run_noop`: changes whose account before and after are equal can be left
  out of a run, so the list `solcons` folds may hold only real changes.
-/

namespace SolanaLift.Refine
open PanZk.Solana

set_option autoImplicit false

/-! ## The consensus state of a bank -/

/-- The account at each 32-byte address, as the consensus statement's account. -/
def stateOf (acct : Svm.Pubkey → Option Svm.Account) : State :=
  fun kb => if h : kb.toArray.size = 32 then (acct ⟨⟨kb.toArray⟩, h⟩).map ofSvm else none

theorem keyOf_size (k : Svm.Pubkey) : (keyOf k).toArray.size = 32 := k.size_eq

theorem keyOf_toArray (k : Svm.Pubkey) : (⟨⟨(keyOf k).toArray⟩, keyOf_size k⟩ : Svm.Pubkey) = k :=
  rfl

theorem stateOf_key (acct : Svm.Pubkey → Option Svm.Account) (k : Svm.Pubkey) :
    stateOf acct (keyOf k) = (acct k).map ofSvm := by
  simp only [stateOf, keyOf_size, dite_true]
  rfl

/-- Writing one address of the bank is writing one entry of its state. -/
theorem stateOf_write (acct : Svm.Pubkey → Option Svm.Account) (k : Svm.Pubkey)
    (v : Option Svm.Account) (old : Option Account) :
    stateOf (fun q => if q = k then v else acct q) =
      (stateOf acct).write ⟨keyOf k, old, v.map ofSvm⟩ := by
  funext kb
  simp only [State.write]
  by_cases e : kb = keyOf k
  · subst e
    rw [ite_eq_left rfl, stateOf_key, ite_eq_left rfl]
  · rw [ite_eq_right e]
    unfold stateOf
    split
    · rename_i h
      have ne : (⟨⟨kb.toArray⟩, h⟩ : Svm.Pubkey) ≠ k := by
        intro eq
        apply e
        rw [← eq]
        rfl
      dsimp only
      rw [ite_eq_right ne]
    · rfl

/-! ## Runs of changes -/

theorem run_append (s : State) (cs ds : List Change) :
    run s (cs ++ ds) = (run s cs).bind fun s' => run s' ds := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, run]
    split
    · exact ih _
    · rfl

/-- A change whose account before and after agree, from a state that holds
    that account, changes nothing; it may be left out of a run. -/
theorem run_noop (s : State) (c : Change) (cs : List Change) (same : c.old = c.new)
    (holds : s c.key = c.old) : run s (c :: cs) = run s cs := by
  have w : s.write c = s := by
    funext k
    simp only [State.write]
    split
    · rename_i e; rw [e, holds, same]
    · rfl
  simp only [run, holds, ite_true, w]

/-! ## The bank's accounts are live -/

theorem account_live (b : Svm.SlotBank) (k : Svm.Pubkey) (a : Svm.Account)
    (h : b.account k = some a) : a.lamports ≠ 0 := by
  unfold Svm.SlotBank.account Svm.AccountDelta.lookup at h
  split at h
  · unfold Svm.AccountStore.lookup at h
    obtain ⟨la, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact la.property
  · obtain ⟨la, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact la.property

/-- What a bank holds at an address, read as an account and stored again, is
    what it holds. -/
theorem get_stored (b : Svm.SlotBank) (k : Svm.Pubkey) :
    ((b.account k).getD Svm.emptyAccount).stored? = b.account k := by
  cases h : b.account k with
  | none => rfl
  | some a => simp [Svm.Account.stored?, account_live b k a h]

/-! ## The commit fold -/

/-- The bank after storing the writable accounts among the first `n` keys. -/
def commitUpTo (b : Svm.SlotBank) (keys : Array Svm.Pubkey) (writable : Array Bool)
    (after : Array Svm.Account) (n : Nat) : Svm.SlotBank :=
  (List.range n).foldl (Svm.SlotBank.commitStep keys writable after) b

/-- The change `commitStep` makes at key `i`, if it stores one. -/
def commitChange (b : Svm.SlotBank) (keys : Array Svm.Pubkey) (writable : Array Bool)
    (after : Array Svm.Account) (i : Nat) : List Change :=
  match keys[i]?, after[i]?, writable[i]? with
  | some k, some a, some true => [⟨keyOf k, (b.account k).map ofSvm, a.stored?.map ofSvm⟩]
  | _, _, _ => []

/-- The changes of the first `n` keys, in key order. -/
def commitChanges (b : Svm.SlotBank) (keys : Array Svm.Pubkey) (writable : Array Bool)
    (after : Array Svm.Account) : Nat → List Change
  | 0 => []
  | n + 1 => commitChanges b keys writable after n ++ commitChange b keys writable after n

theorem commitUpTo_succ (b : Svm.SlotBank) (keys : Array Svm.Pubkey) (writable : Array Bool)
    (after : Array Svm.Account) (n : Nat) :
    commitUpTo b keys writable after (n + 1) =
      Svm.SlotBank.commitStep keys writable after (commitUpTo b keys writable after n) n := by
  simp [commitUpTo, List.range_succ, List.foldl_append]

/-- Keys not among the first `n` keep their account. -/
theorem commitUpTo_untouched (b : Svm.SlotBank) (keys : Array Svm.Pubkey) (writable : Array Bool)
    (after : Array Svm.Account) (q : Svm.Pubkey) :
    ∀ n, (∀ i, i < n → keys[i]? ≠ some q) →
      (commitUpTo b keys writable after n).account q = b.account q := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have rest := ih (fun i hi => h i (by omega))
    rw [commitUpTo_succ]
    unfold Svm.SlotBank.commitStep
    cases hk : keys[n]? with
    | none => exact rest
    | some k =>
      cases ha : after[n]? with
      | none => exact rest
      | some a =>
        cases hw : writable[n]? with
        | none => exact rest
        | some w =>
          cases w with
          | false => exact rest
          | true =>
            show (Svm.SlotBank.put _ k a).account q = _
            rw [Svm.SlotBank.account_put, ite_eq_right (fun e => h n (by omega) (by rw [hk, e])), rest]

/-- **Committing is a run of the commit's changes.** With the transaction's
    keys distinct, applying the changes of its writable accounts, in key
    order, to the state of the bank gives the state of the bank after the
    commit. -/
theorem commit_run (b : Svm.SlotBank) (keys : Array Svm.Pubkey) (writable : Array Bool)
    (after : Array Svm.Account)
    (distinct : ∀ i j, i < j → j < keys.size → keys[i]? ≠ keys[j]?) :
    ∀ n, n ≤ keys.size → run (stateOf b.account) (commitChanges b keys writable after n) =
      some (stateOf (commitUpTo b keys writable after n).account) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [commitChanges, run_append, ih (by omega), Option.bind, commitUpTo_succ]
    unfold commitChange Svm.SlotBank.commitStep
    cases hk : keys[n]? with
    | none => rfl
    | some k =>
      cases ha : after[n]? with
      | none => rfl
      | some a =>
        cases hw : writable[n]? with
        | none => rfl
        | some w =>
          cases w with
          | false => rfl
          | true =>
            have untouched := commitUpTo_untouched b keys writable after k n (fun i hi e =>
              distinct i n hi (by omega) (e.trans hk.symm))
            have hput : ((commitUpTo b keys writable after n).put k a).account =
                fun q => if q = k then a.stored? else (commitUpTo b keys writable after n).account q :=
              funext fun q => Svm.SlotBank.account_put _ _ _ _
            show run _ [⟨keyOf k, (b.account k).map ofSvm, a.stored?.map ofSvm⟩] =
              some (stateOf ((commitUpTo b keys writable after n).put k a).account)
            simp only [run, stateOf_key, untouched, ite_true]
            rw [hput, stateOf_write _ k a.stored? ((b.account k).map ofSvm)]

/-- The changes of a transaction's commit: every writable key's, in key order. -/
def txnChanges (b : Svm.SlotBank) (r : Svm.ExecutedTxn) : List Change :=
  commitChanges b r.admitted.keys r.admitted.writable r.after r.admitted.keys.size

/-- **The commit of a transaction executed without error is a run of its
    changes.** -/
theorem commitAccounts_run (b : Svm.SlotBank) (numSignatures : Nat) (r : Svm.ExecutedTxn)
    (distinct : ∀ i j, i < j → j < r.admitted.keys.size →
      r.admitted.keys[i]? ≠ r.admitted.keys[j]?) :
    run (stateOf b.account) (txnChanges b r) =
      some (stateOf (b.commitAccounts numSignatures (.executed r none)).account) :=
  commit_run b _ _ _ distinct _ (Nat.le_refl _)

/-- `Svm.SlotBank.commit` stores what `commitAccounts` stores. -/
theorem commit_account (b b' : Svm.SlotBank) (tx : Svm.Txn) (o : Svm.TxnOutcome)
    (h : b.commit tx o = .ok b') : b'.account = (b.commitAccounts tx.numSignatures o).account := by
  unfold Svm.SlotBank.commit at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · injection h with e
      subst e
      split <;> rfl
    · cases h

end SolanaLift.Refine
