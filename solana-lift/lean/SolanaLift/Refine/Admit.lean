import Svm.Spec.Txn.Execute

/-!
# What admission establishes

`Svm.admitTxn` decides whether a transaction may be in a block at all. A
transaction it admits names each address once, reads its accounts from the
bank, and has one writable flag per address. The statements here are about
`Svm` alone; later files use them to discharge the hypotheses of the leaf
theorems that concern the transaction's key list.
-/

namespace SolanaLift.Refine

set_option autoImplicit false

/-- **Admitted keys are distinct.** `Svm.Txn.admissionKeys` rejects a key
    list that names an address twice (`accountLoadedTwice`). -/
theorem admissionKeys_distinct {tx : Svm.Txn} {bank : Svm.Bank} {keys : Array Svm.Pubkey}
    (h : tx.admissionKeys bank = .ok keys) :
    ∀ i j, i < j → j < keys.size → keys[i]? ≠ keys[j]? := by
  unfold Svm.Txn.admissionKeys at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i lookedUp _
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hany
          cases h
          intro i j hij hj e
          apply hany
          rw [List.any_eq_true]
          refine ⟨⟨i, by omega⟩, List.mem_finRange _, ?_⟩
          rw [Array.contains_iff_mem, Array.mem_extract_iff_getElem]
          refine ⟨j - (i + 1), by simp only [Array.size_append] at hj ⊢; omega, ?_⟩
          rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hj] at e
          simp only [show i + 1 + (j - (i + 1)) = j by omega]
          exact (Option.some.inj e).symm

/-- **An admitted transaction's accounts are the bank's.** Its key list
    passed `admissionKeys`, its accounts before are the bank's at those keys
    (an absent account read as empty), it has one writable flag per key, and
    its compute budget is the one its instructions request. -/
theorem admitTxn_ok {bank : Svm.Bank} {tx : Svm.Txn} {a : Svm.Admitted}
    (h : Svm.admitTxn bank tx = .ok a) :
    tx.admissionKeys bank = .ok a.keys ∧
      a.before = a.keys.map (fun k => (bank.account k).getD Svm.emptyAccount) ∧
      a.writable = (Array.range a.keys.size).map (tx.isWritable a.keys) ∧
      (tx.readBudget >>= fun p => p.resolve tx) = .ok a.budget := by
  unfold Svm.admitTxn at h
  by_cases hv : (tx.format.isV1 && !bank.features.active .enable_tx_v1) = true
  · simp [hv, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · simp only [hv, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure] at h
    cases hb : tx.readBudget with
    | error e => simp only [hb] at h; cases h
    | ok pending =>
      simp only [hb] at h
      cases hr : bank.sysvars.rent with
      | none => simp only [hr] at h; cases h
      | some rent =>
        simp only [hr] at h
        cases hk : tx.admissionKeys bank with
        | error e => simp only [hk] at h; cases h
        | ok keys =>
          simp only [hk] at h
          cases hd : pending.resolve tx with
          | error e => simp only [hd] at h; cases h
          | ok budget =>
            simp only [hd] at h
            cases ha : Svm.checkAge bank tx keys ((Array.range keys.size).map (tx.isWritable keys))
                (keys.map fun k => (bank.account k).getD Svm.emptyAccount) with
            | error e => simp only [ha] at h; cases h
            | ok nonce =>
              simp only [ha] at h
              cases h
              exact ⟨rfl, rfl, rfl, hd⟩

end SolanaLift.Refine
