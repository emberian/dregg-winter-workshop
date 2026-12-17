-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TxEnvelope

/-!
# Admission from checks on words, for access-list and blob transactions

`TxEnvelope.admit_eip1559` and `TxPlainCircuit.admit_legacy` give Jaune's `Transaction.admit`
from comparisons of a transaction's words with the block's and the sender's account's. This
module gives the same for the two other call types a block holds: access-list transactions
(EIP-2930) and blob transactions (EIP-4844), on every fork without state gas. Each is
`admit_core` (admission is its checks in Jaune's order, each passing) at the type's checks.

Both take the sender's code either empty or, on a fork that admits delegated senders (EIP-7702),
a delegation designator (`sender_ok`), which is what Jaune's `checkTransactionSenderCodeFor`
accepts.

Who discharges the hypotheses of `admit_eip2930` and `admit_eip4844`: `hrec` is the signature
circuit (`TxSig`); the block's gas and blob gas used are the chained words
(`BlockLog.OutW.Holds`); the rest are comparisons of published words.
-/

namespace Dreggference.Evm.TxAdmit
open Jaune
set_option autoImplicit false

/-- **Admission is its checks.** On a fork without state gas, `Transaction.admit` succeeds with the
admitted words the checks compute when each check passes. -/
theorem admit_core {block : BlockContext} {state : State} {bout : BlockOutput} {tx : Jaune.Transaction}
    {index : Nat} {s : Address} {ig fl p mg mc bg : Nat} {bh : List Hash32}
    (hsg : block.rules.stateGas = none)
    (hval : validateTransaction block.rules tx 0 = .ok (ig, fl))
    (hlim : checkTransactionGasLimits block
      {bout with transactionsTrie := bout.transactionsTrie.insert (Rlp.Item.bytes index.toBytes).toBytes tx}
      tx = .ok bg)
    (hcid : checkTransactionChainId block tx = .ok ())
    (hrec : recoverSender block.chainId tx = .ok s)
    (hfee : checkTransactionGasFee block tx = .ok (p, mg))
    (hblob : checkTransactionBlobData block tx mg = .ok (mc, bh))
    (hrecv : checkTransactionReceiver tx = .ok ())
    (hauth : checkTransactionAuthorizationList tx = .ok ())
    (hsender : checkTransactionSenderAccountFor block.rules (state.get s) tx mc = .ok ()) :
    Transaction.admit block state bout tx index =
      .ok ⟨{bout with
              transactionsTrie := bout.transactionsTrie.insert (Rlp.Item.bytes index.toBytes).toBytes tx},
            s, p, bh, bg, ig, fl⟩ := by
  unfold Transaction.admit
  simp only [bind, Except.bind, pure, Except.pure, recoverValidationSender, hsg, Except.mapError, hval]
  unfold checkTransaction
  simp only [bind, Except.bind, Except.mapError, hlim, hcid, hrec, hfee, hblob, hrecv, hauth, hsender]

/-- The intrinsic-gas and nonce checks of a call, on a fork without state gas. -/
theorem validate_ok {rules : ForkRules} {tx : Jaune.Transaction} {t : Address}
    (hsg : rules.stateGas = none) (hto : tx.type.to? = some t)
    (hig : (Transaction.intrinsicGas rules tx 0).1 ≤ tx.gasLimit)
    (hfl : (Transaction.intrinsicGas rules tx 0).2 ≤ tx.gasLimit)
    (hcap : ∀ m, rules.tx.maxGas = some m → tx.gasLimit ≤ m) (hnmax : tx.nonce ≠ UInt64.max) :
    validateTransaction rules tx 0 =
      .ok ((Transaction.intrinsicGas rules tx 0).1, (Transaction.intrinsicGas rules tx 0).2) := by
  unfold validateTransaction
  simp only [hsg]
  generalize Transaction.intrinsicGas rules tx 0 = q at hig hfl ⊢
  obtain ⟨ig, fl⟩ := q
  dsimp only at hig hfl ⊢
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  have hinit : checkInitcodeLimit rules tx.type.to? tx.data.length = .ok () := by
    unfold checkInitcodeLimit checkInitcodeSize
    split
    · rw [hto]; rfl
    · rfl
  split
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hnmax), hinit]; rfl
  · rename_i m hm
    have hgc : checkTransactionGasCap rules.tx tx.gasLimit = .ok () := by
      unfold checkTransactionGasCap checkTransactionGasLimit
      rw [hm]
      dsimp only
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by have := hcap m hm; omega))]
    rw [hinit]
    simp only [bind, Except.bind, hgc]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnmax)]

/-- The block's gas and blob gas allowances, on a fork without state gas. -/
theorem limits_ok {block : BlockContext} {bout : BlockOutput} {tx : Jaune.Transaction}
    (hsg : block.rules.stateGas = none) (hblock : tx.gasLimit ≤ block.gasLimit - bout.blockGasUsed)
    (hblobGas : getTotalBlobGas tx ≤ block.rules.blob.max - bout.blobGasUsed) :
    checkTransactionGasLimits block bout tx = .ok (getTotalBlobGas tx) := by
  unfold checkTransactionGasLimits
  simp only [hsg]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- **The sender's checks**: its nonce is the transaction's, its balance covers `mc` and the value,
and its code is empty or, where the fork admits delegated senders, a delegation designator. -/
theorem sender_ok {rules : ForkRules} {acct : Account} {tx : Jaune.Transaction} {mc : Nat}
    (hnonce : acct.nonce = tx.nonce) (hbal : mc + tx.value ≤ acct.balance.toNat)
    (hcode : acct.code.size = 0 ∨ (rules.delegationEnabled = true ∧ isValidDelegation acct.code)) :
    checkTransactionSenderAccountFor rules acct tx mc = .ok () := by
  unfold checkTransactionSenderAccountFor checkTransactionSenderAccount
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnonce]; exact UInt64.lt_irrefl _)),
    ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnonce]; exact UInt64.lt_irrefl _)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  have hsc : checkTransactionSenderCode acct = .ok () := by
    unfold checkTransactionSenderCode
    rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
    rcases hcode with h | ⟨_, h⟩
    · exact fun hn => hn (.inl (by simp [ByteArray.isEmpty, h]))
    · exact fun hn => hn (.inr h)
  simp only [bind, Except.bind, hsc, checkTransactionSenderCodeFor]
  by_cases hdel : rules.delegationEnabled = true
  · simp only [hdel, ite_true]
  · rcases hcode with h | ⟨h, _⟩
    · simp [hdel, ByteArray.isEmpty, h]
    · exact absurd h hdel

#assert_std_axioms admit_core validate_ok limits_ok sender_ok

/-- **Admission of an access-list call (EIP-2930), from checks on words.** On a fork without state
gas, an EIP-2930 transaction to `t` at the gas price `gasPrice`, whose sender `recoverSender`
gives as `s`, is admitted at the effective price `gasPrice` with the intrinsic gas and floor of
`Transaction.intrinsicGas`, when: its chain id is the block's; its gas limit fits in the block's
remaining gas, covers the intrinsic gas and the floor and the fork's per-transaction cap; its nonce
is the sender's and not `2^64 − 1`; the base fee is at most the gas price; `gasLimit × gasPrice`
is below `2^256` and with the value at most the sender's balance; the sender's code is empty or a
delegation designator the fork admits. -/
theorem admit_eip2930 {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {chainId : UInt64} {gasPrice : Nat} {t : Address}
    {al : AccessList} {s : Address}
    (hsg : block.rules.stateGas = none)
    (htype : tx.type = .eip2930 chainId gasPrice (some t) al)
    (hchain : chainId = block.chainId)
    (hrec : recoverSender block.chainId tx = .ok s)
    (hblock : tx.gasLimit ≤ block.gasLimit - bout.blockGasUsed)
    (hig : (Transaction.intrinsicGas block.rules tx 0).1 ≤ tx.gasLimit)
    (hfl : (Transaction.intrinsicGas block.rules tx 0).2 ≤ tx.gasLimit)
    (hcap : ∀ m, block.rules.tx.maxGas = some m → tx.gasLimit ≤ m)
    (hnmax : tx.nonce ≠ UInt64.max)
    (hbase : block.baseFeePerGas ≤ gasPrice)
    (hover : tx.gasLimit * gasPrice ≤ U256.max.toNat)
    (hnonce : (state.get s).nonce = tx.nonce)
    (hbal : tx.gasLimit * gasPrice + tx.value ≤ (state.get s).balance.toNat)
    (hcode : (state.get s).code.size = 0 ∨
      (block.rules.delegationEnabled = true ∧ isValidDelegation (state.get s).code)) :
    Transaction.admit block state bout tx index =
      .ok ⟨{bout with
              transactionsTrie := bout.transactionsTrie.insert (Rlp.Item.bytes index.toBytes).toBytes tx},
            s, gasPrice, [], 0,
            (Transaction.intrinsicGas block.rules tx 0).1, (Transaction.intrinsicGas block.rules tx 0).2⟩ := by
  have hto : tx.type.to? = some t := by rw [htype]; rfl
  have hbg : getTotalBlobGas tx = 0 := by simp [getTotalBlobGas, htype]
  refine admit_core hsg (validate_ok hsg hto hig hfl hcap hnmax)
    (hbg ▸ limits_ok (bout := {bout with transactionsTrie := _}) hsg hblock (by rw [hbg]; omega))
    ?_ hrec (mg := tx.gasLimit * gasPrice) (mc := tx.gasLimit * gasPrice) ?_ ?_ ?_ ?_ (sender_ok hnonce hbal hcode)
  · unfold checkTransactionChainId; rw [htype]; simp [hchain]
  · unfold checkTransactionGasFee checkTransactionLegacyGasFee
    rw [htype]
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · unfold checkTransactionBlobData; rw [htype]
  · unfold checkTransactionReceiver Transaction.isEip4844; rw [htype]; rfl
  · unfold checkTransactionAuthorizationList; rw [htype]

/-- **Admission of a blob transaction (EIP-4844), from checks on words.** On a fork without state
gas, an EIP-4844 transaction to `t` with blob versioned hashes `bh`, whose sender `recoverSender`
gives as `s`, is admitted at the effective price `min priority (maxFee − baseFee) + baseFee`, with
the hashes `bh`, the blob gas `getTotalBlobGas tx` and the intrinsic gas and floor of
`Transaction.intrinsicGas`, when, beside `admit_eip2930`'s checks at the fee cap: the priority fee
is at most the fee cap; the blob gas fits in the block's remaining blob gas; there is at least one
hash, no more than the fork's per-transaction count, each with the KZG version byte; the blob fee
cap is at least the blob base fee; and the sender's balance covers `gasLimit × maxFee`, the blob
gas at the blob fee cap, and the value. -/
theorem admit_eip4844 {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {chainId : UInt64} {prio maxFee maxBlobFee : Nat} {t : Address}
    {al : AccessList} {bh : List Hash32} {s : Address}
    (hsg : block.rules.stateGas = none)
    (htype : tx.type = .eip4844 chainId prio maxFee t al maxBlobFee bh)
    (hchain : chainId = block.chainId)
    (hrec : recoverSender block.chainId tx = .ok s)
    (hblock : tx.gasLimit ≤ block.gasLimit - bout.blockGasUsed)
    (hblobGas : getTotalBlobGas tx ≤ block.rules.blob.max - bout.blobGasUsed)
    (hig : (Transaction.intrinsicGas block.rules tx 0).1 ≤ tx.gasLimit)
    (hfl : (Transaction.intrinsicGas block.rules tx 0).2 ≤ tx.gasLimit)
    (hcap : ∀ m, block.rules.tx.maxGas = some m → tx.gasLimit ≤ m)
    (hnmax : tx.nonce ≠ UInt64.max)
    (hprio : prio ≤ maxFee) (hbase : block.baseFeePerGas ≤ maxFee)
    (hover : tx.gasLimit * maxFee ≤ U256.max.toNat)
    (hne : bh ≠ []) (hcount : ∀ m, block.rules.tx.maxBlobCount = some m → bh.length ≤ m)
    (hver : ∀ h ∈ bh, h.toBytes.head? = some versionedHashVersionKzg)
    (hbf : getBaseFeePerBlobGas block.rules.blob block.excessBlobGas ≤ maxBlobFee)
    (hnonce : (state.get s).nonce = tx.nonce)
    (hbal : tx.gasLimit * maxFee + getTotalBlobGas tx * maxBlobFee + tx.value ≤ (state.get s).balance.toNat)
    (hcode : (state.get s).code.size = 0 ∨
      (block.rules.delegationEnabled = true ∧ isValidDelegation (state.get s).code)) :
    Transaction.admit block state bout tx index =
      .ok ⟨{bout with
              transactionsTrie := bout.transactionsTrie.insert (Rlp.Item.bytes index.toBytes).toBytes tx},
            s, min prio (maxFee - block.baseFeePerGas) + block.baseFeePerGas, bh, getTotalBlobGas tx,
            (Transaction.intrinsicGas block.rules tx 0).1, (Transaction.intrinsicGas block.rules tx 0).2⟩ := by
  have hto : tx.type.to? = some t := by rw [htype]; rfl
  refine admit_core hsg (validate_ok hsg hto hig hfl hcap hnmax)
    (limits_ok (bout := {bout with transactionsTrie := _}) hsg hblock hblobGas)
    ?_ hrec (mg := tx.gasLimit * maxFee) ?_ ?_ ?_ ?_ (sender_ok hnonce hbal hcode)
  · unfold checkTransactionChainId; rw [htype]; simp [hchain]
  · unfold checkTransactionGasFee checkTransactionDynamicGasFee
    rw [htype]
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · have hbc : checkTransactionBlobCount block.rules.tx bh = .ok () := by
      unfold checkTransactionBlobCount
      split
      · rfl
      · rename_i m hm
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by have := hcount m hm; omega))]
    have hany : List.any bh (fun bvh => decide (bvh.toBytes.head? ≠ some versionedHashVersionKzg)) = false := by
      rw [List.any_eq_false]
      intro h hm
      simp [hver h hm]
    unfold checkTransactionBlobData
    rw [htype]
    have hgt : getTotalBlobGas tx = Gas.perBlob * bh.length := by simp [getTotalBlobGas, htype]
    simp only [bind, Except.bind, List.isEmpty_eq_false_iff.mpr hne, Bool.false_eq_true, ite_false, hbc, hany,
      ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt.mpr hbf)), hgt]
  · unfold checkTransactionReceiver Transaction.isEip4844; rw [htype]; rfl
  · unfold checkTransactionAuthorizationList; rw [htype]

#assert_std_axioms admit_eip2930 admit_eip4844

end Dreggference.Evm.TxAdmit
