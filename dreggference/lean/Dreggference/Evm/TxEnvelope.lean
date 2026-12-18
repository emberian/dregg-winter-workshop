-- SPDX-License-Identifier: AGPL-3.0-or-later
import Jaune
import Dsig.Tactics.StdAxioms

/-!
# A call transaction as prepare, one top-level frame, settle

Jaune's `Transaction.run` admits a signed transaction, prepares it (the sender's nonce goes up
by one, the sender pays `gasLimit × effectiveGasPrice` and the blob fee up front, the access
list, the precompiles, the sender, the recipient and the coinbase are warmed), runs one
top-level frame and settles (the sender gets the unused gas back at the effective price, the
coinbase gets the used gas at the priority fee, self-destructs and the touched-account sweep
run, the receipt is written). This module states that shape for every call transaction whose
target has code to run and is not a precompile.

`run_eq`: on every fork without a state-gas dimension (every fork Jaune models but Amsterdam:
`stateGas_none`), for every block, state, block output, transaction and index that
`Transaction.admit` admits, whose target is an address `t`, which carries no authorization list
(every transaction type but EIP-7702's) and whose target's code is not an EIP-7702 delegation
designator, and `t` is not a precompile: `Transaction.run` is `Frame.run ⟨0, context, entry⟩`
followed by `Transaction.settle`. The frame's `context` and `entry` state are explicit
(`context`, `entryState`): caller the sender, recipient `t`, the value, the call data, `t`'s code,
not static, the transaction's start state as its original state; an empty stack and memory,
`gasLimit − intrinsic gas`, the world after the nonce increment, the fee debit and the value
transfer, the access list's addresses and keys, the precompiles, the sender, `t` and (from
Shanghai) the coinbase warm, no refund, no logs.

`run_finished`, `run_reverted`, `run_halted`, `run_fault`: the outcome of each way the frame
can end, in closed form: the gas settlement (`settleTransactionGas` with the refund cap and the
call data floor), the state after (the refund to the sender and the fee to the coinbase credited
to the frame's world, or to the world before the value transfer when the frame failed), the
receipt (status, cumulative gas, logs) and the block output's counters.

`run_finished_accounts`, `run_writesOnlyStorage`: account by account, for a frame that leaves
the sender's account and the coinbase's balance alone, and for one that writes only its target's
storage (`WritesOnlyStorage`; every lifted tree does: `Sym.Tree.run_finished_writesOnlyStorage`):
the sender's nonce plus one and balance less `gasUsed × effectiveGasPrice`, the blob fee and the
value; the target plus the value; the coinbase plus `gasUsed × (effectiveGasPrice − baseFee)`;
every other account unchanged.

`admit_inv`, `admitted_facts`: what admission establishes, as checks on words (nonce, balance
against the maximum cost, gas limit against the intrinsic gas and the call data floor, fee caps
against the base fee, chain id), with the sender the one `recoverSender` gives.
`admit_eip1559`: the converse for EIP-1559 calls: those word checks and `recoverSender` giving
`s` make `Transaction.admit` succeed with an explicit `Transaction.Admitted`. Signature recovery
is the one check that is not a comparison of words: a circuit for it proves `recoverSender`'s
result from the transaction's signing hash and `(v, r, s)`.
-/

namespace Dreggference.Evm.TxEnvelope
open Jaune
set_option autoImplicit false

/-! ## Fork scope -/

/-- Every fork Jaune models but Amsterdam meters in one gas dimension. -/
theorem stateGas_none (f : Fork) (h : f ≠ .amsterdam) : f.ruleSet.stateGas = none := by
  cases f <;> first | rfl | exact absurd rfl h

/-! ## The prepared transaction -/

section
variable (block : BlockContext) (state : State) (a : Transaction.Admitted) (tx : Jaune.Transaction)

/-- The blob fee the sender pays up front: Cancun's blob gas at the block's blob base fee, for a
blob transaction. -/
def blobFee : Nat :=
  if tx.isEip4844 then calculateDataFee block.rules.blob block.excessBlobGas tx else 0

/-- What the sender pays up front: the gas limit at the effective price, and the blob fee. -/
def upfront : Nat := tx.gasLimit * a.effectiveGasPrice + blobFee block tx

/-- The world after preparation: the sender's nonce incremented and the up-front fee debited. -/
def charged : State :=
  let s := state.incrementNonce a.sender
  s.setBalance a.sender (s.balance a.sender - (upfront block a tx).toU256)

/-- The warm addresses: the access list's (and the coinbase from Shanghai), the precompiles, the
sender and the target. -/
def warmAddresses (t : Address) : AddressSet :=
  let accessListAddresses : AddressSet :=
    if block.rules.transactionRules.warmCoinbase then .ofList (block.coinbase :: tx.accessList.map Prod.fst)
    else .ofList (tx.accessList.map Prod.fst)
  accessListAddresses.insertMany (block.rules.precompiles ++ [a.sender, t])

/-- The warm storage keys: the access list's. -/
def warmKeys : KeySet :=
  .ofList (tx.accessList.map fun (address, keys) => keys.map (address, ·)).flatten

/-- The top-level frame's call context. -/
def context (t : Address) : CallContext :=
  { caller := a.sender, recipient := t, value := tx.value.toU256, calldata := tx.data,
    code := state.getCode t, depthLeft := 1024, isStatic := false, block := block
    tx := { origin := a.sender, gasPrice := a.effectiveGasPrice,
            blobVersionedHashes := a.blobVersionedHashes, originalState := state } }

/-- The top-level message. -/
def message (t : Address) : Message :=
  { context := context block state a tx t, kind := .call, codeAddress := some t, target := some t
    gas := tx.gasLimit - a.intrinsicGas, stateGasGrant := 0, transfersValue := true
    disablePrecompiles := false }

/-- The checkpoint the top-level frame rolls back to: the world after preparation. -/
def checkpoint (t : Address) : Frame.State :=
  (message block state a tx t).initialCheckpoint ⟨charged block state a tx, .empty, .emptyWithCapacity⟩
    (warmAddresses block a tx t) (warmKeys tx) .emptyWithCapacity .emptyWithCapacity

/-- The top-level frame. -/
def frame (t : Address) : Frame := ⟨message block state a tx t, checkpoint block state a tx t⟩

/-- The world the frame starts on: the value moved from the sender to the target. -/
def entryWorld (t : Address) : World :=
  let w : World := ⟨charged block state a tx, .empty, .emptyWithCapacity⟩
  if tx.value.toU256 ≠ 0 then
    ((w.subtractBalance a.sender tx.value.toU256).getD w).addBalance t tx.value.toU256
  else w

/-- The frame state at the frame's first instruction. -/
def entryState (t : Address) : Frame.State :=
  { machine := { stack := [], memory := .empty, gasLeft := tx.gasLimit - a.intrinsicGas
                 stateGas := ⟨0, 0, 0, 0⟩, returnData := [] }
    world := entryWorld block state a tx t
    substate := { logs := [], refund := 0, selfDestructs := .emptyWithCapacity
                  accessedAddresses := warmAddresses block a tx t
                  accessedStorageKeys := warmKeys tx }
    trail := { createdAccounts := .emptyWithCapacity, touchedRIPEMD160 := false } }

/-- What `Transaction.prepare` hands on. -/
def prepared (t : Address) : Transaction.Prepared :=
  ⟨a.blockOutput, a.sender, a.effectiveGasPrice, a.txBlobGasUsed, a.calldataFloorGasCost,
    ⟨message block state a tx t, checkpoint block state a tx t, tx.authorizationList⟩⟩

end

/-! ## Admission -/


theorem checkTransaction_inv {block : BlockContext} {state : State} {bo : BlockOutput}
    {tx : Jaune.Transaction} {s : Address} {p : Nat} {bh : List Hash32} {bg : Nat}
    (h : checkTransaction block state bo tx = .ok (s, p, bh, bg)) :
    ∃ maxGasFee maxCost,
      checkTransactionGasLimits block bo tx = .ok bg ∧
      checkTransactionChainId block tx = .ok () ∧
      recoverSender block.chainId tx = .ok s ∧
      checkTransactionGasFee block tx = .ok (p, maxGasFee) ∧
      checkTransactionBlobData block tx maxGasFee = .ok (maxCost, bh) ∧
      checkTransactionReceiver tx = .ok () ∧
      checkTransactionAuthorizationList tx = .ok () ∧
      checkTransactionSenderAccountFor block.rules (state.get s) tx maxCost = .ok () := by
  unfold checkTransaction at h
  obtain ⟨bg', h1, h⟩ := Except.bind_eq_ok h
  obtain ⟨u1, h2, h⟩ := Except.bind_eq_ok h
  obtain ⟨s', h3, h⟩ := Except.bind_eq_ok h
  obtain ⟨⟨p', m⟩, h4, h⟩ := Except.bind_eq_ok h
  obtain ⟨⟨m', bh'⟩, h5, h⟩ := Except.bind_eq_ok h
  obtain ⟨u2, h6, h⟩ := Except.bind_eq_ok h
  obtain ⟨u3, h7, h⟩ := Except.bind_eq_ok h
  obtain ⟨u4, h8, h⟩ := Except.bind_eq_ok h
  rw [Except.mapError_eq_ok_iff] at h1 h2 h3 h4 h5 h6 h7 h8
  cases h
  exact ⟨m, m', h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem admit_inv {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted}
    (hsg : block.rules.stateGas = none) (h : Transaction.admit block state bout tx index = .ok a) :
    a.blockOutput = {bout with
      transactionsTrie := bout.transactionsTrie.insert (Rlp.Item.bytes index.toBytes).toBytes tx} ∧
    validateTransaction block.rules tx 0 = .ok (a.intrinsicGas, a.calldataFloorGasCost) ∧
    checkTransaction block state a.blockOutput tx =
      .ok (a.sender, a.effectiveGasPrice, a.blobVersionedHashes, a.txBlobGasUsed) := by
  unfold Transaction.admit at h
  obtain ⟨bo, hb, h1⟩ := Except.bind_eq_ok h
  obtain ⟨vs, hv, h2⟩ := Except.bind_eq_ok h1
  obtain ⟨⟨ig, fl⟩, hval, h3⟩ := Except.bind_eq_ok h2
  dsimp only at h3
  obtain ⟨⟨s, p, bh, bg⟩, hc, h4⟩ := Except.bind_eq_ok h3
  have hvs : vs = 0 := by
    simp only [recoverValidationSender, hsg] at hv
    cases hv; rfl
  subst hvs
  obtain rfl := Except.ok.inj hb
  obtain rfl := Except.ok.inj h4
  rw [Except.mapError_eq_ok_iff] at hval
  exact ⟨rfl, hval, hc⟩


theorem legacyGasFee_inv {base gas gp p m : Nat}
    (h : checkTransactionLegacyGasFee base gas gp = .ok (p, m)) :
    base ≤ p ∧ gas * p ≤ m ∧ m ≤ U256.max.toNat := by
  unfold checkTransactionLegacyGasFee at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; omega

theorem dynamicGasFee_inv {base gas prio maxFee p m : Nat}
    (h : checkTransactionDynamicGasFee base gas prio maxFee = .ok (p, m)) :
    base ≤ p ∧ gas * p ≤ m ∧ m ≤ U256.max.toNat := by
  unfold checkTransactionDynamicGasFee at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact ⟨by omega, Nat.mul_le_mul_left _ (by omega), by omega⟩

/-- The fee caps: the effective price is at least the base fee, and the gas limit at the effective
price is at most the maximum gas fee, which is below `2^256`. -/
theorem gasFee_inv {block : BlockContext} {tx : Jaune.Transaction} {p m : Nat}
    (h : checkTransactionGasFee block tx = .ok (p, m)) :
    block.baseFeePerGas ≤ p ∧ tx.gasLimit * p ≤ m ∧ m ≤ U256.max.toNat := by
  unfold checkTransactionGasFee at h
  split at h
  · exact legacyGasFee_inv h
  · exact legacyGasFee_inv h
  · exact dynamicGasFee_inv h
  · exact dynamicGasFee_inv h
  · exact dynamicGasFee_inv h

/-- The blob data check adds at least the blob fee to the maximum cost. -/
theorem blobData_inv {block : BlockContext} {tx : Jaune.Transaction} {m m' : Nat}
    {bh : List Hash32} (h : checkTransactionBlobData block tx m = .ok (m', bh)) :
    m + blobFee block tx ≤ m' := by
  unfold checkTransactionBlobData at h
  unfold blobFee
  split at h
  · rename_i htype
    simp only [Transaction.isEip4844, htype, ite_true]
    dsimp only at h
    split at h
    · obtain ⟨_, he, _⟩ := Except.bind_eq_ok h
      cases he
    · obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hfee
          cases h
          unfold calculateDataFee
          have := Nat.mul_le_mul_left (getTotalBlobGas tx) (Nat.le_of_not_lt hfee)
          omega
  · cases h
    simp only [Transaction.isEip4844]
    split <;> simp_all

/-- What validation establishes on a fork without state gas: the intrinsic gas and the call
data floor are `Transaction.intrinsicGas`'s, the gas limit covers both, and the nonce is not
`2^64 - 1`. -/
theorem validate_inv {rules : ForkRules} {tx : Jaune.Transaction} {ig fl : Nat}
    (hsg : rules.stateGas = none) (h : validateTransaction rules tx 0 = .ok (ig, fl)) :
    Transaction.intrinsicGas rules tx 0 = (ig, fl) ∧ ig ≤ tx.gasLimit ∧ fl ≤ tx.gasLimit ∧
      tx.nonce ≠ UInt64.max := by
  unfold validateTransaction at h
  simp only [hsg] at h
  generalize hq : Transaction.intrinsicGas rules tx 0 = q at h
  obtain ⟨ig', fl'⟩ := q
  dsimp only at h
  by_cases hle : max ig' fl' > tx.gasLimit
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hle)] at h
    obtain ⟨_, he, _⟩ := Except.bind_eq_ok h
    cases he
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hle)] at h
    by_cases hn : tx.nonce = UInt64.max
    · split at h
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hn)] at h
        obtain ⟨_, he, _⟩ := Except.bind_eq_ok h
        cases he
      · obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
        obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
        rw [ite_eq_left_of_eq_true _ _ (eq_true hn)] at h
        obtain ⟨_, he, _⟩ := Except.bind_eq_ok h
        cases he
    · have hres : (ig', fl') = (ig, fl) := by
        split at h
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hn)] at h
          obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
          exact Except.ok.inj h
        · obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
          obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
          rw [ite_eq_right_of_eq_false _ _ (eq_false hn)] at h
          exact Except.ok.inj h
      simp only [Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl⟩ := hres
      exact ⟨rfl, by omega, by omega, hn⟩

/-- The sender's account check: the nonce is the transaction's, the balance covers the maximum
cost and the value, the account has no code but a delegation. -/
theorem senderAccount_inv {rules : ForkRules} {acct : Account} {tx : Jaune.Transaction} {m : Nat}
    (h : checkTransactionSenderAccountFor rules acct tx m = .ok ()) :
    acct.nonce = tx.nonce ∧ m + tx.value ≤ acct.balance.toNat := by
  unfold checkTransactionSenderAccountFor at h
  obtain ⟨_, h, _⟩ := Except.bind_eq_ok h
  unfold checkTransactionSenderAccount at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · refine ⟨?_, by omega⟩
        rename_i h1 h2 _
        simp only [GT.gt, UInt64.lt_iff_toNat_lt] at h1 h2
        exact UInt64.toNat_inj.mp (by omega)


/-- What admission establishes, on a fork without state gas, in the words a circuit compares:
the sender's nonce is the transaction's and not `2^64 - 1`; the sender's balance covers the
up-front fee and the value; the effective price is at least the base fee; the gas limit covers
the intrinsic gas and the call data floor, which are `Transaction.intrinsicGas`'s. -/
theorem admitted_facts {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted}
    (hsg : block.rules.stateGas = none) (hadm : Transaction.admit block state bout tx index = .ok a) :
    (state.get a.sender).nonce = tx.nonce ∧ tx.nonce ≠ UInt64.max ∧
    upfront block a tx + tx.value ≤ (state.get a.sender).balance.toNat ∧
    block.baseFeePerGas ≤ a.effectiveGasPrice ∧
    Transaction.intrinsicGas block.rules tx 0 = (a.intrinsicGas, a.calldataFloorGasCost) ∧
    a.intrinsicGas ≤ tx.gasLimit ∧ a.calldataFloorGasCost ≤ tx.gasLimit := by
  obtain ⟨_, hval, hc⟩ := admit_inv hsg hadm
  obtain ⟨hig, hle, hfl, hn⟩ := validate_inv hsg hval
  obtain ⟨m, m', _, _, _, hfee, hblob, _, _, hacct⟩ := checkTransaction_inv hc
  obtain ⟨hbase, hgm, _⟩ := gasFee_inv hfee
  have hb := blobData_inv hblob
  obtain ⟨hnonce, hbal⟩ := senderAccount_inv hacct
  refine ⟨hnonce, hn, ?_, hbase, hig, hle, hfl⟩
  unfold upfront
  omega

/-! ## Accounts -/

theorem get_writeAccount_erase (w : State) (a b : Address) (f : Account → Account) :
    (w.writeAccount .erase a f).get b = if b = a then (f (w.get a)).clearIfEmpty else w.get b := by
  rw [State.writeAccount_erase_eq_clear]
  split
  · subst b; exact State.get_set_self _ _ _
  · exact State.get_set_ne _ (Ne.symm ‹_›) _

theorem get_incrementNonce (w : State) (a b : Address) :
    (w.incrementNonce a).get b =
      if b = a then ({ w.get a with nonce := (w.get a).nonce + 1 } : Account).clearIfEmpty else w.get b :=
  get_writeAccount_erase _ _ _ _

theorem get_setBalance (w : State) (a b : Address) (v : U256) :
    (w.setBalance a v).get b = if b = a then ((w.get a).withBalance v).clearIfEmpty else w.get b :=
  get_writeAccount_erase _ _ _ _

theorem get_addBalance (w : State) (a b : Address) (v : U256) :
    (w.addBalance a v).get b =
      if b = a then ((w.get a).withBalance ((w.get a).balance + v)).clearIfEmpty else w.get b :=
  get_writeAccount_erase _ _ _ _

theorem balance_incrementNonce (w : State) (a : Address) :
    (w.incrementNonce a).balance a = (w.get a).balance := by
  simp [State.balance, get_incrementNonce]

/-- The up-front fee fits in a word. -/
theorem upfront_lt {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted}
    (hsg : block.rules.stateGas = none) (hadm : Transaction.admit block state bout tx index = .ok a) :
    upfront block a tx < 2 ^ 256 := by
  have := (admitted_facts hsg hadm).2.2.1
  have := U256.toNat_lt (state.get a.sender).balance
  omega

/-- The sender's account after preparation: nonce plus one, balance less the up-front fee, the
same code and storage. -/
theorem charged_get_sender {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted}
    (hsg : block.rules.stateGas = none) (hadm : Transaction.admit block state bout tx index = .ok a) :
    (charged block state a tx).get a.sender =
      { state.get a.sender with nonce := tx.nonce + 1
                                balance := (state.get a.sender).balance - (upfront block a tx).toU256 } := by
  obtain ⟨hnonce, hn, _⟩ := admitted_facts hsg hadm
  have hne : tx.nonce + 1 ≠ 0 := by
    intro h
    apply hn
    have h1 := congrArg UInt64.toNat h
    rw [UInt64.toNat_add] at h1
    have h2 : (1 : UInt64).toNat = 1 := rfl
    have h3 : (0 : UInt64).toNat = 0 := rfl
    have h4 : UInt64.max.toNat = 2 ^ 64 - 1 := rfl
    have h5 := tx.nonce.toNat_lt_size
    have h6 : UInt64.size = 2 ^ 64 := rfl
    apply UInt64.toNat_inj.mp
    rw [h4]
    rw [h2, h3] at h1
    omega
  have hnot : ¬ ({ state.get a.sender with nonce := (state.get a.sender).nonce + 1 } : Account).isEmpty := by
    intro h; exact hne (hnonce ▸ h.2.1)
  simp only [charged, get_setBalance, get_incrementNonce, State.balance, ite_true,
    Account.clearIfEmpty, hnot, ite_false, Account.withBalance]
  rw [hnonce]
  split
  · rename_i h; exact absurd (hnonce ▸ h.2.1) hne
  · rfl

/-- Preparation changes no account but the sender's. -/
theorem charged_get_ne (block : BlockContext) (state : State) (a : Transaction.Admitted)
    (tx : Jaune.Transaction) {b : Address} (hb : b ≠ a.sender) :
    (charged block state a tx).get b = state.get b := by
  simp [charged, get_setBalance, get_incrementNonce, hb]

/-- Preparation changes no account's code. -/
theorem charged_getCode (block : BlockContext) (state : State) (a : Transaction.Admitted)
    (tx : Jaune.Transaction) (b : Address) :
    (charged block state a tx).getCode b = state.getCode b := by
  simp only [State.getCode, charged, get_setBalance, get_incrementNonce]
  split <;> simp [*, Account.withBalance]

/-! ## Preparation -/

theorem allocate_none {rules : ForkRules} (hsg : rules.stateGas = none) (g i : Nat) :
    allocateEvmGas rules g i = ⟨g - i, 0⟩ := by
  simp [allocateEvmGas, hsg]

/-- `Transaction.prepare` succeeds on an admitted call transaction and hands on `prepared`. -/
theorem prepare_eq {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {t : Address}
    (hsg : block.rules.stateGas = none) (hadm : Transaction.admit block state bout tx index = .ok a)
    (hto : tx.type.to? = some t) :
    Transaction.prepare block state a tx = .ok (prepared block state a tx t) := by
  have hlt := upfront_lt hsg hadm
  have hbal := (admitted_facts hsg hadm).2.2.1
  have hsub : (state.incrementNonce a.sender).subtractBalance a.sender
      (upfront block a tx).toU256 = some (charged block state a tx) := by
    unfold State.subtractBalance
    rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
    · rfl
    rw [balance_incrementNonce, U256.lt_iff_toNat_lt_toNat, U256.toNat_toU256_of_lt hlt]
    omega
  have hup : tx.gasLimit * a.effectiveGasPrice +
      (if tx.isEip4844 = true then calculateDataFee block.rules.blob block.excessBlobGas tx else 0) =
      upfront block a tx := rfl
  unfold Transaction.prepare
  simp only [hup]
  simp only [hsub, Option.toExcept, allocate_none hsg, hto, bind, Except.bind, pure, Except.pure]
  simp only [prepared, message, checkpoint, context, charged_getCode]
  rfl


/-- The sender's balance after preparation, as a number: the balance less the up-front fee. -/
theorem charged_balance_sender {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted}
    (hsg : block.rules.stateGas = none) (hadm : Transaction.admit block state bout tx index = .ok a) :
    ((charged block state a tx).get a.sender).balance.toNat =
      (state.get a.sender).balance.toNat - upfront block a tx := by
  rw [charged_get_sender hsg hadm]
  have hlt := upfront_lt hsg hadm
  have hbal := (admitted_facts hsg hadm).2.2.1
  dsimp only
  rw [U256.toNat_sub_eq_of_le, U256.toNat_toU256_of_lt hlt]
  rw [U256.le_iff_toNat_le_toNat, U256.toNat_toU256_of_lt hlt]
  omega

/-- The value fits in a word. -/
theorem value_lt {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted}
    (hsg : block.rules.stateGas = none) (hadm : Transaction.admit block state bout tx index = .ok a) :
    tx.value < 2 ^ 256 := by
  have := (admitted_facts hsg hadm).2.2.1
  have := U256.toNat_lt (state.get a.sender).balance
  omega

/-- The value transfer at the frame's entry succeeds: the world it gives is `entryWorld`. -/
theorem transfer_eq {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} (t : Address)
    (hsg : block.rules.stateGas = none) (hadm : Transaction.admit block state bout tx index = .ok a) :
    (message block state a tx t).transfer (checkpoint block state a tx t).world =
      .ok (entryWorld block state a tx t) := by
  have hb := charged_balance_sender hsg hadm
  have hbal := (admitted_facts hsg hadm).2.2.1
  have hv := value_lt hsg hadm
  unfold Message.transfer entryWorld
  simp only [message, context, checkpoint, Message.initialCheckpoint, true_and]
  split
  · rename_i hne
    have hsub : (charged block state a tx).subtractBalance a.sender tx.value.toU256 =
        some ((charged block state a tx).setBalance a.sender
          ((charged block state a tx).balance a.sender - tx.value.toU256)) := by
      unfold State.subtractBalance
      rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
      rw [State.balance, U256.lt_iff_toNat_lt_toNat, U256.toNat_toU256_of_lt hv, hb]
      omega
    simp only [World.subtractBalance, hsub, bind, Option.bind, Option.getD]
  · rfl

/-- The running frame entry builds is `⟨0, context, entryState⟩`. -/
theorem entered_eq (block : BlockContext) (state : State) (a : Transaction.Admitted)
    (tx : Jaune.Transaction) (t : Address) (hsg : block.rules.stateGas = none) :
    Frame.entered (frame block state a tx t) (checkpoint block state a tx t) (entryWorld block state a tx t) =
      ⟨0, context block state a tx t, entryState block state a tx t⟩ := by
  simp only [Frame.entered, frame, checkpoint, Message.initialCheckpoint, message, context, hsg,
    entryState, Frame.enteredCreatedAccounts]


/-- The hypotheses under which the top-level message is one frame running the target's code:
no state gas, a call to `t`, no authorization list, `t`'s code not a delegation designator, `t`
not a precompile. -/
structure CallShape (block : BlockContext) (state : State) (tx : Jaune.Transaction) (t : Address) :
    Prop where
  stateGas : block.rules.stateGas = none
  to : tx.type.to? = some t
  noAuthorizations : tx.authorizationList = []
  notDelegated : block.rules.delegatedCodeAddress (state.getCode t) = none
  notPrecompile : ¬ block.rules.isPrecompile t

/-- `TopLevel.run` on the prepared input enters the frame `⟨0, context, entryState⟩`, runs it
with `Frame.run` and settles it. -/
theorem topLevel_run {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {t : Address}
    (hc : CallShape block state tx t) (hadm : Transaction.admit block state bout tx index = .ok a) :
    TopLevel.run (prepared block state a tx t).input =
      (Frame.run ⟨0, context block state a tx t, entryState block state a tx t⟩ >>=
          settle (frame block state a tx t)).map
        (fun result => .frame (frame block state a tx t) 0
          ⟨some ⟨0, context block state a tx t, entryState block state a tx t⟩, result⟩) := by
  have hprep : TopLevel.prepare (prepared block state a tx t).input =
      .ok (.frame (message block state a tx t) (checkpoint block state a tx t) 0) := by
    unfold TopLevel.prepare
    simp only [prepared, message, context, hc.stateGas]
    unfold TopLevel.prepareWithoutStateGas TopLevel.applyAuthorizations TopLevel.resolveCodeDelegation
    simp only [hc.noAuthorizations, List.isEmpty_nil, Bool.or_true, ite_true]
    simp only [bind, Except.bind, hc.notDelegated]
  unfold TopLevel.run
  rw [hprep]
  simp only [bind, Except.bind, TopLevel.Prepared.toPreparation, TopLevel.Preparation.run, Frame.runTop]
  have hent : enterWith ⟨message block state a tx t, checkpoint block state a tx t⟩
      (checkpoint block state a tx t) =
      .run ⟨0, context block state a tx t, entryState block state a tx t⟩ := by
    unfold enterWith
    have htr := transfer_eq (block := block) (state := state) (tx := tx) t hc.stateGas hadm
    simp only [Frame.enteredWorld, message] at htr ⊢
    rw [htr]
    simp only [Bool.not_false, Bool.true_and]
    split
    · rename_i h; exact absurd (@of_decide_eq_true _ _ h) hc.notPrecompile
    · rw [← entered_eq block state a tx t hc.stateGas]
      rfl
  rw [hent]
  show Except.map _ (Except.map _ (Frame.run ⟨0, context block state a tx t, entryState block state a tx t⟩ >>=
      settle (frame block state a tx t))) = Except.map _ (Frame.run ⟨0, context block state a tx t,
      entryState block state a tx t⟩ >>= settle (frame block state a tx t))
  cases (Frame.run ⟨0, context block state a tx t, entryState block state a tx t⟩ >>=
      settle (frame block state a tx t)) <;> rfl

/-- **A call transaction is prepare, one frame, settle.** On a fork without state gas, for an
admitted transaction to `t` with no authorization list, `t`'s code not a delegation designator
and `t` not a precompile, `Transaction.run` runs `Frame.run ⟨0, context, entryState⟩`, settles
the frame (`settle`) and the transaction (`Transaction.settle`), and nothing else.

Who discharges the hypotheses: `hadm` is admission, which `admit_inv`/`admitted_facts` unpack
into checks on the transaction's and the sender's words; `CallShape` is the fork
(`stateGas_none`), the transaction's type and target, and a read of `t`'s code and of the
fork's precompile list. -/
theorem run_eq {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {t : Address}
    (hc : CallShape block state tx t) (hadm : Transaction.admit block state bout tx index = .ok a) :
    Transaction.run block state bout tx index =
      match Frame.run ⟨0, context block state a tx t, entryState block state a tx t⟩ >>=
          settle (frame block state a tx t) with
      | .error fault => .error (.vm fault.toEvmError)
      | .ok result => Transaction.settle a (prepared block state a tx t) tx index
          (.frame (frame block state a tx t) 0
            ⟨some ⟨0, context block state a tx t, entryState block state a tx t⟩, result⟩) := by
  unfold Transaction.run
  rw [hadm]
  simp only [bind, Except.bind]
  rw [prepare_eq hc.stateGas hadm hc.to]
  simp only []
  rw [topLevel_run hc hadm]
  simp only [bind, Except.bind]
  cases Frame.run ⟨0, context block state a tx t, entryState block state a tx t⟩ with
  | error e => rfl
  | ok exit =>
    simp only []
    cases settle (frame block state a tx t) exit <;> rfl


/-! ## The frame's outcomes -/

theorem settle_finished (block : BlockContext) (state : State) (a : Transaction.Admitted)
    (tx : Jaune.Transaction) (t : Address) (out : Bytes) (e : Frame.State) :
    settle (frame block state a tx t) (.finished out e) =
      .ok (Frame.Result.ofSuccess out (e.recordTouch block.rules true t)) := rfl

@[simp] theorem recordTouch_substate_refund (rules : ForkRules) (c : Bool) (x : Address) (e : Frame.State) :
    (e.recordTouch rules c x).substate.refund = e.substate.refund := rfl
@[simp] theorem recordTouch_substate_logs (rules : ForkRules) (c : Bool) (x : Address) (e : Frame.State) :
    (e.recordTouch rules c x).substate.logs = e.substate.logs := rfl
@[simp] theorem recordTouch_substate_selfDestructs (rules : ForkRules) (c : Bool) (x : Address) (e : Frame.State) :
    (e.recordTouch rules c x).substate.selfDestructs = e.substate.selfDestructs := rfl
@[simp] theorem recordTouch_world (rules : ForkRules) (c : Bool) (x : Address) (e : Frame.State) :
    (e.recordTouch rules c x).world = e.world := rfl
@[simp] theorem recordTouch_machine (rules : ForkRules) (c : Bool) (x : Address) (e : Frame.State) :
    (e.recordTouch rules c x).machine = e.machine := rfl

theorem toNat?_of_nonneg {z : Int} (h : 0 ≤ z) : z.toNat? = some z.toNat := by
  cases z with
  | ofNat n => rfl
  | negSucc n => exact absurd h (by omega)



@[simp] theorem checkpoint_world_state (block : BlockContext) (state : State) (a : Transaction.Admitted)
    (tx : Jaune.Transaction) (t : Address) :
    (checkpoint block state a tx t).world.state = charged block state a tx := rfl

theorem settle_reverted (block : BlockContext) (state : State) (a : Transaction.Admitted)
    (tx : Jaune.Transaction) (t : Address) (hsg : block.rules.stateGas = none) (out : Bytes)
    (e : Frame.State) : ∃ tr, settle (frame block state a tx t) (.reverted out e) =
      .ok (.revert out e.machine.gasLeft e.machine.stateGas tr) := by
  unfold settle
  simp only [frame, message, context, hsg]
  exact ⟨_, rfl⟩

theorem settle_halted (block : BlockContext) (state : State) (a : Transaction.Admitted)
    (tx : Jaune.Transaction) (t : Address) (reason : ExceptionalHalt) (e : Frame.State) :
    ∃ sg tr, settle (frame block state a tx t) (.halted reason e) = .ok (.halt reason sg tr) := by
  unfold settle
  exact ⟨_, _, rfl⟩

theorem emptyAddressSet_toList : (Std.HashSet.emptyWithCapacity : AddressSet).toList = [] := by
  simp

theorem sweep_nil (rules : ForkRules) (w : State) : sweepTouchedAccounts rules [] w = w := by
  unfold sweepTouchedAccounts; split <;> rfl

theorem settleSelfDestructs_nil (rules : ForkRules) (w : State) : settleSelfDestructs rules [] w = w := by
  unfold settleSelfDestructs; split <;> rfl



/-- On a fork without state gas, a frame that left no gas uses the whole gas limit. -/
theorem settle_gas_halted {rules : ForkRules} (hsg : rules.stateGas = none) {g floor : Nat}
    (hfl : floor ≤ g) :
    settleTransactionGas rules g floor 0 0 0 0 = ⟨g, 0, g, 0⟩ := by
  simp only [settleTransactionGas, hsg, Nat.sub_zero, Nat.min_zero, Nat.max_eq_left hfl, Nat.sub_self]



/-- **A frame that faulted.** A fault of the interpreter (an internal invariant or a precompile's
cryptographic fault) is the transaction's error. -/
theorem run_fault {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {t : Address}
    (hc : CallShape block state tx t) (hadm : Transaction.admit block state bout tx index = .ok a)
    {fault : Fault}
    (hrun : Frame.run ⟨0, context block state a tx t, entryState block state a tx t⟩ = .error fault) :
    Transaction.run block state bout tx index = .error (.vm fault.toEvmError) := by
  rw [run_eq hc hadm, hrun]
  rfl


/-! ## Any top-level frame, and a target that delegates its code (EIP-7702)

`run_eq` and the outcome theorems above are for the frame `⟨0, context, entryState⟩`, which the
top level runs for a target whose code is not a delegation designator. The theorems below take
any frame `f` whose exit `x` the top level settles (`TopRuns`: `Frame.run` of the running state it
enters, or a precompile's run at entry) and whose message calls `t` from a checkpoint world `W`
(`TopFacts`): `run_eq_top`, `run_finished_top`, `run_reverted_top`, `run_halted_top` give the same
closed forms.

A target `t` whose code is a delegation designator naming `d` runs `d`'s code: the top level
resolves the designator (`TopLevel.resolveCodeDelegation`), so the message carries `d`'s code and
`d` as its code address, precompiles are disabled, and `d` is warm (`dcontext`, `dentry`,
`dframe`). `topRuns_del`: on a fork without state gas, for an admitted call to `t` with no
authorization list whose code designates `d`, the top level runs `⟨0, dcontext, dentry⟩`. -/

/-- The top level of the prepared transaction `P` runs one frame: it exits as `x` and is settled
with `f`, with the authorization refund `R` (EIP-7702; none without authorization tuples); `root`
is the running frame it entered, none for a precompile, which Jaune runs at entry (`enterWith`,
`runPrecompile`). `P` is what `Transaction.prepare` gives: `prepared` for a call, `TxCreate`'s for
a creation. -/
def TopRuns (P : Transaction.Prepared) (f : Frame) (x : Except Fault Frame.Exit) (root : Option Frame.Running)
    (R : Nat := 0) : Prop :=
  TopLevel.run P.input = (x >>= settle f).map (fun result => .frame f R ⟨root, result⟩)

/-- What settlement reads of the top-level frame: its checkpoint world is `W` (the world after
preparation, `charged`, or after a set-code transaction's authorizations). -/
structure TopFacts (block : BlockContext) (state : State) (a : Transaction.Admitted) (tx : Jaune.Transaction)
    (t : Address) (f : Frame) (W : State) : Prop where
  kind : f.message.kind = .call
  blk : f.message.context.block = block
  rcp : f.message.context.recipient = t
  wld : f.checkpoint.world.state = W

/-- **A transaction whose top level runs one frame is that frame, settled.** For every preparation
`P` of an admitted transaction (a call's or a creation's) whose top level runs as `TopRuns` says. -/
theorem run_eq_top {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {P : Transaction.Prepared} {f : Frame}
    {x : Except Fault Frame.Exit} {root : Option Frame.Running} {R : Nat}
    (hadm : Transaction.admit block state bout tx index = .ok a)
    (hP : Transaction.prepare block state a tx = .ok P) (htop : TopRuns P f x root R) :
    Transaction.run block state bout tx index =
      match x >>= settle f with
      | .error fault => .error (.vm fault.toEvmError)
      | .ok result => Transaction.settle a P tx index (.frame f R ⟨root, result⟩) := by
  unfold Transaction.run
  rw [hadm]
  simp only [bind, Except.bind]
  rw [hP]
  simp only []
  rw [htop]
  simp only [bind, Except.bind]
  cases x with
  | error e => rfl
  | ok exit =>
    simp only []
    cases settle f exit <;> rfl

theorem run_finished_top {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {t : Address} {f : Frame}
    {x : Except Fault Frame.Exit} {root : Option Frame.Running} {R : Nat} {W : State}
    (hsg : block.rules.stateGas = none) (hadm : Transaction.admit block state bout tx index = .ok a)
    (hto : tx.type.to? = some t) (htop : TopRuns (prepared block state a tx t) f x root R) (hf : TopFacts block state a tx t f W)
    {out : Bytes} {e : Frame.State} (hrun : x = .ok (.finished out e)) (hr : 0 ≤ e.substate.refund) :
    let gas := settleTransactionGas block.rules tx.gasLimit a.calldataFloorGasCost e.machine.gasLeft 0
      (R + e.substate.refund.toNat) 0
    let touched := (e.recordTouch block.rules true t).substate.touchedAccounts
    ∃ r out', Transaction.run block state bout tx index = .ok (r, out') ∧
      r.gasSettlement = gas ∧
      r.state = sweepTouchedAccounts block.rules touched.toList
        (settleSelfDestructs block.rules e.substate.selfDestructs.toList
          ((e.world.state.addBalance a.sender (gas.gasLeft * a.effectiveGasPrice).toU256).addBalance
            block.coinbase (gas.gasUsed * (a.effectiveGasPrice - block.baseFeePerGas)).toU256)) ∧
      r.receipt = makeReceipt tx none (bout.cumulativeGasUsed + gas.gasUsed) e.substate.logs ∧
      out'.cumulativeGasUsed = bout.cumulativeGasUsed + gas.gasUsed ∧
      out'.blockGasUsed = bout.blockGasUsed + gas.gasUsed ∧
      out'.blockLogs = bout.blockLogs ++ e.substate.logs := by
  intro gas touched
  have hbo := (admit_inv hsg hadm).1
  have hs : settle f (.finished out e) = .ok (Frame.Result.ofSuccess out (e.recordTouch block.rules true t)) := by
    simp only [settle, hf.kind, hf.blk, hf.rcp]
  rw [run_eq_top hadm (prepare_eq hsg hadm hto) htop, hrun]
  simp only [bind, Except.bind, hs]
  unfold Transaction.settle
  simp only [TopLevel.Result.refundCounter, Frame.Result.ofSuccess, hf.blk, prepared, message, context,
    hsg, toNat?_of_nonneg hr, Option.toExcept, Functor.map, Except.map, bind, Except.bind,
    Nat.zero_add, recordTouch_substate_refund, Except.mapError, pure, Except.pure,
    TopLevel.Result.settlement, recordTouch_world, recordTouch_machine, recordTouch_substate_logs,
    recordTouch_substate_selfDestructs, Option.map, Option.getD, BlockOutput.withGasSettlement, hbo]
  refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  exact congrArg (bout.blockGasUsed + ·)
    (settleTransactionGas_none_invariants hsg _ _ _ _ _ _).1

theorem run_reverted_top {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {t : Address} {f : Frame}
    {x : Except Fault Frame.Exit} {root : Option Frame.Running} {R : Nat} {W : State}
    (hsg : block.rules.stateGas = none) (hadm : Transaction.admit block state bout tx index = .ok a)
    (hto : tx.type.to? = some t) (htop : TopRuns (prepared block state a tx t) f x root R) (hf : TopFacts block state a tx t f W)
    {out : Bytes} {e : Frame.State} (hrun : x = .ok (.reverted out e)) :
    let gas := settleTransactionGas block.rules tx.gasLimit a.calldataFloorGasCost e.machine.gasLeft 0 R 0
    ∃ r out', Transaction.run block state bout tx index = .ok (r, out') ∧
      r.gasSettlement = gas ∧
      r.state = (W.addBalance a.sender (gas.gasLeft * a.effectiveGasPrice).toU256).addBalance
            block.coinbase (gas.gasUsed * (a.effectiveGasPrice - block.baseFeePerGas)).toU256 ∧
      r.receipt = makeReceipt tx (some .revert) (bout.cumulativeGasUsed + gas.gasUsed) [] ∧
      out'.cumulativeGasUsed = bout.cumulativeGasUsed + gas.gasUsed ∧
      out'.blockGasUsed = bout.blockGasUsed + gas.gasUsed ∧
      out'.blockLogs = bout.blockLogs ++ [] := by
  intro gas
  have hbo := (admit_inv hsg hadm).1
  have hs : ∃ tr, settle f (.reverted out e) = .ok (.revert out e.machine.gasLeft e.machine.stateGas tr) := by
    simp only [settle, hf.blk, hsg]; exact ⟨_, rfl⟩
  obtain ⟨tr, hs⟩ := hs
  rw [run_eq_top hadm (prepare_eq hsg hadm hto) htop, hrun]
  simp only [bind, Except.bind, hs]
  unfold Transaction.settle
  simp only [TopLevel.Result.refundCounter, Frame.Result.gasLeft, hf.blk, prepared, message, context, hsg,
    Frame.Result.error?, Functor.map, Except.map, bind, Except.bind, Nat.add_zero, Except.mapError,
    pure, Except.pure, TopLevel.Result.settlement, Option.map, Option.getD,
    BlockOutput.withGasSettlement, hbo, emptyAddressSet_toList, sweep_nil, settleSelfDestructs_nil, hf.wld]
  refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · exact congrArg (bout.blockGasUsed + ·)
      (settleTransactionGas_none_invariants hsg _ _ _ _ _ _).1

theorem run_halted_top {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {t : Address} {f : Frame}
    {x : Except Fault Frame.Exit} {root : Option Frame.Running} {R : Nat} {W : State}
    (hsg : block.rules.stateGas = none) (hadm : Transaction.admit block state bout tx index = .ok a)
    (hto : tx.type.to? = some t) (htop : TopRuns (prepared block state a tx t) f x root R) (hf : TopFacts block state a tx t f W)
    {reason : ExceptionalHalt} {e : Frame.State} (hrun : x = .ok (.halted reason e)) :
    let gas := settleTransactionGas block.rules tx.gasLimit a.calldataFloorGasCost 0 0 R 0
    ∃ r out', Transaction.run block state bout tx index = .ok (r, out') ∧
      r.gasSettlement = gas ∧
      r.state = (W.addBalance a.sender (gas.gasLeft * a.effectiveGasPrice).toU256).addBalance
            block.coinbase (gas.gasUsed * (a.effectiveGasPrice - block.baseFeePerGas)).toU256 ∧
      r.receipt = makeReceipt tx (some (.halt reason)) (bout.cumulativeGasUsed + gas.gasUsed) [] ∧
      out'.cumulativeGasUsed = bout.cumulativeGasUsed + gas.gasUsed ∧
      out'.blockGasUsed = bout.blockGasUsed + gas.gasUsed ∧
      out'.blockLogs = bout.blockLogs ++ [] := by
  intro gas
  have hbo := (admit_inv hsg hadm).1
  have hs : ∃ sg tr, settle f (.halted reason e) = .ok (.halt reason sg tr) := by
    simp only [settle]; exact ⟨_, _, rfl⟩
  obtain ⟨sg, tr, hs⟩ := hs
  rw [run_eq_top hadm (prepare_eq hsg hadm hto) htop, hrun]
  simp only [bind, Except.bind, hs]
  unfold Transaction.settle
  simp only [TopLevel.Result.refundCounter, Frame.Result.gasLeft, hf.blk, prepared, message, context, hsg,
    Frame.Result.error?, Functor.map, Except.map, bind, Except.bind, Nat.add_zero, Except.mapError,
    pure, Except.pure, TopLevel.Result.settlement, Option.map, Option.getD,
    BlockOutput.withGasSettlement, hbo, emptyAddressSet_toList, sweep_nil, settleSelfDestructs_nil, hf.wld]
  refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · exact congrArg (bout.blockGasUsed + ·)
      (settleTransactionGas_none_invariants hsg _ _ _ _ _ _).1

section Delegated
variable (block : BlockContext) (state : State) (a : Transaction.Admitted) (tx : Jaune.Transaction)

/-- The top-level call context when `t`'s code designates `d`: `d`'s code. -/
def dcontext (t d : Address) : CallContext := { context block state a tx t with code := state.getCode d }

/-- The frame state at the delegate's first instruction: `entryState` with `d` warm. -/
def dentry (t d : Address) : Frame.State :=
  { entryState block state a tx t with
    substate := { (entryState block state a tx t).substate with
      accessedAddresses := (warmAddresses block a tx t).insert d } }

/-- The top-level frame after the designator is resolved. -/
def dframe (t d : Address) : Frame :=
  ⟨{ message block state a tx t with
      context := { (message block state a tx t).context with
        code := (charged block state a tx).getCode d }
      codeAddress := some d, disablePrecompiles := true },
    (checkpoint block state a tx t).addAccessedAddress d⟩

end Delegated

theorem topFacts_frame (block : BlockContext) (state : State) (a : Transaction.Admitted) (tx : Jaune.Transaction)
    (t : Address) : TopFacts block state a tx t (frame block state a tx t) (charged block state a tx) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem topFacts_dframe (block : BlockContext) (state : State) (a : Transaction.Admitted) (tx : Jaune.Transaction)
    (t d : Address) : TopFacts block state a tx t (dframe block state a tx t d) (charged block state a tx) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem topRuns_frame {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {t : Address}
    (hc : CallShape block state tx t) (hadm : Transaction.admit block state bout tx index = .ok a) :
    TopRuns (prepared block state a tx t) (frame block state a tx t) (Frame.run ⟨0, context block state a tx t, entryState block state a tx t⟩)
      (some ⟨0, context block state a tx t, entryState block state a tx t⟩) :=
  topLevel_run hc hadm

/-- **A call to a target whose code designates `d` runs `d`'s code.** On a fork without state
gas, for an admitted call to `t` with no authorization list whose code is a delegation designator
naming `d`: the top level runs `⟨0, dcontext, dentry⟩` and settles it with `dframe`.

Who discharges the hypotheses: as in `run_eq`; `hdel` is a read of `t`'s code. -/
theorem topRuns_del {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {t d : Address}
    (hsg : block.rules.stateGas = none) (hto : tx.type.to? = some t) (hauth : tx.authorizationList = [])
    (hdel : block.rules.delegatedCodeAddress (state.getCode t) = some d)
    (hadm : Transaction.admit block state bout tx index = .ok a) :
    TopRuns (prepared block state a tx t) (dframe block state a tx t d)
      (Frame.run ⟨0, dcontext block state a tx t d, dentry block state a tx t d⟩)
      (some ⟨0, dcontext block state a tx t d, dentry block state a tx t d⟩) := by
  have hprep : TopLevel.prepare (prepared block state a tx t).input =
      .ok (.frame (dframe block state a tx t d).message (dframe block state a tx t d).checkpoint 0) := by
    unfold TopLevel.prepare
    simp only [prepared, message, context, hsg]
    unfold TopLevel.prepareWithoutStateGas TopLevel.applyAuthorizations TopLevel.resolveCodeDelegation
    simp only [hauth, List.isEmpty_nil, Bool.or_true, ite_true]
    simp only [bind, Except.bind, hdel]
    rfl
  unfold TopRuns TopLevel.run
  rw [hprep]
  simp only [bind, Except.bind, TopLevel.Prepared.toPreparation, TopLevel.Preparation.run, Frame.runTop]
  have hent : enterWith (dframe block state a tx t d) (dframe block state a tx t d).checkpoint =
      .run ⟨0, dcontext block state a tx t d, dentry block state a tx t d⟩ := by
    unfold enterWith
    have htr : (dframe block state a tx t d).message.transfer (dframe block state a tx t d).enteredWorld =
        .ok (entryWorld block state a tx t) := transfer_eq (block := block) (state := state) (tx := tx) t hsg hadm
    dsimp only
    rw [htr]
    have hcd : (dframe block state a tx t d).message.codeAddress = some d := rfl
    have hdp : (dframe block state a tx t d).message.disablePrecompiles = true := rfl
    simp only [hcd, hdp, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
    simp only [Frame.entered, dframe, dcontext, dentry, context, entryState, checkpoint, Message.initialCheckpoint,
      message, hsg, Frame.enteredCreatedAccounts, charged_getCode, Frame.State.addAccessedAddress,
      Frame.State.withSubstate, Substate.addAccessedAddress]
  have hf : (⟨(dframe block state a tx t d).message, (dframe block state a tx t d).checkpoint⟩ : Frame) =
      dframe block state a tx t d := rfl
  rw [hf, hent]
  show Except.map _ (Except.map _ (Frame.run ⟨0, dcontext block state a tx t d, dentry block state a tx t d⟩ >>=
      settle (dframe block state a tx t d))) = Except.map _ (Frame.run ⟨0, dcontext block state a tx t d,
      dentry block state a tx t d⟩ >>= settle (dframe block state a tx t d))
  cases (Frame.run ⟨0, dcontext block state a tx t d, dentry block state a tx t d⟩ >>=
      settle (dframe block state a tx t d)) <;> rfl

#assert_std_axioms run_eq_top run_finished_top run_reverted_top run_halted_top topRuns_del

/-- **A frame that finished.** If the frame returns `out` and ends in `e` with a nonnegative
refund counter, the transaction succeeds: its gas settlement is `settleTransactionGas` on the
frame's gas left and refund counter (the refund capped at a fifth of the gas used, before London
a half, and the gas used at least the call data floor); its state is the frame's world with the
unused gas refunded to the sender at the effective price and the used gas paid to the coinbase at
the priority fee, then the frame's self-destructs and the touched-account sweep; its receipt has
status 1, the block's cumulative gas and the frame's logs.

Who discharges the hypotheses: `hc` and `hadm` as in `run_eq`; `hrun` is a theorem about the
frame (such as `Weth9.transfer_of_gas`, or `run_empty` for a target without code); `hr` comes with
it (`transfer_of_gas` keeps the counter the frame found, `0` here). -/
theorem run_finished {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {t : Address}
    (hc : CallShape block state tx t) (hadm : Transaction.admit block state bout tx index = .ok a)
    {out : Bytes} {e : Frame.State}
    (hrun : Frame.run ⟨0, context block state a tx t, entryState block state a tx t⟩ = .ok (.finished out e))
    (hr : 0 ≤ e.substate.refund) :
    let gas := settleTransactionGas block.rules tx.gasLimit a.calldataFloorGasCost e.machine.gasLeft 0
      e.substate.refund.toNat 0
    let touched := (e.recordTouch block.rules true t).substate.touchedAccounts
    ∃ r out', Transaction.run block state bout tx index = .ok (r, out') ∧
      r.gasSettlement = gas ∧
      r.state = sweepTouchedAccounts block.rules touched.toList
        (settleSelfDestructs block.rules e.substate.selfDestructs.toList
          ((e.world.state.addBalance a.sender (gas.gasLeft * a.effectiveGasPrice).toU256).addBalance
            block.coinbase (gas.gasUsed * (a.effectiveGasPrice - block.baseFeePerGas)).toU256)) ∧
      r.receipt = makeReceipt tx none (bout.cumulativeGasUsed + gas.gasUsed) e.substate.logs ∧
      out'.cumulativeGasUsed = bout.cumulativeGasUsed + gas.gasUsed ∧
      out'.blockGasUsed = bout.blockGasUsed + gas.gasUsed ∧
      out'.blockLogs = bout.blockLogs ++ e.substate.logs :=
  by simpa only [Nat.zero_add] using
    run_finished_top (R := 0) hc.stateGas hadm hc.to (topLevel_run hc hadm) (topFacts_frame ..) hrun hr

/-- **A frame that reverted.** The transaction succeeds as a transaction with status 0: its gas
settlement is `settleTransactionGas` on the frame's gas left with no refund; its state is the
world after preparation (the nonce incremented, the up-front fee debited, no value moved, none of
the frame's writes) with the unused gas refunded to the sender and the used gas paid to the
coinbase; its receipt has no logs.

Who discharges the hypotheses: as in `run_finished`. -/
theorem run_reverted {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {t : Address}
    (hc : CallShape block state tx t) (hadm : Transaction.admit block state bout tx index = .ok a)
    {out : Bytes} {e : Frame.State}
    (hrun : Frame.run ⟨0, context block state a tx t, entryState block state a tx t⟩ = .ok (.reverted out e)) :
    let gas := settleTransactionGas block.rules tx.gasLimit a.calldataFloorGasCost e.machine.gasLeft 0 0 0
    ∃ r out', Transaction.run block state bout tx index = .ok (r, out') ∧
      r.gasSettlement = gas ∧
      r.state = ((charged block state a tx).addBalance a.sender (gas.gasLeft * a.effectiveGasPrice).toU256).addBalance
            block.coinbase (gas.gasUsed * (a.effectiveGasPrice - block.baseFeePerGas)).toU256 ∧
      r.receipt = makeReceipt tx (some .revert) (bout.cumulativeGasUsed + gas.gasUsed) [] ∧
      out'.cumulativeGasUsed = bout.cumulativeGasUsed + gas.gasUsed ∧
      out'.blockGasUsed = bout.blockGasUsed + gas.gasUsed ∧
      out'.blockLogs = bout.blockLogs ++ [] :=
  run_reverted_top hc.stateGas hadm hc.to (topLevel_run hc hadm) (topFacts_frame ..) hrun

/-- **A frame that halted exceptionally.** The transaction succeeds as a transaction with status
0 and uses its whole gas limit: its state is the world after preparation with the whole gas limit
paid to the coinbase at the priority fee (and a zero refund to the sender); its receipt has no
logs.

Who discharges the hypotheses: as in `run_finished`. -/
theorem run_halted {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {t : Address}
    (hc : CallShape block state tx t) (hadm : Transaction.admit block state bout tx index = .ok a)
    {reason : ExceptionalHalt} {e : Frame.State}
    (hrun : Frame.run ⟨0, context block state a tx t, entryState block state a tx t⟩ = .ok (.halted reason e)) :
    ∃ r out', Transaction.run block state bout tx index = .ok (r, out') ∧
      r.gasSettlement = ⟨tx.gasLimit, 0, tx.gasLimit, 0⟩ ∧
      r.state = ((charged block state a tx).addBalance a.sender (0 * a.effectiveGasPrice).toU256).addBalance
            block.coinbase (tx.gasLimit * (a.effectiveGasPrice - block.baseFeePerGas)).toU256 ∧
      r.receipt = makeReceipt tx (some (.halt reason)) (bout.cumulativeGasUsed + tx.gasLimit) [] ∧
      out'.cumulativeGasUsed = bout.cumulativeGasUsed + tx.gasLimit ∧
      out'.blockGasUsed = bout.blockGasUsed + tx.gasLimit ∧
      out'.blockLogs = bout.blockLogs ++ [] :=
  by
    have h := run_halted_top (R := 0) hc.stateGas hadm hc.to (topLevel_run hc hadm) (topFacts_frame ..) hrun
    simp only [settle_gas_halted hc.stateGas (admitted_facts hc.stateGas hadm).2.2.2.2.2.2] at h
    exact h

/-! ## The frame's entry, as a frame theorem asks for it -/

section Entry
variable {block : BlockContext} {state : State} {bout : BlockOutput} {tx : Jaune.Transaction}
  {index : Nat} {a : Transaction.Admitted} {t : Address}

/-- The entry world: the value moved from the sender to `t`, when it is not zero. -/
theorem entryWorld_state (hsg : block.rules.stateGas = none)
    (hadm : Transaction.admit block state bout tx index = .ok a) :
    (entryWorld block state a tx t).state =
      if tx.value.toU256 ≠ 0 then
        ((charged block state a tx).setBalance a.sender
          ((charged block state a tx).balance a.sender - tx.value.toU256)).addBalance t tx.value.toU256
      else charged block state a tx := by
  have hb := charged_balance_sender hsg hadm
  have hbal := (admitted_facts hsg hadm).2.2.1
  have hv := value_lt hsg hadm
  unfold entryWorld
  split
  · have hsub : (charged block state a tx).subtractBalance a.sender tx.value.toU256 =
        some ((charged block state a tx).setBalance a.sender
          ((charged block state a tx).balance a.sender - tx.value.toU256)) := by
      unfold State.subtractBalance
      rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
      rw [State.balance, U256.lt_iff_toNat_lt_toNat, U256.toNat_toU256_of_lt hv, hb]
      omega
    simp only [World.subtractBalance, hsub, bind, Option.bind, Option.getD, World.addBalance,
      World.clearStorageWritesIfEmpty]
  · rfl

theorem value_toU256_eq_zero (hsg : block.rules.stateGas = none)
    (hadm : Transaction.admit block state bout tx index = .ok a) (h : ¬ tx.value.toU256 ≠ 0) :
    tx.value = 0 := by
  have hv := value_lt hsg hadm
  have := congrArg U256.toNat (not_not.mp h)
  rwa [U256.toNat_toU256_of_lt hv] at this

/-- At the frame's entry the sender's nonce is one more than the transaction's, and its balance
is the balance before less the up-front fee and the value. -/
theorem entry_sender (hsg : block.rules.stateGas = none)
    (hadm : Transaction.admit block state bout tx index = .ok a) (hts : t ≠ a.sender) :
    ((entryState block state a tx t).world.state.get a.sender).nonce = tx.nonce + 1 ∧
    ((entryState block state a tx t).world.state.get a.sender).balance.toNat =
      (state.get a.sender).balance.toNat - upfront block a tx - tx.value := by
  have hb := charged_balance_sender hsg hadm
  have hbal := (admitted_facts hsg hadm).2.2.1
  have hv := value_lt hsg hadm
  have hcs := charged_get_sender hsg hadm
  show ((entryWorld block state a tx t).state.get a.sender).nonce = _ ∧
    ((entryWorld block state a tx t).state.get a.sender).balance.toNat = _
  rw [entryWorld_state hsg hadm]
  split
  · simp only [get_addBalance, Ne.symm hts, ite_false, get_setBalance, ite_true,
      Account.clearIfEmpty_nonce, Account.clearIfEmpty_balance, Account.withBalance]
    refine ⟨by rw [hcs], ?_⟩
    rw [U256.toNat_sub_eq_of_le, State.balance, hb, U256.toNat_toU256_of_lt hv]
    rw [U256.le_iff_toNat_le_toNat, State.balance, hb, U256.toNat_toU256_of_lt hv]
    omega
  · rename_i h0
    have := value_toU256_eq_zero hsg hadm h0
    rw [hcs, ← hb, hcs, this]
    exact ⟨rfl, rfl⟩

/-- At the frame's entry an account that is neither the sender nor `t` is as it was. -/
theorem entry_other (hsg : block.rules.stateGas = none)
    (hadm : Transaction.admit block state bout tx index = .ok a) {b : Address}
    (hbs : b ≠ a.sender) (hbt : b ≠ t) :
    (entryState block state a tx t).world.state.get b = state.get b := by
  show (entryWorld block state a tx t).state.get b = _
  rw [entryWorld_state hsg hadm]
  split
  · simp only [get_addBalance, hbt, ite_false, get_setBalance, hbs, charged_get_ne _ _ _ _ hbs]
  · exact charged_get_ne _ _ _ _ hbs

/-- At the frame's entry `t` (not the sender) is `t`'s account with the value added to its
balance, or, when that is an empty account, an account with the same balance, nonce and code. -/
theorem entry_target (hsg : block.rules.stateGas = none)
    (hadm : Transaction.admit block state bout tx index = .ok a) (hts : t ≠ a.sender) :
    (entryState block state a tx t).world.state.get t =
        ({ state.get t with balance := (state.get t).balance + tx.value.toU256 } : Account).clearIfEmpty ∨
      (tx.value.toU256 = 0 ∧ (entryState block state a tx t).world.state.get t = state.get t) := by
  show (entryWorld block state a tx t).state.get t = _ ∨ (_ ∧ (entryWorld block state a tx t).state.get t = _)
  rw [entryWorld_state hsg hadm]
  split
  · left
    simp only [get_addBalance, ite_true, get_setBalance, hts, ite_false, charged_get_ne _ _ _ _ hts,
      Account.withBalance]
  · rename_i h0
    exact .inr ⟨not_not.mp h0, charged_get_ne _ _ _ _ hts⟩

/-- `t`'s balance, nonce and code at the frame's entry. -/
theorem entry_target_fields (hsg : block.rules.stateGas = none)
    (hadm : Transaction.admit block state bout tx index = .ok a) (hts : t ≠ a.sender) :
    ((entryState block state a tx t).world.state.get t).balance = (state.get t).balance + tx.value.toU256 ∧
    ((entryState block state a tx t).world.state.get t).nonce = (state.get t).nonce ∧
    ((entryState block state a tx t).world.state.get t).code = (state.get t).code := by
  rcases entry_target (t := t) hsg hadm hts with h | ⟨h0, h⟩ <;> rw [h]
  · simp
  · rw [h0, U256.add_zero]; exact ⟨rfl, rfl, rfl⟩

/-- A target with code keeps its storage at the frame's entry. -/
theorem entry_target_storage (hsg : block.rules.stateGas = none)
    (hadm : Transaction.admit block state bout tx index = .ok a) (hts : t ≠ a.sender)
    (hcode : (state.get t).code.size ≠ 0) :
    ((entryState block state a tx t).world.state.get t).storage = (state.get t).storage := by
  rcases entry_target (t := t) hsg hadm hts with h | ⟨_, h⟩ <;> rw [h]
  rw [Account.clearIfEmpty_storage, ite_eq_right_of_eq_false _ _ (eq_false (fun he => hcode he.1))]

/-- The frame's original storage for `t` is `t`'s storage in the transaction's start state: no
account is created before the frame runs. -/
theorem entry_originalStorage (k : U256) :
    (entryState block state a tx t).originalStorageValue (context block state a tx t).tx.originalState t k =
      (state.get t).storage.get k := by
  simp [Frame.State.originalStorageValue, Frame.State.createdAccounts, entryState, context]

/-- The storage keys warm at the frame's entry are the access list's. -/
theorem entry_warmKeys (x : Address × U256) :
    x ∈ (entryState block state a tx t).substate.accessedStorageKeys ↔ x ∈ warmKeys tx := Iff.rfl

end Entry


/-! ## Settlement, account by account -/

theorem get_erase (w : State) (a b : Address) :
    State.get (w.erase a) b = if a = b then .nil else w.get b := by
  rw [State.get_eq_getD, State.getElem?_erase, State.get_eq_getD]
  split <;> rfl

/-- The touched-account sweep keeps every account's balance, nonce and code: it erases only
accounts that are empty. -/
theorem sweep_fields (rules : ForkRules) (l : List Address) (w : State) (b : Address) :
    ((sweepTouchedAccounts rules l w).get b).balance = (w.get b).balance ∧
    ((sweepTouchedAccounts rules l w).get b).nonce = (w.get b).nonce ∧
    ((sweepTouchedAccounts rules l w).get b).code = (w.get b).code := by
  unfold sweepTouchedAccounts
  split
  · induction l generalizing w with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons x l ih =>
      simp only [List.foldl_cons]
      obtain ⟨h1, h2, h3⟩ := ih (if accountExistsAndIsEmpty w x then destroyAccount w x else w)
      rw [h1, h2, h3]
      split
      · rename_i hx
        simp only [destroyAccount, get_erase]
        split
        · subst x
          obtain ⟨hc, hn, hb⟩ := hx.2
          exact ⟨hb.symm, hn.symm, (ByteArray.size_eq_zero_iff.mp hc).symm⟩
        · exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- Self-destruct settlement leaves an account it does not name as it was. -/
theorem settleSelfDestructs_get (rules : ForkRules) (l : List Address) (w : State) {b : Address}
    (hb : b ∉ l) : (settleSelfDestructs rules l w).get b = w.get b := by
  unfold settleSelfDestructs
  split
  · induction l generalizing w with
    | nil => rfl
    | cons x l ih =>
      simp only [List.mem_cons, not_or] at hb
      simp only [List.foldl_cons]
      rw [ih _ hb.2, destroyAccount, get_erase, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hb.1))]
  · induction l generalizing w with
    | nil => rfl
    | cons x l ih =>
      simp only [List.mem_cons, not_or] at hb
      simp only [List.foldl_cons]
      rw [ih _ hb.2, clearAccountPreservingBalance, State.get_set_ne _ (Ne.symm hb.1)]

/-- On a fork without state gas the settled gas: the gas used before refunds, less the refund
capped at `1/refundQuotient` of it, and at least the call data floor; the gas left is the rest
of the limit. -/
theorem settle_gas_none {rules : ForkRules} (hsg : rules.stateGas = none) (g fl left ref : Nat) :
    settleTransactionGas rules g fl left 0 ref 0 =
      let used := g - left
      let gasUsed := max (used - min (used / rules.settlement.refundQuotient) ref) fl
      ⟨gasUsed, g - gasUsed, gasUsed, 0⟩ := by
  simp [settleTransactionGas, hsg]

theorem settle_gasUsed_le {rules : ForkRules} (hsg : rules.stateGas = none) {g fl : Nat} (left ref : Nat)
    (hfl : fl ≤ g) : (settleTransactionGas rules g fl left 0 ref 0).gasUsed ≤ g := by
  rw [settle_gas_none hsg]
  exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _), hfl⟩

theorem settle_gasLeft {rules : ForkRules} (hsg : rules.stateGas = none) (g fl left ref : Nat) :
    (settleTransactionGas rules g fl left 0 ref 0).gasLeft =
      g - (settleTransactionGas rules g fl left 0 ref 0).gasUsed := by
  rw [settle_gas_none hsg]

/-- **A finished frame, account by account.** As `run_finished`, and when the frame leaves the
sender's account as it entered and the coinbase's balance as it entered, and self-destructs
neither: the sender's nonce is one more than the transaction's, its balance is the balance before
less the gas used at the effective price, the blob fee and the value; the coinbase's balance is
the one the frame entered with plus the gas used at the priority fee (`entry_other`: the one before,
when the coinbase is not `t`).

Who discharges the hypotheses: `hts`, `hsc` are reads of three addresses; `hfs`, `hfc`, `hds`,
`hdc` are facts of the frame theorem (a frame that writes only storage, such as a token transfer,
has them). -/
theorem run_finished_accounts {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {t : Address}
    (hc : CallShape block state tx t) (hadm : Transaction.admit block state bout tx index = .ok a)
    {out : Bytes} {e : Frame.State}
    (hrun : Frame.run ⟨0, context block state a tx t, entryState block state a tx t⟩ = .ok (.finished out e))
    (hr : 0 ≤ e.substate.refund) (hts : t ≠ a.sender) (hsc : a.sender ≠ block.coinbase)
    (hfs : e.world.state.get a.sender = (entryState block state a tx t).world.state.get a.sender)
    (hfc : (e.world.state.get block.coinbase).balance =
      ((entryState block state a tx t).world.state.get block.coinbase).balance)
    (hds : a.sender ∉ e.substate.selfDestructs.toList)
    (hdc : block.coinbase ∉ e.substate.selfDestructs.toList) :
    let gas := settleTransactionGas block.rules tx.gasLimit a.calldataFloorGasCost e.machine.gasLeft 0
      e.substate.refund.toNat 0
    ∃ r out', Transaction.run block state bout tx index = .ok (r, out') ∧
      r.gasSettlement = gas ∧
      (r.state.get a.sender).nonce = tx.nonce + 1 ∧
      (r.state.get a.sender).balance.toNat =
        (state.get a.sender).balance.toNat - gas.gasUsed * a.effectiveGasPrice - blobFee block tx - tx.value ∧
      (r.state.get block.coinbase).balance =
        ((entryState block state a tx t).world.state.get block.coinbase).balance +
          (gas.gasUsed * (a.effectiveGasPrice - block.baseFeePerGas)).toU256 ∧
      r.receipt = makeReceipt tx none (bout.cumulativeGasUsed + gas.gasUsed) e.substate.logs := by
  intro gas
  obtain ⟨r, out', hrun', hgas, hstate, hrec, _⟩ := run_finished hc hadm hrun hr
  refine ⟨r, out', hrun', hgas, ?_, ?_, ?_, hrec⟩ <;> rw [hstate]
  · rw [(sweep_fields _ _ _ _).2.1, settleSelfDestructs_get _ _ _ hds, get_addBalance,
      ite_eq_right_of_eq_false _ _ (eq_false hsc), get_addBalance, ite_eq_left_of_eq_true _ _ (eq_self _), Account.clearIfEmpty_nonce]
    simp only [Account.withBalance]
    rw [hfs]
    exact (entry_sender hc.stateGas hadm hts).1
  · rw [(sweep_fields _ _ _ _).1, settleSelfDestructs_get _ _ _ hds, get_addBalance,
      ite_eq_right_of_eq_false _ _ (eq_false hsc), get_addBalance, ite_eq_left_of_eq_true _ _ (eq_self _), Account.clearIfEmpty_balance]
    simp only [Account.withBalance]
    rw [hfs]
    have hent := (entry_sender hc.stateGas hadm hts).2
    obtain ⟨_, _, hbal, _, _, _, hfl⟩ := admitted_facts hc.stateGas hadm
    have hle := settle_gasUsed_le hc.stateGas e.machine.gasLeft e.substate.refund.toNat hfl
    have hleft := settle_gasLeft hc.stateGas tx.gasLimit a.calldataFloorGasCost e.machine.gasLeft
      e.substate.refund.toNat
    have hlt := U256.toNat_lt (state.get a.sender).balance
    unfold upfront at hent hbal
    simp only [gas]
    generalize settleTransactionGas block.rules tx.gasLimit a.calldataFloorGasCost e.machine.gasLeft 0
      e.substate.refund.toNat 0 = G at hle hleft ⊢
    rw [hleft]
    have hsub : (tx.gasLimit - G.gasUsed) * a.effectiveGasPrice =
        tx.gasLimit * a.effectiveGasPrice - G.gasUsed * a.effectiveGasPrice := Nat.sub_mul _ _ _
    have hmono : G.gasUsed * a.effectiveGasPrice ≤ tx.gasLimit * a.effectiveGasPrice :=
      Nat.mul_le_mul_right _ hle
    rw [hsub, U256.toNat_add, U256.toNat_toU256_of_lt (by omega), hent, Nat.lowBits_eq_of_lt (by omega)]
    omega
  · rw [(sweep_fields _ _ _ _).1, settleSelfDestructs_get _ _ _ hdc, get_addBalance,
      ite_eq_left_of_eq_true _ _ (eq_self _), Account.clearIfEmpty_balance]
    simp only [Account.withBalance]
    rw [get_addBalance, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hsc)), hfc]



/-! ## Accounts through settlement -/

theorem sweep_get_of_not_mem (rules : ForkRules) (l : List Address) (w : State) {b : Address}
    (hb : b ∉ l) : (sweepTouchedAccounts rules l w).get b = w.get b := by
  unfold sweepTouchedAccounts
  split
  · induction l generalizing w with
    | nil => rfl
    | cons x l ih =>
      simp only [List.mem_cons, not_or] at hb
      simp only [List.foldl_cons]
      rw [ih _ hb.2]
      split
      · rw [destroyAccount, get_erase, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hb.1))]
      · rfl
  · rfl

theorem sweep_get_of_not_empty (rules : ForkRules) (l : List Address) (w : State) {b : Address}
    (hb : ¬ (w.get b).isEmpty) : (sweepTouchedAccounts rules l w).get b = w.get b := by
  unfold sweepTouchedAccounts
  split
  · induction l generalizing w with
    | nil => rfl
    | cons x l ih =>
      simp only [List.foldl_cons]
      have hstep : (if accountExistsAndIsEmpty w x then destroyAccount w x else w).get b = w.get b := by
        split
        · rename_i hx
          have hxb : x ≠ b := fun h => hb (h ▸ hx.2)
          rw [destroyAccount, get_erase, ite_eq_right_of_eq_false _ _ (eq_false hxb)]
        · rfl
      rw [ih _ (hstep ▸ hb), hstep]
  · rfl

theorem isEmpty_iff_fields {x y : Account} (hb : x.balance = y.balance) (hn : x.nonce = y.nonce)
    (hc : x.code = y.code) : x.isEmpty ↔ y.isEmpty := by
  simp only [Account.isEmpty, hb, hn, hc]

theorem clearIfEmpty_of_not_isEmpty {x : Account} (h : ¬ x.isEmpty) : x.clearIfEmpty = x := by
  simp [Account.clearIfEmpty, h]

/-! ## The sender's account at entry -/

theorem nonce_succ_ne_zero {n : UInt64} (h : n ≠ UInt64.max) : n + 1 ≠ 0 := by
  intro h0
  apply h
  have h1 := congrArg UInt64.toNat h0
  rw [UInt64.toNat_add] at h1
  have h2 : (1 : UInt64).toNat = 1 := rfl
  have h3 : (0 : UInt64).toNat = 0 := rfl
  have h4 : UInt64.max.toNat = 2 ^ 64 - 1 := rfl
  have h5 := n.toNat_lt_size
  have h6 : UInt64.size = 2 ^ 64 := rfl
  apply UInt64.toNat_inj.mp
  rw [h4]
  rw [h2, h3] at h1
  omega

/-- At the frame's entry the sender keeps its code and storage. -/
theorem entry_sender_code_storage {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {t : Address}
    (hsg : block.rules.stateGas = none) (hadm : Transaction.admit block state bout tx index = .ok a)
    (hts : t ≠ a.sender) :
    ((entryState block state a tx t).world.state.get a.sender).code = (state.get a.sender).code ∧
    ((entryState block state a tx t).world.state.get a.sender).storage = (state.get a.sender).storage := by
  have hcs := charged_get_sender hsg hadm
  have hne := nonce_succ_ne_zero (admitted_facts hsg hadm).2.1
  show ((entryWorld block state a tx t).state.get a.sender).code = _ ∧
    ((entryWorld block state a tx t).state.get a.sender).storage = _
  rw [entryWorld_state hsg hadm]
  split
  · simp only [get_addBalance, Ne.symm hts, ite_false, get_setBalance, ite_true]
    rw [clearIfEmpty_of_not_isEmpty]
    · simp [Account.withBalance, hcs]
    · intro he; exact hne (by simpa [Account.withBalance, hcs] using he.2.1)
  · rw [hcs]; exact ⟨rfl, rfl⟩


/-- What a frame that writes only its target's storage leaves: every other account, the target's
balance, nonce and code, the self-destructs and the touched accounts as it found them. -/
structure WritesOnlyStorage (t : Address) (s e : Frame.State) : Prop where
  others : ∀ b, b ≠ t → e.world.state.get b = s.world.state.get b
  balance : (e.world.state.get t).balance = (s.world.state.get t).balance
  nonce : (e.world.state.get t).nonce = (s.world.state.get t).nonce
  code : (e.world.state.get t).code = (s.world.state.get t).code
  selfDestructs : e.substate.selfDestructs = s.substate.selfDestructs
  touched : e.substate.touchedAccounts = s.substate.touchedAccounts

/-- **A finished frame that wrote only its target's storage, account by account.** On top of
`run_finished`: the sender's nonce is the transaction's plus one, its balance the balance before
less the gas used at the effective price, the blob fee and the value, its code and storage as
before; `t` has the value added to its balance, its nonce and code as before and the storage the
frame left; the coinbase has the gas used at the priority fee added to its balance, its nonce and
code as before; every other account is as before; an account left nonempty keeps its storage
(for `t`, the frame's).

Who discharges the hypotheses: `hc`, `hadm` as in `run_eq`; `hrun`, `hr`, `hw` are the frame
theorem's (`TxPlain.run_empty` for a target without code; for a token's `transfer`, the lifted
path's writes); `hts`, `hsc`, `htc` compare three addresses. -/
theorem run_writesOnlyStorage {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {t : Address}
    (hc : CallShape block state tx t) (hadm : Transaction.admit block state bout tx index = .ok a)
    {out : Bytes} {e : Frame.State}
    (hrun : Frame.run ⟨0, context block state a tx t, entryState block state a tx t⟩ = .ok (.finished out e))
    (hr : 0 ≤ e.substate.refund) (hw : WritesOnlyStorage t (entryState block state a tx t) e)
    (hts : t ≠ a.sender) (hsc : a.sender ≠ block.coinbase) (htc : t ≠ block.coinbase) :
    let gas := settleTransactionGas block.rules tx.gasLimit a.calldataFloorGasCost e.machine.gasLeft 0
      e.substate.refund.toNat 0
    ∃ r out', Transaction.run block state bout tx index = .ok (r, out') ∧
      r.gasSettlement = gas ∧
      (r.state.get a.sender).nonce = tx.nonce + 1 ∧
      (r.state.get a.sender).balance.toNat =
        (state.get a.sender).balance.toNat - gas.gasUsed * a.effectiveGasPrice - blobFee block tx - tx.value ∧
      (r.state.get a.sender).code = (state.get a.sender).code ∧
      (r.state.get a.sender).storage = (state.get a.sender).storage ∧
      (r.state.get t).balance = (state.get t).balance + tx.value.toU256 ∧
      (r.state.get t).nonce = (state.get t).nonce ∧
      (r.state.get t).code = (state.get t).code ∧
      (r.state.get block.coinbase).balance =
        (state.get block.coinbase).balance + (gas.gasUsed * (a.effectiveGasPrice - block.baseFeePerGas)).toU256 ∧
      (r.state.get block.coinbase).nonce = (state.get block.coinbase).nonce ∧
      (r.state.get block.coinbase).code = (state.get block.coinbase).code ∧
      (∀ b, b ≠ a.sender → b ≠ t → b ≠ block.coinbase → r.state.get b = state.get b) ∧
      (∀ b, b ≠ t → ¬ (r.state.get b).isEmpty → (r.state.get b).storage = (state.get b).storage) ∧
      (¬ (r.state.get t).isEmpty → (r.state.get t).storage = (e.world.state.get t).storage) ∧
      r.receipt = makeReceipt tx none (bout.cumulativeGasUsed + gas.gasUsed) e.substate.logs ∧
      out'.cumulativeGasUsed = bout.cumulativeGasUsed + gas.gasUsed ∧
      out'.blockGasUsed = bout.blockGasUsed + gas.gasUsed ∧
      out'.blockLogs = bout.blockLogs ++ e.substate.logs := by
  intro gas
  have hsg := hc.stateGas
  have hsd : e.substate.selfDestructs.toList = [] := by
    rw [hw.selfDestructs]; exact emptyAddressSet_toList
  have hes : e.world.state.get a.sender = (entryState block state a tx t).world.state.get a.sender :=
    hw.others _ (Ne.symm hts)
  have hec : e.world.state.get block.coinbase = state.get block.coinbase := by
    rw [hw.others _ (Ne.symm htc), entry_other hsg hadm (Ne.symm hsc) (Ne.symm htc)]
  obtain ⟨r, out', hrun', hgs, hnonce, hbal, hcb, _⟩ :=
    run_finished_accounts hc hadm hrun hr hts hsc hes (by rw [hec, entry_other hsg hadm (Ne.symm hsc) (Ne.symm htc)])
      (by simp [hsd]) (by simp [hsd])
  obtain ⟨r2, out2, hrun2, _, hstate, hrec, hcum, hblk, hlogs⟩ := run_finished hc hadm hrun hr
  rw [hrun'] at hrun2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun2)
  rw [entry_other hsg hadm (Ne.symm hsc) (Ne.symm htc)] at hcb
  generalize hR : gas.gasLeft * a.effectiveGasPrice = R at hstate
  generalize hW : (e.world.state.addBalance a.sender R.toU256).addBalance
      block.coinbase (gas.gasUsed * (a.effectiveGasPrice - block.baseFeePerGas)).toU256 = W at hstate
  rw [hsd, settleSelfDestructs_nil] at hstate
  have htouched : ∀ b, b ∈ (e.recordTouch block.rules true t).substate.touchedAccounts.toList → b = t := by
    intro b hb
    simp only [Frame.State.recordTouch, Frame.State.withSubstate, Std.HashSet.mem_toList, hw.touched] at hb
    split at hb
    · simp only [Std.HashSet.mem_insert] at hb
      rcases hb with hb | hb
      · exact (beq_iff_eq.mp hb).symm
      · simp [entryState] at hb
    · simp [entryState] at hb
  have hWo : ∀ b, b ≠ a.sender → b ≠ block.coinbase → W.get b = e.world.state.get b := by
    intro b hbs hbc
    rw [← hW, get_addBalance, ite_eq_right_of_eq_false _ _ (eq_false hbc), get_addBalance,
      ite_eq_right_of_eq_false _ _ (eq_false hbs)]
  have hWc : W.get block.coinbase =
      ((state.get block.coinbase).withBalance ((state.get block.coinbase).balance +
        (gas.gasUsed * (a.effectiveGasPrice - block.baseFeePerGas)).toU256)).clearIfEmpty := by
    rw [← hW, get_addBalance, ite_eq_left_of_eq_true _ _ (eq_self _), get_addBalance,
      ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hsc)), hec]
  have hWs : W.get a.sender =
      (((entryState block state a tx t).world.state.get a.sender).withBalance
        (((entryState block state a tx t).world.state.get a.sender).balance + R.toU256)).clearIfEmpty := by
    rw [← hW, get_addBalance, ite_eq_right_of_eq_false _ _ (eq_false hsc), get_addBalance,
      ite_eq_left_of_eq_true _ _ (eq_self _), hes]
  have hfin : ∀ b, (r.state.get b).balance = (W.get b).balance ∧ (r.state.get b).nonce = (W.get b).nonce ∧
      (r.state.get b).code = (W.get b).code := fun b => by rw [hstate]; exact sweep_fields _ _ _ _
  obtain ⟨hsc0, hss0⟩ := entry_sender_code_storage hsg hadm hts
  have hne := nonce_succ_ne_zero (admitted_facts hsg hadm).2.1
  have hsn := (entry_sender hsg hadm hts).1
  have hXs : ¬ (((entryState block state a tx t).world.state.get a.sender).withBalance
      (((entryState block state a tx t).world.state.get a.sender).balance + R.toU256)).isEmpty := by
    intro he
    exact hne (hsn ▸ he.2.1)
  have hsnon : ¬ (W.get a.sender).isEmpty := by
    rw [hWs, clearIfEmpty_of_not_isEmpty hXs]; exact hXs
  have hsget : r.state.get a.sender = W.get a.sender := by
    rw [hstate]; exact sweep_get_of_not_empty _ _ _ hsnon
  obtain ⟨htb, htn, htc'⟩ := entry_target_fields (t := t) hsg hadm hts
  have hWt : W.get t = e.world.state.get t := hWo t hts htc
  refine ⟨r, out', hrun', hgs, hnonce, hbal, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrec,
    hcum, hblk, hlogs⟩
  · rw [hsget, hWs, clearIfEmpty_of_not_isEmpty hXs]; exact hsc0
  · rw [hsget, hWs, clearIfEmpty_of_not_isEmpty hXs]; exact hss0
  · rw [(hfin t).1, hWt, hw.balance]; exact htb
  · rw [(hfin t).2.1, hWt, hw.nonce]; exact htn
  · rw [(hfin t).2.2, hWt, hw.code]; exact htc'
  · rw [(hfin _).1, hWc, Account.clearIfEmpty_balance]; rfl
  · rw [(hfin _).2.1, hWc, Account.clearIfEmpty_nonce]; rfl
  · rw [(hfin _).2.2, hWc, Account.clearIfEmpty_code]; rfl
  · intro b hbs hbt hbc
    rw [hstate, sweep_get_of_not_mem _ _ _ (fun hm => hbt (htouched b hm)), hWo b hbs hbc,
      hw.others b hbt, entry_other hsg hadm hbs hbt]
  · intro b hbt hb
    have hWb : ¬ (W.get b).isEmpty := fun h =>
      hb ((isEmpty_iff_fields (hfin b).1 (hfin b).2.1 (hfin b).2.2).mpr h)
    rw [hstate, sweep_get_of_not_empty _ _ _ hWb]
    by_cases hbs : b = a.sender
    · rw [hbs, hWs, clearIfEmpty_of_not_isEmpty hXs]; exact hss0
    by_cases hbc : b = block.coinbase
    · rw [hbc] at hWb ⊢
      rw [hWc] at hWb ⊢
      rw [Account.clearIfEmpty_storage, ite_eq_right_of_eq_false _ _ (eq_false ?_)]
      · rfl
      intro hX
      exact hWb (by rw [Account.clearIfEmpty, ite_eq_left_of_eq_true _ _ (eq_true hX)]; exact ⟨rfl, rfl, rfl⟩)
    rw [hWo b hbs hbc, hw.others b hbt, entry_other hsg hadm hbs hbt]
  · intro hb
    have hWb : ¬ (W.get t).isEmpty := fun h =>
      hb ((isEmpty_iff_fields (hfin t).1 (hfin t).2.1 (hfin t).2.2).mpr h)
    rw [hstate, sweep_get_of_not_empty _ _ _ hWb, hWt]

/-! ## Admission from checks on words -/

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

/-- **Admission of an EIP-1559 call, from checks on words.** On a fork without state gas, an
EIP-1559 transaction to `t` whose sender `recoverSender` gives as `s` is admitted, with the
effective price `min priority (maxFee − baseFee) + baseFee` and the intrinsic gas and floor of
`Transaction.intrinsicGas`, when: its chain id is the block's; its gas limit fits in the block's
remaining gas, covers the intrinsic gas and the floor, and the fork's per-transaction cap (Osaka);
its nonce is the sender's and not `2^64 − 1`; the priority fee is at most the fee cap, the base fee
at most the fee cap, `gasLimit × maxFee` below `2^256`; the sender's balance covers
`gasLimit × maxFee` and the value; the sender's code is empty or, where the fork admits it, a
delegation designator (EIP-7702).

Who discharges the hypotheses: `hrec` is the signature circuit (secp256k1 recovery of the
signing hash, `Dsig.Sidecar.Secp256k1`); the rest are comparisons of the transaction's words with
the block's and the sender's account's. With `admitted_facts` this is admission in both
directions for these transactions. -/
theorem admit_eip1559 {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {chainId : UInt64} {prio maxFee : Nat} {t : Address}
    {al : AccessList} {s : Address}
    (hsg : block.rules.stateGas = none)
    (htype : tx.type = .eip1559 chainId prio maxFee (some t) al)
    (hchain : chainId = block.chainId)
    (hrec : recoverSender block.chainId tx = .ok s)
    (hblock : tx.gasLimit ≤ block.gasLimit - bout.blockGasUsed)
    (hig : (Transaction.intrinsicGas block.rules tx 0).1 ≤ tx.gasLimit)
    (hfl : (Transaction.intrinsicGas block.rules tx 0).2 ≤ tx.gasLimit)
    (hcap : ∀ m, block.rules.tx.maxGas = some m → tx.gasLimit ≤ m)
    (hnmax : tx.nonce ≠ UInt64.max)
    (hprio : prio ≤ maxFee) (hbase : block.baseFeePerGas ≤ maxFee)
    (hover : tx.gasLimit * maxFee ≤ U256.max.toNat)
    (hnonce : (state.get s).nonce = tx.nonce)
    (hbal : tx.gasLimit * maxFee + tx.value ≤ (state.get s).balance.toNat)
    (hcode : (state.get s).code.size = 0 ∨
      (block.rules.delegationEnabled = true ∧ isValidDelegation (state.get s).code)) :
    Transaction.admit block state bout tx index =
      .ok ⟨{bout with
              transactionsTrie := bout.transactionsTrie.insert (Rlp.Item.bytes index.toBytes).toBytes tx},
            s, min prio (maxFee - block.baseFeePerGas) + block.baseFeePerGas, [], 0,
            (Transaction.intrinsicGas block.rules tx 0).1, (Transaction.intrinsicGas block.rules tx 0).2⟩ := by
  have hto : tx.type.to? = some t := by rw [htype]; rfl
  have hbg : getTotalBlobGas tx = 0 := by simp [getTotalBlobGas, htype]
  refine admit_core hsg (validate_ok hsg hto hig hfl hcap hnmax)
    (hbg ▸ limits_ok (bout := {bout with transactionsTrie := _}) hsg hblock (by rw [hbg]; omega))
    ?_ hrec (mg := tx.gasLimit * maxFee) (mc := tx.gasLimit * maxFee) ?_ ?_ ?_ ?_ (sender_ok hnonce hbal hcode)
  · unfold checkTransactionChainId; rw [htype]; simp [hchain]
  · unfold checkTransactionGasFee checkTransactionDynamicGasFee
    rw [htype]
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · unfold checkTransactionBlobData; rw [htype]
  · unfold checkTransactionReceiver Transaction.isEip4844; rw [htype]; rfl
  · unfold checkTransactionAuthorizationList; rw [htype]

#assert_std_axioms admit_eip1559 run_writesOnlyStorage sweep_get_of_not_mem sweep_get_of_not_empty
  entry_sender_code_storage stateGas_none admit_inv admitted_facts prepare_eq topLevel_run run_eq run_finished
  run_reverted run_halted run_fault entry_sender entry_other entry_target entry_target_fields
  entry_target_storage entry_originalStorage sweep_fields settleSelfDestructs_get run_finished_accounts

/-! ## The hypotheses are satisfiable

A transaction signed with anvil's first development key (public, chain 31337) as anvil's node
of `dreggference/fixtures/evm/weth9-transfer-anvil.json` sent it: EIP-1559, nonce 0, gas limit
34,494, a `transfer` of 1.5 ether of the token to anvil's second account, a 2 gwei fee cap and a
1 gwei priority fee. The sender holds 10 ether; the target holds one `STOP` byte. -/

/-- Bytes of a hexadecimal string. -/
def hexBytes (s : String) : Bytes := (Hex.toBytes s).getD []

def sampleSender : Address := 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
def sampleToken : Address := 0xc02aaa39b223fe8d0a0e5c4f27ead9083c756cc2
def sampleCoinbase : Address := 0x1111111111111111111111111111111111111111

def sampleBlock : BlockContext :=
  { fork := .prague, chainId := 31337, gasLimit := 30000000, blockHashes := [], coinbase := sampleCoinbase
    number := 2, baseFeePerGas := 875000000, timestamp := 0, prevRandao := 0, excessBlobGas := 0
    parentBeaconBlockRoot := 0 }

def sampleTx : Jaune.Transaction :=
  { nonce := 0, gasLimit := 34494, value := 0
    data := hexBytes "a9059cbb00000000000000000000000070997970c51812dc3a010c7d01b50e0d17dc79c800000000000000000000000000000000000000000000000014d1120d7b160000"
    v := 1
    r := hexBytes "3ce64b28174dbd33cf45c3658a64b5848c9e476cd826c741f21033297d3c23d0"
    s := hexBytes "31e64c1bebc2d20373d8d4daaa9837ee9515eaab41a5a93d3eb5423282455e72"
    type := .eip1559 31337 1000000000 2000000000 (some sampleToken) [] }

def sampleState : State :=
  ((∅ : State).set sampleSender ⟨0, (10 ^ 19 : Nat).toU256, .empty, .empty⟩).set sampleToken
    ⟨1, 0, .empty, ⟨#[0x00]⟩⟩

#guard match Transaction.admit sampleBlock sampleState BlockOutput.init sampleTx 0 with
  | .ok a => a.sender == sampleSender
  | .error _ => false

-- The run on the sample, read against `run_finished_accounts`: the target's `STOP` uses no gas,
-- so the gas used is the larger of the intrinsic gas (21,632) and Prague's call data floor
-- (22,580); the sender pays it at the effective price (1.875 gwei), the coinbase gets it at the
-- priority fee (1 gwei), the receipt has status 1.
#guard match Transaction.admit sampleBlock sampleState BlockOutput.init sampleTx 0,
    Transaction.run sampleBlock sampleState BlockOutput.init sampleTx 0 with
  | .ok a, .ok (r, out) =>
    a.intrinsicGas == 21632 && a.calldataFloorGasCost == 22580 &&
    r.gasSettlement.gasUsed == 22580 && a.effectiveGasPrice == 1875000000 &&
    (r.state.get sampleSender).balance.toNat == 10 ^ 19 - 22580 * 1875000000 &&
    (r.state.get sampleSender).nonce == 1 &&
    (r.state.get sampleCoinbase).balance.toNat == 22580 * 1000000000 &&
    r.receipt.2.status && out.cumulativeGasUsed == 22580
  | _, _ => false

-- The hypotheses of `admit_eip1559` on the sample, as words.
#guard (recoverSender sampleBlock.chainId sampleTx == .ok sampleSender) &&
  sampleTx.gasLimit ≤ sampleBlock.gasLimit - BlockOutput.init.blockGasUsed &&
  (Transaction.intrinsicGas sampleBlock.rules sampleTx 0).1 ≤ sampleTx.gasLimit &&
  (Transaction.intrinsicGas sampleBlock.rules sampleTx 0).2 ≤ sampleTx.gasLimit &&
  sampleBlock.rules.tx.maxGas == none && sampleTx.nonce != UInt64.max &&
  1000000000 ≤ 2000000000 && sampleBlock.baseFeePerGas ≤ 2000000000 &&
  sampleTx.gasLimit * 2000000000 ≤ U256.max.toNat &&
  (sampleState.get sampleSender).nonce == sampleTx.nonce &&
  sampleTx.gasLimit * 2000000000 + sampleTx.value ≤ (sampleState.get sampleSender).balance.toNat &&
  (sampleState.get sampleSender).code.size == 0

example : CallShape sampleBlock sampleState sampleTx sampleToken := by
  have htoken : sampleState.get sampleToken = ⟨1, 0, .empty, ⟨#[0x00]⟩⟩ := State.get_set_self _ _ _
  refine ⟨rfl, rfl, rfl, ?_, by decide⟩
  simp only [State.getCode, htoken, ForkRules.delegatedCodeAddress, getDelegatedCodeAddress,
    isValidDelegation]
  decide

end Dreggference.Evm.TxEnvelope
