-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TxTreeStmt

/-!
# A contract creation transaction, as a block statement

A creation transaction (`tx.type.to? = none`) is prepared as a call is (the sender's nonce
incremented, the up-front fee debited), with the new address `newAddr`, Keccak-256 of the sender
and the transaction's nonce, as the recipient, no call data and the transaction's data as the
code (`cprepared`; `prepare_create`). The top level then refuses the creation when the new
address already has code or a nonce (`run_create_collide`: the charged world kept, the whole gas
limit used); otherwise it enters the init frame on the world set up for it
(`World.createSetUp`: the new address's storage cleared and its nonce incremented, then the
value moved: `cworld`) and runs the init code (`crunning`; `topRuns_create`). A finished init
frame deposits its output as the new address's code: 200 gas per byte, the size limit and, from
London, no leading `0xEF`; a deposit that fails is a halt (`settle_create_deposit`,
`settle_create_nodeposit`). `run_create_success`, `run_create_reverted`, `run_create_halted`
give `Transaction.run` for each settled result.
-/

namespace Dreggference.Evm.TxCreate

variable {X : Jaune.Address → Prop}
open Jaune
open Dreggference.Evm.BlockLog Dreggference.Evm.TxEnvelope Dreggference.Evm.Sym Dreggference.Evm.StateTrie
open Dreggference.Evm.TxTreeStmt
open Dreggference.Evm.TxAuth (xferWorld transfer_bal acctW_of_view)
set_option autoImplicit false

section
variable (block : BlockContext) (st : State) (a : Transaction.Admitted) (tx : Jaune.Transaction)

/-- The address a creation transaction creates: Keccak-256 of the sender and the nonce. -/
def newAddr : Address := computeContractAddress a.sender tx.nonce

/-- The creation's top-level message: no call data, the transaction's data as the code. -/
def cmessage : Message :=
  { message block st a tx (newAddr a tx) with
    context := { context block st a tx (newAddr a tx) with calldata := [], code := ⟨⟨tx.data⟩⟩ }
    kind := .create, codeAddress := none, target := none }

/-- The checkpoint the init frame rolls back to: the world after preparation. -/
def ccheckpoint : Frame.State :=
  (cmessage block st a tx).initialCheckpoint ⟨charged block st a tx, .empty, .emptyWithCapacity⟩
    (warmAddresses block a tx (newAddr a tx)) (warmKeys tx) .emptyWithCapacity .emptyWithCapacity

/-- What `Transaction.prepare` gives a creation. -/
def cprepared : Transaction.Prepared :=
  ⟨a.blockOutput, a.sender, a.effectiveGasPrice, a.txBlobGasUsed, a.calldataFloorGasCost,
    ⟨cmessage block st a tx, ccheckpoint block st a tx, tx.authorizationList⟩⟩

/-- The init frame. -/
def cframe : Frame := ⟨cmessage block st a tx, ccheckpoint block st a tx⟩

/-- The world the init code starts on: the new address set up, then the value moved to it. -/
def cworld : World :=
  xferWorld a tx (newAddr a tx) ((ccheckpoint block st a tx).world.createSetUp (newAddr a tx))

/-- The running init frame. -/
def crunning : Frame.Running :=
  Frame.entered (cframe block st a tx) (ccheckpoint block st a tx) (cworld block st a tx)

end

/-! ## Preparation and the top level -/

theorem charged_nonce_sender {block : BlockContext} {st : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted}
    (hsg : block.rules.stateGas = none) (hadm : Transaction.admit block st bout tx index = .ok a) :
    (charged block st a tx).getNonce a.sender - 1 = tx.nonce := by
  show ((charged block st a tx).get a.sender).nonce - 1 = tx.nonce
  rw [charged_get_sender hsg hadm]
  simp

/-- `Transaction.prepare` of an admitted creation gives `cprepared`. -/
theorem prepare_create {block : BlockContext} {st : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted}
    (hsg : block.rules.stateGas = none) (hadm : Transaction.admit block st bout tx index = .ok a)
    (hto : tx.type.to? = none) :
    Transaction.prepare block st a tx = .ok (cprepared block st a tx) := by
  have hlt := upfront_lt hsg hadm
  have hbal := (admitted_facts hsg hadm).2.2.1
  have hsub : (st.incrementNonce a.sender).subtractBalance a.sender
      (upfront block a tx).toU256 = some (charged block st a tx) := by
    unfold State.subtractBalance
    rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
    · rfl
    rw [balance_incrementNonce, U256.lt_iff_toNat_lt_toNat, U256.toNat_toU256_of_lt hlt]
    omega
  have hup : tx.gasLimit * a.effectiveGasPrice +
      (if tx.isEip4844 = true then calculateDataFee block.rules.blob block.excessBlobGas tx else 0) =
      upfront block a tx := rfl
  have hn := charged_nonce_sender hsg hadm
  unfold Transaction.prepare
  simp only [hup]
  simp only [hsub, Option.toExcept, allocate_none hsg, hto, bind, Except.bind, pure, Except.pure, hn]
  rfl

/-- A collision: the top level refuses the creation. -/
theorem topRun_collide {block : BlockContext} {st : State} {a : Transaction.Admitted} {tx : Jaune.Transaction}
    (hsg : block.rules.stateGas = none)
    (hcol : accountHasCodeOrNonce (charged block st a tx) (newAddr a tx) = true) :
    TopLevel.run (cprepared block st a tx).input = .ok (.refused (.collision (.addressCollision .none))) := by
  unfold TopLevel.run TopLevel.prepare
  simp only [cprepared, cmessage, message, context, hsg]
  unfold TopLevel.prepareWithoutStateGas
  simp only [ccheckpoint, Message.initialCheckpoint, hcol]
  rfl

/-- Under no collision the sender is not the new address: the sender has a nonce. -/
theorem sender_ne {block : BlockContext} {st : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted}
    (hsg : block.rules.stateGas = none) (hadm : Transaction.admit block st bout tx index = .ok a)
    (hcol : accountHasCodeOrNonce (charged block st a tx) (newAddr a tx) = false) :
    newAddr a tx ≠ a.sender := by
  intro h
  rw [h] at hcol
  have hn := (admitted_facts hsg hadm).2.1
  have : (charged block st a tx).getNonce a.sender = tx.nonce + 1 := by
    show ((charged block st a tx).get a.sender).nonce = _
    rw [charged_get_sender hsg hadm]
  unfold accountHasCodeOrNonce at hcol
  rw [this] at hcol
  have h0 : tx.nonce + 1 ≠ 0 := StateInv.UInt64.add_one_ne_zero hn
  have hpos : (0 : UInt64) < tx.nonce + 1 := by
    rw [UInt64.lt_iff_toNat_lt]
    have : (tx.nonce + 1).toNat ≠ 0 := fun h' => h0 (UInt64.toNat_inj.mp (by rw [h']; rfl))
    show 0 < (tx.nonce + 1).toNat
    omega
  simp [hpos] at hcol

theorem get_createSetUp_ne (w : World) {x b : Address} (h : b ≠ x) :
    (w.createSetUp x).state.get b = w.state.get b := by
  simp only [World.createSetUp, World.clearStorageWritesIfEmpty]
  rw [get_incrementNonce, if_neg h]
  exact StateInv.get_congr (StateInv.getElem?_writeAccount_ne _ _ h _)

/-- **Without a collision the top level runs the init frame**: entered on the world set up for
the new address with the value moved (`crunning`), settled with `cframe`. -/
theorem topRuns_create {block : BlockContext} {st : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted}
    (hsg : block.rules.stateGas = none) (hadm : Transaction.admit block st bout tx index = .ok a)
    (hcol : accountHasCodeOrNonce (charged block st a tx) (newAddr a tx) = false) :
    TopRuns (cprepared block st a tx) (cframe block st a tx) (Frame.run (crunning block st a tx))
      (some (crunning block st a tx)) := by
  have hprep : TopLevel.prepare (cprepared block st a tx).input =
      .ok (.frame (cframe block st a tx).message (cframe block st a tx).checkpoint 0) := by
    unfold TopLevel.prepare
    simp only [cprepared, cmessage, message, context, hsg]
    unfold TopLevel.prepareWithoutStateGas
    simp only [ccheckpoint, Message.initialCheckpoint, hcol]
    rfl
  have hne := sender_ne hsg hadm hcol
  have hbal : ((ccheckpoint block st a tx).world.createSetUp (newAddr a tx)).state.balance a.sender =
      (charged block st a tx).balance a.sender := by
    simp only [State.balance]
    rw [get_createSetUp_ne _ (Ne.symm hne)]; rfl
  have htr : (cframe block st a tx).message.transfer (cframe block st a tx).enteredWorld =
      .ok (cworld block st a tx) :=
    transfer_bal (block := block) (st := st) (tx := tx) (newAddr a tx) hsg hadm _ hbal
  unfold TopRuns TopLevel.run
  rw [hprep]
  simp only [bind, Except.bind, TopLevel.Prepared.toPreparation, TopLevel.Preparation.run, Frame.runTop]
  have hent : enterWith (cframe block st a tx) (cframe block st a tx).checkpoint = .run (crunning block st a tx) := by
    unfold enterWith
    dsimp only
    rw [htr]
    rfl
  have hf : (⟨(cframe block st a tx).message, (cframe block st a tx).checkpoint⟩ : Frame) = cframe block st a tx := rfl
  rw [hf, hent]
  show Except.map _ (Except.map _ (Frame.run (crunning block st a tx) >>= settle (cframe block st a tx))) =
    Except.map _ (Frame.run (crunning block st a tx) >>= settle (cframe block st a tx))
  cases (Frame.run (crunning block st a tx) >>= settle (cframe block st a tx)) <;> rfl

#assert_std_axioms prepare_create topRun_collide topRuns_create

end Dreggference.Evm.TxCreate
