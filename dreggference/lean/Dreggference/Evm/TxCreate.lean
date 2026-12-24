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
  show Except.map _ (Except.map _ (Frame.run (crunning block st a tx) >>= Jaune.settle (cframe block st a tx))) =
    Except.map _ (Frame.run (crunning block st a tx) >>= Jaune.settle (cframe block st a tx))
  cases (Frame.run (crunning block st a tx) >>= Jaune.settle (cframe block st a tx)) <;> rfl

#assert_std_axioms prepare_create topRun_collide topRuns_create

/-! ## The code deposit -/

/-- **The code deposit succeeds**, without state gas, exactly when the output does not start with
`0xEF` on a fork that rejects it (London on), 200 gas per byte is left, and the output is within
the fork's code size limit. -/
def DepOk (rules : ForkRules) (out : Bytes) (gl : Nat) : Prop :=
  (out.head? = some 0xEF → rules.creation.rejectReservedFirstByte = false) ∧
    out.length * Gas.codeDeposit ≤ gl ∧ out.length ≤ rules.code.maxCodeSize

instance (rules : ForkRules) (out : Bytes) (gl : Nat) : Decidable (DepOk rules out gl) := by
  unfold DepOk; infer_instance

/-- The frame state after a deposit's charge. -/
def charged200 (out : Bytes) (s : Frame.State) : Frame.State :=
  s.withMachine { s.machine with gasLeft := s.machine.gasLeft - out.length * Gas.codeDeposit }

theorem chargeThenSize_ok {rules : ForkRules} {out : Bytes} {s : Frame.State}
    (hg : out.length * Gas.codeDeposit ≤ s.machine.gasLeft) (hs : out.length ≤ rules.code.maxCodeSize) :
    (do
      let s ← s.chargeGas (out.length * Gas.codeDeposit)
      if rules.code.maxCodeSize < out.length then .error (.outOfGas .none, s) else .ok s :
        Except (ExceptionalHalt × Frame.State) Frame.State) = .ok (charged200 out s) := by
  simp only [Frame.State.chargeGas, Frame.State.liftMachine, Machine.chargeGas, safeSub, if_pos hg,
    bind, Except.bind, charged200]
  rw [if_neg (by omega)]

theorem chargeDeposit_ok {rules : ForkRules} (hsg : rules.stateGas = none) {out : Bytes} {s : Frame.State}
    (hd : DepOk rules out s.machine.gasLeft) : chargeDeposit rules out s = .ok (charged200 out s) := by
  obtain ⟨hp, hg, hs⟩ := hd
  unfold chargeDeposit
  simp only [hsg]
  split
  · rename_i tl
    rw [hp rfl]
    exact chargeThenSize_ok hg hs
  · exact chargeThenSize_ok hg hs

theorem chargeDeposit_fail {rules : ForkRules} (hsg : rules.stateGas = none) {out : Bytes} {s : Frame.State}
    (hd : ¬ DepOk rules out s.machine.gasLeft) : ∃ reason s', chargeDeposit rules out s = .error (reason, s') := by
  unfold chargeDeposit
  simp only [hsg]
  have hcts : ¬ (out.length * Gas.codeDeposit ≤ s.machine.gasLeft ∧ out.length ≤ rules.code.maxCodeSize) →
      ∃ reason s', (do
        let s ← s.chargeGas (out.length * Gas.codeDeposit)
        if rules.code.maxCodeSize < out.length then .error (.outOfGas .none, s) else .ok s :
          Except (ExceptionalHalt × Frame.State) Frame.State) = .error (reason, s') := by
    intro h
    by_cases hg : out.length * Gas.codeDeposit ≤ s.machine.gasLeft
    · have hs : rules.code.maxCodeSize < out.length := by omega
      simp only [Frame.State.chargeGas, Frame.State.liftMachine, Machine.chargeGas, safeSub, if_pos hg,
        bind, Except.bind, if_pos hs]
      exact ⟨_, _, rfl⟩
    · simp only [Frame.State.chargeGas, Frame.State.liftMachine, Machine.chargeGas, safeSub, if_neg hg,
        bind, Except.bind]
      exact ⟨_, _, rfl⟩
  split
  · rename_i tl
    by_cases hr : rules.creation.rejectReservedFirstByte = true
    · rw [if_pos hr]; exact ⟨_, _, rfl⟩
    · rw [if_neg hr]
      exact hcts fun ⟨hg, hs⟩ => hd ⟨fun _ => by simpa using hr, hg, hs⟩
  · rename_i hne
    exact hcts fun ⟨hg, hs⟩ => hd ⟨fun h => absurd h (by
      cases out with
      | nil => simp
      | cons b tl => simp only [List.head?_cons, Option.some.injEq]; intro hb; exact hne tl (by rw [hb])), hg, hs⟩

/-- **A finished init frame whose deposit succeeds** is a success whose world has the output as the
new address's code and whose gas is the frame's less the deposit. -/
theorem settle_create_deposit {block : BlockContext} {st : State} {a : Transaction.Admitted} {tx : Jaune.Transaction}
    (hsg : block.rules.stateGas = none) {out : Bytes} {e : Frame.State}
    (hd : DepOk block.rules out e.machine.gasLeft) :
    Jaune.settle (cframe block st a tx) (.finished out e) =
      .ok (Frame.Result.ofSuccess out ((charged200 out (e.recordTouch block.rules true (newAddr a tx))).setCode
        (newAddr a tx) ⟨⟨out⟩⟩)) := by
  have hd' : DepOk block.rules out (e.recordTouch block.rules true (newAddr a tx)).machine.gasLeft := hd
  simp only [Jaune.settle, cframe, cmessage, message, context, depositCode, chargeDeposit_ok hsg hd', Except.map]

/-- **A finished init frame whose deposit fails** is a halt. -/
theorem settle_create_nodeposit {block : BlockContext} {st : State} {a : Transaction.Admitted} {tx : Jaune.Transaction}
    (hsg : block.rules.stateGas = none) {out : Bytes} {e : Frame.State}
    (hd : ¬ DepOk block.rules out e.machine.gasLeft) :
    ∃ reason sg tr, Jaune.settle (cframe block st a tx) (.finished out e) = .ok (.halt reason sg tr) := by
  have hd' : ¬ DepOk block.rules out (e.recordTouch block.rules true (newAddr a tx)).machine.gasLeft := hd
  obtain ⟨reason, s', h⟩ := chargeDeposit_fail hsg hd'
  simp only [Jaune.settle, cframe, cmessage, message, context, depositCode, h, Except.map]
  exact ⟨_, _, _, rfl⟩

#assert_std_axioms chargeDeposit_ok chargeDeposit_fail settle_create_deposit settle_create_nodeposit

/-! ## The transaction, for each settled result -/

section Run
variable {block : BlockContext} {st : State} {bout : BlockOutput} {tx : Jaune.Transaction} {index : Nat}
  {a : Transaction.Admitted}

@[simp] theorem ccheckpoint_world_state (block : BlockContext) (st : State) (a : Transaction.Admitted)
    (tx : Jaune.Transaction) : (ccheckpoint block st a tx).world.state = charged block st a tx := rfl

/-- **A creation refused for a collision** keeps the world after preparation and uses the whole gas
limit (`settleTransactionGas` of no gas left). -/
theorem run_create_collide (hsg : block.rules.stateGas = none)
    (hadm : Transaction.admit block st bout tx index = .ok a) (hto : tx.type.to? = none)
    (hcol : accountHasCodeOrNonce (charged block st a tx) (newAddr a tx) = true) :
    let gas := settleTransactionGas block.rules tx.gasLimit a.calldataFloorGasCost 0 0 0 0
    ∃ r out', Transaction.run block st bout tx index = .ok (r, out') ∧
      r.gasSettlement = gas ∧
      r.state = ((charged block st a tx).addBalance a.sender (gas.gasLeft * a.effectiveGasPrice).toU256).addBalance
            block.coinbase (gas.gasUsed * (a.effectiveGasPrice - block.baseFeePerGas)).toU256 ∧
      r.receipt = makeReceipt tx (some (.halt (.addressCollision .none))) (bout.cumulativeGasUsed + gas.gasUsed) [] ∧
      out'.blockGasUsed = bout.blockGasUsed + gas.gasUsed := by
  intro gas
  have hbo := (admit_inv hsg hadm).1
  unfold Transaction.run
  rw [hadm]
  simp only [bind, Except.bind]
  rw [prepare_create hsg hadm hto]
  simp only []
  rw [topRun_collide hsg hcol]
  unfold Transaction.settle
  simp only [TopLevel.Result.refundCounter, cprepared, cmessage, message, context, hsg, Functor.map,
    Except.map, bind, Except.bind, Nat.add_zero, Except.mapError, pure, Except.pure,
    TopLevel.Result.settlement, Option.map, Option.getD, BlockOutput.withGasSettlement, hbo,
    emptyAddressSet_toList, sweep_nil, settleSelfDestructs_nil, ccheckpoint_world_state]
  refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · exact congrArg (bout.blockGasUsed + ·) (settleTransactionGas_none_invariants hsg _ _ _ _ _ _).1

/-- **A creation whose init frame settles as a success** (it finished and its deposit succeeded). -/
theorem run_create_success (hsg : block.rules.stateGas = none)
    (hadm : Transaction.admit block st bout tx index = .ok a) (hto : tx.type.to? = none)
    (hcol : accountHasCodeOrNonce (charged block st a tx) (newAddr a tx) = false)
    {out : Bytes} {s : Frame.State}
    (hx : (Frame.run (crunning block st a tx) >>= Jaune.settle (cframe block st a tx)) = .ok (Frame.Result.ofSuccess out s))
    (hr : 0 ≤ s.substate.refund) :
    let gas := settleTransactionGas block.rules tx.gasLimit a.calldataFloorGasCost s.machine.gasLeft 0
      s.substate.refund.toNat 0
    ∃ r out', Transaction.run block st bout tx index = .ok (r, out') ∧
      r.gasSettlement = gas ∧
      r.state = sweepTouchedAccounts block.rules s.substate.touchedAccounts.toList
        (settleSelfDestructs block.rules s.substate.selfDestructs.toList
          ((s.world.state.addBalance a.sender (gas.gasLeft * a.effectiveGasPrice).toU256).addBalance
            block.coinbase (gas.gasUsed * (a.effectiveGasPrice - block.baseFeePerGas)).toU256)) ∧
      r.receipt = makeReceipt tx none (bout.cumulativeGasUsed + gas.gasUsed) s.substate.logs ∧
      out'.blockGasUsed = bout.blockGasUsed + gas.gasUsed := by
  intro gas
  have hbo := (admit_inv hsg hadm).1
  rw [run_eq_top hadm (prepare_create hsg hadm hto) (topRuns_create hsg hadm hcol), hx]
  unfold Transaction.settle
  simp only [TopLevel.Result.refundCounter, Frame.Result.ofSuccess, cprepared, cframe, cmessage, message,
    context, hsg, toNat?_of_nonneg hr, Option.toExcept, Functor.map, Except.map, bind, Except.bind,
    Nat.zero_add, Except.mapError, pure, Except.pure, TopLevel.Result.settlement, Option.map, Option.getD,
    BlockOutput.withGasSettlement, hbo]
  refine ⟨_, _, rfl, rfl, rfl, rfl, ?_⟩
  exact congrArg (bout.blockGasUsed + ·) (settleTransactionGas_none_invariants hsg _ _ _ _ _ _).1

/-- **A creation whose init frame settles as a revert** keeps the world after preparation. -/
theorem run_create_reverted (hsg : block.rules.stateGas = none)
    (hadm : Transaction.admit block st bout tx index = .ok a) (hto : tx.type.to? = none)
    (hcol : accountHasCodeOrNonce (charged block st a tx) (newAddr a tx) = false)
    {out : Bytes} {gl : Nat} {sg : StateGasMeter} {tr : Trail}
    (hx : (Frame.run (crunning block st a tx) >>= Jaune.settle (cframe block st a tx)) = .ok (.revert out gl sg tr)) :
    let gas := settleTransactionGas block.rules tx.gasLimit a.calldataFloorGasCost gl 0 0 0
    ∃ r out', Transaction.run block st bout tx index = .ok (r, out') ∧
      r.gasSettlement = gas ∧
      r.state = ((charged block st a tx).addBalance a.sender (gas.gasLeft * a.effectiveGasPrice).toU256).addBalance
            block.coinbase (gas.gasUsed * (a.effectiveGasPrice - block.baseFeePerGas)).toU256 ∧
      r.receipt = makeReceipt tx (some .revert) (bout.cumulativeGasUsed + gas.gasUsed) [] ∧
      out'.blockGasUsed = bout.blockGasUsed + gas.gasUsed := by
  intro gas
  have hbo := (admit_inv hsg hadm).1
  rw [run_eq_top hadm (prepare_create hsg hadm hto) (topRuns_create hsg hadm hcol), hx]
  unfold Transaction.settle
  simp only [TopLevel.Result.refundCounter, Frame.Result.gasLeft, cprepared, cframe, cmessage, message,
    context, hsg, Frame.Result.error?, Functor.map, Except.map, bind, Except.bind, Nat.add_zero,
    Except.mapError, pure, Except.pure, TopLevel.Result.settlement, Option.map, Option.getD,
    BlockOutput.withGasSettlement, hbo, emptyAddressSet_toList, sweep_nil, settleSelfDestructs_nil,
    ccheckpoint_world_state]
  refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · exact congrArg (bout.blockGasUsed + ·) (settleTransactionGas_none_invariants hsg _ _ _ _ _ _).1

/-- **A creation whose init frame settles as a halt** (the frame's, or a failed deposit) keeps the
world after preparation and uses the whole gas limit. -/
theorem run_create_halted (hsg : block.rules.stateGas = none)
    (hadm : Transaction.admit block st bout tx index = .ok a) (hto : tx.type.to? = none)
    (hcol : accountHasCodeOrNonce (charged block st a tx) (newAddr a tx) = false)
    {reason : ExceptionalHalt} {sg : StateGasMeter} {tr : Trail}
    (hx : (Frame.run (crunning block st a tx) >>= Jaune.settle (cframe block st a tx)) = .ok (.halt reason sg tr)) :
    let gas := settleTransactionGas block.rules tx.gasLimit a.calldataFloorGasCost 0 0 0 0
    ∃ r out', Transaction.run block st bout tx index = .ok (r, out') ∧
      r.gasSettlement = gas ∧
      r.state = ((charged block st a tx).addBalance a.sender (gas.gasLeft * a.effectiveGasPrice).toU256).addBalance
            block.coinbase (gas.gasUsed * (a.effectiveGasPrice - block.baseFeePerGas)).toU256 ∧
      r.receipt = makeReceipt tx (some (.halt reason)) (bout.cumulativeGasUsed + gas.gasUsed) [] ∧
      out'.blockGasUsed = bout.blockGasUsed + gas.gasUsed := by
  intro gas
  have hbo := (admit_inv hsg hadm).1
  rw [run_eq_top hadm (prepare_create hsg hadm hto) (topRuns_create hsg hadm hcol), hx]
  unfold Transaction.settle
  simp only [TopLevel.Result.refundCounter, Frame.Result.gasLeft, cprepared, cframe, cmessage, message,
    context, hsg, Frame.Result.error?, Functor.map, Except.map, bind, Except.bind, Nat.add_zero,
    Except.mapError, pure, Except.pure, TopLevel.Result.settlement, Option.map, Option.getD,
    BlockOutput.withGasSettlement, hbo, emptyAddressSet_toList, sweep_nil, settleSelfDestructs_nil,
    ccheckpoint_world_state]
  refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · exact congrArg (bout.blockGasUsed + ·) (settleTransactionGas_none_invariants hsg _ _ _ _ _ _).1

end Run

#assert_std_axioms run_create_collide run_create_success run_create_reverted run_create_halted

/-! ## The new address on the view -/

theorem get_setStorage_empty {st : State} {x : Address} (hs : (st.get x).storage = .empty) (b : Address) :
    (st.setStorage x .empty).get b = st.get b := by
  by_cases hb : b = x
  · subst hb
    unfold State.setStorage
    cases hx : st[b]? with
    | some acc =>
      rw [StateInv.get_of_some (StateInv.getElem?_writeKeep_present st hx _)]
      rcases hg : st.get b with ⟨n, bal, sto, c⟩
      rw [hg] at hs
      simp only at hs
      rw [hs]
    | none =>
      have hnil : st.get b = .nil := StateInv.get_of_none hx
      have h := StateInv.getElem?_writeKeep_absent st hx (fun ac => { ac with storage := .empty })
      rw [hnil, if_pos (show ({ Account.nil with storage := .empty } : Account) = .nil from rfl)] at h
      rw [hnil, StateInv.get_of_none h]
  · exact StateInv.get_congr (StateInv.getElem?_writeAccount_ne _ _ hb _)

/-- **The set-up of a new address on the view**: an address without a nonce and without storage
gets its nonce plus one, and nothing else changes. -/
theorem view_createSetUp {w : World} {x : Address} {W : AcctW} (hW : view w.state (.acct x) = .acct W)
    (hn : (w.state.get x).nonce = 0) (hs : (w.state.get x).storage = .empty) :
    view (w.createSetUp x).state = setV (view w.state) (.acct x) (.acct { W with nonce := W.nonce + 1 }) := by
  have hst : (w.createSetUp x).state = (w.state.setStorage x .empty).incrementNonce x := rfl
  have hW' := acctW_of_view hW
  have hne : ¬ ({ w.state.get x with nonce := (w.state.get x).nonce + 1 } : Account).isEmpty := by
    rintro ⟨_, h1, _⟩
    simp only [hn] at h1
    exact absurd h1 (by decide)
  have hget : ∀ b, (w.createSetUp x).state.get b =
      if b = x then { w.state.get x with nonce := (w.state.get x).nonce + 1 } else w.state.get b := by
    intro b
    rw [hst, get_incrementNonce]
    split
    · rename_i h; subst h
      rw [get_setStorage_empty hs]
      exact clearIfEmpty_of_not_isEmpty hne
    · exact get_setStorage_empty hs b
  funext k
  cases k with
  | acct y =>
    by_cases hy : y = x
    · subst hy
      simp only [view, setV, ite_true, hget]
      rw [← hW']
      simp only [acctW, hn, AcctW.mk.injEq, and_true]
      rfl
    · have : ¬ (Key.acct y = Key.acct x) := fun h => hy (by cases h; rfl)
      simp only [view, setV, this, ite_false, hget, hy]
  | slot y k =>
    have : ¬ (Key.slot y k = Key.acct x) := fun h => by cases h
    by_cases hy : y = x
    · subst hy; simp only [view, setV, this, ite_false, hget, ite_true]
    · simp only [view, setV, this, ite_false, hget, hy]

/-- **A code write on the view**, to an account with a nonce (which it does not erase). -/
theorem view_setCode {st : State} {x : Address} {W : AcctW} {c : ByteArray}
    (hW : view st (.acct x) = .acct W) (hn : W.nonce ≠ 0) :
    view (st.setCode x c) = setV (view st) (.acct x) (.acct { W with code := kec c.data.toList }) := by
  have hW' := acctW_of_view hW
  have hne : ¬ ({ st.get x with code := c } : Account).isEmpty := by
    rintro ⟨_, h1, _⟩
    apply hn; rw [← hW']; simp only [acctW]; rw [h1]; rfl
  have hget : ∀ b, (st.setCode x c).get b = if b = x then { st.get x with code := c } else st.get b := by
    intro b
    unfold State.setCode
    rw [get_writeAccount_erase]
    split
    · exact clearIfEmpty_of_not_isEmpty hne
    · rfl
  funext k
  cases k with
  | acct y =>
    by_cases hy : y = x
    · subst hy
      simp only [view, setV, ite_true, hget]
      rw [← hW']
      rfl
    · have : ¬ (Key.acct y = Key.acct x) := fun h => hy (by cases h; rfl)
      simp only [view, setV, this, ite_false, hget, hy]
  | slot y k =>
    have : ¬ (Key.slot y k = Key.acct x) := fun h => by cases h
    by_cases hy : y = x
    · subst hy; simp only [view, setV, this, ite_false, hget, ite_true]
    · simp only [view, setV, this, ite_false, hget, hy]

#assert_std_axioms view_createSetUp view_setCode

/-! ## The statement -/

theorem makeReceipt_logs (tx : Jaune.Transaction) (e : Option SettledHalt) (c : Nat) (L : List Log) :
    (makeReceipt tx e c L).2.logs = L := rfl

/-- How the init frame ends, in the words the deposit and the settlement read. -/
inductive InitEnd where
  | finished (out : Bytes) (gasLeft refund : Nat) (logs : List Log)
  | reverted (gasLeft : Nat)
  | halted

/-- How the transaction's top-level frame ends: a finished init frame whose deposit succeeds
finishes with the deposit's gas taken; one whose deposit fails halts. -/
def InitEnd.top (rules : ForkRules) : InitEnd → RootEnd
  | .finished out gl rf L => if DepOk rules out gl then .finished (gl - out.length * Gas.codeDeposit) rf L else .halted
  | .reverted gl => .reverted gl
  | .halted => .halted

/-- What the init frame's run is, for a view `g` its accesses replay to. A finished frame's touched
accounts are those the sweep leaves alone on the world after the deposit. -/
def InitEnd.Holds (block : BlockContext) (st : State) (a : Transaction.Admitted) (tx : Jaune.Transaction)
    (g : Key → Val) : InitEnd → Prop
  | .finished out gl rf L => ∃ e, Frame.run (crunning block st a tx) = .ok (.finished out e) ∧
      view e.world.state = g ∧ e.machine.gasLeft = gl ∧ e.substate.refund = (rf : Int) ∧
      e.substate.logs = L ∧ e.substate.selfDestructs.toList = [] ∧
      SweepNeeds block.rules (e.recordTouch block.rules true (newAddr a tx)).substate.touchedAccounts.toList
        (e.world.state.setCode (newAddr a tx) ⟨⟨out⟩⟩)
  | .reverted gl => ∃ out e, Frame.run (crunning block st a tx) = .ok (.reverted out e) ∧ e.machine.gasLeft = gl
  | .halted => ∃ reason e, Frame.run (crunning block st a tx) = .ok (.halted reason e)

/-- **What the init frame does, on every state**: for every state the creation is admitted on
(with an admission meeting `A`) without a collision at the new address, among whose codes the
frame compares with words (`seen`) no two have one Keccak-256 digest, and every view `g` the
frame's accesses `evs` replay to from the view of the world the init code starts on (`cworld`), the
init frame's run (Jaune's `Frame.run` of `crunning`, running the transaction's data) ends as `o`
says. -/
def InitRuns (block : BlockContext) (tx : Jaune.Transaction) (A : Transaction.Admitted → Prop)
    (evs : List Acc) (o : InitEnd) (seen : State → Transaction.Admitted → List (List UInt8)) : Prop :=
  ∀ (st : State) (bout : BlockOutput) (index : Nat) (a : Transaction.Admitted) (g : Key → Val),
    ¬ Clash (seen st a) → Transaction.admit block st bout tx index = .ok a → A a →
    accountHasCodeOrNonce (charged block st a tx) (newAddr a tx) = false →
    Acc.steps (view (cworld block st a tx).state) evs = some g → o.Holds block st a tx g

/-- The deposit's accesses: the new address's words `Wf` read when the init frame finished, and
written with the output's code hash when the deposit succeeds. -/
def depAcc (rules : ForkRules) (N : Address) (Wf : AcctW) : InitEnd → List Acc
  | .finished out gl _ _ =>
    if DepOk rules out gl then [.rd (.acct N) (.acct Wf), .wr (.acct N) (.acct { Wf with code := kec out })] else []
  | _ => []

/-- **A creation's accesses on the block's view**: the sender's words read and charged; the new
address's words `Wn` read; the init frame (the new address's nonce set, the value moved, the
frame's accesses `evs`, the deposit), kept when the frame finishes and its deposit succeeds; the
refund to the sender and the fee to the coinbase. -/
def createAcc (block : BlockContext) (tx : Jaune.Transaction) (snd N : Address) (p : Nat)
    (S Wn Sf Cf Wf : AcctW) (evs : List Acc) (o : InitEnd) : List Acc :=
  let fl := (Transaction.intrinsicGas block.rules tx 0).2
  let S1 := charge1 S (tx.gasLimit * p + blobFee block tx)
  let O := o.top block.rules
  .rd (.acct snd) (.acct S) :: .wr (.acct snd) (.acct S1) :: .rd (.acct N) (.acct Wn) ::
  [.frame (.wr (.acct N) (.acct { Wn with nonce := Wn.nonce + 1 }) ::
      (xferW snd N tx.value.toU256 S1 { Wn with nonce := Wn.nonce + 1 } ++ evs ++ depAcc block.rules N Wf o)) O.keep,
   .rd (.acct snd) (.acct Sf),
   .wr (.acct snd) (.acct (credit Sf (O.left block.rules tx.gasLimit fl * p).toU256)),
   .rd (.acct block.coinbase) (.acct Cf),
   .wr (.acct block.coinbase) (.acct (credit Cf (O.used block.rules tx.gasLimit fl * (p - block.baseFeePerGas)).toU256))]

theorem storOk_charged {block : BlockContext} {st : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted}
    (hsg : block.rules.stateGas = none) (hadm : Transaction.admit block st bout tx index = .ok a)
    (hI : StateInv.StateOk X st) : StateInv.StorInv X (charged block st a tx) := by
  obtain ⟨hn, hnm, _⟩ := admitted_facts hsg hadm
  have h := StateInv.inv_setBalance (StateInv.inv_incrementNonce hI.inv a.sender (by rw [hn]; exact hnm))
    a.sender ((st.incrementNonce a.sender).balance a.sender - (upfront block a tx).toU256)
  exact h.2.1

/-- What the new address's words before the creation say: no nonce and no code means no collision,
and, outside `X`, no storage. -/
theorem newAddr_fresh {block : BlockContext} {st : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted}
    (hc : ¬ Clash [((charged block st a tx).get (newAddr a tx)).code.data.toList, []])
    (hsg : block.rules.stateGas = none) (hadm : Transaction.admit block st bout tx index = .ok a)
    (hI : StateInv.StateOk X st) (hX : ¬ X (newAddr a tx)) {Wn : AcctW}
    (hv : view (charged block st a tx) (.acct (newAddr a tx)) = .acct Wn) (hWn : Wn.nonce = 0 ∧ Wn.code = kec []) :
    accountHasCodeOrNonce (charged block st a tx) (newAddr a tx) = false ∧
      ((charged block st a tx).get (newAddr a tx)).nonce = 0 ∧
      ((charged block st a tx).get (newAddr a tx)).storage = .empty := by
  have hW := acctW_of_view hv
  have hn0 : ((charged block st a tx).get (newAddr a tx)).nonce = 0 := by
    apply UInt64.toNat_inj.mp
    have : ((charged block st a tx).get (newAddr a tx)).nonce.toNat = Wn.nonce := by rw [← hW]; rfl
    rw [this, hWn.1]; rfl
  have hc0 : ((charged block st a tx).get (newAddr a tx)).code.size = 0 :=
    code_size_of_kec (by rw [← hWn.2, ← hW]; rfl) hc
  refine ⟨?_, hn0, storOk_charged hsg hadm hI _ hX hn0 hc0⟩
  unfold accountHasCodeOrNonce State.getNonce State.getCode
  rw [hn0]
  have : ((charged block st a tx).get (newAddr a tx)).code.isEmpty = true := by
    simp [ByteArray.isEmpty, hc0]
  simp [this]

/-- **A contract creation transaction that does not collide inhabits `TxStmt`.** For an init frame
that runs as `o` says on every state (`InitRuns`), with the creation's accesses (`createAcc`:
preparation, the new address's words `Wn`, the init frame with the set-up, the value transfer, its
accesses `evs` and the deposit's write of `Wf` with the output's code hash, then the refund and the
fee) consistent in themselves with net reads `reads` and surviving writes `writes` (`Acc.net`):
on every state with `StateOk X` and the read words and every block output holding `m`, among whose
`seen` (the sender's code, the empty code, and once admitted the new address's code after
preparation and the frame's `rs`) no two byte strings collide, `Transaction.run` at index `m.txs`
succeeds, leaves an output holding `m` with
the gas the settlement computes (`InitEnd.top`: a failed deposit is a halt) and one more receipt,
and the view after it is the view before updated by `writes`.

Who discharges the hypotheses: `hR`, the init frame's statement (a frame circuit or call tree for
the transaction's data as code, as for a call's `RootRuns`); `hadmit`, admission, as in
`TxTreeStmt.rootCore`; `hnet`, the block's read/write table; `hN`, the new address as Keccak-256 of
the sender and the nonce (a hash of published words); `hX`, that the new address is not in the
public exception set `X` (a lookup of a published word in a public list); `hWn`, that the new
address has neither nonce nor code (words); `hWf`, that the new address has a nonce when the frame
ends (words; the set-up gave it one); `hsg`, `hto`, the fork and the transaction's decoding;
`hSf`, `hCf`, the sender and the coinbase not empty after settlement (words); `hdep`, the frame's
logs' deposit events (`BlockLog.depOf`, a computation on published words). -/
def createStmt {block : BlockContext} {tx : Jaune.Transaction} (snd N : Address) (m : OutW) (p : Nat)
    (S Wn Sf Cf Wf : AcctW) (evs : List Acc) (o : InitEnd) (A : Transaction.Admitted → Prop)
    (rs : State → Transaction.Admitted → List (List UInt8)) (reads writes : List (Key × Val)) (D' : Bytes)
    (hsg : block.rules.stateGas = none) (hto : tx.type.to? = none)
    (hN : computeContractAddress snd tx.nonce = N) (hX : ¬ X N)
    (hWn : Wn.nonce = 0 ∧ Wn.code = kec []) (hWf : Wf.nonce ≠ 0)
    (hadmit : ∀ (st : State) (bout : BlockOutput), ¬ Clash [(st.get snd).code.data.toList, []] → m.Holds bout →
      acctW (st.get snd) = S → ∃ a, Transaction.admit block st bout tx m.txs = .ok a ∧
        a.sender = snd ∧ a.effectiveGasPrice = p ∧ A a)
    (hR : InitRuns block tx A evs o rs)
    (hnet : Acc.net (createAcc block tx snd N p S Wn Sf Cf Wf evs o) = some (reads, writes))
    (hSf : credit Sf ((o.top block.rules).left block.rules tx.gasLimit
      (Transaction.intrinsicGas block.rules tx 0).2 * p).toU256 ≠ emptyW)
    (hCf : credit Cf ((o.top block.rules).used block.rules tx.gasLimit
      (Transaction.intrinsicGas block.rules tx 0).2 * (p - block.baseFeePerGas)).toU256 ≠ emptyW)
    (hdep : depOf (o.top block.rules).logs m.deps = .ok D') :
    TxStmt X block tx m.txs where
  reads := reads
  writes := writes
  pre := m.Holds
  post := (m.tx ((o.top block.rules).used block.rules tx.gasLimit (Transaction.intrinsicGas block.rules tx 0).2)
    (getTotalBlobGas tx) D').Holds
  seen := fun st bout => [] :: (st.get snd).code.data.toList ::
    match Transaction.admit block st bout tx m.txs with
    | .ok a => ((charged block st a tx).get (newAddr a tx)).code.data.toList :: rs st a
    | .error _ => []
  run := fun st bout hI hr hG hc => by
    try simp only [] at hc
    have hall := (Acc.net_iff _ (view st) (upd (view st) writes)).mpr ⟨reads, writes, hnet, hr, rfl⟩
    simp only [createAcc] at hall
    obtain ⟨hvS, h1⟩ := steps_rd hall
    rw [steps_wr] at h1
    obtain ⟨hvN, h2⟩ := steps_rd h1
    obtain ⟨g1, hfr, h3⟩ := steps_frame h2
    obtain ⟨hvSf, h4⟩ := steps_rd h3
    rw [steps_wr] at h4
    obtain ⟨hvCf, h5⟩ := steps_rd h4
    rw [steps_wr] at h5
    have hfin := steps_nil h5
    obtain ⟨a, hadm, has, hap, hA'⟩ := hadmit st bout
      (noPair hc (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)) hG (acctW_of_view hvS)
    simp only [hadm] at hc
    subst has
    obtain rfl : N = newAddr a tx := hN.symm
    have hup : upfront block a tx = tx.gasLimit * p + blobFee block tx := by rw [upfront, hap]
    have hfl : (Transaction.intrinsicGas block.rules tx 0).2 = a.calldataFloorGasCost := by
      rw [(admitted_facts hsg hadm).2.2.2.2.1]
    have hvc := view_charged hsg hadm (acctW_of_view hvS)
    rw [hup] at hvc
    rw [← hvc] at hvN hfr h3
    obtain ⟨hcol, hn0, hs0⟩ := newAddr_fresh
      (noPair hc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (List.mem_cons_self ..))
      hsg hadm hI hX hvN hWn
    -- the world the init code starts on
    have hsetup := view_createSetUp (w := (ccheckpoint block st a tx).world) hvN hn0 hs0
    rw [steps_wr, steps_append] at hfr
    obtain ⟨g2, hxe, hdepS⟩ := Option.bind_eq_some_iff.mp hfr
    rw [steps_append] at hxe
    obtain ⟨g0, hx0, hevs⟩ := Option.bind_eq_some_iff.mp hxe
    have hne := sender_ne hsg hadm hcol
    have hbal : ((ccheckpoint block st a tx).world.createSetUp (newAddr a tx)).state.balance a.sender =
        (charged block st a tx).balance a.sender := by
      simp only [State.balance]
      rw [get_createSetUp_ne _ (Ne.symm hne)]; rfl
    have hok : XferOk (message block st a tx (newAddr a tx)) (charge1 S (tx.gasLimit * p + blobFee block tx))
        { Wn with nonce := Wn.nonce + 1 } := by
      intro _
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := congrArg AcctW.nonce h; simp [emptyW, charge1] at this
      · have := congrArg AcctW.nonce h; simp [emptyW] at this
    have hworld : view (cworld block st a tx).state = g0 := by
      refine view_transfer hok (transfer_bal (newAddr a tx) hsg hadm _ hbal) ?_
      rw [xferAcc_message, hsetup]
      exact hx0
    rw [← hworld] at hevs
    have hho := hR st bout m.txs a g2
      (fun cl => hc (cl.mono fun x hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))
      hadm hA' hcol hevs
    have hrules : (Transaction.intrinsicGas block.rules tx 0).2 = a.calldataFloorGasCost := hfl
    cases o with
    | finished out gl rf L =>
      obtain ⟨e, hrun, hve, hgl, hrf, hL, hsd, hsw⟩ := hho
      by_cases hd : DepOk block.rules out gl
      · simp only [depAcc, if_pos hd] at hdepS
        obtain ⟨hvWf, hd2⟩ := steps_rd hdepS
        rw [steps_wr] at hd2
        have hg1 := steps_nil hd2
        rw [← hve] at hvWf
        have hvd : view (e.world.state.setCode (newAddr a tx) ⟨⟨out⟩⟩) =
            setV g2 (.acct (newAddr a tx)) (.acct { Wf with code := kec out }) := by
          rw [view_setCode (c := ⟨⟨out⟩⟩) hvWf hWf, hve]
        have hx : (Frame.run (crunning block st a tx) >>= Jaune.settle (cframe block st a tx)) =
            .ok (Frame.Result.ofSuccess out ((charged200 out (e.recordTouch block.rules true (newAddr a tx))).setCode
              (newAddr a tx) ⟨⟨out⟩⟩)) := by
          rw [hrun]; exact settle_create_deposit hsg (by rw [hgl]; exact hd)
        obtain ⟨r, out', hrun', hgas, hst, hrc, hblk⟩ :=
          run_create_success hsg hadm hto hcol hx (by show 0 ≤ e.substate.refund; rw [hrf]; exact Int.natCast_nonneg rf)
        have hgl' : ((charged200 out (e.recordTouch block.rules true (newAddr a tx))).setCode
            (newAddr a tx) ⟨⟨out⟩⟩).machine.gasLeft = gl - out.length * Gas.codeDeposit := by
          simp only [charged200, Frame.State.withMachine, recordTouch_machine, hgl]; rfl
        have hrf' : ((charged200 out (e.recordTouch block.rules true (newAddr a tx))).setCode
            (newAddr a tx) ⟨⟨out⟩⟩).substate.refund.toNat = rf := by
          show e.substate.refund.toNat = rf
          rw [hrf]; rfl
        refine ⟨r, out', hrun', run_outW hsg hrun' hG ?_
          (by rw [hrc, makeReceipt_logs]; simp only [InitEnd.top, if_pos hd, RootEnd.logs]; exact hL) hdep, ?_⟩
        · rw [hblk]
          simp only [InitEnd.top, if_pos hd, RootEnd.used, hrules, hgl', hrf', Nat.zero_add]
        · simp only [InitEnd.top, if_pos hd, RootEnd.keep, ite_true, RootEnd.left, RootEnd.used, hrules,
            Nat.zero_add] at hvSf hvCf hfin hSf hCf
          rw [hg1, ← hvd] at hvSf hvCf hfin
          rw [hst]
          simp only [hgl', hrf']
          have hsd' : ((charged200 out (e.recordTouch block.rules true (newAddr a tx))).setCode
              (newAddr a tx) ⟨⟨out⟩⟩).substate.selfDestructs.toList = [] := hsd
          have hws : ((charged200 out (e.recordTouch block.rules true (newAddr a tx))).setCode
              (newAddr a tx) ⟨⟨out⟩⟩).world.state = e.world.state.setCode (newAddr a tx) ⟨⟨out⟩⟩ := rfl
          have hwt : ((charged200 out (e.recordTouch block.rules true (newAddr a tx))).setCode
              (newAddr a tx) ⟨⟨out⟩⟩).substate.touchedAccounts =
              (e.recordTouch block.rules true (newAddr a tx)).substate.touchedAccounts := rfl
          rw [hsd', settleSelfDestructs_nil, hfin, hws, hwt]
          simp only [hap] at hvCf hSf hCf ⊢
          rw [view_sweep _ _ _ (sweepNeeds_settle hsw hvSf hvCf hSf hCf), view_settle hvSf hvCf hSf hCf]
      · obtain ⟨reason, sg, tr, hs⟩ := settle_create_nodeposit (st := st) (a := a) (tx := tx) hsg
          (e := e) (out := out) (by rw [hgl]; exact hd)
        have hx : (Frame.run (crunning block st a tx) >>= Jaune.settle (cframe block st a tx)) = .ok (.halt reason sg tr) := by
          rw [hrun]; exact hs
        obtain ⟨r, out', hrun', hgas, hst, hrc, hblk⟩ := run_create_halted hsg hadm hto hcol hx
        refine ⟨r, out', hrun', run_outW hsg hrun' hG ?_
          (by rw [hrc, makeReceipt_logs]; simp only [InitEnd.top, if_neg hd, RootEnd.logs]) hdep, ?_⟩
        · rw [hblk]
          simp only [InitEnd.top, if_neg hd, RootEnd.used, hrules]
        · simp only [InitEnd.top, if_neg hd, RootEnd.keep, Bool.false_eq_true, ↓reduceIte,
            RootEnd.left, RootEnd.used, hrules] at hvSf hvCf hfin hSf hCf
          rw [← hvc] at hvSf hvCf hfin
          rw [hst, hfin]
          simp only [hap] at hvCf hSf hCf ⊢
          exact view_settle hvSf hvCf hSf hCf
    | reverted gl =>
      obtain ⟨out, e, hrun, hgl⟩ := hho
      obtain ⟨tr, hx⟩ : ∃ tr, (Frame.run (crunning block st a tx) >>= Jaune.settle (cframe block st a tx)) =
          .ok (.revert out e.machine.gasLeft e.machine.stateGas tr) := by
        rw [hrun]
        simp only [bind, Except.bind, Jaune.settle, cframe, cmessage, message, context, hsg]
        exact ⟨_, rfl⟩
      obtain ⟨r, out', hrun', hgas, hst, hrc, hblk⟩ := run_create_reverted hsg hadm hto hcol hx
      refine ⟨r, out', hrun', run_outW hsg hrun' hG ?_ (by rw [hrc, makeReceipt_logs]; rfl) hdep, ?_⟩
      · rw [hblk]
        simp only [InitEnd.top, RootEnd.used, hrules, hgl]
      · simp only [InitEnd.top, RootEnd.keep, Bool.false_eq_true, ↓reduceIte,
          RootEnd.left, RootEnd.used, hrules] at hvSf hvCf hfin hSf hCf
        rw [← hvc] at hvSf hvCf hfin
        rw [hst, hfin]
        simp only [hgl, hap] at hvCf hSf hCf ⊢
        exact view_settle hvSf hvCf hSf hCf
    | halted =>
      obtain ⟨reason, e, hrun⟩ := hho
      obtain ⟨sg, tr, hx⟩ : ∃ sg tr, (Frame.run (crunning block st a tx) >>= Jaune.settle (cframe block st a tx)) =
          .ok (.halt reason sg tr) := by
        rw [hrun]
        simp only [bind, Except.bind, Jaune.settle]
        exact ⟨_, _, rfl⟩
      obtain ⟨r, out', hrun', hgas, hst, hrc, hblk⟩ := run_create_halted hsg hadm hto hcol hx
      refine ⟨r, out', hrun', run_outW hsg hrun' hG ?_ (by rw [hrc, makeReceipt_logs]; rfl) hdep, ?_⟩
      · rw [hblk]
        simp only [InitEnd.top, RootEnd.used, hrules]
      · simp only [InitEnd.top, RootEnd.keep, Bool.false_eq_true, ↓reduceIte,
          RootEnd.left, RootEnd.used, hrules] at hvSf hvCf hfin hSf hCf
        rw [← hvc] at hvSf hvCf hfin
        rw [hst, hfin]
        simp only [hap] at hvCf hSf hCf ⊢
        exact view_settle hvSf hvCf hSf hCf

/-- A colliding creation's accesses: the sender's words read and charged, the new address's words
read, then the refund (none: the whole gas limit is used) and the fee. -/
def collideAcc (block : BlockContext) (tx : Jaune.Transaction) (snd N : Address) (p : Nat)
    (S Wn Sf Cf : AcctW) : List Acc :=
  let fl := (Transaction.intrinsicGas block.rules tx 0).2
  [.rd (.acct snd) (.acct S), .wr (.acct snd) (.acct (charge1 S (tx.gasLimit * p + blobFee block tx))),
   .rd (.acct N) (.acct Wn),
   .rd (.acct snd) (.acct Sf),
   .wr (.acct snd) (.acct (credit Sf (RootEnd.halted.left block.rules tx.gasLimit fl * p).toU256)),
   .rd (.acct block.coinbase) (.acct Cf),
   .wr (.acct block.coinbase)
     (.acct (credit Cf (RootEnd.halted.used block.rules tx.gasLimit fl * (p - block.baseFeePerGas)).toU256))]

/-- **A creation whose new address already has code or a nonce inhabits `TxStmt`**: Jaune refuses
it, keeps the world after preparation, and the whole gas limit is used. Who discharges the
hypotheses: as in `createStmt`; `hWn`, that the new address's words have a nonce or a code hash
other than that of no code (words). -/
def collideStmt {block : BlockContext} {tx : Jaune.Transaction} (snd N : Address) (m : OutW) (p : Nat)
    (S Wn Sf Cf : AcctW) (A : Transaction.Admitted → Prop) (reads writes : List (Key × Val))
    (hsg : block.rules.stateGas = none) (hto : tx.type.to? = none)
    (hN : computeContractAddress snd tx.nonce = N) (hWn : Wn.nonce ≠ 0 ∨ Wn.code ≠ kec [])
    (hadmit : ∀ (st : State) (bout : BlockOutput), ¬ Clash [(st.get snd).code.data.toList, []] → m.Holds bout →
      acctW (st.get snd) = S → ∃ a, Transaction.admit block st bout tx m.txs = .ok a ∧
        a.sender = snd ∧ a.effectiveGasPrice = p ∧ A a)
    (hnet : Acc.net (collideAcc block tx snd N p S Wn Sf Cf) = some (reads, writes))
    (hSf : credit Sf (RootEnd.halted.left block.rules tx.gasLimit
      (Transaction.intrinsicGas block.rules tx 0).2 * p).toU256 ≠ emptyW)
    (hCf : credit Cf (RootEnd.halted.used block.rules tx.gasLimit
      (Transaction.intrinsicGas block.rules tx 0).2 * (p - block.baseFeePerGas)).toU256 ≠ emptyW) :
    TxStmt X block tx m.txs where
  reads := reads
  writes := writes
  pre := m.Holds
  post := (m.tx (RootEnd.halted.used block.rules tx.gasLimit (Transaction.intrinsicGas block.rules tx 0).2)
    (getTotalBlobGas tx) m.deps).Holds
  seen := fun st _ => [[], (st.get snd).code.data.toList]
  run := fun st bout _ hr hG hc => by
    have hall := (Acc.net_iff _ (view st) (upd (view st) writes)).mpr ⟨reads, writes, hnet, hr, rfl⟩
    simp only [collideAcc] at hall
    obtain ⟨hvS, h1⟩ := steps_rd hall
    rw [steps_wr] at h1
    obtain ⟨hvN, h2⟩ := steps_rd h1
    obtain ⟨hvSf, h4⟩ := steps_rd h2
    rw [steps_wr] at h4
    obtain ⟨hvCf, h5⟩ := steps_rd h4
    rw [steps_wr] at h5
    have hfin := steps_nil h5
    obtain ⟨a, hadm, has, hap, _⟩ := hadmit st bout
      (noPair hc (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)) hG (acctW_of_view hvS)
    subst has
    obtain rfl : N = newAddr a tx := hN.symm
    have hup : upfront block a tx = tx.gasLimit * p + blobFee block tx := by rw [upfront, hap]
    have hvc := view_charged hsg hadm (acctW_of_view hvS)
    rw [hup] at hvc
    rw [← hvc] at hvN hvSf hvCf hfin
    have hW := acctW_of_view hvN
    have hcol : accountHasCodeOrNonce (charged block st a tx) (newAddr a tx) = true := by
      unfold accountHasCodeOrNonce State.getNonce State.getCode
      rcases hWn with hn | hcd
      · have : ((charged block st a tx).get (newAddr a tx)).nonce ≠ 0 := by
          intro h0; apply hn; rw [← hW]; simp only [acctW]; rw [h0]; rfl
        have hpos : (0 : UInt64) < ((charged block st a tx).get (newAddr a tx)).nonce := by
          rw [UInt64.lt_iff_toNat_lt]
          have : ((charged block st a tx).get (newAddr a tx)).nonce.toNat ≠ 0 :=
            fun h' => this (UInt64.toNat_inj.mp (by rw [h']; rfl))
          show 0 < _; omega
        simp [hpos]
      · have : ((charged block st a tx).get (newAddr a tx)).code.size ≠ 0 := by
          intro h0; apply hcd; rw [← hW]; exact kec_code_of_size h0
        have : ((charged block st a tx).get (newAddr a tx)).code.isEmpty = false := by
          simpa [ByteArray.isEmpty] using this
        simp [this]
    have hfl : (Transaction.intrinsicGas block.rules tx 0).2 = a.calldataFloorGasCost := by
      rw [(admitted_facts hsg hadm).2.2.2.2.1]
    obtain ⟨r, out', hrun', hgas, hst, hrc, hblk⟩ := run_create_collide hsg hadm hto hcol
    refine ⟨r, out', hrun', run_outW hsg hrun' hG ?_ (by rw [hrc, makeReceipt_logs]) (depOf_none _ (by simp)), ?_⟩
    · rw [hblk]
      simp only [RootEnd.used, hfl]
    · simp only [RootEnd.left, RootEnd.used, hfl] at hvSf hvCf hfin hSf hCf
      rw [hst, hfin]
      simp only [hap] at hvCf hSf hCf ⊢
      exact view_settle hvSf hvCf hSf hCf

#assert_std_axioms createStmt collideStmt

/-! ## Creations on the sample state

Three creations from the sample sender, with an admission built by hand (the sample's signature
is for another transaction), each run through Jaune's `Transaction.prepare`, `TopLevel.run` and
`Transaction.settle` and read against the statements' forms: init code that returns one zero byte
(its deposit succeeds: the new address holds that code, and the gas is `InitEnd.top`'s); init code
that returns `0xEF` (Prague rejects it: a halt using the whole gas limit, no code); and the first
again on a state where the new address already has a nonce (refused for the collision, the whole
gas limit used). -/

def cSampleTx (init : Bytes) : Jaune.Transaction :=
  { sampleTx with gasLimit := 100000, data := init, type := .eip1559 31337 1000000000 2000000000 none [] }

def cSampleA (init : Bytes) : Transaction.Admitted :=
  ⟨BlockOutput.init, sampleSender, 1875000000, [], 0,
    (Transaction.intrinsicGas sampleBlock.rules (cSampleTx init) 0).1,
    (Transaction.intrinsicGas sampleBlock.rules (cSampleTx init) 0).2⟩

/-- `PUSH1 v PUSH1 0 MSTORE8 PUSH1 1 PUSH1 0 RETURN`: returns the one byte `v`. -/
def initByte (v : UInt8) : Bytes := [0x60, v, 0x60, 0x00, 0x53, 0x60, 0x01, 0x60, 0x00, 0xf3]

def cSampleCheck (init : Bytes) (deposit : Bool) : Bool :=
  let tx := cSampleTx init
  let a := cSampleA init
  let N := newAddr a tx
  (match Transaction.prepare sampleBlock sampleState a tx with
    | .ok P => P.input.message.context.recipient == N && P.input.message.context.code.data.toList == init
    | .error _ => false) &&
  !accountHasCodeOrNonce (charged sampleBlock sampleState a tx) N &&
  match Frame.run (crunning sampleBlock sampleState a tx), TopLevel.run (cprepared sampleBlock sampleState a tx).input with
  | .ok (.finished out e), .ok res =>
    decide (DepOk sampleBlock.rules out e.machine.gasLeft) == deposit &&
    match Transaction.settle a (cprepared sampleBlock sampleState a tx) tx 0 res with
    | .ok (r, _) =>
      r.gasSettlement.gasUsed == ((InitEnd.finished out e.machine.gasLeft 0 e.substate.logs).top
        sampleBlock.rules).used sampleBlock.rules tx.gasLimit a.calldataFloorGasCost &&
      r.receipt.2.status == deposit &&
      (r.state.getCode N).data.toList == (if deposit then out else [])
    | .error _ => false
  | _, _ => false

#guard cSampleCheck (initByte 0x00) true
#guard cSampleCheck (initByte 0xef) false

def cSampleCollide : Bool :=
  let tx := cSampleTx (initByte 0x00)
  let a := cSampleA (initByte 0x00)
  let N := newAddr a tx
  let st := sampleState.set N ⟨1, 0, .empty, .empty⟩
  accountHasCodeOrNonce (charged sampleBlock st a tx) N &&
  match TopLevel.run (cprepared sampleBlock st a tx).input with
  | .ok res =>
    match Transaction.settle a (cprepared sampleBlock st a tx) tx 0 res with
    | .ok (r, _) => r.gasSettlement.gasUsed == RootEnd.halted.used sampleBlock.rules tx.gasLimit a.calldataFloorGasCost &&
        r.gasSettlement.gasUsed == tx.gasLimit && !r.receipt.2.status
    | .error _ => false
  | .error _ => false

#guard cSampleCollide

end Dreggference.Evm.TxCreate
