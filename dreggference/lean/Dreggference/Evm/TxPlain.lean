-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.TxEnvelope
import Dsig.Tactics.StdAxioms

/-!
# A plain value transfer, in closed form

A call transaction whose target has no code runs no instruction: Jaune's frame on empty code
stops at once (`run_empty`), so `TxEnvelope.run_finished` closes with no lifted program at all.
`plain_transfer`: on every fork without state gas (Byzantium through BPO2), for every block, state and admitted call
transaction to an address `t` with no code, not a precompile, distinct from the sender and the
coinbase, with no authorization list, `Transaction.run` succeeds and

* uses `max intrinsic floor` gas: the intrinsic gas or Prague's call data floor, whichever is
  larger, both as `Transaction.intrinsicGas` computes them from the base gas, the call data's zero
  and nonzero bytes and the access list's addresses and keys (`admitted_facts`);
* sets the sender's nonce to the transaction's plus one and its balance to the balance before
  less the gas used at the effective price, the blob fee and the value, keeping its code and
  storage;
* adds the value to `t`'s balance (an absent account reads as empty; a nonzero value creates
  it), keeping its nonce and code;
* adds the gas used at the priority fee to the coinbase's balance, keeping its nonce and code;
* leaves every other account as it was, and every account's storage, except an account left
  empty (no code, nonce and balance zero), which Jaune deletes;
* writes a receipt with status 1, the block's cumulative gas and no logs.

`plain_gasUsed`: for a transaction with no call data and no access list the gas used is 21,000.
This is the statement a circuit for plain transfers proves: its reads and writes are the three
accounts' nonce, balance and code, its arithmetic the gas and the three balance updates.
-/

namespace Dreggference.Evm.TxPlain
open Jaune Dreggference.Evm.TxEnvelope
set_option autoImplicit false

/-- A frame on empty code stops at its first instruction, with its state as it entered. -/
theorem run_empty (ctx : CallContext) (s : Frame.State) (h : ctx.code.size = 0) :
    Frame.run ⟨0, ctx, s⟩ = .ok (.finished [] s) := by
  have hg : Frame.Running.getOp ⟨0, ctx, s⟩ = some (.halt .stop) := by
    simp [Frame.Running.getOp, ByteArray.getOp, h]
  unfold Frame.run
  simp only [sufficientFuel, Frame.runFueled, step, hg]
  rfl

/-- A target without code is not a delegation designator. -/
theorem callShape_of_noCode {block : BlockContext} {state : State} {tx : Jaune.Transaction}
    {t : Address} (hsg : block.rules.stateGas = none) (hto : tx.type.to? = some t)
    (hauth : tx.authorizationList = []) (hcode : (state.get t).code.size = 0)
    (hpre : ¬ block.rules.isPrecompile t) : CallShape block state tx t := by
  refine ⟨hsg, hto, hauth, ?_, hpre⟩
  simp [State.getCode, ForkRules.delegatedCodeAddress, getDelegatedCodeAddress, isValidDelegation,
    hcode, eoaDelegatedCodeLength]

/-! ## The plain transfer -/

/-- **A plain value transfer.** On a fork without state gas, for an admitted call transaction to
`t` (no authorization list) where `t` has no code, is not a precompile and is neither the sender
nor the coinbase, and the sender is not the coinbase: `Transaction.run` succeeds with gas used
`max intrinsic floor`; the sender's nonce goes up by one, its balance goes down by the gas used
at the effective price, the blob fee and the value, its code and storage stay; `t`'s balance goes
up by the value, its nonce and code stay; the coinbase's balance goes up by the gas used at the
priority fee, its nonce and code stay; every other account stays; an account's storage stays
unless the account is left empty; the receipt has status 1 and no logs.

Who discharges the hypotheses: `hadm` is admission (`admitted_facts`: nonce, balance against
the up-front cost and the value, fee caps, gas limit, chain id, recovered sender);
`hsg`, `hto`, `hauth`, `hpre` are the fork, the transaction's type and target and the fork's
precompile list; `hcode` is a read of `t`'s code; `hts`, `hsc`, `htc` compare three addresses. -/
theorem plain_transfer {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {t : Address}
    (hsg : block.rules.stateGas = none) (hto : tx.type.to? = some t)
    (hauth : tx.authorizationList = []) (hpre : ¬ block.rules.isPrecompile t)
    (hadm : Transaction.admit block state bout tx index = .ok a)
    (hcode : (state.get t).code.size = 0)
    (hts : t ≠ a.sender) (hsc : a.sender ≠ block.coinbase) (htc : t ≠ block.coinbase) :
    let gasUsed := max a.intrinsicGas a.calldataFloorGasCost
    ∃ r out', Transaction.run block state bout tx index = .ok (r, out') ∧
      r.gasSettlement.gasUsed = gasUsed ∧
      (r.state.get a.sender).nonce = tx.nonce + 1 ∧
      (r.state.get a.sender).balance.toNat =
        (state.get a.sender).balance.toNat - gasUsed * a.effectiveGasPrice - blobFee block tx - tx.value ∧
      (r.state.get a.sender).code = (state.get a.sender).code ∧
      (r.state.get a.sender).storage = (state.get a.sender).storage ∧
      (r.state.get t).balance = (state.get t).balance + tx.value.toU256 ∧
      (r.state.get t).nonce = (state.get t).nonce ∧
      (r.state.get t).code = (state.get t).code ∧
      (r.state.get block.coinbase).balance =
        (state.get block.coinbase).balance + (gasUsed * (a.effectiveGasPrice - block.baseFeePerGas)).toU256 ∧
      (r.state.get block.coinbase).nonce = (state.get block.coinbase).nonce ∧
      (r.state.get block.coinbase).code = (state.get block.coinbase).code ∧
      (∀ b, b ≠ a.sender → b ≠ t → b ≠ block.coinbase → r.state.get b = state.get b) ∧
      (∀ b, ¬ (r.state.get b).isEmpty → (r.state.get b).storage = (state.get b).storage) ∧
      r.receipt = makeReceipt tx none (bout.cumulativeGasUsed + gasUsed) [] ∧
      out'.cumulativeGasUsed = bout.cumulativeGasUsed + gasUsed ∧
      out'.blockGasUsed = bout.blockGasUsed + gasUsed ∧
      out'.blockLogs = bout.blockLogs := by
  intro gasUsed
  have hc := callShape_of_noCode hsg hto hauth hcode hpre
  obtain ⟨_, _, _, _, _, hig, _⟩ := admitted_facts hsg hadm
  have hrun : Frame.run ⟨0, context block state a tx t, entryState block state a tx t⟩ =
      .ok (.finished [] (entryState block state a tx t)) := run_empty _ _ hcode
  have hgas : (settleTransactionGas block.rules tx.gasLimit a.calldataFloorGasCost
      (entryState block state a tx t).machine.gasLeft 0
      (entryState block state a tx t).substate.refund.toNat 0).gasUsed = gasUsed := by
    rw [settle_gas_none hsg]
    show max (tx.gasLimit - (tx.gasLimit - a.intrinsicGas) -
      min ((tx.gasLimit - (tx.gasLimit - a.intrinsicGas)) / _) (0 : Int).toNat) _ = _
    simp only [Int.toNat_zero, Nat.min_zero, Nat.sub_zero]
    rw [Nat.sub_sub_self hig]
  obtain ⟨r, out', hrun', hgs, hn, hb, hsc', hss, htb, htn, htc', hcb, hcn, hcc, hoth, hst, hstt, hrec,
      hcum, hblk, hlogs⟩ :=
    run_writesOnlyStorage hc hadm hrun (Int.le_refl 0)
      ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩ hts hsc htc
  rw [hgas] at hb hcb hrec hcum hblk
  refine ⟨r, out', hrun', by rw [hgs]; exact hgas, hn, hb, hsc', hss, htb, htn, htc', hcb, hcn, hcc, hoth,
    ?_, hrec, hcum, hblk, by rw [hlogs]; simp [entryState]⟩
  intro b hbe
  by_cases hbt : b = t
  · rw [hbt] at hbe ⊢
    rw [hstt hbe]
    rcases entry_target (t := t) hsg hadm hts with h | ⟨_, h⟩
    · rw [h, Account.clearIfEmpty_storage, ite_eq_right_of_eq_false _ _ (eq_false ?_)]
      intro hX
      exact hbe ((isEmpty_iff_fields
        (y := { state.get t with balance := (state.get t).balance + tx.value.toU256 }) htb htn htc').mpr hX)
    · rw [h]
  · exact hst b hbt hbe

/-! ## The gas of a transfer with no call data -/

/-- Every fork Jaune models but Amsterdam charges 21,000 base gas per transaction. -/
theorem txBase (f : Fork) (h : f ≠ .amsterdam) : f.ruleSet.gas.txBase = 21000 := by
  cases f <;> first | rfl | exact absurd rfl h

/-- The intrinsic gas and call data floor of a call with no call data, no access list and no
authorization list, without state gas: the base gas, and the base gas again as the floor where
the floor applies (Prague on). -/
theorem intrinsicGas_bare {rules : ForkRules} {tx : Jaune.Transaction} {t : Address}
    (hsg : rules.stateGas = none) (hto : tx.type.to? = some t) (hdata : tx.data = [])
    (hal : tx.accessList = []) (hauth : tx.authorizationList = []) :
    Transaction.intrinsicGas rules tx 0 =
      (rules.gas.txBase, if rules.transactionRules.calldataFloor then rules.gas.txBase else 0) := by
  unfold Transaction.accessList at hal
  unfold Transaction.authorizationList at hauth
  cases htype : tx.type <;> rw [htype] at hal hauth hto <;>
    simp_all [Transaction.intrinsicGas, TransactionType.accessList, TransactionType.to?]

/-- **A plain transfer with no call data and no access list uses 21,000 gas**, on every fork
Jaune models but Amsterdam. Combined with `plain_transfer`: the sender pays
`21,000 × effectiveGasPrice` (and the blob fee) and the value, the coinbase gets
`21,000 × (effectiveGasPrice − baseFee)`. -/
theorem plain_gasUsed {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {t : Address}
    (hfork : block.fork ≠ .amsterdam) (hto : tx.type.to? = some t) (hdata : tx.data = [])
    (hal : tx.accessList = []) (hauth : tx.authorizationList = [])
    (hadm : Transaction.admit block state bout tx index = .ok a) :
    max a.intrinsicGas a.calldataFloorGasCost = 21000 := by
  have hsg : block.rules.stateGas = none := stateGas_none _ hfork
  have hig := (admitted_facts hsg hadm).2.2.2.2.1
  rw [intrinsicGas_bare hsg hto hdata hal hauth] at hig
  have hb : block.rules.gas.txBase = 21000 := txBase _ hfork
  simp only [Prod.mk.injEq] at hig
  obtain ⟨h1, h2⟩ := hig
  rw [← h1, ← h2, hb]
  split <;> rfl


#assert_std_axioms run_empty callShape_of_noCode plain_transfer intrinsicGas_bare plain_gasUsed

/-! ## The hypotheses are satisfiable

A plain transfer of 1 ether, signed with anvil's first development key (public, chain 31337),
EIP-1559, nonce 0, gas limit 21,000, a 2 gwei fee cap and a 1 gwei priority fee, to anvil's
second account, which holds nothing. -/

def plainRecipient : Address := 0x70997970c51812dc3a010c7d01b50e0d17dc79c8

def plainTx : Jaune.Transaction :=
  { nonce := 0, gasLimit := 21000, value := 10 ^ 18, data := [], v := 0
    r := hexBytes "74128fd7d42631897474d93692787a2e56b813754468caaca4993c641c986a37"
    s := hexBytes "6d5a3b027177cc2841199b70400fece0a29ac5eabee2fa9cbf9b6aa213716c48"
    type := .eip1559 31337 1000000000 2000000000 (some plainRecipient) [] }

def plainState : State := (∅ : State).set sampleSender ⟨0, (10 ^ 19 : Nat).toU256, .empty, .empty⟩

example : sampleBlock.rules.stateGas = none ∧ plainTx.type.to? = some plainRecipient ∧
    plainTx.authorizationList = [] ∧ ¬ sampleBlock.rules.isPrecompile plainRecipient ∧
    (plainState.get plainRecipient).code.size = 0 ∧ plainRecipient ≠ sampleCoinbase ∧
    sampleBlock.fork ≠ .amsterdam ∧ plainTx.data = [] ∧ plainTx.accessList = [] := by
  have hget : plainState.get plainRecipient = .nil := by
    rw [plainState, State.get_set_ne _ (by decide)]; rfl
  refine ⟨rfl, rfl, rfl, by decide, by rw [hget]; rfl, by decide, by decide, rfl, rfl⟩

-- Admission, the recovered sender's distinctness, and the run read against `plain_transfer`
-- and `plain_gasUsed`: 21,000 gas, the sender pays 21,000 × 1.875 gwei and the ether, the
-- recipient (absent before) holds the ether, the coinbase gets 21,000 × 1 gwei.
#guard match Transaction.admit sampleBlock plainState BlockOutput.init plainTx 0,
    Transaction.run sampleBlock plainState BlockOutput.init plainTx 0 with
  | .ok a, .ok (r, out) =>
    a.sender == sampleSender && a.sender != plainRecipient && a.sender != sampleCoinbase &&
    r.gasSettlement.gasUsed == 21000 &&
    (r.state.get sampleSender).balance.toNat == 10 ^ 19 - 21000 * 1875000000 - 10 ^ 18 &&
    (r.state.get sampleSender).nonce == 1 &&
    (r.state.get plainRecipient).balance.toNat == 10 ^ 18 &&
    (r.state.get sampleCoinbase).balance.toNat == 21000 * 1000000000 &&
    r.receipt.2.status && r.receipt.2.logs.isEmpty && out.cumulativeGasUsed == 21000
  | _, _ => false

end Dreggference.Evm.TxPlain
