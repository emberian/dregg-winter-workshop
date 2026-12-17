-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9Gas
import Dreggference.Evm.TxEnvelope
import Dreggference.Evm.SymWorld
import Dsig.Tactics.StdAxioms

/-!
# A transaction that calls WETH9's `transfer`, as Jaune's `Transaction.run`

`Weth9.transfer_of_gas` is about one frame: WETH9's `transfer` at its first instruction returns
`1`, writes the two balance slots and uses exactly `8,662 + pA + pB` gas (`pA`, `pB` the first
read of each slot: 2,100 cold, 100 warm). `TxEnvelope` says what `Transaction.run` does around
the top-level frame, and `SymWorld` that a lifted frame writes only its recipient's storage.

`transfer_tx`: on every fork with EIP-2929 access, one gas dimension, net-metered `SSTORE` and the
stipend sentry (Berlin through BPO2: `priced_of_fork`), for every block, state and admitted
transaction (no authorization list) whose target holds the deployed WETH9 bytes and whose call
data is `transfer`'s selector and 64 argument bytes, with the circuit words of
`transfer_of_gas` describing the call (`hP` and the word facts), `Transaction.run` succeeds and

* uses `max (intrinsic + 8,662 + pA + pB) floor` gas, `pA`, `pB` cold unless the access list
  names the slots;
* writes the token's two balance slots and nothing else of the token's storage;
* leaves the sender with nonce + 1 and balance less the gas used at the effective price, the blob
  fee and the value; the coinbase with the gas used at the priority fee more; the token with the
  value more; every other account as it was;
* writes a receipt with status 1 and the frame's logs.

The frame's hypotheses that `transfer_of_gas` takes (not static, empty stack and memory, the
token's storage as at the transaction's start, which slots are warm, the gas) are conclusions
here (`TxEnvelope.entry_*`), not assumptions.

`transfer_tx_gasUsed`: with 68 bytes of call data, gas used is `intrinsic + 8,662 + pA + pB`:
Prague's call data floor is below it. For the transaction anvil recorded
(`dreggference/fixtures/evm/weth9-transfer-anvil.json`): no access list, so `pA = pB = 2,100`,
intrinsic gas 21,632, gas used 34,494 = 21,632 + 12,862, as the receipt says.
-/

namespace Dreggference.Evm.Weth9TxRun
open Jaune Dreggference.Evm.Sym Dreggference.Evm.Weth9 Dreggference.Evm.TxEnvelope
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256
set_option autoImplicit false

/-! ## Rules -/

/-- Berlin through BPO2 price storage by EIP-2929 in one gas dimension, net-meter `SSTORE` and
keep the stipend sentry. -/
theorem priced_of_fork (f : Fork)
    (h : f ∈ [.berlin, .london, .arrowGlacier, .grayGlacier, .paris, .shanghai, .cancun, .prague,
      .osaka, .bpo1, .bpo2]) :
    Priced f.ruleSet ∧ f.ruleSet.sstore.netMetering = true ∧ f.ruleSet.sstore.stipendSentry = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-! ## The call data floor -/

theorem tokens_le (l : Bytes) (acc : Nat) :
    l.foldl (fun acc x => acc + (if x = 0 then 1 else 4)) acc ≤ acc + 4 * l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.length_cons]
    have := ih (acc + if x = 0 then 1 else 4)
    have hc : (if x = 0 then 1 else 4) ≤ 4 := by split <;> omega
    omega

/-- Without state gas the call data floor is at most the base gas and four floor tokens per byte,
and the intrinsic gas at least the base gas, for a call. -/
theorem floor_le {rules : ForkRules} {tx : Jaune.Transaction} {t : Address}
    (hsg : rules.stateGas = none) (hto : tx.type.to? = some t) :
    (Transaction.intrinsicGas rules tx 0).2 ≤ rules.gas.txBase + 4 * tx.data.length * rules.gas.floorTokenCost ∧
    rules.gas.txBase ≤ (Transaction.intrinsicGas rules tx 0).1 := by
  have ht := tokens_le tx.data 0
  constructor
  · simp only [Transaction.intrinsicGas, hsg, Nat.add_zero]
    split
    · have := Nat.mul_le_mul_right rules.gas.floorTokenCost ht
      simp only [Nat.zero_add] at this
      omega
    · omega
  · simp only [Transaction.intrinsicGas, hsg, hto]
    omega

theorem floorTokenCost_of_fork (f : Fork) (h : f ≠ .amsterdam) : f.ruleSet.gas.floorTokenCost = 10 := by
  cases f <;> first | rfl | exact absurd rfl h

/-! ## The transaction -/

theorem code_size_ne : code.size ≠ 0 := by decide +kernel

/-- WETH9's deployed bytes are not an EIP-7702 delegation designator: they start with `0x60`. -/
theorem code_not_delegation : ¬ isValidDelegation code := by
  intro h
  have h2 := h.2
  revert h2
  decide +kernel

/-- **A transaction calling WETH9's `transfer`.** On a fork with EIP-2929 access, one gas
dimension, net-metered `SSTORE` and the stipend sentry, for an admitted transaction with no
authorization list to `token`, which holds WETH9's deployed bytes and is neither the sender nor
the coinbase (the sender not the coinbase), whose call data is `transfer`'s selector and 64
bytes, and whose call `transfer_of_gas`'s words describe (`pub`, `hP`, the call words, the two
balances read, the two keys distinct, written to other nonzero values; the gas of the frame at
least `8,662 + pA + pB`): `Transaction.run` succeeds, uses `max (intrinsic + 8,662 + pA + pB)
floor` gas, writes the token's two balance slots, moves the sender's, the coinbase's and the
token's balances as `TxEnvelope.run_writesOnlyStorage` says, and writes a receipt with status 1.

Who discharges the hypotheses: `hadm` is admission (`admitted_facts`, `admit_eip1559`); `hpr`,
`hnet`, `hsen` the fork (`priced_of_fork`); `hcode` a read of the token's code; `hcd` the
transaction's data; `hP`, `hvs` and the word facts the transfer circuit (`Weth9Tx.txCircuit`), the
read facts `hreadA`, `hreadB` a read of the token's storage at the transaction's start; `hpA`,
`hpB` the access list; `hgas` the gas limit against the intrinsic gas. -/
theorem transfer_tx {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {token : Address}
    (hsg : block.rules.stateGas = none) (hto : tx.type.to? = some token)
    (hauth : tx.authorizationList = []) (hpre : ¬ block.rules.isPrecompile token)
    (hadm : Transaction.admit block state bout tx index = .ok a)
    (hpr : Priced block.rules) (hnet : block.rules.sstore.netMetering = true)
    (hsen : block.rules.sstore.stipendSentry = true)
    (hcode : (state.get token).code = code) (args : Bytes) (hargs : args.length = 64)
    (hcd : tx.data = [0xa9, 0x05, 0x9c, 0xbb] ++ args)
    (hts : token ≠ a.sender) (hsc : a.sender ≠ block.coinbase) (htc : token ≠ block.coinbase)
    {w : Nat → BitVec 64} (pub : List WWord) (hlen : pub.length = transferSpec.size)
    (vs : List (BitVec 64)) (hvs : pub.map (·.val w) = vs)
    (hP : ∀ env, PathHyp w env transferSpec pub → PathConcl w env transferSpec pub)
    (hvalue : pubNat vs 0 = tx.value.toU256.toNat)
    (hcaller : pubNat vs 1 = a.sender.toU256.toNat)
    (hwad : pubNat vs 2 = (Bytes.toU256 (tx.data.sliceD 36 32 0)).toNat)
    (hto' : pubNat vs 3 = (Bytes.toU256 (tx.data.sliceD 4 32 0)).toNat)
    (hreadA : ((state.get token).storage.get (Nat.toU256 (pubNat vs 4))).toNat = pubNat vs 6)
    (hreadB : ((state.get token).storage.get (Nat.toU256 (pubNat vs 5))).toNat = pubNat vs 7)
    (hkeys : Nat.toU256 (pubNat vs 5) ≠ Nat.toU256 (pubNat vs 4))
    (hw8 : pubNat vs 8 = pubNat vs 4) (hw10 : pubNat vs 10 = pubNat vs 5)
    (hcA : pubNat vs 6 ≠ 0) (hcB : pubNat vs 7 ≠ 0)
    (hnA : pubNat vs 9 ≠ pubNat vs 6) (hnB : pubNat vs 11 ≠ pubNat vs 7)
    (hvA : pubNat vs 9 ≠ 0) (hvB : pubNat vs 11 ≠ 0) (pA pB : Nat)
    (hpA : (if (token, Nat.toU256 (pubNat vs 4)) ∈ warmKeys tx then 100 else 2100) = pA)
    (hpB : (if (token, Nat.toU256 (pubNat vs 5)) ∈ warmKeys tx then 100 else 2100) = pB)
    (hgas : 8662 + pA + pB ≤ tx.gasLimit - a.intrinsicGas) :
    let gasUsed := max (a.intrinsicGas + (8662 + pA + pB)) a.calldataFloorGasCost
    ∃ r out', Transaction.run block state bout tx index = .ok (r, out') ∧
      r.gasSettlement.gasUsed = gasUsed ∧
      (¬ (r.state.get token).isEmpty ∧ ∀ k, (r.state.get token).storage.get k =
        applyPairs [(Nat.toU256 (pubNat vs 8), Nat.toU256 (pubNat vs 9)),
          (Nat.toU256 (pubNat vs 10), Nat.toU256 (pubNat vs 11))]
          (fun k => (state.get token).storage.get k) k) ∧
      (r.state.get a.sender).nonce = tx.nonce + 1 ∧
      (r.state.get a.sender).balance.toNat =
        (state.get a.sender).balance.toNat - gasUsed * a.effectiveGasPrice - blobFee block tx - tx.value ∧
      (r.state.get block.coinbase).balance =
        (state.get block.coinbase).balance + (gasUsed * (a.effectiveGasPrice - block.baseFeePerGas)).toU256 ∧
      (r.state.get token).balance = (state.get token).balance + tx.value.toU256 ∧
      (∀ b, b ≠ a.sender → b ≠ token → b ≠ block.coinbase → r.state.get b = state.get b) ∧
      r.receipt.2.status = true := by
  intro gasUsed
  have hcodeNe : (state.get token).code.size ≠ 0 := by rw [hcode]; exact code_size_ne
  have hdel : block.rules.delegatedCodeAddress (state.getCode token) = none := by
    simp only [State.getCode, hcode, ForkRules.delegatedCodeAddress]
    split
    · unfold getDelegatedCodeAddress
      rw [ite_eq_right_of_eq_false _ _ (eq_false code_not_delegation)]
    · rfl
  have hc : CallShape block state tx token := ⟨hsg, hto, hauth, hdel, hpre⟩
  obtain ⟨_, _, _, _, _, hig, _⟩ := admitted_facts hsg hadm
  -- The frame's hypotheses, from the entry.
  have hstore : storeOf (context block state a tx token) (entryState block state a tx token) =
      fun k => (state.get token).storage.get k := by
    funext k
    show ((entryState block state a tx token).world.state.get token).storage.get k = _
    rw [entry_target_storage hsg hadm hts hcodeNe]
  have horig : ∀ k, origOf (context block state a tx token) (entryState block state a tx token) k =
      storeOf (context block state a tx token) (entryState block state a tx token) k := by
    intro k
    rw [hstore]
    exact entry_originalStorage k
  have hwarm : ∀ k, (gaugeOf (context block state a tx token) (entryState block state a tx token)).warm k =
      decide ((token, k) ∈ warmKeys tx) := fun _ => rfl
  obtain ⟨e', hres, hst, hgl, hrf⟩ := transfer_of_gas pub hlen vs hvs hP (context block state a tx token)
    (by show state.getCode token = code; exact hcode) args hargs hcd (entryState block state a tx token)
    rfl rfl hvalue hcaller hwad hto' (by rw [hstore]; exact hreadA) (by rw [hstore]; exact hreadB)
    hpr hnet hsen rfl hkeys hw8 hw10 (horig _) (horig _) hcA hcB hnA hnB hvA hvB pA pB
    (by rw [hwarm]; simpa using hpA) (by rw [hwarm]; simpa using hpB) hgas
  obtain ⟨E, hrun, hE⟩ := Res.of_finished hres
  have hw : WritesOnlyStorage token (entryState block state a tx token) E := by
    have h1 := transfer_run (context block state a tx token) (by show state.getCode token = code; exact hcode)
      args hargs hcd (entryState block state a tx token) rfl rfl
    rw [h1] at hres
    have h2 := Tree.run_finished_writesOnlyStorage _ _ _ _ _ hres (Tree.callFree_of_closed transfer_lift.2)
    rw [← hE] at h2
    exact writesOnlyStorage_strip.mp (writesOnlyStorage_strip_left.mp h2)
  have hEgas : E.machine.gasLeft = (tx.gasLimit - a.intrinsicGas) - (8662 + pA + pB) := by
    rw [← hE] at hgl; exact hgl
  have hErf : E.substate.refund = 0 := by rw [← hE] at hrf; exact hrf
  obtain ⟨r, out', hrun', hgs, hn, hb, _, _, htb, _, htcd, hcb, _, _, hoth, _, hstt, hrec, _⟩ :=
    run_writesOnlyStorage hc hadm hrun (hErf ▸ Int.le_refl 0) hw hts hsc htc
  have hgasU : (settleTransactionGas block.rules tx.gasLimit a.calldataFloorGasCost E.machine.gasLeft 0
      E.substate.refund.toNat 0).gasUsed = gasUsed := by
    rw [settle_gas_none hsg, hEgas, hErf]
    show max (tx.gasLimit - (tx.gasLimit - a.intrinsicGas - (8662 + pA + pB)) -
      min ((tx.gasLimit - (tx.gasLimit - a.intrinsicGas - (8662 + pA + pB))) / _) (0 : Int).toNat) _ = _
    simp only [Int.toNat_zero, Nat.min_zero, Nat.sub_zero]
    congr 1
    omega
  rw [hgasU] at hb hcb
  have htok : ¬ (r.state.get token).isEmpty := fun he => hcodeNe (htcd ▸ he.1)
  refine ⟨r, out', hrun', by rw [hgs]; exact hgasU, ⟨htok, fun k => ?_⟩, hn, hb, hcb, htb, hoth, by rw [hrec]; rfl⟩
  rw [hstt htok]
  show storeOf (context block state a tx token) E k = _
  rw [show storeOf (context block state a tx token) E = storeOf (context block state a tx token) e' by
    rw [← hE]; rfl, hst, hstore]


/-- **The gas of a `transfer` transaction.** With 68 bytes of call data on every fork but
Amsterdam, the call data floor is below the gas the call uses, so `transfer_tx`'s gas used is
`intrinsic + 8,662 + pA + pB`: 34,494 = 21,632 + 8,662 + 2,100 + 2,100 for the anvil transaction
(no access list, so both reads are cold). -/
theorem transfer_gasUsed {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted} {token : Address}
    (hfork : block.fork ≠ .amsterdam) (hto : tx.type.to? = some token) (hlen : tx.data.length = 68)
    (hadm : Transaction.admit block state bout tx index = .ok a) (pA pB : Nat) :
    max (a.intrinsicGas + (8662 + pA + pB)) a.calldataFloorGasCost = a.intrinsicGas + (8662 + pA + pB) := by
  have hsg : block.rules.stateGas = none := stateGas_none _ hfork
  have hig := (admitted_facts hsg hadm).2.2.2.2.1
  obtain ⟨hfl, hbase⟩ := floor_le (rules := block.rules) hsg hto
  have hft : block.rules.gas.floorTokenCost = 10 := floorTokenCost_of_fork _ hfork
  rw [hig, hlen, hft] at hfl
  rw [hig] at hbase
  simp only at hfl hbase
  omega

#assert_std_axioms priced_of_fork floor_le code_size_ne code_not_delegation transfer_tx transfer_gasUsed

/-! ## The anvil transaction, run

The anvil node of `dreggference/fixtures/evm/weth9-transfer-anvil.json`: WETH9's deployed bytes
at the mainnet address with the two balance slots of the fixture (5 and 1 ether), the transfer
of 1.5 ether from anvil's first account to its second, signed with anvil's public development
key (`TxEnvelope.sampleTx`: EIP-1559, gas limit 34,494, no access list). Jaune's run agrees with
the recorded receipt and with `transfer_tx` and `transfer_gasUsed`: gas used 34,494 = 21,632 +
12,862, status 1, the slots after as the fixture's post state (3.5 and 2.5 ether), the sender
charged 34,494 gas at the effective price. -/

def anvilSlotA : U256 := (0xc651ee22c6951bb8b5bd29e8210fb394645a94315fe10eff2cc73de1aa75c137 : Nat).toU256
def anvilSlotB : U256 := (0x9c35da83f88043b3115f30d93beacec49ca14b6238430bdff196a249c29baa80 : Nat).toU256

def anvilState : State :=
  ((∅ : State).set sampleSender ⟨0, (10 ^ 19 : Nat).toU256, .empty, .empty⟩).set sampleToken
    ⟨1, 0, (((.empty : Storage)).set anvilSlotA (0x4563918244f40000 : Nat).toU256).set anvilSlotB
      (0xde0b6b3a7640000 : Nat).toU256, code⟩

#guard match Transaction.admit sampleBlock anvilState BlockOutput.init sampleTx 0,
    Transaction.run sampleBlock anvilState BlockOutput.init sampleTx 0 with
  | .ok a, .ok (r, _) =>
    a.intrinsicGas == 21632 && r.gasSettlement.gasUsed == 34494 && r.receipt.2.status &&
    (r.state.get sampleToken).storage.get anvilSlotA == (0x30927f74c9de0000 : Nat).toU256 &&
    (r.state.get sampleToken).storage.get anvilSlotB == (0x22b1c8c1227a0000 : Nat).toU256 &&
    (r.state.get sampleSender).balance.toNat == 10 ^ 19 - 34494 * 1875000000 &&
    (r.state.get sampleCoinbase).balance.toNat == 34494 * 1000000000 &&
    r.receipt.2.logs.length == 1
  | _, _ => false

end Dreggference.Evm.Weth9TxRun
