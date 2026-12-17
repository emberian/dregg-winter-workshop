-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9Prove
import Dreggference.Evm.Weth9Trie
import Dreggference.Evm.TrieCall
import Dreggference.Evm.Weth9Tx
import Dreggference.Evm.Weth9BlockCircuit
import Dreggference.Finality.Trie
import PanZk.Pool.PoolSpendSlabEmit
import Lean.Data.Json

/-!
# `emit-evm-weth9`: the WETH9 transfer circuit and one statement for it

`lake exe emit-evm-weth9 <fixture.json> <outDir>` writes

* `weth9_transfer.wprg`: `transferCircuit` (`Weth9Prove`) as `WPRG` rows; its words `0 ..< 52`
  are the public words, in the order `transfer_proved` reads them;
* `weth9_transfer.pub`: the 52 public words (little-endian `u64`s) for the transfer recorded in
  the fixture (`dreggference/fixtures/evm/weth9-transfer-anvil.json`): the call value, caller and
  call data words of the transaction, the two balance keys and the two balances before it,
  the two keys and balances after it, and the returned word, each value computed by evaluating
  the path's expressions (`Expr.eval`) on the transaction and the pre-state storage.

Before writing, it checks the published storage words against the fixture's Merkle-Patricia
proofs with `Dreggference.Finality.Trie.lookup`: each read word at its key under the pre-state
storage root, and each written word at its key under the post-state storage root. This check
is outside the circuit.

It also writes `weth9_storage_deep.*`: the sender's write under six full branches
(`Weth9Trie.updDeep`, mainnet depth) over deterministic stub digests, to measure state access at
mainnet depth, and `weth9_account_deep.*`: the token's account under seven full branches of the
state trie (`Weth9Trie.acctDeep`), its storage root moving from the deep write's root before to
its root after; `weth9_storage_deep.slcl` and `weth9_account_deep.slcl` are those two circuits with
every Keccak permutation a coprocessor call (`TrieCall.emitCalls`), each with a `.run` file: its
inputs (the public and private input words above) and its definitions in order, from which a
prover computes the witness. `weth9_transfer.slcl` and `weth9_storage_<a|b>.slcl` (with their
`.run` files) are the transfer circuit and the two fixture writes in the same form
(`Weth9.transferCalls`, `transfer_proved_calls`). And for each of the transfer's two storage writes in order (`Weth9Trie.updA`, then
`updB`), `weth9_storage_<a|b>.wprg` (`TrieCircuit.updateCircuit`; words `0 ..< 16` public,
then 64 private stub-digest words), `.pub` (the storage root before and after the write, the
balance before and after) and `.sec` (the stub digests). The words are computed from the trie
holding the token's whole storage, built with `Node.store` from the pre-state balances; the
emitter checks that trie's root is the fixture's pre-state storage root and that the root after
both writes is its post-state storage root.

Last, the whole transfer as one circuit (`Weth9Tx.fixTx`, statement `Weth9Tx.fixTx_root`):
`weth9_tx.slcl` and `.run`, with `.pub` (state root before and after, the four call words, the call's gas)
and `.sec` (the execution's other 36 words, the storage roots before, between and after the two
writes, the sixteen child digests of each level of write A's path and of write B's, and the
account's stub digests), the account under two full
branches over deterministic stub digests (the fixture has no account proof). The same circuit at
mainnet depth (`Weth9Tx.deepTx`) is measured.

The eight transfers of `weth9_tx_chain.in` (below) as one circuit (`Weth9BlockCircuit.blockCircuit`, statement
`Weth9BlockCircuit.block_chain`): `weth9_block.slcl` and `.run`, with `.pub` (the two state roots,
the two holders' addresses, each transfer's value and amount) and `.sec` (in the order of
`Weth9BlockCircuit`'s module doc); the emitter checks its state roots are the first and last of
the eight transfers in sequence and prints its cost beside eight `fixTx`, and at mainnet depth
beside eight `deepTx`.

For the recursive cycle (`Weth9Cycle`): `weth9_tx_step.wprg`, the rows of `fixTx` with its input
words declared and the state root out at word 4, and `weth9_tx_chain.in`, the input words of
eight transfers of half an ether in sequence from the fixture's pre-state (the public words,
then the private inputs, per transfer). With a third argument `<bigDir>` it writes there
`weth9_deep_step.wprg` and `weth9_deep_chain.in`: `deepTx` and four transfers in sequence on a
storage trie with both balances under six full branches (about 23 MB, not kept in git).
-/

namespace Dreggference.Evm.Weth9Emit
open Lean Jaune Dreggference.Evm.Sym Dreggference.Evm.Weth9
open Dreggference.Finality

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def strip0x (s : String) : String := if s.startsWith "0x" then String.ofList (s.toList.drop 2) else s

def hexNat (s : String) : Except String Nat :=
  (strip0x s).toList.foldlM (fun acc c => match hexDigit c with
    | some d => .ok (acc * 16 + d)
    | none => .error s!"not hex: {s}") 0

def hexBytes (s : String) : Except String (List UInt8) := do
  let cs := (strip0x s).toList
  if cs.length % 2 ≠ 0 then throw s!"odd hex length: {s}"
  let rec go : List Char → Except String (List UInt8)
    | a :: b :: rest => do
      let some x := hexDigit a | throw s!"not hex: {s}"
      let some y := hexDigit b | throw s!"not hex: {s}"
      return UInt8.ofNat (16 * x + y) :: (← go rest)
    | _ => pure []
  go cs

def getStr (j : Json) (path : List String) : Except String String := do
  let v ← path.foldlM (fun j k => j.getObjVal? k) j
  v.getStr?

def getArr (j : Json) (path : List String) : Except String (Array Json) := do
  let v ← path.foldlM (fun j k => j.getObjVal? k) j
  v.getArr?

/-- Thirty-two big-endian bytes of a natural below `2 ^ 256`. -/
def be32 (n : Nat) : List UInt8 := (List.range 32).reverse.map fun i => UInt8.ofNat (n / 256 ^ i)

def limbs (n : Nat) : List UInt64 := (List.range 4).map fun i => UInt64.ofNat (n / 2 ^ (64 * i))

/-- A fixture storage proof: slot, value, proof nodes. -/
structure SlotProof where
  slot : Nat
  value : Nat
  nodes : List (List UInt8)

def slotProofs (j : Json) (which : String) : Except String (List SlotProof) := do
  let arr ← getArr j [which, "storageProof"]
  arr.toList.mapM fun e => do
    let slot ← hexNat (← getStr e ["key"])
    let value ← hexNat (← getStr e ["value"])
    let nodes ← (← e.getObjValAs? (Array String) "proof").toList.mapM hexBytes
    return ⟨slot, value, nodes⟩

/-- The value an authenticated storage proof gives at `slot`, or an error. -/
def openSlot (root : Nat) (ps : List SlotProof) (slot : Nat) : Except String Nat := do
  let some p := ps.find? (·.slot = slot) | throw s!"no proof for slot {slot}"
  match Trie.lookup root (Trie.hash (be32 slot)) p.nodes with
  | some (some raw) =>
    let some body := Trie.blob raw | throw "leaf value is not one RLP string"
    return Osaka.big body
  | some none => return 0
  | none => throw s!"storage proof for slot {slot} does not check under root {root}"

/-- The gas a transaction pays for its call data: 4 per zero byte, 16 per other byte. -/
def calldataGas (data : List UInt8) : Nat := data.foldl (fun n b => n + if b = 0 then 4 else 16) 0

/-- The input words of one transfer of `amount` between the fixture's caller and recipient on
the storage trie `t` holding their balances `balA` and `balB`, for a transaction circuit with
storage shape `shape` and account update `AU`: the 28 public words then the private inputs, in
`Weth9Tx.txBody`'s order; and the trie and balances after. `ctx` is the call without its
amount; `input` the recorded call data, whose selector and recipient are kept. The call starts
with `Weth9Tx.transferGas`, the gas a transaction whose limit is its intrinsic gas plus the
call's leaves it (as a node's estimate sets the limit). -/
def txInputs (ctx : CallContext) (input : List UInt8) (AU : TrieCircuit.AcctUpdate)
    (shape : List (List Bool)) (amount : Nat) (t : StateTrie.Node) (balA balB : Nat) :
    Except String (List UInt64 × StateTrie.Node × Nat × Nat) := do
  let store : U256 → U256 := fun k =>
    Nat.toU256 (if k.toNat = StateTrie.slotA then balA else if k.toNat = StateTrie.slotB then balB else 0)
  let env : Env := { ctx := { ctx with calldata := input.take 36 ++ be32 amount }, store }
  let P := transferSpec
  let ev : Sym.Expr → Nat := fun e => (e.eval env).toNat
  let keys := P.plan.loads.map ev
  let words : List Nat :=
    P.plan.base.map ev ++ keys ++ keys.map (fun k => (store (Nat.toU256 k)).toNat) ++ P.outs.map ev
  let writes : List (Nat × Nat) := (transferPath.2.writes).map fun (k, v) => (ev k, ev v)
  let some (_, vA') := writes.find? (·.1 = StateTrie.slotA) | throw "the path does not write the sender's slot"
  let some (_, vB') := writes.find? (·.1 = StateTrie.slotB) | throw "the path does not write the recipient's slot"
  let some t1 := t.store (StateTrie.slotKey StateTrie.slotA) vA' | throw "write A does not apply"
  let some t2 := t1.store (StateTrie.slotKey StateTrie.slotB) vB' | throw "write B does not apply"
  let execLimbs := words.flatMap limbs
  let (tp, ts) := Weth9Trie.acctWitness AU (StateTrie.rootOf t) (StateTrie.rootOf t2)
  return (tp.take 8 ++ execLimbs.take 16 ++ limbs Weth9Tx.transferGas ++ execLimbs.drop 16 ++
    Weth9Trie.leWords (StateTrie.rootOf t) ++
    Weth9Trie.leWords (StateTrie.rootOf t1) ++ Weth9Trie.leWords (StateTrie.rootOf t2) ++
    Weth9Trie.kidWords t (StateTrie.slotKey StateTrie.slotA) shape ++
    Weth9Trie.kidWords t1 (StateTrie.slotKey StateTrie.slotB) shape ++ ts, t2, vA', vB')

/-- `n` transfers of `amount` in sequence from the trie `t`: the input words of each. -/
def txChain (ctx : CallContext) (input : List UInt8) (AU : TrieCircuit.AcctUpdate)
    (shape : List (List Bool)) (amount : Nat) :
    Nat → StateTrie.Node → Nat → Nat → Except String (List (List UInt64))
  | 0, _, _, _ => pure []
  | n + 1, t, balA, balB => do
    let (ws, t', a', b') ← txInputs ctx input AU shape amount t balA balB
    return ws :: (← txChain ctx input AU shape amount n t' a' b')

def run (fixture outDir : String) (bigDir : Option String) : ExceptT String IO Unit := do
  let text ← IO.FS.readFile fixture
  let j ← liftExcept (Json.parse text)
  let input ← liftExcept (hexBytes (← liftExcept (getStr j ["tx", "input"])))
  let fromBytes ← liftExcept (hexBytes (← liftExcept (getStr j ["tx", "from"])))
  let tokenBytes ← liftExcept (hexBytes (← liftExcept (getStr j ["token"])))
  let value ← liftExcept (hexNat (← liftExcept (getStr j ["tx", "value"])))
  let some caller := Bytes.toAddress? fromBytes | throw "sender is not 20 bytes"
  let some token := Bytes.toAddress? tokenBytes | throw "token is not 20 bytes"
  let preRoot ← liftExcept (hexNat (← liftExcept (getStr j ["pre", "storageHash"])))
  let postRoot ← liftExcept (hexNat (← liftExcept (getStr j ["post", "storageHash"])))
  let pre ← liftExcept (slotProofs j "pre")
  let post ← liftExcept (slotProofs j "post")
  -- The pre-state storage the path reads, opened under the pre-state root.
  let mut preVals : List (Nat × Nat) := []
  for p in pre do
    preVals := preVals ++ [(p.slot, ← liftExcept (openSlot preRoot pre p.slot))]
  let store : U256 → U256 := fun k =>
    Nat.toU256 (((preVals.find? (·.1 = k.toNat)).map (·.2)).getD 0)
  let ctx : CallContext :=
    { (default : CallContext) with
      caller := caller, recipient := token, value := Nat.toU256 value, calldata := input,
      code := code }
  let env : Env := { ctx, store }
  let P := transferSpec
  let ev : Sym.Expr → Nat := fun e => (e.eval env).toNat
  let keys := P.plan.loads.map ev
  for k in keys do
    unless preVals.any (·.1 = k) do throw s!"the path reads slot {k}, which the fixture does not prove"
  let words : List Nat :=
    P.plan.base.map ev ++ keys ++ keys.map (fun k => (store (Nat.toU256 k)).toNat) ++ P.outs.map ev
  -- The written words, opened under the post-state root.
  let writes : List (Nat × Nat) := (transferPath.2.writes).map fun (k, v) => (ev k, ev v)
  for (k, _) in writes do
    let final := ((writes.reverse.find? (·.1 = k)).map (·.2)).getD 0
    let opened ← liftExcept (openSlot postRoot post k)
    unless opened = final do
      throw s!"post-state root holds {opened} at slot {k}; the path writes {final}"
  unless words.length * 4 = P.size do throw "public word count does not match the circuit"
  IO.FS.createDirAll outDir
  IO.FS.writeBinFile s!"{outDir}/weth9_transfer.wprg"
    (PanZk.Pool.PoolSpend.encodeSlabCircuitWprg transferCircuit P.size 0 0)
  let pubBytes := (words.flatMap limbs).foldl (fun b (x : UInt64) =>
    (List.range 8).foldl (fun b i => b.push (UInt8.ofNat (x.toNat / 256 ^ i))) b) ByteArray.empty
  IO.FS.writeBinFile s!"{outDir}/weth9_transfer.pub" pubBytes
  IO.println s!"public words {words.length * 4}, circuit words {transferCircuit.numWords}, rows {transferCircuit.andRows.length}"
  TrieCall.emitCalls outDir "weth9_transfer" transferCircuit P.size
  IO.println s!"pre-state root {preRoot} opens {preVals}; post-state root {postRoot} opens the writes {writes}"
  -- The storage writes as update circuits, from the trie holding the whole storage.
  let some t0 := preVals.foldlM (fun t (k, v) => t.store (StateTrie.slotKey k) v) StateTrie.Node.empty
    | throw "the pre-state balances do not build a trie"
  unless StateTrie.rootOf t0 = Trie.word preRoot do
    throw "the fixture's storage holds slots its proofs do not open: the built trie's root is not the pre-state root"
  let mut t := t0
  let mut names : List String := ["a", "b"]
  for (k, v') in writes do
    let U ← if k = StateTrie.slotA then pure Weth9Trie.updA
      else if k = StateTrie.slotB then pure Weth9Trie.updB
      else throw s!"no update shape for slot {k}"
    let v := ((preVals.find? (·.1 = k)).map (·.2)).getD 0
    unless (StateTrie.beBytes v).length = U.len ∧ (StateTrie.beBytes v').length = U.len' do
      throw s!"slot {k}: the shape's value lengths do not match {v} -> {v'}"
    let some pw := Weth9Trie.pubWords U t v v' | throw s!"slot {k}: the write does not apply"
    let sw := Weth9Trie.stubWords t U.levels
    let some t' := t.store U.key v' | throw s!"slot {k}: the write does not apply"
    let name := names.headD "x"
    names := names.drop 1
    let c := TrieCircuit.updateCircuit U
    IO.FS.writeBinFile s!"{outDir}/weth9_storage_{name}.wprg"
      (PanZk.Pool.PoolSpend.encodeSlabCircuitWprg c (16 + sw.length) 0 0)
    let bytesOf (ws : List UInt64) : ByteArray := ws.foldl (fun b (x : UInt64) =>
      (List.range 8).foldl (fun b i => b.push (UInt8.ofNat (x.toNat / 256 ^ i))) b) ByteArray.empty
    IO.FS.writeBinFile s!"{outDir}/weth9_storage_{name}.pub" (bytesOf pw)
    IO.FS.writeBinFile s!"{outDir}/weth9_storage_{name}.sec" (bytesOf sw)
    IO.println s!"storage write {name}: slot {k} {v} -> {v'}; circuit words {c.numWords}, rows {c.andRows.length}"
    TrieCall.emitCalls outDir s!"weth9_storage_{name}" c (16 + sw.length)
    t := t'
  unless StateTrie.rootOf t = Trie.word postRoot do
    throw "the root after both writes is not the fixture's post-state storage root"
  -- The sender's write at mainnet depth, over deterministic stub digests.
  let (dp, ds) := Weth9Trie.deepWitness Weth9Trie.updDeep 0x4563918244f40000 0x30927f74c9de0000
  let cd := TrieCircuit.updateCircuit Weth9Trie.updDeep
  let bytesOf (ws : List UInt64) : ByteArray := ws.foldl (fun b (x : UInt64) =>
    (List.range 8).foldl (fun b i => b.push (UInt8.ofNat (x.toNat / 256 ^ i))) b) ByteArray.empty
  IO.FS.writeBinFile s!"{outDir}/weth9_storage_deep.wprg"
    (PanZk.Pool.PoolSpend.encodeSlabCircuitWprg cd (16 + ds.length) 0 0)
  IO.FS.writeBinFile s!"{outDir}/weth9_storage_deep.pub" (bytesOf dp)
  IO.FS.writeBinFile s!"{outDir}/weth9_storage_deep.sec" (bytesOf ds)
  IO.println s!"storage write at depth 6: circuit words {cd.numWords}, rows {cd.andRows.length}"
  -- The token's account at mainnet depth, its storage root moving as the deep write moves it.
  let rootBytes (ws : List UInt64) : List UInt8 := ws.flatMap fun x => (List.range 8).map fun i => UInt8.ofNat (x.toNat / 256 ^ i)
  let (ap, as) := Weth9Trie.acctWitness Weth9Trie.acctDeep (rootBytes (dp.take 4)) (rootBytes ((dp.drop 4).take 4))
  let ca := TrieCircuit.acctCircuit Weth9Trie.acctDeep
  IO.FS.writeBinFile s!"{outDir}/weth9_account_deep.wprg"
    (PanZk.Pool.PoolSpend.encodeSlabCircuitWprg ca (16 + as.length) 0 0)
  IO.FS.writeBinFile s!"{outDir}/weth9_account_deep.pub" (bytesOf ap)
  IO.FS.writeBinFile s!"{outDir}/weth9_account_deep.sec" (bytesOf as)
  IO.println s!"account update at depth 7: circuit words {ca.numWords}, rows {ca.andRows.length}"
  -- The two deep circuits with every Keccak permutation a coprocessor call (`TrieCall`), and
  -- for each word of their witnesses the word of the row circuit's witness it is.
  TrieCall.emitCalls outDir "weth9_storage_deep" cd (16 + ds.length)
  TrieCall.emitCalls outDir "weth9_account_deep" ca (16 + as.length)
  -- The whole transfer as one circuit (`Weth9Tx.fixTx`): public words are the state roots
  -- before and after, the four call words and the call's gas; the private inputs follow in
  -- `txBody`'s order.
  let balOf (k : Nat) : Nat := ((preVals.find? (·.1 = k)).map (·.2)).getD 0
  let amount := words.getD 2 0
  let (txIn, t2, _, _) ← liftExcept
    (txInputs ctx input Weth9Tx.acctShallow Weth9Tx.fixShape.shape amount t0 (balOf StateTrie.slotA)
      (balOf StateTrie.slotB))
  unless StateTrie.rootOf t2 = Trie.word postRoot do throw "the transaction's storage root after is not the fixture's"
  -- The recorded receipt's gas: intrinsic gas (21,000 and the call data's) plus the call's
  -- `Weth9Tx.transferGas` (`Weth9.transfer_of_gas`, both balance slots cold), and the
  -- transaction's limit leaves the call exactly that.
  let gasUsed ← liftExcept (hexNat (← liftExcept (getStr j ["receipt", "gasUsed"])))
  let gasLimit ← liftExcept (hexNat (← liftExcept (getStr j ["tx", "gas"])))
  unless gasUsed = 21000 + calldataGas input + Weth9Tx.transferGas do
    throw s!"the receipt's gas used {gasUsed} is not 21000 + {calldataGas input} + {Weth9Tx.transferGas}"
  unless gasLimit - (21000 + calldataGas input) = Weth9Tx.transferGas do
    throw s!"the transaction leaves its call {gasLimit - (21000 + calldataGas input)} gas, not {Weth9Tx.transferGas}"
  IO.println s!"gas: receipt {gasUsed} = 21000 + {calldataGas input} call data + {Weth9Tx.transferGas} transfer"
  let txPub := txIn.take 28
  let txSec := txIn.drop 28
  let ct := Weth9Tx.fixTx
  IO.FS.writeBinFile s!"{outDir}/weth9_tx.pub" (bytesOf txPub)
  IO.FS.writeBinFile s!"{outDir}/weth9_tx.sec" (bytesOf txSec)
  IO.println s!"transfer as one circuit: circuit words {ct.numWords}, rows {ct.andRows.length}, private inputs {txSec.length}"
  TrieCall.emitCalls outDir "weth9_tx" ct (28 + txSec.length)
  -- The transaction as a step program of the recursive cycle (`Weth9Cycle.txStep`): its rows as
  -- `WPRG` with the state root out at word 4, and the input words of eight transfers of half an
  -- ether in sequence from the fixture's pre-state.
  let half := 500000000000000000
  let chain ← liftExcept (txChain ctx input Weth9Tx.acctShallow Weth9Tx.fixShape.shape half 8 t0
    (balOf StateTrie.slotA) (balOf StateTrie.slotB))
  IO.FS.writeBinFile s!"{outDir}/weth9_tx_step.wprg"
    (PanZk.Pool.PoolSpend.encodeSlabCircuitWprg ct txIn.length 4 4)
  IO.FS.writeBinFile s!"{outDir}/weth9_tx_chain.in" (bytesOf chain.flatten)
  IO.println s!"transaction step program: {txIn.length} input words, {chain.length} transfers in sequence"
  -- The same eight transfers as one block circuit (`Weth9BlockCircuit.blockCircuit`,
  -- `block_chain`): `weth9_block.{slcl,run,pub,sec}`, its state roots the chain's first and last.
  let blockPub ← Weth9BlockCircuit.emitBlock outDir ctx input (List.replicate 8 half) t0
    (balOf StateTrie.slotA) (balOf StateTrie.slotB)
  unless blockPub.take 4 = (chain.headD []).take 4 ∧
      (blockPub.drop 4).take 4 = (((chain.getLast?).getD []).drop 4).take 4 do
    throw "the block's state roots are not the first and last of the transfers in sequence"
  -- The same at mainnet depth, into `bigDir` when given: both balances under six full branches
  -- of deterministic stub digests (`Weth9Trie.deepStorage`), the account under seven.
  if let some big := bigDir then
    let td := Weth9Trie.deepStorage 6 (balOf StateTrie.slotA) (balOf StateTrie.slotB)
    let dchain ← liftExcept (txChain ctx input Weth9Trie.acctDeep Weth9Tx.deepShape.shape half 4 td
      (balOf StateTrie.slotA) (balOf StateTrie.slotB))
    IO.FS.createDirAll big
    IO.FS.writeBinFile s!"{big}/weth9_deep_step.wprg"
      (PanZk.Pool.PoolSpend.encodeSlabCircuitWprg Weth9Tx.deepTx (dchain.headD []).length 4 4)
    IO.FS.writeBinFile s!"{big}/weth9_deep_chain.in" (bytesOf dchain.flatten)
    IO.println s!"mainnet-depth step program: {(dchain.headD []).length} input words, {dchain.length} transfers in sequence"
  -- The size of the mainnet-depth transaction with calls.
  let cdt := Weth9Tx.deepTx
  match PanZk.Keccak.KeccakCall.liftKeccak cdt with
  | none => throw "the Keccak lift refused the mainnet-depth transaction"
  | some c' =>
    let a := c'.cost
    IO.println s!"transfer as one circuit at mainnet depth: words {cdt.numWords} -> {a.words}, rows {cdt.andRows.length} -> {a.andRows}, calls {repr a.calls}, {(Dsig.Compiler.SlabCall.encode c').size} bytes"

end Dreggference.Evm.Weth9Emit

def main (args : List String) : IO UInt32 := do
  match args with
  | [fixture, outDir] | [fixture, outDir, _] =>
    match ← (Dreggference.Evm.Weth9Emit.run fixture outDir (args[2]?)).run with
    | .ok () => return 0
    | .error e => IO.eprintln e; return 1
  | _ => IO.eprintln "usage: emit-evm-weth9 <fixture.json> <outDir> [<bigDir>]"; return 2
