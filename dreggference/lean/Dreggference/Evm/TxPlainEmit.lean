-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Recording
import Dreggference.Evm.TxPlainCircuit
import Dreggference.Evm.TrieCall
import Dreggference.Evm.Weth9Trie
import Dreggference.Evm.TxPlainCycle
import PanZk.Pool.PoolSpendSlabEmit

/-!
# `emit-evm-plain`: the plain transfers of a recorded mainnet block, each one circuit

`lake exe emit-evm-plain <recording dir> <outDir> [<count>]` reads a block recorded by
`consensus/ethcap` (`Recording.load`), builds the state trie under header `N - 1`'s state root
from the recorded nodes (every node the recording holds opened, every other subtree a stub
holding its digest; `trieOf`), checks its root, and replays the block with Jaune (the
pre-execution system calls, each transaction through `FastRun.Transaction.runFast`, which is
`Transaction.run`, the withdrawals and request calls). After each step it applies the step's
account changes to the trie (`applyStep`: every touched account whose nonce, balance, code or
touched slots changed gets its new leaf, its storage trie updated slot by slot, or is removed
when Jaune left it empty), so the trie's root is the state root after every transaction; the
root after the last step is checked against header `N`'s state root.

For every transaction it classifies whether it is a plain transfer in `plainTxCircuit`'s case
(EIP-1559 or legacy, no call data, no access list, a recipient without code, existing or new with a
nonzero value and a key that ends at an empty child of a branch, not below `2 ^ 16`, the sender, recipient and coinbase distinct and existing, a gas limit below `2 ^ 24`)
and, for each that is, computes the circuit's shape and its public and private input words from
the trie before it: the three accounts' leaves and the child digests along their paths, the
roots between the three updates. It checks the root after the three updates is the trie's root
after Jaune's run of the transaction.

The first `count` (default 3), the first to a new account and the first legacy one are written as `<outDir>/plain_<index>.slcl`, `.run`
(`TrieCall.emitCalls`, the Keccak permutations as coprocessor calls), `.pub` (the 48 public
words) and `.sec` (the private inputs), and every one's shape and size is printed.

## Runs for the recursive cycle

A run is a maximal stretch of consecutive transactions that are all in the circuit's case: the
steps a cycle receipt (`TxPlainCycle.plain_transfers`) chains from the root before the first to
the root after the last. For each step the emitter evaluates the hypotheses `TxCycle.Named`
puts on it: the published words name the transaction (`plainNamesB`, which decides
`PlainNames`), its signature recovers to the named sender (`recoverSender`) and its gas limit
is within the block's gas left after the transactions before it. Every run is printed with its
length and what ends it. The first `runSteps` steps of the longest run are written for
`tests/evm_plain_cycle.rs`: `<outDir>/plain_run_<j>.wprg` (`TxPlainCycle.plainStep`: the rows
with every Keccak permutation as rows, its inputs declared, the root after at word 4),
`plain_run_<j>.in` (its input words: the 48 public words, then the private ones) and
`plain_run.roots` (the state root before the run and after each written step, from Jaune's
replay, four little-endian words each).
-/

namespace Dreggference.Evm.TxPlainEmit
open Jaune Recording
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieAcct Dreggference.Evm.TxPlainCircuit

/-! ## Tries from recorded nodes -/

mutual
/-- A node from its RLP item: leaves, extensions and branches; references through `ofRef`. -/
partial def ofItem (nodes : Nodes) : Rlp.Item → Except String Node
  | .list [.bytes p, child] => do
    let (ns, leaf) ← hexPrefix p
    let path := ns.toList.map (·.toNat)
    if leaf then
      match child with
      | .bytes v => pure (.leaf path v)
      | .list _ => throw "trie: a leaf value is a list"
    else pure (.ext path (← ofRef nodes child))
  | .list l =>
    if l.length == 17 then do pure (.branch (← (l.take 16).mapM (ofRef nodes)))
    else throw "trie: a node is neither a branch nor a pair"
  | .bytes _ => throw "trie: a node is a byte string"

/-- A child reference: empty, embedded, or a digest, opened when the recording holds its node
and a stub holding the digest otherwise. -/
partial def ofRef (nodes : Nodes) : Rlp.Item → Except String Node
  | .list l => ofItem nodes (.list l)
  | .bytes [] => pure .empty
  | .bytes h =>
    if h.length = 32 then
      match nodes[Bytes.toNat h]? with
      | some enc =>
        match Bytes.toRlpItem? enc.toList with
        | some it => ofItem nodes it
        | none => throw "trie: a node is not one RLP item"
      | none => pure (.stub (rlpBytes h))
    else throw "trie: a reference is neither embedded, empty nor 32 bytes"
end

/-- The trie with root `root`, opened as far as `nodes` reaches. -/
def trieOf (nodes : Nodes) (root : Nat) : Except String Node :=
  if root == emptyRoot then pure .empty else ofRef nodes (.bytes (word32 root))

/-! ## The state after each step -/

/-- The storage tries of the touched accounts, as far as they are opened. -/
abbrev Stores := Std.HashMap Address Node

def accountKey (a : Address) : List Nat := StateHolds.addrKey a

/-- An account's leaf value, its storage root given (`Weth9Trie.digestOf` of its storage trie,
which is a stub when no slot of it is opened). -/
def leafOf (acc : Account) (sroot : Raw) : Raw :=
  acctVal acc.nonce.toNat acc.balance.toNat sroot (kec acc.code.data.toList)

/-- Apply one step's account changes (from `s` to `s'`) to the state trie and storage tries. -/
def applyStep (touched : Array Touched) (s s' : State) (T : Node) (S : Stores) :
    Except String (Node × Stores) := do
  let mut T := T
  let mut S := S
  for t in touched do
    let a := t.address
    let acc := s.get a
    let acc' := s'.get a
    let slotsChanged := t.slots.filter fun k => acc.storage.get k != acc'.storage.get k
    if acc.nonce == acc'.nonce && acc.balance == acc'.balance && acc.code == acc'.code &&
        slotsChanged.isEmpty then
      continue
    let mut st := S.getD a .empty
    for k in slotsChanged do
      match st.store (StateTrie.slotKey k.toNat) (acc'.storage.get k).toNat with
      | some st' => st := st'
      | none => throw s!"storage of 0x{a.toHex}: slot 0x{k.toHex} meets a stub"
    S := S.insert a st
    if decide acc'.isEmpty then
      match T.del (accountKey a) with
      | some T' => T := T'
      | none => throw s!"removing 0x{a.toHex} meets a stub"
    else
      match T.put (accountKey a) (leafOf acc' (Weth9Trie.digestOf st)) with
      | some T' => T := T'
      | none => throw s!"writing 0x{a.toHex} meets a stub"
  return (T, S)

/-! ## One plain transfer's words -/

/-- The child patterns of the branches along `key` down to the leaf at the rest of the key;
`none` past an extension or a stub. -/
def pathShape : Node → List Nat → Option (List (List Bool))
  | .branch cs, i :: k => do
    let rest ← pathShape (cs.getD i .empty) k
    return (cs.map fun c => !c.isEmpty) :: rest
  | .leaf p _, k => if p = k then some [] else none
  | _, _ => none

/-- For a key the trie lacks: the child patterns of the branches above the branch whose child
at the key's nibble is empty, that branch's pattern and the nibble; `none` when the path meets a
leaf (a leaf split), an extension or a stub. -/
def insShape : Node → List Nat → Option (List (List Bool) × List Bool × Nat)
  | .branch cs, i :: k =>
    if (cs.getD i .empty).isEmpty then some ([], cs.map (fun c => !c.isEmpty), i)
    else do
      let (u, ks, j) ← insShape (cs.getD i .empty) k
      return ((cs.map fun c => !c.isEmpty) :: u, ks, j)
  | _, _ => none

/-- The account at `key` in `T`, decoded. -/
def accountAt (T : Node) (key : List Nat) : Except String TrieAccount := do
  match T.get key with
  | some (some v) => TrieAccount.decode v
  | some none => throw "the account is absent"
  | none => throw "the account's path meets a stub"

/-- An account's leaf update in the circuit's terms: shape, stub words, the trie after. -/
structure Upd where
  shape : List (List Bool)
  kids : List UInt64
  after : Node

def update (T : Node) (key : List Nat) (v' : Raw) : Except String Upd := do
  let some shape := pathShape T key | throw "the path is not branches down to the leaf"
  let some T' := T.put key v' | throw "the update meets a stub"
  return ⟨shape, Weth9Trie.kidWords T key shape, T'⟩

/-- Why a transaction is not in the circuit's case. -/
def notPlain (block : BlockContext) (s : State) (tx : Jaune.Transaction) (snd : Address) : Option String :=
  let plainTo : Option Address := match tx.type with
    | .eip1559 cid _ _ (some t) al => if cid == block.chainId && al.isEmpty then some t else none
    | .legacy _ (some t) => some t
    | _ => none
  match plainTo with
  | some t =>
    if (s.get t).code.size != 0 then some "a call to code"
    else if !tx.data.isEmpty then some "plain, with call data"
    else if t.toNat < 65536 then some "plain, to an address below 2^16"
    else if t == snd || t == block.coinbase || snd == block.coinbase then some "plain, two of the three accounts the same"
    else if (s.get snd).code.size != 0 then some "plain, from a sender with a delegation designator"
    else if decide (s.get t).isEmpty && tx.value == 0 then some "plain, value zero to an absent account"
    else if decide (s.get block.coinbase).isEmpty then some "plain, coinbase absent"
    else if tx.gasLimit ≥ 2 ^ 24 then some "plain, gas limit at least 2^24"
    else none
  | none => match tx.type with
    | .eip1559 _ _ _ (some t) _ | .eip2930 _ _ (some t) _ =>
      if (s.get t).code.size == 0 then some "plain, access-list type or list" else some "a call to code"
    | .eip4844 .. => some "blob"
    | .eip7702 .. => some "set-code"
    | _ => some "creation"

def leWs (bs : Raw) : List UInt64 := Weth9Trie.leWords bs
def limbs (n : Nat) : List UInt64 := Weth9Trie.limbs n

/-- The circuit, its input words and the trie after, for a plain transfer on the trie `T`. -/
def plainWords (block : BlockContext) (tx : Jaune.Transaction) (snd : Address) (T : Node) :
    Except String (PlainShape × List UInt64 × List UInt64 × Node) := do
  let (prio, maxFee, t) ← match tx.type with
    | .eip1559 _ prio maxFee (some t) _ => pure (prio, maxFee, t)
    | .legacy gp (some t) => pure (gp, gp, t)
    | _ => throw "not an EIP-1559 or legacy call"
  let cb := block.coinbase
  let base := block.baseFeePerGas
  let eff := min prio (maxFee - base) + base
  let ks := accountKey snd
  let kt := accountKey t
  let kc := accountKey cb
  let aS ← accountAt T ks
  let ss := word32 aS.storageRoot
  let bs' := aS.balance - 21000 * eff - tx.value
  let uS ← update T ks (acctVal (aS.nonce + 1) bs' ss (kec []))
  let (rcp, tWords, tKids, afterT) ← match uS.after.get kt with
    | some none => do
      let some (upper, ks, i) := insShape uS.after kt | throw "a new recipient's key meets another leaf (a leaf split)"
      let v' := acctVal 0 tx.value (kec [0x80]) (kec [])
      let some T' := uS.after.put kt v' | throw "the insert meets a stub"
      pure (RcpShape.new ⟨upper, ks, i, Cls.zero, Cls.of tx.value⟩, List.replicate 12 (0 : UInt64),
        Weth9Trie.kidWords uS.after kt (upper ++ [ks]), T')
    | _ => do
      let aT ← accountAt uS.after kt
      let st := word32 aT.storageRoot
      let bt' := aT.balance + tx.value
      let uT ← update uS.after kt (acctVal aT.nonce bt' st (kec []))
      pure (RcpShape.old ⟨uT.shape, Cls.of aT.nonce, Cls.of aT.balance, Cls.of aT.nonce, Cls.of bt'⟩,
        limbs aT.nonce ++ limbs aT.balance ++ leWs st, uT.kids, uT.after)
  let aC ← accountAt afterT kc
  let sc := word32 aC.storageRoot
  let cc := word32 aC.codeHash
  let bc' := aC.balance + 21000 * (eff - base)
  let uC ← update afterT kc (acctVal aC.nonce bc' sc cc)
  let S : PlainShape :=
    { snd := ⟨uS.shape, Cls.of aS.nonce, Cls.of aS.balance, Cls.of (aS.nonce + 1), Cls.of bs'⟩
      rcp := rcp
      cb := ⟨uC.shape, Cls.of aC.nonce, Cls.of aC.balance, Cls.of aC.nonce, Cls.of bc'⟩ }
  unless S.ok do throw "the shape is not one the circuit takes"
  let pub := leWs (rootOf T) ++ leWs (rootOf uC.after) ++ limbs snd.toNat ++ limbs t.toNat ++ limbs cb.toNat ++
    limbs tx.value ++ limbs maxFee ++ limbs prio ++ limbs base ++ limbs tx.nonce.toNat ++
    limbs tx.gasLimit ++ limbs 21000
  let sec := leWs (rootOf uS.after) ++ leWs (rootOf afterT) ++ limbs aS.balance ++ leWs ss ++
    tWords ++ limbs aC.nonce ++ limbs aC.balance ++ leWs sc ++ leWs cc ++
    uS.kids ++ tKids ++ uC.kids
  return (S, pub, sec, uC.after)

/-- One transaction of the block in the circuit's case, as a step of a run. -/
structure RunStep where
  index : Nat
  shape : PlainShape
  pub : List UInt64
  sec : List UInt64
  before : Raw
  after : Raw
  /-- `TxCycle.Named`'s hypotheses on this step, evaluated. -/
  named : Bool

/-- The maximal stretches of consecutive covered transactions, as (first index, length). -/
def runsOf (covered : Array Bool) : List (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  let mut start : Option Nat := none
  for c in covered, i in [0:covered.size] do
    match c, start with
    | true, none => start := some i
    | false, some a => out := out.push (a, i - a); start := none
    | _, _ => pure ()
  if let some a := start then out := out.push (a, covered.size - a)
  return out.toList

def bytesOf (ws : List UInt64) : ByteArray := ws.foldl (fun b (x : UInt64) =>
  (List.range 8).foldl (fun b i => b.push (UInt8.ofNat (x.toNat / 256 ^ i))) b) ByteArray.empty

/-! ## The run -/

def run (dir out : String) (count runSteps : Nat) : IO UInt32 := do
  let r ← load dir
  let st0 ← liftE "pre-state" (preState r)
  let T0 ← liftE "state trie" (trieOf r.pre r.preRoot)
  unless rootOf T0 = word32 r.preRoot do throw (IO.userError "the state trie's root is not header N-1's")
  let mut S : Stores := {}
  for t in r.touched do
    match ← liftE "pre-state" ((prove r.pre r.preRoot t).mapError (·.render)) with
    | { account := some a, .. } =>
      let st ← liftE s!"storage of 0x{t.address.toHex}" (trieOf r.pre a.storageRoot)
      unless Weth9Trie.digestOf st = word32 a.storageRoot do
        throw (IO.userError s!"storage of 0x{t.address.toHex}: root mismatch")
      S := S.insert t.address st
    | _ => pure ()
  IO.println s!"block {r.number}: state trie under 0x{String.ofList (Nat.toDigits 16 r.preRoot)} rebuilt from {r.pre.size} nodes; {r.touched.size} touched accounts"
  let block := r.block
  let mut p := Body.Prefix.init st0
  for op in T8n.preExecutionOperations block do
    p ← stepOrThrow block p op "pre-execution system call"
  let mut T := T0
  (T, S) ← liftE "system calls" (applyStep r.touched st0 p.state T S)
  IO.FS.createDirAll out
  let mut accepted := 0
  let mut emitted := 0
  let mut emittedNew := 0
  let mut emittedLegacy := 0
  let mut plainNew := 0
  let mut plain := 0
  let mut reasons : Std.HashMap String Nat := {}
  let mut steps : Array (Option RunStep) := #[]
  let mut whyNot : Array String := #[]
  for raw in r.transactions, i in [0:r.transactions.size] do
    let tx ← match decodeRaw raw with
      | .ok tx => pure tx
      | .error e => throw (IO.userError s!"tx {i}: {e.render}")
    let before := p.state
    let bout := p.toBlockOutput
    let snd ← match Transaction.admit block before bout tx accepted with
      | .ok a => pure a.sender
      | .error _ => throw (IO.userError s!"tx {i}: not admitted")
    match FastRun.Transaction.runFast block before bout tx accepted with
    | .error e => throw (IO.userError s!"tx {i}: {e.render}")
    | .ok (res, bout') =>
      let gasBefore := p.executionGasUsed
      p := Body.Prefix.ofBlockOutput res.state bout'
      let (T', S') ← liftE s!"tx {i}" (applyStep r.touched before p.state T S)
      match notPlain block before tx snd with
      | some why =>
        reasons := reasons.insert why (reasons.getD why 0 + 1)
        steps := steps.push none
        whyNot := whyNot.push why
      | none =>
        match plainWords block tx snd T with
        | .error why =>
          reasons := reasons.insert s!"plain: {why}" (reasons.getD s!"plain: {why}" 0 + 1)
          steps := steps.push none
          whyNot := whyNot.push s!"plain: {why}"
        | .ok (shape, pub, sec, after) =>
        unless rootOf after = rootOf T' do
          throw (IO.userError s!"tx {i}: the three updates do not give the trie after Jaune's run")
        unless res.gasSettlement.gasUsed = 21000 do throw (IO.userError s!"tx {i}: gas used is not 21000")
        let x : List PanZk.Zkvm.CycleCounter.Word := (pub.drop 8).map (·.toBitVec)
        let recovers := match recoverSender block.chainId tx with
          | .ok s => s == snd
          | .error _ => false
        let named := TxPlainCycle.plainNamesB x block tx snd && recovers &&
          decide (tx.gasLimit ≤ block.gasLimit - gasBefore) && TxPlainCycle.plainGas x == 21000
        unless named do throw (IO.userError s!"tx {i}: the step's words do not name it as TxCycle.Named states")
        steps := steps.push (some ⟨accepted, shape, pub, sec, rootOf T, rootOf T', named⟩)
        whyNot := whyNot.push ""
        plain := plain + 1
        let isNew := shape.rcp.isNew
        if isNew then plainNew := plainNew + 1
        IO.println s!"tx {i}: plain transfer, sender {repr shape.snd}, recipient {repr shape.rcp}, coinbase depth {shape.cb.shape.length}, {sec.length} private input words"
        let isLegacy := match tx.type with | .legacy .. => true | _ => false
        if emitted < count || (isNew && emittedNew == 0) || (isLegacy && emittedLegacy == 0) then
          let c := plainTxCircuit shape
          let name := s!"plain_{i}"
          IO.FS.writeBinFile s!"{out}/{name}.pub" (bytesOf pub)
          IO.FS.writeBinFile s!"{out}/{name}.sec" (bytesOf sec)
          IO.println s!"{name}: circuit words {c.numWords}, rows {c.andRows.length}"
          TrieCall.emitCalls out name c (48 + sec.length)
          emitted := emitted + 1
          if isNew then emittedNew := emittedNew + 1
          if isLegacy then emittedLegacy := emittedLegacy + 1
      accepted := accepted + 1
      T := T'
      S := S'
  let before := p.state
  for op in T8n.postExecutionOperations block accepted r.withdrawals none [] do
    p ← stepOrThrow block p op "withdrawals"
  if block.rules.header.requestsHash then
    for op in T8n.requestOperations block accepted do
      p ← stepOrThrow block p op "request calls"
  (T, S) ← liftE "withdrawals and requests" (applyStep r.touched before p.state T S)
  let ok := rootOf T = word32 r.postRoot
  IO.println s!"{r.transactions.size} transactions: {plain} plain transfers in the circuit's case ({plainNew} to a new account), {emitted} emitted; the rest: {reasons.toList}"
  -- runs of consecutive covered transactions
  let runs := runsOf (steps.map Option.isSome)
  let ends (a n : Nat) : String :=
    let before := if a = 0 then "the block's first transaction" else s!"tx {a - 1}: {whyNot.getD (a - 1) ""}"
    let after := if a + n ≥ steps.size then "the block's last transaction" else s!"tx {a + n}: {whyNot.getD (a + n) ""}"
    s!"after {before}; before {after}"
  let lens := runs.map (·.2)
  IO.println s!"runs of consecutive plain transfers: {runs.length}; lengths {lens}"
  for (a, n) in runs do
    if n ≥ 2 then IO.println s!"run of {n} at tx {a}..{a + n - 1}: {ends a n}"
  let shapes := (steps.filterMap id).map (fun st => repr st.shape |>.pretty)
  let distinct := shapes.toList.eraseDups.length
  IO.println s!"distinct shapes among the {shapes.size} covered transfers: {distinct}"
  match runs.foldl (fun best q => if q.2 > best.2 then q else best) (0, 0) with
  | (_, 0) => IO.println "no run"
  | (a, n) =>
    let k := min n runSteps
    let mut roots : List UInt64 := []
    for j in [0:k] do
      let some st := steps.getD (a + j) none | throw (IO.userError "a run step is missing")
      if j = 0 then roots := leWs st.before
      roots := roots ++ leWs st.after
      let c := plainTxCircuit st.shape
      IO.FS.writeBinFile s!"{out}/plain_run_{j}.wprg"
        (PanZk.Pool.PoolSpend.encodeSlabCircuitWprg c (48 + st.sec.length) 4 4)
      IO.FS.writeBinFile s!"{out}/plain_run_{j}.in" (bytesOf (st.pub ++ st.sec))
      IO.println s!"plain_run_{j}: tx {st.index}, step program words {c.numWords}, rows {c.andRows.length}, inputs {48 + st.sec.length}"
    IO.FS.writeBinFile s!"{out}/plain_run.roots" (bytesOf roots)
    IO.println s!"longest run: {n} transfers at tx {a}..{a + n - 1}; wrote its first {k} steps"
  IO.println s!"the trie after the block {if ok then "has" else "does NOT have"} header N's state root"
  return if ok then 0 else 1

end Dreggference.Evm.TxPlainEmit

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir, out] => Dreggference.Evm.TxPlainEmit.run dir out 3 0
  | [dir, out, n] => Dreggference.Evm.TxPlainEmit.run dir out n.toNat! 0
  | [dir, out, n, k] => Dreggference.Evm.TxPlainEmit.run dir out n.toNat! k.toNat!
  | _ => IO.eprintln "usage: emit-evm-plain <recording dir> <outDir> [<count> [<run steps>]]"; return 2
