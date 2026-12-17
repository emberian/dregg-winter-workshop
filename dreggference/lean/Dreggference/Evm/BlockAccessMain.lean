-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.BlockAccess

/-!
# `evm-block-access`: a recorded block's state access, opened per block against per transaction

`lake exe evm-block-access <recording dir>` prints, for the block recorded under
`consensus/ethcap/mainnet/<N>/`, the Keccak-f[1600] permutations its state access takes when the
touched keys are opened once per block (`BlockTrie.block_root`) against once per transaction
(shared within the transaction, and key by key as the one-key circuits do), beside the
permutations of key derivation and of execution (`KECCAK256`, code hashes). `BlockAccess`
describes each count. It checks the tries it builds against headers `N - 1` and `N`.
-/

namespace Dreggference.Evm.BlockAccess
open Jaune Recording
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie

def run (dir : String) : IO UInt32 := do
  let r ← load dir
  let st0 ← liftE "pre-state" (preState r)
  let T0 ← liftE "state trie" (trieOf r.pre r.preRoot)
  unless digestOf T0 = word32 r.preRoot do throw (IO.userError "the state trie's root is not header N-1's")
  let mut S0 : Stores := {}
  for t in r.touched do
    match ← liftE "pre-state" ((prove r.pre r.preRoot t).mapError (·.render)) with
    | { account := some a, .. } =>
      let st ← liftE s!"storage of 0x{t.address.toHex}" (trieOf r.pre a.storageRoot)
      unless digestOf st = word32 a.storageRoot do
        throw (IO.userError s!"storage of 0x{t.address.toHex}: root mismatch")
      S0 := S0.insert t.address st
    | _ => pure ()
  let touchedA : Array Address := r.touched.map (·.address)
  let touchedS : Array (Address × U256) := r.touched.flatMap fun t => t.slots.map (t.address, ·)
  let block := r.block
  -- the block's keys: what any operation touched, and what the block changed
  let mut blkA : Std.HashSet Address := {}
  let mut blkS : Std.HashSet (Address × U256) := {}
  let mut blkCodes : Std.HashMap Nat Nat := {}
  let mut T := T0
  let mut S := S0
  let mut p := Body.Prefix.init st0
  -- pre-execution system calls
  for op in T8n.preExecutionOperations block do
    p ← stepOrThrow block p op "pre-execution system call"
  let (ca, cs) := changed touchedA touchedS st0 p.state
  for a in ca do blkA := blkA.insert a
  for k in cs do blkS := blkS.insert k
  (T, S) ← liftE "system calls" (applyChanges ca cs p.state T S)
  -- transactions
  let mut accepted := 0
  let mut txKeyPerms := 0
  let mut txShared : Cost := {}
  let mut txPerKey := 0
  let mut sha3 := 0
  let mut sha3Perms := 0
  let mut codePerms := 0
  let mut plainN := 0
  let mut plainPerKey := 0
  let mut plainShared := 0
  let mut accesses := 0
  let mut shown := false
  let mut templates : Std.HashMap (Nat × List UInt8) Nat := {}
  for raw in r.transactions, i in [0:r.transactions.size] do
    let tx ← match decodeRaw raw with
      | .ok tx => pure tx
      | .error e => throw (IO.userError s!"tx {i}: {e.render}")
    let before := p.state
    let bout := p.toBlockOutput
    let snd ← match Transaction.admit block before bout tx accepted with
      | .ok a => pure a.sender
      | .error _ => throw (IO.userError s!"tx {i}: not admitted")
    let (cert, reach) := (FastRun.runTransaction (m := StateM Reach) (fun e => modify (·.note e))
      (fun _ => pure ()) block before bout tx accepted s!"tx{i}").run {}
    match cert.value with
    | .error e => throw (IO.userError s!"tx {i}: {e.render}")
    | .ok (res, bout') =>
      p := Body.Prefix.ofBlockOutput res.state bout'
      accepted := accepted + 1
      let (ca, cs) := changed touchedA touchedS before p.state
      let mut accts : Std.HashSet Address := reach.accounts
      accts := (accts.insert snd).insert block.coinbase
      match tx.type.to? with
      | some t => accts := accts.insert t
      | none => pure ()
      for a in ca do accts := accts.insert a
      let mut slots : Std.HashSet (Address × U256) := reach.slots
      for k in cs do slots := slots.insert k
      for (a, _) in slots.toArray do accts := accts.insert a
      let A := accts.toArray
      let Sl := slots.toArray
      let (T', S') ← liftE s!"tx {i}" (applyChanges ca cs p.state T S)
      let (nb, pb) := shared T S A Sl
      let (na, pa) := shared T' S' ca cs
      let pk := perKey (T, S) (T, S) (T', S') (T', S') A Sl ca cs
      txShared := txShared + ⟨pb, pa, nb, na⟩
      txPerKey := txPerKey + pk
      txKeyPerms := txKeyPerms + A.size + Sl.size
      accesses := accesses + A.size + Sl.size
      sha3 := sha3 + reach.sha3
      sha3Perms := sha3Perms + reach.sha3Perms
      codePerms := reach.codes.fold (fun s _ n => s + perms n) codePerms
      for (h, n) in reach.codes.toList do blkCodes := blkCodes.insert h n
      for a in A do blkA := blkA.insert a
      for k in Sl do blkS := blkS.insert k
      let target := match tx.type.to? with | some t => keccakNat (before.get t).code | none => 0
      let tkey := (target, tx.data.take 4)
      templates := templates.insert tkey (templates.getD tkey 0 + 1)
      if tx.data.isEmpty && reach.codes.isEmpty && tx.accessList.isEmpty then
        plainN := plainN + 1
        if !shown && (match tx.type with | .eip1559 .. => true | _ => false) then
          shown := true
          let w (a : Address) := s!"nonce {(before.get a).nonce.toNat} balance {(before.get a).balance.toNat} code 0x{String.ofList (Nat.toDigits 16 (keccakNat (before.get a).code))}"
          IO.println s!"first plain transfer: tx {i}, raw 0x{Bytes.toHex raw}, block gas used before {bout.blockGasUsed}, block gas limit {block.gasLimit}, base fee {block.baseFeePerGas}, coinbase 0x{block.coinbase.toHex}, fork {repr block.fork}"
          IO.println s!"  sender 0x{snd.toHex}: {w snd}"
          match tx.type.to? with
          | some t => IO.println s!"  recipient 0x{t.toHex}: {w t}"
          | none => pure ()
          IO.println s!"  coinbase: {w block.coinbase}"
        plainPerKey := plainPerKey + pk
        plainShared := plainShared + pb + pa
      T := T'
      S := S'
  -- withdrawals and request calls
  let before := p.state
  for op in T8n.postExecutionOperations block accepted r.withdrawals none [] do
    p ← stepOrThrow block p op "withdrawals"
  if block.rules.header.requestsHash then
    for op in T8n.requestOperations block accepted do
      p ← stepOrThrow block p op "request calls"
  let (ca, cs) := changed touchedA touchedS before p.state
  for a in ca do blkA := blkA.insert a
  for w in r.withdrawals do blkA := blkA.insert w.address
  for k in cs do blkS := blkS.insert k
  (T, S) ← liftE "withdrawals and requests" (applyChanges ca cs p.state T S)
  let rootOk := digestOf T = word32 r.postRoot
  -- the block, opened once
  let (fa, fs) := changed touchedA touchedS st0 p.state
  let (nB, pB) := shared T0 S0 blkA.toArray blkS.toArray
  let (nA, pA) := shared T S fa fs
  let owners : Std.HashSet Address := blkS.fold (fun s (a, _) => s.insert a) blkA
  let blkKeys := owners.size + blkS.size
  let blkCodePerms := blkCodes.fold (fun s _ n => s + perms n) 0
  let blkState := pB + pA
  let txState := txShared.total
  IO.println s!"block {r.number}: {r.transactions.size} transactions, {r.withdrawals.length} withdrawals; recorded touched set {touchedA.size} accounts, {touchedS.size} slots"
  IO.println s!"the trie after the block {if rootOk then "has" else "does NOT have"} header N's state root"
  IO.println s!"keys touched by the block: {owners.size} accounts, {blkS.size} slots; changed: {fa.size} accounts, {fs.size} slots"
  IO.println s!"accesses (key, transaction) over the transactions: {accesses}"
  let tsizes := (templates.toList.map (·.2)).mergeSort (· ≥ ·)
  IO.println s!"(target code, selector) templates: {templates.size} for {r.transactions.size} transactions; the largest: {tsizes.take 8}"
  IO.println ""
  IO.println "Keccak-f[1600] permutations"
  IO.println s!"  state access, opened once per block:   before {pB} ({nB} nodes), after {pA} ({nA} nodes), total {blkState}"
  IO.println s!"  state access, once per transaction:     before {txShared.before} ({txShared.nodesBefore} nodes), after {txShared.after} ({txShared.nodesAfter} nodes), total {txState}"
  IO.println s!"  state access, key by key per transaction: {txPerKey}"
  IO.println s!"  key derivation: per block {blkKeys}, per transaction {txKeyPerms}"
  IO.println s!"  execution: KECCAK256 {sha3} instructions, {sha3Perms} permutations; code hashes per block {blkCodePerms}, per transaction {codePerms}"
  IO.println s!"  plain transfers: {plainN}, key by key {plainPerKey} ({if plainN = 0 then 0 else plainPerKey / plainN} each), shared {plainShared}"
  IO.println ""
  let per (x : Nat) : String :=
    let n := r.transactions.size
    if n = 0 then "-" else s!"{x / n}.{(x * 10 / n) % 10}"
  IO.println s!"per transaction (mean): block-shared {per (blkState + blkKeys)}, tx-shared {per (txState + txKeyPerms)}, key by key {per (txPerKey + txKeyPerms)}, execution {per (sha3Perms + codePerms)}"
  if blkState + blkKeys > 0 then
    let ratio (x : Nat) : String := s!"{x / (blkState + blkKeys)}.{(x * 100 / (blkState + blkKeys)) % 100}"
    IO.println s!"ratio to the block opened once: tx-shared {ratio (txState + txKeyPerms)}, key by key {ratio (txPerKey + txKeyPerms)}"
  return if rootOk then 0 else 1

end Dreggference.Evm.BlockAccess

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir] => Dreggference.Evm.BlockAccess.run dir
  | _ => IO.eprintln "usage: evm-block-access <recording dir>"; return 2
