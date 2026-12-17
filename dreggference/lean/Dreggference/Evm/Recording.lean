-- SPDX-License-Identifier: AGPL-3.0-or-later
import Jaune.T8n
import Dreggference.Evm.FastRun
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# A recorded mainnet block as Jaune's inputs

`consensus/ethcap` records one Ethereum mainnet block under `consensus/ethcap/mainnet/<N>/`
(its module `recording.rs` describes the files). This module reads such a recording into the
values Jaune's block functions take:

* the headers of blocks `N-256 ..= N`, decoded by Jaune's `Rlp.Item.toExceptHeader`, each
  checked to hash (`Header.hash`) to its child's parent hash;
* the fork of block `N`, chosen by Jaune's own `mainnetChainConfig.forkAt`;
* the `BlockContext` of `N` (the `BLOCKHASH` window is the hashes of the 256 headers before it);
* the signed transactions, decoded by Jaune's `Bytes.toExceptTransaction`, and the withdrawals;
* the pre-state: every account and slot of the recording's touched set, looked up from header
  `N-1`'s state root through the recorded trie nodes, each node found by the Keccak of its
  encoding; the code of each account found by its code hash. An account the trie proves absent
  is left out of the `State`; a zero slot is left out of its `Storage`.

A node the lookup needs and the recording lacks is an error naming its hash.

`replay` runs the block on such a pre-state with Jaune's own block operations, in the order of
Jaune's blockchain-mode driver `T8n.runBlockchainWith`: the pre-execution system calls
(`T8n.preExecutionOperations`), each transaction, the withdrawals
(`T8n.postExecutionOperations`), the request calls (`T8n.requestOperations`), then the
access-list steps, every one through `Body.step` except the transactions. Each transaction runs
through `FastRun.runTransaction` (Jaune's traced runner with one jump-destination table per
frame), whose result carries `erases : value = Transaction.run block state bout tx index`, so the
prefix that follows is `Body.step`'s for that transaction; the trace's events go to a caller's
sink, which only observes.
-/

namespace Dreggference.Evm.Recording

open Jaune Lean

/-! ## Bytes, hex and RLP framing -/

/-- Big-endian bytes `b[off] .. b[off + n - 1]` as a number. -/
def beNat (b : ByteArray) (off n : Nat) : Nat := Id.run do
  let mut acc := 0
  for i in [off:off + n] do
    acc := acc * 256 + (b.get! i).toNat
  return acc

/-- The RLP item starting at `i`: whether it is a list, where its body starts, how long it is.
A single byte below `0x80` is its own body. -/
def rlpHead (b : ByteArray) (i : Nat) : Except String (Bool × Nat × Nat) := do
  if i ≥ b.size then throw "rlp: an item starts past the end"
  let x := (b.get! i).toNat
  if x < 0x80 then return (false, i, 1)
  if x < 0xb8 then return (false, i + 1, x - 0x80)
  if x < 0xc0 then
    let n := x - 0xb7
    return (false, i + 1 + n, beNat b (i + 1) n)
  if x < 0xf8 then return (true, i + 1, x - 0xc0)
  let n := x - 0xf7
  return (true, i + 1 + n, beNat b (i + 1) n)

/-- A concatenation of RLP items, cut into the encodings of its items. -/
def splitItems (b : ByteArray) : Except String (Array ByteArray) := do
  let mut out : Array ByteArray := #[]
  let mut i := 0
  for _ in [0:b.size] do
    if i ≥ b.size then break
    let (_, start, len) ← rlpHead b i
    let stop := start + len
    if stop > b.size then throw "rlp: an item runs past the end"
    out := out.push (b.extract i stop)
    i := stop
  if i ≠ b.size then throw "rlp: trailing bytes"
  return out

def hexBytes (s : String) : Except String Bytes :=
  match T8n.hexToBytes? s with
  | some b => .ok b
  | none => .error s!"not an even-length 0x-prefixed hex string: {s.take 20}"

def hexNat (s : String) : Except String Nat :=
  match T8n.hexToNat? s with
  | some n => .ok n
  | none => .error s!"not a hex quantity: {s.take 20}"

def keccakNat (b : ByteArray) : Nat := (ByteArray.keccak 0 b.size b).toNat

/-- The root of the empty trie: the Keccak of the empty string's encoding `0x80`. -/
def emptyRoot : Nat := (Bytes.keccak [0x80]).toNat

/-- The Keccak of the empty string: the code hash of an account without code. -/
def emptyCodeHash : Nat := (Bytes.keccak []).toNat

/-- A number as 32 big-endian bytes. -/
def word32 (n : Nat) : Bytes := (List.range 32).reverse.map fun i => (n / 256 ^ i).toUInt8

/-! ## Trie lookups over a node set -/

/-- Trie nodes by the Keccak of their encoding. -/
abbrev Nodes := Std.HashMap Nat ByteArray

def Nodes.ofConcat (b : ByteArray) : Except String Nodes := do
  let items ← splitItems b
  let mut m : Nodes := Std.HashMap.emptyWithCapacity items.size
  for it in items do
    m := m.insert (keccakNat it) it
  return m

/-- The nibbles of a key. -/
def nibbles (key : Bytes) : Array UInt8 :=
  key.foldl (fun (a : Array UInt8) (x : UInt8) => (a.push (x >>> 4)).push (x &&& 15)) #[]

/-- A hex-prefix path: its nibbles, and whether it ends a leaf. -/
def hexPrefix : Bytes → Except String (Array UInt8 × Bool)
  | [] => .error "trie: empty path"
  | f :: rest =>
    let flag := f >>> 4
    if flag > 3 then .error "trie: path flag above 3"
    else if flag &&& 1 == 0 && f &&& 15 != 0 then .error "trie: nonzero pad nibble"
    else
      let a0 : Array UInt8 := if flag &&& 1 == 1 then #[f &&& 15] else #[]
      .ok (rest.foldl (fun (a : Array UInt8) (x : UInt8) => (a.push (x >>> 4)).push (x &&& 15)) a0,
        flag &&& 2 == 2)

/-- Why a lookup stopped without an answer. -/
inductive LookupError where
  /-- The node set lacks the node with this Keccak. -/
  | missing (hash : Nat)
  | malformed (why : String)

def LookupError.render : LookupError → String
  | .missing h => s!"missing trie node 0x{String.ofList (Nat.toDigits 16 h)}"
  | .malformed w => w

/-- A child reference: inline, by hash, or empty. -/
def resolve (nodes : Nodes) : Rlp.Item → Except LookupError (Option Rlp.Item)
  | .list l => .ok (some (.list l))
  | .bytes [] => .ok none
  | .bytes h =>
    if h.length = 32 then
      let k := Bytes.toNat h
      match nodes[k]? with
      | none => .error (.missing k)
      | some enc =>
        match Bytes.toRlpItem? enc.toList with
        | some it => .ok (some it)
        | none => .error (.malformed "trie: a node is not one RLP item")
    else .error (.malformed "trie: a reference is neither inline, empty nor 32 bytes")

/-- The value at `key` in the trie with root `root`: `none` when the trie proves it absent. -/
def lookup (nodes : Nodes) (root : Nat) (key : Bytes) : Except LookupError (Option Bytes) := do
  if root == emptyRoot then return none
  let path := nibbles key
  let mut cur ← resolve nodes (.bytes (word32 root))
  let mut d := 0
  for _ in [0:path.size + 2] do
    match cur with
    | none => return none
    | some (.bytes _) => throw (.malformed "trie: a node is a byte string")
    | some (.list l) =>
      match l with
      | [.bytes p, child] =>
        let (ns, leaf) ← match hexPrefix p with
          | .ok x => pure x
          | .error e => throw (.malformed e)
        if leaf then
          if path.extract d path.size == ns then
            match child with
            | .bytes v => return some v
            | .list _ => throw (.malformed "trie: a leaf value is a list")
          else return none
        if path.extract d (d + ns.size) != ns then return none
        d := d + ns.size
        cur ← resolve nodes child
      | _ =>
        if l.length != 17 then throw (.malformed "trie: a node is neither a branch nor a pair")
        if d == path.size then
          match l.getLast? with
          | some (.bytes []) => return none
          | some (.bytes v) => return some v
          | _ => throw (.malformed "trie: a branch value is a list")
        match l[path[d]!.toNat]? with
        | some r => cur ← resolve nodes r
        | none => throw (.malformed "trie: branch child out of range")
        d := d + 1
  throw (.malformed "trie: deeper than its key")

/-! ## Accounts -/

/-- An account as the state trie stores it. -/
structure TrieAccount where
  nonce : Nat
  balance : Nat
  storageRoot : Nat
  codeHash : Nat
deriving BEq, Repr

def TrieAccount.decode (enc : Bytes) : Except String TrieAccount :=
  match Bytes.toRlpItem? enc with
  | some (.list [.bytes n, .bytes b, .bytes s, .bytes c]) =>
    if s.length = 32 ∧ c.length = 32 then
      .ok ⟨Bytes.toNat n, Bytes.toNat b, Bytes.toNat s, Bytes.toNat c⟩
    else .error "account roots are not 32 bytes"
  | _ => .error "an account is not a four-item list"

/-- A slot value as a storage trie stores it: the RLP of the trimmed word. -/
def decodeSlot (enc : Bytes) : Except String Nat :=
  match Bytes.toRlpItem? enc with
  | some (.bytes v) => .ok (Bytes.toNat v)
  | _ => .error "a slot value is not a byte string"

/-- One account of the touched set and its touched slots. -/
structure Touched where
  address : Address
  slots : Array U256

/-- An account and slots as a trie proves them: `none` for an absent account; each slot's value
(zero when absent). -/
structure Proven where
  account : Option TrieAccount
  slots : Array (U256 × Nat)

def addressKey (a : Address) : Bytes := (Bytes.keccak a.toBytes).toBytes
def slotKey (k : U256) : Bytes := (Bytes.keccak k.toBytes).toBytes

def prove (nodes : Nodes) (root : Nat) (t : Touched) : Except LookupError Proven := do
  let acc ← match ← lookup nodes root (addressKey t.address) with
    | none => pure none
    | some enc => match TrieAccount.decode enc with
      | .ok a => pure (some a)
      | .error e => throw (.malformed e)
  let sroot := acc.map (·.storageRoot) |>.getD emptyRoot
  let mut slots := Array.mkEmpty t.slots.size
  for k in t.slots do
    let v ← match ← lookup nodes sroot (slotKey k) with
      | none => pure 0
      | some enc => match decodeSlot enc with
        | .ok v => pure v
        | .error e => throw (.malformed e)
    slots := slots.push (k, v)
  return ⟨acc, slots⟩

/-! ## The recording -/

/-- A receipt as recorded: transaction type, status, cumulative gas, logs. -/
structure RecReceipt where
  type : Nat
  status : Bool
  cumulativeGasUsed : Nat
  logs : Array Log

structure Loaded where
  number : Nat
  fork : Fork
  /-- Headers `N-256 ..= N`, oldest first. -/
  headers : Array Header
  block : BlockContext
  transactions : Array Bytes
  withdrawals : List Withdrawal
  receipts : Array RecReceipt
  touched : Array Touched
  /-- `pre.nodes`; with `post.nodes` added, `both`. -/
  pre : Nodes
  both : Nodes
  codes : Std.HashMap Nat ByteArray
  preRoot : Nat
  postRoot : Nat

def jstr (j : Json) (k : String) : Except String String := j.getObjValAs? String k
def jnat (j : Json) (k : String) : Except String Nat := j.getObjValAs? Nat k
def jarr (j : Json) (k : String) : Except String (Array Json) := do (← j.getObjVal? k).getArr?

def readLog (j : Json) : Except String Log := do
  let a ← hexBytes (← jstr j "address")
  let some address := Bytes.toAddress? a | throw "log address is not 20 bytes"
  let topics ← (← jarr j "topics").toList.mapM fun t => do
    let b ← hexBytes (← t.getStr?)
    pure b.toU256
  return ⟨address, topics, ← hexBytes (← jstr j "data")⟩

def readReceipt (j : Json) : Except String RecReceipt := do
  return ⟨← jnat j "type", (← jnat j "status") == 1, ← jnat j "cumulativeGasUsed",
    ← (← jarr j "logs").mapM readLog⟩

def readWithdrawal (j : Json) : Except String Withdrawal := do
  let a ← hexBytes (← jstr j "address")
  let some address := Bytes.toAddress? a | throw "withdrawal address is not 20 bytes"
  return ⟨(← jnat j "index").toUInt64, (← jnat j "validator").toUInt64, address,
    (← jnat j "amount").toU256⟩

def readTouched (j : Json) : Except String Touched := do
  let a ← hexBytes (← jstr j "address")
  let some address := Bytes.toAddress? a | throw "touched address is not 20 bytes"
  let slots ← (← jarr j "slots").mapM fun s => do pure (← hexBytes (← s.getStr?)).toU256
  return ⟨address, slots⟩

def decodeHeader (enc : Bytes) : Except String Header :=
  match Bytes.toRlpItem? enc with
  | none => .error "a header is not one RLP item"
  | some it => match it.toExceptHeader with
    | .ok h => .ok h
    | .error _ => .error "a header does not decode under Jaune's header decoding"

/-- The block context of header `h` under `fork`, with `hashes` the `BLOCKHASH` window. -/
def blockContext (fork : Fork) (h : Header) (hashes : List Hash32) : BlockContext :=
  { fork, chainId := 1, gasLimit := h.gasLimit, blockHashes := hashes, coinbase := h.coinbase,
    number := h.number, baseFeePerGas := h.baseFeePerGas.getD 0, timestamp := h.timestamp.toU256,
    prevRandao := h.prevRandao, excessBlobGas := h.excessBlobGas.getD 0,
    parentBeaconBlockRoot := h.parentBeaconBlockRoot.getD 0 }

def readFileBin (p : System.FilePath) : IO ByteArray := IO.FS.readBinFile p

def liftE {α : Type} (what : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {e}")

/-- Read the recording in `dir`. -/
def load (dir : System.FilePath) : IO Loaded := do
  let text ← IO.FS.readFile (dir / "block.json")
  let j ← liftE "block.json" (Json.parse text)
  let number ← liftE "number" (jnat j "number")
  let hs ← liftE "headers" (jarr j "headers")
  let headers ← liftE "headers" (hs.mapM fun h => do decodeHeader (← hexBytes (← h.getStr?)))
  for (a, b) in headers.toList.zip headers.toList.tail do
    if b.parentHash != a.hash then
      throw (IO.userError s!"header {b.number} does not name its parent's hash")
  let (some parent, some h) := (headers[headers.size - 2]?, headers.back?)
    | throw (IO.userError "fewer than two headers")
  if h.number != number then throw (IO.userError "the last header is not block N")
  if (h.hash.toBytes.foldl (fun a x => a * 256 + x.toNat) 0) !=
      (← liftE "hash" (do hexNat (← jstr j "hash"))) then
    throw (IO.userError "header N does not hash to the recorded hash")
  let fork ← match mainnetChainConfig.forkAt h.number h.timestamp with
    | .ok f => pure f
    | .error _ => throw (IO.userError "Jaune's mainnet schedule has no fork for block N")
  let hashes := (headers.extract 0 (headers.size - 1)).toList.map Header.hash
  let window := hashes.drop (hashes.length - 256)
  let block := blockContext fork h window
  let txs ← liftE "transactions" (do (← jarr j "transactions").mapM fun t => do hexBytes (← t.getStr?))
  let withdrawals ← liftE "withdrawals" (do (← jarr j "withdrawals").toList.mapM readWithdrawal)
  let receipts ← liftE "receipts" (do (← jarr j "receipts").mapM readReceipt)
  let touched ← liftE "touched" (do (← jarr j "touched").mapM readTouched)
  let pre ← liftE "pre.nodes" (Nodes.ofConcat (← readFileBin (dir / "pre.nodes")))
  let post ← liftE "post.nodes" (Nodes.ofConcat (← readFileBin (dir / "post.nodes")))
  let both := post.fold (fun m k v => m.insert k v) pre
  let codeItems ← liftE "codes.bin" (splitItems (← readFileBin (dir / "codes.bin")))
  let mut codes : Std.HashMap Nat ByteArray := Std.HashMap.emptyWithCapacity codeItems.size
  for c in codeItems do
    let (_, start, len) ← liftE "codes.bin" (rlpHead c 0)
    let code := c.extract start (start + len)
    codes := codes.insert (keccakNat code) code
  return { number, fork, headers, block, transactions := txs, withdrawals,
           receipts, touched, pre, both, codes, preRoot := parent.stateRoot.toNat,
           postRoot := h.stateRoot.toNat }

/-- The pre-state of the touched set, and per account what the trie proves. -/
def preState (r : Loaded) : Except String State := do
  let mut st : State := ∅
  for t in r.touched do
    let p ← match prove r.pre r.preRoot t with
      | .ok p => pure p
      | .error e => throw s!"pre-state of 0x{t.address.toHex}: {e.render}"
    match p.account with
    | none => pure ()
    | some a =>
      let code ← if a.codeHash == emptyCodeHash then pure ByteArray.empty else
        match r.codes[a.codeHash]? with
        | some c => pure c
        | none => throw s!"the code of 0x{t.address.toHex} is not recorded"
      let storage : Storage := p.slots.foldl
        (fun s (k, v) => if v == 0 then s else s.insert k v.toU256) Storage.empty
      st := st.insert t.address ⟨a.nonce.toUInt64, a.balance.toU256, storage, code⟩
  return st

/-! ## Running the block -/

/-- A signed transaction as `eth_getRawTransaction*` gives it: a legacy transaction is its RLP
list, a typed one its EIP-2718 envelope. Each goes through Jaune's strict decoder for that
slot form (`Rlp.Item.toExceptTransaction`). -/
def decodeRaw (raw : Bytes) : Except TransitionError Jaune.Transaction :=
  match raw with
  | b :: _ =>
    if b ≥ 0xc0 then
      match Bytes.toRlpItem? raw with
      | some it => it.toExceptTransaction
      | none => .error (.decode (DecodeError.structure "legacy transaction" "not one RLP item"))
    else Bytes.toExceptTransaction raw
  | [] => Bytes.toExceptTransaction raw

/-- One transaction's replay. -/
structure TxRun where
  index : Nat
  /-- Jaune's rejection, rendered, when it did not accept the transaction. -/
  rejected : Option String
  status : Bool := false
  cumulativeGasUsed : Nat := 0
  logs : List Log := []

def stepOrThrow (block : BlockContext) (p : Body.Prefix) (op : BodyOperation) (what : String) :
    IO Body.Prefix :=
  match Body.step block p op with
  | .ok q => pure q
  | .error e => throw (IO.userError s!"{what}: {e.render}")

/-- Run the recorded block on `state`, with `sink` observing every transaction's trace from
`init`, and `done` taking each transaction's replay and observations as it finishes (so a caller
can keep what it needs of a trace and drop the rest). -/
def replay {σ τ : Type} (r : Loaded) (state : State) (sink : Nat → Trace.Event → StateM σ Unit)
    (init : Nat → σ) (done : TxRun → σ → IO τ) : IO (Array τ × Body.Prefix) := do
  let block := r.block
  let mut p := Body.Prefix.init state
  for op in T8n.preExecutionOperations block do
    p ← stepOrThrow block p op "pre-execution system call"
  let mut out : Array τ := Array.mkEmpty r.transactions.size
  let mut accepted := 0
  for raw in r.transactions, i in [0:r.transactions.size] do
    match decodeRaw raw with
    | .error e => out := out.push (← done ⟨i, some s!"decode: {e.render}", false, 0, []⟩ (init i))
    | .ok tx =>
      let (cert, obs) := (FastRun.runTransaction (m := StateM σ) (sink i) (fun _ => pure ()) block
        p.state p.toBlockOutput tx accepted s!"tx{i}").run (init i)
      match cert.value with
      | .error e => out := out.push (← done ⟨i, some e.render, false, 0, []⟩ obs)
      | .ok (res, bout) =>
        p := Body.Prefix.ofBlockOutput res.state bout
        accepted := accepted + 1
        let rc := res.receipt.2
        out := out.push (← done ⟨i, none, rc.status, rc.cumulativeGasUsed, rc.logs⟩ obs)
  for op in T8n.postExecutionOperations block accepted r.withdrawals none [] do
    p ← stepOrThrow block p op "withdrawals"
  if block.rules.header.requestsHash then
    for op in T8n.requestOperations block accepted do
      p ← stepOrThrow block p op "request calls"
  p ← stepOrThrow block p .buildAccessList "block access list"
  p ← stepOrThrow block p .checkAccessListLimit "block access list limit"
  return (out, p)

end Dreggference.Evm.Recording
