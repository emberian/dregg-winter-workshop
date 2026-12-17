-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Recording
import Dreggference.Evm.StateHolds
import Jaune.MessageCall.Trace

/-!
# A recorded block's state access: opened once per block against once per transaction

The measurement behind `BlockTrie.block_root`. For a block recorded by `consensus/ethcap`
(`Recording.load`), it rebuilds the state trie under header `N - 1`'s state root and the touched
accounts' storage tries from the recorded nodes (`trieOf`), replays the block with Jaune (each
transaction through `FastRun.runTransaction`, which is `Transaction.run`, its trace observed),
applies each operation's changes to the tries (`applyStep`), and checks the root after the block
is header `N`'s.

For each transaction it collects the keys it touches (`Reach`: the accounts of every frame it
entered, every account a `BALANCE`, `EXTCODE*`, `SELFDESTRUCT` or call names, every slot an
`SLOAD` or `SSTORE` names, the sender, the target and the coinbase, and every account or slot whose
word changed) and the keys it changes. A trie node is hashed when the proof checks it: the root,
and every node whose encoding is at least 32 bytes (shorter ones sit inside their parent's
encoding). One Keccak-f[1600] absorbs 136 bytes, so a node of `L` bytes costs `L / 136 + 1`
permutations (`perms`): a full branch of 532 bytes, four.

Three ways to open the state, each counted in Keccak-f permutations (`Cost`):

* per key, per transaction (today's one-key circuits): every touched key's path before the
  transaction and, if the key changes, after it; a slot's path is its storage trie's and its
  account's;
* per transaction, shared: each distinct node on the transaction's touched paths once before, and
  each distinct node on its changed paths once after;
* per block, shared: each distinct node on the block's touched paths once in the parent's trie,
  and each distinct node on the paths of the keys whose word the block changes once in the trie
  after the block (`BlockTrie`'s `P` and `P'`).

Beside them: the key derivations (one permutation per address or slot key), and what execution
itself asks for: every `KECCAK256` instruction (`size / 136 + 1` permutations) and the hash of
every code a frame runs.
-/

namespace Dreggference.Evm.BlockAccess
open Jaune Recording
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie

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

/-- The root digest of a trie: a stub's digest, or the Keccak of the encoding. -/
def digestOf : Node → Raw
  | .stub r => r.drop 1
  | n => kec n.enc

/-! ## Encoding lengths without hashing -/

def hdrLen (len : Nat) : Nat := if len < 56 then 1 else 1 + (beBytes len).length

def bytesLen (b : Raw) : Nat := (rlpBytes b).length

/-- The length of a node's encoding, capped at 32 (`32` means "32 or more", referenced by its
digest). Stops descending once the length reaches 32. -/
partial def capLen : Node → Nat
  | .empty => 1
  | .stub r => min r.length 32
  | .leaf p v =>
    let body := bytesLen (hp p true) + bytesLen v
    min (hdrLen body + body) 32
  | .ext p c =>
    let body := bytesLen (hp p false) + refLen c
    min (hdrLen body + body) 32
  | .branch cs => Id.run do
    let mut body := 1
    for c in cs do
      body := body + refLen c
      if body ≥ 32 then return 32
    return min (hdrLen body + body) 32
where
  /-- The length of a child's reference in its parent's encoding. -/
  refLen : Node → Nat
    | .empty => 1
    | .stub r => r.length
    | c => let l := capLen c; if l < 32 then l else 33

/-- The exact length of a node's encoding, its children taken by reference. -/
def encLen : Node → Nat
  | .empty => 1
  | .stub r => r.length
  | .leaf p v => let body := bytesLen (hp p true) + bytesLen v; hdrLen body + body
  | .ext p c => let body := bytesLen (hp p false) + capLen.refLen c; hdrLen body + body
  | .branch cs => let body := cs.foldl (fun s c => s + capLen.refLen c) 1; hdrLen body + body

/-- Keccak-f[1600] permutations to hash `L` bytes: 136 bytes a permutation, at least one byte of
padding. -/
def perms (L : Nat) : Nat := L / 136 + 1

/-- The hashed nodes on the walk to `key`: each with its nibble prefix and its encoding length.
The root is hashed whatever its length; a node below it only when its encoding is 32 bytes or
more. The walk stops where the key leaves the trie. -/
partial def walk (t : Node) (key : List Nat) : Array (List Nat × Nat) :=
  go t [] key true #[]
where
  go (t : Node) (pre key : List Nat) (root : Bool) (acc : Array (List Nat × Nat)) : Array (List Nat × Nat) :=
    match t with
    | .empty | .stub _ => acc
    | _ =>
      let acc := if root || capLen t ≥ 32 then acc.push (pre, encLen t) else acc
      match t, key with
      | .branch cs, i :: k => go (cs.getD i .empty) (pre ++ [i]) k false acc
      | .ext p c, k => if p.isPrefixOf k then go c (pre ++ p) (k.drop p.length) false acc else acc
      | _, _ => acc

/-! ## The state as tries -/

/-- The touched accounts' storage tries. -/
abbrev Stores := Std.HashMap Address Node

def addrKey (a : Address) : List Nat := StateHolds.addrKey a
def slotKeyOf (x : U256) : List Nat := StateTrie.slotKey x.toNat

/-- An account's leaf value with storage root `sroot`. -/
def leafOf (acc : Account) (sroot : Raw) : Raw :=
  TrieAcct.acctVal acc.nonce.toNat acc.balance.toNat sroot (kec acc.code.data.toList)

/-- What changed between two states, over the keys `accts` and `slots`: the accounts whose leaf
changed (nonce, balance, code or a slot) and the slots whose word changed. -/
def changed (accts : Array Address) (slots : Array (Address × U256)) (s s' : State) :
    Array Address × Array (Address × U256) :=
  let cs := slots.filter fun (a, k) => (s.get a).storage.get k != (s'.get a).storage.get k
  let ca := accts.filter fun a =>
    let x := s.get a; let y := s'.get a
    x.nonce != y.nonce || x.balance != y.balance || x.code != y.code || cs.any (·.1 == a)
  (ca, cs)

/-- Apply the changes to the tries. -/
def applyChanges (ca : Array Address) (cs : Array (Address × U256)) (s' : State) (T : Node) (S : Stores) :
    Except String (Node × Stores) := do
  let mut T := T
  let mut S := S
  for (a, k) in cs do
    match (S.getD a .empty).store (slotKeyOf k) ((s'.get a).storage.get k).toNat with
    | some st' => S := S.insert a st'
    | none => throw s!"storage of 0x{a.toHex}: slot 0x{k.toHex} meets a stub"
  for a in ca do
    let acc' := s'.get a
    if decide acc'.isEmpty then
      match T.del (addrKey a) with
      | some T' => T := T'
      | none => throw s!"removing 0x{a.toHex} meets a stub"
    else
      match T.put (addrKey a) (leafOf acc' (digestOf (S.getD a .empty))) with
      | some T' => T := T'
      | none => throw s!"writing 0x{a.toHex} meets a stub"
  return (T, S)

/-! ## Costs -/

/-- Keccak-f permutations, by what they hash. -/
structure Cost where
  before : Nat := 0
  after : Nat := 0
  nodesBefore : Nat := 0
  nodesAfter : Nat := 0
  deriving Inhabited

def Cost.total (c : Cost) : Nat := c.before + c.after

instance : Add Cost := ⟨fun a b => ⟨a.before + b.before, a.after + b.after, a.nodesBefore + b.nodesBefore,
  a.nodesAfter + b.nodesAfter⟩⟩

/-- A trie a node belongs to: the state trie (`none`) or an account's storage trie. -/
abbrev NodeId := Option Address × List Nat

/-- Distinct hashed nodes on the walks to the keys, and their permutations. -/
def shared (T : Node) (S : Stores) (accts : Array Address) (slots : Array (Address × U256)) : Nat × Nat := Id.run do
  let mut seen : Std.HashSet NodeId := {}
  let mut n := 0
  let mut p := 0
  let owners := slots.map (·.1)
  for a in accts ++ owners do
    for (pre, len) in walk T (addrKey a) do
      unless seen.contains (none, pre) do
        seen := seen.insert (none, pre); n := n + 1; p := p + perms len
  for (a, k) in slots do
    for (pre, len) in walk (S.getD a .empty) (slotKeyOf k) do
      unless seen.contains (some a, pre) do
        seen := seen.insert (some a, pre); n := n + 1; p := p + perms len
  return (n, p)

/-- The permutations of one key's walk. -/
def pathPerms (T : Node) (key : List Nat) : Nat := (walk T key).foldl (fun s (_, l) => s + perms l) 0

/-- Per key: each touched account's path before, and after when it changes; each touched slot's
storage path and its account's path before, and both after when it changes. -/
def perKey (T S : Node × Stores) (T' S' : Node × Stores) (accts : Array Address) (slots : Array (Address × U256))
    (ca : Array Address) (cs : Array (Address × U256)) : Nat := Id.run do
  let mut p := 0
  for a in accts do
    p := p + pathPerms T.1 (addrKey a)
    if ca.contains a then p := p + pathPerms T'.1 (addrKey a)
  for (a, k) in slots do
    p := p + pathPerms (S.2.getD a .empty) (slotKeyOf k) + pathPerms T.1 (addrKey a)
    if cs.contains (a, k) then
      p := p + pathPerms (S'.2.getD a .empty) (slotKeyOf k) + pathPerms T'.1 (addrKey a)
  return p

/-! ## What a transaction touches -/

/-- What a traced execution reached, and the Keccak it asked for. -/
structure Reach where
  accounts : Std.HashSet Address := {}
  slots : Std.HashSet (Address × U256) := {}
  /-- `KECCAK256` instructions and their permutations. -/
  sha3 : Nat := 0
  sha3Perms : Nat := 0
  /-- The codes its frames ran, by code hash, with their lengths. -/
  codes : Std.HashMap Nat Nat := {}

/-- The opcodes whose operand at stack position 0 (or 1, for the calls) names an account. -/
def accountOperand : UInt8 → Option Nat
  | 0x31 | 0x3b | 0x3c | 0x3f | 0xff => some 0
  | 0xf1 | 0xf2 | 0xf4 | 0xfa => some 1
  | _ => none

def Reach.note (r : Reach) : Trace.Event → Reach
  | .instruction _ _ before _ =>
    let code := before.context.code
    if before.pc < code.size then
      let op := code.get! before.pc
      let st := before.state.machine.stack
      match accountOperand op with
      | some i =>
        match st[i]? with
        | some w => { r with accounts := r.accounts.insert w.toAddress }
        | none => r
      | none =>
        if op == 0x54 || op == 0x55 then
          match st[0]? with
          | some k => { r with slots := r.slots.insert (before.context.recipient, k) }
          | none => r
        else if op == 0x20 then
          match st[1]? with
          | some n => { r with sha3 := r.sha3 + 1, sha3Perms := r.sha3Perms + perms n.toNat }
          | none => r
        else r
    else r
  | .entered _ f _ =>
    let c := f.message.context
    let accounts := (r.accounts.insert c.recipient).insert c.caller
    let accounts := match f.message.codeAddress with
      | some a => accounts.insert a
      | none => accounts
    let codes := if c.code.size > 0 then r.codes.insert (keccakNat c.code) c.code.size else r.codes
    { r with accounts, codes }
  | _ => r

end Dreggference.Evm.BlockAccess
