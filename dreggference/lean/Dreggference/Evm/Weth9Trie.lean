-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TrieCircuit

/-!
# The WETH9 transfer's storage writes as update circuits

The WETH9 token on the anvil node of `dreggference/fixtures/evm/weth9-transfer-anvil.json`
holds two balances (`StateTrie.slotA`, the sender, and `slotB`, the recipient). Their trie keys
differ in the first nibble, so the storage trie is a branch over two leaves. The transfer writes
`slotA` and then `slotB`; each write is one `TrieCircuit.Update`: the root branch opened at the
written key's first nibble, the other child a stub, and the leaf's 63-nibble path, with 8-byte
balances before and after. `updA_key` and `updB_key` say the shapes' keys are the slots' trie
keys (Keccak-256 of the slot, evaluated by the kernel).

`stubWords` and `pubWords` compute a circuit's private and public words from a trie that holds
the whole storage, for the emitter (`Weth9Emit`).
-/

namespace Dreggference.Evm.Weth9Trie
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieCircuit
set_option autoImplicit false

/-- The root branch's children: the two balance leaves. -/
def kidsAB : List Bool := (List.range 16).map fun j =>
  j = (slotKey slotA).headD 0 ∨ j = (slotKey slotB).headD 0

/-- An 8-byte balance written over an 8-byte balance under the root branch. -/
def updOf (slot : Nat) : Update :=
  { levels := [.branch ((slotKey slot).headD 0) kidsAB], leaf := (slotKey slot).drop 1, len := 8, len' := 8 }

def updA : Update := updOf slotA
def updB : Update := updOf slotB

/-! ## Witness words from a trie holding the whole storage -/

/-- Little-endian 64-bit words of a byte string, 8 bytes each. -/
def leWords (bs : Raw) : List UInt64 :=
  (List.range (bs.length / 8)).map fun i =>
    ((bs.drop (8 * i)).take 8).foldr (fun b acc => acc * 256 + b.toUInt64) 0

/-- The stub words of an update's levels read off the trie `t` (64 per level: child `j`'s
digest at words `4 j ..< 4 j + 4`, zero where a child is opened or empty). -/
def stubWords : Node → List Level → List UInt64
  | _, [] => []
  | .branch cs, .branch i ks :: ls =>
    ((List.range 16).flatMap fun j =>
      if j ≠ i ∧ ks.getD j false then leWords (kec (cs.getD j .empty).enc) else List.replicate 4 0) ++
      stubWords (cs.getD i .empty) ls
  | .ext _ c, .ext _ :: ls => List.replicate 64 0 ++ stubWords c ls
  | _, _ :: _ => []

/-- The 32-byte digest a parent holds for a hashed child: a stub's own digest, else Keccak-256
of the child's encoding. -/
def digestOf : Node → Raw
  | .stub r => r.drop 1
  | n => kec n.enc

/-- The child digests of every level of the path to `key` in the trie `t`, for a circuit that
takes the key from its witness (`TrieKey.chain2K`): 64 words per level, child `j`'s digest at
words `4 j ..< 4 j + 4` for every child the pattern holds, the one on the path included. -/
def kidWords : Node → List Nat → List (List Bool) → List UInt64
  | .branch cs, i :: key, ks :: rest =>
    ((List.range 16).flatMap fun j =>
      if ks.getD j false then leWords (digestOf (cs.getD j .empty)) else List.replicate 4 0) ++
      kidWords (cs.getD i .empty) key rest
  | _, _, _ => []

/-- A path of full branches from level `d` to `depth` along `key`, every other child a stub with
a deterministic digest, ending in the leaf holding `v`. -/
def deepPath (key : List Nat) (depth : Nat) (v : Nat) : Nat → Nat → Node
  | 0, _ => .leaf (key.drop depth) (rlpBytes (beBytes v))
  | n + 1, d => .branch ((List.range 16).map fun j =>
      if j = key.getD d 0 then deepPath key depth v n (d + 1)
      else .stub (rlpBytes (kec [UInt8.ofNat d, UInt8.ofNat j, UInt8.ofNat (key.getD 0 0)])))

/-- A storage trie holding the two balances each under `depth` full branches, for measuring a
transfer at mainnet depth: the root branch opens both paths, every other child is a stub. -/
def deepStorage (depth balA balB : Nat) : Node :=
  let ka := slotKey slotA
  let kb := slotKey slotB
  .branch ((List.range 16).map fun j =>
    if j = ka.getD 0 0 then deepPath ka depth balA (depth - 1) 1
    else if j = kb.getD 0 0 then deepPath kb depth balB (depth - 1) 1
    else .stub (rlpBytes (kec [0, UInt8.ofNat j])))

/-- Little-endian limbs of a 256-bit value. -/
def limbs (n : Nat) : List UInt64 := (List.range 4).map fun i => UInt64.ofNat (n / 2 ^ (64 * i))

/-- The public words of an update from the trie `t`: its root, the root after writing `v'` at
the key, the value it holds at the key, and `v'`. -/
def pubWords (U : Update) (t : Node) (v v' : Nat) : Option (List UInt64) := do
  let t' ← t.store U.key v'
  return leWords (rootOf t) ++ leWords (rootOf t') ++ limbs v ++ limbs v'

/-- The anvil storage after the sender's write. -/
def fixtureMid : Option Node := fixturePre.bind (·.store (slotKey slotA) 0x30927f74c9de0000)

#guard (fixturePre.bind fun t => pubWords updA t 0x4563918244f40000 0x30927f74c9de0000).map (·.length) = some 16

/-! ## The same write at mainnet depth

WETH9's storage on mainnet holds millions of balances, so a balance leaf sits under about six
full branches. `updDeep` is the sender's write under six branches whose other fifteen children
are all hashed: the circuit a mainnet transfer's storage write needs, up to the stub digests,
which the witness supplies. `deepWitness` gives deterministic stub digests and the public words
the model computes for them (`build` over those digests). -/

def updDeep : Update :=
  { levels := ((slotKey slotA).take 6).map fun i => .branch i (List.replicate 16 true),
    leaf := (slotKey slotA).drop 6, len := 8, len' := 8 }

-- Checking the shapes together lets the kernel share the reductions of both slot keys
-- across the two fixture writes and the six-branch write.
set_option maxRecDepth 100000 in
private theorem storage_facts :
    (updA.ok = true ∧ updA.key = slotKey slotA ∧ updA.key.length = 64 ∧ Nibs updA.key) ∧
    (updB.ok = true ∧ updB.key = slotKey slotB ∧ updB.key.length = 64 ∧ Nibs updB.key) ∧
    (updDeep.ok = true ∧ updDeep.key = slotKey slotA) := by
  unfold Nibs
  decide +kernel

theorem updA_ok : updA.ok = true := storage_facts.1.1

theorem updB_ok : updB.ok = true := storage_facts.2.1.1

theorem updA_key : updA.key = slotKey slotA ∧ updA.key.length = 64 ∧ Nibs updA.key :=
  storage_facts.1.2

theorem updB_key : updB.key = slotKey slotB ∧ updB.key.length = 64 ∧ Nibs updB.key :=
  storage_facts.2.1.2

theorem updDeep_ok : updDeep.ok = true := storage_facts.2.2.1

theorem updDeep_key : updDeep.key = slotKey slotA := storage_facts.2.2.2

/-- Witness words from private words laid out after the 16 public words. -/
def wOf (sec : List UInt64) : Nat → BitVec 64 := fun i => if 16 ≤ i then (sec.getD (i - 16) 0).toBitVec else 0

/-- Stub digests `kec [d, j]` at every level and child, and the public words of writing `v'`
over `v`. -/
def deepWitness (U : Update) (v v' : Nat) : List UInt64 × List UInt64 :=
  let sec := (List.range U.levels.length).flatMap fun d =>
    (List.range 16).flatMap fun j => leWords (kec [UInt8.ofNat d, UInt8.ofNat j])
  let w := wOf sec
  let pre := build w 16 0 U.levels (leafNode U.leaf v)
  let post := build w 16 0 U.levels (leafNode U.leaf v')
  (leWords (rootOf pre) ++ leWords (rootOf post) ++ limbs v ++ limbs v', sec)

/-! ## The token's account at mainnet depth

A transfer leaves WETH9's nonce, balance and code as they are and replaces its storage root.
`acctDeep` is that account update under seven full branches of the state trie (mainnet holds
some 300 million accounts), at the trie key of WETH9's mainnet address, with its code hash. -/

/-- WETH9's mainnet address. -/
def weth9Address : Raw :=
  [0xC0, 0x2a, 0xaA, 0x39, 0xb2, 0x23, 0xFE, 0x8D, 0x0A, 0x0e, 0x5C, 0x4F, 0x27, 0xeA, 0xD9, 0x08,
    0x3C, 0x75, 0x6C, 0xc2]

/-- The state-trie key of an address: the nibbles of its Keccak-256. -/
def addrKey (a : Raw) : List Nat := (Trie.nibbles (kec a)).map (·.toNat)

def acctDeep : AcctUpdate :=
  { levels := ((addrKey weth9Address).take 7).map fun i => .branch i (List.replicate 16 true),
    leaf := (addrKey weth9Address).drop 7,
    acct := ⟨1, 2900000 * 10 ^ 18, Trie.word 0xd0a06b12ac47863b5c7be4185c2deaad1c61557033f56c7d4ea74429cbb25e23⟩ }

set_option maxRecDepth 100000 in
private theorem account_facts : acctDeep.ok = true ∧ acctDeep.key = addrKey weth9Address := by
  decide +kernel

theorem acctDeep_ok : acctDeep.ok = true := account_facts.1

theorem acctDeep_key : acctDeep.key = addrKey weth9Address := account_facts.2

#assert_std_axioms updA_ok updB_ok updA_key updB_key updDeep_ok updDeep_key acctDeep_ok acctDeep_key

/-- Stub digests `kec [d, j, 1]`, and the public words of replacing storage root `s` by `s'`. -/
def acctWitness (U : AcctUpdate) (s s' : Raw) : List UInt64 × List UInt64 :=
  let sec := (List.range U.levels.length).flatMap fun d =>
    (List.range 16).flatMap fun j => leWords (kec [UInt8.ofNat d, UInt8.ofNat j, 1])
  let w := wOf sec
  let pre := build w 16 0 U.levels (acctNode U.leaf U.acct s)
  let post := build w 16 0 U.levels (acctNode U.leaf U.acct s')
  (leWords (rootOf pre) ++ leWords (rootOf post) ++ leWords s ++ leWords s', sec)

#guard (let w := acctWitness acctDeep (kec [1]) (kec [2]); (w.1.length, w.2.length)) = (16, 448)

#guard (let w := deepWitness updDeep 0x4563918244f40000 0x30927f74c9de0000; (w.1.length, w.2.length)) =
  (16, 384)
#guard (fixtureMid.map fun t => (stubWords t updB.levels).length) = some 64

end Dreggference.Evm.Weth9Trie
