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

set_option maxRecDepth 100000 in
theorem updA_ok : updA.ok = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem updB_ok : updB.ok = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem updA_key : updA.key = slotKey slotA ∧ updA.key.length = 64 ∧ Nibs updA.key := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have : updA.key.all (· < 16) = true := by decide +kernel
  simpa [Nibs] using this

set_option maxRecDepth 100000 in
theorem updB_key : updB.key = slotKey slotB ∧ updB.key.length = 64 ∧ Nibs updB.key := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have : updB.key.all (· < 16) = true := by decide +kernel
  simpa [Nibs] using this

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

set_option maxRecDepth 100000 in
theorem updDeep_ok : updDeep.ok = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem updDeep_key : updDeep.key = slotKey slotA := by decide +kernel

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

#guard ((deepWitness updDeep 0x4563918244f40000 0x30927f74c9de0000).1.length,
  (deepWitness updDeep 0x4563918244f40000 0x30927f74c9de0000).2.length) = (16, 384)
#guard (fixtureMid.map fun t => (stubWords t updB.levels).length) = some 64

end Dreggference.Evm.Weth9Trie
