-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Weth9Tx

/-!
# A block of WETH9 transfers as one statement: what it says

`Weth9Tx.tx_root` is one transfer between two state roots. A sequence of transfers proved one
by one opens the token's account once per transfer and each balance's storage path twice per
transfer. A block of them can be proved with one opening per distinct balance and one of the
account: the balances between transfers are words of the witness, never of a trie. This module
is the statement of that rewriting, apart from any circuit: what such a proof establishes, in
the terms of the per-transaction statement.

* `TxAt AU r r' call` is `Weth9Tx.TxRoot` with the two state roots as bytes and the sixteen call
  words (call value, caller, amount, recipient) apart (`txRoot_iff`).
* `Chain AU r calls r'`: state roots exist between `r` and `r'`, one per call, each link a
  `TxAt`. This is what a receipt of the recursive cycle states of transfers proved one per step
  (`Weth9Cycle.transfers`).
* A block is `slots` (the distinct storage slots it touches, each with its word before the
  block and after) and `steps` (each transfer: which two slots, its call words, the two words it
  writes). `StepsRun`: each step's execution relation (`Runs`, the conclusion of
  `Weth9.transfer_of`) holds on the words the steps before it left. `Writes`: one storage write
  per slot from its first word to its last, in order, between storage roots. `AcctAt`: one
  update of the token's account between the two state roots.
-/

namespace Dreggference.Evm.Weth9Block
open Jaune Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.Sym Dreggference.Evm.Weth9 Dreggference.Evm.StateTrie Dreggference.Evm.TrieCircuit
open Dreggference.Evm.Weth9Tx
set_option autoImplicit false

/-- `Weth9Tx.TxRoot` between state roots `r` and `r'` for the call words `call`. -/
def TxAt (AU : AcctUpdate) (r r' : Raw) (call : List (BitVec 64)) : Prop :=
  ∀ T : Node, CanonRoot 64 T → Vals T → rootOf T = r →
    Collision ∨ ∃ S0 : Raw, T.get AU.key = some (some (acctRLP AU.acct S0)) ∧
      ∀ ST : Node, CanonRoot 64 ST → Vals ST → rootOf ST = S0 →
      ∀ ctx : CallContext, ctx.code = code → ∀ args : Bytes, args.length = 64 →
        ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args →
      ∀ s : Frame.State, s.machine.stack = [] → s.machine.memory = .empty →
      StorageOf ST (storeOf ctx s) →
      pubNat call 0 = ctx.value.toNat → pubNat call 1 = ctx.caller.toU256.toNat →
      pubNat call 2 = (Bytes.toU256 (ctx.calldata.sliceD 36 32 0)).toNat →
      pubNat call 3 = (Bytes.toU256 (ctx.calldata.sliceD 4 32 0)).toNat →
      Res.of (Frame.run ⟨0, ctx, s⟩) = .halted ∨
        ∃ e' ka a kb b, Res.of (Frame.run ⟨0, ctx, s⟩) = .finished (Nat.toU256 1).toBytes e' ∧
          storeOf ctx e' = applyPairs [(ka, a), (kb, b)] (storeOf ctx s) ∧
          ∀ ST' : Node, CanonRoot 64 ST' →
            (∀ k, k.length = 64 → ST'.get k =
              readAfter [(slotKey ka.toNat, a.toNat), (slotKey kb.toNat, b.toNat)] ST.get k) →
          ∀ T' : Node, CanonRoot 64 T' →
            (∀ k, k.length = 64 → T'.get k =
              if k = AU.key then some (some (acctRLP AU.acct (rootOf ST'))) else T.get k) →
          rootOf T' = r'

theorem pubNat_drop8 (vs : List (BitVec 64)) (j : Nat) : pubNat (vs.drop 8) j = pubNat vs (j + 2) := by
  unfold pubNat
  rw [List.drop_drop]
  congr 3
  omega

theorem txRoot_iff (AU : AcctUpdate) (pubIo : List (BitVec 64)) :
    TxRoot AU pubIo ↔ TxAt AU (pubBytes pubIo 0) (pubBytes pubIo 1) (pubIo.drop 8) := by
  unfold TxRoot TxAt
  simp only [pubNat_drop8]

/-- State roots exist between `r` and `r'`, one per call, each link a transfer. -/
inductive Chain (AU : AcctUpdate) : Raw → List (List (BitVec 64)) → Raw → Prop
  | nil (r : Raw) : Chain AU r [] r
  | cons {r mid r' : Raw} {call : List (BitVec 64)} {rest : List (List (BitVec 64))} :
      TxAt AU r mid call → Chain AU mid rest r' → Chain AU r (call :: rest) r'

/-- A distinct storage slot a block touches: the slot, its word before the block, its word
after. -/
structure Slot where
  slot : Nat
  first : Nat
  last : Nat
  deriving Inhabited

/-- One transfer of a block: the indices of the two slots it reads and writes, its sixteen call
words, and the two words it writes. -/
structure Step where
  a : Nat
  b : Nat
  call : List (BitVec 64)
  outA : Nat
  outB : Nat

/-- The slots' words after one step. -/
def Step.apply (t : Step) (cur : Nat → Nat) : Nat → Nat :=
  fun j => if j = t.b then t.outB else if j = t.a then t.outA else cur j

/-- The slots' words after the steps. -/
def after (cur : Nat → Nat) : List Step → Nat → Nat
  | [] => cur
  | t :: ts => after (t.apply cur) ts

/-- What the transfer path's rows establish for one step (the conclusion of
`Weth9.transfer_of`): every frame running the deployed WETH9 bytes on `transfer` call data with
these call words, over storage holding `inA` and `inB` at the two slots, halts exceptionally or
returns `1` having written `outA` and `outB` there. -/
def Runs (slotA slotB inA inB outA outB : Nat) (call : List (BitVec 64)) : Prop :=
  ∀ ctx : CallContext, ctx.code = code → ∀ args : Bytes, args.length = 64 →
    ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args →
  ∀ s : Frame.State, s.machine.stack = [] → s.machine.memory = .empty →
  pubNat call 0 = ctx.value.toNat → pubNat call 1 = ctx.caller.toU256.toNat →
  pubNat call 2 = (Bytes.toU256 (ctx.calldata.sliceD 36 32 0)).toNat →
  pubNat call 3 = (Bytes.toU256 (ctx.calldata.sliceD 4 32 0)).toNat →
  (storeOf ctx s (Nat.toU256 slotA)).toNat = inA → (storeOf ctx s (Nat.toU256 slotB)).toNat = inB →
  Res.of (Frame.run ⟨0, ctx, s⟩) = .halted ∨
    ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .finished (Nat.toU256 1).toBytes e' ∧
      storeOf ctx e' = applyPairs [(Nat.toU256 slotA, Nat.toU256 outA), (Nat.toU256 slotB, Nat.toU256 outB)]
        (storeOf ctx s)

/-- The storage slot of slot index `j`. -/
def slotAt (slots : List Slot) (j : Nat) : Nat := (slots.getD j default).slot

/-- Every step runs on the words the steps before it left, between two distinct slots of the
block, and writes words below `2 ^ 256`. -/
def StepsRun (slots : List Slot) : (Nat → Nat) → List Step → Prop
  | _, [] => True
  | cur, t :: ts =>
    t.a < slots.length ∧ t.b < slots.length ∧ t.a ≠ t.b ∧ t.outA < 2 ^ 256 ∧ t.outB < 2 ^ 256 ∧
      Runs (slotAt slots t.a) (slotAt slots t.b) (cur t.a) (cur t.b) t.outA t.outB t.call ∧
      StepsRun slots (t.apply cur) ts

/-- What one opened storage path establishes (the conclusion of `TrieCircuit.write_root`): every
storage trie in Ethereum's shape with root `S` holds `v` at `key`, and `S'` is the root of every
such trie holding its contents with `v'` at `key`; or Keccak-256 has a collision. -/
def WriteAt (S S' : Raw) (key : List Nat) (v v' : Nat) : Prop :=
  ∀ ST : Node, CanonRoot 64 ST → Vals ST → rootOf ST = S →
    Collision ∨ (ST.get key = some (some (rlpBytes (beBytes v))) ∧
      ∀ V, CanonRoot 64 V → (∀ k, k.length = 64 → V.get k = readAfter [(key, v')] ST.get k) →
        rootOf V = S')

/-- One write per slot, in order, from storage root `S` to `S'`. -/
def Writes : Raw → List Slot → Raw → Prop
  | S, [], S' => S = S'
  | S, s :: ss, S' => ∃ mid, WriteAt S mid (slotKey s.slot) s.first s.last ∧ Writes mid ss S'

/-- What the opened account path establishes (the conclusion of `TrieCircuit.put_root`): every
state trie in Ethereum's shape with root `r` holds at `AU.key` the account with storage root
`S`, and `r'` is the root of every such trie holding its accounts with that account's storage
root `S'`; or Keccak-256 has a collision. -/
def AcctAt (AU : AcctUpdate) (r r' S S' : Raw) : Prop :=
  ∀ T : Node, CanonRoot 64 T → Vals T → rootOf T = r →
    Collision ∨ (T.get AU.key = some (some (acctRLP AU.acct S)) ∧
      ∀ V, CanonRoot 64 V →
        (∀ k, k.length = 64 → V.get k = if k = AU.key then some (some (acctRLP AU.acct S')) else T.get k) →
        rootOf V = r')

end Dreggference.Evm.Weth9Block
