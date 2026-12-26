-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TrieCircuit
import PanZk.Keccak.KeccakCall

/-!
# The trie circuits with their Keccak permutations as coprocessor calls

`TrieCircuit.updateCircuit` and `acctCircuit` hash every opened node with
`TrieKeccak.keccakLayW`, which writes each Keccak-f permutation as a 625-word slot of 600 rows.
`updateCalls U` and `acctCalls U` are the same circuits after `KeccakCall.liftKeccak`: each slot
is one call of `Dsig.Compiler.SlabCall.keccakFCo` on its 25 input and 25 output words, and the 575 interior
words are gone from the witness. Nothing in `TrieCircuit` changes: the theorems below are its
theorems, carried by `KeccakCall.liftKeccak_carries`.

For the write of `Weth9Trie.updDeep` (six full branches, 50 permutations) the circuit goes from
31,696 words and 31,312 rows to 2,922 words, 1,312 rows and 50 calls.
-/

namespace Dreggference.Evm.TrieCall
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieCircuit
open Dsig.Compiler.SlabCall PanZk.Keccak.KeccakCall
set_option autoImplicit false

/-- `updateCircuit U` with every Keccak-f slot a coprocessor call. -/
def updateCalls (U : Update) : Option Circuit := liftKeccak (updateCircuit U)

/-- `acctCircuit U` with every Keccak-f slot a coprocessor call. -/
def acctCalls (U : AcctUpdate) : Option Circuit := liftKeccak (acctCircuit U)

/-- `TrieCircuit.update_proved` for the circuit with calls: the path is the one spelled by the
witness of `updateCircuit U` that `w` stands for (`KeccakCall.liftW`). Who discharges `hc`: the
emitter, which writes `c` only when `updateCalls U` returns it; `hU` as in `TrieCircuit`. -/
theorem update_proved (U : Update) (hU : U.ok = true) {c : Circuit} (hc : updateCalls U = some c)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : c.Sat pubIo w) :
    ∃ P P' : Node, P = updPath U (liftW (updateCircuit U) w) (Sym.pubNat pubIo 2) ∧
      Wf true P ∧ P.isStub = false ∧ rootOf P = pubBytes pubIo 0 ∧
      P.get U.key = some (some (rlpBytes (beBytes (Sym.pubNat pubIo 2)))) ∧
      P.storeAll [(U.key, Sym.pubNat pubIo 3)] = some P' ∧ rootOf P' = pubBytes pubIo 1 :=
  liftKeccak_carriesW _ c hc pubIo (fun w0 => ∃ P P' : Node, P = updPath U w0 (Sym.pubNat pubIo 2) ∧
      Wf true P ∧ P.isStub = false ∧ rootOf P = pubBytes pubIo 0 ∧
      P.get U.key = some (some (rlpBytes (beBytes (Sym.pubNat pubIo 2)))) ∧
      P.storeAll [(U.key, Sym.pubNat pubIo 3)] = some P' ∧ rootOf P' = pubBytes pubIo 1)
    (fun _ h => TrieCircuit.update_proved U hU h) w hsat

/-- `TrieCircuit.update_root` for the circuit with calls: an accepted write moves the storage
root as Ethereum does, or two of the nodes that the witness's path and the trie hash collide. -/
theorem update_root (U : Update) (hU : U.ok = true) (hk : U.key.length = 64) (hkn : Nibs U.key)
    {c : Circuit} (hc : updateCalls U = some c)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : c.Sat pubIo w)
    (T : Node) (hT : CanonRoot 64 T) (hv : Vals T) (hroot : rootOf T = pubBytes pubIo 0) :
    ∃ P : Node, P = updPath U (liftW (updateCircuit U) w) (Sym.pubNat pubIo 2) ∧ Wf true P ∧
      rootOf P = pubBytes pubIo 0 ∧ (Clash (P.nodes ++ T.nodes) ∨
      (T.get U.key = some (some (rlpBytes (beBytes (Sym.pubNat pubIo 2)))) ∧
      ∀ V, CanonRoot 64 V → (∀ k, k.length = 64 → V.get k = readAfter [(U.key, Sym.pubNat pubIo 3)] T.get k) →
        rootOf V = pubBytes pubIo 1)) :=
  liftKeccak_carriesW _ c hc pubIo (fun w0 => ∃ P : Node, P = updPath U w0 (Sym.pubNat pubIo 2) ∧ Wf true P ∧
      rootOf P = pubBytes pubIo 0 ∧ (Clash (P.nodes ++ T.nodes) ∨
      (T.get U.key = some (some (rlpBytes (beBytes (Sym.pubNat pubIo 2)))) ∧
      ∀ V, CanonRoot 64 V → (∀ k, k.length = 64 → V.get k = readAfter [(U.key, Sym.pubNat pubIo 3)] T.get k) →
        rootOf V = pubBytes pubIo 1)))
    (fun _ h => TrieCircuit.update_root U hU hk hkn h T hT hv hroot) w hsat

/-- `TrieCircuit.acct_root` for the circuit with calls. -/
theorem acct_root (U : AcctUpdate) (hU : U.ok = true) (hk : U.key.length = 64) (hkn : Nibs U.key)
    {c : Circuit} (hc : acctCalls U = some c)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : c.Sat pubIo w)
    (T : Node) (hT : CanonRoot 64 T) (hv : Vals T) (hroot : rootOf T = pubBytes pubIo 0) :
    ∃ P : Node, P = acctPath U (liftW (acctCircuit U) w) (pubBytes pubIo 2) ∧ Wf true P ∧
      rootOf P = pubBytes pubIo 0 ∧ (Clash (P.nodes ++ T.nodes) ∨
      (T.get U.key = some (some (acctRLP U.acct (pubBytes pubIo 2))) ∧
      ∀ V, CanonRoot 64 V → (∀ k, k.length = 64 → V.get k =
          if k = U.key then some (some (acctRLP U.acct (pubBytes pubIo 3))) else T.get k) →
        rootOf V = pubBytes pubIo 1)) :=
  liftKeccak_carriesW _ c hc pubIo (fun w0 => ∃ P : Node, P = acctPath U w0 (pubBytes pubIo 2) ∧ Wf true P ∧
      rootOf P = pubBytes pubIo 0 ∧ (Clash (P.nodes ++ T.nodes) ∨
      (T.get U.key = some (some (acctRLP U.acct (pubBytes pubIo 2))) ∧
      ∀ V, CanonRoot 64 V → (∀ k, k.length = 64 → V.get k =
          if k = U.key then some (some (acctRLP U.acct (pubBytes pubIo 3))) else T.get k) →
        rootOf V = pubBytes pubIo 1)))
    (fun _ h => TrieCircuit.acct_root U hU hk hkn h T hT hv hroot) w hsat

/-- `update_proved` for the storage write as a piece (`Circuit.toPiece`, the form a
`dsig-sheetpan` key registers): of every table whose segment 0 satisfies the piece's word rows,
whose calls are Keccak-f and whose statement words `x` are the published ones. `hc` and the
hypotheses on the piece are those of `KeccakCall.liftKeccak_piece`. -/
theorem update_piece (U : Update) (hU : U.ok = true) {c : Circuit} (hc : updateCalls U = some c)
    (v : Nat) (seg : Nat → Dsig.Sheetpan.Seg) (x : Nat → UInt64)
    (hw : (c.toPiece v).WordsHold slabOps seg) (hcl : (c.toPiece v).Called c.registry seg)
    (hp : (c.toPiece v).Published seg x) :
    ∃ pubIo : List (BitVec 64), pubIo = (List.range c.base.pubIoWords.length).map (fun k => (x k).toBitVec) ∧
      ∃ P P' : Node, Wf true P ∧ P.isStub = false ∧ rootOf P = pubBytes pubIo 0 ∧
        P.get U.key = some (some (rlpBytes (beBytes (Sym.pubNat pubIo 2)))) ∧
        P.storeAll [(U.key, Sym.pubNat pubIo 3)] = some P' ∧ rootOf P' = pubBytes pubIo 1 :=
  ⟨_, rfl, liftKeccak_piece _ c hc (by
    show ((updateCircuit U).mulRows.isEmpty && (updateCircuit U).shoutReads.isEmpty &&
      (updateCircuit U).blocks.isEmpty) = true
    rw [TrieCircuit.updateCircuit_mulRows]; rfl) v seg x _
    (fun _ h => by
      obtain ⟨P, P', _, hrest⟩ := TrieCircuit.update_proved U hU h
      exact ⟨P, P', hrest⟩) hw hcl hp⟩

#assert_std_axioms update_proved update_root acct_root update_piece

/-- Write `<dir>/<name>.slcl`, the circuit `c` with its Keccak permutations as calls
(`SlabCall.encode` of `liftKeccak c`), and `<dir>/<name>.run`, its definitions in order
(`SlabCall.encodeRun`): the inputs are the words of `c` below `inputWords`, each with its index
there as the source of its value, and running the definitions from them gives the witness
(`KeccakCall.liftKeccak_run_eq`). Refuses when the lift does or when `Circuit.runOk` does not
accept the order found. -/
def emitCalls (dir name : String) (c : Dsig.Compiler.SlabCircuit.SlabCircuit) (inputWords : Nat) :
    IO Unit := do
  match liftKeccakWith c with
  | none => throw (IO.userError s!"{name}: the Keccak lift refused the circuit")
  | some (c', keep) =>
    let inputs := (List.range keep.size).filter fun k => keep.getD k 0 < inputWords
    let ds := c'.schedule inputs
    unless c'.runOk keccakFns inputs ds do
      throw (IO.userError s!"{name}: no order of definitions reaches every word from the inputs")
    let bytes := encode c'
    let run := encodeRun c' (inputs.map fun k => (k, keep.getD k 0)) ds
    IO.FS.writeBinFile s!"{dir}/{name}.slcl" bytes
    IO.FS.writeBinFile s!"{dir}/{name}.run" run
    let a := c'.cost
    IO.println s!"{name} with calls: words {c.numWords} -> {a.words}, rows {c.andRows.length} -> {a.andRows}, calls {repr a.calls}, {bytes.size} bytes; {inputs.length} inputs, {ds.length} definitions, {run.size} bytes"

end Dreggference.Evm.TrieCall
