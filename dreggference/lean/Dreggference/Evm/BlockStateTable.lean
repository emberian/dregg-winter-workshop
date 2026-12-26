-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.BlockStateKey
import Dreggference.Evm.BlockTable

/-!
# The block's state circuit with the read/write table

The state circuit publishes, per touched account and slot, the entry before the block and the
entry after it (`BlockState.BlockS.log`, `entBefore`, `entAfter`). The read/write table
(`BlockTable`, `memtable`'s `Dsig.Piop.MemCheck.Valid`) takes those as its initial and final
entries and the operations' records (`BlockTable.Rec`: key, word read, word written) as its
accesses. `block_state_table`: an accepted state circuit and a table that checks, with statements
whose reads are among their operation's records and whose writes are exactly its written
records, give Jaune's `Block.runBody` ending at the state circuit's public root after. The
consistency hypotheses of `BlockState.block_state` (`Stmts.Fits` and the last writes) are now the
table's conclusion, through `BlockTable.memValid_of_valid` and `BlockLog.Stmts.fits_iff`.
-/

namespace Dreggference.Evm.BlockStateTable

variable {X : Jaune.Address → Prop}
open Jaune
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.StateHolds Dreggference.Evm.TrieCircuit
open Dreggference.Evm.BlockLog Dreggference.Evm.BlockState Dreggference.Evm.BlockTable
open Dsig.Piop.MemCheck (Valid)
set_option autoImplicit false

theorem writes_eq_trace {block : BlockContext} : ∀ {ops : List BodyOperation} (ss : Stmts X block ops),
    ss.writes = ss.trace.flatMap (·.2)
  | _, .nil => rfl
  | _, .cons s ss => by simp [Stmts.writes, Stmts.trace, writes_eq_trace ss]

theorem flatMap_snd_of_forall₂ : ∀ {t t' : List (List (Key × Val) × List (Key × Val))},
    List.Forall₂ (fun x y => (∀ e ∈ x.1, e ∈ y.1) ∧ x.2 = y.2) t t' → t.flatMap (·.2) = t'.flatMap (·.2)
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hr => by simp [h.2, flatMap_snd_of_forall₂ hr]

theorem trace_writes (ops : List (List Rec)) : (trace ops).flatMap (·.2) = ops.flatMap recWrites := by
  unfold trace
  induction ops with
  | nil => rfl
  | cons op ops ih => simp only [List.map_cons, List.flatMap_cons, ih]

theorem keys_after (log : List Ent) : (log.flatMap entAfter).map (·.1) = (log.flatMap entBefore).map (·.1) := by
  induction log with
  | nil => rfl
  | cons e log ih => simp [entAfter, entBefore, ih, List.map_map, Function.comp_def]

/-- **The state circuit and the read/write table make the block.** For every accepted witness
of the block's state circuit, operations' records whose table checks (`Valid`, the state
circuit's entries before as its initial entries and after as its final ones), statements for the
block body whose reads are among their operation's records and whose writes are its written
records, chained from `P0`, and every parent state held by a trie with the circuit's public root
before: the witness spells the openings `P` of the touched accounts and slots, with their log
`L` (`BlockS.openB`, `BlockS.openLog`: what its words spell), and either two of the byte strings the block's statements hash collide (`BlockTrie.blockSeen`,
`Stmts.seenAlong`), or Jaune's `Block.runBody` succeeds, a trie holds the state after it, and every trie holding that state has the circuit's
public root after.

Who discharges the hypotheses: `hB` the receiver (`BlockStateKey.receive` checks `BlockS.ok`;
`block_state_table_bytes`); `hsat` the state circuit's
prover; `hv` the read/write table (`Dsig.Compiler.SlabMemory.MemLayout.holds_of_sat` on the words
the circuits publish), which also makes each operation's record keys distinct
(`BlockTable.nodup_of_valid`); `hops` each operation's statement and its records (a transaction
template publishes one record per key it touches); `hch`, `hP0` the statements' block-output
conditions; `hdec` Jaune's decoding;
`hT0`, `hr0` the chain's state at the parent's root. -/
theorem block_state_table (B : BlockS) (hB : B.ok = true) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (stateCircuit B).Sat pubIo w)
    {fork : Fork} {parent : BlockChain} {blk : Block} {txs : List Jaune.Transaction}
    (hdec : blk.transactions.mapM (decodeTransaction (initBlockContext fork parent blk.header).rules) = .ok txs)
    (ss : Stmts X (initBlockContext fork parent blk.header)
      (Body.operations (initBlockContext fork parent blk.header) txs blk.ommers blk.withdrawals))
    (P0 : BlockOutput → Prop) (hP0 : P0 BlockOutput.init) (hch : ss.Chained P0)
    (ops : List (List Rec))
    (hops : List.Forall₂ (fun x y => (∀ e ∈ x.1, e ∈ y.1) ∧ x.2 = y.2) ss.trace (trace ops))
    (hv : Valid ((B.log w).flatMap entBefore) (accesses 0 ops) ((B.log w).flatMap entAfter))
    (T0 : Node) (hT0 : Holds T0 parent.state) (hr0 : rootOf T0 = pubBytes pubIo 0)
    (hR : StateInv.Rules (initBlockContext fork parent blk.header).rules)
    (hI : StateInv.StateOk X parent.state) :
    ∃ (L : List BlockTrie.AcctLog) (P : Node), L = B.openLog w ∧ P = B.openB w ∧
      BlockTrie.Opened (pubBytes pubIo 0) P L ∧
      (Clash (BlockTrie.blockSeen L P T0 parent.state (BlockTrie.bodyState fork parent blk) ++
        ss.seenAlong (Body.Prefix.init parent.state)) ∨
      ∃ q, Block.runBody fork parent blk = .ok q ∧ (∃ T', Holds T' q.state) ∧
        ∀ U, Holds U q.state → rootOf U = pubBytes pubIo 1) := by
  have hb : (((B.log w).flatMap entBefore).map (·.1)).Nodup := by
    obtain ⟨L, P, P', _, _, _, ho, _, _, hbe, _⟩ := state_proved B hB hsat
    rw [← hbe]; exact Dreggference.Evm.BlockTrie.before_keys_nodup ho.addrs ho.slots
  obtain ⟨hmv, hlastT⟩ := memValid_of_valid _ _ ops hb hv
  have hfit : ss.Fits ((B.log w).flatMap entBefore) P0 :=
    (ss.fits_iff _ _).2 ⟨memValid_of_sub _ _ _ hops hmv, hch⟩
  have hw : ss.writes = ops.flatMap recWrites := by
    rw [writes_eq_trace, flatMap_snd_of_forall₂ hops, trace_writes]
  refine block_state B hB hsat hdec ss P0 hfit hP0 (fun k => ?_) T0 hT0 hr0 hR hI
  rw [hw, ← hlastT k, lookup_eq_look _ (by rw [keys_after]; exact hb)]

#assert_std_axioms block_state_table

/-- **The circuit a receiver computes from the bytes it is sent.** `block_state_table` for
`stateCircuit B` (which is `BlockStateKey.stateKey bs`: `L` is `B.lanes`) where `B` is what
`BlockStateKey.receive` derives from the bytes `bs` (the
encoded trie before, keys and leaf shapes; the trie after, the offsets and the lanes derived, and
`BlockS.ok` checked by the receiver): no shape enters beyond the bytes.

Who discharges the hypotheses: `hB` the receiver, by computing `receive bs`; `hsat` the state
circuit's prover, through the verifier of a proof for `stateKey bs`; the rest as in
`block_state_table`. -/
theorem block_state_table_bytes (bs : ByteArray) {B : BlockS} {L : List NodeTmpl.Entry}
    (hB : BlockStateKey.receive bs = .ok (B, L))
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : (stateCircuit B).Sat pubIo w)
    {fork : Fork} {parent : BlockChain} {blk : Block} {txs : List Jaune.Transaction}
    (hdec : blk.transactions.mapM (decodeTransaction (initBlockContext fork parent blk.header).rules) = .ok txs)
    (ss : Stmts X (initBlockContext fork parent blk.header)
      (Body.operations (initBlockContext fork parent blk.header) txs blk.ommers blk.withdrawals))
    (P0 : BlockOutput → Prop) (hP0 : P0 BlockOutput.init) (hch : ss.Chained P0)
    (ops : List (List Rec))
    (hops : List.Forall₂ (fun x y => (∀ e ∈ x.1, e ∈ y.1) ∧ x.2 = y.2) ss.trace (trace ops))
    (hv : Valid ((B.log w).flatMap entBefore) (accesses 0 ops) ((B.log w).flatMap entAfter))
    (T0 : Node) (hT0 : Holds T0 parent.state) (hr0 : rootOf T0 = pubBytes pubIo 0)
    (hR : StateInv.Rules (initBlockContext fork parent blk.header).rules)
    (hI : StateInv.StateOk X parent.state) :
    ∃ (L : List BlockTrie.AcctLog) (P : Node), L = B.openLog w ∧ P = B.openB w ∧
      BlockTrie.Opened (pubBytes pubIo 0) P L ∧
      (Clash (BlockTrie.blockSeen L P T0 parent.state (BlockTrie.bodyState fork parent blk) ++
        ss.seenAlong (Body.Prefix.init parent.state)) ∨
      ∃ q, Block.runBody fork parent blk = .ok q ∧ (∃ T', Holds T' q.state) ∧
        ∀ U, Holds U q.state → rootOf U = pubBytes pubIo 1) :=
  block_state_table B (BlockStateKey.receive_ok hB).1 hsat hdec ss P0 hP0 hch ops hops hv T0 hT0 hr0 hR hI

#assert_std_axioms block_state_table_bytes

end Dreggference.Evm.BlockStateTable
