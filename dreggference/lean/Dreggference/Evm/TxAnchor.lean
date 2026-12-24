-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TxCycle
import Dreggference.Finality.EthereumChain

/-!
# A cycle receipt of block operations anchored at the light client's finalized state root

The Ethereum light client's receipt (`Finality.EthereumChain.Receipt`) ends in a store whose
`stateRoot` is the execution state root of a finalized header of the canonical chain
(`EthereumChain.receipt_final`, under its assumptions `Honest` and a trusted checkpoint), not a
root linked to it through a chain of execution headers: the light-client header carries the
execution payload header, whose field 2 is the state root. A cycle receipt of operations
(`TxCycle.receipt`) whose registration admits exactly that root as its first state is then a
statement about Ethereum's finalized state.

`anchored`: from both receipts, either a SHA-256 collision, or a finalized, valid light-client
header of the canonical chain with the store's slot whose execution state root is the cycle's
first root, such that for every Jaune state held at that root (every body prefix over it) and
every list of operations the cycle receipt's words name, Jaune's fold succeeds and ends at a
state held at the cycle receipt's root and at no other, or a Keccak-256 collision.
`anchored_header`: the same, read against a Jaune `Header` whose state-root field the receiver
compares with the cycle receipt's root.

What the operations are is the block statement's. A receipt whose steps name every operation of
the block after the finalized one, `Body.operations block txs ommers withdrawals` (the
pre-execution system calls, the transactions, the withdrawals and the request calls), states
that block's body; the lane has circuits for plain-transfer transactions only, so a receipt
today names a run of transactions, and its first root is the light client's root only when the
run starts at the finalized state.
-/

namespace Dreggference.Evm.TxAnchor
open Jaune
open Dreggference.Evm.StateTrie Dreggference.Evm.StateHolds
open Dreggference.Evm.TxCycle
open PanZk.Zkvm.CycleCounter (value)
open PanZk.Zkvm.CycleSound
open Dreggference.Finality.EthereumChain (Aggregate Network Beacon Honest Update Bootstrap finalHeader receiptSeen)
open Dreggference.Finality.Ssz (LightHeader)
set_option autoImplicit false

variable {A ι : Type} {L : Leaf} {H : Compress} {G : Combine} {k : PanZk.Zkvm.CycleKeyList.KeyList ι}
  {play : Play ι} {e : Experiment A ι} {a : A} {f : PanZk.Zkvm.CycleSound.Frame} {κ : Kind}
  {count : PanZk.Zkvm.CycleCounter.Counter} {coins : List PanZk.Zkvm.LineFold.E}

/-- **A cycle receipt anchored at the light client's finalized execution state root.**

Who discharges the hypotheses: `hon`, `trusted` and `anchor` are the light client's own
assumptions and checkpoint (`EthereumChain.receipt_final`); `lc` is the light client's decided
receipt (`EthStep.receipt_of_traces` from its circuits' traces); `hR` is the step circuits'
theorem (`TxPlainCycle.plain_listed` for plain transfers); `res`, `ok`, `clean` are the cycle's
residue, the receiver's decision and the excluded failure event (`TxCycle.receipt`); `start` is
the registration (`work::Start::Constant s0`: the Base key fixes the first state); `link` is the
receiver's comparison of the registered first state with the light-client store's words 9-16
(`EthStep.stateOf`: eight big-endian 32-bit halves there, four little-endian 64-bit words here,
the same 32 bytes). -/
theorem anchored {agg : Aggregate} {n : Network} {b : Beacon} (hon : Honest agg n b)
    {cp : Dreggference.Finality.Ssz.Header} {lroot : Dreggference.Finality.Ssz.Word}
    (trusted : b.final cp) (anchor : cp.root Dreggference.Finality.Ssz.sha = lroot)
    {bs : Bootstrap} {ps : List (Update × Dreggference.Finality.Ssz.Committee)}
    {lt : Dreggference.Finality.EthereumChain.State}
    (lc : Dreggference.Finality.EthereumChain.Receipt agg n lroot bs ps lt)
    {N : Names} {gas : List PanZk.Zkvm.CycleCounter.Word → Nat}
    {R : List PanZk.Zkvm.CycleCounter.Word → List PanZk.Zkvm.CycleCounter.Word →
      List PanZk.Zkvm.CycleCounter.Word → Prop}
    {S : Seen} (hR : Meaning N gas S R)
    (res : Residual R (fun _ _ _ _ => False) L H G k play e)
    (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure A R (fun _ _ _ _ => False) L H G k play κ count coins)
    {s0 : List PanZk.Zkvm.CycleCounter.Word} (start : ∀ s, e.start a s → s = s0)
    (link : root s0 = lt.stateRoot.toList) :
    Dreggference.Finality.Ssz.Clash (receiptSeen hon cp bs ps) ∨
    let h := finalHeader bs ps
    b.final h.beacon ∧ h.checked Dreggference.Finality.Ssz.sha ∧
      h.beacon.slot.toNat = lt.slot ∧ h.execution.stateRoot.toList = root s0 ∧
      ∃ es, es.length = value count ∧ rolling H (L s0) es = f.digest ∧
        ∀ (block : BlockContext) (p : Body.Prefix) (ops : List BodyOperation),
          Named N gas block p.executionGasUsed es.reverse ops →
          ∀ T, Holds T p.state → rootOf T = h.execution.stateRoot.toList →
          ChainClash S block s0 es.reverse ops p T ∨ ∃ q, ops.foldlM (Body.step block) p = .ok q ∧
            q.executionGasUsed = p.executionGasUsed + gasOf gas es ∧
            q.cumulativeGasUsed = p.cumulativeGasUsed + gasOf gas es ∧
            ∀ U, Holds U q.state → rootOf U = root f.state := by
  rcases Dreggference.Finality.EthereumChain.receipt_final hon trusted anchor lc with
    ⟨hf, hc, _, hs, he⟩ | col
  · obtain ⟨s, es, st, len, roll, run⟩ := receipt hR res ok clean
    obtain rfl := start s st
    refine .inr ⟨hf, hc, hs, by rw [he, link], es, len, roll, fun block p ops hn T hT hroot => ?_⟩
    rcases run block p ops hn T hT (by rw [hroot, he, link]) with hcol | ⟨q, hq, hg, hcg, _, all⟩
    · exact .inl hcol
    · exact .inr ⟨q, hq, hg, hcg, all⟩
  · exact .inl col

/-- **The same, against a header's state-root field.** For a Jaune `Header` whose state root
(32 big-endian bytes) is the cycle receipt's root, the fold ends at a state held at the header's
state root. Who discharges `hend`: the receiver, comparing the receipt's state words with the
header's field; the header itself (its hash, its RLP decoding, that it is the block whose
operations the words name) is the block statement's (`Recording.lean` reads it, Jaune's
`Header` decodes it). Other hypotheses as for `anchored`. -/
theorem anchored_header {agg : Aggregate} {n : Network} {b : Beacon} (hon : Honest agg n b)
    {cp : Dreggference.Finality.Ssz.Header} {lroot : Dreggference.Finality.Ssz.Word}
    (trusted : b.final cp) (anchor : cp.root Dreggference.Finality.Ssz.sha = lroot)
    {bs : Bootstrap} {ps : List (Update × Dreggference.Finality.Ssz.Committee)}
    {lt : Dreggference.Finality.EthereumChain.State}
    (lc : Dreggference.Finality.EthereumChain.Receipt agg n lroot bs ps lt)
    {N : Names} {gas : List PanZk.Zkvm.CycleCounter.Word → Nat}
    {R : List PanZk.Zkvm.CycleCounter.Word → List PanZk.Zkvm.CycleCounter.Word →
      List PanZk.Zkvm.CycleCounter.Word → Prop}
    {S : Seen} (hR : Meaning N gas S R)
    (res : Residual R (fun _ _ _ _ => False) L H G k play e)
    (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure A R (fun _ _ _ _ => False) L H G k play κ count coins)
    {s0 : List PanZk.Zkvm.CycleCounter.Word} (start : ∀ s, e.start a s → s = s0)
    (link : root s0 = lt.stateRoot.toList)
    (hd : Jaune.Header) (hend : root f.state = (List.range 32).reverse.map fun i => (hd.stateRoot.toNat / 256 ^ i).toUInt8) :
    Dreggference.Finality.Ssz.Clash (receiptSeen hon cp bs ps) ∨
    let h := finalHeader bs ps
    b.final h.beacon ∧ h.checked Dreggference.Finality.Ssz.sha ∧
      h.beacon.slot.toNat = lt.slot ∧ h.execution.stateRoot.toList = root s0 ∧
      ∃ es, es.length = value count ∧ rolling H (L s0) es = f.digest ∧
        ∀ (block : BlockContext) (p : Body.Prefix) (ops : List BodyOperation),
          Named N gas block p.executionGasUsed es.reverse ops →
          ∀ T, Holds T p.state → rootOf T = h.execution.stateRoot.toList →
          ChainClash S block s0 es.reverse ops p T ∨ ∃ q, ops.foldlM (Body.step block) p = .ok q ∧
            ∀ U, Holds U q.state →
              rootOf U = (List.range 32).reverse.map fun i => (hd.stateRoot.toNat / 256 ^ i).toUInt8 := by
  rcases anchored hon trusted anchor lc hR res ok clean start link with col | ⟨hf, hc, hs, hr, es, len, roll, run⟩
  · exact .inl col
  refine .inr ⟨hf, hc, hs, hr, es, len, roll, fun block p ops hn T hT hroot => ?_⟩
  rcases run block p ops hn T hT hroot with hcol | ⟨q, hq, _, _, all⟩
  · exact .inl hcol
  · exact .inr ⟨q, hq, fun U hU => (all U hU).trans hend⟩

#assert_std_axioms anchored anchored_header

end Dreggference.Evm.TxAnchor
