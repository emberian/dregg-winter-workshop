-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TxAnchor
import Dreggference.Finality.EthCycle

/-!
# Two decided receipts: a finalized Ethereum state root, and the transactions run from it

The light client's folded receipt (`Finality.EthCycle.decided`: the update program's cycle from
the bootstrap proof's store, each update's aggregate claim discharged by its BLS proofs) states a
`Receipt` whose final store holds the execution state root of a finalized header. A cycle receipt
of block operations (`TxCycle.receipt`) whose registration starts at that root is then a run of
Jaune from Ethereum's finalized state (`TxAnchor.anchored`).

`finalized_run` joins the two: from both decided receipts, the receiver's retained light-client
entries, and the receiver's comparison of the operation cycle's first root with the light-client
store's words 9..16: what `EthCycle.decided` says of the light-client cycle (a run with its digest,
each run with that digest the retained one or a located clash with it, or the failure event; and a
light-client `Receipt` when the retained run is the one executed); and of every such `Receipt`,
either a SHA-256 collision among what it hashed, or a finalized, valid light-client header of the
canonical chain whose execution state root is the operation cycle's first root, from which a run
with the operation cycle's digest was executed, every executed run being Jaune's fold of the
operations its words name to the operation cycle's root (or a Keccak-256 collision at one of its
steps, `TxCycle.Folds`).
-/

namespace Dreggference.Evm.FinalizedRun
open Jaune
open Dreggference.Evm.StateTrie Dreggference.Evm.StateHolds
open Dreggference.Evm.TxCycle
open PanZk.Zkvm.CycleCounter (value)
open PanZk.Zkvm.CycleSound
open Dreggference.Finality.EthereumChain (Aggregate Network Beacon Honest)
open Dreggference.Finality.Ssz (LightHeader)
open Dreggference.Finality.EthCycle (Registered store Claimed)
set_option autoImplicit false

/-- **A finalized Ethereum state root and the operations run from it, from two decided
receipts.**

Who discharges the hypotheses. The light client: `hon`, `trusted`, `anchor` its assumptions and
checkpoint (`EthereumChain.receipt_final`; `anchor` compares the checkpoint's root with the
bootstrap proof's public words 0..7); `hdom`, `he0`, `hc`, `hPs` the network, emitter and loader
(`EthCycle.registered_step`); `lres` the cycle's `Residual`, `lok` the receiver's decision; `br`,
`bi` the bootstrap proof; `hs0` the registration's initial store; `len`, `pinned` the receiver's
recomputation of the rolling digest from the entries `want` it retains; `claims` each update's
two BLS sidecar proofs against its retained claim words (`EthBls.claim_of_receive`,
`agg = bls`). The operations: `hR`, `res`, `ok`, `clean`, `start` as in `TxAnchor.anchored`.
`link`: the receiver's comparison of the operation cycle's registered first root (four
little-endian words) with the light-client store's execution state root (eight big-endian 32-bit
halves at store words 9..16), the same 32 bytes. -/
theorem finalized_run {agg : Aggregate} {n : Network} {b : Beacon} (hon : Honest agg n b)
    {cp : Dreggference.Finality.Ssz.Header} (trusted : b.final cp)
    -- the light client's cycle
    {dom : Dreggference.Finality.Ssz.Word} {e0 : Nat}
    (hdom : ∀ e, e0 ≤ e → n.domainAt e = dom) (he0 : 32 * e0 + 1 < 2 ^ 64)
    {c : Dsig.Compiler.SlabCall.Circuit} (hc : Dreggference.Finality.EthStep.stepBlocked dom e0 = some c)
    {Ps : List PanZk.Zkvm.CycleWork.PBlock}
    (hPs : ∀ b ∈ c.base.blocks, ∃ P ∈ Ps, ∃ k s0, PanZk.Zkvm.CycleWork.pblockOf k s0 b = some P)
    {hf : List (BitVec 64) → List (BitVec 64)}
    {A' ι' : Type} {L' : Leaf} {H' : Compress} {G' : Combine} {k' : PanZk.Zkvm.CycleKeyList.KeyList ι'}
    {play' : Play ι'} {e' : Experiment A' ι'} {a' : A'} {f' : PanZk.Zkvm.CycleSound.Frame} {κ' : Kind}
    {count' : PanZk.Zkvm.CycleCounter.Counter} {coins' : List PanZk.Zkvm.LineFold.E}
    (lres : Residual (Registered c Ps hf) (fun _ _ _ _ => False) L' H' G' k' play' e')
    (lok : Decision k' e' a' f' κ' count' coins')
    {wb : Nat → BitVec 64} (br : ∀ r ∈ Dreggference.Finality.EthStep.bootRows, r.Sat wb)
    (bi : ∀ x ∈ Dreggference.Finality.EthStep.bootInsts, PanZk.Passkey.Sha256ArxChain.ShaSat wb x)
    (anchor : cp.root Dreggference.Finality.Ssz.sha =
      Dreggference.Finality.EthSlab.wordOf wb Dreggference.Finality.EthStep.rootG)
    {l0 : List (BitVec 64)}
    (hs0 : l0 = (List.range 34).map fun j => wb (Dreggference.Finality.EthStep.sOut + j))
    (want : List Entry) (len : want.length = value count')
    (pinned : rolling H' (L' l0) want = f'.digest)
    (claims : ∀ q ∈ want, Claimed agg q.pub)
    -- the operations' cycle
    {A ι : Type} {L : Leaf} {H : Compress} {G : Combine} {k : PanZk.Zkvm.CycleKeyList.KeyList ι}
    {play : Play ι} {e : Experiment A ι} {a : A} {f : PanZk.Zkvm.CycleSound.Frame} {κ : Kind}
    {count : PanZk.Zkvm.CycleCounter.Counter} {coins : List PanZk.Zkvm.LineFold.E}
    {N : Names} {gas : List PanZk.Zkvm.CycleCounter.Word → Nat}
    {R : List PanZk.Zkvm.CycleCounter.Word → List PanZk.Zkvm.CycleCounter.Word →
      List PanZk.Zkvm.CycleCounter.Word → Prop}
    {S : Seen} (hR : Meaning N gas S R)
    (res : Residual R (fun _ _ _ _ => False) L H G k play e)
    (ok : Decision k e a f κ count coins)
    (clean : ¬ Failure e R (fun _ _ _ _ => False) L H G k play κ count coins)
    {s0 : List PanZk.Zkvm.CycleCounter.Word} (start : ∀ s, e.start a s → s = s0)
    (link : root s0 = (store f'.state).stateRoot.toList) :
    (((∃ s es, e'.start a' s ∧ es.length = want.length ∧ Executed (Registered c Ps hf) s es f'.state ∧
        rolling H' (L' s) es = f'.digest) ∧
      ∀ s es, es.length = want.length → rolling H' (L' s) es = f'.digest →
        (s = l0 ∧ es = want) ∨ Clash H' (L' s) (L' l0) es want ∨ (s ≠ l0 ∧ L' s = L' l0)) ∨
      Failure e' (Registered c Ps hf) (fun _ _ _ _ => False) L' H' G' k' play' κ' count' coins') ∧
    (Executed (Registered c Ps hf) l0 want f'.state →
      ∃ ps : List (Dreggference.Finality.EthereumChain.Update × Dreggference.Finality.Ssz.Committee),
        ps.length = want.length ∧
        Jaune.List.Forall₂ (Dreggference.Finality.EthCycle.Publishes n) ps want.reverse ∧
        Dreggference.Finality.EthereumChain.Receipt agg n
          (Dreggference.Finality.EthSlab.wordOf wb Dreggference.Finality.EthStep.rootG)
          (Dreggference.Finality.EthStep.bootstrapOf wb) ps (store f'.state)) ∧
    ∀ ps : List (Dreggference.Finality.EthereumChain.Update × Dreggference.Finality.Ssz.Committee),
      Dreggference.Finality.EthereumChain.Receipt agg n
        (Dreggference.Finality.EthSlab.wordOf wb Dreggference.Finality.EthStep.rootG)
        (Dreggference.Finality.EthStep.bootstrapOf wb) ps (store f'.state) →
      Dreggference.Finality.Ssz.Clash
          (Dreggference.Finality.EthereumChain.receiptSeen hon cp (Dreggference.Finality.EthStep.bootstrapOf wb) ps) ∨
      let h := Dreggference.Finality.EthereumChain.finalHeader (Dreggference.Finality.EthStep.bootstrapOf wb) ps
      b.final h.beacon ∧ h.checked Dreggference.Finality.Ssz.sha ∧
        h.beacon.slot.toNat = (store f'.state).slot ∧ h.execution.stateRoot.toList = root s0 ∧
        (∃ es, es.length = value count ∧ Executed R s0 es f.state ∧ rolling H (L s0) es = f.digest) ∧
        Folds N gas S R f.state (root f.state) :=
  have d := Dreggference.Finality.EthCycle.decided hdom he0 hc hPs lres lok br bi hs0 want len pinned claims
  ⟨d.1, d.2, fun _ lc => TxAnchor.anchored hon trusted anchor lc hR res ok clean start link⟩

#assert_std_axioms finalized_run

end Dreggference.Evm.FinalizedRun
