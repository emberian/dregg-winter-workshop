-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Consensus.Finality
import Solana.SpanReceipt
import Solana.SpanSeamSound

/-!
# A received span of slots under one certificate states Svm's execution of its blocks

`Finality.slot_is_execution` is one block with its own certificate. A span receipt
(`Solana.SpanReceipt`) is `N` consecutive blocks with ONE certificate, for the last: the receiver
(`Solana.SpanReceipt.receive`) chains every block's proof of history and bank step words from the
bank hash it holds, and the last bank step ends at the bank hash the certificate's target names.

`span_is_execution`: when that receiver returns a statement, the certificate's proofs are received
on the tip's public inputs and every block's bank step is satisfied on its public words, and Svm's
run of `N` blocks from the checkpoint is finalized at the tip's slot by Alpenglow's regime, then
the `N` bank steps remove and add, block by block, the root records of exactly the images Svm's
execution changed, unless a SHA-256 collision, a lattice relation between root records or a
BLAKE3 compression collision is exhibited: `Finality.received_roots_are_execution` on the chain
`Solana.SpanReceipt.receive_span_sound` gives.

Who discharges the hypotheses: `run` through `trusted`, `canonical`, `noCollision`, `discipline`
and `fin` as in `Finality.received_roots_are_execution`; `parent`: the receiver, which holds the
checkpoint's bank hash as its parent; `ok`: the receiver's evaluation (`panzk-zkvm`
`solana_slot::span`); `cert`, `banks`, `hE` as in `Solana.SpanReceipt.receive_span_sound`; `len`:
the receiver counts the span's links and its tip.
-/

namespace SolanaLift.Consensus.SpanFinality

open SolanaLift.Consensus.Finality (Within Runs final)
open Solana.Chain (State Block Checkpoint Opens Collision)

set_option autoImplicit false

/-- **A received span receipt states Svm's execution of its blocks.** -/
theorem span_is_execution (hE : Dsig.Bls12381.EndoG1) {sched : List (Nat × Svm.Block)} {b : Svm.SlotBank}
    {h bh : ByteArray} {os : List Svm.BlockOutcome}
    (run : Svm.executeBlocks b h sched = .ok os) (finished : h = b.bankHash bh)
    (noFork₀ : ∀ f ∈ b.hardForks, ¬ (b.parentSlot < f.1 ∧ f.1 ≤ b.slot))
    (sig₀ : b.signatureCount < 2 ^ 64) (size₀ : b.lthash.size = 2048) (within : Within b sched os)
    {cp : Checkpoint} (trusted : cp.bank = Sha256.bytes h)
    {transition : Solana.Votor.Schedule → Solana.Votor.Schedule → Prop}
    {rh : Solana.SlotReceipt.Held} {r : Solana.SpanReceipt.SpanReceipt} {st : Solana.SpanReceipt.SpanStatement}
    (canonical : Solana.Votor.Canonical (Solana.Consensus.checks Solana.AlpenglowBlock.opensTarget transition))
    (noCollision : ¬ Solana.AlpenglowBlock.Collision20)
    (discipline : ∀ s, Solana.Votor.Chain (Solana.Consensus.checks Solana.AlpenglowBlock.opensTarget transition)
        rh.schedule [] s → ∃ bad : Solana.Votor.Voter → Bool,
        5 * Solana.Votor.weight ((Solana.Votor.ranks s).filter bad) < Solana.Votor.weight (Solana.Votor.ranks s) ∧
          Solana.Votor.HonestVotes (Solana.Consensus.checks Solana.AlpenglowBlock.opensTarget transition) s bad)
    (ok : Solana.SpanReceipt.receive rh r = some st) (parent : rh.parent = cp.bank)
    (cert : Dsig.Sidecar.Bls.Received st.tip.payload
      (Solana.Consensus.keyTable (Solana.Votor.ranks rh.schedule) r.tip.cert.notar.bits) st.tip.signature)
    {steps : List Solana.BankKey.Reading} (banks : ∀ x ∈ steps, x.Ok) (seam : Solana.BankKey.Seamed steps)
    (pubs : steps.map (·.pubIo) = st.pubIos)
    {e : (Solana.Consensus.alpenglow Solana.AlpenglowBlock.opensTarget transition).Evidence}
    (fin : (Solana.Consensus.alpenglow Solana.AlpenglowBlock.opensTarget transition).Finalizes (rh.schedule, [])
      e st.tip.target.slot (final b h os).hash)
    (len : r.links.length + 1 = os.length) :
    Collision ∨ ∃ (s0 s : State) (bs : List Solana.Root.Block), bs.length = os.length ∧
      Opens cp s0 ∧ Solana.Root.Chain s0 bs s ∧ s.hash = PanZk.Passkey.beBytes 32 st.tip.target.bank ∧
      Solana.SpanReceipt.Paired (fun (blk : Solana.Root.Block) (x : Solana.SlotReceipt.Bytes × List PanZk.Solana.Poh.Entry) =>
        PanZk.Solana.Poh.Gives .alpenglow x.1 x.2 blk.last blk.signatures) bs (st.slots rh.parentLast) ∧
      ∃ xs : List Block, Runs b sched os xs ∧
        ((∀ (k : Nat) (y : Solana.Root.Block) (x : Block), bs[k]? = some y → xs[k]? = some x →
            Solana.Root.Same y (Solana.Root.block x)) ∨
          Collision ∨
          (∃ k : Nat, ∃ y : Solana.Root.Block, ∃ x : Block, bs[k]? = some y ∧ xs[k]? = some x ∧
            Solana.Root.Relation y.delta (Solana.Root.block x).delta) ∨
          PanZk.Solana.Blake3.Collision) := by
  obtain ⟨received, chain⟩ := Solana.SpanReceipt.receive_span_sound hE ok cert banks seam pubs
  rcases chain with col | ⟨s0, s, bs, l, ⟨oh, x, xl, hx⟩, hc, ends, gives⟩
  · exact .inl col
  · have o : Opens cp s0 := ⟨oh.trans parent, x, xl, parent ▸ hx⟩
    exact .inr ⟨s0, s, bs, l.trans len, o, hc, ends, gives,
      Finality.received_roots_are_execution (held := (rh.schedule, [])) run finished noFork₀ sig₀ size₀ within
        trusted canonical noCollision discipline received fin o hc ends (l.trans len)⟩

/-- **The same from the seam's own run**: `Seamed` is what the seam's verifier accepting gives
(`Solana.SpanSeamSound.spanSeam_sound`), unless the drawn challenge is a root of the difference of the records read
and written, or a sum-check ended true from a false claim (`Escapes`; counted by `seam_roots_le` and
`claim_false_le`). -/
theorem span_accepted_is_execution (hE : Dsig.Bls12381.EndoG1) {sched : List (Nat × Svm.Block)} {b : Svm.SlotBank}
    {h bh : ByteArray} {os : List Svm.BlockOutcome}
    (run : Svm.executeBlocks b h sched = .ok os) (finished : h = b.bankHash bh)
    (noFork₀ : ∀ f ∈ b.hardForks, ¬ (b.parentSlot < f.1 ∧ f.1 ≤ b.slot))
    (sig₀ : b.signatureCount < 2 ^ 64) (size₀ : b.lthash.size = 2048) (within : Within b sched os)
    {cp : Checkpoint} (trusted : cp.bank = Sha256.bytes h)
    {transition : Solana.Votor.Schedule → Solana.Votor.Schedule → Prop}
    {rh : Solana.SlotReceipt.Held} {r : Solana.SpanReceipt.SpanReceipt} {st : Solana.SpanReceipt.SpanStatement}
    (canonical : Solana.Votor.Canonical (Solana.Consensus.checks Solana.AlpenglowBlock.opensTarget transition))
    (noCollision : ¬ Solana.AlpenglowBlock.Collision20)
    (discipline : ∀ s, Solana.Votor.Chain (Solana.Consensus.checks Solana.AlpenglowBlock.opensTarget transition)
        rh.schedule [] s → ∃ bad : Solana.Votor.Voter → Bool,
        5 * Solana.Votor.weight ((Solana.Votor.ranks s).filter bad) < Solana.Votor.weight (Solana.Votor.ranks s) ∧
          Solana.Votor.HonestVotes (Solana.Consensus.checks Solana.AlpenglowBlock.opensTarget transition) s bad)
    (ok : Solana.SpanReceipt.receive rh r = some st) (parent : rh.parent = cp.bank)
    (cert : Dsig.Sidecar.Bls.Received st.tip.payload
      (Solana.Consensus.keyTable (Solana.Votor.ranks rh.schedule) r.tip.cert.notar.bits) st.tip.signature)
    {steps : List Solana.BankKey.Reading} (banks : ∀ x ∈ steps, x.Ok)
    (pubs : steps.map (·.pubIo) = st.pubIos)
    (picks : Solana.SpanSeamSound.picksOk steps = true) {block : Nat → Solana.SpanSeamSound.Block}
    (cov : Solana.SpanSeamSound.Covers block (Solana.SpanSeamSound.links steps)) {lift : Nat} {q : Dsig.BinField.BinExt320}
    {claims : Nat → Dsig.BinField.BinExt320}
    {rounds : Nat → List Dsig.BinField.BinExt320 → Dsig.Piop.UniPoly Dsig.BinField.BinExt320}
    {points : Nat → List Dsig.BinField.BinExt320}
    (acc : Solana.SpanSeamSound.Accepts Solana.SpanSeamSound.ofWord steps block lift q claims rounds points)
    {e : (Solana.Consensus.alpenglow Solana.AlpenglowBlock.opensTarget transition).Evidence}
    (fin : (Solana.Consensus.alpenglow Solana.AlpenglowBlock.opensTarget transition).Finalizes (rh.schedule, [])
      e st.tip.target.slot (final b h os).hash)
    (len : r.links.length + 1 = os.length) :
    Solana.SpanSeamSound.Escapes steps block lift q claims rounds points ∨
    Collision ∨ ∃ (s0 s : State) (bs : List Solana.Root.Block), bs.length = os.length ∧
      Opens cp s0 ∧ Solana.Root.Chain s0 bs s ∧ s.hash = PanZk.Passkey.beBytes 32 st.tip.target.bank ∧
      Solana.SpanReceipt.Paired (fun (blk : Solana.Root.Block) (x : Solana.SlotReceipt.Bytes × List PanZk.Solana.Poh.Entry) =>
        PanZk.Solana.Poh.Gives .alpenglow x.1 x.2 blk.last blk.signatures) bs (st.slots rh.parentLast) ∧
      ∃ xs : List Block, Runs b sched os xs ∧
        ((∀ (k : Nat) (y : Solana.Root.Block) (x : Block), bs[k]? = some y → xs[k]? = some x →
            Solana.Root.Same y (Solana.Root.block x)) ∨
          Collision ∨
          (∃ k : Nat, ∃ y : Solana.Root.Block, ∃ x : Block, bs[k]? = some y ∧ xs[k]? = some x ∧
            Solana.Root.Relation y.delta (Solana.Root.block x).delta) ∨
          PanZk.Solana.Blake3.Collision) := by
  rcases Solana.SpanSeamSound.seamed_of_accepts picks cov acc with seam | esc
  · exact .inr (span_is_execution hE run finished noFork₀ sig₀ size₀ within trusted canonical noCollision discipline ok
      parent cert banks seam pubs fin len)
  · exact .inl esc

#assert_std_axioms span_is_execution span_accepted_is_execution

end SolanaLift.Consensus.SpanFinality
