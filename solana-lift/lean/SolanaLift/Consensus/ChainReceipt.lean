import SolanaLift.Consensus.Finality
import Solana.SlotChain

/-!
# One certificate at the tip makes a folded chain of slots Svm's execution

A chain receipt is one cycle receipt whose leaves are slots' bank steps
(`Solana.SlotChain.SlotStart`) joined by the bank fold's Join program, and beside it ONE
Alpenglow certificate, for the chain's last bank hash. A bank hash contains its parent's, so the
finality of the tip is the chain's; nothing per slot is certified.

* `chain_received_roots_are_execution`: tree-opened slot leaves. The cycle receipt is accepted
  (`CycleSound.reaches`, its premises `Residual` and `¬ Failure` as they are), the receiver reads
  from the final state words the first bank hash `h0` (the checkpoint's), the last `h` (the bank
  hash the certificate's target names) and the count `k = value count + 1` (Svm's number of
  blocks). Then the receipt's chain over root records removes and adds, at every bank, the root
  records of exactly the images Svm's execution changed, unless a SHA-256 collision, a lattice
  relation between root records or a BLAKE3 compression collision is exhibited: the conclusion of
  `Finality.received_roots_are_execution`, for any number of slots.
* `chain_received_is_execution`: whole-image slot leaves. The receipt is `Consensus.Finalized`
  by the tip's certificate (`AlpenglowBlock.run_finalizes`), and `Finality.finalized_is_execution`
  gives the image-level conclusion: every bank removes and adds exactly the account images Svm
  changed, unless a SHA-256 collision or a lattice relation is exhibited.

Who discharges the hypotheses:
* `run` through `trusted`, `canonical`, `noCollision`, `discipline`, `received`, `fin`: as in
  `received_roots_are_execution` (Svm's run, the checkpoint, Alpenglow's safety premises, the
  receiver's evaluation of `Votor.receive (runChecks w)` on the tip's certificate, the consensus
  claim).
* `hbc`: the bank circuit's front-end theorem (`SlotChain.openStep_roots`,
  `SlotChain.wholeStep_whole` for today's emitted circuits).
* `res`, `clean`: `CycleSound.reaches`' premises; `res.base` for slot leaves is
  `Solana.SlotLeaf.slot_base` (a leaf whose carried claim on the bank key's weight map holds
  states a slot start), and the leaf's start predicate is `hst`.
* `ok`: the receiver's acceptance of the cycle receipt.
* `hcp`, `ends`, `len`: three comparisons the receiver makes on the final state words.
-/

namespace SolanaLift.Consensus.ChainReceipt

open SolanaLift.Consensus.Finality (Within Runs final)
open Solana.Chain (State Block Checkpoint Opens Collision Relation delta)
open Solana.SlotChain (BankCircuit SlotStart)
open PanZk.Solana.Fold (dec)
open PanZk.Zkvm.CycleSound (Residual Decision Failure Experiment Leaf Compress Combine Play Frame Kind
  JoinRelation)
open PanZk.Zkvm.CycleCounter (Counter value)
open PanZk.Solana.FoldJoin (joinCircuit joinPorts)

set_option autoImplicit false

variable {ι A : Type} {L : Leaf} {H : Compress} {G : Combine} {k : PanZk.Zkvm.CycleKeyList.KeyList ι}
  {p : Play ι} {ex : Experiment A ι} {a : A} {fr : Frame} {κ : Kind} {count : Counter}
  {coins : List PanZk.Zkvm.LineFold.E}

/-- **A folded chain of tree-opened slots with one certificate at its tip states Svm's
execution.** -/
theorem chain_received_roots_are_execution {sched : List (Nat × Svm.Block)} {b : Svm.SlotBank}
    {h bh : ByteArray} {os : List Svm.BlockOutcome}
    (run : Svm.executeBlocks b h sched = .ok os) (finished : h = b.bankHash bh)
    (noFork₀ : ∀ f ∈ b.hardForks, ¬ (b.parentSlot < f.1 ∧ f.1 ≤ b.slot))
    (sig₀ : b.signatureCount < 2 ^ 64) (size₀ : b.lthash.size = 2048) (within : Within b sched os)
    {cp : Checkpoint} (trusted : cp.bank = Sha256.bytes h)
    {transition : Solana.Votor.Schedule → Solana.Votor.Schedule → Prop}
    {held : Solana.Votor.Schedule × List Solana.Votor.Schedule}
    (canonical : Solana.Votor.Canonical (Solana.Consensus.checks Solana.AlpenglowBlock.opensTarget transition))
    (noCollision : ¬ Solana.AlpenglowBlock.Collision20)
    (discipline : ∀ s, Solana.Votor.Chain (Solana.Consensus.checks Solana.AlpenglowBlock.opensTarget transition)
        held.1 held.2 s → ∃ bad : Solana.Votor.Voter → Bool,
        5 * Solana.Votor.weight ((Solana.Votor.ranks s).filter bad) < Solana.Votor.weight (Solana.Votor.ranks s) ∧
          Solana.Votor.HonestVotes (Solana.Consensus.checks Solana.AlpenglowBlock.opensTarget transition) s bad)
    {w : Solana.AlpenglowBlock.Witness} {c : Solana.Votor.Certificate} {ft : Solana.Votor.Footer}
    {t : Solana.Votor.Target}
    (received : Solana.Votor.receive (Solana.AlpenglowBlock.runChecks w) held.1 held.2 c ft = some t)
    {e : (Solana.Consensus.alpenglow Solana.AlpenglowBlock.opensTarget transition).Evidence}
    (fin : (Solana.Consensus.alpenglow Solana.AlpenglowBlock.opensTarget transition).Finalizes held e t.slot
      (final b h os).hash)
    {bc : BankCircuit} (hbc : bc.Roots)
    (res : Residual (fun _ _ _ => False) (JoinRelation joinCircuit joinPorts) L H G k p ex)
    (ok : Decision k ex a fr κ count coins)
    (clean : ¬ Failure A (fun _ _ _ => False) (JoinRelation joinCircuit joinPorts) L H G k p κ count coins)
    (hst : ∀ s, ex.start a s → SlotStart bc s)
    (hcp : cp.bank = (dec fr.state).h0) (ends : (dec fr.state).h = PanZk.Passkey.beBytes 32 t.bank)
    (len : value count + 1 = os.length) :
    Collision ∨ ∃ (s0 s : State) (bs : List Solana.Root.Block), bs.length = os.length ∧
      Opens cp s0 ∧ Solana.Root.Chain s0 bs s ∧ s.hash = PanZk.Passkey.beBytes 32 t.bank ∧
      ∃ xs : List Block, Runs b sched os xs ∧
        ((∀ (k : Nat) (y : Solana.Root.Block) (x : Block), bs[k]? = some y → xs[k]? = some x →
            Solana.Root.Same y (Solana.Root.block x)) ∨
          Collision ∨
          (∃ k : Nat, ∃ y : Solana.Root.Block, ∃ x : Block, bs[k]? = some y ∧ xs[k]? = some x ∧
            Solana.Root.Relation y.delta (Solana.Root.block x).delta) ∨
          PanZk.Solana.Blake3.Collision) := by
  obtain ⟨-, -, -, inv⟩ := Solana.SlotChain.open_slots_reached hbc res ok clean hst
  rcases inv with all | col
  · obtain ⟨s0, s, bs, l, o, ch, hs⟩ := all cp hcp
    exact .inr ⟨s0, s, bs, l.trans len, o, ch, hs.trans ends,
      Finality.received_roots_are_execution run finished noFork₀ sig₀ size₀ within trusted canonical
        noCollision discipline received fin o ch (hs.trans ends) (l.trans len)⟩
  · exact .inl col

/-- **A folded chain of whole-image slots with one certificate at its tip states Svm's
execution**, image by image. -/
theorem chain_received_is_execution {sched : List (Nat × Svm.Block)} {b : Svm.SlotBank}
    {h bh : ByteArray} {os : List Svm.BlockOutcome}
    (run : Svm.executeBlocks b h sched = .ok os) (finished : h = b.bankHash bh)
    (noFork₀ : ∀ f ∈ b.hardForks, ¬ (b.parentSlot < f.1 ∧ f.1 ≤ b.slot))
    (sig₀ : b.signatureCount < 2 ^ 64) (size₀ : b.lthash.size = 2048) (within : Within b sched os)
    {cp : Checkpoint} (trusted : cp.bank = Sha256.bytes h)
    {transition : Solana.Votor.Schedule → Solana.Votor.Schedule → Prop}
    {held : Solana.Votor.Schedule × List Solana.Votor.Schedule}
    (canonical : Solana.Votor.Canonical (Solana.Consensus.checks Solana.AlpenglowBlock.opensTarget transition))
    (noCollision : ¬ Solana.AlpenglowBlock.Collision20)
    (discipline : ∀ s, Solana.Votor.Chain (Solana.Consensus.checks Solana.AlpenglowBlock.opensTarget transition)
        held.1 held.2 s → ∃ bad : Solana.Votor.Voter → Bool,
        5 * Solana.Votor.weight ((Solana.Votor.ranks s).filter bad) < Solana.Votor.weight (Solana.Votor.ranks s) ∧
          Solana.Votor.HonestVotes (Solana.Consensus.checks Solana.AlpenglowBlock.opensTarget transition) s bad)
    {w : Solana.AlpenglowBlock.Witness} {c : Solana.Votor.Certificate} {ft : Solana.Votor.Footer}
    {t : Solana.Votor.Target}
    (received : Solana.Votor.receive (Solana.AlpenglowBlock.runChecks w) held.1 held.2 c ft = some t)
    {e : (Solana.Consensus.alpenglow Solana.AlpenglowBlock.opensTarget transition).Evidence}
    (fin : (Solana.Consensus.alpenglow Solana.AlpenglowBlock.opensTarget transition).Finalizes held e t.slot
      (final b h os).hash)
    {bc : BankCircuit} (hbc : bc.Whole)
    (res : Residual (fun _ _ _ => False) (JoinRelation joinCircuit joinPorts) L H G k p ex)
    (ok : Decision k ex a fr κ count coins)
    (clean : ¬ Failure A (fun _ _ _ => False) (JoinRelation joinCircuit joinPorts) L H G k p κ count coins)
    (hst : ∀ s, ex.start a s → SlotStart bc s)
    (hcp : cp.bank = (dec fr.state).h0) (ends : (dec fr.state).h = PanZk.Passkey.beBytes 32 t.bank)
    (len : value count + 1 = os.length) :
    Collision ∨ ∃ bs : List Block, bs.length = os.length ∧
      Solana.Chain.Receipt cp bs (PanZk.Passkey.beBytes 32 t.bank) ∧
      ∃ xs : List Block, Runs b sched os xs ∧
        ((∀ (k : Nat) (x y : Block), xs[k]? = some x → bs[k]? = some y →
            delta y.changes = delta x.changes) ∨
          Collision ∨
          ∃ k : Nat, ∃ x y : Block, xs[k]? = some x ∧ bs[k]? = some y ∧ Relation x.changes y.changes) := by
  obtain ⟨-, -, -, inv⟩ := Solana.SlotChain.slots_reached hbc res ok clean hst
  rcases inv with all | col
  · obtain ⟨bs, l, rc⟩ := all cp hcp
    rw [ends] at rc
    have fin' := Solana.AlpenglowBlock.run_finalizes transition (s := held.1) (changes := held.2) received
    exact .inr ⟨bs, l.trans len, rc,
      Finality.finalized_is_execution run finished noFork₀ sig₀ size₀ within trusted
        (Solana.AlpenglowBlock.alpenglow_safe canonical noCollision discipline) fin
        ⟨_, fin', rc⟩ (l.trans len)⟩
  · exact .inl col

#assert_std_axioms chain_received_roots_are_execution chain_received_is_execution

end SolanaLift.Consensus.ChainReceipt
