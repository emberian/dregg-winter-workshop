import SolanaLift.Consensus.Finality
import Solana.SlotLeaf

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
* `slot_chain_is_execution`: `chain_received_roots_are_execution` for the slot registration
  (`Solana.SlotLeaf.slot_residual`): its `Residual` is no longer a premise; what remains of it is
  named hypothesis by hypothesis in the theorem's docstring.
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
* `res`, `clean`: `CycleSound.reaches`' premises; `res` for the slot registration is
  `Solana.SlotLeaf.slot_residual` (its `base` is `slot_base`: a leaf whose carried claim on the
  bank key's weight map holds states a slot start), and the leaf's start predicate is `hst`;
  `slot_chain_is_execution` is that instance.
* `ok`: the receiver's acceptance of the cycle receipt.
* `hcp`, `ends`, `len`: three comparisons the receiver makes on the final state words.
-/

namespace SolanaLift.Consensus.ChainReceipt

open SolanaLift.Consensus.Finality (Within Runs final stateOf finishedInner)
open Solana.Chain (State Block Checkpoint OpensWith Relation delta)
open Solana.SlotChain (BankCircuit SlotStart RootInv slotInputs)
open Solana.FoldChain (BankInvAt Ends)
open PanZk.Solana.Fold (Word dec)
open PanZk.Passkey (sha256)
open PanZk.Solana.Blake3 (compChain)
open PanZk.Zkvm.CycleSound (Run Log Residual Decision Failure Experiment Leaf Compress Combine Play Frame Kind
  JoinRelation)
open PanZk.Zkvm.CycleCounter (Counter value)
open PanZk.Solana.FoldJoin (joinCircuit joinPorts)

set_option autoImplicit false

variable {ι A : Type} {L : Leaf} {H : Compress} {G : Combine} {k : PanZk.Zkvm.CycleKeyList.KeyList ι}
  {deg : Nat} {p : Play ι deg} {ex : Experiment A ι} {a : A} {fr : Frame} {κ : Kind} {count : Counter}
  {coins : List PanZk.Zkvm.LineFold.E}

/-- **A folded chain of tree-opened slots with one certificate at its tip states Svm's
execution.** -/
theorem chain_received_roots_are_execution {sched : List (Nat × Svm.Block)} {b : Svm.SlotBank}
    {h bh : ByteArray} {os : List Svm.BlockOutcome}
    (run : Svm.executeBlocks b h sched = .ok os) (finished : h = b.bankHash bh)
    (noFork₀ : ∀ f ∈ b.hardForks, ¬ (b.parentSlot < f.1 ∧ f.1 ≤ b.slot))
    (sig₀ : b.signatureCount < 2 ^ 64) (size₀ : b.lthash.size = 2048) (within : Within b sched os)
    {cp : Checkpoint} (trusted : cp.bank = Sha256.bytes h)
    {ws : List Solana.AlpenglowBlock.Witness}
    {transition : Solana.Votor.Schedule → Solana.Votor.Schedule → Prop}
    {held : Solana.Votor.Schedule × List Solana.Votor.Schedule}
    (canonical : Solana.Votor.Canonical (Solana.Consensus.checks (Solana.AlpenglowBlock.opensTargetIn ws) transition))
    (noCollision : ¬ Dsig.CollisionIn Solana.AlpenglowBlock.sha20 (ws.flatMap Solana.AlpenglowBlock.witnessInputs))
    {w : Solana.AlpenglowBlock.Witness} (hw : w ∈ ws)
    {c : Solana.Votor.Certificate} {ft : Solana.Votor.Footer} {t : Solana.Votor.Target}
    (received : Solana.Votor.receive (Solana.AlpenglowBlock.runChecks w) held.1 held.2 c ft = some t)
    {e : Solana.Votor.Certificate × Solana.Votor.Footer}
    (fin : (Solana.Consensus.alpenglow (Solana.AlpenglowBlock.opensTargetIn ws) transition).Finalizes held e t.slot
      (final b h os).hash)
    (discipline : ∀ s, Solana.Votor.Chain (Solana.Consensus.checks (Solana.AlpenglowBlock.opensTargetIn ws) transition)
        held.1 held.2 s → ∃ bad : Solana.Votor.Voter → Bool,
        5 * Solana.Votor.weight ((Solana.Votor.ranks s).filter bad) < Solana.Votor.weight (Solana.Votor.ranks s) ∧
          Solana.Votor.HonestVotes (Solana.Consensus.checks (Solana.AlpenglowBlock.opensTargetIn ws) transition) s bad
            (e.1.signatures ++ c.signatures))
    {bc : BankCircuit} (leafEnds : List Word → Ends)
    (hbc : ∀ s, SlotStart bc s → RootInv (dec s).h0 (dec s).h 1 (leafEnds s))
    (res : Residual (fun _ _ _ => False) (JoinRelation joinCircuit joinPorts) L H G k p ex)
    (ok : Decision k ex a fr κ count coins)
    (clean : ¬ Failure ex (fun _ _ _ => False) (JoinRelation joinCircuit joinPorts) L H G k p κ count coins)
    (hst : ∀ s, ex.start a s → SlotStart bc s)
    (hcp : cp.bank = (dec fr.state).h0) (ends : (dec fr.state).h = PanZk.Passkey.beBytes 32 t.bank)
    (len : value count + 1 = os.length) :
    ∃ log : Log, log.size = value count ∧
      Run (fun _ _ _ => False) (JoinRelation joinCircuit joinPorts) (SlotStart bc) log fr.state ∧
      (Dsig.CollisionIn sha256 (slotInputs leafEnds log) ∨
        ∃ (inner : List UInt8) (s0 s : State) (bs : List Solana.Root.Block), bs.length = os.length ∧
          OpensWith cp inner s0 ∧ Solana.Root.Chain s0 bs s ∧ s.hash = PanZk.Passkey.beBytes 32 t.bank ∧
          ∃ xs : List Block, Runs b sched os xs ∧
            ((∀ (k : Nat) (y : Solana.Root.Block) (x : Block), bs[k]? = some y → xs[k]? = some x →
                Solana.Root.Same y (Solana.Root.block x)) ∨
              Dsig.CollisionIn sha256
                (Solana.Root.receiptInputs inner s0 bs ++
                  Solana.Chain.receiptInputs (finishedInner b bh) (stateOf b h) xs) ∨
              (∃ k : Nat, ∃ y : Solana.Root.Block, ∃ x : Block, bs[k]? = some y ∧ xs[k]? = some x ∧
                Solana.Root.Relation y.delta (Solana.Root.block x).delta) ∨
              Dsig.CollisionIn compChain (xs.flatMap Solana.Root.blockBlake3Inputs))) := by
  obtain ⟨-, -, -, log, size, rlog, inv⟩ := Solana.SlotChain.open_slots_reached leafEnds hbc res ok clean hst
  refine ⟨log, size, rlog, ?_⟩
  rcases inv with all | col
  · obtain ⟨inner, s0, s, bs, l, o, ch, hs⟩ := all cp hcp
    exact .inr ⟨inner, s0, s, bs, l.trans len, o, ch, hs.trans ends,
      Finality.received_roots_are_execution run finished noFork₀ sig₀ size₀ within trusted canonical
        noCollision hw received fin discipline o ch (hs.trans ends) (l.trans len)⟩
  · exact .inl col

/-- **A folded chain of whole-image slots with one certificate at its tip states Svm's
execution**, image by image. -/
theorem chain_received_is_execution {sched : List (Nat × Svm.Block)} {b : Svm.SlotBank}
    {h bh : ByteArray} {os : List Svm.BlockOutcome}
    (run : Svm.executeBlocks b h sched = .ok os) (finished : h = b.bankHash bh)
    (noFork₀ : ∀ f ∈ b.hardForks, ¬ (b.parentSlot < f.1 ∧ f.1 ≤ b.slot))
    (sig₀ : b.signatureCount < 2 ^ 64) (size₀ : b.lthash.size = 2048) (within : Within b sched os)
    {cp : Checkpoint} (trusted : cp.bank = Sha256.bytes h)
    {ws : List Solana.AlpenglowBlock.Witness}
    {transition : Solana.Votor.Schedule → Solana.Votor.Schedule → Prop}
    {held : Solana.Votor.Schedule × List Solana.Votor.Schedule}
    (canonical : Solana.Votor.Canonical (Solana.Consensus.checks (Solana.AlpenglowBlock.opensTargetIn ws) transition))
    (noCollision : ¬ Dsig.CollisionIn Solana.AlpenglowBlock.sha20 (ws.flatMap Solana.AlpenglowBlock.witnessInputs))
    {w : Solana.AlpenglowBlock.Witness} (hw : w ∈ ws)
    {c : Solana.Votor.Certificate} {ft : Solana.Votor.Footer} {t : Solana.Votor.Target}
    (received : Solana.Votor.receive (Solana.AlpenglowBlock.runChecks w) held.1 held.2 c ft = some t)
    {e : Solana.Votor.Certificate × Solana.Votor.Footer}
    (fin : (Solana.Consensus.alpenglow (Solana.AlpenglowBlock.opensTargetIn ws) transition).Finalizes held e t.slot
      (final b h os).hash)
    (discipline : ∀ s, Solana.Votor.Chain (Solana.Consensus.checks (Solana.AlpenglowBlock.opensTargetIn ws) transition)
        held.1 held.2 s → ∃ bad : Solana.Votor.Voter → Bool,
        5 * Solana.Votor.weight ((Solana.Votor.ranks s).filter bad) < Solana.Votor.weight (Solana.Votor.ranks s) ∧
          Solana.Votor.HonestVotes (Solana.Consensus.checks (Solana.AlpenglowBlock.opensTargetIn ws) transition) s bad
            (e.1.signatures ++ c.signatures))
    {bc : BankCircuit} (leafEnds : List Word → Ends)
    (hbc : ∀ s, SlotStart bc s → BankInvAt (dec s).h0 (dec s).h 1 (leafEnds s))
    (res : Residual (fun _ _ _ => False) (JoinRelation joinCircuit joinPorts) L H G k p ex)
    (ok : Decision k ex a fr κ count coins)
    (clean : ¬ Failure ex (fun _ _ _ => False) (JoinRelation joinCircuit joinPorts) L H G k p κ count coins)
    (hst : ∀ s, ex.start a s → SlotStart bc s)
    (hcp : cp.bank = (dec fr.state).h0) (ends : (dec fr.state).h = PanZk.Passkey.beBytes 32 t.bank)
    (len : value count + 1 = os.length) :
    ∃ log : Log, log.size = value count ∧
      Run (fun _ _ _ => False) (JoinRelation joinCircuit joinPorts) (SlotStart bc) log fr.state ∧
      (Dsig.CollisionIn sha256 (slotInputs leafEnds log) ∨
        ∃ (inner : List UInt8) (s0 : State) (bs : List Block), bs.length = os.length ∧
          Solana.Chain.ReceiptWith cp inner s0 bs (PanZk.Passkey.beBytes 32 t.bank) ∧
          ∃ xs : List Block, Runs b sched os xs ∧
            ((∀ (k : Nat) (x y : Block), xs[k]? = some x → bs[k]? = some y →
                delta y.changes = delta x.changes) ∨
              Dsig.CollisionIn sha256
                (Solana.Chain.receiptInputs (finishedInner b bh) (stateOf b h) xs ++
                  Solana.Chain.receiptInputs inner s0 bs) ∨
              ∃ k : Nat, ∃ x y : Block, xs[k]? = some x ∧ bs[k]? = some y ∧ Relation x.changes y.changes)) := by
  obtain ⟨-, -, -, log, size, rlog, inv⟩ := Solana.SlotChain.slots_reached leafEnds hbc res ok clean hst
  refine ⟨log, size, rlog, ?_⟩
  rcases inv with all | col
  · obtain ⟨inner, s0, bs, l, rc⟩ := all cp hcp
    rw [ends] at rc
    have fin' := Solana.AlpenglowBlock.run_finalizes transition hw (s := held.1) (changes := held.2) received
    exact .inr ⟨inner, s0, bs, l.trans len, rc,
      Finality.finalized_is_execution run finished noFork₀ sig₀ size₀ within trusted fin
        ⟨_, fin', rc⟩ (Solana.AlpenglowBlock.alpenglow_safe canonical noCollision discipline) (l.trans len)⟩
  · exact .inl col

section SlotRegistration

open Solana.SlotLeaf (FlatSystem SlotRecording slotExp slot_residual)
open PanZk.Zkvm.CycleBase (BaseKey)
open PanZk.Zkvm.CycleWork (leafDigest stepDigest joinDigest)
open PanZk.Zkvm.CyclePool (Pool Closes)
open PanZk.Zkvm.CycleUnified (Registered)
open PanZk.Zkvm.CycleJoin (Tree Distinct)

/-- **A chain receipt under the slot registration, with one certificate at its tip, is Svm's
execution of as many blocks.** A cycle receipt accepted (`ok`) under the slot registration
(`Solana.SlotLeaf.slotExp`: verified slot leaves of tree-opened bank steps, the bank fold's Join
program under both Join keys, no Step key), outside the failure event of its line folds (`clean`),
whose final state words the receiver compares with the checkpoint (`hcp`), with the bank hash the
tip certificate names (`ends`) and with Svm's number of blocks (`len`): the receipt's chain over
root records removes and adds, at every bank, the root records of exactly the images Svm's
execution changed, or a SHA-256 collision, a lattice relation between root records or a BLAKE3
compression collision is exhibited. `chain_received_roots_are_execution` with `res :=
slot_residual …` and the start predicate `SlotStart bc` (`hst` by definition).

What is still a hypothesis, and who discharges it:
* Consensus and Svm (`run` … `fin`): as in `chain_received_roots_are_execution`.
* `hbc`: the tree-opened bank circuit's front-end theorem (`SlotChain.openStep_roots` for today's
  emitted circuit; `bankstep` for the slot-independent key).
* `rec : SlotRecording`: the leaf key's rows: the recorded receivers (`lv-record`, `lv-arx`,
  `lv-openc`), the transcript's Keccak relation and the statement binding (no owner), the model
  verifier `check` and its point as Lean definitions (no owner), that the leaf key installs the
  carry piece `Dsig.Sheetpan.Carry.template` (whose carried claim `CycleVerified.carry_claim`
  proves) and its parameter table (the registration; `selects_slot` for the selector bits), the
  start's copy rows (`slotfold`, `sf-leaf`), `front` (the bank circuit's emitter).
* `good`: the flat proof system's assumption (`FlatSystem.sound` outside `Bad`: BinPcs knowledge
  soundness and Fiat–Shamir), not discharged in Lean.
* `ext`, `closes`: knowledge soundness of the Slab proof under each child key with Fiat–Shamir,
  and the pool opening's part of the forest opening's (`CycleResolve.Extraction`,
  `CyclePool.Closes`), not discharged in Lean.
* `hreg`, `hmap`, `hp`, `hnostep`, `hd`, `hsel`, `hjc`, `hjp`, `hjh`, `hk2`, `hk4`, `h2`, `h4`,
  `hs`, `hp2`, `hp4`, `hg`, `hgj`: the registration's definition and `cycle.rs` `Form`/`prepare`,
  as `slot_residual` lists them.
* `clean`: the failure event; `Solana.SlotLeaf.slot_failures` counts it at line degree 82 from
  each listed map's degree, the bank key's weight map's (`Bounded 79`) owed by its evaluator. -/
theorem slot_chain_is_execution {sched : List (Nat × Svm.Block)} {b : Svm.SlotBank}
    {h bh : ByteArray} {os : List Svm.BlockOutcome}
    (run : Svm.executeBlocks b h sched = .ok os) (finished : h = b.bankHash bh)
    (noFork₀ : ∀ f ∈ b.hardForks, ¬ (b.parentSlot < f.1 ∧ f.1 ≤ b.slot))
    (sig₀ : b.signatureCount < 2 ^ 64) (size₀ : b.lthash.size = 2048) (within : Within b sched os)
    {cp : Checkpoint} (trusted : cp.bank = Sha256.bytes h)
    {ws : List Solana.AlpenglowBlock.Witness}
    {transition : Solana.Votor.Schedule → Solana.Votor.Schedule → Prop}
    {held : Solana.Votor.Schedule × List Solana.Votor.Schedule}
    (canonical : Solana.Votor.Canonical (Solana.Consensus.checks (Solana.AlpenglowBlock.opensTargetIn ws) transition))
    (noCollision : ¬ Dsig.CollisionIn Solana.AlpenglowBlock.sha20 (ws.flatMap Solana.AlpenglowBlock.witnessInputs))
    {w : Solana.AlpenglowBlock.Witness} (hw : w ∈ ws)
    {c : Solana.Votor.Certificate} {ft : Solana.Votor.Footer} {t : Solana.Votor.Target}
    (received : Solana.Votor.receive (Solana.AlpenglowBlock.runChecks w) held.1 held.2 c ft = some t)
    {e : Solana.Votor.Certificate × Solana.Votor.Footer}
    (fin : (Solana.Consensus.alpenglow (Solana.AlpenglowBlock.opensTargetIn ws) transition).Finalizes held e t.slot
      (final b h os).hash)
    (discipline : ∀ s, Solana.Votor.Chain (Solana.Consensus.checks (Solana.AlpenglowBlock.opensTargetIn ws) transition)
        held.1 held.2 s → ∃ bad : Solana.Votor.Voter → Bool,
        5 * Solana.Votor.weight ((Solana.Votor.ranks s).filter bad) < Solana.Votor.weight (Solana.Votor.ranks s) ∧
          Solana.Votor.HonestVotes (Solana.Consensus.checks (Solana.AlpenglowBlock.opensTargetIn ws) transition) s bad
            (e.1.signatures ++ c.signatures))
    {bc : BankCircuit} (leafEnds : List Word → Ends)
    (hbc : ∀ s, SlotStart bc s → RootInv (dec s).h0 (dec s).h 1 (leafEnds s))
    (perm : List UInt64 → List UInt64) {Hd O Pf : Type} (ex : Experiment A PanZk.Zkvm.CycleBase.ι)
    (P : Pool A PanZk.Zkvm.CycleBase.ι Hd O Pf) (k : PanZk.Zkvm.CycleKeyList.KeyList PanZk.Zkvm.CycleBase.ι)
    (play : Play PanZk.Zkvm.CycleBase.ι deg) (bk : BaseKey)
    {R : Dsig.Compiler.SlabKey.Rels} {FS : FlatSystem R} {K : Dsig.Compiler.SlabKey.Key}
    (rec : SlotRecording perm bk k FS K bc) (hmap : (k.maps rec.flat).weight = FS.wiring K)
    (good : ¬ FS.Bad) (hs : 0 < bk.p.stateOut.length)
    (tr : Tree) (hjc : tr.j2.c = joinCircuit) (hjp : tr.j2.p = joinPorts) (hjh : tr.j2.hs = [])
    (hd : Distinct k) (z : PanZk.Zkvm.CycleBase.ι) (hsel : k.sel = [z] ++ PanZk.Zkvm.CycleStep.treeSel)
    (hp2 : tr.j2.geo.Below [z]) (hp4 : tr.j4.geo.Below [z])
    (hk2 : 0 < tr.j2.y.copies) (hk4 : 0 < tr.j4.y.copies) (h2 : k.fan .closed = tr.j2.fan)
    (h4 : k.fan .shared = tr.j4.fan) (hg : P.g.Fits) (hgj : tr.j2.geo = P.g)
    (hreg : Registered k P.parts) (hp : ex.pooled = P.pooled) (hnostep : P.key (k.digest .step) = none)
    (ext : ∀ κ, κ ≠ .step → k.Has κ → ∀ tape a g n y π, P.parts.verifier.recorded tape (k.digest κ) a g n y π →
      P.parts.verifier.accepts (k.digest κ) π →
      ex.openBad ∨ (slotExp perm ex P k play bk rec.Rows bc tr).shell tape (k.digest κ) a g n y)
    (closes : Closes P) (hPoolBad : ∀ pf ms, P.pool pf ms → P.poolBad pf ms → ex.openBad)
    (ok : Decision k (slotExp perm ex P k play bk rec.Rows bc tr) a fr κ count coins)
    (clean : ¬ Failure (slotExp perm ex P k play bk rec.Rows bc tr) (fun _ _ _ => False) (JoinRelation joinCircuit joinPorts) (leafDigest perm)
      (stepDigest perm) (joinDigest perm) k play κ count coins)
    (hcp : cp.bank = (dec fr.state).h0) (ends : (dec fr.state).h = PanZk.Passkey.beBytes 32 t.bank)
    (len : value count + 1 = os.length) :
    ∃ log : Log, log.size = value count ∧
      Run (fun _ _ _ => False) (JoinRelation joinCircuit joinPorts) (SlotStart bc) log fr.state ∧
      (Dsig.CollisionIn sha256 (slotInputs leafEnds log) ∨
        ∃ (inner : List UInt8) (s0 s : State) (bs : List Solana.Root.Block), bs.length = os.length ∧
          OpensWith cp inner s0 ∧ Solana.Root.Chain s0 bs s ∧ s.hash = PanZk.Passkey.beBytes 32 t.bank ∧
          ∃ xs : List Block, Runs b sched os xs ∧
            ((∀ (k : Nat) (y : Solana.Root.Block) (x : Block), bs[k]? = some y → xs[k]? = some x →
                Solana.Root.Same y (Solana.Root.block x)) ∨
              Dsig.CollisionIn sha256
                (Solana.Root.receiptInputs inner s0 bs ++
                  Solana.Chain.receiptInputs (finishedInner b bh) (stateOf b h) xs) ∨
              (∃ k : Nat, ∃ y : Solana.Root.Block, ∃ x : Block, bs[k]? = some y ∧ xs[k]? = some x ∧
                Solana.Root.Relation y.delta (Solana.Root.block x).delta) ∨
              Dsig.CollisionIn compChain (xs.flatMap Solana.Root.blockBlake3Inputs))) :=
  chain_received_roots_are_execution run finished noFork₀ sig₀ size₀ within trusted canonical noCollision
    hw received fin discipline leafEnds hbc
    (slot_residual perm ex P k play bk rec hmap good hs tr hjc hjp hjh hd z hsel hp2 hp4 hk2 hk4 h2 h4 hg hgj
      hreg hp hnostep ext closes hPoolBad)
    ok clean (fun _ h => h) hcp ends len

end SlotRegistration

#assert_std_axioms chain_received_roots_are_execution chain_received_is_execution slot_chain_is_execution

end SolanaLift.Consensus.ChainReceipt
