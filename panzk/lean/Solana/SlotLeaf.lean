-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.SlotChain
import PanZk.Zkvm.CycleVerified

/-!
# A slot's verified leaf: what the recording of the flat verifier must supply

A slot leaf is a cycle Base key whose table carries the recorded verifier of one flat bank-step
proof under a fixed key `K`, and which states the fold's chain of one bank between the two hashes
of that proof's public words (`SlotChain.SlotStart`). `PanZk.Zkvm.CycleVerified.base_verified`
proves the `base` field of `CycleSound.Residual` for any rows and any start predicate the rows
give. This module states, in two structures, what remains for the slot leaf, and proves that it
suffices.

* `FlatSystem R`: the proof system's one assumption, named once: a proof the model verifier accepts
  on public words, with a key's wiring value at the proof's point, means a satisfying trace of the
  key exists, or the failure event `Bad` holds (knowledge soundness of the BinPcs opening and
  Fiat–Shamir for the transcript). It is the hypothesis `sound` that `SlabKey.committed_child`,
  `planned_child` and `BankKey.planned_bank` each take.
* `SlotRecording`: what the leaf key's rows must supply, each field with who owes it.
* `slot_base`: from a recording, the proof system's assumption outside its failure event, and the
  bank key's front-end theorem, `Residual.base` holds with the start predicate `SlotStart bc`. With
  `SlotChain.slots_reached` and `SolanaLift.Consensus.ChainReceipt` that is the whole chain.

The bank key is a fixed key `K`, the same for every slot: a heavy per-slot key cannot be carried
through the cycle (a leaf's carry is `neutral`, `Residual.base`, and carries are claims on the
registration's own maps), and the slot-independent bank circuit that `bankstep` is building is a
`BankCircuit` whose public words also hold the shape's digest. The leaf key's layout is `Rows` and
`pubOf`: the measured verifier of slot 482,658,308's bank step is about 0.9 M extension-field
products and 8,277 Keccak-p12 permutations, larger than today's tree key.
-/

namespace Solana.SlotLeaf

open PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleCounter PanZk.Zkvm.CycleWork PanZk.Zkvm.LineFold
open PanZk.Zkvm.CycleBase PanZk.Zkvm.CycleVerified
open Dsig.Sheetpan (Seg)
open Dsig.Compiler
open SlotChain (BankCircuit OneBank SlotStart)

set_option autoImplicit false

/-- **The proof system's one assumption.** `check pub π v` is the model verifier's acceptance of
proof `π` on public words `pub` with the key's wiring value `v` at the proof's point
(`point pub π`). An accepted proof under the key `k` means `k.proves R pub` (a satisfying trace),
or the failure event `Bad`. Who discharges `sound`: nobody in Lean; it is knowledge soundness of
the BinPcs opening with Fiat–Shamir, the assumption every slab theorem leaves outside (the
`sound` of `SlabKey.committed_child` and `planned_child`), stated here once. -/
structure FlatSystem (R : SlabKey.Rels) where
  Proof : Type
  Pt : Type
  Val : Type
  Bad : Prop
  wiring : SlabKey.Key → Pt → Val
  point : List PanZk.Solana.Fold.Word → Proof → Pt
  check : List PanZk.Solana.Fold.Word → Proof → Val → Prop
  sound : ∀ k pub π, check pub π (wiring k (point pub π)) → Bad ∨ k.proves R pub

/-- **What the slot leaf key's rows must supply**, for the Base key `b`, the proof system `P`, the
bank key `K` and the bank circuit `bc` it proves.

* `Rows`, `pubOf`: the rows the leaf key adds beside `b`'s two pieces, and where on the table the
  flat proof's public words are. The layout is the leaf key's own.
* `accepts`: on a table where `b`'s pieces and `Rows` hold, some proof is accepted by the model
  verifier on `pubOf x` with `K`'s wiring value. It is the composition of the recorded receivers
  in sequence on one transcript, each owed by:
  - the wiring, word-rows and claim-batch receivers: `lv-record`
    (`Dsig.Verifier.LeafSound.wordKey_leaf` for the word-rows-only key; the claim batch's points
    laid on the wiring's and word rows' claim points is still open there);
  - the ArxCo receiver (BLAKE3 and SHA-256 compressions): `lv-arx` (its positions phase);
  - the BinPcs opening of the reduced claim the claim batch leaves: `lv-openc`;
  - the transcript: the leaf's Keccak rows make `LeafLay.TranscriptHolds` of each part
    (`chain_implies_transcript`): no owner;
  - the statement: the transcript absorbs `pubOf x` and `K`'s digest (the header and layout
    binding, Rust today): no owner;
  - the model verifier `check` as one Lean definition whose acceptance is that sequence: no owner
    (`sf-bundle`'s slot receiver is the nearest).
* `start`: the stated start is the chain of one bank between `pubOf x`'s two hashes: the leaf's
  copy rows from the public words to the state words (`slotfold`, `sf-leaf`).
* `front`: `K`'s front-end theorem, a trace of `K` is a trace of the bank circuit `bc`: the bank
  circuit's emitter (`bankstep` for the slot-independent key). -/
structure SlotRecording (perm : List UInt64 → List UInt64) (b : BaseKey) {R : SlabKey.Rels}
    (P : FlatSystem R) (K : SlabKey.Key) (bc : BankCircuit) where
  Rows : (Nat → Seg) → (Nat → UInt64) → Prop
  pubOf : (Nat → UInt64) → List PanZk.Solana.Fold.Word
  accepts : ∀ seg segL x, b.Holds perm seg segL x → Rows seg x →
    ∃ π, P.check (pubOf x) π (P.wiring K (P.point (pubOf x) π))
  start : ∀ seg segL x, b.Holds perm seg segL x → Rows seg x →
    OneBank (statementFrame x b.pos b.p.stateOut.length b.p.pub.length b.pad).state
      (bc.parent (pubOf x)) (bc.child (pubOf x))
  front : SlabKey.Refines (K.proves R) bc.Proved

/-- **The slot leaf's `base` field.** For a slot leaf key with a recording, outside the proof
system's failure event, every accepted Base shell states a start of `SlotStart bc`, with state the
start, leaf digest, size zero and the neutral carry. Who discharges the hypotheses: `rec` as
`SlotRecording` names; `good` is the proof system's assumption (`FlatSystem.sound` holds without
`Bad`); `hs`, `hwidth` as in `base_field`. -/
theorem slot_base (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A PanZk.Zkvm.CycleBase.ι)
    (k : KeyList PanZk.Zkvm.CycleBase.ι) (b : BaseKey) {R : SlabKey.Rels} {P : FlatSystem R} {K : SlabKey.Key}
    {bc : BankCircuit} (rec : SlotRecording perm b P K bc) (good : ¬ P.Bad)
    (hs : 0 < b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0) :
    ∀ tape a f n y, (registered e (k.digest .base) (SlotStart bc) (verifiedShell perm b rec.Rows)).shell tape
        (k.digest .base) a f n y →
      ∃ s, (registered e (k.digest .base) (SlotStart bc) (verifiedShell perm b rec.Rows)).start a s ∧
        f.state = s ∧ f.digest = leafDigest perm s ∧ value n = 0 ∧ y = neutral :=
  base_verified perm e k b rec.Rows (SlotStart bc) (fun seg segL x hold rows => by
    obtain ⟨π, acc⟩ := rec.accepts seg segL x hold rows
    rcases P.sound K _ π acc with bad | proves
    · exact absurd bad good
    · exact ⟨rec.pubOf x, rec.front _ proves, rec.start seg segL x hold rows⟩) hs hwidth

#assert_std_axioms slot_base

end Solana.SlotLeaf
