import PanZk.Zkvm.CycleBase
import Dsig.Verifier.LeafSound

/-! # A verified leaf: the `base` field of `CycleSound.Residual` for a Base key with more rows

A verified leaf is a Base key (`CycleBase.BaseKey`: the work piece and the leaf piece) whose table
also carries the rows of a recorded verifier: on a table where they hold, some flat proof is
accepted on public words the leaf's start stands for. `CycleBase.base_field` proves `base` for
the shells on which the two pieces hold; rows a key adds only shrink that set of tables, and what
they add is a property of the start.

* `verifiedShell perm b Rows`: the statement of a table on which the Base key's two pieces hold
  and the key's further rows `Rows` hold, read as `Cycle::read` reads it. `Rows` takes the table's
  segments and statement words, so the leaf key's layout (which segment holds which receiver,
  where each slot is) is a parameter of the key, not one of the registration's existing sizes.
* `base_verified`: `Residual.base` at `L := leafDigest perm` for
  `registered e (k.digest .base) St (verifiedShell perm b Rows)`, for every start predicate `St`
  that a table's rows give (`hV`: the pieces and `Rows` hold, then `St` holds of the stated
  start). With `Rows := fun _ _ => True` and `St := fun _ => True` it is `base_stated`.
* `claimBatch_base`: the instance for the recorded claim-batch receiver laid in segment `j`
  (`Dsig.Verifier.LeafSound.claimBatch_leaf`): its rows, check rows and zero row, and its
  transcript port. Its start predicate is that the compiled `ClaimBatchC.receive` run at the
  model the slots hold accepts and the duplex draws the challenge slots' limbs in order. Nothing
  in the claim batch's rows reads the start: binding the receivers' inputs to the public words
  the start stands for is the recording's `statement` part (`Solana.SlotLeaf.SlotRecording`).

What `base_verified` does not cover, and who does: as for `base_field`, that an accepted Base
receipt has such a table (knowledge soundness of the Slab proof under the leaf key, Fiat–Shamir),
the Keccak coprocessor computing `perm`, and that the Rust leaf key installs these pieces and rows
at these parameters.
-/

namespace PanZk.Zkvm.CycleVerified

open PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleCounter PanZk.Zkvm.CycleWork PanZk.Zkvm.LineFold
open PanZk.Zkvm.CycleBase
open Dsig.Sheetpan

set_option autoImplicit false

/-- The shells of a verified leaf key: tables on which the Base key's pieces and the key's further
rows `Rows` hold, read as `Cycle::read` reads them. -/
def verifiedShell {A : Type} (perm : List UInt64 → List UInt64) (b : BaseKey)
    (Rows : (Nat → Seg) → (Nat → UInt64) → Prop) : List E → A → Frame → Counter → Carry ι → Prop :=
  fun _ _ f n y => ∃ seg segL x, b.Holds perm seg segL x ∧ Rows seg x ∧
    f = statementFrame x b.pos b.p.stateOut.length b.p.pub.length b.pad ∧
    n = countOf x (sizeAt b.leaf) ∧ y = carryOf x (carryAt b.leaf)

/-- **`Residual.base` for a verified leaf key.** Every Base shell of
`registered e (k.digest .base) St (verifiedShell perm b Rows)` states a start `s` that `St`
admits, with state `s`, digest `leafDigest perm s`, size zero and the neutral carry. Who
discharges the hypotheses: `hV` is the theorem of the key's rows (for a recorded receiver, its
`*_leaf` theorem composed with what binds its inputs to the start); `hs` and `hwidth` as in
`base_field`. -/
theorem base_verified (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A ι)
    (k : KeyList ι) (b : BaseKey) (Rows : (Nat → Seg) → (Nat → UInt64) → Prop)
    (St : List Word → Prop)
    (hV : ∀ seg segL x, b.Holds perm seg segL x → Rows seg x →
      St (statementFrame x b.pos b.p.stateOut.length b.p.pub.length b.pad).state)
    (hs : 0 < b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0) :
    ∀ tape a f n y, (registered e (k.digest .base) St (verifiedShell perm b Rows)).shell tape
        (k.digest .base) a f n y →
      ∃ s, (registered e (k.digest .base) St (verifiedShell perm b Rows)).start a s ∧ f.state = s ∧
        f.digest = leafDigest perm s ∧ value n = 0 ∧ y = neutral := by
  intro tape a f n y hsh
  obtain ⟨-, seg, segL, x, hold, rows, hf, hn, hy⟩ | ⟨hne, -⟩ := hsh
  · obtain ⟨s, -, hst, hdig, hval, hneu⟩ := base_stated perm e k b hs hwidth tape a f n y
      (.inl ⟨rfl, seg, segL, x, hold, hf, hn, hy⟩)
    refine ⟨s, ?_, hst, hdig, hval, hneu⟩
    show St s
    rw [← hst, hf]
    exact hV seg segL x hold rows
  · exact absurd rfl hne

/-! ## The recorded claim-batch receiver as a leaf's rows -/

section claimBatch

open Dsig.Verifier Dsig.Verifier.LeafSound Dsig.Verifier.LeafLay
open Dsig.Compiler.Trace Dsig.Sheetpan.GatesSound Dsig.Sheetpan.TraceRows
open Dsig.Emit.Duplex (Permutation run)
open Lean.Grind (CommRing)

variable {F : Type} [CommRing F] [Permutation] (d : Decode F) (ps : List Nat) (j : Nat)
  (L : LeafLay) (A' : AbsLay) (np : Nat) (ptSlot : Nat → Nat) (w : UInt64 → UInt64) (K : UInt64)
  (defer : Bool) (init : Array Tree) (maxT n0 : Nat) (d0 : Dsig.Emit.Duplex.Duplex)

/-- The recorded claim-batch receiver's rows in segment `j`: its zero row, its rows and check
rows laid out by the recording's events, and its transcript port from the duplex state `d0`. -/
def claimBatchRows : (Nat → Seg) → (Nat → UInt64) → Prop := fun seg _ =>
  AllHold (d := d) (w := seg j) (ps := ps) [zeroRow L.zSlot] ∧
  AllHold (d := d) (w := seg j) (ps := ps)
    (ClaimBatchCRows.receiveRows w K defer init (claimInp L np ptSlot w K defer init) maxT n0).rows.toList ∧
  AllHold (d := d) (w := seg j) (ps := ps)
    (ClaimBatchCRows.receiveChecks w K defer init (claimInp L np ptSlot w K defer init) maxT n0).toList ∧
  TranscriptHolds L A' (seg j) (ClaimBatchCRecv.recordedEvents w K defer init) d0

/-- What the claim-batch rows give: on some segment, the compiled receiver run at the slots'
model accepts, and the duplex draws the challenge slots' limbs in order. -/
def ClaimBatchAccepts : Prop :=
  ∃ seg : Seg,
    (@ClaimBatchCRecv.modelRun F (lawful F) (claimEnv d seg L np ptSlot w K defer init) K defer
        (init.toList.map (@Tree.eval F (lawful F) (slotInterp d seg (claimInp L np ptSlot w K defer init))))).ok = true ∧
      (run (schedule L A' seg (ClaimBatchCRecv.recordedEvents w K defer init)) d0).1 =
        (List.range (draws (ClaimBatchCRecv.recordedEvents w K defer init))).flatMap
          fun e => limbs seg (L.drawSlot e)

/-- **The claim-batch receiver's leaf**: `base_verified` at `claimBatchRows`, its start predicate
`ClaimBatchAccepts` discharged by `LeafSound.claimBatch_leaf`. Who discharges `hd`, `hone`: the
row semantics of the leaf key's field (`Decode.Lawful`, the unit's limbs). -/
theorem claimBatch_base (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1)
    (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A ι) (k : KeyList ι) (b : BaseKey)
    (hs : 0 < b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0) :
    ∀ tape a f n y,
      (registered e (k.digest .base) (fun _ => ClaimBatchAccepts d L A' np ptSlot w K defer init d0)
        (verifiedShell perm b (claimBatchRows d ps j L A' np ptSlot w K defer init maxT n0 d0))).shell tape
          (k.digest .base) a f n y →
      ∃ s, (registered e (k.digest .base) (fun _ => ClaimBatchAccepts d L A' np ptSlot w K defer init d0)
          (verifiedShell perm b (claimBatchRows d ps j L A' np ptSlot w K defer init maxT n0 d0))).start a s ∧
        f.state = s ∧ f.digest = leafDigest perm s ∧ value n = 0 ∧ y = neutral :=
  base_verified perm e k b _ _ (fun seg _ _ _ ⟨hz, h, hc, ht⟩ =>
    ⟨seg j, claimBatch_leaf ps hd hone L A' np ptSlot w K defer init maxT n0 d0 hz h hc ht⟩) hs hwidth

end claimBatch

#assert_std_axioms base_verified claimBatch_base

end PanZk.Zkvm.CycleVerified
