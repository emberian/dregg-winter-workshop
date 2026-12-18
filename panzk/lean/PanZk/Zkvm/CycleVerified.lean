import PanZk.Zkvm.CycleStep
import Dsig.Verifier.LeafSound
import Dsig.Sheetpan.CarrySound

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
  that a table's rows give when the leaf's carried claim holds (`hV`: the pieces and `Rows` hold
  and the carry holds of the blended maps, then `St` holds of the stated start). A leaf's rows
  that take a deferred value (a flat key's weight at the flat proof's point) publish the claim
  that the value is that map's as the leaf's carry; the extraction hands every leaf a true carry
  (`CycleSound.lineage`), so the deferred value is the map's exactly where it matters. Such a
  key registers `Leaf.template` at line width 0, and its rows write the carry words.
* `claimBatch_base`: the instance for the recorded claim-batch receiver laid in segment `j`
  (`Dsig.Verifier.LeafSound.claimBatch_leaf`): its rows, check rows and zero row, and its
  transcript port. Its start predicate is that the compiled `ClaimBatchC.receive` run at the
  model the slots hold accepts and the duplex draws the challenge slots' limbs in order. Nothing
  in the claim batch's rows reads the start: binding the receivers' inputs to the public words
  the start stands for is the recording's `statement` part (`Solana.SlotLeaf.SlotRecording`).

* `carriedOf`, `carry_claim`: the leaf's carry is written by `Dsig.Sheetpan.Carry.template`,
  each of its 224 slots a slot of the receivers' segment or the constant zero or one; on a table
  where the piece holds, the carry `Cycle::read` reads is `carriedOf` of the receivers' segment
  (`Dsig.Sheetpan.CarrySound.carry_holds`). The point coordinates the leaf's flat point uses are
  its challenge slots, the value is the deferred weight's input slot, and the selector bits and
  the mix are constants of the piece's parameters.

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
`registered e (k.digest .base) St (verifiedShell perm b Rows)` states a start `s`, with state `s`,
digest `leafDigest perm s` and size zero, and when its carried claim holds of the blended maps the
registration admits `s`. The conclusion is the type of `Residual.base` for that experiment. The
carry is the claim the key's rows `Rows` write into the statement's carry words: a leaf key whose
rows take a value they do not check (a flat key's weight at the flat proof's point) registers
`Leaf.template` at line width 0 and publishes that value's claim as its carry, so `hV` may use
the claim. Who discharges the hypotheses: `hV` is the theorem of the key's rows (for a recorded
receiver, its `*_leaf` theorem composed with what binds its inputs to the start and its deferred
value to the carry); `hs` as in `base_field`. -/
theorem base_verified (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A ι)
    (k : KeyList ι) {deg : Nat} (p : Play ι deg) (b : BaseKey) (Rows : (Nat → Seg) → (Nat → UInt64) → Prop)
    (St : List Word → Prop)
    (hV : ∀ seg segL x, b.Holds perm seg segL x → Rows seg x →
      (carryOf x (carryAt b.leaf)).Holds k.blended →
      St (statementFrame x b.pos b.p.stateOut.length b.p.pub.length b.pad).state)
    (hs : 0 < b.p.stateOut.length) :
    ∀ tape a f n y, (registered e (k.digest .base) St (verifiedShell perm b Rows)).shell tape
        (k.digest .base) a f n y →
      ∃ s, f.state = s ∧ f.digest = leafDigest perm s ∧ value n = 0 ∧
        (y.Holds k.blended → ¬Leak (budget deg) p k.blended tape →
          (registered e (k.digest .base) St (verifiedShell perm b Rows)).start a s) := by
  intro tape a f n y hsh
  obtain ⟨-, seg, segL, x, hold, rows, rfl, rfl, rfl⟩ | ⟨hne, -⟩ := hsh
  · obtain ⟨-, hdig, hval⟩ := base_frame perm b seg segL x hs hold
    exact ⟨_, rfl, hdig, hval, fun hy _ => hV seg segL x hold rows hy⟩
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
`ClaimBatchAccepts` discharged by `LeafSound.claimBatch_leaf` without the carry: the claim batch
takes no value it does not check. Who discharges `hd`, `hone`: the row semantics of the leaf
key's field (`Decode.Lawful`, the unit's limbs). -/
theorem claimBatch_base (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1)
    (perm : List UInt64 → List UInt64) {A : Type} (e : Experiment A ι) (k : KeyList ι) {deg : Nat} (p : Play ι deg)
    (b : BaseKey) (hs : 0 < b.p.stateOut.length) :
    ∀ tape a f n y,
      (registered e (k.digest .base) (fun _ => ClaimBatchAccepts d L A' np ptSlot w K defer init d0)
        (verifiedShell perm b (claimBatchRows d ps j L A' np ptSlot w K defer init maxT n0 d0))).shell tape
          (k.digest .base) a f n y →
      ∃ s, f.state = s ∧ f.digest = leafDigest perm s ∧ value n = 0 ∧
        (y.Holds k.blended → ¬Leak (budget deg) p k.blended tape →
          (registered e (k.digest .base) (fun _ => ClaimBatchAccepts d L A' np ptSlot w K defer init d0)
            (verifiedShell perm b (claimBatchRows d ps j L A' np ptSlot w K defer init maxT n0 d0))).start a s) :=
  base_verified perm e k p b _ _ (fun seg _ _ _ ⟨hz, h, hc, ht⟩ _ =>
    ⟨seg j, claimBatch_leaf ps hd hone L A' np ptSlot w K defer init maxT n0 d0 hz h hc ht⟩) hs

end claimBatch

/-! ## The carry piece -/

section carry

open Dsig.Sheetpan.CarrySound (srcWord carry_holds)

/-- The extension element a carry source word `s` stands for: slot `s - 2` of the receivers'
segment `w` (its five words from `8 (s - 2)`) when `s ≥ 2`, the constant one when `s = 1`, zero
otherwise (`CarrySound.srcWord`). -/
def srcVal (w : Seg) (s : Nat) : E := if 2 ≤ s then ext5 w (8 * (s - 2)) else if s = 1 then 1 else 0

/-- The source word of carry slot `i` among the carry piece's parameters `ps`. -/
def srcOf (ps : List Nat) (i : Nat) : Nat := ps.getD (ps.getD 2 0 + i) 0

/-- The claim the carry piece at parameters `ps` writes when the receivers' segment is `w`: the
222 coordinates, the mix (slot 222) and the value (slot 223). -/
def carriedOf (w : Seg) (ps : List Nat) : Carry ι :=
  ⟨fun i => srcVal w (srcOf ps i.val), srcVal w (srcOf ps 222), srcVal w (srcOf ps 223)⟩

/-- **The carry a verified leaf's carry piece writes.** On every table whose word rows and
statement words satisfy `Carry.template` at `ps` over the piece-local segments `segC` (`0` the
receivers' segment), with the piece's `carryAt` the statement position `pos`, the carry read from
`pos` is `carriedOf (segC 0) ps`. Who discharges `hW`, `hX`: the leaf key installs the piece
(`StructuredWordCo` and the statement binding check them); `hat`, the piece's parameters. -/
theorem carry_claim (ps : List Nat) (segC : Nat → Seg) (x : Nat → UInt64) (pos : Nat)
    (hat : ps.getD 1 0 = pos)
    (hW : (Dsig.Sheetpan.Carry.template.piece ps).WordsHold ops segC)
    (hX : (Dsig.Sheetpan.Carry.template.piece ps).Published segC x) :
    carryOf x pos = carriedOf (segC 0) ps := by
  have h := carry_holds ops ps segC x ops_zero hW hX
  have slot : ∀ i < 224, ext5 x (pos + 5 * i) = srcVal (segC 0) (srcOf ps i) := by
    intro i hi
    have hw : ∀ j < 5, x (pos + 5 * i + j) = srcWord segC (srcOf ps i) j := fun j hj => by
      rw [← hat]; exact h i hi j hj
    unfold srcVal
    by_cases h2 : 2 ≤ srcOf ps i
    · rw [ite_eq_left h2]
      exact CycleStep.ext5_congr fun j hj => by rw [hw j hj]; simp only [srcWord, ite_eq_left h2]
    · rw [ite_eq_right h2]
      by_cases h1 : srcOf ps i = 1
      · rw [ite_eq_left h1]
        have w0 := hw 0 (by decide); have w1 := hw 1 (by decide); have w2 := hw 2 (by decide)
        have w3 := hw 3 (by decide); have w4 := hw 4 (by decide)
        simp only [srcWord, h1, Nat.add_zero, true_and] at w0 w1 w2 w3 w4
        simp only [ext5, w0, w1, w2, w3, w4]
        exact CycleStep.ofWords_one
      · rw [ite_eq_right h1]
        exact ext5_zero x _ fun j hj => by rw [hw j hj]; simp [srcWord, h2, h1]
  simp only [carryOf, carriedOf]
  congr 1
  · funext i; exact slot i.val (by omega)
  · exact slot 222 (by decide)
  · exact slot 223 (by decide)

end carry

#assert_std_axioms base_verified claimBatch_base carry_claim

end PanZk.Zkvm.CycleVerified
