import Dsig.Verifier.LeafInv
import Dsig.Verifier.WiringCRecvRows
import Dsig.Verifier.WordRowsCRecvRows
import Dsig.Verifier.ClaimBatchCRows

/-! # A verified leaf's soundness, per receiver and for the word-rows-only key

A verified leaf lays out a recorded receiver's rows with the layout of the recording's own
events (`LeafLay.inpOf`). Then for each receiver (`wiring_leaf`, `wordRows_leaf`,
`claimBatch_leaf`): on every table on which its rows, its check rows and the zero row hold, the
compiled receiver run at the model whose prover messages are the received slots and whose
challenges are the draw slots (`*Env`) accepts, and the output registers' forms are the run's
outputs (`*_out`); with the transcript port (`LeafLay.TranscriptHolds`), the duplex draws exactly
the challenge slots' limbs, challenge by challenge, so the model's challenges are the
Fiat-Shamir challenges over the received values. The acceptance composes the receiver's
`receiveRows_ok` with `LeafLay.chSlot_at` / `recv_at`; the transcript part composes
`LeafInv.*_draws` with `LeafLay.drawn_range`.

`wordKey_leaf` puts the word-rows-only key's three receivers in sequence on one transcript: the
wiring, the word rows, and the claim batch over `K` claims whose values are the claim slots
`cst 2 i 0`. Hypotheses beyond the three leaves': each transcript part starts where the previous
one ends (`TranscriptHolds` from the state `run` leaves), and the links `hlinkW`, `hlinkR`: the
claim batch's value slots hold the wiring's `nB` block values and the word rows' value (forms of
their output registers). It concludes that all three receivers accept and that the claim batch's
claims' values are those outputs. What is left to the opening: the claim batch's last two
outputs, its weight and `e` at its challenges `ρ` (`claimBatch_out`), are the reduced claim the
opening checks against the committed table; and the claim batch's points (`ptSlot`) must be laid
on the wiring's and word rows' claim points (unproved here; the report states it). -/

namespace Dsig.Verifier.LeafSound

open Dsig.Compiler.Trace Dsig.Sheetpan Dsig.Sheetpan.GatesSound Dsig.Sheetpan.TraceRows
open Dsig.Verifier.LeafLay
open Dsig.Emit.Duplex (Permutation run)
open Lean.Grind

set_option autoImplicit false

/-! ## The wiring -/

section wiring

variable {F : Type} [CommRing F] (d : Decode F) (seg : Seg)

/-- The wiring's layout: its point is its challenges. -/
def wiringInp (L : LeafLay) (w : UInt64 → UInt64) (bw nB : UInt64) : Leaf → Nat :=
  L.inpOf (WiringCRecvRecord.recordedEvents w bw nB) fun i => L.chSlot (WiringCRecvRecord.recordedEvents w bw nB) i.toNat

/-- The wiring's model environment the slots hold. -/
def wiringEnv (L : LeafLay) (w : UInt64 → UInt64) (bw nB : UInt64) : @WiringCDyn.Env F (lawful F) :=
  letI := lawful F
  { w, isZ := fun _ => false, isZ_ok := fun _ h => nomatch h
    P := POf d seg L (WiringCRecvRecord.recordedEvents w bw nB)
    ch := chOf d seg L (WiringCRecvRecord.recordedEvents w bw nB) }

theorem wiring_atEnv (L : LeafLay) (w : UInt64 → UInt64) (bw nB : UInt64) (hz : X d seg L.zSlot = 0) :
    @WiringCRecvRecord.AtEnv F (lawful F) (slotInterp d seg (wiringInp L w bw nB)) (wiringEnv d seg L w bw nB) :=
  letI := lawful F
  { coord := fun i => chSlot_at (ev := WiringCRecvRecord.recordedEvents w bw nB) hz i.toNat
    recv := fun tag e i => recv_at (ev := WiringCRecvRecord.recordedEvents w bw nB) hz _ tag e i
    draw := fun e => chSlot_at (ev := WiringCRecvRecord.recordedEvents w bw nB) hz e
    isZ := fun _ => rfl }

variable {d seg} (ps : List Nat) (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1)
include hd hone

/-- **The wiring's leaf.** On a table on which the zero row and the recorded wiring receiver's
    rows and check rows hold, laid out by the recording's events, the compiled `WiringC.receive`
    run at the slots' model accepts; with the port relation from `d0`, the duplex draws the
    challenge slots' limbs in order. -/
theorem wiring_leaf [Permutation] (L : LeafLay) (A : AbsLay) (w : UInt64 → UInt64) (bw nB : UInt64)
    (maxT n0 : Nat) (d0 : Dsig.Emit.Duplex.Duplex)
    (hz : AllHold (d := d) (w := seg) (ps := ps) [zeroRow L.zSlot])
    (h : AllHold (d := d) (w := seg) (ps := ps)
      (WiringCRecvRows.receiveRows w bw nB (wiringInp L w bw nB) maxT n0).rows.toList)
    (hc : AllHold (d := d) (w := seg) (ps := ps)
      (WiringCRecvRows.receiveChecks w bw nB (wiringInp L w bw nB) maxT n0).toList)
    (ht : TranscriptHolds L A seg (WiringCRecvRecord.recordedEvents w bw nB) d0) :
    (@WiringCRecvRecord.modelRun F (lawful F) (wiringEnv d seg L w bw nB) bw nB).ok = true ∧
      (run (schedule L A seg (WiringCRecvRecord.recordedEvents w bw nB)) d0).1 =
        (List.range (draws (WiringCRecvRecord.recordedEvents w bw nB))).flatMap fun e => limbs seg (L.drawSlot e) :=
  ⟨WiringCRecvRows.receiveRows_ok ps hd hone _ maxT n0 (wiringEnv d seg L w bw nB)
      (wiring_atEnv d seg L w bw nB (zeroRow_spec ps hd hone _ hz)) bw nB h hc,
    drawn_range L A seg _ d0 (LeafInv.wiring_draws w bw nB) ht⟩

/-- **The wiring leaf's outputs**: output register `k` holds the model run's `k`-th block value. -/
theorem wiring_out (L : LeafLay) (w : UInt64 → UInt64) (bw nB : UInt64) (maxT n0 : Nat)
    (hz : AllHold (d := d) (w := seg) (ps := ps) [zeroRow L.zSlot])
    (h : AllHold (d := d) (w := seg) (ps := ps)
      (WiringCRecvRows.receiveRows w bw nB (wiringInp L w bw nB) maxT n0).rows.toList)
    (k : Nat) (hk : k < (WiringCRecvRecord.recordedRoots w bw nB).2.length) :
    fval d seg ((WiringCRecvRows.receiveRows w bw nB (wiringInp L w bw nB) maxT n0).forms.getD
        ((WiringCRecvRecord.recordReceive w bw nB).2.getD ((WiringCRecvRecord.recordedRoots w bw nB).1.length + k) 0)
        Form.zero) =
      (let r := @WiringCRecvRecord.modelRun F (lawful F) (wiringEnv d seg L w bw nB) bw nB
       r.s.drop (r.s.length - nB.toNat)).getD k 0 := by
  rw [WiringCRecvRows.receiveRows, rows_slots ps hd hone _ maxT n0 _ h]
  exact @WiringCRecvRecord.recordReceive_out F (lawful F) _ (wiringEnv d seg L w bw nB)
    (wiring_atEnv d seg L w bw nB (zeroRow_spec ps hd hone _ hz)) bw nB k hk

end wiring

/-! ## The word rows -/

section wordRows

variable {F : Type} [Field F] (d : Decode F) (seg : Seg)

/-- The word rows' layout: its point is its challenges. -/
def wordRowsInp (L : LeafLay) (w : UInt64 → UInt64) : Leaf → Nat :=
  L.inpOf (WordRowsCRecvRecord.recordedEvents w) fun i => L.chSlot (WordRowsCRecvRecord.recordedEvents w) i.toNat

/-- The word rows' model environment the slots hold: the nodes are the constant slots `cst 3 i 0`. -/
def wordRowsEnv (L : LeafLay) (w : UInt64 → UInt64) : @WordRowsCDyn.Env F (WordRowsCRecvRows.lawfulField F) :=
  letI := WordRowsCRecvRows.lawfulField F
  { w, isZ := fun _ => false, isZ_ok := fun _ h => nomatch h
    nd := fun i => X d seg (L.cstSlot 3 i 0)
    P := POf d seg L (WordRowsCRecvRecord.recordedEvents w)
    ch := chOf d seg L (WordRowsCRecvRecord.recordedEvents w) }

/-- The inverse the receiver uses is the constant slot `cst 4 0 0` (the key fixes it). -/
def InvSlot (L : LeafLay) : Prop :=
  X d seg (L.cstSlot 4 0 0) =
    (X d seg (L.cstSlot 3 2 0) * X d seg (L.cstSlot 3 2 0) + X d seg (L.cstSlot 3 2 0))⁻¹

theorem wordRows_atEnv (L : LeafLay) (w : UInt64 → UInt64) (hz : X d seg L.zSlot = 0) (hinv : InvSlot d seg L) :
    @WordRowsCRecvRecord.AtEnv F (WordRowsCRecvRows.lawfulField F) (slotInterp d seg (wordRowsInp L w))
      (wordRowsEnv d seg L w) :=
  letI := WordRowsCRecvRows.lawfulField F
  { coord := fun i => chSlot_at (ev := WordRowsCRecvRecord.recordedEvents w) hz i.toNat
    recv := fun tag e i => recv_at (ev := WordRowsCRecvRecord.recordedEvents w) hz _ tag e i
    draw := fun e => chSlot_at (ev := WordRowsCRecvRecord.recordedEvents w) hz e
    isZ := fun _ => rfl
    node := fun _ => rfl
    inv := hinv }

variable {d seg} (ps : List Nat) (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1)
include hd hone

/-- **The word rows' leaf**, as `wiring_leaf`; `hinv`: the key's constant slot holds the inverse
    the receiver uses. -/
theorem wordRows_leaf [Permutation] (L : LeafLay) (A : AbsLay) (w : UInt64 → UInt64) (maxT n0 : Nat)
    (d0 : Dsig.Emit.Duplex.Duplex)
    (hz : AllHold (d := d) (w := seg) (ps := ps) [zeroRow L.zSlot]) (hinv : InvSlot d seg L)
    (h : AllHold (d := d) (w := seg) (ps := ps) (WordRowsCRecvRows.receiveRows w (wordRowsInp L w) maxT n0).rows.toList)
    (hc : AllHold (d := d) (w := seg) (ps := ps) (WordRowsCRecvRows.receiveChecks w (wordRowsInp L w) maxT n0).toList)
    (ht : TranscriptHolds L A seg (WordRowsCRecvRecord.recordedEvents w) d0) :
    (@WordRowsCRecvRecord.modelRun F (WordRowsCRecvRows.lawfulField F) (wordRowsEnv d seg L w)).ok = true ∧
      (run (schedule L A seg (WordRowsCRecvRecord.recordedEvents w)) d0).1 =
        (List.range (draws (WordRowsCRecvRecord.recordedEvents w))).flatMap fun e => limbs seg (L.drawSlot e) :=
  ⟨WordRowsCRecvRows.receiveRows_ok ps hd hone _ maxT n0 (wordRowsEnv d seg L w)
      (wordRows_atEnv d seg L w (zeroRow_spec ps hd hone _ hz) hinv) h hc,
    drawn_range L A seg _ d0 (LeafInv.wordRows_draws w) ht⟩

/-- **The word rows leaf's output**: the output register holds the model run's value `v`. -/
theorem wordRows_out (L : LeafLay) (w : UInt64 → UInt64) (maxT n0 : Nat)
    (hz : AllHold (d := d) (w := seg) (ps := ps) [zeroRow L.zSlot]) (hinv : InvSlot d seg L)
    (h : AllHold (d := d) (w := seg) (ps := ps) (WordRowsCRecvRows.receiveRows w (wordRowsInp L w) maxT n0).rows.toList)
    (k : Nat) (hk : k < (WordRowsCRecvRecord.recordedRoots w).2.length) :
    fval d seg ((WordRowsCRecvRows.receiveRows w (wordRowsInp L w) maxT n0).forms.getD
        ((WordRowsCRecvRecord.recordReceive w).2.getD ((WordRowsCRecvRecord.recordedRoots w).1.length + k) 0)
        Form.zero) =
      (let r := @WordRowsCRecvRecord.modelRun F (WordRowsCRecvRows.lawfulField F) (wordRowsEnv d seg L w)
       r.s.drop (r.s.length - 1)).getD k 0 := by
  rw [WordRowsCRecvRows.receiveRows, rows_slots ps hd hone _ maxT n0 _ h]
  exact @WordRowsCRecvRecord.recordReceive_out F (WordRowsCRecvRows.lawfulField F) _ (wordRowsEnv d seg L w)
    (wordRows_atEnv d seg L w (zeroRow_spec ps hd hone _ hz) hinv) k hk

end wordRows

/-! ## The claim batch -/

section claimBatch

variable {F : Type} [CommRing F] (d : Decode F) (seg : Seg)

/-- The claim batch's layout: its point is the claims' `np` coordinates (slots `ptSlot`), then its
    challenges. -/
def claimInp (L : LeafLay) (np : Nat) (ptSlot : Nat → Nat) (w : UInt64 → UInt64) (K : UInt64) (defer : Bool)
    (init : Array Tree) : Leaf → Nat :=
  L.inpOf (ClaimBatchCRecv.recordedEvents w K defer init) fun i =>
    if i.toNat < np then ptSlot i.toNat else L.chSlot (ClaimBatchCRecv.recordedEvents w K defer init) (i.toNat - np)

/-- The claim batch's model environment the slots hold. -/
def claimEnv (L : LeafLay) (np : Nat) (ptSlot : Nat → Nat) (w : UInt64 → UInt64) (K : UInt64) (defer : Bool)
    (init : Array Tree) : @ClaimBatchCDyn.Env F (lawful F) :=
  letI := lawful F
  { w, isZ := fun _ => false, isZ_ok := fun _ h => nomatch h
    pts := (List.range np).map fun j => X d seg (ptSlot j)
    P := POf d seg L (ClaimBatchCRecv.recordedEvents w K defer init)
    ch := chOf d seg L (ClaimBatchCRecv.recordedEvents w K defer init) }

theorem claim_atEnv (L : LeafLay) (np : Nat) (ptSlot : Nat → Nat) (w : UInt64 → UInt64) (K : UInt64) (defer : Bool)
    (init : Array Tree) (hz : X d seg L.zSlot = 0) :
    @ClaimBatchCRecv.AtEnv F (lawful F) (slotInterp d seg (claimInp L np ptSlot w K defer init))
      (claimEnv d seg L np ptSlot w K defer init) := by
  letI := lawful F
  refine { coord := fun i => ?_
           recv := fun tag e i => recv_at (ev := ClaimBatchCRecv.recordedEvents w K defer init) hz _ tag e i
           draw := fun e => chSlot_at (ev := ClaimBatchCRecv.recordedEvents w K defer init) hz e
           isZ := fun _ => rfl }
  show X d seg (if i.toNat < np then ptSlot i.toNat else
      L.chSlot (ClaimBatchCRecv.recordedEvents w K defer init) (i.toNat - np)) =
    ((List.range np).map (fun j => X d seg (ptSlot j)) ++
      chOf d seg L (ClaimBatchCRecv.recordedEvents w K defer init)).getD i.toNat 0
  by_cases hi : i.toNat < np
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi)]
    simp [hi]
  · simp only [hi, ↓reduceIte]
    rw [chSlot_at (ev := ClaimBatchCRecv.recordedEvents w K defer init) hz, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    simp

variable {d seg} (ps : List Nat) (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1)
include hd hone

/-- **The claim batch's leaf**, as `wiring_leaf`, from the starting scratch list `init` (the
    claims' values; their slots are `init`'s leaves'). -/
theorem claimBatch_leaf [Permutation] (L : LeafLay) (A : AbsLay) (np : Nat) (ptSlot : Nat → Nat)
    (w : UInt64 → UInt64) (K : UInt64) (defer : Bool) (init : Array Tree) (maxT n0 : Nat)
    (d0 : Dsig.Emit.Duplex.Duplex)
    (hz : AllHold (d := d) (w := seg) (ps := ps) [zeroRow L.zSlot])
    (h : AllHold (d := d) (w := seg) (ps := ps)
      (ClaimBatchCRows.receiveRows w K defer init (claimInp L np ptSlot w K defer init) maxT n0).rows.toList)
    (hc : AllHold (d := d) (w := seg) (ps := ps)
      (ClaimBatchCRows.receiveChecks w K defer init (claimInp L np ptSlot w K defer init) maxT n0).toList)
    (ht : TranscriptHolds L A seg (ClaimBatchCRecv.recordedEvents w K defer init) d0) :
    (@ClaimBatchCRecv.modelRun F (lawful F) (claimEnv d seg L np ptSlot w K defer init) K defer
        (init.toList.map (@Tree.eval F (lawful F) (slotInterp d seg (claimInp L np ptSlot w K defer init))))).ok = true ∧
      (run (schedule L A seg (ClaimBatchCRecv.recordedEvents w K defer init)) d0).1 =
        (List.range (draws (ClaimBatchCRecv.recordedEvents w K defer init))).flatMap
          fun e => limbs seg (L.drawSlot e) :=
  ⟨ClaimBatchCRows.receiveRows_ok ps hd hone _ maxT n0 (claimEnv d seg L np ptSlot w K defer init)
      (claim_atEnv d seg L np ptSlot w K defer init (zeroRow_spec ps hd hone _ hz)) K defer init h hc,
    drawn_range L A seg _ d0 (LeafInv.claimBatch_draws w K defer init) ht⟩

/-- **The claim batch leaf's outputs**: output register `k` holds the model run's `k`-th last
    entry of two, the weight `Σ_i γ^i t_i` and `e`: the reduced claim the opening checks. -/
theorem claimBatch_out (L : LeafLay) (np : Nat) (ptSlot : Nat → Nat) (w : UInt64 → UInt64) (K : UInt64)
    (defer : Bool) (init : Array Tree) (maxT n0 : Nat)
    (hz : AllHold (d := d) (w := seg) (ps := ps) [zeroRow L.zSlot])
    (h : AllHold (d := d) (w := seg) (ps := ps)
      (ClaimBatchCRows.receiveRows w K defer init (claimInp L np ptSlot w K defer init) maxT n0).rows.toList)
    (k : Nat) (hk : k < (ClaimBatchCRecv.recordedRoots w K defer init).2.length) :
    fval d seg ((ClaimBatchCRows.receiveRows w K defer init (claimInp L np ptSlot w K defer init) maxT n0).forms.getD
        ((ClaimBatchCRecv.recordReceive w K defer init).2.getD
          ((ClaimBatchCRecv.recordedRoots w K defer init).1.length + k) 0) Form.zero) =
      (let r := @ClaimBatchCRecv.modelRun F (lawful F) (claimEnv d seg L np ptSlot w K defer init) K defer
          (init.toList.map (@Tree.eval F (lawful F) (slotInterp d seg (claimInp L np ptSlot w K defer init))))
       r.s.drop (r.s.length - 2)).getD k 0 := by
  rw [ClaimBatchCRows.receiveRows, rows_slots ps hd hone _ maxT n0 _ h]
  exact @ClaimBatchCRecv.recordReceive_out F (lawful F) _ (claimEnv d seg L np ptSlot w K defer init)
    (claim_atEnv d seg L np ptSlot w K defer init (zeroRow_spec ps hd hone _ hz)) K defer init k hk

end claimBatch

#assert_std_axioms wiring_leaf wiring_out wordRows_leaf wordRows_out claimBatch_leaf claimBatch_out

end Dsig.Verifier.LeafSound
