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

theorem wiring_leaf_of_port [Permutation] (L : LeafLay) (A : AbsLay) (w : UInt64 → UInt64) (bw nB : UInt64)
    (maxT n0 : Nat) (d0 : Dsig.Emit.Duplex.Duplex)
    (hz : AllHold (d := d) (w := seg) (ps := ps) [zeroRow L.zSlot])
    (h : AllHold (d := d) (w := seg) (ps := ps)
      (WiringCRecvRows.receiveRows w bw nB (wiringInp L w bw nB) maxT n0).rows.toList)
    (hc : AllHold (d := d) (w := seg) (ps := ps)
      (WiringCRecvRows.receiveChecks w bw nB (wiringInp L w bw nB) maxT n0).toList)
    (d1 : Dsig.Emit.Duplex.Duplex)
    (ht : replayPort L A seg (WiringCRecvRecord.recordedEvents w bw nB) d0 = some d1) :
    (@WiringCRecvRecord.modelRun F (lawful F) (wiringEnv d seg L w bw nB) bw nB).ok = true ∧
      (run (schedule L A seg (WiringCRecvRecord.recordedEvents w bw nB)) d0).1 =
        (List.range (draws (WiringCRecvRecord.recordedEvents w bw nB))).flatMap fun e => limbs seg (L.drawSlot e) :=
  wiring_leaf ps hd hone L A w bw nB maxT n0 d0 hz h hc (transcript_of_port ht).1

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

/-! ## The word-rows-only key -/

section key

variable {F : Type} [Field F] {d : Decode F} {seg : Seg} (ps : List Nat) (hd : d.Lawful)
  (hone : d.ext 1 0 0 0 0 = 1)
include hd hone

omit hd hone in
/-- The claim batch's starting values on the leaf's table: value `k` is the claim slot
    `cst 2 k 0`. -/
theorem claimInit_val (L : LeafLay) (np : Nat) (ptSlot : Nat → Nat) (w : UInt64 → UInt64) (K : UInt64)
    (k : Nat) (hk : k < K.toNat) :
    (((ClaimBatchCRows.claimInit K.toNat).toList.map (@Tree.eval F (lawful F)
      (slotInterp d seg (claimInp L np ptSlot w K false (ClaimBatchCRows.claimInit K.toNat)))))).getD k 0 =
      X d seg (L.cstSlot 2 (UInt64.ofNat k) 0) := by
  simp [ClaimBatchCRows.claimInit, List.getD_eq_getElem?_getD, hk, Tree.eval, Leaf.eval, slotInterp, claimInp,
    LeafLay.inpOf]

/-- **The word-rows-only key's leaf.** The wiring (words `wW`, blocks from word `bw`, `nB` of
    them), the word rows (words `wR`) and the claim batch (words `wC`, `K` claims, its values the
    claim slots `cst 2 k 0`, its point the slots `ptSlot`) run in sequence on one transcript from
    the duplex state `d0`. On a table on which their rows, check rows and zero rows hold, the word
    rows' inverse slot holds its constant, each transcript part holds from the state the previous
    part leaves, and the claim slots hold the wiring's block values and then the word rows' value
    (`hlinkW`, `hlinkR`: the forms of their output registers): all three compiled receivers accept
    at the slots' models; the claim batch's claims' values are the wiring's and the word rows'
    outputs at their models; the claim batch's two output registers hold its weight and `e`, the
    reduced claim left to the opening; and each part's duplex draws its challenge slots' limbs in
    order. -/
theorem wordKey_leaf [Permutation] (LW LR LC : LeafLay) (AW AR AC : AbsLay)
    (wW : UInt64 → UInt64) (bw nB : UInt64) (wR wC : UInt64 → UInt64) (K : UInt64) (np : Nat)
    (ptSlot : Nat → Nat) (maxT n0W n0R n0C : Nat) (d0 : Dsig.Emit.Duplex.Duplex)
    (hzW : AllHold (d := d) (w := seg) (ps := ps) [zeroRow LW.zSlot])
    (hzR : AllHold (d := d) (w := seg) (ps := ps) [zeroRow LR.zSlot])
    (hzC : AllHold (d := d) (w := seg) (ps := ps) [zeroRow LC.zSlot])
    (hinv : InvSlot d seg LR)
    (hW : AllHold (d := d) (w := seg) (ps := ps)
      (WiringCRecvRows.receiveRows wW bw nB (wiringInp LW wW bw nB) maxT n0W).rows.toList)
    (hcW : AllHold (d := d) (w := seg) (ps := ps)
      (WiringCRecvRows.receiveChecks wW bw nB (wiringInp LW wW bw nB) maxT n0W).toList)
    (hR : AllHold (d := d) (w := seg) (ps := ps) (WordRowsCRecvRows.receiveRows wR (wordRowsInp LR wR) maxT n0R).rows.toList)
    (hcR : AllHold (d := d) (w := seg) (ps := ps) (WordRowsCRecvRows.receiveChecks wR (wordRowsInp LR wR) maxT n0R).toList)
    (hC : AllHold (d := d) (w := seg) (ps := ps)
      (ClaimBatchCRows.receiveRows wC K false (ClaimBatchCRows.claimInit K.toNat)
        (claimInp LC np ptSlot wC K false (ClaimBatchCRows.claimInit K.toNat)) maxT n0C).rows.toList)
    (hcC : AllHold (d := d) (w := seg) (ps := ps)
      (ClaimBatchCRows.receiveChecks wC K false (ClaimBatchCRows.claimInit K.toNat)
        (claimInp LC np ptSlot wC K false (ClaimBatchCRows.claimInit K.toNat)) maxT n0C).toList)
    (htW : TranscriptHolds LW AW seg (WiringCRecvRecord.recordedEvents wW bw nB) d0)
    (htR : TranscriptHolds LR AR seg (WordRowsCRecvRecord.recordedEvents wR)
      (run (schedule LW AW seg (WiringCRecvRecord.recordedEvents wW bw nB)) d0).2)
    (htC : TranscriptHolds LC AC seg
      (ClaimBatchCRecv.recordedEvents wC K false (ClaimBatchCRows.claimInit K.toNat))
      (run (schedule LR AR seg (WordRowsCRecvRecord.recordedEvents wR))
        (run (schedule LW AW seg (WiringCRecvRecord.recordedEvents wW bw nB)) d0).2).2)
    (hK : (WiringCRecvRecord.recordedRoots wW bw nB).2.length < K.toNat)
    (hR0 : 0 < (WordRowsCRecvRecord.recordedRoots wR).2.length)
    (hlinkW : ∀ k < (WiringCRecvRecord.recordedRoots wW bw nB).2.length,
      X d seg (LC.cstSlot 2 (UInt64.ofNat k) 0) =
        fval d seg ((WiringCRecvRows.receiveRows wW bw nB (wiringInp LW wW bw nB) maxT n0W).forms.getD
          ((WiringCRecvRecord.recordReceive wW bw nB).2.getD
            ((WiringCRecvRecord.recordedRoots wW bw nB).1.length + k) 0) Form.zero))
    (hlinkR : X d seg (LC.cstSlot 2 (UInt64.ofNat (WiringCRecvRecord.recordedRoots wW bw nB).2.length) 0) =
        fval d seg ((WordRowsCRecvRows.receiveRows wR (wordRowsInp LR wR) maxT n0R).forms.getD
          ((WordRowsCRecvRecord.recordReceive wR).2.getD ((WordRowsCRecvRecord.recordedRoots wR).1.length) 0)
          Form.zero)) :
    let vsC := (ClaimBatchCRows.claimInit K.toNat).toList.map (@Tree.eval F (lawful F)
      (slotInterp d seg (claimInp LC np ptSlot wC K false (ClaimBatchCRows.claimInit K.toNat))))
    let rW := @WiringCRecvRecord.modelRun F (lawful F) (wiringEnv d seg LW wW bw nB) bw nB
    let rR := @WordRowsCRecvRecord.modelRun F (WordRowsCRecvRows.lawfulField F) (wordRowsEnv d seg LR wR)
    let rC := @ClaimBatchCRecv.modelRun F (lawful F)
      (claimEnv d seg LC np ptSlot wC K false (ClaimBatchCRows.claimInit K.toNat)) K false vsC
    -- the three compiled receivers accept at the slots' models
    rW.ok = true ∧ rR.ok = true ∧ rC.ok = true ∧
    -- the claim batch closes the wiring's block values and the word rows' value
    (∀ k < (WiringCRecvRecord.recordedRoots wW bw nB).2.length,
      vsC.getD k 0 = (rW.s.drop (rW.s.length - nB.toNat)).getD k 0) ∧
    vsC.getD (WiringCRecvRecord.recordedRoots wW bw nB).2.length 0 = (rR.s.drop (rR.s.length - 1)).getD 0 0 ∧
    -- what is left to the opening: the weight and `e` in the claim batch's output registers
    (∀ k < (ClaimBatchCRecv.recordedRoots wC K false (ClaimBatchCRows.claimInit K.toNat)).2.length,
      fval d seg ((ClaimBatchCRows.receiveRows wC K false (ClaimBatchCRows.claimInit K.toNat)
          (claimInp LC np ptSlot wC K false (ClaimBatchCRows.claimInit K.toNat)) maxT n0C).forms.getD
          ((ClaimBatchCRecv.recordReceive wC K false (ClaimBatchCRows.claimInit K.toNat)).2.getD
            ((ClaimBatchCRecv.recordedRoots wC K false (ClaimBatchCRows.claimInit K.toNat)).1.length + k) 0)
          Form.zero) = (rC.s.drop (rC.s.length - 2)).getD k 0) ∧
    -- each part's duplex draws its challenge slots' limbs, challenge by challenge
    (run (schedule LW AW seg (WiringCRecvRecord.recordedEvents wW bw nB)) d0).1 =
      (List.range (draws (WiringCRecvRecord.recordedEvents wW bw nB))).flatMap (fun e => limbs seg (LW.drawSlot e)) ∧
    (run (schedule LR AR seg (WordRowsCRecvRecord.recordedEvents wR))
        (run (schedule LW AW seg (WiringCRecvRecord.recordedEvents wW bw nB)) d0).2).1 =
      (List.range (draws (WordRowsCRecvRecord.recordedEvents wR))).flatMap (fun e => limbs seg (LR.drawSlot e)) ∧
    (run (schedule LC AC seg (ClaimBatchCRecv.recordedEvents wC K false (ClaimBatchCRows.claimInit K.toNat)))
        (run (schedule LR AR seg (WordRowsCRecvRecord.recordedEvents wR))
          (run (schedule LW AW seg (WiringCRecvRecord.recordedEvents wW bw nB)) d0).2).2).1 =
      (List.range (draws (ClaimBatchCRecv.recordedEvents wC K false (ClaimBatchCRows.claimInit K.toNat)))).flatMap
        (fun e => limbs seg (LC.drawSlot e)) := by
  intro vsC rW rR rC
  obtain ⟨aW, tW⟩ := wiring_leaf ps hd hone LW AW wW bw nB maxT n0W d0 hzW hW hcW htW
  obtain ⟨aR, tR⟩ := wordRows_leaf ps hd hone LR AR wR maxT n0R _ hzR hinv hR hcR htR
  obtain ⟨aC, tC⟩ := claimBatch_leaf ps hd hone LC AC np ptSlot wC K false _ maxT n0C _ hzC hC hcC htC
  refine ⟨aW, aR, aC, fun k hk => ?_, ?_, fun k hk => claimBatch_out ps hd hone LC np ptSlot wC K false _ maxT n0C hzC hC k hk,
    tW, tR, tC⟩
  · rw [claimInit_val (d := d) (seg := seg) LC np ptSlot wC K k (by omega), hlinkW k hk]
    exact wiring_out ps hd hone LW wW bw nB maxT n0W hzW hW k hk
  · rw [claimInit_val (d := d) (seg := seg) LC np ptSlot wC K _ hK, hlinkR]
    have := wordRows_out ps hd hone LR wR maxT n0R hzR hinv hR 0 hR0
    simpa using this

end key

#assert_std_axioms claimInit_val wordKey_leaf

/-! ## On the examples, no leaf reads the zero slot

The layout sends a leaf to the zero slot only when the model would read zero there: a coordinate
or challenge past the drawn ones, a value no event logs. On the examples every leaf of the
recorded program is a drawn challenge, a logged value or a constant (`#guard` below): the wiring on
`exampleKey` with one block of 12 and two of 11 variables, the word rows on `tiny` at 0 and 1
lane variables, the claim batch on `checkShape` with one and two claims. That this holds for every
statement is `events_cover` / `draws_cover` (stated in the report, not proved). -/

/-- A program reads slot `z` through one of its leaves. -/
def readsSlot (inp : Leaf → Nat) (z : Nat) (p : Array Step) : Bool :=
  p.any fun s => match s with | .leaf l => isInput l && inp l == z | _ => false

/-- A layout with every slot distinct and the zero slot at `7`. -/
def exLay : LeafLay :=
  ⟨fun tag d i => 100000 + 10000 * tag + 100 * d + i, fun d => 50000 + d,
    fun k a b => 60000 + 1000 * k.toNat + 10 * a.toNat + b.toNat, 7⟩

#guard !readsSlot (wiringInp exLay (WiringCRecvRows.blockW [0, 12]) 24 1) 7
  (WiringCRecvRecord.recordReceive (WiringCRecvRows.blockW [0, 12]) 24 1).1
#guard !readsSlot (wiringInp exLay (WiringCRecvRows.blockW [0, 11, 2048, 11]) 24 2) 7
  (WiringCRecvRecord.recordReceive (WiringCRecvRows.blockW [0, 11, 2048, 11]) 24 2).1
#guard [0, 1].all fun L => !readsSlot (wordRowsInp exLay (WordRowsCRecvRows.tinyLW L)) 7
  (WordRowsCRecvRecord.recordReceive (WordRowsCRecvRows.tinyLW L)).1
#guard [1, 2].all fun K => !readsSlot
  (claimInp exLay (9 * K) (fun j => 40000 + j) ClaimBatchCRows.checkW (UInt64.ofNat K) false
    (ClaimBatchCRows.claimInit K)) 7
  (ClaimBatchCRecv.recordReceive ClaimBatchCRows.checkW (UInt64.ofNat K) false (ClaimBatchCRows.claimInit K)).1

end Dsig.Verifier.LeafSound
