import Dsig.Verifier.WiringCDefer
import Dsig.Verifier.LeafSound

/-! # The deferred wiring receiver as a verified leaf's rows

`WiringCDefer.receiveD wd dj` recorded as `WiringCRecvRecord` records `WiringC.receive`, with block
`dj`'s weight the leaf `cst 5 0 0`: a slot of the leaf's layout (`LeafLay.cstSlot 5 0 0`) that the
rows read and the leaf's carry publishes. The rows then hold no evaluation of block `dj`'s weight.

* `recordedTokD`, `recordedRootsD`, `recordedEventsD`, `recordReceiveD`: the recording.
* `modelRunD_eq`, `recordReceiveD_ok`: the model run with block `dj`'s weight the slot's value
  accepts iff every asserted register replays to zero.
* `receiveRowsD`, `receiveChecksD`, `receiveRowsD_ok`: its rows (`TraceRows.rowsOf`) and check rows,
  and on a table on which both hold, that model run accepts.
* `wiringD_draws`: its draw events are `draw 0 … draw (D - 1)` in order.
* `wiringD_leaf`: `LeafSound.wiring_leaf` for these rows; with `WiringCDefer.receiveD_sound` and the
  carried value's claim (the slot holds the weight at block `dj`'s point, which the cycle's final
  receiver checks by evaluating the weight), the wiring's checks hold for every block. -/

namespace Dsig.Verifier.WiringCDeferRows

open Dsig.Verifier.WiringC hiding zero one bit eqBit
open Dsig.Verifier.WiringCRecord (TreeOf)
open Dsig.Verifier.WiringCRecvRecord (instRecvTree AtEnv evalTok evalHom)
open Dsig.Verifier.WiringCDefer (receiveD receiveD_hom)
open Dsig.Compiler.Trace

set_option autoImplicit false

/-- The slot leaf block `dj`'s weight is read from. -/
def wLeaf : Leaf := .cst 5 0 0

/-- The recorded deferred receiver's final token, from an empty scratch list. -/
def recordedTokD (w : UInt64 → UInt64) (bw nB dj : UInt64) : RTok :=
  receiveD (H := TreeOf w) (Tree.leaf wLeaf) dj (RTok.start #[]) bw nB

/-- Its asserted trees and the `nB` entries it ends with. -/
def recordedRootsD (w : UInt64 → UInt64) (bw nB dj : UInt64) : List Tree × List Tree :=
  let t := recordedTokD w bw nB dj
  (t.asserts.toList, t.s.toList.drop (t.s.size - nB.toNat))

/-- Its transcript events, in order. -/
def recordedEventsD (w : UInt64 → UInt64) (bw nB dj : UInt64) : List TEv :=
  (recordedTokD w bw nB dj).ev.toList

/-- **The program of the deferred receiver**: `linearizeAll` of the asserted trees and the outputs. -/
def recordReceiveD (w : UInt64 → UInt64) (bw nB dj : UInt64) : Array Step × List Nat :=
  linearizeAll ((recordedRootsD w bw nB dj).1 ++ (recordedRootsD w bw nB dj).2)

section model

variable {F : Type} [Dsig.Piop.LawfulCommRing F]

open Dsig.Verifier.WiringCDyn (Env St Model model)

/-- The model's run of the deferred receiver from an empty scratch list, block `dj`'s weight `wd`. -/
noncomputable def modelRunD (env : Env F) (wd : F) (bw nB dj : UInt64) : St F :=
  receiveD (H := Model env) wd dj (⟨[], 0, true⟩ : St F) bw nB

theorem modelRunD_eq {I : Interp F} {env : Env F} (hI : AtEnv I env) (bw nB dj : UInt64) :
    modelRunD env (I.cst 5 0 0) bw nB dj = evalTok I (recordedTokD env.w bw nB dj) := by
  have e := receiveD_hom (evalHom hI) (Tree.leaf wLeaf) dj (RTok.start #[]) bw nB
  have e0 : evalTok I (RTok.start #[]) = (⟨[], 0, true⟩ : St F) := by
    simp [evalTok, RTok.start]
  rw [e0] at e
  exact e.symm

/-- **The recorded deferred receiver accepts exactly when its model run does**, block `dj`'s weight
    the value of the slot leaf `cst 5 0 0`. -/
theorem recordReceiveD_ok {I : Interp F} {env : Env F} (hI : AtEnv I env) (bw nB dj : UInt64) :
    (modelRunD env (I.cst 5 0 0) bw nB dj).ok = true ↔
      ∀ k < (recordedRootsD env.w bw nB dj).1.length,
        (replay I (recordReceiveD env.w bw nB dj).1).getD
          ((recordReceiveD env.w bw nB dj).2.getD k 0) Dsig.Piop.CommRingOps.zero = Dsig.Piop.CommRingOps.zero := by
  rw [modelRunD_eq hI]
  show @decide _ (Classical.propDecidable _) = true ↔ _
  have e : (recordedRootsD env.w bw nB dj).1 = (recordedTokD env.w bw nB dj).asserts.toList := rfl
  rw [← e]
  constructor
  · intro h k hk
    rw [recordReceiveD, linearizeAll_eval I _ k (by rw [List.length_append]; omega), List.getElem_append_left hk]
    exact @of_decide_eq_true _ (Classical.propDecidable _) h _ (List.getElem_mem hk)
  · intro h
    refine @decide_eq_true _ (Classical.propDecidable _) fun a ha => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    have := h k hk
    rwa [recordReceiveD, linearizeAll_eval I _ k (by rw [List.length_append]; omega), List.getElem_append_left hk] at this

end model

/-! ## Rows -/

open Dsig.Sheetpan Dsig.Sheetpan.GatesSound Dsig.Sheetpan.TraceRows

/-- The rows of the deferred receiver. -/
def receiveRowsD (w : UInt64 → UInt64) (bw nB dj : UInt64) (inp : Leaf → Nat) (maxT n0 : Nat) : RSt :=
  rowsOf inp maxT n0 (recordReceiveD w bw nB dj).1

/-- Its check rows: one per asserted register. -/
def receiveChecksD (w : UInt64 → UInt64) (bw nB dj : UInt64) (inp : Leaf → Nat) (maxT n0 : Nat) :
    Array Dsig.Sheetpan.Gen.TRow :=
  checkRows (receiveRowsD w bw nB dj inp maxT n0)
    ((recordReceiveD w bw nB dj).2.take (recordedRootsD w bw nB dj).1.length)

/-- **The rows make the deferred receiver accept.** On a table on which every row and check row of
    the recorded `receiveD` holds, its model run with block `dj`'s weight the slot `inp (cst 5 0 0)`
    accepts. Hypotheses as `WiringCRecvRows.receiveRows_ok`'s. -/
theorem receiveRowsD_ok {F : Type} [Lean.Grind.CommRing F] {d : Decode F} {seg : Seg} (ps : List Nat)
    (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (inp : Leaf → Nat) (maxT n0 : Nat)
    (env : @WiringCDyn.Env F (lawful F)) (hI : @AtEnv F (lawful F) (slotInterp d seg inp) env)
    (bw nB dj : UInt64)
    (h : AllHold (d := d) (w := seg) (ps := ps)
      (receiveRowsD (@WiringCDyn.Env.w F (lawful F) env) bw nB dj inp maxT n0).rows.toList)
    (hc : AllHold (d := d) (w := seg) (ps := ps)
      (receiveChecksD (@WiringCDyn.Env.w F (lawful F) env) bw nB dj inp maxT n0).toList) :
    (@modelRunD F (lawful F) env (X d seg (inp wLeaf)) bw nB dj).ok = true := by
  have z := asserts_slots ps hd hone inp maxT n0 (recordReceiveD (@WiringCDyn.Env.w F (lawful F) env) bw nB dj).1 _ h hc
  have hlen : (recordReceiveD (@WiringCDyn.Env.w F (lawful F) env) bw nB dj).2.length =
      ((recordedRootsD (@WiringCDyn.Env.w F (lawful F) env) bw nB dj).1 ++
        (recordedRootsD (@WiringCDyn.Env.w F (lawful F) env) bw nB dj).2).length := by
    rw [recordReceiveD, linearizeAll_length]
  rw [List.length_append] at hlen
  refine (@recordReceiveD_ok F (lawful F) _ env hI bw nB dj).2 fun k hk => ?_
  refine z _ ?_
  have ht : ((recordReceiveD (@WiringCDyn.Env.w F (lawful F) env) bw nB dj).2.take
      (recordedRootsD (@WiringCDyn.Env.w F (lawful F) env) bw nB dj).1.length).getD k 0 =
        (recordReceiveD (@WiringCDyn.Env.w F (lawful F) env) bw nB dj).2.getD k 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hk, ite_true]
  rw [← ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_take]; omega)]
  exact List.getElem_mem _

/-! ## Draws -/

open Dsig.Verifier.LeafLay

/-- **The deferred receiver draws its challenges in order** (`LeafInv.wiring_draws`). -/
theorem wiringD_draws (w : UInt64 → UInt64) (bw nB dj : UInt64) :
    drawIdx (recordedEventsD w bw nB dj) = List.range (draws (recordedEventsD w bw nB dj)) := by
  have e := receiveD_hom (LeafInv.wiringHom w) (Tree.leaf wLeaf) dj (⟨RTok.start #[], inv_start _⟩ : LeafInv.ITok) bw nB
  have h : Inv (recordedTokD w bw nB dj) := by
    rw [recordedTokD, ← e]
    exact (receiveD (H := LeafInv.ITree w) (Tree.leaf wLeaf) dj (⟨RTok.start #[], inv_start _⟩ : LeafInv.ITok) bw nB).2
  unfold draws recordedEventsD
  rw [h, List.length_range]

/-! ## The leaf -/

section leaf

open Dsig.Emit.Duplex (Permutation run)
open Lean.Grind

variable {F : Type} [CommRing F] (d : Decode F) (seg : Seg)

/-- `F`'s ring operations (`lawful F`) as an integral domain, for a field. -/
@[reducible] def domainOf (h01 : (0 : F) ≠ 1) (hdom : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0) :
    Dsig.Piop.LawfulIntegralDomain F :=
  { lawful F with zero_ne_one := h01, mul_eq_zero := hdom }


/-- The deferred wiring's layout: its point is its challenges. -/
def wiringInpD (L : LeafLay) (w : UInt64 → UInt64) (bw nB dj : UInt64) : Leaf → Nat :=
  L.inpOf (recordedEventsD w bw nB dj) fun i => L.chSlot (recordedEventsD w bw nB dj) i.toNat

/-- The model environment the slots hold. -/
def wiringEnvD (L : LeafLay) (w : UInt64 → UInt64) (bw nB dj : UInt64) : @WiringCDyn.Env F (lawful F) :=
  letI := lawful F
  { w, isZ := fun _ => false, isZ_ok := fun _ h => nomatch h
    P := LeafLay.POf d seg L (recordedEventsD w bw nB dj)
    ch := LeafLay.chOf d seg L (recordedEventsD w bw nB dj) }

theorem wiringD_atEnv (L : LeafLay) (w : UInt64 → UInt64) (bw nB dj : UInt64) (hz : X d seg L.zSlot = 0) :
    @AtEnv F (lawful F) (slotInterp d seg (wiringInpD L w bw nB dj)) (wiringEnvD d seg L w bw nB dj) :=
  letI := lawful F
  { coord := fun i => chSlot_at (ev := recordedEventsD w bw nB dj) hz i.toNat
    recv := fun tag e i => recv_at (ev := recordedEventsD w bw nB dj) hz _ tag e i
    draw := fun e => chSlot_at (ev := recordedEventsD w bw nB dj) hz e
    isZ := fun _ => rfl }

variable {d seg} (ps : List Nat) (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1)
include hd hone

/-- **The deferred wiring's leaf.** On a table on which the zero row and the recorded deferred
    receiver's rows and check rows hold, laid out by the recording's events, the model run of
    `WiringCDefer.receiveD` with block `dj`'s weight the value of the slot `L.cstSlot 5 0 0`
    accepts; with the port relation from `d0`, the duplex draws the challenge slots' limbs in order.
    What it leaves: that slot's value is the weight at block `dj`'s point (the carry's claim, which
    the cycle's final receiver checks), after which `WiringCDefer.receiveD_sound` gives the wiring's
    checks for every block. -/
theorem wiringD_leaf [Permutation] (L : LeafLay) (A : AbsLay) (w : UInt64 → UInt64) (bw nB dj : UInt64)
    (maxT n0 : Nat) (d0 : Dsig.Emit.Duplex.Duplex)
    (hz : AllHold (d := d) (w := seg) (ps := ps) [zeroRow L.zSlot])
    (h : AllHold (d := d) (w := seg) (ps := ps)
      (receiveRowsD w bw nB dj (wiringInpD L w bw nB dj) maxT n0).rows.toList)
    (hc : AllHold (d := d) (w := seg) (ps := ps)
      (receiveChecksD w bw nB dj (wiringInpD L w bw nB dj) maxT n0).toList)
    (ht : TranscriptHolds L A seg (recordedEventsD w bw nB dj) d0) :
    (@modelRunD F (lawful F) (wiringEnvD d seg L w bw nB dj) (X d seg (L.cstSlot 5 0 0)) bw nB dj).ok = true ∧
      (run (schedule L A seg (recordedEventsD w bw nB dj)) d0).1 =
        (List.range (draws (recordedEventsD w bw nB dj))).flatMap fun e => limbs seg (L.drawSlot e) :=
  ⟨receiveRowsD_ok ps hd hone _ maxT n0 (wiringEnvD d seg L w bw nB dj)
      (wiringD_atEnv d seg L w bw nB dj (zeroRow_spec ps hd hone _ hz)) bw nB dj h hc,
    drawn_range L A seg _ d0 (wiringD_draws w bw nB dj) ht⟩

open Dsig.Verifier.WiringCRun (rOf fullB share Qb rhoB valB dB)
open Dsig.Verifier.WiringCWords (WordsOk decode)
open Dsig.Spine.IntMulSound (scRunC)
open Dsig.Piop.Twist (sumTo)
open Dsig.Verifier.WiringCDyn (Model St)

attribute [local instance] lawful

/-- **The deferred wiring's leaf with its carried value's claim.** On a table on which the zero
    row and the recorded deferred receiver's rows and check rows hold, if the weight slot
    `L.cstSlot 5 0 0` holds the wiring's weight at block `dj`'s point (`hv`: the carry's claim,
    which the cycle's final receiver decides by evaluating the deferred map), then at the model the
    slots hold (`wiringEnvD`) the target check holds and every block's rounds end at its value times
    the weight at its point (`WiringCRun.receive_model`'s conclusion), the compiled `WiringC.receive`
    accepts when its scratch list ends below `2^58` entries, and the duplex draws the challenge
    slots' limbs in order. Hypotheses: `wiringD_leaf`'s; `h01`, `hdom`, `h2` (`F` is a field of
    characteristic two: `GF(2^320)`); `hw`, `hok` (Rust's `check_evaluable`, `validate_bounds`);
    `hrecv` (`receive`'s own first check); `hch` (the draw slots hold every challenge the run draws,
    by the layout); `hv` (the final receiver). -/
theorem wiringD_leaf_sound [Permutation] (h01 : (0 : F) ≠ 1) (hdom : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0)
    (L : LeafLay) (A : AbsLay) (w : UInt64 → UInt64) (bw nB dj : UInt64)
    (maxT n0 : Nat) (d0 : Dsig.Emit.Duplex.Duplex)
    (hz : AllHold (d := d) (w := seg) (ps := ps) [zeroRow L.zSlot])
    (h : AllHold (d := d) (w := seg) (ps := ps)
      (receiveRowsD w bw nB dj (wiringInpD L w bw nB dj) maxT n0).rows.toList)
    (hc : AllHold (d := d) (w := seg) (ps := ps)
      (receiveChecksD w bw nB dj (wiringInpD L w bw nB dj) maxT n0).toList)
    (ht : TranscriptHolds L A seg (recordedEventsD w bw nB dj) d0)
    (h2 : Dsig.Piop.Twist.Char2 F) (hw : WordsOk w) (hok : (decode w).ok)
    (hrecv : recvOk (H := Model (wiringEnvD d seg L w bw nB dj)) bw nB = true)
    (hch : dB (wiringEnvD d seg L w bw nB dj) bw (decode w).mu nB.toNat ≤ (wiringEnvD d seg L w bw nB dj).ch.length)
    (hv : X d seg (L.cstSlot 5 0 0) = (decode w).weightAt (rOf (wiringEnvD d seg L w bw nB dj) (decode w).mu)
      (fullB (wiringEnvD d seg L w bw nB dj) bw (decode w).bitVars (decode w).mu dj.toNat)) :
    (Dsig.Piop.CommRingOps.add ((decode w).target (rOf (wiringEnvD d seg L w bw nB dj) (decode w).mu))
        (sumTo (share (wiringEnvD d seg L w bw nB dj) (decode w).mu) nB.toNat) = Dsig.Piop.CommRingOps.zero ∧
      ∀ j, j < nB.toNat →
        @scRunC F (domainOf h01 hdom) (Qb (wiringEnvD d seg L w bw nB dj) bw (decode w).mu j) 2 []
            (share (wiringEnvD d seg L w bw nB dj) (decode w).mu j) (rhoB (wiringEnvD d seg L w bw nB dj) bw (decode w).mu j)
          = Dsig.Piop.CommRingOps.mul ((decode w).weightAt (rOf (wiringEnvD d seg L w bw nB dj) (decode w).mu)
              (fullB (wiringEnvD d seg L w bw nB dj) bw (decode w).bitVars (decode w).mu j))
              (valB (wiringEnvD d seg L w bw nB dj) bw (decode w).mu j)) ∧
    ((receive (H := Model (wiringEnvD d seg L w bw nB dj)) (⟨[], 0, true⟩ : St F) bw nB).s.length < 2 ^ 58 →
      (receive (H := Model (wiringEnvD d seg L w bw nB dj)) (⟨[], 0, true⟩ : St F) bw nB).ok = true) ∧
    (run (schedule L A seg (recordedEventsD w bw nB dj)) d0).1 =
      (List.range (draws (recordedEventsD w bw nB dj))).flatMap fun e => limbs seg (L.drawSlot e) := by
  letI inst : Dsig.Piop.LawfulIntegralDomain F := domainOf h01 hdom
  obtain ⟨hok', hdr⟩ := wiringD_leaf ps hd hone L A w bw nB dj maxT n0 d0 hz h hc ht
  have := @Dsig.Verifier.WiringCDefer.receiveD_sound F inst h2 (wiringEnvD d seg L w bw nB dj) hw hok
    (X d seg (L.cstSlot 5 0 0)) dj bw nB hrecv hch hv hok'
  exact ⟨this.1, this.2, hdr⟩

end leaf

#assert_std_axioms modelRunD_eq recordReceiveD_ok receiveRowsD_ok wiringD_draws wiringD_leaf wiringD_leaf_sound

end Dsig.Verifier.WiringCDeferRows
