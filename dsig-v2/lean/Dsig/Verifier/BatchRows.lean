import Dsig.Verifier.LeafSound
import Dsig.BinField.BinExt

/-! # The recursive step's batch section: the recorded word-row receiver as rows

`dsig-sheetpan`'s recursive step verifies its parent's batch coprocessor (`SimdWordAndCo` over the
step's word system: `WordRowsC.receive` after a header) by replaying the parent's transcript of it
into the slots of one segment, `batchrows`, on which the rows of the recorded receiver hold. This
module fixes those rows (`rows`, which `lake exe leaf-rows wordrows` writes as a template) and the
layout (`lay`): slot `0` the zero slot; the recording's received values, in event order, from slot
`1`; challenge `d` at slot `1 + R + d`; then node `2` (`cst 3 2 0`) and the inverse of `a² + a` at
`a = node 2` (`cst 4 0 0`); the rows' registers after them.

`batch_sound`, in the form of `PanZk.Zkvm.TransparentSheetpan.region_sound`: on a table on which
the rows hold, with the transcript port from the duplex state `d0`, the compiled receiver accepts
at the model the slots hold, node `2` is `Field::domain_node(2)`, the inverse slot is the inverse
the receiver uses, the output register (the received value `v`) is the run's last entry, and the
duplex draws the challenge slots' limbs in order. What the step supplies, by name:

* the constant slots: `pins`, from the region's own rows (the node's constant row, and the
  inverse's check row `inv · (a² + a) + 1 = 0`, which gives `LeafSound.InvSlot` in any field);
* `LeafLay.TranscriptHolds` from `d0`, the recorder's state after the step's header and the
  parent's statement, root and run counter (`ht`): discharged by Rust,
  `dsig-sheetpan` `circuit_layout::record_parent_transcript` replaying the `.sps` schedule into
  the step's `TranscriptCheckSpec` and `SqueezeCheckSpec`; no Lean theorem says that replay binds
  each slot to its stream value;
* claim 0's point and value: the challenge slots of `ρ` and of the lane coordinates of `r`, and the
  output slot, re-lifted by the batch segment's selector and linked to the `alg_main` slots the
  step's `EvalVm` reads (`circuit::build_links`); no Lean instance yet;
* what acceptance means: the receiver's own soundness, `WordRowsCRunSound.receive_sound_lanes` at
  the model of `WordRowsCDyn` (the outer rounds end at `(A B + C) eq(τ, r)`, the inner at the step
  weights' claim).

Two limits, measured on 2026-12-19 with `leaf-rows wordrows` (rows at forms of at most eight terms).

* The rows grow with the word system. The recording is straight-line: almost all of it is the step
  weight (`WordRowsC.weightAt`), one evaluation per term of the statement; the constant offset, the
  sum-check rounds and the two checks are under `130` rows. Receipt slot circuit (`20` product and
  `2` linear rows, `64` words): `1,082` rows (product step weight `673`, constant offset `176`, linear
  step weight `254`), `1,088` in `batchrows` with the zero, pin and inverse rows; mixer `754`
  (`31` linear rows); store `764`; permutation (`128` product rows, `256` words) `2,026` (step weight
  `1,893`, about `15` rows a word row); the chains of `2, 4, 8, 16` copies of it that
  `test:transition_capacity` registers `3,325, 5,920, 11,107, 21,478`, about `1,297` rows a copy (about
  `10` a word row). The step's `EvalVm` then weighs every row of the region: against the
  hand-written section's about `0.5k` operations, the receipt's region costs net about `1,100` more
  `Dot2` and `260` more `Xor7` lanes, and the permutation's region about `700` and `310` more than the
  receipt's. The binding resources
  are the `EvalVm` banks (`Mul2` and `Fma2` spill full) and the `P_PROG` words in `canopy` that hash
  every bank lane's static query addresses. No chain of two copies or more fits:
  `test:transition_capacity` holds that one copy registers and every longer chain is refused.
* The rows are per word system: one emitted artifact for each registered system, and a system with
  none has no key. A receiver that read the statement words as data would remove both limits: its
  rows would not grow with the statement.
-/

namespace Dsig.Verifier.BatchRows

open Dsig.Compiler.Trace Dsig.Sheetpan Dsig.Sheetpan.GatesSound Dsig.Sheetpan.TraceRows
open Dsig.Verifier.LeafLay Dsig.Verifier.LeafSound
open Dsig.Verifier.WordRowsC hiding zero one bit eqBit
open Dsig.Verifier.WiringCRecord (TreeOf)
open Dsig.Emit.Duplex (Permutation run)
open Lean.Grind

set_option autoImplicit false

/-! ## Layout and rows -/

/-- The recording's events. -/
def events (w : UInt64 → UInt64) : List TEv := WordRowsCRecvRecord.recordedEvents w

/-- The received values of an event list, in order. -/
def recvs (ev : List TEv) : Array (Nat × Nat × Nat) :=
  ev.foldl (fun acc e => match e with | .recv t d i => acc.push (t, d, i) | _ => acc) #[]

/-- The layout: zero slot, received values, challenges, node `2`, the inverse. -/
def lay (w : UInt64 → UInt64) : LeafLay :=
  let ev := events w
  let rs := recvs ev
  let D := draws ev
  { recvSlot := fun t d i => 1 + (rs.findIdx? (· == (t, d, i))).getD 0
    drawSlot := fun d => 1 + rs.size + d
    cstSlot := fun k a b =>
      if (k, a, b) == (3, 2, 0) then 1 + rs.size + D else if (k, a, b) == (4, 0, 0) then 2 + rs.size + D else 0
    zSlot := 0 }

/-- The first register slot. -/
def n0 (w : UInt64 → UInt64) : Nat := 3 + (recvs (events w)).size + draws (events w)

def inp (w : UInt64 → UInt64) : Leaf → Nat := wordRowsInp (lay w) w

def recvRows (w : UInt64 → UInt64) : RSt := WordRowsCRecvRows.receiveRows w (inp w) 8 (n0 w)

def checks (w : UInt64 → UInt64) : Array Gen.TRow := WordRowsCRecvRows.receiveChecks w (inp w) 8 (n0 w)

/-- Node `2`: `Field::domain_node(2)`, `BinExt::from_gf64(2)`. -/
def nodeLimbs : Limbs := { c0 := 2 }

/-- The inverse of `a² + a` at `a = node 2` in `BinExt320`. -/
def invLimbs : Limbs :=
  let a := Dsig.BinField.BinExt320.ofWords 2 0 0 0 0
  let c := (Dsig.BinField.BinExt320.inv (Dsig.Piop.CommRingOps.add (Dsig.Piop.CommRingOps.mul a a) a)).1.map
    (·.val.toUInt64)
  { c0 := c.getD 0 0, c1 := c.getD 1 0, c2 := c.getD 2 0, c3 := c.getD 3 0, c4 := c.getD 4 0 }

/-- The rows that write the constant slots: node `2` and the inverse. -/
def pinRows (w : UInt64 → UInt64) : List Gen.TRow :=
  [Gates.gate (Gates.sl []) (Gates.sl []) (Gates.cst nodeLimbs) ((lay w).cstSlot 3 2 0),
   Gates.gate (Gates.sl []) (Gates.sl []) (Gates.cst invLimbs) ((lay w).cstSlot 4 0 0)]

/-- `inv · (a² + a) + 1 = 0`. -/
def invCheck (w : UInt64 → UInt64) : Gen.TRow :=
  fcheck ([((lay w).cstSlot 4 0 0, 0)], false) ([((lay w).cstSlot 3 2 0, 1), ((lay w).cstSlot 3 2 0, 0)], false)
    ([], true)

/-- The rows of `batchrows`, in the order the step installs them: the constant rows first, so the
    receiver's rows read written slots. -/
def rows (w : UInt64 → UInt64) : List Gen.TRow :=
  [zeroRow 0] ++ pinRows w ++ (recvRows w).rows.toList ++ (checks w).toList ++ [invCheck w]

/-- `(N, n, nL, lv, wv)`: the outer point's length `6 + rowVars + lanes`, its bit-row part, the
    linear rows' point, the lanes, the word variables. -/
def dims (w : UInt64 → UInt64) : Nat × Nat × Nat × Nat × Nat :=
  let rv := (rowVarsOf (TreeOf w)).toNat
  let lv := (lanesOf (TreeOf w)).toNat
  (6 + rv + lv, 6 + rv, (linVars (TreeOf w)).toNat, lv, (wordVarsOf (TreeOf w)).toNat)

/-- The output register's form. -/
def outForm (w : UInt64 → UInt64) : Form :=
  (recvRows w).forms.getD
    ((WordRowsCRecvRecord.recordReceive w).2.getD (WordRowsCRecvRecord.recordedRoots w).1.length 0) Form.zero

/-- The output register's slot, when its form is one slot. -/
def valueSlot (w : UInt64 → UInt64) : Option Nat :=
  match outForm w with
  | ([(s, 0)], false) => some s
  | _ => none

/-! ## Soundness -/

section sound

variable {F : Type} [Field F] {d : Decode F} {seg : Seg} (ps : List Nat) (hd : d.Lawful)
  (hone : d.ext 1 0 0 0 0 = 1)
include hd hone

omit hd hone in
theorem allHold_append (a b : List Gen.TRow) :
    AllHold (d := d) (w := seg) (ps := ps) (a ++ b) ↔
      AllHold (d := d) (w := seg) (ps := ps) a ∧ AllHold (d := d) (w := seg) (ps := ps) b := by
  simp only [AllHold, List.mem_append, or_imp, _root_.forall_and]

/-- **The constant slots.** On a table on which the pin rows and the inverse's check row hold,
    node `2`'s slot holds `nodeLimbs` and the inverse slot is the inverse the receiver uses. -/
theorem pins (w : UInt64 → UInt64)
    (hp : AllHold (d := d) (w := seg) (ps := ps) (pinRows w))
    (hi : AllHold (d := d) (w := seg) (ps := ps) [invCheck w]) :
    X d seg ((lay w).cstSlot 3 2 0) = Limbs.eval d nodeLimbs ∧ InvSlot d seg (lay w) := by
  have h0 := gate_spec hd _ _ _ _ (hp _ (List.mem_cons_self ..))
  rw [val_nil hd, val_cst] at h0
  refine ⟨by rw [h0]; show (0 : F) * 0 + T d nodeLimbs = T d nodeLimbs; grind, ?_⟩
  have c := fcheck_spec hd hone ps _ _ _ (hi _ (List.mem_singleton_self _))
  simp only [fval, termSum, List.foldr_cons, List.foldr_nil, Nat.pow_zero, Nat.pow_one] at c
  unfold InvSlot
  generalize X d seg ((lay w).cstSlot 4 0 0) = x at c ⊢
  generalize X d seg ((lay w).cstSlot 3 2 0) = y at c ⊢
  have e : x * (y * y + y) = 1 := by
    have := hd.char2 (1 : F)
    grind
  have hne : y * y + y ≠ 0 := by
    intro h0'
    rw [h0', Semiring.mul_zero] at e
    exact Field.zero_ne_one e
  calc x = x * ((y * y + y) * (y * y + y)⁻¹) := by rw [Field.mul_inv_cancel hne, Semiring.mul_one]
    _ = (y * y + y)⁻¹ := by rw [← Semiring.mul_assoc, e, Semiring.one_mul]

/-- **The batch section.** On a table on which the rows of `batchrows` hold, with the transcript
    port from `d0`: node `2`'s slot holds its constant; the compiled `WordRowsC.receive` run at the
    model whose messages are the received slots, whose challenges are the challenge slots and whose
    nodes are the constant slots accepts; the output register holds the run's value `v`; and the
    duplex draws the challenge slots' limbs, challenge by challenge. -/
theorem batch_sound [Permutation] (w : UInt64 → UInt64) (A : AbsLay) (d0 : Dsig.Emit.Duplex.Duplex)
    (hr : AllHold (d := d) (w := seg) (ps := ps) (rows w))
    (ht : TranscriptHolds (lay w) A seg (events w) d0) :
    X d seg ((lay w).cstSlot 3 2 0) = Limbs.eval d nodeLimbs ∧
    (@WordRowsCRecvRecord.modelRun F (WordRowsCRecvRows.lawfulField F) (wordRowsEnv d seg (lay w) w)).ok = true ∧
    (0 < (WordRowsCRecvRecord.recordedRoots w).2.length → fval d seg (outForm w) =
      (let r := @WordRowsCRecvRecord.modelRun F (WordRowsCRecvRows.lawfulField F) (wordRowsEnv d seg (lay w) w)
       r.s.drop (r.s.length - 1)).getD 0 0) ∧
    (run (schedule (lay w) A seg (events w)) d0).1 =
      (List.range (draws (events w))).flatMap fun e => limbs seg ((lay w).drawSlot e) := by
  rw [rows, allHold_append ps, allHold_append ps, allHold_append ps,
    allHold_append ps] at hr
  obtain ⟨⟨⟨⟨hz, hp⟩, hrr⟩, hc⟩, hi⟩ := hr
  obtain ⟨hn, hinv⟩ := pins ps hd hone w hp hi
  obtain ⟨acc, tr⟩ := wordRows_leaf ps hd hone (lay w) A w 8 (n0 w) d0 hz hinv hrr hc ht
  exact ⟨hn, acc, fun hk => wordRows_out ps hd hone (lay w) w 8 (n0 w) hz hinv hrr 0 hk, tr⟩

end sound

#assert_std_axioms pins batch_sound

end Dsig.Verifier.BatchRows
