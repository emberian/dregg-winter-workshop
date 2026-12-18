import Dsig.Verifier.WiringCRecvRecord
import Dsig.Verifier.WiringCRows

/-! # The compiled wiring receiver as rows of a cycle program

`receiveRows w bw nB inp maxT n0` are the rows (`Dsig.Sheetpan.TraceRows.rowsOf`) of
`WiringCRecvRecord.recordReceive`, the wiring's whole verifier `WiringC.receive` recorded, and
`receiveChecks` its check rows, one per asserted register. `receiveRows_ok`: on any table on which
both hold, the model run at the environment the slots hold accepts, so (`WiringCRun.receive_model`)
the target check holds and every block's rounds end at its value times `W~`.

Cost (`#guard` below) on `WiringSpec.exampleKey` (`μ = 9`, 12 table variables), the blocks' words
appended after its 24 words, rows with forms of at most 8 terms:

| blocks | steps | products | sums | asserted | outputs | rows | check rows | events (recv / draw) |
|---|---|---|---|---|---|---|---|---|
| one of 12 variables | 610 | 412 | 138 | 2 | 1 | 419 | 2 | 26 / 21 |
| two of 11 variables | 689 | 430 | 168 | 3 | 2 | 437 | 3 | 48 / 31 |

The weight `W~` alone is 387 products (`WiringCRows`); the receiver adds the target, the rounds
and the checks, and two blocks share every `eq` factor of `r` (`Trace.linearize`).
-/

namespace Dsig.Verifier.WiringCRecvRows

open Dsig.Verifier.WiringC hiding zero one bit eqBit
open Dsig.Verifier.WiringCRecord (TreeOf exampleWords counts)
open Dsig.Verifier.WiringCRecvRecord
open Dsig.Compiler.Trace
open Dsig.Sheetpan Dsig.Sheetpan.GatesSound Dsig.Sheetpan.TraceRows
open Lean.Grind

set_option autoImplicit false

/-- The rows of the wiring's receiver. -/
def receiveRows (w : UInt64 → UInt64) (bw nB : UInt64) (inp : Leaf → Nat) (maxT n0 : Nat) : RSt :=
  rowsOf inp maxT n0 (recordReceive w bw nB).1

/-- Its check rows: one per asserted register. -/
def receiveChecks (w : UInt64 → UInt64) (bw nB : UInt64) (inp : Leaf → Nat) (maxT n0 : Nat) :
    Array Dsig.Sheetpan.Gen.TRow :=
  checkRows (receiveRows w bw nB inp maxT n0)
    ((recordReceive w bw nB).2.take (recordedRoots w bw nB).1.length)

/-- **The rows make the wiring's receiver accept.** On a table on which every row and check row
    of the recorded `WiringC.receive` holds, the model run at `env` accepts. Hypotheses:
    `Decode.Lawful`, `d.ext 1 0 0 0 0 = 1` (the `BinExt320` reading), and `hI` (the slots hold
    `env`'s challenges and messages, and `env`'s zero test is `false`: the layout's obligation,
    `LeafSound` discharges it for the layout of the recording's own events). -/
theorem receiveRows_ok {F : Type} [CommRing F] {d : Decode F} {seg : Seg} (ps : List Nat)
    (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (inp : Leaf → Nat) (maxT n0 : Nat)
    (env : @WiringCDyn.Env F (lawful F)) (hI : @AtEnv F (lawful F) (slotInterp d seg inp) env)
    (bw nB : UInt64)
    (h : AllHold (d := d) (w := seg) (ps := ps)
      (receiveRows (@WiringCDyn.Env.w F (lawful F) env) bw nB inp maxT n0).rows.toList)
    (hc : AllHold (d := d) (w := seg) (ps := ps)
      (receiveChecks (@WiringCDyn.Env.w F (lawful F) env) bw nB inp maxT n0).toList) :
    (@modelRun F (lawful F) env bw nB).ok = true := by
  have z := asserts_slots ps hd hone inp maxT n0 (recordReceive (@WiringCDyn.Env.w F (lawful F) env) bw nB).1 _ h hc
  have hlen : (recordReceive (@WiringCDyn.Env.w F (lawful F) env) bw nB).2.length =
      ((recordedRoots (@WiringCDyn.Env.w F (lawful F) env) bw nB).1 ++
        (recordedRoots (@WiringCDyn.Env.w F (lawful F) env) bw nB).2).length := by
    rw [recordReceive_def, linearizeAll_length]
  rw [List.length_append] at hlen
  refine (@recordReceive_ok F (lawful F) _ env hI bw nB).2 fun k hk => ?_
  refine z _ ?_
  have ht : ((recordReceive (@WiringCDyn.Env.w F (lawful F) env) bw nB).2.take
      (recordedRoots (@WiringCDyn.Env.w F (lawful F) env) bw nB).1.length).getD k 0 =
        (recordReceive (@WiringCDyn.Env.w F (lawful F) env) bw nB).2.getD k 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hk, ite_true]
  rw [← ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_take]; omega)]
  exact List.getElem_mem _

#assert_std_axioms receiveRows_ok

/-! ## Cost on `WiringSpec.exampleKey` -/

/-- `exampleKey`'s words followed by block words (offset, variables). -/
def blockW (blocks : List UInt64) (i : UInt64) : UInt64 := (exampleWords ++ blocks).getD i.toNat 0

#guard decide (Dsig.Verifier.WiringCWords.WordsOk (blockW [0, 12]))
#guard decide (Dsig.Verifier.WiringCWords.WordsOk (blockW [0, 11, 2048, 11]))

/-- Coordinates, received values and challenges in distinct slots. -/
def recvSlots : Leaf → Nat
  | .coord i => i.toNat
  | .recv tag d i => 10000 + 1000 * tag + 10 * d + i
  | .draw d => 5000 + d
  | .cst _ a _ => 6000 + a.toNat
  | _ => 0

/-- Asserted and output trees, program counts, rows at forms of at most 8 terms, check rows, and
    the receive and draw events. -/
def recvCost (blocks : List UInt64) (nB : UInt64) : (Nat × Nat) × (Nat × Nat × Nat) × Nat × Nat × (Nat × Nat) :=
  let w := blockW blocks
  let roots := recordedRoots w 24 nB
  let p := linearizeAll (roots.1 ++ roots.2)
  let st := rowsOf recvSlots 8 20000 p.1
  let ev := recordedEvents w 24 nB
  ((roots.1.length, roots.2.length), counts p.1, st.rows.size, (checkRows st (p.2.take roots.1.length)).size,
    (ev.countP fun e => match e with | .recv .. => true | _ => false,
     ev.countP fun e => match e with | .draw _ => true | _ => false))

#guard recvCost [0, 12] 1 == ((2, 1), (610, 412, 138), 419, 2, (26, 21))
#guard recvCost [0, 11, 2048, 11] 2 == ((3, 2), (689, 430, 168), 437, 3, (48, 31))

end Dsig.Verifier.WiringCRecvRows
