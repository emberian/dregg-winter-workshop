import Dsig.Verifier.WiringCDeferRows

/-!
Emit the rows a verified cycle leaf holds for one compiled receiver's run: the recorded
receiver's rows and check rows (`TraceRows.rowsOf` of its recording) and the zero row, laid out by
`LeafLay` at the slots below, as one region template over one segment (Gates addressing: slot `s`
is lane `s / 512`, slot `s % 512`).

    lake exe leaf-rows wiring <run> <out.spg>

`<run>` is the run's record as `dsig_slab::slab_circuit::ReceiverRun` gives it: the words `a`
(`bw`) and `b` (`nB`), then the statement words the receiver reads, each eight bytes little-endian.
The receiver recorded is `WiringCDefer.receiveD` with block 0's weight deferred: its check reads the
weight from a slot (`WiringCDeferRows.wLeaf`, `cst 5 0 0`), which the leaf's carry publishes and the
cycle's final receiver checks against the weight at block 0's point.
The layout (`leafLay`): slot `0` the zero slot (`zeroRow`); the recording's `n`-th received value
(event order, `WiringCDeferRows.recordedEventsD`) at slot `1 + n`; challenge `d` at slot `1 + R + d`
(`R` received values); slot `1 + R + D` (`D` challenges) block 0's weight; the rows' registers from
`2 + R + D`. On a table on which these rows hold, with the received values and challenges in those
slots, `WiringCDeferRows.wiringD_leaf` says the deferred receiver accepts at the model the slots
hold, and with block 0's weight slot holding the weight at its point, `WiringCDefer.receiveD_sound`
gives every block's check of the compiled `WiringC.receive`. It prints `R D slots laneVars rows checks`.
-/

open Dsig.Sheetpan Dsig.Compiler.Trace Dsig.Verifier

/-- The received values of an event list, in order. -/
def recvList (ev : List TEv) : Array (Nat × Nat × Nat) :=
  ev.foldl (fun acc e => match e with | .recv t d i => acc.push (t, d, i) | _ => acc) #[]

/-- The layout of the recording's events: zero slot, received values, challenges, then block 0's
    weight. -/
def leafLay (ev : List TEv) : LeafLay.LeafLay :=
  let rs := recvList ev
  { recvSlot := fun t d i => 1 + (rs.findIdx? (· == (t, d, i))).getD 0
    drawSlot := fun d => 1 + rs.size + d
    cstSlot := fun k a b => if (k, a, b) == (5, 0, 0) then 1 + rs.size + LeafLay.draws ev else 0
    zSlot := 0 }

/-- Words of a little-endian file of 64-bit words. -/
def readWords (b : ByteArray) : Array UInt64 :=
  (Array.range (b.size / 8)).map fun k =>
    (List.range 8).foldl (fun acc j => acc ||| ((b.get! (8 * k + j)).toUInt64 <<< (8 * j).toUInt64)) 0

/-- Lane variables for `n` slots of 512 a lane. -/
def laneVarsFor (n : Nat) : Nat := Nat.log2 (((n + 511) / 512).nextPowerOfTwo)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["wiring", run, out] =>
    let ws := readWords (← IO.FS.readBinFile run)
    let bw := ws.getD 0 0
    let nB := ws.getD 1 0
    let words := ws.extract 2 ws.size
    let w : UInt64 → UInt64 := fun i => words.getD i.toNat 0
    let ev := WiringCDeferRows.recordedEventsD w bw nB 0
    let L := leafLay ev
    let r := (recvList ev).size
    let d := LeafLay.draws ev
    let inp := WiringCDeferRows.wiringInpD L w bw nB 0
    let st := WiringCDeferRows.receiveRowsD w bw nB 0 inp 8 (2 + r + d)
    let checks := WiringCDeferRows.receiveChecksD w bw nB 0 inp 8 (2 + r + d)
    let rows := (#[LeafLay.zeroRow 0] ++ st.rows ++ checks).toList
    let lanes := laneVarsFor st.next
    let t : Gen.Tmpl := .one (.region
      { seg := .lit 0, laneVars := .lit lanes, slotVars := .lit 9, rows := Gates.ofList rows })
    IO.FS.writeBinFile out t.bytes
    IO.println s!"{r} {d} {st.next} {lanes} {st.rows.size} {checks.size}"
    return 0
  | _ =>
    IO.eprintln "usage: leaf-rows wiring <run> <out.spg>"
    return 2
