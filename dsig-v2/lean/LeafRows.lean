import Dsig.Verifier.WiringCDeferRows
import Dsig.Verifier.BatchRows

/-!
Emit the rows a verified leaf, or a recursive step, holds for one compiled receiver's run: the
recorded receiver's rows and check rows (`TraceRows.rowsOf` of its recording) and the zero row,
laid out by `LeafLay` at the slots below, as one region template over one segment (Gates
addressing: slot `s` is lane `s / 512`, slot `s % 512`).

    lake exe leaf-rows wiring <run> <out.spg>
    lake exe leaf-rows wordrows <words> <out.spg> <out.sps>

`wiring`: `<run>` is the run's record as `dsig_slab::slab_circuit::ReceiverRun` gives it: the
words `a` (`bw`) and `b` (`nB`), then the statement words the receiver reads, each eight bytes
little-endian. The receiver recorded is `WiringCDefer.receiveD` with block 0's weight deferred: its
check reads the weight from a slot (`WiringCDeferRows.wLeaf`, `cst 5 0 0`), which the leaf's carry
publishes and the cycle's final receiver checks against the weight at block 0's point.
The layout (`leafLay`): slot `0` the zero slot (`zeroRow`); the recording's `n`-th received value
(event order, `WiringCDeferRows.recordedEventsD`) at slot `1 + n`; challenge `d` at slot `1 + R + d`
(`R` received values); slot `1 + R + D` (`D` challenges) block 0's weight; the rows' registers from
`2 + R + D`. On a table on which these rows hold, with the received values and challenges in those
slots, `WiringCDeferRows.wiringD_leaf` says the deferred receiver accepts at the model the slots
hold, and with block 0's weight slot holding the weight at its point, `WiringCDefer.receiveD_sound`
gives every block's check of the compiled `WiringC.receive`. It prints `R D slots laneVars rows checks`.

`wordrows`: `<words>` is the statement of `WordRowsC.receive` for one word system, eight bytes a
word (`dsig_slab::word_ops::WordSystem::receiver_words`, what `SimdWordAndCo`'s verifier passes to
the compiled receiver). The rows are `BatchRows.rows` (zero row, the constant rows of node 2 and of
the inverse the receiver reads, the recorded `WordRowsC.receive` and its check rows, the inverse's
check) at `BatchRows.lay`; `BatchRows.batch_sound` is what a table on which they hold says.
`<out.sps>` is the replay schedule in `dsig-sheetpan`'s `SPS1` words (`link_replay`): the
statement words as the shape, the slots, the lane variables, the transcript steps (absorb a run of
received slots, draw into a challenge slot) and the exported slots: the claim's point
(`ρ`, then the lane coordinates of `r`) and its value. It prints
`R D slots laneVars rows checks steps`.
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

/-- Little-endian bytes of 64-bit words. -/
def wordFile (ws : List Nat) : ByteArray :=
  ws.foldl (fun b w => Gen.wordBytes b w.toUInt64) ByteArray.empty

/-- The `SPS1` transcript steps of a word-row recording: a run of received values in consecutive
    slots is one absorb (`0 slot n`), a challenge a draw into its slot (`2 slot 0`). -/
def wordRowsSchedule (L : LeafLay.LeafLay) (ev : List TEv) : Except String (List (Nat × Nat × Nat)) :=
  ev.foldlM (init := []) fun acc e =>
    match e with
    | .recv t d i =>
      let s := L.recvSlot t d i
      match acc.getLast? with
      | some (0, c, n) => if c + n == s then .ok (acc.dropLast ++ [(0, c, n + 1)]) else .ok (acc ++ [(0, s, 1)])
      | _ => .ok (acc ++ [(0, s, 1)])
    | .draw d => .ok (acc ++ [(2, L.drawSlot d, 0)])
    | _ => .error "the word-row receiver absorbs only what it receives"

def wordRows (wordsFile spg sps : String) : IO UInt32 := do
  let ws := readWords (← IO.FS.readBinFile wordsFile)
  let w : UInt64 → UInt64 := fun i => ws.getD i.toNat 0
  let ev := WordRowsCRecvRecord.recordedEvents w
  let L := BatchRows.lay w
  let r := (recvList ev).size
  let d := LeafLay.draws ev
  -- The program reads no constant but node 2 and the inverse, which the layout pins.
  let csts := (WordRowsCRecvRecord.recordReceive w).1.toList.filterMap fun
    | .leaf (.cst k a b) => some (k, a, b)
    | _ => none
  unless csts.all (fun c => c == (3, 2, 0) || c == (4, 0, 0)) do
    IO.eprintln "the recorded receiver reads a constant the layout does not pin"
    return 1
  let st := BatchRows.recvRows w
  let rows := BatchRows.rows w
  let lanes := laneVarsFor st.next
  let (N, n, nL, lv, wv) := BatchRows.dims w
  unless d == 2 * N + nL + 1 + 6 + wv do
    IO.eprintln s!"{d} challenges, not the point 2 N + nL + 1 + 6 + wv"
    return 1
  unless (WordRowsCRecvRecord.recordedRoots w).2.length == 1 do
    IO.eprintln "the recorded receiver has no output register"
    return 1
  let some v := BatchRows.valueSlot w | do
    IO.eprintln "the output register is not one received slot"
    return 1
  let sched ← match wordRowsSchedule L ev with
    | .ok s => pure s
    | .error e => do IO.eprintln e; return 1
  let ex := (List.range (6 + wv)).map (fun j => L.drawSlot (2 * N + nL + 1 + j)) ++
    (List.range lv).map (fun j => L.drawSlot (N + n + j)) ++ [v]
  let t : Gen.Tmpl := .one (.region
    { seg := .lit 0, laneVars := .lit lanes, slotVars := .lit 9, rows := Gates.ofList rows })
  IO.FS.writeBinFile spg t.bytes
  let shape := ws.toList.map (·.toNat)
  IO.FS.writeBinFile sps (wordFile (
    [0x31535053, shape.length] ++ shape ++ [st.next, lanes, sched.length] ++
      sched.flatMap (fun (a, b, c) => [a, b, c]) ++ [ex.length] ++ ex))
  IO.println s!"{r} {d} {st.next} {lanes} {rows.length} {(BatchRows.checks w).size} {sched.length}"
  return 0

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
  | ["wordrows", words, spg, sps] => wordRows words spg sps
  | _ =>
    IO.eprintln "usage: leaf-rows wiring <run> <out.spg> | leaf-rows wordrows <words> <out.spg> <out.sps>"
    return 2
