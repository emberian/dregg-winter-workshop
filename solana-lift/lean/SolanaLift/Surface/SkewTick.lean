-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.ToSkewMosaic
import SolanaLift.Surface.ToSlabWords
import Dsig.Compiler.SkewLoopWire

/-!
# A fee per tick

The two state words are the remaining number of ticks and the accrued balance.
The ELF and the three regions use the same guard and statement. Only the
witness generator takes a trip count. The fixture carries one SKWMOSK1 and
three SKWMOSW1 records, each preceded by its byte length as a little-endian u64.
-/

namespace SolanaLift.Surface.SkewTick
open Dsig.Compiler Dsig.Compiler.SlabCircuit Dsig.Compiler.SkewMosaic
open SolanaLift.Surface.Skew

set_option autoImplicit false

def more : C := .cmp .ne (.ld .b8 vIn 0) (.lit 0)
def tick : S := .seq
  (.st .b8 vIn 8 (.bin .add (.ld .b8 vIn 8) (.lit 7)))
  (.st .b8 vIn 0 (.bin .sub (.ld .b8 vIn 0) (.lit 1)))
def fees : Loop := { cond := more, body := tick }
def walk : Program := fees.program

open Dsig.Compiler.SkewLoop.Wire (counts sized holds)

private structure Piece where
  circuit : SlabCall.Circuit
  order : List SlabCall.Def
  exit : List Nat
  physical : SlabCircuit

/-- Recover the witness schedule of each compiled region. -/
private def piece (s : S) (r : Region) : Except String Piece := do
  let (c, ds) ← compileStep 2 s
  unless c.calls.isEmpty && r.circuit == (SkewLoop.frame 2 c.base 0 1).circuit do
    throw "the witness order does not match the registered arithmetic circuit"
  return ⟨c, ds, r.exit, SkewLoop.Wire.physical r⟩

private def Piece.run (p : Piece) (id time : Nat) (x : Words) : Except String (ByteArray × Words) := do
  let w := (runWords p.circuit p.order x).toList ++ [0, 1, 2, .ofNat 64 time, .ofNat 64 (time + 1)]
  let lane := w ++ List.replicate (p.physical.numWords - w.length) 0
  let get := fun i => lane.getD i 0#64
  unless lane.length == p.physical.numWords && holds p.physical get do
    throw s!"region {id} failed at clock {time}"
  return (lane.foldl pushU64LE (counts [id]), (p.exit.drop 5).map get)

private def witness (digest : ByteArray) (enter step finish : Piece) (k : Nat) :
    Except String ByteArray := do
  let start : Words := [.ofNat 64 k, 1000]
  let (first, initial) ← enter.run 0 0 start
  let mut state := initial
  let mut bytes := "SKWMOSW1".toUTF8 ++ digest ++ counts [k + 2] ++ first
  for i in [0:k] do
    let (record, next) ← step.run 1 (i + 1) state
    bytes := bytes ++ record
    state := next
  let (last, stop) ← finish.run 2 (k + 1) state
  unless walk.evalWords (k + 1) start == some stop && stop == [0, .ofNat 64 (1000 + k * 7)] do
    throw s!"unexpected final balance for {k} ticks"
  return bytes ++ last

def fixture : Except String ByteArray := do
  let _ ← walk.compile
  let book ← walk.compileSkewMosaic 2
  let [i] := book.fastRegions | throw "expected one entry region"
  let [b] := book.baseRegions | throw "expected one loop region"
  let enter ← piece fees.entry i
  let step ← piece fees.step b
  let finish ← piece fees.exit book.fallbackRegion
  let key ← SkewLoop.Wire.key book
  let digest := SkewLoop.Wire.digest key
  let mut bytes := sized key
  for k in [3, 250, 0] do
    bytes := bytes ++ sized (← witness digest enter step finish k)
  return bytes

end SolanaLift.Surface.SkewTick
