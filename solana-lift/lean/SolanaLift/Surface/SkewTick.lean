-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.ToSkewMosaic
import SolanaLift.Surface.ToSlabWords
import Dsig.Compiler.SkewLoopWire

/-!
# A fee per tick

The two state words are the remaining number of ticks and the accrued balance.
The ELF and the three regions use the same guard and statement. Only the
witness generator takes a trip count. The fixture carries one SKWMOSK1 and
three complete SKWMOSW1 runs followed by three segments of the long run.
Each record is preceded by its byte length as a little-endian u64.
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

/-- Exercise the post-test entry and both arms of a memory-dependent branch.
The last visit charges the settlement fee once. -/
private def settlement : Loop :=
  let finalFee := S.st .b8 vIn 8 (.bin .add (.ld .b8 vIn 8) (.lit 1))
  let body := S.seq tick (.ite more .skip finalFee)
  ⟨more, body, true⟩

private def settle := settlement.program

#guard ((settle.compileSkewMosaic 2).bind SkewLoop.Wire.key).isOk
#guard settle.evalWords 3 [3, 1000] == some [0, 1022]
#guard settle.evalWords 1 [1, 1000] == some [0, 1008]
#guard settle.evalWords 1 [0, 1000] == none
#guard walk.evalWords 1 [0, 1000] == some [0, 1000]

open Dsig.Compiler.SkewLoop.Wire (sized)
open Trjitt.Sbpf

/-- Run the verified program read back from the emitted ELF. Use the
compiler's step bound for this invocation, including its final guard. -/
private def checkElf (f : Compiled) (k : Nat) (x y : Words) : Except String Unit := do
  let budget := f.tree.cost (k+1) []
  let vm := initial f.image.rodata 2 x (.ofNat budget)
  let .halt .ok v := runFuel f.prog defaultSyscallHandler budget vm
    | throw s!"ELF failed after {k} back edges with budget {budget}"
  let expected := (L 2).guest (image f.image.rodata 2) [] y
  unless v.getReg 0 == 0 && v.mem.input.data == expected.input.data &&
      v.mem.heap.data == expected.heap.data && v.mem.rodata.data == expected.rodata.data do
    throw s!"ELF and witness disagree after {k} back edges"

def fixture : Except String ByteArray := do
  let elf ← walk.compile
  let plan ← fees.prepare 2
  let mut bytes := sized plan.key
  for k in [3, 250, 0] do
    let start : Words := [.ofNat 64 k, 1000]
    let (w, stop) ← plan.witness start k
    unless walk.evalWords (k + 1) start == some stop && stop == [0, .ofNat 64 (1000 + k * 7)] do
      throw s!"unexpected final balance for {k} ticks"
    checkElf elf k start stop
    bytes := bytes ++ sized w
  if (plan.witness [250, 1000] 3).isOk || (plan.witness [3, 1000] 4).isOk then
    throw "the walk accepted an early exit or an extra tick"
  -- The same 250 ticks in three proofs, with no re-entry between them.
  let mut x : Words := [250, 1000]
  for (first, last, k) in [(true, false, 100), (false, false, 100), (false, true, 50)] do
    let (w, y) ← plan.segment first last x k
    bytes := bytes ++ sized w
    x := y
  unless x == [0, 2750] do throw "segmented walk disagrees with the single run"
  let post ← settlement.prepare 2
  let postElf ← settle.compile
  for k in [0, 2] do
    let start : Words := [.ofNat 64 (k + 1), 1000]
    let (_, stop) ← post.witness start k
    unless settle.evalWords (k + 1) start == some stop do throw "incorrect post-test result"
    checkElf postElf k start stop
  return bytes

end SolanaLift.Surface.SkewTick
