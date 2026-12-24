-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentEmit
import PanZk.Zkvm.TransparentMachineIs

/-! # Emitting the verifier's book, and the descriptor of a child

The book is `machineBook` for a row of the plan table. A child's descriptor is of its verifier's programs
(`TransparentEmit.Steps`, with the binding step last), whatever shape they are of. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.SemVmRegionsEmit
open Dsig.BinField

set_option autoImplicit false

/-- **The descriptor of the child whose verifier is `B`**, of which `describes` holds. -/
def descriptorOf (B : TransparentEmit.Built) : Option (List Nat) := do
  let segs ← (B.steps.map (·.prog) ++ [B.op.bind]).mapM (lower 2)
  let count (s w : Nat) (n : Nat) : Load bin320 → Nat
    | .word s' off => if s' = s then max n (off + w) else n
    | .const _ => n
  let exports := segs.foldl (fun n g => g.loads.foldl (count 2 5) n) 0
  let D ← descriptor B.calls segs
    { absorbed := TransparentEmit.absorbedWords B.calls, drawn := TransparentEmit.drawnWords B.calls + 25, exports }
  -- What `machine_sound` takes of a descriptor.
  guard (describes (D.map (BitVec.ofNat 64)) B.calls segs)
  return D

/-- `verifier.desc`, the descriptor of the child-shape directory `dir`, and `verifier.sembook`, the book for the row of the
child's opening. -/
def emit (dir : String) : IO Unit := do
  let P ← TransparentEmit.buildSteps bin320 dir
  let B ← P.withOpening
  let some d := descriptorOf B | throw (IO.userError "the child's verifier has no descriptor")
  let bytes := d.foldl (init := ByteArray.empty) fun b w => (List.range 8).foldl (init := b) fun b i => b.push (w >>> (8 * i)).toUInt8
  IO.FS.writeBinFile s!"{dir}/verifier.desc" bytes
  let book := machineBook B.op.row P.desc
  -- What `machineBook_is` takes of the opening's regions.
  unless numbered (TransparentOpening.openingBook B.op.row P.desc openingId).srcs do
    throw (IO.userError "the opening's regions are not numbered after the verifier's")
  let regs := book.regions
  unless regs.all fun r => decide (SemVmLinks.RegionWF book r) do
    throw (IO.userError "the widths of the book's ports do not agree")
  IO.FS.writeBinFile s!"{dir}/verifier.sembook" (encodeSemBookWith book regs)
  B.writePlans dir
  IO.println s!"{dir}: descriptor {d.length} words, book of {book.srcs.length} regions"

end PanZk.Zkvm.TransparentMachine
