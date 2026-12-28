-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgileWrapTrace

/-! Register the two installed inner rooms and both outer recordings with the
same checks used by AgileWrapTrace. This checks the descriptor side of the
trace contract. Replay of a concrete row witness is separate. -/

open PanZk.Zkvm PanZk.Zkvm.SolanaSquared PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.BoundStateTrace
open Dsig.BinField

private def word (bs : ByteArray) (i : Nat) : Word :=
  leWord ((List.range 8).map fun j => bs[8 * i + j]!)

private def readRoom (dir : String) : IO (List Word × Source) := do
  let bs ← IO.FS.readBinFile s!"{dir}/verifier.desc"
  unless bs.size % 128 == 0 && bs.size ≥ 256 do
    throw (IO.userError s!"{dir}: incomplete descriptor")
  let words := (List.range (bs.size / 8)).map (word bs)
  return (words, ⟨← Fold.shape bin192 dir, ← LastProofSteps.openingShape dir⟩)

private def checkOuter (dir : String) : IO AgileWrap.Outer := do
  let (words, src) ← readRoom dir
  let some d := register AgileWrap.book RvCfgWrap.entryId words src
    | throw (IO.userError s!"{dir}: wrapper registration refused")
  -- A bare descriptor length check would accept both of these changes.
  if TransparentMachine.describes d.D { d.child with wiring := d.child.wiring.drop 1 } ||
     TransparentMachine.describes d.D { d.child with stated := d.child.stated.reverse } then
    throw (IO.userError s!"{dir}: incorrect statement wiring accepted")
  return d

-- childStatement selects only from stream 0. Check bounds before reading it,
-- and compare the two actual occurrences of each varying word.
private def agrees (c : TransparentMachine.Child) (n : Nat) (st absorbed : Nat → Word) : Bool :=
  c.stated.length == 36 && c.wiring.length == 31 &&
    ((List.range 36).all fun i => decide (c.stated.getD i n < n) &&
      RvCfgWrap.childStatement c (fun _ => absorbed) i == st i) &&
    c.wiring.all fun (a, b) => decide (a < n ∧ b < n) && absorbed a == absorbed b

private def checkRecord (path : String) (c : TransparentMachine.Child) : IO Unit := do
  let bs ← IO.FS.readBinFile path
  unless bs.size % 8 == 0 && bs.size > 36 * 8 do
    throw (IO.userError s!"{path}: incomplete result or stream")
  let n := bs.size / 8 - 36
  let st := word bs
  let absorbed := fun i => word bs (36 + i)
  unless agrees c n st absorbed do throw (IO.userError s!"{path}: statement or wiring mismatch")
  for j in [8, 9] do
    let changed := fun i => if i == j then st i + 1 else st i
    if agrees c n changed absorbed then throw (IO.userError s!"{path}: accepted altered word {j}")
  let some (_, k) := c.wiring.head? | throw (IO.userError "no wiring")
  let crossed := fun i => if i == k then absorbed i + 1 else absorbed i
  if agrees c n st crossed then throw (IO.userError s!"{path}: accepted altered wire")

def main (args : List String) : IO Unit := do
  let [verifier, out] := args | throw (IO.userError "agile-wrap-check <verifier-dir> <recordings>")
  let (step, sa) ← readRoom s!"{verifier}/agile-step"
  let (upgrade, sb) ← readRoom s!"{verifier}/agile-upgrade"
  let some pair := AgileWrap.registerPair (fun | .step => step | .upgrade => upgrade)
      (fun | .step => sa | .upgrade => sb)
    | throw (IO.userError "Agile pair registration refused")
  if TransparentMachine.describes step (pair .upgrade).child ||
     TransparentMachine.describes upgrade (pair .step).child then
    throw (IO.userError "crossed Agile registration accepted")
  let init ← checkOuter s!"{out}/init"
  let fund ← checkOuter s!"{out}/fund"
  unless init.D == fund.D do throw (IO.userError "Init and Fund descriptors differ")
  checkRecord s!"{out}/init.inner" (pair .upgrade).child
  checkRecord s!"{out}/fund.inner" (pair .step).child
  checkRecord s!"{out}/init.outer" init.child
  checkRecord s!"{out}/fund.outer" fund.child
  IO.println s!"registered inner [{step.length}, {upgrade.length}], outer {init.D.length} words, {init.child.stated.length} selectors and {init.child.wiring.length} wires"
