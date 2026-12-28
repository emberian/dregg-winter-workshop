-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.BoundSetSound
import PanZk.Zkvm.SolanaSquaredPool5Shield
import PanZk.Zkvm.SolanaSquaredPool5FlowCollect

/-! Cross-check Shield and its following collection or D12 exit.
Check each verifier against its own book, reconstruct the ordered registration
and compare all 36 selected words and 31 wires with the native absorbed streams.
These files do not contain witness rows. -/

open PanZk.Zkvm PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SolanaSquared PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold (preAt settledAt instAt outsAt)
open PanZk.Zkvm.SolanaSquared.BoundSet
open Dsig.BinField (bin192)

private structure Recording where
  program : Program
  words : List Word

private def word (bytes : ByteArray) (i : Nat) : Word :=
  leWord ((List.range 8).map fun j => bytes[8*i+j]!)

private def matchesRecord (c : TransparentMachine.Child) (words : List Word)
    (n : Nat) (absorbed : Nat → Word) : Bool :=
  c.stated.length == 36 && c.wiring.length == 31 &&
    ((List.range 36).all fun i => decide (c.stated.getD i n < n) &&
      some (RvCfgWrap.childStatement c (fun _ => absorbed) i) == words[i]?) &&
    c.wiring.all fun (a,b) => decide (a < n ∧ b < n) && absorbed a == absorbed b

private def readRecording (dir : String) (vm : SemBook) (region : Nat) : IO Recording := do
  let bad {α : Type} (msg : String) : IO α := throw (IO.userError s!"{dir} {msg}")
  let bs ← IO.FS.readBinFile s!"{dir}/verifier.desc"
  unless bs.size % 128 == 0 && bs.size ≥ 256 do bad "incomplete descriptor"
  let D := (List.range (bs.size / 8)).map (word bs)
  let src : BoundStateTrace.Source := ⟨← Fold.shape bin192 dir, ← LastProofSteps.openingShape dir⟩
  let rows := TransparentEmit.rows (← IO.FS.readFile s!"{dir}/header.txt")
  let header ← rows.zipIdx.mapM fun (r,i) => do
    let some [k,w] := r.mapM TransparentEmit.parseNat | bad "invalid header row"
    unless k == i && w < 2^64 do bad "invalid header index or word"
    pure (BitVec.ofNat 64 w)
  let words := (header.drop src.shape.places.header).take 36
  unless words.length == 36 && (BoundStateTrace.fixed region).all
      (fun (i,w) => words[i]? == some w) do bad "wrong statement header"
  let some p := program vm region D src (dgAt words instAt) | bad "program registration failed"
  let c := p.descriptor.child
  let record ← IO.FS.readBinFile s!"{dir}/result.bin"
  unless record.size % 8 == 0 && record.size > 36 * 8 do bad "truncated statement or stream"
  let n := record.size / 8 - 36
  let absorbed := fun i => word record (36 + i)
  unless (List.range 36).map (word record) == words && matchesRecord c words n absorbed do
    bad "statement or wiring mismatch"
  let some (_,j) := c.wiring.head? | bad "missing wire"
  if matchesRecord c words n (fun i => if i == j then absorbed i + 1 else absorbed i) then
    bad "changed absorbed wire accepted"
  if TransparentMachine.describes D { c with wiring := c.wiring.drop 1 } ||
      TransparentMachine.describes D { c with stated := c.stated.reverse } then
    bad "changed wiring or selectors accepted"
  if (program vm (9-region) D src p.args).isSome then bad "wrong entry accepted"
  IO.println s!"{dir} {D.length} words, entry {region}, name {repr p.slot.shape}, args {repr p.args}"
  return ⟨p, words⟩

private def forwards (inner outer : List Word) : Bool :=
  [preAt, settledAt].all (fun i => dgAt inner i == dgAt outer i) &&
    inner.length == 36 && outer.length == 36 && inner.drop outsAt == outer.drop outsAt

private def checkPair (ps : List Program) (key : Dg) (inner outer : Recording) : IO Unit := do
  let some p := select ps inner.program.slot | throw (IO.userError "missing member")
  unless p.descriptor.D == inner.program.descriptor.D && key == outer.program.args &&
      forwards inner.words outer.words do throw (IO.userError "registration or forwarding mismatch")
  for i in (List.range 36).filter (fun i => (preAt ≤ i && i < preAt + 4) ||
      (settledAt ≤ i && i < settledAt + 4) || outsAt ≤ i) do
    let changed := outer.words.modify i (· + 1)
    if forwards inner.words changed then throw (IO.userError s!"accepted changed word {i}")

private def checkTriple (dir : String) : IO Unit := do
  let a ← readRecording s!"{dir}/shield" Pool5Shield.book 0
  let b ← readRecording s!"{dir}/spend" Pool5Leg.book 9
  let c ← readRecording s!"{dir}/collect" Pool5FlowCollect.book 9
  let ps := [a.program, b.program, c.program]
  let some key := register compress (ps.map Program.slot) | throw (IO.userError "invalid set")
  unless dgAt a.words settledAt == dgAt b.words preAt && dgAt b.words settledAt == dgAt c.words preAt &&
      a.program.args != b.program.args && b.program.args == c.program.args &&
      a.words[outsAt]? == some 3 && b.words[outsAt]? == some 1 && c.words[outsAt]? == some 3 do
    throw (IO.userError "wrong argument blocks, operation or root succession")
  let x := a.program.slot
  let y := b.program.slot
  let z := c.program.slot
  if register compress [x,z,y] == some key || register compress [x,y] == some key ||
      (register compress [x,y,z,y]).isSome || (select ps { z with args := x.args }).isSome then
    throw (IO.userError "crossed, truncated or duplicate registration accepted")
  let u ← readRecording s!"{dir}/outer" BoundSet.book 9
  let v ← readRecording s!"{dir}/outer_spend" BoundSet.book 9
  let w ← readRecording s!"{dir}/outer_collect" BoundSet.book 9
  checkPair ps key a u
  checkPair ps key b v
  checkPair ps key c w
  unless u.program.descriptor.D == v.program.descriptor.D && u.program.descriptor.D == w.program.descriptor.D do
    throw (IO.userError "different outer descriptors")
  IO.println s!"Shared terms {repr key}. All three root pairs and all 17 outputs agree."

def main (args : List String) : IO Unit := do
  if let ["--triple", dir] := args then return ← checkTriple dir
  let (dir, name, vm) ← match args with
    | [dir] => pure (dir, "collect", Pool5FlowCollect.book)
    | ["--spend", dir] => pure (dir, "spend", Pool5Leg.book)
    | _ => throw (IO.userError "usage: bound-set-check [--spend | --triple] <recording directory>")
  let a ← readRecording s!"{dir}/shield" Pool5Shield.book 0
  let b ← readRecording s!"{dir}/{name}" vm 9
  if name == "spend" && b.words[outsAt]? != some 1 then
    throw (IO.userError "expected the exit operation")
  let ps := [a.program, b.program]
  let some key := register compress (ps.map Program.slot) | throw (IO.userError "invalid set")
  unless dgAt a.words settledAt == dgAt b.words preAt && a.program.args != b.program.args do
    throw (IO.userError "expected successive roots and distinct argument blocks")
  let x := a.program.slot
  let y := b.program.slot
  if (select ps { x with args := y.args }).isSome || (select ps { y with region := x.region }).isSome ||
      (select ps { x with shape := y.shape }).isSome || register compress [y,x] == some key ||
      (register compress [x,y,x]).isSome then throw (IO.userError "crossed or duplicate registration accepted")
  let u ← readRecording s!"{dir}/outer" BoundSet.book 9
  checkPair ps key a u
  let v ← readRecording s!"{dir}/outer_{name}" BoundSet.book 9
  checkPair ps key b v
  unless u.program.descriptor.D == v.program.descriptor.D do throw (IO.userError "different outer descriptors")
  IO.println s!"Shared terms {repr key}. Both root pairs and all 17 outputs agree."
