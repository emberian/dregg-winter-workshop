-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Path.CheckedLane
import PanZk.Zkvm.LaneBytes

/-!
# The files of one path circuit's lanes

`writeLane` checks and writes what a prover of a path circuit's lanes reads, for a stem `S`:
`S.slbc`, `S.keep`, `S.forms` (the lane form, `laneForm`, as `PanZk.Zkvm.LaneBytes.lanesBytes`),
`S_plain.slbc`, `S.slrn` (`withOne` of the circuit and its definitions from the atom words,
`laneBytes`), and `S.lanes`: little-endian `u64`s, the atom count, the run count, then each run's
atom values. `laneOk` of the plain lane is `lane_run_sat`'s hypothesis: the definitions run on
the atoms of a run that meets the path's conditions satisfy the circuit. `solana-lift-mixed lift`
writes a whole run's lanes with it and `solana-lift-segments plan-lanes` each instance's of a plan.
-/

namespace SolanaLift.Path
open Dsig.Compiler.SlabCircuit

def u64Bytes (ws : List UInt64) : ByteArray :=
  ws.foldl (fun b v => pushU64LE b v.toBitVec) ByteArray.empty

/-- Print the sizes of circuit `c` of a path with `atoms` atoms and of its lane forms, check the
forms, and write the files at `stem` for runs with atom values `vals`. -/
def writeLane (c : SlabCircuit) (atoms : Nat) (vals : List (List UInt64)) (stem : Option String) :
    ExceptT String IO Unit := do
  IO.println s!"circuit: {c.numWords} words, {c.pubIoWords.length} public, {c.andRows.length} AND rows, {c.mulRows.length} multiplication rows"
  let plain := withOne c
  let some (elim, _) := laneElim c | throw "linear witness elimination refused the lane"
  IO.println s!"eliminated lane: {elim.numWords} words, {elim.pubIoWords.length} public, {elim.andRows.length} AND rows"
  let some (c3, forms, kept) := laneForm c | throw "the lane form was refused"
  let nw := forms.countP fun | .word _ => true | _ => false
  let nc := forms.countP fun | .const _ => true | _ => false
  IO.println s!"lane form: {c3.base.numWords} words, {c3.base.andRows.length} AND rows, {c3.base.mulRows.length} multiplication rows; {forms.length} port positions: {nw} words, {nc} constants, {forms.length - nw - nc} free values"
  unless c3.base.mulRows.all (fun r => [r.lhs, r.rhs, r.lo, r.hi].all fun l =>
      (Dsig.Compiler.SlabCall.bareWord? l).isSome) do
    throw "a multiplication row of the lane form is not on four words"
  unless laneOk plain atoms do throw "laneOk fails on the plain lane"
  unless vals.all (·.length == atoms) do throw "a run does not give every atom a value"
  if let some stem := stem then
    let (slbc, keep, fbytes) := PanZk.Zkvm.LaneBytes.lanesBytes c3 forms kept
    IO.FS.writeBinFile s!"{stem}.slbc" slbc
    IO.FS.writeBinFile s!"{stem}.keep" keep
    IO.FS.writeBinFile s!"{stem}.forms" fbytes
    let (plainSlbc, slrn) := laneBytes plain atoms
    IO.FS.writeBinFile s!"{stem}_plain.slbc" plainSlbc
    IO.FS.writeBinFile s!"{stem}.slrn" slrn
    IO.FS.writeBinFile s!"{stem}.lanes" (u64Bytes ([atoms, vals.length].map Nat.toUInt64 ++ vals.flatten))
    IO.println s!"wrote {stem}.slbc, .keep, .forms (the lane form), _plain.slbc, .slrn (withOne of the circuit and its definitions) and .lanes"

end SolanaLift.Path
