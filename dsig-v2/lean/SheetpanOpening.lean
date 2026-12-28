import Dsig.Sheetpan.Fibers
import Dsig.Sheetpan.Route
import Dsig.Sheetpan.Paths
import Dsig.Sheetpan.Leaves
import Dsig.Sheetpan.FinalValue
import Dsig.Sheetpan.Weight
import Dsig.Sheetpan.Sigma
import Dsig.Sheetpan.RingCoeffs
import Dsig.Sheetpan.Pool

/-!
Emit the templates of the opening a cycle key verifies in circuit, which
`dsig-sheetpan/src/transition/wrap/pieces.rs` loads.

    lake exe sheetpan-opening <dir>           write them into <dir>
    lake exe sheetpan-opening --check <dir>   exit 1 unless <dir> holds exactly these bytes

`<dir>` is `dsig-v2/crates/dsig-sheetpan/descriptors`.
-/

open Dsig.Sheetpan

def outputs : List (String × ByteArray) :=
  [("fiber_points.spg", Fibers.points.bytes), ("fiber_folds.spg", Fibers.folds.bytes),
   ("fiber_select.spg", Fibers.select.bytes), ("opening_route.spg", Route.route.bytes),
   ("opening_paths_one.spg", (Paths.paths 1).bytes), ("opening_paths_all.spg", (Paths.paths 3).bytes),
   ("opening_leaves_one.spg", (Leaves.leaves 1).bytes), ("opening_leaves_all.spg", (Leaves.leaves 3).bytes),
   ("opening_final_value.spg", FinalValue.value.bytes), ("opening_weight.spg", Weight.weight.bytes),
   ("opening_sigma.spg", Sigma.sigma.bytes), ("opening_ring_coeffs.spg", RingCoeffs.coefficients.bytes),
   ("pool_head.spg", Pool.head.bytes), ("pool_last.spg", Pool.last.bytes), ("pool_weight.spg", Pool.weightIn.bytes),
   ("pool_fibers.spg", Pool.fibers.bytes)]

def main (args : List String) : IO UInt32 := do
  match args with
  | [dir] =>
    for (name, bytes) in outputs do
      IO.FS.writeBinFile (System.FilePath.mk dir / name) bytes
    return 0
  | ["--check", dir] =>
    let mut ok := true
    for (name, bytes) in outputs do
      let path := System.FilePath.mk dir / name
      let found ← (some <$> IO.FS.readBinFile path).catchExceptions fun _ => pure none
      if found != some bytes then
        IO.eprintln s!"{path} differs from the emission"
        ok := false
    return if ok then 0 else 1
  | _ =>
    IO.eprintln "usage: sheetpan-opening [--check] <dir>"
    return 2
