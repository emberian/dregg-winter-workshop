import Dsig.Sheetpan.PinGate
import Dsig.Sheetpan.Target
import Dsig.Sheetpan.Fft
import Dsig.Sheetpan.Bs
import Dsig.Sheetpan.Chain
import Dsig.Sheetpan.Work
import Dsig.Sheetpan.Blocks
import Dsig.Sheetpan.Leaf
import Dsig.Sheetpan.Forest

/-!
Emit the templates of `Dsig.Sheetpan` that `dsig-sheetpan` loads, and the
layout constants its callers need at compile time.

    lake exe sheetpan-pieces <dir>           write them into <dir>
    lake exe sheetpan-pieces --check <dir>   exit 1 unless <dir> holds exactly these bytes

`<dir>` is `dsig-v2/crates/dsig-sheetpan/descriptors`.
-/

open Dsig.Sheetpan

def consts : String :=
  let line (name : String) (value : Nat) := s!"pub const {name}: usize = {value};\n"
  "// Emitted by `lake exe sheetpan-pieces` from dsig-v2/lean/Dsig/Sheetpan. Do not edit.\n" ++
  line "PIN_VARS" PinGate.vars ++ line "PIN_STATIC" PinGate.static ++ line "PIN_TOTAL" PinGate.total ++
  line "TARGET_BASE" Target.base ++ line "TARGET_MAX_TRIPLES" Target.maxTriples ++
  line "FFT_CW_SLOT" Fft.cwOut ++ line "FFT_COEFFS_SLOT" Fft.coeffsOut ++ line "FFT_R0_SLOT" Fft.r0Out ++
  line "FFT_R_COEFFS_SLOT" Fft.rCoeffsOut ++ line "BS_IND_TARGET_SLOT" Bs.indTarget

def outputs : List (String × ByteArray) :=
  [("pin_gate.spg", PinGate.template.bytes), ("target.spg", Target.template.bytes),
   ("fft.spg", Fft.template.bytes), ("bs.spg", Bs.template.bytes), ("chain4.spg", Chain.deg4.bytes),
   ("chain2.spg", Chain.deg2.bytes), ("chain3.spg", Chain.deg3.bytes),
   ("work.spg", Work.template.bytes), ("work_base.spg", Work.Base.template.bytes),
   ("blocks.spg", Blocks.template.bytes), ("leaf.spg", Leaf.template.bytes),
   ("forest_head.spg", Forest.head.bytes), ("forest_fibers.spg", Forest.fibers.bytes),
   ("sheetpan_pieces.rs", consts.toUTF8)]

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
    IO.eprintln "usage: sheetpan-pieces [--check] <dir>"
    return 2
