import Dsig.Sheetpan.PinGate
import Dsig.Sheetpan.Target
import Dsig.Sheetpan.Fft
import Dsig.Sheetpan.Bs
import Dsig.Sheetpan.Chain
import Dsig.Sheetpan.HighDeg
import Dsig.Sheetpan.Work
import Dsig.Sheetpan.Blocks
import Dsig.Sheetpan.Leaf
import Dsig.Sheetpan.Carry
import Dsig.Sheetpan.Forest
import Dsig.Sheetpan.Claims
import Dsig.Sheetpan.Opening
import Dsig.Sheetpan.Successor
import Dsig.Sheetpan.Line
import Dsig.Sheetpan.MachineRing
import Dsig.Sheetpan.MachineScalar
import Dsig.Sheetpan.MachineMask
import Dsig.Sheetpan.MachinePcs
import Dsig.Sheetpan.MachinePaths
import Dsig.Sheetpan.Header
import Dsig.Sheetpan.Tape
import Dsig.Sheetpan.KeccakRows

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
  line "FFT_R_COEFFS_SLOT" Fft.rCoeffsOut ++ line "BS_IND_TARGET_SLOT" Bs.indTarget ++
  line "LINE_VARS" Line.vars ++ line "LINE_CAP" Line.cap ++ line "LINE_OLD" Line.old ++
  line "LINE_FRESH" Line.fresh ++ line "LINE_OUT" Line.out ++ line "LINE_QUOTIENT" Line.quot ++
  line "LINE_T" Line.chal ++ line "LINE_CORRECTION" Line.corr ++ line "LINE_WEIGHT" Line.weight ++
  line "LINE_ANSWER" Line.line ++ line "LINE_HORNER" Line.horner ++ line "LINE_CHUNK" Line.Bind.chunk

def outputs : List (String × ByteArray) :=
  [("pin_gate.spg", PinGate.template.bytes), ("target.spg", Target.template.bytes),
   ("fft.spg", Fft.template.bytes), ("chain4.spg", Chain.deg4.bytes),
   ("chain2.spg", Chain.deg2.bytes), ("chain3.spg", Chain.deg3.bytes),
   ("chain2l.spg", Chain.deg2l.bytes), ("chain_gruen.spg", Chain.gruen.bytes),
   ("chain3m.spg", Chain.deg3m.bytes), ("chain8.spg", HighDeg.deg8.bytes), ("chain9.spg", HighDeg.deg9.bytes),
   ("chain10.spg", HighDeg.deg10.bytes),
   ("work.spg", Work.template.bytes), ("work_base.spg", Work.Base.template.bytes),
   ("blocks.spg", Blocks.template.bytes), ("leaf.spg", Leaf.template.bytes),
   ("carry.spg", Carry.template.bytes), ("claims_head.spg", Claims.head.bytes),
   ("claims_tail.spg", Claims.tail.bytes),
   ("forest_head.spg", Forest.head.bytes), ("forest_fibers.spg", Forest.fibers.bytes),
   ("opening_rounds.spg", Opening.rounds.bytes),
   ("opening_boundary.spg", Successor.boundary.bytes), ("opening_reads.spg", Successor.reads.bytes),
   ("opening_finish.spg", Successor.finish.bytes),
   ("line.spg", Line.template.bytes), ("line_bind.spg", Line.Bind.template.bytes),
   ("line_answers.spg", Line.Answers.template.bytes), ("line_publish.spg", Line.Publish.template.bytes),
   ("line_merge.spg", Line.Merge.template.bytes), ("line_fixed.spg", Line.Fixed.template.bytes),
   ("machine_ring.spg", MachineRing.template.bytes),
   ("machine_scalar.spg", MachineScalar.template.bytes),
   ("machine_mask.spg", MachineMask.template.bytes),
   ("machine_pcs.spg", MachinePcs.template.bytes),
   ("machine_paths.spg", MachinePaths.template.bytes),
   ("header.spg", Header.template.bytes), ("chain_zero.spg", Chain.zero.bytes),
   ("tape_links.spg", Tape.links.bytes), ("tape_state.spg", Tape.state.bytes), ("tape_work.spg", Tape.work.bytes),
   ("keccak.spg", KeccakRows.template.bytes), ("keccak_ka.spg", KeccakRows.layerRowsA.bytes),
   ("keccak_kb.spg", KeccakRows.layerRowsB.bytes),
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
