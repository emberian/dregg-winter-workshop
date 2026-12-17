import PanZk.Solana.FoldJoinBlocks
import PanZk.Solana.FoldStepBlocks

/-!
`solana-fold-blocks OUT_DIR`: the fold's Step and Join programs with their hash compressions as
one uniform block each (`FoldStep.stepBlocked`, `FoldJoin.joinBlocked`), as `SLBC` with a word map.

For each program `p` it writes `solana_fold_<p>.slbc` and `solana_fold_<p>.from`: one
little-endian `u32` per word `k` of the blocked circuit, the word of the program written out whose
value word `k` takes (`0xFFFFFFFF` for a word nothing reads). A satisfying witness `w` of the
program written out, read through this map, satisfies the blocked circuit: the map is the witness
of `stepBlocked_complete` (`w (portSrc pairs (stepLayout.unplace k))`) and `joinBlocked_complete`
(`w (unplace k)`). It refuses to write when a pass's check fails.
-/

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall

def u32s (xs : Array Nat) : ByteArray :=
  xs.foldl pushU32LE (ByteArray.emptyWithCapacity (4 * xs.size))

def none32 : Nat := 0xFFFFFFFF

def report (name : String) (old new : Circuit) (oldBytes newBytes : Nat) : IO Unit :=
  IO.println s!"{name}: {old.base.numWords} words, {old.base.andRows.length} rows, {oldBytes} bytes -> \
    {new.base.numWords} words, {new.base.andRows.length} flat rows + \
    {new.base.blocks.map fun b => (b.count, b.templateAndRows.length)} (count, template rows), {newBytes} bytes"

def emit (dir : System.FilePath) (name : String) (old : Circuit) (new : Option Circuit)
    (src : Nat → Nat) : IO Unit := do
  let some c := new | throw (IO.userError s!"{name}: a pass refused the circuit")
  let bytes := encodeSlabCircuitSlbc c.base
  IO.FS.writeBinFile (dir / s!"solana_fold_{name}.slbc") bytes
  let n := old.base.numWords
  let from_ := (Array.range c.base.numWords).map fun k => let i := src k; if i < n then i else none32
  IO.FS.writeBinFile (dir / s!"solana_fold_{name}.from") (u32s from_)
  report name old c (encodeSlabCircuitSlbc old.base).size bytes.size

def main (args : List String) : IO UInt32 := do
  let [dir] := args | IO.eprintln "usage: solana-fold-blocks OUT_DIR"; return 2
  let dir : System.FilePath := dir
  IO.FS.createDirAll dir
  emit dir "step" PanZk.Solana.FoldStep.stepSlab PanZk.Solana.FoldStep.stepBlocked
    fun k => portSrc PanZk.Solana.FoldStep.pairs (PanZk.Solana.FoldStep.stepLayout.unplace k)
  emit dir "join" PanZk.Solana.FoldJoin.joinSlab PanZk.Solana.FoldJoin.joinBlocked
    PanZk.Solana.FoldJoin.unplace
  return 0
