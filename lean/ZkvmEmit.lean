import PanZk.Zkvm.Slice
import PanZk.Zkvm.BinaryCircuit
import PanZk.Zkvm.GatesXorAnd
import PanZk.Compile.Recognize
import PanZk.Pancake.Codec

open PanZk.Pancake PanZk.Compile PanZk.Zkvm PanZk.Zkvm.BinaryCircuit
open Dsig.Compiler.RegionDescriptor

/-! `panzk-zkvm-emit`

* `panzk-zkvm-emit program [K]`: print the externalized slice for a payload of `K` words
  (default `4`, 32 bytes) as a crepLang program, in the S-expression syntax of `spec/FORMAT.md`. `crates/panzk-zkvm/sha-msg.py` wraps it in a
  `crep-eval` vector with the states of one run, and `panzk-emit` compiles that vector.
* `panzk-zkvm-emit gates VECTOR`: print the binary gate table of the vector's program, the
  `rows` of `regionGatesBit (fragRegion L p)` for the program `p` and layout `L` that `panzk-emit`
  recognizes in the same vector. The first line is `gates N inputs I outputs O`; then one line
  per gate, `live c0 c1x c1y c2 opx opy` with bits as `0`/`1`. This table is what
  `binary_region_sound` speaks about and what `crates/dsig-spine` checks.
* `panzk-zkvm-emit xorand VECTOR`: the same table lowered to XOR-AND rows,
  `PanZk.Zkvm.GatesXorAnd.lower`, in the text of `PanZk.Zkvm.XorAnd.renderCircuit`; what
  `binary_compile_sound_xorand` speaks about and what `crates/panzk-xorand` checks. -/

def bitStr (b : Bool) : String := if b then "1" else "0"

def renderRow (g : GateRow) : String :=
  s!"{bitStr g.live} {bitStr g.c0} {bitStr g.c1x} {bitStr g.c1y} {bitStr g.c2} {g.opx} {g.opy}"

def gateRowsOf (text : String) : Except String (List GateRow × Nat) := do
  let forms ← (Sexp.parse text).mapError toString
  let [form] := forms | throw "expected exactly one vector"
  match decodeVector form with
  | .error e => throw (toString e)
  | .ok (.crepEval _ prog initial _ _) =>
    let some p := FStmt.ofCrep initial.clock prog | throw "program is outside the compiled fragment"
    let some (base, sIn) := MSt.ofCrep initial | throw "initial state is outside the compiled fragment"
    let L := layoutOf base sIn
    return (rows (regionGatesBit (fragRegion L p)), 64 * nPorts L)
  | .ok _ => throw "expected a crep-eval vector"

def gatesOf (text : String) : Except String String := do
  let forms ← (Sexp.parse text).mapError toString
  let [form] := forms | throw "expected exactly one vector"
  match decodeVector form with
  | .error e => throw (toString e)
  | .ok (.crepEval _ prog initial _ _) =>
    let some p := FStmt.ofCrep initial.clock prog | throw "program is outside the compiled fragment"
    let some (base, sIn) := MSt.ofCrep initial | throw "initial state is outside the compiled fragment"
    let L := layoutOf base sIn
    let gs := regionGatesBit (fragRegion L p)
    let header := s!"gates {gs.length} inputs {64 * nPorts L} outputs {64 * nPorts L}"
    return String.intercalate "\n" (header :: (rows gs).map renderRow) ++ "\n"
  | .ok _ => throw "expected a crep-eval vector"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["program"] =>
    IO.println (Sexp.render (Crep.encodeProg sliceExt.toCrep))
    return 0
  | ["program", k] =>
    match k.toNat? with
    | some k =>
      IO.println (Sexp.render (Crep.encodeProg (externalize (sliceK k)).toCrep))
      return 0
    | none => IO.eprintln "K must be a natural number"; return 2
  | ["xorand", path] =>
    match gateRowsOf (← IO.FS.readFile path) with
    | .ok (rs, inputs) =>
      IO.print (PanZk.Zkvm.XorAnd.renderCircuit (PanZk.Zkvm.GatesXorAnd.lower rs inputs)); return 0
    | .error e => IO.eprintln e; return 1
  | ["gates", path] =>
    match gatesOf (← IO.FS.readFile path) with
    | .ok s => IO.print s; return 0
    | .error e => IO.eprintln e; return 1
  | _ =>
    IO.eprintln "usage: panzk-zkvm-emit program [K] | panzk-zkvm-emit gates VECTOR | panzk-zkvm-emit xorand VECTOR"
    return 2
