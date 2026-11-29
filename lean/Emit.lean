import PanZk.Compile.Recognize
import PanZk.Compile.PortMap
import PanZk.Pancake.Check

open PanZk.Pancake
open PanZk.Compile
open Dsig.Ir
open Dsig.Emit
open Dsig.Compiler.RegionDescriptor

/-! `panzk-emit [--check] OUTDIR FILE...`

For every `crep-eval` vector in the files whose program and initial state are in the compiled
fragment and whose crepLang evaluation ends normally, writes

* `OUTDIR/<name>.dsig.cbor`: the canonical dCBOR of `compileDescriptor`, which is dsig's
  `compileRegion` of the program's region;
* `OUTDIR/<name>.pin`: its pin, in hex;
* `OUTDIR/<name>.wit`: a header line with the row, gate, input-bit and output-bit counts, then
  the public column of `statementOf` and the committed columns of the honest witness, one
  column per line;
* `OUTDIR/<name>.ports`: for every input and output port word, the table, column and rows that
  hold its 64 bits in the public column (`PanZk.Compile.PortMap`).

With `--check` nothing is written: every file must already exist with exactly the bytes that
would be written, otherwise the exit code is `1`.

Every loop is unrolled to the initial clock, which is what `recognized_complete` needs. Vectors
outside the fragment, and vectors whose evaluation does not end normally, are reported and
skipped: for the latter `recognized_sound` says no witness exists.

The public column printed is the list `statementOf` reads, and the committed columns are the
lists dsig's `regionWitness` reads, so the file holds exactly the assignment that
`compile_complete` proves satisfying. -/

/-- The Rust loader's bound on descriptor bytes. -/
def maxDescriptorBytes : Nat := 1 <<< 20

def expWF (L : Layout) : FExp → Bool
  | .const _ => true
  | .var i => decide (i < L.nvars)
  | .load a => expWF L a
  | .op _ a b | .mul a b | .cmp _ a b => expWF L a && expWF L b
  | .shift _ a n => decide (n < 64) && expWF L a

def stmtWF (L : Layout) : FStmt → Bool
  | .skip => true
  | .assign i e => decide (i < L.nvars) && expWF L e
  | .store a v => expWF L a && expWF L v
  | .seq a b => stmtWF L a && stmtWF L b
  | .ite c t e => expWF L c && stmtWF L t && stmtWF L e
  | .while _ c b => expWF L c && stmtWF L b

def renderColumn (name : String) (values : List Nat) : String :=
  values.foldl (fun acc v => acc ++ " " ++ toString v) name

structure Artifact where
  name : String
  cbor : ByteArray
  pin : String
  witness : String
  ports : String
  gates : Nat
  logRows : Nat

def buildArtifact (name : String) (prog : Crep.Prog) (initial : CrepState)
    (expectedResult : Option CrepResult) (expectedFinal : CrepState) :
    Except String Artifact := do
  let bound := initial.clock
  let some p := FStmt.ofCrep bound prog | throw "program is outside the compiled fragment"
  let some (base, sIn) := MSt.ofCrep initial | throw "initial state is outside the compiled fragment"
  let L := layoutOf base sIn
  unless stmtWF L p do throw "program uses an undeclared variable or a shift of 64 or more"
  let (result, final) ← Crep.evaluate prog initial
  unless renderedCrepResult result == renderedCrepResult expectedResult do
    throw "evaluation result differs from the vector"
  unless Sexp.render (encodeCrepState final) == Sexp.render (encodeCrepState expectedFinal) do
    throw "final state differs from the vector"
  unless result.isNone do
    throw s!"evaluation ends with {renderedCrepResult result}: there is no statement to prove"
  let sOut := mexec L p true (accepted sIn)
  unless sOut.ok do throw "internal: the unrolled semantics rejects a normal evaluation"
  unless Sexp.render (encodeCrepState (sOut.toCrep initial base)) == Sexp.render (encodeCrepState final) do
    throw "internal: the unrolled semantics and crepLang disagree on the final state"
  let cost := compileCost L p
  if cost > 2 ^ 24 then throw s!"the program needs up to {cost} rows, over 2^24"
  let region := fragRegion L p
  let desc := compileDescriptor L p
  match validateDescriptor desc with
  | .error err => throw s!"descriptor schema error: {err}"
  | .ok () => pure ()
  unless Dcbor.WF (encodeDescriptor desc) do throw "descriptor is not canonical CBOR"
  let (cbor, pin) := descriptorCborBytesAndPin desc
  if cbor.size > maxDescriptorBytes then
    throw s!"descriptor has {cbor.size} bytes, over the loader's {maxDescriptorBytes}"
  let circuit := regionCircuit region
  let gates := circuit.gates.length
  let ins := inputWords L sIn
  -- The lists below are the ones `statementOf` and `regionWitness` are defined from.
  let pub := publicColumn region ins (encode L (accepted sOut))
  let columns := regionWitnessColumns region ins
  let witness := String.intercalate "\n"
    ([s!"rows {pub.length} gates {gates} inputs {64 * nPorts L} outputs {64 * nPorts L}",
      renderColumn "pub" pub] ++ columns.map (fun c => renderColumn c.1 c.2)) ++ "\n"
  -- One line per port word: direction, word index, what it is, table, column, and the rows of
  -- its 64 bits from bit 0. `statementOf_input` and `statementOf_output` prove the statement holds
  -- bit `b` of the word at these rows; `outputRowAt gates` is `outputRow region` by definition,
  -- with the gate count computed once.
  let portLine (dir : String) (row : Nat → Nat → Nat) (i : Nat) : String :=
    s!"{dir} {i} {portName L i} {portTable} {portColumn} " ++
      String.intercalate " " ((List.range 64).map (fun b => toString (row i b)))
  let ports := String.intercalate "\n"
    ((List.range (nPorts L)).map (portLine "in" inputRow) ++
      (List.range (nPorts L)).map (portLine "out" (outputRowAt gates (nPorts L)))) ++ "\n"
  return { name, cbor, pin, witness, ports, gates, logRows := rowsLog gates }

def fileName (name : String) : String :=
  name.map (fun ch => if ch.isAlphanum then ch else '_')

/-- Write `bytes` to `path`, or in check mode compare them with the file. Returns `false` on a
mismatch. -/
def emitFile (check : Bool) (path : System.FilePath) (bytes : ByteArray) : IO Bool := do
  if check then
    if !(← path.pathExists) then
      IO.eprintln s!"MISSING {path}"
      return false
    let onDisk ← IO.FS.readBinFile path
    if onDisk.data != bytes.data then
      IO.eprintln s!"DIFFERS {path}"
      return false
    return true
  else
    IO.FS.writeBinFile path bytes
    return true

def run (check : Bool) (outDir : String) (files : List String) : IO UInt32 := do
  unless check do IO.FS.createDirAll outDir
  let mut failed := false
  for path in files do
    let text ← IO.FS.readFile path
    match Sexp.parse text with
    | .error e =>
      failed := true
      IO.eprintln s!"FAIL {path}: {e}"
    | .ok forms =>
      for form in forms do
        match decodeVector form with
        | .ok (.crepEval name prog initial result final) =>
          match buildArtifact name prog initial result final with
          | .error e => IO.println s!"SKIP {name}: {e}"
          | .ok a =>
            let stem := (outDir : System.FilePath) / fileName a.name
            let ok1 ← emitFile check (stem.addExtension "dsig.cbor") a.cbor
            let ok2 ← emitFile check (stem.addExtension "pin") (a.pin ++ "\n").toUTF8
            let ok3 ← emitFile check (stem.addExtension "wit") a.witness.toUTF8
            let ok4 ← emitFile check (stem.addExtension "ports") a.ports.toUTF8
            if ok1 && ok2 && ok3 && ok4 then
              IO.println s!"OK {a.name}\tgates={a.gates}\tlog_rows={a.logRows}\tcbor_bytes={a.cbor.size}\tpin={a.pin}"
            else
              failed := true
        | .ok _ => pure ()
        | .error e =>
          failed := true
          IO.eprintln s!"FAIL {path}: {e}"
  return if failed then 1 else 0

def main (args : List String) : IO UInt32 := do
  match args with
  | "--check" :: outDir :: file :: files => run true outDir (file :: files)
  | outDir :: file :: files =>
    if outDir == "--check" then
      IO.eprintln "usage: panzk-emit [--check] OUTDIR FILE..."
      return 2
    else run false outDir (file :: files)
  | _ =>
    IO.eprintln "usage: panzk-emit [--check] OUTDIR FILE..."
    return 2
