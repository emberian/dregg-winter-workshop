import PanZk.Compile.Recognize
import PanZk.Compile.PortMap
import PanZk.Compile.PanCorrect
import PanZk.Compile.ProcCheck
import PanZk.Pancake.Check

open PanZk.Pancake
open PanZk.Compile
open Dsig.Ir
open Dsig.Emit
open Dsig.Compiler.RegionDescriptor
open Dsig.Compiler.PanCatenaWeld (Region)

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

/-- Descriptor, pin, witness and port map for a word region run on `ins` to `outs`. `portName`
names port word `i`. -/
def regionArtifact {n : Nat} (name : String) (region : Region n n) (ins outs : Fin n → Nat)
    (portName : Nat → String) : Except String Artifact := do
  let cost := regionCost region
  if cost > 2 ^ 24 then throw s!"the program needs up to {cost} rows, over 2^24"
  let desc := compileRegion region
  match validateDescriptor desc with
  | .error err => throw s!"descriptor schema error: {err}"
  | .ok () => pure ()
  unless Dcbor.WF (encodeDescriptor desc) do throw "descriptor is not canonical CBOR"
  let (cbor, pin) := descriptorCborBytesAndPin desc
  if cbor.size > maxDescriptorBytes then
    throw s!"descriptor has {cbor.size} bytes, over the loader's {maxDescriptorBytes}"
  let gates := (regionCircuit region).gates.length
  -- The lists below are the ones `regionStatement` and `regionWitness` are defined from.
  let pub := publicColumn region ins outs
  let columns := regionWitnessColumns region ins
  let witness := String.intercalate "\n"
    ([s!"rows {pub.length} gates {gates} inputs {64 * n} outputs {64 * n}",
      renderColumn "pub" pub] ++ columns.map (fun c => renderColumn c.1 c.2)) ++ "\n"
  -- One line per port word: direction, word index, what it is, table, column, and the rows of
  -- its 64 bits from bit 0. `statementOf_input` and `statementOf_output` prove the statement holds
  -- bit `b` of the word at these rows; `outputRowAt gates` is `outputRow region` by definition,
  -- with the gate count computed once.
  let portLine (dir : String) (row : Nat → Nat → Nat) (i : Nat) : String :=
    s!"{dir} {i} {portName i} {portTable} {portColumn} " ++
      String.intercalate " " ((List.range 64).map (fun b => toString (row i b)))
  let ports := String.intercalate "\n"
    ((List.range n).map (portLine "in" inputRow) ++
      (List.range n).map (portLine "out" (outputRowAt gates n))) ++ "\n"
  return { name, cbor, pin, witness, ports, gates, logRows := rowsLog gates }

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
  regionArtifact name (fragRegion L p) (inputWords L sIn) (encode L (accepted sOut)) (portName L)


/-- Port names of an entry region: the state ports, then the returned word and its flags. -/
def portNameP (L : Layout) (i : Nat) : String :=
  if i < nPorts L then portName L i
  else match i - nPorts L with
    | 0 => "ret"
    | 1 => "rv"
    | 2 => "brk"
    | _ => "cnt"

/-- A `pan-eval` vector `Call none f []` on a parameterless `f`: the statement `pan_sound` and
`pan_complete` are about. The input state has every variable slot `0`, the vector's memory and
clock, and `ok` set; the output state is `execEntry` of it, which the emitter compares with the
panLang result and final memory. -/
def buildPanArtifact (name : String) (prog : Pan.Prog) (initial : PanState)
    (expectedResult : Option PanResult) (expectedFinal : PanState) : Except String Artifact := do
  let .Call none start [] := prog | throw "not a call of a parameterless entry function"
  unless initial.locals.isEmpty do throw "the entry call must start with no locals"
  let bound := initial.clock
  if bound ≥ 2 ^ 64 then throw "clock is not a word"
  let some body := Proc.panEntry initial.code start bound
    | throw "entry function is not parameterless or is outside the compiled fragment"
  let some (base, m) := MSt.ofCrep (Proc.crepOf initial initial.code)
    | throw "memory is not word cells at consecutive word addresses"
  let L : Layout := ⟨body.slots, m.mem.length, base⟩
  unless body.wfB L [] do throw "body reads an undeclared slot or shifts by 64 or more"
  let sIn : Proc.St := ⟨{ m with vars := List.replicate body.slots 0 }, false, 0, false, false⟩
  let (result, final) ← Pan.evaluate prog initial
  unless renderedPanResult result == renderedPanResult expectedResult do
    throw "evaluation result differs from the vector"
  unless Sexp.render (encodePanState final) == Sexp.render (encodePanState expectedFinal) do
    throw "final state differs from the vector"
  let sOut := Proc.execEntry L body sIn
  unless sOut.m.ok do throw s!"the entry call does not return ({renderedPanResult result})"
  match result with
  | some (.Return v) =>
    unless (Pan.flatten v).head? == some (.Word sOut.rv) do
      throw "internal: the unrolled semantics and panLang disagree on the returned word"
  | _ => throw s!"panLang ends with {renderedPanResult result}: there is no statement to prove"
  unless final.memory == memFrom base sOut.m.mem do
    throw "internal: the unrolled semantics and panLang disagree on the final memory"
  regionArtifact name (Proc.entryRegion L body) (Proc.encodeP L sIn) (Proc.encodeP L sOut)
    (portNameP L)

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

/-- Write one artifact's four files, or report why the vector was skipped. Returns `false` when
a file is missing or differs in check mode. -/
def emitOne (check : Bool) (outDir : String) (name : String) (art : Except String Artifact) :
    IO Bool := do
  match art with
  | .error e =>
    IO.println s!"SKIP {name}: {e}"
    return true
  | .ok a =>
    let stem := (outDir : System.FilePath) / fileName a.name
    let ok1 ← emitFile check (stem.addExtension "dsig.cbor") a.cbor
    let ok2 ← emitFile check (stem.addExtension "pin") (a.pin ++ "\n").toUTF8
    let ok3 ← emitFile check (stem.addExtension "wit") a.witness.toUTF8
    let ok4 ← emitFile check (stem.addExtension "ports") a.ports.toUTF8
    if ok1 && ok2 && ok3 && ok4 then
      IO.println s!"OK {a.name}\tgates={a.gates}\tlog_rows={a.logRows}\tcbor_bytes={a.cbor.size}\tpin={a.pin}"
    return ok1 && ok2 && ok3 && ok4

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
          unless ← emitOne check outDir name (buildArtifact name prog initial result final) do
            failed := true
        | .ok (.panEval name prog initial result final) =>
          unless ← emitOne check outDir name (buildPanArtifact name prog initial result final) do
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
