import PanZk.Compile.Artifact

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
        | .ok (.panToCrep name _ _) => IO.println s!"SKIP {name}: a translation vector, not a run"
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
