import Dsig.Horn.HeapDescriptor
import Dsig.Emit.DcborEmit

/-! Writes the linear-Horn fixtures the Rust tests prove (`crates/dsig-certs/tests/linear_horn.rs`):

`lake env lean --run scripts/LinearFixtures.lean <repo root>`

For each fixture: the descriptor `<name>.dsig.cbor` of the circuit the soundness theorem names
(`compileLinearDescriptor heapCircuit`, `compileLinearDescriptor cycleCircuit`, and the latter
without its birth bounds, which is not a certificate), the manifest `<name>.lprog`, and
`<name>.pins` (descriptor pin, manifest pin). `horn_linear_heap_safe.facts` lists the EDB, initial
and final facts Lean computes for `safeProg` (`progEdb`, `enc safeStart`, `enc safeEnd`), which the
Rust test compares with its own encoding. -/

open Dsig.Ir Dsig.Emit Dsig.Horn.Linear Dsig.Horn.Heap

def artifact (name : String) (desc : CanonicalDescriptor) : Except String (ByteArray × String) := do
  match validateDescriptor desc with
  | .error err => throw s!"schema error in {name}: {err}"
  | .ok () => pure ()
  unless Dcbor.WF (encodeDescriptor desc) do throw s!"non-canonical CBOR in {name}"
  unless decodeDescriptorBytes (encodeDescriptorBytes desc) == some desc do
    throw s!"wire decode roundtrip failed in {name}"
  let (bytes, pin) := descriptorCborBytesAndPin desc
  if bytes.size > maxCanonBytes then throw s!"descriptor {name} exceeds size limit"
  pure (bytes, pin)

def fixtures : List (String × LinearCircuit × CanonicalDescriptor) :=
  [("horn_linear_heap", heapCircuit, compileLinearDescriptor heapCircuit),
   ("horn_linear_cycle", cycleCircuit, compileLinearDescriptor cycleCircuit),
   -- not a certificate: balance without births
   ("horn_linear_cycle_without_births", cycleCircuit, noBirths (compileLinearDescriptor cycleCircuit))]

def factLine (kind : String) (f : Dsig.Datalog.Positive.Fact) : String :=
  " ".intercalate (kind :: toString f.1 :: f.2.map toString)

def main (args : List String) : IO UInt32 := do
  let root : System.FilePath := args.headD ".."
  let dir := root / "crates" / "dsig-certs" / "tests" / "kat"
  for (name, circuit, desc) in fixtures do
    unless circuit.wf do
      IO.eprintln s!"{name}: circuit is not well formed"; return 1
    match artifact name desc with
    | .error e => IO.eprintln e; return 1
    | .ok (bytes, pin) =>
      IO.FS.writeBinFile (dir / s!"{name}.dsig.cbor") bytes
      IO.FS.writeFile (dir / s!"{name}.lprog") (linearManifest circuit)
      IO.FS.writeFile (dir / s!"{name}.pins") s!"{pin} {linearManifestPin circuit}\n"
      IO.println s!"{name}\tcbor_bytes={bytes.size}\tcbor_pin={pin}\tmanifest_pin={linearManifestPin circuit}"
  let facts := (progEdb safeProg).map (factLine "edb") ++ (enc safeStart).map (factLine "init") ++
    (enc safeEnd).map (factLine "final")
  IO.FS.writeFile (dir / "horn_linear_heap_safe.facts") ("\n".intercalate facts ++ "\n")
  return 0
