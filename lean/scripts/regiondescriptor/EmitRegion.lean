import Dsig.Compiler.RegionDescriptor.Compile
import Dsig.Emit.DcborEmit

/-! Writes the word descriptor of three one-operation regions, `prim .mul`, `prim .add` and
`prim .xor`, with the honest witness of one input pair, for the prove/verify timing example of
`dsig-piop` (`examples/region_word.rs`).

Usage: `lake env lean --run scripts/regiondescriptor/EmitRegion.lean <dir>` from `lean/`. For each
region `<name>` it writes `<dir>/<name>.dsig.cbor` and `<dir>/<name>.cols`: a line `pin <hex>`,
then one line `p w <column> <v0>,<v1>,…` per public column and one line
`c <table> <column> <v0>,<v1>,…` per committed column of `regionWitnessColumns`. It prints the
row count of each table, the number of committed columns and the descriptor's size in bytes. -/

open Dsig.Compiler.RegionDescriptor Dsig.Compiler.PanCatenaWeld Dsig.Ir Dsig.Emit

def colLine (tag t col : String) (vs : List Nat) : String :=
  s!"{tag} {t} {col} " ++ ",".intercalate (vs.map toString)

def emitOne (dir name : String) (r : Region 2 1) (ins : Fin 2 → Nat) : IO Unit := do
  let d := compileRegion r
  let (bytes, pin) := descriptorCborBytesAndPin d
  IO.FS.writeBinFile s!"{dir}/{name}.dsig.cbor" bytes
  let pubs := publicColumns r ins (r.eval ins)
  let cols := regionWitnessColumns r ins
  let lines := s!"pin {pin}" :: (pubs.map fun p => colLine "p" "w" p.1 p.2) ++
    (cols.map fun c => colLine "c" c.1 c.2.1 c.2.2)
  IO.FS.writeFile s!"{dir}/{name}.cols" ("\n".intercalate lines ++ "\n")
  let tables := d.tables.map fun t => s!"{t.name}:{1 <<< t.logRows}"
  IO.println s!"{name}: tables {" ".intercalate tables} committed {cols.length} cbor_bytes {bytes.size} pin {pin}"

def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  IO.FS.createDirAll dir
  let ins : Fin 2 → Nat := fun i => if i.val = 0 then 0x0123456789abcdef else 0xfedcba9876543210
  emitOne dir "mul" (.prim .mul) ins
  emitOne dir "add" (.prim .add) ins
  emitOne dir "xor" (.prim .xor) ins
