import Dsig.Sidecar.Ed25519

/-! `lake exe sidecar-emit [dir]`: writes the prime-field sidecar circuits (`.qcir`, format in
`Dsig.Sidecar.QuadCircuit`) that `dsig-v2/crates/dsig-circle-p256` loads, by default into
`../crates/dsig-circle-p256/circuits`. Each circuit's length and FNV-1a digest are pinned by
`#guard`s next to its definition. -/

open Dsig.Sidecar

def artifacts : List (String × ByteArray) :=
  [("ed25519.qcir", Ed25519.artifact)]

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "../crates/dsig-circle-p256/circuits"
  IO.FS.createDirAll dir
  for (name, bytes) in artifacts do
    IO.FS.writeBinFile (dir ++ "/" ++ name) bytes
    IO.println s!"{name} {bytes.size} fnv1a64 {fnv1a64 bytes}"
  return 0
