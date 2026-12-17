import Dsig.Sidecar.Ed25519Witness

/-! `lake exe sidecar-emit [dir]`: writes the prime-field sidecar circuits (`.qcir`, format in
`Dsig.Sidecar.QuadCircuit`) that `dsig-v2/crates/dsig-circle-p256` loads, by default into
`../crates/dsig-circle-p256/circuits`. Each circuit's length and FNV-1a digest are pinned by
`#guard`s next to its definition. `ed25519_tv1.wit` is the input vector of RFC 8032's first test
vector (3343 field elements, 32 little-endian bytes each), on which the circuit holds;
`ed25519_vectors.wit` the input vectors of that test, a Solana mainnet transaction signature and
RFC 8032 `TEST SHA(abc)`, one after another. -/

open Dsig.Sidecar

def artifacts : List (String × ByteArray) :=
  [("ed25519.qcir", Ed25519.artifact)] ++
    (Ed25519.Witness.tv1.map fun a => [("ed25519_tv1.wit", Ed25519.Witness.encodeWitness a)]).getD [] ++
    (Ed25519.Witness.vectors.map fun vs =>
      [("ed25519_vectors.wit", vs.foldl (fun b a => b ++ Ed25519.Witness.encodeWitness a) ByteArray.empty)]).getD []

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "../crates/dsig-circle-p256/circuits"
  IO.FS.createDirAll dir
  for (name, bytes) in artifacts do
    IO.FS.writeBinFile (dir ++ "/" ++ name) bytes
    IO.println s!"{name} {bytes.size} fnv1a64 {fnv1a64 bytes}"
  return 0
