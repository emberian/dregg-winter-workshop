import Dsig.Emit.Relations

open Dsig.Ir
open Dsig.Emit

private def resolveOutDir (args : List String) : IO System.FilePath := do
  match args with
  | dir :: _ => pure ⟨dir⟩
  | [] =>
    if ← (System.FilePath.mk "lakefile.toml").pathExists then
      pure ⟨"../descriptors"⟩
    else
      pure ⟨"descriptors"⟩

def main (args : List String) : IO UInt32 := do
  let outDir ← resolveOutDir args
  IO.FS.createDirAll outDir
  for (name, desc) in allEmittedDescriptors do
    match validateDescriptor desc with
    | .error err =>
      IO.eprintln s!"dsig-emit: schema error in {name}: {err}"
      return 1
    | .ok () => pure ()
    let cbor := encodeDescriptor desc
    unless Dcbor.WF cbor do
      IO.eprintln s!"dsig-emit: non-canonical CBOR in {name}"
      return 1
    let wireBytes := encodeDescriptorBytes desc
    unless decodeDescriptorBytes wireBytes == some desc do
      IO.eprintln s!"dsig-emit: wire decode roundtrip failed in {name}"
      return 1
    let (cborBytes, cborPin) := descriptorCborBytesAndPin desc
    if cborBytes.size > maxCanonBytes then
      IO.eprintln s!"dsig-emit: descriptor {name} exceeds size limit"
      return 1
    IO.FS.writeBinFile (outDir / s!"{name}.dsig.cbor") cborBytes
    IO.println s!"{name}\tcbor_bytes={cborBytes.size}\tcbor_pin={cborPin}"
  return 0
