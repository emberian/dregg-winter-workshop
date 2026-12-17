import Dsig.Infer.Emit
import Dsig.Infer.Cycle

/-! `infer-emit [--check] [WORKSPACE_ROOT]`

Writes `crates/dsig-hypergraph/descriptors/clear_infer_nano.dsig.cbor`
(`Dsig.Infer.inferBundle Cfg.nano`, with a known-answer session of two prompt tokens and three
sampled tokens) and prints its size, pin and census. With `--check` nothing is written: the file
on disk must be the bytes that would be emitted.

`infer-emit --cfg (nano|nano16|small|tiny) OUT [K N]` streams the model file of another stack to
`OUT` for measurement; it is not a pinned artifact. `infer-emit --census (nano|nano16|small|tiny)`
prints the size of one step's flat circuit without writing anything.

`infer-emit --cycle (nano|nano16|small|tiny) OUTDIR [--check]` writes the token step of the
recursive cycle (`Dsig.Infer.Cycle`): `OUTDIR/infer_<name>_step.slbc` and its ports file
`infer_<name>_step.ports`, with a known-answer session of two prompt tokens and three sampled
tokens. The pinned nano pair is under `panzk/crates/panzk-zkvm/descriptors`. With `--check`
nothing is written: the files on disk must be the bytes that would be emitted. -/

open Dsig.Infer

def nanoSeed : UInt64 := 0x57A91ED1

def cfgOf : String → Option Cfg
  | "nano" => some Cfg.nano
  | "nano16" => some { Cfg.nano with ctx := 16 }
  | "small" => some Cfg.small
  | "tiny" => some Cfg.tiny
  | _ => none

def refuse (b : Bundle) : IO Bool := do
  match b.failure with
  | some name =>
    IO.eprintln s!"infer-emit: {name} fails"
    for line in b.report do IO.eprintln line
    pure true
  | none => pure false

def main (args : List String) : IO UInt32 := do
  match args with
  | "--cfg" :: name :: out :: rest =>
    let some cfg := cfgOf name | IO.eprintln s!"infer-emit: no stack named {name}" *> pure 2
    let k := (rest.head?.bind String.toNat?).getD 2
    let n := ((rest.drop 1).head?.bind String.toNat?).getD 3
    let b := inferBundle cfg nanoSeed k n false
    if ← refuse b then return 1
    let h ← IO.FS.Handle.mk ⟨out⟩ .write
    let size ← IO.mkRef 0
    writeModel b fun chunk => do
      h.write chunk
      size.modify (· + chunk.size)
    IO.println s!"{out}\tcbor_bytes={← size.get}"
    for line in b.report do IO.println line
    return 0
  | "--cycle" :: name :: dir :: rest =>
    let some cfg := cfgOf name | IO.eprintln s!"infer-emit: no stack named {name}" *> pure 2
    let e := Dsig.Infer.Cycle.emitted cfg nanoSeed 2 3
    for line in e.report do IO.println line
    if let some (c, _) := e.checks.find? (!·.2) then
      IO.eprintln s!"infer-emit: {c} fails"
      return 1
    let files : List (String × ByteArray) :=
      [(s!"infer_{name}_step.slbc", e.slbc), (s!"infer_{name}_step.ports", e.ports)]
    for (file, bytes) in files do
      let path := System.FilePath.mk dir / file
      if rest.contains "--check" then
        let onDisk ← (some <$> IO.FS.readBinFile path) <|> pure none
        unless onDisk == some bytes do
          IO.eprintln s!"infer-emit: {path} is not the Lean-emitted artifact"
          return 1
      else
        IO.FS.writeBinFile path bytes
      IO.println s!"{file}\tbytes={bytes.size}"
    return 0
  | ["--census", name] =>
    match cfgOf name with
    | some cfg => IO.println (census cfg nanoSeed) *> pure 0
    | none => IO.eprintln s!"infer-emit: no stack named {name}" *> pure 2
  | _ =>
    let check := args.contains "--check"
    let root : System.FilePath ← match args.filter (· != "--check") with
      | r :: _ => pure ⟨r⟩
      | [] => do if ← (System.FilePath.mk "lakefile.toml").pathExists then pure ".." else pure "."
    unless ← (root / "crates" / "dsig-hypergraph").isDir do
      IO.eprintln s!"infer-emit: {root} is not the workspace root (no crates/dsig-hypergraph)"
      return 2
    let path := root / "crates" / "dsig-hypergraph" / "descriptors" / "clear_infer_nano.dsig.cbor"
    let b := inferBundle Cfg.nano nanoSeed 2 3 true
    if ← refuse b then return 1
    let (bytes, pin) ← bundleBytes b
    if check then
      let onDisk ← (some <$> IO.FS.readBinFile path) <|> pure none
      unless onDisk == some bytes do
        IO.eprintln s!"infer-emit: {path} is not the Lean-emitted artifact"
        return 1
    else
      IO.FS.writeBinFile path bytes
    IO.println s!"clear_infer_nano.dsig.cbor\tcbor_bytes={bytes.size}\tcbor_pin={pin}"
    for line in b.report do IO.println line
    return 0
