import Dsig.Hypergraph.Artifacts

/-! `hg-emit [--check] [WORKSPACE_ROOT]`

Writes the Lean-emitted circuits of `crates/dsig-hypergraph` (`Dsig.Hypergraph.hgArtifacts`, the
same files `dsig-emit` writes for this crate) and prints each bundle's size and pin. With
`--check` nothing is written: the files on disk must be byte-identical to what would be emitted,
otherwise the exit code is `1`. -/

open Dsig.Hypergraph

private def resolveRoot : List String → IO System.FilePath
  | root :: _ => pure ⟨root⟩
  | [] => do
    if ← (System.FilePath.mk "lakefile.toml").pathExists then pure ".." else pure "."

def main (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  let root ← resolveRoot (args.filter (· != "--check"))
  unless ← (root / "crates" / "dsig-hypergraph").isDir do
    IO.eprintln s!"hg-emit: {root} is not the workspace root (no crates/dsig-hypergraph)"
    return 2
  match hgArtifacts (root / "crates" / "dsig-hypergraph") with
  | .error err =>
    IO.eprintln s!"hg-emit: {err}"
    return 1
  | .ok (files, report) =>
    if check then
      let mut stale := false
      for (path, bytes) in files do
        let onDisk ← (some <$> IO.FS.readBinFile path) <|> pure none
        unless onDisk == some bytes do
          IO.eprintln s!"hg-emit: {path} is not the Lean-emitted artifact"
          stale := true
      if stale then return 1
    else
      for (path, bytes) in files do
        if let some dir := path.parent then IO.FS.createDirAll dir
        IO.FS.writeBinFile path bytes
    for line in report do
      IO.println line
    return 0
