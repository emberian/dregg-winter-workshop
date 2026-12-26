-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.Wire

open RvLift.Cfg

def main (args : List String) : IO UInt32 := do
  let [path, dir] := args | IO.eprintln "usage: rv-cfg-key PROGRAM.elf OUTDIR"; return 2
  let file ← IO.FS.readBinFile path
  let r ← match register file with
    | .ok r => pure r
    | .error err => IO.eprintln err; return 1
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir ++ "/cfg.key") r.key
  IO.FS.writeBinFile (dir ++ "/cfg.mosvk") r.mosvk
  IO.println s!"{r.book.blocks.size} superblocks and one fallback, {r.book.text.length} text rows"
  return 0
