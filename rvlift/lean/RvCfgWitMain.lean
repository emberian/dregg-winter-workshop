-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.Wire

open RvLift.Cfg

def main (args : List String) : IO UInt32 := do
  let [path, keyDir, src, dir] := args
    | IO.eprintln "usage: rv-cfg-wit PROGRAM.elf KEYDIR INPUT|- OUTDIR"; return 2
  let file ← IO.FS.readBinFile path
  let r ← match register file with
    | .ok r => pure r
    | .error err => IO.eprintln err; return 1
  let k ← IO.FS.readBinFile (keyDir ++ "/cfg.key")
  let m ← IO.FS.readBinFile (keyDir ++ "/cfg.mosvk")
  unless k == r.key && m == r.mosvk do
    IO.eprintln "registered key does not match this ELF"
    return 1
  let input ← if src == "-" then pure ByteArray.empty else IO.FS.readBinFile src
  let (wit, output) ← match proveInput r input with
    | .ok x => pure x
    | .error err => IO.eprintln err; return 1
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir ++ "/witness.bin") wit
  IO.FS.writeBinFile (dir ++ "/output.bin") output
  return 0
