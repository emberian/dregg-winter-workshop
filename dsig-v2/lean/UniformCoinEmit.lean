-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.UniformCoinProgram

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: uniform-coin-emit <output directory>")
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir ++ "/uniform_coin.bin") Dsig.Crypto.UniformCoinChecks.program
