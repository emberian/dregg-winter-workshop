-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3S03Forms

/-- Write the files `dreggference-p3` includes, from the definitions the
library build compares them with:
`lake env lean --run EmitP3Graphs.lean Dreggference/Evm`. -/
def main : List String → IO Unit
  | [dir] => do
    let dir := System.FilePath.mk dir
    IO.FS.writeBinFile (dir / "P3S03Graph.bin") Dreggference.Evm.P3S03Graph.encode
    IO.FS.writeBinFile (dir / "P3S03Forms.keccak") Dreggference.Evm.P3S03Forms.digest
  | _ => throw (IO.userError "expected the output directory")
