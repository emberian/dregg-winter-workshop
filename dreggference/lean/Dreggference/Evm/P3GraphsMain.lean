-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3S03Forms
import Dreggference.Evm.P3OrdinaryTape
import Dreggference.Evm.P3ExitForms

/-- Write the files `dreggference-p3` includes, from the definitions the
library build compares them with: `lake exe emit-p3-graphs Dreggference/Evm`.
`ExitP.json` carries the schedule entries of `ExitPOrdinary.json` from the
same directory. -/
def main : List String → IO Unit
  | [dir] => do
    let dir := System.FilePath.mk dir
    IO.FS.writeBinFile (dir / "P3S03Graph.bin") Dreggference.Evm.P3S03Graph.encode
    IO.FS.writeBinFile (dir / "P3S03Forms.keccak") Dreggference.Evm.P3S03Forms.digest
    IO.FS.writeFile (dir / "P3S03Ordinary.json") Dreggference.Evm.P3OrdinaryTape.json
    let schedule ← IO.FS.readFile (dir / "ExitPOrdinary.json")
    IO.FS.writeFile (dir / "ExitP.json") (Dreggference.Evm.P3ExitGraph.json schedule)
    IO.FS.writeBinFile (dir / "ExitPForms.keccak") Dreggference.Evm.P3ExitForms.digest
  | _ => throw (IO.userError "expected the output directory")
