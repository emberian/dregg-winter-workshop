-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.ToprfShareCircuit

open Dreggference.ToprfShare
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall

/-- Write `toprf_share_v4.slbc` and `toprf_share_v4.slrn` into the directory given.
The run takes the public words, then `SALT[4]`, `KC[3072]`, `XC[3328]`, `TC[3328]`, and defines every other word. -/
def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "usage: emit-toprf-share DIR")
  IO.FS.createDirAll out
  let d := 3072
  let e := 256
  let c := toprfShareCircuit
  let bytes := encodeSlabCircuitSlbc c
  IO.FS.writeBinFile (out / "toprf_share_v4.slbc") bytes
  let templateRows := (c.blocks.map fun b => b.templateAndRows.length).sum
  let blockRows := (c.blocks.map fun b => b.count * b.templateAndRows.length).sum
  IO.println s!"toprf_share_v4 words={c.numWords} public={c.pubIoWords.length} andRows={c.andRows.length} blockRows={blockRows} templateRows={templateRows} mulRows={c.mulRows.length} blocks={c.blocks.map (·.count)} bytes={bytes.size}"
  let circuit : Circuit := ⟨c, []⟩
  let inputs := shareInputs d e
  let defs := shareOrder d e
  unless circuit.runOkFast (fun _ => none) inputs defs do
    throw (IO.userError "toprf_share_v4: the order does not define every word")
  let run := encodeRun circuit (inputs.zip (List.range inputs.length)) defs
  IO.FS.writeBinFile (out / "toprf_share_v4.slrn") run
  IO.println s!"toprf_share_v4 inputs={inputs.length} defs={defs.length} runBytes={run.size}"
