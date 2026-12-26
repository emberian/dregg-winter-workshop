-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.ToprfRequestCircuit

open Dreggference.ToprfRequest
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall

/-- Write `toprf_request_v4.slbc` and `toprf_request_v4.slrn` into the directory given.
The run takes the public words, then `SEED[4]`, `XI[3072]`, `TB[3072]`, and defines every other word. -/
def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "usage: emit-toprf-request DIR")
  IO.FS.createDirAll out
  let n := 3072
  let c := toprfRequestCircuit
  let bytes := encodeSlabCircuitSlbc c
  IO.FS.writeBinFile (out / "toprf_request_v4.slbc") bytes
  let templateRows := (c.blocks.map fun b => b.templateAndRows.length).sum
  let blockRows := (c.blocks.map fun b => b.count * b.templateAndRows.length).sum
  IO.println s!"toprf_request_v4 words={c.numWords} public={c.pubIoWords.length} andRows={c.andRows.length} blockRows={blockRows} templateRows={templateRows} mulRows={c.mulRows.length} blocks={c.blocks.map (·.count)} bytes={bytes.size}"
  let circuit : Circuit := ⟨c, []⟩
  let inputs := inputWords n
  let defs := order n
  unless circuit.runOkFast (fun _ => none) inputs defs do
    throw (IO.userError "toprf_request_v4: the order does not define every word")
  let run := encodeRun circuit (inputs.zip (List.range inputs.length)) defs
  IO.FS.writeBinFile (out / "toprf_request_v4.slrn") run
  IO.println s!"toprf_request_v4 inputs={inputs.length} defs={defs.length} runBytes={run.size}"
