-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PolytopeMarginKernel

/-! `polytope-margin-emit DIR`: the circuit under which sold bands of a price stay hidden (`PanZk.Zkvm.PolytopeMarginKernel`), `bands4.slbc`, with the order in which a prover computes
its words, `bands4.slrn`. -/

open PanZk.Zkvm.SolanaSquared.PolytopeVault

def main (args : List String) : IO UInt32 := do
  let [dir] := args | do IO.eprintln "usage: polytope-margin-emit DIR"; return 2
  let some c := bandCircuit | do IO.eprintln "the program has no circuit"; return 1
  if bandArtifacts.length ≠ 2 then
    IO.eprintln "the circuit has no run order"
    return 1
  for (name, bytes) in bandArtifacts do IO.FS.writeBinFile s!"{dir}/{name}" bytes
  IO.println s!"bands4: {c.numWords} words, {c.pubIoWords.length} public, {c.andRows.length} rows, {c.mulRows.length} products"
  return 0
