-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PolytopeMarginKernel

/-! `polytope-margin-emit DIR`: the circuit under which sold bands of a price stay hidden behind their commitment (`PanZk.Zkvm.PolytopeMarginKernel`), `bands4.slbc`, with the
order in which a prover computes its words from the sets, the four sizes and the salt, `bands4.slrn`. -/

open PanZk.Zkvm.SolanaSquared.PolytopeVault

def main (args : List String) : IO UInt32 := do
  let [dir] := args | do IO.eprintln "usage: polytope-margin-emit DIR"; return 2
  if bandArtifacts.length ≠ 2 then
    IO.eprintln "the circuit has no run order"
    return 1
  for (name, bytes) in bandArtifacts do IO.FS.writeBinFile s!"{dir}/{name}" bytes
  IO.println s!"bands4: {bandCircuit.numWords} words, {bandCircuit.pubIoWords.length} public, {bandCircuit.andRows.length} rows, {bandCircuit.mulRows.length} products"
  return 0
