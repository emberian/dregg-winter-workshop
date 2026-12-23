-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.StructuredKernels
import PanZk.Zkvm.SovereignMindWeights

/-! `sovereign-mind-emit DIR`: the network that reads an agent's letters (`Net.region Net.learned`) as a circuit, `letters.slbc`, with the order in which a keeper computes its words, `letters.slrn`. -/

open PanZk.Zkvm.SolanaSquared.Sovereign

def main (args : List String) : IO UInt32 := do
  let [dir] := args | do IO.eprintln "usage: sovereign-mind-emit DIR"; return 2
  let some c := Net.circuit Net.learned | do IO.eprintln "the network has no circuit"; return 1
  let files := Dsig.Compiler.StructuredKernels.artifact "letters" inCount (some c)
  if files.length ≠ 2 then
    IO.eprintln "the circuit has no run order"
    return 1
  for (name, bytes) in files do IO.FS.writeBinFile s!"{dir}/{name}" bytes
  IO.println s!"letters: {c.numWords} words, {c.pubIoWords.length} public, {c.andRows.length} rows, {c.mulRows.length} products, {c.shoutReads.length} reads"
  return 0
