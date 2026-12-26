-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.StructuredKernels
import PanZk.Zkvm.SovereignMindWeights
import PanZk.Zkvm.SovereignQuote

/-! `sovereign-mind-emit DIR`: the network that reads an agent's letters (`Net.region Net.learned`) as a circuit, `letters.slbc`, with the order in which a keeper computes its words, `letters.slrn`; and the
brain that pays for two lots (`Quote.region`), `quote.slbc` and `quote.slrn`. -/

open PanZk.Zkvm.SolanaSquared.Sovereign

def main (args : List String) : IO UInt32 := do
  let [dir] := args | do IO.eprintln "usage: sovereign-mind-emit DIR"; return 2
  for (brain, c?) in [("letters", Net.circuit Net.learned), ("quote", Quote.circuit)] do
    let some c := c? | do IO.eprintln s!"{brain} has no circuit"; return 1
    let files := Dsig.Compiler.StructuredKernels.artifact brain inCount (some c)
    if files.length ≠ 2 then
      IO.eprintln s!"{brain} has no run order"
      return 1
    for (name, bytes) in files do IO.FS.writeBinFile s!"{dir}/{name}" bytes
    IO.println s!"{brain}: {c.numWords} words, {c.pubIoWords.length} public, {c.andRows.length} rows, {c.mulRows.length} products, {c.shoutReads.length} reads"
  return 0
