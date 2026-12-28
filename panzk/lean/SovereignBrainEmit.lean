-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.StructuredKernels
import PanZk.Zkvm.SovereignBrainBook.Layout
import PanZk.Zkvm.SovereignBrainBook.Program

/-!
`sovereign-brain-emit <sem_vm_dir> <agent_mind_dir>`:
1. Emits `solana_squared_agent_brain.semstate` (`SovereignBrainBook`, `StateAbi ⟨4, 17⟩`,
   `TransparentMachine` regions `0..8` + sovereign `Mind.vk` / multi-asset `PayVec` regions `9..26`).
2. Emits the concrete custom pure-word `.slbc` + `.slrn` threshold-rebalancer brains:
   - `rebalancer.slbc`, `rebalancer.slrn` (`Rebalancer.defaultCfg`: threshold `$150`, two-asset `PayVec [(7, 250), (8, 400)]`)
   - `rebalancer_alt.slbc`, `rebalancer_alt.slrn` (`Rebalancer.altCfg`: alternate brain for wrong-brain negative control)
-/

open PanZk.Zkvm.SolanaSquared.Sovereign.BrainAbi
open PanZk.Zkvm.SolanaSquared.Sovereign.BrainBook

def main (args : List String) : IO UInt32 := do
  let [semVmDir, mindDir] := args
    | do IO.eprintln "usage: sovereign-brain-emit <sem_vm_dir> <agent_mind_dir>"; return 2
  emit s!"{semVmDir}/solana_squared_agent_brain.semstate"
  IO.println s!"wrote {semVmDir}/solana_squared_agent_brain.semstate ({brainBook.srcs.length} regions)"
  for (name, cfg) in [("rebalancer", Rebalancer.defaultCfg), ("rebalancer_alt", Rebalancer.altCfg)] do
    let some c := Rebalancer.circuit cfg
      | do IO.eprintln s!"{name}: RvsdgSlab.ofRegion failed"; return 1
    let c := fullSegment c
    let files := Dsig.Compiler.StructuredKernels.artifact name inCount (some c)
    if files.length ≠ 2 then
      IO.eprintln s!"{name}: missing run order"
      return 1
    for (fname, bytes) in files do
      IO.FS.writeBinFile s!"{mindDir}/{fname}" bytes
    IO.println s!"{name}: {c.numWords} words, {c.pubIoWords.length} public, {c.andRows.length} AND rows, {c.mulRows.length} muls, {c.shoutReads.length} reads"
  return 0
