-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.ObliviousNaming

/-- Executable entrypoint emitting the single-source `oblivious_name_v1.slbc` circuit binary
(`AUDIT_W5_09 F3` reproducible regeneration gate). -/
def main (args : List String) : IO Unit := do
  let outPath := args.headD "../crates/oblivious-naming/artifacts/oblivious_name_v1.slbc"
  Dreggference.ObliviousNaming.emitObliviousNameSlbc outPath
