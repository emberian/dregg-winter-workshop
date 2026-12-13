-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.ObliviousNaming

/-- Executable entrypoint emitting the single-source `oblivious_name_v1.slbc` circuit binary
(`AUDIT_W5_09 F3` reproducible regeneration gate). -/
def main (args : List String) : IO Unit := do
  let outPath := args.headD "../crates/dreggference-sdk/artifacts/oblivious_name_v1.slbc"
  Dreggference.ObliviousNaming.emitObliviousNameSlbc outPath
