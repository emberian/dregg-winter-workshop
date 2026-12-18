-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.SegRanges

/-!
# `evm-seg-ranges`

The entry point of `Dreggference.Evm.SegRanges`: `evm-seg-ranges <recording dir>...`.
-/

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: evm-seg-ranges <recording dir>..."
    return 2
  Dreggference.Evm.SegRanges.runRanges args
