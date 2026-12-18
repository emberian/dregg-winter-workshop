-- SPDX-License-Identifier: AGPL-3.0-or-later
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
