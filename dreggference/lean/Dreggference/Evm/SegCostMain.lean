-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SegCost

/-!
# `evm-seg-cost`

The entry point of `Dreggference.Evm.SegCost`, apart so that other census tools can import the
walker: `evm-seg-cost <recording dir>... [0x<address prefix>...]`,
`evm-seg-cost --lift <contracts dir> <recording dir>...`,
`evm-seg-cost --libtime <contracts dir> <recording dir> [names...]`.
-/

def main (args : List String) : IO UInt32 := do
  if let "--lift" :: contracts :: dirs := args then
    return ← Dreggference.Evm.SegCost.runLift contracts dirs
  if let "--libtime" :: contracts :: dir :: names := args then
    return ← Dreggference.Evm.SegCost.runLibTime contracts dir names
  let (heavy, dirs) := args.partition (·.startsWith "0x")
  if dirs.isEmpty then
    IO.eprintln "usage: evm-seg-cost <recording dir>... [0x<address prefix>...]"
    return 2
  Dreggference.Evm.SegCost.run dirs heavy
