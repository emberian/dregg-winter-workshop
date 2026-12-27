-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.GeneralVenueBook
import PanZk.Zkvm.GeneralMarginVault
import PanZk.Zkvm.PartitionRightsBook

open PanZk.Zkvm.GeneralVenueBook PanZk.Zkvm.SemVmState

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: general-venue-emit OUT_DIR")
  IO.FS.createDirAll dir
  for (name, book, layout) in [("ladder", Ladder.book, abi), ("dealer", Dealer.book, abi),
      ("margin", Margin.book, abi), ("margin_vault", MarginVault.book, abi), ("bands", Bands.book, abi), ("gauge", Gauge.book, abi), ("partition", Partition.book, abi)] do
    let bytes := encodeStateBook book layout
    IO.FS.writeBinFile s!"{dir}/general_{name}.semstate" bytes
    IO.println s!"{name} {bytes.size} bytes"
