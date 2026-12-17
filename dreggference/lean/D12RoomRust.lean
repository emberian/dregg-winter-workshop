-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.D12Room

open Dreggference.D12Room

/-- Printed by dreggference-sdk/build.rs into its OUT_DIR on every build.
The ledger has no other source for these numbers. -/
def main : IO Unit := do
  IO.println "// Printed from Dreggference/D12Room.lean by D12RoomRust.lean."
  IO.println s!"const LEAVES: usize = {leaves};"
  IO.println s!"const MARKERS: usize = {markers};"
  IO.println s!"const MEMOS: usize = {memos};"
  IO.println s!"const SPEND_LEAVES: usize = {spendLeaves};"
  IO.println s!"const SPEND_MARKERS: usize = {spendMarkers};"
  IO.println s!"const SPEND_FRAMES: usize = {spendFrames};"
