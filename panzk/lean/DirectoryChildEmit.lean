-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CredentialGateChild
import PanZk.Zkvm.DirectoryEditChild
import PanZk.Zkvm.DirectoryWebAttestedChild.Program
import PanZk.Zkvm.SolanaSquaredGiftLeg
import PanZk.Zkvm.SolanaSquaredDirectoryWebLeg
import PanZk.Zkvm.SolanaSquaredDirectoryClock
import PanZk.Zkvm.SolanaSquaredDirectoryEditDirect

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState PanZk.Zkvm.SolanaSquared

private def emitVariant (dir name : String) (b : SemBook) (entry outs : Nat) : IO Unit := do
  unless checkBookCosts b && checkUniqueRegionIds b && (chainedRegions b).isEmpty &&
      b.srcs.any (fun src => src.regionId == entry) &&
      b.regions.all (fun r => decide (PanZk.Zkvm.SemVmLinks.RegionWF b r)) do
    throw (IO.userError s!"invalid {name} state book")
  IO.FS.writeBinFile s!"{dir}/{name}.semstate" (encodeStateBook b ⟨4, outs⟩)

def main (args : List String) : IO UInt32 := do
  if let ["--clock", dir] := args then
    IO.FS.createDirAll dir
    emitVariant dir "directory_seal_clock" DirectoryClock.book 0 17
    return 0
  if let ["--name", dir] := args then
    IO.FS.createDirAll dir
    emitVariant dir "directory_name" DirectoryEditDirect.book DirectoryEditDirect.entryId 17
    return 0
  if let ["--web-edit", dir] := args then
    IO.FS.createDirAll dir
    emitVariant dir "directory_web_edit_child" DirectoryEditChild.webEditChildBook 0 0
    emitVariant dir "directory_web_edit" DirectoryFrame.webEditBook 9 17
    return 0
  let [dir] := args | do IO.eprintln "usage: directory-child-emit [--web-edit|--clock|--name] DIR"; return 2
  IO.FS.createDirAll dir
  PanZk.Zkvm.SolanaSquared.CredentialGateChild.emit dir
  PanZk.Zkvm.SolanaSquared.DirectoryEditChild.emit dir
  PanZk.Zkvm.SolanaSquared.DirectoryWebChild.emit dir
  PanZk.Zkvm.SolanaSquared.GiftLeg.emit dir
  return 0
