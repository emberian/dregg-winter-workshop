-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Mosaic
import PanZk.Zkvm.SolanaSquaredDirectoryLeg


open PanZk.Zkvm.SolanaSquared.PolytopeVault
open PanZk.Zkvm.SolanaSquared.Book.Mosaic
open Dsig.Compiler

def main (args : List String) : IO UInt32 := do
  let [dir, room] := args | do IO.eprintln "usage: polytope-margin-emit DIR ROOM"; return 2
  let kernel := StructuredKernels.artifact "bounty" 7 (some bounty)
  let directory := StructuredKernels.artifact "directory" PanZk.Zkvm.ObliviousDirectoryAccount.Seal.inputs
    (some PanZk.Zkvm.ObliviousDirectoryAccount.Seal.circuit)
  let editFiles := StructuredKernels.artifact "directory_edit" PanZk.Zkvm.ObliviousDirectoryAccount.Edit.inputs
    (some PanZk.Zkvm.ObliviousDirectoryAccount.Edit.circuit)
  unless kernel.length == 2 && bandArtifacts.length == 2 && directory.length == 2 && editFiles.length == 2 do
    throw (IO.userError "a circuit has no complete witness order")
  for (c, i) in circuits.zipIdx do
    unless admitted i c do throw (IO.userError s!"invalid Mosaic registration {i}")
  let venues := [("dealer", PanZk.Zkvm.ScoringDealer.marketScoringDealerSlbcBytes,
      PanZk.Zkvm.ScoringDealer.marketScoringDealerSlrnBytes),
    ("ladder", PanZk.Zkvm.DarkLadderVenue.darkLadderSlbcBytes,
      PanZk.Zkvm.DarkLadderVenue.darkLadderSlrnBytes)]
  for (name, circuit, order) in venues do
    IO.FS.writeBinFile s!"{dir}/{name}.slbc" circuit
    IO.FS.writeBinFile s!"{dir}/{name}.slrn" order
  for (name, bytes) in bandArtifacts ++ kernel ++ directory ++ editFiles do IO.FS.writeBinFile s!"{dir}/{name}" bytes
  IO.FS.writeBinFile s!"{dir}/mosaic.semstate" stateBook
  unless PanZk.Zkvm.SemBookWP.checkBookAnchors nodeBook 0 do
    throw (IO.userError "invalid venue book anchors")
  IO.FS.createDirAll room
  IO.FS.writeBinFile s!"{room}/venues.semstate" nodeStateBook
  PanZk.Zkvm.SolanaSquared.DirectoryFrame.emit dir
  return 0
