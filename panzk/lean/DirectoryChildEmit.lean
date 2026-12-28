-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CredentialGateChild
import PanZk.Zkvm.DirectoryEditChild
import PanZk.Zkvm.DirectoryWebAttestedChild.Program
import PanZk.Zkvm.SolanaSquaredGiftLeg

def main (args : List String) : IO UInt32 := do
  let [dir] := args | do IO.eprintln "usage: directory-child-emit DIR"; return 2
  IO.FS.createDirAll dir
  PanZk.Zkvm.SolanaSquared.CredentialGateChild.emit dir
  PanZk.Zkvm.SolanaSquared.DirectoryEditChild.emit dir
  PanZk.Zkvm.SolanaSquared.DirectoryWebChild.emit dir
  PanZk.Zkvm.SolanaSquared.GiftLeg.emit dir
  return 0
