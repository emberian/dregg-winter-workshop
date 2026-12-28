-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredGiftDelivery

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState PanZk.Zkvm.SolanaSquared

private def emitVariant (dir name : String) (b : SemBook) (entry outs : Nat) : IO Unit := do
  unless checkBookCosts b && checkUniqueRegionIds b && (chainedRegions b).isEmpty &&
      b.srcs.any (fun src => src.regionId == entry) &&
      b.regions.all (fun r => decide (PanZk.Zkvm.SemVmLinks.RegionWF b r)) do
    throw (IO.userError s!"invalid {name} state book")
  IO.FS.writeBinFile s!"{dir}/{name}.semstate" (encodeStateBook b ⟨4, outs⟩)

/-- The recorder writes exactly the four little-endian words of its descriptor digest. -/
private def deliveryPin (path : String) : IO Book.Dg := do
  let b ← IO.FS.readBinFile path
  unless b.size == 32 do throw (IO.userError "expected a 32-byte gift delivery descriptor digest")
  let word := fun p : Nat => BitVec.ofNat 64 <| (List.range 8).foldl
    (fun n i => n ||| ((b.get! (p + i)).toNat <<< (8 * i))) 0
  let pin : Book.Dg := ⟨word 0, word 8, word 16, word 24⟩
  if pin = Book.Dg.zero then throw (IO.userError "empty gift delivery pin")
  return pin

def main (args : List String) : IO UInt32 := do
  if let ["--gift-delivery", dir] := args then
    IO.FS.createDirAll dir
    emitVariant dir "gift_delivery" GiftDelivery.helperBook 0 22
    return 0
  if let ["--gift-payments", dir, path] := args then
    let pin ← deliveryPin path
    IO.FS.createDirAll dir
    for k in [GiftDelivery.Payment.graduate, .refund] do
      emitVariant dir k.name (GiftDelivery.paymentBook pin k) 0 17
    return 0
  IO.eprintln "usage: gift-delivery-emit --gift-delivery DIR | --gift-payments DIR PINFILE"
  return 2
