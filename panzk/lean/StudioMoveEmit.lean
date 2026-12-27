-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.StudioMoveEnvelope
import PanZk.Zkvm.SolanaSquaredCustomCollection

/-! `studio-move-emit OUT_DIR`: emits:
* `move_envelope.{slbc,slrn}` — pure word-only `SLBC` v2 verifiable ML-KEM-1024 `Move` circuit;
* `mint_seal.{slbc,slrn}` — pure word-only `SLBC` v2 protocol canvas-encryption seal for
  hidden custom RV64 mints;
* `custom_collection_{mint,move}_bound.{semstate,digest}` — `StateAbi ⟨4, 17⟩` bound SemVM books
  for permissionless custom RV64 collections (`PanZk.Zkvm.SolanaSquared.CustomCollection`). -/

def main (args : List String) : IO UInt32 := do
  let [dir] := args | IO.eprintln "usage: studio-move-emit OUT_DIR"; return 2
  PanZk.Zkvm.StudioMoveEnvelope.emit dir
  for mint in [true, false] do
    let bound := PanZk.Zkvm.SolanaSquared.CustomCollection.boundBook mint
    PanZk.Zkvm.SolanaSquared.Fold.writeBook dir bound.name bound PanZk.Zkvm.SolanaSquared.CustomCollection.abi
  return 0
