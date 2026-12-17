-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Cost.OpeningGas

/-!
# `opening-gas`: the S03 and ExitP opening verifiers' gas under Jaune

`opening-gas` prints, for the deployed S03 and ExitP openings, each module's gas inclusive of its
children as `osaka.json` records it, the checks taken on their passing side, and the PCS
calldata's size and gas; then the fold and the Merkle kernel alone at the layouts `osaka.json`
measured, against the measured values.
-/

open Dreggference.Evm.Cost.OpeningGas

def showOpening (name : String) (o : Opening) (seed : UInt64) : IO Unit := do
  let r := o.measure seed
  IO.println s!"{name} (seed {seed}): finished {r.finished}, {r.siblings} siblings, PCS calldata \
    {r.calldata.size} bytes, calldata gas {calldataGas r.calldata}, floor {floorGas r.calldata}"
  for ((g, calls, flips), label) in r.rows.zip o.labels do
    IO.println s!"  {label}\t{g}\tcalls {calls}\tforced checks {flips}"

def main (args : List String) : IO UInt32 := do
  let seeds : List UInt64 := (args.filterMap String.toNat?).map (·.toUInt64)
  let seeds := if seeds.isEmpty then [1] else seeds
  for s in seeds do
    showOpening "ExitP (5,4) deployed" exitP s
    showOpening "S03" s03 s
  let folds : List (String × Fold × Nat) := [
    ("S03 fold", ⟨false, 768, [(27, 11, 16, 21, 13), (22, 17, 16, 19, 9), (17, 23, 16, 18, 5)]⟩, 1556843),
    ("ExitP fold, run 1 (4,3,3)", ⟨false, 720, [(27, 11, 16, 19, 11), (22, 17, 8, 18, 8), (18, 22, 8, 17, 5)]⟩, 1015161),
    ("ExitP fold, run 4 (6,4)", ⟨true, 29 * 24, [(27, 11, 64, 18, 10), (18, 19, 16, 18, 6)]⟩, 2029542),
    ("ExitP fold, deployed (5,4)", ⟨true, 28 * 24, [(23, 11, 32, 18, 10), (17, 18, 16, 17, 6)]⟩, 0)]
  for (name, f, measured) in folds do
    let (ok1, g1) := f.gas 1
    let (ok2, g2) := f.gas 2
    IO.println s!"{name}: finished {ok1 && ok2}, gas {g1} (second fill {g2}), osaka {measured}"
  let merkles : List (String × Merkle × List Nat) := [
    ("S03 merkle", s03Merkle, [423811, 421550, 422476, 424190, 421155]),
    ("ExitP merkle, run 1", ⟨true, 0x600, [(19, 27, 128), (18, 22, 192), (17, 18, 192)]⟩,
      [393674, 390972, 392929, 390275, 389987, 387012]),
    ("ExitP merkle, run 4", ⟨true, 0x800, [(18, 27, 512), (18, 18, 384)]⟩, [263276, 263883, 265476, 264763]),
    ("ExitP merkle, deployed (5,4)", exitMerkle, [])]
  for (name, m, measured) in merkles do
    let runs := (List.range 16).map fun i => m.gas (i + 1).toUInt64
    let gs := runs.map fun (_, g, _) => g
    let ks := runs.map fun (_, _, k) => k
    IO.println s!"{name}: all finished {runs.all (·.1)}, gas {gs}, siblings {ks}, osaka {measured}"
  return 0
