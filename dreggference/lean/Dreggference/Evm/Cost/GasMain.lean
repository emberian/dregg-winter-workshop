-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Cost.OpeningFormula

/-!
# `opening-gas`: the S03 and ExitP opening verifiers' gas under Jaune

* `opening-gas [seed...]`: for the deployed S03 and ExitP openings, each module's gas inclusive
  of its children as `osaka.json` records it, every frame's own gas, the checks taken on their
  passing side, and the PCS calldata's size and gas; then the fold and the Merkle kernel alone at
  the layouts `osaka.json` measured, against the measured values.
* `opening-gas exitp <n0> <n1> <bits0> <bits1> [seed...]`: the ExitP (5, 4) opening at `n0` and
  `n1` queries after `bits0` and `bits1` bits of grinding.
* `opening-gas fold <big 0|1> <drawBytes> <q,draw,cols,depth,bits>...` and
  `opening-gas merkle <frontier> <height,q,rowBytes>...`: one fold or salted Merkle layout.
-/

open Dreggference.Evm.Cost.OpeningGas
open Dreggference.Evm.Cost.OpeningFormula (ringShort ringFull transcript fold constraints pcs pcsCalldata)

def showOpening (name : String) (o : Opening) (seed : UInt64) : IO Result := do
  let r := o.measure seed
  IO.println s!"{name} (seed {seed}): finished {r.finished}, {r.siblings} siblings, PCS calldata \
    {r.calldata.size} bytes ({zeros r.calldata} zero), calldata gas {calldataGas r.calldata}, \
    floor {floorGas r.calldata}"
  for ((g, calls, flips), label) in r.rows.zip o.labels do
    IO.println s!"  {label}\t{g}\tcalls {calls}\tforced checks {flips}"
  IO.println s!"  frames (module, depth, inclusive, own): \
    {r.frames.map fun (k, d, g, own) => (o.labels.getD k "?", d, g, own)}"
  return r

def tuple (s : String) : List Nat := (s.splitOn ",").filterMap String.toNat?

def merkleRuns (name : String) (m : Merkle) (measured : List Nat) : IO Unit := do
  let runs := (List.range 16).map fun i => m.gas (i + 1).toUInt64
  let gs := runs.map fun (_, g, _) => g
  let ks := runs.map fun (_, _, k) => k
  IO.println s!"{name}: all finished {runs.all (·.1)}, mean {gs.sum / 16}, min {gs.min?.getD 0}, \
    max {gs.max?.getD 0}, siblings mean {ks.sum / 16}; gas {gs}; siblings {ks}; osaka {measured}"

def report (seeds : List UInt64) : IO Unit := do
  for s in seeds do
    let _ ← showOpening "ExitP (5,4) deployed" exitP s
    let _ ← showOpening "S03" s03 s
  let folds : List (String × Fold × Nat) := [
    ("S03 fold", ⟨false, 768, [(27, 11, 16, 21, 13), (22, 17, 16, 19, 9), (17, 23, 16, 18, 5)]⟩, 1556843),
    ("ExitP fold, run 1 (4,3,3)", ⟨false, 720, [(27, 11, 16, 19, 11), (22, 17, 8, 18, 8), (18, 22, 8, 17, 5)]⟩, 1015161),
    ("ExitP fold, run 4 (6,4)", ⟨true, 29 * 24, [(27, 11, 64, 18, 10), (18, 19, 16, 18, 6)]⟩, 2029542),
    ("ExitP fold, deployed (5,4)", ⟨true, 28 * 24, [(23, 11, 32, 18, 10), (17, 18, 16, 17, 6)]⟩, 0)]
  for (name, f, measured) in folds do
    let (ok1, g1) := f.gas 1
    let (ok2, g2) := f.gas 2
    IO.println s!"{name}: finished {ok1 && ok2}, gas {g1} (second fill {g2}), osaka {measured}"
  merkleRuns "S03 merkle" s03Merkle [423811, 421550, 422476, 424190, 421155]
  merkleRuns "ExitP merkle, run 1" ⟨true, 0x600, [(19, 27, 128), (18, 22, 192), (17, 18, 192)]⟩
    [393674, 390972, 392929, 390275, 389987, 387012]
  merkleRuns "ExitP merkle, run 4" ⟨true, 0x800, [(18, 27, 512), (18, 18, 384)]⟩
    [263276, 263883, 265476, 264763]
  merkleRuns "ExitP merkle, deployed (5,4)" exitMerkle []

def main (args : List String) : IO UInt32 := do
  match args with
  | "exitp" :: n0 :: n1 :: b0 :: b1 :: rest =>
    let seeds := (rest.filterMap String.toNat?).map (·.toUInt64)
    let (n0, n1, b0, b1) := (n0.toNat!, n1.toNat!, b0.toNat!, b1.toNat!)
    for s in (if seeds.isEmpty then [1] else seeds) do
      let r ← showOpening s!"ExitP (5,4) at {n0}+{n1} queries, grinding {b0}/{b1}" (exitAt n0 n1 b0 b1) s
      let g := r.rows.map (·.1)
      let f := [ringShort + ringFull, transcript n0 n1 b0 b1, g.getD 2 0, fold n0 n1, constraints n0 n1,
        pcs n0 n1 b0 b1 r.siblings (g.getD 2 0)]
      IO.println s!"  OpeningFormula (Merkle as measured): {f}, equal {f == g}; \
        calldata {pcsCalldata n0 n1 r.siblings} bytes, equal {pcsCalldata n0 n1 r.siblings == r.calldata.size}"
    merkleRuns s!"ExitP merkle at {n0}+{n1}" (exitMerkleAt n0 n1) []
    return 0
  | "fold" :: big :: drawBytes :: trees =>
    let f : Fold := ⟨big == "1", drawBytes.toNat!, trees.filterMap fun t =>
      match tuple t with | [a, b, c, d, e] => some (a, b, c, d, e) | _ => none⟩
    let (ok1, g1) := f.gas 1
    let (ok2, g2) := f.gas 2
    IO.println s!"fold {f.trees}: finished {ok1 && ok2}, gas {g1} (second fill {g2})"
    return 0
  | "merkle" :: frontier :: trees =>
    let m : Merkle := ⟨true, frontier.toNat!, trees.filterMap fun t =>
      match tuple t with | [a, b, c] => some (a, b, c) | _ => none⟩
    merkleRuns s!"merkle {m.trees}" m []
    for i in [1:17] do
      let (ok, g, k) := m.gas i.toUInt64
      IO.println s!"  seed {i}: finished {ok} gas {g} siblings {k} counts {repr (m.counts i.toUInt64)}"
    return 0
  | _ =>
    let seeds : List UInt64 := (args.filterMap String.toNat?).map (·.toUInt64)
    report (if seeds.isEmpty then [1] else seeds)
    return 0
