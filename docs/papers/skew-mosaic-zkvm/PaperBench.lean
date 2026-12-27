-- SPDX-License-Identifier: AGPL-3.0-or-later
import Lean
import SolanaLift.Surface.SkewTick
import SolanaLift.Cfg.ReceiverPorts
import RvLift.Cfg.Wire

/-! Rebuild the three registrations and measure active instances before
power-of-two padding. Each output file is a complete production encoding.
The caller records its length and SHA-256, including the key in sBPF W1. -/
namespace MosaicPaper.Bench
open Lean System Dsig.Compiler Dsig.Compiler.SlabCircuit

private def get {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error msg => throw (IO.userError msg)

private def ensure (b : Bool) (msg : String) : IO Unit := do
  unless b do throw <| IO.userError msg

private def save (dir : FilePath) (name : String) (bs : ByteArray) : IO Unit := do
  ensure (!bs.isEmpty) s!"empty {name}"
  IO.FS.writeBinFile (dir / name) bs

private def measure (dir : FilePath) (name family : String) (cs : Array SlabCircuit)
    (counts : Array Nat) (bytes : ByteArray) (ram instructions : Option Nat)
    (output : Array Nat) : IO Unit := do
  ensure (counts.size == cs.size && !counts.isEmpty) "wrong number of regions"
  let mut groups := #[]
  for c in cs, n in counts do
    ensure (c.blocks.isEmpty && c.shoutReads.isEmpty) "unaccounted circuit structure"
    groups := groups.push #[n, c.numWords, c.andRows.length, c.mulRows.length]
  save dir (name ++ ".wit") bytes
  let row := Json.mkObj [("name", toJson name), ("family", toJson family),
    ("groups", toJson groups), ("ram", toJson ram), ("instructions", toJson instructions),
    ("output", toJson output)]
  IO.FS.writeFile (dir / (name ++ ".json")) row.compress

open SolanaLift.Surface in
private def surface (dir : FilePath) : IO Unit := do
  let plan ← get (SkewTick.fees.prepare 2)
  let b ← get (SkewTick.walk.compileSkewMosaic 2)
  let cs := (b.fastRegions ++ b.baseRegions ++ [b.fallbackRegion]).toArray.map SkewLoop.Wire.physical
  save dir "surface.key" plan.key
  let mut fixture := SkewLoop.Wire.sized plan.key
  for n in [3, 250, 0] do
    let (w, y) ← get (plan.witness [.ofNat 64 n, 1000] n)
    measure dir s!"whole{n}" "surface" cs #[1, n, 1] w none none (y.toArray.map BitVec.toNat)
    fixture := fixture ++ SkewLoop.Wire.sized w
  let mut x : SkewMosaic.Words := [250, 1000]
  for (first, last, n) in [(true, false, 100), (false, false, 100), (false, true, 50)],
      i in [:3] do
    let (w, y) ← get (plan.segment first last x n)
    measure dir s!"part{i}" "surface" cs #[first.toNat, n, last.toNat] w none none
      (y.toArray.map BitVec.toNat)
    fixture := fixture ++ SkewLoop.Wire.sized w
    x := y
  -- The released fixture also checks the loaded ELF and refuses off-by-one walks.
  ensure (fixture == (← get SkewTick.fixture)) "fee walk differs from the ELF fixture"

open SolanaLift.Cfg SolanaLift.Path.RunDump in
private def sbpf (src dir : FilePath) : IO Unit := do
  let elf ← IO.FS.readBinFile (src / "program.so")
  let some k := emitted? elf | throw <| IO.userError "sBPF registration failed"
  let bytes ← get (buildKey elf)
  ensure (checkCfgKey k elf && k.encode == bytes) "sBPF key mismatch"
  save dir "sbpf.key" bytes
  let cs ← k.regions.mapM fun r => do
    let some c := decodeSlabCircuitSlbc r.slbc | throw <| IO.userError "invalid sBPF region"
    pure c
  for i in [:4] do
    let d ← get (Run.parse (← IO.FS.readBinFile (src / s!"run{i}.bin")))
    ensure (d.elf == elf) "changed sBPF program"
    let (im, p) ← get (program d)
    let (st, code, steps) ← get (replay im p d {})
    ensure ((check d st code).isEmpty && steps.steps == d.steps) s!"sBPF replay {i}"
    let (_, produce) ← get (registration elf im p)
    let w ← get (produce d)
    let encoded ← get (buildWitness d)
    ensure (w.key == bytes && w.encode == encoded) "sBPF witness key mismatch"
    for a in Receiver.visits k w do
      let some c := cs[a.region.id]? | throw <| IO.userError "unknown region"
      ensure (a.words.size == c.numWords && SkewLoop.Wire.holds c (fun j => (a.wire j).toBitVec))
        "invalid sBPF circuit assignment"
    ensure (w.groups.map (·.id) == Array.range cs.size) "wrong sBPF group order"
    let counts := w.groups.map (·.lanes.size)
    let acct := w.accounts[1]!
    ensure (acct.before.size == 32 + counts[1]! && acct.after.size == acct.before.size)
      "unexpected mapped window size"
    let copied := acct.after.extract 23 31
    measure dir s!"mapped{i}" "sbpf" cs counts encoded (some w.memory.size) (some steps.steps)
      (copied.data.map UInt8.toNat)

open RvLift.Cfg in
private def rv (src dir : FilePath) : IO Unit := do
  let r ← get (register (← IO.FS.readBinFile (src / "guest.elf")))
  save dir "rv.key" r.key
  save dir "rv.mosvk" r.mosvk
  let cs := r.book.nets.map (·.circuit)
  for i in [:3] do
    let x ← IO.FS.readBinFile (src / s!"input{i}.bin")
    let fast ← get (runBook r.book x)
    let slow ← get (runStepsBook r.book x)
    ensure (fast.output == slow.output) "RV schedules disagree"
    let some path := expand r.book fast.visits | throw <| IO.userError "RV expansion failed"
    for (name, t) in [("blocks", fast), ("steps", slow)] do
      let w ← get (certify r x t)
      let some ins := expand r.book t.visits | throw <| IO.userError "RV expansion failed"
      ensure (decide (path = ins)) "different RV instruction traces"
      let counts := t.lanes.map Prod.fst
      ensure (w.extract 8 40 == r.vk && counts.toList.sum == t.steps) "RV witness mismatch"
      measure dir s!"{name}{i}" "rv" cs counts w (some t.memory.size) (some ins.length)
        (t.output.data.map UInt8.toNat)

def run (src dir : FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  surface dir
  sbpf src dir
  rv src dir

end MosaicPaper.Bench

-- An ordinary build only checks the declarations. The replay supplies
-- fresh directories and re-elaborates this command even with warm oleans.
set_option maxHeartbeats 0 in
run_cmd do
  if let some src ← IO.getEnv "MOSAIC_INPUT" then
    let some out ← IO.getEnv "MOSAIC_OUTPUT" | throwError "missing MOSAIC_OUTPUT"
    MosaicPaper.Bench.run src out
