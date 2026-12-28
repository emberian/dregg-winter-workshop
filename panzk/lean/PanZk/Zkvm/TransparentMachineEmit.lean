-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineChild
import PanZk.Zkvm.TransparentHidingOpening
import PanZk.Zkvm.SolanaSquaredMosaicLeg
import PanZk.Zkvm.SolanaSquaredKvLeg
import PanZk.Zkvm.SolanaSquaredPortfolioKvLeg
import PanZk.Zkvm.RvCfgWrap
import PanZk.Zkvm.CpiJoin
import PanZk.Zkvm.LastProofHashing
import PanZk.Zkvm.SemVmLinkChecks

/-! # Emitting the verifier, and the descriptor of a proof's shape

The book is `machineBook`, one for every shape. `childOf dir` is the child of the shape in `dir`, the files that a last
proof's emitter reads (`LastProofHashing.emit`): the programs of its runs, its opening's, its duplex calls and its trees. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.TransparentRun
open Dsig.BinField

set_option autoImplicit false

/-- The words of stream `s` that segments load. -/
def loaded (segs : List (Seg bin192)) (s : Nat) : Nat :=
  segs.foldl (fun n g => g.loads.foldl (fun n l => match l with
    | .word s' off => if s' = s then max n (off + 3) else n
    | .const _ => n) n) 0

/-- **The child of the shape in `dir`.** -/
def childOf (dir : String) : IO Child := do
  let { verifier, places, words, .. } ← SolanaSquared.Fold.shape bin192 dir
  let sh ← LastProofSteps.openingShape dir
  let start := verifier.openStart
  let runs := verifier.steps.map (·.prog)
  -- The values the opening is given come after every word of the exports that a run reads.
  let g := ((LastProofSteps.streamWords runs []).getD 2 0 + 24) / 25 * 25
  let op := LastProofSteps.opening sh verifier.rootPos verifier.rootLen g start.cur start.epos verifier.claimOff verifier.claimVars
  unless op.cur.apos == verifier.close.cur.apos && op.cur.sblocks == verifier.close.cur.sblocks do
    throw (IO.userError s!"the opening ends at {repr op.cur}, the transcript at {repr verifier.close.cur}")
  unless op.calls == verifier.allCalls.drop start.ncalls do
    throw (IO.userError "the opening's duplex calls are not the native verifier's")
  let some segs := (runs ++ [op.prog]).mapM (lower 2) | throw (IO.userError "a program has no lowering")
  return {
    calls := verifier.allCalls, segs
    sponges := TransparentOpeningNative.sponges bin192 sh, aliases := TransparentOpeningNative.aliases bin192 sh
    lanes := start.cur.apos
    wiring := places.wiring.map fun (i, w) => (places.header + i, w)
    stated := (List.range words).map (places.header + ·)
    exports := loaded segs 2 }

def bytesOf (d : List Nat) : ByteArray :=
  d.foldl (init := ByteArray.empty) fun b w => (List.range 8).foldl (init := b) fun b i => b.push (w >>> (8 * i)).toUInt8

/-- `verifier.desc` of the shape in `dir`: a descriptor of which `describes` holds. -/
def writeChild (dir : String) (c : Child) : IO Unit := do
  let some d := descriptor c | throw (IO.userError "the child has no descriptor")
  unless describes (d.map (BitVec.ofNat 64)) c do throw (IO.userError "the descriptor does not read as the child")
  IO.FS.writeBinFile s!"{dir}/verifier.desc" (bytesOf d)
  let gates := (c.segs.map (·.gates.length)).sum
  IO.println s!"{dir}: {d.length} words, {c.calls.length} calls, {c.sponges.length} sponges, {c.segs.length} programs of {gates} gates and {(c.segs.map (·.loads.length)).sum} loads"

def emitChild (dir : String) : IO Unit := do writeChild dir (← childOf dir)

/-- `verifier.sembook`. -/
def emitBook (dir : String) : IO Unit := do
  let regs := machineBook.regions
  unless regs.all fun r => decide (SemVmLinks.RegionWF machineBook r) do
    throw (IO.userError "the widths of the book's ports do not agree")
  IO.FS.writeBinFile s!"{dir}/verifier.sembook" (encodeSemBookWith machineBook regs)

/-- `panzk-verifier-emit <dir> <shape dir>..`: the verifier to `dir`, and to each shape's directory its descriptor. -/
def main (args : List String) : IO Unit :=
  match args with
  | ["--cpi-join", dest] => SolanaSquared.CpiJoin.emit dest
  | ["--cpi-join", dest, left, right] => do
    let some l := left.toNat? | throw (IO.userError "expected a count before the pair")
    let some r := right.toNat? | throw (IO.userError "expected a count after the pair")
    SolanaSquared.CpiJoin.emit dest l r
  | ["--hiding", dir] => do writeChild dir (← TransparentHiding.childOf dir)
  | ["--mosaic-leg", source, states, dest] => do
    let some n := states.toNat? | throw (IO.userError "expected a state word count")
    SolanaSquared.MosaicLeg.emit source n dest
  | ["--mosaic-port-leg", source, states, asset, dest] => do
    let some n := states.toNat? | throw (IO.userError "expected a state word count")
    let some a := asset.toNat? | throw (IO.userError "expected an asset id")
    unless a < 2^64 do throw (IO.userError "asset id out of range")
    SolanaSquared.MosaicLeg.emit source n dest (some a.toUInt64)
  | ["--mosaic-payment-leg", source, states, asset, dest] => do
    let some n := states.toNat? | throw (IO.userError "expected a state word count")
    let some a := asset.toNat? | throw (IO.userError "expected an asset id")
    unless a < 2^64 do throw (IO.userError "asset id out of range")
    SolanaSquared.MosaicLeg.emit source n dest (some a.toUInt64) true
  | ["--rvcfg-kv-leg", keyPath, mosvkPath, slots, asset, dest] => do
    let some n := slots.toNat? | throw (IO.userError "expected an opening count")
    let some a := asset.toNat? | throw (IO.userError "expected an asset id")
    unless a < 2^64 do throw (IO.userError "asset id out of range")
    SolanaSquared.KvLeg.emit keyPath mosvkPath n a.toUInt64 dest
  | ["--rvcfg-portfolio-kv-leg", keyPath, mosvkPath, slots, deltas, asset, dest] => do
    let some n := slots.toNat? | throw (IO.userError "expected an opening count")
    let some d := deltas.toNat? | throw (IO.userError "expected a max portfolio delta count")
    let some a := asset.toNat? | throw (IO.userError "expected an asset id")
    unless a < 2^64 do throw (IO.userError "asset id out of range")
    SolanaSquared.PortfolioKvLeg.emit keyPath mosvkPath n d a.toUInt64 dest
  | ["--rvcfg-wrap", dest] => SolanaSquared.RvCfgWrap.emit dest
  | ["--rvcfg-leg", keyPath, mosvkPath, states, dest] => do
    let some n := states.toNat? | throw (IO.userError "expected a state word count")
    SolanaSquared.RvCfgLeg.emit keyPath mosvkPath n dest
  | ["--rvcfg-port-leg", keyPath, mosvkPath, states, asset, dest] => do
    let some n := states.toNat? | throw (IO.userError "expected a state word count")
    let some a := asset.toNat? | throw (IO.userError "expected an asset id")
    unless a < 2^64 do throw (IO.userError "asset id out of range")
    SolanaSquared.RvCfgLeg.emit keyPath mosvkPath n dest (some a.toUInt64)
  | ["--descriptor", dir] => emitChild dir
  | dir :: shapes => do emitBook dir; shapes.forM emitChild
  | [] => throw (IO.userError "usage: panzk-verifier-emit <dir> <shape dir>..")

end PanZk.Zkvm.TransparentMachine
