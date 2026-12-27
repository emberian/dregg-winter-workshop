-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MosaicVkRegistry
import PanZk.Zkvm.ProofFission.Program
import Dsig.Compiler.SlabCircuitCodec

/-!
# A registered Surface call as a child of the closing book

Compile a call-free circuit with Surface's public layout `args ++ pre ++ post`.
The four terms of the closing key are the complete SSQMOSVK1 digest. The
descriptor of this book binds the layout and the circuit independently.
The account changes its own state only. The circuit cannot debit its
custody ports. Arguments are existential, so any authorization required
for the state transition must be checked by the program.
-/

namespace PanZk.Zkvm.SolanaSquared.MosaicLeg

open Dsig.Compiler SlabCircuit
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

private abbrev Wire := W .u64

private def bounded (c : SlabCircuit) : Bool :=
  let ok := fun (l : SlabLin) => l.terms.all fun t => decide (t.1 < c.numWords)
  c.pubIoWords.all (fun i => decide (i < c.numWords)) &&
  c.allAndRows.all (fun r => ok r.a && ok r.b && ok r.c) &&
  c.mulRows.all (fun r => ok r.lhs && ok r.rhs && ok r.lo && ok r.hi)

/-- Lower a `SlabShiftOp` into `SemM` operations that stay within `WPRG` v1's
two-byte shift tags (`ShiftOp.encodeTag` only preserves `rsm` fields with
`rot = 0`, `k = 6`, `start = 0`, so general `rsm` is expanded via `rotr64`,
`sar`, and `andW` with `m.bits`). -/
private def shiftTerm (x : Wire) : SlabShiftOp → SemM Wire
  | .id => pure x
  | .rsm rot ash m => do
    let r ← if rot.val == 0 then pure x else
      emitW .u64 (.shift x.id (.rotr64 (UInt8.ofNat rot.val)))
    let s ← if ash.val == 0 then pure r else
      emitW .u64 (.shift r.id (.sar (UInt8.ofNat ash.val)))
    andW s (← constW m.bits)
  | op => emitW .u64 (.shift x.id (WordCompile.slabShiftToWord op))

private def linear (w : Nat → Wire) (l : SlabLin) : SemM Wire := do
  let mut a ← constW l.constWord
  for (i, op) in l.terms do
    let v ← shiftTerm (w i) op
    a ← xorW a v
  pure a

private def checkRows (c : SlabCircuit) (w : Nat → Wire) : SemM Unit := do
  for r in c.allAndRows do
    requireEqW (← andW (← linear w r.a) (← linear w r.b)) (← linear w r.c)
  for r in c.mulRows do
    let (lo, hi) ← ProofFission.Book.mulW (← linear w r.lhs) (← linear w r.rhs)
    requireEqW lo (← linear w r.lo)
    requireEqW hi (← linear w r.hi)

/-- State length and the words in order, with zero padding in the final block. -/
private def commit (words : List Wire) (zero : Wire) : SemM DW := do
  let n ← constW (BitVec.ofNat 64 words.length)
  let mut d : DW := ⟨n, zero, zero, zero⟩
  let a := words.toArray
  let w := fun i => a[i]?.getD zero
  for i in [0:(words.length + 3) / 4] do
    let j := 4 * i
    d ← hashD d ⟨w j, w (j+1), w (j+2), w (j+3)⟩
  return d

private def entry (c : SlabCircuit) (states : Nat) : SemM Wire := do
  let zero ← constW 0#64
  let vk := MosaicVk.circuitMosaicVk ⟨c, []⟩
  let piece := fun i => constW (MosaicVkRegistry.packWord64LE ((vk.drop i).take 8))
  sameD (dwAt 6) ⟨← piece 0, ← piece 8, ← piece 16, ← piece 24⟩
  let mut values := #[]
  for i in [0:(c.numWords + 1) / 2] do
    let p ← constW (BitVec.ofNat 64 i)
    let (lo, hi) ← consReadW p.toConsPtr
    values := (values.push lo).push hi
  let w := fun i => values[i]?.getD zero
  checkRows c w
  let both := (c.pubIoWords.drop (c.pubIoWords.length - 2 * states)).map w
  sameD (dwAt 2) (← commit (both.take states) zero)
  let post ← allocD (← commit (both.drop states) zero)
  -- Closing.legM reads outputs 1 and 2 as signed gains.
  let amount ← consAllocW zero zero
  let cash ← consAllocW zero amount.fromConsPtr
  let count ← consAllocW zero cash.fromConsPtr
  let ret ← consAllocW post.fromHashPtr count.fromConsPtr
  return ret.fromConsPtr

def emit (source : String) (states : Nat) (dest : String) : IO Unit := do
  let bytes ← IO.FS.readBinFile source
  let some c := decodeSlabCircuitSlbc bytes | throw (IO.userError "expected SLBC v1 or v2")
  unless encodeSlabCircuitSlbc c == bytes do throw (IO.userError "noncanonical circuit")
  unless states > 0 && 2 * states ≤ c.pubIoWords.length do
    throw (IO.userError "expected arguments followed by two equal-size states")
  unless c.shoutTables.isEmpty && c.allShoutReads.isEmpty && bounded c do
    throw (IO.userError "expected a bounded circuit without table lookups")
  let book : SemBook := {
    name := "ssq_mosaic_leg_v1"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := [SemM.regionC 0 "ssq_mosaic_leg" 1 8 (entry c states)] }
  IO.FS.writeBinFile dest (encodeStateBook book ⟨4, 3⟩)

end PanZk.Zkvm.SolanaSquared.MosaicLeg
