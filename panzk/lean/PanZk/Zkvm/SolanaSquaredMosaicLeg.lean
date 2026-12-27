-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MosaicVkRegistry
import PanZk.Zkvm.ProofFission.Program
import Dsig.Compiler.SlabCircuitCodec
import Dsig.Tactics.StdAxioms

/-!
# A registered Surface call as a child of the closing book

Compile a call-free circuit with Surface's public layout:
- State-only (`--mosaic-leg`, `StateAbi ⟨4, 3⟩`, registered under `provenKey` head `18`):
  `args ++ pre ++ post`. The account changes its own state only and outputs zero gains.
- Bound custody-port (`--mosaic-port-leg`, `StateAbi ⟨4, 17⟩`, registered under `boundKey` head `23`):
  `args ++ tx[4] ++ [nonce, slot] ++ account[4] ++ instance[4] ++ [lamports, amount] ++ pre ++ post`.
  The emitted book checks `smallM` on both signed gains, requires `amount = 0` when `asset = 0`,
  and returns all 17 outputs `[0, lamports, amount, tx0..3, nonce, slot, account0..3, instance0..3]`
  checked by `Closing.boundProg` (lane 18).
- Payment (`--mosaic-payment-leg`) uses the same ABI. Its proof also opens
  the transaction salt to the exact state change and both custody gains.

The four terms of the closing key are the complete `SSQMOSVK1` digest. The descriptor of this
book binds the layout and the circuit independently. Soundness of the emitted book is proved in
`PanZk.Zkvm.SolanaSquaredMosaicLegSound`.
-/

namespace PanZk.Zkvm.SolanaSquared.MosaicLeg

open Dsig.Compiler SlabCircuit
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

abbrev Wire := W .u64

def bounded (c : SlabCircuit) : Bool :=
  let ok := fun (l : SlabLin) => l.terms.all fun t => decide (t.1 < c.numWords)
  c.pubIoWords.all (fun i => decide (i < c.numWords)) &&
  c.allAndRows.all (fun r => ok r.a && ok r.b && ok r.c) &&
  c.mulRows.all (fun r => ok r.lhs && ok r.rhs && ok r.lo && ok r.hi)

/-- The four 64-bit little-endian words of a call-free circuit's `SSQMOSVK1` digest. -/
def mosaicTerms (c : SlabCircuit) : Dg :=
  let vk := MosaicVk.circuitMosaicVk ⟨c, []⟩
  let w := fun i => MosaicVkRegistry.packWord64LE ((vk.drop i).take 8)
  ⟨w 0, w 8, w 16, w 24⟩

/-- Length-prefixed 4-word digest chain over a state word vector, with zero padding in the
final 4-word block. -/
def mosaicStateRoot (H : Comp) (xs : List Word) : Dg :=
  let w := fun i => xs.getD i 0#64
  chainFrom H ⟨w64 xs.length, 0#64, 0#64, 0#64⟩
    ((List.range ((xs.length + 3) / 4)).map fun i =>
      ⟨w (4 * i), w (4 * i + 1), w (4 * i + 2), w (4 * i + 3)⟩)

/-- Lower a `SlabShiftOp` into `SemM` operations that stay within `WPRG` v1's
two-byte shift tags (`ShiftOp.encodeTag` only preserves `rsm` fields with
`rot = 0`, `k = 6`, `start = 0`, so general `rsm` is expanded via `rotr64`,
`sar`, and `andW` with `m.bits`). -/
def shiftTerm (x : Wire) : SlabShiftOp → SemM Wire
  | .id => pure x
  | .rsm rot ash m => do
    let r ← if rot.val == 0 then pure x else
      emitW .u64 (.shift x.id (.rotr64 (UInt8.ofNat rot.val)))
    let s ← if ash.val == 0 then pure r else
      emitW .u64 (.shift r.id (.sar (UInt8.ofNat ash.val)))
    andW s (← constW m.bits)
  | op => emitW .u64 (.shift x.id (WordCompile.slabShiftToWord op))

/-- The two shift tags in the expansion have exactly the SLBC semantics.
This includes arithmetic shifts of negative words and masks across bit 63. -/
theorem expanded_rsm (x : BitVec 64) (r a : Fin 64) (m : MaskCode) :
    ((WordCompile.ShiftOp.sar (UInt8.ofNat a.val)).eval
      ((WordCompile.ShiftOp.rotr64 (UInt8.ofNat r.val)).eval x) &&& m.bits) =
    (SlabShiftOp.rsm r a m).eval x := by
  simp only [WordCompile.ShiftOp.eval, SlabShiftOp.eval, UInt8.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (show r.val < 256 by omega), Nat.mod_eq_of_lt r.isLt,
    Nat.mod_eq_of_lt (show a.val < 256 by omega), Nat.min_eq_left (by omega)]

#assert_std_axioms expanded_rsm

def linearGo (w : Nat → Wire) (acc : Wire) : List (Nat × SlabShiftOp) → SemM Wire
  | [] => pure acc
  | (i, op) :: rest => do
    let v ← shiftTerm (w i) op
    let a ← xorW acc v
    linearGo w a rest

def linear (w : Nat → Wire) (l : SlabLin) : SemM Wire := do
  let a ← constW l.constWord
  linearGo w a l.terms

def checkAndRows (w : Nat → Wire) : List SlabAndRow → SemM Unit
  | [] => pure ()
  | r :: rs => do
    requireEqW (← andW (← linear w r.a) (← linear w r.b)) (← linear w r.c)
    checkAndRows w rs

def checkMulRows (w : Nat → Wire) : List SlabMul64Row → SemM Unit
  | [] => pure ()
  | r :: rs => do
    let (lo, hi) ← ProofFission.Book.mulW (← linear w r.lhs) (← linear w r.rhs)
    requireEqW lo (← linear w r.lo)
    requireEqW hi (← linear w r.hi)
    checkMulRows w rs

def checkRows (c : SlabCircuit) (w : Nat → Wire) : SemM Unit := do
  checkAndRows w c.allAndRows
  checkMulRows w c.mulRows

def commitGo (w : Nat → Wire) (d : DW) : List Nat → SemM DW
  | [] => pure d
  | i :: is => do
    let j := 4 * i
    let d' ← hashD d ⟨w j, w (j + 1), w (j + 2), w (j + 3)⟩
    commitGo w d' is

/-- State length and the words in order, with zero padding in the final block. -/
def commit (words : List Wire) (zero : Wire) : SemM DW := do
  let n ← constW (BitVec.ofNat 64 words.length)
  let d : DW := ⟨n, zero, zero, zero⟩
  let a := words.toArray
  let w := fun i => a[i]?.getD zero
  commitGo w d (List.range ((words.length + 3) / 4))

def packOutsGo (tail : Wire) : List Wire → SemM Wire
  | [] => pure tail
  | x :: xs => do
    let c ← consAllocW x tail
    packOutsGo c.fromConsPtr xs

/-- Pack the return value of a state book: settled root pointer followed by the
cons-list of output words in order. -/
def packOuts (post : DW) (outs : List Wire) (zero : Wire) : SemM Wire := do
  let root ← allocD post
  let tail ← packOutsGo zero outs.reverse
  let ret ← consAllocW root.fromHashPtr tail
  return ret.fromConsPtr

def readWordsGo (acc : Array Wire) : List Nat → SemM (Array Wire)
  | [] => pure acc
  | i :: is => do
    let p ← constW (BitVec.ofNat 64 i)
    let (lo, hi) ← consReadW p.toConsPtr
    readWordsGo ((acc.push lo).push hi) is

/-- Number of trailing context words immediately before `pre ++ post` in bound port layout:
`tx[4] ++ [nonce, slot] ++ account[4] ++ instance[4] ++ [lamports, amount]`. -/
def boundContextWords : Nat := 16

/-- The signed transaction uses `tx_of(salt, [], [account, payer])`, or
`[account]` alone. The payer signs its own leg, so the salt must bind
the other leg. Read the descriptor-names digest and optional peer after
the padded circuit witness, and derive `vk = boundKey(names, terms, asset)`
in-circuit from the circuit's pinned `SSQMOSVK1` (`dwAt 6`) and `asset` so
no other circuit or asset can satisfy a payment signed for this key. -/
def checkPayment (n : Nat) (pub : Nat → Wire) (asset : UInt64) (post : DW) (zero : Wire) : SemM Unit := do
  let pair := fun (i : Nat) => do
    let p ← constW (BitVec.ofNat 64 (2 * ((n + 3) / 4) + i))
    consReadW p.toConsPtr
  let (n0, n1) ← pair 0
  let (n2, n3) ← pair 1
  let (p0, p1) ← pair 2
  let (p2, p3) ← pair 3
  let empty : DW := ⟨zero, zero, zero, zero⟩
  let acct : DW := ⟨pub 6, pub 7, pub 8, pub 9⟩
  let tx : DW := ⟨pub 0, pub 1, pub 2, pub 3⟩
  let id ← constW (BitVec.ofNat 64 asset.toNat)
  let head ← constW 23#64
  let tail ← constW 19#64
  let vk ← chainM ⟨head, id, zero, zero⟩ ([⟨n0, n1, n2, n3⟩, dwAt 6] ++ List.replicate keyDepth ⟨tail, zero, zero, zero⟩)
  let tag ← constW 0x3154524f50515353#64 -- SSQPORT1
  let salt ← chainM empty [⟨tag, zero, zero, zero⟩, acct, vk, dwAt 2, post,
    ⟨pub 4, pub 14, id, pub 15⟩]
  let alone ← chainM empty [← hashD salt empty, acct]
  let both ← hashD alone ⟨p0, p1, p2, p3⟩
  sameD tx (← muxD (← eqDM tx alone) alone both)

def entry (c : SlabCircuit) (states : Nat) (asset : Option UInt64) (payment : Bool := false) : SemM Wire := do
  let zero ← constW 0#64
  let t := mosaicTerms c
  sameD (dwAt 6) ⟨← constW t.a, ← constW t.b, ← constW t.c, ← constW t.d⟩
  let values ← readWordsGo #[] (List.range ((c.numWords + 1) / 2))
  let w := fun i => values[i]?.getD zero
  checkRows c w
  let start := c.pubIoWords.length - 2 * states
  let both := (c.pubIoWords.drop start).map w
  sameD (dwAt 2) (← commit (both.take states) zero)
  let post ← commit (both.drop states) zero
  match asset with
  | none =>
    -- Closing.legM (lane 14) reads outputs 1 and 2 as signed gains; state-only fixes both to zero.
    packOuts post [zero, zero, zero] zero
  | some a =>
    -- Closing.boundProg (lane 18, StateAbi ⟨4, 17⟩):
    -- public = args ++ tx4 ++ [nonce, slot] ++ account4 ++ instance4 ++ [lamports, amount] ++ pre ++ post
    -- outs   = [0, lamports, amount, tx0..3, nonce, slot, account0..3, instance0..3]
    let pub := fun off => w (c.pubIoWords.getD (start - boundContextWords + off) 0)
    let cash := pub 14
    let amount := pub 15
    smallM cash
    smallM amount
    if a == 0 then requireEqW amount zero
    if payment then checkPayment c.numWords pub a post zero
    packOuts post
      [zero, cash, amount,
       pub 0, pub 1, pub 2, pub 3,
       pub 4, pub 5,
       pub 6, pub 7, pub 8, pub 9,
       pub 10, pub 11, pub 12, pub 13]
      zero

def mosaicBook (c : SlabCircuit) (states : Nat) (asset : Option UInt64) (payment : Bool := false) : SemBook := {
  name := if payment then "ssq_mosaic_payment_v1" else if asset.isSome then "ssq_mosaic_port_leg_v1" else "ssq_mosaic_leg_v1"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [SemM.regionC 0 "ssq_mosaic_leg" 1 8 (entry c states asset payment)]
}

def mosaicAbi (asset : Option UInt64) : StateAbi :=
  if asset.isSome then ⟨4, 17⟩ else ⟨4, 3⟩

def emit (source : String) (states : Nat) (dest : String) (asset : Option UInt64 := none) (payment := false) : IO Unit := do
  let bytes ← IO.FS.readBinFile source
  let some c := decodeSlabCircuitSlbc bytes | throw (IO.userError "expected SLBC v1 or v2")
  unless encodeSlabCircuitSlbc c == bytes do throw (IO.userError "noncanonical circuit")
  unless states > 0 && 2 * states ≤ c.pubIoWords.length do
    throw (IO.userError "expected arguments followed by two equal-size states")
  if asset.isSome && c.pubIoWords.length < 2 * states + boundContextWords then
    throw (IO.userError "expected 16 bound context and gain words before both states")
  unless c.shoutTables.isEmpty && c.allShoutReads.isEmpty && bounded c do
    throw (IO.userError "expected a bounded circuit without table lookups")
  IO.FS.writeBinFile dest (encodeStateBook (mosaicBook c states asset payment) (mosaicAbi asset))

end PanZk.Zkvm.SolanaSquared.MosaicLeg
