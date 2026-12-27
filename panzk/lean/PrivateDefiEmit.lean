-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.RootFlowAdmission
import PanZk.Pool.FlowKeeperSettle
import PanZk.Pool.FlowSelfSettle
import PanZk.Pool.FlowOrderAdmissionCompact
import PanZk.Pool.FrozenEscape
import PanZk.Pool.SwapClearSlabEmit
import PanZk.Zkvm.BlindCombinatorialClearing
import PanZk.Zkvm.DispatchCircuit
import PanZk.Zkvm.PartitionSplit
import PanZk.Zkvm.ProofFission.Program
import PanZk.Zkvm.MosaicVkRegistry
import PanZk.Zkvm.SolanaSquaredFold

/-! `private-defi-emit clear N OUT.slbc OUT.kept`: `PanZk.Pool.SwapClear.clearKey N`, and for each of its words the word of
`clearCircuit N` it is (`u32`, little-endian).
`private-defi-emit settle N OUT.slbc OUT.kept`: the same of `PanZk.Pool.FlowKeeperSettle.settleKey N` and `settleCircuit N`.
`private-defi-emit self-settle OUT.slbc OUT.kept`: the same of `PanZk.Pool.FlowSelfSettle.selfKey` and `selfCircuit`.
`private-defi-emit escape-note OUT.slbc OUT.kept`, `escape-leg OUT.slbc OUT.kept`: what leaves a frozen vault, the same of `PanZk.Pool.FrozenEscape.noteKey` and `legKey`.
`private-defi-emit flow-order-admit-compact OUT.slbc OUT.kept`: the packed SLBC4 template
and offsets of the verifier's weights (u32 LE) of `FlowOrderAdmission.Compact`.
`private-defi-emit dispatch DIR`: `PanZk.Zkvm.SolanaSquared.ShieldedDispatch.planCircuit` and `sumCircuit` of each of `planShapes` and `sumShapes`,
`DIR/dispatch_plan_TxB_P.slbc` and `DIR/dispatch_sum_CxM.slbc`.
`private-defi-emit split DIR`: `PanZk.Zkvm.SolanaSquared.PartitionMarket.Split.splitCircuit` of each of its `sizes`, `DIR/split_N.slbc`. -/

def emit (name out : String) (c : Dsig.Compiler.SlabCircuit.SlabCircuit) : IO UInt32 := do
  let bytes := Dsig.Compiler.SlabCircuit.encodeSlabCircuitSlbc c
  IO.FS.writeBinFile out bytes
  IO.println s!"{name}: words={c.numWords} pubIo={c.pubIoWords.length} andRows={c.andRows.length} mulRows={c.mulRows.length} bytes={bytes.size}"
  return 0

/- The admission key has long runs of identical gadgets on consecutive wires. Keep
   canonical SLBC and u32 indices as the underlying formats. For the embedded
   files only, store runs of u16s with zero second difference modulo 65536.
   FLAD, expanded byte count, then (byte count, byte distance) pairs, all u32 LE.
   Distance zero introduces literal bytes. Otherwise a word is twice the word
   one distance back minus the word two distances back. See flow_admit.rs. -/
private def halfWord (b : ByteArray) (i : Nat) : UInt16 :=
  b[i]!.toUInt16 ||| (b[i+1]!.toUInt16 <<< 8)

private def packAdmission (b : ByteArray) : ByteArray := Id.run do
  let header := Dsig.Compiler.SlabCircuit.pushU32LE
  let mut out := header "FLAD".toUTF8 b.size
  let mut start := 0
  for i in [0:b.size / 2] do
    let at_ := 2 * i
    if at_ < start then continue
    -- Hints only: chain block, two inequalities, three and sixteen cuts, sum term, index.
    -- Every predicted word is checked, so changes of layout cost only space.
    for d in [73242, 228, 144, 768, 52, 4] do
      if 2 * d > at_ then continue
      let mut stop := at_
      for j in [i:b.size / 2] do
        let k := 2 * j
        if halfWord b k + halfWord b (k - 2 * d) != 2 * halfWord b (k - d) then break
        stop := k + 2
      if stop - at_ < 20 then continue
      if start < at_ then
        out := header (header out (at_ - start)) 0 ++ b.extract start at_
      out := header (header out (stop - at_)) d
      start := stop
      break
  if start < b.size then out := header (header out (b.size - start)) 0 ++ b.extract start b.size
  return out

-- Build the chosen circuit only after mode dispatch. A closed circuit value would
-- otherwise initialize both production circuits even for a tiny clearing or split.
@[noinline] private def emitBank {α : Type} (name out : String)
    (body : Dsig.Compiler.SlabDsl.WVec 4 → Dsig.Compiler.SlabDsl.SlabM α)
    (base blocks : Nat) : IO UInt32 :=
  emit name out (Dsig.Compiler.SlabHashBank.withBank 4 body base blocks)

open PanZk.Zkvm.BlindCombinatorialClearing
open PanZk.Pool

/- The packed public clearing is fixed at 48 channel tiers and three goods.
Read the very same SLRN advice as Shape.report. The stock one-region lowering
would repeat the arithmetic of a tier 48 times in the verifier descriptor.
Here a lane checks four tiers, the smallest group preserving alignment of
both nine-word tier records and four-word commitment blocks. -/
namespace PanZk.Zkvm.BlindCombinatorialClearing.AccountBook

open Dsig.Compiler
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold (wordM)

private abbrev Wire := W .u64
private def shape : Shape := ⟨48, 3⟩

private def smallProduct (x y zero bound : Wire) : SemM Wire := do
  let (lo, hi) ← ProofFission.Book.mulW x y
  requireEqW hi zero
  requireLtW lo bound
  return lo

private def absorb (acc : DW) (words : List Wire) (zero : Wire) : SemM DW := do
  let mut d := acc
  for i in [0:words.length/4] do
    let w := fun j => words.getD (4*i+j) zero
    d ← hashD d ⟨w 0, w 1, w 2, w 3⟩
  return d

/-- The first 20 fixed words fill five blocks. Carry the 21st into the
tier loop. The second argument of a lane counts groups left, including it. -/
private def start : SemM Wire := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let vk := MosaicVk.circuitMosaicVk shape.report
  let part := fun i => constW (MosaicVkRegistry.packWord64LE ((vk.drop i).take 8))
  sameD (dwAt 6) ⟨← part 0, ← part 8, ← part 16, ← part 24⟩
  requireEqW (← wordM zero 0) one
  requireEqW (← wordM zero 1) zero
  let denom ← wordM zero 2
  let scale ← wordM zero 3
  requireLtW zero denom
  requireLtW zero scale
  let bound ← constW 0x1000000000000000#64
  let total ← smallProduct denom scale zero bound
  let mut sum := zero
  for j in [0:3] do
    let price ← wordM zero (Shape.priceIdx j)
    requireLeW price total
    sum ← sum +w price
  requireEqW sum total
  let n ← constW 506#64
  let first ← (shape.fixedWords.take 21).mapM (wordM zero)
  let d ← absorb ⟨n, zero, zero, zero⟩ first zero
  let p ← constW (BitVec.ofNat 64 (shape.pubCount / 2))
  callW one p (← constW 12#64) ((dwAt 2).wires ++ d.wires ++ [first.getD 20 zero, zero, zero, zero])

/-- Complementary slackness on every tier. Compare unsigned sides of
denom * (positive - negative limit) against target price - source price.
Each side sums four values below 2^60. Each net sums at most 48 signed
quantities below 2^56, so equality of the words at zero is exact. -/
private def tiers : SemM Wire := do
  let p ← arg0W
  let n ← arg1W
  let zero ← constW 0#64
  let one ← constW 1#64
  let bound ← constW 0x1000000000000000#64
  let quantity ← constW 0x100000000000000#64
  let denom ← wordM zero 2
  let prices ← (List.range 3).mapM fun j => wordM zero (Shape.priceIdx j)
  let mut net := [← carryInW 9, ← carryInW 10, ← carryInW 11]
  let mut fixed := [← carryInW 8]
  for i in [0:4] do
    let read := fun off => wordM p (shape.pubCount % 2 + i * shape.stride + off)
    let cap ← read 0
    let fill ← read 1
    let pos ← read 3
    let neg ← read 4
    requireLtW cap quantity
    requireLeW fill cap
    fixed := fixed ++ [cap, pos, neg]
    let mut lhs ← smallProduct denom pos zero bound
    let mut rhs ← smallProduct denom neg zero bound
    for j in [0:3] do
      let off := shape.cell 0 (j+1) + 8 - shape.start 0
      let a ← read off
      let b ← read (off+1)
      fixed := fixed ++ [a, b]
      requireLeW a one
      requireLeW b one
      let into ← neZeroW a
      let from_ ← neZeroW b
      let price := prices.getD j zero
      lhs ← lhs +w (← muxW from_ price zero)
      rhs ← rhs +w (← muxW into price zero)
      let bought ← (net.getD j zero) +w (← muxW into fill zero)
      let next ← bought -w (← muxW from_ fill zero)
      net := net.set j next
    requireEqW fill (← muxW (← ltW rhs lhs) cap fill)
    requireEqW fill (← muxW (← ltW lhs rhs) zero fill)
  let d ← absorb (dwAt 6) fixed zero
  let left ← n -w one
  let more ← neZeroW left
  let carry := (dwAt 2).wires ++ d.wires ++ [fixed.getD 36 zero] ++ net
  let next ← withGuard more (do
    let q ← addKW p (BitVec.ofNat 64 (2 * shape.stride))
    callNextW one q left carry)
  let done ← withGuard (← ~w more) (do
    for x in net do requireEqW x zero
    callW (← constW 2#64) zero zero (carry.take 9))
  muxW more next done

/-- Hash the identical fixed prefix into both statements. The pending
suffix is all zeros. The cleared suffix contains the phase, denominator,
three prices and every fill in order. No custody port is touched. -/
private def finish : SemM Wire := do
  let zero ← constW 0#64
  let x ← carryInW 8
  let pending ← absorb (dwAt 6) (x :: List.replicate 55 zero) zero
  sameD pending (dwAt 2)
  let result ← shape.results.mapM (wordM zero)
  let post ← absorb (dwAt 6) (x :: result ++ [zero, zero]) zero
  let root ← allocD post
  -- The first unused note word is the number of co-signed account
  -- claims. Lane 16 compares it and the receipt with the orders proof.
  let payments ← wordM zero 27
  requireLeW (← constW 2#64) payments
  requireLeW payments (← constW 8#64)
  let d ← consAllocW post.d zero
  let c ← consAllocW post.c d.fromConsPtr
  let b ← consAllocW post.b c.fromConsPtr
  let a ← consAllocW post.a b.fromConsPtr
  let amount ← consAllocW zero a.fromConsPtr
  let cash ← consAllocW zero amount.fromConsPtr
  let count ← consAllocW payments cash.fromConsPtr
  let ret ← consAllocW root.fromHashPtr count.fromConsPtr
  return ret.fromConsPtr

def emitBook (dest : String) : IO Unit := do
  unless shape.pending.length == 506 && shape.pubCount % 2 == 1 && shape.stride == 65 do
    throw (IO.userError "changed root clearing layout")
  let b : SemBook := {
    name := "root_clearing_48x3_v1"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := [SemM.regionC 0 "root_start" 1 8 start, SemM.regionC 1 "root_tiers" 1 12 tiers,
      SemM.regionC 2 "root_finish" 1 9 finish] }
  unless checkBookAnchors b 0 do throw (IO.userError "invalid clearing book anchors")
  IO.FS.writeBinFile dest (encodeStateBook b ⟨4, 7⟩)

end PanZk.Zkvm.BlindCombinatorialClearing.AccountBook

def main (args : List String) : IO UInt32 := do
  match args with
  | ["root-admission", out] =>
    emitBank "root order admission" out RootFlowAdmission.relationBodyM RootFlowAdmission.admitBankBase RootFlowAdmission.admitBankBlocks
  | ["flow-dealer", out] =>
    emitBank "flow dealer" out Dealer.relationBodyM Dealer.dealerBankBase Dealer.dealerBankBlocks
  | ["root-clearing-book", dest] => do
    AccountBook.emitBook dest
    return 0
  | ["root-clearing", slots, goods, circuit, order] =>
    let some n := slots.toNat? | throw (IO.userError "expected a channel-tier count")
    let some k := goods.toNat? | throw (IO.userError "expected a good count")
    unless n > 0 && n ≤ 256 && k > 0 do throw (IO.userError "invalid packed book dimensions")
    let s : PanZk.Zkvm.BlindCombinatorialClearing.Shape := ⟨n, k⟩
    let c := s.report
    IO.println s!"root clearing state words: {s.pending.length}"
    let ds := c.schedule s.inputs
    unless c.runOkFast (fun _ => none) s.inputs ds do throw (IO.userError "incomplete aggregate run order")
    IO.FS.writeBinFile order (Dsig.Compiler.SlabCall.encodeRun c (s.inputs.map fun i => (i, i)) ds)
    emit s!"account root clearing {n} by {k}" circuit c.base
  | ["combinatorial", n, k, circuit, order] =>
    let some n := n.toNat? | throw (IO.userError "expected an order count")
    let some k := k.toNat? | throw (IO.userError "expected a good count")
    if n == 0 || k == 0 then throw (IO.userError "empty clearing shape")
    let s : PanZk.Zkvm.BlindCombinatorialClearing.Shape := ⟨n, k⟩
    let some (c, ds) := s.compile | throw (IO.userError "incomplete clearing run order")
    IO.FS.writeBinFile order (Dsig.Compiler.SlabCall.encodeRun c (s.inputs.map fun i => (i, i)) ds)
    emit s!"combinatorial {n} by {k}" circuit c.base
  | ["clear", n, out, words] =>
    let some n := n.toNat? | throw (IO.userError "expected a number of intents")
    let some (key, kept) := PanZk.Pool.SwapClear.clearKey n | throw (IO.userError "the clearing's linear words do not eliminate")
    IO.FS.writeBinFile words (kept.foldl Dsig.Compiler.SlabCircuit.pushU32LE ByteArray.empty)
    emit s!"swap-clear {n}" out key
  | ["settle", n, out, words] =>
    let some n := n.toNat? | throw (IO.userError "expected a number of orders")
    let some (key, kept) := PanZk.Pool.FlowKeeperSettle.settleKey n | throw (IO.userError "the settlement's linear words do not eliminate")
    IO.FS.writeBinFile words (kept.foldl Dsig.Compiler.SlabCircuit.pushU32LE ByteArray.empty)
    emit s!"flow-settle {n}" out key
  | ["self-settle", out, words] =>
    let some (key, kept) := PanZk.Pool.FlowSelfSettle.selfKey | throw (IO.userError "the self-settlement's linear words do not eliminate")
    IO.FS.writeBinFile words (kept.foldl Dsig.Compiler.SlabCircuit.pushU32LE ByteArray.empty)
    emit "flow-self-settle" out key
  | ["escape-note", out, words] =>
    let some (key, kept) := PanZk.Pool.FrozenEscape.noteKey | throw (IO.userError "the linear words of a note's way out do not eliminate")
    IO.FS.writeBinFile words (kept.foldl Dsig.Compiler.SlabCircuit.pushU32LE ByteArray.empty)
    emit "escape-note" out key
  | ["escape-leg", out, words] =>
    let some (key, kept) := PanZk.Pool.FrozenEscape.legKey | throw (IO.userError "the linear words of a leg's way out do not eliminate")
    IO.FS.writeBinFile words (kept.foldl Dsig.Compiler.SlabCircuit.pushU32LE ByteArray.empty)
    emit "escape-leg" out key
  | ["flow-order-admit-compact", out, words] =>
    let (raw, offsets) := FlowOrderAdmission.Compact.emitTemplate ()
    let packed := packAdmission raw
    IO.FS.writeBinFile words (packAdmission offsets)
    IO.FS.writeBinFile out packed
    IO.println s!"flow-order-admit-compact: raw={raw.size} packed={packed.size} weights={offsets.size / 4}"
    return 0
  | ["dispatch", dir] =>
    for (s, p) in PanZk.Zkvm.SolanaSquared.ShieldedDispatch.planShapes do
      let name := s!"dispatch_plan_{s.T}x{s.B}_{p}"
      let _ ← emit name s!"{dir}/{name}.slbc" (PanZk.Zkvm.SolanaSquared.ShieldedDispatch.planCircuit s p)
    for (c, m) in PanZk.Zkvm.SolanaSquared.ShieldedDispatch.sumShapes do
      let name := s!"dispatch_sum_{c}x{m}"
      let _ ← emit name s!"{dir}/{name}.slbc" (PanZk.Zkvm.SolanaSquared.ShieldedDispatch.sumCircuit c m)
    return 0
  | ["split", dir] =>
    for n in PanZk.Zkvm.SolanaSquared.PartitionMarket.Split.sizes do
      let _ ← emit s!"split {n}" s!"{dir}/split_{n}.slbc" (PanZk.Zkvm.SolanaSquared.PartitionMarket.Split.splitCircuit n)
    return 0
  | _ => throw (IO.userError "usage: private-defi-emit root-admission OUT.slbc | flow-dealer OUT.slbc | combinatorial ORDERS GOODS OUT.slbc OUT.slrn | clear N OUT KEPT | settle N OUT KEPT | self-settle OUT KEPT | escape-note OUT KEPT | escape-leg OUT KEPT | flow-order-admit-compact OUT OFFSETS | dispatch DIR | split DIR")
