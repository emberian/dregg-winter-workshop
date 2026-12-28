-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.RootFlowAdmission
import PanZk.Pool.FlowKeeperSettle
import PanZk.Pool.FlowCharged
import PanZk.Pool.FlowSelfSettle
import PanZk.Pool.FlowOrderAdmissionCompact
import PanZk.Pool.FrozenEscape
import PanZk.Pool.SwapClearSlabEmit
import PanZk.Zkvm.BlindCombinatorialClearing
import PanZk.Zkvm.RootClearingBook
import PanZk.Zkvm.DispatchCircuit
import PanZk.Zkvm.PartitionSplit
import PanZk.Zkvm.ProofFission.Program
import PanZk.Zkvm.MosaicVkRegistry
import PanZk.Zkvm.SolanaSquaredFold

/-! `private-defi-emit clear N OUT.slbc OUT.kept`: `PanZk.Pool.SwapClear.clearKey N`, and for each of its words the word of
`clearCircuit N` it is (`u32`, little-endian).
`private-defi-emit settle N OUT.slbc OUT.kept`: the same of `PanZk.Pool.FlowKeeperSettle.settleKey N` and `settleCircuit N`.
`private-defi-emit self-settle OUT.slbc OUT.kept`: the same of `PanZk.Pool.FlowSelfSettle.selfKey` and `selfCircuit`.
`private-defi-emit self-settle-words OUT.slbc OUT.kept`: the same of `PanZk.Pool.FlowSelfSettle.selfWordKey` and `SlabMulWords.expand selfCircuit`,
which has no multiplication rows.
`private-defi-emit escape-note OUT.slbc OUT.kept`, `escape-note-wide OUT.slbc OUT.kept`, `escape-leg OUT.slbc OUT.kept`: what leaves a frozen vault, the same of
`PanZk.Pool.FrozenEscape.noteKey`, `wideNoteKey` and `legKey`.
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
  | ["charged-settle", out, words] =>
    let some (key, kept) := PanZk.Pool.FlowKeeperSettle.chargedKey | throw (IO.userError "the charged settlement does not eliminate")
    IO.FS.writeBinFile words (kept.foldl Dsig.Compiler.SlabCircuit.pushU32LE ByteArray.empty)
    emit "charged flow settlement" out key
  | ["settle", n, out, words] =>
    let some n := n.toNat? | throw (IO.userError "expected a number of orders")
    let some (key, kept) := PanZk.Pool.FlowKeeperSettle.settleKey n | throw (IO.userError "the settlement's linear words do not eliminate")
    IO.FS.writeBinFile words (kept.foldl Dsig.Compiler.SlabCircuit.pushU32LE ByteArray.empty)
    emit s!"flow-settle {n}" out key
  | ["self-settle", out, words] =>
    let some (key, kept) := PanZk.Pool.FlowSelfSettle.selfKey | throw (IO.userError "the self-settlement's linear words do not eliminate")
    IO.FS.writeBinFile words (kept.foldl Dsig.Compiler.SlabCircuit.pushU32LE ByteArray.empty)
    emit "flow-self-settle" out key
  | ["self-settle-words", out, words] =>
    let some (key, kept) := PanZk.Pool.FlowSelfSettle.selfWordKey | throw (IO.userError "the self-settlement has no form in word rows")
    unless key.mulRows.isEmpty do throw (IO.userError "a multiplication row is left")
    IO.FS.writeBinFile words (kept.foldl Dsig.Compiler.SlabCircuit.pushU32LE ByteArray.empty)
    emit "flow-self-settle words" out key
  | ["escape-note", out, words] =>
    let some (key, kept) := PanZk.Pool.FrozenEscape.noteKey | throw (IO.userError "the linear words of a note's way out do not eliminate")
    IO.FS.writeBinFile words (kept.foldl Dsig.Compiler.SlabCircuit.pushU32LE ByteArray.empty)
    emit "escape-note" out key
  | ["escape-note-wide", out, words] =>
    let some (key, kept) := PanZk.Pool.FrozenEscape.wideNoteKey | throw (IO.userError "the linear words of a note's way out of a grown tree do not eliminate")
    IO.FS.writeBinFile words (kept.foldl Dsig.Compiler.SlabCircuit.pushU32LE ByteArray.empty)
    emit "escape-note-wide" out key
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
  | _ => throw (IO.userError "usage: private-defi-emit root-admission OUT.slbc | flow-dealer OUT.slbc | combinatorial ORDERS GOODS OUT.slbc OUT.slrn | clear N OUT KEPT | settle N OUT KEPT | charged-settle OUT KEPT | self-settle OUT KEPT | escape-note OUT KEPT | escape-leg OUT KEPT | flow-order-admit-compact OUT OFFSETS | dispatch DIR | split DIR")
