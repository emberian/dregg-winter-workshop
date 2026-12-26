-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowKeeperSettle
import PanZk.Pool.FlowSelfSettle
import PanZk.Pool.FlowOrderAdmission
import PanZk.Pool.SwapClearSlabEmit
import PanZk.Zkvm.DispatchCircuit
import PanZk.Zkvm.PartitionSplit

/-! `private-defi-emit clear N OUT.slbc OUT.kept`: `PanZk.Pool.SwapClear.clearKey N`, and for each of its words the word of
`clearCircuit N` it is (`u32`, little-endian).
`private-defi-emit settle N OUT.slbc OUT.kept`: the same of `PanZk.Pool.FlowKeeperSettle.settleKey N` and `settleCircuit N`.
`private-defi-emit self-settle OUT.slbc OUT.kept`: the same of `PanZk.Pool.FlowSelfSettle.selfKey` and `selfCircuit`.
`private-defi-emit flow-order-admit OUT.slbc OUT.kept`: the same of `PanZk.Pool.FlowOrderAdmission.admitKey` and `admitCircuit`.
`private-defi-emit dispatch DIR`: `PanZk.Zkvm.SolanaSquared.ShieldedDispatch.planCircuit` and `sumCircuit` of each of `planShapes` and `sumShapes`,
`DIR/dispatch_plan_TxB_P.slbc` and `DIR/dispatch_sum_CxM.slbc`.
`private-defi-emit split DIR`: `PanZk.Zkvm.SolanaSquared.PartitionMarket.Split.splitCircuit` of each of its `sizes`, `DIR/split_N.slbc`. -/

def emit (name out : String) (c : Dsig.Compiler.SlabCircuit.SlabCircuit) : IO UInt32 := do
  let bytes := Dsig.Compiler.SlabCircuit.encodeSlabCircuitSlbc c
  IO.FS.writeBinFile out bytes
  IO.println s!"{name}: words={c.numWords} pubIo={c.pubIoWords.length} andRows={c.andRows.length} mulRows={c.mulRows.length} bytes={bytes.size}"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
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
  | ["flow-order-admit", out, words] =>
    let some (key, kept) := PanZk.Pool.FlowOrderAdmission.admitKey | throw (IO.userError "the flow admission circuit's linear words do not eliminate")
    IO.FS.writeBinFile words (kept.foldl Dsig.Compiler.SlabCircuit.pushU32LE ByteArray.empty)
    emit "flow-order-admit" out key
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
  | _ => throw (IO.userError "usage: private-defi-emit clear N OUT KEPT | settle N OUT KEPT | self-settle OUT KEPT | flow-order-admit OUT KEPT | dispatch DIR | split DIR")
