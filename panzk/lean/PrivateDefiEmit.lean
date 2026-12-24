-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.SwapClearSlabEmit
import PanZk.Zkvm.DispatchCredit
import PanZk.Zkvm.PartitionSplit
import PanZk.Zkvm.PrivateRunCircuit
import Dsig.Emit.TurboShake

/-! `private-defi-emit clear N OUT.slbc OUT.kept`: `PanZk.Pool.SwapClear.clearKey N`, and for each of its words the word of
`clearCircuit N` it is (`u32`, little-endian).
`private-defi-emit link ARGS MORE OUT.slbc`: `PanZk.Zkvm.PrivateRun.linkCircuit` of `layout ARGS MORE`.
`private-defi-emit credit OUT.slbc`: `PanZk.Zkvm.SolanaSquared.DispatchCredit.creditCircuit`.
`private-defi-emit split DIR`: `PanZk.Zkvm.SolanaSquared.PartitionMarket.Split.splitCircuit` of each of its `sizes`, `DIR/split_N.slbc`. -/

/-- `PrivateRun.H`, compiled. -/
def hash (a b : List (BitVec 64)) : List (BitVec 64) :=
  let bytes := (a ++ b).flatMap fun w => (List.range 8).map fun i => UInt8.ofNat (w.toNat / 2 ^ (8 * i) % 256)
  let out := Dsig.Emit.turboShake256List bytes 0x1f 32
  (List.range 4).map fun i => (List.range 8).foldl (fun w j => w ||| (BitVec.ofNat 64 (out.getD (8 * i + j) 0).toNat <<< (8 * j))) 0#64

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
  | ["link", a, m, out] =>
    let some a := a.toNat? | throw (IO.userError "expected a number of arguments")
    let some m := m.toNat? | throw (IO.userError "expected a number of blocks")
    emit s!"private-run-link {a} {m}" out (PanZk.Zkvm.PrivateRun.linkCircuit (PanZk.Zkvm.PrivateRun.layoutWith hash a m))
  | ["credit", out] => emit "dispatch-credit" out PanZk.Zkvm.SolanaSquared.DispatchCredit.creditCircuit
  | ["split", dir] =>
    for n in PanZk.Zkvm.SolanaSquared.PartitionMarket.Split.sizes do
      let _ ← emit s!"split {n}" s!"{dir}/split_{n}.slbc" (PanZk.Zkvm.SolanaSquared.PartitionMarket.Split.splitCircuit n)
    return 0
  | _ => throw (IO.userError "usage: private-defi-emit clear N OUT KEPT | link ARGS MORE OUT | credit OUT | split DIR")
