-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.SwapClearSlabEmit
import PanZk.Zkvm.PrivateRunCircuit
import Dsig.Emit.TurboShake

/-! `private-defi-emit clear N OUT.slbc`: `PanZk.Pool.SwapClear.clearCircuit N`.
`private-defi-emit link ARGS MORE OUT.slbc`: `PanZk.Zkvm.PrivateRun.linkCircuit` of `layout ARGS MORE`. -/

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
  | ["clear", n, out] =>
    let some n := n.toNat? | throw (IO.userError "expected a number of intents")
    emit s!"swap-clear {n}" out (PanZk.Pool.SwapClear.clearCircuit n)
  | ["link", a, m, out] =>
    let some a := a.toNat? | throw (IO.userError "expected a number of arguments")
    let some m := m.toNat? | throw (IO.userError "expected a number of blocks")
    emit s!"private-run-link {a} {m}" out (PanZk.Zkvm.PrivateRun.linkCircuit (PanZk.Zkvm.PrivateRun.layoutWith hash a m))
  | _ => throw (IO.userError "usage: private-defi-emit clear N OUT | link ARGS MORE OUT")
