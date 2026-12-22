-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.InferenceGateComplete

/-!
# `panzk-gate-emit OUT_DIR`: the circuits of a gate account's key

`gate_settle`, `gate_fallback` and `gate_release` (`InferenceGateCircuit`), each as `SLBC`, which the prover and the kernel's
verifier load, and as `WPRG`, whose rows the prover runs for the witness. The gate is `lamportGate`.
-/

namespace PanZk.Zkvm.InferenceGateEmit
open PanZk.Zkvm.WithdrawalScreen PanZk.Zkvm.InferenceGateCell PanZk.Zkvm.InferenceGateCircuit
open Dsig.Compiler.SlabCircuit (SlabCircuit encodeSlabCircuitSlbc)
set_option autoImplicit false

/-- The withdrawal screen over lamports: thresholds of 10 and 100 SOL. -/
def lamportPolicy : Model := { policy with sizes := [10 * 10 ^ 9, 100 * 10 ^ 9] }

/-- A held withdrawal waits 32 slots of the ledger, and a late fallback leaves 16. -/
def lamportGate : Setup where
  model := lamportPolicy
  ok := by decide
  lock := 32
  review := 16
  lock_pos := by decide
  lock_lt := by decide
  review_lt := by decide

/-- 27 public words, then the nine words of the cell that the prover brings. -/
def inputWords : Nat := 36

def circuits : List (String × SlabCircuit) :=
  [("gate_settle", settleCircuit lamportGate), ("gate_fallback", fallbackCircuit lamportGate), ("gate_release", releaseCircuit)]

def main (args : List String) : IO UInt32 := do
  let [dir] := args | IO.eprintln "usage: panzk-gate-emit OUT_DIR"; return 2
  for (name, c) in circuits do
    IO.FS.writeBinFile s!"{dir}/{name}.slbc" (encodeSlabCircuitSlbc c)
    IO.FS.writeBinFile s!"{dir}/{name}.wprg" (PanZk.Pool.PoolSpend.encodeSlabCircuitWprg c inputWords 0 0)
    IO.println s!"{name}: {c.numWords} words, {c.andRows.length} rows"
  return 0

end PanZk.Zkvm.InferenceGateEmit

def main := PanZk.Zkvm.InferenceGateEmit.main
