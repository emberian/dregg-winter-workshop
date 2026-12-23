-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Moe.Private

/-! `emit-moe-private EXPERTS FEATURES ACTIVATIONS FILE`: the circuit of `Dreggference.Moe.Private` for that many experts and that many
features and activations, both multiples of 32. -/

open Dreggference.Moe.Private

def main : List String → IO Unit
  | [e, d, h, file] => do
    let some e := e.toNat? | throw (IO.userError "experts")
    let some d := d.toNat? | throw (IO.userError "features")
    let some h := h.toNat? | throw (IO.userError "activations")
    unless 0 < e ∧ d % 32 = 0 ∧ h % 32 = 0 ∧ d / 32 ≤ 2 ^ 20 ∧ h / 32 ≤ 2 ^ 5 do throw (IO.userError "a shape")
    let c := circuit ⟨e - 1, d / 32, h / 32⟩
    IO.FS.writeBinFile file (Dsig.Compiler.SlabCircuit.encodeSlabCircuitSlbc c)
    IO.println s!"{c.numWords} words, {c.andRows.length} rows"
  | _ => throw (IO.userError "emit-moe-private EXPERTS FEATURES ACTIVATIONS FILE")
