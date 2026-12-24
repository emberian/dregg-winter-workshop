-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Emitted
import SolanaLift.Vault.OutFrozen

/-!
# The vault's program with the ways out for accounts of keys, for its tests

`handlers` is the table of the program that is deployed, and an instruction goes into it with its proof that it keeps the vault's books (`every_handler`). Those of `OutFrozen` have none yet. This is the same
program with them, so that they can be compared with the Rust program's (`tests/lean_vault/out.rs`). No theorem is about it, and it is not to be deployed.
-/

namespace SolanaLift.Vault.Out
open SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

def handlers : List (Nat × Stm) := (Vault.handlers.map fun (op, s) => if op = Life.opEscape then (op, escape) else (op, s)) ++ [(opUnmade, unmade), (opBelow, below)]

def firstHandler : Nat := fHandlers + parts.length

def main : Stm := .all <| [accounts, must 7 (ne ixl 0), put tagAt (w1 ixd)] ++
  (handlers.zipIdx.map fun ((op, _), i) => .unless (ne (at_ tagAt) (lit op)) (.call (firstHandler + i))) ++
  [need 8 (handlers.map fun (op, _) => eq (at_ tagAt) (lit op))]

def statements : List Stm := [main] ++ (Vault.statements.take fHandlers).drop 1 ++ parts ++ handlers.map (·.2)

/-- The functions of these handlers have the numbers that they are called by. -/
example : [statements[fSigned]?, statements[fKey]?, statements[fRun]?, statements[fSat]?, statements[fTakes]?] = parts.map some ∧ statements[firstHandler]? = handlers[0]?.map (·.2) := by decide +kernel

def build : Except String Assembled := buildOf statements

end SolanaLift.Vault.Out
