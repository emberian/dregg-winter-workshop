-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.Show
import SolanaLift.Shown.Child
import SolanaLift.Shown.Notes

/-!
# The claims' instructions

What the proof of a batch leaves to be claimed is established by these (`dsig_solana_wire::claim_run`). `Kept` says where their functions write, `Foot` what a run of one did to each account. That an account of
claims has the digest of what its calls found (`L1Claims.Call.finds`) is not proved; `tests/lean_vault/claims.rs` compares each with the Rust program.
-/

namespace SolanaLift.Shown
open SolanaLift.Vault

set_option autoImplicit false

/-- The functions, in the order of their numbers from `fBase` on. -/
def functions : List Stm := [signedF, expF, cmdF, satisfiedF, appF, bitsF, numberF, goalF] ++ messageParts ++ walkParts ++ machineParts ++ Notes.notesParts

/-- Each is where its number says. -/
example : functions.length = Notes.fNode + 1 - fBase := by decide

/-- By opcode (`dsig_solana_wire::bridge_vault`): those on an account of claims, of which it is proved what they do to every account that they are given (`Foot`). The vault's own table has them. -/
def handled : List (Nat × Stm) := [
  (51, open_), (52, write), (53, leg), (54, consent), (55, floor), (56, begin_), (57, go), (58, close_), (64, admitted), (65, number), (86, stuck), (87, openedPath), (89, proved), (95, Child.show_), (101, Notes.begin_), (102, Notes.go), (103, Notes.spent), (104, Notes.pool)]
/-- And the one that makes a record of a sealed program, of which it is not. -/
def others : List (Nat × Stm) := [(59, program)]

end SolanaLift.Shown
