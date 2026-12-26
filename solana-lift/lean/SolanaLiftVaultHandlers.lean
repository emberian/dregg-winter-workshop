-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Emitted
import SolanaLift.Vault.OutFrozen

/-! The handler image and the legacy shell and key-exit handlers used in
Rust/Lean parity tests. Neither image is the proof network's custody program. -/

open SolanaLift.Asm SolanaLift.Vault

namespace Parity
open Trjitt.Sbpf Kit

/-- The tests use the shell handlers together. The functions called by
`Out.escape` occupy slots 12 through 16, which the full image uses for claims. -/
def handlers : List (Nat × Stm) := [
  (Life.opEscape, Out.escape), (Tokens.opSend, Tokens.send), (Tokens.opFetch, Tokens.fetch),
  (Crossing.opLand, Crossing.land), (Crossing.opEscape, Crossing.escape), (Crossing.opReclaim, Crossing.reclaim)]

def dispatch : Stm := .all <| [accounts, must 7 (ne ixl 0), put tagAt (w1 ixd)] ++
  (handlers.zipIdx.map fun ((op, _), i) => .unless (ne (at_ tagAt) (lit op)) (.call (fShared + Out.parts.length + i))) ++
  [need 8 (handlers.map fun (op, _) => eq (at_ tagAt) (lit op))]

def shared : List Stm := [dispatch, roundF, permuteF fRound, absorbF fPermute, createF, enqueueF] ++ parts
example : shared.length = Out.fSigned ∧ shared.length = fShared := by decide

def image := buildOf (shared ++ Out.parts ++ handlers.map (·.2))
end Parity

def main (args : List String) : IO UInt32 := do
  let out :: more := args | IO.eprintln "usage: solana-lift-vault-handlers OUT.so [PARITY.so]"; return 2
  if more.length > 1 then return 2
  match build with
  | .error e => IO.eprintln e; return 1
  | .ok made =>
    IO.FS.writeBinFile out made.elf
    IO.println s!"{out}: {made.elf.size} bytes, functions of {(codes statements).map (·.size)} slots"
  if let [parity] := more then
    match Parity.image with
    | .error e => IO.eprintln e; return 1
    | .ok made => IO.FS.writeBinFile parity made.elf
  return 0
