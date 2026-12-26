-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Emitted
import SolanaLift.Vault.OutFrozen
import SolanaLift.Shown.NoteOut

/-! The handler image, the legacy shell and key-exit handlers, and the handler image with the run of a
shielded note that leaves a frozen vault, used in Rust/Lean parity tests. None of them is the proof
network's custody program. -/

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

namespace NoteOut
open Trjitt.Sbpf Kit

def leaving : List (Nat × Stm) := SolanaLift.Shown.Notes.Leaving.instructions

/-- The vault's instructions and after them those of a note that leaves a frozen vault (`Shown.Notes.Leaving`, 90 to 93),
which the Rust vault of a committee's network has (`dsig_solana_wire::note_out`). They call the vault's own functions
alone, the claims' among them, by the numbers these have in the handler image: so that image is kept whole below them. -/
def handlers : List (Nat × Stm) := SolanaLift.Vault.handlers ++ leaving

def dispatch : Stm := .all <| [accounts, must 7 (ne ixl 0), put tagAt (w1 ixd)] ++
  (handlers.zipIdx.map fun ((op, _), i) => .unless (ne (at_ tagAt) (lit op)) (.call (fHandlers + i))) ++
  [need 8 (handlers.map fun (op, _) => eq (at_ tagAt) (lit op))]

def functions : List Stm := dispatch :: statements.drop 1 ++ leaving.map (·.2)

/-- The calls that a statement makes. -/
def calls : Stm → List Nat
  | .call n => [n]
  | .seq a b | .ite _ a b => calls a ++ calls b
  | .unless _ s | .loop s _ => calls s
  | _ => []

def image : Except String Assembled :=
  if !(handlers.map (·.1)).Nodup then .error "two instructions with one opcode" else
  if !(leaving.all fun (_, s) => (calls s).all (· < fHandlers)) then .error "a note's way out calls a function that is not the vault's" else
  if statements.length != fHandlers + SolanaLift.Vault.handlers.length then .error "the handlers are not where the entry calls them" else
  buildOf functions
end NoteOut

def main (args : List String) : IO UInt32 := do
  let out :: more := args | IO.eprintln "usage: solana-lift-vault-handlers OUT.so [PARITY.so [NOTE_OUT.so]]"; return 2
  if more.length > 2 then return 2
  match build with
  | .error e => IO.eprintln e; return 1
  | .ok made =>
    IO.FS.writeBinFile out made.elf
    IO.println s!"{out}: {made.elf.size} bytes, functions of {(codes statements).map (·.size)} slots"
  for (to, image) in more.zip [Parity.image, NoteOut.image] do
    match image with
    | .error e => IO.eprintln s!"{to}: {e}"; return 1
    | .ok made => IO.FS.writeBinFile to made.elf
  return 0
