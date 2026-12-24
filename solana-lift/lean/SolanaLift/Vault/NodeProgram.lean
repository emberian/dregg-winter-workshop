-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Emitted
import SolanaLift.Vault.Stakers
import SolanaLift.Vault.OutFrozen
import SolanaLift.Vault.Written
import SolanaLift.Vault.Consent
import SolanaLift.Shown.Program

/-!
# The vault's program with every instruction that Lean has, for a node's L1

An instruction goes into `Vault.handlers` with its proof that it keeps the vault's books, and `the_closed_world` is about the program of that table. A node's vault needs more of them: nobody opens one without a
staker. This program is that table and the instructions that have no such proof yet, so that a network can run on what Lean writes. **No theorem ranges over it as a whole.** Each instruction leaves this file for
`Vault.handlers` when it is proved, and when none is left this file goes.

`joined` puts modules together that were each written as if their functions came right after the vault's own: it moves the functions of each to numbers of their own, and the calls with them.
-/

namespace SolanaLift.Vault.Node
open SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

/-- The statement with its calls of other numbers. -/
def renumbered (f : Nat → Nat) : Stm → Stm
  | .call n => .call (f n)
  | .seq a b => .seq (renumbered f a) (renumbered f b)
  | .unless t s => .unless t (renumbered f s)
  | .loop s t => .loop (renumbered f s) t
  | .ite t a b => .ite t (renumbered f a) (renumbered f b)
  | s => s

/-- Instructions with the functions that they share, which call those numbers from `fHandlers` on, and the vault's own below. -/
structure Module where
  functions : List Stm
  instructions : List (Nat × Stm)

def Module.moved (m : Module) (by_ : Nat) : Module :=
  let f (n : Nat) : Nat := if n < fHandlers then n else n + by_
  ⟨m.functions.map (renumbered f), m.instructions.map fun (op, s) => (op, renumbered f s)⟩

/-- The modules one after another. Of two instructions with one opcode the later stands. -/
def joined (l : List Module) : Module :=
  l.foldl (fun all m =>
    let m := m.moved all.functions.length
    ⟨all.functions ++ m.functions, (all.instructions.filter fun x => !(m.instructions.map (·.1)).contains x.1) ++ m.instructions⟩) ⟨[], []⟩

def modules : List Module := [⟨[], Vault.handlers⟩, ⟨Stakers.functions, Stakers.instructions⟩, ⟨Out.parts, [(Life.opEscape, Out.escape), (Out.opUnmade, Out.unmade), (Out.opBelow, Out.below)]⟩,
  ⟨[], Written.instructions⟩, ⟨[], Consent.instructions⟩, ⟨Shown.functions, Shown.instructions⟩]

example : Shown.fBase = fHandlers := rfl

def all : Module := joined modules

def firstHandler : Nat := fHandlers + all.functions.length

def main : Stm := .all <| [accounts, must 7 (ne ixl 0), put tagAt (w1 ixd)] ++
  (all.instructions.zipIdx.map fun ((op, _), i) => .unless (ne (at_ tagAt) (lit op)) (.call (firstHandler + i))) ++
  [need 8 (all.instructions.map fun (op, _) => eq (at_ tagAt) (lit op))]

def statements : List Stm := [main] ++ (Vault.statements.take fHandlers).drop 1 ++ all.functions ++ all.instructions.map (·.2)

/-- The calls that a statement makes. -/
def calls : Stm → List Nat
  | .call n => [n]
  | .seq a b | .ite _ a b => calls a ++ calls b
  | .unless _ s | .loop s _ => calls s
  | _ => []

def build : Except String Assembled :=
  if !(statements.all fun s => (calls s).all (· < statements.length)) then .error "a call of a function that is not there" else
  if !(all.instructions.map (·.1)).Nodup then .error "two instructions with one opcode" else buildOf statements

end SolanaLift.Vault.Node
