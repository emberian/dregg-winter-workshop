-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Emitted
import SolanaLift.Vault.Stakers
import SolanaLift.Vault.OutFrozen
import SolanaLift.Vault.Written
import SolanaLift.Vault.Consent
import SolanaLift.Vault.Invoke
import SolanaLift.Shown.Program
import SolanaLift.Shown.NoteOut
import SolanaLift.Crank.Program

/-!
# The vault's program with every instruction that Lean has, for a node's L1

An instruction goes into `Vault.handlers` with its proof that it keeps the vault's books, and `the_closed_world` is about the program of that table. A node's vault needs more of them: nobody opens one without a
staker. This program is that table and the instructions that have no such proof yet, so that a network can run on what Lean writes. **No theorem ranges over it as a whole.** Each instruction leaves this file for
`Vault.handlers` when it is proved, and when none is left this file goes.

`joined` puts modules together that were each written as if their functions came right after the vault's own: it moves the functions of each to numbers of their own, and the calls with them.

The check of a proof (`SolanaLift.Crank`) brings functions that are machine code and not statements (`Fn`), and tables that the program reads from address zero on. The word of an account that an instruction was not given
is zero, and what is read there is the first logarithms and no longer a fault. Every instruction asks how many accounts it has; one that forgot would find an account that did not sign, whose owner is neither the System program nor
this one, and to which nothing can be written (`nobody_there`).
-/

namespace SolanaLift.Vault.Node
open SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Crank (Fn)

set_option autoImplicit false

/-- The statement with its calls of other numbers. -/
def renumbered (f : Nat → Nat) : Stm → Stm
  | .call n => .call (f n)
  | .seq a b => .seq (renumbered f a) (renumbered f b)
  | .unless t s => .unless t (renumbered f s)
  | .loop s t => .loop (renumbered f s) t
  | .ite t a b => .ite t (renumbered f a) (renumbered f b)
  | s => s

def renumberedCode (f : Nat → Nat) : Code → Code
  | .call n => .call (f n)
  | .seq a b => .seq (renumberedCode f a) (renumberedCode f b)
  | .unless c b => .unless c (renumberedCode f b)
  | .loop b c => .loop (renumberedCode f b) c
  | .ite c a b => .ite c (renumberedCode f a) (renumberedCode f b)
  | c => c

def renumberedFn (f : Nat → Nat) : Fn → Fn
  | .stm s => .stm (renumbered f s)
  | .asm c => .asm (renumberedCode f c)

/-- Instructions with the functions that they share, which call those by the numbers from `base` on, and the vault's own below. -/
structure Module where
  base : Nat := fShared
  functions : List Fn
  instructions : List (Nat × Stm)

/-- One whose functions are statements. -/
def Module.of (functions : List Stm) (instructions : List (Nat × Stm)) : Module := ⟨fShared, functions.map .stm, instructions⟩
/-- Instructions that call the vault's own functions alone, those of the claims among them. -/
def Module.alone (instructions : List (Nat × Stm)) : Module := ⟨fHandlers, [], instructions⟩

def Module.moved (m : Module) (by_ : Nat) : Module :=
  let f (n : Nat) : Nat := if n < m.base then n else fHandlers + by_ + (n - m.base)
  ⟨fHandlers + by_, m.functions.map (renumberedFn f), m.instructions.map fun (op, s) => (op, renumbered f s)⟩

/-- The modules one after another. Of two instructions with one opcode the later stands. -/
def joined (l : List Module) : Module :=
  l.foldl (fun all m =>
    let m := m.moved all.functions.length
    ⟨fHandlers, all.functions ++ m.functions, (all.instructions.filter fun x => !(m.instructions.map (·.1)).contains x.1) ++ m.instructions⟩) (.alone [])

def modules : List Module := [.alone Vault.handlers, ⟨fHandlers, Crank.parts.map (·.2), Crank.handlers⟩, .of Stakers.functions Stakers.instructions, .of Out.parts [(Life.opEscape, Out.escape), (Out.opUnmade, Out.unmade), (Out.opBelow, Out.below)],
  .alone Written.instructions, .alone Consent.instructions, .alone Invoke.instructions, .alone [(Tokens.opSend, Tokens.send)], .alone Shown.Notes.Leaving.instructions]

/-- The check comes first after the vault, so its functions have the numbers that they are written with. -/
example : Crank.fCook = fHandlers := rfl

def all : Module := joined modules

def firstHandler : Nat := fHandlers + all.functions.length

def main : Stm := .all <| [accounts, must 7 (ne ixl 0), put tagAt (w1 ixd)] ++
  (all.instructions.zipIdx.map fun ((op, _), i) => .unless (ne (at_ tagAt) (lit op)) (.call (firstHandler + i))) ++
  [need 8 (all.instructions.map fun (op, _) => eq (at_ tagAt) (lit op))]

def functions : List Fn := (main :: (Vault.statements.take fHandlers).drop 1).map .stm ++ all.functions ++ all.instructions.map (.stm ·.2)

/-- The calls that a statement makes. -/
def calls : Stm → List Nat
  | .call n => [n]
  | .seq a b | .ite _ a b => calls a ++ calls b
  | .unless _ s | .loop s _ => calls s
  | _ => []

def callsCode : Code → List Nat
  | .call n => [n]
  | .seq a b | .ite _ a b => callsCode a ++ callsCode b
  | .unless _ b | .loop b _ => callsCode b
  | _ => []

def callsFn : Fn → List Nat
  | .stm s => calls s
  | .asm c => callsCode c

def codes : List Code := functions.mapIdx Fn.code

/-- The first bytes of the tables, read as an account, have no signature and an owner other than the System program. -/
def nobody_there : Bool := Crank.tables.get! 1 == 0 && (List.range 32).any fun i => Crank.tables.get! (aOwner + i) != 0

def build : Except String Assembled :=
  if !(functions.all fun s => (callsFn s).all (· < functions.length)) then .error "a call of a function that is not there" else
  if !(all.instructions.map (·.1)).Nodup then .error "two instructions with one opcode" else
  if !Crank.tablesTested then .error "a table is not what it must be" else
  if !nobody_there then .error "the tables begin with an account that signed, or the System's" else
  if !(functions.all Fn.ok && codes.all fun c => c.size < 32767) then .error "an expression or a jump does not fit" else assemble codes Crank.tables

end SolanaLift.Vault.Node
