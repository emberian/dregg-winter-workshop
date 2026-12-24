-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Tree
import SolanaLift.Asm.Code

/-!
# Where the pieces go

`A.emit` puts a tree of code in a row of slots. A branch whose target is a label or a refusal jumps there itself; the
body of a join comes right after the code that jumps to it, so the last of these jumps is no instruction; the refusals
are one block for each code, at the end of the program.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf
open SolanaLift.Asm (flat slots)

set_option autoImplicit false

/-- Where the labels and the refusals are. -/
structure Places where
  lab : List Nat
  bad : Nat → Nat

/-- Where a jump to this code can go directly. -/
def A.goes (P : Places) : A → Option Nat
  | .jmp j => P.lab[j]?
  | .fail c => some (P.bad c)
  | _ => none

/-- The code is no more than a jump. -/
def A.short : A → Bool
  | .jmp _ | .fail _ => true
  | _ => false

def A.jumps : A → Nat → Bool
  | .ops _ k, j => k.jumps j
  | .jcc _ _ _ t e, j => t.jumps j || e.jumps j
  | .jmp i, j => i == j
  | .join b k, j => (k.jumps 0 && b.jumps j) || k.jumps (j + 1)
  | .loop b, j => b.jumps (j + 1)
  | .sys _ _ k, j => k.jumps j
  | _, _ => false

/-- `nx` is the label that comes right after the code. -/
def A.len : A → Option Nat → Nat
  | .ops is k, nx => (flat is).length + k.len nx
  | .jcc op _ _ t e, nx =>
    if t.short then 1 + e.len nx
    else if e.short && (JmpCond.neg op).isSome then 1 + t.len nx
    else 1 + e.len none + t.len nx
  | .jmp j, nx => if nx = some j then 0 else 1
  | .join b k, nx => if k.jumps 0 then k.len (some 0) + b.len nx else k.len (nx.map (· + 1))
  | .loop b, nx => b.len (nx.map (· + 1))
  | .sys _ _ k, nx => 1 + k.len nx
  | .fail _, _ => 1
  | .exit, _ => 1

def jumpTo (op : JmpCond) (r : Reg) (s : Src) (pc to : Nat) : Insn :=
  let o := Int16.ofInt ((to : Int) - (pc + 1 : Nat))
  match s with
  | .reg q => .jcc64Reg op r q o
  | .imm i => .jcc64Imm op r o i

def A.emit (P : Places) : A → Nat → Option Nat → List (Option Insn)
  | .ops is k, pc, nx => flat is ++ k.emit P (pc + (flat is).length) nx
  | .jcc op r s t e, pc, nx =>
    if t.short then some (jumpTo op r s pc ((t.goes P).getD 0)) :: e.emit P (pc + 1) nx
    else if e.short && (JmpCond.neg op).isSome then
      some (jumpTo ((JmpCond.neg op).getD op) r s pc ((e.goes P).getD 0)) :: t.emit P (pc + 1) nx
    else some (jumpTo op r s pc (pc + 1 + e.len none)) :: e.emit P (pc + 1) none ++ t.emit P (pc + 1 + e.len none) nx
  | .jmp j, pc, nx => if nx = some j then [] else [some (.ja (.ofInt (((P.lab[j]?).getD 0 : Nat) - (pc + 1 : Nat) : Int)))]
  | .join b k, pc, nx =>
    if k.jumps 0 then
      k.emit { P with lab := (pc + k.len (some 0)) :: P.lab } pc (some 0) ++ b.emit P (pc + k.len (some 0)) nx
    else k.emit { P with lab := 0 :: P.lab } pc (nx.map (· + 1))
  | .loop b, pc, nx => b.emit { P with lab := pc :: P.lab } pc (nx.map (· + 1))
  | .fail c, pc, _ => [some (.ja (.ofInt ((P.bad c : Nat) - (pc + 1 : Nat) : Int)))]
  | .sys f _ k, pc, nx => some (.callSyscall f) :: k.emit P (pc + 1) nx
  | .exit, _, _ => [some .exit]

def A.codes : A → List Nat
  | .ops _ k => k.codes
  | .jcc _ _ _ t e => t.codes ++ e.codes
  | .join b k => b.codes ++ k.codes
  | .loop b => b.codes
  | .sys _ _ k => k.codes
  | .fail c => [c]
  | _ => []

/-- The registers exist, and the instructions are of the kinds that go on at the next one. -/
def insnOk : Insn → Bool
  | .alu64Imm _ d _ | .alu32Imm _ d _ | .lddw d _ => d < 11
  | .alu64Reg _ d r | .ldx _ d r _ | .stx _ d r _ => d < 11 && r < 11
  | .stImm _ d _ _ => d < 11
  | _ => false

def A.ok : A → Bool
  | .ops is k => is.all insnOk && k.ok
  | .jcc _ r s t e => r < 11 && (match s with | .reg q => decide (q < 11) | .imm _ => true) && t.ok && e.ok
  | .join b k => b.ok && k.ok
  | .loop b => b.ok
  | .sys _ n k => decide (n ≤ 5) && k.ok
  | _ => true

/-- Every jump is to one of the `n` innermost labels, or to one inside. -/
def A.shut : A → Nat → Bool
  | .ops _ k, n | .sys _ _ k, n => k.shut n
  | .jcc _ _ _ t e, n => t.shut n && e.shut n
  | .jmp j, n => decide (j < n)
  | .join b k, n => b.shut n && k.shut (n + 1)
  | .loop b, n => b.shut (n + 1)
  | _, _ => true

/-- The refusals: `r0` is the code, or 1 where that is 0 or too large. -/
def badCode (c : Nat) : Int32 := if 0 < c ∧ c < 2 ^ 31 then .ofNat c else 1

/-- The program; nothing when a jump might not fit its field. -/
def A.text (a : A) : Option (List (Option Insn)) :=
  let cs := a.codes.eraseDups
  let n := a.len none
  if a.ok ∧ a.shut 0 ∧ (cs.all fun c => sext32To64 (badCode c) != 0) ∧ n + 2 * cs.length < 32768 then
    some (a.emit ⟨[], fun c => n + 2 * cs.idxOf c⟩ 0 none ++
      cs.flatMap fun c => [some (.alu64Imm .mov 0 (badCode c)), some .exit])
  else none

end SolanaLift.Surface
