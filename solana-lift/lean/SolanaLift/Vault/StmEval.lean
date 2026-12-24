-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Run
import SolanaLift.Vault.Stm

/-!
# What a statement means

`Stm.eval` says what a statement leaves of trjitt's memory, by its own loads and stores: `ok` and the memory, or `no` where the program ends without success. A loop may go on for
longer than anybody waits, so the meaning is up to a number of rounds: `more` says that they were not enough. What the runtime's functions answer is a parameter (`Runtime`).
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

def Bop.val : Bop → UInt64 → UInt64 → UInt64
  | .add, a, b => a + b | .sub, a, b => a - b | .mul, a, b => a * b | .and, a, b => a &&& b | .or, a, b => a ||| b | .xor, a, b => a ^^^ b
  | .lsh, a, b => a <<< (b &&& 63) | .rsh, a, b => a >>> (b &&& 63)
  | .arsh, a, b => arsh64 a b | .div, a, b => a / b | .mod, a, b => a % b

def E.val (g : GuestMem) : E → Option UInt64
  | .lit v => some v
  | .ld w a o => (a.val g).bind fun a => g.load w (a + off (.ofNat o))
  | .bin .div a b => (a.val g).bind fun a => (b.val g).bind fun b => if b = 0 then none else some (a / b)
  | .bin .mod a b => (a.val g).bind fun a => (b.val g).bind fun b => if b = 0 then none else some (a % b)
  | .bin op a b => (a.val g).bind fun a => (b.val g).map (op.val a)

/-- An operation on two words, where it has a result. -/
def Bop.app (op : Bop) (a b : UInt64) : Option UInt64 := if (op = .div ∨ op = .mod) ∧ b = 0 then none else some (op.val a b)

theorem E.val_bin (g : GuestMem) (op : Bop) (a b : E) : (E.bin op a b).val g = (a.val g).bind fun x => (b.val g).bind fun y => op.app x y := by
  cases op <;> simp only [E.val] <;> cases a.val g <;> cases b.val g <;> simp [Bop.app, Bop.val]

theorem E.bin_some {g : GuestMem} {op : Bop} {a b : E} {v : UInt64} (h : (E.bin op a b).val g = some v) : ∃ x y, a.val g = some x ∧ b.val g = some y ∧ v = op.val x y := by
  simp only [E.val_bin, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  unfold Bop.app at h
  split at h
  · cases h
  · cases h; exact ⟨x, y, hx, hy, rfl⟩

/-- But for a division, it has one where both words are there. -/
theorem E.bin_val {g : GuestMem} {op : Bop} (no : op ≠ .div ∧ op ≠ .mod) (a b : E) : (E.bin op a b).val g = (a.val g).bind fun x => (b.val g).map (op.val x) := by
  cases op <;> first | rfl | exact absurd rfl no.1 | exact absurd rfl no.2

def vals (g : GuestMem) : List E → Option (List UInt64)
  | [] => some []
  | e :: es => (e.val g).bind fun v => (vals g es).map (v :: ·)

/-- Whether the test holds. -/
def Test.val (g : GuestMem) (t : Test) : Option Bool := (t.a.val g).bind fun a => (t.b.val g).map (evalJcc64 t.op a)

/-- What the runtime's functions answer: the result and the memory after it, or that they end the program. -/
abbrev Runtime := UInt32 → List UInt64 → GuestMem → Option (UInt64 × GuestMem)

/-- One instruction of `Stm.raw`. -/
def rawStep (i : Insn) (s : Regs × GuestMem) : Option (Regs × GuestMem) :=
  match i with
  | .alu64Imm op d i => (evalAlu64 .v3 op true (s.1 d) (sext32To64 i)).map fun v => (s.1.set d v, s.2)
  | .alu64Reg op d r => (evalAlu64 .v3 op false (s.1 d) (s.1 r)).map fun v => (s.1.set d v, s.2)
  | .lddw d v => some (s.1.set d v, s.2)
  | .ldx w d r o => (s.2.load w (s.1 r + off o)).map fun v => (s.1.set d v, s.2)
  | .stx w d r o => (s.2.store w (s.1 d + off o) (s.1 r)).map fun g => (s.1, g)
  | .stImm w d o i => (s.2.store w (s.1 d + off o) (sext32To64 i)).map fun g => (s.1, g)
  | _ => none

def rawRun : List Insn → Regs × GuestMem → Option (Regs × GuestMem)
  | [], s => some s
  | i :: is, s => (rawStep i s).bind (rawRun is)

inductive Res where
  | ok (g : GuestMem)
  | no
  | more

def Res.of : Option GuestMem → Res
  | some g => .ok g
  | none => .no

def Res.bind : Res → (GuestMem → Res) → Res
  | .ok g, f => f g
  | .no, _ => .no
  | .more, _ => .more

/-- `again` is what a call and another round of a loop mean, `d` how deep calls are. -/
def Stm.evalWith (S : Runtime) (fs : List Stm) (again : Nat → Stm → GuestMem → Res) (d : Nat) : Stm → GuestMem → Res
  | .skip, g => .ok g
  | .st w a o v, g => .of <| (a.val g).bind fun a => (v.val g).bind fun v => g.store w (a + off (.ofNat o)) v
  | .sys name args, g => .of <| (vals g args).bind fun vs => (S name vs g).bind fun (r, g') => if r = 0 then some g' else none
  | .ask name args out, g => .of <| (vals g args).bind fun vs => (S name vs g).bind fun (r, g') => g'.store .b8 (.ofNat out) r
  | .refuse _, _ => .no
  | .seq a b, g => (a.evalWith S fs again d g).bind (b.evalWith S fs again d)
  | .unless t s, g => match t.val g with
    | none => .no
    | some true => .ok g
    | some false => s.evalWith S fs again d g
  | .loop s t, g => (s.evalWith S fs again d g).bind fun g => match t.val g with
    | none => .no
    | some true => again d (.loop s t) g
    | some false => .ok g
  | .ite t a b, g => match t.val g with
    | none => .no
    | some true => a.evalWith S fs again d g
    | some false => b.evalWith S fs again d g
  | .call f, g => if d < 63 then match fs[f]? with
      | some b => again (d + 1) b g
      | none => .no
    else .no
  | .raw is, g => .of <| (rawRun is (fun _ => 0, g)).map (·.2)

def Stm.eval (S : Runtime) (fs : List Stm) : Nat → Nat → Stm → GuestMem → Res
  | 0, _, _, _ => .more
  | n + 1, d, s, g => s.evalWith S fs (Stm.eval S fs n) d g

end SolanaLift.Vault
