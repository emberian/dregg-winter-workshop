-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.Lcnf.LowerToSbpf.Encode
import Trjitt.ElfWrite

/-!
# Programs for Solana's machine, written at the level of the machine

A `Code` is straight-line sBPF instructions with three ways of putting them together that keep the control flow a
tree: a block that is jumped over when a condition holds, a loop whose test is at its end, and a call of a function
of the program. The author chooses every register and every instruction; what is computed for them is the offsets of
the jumps and the calls (`Code.emit`).

`assemble` lays the functions out one after another, the first being the entry, each followed by `exit`, and writes
the ELF with its read-only data, which an sBPF v3 program finds from address 0 on. As `compileToElf` does, it loads
and verifies the bytes it wrote and compares what comes back with what it meant to write.
-/

namespace SolanaLift.Asm
open Trjitt Trjitt.Sbpf

set_option autoImplicit false

/-- What a jump compares its register with. -/
inductive Src where
  | reg (r : Reg)
  | imm (i : Int32)
  deriving Repr, DecidableEq, Inhabited

/-- A 64-bit comparison. -/
structure Cond where
  op : JmpCond
  dst : Reg
  src : Src
  deriving Repr, DecidableEq, Inhabited

def Cond.jump (c : Cond) (off : Int16) : Insn :=
  match c.src with
  | .reg r => .jcc64Reg c.op c.dst r off
  | .imm i => .jcc64Imm c.op c.dst off i

inductive Code where
  /-- Instructions that go on at the next one. -/
  | ops (is : List Insn)
  | seq (a b : Code)
  /-- `b`, unless `c` holds. -/
  | unless (c : Cond) (b : Code)
  /-- `b`, and again as long as `c` holds after it. -/
  | loop (b : Code) (c : Cond)
  /-- The function with this number. -/
  | call (f : Nat)
  deriving Repr, Inhabited

instance : Append Code := ⟨.seq⟩
instance : Coe (List Insn) Code := ⟨.ops⟩

/-- The pieces one after another. -/
def Code.all : List Code → Code
  | [] => .ops []
  | [c] => c
  | c :: cs => .seq c (.all cs)

/-- The slots an instruction takes, as the decoder leaves them. -/
def slots (i : Insn) : List (Option Insn) :=
  match i with
  | .lddw _ _ => [some i, none]
  | _ => [some i]

/-- The slots of a list of instructions. -/
def flat (is : List Insn) : List (Option Insn) := is.flatMap slots

def Code.len : Code → Nat
  | .ops is => (flat is).length
  | .seq a b => a.len + b.len
  | .unless _ b => 1 + b.len
  | .loop b _ => b.len + 1
  | .call _ => 1

/-- The slots of a piece of code. `at_ f` is where function `f` starts. -/
def Code.emit (at_ : Nat → Nat) : Code → List (Option Insn)
  | .ops is => flat is
  | .seq a b => a.emit at_ ++ b.emit at_
  | .unless c b => some (c.jump (Int16.ofNat b.len)) :: b.emit at_
  | .loop b c => b.emit at_ ++ [some (c.jump (Int16.ofInt (-(b.len + 1 : Nat))))]
  | .call f => [some (.callImm (at_ f))]

/-- Where function `f` starts. -/
def start (fs : List Code) (f : Nat) : Nat := ((fs.take f).map fun c => c.len + 1).sum

/-- The slots of the whole program. -/
def text (fs : List Code) : List (Option Insn) :=
  fs.flatMap fun c => c.emit (start fs) ++ [some .exit]

structure Assembled where
  elf : ByteArray
  image : LoadedElf
  prog : VerifiedProgram

/-- The ELF of the functions `fs` with the read-only data `ro`: `.ok` when trjitt's loader and verifier read back from
the bytes, under the runtime's configuration, the slots of `text fs`, entry 0, version 3 and `ro`. -/
def assemble (fs : List Code) (ro : ByteArray) : Except String Assembled :=
  let slots := (text fs).toArray
  let bare : VerifiedProgram :=
    { version := .v3, entryPc := 0, numSlots := slots.size, insns := slots, isLeader := #[], blocks := #[], pcToBlock := #[] }
  let elf := writeElf .v3 (Trjitt.Lcnf.encodeProgramText bare) ro 0
  match parseElf elf with
  | .error e => .error s!"load: {repr e}"
  | .ok image =>
    match verifyProgramWithConfig image.version image.text image.entryPc (AgaveConfig.forElf image) with
    | .error e => .error s!"verify: {repr e}"
    | .ok prog =>
      if decide (prog.insns = slots) && decide (prog.numSlots = slots.size) && decide (prog.version = .v3) &&
          decide (prog.entryPc = 0) && decide (image.rodata.data = ro.data) then
        .ok { elf, image, prog }
      else .error "the loaded program is not the one written"

/-! ## Instructions by name -/

abbrev r0 : Reg := 0
abbrev r1 : Reg := 1
abbrev r2 : Reg := 2
abbrev r3 : Reg := 3
abbrev r4 : Reg := 4
abbrev r5 : Reg := 5
abbrev r6 : Reg := 6
abbrev r7 : Reg := 7
abbrev r8 : Reg := 8
abbrev r9 : Reg := 9
/-- The end of the function's stack frame. -/
abbrev fp : Reg := 10

def mov (d s : Reg) : Insn := .alu64Reg .mov d s
def movi (d : Reg) (i : Int32) : Insn := .alu64Imm .mov d i
def add (d s : Reg) : Insn := .alu64Reg .add d s
def addi (d : Reg) (i : Int32) : Insn := .alu64Imm .add d i
def muli (d : Reg) (i : Int32) : Insn := .alu64Imm .mul d i
def xor (d s : Reg) : Insn := .alu64Reg .xor d s
def and (d s : Reg) : Insn := .alu64Reg .and d s
def andi (d : Reg) (i : Int32) : Insn := .alu64Imm .and d i
def lsh (d : Reg) (i : Int32) : Insn := .alu64Imm .lsh d i
def rsh (d : Reg) (i : Int32) : Insn := .alu64Imm .rsh d i
def ld64 (d s : Reg) (o : Int16) : Insn := .ldx .b8 d s o
def ld16 (d s : Reg) (o : Int16) : Insn := .ldx .b2 d s o
def st64 (d : Reg) (o : Int16) (s : Reg) : Insn := .stx .b8 d s o
def const (d : Reg) (v : UInt64) : Insn := .lddw d v

end SolanaLift.Asm
