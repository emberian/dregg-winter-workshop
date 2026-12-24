-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.Lcnf.LowerToSbpf.Encode
import Trjitt.ElfWrite

/-!
# Programs for Solana's machine, written at the level of the machine

A `Code` is straight-line sBPF instructions with ways of putting them together that keep the control flow a tree: a
block that is jumped over when a condition holds, a choice of two, a loop whose test is at its end, and a call of a
function of the program; and with a way out of it, a return from the middle of a function. The author chooses every
register and every instruction; what is computed for them is the offsets of the jumps and the calls (`Code.emit`).

A check that fails returns a number in `r0`. It is one conditional jump: the two instructions that set the number and
return are after the end of the function, once for each number (`Code.tails`).

`assemble` lays the functions out one after another, the first being the entry, each followed by `exit` and its tails, and writes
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
  /-- `a` where `c` holds, else `b`. What `a` is costs one unit less: `b` ends with a jump over it. -/
  | ite (c : Cond) (a b : Code)
  /-- Return from the function, with `v` in `r0`, or with what is there. -/
  | ret (v : Option Int32)
  /-- Return so where `c` holds. -/
  | guard (c : Cond) (v : Option Int32)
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

/-- A return: what it takes to be one, where it stands. -/
def leaving : Option Int32 → List (Option Insn)
  | none => [some .exit]
  | some v => [some (.alu64Imm .mov 0 v), some .exit]

def Code.len : Code → Nat
  | .ops is => (flat is).length
  | .seq a b => a.len + b.len
  | .unless _ b => 1 + b.len
  | .loop b _ => b.len + 1
  | .call _ => 1
  | .ite _ a b => 1 + b.len + (1 + a.len)
  | .ret v => (leaving v).length
  | .guard _ _ => 1

/-- Where the tail for each return is, in slots past the end of a piece of code. -/
abbrev Outs := Option Int32 → Nat

/-- As seen from `n` slots before that end. -/
def Outs.back (o : Outs) (n : Nat) : Outs := fun v => n + o v

/-- The slots of a piece of code. `at_ f` is where function `f` starts, `o` where the tails are. -/
def Code.emit (at_ : Nat → Nat) (o : Outs) : Code → List (Option Insn)
  | .ops is => flat is
  | .seq a b => a.emit at_ (o.back b.len) ++ b.emit at_ o
  | .unless c b => some (c.jump (Int16.ofNat b.len)) :: b.emit at_ o
  | .loop b c => b.emit at_ (o.back 1) ++ [some (c.jump (Int16.ofInt (-(b.len + 1 : Nat))))]
  | .call f => [some (.callImm (at_ f))]
  | .ite c a b => (some (c.jump (Int16.ofNat (b.len + 1))) :: b.emit at_ (o.back (1 + a.len))) ++
      (some (.ja (Int16.ofNat a.len)) :: a.emit at_ o)
  | .ret v => leaving v
  | .guard c v => [some (c.jump (Int16.ofNat (o v)))]

/-- The returns that need a tail. -/
def Code.outs : Code → List (Option Int32)
  | .ops _ | .call _ | .ret _ => []
  | .seq a b | .ite _ a b => a.outs ++ b.outs
  | .unless _ b | .loop b _ => b.outs
  | .guard _ v => [v]

/-- The numbers that they return, each once. -/
def Code.whys (c : Code) : List Int32 := (c.outs.filterMap id).eraseDups

/-- After the function's `exit`, a tail for each number. A return with what is in `r0` is that `exit`. -/
def Code.tails (c : Code) : List (Option Insn) := c.whys.flatMap fun v => leaving (some v)

def Code.out (c : Code) : Outs
  | none => 0
  | some v => 1 + 2 * c.whys.idxOf v

/-- The slots of a function. -/
def Code.size (c : Code) : Nat := c.len + 1 + 2 * c.whys.length

/-- Where function `f` starts. -/
def start (fs : List Code) (f : Nat) : Nat := ((fs.take f).map Code.size).sum

/-- The slots of a function that starts among others. -/
def Code.whole (at_ : Nat → Nat) (c : Code) : List (Option Insn) := c.emit at_ c.out ++ [some .exit] ++ c.tails

/-- The slots of the whole program. -/
def text (fs : List Code) : List (Option Insn) := fs.flatMap (Code.whole (start fs))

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
