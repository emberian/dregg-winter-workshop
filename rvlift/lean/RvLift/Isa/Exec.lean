import RvLift.Isa.Decode

/-!
# Executing RV64IM

`exec i s` is the effect of one instruction, as the manual describes it; `step` fetches
the 32-bit little-endian word at the pc, decodes it and executes it; `run fuel` steps
until the machine stops or the fuel runs out, counting executed instructions.

* A pc that is not a multiple of 4 at fetch, and a taken jump or branch whose target is
  not, stop the machine (`Fault.fetchMisaligned`, `Fault.jumpMisaligned`): the EF
  standard maps the instruction-address-misaligned exception to abnormal termination.
  As in the manual, a misaligned JAL/JALR does not write `rd`.
* An illegal encoding stops the machine (`Fault.illegal`), as does EBREAK.
* FENCE does nothing but advance the pc (one hart, no caches).

## The ECALL interface

The call number is `a7` (`x17`), the arguments `a0 a1 a2` (`x10 x11 x12`), with Linux's
RISC-V numbering so that the EF standard's C interface (`read_input`, `write_output`,
termination by exit code) maps onto calls a libc already makes. ZisK also halts with
`a7 = 93`; SP1 and RISC Zero select calls through `t0`.

* `a7 = 93`, exit: halt with exit code `a0` (0 is success, anything else is abnormal
  termination with that code).
* `a7 = 64`, write: with `a0 = 1`, append the `a2` bytes at `a1` to the public output.
  Repeated writes concatenate (EF `write_output`). No register changes: a guest may keep
  `a0 = 1` live across the call (as the census guests' `asm!` declares).
* `a7 = 63`, read: with `a0 = 0`, copy the next `min a2 r` bytes of the private input
  (`r` bytes remain) to memory at `a1` and set `a0` to that count; reading at the end
  of the input copies nothing and returns 0. EF `read_input` is a guest runtime that
  reads the whole input once into a buffer.
* `a7 = 0x100`: a marker that guests use to delimit measured regions; it does nothing.
* Any other `a7`, or another file descriptor, stops the machine (`Fault.ecall`).

Every call but exit advances the pc by 4. Exit leaves the pc at the ECALL.
-/

namespace RvLift.Isa

/-- A 4-byte aligned address (IALIGN = 32). -/
def aligned4 (a : Word) : Bool := a.extractLsb' 0 2 == 0

namespace ABI
def regA0 : Reg := 10
def regA1 : Reg := 11
def regA2 : Reg := 12
def regA7 : Reg := 17
def callExit : Word := 93
def callWrite : Word := 64
def callRead : Word := 63
def callMarker : Word := 0x100
/-- The initial stack pointer: guests whose `_start` does not set `sp` find it here. -/
def initialSp : Word := 0x7ff00000
end ABI

open ABI in
/-- The ECALL interface (module doc). -/
def ecallExec (s : State) : State :=
  let a7 := s.reg regA7
  let a0 := s.reg regA0
  let a1 := s.reg regA1
  let a2 := s.reg regA2
  if a7 = callExit then { s with status := .halted a0 }
  else if a7 = callWrite then
    if a0 = 1 then
      { s with output := s.output ++ s.mem.readBytes a1 a2.toNat }.nextPc
    else s.stop (.ecall s.pc a7 a0)
  else if a7 = callRead then
    if a0 = 0 then
      let bytes := s.input.take a2.toNat
      ({ s with mem := s.mem.writeBytes a1 bytes, input := s.input.drop a2.toNat }.setReg
        regA0 (BitVec.ofNat 64 bytes.length)).nextPc
    else s.stop (.ecall s.pc a7 a0)
  else if a7 = callMarker then s.nextPc
  else s.stop (.ecall s.pc a7 a0)

/-- Jump to `t` (JAL, JALR, taken branches): a misaligned target stops the machine. -/
def jumpTo (s : State) (t : Word) : State :=
  if aligned4 t then s.setPc t else s.stop (.jumpMisaligned s.pc t)

/-- One instruction's effect on a running machine. -/
def exec (i : Instr) (s : State) : State :=
  match i with
  | .rtype op rd rs1 rs2 => (s.setReg rd (op.eval (s.reg rs1) (s.reg rs2))).nextPc
  | .itype op rd rs1 imm => (s.setReg rd (op.eval (s.reg rs1) imm)).nextPc
  | .shiftiop op rd rs1 sh => (s.setReg rd (op.eval (s.reg rs1) sh)).nextPc
  | .rtypew op rd rs1 rs2 => (s.setReg rd (op.eval (s.reg rs1) (s.reg rs2))).nextPc
  | .shiftiwop op rd rs1 sh => (s.setReg rd (op.evalW (s.reg rs1) sh)).nextPc
  | .addiw rd rs1 imm => (s.setReg rd (addiwEval (s.reg rs1) imm)).nextPc
  | .utype .lui rd imm => (s.setReg rd (uimm imm)).nextPc
  | .utype .auipc rd imm => (s.setReg rd (s.pc + uimm imm)).nextPc
  | .jal rd imm =>
    let t := s.pc + imm.signExtend 64
    if aligned4 t then (s.setReg rd (s.pc + 4)).setPc t else s.stop (.jumpMisaligned s.pc t)
  | .jalr rd rs1 imm =>
    let t := (s.reg rs1 + imm.signExtend 64) &&& ~~~1
    if aligned4 t then (s.setReg rd (s.pc + 4)).setPc t else s.stop (.jumpMisaligned s.pc t)
  | .branch op rs1 rs2 imm =>
    if op.cond (s.reg rs1) (s.reg rs2) then jumpTo s (s.pc + imm.signExtend 64) else s.nextPc
  | .load op rd rs1 imm => (s.setReg rd (op.load s.mem (s.reg rs1 + imm.signExtend 64))).nextPc
  | .store op rs1 rs2 imm =>
    { s with mem := op.store s.mem (s.reg rs1 + imm.signExtend 64) (s.reg rs2) }.nextPc
  | .mul op rd rs1 rs2 => (s.setReg rd (op.eval (s.reg rs1) (s.reg rs2))).nextPc
  | .mulw op rd rs1 rs2 => (s.setReg rd (op.eval (s.reg rs1) (s.reg rs2))).nextPc
  | .fence => s.nextPc
  | .ecall => ecallExec s
  | .ebreak => s.stop (.ebreak s.pc)

/-- The instruction word at the pc. -/
def fetch (s : State) : BitVec 32 := s.mem.read32 s.pc

/-- One step: a machine that is not running stays as it is. -/
def step (s : State) : State :=
  match s.status with
  | .running =>
    if aligned4 s.pc then
      match decode (fetch s) with
      | some i => exec i s
      | none => s.stop (.illegal s.pc (fetch s))
    else s.stop (.fetchMisaligned s.pc)
  | _ => s

/-- Step at most `fuel` times, stopping when the machine stops running; `k` counts the
instructions executed (the one that halts or faults included). -/
def runFrom : Nat → Nat → State → Nat × State
  | 0, k, s => (k, s)
  | n + 1, k, s =>
    match s.status with
    | .running => runFrom n (k + 1) (step s)
    | _ => (k, s)

/-- Run from `s` for at most `fuel` instructions: (instructions executed, final state). -/
def run (fuel : Nat) (s : State) : Nat × State := runFrom fuel 0 s

end RvLift.Isa
