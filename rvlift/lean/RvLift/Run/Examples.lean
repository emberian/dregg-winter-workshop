import RvLift.Run.Machine

/-!
# Small programs run on the specification and on the runner

Each program is a list of instructions, encoded with `encode`, placed at `0x1000`; both
`RvLift.Isa.run` (interpreted at elaboration) and `RvLift.Run.runI` execute it, and the
`#guard`s compare what they report with values known independently of this code: the
90th Fibonacci number, the M extension's table of division by zero and overflow
(Volume I, "Division Operations"), products whose high halves are known, a doubleword
stored and loaded at an odd address, and the faults for a misaligned jump and an
illegal word. The checks run whenever the module is built.
-/

namespace RvLift.Run.Examples
open RvLift.Isa

def base : Word := 0x1000

/-- Little-endian bytes of the encoded program. -/
def image (p : List Instr) : List (BitVec 8) :=
  p.flatMap fun i => let w := encode i
    [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

def specInit (p : List Instr) : State where
  pc := base
  x := fun _ => 0
  mem := Mem.writeBytes (fun _ => 0) base (image p)
  input := []
  output := []
  status := .running

def implInit (p : List Instr) : IState where
  pc := 0x1000
  regs := Vector.replicate 32 0
  mem := PMem.empty.writeList 0x1000 ((image p).map UInt8.ofBitVec)
  input := []
  output := #[]
  status := .running

/-- Registers `x_r` after running `p` on the specification. -/
def specRegs (p : List Instr) (fuel : Nat) (rs : List Reg) : List Nat :=
  let s := (run fuel (specInit p)).2
  rs.map fun r => (s.reg r).toNat

def implRegs (p : List Instr) (fuel : Nat) (rs : List Reg) : List Nat :=
  let s := (runI DCache.empty fuel (implInit p)).2
  rs.map fun r => (s.reg r).toNat

def exit0 : List Instr := [.itype .addi 10 0 0, .itype .addi 17 0 93, .ecall]

/-- fib(90) by a loop: x6 ends at F(90). -/
def fib90 : List Instr :=
  [ .itype .addi 5 0 90, .itype .addi 6 0 0, .itype .addi 7 0 1,
    .rtype .add 8 6 7, .itype .addi 6 7 0, .itype .addi 7 8 0, .itype .addi 5 5 0xfff,
    .branch .bne 5 0 0x1ff0 ] ++ exit0

#guard specRegs fib90 1000 [6] = [2880067194370816120]
#guard implRegs fib90 1000 [6] = [2880067194370816120]
#guard (run 1000 (specInit fib90)).1 = 3 + 5 * 90 + 3
#guard (run 1000 (specInit fib90)).2.status = .halted 0

/-- x5 = -2^63, x6 = -1, x18 = 7; then the division table. -/
def divTable : List Instr :=
  [ .itype .addi 5 0 1, .shiftiop .slli 5 5 63, .itype .addi 6 0 0xfff, .itype .addi 18 0 7,
    .mul .div 7 5 6, .mul .rem 8 5 6,                  -- overflow
    .mul .div 9 18 0, .mul .divu 28 18 0, .mul .rem 29 18 0, .mul .remu 30 18 0,  -- by zero
    .shiftiop .srli 19 5 32, .mulw .divw 20 19 6, .mulw .remw 21 19 6,  -- 32-bit overflow
    .mulw .divuw 22 18 0, .mulw .remuw 23 18 0 ] ++ exit0

#guard specRegs divTable 100 [7, 8, 9, 28, 29, 30, 20, 21, 22, 23] =
  [2 ^ 63, 0, 2 ^ 64 - 1, 2 ^ 64 - 1, 7, 7, 2 ^ 64 - 2 ^ 31, 0, 2 ^ 64 - 1, 7]
#guard implRegs divTable 100 [7, 8, 9, 28, 29, 30, 20, 21, 22, 23] =
  [2 ^ 63, 0, 2 ^ 64 - 1, 2 ^ 64 - 1, 7, 7, 2 ^ 64 - 2 ^ 31, 0, 2 ^ 64 - 1, 7]

/-- High halves: mulhu(-1, -1) = 2^64 - 2, mulh(-1, -1) = 0, mulhsu(-1, 2^64 - 1) = -1,
mulh(-2^63, -2^63) = 2^62. -/
def mulHigh : List Instr :=
  [ .itype .addi 5 0 0xfff, .itype .addi 6 0 1, .shiftiop .slli 6 6 63,
    .mul .mulhu 7 5 5, .mul .mulh 8 5 5, .mul .mulhsu 9 5 5, .mul .mulh 28 6 6,
    .mul .mul 29 5 5 ] ++ exit0

#guard specRegs mulHigh 100 [7, 8, 9, 28, 29] = [2 ^ 64 - 2, 0, 2 ^ 64 - 1, 2 ^ 62, 1]
#guard implRegs mulHigh 100 [7, 8, 9, 28, 29] = [2 ^ 64 - 2, 0, 2 ^ 64 - 1, 2 ^ 62, 1]

/-- A doubleword stored at the odd address 0x3003 and read back whole and in parts. -/
def misaligned : List Instr :=
  [ .utype .lui 10 3, .itype .addi 10 10 3,                         -- x10 = 0x3003
    .utype .lui 5 0x81828, .itype .addi 5 5 0x384,                  -- x5 = 0xffffffff81828384
    .shiftiop .slli 5 5 32, .itype .addi 5 5 0x7f6,                 -- x5 = 0x81828384000007f6
    .store .sd 10 5 0, .load .ld 6 10 0, .load .lw 7 10 4, .load .lhu 8 10 1, .load .lb 9 10 7,
    .load .lbu 28 10 7 ] ++ exit0

#guard specRegs misaligned 100 [6, 7, 8, 9, 28] =
  [0x81828384000007f6, 0xffffffff81828384, 0x0007, 2 ^ 64 - 0x7f, 0x81]
#guard implRegs misaligned 100 [6, 7, 8, 9, 28] =
  [0x81828384000007f6, 0xffffffff81828384, 0x0007, 2 ^ 64 - 0x7f, 0x81]

/-- A jump to a target that is not a multiple of 4 stops the machine at the jump without
writing the link register; so does a word that is not an instruction. -/
def badJump : List Instr := [.itype .addi 5 0 0x102, .jalr 1 5 0]
#guard (run 10 (specInit badJump)).2.status = .fault (.jumpMisaligned 0x1004 0x102)
#guard specRegs badJump 10 [1] = [0]
#guard (runI DCache.empty 10 (implInit badJump)).2.status = .fault (.jumpMisaligned 0x1004 0x102)

#guard (run 10 (specInit [.itype .addi 5 0 1])).2.status = .fault (.illegal 0x1004 0)

end RvLift.Run.Examples
