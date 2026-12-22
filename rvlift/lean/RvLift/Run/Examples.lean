import RvLift.Run.Machine

/-!
# Small programs run on the specification and on the runner

Each program is a list of instructions, encoded with `encode`, placed at `0x1000`; both
`RvLift.Isa.run` (interpreted at elaboration) and `RvLift.Run.runI` execute it, and the
`#guard`s compare what they report with values known independently of this code: the
90th Fibonacci number, the M extension's table of division by zero and overflow
(Volume I, "Division Operations"), products whose high halves are known, a doubleword
stored and loaded at an odd address, a loop of compressed instructions (also placed so that its
32-bit instructions are not 4-byte aligned, and so that one crosses a page), and the fault for an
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

/-- A program given by its 16-bit parcels. -/
def parcels (p : List (BitVec 16)) : List (BitVec 8) :=
  p.flatMap fun h => [h.extractLsb' 0 8, h.extractLsb' 8 8]

/-- A compressed loop, as LLVM 23.1.5 (`llvm-mc -mattr=+c`) assembles it: `c.li a0,10; c.li a1,0; L: c.add a1,a0;
c.addi a0,-1; c.bnez a0,L; c.mv a0,a1; addi a7,x0,93; ecall`. The two 32-bit instructions start at
`0x100c`; with a leading `c.nop` they start at `0x100e`, off a 4-byte boundary. -/
def csum : List (BitVec 16) := [0x4529, 0x4581, 0x95aa, 0x157d, 0xfd75, 0x852e, 0x0893, 0x05d0, 0x0073, 0x0000]

def cinit (at_ : Word) (p : List (BitVec 16)) : State :=
  { specInit [] with pc := at_, mem := Mem.writeBytes (fun _ => 0) at_ (parcels p) }
def cinitI (at_ : UInt64) (p : List (BitVec 16)) : IState :=
  { implInit [] with pc := at_, mem := PMem.empty.writeList at_ ((parcels p).map UInt8.ofBitVec) }

-- 10 + 9 + ... + 1 = 55, in 2 + 3 * 10 + 3 instructions
#guard run 100 (cinit base csum) |>.2.status = .halted 55
#guard (run 100 (cinit base csum)).1 = 35
#guard (runI DCache.empty 100 (cinitI 0x1000 csum)).2.status = .halted 55
#guard (run 100 (cinit base (0x0001 :: csum))).2.status = .halted 55
#guard (runI DCache.empty 100 (cinitI 0x1000 (0x0001 :: csum))).2.status = .halted 55
-- the 32-bit `addi a7,x0,93` straddles the page boundary at 0x2000
#guard (run 100 (cinit 0x1ff2 csum)).2.status = .halted 55
#guard (runI DCache.empty 100 (cinitI 0x1ff2 csum)).2.status = .halted 55

/-- The forms, against the same assembler: `c.jr ra` (`ret`), `c.ebreak`, `c.addi16sp sp,-64`,
`c.addi4spn a0,sp,16`, `c.sdsp ra,56(sp)`, `c.ldsp ra,56(sp)`, `c.lui a5,1`, `c.srai a5,63`,
`c.lw a5,4(a0)`, `c.sd a5,8(a0)`, `c.subw a5,a4`, `c.jalr a5`; the all-zero parcel is illegal. -/
def cforms : List (BitVec 16 × Option Instr) :=
  [ (0x8082, some (.jalr 0 1 0)), (0x9002, some .ebreak), (0x7139, some (.itype .addi 2 2 0xfc0)),
    (0x0808, some (.itype .addi 10 2 16)), (0xfc06, some (.store .sd 2 1 56)),
    (0x70e2, some (.load .ld 1 2 56)), (0x6785, some (.utype .lui 15 1)),
    (0x97fd, some (.shiftiop .srai 15 15 63)), (0x415c, some (.load .lw 15 10 4)),
    (0xe51c, some (.store .sd 10 15 8)), (0x9f99, some (.rtypew .subw 15 15 14)),
    (0x9782, some (.jalr 1 15 0)), (0x0000, none) ]
#guard cforms.all fun (h, i) => decode16 h = i

/-- `c.jalr a0` with `a0 = 0x100b`: bit 0 of the target is cleared, a target with bit 1 set is
allowed, and the link is the address two bytes on. -/
def jump2 : State := { cinit 0x1010 [0x9502] with x := fun _ => 0x100b }
#guard decodeAt jump2 = some (.jalr 1 10 0, 2)
#guard (step jump2).pc = 0x100a
#guard (step jump2).reg 1 = 0x1012

#guard (run 10 (specInit [.itype .addi 5 0 1])).2.status = .fault (.illegal 0x1004 0)

end RvLift.Run.Examples
