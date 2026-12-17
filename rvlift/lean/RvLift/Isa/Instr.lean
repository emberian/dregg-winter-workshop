import RvLift.Isa.Machine

/-!
# RV64IM instructions

One constructor per instruction format and operation group, in the shape of the Sail
RISC-V model's `ast` (`RTYPE`, `ITYPE`, `SHIFTIOP`, `RTYPEW`, `SHIFTIWOP`, `ADDIW`,
`UTYPE`, `JAL`, `JALR`, `BTYPE`, `LOAD`, `STORE`, `MUL`/`DIV`/`REM`, their W forms,
`FENCE`, `ECALL`, `EBREAK`), with the operation as an enumeration. Every RV64IM
instruction is one constructor applied to one operation:

* OP: ADD SUB SLL SLT SLTU XOR SRL SRA OR AND; OP-32: ADDW SUBW SLLW SRLW SRAW
* OP-IMM: ADDI SLTI SLTIU XORI ORI ANDI SLLI SRLI SRAI; OP-IMM-32: ADDIW SLLIW SRLIW SRAIW
* LUI AUIPC JAL JALR; BRANCH: BEQ BNE BLT BGE BLTU BGEU
* LOAD: LB LH LW LD LBU LHU LWU; STORE: SB SH SW SD
* M: MUL MULH MULHSU MULHU DIV DIVU REM REMU; MULW DIVW DIVUW REMW REMUW
* FENCE (all MISC-MEM encodings with funct3 = 0, a no-op here), ECALL, EBREAK

The immediates are kept as the manual's bit fields: 12 bits for I and S, 13 for B and
21 for J (bit 0 always zero), 20 for U, 6 for RV64 shift amounts and 5 for the W
shifts. Each operation's value is defined here on `BitVec`, as the manual states it.
-/

namespace RvLift.Isa

inductive ROp where
  | add | sub | sll | slt | sltu | xor | srl | sra | or | and
  deriving DecidableEq, Repr

inductive IOp where
  | addi | slti | sltiu | xori | ori | andi
  deriving DecidableEq, Repr

inductive SOp where
  | slli | srli | srai
  deriving DecidableEq, Repr

inductive RWOp where
  | addw | subw | sllw | srlw | sraw
  deriving DecidableEq, Repr

inductive UOp where
  | lui | auipc
  deriving DecidableEq, Repr

inductive BOp where
  | beq | bne | blt | bge | bltu | bgeu
  deriving DecidableEq, Repr

inductive LOp where
  | lb | lh | lw | ld | lbu | lhu | lwu
  deriving DecidableEq, Repr

inductive SWidth where
  | sb | sh | sw | sd
  deriving DecidableEq, Repr

inductive MOp where
  | mul | mulh | mulhsu | mulhu | div | divu | rem | remu
  deriving DecidableEq, Repr

inductive MWOp where
  | mulw | divw | divuw | remw | remuw
  deriving DecidableEq, Repr

inductive Instr where
  | rtype (op : ROp) (rd rs1 rs2 : Reg)
  | itype (op : IOp) (rd rs1 : Reg) (imm : BitVec 12)
  | shiftiop (op : SOp) (rd rs1 : Reg) (shamt : BitVec 6)
  | rtypew (op : RWOp) (rd rs1 rs2 : Reg)
  | shiftiwop (op : SOp) (rd rs1 : Reg) (shamt : BitVec 5)
  | addiw (rd rs1 : Reg) (imm : BitVec 12)
  | utype (op : UOp) (rd : Reg) (imm : BitVec 20)
  | jal (rd : Reg) (imm : BitVec 21)
  | jalr (rd rs1 : Reg) (imm : BitVec 12)
  | branch (op : BOp) (rs1 rs2 : Reg) (imm : BitVec 13)
  | load (op : LOp) (rd rs1 : Reg) (imm : BitVec 12)
  | store (op : SWidth) (rs1 rs2 : Reg) (imm : BitVec 12)
  | mul (op : MOp) (rd rs1 rs2 : Reg)
  | mulw (op : MWOp) (rd rs1 rs2 : Reg)
  | fence
  | ecall
  | ebreak
  deriving DecidableEq, Repr

/-! ## Values of the operations -/

/-- Signed division as the M extension defines it, at any width: division by zero
gives all ones (-1), and the overflow `-2^(n-1) / -1` gives the dividend. -/
def divS {n : Nat} (a b : BitVec n) : BitVec n :=
  if b = 0 then BitVec.allOnes n
  else if a = BitVec.intMin n ∧ b = BitVec.allOnes n then a
  else a.sdiv b

/-- Unsigned division: division by zero gives all ones (2^n - 1). -/
def divU {n : Nat} (a b : BitVec n) : BitVec n :=
  if b = 0 then BitVec.allOnes n else a / b

/-- Signed remainder (sign of the dividend): by zero gives the dividend, the overflow
case gives 0. -/
def remS {n : Nat} (a b : BitVec n) : BitVec n :=
  if b = 0 then a
  else if a = BitVec.intMin n ∧ b = BitVec.allOnes n then 0
  else a.srem b

/-- Unsigned remainder: by zero gives the dividend. -/
def remU {n : Nat} (a b : BitVec n) : BitVec n :=
  if b = 0 then a else a % b

/-- `1` if the condition holds, else `0` (SLT and friends). -/
def bit (c : Bool) : Word := if c then 1 else 0

/-- OP: `rd := rs1 op rs2`. Register shift amounts are `rs2[5:0]`. -/
def ROp.eval : ROp → Word → Word → Word
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .sll, a, b => a <<< b.extractLsb' 0 6
  | .slt, a, b => bit (a.slt b)
  | .sltu, a, b => bit (a.ult b)
  | .xor, a, b => a ^^^ b
  | .srl, a, b => a >>> b.extractLsb' 0 6
  | .sra, a, b => a.sshiftRight' (b.extractLsb' 0 6)
  | .or, a, b => a ||| b
  | .and, a, b => a &&& b

/-- OP-IMM: `rd := rs1 op sext(imm)`. -/
def IOp.eval : IOp → Word → BitVec 12 → Word
  | .addi, a, i => a + i.signExtend 64
  | .slti, a, i => bit (a.slt (i.signExtend 64))
  | .sltiu, a, i => bit (a.ult (i.signExtend 64))
  | .xori, a, i => a ^^^ i.signExtend 64
  | .ori, a, i => a ||| i.signExtend 64
  | .andi, a, i => a &&& i.signExtend 64

/-- SLLI/SRLI/SRAI with a 6-bit shift amount. -/
def SOp.eval : SOp → Word → BitVec 6 → Word
  | .slli, a, s => a <<< s
  | .srli, a, s => a >>> s
  | .srai, a, s => a.sshiftRight' s

/-- SLLIW/SRLIW/SRAIW: shift the low 32 bits, sign-extend the 32-bit result. -/
def SOp.evalW : SOp → Word → BitVec 5 → Word
  | .slli, a, s => sext32 (lo32 a <<< s)
  | .srli, a, s => sext32 (lo32 a >>> s)
  | .srai, a, s => sext32 ((lo32 a).sshiftRight' s)

/-- OP-32: operate on the low 32 bits, sign-extend; shift amounts are `rs2[4:0]`. -/
def RWOp.eval : RWOp → Word → Word → Word
  | .addw, a, b => sext32 (lo32 a + lo32 b)
  | .subw, a, b => sext32 (lo32 a - lo32 b)
  | .sllw, a, b => sext32 (lo32 a <<< b.extractLsb' 0 5)
  | .srlw, a, b => sext32 (lo32 a >>> b.extractLsb' 0 5)
  | .sraw, a, b => sext32 ((lo32 a).sshiftRight' (b.extractLsb' 0 5))

/-- ADDIW: `rd := sext32(rs1[31:0] + imm)`. -/
def addiwEval (a : Word) (i : BitVec 12) : Word := sext32 (lo32 a + i.signExtend 32)

/-- The U-type immediate as a value: `sext(imm << 12)`. -/
def uimm (i : BitVec 20) : Word := sext32 (i ++ (0 : BitVec 12))

/-- BRANCH conditions. -/
def BOp.cond : BOp → Word → Word → Bool
  | .beq, a, b => a == b
  | .bne, a, b => a != b
  | .blt, a, b => a.slt b
  | .bge, a, b => !a.slt b
  | .bltu, a, b => a.ult b
  | .bgeu, a, b => !a.ult b

/-- The value a load writes to `rd`, from memory at address `a`. -/
def LOp.load : LOp → Mem → Word → Word
  | .lb, m, a => (m.read8 a).signExtend 64
  | .lh, m, a => (m.read16 a).signExtend 64
  | .lw, m, a => (m.read32 a).signExtend 64
  | .ld, m, a => m.read64 a
  | .lbu, m, a => (m.read8 a).setWidth 64
  | .lhu, m, a => (m.read16 a).setWidth 64
  | .lwu, m, a => (m.read32 a).setWidth 64

/-- A store of the low 1, 2, 4 or 8 bytes of `v` at address `a`. -/
def SWidth.store : SWidth → Mem → Word → Word → Mem
  | .sb, m, a, v => m.write8 a (v.setWidth 8)
  | .sh, m, a, v => m.write16 a (v.setWidth 16)
  | .sw, m, a, v => m.write32 a (v.setWidth 32)
  | .sd, m, a, v => m.write64 a v

/-- The M extension, XLEN-wide. MULH* are the high 64 bits of the 128-bit product of
the operands extended as signed or unsigned. -/
def MOp.eval : MOp → Word → Word → Word
  | .mul, a, b => a * b
  | .mulh, a, b => (a.signExtend 128 * b.signExtend 128).extractLsb' 64 64
  | .mulhsu, a, b => (a.signExtend 128 * b.setWidth 128).extractLsb' 64 64
  | .mulhu, a, b => (a.setWidth 128 * b.setWidth 128).extractLsb' 64 64
  | .div, a, b => divS a b
  | .divu, a, b => divU a b
  | .rem, a, b => remS a b
  | .remu, a, b => remU a b

/-- The M extension's W forms: on the low 32 bits, result sign-extended. -/
def MWOp.eval : MWOp → Word → Word → Word
  | .mulw, a, b => sext32 (lo32 a * lo32 b)
  | .divw, a, b => sext32 (divS (lo32 a) (lo32 b))
  | .divuw, a, b => sext32 (divU (lo32 a) (lo32 b))
  | .remw, a, b => sext32 (remS (lo32 a) (lo32 b))
  | .remuw, a, b => sext32 (remU (lo32 a) (lo32 b))

end RvLift.Isa
