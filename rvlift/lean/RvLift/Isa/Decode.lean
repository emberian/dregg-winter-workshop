import RvLift.Isa.Instr

/-!
# Decoding and encoding RV64IM

`decode` reads the base formats of the manual (Volume I, chapter 2, "Base Instruction
Formats"; RV64I chapter; M chapter): `opcode = w[6:0]`, `rd = w[11:7]`,
`funct3 = w[14:12]`, `rs1 = w[19:15]`, `rs2 = w[24:20]`, `funct7 = w[31:25]`, and the
I, S, B, U, J immediates. Any word that is not an RV64IM encoding decodes to `none`
(an illegal instruction); in particular every word whose two low bits are not `11`
(compressed encodings) and every reserved funct7/funct3 combination. FENCE: every
MISC-MEM word with funct3 = 0 is a fence (the manual asks base implementations to
treat the reserved fm/rs1/rd values as ordinary fences); FENCE.I (Zifencei) is not
part of RV64IM. ECALL and EBREAK are the two exact SYSTEM words.

`encode` is the inverse on instructions: `RvLift.Isa.decode_encode` proves
`decode (encode i) = some i` for every instruction whose B or J offset is even.
-/

namespace RvLift.Isa

/-! ## Fields -/

def opcode (w : BitVec 32) : BitVec 7 := w.extractLsb' 0 7
def rdF (w : BitVec 32) : BitVec 5 := w.extractLsb' 7 5
def funct3 (w : BitVec 32) : BitVec 3 := w.extractLsb' 12 3
def rs1F (w : BitVec 32) : BitVec 5 := w.extractLsb' 15 5
def rs2F (w : BitVec 32) : BitVec 5 := w.extractLsb' 20 5
def funct7 (w : BitVec 32) : BitVec 7 := w.extractLsb' 25 7
/-- `imm[11:0] = w[31:20]` (I-type). -/
def immI (w : BitVec 32) : BitVec 12 := w.extractLsb' 20 12
/-- `imm[11:5] = w[31:25]`, `imm[4:0] = w[11:7]` (S-type). -/
def immS (w : BitVec 32) : BitVec 12 := w.extractLsb' 25 7 ++ w.extractLsb' 7 5
/-- `imm[12|10:5] = w[31:25]`, `imm[4:1|11] = w[11:7]`, `imm[0] = 0` (B-type). -/
def immB (w : BitVec 32) : BitVec 13 :=
  w.extractLsb' 31 1 ++ w.extractLsb' 7 1 ++ w.extractLsb' 25 6 ++ w.extractLsb' 8 4 ++ (0 : BitVec 1)
/-- `imm[31:12] = w[31:12]` (U-type). -/
def immU (w : BitVec 32) : BitVec 20 := w.extractLsb' 12 20
/-- `imm[20|10:1|11|19:12] = w[31:12]`, `imm[0] = 0` (J-type). -/
def immJ (w : BitVec 32) : BitVec 21 :=
  w.extractLsb' 31 1 ++ w.extractLsb' 12 8 ++ w.extractLsb' 20 1 ++ w.extractLsb' 21 10 ++ (0 : BitVec 1)

/-! ## Decoding by major opcode -/

def decodeOp (f7 : BitVec 7) (f3 : BitVec 3) (rd rs1 rs2 : Reg) : Option Instr :=
  match f7.toNat, f3.toNat with
  | 0, 0 => some (.rtype .add rd rs1 rs2)
  | 32, 0 => some (.rtype .sub rd rs1 rs2)
  | 0, 1 => some (.rtype .sll rd rs1 rs2)
  | 0, 2 => some (.rtype .slt rd rs1 rs2)
  | 0, 3 => some (.rtype .sltu rd rs1 rs2)
  | 0, 4 => some (.rtype .xor rd rs1 rs2)
  | 0, 5 => some (.rtype .srl rd rs1 rs2)
  | 32, 5 => some (.rtype .sra rd rs1 rs2)
  | 0, 6 => some (.rtype .or rd rs1 rs2)
  | 0, 7 => some (.rtype .and rd rs1 rs2)
  | 1, 0 => some (.mul .mul rd rs1 rs2)
  | 1, 1 => some (.mul .mulh rd rs1 rs2)
  | 1, 2 => some (.mul .mulhsu rd rs1 rs2)
  | 1, 3 => some (.mul .mulhu rd rs1 rs2)
  | 1, 4 => some (.mul .div rd rs1 rs2)
  | 1, 5 => some (.mul .divu rd rs1 rs2)
  | 1, 6 => some (.mul .rem rd rs1 rs2)
  | 1, 7 => some (.mul .remu rd rs1 rs2)
  | _, _ => none

def decodeOp32 (f7 : BitVec 7) (f3 : BitVec 3) (rd rs1 rs2 : Reg) : Option Instr :=
  match f7.toNat, f3.toNat with
  | 0, 0 => some (.rtypew .addw rd rs1 rs2)
  | 32, 0 => some (.rtypew .subw rd rs1 rs2)
  | 0, 1 => some (.rtypew .sllw rd rs1 rs2)
  | 0, 5 => some (.rtypew .srlw rd rs1 rs2)
  | 32, 5 => some (.rtypew .sraw rd rs1 rs2)
  | 1, 0 => some (.mulw .mulw rd rs1 rs2)
  | 1, 4 => some (.mulw .divw rd rs1 rs2)
  | 1, 5 => some (.mulw .divuw rd rs1 rs2)
  | 1, 6 => some (.mulw .remw rd rs1 rs2)
  | 1, 7 => some (.mulw .remuw rd rs1 rs2)
  | _, _ => none

/-- OP-IMM. RV64 shifts take `imm[5:0]` as the amount and `imm[11:6]` as funct6. -/
def decodeOpImm (imm : BitVec 12) (f3 : BitVec 3) (rd rs1 : Reg) : Option Instr :=
  let f6 := imm.extractLsb' 6 6
  let sh := imm.extractLsb' 0 6
  match f3.toNat with
  | 0 => some (.itype .addi rd rs1 imm)
  | 2 => some (.itype .slti rd rs1 imm)
  | 3 => some (.itype .sltiu rd rs1 imm)
  | 4 => some (.itype .xori rd rs1 imm)
  | 6 => some (.itype .ori rd rs1 imm)
  | 7 => some (.itype .andi rd rs1 imm)
  | 1 => if f6 = 0 then some (.shiftiop .slli rd rs1 sh) else none
  | 5 => if f6 = 0 then some (.shiftiop .srli rd rs1 sh)
         else if f6 = 16 then some (.shiftiop .srai rd rs1 sh) else none
  | _ => none

/-- OP-IMM-32. The W shifts take `imm[4:0]` as the amount and `imm[11:5]` as funct7. -/
def decodeOpImm32 (imm : BitVec 12) (f3 : BitVec 3) (rd rs1 : Reg) : Option Instr :=
  let f7 := imm.extractLsb' 5 7
  let sh := imm.extractLsb' 0 5
  match f3.toNat with
  | 0 => some (.addiw rd rs1 imm)
  | 1 => if f7 = 0 then some (.shiftiwop .slli rd rs1 sh) else none
  | 5 => if f7 = 0 then some (.shiftiwop .srli rd rs1 sh)
         else if f7 = 32 then some (.shiftiwop .srai rd rs1 sh) else none
  | _ => none

def decodeLoad (f3 : BitVec 3) : Option LOp :=
  match f3.toNat with
  | 0 => some .lb | 1 => some .lh | 2 => some .lw | 3 => some .ld
  | 4 => some .lbu | 5 => some .lhu | 6 => some .lwu
  | _ => none

def decodeStore (f3 : BitVec 3) : Option SWidth :=
  match f3.toNat with
  | 0 => some .sb | 1 => some .sh | 2 => some .sw | 3 => some .sd
  | _ => none

def decodeBranch (f3 : BitVec 3) : Option BOp :=
  match f3.toNat with
  | 0 => some .beq | 1 => some .bne | 4 => some .blt | 5 => some .bge
  | 6 => some .bltu | 7 => some .bgeu
  | _ => none

/-- Decode a 32-bit instruction word; `none` is an illegal instruction. -/
def decode (w : BitVec 32) : Option Instr :=
  let rd := (rdF w).toFin
  let rs1 := (rs1F w).toFin
  let rs2 := (rs2F w).toFin
  match (opcode w).toNat with
  | 0x37 => some (.utype .lui rd (immU w))
  | 0x17 => some (.utype .auipc rd (immU w))
  | 0x6f => some (.jal rd (immJ w))
  | 0x67 => if funct3 w = 0 then some (.jalr rd rs1 (immI w)) else none
  | 0x63 => (decodeBranch (funct3 w)).map fun op => .branch op rs1 rs2 (immB w)
  | 0x03 => (decodeLoad (funct3 w)).map fun op => .load op rd rs1 (immI w)
  | 0x23 => (decodeStore (funct3 w)).map fun op => .store op rs1 rs2 (immS w)
  | 0x13 => decodeOpImm (immI w) (funct3 w) rd rs1
  | 0x1b => decodeOpImm32 (immI w) (funct3 w) rd rs1
  | 0x33 => decodeOp (funct7 w) (funct3 w) rd rs1 rs2
  | 0x3b => decodeOp32 (funct7 w) (funct3 w) rd rs1 rs2
  | 0x0f => if funct3 w = 0 then some .fence else none
  | 0x73 => if w = 0x00000073 then some .ecall
            else if w = 0x00100073 then some .ebreak else none
  | _ => none

/-! ## Encoding -/

/-- A register index as its 5-bit field. -/
def rbits (r : Reg) : BitVec 5 := BitVec.ofFin r

/-- R-type: `funct7 | rs2 | rs1 | funct3 | rd | opcode`. -/
def encR (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (opc : BitVec 7) : BitVec 32 :=
  f7 ++ rbits rs2 ++ rbits rs1 ++ f3 ++ rbits rd ++ opc
/-- I-type: `imm[11:0] | rs1 | funct3 | rd | opcode`. -/
def encI (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (opc : BitVec 7) : BitVec 32 :=
  imm ++ rbits rs1 ++ f3 ++ rbits rd ++ opc
/-- S-type: `imm[11:5] | rs2 | rs1 | funct3 | imm[4:0] | opcode`. -/
def encS (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) (opc : BitVec 7) : BitVec 32 :=
  imm.extractLsb' 5 7 ++ rbits rs2 ++ rbits rs1 ++ f3 ++ imm.extractLsb' 0 5 ++ opc
/-- B-type: `imm[12|10:5] | rs2 | rs1 | funct3 | imm[4:1|11] | opcode`. -/
def encB (imm : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3) (opc : BitVec 7) : BitVec 32 :=
  imm.extractLsb' 12 1 ++ imm.extractLsb' 5 6 ++ rbits rs2 ++ rbits rs1 ++ f3 ++
    imm.extractLsb' 1 4 ++ imm.extractLsb' 11 1 ++ opc
/-- U-type: `imm[31:12] | rd | opcode`. -/
def encU (imm : BitVec 20) (rd : Reg) (opc : BitVec 7) : BitVec 32 :=
  imm ++ rbits rd ++ opc
/-- J-type: `imm[20|10:1|11|19:12] | rd | opcode`. -/
def encJ (imm : BitVec 21) (rd : Reg) (opc : BitVec 7) : BitVec 32 :=
  imm.extractLsb' 20 1 ++ imm.extractLsb' 1 10 ++ imm.extractLsb' 11 1 ++ imm.extractLsb' 12 8 ++
    rbits rd ++ opc

def ROp.f7 : ROp → BitVec 7 | .sub | .sra => 32 | _ => 0
def ROp.f3 : ROp → BitVec 3
  | .add | .sub => 0 | .sll => 1 | .slt => 2 | .sltu => 3 | .xor => 4
  | .srl | .sra => 5 | .or => 6 | .and => 7
def IOp.f3 : IOp → BitVec 3
  | .addi => 0 | .slti => 2 | .sltiu => 3 | .xori => 4 | .ori => 6 | .andi => 7
def SOp.f3 : SOp → BitVec 3 | .slli => 1 | _ => 5
/-- `imm[11:6]` of an RV64 shift; `imm[11:5]` of a W shift is this with a zero appended. -/
def SOp.f6 : SOp → BitVec 6 | .srai => 16 | _ => 0
def RWOp.f7 : RWOp → BitVec 7 | .subw | .sraw => 32 | _ => 0
def RWOp.f3 : RWOp → BitVec 3 | .addw | .subw => 0 | .sllw => 1 | .srlw | .sraw => 5
def BOp.f3 : BOp → BitVec 3
  | .beq => 0 | .bne => 1 | .blt => 4 | .bge => 5 | .bltu => 6 | .bgeu => 7
def LOp.f3 : LOp → BitVec 3
  | .lb => 0 | .lh => 1 | .lw => 2 | .ld => 3 | .lbu => 4 | .lhu => 5 | .lwu => 6
def SWidth.f3 : SWidth → BitVec 3 | .sb => 0 | .sh => 1 | .sw => 2 | .sd => 3
def MOp.f3 : MOp → BitVec 3
  | .mul => 0 | .mulh => 1 | .mulhsu => 2 | .mulhu => 3 | .div => 4 | .divu => 5
  | .rem => 6 | .remu => 7
def MWOp.f3 : MWOp → BitVec 3
  | .mulw => 0 | .divw => 4 | .divuw => 5 | .remw => 6 | .remuw => 7

def encode : Instr → BitVec 32
  | .rtype op rd rs1 rs2 => encR op.f7 rs2 rs1 op.f3 rd 0x33
  | .itype op rd rs1 imm => encI imm rs1 op.f3 rd 0x13
  | .shiftiop op rd rs1 sh => encI (op.f6 ++ sh) rs1 op.f3 rd 0x13
  | .rtypew op rd rs1 rs2 => encR op.f7 rs2 rs1 op.f3 rd 0x3b
  | .shiftiwop op rd rs1 sh => encI (op.f6 ++ (0 : BitVec 1) ++ sh) rs1 op.f3 rd 0x1b
  | .addiw rd rs1 imm => encI imm rs1 0 rd 0x1b
  | .utype .lui rd imm => encU imm rd 0x37
  | .utype .auipc rd imm => encU imm rd 0x17
  | .jal rd imm => encJ imm rd 0x6f
  | .jalr rd rs1 imm => encI imm rs1 0 rd 0x67
  | .branch op rs1 rs2 imm => encB imm rs2 rs1 op.f3 0x63
  | .load op rd rs1 imm => encI imm rs1 op.f3 rd 0x03
  | .store op rs1 rs2 imm => encS imm rs2 rs1 op.f3 0x23
  | .mul op rd rs1 rs2 => encR 1 rs2 rs1 op.f3 rd 0x33
  | .mulw op rd rs1 rs2 => encR 1 rs2 rs1 op.f3 rd 0x3b
  | .fence => 0x0ff0000f
  | .ecall => 0x00000073
  | .ebreak => 0x00100073

end RvLift.Isa
