import SailBridge.Derive

/-! # The derived table entries, compared with the hand table -/

open Sail LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge.Derived

/-! ## R-type -/

derive_sem add (rd rs1 rs2 : Reg) :
  execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .ADD
  table sem (.rtype .add rd rs1 rs2)
derive_sem sub (rd rs1 rs2 : Reg) :
  execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SUB
  table sem (.rtype .sub rd rs1 rs2)
derive_sem sll (rd rs1 rs2 : Reg) :
  execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SLL
  table sem (.rtype .sll rd rs1 rs2)
derive_sem slt (rd rs1 rs2 : Reg) :
  execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SLT
  table sem (.rtype .slt rd rs1 rs2)
derive_sem sltu (rd rs1 rs2 : Reg) :
  execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SLTU
  table sem (.rtype .sltu rd rs1 rs2)
derive_sem xor (rd rs1 rs2 : Reg) :
  execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .XOR
  table sem (.rtype .xor rd rs1 rs2)
derive_sem srl (rd rs1 rs2 : Reg) :
  execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SRL
  table sem (.rtype .srl rd rs1 rs2)
derive_sem sra (rd rs1 rs2 : Reg) :
  execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SRA
  table sem (.rtype .sra rd rs1 rs2)
derive_sem or (rd rs1 rs2 : Reg) :
  execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .OR
  table sem (.rtype .or rd rs1 rs2)
derive_sem and (rd rs1 rs2 : Reg) :
  execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .AND
  table sem (.rtype .and rd rs1 rs2)

/-! ## I-type ALU -/

derive_sem addi (rd rs1 : Reg) (imm : BitVec 12) :
  execute_ITYPE imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .ADDI
  table sem (.itype .addi rd rs1 imm)
derive_sem slti (rd rs1 : Reg) (imm : BitVec 12) :
  execute_ITYPE imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SLTI
  table sem (.itype .slti rd rs1 imm)
derive_sem sltiu (rd rs1 : Reg) (imm : BitVec 12) :
  execute_ITYPE imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SLTIU
  table sem (.itype .sltiu rd rs1 imm)
derive_sem xori (rd rs1 : Reg) (imm : BitVec 12) :
  execute_ITYPE imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .XORI
  table sem (.itype .xori rd rs1 imm)
derive_sem ori (rd rs1 : Reg) (imm : BitVec 12) :
  execute_ITYPE imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .ORI
  table sem (.itype .ori rd rs1 imm)
derive_sem andi (rd rs1 : Reg) (imm : BitVec 12) :
  execute_ITYPE imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .ANDI
  table sem (.itype .andi rd rs1 imm)

/-! ## Shifts by an immediate, the 32-bit forms, LUI, AUIPC -/

derive_sem slli (rd rs1 : Reg) (sh : BitVec 6) :
  execute_SHIFTIOP sh (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SLLI
  table sem (.shiftiop .slli rd rs1 sh)
derive_sem srli (rd rs1 : Reg) (sh : BitVec 6) :
  execute_SHIFTIOP sh (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SRLI
  table sem (.shiftiop .srli rd rs1 sh)
derive_sem srai (rd rs1 : Reg) (sh : BitVec 6) :
  execute_SHIFTIOP sh (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SRAI
  table sem (.shiftiop .srai rd rs1 sh)
derive_sem addw (rd rs1 rs2 : Reg) :
  execute_RTYPEW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .ADDW
  table sem (.rtypew .addw rd rs1 rs2)
derive_sem subw (rd rs1 rs2 : Reg) :
  execute_RTYPEW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SUBW
  table sem (.rtypew .subw rd rs1 rs2)
derive_sem sllw (rd rs1 rs2 : Reg) :
  execute_RTYPEW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SLLW
  table sem (.rtypew .sllw rd rs1 rs2)
derive_sem srlw (rd rs1 rs2 : Reg) :
  execute_RTYPEW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SRLW
  table sem (.rtypew .srlw rd rs1 rs2)
derive_sem sraw (rd rs1 rs2 : Reg) :
  execute_RTYPEW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SRAW
  table sem (.rtypew .sraw rd rs1 rs2)
derive_sem slliw (rd rs1 : Reg) (sh : BitVec 5) :
  execute_SHIFTIWOP sh (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SLLIW
  table sem (.shiftiwop .slli rd rs1 sh)
derive_sem srliw (rd rs1 : Reg) (sh : BitVec 5) :
  execute_SHIFTIWOP sh (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SRLIW
  table sem (.shiftiwop .srli rd rs1 sh)
derive_sem sraiw (rd rs1 : Reg) (sh : BitVec 5) :
  execute_SHIFTIWOP sh (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SRAIW
  table sem (.shiftiwop .srai rd rs1 sh)
derive_sem addiw (rd rs1 : Reg) (imm : BitVec 12) :
  execute_ADDIW imm (.Regidx (rbits rs1)) (.Regidx (rbits rd))
  table sem (.addiw rd rs1 imm)
derive_sem lui (rd : Reg) (imm : BitVec 20) :
  execute_UTYPE imm (.Regidx (rbits rd)) .LUI
  table sem (.utype .lui rd imm)
derive_sem auipc (rd : Reg) (imm : BitVec 20) :
  execute_UTYPE imm (.Regidx (rbits rd)) .AUIPC
  table sem (.utype .auipc rd imm)

/-! ## Control flow -/

derive_sem jal (rd : Reg) (imm : BitVec 21) :
  execute_JAL imm (.Regidx (rbits rd))
  table sem (.jal rd imm)
derive_sem jalr (rd rs1 : Reg) (imm : BitVec 12) :
  execute_JALR imm (.Regidx (rbits rs1)) (.Regidx (rbits rd))
  table sem (.jalr rd rs1 imm)
derive_sem beq (rs1 rs2 : Reg) (imm : BitVec 13) :
  execute_BTYPE imm (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) .BEQ
  table sem (.branch .beq rs1 rs2 imm)
derive_sem bne (rs1 rs2 : Reg) (imm : BitVec 13) :
  execute_BTYPE imm (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) .BNE
  table sem (.branch .bne rs1 rs2 imm)
derive_sem blt (rs1 rs2 : Reg) (imm : BitVec 13) :
  execute_BTYPE imm (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) .BLT
  table sem (.branch .blt rs1 rs2 imm)
derive_sem bge (rs1 rs2 : Reg) (imm : BitVec 13) :
  execute_BTYPE imm (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) .BGE
  table sem (.branch .bge rs1 rs2 imm)
derive_sem bltu (rs1 rs2 : Reg) (imm : BitVec 13) :
  execute_BTYPE imm (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) .BLTU
  table sem (.branch .bltu rs1 rs2 imm)
derive_sem bgeu (rs1 rs2 : Reg) (imm : BitVec 13) :
  execute_BTYPE imm (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) .BGEU
  table sem (.branch .bgeu rs1 rs2 imm)

/-! ## Loads -/

derive_sem ld (rd rs1 : Reg) (imm : BitVec 12) :
  execute_LOAD imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) false 8
  table sem (.load .ld rd rs1 imm)

end RvLift.SailBridge.Derived
