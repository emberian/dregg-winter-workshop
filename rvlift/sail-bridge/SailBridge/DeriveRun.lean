import SailBridge.Derive

/-! # The derived table entries, compared with the hand table -/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge.Derived

/-! ## R-type -/

derive_sem add (rd rs1 rs2 : Reg) :
  execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .ADD
  table (.rtype .add rd rs1 rs2)
derive_sem sub (rd rs1 rs2 : Reg) :
  execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SUB
  table (.rtype .sub rd rs1 rs2)
derive_sem sll (rd rs1 rs2 : Reg) :
  execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SLL
  table (.rtype .sll rd rs1 rs2)
derive_sem slt (rd rs1 rs2 : Reg) :
  execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SLT
  table (.rtype .slt rd rs1 rs2)
derive_sem sltu (rd rs1 rs2 : Reg) :
  execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SLTU
  table (.rtype .sltu rd rs1 rs2)
derive_sem xor (rd rs1 rs2 : Reg) :
  execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .XOR
  table (.rtype .xor rd rs1 rs2)
derive_sem srl (rd rs1 rs2 : Reg) :
  execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SRL
  table (.rtype .srl rd rs1 rs2)
derive_sem sra (rd rs1 rs2 : Reg) :
  execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SRA
  table (.rtype .sra rd rs1 rs2)
derive_sem or (rd rs1 rs2 : Reg) :
  execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .OR
  table (.rtype .or rd rs1 rs2)
derive_sem and (rd rs1 rs2 : Reg) :
  execute_RTYPE (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .AND
  table (.rtype .and rd rs1 rs2)

/-! ## I-type ALU -/

derive_sem addi (rd rs1 : Reg) (imm : BitVec 12) :
  execute_ITYPE imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .ADDI
  table (.itype .addi rd rs1 imm)
derive_sem slti (rd rs1 : Reg) (imm : BitVec 12) :
  execute_ITYPE imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SLTI
  table (.itype .slti rd rs1 imm)
derive_sem sltiu (rd rs1 : Reg) (imm : BitVec 12) :
  execute_ITYPE imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SLTIU
  table (.itype .sltiu rd rs1 imm)
derive_sem xori (rd rs1 : Reg) (imm : BitVec 12) :
  execute_ITYPE imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .XORI
  table (.itype .xori rd rs1 imm)
derive_sem ori (rd rs1 : Reg) (imm : BitVec 12) :
  execute_ITYPE imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .ORI
  table (.itype .ori rd rs1 imm)
derive_sem andi (rd rs1 : Reg) (imm : BitVec 12) :
  execute_ITYPE imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .ANDI
  table (.itype .andi rd rs1 imm)

/-! ## Shifts by an immediate, the 32-bit forms, LUI, AUIPC -/

derive_sem slli (rd rs1 : Reg) (sh : BitVec 6) :
  execute_SHIFTIOP sh (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SLLI
  table (.shiftiop .slli rd rs1 sh)
derive_sem srli (rd rs1 : Reg) (sh : BitVec 6) :
  execute_SHIFTIOP sh (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SRLI
  table (.shiftiop .srli rd rs1 sh)
derive_sem srai (rd rs1 : Reg) (sh : BitVec 6) :
  execute_SHIFTIOP sh (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SRAI
  table (.shiftiop .srai rd rs1 sh)
derive_sem addw (rd rs1 rs2 : Reg) :
  execute_RTYPEW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .ADDW
  table (.rtypew .addw rd rs1 rs2)
derive_sem subw (rd rs1 rs2 : Reg) :
  execute_RTYPEW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SUBW
  table (.rtypew .subw rd rs1 rs2)
derive_sem sllw (rd rs1 rs2 : Reg) :
  execute_RTYPEW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SLLW
  table (.rtypew .sllw rd rs1 rs2)
derive_sem srlw (rd rs1 rs2 : Reg) :
  execute_RTYPEW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SRLW
  table (.rtypew .srlw rd rs1 rs2)
derive_sem sraw (rd rs1 rs2 : Reg) :
  execute_RTYPEW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SRAW
  table (.rtypew .sraw rd rs1 rs2)
derive_sem slliw (rd rs1 : Reg) (sh : BitVec 5) :
  execute_SHIFTIWOP sh (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SLLIW
  table (.shiftiwop .slli rd rs1 sh)
derive_sem srliw (rd rs1 : Reg) (sh : BitVec 5) :
  execute_SHIFTIWOP sh (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SRLIW
  table (.shiftiwop .srli rd rs1 sh)
derive_sem sraiw (rd rs1 : Reg) (sh : BitVec 5) :
  execute_SHIFTIWOP sh (.Regidx (rbits rs1)) (.Regidx (rbits rd)) .SRAIW
  table (.shiftiwop .srai rd rs1 sh)
derive_sem addiw (rd rs1 : Reg) (imm : BitVec 12) :
  execute_ADDIW imm (.Regidx (rbits rs1)) (.Regidx (rbits rd))
  table (.addiw rd rs1 imm)
derive_sem lui (rd : Reg) (imm : BitVec 20) :
  execute_UTYPE imm (.Regidx (rbits rd)) .LUI
  table (.utype .lui rd imm)
derive_sem auipc (rd : Reg) (imm : BitVec 20) :
  execute_UTYPE imm (.Regidx (rbits rd)) .AUIPC
  table (.utype .auipc rd imm)

/-! ## Control flow -/

derive_sem jal (rd : Reg) (imm : BitVec 21) :
  execute_JAL imm (.Regidx (rbits rd))
  table (.jal rd imm)
derive_sem jalr (rd rs1 : Reg) (imm : BitVec 12) :
  execute_JALR imm (.Regidx (rbits rs1)) (.Regidx (rbits rd))
  table (.jalr rd rs1 imm)
derive_sem beq (rs1 rs2 : Reg) (imm : BitVec 13) :
  execute_BTYPE imm (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) .BEQ
  table (.branch .beq rs1 rs2 imm)
derive_sem bne (rs1 rs2 : Reg) (imm : BitVec 13) :
  execute_BTYPE imm (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) .BNE
  table (.branch .bne rs1 rs2 imm)
derive_sem blt (rs1 rs2 : Reg) (imm : BitVec 13) :
  execute_BTYPE imm (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) .BLT
  table (.branch .blt rs1 rs2 imm)
derive_sem bge (rs1 rs2 : Reg) (imm : BitVec 13) :
  execute_BTYPE imm (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) .BGE
  table (.branch .bge rs1 rs2 imm)
derive_sem bltu (rs1 rs2 : Reg) (imm : BitVec 13) :
  execute_BTYPE imm (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) .BLTU
  table (.branch .bltu rs1 rs2 imm)
derive_sem bgeu (rs1 rs2 : Reg) (imm : BitVec 13) :
  execute_BTYPE imm (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) .BGEU
  table (.branch .bgeu rs1 rs2 imm)

derive_check_axioms

end RvLift.SailBridge.Derived
