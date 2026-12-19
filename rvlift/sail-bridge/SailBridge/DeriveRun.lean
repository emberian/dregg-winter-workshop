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

end RvLift.SailBridge.Derived
