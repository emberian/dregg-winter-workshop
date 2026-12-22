import SailBridge.Derive

/-! # The derived M extension, compared with the hand table

Sail has one `execute` for the four multiplies (the half and the operands' signedness are its
argument) and one each for divide and remainder (signedness its argument), at 64 and 32 bits. -/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge.Derived

derive_sem mul (rd rs1 rs2 : Reg) :
  execute_MUL (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd))
    { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
  table sem (.mul .mul rd rs1 rs2)
derive_sem mulh (rd rs1 rs2 : Reg) :
  execute_MUL (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd))
    { result_part := .High, signed_rs1 := .Signed, signed_rs2 := .Signed }
  table sem (.mul .mulh rd rs1 rs2)
derive_sem mulhsu (rd rs1 rs2 : Reg) :
  execute_MUL (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd))
    { result_part := .High, signed_rs1 := .Signed, signed_rs2 := .Unsigned }
  table sem (.mul .mulhsu rd rs1 rs2)
derive_sem mulhu (rd rs1 rs2 : Reg) :
  execute_MUL (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd))
    { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }
  table sem (.mul .mulhu rd rs1 rs2)
derive_sem div (rd rs1 rs2 : Reg) :
  execute_DIV (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) false
  table sem (.mul .div rd rs1 rs2)
derive_sem divu (rd rs1 rs2 : Reg) :
  execute_DIV (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) true
  table sem (.mul .divu rd rs1 rs2)
derive_sem rem (rd rs1 rs2 : Reg) :
  execute_REM (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) false
  table sem (.mul .rem rd rs1 rs2)
derive_sem remu (rd rs1 rs2 : Reg) :
  execute_REM (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) true
  table sem (.mul .remu rd rs1 rs2)
derive_sem mulw (rd rs1 rs2 : Reg) :
  execute_MULW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd))
  table sem (.mulw .mulw rd rs1 rs2)
derive_sem divw (rd rs1 rs2 : Reg) :
  execute_DIVW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) false
  table sem (.mulw .divw rd rs1 rs2)
derive_sem divuw (rd rs1 rs2 : Reg) :
  execute_DIVW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) true
  table sem (.mulw .divuw rd rs1 rs2)
derive_sem remw (rd rs1 rs2 : Reg) :
  execute_REMW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) false
  table sem (.mulw .remw rd rs1 rs2)
derive_sem remuw (rd rs1 rs2 : Reg) :
  execute_REMW (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) (.Regidx (rbits rd)) true
  table sem (.mulw .remuw rd rs1 rs2)

derive_check_axioms

end RvLift.SailBridge.Derived
