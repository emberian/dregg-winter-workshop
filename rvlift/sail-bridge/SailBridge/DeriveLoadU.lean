import SailBridge.Derive

/-! # The derived zero-extending loads, compared with the hand table

As `SailBridge.DeriveLoad`. -/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge.Derived

derive_sem lbu (rd rs1 : Reg) (imm : BitVec 12) :
  execute_LOAD imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) true 1
  table sem (.load .lbu rd rs1 imm)
derive_sem lhu (rd rs1 : Reg) (imm : BitVec 12) :
  execute_LOAD imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) true 2
  table sem (.load .lhu rd rs1 imm)
derive_sem lwu (rd rs1 : Reg) (imm : BitVec 12) :
  execute_LOAD imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) true 4
  table sem (.load .lwu rd rs1 imm)

derive_check_axioms

end RvLift.SailBridge.Derived
