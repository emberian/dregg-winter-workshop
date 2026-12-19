import SailBridge.Derive

/-! # The derived zero-extending loads LWU and LHU, compared with the hand table

Each entry's theorem has the four uniform hypotheses, `MemRegion σ s m c` once per region, and
the access checks of its normal form per access (`accessLeaves`). Two entries per module keep
each inside the module budget on a loaded box. -/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge.Derived

derive_sem lwu (rd rs1 : Reg) (imm : BitVec 12) :
  execute_LOAD imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) true 4
  table sem (.load .lwu rd rs1 imm)
derive_sem lhu (rd rs1 : Reg) (imm : BitVec 12) :
  execute_LOAD imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) true 2
  table sem (.load .lhu rd rs1 imm)

derive_check_axioms

end RvLift.SailBridge.Derived
