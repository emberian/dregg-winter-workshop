import SailBridge.Derive

/-! # The derived loads LH and LB, compared with the hand table

Each entry's theorem has the four uniform hypotheses, `MemRegion σ s m c` once per region, and
the access checks of its normal form per access (`accessLeaves`). Two entries per module keep
each inside the module budget on a loaded box. -/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge.Derived

derive_sem lh (rd rs1 : Reg) (imm : BitVec 12) :
  execute_LOAD imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) false 2
  table sem (.load .lh rd rs1 imm)
derive_sem lb (rd rs1 : Reg) (imm : BitVec 12) :
  execute_LOAD imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) false 1
  table sem (.load .lb rd rs1 imm)

derive_check_axioms

end RvLift.SailBridge.Derived
