import SailBridge.Derive

/-! # The derived stores SH and SB, compared with the hand table (they conclude `RetiresMem`)

Each entry's theorem has the four uniform hypotheses, `MemRegion σ s m c` once per region, and
the access checks of its normal form per access (`accessLeaves`). Two entries per module keep
each inside the module budget on a loaded box. -/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge.Derived

derive_sem sh (rs1 rs2 : Reg) (imm : BitVec 12) :
  execute_STORE imm (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) 2
  table sem (.store .sh rs1 rs2 imm)
derive_sem sb (rs1 rs2 : Reg) (imm : BitVec 12) :
  execute_STORE imm (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) 1
  table sem (.store .sb rs1 rs2 imm)

derive_check_axioms

end RvLift.SailBridge.Derived
