import SailBridge.Derive

/-! # The derived stores, compared with the hand table

Each entry's theorem has the four uniform hypotheses, `MemRegion σ s m c` once per region, and
the access checks of its normal form per access (`accessLeaves`); it concludes `RetiresMem`
(Sail's byte map holds the memory after the store). -/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge.Derived

/-! ## Stores -/

derive_sem sd (rs1 rs2 : Reg) (imm : BitVec 12) :
  execute_STORE imm (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) 8
  table sem (.store .sd rs1 rs2 imm)

derive_sem sb (rs1 rs2 : Reg) (imm : BitVec 12) :
  execute_STORE imm (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) 1
  table sem (.store .sb rs1 rs2 imm)
derive_sem sh (rs1 rs2 : Reg) (imm : BitVec 12) :
  execute_STORE imm (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) 2
  table sem (.store .sh rs1 rs2 imm)
derive_sem sw (rs1 rs2 : Reg) (imm : BitVec 12) :
  execute_STORE imm (.Regidx (rbits rs2)) (.Regidx (rbits rs1)) 4
  table sem (.store .sw rs1 rs2 imm)

derive_check_axioms

end RvLift.SailBridge.Derived
