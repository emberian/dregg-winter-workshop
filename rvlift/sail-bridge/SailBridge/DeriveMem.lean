import SailBridge.Derive

/-! # The derived loads and stores, compared with the hand table

Each entry's theorem has the four uniform hypotheses, `MemRegion σ s m` once per region, and
the access checks of its normal form per access (`accessLeaves`); a store's conclusion is
`RetiresMem` (Sail's byte map holds the memory after the store). -/

open Sail LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge.Derived

/-! ## Loads -/

derive_sem ld (rd rs1 : Reg) (imm : BitVec 12) :
  execute_LOAD imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) false 8
  table sem (.load .ld rd rs1 imm)

derive_sem lb (rd rs1 : Reg) (imm : BitVec 12) :
  execute_LOAD imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) false 1
  table sem (.load .lb rd rs1 imm)
derive_sem lh (rd rs1 : Reg) (imm : BitVec 12) :
  execute_LOAD imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) false 2
  table sem (.load .lh rd rs1 imm)
derive_sem lw (rd rs1 : Reg) (imm : BitVec 12) :
  execute_LOAD imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) false 4
  table sem (.load .lw rd rs1 imm)
derive_sem lbu (rd rs1 : Reg) (imm : BitVec 12) :
  execute_LOAD imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) true 1
  table sem (.load .lbu rd rs1 imm)
derive_sem lhu (rd rs1 : Reg) (imm : BitVec 12) :
  execute_LOAD imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) true 2
  table sem (.load .lhu rd rs1 imm)
derive_sem lwu (rd rs1 : Reg) (imm : BitVec 12) :
  execute_LOAD imm (.Regidx (rbits rs1)) (.Regidx (rbits rd)) true 4
  table sem (.load .lwu rd rs1 imm)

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

end RvLift.SailBridge.Derived
