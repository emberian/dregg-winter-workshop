import SailBridge.Decode

/-! # The 32-bit decoder against Sail's: OP and OP-32, the M extension included -/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

theorem decode_op (w : BitVec 32) (σ : SState) (hM : MEnabled σ) (i : Instr)
    (hop : Sail.BitVec.extractLsb w 6 0 = 0x33#7)
    (h : decodeOp (funct7 w) (funct3 w) (rdF w).toFin (rs1F w).toFin (rs2F w).toFin = some i) :
    seq (ext_decode w) σ = .ok (sailOf i) σ := by
  simp only [MEnabled] at hM
  unfold decodeOp at h
  split at h
  all_goals first
    | (cases h; done)
    | (rename_i e7 e3
       have h7 := f7_field e7 (by decide)
       have h3 := f3_field e3 (by decide)
       obtain ⟨a1, a2, a3, a4⟩ := f3_subs h3
       cases h
       dleaf [hop, h3, h7, a1, a2, a3, a4, hM, word_ne hop, low15_ne hop])

theorem decode_op32 (w : BitVec 32) (σ : SState) (hM : MEnabled σ) (i : Instr)
    (hop : Sail.BitVec.extractLsb w 6 0 = 0x3b#7)
    (h : decodeOp32 (funct7 w) (funct3 w) (rdF w).toFin (rs1F w).toFin (rs2F w).toFin = some i) :
    seq (ext_decode w) σ = .ok (sailOf i) σ := by
  simp only [MEnabled] at hM
  unfold decodeOp32 at h
  split at h
  all_goals first
    | (cases h; done)
    | (rename_i e7 e3
       have h7 := f7_field e7 (by decide)
       have h3 := f3_field e3 (by decide)
       obtain ⟨a1, a2, a3, a4⟩ := f3_subs h3
       cases h
       dleaf [hop, h3, h7, a1, a2, a3, a4, hM, word_ne hop, low15_ne hop])

end RvLift.SailBridge
