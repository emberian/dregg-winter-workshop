import SailBridge.Decode16

/-! # The compressed decoder against Sail's: quadrant 1, `funct3 = 4` -/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

variable {h : BitVec 16} {σ : SState} {i : Instr}

-- one proof runs every stage of the decoder once per form
set_option maxHeartbeats 2000000 in
theorem dec_alu (hz : ZcaOn σ) (hq : h.toNat % 4 = 1) (h3 : (h.extractLsb' 13 3).toNat = 4) (hi : C.alu h = some i) :
    Dec (ext_decode_compressed h) σ (ExpandsTo σ i) := by
  unfold ext_decode_compressed encdec_compressed_backwards
  unfold C.alu at hi
  split at hi
  · cases hi; cnat; cleaf hz
  · cases hi; cnat; cleaf hz
  · cases hi; cnat; cleaf hz
  · rename_i n0 n1 n2
    have e : (h.extractLsb' 10 2).toNat = 3 := by
      have := (h.extractLsb' 10 2).isLt
      simp only [imp_false] at n0 n1 n2
      omega
    clear n0 n1 n2
    split at hi
    all_goals first
      | (cases hi; done)
      | (cases hi; cnat; cleaf hz)

end RvLift.SailBridge
