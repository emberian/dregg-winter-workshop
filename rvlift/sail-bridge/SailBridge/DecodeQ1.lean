import SailBridge.DecodeAlu16

/-! # The compressed decoder against Sail's: quadrant 1 -/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

variable {h : BitVec 16} {σ : SState} {i : Instr}

-- one proof runs every stage of the decoder once per form
set_option maxHeartbeats 2000000 in
theorem dec_quad1 (hz : ZcaOn σ) (hq : h.toNat % 4 = 1) (hi : C.quad1 h = some i) :
    Dec (ext_decode_compressed h) σ (ExpandsTo σ i) := by
  unfold C.quad1 at hi
  split at hi
  case h_5 h3 => exact dec_alu hz hq h3 hi
  all_goals unfold ext_decode_compressed encdec_compressed_backwards
  · by_cases hr : C.rd h = 0
    · rw [hr] at hi; cases hi; cnat; cleaf hz
    · cases hi; cnat; cleaf hz
  · split at hi
    · cases hi
    · cases hi; cnat; cleaf hz
  · cases hi; cnat; cleaf hz
  · split at hi
    · split at hi
      · cases hi
      · cases hi; cnat; cleaf hz
    · split at hi
      · cases hi
      · cases hi; cnat; cleaf hz
  · cases hi; cnat; cleaf hz
  · cases hi; cnat; cleaf hz
  · rename_i n0 n1 n2 n3 n4 n5 n6
    have e : (h.extractLsb' 13 3).toNat = 7 := by
      have := (h.extractLsb' 13 3).isLt
      simp only [imp_false] at n0 n1 n2 n3 n4 n5 n6
      omega
    clear n0 n1 n2 n3 n4 n5 n6
    cases hi; cnat; cleaf hz

end RvLift.SailBridge
