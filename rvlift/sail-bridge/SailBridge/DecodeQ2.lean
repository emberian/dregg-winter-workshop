import SailBridge.Decode16

/-! # The compressed decoder against Sail's: quadrant 2 -/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

variable {h : BitVec 16} {σ : SState} {i : Instr}

-- one proof runs every stage of the decoder once per form
set_option maxHeartbeats 2000000 in
theorem dec_quad2 (hz : ZcaOn σ) (hq : h.toNat % 4 = 2) (hi : C.quad2 h = some i) :
    Dec (ext_decode_compressed h) σ (ExpandsTo σ i) := by
  unfold ext_decode_compressed encdec_compressed_backwards
  unfold C.quad2 at hi
  repeat' split at hi
  all_goals first
    | (cases hi; done)
    | skip
  all_goals (cases hi; cnat; cleaf hz)

end RvLift.SailBridge
