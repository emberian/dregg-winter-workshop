import SailBridge.DecodeQ1
import SailBridge.DecodeQ2

/-! # The compressed decoder against Sail's: every parcel `decode16` accepts -/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

variable {h : BitVec 16} {σ : SState}

theorem low2 (h : BitVec 16) : (h.extractLsb' 0 2).toNat = h.toNat % 4 := by
  rw [field'_toNat]; simp

/-- **The compressed decoder is Sail's decoder followed by Sail's expansion**, for every parcel our
decoder reads as an instruction. -/
theorem decode16_sail (hz : ZcaOn σ) {i : Instr} (hi : decode16 h = some i) :
    ∃ c, seq (ext_decode_compressed h) σ = .ok c σ ∧ ExpandsTo σ i c := by
  unfold decode16 at hi
  split at hi <;> rename_i hq <;> (try rw [low2] at hq)
  · exact dec_quad0 hz hq hi
  · exact dec_quad1 hz hq hi
  · exact dec_quad2 hz hq hi
  · cases hi

end RvLift.SailBridge
