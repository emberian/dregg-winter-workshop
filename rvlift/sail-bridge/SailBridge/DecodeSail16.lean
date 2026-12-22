import SailBridge.DecodeQ1
import SailBridge.DecodeQ2
import SailBridge.DecodeIllegal16
import Dsig.Tactics.StdAxioms

/-! # The compressed decoder against Sail's: every parcel -/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

variable {h : BitVec 16} {σ : SState}

theorem low2 (h : BitVec 16) : (h.extractLsb' 0 2).toNat = h.toNat % 4 := by
  rw [field'_toNat]; simp

/-- **The compressed decoder is Sail's decoder followed by Sail's expansion**, for every parcel our
decoder reads as an instruction. -/
theorem decode16_sail (hz : ZcaOn σ) {i : Instr} (hi : decode16 h = some i) :
    ∃ c, seq (ext_decode_compressed h) σ = .ok c σ ∧ ExpandsTo i c := by
  unfold decode16 at hi
  split at hi <;> rename_i hq <;> (try rw [low2] at hq)
  · exact dec_quad0 hz hq hi
  · exact dec_quad1 hz hq hi
  · exact dec_quad2 hz hq hi
  · cases hi

/-- **Every other parcel is illegal in Sail too**, unless it starts a 32-bit instruction. -/
theorem decode16_illegal (hz : ZcaOn σ) (hw : isWide h = false) (hn : decode16 h = none) :
    seq (ext_decode_compressed h) σ = .ok (.C_ILLEGAL h) σ := by
  suffices Dec (ext_decode_compressed h) σ (· = .C_ILLEGAL h) by
    obtain ⟨c, h1, h2⟩ := this
    rw [h1, h2]
  unfold decode16 at hn
  split at hn
  · rename_i hq; rw [low2] at hq; exact illegal_quad0 hz hq hn
  · rename_i hq; rw [low2] at hq; exact illegal_quad1 hz hq hn
  · rename_i hq; rw [low2] at hq; exact illegal_quad2 hz hq hn
  · rename_i h0 h1 h2
    have hw' : (h.extractLsb' 0 2).toNat ≠ 3 := fun e => by
      have : isWide h = true := by
        simp only [isWide, beq_iff_eq]; exact BitVec.eq_of_toNat_eq e
      rw [this] at hw; cases hw
    have hlt : (h.extractLsb' 0 2).toNat < 4 := (h.extractLsb' 0 2).isLt
    simp only [imp_false] at h0 h1 h2
    omega

#assert_std_axioms decode16_sail decode16_illegal

end RvLift.SailBridge
