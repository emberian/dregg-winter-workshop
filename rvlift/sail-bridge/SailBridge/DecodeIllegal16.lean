import SailBridge.Decode16

/-! # The compressed decoder against Sail's: the illegal parcels

`decode16` rejects a parcel in few ways: a reserved `funct3`, a reserved register-register form, and
a form whose register or immediate field must not be zero and is. Each is one lemma with the field's
value as an equation, so that a stage's test is decided from equations alone; `illegal_quad0`,
`illegal_quad1` and `illegal_quad2` collect them. -/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

variable {h : BitVec 16} {σ : SState}

/-- Sail's decoder answers `C_ILLEGAL`. -/
abbrev Illegal (h : BitVec 16) (σ : SState) : Prop := Dec (ext_decode_compressed h) σ (· = .C_ILLEGAL h)

/-- After every stage has failed Sail's decoder answers `C_ILLEGAL`. -/
macro "cillegal" hz:term : tactic => `(tactic| (
  unfold Illegal ext_decode_compressed encdec_compressed_backwards; cnat; cskip $hz; exact ⟨_, rfl, rfl⟩))

theorem f3_lt (h : BitVec 16) : (h.extractLsb' 13 3).toNat < 8 := (h.extractLsb' 13 3).isLt

/-! ## Quadrant 0 -/

theorem ill_0_0 (hz : ZcaOn σ) (hq : h.toNat % 4 = 0) (h3 : (h.extractLsb' 13 3).toNat = 0)
    (hn : C.uimm4spn h = 0) : Illegal h σ := by cillegal hz
theorem ill_0_1 (hz : ZcaOn σ) (hq : h.toNat % 4 = 0) (h3 : (h.extractLsb' 13 3).toNat = 1) : Illegal h σ := by
  cillegal hz
theorem ill_0_4 (hz : ZcaOn σ) (hq : h.toNat % 4 = 0) (h3 : (h.extractLsb' 13 3).toNat = 4) : Illegal h σ := by
  cillegal hz
theorem ill_0_5 (hz : ZcaOn σ) (hq : h.toNat % 4 = 0) (h3 : (h.extractLsb' 13 3).toNat = 5) : Illegal h σ := by
  cillegal hz

theorem illegal_quad0 (hz : ZcaOn σ) (hq : h.toNat % 4 = 0) (hn : C.quad0 h = none) : Illegal h σ := by
  have hlt := f3_lt h
  unfold C.quad0 at hn
  split at hn
  · rename_i h3
    split at hn
    · rename_i h0; exact ill_0_0 hz hq h3 h0
    · cases hn
  · cases hn
  · cases hn
  · cases hn
  · cases hn
  · rename_i n0 n1 n2 n3 n4
    simp only [imp_false] at n0 n1 n2 n3 n4
    have : (h.extractLsb' 13 3).toNat = 1 ∨ (h.extractLsb' 13 3).toNat = 4 ∨ (h.extractLsb' 13 3).toNat = 5 := by omega
    rcases this with h3 | h3 | h3
    · exact ill_0_1 hz hq h3
    · exact ill_0_4 hz hq h3
    · exact ill_0_5 hz hq h3

/-! ## Quadrant 1 -/

theorem ill_1_1 (hz : ZcaOn σ) (hq : h.toNat % 4 = 1) (h3 : (h.extractLsb' 13 3).toNat = 1) (hr : C.rd h = 0) :
    Illegal h σ := by cillegal hz
/-- `c.addi16sp` with a zero immediate is one parcel. -/
theorem ill_6101 (hz : ZcaOn σ) : Illegal 0x6101#16 σ := by
  unfold Illegal ext_decode_compressed encdec_compressed_backwards
  cskip hz
  exact ⟨_, rfl, rfl⟩
theorem ill_1_3sp (hz : ZcaOn σ) (hq : h.toNat % 4 = 1) (h3 : (h.extractLsb' 13 3).toNat = 3) (hr : C.rd h = 2)
    (hn : C.imm16sp h = 0) : Illegal h σ := by
  have e : h = 0x6101#16 := by
    have hlt := h.isLt
    cnat
    simp only [Nat.zero_mod, Nat.add_eq_zero_iff, Nat.mul_eq_zero, Nat.reducePow, Nat.reduceEqDiff, or_false] at hn hq h3 hr
    obtain ⟨⟨⟨⟨h12, h34⟩, h5⟩, h2⟩, h6⟩ := hn
    omega
  subst e
  exact ill_6101 hz
set_option maxHeartbeats 1000000 in
theorem ill_1_3 (hz : ZcaOn σ) (hq : h.toNat % 4 = 1) (h3 : (h.extractLsb' 13 3).toNat = 3) (hr : ¬ C.rd h = 2)
    (hn : C.imm6 h = 0) : Illegal h σ := by cillegal hz
theorem ill_1_4_2 (hz : ZcaOn σ) (hq : h.toNat % 4 = 1) (h3 : (h.extractLsb' 13 3).toNat = 4)
    (h2 : (h.extractLsb' 10 2).toNat = 3) (h1 : (h.extractLsb' 12 1).toNat = 1) (h5 : (h.extractLsb' 5 2).toNat = 2) :
    Illegal h σ := by cillegal hz
theorem ill_1_4_3 (hz : ZcaOn σ) (hq : h.toNat % 4 = 1) (h3 : (h.extractLsb' 13 3).toNat = 4)
    (h2 : (h.extractLsb' 10 2).toNat = 3) (h1 : (h.extractLsb' 12 1).toNat = 1) (h5 : (h.extractLsb' 5 2).toNat = 3) :
    Illegal h σ := by cillegal hz

theorem illegal_alu (hz : ZcaOn σ) (hq : h.toNat % 4 = 1) (h3 : (h.extractLsb' 13 3).toNat = 4) (hn : C.alu h = none) :
    Illegal h σ := by
  have e2 := (h.extractLsb' 10 2).isLt
  have e1 := (h.extractLsb' 12 1).isLt
  have e5 := (h.extractLsb' 5 2).isLt
  unfold C.alu at hn
  split at hn
  · cases hn
  · cases hn
  · cases hn
  · rename_i n0 n1 n2
    simp only [imp_false] at n0 n1 n2
    have h2 : (h.extractLsb' 10 2).toNat = 3 := by omega
    split at hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · cases hn
    · rename_i m0 m1 m2 m3 m4 m5
      have : (h.extractLsb' 12 1).toNat = 1 ∧ ((h.extractLsb' 5 2).toNat = 2 ∨ (h.extractLsb' 5 2).toNat = 3) := by
        by_cases k1 : (h.extractLsb' 12 1).toNat = 0
        · exfalso
          have := m0 k1; have := m1 k1; have := m2 k1; have := m3 k1
          simp only [imp_false] at *
          omega
        · have k : (h.extractLsb' 12 1).toNat = 1 := by omega
          have := m4 k; have := m5 k
          simp only [imp_false] at *
          omega
      obtain ⟨h1, h5 | h5⟩ := this
      · exact ill_1_4_2 hz hq h3 h2 h1 h5
      · exact ill_1_4_3 hz hq h3 h2 h1 h5

theorem illegal_quad1 (hz : ZcaOn σ) (hq : h.toNat % 4 = 1) (hn : C.quad1 h = none) : Illegal h σ := by
  unfold C.quad1 at hn
  split at hn
  · cases hn
  · rename_i h3
    split at hn
    · rename_i hr; exact ill_1_1 hz hq h3 hr
    · cases hn
  · cases hn
  · rename_i h3
    split at hn
    · rename_i hr
      split at hn
      · rename_i h0; exact ill_1_3sp hz hq h3 hr h0
      · cases hn
    · rename_i hr
      split at hn
      · rename_i h0; exact ill_1_3 hz hq h3 hr h0
      · cases hn
  · rename_i h3; exact illegal_alu hz hq h3 hn
  · cases hn
  · cases hn
  · cases hn

/-! ## Quadrant 2 -/

theorem ill_2_1 (hz : ZcaOn σ) (hq : h.toNat % 4 = 2) (h3 : (h.extractLsb' 13 3).toNat = 1) : Illegal h σ := by
  cillegal hz
theorem ill_2_5 (hz : ZcaOn σ) (hq : h.toNat % 4 = 2) (h3 : (h.extractLsb' 13 3).toNat = 5) : Illegal h σ := by
  cillegal hz
theorem ill_2_2 (hz : ZcaOn σ) (hq : h.toNat % 4 = 2) (h3 : (h.extractLsb' 13 3).toNat = 2) (hr : C.rd h = 0) :
    Illegal h σ := by cillegal hz
theorem ill_2_3 (hz : ZcaOn σ) (hq : h.toNat % 4 = 2) (h3 : (h.extractLsb' 13 3).toNat = 3) (hr : C.rd h = 0) :
    Illegal h σ := by cillegal hz
theorem ill_2_4 (hz : ZcaOn σ) (hq : h.toNat % 4 = 2) (h3 : (h.extractLsb' 13 3).toNat = 4)
    (h1 : (h.extractLsb' 12 1).toNat = 0) (h2 : C.rs2 h = 0) (hr : C.rd h = 0) : Illegal h σ := by cillegal hz

theorem illegal_quad2 (hz : ZcaOn σ) (hq : h.toNat % 4 = 2) (hn : C.quad2 h = none) : Illegal h σ := by
  have hlt := f3_lt h
  unfold C.quad2 at hn
  split at hn
  · cases hn
  · rename_i h3
    split at hn
    · rename_i hr; exact ill_2_2 hz hq h3 hr
    · cases hn
  · rename_i h3
    split at hn
    · rename_i hr; exact ill_2_3 hz hq h3 hr
    · cases hn
  · rename_i h3
    split at hn
    · rename_i h1
      split at hn
      · rename_i h2
        split at hn
        · rename_i hr; exact ill_2_4 hz hq h3 h1 h2 hr
        · cases hn
      · cases hn
    · split at hn
      · split at hn <;> cases hn
      · cases hn
  · cases hn
  · cases hn
  · rename_i n0 n1 n2 n3 n4 n5
    simp only [imp_false] at n0 n1 n2 n3 n4 n5
    have : (h.extractLsb' 13 3).toNat = 1 ∨ (h.extractLsb' 13 3).toNat = 5 := by omega
    rcases this with h3 | h3
    · exact ill_2_1 hz hq h3
    · exact ill_2_5 hz hq h3

end RvLift.SailBridge
