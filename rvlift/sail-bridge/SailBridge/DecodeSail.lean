import SailBridge.DecodeOp

/-! # The 32-bit decoder against Sail's: the immediate, memory and control classes, and the whole decoder -/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa

namespace RvLift.SailBridge

theorem decode_opImm (w : BitVec 32) (σ : SState) (i : Instr)
    (hop : Sail.BitVec.extractLsb w 6 0 = 0x13#7)
    (h : decodeOpImm (immI w) (funct3 w) (rdF w).toFin (rs1F w).toFin = some i) :
    seq (ext_decode w) σ = .ok (sailOf i) σ := by
  unfold decodeOpImm at h
  have e6 : (immI w).extractLsb' 6 6 = Sail.BitVec.extractLsb w 31 26 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [immI, Sail.BitVec.extractLsb, BitVec.extractLsb, hj, show 6 + j < 12 by omega,
      show 20 + (6 + j) = 26 + j by omega]
  have e5 : (immI w).extractLsb' 0 6 = Sail.BitVec.extractLsb w 25 20 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [immI, Sail.BitVec.extractLsb, BitVec.extractLsb, hj, show j < 12 by omega]
  simp only [e6, e5] at h
  split at h
  all_goals (rename_i e3; try have h3 := f3_field e3 (by decide))
  all_goals first
    | (cases h; done)
    | (cases h
       dleaf [hop, h3, word_ne hop, low15_ne hop])
    | (split at h
       · rename_i h6; cases h
         dleaf [hop, h3, h6, word_ne hop, low15_ne hop]
       · first
           | (cases h; done)
           | (split at h
              · rename_i h6; cases h
                dleaf [hop, h3, h6, word_ne hop, low15_ne hop]
              · cases h))

theorem decode_opImm32 (w : BitVec 32) (σ : SState) (i : Instr)
    (hop : Sail.BitVec.extractLsb w 6 0 = 0x1b#7)
    (h : decodeOpImm32 (immI w) (funct3 w) (rdF w).toFin (rs1F w).toFin = some i) :
    seq (ext_decode w) σ = .ok (sailOf i) σ := by
  unfold decodeOpImm32 at h
  have e7 : (immI w).extractLsb' 5 7 = Sail.BitVec.extractLsb w 31 25 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [immI, Sail.BitVec.extractLsb, BitVec.extractLsb, hj, show 5 + j < 12 by omega,
      show 20 + (5 + j) = 25 + j by omega]
  have e5 : (immI w).extractLsb' 0 5 = Sail.BitVec.extractLsb w 24 20 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [immI, Sail.BitVec.extractLsb, BitVec.extractLsb, hj, show j < 12 by omega]
  simp only [e7, e5] at h
  split at h
  all_goals (rename_i e3; try have h3 := f3_field e3 (by decide))
  all_goals first
    | (cases h; done)
    | (cases h
       dleaf [hop, h3, word_ne hop, low15_ne hop])
    | (split at h
       · rename_i h6; cases h
         dleaf [hop, h3, h6, word_ne hop, low15_ne hop]
       · first
           | (cases h; done)
           | (split at h
              · rename_i h6; cases h
                dleaf [hop, h3, h6, word_ne hop, low15_ne hop]
              · cases h))

theorem decode_branch (w : BitVec 32) (σ : SState) (op : BOp)
    (hop : Sail.BitVec.extractLsb w 6 0 = 0x63#7) (h : decodeBranch (funct3 w) = some op) :
    seq (ext_decode w) σ = .ok (sailOf (.branch op (rs1F w).toFin (rs2F w).toFin (immB w))) σ := by
  unfold decodeBranch at h
  split at h
  all_goals first
    | (cases h; done)
    | (rename_i e3
       have h3 := f3_field e3 (by decide)
       cases h
       dleaf [hop, h3, word_ne hop, low15_ne hop])

theorem decode_load (w : BitVec 32) (σ : SState) (op : LOp)
    (hop : Sail.BitVec.extractLsb w 6 0 = 0x03#7) (h : decodeLoad (funct3 w) = some op) :
    seq (ext_decode w) σ = .ok (sailOf (.load op (rdF w).toFin (rs1F w).toFin (immI w))) σ := by
  unfold decodeLoad at h
  split at h
  all_goals first
    | (cases h; done)
    | (rename_i e3
       have h3 := f3_field e3 (by decide)
       obtain ⟨a1, a2, a3, a4⟩ := f3_subs h3
       cases h
       dleaf [hop, h3, a1, a2, a3, a4, word_ne hop, low15_ne hop])

theorem decode_store (w : BitVec 32) (σ : SState) (op : SWidth)
    (hop : Sail.BitVec.extractLsb w 6 0 = 0x23#7) (h : decodeStore (funct3 w) = some op) :
    seq (ext_decode w) σ = .ok (sailOf (.store op (rs1F w).toFin (rs2F w).toFin (immS w))) σ := by
  unfold decodeStore at h
  split at h
  all_goals first
    | (cases h; done)
    | (rename_i e3
       have h3 := f3_field e3 (by decide)
       obtain ⟨a1, a2, a3, a4⟩ := f3_subs h3
       cases h
       dleaf [hop, h3, a1, a2, a3, a4, word_ne hop, low15_ne hop])

/-- Sail's form for a FENCE word: our decoder reads every MISC-MEM word with funct3 = 0 as one. -/
def IsFence (c : instruction) : Prop :=
  c = .FENCE_TSO () ∨ ∃ fm pred succ rs rd, c = .FENCE (fm, pred, succ, rs, rd)

theorem decode_fence (w : BitVec 32) (σ : SState) (h : decode w = some .fence) :
    ∃ c, seq (ext_decode w) σ = .ok c σ ∧ IsFence c := by
  have hf : (opcode w).toNat = 0x0f ∧ funct3 w = 0 := by
    unfold decode at h
    split at h
    case h_12 e => split at h
                   · rename_i e2; exact ⟨e, e2⟩
                   · cases h
    all_goals (exfalso; revert h; simp only [decodeBranch, decodeLoad, decodeStore, decodeOpImm, decodeOpImm32, decodeOp, decodeOp32])
    all_goals ((repeat' split) <;> simp)
  have hop := op_field hf.1 (by decide)
  have h3 : Sail.BitVec.extractLsb w 14 12 = 0#3 := hf.2
  by_cases ht : w = 0x8330000F#32
  · subst ht
    refine ⟨.FENCE_TSO (), ?_, .inl rfl⟩
    dleaf [hop, h3, low15_ne hop]
  · refine ⟨.FENCE (Sail.BitVec.extractLsb w 31 28, Sail.BitVec.extractLsb w 27 24, Sail.BitVec.extractLsb w 23 20,
      .Regidx (Sail.BitVec.extractLsb w 19 15), .Regidx (Sail.BitVec.extractLsb w 11 7)), ?_, .inr ⟨_, _, _, _, _, rfl⟩⟩
    dleaf [hop, h3, ht, low15_ne hop]

/-- **The 32-bit decoder is Sail's**, for every word our decoder reads as an instruction. -/
theorem decode_sail (w : BitVec 32) (σ : SState) (hM : MEnabled σ) (i : Instr) (hi : i ≠ .fence)
    (h : decode w = some i) : seq (ext_decode w) σ = .ok (sailOf i) σ := by
  unfold decode at h
  split at h <;> rename_i e <;> try have hop := op_field e (by decide)
  · cases h; dleaf [hop, word_ne hop, low15_ne hop]
  · cases h; dleaf [hop, word_ne hop, low15_ne hop]
  · cases h; dleaf [hop, word_ne hop, low15_ne hop]
  · split at h
    · rename_i h3
      have h3 : Sail.BitVec.extractLsb w 14 12 = 0#3 := h3
      cases h; dleaf [hop, h3, word_ne hop, low15_ne hop]
    · cases h
  · obtain ⟨op, h1, h2⟩ := Option.map_eq_some_iff.1 h; subst h2; exact decode_branch w σ op hop h1
  · obtain ⟨op, h1, h2⟩ := Option.map_eq_some_iff.1 h; subst h2; exact decode_load w σ op hop h1
  · obtain ⟨op, h1, h2⟩ := Option.map_eq_some_iff.1 h; subst h2; exact decode_store w σ op hop h1
  · exact decode_opImm w σ i hop h
  · exact decode_opImm32 w σ i hop h
  · exact decode_op w σ hM i hop h
  · exact decode_op32 w σ hM i hop h
  · split at h
    · cases h; exact absurd rfl hi
    · cases h
  · split at h
    · rename_i hw; cases h; subst hw; dleaf [Nat.zero_add]
    · split at h
      · rename_i hw; cases h; subst hw; dleaf [Nat.zero_add]
      · cases h
  · cases h

end RvLift.SailBridge
