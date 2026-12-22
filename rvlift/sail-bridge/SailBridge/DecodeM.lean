import SailBridge.MachineTable
import SailBridge.DecodeSail

/-!
# The words of machine mode against Sail's decoder

`decode_mret`, `decode_csr`, `decode_illegal`: what `RvLift.Isa.decodeM` reads as `mret`, a CSR instruction or an illegal
word is decoded by `ext_decode` to the same form. An illegal word is one of a major opcode the hart has no
instruction for.
-/

open Sail LeanRV64D LeanRV64D.Functions RvLift.Isa
namespace RvLift.SailBridge
set_option linter.unusedSimpArgs false

theorem decode_mret (σ : SState) : seq (ext_decode 0x30200073#32) σ = .ok (.MRET ()) σ := by dleaf [Nat.zero_add]

theorem word_ne3 {w : BitVec 32} {o : BitVec 3} (h : Sail.BitVec.extractLsb w 14 12 = o)
    (c : BitVec 32) (hc : ¬ Sail.BitVec.extractLsb c 14 12 = o) : (w = c) = False :=
  eq_false fun e => hc (e ▸ h)

theorem low15_ne3 {w : BitVec 32} {o : BitVec 3} (h3 : Sail.BitVec.extractLsb w 14 12 = o)
    (c : BitVec 15) (hc : ¬ c.extractLsb' 12 3 = o) : (Sail.BitVec.extractLsb w 14 0 = c) = False := by
  refine eq_false fun h => hc ?_
  have := field_sub h 14 12 (by decide) (by decide) (by decide)
  rw [h3] at this; rw [this]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]; simp [hi]

def sailCsr : CsrOp → csrop | .rw => .CSRRW | .rs => .CSRRS | .rc => .CSRRC

/-- Sail's instruction for a CSR form. -/
def csrOf (op : CsrOp) (rd : Reg) (src : Reg ⊕ BitVec 5) (num : BitVec 12) : instruction :=
  match src with
  | .inl r => .CSRReg (num, rix r, rix rd, sailCsr op)
  | .inr i => .CSRImm (num, i, rix rd, sailCsr op)

theorem noOpcode_cases {w : BitVec 32} (h : noOpcode w = true) : Sail.BitVec.extractLsb w 6 0 ∈
    [0x0b#7, 0x2b#7, 0x5b#7, 0x7b#7, 0x57#7, 0x6b#7, 0x77#7, 0x1f#7, 0x3f#7, 0x5f#7, 0x7f#7] := by
  have key : ∀ o : BitVec 7, decide (o.toNat ∈ [0x0b, 0x2b, 0x5b, 0x7b, 0x57, 0x6b, 0x77, 0x1f, 0x3f, 0x5f, 0x7f]) = true → o ∈
      [0x0b#7, 0x2b#7, 0x5b#7, 0x7b#7, 0x57#7, 0x6b#7, 0x77#7, 0x1f#7, 0x3f#7, 0x5f#7, 0x7f#7] := by decide
  exact key _ h

theorem decode_illegal (w : BitVec 32) (σ : SState) (h : noOpcode w = true) : seq (ext_decode w) σ = .ok (.ILLEGAL w) σ := by
  have hm := noOpcode_cases h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hop | hop | hop | hop | hop | hop | hop | hop | hop | hop | hop
  all_goals
    unfold ext_decode encdec_backwards
    dskip [hop, word_ne hop, low15_ne hop]
    rfl

/-- **The CSR forms.** -/
theorem decode_csr {w : BitVec 32} (σ : SState) {op rd src num} (hd : decodeWord w = none) (h : decodeM w = some (.csr op rd src num)) :
    seq (ext_decode w) σ = .ok (csrOf op rd src num) σ := by
  unfold decodeM at h
  rw [hd] at h
  simp only at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · rename_i ho
    have hop := op_field ho (by decide)
    split at h
    all_goals first
      | (cases h; done)
      | (rename_i e3
         have h3 := f3_field e3 (by decide)
         obtain ⟨a1, a2, a3, a4⟩ := f3_subs h3
         cases h
         unfold ext_decode encdec_backwards
         dskip [hop, h3, a1, a2, a3, a4, word_ne hop, word_ne3 h3, low15_ne hop, low15_ne3 h3]
         refine stage_take ?_ ?_ rfl
         · dtest [hop, h3, a1, a2, a3, a4, encdec_csrop_backwards_matches]
         · have hz : seq (currentlyEnabled .Ext_Zicsr) σ = .ok true σ := on_zicsr
           have a3' : Sail.BitVec.extractLsb w 13 12 = 1#2 ∨ Sail.BitVec.extractLsb w 13 12 = 2#2 ∨ Sail.BitVec.extractLsb w 13 12 = 3#2 := by
             first | exact .inl a3 | exact .inr (.inl a3) | exact .inr (.inr a3)
           rcases a3' with a3' | a3' | a3' <;> first | (exfalso; rw [a3'] at a3; revert a3; decide) | skip
           simp [a3', reg_backwards, encdec_csrop_backwards, seq_freeBind, seq_pure, seq_ite, bind, EStateM.bind, pure,
             EStateM.pure, Sail.ArchSem.FreeM.bind, hz]
           rfl)
  · cases h

end RvLift.SailBridge
