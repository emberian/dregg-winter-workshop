import SolanaLift.Refine

/-!
# A decision procedure for `ProgRel`

`progRelB prog p` checks the configuration fields of `ProgRel` and `Lifts`
slot by slot; `progRelB_sound` proves that `true` means `ProgRel prog p`. Run
on a pair of loaded programs, it discharges `ProgRel` for that pair, and a
`false` names the field or slot where the two loaders disagree.
-/

namespace SolanaLift.Refine
open Trjitt

set_option autoImplicit false

instance (pc : Nat) (off : Int16) : Decidable (Lands pc off) := by unfold Lands; infer_instance

instance (p : Svm.Program) (pc : Nat) (src : Svm.Reg) (imm : Svm.U32) (tgt : Nat) :
    Decidable (CallsTo p pc src imm tgt) := by
  unfold CallsTo; split <;> infer_instance

/-- `Lifts` as a function to `Bool`. -/
def liftsB (prog : Sbpf.VerifiedProgram) (p : Svm.Program) (pc : Nat) (i : Sbpf.Insn)
    (x : Svm.Instr) : Bool :=
  match i with
  | .alu64Imm op d imm => match reg d with
    | some d' => alu prog.version .w64 op d' (.imm imm.toUInt32) == some x
    | none => false
  | .alu64Reg op d s => match reg d, reg s with
    | some d', some s' => alu prog.version .w64 op d' (.reg s') == some x
    | _, _ => false
  | .alu32Imm op d imm => match reg d with
    | some d' => alu prog.version .w32 op d' (.imm imm.toUInt32) == some x
    | none => false
  | .alu32Reg op d s => match reg d, reg s with
    | some d', some s' => alu prog.version .w32 op d' (.reg s') == some x
    | _, _ => false
  | .endian k d => match reg d with
    | some d' => x == .endian (endian k).1 d' (endian k).2
    | none => false
  | .lddw d imm => match reg d, x, p.text[pc + 1]? with
    | some d', .lddw d'' lo, some w2 =>
      d'' == d' && imm == (Svm.zx32 lo ||| (Svm.zx32 (Svm.RawInstr.ofWord w2).imm <<< 32))
    | _, _, _ => false
  | .ldx w d s off => match reg d, reg s with
    | some d', some s' => x == .load (memSz w) d' s' off.toUInt16
    | _, _ => false
  | .stx w d s off => match reg d, reg s with
    | some d', some s' => x == .store (memSz w) d' off.toUInt16 (.reg s')
    | _, _ => false
  | .stImm w d off imm => match reg d with
    | some d' => x == .store (memSz w) d' off.toUInt16 (.imm imm.toUInt32)
    | none => false
  | .ja off => x == .ja off.toUInt16 && decide (Lands pc off)
  | .jcc64Imm c d off imm => match reg d with
    | some d' => decide (Lands pc off) && x == .jmp .w64 (cond c) d' (.imm imm.toUInt32) off.toUInt16
    | none => false
  | .jcc64Reg c d s off => match reg d, reg s with
    | some d', some s' => decide (Lands pc off) && x == .jmp .w64 (cond c) d' (.reg s') off.toUInt16
    | _, _ => false
  | .jcc32Imm c d off imm => match reg d with
    | some d' => decide (Lands pc off) && x == .jmp .w32 (cond c) d' (.imm imm.toUInt32) off.toUInt16
    | none => false
  | .jcc32Reg c d s off => match reg d, reg s with
    | some d', some s' => decide (Lands pc off) && x == .jmp .w32 (cond c) d' (.reg s') off.toUInt16
    | _, _ => false
  | .callImm tgt => decide (prog.numSlots ≤ tgt) || match x with
    | .call src imm => decide (CallsTo p pc src imm tgt)
    | _ => false
  | .callSyscall key => match x with
    | .call src k => k == key && p.isSyscall key && (!p.version.staticSyscalls || src.val == 0)
    | _ => false
  | .callReg r => match x with
    | .callx d s imm => decide (r.toNat < 10) && r.toNat ==
        (if p.version.callxUsesSrcReg then s.val
         else if p.version.callxUsesDstReg then d.val else imm.toNat % 16)
    | _ => false
  | .exit => x == .exit

theorem liftsB_sound {prog : Sbpf.VerifiedProgram} {p : Svm.Program} {pc : Nat} {i : Sbpf.Insn}
    {x : Svm.Instr} (h : liftsB prog p pc i x = true) : Lifts prog p pc i x := by
  cases i <;> simp only [liftsB, Lifts] at h ⊢ <;> (repeat' split at h) <;>
    simp_all [beq_iff_eq]
  all_goals first
    | (rcases h with h | h
       · exact Or.inl h
       · exact Or.inr ⟨_, _, ⟨rfl, rfl⟩, h⟩)
    | (intro hs; rcases h with ⟨-, h | h⟩ <;> simp_all)
    | (exact ⟨_, _, ⟨rfl, rfl⟩, by omega, by omega⟩)
    | omega
    | (refine ⟨_, _, _, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩ <;> omega)

/-- `Lifts` at every slot trjitt decoded. -/
def slotsB (prog : Sbpf.VerifiedProgram) (p : Svm.Program) : Bool :=
  (List.range prog.numSlots).all fun pc => match prog.insns[pc]? with
    | some (some i) => match p.instrAt pc with
      | some x => liftsB prog p pc i x
      | none => false
    | _ => true

/-- `ProgRel` as a function to `Bool`. -/
def progRelB (prog : Sbpf.VerifiedProgram) (p : Svm.Program) : Bool :=
  p.version == version prog.version && prog.insns.size == prog.numSlots &&
  p.text.size == prog.numSlots && p.entryPc == prog.entryPc &&
  prog.cfg.maxCallDepth == Svm.maxCallDepth &&
  Sbpf.callFrameBump prog.version prog.cfg == UInt64.ofNat p.stackBump &&
  prog.cfg.enableStackFrameGaps == p.stackGaps && prog.cfg.stackFrameSize == Svm.stackFrameSize &&
  prog.cfg.textVaddr == 0x100000000 + UInt64.ofNat p.textOff &&
  decide (p.textOff + 8 * prog.numSlots ≤ 2 ^ 32) && !p.vasAdjust && slotsB prog p

/-- **The check decides `ProgRel`** (in the direction that discharges it). -/
theorem progRelB_sound {prog : Sbpf.VerifiedProgram} {p : Svm.Program}
    (h : progRelB prog p = true) : ProgRel prog p := by
  simp only [progRelB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hsz⟩, hsl⟩, he⟩, hd⟩, hb⟩, hg⟩, hf⟩, ht⟩, hte⟩, hvas⟩, hs⟩ := h
  refine ⟨hv, hsz, hsl, he, hd, hb, hg, hf, ht, hte, hvas, ?_⟩
  intro pc i hi
  have hpc : pc < prog.numSlots := by
    rw [← hsz]; exact (Array.getElem?_eq_some_iff.mp hi).1
  have := List.all_eq_true.mp hs pc (List.mem_range.mpr hpc)
  simp only [hi] at this
  split at this
  · exact ⟨_, by assumption, liftsB_sound this⟩
  · cases this

end SolanaLift.Refine
