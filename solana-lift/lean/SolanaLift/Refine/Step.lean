import SolanaLift.Refine.Ops
import SolanaLift.Refine.Mem

/-!
# One step of trjitt's machine is one step of the `Svm` interpreter

Proves `StepRefines` and `SyscallRefines` of `SolanaLift.Refine`, by cases on
the instruction at the pc, from the per-operation identities of
`SolanaLift.Refine.Ops` and the memory lemmas of `SolanaLift.Refine.Mem`.
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf Ops

set_option autoImplicit false

/-! ## ALU instructions -/

/-- trjitt's ALU evaluator at a width. -/
def evalW (v : Version) : Svm.Width → AluOp → Bool → UInt64 → UInt64 → Option UInt64
  | .w64 => evalAlu64 v
  | .w32 => evalAlu32 v

theorem aluEval_error {v : Svm.SbpfVersion} {w : Svm.Width} {op : Svm.AluOp} {i : Bool}
    {d s : UInt64} {f : Svm.Fault} (h : Svm.aluEval v w op i d s = .error f) :
    f = .divideByZero := by
  cases w <;> cases op <;> simp only [Svm.aluEval, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h <;> (try split at h) <;> simp_all <;> (try (cases h; rfl))

theorem pqrEval_error {w : Svm.Width} {op : Svm.PqrOp} {d ss sz : UInt64} {f : Svm.Fault}
    (hw : w = .w32 → op ≠ .uhmul ∧ op ≠ .shmul)
    (h : Svm.pqrEval w op d ss sz = .error f) :
    f = .divideByZero ∨ f = .divideOverflow := by
  cases w <;> cases op <;> simp_all [Svm.pqrEval, signedDiv64, signedDiv32, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, bind, Except.bind] <;>
    (repeat' split at h) <;> simp_all <;>
    (rename_i _ _ hh; (repeat' split at hh) <;> simp_all)

/-- What an ALU instruction does to the machine, in the shape `StepRefines` needs. -/
def AluAgrees (p : Svm.Program) (m : Svm.Machine) (x : Svm.Instr) (d : Svm.Reg) :
    Option UInt64 → Prop
  | none => ∃ f, Svm.exec p m x = .fault f ∧ (f = .divideByZero ∨ f = .divideOverflow)
  | some r => Svm.exec p m x = .next ((m.setReg d r).advance)

theorem aluAgrees_of {p : Svm.Program} {m : Svm.Machine} {x : Svm.Instr} {d : Svm.Reg}
    {e : Except Svm.Fault UInt64} {o : Option UInt64}
    (hx : Svm.exec p m x = match e with
      | .ok r => .next ((m.setReg d r).advance)
      | .error f => .fault f)
    (he : e.toOption = o) (herr : ∀ f, e = .error f → f = .divideByZero ∨ f = .divideOverflow) :
    AluAgrees p m x d o := by
  subst he
  cases e with
  | ok r => simp only [Except.toOption, AluAgrees]; rw [hx]
  | error f => exact ⟨f, by rw [hx], herr f rfl⟩

theorem toOption_some {e : Except Svm.Fault UInt64} {r : UInt64} :
    e.toOption = some r ↔ e = .ok r := by
  cases e <;> simp [Except.toOption]

section
variable {p : Svm.Program} {v : Version} (hv : p.version = version v) (m : Svm.Machine)
  (d : Svm.Reg) (src : Svm.Operand)
include hv

theorem legacy64 (o : Svm.AluOp) (hl : (o = .div ∨ o = .mod) → v.enablePqr = false) :
    AluAgrees p m (.alu .w64 o d src) d
      (evalAlu64 v (fromSvmAluOp o) src.isImm (m.getReg d) (src.sx m)) :=
  aluAgrees_of rfl (by rw [hv]; exact evalAlu64_eq_svm_aluEval v o _ _ _ hl)
    (fun _ h => Or.inl (aluEval_error h))

theorem legacy32 (o : Svm.AluOp) (hl : o = .mul → v.enablePqr = false) :
    AluAgrees p m (.alu .w32 o d src) d
      (evalAlu32 v (fromSvmAluOp o) src.isImm (m.getReg d) (src.sx m)) :=
  aluAgrees_of rfl (by rw [hv]; exact evalAlu32_eq_svm_aluEval v o _ _ _ hl)
    (fun _ h => Or.inl (aluEval_error h))

end

theorem pqr64 {p : Svm.Program} (m : Svm.Machine) (d : Svm.Reg) (src : Svm.Operand)
    (o : Svm.PqrOp) :
    AluAgrees p m (.pqr .w64 o d src) d
      (evalAlu64 .v2 (fromSvmPqrOp o) src.isImm (m.getReg d) (src.sx m)) := by
  refine aluAgrees_of rfl ?_ (fun _ h => pqrEval_error (by simp) h)
  cases src with
  | reg r => exact evalPqr64_reg_eq_svm_pqrEval o _ _
  | imm i =>
    have := evalPqr64_imm_eq_svm_pqrEval o (m.getReg d) i
    rw [sext32To64_eq_svm_sx32] at this
    exact this

theorem pqr32 {p : Svm.Program} (m : Svm.Machine) (d : Svm.Reg) (src : Svm.Operand)
    (o : Svm.PqrOp) (ho : o ≠ .uhmul ∧ o ≠ .shmul) :
    AluAgrees p m (.pqr .w32 o d src) d
      (evalAlu32 .v2 (fromSvmPqrOp o) src.isImm (m.getReg d) (src.sx m)) :=
  aluAgrees_of rfl (evalPqr32_eq_svm_pqrEval o _ _ _ _) (fun _ h => pqrEval_error (fun _ => ho) h)

theorem v2_of_enablePqr {v : Version} (h : v.enablePqr = true) : v = .v2 := by
  cases v <;> simp_all [Version.enablePqr]

/-- Every ALU instruction `alu` relates agrees with trjitt's evaluator on the
    same operands: a value is the `Svm` result, and `none` is a division fault. -/
theorem alu_agrees {p : Svm.Program} {v : Version} (hv : p.version = version v)
    {w : Svm.Width} {op : AluOp} {d : Svm.Reg} {src : Svm.Operand} {x : Svm.Instr}
    (hx : alu v w op d src = some x) (m : Svm.Machine) :
    AluAgrees p m x d (evalW v w op src.isImm (m.getReg d) (src.sx m)) := by
  have hor (i : UInt32) := evalHor64_eq_svm_hor64 v (m.getReg d) i
  simp only [sext32To64_eq_svm_sx32] at hor
  cases op <;> cases w <;> simp only [alu] at hx <;> (try split at hx) <;>
    (try (cases src <;> simp only [reduceCtorEq, Option.some.injEq] at hx)) <;>
    (try simp only [reduceCtorEq, Option.some.injEq] at hx) <;> subst hx
  all_goals first
    | exact legacy64 hv m d _ _ (by simp_all)
    | exact legacy32 hv m d _ _ (by simp_all)
    | (rename_i h _; cases v2_of_enablePqr h; exact pqr64 m d _ _)
    | (rename_i h _; cases v2_of_enablePqr h; exact pqr32 m d _ _ (by simp))
    | exact pqr64 m d _ _
    | exact pqr32 m d _ _ (by simp)
    | (simp only [evalW, ← evalNeg64_eq_svm_negEval, ← evalNeg32_eq_svm_negEval, AluAgrees, Svm.exec]; done)
    | (simp only [evalW, Svm.Operand.isImm, Svm.Operand.sx, ← hor, AluAgrees, Svm.exec]; done)

/-! ## The state relation under updates -/

/-- The conclusion of `StepRefines` for one pair of results. -/
def Agree (p : Svm.Program) (s : Svm.VmState) : Sbpf.StepOutcome → Svm.StepResult → Prop
  | .cont j', r => ∃ s', r = .next s' ∧ StateRel p j' s' ∧ s'.mem.resizeDelta = s.mem.resizeDelta
  | .halt .ok j', r => ∃ s', r = .exit s' ∧ StateRel p j' s' ∧ s'.mem.resizeDelta = s.mem.resizeDelta
  | .halt .outOfCompute _, r => r = .fault .exceededMaxInstructions s
  | .halt .executionOverrun j', r => ∃ s', r = .fault .executionOverrun s' ∧ StateRel p j' s'
  | .halt .divByZeroOrOverflow j', r => ∃ s' f, r = .fault f s' ∧
      (f = .divideByZero ∨ f = .divideOverflow) ∧ StateRel p j' s'
  | .halt .callDepthExceeded j', r => ∃ s', r = .fault .callDepthExceeded s' ∧ StateRel p j' s'
  | .halt _ _, _ => True

theorem reg_some {r : Sbpf.Reg} {r' : Svm.Reg} (h : reg r = some r') : r'.val = r.toNat ∧ r.toNat < 11 := by
  unfold reg at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

theorem getElem!_set! (a : Array UInt64) (i k : Nat) (v : UInt64) (hi : i < a.size) :
    (a.set! i v)[k]! = if i = k then v else a[k]! := by
  simp [Array.set!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  split <;> simp_all

namespace StateRel
variable {p : Svm.Program} {j : Sbpf.VmState} {m : Svm.Machine} {c : Nat}

theorem getReg (h : StateRel p j ⟨m, c⟩) {r : Sbpf.Reg} {r' : Svm.Reg}
    (hr : Refine.reg r = some r') : j.getReg r = m.getReg r' := by
  obtain ⟨hv, hlt⟩ := reg_some hr
  have := h.reg r' (by omega)
  simp only [Sbpf.VmState.getReg, ← hv]
  exact this

theorem setReg (h : StateRel p j ⟨m, c⟩) {r : Sbpf.Reg} {r' : Svm.Reg}
    (hr : Refine.reg r = some r') (v : UInt64) :
    StateRel p (j.setReg r v) ⟨m.setReg r' v, c⟩ := by
  obtain ⟨hv, hlt⟩ := reg_some hr
  refine { h with regs := ?_, reg := ?_ }
  · simp [Sbpf.VmState.setReg, h.regs]
  · intro q hq
    have hq' := h.reg q hq
    simp only [Sbpf.VmState.setReg, Svm.Machine.setReg, Svm.Machine.getReg] at hq' ⊢
    rw [getElem!_set! _ _ _ _ (by rw [h.regs]; omega)]
    by_cases e : q.val = r.toNat
    · have hqr : q = r' := Fin.ext (by omega)
      subst hqr
      simp [e]
    · rw [if_neg (by omega), Vector.getElem_set_ne _ _ (by omega)]
      exact hq'

theorem setPc (h : StateRel p j ⟨m, c⟩) (n : Nat) : StateRel p { j with pc := n } ⟨m.setPc n, c⟩ :=
  { h with pc := rfl }

theorem fault (h : StateRel p j ⟨m, c⟩) (k : UInt8) (a : UInt64) (l : UInt32) :
    StateRel p { j with faultKind := k, faultVaddr := a, faultLen := l } ⟨m, c⟩ := { h with }

theorem faultKind (h : StateRel p j ⟨m, c⟩) (k : UInt8) :
    StateRel p { j with faultKind := k } ⟨m, c⟩ := { h with }

theorem setMem (h : StateRel p j ⟨m, c⟩) {jm : Sbpf.GuestMem} {sm : Svm.Memory}
    (hm : MemRel p.memCfg jm sm) : StateRel p { j with mem := jm } ⟨m.setMem sm, c⟩ :=
  { h with mem := hm }

/-- Charging one compute unit keeps the states related. -/
theorem charge {s : Svm.VmState} (h : StateRel p j s) (hc : s.cu = c + 1) :
    StateRel p { j with cu := j.cu - 1 } ⟨s.toMachine, c⟩ := by
  have h1 := h.cuSmall
  refine { h with cuSmall := by simp; omega, cu := ?_ }
  show j.cu - 1 = Int64.ofInt c
  rw [h.cu, hc]
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_sub]
  simp [Int64.toInt_ofInt]

/-- No compute units left on the `Svm` side is none left on trjitt's. -/
theorem cu_le_zero {s : Svm.VmState} (h : StateRel p j s) : j.cu ≤ 0 ↔ s.cu = 0 := by
  have h1 := h.cuSmall
  rw [h.cu, Int64.le_iff_toInt_le]
  simp only [Int64.toInt_ofInt, Int64.toInt_zero]
  rw [Int.bmod_eq_of_le (by omega) (by simp [Int64.size]; omega)]
  omega

end StateRel

/-! ## Call frames -/

theorem rev_pop {α : Type} [Inhabited α] (a : Array α) (h : 0 < a.size) :
    a.toList.reverse = a.back! :: a.pop.toList.reverse := by
  rcases a with ⟨l⟩
  simp only [Array.size] at h
  have hne : l ≠ [] := by intro e; subst e; simp at h
  simp only [Array.toList_pop]
  conv => lhs; rw [← List.dropLast_concat_getLast hne]
  rw [List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  congr 1
  simp [Array.back!, List.getLast_eq_getElem]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

theorem FramesRel.length : ∀ {fs : List Sbpf.CallFrame} {gs : List Svm.Frame},
    FramesRel fs gs → fs.length = gs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [FramesRel.length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem StateRel.frames_size {p : Svm.Program} {j : Sbpf.VmState} {s : Svm.VmState}
    (h : StateRel p j s) : j.frames.size = s.frames.length := by
  have := FramesRel.length h.frames
  simpa using this

theorem StateRel.setFrames {p : Svm.Program} {j : Sbpf.VmState} {m : Svm.Machine} {c : Nat}
    (h : StateRel p j ⟨m, c⟩) {fs : Array Sbpf.CallFrame} {gs : List Svm.Frame}
    (hf : FramesRel fs.toList.reverse gs) :
    StateRel p { j with frames := fs } ⟨m.setFrames gs, c⟩ :=
  { h with frames := hf }

theorem reg6 : Refine.reg 6 = some 6 := rfl
theorem reg7 : Refine.reg 7 = some 7 := rfl
theorem reg8 : Refine.reg 8 = some 8 := rfl
theorem reg9 : Refine.reg 9 = some 9 := rfl
theorem reg10 : Refine.reg 10 = some 10 := rfl

/-- The frame both machines push on an internal call, and the states after it. -/
theorem push_rel {prog : Sbpf.VerifiedProgram} {p : Svm.Program} (hp : ProgRel prog p)
    {j : Sbpf.VmState} {m : Svm.Machine} {c : Nat} (h : StateRel p j ⟨m, c⟩)
    (hmpc : m.pc = j.pc) (tgt : Nat) :
    StateRel p
      { (j.setReg 10 (j.getReg 10 + callFrameBump prog.version prog.cfg)) with
        frames := j.frames.push
          { savedR6 := j.getReg 6, savedR7 := j.getReg 7, savedR8 := j.getReg 8,
            savedR9 := j.getReg 9, savedR10 := j.getReg 10, returnPc := j.pc + 1 },
        pc := tgt }
      ⟨(((m.setFrames (Svm.Frame.mk (m.getReg 6) (m.getReg 7) (m.getReg 8) (m.getReg 9) (m.getReg 10) m.pc :: m.frames)).setReg 10
          (m.getReg 10 + UInt64.ofNat p.stackBump)).setPc tgt), c⟩ := by
  have r6 := h.getReg reg6
  have r7 := h.getReg reg7
  have r8 := h.getReg reg8
  have r9 := h.getReg reg9
  have r10 := h.getReg reg10
  have h2 := h.setReg reg10 (j.getReg 10 + callFrameBump prog.version prog.cfg)
  have hf : FramesRel
      ((j.setReg 10 (j.getReg 10 + callFrameBump prog.version prog.cfg)).frames.push
          { savedR6 := j.getReg 6, savedR7 := j.getReg 7, savedR8 := j.getReg 8,
            savedR9 := j.getReg 9, savedR10 := j.getReg 10, returnPc := j.pc + 1 }).toList.reverse
        (Svm.Frame.mk (m.getReg 6) (m.getReg 7) (m.getReg 8) (m.getReg 9) (m.getReg 10) m.pc :: m.frames) := by
    simp only [Array.toList_push, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, FramesRel]
    exact ⟨⟨r6.symm, r7.symm, r8.symm, r9.symm, r10.symm, by rw [hmpc]⟩, h.frames⟩
  have h3 := (h2.setFrames hf).setPc tgt
  simp only [r10, hp.bump] at h3 ⊢
  refine ⟨h3.regs, h3.reg, h3.pc, h3.cuSmall, h3.cu, h3.frames, h3.mem⟩

theorem pushFrame_eq (p : Svm.Program) (m : Svm.Machine) :
    Svm.pushFrame p m = if m.frames.length + 1 ≥ Svm.maxCallDepth then .error .callDepthExceeded
      else .ok ((m.setFrames (Svm.Frame.mk (m.getReg 6) (m.getReg 7) (m.getReg 8) (m.getReg 9) (m.getReg 10) m.pc :: m.frames)).setReg 10
        (m.getReg 10 + UInt64.ofNat p.stackBump)) := by
  unfold Svm.pushFrame
  split <;> rfl

/-- An internal call `CallsTo` relates goes through `pushFrame` to its target. -/
theorem call_exec {p : Svm.Program} {m : Svm.Machine} {src : Svm.Reg} {imm : Svm.U32} {tgt : Nat}
    (hc : CallsTo p m.pc src imm tgt) :
    Svm.exec p m (.call src imm) = match Svm.pushFrame p m with
      | .ok m' => .next (m'.setPc tgt)
      | .error f => .fault f := by
  unfold CallsTo at hc
  simp only [Svm.exec]
  split at hc
  · rename_i hs
    obtain ⟨h1, h2, h3⟩ := hc
    have hne : ¬ src.val = 0 := by omega
    have : ((m.pc : Int) + imm.toInt32.toInt + 1).toNat = tgt := by omega
    rw [if_pos hs, if_neg hne, if_pos h1]
    split
    · exfalso; omega
    · cases Svm.pushFrame p m <;> simp [this]
  · rename_i hs
    obtain ⟨h1, h2⟩ := hc
    simp only [hs, h1]
    rcases h2 with ⟨he, ht⟩ | ⟨he, ht, hlt, hd⟩
    · simp only [he, ht, if_true]
      cases Svm.pushFrame p m <;> rfl
    · simp only [he, if_false, ht, hd]
      split
      · simp at *
      split
      · exfalso; simp at *; omega
      cases Svm.pushFrame p m <;> rfl

theorem reg_of_val {r : Sbpf.Reg} {q : Svm.Reg} (hv : q.val = r.toNat) (hlt : r.toNat < 11) :
    Refine.reg r = some q := by
  unfold Refine.reg
  rw [dif_pos hlt]
  congr 1
  exact Fin.ext hv.symm

theorem getReg_pushed (m : Svm.Machine) (G : List Svm.Frame) (w : UInt64) {q : Svm.Reg}
    (hq : q.val < 10) : ((m.setFrames G).setReg 10 w).getReg q = m.getReg q := by
  simp only [Svm.Machine.getReg, Svm.Machine.setReg, Svm.Machine.setFrames]
  rw [Vector.getElem_set_ne _ _ (by simp; omega)]

/-- A `callx` target trjitt accepts is in region 1 and inside `Svm`'s text, at the same slot. -/
theorem callx_target {prog : Sbpf.VerifiedProgram} {p : Svm.Program} (hp : ProgRel prog p)
    {v : UInt64} (hge : ¬ v < prog.cfg.textVaddr)
    (hlt : ¬ (v - prog.cfg.textVaddr).toNat / 8 ≥ prog.numSlots) :
    ¬ ((v >>> 32).toNat ≠ 1 ∨ ((v &&& 0xffffffff) - UInt64.ofNat p.textOff).toNat / 8 ≥ p.text.size) ∧
      ((v &&& 0xffffffff) - UInt64.ofNat p.textOff).toNat / 8 = (v - prog.cfg.textVaddr).toNat / 8 := by
  have hE := hp.textEnd
  have hS := hp.slots
  rw [hp.textVaddr] at hge hlt ⊢
  have hT : p.textOff < 2^32 := by omega
  have hTn : (UInt64.ofNat p.textOff).toNat = p.textOff := by
    simp; omega
  have hB : (0x100000000 + UInt64.ofNat p.textOff).toNat = 2^32 + p.textOff := by
    rw [UInt64.toNat_add, hTn]; simp; omega
  rw [UInt64.lt_iff_toNat_lt, hB] at hge
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hB]; omega), hB] at hlt
  have hV := v.toNat_lt
  have hand : (v &&& 0xffffffff).toNat = v.toNat % 2^32 := by
    rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2^32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hshr : (v >>> 32).toNat = v.toNat / 2^32 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hsub : ((v &&& 0xffffffff) - UInt64.ofNat p.textOff).toNat = v.toNat % 2^32 - p.textOff := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hand, hTn]; omega), hand, hTn]
  rw [hshr, hsub, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hB]; omega), hB]
  omega

/-! ## The step -/

theorem svm_step_instr {p : Svm.Program} {s : Svm.VmState} {c : Nat} {x : Svm.Instr}
    (hc : s.cu = c + 1) (hx : p.instrAt s.pc = some x) :
    Svm.step p s = (Svm.exec p s.toMachine x).withCu s.toMachine c := by
  unfold Svm.Program.instrAt at hx
  cases hw : p.text[s.pc]? with
  | none => rw [hw] at hx; cases hx
  | some w =>
    rw [hw] at hx
    simp only [Option.bind_some] at hx
    unfold Svm.step
    rw [hc]
    simp only [hw, hx]

theorem sext32To64_int (imm : Int32) : sext32To64 imm = Svm.sx32 imm.toUInt32 := by
  rw [← sext32To64_eq_svm_sx32]

theorem alu_none {p : Svm.Program} {s : Svm.VmState} {m : Svm.Machine} {x : Svm.Instr}
    {d : Svm.Reg} {c : Nat} {j' : Sbpf.VmState}
    (hag : AluAgrees p m x d none) (h : StateRel p j' ⟨m, c⟩) :
    Agree p s (.halt .divByZeroOrOverflow j') ((Svm.exec p m x).withCu m c) := by
  obtain ⟨f, he, hf⟩ := hag
  rw [he]
  exact ⟨⟨m, c⟩, f, rfl, hf, h⟩

theorem alu_some {p : Svm.Program} {s : Svm.VmState} {m : Svm.Machine} {x : Svm.Instr}
    {d : Svm.Reg} {c : Nat} {r : UInt64} {j : Sbpf.VmState}
    (hag : AluAgrees p m x d (some r)) (hpc : m.pc = j.pc)
    (h : StateRel p j ⟨m.setReg d r, c⟩) (hr : m.mem.resizeDelta = s.mem.resizeDelta) :
    Agree p s (.cont { j with pc := j.pc + 1 }) ((Svm.exec p m x).withCu m c) := by
  simp only [AluAgrees] at hag
  rw [hag]
  refine ⟨_, rfl, ?_, hr⟩
  have := h.setPc (j.pc + 1)
  rw [← hpc] at this ⊢
  exact this

theorem i64_toNat (y : Int64) : (y.toUInt64.toNat : Int) = y.toInt % 2^64 := by
  have hlt := y.toBitVec.isLt
  change (y.toBitVec.toNat : Int) = y.toBitVec.toInt % 2^64
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

theorem sx16_toNat (off : Int16) : ((Svm.sx16 off.toUInt16).toNat : Int) = off.toInt % 2^64 := by
  unfold Svm.sx16
  rw [Int16.toInt16_toUInt16, i64_toNat, Int16.toInt_toInt64]

/-- A relative jump lands on the same pc in both machines. -/
theorem jumpTarget_eq {pc : Nat} {off : Int16} (h0 : Lands pc off) (hpc : pc < 2^32) :
    jumpTargetPc pc off = Svm.jumpTarget pc off.toUInt16 := by
  unfold Lands at h0
  unfold jumpTargetPc Svm.jumpTarget
  have h1 := sx16_toNat off
  have hb1 := off.le_toInt
  have hb2 := off.toInt_lt
  rw [UInt64.toNat_add, UInt64.toNat_add]
  simp
  omega

theorem fromSvmCond_cond (c : JmpCond) : fromSvmCond (cond c) = c := by cases c <;> rfl

theorem jcc64_cond (c : JmpCond) (a b : UInt64) : evalJcc64 c a b = (cond c).eval a b := by
  rw [evalJcc64_eq_svm_cond_eval, fromSvmCond_cond]

theorem jcc32_cond (c : JmpCond) (a b : UInt64) :
    evalJcc32 c a b = (cond c).eval32 (Svm.lo32 a) (Svm.lo32 b) := by
  rw [evalJcc32_eq_svm_cond_eval32, fromSvmCond_cond]

theorem sx16_off (off : Int16) : Int64.toUInt64 (Int64.ofInt off.toInt) = Svm.sx16 off.toUInt16 := by
  apply UInt64.toNat_inj.mp
  apply Int.ofNat_inj.mp
  rw [sx16_toNat, i64_toNat, Int64.toInt_ofInt]
  have hb1 := off.le_toInt
  have hb2 := off.toInt_lt
  rw [Int.bmod_eq_of_le (by simp [Int64.size]; omega) (by simp [Int64.size]; omega)]

theorem next_some {p : Svm.Program} {s : Svm.VmState} {m : Svm.Machine} {x : Svm.Instr}
    {c n : Nat} {m' : Svm.Machine} {j : Sbpf.VmState}
    (he : Svm.exec p m x = .next (m'.setPc n)) (h : StateRel p j ⟨m', c⟩)
    (hr : m'.mem.resizeDelta = s.mem.resizeDelta) :
    Agree p s (.cont { j with pc := n }) ((Svm.exec p m x).withCu m c) := by
  rw [he]
  exact ⟨_, rfl, h.setPc n, hr⟩

theorem endian_exec (p : Svm.Program) (m : Svm.Machine) (d : Svm.Reg) (k : EndianKind) :
    Svm.exec p m (.endian (endian k).1 d (endian k).2) =
      .next ((m.setReg d (evalEndian k (m.getReg d))).advance) := by
  have := evalEndian_eq_svm_endianEval k (m.getReg d)
  cases k <;> simp only [Svm.exec, endian] at this ⊢ <;> rw [this]

theorem getElem!_of_getElem? {α : Type} [Inhabited α] {a : Array α} {k : Nat} {x : α}
    (h : a[k]? = some x) : a[k]! = x := by
  simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, h]

theorem step_agrees (prog : Sbpf.VerifiedProgram) (p : Svm.Program) (sys : Sbpf.SyscallHandler)
    (j : Sbpf.VmState) (s : Svm.VmState) (hp : ProgRel prog p) (hs : StateRel p j s)
    (hns : ∀ key, ¬ AtSyscall prog j key) :
    Agree p s (Sbpf.stepInsn prog sys j) (Svm.step p s) := by
  rcases hcu : s.cu with _ | c
  · have h0 : j.cu ≤ 0 := hs.cu_le_zero.mpr hcu
    simp only [Sbpf.stepInsn, h0, ite_true, Agree]
    unfold Svm.step; rw [hcu]
  have hpos : ¬ j.cu ≤ 0 := fun h => by rw [hs.cu_le_zero] at h; omega
  have h1 := hs.charge hcu
  by_cases hover : j.pc ≥ prog.numSlots
  · have hnone : p.text[s.pc]? = none := by
      rw [← hs.pc]; exact Array.getElem?_eq_none (by rw [hp.slots]; exact hover)
    simp only [Sbpf.stepInsn, hpos, hover, ite_true, ite_false, Agree]
    refine ⟨⟨s.toMachine, c⟩, ?_, h1⟩
    unfold Svm.step; rw [hcu]; simp only [hnone]
  have hlt : j.pc < prog.insns.size := by rw [hp.size]; omega
  cases ho : prog.insns[j.pc]? with
  | none => exact absurd ho (by simp [hlt])
  | some o =>
  cases o with
  | none =>
    simp only [Sbpf.stepInsn, hpos, hover, ite_false, getElem!_of_getElem? ho, Agree]
  | some i =>
  obtain ⟨x, hx, hl⟩ := hp.lifts j.pc i ho
  rw [hs.pc] at hx
  rw [svm_step_instr hcu hx]
  have hsys : ∀ key, i ≠ .callSyscall key := fun key e => hns key (by unfold AtSyscall; rw [← e]; exact ho)
  have hpc : j.pc = s.pc := hs.pc
  generalize hm0 : s.toMachine = m at h1 ⊢
  have hr0 : m.mem.resizeDelta = s.mem.resizeDelta := by rw [← hm0]
  have hmpc : m.pc = j.pc := h1.pc.symm
  have hpcb : j.pc < 2^32 := by have := hp.textEnd; omega
  cases i <;> simp only [Sbpf.stepInsn, hpos, hover, ite_false, getElem!_of_getElem? ho, Insn.slots]
  case alu64Imm op dst imm =>
    obtain ⟨d', hd, ha⟩ := hl
    have hag := alu_agrees hp.version ha m
    simp only [Svm.Operand.isImm, Svm.Operand.sx, evalW] at hag
    rw [h1.getReg hd, sext32To64_int]
    cases hev : evalAlu64 prog.version op true (m.getReg d') (Svm.sx32 imm.toUInt32) <;>
      rw [hev] at hag
    · exact alu_none hag (h1.faultKind _)
    · exact alu_some hag hmpc (h1.setReg hd _) hr0
  case alu64Reg op dst src =>
    obtain ⟨d', s', hd, hs', ha⟩ := hl
    have hag := alu_agrees hp.version ha m
    simp only [Svm.Operand.isImm, Svm.Operand.sx, evalW] at hag
    rw [h1.getReg hd, h1.getReg hs']
    cases hev : evalAlu64 prog.version op false (m.getReg d') (m.getReg s') <;>
      rw [hev] at hag
    · exact alu_none hag (h1.faultKind _)
    · exact alu_some hag hmpc (h1.setReg hd _) hr0
  case alu32Imm op dst imm =>
    obtain ⟨d', hd, ha⟩ := hl
    have hag := alu_agrees hp.version ha m
    simp only [Svm.Operand.isImm, Svm.Operand.sx, evalW] at hag
    rw [h1.getReg hd, sext32To64_int]
    cases hev : evalAlu32 prog.version op true (m.getReg d') (Svm.sx32 imm.toUInt32) <;>
      rw [hev] at hag
    · exact alu_none hag (h1.faultKind _)
    · exact alu_some hag hmpc (h1.setReg hd _) hr0
  case alu32Reg op dst src =>
    obtain ⟨d', s', hd, hs', ha⟩ := hl
    have hag := alu_agrees hp.version ha m
    simp only [Svm.Operand.isImm, Svm.Operand.sx, evalW] at hag
    rw [h1.getReg hd, h1.getReg hs']
    cases hev : evalAlu32 prog.version op false (m.getReg d') (m.getReg s') <;>
      rw [hev] at hag
    · exact alu_none hag (h1.faultKind _)
    · exact alu_some hag hmpc (h1.setReg hd _) hr0
  case endian k dst =>
    obtain ⟨d', hd, rfl⟩ := hl
    rw [h1.getReg hd]
    exact alu_some (endian_exec p m d' k) hmpc (h1.setReg hd _) hr0
  case lddw dst imm =>
    obtain ⟨d', lo, w2, hd, rfl, hw2, himm⟩ := hl
    refine next_some (m' := m.setReg d' imm) ?_ (h1.setReg hd _) hr0
    simp only [Svm.exec, hmpc, hw2, ← himm]
    simp [Svm.Machine.advance, Svm.Machine.setReg, Svm.Machine.setPc, hmpc]
  case ja off =>
    obtain ⟨rfl, hland⟩ := hl
    refine next_some (m' := m) ?_ h1 hr0
    simp only [Svm.exec, hmpc, jumpTarget_eq hland hpcb]
  case jcc64Imm cnd dst off imm =>
    obtain ⟨d', hd, hland, rfl⟩ := hl
    rw [h1.getReg hd, sext32To64_int, jcc64_cond]
    refine next_some (m' := m) ?_ h1 hr0
    simp only [Svm.exec, Svm.Operand.sx, hmpc, jumpTarget_eq hland hpcb]
    split <;> simp [Svm.Machine.advance, Svm.Machine.setPc, hmpc]
  case jcc64Reg cnd dst src off =>
    obtain ⟨d', s', hd, hs', hland, rfl⟩ := hl
    rw [h1.getReg hd, h1.getReg hs', jcc64_cond]
    refine next_some (m' := m) ?_ h1 hr0
    simp only [Svm.exec, Svm.Operand.sx, hmpc, jumpTarget_eq hland hpcb]
    split <;> simp [Svm.Machine.advance, Svm.Machine.setPc, hmpc]
  case jcc32Imm cnd dst off imm =>
    obtain ⟨d', hd, hland, rfl⟩ := hl
    rw [h1.getReg hd, sext32To64_int, jcc32_cond]
    refine next_some (m' := m) ?_ h1 hr0
    simp only [Svm.exec, Svm.Operand.sx, hmpc, jumpTarget_eq hland hpcb]
    split <;> simp [Svm.Machine.advance, Svm.Machine.setPc, hmpc]
  case jcc32Reg cnd dst src off =>
    obtain ⟨d', s', hd, hs', hland, rfl⟩ := hl
    rw [h1.getReg hd, h1.getReg hs', jcc32_cond]
    refine next_some (m' := m) ?_ h1 hr0
    simp only [Svm.exec, Svm.Operand.sx, hmpc, jumpTarget_eq hland hpcb]
    split <;> simp [Svm.Machine.advance, Svm.Machine.setPc, hmpc]
  case callImm tgt =>
    have hlen := h1.frames_size
    split
    · simp only [Agree]
    · rename_i hok
      have htgt : tgt < prog.numSlots := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok; omega
      obtain hbad | ⟨src, imm, rfl, hc⟩ := hl
      · omega
      rw [← hmpc] at hc
      rw [call_exec hc, pushFrame_eq]
      split
      · rename_i hd
        rw [if_pos (by rw [← hp.depth]; simp only at hlen; omega)]
        exact ⟨⟨m, c⟩, rfl, h1⟩
      · rename_i hd
        rw [if_neg (by rw [← hp.depth]; simp only at hlen; omega)]
        exact ⟨_, rfl, push_rel hp h1 hmpc tgt, hr0⟩
  case callReg r =>
    obtain ⟨d, sr, imm, rfl, hr10, hrv⟩ := hl
    have hlen := h1.frames_size
    simp only at hlen
    split
    · rename_i hd
      simp only [Svm.exec, pushFrame_eq]
      rw [if_pos (by rw [← hp.depth]; omega)]
      exact ⟨⟨m, c⟩, rfl, h1⟩
    · rename_i hd
      split
      · simp only [Agree]
      · rename_i hge
        split
        · simp only [Agree]
        · rename_i hlt
          obtain ⟨hcond, htg⟩ := callx_target hp hge hlt
          simp only [Svm.exec, pushFrame_eq]
          rw [if_neg (by rw [← hp.depth]; omega)]
          have hv := fun (q : Svm.Reg) (hq : q.val = r.toNat) =>
            (h1.getReg (reg_of_val (q := q) hq (by omega))).symm
          by_cases f1 : p.version.callxUsesSrcReg = true
          · simp only [f1, if_true] at hrv ⊢
            rw [hv sr hrv.symm, if_neg hcond, htg]
            exact ⟨_, rfl, push_rel hp h1 hmpc _, hr0⟩
          · by_cases f2 : p.version.callxUsesDstReg = true
            · simp only [f1, f2, if_true, if_false, Bool.false_eq_true] at hrv ⊢
              rw [getReg_pushed _ _ _ (by omega), hv d hrv.symm, if_neg hcond, htg]
              exact ⟨_, rfl, push_rel hp h1 hmpc _, hr0⟩
            · simp only [f1, f2, if_false, Bool.false_eq_true] at hrv ⊢
              rw [getReg_pushed _ _ _ (by simp; omega),
                hv ⟨imm.toNat % 16, Nat.mod_lt _ (by decide)⟩ hrv.symm, if_neg hcond, htg]
              exact ⟨_, rfl, push_rel hp h1 hmpc _, hr0⟩
  case exit =>
    have hx' : x = .exit := hl
    subst hx'
    have hfr := h1.frames
    have hlen := h1.frames_size
    dsimp only at hfr hlen
    by_cases hne : 0 < j.frames.size
    · rw [if_pos hne]
      rw [rev_pop _ hne] at hfr
      cases hm : m.frames with
      | nil => rw [hm] at hfr; exact hfr.elim
      | cons g gs =>
        rw [hm] at hfr
        obtain ⟨⟨e6, e7, e8, e9, e10, epc⟩, hrest⟩ := hfr
        simp only [Svm.exec, hm]
        refine ⟨_, rfl, ?_, hr0⟩
        cases g with
        | mk r6 r7 r8 r9 r10 gpc =>
        simp only at e6 e7 e8 e9 e10 epc
        subst e6 e7 e8 e9 e10
        rw [← epc]
        have h2 := ((((h1.setReg reg6 j.frames.back!.savedR6).setReg reg7 j.frames.back!.savedR7).setReg
          reg8 j.frames.back!.savedR8).setReg reg9 j.frames.back!.savedR9).setReg reg10
          j.frames.back!.savedR10
        have h3 := (h2.setFrames (fs := j.frames.pop) hrest).setPc (gpc + 1)
        exact ⟨h3.regs, h3.reg, h3.pc, h3.cuSmall, h3.cu, h3.frames, h3.mem⟩
    · rw [if_neg hne]
      have hm : m.frames = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp only [Svm.exec, hm]
      exact ⟨⟨m, c⟩, rfl, h1, hr0⟩
  case ldx w dst src off =>
    obtain ⟨d', s', hd, hs', rfl⟩ := hl
    rw [h1.getReg hs', sx16_off]
    split
    · simp only [Agree]
    · rename_i v hld
      obtain ⟨l, ht, hv⟩ := load_refines hp h1.mem hld
      refine next_some (m' := m.setReg d' v) ?_ (h1.setReg hd v) hr0
      simp only [Svm.exec, ht, hv]
      simp [Svm.Machine.advance, Svm.Machine.setReg, Svm.Machine.setPc, hmpc]
  case stx w dst src off =>
    obtain ⟨d', s', hd, hs', rfl⟩ := hl
    rw [h1.getReg hd, h1.getReg hs', sx16_off]
    split
    · simp only [Agree]
    · rename_i mem' hst
      obtain ⟨l, ht, hrel⟩ := store_refines hp h1.mem hst
      refine next_some (m' := m.setMem _) ?_ (h1.setMem hrel) ((store_resize _ _ _ _).trans hr0)
      simp only [Svm.exec, growForWrite_of_translate ht, ht, Svm.Operand.sx]
      simp [Svm.Machine.advance, Svm.Machine.setMem, Svm.Machine.setPc, hmpc]
  case stImm w dst off imm =>
    obtain ⟨d', hd, rfl⟩ := hl
    rw [h1.getReg hd, sx16_off, sext32To64_int]
    split
    · simp only [Agree]
    · rename_i mem' hst
      obtain ⟨l, ht, hrel⟩ := store_refines hp h1.mem hst
      refine next_some (m' := m.setMem _) ?_ (h1.setMem hrel) ((store_resize _ _ _ _).trans hr0)
      simp only [Svm.exec, growForWrite_of_translate ht, ht, Svm.Operand.sx]
      simp [Svm.Machine.advance, Svm.Machine.setMem, Svm.Machine.setPc, hmpc]
  case callSyscall key => exact absurd rfl (hsys key)

/-- **`StepRefines` holds.** -/
theorem stepRefines : StepRefines := by
  intro prog p sys j s hp hs hns
  have h := step_agrees prog p sys j s hp hs hns
  revert h
  cases Sbpf.stepInsn prog sys j with
  | cont j' => exact id
  | halt code j' => cases code <;> exact id

/-- **`SyscallRefines` holds.** At a syscall instruction with units left, `Svm.step`
    reports the same syscall, on the state trjitt hands its handler. -/
theorem syscallRefines : SyscallRefines := by
  intro prog p j s key hp hs hat hcu
  obtain ⟨c, hc⟩ : ∃ c, s.cu = c + 1 := ⟨s.cu - 1, by omega⟩
  obtain ⟨x, hx, hl⟩ := hp.lifts j.pc _ hat
  obtain ⟨src, rfl, hsys, hstatic⟩ := hl
  rw [hs.pc] at hx
  rw [svm_step_instr hc hx]
  have h1 := hs.charge hc
  have hex : Svm.exec p s.toMachine (.call src key) = .syscall key s.toMachine.advance := by
    simp only [Svm.exec]
    by_cases hst : p.version.staticSyscalls = true
    · rw [if_pos hst, if_pos (hstatic hst), if_pos hsys]
    · rw [if_neg hst, if_pos hsys]
  rw [hex]
  refine ⟨_, rfl, ?_, rfl⟩
  have := h1.setPc (j.pc + 1)
  rw [hs.pc] at this ⊢
  exact this

end SolanaLift.Refine
