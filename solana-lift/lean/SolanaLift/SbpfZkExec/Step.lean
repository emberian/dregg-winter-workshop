-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SbpfZkExec.Alu
import SolanaLift.SbpfZkExec.Mem

/-!
# A step and a run of the word machine are trjitt's

`step_refines` takes related states to related states, `run_refines` iterates it to the top-level
`exit`.
-/

namespace SolanaLift.SbpfZkExec

open PanZk.Zkvm
open Trjitt

set_option autoImplicit false

/-! ## State updates -/

section States

variable {cfg : SbpfWordSem.Cfg} {ro : SbpfWordSem.Bytes} {s : SbpfWordSem.St} {st : Sbpf.VmState}

theorem reg_toNat_of_le {r : Nat} (hr : r ≤ 10) : (reg r).toNat = r := by
  simp only [reg, UInt8.toNat_ofNat']
  omega

theorem StRel.getReg (h : StRel cfg ro s st) {r : Nat} (hr : r ≤ 10) :
    st.getReg (reg r) = UInt64.ofBitVec (s.regs r) := by
  apply u64_ext
  rw [Sbpf.VmState.getReg, reg_toNat_of_le hr]
  exact h.regs r (by omega)

theorem StRel.setReg (h : StRel cfg ro s st) {r : Nat} (hr : r ≤ 10) (v : Word) :
    StRel cfg ro (s.setReg r v) (st.setReg (reg r) (UInt64.ofBitVec v)) := by
  refine { h with regs_size := ?_, regs := ?_ }
  · simp [Sbpf.VmState.setReg, h.regs_size]
  · intro i hi
    have := h.regs i hi
    have hsz := h.regs_size
    simp only [Sbpf.VmState.setReg, SbpfWordSem.St.setReg, reg_toNat_of_le hr]
    by_cases e : i = r
    · subst e
      simp [hsz, hi]
    · have e' : ¬ r = i := fun x => e x.symm
      simp only [e, ↓reduceIte, ← this]
      simp [getElem!_def, e']

theorem StRel.setPc (h : StRel cfg ro s st) {p : Word} {n : Nat} (hp : n = p.toNat) :
    StRel cfg ro { s with pc := p } { st with pc := n } :=
  { h with pc := hp }

theorem StRel.tick (hok : CfgOk cfg) (h : StRel cfg ro s st) (hcu : s.cu < cfg.budget) :
    StRel cfg ro { s with cu := s.cu + 1#64 } { st with cu := st.cu - 1 } := by
  have hb := hok.budget
  have hlt : s.cu.toNat < cfg.budget.toNat := hcu
  have hs : (s.cu + 1#64).toNat = s.cu.toNat + 1 := by
    rw [BitVec.toNat_add]; simp; omega
  refine { h with cu_le := ?_, cu := ?_ }
  · show (s.cu + 1#64).toNat ≤ _
    omega
  · show (st.cu - 1).toInt = _ - ((s.cu + 1#64).toNat : Int)
    have := h.cu
    rw [Int64.toInt_sub, hs, this]
    have h1 : (1 : Int64).toInt = 1 := by decide
    rw [h1, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
    omega

theorem FramesRel.length : ∀ {a : List SbpfWordSem.Frame} {b : List Sbpf.CallFrame},
    FramesRel a b → a.length = b.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [FramesRel.length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem StRel.frames_size (h : StRel cfg ro s st) : st.frames.size = s.frames.length := by
  have := FramesRel.length h.frames
  simpa using this.symm

theorem StRel.pushFrame {prog : Sbpf.VerifiedProgram} (hcfg : CfgRel cfg prog)
    (h : StRel cfg ro s st) {ret target : Word} {nret ntarget : Nat}
    (hr : nret = ret.toNat) (ht : ntarget = target.toNat) :
    StRel cfg ro (SbpfWordSem.pushFrame cfg s ret target)
      { st.setReg 10 (st.getReg 10 + Sbpf.callFrameBump prog.version prog.cfg) with
        frames := st.frames.push
          { savedR6 := st.getReg 6, savedR7 := st.getReg 7, savedR8 := st.getReg 8,
            savedR9 := st.getReg 9, savedR10 := st.getReg 10, returnPc := nret }
        pc := ntarget } := by
  have hbump : Sbpf.callFrameBump prog.version prog.cfg =
      UInt64.ofBitVec (SbpfWordSem.callBump cfg) := by
    have hm : (ver cfg.ver).manualStackFrameBump = cfg.ver.manualStackFrameBump := by
      cases cfg.ver <;> rfl
    simp only [Sbpf.callFrameBump, SbpfWordSem.callBump, hcfg.version, hcfg.gaps,
      hcfg.stackFrameSize, hm]
    split
    · rfl
    · split <;> rfl
  have g (r : Nat) (hr : r ≤ 10) : (st.getReg (reg r)).toBitVec = s.regs r := by
    rw [h.getReg hr]
  have h10 := h.setReg (r := 10) (by decide) (s.regs 10 + SbpfWordSem.callBump cfg)
  have e : st.getReg 10 + Sbpf.callFrameBump prog.version prog.cfg =
      UInt64.ofBitVec (s.regs 10 + SbpfWordSem.callBump cfg) := by
    rw [hbump]
    exact congrArg (· + _) (h.getReg (r := 10) (by decide))
  rw [e]
  refine { h10 with pc := ht, frames := ?_ }
  simp only [Array.toList_push, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append]
  exact ⟨⟨g 6 (by decide), g 7 (by decide), g 8 (by decide), g 9 (by decide), g 10 (by decide), hr⟩,
    h.frames⟩

theorem StRel.popFrame (h : StRel cfg ro s st) {f : SbpfWordSem.Frame}
    {rest : List SbpfWordSem.Frame} (hf : s.frames = f :: rest) :
    0 < st.frames.size ∧
    StRel cfg ro (SbpfWordSem.popFrame s f rest)
      { ((((st.setReg 6 st.frames.back!.savedR6).setReg 7 st.frames.back!.savedR7).setReg 8
          st.frames.back!.savedR8).setReg 9 st.frames.back!.savedR9).setReg 10
          st.frames.back!.savedR10 with
        frames := st.frames.pop, pc := st.frames.back!.returnPc } := by
  have hfr := h.frames
  rw [hf] at hfr
  cases hl : st.frames.toList.reverse with
  | nil => rw [hl] at hfr; exact hfr.elim
  | cons tf trest =>
    rw [hl] at hfr
    have hlist : st.frames.toList = trest.reverse ++ [tf] := by
      rw [← List.reverse_reverse st.frames.toList, hl, List.reverse_cons]
    have hback : st.frames.back! = tf := by
      rw [Array.back!_eq_back?, Array.back?_eq_getElem?, ← Array.getElem?_toList,
        ← Array.length_toList, hlist]
      simp
    have hpop : st.frames.pop.toList.reverse = trest := by
      rw [Array.toList_pop, hlist]; simp
    refine ⟨by rw [← Array.length_toList, hlist]; simp, ?_⟩
    rw [hback]
    obtain ⟨hr, hrest⟩ := hfr
    have u {x : UInt64} {y : Word} (e : x.toBitVec = y) : x = UInt64.ofBitVec y := u64_ext e
    rw [u hr.r6, u hr.r7, u hr.r8, u hr.r9, u hr.r10]
    have h' := ((((h.setReg (r := 6) (by decide) f.r6).setReg (r := 7) (by decide) f.r7).setReg
      (r := 8) (by decide) f.r8).setReg (r := 9) (by decide) f.r9).setReg (r := 10) (by decide) f.r10
    exact { h' with pc := hr.retPc, frames := by rw [hpop]; exact hrest }

end States

/-! ## One instruction -/

/-- The outcomes of a step correspond: both continue, or both reach the top-level `exit`, in
related states. -/
def OutRel (cfg : SbpfWordSem.Cfg) (ro : SbpfWordSem.Bytes) :
    SbpfWordSem.Out → Sbpf.StepOutcome → Prop
  | .cont s, .cont st => StRel cfg ro s st
  | .exit s, .halt .ok st => StRel cfg ro s st
  | _, _ => False

theorem jump_toNat {n : Nat} {pc : Word} {o : BitVec 16} (hn : n < 2 ^ 32)
    (h0 : 0 ≤ (pc.toNat : Int) + 1 + o.toInt) (h1 : (pc.toNat : Int) + 1 + o.toInt < n) :
    Sbpf.jumpTargetPc pc.toNat (Int16.ofBitVec o) =
      (pc + 1#64 + SbpfWordSem.sext16 o).toNat := by
  have e : pc + 1#64 + SbpfWordSem.sext16 o = BitVec.ofInt 64 ((pc.toNat : Int) + 1 + o.toInt) := by
    rw [BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rfl
  rw [e, BitVec.toNat_ofInt]
  show ((pc.toNat : Int) + 1 + o.toInt).toNat = _
  rw [Int.emod_eq_of_lt h0 (by omega)]

section Step

variable {cfg : SbpfWordSem.Cfg} {code : Word → Word} {ro : SbpfWordSem.Bytes}
  {sys : SbpfWordSem.Sys} {prog : Sbpf.VerifiedProgram} {tsys : Sbpf.SyscallHandler}
  {s : SbpfWordSem.St} {st : Sbpf.VmState}

/-- `stepInsn` past its guards, at a slot holding `i`. -/
theorem exec_refines (hok : CfgOk cfg) (hcfg : CfgRel cfg prog) (hprog : ProgOk cfg code prog)
    (hsys : SysRel cfg ro sys tsys) (hrel : StRel cfg ro s st)
    (hcu : s.cu < cfg.budget) (hpc : s.pc < cfg.numSlots) {i : SbpfWordSem.Insn}
    (hdec : SbpfWordSem.decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) = some i)
    (hcall : ∀ t, i = .callImm t → (prog.insns[t.toNat]!).isSome)
    {out : SbpfWordSem.Out} (hex : SbpfWordSem.exec cfg ro sys i s = some out) :
    OutRel cfg ro out (Sbpf.stepInsn prog tsys st) := by
  have hpcN : s.pc.toNat < cfg.numSlots.toNat := hpc
  have hns := hok.numSlots
  have hlt : s.pc.toNat < prog.numSlots := by rw [hcfg.numSlots]; exact hpcN
  have hins := hprog.decode s.pc i hlt hdec
  have hregs := hprog.regs s.pc i hlt hdec
  have hjump := fun o => hprog.jump s.pc i o hlt hdec
  have g1 : ¬ st.cu ≤ 0 := by
    rw [Int64.le_iff_toInt_le, hrel.cu]
    have : s.cu.toNat < cfg.budget.toNat := hcu
    have h0 : (0 : Int64).toInt = 0 := by decide
    omega
  have g2 : ¬ st.pc ≥ prog.numSlots := by rw [hrel.pc]; omega
  have g3 : prog.insns[st.pc]! = some (insn i) := by rw [hrel.pc]; exact hins
  have h0 := hrel.tick hok hcu
  have n1 : st.pc + 1 = (s.pc + 1#64).toNat := by
    rw [hrel.pc, BitVec.toNat_add]; simp; omega
  have n2 : st.pc + 2 = (s.pc + 2#64).toNat := by
    rw [hrel.pc, BitVec.toNat_add]; simp; omega
  have hj (o : BitVec 16) (ho : jumpOff i = some o) :
      Sbpf.jumpTargetPc st.pc (Int16.ofBitVec o) = (s.pc + 1#64 + SbpfWordSem.sext16 o).toNat := by
    have := hjump o ho
    rw [hrel.pc]
    exact jump_toNat (n := prog.numSlots) (by rw [hcfg.numSlots]; exact hns) this.1 this.2
  have hbr (o : BitVec 16) (ho : jumpOff i = some o) (c : Bool) :
      StRel cfg ro { s with cu := s.cu + 1#64, pc := if c then s.pc + 1#64 + SbpfWordSem.sext16 o
          else s.pc + 1#64 }
        { st with cu := st.cu - 1, pc := if c then Sbpf.jumpTargetPc st.pc (Int16.ofBitVec o)
          else st.pc + 1 } := by
    cases c
    · exact h0.setPc n1
    · exact h0.setPc (hj o ho)
  have hgaps := hcfg.gaps
  have hframe := hcfg.stackFrameSize
  unfold Sbpf.stepInsn
  simp only [g1, g2, g3, ↓reduceIte]
  cases i with
  | alu64Imm op d imm =>
    have hd : d ≤ 10 := hregs d (by simp [insnRegs])
    simp only [SbpfWordSem.exec, Option.map_eq_some_iff] at hex
    obtain ⟨v, hv, rfl⟩ := hex
    simp only [insn, Sbpf.Insn.slots, hcfg.version, h0.getReg hd, sext32_refines,
      evalAlu64_refines, hv, Option.map_some]
    exact (h0.setReg hd v).setPc n1
  | alu64Reg op d r =>
    have hd : d ≤ 10 := hregs d (by simp [insnRegs])
    have hr : r ≤ 10 := hregs r (by simp [insnRegs])
    simp only [SbpfWordSem.exec, Option.map_eq_some_iff] at hex
    obtain ⟨v, hv, rfl⟩ := hex
    simp only [insn, Sbpf.Insn.slots, hcfg.version, h0.getReg hd, h0.getReg hr,
      evalAlu64_refines, hv, Option.map_some]
    exact (h0.setReg hd v).setPc n1
  | alu32Imm op d imm =>
    have hd : d ≤ 10 := hregs d (by simp [insnRegs])
    simp only [SbpfWordSem.exec, Option.map_eq_some_iff] at hex
    obtain ⟨v, hv, rfl⟩ := hex
    simp only [insn, Sbpf.Insn.slots, hcfg.version, h0.getReg hd, sext32_refines,
      evalAlu32_refines, hv, Option.map_some]
    exact (h0.setReg hd v).setPc n1
  | alu32Reg op d r =>
    have hd : d ≤ 10 := hregs d (by simp [insnRegs])
    have hr : r ≤ 10 := hregs r (by simp [insnRegs])
    simp only [SbpfWordSem.exec, Option.map_eq_some_iff] at hex
    obtain ⟨v, hv, rfl⟩ := hex
    simp only [insn, Sbpf.Insn.slots, hcfg.version, h0.getReg hd, h0.getReg hr,
      evalAlu32_refines, hv, Option.map_some]
    exact (h0.setReg hd v).setPc n1
  | endian k d =>
    have hd : d ≤ 10 := hregs d (by simp [insnRegs])
    simp only [SbpfWordSem.exec, Option.some.injEq] at hex
    subst hex
    simp only [insn, Sbpf.Insn.slots, h0.getReg hd, evalEndian_refines]
    exact (h0.setReg hd _).setPc n1
  | lddw d imm =>
    have hd : d ≤ 10 := hregs d (by simp [insnRegs])
    simp only [SbpfWordSem.exec, Option.some.injEq] at hex
    subst hex
    simp only [insn, Sbpf.Insn.slots]
    exact (h0.setReg hd imm).setPc n2
  | ldx w d r off =>
    have hd : d ≤ 10 := hregs d (by simp [insnRegs])
    have hr : r ≤ 10 := hregs r (by simp [insnRegs])
    simp only [SbpfWordSem.exec, Option.map_eq_some_iff] at hex
    obtain ⟨v, hv, rfl⟩ := hex
    have hl := load_refines hok hgaps hframe hrel.mem w
      (UInt64.ofBitVec (s.regs r) + UInt64.ofBitVec (SbpfWordSem.sext16 off)) v hv
    simp only [insn, Sbpf.Insn.slots, h0.getReg hr, sext16_refines, hl]
    exact (h0.setReg hd v).setPc n1
  | stx w d r off =>
    have hd : d ≤ 10 := hregs d (by simp [insnRegs])
    have hr : r ≤ 10 := hregs r (by simp [insnRegs])
    simp only [SbpfWordSem.exec, Option.map_eq_some_iff] at hex
    obtain ⟨m, hm, rfl⟩ := hex
    obtain ⟨m', hl, hm'⟩ := store_refines hok hgaps hframe hrel.mem w
      (UInt64.ofBitVec (s.regs d) + UInt64.ofBitVec (SbpfWordSem.sext16 off))
      (UInt64.ofBitVec (s.regs r)) hm
    simp only [insn, Sbpf.Insn.slots, h0.getReg hd, h0.getReg hr, sext16_refines, hl]
    exact { h0 with pc := n1, mem := hm' }
  | stImm w d off imm =>
    have hd : d ≤ 10 := hregs d (by simp [insnRegs])
    simp only [SbpfWordSem.exec, Option.map_eq_some_iff] at hex
    obtain ⟨m, hm, rfl⟩ := hex
    obtain ⟨m', hl, hm'⟩ := store_refines hok hgaps hframe hrel.mem w
      (UInt64.ofBitVec (s.regs d) + UInt64.ofBitVec (SbpfWordSem.sext16 off))
      (UInt64.ofBitVec (SbpfWordSem.sext32 imm)) hm
    simp only [insn, Sbpf.Insn.slots, h0.getReg hd, sext32_refines, sext16_refines, hl]
    exact { h0 with pc := n1, mem := hm' }
  | ja off =>
    simp only [SbpfWordSem.exec, Option.some.injEq] at hex
    subst hex
    exact hbr off rfl true
  | jcc64Imm c d off imm =>
    have hd : d ≤ 10 := hregs d (by simp [insnRegs])
    simp only [SbpfWordSem.exec, Option.some.injEq] at hex
    subst hex
    simp only [insn, Sbpf.Insn.slots, h0.getReg hd, sext32_refines, evalJcc64_refines]
    exact hbr off rfl _
  | jcc64Reg c d r off =>
    have hd : d ≤ 10 := hregs d (by simp [insnRegs])
    have hr : r ≤ 10 := hregs r (by simp [insnRegs])
    simp only [SbpfWordSem.exec, Option.some.injEq] at hex
    subst hex
    simp only [insn, Sbpf.Insn.slots, h0.getReg hd, h0.getReg hr, evalJcc64_refines]
    exact hbr off rfl _
  | jcc32Imm c d off imm =>
    have hd : d ≤ 10 := hregs d (by simp [insnRegs])
    simp only [SbpfWordSem.exec, Option.some.injEq] at hex
    subst hex
    simp only [insn, Sbpf.Insn.slots, h0.getReg hd, sext32_refines, evalJcc32_refines]
    exact hbr off rfl _
  | jcc32Reg c d r off =>
    have hd : d ≤ 10 := hregs d (by simp [insnRegs])
    have hr : r ≤ 10 := hregs r (by simp [insnRegs])
    simp only [SbpfWordSem.exec, Option.some.injEq] at hex
    subst hex
    simp only [insn, Sbpf.Insn.slots, h0.getReg hd, h0.getReg hr, evalJcc32_refines]
    exact hbr off rfl _
  | callImm t =>
    simp only [SbpfWordSem.exec, Option.ite_none_right_eq_some, Option.some.injEq] at hex
    obtain ⟨⟨ht, hdep⟩, rfl⟩ := hex
    have ht' : t.toNat < prog.numSlots := by rw [hcfg.numSlots]; exact ht
    have c1 : (decide (t.toNat ≥ prog.numSlots) || (prog.insns[t.toNat]!).isNone) = false := by
      have := hcall t rfl
      rw [Bool.or_eq_false_iff]
      exact ⟨decide_eq_false (by omega), by simpa [Option.isSome_iff_ne_none] using this⟩
    have c2 : ¬ st.frames.size + 1 ≥ prog.cfg.maxCallDepth := by
      rw [hrel.frames_size, hcfg.maxCallDepth]; omega
    simp only [insn, Sbpf.Insn.slots, c1, c2, Bool.false_eq_true, ↓reduceIte]
    exact h0.pushFrame hcfg n1 rfl
  | callSyscall hash =>
    simp only [SbpfWordSem.exec, Option.map_eq_some_iff] at hex
    obtain ⟨s', hs', rfl⟩ := hex
    obtain ⟨st', e, hr⟩ := hsys hash _ s' _ (h0.setPc n1) hs'
    simp only [insn, Sbpf.Insn.slots, e]
    exact hr
  | callReg r =>
    have hr : r ≤ 10 := hregs r (by simp [insnRegs])
    simp only [SbpfWordSem.exec, Option.ite_none_right_eq_some, Option.some.injEq] at hex
    obtain ⟨⟨hdep, hle, ht⟩, rfl⟩ := hex
    have c2 : ¬ st.frames.size + 1 ≥ prog.cfg.maxCallDepth := by
      rw [hrel.frames_size, hcfg.maxCallDepth]; omega
    have c3 : ¬ UInt64.ofBitVec (s.regs r) < prog.cfg.textVaddr := by
      rw [UInt64.lt_iff_toBitVec_lt, hcfg.textVaddr]
      exact BitVec.not_lt.mpr hle
    have e : (UInt64.ofBitVec (s.regs r) - prog.cfg.textVaddr).toNat / 8 =
        ((s.regs r - cfg.textVaddr) >>> 3).toNat := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hcfg.textVaddr]
      rfl
    have c4 : ¬ ((s.regs r - cfg.textVaddr) >>> 3).toNat ≥ prog.numSlots := by
      rw [hcfg.numSlots]
      exact Nat.not_le.mpr ht
    simp only [insn, Sbpf.Insn.slots, c2, h0.getReg hr, c3, e, c4, ↓reduceIte]
    exact h0.pushFrame hcfg n1 rfl
  | exit =>
    simp only [SbpfWordSem.exec] at hex
    simp only [insn]
    cases hf : s.frames with
    | nil =>
      rw [hf] at hex
      cases hex
      have : ¬ st.frames.size > 0 := by rw [hrel.frames_size, hf]; simp
      simp only [this, ↓reduceIte]
      have h1 := h0
      rw [hf] at h1
      exact h1
    | cons f rest =>
      rw [hf] at hex
      cases hex
      obtain ⟨hsz, hp⟩ := h0.popFrame (f := f) (rest := rest) hf
      have hsz' : st.frames.size > 0 := hsz
      simp only [hsz', ↓reduceIte]
      exact hp

/-- A step's guards and its instruction. -/
theorem step_cases {out : SbpfWordSem.Out} (h : SbpfWordSem.step cfg code ro sys s = some out) :
    s.cu < cfg.budget ∧ s.pc < cfg.numSlots ∧ ∃ i,
      SbpfWordSem.decode cfg.ver cfg.numSlots s.pc (code s.pc) (code (s.pc + 1#64)) = some i ∧
      SbpfWordSem.exec cfg ro sys i s = some out := by
  unfold SbpfWordSem.step at h
  split at h
  · next hg => exact ⟨hg.1, hg.2, Option.bind_eq_some_iff.mp h⟩
  · cases h

/-- One step. A call's target must hold an instruction: the reference machine halts at a call into
the second half of an `lddw`, the word machine at the step after it. -/
theorem step_refines (hok : CfgOk cfg) (hcfg : CfgRel cfg prog) (hprog : ProgOk cfg code prog)
    (hsys : SysRel cfg ro sys tsys) (hrel : StRel cfg ro s st) :
    (∀ s', SbpfWordSem.step cfg code ro sys s = some (.cont s') →
        (prog.insns[s'.pc.toNat]!).isSome →
        ∃ st', Sbpf.stepInsn prog tsys st = .cont st' ∧ StRel cfg ro s' st') ∧
    (∀ s', SbpfWordSem.step cfg code ro sys s = some (.exit s') →
        ∃ st', Sbpf.stepInsn prog tsys st = .halt .ok st' ∧ StRel cfg ro s' st') := by
  constructor
  · intro s' h hnext
    obtain ⟨hcu, hpc, i, hdec, hex⟩ := step_cases h
    have hcall : ∀ t, i = .callImm t → (prog.insns[t.toNat]!).isSome := by
      rintro t rfl
      simp only [SbpfWordSem.exec, Option.ite_none_right_eq_some, Option.some.injEq,
        SbpfWordSem.Out.cont.injEq] at hex
      obtain ⟨_, rfl⟩ := hex
      exact hnext
    have := exec_refines hok hcfg hprog hsys hrel hcu hpc hdec hcall hex
    cases hst : Sbpf.stepInsn prog tsys st with
    | cont st' => rw [hst] at this; exact ⟨st', rfl, this⟩
    | halt c st' => rw [hst] at this; exact this.elim
  · intro s' h
    obtain ⟨hcu, hpc, i, hdec, hex⟩ := step_cases h
    have hcall : ∀ t, i = .callImm t → (prog.insns[t.toNat]!).isSome := by
      rintro t rfl
      simp [SbpfWordSem.exec] at hex
    have := exec_refines hok hcfg hprog hsys hrel hcu hpc hdec hcall hex
    cases hst : Sbpf.stepInsn prog tsys st with
    | cont st' => rw [hst] at this; exact this.elim
    | halt c st' =>
      rw [hst] at this
      cases c <;> first | exact ⟨st', rfl, this⟩ | exact this.elim

end Step

/-! ## A run -/

theorem run_refines {cfg : SbpfWordSem.Cfg} {code : Word → Word} {ro : SbpfWordSem.Bytes}
    {sys : SbpfWordSem.Sys} {prog : Sbpf.VerifiedProgram} {tsys : Sbpf.SyscallHandler}
    (hok : CfgOk cfg) (hcfg : CfgRel cfg prog) (hprog : ProgOk cfg code prog)
    (hsys : SysRel cfg ro sys tsys) :
    ∀ (fuel : Nat) (s s' : SbpfWordSem.St) (st : Sbpf.VmState), StRel cfg ro s st →
      SbpfWordSem.run cfg code ro sys fuel s = some s' →
      ∃ st', Sbpf.runFuel prog tsys fuel st = .halt .ok st' ∧ StRel cfg ro s' st' := by
  intro fuel
  induction fuel with
  | zero => intro s s' st _ h; cases h
  | succ n ih =>
    intro s s' st hrel h
    have hs := step_refines (s := s) (st := st) hok hcfg hprog hsys hrel
    rw [SbpfWordSem.run] at h
    rw [Sbpf.runFuel]
    cases hstep : SbpfWordSem.step cfg code ro sys s with
    | none => rw [hstep] at h; cases h
    | some out =>
      rw [hstep] at h
      cases out with
      | exit s1 =>
        cases h
        obtain ⟨st', e, hr⟩ := hs.2 _ hstep
        exact ⟨st', by rw [e], hr⟩
      | cont s1 =>
        have hnext : (prog.insns[s1.pc.toNat]!).isSome := by
          cases n with
          | zero => cases h
          | succ k =>
            simp only [SbpfWordSem.run] at h
            cases h2 : SbpfWordSem.step cfg code ro sys s1 with
            | none => rw [h2] at h; cases h
            | some o =>
              obtain ⟨_, hpc, i, hdec, _⟩ := step_cases h2
              rw [hprog.decode s1.pc i (by rw [hcfg.numSlots]; exact hpc) hdec]
              rfl
        obtain ⟨st1, e, hr⟩ := hs.1 _ hstep hnext
        rw [e]
        exact ih s1 s' st1 hr h

end SolanaLift.SbpfZkExec
