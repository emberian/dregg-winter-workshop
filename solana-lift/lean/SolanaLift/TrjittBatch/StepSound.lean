-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.TrjittBatch.BranchSound

/-!
# One instruction of a deployed key, on registers

A block's circuit carries the wires of the eleven registers from one instruction to the next (`RegsAre`). `alu_step` says that
the wires after an arithmetic instruction are the registers after `stepInsn`, which does not halt, and `jump_wire` that the
program counter's wire after a conditional jump is the counter after `stepInsn`.
-/

namespace SolanaLift.TrjittBatch.Emit
open Trjitt Trjitt.Sbpf
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Cfg
open PanZk.Zkvm
set_option autoImplicit false

/-- The register wires of `s` hold the registers of `v`. A register that a host call left undefined is not read. -/
structure RegsAre (s : Builder) (w : Wires) (v : VmState) : Prop where
  size : s.regs.size = 11
  are : ∀ r : Nat, r < 11 → w s.regs[r]! = (v.getReg r.toUInt8).toBitVec

theorem reg_read {s s' : Builder} {r : Reg} {i : Nat} (h : reg r s = .ok (i, s')) : i = s.regs[r.toNat]! ∧ s' = s := by
  unfold reg at h
  obtain ⟨_, _, h₁, h⟩ := bind_ok h
  cases h₁
  split at h
  · cases h
  · obtain ⟨_, _, h₁, h⟩ := bind_ok h
    cases h₁; cases h; exact ⟨rfl, rfl⟩

theorem put_ok {s s' : Builder} {r : Reg} {i : Nat} (h : put r i s = .ok ((), s')) :
    s'.regs = s.regs.set! r.toNat i ∧ s'.ws = s.ws ∧ s'.rows = s.rows ∧ s'.muls = s.muls ∧ s'.constants = s.constants := by
  unfold put at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem holds_put {s s' : Builder} {r : Reg} {i : Nat} {w : Wires} (h : put r i s = .ok ((), s')) :
    (Holds s' w ↔ Holds s w) ∧ (Good s' w ↔ Good s w) := by
  obtain ⟨_, h2, h3, h4, h5⟩ := put_ok h
  unfold Holds Good; rw [h2, h3, h4, h5]; exact ⟨Iff.rfl, Iff.rfl⟩

theorem regs_quiet {s s' : Builder} (g : Grown s s') : s'.regs = s.regs := by
  have := congrArg Builder.regs g.quiet; exact this

/-- Writing a register's wire is writing the register. -/
theorem RegsAre.put {s s₁ s' : Builder} {w : Wires} {v : VmState} (h : RegsAre s w v) (wf : RegsWf v) (same : s₁.regs = s.regs)
    {r : Reg} (hr : r.toNat < 11) {i : Nat} (e : Emit.put r i s₁ = .ok ((), s')) {x : UInt64} (hx : w i = x.toBitVec) :
    RegsAre s' w (v.setReg r x) := by
  obtain ⟨e, _⟩ := put_ok e
  refine ⟨by rw [e, same]; simpa using h.size, fun q hq => ?_⟩
  rw [e, same]
  have hq8 : q.toUInt8.toNat = q := by rw [Nat.toUInt8, UInt8.toNat_ofNat']; omega
  by_cases c : r.toNat = q
  · have : q.toUInt8 = r := UInt8.toNat_inj.1 (hq8.trans c.symm)
    rw [this, vmState_getReg_setReg_self v r x (Nat.lt_of_lt_of_le hr wf), ← c, getElem!_pos _ _ (by simp [h.size]; omega)]
    simp [hx]
  · have : q.toUInt8 ≠ r := fun k => c (by rw [← k, hq8])
    rw [vmState_getReg_setReg_ne v r q.toUInt8 x this, ← h.are q hq, getElem_bang_set_bang_ne _ _ _ _ c]

/-- **An arithmetic instruction.** `dst` gets the wire that `alu` returns: the machine's value exists, so `stepInsn` does not
trap, and the register wires are the registers after it. -/
theorem alu_step {ver : SbpfWordSem.Version} {small imm : Bool} {op : SbpfWordSem.AluOp} {d : Reg} (hd : d.toNat < 11) {b : Nat}
    {s s' : Builder} {w : Wires} {v : VmState} {y : UInt64} (on : On w) (regs : RegsAre s w v) (wf : RegsWf v)
    (hy : w b = y.toBitVec) (known : imm = true → Known s w b y)
    (run : (do put d (← alu (SbpfZkExec.ver ver) small imm (SbpfZkExec.aluOp op) (← reg d) b) : M Unit) s = .ok ((), s'))
    (holds : Holds s' w) :
    Holds s w ∧ (Good s w → Good s' w ∧ ∃ x,
      (if small then evalAlu32 else evalAlu64) (SbpfZkExec.ver ver) (SbpfZkExec.aluOp op) imm (v.getReg d) y = some x ∧
        RegsAre s' w (v.setReg d x)) := by
  obtain ⟨a, s₁, h₁, run⟩ := bind_ok run
  obtain ⟨rfl, rfl⟩ := reg_read h₁
  obtain ⟨z, s₂, h₂, h₃⟩ := bind_ok run
  have back := holds_put (w := w) h₃
  have ha : w s₁.regs[d.toNat]! = (v.getReg d).toBitVec := by
    rw [regs.are _ hd]; congr 2; exact UInt8.toNat_inj.1 (by rw [Nat.toUInt8, UInt8.toNat_ofNat']; omega)
  have kn : imm = true → ∃ x, Known s₁ w b x := fun i => ⟨y, known i⟩
  cases small
  · obtain ⟨g, k⟩ := does_alu64 ver op imm _ b _ _ _ h₂
    refine ⟨(k w on).1 (back.1.1 holds), fun good => ?_⟩
    obtain ⟨good₂, p⟩ := (k w on).2 (back.1.1 holds) good
    have p := p kn
    rw [ha, hy] at p
    refine ⟨back.2.2 good₂, UInt64.ofBitVec (w z), ?_, regs.put wf (regs_quiet g) hd h₃ rfl⟩
    show evalAlu64 _ _ _ _ _ = _
    rw [SbpfZkExec.evalAlu64_refines, p]; rfl
  · obtain ⟨g, k⟩ := does_alu32 ver op imm _ b _ _ _ h₂
    refine ⟨(k w on).1 (back.1.1 holds), fun good => ?_⟩
    obtain ⟨good₂, p⟩ := (k w on).2 (back.1.1 holds) good
    have p := p kn
    rw [ha, hy] at p
    refine ⟨back.2.2 good₂, UInt64.ofBitVec (w z), ?_, regs.put wf (regs_quiet g) hd h₃ rfl⟩
    show evalAlu32 _ _ _ _ _ = _
    rw [SbpfZkExec.evalAlu32_refines, p]; rfl

/-- **A conditional jump**: the wire of the program counter is the target or the next slot, as the machine decides. -/
theorem jump_wire (small : Bool) (c : SbpfWordSem.JmpCond) (a b target next : Nat) : Does (do
      selectWire (← test small (SbpfZkExec.jmpCond c) a b) (← lit target.toUInt64) (← lit next.toUInt64) : M Nat)
    fun _ r _ w => w r = (if (if small then evalJcc32 else evalJcc64) (SbpfZkExec.jmpCond c) (.ofBitVec (w a)) (.ofBitVec (w b)) then
      target.toUInt64 else next.toUInt64).toBitVec := by
  refine ((does_test small c a b).bind fun t => (does_lit _).bind fun x => (does_lit _).bind fun y => does_selectWire t x y).mono ?_
  rintro _ r _ w _ _ ⟨t, _, _, _, ht, x, _, _, _, hx, y, _, _, _, hy, hr⟩
  have e : (if small then evalJcc32 else evalJcc64) (SbpfZkExec.jmpCond c) (.ofBitVec (w a)) (.ofBitVec (w b)) = jcc small c (w a) (w b) := by
    cases small
    · exact SbpfZkExec.evalJcc64_refines c _ _
    · exact SbpfZkExec.evalJcc32_refines c _ _
  rw [e]
  cases h : jcc small c (w a) (w b) <;> rw [h] at ht
  · rw [hr.2 ht, hy.2.2]; rfl
  · rw [hr.1 ht, hx.2.2]; rfl

#assert_std_axioms alu_step jump_wire

end SolanaLift.TrjittBatch.Emit
