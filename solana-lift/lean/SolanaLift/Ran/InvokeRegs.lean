-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvokeStay
import SolanaLift.Ran.Log

/-!
# An invocation touches one register

`invoke_registers`: when `sol_invoke_signed_c` comes back, `r0` has zero, and the other registers, the program counter and the frames are as they were.
-/

namespace SolanaLift.Ran
open Svm hiding exec
open SolanaLift.Layout
open SolanaLift.Cpi (exec)

set_option autoImplicit false

theorem invoke_registers {f : FeatureSet} {m : MemCfg} {key : U32} (form : formOf f key = some .c) {v : Invoker} {s s' : VmState} {e e' : InvokeCtx} (ok : syscallHandler f m v key s e = ⟨.ok (), s', e'⟩) :
    s'.getReg 0 = 0 ∧ s'.pc = s.pc ∧ s'.frames = s.frames ∧ ∀ q : Svm.Reg, q.val ≠ 0 → s'.getReg q = s.getReg q := by
  obtain ⟨c, h⟩ := form_runs form v s e ok
  rw [Cpi.invokeSigned_run] at h
  dsimp only at h
  generalize hp : ({ vm := s, ctx := { e with txn := pullAccounts e.regions e.instr e.txn s.mem }, memCfg := m } : SysState) = p at h
  have pv : p.vm = s := by rw [← hp]
  rcases hx : exec (Sys.invokeSignedCore .c v (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat (s.getReg 4).toNat (s.getReg 5).toNat) p with ⟨rr, x⟩
  rw [hx] at h
  obtain ⟨⟩ | ⟨⟨⟩⟩ := rr
  · rename_i q; cases q <;> cases h
  have h : Cpi.withMemory x (pushAccounts x.ctx.regions x.ctx.instr x.ctx.txn x.vm.mem) = { vm := s', ctx := e', memCfg := c } := (Prod.mk.inj h).2
  have hv : s'.toMachine = x.vm.toMachine.setMem (pushAccounts x.ctx.regions x.ctx.instr x.ctx.txn x.vm.mem) := by
    have := congrArg (fun y : SysState => y.vm.toMachine) h; exact this.symm
  rw [core_eq, asked_leads] at hx
  obtain ⟨⟨callee, cas⟩, t₁, h1, h2⟩ := Cpi.Kept.ok_bind hx
  rw [second_eq] at h2
  obtain ⟨fl, t₂, h3, h4⟩ := Cpi.Kept.ok_bind h2
  have a1 : Inv (Sys.Regs s.pc s.frames s.reg) (asked .c (s.getReg 1).toNat (s.getReg 2).toNat (s.getReg 3).toNat (s.getReg 4).toNat (s.getReg 5).toNat) := by
    unfold asked askedK; inv_auto
  have a2 : Inv (Sys.Regs s.pc s.frames s.reg) (given cas) := by unfold given; inv_auto
  have b1 := a2.keep_of_eq h3 (a1.keep_of_eq h1 (by rw [← hp]; exact ⟨rfl, rfl, rfl⟩))
  have run := runs_run v callee cas fl t₂ t₂.vm.cu t₂.ctx.txn t₂.vm.mem
  rw [show at_ t₂ t₂.vm.cu t₂.ctx.txn t₂.vm.mem = t₂ from rfl] at run
  rw [run] at h4
  cases hr : (v (traced t₂.ctx.txn callee) callee t₂.vm.cu).result with
  | error q => rw [hr] at h4; cases h4
  | ok u =>
  rw [hr] at h4
  dsimp only at h4
  have a3 : Inv (Sys.Regs s.pc s.frames (s.reg.set 0 0)) (writes cas fl) := by unfold writes; inv_auto
  have z : (zeroed t₂).vm.reg = s.reg.set 0 0 := by
    show t₂.vm.reg.set 0 (UInt64.ofNat 0) (by decide) = _
    rw [b1.2.2]; rfl
  obtain ⟨c1, c2, c3⟩ := a3.keep_of_eq h4 ⟨b1.1, b1.2.1, z⟩
  have r : ∀ q : Svm.Reg, s'.getReg q = (s.reg.set 0 0)[q.val]'q.isLt := fun q => by
    show s'.toMachine.getReg q = _
    rw [hv]; show x.vm.reg[q.val]'q.isLt = _; simp only [c3]
  refine ⟨by rw [r]; simp, by rw [hv]; exact c1, by rw [hv]; exact c2, fun q hq => ?_⟩
  rw [r]
  rw [Vector.getElem_set, ite_eq_right (by omega)]; rfl

#assert_std_axioms invoke_registers
end SolanaLift.Ran
