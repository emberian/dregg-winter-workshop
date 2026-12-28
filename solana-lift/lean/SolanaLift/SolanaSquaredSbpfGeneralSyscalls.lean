-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralRent
import SolanaLift.Ran.InvokeCalls

/-!
# A caller with a fixed bank context

A rent getter needs the slot's sysvar table. The older CPI theorem quantifies
over every invocation context at a given stack height. Here the context is
fixed throughout, since the only recorded syscalls are rent getters. Keep the
input layout invariant for memcmp, including when its result is in the input.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral.Rent

open Trjitt Svm Svm.Sys SolanaLift.Cpi
open Trjitt.SvmSyscalls (SYS_SOL_GET_RENT_SYSVAR SYS_SOL_GET_SYSVAR solanaBuiltinSyscallHandler)

set_option autoImplicit false

variable {p : Program} {c : SvmSyscalls.SyscallCfg} {f : FeatureSet} {invoke : Invoker}
  {ctx : InvokeCtx} {k : UInt32}

private theorem sysvar_layout (flat : p.vasAdjust = false)
    (enabled : f.active .get_sysvar_syscall_enabled = true)
    (key : k = SYS_SOL_GET_RENT_SYSVAR ∨ k = SYS_SOL_GET_SYSVAR)
    {s s' : Svm.VmState} (resize : s'.mem.resizeDelta = s.mem.resizeDelta)
    (ok : syscallHandler f p.memCfg invoke k s ctx = .exit s' ctx) : Shape s'.mem s.mem := by
  have body : ∀ {name : String} {sc : Syscall}, syscallByKey f false k = some name →
      byName? invoke name = some sc →
      (∀ a b x d e, Ran.Safe s.mem ctx (sc a b x d e) fun _ => True) → Shape s'.mem s.mem := by
    intro name sc hn ht safe
    unfold syscallHandler at ok
    simp only [UInt32.ofNat_toNat, hn, ht] at ok
    unfold Sys.invoke at ok
    generalize hr : (sc _ _ _ _ _).run.run { vm := s, ctx := ctx, memCfg := p.memCfg } = r at ok
    obtain ⟨a, st⟩ := r
    cases a with
    | error e => cases ok
    | ok u =>
      injection ok with _ h1 _
      have keep := (safe _ _ _ _ _ _ _ _ ⟨flat, Shape.refl _, _, _, rfl⟩ hr).1.shape
      rw [← h1] at resize ⊢
      exact ⟨keep.rodata, keep.stack, keep.heap, keep.input, resize⟩
  rcases key with rfl | rfl
  · exact body (Refine.key_rent f) rfl Ran.Safe.getRent
  · exact body (Refine.key_getSysvar f enabled) rfl Ran.Safe.getSysvar

def Handles (p : Program) (ctx : InvokeCtx) (sys : Sbpf.SyscallHandler)
    (h : SyscallHandler InvokeCtx) (L : Memory) : Prop :=
  ∀ (k : UInt32) (j : Sbpf.VmState) (s : Svm.VmState),
    Refine.StateRel p j s → s.mem.input.map meta_ = L.input.map meta_ →
    match sys k j with
    | .cont j' => ∃ s', h k s ctx = .exit s' ctx ∧
        Refine.StateRel p j' { s' with cu := min s'.cu s.cu } ∧ Shape s'.mem s.mem
    | .halt .ok _ => False
    | .halt _ _ => True

theorem handles (cr : Refine.CfgRel c.vm p) (aligned : c.checkAligned = true)
    (flat : p.vasAdjust = false) (enabled : f.active .get_sysvar_syscall_enabled = true)
    (cache : Refine.SysvarCtx c ctx) (height : ctx.txn.stackHeight = c.stackHeight)
    {L : Memory} (host : Refine.HostAgrees c L) (invoke : Invoker) :
    Handles p ctx (handler c) (syscallHandler f p.memCfg invoke) L := by
  intro k j s rel shape
  unfold handler
  by_cases key : k = SYS_SOL_GET_RENT_SYSVAR ∨ k = SYS_SOL_GET_SYSVAR
  · rw [ite_eq_left key]
    let sys := Refine.svOnFrame c.vm (solanaBuiltinSyscallHandler c)
    have sim : Refine.KeyRelOn (fun _ e => Refine.SysvarCtx c e) p Eq k sys
        (syscallHandler f p.memCfg invoke) := by
      rcases key with rfl | rfl
      · exact Refine.rent_keyRel cr f invoke
      · exact Refine.getSysvar_keyRel cr f enabled invoke
    have hx := sim j s ctx rel cache
    change (match sys k j with
      | .cont j' => ∃ s', syscallHandler f p.memCfg invoke k s ctx = .exit s' ctx ∧
          Refine.StateRel p j' { s' with cu := min s'.cu s.cu } ∧ Shape s'.mem s.mem
      | .halt .ok _ => False
      | .halt _ _ => True)
    revert hx
    cases sys k j with
    | halt code _ => intro hx; cases code <;> first | exact hx | trivial
    | cont j' =>
      rintro ⟨s', env', ok, rfl, r, resize⟩
      exact ⟨s', ok, r, sysvar_layout flat enabled key resize ok⟩
  · rw [ite_eq_right key]
    by_cases mem : k ∈ callerKeys
    · have plain : abiOf k.toBitVec = none := by
        simp only [callerKeys, Refine.memLogKeys, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact caller_baseRel cr aligned flat f invoke host k j s ctx plain rel height shape
    · unfold callerHandler Refine.restrict
      rw [if_neg mem]
      trivial

/-- The induction of Refine.run_go with input layout carried through each step. -/
theorem run_go {prog : Sbpf.VerifiedProgram} {sys : Sbpf.SyscallHandler}
    {h : SyscallHandler InvokeCtx} {L : Memory}
    (hp : Refine.ProgRel prog p) (flat : p.vasAdjust = false) (hh : Handles p ctx sys h L) :
    ∀ (n : Nat) (j out : Sbpf.VmState) (s : Svm.VmState) (F : Nat),
      Refine.StateRel p j s → Shape s.mem L → s.cu + 1 ≤ F →
      Sbpf.runFuel prog sys n j = .halt .ok out →
      ∃ s', Svm.runFuel p h F s ctx = .exit s' ctx ∧ Refine.StateRel p out s' ∧ Shape s'.mem L := by
  intro n
  induction n with
  | zero => intro j out s F _ _ _ hr; cases hr
  | succ n ih =>
    intro j out s F hs layout hF hr
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [Refine.runFuel_succ]
    simp only [Sbpf.runFuel] at hr
    by_cases hat : ∃ key, Refine.AtSyscall prog j key
    · obtain ⟨key, hat⟩ := hat
      have hcu : 0 < s.cu := by
        rcases Nat.eq_zero_or_pos s.cu with h0 | h0
        · have : j.cu ≤ 0 := hs.cu_le_zero.mpr h0
          simp [Sbpf.stepInsn, this] at hr
        · exact h0
      obtain ⟨s1, hst, hrel, _⟩ := Refine.syscallRefines prog p j s key hp hs hat hcu
      have hcu1 := (Refine.step_cu hst).2 key s1 rfl
      have lay : Shape s1.mem L := (step_layout p flat hst).trans layout
      rw [hst]
      have hpos : ¬ j.cu ≤ 0 := fun h0 => by rw [hs.cu_le_zero] at h0; omega
      have hlt : ¬ j.pc ≥ prog.numSlots := by
        intro hge
        unfold Refine.AtSyscall at hat
        rw [Array.getElem?_eq_none (by rw [hp.size]; exact hge)] at hat
        cases hat
      have hsys := hh key _ s1 hrel lay.input
      unfold Refine.AtSyscall at hat
      simp only [Sbpf.stepInsn, hpos, hlt, ite_false, Refine.getElem!_of_getElem? hat, Sbpf.Insn.slots] at hr
      revert hsys hr
      cases sys key { j with cu := j.cu - 1, pc := j.pc + 1 } with
      | halt code st' =>
        intro hsys hr
        cases code <;> simp at hr
        exact hsys.elim
      | cont j' =>
        intro hsys hr
        obtain ⟨s'', hhx, hrel', lay'⟩ := hsys
        simp only at hr
        simp only [hhx]
        exact ih j' out _ F' hrel' (lay'.trans lay) (by simp; omega) hr
    · have hns : ∀ key, ¬ Refine.AtSyscall prog j key := fun key h => hat ⟨key, h⟩
      have hag := Refine.step_agrees prog p sys j s hp hs hns
      revert hag hr
      generalize Sbpf.stepInsn prog sys j = o
      intro hr hag
      cases o with
      | cont j' =>
        obtain ⟨s', hst, hrel, _⟩ := hag
        have hcu1 := (Refine.step_cu hst).1 s' rfl
        rw [hst]
        exact ih j' out s' F' hrel ((step_layout p flat hst).trans layout) (by omega) hr
      | halt code st' =>
        cases code <;> simp at hr
        subst hr
        obtain ⟨s', hst, hrel, _⟩ := hag
        rw [hst]
        exact ⟨s', rfl, hrel, (step_layout p flat hst).trans layout⟩

#assert_std_axioms handles run_go

end SolanaLift.SolanaSquared.SbpfGeneral.Rent
