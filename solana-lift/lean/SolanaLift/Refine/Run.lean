import SolanaLift.Refine.Step

/-!
# Every run trjitt completes is a completed `Svm.run`

Proves `RunRefines` and `RunRefinesWithoutSyscalls` of `SolanaLift.Refine` by
induction on trjitt's fuel, from `stepRefines` away from syscalls and
`syscallRefines` with `HandlerRel` at them. `Svm.run` supplies `cu + 1`
steps; every step lowers the meter by one and a syscall, after `Svm`'s clamp,
never raises it, so that fuel is never the limit.
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf

set_option autoImplicit false

theorem step_cu {p : Svm.Program} {s : Svm.VmState} {r : Svm.StepResult}
    (h : Svm.step p s = r) :
    (∀ s', r = .next s' → s'.cu + 1 = s.cu) ∧ (∀ key s', r = .syscall key s' → s'.cu + 1 = s.cu) := by
  unfold Svm.step at h
  split at h
  · subst h; exact ⟨fun _ e => (by cases e), fun _ _ e => (by cases e)⟩
  · rename_i cu hcu
    split at h
    · subst h; exact ⟨fun _ e => (by cases e), fun _ _ e => (by cases e)⟩
    split at h
    · subst h; exact ⟨fun _ e => (by cases e), fun _ _ e => (by cases e)⟩
    subst h
    generalize Svm.exec _ _ _ = e
    cases e <;> simp only [Svm.ExecResult.withCu] <;>
      exact ⟨fun _ e => (by cases e; all_goals simp [hcu]), fun _ _ e => (by cases e; all_goals simp [hcu])⟩

theorem runFuel_succ {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ) (F : Nat)
    (s : Svm.VmState) (env : σ) :
    Svm.runFuel p h (F + 1) s env = match Svm.step p s with
      | .next s' => Svm.runFuel p h F s' env
      | .exit s' => .exit s' env
      | .fault f s' => .fault f s' env
      | .syscall key s' =>
        let ⟨status, s'', env'⟩ := h key s' env
        let vm := { s'' with cu := min s''.cu s'.cu }
        match status with
        | .ok () => Svm.runFuel p h F vm env'
        | .error e => ⟨.error e, vm, env'⟩ := rfl

/-- The induction: from related states, with at least `cu + 1` `Svm` fuel. -/
theorem run_go {σ : Type} (prog : Sbpf.VerifiedProgram) (p : Svm.Program) (I : σ → Prop)
    (sysJ : Sbpf.SyscallHandler) (h : Svm.SyscallHandler σ) (hp : ProgRel prog p)
    (hh : HandlerRel p I sysJ h) :
    ∀ (n : Nat) (j out : Sbpf.VmState) (s : Svm.VmState) (env : σ) (F : Nat),
      StateRel p j s → I env → s.cu + 1 ≤ F → Sbpf.runFuel prog sysJ n j = .halt .ok out →
      ∃ s' env', Svm.runFuel p h F s env = .exit s' env' ∧ I env' ∧ StateRel p out s' ∧
        s'.mem.resizeDelta = s.mem.resizeDelta := by
  intro n
  induction n with
  | zero => intro j out s env F _ _ _ hr; cases hr
  | succ n ih =>
    intro j out s env F hs hI hF hr
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [runFuel_succ]
    simp only [Sbpf.runFuel] at hr
    by_cases hat : ∃ key, AtSyscall prog j key
    · obtain ⟨key, hat⟩ := hat
      -- trjitt hands its handler the state after the call.
      have hcu : 0 < s.cu := by
        rcases Nat.eq_zero_or_pos s.cu with h0 | h0
        · have : j.cu ≤ 0 := hs.cu_le_zero.mpr h0
          simp [Sbpf.stepInsn, this] at hr
        · exact h0
      obtain ⟨s1, hst, hrel, hr1⟩ := syscallRefines prog p j s key hp hs hat hcu
      have hcu1 := (step_cu hst).2 key s1 rfl
      rw [hst]
      have hpos : ¬ j.cu ≤ 0 := fun h0 => by rw [hs.cu_le_zero] at h0; omega
      have hlt : ¬ j.pc ≥ prog.numSlots := by
        intro hge
        unfold AtSyscall at hat
        rw [Array.getElem?_eq_none (by rw [hp.size]; exact hge)] at hat
        cases hat
      have hsys := hh key _ s1 env hrel hI
      unfold AtSyscall at hat
      simp only [Sbpf.stepInsn, hpos, hlt, ite_false, getElem!_of_getElem? hat, Insn.slots] at hr
      revert hsys hr
      cases sysJ key { j with cu := j.cu - 1, pc := j.pc + 1 } with
      | halt c st' =>
        intro hsys hr
        cases c <;> simp at hr
        exact hsys.elim
      | cont j' =>
        intro hsys hr
        obtain ⟨s'', env', hhx, hI', hrel', hr2⟩ := hsys
        simp only at hr
        simp only [hhx]
        obtain ⟨s3, env3, run, hI3, hrel3, hr3⟩ := ih j' out _ env' F' hrel' hI' (by simp; omega) hr
        exact ⟨s3, env3, run, hI3, hrel3, hr3.trans (hr2.trans hr1)⟩
    · have hns : ∀ key, ¬ AtSyscall prog j key := fun key h => hat ⟨key, h⟩
      have hag := step_agrees prog p sysJ j s hp hs hns
      revert hag hr
      generalize Sbpf.stepInsn prog sysJ j = o
      intro hr hag
      cases o with
      | cont j' =>
        obtain ⟨s', hst, hrel, hr1⟩ := hag
        have hcu1 := (step_cu hst).1 s' rfl
        rw [hst]
        obtain ⟨s3, env3, run, hI3, hrel3, hr3⟩ := ih j' out s' env F' hrel hI (by omega) hr
        exact ⟨s3, env3, run, hI3, hrel3, hr3.trans hr1⟩
      | halt c st' =>
        cases c <;> simp at hr
        subst hr
        obtain ⟨s', hst, hrel, hr1⟩ := hag
        rw [hst]
        exact ⟨s', env, rfl, hI, hrel, hr1⟩

/-- **`RunRefines` holds.** -/
theorem runRefines : RunRefines := by
  intro σ prog p I sysJ h fuel j out s env hp hh hs hI hr
  exact run_go prog p I sysJ h hp hh fuel j out s env (s.cu + 1) hs hI (Nat.le_refl _) hr

/-- **`RunRefinesWithoutSyscalls` holds.** -/
theorem runRefinesWithoutSyscalls : RunRefinesWithoutSyscalls :=
  withoutSyscalls_of_runRefines runRefines

end SolanaLift.Refine
