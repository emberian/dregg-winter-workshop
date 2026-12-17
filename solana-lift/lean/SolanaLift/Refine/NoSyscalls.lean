import SolanaLift.Refine.Run

/-!
# A run that reaches no syscall

`Svm.noSyscalls` is the handler that stops at any syscall. A run that
completes under it never asked its handler anything, so:

* `run_any_handler`: the same run completes in the same state under every
  handler and every host environment, which is left untouched;
* `run_resize`: with `virtual_address_space_adjustments` off, the run leaves
  `Memory.resizeDelta`, the transaction's account-growth total, as it found
  it (only a store that grows an account region changes it).

Both are statements about `Svm` alone.
-/

namespace SolanaLift.Refine

set_option autoImplicit false

theorem pushFrame_mem {p : Svm.Program} {m m' : Svm.Machine} (h : Svm.pushFrame p m = .ok m') :
    m'.mem = m.mem := by
  unfold Svm.pushFrame at h
  split at h
  · cases h
  · cases h; rfl

theorem pushFrame_setPc_resize {p : Svm.Program} {m m₁ : Svm.Machine}
    (h : Svm.pushFrame p m = .ok m₁) (pc : Nat) :
    (m₁.setPc pc).mem.resizeDelta = m.mem.resizeDelta := by
  have e : m₁.mem = m.mem := pushFrame_mem h
  show m₁.mem.resizeDelta = _
  rw [e]

theorem setBytes_resize (m : Svm.Memory) (r : Svm.RegionId) (b : ByteArray) :
    (m.setBytes r b).resizeDelta = m.resizeDelta := by
  cases r <;> rfl

/-- Executing one instruction leaves the growth total alone when stores
    cannot grow account regions. -/
theorem exec_resize {p : Svm.Program} (hv : p.vasAdjust = false) (m : Svm.Machine) (i : Svm.Instr)
    (m' : Svm.Machine) (h : Svm.exec p m i = .next m' ∨ Svm.exec p m i = .exit m') :
    m'.mem.resizeDelta = m.mem.resizeDelta := by
  have grow : ∀ vaddr n, m.mem.growForWrite p.memCfg vaddr n = m.mem := by
    intro vaddr n
    unfold Svm.Memory.growForWrite
    simp [Svm.Program.memCfg, hv]
  cases i <;> simp only [Svm.exec, grow] at h <;> rcases h with h | h <;>
    (repeat' split at h) <;> first
      | (cases h; done)
      | (cases h; rfl)
      | (cases h; exact setBytes_resize _ _ _)
      | (cases h; exact pushFrame_setPc_resize (p := p) (by assumption) _)

theorem step_resize {p : Svm.Program} (hv : p.vasAdjust = false) (s s' : Svm.VmState)
    (h : Svm.step p s = .next s' ∨ Svm.step p s = .exit s') :
    s'.mem.resizeDelta = s.mem.resizeDelta := by
  unfold Svm.step at h
  split at h
  · rcases h with h | h <;> cases h
  split at h
  · rcases h with h | h <;> cases h
  split at h
  · rcases h with h | h <;> cases h
  rename_i i _
  have key := exec_resize hv s.toMachine i
  revert h key
  generalize Svm.exec p s.toMachine i = e
  intro h key
  cases e <;> simp only [Svm.ExecResult.withCu] at h <;> rcases h with h | h <;> cases h
  · exact key _ (.inl rfl)
  · exact key _ (.inr rfl)

/-- The induction for both statements. -/
theorem runFuel_noSyscalls {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ) (env : σ) :
    ∀ (F : Nat) (s s' : Svm.VmState), Svm.runFuel p Svm.noSyscalls F s () = .exit s' () →
      Svm.runFuel p h F s env = .exit s' env ∧
        (p.vasAdjust = false → s'.mem.resizeDelta = s.mem.resizeDelta) := by
  intro F
  induction F with
  | zero => intro s s' hr; cases hr
  | succ F ih =>
    intro s s' hr
    rw [runFuel_succ] at hr ⊢
    cases hs : Svm.step p s with
    | next s₁ =>
      rw [hs] at hr
      obtain ⟨run, resize⟩ := ih s₁ s' hr
      exact ⟨run, fun hv => (resize hv).trans (step_resize hv s s₁ (.inl hs))⟩
    | exit s₁ =>
      rw [hs] at hr
      cases hr
      exact ⟨rfl, fun hv => step_resize hv s _ (.inr hs)⟩
    | fault f s₁ => rw [hs] at hr; cases hr
    | syscall key s₁ => rw [hs] at hr; cases hr

/-- **A run that completes without its handler completes the same way under
    every handler**, in the same state, with the host environment untouched. -/
theorem run_any_handler {σ : Type} {p : Svm.Program} {s s' : Svm.VmState}
    (ran : Svm.run p Svm.noSyscalls s () = .exit s' ()) (h : Svm.SyscallHandler σ) (env : σ) :
    Svm.run p h s env = .exit s' env :=
  (runFuel_noSyscalls p h env _ s s' ran).1

/-- **Such a run leaves the account-growth total alone** when stores cannot
    grow account regions. -/
theorem run_resize {p : Svm.Program} {s s' : Svm.VmState}
    (ran : Svm.run p Svm.noSyscalls s () = .exit s' ()) (hv : p.vasAdjust = false) :
    s'.mem.resizeDelta = s.mem.resizeDelta :=
  (runFuel_noSyscalls p Svm.noSyscalls () _ s s' ran).2 hv

end SolanaLift.Refine
