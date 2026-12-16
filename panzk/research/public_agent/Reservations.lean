import Std

/-! A request consumes one ordinal. Completion consumes a publication turn
and no ordinal. The checker reserves a future turn for each gap, including
when admitting a new one. Only the ordering service selects the live state.
No cryptographic assumption is used for this accounting. -/
namespace Reservations

structure State where
  turns : Nat
  requests : Nat
  waiting : Nat
  completed : Nat
  deriving DecidableEq

def Safe (limit cap : Nat) (s : State) : Prop :=
  s.turns + s.waiting ≤ limit ∧ s.waiting ≤ cap ∧
  s.completed + s.waiting = s.requests ∧ s.requests ≤ s.turns

def reserve (s : State) : State :=
  { s with turns := s.turns + 1, requests := s.requests + 1, waiting := s.waiting + 1 }

def answer (s : State) : State :=
  { s with turns := s.turns + 1, requests := s.requests + 1, completed := s.completed + 1 }

def fill (s : State) : State :=
  { s with turns := s.turns + 1, waiting := s.waiting - 1, completed := s.completed + 1 }

inductive Step (limit cap : Nat) : State → State → Prop where
  | park {s} (space : s.waiting < cap) (budget : s.turns + s.waiting + 2 ≤ limit) :
      Step limit cap s (reserve s)
  | serve {s} (budget : s.turns + s.waiting + 1 ≤ limit) :
      Step limit cap s (answer s)
  | settle {s} (openGap : 0 < s.waiting) : Step limit cap s (fill s)

inductive Run (limit cap : Nat) : State → State → Prop where
  | done (s) : Run limit cap s s
  | next {a b c} : Step limit cap a b → Run limit cap b c → Run limit cap a c

variable {limit cap : Nat} {s t : State}

theorem preserve (h : Safe limit cap s) (step : Step limit cap s t) : Safe limit cap t := by
  cases step <;> simp only [Safe, reserve, answer, fill] at * <;> omega

theorem preserve_run (h : Safe limit cap s) (run : Run limit cap s t) : Safe limit cap t := by
  induction run with
  | done => exact h
  | next step _ ih => exact ih (preserve h step)

/-- Conditional on evidence being available, no later admitted work can
strand an existing reservation solely by exhausting the turn counter. -/
theorem can_drain {s : State} (h : Safe limit cap s) :
    ∃ t, Run limit cap s t ∧ Safe limit cap t ∧ t.waiting = 0 ∧
      t.turns = s.turns + s.waiting ∧ t.completed = s.requests := by
  by_cases e : s.waiting = 0
  · exact ⟨s,.done _,h,e,by omega,by unfold Safe at h; omega⟩
  · have step : Step limit cap s (fill s) := .settle (by omega)
    obtain ⟨t,path,safe,zero,turns,answered⟩ := can_drain (preserve h step)
    refine ⟨t,.next step path,safe,zero,?_,answered⟩
    simp only [fill] at turns
    omega
termination_by s.waiting
decreasing_by simp only [fill]; omega

theorem request_budget_is_tight (h : Safe limit cap s) :
    Safe limit cap (reserve s) ↔ s.waiting < cap ∧ s.turns + s.waiting + 2 ≤ limit := by
  simp only [Safe,reserve] at *
  omega

/-- An unbudgeted acceptance can consume the last unit owed to a gap. -/
example : Safe 2 4 (reserve ⟨0,0,0,0⟩) ∧ ¬ Safe 2 4 (answer (reserve ⟨0,0,0,0⟩)) := by
  simp [Safe, reserve, answer]

/-- The uncompressed path count is an upper bound because a shared
sibling is emitted only once. The header is 32 + 8 + 1 bytes. -/
theorem checkpoint_bound {peaks active siblings : Nat}
    (hp : peaks ≤ 64) (ha : active ≤ 4) (hs : siblings ≤ active * 63) :
    41 + peaks * 32 + active * 41 + siblings * 32 ≤ 10317 := by omega

#print axioms preserve_run
#print axioms can_drain
#print axioms request_budget_is_tight
#print axioms checkpoint_bound
end Reservations
