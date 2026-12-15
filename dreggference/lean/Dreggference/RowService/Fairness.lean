-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.RowService.Reserve

/-!
# What must the scheduler promise?

A projection of a labelled transition system onto one particular outstanding
task, e.g. reclaiming *this* expired PDA. Following van Glabbeek and Höfner,
justness only forces interference with an enabled non-blocking transition.
The environment can withhold a signature, a packet, or a fee payer. Such
transitions cannot simply be classified as non-blocking.

Here the input is an infinite path indexed by transition number. A terminal
path may be extended with idle steps. `ready` means that this particular task
is enabled at that state, `local` that it is also non-blocking. `hits` is a
directed relation from the transition enabled at i to the step taken at j.
For one-shot tasks `done` records the state *after* completion.
These are task projections, not a concurrency model of validator internals.
-/
namespace Dreggference.RowService.Fairness
set_option autoImplicit false

structure Path where
  ready : Nat → Prop
  localStep : Nat → Prop
  hits : Nat → Nat → Prop
  fires : Nat → Prop
  done : Nat → Prop
  other : Nat → Prop

def Progress (p : Path) : Prop :=
  ∀ i, p.localStep i → ∃ j ≥ i, p.fires j ∨ p.other j

def Just (p : Path) : Prop :=
  ∀ i, p.localStep i → ∃ j ≥ i, p.hits i j

def Weak (p : Path) : Prop :=
  ∀ i, (∀ j ≥ i, p.ready j) → ∃ j ≥ i, p.fires j

def Strong (p : Path) : Prop :=
  ∀ i, (∀ j ≥ i, ∃ k ≥ j, p.ready k) → ∃ j ≥ i, p.fires j

theorem strong_weak {p : Path} (h : Strong p) : Weak p := by
  intro i enabled
  exact h i fun j hj => ⟨j,Nat.le_refl _,enabled j hj⟩

/-- Sufficient when a ready recovery is continuously enabled until it fires. -/
theorem weak_recovery {p : Path} (fair : Weak p) (start : Nat)
    (persistent : ∀ i ≥ start, ¬p.done i → p.ready i)
    (commit : ∀ i, p.fires i → p.done (i+1)) :
    ∃ j ≥ start, p.done j := by
  by_cases h : ∃ j ≥ start, p.done j
  · exact h
  have ready : ∀ i ≥ start, p.ready i :=
    fun i hi => persistent i hi fun d => h ⟨i,hi,d⟩
  obtain ⟨j,hj,f⟩ := fair start ready
  exact ⟨j+1,by omega,commit j f⟩

/-- Justness suffices when *every* interfering step either closes the
    target or strictly decreases a natural rank. No bound on independent
    interleavings is required. Re-evaluate the obligation after each hit. -/
theorem just_recovery {p : Path} (just : Just p) (rank : Nat → Nat) (start : Nat)
    (persistent : ∀ i ≥ start, ¬p.done i → p.localStep i)
    (drain : ∀ i ≥ start, ∀ j ≥ i, p.hits i j →
      p.done (j+1) ∨ rank (j+1) < rank i) :
    ∃ j ≥ start, p.done j := by
  suffices ∀ n i, start ≤ i → rank i ≤ n → ∃ j ≥ i, p.done j from
    this (rank start) start (Nat.le_refl _) (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro i hi hi0
    by_cases d : p.done i
    · exact ⟨i,Nat.le_refl _,d⟩
    obtain ⟨j,hj,hit⟩ := just i (persistent i hi d)
    exact ⟨j+1,by omega,(drain i hi j hj hit).resolve_right (by omega)⟩
  | succ n ih =>
    intro i hi hin
    by_cases d : p.done i
    · exact ⟨i,Nat.le_refl _,d⟩
    obtain ⟨j,hj,hit⟩ := just i (persistent i hi d)
    rcases drain i hi j hj hit with done | lower
    · exact ⟨j+1,by omega,done⟩
    obtain ⟨k,hk,d⟩ := ih (j+1) (by omega) (by omega)
    exact ⟨k,by omega,d⟩

/-- If the only component able to interfere is this very close,
    justness needs neither polling frequencies nor weak fairness. -/
theorem independent_close {p : Path} (just : Just p) (start : Nat)
    (ready : p.localStep start)
    (isolated : ∀ j ≥ start, p.hits start j → p.fires j) :
    ∃ j ≥ start, p.fires j := by
  obtain ⟨j,hj,h⟩ := just start ready
  exact ⟨j,hj,isolated j hj h⟩

/-- A single endlessly busy rival. A common resource is represented
    by interference, not merely by the possibility of executing a step. -/
def busy (shared : Prop) : Path where
  ready _ := True
  localStep _ := True
  fires _ := False
  done _ := False
  other _ := True
  hits _ _ := shared

theorem progress_starves : Progress (busy False) ∧ ¬Just (busy False) := by
  constructor
  · exact fun i _ => ⟨i,Nat.le_refl _,Or.inr trivial⟩
  · intro h
    obtain ⟨_,_,absurd⟩ := h 0 trivial
    exact absurd

theorem just_starves : Just (busy True) ∧ ¬Weak (busy True) ∧
    ¬ ∃ i, (busy True).done i := by
  refine ⟨fun i _ => ⟨i,Nat.le_refl _,trivial⟩, ?_, ?_⟩
  · intro h
    obtain ⟨_,_,absurd⟩ := h 0 (fun _ _ => trivial)
    exact absurd
  · rintro ⟨_,h⟩; exact h

/-- The task becomes enabled on every even step, with a rival disabling
    it before the next state. Weak fairness imposes no obligation. -/
def alternating : Path := { busy True with
  ready := fun i => i % 2 = 0
  localStep := fun i => i % 2 = 0 }

theorem intermittent : Just alternating ∧ Weak alternating ∧ ¬Strong alternating := by
  refine ⟨fun i _ => ⟨i,Nat.le_refl _,trivial⟩, ?_, ?_⟩
  · intro i enabled
    have h : (2*i+1)%2 = 0 := enabled (2*i+1) (by omega)
    omega
  · intro fair
    have often : ∀ j ≥ 0, ∃ k ≥ j, alternating.ready k := by
      intro j _
      exact ⟨2*j, by omega, show (2*j)%2 = 0 by omega⟩
    obtain ⟨_,_,absurd⟩ := fair 0 often
    exact absurd

def late (delay : Nat) : Path where
  ready i := i ≤ delay
  localStep i := i ≤ delay
  fires i := i = delay
  done i := delay < i
  other i := i ≠ delay
  hits _ j := j = delay

/-- The deadline can be missed even by a strongly fair and just schedule.
    Delay counts steps. Taking one slot per step gives the same witness. -/
theorem no_finite_bound (limit : Nat) :
    Strong (late (limit+1)) ∧ Just (late (limit+1)) ∧
    (∀ i ≤ limit, ¬ (late (limit+1)).fires i) ∧ (late (limit+1)).fires (limit+1) := by
  refine ⟨?_, fun _ hi => ⟨limit+1,hi,rfl⟩, ?_, rfl⟩
  · intro i often
    obtain ⟨k,hk,h⟩ := often (i+limit+2) (by omega)
    change k ≤ limit+1 at h
    omega
  · intro i h; change i ≠ limit+1; omega

/-- Apply the justness argument to the real reserve projection after
    expiry. Assume a non-blocking close remains available while the line
    has live leases and every interfering transition actually consumes
    one. Independent events can interleave arbitrarily. A deposit touching
    the same account or a failing rival tx need not satisfy this condition.
    This theorem drains stages, leaving the sponsor recall separate. -/
theorem line_drains (line : Reserve.Line) (r : Nat → Reserve.State)
    (step : ∀ i, Reserve.Step line (r i) (r (i+1)))
    (start : Nat) (expired : line.deadline ≤ (r start).slot)
    (p : Path) (just : Just p)
    (enabled : ∀ i ≥ start, (r i).active ≠ [] → p.localStep i)
    (interference : ∀ i ≥ start, ∀ j ≥ i, p.hits i j →
       (r (j+1)).active.length < (r j).active.length) :
    ∃ t ≥ start, ∀ u ≥ t, (r u).active = [] := by
  have due : ∀ i ≥ start, line.deadline ≤ (r i).slot := by
    intro i hi
    induction hi with
    | refl => exact expired
    | step _ ih => exact ((step _).expired ih).1
  have mono : ∀ i ≥ start, ∀ j ≥ i, (r j).active.length ≤ (r i).active.length := by
    intro i hi j hj
    induction hj with
    | refl => exact Nat.le_refl _
    | @step j h ih => exact Nat.le_trans ((step j).expired (due j (Nat.le_trans hi h))).2.2.2 ih
  let projection := {p with done := fun i => (r i).active = []}
  have h := just_recovery (p := projection) just (fun i => (r i).active.length)
    start enabled (fun i hi j hj hit =>
      Or.inr (Nat.lt_of_lt_of_le (interference i hi j hj hit) (mono i hi j hj)))
  obtain ⟨t, ht, empty⟩ := h
  change (r t).active = [] at empty
  refine ⟨t, ht, ?_⟩
  intro u hu
  have := mono t ht u hu
  simpa [empty] using this

end Dreggference.RowService.Fairness
