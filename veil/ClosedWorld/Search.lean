-- SPDX-License-Identifier: AGPL-3.0-or-later
import Veil.Core.Tools.ModelChecker.Concrete.Checker

/-!
# Veil's bounded search, over a definition that is there already

Veil's model checker (`Veil.ModelChecker.Concrete.findReachable`) searches any `EnumerableTransitionSystem`, not only what Veil's own syntax declares. `machine` makes one of a function
`step : σ → α → Option σ` and a list of the actions to try in each state. So the system that is searched is the function that ships, and there is no second one that could differ from it.

`reachable_iff`: what is reachable for Veil is what runs of `step` come to. A violation that `search` reports comes with a trace that Veil proves valid of that system (`searchResult_sound`), so it is a run of
`step`. That nothing was found means that nothing is within the depth, for the actions tried and up to a collision of 64-bit fingerprints: a search finds things, and what holds of all runs is for theorems.
-/

namespace ClosedWorld
open Veil Veil.ModelChecker Veil.ModelChecker.Concrete

set_option autoImplicit false

variable {σ α : Type}

/-- The transition system of `step`, from the states `start`, by the actions `moves` has for a state. -/
def machine (start : List σ) (moves : σ → List α) (step : σ → α → Option σ) :
    EnumerableTransitionSystem Unit (List Unit) σ (List σ) Int α (Transitions α Int σ) () where
  initStates := start
  tr _ s := ⟨(moves s).filterMap fun a => (step s a).map (a, ·), []⟩

/-- The actions one after another. -/
def run (step : σ → α → Option σ) : σ → List α → Option σ
  | s, [] => some s
  | s, a :: as => (step s a).bind (run step · as)

theorem run_snoc (step : σ → α → Option σ) : ∀ (as : List α) (s : σ) (a : α), run step s (as ++ [a]) = (run step s as).bind (step · a)
  | [], s, a => by simp [run]
  | b :: as, s, a => by
    show (step s b).bind (run step · (as ++ [a])) = ((step s b).bind (run step · as)).bind _
    cases step s b with
    | none => rfl
    | some t => exact run_snoc step as t a

theorem mem_tr {start : List σ} {moves : σ → List α} {step : σ → α → Option σ} {s t : σ} {a : α} :
    (a, ExecutionOutcome.success t) ∈ (machine start moves step).tr () s ↔ a ∈ moves s ∧ step s a = some t := by
  rw [Transitions.mem_success_iff]
  simp only [machine, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨b, m, u, e, rfl, rfl⟩; exact ⟨m, e⟩
  · rintro ⟨m, e⟩; exact ⟨a, m, t, e, rfl, rfl⟩

/-- **What Veil calls reachable is what `step` does.** -/
theorem reachable_iff {start : List σ} {moves : σ → List α} {step : σ → α → Option σ} {t : σ} (h : (machine start moves step).reachable t) :
    ∃ s ∈ start, ∃ as, run step s as = some t := by
  induction h with
  | init s m => exact ⟨s, m, [], rfl⟩
  | step s t _ next ih =>
    obtain ⟨s₀, m, as, r⟩ := ih
    obtain ⟨a, h⟩ := next
    exact ⟨s₀, m, as ++ [a], by rw [run_snoc, r]; exact (mem_tr.1 h).2⟩

/-- What a search found: the actions that lead to a state in which the property does not hold, or how many states it saw, and whether those are all there are. -/
inductive Found (α : Type) where
  | broken (by_ : List α)
  | none_ (states : Nat) (all : Bool)

/-- Search by breadth, to `depth` actions, for a state without `fine`. -/
def search [Hashable σ] (start : List σ) (moves : σ → List α) (step : σ → α → Option σ) (fine : σ → Bool) (depth : Nat) : IO (Found α) := do
  -- What Veil counts by label and shows while it runs is not asked for.
  let _labels : LabelTable α (fun _ => Unit) := ⟨fun _ => (), fun _ _ _ => (), fun _ _ _ => (), fun _ => []⟩
  let _shown : Display α := ⟨fun _ => .null⟩
  let params : SearchParameters Unit σ :=
    { invariants := [{ name := `fine, property := fun _ s => fine s = true }], terminating := { name := `any, property := fun _ _ => True },
      earlyTerminationConditions := [.foundViolatingState, .reachedDepthBound depth] }
  let sys := machine start moves step
  let picks : Unit → PickSource σ α := fun _ => ⟨start.map (·, []), fun s => ⟨(moves s).filterMap fun a => (step s a).map (⟨a, []⟩, ·), []⟩⟩
  let ⟨r, _⟩ ← breadthFirstSearchSequential (m := IO) (σₕ := UInt64) params sys 600000 0 (← IO.CancelToken.new)
  match searchResult sys picks params r.val.base (logLookup r.val.log) r.val.log.size
      (r.property.2.elim fun rep h => h.elim fun dep h => ⟨rep, dep, h.log_invs, h.toViolationTerminationSound⟩) ‹_› with
  | .foundViolation _ _ (some t) _ => return .broken (t.steps.map (·.transitionLabel)).toList
  | .foundViolation _ _ none _ => throw (IO.userError "a violation without a trace")
  | .noViolationFound n why => return .none_ n (match why with | .exploredAllReachableStates => true | _ => false)
  | .cancelled => throw (IO.userError "cancelled")

end ClosedWorld
