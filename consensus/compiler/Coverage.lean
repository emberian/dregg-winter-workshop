import Explain

/-! Current coverage for one independently identified request. Pins are opaque
host-provided identities, not signatures. The host authenticates both and
supplies a current Context and Funds. Cached reports never authorize action.
A missing ability may require a new grant, not simply money. -/
namespace Coverage
open RecoveryRights

structure Pins where
  request : String
  head : String
  deriving DecidableEq, Repr

theorem pins_ext (a b : Pins) (r : a.request = b.request) (h : a.head = b.head) : a = b := by
  cases a
  cases b
  simp_all

structure Snapshot where
  pins : Pins
  context : Context
  funds : Funds

structure Report where
  pins : Pins
  failure : Option Explain.Failure
  deriving Repr

def inspect (p : Plan) (s : Snapshot) : Report :=
  ⟨s.pins, Explain.explain p s.context s.funds⟩

inductive Verdict where
  | wrongRequest
  | staleHead
  | checked (failure : Option Explain.Failure)
  deriving Repr

def recheck (expected : Pins) (p : Plan) (s : Snapshot) : Verdict :=
  if expected.request != s.pins.request then .wrongRequest
  else if expected.head != s.pins.head then .staleHead
  else .checked (Explain.explain p s.context s.funds)

def Verdict.accepted : Verdict → Bool
  | .checked none => true
  | _ => false

/-- Retaining a previously successful report changes neither the plan nor
the current inputs used to check it. -/
def refresh (old : Report) (p : Plan) (s : Snapshot) : Verdict :=
  recheck old.pins p s

theorem recheck_exact (expected : Pins) (p : Plan) (s : Snapshot) :
    (recheck expected p s).accepted = true ↔
    expected = s.pins ∧ runs p s.context s.funds := by
  simp only [recheck]
  split
  · rename_i h
    simp only [Verdict.accepted, Bool.false_eq_true, false_iff, not_and]
    intro e
    cases e
    simp at h
  · rename_i h
    have req : expected.request = s.pins.request := by simpa using h
    split
    · rename_i h
      simp only [Verdict.accepted, Bool.false_eq_true, false_iff, not_and]
      intro e
      cases e
      simp at h
    · rename_i h
      have head : expected.head = s.pins.head := by simpa using h
      have same : expected = s.pins := by
        exact pins_ext expected s.pins req head
      rw [same]
      simp only [true_and]
      cases e : Explain.explain p s.context s.funds with
      | none => simpa [Verdict.accepted] using (Explain.explain_exact p s.context s.funds).mp e
      | some f =>
        simp only [Verdict.accepted, Bool.false_eq_true, false_iff]
        intro feasible
        have impossible := (Explain.explain_exact p s.context s.funds).mpr feasible
        rw [e] at impossible
        contradiction

theorem stale_rejected (old : Report) (p : Plan) (s : Snapshot)
    (different : old.pins ≠ s.pins) : (refresh old p s).accepted = false := by
  have h := recheck_exact old.pins p s
  cases e : (refresh old p s).accepted
  · rfl
  · have bad := h.mp e
    exact False.elim (different bad.1)

/-- Even an unchanged claimed head cannot make stale success evidence suffice
when a current required grant, balance or clock no longer permits the plan. -/
theorem lost_coverage (old : Report) (p : Plan) (s : Snapshot)
    (failed : ¬runs p s.context s.funds) :
    (refresh old p s).accepted = false := by
  have h := recheck_exact old.pins p s
  cases e : (refresh old p s).accepted
  · rfl
  · exact False.elim (failed (h.mp e).2)

structure Deficit where
  role : Nat
  missing : List Nat
  contradictory : List Nat
  shortfall : Nat
  finish : Nat
  deadline : Option Nat
  late : Bool
  deriving Repr

def deficit (b : Explain.Blocker) : Deficit :=
  ⟨b.role,b.missing,b.conflicts,b.required-b.cash,b.finish,b.deadline,b.late⟩

/-- Ordered leaves of the original failure tree. These are local deficits.
Satisfying one may reveal a later blocker, and alternatives must keep their
tree semantics. This list alone is not a repair plan. -/
def deficits : Explain.Failure → List Deficit
  | .stop b => [deficit b]
  | .step f | .leftLost f | .rightLost f => deficits f
  | .neither a b => deficits a ++ deficits b

theorem shortfall_zero (b : Explain.Blocker) :
    (deficit b).shortfall = 0 ↔ b.required ≤ b.cash := by
  simp only [deficit]
  omega

private def action : Action :=
  { role := 0, fee := 5, floor := 10, debit := 20, credit := 20,
    needs := [9], slots := 2, deadline := some 20 }
def examplePlan : Plan := .act action .done
def good : Snapshot := ⟨⟨"funded-A-stage-1","head-10"⟩,⟨10,[9]⟩,fun _ => 25⟩
def sibling : Snapshot := { good with pins := ⟨"funded-B-stage-1","head-10"⟩ }
def advanced : Snapshot := { good with pins := ⟨"funded-A-stage-1","head-11"⟩ }
def revoked : Snapshot := { good with context := ⟨10,[]⟩ }
def expensive : Snapshot := { good with funds := fun _ => 24 }
def late : Snapshot := { good with context := ⟨18,[9]⟩ }

theorem controls :
    (inspect examplePlan good).failure = none ∧
    (refresh (inspect examplePlan good) examplePlan good).accepted = true ∧
    (refresh (inspect examplePlan good) examplePlan sibling).accepted = false ∧
    (refresh (inspect examplePlan good) examplePlan advanced).accepted = false ∧
    (refresh (inspect examplePlan good) examplePlan revoked).accepted = false ∧
    (refresh (inspect examplePlan good) examplePlan expensive).accepted = false ∧
    (refresh (inspect examplePlan good) examplePlan late).accepted = false := by decide

def demo : String :=
  let old := inspect examplePlan good
  s!"coverage original={repr (refresh old examplePlan good)}, same-price sibling={repr (refresh old examplePlan sibling)}\n" ++
  s!"revoked: {Explain.describe examplePlan revoked.context revoked.funds}\n" ++
  s!"short: {Explain.describe examplePlan expensive.context expensive.funds}\n" ++
  s!"late: {Explain.describe examplePlan late.context late.funds}"

end Coverage
