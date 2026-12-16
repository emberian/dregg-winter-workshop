import RecoveryRights

/-!
Executable counterexamples for the same ordered recovery plans and balances
as RecoveryRights.compile. Numeric role and capability IDs come from the
receiver. A witness explains the first failing action along each necessary
path. Cash shortfall is local to that action. Repairing it can expose a
different failure later in the plan.
-/
namespace Explain
open RecoveryRights

structure Blocker where
  role : Nat
  missing : List Nat
  conflicts : List Nat
  start : Nat
  finish : Nat
  deadline : Option Nat
  cash : Nat
  required : Nat
  deriving DecidableEq, Repr

def inspectAction (a : Action) (c : Context) (b : Funds) : Blocker :=
  { role := a.role
    missing := a.needs.filter fun k => !(c.held.contains k)
    conflicts := a.loses.filter fun k => a.grants.contains k
    start := max c.slot a.earliest
    finish := a.endAt c
    deadline := a.deadline
    cash := b a.role
    required := prepend a (fun _ => 0) a.role }

def Blocker.late (r : Blocker) : Bool :=
  match r.deadline with
  | none => false
  | some d => decide (d ≤ r.finish)

def Blocker.clear (r : Blocker) : Bool :=
  r.missing.isEmpty && r.conflicts.isEmpty && !r.late && decide (r.required ≤ r.cash)

theorem local_cost (a : Action) (b : Funds) :
    prepend a (fun _ => 0) a.role ≤ b a.role ↔ affordable a b := by
  simp [prepend, affordable, after]
  omega

theorem clear_exact (a : Action) (c : Context) (b : Funds) :
    (inspectAction a c b).clear = true ↔ a.allowed c = true ∧ affordable a b := by
  cases hd : a.deadline <;>
    simp [Blocker.clear, Blocker.late, inspectAction, Action.allowed, hd,
      List.filter_eq_nil_iff, List.all_eq_true, and_assoc] <;>
    intros <;> exact local_cost a b

/-- A failed discretionary choice needs a reason for each alternative.
For an observable adversarial outcome, one possible loss suffices. -/
inductive Failure where
  | stop (reason : Blocker)
  | step (rest : Failure)
  | neither (left right : Failure)
  | leftLost (left : Failure)
  | rightLost (right : Failure)
  deriving Repr

def explain : Plan → Context → Funds → Option Failure
  | .done, _, _ => none
  | .act a p, c, b =>
    let r := inspectAction a c b
    if r.clear then (explain p (a.next c) (after a b)).map Failure.step else some (.stop r)
  | .choose p q, c, b =>
    match explain p c b with
    | none => none
    | some l => (explain q c b).map (Failure.neither l)
  | .every p q, c, b =>
    match explain p c b with
    | some l => some (.leftLost l)
    | none => (explain q c b).map Failure.rightLost

theorem explain_exact (p : Plan) (c : Context) (b : Funds) :
    explain p c b = none ↔ runs p c b := by
  induction p generalizing c b with
  | done => simp [explain, runs]
  | act a p ih =>
    by_cases h : (inspectAction a c b).clear = true
    · obtain ⟨hl, ha⟩ := (clear_exact a c b).mp h
      simp [explain, runs, h, hl, ha, ih]
    · have bad := mt (clear_exact a c b).mpr h
      simp [explain, runs, h]
      exact fun hl ha _ => bad ⟨hl, ha⟩
  | choose p q ip iq =>
    rw [explain, runs, ← ip, ← iq]
    cases explain p c b <;> simp
  | every p q ip iq =>
    rw [explain, runs, ← ip, ← iq]
    cases explain p c b <;> simp

theorem agrees_with_compiler (p : Plan) (c : Context) (b : Funds) :
    explain p c b = none ↔ ∃ r ∈ compile p c, covers b r := by
  rw [explain_exact, compile_exact]

/-- Replay a supplied failure tree. A step may advance only when the
action actually succeeds. Leaves must name every local blocker exactly.
No need to visit the other adversarial arm or enumerate strategies. -/
def check : Plan → Context → Funds → Failure → Bool
  | .act a _, c, b, .stop r => !(inspectAction a c b).clear && decide (r = inspectAction a c b)
  | .act a p, c, b, .step f =>
    (inspectAction a c b).clear && check p (a.next c) (after a b) f
  | .choose p q, c, b, .neither l r => check p c b l && check q c b r
  | .every p _, c, b, .leftLost l => check p c b l
  | .every _ q, c, b, .rightLost r => check q c b r
  | _, _, _, _ => false

theorem check_sound (p : Plan) (c : Context) (b : Funds) (f : Failure)
    (ok : check p c b f = true) : ¬ runs p c b := by
  induction p generalizing c b f with
  | done => cases f <;> simp [check] at ok
  | act a p ih =>
    cases f <;> simp [check] at ok
    · rintro ⟨hl, ha, _⟩
      have := (clear_exact a c b).mpr ⟨hl,ha⟩
      simp [this] at ok
    · rintro ⟨_, _, rest⟩
      exact ih _ _ _ ok.2 rest
  | choose p q ip iq =>
    cases f <;> simp [check] at ok
    exact fun h => Or.elim h (ip _ _ _ ok.1) (iq _ _ _ ok.2)
  | every p q ip iq =>
    cases f <;> simp [check] at ok
    · exact fun h => ip _ _ _ ok h.1
    · exact fun h => iq _ _ _ ok h.2

theorem explain_checked (p : Plan) (c : Context) (b : Funds) (f : Failure)
    (found : explain p c b = some f) : check p c b f = true := by
  induction p generalizing c b f with
  | done => simp [explain] at found
  | act a p ih =>
    by_cases h : (inspectAction a c b).clear = true
    · simp [explain, h] at found
      obtain ⟨g, hg, rfl⟩ := found
      simp [check, h, ih _ _ g hg]
    · simp [explain, h] at found
      subst f
      simp [check, h]
  | choose p q ip iq =>
    cases hl : explain p c b with
    | none => simp [explain, hl] at found
    | some l =>
      simp [explain, hl] at found
      obtain ⟨r, hr, rfl⟩ := found
      simp [check, ip _ _ l hl, iq _ _ r hr]
  | every p q ip iq =>
    cases hl : explain p c b with
    | none =>
      simp [explain, hl] at found
      obtain ⟨r, hr, rfl⟩ := found
      exact iq _ _ r hr
    | some l =>
      simp [explain, hl] at found
      subst f
      exact ip _ _ l hl

private def report (r : Blocker) : String := Id.run do
  let mut errors : List String := []
  if !r.missing.isEmpty then
    errors := s!"missing IDs {r.missing}" :: errors
  if !r.conflicts.isEmpty then
    errors := s!"simultaneously granted and lost IDs {r.conflicts}" :: errors
  if let some d := r.deadline then
    if d ≤ r.finish then
      errors := s!"finishes at slot {r.finish}, must finish before {d}" :: errors
  if r.cash < r.required then
    errors := s!"short {r.required - r.cash} (has {r.cash}, turn requires {r.required})" :: errors
  return s!"role {r.role}, start slot {r.start}, " ++ String.intercalate ", " errors.reverse

private def lines (path : String) (turn : Nat) : Failure → List String
  | .stop r => [s!"{path}turn {turn}, {report r}"]
  | .step f => lines path (turn+1) f
  | .neither l r =>
    lines (path ++ "choice L / ") turn l ++ lines (path ++ "choice R / ") turn r
  | .leftLost l => lines (path ++ "possible outcome L / ") turn l
  | .rightLost r => lines (path ++ "possible outcome R / ") turn r

def render (f : Failure) : String := String.intercalate "\n" (lines "" 1 f)

def describe (p : Plan) (c : Context) (b : Funds) : String :=
  match explain p c b with
  | none => "feasible"
  | some f => render f

/-- Two ways to release the stage after a writer leaves. Only the first
can pay the recipient. Both count as stage release here. The first cannot
complete both possible outcomes. The second lacks a keeper signature.
The actor must pick a strategy before observing the first outcome. -/
def examplePlan : Plan :=
  let spend : Action := {
    toTurn := ⟨5000,890880,1893120,2106000⟩,
    role := 0, needs := [1], slots := 1, deadline := some 12 }
  let crank : Action := { toTurn := ⟨5000,890880,0,0⟩, role := 0, slots := 1 }
  let sweep : Action := {
    toTurn := ⟨5000,890880,0,15000⟩,
    role := 1, needs := [2], earliest := 12, slots := 1 }
  .choose (.every (.act spend .done) (.act crank (.act spend .done))) (.act sweep .done)

def exampleFunds : Funds := fun i => if i == 0 then 1903119 else 895880

def demo : String := describe examplePlan ⟨10,[1]⟩ exampleFunds

/-- Neither adding one lamport nor starting one slot earlier alone
repairs the first branch. The second branch needs only the keeper. -/
theorem example_repairs :
    let topUp := fun i : Nat => exampleFunds i + (if i == 0 then 1 else 0)
    ¬runs examplePlan ⟨10,[1]⟩ exampleFunds ∧
    ¬runs examplePlan ⟨10,[1]⟩ topUp ∧
    ¬runs examplePlan ⟨9,[1]⟩ exampleFunds ∧
    runs examplePlan ⟨9,[1]⟩ topUp ∧
    runs examplePlan ⟨10,[1,2]⟩ exampleFunds := by
  simp [examplePlan, exampleFunds, runs, Action.allowed, affordable, after, Action.endAt, Action.next]

/-- The checker rejects a fabricated balance, a pruned controller
alternative, and the same failure against a repaired context. -/
theorem example_tampering :
    (Id.run do
      let c : Context := ⟨10,[1]⟩
      let some f := explain examplePlan c exampleFunds | return false
      let .neither (.rightLost (.step (.stop b))) r := f | return false
      let fake := Failure.neither (.rightLost (.step (.stop {b with cash := b.cash + 1}))) r
      return check examplePlan c exampleFunds f && !(check examplePlan c exampleFunds fake) &&
        !(check examplePlan c exampleFunds r) && !(check examplePlan ⟨10,[1,2]⟩ exampleFunds f))
    = true := by decide

end Explain
