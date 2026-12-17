import Std

/-!
# Adaptive disclosure with the same authorized answers

Condition on fixed public inputs (including registration) and the verifier's
random tape. The verifier chooses the next query or stops. The service has
a deterministic authorized answer and a finite conditional law for the rest
of the visible reply. That law must account for *all* earlier observations,
including any correlations induced by persistent hidden state.

This is an exact, information-theoretic criterion for finite prefixes. It
does not implement or verify any commitment, proof system or sampler.
-/

namespace Hfhss.RepeatedView

variable {Q A E : Type}

/-- Equally likely tickets. Repetitions give multiplicity, and different
histories can use different numbers of tickets. -/
structure Law (E : Type) where
  tickets : List E
  nonempty : tickets ≠ []

def Law.mass [DecidableEq E] (d : Law E) (e : E) : Rat :=
  (d.tickets.count e : Rat) / (d.tickets.length : Rat)

theorem Law.has_mass [DecidableEq E] (d : Law E) : ∃ e, d.mass e ≠ 0 := by
  let e := d.tickets.head d.nonempty
  have len : (d.tickets.length : Rat) ≠ 0 :=
    (Rat.ne_of_lt (Rat.natCast_pos.mpr (List.length_pos_iff.mpr d.nonempty))).symm
  have pos : 0 < (d.tickets.count e : Rat) :=
    Rat.natCast_pos.mpr (List.count_pos_iff.mpr (List.head_mem d.nonempty))
  refine ⟨e, fun h => ?_⟩
  unfold mass at h
  have eq := Rat.div_mul_cancel (a := (d.tickets.count e : Rat)) len
  rw [h, Rat.zero_mul] at eq
  exact Rat.ne_of_lt pos eq

/-- Newest first. Q includes all public request fields. A is the authorized
answer. E includes evidence, sizes, fallback, retries and any visible delay. -/
abbrev View (Q A E : Type) := List (Q × A × E)
abbrev Verifier (Q A E : Type) := View Q A E → Option Q

structure Service (Q A E : Type) where
  answer : View Q A E → Q → A
  extra : View Q A E → Q → Law E

variable [DecidableEq Q] [DecidableEq A] [DecidableEq E]

/-- Probability of reaching this prefix, whether or not the verifier will
stop here. A prefix extending a stopped history has probability zero. -/
def prob (v : Verifier Q A E) (s : Service Q A E) : View Q A E → Rat
  | [] => 1
  | (q, a, e) :: h =>
    if v h = some q ∧ s.answer h q = a then prob v s h * (s.extra h q).mass e else 0

def SameView (v : Verifier Q A E) (s t : Service Q A E) : Prop :=
  ∀ h, prob v s h = prob v t h

/-- Equal adaptive views require exactly the same authorized answers AND the
same conditional distributions of extras. Only histories reachable on the
left matter, since the criterion then implies equal reachability. -/
theorem sameView_iff (v : Verifier Q A E) (s t : Service Q A E) :
    SameView v s t ↔ ∀ h q, prob v s h ≠ 0 → v h = some q →
      s.answer h q = t.answer h q ∧
      ∀ e, (s.extra h q).mass e = (t.extra h q).mass e := by
  constructor
  · intro agree h q live ask
    have step (e : E) := agree ((q, s.answer h q, e) :: h)
    simp only [prob, ask, true_and, ↓reduceIte, ← agree h] at step
    have ans : t.answer h q = s.answer h q := by
      apply Classical.byContradiction
      intro diff
      obtain ⟨e, he⟩ := (s.extra h q).has_mass
      have eq := step e
      rw [ite_eq_right diff, Rat.mul_eq_zero] at eq
      exact he (eq.resolve_left live)
    refine ⟨ans.symm, fun e => ?_⟩
    have eq := step e
    rw [ite_eq_left ans, Rat.mul_comm (prob v s h), Rat.mul_comm (prob v s h)] at eq
    rw [← Rat.mul_div_cancel (a := (s.extra h q).mass e) live,
        ← Rat.mul_div_cancel (a := (t.extra h q).mass e) live, eq]
  · intro localEq hist
    induction hist with
    | nil => rfl
    | cons event h ih =>
      obtain ⟨q, a, e⟩ := event
      by_cases live : prob v s h = 0
      · simp [prob, ← ih, live, Rat.zero_mul]
      by_cases ask : v h = some q
      · obtain ⟨ans, dist⟩ := localEq h q live ask
        simp only [prob, ans, dist e, ih]
      · simp [prob, ask]

/-- The simulator uses only public history, query and answer. Exact equality
is required on the service's own reachable queries. No efficiency assertion. -/
def Simulates (v : Verifier Q A E) (s : Service Q A E)
    (sim : View Q A E → Q → A → Law E) : Prop :=
  ∀ h q, prob v s h ≠ 0 → v h = some q →
    ∀ e, (s.extra h q).mass e = (sim h q (s.answer h q)).mass e

/-- Two real services can be compared through one ideal service, without
assuming in advance that the two real services reach the same histories. -/
theorem of_simulator (v : Verifier Q A E) (s t : Service Q A E)
    (sim : View Q A E → Q → A → Law E)
    (answers : ∀ h q, prob v s h ≠ 0 → v h = some q → s.answer h q = t.answer h q)
    (left : Simulates v s sim) (right : Simulates v t sim) :
    SameView v s t := by
  let ideal : Service Q A E := ⟨t.answer, fun h q => sim h q (t.answer h q)⟩
  have l : SameView v s ideal := by
    apply (sameView_iff _ _ _).mpr
    intro h q live ask
    have ans := answers h q live ask
    refine ⟨ans, fun e => ?_⟩
    rw [left h q live ask e, ans]
  have r : SameView v t ideal :=
    (sameView_iff _ _ _).mpr fun h q live ask => ⟨rfl, right h q live ask⟩
  exact fun h => (l h).trans (r h).symm

namespace Fallback

/-- Request again using the first observed fallback bit, then stop. -/
def twice : Verifier Bool Unit Bool
  | [] => some false
  | [(_, _, b)] => some b
  | _ => none

/-- Same authorized output. First fallback is fair. Second either repeats
or flips the first bit according to the hidden world. -/
def service (flip : Bool) : Service Bool Unit Bool where
  answer _ _ := ()
  extra h _ := match h with
    | [] => ⟨[false, true], by decide⟩
    | (_, _, b) :: _ => ⟨[b ^^ flip], by simp⟩

def pair (first second : Bool) : View Bool Unit Bool :=
  [(first, (), second), (false, (), first)]

theorem same_answers : (service false).answer = (service true).answer := rfl

theorem joint (b c flip : Bool) :
    prob twice (service flip) (pair b c) = if c = (b ^^ flip) then 1/2 else 0 := by
  have divOne (a : Rat) : a / 1 = a := by
    simpa only [Rat.mul_one] using Rat.div_mul_cancel (a := a) (b := 1) (by decide)
  cases b <;> cases c <;> cases flip <;>
    simp [prob, pair, twice, service, Law.mass, divOne, Rat.mul_zero, Rat.mul_one]

theorem first_fair (b flip : Bool) : prob twice (service flip) [(false, (), b)] = 1/2 := by
  cases b <;> simp [prob, twice, service, Law.mass]

theorem second_fair (c flip : Bool) :
    prob twice (service flip) (pair false c) +
    prob twice (service flip) (pair true c) = 1/2 := by
  cases c <;> cases flip <;> simp [joint, Rat.zero_add, Rat.add_zero]

theorem distinguishable : ¬ SameView twice (service false) (service true) := by
  intro agree
  have h := agree (pair true true)
  simp [joint] at h
  have impossible := Rat.div_mul_cancel (a := 1) (b := 2) (by decide)
  rw [h, Rat.zero_mul] at impossible
  exact (by decide : (0 : Rat) ≠ 1) impossible

end Fallback
end Hfhss.RepeatedView
