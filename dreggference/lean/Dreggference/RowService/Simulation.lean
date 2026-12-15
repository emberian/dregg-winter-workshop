-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.RowService.Handoff

/-!
# Online simulation of the proposed handoff accounting

One job, one ordered ledger, fixed nondecreasing public price schedule.
Certificates are authenticated by a shared functionality. The environment
can present any receipt, choose any cumulative withdrawal and inspect any
account. The withdrawal always goes to the named beneficiary. Funds for
accepted withdrawals and atomic execution are assumptions.

The ideal functionality prices work one step at a time and decreases a
spendable balance on payment. The concrete machine uses Handoff.accept and
Handoff.collect with cumulative credits and high-water marks. The simulator
sees public requests, an admission bit and actual transfer amounts. It
never asks the authentication oracle and never reads ideal balances.

This is perfect trace equality for this accounting interface. The API
does not model SBF execution, signatures, network costs, private receipt
contents, the current final-signer splitter, or adaptive state corruption.
-/
namespace Dreggference.RowService.Simulation

open Dreggference.RowService.Handoff
set_option autoImplicit false

inductive Request where
  | work (r : Receipt)
  | withdraw (actor upto : Nat)
  | inspect (actor : Nat)
deriving Repr, DecidableEq

inductive Reply where
  | reject
  | credited (delta : Nat)
  | transferred (amount : Nat)
  | account (cursor earned paid : Nat)
deriving Repr, DecidableEq

abbrev History := List (Request × Reply)

structure Real where
  ledger : Ledger
  paid : Nat → Nat

structure Ideal where
  cursor : Nat
  available : Nat → Nat
  sent : Nat → Nat

def init : Real := ⟨empty, fun _ => 0⟩
def start : Ideal := ⟨0, fun _ => 0, fun _ => 0⟩

def setAt (f : Nat → Nat) (i value : Nat) : Nat → Nat :=
  fun j => if j = i then value else f j

def realStep (auth : Receipt → Bool) (curve : Nat → Nat) (limit : Nat)
    (x : Real) : Request → Real × Reply
  | .work r =>
    match accept auth curve limit x.ledger r with
    | none => (x, .reject)
    | some l => (⟨l, x.paid⟩, .credited (price curve r))
  | .withdraw i n =>
    let c := collect (x.paid i) n
    if n ≤ x.ledger.earned i ∧ 0 < c.2 then
      (⟨x.ledger, setAt x.paid i c.1⟩, .transferred c.2)
    else (x, .reject)
  | .inspect i => (x, .account x.ledger.cursor (x.ledger.earned i) (x.paid i))

/-- Sum the marginal posted prices on (first, first + count]. -/
def stepSum (curve : Nat → Nat) (first : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => stepSum curve first n +
    (curve (first + n + 1) - curve (first + n))

theorem telescope {curve : Nat → Nat} (mon : MonotonePrice curve) (first count : Nat) :
    stepSum curve first count = curve (first + count) - curve first := by
  induction count with
  | zero => simp [stepSum]
  | succ n ih =>
    rw [stepSum, ih, ← Nat.add_assoc]
    have a := mon first (first + n) (by omega)
    have b := mon (first + n) (first + n + 1) (by omega)
    omega

inductive Leak where
  | denied
  | accepted
  | paid (amount : Nat)
deriving Repr, DecidableEq

def idealStep (auth : Receipt → Bool) (curve : Nat → Nat) (limit : Nat)
    (x : Ideal) : Request → Ideal × Leak
  | .work r =>
    if auth r ∧ r.first = x.cursor ∧ r.first < r.last ∧ r.last ≤ limit then
      let amount := stepSum curve x.cursor (r.last - x.cursor)
      (⟨r.last, setAt x.available r.actor (x.available r.actor + amount), x.sent⟩, .accepted)
    else (x, .denied)
  | .withdraw i n =>
    let delta := n - x.sent i
    if x.sent i < n ∧ delta ≤ x.available i then
      (⟨x.cursor, setAt x.available i (x.available i - delta),
        setAt x.sent i (x.sent i + delta)⟩, .paid delta)
    else (x, .denied)
  | .inspect _ => (x, .accepted)

/-- This transition has neither an oracle argument nor an Ideal argument. -/
def simulate (curve : Nat → Nat) (shadow : Real) : Request → Leak → Real × Reply
  | .work r, .accepted =>
      (⟨credit curve shadow.ledger r, shadow.paid⟩, .credited (price curve r))
  | .withdraw i _, .paid amount =>
      (⟨shadow.ledger, setAt shadow.paid i (shadow.paid i + amount)⟩, .transferred amount)
  | .inspect i, .accepted =>
      (shadow, .account shadow.ledger.cursor (shadow.ledger.earned i) (shadow.paid i))
  | _, _ => (shadow, .reject)

def Rel (x : Real) (y : Ideal) : Prop :=
  x.ledger.cursor = y.cursor ∧ x.paid = y.sent ∧
  ∀ i, x.ledger.earned i = y.available i + y.sent i

theorem initial : Rel init start := ⟨rfl, rfl, fun _ => rfl⟩

theorem one_step (auth : Receipt → Bool) (curve : Nat → Nat) (limit : Nat)
    (mon : MonotonePrice curve) {x : Real} {y : Ideal} (h : Rel x y) (q : Request) :
    let result := realStep auth curve limit x q
    let out := idealStep auth curve limit y q
    result = simulate curve x q out.2 ∧ Rel result.1 out.1 := by
  obtain ⟨cursor, paid, amounts⟩ := h
  cases q with
  | inspect i => exact ⟨rfl, cursor, paid, amounts⟩
  | work r =>
    simp only [realStep, idealStep, accept, cursor]
    by_cases ok : auth r = true ∧ r.first = y.cursor ∧ r.first < r.last ∧ r.last ≤ limit
    · simp only [ite_eq_left ok]
      exact ⟨rfl, rfl, paid, by
        intro i
        have endpoint : y.cursor + (r.last - y.cursor) = r.last := by omega
        simp only [credit, setAt, price, telescope mon, endpoint, ok.2.1, amounts]
        split <;> subst_vars <;> omega⟩
    · simp only [ite_eq_right ok]
      exact ⟨rfl, cursor, paid, amounts⟩
  | withdraw i n =>
    have prev := amounts i
    simp only [realStep, idealStep, collect, paid]
    have same : (n ≤ x.ledger.earned i ∧ 0 < n - y.sent i) ↔
        (y.sent i < n ∧ n - y.sent i ≤ y.available i) := by omega
    simp only [same]
    split
    · rename_i ok
      have eq : max (y.sent i) n = y.sent i + (n - y.sent i) := by omega
      simp only [eq, simulate, paid]
      exact ⟨True.intro, cursor, rfl, by
        intro j
        simp only [setAt, amounts]
        split <;> subst_vars <;> omega⟩
    · exact ⟨rfl, cursor, paid, amounts⟩

theorem overlapping_rejected (auth : Receipt → Bool) (curve : Nat → Nat) (limit : Nat)
    (x : Real) (r : Receipt) (old : r.first < x.ledger.cursor) :
    realStep auth curve limit x (.work r) = (x, .reject) := by
  simp [realStep, accept, Nat.ne_of_lt old]

theorem duplicate_rejected (auth : Receipt → Bool) (curve : Nat → Nat) (limit : Nat)
    (x : Real) (i n : Nat) (stale : n ≤ x.paid i) :
    realStep auth curve limit x (.withdraw i n) = (x, .reject) := by
  simp [realStep, collect, Nat.sub_eq_zero_of_le stale]

/-- The public history is newest first. A fixed private random tape can
be captured by the policy function. None ends the interaction early. -/
abbrev Policy := History → Option Request

def interact {S : Type} (step : History → S → Request → S × Reply)
    (env : Policy) : Nat → S → History → History
  | 0, _, h => h
  | n+1, x, h =>
    match env h with
    | none => h
    | some q =>
      let (x', reply) := step h x q
      interact step env n x' ((q, reply) :: h)

/-- Wires the public simulator to the ideal machine's leakage port. -/
def idealWorld (auth : History → Receipt → Bool) (curve : Nat → Nat) (limit : Nat)
    (h : History) (s : Ideal × Real) (q : Request) : (Ideal × Real) × Reply :=
  let out := idealStep (auth h) curve limit s.1 q
  let view := simulate curve s.2 q out.2
  ((out.1, view.1), view.2)

def realWorld (auth : History → Receipt → Bool) (curve : Nat → Nat) (limit : Nat)
    (h : History) := realStep (auth h) curve limit

theorem continue_trace (auth : History → Receipt → Bool) (curve : Nat → Nat)
    (limit : Nat) (mon : MonotonePrice curve) (env : Policy) (fuel : Nat)
    (h : History) (x : Real) (y : Ideal) (rel : Rel x y) :
    interact (realWorld auth curve limit) env fuel x h =
    interact (idealWorld auth curve limit) env fuel (y,x) h := by
  induction fuel generalizing h x y with
  | zero => rfl
  | succ n ih =>
    rw [interact, interact]
    cases env h with
    | none => rfl
    | some q =>
      obtain ⟨sim, next⟩ := one_step (auth h) curve limit mon rel q
      simp only [realWorld, idealWorld, ← sim]
      exact ih _ _ _ next

/-- The simulator is fixed before the environment is chosen. The same
policy faces identical views in every finite prefix. -/
theorem adaptive_trace (auth : History → Receipt → Bool) (curve : Nat → Nat)
    (limit : Nat) (mon : MonotonePrice curve) (env : Policy) (fuel : Nat) :
    interact (realWorld auth curve limit) env fuel init [] =
    interact (idealWorld auth curve limit) env fuel (start,init) [] :=
  continue_trace auth curve limit mon env fuel [] init start initial

theorem zero_advantage (auth : History → Receipt → Bool) (env : Policy)
    (fuel : Nat) (decideView : History → Bool) :
    decideView (interact (realWorld auth protocolCurve 29) env fuel init []) =
    decideView (interact (idealWorld auth protocolCurve 29) env fuel (start,init) []) :=
  congrArg decideView (adaptive_trace auth protocolCurve 29 protocol_monotone env fuel)

/-! ## Interleaved jobs in an arbitrary stateful context

The context selects a job and request, receives the reply and evolves
its private state. It can store a transcript, adversary and scheduler
state, auxiliary inputs and random tapes. The functionality state is
isolated by job. No two jobs can share an escrow, cursor or redemption
register in this theorem. A setting with shared resources would require
a separate invariant relating that shared state.
-/

abbrev Context (Z : Type) := Z → Option (Nat × Request × (Reply → Z))

def put {S : Type} (states : Nat → S) (job : Nat) (s : S) : Nat → S :=
  fun i => if i = job then s else states i

def plug {Z S : Type} (step : Z → Nat → S → Request → S × Reply)
    (ctx : Context Z) : Nat → Z → (Nat → S) → Z
  | 0, z, _ => z
  | n+1, z, states =>
    match ctx z with
    | none => z
    | some (job, q, resume) =>
      let (s, reply) := step z job (states job) q
      plug step ctx n (resume reply) (put states job s)

variable {Z : Type}

def concreteJobs (auth : Z → Nat → Receipt → Bool)
    (curve : Nat → Nat → Nat) (limit : Nat → Nat) (z : Z) (j : Nat) :=
  realStep (auth z j) (curve j) (limit j)

def simulatedJobs (auth : Z → Nat → Receipt → Bool)
    (curve : Nat → Nat → Nat) (limit : Nat → Nat) (z : Z) (j : Nat)
    (state : Ideal × Real) (q : Request) : (Ideal × Real) × Reply :=
  let out := idealStep (auth z j) (curve j) (limit j) state.1 q
  let view := simulate (curve j) state.2 q out.2
  ((out.1, view.1), view.2)

/-- Perfect context substitution with arbitrary adaptive job selection.
This quantifies over the entire output state, hence also over every
Boolean observation of that state. -/
theorem interleaved (auth : Z → Nat → Receipt → Bool) (curve : Nat → Nat → Nat)
    (limit : Nat → Nat) (mon : ∀ j, MonotonePrice (curve j))
    (ctx : Context Z) (fuel : Nat) (z : Z) :
    plug (concreteJobs auth curve limit) ctx fuel z (fun _ => init) =
    plug (simulatedJobs auth curve limit) ctx fuel z (fun _ => (start, init)) := by
  suffices ∀ (n : Nat) (z : Z) (x : Nat → Real) (y : Nat → Ideal × Real),
      (∀ i, Rel (x i) (y i).1 ∧ x i = (y i).2) →
      plug (concreteJobs auth curve limit) ctx n z x =
      plug (simulatedJobs auth curve limit) ctx n z y from
    this fuel z _ _ (fun _ => ⟨initial, rfl⟩)
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro z x y h
    rw [plug, plug]
    cases ctx z with
    | none => rfl
    | some t =>
      obtain ⟨j, q, resume⟩ := t
      obtain ⟨sim, next⟩ := one_step (auth z j) (curve j) (limit j) (mon j) (h j).1 q
      simp only [concreteJobs, simulatedJobs, ← (h j).2, ← sim]
      apply ih
      intro i
      by_cases same : i = j
      · subst i
        simp only [put, ↓reduceIte]
        exact ⟨next, True.intro⟩
      · simpa only [put, same, ↓reduceIte] using h i

end Dreggference.RowService.Simulation
