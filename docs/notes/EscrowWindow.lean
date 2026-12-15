import Std

/-!
Run `lean docs/notes/EscrowWindow.lean` from the workshop root.

The lifecycle and clock guards of InterchainSettlementVerifier in
dreggference/crates/dreggference-wire/src/interchain.rs, for a single funded
intent. The origin host serializes calls, and any previous payout of this
intent is reflected in the state. In particular neither open nor pending has
a local filled_on_target entry. A fill event stands for an otherwise valid,
authenticated destination claim with a fresh nonce. The timestamp is the
destination stamp. Request and finalize timestamps come from the origin.

This models checked u64 deadline sums in Nat. Expiry and grace are assumed to
come from u64 fields. No claim here about authenticating outbox roots, clock
synchronization, host rollback, network delivery or Rust extraction.
-/
namespace EscrowWindow

def maxTime : Nat := 2^64 - 1

structure Terms where
  expiry : Nat
  grace : Nat

/-- Time checks for an otherwise valid fresh request to fund an intent. -/
def canFund (t : Terms) (origin : Nat) : Bool :=
  decide (origin < t.expiry ∧ t.expiry + 2 * t.grace + 2 ≤ maxTime)

inductive State where
  | openEscrow
  | pending (requested deadline : Nat)
  | paidSolver
  | refundedMaker
  deriving DecidableEq, Repr

inductive Event where
  | request (origin : Nat)
  | finalize (origin : Nat)
  | fill (destination : Nat) (creditSucceeded : Bool)
  deriving Repr

open State Event

/-- A rejected call leaves the local escrow intact. The request bound implies
expiry + grace, now + grace and the first finalization time fit. -/
def step (t : Terms) : State → Event → Option State
  | openEscrow, request now =>
    if t.expiry + t.grace < now ∧ now + t.grace + 1 ≤ maxTime then
      some (pending now (now + t.grace)) else none
  | pending _ deadline, finalize now =>
    if deadline < now ∧ now ≤ maxTime then some refundedMaker else none
  | openEscrow, fill stamp true
  | pending _ _, fill stamp true =>
    if stamp ≤ t.expiry then some paidSolver else none
  | _, _ => none

def applyEvent (t : Terms) (s : State) (e : Event) : State :=
  (step t s e).getD s

variable {t : Terms} {r d now stamp : Nat}

theorem request_exact :
    step t openEscrow (.request r) = some (.pending r d) ↔
      t.expiry + t.grace < r ∧ d = r + t.grace ∧ d < maxTime := by
  simp only [step]
  split <;> simp <;> omega

theorem no_reset : step t (.pending r d) (.request now) = none := rfl

theorem finalize_exact :
    step t (.pending r d) (.finalize now) = some refundedMaker ↔
      d < now ∧ now ≤ maxTime := by
  simp [step]

theorem challenge_inclusive (h : now ≤ d) :
    step t (.pending r d) (.finalize now) = none := by
  simp [step, Nat.not_lt.mpr h]

theorem stamp_exact :
    step t (.pending r d) (.fill stamp true) = some paidSolver ↔
      stamp ≤ t.expiry := by
  simp [step]

theorem credit_failure_preserves (s : State) :
    applyEvent t s (.fill stamp false) = s := by
  cases s <;> rfl

/-- Arbitrarily many rejected calls or retries cannot reopen a paid intent. -/
theorem terminal (s : State) (h : s = paidSolver ∨ s = refundedMaker)
    (es : List Event) : es.foldl (applyEvent t) s = s := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have keep : applyEvent t s e = s := by rcases h with rfl | rfl <;> rfl
    rw [List.foldl_cons, keep, ih]

/-- For a pending escrow the authenticated deadline suffices in place of
the original request time. This projection forgets audit information only,
not the intent, payee or proof material needed to authorize a host effect. -/
def forgetRequest : State → State
  | pending _ deadline => pending 0 deadline
  | s => s

theorem same_decision (s : State) (e : Event) :
    step t (forgetRequest s) e = step t s e := by
  cases e with
  | fill _ ok => cases s <;> cases ok <;> rfl
  | request _ | finalize _ => cases s <;> rfl

theorem same_future (s : State) (events : List Event) :
    forgetRequest (events.foldl (applyEvent t) (forgetRequest s)) =
      forgetRequest (events.foldl (applyEvent t) s) := by
  induction events generalizing s with
  | nil => cases s <;> rfl
  | cons e es ih =>
    simp only [List.foldl_cons, applyEvent, same_decision]
    cases step t s e with
    | none => exact ih s
    | some _ => rfl

/-- Deadline formation alone would not ensure a representable successor. -/
theorem pending_recovery :
    (∃ now, step t (.pending r d) (.finalize now) = some refundedMaker) ↔ d < maxTime := by
  simp only [finalize_exact]
  constructor
  · rintro ⟨now, h⟩
    omega
  · intro h
    exact ⟨d + 1, by omega⟩

theorem accepted_request_can_finalize (accepted :
    step t openEscrow (.request r) = some (.pending r d)) :
    step t (.pending r d) (.finalize (d + 1)) = some refundedMaker := by
  have h := request_exact.mp accepted
  apply finalize_exact.mpr
  omega

/-- The two strict comparisons cost two ticks, even with zero grace.
The exact criterion includes overflow and the last representable deadline.
This is feasibility in the absence of a competing fill, not a delivery bound. -/
theorem recovery_horizon :
    (∃ r d now, step t openEscrow (.request r) = some (.pending r d) ∧
      step t (.pending r d) (.finalize now) = some refundedMaker) ↔
    t.expiry + 2 * t.grace + 2 ≤ maxTime := by
  simp only [request_exact, finalize_exact]
  constructor
  · rintro ⟨r, d, now, hr, hn⟩
    omega
  · intro h
    refine ⟨t.expiry + t.grace + 1, t.expiry + 2 * t.grace + 1,
      t.expiry + 2 * t.grace + 2, ?_⟩
    omega

/-- With a fresh intent, the origin time test rejects precisely expired
orders and those without any representable uncontested refund schedule. -/
theorem admission_exact (origin : Nat) :
    canFund t origin = true ↔
      origin < t.expiry ∧ ∃ r d now,
        step t openEscrow (.request r) = some (.pending r d) ∧
        step t (.pending r d) (.finalize now) = some refundedMaker := by
  simp only [recovery_horizon, canFund, decide_eq_true_eq]

/-- After the window either call can win if applied first. The origin time
enables maker finalization but never invalidates a timely destination stamp. -/
theorem first_success_wins (due : d < now ∧ now ≤ maxTime) (timely : stamp ≤ t.expiry)
    (rest : List Event) :
    (fill stamp true :: finalize now :: rest).foldl (applyEvent t) (pending r d) =
      paidSolver ∧
    (finalize now :: fill stamp true :: rest).foldl (applyEvent t) (pending r d) =
      refundedMaker := by
  have f : applyEvent t (pending r d) (fill stamp true) = paidSolver := by
    simp [applyEvent, stamp_exact.mpr timely]
  have m : applyEvent t (pending r d) (finalize now) = refundedMaker := by
    simp [applyEvent, finalize_exact.mpr due]
  constructor
  · rw [List.foldl_cons, f]
    exact terminal _ (.inl rfl) _
  · rw [List.foldl_cons, m]
    exact terminal _ (.inr rfl) _

private def demo : Terms := ⟨100, 10⟩
example : step demo openEscrow (.request 110) = none := by decide
example : step demo openEscrow (.request 111) = some (.pending 111 121) := by decide
example : step demo (.pending 111 121) (.request 120) = none := by decide
example : step demo (.pending 111 121) (.finalize 121) = none := by decide
example : step demo (.pending 111 121) (.finalize 122) = some refundedMaker := by decide
example : step demo (.pending 111 121) (.fill 100 true) = some paidSolver := by decide
example : step demo (.pending 111 121) (.fill 101 true) = none := by decide

private def last : Terms := ⟨maxTime - 22, 10⟩
example : canFund last 0 = true := by decide
example : canFund ⟨maxTime - 21, 10⟩ 0 = false := by decide
example : step last openEscrow (.request (maxTime - 11)) =
    some (.pending (maxTime - 11) (maxTime - 1)) := by decide
example : step last openEscrow (.request (maxTime - 10)) = none := by decide
example : step last (.pending (maxTime - 11) (maxTime - 1)) (.finalize maxTime) =
    some refundedMaker := by decide
example : canFund ⟨maxTime - 2, 0⟩ 0 = true := by decide
example : canFund ⟨maxTime - 1, 0⟩ 0 = false := by decide

end EscrowWindow
