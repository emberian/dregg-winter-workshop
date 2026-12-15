-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.RowService.Liveness
import Dreggference.RowService.Settlement

/-!
# Which public idealization can describe a staged payment?

This is an exact, single-stage interactive abstraction. It exposes committed
ledger effects and packet progress. It does not model the proof bytes, network,
transaction fees, admission checks outside this projection, fork choice,
side channels or cryptographic security. A proof service supplies the
validity bit. We do not infer privacy of a real proof from that assumption.

The environment and scheduler can choose their next request as arbitrary
functions of the observed history, including an external random tape.
Equivalence holds on every finite prefix, pointwise in that tape. In
particular there is no assumption that the scheduler eventually helps.
-/

namespace Dreggference.RowService.Environment
open Settlement Liveness
set_option autoImplicit false

/-- Information supplied to the simulator. The admission result includes
    matching the submitted destination to the quoted public route. -/
structure Leak where
  route : Route
  deadline : Nat
  first : Nat
  second : Nat
  amount : Nat
  approved : Bool
  deriving DecidableEq, Repr

def expose (r : Route) (p : Spend) : Leak :=
  ⟨r, p.deadline, p.first, p.second, p.amount, decide (p.verified ∧ p.destination = r)⟩

structure View where
  slot : Nat
  stage : Stage
  ledger : State
  deriving DecidableEq, Repr

/-- A successful nonfinal packet, a final packet with an optional
    distribution, or a separate distribution. A dropped packet or external
    failure is a stutter. A sweep aborts the stage after its deadline. -/
inductive Request where
  | idle
  | progress
  | finish (splitTo : Option (Route × Nat))
  | collect (route : Route) (signer : Nat)
  | sweep

structure Event where
  delay : Nat
  request : Request

def splitCalls : Option (Route × Nat) → List Call
  | none => []
  | some (q,k) => [.split q k]

/-- Concrete side uses the existing staged clock and rollback semantics. -/
def real (r : Route) (p : Spend) (v : View) (e : Event) : View :=
  let s := { v with slot := v.slot + e.delay }
  match e.request, s.stage with
  | .progress, .openStage (n+1) =>
    {s with stage := advance p.deadline s.slot (.openStage (n+1)) .packet}
  | .finish pay, .openStage 0 =>
    match execute r s.ledger (.spend s.slot p :: splitCalls pay) with
    | some t => {s with ledger := t, stage := .settled}
    | none => s
  | .collect q k, _ => {s with ledger := commit r s.ledger [.split q k]}
  | .sweep, _ => {s with stage := advance p.deadline s.slot s.stage .sweep}
  | _, _ => s

/-- Ideal public ledger. A successful release pays the *whole* pot
    at the two stated rates, rounding down each of the named shares. -/
def release (r q : Route) (k : Nat) (s : State) : Option State :=
  if q = r ∧ 0 < s.pot ∧ s.pot < 2^64 ∧ q.a + q.b < 10000 then
    let a := s.pot * q.a / 10000
    let b := s.pot * q.b / 10000
    some {s with pot := 0, capital := s.capital + a, upload := s.upload + b,
                 completion := s.completion + (s.pot - a - b), lastSigner := some k}
  else none

/-- A bare spend leaves the pot available. If a requested inline release
    fails, the whole tentative debit is discarded. -/
def settle (l : Leak) (slot : Nat) (pay : Option (Route × Nat)) (s : State) : Option State :=
  if l.approved ∧ slot < l.deadline ∧ l.first ≠ l.second ∧
      l.first ∉ s.used ∧ l.second ∉ s.used ∧ l.amount ≤ s.backing ∧
      s.pot + l.amount < 2^64 then
    let t := {s with backing := s.backing - l.amount, pot := s.pot + l.amount,
                     used := l.first :: l.second :: s.used}
    match pay with
    | none => some t
    | some (q,k) => release l.route q k t
  else none

def ideal (l : Leak) (v : View) (e : Event) : View :=
  let s := { v with slot := v.slot + e.delay }
  match e.request, s.stage with
  | .progress, .openStage (n+1) => {s with stage := .openStage n}
  | .finish pay, .openStage 0 =>
    match settle l s.slot pay s.ledger with
    | some t => {s with ledger := t, stage := .settled}
    | none => s
  | .collect q k, _ => {s with ledger := (release l.route q k s.ledger).getD s.ledger}
  | .sweep, .openStage _ => if l.deadline ≤ s.slot then {s with stage := .swept} else s
  | _, _ => s

theorem release_exact (r q : Route) (k : Nat) (s : State) :
    distribute r q k s = release r q k s := by
  by_cases h : q = r
  · subst q
    by_cases h : 0 < s.pot ∧ s.pot < 2^64 ∧ r.a + r.b < 10000
    · have ok := (Fees.accepted_iff (s := Fees.split s.pot r.a r.b)).mpr
        ⟨h.1, h.2.1, h.2.2, rfl⟩
      simp [distribute, release, ok, h, Fees.split, Fees.part_eq]
    · have bad : Fees.feeShares s.pot r.a r.b = none := by
        unfold Fees.feeShares
        rw [ite_eq_left (by omega)]
      simp [distribute, release, bad, h]
  · simp [distribute, release, h]

theorem settle_exact (r : Route) (p : Spend) (slot : Nat) (s : State)
    (pay : Option (Route × Nat)) :
    execute r s (.spend slot p :: splitCalls pay) = settle (expose r p) slot pay s := by
  simp only [execute, applyCall, debit, settle, expose, decide_eq_true_eq, and_assoc]
  split
  · cases pay with
    | none => rfl
    | some pair =>
      rcases pair with ⟨q,k⟩
      simp [splitCalls, execute, applyCall, release_exact]
  · rfl

theorem step_exact (r : Route) (p : Spend) (v : View) (e : Event) :
    real r p v e = ideal (expose r p) v e := by
  rcases e with ⟨gap, action⟩
  rcases v with ⟨slot, stage, ledger⟩
  cases action <;> cases stage <;>
    simp [real, ideal, advance, commit, settle_exact]
  case progress.openStage n => cases n <;> rfl
  case finish.openStage n => cases n <;> simp
  case sweep.openStage => unfold expose; simp only; split <;> rfl
  all_goals simp [execute, applyCall, release_exact, expose]

/-- Public transcript, latest first. A strategy can reconstruct the time
    of every request, adapt signer and order, or schedule indefinite delay.
    A tape can also carry arbitrary advice or initial private state. -/
abbrev Transcript := List (Event × View)
abbrev Strategy (Tape : Type) := Tape → View → Transcript → Event

def drive {Tape : Type} (step : View → Event → View) (z : Strategy Tape)
    (tape : Tape) : Nat → View → Transcript → Transcript
  | 0, _, log => log
  | rounds+1, v, log =>
    let e := z tape v log
    let out := step v e
    drive step z tape rounds out ((e, out) :: log)

/-- The public ideal transition is a single online simulator. It is
    chosen independently of the strategy and time horizon. The simulator
    needs the stated leakage, the initial public view and scheduled
    requests. No future actions or private proof witnesses are used. -/
theorem adaptive_transcript {Tape : Type} (r : Route) (p : Spend) (z : Strategy Tape)
    (tape : Tape) (rounds : Nat) (v : View) (log : Transcript) :
    drive (real r p) z tape rounds v log =
      drive (ideal (expose r p)) z tape rounds v log := by
  rw [show real r p = ideal (expose r p) from funext fun u => funext (step_exact r p u)]

theorem adaptive_observer {Tape Output : Type} (r : Route) (p : Spend) (z : Strategy Tape)
    (test : Tape → Transcript → Output) (tape : Tape) (rounds : Nat) (v : View) :
    test tape (drive (real r p) z tape rounds v []) =
      test tape (drive (ideal (expose r p)) z tape rounds v []) :=
  congrArg (test tape) (adaptive_transcript r p z tape rounds v [])

/-- Equal leaks suffice even when the scheduler reacts to a previous
    rollback or to a pot left by an earlier bare spend. -/
theorem leak_suffices {Tape : Type} (r q : Route) (p p' : Spend)
    (same : expose r p = expose q p') (z : Strategy Tape)
    (tape : Tape) (rounds : Nat) (v : View) :
    drive (real r p) z tape rounds v [] = drive (real q p') z tape rounds v [] := by
  rw [adaptive_transcript, adaptive_transcript q p', same]

/-! ## Distinguishing environments for stronger claims -/

def demoRoute : Route := ⟨11, 12, 200, 600⟩
def demo (amount : Nat) : Spend := ⟨1, 2, amount, demoRoute, 500, true⟩
def ready : View := ⟨499, .openStage 0, { backing := 100000000 }⟩
def bare : Event := ⟨0, .finish none⟩
def paid : Event := ⟨0, .finish (some (demoRoute, 13))⟩

/-- A user who can observe a bare debit before distribution can decide
    whether to claim the residual. -/
def collectIfFunded : Strategy Unit := fun _ v _ =>
  if 0 < v.ledger.pot then ⟨0, .collect demoRoute 42⟩ else bare

def won : Transcript → Bool
  | (_,v) :: _ => v.ledger.lastSigner == some 42
  | [] => false

/-- A functionality that always combines a bare debit with a split to
    signer 13 cannot reproduce this two-message environment. -/
def forcedAtomic (v : View) (e : Event) : View :=
  match e.request with
  | .finish none => ideal (expose demoRoute (demo 3500000)) v
      { e with request := paid.request }
  | _ => ideal (expose demoRoute (demo 3500000)) v e

theorem atomic_distinguisher :
    won (drive (real demoRoute (demo 3500000)) collectIfFunded () 2 ready []) = true ∧
    won (drive forcedAtomic collectIfFunded () 2 ready []) = false := by decide

/-- Even if the two worlds always split inline, a one-bit observation
    of the public capital payout separates two accepted amounts. -/
def recognises (v : View) : Bool := v.ledger.capital == 70000

theorem visible_fee :
    let a := real demoRoute (demo 3500000) ready paid
    let b := real demoRoute (demo 3600000) ready paid
    a.stage = .settled ∧ b.stage = .settled ∧
    recognises a = true ∧ recognises b = false := by decide

/-- Couple two experiments with identical scheduler input and identical
    simulator coins. A simulator receiving only the common settlement
    status (all other common advice can be in the tape) cannot reproduce
    this test on both inputs. The hidden amount is never sent by the
    environment through a side channel. -/
theorem blind_simulator_fails {Tape : Type} (simulate : Tape → Stage → View) (coins : Tape) :
    let a := real demoRoute (demo 3500000) ready paid
    let b := real demoRoute (demo 3600000) ready paid
    recognises (simulate coins a.stage) ≠ recognises a ∨
    recognises (simulate coins b.stage) ≠ recognises b := by
  obtain ⟨ha, hb, h₁, h₂⟩ := visible_fee
  dsimp only
  rw [ha, hb, h₁, h₂]
  cases recognises (simulate coins .settled) <;> simp

/-- Uniform hidden bit with any finite distribution on independent
    simulator tapes (repetition supplies integer weights). The real
    observer guesses twice per pair; a blind simulator can match at most
    one. This argument does not require a computational assumption. -/
def score (x y : Bool) : Nat := if x = y then 1 else 0

theorem hidden_bit_gap {Tape : Type} (simulate : Tape → Stage → View) (coins : List Tape) :
    let a := real demoRoute (demo 3500000) ready paid
    let b := real demoRoute (demo 3600000) ready paid
    (coins.map fun c => score (recognises (simulate c a.stage)) true +
                         score (recognises (simulate c b.stage)) false).sum = coins.length ∧
    (coins.map fun _ => score (recognises a) true + score (recognises b) false).sum =
      2 * coins.length := by
  obtain ⟨ha, hb, h₁, h₂⟩ := visible_fee
  dsimp only
  rw [ha, hb, h₁, h₂]
  induction coins with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih.1, ih.2]
    cases recognises (simulate c .settled) <;> simp [score] <;> omega

/-- A single delayed slot is enough to separate guaranteed completion
    from a stage that expires, even with a perfectly willing keeper. -/
theorem guaranteed_payment_fails :
    let p := demo 3500000
    let late := real demoRoute p ready {paid with delay := 1}
    let closed := real demoRoute p late ⟨0, .sweep⟩
    (real demoRoute p ready paid).stage = .settled ∧
    late.stage = .openStage 0 ∧ closed.stage = .swept ∧
    closed.ledger = ready.ledger := by decide

end Dreggference.RowService.Environment
