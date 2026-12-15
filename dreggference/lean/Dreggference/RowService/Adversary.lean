-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.RowService.Quotes
import Dreggference.RowService.Handoff

/-!
# Cash safety under arbitrary scheduling

Quote selection screens a forecast. It cannot force that frequency of
wins. The alternative below moves cost coverage before dispatch. A funded
admission spends an irrevocable, authorized advance even if a transaction
fails or the environment immediately stops. That transfers risk to the
underwriter. A finite funding budget may run out. One in-flight attempt
per operator, arbitrarily many operators, fresh global ticket numbers.

All amounts are natural lamports. Caps must include every nonrecoverable
cost, priority bids, failed transactions and prepaid authorization costs,
plus any capital that cannot safely be counted as returned on stopping.
Execution conservatively books the entire corresponding cap. A real
implementation must enforce these upper bounds *before* risking funds.
The model assumes authenticated admissions and final transfers. It proves
no real/ideal simulation, delivery, fairness, cryptography or chain progress.
-/
namespace Dreggference.RowService.Adversary

set_option autoImplicit false
open Quotes

/-- Forecast winner, then 28 paid cranks and one failed closing transaction.
The competing signer gets the entire closer component. -/
theorem selected_loss :
    choose ordinary [discount, premium, demo] = some demo ∧
    finishCovers ordinary demo ∧
    Handoff.net (Handoff.currentPayment demo.closerShare 1 0) (28 * 5000 + 5000) =
      -145000 := by unfold finishCovers; decide

/-- A scheduler can repeat the loss on fresh jobs if the operator keeps
accepting that forecast. This requires continued funding of the attempts. -/
theorem unbounded_loss (bound : Nat) :
    ∃ attempts : Nat, choose ordinary [demo] = some demo ∧
      Handoff.net (attempts * Handoff.currentPayment demo.closerShare 1 0)
        (attempts * ordinary.lost) < -(bound : Int) := by
  refine ⟨bound + 1, by decide, ?_⟩
  change Handoff.net ((bound + 1) * 0) ((bound + 1) * 145000) < _
  simp only [Handoff.net, Nat.mul_zero, Int.natCast_mul,
    Int.natCast_add, Int.cast_ofNat_Int]
  omega

structure Terms where
  fee : Nat
  onSuccess : Nat
  onFailure : Nat
  margin : Nat
  advance : Nat
  deriving Repr, DecidableEq

inductive Outcome where
  | success
  | failed
  deriving Repr, DecidableEq

def Terms.charge (t : Terms) (o : Outcome) : Nat :=
  t.fee + match o with
  | .success => t.onSuccess
  | .failed => t.onFailure

def Terms.cap (t : Terms) := t.fee + max t.onSuccess t.onFailure

theorem charge_le_cap (t : Terms) (o : Outcome) : t.charge o ≤ t.cap := by
  cases o <;> simp [Terms.charge, Terms.cap] <;> omega

structure Account where
  received : Nat
  costs : Nat
  margin : Nat
  pending : Option (Nat × Terms)
  deriving Repr, DecidableEq

def Account.exposure (a : Account) : Nat :=
  match a.pending with
  | none => 0
  | some (_, t) => t.cap

def Account.covered (a : Account) (risk : Nat) : Prop :=
  a.costs + a.exposure + a.margin ≤ a.received + risk

/-- Exact minimum advance for admission with no other pending ticket.
Existing surplus can be reused, and only explicit risk can be drawn down. -/
def required (a : Account) (risk : Nat) (t : Terms) : Nat :=
  (a.costs + t.cap + a.margin + t.margin) - (a.received + risk)

def book (a : Account) (serial : Nat) (t : Terms) : Account :=
  ⟨a.received + t.advance, a.costs, a.margin + t.margin, some (serial,t)⟩

theorem admission_iff (a : Account) (risk serial : Nat) (t : Terms) :
    (book a serial t).covered risk ↔ required a risk t ≤ t.advance := by
  simp only [Account.covered, Account.exposure, book, required]
  omega

structure State where
  next : Nat
  paid : Nat
  account : Nat → Account

def start : State := ⟨0, 0, fun _ => ⟨0,0,0,none⟩⟩

structure Policy where
  budget : Nat
  risk : Nat → Nat
  approve : Nat → Nat → Terms → Bool

inductive Event where
  | issue (actor serial : Nat) (terms : Terms)
  | finish (actor serial : Nat) (outcome : Outcome)
  | idle
  deriving Repr

def update (s : State) (i : Nat) (a : Account) : State :=
  {s with account := fun j => if j = i then a else s.account j}

/-- Refused requests are local no-ops, prior to submitting anything
chargeable. Failed transactions following an admission still pay fees. -/
def step (p : Policy) (s : State) : Event → State
  | .idle => s
  | .issue i serial t =>
    let a := s.account i
    if p.approve i serial t && serial == s.next && a.pending.isNone &&
        decide (s.paid + t.advance ≤ p.budget) &&
        decide (required a (p.risk i) t ≤ t.advance) then
      {update s i (book a serial t) with next := s.next + 1, paid := s.paid + t.advance}
    else s
  | .finish i serial o =>
    let a := s.account i
    match a.pending with
    | none => s
    | some (n,t) =>
      if serial = n then
        update s i {a with costs := a.costs + t.charge o, pending := none}
      else s

def Safe (p : Policy) (s : State) : Prop :=
  s.paid ≤ p.budget ∧ ∀ i, (s.account i).covered (p.risk i)

theorem start_safe (p : Policy) : Safe p start := by
  simp [Safe, start, Account.covered, Account.exposure]

theorem step_safe {p : Policy} {s : State} (h : Safe p s) (e : Event) :
    Safe p (step p s e) := by
  cases e with
  | idle => exact h
  | issue i serial t =>
    simp only [step, Bool.and_eq_true, decide_eq_true_eq]
    split
    · rename_i enabled
      refine ⟨enabled.1.2, ?_⟩
      intro j
      by_cases eq : j = i
      · subst j
        simpa only [update, ite_true] using
          (admission_iff (s.account i) (p.risk i) serial t).mpr enabled.2
      · simpa [update, eq] using h.2 j
    · exact h
  | finish i serial o =>
    simp only [step]
    split
    · exact h
    · rename_i n t pending
      split
      · refine ⟨h.1, ?_⟩
        intro j
        by_cases eq : j = i
        · subst j
          have hi := h.2 i
          have := charge_le_cap t o
          simp [update, Account.covered, Account.exposure, pending] at hi ⊢
          omega
        · simpa [update, eq] using h.2 j
      · exact h

/-- Every choice can depend on the entire visible state. Randomness
and any private adversary state can be fixed to a realized event path. -/
def play (p : Policy) (env : Nat → State → Event) : Nat → State
  | 0 => start
  | n + 1 => let s := play p env n; step p s (env n s)

theorem adaptive_safety (p : Policy) (env : Nat → State → Event) (n : Nat) :
    Safe p (play p env n) := by
  induction n with
  | zero => exact start_safe p
  | succ n ih => exact step_safe ih _

/-- Even if stopped between grant and finish, an operator who takes
zero risk covers all its sunk costs, outstanding liability and margin. -/
theorem zero_risk_nonloss (p : Policy) (env : Nat → State → Event) (i n : Nat)
    (hr : p.risk i = 0) :
    let a := (play p env n).account i
    a.costs + a.exposure + a.margin ≤ a.received := by
  simpa [Account.covered, hr] using (adaptive_safety p env n).2 i

def receipts (s : State) (actors : List Nat) :=
  (actors.map fun i => (s.account i).received).sum

private theorem receipts_update (s : State) (i : Nat) (a : Account) (amount : Nat)
    (eq : a.received = (s.account i).received + amount)
    (ids : List Nat) (unique : ids.Nodup) :
    receipts (update s i a) ids =
    receipts s ids + if i ∈ ids then amount else 0 := by
  induction ids with
  | nil => simp [receipts]
  | cons j js ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    have recStep := ih rest
    simp only [receipts, List.map_cons, List.sum_cons] at recStep ⊢
    rw [recStep]
    by_cases who : i = j
    · subst j
      simp [update, eq, fresh, Nat.add_right_comm]
    · simp [update, who, Ne.symm who, Nat.add_assoc]

private theorem receipts_step (s : State) (p : Policy) (ids : List Nat)
    (unique : ids.Nodup) (h : receipts s ids ≤ s.paid) (e : Event) :
    receipts (step p s e) ids ≤ (step p s e).paid := by
  cases e with
  | idle => exact h
  | issue i n t =>
    simp only [step]
    split
    · change receipts (update s i (book (s.account i) n t)) ids ≤ s.paid + t.advance
      rw [receipts_update _ _ _ t.advance rfl ids unique]
      split <;> omega
    · exact h
  | finish i n o =>
    simp only [step]
    split
    · exact h
    · split
      · rename_i k t hpen eq
        rw [receipts_update s i {s.account i with costs := (s.account i).costs + t.charge o, pending := none} 0 rfl ids unique]
        simpa [update] using h
      · exact h

/-- A single budget backs all payees even if the environment changes
identities at every step. In particular, per-actor guarantees do not
silently count the same advance multiple times. -/
theorem prefix_backing (p : Policy) (env : Nat → State → Event) (n : Nat)
    (ids : List Nat) (unique : ids.Nodup) :
    receipts (play p env n) ids ≤ (play p env n).paid ∧ (play p env n).paid ≤ p.budget := by
  refine ⟨?_, (adaptive_safety p env n).1⟩
  induction n with
  | zero =>
    simp only [play]
    induction ids with
    | nil => exact Nat.le_refl _
    | cons i is ih =>
      have tail := ih (List.nodup_cons.mp unique).2
      simpa [receipts, start] using tail
  | succ n ih => exact receipts_step _ p ids unique ih _

/-- A finite wallet can reject unfunded work even after a failed packet
has consumed real network fees. It cannot sustain unlimited paid failures. -/
def fixture : Policy := ⟨11000, fun _ => 0, fun _ _ _ => true⟩
def packet : Terms := ⟨5000,0,0,500,5500⟩

def switchTrace : Nat → State → Event
  | 0, _ => .issue 0 0 packet
  | 1, _ => .issue 1 1 packet
  | 2, _ => .finish 0 0 .failed
  | 3, _ => .finish 0 0 .failed
  | 4, _ => .finish 1 1 .success
  | _, s => .issue 2 s.next packet

theorem fixture_stop :
    (play fixture switchTrace 2).paid = 11000 ∧
    ((play fixture switchTrace 2).account 0).exposure = 5000 ∧
    ((play fixture switchTrace 4).account 0).costs = 5000 ∧
    ((play fixture switchTrace 6).account 1).margin = 500 ∧
    ((play fixture switchTrace 6).account 2).pending = none := by decide


/-- Cash observation only. For every simulator tape, an idealization
requiring pathwise nonloss for the visible service operator fails to
reproduce the selected losing close. This assumes the losing schedule
is feasible and operator cash is observable. No network model here. -/
def lossBit (cash : Int) : Bool := decide (cash < 0)

theorem nonloss_distinguished {Tape : Type} (idealCash : Tape → Int)
    (safe : ∀ tape, 0 ≤ idealCash tape) (tape : Tape) :
    lossBit (Handoff.net (Handoff.currentPayment demo.closerShare 1 0)
      (28 * 5000 + 5000)) ≠ lossBit (idealCash tape) := by
  rw [selected_loss.2.2]
  have hz := safe tape
  simp [lossBit, Int.not_lt.mpr hz]

/-- A fee-paying first dispatch without coverage must be refused, even
when an environment promises a large terminal transfer. -/
theorem unfunded_refusal (p : Policy) (i : Nat) (t : Terms) (safe : p.risk i = 0)
    (insufficient : t.advance < t.fee) :
    step p start (.issue i 0 t) = start := by
  have bad : ¬ required (start.account i) (p.risk i) t ≤ t.advance := by
    simp only [required, start, safe, Terms.cap]
    omega
  simp [step, bad]

/-- Even one zero-risk actor cannot be made to burn more than the
wallet has authorized. Consequently unbounded real operating cost and
a finite budget cannot coexist under a pathwise nonloss guarantee. -/
theorem finite_work (p : Policy) (env : Nat → State → Event) (i n : Nat)
    (hr : p.risk i = 0) :
    ((play p env n).account i).costs ≤ p.budget := by
  have worker := zero_risk_nonloss p env i n hr
  have funded := prefix_backing p env n [i] (by simp)
  simp only [receipts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at funded
  omega

/-- A universal strict-profit promise fails against an environment
that never authorizes work. A positive margin needs funded admission. -/
theorem idle_zero (p : Policy) (i n : Nat) :
    let a := (play p (fun _ _ => .idle) n).account i
    Handoff.net a.received a.costs = 0 := by
  have unchanged : play p (fun _ _ => .idle) n = start := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  simp [unchanged, start, Handoff.net]

/-- Conditional strict earnings are possible. Once a positive margin
is paid to a zero-risk actor, even the worst covered pending charge
leaves positive net cash. -/
theorem positive_margin (p : Policy) (env : Nat → State → Event) (i n : Nat)
    (hr : p.risk i = 0) (earned : 0 < ((play p env n).account i).margin) :
    let a := (play p env n).account i
    0 < Handoff.net a.received (a.costs + a.exposure) := by
  have bound := zero_risk_nonloss p env i n hr
  simp only [Handoff.net]
  omega

end Dreggference.RowService.Adversary
