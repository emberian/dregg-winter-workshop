-- SPDX-License-Identifier: AGPL-3.0-or-later
import Std

/-!
One-job accounting projection of scripts/RowJudge.sol.in. This module
assumes each requested link has a unique index, the judge checks adjacent
digests correctly and successful transfers are final. It proves arithmetic
and scheduling properties of this model, not Solidity refinement or UC.
-/
namespace Dreggference.Evm.RowDispute
set_option autoImplicit false

-- All cash amounts below use wei. Oracle work and capital are distinct.
structure Price where
  fee : Nat
  risk : Nat
  edge : Nat

def fixture : Price := ⟨10^15, 20*10^15, 20*10^15⟩

structure Book where
  asked : Nat
  answered : Nat
  outstanding : Nat
  paid : Nat
  claimable : Nat
  deriving Repr

def Book.Valid (p : Price) (s : Book) :=
  s.asked = s.answered + s.outstanding ∧ s.asked ≤ 9 ∧
  s.paid + s.claimable = s.answered * p.edge

inductive Event where
  | request
  | answer
  | collect
  | wait
  deriving Repr

def step (p : Price) (s : Book) : Event → Book
  | .request => if s.asked < 9 then
      {s with asked := s.asked+1, outstanding := s.outstanding+1} else s
  | .answer => if 0 < s.outstanding then
      {s with answered := s.answered+1, outstanding := s.outstanding-1, claimable := s.claimable+p.edge} else s
  | .collect => {s with paid := s.paid+s.claimable, claimable := 0}
  | .wait => s

theorem step_valid {p : Price} {s : Book} (h : s.Valid p) (e : Event) :
    (step p s e).Valid p := by
  obtain ⟨a,b,c⟩ := h
  cases e with
  | request => by_cases h : s.asked < 9 <;> simp [step, h, Book.Valid] <;> omega
  | answer => by_cases h : 0 < s.outstanding <;> simp [step, h, Book.Valid, Nat.add_mul] <;> omega
  | collect => simp [step, Book.Valid] <;> omega
  | wait => exact ⟨a,b,c⟩

-- The environment sees every prefix and may stop at any prefix.
def run (p : Price) (env : Nat → Book → Event) : Nat → Book
  | 0 => ⟨0,0,0,0,0⟩
  | n+1 => let s := run p env n; step p s (env n s)

theorem all_prefixes (p : Price) (env : Nat → Book → Event) (n : Nat) :
    (run p env n).Valid p := by
  induction n with
  | zero => simp [run,Book.Valid]
  | succ n ih => exact step_valid ih _

theorem funded {p : Price} {s : Book} (h : s.Valid p) :
    p.fee + p.risk + s.asked*p.edge =
      s.paid + s.claimable + (p.fee + p.risk + s.outstanding*p.edge) := by
  rw [h.1, Nat.add_mul, h.2.2]
  omega

theorem earned_never_lost (p : Price) (s : Book) (e : Event) :
    s.paid+s.claimable ≤ (step p s e).paid+(step p s e).claimable := by
  cases e with
  | answer => by_cases h : 0 < s.outstanding <;> simp [step,h] <;> omega
  | request => by_cases h : s.asked < 9 <;> simp [step,h]
  | collect | wait => simp [step]

-- A payment promise conditional on successful delivery is not cash at
-- admission. Until paid, an unanswered transaction requires risk backing.
structure Exposure where
  paid : Nat
  sunk : Nat
  reserved : Nat
  deriving Repr

def Exposure.Safe (s : Exposure) (cap : Nat) := s.sunk+s.reserved ≤ s.paid+cap

def reserve (s : Exposure) (cap fee : Nat) : Exposure :=
  if s.sunk+s.reserved+fee ≤ s.paid+cap then {s with reserved:=s.reserved+fee} else s

def complete (s : Exposure) (limit used receipts : Nat) : Exposure :=
  if used ≤ limit ∧ limit ≤ s.reserved then
    ⟨s.paid+receipts,s.sunk+used,s.reserved-limit⟩ else s

theorem reserve_safe {s : Exposure} {cap : Nat} (h : s.Safe cap) (fee : Nat) :
    (reserve s cap fee).Safe cap := by
  unfold Exposure.Safe at *
  unfold reserve
  split
  · dsimp; omega
  · exact h

theorem complete_safe {s : Exposure} {cap : Nat} (h : s.Safe cap) (limit used receipts : Nat) :
    (complete s limit used receipts).Safe cap := by
  unfold Exposure.Safe at *
  unfold complete
  split
  · dsimp; omega
  · exact h

inductive CashEvent where
  | bid (gasLimit priceCap : Nat)
  | receipt (reserved actual paid : Nat)
  | idle

def cashStep (cap : Nat) (s : Exposure) : CashEvent → Exposure
  | .bid units price => reserve s cap (units*price)
  | .receipt held used paid => complete s held used paid
  | .idle => s

def cashRun (cap : Nat) (env : Nat → Exposure → CashEvent) : Nat → Exposure
  | 0 => ⟨0,0,0⟩
  | k+1 => let s := cashRun cap env k; cashStep cap s (env k s)

theorem adaptive_exposure (cap : Nat) (env : Nat → Exposure → CashEvent) (k : Nat) :
    (cashRun cap env k).Safe cap := by
  induction k with
  | zero => simp [cashRun, Exposure.Safe]
  | succ k ih =>
    rw [cashRun]
    dsimp only
    cases env k (cashRun cap env k) with
    | bid units price => exact reserve_safe ih _
    | receipt held used paid => exact complete_safe ih _ _ _
    | idle => exact ih

theorem zero_risk_refuses_unbacked (units price : Nat) (pos : 0 < units*price) :
    cashStep 0 ⟨0,0,0⟩ (.bid units price) = ⟨0,0,0⟩ := by
  simp [cashStep, reserve, Nat.ne_of_gt pos]

-- Independence of the checking incentive. A checker who receives the
-- same retainer either way and never observes an error saves the cost
-- by skipping. More generally deviation is deterred exactly when expected
-- penalty plus reward covers work (probabilities scaled by a denominator).
theorem incentive_iff (retainer work chance denominator reward penalty : Nat) :
    denominator*retainer + denominator*work ≤
      denominator*retainer + chance*reward + chance*penalty ↔
      denominator*work ≤ chance*(reward+penalty) := by
  rw [Nat.mul_add]
  omega

theorem no_free_check (retainer work : Nat) (h : 0 < work) :
    ¬ retainer+work ≤ retainer := by omega

-- For any three predicates on nine links: if some invalid link is asked
-- whenever one exists, every answered link is valid and every asked link
-- is answered, then every link is valid. Monitor and judge are premises.
theorem one_contest {valid asked answered : Fin 9 → Prop}
    (watch : (∃ i, ¬valid i) → ∃ j, ¬valid j ∧ asked j)
    (judge : ∀ i, answered i → valid i)
    (close : ∀ i, asked i → answered i) : ∀ i, valid i := by
  intro i
  apply Classical.byContradiction
  intro bad
  obtain ⟨j, hj, requested⟩ := watch ⟨i,bad⟩
  exact hj (judge j (close j requested))

-- A stronger coverage assumption is convenient for per-link schedules.
def SafeClose (valid asked answered : Fin 9 → Prop) :=
  (∀ i, ¬valid i → asked i) ∧ (∀ i, answered i → valid i) ∧
  (∀ i, asked i → answered i)

theorem closed_links {valid asked answered : Fin 9 → Prop}
    (h : SafeClose valid asked answered) : ∀ i, valid i := by
  intro i
  apply Classical.byContradiction
  intro hn
  exact hn (h.2.1 i (h.2.2 i (h.1 i hn)))

-- A task enabled at every instant and served for ever after the
-- cutoff satisfies even recurrent-service obligations. Every admissible
-- block for the unique challenge is nevertheless missed.
def FairService (serves : Nat → Prop) := ∀ now, ∃ later ≥ now, serves later

theorem always_served_too_late (deadline : Nat) :
    ∃ serves : Nat → Prop, FairService serves ∧ ∀ k ≤ deadline, ¬ serves k := by
  refine ⟨fun k => deadline < k, ?_, ?_⟩
  · intro now
    exact ⟨now+deadline+1,by omega,by dsimp; omega⟩
  · intro k h; exact Nat.not_lt.mpr h

-- A bound on each inclusion suffices for a serial service schedule.
-- Here the timer starts at the end of the observation window.
theorem serial_budget {gaps : List Nat} {cap window : Nat}
    (bounded : ∀ g ∈ gaps, g ≤ cap) (count : gaps.length ≤ 9)
    (fund : 9*cap ≤ window) : gaps.sum ≤ window := by
  have aux : ∀ xs : List Nat, (∀ x ∈ xs, x ≤ cap) → xs.sum ≤ xs.length*cap := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      intro h
      have ha := h a (by simp)
      have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  exact Nat.le_trans (aux gaps bounded) (Nat.le_trans (Nat.mul_le_mul_right cap count) fund)

theorem bounded_response {detect enqueue land window : Nat}
    (bound : detect+enqueue+land ≤ window) (t : Nat) :
    t+detect+enqueue+land ≤ t+window := by omega

-- Each challenge has an independently prepaid answer. Gas above the
-- cap, lost races, rejected attempts and operational costs need new cover.
theorem funded_response {gas price overhead : Nat}
    (hg : gas ≤ 16777216) (hp : price ≤ 10^9) (ho : overhead ≤ 3222784*10^9) :
    gas*price+overhead ≤ fixture.edge := by
  have := Nat.mul_le_mul hg hp
  unfold fixture
  simp only
  omega

-- For this price and at most nine independently bonded answers,
-- the operator can afford the stated bounds even under full load.
-- This is a conditional net result. It assumes the operator earns and
-- can redeem the credits, wins submission, and gets the risk stake back.
def totalCeiling (n : Nat) : Nat := 400000 * 10^9 + n * (16777216 * 10^9)

theorem operator_cushion (n : Nat) :
    totalCeiling n + (600000+n*3222784)*10^9 =
      fixture.fee + n*fixture.edge := by
  simp only [totalCeiling, fixture, Nat.add_mul, Nat.mul_assoc]
  omega

theorem bounded_nine (wait : Nat) (gaps : List Nat) (size : gaps.length ≤ 9)
    (h : ∀ x ∈ gaps, x ≤ 7) (hand : wait ≤ 1) :
    wait + gaps.sum ≤ 64 := by
  have d : gaps.sum ≤ 63 := serial_budget h size (by decide)
  omega

-- Each wrong edge can be challenged separately. If detection and
-- inclusion meet the observation deadline, success implies the order
-- is a valid chain, subject to the two given semantic assumptions.
theorem scheduled_close {valid asked answered : Fin 9 → Prop}
    (detect queue inclusion : Fin 9 → Nat)
    (bounded : ∀ i, detect i + queue i + inclusion i ≤ 12)
    (monitor : ∀ i, ¬valid i → detect i + queue i + inclusion i ≤ 12 → asked i)
    (judge : ∀ i, answered i → valid i) (finish : ∀ i, asked i → answered i) :
    ∀ i, valid i :=
  closed_links (asked := asked) (answered := answered)
    ⟨fun i bad => monitor i bad (bounded i), judge, finish⟩

-- The model deliberately exhibits a run where the watcher is absent.
-- No number of honest responses can repair an undisputed false edge.
theorem missed_challenge :
    ∃ valid asked answered : Fin 9 → Prop,
      (∀ i, answered i → valid i) ∧ (∀ i, asked i → answered i) ∧
      ¬ (∀ i, valid i) := by
  refine ⟨fun i => i ≠ 0, fun _ => False, fun _ => False, ?_, ?_, ?_⟩
  · intro i h; exact False.elim h
  · exact fun _ h => h
  · intro h; exact h 0 rfl

-- Aggregate cash received over the entire job, including early claims.
-- All challengers are one party in the executable differential.
def payouts (p : Price) (s : Book) : Nat × Nat × Nat :=
  let earned := s.paid + s.claimable
  let n := s.outstanding
  if n = 0 then (0,earned + p.fee + p.risk,0)
  else (p.fee+p.risk,earned,n*p.edge)

-- On timeout the challengers recover exactly the principal outstanding.
-- The customer, a distinct role, gets the service indemnity.
theorem timeout_balanced {p : Price} {s : Book} (h : 0 < s.outstanding) :
    payouts p s = (p.fee+p.risk, s.paid+s.claimable, s.outstanding*p.edge) := by
  simp [payouts,Nat.ne_of_gt h]

theorem payouts_conserve (p : Price) (s : Book) (h : s.Valid p) :
    (payouts p s).1 + (payouts p s).2.1 + (payouts p s).2.2 =
      p.fee+p.risk+s.asked*p.edge := by
  have f := funded h
  by_cases done : s.outstanding = 0
  · simp [payouts,done] at *
    omega
  · simp [payouts,done]
    omega

-- Only a successful contradictory evaluation earns the bond. The
-- operator column here aggregates both eligible service providers.
def refutedPayouts (p : Price) (s : Book) : Nat × Nat × Nat :=
  (p.fee, s.paid+s.claimable, s.outstanding*p.edge+p.risk)

theorem refuted_conserve (p : Price) (s : Book) (h : s.Valid p) :
    (refutedPayouts p s).1 + (refutedPayouts p s).2.1 + (refutedPayouts p s).2.2 =
      p.fee+p.risk+s.asked*p.edge := by
  have f := funded h
  simp [refutedPayouts]
  omega

-- The stand-alone challengers' loss funds every completed response.
-- No credit for causing silence. Side payments and collusion are outside this model.
theorem challenge_funds_work (p : Price) (s : Book) (h : s.Valid p) :
    (payouts p s).2.2 + s.answered*p.edge = s.asked*p.edge := by
  rw [h.1,Nat.add_mul]
  by_cases done : s.outstanding = 0 <;> simp [payouts,done,Nat.add_comm]

#print axioms refuted_conserve
#print axioms challenge_funds_work

def scenario (asked answered : Nat) : Book :=
  let initial : Book := ⟨0,0,0,0,0⟩
  let opened := (List.replicate asked Event.request).foldl (step fixture) initial
  (List.replicate answered Event.answer).foldl (step fixture) opened

#print axioms one_contest
#print axioms payouts_conserve
#print axioms operator_cushion
#print axioms scheduled_close
#print axioms missed_challenge
#print axioms adaptive_exposure
#print axioms always_served_too_late
#print axioms serial_budget
#print axioms all_prefixes
#print axioms timeout_balanced
#print axioms closed_links
#print axioms funded_response
end Dreggference.Evm.RowDispute
