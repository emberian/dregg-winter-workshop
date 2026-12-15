-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Std

/-!
# Who earns the finishing share?

One ledger is scoped to one immutable job, service quote and progress schedule.
The first section models the last share of the current Solana SPLIT_FEE
instruction after the two named cuts. The remaining sections specify an
alternative for operators who do different parts of the work.

An authenticated receipt must link the operator to *executed* work in this
job. A public cursor value alone is insufficient. Recording the credit must
be atomic with admitting the interval. A relay that leaves cannot withhold
a required earlier receipt. The model accounts in lamports with natural
numbers. Earnings are cumulative entitlements. Cash payment requires funding
and a way to collect each entitlement once.
-/
namespace Dreggference.RowService.Handoff

set_option autoImplicit false

/-- The current splitter rewards the distribution signer, independent of
who advanced the proof. Here `pool` is the remainder after both named cuts. -/
def currentPayment (pool closer actor : Nat) : Nat :=
  if actor = closer then pool else 0

/-- Measure surpluses in integers so losses remain visible. -/
def net (amount cost : Nat) : Int := (amount : Int) - cost

/-- Independently of the fee size, any earlier distinct operator who
pays a positive cost and collects no other compensation loses money. -/
theorem early_loss {pool closer actor cost : Nat}
    (other : actor ≠ closer) (positive : cost > 0) :
    net (currentPayment pool closer actor) cost < 0 := by
  simp [net, currentPayment, other]
  omega

/-- Even with atomic spend and distribution, operator 0 can do the first
28 of 29 post-upload transactions and operator 1 can win the last one.
Only the latter pays for the three durable accounts in the final packet. -/
theorem closing_race :
    net (currentPayment 3220000 1 0) (28 * 5000) = -140000 ∧
    net (currentPayment 3220000 1 1) (2926080 + 5000) = 288920 := by
  decide

/-- A receipt covers steps (first,last]. Actor IDs represent entire keys. -/
structure Receipt where
  actor : Nat
  first : Nat
  last : Nat
deriving Repr, DecidableEq

structure Ledger where
  cursor : Nat
  earned : Nat → Nat

def empty : Ledger := ⟨0, fun _ => 0⟩

/-- Price is a difference of cumulative amounts, never a separately
rounded rate per receipt. -/
def price (curve : Nat → Nat) (r : Receipt) : Nat :=
  curve r.last - curve r.first

def credit (curve : Nat → Nat) (l : Ledger) (r : Receipt) : Ledger :=
  ⟨r.last, fun i => l.earned i + if i = r.actor then price curve r else 0⟩

/-- The cursor is the only admissible left endpoint. Reject gaps, replay,
empty ranges, past-end submissions and unverified certificates. -/
def accept (authorized : Receipt → Bool) (curve : Nat → Nat) (limit : Nat)
    (l : Ledger) (r : Receipt) : Option Ledger :=
  if authorized r = true ∧ r.first = l.cursor ∧ r.first < r.last ∧ r.last ≤ limit
  then some (credit curve l r) else none

def run (authorized : Receipt → Bool) (curve : Nat → Nat) (limit : Nat)
    (l : Ledger) : List Receipt → Ledger
  | [] => l
  | r :: rs => run authorized curve limit ((accept authorized curve limit l r).getD l) rs

def MonotonePrice (curve : Nat → Nat) : Prop :=
  ∀ i j : Nat, i ≤ j → curve i ≤ curve j

variable {auth : Receipt → Bool} {curve : Nat → Nat} {limit : Nat}
  {l next : Ledger} {r : Receipt}

theorem accept_spec (h : accept auth curve limit l r = some next) :
    auth r = true ∧ r.first = l.cursor ∧ r.first < r.last ∧ r.last ≤ limit ∧
    next = credit curve l r := by
  unfold accept at h
  split at h
  · rename_i guard
    exact ⟨guard.1, guard.2.1, guard.2.2.1, guard.2.2.2, (Option.some.inj h).symm⟩
  · contradiction

theorem progress (rs : List Receipt) :
    l.cursor ≤ (run auth curve limit l rs).cursor ∧
    ∀ i, l.earned i ≤ (run auth curve limit l rs).earned i := by
  induction rs generalizing l with
  | nil => simp [run]
  | cons r rs ih =>
    rw [run]
    cases h : accept auth curve limit l r with
    | none => exact ih
    | some n =>
      obtain ⟨_, first, valid, _, rfl⟩ := accept_spec h
      have t := ih (l := credit curve l r)
      exact ⟨Nat.le_trans (first ▸ Nat.le_of_lt valid) t.1,
        fun i => Nat.le_trans (Nat.le_add_right _ _) (t.2 i)⟩

/-- Once booked, the actual worker keeps its full incremental entitlement
through every subsequent handoff. -/
theorem persists (h : accept auth curve limit l r = some next) (rs : List Receipt) :
    l.earned r.actor + price curve r ≤ (run auth curve limit next rs).earned r.actor := by
  obtain ⟨_, _, _, _, rfl⟩ := accept_spec h
  simpa [credit] using
    (progress (auth := auth) (curve := curve) (limit := limit) (l := credit curve l r) rs).2 r.actor

/-- Covers an attempted replay by a different signer as well. -/
theorem no_overlap (h : accept auth curve limit l r = some next)
    (rs : List Receipt) (s : Receipt) (overlap : s.first < r.last) :
    accept auth curve limit (run auth curve limit next rs) s = none := by
  obtain ⟨_, _, _, _, rfl⟩ := accept_spec h
  have t := (progress (auth := auth) (curve := curve) (limit := limit)
    (l := credit curve l r) rs).1
  change r.last ≤ _ at t
  unfold accept
  split
  · rename_i guard
    have := guard.2.1
    omega
  · rfl

def sumAt (l : Ledger) (actors : List Nat) : Nat :=
  (actors.map l.earned).sum

private theorem sum_credit (actors : List Nat) (unique : actors.Nodup) :
    sumAt (credit curve l r) actors =
    sumAt l actors + if r.actor ∈ actors then price curve r else 0 := by
  induction actors with
  | nil => simp [sumAt]
  | cons i is ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    have t := ih rest
    simp only [sumAt, List.map_cons, List.sum_cons] at t ⊢
    rw [t]
    by_cases who : i = r.actor
    · subst i
      simp [credit, fresh, Nat.add_right_comm]
    · simp [credit, who, Ne.symm who, Nat.add_assoc]

/-- Any finite set of distinct payees is bounded by the cumulative
price at the cursor. The bound holds for arbitrarily interleaved bad
receipts and repeated offers. -/
theorem run_bound (mon : MonotonePrice curve) (actors : List Nat)
    (unique : actors.Nodup) (ready : l.cursor ≤ limit)
    (solvent : sumAt l actors ≤ curve l.cursor) (rs : List Receipt) :
    let final := run auth curve limit l rs
    final.cursor ≤ limit ∧ sumAt final actors ≤ curve final.cursor := by
  induction rs generalizing l with
  | nil => exact ⟨ready, solvent⟩
  | cons r rs ih =>
    rw [run]
    cases h : accept auth curve limit l r with
    | none => exact ih ready solvent
    | some n =>
      obtain ⟨_, first, valid, cap, rfl⟩ := accept_spec h
      apply ih cap
      change sumAt (credit curve l r) actors ≤ curve r.last
      rw [sum_credit actors unique]
      have le := mon _ _ (Nat.le_of_lt valid)
      rw [← first] at solvent
      unfold price
      split <;> omega

private theorem empty_sum (actors : List Nat) : sumAt empty actors = 0 := by
  induction actors with
  | nil => rfl
  | cons i is ih =>
    change empty.earned i + sumAt empty is = 0
    rw [ih]
    rfl

theorem no_overpay (auth : Receipt → Bool) (limit : Nat) (mon : MonotonePrice curve)
    (actors : List Nat) (unique : actors.Nodup) (rs : List Receipt) :
    sumAt (run auth curve limit empty rs) actors ≤ curve limit := by
  have t := run_bound (auth := auth) (l := empty) (limit := limit)
    mon actors unique (Nat.zero_le _) (by rw [empty_sum]; exact Nat.zero_le _) rs
  exact Nat.le_trans t.2 (mon _ _ t.1)

/-- Exact accounting when the list contains every payee. Failed offers
neither advance the cursor nor consume budget. -/
theorem run_exact (mon : MonotonePrice curve) (actors : List Nat)
    (unique : actors.Nodup) (paid : sumAt l actors = curve l.cursor)
    (rs : List Receipt) (all : ∀ r ∈ rs, r.actor ∈ actors) :
    let final := run auth curve limit l rs
    sumAt final actors = curve final.cursor := by
  induction rs generalizing l with
  | nil => exact paid
  | cons r rs ih =>
    have tail : ∀ s ∈ rs, s.actor ∈ actors :=
      fun s hs => all s (List.mem_cons_of_mem _ hs)
    rw [run]
    cases h : accept auth curve limit l r with
    | none => exact ih paid tail
    | some n =>
      obtain ⟨_, first, valid, _, rfl⟩ := accept_spec h
      apply ih _ tail
      change sumAt (credit curve l r) actors = curve r.last
      rw [sum_credit actors unique, ite_eq_left (all r (by simp)), paid, ← first, price]
      exact Nat.add_sub_of_le (mon _ _ (Nat.le_of_lt valid))

/-- Arbitrarily splitting work across identities cannot increase the
gross payment. The same equality applies to changing the handoff point. -/
theorem split_neutral (mon : MonotonePrice curve) (a b c i j : Nat)
    (ab : a ≤ b) (bc : b ≤ c) :
    price curve ⟨i, a, b⟩ + price curve ⟨j, b, c⟩ = price curve ⟨i, a, c⟩ := by
  have := mon a b ab
  have := mon b c bc
  simp only [price]
  omega

/-- The measured 29-step continuation gives an example of a cumulative
schedule. The terminal increment covers the 2,926,080 lamports of
durable state plus 3,920 of extra reward. This curve is intended for
the domain [0,29] only, enforced by the receipt limit. -/
def protocolCurve (k : Nat) : Nat :=
  10000 * k + if 29 ≤ k then 2930000 else 0

theorem protocol_monotone : MonotonePrice protocolCurve := by
  intro i j h
  unfold protocolCurve
  split <;> split <;> omega

theorem protocolBound (auth : Receipt → Bool) (actors : List Nat)
    (unique : actors.Nodup) (rs : List Receipt) :
    sumAt (run auth protocolCurve 29 empty rs) actors ≤ 3220000 :=
  no_overpay auth 29 protocol_monotone actors unique rs

theorem completed_budget (auth : Receipt → Bool) (actors : List Nat)
    (unique : actors.Nodup) (rs : List Receipt)
    (all : ∀ r ∈ rs, r.actor ∈ actors)
    (finished : (run auth protocolCurve 29 empty rs).cursor = 29) :
    sumAt (run auth protocolCurve 29 empty rs) actors = 3220000 := by
  have h := run_exact (auth := auth) (l := empty) (limit := 29)
    protocol_monotone actors unique (empty_sum actors) rs all
  dsimp only at h
  rw [finished] at h
  exact h

/-- Only the operator admitting the terminal interval funds the durable
accounts. `cost` must include retries and all other costs of this interval.
The guarantee is about incremental entitlements on accepted work, and
assumes eventual redemption. It does not price the chance of losing a race. -/
def costCeiling (r : Receipt) : Nat :=
  5000 * (r.last - r.first) + if r.last = 29 then 2926080 else 0

theorem continuation_margin (cost : Nat)
    (h : accept auth protocolCurve 29 l r = some next)
    (affordable : cost ≤ costCeiling r) (rs : List Receipt) :
    l.earned r.actor + cost + 5000 * (r.last - r.first) +
      (if r.last = 29 then 3920 else 0) ≤
      (run auth protocolCurve 29 next rs).earned r.actor := by
  have gain := persists h rs
  obtain ⟨_, _, valid, cap, _⟩ := accept_spec h
  apply Nat.le_trans _ gain
  unfold costCeiling at affordable
  unfold price protocolCurve
  split <;> split <;> split <;> split at affordable <;> omega

/-- Exact fee split for the race example. Signer 1 can finish without
being able to take signer 0's accumulated compensation. -/
theorem repaired_race :
    let l := run (fun _ => true) protocolCurve 29 empty
      [⟨0,0,28⟩, ⟨1,0,28⟩, ⟨1,28,29⟩]
    net (l.earned 0) (28 * 5000) = 140000 ∧
    net (l.earned 1) (2926080 + 5000) = 8920 := by
  decide

/-- A success-only pot cannot guarantee payment on arbitrary aborted
prefixes. This also rules out financing this example solely with the 25k
writer bond, even if it were entirely reassigned from expiry recovery. -/
theorem abandonment_shortfall :
    let l := run (fun _ => true) protocolCurve 29 empty [⟨0,0,28⟩]
    l.cursor = 28 ∧ l.earned 0 = 280000 ∧ 25000 < l.earned 0 ∧
      25000 < 28 * 5000 := by
  decide

/-- With the last credit committed atomically with funding the final
service fee, 280k separate escrow covers every unfinished prefix.
`abandonment_shortfall` witnesses attainment of this bound. -/
theorem unfinished_bound (auth : Receipt → Bool) (actors : List Nat)
    (unique : actors.Nodup) (rs : List Receipt)
    (unfinished : (run auth protocolCurve 29 empty rs).cursor < 29) :
    sumAt (run auth protocolCurve 29 empty rs) actors ≤ 280000 := by
  have h := run_bound (auth := auth) (limit := 29) (l := empty)
    protocol_monotone actors unique (Nat.zero_le _)
    (by rw [empty_sum]; exact Nat.zero_le _) rs
  have step := Nat.le_trans h.2 (protocol_monotone _ 28 (by omega))
  exact step

/-- A collector redeems against its own authenticated cumulative amount.
The caller takes both arguments from canonical job state. No payment
occurs on a stale or repeated claim. The transfer and high-water-mark
update commit together. -/
def collect (paid earned : Nat) : Nat × Nat :=
  (max paid earned, earned - paid)

theorem collect_once (paid earned : Nat) :
    (collect paid earned).1 = paid + (collect paid earned).2 ∧
    (collect (collect paid earned).1 earned).2 = 0 := by
  simp only [collect]
  omega

/-- All claims, including repeated/stale values, together withdraw at
most the final authorized cumulative amount. This is per actor. -/
def redeemed (paid : Nat) : List Nat → Nat
  | [] => 0
  | n :: ns => (collect paid n).2 + redeemed (collect paid n).1 ns

theorem redemption_cap (paid cap : Nat) (ns : List Nat) (start : paid ≤ cap)
    (authentic : ∀ n ∈ ns, n ≤ cap) : paid + redeemed paid ns ≤ cap := by
  induction ns generalizing paid with
  | nil => exact start
  | cons n ns ih =>
    have current := authentic n (by simp)
    have rest := ih (collect paid n).1 (by simp only [collect]; omega)
      (fun m hm => authentic m (List.mem_cons_of_mem _ hm))
    rw [redeemed, ← Nat.add_assoc, ← (collect_once paid n).1]
    exact rest


/-- Compose receipt admission with cash accounting. The same actor key
must index all of its claims, and no claim may exceed that actor's
final ledger credit. This permits any interleaving of claims and work
because accepted credits only increase by `progress`. -/
theorem total_redemption_cap (auth : Receipt → Bool) (rs : List Receipt)
    (requests : Nat → List Nat) (actors : List Nat) (unique : actors.Nodup)
    (authentic : ∀ i n, n ∈ requests i →
      n ≤ (run auth protocolCurve 29 empty rs).earned i) :
    (actors.map fun i => redeemed 0 (requests i)).sum ≤ 3220000 := by
  apply Nat.le_trans _ (protocolBound auth actors unique rs)
  clear unique
  induction actors with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    have h := redemption_cap 0 _ (requests i) (Nat.zero_le _) (authentic i)
    rw [Nat.zero_add] at h
    exact Nat.add_le_add h ih

end Dreggference.RowService.Handoff
