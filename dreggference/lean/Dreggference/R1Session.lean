-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.ClaimOrder

/-!
Managed R1 at the boundaries of r1_group/{evidence,funding}.rs,
private_purchase.rs, tender/peer.rs, handoff.rs and pool5_payword.rs.

One fixed job. Worker and leaf stand for authenticated identities. The
buyer's private checks, funding pins, and terminal delivery are inputs.
A PayWord cannot prove decryption, or even that the buyer followed this
policy. Settlement assumes the matching live opening and proof, with an
atomic test and consumption of its nullifier. A consumed leaf stores its
economic outcome. We reuse DRGTAB01's hash predicate and gross arithmetic
*from zero* for each cumulative D12 frame. D12 has neither a second debit
on that leaf nor a DRGTAB01 expiry grace period.
-/
namespace Dreggference.R1Session

open TabEscrow
open RowService
set_option autoImplicit false

/-- Global group offsets. The primary reserves a fifth tick, but the
model has only 96 projections. A successor funds exactly the suffix. -/
def capacity (base : Nat) := if base = 0 then 5 else 4 - base

def terms {D : Type} (base : Nat) (root : D) : OpenTerms D :=
  ⟨root, capacity base, 2, 500, 0⟩

theorem schedule {base tick : Nat} (pos : 0 < tick) (bound : base + tick ≤ 4) :
    tick ≤ capacity base ∧ capacity base ≤ 5 ∧
    tick * 2 + (capacity base - tick) * 2 = capacity base * 2 ∧
    24 * (base + tick - 1) + 24 = 24 * (base + tick) ∧
    (24 * (base + tick) = 96 ↔ base + tick = 4) := by
  unfold capacity
  split <;> omega

/-- Each index denotes the accepted projection for this worker, leaf and
absolute matrix, including the check that its sequence is matrix + 1. -/
structure Group (checked : Nat → Nat → Nat → Prop) (delivered : Nat → Nat → Prop)
    (worker leaf g : Nat) : Prop where
  bound : g < 4
  checks : ∀ i : Fin 24, checked worker leaf (24 * g + i.val)
  terminal : g + 1 = 4 → delivered worker leaf

/-- A selected, contiguous history. Only completed groups advance it. -/
inductive Prefix (checked : Nat → Nat → Nat → Prop) (delivered : Nat → Nat → Prop)
    (worker leaf base : Nat) : Nat → Prop where
  | zero : Prefix checked delivered worker leaf base 0
  | next {k : Nat} : Prefix checked delivered worker leaf base k →
      Group checked delivered worker leaf (base + k) →
      Prefix checked delivered worker leaf base (k + 1)

variable {checked : Nat → Nat → Nat → Prop} {delivered : Nat → Nat → Prop}
  {worker leaf base tick : Nat}

theorem Prefix.bounds (work : Prefix checked delivered worker leaf base tick)
    (pos : 0 < tick) :
    base + tick ≤ 4 ∧ (base + tick = 4 → delivered worker leaf) := by
  cases work with
  | zero => omega
  | next _ g => exact ⟨g.bound, g.terminal⟩

theorem Prefix.covered (work : Prefix checked delivered worker leaf base tick)
    (m : Nat) (lo : 24 * base ≤ m) (hi : m < 24 * (base + tick)) :
    checked worker leaf m := by
  induction work with
  | zero => omega
  | @next k _ g ih =>
    by_cases before : m < 24 * (base + k)
    · exact ih before
    · have h := g.checks ⟨m - 24 * (base + k), by omega⟩
      dsimp only at h
      rwa [Nat.add_sub_of_le (by omega : 24 * (base + k) ≤ m)] at h

structure Split where
  paid : Nat
  refund : Nat
  deriving DecidableEq, Repr

variable {D : Type} [DecidableEq D] {H : D → D} {root word : D}

/-- `prior` is the outcome at this nullifier. Zero is the payer branch,
which supplies the root. Slot 500 also admits the worker branch. -/
def spend (H : D → D) (base : Nat) (root : D) (prior : Option Split)
    (now tick : Nat) (word : D) : Option Split :=
  if prior.isSome then none
  else if tick = 0 then
    if 500 ≤ now ∧ word = root then some ⟨0, capacity base * 2⟩ else none
  else
    (claim H 5 (opened (terms base root)) tick word).map fun out =>
      ⟨out.2, out.1.remainingDeposit⟩

theorem spent (H : D → D) (base : Nat) (root : D) (p : Split)
    (now tick : Nat) (word : D) :
    spend H base root (some p) now tick word = none := by
  simp [spend]

theorem timeout (H : D → D) (base : Nat) (root : D) (now : Nat) :
    spend H base root none now 0 root =
      if 500 ≤ now then some ⟨0, capacity base * 2⟩ else none := by
  simp [spend]

/-- No seed, live buyer, acknowledgment, or additional inference is
needed from this point. If a timeout wins first, `spent` applies. -/
theorem collect_earned (work : Prefix checked delivered worker leaf base tick)
    (pos : 0 < tick) (hash : iter H tick word = root) (now : Nat) :
    spend H base root none now tick word =
      some ⟨tick * 2, (capacity base - tick) * 2⟩ := by
  obtain ⟨fit, cap, _⟩ := schedule pos (work.bounds pos).1
  have ok : Admissible H 5 (opened (terms base root)) tick word :=
    ⟨pos, fit, Nat.le_trans fit cap, hash⟩
  simp only [spend, Option.isSome_none, Bool.false_eq_true, ite_false, Nat.ne_of_gt pos,
    claim_of_admissible ok]
  rfl

/-- The amount of an arbitrary successful positive settlement follows
from the verifier, independently of how the frame was obtained. -/
theorem paid_split {prior : Option Split} {now : Nat} {p : Split}
    (ok : spend H base root prior now tick word = some p) (pos : 0 < tick) :
    prior = none ∧ tick ≤ capacity base ∧ iter H tick word = root ∧
    p.paid = tick * 2 ∧ p.refund = (capacity base - tick) * 2 ∧
    p.paid + p.refund = capacity base * 2 := by
  cases prior with
  | some prev => rw [spent] at ok; contradiction
  | none =>
    simp only [spend, Option.isSome_none, Bool.false_eq_true, ite_false, Nat.ne_of_gt pos] at ok
    cases eq : claim H 5 (opened (terms base root)) tick word with
    | none => rw [eq] at ok; contradiction
    | some out =>
      rw [eq] at ok
      obtain ⟨⟨_, fit, _, hash⟩, rfl⟩ := claim_some eq
      cases ok
      exact ⟨rfl, fit, hash, rfl, rfl, tick_mul_split (u := 2) fit⟩

/-- Bound the claim even for a receiver presenting arbitrary bytes. A
payment exceeding the last revealed group gives the existing PayWord
extractor a collision or inversion. This reduction depends on secrecy
of later chain values for its cryptographic interpretation. -/
theorem overcharge_witness {prior : Option Split} {now k : Nat} {p : Split} {last : D}
    (revealed : iter H k last = root)
    (ok : spend H base root prior now tick word = some p) (over : k * 2 < p.paid) :
    match extractForgery H k tick last word with
    | some w => w.Valid H last
    | none => False := by
  have pos : 0 < tick := by
    apply Nat.pos_of_ne_zero
    intro zero
    simp only [spend, zero, ite_true] at ok
    split at ok
    · contradiction
    · split at ok
      · cases ok; simp at over
      · contradiction
  obtain ⟨_, fit, hash, amount, _⟩ := paid_split ok pos
  have cap : capacity base ≤ 5 := by unfold capacity; split <;> omega
  have adm : Admissible H 5 (opened (terms base root)) tick word :=
    ⟨pos, fit, Nat.le_trans fit cap, hash⟩
  exact extractForgery_sound H 5 0 (terms base root) [] k tick last word _
    revealed (by omega) (claim_of_admissible adm)

/-- A payer can reveal two perfectly compatible frames. The incremental
DRGTAB01 claim would preserve the second. On Pool5 the first consumes
the whole leaf and the second cannot increase the payee's proceeds.
Hence a safe handoff must check which prefix actually settled. -/
theorem early_close {i : Nat} {x : D} {a b : Escrow D × Nat}
    (lower : claim H 5 (opened (terms base root)) i x = some a)
    (upper : claim H 5 (opened (terms base root)) tick word = some b)
    (later : i < tick) (chain : iter H (tick - i) word = x) (now : Nat) :
    (∃ rest, claim H 5 a.1 tick word = some (b.1, rest) ∧ a.2 + rest = b.2) ∧
    spend H base root none now i x = some ⟨a.2, a.1.remainingDeposit⟩ ∧
    spend H base root (some ⟨a.2, a.1.remainingDeposit⟩) now tick word = none := by
  have pos : 0 < i := (claim_some lower).1.1
  exact ⟨(ClaimOrder.preserves_iff lower upper later).mpr chain,
    by simp [spend, Nat.ne_of_gt pos, lower], spent H base root _ now tick word⟩

def curve (n : Nat) := n * 2

def interval (worker base tick : Nat) : Handoff.Receipt :=
  ⟨worker, base, base + tick⟩

/-- Project a verified withdrawal onto the global job ledger. The
caller reconciles it against the original funding and authorization.
Every future offer, even from a replacement worker, is subject to the
same cursor rule. This is an accounting specification above Pool5. -/
theorem booked {ledger : Handoff.Ledger} {auth : Handoff.Receipt → Bool}
    (work : Prefix checked delivered worker leaf base tick)
    (pos : 0 < tick) (hash : iter H tick word = root) (now : Nat)
    (cursor : ledger.cursor = base) (matched : auth (interval worker base tick) = true)
    (tail : List Handoff.Receipt) :
    ∃ p next, spend H base root none now tick word = some p ∧
      Handoff.accept auth curve 4 ledger (interval worker base tick) = some next ∧
      next.cursor = base + tick ∧
      ledger.earned worker + p.paid ≤ (Handoff.run auth curve 4 next tail).earned worker ∧
      ∀ r : Handoff.Receipt, r.first < base + tick →
        Handoff.accept auth curve 4 (Handoff.run auth curve 4 next tail) r = none := by
  have bound := (work.bounds pos).1
  have ok : Handoff.accept auth curve 4 ledger (interval worker base tick) =
      some (Handoff.credit curve ledger (interval worker base tick)) := by
    unfold Handoff.accept
    exact ite_eq_left ⟨matched, cursor.symm, show base < base + tick by omega, bound⟩
  refine ⟨_, _, collect_earned work pos hash now, ok, rfl, ?_, ?_⟩
  · have price : Handoff.price curve (interval worker base tick) = tick * 2 := by
      simp only [Handoff.price, interval, curve]
      omega
    have h := Handoff.persists ok tail
    rw [price] at h
    exact h
  · exact fun r overlap => Handoff.no_overlap ok tail r overlap

/-- The actual handoff shape in private_purchase/handoff.rs: the first
worker is withdrawn at a positive partial tick, then a fresh channel
starts at local zero. Both authenticated settlements cover precisely
the 96 matrices, paying eight in total. The first refund still contains
the unused fifth tick. The new leaf requires its own funding. -/
theorem replacement_complete {k other fresh : Nat} {H' : D → D} {root' word' : D}
    (primary : Prefix checked delivered worker leaf 0 tick)
    (suffix : Prefix checked delivered other fresh tick k)
    (distinct : leaf ≠ fresh) (pos : 0 < tick) (more : 0 < k) (done : tick + k = 4)
    (firstHash : iter H tick word = root) (lastHash : iter H' k word' = root')
    (a b : Nat) :
    ∃ p q, spend H 0 root none a tick word = some p ∧
      spend H' tick root' none b k word' = some q ∧
      p.paid + q.paid = 8 ∧ p.refund = 2 + q.paid ∧ q.refund = 0 ∧
      delivered other fresh ∧
      ∀ m : Nat, m < 96 →
        (m < 24 * tick ∧ checked worker leaf m) ∨
        (24 * tick ≤ m ∧ fresh ≠ leaf ∧ checked other fresh m) := by
  refine ⟨_, _, collect_earned primary pos firstHash a,
    collect_earned suffix more lastHash b, ?_, ?_, ?_, (suffix.bounds more).2 done, ?_⟩
  · change tick * 2 + k * 2 = 8
    omega
  · change (5 - tick) * 2 = 2 + k * 2
    omega
  · simp only [capacity, Nat.ne_of_gt pos, ite_false]
    omega
  · intro m hm
    by_cases early : m < 24 * tick
    · exact Or.inl ⟨early, primary.covered m (by omega) (by omega)⟩
    · exact Or.inr ⟨by omega, Ne.symm distinct, suffix.covered m (by omega) (by omega)⟩

/-! Arbitrary races on one leaf. Record the actual transfers. A failed
submission leaves the previous outcome intact, even after closure. -/

structure Attempt (D : Type) where
  now : Nat
  tick : Nat
  word : D

def transfers (H : D → D) (base : Nat) (root : D) (prior : Option Split) :
    List (Attempt D) → List Split
  | [] => []
  | a :: rest =>
    match spend H base root prior a.now a.tick a.word with
    | none => transfers H base root prior rest
    | some p => p :: transfers H base root (some p) rest

theorem closed (H : D → D) (base : Nat) (root : D) (p : Split)
    (rest : List (Attempt D)) : transfers H base root (some p) rest = [] := by
  induction rest with
  | nil => rfl
  | cons a rest ih => simp only [transfers, spent, ih]

theorem at_most_once (H : D → D) (base : Nat) (root : D) (attempts : List (Attempt D)) :
    transfers H base root none attempts = [] ∨
    ∃ p, transfers H base root none attempts = [p] ∧ p.paid + p.refund = capacity base * 2 := by
  induction attempts with
  | nil => exact Or.inl rfl
  | cons a rest ih =>
    rw [transfers]
    cases h : spend H base root none a.now a.tick a.word with
    | none => exact ih
    | some p =>
      refine Or.inr ⟨p, by simp [closed], ?_⟩
      by_cases zero : a.tick = 0
      · simp only [spend, Option.isSome_none, Bool.false_eq_true, ite_false, zero, ite_true] at h
        split at h
        · cases h; simp
        · contradiction
      · exact (paid_split h (Nat.pos_of_ne_zero zero)).2.2.2.2.2

/-- At the exact expiry boundary either submission can win. Neither
the other submission nor any suffix can pay a second time. -/
theorem expiry_race (work : Prefix checked delivered worker leaf base tick)
    (pos : 0 < tick) (hash : iter H tick word = root) (rest : List (Attempt D)) :
    transfers H base root none (⟨500, tick, word⟩ :: ⟨500, 0, root⟩ :: rest) =
      [⟨tick * 2, (capacity base - tick) * 2⟩] ∧
    transfers H base root none (⟨500, 0, root⟩ :: ⟨500, tick, word⟩ :: rest) =
      [⟨0, capacity base * 2⟩] := by
  constructor
  · rw [transfers, collect_earned work pos hash]
    simp [closed]
  · rw [transfers, timeout, ite_eq_left (Nat.le_refl 500)]
    simp [closed]

#assert_std_axioms schedule Prefix.bounds Prefix.covered spent timeout collect_earned
  paid_split overcharge_witness early_close booked replacement_complete closed
  at_most_once expiry_race

end Dreggference.R1Session
