-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.RoundKeyLayer
import PanZk.Zkvm.TicketLease

/-! # Which leased envelopes open after a lock

Fix one sequence number. A ticket has one namespace across its voting rounds.
A seat can supply a share in a precommit or on seeing the lock. A layer
can become readable before a lock exists. The safety statement below is
relative to any lock that exists, including one in another round.

The observations are ticket shares, not plaintexts. A checked lease log and
a sender's signed envelope are inputs. Message delivery is needed for the
lower bound only. The vote and seed rules are those of RoundKeyLayer. -/

namespace PanZk.Zkvm.PostLockOrdering

open PanZk.Zkvm.FractalSolanaSquared (cnt exists_of_cnt_pos)
open PanZk.Zkvm.BlindSequencing (Votes Follows Locked)
open PanZk.Zkvm.RoundKeyLayer (Seeds SeedRule Keys)
open PanZk.Zkvm.TicketLease (Leased)

set_option autoImplicit false

/-- A batch maps tickets to (owner, envelope). Each seat has at most one
recorded owner per ticket. Off-rule seats can sign for several. -/
structure Log where
  corrupt : Nat → Bool
  owner : Nat → Nat → Option Nat
  extra : Nat → Nat → Nat → Bool
  signed : Nat → Nat → Option Nat
  batch : Nat → Nat → Option (Nat × Nat)
  /-- A readable layer candidate per ticket and seat, indexed by round and batch. -/
  layer : Nat → Nat → Option (Nat × Nat)
  shown : Nat → Bool
  leaked : Nat → Nat → Bool

namespace Log

def lease (d : Log) (j o i : Nat) : Bool :=
  if d.corrupt i then d.extra j o i else decide (d.owner i j = some o)

def word (d : Log) (o j e : Nat) : Bool := decide (d.signed o j = some e)

theorem once (d : Log) (n : Nat) : TicketLease.SignsOnce n d.corrupt d.lease := by
  intro i _ hc j o p a b
  simp only [lease, hc, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at a b
  exact Option.some.inj (a.symm.trans b)

/-- A share concerns a specific ticket with a lease and an owner signature. -/
def approved (d : Log) (n q v j : Nat) : Bool :=
  match d.batch v j with
  | none => false
  | some (o, e) => decide (q ≤ cnt n (d.lease j o)) && d.word o j e

def viaLayer (d : Log) (n q : Nat) (V : Votes) (S : Seeds) (j i : Nat) : Bool :=
  match d.layer j i with
  | none => false
  | some (r, w) => decide (q ≤ cnt n (S r)) && V.precommit r i w && d.approved n q w j

/-- Count a seat once even if both paths deliver its share. A corrupt seat
can disclose its key for any ticket, regardless of the certificates. -/
def shares (d : Log) (n q : Nat) (V : Votes) (S : Seeds) (v j i : Nat) : Bool :=
  if d.corrupt i then d.leaked j i
  else d.viaLayer n q V S j i || (d.shown i && d.approved n q v j)

variable {d : Log} {n q f r v j o e : Nat} {V : Votes} {S : Seeds}

/-- The precommit carrying this share can be from a different voting round
than the certificate. Its batch still has to be the locked batch. -/
theorem layer_agrees (votes : Follows n q d.corrupt V) (seeds : SeedRule d.corrupt V S)
    (faults : cnt n d.corrupt ≤ f) (overlap : n + f + 1 ≤ 2 * q) (lo : f < q)
    (lock : Locked n q V r v) {i : Nat} (hc : d.corrupt i = false)
    (given : d.viaLayer n q V S j i = true) : d.approved n q v j = true := by
  unfold viaLayer at given
  split at given
  · cases given
  · rename_i a w _
    simp only [Bool.and_eq_true] at given
    obtain ⟨⟨key, pc⟩, ok⟩ := given
    have hk : Keys n q S a := of_decide_eq_true key
    obtain ⟨x, many, unique⟩ := RoundKeyLayer.opened_layer_fixes_the_lock
      votes seeds faults overlap lo lo (by omega) hk
    obtain ⟨k, _, h⟩ := exists_of_cnt_pos n _ (Nat.lt_of_lt_of_le (by omega) many)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have same := RoundKeyLayer.precommits_of_a_round_agree votes faults overlap hc h.1 pc h.2
    rw [unique r v lock, ← same]
    exact ok

/-- The two delivery paths together obey the lease release rule for this lock. -/
theorem release (votes : Follows n q d.corrupt V) (seeds : SeedRule d.corrupt V S)
    (faults : cnt n d.corrupt ≤ f) (overlap : n + f + 1 ≤ 2 * q) (lo : f < q)
    (lock : Locked n q V r v) :
    TicketLease.ReleaseRule n q d.corrupt d.lease d.word (· = v)
      (fun b k x => decide ((d.batch b k).map Prod.snd = some x) && d.approved n q b k) (d.shares n q V S v) := by
  intro i k _ hc hs
  simp only [shares, hc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hs
  have ok := hs.elim (layer_agrees votes seeds faults overlap lo lock hc) And.right
  unfold approved at ok
  split at ok
  · cases ok
  · rename_i p x hb
    rw [Bool.and_eq_true] at ok
    obtain ⟨hl, hw⟩ := ok
    exact ⟨v, x, p, rfl, by simp [hb, approved, hl, hw], (show q ≤ cnt n (d.lease k p) from of_decide_eq_true hl), hw⟩

/-- **Post-lock confidential ordering.** For an owner who checked its lease
and signed one envelope, exclusion bounds all disclosed shares by the fault
budget even before delivery. Once every honest seat missing from the layers
has seen the lock, the threshold opens exactly the owner's included envelope. -/
theorem post_lock_confidential_ordering (votes : Follows n q d.corrupt V) (seeds : SeedRule d.corrupt V S)
    (faults : cnt n d.corrupt ≤ f) (overlap : n + f + 1 ≤ 2 * q) (lo : f < q) (hi : q + f ≤ n)
    (lock : Locked n q V r v) (leased : Leased n q d.lease j o) (signed : d.signed o j = some e) :
    let key := d.shares n q V S v j
    let included := (d.batch v j).map Prod.snd = some e
    (¬ included → cnt n key ≤ f ∧ cnt n key < q) ∧
    ((∀ i, i < n → d.corrupt i = false → d.viaLayer n q V S j i = false → d.shown i = true) →
      (q ≤ cnt n key ↔ d.batch v j = some (o, e))) := by
  have rule := release votes seeds faults overlap lo lock
  have one : ∀ x, d.word o j x = true → x = e := fun x hx =>
    Option.some.inj ((of_decide_eq_true hx).symm.trans signed)
  constructor
  · intro no
    exact TicketLease.unsealed_envelope_stays_sealed (d.once n) faults overlap rule lo leased one
      (fun b hb => by subst b; simp [no]) _ (fun _ _ h => .inr h)
  · intro delivered
    constructor
    · intro enough
      obtain ⟨b, hb, hh⟩ := TicketLease.opened_holds_the_owners_envelope
        (d.once n) faults overlap rule lo enough leased one
      subst b
      rw [Bool.and_eq_true] at hh
      obtain ⟨he, ok⟩ := hh
      obtain ⟨⟨p, y⟩, hp, hy⟩ := Option.map_eq_some_iff.mp (of_decide_eq_true he)
      simp only [approved, hp, Bool.and_eq_true, decide_eq_true_eq] at ok
      have same := TicketLease.one_owner (d.once n) faults overlap (show Leased n q d.lease j p from ok.1) leased
      subst p
      change y = e at hy
      rwa [hy] at hp
    · intro included
      have ok : d.approved n q v j = true := by
        simp only [approved, included, Bool.and_eq_true]
        exact ⟨decide_eq_true leased, decide_eq_true signed⟩
      apply LockOpens.honest_shares_open (S := d.shares n q V S) (ρ := v) (j := j) faults hi
      intro i hi' hc
      simp only [shares, hc, Bool.false_eq_true, ↓reduceIte, ok, Bool.and_true]
      cases h : d.viaLayer n q V S j i with
      | true => rfl
      | false => exact delivered i hi' hc h

#assert_std_axioms once layer_agrees release post_lock_confidential_ordering

end Log

open RoundKeyLayer (relock relockCorrupt relockSeeds relock_follows relock_seed_rule)

/-- In round 3, seats 0 and 2 contribute layers, seat 1 only sees the
certificate. Seat 3 is off the rules and gives just the omitted key. -/
def delivery : Log where
  corrupt := relockCorrupt
  owner _ _ := some 4
  extra _ _ _ := false
  signed _ j := some (10 + j)
  batch v j := if v = 8 ∧ j = 0 then some (4, 10) else if v = 7 ∧ j = 1 then some (4, 11) else none
  layer j _ := if j = 0 then some (3, 8) else some (0, 7)
  shown i := i == 1
  leaked j _ := j == 1

/-- The lock and the losing proposal concern different tickets. Both
leases exist, and the lock opens the first with exactly three shares. -/
theorem delivery_opens :
    (3 ≤ cnt 4 (delivery.shares 4 3 relock relockSeeds 8 0) ↔ delivery.batch 8 0 = some (4, 10)) ∧
    cnt 4 (delivery.shares 4 3 relock relockSeeds 8 0) = 3 ∧
    cnt 4 (delivery.shares 4 3 relock relockSeeds 8 1) ≤ 1 := by
  have result (j : Nat) := Log.post_lock_confidential_ordering (d := delivery) (n := 4) (q := 3) (f := 1)
    (r := 3) (v := 8) (S := relockSeeds) (V := relock) relock_follows relock_seed_rule
    (by decide) (by decide) (by decide) (by decide) (by decide) (o := 4) (j := j) (e := 10 + j)
  have yes := result 0 (by unfold Leased; decide) rfl
  have no := result 1 (by unfold Leased; decide) rfl
  refine ⟨yes.2 ?_, by decide, (no.1 (by decide)).1⟩
  intro i hi hc miss
  have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases4 with rfl | rfl | rfl | rfl
  · exact absurd miss (by decide)
  · rfl
  · exact absurd miss (by decide)
  · exact absurd hc (by decide)

/-- The two layers alone fall short. Even universal delivery cannot
release a substituted envelope carrying the correct ticket and owner. -/
#tooth tooth_delivery_and_owner_word :
    let late := { delivery with shown := fun _ => false }
    let swapped := { delivery with shown := fun _ => true, batch := fun _ _ => some (4, 11) }
    cnt 4 (late.shares 4 3 relock relockSeeds 8 0) = 2 ∧
      cnt 4 (swapped.shares 4 3 relock relockSeeds 8 0) = 0 := by
  decide

#assert_std_axioms delivery_opens tooth_delivery_and_owner_word

end PanZk.Zkvm.PostLockOrdering
