-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SlotEncryption
import PanZk.Zkvm.CommitteeSeats

/-!
# The keys of sealed orders are made again, epoch after epoch

A sealed order is under a ticket, and a ticket is used once (`SlotEncryption`, section 3). The tickets come in slabs: a
slab is each member's keys of so many tickets, made of the secret that the member has for one epoch, and named by the
root that the member signs (`Registration`). A batch brings the registrations into the state, and a slab that every seat
of its epoch has registered is whole: the sequencer gives tickets of it. So it does of a slab that all seats but `f`
have registered when its time is over (`isMade`), which section 1 counts among the whole ones. A registration here also
has a share of the key that orders of the flow curve are encrypted to; the node registers the root of the ticket keys,
and the flow key stays the manifest's until its members deal another.

Five things are stated, for a committee of any numbers.

1. **There is always a ticket** (`zero_gap_ticket_replenishment`, `a_ticket_is_left`). The members register the first
   slab of an epoch in the last quarter of the epoch before, and another slab when three quarters of the newest are
   given. If a registration is whole `lag` batches after it is due, the sequencer gives `rate` tickets a batch at most,
   and a quarter of a slab lasts `lag + 1` batches at that rate, then at every batch the sequencer has a ticket of a
   whole slab of that batch's epoch that it has given to nobody. `toy_keeps` is a run that keeps the rules.
2. **What an epoch left out stays sealed when the epoch is over** (`erased_keys_stay_unknown`,
   `old_epoch_puncture_erasure`). A member that the adversary does not have by the end of the grace window has erased
   the epoch's secret by then. Then the keys of a ticket that the locked batch left out are known of the seats that
   were the adversary's by that time and of no other, whoever is taken later: the next committee may have other
   members and other numbers, and all of its machines may be the adversary's.
   `tooth_a_kept_secret_opens_an_old_envelope` is a member that keeps the secret.
3. **A registration is its seat's** (`registered_by_its_seat`, `one_root_a_seat`, `a_whole_slab_is_its_members`). The
   state takes a registration that the holder of the seat in that epoch signed, for the epoch of the batch or the next,
   and one for a seat and slab. `unauthorized_staker_registration_rejected` is a staker without a seat, and what its
   roots would open.
4. **A slab waits for no seat that is away** (`quorum_slab_activation_survives_f_absent_seats`,
   `quorum_slab_preserves_s2_honest_log_intersection`). With `f` seats away, the slab is made of the others, and those
   of them that are up are as many as open an envelope: `n - f`, as under a slab of all seats. So what is opened under
   it is in the logs of `f + 1` honest seats, one of whom is in every quorum that could seal it again.
   `tooth_two_who_open_leave_a_quorum_that_knows_nothing` is the lower number, and
   `tooth_another_quorum_does_not_open_a_quorum_slab` is why a seat that such a slab was made without begins the next
   one when it is back. Tickets are given of that one from then on; it is whole at that batch and none of its tickets
   is given, so there is a ticket then too.
5. **A slab's further tickets go on without a seat that is silent** (`only_a_silent_seat_is_dropped`,
   `a_seat_that_answers_is_not_dropped`, `an_envelope_of_the_current_seats_opens`). Whoever seals needs a public key of
   every seat that the envelope is for, so a seat that sends none would stop every ticket. A batch may drop such a seat
   from the slab's further tickets, with the signed words of members that asked the seat themselves and were not
   answered (`SilentSeat`, by stake). Here `voted` are those members: then the dropped seats are among the `f` that
   fail, an envelope for the seats that are left is opened
   by the `n - f` that are up, and nobody drops a seat that answers.
   `tooth_a_makers_bare_word_thins_a_slab_to_the_corrupt` is the same without the members' check.

Rust: `solana-squared-node`, `tickets` (`SlabKeys`, `Later`, `Stock`, `Keys::forget`, `Tickets::seats`,
`Tickets::sealed_to`), `book::Seats` (`wanted`, `take_slabs`, `drops`), and for the words of section 5
`tickets::silent_word`, which a member signs in `core::committee` (`Seat::asks_for`).
-/

namespace PanZk.Zkvm.EpochKeyReplenishment

open PanZk.Zkvm.FractalSolanaSquared (cnt cnt_le cnt_and_or cnt_split exists_of_cnt_pos)
open PanZk.Zkvm.BlindSequencing (Votes Locked Follows)
open PanZk.Zkvm.SlotEncryption (TicketId SingleUseReleaseRule excluded_single_use_ticket_stays_sealed cnt_mono)
open PanZk.Zkvm.CommitteeHandover (Shares)
open PanZk.Zkvm.CommitteeSeats (Holder Rosters)

set_option autoImplicit false

/-! ## 1. There is always a ticket -/

/-- The tickets as the batches have them. A batch's number is its time; `Shares` says which epoch it is of. -/
structure Stock where
  /-- `whole e s`: the slabs of the epoch `e` of which tickets are given when batch `s` is made: those that every
  seat has registered, and those that were made of all seats but `f` (`isMade`). -/
  whole : Nat → Nat → Nat
  /-- `out e s`: the tickets of the epoch `e` that the sequencer has given by then. It gives them in their order, slab
  after slab, so these are the first `out e s`. -/
  out : Nat → Nat → Nat

/-- What the members and the sequencer do. Every slab has `tickets` tickets. -/
structure Keeps (sh : Shares) (tickets rate lag : Nat) (k : Stock) : Prop where
  /-- The first slab is the manifest's. -/
  first : 1 ≤ k.whole 0 0
  /-- A registration stays. -/
  stays : ∀ e s, k.whole e s ≤ k.whole e (s + 1)
  /-- The members register the first slab of the next epoch when the last quarter of this one begins, and `lag`
  batches later the state has it of every seat. -/
  ahead : ∀ e, 1 ≤ k.whole (e + 1) (sh.start (e + 1) - (sh.start (e + 1) - sh.start e) / 4 + lag)
  /-- When three quarters of the newest slab are given, they register another. -/
  more : ∀ e s, sh.epochOf s = e → 3 * tickets ≤ 4 * (k.out e s - (k.whole e s - 1) * tickets) →
    k.whole e s + 1 ≤ k.whole e (s + lag)
  /-- No ticket of an epoch is given before the epoch begins, -/
  after : ∀ e s, s ≤ sh.start e → k.out e s = 0
  /-- and `rate` a batch at most. -/
  slow : ∀ e s, k.out e (s + 1) ≤ k.out e s + rate

section Zero

variable {sh : Shares} {tickets rate lag : Nat} {k : Stock}

theorem Keeps.whole_mono (keeps : Keeps sh tickets rate lag k) {e s s' : Nat} (h : s ≤ s') : k.whole e s ≤ k.whole e s' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (keeps.stays e _)

theorem Keeps.out_le (keeps : Keeps sh tickets rate lag k) (e s : Nat) : ∀ d, k.out e (s + d) ≤ k.out e s + rate * d
  | 0 => Nat.le_refl _
  | d + 1 => by
    have a := Keeps.out_le keeps e s d
    have b := keeps.slow e (s + d)
    show k.out e (s + d + 1) ≤ k.out e s + (rate * d + rate)
    omega

/-- An epoch begins with a whole slab, when the registration of the next epoch's first slab fits into a quarter. -/
theorem Keeps.begins (keeps : Keeps sh tickets rate lag k) (quarter : 4 * lag ≤ sh.first ∧ 4 * lag ≤ sh.each) :
    ∀ e, 1 ≤ k.whole e (sh.start e)
  | 0 => keeps.first
  | e + 1 => by
    have len : 4 * lag ≤ sh.start (e + 1) - sh.start e := by
      cases e with
      | zero => simpa [Shares.start] using quarter.1
      | succ d =>
        have := quarter.2
        simp only [Shares.start, Nat.succ_mul]
        omega
    have le : sh.start (e + 1) - (sh.start (e + 1) - sh.start e) / 4 + lag ≤ sh.start (e + 1) := by omega
    exact Nat.le_trans (keeps.ahead e) (keeps.whole_mono le)

/-- **There is always a ticket.** At every batch the sequencer has given fewer tickets of the batch's epoch than its
whole slabs have. -/
theorem zero_gap_ticket_replenishment (keeps : Keeps sh tickets rate lag k) (pos : 0 < tickets)
    (room : 4 * (rate * (lag + 1)) ≤ tickets) (quarter : 4 * lag ≤ sh.first ∧ 4 * lag ≤ sh.each) (s : Nat) :
    k.out (sh.epochOf s) s < k.whole (sh.epochOf s) s * tickets := by
  suffices all : ∀ b s, s < b → k.out (sh.epochOf s) s < k.whole (sh.epochOf s) s * tickets from
    all (s + 1) s (Nat.lt_succ_self s)
  intro b
  induction b with
  | zero => intro s h; exact absurd h (Nat.not_lt_zero s)
  | succ b ih =>
    intro s hs
    obtain ⟨lo, hi⟩ := (sh.epochOf_iff (n := s) (e := sh.epochOf s)).1 rfl
    generalize sh.epochOf s = e at lo hi ⊢
    have one : 1 ≤ k.whole e s := Nat.le_trans (keeps.begins quarter e) (keeps.whole_mono lo)
    have full : 1 * tickets ≤ k.whole e s * tickets := Nat.mul_le_mul_right tickets one
    rw [Nat.one_mul] at full
    apply Nat.lt_of_not_le
    intro fail
    by_cases near : s < sh.start e + (lag + 1)
    · -- The epoch is young: fewer tickets than a slab were given.
      have went := keeps.out_le e (sh.start e) (s - sh.start e)
      rw [Nat.add_sub_of_le lo, keeps.after e _ (Nat.le_refl _)] at went
      have few : rate * (s - sh.start e) ≤ rate * (lag + 1) := Nat.mul_le_mul_left rate (by omega)
      omega
    · -- `lag + 1` batches ago three quarters of the newest slab were given.
      have back : s - (lag + 1) + (lag + 1) = s := Nat.sub_add_cancel (by omega)
      generalize s - (lag + 1) = t at back
      subst back
      have et : sh.epochOf t = e := sh.epochOf_iff.2 ⟨by omega, by omega⟩
      have before := ih t (by omega)
      rw [et] at before
      have went := keeps.out_le e t (lag + 1)
      have mono : k.whole e t ≤ k.whole e (t + (lag + 1)) := keeps.whole_mono (Nat.le_add_right _ _)
      rcases Nat.lt_or_eq_of_le mono with lt | eq
      · have slab := Nat.mul_le_mul_right tickets (show k.whole e t + 1 ≤ k.whole e (t + (lag + 1)) from lt)
        rw [Nat.add_one_mul] at slab
        omega
      · rw [← eq] at fail one
        have last : (k.whole e t - 1) * tickets + tickets = k.whole e t * tickets := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel one]
        have next := keeps.more e t et (by omega)
        have up : k.whole e (t + lag) ≤ k.whole e (t + (lag + 1)) := keeps.whole_mono (by omega)
        omega

/-- **Which ticket.** The next one is the ticket `j` of the slab `slab`, a whole one, and nobody has it. -/
theorem a_ticket_is_left (keeps : Keeps sh tickets rate lag k) (pos : 0 < tickets)
    (room : 4 * (rate * (lag + 1)) ≤ tickets) (quarter : 4 * lag ≤ sh.first ∧ 4 * lag ≤ sh.each) (s : Nat) :
    ∃ slab j, slab < k.whole (sh.epochOf s) s ∧ j < tickets ∧ k.out (sh.epochOf s) s = slab * tickets + j := by
  have h := zero_gap_ticket_replenishment keeps pos room quarter s
  refine ⟨k.out (sh.epochOf s) s / tickets, k.out (sh.epochOf s) s % tickets, (Nat.div_lt_iff_lt_mul pos).2 h,
    Nat.mod_lt _ pos, ?_⟩
  rw [Nat.mul_comm]
  exact (Nat.div_add_mod _ _).symm

end Zero

/-- Epochs of eight batches. -/
def toyShares : Shares := ⟨8, 8, by decide, by decide⟩

/-- Slabs of eight tickets, a ticket a batch. The first slab of an epoch is whole two batches before the epoch, and
its second in the epoch's last batch. -/
def toy : Stock where
  whole e s := (if 8 * e ≤ s + 2 then 1 else 0) + (if 8 * e + 7 ≤ s then 1 else 0)
  out e s := min (s - 8 * e) 8

theorem toyShares_start : ∀ e, toyShares.start e = 8 * e
  | 0 => rfl
  | e + 1 => by
    show 8 + e * 8 = 8 * (e + 1)
    omega

/-- **The rules can be kept**: a run in which every slab but an epoch's last is used up. -/
theorem toy_keeps : Keeps toyShares 8 1 1 toy where
  first := by decide
  stays e s := by
    show (if 8 * e ≤ s + 2 then 1 else 0) + (if 8 * e + 7 ≤ s then 1 else 0) ≤
      (if 8 * e ≤ s + 1 + 2 then 1 else 0) + (if 8 * e + 7 ≤ s + 1 then 1 else 0)
    repeat' split
    all_goals omega
  ahead e := by
    rw [toyShares_start, toyShares_start]
    show 1 ≤ (if 8 * (e + 1) ≤ 8 * (e + 1) - (8 * (e + 1) - 8 * e) / 4 + 1 + 2 then 1 else 0) +
      (if 8 * (e + 1) + 7 ≤ 8 * (e + 1) - (8 * (e + 1) - 8 * e) / 4 + 1 then 1 else 0)
    repeat' split
    all_goals omega
  more e s own due := by
    obtain ⟨lo, hi⟩ := toyShares.epochOf_iff.1 own
    rw [toyShares_start] at lo hi
    revert due
    show 3 * 8 ≤ 4 * (min (s - 8 * e) 8 - ((if 8 * e ≤ s + 2 then 1 else 0) + (if 8 * e + 7 ≤ s then 1 else 0) - 1) * 8) →
      (if 8 * e ≤ s + 2 then 1 else 0) + (if 8 * e + 7 ≤ s then 1 else 0) + 1 ≤
        (if 8 * e ≤ s + 1 + 2 then 1 else 0) + (if 8 * e + 7 ≤ s + 1 then 1 else 0)
    repeat' split
    all_goals (intro due; omega)
  after e s h := by
    rw [toyShares_start] at h
    show min (s - 8 * e) 8 = 0
    omega
  slow e s := by
    show min (s + 1 - 8 * e) 8 ≤ min (s - 8 * e) 8 + 1
    omega

/-- So it has a ticket at every batch. -/
theorem toy_has_a_ticket (s : Nat) : toy.out (toyShares.epochOf s) s < toy.whole (toyShares.epochOf s) s * 8 :=
  zero_gap_ticket_replenishment toy_keeps (by decide) (by decide) ⟨by decide, by decide⟩ s

/-! ## 2. What an epoch left out stays sealed when the epoch is over -/

/-- The committee of one epoch, its seats the numbers below `n`, and what becomes of its keys of tickets. Time is in
batches. -/
structure Era where
  epoch : Nat
  n : Nat
  q : Nat
  f : Nat
  /-- How many seats open an order. -/
  t : Nat
  votes : Votes
  included : Nat → TicketId → Bool
  /-- `gave tk i`: seat `i` gave out its key of the ticket `tk`. -/
  gave : TicketId → Nat → Bool
  /-- `taken τ i`: by the time `τ` the adversary has the machine of seat `i`, with all that is on it. -/
  taken : Nat → Nat → Bool
  /-- `kept τ i tk`: at the time `τ` that machine has what makes the seat's key of `tk`: the epoch's secret, or a part
  of the tree of keys that covers the ticket. -/
  kept : Nat → Nat → TicketId → Bool

/-- The adversary knows seat `i`'s key of `tk`: the seat gave it out, or its machine was taken while the key could
still be made on it. -/
def Era.Known (E : Era) (tk : TicketId) (i : Nat) : Prop :=
  E.gave tk i = true ∨ ∃ τ, E.taken τ i = true ∧ E.kept τ i tk = true

/-- What the seats do that the adversary does not have by the time `dead`. -/
structure Retires (E : Era) (dead : Nat) : Prop where
  /-- A machine that is taken stays taken. -/
  stays : ∀ i τ τ', τ ≤ τ' → E.taken τ i = true → E.taken τ' i = true
  /-- Of the seats, no more than `f` are taken by then. Later any number may be. -/
  few : cnt E.n (E.taken dead) ≤ E.f
  follows : Follows E.n E.q (E.taken dead) E.votes
  /-- They give out a key of a ticket that the locked batch has, and of no other. -/
  gives : SingleUseReleaseRule E.n E.q (E.taken dead) E.votes E.included E.gave
  /-- **They erase.** From `dead` on, such a seat's machine has nothing that makes a key of the epoch. -/
  erased : ∀ i tk τ, E.taken dead i = false → dead ≤ τ → E.kept τ i tk = false

/-- **Erased keys stay unknown.** Of a ticket that the locked batch left out, the adversary knows the keys of the seats
it had by the time `dead`, and of no other: `f` at most, which open nothing. It may take every machine after that. -/
theorem erased_keys_stay_unknown {E : Era} {dead : Nat} (R : Retires E dead) (hq : E.n + E.f + 1 ≤ 2 * E.q)
    (hf : E.f < E.q) (hft : E.f < E.t) {r v : Nat} (lock : Locked E.n E.q E.votes r v) {tk : TicketId}
    (skipped : E.included v tk = false) (S : Nat → Bool) (hS : ∀ i, i < E.n → S i = true → E.Known tk i) :
    cnt E.n S ≤ E.f ∧ cnt E.n S < E.t := by
  refine excluded_single_use_ticket_stays_sealed R.follows R.gives R.few hq hf hft lock skipped S fun i hi s => ?_
  rcases hS i hi s with g | ⟨τ, tak, kept⟩
  · exact .inr g
  · cases c : E.taken dead i with
    | true => exact .inl rfl
    | false =>
      rcases Nat.lt_or_ge τ dead with early | late
      · rw [R.stays i τ dead (Nat.le_of_lt early) tak] at c
        cases c
      · rw [R.erased i tk τ c late] at kept
        cases kept

/-- The committee that takes over. Its numbers and its members are its own; `machine j` is the seat of the old committee
whose machine has the seat `j` of this one, where a holder goes on. -/
structure Successor where
  n : Nat
  q : Nat
  f : Nat
  t : Nat
  machine : Nat → Option Nat
  /-- `taken τ j`: by the time `τ` the adversary has the machine of its seat `j`. -/
  taken : Nat → Nat → Bool

/-- The adversary knows the old seat `i`'s key of `tk` across the hand-over: as before, or by taking the machine as a
seat of the next committee while the old key can still be made on it. -/
def Era.KnownAcross (E : Era) (N : Successor) (tk : TicketId) (i : Nat) : Prop :=
  E.Known tk i ∨ ∃ j τ, j < N.n ∧ N.machine j = some i ∧ N.taken τ j = true ∧ E.kept τ i tk = true

/-- **An epoch that is over keeps what it left out.** The epoch `E.epoch` ends at the first number of the next
(`sh.start`), and its members erase its secret `grace` batches later. The committee that takes over may have any
numbers `(N.t, N.n)` and any members, and the adversary may take any number of its machines at any time; one that also
has a seat of the old committee counts as that seat's from the time it is taken. Then of a ticket that the old epoch's
locked batch left out, `E.f` keys at most are ever known, fewer than open it. -/
theorem old_epoch_puncture_erasure {E : Era} {N : Successor} {sh : Shares} {grace : Nat}
    (R : Retires E (sh.start (E.epoch + 1) + grace)) (hq : E.n + E.f + 1 ≤ 2 * E.q) (hf : E.f < E.q) (hft : E.f < E.t)
    (same : ∀ j i τ, N.machine j = some i → N.taken τ j = true → E.taken τ i = true)
    {r v : Nat} (lock : Locked E.n E.q E.votes r v) {tk : TicketId} (skipped : E.included v tk = false)
    (S : Nat → Bool) (hS : ∀ i, i < E.n → S i = true → E.KnownAcross N tk i) :
    cnt E.n S ≤ E.f ∧ cnt E.n S < E.t := by
  refine erased_keys_stay_unknown R hq hf hft lock skipped S fun i hi s => ?_
  rcases hS i hi s with known | ⟨j, τ, _, runs, tak, kept⟩
  · exact known
  · exact .inr ⟨τ, same j i τ runs tak, kept⟩


/-- Release a ticket requested by a seat only when a quorum has actually
precommitted the batch and the ticket occurs there. A corrupt seat can
release without either check. -/
def releaseAt (E : Era) (dead r v : Nat) (tk : TicketId) (i : Nat) : Bool :=
  E.gave tk i && (E.taken dead i ||
    (decide (E.q ≤ cnt E.n (fun j => E.votes.precommit r j v)) && E.included v tk))

theorem releaseAt_rule (E : Era) (dead r v : Nat) :
    SingleUseReleaseRule E.n E.q (E.taken dead) E.votes E.included (releaseAt E dead r v) := by
  intro i tk honest gave
  simp [releaseAt, honest] at gave
  exact ⟨r, v, gave.2⟩

/-- Takeover starts at the first slot assigned to each machine, including
machines reached after handover. An empty start means the machine is never
taken. At the deadline erase all remaining material. -/
def retireAt (E : Era) (starts : Nat → Option Nat) (dead r v : Nat) : Era :=
  let timed := { E with taken := fun τ i => (starts i).any (fun t => decide (t ≤ τ)) }
  { timed with
    gave := releaseAt timed dead r v
    kept := fun τ i tk => decide (τ < dead) && E.kept τ i tk }

theorem retireAt_retires (E : Era) (starts : Nat → Option Nat) (dead r v : Nat)
    (few : cnt E.n (fun i => (starts i).any (fun t => decide (t ≤ dead))) ≤ E.f)
    (votes : Follows E.n E.q (fun i => (starts i).any (fun t => decide (t ≤ dead))) E.votes) :
    Retires (retireAt E starts dead r v) dead where
  stays i τ τ' le taken := by
    cases h : starts i with
    | none => simp [retireAt, h] at taken
    | some t =>
      simp [retireAt, h] at taken ⊢
      exact Nat.le_trans taken le
  few := few
  follows := votes
  gives := releaseAt_rule { E with taken := fun τ i => (starts i).any (fun t => decide (t ≤ τ)) } dead r v
  erased i tk τ _ late := by simp [retireAt, Nat.not_lt.mpr late]

/-- The check still permits a requested ticket in the locked batch. Its key
is then known across every successor committee, even if all machines have
erased their material since. -/
theorem released_knownAcross {E : Era} {r v : Nat} {tk : TicketId} {i : Nat}
    (lock : Locked E.n E.q E.votes r v) (mem : E.included v tk = true)
    (request : E.gave tk i = true) (starts : Nat → Option Nat) (dead : Nat) (N : Successor) :
    (retireAt E starts dead r v).KnownAcross N tk i := by
  refine .inl (.inl ?_)
  unfold Locked at lock
  simp [retireAt, releaseAt, lock, mem, request]

/-- A later compromise cannot revive a withheld ticket. Before erasure
the old seat really was able to make the key. -/
#tooth later_takeover_no_revival :
    ∀ (E : Era) (tk : TicketId) (i r v : Nat), E.included v tk = false → E.kept 0 i tk = true →
    let T := retireAt E (fun _ => some 2) 1 r v
    T.kept 0 i tk = true ∧ T.taken 2 i = true ∧
      ({ T with kept := fun _ => E.kept 0 } : Era).Known tk i ∧ ¬ T.Known tk i := by
  intro E tk i r v missing held T
  refine ⟨by simp [T, retireAt, held], by simp [T, retireAt],
    .inr ⟨2, by simp [T, retireAt], held⟩, ?_⟩
  rintro (gave | ⟨τ, taken, kept⟩)
  · simp [T, retireAt, releaseAt, missing] at gave
  · simp [T, retireAt] at taken kept
    omega

#assert_std_axioms releaseAt_rule retireAt_retires released_knownAcross later_takeover_no_revival

/-- **A secret that is kept opens an old envelope.** Four seats, three open, epochs of ten batches. The adversary has
one machine in each epoch, as every committee allows: seat 3 in the first, seat 0 from the second on, seat 1 from the
third. Where nobody erases, the machines still make the first epoch's keys, and after the third epoch three of the
four keys of every ticket of the first are known. -/
#tooth tooth_a_kept_secret_opens_an_old_envelope :
    let taken : Nat → Nat → Bool := fun τ i => decide (i = 3 ∨ i = 0 ∧ 10 ≤ τ ∨ i = 1 ∧ 20 ≤ τ)
    cnt 4 (taken 9) = 1 ∧ cnt 4 (fun i => taken 19 i && !taken 9 i) = 1 ∧
      cnt 4 (fun i => taken 29 i && !taken 19 i) = 1 ∧ 3 ≤ cnt 4 (taken 29) := by
  decide

/-! ## 3. A registration is its seat's -/

/-- A member's word of its keys of a slab: the root of its keys of the slab's tickets, and its share of the key that
orders of the flow curve are encrypted to. -/
structure Registration where
  epoch : Nat
  slab : Nat
  seat : Nat
  root : Nat
  flow : Nat
  deriving DecidableEq

/-- `signed k r`: there is a good signature of `r` by the key `k`. -/
abbrev Signed := Nat → Registration → Bool

/-- The registrations that the state has. -/
abbrev Book := List Registration

/-- Whether `x` is of the seat and slab of `r`. -/
def Registration.twin (r x : Registration) : Bool := x.epoch == r.epoch && x.slab == r.slab && x.seat == r.seat

variable (signed : Signed) (h : Rosters)

/-- Whether a batch of the epoch `now` takes the registration `r` (Rust `book::Seats::take_slabs`): the holder of the
seat in that epoch signed it, the epoch is this one or the next, and the state has none of that seat and slab. -/
def takes (now : Nat) (b : Book) (r : Registration) : Bool :=
  match (h r.epoch)[r.seat]? with
  | some p => signed p.key r && (decide (r.epoch = now) || decide (r.epoch = now + 1)) && !b.any r.twin
  | none => false

/-- The state after it. One that is not taken is passed over. -/
def take (now : Nat) (b : Book) (r : Registration) : Book := if takes signed h now b r then r :: b else b

/-- The states that batches lead to, each with the epoch of its last batch. The rosters of an epoch and of the next do
not move while that epoch runs (`CommitteeSeats.the_next_roster_stands`), so `h` is as the state has them. -/
inductive Reached : Nat → Book → Prop where
  | opened : Reached 0 []
  | later {n m : Nat} {b : Book} : Reached n b → n ≤ m → Reached m b
  | brought {n : Nat} {b : Book} (r : Registration) : Reached n b → Reached n (take signed h n b r)

variable {signed} {h}

theorem of_takes {now : Nat} {b : Book} {r : Registration} (t : takes signed h now b r = true) :
    (∃ p, (h r.epoch)[r.seat]? = some p ∧ signed p.key r = true) ∧ r.epoch ≤ now + 1 ∧ b.any r.twin = false := by
  unfold takes at t
  split at t
  · rename_i p at_
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at t
    exact ⟨⟨p, at_, t.1.1⟩, by rcases t.1.2 with e | e <;> omega, t.2⟩
  · cases t

/-- **A registration needs its seat's key.** What nobody who has the seat signed leaves the state as it was. -/
theorem a_registration_needs_its_seats_key {now : Nat} {b : Book} {r : Registration}
    (unsigned : ∀ p, (h r.epoch)[r.seat]? = some p → signed p.key r = false) : take signed h now b r = b := by
  unfold take
  split
  · rename_i t
    obtain ⟨⟨p, at_, s⟩, _⟩ := of_takes t
    rw [unsigned p at_] at s
    cases s
  · rfl

/-- **Every registration in the state was signed by the holder of its seat in its epoch**, and is of an epoch that
has begun or is the next. -/
theorem registered_by_its_seat {n : Nat} {b : Book} (R : Reached signed h n b) :
    ∀ r ∈ b, (∃ p, (h r.epoch)[r.seat]? = some p ∧ signed p.key r = true) ∧ r.epoch ≤ n + 1 := by
  induction R with
  | opened => exact fun _ m => absurd m List.not_mem_nil
  | later _ le ih => exact fun r m => ⟨(ih r m).1, Nat.le_trans (ih r m).2 (by omega)⟩
  | @brought n b x _ ih =>
    intro r m
    unfold take at m
    split at m
    · rename_i t
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨(of_takes t).1, (of_takes t).2.1⟩
      · exact ih r m
    · exact ih r m

/-- **A seat has one root of a slab.** So everybody who reads the state has the same keys for a ticket. -/
theorem one_root_a_seat {n : Nat} {b : Book} (R : Reached signed h n b) : b.Pairwise fun x y => x.twin y = false := by
  induction R with
  | opened => exact .nil
  | later _ _ ih => exact ih
  | @brought n b x _ ih =>
    unfold take
    split
    · rename_i t
      refine List.pairwise_cons.2 ⟨fun y m => ?_, ih⟩
      have no := List.any_eq_false.1 (of_takes t).2.2 y m
      simpa using no
    · exact ih

/-- Whether the state has the slab `slab` of `epoch` of every seat. -/
def isWhole (b : Book) (epoch slab : Nat) : Bool :=
  (List.range (h epoch).length).all fun i => b.any fun x => x.epoch == epoch && x.slab == slab && x.seat == i

/-- **A whole slab is its members'.** Each seat's root in it was signed by the holder of that seat in the slab's
epoch. -/
theorem a_whole_slab_is_its_members {n : Nat} {b : Book} (R : Reached signed h n b) {epoch slab : Nat}
    (whole : isWhole (h := h) b epoch slab = true) {i : Nat} (seat : i < (h epoch).length) :
    ∃ r p, r ∈ b ∧ r.epoch = epoch ∧ r.slab = slab ∧ r.seat = i ∧ (h epoch)[i]? = some p ∧ signed p.key r = true := by
  have here := List.all_eq_true.1 whole i (List.mem_range.2 seat)
  obtain ⟨r, m, eqs⟩ := List.any_eq_true.1 here
  simp only [Bool.and_eq_true, beq_iff_eq] at eqs
  obtain ⟨⟨p, at_, s⟩, _⟩ := registered_by_its_seat R r m
  rw [eqs.1.1, eqs.2] at at_
  exact ⟨r, p, m, eqs.1.1, eqs.1.2, eqs.2, at_, s⟩

/-- **A staker without a seat registers nothing.** The seats are the keys 10 to 13, and the key 99 has stake and no
seat. It signs roots for the seats 0 and 1 of the next slab, and the state takes neither. A state that asked for no
signature would have them, and with seat 3, which is corrupt, the keys under three of the slab's four roots would be
the adversary's: every order under a ticket of that slab would be open to it. -/
#tooth unauthorized_staker_registration_rejected :
    let roster : Rosters := fun _ => [⟨10, 0⟩, ⟨11, 0⟩, ⟨12, 0⟩, ⟨13, 0⟩]
    let staker : Signed := fun k _ => decide (k = 99)
    let forged : Nat → Registration := fun seat => ⟨1, 1, seat, 7, 7⟩
    take staker roster 0 [] (forged 0) = [] ∧ take staker roster 0 [forged 0] (forged 1) = [forged 0] ∧
      3 ≤ cnt 4 (fun i => decide (i = 3) || [forged 0, forged 1].any fun r => r.seat == i) := by
  decide

/-! ## 4. A slab waits for no seat that is away -/

/-- Whether the state has a registration of the slab `slab` of `epoch` by seat `i`. -/
def registered (b : Book) (epoch slab i : Nat) : Bool := b.any fun x => x.epoch == epoch && x.slab == slab && x.seat == i

/-- Whether tickets of the slab are given, of `n` seats of which `f` may fail (Rust `book::Seats::take_slabs`): every
seat has registered it, or all but `f` have and its time is over (`over`): its epoch runs or begins with the next
batch, some batches after the last of those registrations. The seats that have registered it then are the slab's, and
as many seats open an envelope under it as under any other: `n - f`. -/
def isMade (n f : Nat) (b : Book) (epoch slab : Nat) (over : Bool) : Bool :=
  decide (cnt n (registered b epoch slab) = n) || (over && decide (n - f ≤ cnt n (registered b epoch slab)))

theorem cnt_all : ∀ (n : Nat) (s : Nat → Bool), (∀ i, i < n → s i = true) → cnt n s = n
  | 0, _, _ => rfl
  | n + 1, s, all => by
    simp only [cnt]
    rw [cnt_all n s fun i hi => all i (Nat.lt_succ_of_lt hi), all n (Nat.lt_succ_self n)]
    simp

/-- A whole slab is made, whenever. -/
theorem a_whole_slab_is_made {b : Book} {epoch slab f : Nat} {over : Bool}
    (whole : isWhole (h := h) b epoch slab = true) : isMade (h epoch).length f b epoch slab over = true := by
  have all : cnt (h epoch).length (registered b epoch slab) = (h epoch).length :=
    cnt_all _ _ fun i hi => List.all_eq_true.1 whole i (List.mem_range.2 hi)
  simp [isMade, all]

/-- Of `n` seats `f` at the most are away, and every other seat is in `has`. Then the seats of `has` that are up are
`n - f` at the least. -/
theorem a_quorum_is_at_hand {n f : Nat} (has away : Nat → Bool) (few : cnt n away ≤ f)
    (there : ∀ i, i < n → away i = false → has i = true) : n - f ≤ cnt n (fun i => has i && !away i) := by
  have split : n ≤ cnt n (fun i => true && !away i) + cnt n away := by
    have := cnt_split n (fun _ => true) away
    rwa [cnt_all n (fun _ => true) fun _ _ => rfl] at this
  have up : cnt n (fun i => true && !away i) ≤ cnt n (fun i => has i && !away i) :=
    cnt_mono n _ _ fun i hi a => by
      have off : away i = false := by simpa using a
      simp [there i hi off, off]
  omega

/-- **A slab is made without the seats that are away.** `away` are `f` seats at the most, and every other seat has
registered the slab when its time is over. Then tickets of it are given, and the seats that have keys of it and are up
are `n - f` at the least: as many as open an envelope, whoever of the `f` comes back or stays away. -/
theorem quorum_slab_activation_survives_f_absent_seats {n f : Nat} {b : Book} {epoch slab : Nat} (away : Nat → Bool)
    (few : cnt n away ≤ f) (there : ∀ i, i < n → away i = false → registered b epoch slab i = true) :
    isMade n f b epoch slab true = true ∧ n - f ≤ cnt n (fun i => registered b epoch slab i && !away i) := by
  have up := a_quorum_is_at_hand (registered b epoch slab) away few there
  have has : cnt n (fun i => registered b epoch slab i && !away i) ≤ cnt n (registered b epoch slab) :=
    cnt_mono n _ _ fun i _ a => by
      simp only [Bool.and_eq_true] at a
      exact a.1
  have enough : n - f ≤ cnt n (registered b epoch slab) := by omega
  exact ⟨by simp [isMade, enough], up⟩

/-- The node's absolute pair counter and window-local column, within one
roster epoch. An empty batch spends no pair, so the rate is at most one.
Counting from the 192nd pair leaves room for 63 batches of lag under
`Keeps`. The timing and participation premises are explicit: registering a
quorum alone does not say that every available seat registered. -/
theorem rolling_slot_window_ready {sh : Shares} {k : Stock} {lag n f : Nat} {b : Book}
    (keeps : Keeps sh 256 1 lag k) (timely : lag ≤ 63)
    (quarter : 4 * lag ≤ sh.first ∧ 4 * lag ≤ sh.each) (s : Nat)
    (away : Nat → Bool) (few : cnt n away ≤ f)
    (there : ∀ i, i < n → away i = false →
      registered b (sh.epochOf s) (k.out (sh.epochOf s) s / 256) i = true) :
    let e := sh.epochOf s
    let p := k.out e s
    p / 256 < k.whole e s ∧ p % 256 < 256 ∧ 256 * (p / 256) + p % 256 = p ∧
      isMade n f b e (p / 256) true = true ∧
      n - f ≤ cnt n (fun i => registered b e (p / 256) i && !away i) := by
  have h := zero_gap_ticket_replenishment keeps (by decide) (by omega) quarter s
  exact ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).2 h, Nat.mod_lt _ (by decide), Nat.div_add_mod _ _,
    quorum_slab_activation_survives_f_absent_seats away few there⟩

/-- A persisted prefix floor rules out all offsets of every retired window,
including the last one. Equal offsets alone never authorize a release. -/
theorem retired_slot_window {floor pair id offset : Nat} (spent : 256 * (id + 1) ≤ floor)
    (live : floor ≤ pair) (inside : offset < 256) : pair ≠ id * 256 + offset := by omega

/-- **What is opened under a slab of a quorum is in a later quorum's logs.** `n` seats of which `f` are corrupt at the
most, `3 f + 1 ≤ n`. An envelope under the slab is opened with the keys of `n - f` seats, each of which has a
registration in the slab and writes the ticket into its log before it gives its key (`gave`). Then `f + 1` honest
seats have it in their logs, and of any `n - f` seats, which is what seals a batch's inputs, one is honest and has:
it signs no inputs with that envelope again. So a slab that is made of fewer seats than all keeps what a slab of all
seats keeps (`SlotEncryption`, section 3), because as many open an envelope. -/
theorem quorum_slab_preserves_s2_honest_log_intersection {n f : Nat} (size : 3 * f + 1 ≤ n) {b : Book}
    {epoch slab : Nat} (corrupt gave quorum : Nat → Bool) (few : cnt n corrupt ≤ f)
    (of_slab : ∀ i, i < n → gave i = true → registered b epoch slab i = true)
    (opened : n - f ≤ cnt n gave) (seals : n - f ≤ cnt n quorum) :
    f + 1 ≤ cnt n (fun i => gave i && !corrupt i) ∧
      ∃ i, i < n ∧ quorum i = true ∧ corrupt i = false ∧ gave i = true ∧ registered b epoch slab i = true := by
  have honest : f + 1 ≤ cnt n (fun i => gave i && !corrupt i) := by
    have := cnt_split n gave corrupt
    omega
  have both : cnt n (fun i => quorum i && (gave i && !corrupt i)) + cnt n (fun i => quorum i || (gave i && !corrupt i))
      = cnt n quorum + cnt n (fun i => gave i && !corrupt i) := cnt_and_or n quorum fun i => gave i && !corrupt i
  have most : cnt n (fun i => quorum i || (gave i && !corrupt i)) ≤ n := cnt_le n _
  have meet : 0 < cnt n (fun i => quorum i && (gave i && !corrupt i)) := by omega
  obtain ⟨i, hi, at_⟩ := exists_of_cnt_pos n _ meet
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at at_
  exact ⟨honest, i, hi, at_.1, at_.2.2, at_.2.1, of_slab i hi at_.2.1⟩

/-- **Fewer who open leave a quorum that knows nothing.** Four seats, of which seat 0 is corrupt. Were an envelope
opened by two, the seats 0 and 1 would open it, and the seats 0, 2 and 3 are a quorum in which no honest seat has it
in its log: they seal it again, beside an order of the corrupt seat's. So three open, also under a slab of three. -/
#tooth tooth_two_who_open_leave_a_quorum_that_knows_nothing :
    let corrupt : Nat → Bool := fun i => decide (i = 0)
    let gave : Nat → Bool := fun i => decide (i ≤ 1)
    let quorum : Nat → Bool := fun i => decide (i ≠ 1)
    cnt 4 corrupt = 1 ∧ cnt 4 gave = 2 ∧ cnt 4 quorum = 3 ∧ cnt 4 (fun i => quorum i && (gave i && !corrupt i)) = 0 := by
  decide

/-- **Another quorum does not open a slab of a quorum.** Four seats, three open. Seat 0 was away, so the slab 5 is of
the seats 1, 2 and 3, once its time is over and not before. Seat 0 is back and seat 1 is away: the seats 0, 2 and 3
are a quorum, and two of them have keys of the slab. Of the slab 6, which seat 0 began and all four registered, three
of them have. -/
#tooth tooth_another_quorum_does_not_open_a_quorum_slab :
    let first : Book := [⟨2, 5, 1, 7, 7⟩, ⟨2, 5, 2, 7, 7⟩, ⟨2, 5, 3, 7, 7⟩]
    let next : Book := [⟨2, 6, 0, 7, 7⟩, ⟨2, 6, 1, 7, 7⟩, ⟨2, 6, 2, 7, 7⟩, ⟨2, 6, 3, 7, 7⟩]
    let up : Nat → Bool := fun i => decide (i ≠ 1)
    isMade 4 1 first 2 5 true = true ∧ isMade 4 1 first 2 5 false = false ∧ cnt 4 up = 3 ∧
      cnt 4 (fun i => registered first 2 5 i && up i) = 2 ∧ isMade 4 1 next 2 6 false = true ∧
      cnt 4 (fun i => registered next 2 6 i && up i) = 3 := by
  decide

/-! ## 5. A slab's further tickets go on without a seat that is silent -/

/-- The seats that further tickets of the slab are sealed to (Rust `tickets::Tickets::seats`): those that registered
it, without the seats that batches dropped. A dropped seat keeps its registration: an envelope that was sealed before
is its to open as well. -/
def current (b : Book) (epoch slab : Nat) (dropped : Nat → Bool) (i : Nat) : Bool :=
  registered b epoch slab i && !dropped i

theorem cnt_none : ∀ (n : Nat) (s : Nat → Bool), (∀ i, i < n → s i = false) → cnt n s = 0
  | 0, _, _ => rfl
  | n + 1, s, off => by
    simp only [cnt]
    rw [cnt_none n s fun i hi => off i (Nat.lt_succ_of_lt hi), off n (Nat.lt_succ_self n)]
    simp

/-- **Only a seat that is silent is dropped.** A batch that drops a seat is locked by `n - f` voters, of whom `f` at
the most are corrupt, `3 f + 1 ≤ n`. A voter that is not corrupt votes for it only when it lacks the key that the maker
says it lacks: it has asked the seat itself, and waited (Rust `Seat::asks_for`). Then `f + 1` honest voters were
not answered. -/
theorem only_a_silent_seat_is_dropped {n f : Nat} (size : 3 * f + 1 ≤ n) (corrupt voted lacks : Nat → Bool)
    (few : cnt n corrupt ≤ f) (locked : n - f ≤ cnt n voted)
    (checks : ∀ i, i < n → voted i = true → corrupt i = false → lacks i = true) :
    f + 1 ≤ cnt n (fun i => lacks i && !corrupt i) := by
  have split := cnt_split n voted corrupt
  have le : cnt n (fun i => voted i && !corrupt i) ≤ cnt n (fun i => lacks i && !corrupt i) :=
    cnt_mono n _ _ fun i hi a => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at a ⊢
      exact ⟨checks i hi a.1 a.2, a.2⟩
  omega

/-- **A seat that answers is not dropped.** It gives its key to every honest member that asks, so no honest voter
lacks it, and the batch that would drop it is not locked, whoever makes it and whatever the corrupt vote. -/
theorem a_seat_that_answers_is_not_dropped {n f : Nat} (size : 3 * f + 1 ≤ n) (corrupt voted lacks : Nat → Bool)
    (few : cnt n corrupt ≤ f) (checks : ∀ i, i < n → voted i = true → corrupt i = false → lacks i = true)
    (answers : ∀ i, i < n → corrupt i = false → lacks i = false) : cnt n voted < n - f := by
  apply Nat.lt_of_not_le
  intro locked
  have silent := only_a_silent_seat_is_dropped size corrupt voted lacks few locked checks
  have nobody : cnt n (fun i => lacks i && !corrupt i) = 0 :=
    cnt_none n _ fun i hi => by
      cases c : corrupt i with
      | true => simp
      | false => simp [answers i hi c]
  omega

/-- **What is sealed to the slab's seats is opened.** The seats that fail, away or corrupt, are `f` at the most, every
other seat has registered the slab, and every dropped seat is one that fails (`only_a_silent_seat_is_dropped`). An
envelope is sealed to every seat that the slab has now, and may be to seats that it had before. Then `n - f` of the
envelope's seats do not fail: as many as open it. -/
theorem an_envelope_of_the_current_seats_opens {n f : Nat} {b : Book} {epoch slab : Nat}
    (dropped faulty sealed : Nat → Bool) (few : cnt n faulty ≤ f)
    (there : ∀ i, i < n → faulty i = false → registered b epoch slab i = true)
    (silent : ∀ i, i < n → dropped i = true → faulty i = true)
    (to_all : ∀ i, i < n → current b epoch slab dropped i = true → sealed i = true) :
    n - f ≤ cnt n (fun i => sealed i && !faulty i) :=
  a_quorum_is_at_hand sealed faulty few fun i hi ok => to_all i hi (by
    cases d : dropped i with
    | true => rw [silent i hi d] at ok; cases ok
    | false => simp [current, there i hi ok, d])

/-- **A maker's bare word thins a slab to the corrupt.** Four seats, three open, seat 0 is corrupt, and all four are
up. Were a batch's maker believed when it says that it has no key of seat 1, the slab's further tickets would be for
the seats 0, 2 and 3: seat 0 gives nothing, and two honest seats open no envelope. Under `checks` that batch is not
locked: seat 1 answers the seats 2 and 3, and the votes of seat 0 and of seat 1 itself are too few. -/
#tooth tooth_a_makers_bare_word_thins_a_slab_to_the_corrupt :
    let b : Book := [⟨2, 5, 0, 7, 7⟩, ⟨2, 5, 1, 7, 7⟩, ⟨2, 5, 2, 7, 7⟩, ⟨2, 5, 3, 7, 7⟩]
    let corrupt : Nat → Bool := fun i => decide (i = 0)
    let dropped : Nat → Bool := fun i => decide (i = 1)
    cnt 4 (current b 2 5 dropped) = 3 ∧ cnt 4 (fun i => current b 2 5 dropped i && !corrupt i) = 2 ∧
      cnt 4 (fun i => current b 2 5 (fun _ => false) i && !corrupt i) = 3 := by
  decide

#assert_std_axioms Keeps.whole_mono Keeps.out_le Keeps.begins zero_gap_ticket_replenishment a_ticket_is_left
  toyShares_start toy_keeps toy_has_a_ticket erased_keys_stay_unknown old_epoch_puncture_erasure
  tooth_a_kept_secret_opens_an_old_envelope of_takes a_registration_needs_its_seats_key registered_by_its_seat
  one_root_a_seat a_whole_slab_is_its_members unauthorized_staker_registration_rejected cnt_all a_whole_slab_is_made
  a_quorum_is_at_hand quorum_slab_activation_survives_f_absent_seats rolling_slot_window_ready retired_slot_window
  quorum_slab_preserves_s2_honest_log_intersection
  tooth_two_who_open_leave_a_quorum_that_knows_nothing tooth_another_quorum_does_not_open_a_quorum_slab cnt_none
  only_a_silent_seat_is_dropped a_seat_that_answers_is_not_dropped an_envelope_of_the_current_seats_opens
  tooth_a_makers_bare_word_thins_a_slab_to_the_corrupt

end PanZk.Zkvm.EpochKeyReplenishment
