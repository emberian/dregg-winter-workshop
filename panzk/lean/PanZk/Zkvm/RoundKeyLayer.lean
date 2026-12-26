-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.LockOpens

/-!
# A layer on a precommit: what a member gives rides on its vote, under a key of the vote's round

`LockOpens` opens a locked batch by one message from each member that is shown the lock. Here a member puts what it
gives for a batch into its precommit, sealed under a key that the seeds of `t` precommits of the same round make
(`solana_squared::round_layer`, which is `pqtr-tske`'s `roundkey`). A member has one seed for each round of a number, and
its precommit of a round carries that round's seed.

1. **What a round's keys take** (`keys_take_precommits_of_one_round`, `round_layer_opens_iff_quorum_in_one_round`). The
   keys of round `r` are there exactly when `t` seeds of round `r` are out: those of the members that precommitted the
   round's batch, and what the corrupt ones sent. With `f` corrupt that takes `t - f` precommits of the one round, for
   one batch, by members on the rules. Precommits of other rounds count for nothing (`rounds_do_not_add`).
2. **What they fix** (`opened_layer_fixes_the_lock`). With `n + f + 1 ≤ q + t`, once a round's keys are there no other
   batch is locked at that number, in any round before or after. So what a layer shows early is of the batch that the
   number locks, if it locks one.
3. **The lock is its own opening** (`lock_with_its_seeds_has_the_keys`, `lock_reads_all_but_the_bad_layers`,
   `lock_opens_with_no_message`, `rest_comes_by_the_lock`). A lock whose precommits each carry their seed has the keys
   of its round at `t = q`. Its layers give every share but those of the layers that their senders filled with nothing;
   the members give those when they are shown the lock, as `LockOpens` has it, and the two count together.
4. **Teeth.** `tooth_round_free_seed_opens_a_batch_that_lost`: four rounds in which batch `7` is precommitted twice and
   `8` is locked; with a seed for each round no round but the lock's has its keys, and with one seed for the number what
   was given for `7` opens. `tooth_two_curious_seats_read_a_round_that_failed`: `2f` members that vote by the rules and
   let their seeds be read open what one member gave in a round that did not lock, while another batch locks. This is
   what an opening that needs no message costs: reading early takes `2f + 1` members with `LockOpens` alone and `2f`
   here, once a member on the rules precommits in a round that fails.

## What is not said here

That a seed of one round is no share of another round's keys is a fact about the pads, which are a hash of the seed,
the round's index, the holder and the dealer. `Keys` takes it as given: it counts the seeds of one round. That `t` shares
give a key and fewer say nothing of it is `DsigReal.RoundKeySharing` (`opened_eq_secret`, `fewer_say_nothing`), for the
sharing polynomial over any field. The Rust tests try both
(`a_layer_opens_with_any_quorum_of_seeds_of_its_round_and_no_fewer`,
`six_rounds_of_locking_again_leave_the_batch_that_lost_sealed`).
-/

namespace PanZk.Zkvm.RoundKeyLayer

set_option autoImplicit false

open PanZk.Zkvm.FractalSolanaSquared (cnt cnt_le cnt_congr cnt_split cnt_and_or exists_of_cnt_pos)
open PanZk.Zkvm.SlotEncryption (cnt_mono)
open PanZk.Zkvm.BlindSequencing
open PanZk.Zkvm.LockOpens (honest_shares_open oneRound)

/-! ## 1. Seeds, and the keys of a round -/

/-- The seeds of one number that are out: round, member. -/
abbrev Seeds := Nat → Nat → Bool

/-- The sealing keys of round `r` are there: `t` members' seeds of that round are out. -/
abbrev Keys (n t : Nat) (S : Seeds) (r : Nat) : Prop := t ≤ cnt n (S r)

/-- **The seed rule.** A member that is not corrupt sends its seed of round `r` in a precommit of round `r`, and nowhere
else. -/
def SeedRule (corrupt : Nat → Bool) (V : Votes) (S : Seeds) : Prop :=
  ∀ i r, corrupt i = false → S r i = true → ∃ v, V.precommit r i v = true

/-- **The seed duty.** Its precommit of round `r` carries its seed of round `r`. -/
def SeedDuty (n : Nat) (corrupt : Nat → Bool) (V : Votes) (S : Seeds) : Prop :=
  ∀ i r v, i < n → corrupt i = false → V.precommit r i v = true → S r i = true

/-- Two sets of members with more than `n` between them share one. -/
theorem cnt_overlap (n : Nat) (A B : Nat → Bool) (h : n < cnt n A + cnt n B) : ∃ i, i < n ∧ A i = true ∧ B i = true := by
  have h1 := cnt_and_or n A B
  have h2 := cnt_le n (fun i => A i || B i)
  obtain ⟨i, hi, hs⟩ := exists_of_cnt_pos n (fun i => A i && B i) (by omega)
  simp only [Bool.and_eq_true] at hs
  exact ⟨i, hi, hs.1, hs.2⟩

section Layer

variable {n q t f : Nat} {corrupt : Nat → Bool} {V : Votes} {S : Seeds}

/-- In one round the members that are not corrupt precommit one batch. -/
theorem precommits_of_a_round_agree (hV : Follows n q corrupt V) (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q)
    {r i k v w : Nat} (hi : corrupt i = false) (hk : corrupt k = false) (a : V.precommit r i v = true)
    (b : V.precommit r k w = true) : v = w :=
  polka_unique hV hC hq (hV.precommit_polka i r v hi a) (hV.precommit_polka k r w hk b)

/-- **A round's keys take `t - f` precommits of that round for one batch**, by members that are not corrupt. -/
theorem keys_take_precommits_of_one_round (hV : Follows n q corrupt V) (hS : SeedRule corrupt V S)
    (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q) (ht : f < t) {r : Nat} (hk : Keys n t S r) :
    ∃ v, t - f ≤ cnt n (fun i => !corrupt i && V.precommit r i v) := by
  have hk' : t ≤ cnt n (S r) := hk
  have h := cnt_split n (S r) corrupt
  have h1 : t - f ≤ cnt n (fun i => S r i && !corrupt i) := by omega
  obtain ⟨i, _, hi⟩ := exists_of_cnt_pos n (fun i => S r i && !corrupt i) (by omega)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
  obtain ⟨v, hv⟩ := hS i r hi.2 hi.1
  refine ⟨v, Nat.le_trans h1 (cnt_mono n _ _ fun k _ hk => ?_)⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk ⊢
  obtain ⟨w, hw⟩ := hS k r hk.2 hk.1
  have e := precommits_of_a_round_agree hV hC hq hi.2 hk.2 hv hw
  exact ⟨hk.2, by rw [e]; exact hw⟩

/-- **Rounds do not add.** While no single round has `t - f` precommits for one batch by members that are not corrupt,
the keys of no round are there, in however many rounds each of them precommits. -/
theorem rounds_do_not_add (hV : Follows n q corrupt V) (hS : SeedRule corrupt V S) (hC : cnt n corrupt ≤ f)
    (hq : n + f + 1 ≤ 2 * q) (ht : f < t)
    (few : ∀ r v, cnt n (fun i => !corrupt i && V.precommit r i v) < t - f) (r : Nat) : ¬ Keys n t S r := fun hk => by
  obtain ⟨v, hv⟩ := keys_take_precommits_of_one_round hV hS hC hq ht hk
  have := few r v
  omega

/-- **The keys of a round are there exactly when `t` seeds of that one round are out**: those of the members that
precommitted the round's batch `v`, and what the corrupt ones sent. -/
theorem round_layer_opens_iff_quorum_in_one_round (hV : Follows n q corrupt V) (hS : SeedRule corrupt V S)
    (duty : SeedDuty n corrupt V S) (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q) {r v : Nat}
    (hp : Polka n q V r v) :
    Keys n t S r ↔ t ≤ cnt n (fun i => if corrupt i then S r i else V.precommit r i v) := by
  have e : cnt n (S r) = cnt n (fun i => if corrupt i then S r i else V.precommit r i v) :=
    cnt_congr n _ _ fun i hi => by
      show S r i = if corrupt i = true then S r i else V.precommit r i v
      cases hc : corrupt i with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hs : S r i with
        | true =>
          obtain ⟨w, hw⟩ := hS i r hc hs
          rw [polka_unique hV hC hq hp (hV.precommit_polka i r w hc hw)]
          exact hw.symm
        | false =>
          cases hpc : V.precommit r i v with
          | false => rfl
          | true => exact absurd ((duty i r v hi hc hpc).symm.trans hs) (by decide)
  show t ≤ cnt n (S r) ↔ _
  rw [e]

/-! ## 2. What a round's keys fix -/

/-- After `h` members that are not corrupt precommitted `v` in round `r`, with `n < q + h`, no round from `r` on has a
quorum's prevotes for another batch. -/
theorem polka_after_precommits (hV : Follows n q corrupt V) (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q)
    {r v h : Nat} (h0 : 0 < h) (hh : h ≤ cnt n (fun i => !corrupt i && V.precommit r i v)) (big : n < q + h) :
    ∀ r' w, r ≤ r' → Polka n q V r' w → v = w := by
  obtain ⟨i0, _, hi0⟩ := exists_of_cnt_pos n _ (Nat.lt_of_lt_of_le h0 hh)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi0
  have p0 : Polka n q V r v := hV.precommit_polka i0 r v hi0.1 hi0.2
  intro r'
  induction r' using Nat.strongRecOn with
  | ind r' ih =>
    intro w hr hw
    rcases Nat.eq_or_lt_of_le hr with e | lt
    · subst e
      exact polka_unique hV hC hq p0 hw
    · have hw' : q ≤ cnt n (fun i => V.prevote r' i w) := hw
      obtain ⟨i, _, a, b⟩ := cnt_overlap n (fun i => V.prevote r' i w) (fun i => !corrupt i && V.precommit r i v) (by omega)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at b
      have a' : V.prevote r' i w = true := a
      by_cases e : v = w
      · exact e
      · obtain ⟨r'', ge, lt', p⟩ := hV.locked i r r' v w b.1 lt b.2 a' e
        exact ih r'' lt' w ge p

/-- **What a round's keys open is of the one batch that the number can lock.** When the keys of round `r` are there,
`t - f` members that are not corrupt precommitted one batch `v` in round `r`, and every lock of the number, in a round
before `r` or after it, is of `v`. -/
theorem opened_layer_fixes_the_lock (hV : Follows n q corrupt V) (hS : SeedRule corrupt V S) (hC : cnt n corrupt ≤ f)
    (hq : n + f + 1 ≤ 2 * q) (hf : f < q) (ht : f < t) (hqt : n + f + 1 ≤ q + t) {r : Nat} (hk : Keys n t S r) :
    ∃ v, t - f ≤ cnt n (fun i => !corrupt i && V.precommit r i v) ∧ ∀ r' w, Locked n q V r' w → w = v := by
  obtain ⟨v, hv⟩ := keys_take_precommits_of_one_round hV hS hC hq ht hk
  refine ⟨v, hv, fun r' w hw => ?_⟩
  have h0 : 0 < t - f := by omega
  have big : n < q + (t - f) := by omega
  have pw := lock_has_polka hV hC hf hw
  rcases Nat.le_total r r' with le | le
  · exact (polka_after_precommits hV hC hq h0 hv big r' w le pw).symm
  · obtain ⟨i0, _, hi0⟩ := exists_of_cnt_pos n _ (Nat.lt_of_lt_of_le h0 hv)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi0
    exact polka_after_lock hV hC hq hf hw r v le (hV.precommit_polka i0 r v hi0.1 hi0.2)

/-! ## 3. The lock is its own opening -/

/-- **A lock whose precommits each carry their seed has the keys of its round**, at the lock's own count. -/
theorem lock_with_its_seeds_has_the_keys {r v : Nat} (hv : Locked n q V r v)
    (carried : ∀ i, i < n → V.precommit r i v = true → S r i = true) : Keys n q S r :=
  Nat.le_trans hv (cnt_mono n (fun i => V.precommit r i v) (S r) carried)

/-- **The lock's layers give every share but those of the bad layers.** `G i`: member `i`'s share of what batch `v` has
sealed is read from its layer. `bad i`: its layer holds nothing, or another batch's. -/
theorem lock_reads_all_but_the_bad_layers {bad G : Nat → Bool} {g r v : Nat} (hv : Locked n q V r v)
    (hB : cnt n bad ≤ g) (read : ∀ i, i < n → V.precommit r i v = true → bad i = false → G i = true) :
    q - g ≤ cnt n G := by
  have hv' : q ≤ cnt n (fun i => V.precommit r i v) := hv
  have h := cnt_split n (fun i => V.precommit r i v) bad
  have m : cnt n (fun i => V.precommit r i v && !bad i) ≤ cnt n G := cnt_mono n _ _ fun i hi hp => by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact read i hi hp.1 hp.2
  omega

/-- **With no message after the lock**, where the opening's threshold leaves room for the bad layers. At `T = q` that
is a lock all of whose layers are good. -/
theorem lock_opens_with_no_message {bad G : Nat → Bool} {g T r v : Nat} (hv : Locked n q V r v) (hB : cnt n bad ≤ g)
    (read : ∀ i, i < n → V.precommit r i v = true → bad i = false → G i = true) (hT : T + g ≤ q) : T ≤ cnt n G := by
  have := lock_reads_all_but_the_bad_layers hv hB read
  omega

/-- **And otherwise by one message.** The shares that the layers gave (`G`) count with those that the members give when
they are shown the lock (`R`, `LockOpens.ReleaseDuty`): when every member that is not corrupt and whose share no layer
gave gives it, the batch opens, for a threshold up to `n - f`. -/
theorem rest_comes_by_the_lock {G R : Nat → Bool} {T : Nat} (hC : cnt n corrupt ≤ f) (hT : T + f ≤ n)
    (gives : ∀ i, i < n → corrupt i = false → G i = false → R i = true) : T ≤ cnt n (fun i => G i || R i) :=
  honest_shares_open (S := fun _ _ i => G i || R i) (ρ := 0) (j := 0) hC hT fun i hi hc => by
    show (G i || R i) = true
    cases hg : G i with
    | true => rfl
    | false => rw [gives i hi hc hg]; rfl

end Layer

/-! ## 4. Teeth -/

/-- Member 3 is off the rules. -/
def relockCorrupt : Nat → Bool := fun i => decide (i = 3)

/-- Four rounds of one number. Batch `7` has a quorum's prevotes in rounds 0 and 2, and `8` in rounds 1 and 3. Member 0
sees those of round 0 in time and precommits `7`; member 1 those of round 2. In round 3 member 0, which may prevote `8`
after round 1's quorum for it, does, and `8` is locked by 0, 2 and 3. -/
def relock : Votes where
  prevote r i v := decide (r = 0 ∧ v = 7 ∧ (i = 0 ∨ i = 1 ∨ i = 3) ∨ r = 1 ∧ v = 8 ∧ (i = 1 ∨ i = 2 ∨ i = 3) ∨
    r = 2 ∧ v = 7 ∧ (i = 0 ∨ i = 1 ∨ i = 3) ∨ r = 3 ∧ v = 8 ∧ (i = 0 ∨ i = 2 ∨ i = 3))
  precommit r i v := decide (r = 0 ∧ v = 7 ∧ i = 0 ∨ r = 2 ∧ v = 7 ∧ i = 1 ∨ r = 3 ∧ v = 8 ∧ (i = 0 ∨ i = 2 ∨ i = 3))

/-- The seeds that are out: each precommit's, and all of member 3's. -/
def relockSeeds : Seeds := fun r i =>
  decide (i = 3) || decide (r = 0 ∧ i = 0 ∨ r = 2 ∧ i = 1 ∨ r = 3 ∧ (i = 0 ∨ i = 2))

theorem relock_follows : Follows 4 3 relockCorrupt relock where
  prevote_once i r v w _ a b := by
    simp only [relock, decide_eq_true_eq] at a b
    omega
  precommit_polka i r v _ a := by
    simp only [relock, decide_eq_true_eq] at a
    have h : r = 0 ∧ v = 7 ∨ r = 2 ∧ v = 7 ∨ r = 3 ∧ v = 8 := by omega
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  locked i r r' v w hc lt a b ne := by
    simp only [relockCorrupt, decide_eq_false_iff_not] at hc
    simp only [relock, decide_eq_true_eq] at a b
    have h : r = 0 ∧ r' = 3 ∧ w = 8 := by omega
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨1, by decide, by decide, by decide⟩

theorem relock_seed_rule : SeedRule relockCorrupt relock relockSeeds := fun i r hc hs => by
  simp only [relockCorrupt, decide_eq_false_iff_not] at hc
  simp only [relockSeeds, Bool.or_eq_true, decide_eq_true_eq] at hs
  have h : r = 0 ∧ i = 0 ∨ r = 2 ∧ i = 1 ∨ r = 3 ∧ i = 0 ∨ r = 3 ∧ i = 2 := by omega
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨7, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨8, by decide⟩

theorem relock_seed_duty : SeedDuty 4 relockCorrupt relock relockSeeds := fun i r v _ _ hp => by
  simp only [relock, decide_eq_true_eq] at hp
  simp only [relockSeeds, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- **A seed that leaves out the round opens what was given for a batch that lost.** In the four rounds of `relock`,
members 0 and 1 each put what they give for batch `7` into a precommit, in rounds 0 and 2, and `8` is locked in round 3.
With a seed for each round, rounds 0 and 2 have two seeds each of the three that make their keys, and round 3, the
lock's, has its own. With one seed for the number, sent with a member's first precommit of any round, all four members'
seeds are out, and so are the keys that what was given for `7` is under. -/
#tooth tooth_round_free_seed_opens_a_batch_that_lost :
    Follows 4 3 relockCorrupt relock ∧ SeedRule relockCorrupt relock relockSeeds ∧
      SeedDuty 4 relockCorrupt relock relockSeeds ∧ cnt 4 relockCorrupt ≤ 1 ∧
      (relock.precommit 0 0 7 = true ∧ relock.precommit 2 1 7 = true) ∧
      (Locked 4 3 relock 3 8 ∧ ∀ r, ¬ Locked 4 3 relock r 7) ∧
      (¬ Keys 4 3 relockSeeds 0 ∧ ¬ Keys 4 3 relockSeeds 2 ∧ Keys 4 3 relockSeeds 3) ∧
      3 ≤ cnt 4 (fun i => (List.range 4).any fun r => relockSeeds r i) :=
  ⟨relock_follows, relock_seed_rule, relock_seed_duty, by decide, by decide,
    ⟨by decide, fun r h => absurd
      (one_lock_per_seq relock_follows (f := 1) (by decide) (by decide) (by decide) h (show Locked 4 3 relock 3 8 by decide))
      (by decide)⟩,
    by decide, by decide⟩

theorem relock_keys_before_the_lock : ∀ r, r < 3 → ¬ Keys 4 3 relockSeeds r := fun r hr => by
  have h : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases h with rfl | rfl | rfl <;> decide

/-- **The premises hold together** in those four rounds: the keys of round 3 are there, two members on the rules
precommitted one batch in it, and every lock of the number is of that batch. -/
theorem relock_premises :
    (∃ v, 3 - 1 ≤ cnt 4 (fun i => !relockCorrupt i && relock.precommit 3 i v) ∧ ∀ r' w, Locked 4 3 relock r' w → w = v) ∧
      (Keys 4 3 relockSeeds 3 ↔
        3 ≤ cnt 4 (fun i => if relockCorrupt i then relockSeeds 3 i else relock.precommit 3 i 8)) ∧
      ∀ r, r < 3 → ¬ Keys 4 3 relockSeeds r :=
  ⟨opened_layer_fixes_the_lock relock_follows relock_seed_rule (f := 1) (by decide) (by decide) (by decide) (by decide)
      (by decide) (show Keys 4 3 relockSeeds 3 by decide),
    round_layer_opens_iff_quorum_in_one_round relock_follows relock_seed_rule relock_seed_duty (f := 1) (by decide)
      (by decide) (show Polka 4 3 relock 3 8 by decide),
    relock_keys_before_the_lock⟩

/-- Member 3 is off the rules, and member 2 votes by them. Batch `7` has a quorum's prevotes in round 0, which member 0
alone sees in time; `8` is prevoted and locked in round 1 by the three others. -/
def curiousVotes : Votes where
  prevote r i v := decide (r = 0 ∧ v = 7 ∧ (i = 0 ∨ i = 2 ∨ i = 3) ∨ r = 1 ∧ v = 8 ∧ (i = 1 ∨ i = 2 ∨ i = 3))
  precommit r i v := decide (r = 0 ∧ v = 7 ∧ i = 0 ∨ r = 1 ∧ v = 8 ∧ (i = 1 ∨ i = 2 ∨ i = 3))

/-- The seeds that are out: each precommit's, and every seed of members 2 and 3, whose memories are read. -/
def curiousSeeds : Seeds := fun r i => decide (2 ≤ i) || decide (r = 0 ∧ i = 0 ∨ r = 1 ∧ i = 1)

theorem curious_follows : Follows 4 3 relockCorrupt curiousVotes where
  prevote_once i r v w _ a b := by
    simp only [curiousVotes, decide_eq_true_eq] at a b
    omega
  precommit_polka i r v _ a := by
    simp only [curiousVotes, decide_eq_true_eq] at a
    have h : r = 0 ∧ v = 7 ∨ r = 1 ∧ v = 8 := by omega
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  locked i r r' v w _ lt a b _ := by
    simp only [curiousVotes, decide_eq_true_eq] at a b
    exfalso
    omega

theorem curious_seed_rule : SeedRule (fun i => decide (2 ≤ i)) curiousVotes curiousSeeds := fun i r hc hs => by
  simp only [decide_eq_false_iff_not] at hc
  simp only [curiousSeeds, Bool.or_eq_true, decide_eq_true_eq] at hs
  have h : r = 0 ∧ i = 0 ∨ r = 1 ∧ i = 1 := by omega
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨7, by decide⟩
  · exact ⟨8, by decide⟩

/-- **Two members that only read open what a third gave in a round that failed.** Of four members one is off the vote
rules, and member 2 keeps them but its seeds are read: `2f` members whose seeds of every round are out. Member 0's
precommit of batch `7` in round 0 is the third seed of that round, so what it gave for `7` is read, and `8` is locked.
With the lock's message alone (`LockOpens.early_read_takes_a_quorum`) reading early takes `2f + 1`. -/
#tooth tooth_two_curious_seats_read_a_round_that_failed :
    Follows 4 3 relockCorrupt curiousVotes ∧ SeedRule (fun i => decide (2 ≤ i)) curiousVotes curiousSeeds ∧
      cnt 4 (fun i => decide (2 ≤ i)) = 2 ∧ curiousVotes.precommit 0 0 7 = true ∧ Keys 4 3 curiousSeeds 0 ∧
      Locked 4 3 curiousVotes 1 8 ∧ ∀ r, ¬ Locked 4 3 curiousVotes r 7 :=
  ⟨curious_follows, curious_seed_rule, by decide, by decide, by decide, by decide,
    fun r h => absurd
      (one_lock_per_seq curious_follows (f := 1) (by decide) (by decide) (by decide) h (show Locked 4 3 curiousVotes 1 8 by decide))
      (by decide)⟩

/-- **A layer of nothing costs one message.** Four members, the last off the rules: it signs the lock of batch `7` with
members 0 and 1, and its layer holds nothing. The layers give two shares of three, and member 2, which did not sign,
gives the third when it is shown the lock. -/
theorem a_bad_layer_costs_one_message :
    let V := oneRound fun i v => (i == 0 || i == 1 || i == 3) && v == 7
    let G : Nat → Bool := fun i => i == 0 || i == 1
    Locked 4 3 V 0 7 ∧ ¬ 3 ≤ cnt 4 G ∧ 3 ≤ cnt 4 (fun i => G i || i == 2) := by
  decide

#assert_std_axioms cnt_overlap precommits_of_a_round_agree keys_take_precommits_of_one_round rounds_do_not_add
  round_layer_opens_iff_quorum_in_one_round polka_after_precommits opened_layer_fixes_the_lock
  lock_with_its_seeds_has_the_keys lock_reads_all_but_the_bad_layers lock_opens_with_no_message rest_comes_by_the_lock
  relock_follows relock_seed_rule relock_seed_duty tooth_round_free_seed_opens_a_batch_that_lost relock_keys_before_the_lock relock_premises
  curious_follows curious_seed_rule tooth_two_curious_seats_read_a_round_that_failed a_bad_layer_costs_one_message

end PanZk.Zkvm.RoundKeyLayer
