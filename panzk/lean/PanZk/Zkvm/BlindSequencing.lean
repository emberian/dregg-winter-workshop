-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.FractalSolanaSquared
import PanZk.Zkvm.SolanaSquaredL2
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# Blind sequencing: orders sealed to a round of the committee, opened by the batch it locks

A user seals an order to `t` of the `n` members' keys for one ticket of one round `(instance, seq, round)`. The
sequencer orders ciphertexts. The members lock one batch in two votes, and only then hand out what opens the
batch's tickets.

1. **The lock** (`one_lock_per_seq`). A member prevotes one batch in a round, precommits a batch that a quorum
   prevoted, and after precommitting prevotes another batch only on a later quorum of prevotes for it (Tendermint's
   rule). Then all rounds of one sequence number lock at most one batch, with `f` corrupt members and
   `n + f + 1 ≤ 2q`.
   So a promise of the locked batch's header is kept whatever anybody does (`promise_of_the_lock_is_kept`), and an operator
   that promises only those is never convicted of a broken one (`honest_operator_breaks_no_promise`).
2. **The release** (`opened_was_locked`, `no_cross_round_share_leak`, `excluded_order_stays_sealed`). A member hands
   out its share of a ticket's key once it holds the lock of a batch with that ticket, and its keys differ by
   round and by ticket. So an order the locked batch left out has at most `f < t` shares of its key handed out, and
   so has everything sealed to a round whose batch did not lock, whatever is handed out for the round that did.
   `tooth_key_without_round_opens_a_failed_proposal`, `tooth_key_without_ticket_opens_an_excluded_order` and
   `tooth_without_the_lock_rule_two_batches_open` drop one part each.
   `tooth_round_free_tag_harvests_undecided_batch` (`FractalSolanaSquared`) is the case of shares that ride on votes.
3. **The opening** (`opening_is_everyones`). Whoever opens a ciphertext makes it again from the key it finds and
   compares. Any two qualified sets of shares then give one plaintext, or none.
4. **The settlement** (`blind_batch_is_a_kernel_batch`, `garbage_changes_nothing`, `blind_batch_conserves`,
   `opened_batch_is_a_kernel_batch`). Fees are charged first, by transactions everyone reads before the vote. A fee that does not run
   all the same leaves its order out and stops nothing. An order that opens to nothing, or to an action the
   kernel refuses, leaves the state as it is. What is settled is a batch of the kernel like any other.
-/

namespace PanZk.Zkvm.BlindSequencing

set_option autoImplicit false

open PanZk.Zkvm.FractalSolanaSquared (cnt cnt_split quorum_honest_overlap exists_of_cnt_pos)

/-! ## 1. The lock -/

/-- The votes of one sequence number: round, member, batch. A corrupt member may vote for several. -/
structure Votes where
  prevote : Nat → Nat → Nat → Bool
  precommit : Nat → Nat → Nat → Bool

/-- A quorum prevoted batch `v` in round `r`. -/
abbrev Polka (n q : Nat) (V : Votes) (r v : Nat) : Prop := q ≤ cnt n (fun i => V.prevote r i v)

/-- A quorum precommitted batch `v` in round `r`: the lock certificate. -/
abbrev Locked (n q : Nat) (V : Votes) (r v : Nat) : Prop := q ≤ cnt n (fun i => V.precommit r i v)

/-- What the members that are not corrupt do. -/
structure Follows (n q : Nat) (corrupt : Nat → Bool) (V : Votes) : Prop where
  prevote_once : ∀ i r v w, corrupt i = false → V.prevote r i v = true → V.prevote r i w = true → v = w
  precommit_polka : ∀ i r v, corrupt i = false → V.precommit r i v = true → Polka n q V r v
  locked : ∀ i r r' v w, corrupt i = false → r < r' → V.precommit r i v = true → V.prevote r' i w = true → v ≠ w →
    ∃ r'', r ≤ r'' ∧ r'' < r' ∧ Polka n q V r'' w

section Lock

variable {n q f : Nat} {corrupt : Nat → Bool} {V : Votes}

theorem polka_unique (hV : Follows n q corrupt V) (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q) {r v w : Nat}
    (hv : Polka n q V r v) (hw : Polka n q V r w) : v = w := by
  obtain ⟨i, _, h₁, h₂, hc⟩ := quorum_honest_overlap n q f _ _ corrupt hv hw hC hq
  exact hV.prevote_once i r v w hc h₁ h₂

/-- A lock is by an honest member at least, so its batch was prevoted by a quorum. -/
theorem lock_has_polka (hV : Follows n q corrupt V) (hC : cnt n corrupt ≤ f) (hf : f < q) {r v : Nat}
    (hv : Locked n q V r v) : Polka n q V r v := by
  have h := cnt_split n (fun i => V.precommit r i v) corrupt
  obtain ⟨i, _, hi⟩ := exists_of_cnt_pos n (fun i => V.precommit r i v && !corrupt i) (by omega)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
  exact hV.precommit_polka i r v hi.2 hi.1

/-- After a lock no later round prevotes another batch by a quorum. -/
theorem polka_after_lock (hV : Follows n q corrupt V) (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q) (hf : f < q)
    {r v : Nat} (hv : Locked n q V r v) : ∀ r' w, r ≤ r' → Polka n q V r' w → v = w := by
  intro r'
  induction r' using Nat.strongRecOn with
  | ind r' ih =>
    intro w hr hw
    rcases Nat.eq_or_lt_of_le hr with e | lt
    · subst e
      exact polka_unique hV hC hq (lock_has_polka hV hC hf hv) hw
    · obtain ⟨i, _, h₁, h₂, hc⟩ := quorum_honest_overlap n q f _ _ corrupt hv hw hC hq
      by_cases e : v = w
      · exact e
      · obtain ⟨r'', ge, lt', p⟩ := hV.locked i r r' v w hc lt h₁ h₂ e
        exact ih r'' lt' w ge p

/-- **One sequence number locks one batch**, over all of its rounds. -/
theorem one_lock_per_seq (hV : Follows n q corrupt V) (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q) (hf : f < q)
    {r r' v w : Nat} (hv : Locked n q V r v) (hw : Locked n q V r' w) : v = w := by
  rcases Nat.le_total r r' with h | h
  · exact polka_after_lock hV hC hq hf hv r' w h (lock_has_polka hV hC hf hw)
  · exact (polka_after_lock hV hC hq hf hw r v h (lock_has_polka hV hC hf hv)).symm

/-- **What members sign of a header**: it is the one that a locked batch makes (`make`: the batch opens to one list of actions,
`opening_is_everyones`, and the state before it is settled). -/
def SignsLocked (n q : Nat) (corrupt : Nat → Bool) (V : Votes) (make : Nat → Nat) (S : Nat → Nat → Bool) : Prop :=
  ∀ i d, corrupt i = false → S i d = true → ∃ r v, Locked n q V r v ∧ d = make v

/-- **A promise of the locked batch's header is kept**: no other header of the number has a quorum's signatures, so L1 settles none. -/
theorem promise_of_the_lock_is_kept {make : Nat → Nat} {S : Nat → Nat → Bool} (hV : Follows n q corrupt V)
    (hS : SignsLocked n q corrupt V make S) (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q) (hf : f < q) {r v d : Nat}
    (hv : Locked n q V r v) (hd : q ≤ cnt n (fun i => S i d)) : d = make v := by
  have h := cnt_split n (fun i => S i d) corrupt
  obtain ⟨i, _, hi⟩ := exists_of_cnt_pos n (fun i => S i d && !corrupt i) (by omega)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
  obtain ⟨r', w, hw, e⟩ := hS i d hi.2 hi.1
  rw [e, one_lock_per_seq hV hC hq hf hv hw]

open PanZk.Zkvm.FractalSolanaSquared (Signed Preconf ChainView judge)

/-- **An honest operator breaks no promise.** It promises the header of a batch it holds the lock of, and L1 settles what a
quorum signed; then its promises convict it only by a forgery, whatever the sequencer's rivals, the provers and `f` members do.

The votes and the signatures of one number are one committee's. A hand-off in between would leave the number to members
that did not see the lock, so the outgoing ones sign none while a locked batch is not settled. -/
theorem honest_operator_breaks_no_promise {make : Nat → Nat → Nat → Nat} {S : Nat → Nat → Nat → Nat → Bool} {W : Nat → Nat → Votes}
    (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q) (hf : f < q) (hV : ∀ inst seq, Follows n q corrupt (W inst seq))
    (hS : ∀ inst seq, SignsLocked n q corrupt (W inst seq) (make inst seq) (S inst seq)) (c : ChainView)
    (l1 : ∀ inst seq d, c.settledDigest inst seq = some d → q ≤ cnt n (fun i => S inst seq i d)) (log : List Signed)
    (honest : ∀ p, Signed.preconf p ∈ log → ∃ r v, Locked n q (W p.instanceId p.seq) r v ∧ p.digest = make p.instanceId p.seq v)
    (verify : Signed → Bool) (stripOk : Nat → Nat → Nat → Bool) (p : Preconf)
    (h : judge verify stripOk c (.brokenPreconf p) = true) : verify (.preconf p) = true ∧ Signed.preconf p ∉ log := by
  simp only [judge, Bool.and_eq_true] at h
  refine ⟨h.1, fun m => ?_⟩
  obtain ⟨r, v, hv, e⟩ := honest p m
  have h2 := h.2
  split at h2
  · cases h2
  · next d hd => simp [e, promise_of_the_lock_is_kept (hV _ _) (hS _ _) hC hq hf hv (l1 _ _ d hd)] at h2

end Lock

/-! ## 2. The release -/

/-- The shares handed out: round, ticket, member. A corrupt member hands out what it likes. -/
abbrev Shares := Nat → Nat → Nat → Bool

/-- The key of ticket `j` of round `r` opens: `t` members handed out their shares of it. -/
abbrev Opens (n t : Nat) (S : Shares) (r j : Nat) : Prop := t ≤ cnt n (S r j)

/-- **The release rule.** A member that is not corrupt hands out its share of ticket `j` of round `ρ` only when a batch
that holds that ticket is locked. `holds v ρ j` is the ticket list the batch `v` commits to, with the round its orders
were sealed to: a batch that a quorum prevoted and that did not lock may be proposed again in a later round, sealed as
it was. -/
def ReleaseRule (n q : Nat) (corrupt : Nat → Bool) (V : Votes) (holds : Nat → Nat → Nat → Bool) (S : Shares) : Prop :=
  ∀ i ρ j, corrupt i = false → S ρ j i = true → ∃ r v, Locked n q V r v ∧ holds v ρ j = true

section Release

variable {n q t f : Nat} {corrupt : Nat → Bool} {V : Votes} {holds : Nat → Nat → Nat → Bool} {S : Shares}

/-- What opens was locked, in a batch with its ticket. So nothing opens before the lock, and the sequencer that orders
the ciphertexts and the members that vote read none of them. -/
theorem opened_was_locked (hS : ReleaseRule n q corrupt V holds S) (hC : cnt n corrupt ≤ f) (ht : f < t) {ρ j : Nat}
    (ho : Opens n t S ρ j) : ∃ r v, Locked n q V r v ∧ holds v ρ j = true := by
  have h := cnt_split n (S ρ j) corrupt
  obtain ⟨i, _, hi⟩ := exists_of_cnt_pos n (fun i => S ρ j i && !corrupt i) (by unfold Opens at ho; omega)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
  exact hS i ρ j hi.2 hi.1

/-- What no locked batch holds has the corrupt members' shares alone. -/
theorem unheld_shares (hS : ReleaseRule n q corrupt V holds S) (hC : cnt n corrupt ≤ f) {ρ j : Nat}
    (hr : ∀ r v, Locked n q V r v → holds v ρ j = false) : cnt n (S ρ j) ≤ f := by
  have h := cnt_split n (S ρ j) corrupt
  rcases Nat.eq_zero_or_pos (cnt n fun i => S ρ j i && !corrupt i) with z | p
  · omega
  · obtain ⟨i, _, hi⟩ := exists_of_cnt_pos n _ p
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
    obtain ⟨r, v, hv, hj⟩ := hS i ρ j hi.2 hi.1
    rw [hr r v hv] at hj
    cases hj

/-- **An order the locked batch left out stays sealed**: at most the `f` corrupt members' shares of its key exist, in
whatever round it was sealed to and whatever is handed out for other keys. -/
theorem excluded_order_stays_sealed (hV : Follows n q corrupt V) (hS : ReleaseRule n q corrupt V holds S)
    (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q) (hf : f < q) (ht : f < t) {r v ρ j : Nat} (hv : Locked n q V r v)
    (hj : holds v ρ j = false) : cnt n (S ρ j) ≤ f ∧ ¬ Opens n t S ρ j := by
  have h := unheld_shares (j := j) hS hC (ρ := ρ) fun r' w hw => by rw [← one_lock_per_seq hV hC hq hf hv hw]; exact hj
  exact ⟨h, fun ho => by unfold Opens at ho; omega⟩

/-- **Shares of one round do not add to another's.** Orders proposed in round `ρ` and, after it failed, sealed anew for
the batch that locks: of every key of round `ρ` there are at most `f < t` shares, whatever the members hand out for
the round that locked. -/
theorem no_cross_round_share_leak (hV : Follows n q corrupt V) (hS : ReleaseRule n q corrupt V holds S)
    (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q) (hf : f < q) (ht : f < t) {r v ρ ρ' : Nat} (hv : Locked n q V r v)
    (one : ∀ σ j, holds v σ j = true → σ = ρ') (ne : ρ ≠ ρ') (j : Nat) : cnt n (S ρ j) ≤ f ∧ ¬ Opens n t S ρ j := by
  refine excluded_order_stays_sealed hV hS hC hq hf ht hv ?_
  cases h : holds v ρ j with
  | false => rfl
  | true => exact absurd (one ρ j h) ne

/-- The honest members of a quorum are enough to open what it locked. -/
theorem locked_batch_opens (hC : cnt n corrupt ≤ f) (ht : t + f ≤ q) {r v ρ j : Nat} (hv : Locked n q V r v)
    (all : ∀ i, corrupt i = false → V.precommit r i v = true → S ρ j i = true) : Opens n t S ρ j := by
  have h := cnt_split n (fun i => V.precommit r i v) corrupt
  have m : ∀ (k : Nat) (a b : Nat → Bool), (∀ i, a i = true → b i = true) → cnt k a ≤ cnt k b := by
    intro k a b hab
    induction k with
    | zero => exact Nat.le_refl 0
    | succ k ih =>
      simp only [cnt]
      have := hab k
      cases ha : a k <;> cases hb : b k <;> simp_all <;> omega
  have := m n (fun i => V.precommit r i v && !corrupt i) (S ρ j) fun i hi => by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
    exact all i hi.2 hi.1
  unfold Opens
  omega

end Release

/-! ### Teeth

Four members, member 3 corrupt, quorum 3, threshold 2. Batch `7` has ticket 5; batch `8` has ticket 6. Round 0
proposes `7` and two members see it in time, round 1 locks `8`. -/

def toyCorrupt : Nat → Bool := fun i => decide (i = 3)
def toyHolds : Nat → Nat → Nat → Bool := fun v ρ j => decide (v = 7 ∧ ρ = 0 ∧ j = 5 ∨ v = 8 ∧ ρ = 1 ∧ j = 6)
def toyVotes : Votes where
  prevote r i v := decide (r = 0 ∧ v = 7 ∧ i < 2 ∨ r = 1 ∧ v = 8 ∧ i < 3)
  precommit r i v := decide (r = 1 ∧ v = 8 ∧ i < 3)
/-- Every member's share of the locked batch's ticket, and the corrupt member's of everything. -/
def toyShares : Shares := fun r j i => toyCorrupt i || decide (r = 1 ∧ j = 6)

/-- **Keys that leave out the round open a batch nobody locked.** Order 5 was in round 0's proposal alone. With a key
for each round it has the corrupt member's share and stays shut. With one key for the sequence number, what the
members hand out for round 1's lock opens it. -/
#tooth tooth_key_without_round_opens_a_failed_proposal :
    (¬ Locked 4 3 toyVotes 0 7 ∧ Locked 4 3 toyVotes 1 8) ∧ ¬ Opens 4 2 toyShares 0 5 ∧
      2 ≤ cnt 4 (fun i => (List.range 2).any fun r => (List.range 8).any fun j => toyShares r j i) := by
  decide

/-- **Keys that leave out the ticket open an order the batch excluded.** Ticket 5 is sealed to round 1 too, and the
sequencer leaves it out of `8`. One seed for the round opens it with the rest. -/
#tooth tooth_key_without_ticket_opens_an_excluded_order :
    (Locked 4 3 toyVotes 1 8 ∧ toyHolds 8 1 5 = false) ∧ ¬ Opens 4 2 toyShares 1 5 ∧
      2 ≤ cnt 4 (fun i => (List.range 8).any fun j => toyShares 1 j i) := by
  decide

/-- Members that prevote once a round and precommit what a quorum prevoted, and forget it in the next round. -/
def forgetful : Votes where
  prevote r i v := decide ((r = 0 ∧ v = 7 ∨ r = 1 ∧ v = 8) ∧ i < 3)
  precommit r i v := decide ((r = 0 ∧ v = 7 ∨ r = 1 ∧ v = 8) ∧ i < 3)

/-- **Without the lock rule two batches lock**, and the orders of both are opened where one is settled. -/
#tooth tooth_without_the_lock_rule_two_batches_open :
    Locked 4 3 forgetful 0 7 ∧ Locked 4 3 forgetful 1 8 ∧ Polka 4 3 forgetful 0 7 ∧ Polka 4 3 forgetful 1 8 ∧
      (∀ i ∈ [0, 1, 2, 3], ∀ r ∈ [0, 1], ∀ v ∈ [7, 8], ∀ w ∈ [7, 8], forgetful.prevote r i v = true → forgetful.prevote r i w = true → v = w) := by
  decide

/-! ## 3. The opening -/

/-- An envelope: the wraps a key makes, one a member, how a set of them gives the key back, and the body. -/
structure Envelope (K W B M : Type) where
  wrap : K → Nat → W
  recombine : (Nat → Option W) → Option K
  body : K → B → Option M

section Opening

variable {K W B M : Type} [DecidableEq W]

/-- The wraps the members of `A` can read. -/
def seen (n : Nat) (w : Nat → W) (A : Nat → Bool) : Nat → Option W := fun i => if i < n ∧ A i = true then some (w i) else none

/-- Open with the shares of `A`: recombine, make the ciphertext again and compare, and only then read the body. -/
def openWith (env : Envelope K W B M) (n : Nat) (w : Nat → W) (b : B) (A : Nat → Bool) : Option M :=
  match env.recombine (seen n w A) with
  | none => none
  | some k => if ∀ i, i < n → env.wrap k i = w i then env.body k b else none

/-- `t` members give the key back from the wraps it makes. -/
def Recombines (env : Envelope K W B M) (n t : Nat) : Prop :=
  ∀ k A, t ≤ cnt n A → env.recombine (seen n (env.wrap k) A) = some k

omit [DecidableEq W] in
theorem seen_congr {n : Nat} {w w' : Nat → W} (h : ∀ i, i < n → w i = w' i) (A : Nat → Bool) : seen n w A = seen n w' A := by
  funext i
  unfold seen
  split
  · rename_i c; rw [h i c.1]
  · rfl

/-- **Every opener reads the same**: two sets of `t` valid shares open a ciphertext to one message, or both to none,
whoever made it. A garbled order is garbled for everyone. -/
theorem opening_is_everyones {env : Envelope K W B M} {n t : Nat} (rc : Recombines env n t) (w : Nat → W) (b : B)
    {A A' : Nat → Bool} (hA : t ≤ cnt n A) (hA' : t ≤ cnt n A') : openWith env n w b A = openWith env n w b A' := by
  by_cases h : ∃ k, ∀ i, i < n → env.wrap k i = w i
  · obtain ⟨k, hk⟩ := h
    have r : ∀ C, t ≤ cnt n C → openWith env n w b C = env.body k b := by
      intro C hC
      have e : env.recombine (seen n w C) = some k := by rw [← seen_congr hk C]; exact rc k C hC
      unfold openWith
      rw [e]
      simp only [ite_eq_left hk]
    rw [r A hA, r A' hA']
  · have r : ∀ C, openWith env n w b C = none := by
      intro C
      unfold openWith
      split
      · rfl
      · rename_i k _
        rw [ite_eq_right fun hk => h ⟨k, hk⟩]
    rw [r A, r A']

/-- One key to each member: the least envelope, for the tooth. -/
def copies : Envelope Nat Nat Unit Nat where
  wrap k _ := k
  recombine s := (s 0).or (s 1)
  body k _ := some k

/-- **Without the comparison** a sender that wraps `1` for one member and `2` for another has one order read two ways. -/
#tooth tooth_unchecked_opening_splits_the_members :
    let w : Nat → Nat := fun i => i + 1
    (copies.recombine (seen 2 w (· == 0))) = some 1 ∧ (copies.recombine (seen 2 w (· == 1))) = some 2 ∧
      openWith copies 2 w () (· == 0) = none ∧ openWith copies 2 w () (· == 1) = none := by
  decide

end Opening

/-! ## 4. The settlement -/

section Settlement

open PanZk.Zkvm.SolanaSquared

variable {P : Type} (cfg : Config) (be : Backend P)

/-- An opened order: nothing where it did not open to an action. The kernel's refusal is no order either. -/
def settleOrder (s : L2State) : Option (Action P) → L2State
  | none => s
  | some a => (apply cfg be s a).getD s

def settleOrders (s : L2State) (os : List (Option (Action P))) : L2State := os.foldl (settleOrder cfg be) s

/-- A blind batch: its fees, which everyone read before the vote, then its orders as they open. -/
def blindBatch (s : L2State) (fees : List (Action P)) (os : List (Option (Action P))) : Option L2State :=
  (applyAll cfg be s fees).map fun s₁ => settleOrders cfg be s₁ os

theorem applyAll_append (xs ys : List (Action P)) : ∀ s : L2State,
    applyAll cfg be s (xs ++ ys) = (applyAll cfg be s xs).bind fun t => applyAll cfg be t ys := by
  induction xs with
  | nil => intro s; rfl
  | cons a xs ih =>
    intro s
    simp only [List.cons_append, applyAll]
    cases apply cfg be s a with
    | none => rfl
    | some t => exact ih t

/-- The orders that settle are actions of the kernel, in their order. -/
theorem settled_orders_are_actions : ∀ (os : List (Option (Action P))) (s : L2State),
    ∃ acts : List (Action P), acts.Sublist (os.filterMap id) ∧ applyAll cfg be s acts = some (settleOrders cfg be s os)
  | [], s => ⟨[], List.Sublist.refl _, rfl⟩
  | none :: os, s => settled_orders_are_actions os s
  | some a :: os, s => by
    cases h : apply cfg be s a with
    | none =>
      obtain ⟨acts, sub, e⟩ := settled_orders_are_actions os s
      refine ⟨acts, sub.cons _, ?_⟩
      simpa only [settleOrders, List.foldl_cons, settleOrder, h, Option.getD_none] using e
    | some t =>
      obtain ⟨acts, sub, e⟩ := settled_orders_are_actions os t
      refine ⟨a :: acts, sub.cons_cons _, ?_⟩
      simpa only [applyAll, h, settleOrders, List.foldl_cons, settleOrder, Option.getD_some] using e

/-- **A blind batch is a batch of the kernel**: the fees and the orders that settle, and nothing else. So its proof,
its settlement on L1 and its court are those of any batch. It is refused only when a fee is, which is known before
the vote: no order, however it opens, stops it. -/
theorem blind_batch_is_a_kernel_batch {s s₁ : L2State} {fees : List (Action P)} (hf : applyAll cfg be s fees = some s₁)
    (os : List (Option (Action P))) :
    ∃ s' acts, blindBatch cfg be s fees os = some s' ∧ acts.Sublist (os.filterMap id) ∧
      applyAll cfg be s (fees ++ acts) = some s' := by
  obtain ⟨acts, sub, e⟩ := settled_orders_are_actions cfg be os s₁
  refine ⟨settleOrders cfg be s₁ os, acts, ?_, sub, ?_⟩
  · simp only [blindBatch, hf, Option.map_some]
  · rw [applyAll_append, hf]; exact e

/-- **Garbage changes nothing**: a batch with an order that opens to nothing settles as the batch without it. Its
sender paid the fee, and paid no more. -/
theorem garbage_changes_nothing (s : L2State) (fees : List (Action P)) (os os' : List (Option (Action P))) :
    blindBatch cfg be s fees (os ++ none :: os') = blindBatch cfg be s fees (os ++ os') := by
  simp only [blindBatch, settleOrders, List.foldl_append, List.foldl_cons, settleOrder]

/-- Charge the fee of each order, in their order. An order whose fee the kernel refuses is left out. -/
def charge (s : L2State) : List (Action P × Option (Action P)) → L2State × List (Option (Action P))
  | [] => (s, [])
  | (f, o) :: l =>
    match apply cfg be s f with
    | some t => ((charge t l).1, o :: (charge t l).2)
    | none => charge s l

/-- What a node makes of a locked batch (`assemble`): the fees, then the orders that paid. A member need not have run the fees before it voted. -/
def openedBatch (s : L2State) (l : List (Action P × Option (Action P))) : L2State := settleOrders cfg be (charge cfg be s l).1 (charge cfg be s l).2

theorem charge_actions : ∀ (l : List (Action P × Option (Action P))) (s : L2State),
    ∃ acts : List (Action P), acts.Sublist (l.map (·.1)) ∧ applyAll cfg be s acts = some (charge cfg be s l).1 ∧
      (charge cfg be s l).2.Sublist (l.map (·.2))
  | [], s => ⟨[], List.Sublist.refl _, rfl, List.Sublist.refl _⟩
  | (f, o) :: l, s => by
    cases h : apply cfg be s f with
    | none =>
      obtain ⟨acts, sub, e, os⟩ := charge_actions l s
      refine ⟨acts, sub.cons _, ?_, ?_⟩
      · simpa only [charge, h] using e
      · simpa only [charge, h, List.map_cons] using List.Sublist.cons o os
    | some t =>
      obtain ⟨acts, sub, e, os⟩ := charge_actions l t
      refine ⟨f :: acts, sub.cons_cons _, ?_, ?_⟩
      · simpa only [applyAll, h, charge] using e
      · simpa only [charge, h, List.map_cons] using List.Sublist.cons_cons o os

/-- **A locked batch always settles**, whatever fees and orders it has: it is a batch of the kernel, of some of the fees and then some of
the orders. So no fee that turns out not to run leaves its number without a batch. -/
theorem opened_batch_is_a_kernel_batch (s : L2State) (l : List (Action P × Option (Action P))) :
    ∃ paid acts : List (Action P), paid.Sublist (l.map (·.1)) ∧ acts.Sublist ((l.map (·.2)).filterMap id) ∧
      applyAll cfg be s (paid ++ acts) = some (openedBatch cfg be s l) := by
  obtain ⟨paid, sub, e, os⟩ := charge_actions cfg be l s
  obtain ⟨acts, sub', e'⟩ := settled_orders_are_actions cfg be (charge cfg be s l).2 (charge cfg be s l).1
  exact ⟨paid, acts, sub, sub'.trans (os.filterMap id), by rw [applyAll_append, e]; exact e'⟩

/-- **An order that does not pay does nothing**: the batch is the one without it. -/
theorem unpaid_order_changes_nothing (s : L2State) {f : Action P} (h : apply cfg be s f = none) (o : Option (Action P))
    (l : List (Action P × Option (Action P))) : openedBatch cfg be s ((f, o) :: l) = openedBatch cfg be s l := by
  simp only [openedBatch, charge, h]

/-- Where every fee runs it is `blindBatch`. -/
theorem opened_batch_of_paid : ∀ (l : List (Action P × Option (Action P))) {s s₁ : L2State}, applyAll cfg be s (l.map (·.1)) = some s₁ →
    blindBatch cfg be s (l.map (·.1)) (l.map (·.2)) = some (openedBatch cfg be s l) := by
  have all : ∀ (l : List (Action P × Option (Action P))) {s s₁ : L2State}, applyAll cfg be s (l.map (·.1)) = some s₁ → charge cfg be s l = (s₁, l.map (·.2)) := by
    intro l
    induction l with
    | nil => intro s s₁ h; cases h; rfl
    | cons x l ih =>
      intro s s₁ h
      obtain ⟨f, o⟩ := x
      simp only [List.map_cons, applyAll] at h
      cases e : apply cfg be s f with
      | none => rw [e] at h; cases h
      | some t => rw [e] at h; simp only [charge, e, ih h, List.map_cons]
  intro l s s₁ h
  simp only [blindBatch, h, Option.map_some, openedBatch, all l h]

/-- Of every asset that the vault counts, a blind batch changes what the ledger holds by what the vault took in and paid out. -/
theorem blind_batch_conserves {s s' : L2State} {fees : List (Action P)} {os : List (Option (Action P))}
    (h : blindBatch cfg be s fees os = some s') (a : Asset) (k : cfg.counted a = true) :
    supply s' a - supply s a = net s'.vault a - net s.vault a := by
  cases hf : applyAll cfg be s fees with
  | none => simp only [blindBatch, hf, Option.map_none] at h; cases h
  | some s₁ =>
    obtain ⟨t, acts, e, _, run⟩ := blind_batch_is_a_kernel_batch cfg be hf os
    rw [e] at h
    obtain rfl := Option.some.inj h
    exact solanaSquared_zero_inflation a _ run

end Settlement

/-! ## The names of keys -/

/-- The lane of a round: `pqtr`'s schedule numbers an epoch's lanes by 64 bits, a sequence number's rounds in the low
eight. -/
def lane (seq round : Nat) : Nat := seq * 256 + round

theorem lane_injective {s s' r r' : Nat} (hr : r < 256) (hr' : r' < 256) (h : lane s r = lane s' r') : s = s' ∧ r = r' := by
  unfold lane at h; omega

/-- Rounds past the low byte would share a key with the next sequence number. -/
#tooth tooth_a_wide_round_is_another_seqs_lane : lane 1 256 = lane 2 0 := by decide

#assert_std_axioms polka_unique lock_has_polka polka_after_lock one_lock_per_seq promise_of_the_lock_is_kept
  honest_operator_breaks_no_promise opened_was_locked unheld_shares
  no_cross_round_share_leak excluded_order_stays_sealed locked_batch_opens opening_is_everyones
  settled_orders_are_actions blind_batch_is_a_kernel_batch garbage_changes_nothing blind_batch_conserves
  charge_actions opened_batch_is_a_kernel_batch unpaid_order_changes_nothing opened_batch_of_paid lane_injective tooth_key_without_round_opens_a_failed_proposal tooth_key_without_ticket_opens_an_excluded_order
  tooth_without_the_lock_rule_two_batches_open tooth_unchecked_opening_splits_the_members
  tooth_a_wide_round_is_another_seqs_lane

end PanZk.Zkvm.BlindSequencing
