-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.WindOut
import PanZk.Zkvm.SolanaSquaredBook.Pays

/-!
# The boundary between a ledger and the one above it

What crosses is a `Crossing`, either way: `n` lamports for `to`, of a kind, with the digest of what comes along. A ledger's entries wait in a
queue above it, and its batches take them in order; its exits are claimed above. This file is that queue with a clock (`Port`): an entry has
the slot its waiting is counted from, and **no batch settles that leaves behind an entry older than the window** (`Acts.settle`, `bridge.rs`'s `settle`).
That slot is the one it was made in, or `gap` slots after the one before it is counted from, if that is later (`Port.counts`). So whoever makes many entries
has them wait, and whoever comes after, for `gap` slots each; and a settler who takes entries as fast as one in `gap` slots is never refused, whatever is sent.

* `taken_or_returned`: from `window + lease + wind` slots after it was made (in a vault whose first slot is still to come: after that slot), an entry has been taken in by a batch, or was given back, or
  whoever asks has it back at once, by two instructions that ask nobody. The sender can add that slot up when it sends. The rule on batches is one
  comparison: the slots of a queue only grow, so the oldest entry left behind speaks for all.
* `many_entries_stop_nobody`: a settler that has kept up, and whose next batch takes as many entries as the slots between two batches have gaps, settles it, and has
  kept up again; whoever sent whatever in between. `tooth_many_entries_stop_a_vault_without_gaps`: with no gap, more entries in one slot than a window of batches takes stop every batch.
* `lag_is_paid_off`, `the_other_half_is_time`, `pressed_are_bounded`: a settler that waits for its allowance (`SettlingPurse`), but settles whatever it is when the oldest entry has waited for half of
  the window, may be away for the other half and goes on; and strangers make it settle one batch more in `most` gaps by that, after half a window. `tooth_too_far_behind_for_any_batch`: without it their entries
  stop the vault.
* `port_solvent`, `port_once`: what the port holds is what waits, what is owed and what the ledger below holds; nothing is paid or
  given back twice, and nothing both.
* `calls_answered` (`Pays.lean`): an entry that is a call, once taken, ran in that batch as the message its sender signed, or went back in it.
* `read_true`, `ran_true`: a path under the settled root says what an account is, and that a message ran.
* `below_is_a_port`: **an instance below a ledger has the same boundary as the ledger below Solana, with nothing left waiting.** There the
  transaction that makes the entries is the one that settles the batch that takes them and pays its exits, so the queue is empty before and
  after, and the window, the claims and the wind-out have nothing to do. The two are not made one mechanism, because the wait is
  what costs: a queue above is needed where the ledger below cannot answer in the same transaction, and is a loss where it can. The entry,
  the exit and their digests are the same at both, so a message may itself carry an entry for an instance further down.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {M : Type} {N : Native M} {vault : Dg}

/-- A vault, the slot that the waiting of each of its entries is counted from, how many slots an entry may wait while batches settle, and how many lie between
the slots of two entries at least. -/
structure Port where
  v : Vault
  sent : List Nat
  window : Nat
  gap : Nat

/-- The slot that an entry made in slot `now` is counted from. The vault has a word for it, so whoever sends an entry knows it. -/
def Port.counts (p : Port) (now : Nat) : Nat :=
  match p.sent.getLast? with
  | none => now
  | some t => max now (t + p.gap)

theorem Port.counts_from (p : Port) (now : Nat) : now ≤ p.counts now := by
  unfold Port.counts; split
  · exact Nat.le_refl _
  · exact Nat.le_max_left _ _

/-- One instruction in slot `now`, with whom it pays. -/
inductive Acts (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (now : Nat) : Port → List (Dg × Nat) → Port → Prop where
  | send (p : Port) (back : Dg) (n : Nat) (live : p.v.frozen = false) :
      Acts H Q N vault now p [] ⟨{ p.v with deposits := p.v.deposits ++ [(back, n)], lamports := p.v.lamports + n }, p.sent ++ [p.counts now], p.window, p.gap⟩
  | settle (p : Port) (inbox' : Nat) (es : List (Dg × Nat)) (root' : Dg) (live : p.v.frozen = false) (on : p.v.inbox ≤ inbox')
      (recorded : inbox' ≤ p.v.deposits.length) (covered : amt (p.v.exits ++ es) ≤ amt (p.v.deposits.take inbox'))
      (timely : ∀ t, p.sent[inbox']? = some t → now ≤ t + p.window) :
      Acts H Q N vault now p [] ⟨{ p.v with inbox := inbox', exits := p.v.exits ++ es, root := root', settledAt := now }, p.sent, p.window, p.gap⟩
  /-- A claim, a freeze, a reclaim or an escape. -/
  | rest (p : Port) (ps : List (Dg × Nat)) (v' : Vault) (m : Moves H Q N vault now p.v ps v') (deposits : v'.deposits = p.v.deposits)
      (inbox : v'.inbox = p.v.inbox) (settled : v'.settledAt = p.v.settledAt) : Acts H Q N vault now p ps ⟨v', p.sent, p.window, p.gap⟩

/-- A port some instructions led to, the last of them in slot `clock`. -/
inductive Since (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) : Nat → Port → Prop where
  /-- Its first slot may be one that is still to come: its lease counts from there. -/
  | opened (root : Dg) (now start lease wind window gap : Nat) (on : now ≤ start) : Since H Q N vault now ⟨⟨[], 0, [], root, start, lease, wind, false, [], [], [], [], 0, []⟩, [], window, gap⟩
  | then_ {clock : Nat} {p p' : Port} {ps : List (Dg × Nat)} (now : Nat) (on : clock ≤ now) (h : Since H Q N vault clock p)
      (m : Acts H Q N vault now p ps p') : Since H Q N vault now p'

/-- **The vault inside is `WindOut`'s**: what is proved of it there holds of a port. -/
theorem port_reached {clock : Nat} {p : Port} (h : Since H Q N vault clock p) : Reached H Q N vault p.v := by
  induction h with
  | opened root now start lease wind => exact .opened root start lease wind
  | then_ now _ _ m ih =>
    cases m with
    | send back n live => exact .then_ now ih (.deposit _ back n live)
    | settle inbox' es root' live on recorded covered => exact .then_ now ih (.settle _ inbox' es root' live on recorded covered)
    | rest ps v' m => exact .then_ now ih m

/-- What every instruction keeps of the slots. -/
structure Timed (clock : Nat) (p : Port) : Prop where
  all : p.sent.length = p.v.deposits.length
  /-- An entry is counted from `gap` slots after the one before it, at least. -/
  apart : ∀ i t u, p.sent[i]? = some t → p.sent[i + 1]? = some u → t + p.gap ≤ u
  /-- The slot that the lease counts from is over, or it is the vault's first and no batch took an entry in. -/
  settled : p.v.settledAt ≤ clock ∨ p.v.inbox = 0
  /-- The last batch left nothing behind that was over its time then. -/
  waits : ∀ i t, p.v.inbox ≤ i → p.sent[i]? = some t → p.v.settledAt ≤ t + p.window ∨ p.v.inbox = 0

theorem Timed.grow {clock : Nat} {p : Port} (k : Timed clock p) : ∀ (n i : Nat) (t u : Nat), p.sent[i]? = some t → p.sent[i + n]? = some u → t + n * p.gap ≤ u
  | 0, i, t, u, ht, hu => by rw [Nat.add_zero, ht] at hu; cases hu; omega
  | n + 1, i, t, u, ht, hu => by
    obtain ⟨w, hw⟩ : ∃ w, p.sent[i + n]? = some w := ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 hu).1; omega)⟩
    have a := k.grow n i t w ht hw
    have b := k.apart (i + n) w u hw hu
    rw [Nat.succ_mul]; omega

theorem since_timed {clock : Nat} {p : Port} (h : Since H Q N vault clock p) : Timed clock p := by
  induction h with
  | opened root now start lease wind window gap on => exact ⟨rfl, by simp, .inr rfl, by simp⟩
  | @then_ clock p p' ps now on _ m k =>
    cases m with
    | send back n live =>
      refine ⟨by simp [k.all], fun i t u ht hu => ?_, k.settled.imp (Nat.le_trans · on) id, fun i t hi ht => ?_⟩
      · have lt := (List.getElem?_eq_some_iff.1 hu).1
        simp only [List.length_append, List.length_singleton] at lt
        rw [List.getElem?_append_left (by omega)] at ht
        by_cases q : i + 1 < p.sent.length
        · rw [List.getElem?_append_left q] at hu; exact k.apart i t u ht hu
        · -- The new one, after the last.
          rw [List.getElem?_append_right (by omega), show i + 1 - p.sent.length = 0 by omega] at hu
          have last : p.sent.getLast? = some t := by rw [List.getLast?_eq_getElem?, show p.sent.length - 1 = i by omega]; exact ht
          cases hu
          show t + p.gap ≤ p.counts now
          unfold Port.counts; rw [last]; exact Nat.le_max_right _ _
      · by_cases q : i < p.sent.length
        · rw [List.getElem?_append_left q] at ht; exact k.waits i t hi ht
        · rw [List.getElem?_append_right (by omega)] at ht
          have e := List.mem_singleton.1 (List.mem_of_getElem? ht)
          have := p.counts_from now
          show p.v.settledAt ≤ t + p.window ∨ p.v.inbox = 0
          rcases k.settled with s | s
          · left; omega
          · exact .inr s
    | settle inbox' es root' live le recorded covered timely =>
      refine ⟨k.all, k.apart, .inl (Nat.le_refl _), fun i t hi ht => .inl ?_⟩
      -- The oldest one left behind is no older than this one.
      obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.1 ht
      have lj : inbox' < p.sent.length := Nat.lt_of_le_of_lt hi li
      have first := timely _ (List.getElem?_eq_getElem lj)
      have := k.grow (i - inbox') inbox' _ t (List.getElem?_eq_getElem lj) (by rw [show inbox' + (i - inbox') = i by have : inbox' ≤ i := hi; omega]; exact ht)
      show now ≤ t + p.window
      omega
    | rest ps v' m d i s =>
      refine ⟨by rw [d]; exact k.all, k.apart, by rw [s, i]; exact k.settled.imp (Nat.le_trans · on) id, ?_⟩
      show ∀ i t, v'.inbox ≤ i → p.sent[i]? = some t → v'.settledAt ≤ t + p.window ∨ v'.inbox = 0
      rw [i, s]; exact k.waits

/-- Without a gap an entry is counted from the slot it was made in. -/
theorem counts_now {clock now : Nat} {p : Port} (h : Since H Q N vault clock p) (none_ : p.gap = 0) (on : clock ≤ now) : p.counts now = now := by
  have past : ∀ t ∈ p.sent, t ≤ clock := by
    clear on
    induction h with
    | opened => simp
    | @then_ clock p p' ps later on _ m ih =>
      have old : ∀ {p : Port}, p.gap = 0 → (∀ t ∈ p.sent, t ≤ clock) → ∀ t ∈ p.sent ++ [p.counts later], t ≤ later := fun {p} z ih t ht => by
        rcases List.mem_append.1 ht with ht | ht
        · exact Nat.le_trans (ih t ht) on
        · rw [List.mem_singleton.1 ht]; unfold Port.counts
          split
          · exact Nat.le_refl _
          · rename_i u last
            have := ih u (List.mem_of_getLast? last)
            omega
      cases m with
      | send => exact old none_ (ih none_)
      | settle => exact fun t ht => Nat.le_trans (ih none_ t ht) on
      | rest => exact fun t ht => Nat.le_trans (ih none_ t ht) on
  unfold Port.counts
  split
  · rfl
  · rename_i u last
    have := past u (List.mem_of_getLast? last)
    omega

/-- **An entry is taken or returned by a slot its sender can compute**, whatever the operator and the committee do. The entry number `i` is counted
from slot `t`, which the vault said when it was made. Once `window + lease + wind` slots are over, a batch has taken it in; or it was given back; or it can be given back now: the vault is
frozen, or anybody freezes it, and then it pays the entry to whom it names. The slots of a vault's lease count from its last batch or, before the first, from its first slot, which may be later than the
one the entry was made in: then from there (`settledAt`). What the sender reads in the vault when it sends is enough: `lease_counts_from`. -/
theorem taken_or_returned {clock : Nat} {p : Port} (h : Since H Q N vault clock p) {i t n now : Nat} {back : Dg} (at_ : p.sent[i]? = some t)
    (is : p.v.deposits[i]? = some (back, n)) (over : max (t + p.window) p.v.settledAt + p.v.lease + p.v.wind < now) :
    i < p.v.inbox ∨ i ∈ p.v.reclaimed ∨
      ∃ v, (p.v.frozen = true ∧ v = p.v ∨ Moves H Q N vault now p.v [] v) ∧ ∃ v', Moves H Q N vault now v [(back, n)] v' := by
  by_cases taken : i < p.v.inbox
  · exact .inl taken
  by_cases gone_ : i ∈ p.v.reclaimed
  · exact .inr (.inl gone_)
  refine .inr (.inr ?_)
  have k := reached_kept (port_reached h)
  have un : p.v.inbox ≤ i := by omega
  have rich : n ≤ p.v.lamports := by
    have a := still_ge gone_ p.v.untaken p.v.inbox un (by
      rw [Vault.untaken, List.getElem?_drop, show p.v.inbox + (i - p.v.inbox) = i by omega]; exact is)
    have b := gone_still p.v.untaken p.v.inbox p.v.reclaimed
    have c := gone_still p.v.exits 0 p.v.claimed
    have d := amt_take_drop p.v.deposits p.v.inbox
    have s := k.sum
    have e := k.covered
    unfold Vault.untaken Vault.taken at *
    omega
  by_cases f : p.v.frozen = true
  · exact ⟨p.v, .inl ⟨f, rfl⟩, _, .reclaim _ i back n f un is gone_ rich⟩
  · have late := Nat.le_max_right (t + p.window) p.v.settledAt
    exact ⟨{ p.v with frozen := true }, .inr (.windOut _ (by simpa using f) (by omega)), _,
      .reclaim { p.v with frozen := true } i back n rfl un is gone_ rich⟩

/-- **The bound does not move away from who waits**: while the entry `i` is not taken in, the slot that the lease counts from is, after any instruction, no later than the later of what it was and the end of the
entry's window. So the slot that its sender added up when it sent stays good. -/
theorem lease_counts_from {clock now : Nat} {p p' : Port} {ps : List (Dg × Nat)} (h : Since H Q N vault clock p) (on : clock ≤ now) (m : Acts H Q N vault now p ps p') {i t : Nat} (at_ : p.sent[i]? = some t)
    (un : p'.v.inbox ≤ i) : p'.sent[i]? = some t ∧ p'.window = p.window ∧ max (t + p'.window) p'.v.settledAt ≤ max (t + p.window) p.v.settledAt := by
  have timed := since_timed (.then_ now on h m)
  cases m with
  | send back n live => exact ⟨(List.getElem?_append_left (List.getElem?_eq_some_iff.1 at_).1).trans at_, rfl, Nat.le_refl _⟩
  | settle inbox' es root' live le recorded covered timely =>
    refine ⟨at_, rfl, ?_⟩
    obtain ⟨li, -⟩ := List.getElem?_eq_some_iff.1 at_
    have lj : inbox' < p.sent.length := Nat.lt_of_le_of_lt un li
    have first := timely _ (List.getElem?_eq_getElem lj)
    have := (since_timed h).grow (i - inbox') inbox' _ t (List.getElem?_eq_getElem lj) (by rw [show inbox' + (i - inbox') = i by have : inbox' ≤ i := un; omega]; exact at_)
    show max (t + p.window) now ≤ _
    omega
  | rest ps v' m d i' s => exact ⟨at_, rfl, by show max (t + p.window) v'.settledAt ≤ _; rw [s]; exact Nat.le_refl _⟩

/-- **Every lamport of a port is accounted for**: it holds what waits in the queue, what settled exits have still to be paid, and what the
ledger below has. -/
theorem port_solvent {clock : Nat} {p : Port} (h : Since H Q N vault clock p) :
    p.v.lamports = still p.v.untaken p.v.inbox p.v.reclaimed + still p.v.exits 0 p.v.claimed + (p.v.taken - amt p.v.exits - p.v.left) ∧
      amt p.v.exits + p.v.left ≤ p.v.taken := by
  have k := reached_kept (port_reached h)
  have b := gone_still p.v.untaken p.v.inbox p.v.reclaimed
  have c := gone_still p.v.exits 0 p.v.claimed
  have d := amt_take_drop p.v.deposits p.v.inbox
  have s := k.sum
  have e := k.covered
  refine ⟨?_, e⟩
  unfold Vault.untaken Vault.taken at *
  omega

/-- **At most once**: no exit is paid, and so no call made, twice; no entry goes back twice, and none that a batch took. -/
theorem port_once {clock : Nat} {p : Port} (h : Since H Q N vault clock p) :
    p.v.claimed.Nodup ∧ p.v.reclaimed.Nodup ∧ ∀ i ∈ p.v.reclaimed, p.v.inbox ≤ i := windout_no_double_claim (port_reached h)

/-! ## Many entries -/

/-- A settler is `lag` slots behind in slot `now`, or fewer: every entry before slot `u` is taken, and `u` is no more than `lag` slots ago. -/
def Behind (p : Port) (now lag : Nat) : Prop := ∃ u, u ≤ now ∧ now ≤ u + lag ∧ ∀ t, p.sent[p.v.inbox]? = some t → u ≤ t

theorem Behind.mono {p : Port} {now lag more : Nat} (b : Behind p now lag) (le : lag ≤ more) : Behind p now more := by
  obtain ⟨u, a, b, c⟩ := b
  exact ⟨u, a, by omega, c⟩

/-- It has kept up: it is behind by the window at most. -/
def KeptUp (p : Port) (now : Nat) : Prop := Behind p now p.window

/-- An entry that anybody sends changes nothing of that. -/
theorem Behind.send {p : Port} {now later lag : Nat} (k : Behind p now lag) (on : now ≤ later) (back : Dg) (n : Nat) :
    Behind ⟨{ p.v with deposits := p.v.deposits ++ [(back, n)], lamports := p.v.lamports + n }, p.sent ++ [p.counts later], p.window, p.gap⟩ now lag := by
  obtain ⟨u, a, b, c⟩ := k
  refine ⟨u, a, b, fun t ht => ?_⟩
  change (p.sent ++ [p.counts later])[p.v.inbox]? = some t at ht
  by_cases q : p.v.inbox < p.sent.length
  · rw [List.getElem?_append_left q] at ht; exact c t ht
  · rw [List.getElem?_append_right (by omega)] at ht
    have e := List.mem_singleton.1 (List.mem_of_getElem? ht)
    have := p.counts_from later
    omega

/-- **Each batch pays off `most` gaps of what the settler is behind.** It was `lag` slots behind in slot `was`, and its next batch is in slot `now` and takes `most` entries, or all there are. That
batch settles if what it is behind by then is no more than the window and `most` gaps; and after it the settler is behind by `most` gaps less. So one that is late, but not too late for its next batch,
is never too late again if it goes on with a batch in `most` gaps, and with one in fewer it catches up. -/
theorem lag_is_paid_off {clock now was most lag : Nat} {p : Port} (h : Since H Q N vault clock p) (live : p.v.frozen = false) (k : Behind p was lag)
    (pace : lag + (now - was) ≤ most * p.gap + p.window) (root' : Dg) (inb : p.v.inbox ≤ p.v.deposits.length) :
    let inbox' := min (p.v.inbox + most) p.v.deposits.length
    let p' : Port := ⟨{ p.v with inbox := inbox', exits := p.v.exits ++ [], root := root', settledAt := now }, p.sent, p.window, p.gap⟩
    Acts H Q N vault now p [] p' ∧ Behind p' now (lag + (now - was) - most * p.gap) := by
  intro inbox' p'
  have timed := since_timed h
  have kept := reached_kept (port_reached h)
  obtain ⟨u, a, b, c⟩ := k
  -- The first left behind is `most` gaps after the first that waited.
  have first : ∀ t, p.sent[inbox']? = some t → u + most * p.gap ≤ t := fun t ht => by
    have lt := (List.getElem?_eq_some_iff.1 ht).1
    rw [timed.all] at lt
    have e : inbox' = p.v.inbox + most := by simp only [inbox'] at lt ⊢; omega
    obtain ⟨t₀, h₀⟩ : ∃ t, p.sent[p.v.inbox]? = some t := ⟨_, List.getElem?_eq_getElem (by rw [timed.all]; omega)⟩
    have := timed.grow most p.v.inbox t₀ t h₀ (by rw [← e]; exact ht)
    have := c t₀ h₀
    omega
  have more : p.v.inbox ≤ inbox' := by simp only [inbox']; omega
  refine ⟨.settle p inbox' [] root' live more (Nat.min_le_right _ _) ?_ fun t ht => by have := first t ht; omega, min now (u + most * p.gap), Nat.min_le_left _ _, ?_, fun t ht => ?_⟩
  · rw [List.append_nil]
    have := kept.covered
    have := amt_take_drop (p.v.deposits.take inbox') p.v.inbox
    rw [List.take_take, Nat.min_eq_left more] at this
    unfold Vault.taken at *
    omega
  · show now ≤ min now (u + most * p.gap) + (lag + (now - was) - most * p.gap)
    omega
  · exact Nat.le_trans (Nat.min_le_right _ _) (first t ht)

/-- **Whoever sends however much, the settler goes on.** It had kept up at its last batch, in slot `was`. Its next is no more than `most` gaps later, and takes `most` entries, or all there
are. That batch settles, and it has kept up again. So a proof with room for `most` entries is enough for ever, and what a stranger sends in between is for the ones behind it to wait for. -/
theorem many_entries_stop_nobody {clock now was most : Nat} {p : Port} (h : Since H Q N vault clock p) (live : p.v.frozen = false) (k : KeptUp p was)
    (pace : now ≤ was + most * p.gap) (root' : Dg) (inb : p.v.inbox ≤ p.v.deposits.length) :
    let inbox' := min (p.v.inbox + most) p.v.deposits.length
    let p' : Port := ⟨{ p.v with inbox := inbox', exits := p.v.exits ++ [], root := root', settledAt := now }, p.sent, p.window, p.gap⟩
    Acts H Q N vault now p [] p' ∧ KeptUp p' now := by
  intro inbox' p'
  obtain ⟨a, b⟩ := lag_is_paid_off (now := now) (was := was) (most := most) (lag := p.window) h live k (by omega) root' inb
  exact ⟨a, b.mono (by show p.window + (now - was) - most * p.gap ≤ p.window; omega)⟩

/-! ## A settler that would rather wait

A batch costs its settler the same whatever is in it, so a sequencer gives strangers batches out of an allowance (`SettlingPurse`), which is slower than a batch in `most` gaps. Alone that would
end in a queue too long for any batch: with a room for `most` entries, one that is behind by more than the window and `most` gaps settles nothing any more. So the sequencer (`due`) asks no allowance
for a batch when the oldest entry that waits has waited for `half` of the window. -/

/-- The oldest entry that waits has waited for `half` slots: L1's window asks for a batch. -/
def Pressed (p : Port) (now half : Nat) : Prop := ∃ t, p.sent[p.v.inbox]? = some t ∧ t + half ≤ now

theorem behind_of_not_pressed {p : Port} {now half : Nat} (no : ¬Pressed p now half) : Behind p now half :=
  ⟨now - half, Nat.sub_le _ _, by omega, fun t ht => by
    by_cases le : t + half ≤ now
    · exact absurd ⟨t, ht, le⟩ no
    · omega⟩

/-- **The other half is for whatever keeps the settler away.** No batch was asked for in slot `was`. However many entries came before that or since, the next batch settles if it comes within the other half
of the window and `most` gaps from then; and by `lag_is_paid_off` every one after it that comes within `most` gaps of the one before. -/
theorem the_other_half_is_time {clock now was most half : Nat} {p : Port} (h : Since H Q N vault clock p) (live : p.v.frozen = false) (no : ¬Pressed p was half)
    (away : half + (now - was) ≤ most * p.gap + p.window) (root' : Dg) (inb : p.v.inbox ≤ p.v.deposits.length) :
    let inbox' := min (p.v.inbox + most) p.v.deposits.length
    let p' : Port := ⟨{ p.v with inbox := inbox', exits := p.v.exits ++ [], root := root', settledAt := now }, p.sent, p.window, p.gap⟩
    Acts H Q N vault now p [] p' ∧ Behind p' now (half + (now - was) - most * p.gap) :=
  lag_is_paid_off h live (behind_of_not_pressed no) away root' inb

/-- **What the window asks for is bounded too**, by the clock of the queue and not by who sends. Batches began at the entries `starts 0`, `starts 1`, …, and each left something behind, so it took `most`
entries. If the one numbered `k` was asked for by slot `now`, then `k` times `most` gaps and `half` a window are over: there is one such batch in `most` gaps, and none in the first half of a window. -/
theorem pressed_are_bounded {clock now half most k : Nat} {p : Port} (h : Since H Q N vault clock p) (starts : Nat → Nat) (more : ∀ j, j < k → starts j + most ≤ starts (j + 1))
    {t : Nat} (at_ : p.sent[starts k]? = some t) (due : t + half ≤ now) : k * (most * p.gap) + half ≤ now := by
  have far : ∀ j, j ≤ k → starts 0 + j * most ≤ starts j := fun j => by
    induction j with
    | zero => intro _; omega
    | succ j ih => intro le; have := ih (by omega); have := more j (by omega); rw [Nat.succ_mul]; omega
  have hk := far k (Nat.le_refl _)
  have lt := (List.getElem?_eq_some_iff.1 at_).1
  have grown := (since_timed h).grow (starts k - starts 0) (starts 0) _ t (List.getElem?_eq_getElem (by omega))
    (by rw [show starts 0 + (starts k - starts 0) = starts k by omega]; exact at_)
  have := Nat.mul_le_mul_right p.gap (show k * most ≤ starts k - starts 0 by omega)
  rw [Nat.mul_assoc] at this
  omega

/-! ## The rule on batches is needed -/

/-- **An allowance alone stops a vault.** The oldest entry left behind by any batch with room for `most` is over its window: no batch of that room settles, in this slot or in any later one. -/
#tooth tooth_too_far_behind_for_any_batch : ∀ (p : Port) (most now t : Nat), p.sent[p.v.inbox + most]? = some t → t + p.window < now →
    p.v.inbox + most < p.sent.length ∧ ∀ later p', now ≤ later → Acts H Q N vault later p [] p' → p'.v.inbox ≤ p.v.inbox + most →
      (∀ i t u, i ≤ p.v.inbox + most → p.sent[i]? = some t → p.sent[p.v.inbox + most]? = some u → t ≤ u) → p'.v.settledAt = p.v.settledAt := by
  intro p most now t at_ late
  refine ⟨(List.getElem?_eq_some_iff.1 at_).1, fun later p' on m room sorted => ?_⟩
  have lt := (List.getElem?_eq_some_iff.1 at_).1
  cases m with
  | send => rfl
  | settle inbox' es root' live le recorded covered timely =>
    have room : inbox' ≤ p.v.inbox + most := room
    have here := List.getElem?_eq_getElem (show inbox' < p.sent.length by omega)
    have := timely _ here
    have := sorted inbox' _ t room here at_
    omega
  | rest ps v' m d i s => exact s

/-- **Without a gap whoever sends more in one slot than a window of batches takes has stopped the vault.** `n` entries of slot 0 wait; once the window is over no batch that
takes fewer than all of them settles, and one has room for `most`. -/
#tooth tooth_many_entries_stop_a_vault_without_gaps : ∀ (lease wind window most n now : Nat) (back root : Dg), most < n → window < now →
    let p : Port := ⟨⟨List.replicate n (back, 1), 0, [], root, 0, lease, wind, false, [], [], [], [], n, []⟩, List.replicate n 0, window, 0⟩
    ∀ p', Acts H Q N vault now p [] p' → p'.v.inbox ≤ most → p'.v.settledAt = 0 := by
  intro lease wind window most n now back root few late p p' m room
  cases m with
  | send => rfl
  | settle inbox' es root' live on recorded covered timely =>
    have room : inbox' ≤ most := room
    have := timely 0 (by simp only [p, List.getElem?_replicate]; rw [ite_eq_left (by omega)])
    simp only [p] at this
    omega
  | rest ps v' m d i s => exact s

/-- A batch that may leave anything behind: `settle` without `timely`. -/
def SettlesAnyway (now : Nat) (p p' : Port) : Prop :=
  ∃ root', p' = ⟨{ p.v with root := root', settledAt := now }, p.sent, p.window, p.gap⟩

/-- **Without it an operator that goes on settling keeps an entry for ever**: whatever the slot, it is not taken in and the vault cannot be frozen. -/
#tooth tooth_an_entry_left_behind : ∀ (now lease wind window n : Nat) (back root : Dg),
    let p : Port := ⟨⟨[(back, n)], 0, [], root, 0, lease, wind, false, [], [], [], [], n, []⟩, [0], window, 0⟩
    ∃ p', SettlesAnyway now p p' ∧ p'.v.inbox = 0 ∧ ∀ v', Moves H Q N vault (now + lease + wind) p'.v [] v' → v'.frozen = false := by
  intro now lease wind window n back root p
  refine ⟨⟨{ p.v with root := root, settledAt := now }, p.sent, p.window, p.gap⟩, ⟨root, rfl⟩, rfl, fun v' m => ?_⟩
  generalize e : ([] : List (Dg × Nat)) = ps at m
  cases m with
  | deposit _ _ live | settle _ _ _ live => exact live
  | windOut live late => simp only [p] at late; exact absurd late (Nat.lt_irrefl _)
  | claim | reclaim | escape | leave | home | note | below => cases e

/-! ## Reading below -/

/-- **A read is true of the settled state it names.** A record shown by a path under the root is the account of the ledger with that root, at the
address it begins with. -/
theorem read_true {root : Dg} {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : root = rootOf H s) (b : Backed s) {i : Nat} {R : List Dg}
    (h : Opens H Q root i R) : Broken H Q ∨ ∃ e ∈ s.accounts, slot e.1 = i ∧ enc e.1 e.2 = R := by
  by_cases nb : Broken H Q
  · exact .inl nb
  -- `opens_account` of a vault that has this root, and as much as the ledger does.
  let n := (net s.vault native).toNat
  have pos : 0 ≤ net s.vault native := by
    rw [← b]
    unfold supply
    have := lamports_held g.ledger.accounts
    simp only [ite_true]; omega
  let v : Vault := ⟨[(Dg.zero, n)], 1, [], root, 0, 0, 0, false, [], [], [], [], n, []⟩
  exact .inr (opens_account nb (v := v) ⟨g, w, ri, e, b, by simp [v, n, Vault.taken, amt, Int.toNat_of_nonneg pos]⟩ h)
where
  lamports_held {l : Ledger} (g : ∀ e ∈ l, GoodAcc e.2) : 0 ≤ net (SolanaSquared.held l) native := by
    induction l with
    | nil => exact Int.le_refl _
    | cons x l ih =>
      show 0 ≤ net (x.2.holds ++ SolanaSquared.held l) native
      rw [net_append]
      have := lamports_nonneg (g x List.mem_cons_self)
      have := ih fun e m => g e (List.mem_cons_of_mem _ m)
      omega

/-- What a program on Solana takes for the lamports of the account at `k` out of the record that a read returned: nothing if the record is another account's
or of a kind that it does not know. `lamports` of `solana-squared-caller-sbf` is this on the record's bytes, and what the guide and the web app have is that. -/
def lamportsRead (k : Key) : List Dg → Option Nat
  | [a, _, kind, _, _, port] =>
    if a ≠ nar k then none
    else if kind.a = 1#64 ∨ kind.a = 2#64 ∨ kind.a = 3#64 then some kind.b.toNat
    else if kind.a = tagPlain ∨ kind.a = tagFloor then some (if port.a = 0#64 then 0 else port.b.toNat)
    else none
  | _ => none

theorem lamportsRead_enc {k j : Key} {a : Account} (g : GoodAcc a) {n : Nat} (h : lamportsRead k (enc j a) = some n) :
    nar j = nar k ∧ (n : Int) = net a.holds native := by
  by_cases same : nar j = nar k
  · refine ⟨same, ?_⟩
    cases g with
    | svm l x hl hx =>
      simp only [enc, lamportsRead, same, ne_eq, not_true_eq_false, ite_false, true_or, ite_true, Option.some.injEq, lim_word hl] at h
      simp [← h, Account.holds, net]
    | token l a n x hl ha hn hx =>
      simp only [enc, lamportsRead, same, ne_eq, not_true_eq_false, ite_false, true_or, or_true, ite_true, Option.some.injEq, lim_word hl] at h
      simp [← h, Account.holds, net, ha]
    | mint l a n x hl ha hn hx =>
      simp only [enc, lamportsRead, same, ne_eq, not_true_eq_false, ite_false, or_true, ite_true, Option.some.injEq, lim_word hl] at h
      simp [← h, Account.holds, net, ha]
    | vk v hv =>
      have tag : ∀ b : Bool, ¬ ((if b then tagFloor else tagPlain) = 1#64 ∨ (if b then tagFloor else tagPlain) = 2#64 ∨ (if b then tagFloor else tagPlain) = 3#64)
          ∧ ((if b then tagFloor else tagPlain) = tagPlain ∨ (if b then tagFloor else tagPlain) = tagFloor) := by decide
      simp only [enc, lamportsRead, same, ne_eq, not_true_eq_false, ite_false, ite_eq_right (tag _).1, ite_eq_left (tag _).2, Option.some.injEq] at h
      rw [← h]
      show _ = net v.port native
      have hp := hv.port
      revert hp
      generalize v.port = q
      intro hp
      cases hp with
      | none => simp [portW, Dg.zero, net]
      | one m hm =>
        rw [lim_eq] at hm
        simp [portW, net]; omega
      | two m a p hm ha hp =>
        rw [lim_eq] at hm
        simp [portW, net, ha]; omega
  · have nothing : lamportsRead k (enc j a) = none := by
      cases a with
      | svm l t x => cases t <;> simp [enc, lamportsRead, same]
      | mint l a n x => simp [enc, lamportsRead, same]
      | vk v => simp [enc, lamportsRead, same]
    rw [nothing] at h
    cases h

/-- **What a caller takes for an account's lamports is what the settled ledger has there.** Of a record of another account, or of a kind that the caller
does not know, it takes nothing. -/
theorem caller_reads_true {root : Dg} {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : root = rootOf H s) (b : Backed s) {i : Nat}
    {R : List Dg} (h : Opens H Q root i R) {k : Key} {n : Nat} (r : lamportsRead k R = some n) :
    Broken H Q ∨ ∃ e ∈ s.accounts, nar e.1 = nar k ∧ (n : Int) = net e.2.holds native := by
  rcases read_true g w ri e b h with nb | ⟨a, m, _, rfl⟩
  · exact .inl nb
  · exact .inr ⟨a, m, lamportsRead_enc (g.ledger.accounts a m) r⟩

/-- A reader that always takes the word where a key's lamports are has zero for a Solana account with seven. -/
theorem tooth_a_reader_without_the_kind : ((enc 1#400 (.svm 7 none 0#400))[5]?.map fun d => d.b.toNat) = some 0 ∧
    lamportsRead 1#400 (enc 1#400 (.svm 7 none 0#400)) = some 7 := by decide

/-- The transaction `tx` is among those done of the ledger with the root `root`. -/
def DoneUnder (H : Comp) (Q : Asked) (root tx : Dg) : Prop :=
  ∃ acc done reg x y : Dg, (∃ sibs : List Dg, sibs.length = depth ∧ Path H Q sibs (slotOf tx) tx done) ∧
    ChainIn H Q Dg.zero [acc, done, x] ∧ ChainIn H Q Dg.zero [chain H [acc, done, x], reg, y] ∧ root = chain H [chain H [acc, done, x], reg, y]

/-- **The outcome of a call can be read**: a transaction of the message with the salt `m`, shown under the settled root, was done. With
`no_replay` it was done once. -/
theorem ran_true {root m pay tx : Dg} {ks : List Dg} {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : root = rootOf H s)
    (is : tx = chain H (H m pay :: ks)) (hq : ChainIn H Q Dg.zero (H m pay :: ks)) (h : DoneUnder H Q root tx) : Broken H Q ∨ wide tx ∈ s.done := by
  by_cases nb : Broken H Q
  · exact .inl nb
  obtain ⟨acc, done, reg, x, y, ⟨sibs, hl, p⟩, h₁, h₂, er⟩ := h
  have e' : chain H [chain H [acc, done, x], reg, y] = chain H [nar (header (commit H) s).accountTreeRoot, treeRoot H depth (setLeaf s.registry),
      ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0#64⟩] := by
    rw [← er, e]; simp only [rootOf, headerRoot, header, commit, nar_wide]
  have t := (List.cons.inj (chain_eq nb h₂ ri.2 e')).1
  simp only [header, commit, nar_wide] at t
  have a := (List.cons.inj (List.cons.inj (chain_eq nb h₁ ri.1 t)).2).1
  exact .inr (set_mem nb (fun y m => (g.done.all y m).1) w.done a (by rw [is]; exact chain_ne_zero nb hq (by simp)) ⟨sibs, hl, p, p⟩)

/-! ## The instance below -/

/-- Nothing waits: every entry is taken, every exit paid, and nothing was given back or escaped. -/
structure Quiet (p : Port) : Prop where
  live : p.v.frozen = false
  taken : p.v.inbox = p.v.deposits.length
  paid : ∀ i, i ∈ p.v.claimed ↔ i < p.v.exits.length

/-- From one port to another by instructions of one slot, and whom they pay in all. -/
inductive AtOnce (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (now : Nat) : Port → List (Dg × Nat) → Port → Prop where
  | none_ (p : Port) : AtOnce H Q N vault now p [] p
  | one {a b c : Port} {ps qs : List (Dg × Nat)} (m : Acts H Q N vault now a ps b) (h : AtOnce H Q N vault now b qs c) : AtOnce H Q N vault now a (ps ++ qs) c

theorem AtOnce.trans {now : Nat} {a b c : Port} {ps qs : List (Dg × Nat)} (h : AtOnce H Q N vault now a ps b) (h' : AtOnce H Q N vault now b qs c) :
    AtOnce H Q N vault now a (ps ++ qs) c := by
  induction h with
  | none_ => exact h'
  | one m _ ih => rw [List.append_assoc]; exact .one m (ih h')

theorem sends (now : Nat) : ∀ (ds : List (Dg × Nat)) (p : Port), p.v.frozen = false → ∃ ts : List Nat, ts.length = ds.length ∧ AtOnce H Q N vault now p []
    ⟨{ p.v with deposits := p.v.deposits ++ ds, lamports := p.v.lamports + amt ds }, p.sent ++ ts, p.window, p.gap⟩
  | [], p, _ => ⟨[], rfl, by simpa [amt] using AtOnce.none_ p⟩
  | (back, n) :: ds, p, live => by
    obtain ⟨ts, l, h⟩ := sends now ds ⟨{ p.v with deposits := p.v.deposits ++ [(back, n)], lamports := p.v.lamports + n }, p.sent ++ [p.counts now], p.window, p.gap⟩ live
    have := AtOnce.one (.send p back n live) h
    exact ⟨p.counts now :: ts, by simp [l], by simpa [amt, Nat.add_assoc] using this⟩

theorem claims (now : Nat) : ∀ (es pre : List (Dg × Nat)) (p : Port), p.v.exits = pre ++ es → (∀ i, i ∈ p.v.claimed ↔ i < pre.length) →
    amt es ≤ p.v.lamports → ∃ c, (∀ i, i ∈ c ↔ i < p.v.exits.length) ∧
      AtOnce H Q N vault now p es ⟨{ p.v with claimed := c, lamports := p.v.lamports - amt es }, p.sent, p.window, p.gap⟩
  | [], pre, p, e, c, _ => ⟨p.v.claimed, by simpa [e] using c, by simpa [amt] using AtOnce.none_ p⟩
  | (to, n) :: es, pre, p, e, c, le => by
    have split_ : amt ((to, n) :: es) = n + amt es := by simp [amt]
    rw [split_] at le ⊢
    have is : p.v.exits[pre.length]? = some (to, n) := by rw [e]; simp
    let p₁ : Port := ⟨{ p.v with claimed := pre.length :: p.v.claimed, lamports := p.v.lamports - n }, p.sent, p.window, p.gap⟩
    have m : Acts H Q N vault now p [(to, n)] p₁ :=
      .rest p _ _ (.claim p.v pre.length to n is (fun q => Nat.lt_irrefl _ ((c _).1 q)) (by omega)) rfl rfl rfl
    obtain ⟨c', hc, h⟩ := claims now es (pre ++ [(to, n)]) p₁ (by simp [p₁, e])
      (fun i => by simp only [p₁, List.mem_cons, c, List.length_append, List.length_singleton]; omega) (by show amt es ≤ p.v.lamports - n; omega)
    refine ⟨c', hc, ?_⟩
    have := AtOnce.one m h
    simp only [p₁, Nat.sub_sub] at this
    exact this

/-- **An instance settled inside a transaction of its parent is a port with nothing waiting.** The parent's transaction gives it the entries `ds`
and the batch it settles there takes them all and pays `es`; the parent's leg moves the difference and is refused when the account would go
below nothing (`leg`, `solvent`). In the port's terms that is some sends, one settlement and the claims, all in one slot, from a quiet port to a
quiet one: there is no time at which an entry can be late, whatever the window. -/
theorem below_is_a_port {clock now : Nat} {p : Port} (h : Since H Q N vault clock p) (q : Quiet p) (ds es : List (Dg × Nat)) (root' : Dg)
    (enough : amt es ≤ p.v.lamports + amt ds) :
    ∃ p', AtOnce H Q N vault now p es p' ∧ Quiet p' ∧ p'.v.lamports = p.v.lamports + amt ds - amt es ∧ p'.v.root = root' := by
  have k := reached_kept (port_reached h)
  obtain ⟨r, x⟩ := k.live q.live
  have all : gone p.v.exits 0 p.v.claimed = amt p.v.exits := by
    have a := gone_still p.v.exits 0 p.v.claimed
    have : ∀ (l : List (Dg × Nat)) (i : Nat), (∀ j, i ≤ j → j < i + l.length → j ∈ p.v.claimed) → still l i p.v.claimed = 0 := by
      intro l
      induction l with
      | nil => intros; rfl
      | cons e l ih =>
        intro i hj
        simp only [still, hj i (Nat.le_refl _) (by simp), ite_true, ih (i + 1) fun j a b => hj j (by omega) (by simp only [List.length_cons]; omega)]
    rw [this p.v.exits 0 fun j _ b => (q.paid j).2 (by omega)] at a; exact a
  have sum := k.sum
  simp only [Vault.untaken, q.taken, List.drop_length, gone, Vault.left, x, List.map_nil, List.sum_nil, all] at sum
  obtain ⟨ts, tl, sent⟩ := sends (H := H) (Q := Q) (N := N) (vault := vault) now ds p q.live
  let a : Port := ⟨{ p.v with deposits := p.v.deposits ++ ds, lamports := p.v.lamports + amt ds }, p.sent ++ ts, p.window, p.gap⟩
  have len := (since_timed h).all
  let b : Port := ⟨{ a.v with inbox := a.v.deposits.length, exits := a.v.exits ++ es, root := root', settledAt := now }, a.sent, a.window, a.gap⟩
  have s : Acts H Q N vault now a [] b := .settle a a.v.deposits.length es root' q.live
    (by show p.v.inbox ≤ (p.v.deposits ++ ds).length; rw [q.taken, List.length_append]; omega) (Nat.le_refl _)
    (by rw [List.take_length]; show amt (p.v.exits ++ es) ≤ amt (p.v.deposits ++ ds); rw [amt_append, amt_append]; omega)
    (fun t ht => by
      have : (p.sent ++ ts)[(p.v.deposits ++ ds).length]? = none := by simp [len, tl]
      exact absurd (this.symm.trans ht) (by simp))
  obtain ⟨c, hc, claimed⟩ := claims (H := H) (Q := Q) (N := N) (vault := vault) now es p.v.exits b rfl q.paid enough
  exact ⟨_, sent.trans (.one s claimed), ⟨q.live, rfl, hc⟩, rfl, rfl⟩

#assert_std_axioms port_reached since_timed counts_now taken_or_returned lease_counts_from lag_is_paid_off many_entries_stop_nobody the_other_half_is_time pressed_are_bounded tooth_too_far_behind_for_any_batch tooth_many_entries_stop_a_vault_without_gaps port_solvent port_once tooth_an_entry_left_behind read_true caller_reads_true tooth_a_reader_without_the_kind ran_true below_is_a_port

end PanZk.Zkvm.SolanaSquared.Book
