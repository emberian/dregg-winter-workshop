-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.BlindSequencing
import PanZk.Zkvm.SolanaSquaredL2
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# Solana as the mempool

A ledger whose batches are made of the entries of its queue on Solana and of nothing else. Who wants something done posts it there, in the clear
or sealed. This file says what follows; `MempoolBook.lean` that a proof of the step book, with one more comparison by the program on L1, is of
such a batch.

1. **The queue** (`Queue`, `Turn`). An entry has a number and a slot from the moment it is posted. A clear one is what it says. A sealed one shows who
   pays, the lamports, a commitment and an envelope, and becomes an entry like any other when its turn comes: *opened* by the key and the message under the
   commitment, on the word of `t` key holders; *refused* on the word of `t` that its envelope is not one; or, once `keys` slots are over,
   *void* by anybody's call. What is refused or void stays an entry, a message that never runs, so its lamports go back.
   * `in_order`: the resolved entries are the posted ones, each once, in the order Solana has them.
   * `opened_to_one`: an entry opens to one message, whoever opens it, or the commitment has a collision at the two that are shown.
   * `sender_has_no_choice`: what opens is what the envelope makes of its key, so a sender cannot keep an envelope that opens for nobody and
     open it alone when it likes what came before it.
   * `sound_is_not_refused`: an entry whose envelope is sound is opened or timed out, never refused.
   * `nobody_is_needed`: from `keys` slots after it was posted an entry is resolved, or anybody resolves it and all before it.
2. **The pads** (`unplaced_stays_sealed`). A key holder gives out, for an envelope that has its place on Solana, the pad of that envelope alone. So there are
   no tickets to reserve, no rounds and no vote: Solana's order is there before anything is opened, and an envelope that never landed opens for
   nobody. `tooth_a_key_for_the_window_opens_what_missed_it` is the case of keys that a time slot shares.
3. **The state** (`took_is_replay`, `readers_agree`). A batch of entries alone leaves the state that `replay` computes from the resolved entries. So
   two who read Solana have one state, however the entries were cut into batches and whoever settled them.
   `anybody_can_settle`: the next entry can always be taken, by whoever has read Solana.

What a message does is a function of the state it meets (`Law`), and evidence shows what that function says (`Faithful`). There is such a function just when no two
pieces of evidence show two ends of one message from one state (`a_law_there_is`). That is a condition on
messages: one whose effect its sender picks later is none that this mode can run (`tooth_a_leg_picked_later`).
-/

namespace PanZk.Zkvm.SolanaSquared.Mempool

set_option autoImplicit false

open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.FractalSolanaSquared (cnt cnt_split exists_of_cnt_pos)

/-! ## 1. The queue -/

/-- What an entry shows when it is posted. `K` is an envelope's key, `M` a message as its sender wrote it, `C` a commitment and `E` an envelope. -/
inductive Post (C E : Type) where
  | clear (d : Deposit)
  | sealed (to : Key) (lamports : Nat) (com : C) (env : E)

/-- How a sealed entry works: the commitment to a key and a message; the one envelope that a key and a message make; and the salt of a message that the
entry's payer may send, if it is one. -/
structure Sealing (K M C E : Type) where
  commit : K → M → C
  envelope : K → M → E
  salt : Key → M → Option Digest
  /-- The salt of no message. -/
  void : Digest

variable {K M C E : Type}

/-- What key holders sign: that entry `i` opens so, or that its envelope is none. -/
inductive Word_ (K M : Type) where
  | opens (i : Nat) (k : K) (m : M)
  | none_ (i : Nat)

/-- The queue: when each entry was posted and what it shows, and the entries resolved so far. -/
structure Queue (C E : Type) where
  posts : List (Nat × Post C E)
  outs : List Deposit

/-- A sealed entry, once it is known to be the message with the salt `m`. -/
def sealedAs (to : Key) (n : Nat) (m : Digest) : Deposit := ⟨native, n, to, some m, none, none⟩

/-- `t` of the `n` holders signed `w`. -/
def Vouched (n t : Nat) (says : Nat → Word_ K M → Prop) [∀ i w, Decidable (says i w)] (w : Word_ K M) : Prop :=
  t ≤ cnt n fun i => decide (says i w)

section Queue

variable (S : Sealing K M C E) (n t keys : Nat) (says : Nat → Word_ K M → Prop) [∀ i w, Decidable (says i w)]

/-- One instruction of the queue in slot `now`. Only the first entry that is not resolved can be. -/
inductive Turn (now : Nat) : Queue C E → Queue C E → Prop where
  /-- Its time is counted from slot `s`, which is this one or later (`Port.counts`, in `Boundary`). -/
  | post (q : Queue C E) (p : Post C E) (s : Nat) (from_ : now ≤ s) : Turn now q { q with posts := q.posts ++ [(s, p)] }
  | pass (q : Queue C E) (s : Nat) (d : Deposit) (at_ : q.posts[q.outs.length]? = some (s, .clear d)) :
      Turn now q { q with outs := q.outs ++ [d] }
  | opened (q : Queue C E) (s : Nat) (to : Key) (l : Nat) (c : C) (e : E) (k : K) (m : M)
      (at_ : q.posts[q.outs.length]? = some (s, .sealed to l c e)) (early : now ≤ s + keys) (is : S.commit k m = c)
      (word : Vouched n t says (.opens q.outs.length k m)) :
      Turn now q { q with outs := q.outs ++ [sealedAs to l ((S.salt to m).getD S.void)] }
  | refused (q : Queue C E) (s : Nat) (to : Key) (l : Nat) (c : C) (e : E) (at_ : q.posts[q.outs.length]? = some (s, .sealed to l c e))
      (word : Vouched (K := K) (M := M) n t says (.none_ q.outs.length)) : Turn now q { q with outs := q.outs ++ [sealedAs to l S.void] }
  | expired (q : Queue C E) (s : Nat) (to : Key) (l : Nat) (c : C) (e : E) (at_ : q.posts[q.outs.length]? = some (s, .sealed to l c e))
      (late : s + keys < now) : Turn now q { q with outs := q.outs ++ [sealedAs to l S.void] }

/-- The queue in slot `now`, after some instructions. -/
inductive Since : Nat → Queue C E → Prop where
  | start : Since 0 ⟨[], []⟩
  | wait {now now' : Nat} {q : Queue C E} (h : Since now q) (le : now ≤ now') : Since now' q
  | turn {now : Nat} {q q' : Queue C E} (h : Since now q) (s : Turn S n t keys says now q q') : Since now q'

/-- How the entry `p`, number `i`, posted in slot `s`, was resolved to `d` by slot `now`. -/
inductive Became (i s now : Nat) : Post C E → Deposit → Prop where
  | clear (d : Deposit) : Became i s now (.clear d) d
  | opened (to : Key) (l : Nat) (e : E) (k : K) (m : M) (word : Vouched n t says (.opens i k m)) :
      Became i s now (.sealed to l (S.commit k m) e) (sealedAs to l ((S.salt to m).getD S.void))
  | refused (to : Key) (l : Nat) (c : C) (e : E) (word : Vouched (K := K) (M := M) n t says (.none_ i)) :
      Became i s now (.sealed to l c e) (sealedAs to l S.void)
  | expired (to : Key) (l : Nat) (c : C) (e : E) (late : s + keys < now) : Became i s now (.sealed to l c e) (sealedAs to l S.void)

variable {S n t keys says}

theorem Became.later {i s now now' : Nat} {p : Post C E} {d : Deposit} (h : Became S n t keys says i s now p d) (le : now ≤ now') :
    Became S n t keys says i s now' p d := by
  cases h with
  | clear => exact .clear d
  | opened to l e k m word => exact .opened to l e k m word
  | refused to l c e word => exact .refused to l c e word
  | expired to l c e late => exact .expired to l c e (Nat.lt_of_lt_of_le late le)

/-- **The resolved entries are the posted ones, in Solana's order**: each has the number it was posted under, none is left out before another that is
resolved, and each became what its post allows. -/
theorem in_order {now : Nat} {q : Queue C E} (h : Since S n t keys says now q) :
    q.outs.length ≤ q.posts.length ∧
      ∀ i d, q.outs[i]? = some d → ∃ s p, q.posts[i]? = some (s, p) ∧ Became S n t keys says i s now p d := by
  induction h with
  | start => exact ⟨Nat.le_refl _, fun i d h => by simp at h⟩
  | wait _ le ih => exact ⟨ih.1, fun i d h => let ⟨s, p, at_, b⟩ := ih.2 i d h; ⟨s, p, at_, b.later le⟩⟩
  | @turn now q q' _ st ih =>
    obtain ⟨le, all⟩ := ih
    -- The next entry, resolved to `d`.
    have next : ∀ {s p d}, q.posts[q.outs.length]? = some (s, p) → Became S n t keys says q.outs.length s now p d →
        (q.outs ++ [d]).length ≤ q.posts.length ∧
          ∀ i d', (q.outs ++ [d])[i]? = some d' → ∃ s p, q.posts[i]? = some (s, p) ∧ Became S n t keys says i s now p d' := by
      intro s p d at_ b
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.1 at_
      refine ⟨by simp; omega, fun i d' h => ?_⟩
      rcases Nat.lt_trichotomy i q.outs.length with c | rfl | c
      · rw [List.getElem?_append_left c] at h; exact all i d' h
      · rw [List.getElem?_append_right (Nat.le_refl _)] at h
        simp at h; subst h; exact ⟨s, p, at_, b⟩
      · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
    cases st with
    | post p =>
      refine ⟨by simp; omega, fun i d h => ?_⟩
      obtain ⟨s, p', at_, b⟩ := all i d h
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.1 at_
      exact ⟨s, p', by rw [List.getElem?_append_left lt]; exact at_, b⟩
    | pass s d at_ => exact next at_ (.clear d)
    | opened s to l c e k m at_ _ is word => subst is; exact next at_ (.opened to l e k m word)
    | refused s to l c e at_ word => exact next at_ (.refused to l c e word)
    | expired s to l c e at_ late => exact next at_ (.expired to l c e late)

/-- **From `keys` slots after it was posted nobody is needed to resolve an entry**, and nobody can keep it from being resolved: anybody's calls resolve it
and all before it. -/
theorem nobody_is_needed {now : Nat} {q : Queue C E} (h : Since S n t keys says now q) {i : Nat} (hi : i < q.posts.length)
    (over : ∀ j s p, j ≤ i → q.posts[j]? = some (s, p) → s + keys < now) :
    ∃ q', Since S n t keys says now q' ∧ q'.posts = q.posts ∧ i < q'.outs.length := by
  -- By how many are left up to `i`.
  suffices ∀ (k : Nat) (q' : Queue C E), Since S n t keys says now q' → q'.posts = q.posts → i + 1 - q'.outs.length ≤ k →
      ∃ q'', Since S n t keys says now q'' ∧ q''.posts = q.posts ∧ i < q''.outs.length from this _ q h rfl (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro q' h' e le; exact ⟨q', h', e, by omega⟩
  | succ k ih =>
    intro q' h' e le
    by_cases done : i < q'.outs.length
    · exact ⟨q', h', e, done⟩
    have lt : q'.outs.length < q'.posts.length := by rw [e]; omega
    obtain ⟨⟨s, p⟩, at_⟩ : ∃ x, q'.posts[q'.outs.length]? = some x := ⟨_, List.getElem?_eq_getElem lt⟩
    have late := over q'.outs.length s p (by omega) (by rw [← e]; exact at_)
    have go : ∀ d, Turn S n t keys says now q' { q' with outs := q'.outs ++ [d] } →
        ∃ q'', Since S n t keys says now q'' ∧ q''.posts = q.posts ∧ i < q''.outs.length := fun d st =>
      ih _ (.turn h' st) e (by simp only [List.length_append, List.length_singleton]; omega)
    cases p with
    | clear d => exact go d (.pass q' s d at_)
    | sealed to l c x => exact go _ (.expired q' s to l c x at_ late)

/-- **An entry opens to one message**, on any two histories in which it was opened, by whichever holders: or two different openings of one commitment are at
hand. -/
theorem opened_to_one {k k' : K} {m m' : M} {c : C} (h : S.commit k m = c) (h' : S.commit k' m' = c) :
    (k = k' ∧ m = m') ∨ ((k, m) ≠ (k', m') ∧ S.commit k m = S.commit k' m') := by
  by_cases e : k = k' ∧ m = m'
  · exact .inl e
  · exact .inr ⟨fun q => e ⟨congrArg Prod.fst q, congrArg Prod.snd q⟩, h.trans h'.symm⟩

end Queue

/-! ### What a key holder does -/

/-- The holders that are not `corrupt` follow the rule: each signs an opening of entry `i` only when it made the envelope again from the key and got the one
that is there, and signs that there is none only when no key and message make it. -/
structure Holders (S : Sealing K M C E) (corrupt : Nat → Bool) (says : Nat → Word_ K M → Prop) (posts : List (Nat × Post C E)) : Prop where
  opens : ∀ i j k m, corrupt i = false → says i (.opens j k m) → ∃ s to l c, posts[j]? = some (s, .sealed to l c (S.envelope k m))
  none_ : ∀ i j, corrupt i = false → says i (.none_ j) → ∀ s to l c k m, posts[j]? ≠ some (s, .sealed to l c (S.envelope k m))

section Holders

variable {S : Sealing K M C E} {corrupt : Nat → Bool} {says : Nat → Word_ K M → Prop} [∀ i w, Decidable (says i w)]
  {posts : List (Nat × Post C E)} {n t f : Nat}

/-- Among `t > f` that signed, one is not corrupt. -/
theorem one_honest (hC : cnt n corrupt ≤ f) (ht : f < t) {w : Word_ K M} (v : Vouched n t says w) : ∃ i, corrupt i = false ∧ says i w := by
  have h := cnt_split n (fun i => decide (says i w)) corrupt
  obtain ⟨i, _, hi⟩ := exists_of_cnt_pos n (fun i => decide (says i w) && !corrupt i) (by unfold Vouched at v; omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hi
  exact ⟨i, hi.2, hi.1⟩

/-- **The sender has no choice**: what is opened is what the envelope on Solana makes of its key. An envelope that no key makes is opened for nobody, its
sender included, whatever the sender knows and whatever `f` holders sign with it. -/
theorem sender_has_no_choice (hH : Holders S corrupt says posts) (hC : cnt n corrupt ≤ f) (ht : f < t) {j : Nat} {k : K} {m : M}
    (v : Vouched n t says (.opens j k m)) : ∃ s to l c, posts[j]? = some (s, .sealed to l c (S.envelope k m)) := by
  obtain ⟨i, hi, hs⟩ := one_honest hC ht v
  exact hH.opens i j k m hi hs

/-- **A sound entry is not refused.** -/
theorem sound_is_not_refused (hH : Holders S corrupt says posts) (hC : cnt n corrupt ≤ f) (ht : f < t) {j s l : Nat} {to : Key} {c : C} {k : K} {m : M}
    (at_ : posts[j]? = some (s, .sealed to l c (S.envelope k m))) : ¬ Vouched (K := K) (M := M) n t says (.none_ j) := fun v => by
  obtain ⟨i, hi, hs⟩ := one_honest hC ht v
  exact hH.none_ i j hi hs s to l c k m at_

/-- **What the holders can do to a sealed entry**: of a sound one, let it be opened to its own message or, once its `keys` slots are over and not before, be void because they were silent. Its place, and what
any other entry says, are not theirs to change. `inj`: an envelope has one key and message in it. -/
theorem holders_open_or_are_silent (hH : Holders S corrupt says posts) (hC : cnt n corrupt ≤ f) (ht : f < t) {keys j s l now : Nat} {to : Key} {k : K} {m : M}
    {d : Deposit} (inj : ∀ k' m', S.envelope k' m' = S.envelope k m → k' = k ∧ m' = m)
    (at_ : posts[j]? = some (s, .sealed to l (S.commit k m) (S.envelope k m)))
    (b : Became S n t keys says j s now (.sealed to l (S.commit k m) (S.envelope k m)) d) :
    d = sealedAs to l ((S.salt to m).getD S.void) ∨ (d = sealedAs to l S.void ∧ s + keys < now) := by
  generalize ep : Post.sealed to l (S.commit k m) (S.envelope k m) = p at b
  cases b with
  | clear => cases ep
  | opened to' l' e k' m' word =>
    obtain ⟨s', to'', l'', c, at'⟩ := sender_has_no_choice hH hC ht word
    rw [at_] at at'
    simp only [Option.some.injEq, Prod.mk.injEq, Post.sealed.injEq] at at' ep
    obtain ⟨rfl, rfl, _, _⟩ := ep
    obtain ⟨_, _, _, _, ee⟩ := at'
    obtain ⟨rfl, rfl⟩ := inj k' m' ee.symm
    exact .inl rfl
  | refused to' l' c e word => exact absurd word (sound_is_not_refused hH hC ht at_)
  | expired to' l' c e late =>
    simp only [Post.sealed.injEq] at ep
    obtain ⟨rfl, rfl, _, _⟩ := ep
    exact .inr ⟨rfl, late⟩

end Holders

/-! ## 2. The pads -/

/-- The pads given out: of envelope `e`, by holder `i`. A pad is hashed with the whole envelope, so one of another envelope, a copy of this
one's parts under another payer included, opens nothing of it. -/
abbrev Pads (E : Type) := E → Nat → Bool

/-- **An envelope without a place stays sealed**: one that is not among the posts that are final on Solana has the pads of the corrupt holders alone. So nothing is
read before its place is fixed, and what never landed is never read. -/
theorem unplaced_stays_sealed {pads : Pads E} {corrupt : Nat → Bool} {posts : List (Nat × Post C E)} {n t f : Nat}
    (rule : ∀ e i, corrupt i = false → pads e i = true → ∃ (j s : Nat) (to : Key) (l : Nat) (c : C), posts[j]? = some (s, Post.sealed to l c e))
    (hC : cnt n corrupt ≤ f) (ht : f < t) {e : E} (no : ∀ (j s : Nat) (to : Key) (l : Nat) (c : C), posts[j]? ≠ some (s, Post.sealed to l c e)) :
    cnt n (pads e) ≤ f ∧ cnt n (pads e) < t := by
  have h := cnt_split n (pads e) corrupt
  have z : cnt n (fun i => pads e i && !corrupt i) = 0 := by
    rcases Nat.eq_zero_or_pos (cnt n fun i => pads e i && !corrupt i) with z | p
    · exact z
    · obtain ⟨i, _, hi⟩ := exists_of_cnt_pos n _ p
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
      obtain ⟨j, s, to, l, c, q⟩ := rule e i hi.2 hi.1
      exact absurd q (no j s to l c)
  omega

/-- **Keys that a stretch of time shares open what missed it.** Envelopes 0 and 1 are sealed to one window; 0 landed and 1 did not, because its transaction was
dropped, and whoever saw it kept it. Of three holders with one corrupt, two give out the window's key for 0, and that opens 1. -/
#tooth tooth_a_key_for_the_window_opens_what_missed_it :
    let window : Nat → Nat := fun _ => 7
    let landed : Nat → Bool := (· == 0)
    let gives : Nat → Nat → Bool := fun w i => i < 2 && (List.range 2).any fun e => landed e && window e == w
    landed 1 = false ∧ 2 ≤ cnt 3 (gives (window 1)) ∧ cnt 3 (fun i => decide (i < 2) && landed 1) = 0 := by
  decide

/-! ## 3. The state -/

/-- What the message with a salt does to a ledger that has its lamports, or nothing where it does not run. -/
abbrev Law := L2State → Digest → Option L2State

/-- The ledger with the entry `d` for the account it goes to, if one can take it. -/
def credit (cfg : Config) (s : L2State) (d : Deposit) : Option L2State :=
  (taken cfg s d).map fun v =>
    { s with accounts := put d.to v s.accounts, vault := if cfg.counted d.asset then bump d.asset d.amount s.vault else s.vault, inbox := s.inbox + 1 }

/-- An entry goes back. -/
def back (s : L2State) : L2State := { s with inbox := s.inbox + 1 }

/-- **What an entry does**, and nobody has a say in it. -/
def take (cfg : Config) (law : Law) (s : L2State) (d : Deposit) : L2State :=
  match credit cfg s d, d.call with
  | none, _ => back s
  | some u, none => u
  | some u, some m => (law u m).getD (back s)

/-- The state after the entries `ds`. -/
def replay (cfg : Config) (law : Law) (s : L2State) (ds : List Deposit) : L2State := ds.foldl (take cfg law) s

variable {P : Type}

/-- **A batch of entries alone**, as the kernel's actions: each entry is taken by the account it is for, or is the account that comes down, or goes
back where that cannot be; a message runs next,
as what the entry ordered and with evidence, or goes back because it does not run. -/
inductive Took (cfg : Config) (be : Backend P) (law : Law) : L2State → List (Action P) → L2State → Prop where
  | done (s : L2State) : Took cfg be law s [] s
  | value {s u s' : L2State} {as : List (Action P)} (d : Deposit) (next : cfg.deposits[s.inbox]? = some d) (kind : d.call = none)
      (h : apply cfg be s .deposit = some u) (rest : Took cfg be law u as s') : Took cfg be law s (.deposit :: as) s'
  | refund {s u s' : L2State} {as : List (Action P)} (d : Deposit) (next : cfg.deposits[s.inbox]? = some d) (kind : d.call = none)
      (why : credit cfg s d = none) (h : apply cfg be s (.refund d) = some u) (rest : Took cfg be law u as s') : Took cfg be law s (.refund d :: as) s'
  | ran {s u w s' : L2State} {as : List (Action P)} (d : Deposit) (m : Digest) (e : Exec P) (p : P) (next : cfg.deposits[s.inbox]? = some d)
      (kind : d.call = some m) (h : apply cfg be s .deposit = some u) (ordered : e.evidence = .ordered p) (wrote : e.writes ≠ [])
      (h' : apply cfg be u (.exec e) = some w) (rest : Took cfg be law w as s') : Took cfg be law s (.deposit :: .exec e :: as) s'
  | returned {s u s' : L2State} {as : List (Action P)} (d : Deposit) (m : Digest) (next : cfg.deposits[s.inbox]? = some d) (kind : d.call = some m)
      (why : ∀ v, credit cfg s d = some v → law v m = none) (h : apply cfg be s (.refund d) = some u) (rest : Took cfg be law u as s') :
      Took cfg be law s (.refund d :: as) s'

/-- Evidence of an ordered message shows what the law says it does. -/
def Faithful (cfg : Config) (be : Backend P) (law : Law) : Prop :=
  ∀ (u w : L2State) (e : Exec P) (p : P) (m : Digest), e.evidence = .ordered p → e.writes ≠ [] → cfg.salt e.tx = some m →
    apply cfg be u (.exec e) = some w → law u m = some w

/-- The law leaves the queue where it was: a message cannot take an entry in. -/
def Keeps (law : Law) : Prop := ∀ u w m, law u m = some w → w.inbox = u.inbox

theorem apply_deposit {cfg : Config} {be : Backend P} {s : L2State} {d : Deposit} (next : cfg.deposits[s.inbox]? = some d) :
    apply cfg be s .deposit = credit cfg s d := by
  simp only [apply, next, credit]
  cases taken cfg s d <;> rfl

theorem apply_refund {cfg : Config} {be : Backend P} {s u : L2State} {d : Deposit} (h : apply cfg be s (.refund d) = some u) :
    u = back s := by
  simp only [apply] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- An exec of an ordered message is of the message of the entry taken last. -/
theorem ordered_salt {cfg : Config} {be : Backend P} {u w : L2State} {e : Exec P} {p : P} (o : e.evidence = .ordered p) (wrote : e.writes ≠ [])
    (h : apply cfg be u (.exec e) = some w) : (cfg.deposits[u.inbox - 1]?).bind (·.call) = cfg.salt e.tx ∧ (cfg.salt e.tx).isSome = true := by
  have ne : e.writes.isEmpty = false := by cases q : e.writes with
    | nil => exact absurd q wrote
    | cons => rfl
  simp only [apply, exec, clear, ne, o, Bool.false_or] at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i t
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, inTurn, bne_iff_ne, ne_eq] at t
        exact ⟨eq_of_beq t.2.2, t.2.1.2⟩
  · cases h

theorem credit_inbox {cfg : Config} {s u : L2State} {d : Deposit} (h : credit cfg s d = some u) : u.inbox = s.inbox + 1 := by
  simp only [credit, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h; rfl

theorem take_inbox {cfg : Config} {law : Law} (hk : Keeps law) (s : L2State) (d : Deposit) : (take cfg law s d).inbox = s.inbox + 1 := by
  unfold take
  split
  · rfl
  · rename_i h _; exact credit_inbox h
  · rename_i u m h _
    cases e : law u m with
    | none => rfl
    | some w => rw [Option.getD_some, hk u w m e]; exact credit_inbox h

/-- One entry, and then the rest. -/
theorem replay_next {cfg : Config} {law : Law} (hk : Keeps law) {s s' : L2State} {d : Deposit} (next : cfg.deposits[s.inbox]? = some d)
    (ih : (take cfg law s d).inbox ≤ s'.inbox ∧
      s' = replay cfg law (take cfg law s d) ((cfg.deposits.drop (take cfg law s d).inbox).take (s'.inbox - (take cfg law s d).inbox))) :
    s.inbox ≤ s'.inbox ∧ s' = replay cfg law s ((cfg.deposits.drop s.inbox).take (s'.inbox - s.inbox)) := by
  obtain ⟨le, e⟩ := ih
  rw [take_inbox hk] at le e
  refine ⟨by omega, ?_⟩
  obtain ⟨lt, is⟩ := List.getElem?_eq_some_iff.1 next
  rw [List.drop_eq_getElem_cons lt, is, show s'.inbox - s.inbox = (s'.inbox - (s.inbox + 1)) + 1 by omega, List.take_succ_cons]
  exact e

/-- **A batch of entries leaves the state that Solana's entries determine**: the replay of those from the first not taken before to the last it took. Who
made the batch, and where it was cut, are not in it. -/
theorem took_is_replay {cfg : Config} {be : Backend P} {law : Law} (hf : Faithful cfg be law) (hk : Keeps law) {s s' : L2State} {as : List (Action P)}
    (h : Took cfg be law s as s') : s.inbox ≤ s'.inbox ∧ s' = replay cfg law s ((cfg.deposits.drop s.inbox).take (s'.inbox - s.inbox)) := by
  induction h with
  | done s => exact ⟨Nat.le_refl _, by simp [replay]⟩
  | @value s u s' as d next kind h rest ih =>
    rw [apply_deposit next] at h
    refine replay_next hk next ?_
    rw [show take cfg law s d = u by simp only [take, h, kind]]; exact ih
  | @refund s u s' as d next kind why h rest ih =>
    obtain rfl := apply_refund h
    refine replay_next hk next ?_
    rw [show take cfg law s d = back s by simp only [take, why]]; exact ih
  | @ran s u w s' as d m e p next kind h ordered wrote h' rest ih =>
    rw [apply_deposit next] at h
    have salt : cfg.salt e.tx = some m := by
      have := (ordered_salt ordered wrote h').1
      rw [credit_inbox h, Nat.add_sub_cancel, next] at this
      exact this.symm.trans kind
    refine replay_next hk next ?_
    rw [show take cfg law s d = w by simp only [take, h, kind, hf u w e p m ordered wrote salt h', Option.getD_some]]; exact ih
  | @returned s u s' as d m next kind why h rest ih =>
    obtain rfl := apply_refund h
    refine replay_next hk next ?_
    have : take cfg law s d = back s := by
      unfold take
      cases c : credit cfg s d with
      | none => rfl
      | some v => simp only [kind, why v c, Option.getD_none]
    rw [this]; exact ih

theorem replay_append {cfg : Config} {law : Law} (s : L2State) (a b : List Deposit) : replay cfg law s (a ++ b) = replay cfg law (replay cfg law s a) b :=
  List.foldl_append

/-- The states of a vault that takes entries alone, batch after batch. -/
inductive Settled (cfg : Config) (be : Backend P) (law : Law) (s₀ : L2State) : L2State → Prop where
  | start : Settled cfg be law s₀ s₀
  | batch {s s' : L2State} {as : List (Action P)} (h : Settled cfg be law s₀ s) (b : Took cfg be law s as s') : Settled cfg be law s₀ s'

/-- **Every settled state is the replay of what Solana holds up to it**, from the vault's first state. -/
theorem settled_is_replay {cfg : Config} {be : Backend P} {law : Law} (hf : Faithful cfg be law) (hk : Keeps law) {s₀ s : L2State} (z : s₀.inbox = 0)
    (h : Settled cfg be law s₀ s) : s = replay cfg law s₀ (cfg.deposits.take s.inbox) := by
  induction h with
  | start => simp [z, replay]
  | @batch s s' as _ b ih =>
    obtain ⟨le, e⟩ := took_is_replay hf hk b
    have cut : cfg.deposits.take s'.inbox = cfg.deposits.take s.inbox ++ (cfg.deposits.drop s.inbox).take (s'.inbox - s.inbox) := by
      rw [← List.take_add]; congr 1; omega
    rw [cut, replay_append, ← ih]; exact e

/-- **Two who read Solana have one state.** Two histories of one queue, settled by whomever in whatever batches, that took as many entries are in one state. -/
theorem readers_agree {cfg : Config} {be : Backend P} {law : Law} (hf : Faithful cfg be law) (hk : Keeps law) {s₀ s s' : L2State} (z : s₀.inbox = 0)
    (h : Settled cfg be law s₀ s) (h' : Settled cfg be law s₀ s') (e : s.inbox = s'.inbox) : s = s' := by
  rw [settled_is_replay hf hk z h, settled_is_replay hf hk z h', e]

/-- What the law says a message does, somebody who has the state and the message can show. -/
def Shown (cfg : Config) (be : Backend P) (law : Law) : Prop :=
  ∀ (u w : L2State) (m : Digest), law u m = some w → ((cfg.deposits[u.inbox - 1]?).bind (·.call)) = some m →
    ∃ (e : Exec P) (p : P), e.evidence = .ordered p ∧ e.writes ≠ [] ∧ apply cfg be u (.exec e) = some w

/-- **Anybody can settle the next entry**, from the state and the entry alone, whatever the entry is: no entry stops the ones behind it. -/
theorem anybody_can_settle {cfg : Config} {be : Backend P} {law : Law} (hs : Shown cfg be law) {s : L2State} {d : Deposit}
    (next : cfg.deposits[s.inbox]? = some d) : ∃ as, Took cfg be law s as (take cfg law s d) := by
  have goes : (taken cfg s d = none ∨ d.call.isSome = true ∨ d.account.isSome = true) → apply cfg be s (.refund d) = some (back s) := fun c => by
    simp only [apply, next, true_and, c, ite_true, back]
  cases c : credit cfg s d with
  | none =>
    have no : taken cfg s d = none := by simpa [credit] using c
    have e : take cfg law s d = back s := by simp only [take, c]
    rw [e]
    cases k : d.call with
    | none => exact ⟨_, .refund d next k c (goes (.inl no)) (.done _)⟩
    | some m => exact ⟨_, .returned d m next k (fun v h => by rw [c] at h; cases h) (goes (.inl no)) (.done _)⟩
  | some u =>
    have dep : apply cfg be s .deposit = some u := by rw [apply_deposit next]; exact c
    cases k : d.call with
    | none =>
      rw [show take cfg law s d = u by simp only [take, c, k]]
      exact ⟨_, .value d next k dep (.done _)⟩
    | some m =>
      cases l : law u m with
      | none =>
        rw [show take cfg law s d = back s by simp only [take, c, k, l, Option.getD_none]]
        exact ⟨_, .returned d m next k (fun v h => by rw [c] at h; cases h; exact l) (goes (.inr (.inl (by rw [k]; rfl)))) (.done _)⟩
      | some w =>
        rw [show take cfg law s d = w by simp only [take, c, k, l, Option.getD_some]]
        obtain ⟨e, p, o, wrote, run⟩ := hs u w m l (by rw [credit_inbox c, Nat.add_sub_cancel, next]; exact k)
        exact ⟨_, .ran d m e p next k dep o wrote run (.done _)⟩

/-- The transaction of a message takes no entry in. -/
theorem exec_inbox {cfg : Config} {be : Backend P} {u w : L2State} {e : Exec P} (h : apply cfg be u (.exec e) = some w) : w.inbox = u.inbox := by
  simp only [apply, exec, clear] at h
  repeat' split at h
  all_goals first | (obtain rfl := Option.some.inj h; rfl) | cases h

/-- Whatever ordered evidence shows of one message in one state, it shows one end of it. -/
def OneEnd (cfg : Config) (be : Backend P) : Prop :=
  ∀ (u w w' : L2State) (e e' : Exec P) (p p' : P) (m : Digest), e.evidence = .ordered p → e'.evidence = .ordered p' → e.writes ≠ [] → e'.writes ≠ [] →
    cfg.salt e.tx = some m → cfg.salt e'.tx = some m → apply cfg be u (.exec e) = some w → apply cfg be u (.exec e') = some w' → w = w'

open Classical in
/-- **That is all this mode asks of evidence**: where it holds there is a law, what the evidence shows, and with it all the theorems above. -/
theorem a_law_there_is {cfg : Config} {be : Backend P} : OneEnd cfg be ↔ ∃ law, Faithful cfg be law ∧ Keeps law ∧ Shown cfg be law := by
  constructor
  · intro one
    let ends := fun (u : L2State) (m : Digest) (w : L2State) =>
      ∃ (e : Exec P) (p : P), e.evidence = .ordered p ∧ e.writes ≠ [] ∧ cfg.salt e.tx = some m ∧ apply cfg be u (.exec e) = some w
    let law : Law := fun u m => if q : ∃ w, ends u m w then some q.choose else none
    have says : ∀ u w m, law u m = some w → ends u m w := fun u w m h => by
      simp only [law] at h
      split at h
      · rename_i q; obtain rfl := Option.some.inj h; exact q.choose_spec
      · cases h
    refine ⟨law, fun u w e p m o n s h => ?_, fun u w m h => ?_, fun u w m h _ => ?_⟩
    · have q : ∃ w, ends u m w := ⟨w, e, p, o, n, s, h⟩
      obtain ⟨e', p', o', n', s', h'⟩ := q.choose_spec
      simp only [law, dite_eq_left q]
      exact congrArg some (one u _ w e' e p' p m o' o n' n s' s h' h)
    · obtain ⟨e, _, _, _, _, r⟩ := says u w m h; exact exec_inbox r
    · obtain ⟨e, p, o, n, _, r⟩ := says u w m h; exact ⟨e, p, o, n, r⟩
  · rintro ⟨law, hf, _, _⟩ u w w' e e' p p' m o o' n n' s s' h h'
    exact Option.some.inj ((hf u w e p m o n s h).symm.trans (hf u w' e' p' m o' n' s' h'))

/-! ### What the conditions rule out -/

/-- **A batch that may give back a message that runs has a choice**: with `returned` not asking why, one entry leaves two states. -/
#tooth tooth_a_message_given_back_at_will : ∀ (cfg : Config) (law : Law) (s u w : L2State) (d : Deposit) (m : Digest),
    credit cfg s d = some u → d.call = some m → law u m = some w → w.accounts ≠ s.accounts → take cfg law s d = w ∧ take cfg law s d ≠ back s := by
  intro cfg law s u w d m c k l ne
  have e : take cfg law s d = w := by simp only [take, c, k, l, Option.getD_some]
  exact ⟨e, fun q => ne (by rw [← e, q]; rfl)⟩

/-- **A leg picked later is no message for this mode**: evidence that shows two ends of one message from one state is faithful to no law. A message that asks for a leg
of a verifier key's account and does not name the commitment after it is of that kind. -/
#tooth tooth_a_leg_picked_later : ∀ (cfg : Config) (be : Backend P) (u w w' : L2State) (e e' : Exec P) (p p' : P) (m : Digest),
    e.evidence = .ordered p → e'.evidence = .ordered p' → e.writes ≠ [] → e'.writes ≠ [] → cfg.salt e.tx = some m → cfg.salt e'.tx = some m →
    apply cfg be u (.exec e) = some w → apply cfg be u (.exec e') = some w' → w ≠ w' → ∀ law, ¬ Faithful cfg be law := by
  intro cfg be u w w' e e' p p' m o o' n n' s s' h h' ne law hf
  exact ne (Option.some.inj ((hf u w e p m o n s h).symm.trans (hf u w' e' p' m o' n' s' h')))

#assert_std_axioms in_order nobody_is_needed opened_to_one one_honest sender_has_no_choice sound_is_not_refused holders_open_or_are_silent unplaced_stays_sealed
  took_is_replay settled_is_replay readers_agree anybody_can_settle a_law_there_is tooth_a_key_for_the_window_opens_what_missed_it tooth_a_message_given_back_at_will
  tooth_a_leg_picked_later

end PanZk.Zkvm.SolanaSquared.Mempool
