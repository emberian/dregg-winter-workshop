-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.HeldChains
import PanZk.Zkvm.MemberVotes

/-!
# A staker on the rules, as a program

`Finality` and `CertifiedGrowth` say what holds of the stakers' votes and signatures when the stakers on the rules keep some rules: `Follows`, `VotesAtLocks`, `PrevotesAbove`, `PrevotesHeld`, `HoldsViable`,
`SignsSpans`, `SignsAhead`, `SignsLocked`. Here is what such a staker runs (`Staker.step`), and that every rule holds of it. So "on the rules" has one meaning: it runs this program.

**The program** is that of the node (`panzk/crates/solana-squared-node/src/core`). A staker has where it votes, which is the statement that the last lock it took ends (`Staker.at_`; `producers.rs`, `Chain::voting`), a record of
its votes for each such place (`MemberVotes.Stand`), the chains it was shown, the last prevotes of a quorum it knows there (`Chain::polka`), the locks it took, and the last statement it signed. It is asked
for five things:

* `chain`: take note of a chain (`Chain::consider`);
* `call`: prevote a block in a round (`committee.rs`, `Seat::called` and `Seat::decide`). It does so for a block above its last lock that is on the chain it holds; once it knows that a quorum prevoted a block, for that block alone or for one that the call shows a
  quorum's prevotes for, and in a later round. Then `Member::prevote_from` decides;
* `polka`: precommit what a quorum prevoted (`Seat::polka`). It holds a chain with that block from then on (`Chain::prefer`). Then `Member::precommit` decides;
* `lock`: take a lock (`Chain::lock_by`). It votes after it from then on. One from before the last is noted when its block is on the chain;
* `sign`: sign the statement of a block of a lock it took (`finals.rs`, `Finals::hold`), if it signed none of that number or a later one but this same (`voter.rs`, `Voter::sign`).

**The network** (`Network`) is all the stakers, the votes that were cast, the statements that were signed, and `held`, which nobody reads: what each had been shown when it prevoted by the chains alone. `Network.step` is one of: a
staker off the rules casts any vote or signs any statement, or a staker on them is asked for any of the five by anybody. `Reached` is every state that such steps lead to from the empty one. Order, loss, repetition and delay of messages are in that: whoever asks may ask anything, at
any time. What is asked of the signatures is that those of a staker on the rules are its own: a certificate is good when the votes it names were cast.

**What holds of every state reached:**

* `reached_follows`, `reached_votes_at_locks`, `reached_prevotes_above`, `reached_signs_spans`, `reached_signs_locked`, `reached_signs_ahead`, `reached_prevotes_held`: the rules.
* `reached_holds_viable`: the chains that stakers held when they prevoted are viable, if the network gave them what `Delivers` says: blocks on the rules within the delay. That is of the network and not of the stakers.
* `one_statement_a_number`, `certified_blocks_are_one_chain`, `a_lock_keeps_what_settled`: the theorems of `Finality` and `CertifiedGrowth` with these in place of their premises. What they still ask of the stakers is that those not off the rules, more than two thirds of
  the stake, run the program.
* `the_program_locks_and_signs`: four stakers, one of them off the rules and voting for two blocks. Two rounds; the second locks a block of two, and three stakers sign its two statements, which are certified.

**Where the node does more or otherwise.** It gives its vote again when it is asked again; here that is no step, as the vote is cast already. It asks at more places than are needed here (whether a round is to come, whether a round is an old one, how soon after its last vote), and
a program that refuses more is on the rules as well. It checks that all blocks of a lock but the first are empty, which is for the keys. It holds back a chain whose batch it has not checked. It takes no chain without a block whose certificate it has, also when it
lacks the lock (`Chain::certify`): what it holds is then the best of fewer chains than `Staker.holds` chooses among, and `reached_holds_viable` does not speak of a node in that state. When it was away it takes certified statements from the others and signs the ones after them
(`Finals::show`), where the staker here signs by its own locks alone: a certified statement is one whose blocks are locked (`certified_is_locked`), and there is one a number.
-/

namespace PanZk.Zkvm.Samasika.Finality

open PanZk.Zkvm.MemberVotes

set_option autoImplicit false

section Program

variable {ι α : Type} [DecidableEq ι] [DecidableEq α]

/-- A certificate of votes: the number is the statement that they are after, and the block is a chain. -/
abbrev VoteCert (ι α : Type) := MemberVotes.Cert (Statement α) ι (List α)

/-- A quorum of the votes after the statement `h`: by its table. -/
def byStake (table : Statement α → Table ι) : Statement α → (ι → Bool) → Bool := fun h s => decide ((table h).Quorum s)

omit [DecidableEq ι] [DecidableEq α] in
theorem byStake_grows (table : Statement α → Table ι) : Grows (byStake table) := fun h a b le q => by
  simp only [byStake, decide_eq_true_eq] at q ⊢
  have : (table h).signed a ≤ (table h).signed b := weight_mono _ fun i _ => le i
  unfold Table.Quorum at *
  omega

/-- The blocks of `v` above the chain `c`. -/
def blocksAbove (c v : List α) : List α := v.take (v.length - c.length)

/-- `v` has the chain `c` and goes on from it. -/
def goesOn (c v : List α) : Bool := c.isSuffixOf v && decide (v ≠ c)

theorem goesOn_spec {c v : List α} (h : goesOn c v = true) : blocksAbove c v ≠ [] ∧ v = blocksAbove c v ++ c := by
  simp only [goesOn, Bool.and_eq_true, List.isSuffixOf_iff_suffix, decide_eq_true_eq] at h
  obtain ⟨⟨w, rfl⟩, ne⟩ := h
  have e : blocksAbove c (w ++ c) = w := by simp [blocksAbove]
  rw [e]
  exact ⟨fun n => ne (by rw [n]; rfl), rfl⟩

/-- What a staker goes by. -/
structure Staker (α : Type) where
  /-- It votes after this statement, which its last lock ends. -/
  at_ : Statement α := []
  stands : Statement α → Stand (List α) := fun _ => {}
  /-- The chains it was shown, each with the slot. -/
  shown : List (Nat × List α) := []
  /-- The round and block of the last prevotes of a quorum that it knows, where it votes. -/
  polka : Option (Nat × List α) := none
  /-- The locks it took: the statement that the votes were after, and the block. -/
  locks : List (Statement α × List α) := []
  /-- The last statement it signed. -/
  said : Option (Statement α) := none

/-- **The chain it holds**: of those it was shown with its last lock's block, or with the one that a quorum prevoted since, what the rule takes. -/
def Staker.holds (better : Nat → List α → List α → Bool) (s : Staker α) : List α := tipHaving better (s.polka.elim (s.at_.headD []) (·.2)) s.shown

/-- `Chain::prefer`: the later prevotes count. -/
def Staker.prefer (s : Staker α) (c : VoteCert ι α) : Staker α :=
  if s.polka.any (fun p => decide (c.ballot.round ≤ p.1)) then s else { s with polka := some (c.ballot.round, c.ballot.block) }

def Staker.stand (s : Staker α) (h : Statement α) (t : Stand (List α)) : Staker α := { s with stands := fun x => if x = h then t else s.stands x }

/-- What a staker is asked. -/
inductive Input (ι α : Type) where
  | chain (slot : Nat) (c : List α)
  /-- Prevote `v`, first proposed in round `first`, in `round`. It is slot `now`. -/
  | call (now round : Nat) (v : List α) (first : Nat) (valid : Option (VoteCert ι α))
  | polka (c : VoteCert ι α)
  | lock (c : VoteCert ι α)
  /-- Sign the statement of the block `drop` blocks below `v`, which was locked by the votes after `h`. -/
  | sign (h : Statement α) (v : List α) (drop : Nat)

/-- What a staker did: how it goes on, its vote, the slot of a prevote that it cast by the chains it was shown alone, and the statement it signed, with the lock it did that for. -/
structure Did (α : Type) where
  next : Staker α
  vote : Option (Ballot (Statement α) (List α)) := none
  held : Option Nat := none
  signs : Option (Statement α × List α × Statement α) := none

/-- **Prevote** (`Seat::called`, `Seat::decide`). -/
def Staker.call (good : VoteCert ι α → Bool) (better : Nat → List α → List α → Bool) (s : Staker α) (now round : Nat) (v : List α) (first : Nat)
    (valid : Option (VoteCert ι α)) : Option (Did α) :=
  if valid.any (fun c => !(decide (c.ballot.num = s.at_ ∧ c.ballot.phase = .prevote ∧ c.ballot.block = v) && good c)) then none else
  let t := valid.elim s s.prefer
  if !(s.shown.all (fun e => decide (e.1 < now)) && goesOn (s.at_.headD []) v && v.isSuffixOf (t.holds better)) then none
  else if t.polka.any (fun p => decide (round ≤ p.1) || (decide (p.2 ≠ v) && valid.isNone)) then none
  else ((s.stands s.at_).prevote good s.at_ round v first valid).map fun x =>
    { next := t.stand s.at_ x, vote := some ⟨s.at_, .prevote, round, v⟩, held := if t.polka.isNone then some now else none }

/-- **Precommit** (`Seat::polka`). -/
def Staker.hear (good : VoteCert ι α → Bool) (better : Nat → List α → List α → Bool) (s : Staker α) (c : VoteCert ι α) : Option (Did α) :=
  if !(decide (c.ballot.num = s.at_ ∧ c.ballot.phase = .prevote) && good c) then none
  else if c.ballot.block.isSuffixOf ((s.prefer c).holds better) then
    match (s.stands s.at_).precommit good s.at_ c with
    | some x => some { next := (s.prefer c).stand s.at_ x, vote := some { c.ballot with phase := .precommit } }
    | none => some { next := s.prefer c }
  else some { next := s.prefer c }

/-- **Take a lock** (`Chain::lock_by`). -/
def Staker.take (good : VoteCert ι α → Bool) (s : Staker α) (c : VoteCert ι α) : Option (Did α) :=
  let h := c.ballot.num
  let v := c.ballot.block
  if !(decide (c.ballot.phase = .precommit) && good c && goesOn (h.headD []) v) then none
  else if s.at_.length ≤ h.length then
    some { next := { s with at_ := spanOn h (h.headD []) (blocksAbove (h.headD []) v), polka := none, locks := (h, v) :: s.locks } }
  else if v.isSuffixOf (s.at_.headD []) then some { next := { s with locks := (h, v) :: s.locks } }
  else none

/-- **Sign a statement** (`Finals::hold`, `Voter::sign`). -/
def Staker.sign (s : Staker α) (h : Statement α) (v : List α) (drop : Nat) : Option (Did α) :=
  let p := spanOn h (h.headD []) ((blocksAbove (h.headD []) v).drop drop)
  if (h, v) ∈ s.locks ∧ drop < (blocksAbove (h.headD []) v).length ∧ s.said.all (fun x => decide (x.length < p.length ∨ x = p)) = true then
    some { next := { s with said := some p }, signs := some (h, v, p) }
  else none

/-- **The program of a staker on the rules.** -/
def Staker.step (good : VoteCert ι α → Bool) (better : Nat → List α → List α → Bool) (s : Staker α) : Input ι α → Option (Did α)
  | .chain slot c => if s.shown.all (fun e => decide (e.1 ≤ slot)) then some { next := { s with shown := s.shown ++ [(slot, c)] } } else none
  | .call now round v first valid => s.call good better now round v first valid
  | .polka c => s.hear good better c
  | .lock c => s.take good c
  | .sign h v drop => s.sign h v drop

/-- A statement that was signed, and the lock it was signed for. -/
structure Signed (ι α : Type) where
  who : ι
  after : Statement α
  block : List α
  stmt : Statement α
  deriving DecidableEq

/-- What a staker had been shown when it prevoted by the chains alone. -/
structure Held (ι α : Type) where
  who : ι
  slot : Nat
  after : Statement α
  evs : List (Nat × List α)

/-- All the stakers, and what they said. -/
structure Network (ι α : Type) where
  pool : Pool (Statement α) ι (List α) := []
  stakers : ι → Staker α := fun _ => {}
  signed : List (Signed ι α) := []
  held : List (Held ι α) := []

inductive Move (ι α : Type) where
  /-- A staker off the rules casts a vote. -/
  | votes (i : ι) (b : Ballot (Statement α) (List α))
  /-- And signs a statement. -/
  | says (i : ι) (e : Statement α × List α × Statement α)
  /-- A staker on the rules is asked something. -/
  | asks (i : ι) (x : Input ι α)

/-- The network after staker `i` did `d`. -/
def Network.after (n : Network ι α) (i : ι) (d : Did α) : Network ι α where
  pool := (d.vote.toList.map fun b => (i, b)) ++ n.pool
  stakers := fun j => if j = i then d.next else n.stakers j
  signed := (d.signs.toList.map fun e => ⟨i, e.1, e.2.1, e.2.2⟩) ++ n.signed
  held := (d.held.toList.map fun t => ⟨i, t, (n.stakers i).at_, (n.stakers i).shown⟩) ++ n.held

def Network.step (table : Statement α → Table ι) (better : Nat → List α → List α → Bool) (off : ι → Bool) (n : Network ι α) : Move ι α → Option (Network ι α)
  | .votes i b => if off i then some { n with pool := (i, b) :: n.pool } else none
  | .says i e => if off i then some { n with signed := ⟨i, e.1, e.2.1, e.2.2⟩ :: n.signed } else none
  | .asks i x => if off i then none else ((n.stakers i).step (MemberVotes.Cert.good (byStake table) n.pool) better x).map (n.after i)

/-- **The states of a network whose stakers not marked by `off` run the program**, whatever the others do. -/
inductive Reached (table : Statement α → Table ι) (better : Nat → List α → List α → Bool) (off : ι → Bool) : Network ι α → Prop where
  | start : Reached table better off {}
  | step {n n' : Network ι α} (m : Move ι α) : Reached table better off n → n.step table better off m = some n' → Reached table better off n'

/-- The votes that were cast, as `Finality` has them: for each statement, those of the number after it. -/
def Network.votes (n : Network ι α) (h : Statement α) : Votes ι (List α) :=
  ⟨fun r i v => cast n.pool i ⟨h, .prevote, r, v⟩, fun r i v => cast n.pool i ⟨h, .precommit, r, v⟩⟩

/-- The statements that were signed, as `Finality` has them. -/
def Network.net (n : Network ι α) (table : Statement α → Table ι) : Net ι α := ⟨table, fun i s => ∃ e ∈ n.signed, e.who = i ∧ e.stmt = s⟩

/-- For which block, of the number after `h`, each signed: the one that the lock is of. -/
def Network.signedFor (n : Network ι α) (h : Statement α) : ι → List α → Bool := fun i v => n.signed.any fun e => decide (e.who = i ∧ e.after = h ∧ e.block = v)

/-- The chains above the last lock that the stakers held when they prevoted by the chains alone, in the votes after `h`. -/
def Network.heldAfter (n : Network ι α) (better : Nat → List α → List α → Bool) (h : Statement α) : ι → Nat → List α → Prop := fun i t x =>
  ∃ e ∈ n.held, e.who = i ∧ e.slot = t ∧ e.after = h ∧ tipHaving better (h.headD []) e.evs = x ++ h.headD []

variable {table : Statement α → Table ι} {better : Nat → List α → List α → Bool} {off : ι → Bool} {n : Network ι α}

/-! ## What a staker's state has to do with what it said -/

theorem reach_polka {P : Pool (Statement α) ι (List α)} {h : Statement α} {r : Nat} {v : List α} :
    Reach (byStake table) P ⟨h, .prevote, r, v⟩ ↔ (table h).Quorum fun i => cast P i ⟨h, .prevote, r, v⟩ := decide_eq_true_iff

theorem reach_lock {P : Pool (Statement α) ι (List α)} {h : Statement α} {r : Nat} {v : List α} :
    Reach (byStake table) P ⟨h, .precommit, r, v⟩ ↔ (table h).Quorum fun i => cast P i ⟨h, .precommit, r, v⟩ := decide_eq_true_iff

/-- The votes `P` lock the blocks `w` above the last block of `h`. -/
def LocksAbove (table : Statement α → Table ι) (P : Pool (Statement α) ι (List α)) (h : Statement α) (w : List α) : Prop :=
  w ≠ [] ∧ ∃ r, Reach (byStake table) P ⟨h, .precommit, r, w ++ h.headD []⟩

/-- `h` ends the span of a lock. -/
def Ends (table : Statement α → Table ι) (P : Pool (Statement α) ι (List α)) (h : Statement α) : Prop :=
  h = [] ∨ ∃ h₀ w, LocksAbove table P h₀ w ∧ h = spanOn h₀ (h₀.headD []) w

theorem LocksAbove.grow {P P' : Pool (Statement α) ι (List α)} (sub : ∀ x ∈ P, x ∈ P') {h : Statement α} {w : List α} (l : LocksAbove table P h w) : LocksAbove table P' h w :=
  let ⟨ne, r, q⟩ := l
  ⟨ne, r, q.grow (byStake_grows table) sub⟩

theorem Ends.grow {P P' : Pool (Statement α) ι (List α)} (sub : ∀ x ∈ P, x ∈ P') {h : Statement α} (l : Ends table P h) : Ends table P' h :=
  l.imp id fun ⟨h₀, w, k, e⟩ => ⟨h₀, w, k.grow sub, e⟩

/-- **What holds of a staker that runs the program**, of what it goes by and all that it said. -/
structure Right (table : Statement α → Table ι) (better : Nat → List α → List α → Bool) (n : Network ι α) (i : ι) (s : Staker α) : Prop where
  keeps : ∀ h, Keeps (byStake table) n.pool i h (s.stands h)
  polka : ∀ p, s.polka = some p → Reach (byStake table) n.pool ⟨s.at_, .prevote, p.1, p.2⟩
  ends : Ends table n.pool s.at_
  locks : ∀ x ∈ s.locks, ∃ w, LocksAbove table n.pool x.1 w ∧ x.2 = w ++ x.1.headD []
  order : s.shown.Pairwise fun e e' => e.1 ≤ e'.1
  precommits : ∀ h r v, cast n.pool i ⟨h, .precommit, r, v⟩ = true → Ends table n.pool h
  above : ∀ h r v, cast n.pool i ⟨h, .prevote, r, v⟩ = true → ∃ w, w ≠ [] ∧ v = w ++ h.headD []
  signs : ∀ e ∈ n.signed, e.who = i → ∃ w, LocksAbove table n.pool e.after w ∧ e.block = w ++ e.after.headD [] ∧ e.stmt <:+ spanOn e.after (e.after.headD []) w
  prevotes : ∀ h r v, cast n.pool i ⟨h, .prevote, r, v⟩ = true →
    (∃ e ∈ n.held, e.who = i ∧ e.after = h ∧ v <:+ tipHaving better (h.headD []) e.evs) ∨ ∃ r', r' < r ∧ Reach (byStake table) n.pool ⟨h, .prevote, r', v⟩
  timed : ∀ e ∈ n.held, e.who = i → e.evs.Pairwise (fun e e' => e.1 ≤ e'.1) ∧ ∀ x ∈ e.evs, x.1 < e.slot

/-- What others say changes nothing of it. -/
theorem Right.grow {n n' : Network ι α} {i : ι} {s : Staker α} (R : Right table better n i s) (sub : ∀ x ∈ n.pool, x ∈ n'.pool)
    (own : ∀ b, cast n'.pool i b = true → cast n.pool i b = true) (signs : ∀ e ∈ n'.signed, e.who = i → e ∈ n.signed)
    (held : ∀ e ∈ n.held, e ∈ n'.held) (held' : ∀ e ∈ n'.held, e.who = i → e ∈ n.held) : Right table better n' i s where
  keeps h := (R.keeps h).grow (byStake_grows table) sub fun b _ => own b
  polka p e := (R.polka p e).grow (byStake_grows table) sub
  ends := R.ends.grow sub
  locks x hx := let ⟨w, l, e⟩ := R.locks x hx; ⟨w, l.grow sub, e⟩
  order := R.order
  precommits h r v c := (R.precommits h r v (own _ c)).grow sub
  above h r v c := R.above h r v (own _ c)
  signs e he hi := let ⟨w, l, x⟩ := R.signs e (signs e he hi) hi; ⟨w, l.grow sub, x⟩
  prevotes h r v c := (R.prevotes h r v (own _ c)).imp (fun ⟨e, he, x⟩ => ⟨e, held e he, x⟩) fun ⟨r', lt, p⟩ => ⟨r', lt, p.grow (byStake_grows table) sub⟩
  timed e he hi := R.timed e (held' e he hi) hi

/-- A staker that has said nothing. -/
theorem Right.start (i : ι) : Right table better ({} : Network ι α) i {} where
  keeps h := Keeps.start fun _ _ => rfl
  polka p e := by cases e
  ends := .inl rfl
  locks x hx := absurd hx List.not_mem_nil
  order := .nil
  precommits h r v c := by cases c
  above h r v c := by cases c
  signs e he := absurd he List.not_mem_nil
  prevotes h r v c := by cases c
  timed e he := absurd he List.not_mem_nil

/-! ## The steps -/

/-- A step in which it says nothing. -/
theorem Right.silent {i : ι} {s s' : Staker α} (R : Right table better n i s) (stands : s'.stands = s.stands)
    (polka : ∀ p, s'.polka = some p → Reach (byStake table) n.pool ⟨s'.at_, .prevote, p.1, p.2⟩) (ends : Ends table n.pool s'.at_)
    (locks : ∀ x ∈ s'.locks, ∃ w, LocksAbove table n.pool x.1 w ∧ x.2 = w ++ x.1.headD []) (order : s'.shown.Pairwise fun e e' => e.1 ≤ e'.1) :
    Right table better n i s' :=
  ⟨fun h => stands ▸ R.keeps h, polka, ends, locks, order, R.precommits, R.above, R.signs, R.prevotes, R.timed⟩

omit [DecidableEq ι] [DecidableEq α] in
theorem prefer_same (s : Staker α) (c : VoteCert ι α) :
    (s.prefer c).at_ = s.at_ ∧ (s.prefer c).stands = s.stands ∧ (s.prefer c).shown = s.shown ∧ (s.prefer c).locks = s.locks ∧ (s.prefer c).said = s.said := by
  unfold Staker.prefer; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

omit [DecidableEq ι] [DecidableEq α] in
/-- After a quorum's prevotes it knows some of that round or a later one. -/
theorem prefer_knows (s : Staker α) (c : VoteCert ι α) : ∃ p, (s.prefer c).polka = some p ∧ c.ballot.round ≤ p.1 := by
  unfold Staker.prefer
  split
  · rename_i h
    cases q : s.polka with
    | none => rw [q] at h; cases h
    | some p => rw [q] at h; exact ⟨p, rfl, by simpa using h⟩
  · exact ⟨_, rfl, Nat.le_refl _⟩

theorem Right.prefer {i : ι} {s : Staker α} (R : Right table better n i s) {c : VoteCert ι α} (num : c.ballot.num = s.at_) (phase : c.ballot.phase = .prevote)
    (good : c.good (byStake table) n.pool = true) : Right table better n i (s.prefer c) := by
  obtain ⟨a, b, d, l, -⟩ := prefer_same s c
  refine R.silent b (fun p e => ?_) (a ▸ R.ends) (l ▸ R.locks) (d ▸ R.order)
  rw [a]
  unfold Staker.prefer at e
  split at e
  · exact R.polka p e
  · cases e
    have q := good_reach (byStake_grows table) good
    obtain ⟨⟨num', phase', round, block⟩, signers⟩ := c
    simp only at num phase
    subst num phase
    exact q

theorem cast_after {i j : ι} {d : Did α} {b : Ballot (Statement α) (List α)} : cast (n.after i d).pool j b = true ↔ (j = i ∧ d.vote = some b) ∨ cast n.pool j b = true := by
  simp only [cast_iff, Network.after, List.mem_append, List.mem_map, Option.mem_toList, Prod.mk.injEq]
  constructor
  · rintro (⟨b', h, rfl, rfl⟩ | h)
    · exact .inl ⟨rfl, h⟩
    · exact .inr h
  · rintro (⟨rfl, h⟩ | h)
    · exact .inl ⟨b, h, rfl, rfl⟩
    · exact .inr h

omit [DecidableEq α] in
theorem after_pool {i : ι} {d : Did α} : ∀ x ∈ n.pool, x ∈ (n.after i d).pool := fun _ h => List.mem_append_right _ h

/-- Nothing that staker `i` does changes what holds of another. -/
theorem Right.beside {i j : ι} {s : Staker α} (R : Right table better n j s) (ne : j ≠ i) (d : Did α) : Right table better (n.after i d) j s := by
  refine R.grow after_pool (fun b c => (cast_after.mp c).resolve_left fun x => ne x.1) (fun e he hj => ?_) (fun e he => List.mem_append_right _ he) fun e he hj => ?_
  · rcases List.mem_append.mp he with h | h
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
      exact absurd hj.symm ne
    · exact h
  · rcases List.mem_append.mp he with h | h
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
      exact absurd hj.symm ne
    · exact h

theorem call_right {i : ι} (R : Right table better n i (n.stakers i)) {now round : Nat} {v : List α} {first : Nat} {valid : Option (VoteCert ι α)} {d : Did α}
    (h : (n.stakers i).call (MemberVotes.Cert.good (byStake table) n.pool) better now round v first valid = some d) : Right table better (n.after i d) i d.next := by
  have g := byStake_grows table
  revert h
  generalize hs : n.stakers i = s at R
  intro h
  unfold Staker.call at h
  split at h
  · cases h
  rename_i h₀
  dsimp only at h
  -- What it goes by once it has taken note of the prevotes that the call shows.
  have T : Right table better n i (valid.elim s s.prefer) ∧ (valid.elim s s.prefer).at_ = s.at_ ∧ (valid.elim s s.prefer).stands = s.stands ∧ (valid.elim s s.prefer).shown = s.shown ∧
      ∀ c, valid = some c → c.ballot.num = s.at_ ∧ c.ballot.phase = .prevote ∧ c.ballot.block = v ∧ c.good (byStake table) n.pool = true := by
    cases valid with
    | none => exact ⟨R, rfl, rfl, rfl, fun c e => by cases e⟩
    | some c =>
      simp only [Option.any_some, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at h₀
      obtain ⟨a, b, e, -⟩ := prefer_same s c
      exact ⟨R.prefer h₀.1.1 h₀.1.2.1 h₀.2, a, b, e, fun c' q => by cases q; exact ⟨h₀.1.1, h₀.1.2.1, h₀.1.2.2, h₀.2⟩⟩
  have known : ∀ c, valid = some c → ∃ p, (valid.elim s s.prefer).polka = some p ∧ c.ballot.round ≤ p.1 := fun c e => by subst e; exact prefer_knows s c
  generalize valid.elim s s.prefer = t at h T known
  obtain ⟨T, ta, ts, tw, vs⟩ := T
  split at h
  · cases h
  rename_i h₁
  split at h
  · cases h
  rename_i h₂
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.isSuffixOf_iff_suffix] at h₁
  obtain ⟨⟨before, on⟩, holds⟩ := h₁
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  have K := (R.keeps s.at_).prevote g hx
  generalize hd : ({ next := t.stand s.at_ x, vote := some ⟨s.at_, .prevote, round, v⟩, held := if t.polka.isNone then some now else none } : Did α) = d
  have dv : d.vote = some ⟨s.at_, .prevote, round, v⟩ := by rw [← hd]
  have dg : d.signs = none := by rw [← hd]
  have dh : d.held = if t.polka.isNone then some now else none := by rw [← hd]
  have pool : (n.after i d).pool = (i, ⟨s.at_, .prevote, round, v⟩) :: n.pool := by simp [Network.after, dv]
  have signed : (n.after i d).signed = n.signed := by simp [Network.after, dg]
  have sub : ∀ x ∈ n.pool, x ∈ (n.after i d).pool := after_pool
  have own : ∀ b, cast (n.after i d).pool i b = true → b = ⟨s.at_, .prevote, round, v⟩ ∨ cast n.pool i b = true := fun b c => by rw [pool] at c; exact cast_cons.mp c
  have heldSub : ∀ e ∈ n.held, e ∈ (n.after i d).held := fun e he => List.mem_append_right _ he
  subst hd
  refine ⟨fun h => ?_, fun p e => ?_, ?_, fun y hy => ?_, ?_, fun h r w c => ?_, fun h r w c => ?_, fun e he hi => ?_, fun h r w c => ?_, fun e he hi => ?_⟩
  · show Keeps _ _ i h (if h = s.at_ then x else t.stands h)
    by_cases q : h = s.at_
    · subst q; rw [ite_eq_left rfl, pool]; exact K
    · rw [ite_eq_right q, ts]
      exact (R.keeps h).grow g sub fun b bn c => (own b c).resolve_left fun e => q (by rw [← bn, e])
  · exact (T.polka p e).grow g sub
  · exact T.ends.grow sub
  · obtain ⟨w, l, e⟩ := T.locks y hy
    exact ⟨w, l.grow sub, e⟩
  · exact T.order
  · exact (R.precommits h r w ((own _ c).resolve_left fun e => by cases e)).grow sub
  · rcases own _ c with e | c
    · cases e
      obtain ⟨ne, e⟩ := goesOn_spec on
      exact ⟨_, ne, e⟩
    · exact R.above h r w c
  · rw [signed] at he
    obtain ⟨w, l, y⟩ := R.signs e he hi
    exact ⟨w, l.grow sub, y⟩
  · rcases own _ c with e | c
    · cases e
      cases q : t.polka with
      | none =>
        refine .inl ⟨⟨i, now, s.at_, s.shown⟩, ?_, rfl, rfl, ?_⟩
        · refine List.mem_append_left _ ?_
          simp [hs]
        · unfold Staker.holds at holds
          rw [q, ta, tw] at holds
          exact holds
      | some p =>
        rw [q] at h₂
        simp only [Option.any_some, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and, Option.isNone_iff_eq_none] at h₂
        cases valid with
        | none =>
          have e : p.2 = v := Decidable.byContradiction fun ne => h₂.2 ne rfl
          have := (T.polka p q).grow g sub
          rw [ta, e] at this
          exact .inr ⟨p.1, by omega, this⟩
        | some c =>
          obtain ⟨a, b, e, gd⟩ := vs c rfl
          obtain ⟨p', q', le⟩ := known c rfl
          rw [q] at q'
          cases q'
          have shows : Reach (byStake table) n.pool ⟨s.at_, .prevote, c.ballot.round, v⟩ := by
            rw [← a, ← b, ← e]; exact good_reach g gd
          exact .inr ⟨c.ballot.round, by omega, shows.grow g sub⟩
    · exact (R.prevotes h r w c).imp (fun ⟨e, he, y⟩ => ⟨e, heldSub e he, y⟩) fun ⟨r', lt, p⟩ => ⟨r', lt, p.grow g sub⟩
  · rcases List.mem_append.mp he with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      have hy' : (if t.polka.isNone then some now else none) = some y := by simpa using hy
      split at hy'
      · cases hy'
        rw [hs]
        exact ⟨R.order, before⟩
      · cases hy'
    · exact R.timed e h hi

theorem hear_right {i : ι} (R : Right table better n i (n.stakers i)) {c : VoteCert ι α} {d : Did α}
    (h : (n.stakers i).hear (MemberVotes.Cert.good (byStake table) n.pool) better c = some d) : Right table better (n.after i d) i d.next := by
  have g := byStake_grows table
  generalize n.stakers i = s at R h
  unfold Staker.hear at h
  split at h
  · cases h
  rename_i h₀
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at h₀
  obtain ⟨⟨num, phase⟩, good⟩ := h₀
  have T := R.prefer num phase good
  obtain ⟨ta, ts, -⟩ := prefer_same s c
  have quiet : Right table better (n.after i { next := s.prefer c }) i (s.prefer c) :=
    T.grow after_pool (fun b x => (cast_after.mp x).resolve_left fun y => by cases y.2) (fun e he _ => he) (fun e he => he) fun e he _ => he
  split at h
  · split at h
    · rename_i x hx
      cases h
      have K := (R.keeps s.at_).precommit g hx
      have sub : ∀ z ∈ n.pool, z ∈ (n.after i { next := (s.prefer c).stand s.at_ x, vote := some { c.ballot with phase := .precommit } }).pool := after_pool
      have own : ∀ b, cast (n.after i { next := (s.prefer c).stand s.at_ x, vote := some { c.ballot with phase := .precommit } }).pool i b = true →
          b = { c.ballot with phase := .precommit } ∨ cast n.pool i b = true := fun b y =>
        (cast_after.mp y).imp (fun z => (Option.some.inj z.2).symm) id
      refine ⟨fun h => ?_, fun p e => (T.polka p e).grow g sub, T.ends.grow sub, fun y hy => ?_, T.order, fun h r w y => ?_, fun h r w y => ?_, fun e he hi => ?_, fun h r w y => ?_, fun e he hi => R.timed e he hi⟩
      · show Keeps _ _ i h (if h = s.at_ then x else (s.prefer c).stands h)
        by_cases q : h = s.at_
        · subst q; rw [ite_eq_left rfl]; exact K
        · rw [ite_eq_right q, ts]
          exact (R.keeps h).grow g sub fun b bn y => (own b y).resolve_left fun e => q (by rw [← bn, e]; exact num)
      · obtain ⟨w, l, e⟩ := T.locks y hy
        exact ⟨w, l.grow sub, e⟩
      · rcases own _ y with e | y
        · have : h = s.at_ := by rw [← num]; exact congrArg Ballot.num e
          subst this
          exact R.ends.grow sub
        · exact (R.precommits h r w y).grow sub
      · exact R.above h r w ((own _ y).resolve_left fun e => by cases congrArg Ballot.phase e)
      · obtain ⟨w, l, z⟩ := R.signs e he hi
        exact ⟨w, l.grow sub, z⟩
      · exact (R.prevotes h r w ((own _ y).resolve_left fun e => by cases congrArg Ballot.phase e)).imp id fun ⟨r', lt, p⟩ => ⟨r', lt, p.grow g sub⟩
    · cases h; exact quiet
  · cases h; exact quiet

/-- A good certificate of precommits for a block above the last one of `h` locks the blocks between. -/
theorem good_locks {P : Pool (Statement α) ι (List α)} {c : VoteCert ι α} (phase : c.ballot.phase = .precommit) (good : c.good (byStake table) P = true)
    (on : goesOn (c.ballot.num.headD []) c.ballot.block = true) : LocksAbove table P c.ballot.num (blocksAbove (c.ballot.num.headD []) c.ballot.block) := by
  obtain ⟨ne, e⟩ := goesOn_spec on
  refine ⟨ne, c.ballot.round, ?_⟩
  have q := good_reach (byStake_grows table) good
  rw [← e, ← phase]
  exact q

theorem take_right {i : ι} (R : Right table better n i (n.stakers i)) {c : VoteCert ι α} {d : Did α}
    (h : (n.stakers i).take (MemberVotes.Cert.good (byStake table) n.pool) c = some d) : Right table better (n.after i d) i d.next := by
  generalize n.stakers i = s at R h
  unfold Staker.take at h
  dsimp only at h
  split at h
  · cases h
  rename_i h₀
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at h₀
  obtain ⟨⟨phase, good⟩, on⟩ := h₀
  have e := (goesOn_spec on).2
  have l := good_locks phase good on
  have locks : ∀ x ∈ (c.ballot.num, c.ballot.block) :: s.locks, ∃ w, LocksAbove table n.pool x.1 w ∧ x.2 = w ++ x.1.headD [] := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, l, e⟩
    · exact R.locks x hx
  have quiet : ∀ s', Right table better n i s' → Right table better (n.after i { next := s' }) i s' := fun s' T =>
    T.grow after_pool (fun b x => (cast_after.mp x).resolve_left fun y => by cases y.2) (fun e he _ => he) (fun e he => he) fun e he _ => he
  split at h
  · cases h
    exact quiet _ (R.silent rfl (fun p x => by cases x) (.inr ⟨_, _, l, rfl⟩) locks R.order)
  · split at h
    · cases h
      exact quiet _ (R.silent rfl R.polka R.ends locks R.order)
    · cases h

theorem sign_right {i : ι} (R : Right table better n i (n.stakers i)) {h : Statement α} {v : List α} {drop : Nat} {d : Did α}
    (q : (n.stakers i).sign h v drop = some d) : Right table better (n.after i d) i d.next := by
  generalize n.stakers i = s at R q
  unfold Staker.sign at q
  dsimp only at q
  split at q
  · rename_i c
    cases q
    obtain ⟨w, l, e⟩ := R.locks _ c.1
    have ew : blocksAbove (h.headD []) v = w := by
      have e' : v = w ++ h.headD [] := e
      rw [e']; simp [blocksAbove]
    refine ⟨R.keeps, R.polka, R.ends, R.locks, R.order, R.precommits, R.above, fun x hx hi => ?_, R.prevotes, R.timed⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨w, l, e, by rw [ew]; exact spanOn_suffix h _ (List.drop_suffix _ _)⟩
    · exact R.signs x hx hi
  · cases q

/-- **Every staker on the rules is right, in every state that the network reaches.** -/
theorem reached_right (r : Reached table better off n) : ∀ i, off i = false → Right table better n i (n.stakers i) := by
  induction r with
  | start => exact fun i _ => .start i
  | @step n n' m _ h ih =>
    intro i hi
    cases m with
    | votes j b =>
      simp only [Network.step] at h
      split at h
      · rename_i oj
        cases h
        have ne : i ≠ j := fun e => by rw [e, oj] at hi; cases hi
        exact (ih i hi).grow (fun _ => List.mem_cons_of_mem _) (fun b' c => cast_iff.mpr ((List.mem_cons.mp (cast_iff.mp c)).resolve_left fun e => ne (congrArg Prod.fst e)))
          (fun e he _ => he) (fun e he => he) fun e he _ => he
      · cases h
    | says j e =>
      simp only [Network.step] at h
      split at h
      · rename_i oj
        cases h
        have ne : i ≠ j := fun e => by rw [e, oj] at hi; cases hi
        exact (ih i hi).grow (fun _ h => h) (fun b' c => c) (fun e he hw => (List.mem_cons.mp he).resolve_left fun q => ne (by rw [← hw, q]))
          (fun e he => he) fun e he _ => he
      · cases h
    | asks j x =>
      simp only [Network.step] at h
      split at h
      · cases h
      rename_i oj
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
      by_cases e : i = j
      · subst e
        show Right table better (n.after i d) i (if i = i then d.next else n.stakers i)
        rw [ite_eq_left rfl]
        have R := ih i hi
        cases x with
        | chain slot c =>
          simp only [Staker.step] at hd
          split at hd
          · rename_i q
            cases hd
            simp only [List.all_eq_true, decide_eq_true_eq] at q
            refine (R.silent (s' := { n.stakers i with shown := (n.stakers i).shown ++ [(slot, c)] }) rfl R.polka R.ends R.locks (List.pairwise_append.mpr ⟨R.order, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩)).grow after_pool
              (fun b x => (cast_after.mp x).resolve_left fun y => by cases y.2) (fun e he _ => he) (fun e he => he) fun e he _ => he
            rw [List.mem_singleton.mp hb]
            exact q a ha
          · cases hd
        | call now round v first valid => exact call_right R hd
        | polka c => exact hear_right R hd
        | lock c => exact take_right R hd
        | sign h v drop => exact sign_right R hd
      · show Right table better (n.after j d) i (if i = j then d.next else n.stakers i)
        rw [ite_eq_right e]
        exact (ih i hi).beside e d

/-! ## The rules -/

theorem LocksAbove.next {h : Statement α} {w : List α} (l : LocksAbove table n.pool h w) : Next (n.net table) n.votes h (spanOn h (h.headD []) w) :=
  let ⟨ne, r, q⟩ := l
  ⟨w, r, ne, reach_lock.mp q, rfl⟩

/-- **The three rules of the votes** (`Follows`), of each number. -/
theorem reached_follows (r : Reached table better off n) (h : Statement α) : Follows (table h) off (n.votes h) where
  prevote_once i r' v w hi a b := ((reached_right r i hi).keeps h).once r' v w a b
  precommit_polka i r' v hi a := reach_polka.mp (((reached_right r i hi).keeps h).polka r' v a)
  locked i r₁ r₂ v w hi lt a b ne :=
    let ⟨r'', x, y, p⟩ := ((reached_right r i hi).keeps h).later r₁ r₂ v w lt a b ne
    ⟨r'', x, y, reach_polka.mp p⟩

/-- **It precommits after locks alone.** -/
theorem reached_votes_at_locks (r : Reached table better off n) : VotesAtLocks (n.net table) off n.votes := fun i h r' v hi c =>
  ((reached_right r i hi).precommits h r' v c).imp id fun ⟨h₀, _, l, e⟩ => ⟨h₀, e ▸ l.next⟩

/-- **It prevotes blocks above the last lock.** -/
theorem reached_prevotes_above (r : Reached table better off n) : PrevotesAbove off n.votes := fun i h r' v hi c => (reached_right r i hi).above h r' v c

/-- **It signs the statements of the spans of locks.** -/
theorem reached_signs_spans (r : Reached table better off n) : SignsSpans (n.net table) off n.votes := fun i s hi ⟨e, he, hw, hs⟩ =>
  let ⟨_, l, _, x⟩ := (reached_right r i hi).signs e he hw
  ⟨e.after, _, l.next, hs ▸ x⟩

/-- **It signs for a block that is locked**, at each number. -/
theorem reached_signs_locked (r : Reached table better off n) (h : Statement α) : SignsLocked (table h) off (n.votes h) (n.signedFor h) := fun i v hi s => by
  simp only [Network.signedFor, List.any_eq_true, decide_eq_true_eq] at s
  obtain ⟨e, he, hw, rfl, rfl⟩ := s
  obtain ⟨w, ⟨_, r', q⟩, x, _⟩ := (reached_right r i hi).signs e he hw
  exact ⟨r', reach_lock.mp (x ▸ q)⟩

/-- **It signs statements whose blocks are locked**, while at most two thirds of each table's stake are off the rules. -/
theorem reached_signs_ahead (r : Reached table better off n) (two : ∀ h, (table h).TwoThirds off) : SignsAhead (n.net table) off n.votes :=
  signsSpans_ahead (N := n.net table) two (reached_votes_at_locks r) (reached_signs_spans r)

/-- **It prevotes a block of the chain it holds, or one that a quorum prevoted before.** Of the votes after `h` that are cast from slot `since` to slot `upto`, by the stakers that `out` does not mark: those off the rules, and any others (`lock_keeps_what_grew` leaves out who
voted before `since`). -/
theorem reached_prevotes_held (r : Reached table better off n) {h : Statement α} {out : ι → Bool} (all : ∀ i, out i = false → off i = false) {since upto : Nat}
    (when_ : ∀ e ∈ n.held, e.after = h → out e.who = false → since ≤ e.slot ∧ e.slot ≤ upto) :
    PrevotesHeld (n.heldAfter better h) (table h) out ((n.votes h).above (h.headD [])) since upto := fun i r' v hi c => by
  rcases (reached_right r i (all i hi)).prevotes h r' (v ++ h.headD []) c with ⟨e, he, hw, ha, s⟩ | ⟨r'', lt, p⟩
  · obtain ⟨x, hx⟩ := tipHaving_has better (h.headD []) e.evs
    obtain ⟨a, b⟩ := when_ e he ha (hw ▸ hi)
    refine .inl ⟨e.slot, x, a, b, ⟨e, he, hw, rfl, ha, hx.symm⟩, ?_⟩
    obtain ⟨y, hy⟩ := s
    rw [← hx, ← List.append_assoc] at hy
    exact ⟨y, List.append_cancel_right hy⟩
  · exact .inr ⟨r'', lt, reach_polka.mp p⟩

/-- **What is asked of the network**: whoever prevoted by the chains alone, after `h`, had been shown only chains that there are, none before its last block's slot, and by a slot `delay` after each block on the rules that block. -/
def Delivers {slot : α → Nat} {W : Wins} {delay upto : Nat} (R : CertifiedRun slot W delay upto better) (n : Network ι α) (h : Statement α) (out : ι → Bool) : Prop :=
  ∀ e ∈ n.held, e.after = h → out e.who = false → (∀ x ∈ e.evs, R.shown x.2 ∧ label slot x.2 ≤ x.1) ∧
    ∀ g, R.ruled g = true → label slot g + delay ≤ e.slot → ∃ x ∈ e.evs, x.2 = g ∧ x.1 < label slot g + delay

/-- **The chains it holds when it prevotes are viable**, in a run whose producers keep the last locked block and a network that delivers. -/
theorem reached_holds_viable (r : Reached table better off n) {h : Statement α} {out : ι → Bool} (all : ∀ i, out i = false → off i = false) {slot : α → Nat} {W : Wins} {delay upto : Nat}
    (R : CertifiedRun slot W delay upto better) {near : Nat → List α → List α → Prop} (rule : Rule R.after near) (at_ : h.headD [] = R.cert) (net : Delivers R n h out) (since : Nat) :
    HoldsViable (R.after.tree rule) out (n.heldAfter better h) since := fun i t x hi _ hu ⟨e, he, hw, hs, ha, hx⟩ => by
  obtain ⟨order, early⟩ := (reached_right r i (all i hi)).timed e he hw
  obtain ⟨real, told⟩ := net e he ha (hw ▸ hi)
  subst hs
  rw [at_] at hx
  exact R.held_viable rule hu ⟨fun y hy => ⟨early y hy, real y hy⟩, order, told⟩ hx

/-! ## What the theorems of `Finality` and `CertifiedGrowth` say of it -/

/-- **Stakers that run the program sign one statement a number between them**, while the others have at most a third of each table's stake. -/
theorem one_statement_a_number (r : Reached table better off n) (third : ∀ h, (table h).Third off) {i j : ι} (hi : off i = false) (hj : off j = false) {s s' : Statement α}
    (si : (n.net table).signs i s) (sj : (n.net table).signs j s') (e : s.length = s'.length) : s = s' :=
  stakers_sign_one_statement (N := n.net table) (reached_follows r) third (reached_signs_ahead r fun h => (third h).twoThirds) hi hj si sj e

/-- **No two certified blocks conflict**, while stakers that do not run the program have at most a third of each table's stake. -/
theorem certified_blocks_are_one_chain (r : Reached table better off n) (third : ∀ h, (table h).Third off) {h h' : Statement α} (f : (n.net table).Final h) (f' : (n.net table).Final h')
    {x y : List α} (hx : x ∈ h) (hy : y ∈ h') : x <:+ y ∨ y <:+ x :=
  certified_blocks_agree (N := n.net table) third (fun _ hi => signsAhead_ruled (N := n.net table) (reached_follows r) third (reached_signs_ahead r fun h => (third h).twoThirds) hi) f f' hx hy

/-- **A lock leaves no block that the lottery had settled.** The votes after `h` are cast from slot `since` on, and `P` is the block of a pivot `delay` slots old by then: against every chain that a party on the rules holds from then on, the locked blocks have `P` or are within it. Of
the stakers it is asked that those not off the rules run the program; of the network that it delivers. -/
theorem a_lock_keeps_what_settled (r : Reached table better off n) {h : Statement α} (third : (table h).Third off) {slot : α → Nat} {W : Wins} {delay upto since : Nat}
    (R : CertifiedRun slot W delay upto better) {near : Nat → List α → List α → Prop} (rule : Rule R.after near) (at_ : h.headD [] = R.cert) (net : Delivers R n h off)
    (when_ : ∀ e ∈ n.held, e.after = h → off e.who = false → since ≤ e.slot ∧ e.slot ≤ upto) {r' : Nat} {w : List α} (l : Locked (table h) (n.votes h) r' (w ++ h.headD []))
    {s : Nat} (p : Pivot (W.after (label slot R.cert) R.from_) delay s) (hs : s + delay ≤ since) {n₂ : Nat} {t₂ : List α} (v₂ : (R.after.tree rule).Viable n₂ t₂) (h₂ : s + delay ≤ n₂) (u₂ : n₂ ≤ upto) :
    ∃ P, (R.after.tree rule).ruled P = true ∧ label slot P = s ∧ P <:+ t₂ ∧ (P <:+ w ∨ w <:+ P) :=
  lock_keeps_what_settled ((reached_follows r h).above (h.headD [])) third (reached_holds_viable r (fun _ => id) R rule at_ net since) (reached_prevotes_held r (fun _ => id) when_) (r := r') l p hs v₂ h₂ u₂

/-- Some steps, one after another. -/
def Network.play (table : Statement α → Table ι) (better : Nat → List α → List α → Bool) (off : ι → Bool) : Network ι α → List (Move ι α) → Option (Network ι α)
  | n, [] => some n
  | n, m :: ms => (n.step table better off m).bind fun n' => n'.play table better off ms

theorem Reached.play : ∀ {ms : List (Move ι α)} {n n' : Network ι α}, Reached table better off n → n.play table better off ms = some n' → Reached table better off n'
  | [], _, _, r, h => by cases h; exact r
  | m :: ms, n, n', r, h => by
    obtain ⟨n₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    exact Reached.play (r.step m h₁) h₂

end Program

/-! ## Four stakers -/

/-- The longer chain. -/
def longer : Nat → List Nat → List Nat → Bool := fun _ c l => decide (l.length < c.length)

/-- Stakers 0 to 3 of `toyTable`; the last is off the rules. In round 1 it helps block 7 to a quorum's prevotes, which staker 0 alone hears of and precommits. By round 3 all hold the chain of blocks 7 and 8, and the
one off the rules votes for another block besides. Staker 0 votes for what it is locked on no more: it is shown a quorum's prevotes for blocks 7 and 8, and goes on with the others. -/
def toyMoves : List (Move Nat Nat) :=
  let at1 : VoteCert Nat Nat := ⟨⟨[], .prevote, 1, [7]⟩, [1, 2, 3]⟩
  let at3 : VoteCert Nat Nat := ⟨⟨[], .prevote, 3, [8, 7]⟩, [1, 2, 3]⟩
  let lock : VoteCert Nat Nat := ⟨⟨[], .precommit, 3, [8, 7]⟩, [0, 1, 2]⟩
  [.asks 0 (.chain 1 [7]), .asks 1 (.chain 1 [7]), .asks 2 (.chain 1 [7]),
    .asks 0 (.call 2 1 [7] 1 none), .asks 1 (.call 2 1 [7] 1 none), .asks 2 (.call 2 1 [7] 1 none), .votes 3 ⟨[], .prevote, 1, [7]⟩,
    .asks 0 (.polka at1), .votes 3 ⟨[], .precommit, 1, [7]⟩,
    .asks 0 (.chain 3 [8, 7]), .asks 1 (.chain 3 [8, 7]), .asks 2 (.chain 3 [8, 7]),
    .asks 1 (.call 4 3 [8, 7] 3 none), .asks 2 (.call 4 3 [8, 7] 3 none), .votes 3 ⟨[], .prevote, 3, [8, 7]⟩, .votes 3 ⟨[], .prevote, 3, [9, 7]⟩,
    .asks 0 (.polka at3), .asks 1 (.polka at3), .asks 2 (.polka at3),
    .asks 0 (.lock lock), .asks 1 (.lock lock), .asks 2 (.lock lock),
    .asks 0 (.sign [] [8, 7] 1), .asks 1 (.sign [] [8, 7] 1), .asks 2 (.sign [] [8, 7] 1),
    .asks 0 (.sign [] [8, 7] 0), .asks 1 (.sign [] [8, 7] 0), .asks 2 (.sign [] [8, 7] 0), .says 3 ([], [9, 7], [[9, 7], [7]])]

/-- **The program locks a block and signs its statements.** In a state that four stakers reach, one of them off the rules, a block of two is locked, staker 0 has precommitted another before it, the statements of both blocks are certified, and the staker off the rules is
convicted of nothing by the others: its own statement has its signature alone. -/
theorem the_program_locks_and_signs : ∃ n, Reached (fun _ => toyTable) longer toyOff n ∧ toyTable.Third toyOff ∧ Locked toyTable (n.votes []) 3 [8, 7] ∧
    (n.votes []).precommit 1 0 [7] = true ∧ (n.net fun _ => toyTable).Final [[8, 7], [7]] ∧ (n.stakers 0).at_ = [[8, 7], [7]] ∧ (n.net fun _ => toyTable).signs 3 [[9, 7], [7]] ∧
      n.signedFor [] 0 [8, 7] = true ∧ n.held.length = 5 := by
  have e : (({} : Network Nat Nat).play (fun _ => toyTable) longer toyOff toyMoves).isSome = true := by decide +kernel
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp e
  refine ⟨n, Reached.start.play hn, by decide, ?_⟩
  have all : ((({} : Network Nat Nat).play (fun _ => toyTable) longer toyOff toyMoves).all fun n =>
      decide (Locked toyTable (n.votes []) 3 [8, 7]) && (n.votes []).precommit 1 0 [7] && decide ((n.stakers 0).at_ = [[8, 7], [7]]) &&
        ([0, 1, 2].all fun i => n.signed.any fun e => decide (e.who = i ∧ e.stmt = [[8, 7], [7]])) && ([0, 1, 2].all fun i => n.signed.any fun e => decide (e.who = i ∧ e.stmt = [[7]])) &&
        (n.signed.any fun e => decide (e.who = 3 ∧ e.stmt = [[9, 7], [7]])) && n.signedFor [] 0 [8, 7] && decide (n.held.length = 5)) = true := by decide +kernel
  rw [hn] at all
  simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at all
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, d'⟩, f⟩, g⟩, k⟩ := all
  have signs : ∀ {i : Nat} {s : Statement Nat}, (n.signed.any fun e => decide (e.who = i ∧ e.stmt = s)) = true → (n.net fun _ => toyTable).signs i s := fun h =>
    let ⟨e, he, q⟩ := List.any_eq_true.mp h
    ⟨e, he, of_decide_eq_true q⟩
  have three : ∀ {s : Statement Nat}, ([0, 1, 2].all fun i => n.signed.any fun e => decide (e.who = i ∧ e.stmt = s)) = true → ∀ i, decide (i < 3) = true → (n.net fun _ => toyTable).signs i s := fun h i hi => by
    simp only [decide_eq_true_eq] at hi
    exact signs (List.all_eq_true.mp h i (by simp; omega))
  exact ⟨a, b, ⟨⟨fun i => decide (i < 3), fun i _ hi => three d i hi, (by decide : toyTable.Quorum fun i => decide (i < 3))⟩, ⟨fun i => decide (i < 3), fun i _ hi => three d' i hi, (by decide : toyTable.Quorum fun i => decide (i < 3))⟩, trivial⟩, c, signs f, g, k⟩

/-! ## A network that delivers -/

namespace QuietRun

open Quiet (upTo label_upTo length_upTo)

/-- What a party has been shown after slot `n` when a block is made in every slot and everybody has it at once. -/
def evs (n : Nat) : List (Nat × List Nat) := (List.range n).map fun k => (k + 1, upTo (k + 1))

theorem tip_evs : ∀ n, tipAfter longer (evs n) = upTo n
  | 0 => rfl
  | n + 1 => by
    have ih := tip_evs n
    unfold tipAfter evs at ih ⊢
    rw [List.range_succ, List.map_append, List.foldl_append, ih]
    simp [longer, length_upTo]

/-- The run of `Quiet`, by the rule that takes the longer chain. -/
def run (N : Nat) : Run (β := Nat) id Quiet.W 1 (N + 1) longer where
  chain := (Quiet.tree N).chain
  ruled := (Quiet.tree N).ruled
  shown := (Quiet.tree N).chain
  delay_pos := (Quiet.tree N).delay_pos
  root := (Quiet.tree N).root
  tail := (Quiet.tree N).tail
  later := (Quiet.tree N).later
  ruled_chain := (Quiet.tree N).ruled_chain
  ruled_nil := (Quiet.tree N).ruled_nil
  ruled_before := (Quiet.tree N).ruled_before
  on_rules := (Quiet.tree N).on_rules
  off_rules := (Quiet.tree N).off_rules
  one := (Quiet.tree N).one
  made := (Quiet.tree N).made
  built {b l} r := by
    obtain ⟨_, e, le⟩ := of_decide_eq_true r
    rw [List.length_cons, upTo] at e
    obtain ⟨eb, el⟩ := List.cons.inj e
    rw [List.length_cons] at le
    refine ⟨evs l.length, ⟨fun x hx => ?_, ?_, fun g rg due => ?_⟩, (tip_evs _).trans el.symm⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      have := List.mem_range.mp hk
      refine ⟨by simp only [id]; omega, ⟨by rw [length_upTo], by rw [length_upTo]; omega⟩, ?_⟩
      rw [label_upTo]; exact Nat.le_refl _
    · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => by omega)
    · obtain ⟨ne, eg, _⟩ := of_decide_eq_true rg
      have pos := List.length_pos_iff.mpr ne
      have lg : label id g = g.length := by rw [eg, label_upTo, length_upTo]
      simp only [id] at due
      rw [lg] at due ⊢
      refine ⟨(g.length, g), List.mem_map.mpr ⟨g.length - 1, List.mem_range.mpr (by omega), ?_⟩, rfl, Nat.lt_succ_self _⟩
      rw [show g.length - 1 + 1 = g.length by omega, ← eg]

/-- It is a rule of that run: it goes by length, and only the run's chains are shown. -/
theorem rule (N : Nat) : Rule (CertifiedRun.genesis (run N)).after fun _ _ _ => True where
  short _ := by
    simp only [longer, decide_eq_true_eq, decide_eq_false_iff_not]
    constructor <;> intro h <;> simp only [List.length_append] at h <;> omega
  long _ _ _ _ _ _ _ _ _ no := absurd trivial no
  close _ _ _ _ _ _ _ _ _ _ := trivial
  alike _ _ _ _ _ _ s _ _ _ := s

/-- Three stakers are shown the blocks of slots 1 and 2 as they are made, and lock both by votes in slot 3. -/
def moves : List (Move Nat Nat) :=
  let polka : VoteCert Nat Nat := ⟨⟨[], .prevote, 2, [2, 1]⟩, [0, 1, 2]⟩
  [.asks 0 (.chain 1 [1]), .asks 1 (.chain 1 [1]), .asks 2 (.chain 1 [1]), .asks 0 (.chain 2 [2, 1]), .asks 1 (.chain 2 [2, 1]), .asks 2 (.chain 2 [2, 1]),
    .asks 0 (.call 3 2 [2, 1] 2 none), .asks 1 (.call 3 2 [2, 1] 2 none), .asks 2 (.call 3 2 [2, 1] 2 none), .asks 0 (.polka polka), .asks 1 (.polka polka), .asks 2 (.polka polka)]

/-- **There is a network that delivers, whose stakers prevote what they hold and lock it**: what `a_lock_keeps_what_settled` asks of the run, of the network and of the slots of the votes can all be so at once. -/
theorem delivers : ∃ n, Reached (fun _ => toyTable) longer toyOff n ∧ Delivers (CertifiedRun.genesis (run 3)) n [] toyOff ∧ n.held.length = 3 ∧
    (∀ e ∈ n.held, e.after = [] → toyOff e.who = false → 3 ≤ e.slot ∧ e.slot ≤ 4) ∧ Locked toyTable (n.votes []) 2 [2, 1] := by
  have e : (({} : Network Nat Nat).play (fun _ => toyTable) longer toyOff moves).isSome = true := by decide +kernel
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp e
  have all : ((({} : Network Nat Nat).play (fun _ => toyTable) longer toyOff moves).all fun n =>
      decide (n.held.length = 3) && (n.held.all fun e => decide (e.slot = 3 ∧ e.evs = evs 2)) && decide (Locked toyTable (n.votes []) 2 [2, 1])) = true := by decide +kernel
  rw [hn] at all
  simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at all
  obtain ⟨⟨three, held⟩, lock⟩ := all
  refine ⟨n, Reached.start.play hn, fun e he _ _ => ?_, three, fun e he _ _ => by have := (held e he).1; omega, lock⟩
  obtain ⟨hs, hv⟩ := held e he
  rw [hs, hv]
  refine ⟨fun x hx => ?_, fun g rg due => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hk
    refine ⟨⟨by rw [length_upTo], by rw [length_upTo]; omega⟩, ?_⟩
    rw [label_upTo]; exact Nat.le_refl _
  · obtain ⟨ne, eg, _⟩ := of_decide_eq_true rg
    have pos := List.length_pos_iff.mpr ne
    have lg : label id g = g.length := by rw [eg, label_upTo, length_upTo]
    rw [lg] at due ⊢
    refine ⟨(g.length, g), List.mem_map.mpr ⟨g.length - 1, List.mem_range.mpr (by omega), ?_⟩, rfl, Nat.lt_succ_self _⟩
    rw [show g.length - 1 + 1 = g.length by omega, ← eg]

end QuietRun

#assert_std_axioms QuietRun.delivers reached_right reached_follows reached_votes_at_locks reached_prevotes_above reached_signs_spans reached_signs_locked reached_signs_ahead reached_prevotes_held reached_holds_viable
  one_statement_a_number certified_blocks_are_one_chain a_lock_keeps_what_settled the_program_locks_and_signs

end PanZk.Zkvm.Samasika.Finality
