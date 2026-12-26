-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-!
# How a member votes, as a program

A member votes twice in a round on the batches of a number: it prevotes one, and it precommits one that a quorum prevoted. What it
goes by is a small record for each number (`Stand`), and two functions from that record and what it is shown to the
record afterwards, or to nothing where it does not vote (`Stand.prevote`, `Stand.precommit`). They are the two of the node:

* `Stand` is `panzk-zkvm`, `solana_squared/blind_seq.rs`, `StandSnapshot`;
* `Stand.prevote` is `Member::prevote_from`, `Stand.precommit` is `Member::precommit`;
* `Cert.good` is `Committee::certified_by`: each vote in the certificate is its member's, and `reached` says that they are a quorum.

The votes cast so far are a list to which anybody may have added (`Pool`), and a certificate is good when the votes it names are in it:
a signature that verifies is taken to be one that its member made. The node writes a vote and the record it leaves in its log
before it sends the vote (`core/committee.rs`, `cast`), so a vote is in the pool from then on, sent or not, and a node that starts again
has the record it stopped with. That nobody puts an older one in its place is asked of the operator (`SignsOnce.Kept`).

`Keeps` is what the record and the pool have to do with each other, and the two steps keep it (`Keeps.prevote`, `Keeps.precommit`), whatever others
add to the pool (`Keeps.grow`). It has the three rules of the votes in it: one prevote a round (`once`), a precommit for what a quorum prevoted
(`polka`), and after a precommit a prevote for another batch only on a quorum's prevotes for that one, of the precommit's round or a later one and
before the prevote's (`later`).

`tooth_a_round_before_the_lock`: a member that would still prevote in a round up to the one it is locked in breaks the last one. It
precommits block 7 in round 1 and block 8 in round 3, and when the call of round 3 reaches it late it prevotes block 8 there: a quorum
prevoted block 8 in round 3 and in none before.
-/

namespace PanZk.Zkvm.MemberVotes

set_option autoImplicit false

inductive Phase where
  | prevote
  | precommit
  deriving DecidableEq

/-- A vote's content: the number it is of, its phase and round, and the block. -/
structure Ballot (κ β : Type) where
  num : κ
  phase : Phase
  round : Nat
  block : β
  deriving DecidableEq

/-- The votes cast so far, each with its member. -/
abbrev Pool (κ ι β : Type) := List (ι × Ballot κ β)

/-- A certificate: the members whose votes for `ballot` it shows. -/
structure Cert (κ ι β : Type) where
  ballot : Ballot κ β
  signers : List ι
  deriving DecidableEq

/-- Where a member stands in a number. -/
structure Stand (β : Type) where
  /-- The last round it prevoted in. -/
  prevoted : Option Nat := none
  /-- The round and the block of its last precommit. -/
  locked : Option (Nat × β) := none
  /-- It gave its keys for the number, and votes on it no more. -/
  released : Bool := false

section

variable {κ ι β : Type} [DecidableEq κ] [DecidableEq ι] [DecidableEq β]

/-- `i` cast `b`. -/
def cast (P : Pool κ ι β) (i : ι) (b : Ballot κ β) : Bool := decide ((i, b) ∈ P)

/-- Those who cast `b` are a quorum of its number. -/
def Reach (reached : κ → (ι → Bool) → Bool) (P : Pool κ ι β) (b : Ballot κ β) : Prop :=
  reached b.num (fun i => cast P i b) = true

instance (reached : κ → (ι → Bool) → Bool) (P : Pool κ ι β) (b : Ballot κ β) : Decidable (Reach reached P b) :=
  inferInstanceAs (Decidable (_ = _))

/-- More voters are a quorum still. -/
def Grows (reached : κ → (ι → Bool) → Bool) : Prop :=
  ∀ k a b, (∀ i, a i = true → b i = true) → reached k a = true → reached k b = true

/-- `Committee::certified_by`: every vote that the certificate names was cast, and they are a quorum. -/
def Cert.good (reached : κ → (ι → Bool) → Bool) (P : Pool κ ι β) (c : Cert κ ι β) : Bool :=
  c.signers.all (fun i => cast P i c.ballot) && reached c.ballot.num (fun i => decide (i ∈ c.signers))

/-- The certificate shows a quorum's prevotes for `v`, of a round from `from_` on and before `round` (the closure `later` of `Member::prevote_from`). -/
def showsLater (good : Cert κ ι β → Bool) (k : κ) (round : Nat) (v : β) (valid : Option (Cert κ ι β)) (from_ : Nat) : Bool :=
  match valid with
  | none => false
  | some c => decide (c.ballot.phase = .prevote ∧ c.ballot.block = v ∧ c.ballot.num = k ∧ from_ ≤ c.ballot.round ∧ c.ballot.round < round) && good c

/-- **Whether the member prevotes** `v` in `round`, where `first` is the round in which `v` was first proposed (`Member::prevote_from`). A round up to its last prevote's or its last
precommit's is over for it. -/
def Stand.prevote (good : Cert κ ι β → Bool) (s : Stand β) (k : κ) (round : Nat) (v : β) (first : Nat) (valid : Option (Cert κ ι β)) :
    Option (Stand β) :=
  if round < first ∨ (first < round ∧ showsLater good k round v valid first = false) then none
  else if s.released = true ∨ s.prevoted.any (fun r => decide (round ≤ r)) = true then none
  else if s.locked.any (fun l => decide (round ≤ l.1) || (decide (l.2 ≠ v) && !showsLater good k round v valid l.1)) = true then none
  else some { s with prevoted := some round }

/-- **Whether the member precommits** what `c` shows a quorum prevoted (`Member::precommit`). -/
def Stand.precommit (good : Cert κ ι β → Bool) (s : Stand β) (k : κ) (c : Cert κ ι β) : Option (Stand β) :=
  if c.ballot.phase ≠ .prevote ∨ c.ballot.num ≠ k ∨ good c = false then none
  else if s.released = true ∨ s.locked.any (fun l => decide (c.ballot.round ≤ l.1)) = true ∨ s.prevoted.any (fun r => decide (c.ballot.round < r)) = true then none
  else some { s with locked := some (c.ballot.round, c.ballot.block) }

variable {reached : κ → (ι → Bool) → Bool} {P P' : Pool κ ι β} {i : ι} {k : κ} {s s' : Stand β}

theorem cast_iff {b : Ballot κ β} : cast P i b = true ↔ (i, b) ∈ P := decide_eq_true_iff

theorem Reach.grow (g : Grows reached) (sub : ∀ x ∈ P, x ∈ P') {b : Ballot κ β} (r : Reach reached P b) : Reach reached P' b :=
  g _ _ _ (fun _ h => cast_iff.mpr (sub _ (cast_iff.mp h))) r

/-- A good certificate is of a quorum's votes. -/
theorem good_reach (g : Grows reached) {c : Cert κ ι β} (h : c.good reached P = true) : Reach reached P c.ballot := by
  simp only [Cert.good, Bool.and_eq_true, List.all_eq_true] at h
  exact g _ _ _ (fun i hi => h.1 i (of_decide_eq_true hi)) h.2

theorem showsLater_reach (g : Grows reached) {round : Nat} {v : β} {valid : Option (Cert κ ι β)} {from_ : Nat}
    (h : showsLater (Cert.good reached P) k round v valid from_ = true) : ∃ r, from_ ≤ r ∧ r < round ∧ Reach reached P ⟨k, .prevote, r, v⟩ := by
  cases valid with
  | none => simp [showsLater] at h
  | some c =>
    simp only [showsLater, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨p, b, n, lo, hi⟩, gd⟩ := h
    have r := good_reach g gd
    obtain ⟨⟨num, phase, round', block⟩, signers⟩ := c
    simp only at p b n lo hi
    subst p b n
    exact ⟨round', lo, hi, r⟩

/-- What a prevote says of the record before it. -/
theorem prevote_some (g : Grows reached) {round : Nat} {v : β} {first : Nat} {valid : Option (Cert κ ι β)}
    (h : s.prevote (Cert.good reached P) k round v first valid = some s') :
    s' = { s with prevoted := some round } ∧ (∀ r, s.prevoted = some r → r < round) ∧
      ∀ l, s.locked = some l → l.1 < round ∧ (l.2 ≠ v → ∃ r, l.1 ≤ r ∧ r < round ∧ Reach reached P ⟨k, .prevote, r, v⟩) := by
  unfold Stand.prevote at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h₁
  split at h
  · cases h
  rename_i h₂
  refine ⟨(Option.some.inj h).symm, fun r e => ?_, fun l e => ?_⟩
  · rw [e] at h₁
    simp only [Option.any_some, decide_eq_true_eq, not_or] at h₁
    omega
  · rw [e] at h₂
    simp only [Option.any_some, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_and, Bool.not_eq_false] at h₂
    exact ⟨by omega, fun ne => showsLater_reach g (h₂.2 ne)⟩

/-- What a precommit says of the record before it. -/
theorem precommit_some (g : Grows reached) {c : Cert κ ι β} (h : s.precommit (Cert.good reached P) k c = some s') :
    s' = { s with locked := some (c.ballot.round, c.ballot.block) } ∧ c.ballot = ⟨k, .prevote, c.ballot.round, c.ballot.block⟩ ∧
      Reach reached P c.ballot ∧ (∀ l, s.locked = some l → l.1 < c.ballot.round) ∧ ∀ r, s.prevoted = some r → r ≤ c.ballot.round := by
  unfold Stand.precommit at h
  split at h
  · cases h
  rename_i h₁
  split at h
  · cases h
  rename_i h₂
  simp only [not_or, Decidable.not_not, Bool.not_eq_false] at h₁ h₂
  refine ⟨(Option.some.inj h).symm, ?_, good_reach g h₁.2.2, fun l e => ?_, fun r e => ?_⟩
  · obtain ⟨⟨num, phase, round, block⟩, signers⟩ := c
    simp only at h₁
    rw [h₁.1, h₁.2.1]
  · have := h₂.2.1
    rw [e] at this
    simp only [Option.any_some, decide_eq_true_eq] at this
    omega
  · have := h₂.2.2
    rw [e] at this
    simp only [Option.any_some, decide_eq_true_eq] at this
    omega

/-- **What a member's record of the number `k` has to do with the votes it cast there.** -/
structure Keeps (reached : κ → (ι → Bool) → Bool) (P : Pool κ ι β) (i : ι) (k : κ) (s : Stand β) : Prop where
  /-- It prevoted in no round after the one it wrote down. -/
  last : ∀ r v, cast P i ⟨k, .prevote, r, v⟩ = true → ∃ r₀, s.prevoted = some r₀ ∧ r ≤ r₀
  /-- It precommitted in no round after its lock's, and in that one its lock's block. -/
  lock : ∀ r v, cast P i ⟨k, .precommit, r, v⟩ = true → ∃ l, s.locked = some l ∧ r ≤ l.1 ∧ (r = l.1 → v = l.2)
  /-- A quorum prevoted the block it is locked on, in the round of its lock. -/
  lock_polka : ∀ l, s.locked = some l → Reach reached P ⟨k, .prevote, l.1, l.2⟩
  once : ∀ r v w, cast P i ⟨k, .prevote, r, v⟩ = true → cast P i ⟨k, .prevote, r, w⟩ = true → v = w
  polka : ∀ r v, cast P i ⟨k, .precommit, r, v⟩ = true → Reach reached P ⟨k, .prevote, r, v⟩
  later : ∀ r r' v w, r < r' → cast P i ⟨k, .precommit, r, v⟩ = true → cast P i ⟨k, .prevote, r', w⟩ = true → v ≠ w →
    ∃ r'', r ≤ r'' ∧ r'' < r' ∧ Reach reached P ⟨k, .prevote, r'', w⟩

/-- A member that has cast nothing at the number begins with an empty record. -/
theorem Keeps.start (none_ : ∀ b : Ballot κ β, b.num = k → cast P i b = false) : Keeps reached P i k {} where
  last r v h := by rw [none_ _ rfl] at h; cases h
  lock r v h := by rw [none_ _ rfl] at h; cases h
  lock_polka l h := by cases h
  once r v w h := by rw [none_ _ rfl] at h; cases h
  polka r v h := by rw [none_ _ rfl] at h; cases h
  later r r' v w _ h := by rw [none_ _ rfl] at h; cases h

/-- **Whatever the others vote**, and the member at other numbers, its record stays right. -/
theorem Keeps.grow (g : Grows reached) (K : Keeps reached P i k s) (sub : ∀ x ∈ P, x ∈ P')
    (own : ∀ b : Ballot κ β, b.num = k → cast P' i b = true → cast P i b = true) : Keeps reached P' i k s where
  last r v h := K.last r v (own _ rfl h)
  lock r v h := K.lock r v (own _ rfl h)
  lock_polka l h := (K.lock_polka l h).grow g sub
  once r v w h h' := K.once r v w (own _ rfl h) (own _ rfl h')
  polka r v h := (K.polka r v (own _ rfl h)).grow g sub
  later r r' v w lt h h' ne :=
    let ⟨r'', a, b, p⟩ := K.later r r' v w lt (own _ rfl h) (own _ rfl h') ne
    ⟨r'', a, b, p.grow g sub⟩

/-- Its record stays right when it gives its keys. -/
theorem Keeps.release (K : Keeps reached P i k s) : Keeps reached P i k { s with released := true } := ⟨K.last, K.lock, K.lock_polka, K.once, K.polka, K.later⟩

theorem cast_cons {b b' : Ballot κ β} : cast ((i, b) :: P) i b' = true ↔ b' = b ∨ cast P i b' = true := by
  simp only [cast_iff, List.mem_cons, Prod.mk.injEq, true_and]

/-- **A prevote keeps the record right.** -/
theorem Keeps.prevote (g : Grows reached) (K : Keeps reached P i k s) {round : Nat} {v : β} {first : Nat} {valid : Option (Cert κ ι β)}
    (h : s.prevote (Cert.good reached P) k round v first valid = some s') : Keeps reached ((i, ⟨k, .prevote, round, v⟩) :: P) i k s' := by
  obtain ⟨rfl, old, lk⟩ := prevote_some g h
  have sub : ∀ x ∈ P, x ∈ (i, (⟨k, .prevote, round, v⟩ : Ballot κ β)) :: P := fun _ => List.mem_cons_of_mem _
  have before : ∀ r w, cast P i ⟨k, .prevote, r, w⟩ = true → r < round := fun r w c => by
    obtain ⟨r₀, e, le⟩ := K.last r w c
    have := old r₀ e
    omega
  have pre : ∀ r w, cast ((i, ⟨k, .prevote, round, v⟩) :: P) i ⟨k, .precommit, r, w⟩ = true → cast P i ⟨k, .precommit, r, w⟩ = true := fun r w c =>
    (cast_cons.mp c).resolve_left fun e => by cases e
  refine ⟨fun r w c => ⟨round, rfl, ?_⟩, fun r w c => K.lock r w (pre r w c), fun l e => (K.lock_polka l e).grow g sub, fun r w w' c c' => ?_,
    fun r w c => (K.polka r w (pre r w c)).grow g sub, fun r r' w w' lt c c' ne => ?_⟩
  · rcases cast_cons.mp c with e | c
    · cases e; exact Nat.le_refl _
    · exact Nat.le_of_lt (before r w c)
  · rcases cast_cons.mp c with e | c <;> rcases cast_cons.mp c' with e' | c'
    · cases e; cases e'; rfl
    · cases e; exact absurd (before _ _ c') (Nat.lt_irrefl _)
    · cases e'; exact absurd (before _ _ c) (Nat.lt_irrefl _)
    · exact K.once r w w' c c'
  · rcases cast_cons.mp c' with e | c'
    · cases e
      obtain ⟨l, el, le, same⟩ := K.lock r w (pre r w c)
      obtain ⟨lt', other⟩ := lk l el
      by_cases q : l.2 = v
      · exact ⟨l.1, le, lt', q ▸ (K.lock_polka l el).grow g sub⟩
      · obtain ⟨r'', a, b, p⟩ := other q
        exact ⟨r'', Nat.le_trans le a, b, p.grow g sub⟩
    · obtain ⟨r'', a, b, p⟩ := K.later r r' w w' lt (pre r w c) c' ne
      exact ⟨r'', a, b, p.grow g sub⟩

/-- **A precommit keeps the record right.** -/
theorem Keeps.precommit (g : Grows reached) (K : Keeps reached P i k s) {c : Cert κ ι β} (h : s.precommit (Cert.good reached P) k c = some s') :
    Keeps reached ((i, { c.ballot with phase := .precommit }) :: P) i k s' := by
  obtain ⟨rfl, shape, pk, old, voted⟩ := precommit_some g h
  obtain ⟨⟨num, phase, round, v⟩, signers⟩ := c
  simp only [Ballot.mk.injEq] at shape
  obtain ⟨rfl, rfl, -, -⟩ := shape
  simp only at pk old voted ⊢
  have sub : ∀ x ∈ P, x ∈ (i, (⟨num, .precommit, round, v⟩ : Ballot κ β)) :: P := fun _ => List.mem_cons_of_mem _
  have pre : ∀ r w, cast ((i, ⟨num, .precommit, round, v⟩) :: P) i ⟨num, .prevote, r, w⟩ = true → cast P i ⟨num, .prevote, r, w⟩ = true := fun r w x =>
    (cast_cons.mp x).resolve_left fun e => by cases e
  refine ⟨fun r w x => K.last r w (pre r w x), fun r w x => ⟨_, rfl, ?_⟩, fun l e => ?_, fun r w w' x x' => K.once r w w' (pre r w x) (pre r w' x'), fun r w x => ?_,
    fun r r' w w' lt x x' ne => ?_⟩
  · rcases cast_cons.mp x with e | x
    · cases e; exact ⟨Nat.le_refl _, fun _ => rfl⟩
    · obtain ⟨l, el, le, _⟩ := K.lock r w x
      have := old l el
      exact ⟨by omega, fun e => by omega⟩
  · cases e; exact pk.grow g sub
  · rcases cast_cons.mp x with e | x
    · cases e; exact pk.grow g sub
    · exact (K.polka r w x).grow g sub
  · rcases cast_cons.mp x with e | x
    · cases e
      obtain ⟨r₀, e₀, le⟩ := K.last r' w' (pre _ _ x')
      have := voted r₀ e₀
      omega
    · obtain ⟨r'', a, b, p⟩ := K.later r r' w w' lt x (pre _ _ x') ne
      exact ⟨r'', a, b, p.grow g sub⟩

end

/-! ### A round before the lock -/

/-- Three of four. -/
def threeOfFour : Unit → (Nat → Bool) → Bool := fun _ s => decide (3 ≤ ([0, 1, 2, 3].filter s).length)

/-- Blocks 7 and 8 in rounds 1 and 3. Member 0 prevoted and precommitted block 7; members 1 and 2 prevoted it too, and then block 8 with member 3; member 0 precommitted that as well. -/
def latePool : Pool Unit Nat Nat :=
  [(0, ⟨(), .precommit, 3, 8⟩), (1, ⟨(), .prevote, 3, 8⟩), (2, ⟨(), .prevote, 3, 8⟩), (3, ⟨(), .prevote, 3, 8⟩), (0, ⟨(), .precommit, 1, 7⟩),
    (0, ⟨(), .prevote, 1, 7⟩), (1, ⟨(), .prevote, 1, 7⟩), (2, ⟨(), .prevote, 1, 7⟩)]

/-- **A member that is locked in round 3 prevotes there no more.** Its last prevote was in round 1, and the block it is asked for is the one it is locked on. With that vote cast it would have precommitted
block 7 in round 1 and prevoted block 8 in round 3, and no quorum prevoted block 8 in round 1 or 2: the third rule would be broken. In round 4 it votes for block 8. -/
theorem tooth_a_round_before_the_lock :
    let s : Stand Nat := ⟨some 1, some (3, 8), false⟩
    let good := Cert.good threeOfFour latePool
    (s.prevote good () 3 8 3 none).isNone = true ∧
      (s.prevote good () 4 8 3 (some ⟨⟨(), .prevote, 3, 8⟩, [1, 2, 3]⟩)).isSome = true ∧
      ¬ Keeps threeOfFour ((0, ⟨(), .prevote, 3, 8⟩) :: latePool) 0 () ⟨some 3, some (3, 8), false⟩ := by
  refine ⟨by decide, by decide, fun K => ?_⟩
  obtain ⟨r, lo, hi, p⟩ := K.later 1 3 7 8 (by decide) (by decide) (by decide) (by decide)
  have : r = 1 ∨ r = 2 := by omega
  rcases this with rfl | rfl <;> exact absurd p (by decide)

#assert_std_axioms good_reach prevote_some precommit_some Keeps.start Keeps.grow Keeps.prevote Keeps.precommit tooth_a_round_before_the_lock

end PanZk.Zkvm.MemberVotes
