-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Prelude.OracleComp

/-!
# The lock condition of the vote rule, for every committee

`voteRule_exposure_lt_threshold` (`Dsig.Prelude.OracleComp`) bounds the shares of a losing block that
are out in a round, under the lock condition C2: when more than `f` honest seats precommitted a
block in some round, no honest seat decides another block. Here C2 is a theorem about the guards of
the voting rule.

The machine is one height of the rule of `Tendermint_Model.thy`
(`docs/papers/consensus-release/isabelle/coupling`), a round at a time, among `n` seats. The seats
that are corrupt, and the number of distinct seats that make a quorum, are a `Committee`. Proposals
come from outside, and a round may carry several. A corrupt seat votes as it likes, for several
blocks of one round if it wants. An honest seat

* prevotes for at most one block of a round and precommits at most one;
* prevotes against its lock (its latest precommit) only on a certificate at least as new as the
  lock, and names a certificate only when that round has a quorum of prevotes for the block;
* precommits a block only when the round has a quorum of prevotes for it.

`advance` checks these guards, and `replay` runs a list of rounds through them. With at most `f`
corrupt seats, `3f + 1 ≤ n`, and quorums of at least `n - f` seats:

* `replay_lock`: a block with more than `f` honest precommits in a round is the block of every
  quorum of precommits, in any round;
* `replay_agreement`: two quorums of precommits are for one block;
* `replay_lockC2` and `replay_exposure_lt_threshold`: C2, and the exposure bound without C2 among
  its premises.

A quorum of `n - f` is `2f + 1` seats when `n = 3f + 1`, and neither bound can be relaxed. In a larger
committee `2f + 1` seats are too few (`tooth_fixed_quorum_breaks_lock`: `n = 5`, `f = 1`), and with
`n = 3f` seats an equivocating one gives two blocks a quorum of prevotes in one round
(`tooth_three_f_breaks_lock`). In both the guards let through a run in which one block is
decided and another has `2f + 1` shares out in one round.

The four-seat committee `four` is an instance (`four_lockC2`, `four_exposure_lt_threshold`), and so
is a committee of seven with two corrupt seats (`tooth_seven_seats`).
-/

namespace Dsig.Prelude.OracleComp

set_option autoImplicit false

open Dsig.Prelude.CountingGame
open Dsig.Prelude.ProbabilisticRelationalHoare

namespace VoteReplay

/-! ### The machine -/

/-- The seats that are corrupt by the end of the execution, and how many distinct seats make a quorum. -/
structure Committee (n : Nat) where
  corrupt : Fin n → Bool
  quorum : Nat

/-- A prevote for a block, on a proposal that names `validRound` as the round of its certificate. -/
structure Prevote (n : Nat) (Block : Type) where
  voter : Fin n
  block : Block
  validRound : Option Nat

/-- The votes of one round that are not nil. -/
structure Round (n : Nat) (Block : Type) where
  prevotes : List (Prevote n Block)
  precommits : List (Fin n × Block)

/-- The rounds of one height so far, the oldest first. -/
structure State (n : Nat) (Block : Type) where
  history : List (Round n Block) := []

variable {n : Nat} {Block : Type} [DecidableEq Block]

/-- The round of a single proposal: who prevoted for it and who precommitted it. -/
def Round.propose (b : Block) (validRound : Option Nat) (prevoters precommitters : List (Fin n)) :
    Round n Block :=
  ⟨prevoters.map (⟨·, b, validRound⟩), precommitters.map (·, b)⟩

def Round.prevoted (R : Round n Block) (b : Block) (v : Fin n) : Bool :=
  R.prevotes.any fun p => p.voter == v && p.block == b

def Round.precommitted (R : Round n Block) (b : Block) (v : Fin n) : Bool :=
  R.precommits.any fun p => p.1 == v && p.2 == b

/-- A quorum of distinct seats prevoted for the block in this round. -/
def Committee.polka (c : Committee n) (R : Round n Block) (b : Block) : Bool :=
  decide (c.quorum ≤ countBadFin n (R.prevoted b))

/-- A quorum of distinct seats precommitted the block in this round. -/
def Committee.commits (c : Committee n) (R : Round n Block) (b : Block) : Bool :=
  decide (c.quorum ≤ countBadFin n (R.precommitted b))

/-- The honest seats that precommitted the block in this round. -/
def Committee.honestPrecommits (c : Committee n) (R : Round n Block) (b : Block) : Nat :=
  countBadFin n fun v => !c.corrupt v && R.precommitted b v

/-- The lock of a seat: the round and the block of its latest precommit. -/
def State.lock (s : State n Block) (v : Fin n) : Option (Nat × Block) :=
  s.history.zipIdx.reverse.findSome? fun p =>
    (p.1.precommits.find? (fun q => q.1 == v)).map fun q => (p.2, q.2)

/-- An honest seat may prevote for the block it is locked on, or for another one on a certificate at
least as new as its lock. A named certificate is a quorum of prevotes for the block in that earlier
round. -/
def mayPrevote (c : Committee n) (s : State n Block) (p : Prevote n Block) : Bool :=
  c.corrupt p.voter ||
    ((match s.lock p.voter with
      | none => true
      | some (j, b) => b == p.block || p.validRound.any (fun i => decide (j ≤ i))) &&
    (match p.validRound with
      | none => true
      | some i => s.history[i]?.any (fun old => c.polka old p.block)))

/-- Every honest voter in the list votes for one block. -/
def Committee.oneBlock (c : Committee n) (votes : List (Fin n × Block)) : Bool :=
  votes.all fun p => c.corrupt p.1 || votes.all fun q => p.1 != q.1 || p.2 == q.2

/-- A round enters the history when every honest vote in it obeys the rule. -/
def advance (c : Committee n) (s : State n Block) (x : Round n Block) : Option (State n Block) :=
  if c.oneBlock (x.prevotes.map fun p => (p.voter, p.block)) && c.oneBlock x.precommits &&
      x.prevotes.all (mayPrevote c s) &&
      x.precommits.all (fun q => c.corrupt q.1 || c.polka x q.2) then
    some ⟨s.history ++ [x]⟩
  else none

def replay (c : Committee n) (rounds : List (Round n Block)) : Option (State n Block) :=
  rounds.foldlM (advance c) {}

/-- Round `d` has a quorum of precommits for the block, which is what lets a seat decide it. -/
def State.certified (s : State n Block) (c : Committee n) (d : Nat) (b : Block) : Bool :=
  s.history[d]?.any fun R => c.commits R b

/-- The first quorum of precommits of the execution. -/
def State.decision (s : State n Block) (c : Committee n) : Option (Nat × Block) :=
  s.history.zipIdx.findSome? fun p =>
    (p.1.precommits.find? (fun q => c.commits p.1 q.2)).map fun q => (p.2, q.2)

/-- The decision of a seat that receives the first quorum of precommits. -/
def State.decided (s : State n Block) (c : Committee n) (_ : Fin n) : Option Block :=
  (s.decision c).map Prod.snd

/-- A seat's precommit of a block in a round, by round number. -/
def State.votedAt (s : State n Block) (v : Fin n) (i : Nat) (b : Block) : Bool :=
  s.history[i]?.any fun R => R.precommitted b v

/-- Shares indexed by round and block, each sent with the seat's precommit. -/
def State.rounds (s : State n Block) (c : Committee n) : ShareExposureState n (Nat × Block) :=
  ⟨c.corrupt, fun v slot => s.votedAt v slot.1 slot.2⟩

/-- Shares pooled by block: a share that serves in every round. -/
def State.byBlock (s : State n Block) (c : Committee n) : ShareExposureState n Block :=
  ⟨c.corrupt, fun v b => s.history.any fun R => R.precommitted b v⟩

/-! ### Counting seats -/

private theorem count_overlap (a b k : Fin n → Bool)
    (h : ∀ v, a v = true → b v = true → k v = true) :
    countBadFin n a + countBadFin n b ≤ n + countBadFin n k := by
  have e : n + countBadFin n k =
      qsum n (fun v => 1 + (if k v = true then 1 else 0)) := by
    rw [qsum_add, qsum_const, Nat.mul_one]
    rfl
  have e' : countBadFin n a + countBadFin n b =
      qsum n (fun v => (if a v = true then 1 else 0) + (if b v = true then 1 else 0)) := by
    rw [qsum_add]
    rfl
  rw [e, e']
  apply qsum_le_qsum
  intro v
  have hv := h v
  cases ha : a v <;> cases hb : b v <;> cases hk : k v <;> simp_all

private theorem count_none : countBadFin n (fun _ => false) = 0 := by
  have e : countBadFin n (fun _ => false) = qsum n (fun _ => 0) := rfl
  rw [e, qsum_const, Nat.mul_zero]

private theorem count_split (k a : Fin n → Bool) :
    countBadFin n a ≤ countBadFin n k + countBadFin n (fun v => !k v && a v) := by
  have e : countBadFin n k + countBadFin n (fun v => !k v && a v) =
      qsum n (fun v => (if k v = true then 1 else 0) + (if (!k v && a v) = true then 1 else 0)) := by
    rw [qsum_add]
    rfl
  rw [e]
  apply qsum_le_qsum
  intro v
  show (if a v = true then 1 else 0) ≤ _
  cases k v <;> cases a v <;> simp

private theorem exists_of_count {a : Fin n → Bool} (h : 0 < countBadFin n a) :
    ∃ v, a v = true := by
  apply Classical.byContradiction
  intro hno
  have e : a = fun _ => false :=
    funext fun v => Bool.eq_false_iff.mpr fun hv => hno ⟨v, hv⟩
  rw [e, count_none] at h
  exact absurd h (Nat.lt_irrefl 0)

/-- What the lock argument needs of a committee: at most `f` corrupt seats among at least `3f + 1`,
and quorums that at most `f` seats can be missing from. -/
structure Committee.Sound (c : Committee n) (f : Nat) : Prop where
  corrupt_le : countBadFin n c.corrupt ≤ f
  seats : 3 * f + 1 ≤ n
  quorum_ge : n ≤ c.quorum + f

variable {c : Committee n} {f : Nat}

/-- More than `f` honest seats and a quorum share an honest seat. -/
private theorem Committee.Sound.meet (hc : c.Sound f) {a b : Fin n → Bool}
    (ha : f < countBadFin n fun v => !c.corrupt v && a v) (hb : c.quorum ≤ countBadFin n b) :
    ∃ v, c.corrupt v = false ∧ a v = true ∧ b v = true := by
  apply Classical.byContradiction
  intro hno
  have h := count_overlap (fun v => !c.corrupt v && a v) b (fun _ => false) (by
    intro v h1 h2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    exact absurd ⟨v, h1.1, h1.2, h2⟩ hno)
  rw [count_none] at h
  have := hc.quorum_ge
  omega

/-- Two quorums share an honest seat. -/
private theorem Committee.Sound.quorums_meet (hc : c.Sound f) {a b : Fin n → Bool}
    (ha : c.quorum ≤ countBadFin n a) (hb : c.quorum ≤ countBadFin n b) :
    ∃ v, c.corrupt v = false ∧ a v = true ∧ b v = true := by
  apply Classical.byContradiction
  intro hno
  have h := count_overlap a b c.corrupt (by
    intro v h1 h2
    cases hv : c.corrupt v with
    | true => rfl
    | false => exact absurd ⟨v, hv, h1, h2⟩ hno)
  have := hc.quorum_ge
  have := hc.corrupt_le
  have := hc.seats
  omega

/-- More than `f` seats of a quorum are honest. -/
private theorem Committee.Sound.honest_of_quorum (hc : c.Sound f) {a : Fin n → Bool}
    (ha : c.quorum ≤ countBadFin n a) : f < countBadFin n fun v => !c.corrupt v && a v := by
  have h := count_split c.corrupt a
  have := hc.quorum_ge
  have := hc.corrupt_le
  have := hc.seats
  omega

/-! ### What the guards say -/

private theorem mem_of_any_pair {l : List (Fin n × Block)} {v : Fin n}
    {b : Block} (h : (l.any fun p => p.1 == v && p.2 == b) = true) : (v, b) ∈ l := by
  obtain ⟨p, hp, he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨h1, h2⟩ := he
  subst h1
  subst h2
  exact hp

private theorem Round.prevoted_mem {R : Round n Block} {b : Block} {v : Fin n}
    (h : R.prevoted b v = true) : ∃ p, p ∈ R.prevotes ∧ p.voter = v ∧ p.block = b := by
  obtain ⟨p, hp, he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  exact ⟨p, hp, he.1, he.2⟩

private theorem oneBlock_eq {l : List (Fin n × Block)} (h : c.oneBlock l = true) {v : Fin n}
    (hv : c.corrupt v = false) {b b' : Block} (hb : (v, b) ∈ l) (hb' : (v, b') ∈ l) : b = b' := by
  have h1 := List.all_eq_true.mp h _ hb
  simp only [hv, Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 _ hb'
  simpa using h2

private theorem advance_some {s t : State n Block} {x : Round n Block}
    (h : advance c s x = some t) :
    (∀ v b b', c.corrupt v = false → x.prevoted b v = true → x.prevoted b' v = true → b = b') ∧
    (∀ p, p ∈ x.prevotes → mayPrevote c s p = true) ∧
    (∀ v b, c.corrupt v = false → x.precommitted b v = true → c.polka x b = true) ∧
    t = ⟨s.history ++ [x]⟩ := by
  unfold advance at h
  obtain ⟨hg, ht⟩ := Option.ite_none_right_eq_some.mp h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ := hg
  refine ⟨?_, List.all_eq_true.mp h3, ?_, (Option.some.inj ht).symm⟩
  · intro v b b' hv hb hb'
    obtain ⟨p, hp, hpv, hpb⟩ := Round.prevoted_mem hb
    obtain ⟨q, hq, hqv, hqb⟩ := Round.prevoted_mem hb'
    refine oneBlock_eq h1 hv (List.mem_map.mpr ⟨p, hp, ?_⟩) (List.mem_map.mpr ⟨q, hq, ?_⟩)
    · rw [hpv, hpb]
    · rw [hqv, hqb]
  · intro v b hv hb
    have := List.all_eq_true.mp h4 _ (mem_of_any_pair hb)
    simpa only [hv, Bool.false_or] using this

private theorem mayPrevote_honest {s : State n Block} {p : Prevote n Block}
    (hv : c.corrupt p.voter = false) (h : mayPrevote c s p = true) :
    (∀ j b, s.lock p.voter = some (j, b) → b = p.block ∨ ∃ i, p.validRound = some i ∧ j ≤ i) ∧
    (∀ i, p.validRound = some i →
      ∃ old, s.history[i]? = some old ∧ c.polka old p.block = true) := by
  simp only [mayPrevote, hv, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨hl, hval⟩ := h
  constructor
  · intro j b hj
    rw [hj] at hl
    simp only [Bool.or_eq_true, beq_iff_eq, Option.any_eq_true, decide_eq_true_eq] at hl
    exact hl
  · intro i hi
    rw [hi] at hval
    simp only [Option.any_eq_true] at hval
    exact hval

omit [DecidableEq Block] in
private theorem lock_snoc (hs : List (Round n Block)) (x : Round n Block) (v : Fin n) :
    State.lock ⟨hs ++ [x]⟩ v =
      match x.precommits.find? (fun q => q.1 == v) with
      | some q => some (hs.length, q.2)
      | none => State.lock ⟨hs⟩ v := by
  unfold State.lock
  dsimp only
  rw [List.zipIdx_append, List.zipIdx_singleton, List.reverse_append, Nat.zero_add,
    List.reverse_singleton, List.singleton_append, List.findSome?_cons]
  cases x.precommits.find? (fun q => q.1 == v) <;> rfl

private theorem honest_precommitter {R : Round n Block} {b : Block}
    (h : f < c.honestPrecommits R b) : ∃ v, c.corrupt v = false ∧ R.precommitted b v = true := by
  unfold Committee.honestPrecommits at h
  obtain ⟨v, hv⟩ := exists_of_count (Nat.lt_of_le_of_lt (Nat.zero_le f) h)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv
  exact ⟨v, hv⟩

/-! ### The invariant -/

/-- What the guards of `advance` leave true of a history. -/
private structure Guarded (c : Committee n) (f : Nat) (s : State n Block) : Prop where
  /-- The lock is the latest precommit. -/
  lock : ∀ (v : Fin n) (r : Nat) (R : Round n Block) (b : Block), s.history[r]? = some R →
    R.precommitted b v = true →
    ∃ (j : Nat) (Rj : Round n Block) (b' : Block), s.lock v = some (j, b') ∧ r ≤ j ∧
      s.history[j]? = some Rj ∧ Rj.precommitted b' v = true
  /-- An honest precommit needs a quorum of prevotes. -/
  polka : ∀ (j : Nat) (R : Round n Block) (v : Fin n) (b : Block), s.history[j]? = some R →
    c.corrupt v = false → R.precommitted b v = true → c.polka R b = true
  /-- From a round in which more than `f` honest seats precommitted a block, only that block gets a
  quorum of prevotes. -/
  stays : ∀ (r : Nat) (R : Round n Block) (u : Block) (r' : Nat) (R' : Round n Block) (b : Block),
    s.history[r]? = some R → f < c.honestPrecommits R u → r ≤ r' →
    s.history[r']? = some R' → c.polka R' b = true → b = u

private theorem guarded_init : Guarded c f ({} : State n Block) where
  lock := fun _ _ _ _ h => by simp at h
  polka := fun _ _ _ _ h => by simp at h
  stays := fun _ _ _ _ _ _ h => by simp at h

omit [DecidableEq Block] in
private theorem snoc_index {hs : List (Round n Block)} {x : Round n Block} {r : Nat}
    {R : Round n Block} (hr : (hs ++ [x])[r]? = some R) :
    (r < hs.length ∧ hs[r]? = some R) ∨ (r = hs.length ∧ R = x) := by
  by_cases hlt : r < hs.length
  · rw [List.getElem?_append_left hlt] at hr
    exact Or.inl ⟨hlt, hr⟩
  · have hle := (List.getElem?_eq_some_iff.mp hr).1
    rw [List.length_append, List.length_singleton] at hle
    have he : r = hs.length := by omega
    subst he
    rw [List.getElem?_concat_length] at hr
    exact Or.inr ⟨rfl, (Option.some.inj hr).symm⟩

omit [DecidableEq Block] in
private theorem snoc_old {hs : List (Round n Block)} {x : Round n Block} {r : Nat}
    {R : Round n Block} (hr : hs[r]? = some R) : (hs ++ [x])[r]? = some R := by
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hr
  exact (List.getElem?_append_left hlt).trans hr

private theorem guarded_advance (hc : c.Sound f) {s t : State n Block} {x : Round n Block}
    (inv : Guarded c f s) (h : advance c s x = some t) : Guarded c f t := by
  obtain ⟨hone, hpre, hcom, rfl⟩ := advance_some h
  refine ⟨?_, ?_, ?_⟩
  · intro v r R b hr hb
    have hl := lock_snoc s.history x v
    cases hf : x.precommits.find? (fun q => q.1 == v) with
    | some q =>
      rw [hf] at hl
      have hq : q.1 = v := by simpa using List.find?_some hf
      have hx : x.precommitted q.2 v = true :=
        List.any_eq_true.mpr ⟨q, List.mem_of_find?_eq_some hf, by simp [hq]⟩
      refine ⟨s.history.length, x, q.2, hl, ?_, List.getElem?_concat_length, hx⟩
      rcases snoc_index hr with ⟨hlt, _⟩ | ⟨he, _⟩ <;> omega
    | none =>
      rw [hf] at hl
      rcases snoc_index hr with ⟨_, hrOld⟩ | ⟨_, he⟩
      · obtain ⟨j, Rj, b', h1, h2, h3, h4⟩ := inv.lock v r R b hrOld hb
        exact ⟨j, Rj, b', hl.trans h1, h2, snoc_old h3, h4⟩
      · rw [he] at hb
        have := List.find?_eq_none.mp hf _ (mem_of_any_pair hb)
        simp at this
  · intro j R v b hj hv hb
    rcases snoc_index hj with ⟨_, hjOld⟩ | ⟨_, he⟩
    · exact inv.polka j R v b hjOld hv hb
    · rw [he] at hb ⊢
      exact hcom v b hv hb
  · intro r R u r' R' b hr hA hle hr' hq
    rcases snoc_index hr' with ⟨hlt', hrOld'⟩ | ⟨he', hR'⟩
    · rcases snoc_index hr with ⟨_, hrOld⟩ | ⟨he, _⟩
      · exact inv.stays r R u r' R' b hrOld hA hle hrOld' hq
      · omega
    · rw [hR'] at hq
      have hq' : c.quorum ≤ countBadFin n (x.prevoted b) := of_decide_eq_true hq
      rcases snoc_index hr with ⟨_, hrOld⟩ | ⟨_, hR⟩
      · obtain ⟨v, hv, hvu, hvb⟩ := hc.meet hA hq'
        obtain ⟨p, hp, hpv, hpb⟩ := Round.prevoted_mem hvb
        subst hpv
        subst hpb
        obtain ⟨hcompat, hvalid⟩ := mayPrevote_honest hv (hpre p hp)
        obtain ⟨j, Rj, b', hlock, hrj, hj, hvj⟩ := inv.lock p.voter r R u hrOld hvu
        rcases hcompat j b' hlock with hb | ⟨i, hvr, hji⟩
        · exact hb.symm.trans
            (inv.stays r R u j Rj b' hrOld hA hrj hj (inv.polka j Rj p.voter b' hj hv hvj))
        · obtain ⟨old, ho, hoq⟩ := hvalid i hvr
          exact inv.stays r R u i old p.block hrOld hA (Nat.le_trans hrj hji) ho hoq
      · rw [hR] at hA
        obtain ⟨v, hv⟩ := honest_precommitter hA
        have hu : c.quorum ≤ countBadFin n (x.prevoted u) :=
          of_decide_eq_true (hcom v u hv.1 hv.2)
        obtain ⟨w, hw, hwb, hwu⟩ := hc.quorums_meet hq' hu
        exact hone w b u hw hwb hwu

private theorem guarded_foldl (hc : c.Sound f) : ∀ (rs : List (Round n Block)) (s t : State n Block),
    Guarded c f s → rs.foldlM (advance c) s = some t → Guarded c f t
  | [], s, t, inv, h => by
    rw [List.foldlM_nil] at h
    cases h
    exact inv
  | x :: rs, s, t, inv, h => by
    rw [List.foldlM_cons] at h
    cases ha : advance c s x with
    | none =>
      rw [ha] at h
      cases h
    | some s' =>
      rw [ha] at h
      exact guarded_foldl hc rs s' t (guarded_advance hc inv ha) h

/-! ### C2 and the exposure bound on every replayed execution -/

/-- **More than `f` honest precommits fix the decision (`replay_lock`)**: when more than `f` honest
seats precommitted `u` in round `r`, every quorum of precommits of the execution, in an earlier
round, the same or a later one, is for `u`. -/
theorem replay_lock (hc : c.Sound f) {rs : List (Round n Block)} {s : State n Block}
    (h : replay c rs = some s) {r : Nat} {R : Round n Block} {u : Block}
    (hr : s.history[r]? = some R) (hA : f < c.honestPrecommits R u) {d : Nat} {b : Block}
    (hd : s.certified c d b = true) : b = u := by
  have inv : Guarded c f s := guarded_foldl hc rs {} s guarded_init h
  obtain ⟨D, hD, hq⟩ := (Option.any_eq_true _ _).mp hd
  have hB : f < c.honestPrecommits D b := hc.honest_of_quorum (of_decide_eq_true hq)
  have polkaOf : ∀ {i : Nat} {Q : Round n Block} {w : Block}, s.history[i]? = some Q →
      f < c.honestPrecommits Q w → c.polka Q w = true := by
    intro i Q w hi hw
    obtain ⟨v, hv⟩ := honest_precommitter hw
    exact inv.polka i Q v w hi hv.1 hv.2
  rcases Nat.le_total r d with hrd | hdr
  · exact inv.stays r R u d D b hr hA hrd hD (polkaOf hD hB)
  · exact (inv.stays d D b r R u hD hB hdr hr (polkaOf hr hA)).symm

/-- **Agreement (`replay_agreement`)**: two quorums of precommits, in any rounds of a replayed
execution, are for the same block. -/
theorem replay_agreement (hc : c.Sound f) {rs : List (Round n Block)} {s : State n Block}
    (h : replay c rs = some s) {d d' : Nat} {b b' : Block} (hd : s.certified c d b = true)
    (hd' : s.certified c d' b' = true) : b = b' := by
  obtain ⟨D, hD, hq⟩ := (Option.any_eq_true _ _).mp hd'
  exact replay_lock hc h hD (hc.honest_of_quorum (of_decide_eq_true hq)) hd

/-- **C2 holds of every replayed execution (`replay_lockC2`)**: the lock premise of
`voteRule_exposure_lt_threshold`, with votes read from the execution. Seats may decide at different
times or not at all; an honest one decides only on a quorum of precommits (`hDecide`). -/
theorem replay_lockC2 (hc : c.Sound f) {rs : List (Round n Block)} {s : State n Block}
    (h : replay c rs = some s) {decided : Fin n → Option Block}
    (hDecide : ∀ v b, c.corrupt v = false → decided v = some b → ∃ d, s.certified c d b = true)
    (r : Nat) (u : Block) (hv : f < honestVotes c.corrupt s.votedAt r u)
    (v : Fin n) (b : Block) (hh : c.corrupt v = false) (hdec : decided v = some b) : b = u := by
  obtain ⟨d, hd⟩ := hDecide v b hh hdec
  cases hR : s.history[r]? with
  | none =>
    unfold honestVotes at hv
    obtain ⟨w, hw⟩ := exists_of_count (Nat.lt_of_le_of_lt (Nat.zero_le f) hv)
    simp [State.votedAt, hR] at hw
  | some R =>
    have e : honestVotes c.corrupt s.votedAt r u = c.honestPrecommits R u := by
      unfold honestVotes Committee.honestPrecommits
      congr 1
      funext w
      simp only [State.votedAt, hR, Option.any_some]
    exact replay_lock hc h hR (e ▸ hv) hd

/-- **The exposure bound on every replayed execution (`replay_exposure_lt_threshold`)**: whatever
legal rounds led an honest seat to decide `w`, a conflicting block has at most `f` honest shares out
in any single round, and the adversary holds fewer than `2f + 1` of its shares there. Honest seats
publish a share only for a block and round they precommitted (`hRule`). -/
theorem replay_exposure_lt_threshold (hc : c.Sound f) {rs : List (Round n Block)}
    {s : State n Block} (h : replay c rs = some s) {decided : Fin n → Option Block}
    (hDecide : ∀ v b, c.corrupt v = false → decided v = some b → ∃ d, s.certified c d b = true)
    {published : Fin n → Nat × Block → Bool}
    (hRule : ∀ v r u, c.corrupt v = false → published v (r, u) = true → s.votedAt v r u = true)
    (r : Nat) {u w : Block} (hne : u ≠ w) {v : Fin n} (hh : c.corrupt v = false)
    (hdec : decided v = some w) :
    (⟨c.corrupt, published⟩ : ShareExposureState n (Nat × Block)).honestExposure (r, u) ≤ f ∧
    (⟨c.corrupt, published⟩ : ShareExposureState n (Nat × Block)).advShares (r, u) < 2 * f + 1 :=
  voteRule_exposure_lt_threshold ⟨c.corrupt, published⟩ decided s.votedAt f hc.corrupt_le hRule
    (replay_lockC2 hc h hDecide) r u w hne v hh hdec

/-- The computed decision is a quorum of precommits, so `State.decided` obeys the decision rule. -/
theorem decided_certified {s : State n Block} {v : Fin n} {b : Block}
    (h : s.decided c v = some b) : ∃ d, s.certified c d b = true := by
  obtain ⟨⟨d, b'⟩, hd, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨⟨R, i⟩, hm, hf⟩ := List.exists_of_findSome?_eq_some hd
  obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hf
  cases he
  refine ⟨i, (Option.any_eq_true _ _).mpr ⟨R, ?_, ?_⟩⟩
  · exact List.mk_mem_zipIdx_iff_getElem?.mp hm
  · have := List.find?_some hq
    exact this

/-! ### Four seats, one of them corrupt -/

/-- Four seats, of which seat 3 is corrupt, with quorums of three. -/
def four : Committee 4 := ⟨(· == 3), 3⟩

theorem four_sound : four.Sound 1 := ⟨by decide, by decide, by decide⟩

theorem four_lockC2 {rs : List (Round 4 Block)} {s : State 4 Block} (h : replay four rs = some s)
    (r : Nat) (u : Block) (hv : 1 < honestVotes four.corrupt s.votedAt r u) (v : Fin 4) (b : Block)
    (hh : four.corrupt v = false) (hdec : s.decided four v = some b) : b = u :=
  replay_lockC2 four_sound h (fun _ _ _ hd => decided_certified hd) r u hv v b hh hdec

theorem four_exposure_lt_threshold {rs : List (Round 4 Block)} {s : State 4 Block}
    (h : replay four rs = some s) (r : Nat) {u w : Block} (hne : u ≠ w)
    (hdec : s.decided four 0 = some w) :
    (s.rounds four).honestExposure (r, u) ≤ 1 ∧ (s.rounds four).advShares (r, u) < 3 :=
  replay_exposure_lt_threshold four_sound h (fun _ _ _ hd => decided_certified hd)
    (fun _ _ _ _ hp => hp) r hne (v := 0) rfl hdec

/-- Six rounds in which `false` has one honest precommit in each of three rounds and loses. -/
def six : List (Round 4 Bool) := [
  .propose false none     [0,1,3] [0],
  .propose true  none     [1,2,3] [],
  .propose false (some 0) [0,1,3] [1],
  .propose true  (some 1) [0,2,3] [],
  .propose false (some 2) [0,1,3] [2],
  .propose true  (some 3) [0,1,3] [0,1,3]]

/-- In round 5, the older certificate from round 1 cannot move validator 1's
round-2 lock. Removing the third prevote in round 0 also invalidates the replay. -/
#tooth tooth_replay_guards :
    replay four (six.take 5 ++ [.propose true (some 1) [0,1,3] [0,1,3]]) = none ∧
    replay four (.propose false none [0,1] [0] :: six.tail) = none := by
  exact ⟨rfl, rfl⟩

/-- Two honest precommits of `false` in round 0 shut out a decision of `true` in round 1, with or
without a certificate named for it: the guards refuse both traces. With one honest precommit per
round (`six`) the other block is decided. -/
#tooth tooth_two_locks_refuse_other_decision :
    replay four [.propose false none [0,1,3] [0,1], .propose true none [0,1,3] [0,1,3]] = none ∧
    replay four [.propose false none [0,1,3] [0,1], .propose true (some 0) [0,1,3] [0,1,3]] = none ∧
    (∃ s, replay four [.propose false none [0,1,3] [0,1],
        .propose false (some 0) [0,1,3] [0,1,3]] = some s ∧
      s.decision four = some (1, false)) := by
  exact ⟨rfl, rfl, _, rfl, rfl⟩

/-! ### Seven seats, two of them corrupt -/

/-- Seven seats, of which 5 and 6 are corrupt, with quorums of five. -/
def seven : Committee 7 := ⟨(5 ≤ ·), 5⟩

theorem seven_sound : seven.Sound 2 := ⟨by decide, by decide, by decide⟩

/-- Block 0 gathers two honest precommits in round 0 while both corrupt seats also vote for block 1
there. Block 1 has its certificate in round 1, and on it the locked seats 0 and 1 move and decide in
round 2. -/
def sevenRun : List (Round 7 (Fin 3)) := [
  ⟨[⟨0, 0, none⟩, ⟨1, 0, none⟩, ⟨2, 0, none⟩, ⟨5, 0, none⟩, ⟨6, 0, none⟩,
      ⟨3, 1, none⟩, ⟨4, 1, none⟩, ⟨5, 1, none⟩, ⟨6, 1, none⟩],
    [(0, 0), (1, 0), (5, 0), (6, 0), (5, 1), (6, 1)]⟩,
  .propose 1 none [2,3,4,5,6] [],
  .propose 1 (some 1) [0,1,2,3,4] [0,1,2,3,4]]

/-- The run passes the guards and decides block 1, with `f` honest shares and `2f` in all out for
block 0 in round 0: the bound of `replay_exposure_lt_threshold` is reached. With a third honest
precommit of block 0 in round 0, five prevotes for block 1 need a locked seat, and the guards refuse
round 1. They also refuse round 2 when it names round 0, where block 1 had four prevotes. -/
#tooth tooth_seven_seats :
    (∃ s, replay seven sevenRun = some s ∧ s.decision seven = some (2, 1) ∧
      (s.rounds seven).honestExposure (0, 0) = 2 ∧ (s.rounds seven).advShares (0, 0) = 4 ∧
      ∀ (r : Nat) (u : Fin 3), u ≠ 1 →
        (s.rounds seven).honestExposure (r, u) ≤ 2 ∧ (s.rounds seven).advShares (r, u) < 5) ∧
    replay seven [.propose 0 none [0,1,2,5,6] [0,1,2], .propose 1 none [2,3,4,5,6] []] = none ∧
    replay seven (sevenRun.take 2 ++ [.propose 1 (some 0) [0,1,2,3,4] [0,1,2,3,4]]) = none := by
  refine ⟨⟨⟨sevenRun⟩, rfl, rfl, by decide, by decide, ?_⟩, rfl, rfl⟩
  intro r u hu
  exact replay_exposure_lt_threshold (rs := sevenRun) (s := ⟨sevenRun⟩) seven_sound rfl
    (decided := State.decided ⟨sevenRun⟩ seven) (fun _ _ _ hd => decided_certified hd) (fun _ _ _ _ hp => hp) r hu (v := 0) rfl rfl

/-! ### Both bounds on the committee are needed -/

/-- **`n = 3f` is not enough**: three seats, seat 2 corrupt, quorums of `n - f = 2`. Seat 2 prevotes
for both blocks of round 0, so both have a quorum there. The two honest seats precommit
`false`, a quorum, and the certificate of the same round for `true` moves them to a quorum of
precommits for `true` in round 1. All three shares of `false` in round 0 are out. The same votes with a third honest seat, at `n = 3f + 1`, are refused. -/
#tooth tooth_three_f_breaks_lock :
    let c : Committee 3 := ⟨(· == 2), 2⟩
    let split : Round 3 Bool :=
      ⟨[⟨0, false, none⟩, ⟨2, false, none⟩, ⟨1, true, none⟩, ⟨2, true, none⟩],
        [(0, false), (1, false)]⟩
    countBadFin 3 c.corrupt = 1 ∧ 3 ≤ c.quorum + 1 ∧
    (∃ s, replay c [split, .propose true (some 0) [0,1,2] [0,1,2]] = some s ∧
      s.certified c 0 false = true ∧ s.certified c 1 true = true ∧
      1 < honestVotes c.corrupt s.votedAt 0 false ∧
      (s.rounds c).honestExposure (0, false) = 2 ∧ (s.rounds c).advShares (0, false) = 3) ∧
    replay four [⟨[⟨0, false, none⟩, ⟨1, false, none⟩, ⟨3, false, none⟩, ⟨2, true, none⟩,
        ⟨3, true, none⟩], [(0, false), (1, false)]⟩,
      .propose true (some 0) [0,1,3] [0,1,3]] = none := by
  exact ⟨by decide, by decide, ⟨_, rfl, rfl, rfl, by decide, by decide, by decide⟩, rfl⟩

/-- **A quorum of `2f + 1` is not enough when `n > 3f + 1`**: five seats, seat 4 corrupt, quorums of
three. Seats 0 and 1 lock `false`; seats 2 and 3 have no lock and with seat 4 decide `true`. All
three shares of `false` in round 0 are out. Quorums of `n - f = 4` refuse the run. -/
#tooth tooth_fixed_quorum_breaks_lock :
    let run : List (Round 5 Bool) :=
      [.propose false none [0,1,4] [0,1], .propose true none [2,3,4] [2,3,4]]
    let c : Committee 5 := ⟨(· == 4), 3⟩
    (∃ s, replay c run = some s ∧ s.decision c = some (1, true) ∧
      1 < honestVotes c.corrupt s.votedAt 0 false ∧
      (s.rounds c).honestExposure (0, false) = 2 ∧ (s.rounds c).advShares (0, false) = 3) ∧
    replay ⟨(· == 4), 4⟩ run = none := by
  exact ⟨⟨_, rfl, rfl, by decide, by decide, by decide⟩, rfl⟩

end VoteReplay

open VoteReplay in
/-- In the six rounds, all four shares of the losing block are out when a share serves in every
round, and fewer than three in any one round when shares are separate by round. -/
#tooth tooth_naturalRule_six_round_all_shares_leaked :
    ∃ s, replay four six = some s ∧ s.history.length = 6 ∧
      s.decision four = some (5, true) ∧ s.decided four 0 = some true ∧
      s.votedAt 0 0 false = true ∧ s.votedAt 1 2 false = true ∧ s.votedAt 2 4 false = true ∧
      (s.byBlock four).corruptCount = 1 ∧ (s.byBlock four).honestExposure false = 3 ∧
      (s.byBlock four).advShares false = 4 ∧
      (∀ k : Nat, k ≤ 4 → ¬ ((s.byBlock four).advShares false < k)) ∧
      (∀ r : Nat, (s.rounds four).honestExposure (r, false) ≤ 1 ∧
        (s.rounds four).advShares (r, false) < 3) := by
  have hfour : ((⟨six⟩ : State 4 Bool).byBlock four).advShares false = 4 := by decide
  refine ⟨⟨six⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, hfour, ?_, ?_⟩
  · intro k hk hlt
    omega
  · intro r
    exact four_exposure_lt_threshold (rs := six) rfl r (by decide) rfl

end Dsig.Prelude.OracleComp

#assert_std_axioms
  Dsig.Prelude.OracleComp.VoteReplay.replay_lock
  Dsig.Prelude.OracleComp.VoteReplay.replay_agreement
  Dsig.Prelude.OracleComp.VoteReplay.replay_lockC2
  Dsig.Prelude.OracleComp.VoteReplay.replay_exposure_lt_threshold
  Dsig.Prelude.OracleComp.VoteReplay.decided_certified
  Dsig.Prelude.OracleComp.VoteReplay.four_sound
  Dsig.Prelude.OracleComp.VoteReplay.four_lockC2
  Dsig.Prelude.OracleComp.VoteReplay.four_exposure_lt_threshold
  Dsig.Prelude.OracleComp.VoteReplay.tooth_replay_guards
  Dsig.Prelude.OracleComp.VoteReplay.tooth_two_locks_refuse_other_decision
  Dsig.Prelude.OracleComp.VoteReplay.seven_sound
  Dsig.Prelude.OracleComp.VoteReplay.tooth_seven_seats
  Dsig.Prelude.OracleComp.VoteReplay.tooth_three_f_breaks_lock
  Dsig.Prelude.OracleComp.VoteReplay.tooth_fixed_quorum_breaks_lock
  Dsig.Prelude.OracleComp.tooth_naturalRule_six_round_all_shares_leaked
