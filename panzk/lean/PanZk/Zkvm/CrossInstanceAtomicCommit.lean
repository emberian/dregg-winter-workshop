-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.Finality

/-!
# One step in instances that know nothing of each other

Alice's deed is in one instance and Bo's money in another. Each is moved under a key of the step and leaves it for the
other, or goes back, as a chain of arbiters says (Rust `solana_squared::atomic`). An arbiter is an instance: stakers
who certify statements (`Finality.Net`), and a book in the state of each, which has at most one record of the step.

**What an arbiter is heard to say** (`Word`): a line of certified statements from one that the parties agreed on, whose
books have no record up to some point and one record from there on.

* `disagreement_convicts`: two words of one arbiter with different outcomes convict more than a third of one table's
  stake, each staker by its own two signatures of two statements of one number. Nothing is assumed of who is on the
  rules, nor of the stakes, which may be all others' by then: the lines part under one table.
* `one_safe_arbiter_agrees`, `atomic`: with one safe arbiter in the chain no two accounts pay by different outcomes,
  whatever all the other instances do, and also where a conviction stands for an arbiter's word (`Answers`).
* `commit_was_locked`: an account that pays on a commit was shown everybody's.
* `ends`: an account ends as soon as every arbiter answers with one outcome. A fail needs nothing of the others.
* `price`: what a decision by `l` of `m` arbiters costs. The chain is `l = m`, `s = 1`.

**Nine ways to break one's word** (`Evidence`). `evidence_is_a_third`: each convicts more than a third of a table.
`evidence_never_frames`: and nobody on the rules. `every_break_is_a_case`: two states that arbiters' stakers certified,
with different outcomes of one step, always give one of them, also where the lines are no words.

Of the hashing, `Dict.one_value`: a root has one value at a path.

Not covered: that a statement's table is what the book says at the end of the term before (Rust `line::Walk::next`; here
`Net.table` is a function of the statement, which it is by `Dict.one_value` and `Finality.Digest.names_one`); the
signatures; that every arbiter answers. `price` is of decisions by quorums of arbiters and not of every protocol there may be: that
bound, for protocols as deterministic machines, is Theorem 11 of the atomic commit paper, in Isabelle.
-/

namespace PanZk.Zkvm.CrossInstanceAtomicCommit

open PanZk.Zkvm.Samasika.Finality
open PanZk.Zkvm.SolanaSquared.Book (Dg Comp Asked Broken block_inj)

set_option autoImplicit false

/-! ## The book -/

namespace Dict

/-- The root over `x`, by the nodes beside its path from the leaf up. `true`: the path comes from the right. -/
def root (H : Comp) : Dg → List (Bool × Dg) → Dg
  | x, [] => x
  | x, (r, s) :: up => root H (if r then H s x else H x s) up

/-- The blocks of `root` were asked. -/
def RootIn (H : Comp) (Q : Asked) : Dg → List (Bool × Dg) → Prop
  | _, [] => True
  | x, (r, s) :: up => (if r then Q s x else Q x s) ∧ RootIn H Q (if r then H s x else H x s) up

/-- **A root has one value at a path**, whoever made it, or a block collides. -/
theorem one_value {H : Comp} {Q : Asked} (nb : ¬ Broken H Q) : ∀ {p q : List (Bool × Dg)} {x y : Dg},
    p.map Prod.fst = q.map Prod.fst → RootIn H Q x p → RootIn H Q y q → root H x p = root H y q → x = y
  | [], [], _, _, _, _, _, e => e
  | [], _ :: _, _, _, d, _, _, _ => by simp at d
  | _ :: _, [], _, _, d, _, _, _ => by simp at d
  | (r, s) :: p, (r', s') :: q, x, y, d, hp, hq, e => by
    simp only [List.map_cons, List.cons.injEq] at d
    obtain ⟨rfl, d⟩ := d
    have := one_value nb d hp.2 hq.2 e
    cases r
    · exact (block_inj nb hp.1 hq.1 this).1
    · exact (block_inj nb hp.1 hq.1 this).2

end Dict

/-! ## Arbiters -/

inductive Outcome where
  | commit
  | fail
  deriving DecidableEq, Repr

/-- What an arbiter's book has of the step, and the slot in which it was written. -/
structure Record where
  outcome : Outcome
  slot : Nat
  deriving DecidableEq, Repr

variable {ι α : Type}

/-- An instance as an arbiter of the step. -/
structure Arbiter (ι α : Type) where
  net : Net ι α
  /-- The statement from which the parties take its word. -/
  base : Statement α
  /-- What the book has of the step in the state of a statement. -/
  book : Statement α → Option Record
  /-- The epoch of the table that certifies the statement after. -/
  term : Statement α → Nat
  /-- Whether a record may be written by the batch of the statement: on its side of the deadline, with a slot of the batch. -/
  inTime : Statement α → Record → Prop

/-- Every statement after the agreed one is certified, up to `h`. -/
def Arbiter.Line (A : Arbiter ι α) (h : Statement α) : Prop :=
  A.base <:+ h ∧ ∀ b g, b :: g <:+ h → A.base <:+ g → A.net.Certified (b :: g)

/-- **What the arbiter is heard to say** (Rust `line::Said`). -/
structure Arbiter.Word (A : Arbiter ι α) (h : Statement α) (r : Record) : Prop where
  line : A.Line h
  is : A.book h = some r
  kept : ∀ g, A.base <:+ g → g <:+ h → A.book g = none ∨ A.book g = some r

/-- **What a staker on the rules signs**: one statement a number, of a batch that it ran on the state before. Such a batch leaves
a record as it is, and writes one in its time. -/
structure Arbiter.OnRules (A : Arbiter ι α) (i : ι) : Prop where
  once : ∀ h h', A.net.signs i h → A.net.signs i h' → h.length = h'.length → h = h'
  keeps : ∀ b g r, A.net.signs i (b :: g) → A.book g = some r → A.book (b :: g) = some r
  timely : ∀ b g r, A.net.signs i (b :: g) → A.book g = none → A.book (b :: g) = some r → A.inTime (b :: g) r

/-- At most a third of each table's stake is off the rules. -/
def Arbiter.Safe (A : Arbiter ι α) : Prop :=
  ∃ off : ι → Bool, (∀ g, (A.net.table g).Third off) ∧ ∀ i, off i = false → A.OnRules i

variable {A : Arbiter ι α}

/-- Two lines neither of which goes on from the other part after the agreed statement: one table certified two statements of one
number. -/
theorem lines_part {h h' : Statement α} (l : A.Line h) (l' : A.Line h') (n₁ : ¬ h <:+ h') (n₂ : ¬ h' <:+ h) :
    ∃ b b' g, b ≠ b' ∧ b :: g <:+ h ∧ b' :: g <:+ h' ∧ A.base <:+ g := by
  obtain ⟨b, b', g, ne, s, s'⟩ := parted _ h h' rfl n₁ n₂
  refine ⟨b, b', g, ne, s, s', ?_⟩
  -- The line of `h'` has one statement of each number, so the agreed one is before the place where they part.
  have away : ¬ b :: g <:+ A.base := fun x => by
    have := List.suffix_of_suffix_length_le (x.trans l'.1) s' (by simp)
    exact ne (List.cons.inj (this.eq_of_length (by simp))).1
  rcases List.suffix_or_suffix_of_suffix l.1 s with x | x
  · rcases List.suffix_cons_iff.mp x with e | x
    · exact absurd (e ▸ List.suffix_refl _) away
    · exact x
  · exact absurd x away

/-- What `s` marks signed both. -/
theorem both_sign {b b' : List α} {g : Statement α} (c : A.net.Certified (b :: g)) (c' : A.net.Certified (b' :: g)) :
    ∃ s : ι → Bool, (∀ i ∈ (A.net.table g).voters, s i = true → A.net.signs i (b :: g) ∧ A.net.signs i (b' :: g)) ∧
      (A.net.table g).total < 3 * (A.net.table g).signed s := by
  obtain ⟨a, ha, qa⟩ := c
  obtain ⟨a', ha', qa'⟩ := c'
  refine ⟨fun i => a i && a' i, fun i hi hs => ?_, Table.quorums_share qa qa'⟩
  simp only [Bool.and_eq_true] at hs
  exact ⟨ha i hi hs.1, ha' i hi hs.2⟩

/-- Along one line a word has one record. -/
theorem words_part {h h' : Statement α} {r r' : Record} (w : A.Word h r) (w' : A.Word h' r') (ne : r ≠ r') :
    ¬ h <:+ h' ∧ ¬ h' <:+ h := by
  constructor <;> intro s
  · rcases w'.kept h w.line.1 s with e | e
    · exact absurd (w.is.symm.trans e) (by simp)
    · exact ne (Option.some.inj (w.is.symm.trans e))
  · rcases w.kept h' w'.line.1 s with e | e
    · exact absurd (w'.is.symm.trans e) (by simp)
    · exact ne (Option.some.inj (w'.is.symm.trans e)).symm

/-- **Two words with different outcomes convict more than a third of one table's stake**, each staker by two statements of one number:
what takes its bond on L1. -/
theorem disagreement_convicts {h h' : Statement α} {r r' : Record} (w : A.Word h r) (w' : A.Word h' r')
    (ne : r.outcome ≠ r'.outcome) :
    ∃ (g : Statement α) (s : ι → Bool), A.base <:+ g ∧ (∀ i ∈ (A.net.table g).voters, s i = true → A.net.Convicted i) ∧
      (A.net.table g).total < 3 * (A.net.table g).signed s := by
  obtain ⟨n₁, n₂⟩ := words_part w w' fun e => ne (e ▸ rfl)
  obtain ⟨b, b', g, nb, s, s', at_⟩ := lines_part w.line w'.line n₁ n₂
  obtain ⟨a, ha, big⟩ := both_sign (w.line.2 b g s at_) (w'.line.2 b' g s' at_)
  exact ⟨g, a, at_, fun i hi hs => ⟨b :: g, b' :: g, (ha i hi hs).1, (ha i hi hs).2, rfl, fun e => nb (List.cons.inj e).1⟩, big⟩

/-! ## Nine ways to break one's word -/

/-- The names are those of Rust `audit::AuditCase`. -/
inductive AuditCase where
  | twoHeads | nonCollinearChains | pastHandover | twoSuccessors
  | bothIncompatibleStatements | wrongHeightAgainstDeadline | missingRecordAtStatementDigest | recordLostAcrossEpoch | statementAgainstInheritedRecord
  deriving DecidableEq, Repr

/-- Two statements of one number, by whether each ends the term of the table that certified it. -/
def partedCase : Bool → Bool → AuditCase
  | true, true => .twoSuccessors
  | false, false => .nonCollinearChains
  | _, _ => .pastHandover

/-- A record that did not stay, by whether the other outcome is there and whether it is the term that showed it. -/
def alteredCase : Bool → Bool → AuditCase
  | true, true => .bothIncompatibleStatements
  | true, false => .statementAgainstInheritedRecord
  | false, true => .missingRecordAtStatementDigest
  | false, false => .recordLostAcrossEpoch

/-- Whether the statement `b :: g` leaves the next one to another table. -/
def Arbiter.ends (A : Arbiter ι α) (b : List α) (g : Statement α) : Bool := decide (A.term (b :: g) ≠ A.term g)

def contrary (r : Record) : Option Record → Bool
  | some r' => decide (r'.outcome ≠ r.outcome)
  | none => false

/-- **Evidence** (Rust `audit::Fault`), that those whom `s` marks in the table after `g` broke the arbiter's word. -/
inductive Arbiter.Evidence (A : Arbiter ι α) : AuditCase → Statement α → (ι → Bool) → Prop where
  /-- Two statements of one number that one table certified, after different ones. -/
  | heads {b b' : List α} {g g' : Statement α} {a a' : ι → Bool} (ne : g ≠ g') (len : g.length = g'.length) (one : A.net.table g = A.net.table g')
      (ha : ∀ i ∈ (A.net.table g).voters, a i = true → A.net.signs i (b :: g)) (qa : (A.net.table g).Quorum a)
      (ha' : ∀ i ∈ (A.net.table g).voters, a' i = true → A.net.signs i (b' :: g')) (qa' : (A.net.table g).Quorum a') :
      A.Evidence .twoHeads g fun i => a i && a' i
  /-- Two after one. -/
  | twice {b b' : List α} {g : Statement α} {a a' : ι → Bool} (ne : b ≠ b')
      (ha : ∀ i ∈ (A.net.table g).voters, a i = true → A.net.signs i (b :: g)) (qa : (A.net.table g).Quorum a)
      (ha' : ∀ i ∈ (A.net.table g).voters, a' i = true → A.net.signs i (b' :: g)) (qa' : (A.net.table g).Quorum a') :
      A.Evidence (partedCase (A.ends b g) (A.ends b' g)) g fun i => a i && a' i
  /-- A record of the book, which statement `c :: k` already had, is not there as it was after one statement more. -/
  | altered {b c : List α} {g k : Statement α} {r : Record} {a : ι → Bool} (early : c :: k <:+ g) (had : A.book (c :: k) = some r)
      (was : A.book g = some r) (now : A.book (b :: g) ≠ some r)
      (ha : ∀ i ∈ (A.net.table g).voters, a i = true → A.net.signs i (b :: g)) (qa : (A.net.table g).Quorum a) :
      A.Evidence (alteredCase (contrary r (A.book (b :: g))) (decide (A.term k = A.term g))) g a
  /-- A record written out of its time. -/
  | late {b : List α} {g : Statement α} {r : Record} {a : ι → Bool} (free : A.book g = none) (is : A.book (b :: g) = some r) (out : ¬ A.inTime (b :: g) r)
      (ha : ∀ i ∈ (A.net.table g).voters, a i = true → A.net.signs i (b :: g)) (qa : (A.net.table g).Quorum a) :
      A.Evidence .wrongHeightAgainstDeadline g a

/-- **Each convicts more than a third of a table's stake.** -/
theorem evidence_is_a_third {c : AuditCase} {g : Statement α} {s : ι → Bool} (e : A.Evidence c g s) :
    (A.net.table g).total < 3 * (A.net.table g).signed s := by
  cases e with
  | heads _ _ _ _ qa _ qa' => exact Table.quorums_share qa qa'
  | twice _ _ qa _ qa' => exact Table.quorums_share qa qa'
  | altered _ _ _ _ _ qa => unfold Table.Quorum at qa; omega
  | late _ _ _ _ qa => unfold Table.Quorum at qa; omega

/-- **And nobody on the rules**, whatever all the others did. -/
theorem evidence_never_frames {c : AuditCase} {g : Statement α} {s : ι → Bool} (e : A.Evidence c g s) {i : ι}
    (hi : i ∈ (A.net.table g).voters) (hs : s i = true) : ¬ A.OnRules i := fun on => by
  cases e with
  | heads ne len _ ha _ ha' _ =>
    simp only [Bool.and_eq_true] at hs
    exact ne (List.cons.inj (on.once _ _ (ha i hi hs.1) (ha' i hi hs.2) (by simp [len]))).2
  | twice ne ha _ ha' _ =>
    simp only [Bool.and_eq_true] at hs
    exact ne (List.cons.inj (on.once _ _ (ha i hi hs.1) (ha' i hi hs.2) (by simp))).1
  | altered _ _ was now ha _ => exact now (on.keeps _ _ _ (ha i hi hs) was)
  | late free is out ha _ => exact out (on.timely _ _ _ (ha i hi hs) free is)

/-- So a safe arbiter is never convicted. -/
theorem safe_never_convicted (safe : A.Safe) {c : AuditCase} {g : Statement α} {s : ι → Bool} : ¬ A.Evidence c g s := fun e => by
  obtain ⟨off, third, on⟩ := safe
  have le : (A.net.table g).signed s ≤ (A.net.table g).signed off := weight_mono _ fun i hi hs =>
    Classical.byContradiction fun o => evidence_never_frames e hi hs (on i (by simpa using o))
  have := third g
  have := evidence_is_a_third e
  unfold Table.Third at *
  omega

/-- A record that was there and is another one later was altered by some one statement. -/
theorem altered_somewhere {h : Statement α} {r : Record} (was : A.book h = some r) : ∀ {h' : Statement α}, h <:+ h' → A.book h' ≠ some r →
    ∃ b g, h <:+ g ∧ b :: g <:+ h' ∧ A.book g = some r ∧ A.book (b :: g) ≠ some r
  | [], s, now => by
    rw [List.eq_nil_of_suffix_nil s] at was
    exact absurd was now
  | b :: t, s, now => by
    rcases List.suffix_cons_iff.mp s with e | s
    · exact absurd (e ▸ was) now
    · by_cases ht : A.book t = some r
      · exact ⟨b, t, s, List.suffix_refl _, ht, now⟩
      · obtain ⟨c, g, s₁, s₂, x⟩ := altered_somewhere was s ht
        exact ⟨c, g, s₁, List.suffix_cons_iff.mpr (.inr s₂), x⟩

/-- **Two certified states with different records of the step are always one of the cases**, by the stakes of a table on one of the lines. Before the agreed
statement there is no record: the step names it. -/
theorem every_break_is_a_case {h h' : Statement α} {r r' : Record} (l : A.Line h) (l' : A.Line h') (is : A.book h = some r) (is' : A.book h' = some r')
    (ne : r ≠ r') (fresh : A.book A.base = none) : ∃ c g s, A.base <:+ g ∧ A.Evidence c g s := by
  -- One line, with the older record first.
  have along : ∀ {h h' : Statement α} {r r' : Record}, A.Line h → A.Line h' → A.book h = some r → A.book h' = some r' → r ≠ r' → h <:+ h' →
      ∃ c g s, A.base <:+ g ∧ A.Evidence c g s := fun {h h' r r'} l l' is is' ne s => by
    obtain ⟨b, g, s₁, s₂, was, now⟩ := altered_somewhere is s (by rw [is']; exact fun e => ne (Option.some.inj e).symm)
    cases h with
    | nil =>
      have := List.eq_nil_of_suffix_nil l.1
      rw [this] at fresh
      exact absurd (is.symm.trans fresh) (by simp)
    | cons c k =>
      have at_ := l.1.trans s₁
      obtain ⟨a, ha, qa⟩ := l'.2 b g s₂ at_
      exact ⟨_, g, a, at_, .altered s₁ is was now ha qa⟩
  by_cases n₁ : h <:+ h'
  · exact along l l' is is' ne n₁
  by_cases n₂ : h' <:+ h
  · exact along l' l is' is (Ne.symm ne) n₂
  obtain ⟨b, b', g, nb, s, s', at_⟩ := lines_part l l' n₁ n₂
  obtain ⟨a, ha, qa⟩ := l.2 b g s at_
  obtain ⟨a', ha', qa'⟩ := l'.2 b' g s' at_
  exact ⟨_, g, _, at_, .twice nb ha qa ha' qa'⟩

/-! ## The chain -/

/-- What stands for an arbiter's outcome `o`: its word, or, where the parties agreed so (`passes`), that it is convicted. -/
def Arbiter.Answers (A : Arbiter ι α) (passes : Prop) (o : Outcome) : Prop :=
  (∃ h r, A.Word h r ∧ r.outcome = o) ∨ (passes ∧ ∃ c g s, A.Evidence c g s)

/-- A safe arbiter answers with one outcome. -/
theorem safe_answers_once (safe : A.Safe) {passes : Prop} {o o' : Outcome} (x : A.Answers passes o) (y : A.Answers passes o') : o = o' := by
  rcases x with ⟨h, r, w, rfl⟩ | ⟨_, _, _, _, e⟩
  · rcases y with ⟨h', r', w', rfl⟩ | ⟨_, _, _, _, e⟩
    · refine Classical.byContradiction fun ne => ?_
      obtain ⟨off, third, on⟩ := safe
      obtain ⟨g, s, _, conv, big⟩ := disagreement_convicts w w' ne
      have le : (A.net.table g).signed s ≤ (A.net.table g).signed off := weight_mono _ fun i hi hs =>
        Classical.byContradiction fun o => by
          obtain ⟨k, k', a, a', len, n⟩ := conv i hi hs
          exact n ((on i (by simpa using o)).once k k' a a' len)
      have := third g
      unfold Table.Third at this
      omega
    · exact absurd e (safe_never_convicted safe)
  · exact absurd e (safe_never_convicted safe)

/-- **One safe arbiter is enough**: whoever has an answer of every arbiter has the same outcome. Of the others nothing is assumed. -/
theorem one_safe_arbiter_agrees {m : Nat} {arb : Fin m → Arbiter ι α} {j : Fin m} (safe : (arb j).Safe) {passes : Prop} {o o' : Outcome}
    (x : ∀ i, (arb i).Answers passes o) (y : ∀ i, (arb i).Answers passes o') : o = o' :=
  safe_answers_once safe (x j) (y j)

/-- What a party gives, under the step's key. -/
inductive Lane where
  | locked
  | confirmed
  | paid (o : Outcome)
  deriving DecidableEq, Repr

/-- **What such an account does** (Rust `LaneLeg::check`). `all`: every party's account was shown to be there. -/
inductive LaneMove {m : Nat} (arb : Fin m → Arbiter ι α) (passes all : Prop) : Lane → Lane → Prop where
  | confirm (h : all) : LaneMove arb passes all .locked .confirmed
  | commit (h : ∀ i, (arb i).Answers passes .commit) : LaneMove arb passes all .confirmed (.paid .commit)
  | back {l : Lane} (n : ∀ o, l ≠ .paid o) (h : ∀ i, (arb i).Answers passes .fail) : LaneMove arb passes all l (.paid .fail)

/-- From when it was locked. -/
inductive LaneRun {m : Nat} (arb : Fin m → Arbiter ι α) (passes all : Prop) : Lane → Prop where
  | start : LaneRun arb passes all .locked
  | step {l l' : Lane} (h : LaneRun arb passes all l) (s : LaneMove arb passes all l l') : LaneRun arb passes all l'

section Lanes

variable {m : Nat} {arb : Fin m → Arbiter ι α} {passes all all' : Prop}

theorem LaneRun.answered {l : Lane} (h : LaneRun arb passes all l) :
    (∀ o, l = .paid o → (∀ i, (arb i).Answers passes o) ∧ (o = .commit → all)) ∧ (l = .confirmed → all) := by
  induction h with
  | start => exact ⟨fun _ e => Lane.noConfusion e, fun e => Lane.noConfusion e⟩
  | step _ s ih =>
    cases s with
    | confirm h => exact ⟨fun _ e => Lane.noConfusion e, fun _ => h⟩
    | commit h => exact ⟨fun o e => by cases e; exact ⟨h, fun _ => ih.2 rfl⟩, fun e => Lane.noConfusion e⟩
    | back _ h => exact ⟨fun o e => by cases e; exact ⟨h, fun e => Outcome.noConfusion e⟩, fun e => Lane.noConfusion e⟩

/-- **All or none.** Two accounts of a step that paid did it by one outcome, if one arbiter is safe. -/
theorem atomic {j : Fin m} (safe : (arb j).Safe) {o o' : Outcome} (x : LaneRun arb passes all (.paid o))
    (y : LaneRun arb passes all' (.paid o')) : o = o' :=
  one_safe_arbiter_agrees safe (x.answered.1 o rfl).1 (y.answered.1 o' rfl).1

/-- An account that paid on a commit was shown everybody's, with no arbiter safe. -/
theorem commit_was_locked (x : LaneRun arb passes all (.paid .commit)) : all := (x.answered.1 _ rfl).2 rfl

/-- **Nothing stays locked once every arbiter answers alike.** On a commit everybody's is there to be shown, and an account that is not confirmed is confirmed first. -/
theorem ends {l : Lane} (n : ∀ o, l ≠ .paid o) (h : LaneRun arb passes all l) {o : Outcome} (a : ∀ i, (arb i).Answers passes o)
    (there : o = .commit → all) : LaneRun arb passes all (.paid o) := by
  cases o with
  | fail => exact .step h (.back n a)
  | commit =>
    cases l with
    | locked => exact .step (.step h (.confirm (there rfl))) (.commit a)
    | confirmed => exact .step h (.commit a)
    | paid o => exact absurd rfl (n o)

end Lanes

/-! ## The price -/

/-- How many of `m` arbiters `p` marks. -/
def count (m : Nat) (p : Nat → Bool) : Nat := weight (fun _ => 1) (List.range m) p

theorem count_below (m l : Nat) : count m (fun i => decide (i < l)) = min l m := by
  induction m with
  | zero => simp [count, weight]
  | succ m ih =>
    have : count (m + 1) (fun i => decide (i < l)) = count m (fun i => decide (i < l)) + if m < l then 1 else 0 := by
      unfold count weight
      rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
      by_cases h : m < l <;> simp [h]
    rw [this, ih]
    split <;> omega

theorem count_all (m : Nat) : count m (fun _ => true) = m := by
  have e := count_below m m
  rw [Nat.min_self] at e
  exact (weight_congr _ fun i hi => by simp [List.mem_range.mp hi]).trans e

theorem count_between (m : Nat) {a b : Nat} (h : a ≤ b) : count m (fun i => decide (a ≤ i) && decide (i < b)) = min b m - min a m := by
  have d := weight_disjoint (fun _ => 1) (List.range m) (a := fun i => decide (i < a)) (b := fun i => decide (a ≤ i) && decide (i < b)) fun i _ hi => by
    simp only [decide_eq_true_eq] at hi
    simp; omega
  have e : (fun i => decide (i < a) || (decide (a ≤ i) && decide (i < b))) = fun i : Nat => decide (i < b) := by
    funext i
    by_cases h₁ : i < a <;> by_cases h₂ : i < b <;> simp [h₁, h₂] <;> omega
  have x := count_below m a
  have y := count_below m b
  unfold count at *
  rw [e, x, y] at d
  omega

/-- **What it costs to need only `l` of `m` arbiters.** Any `l` answers decide. Then two decisions share a safe arbiter whichever `m - s` are not safe, exactly when
`2 (m - l) + 1 ≤ s`. -/
theorem price {m l s : Nat} (hl : l ≤ m) (hs : s ≤ m) :
    (∀ a b off : Nat → Bool, l ≤ count m a → l ≤ count m b → count m off ≤ m - s → ∃ i, i < m ∧ a i = true ∧ b i = true ∧ off i = false) ↔
      2 * (m - l) + 1 ≤ s := by
  constructor
  · intro all
    refine Classical.byContradiction fun few => ?_
    -- The first `l` decide, and the last `l`, and those in both are the ones that are not safe.
    have low : count m (fun i => decide (i < l)) = l := by rw [count_below]; omega
    have high : count m (fun i => decide (m - l ≤ i) && decide (i < m)) = l := by rw [count_between m (by omega)]; omega
    have mid : count m (fun i => decide (m - l ≤ i) && decide (i < max l (m - l))) ≤ m - s := by rw [count_between m (by omega)]; omega
    obtain ⟨i, _, h₁, h₂, h₃⟩ := all _ _ _ (Nat.le_of_eq low.symm) (Nat.le_of_eq high.symm) mid
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h₁ h₂ h₃
    omega
  · intro enough a b off ha hb ho
    have u := weight_and_or (fun _ => 1) (List.range m) a b
    have v := weight_le_all (fun _ => 1) (List.range m) fun i => a i || b i
    have w := weight_split (fun _ => 1) (List.range m) (fun i => a i && b i) off
    have t := count_all m
    unfold count at *
    obtain ⟨i, hi, x⟩ := exists_of_weight_pos (stake := fun _ => 1) (l := List.range m) (s := fun i => (a i && b i) && !off i) (by omega)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at x
    exact ⟨i, List.mem_range.mp hi, x.1.1, x.1.2, x.2⟩

/-- So more than half have to answer, whatever is assumed of their safety. -/
theorem price_is_a_majority {m l s : Nat} (hs : s ≤ m) (h : 2 * (m - l) + 1 ≤ s) : m < 2 * l := by omega

/-- The chain asks all and needs one, and no fewer answers do with one. -/
theorem chain_is_the_end {m l : Nat} (hl : l ≤ m) : 2 * (m - l) + 1 ≤ 1 ↔ l = m := by omega

/-! ## A chain that is there -/

namespace Toy

/-- Four stakers of equal stake, of whom the last is off the rules, and a book in which the second block writes a commit. -/
def arb : Arbiter Nat Nat where
  net := { table := fun _ => toyTable, signs := fun i h => (i ≠ 3 ∧ h <:+ [[2, 1], [1]]) ∨ (i = 3 ∧ h.length = 2) }
  base := [[1]]
  book h := if h.length ≤ 1 then none else some ⟨.commit, 5⟩
  term _ := 0
  inTime _ r := r.slot < 10

theorem safe : arb.Safe := by
  refine ⟨toyOff, fun _ => by change toyTable.Third toyOff; decide, fun i oi => ?_⟩
  have n : i ≠ 3 := by simpa [toyOff] using oi
  have on : ∀ {h}, arb.net.signs i h → h <:+ [[2, 1], [1]] := fun s => by
    rcases s with ⟨_, s⟩ | ⟨e, _⟩
    · exact s
    · exact absurd e n
  refine ⟨fun h h' s s' e => ?_, fun b g r _ was => ?_, fun b g r _ _ is => ?_⟩
  · exact (List.suffix_of_suffix_length_le (on s) (on s') (by omega)).eq_of_length e
  · simp only [arb] at was ⊢
    split at was
    · exact absurd was (by simp)
    · rename_i h
      rw [ite_eq_right (by simp only [List.length_cons]; omega)]
      exact was
  · simp only [arb] at is ⊢
    split at is
    · exact absurd is (by simp)
    · cases is; decide

/-- The hypotheses are met: a safe arbiter with a word, and an account that pays by it. -/
theorem a_step_is_done : LaneRun (fun _ : Fin 1 => arb) False True (.paid .commit) := by
  have word : arb.Word [[2, 1], [1]] ⟨.commit, 5⟩ := by
    refine ⟨⟨⟨[[2, 1]], rfl⟩, fun b g s at_ => ?_⟩, by simp [arb], fun g _ _ => ?_⟩
    · have len := s.length_le
      have low := at_.length_le
      simp only [arb, List.length_cons, List.length_nil] at len low
      have e : b :: g = [[2, 1], [1]] := s.eq_of_length (by simp only [List.length_cons, List.length_nil]; omega)
      rw [e]
      exact ⟨fun i => !toyOff i, fun i _ hi => .inl ⟨by simpa [toyOff] using hi, List.suffix_refl _⟩, by change toyTable.Quorum _; decide⟩
    · by_cases h : g.length ≤ 1
      · exact .inl (by simp [arb, h])
      · exact .inr (by simp [arb, h])
  exact ends (fun _ e => Lane.noConfusion e) .start (fun _ => .inl ⟨_, _, word, rfl⟩) fun _ => trivial

end Toy

#assert_std_axioms Dict.one_value lines_part disagreement_convicts evidence_is_a_third evidence_never_frames safe_never_convicted every_break_is_a_case
  one_safe_arbiter_agrees atomic commit_was_locked ends price price_is_a_majority chain_is_the_end Toy.safe Toy.a_step_is_done

end PanZk.Zkvm.CrossInstanceAtomicCommit
