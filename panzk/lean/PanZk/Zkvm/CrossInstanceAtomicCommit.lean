-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ArbiterPanel
import Dsig.Tooth

/-!
# One step in instances that know nothing of each other

Alice's deed is in one instance and Bo's money in another. Each is moved under a key of the step and leaves it for the
other, or goes back, as a panel of arbiters says (Rust `solana_squared::atomic`). An arbiter is an instance: stakers
who certify statements (`Finality.Net`), and a book in the state of each, which has at most one record at each place of the step, written by the law of
`ArbiterPanel`.

**What an arbiter is heard to say** (`Word`): a line of certified statements from one that the parties agreed on, whose
books have no record at the place up to some point and one record from there on.

* `disagreement_convicts`: two words of one arbiter with different entries at one place convict more than a third of one table's
  stake, each staker by its own two signatures of two statements of one number. Nothing is assumed of who is on the
  rules, nor of the stakes, which may be all others' by then: the lines part under one table.
* `Arbiter.Sound`: what an arbiter has to be, which one with at most a third of every table off the rules is (`Arbiter.Safe.sound`). `safe_is_honest`: all that such an arbiter is heard to say is of one book, written by the law.
* `one_safe_panel_agrees`, `atomic`: with `2 (m - l) + 1` safe arbiters among `m` no two accounts pay by different outcomes,
  whatever all the other instances do, and also where a conviction stands for an arbiter's word (`Answers`). `one_safe_arbiter_agrees` is the case `l = m`: one is enough.
* `commit_was_locked`: an account that pays on a commit was shown everybody's.
* `ends`: every maximal account history ends in payment once `l` arbiters decide. There are at most two moves after locking. A fail needs nothing of the others. That they always can decide is `ArbiterPanel.panel_never_deadlocks`.

**Nine ways to break one's word** (`Evidence`). `evidence_is_a_third`: each convicts more than a third of a table.
`evidence_never_frames`: and nobody on the rules. `every_break_is_a_case`: two states that arbiters' stakers certified,
with different records at one place, always give one of them, also where the lines are no words.

Of the hashing, `Dict.one_value`: a root has one value at a path.

Not covered: that a statement's table is what the book says at the end of the term before (Rust `line::Walk::next`; here
`Net.table` is a function of the statement, which it is by `Dict.one_value` and `Finality.Digest.names_one`); the
signatures. `ArbiterPanel.price` is of decisions by quorums of arbiters and not of every protocol there may be: that
bound, for protocols as deterministic machines, is Theorem 11 of the atomic commit paper, in Isabelle.
-/

namespace PanZk.Zkvm.CrossInstanceAtomicCommit

open PanZk.Zkvm.Samasika.Finality
open PanZk.Zkvm.ArbiterPanel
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

/-- Entries that the law allows, one after another. A batch may have several. -/
inductive Writes (law : Book → Record → Place → Prop) : Book → Book → Prop where
  | refl (own : Book) : Writes law own own
  | next {own own' : Book} {p : Place} {r : Record} (a : Writes law own own') (free : own' p = none) (ok : law own' r p) : Writes law own (own'.set p r)

theorem Writes.trans {law : Book → Record → Place → Prop} {a b c : Book} (x : Writes law a b) (y : Writes law b c) : Writes law a c := by
  induction y with
  | refl => exact x
  | next _ f o ih => exact .next ih f o

theorem Writes.keeps {law : Book → Record → Place → Prop} {a b : Book} (x : Writes law a b) {p : Place} {r : Record} (h : a p = some r) : b p = some r := by
  induction x with
  | refl => exact h
  | next _ f _ ih => exact Book.set_keeps f ih

variable {ι α : Type}

/-- An instance as an arbiter of the step. -/
structure Arbiter (ι α : Type) where
  net : Net ι α
  /-- The statement from which the parties take its word. -/
  base : Statement α
  /-- What the book has of the step in the state of a statement. -/
  book : Statement α → Book
  /-- What a staker on the rules checks before an entry is made. -/
  law : Book → Record → Place → Prop
  /-- The epoch of the table that certifies the statement after. -/
  term : Statement α → Nat
  /-- Whether a record may be written by the batch of the statement: on its side of the deadline, with a slot of the batch. -/
  inTime : Statement α → Place → Record → Prop

/-- Every statement after the agreed one is certified, up to `h`. -/
def Arbiter.Line (A : Arbiter ι α) (h : Statement α) : Prop :=
  A.base <:+ h ∧ ∀ b g, b :: g <:+ h → A.base <:+ g → A.net.Certified (b :: g)

/-- **What the arbiter is heard to say** (Rust `line::Said`). -/
structure Arbiter.Word (A : Arbiter ι α) (h : Statement α) (p : Place) (r : Record) : Prop where
  line : A.Line h
  is : A.book h p = some r
  kept : ∀ g, A.base <:+ g → g <:+ h → A.book g p = none ∨ A.book g p = some r

/-- **What a staker on the rules signs**: one statement a number, of a batch that it ran on the state before. Such a batch
writes in the book by the law, and each entry in its time. -/
structure Arbiter.OnRules (A : Arbiter ι α) (i : ι) : Prop where
  once : ∀ h h', A.net.signs i h → A.net.signs i h' → h.length = h'.length → h = h'
  writes : ∀ b g, A.net.signs i (b :: g) → Writes A.law (A.book g) (A.book (b :: g))
  timely : ∀ b g p r, A.net.signs i (b :: g) → A.book g p = none → A.book (b :: g) p = some r → A.inTime (b :: g) p r

/-- At most a third of each table's stake is off the rules, whenever it signs. An instance whose stakers lose their keys when their term is over needs less (`ClosedEpochCrossRoot`). -/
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
theorem words_part {h h' : Statement α} {p : Place} {r r' : Record} (w : A.Word h p r) (w' : A.Word h' p r') (ne : r ≠ r') :
    ¬ h <:+ h' ∧ ¬ h' <:+ h := by
  constructor <;> intro s
  · rcases w'.kept h w.line.1 s with e | e
    · exact absurd (w.is.symm.trans e) (by simp)
    · exact ne (Option.some.inj (w.is.symm.trans e))
  · rcases w.kept h' w'.line.1 s with e | e
    · exact absurd (w'.is.symm.trans e) (by simp)
    · exact ne (Option.some.inj (w'.is.symm.trans e)).symm

/-- **Two words with different entries at one place convict more than a third of one table's stake**, each staker by two statements of one number:
what takes its bond on L1. -/
theorem disagreement_convicts {h h' : Statement α} {p : Place} {r r' : Record} (w : A.Word h p r) (w' : A.Word h' p r')
    (ne : r.entry ≠ r'.entry) :
    ∃ (g : Statement α) (s : ι → Bool), A.base <:+ g ∧ (∀ i ∈ (A.net.table g).voters, s i = true → A.net.Convicted i) ∧
      (A.net.table g).total < 3 * (A.net.table g).signed s := by
  obtain ⟨n₁, n₂⟩ := words_part w w' fun e => ne (e ▸ rfl)
  obtain ⟨b, b', g, nb, s, s', at_⟩ := lines_part w.line w'.line n₁ n₂
  obtain ⟨a, ha, big⟩ := both_sign (w.line.2 b g s at_) (w'.line.2 b' g s' at_)
  exact ⟨g, a, at_, fun i hi hs => ⟨b :: g, b' :: g, (ha i hi hs).1, (ha i hi hs).2, rfl, fun e => nb (List.cons.inj e).1⟩, big⟩

/-- **Two lines on which an arbiter went two ways convict as many**, whatever is shown of its book in them. -/
theorem forks_convict {h h' : Statement α} (l : A.Line h) (l' : A.Line h') (n₁ : ¬ h <:+ h') (n₂ : ¬ h' <:+ h) :
    ∃ (g : Statement α) (s : ι → Bool), A.base <:+ g ∧ (∀ i ∈ (A.net.table g).voters, s i = true → A.net.Convicted i) ∧
      (A.net.table g).total < 3 * (A.net.table g).signed s := by
  obtain ⟨b, b', g, nb, s, s', at_⟩ := lines_part l l' n₁ n₂
  obtain ⟨a, ha, big⟩ := both_sign (l.2 b g s at_) (l'.2 b' g s' at_)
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

/-- A record that did not stay, by whether another entry is there and whether it is the term that showed it. -/
def alteredCase : Bool → Bool → AuditCase
  | true, true => .bothIncompatibleStatements
  | true, false => .statementAgainstInheritedRecord
  | false, true => .missingRecordAtStatementDigest
  | false, false => .recordLostAcrossEpoch

/-- Whether the statement `b :: g` leaves the next one to another table. -/
def Arbiter.ends (A : Arbiter ι α) (b : List α) (g : Statement α) : Bool := decide (A.term (b :: g) ≠ A.term g)

def contrary (r : Record) : Option Record → Bool
  | some r' => decide (r'.entry ≠ r.entry)
  | none => false

/-- **Evidence** (Rust `audit::Fault`), that those whom `s` marks in the table after `g` broke the arbiter's word. -/
inductive Arbiter.Evidence (A : Arbiter ι α) : AuditCase → Statement α → (ι → Bool) → Prop where
  /-- Two statements of one number that one table certified, after different ones. -/
  | heads {b b' : List α} {g g' : Statement α} {a a' : ι → Bool} (ne : g ≠ g') (len : g.length = g'.length) (term : A.term g' = A.term g)
      (ha : ∀ i ∈ (A.net.table g).voters, a i = true → A.net.signs i (b :: g)) (qa : (A.net.table g).Quorum a)
      (ha' : ∀ i ∈ (A.net.table g).voters, a' i = true → A.net.signs i (b' :: g')) (qa' : (A.net.table g).Quorum a') :
      A.Evidence .twoHeads g fun i => a i && a' i
  /-- Two after one. -/
  | twice {b b' : List α} {g : Statement α} {a a' : ι → Bool} (ne : b ≠ b')
      (ha : ∀ i ∈ (A.net.table g).voters, a i = true → A.net.signs i (b :: g)) (qa : (A.net.table g).Quorum a)
      (ha' : ∀ i ∈ (A.net.table g).voters, a' i = true → A.net.signs i (b' :: g)) (qa' : (A.net.table g).Quorum a') :
      A.Evidence (partedCase (A.ends b g) (A.ends b' g)) g fun i => a i && a' i
  /-- A record of the book, which statement `c :: k` already had, is not there as it was after one statement more. -/
  | altered {b c : List α} {g k : Statement α} {p : Place} {r : Record} {a : ι → Bool} (early : c :: k <:+ g) (had : A.book (c :: k) p = some r)
      (was : A.book g p = some r) (now : A.book (b :: g) p ≠ some r)
      (ha : ∀ i ∈ (A.net.table g).voters, a i = true → A.net.signs i (b :: g)) (qa : (A.net.table g).Quorum a) :
      A.Evidence (alteredCase (contrary r (A.book (b :: g) p)) (decide (A.term k = A.term g))) g a
  /-- A record written out of its time. -/
  | late {b : List α} {g : Statement α} {p : Place} {r : Record} {a : ι → Bool} (free : A.book g p = none) (is : A.book (b :: g) p = some r) (out : ¬ A.inTime (b :: g) p r)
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
  | altered _ _ was now ha _ => exact now ((on.writes _ _ (ha i hi hs)).keeps was)
  | late free is out ha _ => exact out (on.timely _ _ _ _ (ha i hi hs) free is)

theorem Arbiter.Line.of_suffix {h g : Statement α} (l : A.Line h) (at_ : A.base <:+ g) (s : g <:+ h) : A.Line g :=
  ⟨at_, fun b k x y => l.2 b k (x.trans s) y⟩

/-- A quorum of the table after `g` signed `x`, a statement of that table's term. -/
def Arbiter.ByTable (A : Arbiter ι α) (g x : Statement α) : Prop := ∃ b k a, x = b :: k ∧ A.term k = A.term g ∧
  (∀ i ∈ (A.net.table g).voters, a i = true → A.net.signs i x) ∧ (A.net.table g).Quorum a

/-- Each statement of a certified line is certified by the table before it. -/
theorem Arbiter.Line.byTable {h : Statement α} (l : A.Line h) {b : List α} {g : Statement α} (s : b :: g <:+ h) (at_ : A.base <:+ g) : A.ByTable g (b :: g) := by
  obtain ⟨a, ha, qa⟩ := l.2 b g s at_
  exact ⟨b, g, a, rfl, rfl, ha, qa⟩

/-- **What an arbiter has to be for its word to count.** What a table that is reached from the agreed statement certifies, whenever it signs, is one statement a number, by batches
that write by the law and in time. -/
structure Arbiter.Sound (A : Arbiter ι α) : Prop where
  one : ∀ g, A.Line g → ∀ x y, A.ByTable g x → A.ByTable g y → x.length = y.length → x = y
  writes : ∀ g, A.Line g → ∀ b k, A.ByTable g (b :: k) → Writes A.law (A.book k) (A.book (b :: k))
  timely : ∀ g, A.Line g → ∀ b k p r, A.ByTable g (b :: k) → A.book k p = none → A.book (b :: k) p = some r → A.inTime (b :: k) p r

theorem Arbiter.Safe.sound (safe : A.Safe) : A.Sound := by
  obtain ⟨off, third, on⟩ := safe
  have some_ : ∀ {g b k}, A.ByTable g (b :: k) → ∃ i, off i = false ∧ A.net.signs i (b :: k) := fun {g b k} ⟨_, _, a, _, _, ha, qa⟩ => by
    obtain ⟨i, hi, ai, oi⟩ := (A.net.table g).quorum_has (third g).twoThirds qa
    exact ⟨i, oi, ha i hi ai⟩
  refine ⟨fun g _ x y ⟨_, _, a, _, _, ha, qa⟩ ⟨_, _, a', _, _, ha', qa'⟩ len => ?_, fun g _ b k h => ?_, fun g _ b k p r h => ?_⟩
  · obtain ⟨i, hi, x₁, x₂, oi⟩ := (A.net.table g).quorums_share_ruled (third g) qa qa'
    exact (on i oi).once _ _ (ha i hi x₁) (ha' i hi x₂) len
  · obtain ⟨i, oi, si⟩ := some_ h
    exact (on i oi).writes b k si
  · obtain ⟨i, oi, si⟩ := some_ h
    exact (on i oi).timely b k p r si

/-- **A sound arbiter is never convicted** by a table that is reached from the agreed statement. -/
theorem sound_never_convicted (sound : A.Sound) {c : AuditCase} {g : Statement α} {s : ι → Bool} (l : A.Line g) : ¬ A.Evidence c g s := fun e => by
  cases e with
  | heads ne len term ha qa ha' qa' =>
    exact ne (List.cons.inj (sound.one g l _ _ ⟨_, _, _, rfl, rfl, ha, qa⟩ ⟨_, _, _, rfl, term, ha', qa'⟩ (by simp [len]))).2
  | twice ne ha qa ha' qa' => exact ne (List.cons.inj (sound.one g l _ _ ⟨_, _, _, rfl, rfl, ha, qa⟩ ⟨_, _, _, rfl, rfl, ha', qa'⟩ (by simp))).1
  | altered _ _ was now ha qa => exact now ((sound.writes g l _ _ ⟨_, _, _, rfl, rfl, ha, qa⟩).keeps was)
  | late free is out ha qa => exact out (sound.timely g l _ _ _ _ ⟨_, _, _, rfl, rfl, ha, qa⟩ free is)

/-- A record that was there and is another one later was altered by some one statement. -/
theorem altered_somewhere {h : Statement α} {p : Place} {r : Record} (was : A.book h p = some r) : ∀ {h' : Statement α}, h <:+ h' → A.book h' p ≠ some r →
    ∃ b g, h <:+ g ∧ b :: g <:+ h' ∧ A.book g p = some r ∧ A.book (b :: g) p ≠ some r
  | [], s, now => by
    rw [List.eq_nil_of_suffix_nil s] at was
    exact absurd was now
  | b :: t, s, now => by
    rcases List.suffix_cons_iff.mp s with e | s
    · exact absurd (e ▸ was) now
    · by_cases ht : A.book t p = some r
      · exact ⟨b, t, s, List.suffix_refl _, ht, now⟩
      · obtain ⟨c, g, s₁, s₂, x⟩ := altered_somewhere was s ht
        exact ⟨c, g, s₁, List.suffix_cons_iff.mpr (.inr s₂), x⟩

/-- **Two certified states with different records at one place are always one of the cases**, by the stakes of a table on one of the lines. Before the agreed
statement there is no record: the step names it. -/
theorem every_break_is_a_case {h h' : Statement α} {p : Place} {r r' : Record} (l : A.Line h) (l' : A.Line h') (is : A.book h p = some r) (is' : A.book h' p = some r')
    (ne : r ≠ r') (fresh : A.book A.base p = none) : ∃ c g s, A.Line g ∧ A.Evidence c g s := by
  -- One line, with the older record first.
  have along : ∀ {h h' : Statement α} {r r' : Record}, A.Line h → A.Line h' → A.book h p = some r → A.book h' p = some r' → r ≠ r' → h <:+ h' →
      ∃ c g s, A.Line g ∧ A.Evidence c g s := fun {h h' r r'} l l' is is' ne s => by
    obtain ⟨b, g, s₁, s₂, was, now⟩ := altered_somewhere is s (by rw [is']; exact fun e => ne (Option.some.inj e).symm)
    cases h with
    | nil =>
      have := List.eq_nil_of_suffix_nil l.1
      rw [this] at fresh
      exact absurd (is.symm.trans fresh) (by simp)
    | cons c k =>
      have at_ := l.1.trans s₁
      obtain ⟨a, ha, qa⟩ := l'.2 b g s₂ at_
      exact ⟨_, g, a, l'.of_suffix at_ ((List.suffix_cons b g).trans s₂), .altered s₁ is was now ha qa⟩
  by_cases n₁ : h <:+ h'
  · exact along l l' is is' ne n₁
  by_cases n₂ : h' <:+ h
  · exact along l' l is' is (Ne.symm ne) n₂
  obtain ⟨b, b', g, nb, s, s', at_⟩ := lines_part l l' n₁ n₂
  obtain ⟨a, ha, qa⟩ := l.2 b g s at_
  obtain ⟨a', ha', qa'⟩ := l'.2 b' g s' at_
  exact ⟨_, g, _, l.of_suffix at_ ((List.suffix_cons b g).trans s), .twice nb ha qa ha' qa'⟩

/-! ## A sound arbiter has one book -/

/-- Two lines of a sound arbiter are one. -/
theorem lines_of_the_sound (sound : A.Sound) {h h' : Statement α} (l : A.Line h) (l' : A.Line h') : h <:+ h' ∨ h' <:+ h := by
  refine Classical.byContradiction fun n => ?_
  obtain ⟨b, b', g, nb, s, s', at_⟩ := lines_part l l' (fun x => n (.inl x)) fun x => n (.inr x)
  obtain ⟨a, ha, qa⟩ := l.2 b g s at_
  obtain ⟨a', ha', qa'⟩ := l'.2 b' g s' at_
  exact sound_never_convicted sound (l.of_suffix at_ ((List.suffix_cons b g).trans s)) (.twice nb ha qa ha' qa')

/-- Along a line of a sound arbiter all that comes into the book is by the law. -/
theorem line_writes (sound : A.Sound) {g : Statement α} (at_ : A.base <:+ g) : ∀ {h : Statement α}, A.Line h → g <:+ h → Writes A.law (A.book g) (A.book h)
  | [], _, s => by rw [List.eq_nil_of_suffix_nil s]; exact .refl _
  | b :: t, l, s => by
    rcases List.suffix_cons_iff.mp s with e | s
    · rw [e]; exact .refl _
    · have lt := l.of_suffix (at_.trans s) (List.suffix_cons b t)
      exact (line_writes sound at_ lt s).trans (sound.writes t lt b t (l.byTable (List.suffix_refl _) lt.1))

/-- **A line may be shown in parts.** What a sound arbiter is heard to say from a statement `g` on, to which there is a line, it is heard to say from the agreed one on
(Rust `Instance::after`). -/
theorem word_goes_on (sound : A.Sound) {g h : Statement α} (l : A.Line g) {p : Place} {r : Record} (w : ({ A with base := g } : Arbiter ι α).Word h p r) : A.Word h p r := by
  have lh : A.Line h := ⟨l.1.trans w.line.1, fun b k s at_ => by
    rcases List.suffix_or_suffix_of_suffix s w.line.1 with x | x
    · exact l.2 b k x at_
    · rcases List.suffix_cons_iff.mp x with e | x
      · have e : g = b :: k := e
        exact l.2 b k (e ▸ List.suffix_refl _) at_
      · exact w.line.2 b k s x⟩
  refine ⟨lh, w.is, fun k at_ s => ?_⟩
  cases e : A.book k p with
  | none => exact .inl rfl
  | some z => exact .inr (((line_writes sound at_ lh s).keeps e).symm.trans w.is)

/-! ## The panel -/

/-- What stands for an arbiter's entry `e` at the place `p`: its word, or, where the parties agreed so (`passes`), that it is convicted. -/
def Arbiter.Answers (A : Arbiter ι α) (passes : Prop) (p : Place) (e : Entry) : Prop :=
  (∃ h r, A.Word h p r ∧ r.entry = e) ∨ (passes ∧ ∃ c g s, A.Line g ∧ A.Evidence c g s)

/-- Of the arbiters, by their numbers. -/
def says (arb : Nat → Arbiter ι α) (passes : Prop) : Heard := fun j p e => (arb j).Answers passes p e

theorem Writes.kept {P : Panel} {all : Prop} {h : Heard} {i : Nat} {law : Book → Record → Place → Prop} (reads : ∀ own r p, law own r p → Law P all h i own r p)
    {own own' : Book} (e : own = fun _ => none) (w : Writes law own own') : (∀ q x t, own' q = some ⟨x, t⟩ → h i q x) → Kept P all h own' := by
  induction w with
  | refl => intro _; rw [e]; exact Kept.empty h
  | next _ free ok ih =>
    intro pub
    have pub' := fun q x t (y : _ = some (Record.mk x t)) => pub q x t (Book.set_keeps free y)
    exact (ih pub').write free (reads _ _ _ ok) pub'

/-- An arbiter that is sound, whose stakers read the law of this panel, and whose book has nothing of the step when it is agreed: the step names that statement. -/
structure SafeIn (P : Panel) (all passes : Prop) (arb : Nat → Arbiter ι α) (i : Nat) : Prop where
  sound : (arb i).Sound
  reads : ∀ own r p, (arb i).law own r p → Law P all (says arb passes) i own r p
  fresh : (arb i).book (arb i).base = fun _ => none

section Panels

variable {P : Panel} {all all' passes : Prop} {arb : Nat → Arbiter ι α}

/-- **All that a safe arbiter is heard to say is of one book, and the law wrote it.** -/
theorem safe_is_honest {i : Nat} (s : SafeIn P all passes arb i) : Honest P all (says arb passes) i := by
  intro p e p' e' x y
  rcases x with ⟨h, r, w, rfl⟩ | ⟨_, _, _, _, lx, x⟩
  · rcases y with ⟨h', r', w', rfl⟩ | ⟨_, _, _, _, ly, y⟩
    · -- The longer of the two lines has both.
      suffices main : ∀ {k : Statement α}, (arb i).Line k → h <:+ k → h' <:+ k → ∃ own, Kept P all (says arb passes) own ∧ (∃ t, own p = some ⟨r.entry, t⟩) ∧
          ∃ t, own p' = some ⟨r'.entry, t⟩ by
        rcases lines_of_the_sound s.sound w.line w'.line with l | l
        · exact main w'.line l (List.suffix_refl _)
        · exact main w.line (List.suffix_refl _) l
      intro k l a b
      refine ⟨(arb i).book k, ?_, ⟨r.slot, (line_writes s.sound w.line.1 l a).keeps w.is⟩, ⟨r'.slot, (line_writes s.sound w'.line.1 l b).keeps w'.is⟩⟩
      refine Writes.kept s.reads s.fresh (line_writes s.sound (List.suffix_refl _) l l.1) fun q x t hx => .inl ⟨k, ⟨x, t⟩, ⟨l, hx, fun g at_ sg => ?_⟩, rfl⟩
      cases hg : (arb i).book g q with
      | none => exact .inl rfl
      | some z => exact .inr (((line_writes s.sound at_ l sg).keeps hg).symm.trans hx)
    · exact absurd y (sound_never_convicted s.sound ly)
  · exact absurd x (sound_never_convicted s.sound lx)

/-- Of `m` arbiters at least `2 (m - l) + 1` are safe. Of the others nothing is assumed. -/
structure Enlisted (P : Panel) (all passes : Prop) (arb : Nat → Arbiter ι α) (off : Nat → Bool) : Prop where
  few : count P.m off ≤ P.m - P.s
  safe : ∀ i, i < P.m → off i = false → SafeIn P all passes arb i

theorem Enlisted.panel {off : Nat → Bool} (E : Enlisted P all passes arb off) : Few P all (says arb passes) off :=
  ⟨E.few, fun i hi oi => safe_is_honest (E.safe i hi oi)⟩

/-- **A panel has one outcome**: whoever was shown `l` arbiters that accepted in one view has the same as everybody else. -/
theorem one_safe_panel_agrees {off : Nat → Bool} (E : Enlisted P all passes arb off) {o o' : Outcome} (x : Decided P (says arb passes) o) (y : Decided P (says arb passes) o') :
    o = o' := by
  obtain ⟨_, x⟩ := x
  obtain ⟨_, y⟩ := y
  exact panel_agrees E.panel x y

/-- **Where all have to answer, one safe arbiter is enough.** -/
theorem one_safe_arbiter_agrees (every : P.l = P.m) {j : Nat} (hj : j < P.m) (safe : SafeIn P all passes arb j) {o o' : Outcome}
    (x : Decided P (says arb passes) o) (y : Decided P (says arb passes) o') : o = o' := by
  refine one_safe_panel_agrees (all := all) (off := fun i => !decide (i = j)) ⟨?_, fun i _ oi => ?_⟩ x y
  · have c := weight_disjoint (fun _ => 1) (List.range P.m) (a := fun i => !decide (i = j)) (b := fun i => decide (i = j)) fun i _ h => by simpa using h
    have e : (fun i => (!decide (i = j)) || decide (i = j)) = fun _ : Nat => true := by funext i; cases decide (i = j) <;> rfl
    have t := count_all P.m
    have one : 0 < count P.m fun i => decide (i = j) := by
      refine Nat.pos_of_ne_zero fun z => ?_
      have le := weight_split (fun _ => 1) (List.range P.m) (fun i => decide (i < j + 1)) fun i => decide (i < j)
      have b₁ := count_below P.m (j + 1)
      have b₂ := count_below P.m j
      have eq : (fun i => decide (i < j + 1) && !decide (i < j)) = fun i => decide (i = j) := by funext i; by_cases h : i = j <;> simp [h]; omega
      rw [eq] at le
      unfold count at *
      omega
    unfold count Panel.s at *
    rw [e] at c
    omega
  · have : i = j := by simpa using oi
    exact this ▸ safe

/-- What a party gives, under the step's key. -/
inductive Lane where
  | locked
  | confirmed
  | paid (o : Outcome)
  deriving DecidableEq, Repr

/-- **What such an account does** (Rust `LaneLeg::check`). `all`: every party's account was shown to be there. -/
inductive LaneMove (P : Panel) (h : Heard) (all : Prop) : Lane → Lane → Prop where
  | confirm (a : all) : LaneMove P h all .locked .confirmed
  | commit (d : Decided P h .commit) : LaneMove P h all .confirmed (.paid .commit)
  | back {l : Lane} (n : ∀ o, l ≠ .paid o) (d : Decided P h .fail) : LaneMove P h all l (.paid .fail)

/-- From when it was locked. -/
inductive LaneRun (P : Panel) (h : Heard) (all : Prop) : Lane → Prop where
  | start : LaneRun P h all .locked
  | step {l l' : Lane} (r : LaneRun P h all l) (s : LaneMove P h all l l') : LaneRun P h all l'

section Lanes

variable {h : Heard}

theorem LaneRun.answered {l : Lane} (r : LaneRun P h all l) : (∀ o, l = .paid o → Decided P h o ∧ (o = .commit → all)) ∧ (l = .confirmed → all) := by
  induction r with
  | start => exact ⟨fun _ e => Lane.noConfusion e, fun e => Lane.noConfusion e⟩
  | step _ s ih =>
    cases s with
    | confirm h => exact ⟨fun _ e => Lane.noConfusion e, fun _ => h⟩
    | commit h => exact ⟨fun o e => by cases e; exact ⟨h, fun _ => ih.2 rfl⟩, fun e => Lane.noConfusion e⟩
    | back _ h => exact ⟨fun o e => by cases e; exact ⟨h, fun e => Outcome.noConfusion e⟩, fun e => Lane.noConfusion e⟩

/-- **All or none.** Two accounts of a step that paid did it by one outcome, if enough arbiters are safe. -/
theorem atomic {off : Nat → Bool} (E : Enlisted P all passes arb off) {o o' : Outcome} (x : LaneRun P (says arb passes) all (.paid o))
    (y : LaneRun P (says arb passes) all' (.paid o')) : o = o' :=
  one_safe_panel_agrees E (x.answered.1 o rfl).1 (y.answered.1 o' rfl).1

/-- An account that paid on a commit was shown everybody's, with no arbiter safe. -/
theorem commit_was_locked (x : LaneRun P h all (.paid .commit)) : all := (x.answered.1 _ rfl).2 rfl

/-- Record the account and its successive states, including its initial lock. -/
inductive AccountRun (P : Panel) (h : Heard) (all : Prop) (id : Nat) :
    List (Nat × Lane) → Lane → Prop where
  | start : AccountRun P h all id [(id, .locked)] .locked
  | step {s l l'} (r : AccountRun P h all id s l) (m : LaneMove P h all l l') :
      AccountRun P h all id (s ++ [(id, l')]) l'

theorem AccountRun.forget {id s l} (r : AccountRun P h all id s l) : LaneRun P h all l := by
  induction r with
  | start => exact .start
  | step _ m ih => exact .step ih m

theorem LaneRun.record {l} (r : LaneRun P h all l) (id : Nat) : ∃ s, AccountRun P h all id s l := by
  induction r with
  | start => exact ⟨_, .start⟩
  | step _ m ih =>
    obtain ⟨_, a⟩ := ih
    exact ⟨_, .step a m⟩

theorem AccountRun.mono {id s l} {h' : Heard} (r : AccountRun P h all id s l)
    (up : ∀ j p e, h j p e → h' j p e) : AccountRun P h' all id s l := by
  have keep : ∀ {o}, Decided P h o → Decided P h' o := by
    rintro o ⟨v, votes⟩
    exact ⟨v, votes.mono fun j _ => up j _ _⟩
  induction r with
  | start => exact .start
  | step _ m ih =>
    apply AccountRun.step ih
    cases m with
    | confirm a => exact .confirm a
    | commit d => exact .commit (keep d)
    | back n d => exact .back n (keep d)

theorem AccountRun.belongs {id s l} (r : AccountRun P h all id s l) :
    ∀ x ∈ s, x.1 = id := by
  induction r with
  | start => simp
  | step _ _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with m | m
    · exact ih x m
    · rw [List.mem_singleton.mp m]

/-- No path can take a third move, including paths that confirm before refunding. -/
theorem AccountRun.short {id s l} (r : AccountRun P h all id s l) :
    s.length ≤ (match l with | .locked => 1 | .confirmed => 2 | .paid _ => 3) := by
  induction r with
  | start => exact Nat.le_refl 1
  | @step s l l' _ m ih =>
    simp only [List.length_append, List.length_cons, List.length_nil]
    cases m with
    | confirm => exact Nat.succ_le_succ ih
    | commit => exact Nat.succ_le_succ ih
    | back n _ =>
      cases l with
      | locked => exact Nat.le_trans (Nat.succ_le_succ ih) (show 2 ≤ 3 by decide)
      | confirmed => exact Nat.succ_le_succ ih
      | paid o => exact absurd rfl (n o)

/-- With a decision, every nonpaying state has a move. A maximal history therefore ends
in an actual payment justified by the hearing, whichever moves it took. -/
theorem AccountRun.maximal {id s l} (r : AccountRun P h all id s l)
    {o : Outcome} (d : Decided P h o) (there : o = .commit → all) :
    s.length ≤ 3 ∧ ((∀ m, ¬ LaneMove P h all l m) → ∃ q, l = .paid q ∧ Decided P h q) := by
  constructor
  · have bound := r.short
    cases l <;> simp only at bound <;> omega
  intro stopped
  cases l with
  | paid q => exact ⟨q, rfl, (r.forget.answered.1 q rfl).1⟩
  | locked =>
    cases o with
    | commit => exact absurd (.confirm (there rfl)) (stopped .confirmed)
    | fail => exact absurd (.back (fun _ e => Lane.noConfusion e) d) (stopped (.paid .fail))
  | confirmed =>
    cases o with
    | commit => exact absurd (.commit d) (stopped (.paid .commit))
    | fail => exact absurd (.back (fun _ e => Lane.noConfusion e) d) (stopped (.paid .fail))

/-- An unpaid prefix can reach the decision in at most two moves. Commit first confirms a still-locked account. -/
theorem AccountRun.extend {id s l} (n : ∀ o, l ≠ .paid o) (r : AccountRun P h all id s l)
    {o : Outcome} (d : Decided P h o) (there : o = .commit → all) :
    ∃ run, s <+: run ∧ s.length < run.length ∧ run.length ≤ s.length + 2 ∧ AccountRun P h all id run (.paid o) := by
  cases o with
  | fail => exact ⟨_, ⟨_, rfl⟩, by simp, by simp <;> omega, .step r (.back n d)⟩
  | commit =>
    cases l with
    | locked =>
      refine ⟨_, ?_, ?_, ?_, .step (.step r (.confirm (there rfl))) (.commit d)⟩
      · exact ⟨[(id, .confirmed), (id, .paid .commit)], by simp⟩
      · simp
      · simp
    | confirmed => exact ⟨_, ⟨_, rfl⟩, by simp, by simp <;> omega, .step r (.commit d)⟩
    | paid o => exact absurd rfl (n o)

/-- The given prefix has a payment extension. Every extension is bounded, and every
maximal extension pays. Agreement between decisions needs panel safety. -/
theorem ends {id s l} (n : ∀ o, l ≠ .paid o) (r : AccountRun P h all id s l)
    {o : Outcome} (d : Decided P h o) (there : o = .commit → all) :
    (∃ run, s <+: run ∧ s.length < run.length ∧ run.length ≤ s.length + 2 ∧ AccountRun P h all id run (.paid o)) ∧
    ∀ run m, s <+: run → AccountRun P h all id run m →
      run.length ≤ 3 ∧ ((∀ u, ¬ LaneMove P h all m u) → ∃ q, m = .paid q ∧ Decided P h q) :=
  ⟨AccountRun.extend n r d there, fun _ _ _ next => next.maximal d there⟩

/-- The panel can reach a hearing where every maximal account history pays by
the very same decision. Every earlier unpaid prefix extends to such a payment. -/
theorem every_account_ends {off conv live : Nat → Bool} (cv : ∀ i, conv i = true → off i = true) (few : count P.m off ≤ P.m - P.s) (L : Answering P off conv live)
    {now : Nat → Nat} {s : State} (r : Run P all off conv (fun _ => true) (State.begin now) s) :
    ∃ t o, Run P all off conv live s t ∧ Decided P (t.heard conv) o ∧
      (∀ id history l, (∀ o, l ≠ .paid o) → AccountRun P (s.heard conv) all id history l →
        ∃ run, history <+: run ∧ history.length < run.length ∧ run.length ≤ history.length + 2 ∧
          AccountRun P (t.heard conv) all id run (.paid o)) ∧
      ∀ id run m, AccountRun P (t.heard conv) all id run m →
        run.length ≤ 3 ∧ ((∀ u, ¬ LaneMove P (t.heard conv) all m u) → m = .paid o) := by
  obtain ⟨t, o, x, d, c, unique⟩ := forked_arbiter_never_deadlocks_panel cv few L r
  refine ⟨t, o, x, d, fun _ _ _ n y => (ends n (y.mono (heard_run x)) d c).1, fun _ _ _ y => ?_⟩
  obtain ⟨bound, paid⟩ := y.maximal d c
  refine ⟨bound, fun stop => ?_⟩
  obtain ⟨q, eq, dq⟩ := paid stop
  exact eq.trans (congrArg Lane.paid (unique q dq))

end Lanes

end Panels

/-! ## A panel that is there -/

namespace Toy

/-- One arbiter, who decides. -/
def one : Panel := ⟨1, 1, by decide, by decide, fun _ => 10, 5⟩

/-- It prepares a commit and accepts it. -/
def written : Book := Book.set (Book.set (fun _ => none) (.prepare 0) ⟨.vote .commit, 5⟩) (.accept 0) ⟨.vote .commit, 5⟩

/-- Four stakers of equal stake, of whom the last is off the rules, and a book in which the second block writes both. -/
def arb : Arbiter Nat Nat where
  net := { table := fun _ => toyTable, signs := fun i h => (i ≠ 3 ∧ h <:+ [[2, 1], [1]]) ∨ (i = 3 ∧ h.length = 2) }
  base := [[1]]
  book h := if h.length ≤ 1 then fun _ => none else written
  law := Law one True (fun _ _ _ => False) 0
  term _ := 0
  inTime _ _ r := r.slot < 10

theorem by_the_law : Writes arb.law (fun _ => none) written := by
  refine .next (.next (.refl _) rfl ⟨rfl, trivial, by decide, rfl⟩) rfl ⟨fun n => absurd rfl n, rfl, _, rfl, fun _ => true, by decide, fun j hj _ => .inr ⟨?_, 5, rfl⟩⟩
  have hj : j < 1 := hj
  omega

theorem safe : arb.Safe := by
  refine ⟨toyOff, fun _ => by change toyTable.Third toyOff; decide, fun i oi => ?_⟩
  have n : i ≠ 3 := by simpa [toyOff] using oi
  have on : ∀ {h}, arb.net.signs i h → h <:+ [[2, 1], [1]] := fun s => by
    rcases s with ⟨_, s⟩ | ⟨e, _⟩
    · exact s
    · exact absurd e n
  refine ⟨fun h h' s s' e => ?_, fun b g s => ?_, fun b g p r _ _ is => ?_⟩
  · exact (List.suffix_of_suffix_length_le (on s) (on s') (by omega)).eq_of_length e
  · have len := (on s).length_le
    simp only [List.length_cons, List.length_nil] at len
    cases g with
    | nil => exact .refl _
    | cons c k =>
      have : (c :: k).length ≤ 1 := by omega
      have two : ¬ (b :: c :: k).length ≤ 1 := by simp only [List.length_cons]; omega
      show Writes arb.law (if (c :: k).length ≤ 1 then fun _ => none else written) (if (b :: c :: k).length ≤ 1 then fun _ => none else written)
      rw [ite_eq_left this, ite_eq_right two]
      exact by_the_law
  · simp only [arb] at is ⊢
    split at is
    · simp at is
    · unfold written at is
      rcases Book.set_cases is with ⟨_, rfl⟩ | ⟨_, is⟩
      · decide
      · rcases Book.set_cases is with ⟨_, rfl⟩ | ⟨_, is⟩
        · decide
        · simp at is

theorem enlisted (passes : Prop) : Enlisted one True passes (fun _ => arb) fun _ => false :=
  ⟨by decide, fun i hi _ => ⟨safe.sound, fun _ _ _ l => by have : i = 0 := Nat.lt_one_iff.mp hi; subst this; exact Law.mono (fun _ _ _ h => absurd h id) l, rfl⟩⟩

/-- The hypotheses are met: a safe arbiter with a word, and an account that pays by it. -/
theorem a_step_is_done : LaneRun one (says (fun _ => arb) False) True (.paid .commit) := by
  have word : arb.Word [[2, 1], [1]] (.accept 0) ⟨.vote .commit, 5⟩ := by
    refine ⟨⟨⟨[[2, 1]], rfl⟩, fun b g s at_ => ?_⟩, by simp [arb, written, Book.set], fun g _ _ => ?_⟩
    · have len := s.length_le
      have low := at_.length_le
      simp only [arb, List.length_cons, List.length_nil] at len low
      have e : b :: g = [[2, 1], [1]] := s.eq_of_length (by simp only [List.length_cons, List.length_nil]; omega)
      rw [e]
      exact ⟨fun i => !toyOff i, fun i _ hi => .inl ⟨by simpa [toyOff] using hi, List.suffix_refl _⟩, by change toyTable.Quorum _; decide⟩
    · by_cases h : g.length ≤ 1
      · exact .inl (by simp [arb, h])
      · exact .inr (by simp [arb, h, written, Book.set])
  have d : Decided one (says (fun _ => arb) False) .commit :=
    ⟨0, fun _ => true, by decide, fun _ _ _ => .inl ⟨_, _, word, rfl⟩⟩
  obtain ⟨_, _, _, _, paid⟩ := (ends (id := 0) (all := True) (fun _ e => Lane.noConfusion e) .start d (fun _ => trivial)).1
  exact paid.forget

/-- The same decision pays account zero, but cannot finish a history in which its lock was replaced by account one's. -/
#tooth tooth_account_swap :
    ∃ history, AccountRun one (says (fun _ => arb) False) True 0 history (.paid .commit) ∧
      ¬ AccountRun one (says (fun _ => arb) False) True 0
        [(1, .locked), (0, .confirmed), (0, .paid .commit)] (.paid .commit) := by
  obtain ⟨history, r⟩ := a_step_is_done.record 0
  exact ⟨history, r, fun other => Nat.one_ne_zero (other.belongs _ List.mem_cons_self)⟩

/-- Without a decision the confirmed state really can be terminal and unpaid. -/
#tooth tooth_stuck_without_decision :
    let quiet : Heard := fun _ _ _ => False
    AccountRun one quiet True 0 [(0, .locked), (0, .confirmed)] .confirmed ∧
      (∀ m, ¬ LaneMove one quiet True .confirmed m) ∧ (∀ o, Lane.confirmed ≠ .paid o) := by
  intro quiet
  have silent : ∀ o, ¬ Decided one quiet o := by
    rintro _ ⟨_, a, enough, said⟩
    have ha : a 0 = true := by
      cases e : a 0 with
      | true => rfl
      | false => simp [one, count, weight, show List.range 1 = [0] by decide, e] at enough
    exact said 0 (by decide) ha
  refine ⟨.step .start (.confirm trivial), fun _ move => ?_, fun _ h => Lane.noConfusion h⟩
  cases move with
  | commit d => exact silent _ d
  | back _ d => exact silent _ d

end Toy

#assert_std_axioms Dict.one_value lines_part disagreement_convicts forks_convict word_goes_on evidence_is_a_third evidence_never_frames Arbiter.Safe.sound sound_never_convicted every_break_is_a_case
  AccountRun.short AccountRun.maximal AccountRun.extend Toy.tooth_stuck_without_decision
  safe_is_honest one_safe_panel_agrees one_safe_arbiter_agrees atomic commit_was_locked AccountRun.forget LaneRun.record AccountRun.mono AccountRun.belongs ends every_account_ends Toy.safe Toy.enlisted Toy.a_step_is_done Toy.tooth_account_swap

end PanZk.Zkvm.CrossInstanceAtomicCommit
