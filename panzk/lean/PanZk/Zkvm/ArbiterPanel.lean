-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.Finality

/-!
# A panel of arbiters, of whom enough answer

`m` arbiters record in their books how a step between instances ends, and `l` of them are enough (Rust `solana_squared::atomic`). An arbiter's book has places
for the step, each written once, and by `Law` alone:

* `prepare 0`: a commit, before the arbiter's deadline, shown that everybody's is there.
* `enter v`, from `1` on, one after another: the arbiter prepares and accepts nothing below `v` any more. The entry has its lock, the last outcome it accepted.
  The first is written from the deadline on; a later one when `l` arbiters are in the view before and its time is over, or when `m - l + 1` are in `v` already.
* `prepare v`: the outcome of the highest lock of `l` arbiters that entered `v`, shown the `l` that prepared it, or a fail when none of them has a lock. The view's
  coordinator says it first, so arbiters on the rules do not split.
* `accept v`: what `l` arbiters prepared in `v`.

`l` that accept one outcome in one view have decided. A convicted arbiter counts for whatever is asked (`Heard`).

* `panel_agrees`: two decisions are of one outcome, in whatever views, if `2 (m - l) + 1` arbiters are on the rules. The sequential case is `l = m`: all answer, and one on the rules is enough.
* `commit_is_shown`: a commit was shown that everybody's was there.
* `panel_never_deadlocks`: from every state that is reached, whatever those off the rules said until then, the arbiters that answer and the conviction of others,
  `l` together, reach a decision by steps of the law. So neither an arbiter that is gone nor one that forked holds anybody up, and no vote is ever split for good.
* `price`: no fewer on the rules do, for decisions by `l` of `m`.

Not covered: how long it takes. A view is over by the clock of an arbiter's own ledger and each is longer than the one before; that some view is long enough for
its coordinator needs a bound on how late statements are shown.
-/

namespace PanZk.Zkvm.ArbiterPanel

open PanZk.Zkvm.Samasika.Finality

set_option autoImplicit false

inductive Outcome where
  | commit
  | fail
  deriving DecidableEq, Repr

/-! ## Counting arbiters -/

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

/-- Where all answer one on the rules is enough, and with fewer answers one is not. -/
theorem all_need_one {m l : Nat} (hl : l ≤ m) : 2 * (m - l) + 1 ≤ 1 ↔ l = m := by omega

/-- At least `n` of `m` arbiters have `p`. -/
def Enough (n m : Nat) (p : Nat → Prop) : Prop := ∃ s : Nat → Bool, n ≤ count m s ∧ ∀ j, j < m → s j = true → p j

theorem Enough.mono {n m : Nat} {p q : Nat → Prop} (h : Enough n m p) (pq : ∀ j, j < m → p j → q j) : Enough n m q := by
  obtain ⟨s, c, x⟩ := h
  exact ⟨s, c, fun j hj hs => pq j hj (x j hj hs)⟩

/-! ## The law of a book -/

/-- The panel: `l` of `m` decide, and each arbiter has a deadline by its own ledger's clock. -/
structure Panel where
  m : Nat
  l : Nat
  le : l ≤ m
  majority : m < 2 * l
  deadline : Nat → Nat
  patience : Nat

/-- How many have to be on the rules. -/
def Panel.s (P : Panel) : Nat := 2 * (P.m - P.l) + 1

/-- Who speaks first in a view. -/
def Panel.coord (P : Panel) (v : Nat) : Nat := (v - 1) % P.m

/-- What an arbiter accepted last, and in which view. -/
abbrev Lock := Option (Nat × Outcome)

inductive Place where
  | enter (v : Nat)
  | prepare (v : Nat)
  | accept (v : Nat)
  deriving DecidableEq, Repr

inductive Entry where
  | lock (k : Lock)
  | vote (o : Outcome)
  deriving DecidableEq, Repr

/-- An entry, and the slot of the arbiter's ledger in which it was written. -/
structure Record where
  entry : Entry
  slot : Nat
  deriving DecidableEq, Repr

/-- What a book has of one step. -/
abbrev Book := Place → Option Record

/-- What was heard of whom: an entry at a place of its book. Of a convicted arbiter, everything. -/
abbrev Heard := Nat → Place → Entry → Prop

/-- The lock of an arbiter that leaves view `v`. -/
def lockOf (own : Book) (v : Nat) : Lock :=
  match own (.accept v) with
  | some ⟨.vote o, _⟩ => some (v, o)
  | _ => match own (.enter v) with
    | some ⟨.lock k, _⟩ => k
    | _ => none

def Below : Lock → Lock → Prop
  | none, _ => True
  | some (w, _), some (w', _) => w ≤ w'
  | some _, none => False

def Entered (h : Heard) (v j : Nat) : Prop := ∃ k, h j (.enter v) (.lock k)

variable (P : Panel) (all : Prop)

/-- Why `o` may be prepared in view `v`: `l` arbiters entered it, `c` is a lock as high as all of theirs, and `l` arbiters prepared it. -/
def Justified (h : Heard) (v : Nat) (o : Outcome) : Prop := ∃ c : Lock,
  (c = none → o = .fail) ∧
  (∀ w o', c = some (w, o') → o' = o ∧ w < v ∧ Enough P.l P.m fun j => h j (.prepare w) (.vote o)) ∧
  Enough P.l P.m fun j => ∃ k, h j (.enter v) (.lock k) ∧ Below k c

/-- What arbiter `i` has heard, with its own book `own`. -/
def Hears (h : Heard) (i : Nat) (own : Book) : Heard := fun j p e => h j p e ∨ (j = i ∧ ∃ t, own p = some ⟨e, t⟩)

/-- **When arbiter `i` with the book `own` writes `r`** (Rust `BookLeg::entry`). `all`: every party's account was shown to be confirmed. -/
def Law (h : Heard) (i : Nat) (own : Book) (r : Record) : Place → Prop
  | .prepare 0 => r.entry = .vote .commit ∧ all ∧ r.slot < P.deadline i ∧ own (.enter 1) = none
  | .prepare (v + 1) => (own (.enter (v + 1))).isSome ∧ own (.enter (v + 2)) = none ∧ ∃ o, r.entry = .vote o ∧ Justified P (Hears h i own) (v + 1) o ∧
      (P.coord (v + 1) ≠ i → h (P.coord (v + 1)) (.prepare (v + 1)) (.vote o))
  | .accept v => (v ≠ 0 → (own (.enter v)).isSome) ∧ own (.enter (v + 1)) = none ∧ ∃ o, r.entry = .vote o ∧
      Enough P.l P.m fun j => Hears h i own j (.prepare v) (.vote o)
  | .enter 0 => False
  | .enter (v + 1) => r.entry = .lock (lockOf own v) ∧ (v = 0 → P.deadline i ≤ r.slot) ∧ (v ≠ 0 → ∃ e, own (.enter v) = some e ∧
      ((e.slot + P.patience * v ≤ r.slot ∧ Enough P.l P.m (Entered (Hears h i own) v)) ∨ Enough (P.m - P.l + 1) P.m (Entered h (v + 1))))

/-- A book with one entry more. -/
def Book.set (own : Book) (p : Place) (r : Record) : Book := fun q => if q = p then some r else own q

theorem Book.set_same (own : Book) (p : Place) (r : Record) : own.set p r p = some r := by simp [Book.set]

theorem Book.set_other (own : Book) {p q : Place} (r : Record) (n : q ≠ p) : own.set p r q = own q := by simp [Book.set, n]

theorem Book.set_keeps {own : Book} {p q : Place} {r x : Record} (free : own p = none) (h : own q = some x) : own.set p r q = some x := by
  rw [own.set_other r fun e => by rw [e, free] at h; simp at h]
  exact h

theorem Book.set_cases {own : Book} {p q : Place} {r x : Record} (h : own.set p r q = some x) : (q = p ∧ x = r) ∨ (q ≠ p ∧ own q = some x) := by
  by_cases e : q = p
  · subst e; rw [own.set_same] at h; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · rw [own.set_other r e] at h; exact .inr ⟨e, h⟩

/-- **What is true of a book that is written by the law alone.** -/
structure Kept (h : Heard) (own : Book) : Prop where
  zero : own (.enter 0) = none
  down : ∀ v, (own (.enter (v + 2))).isSome → (own (.enter (v + 1))).isSome
  prepareIn : ∀ v, v ≠ 0 → (own (.prepare v)).isSome → (own (.enter v)).isSome
  acceptIn : ∀ v, v ≠ 0 → (own (.accept v)).isSome → (own (.enter v)).isSome
  prepared : ∀ v r, own (.prepare v) = some r → ∃ o, r.entry = .vote o ∧ (v = 0 → o = .commit ∧ all) ∧ (v ≠ 0 → Justified P h v o)
  accepted : ∀ v r, own (.accept v) = some r → ∃ o, r.entry = .vote o ∧ Enough P.l P.m fun j => h j (.prepare v) (.vote o)
  locked : ∀ v r, own (.enter v) = some r → ∃ k, r.entry = .lock k ∧
    (∀ w o, k = some (w, o) → w < v ∧ Enough P.l P.m fun j => h j (.prepare w) (.vote o)) ∧
    (∀ w x, own (.accept w) = some x → w < v → ∃ w' o', k = some (w', o') ∧ w ≤ w')

variable {P all}

theorem Kept.empty (h : Heard) : Kept P all h fun _ => none := by constructor <;> simp

theorem Justified.mono {h h' : Heard} (hh : ∀ j p e, h j p e → h' j p e) {v : Nat} {o : Outcome} (x : Justified P h v o) : Justified P h' v o := by
  obtain ⟨c, a, b, d⟩ := x
  exact ⟨c, a, fun w o' e => ⟨(b w o' e).1, (b w o' e).2.1, (b w o' e).2.2.mono fun j _ => hh j _ _⟩, d.mono fun j _ ⟨k, y, z⟩ => ⟨k, hh j _ _ y, z⟩⟩

theorem Kept.mono {h h' : Heard} (hh : ∀ j p e, h j p e → h' j p e) {own : Book} (x : Kept P all h own) : Kept P all h' own where
  zero := x.zero
  down := x.down
  prepareIn := x.prepareIn
  acceptIn := x.acceptIn
  prepared v r e := by
    obtain ⟨o, a, b, c⟩ := x.prepared v r e
    exact ⟨o, a, b, fun n => (c n).mono hh⟩
  accepted v r e := by
    obtain ⟨o, a, b⟩ := x.accepted v r e
    exact ⟨o, a, b.mono fun j _ => hh j _ _⟩
  locked v r e := by
    obtain ⟨k, a, b, c⟩ := x.locked v r e
    exact ⟨k, a, fun w o e => ⟨(b w o e).1, (b w o e).2.mono fun j _ => hh j _ _⟩, c⟩

/-- Whoever is in a view was in every one before. -/
theorem Kept.lower {h : Heard} {own : Book} (x : Kept P all h own) {u : Nat} : ∀ {v : Nat}, u ≠ 0 → u ≤ v → (own (.enter v)).isSome → (own (.enter u)).isSome
  | 0, n, l, _ => absurd (Nat.le_zero.mp l) n
  | v + 1, n, l, e => by
    rcases Nat.eq_or_lt_of_le l with rfl | l
    · exact e
    · cases v with
      | zero => omega
      | succ v => exact x.lower n (Nat.lt_succ_iff.mp l) (x.down v e)

/-- What the law allows it allows to whoever heard more. -/
theorem Law.mono {h h' : Heard} (hh : ∀ j p e, h j p e → h' j p e) {i : Nat} {own : Book} {r : Record} {p : Place} (x : Law P all h i own r p) :
    Law P all h' i own r p := by
  have ho : ∀ j q e, Hears h i own j q e → Hears h' i own j q e := fun j q e y => y.imp (hh j q e) id
  match p, x with
  | .prepare 0, x => exact x
  | .prepare (_ + 1), ⟨a, b, o, c, d, e⟩ => exact ⟨a, b, o, c, d.mono ho, fun n => hh _ _ _ (e n)⟩
  | .accept _, ⟨a, b, o, c, d⟩ => exact ⟨a, b, o, c, d.mono fun j _ => ho j _ _⟩
  | .enter 0, x => exact x
  | .enter (_ + 1), ⟨a, b, c⟩ =>
    refine ⟨a, b, fun n => ?_⟩
    obtain ⟨e, he, w⟩ := c n
    exact ⟨e, he, w.imp (fun ⟨t, q⟩ => ⟨t, q.mono fun j _ ⟨k, y⟩ => ⟨k, ho _ _ _ y⟩⟩) fun q => q.mono fun j _ ⟨k, y⟩ => ⟨k, hh _ _ _ y⟩⟩

/-- **The law keeps it.** `pub`: what is in the book was heard. -/
theorem Kept.write {h : Heard} {i : Nat} {own : Book} {r : Record} {p : Place} (x : Kept P all h own) (free : own p = none) (law : Law P all h i own r p)
    (pub : ∀ q e t, own q = some ⟨e, t⟩ → h i q e) : Kept P all h (own.set p r) := by
  have hh : ∀ j q e, Hears h i own j q e → h j q e := fun j q e y => by
    rcases y with y | ⟨rfl, t, y⟩
    · exact y
    · exact pub q e t y
  have some_ : ∀ {q}, (own q).isSome → (own.set p r q).isSome := fun {q} y => by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp y
    rw [Book.set_keeps free hz]; rfl
  have back : ∀ {q}, (own.set p r q).isSome → q = p ∨ (own q).isSome := fun {q} y => by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp y
    rcases Book.set_cases hz with ⟨e, _⟩ | ⟨_, e⟩
    · exact .inl e
    · exact .inr (by rw [e]; rfl)
  refine ⟨?_, fun v e => ?_, fun v n e => ?_, fun v n e => ?_, fun v y e => ?_, fun v y e => ?_, fun v y e => ?_⟩
  · cases z : own.set p r (.enter 0) with
    | none => rfl
    | some y =>
      rcases Book.set_cases z with ⟨e, _⟩ | ⟨_, e⟩
      · subst e; exact absurd law id
      · rw [x.zero] at e; simp at e
  · rcases back e with e | e
    · subst e
      obtain ⟨_, _, w⟩ := law
      obtain ⟨z, hz, _⟩ := w (Nat.succ_ne_zero v)
      exact some_ (by rw [hz]; rfl)
    · exact some_ (x.down v e)
  · rcases back e with e | e
    · subst e
      cases v with
      | zero => exact absurd rfl n
      | succ v => exact some_ law.1
    · exact some_ (x.prepareIn v n e)
  · rcases back e with e | e
    · subst e; exact some_ (law.1 n)
    · exact some_ (x.acceptIn v n e)
  · rcases Book.set_cases e with ⟨ep, rfl⟩ | ⟨_, e⟩
    · subst ep
      cases v with
      | zero => exact ⟨_, law.1, fun _ => ⟨rfl, law.2.1⟩, fun n => absurd rfl n⟩
      | succ v =>
        obtain ⟨_, _, o, a, b, _⟩ := law
        exact ⟨o, a, fun z => absurd z (Nat.succ_ne_zero v), fun _ => b.mono hh⟩
    · exact x.prepared v y e
  · rcases Book.set_cases e with ⟨ep, rfl⟩ | ⟨_, e⟩
    · subst ep
      obtain ⟨_, _, o, a, b⟩ := law
      exact ⟨o, a, b.mono fun j _ => hh j _ _⟩
    · exact x.accepted v y e
  · rcases Book.set_cases e with ⟨ep, rfl⟩ | ⟨ne, e'⟩
    · subst ep
      cases v with
      | zero => exact absurd law id
      | succ v =>
        obtain ⟨a, _, w⟩ := law
        refine ⟨_, a, ?_⟩
        have acc : ∀ w z, own.set (.enter (v + 1)) y (.accept w) = some z → own (.accept w) = some z := fun w z hz => by
          rwa [own.set_other _ (by simp)] at hz
        cases ha : own (.accept v) with
        | some z =>
          obtain ⟨o, eo, q⟩ := x.accepted v z ha
          have lk : lockOf own v = some (v, o) := by
            obtain ⟨en, t⟩ := z
            simp only at eo; subst eo
            simp [lockOf, ha]
          rw [lk]
          exact ⟨fun w o' e => by cases e; exact ⟨Nat.lt_succ_self v, q⟩, fun w _ _ lt => ⟨v, o, rfl, Nat.lt_succ_iff.mp lt⟩⟩
        | none =>
          cases he : own (.enter v) with
          | none =>
            have lk : lockOf own v = none := by simp [lockOf, ha, he]
            rw [lk]
            refine ⟨fun _ _ e => by simp at e, fun u z hz lt => ?_⟩
            replace hz := acc u z hz
            rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp lt) with rfl | lt
            · rw [ha] at hz; simp at hz
            · obtain ⟨z', hz', _⟩ := w (by omega)
              rw [he] at hz'; simp at hz'
          | some z =>
            obtain ⟨k, ek, b, c⟩ := x.locked v z he
            have lk : lockOf own v = k := by
              obtain ⟨en, t⟩ := z
              simp only at ek; subst ek
              simp [lockOf, ha, he]
            rw [lk]
            refine ⟨fun u o e => ⟨Nat.lt_succ_of_lt (b u o e).1, (b u o e).2⟩, fun u z hz lt => ?_⟩
            replace hz := acc u z hz
            rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp lt) with rfl | lt
            · rw [ha] at hz; simp at hz
            · exact c u z hz lt
    · obtain ⟨k, a, b, c⟩ := x.locked v y e'
      refine ⟨k, a, b, fun w z hz lt => ?_⟩
      rcases Book.set_cases hz with ⟨ep, _⟩ | ⟨_, hz⟩
      · subst ep
        -- Whoever accepts in a view has not gone on to the next.
        have := x.lower (Nat.succ_ne_zero w) lt (by rw [e']; rfl)
        rw [law.2.1] at this
        simp at this
      · exact c w z hz lt

/-! ## Two decisions are of one outcome -/

/-- What is heard of an arbiter on the rules is of one book, written by the law. -/
def Honest (P : Panel) (all : Prop) (h : Heard) (i : Nat) : Prop :=
  ∀ p e p' e', h i p e → h i p' e' → ∃ own, Kept P all h own ∧ (∃ t, own p = some ⟨e, t⟩) ∧ ∃ t, own p' = some ⟨e', t⟩

/-- Those off the rules are few enough: at least `2 (m - l) + 1` are on them. -/
structure Few (P : Panel) (all : Prop) (h : Heard) (off : Nat → Bool) : Prop where
  few : count P.m off ≤ P.m - P.s
  honest : ∀ i, i < P.m → off i = false → Honest P all h i

theorem Panel.s_le (P : Panel) : P.s ≤ P.m := by have := P.le; have := P.majority; unfold Panel.s; omega

variable {h : Heard} {off : Nat → Bool}

/-- `l` of one kind and `l` of another share an arbiter on the rules. -/
theorem Enough.meet (few : count P.m off ≤ P.m - P.s) {p q : Nat → Prop} (a : Enough P.l P.m p) (b : Enough P.l P.m q) :
    ∃ i, i < P.m ∧ off i = false ∧ p i ∧ q i := by
  obtain ⟨s, cs, hs⟩ := a
  obtain ⟨t, ct, ht⟩ := b
  obtain ⟨i, lt, x, y, z⟩ := (price P.le P.s_le).mpr (Nat.le_refl _) s t off cs ct few
  exact ⟨i, lt, z, hs i lt x, ht i lt y⟩

theorem Few.prepares_one (F : Few P all h off) {v : Nat} {o o' : Outcome} (a : Enough P.l P.m fun j => h j (.prepare v) (.vote o))
    (b : Enough P.l P.m fun j => h j (.prepare v) (.vote o')) : o = o' := by
  obtain ⟨i, lt, on, x, y⟩ := a.meet F.few b
  obtain ⟨own, _, ⟨t, e⟩, ⟨t', e'⟩⟩ := F.honest i lt on _ _ _ _ x y
  rw [e] at e'
  exact Entry.vote.inj (Record.mk.inj (Option.some.inj e')).1

/-- What was accepted by `l` was prepared by `l`. -/
theorem Few.accepts_prepared (F : Few P all h off) {v : Nat} {o : Outcome} (a : Enough P.l P.m fun j => h j (.accept v) (.vote o)) :
    Enough P.l P.m fun j => h j (.prepare v) (.vote o) := by
  obtain ⟨i, lt, on, x, _⟩ := a.meet F.few a
  obtain ⟨own, k, ⟨t, e⟩, _⟩ := F.honest i lt on _ _ _ _ x x
  obtain ⟨o', eo, q⟩ := k.accepted v _ e
  cases eo
  exact q

/-- **After a decision nothing else is prepared**, in any later view, by `l`. -/
theorem Few.later (F : Few P all h off) {v : Nat} {o : Outcome} (a : Enough P.l P.m fun j => h j (.accept v) (.vote o)) :
    ∀ {v' : Nat} {o' : Outcome}, v ≤ v' → Enough P.l P.m (fun j => h j (.prepare v') (.vote o')) → o' = o := by
  intro v'
  induction v' using Nat.strongRecOn with
  | ind v' ih =>
    intro o' le b
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact F.prepares_one b (F.accepts_prepared a)
    · obtain ⟨i, hi, on, x, _⟩ := b.meet F.few b
      obtain ⟨own, k, ⟨t, e⟩, _⟩ := F.honest i hi on _ _ _ _ x x
      obtain ⟨o₂, eo, _, just⟩ := k.prepared v' _ e
      cases eo
      obtain ⟨c, _, cert, ent⟩ := just (by omega)
      -- Somebody on the rules accepted, and then entered `v'` with a lock that is no lower.
      obtain ⟨j, hj, oj, y, kj, z, bel⟩ := a.meet F.few ent
      obtain ⟨own', k', ⟨_, ea⟩, ⟨_, ee⟩⟩ := F.honest j hj oj _ _ _ _ y z
      obtain ⟨kk, ek, _, cov⟩ := k'.locked v' _ ee
      cases ek
      obtain ⟨w, ow, rfl, lw⟩ := cov v _ ea lt
      cases c with
      | none => exact absurd bel id
      | some c =>
        obtain ⟨wc, oc⟩ := c
        obtain ⟨rfl, below, q⟩ := cert wc oc rfl
        exact ih wc below (Nat.le_trans lw bel) q

/-- **Two decisions are of one outcome.** -/
theorem panel_agrees (F : Few P all h off) {v v' : Nat} {o o' : Outcome} (a : Enough P.l P.m fun j => h j (.accept v) (.vote o))
    (b : Enough P.l P.m fun j => h j (.accept v') (.vote o')) : o = o' := by
  rcases Nat.le_total v v' with l | l
  · exact (F.later a l (F.accepts_prepared b)).symm
  · exact F.later b l (F.accepts_prepared a)

theorem Few.prepared_commit (F : Few P all h off) : ∀ {v : Nat}, Enough P.l P.m (fun j => h j (.prepare v) (.vote .commit)) → all := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro b
    obtain ⟨i, hi, on, x, _⟩ := b.meet F.few b
    obtain ⟨own, k, ⟨t, e⟩, _⟩ := F.honest i hi on _ _ _ _ x x
    obtain ⟨o₂, eo, first, just⟩ := k.prepared v _ e
    cases eo
    by_cases z : v = 0
    · exact (first z).2
    · obtain ⟨c, no, cert, _⟩ := just z
      cases c with
      | none => exact Outcome.noConfusion (no rfl)
      | some c =>
        obtain ⟨_, lt, q⟩ := cert c.1 c.2 rfl
        exact ih c.1 lt q

/-- **A commit was shown that everybody's was there.** -/
theorem commit_is_shown (F : Few P all h off) {v : Nat} (a : Enough P.l P.m fun j => h j (.accept v) (.vote .commit)) : all :=
  F.prepared_commit (F.accepts_prepared a)

/-! ## Runs -/

/-- The books, the arbiters' clocks, and what those off the rules said to anybody. -/
structure State where
  book : Nat → Book
  now : Nat → Nat
  lies : Heard

/-- What can be shown of an arbiter: what is in its book, what it said besides, and of a convicted one everything. -/
def State.heard (conv : Nat → Bool) (s : State) : Heard := fun j p e => conv j = true ∨ (∃ t, s.book j p = some ⟨e, t⟩) ∨ s.lies j p e

/-- A step of one of `who`. Those on the rules write by the law and in the slot of their clock; those off them say anything, to whomever they like, and take nothing back. -/
inductive Step (P : Panel) (all : Prop) (off conv who : Nat → Bool) : State → State → Prop where
  | tick (s : State) (i n : Nat) (w : who i = true) : Step P all off conv who s { s with now := fun j => if j = i then s.now j + n else s.now j }
  | write (s : State) (i : Nat) (p : Place) (r : Record) (lt : i < P.m) (w : who i = true) (on : off i = false) (free : s.book i p = none)
      (slot : r.slot = s.now i) (law : Law P all (s.heard conv) i (s.book i) r p) :
      Step P all off conv who s { s with book := fun j => if j = i then (s.book i).set p r else s.book j }
  | lie (s : State) (i : Nat) (p : Place) (e : Entry) (w : who i = true) (is : off i = true) :
      Step P all off conv who s { s with lies := fun j q x => s.lies j q x ∨ (j = i ∧ q = p ∧ x = e) }

inductive Run (P : Panel) (all : Prop) (off conv who : Nat → Bool) : State → State → Prop where
  | refl (s : State) : Run P all off conv who s s
  | next {s t u : State} (a : Run P all off conv who s t) (b : Step P all off conv who t u) : Run P all off conv who s u

theorem Run.trans {off conv who : Nat → Bool} {s t u : State} (a : Run P all off conv who s t) (b : Run P all off conv who t u) : Run P all off conv who s u := by
  induction b with
  | refl => exact a
  | next _ c ih => exact .next ih c

/-- Books without an entry, and nothing said. -/
def State.begin (now : Nat → Nat) : State := ⟨fun _ _ => none, now, fun _ _ _ => False⟩

section Runs

variable {off conv who : Nat → Bool}

theorem Step.heard_mono {s t : State} (x : Step P all off conv who s t) (j : Nat) (p : Place) (e : Entry) (y : s.heard conv j p e) : t.heard conv j p e := by
  rcases y with y | ⟨n, y⟩ | y
  · exact .inl y
  · refine .inr (.inl ⟨n, ?_⟩)
    cases x with
    | tick => exact y
    | lie => exact y
    | write i q r _ _ _ free _ _ =>
      show (if j = i then (s.book i).set q r else s.book j) p = _
      split
      · rename_i e; subst e; exact Book.set_keeps free y
      · exact y
  · refine .inr (.inr ?_)
    cases x with
    | tick => exact y
    | write => exact y
    | lie => exact .inl y

/-- What holds of every state that is reached. -/
structure Good (P : Panel) (all : Prop) (off conv : Nat → Bool) (s : State) : Prop where
  kept : ∀ i, off i = false → Kept P all (s.heard conv) (s.book i)
  lies : ∀ i p e, s.lies i p e → off i = true
  bound : ∃ B, ∀ i v, B < v → s.book i (.enter v) = none

theorem Good.step {s t : State} (g : Good P all off conv s) (x : Step P all off conv who s t) : Good P all off conv t := by
  have up := x.heard_mono
  cases x with
  | tick => exact ⟨fun i hi => (g.kept i hi).mono up, g.lies, g.bound⟩
  | lie i p e _ is =>
    refine ⟨fun i hi => (g.kept i hi).mono up, fun j q z y => ?_, g.bound⟩
    rcases y with y | ⟨rfl, _⟩
    · exact g.lies j q z y
    · exact is
  | write i p r lt _ on free _ law =>
    refine ⟨fun j hj => ?_, g.lies, ?_⟩
    · show Kept P all _ (if j = i then _ else _)
      split
      · exact ((g.kept i on).write free law fun q e t y => .inr (.inl ⟨t, y⟩)).mono up
      · exact (g.kept j hj).mono up
    · obtain ⟨B, hB⟩ := g.bound
      refine ⟨match p with | .enter v => max B v | _ => B, fun j v hv => ?_⟩
      show (if j = i then (s.book i).set p r else s.book j) (.enter v) = none
      split
      · rw [Book.set_other]
        · exact hB i v (by split at hv <;> omega)
        · rintro rfl; simp only at hv; omega
      · exact hB j v (by split at hv <;> omega)

theorem Good.run {s t : State} (g : Good P all off conv s) (x : Run P all off conv who s t) : Good P all off conv t := by
  induction x with
  | refl => exact g
  | next _ b ih => exact ih.step b

theorem Good.begin (now : Nat → Nat) : Good P all off conv (State.begin now) :=
  ⟨fun _ _ => Kept.empty _, fun _ _ _ h => absurd h id, 0, fun _ _ _ => rfl⟩

/-- In every state that is reached those on the rules are honest, so all of the above holds in it. `conv`: nobody on the rules is convicted. -/
theorem Good.few {s : State} (g : Good P all off conv s) (cv : ∀ i, conv i = true → off i = true) (few : count P.m off ≤ P.m - P.s) :
    Few P all (s.heard conv) off := by
  refine ⟨few, fun i _ on p e p' e' x y => ⟨s.book i, g.kept i on, ?_, ?_⟩⟩
  · rcases x with x | x | x
    · rw [cv i x] at on; simp at on
    · exact x
    · rw [g.lies i p e x] at on; simp at on
  · rcases y with x | x | x
    · rw [cv i x] at on; simp at on
    · exact x
    · rw [g.lies i p' e' x] at on; simp at on

/-- `l` arbiters accepted `o` in one view. -/
def Decided (P : Panel) (h : Heard) (o : Outcome) : Prop := ∃ v, Enough P.l P.m fun j => h j (.accept v) (.vote o)

/-! ### Those who answer can always go on -/

variable {live : Nat → Bool}

/-- One after another. -/
theorem each {Inv : State → Prop} {T : Nat → State → Prop}
    (one : ∀ s i, i < P.m → live i = true → Inv s → ∃ t, Run P all off conv live s t ∧ Inv t ∧ T i t ∧ ∀ j, T j s → T j t) {s : State} (h : Inv s) :
    ∀ n, n ≤ P.m → ∃ t, Run P all off conv live s t ∧ Inv t ∧ ∀ i, i < n → live i = true → T i t
  | 0, _ => ⟨s, .refl s, h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, hn => by
    obtain ⟨t, r, ht, a⟩ := each one h n (by omega)
    cases ln : live n with
    | false =>
      refine ⟨t, r, ht, fun i hi li => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact a i hi li
      · rw [ln] at li; simp at li
    | true =>
      obtain ⟨u, r', hu, b, keep⟩ := one t n (by omega) ln ht
      refine ⟨u, r.trans r', hu, fun i hi li => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact keep i (a i hi li)
      · exact b

/-- An arbiter writes, when its clock has come to `n`. -/
theorem writes {s : State} {i : Nat} {p : Place} {e : Entry} (n : Nat) (lt : i < P.m) (li : live i = true) (on : off i = false) (free : s.book i p = none)
    (law : ∀ r : Record, r.entry = e → n ≤ r.slot → Law P all (s.heard conv) i (s.book i) r p) :
    ∃ t r, Run P all off conv live s t ∧ r.entry = e ∧ t.book = fun j => if j = i then (s.book i).set p r else s.book j :=
  let s' : State := { s with now := fun j => if j = i then s.now j + n else s.now j }
  ⟨_, ⟨e, s'.now i⟩, .next (.next (.refl s) (.tick s i n li)) (.write s' i p ⟨e, s'.now i⟩ lt li on free rfl
    (law _ rfl (by show n ≤ if i = i then s.now i + n else s.now i; simp))), rfl, rfl⟩

/-- Those who answer are on the rules, and are `l` with the convicted. -/
structure Answering (P : Panel) (off conv live : Nat → Bool) : Prop where
  on : ∀ i, live i = true → off i = false
  lt : ∀ i, live i = true → i < P.m
  enough : P.l ≤ count P.m fun i => live i || conv i

theorem Answering.all_say (L : Answering P off conv live) {p : Nat → Prop} (a : ∀ i, live i = true → p i) (b : ∀ i, conv i = true → p i) :
    Enough P.l P.m p :=
  ⟨_, L.enough, fun j _ hj => by 
    rcases Bool.or_eq_true_iff.mp hj with x | x
    · exact a j x
    · exact b j x⟩

/-- All who answer are in view `u`, if there is such a one, and none is above `max B u`. In a view that nobody had come to nothing is prepared or accepted. -/
structure At (P : Panel) (all : Prop) (off conv live : Nat → Bool) (B u : Nat) (s : State) : Prop where
  good : Good P all off conv s
  within : u ≠ 0 → ∀ i, live i = true → (s.book i (.enter u)).isSome
  above : ∀ i, live i = true → ∀ v, max B u < v → s.book i (.enter v) = none
  fresh : B < u → ∀ i, live i = true → s.book i (.prepare u) = none ∧ s.book i (.accept u) = none

theorem enters_heard {s : State} (g : Good P all off conv s) {i v : Nat} (on : off i = false) (e : (s.book i (.enter v)).isSome) : Entered (s.heard conv) v i := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp e
  obtain ⟨k, ek, _⟩ := (g.kept i on).locked v r hr
  exact ⟨k, .inr (.inl ⟨r.slot, by rw [hr, ← ek]⟩)⟩

/-- They all come to the next view. -/
theorem raise (L : Answering P off conv live) {B u : Nat} {s : State} (a : At P all off conv live B u s) :
    ∃ t, Run P all off conv live s t ∧ At P all off conv live B (u + 1) t := by
  -- On the way: all are in `u`, some in the next.
  let Inv : State → Prop := fun s => Good P all off conv s ∧ (u ≠ 0 → ∀ i, live i = true → (s.book i (.enter u)).isSome) ∧
    (∀ i, live i = true → ∀ v, max B (u + 1) < v → s.book i (.enter v) = none) ∧
    (B < u + 1 → ∀ i, live i = true → s.book i (.prepare (u + 1)) = none ∧ s.book i (.accept (u + 1)) = none)
  have start : Inv s := by
    refine ⟨a.good, a.within, fun i li v hv => a.above i li v (by omega), fun hB i li => ?_⟩
    have none_ := a.above i li (u + 1) (by omega)
    have k := a.good.kept i (L.on i li)
    constructor
    · cases e : s.book i (.prepare (u + 1)) with
      | none => rfl
      | some r => have := k.prepareIn (u + 1) (by omega) (by rw [e]; rfl); rw [none_] at this; simp at this
    · cases e : s.book i (.accept (u + 1)) with
      | none => rfl
      | some r => have := k.acceptIn (u + 1) (by omega) (by rw [e]; rfl); rw [none_] at this; simp at this
  obtain ⟨t, r, ⟨g, _, ab, fr⟩, w⟩ := each (P := P) (all := all) (off := off) (conv := conv) (live := live) (Inv := Inv) (T := fun i s => (s.book i (.enter (u + 1))).isSome)
    (fun s i lt li inv => by
      obtain ⟨g, wi, ab, fr⟩ := inv
      cases free : s.book i (.enter (u + 1)) with
      | some r => exact ⟨s, .refl s, ⟨g, wi, ab, fr⟩, by rw [free]; rfl, fun _ h => h⟩
      | none =>
        obtain ⟨t, r, run, _, bk⟩ := writes (P := P) (all := all) (off := off) (conv := conv) (e := .lock (lockOf (s.book i) u))
          (P.deadline i + ((s.book i (.enter u)).elim 0 (·.slot) + P.patience * u)) lt li (L.on i li) free fun r er hr => by
            refine ⟨er, fun _ => by omega, fun n => ?_⟩
            obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (wi n i li)
            refine ⟨e, he, .inl ⟨by rw [he] at hr; simp only [Option.elim_some] at hr; omega, ?_⟩⟩
            exact L.all_say (fun j lj => by obtain ⟨k, hk⟩ := enters_heard g (L.on j lj) (wi n j lj); exact ⟨k, .inl hk⟩) fun j cj => ⟨none, .inl (.inl cj)⟩
        have other : ∀ j q, q ≠ Place.enter (u + 1) → t.book j q = s.book j q := fun j q ne => by
          rw [bk]; simp only; split
          · rename_i e; subst e; exact Book.set_other _ _ ne
          · rfl
        have more : ∀ j q, (s.book j q).isSome → (t.book j q).isSome := fun j q h => by
          by_cases e : q = Place.enter (u + 1)
          · subst e; rw [bk]; simp only; split
            · rw [Book.set_same]; rfl
            · exact h
          · rw [other j q e]; exact h
        refine ⟨t, run, ⟨g.run run, fun n j lj => more j _ (wi n j lj), fun j lj v hv => ?_, fun hB j lj => ?_⟩, ?_, fun j h => more j _ h⟩
        · rw [other j _ (by simp; omega)]; exact ab j lj v hv
        · rw [other j _ (by simp), other j _ (by simp)]; exact fr hB j lj
        · rw [bk]; simp only [ite_true]; rw [Book.set_same]; rfl)
    start P.m (Nat.le_refl _)
  exact ⟨t, r, g, fun _ i li => w i (L.lt i li) li, ab, fr⟩

theorem climb (L : Answering P off conv live) {B : Nat} {s : State} (g : Good P all off conv s) (hB : ∀ i v, B < v → s.book i (.enter v) = none) :
    ∀ u, ∃ t, Run P all off conv live s t ∧ At P all off conv live B u t
  | 0 => ⟨s, .refl s, g, fun n => absurd rfl n, fun i _ v hv => hB i v (by omega), fun h => absurd h (Nat.not_lt_zero B)⟩
  | u + 1 => by
    obtain ⟨t, r, a⟩ := climb L g hB u
    obtain ⟨t', r', a'⟩ := raise L a
    exact ⟨t', r.trans r', a'⟩

/-- The highest lock with which the first `n` of those who answer entered `u`, and who prepared it. -/
theorem highest {s : State} (g : Good P all off conv s) (on : ∀ i, live i = true → off i = false) (u : Nat) : ∀ n, ∃ (c : Lock) (o : Outcome), (c = none → o = .fail) ∧
    (∀ w o', c = some (w, o') → o' = o ∧ w < u ∧ Enough P.l P.m fun j => s.heard conv j (.prepare w) (.vote o)) ∧
    ∀ i, i < n → live i = true → ∀ k t, s.book i (.enter u) = some ⟨.lock k, t⟩ → Below k c
  | 0 => ⟨none, .fail, fun _ => rfl, fun _ _ h => by simp at h, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | n + 1 => by
    obtain ⟨c, o, a, b, d⟩ := highest g on u n
    by_cases h : live n = true → ∀ k t, s.book n (.enter u) = some ⟨.lock k, t⟩ → Below k c
    · refine ⟨c, o, a, b, fun i hi li => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact d i hi li
      · exact h li
    · simp only [Classical.not_forall] at h
      obtain ⟨ln, k, t, hk, nb⟩ := h
      cases k with
      | none => exact absurd trivial nb
      | some k =>
        obtain ⟨w, ow⟩ := k
        obtain ⟨k', ek, cert, _⟩ := (g.kept n (on n ln)).locked u _ hk
        cases ek
        refine ⟨some (w, ow), ow, fun h => by simp at h, fun w' o' e => by cases e; exact ⟨rfl, cert w ow rfl⟩, fun i hi li k' t' hk' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · have x := d i hi li k' t' hk'
          cases k' with
          | none => trivial
          | some k' =>
            cases c with
            | none => exact absurd x id
            | some c => exact Nat.le_trans x (Nat.le_of_lt (Nat.lt_of_not_le nb))
        · rw [hk] at hk'
          cases hk'
          exact Nat.le_refl w

theorem heard_run {s t : State} (r : Run P all off conv who s t) (j : Nat) (p : Place) (e : Entry) (y : s.heard conv j p e) : t.heard conv j p e := by
  induction r with
  | refl => exact y
  | next _ b ih => exact b.heard_mono j p e ih

/-- All who answer are in `u` and nobody of them above, and they vote for `o` there: some have at `p`, none at another place than before. -/
structure Votes (P : Panel) (all : Prop) (off conv live : Nat → Bool) (u : Nat) (o : Outcome) (p : Nat → Place) (s : State) : Prop where
  good : Good P all off conv s
  within : ∀ i, live i = true → (s.book i (.enter u)).isSome
  above : ∀ i, live i = true → s.book i (.enter (u + 1)) = none
  so : ∀ i, live i = true → s.book i (p i) = none ∨ ∃ t, s.book i (p i) = some ⟨.vote o, t⟩

/-- One of them votes. `K`: something that stays true. -/
theorem Votes.one (L : Answering P off conv live) {u : Nat} {o : Outcome} {p : Place} (np : ∀ v, p ≠ .enter v) {s : State} (V : Votes P all off conv live u o (fun _ => p) s)
    {i : Nat} (li : live i = true) (law : s.book i p = none → ∀ r : Record, r.entry = .vote o → Law P all (s.heard conv) i (s.book i) r p) :
    ∃ t, Run P all off conv live s t ∧ Votes P all off conv live u o (fun _ => p) t ∧ (∃ n, t.book i p = some ⟨.vote o, n⟩) ∧
      (∀ j q, q ≠ p → t.book j q = s.book j q) ∧ ∀ j, (∃ n, s.book j p = some ⟨.vote o, n⟩) → ∃ n, t.book j p = some ⟨.vote o, n⟩ := by
  rcases V.so i li with free | h
  · obtain ⟨t, r, run, er, bk⟩ := writes (P := P) (all := all) (off := off) (conv := conv) 0 (L.lt i li) li (L.on i li) free fun r er _ => law free r er
    have other : ∀ j q, q ≠ p → t.book j q = s.book j q := fun j q ne => by
      rw [bk]; simp only; split
      · rename_i e; subst e; exact Book.set_other _ _ ne
      · rfl
    have mine : t.book i p = some ⟨.vote o, r.slot⟩ := by rw [bk]; simp only [ite_true]; rw [Book.set_same, ← er]
    have keep : ∀ j, (∃ n, s.book j p = some ⟨.vote o, n⟩) → ∃ n, t.book j p = some ⟨.vote o, n⟩ := fun j ⟨n, h⟩ => by
      by_cases e : j = i
      · subst e; exact ⟨_, mine⟩
      · exact ⟨n, by rw [bk]; simp only [e, ite_false]; exact h⟩
    refine ⟨t, run, ⟨V.good.run run, fun j lj => by rw [other j _ (np u).symm]; exact V.within j lj, fun j lj => by rw [other j _ (np (u + 1)).symm]; exact V.above j lj,
      fun j lj => ?_⟩, ⟨_, mine⟩, other, keep⟩
    by_cases e : j = i
    · subst e; exact .inr ⟨_, mine⟩
    · rcases V.so j lj with h | h
      · exact .inl (by rw [bk]; simp only [e, ite_false]; exact h)
      · exact .inr (keep j h)
  · exact ⟨s, .refl s, V, h, fun _ _ _ => rfl, fun _ h => h⟩

/-- **A panel never deadlocks.** From any state that is reached, whatever those off the rules said until then (`Run` by `fun _ => true`), those who answer
(`live`), `l` of them with the convicted, come to a decision by steps of their own (`Run` by `live`). An arbiter that is neither may be gone, or off the rules and not convicted. -/
theorem panel_never_deadlocks (L : Answering P off conv live) {now : Nat → Nat} {s : State} (r : Run P all off conv (fun _ => true) (State.begin now) s) :
    ∃ t o, Run P all off conv live s t ∧ Decided P (t.heard conv) o := by
  have g := (Good.begin (P := P) (all := all) (off := off) (conv := conv) now).run r
  obtain ⟨B, hB⟩ := g.bound
  -- A view above all, whose coordinator answers or is convicted.
  obtain ⟨j, hj, cj⟩ := exists_of_weight_pos (stake := fun _ => 1) (l := List.range P.m) (s := fun i => live i || conv i) (by
    have := L.enough; have := P.majority; unfold count at *; omega)
  have hj := List.mem_range.mp hj
  obtain ⟨u, hu, big⟩ : ∃ u, u + 1 = P.m * (B + 1) + j + 1 ∧ B < u + 1 := ⟨P.m * (B + 1) + j, rfl, by
    have : B + 1 ≤ P.m * (B + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega⟩
  have co : P.coord (u + 1) = j := by
    unfold Panel.coord; rw [hu, Nat.add_sub_cancel, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hj
  obtain ⟨t, r₁, a⟩ := climb L g hB (u + 1)
  obtain ⟨c, o, c₁, c₂, c₃⟩ := highest a.good L.on (u + 1) P.m
  have just : Justified P (t.heard conv) (u + 1) o := by
    refine ⟨c, c₁, c₂, L.all_say (fun i li => ?_) fun i ci => ⟨none, .inl ci, trivial⟩⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (a.within (Nat.succ_ne_zero u) i li)
    obtain ⟨k, ek, _⟩ := (a.good.kept i (L.on i li)).locked _ _ hx
    have hx : t.book i (.enter (u + 1)) = some ⟨.lock k, x.slot⟩ := by rw [hx, ← ek]
    exact ⟨k, .inr (.inl ⟨_, hx⟩), c₃ i (L.lt i li) li k _ hx⟩
  have V : Votes P all off conv live (u + 1) o (fun _ => .prepare (u + 1)) t :=
    ⟨a.good, a.within (Nat.succ_ne_zero u), fun i li => a.above i li _ (by omega), fun i li => .inl (a.fresh big i li).1⟩
  have freeA : ∀ i, live i = true → t.book i (.accept (u + 1)) = none := fun i li => (a.fresh big i li).2
  have may : ∀ {s : State} {i : Nat}, Run P all off conv live t s → Votes P all off conv live (u + 1) o (fun _ => .prepare (u + 1)) s → live i = true →
      (P.coord (u + 1) ≠ i → s.heard conv (P.coord (u + 1)) (.prepare (u + 1)) (.vote o)) → s.book i (.prepare (u + 1)) = none →
      ∀ r : Record, r.entry = .vote o → Law P all (s.heard conv) i (s.book i) r (.prepare (u + 1)) := fun run V li say _ r er =>
    ⟨V.within _ li, V.above _ li, o, er, (just.mono (heard_run run)).mono fun _ _ _ h => .inl h, say⟩
  -- The coordinator says it.
  obtain ⟨t₁, r₂, V₁, say, other⟩ : ∃ t₁, Run P all off conv live t t₁ ∧ Votes P all off conv live (u + 1) o (fun _ => .prepare (u + 1)) t₁ ∧
      t₁.heard conv j (.prepare (u + 1)) (.vote o) ∧ ∀ i q, q ≠ Place.prepare (u + 1) → t₁.book i q = t.book i q := by
    rcases Bool.or_eq_true_iff.mp cj with lj | cj
    · obtain ⟨t₁, r, V₁, ⟨n, h⟩, other, _⟩ := V.one L (by simp) lj (may (.refl t) V lj fun ne => absurd co ne)
      exact ⟨t₁, r, V₁, .inr (.inl ⟨n, h⟩), other⟩
    · exact ⟨t, .refl t, V, .inl cj, fun _ _ _ => rfl⟩
  -- Then all of them.
  obtain ⟨t₂, r₃, ⟨r₂', V₂, free₂⟩, prep⟩ := each (P := P) (all := all) (off := off) (conv := conv) (live := live)
    (Inv := fun s => Run P all off conv live t₁ s ∧ Votes P all off conv live (u + 1) o (fun _ => .prepare (u + 1)) s ∧ ∀ i, live i = true → s.book i (.accept (u + 1)) = none)
    (T := fun i s => ∃ n, s.book i (.prepare (u + 1)) = some ⟨.vote o, n⟩)
    (fun s i _ li ⟨run, V, free⟩ => by
      obtain ⟨t', r, V', h, other, keep⟩ := V.one L (by simp) li (may (r₂.trans run) V li fun _ => by rw [co]; exact heard_run run _ _ _ say)
      exact ⟨t', r, ⟨run.trans r, V', fun j lj => by rw [other j _ (by simp)]; exact free j lj⟩, h, keep⟩)
    ⟨.refl t₁, V₁, fun i li => by rw [other i _ (by simp)]; exact freeA i li⟩ P.m (Nat.le_refl _)
  have quorum : Enough P.l P.m fun j => t₂.heard conv j (.prepare (u + 1)) (.vote o) :=
    L.all_say (fun i li => .inr (.inl (prep i (L.lt i li) li))) fun i ci => .inl ci
  -- And all of them accept it.
  obtain ⟨t₃, r₄, _, acc⟩ := each (P := P) (all := all) (off := off) (conv := conv) (live := live)
    (Inv := fun s => Run P all off conv live t₂ s ∧ Votes P all off conv live (u + 1) o (fun _ => .accept (u + 1)) s)
    (T := fun i s => ∃ n, s.book i (.accept (u + 1)) = some ⟨.vote o, n⟩)
    (fun s i _ li ⟨run, V⟩ => by
      obtain ⟨t', r, V', h, _, keep⟩ := V.one L (by simp) li fun _ r er =>
        ⟨fun _ => V.within i li, V.above i li, o, er, quorum.mono fun j _ h => .inl (heard_run run _ _ _ h)⟩
      exact ⟨t', r, ⟨run.trans r, V'⟩, h, keep⟩)
    ⟨.refl t₂, V₂.good, V₂.within, V₂.above, fun i li => .inl (free₂ i li)⟩ P.m (Nat.le_refl _)
  exact ⟨t₃, o, (r₁.trans r₂).trans (r₃.trans r₄), u + 1, L.all_say (fun i li => .inr (.inl (acc i (L.lt i li) li))) fun i ci => .inl ci⟩

/-- **An arbiter that forked holds nobody up, nor one that is gone.** With `m = 4` and `l = 3` one of them may be either: the other three end the step, by one
outcome, and by a commit only if everybody's was there. With `l = m` an arbiter that is gone does hold everybody up, and one that is convicted does not. -/
theorem forked_arbiter_never_deadlocks_panel (cv : ∀ i, conv i = true → off i = true) (few : count P.m off ≤ P.m - P.s) (L : Answering P off conv live) {now : Nat → Nat}
    {s : State} (r : Run P all off conv (fun _ => true) (State.begin now) s) :
    ∃ t o, Run P all off conv live s t ∧ Decided P (t.heard conv) o ∧ (o = .commit → all) ∧ ∀ o', Decided P (t.heard conv) o' → o' = o := by
  obtain ⟨t, o, r', v, d⟩ := panel_never_deadlocks L r
  have F := (((Good.begin (P := P) (all := all) (off := off) (conv := conv) now).run r).run r').few cv few
  exact ⟨t, o, r', ⟨v, d⟩, fun e => by subst e; exact commit_is_shown F d, fun o' ⟨v', d'⟩ => panel_agrees F d' d⟩

end Runs

/-! ## A panel that is there -/

namespace Toy

/-- Four, of whom three decide. -/
def four : Panel := ⟨4, 3, by decide, by decide, fun _ => 10, 5⟩

def first : Nat → Bool := fun i => decide (i = 0)
def rest : Nat → Bool := fun i => decide (1 ≤ i ∧ i < 4)

/-- The first of four says a fail to somebody and is convicted, before anything is done, and the others end the step. -/
theorem the_first_forked : ∃ t o, Run four True first first rest ⟨fun _ _ => none, fun _ => 0, fun j q x => j = 0 ∧ q = .accept 7 ∧ x = .vote .fail⟩ t ∧
    Decided four (t.heard first) o := by
  have L : Answering four first first rest := ⟨fun i h => by simp only [rest, first, decide_eq_true_eq, decide_eq_false_iff_not] at *; omega,
    fun i h => by simp only [rest, decide_eq_true_eq] at h; exact h.2, by decide⟩
  have r : Run four True first first (fun _ => true) (State.begin fun _ => 0) ⟨fun _ _ => none, fun _ => 0, fun j q x => j = 0 ∧ q = .accept 7 ∧ x = .vote .fail⟩ := by
    have := Run.next (.refl _) (Step.lie (P := four) (all := True) (off := first) (conv := first) (who := fun _ => true) (State.begin fun _ => 0) 0 (.accept 7) (.vote .fail) rfl rfl)
    simpa [State.begin] using this
  obtain ⟨t, o, a, b, _⟩ := forked_arbiter_never_deadlocks_panel (fun _ h => h) (by decide) L r
  exact ⟨t, o, a, b⟩

/-- With one off the rules of three, two are no quorum that is safe; the same count of four and three is. -/
theorem numbers : count four.m first ≤ four.m - four.s ∧ (Panel.s ⟨3, 2, by decide, by decide, fun _ => 0, 0⟩ = 3) ∧ ∀ m (h : m < 2 * m), Panel.s ⟨m, m, Nat.le_refl _, h, fun _ => 0, 0⟩ = 1 :=
  ⟨by decide, rfl, fun m _ => by simp [Panel.s]⟩

end Toy

#assert_std_axioms price price_is_a_majority all_need_one Kept.write panel_agrees commit_is_shown Good.step panel_never_deadlocks forked_arbiter_never_deadlocks_panel
  Toy.the_first_forked Toy.numbers

end PanZk.Zkvm.ArbiterPanel
