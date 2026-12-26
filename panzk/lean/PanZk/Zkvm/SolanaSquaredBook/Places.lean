-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Hashing

/-!
# A tree in which no two keys share a place

A map from keys to digests, each the digest of a record that begins with its key (`Val`), under one root (`mapRoot`). A key's place is the
hash of the whole key (`placeOf`), 256 bits, read 32 at a time from the low end (`digit`). A tree has 32 levels. Where one key is at a
digit its record's digest is the leaf, and where there are more, the leaf is `H 0 T`, `T` being the root of a tree of them by the next digit (`cell`).

A leaf of one kind is not one of the other, since no record's digest is of a block that begins with zero. The place is a hash since keys
are chosen freely: to share a digit with a key costs 2^32 hashes, two of them 2^64.

* `place_inj`: two keys with one place are a collision.
* `put_opens`: what a prover shows of one key (`Put`) is what the map has there, and carries any other record of that key to the
  root of the map with it put there; or `Broken`.
* `put_of`: each key can be shown, there or not, and put, whatever other keys the map has.
* `whole_inj`: one root is of one map.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-- The place of the key numbered `i`. -/
def placeOf (H : Comp) (i : Nat) : Nat := (H Dg.zero (dgOf i)).nat

def digit (q p : Nat) : Nat := p / 2 ^ (32 * q) % 2 ^ 32

theorem digit_lt (q p : Nat) : digit q p < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos _)

/-- `v` is the digest of a record of the key numbered `i`. -/
def Val (H : Comp) (Q : Asked) (i : Nat) (v : Dg) : Prop :=
  i < 2 ^ 256 ∧ ∃ R : List Dg, R.head? = some (dgOf i) ∧ 2 ≤ R.length ∧ ChainIn H Q Dg.zero R ∧ v = chain H R

theorem Val.last {i : Nat} {v : Dg} (h : Val H Q i v) (nb : ¬ Broken H Q) : ∃ a b, a ≠ Dg.zero ∧ Q a b ∧ v = H a b := by
  obtain ⟨_, R, _, l, hR, rfl⟩ := h
  rcases List.eq_nil_or_concat R with rfl | ⟨S, x, rfl⟩
  · simp at l
  · rw [List.concat_eq_append] at hR l ⊢
    obtain ⟨h₁, h₂⟩ := ChainIn.append.1 hR
    refine ⟨chain H S, x, chain_ne_zero nb h₁ ?_, h₂.1, by simp only [chain, chainFrom_append]; rfl⟩
    rintro rfl; simp at l

theorem Val.ne_zero {i : Nat} {v : Dg} (h : Val H Q i v) (nb : ¬ Broken H Q) : v ≠ Dg.zero := by
  obtain ⟨a, b, _, q, rfl⟩ := h.last nb
  exact block_ne_zero nb q

theorem Val.asked {i : Nat} {v : Dg} (h : Val H Q i v) : Q Dg.zero (dgOf i) := by
  obtain ⟨_, R, hh, _, hR, _⟩ := h
  cases R with
  | nil => cases hh
  | cons x l => obtain rfl := Option.some.inj hh; exact hR.1

/-- One digest is of one key. -/
theorem Val.key {i j : Nat} {v : Dg} (h : Val H Q i v) (h' : Val H Q j v) (nb : ¬ Broken H Q) : i = j := by
  obtain ⟨li, R, hh, _, hR, e⟩ := h
  obtain ⟨lj, S, hh', _, hS, e'⟩ := h'
  have := chain_eq nb hR hS (e.symm.trans e')
  subst this
  rw [← nat_dgOf li, ← nat_dgOf lj, Option.some.inj (hh.symm.trans hh')]

theorem place_inj (nb : ¬ Broken H Q) {i j : Nat} (hi : i < 2 ^ 256) (hj : j < 2 ^ 256) (qi : Q Dg.zero (dgOf i)) (qj : Q Dg.zero (dgOf j))
    (e : placeOf H i = placeOf H j) : i = j := by
  have := (block_inj nb qi qj (Dg.nat_inj e)).2
  rw [← nat_dgOf hi, ← nat_dgOf hj, this]

theorem eq_of_digits {p p' : Nat} (hp : p < 2 ^ 256) (hp' : p' < 2 ^ 256) (h : ∀ q < 8, digit q p = digit q p') : p = p' := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide); have h5 := h 5 (by decide); have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  simp only [digit, Nat.reduceMul, Nat.reducePow, Nat.div_one] at *
  omega

/-- The keys of `f` whose digit `q` is `d`. -/
def only (H : Comp) (q d : Nat) (f : Nat → Dg) : Nat → Dg := fun i => if digit q (placeOf H i) = d then f i else Dg.zero

/-- The one key of `f` is `i`. -/
def Sole (f : Nat → Dg) (i : Nat) : Prop := f i ≠ Dg.zero ∧ ∀ j, f j ≠ Dg.zero → j = i
def Two (f : Nat → Dg) : Prop := ∃ i j, i ≠ j ∧ f i ≠ Dg.zero ∧ f j ≠ Dg.zero

open Classical in
/-- What the keys of `f`, which share their digits before `q`, are as one leaf; `n` digits are left. -/
noncomputable def cell (H : Comp) : Nat → Nat → (Nat → Dg) → Dg
  | n, q, f =>
    if h : ∃ i, Sole f i then f h.choose
    else if Two f then
      match n with
      | 0 => Dg.zero
      | n + 1 => H Dg.zero (treeRoot H 32 fun d => cell H n (q + 1) (only H q d f))
    else Dg.zero

/-- The tree of the keys of `f` by their digit `q`. -/
noncomputable def level (H : Comp) (n q : Nat) (f : Nat → Dg) : Dg := treeRoot H 32 fun d => cell H n (q + 1) (only H q d f)

/-- **The root of the map `f`.** -/
noncomputable def mapRoot (H : Comp) (f : Nat → Dg) : Dg := level H 7 0 f

/-- The blocks of the trees under a leaf were asked. -/
def CellIn (H : Comp) (Q : Asked) : Nat → Nat → (Nat → Dg) → Prop
  | 0, _, _ => True
  | n + 1, q, f => Two f → Q Dg.zero (level H n q f) ∧ TreeIn H Q 32 (fun d => cell H n (q + 1) (only H q d f)) ∧
      ∀ d, CellIn H Q n (q + 1) (only H q d f)

/-- The blocks of the map's root were asked, and its values are of records of their keys. -/
structure WholeIn (H : Comp) (Q : Asked) (f : Nat → Dg) : Prop where
  vals : ∀ i, f i ≠ Dg.zero → Val H Q i (f i)
  tree : TreeIn H Q 32 (fun d => cell H 7 1 (only H 0 d f))
  cells : ∀ d, CellIn H Q 7 1 (only H 0 d f)

/-! ## A leaf's three forms -/

theorem cell_sole {n q i : Nat} {f : Nat → Dg} (h : Sole f i) : cell H n q f = f i := by
  have e : ∃ i, Sole f i := ⟨i, h⟩
  unfold cell
  rw [dite_eq_left e, h.2 _ e.choose_spec.1]

theorem not_sole {f : Nat → Dg} (h : Two f) : ¬ ∃ i, Sole f i := by
  rintro ⟨k, _, s⟩
  obtain ⟨i, j, ne, hi, hj⟩ := h
  exact ne ((s i hi).trans (s j hj).symm)

theorem cell_two {n q : Nat} {f : Nat → Dg} (h : Two f) : cell H (n + 1) q f = H Dg.zero (level H n q f) := by
  unfold cell
  rw [dite_eq_right (not_sole h), ite_eq_left h]; rfl

theorem cell_none {n q : Nat} {f : Nat → Dg} (h : ∀ i, f i = Dg.zero) : cell H n q f = Dg.zero := by
  unfold cell
  rw [dite_eq_right (by rintro ⟨i, s, _⟩; exact s (h i)), ite_eq_right (by rintro ⟨i, _, _, s, _⟩; exact s (h i))]

theorem forms (f : Nat → Dg) : (∀ i, f i = Dg.zero) ∨ (∃ i, Sole f i) ∨ Two f := by
  by_cases h : ∀ i, f i = Dg.zero
  · exact .inl h
  · obtain ⟨i, hi⟩ := Classical.not_forall.1 h
    by_cases s : ∀ j, f j ≠ Dg.zero → j = i
    · exact .inr (.inl ⟨i, hi, s⟩)
    · obtain ⟨j, hj⟩ := Classical.not_forall.1 s
      obtain ⟨a, b⟩ := Classical.not_imp.1 hj
      exact .inr (.inr ⟨j, i, b, a, hi⟩)

/-- The keys of `f` have the digits of the place `p` before `q`. -/
def KeysUnder (H : Comp) (q p : Nat) (f : Nat → Dg) : Prop := ∀ i, f i ≠ Dg.zero → ∀ r < q, digit r (placeOf H i) = digit r p

theorem only_ne {q d i : Nat} {f : Nat → Dg} (h : only H q d f i ≠ Dg.zero) : digit q (placeOf H i) = d ∧ f i ≠ Dg.zero := by
  unfold only at h
  split at h
  · exact ⟨by assumption, h⟩
  · exact absurd rfl h

theorem KeysUnder.only {q p : Nat} {f : Nat → Dg} (h : KeysUnder H q p f) : KeysUnder H (q + 1) p (only H q (digit q p) f) := by
  intro i hi r hr
  obtain ⟨e, n⟩ := only_ne hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hr with l | rfl
  · exact h i n r l
  · exact e

theorem only_set {q d i : Nat} {f : Nat → Dg} {w : Dg} :
    only H q d (set f i w) = if digit q (placeOf H i) = d then set (only H q d f) i w else only H q d f := by
  funext j
  by_cases e : digit q (placeOf H i) = d
  · rw [ite_eq_left e]; unfold only set
    by_cases s : j = i
    · subst s; simp [e]
    · simp [s]
  · rw [ite_eq_right e]; unfold only set
    by_cases s : j = i
    · subst s; simp [e]
    · simp [s]

theorem cells_set {n q i : Nat} {f : Nat → Dg} {w : Dg} :
    (fun d => cell H n (q + 1) (only H q d (set f i w))) =
      set (fun d => cell H n (q + 1) (only H q d f)) (digit q (placeOf H i)) (cell H n (q + 1) (set (only H q (digit q (placeOf H i)) f) i w)) := by
  funext d
  rw [only_set]
  unfold set
  by_cases e : d = digit q (placeOf H i)
  · subst e; simp
  · simp [e, Ne.symm e]

theorem set_self {f : Nat → Dg} {i : Nat} {w : Dg} : set f i w i = w := by simp [set]
theorem set_else {f : Nat → Dg} {i j : Nat} {w : Dg} (h : j ≠ i) : set f i w j = f j := by simp [set, h]

theorem vals_set {f : Nat → Dg} {i : Nat} {w : Dg} (h : ∀ j, f j ≠ Dg.zero → Val H Q j (f j)) (hw : Val H Q i w) :
    ∀ j, set f i w j ≠ Dg.zero → Val H Q j (set f i w j) := by
  intro j hj
  by_cases e : j = i
  · subst e; rw [set_self]; exact hw
  · rw [set_else e] at hj ⊢; exact h j hj

theorem vals_only {f : Nat → Dg} {q d : Nat} (h : ∀ j, f j ≠ Dg.zero → Val H Q j (f j)) : ∀ j, only H q d f j ≠ Dg.zero → Val H Q j (only H q d f j) := by
  intro j hj
  obtain ⟨e, n⟩ := only_ne hj
  rw [show only H q d f j = f j by simp [only, e]]; exact h j n

/-- A tree in which one key is alone. -/
def lone (i : Nat) (v : Dg) : Nat → Dg := set (fun _ => Dg.zero) i v

theorem lone_ne {i j : Nat} {v : Dg} (h : lone i v j ≠ Dg.zero) : j = i := by
  by_cases e : j = i
  · exact e
  · exact absurd (by simp [lone, set, e]) h

theorem not_two_lone {i : Nat} {v : Dg} : ¬ Two (lone i v) := fun ⟨_, _, ne, a, b⟩ => ne ((lone_ne a).trans (lone_ne b).symm)

theorem not_two_only {q d : Nat} {f : Nat → Dg} (h : ¬ Two f) : ¬ Two (only H q d f) :=
  fun ⟨i, j, ne, a, b⟩ => h ⟨i, j, ne, (only_ne a).2, (only_ne b).2⟩

theorem CellIn.of_not_two {n q : Nat} {f : Nat → Dg} (h : ¬ Two f) : CellIn H Q n q f := by
  cases n with
  | zero => trivial
  | succ n => exact fun t => absurd t h

theorem cells_lone {n q i : Nat} {v : Dg} (hv : v ≠ Dg.zero) :
    (fun d => cell H n (q + 1) (only H q d (lone i v))) = set (fun _ => Dg.zero) (digit q (placeOf H i)) v := by
  funext d
  by_cases e : d = digit q (placeOf H i)
  · subst e
    have s : Sole (only H q (digit q (placeOf H i)) (lone i v)) i :=
      ⟨by simpa [only, lone, set] using hv, fun j hj => lone_ne (only_ne hj).2⟩
    rw [cell_sole s]; simp [only, lone, set]
  · rw [cell_none fun j => ?_]
    · simp [set, e]
    · by_cases z : only H q d (lone i v) j = Dg.zero
      · exact z
      · obtain ⟨a, b⟩ := only_ne z
        obtain rfl := lone_ne b
        exact absurd a.symm e

/-! ## What a prover shows -/

/-- **What is shown of the leaf over the key numbered `i`**, whose digits before `q` were used: under it the key has `v`, zero where it is not there, and with `w` there instead the leaf
`u` is `u'`. The leaf is the key's own; or it is of more keys and has the tree `T`; or another key `j` is there alone, and the two get a tree. -/
inductive Rises (H : Comp) (Q : Asked) (i : Nat) (v w : Dg) : Nat → Dg → Dg → Prop where
  | here (q : Nat) : Rises H Q i v w q v w
  | down (q : Nat) (T T' u u' : Dg) (sibs : List Dg) (len : sibs.length = 32) (old : Path H Q sibs (digit q (placeOf H i)) u T)
      (new : Path H Q sibs (digit q (placeOf H i)) u' T') (hT : Q Dg.zero T) (hT' : Q Dg.zero T') (rest : Rises H Q i v w (q + 1) u u') :
      Rises H Q i v w q (H Dg.zero T) (H Dg.zero T')
  | split (q j : Nat) (x T T' u u' : Dg) (sibs : List Dg) (more : q < 8) (absent : v = Dg.zero) (is : Val H Q j x)
      (alone : T = treeRoot H 32 (set (fun _ => Dg.zero) (digit q (placeOf H j)) x)) (asked : TreeIn H Q 32 (set (fun _ => Dg.zero) (digit q (placeOf H j)) x))
      (len : sibs.length = 32) (old : Path H Q sibs (digit q (placeOf H i)) u T) (new : Path H Q sibs (digit q (placeOf H i)) u' T')
      (hT' : Q Dg.zero T') (rest : Rises H Q i v w (q + 1) u u') : Rises H Q i v w q x (H Dg.zero T')

theorem two_set {f : Nat → Dg} {i : Nat} {w : Dg} (h : Two f) (hw : w ≠ Dg.zero) : Two (set f i w) := by
  obtain ⟨a, b, ne, ha, hb⟩ := h
  have keep : ∀ j, f j ≠ Dg.zero → set f i w j ≠ Dg.zero := fun j hj => by
    by_cases e : j = i
    · subst e; rw [set_self]; exact hw
    · rw [set_else e]; exact hj
  exact ⟨a, b, ne, keep a ha, keep b hb⟩

/-- One level: a path of 32 from the leaf over the key to the root of the level's tree. -/
theorem level_opens (nb : ¬ Broken H Q) {n q i : Nat} {f : Nat → Dg} {u u' T T' v w : Dg} {sibs : List Dg}
    (tree : TreeIn H Q 32 (fun d => cell H n (q + 1) (only H q d f))) (cells : ∀ d, CellIn H Q n (q + 1) (only H q d f))
    (len : sibs.length = 32) (old : Path H Q sibs (digit q (placeOf H i)) u T) (new : Path H Q sibs (digit q (placeOf H i)) u' T')
    (is : T = level H n q f)
    (ih : u = cell H n (q + 1) (only H q (digit q (placeOf H i)) f) → v = only H q (digit q (placeOf H i)) f i ∧
      u' = cell H n (q + 1) (set (only H q (digit q (placeOf H i)) f) i w) ∧ CellIn H Q n (q + 1) (set (only H q (digit q (placeOf H i)) f) i w)) :
    v = f i ∧ T' = level H n q (set f i w) ∧ TreeIn H Q 32 (fun d => cell H n (q + 1) (only H q d (set f i w))) ∧
      ∀ d, CellIn H Q n (q + 1) (only H q d (set f i w)) := by
  have tree' := tree
  rw [← len] at tree'
  obtain ⟨_, eu, er, ht⟩ := path_opens nb tree' old new (by rw [is, level, len])
  rw [len] at er ht
  obtain ⟨ev, eu', hc⟩ := ih eu
  subst eu'
  refine ⟨by rw [ev]; simp [only], ?_, ?_, fun d => ?_⟩
  · rw [er, level, cells_set]
  · rw [cells_set]; exact ht
  · rw [only_set]
    split
    · rename_i e; subst e; exact hc
    · exact cells d

/-- **What is shown of a key is so, and puts what it says**, under any leaf. -/
theorem Rises.opens (nb : ¬ Broken H Q) {i : Nat} {v w : Dg} (hv : v = Dg.zero ∨ Val H Q i v) (hw : Val H Q i w) {q : Nat} {u u' : Dg}
    (h : Rises H Q i v w q u u') : ∀ {n : Nat} {f : Nat → Dg}, q + n = 8 → (∀ j, f j ≠ Dg.zero → Val H Q j (f j)) → KeysUnder H q (placeOf H i) f →
      CellIn H Q n q f → u = cell H n q f → v = f i ∧ u' = cell H n q (set f i w) ∧ CellIn H Q n q (set f i w) := by
  have w0 := hw.ne_zero nb
  induction h with
  | here q =>
    intro n f hn vals fits cells e
    have alone : (∀ j, f j ≠ Dg.zero → j = i) → v = f i → v = f i ∧ w = cell H n q (set f i w) ∧ CellIn H Q n q (set f i w) := fun o ev => by
      have s : Sole (set f i w) i := ⟨by rw [set_self]; exact w0, fun j hj => by
        by_cases e : j = i
        · exact e
        · rw [set_else e] at hj; exact o j hj⟩
      exact ⟨ev, by rw [cell_sole s, set_self], .of_not_two fun t => not_sole t ⟨i, s⟩⟩
    rcases forms f with z | ⟨j, s⟩ | t
    · rw [cell_none z] at e
      exact alone (fun j hj => absurd (z j) hj) (e.trans (z i).symm)
    · rw [cell_sole s] at e
      rcases hv with rfl | hv
      · exact absurd e.symm s.1
      · have vj := vals j s.1
        rw [← e] at vj
        obtain rfl := hv.key vj nb
        exact alone s.2 e
    · cases n with
      | zero =>
        obtain ⟨a, b, ne, ha, hb⟩ := t
        refine absurd ?_ ne
        refine place_inj nb (vals a ha).1 (vals b hb).1 (vals a ha).asked (vals b hb).asked (eq_of_digits (Dg.nat_lt _) (Dg.nat_lt _) fun r hr => ?_)
        exact (fits a ha r (by omega)).trans (fits b hb r (by omega)).symm
      | succ n =>
        rw [cell_two t] at e
        have q0 := (cells t).1
        rcases hv with rfl | hv
        · exact absurd e.symm (block_ne_zero nb q0)
        · obtain ⟨a, b, a0, qa, ev⟩ := hv.last nb
          exact absurd (block_inj nb qa q0 (ev.symm.trans e)).1 a0
  | down q T T' u u' sibs len old new hT hT' rest ih =>
    intro n f hn vals fits cells e
    rcases forms f with z | ⟨j, s⟩ | t
    · rw [cell_none z] at e; exact absurd e (block_ne_zero nb hT)
    · rw [cell_sole s] at e
      obtain ⟨a, b, a0, qa, ev⟩ := (vals j s.1).last nb
      exact absurd (block_inj nb hT qa (e.trans ev)).1.symm a0
    · cases n with
      | zero =>
        obtain ⟨a, b, ne, ha, hb⟩ := t
        refine absurd ?_ ne
        refine place_inj nb (vals a ha).1 (vals b hb).1 (vals a ha).asked (vals b hb).asked (eq_of_digits (Dg.nat_lt _) (Dg.nat_lt _) fun r hr => ?_)
        exact (fits a ha r (by omega)).trans (fits b hb r (by omega)).symm
      | succ n =>
        rw [cell_two t] at e
        obtain ⟨q0, tree, below⟩ := cells t
        have is := (block_inj nb hT q0 e).2
        obtain ⟨ev, eT, tr, cs⟩ := level_opens nb tree below len old new is (ih (by omega) (vals_only vals) fits.only (below _))
        have t' := two_set (i := i) t w0
        exact ⟨ev, by rw [cell_two t', eT], fun _ => ⟨by rw [← eT]; exact hT', tr, cs⟩⟩
  | split q j x T T' u u' sibs more absent is alone asked len old new hT' rest ih =>
    intro n f hn vals fits cells e
    subst absent
    have x0 := is.ne_zero nb
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rcases forms f with z | ⟨k, s⟩ | t
    · rw [cell_none z] at e; exact absurd e x0
    · rw [cell_sole s] at e
      have vk := vals k s.1
      rw [← e] at vk
      obtain rfl := is.key vk nb
      have ef : f = lone j x := by
        funext a
        by_cases ea : a = j
        · subst ea; simp [lone, set, e]
        · rw [show lone j x a = Dg.zero by simp [lone, set, ea]]
          exact Classical.byContradiction fun h => ea (s.2 a h)
      have nt : ¬ Two f := by rw [ef]; exact not_two_lone
      have lv := cells_lone (H := H) (n := n) (q := q) (i := j) x0
      rw [← ef] at lv
      obtain ⟨ev, eT, tr, cs⟩ := level_opens nb (by rw [lv]; exact asked) (fun d => .of_not_two (not_two_only nt)) len old new
        (by rw [alone, level, lv]) (ih (by omega) (vals_only vals) fits.only (.of_not_two (not_two_only nt)))
      have ne : i ≠ j := by rintro rfl; exact x0 (e.trans ev.symm)
      have t' : Two (set f i w) := ⟨i, j, ne, by rw [set_self]; exact w0, by rw [set_else ne.symm]; exact s.1⟩
      exact ⟨ev, by rw [cell_two t', eT], fun _ => ⟨by rw [← eT]; exact hT', tr, cs⟩⟩
    · rw [cell_two t] at e
      obtain ⟨a, b, a0, qa, ex⟩ := is.last nb
      exact absurd (block_inj nb qa (cells t).1 (ex.symm.trans e)).1 a0

/-- **What is shown of a key under a root.** It has `v`, zero where it is not there, and with `w` there instead the root `r` is `r'`. -/
def Put (H : Comp) (Q : Asked) (i : Nat) (v w r r' : Dg) : Prop :=
  ∃ (u u' : Dg) (sibs : List Dg), sibs.length = 32 ∧ Path H Q sibs (digit 0 (placeOf H i)) u r ∧ Path H Q sibs (digit 0 (placeOf H i)) u' r' ∧ Rises H Q i v w 1 u u'

/-- **A put opens the map, and writes it, at one key.** -/
theorem put_opens (nb : ¬ Broken H Q) {i : Nat} {f : Nat → Dg} {v w r r' : Dg} (hv : v = Dg.zero ∨ Val H Q i v) (hw : Val H Q i w) (h : Put H Q i v w r r')
    (hin : WholeIn H Q f) (e : r = mapRoot H f) : v = f i ∧ r' = mapRoot H (set f i w) ∧ WholeIn H Q (set f i w) := by
  obtain ⟨u, u', sibs, len, old, new, rises⟩ := h
  have fits : KeysUnder H 0 (placeOf H i) f := fun _ _ r hr => absurd hr (Nat.not_lt_zero r)
  obtain ⟨ev, eT, tr, cs⟩ := level_opens nb hin.tree hin.cells len old new e (rises.opens nb hv hw rfl (vals_only hin.vals) fits.only (hin.cells _))
  exact ⟨ev, eT, ⟨vals_set hin.vals hw, tr, cs⟩⟩

/-! ## Found -/

/-- `Rises` of what is there and stays: the record `v` is under the leaf, `n` trees down. What the vault on Solana reads (`ESCAPE`). -/
inductive Found (H : Comp) (Q : Asked) (i : Nat) (v : Dg) : Nat → Dg → Prop where
  | here (q : Nat) : Found H Q i v q v
  | down (q : Nat) (T u : Dg) (sibs : List Dg) (len : sibs.length = 32) (path : Path H Q sibs (digit q (placeOf H i)) u T) (hT : Q Dg.zero T)
      (rest : Found H Q i v (q + 1) u) : Found H Q i v q (H Dg.zero T)

/-- The record `v` of the key numbered `i` is in the map with the root `r`. -/
def FoundIn (H : Comp) (Q : Asked) (i : Nat) (v r : Dg) : Prop :=
  ∃ (u : Dg) (sibs : List Dg), sibs.length = 32 ∧ Path H Q sibs (digit 0 (placeOf H i)) u r ∧ Found H Q i v 1 u

theorem Found.rises {i q : Nat} {v u : Dg} (h : Found H Q i v q u) : Rises H Q i v v q u u := by
  induction h with
  | here q => exact .here q
  | down q T u sibs len path hT _ ih => exact .down q T T u u sibs len path path hT hT ih

theorem FoundIn.put {i : Nat} {v r : Dg} : FoundIn H Q i v r → Put H Q i v v r r
  | ⟨u, sibs, len, path, found⟩ => ⟨u, u, sibs, len, path, path, found.rises⟩

theorem found_opens (nb : ¬ Broken H Q) {i : Nat} {f : Nat → Dg} {v r : Dg} (hv : Val H Q i v) (h : FoundIn H Q i v r) (hin : WholeIn H Q f) (e : r = mapRoot H f) : f i = v :=
  (put_opens nb (.inr hv) hv h.put hin e).1.symm

/-- **What the map has is found.** -/
theorem cell_found {i : Nat} : ∀ {n q : Nat} {f : Nat → Dg}, q + n = 8 → ¬ Broken H Q → (∀ j, f j ≠ Dg.zero → Val H Q j (f j)) → KeysUnder H q (placeOf H i) f →
    CellIn H Q n q f → f i ≠ Dg.zero → Found H Q i (f i) q (cell H n q f) := by
  intro n
  induction n with
  | zero =>
    intro q f hn nb vals fits _ hi
    obtain rfl : q = 8 := by omega
    rcases forms f with z | ⟨j, s⟩ | ⟨a, b, ne, ha, hb⟩
    · exact absurd (z i) hi
    · obtain rfl := s.2 i hi; rw [cell_sole s]; exact .here 8
    · refine absurd (place_inj nb (vals a ha).1 (vals b hb).1 (vals a ha).asked (vals b hb).asked (eq_of_digits (Dg.nat_lt _) (Dg.nat_lt _) fun r hr => ?_)) ne
      exact (fits a ha r hr).trans (fits b hb r hr).symm
  | succ n ih =>
    intro q f hn nb vals fits cells hi
    rcases forms f with z | ⟨j, s⟩ | t
    · exact absurd (z i) hi
    · obtain rfl := s.2 i hi; rw [cell_sole s]; exact .here q
    · obtain ⟨q0, tree, below⟩ := cells t
      obtain ⟨sibs, len, path⟩ := path_in 32 _ (digit q (placeOf H i)) (digit_lt _ _) tree
      have me : only H q (digit q (placeOf H i)) f i = f i := by simp [only]
      have rest := ih (q := q + 1) (f := only H q (digit q (placeOf H i)) f) (by omega) nb (vals_only vals) fits.only (below _) (by rw [me]; exact hi)
      rw [me] at rest
      rw [cell_two t]; exact .down q _ _ sibs len path q0 rest

theorem whole_found (nb : ¬ Broken H Q) {f : Nat → Dg} (hin : WholeIn H Q f) {i : Nat} (hi : f i ≠ Dg.zero) : FoundIn H Q i (f i) (mapRoot H f) := by
  have fits : KeysUnder H 0 (placeOf H i) f := fun _ _ r hr => absurd hr (Nat.not_lt_zero r)
  obtain ⟨sibs, len, path⟩ := path_in 32 _ (digit 0 (placeOf H i)) (digit_lt _ _) hin.tree
  have me : only H 0 (digit 0 (placeOf H i)) f i = f i := by simp [only]
  have rest := cell_found (n := 7) (q := 1) (f := only H 0 (digit 0 (placeOf H i)) f) rfl nb (vals_only hin.vals) fits.only (hin.cells _) (by rw [me]; exact hi)
  rw [me] at rest
  exact ⟨_, sibs, len, path, rest⟩

/-- The root of a map of the blocks asked of which none is broken is one that a put opens: what it was. -/
theorem put_was (nb : ¬ Broken H Q) {i : Nat} {f : Nat → Dg} {v w r r' : Dg} (hin : WholeIn H Q f) (e : r = mapRoot H f) (hv : v = Dg.zero ∨ Val H Q i v) (hw : Val H Q i w)
    (h : Put H Q i v w r r') : v = f i := (put_opens nb hv hw h hin e).1

/-- Two values at the end of paths of one length, to one root. -/
theorem path_unique (nb : ¬ Broken H Q) : ∀ {l m : List Dg} {i : Nat} {v w r : Dg}, l.length = m.length → Path H Q l i v r → Path H Q m i w r → v = w
  | [], [], _, _, _, _, _, ⟨_, a⟩, ⟨_, b⟩ => a.trans b.symm
  | s :: l, t :: m, i, v, w, r, e, p, q => by
    simp only [Path] at p q
    have e : l.length = m.length := by simpa using e
    by_cases o : i % 2 = 1
    · rw [ite_eq_left o] at p q; exact (block_inj nb p.1 q.1 (path_unique nb e p.2 q.2)).2
    · rw [ite_eq_right o] at p q; exact (block_inj nb p.1 q.1 (path_unique nb e p.2 q.2)).1

theorem Found.unique (nb : ¬ Broken H Q) {i : Nat} {v w : Dg} (hv : Val H Q i v) (hw : Val H Q i w) {q : Nat} {u : Dg} (h : Found H Q i v q u) (h' : Found H Q i w q u) : v = w := by
  have apart : ∀ {x T : Dg}, Val H Q i x → Q Dg.zero T → x ≠ H Dg.zero T := fun hx hT e => by
    obtain ⟨a, b, a0, qa, ev⟩ := hx.last nb
    exact a0 (block_inj nb qa hT (ev.symm.trans e)).1
  induction h with
  | here q => cases h' with
    | here => rfl
    | down _ _ _ _ _ _ hT _ => exact absurd rfl (apart hv hT)
  | down q T u sibs len path hT rest ih =>
    generalize e : H Dg.zero T = x at h'
    cases h' with
    | here => exact absurd e.symm (apart hw hT)
    | down _ T' u' sibs' len' path' hT' rest' =>
      obtain rfl := (block_inj nb hT hT' e).2
      obtain rfl := path_unique nb (len.trans len'.symm) path path'
      exact ih rest'

/-- **One key has one record under one root.** -/
theorem found_unique (nb : ¬ Broken H Q) {i : Nat} {v w r : Dg} (hv : Val H Q i v) (hw : Val H Q i w) : FoundIn H Q i v r → FoundIn H Q i w r → v = w
  | ⟨u, s, len, p, a⟩, ⟨u', s', len', p', b⟩ => by
    obtain rfl := path_unique nb (len.trans len'.symm) p p'
    exact a.unique nb hv hw b

/-! ## Two maps under one root -/

/-- The keys of `f` have the same digits before `q`. -/
def Alike (H : Comp) (q : Nat) (f : Nat → Dg) : Prop := ∀ i j, f i ≠ Dg.zero → f j ≠ Dg.zero → ∀ r < q, digit r (placeOf H i) = digit r (placeOf H j)

theorem Alike.only {q d : Nat} {f : Nat → Dg} (h : Alike H q f) : Alike H (q + 1) (only H q d f) := by
  intro i j hi hj r hr
  obtain ⟨ei, ni⟩ := only_ne hi
  obtain ⟨ej, nj⟩ := only_ne hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hr with l | rfl
  · exact h i j ni nj r l
  · exact ei.trans ej.symm

theorem Alike.not_two (nb : ¬ Broken H Q) {f : Nat → Dg} (vals : ∀ j, f j ≠ Dg.zero → Val H Q j (f j)) (h : Alike H 8 f) : ¬ Two f := by
  rintro ⟨a, b, ne, ha, hb⟩
  exact ne (place_inj nb (vals a ha).1 (vals b hb).1 (vals a ha).asked (vals b hb).asked (eq_of_digits (Dg.nat_lt _) (Dg.nat_lt _) (h a b ha hb)))

theorem level_inj (nb : ¬ Broken H Q) {n q : Nat} {f g : Nat → Dg} (tf : TreeIn H Q 32 (fun d => cell H n (q + 1) (only H q d f)))
    (tg : TreeIn H Q 32 (fun d => cell H n (q + 1) (only H q d g))) (e : level H n q f = level H n q g)
    (ih : ∀ d, cell H n (q + 1) (only H q d f) = cell H n (q + 1) (only H q d g) → only H q d f = only H q d g) : f = g := by
  funext i
  have := congrFun (ih _ (tree_inj nb tf tg e _ (digit_lt q (placeOf H i)))) i
  simpa [only] using this

theorem cell_inj (nb : ¬ Broken H Q) : ∀ {n q : Nat} {f g : Nat → Dg}, q + n = 8 → (∀ j, f j ≠ Dg.zero → Val H Q j (f j)) → (∀ j, g j ≠ Dg.zero → Val H Q j (g j)) →
    Alike H q f → Alike H q g → CellIn H Q n q f → CellIn H Q n q g → cell H n q f = cell H n q g → f = g := by
  intro n
  induction n with
  | zero =>
    intro q f g hn vf vg af ag _ _ e
    obtain rfl : q = 8 := by omega
    have one := af.not_two nb vf
    have one' := ag.not_two nb vg
    rcases forms f with z | ⟨i, s⟩ | t <;> rcases forms g with z' | ⟨j, s'⟩ | t'
    · funext a; rw [z, z']
    · rw [cell_none z, cell_sole s'] at e; exact absurd e.symm s'.1
    · exact absurd t' one'
    · rw [cell_none z', cell_sole s] at e; exact absurd e s.1
    · rw [cell_sole s, cell_sole s'] at e
      have vi := vf i s.1
      rw [e] at vi
      obtain rfl := vi.key (vg j s'.1) nb
      funext a
      by_cases ea : a = i
      · subst ea; exact e
      · rw [Classical.byContradiction fun h => ea (s.2 a h), Classical.byContradiction fun h => ea (s'.2 a h)]
    · exact absurd t' one'
    all_goals exact absurd t one
  | succ n ih =>
    intro q f g hn vf vg af ag cf cg e
    have apart : ∀ {f g : Nat → Dg}, (∀ j, f j ≠ Dg.zero → Val H Q j (f j)) → CellIn H Q (n + 1) q g → ∀ {i}, Sole f i → Two g → f i ≠ H Dg.zero (level H n q g) :=
      fun vf cg i s t e => by
        obtain ⟨a, b, a0, qa, ev⟩ := (vf i s.1).last nb
        exact a0 (block_inj nb qa (cg t).1 (ev.symm.trans e)).1
    rcases forms f with z | ⟨i, s⟩ | t <;> rcases forms g with z' | ⟨j, s'⟩ | t'
    · funext a; rw [z, z']
    · rw [cell_none z, cell_sole s'] at e; exact absurd e.symm s'.1
    · rw [cell_none z, cell_two t'] at e; exact absurd e.symm (block_ne_zero nb (cg t').1)
    · rw [cell_none z', cell_sole s] at e; exact absurd e s.1
    · rw [cell_sole s, cell_sole s'] at e
      have vi := vf i s.1
      rw [e] at vi
      obtain rfl := vi.key (vg j s'.1) nb
      funext a
      by_cases ea : a = i
      · subst ea; exact e
      · rw [Classical.byContradiction fun h => ea (s.2 a h), Classical.byContradiction fun h => ea (s'.2 a h)]
    · rw [cell_sole s, cell_two t'] at e; exact absurd e (apart vf cg s t')
    · rw [cell_none z', cell_two t] at e; exact absurd e (block_ne_zero nb (cf t).1)
    · rw [cell_sole s', cell_two t] at e; exact absurd e.symm (apart vg cf s' t)
    · rw [cell_two t, cell_two t'] at e
      obtain ⟨qf, tf, bf⟩ := cf t
      obtain ⟨qg, tg, bg⟩ := cg t'
      exact level_inj nb tf tg (block_inj nb qf qg e).2 fun d => ih (by omega) (vals_only vf) (vals_only vg) af.only ag.only (bf d) (bg d)

/-- **One root is of one map.** -/
theorem whole_inj (nb : ¬ Broken H Q) {f g : Nat → Dg} (hf : WholeIn H Q f) (hg : WholeIn H Q g) (e : mapRoot H f = mapRoot H g) : f = g := by
  have all : ∀ f : Nat → Dg, Alike H 0 f := fun _ _ _ _ _ r hr => absurd hr (Nat.not_lt_zero r)
  exact level_inj nb hf.tree hg.tree e fun d => cell_inj nb rfl (vals_only hf.vals) (vals_only hg.vals) (all f).only (all g).only (hf.cells d) (hg.cells d)

/-! ## Nobody is in the way -/

theorem cellIn_all : ∀ (n q : Nat) (f : Nat → Dg), CellIn H All n q f
  | 0, _, _ => trivial
  | n + 1, _, _ => fun _ => ⟨trivial, treeIn_all 32 _, fun _ => cellIn_all n _ _⟩

theorem level_of {n q i : Nat} {f : Nat → Dg} {w : Dg}
    (h : ∃ u', Rises H All i (f i) w (q + 1) (cell H n (q + 1) (only H q (digit q (placeOf H i)) f)) u') :
    ∃ (sibs : List Dg) (u u' T' : Dg), sibs.length = 32 ∧ Path H All sibs (digit q (placeOf H i)) u (level H n q f) ∧ Path H All sibs (digit q (placeOf H i)) u' T' ∧
      Rises H All i (f i) w (q + 1) u u' := by
  obtain ⟨u', r⟩ := h
  obtain ⟨sibs, len, p, p'⟩ := path_of (H := H) 32 (fun d => cell H n (q + 1) (only H q d f)) (digit q (placeOf H i)) (digit_lt _ _)
  exact ⟨sibs, _, u', _, len, p, p' u', r⟩

/-- **A key can be shown under any leaf, there or not, and put**, if no other key there has its whole place. -/
theorem rises_of {i : Nat} (w : Dg) : ∀ {n q : Nat} {f : Nat → Dg}, q + n = 8 → (∀ j, f j ≠ Dg.zero → Val H All j (f j)) →
    (∀ j, f j ≠ Dg.zero → placeOf H j = placeOf H i → j = i) → KeysUnder H q (placeOf H i) f → ∃ u', Rises H All i (f i) w q (cell H n q f) u' := by
  intro n
  induction n with
  | zero =>
    intro q f hn vals free fits
    obtain rfl : q = 8 := by omega
    have me : ∀ j, f j ≠ Dg.zero → j = i := fun j hj => free j hj (eq_of_digits (Dg.nat_lt _) (Dg.nat_lt _) (fits j hj))
    refine ⟨w, ?_⟩
    by_cases z : f i = Dg.zero
    · have all : ∀ j, f j = Dg.zero := fun j => Classical.byContradiction fun h => h (by rw [me j h]; exact z)
      rw [cell_none all, z]; exact .here 8
    · rw [cell_sole ⟨z, me⟩]; exact .here 8
  | succ n ih =>
    intro q f hn vals free fits
    have sub : ∃ u', Rises H All i (f i) w (q + 1) (cell H n (q + 1) (only H q (digit q (placeOf H i)) f)) u' := by
      have := ih (q := q + 1) (f := only H q (digit q (placeOf H i)) f) (by omega) (vals_only vals) (fun j hj => free j (only_ne hj).2) fits.only
      simpa [only] using this
    rcases forms f with z | ⟨j, s⟩ | t
    · exact ⟨w, by rw [cell_none z, z i]; exact .here q⟩
    · by_cases ji : j = i
      · subst ji; exact ⟨w, by rw [cell_sole s]; exact .here q⟩
      · obtain ⟨sibs, u, u', T', len, p, p', r⟩ := level_of sub
        have z : f i = Dg.zero := Classical.byContradiction fun h => ji (s.2 i h).symm
        have ef : f = lone j (f j) := by
          funext a
          by_cases ea : a = j
          · subst ea; simp [lone, set]
          · rw [show lone j (f j) a = Dg.zero by simp [lone, set, ea]]
            exact Classical.byContradiction fun h => ea (s.2 a h)
        have lv : level H n q f = treeRoot H 32 (set (fun _ => Dg.zero) (digit q (placeOf H j)) (f j)) := by
          have := cells_lone (H := H) (n := n) (q := q) (i := j) s.1
          rw [← ef] at this
          rw [level, this]
        exact ⟨_, by rw [cell_sole s]; exact .split q j (f j) _ T' u u' sibs (by omega) z (vals j s.1) lv (treeIn_all 32 _) len p p' trivial r⟩
    · obtain ⟨sibs, u, u', T', len, p, p', r⟩ := level_of sub
      exact ⟨_, by rw [cell_two t]; exact .down q _ T' u u' sibs len p p' trivial trivial r⟩

/-- **Nobody is in the way**: whatever keys the map has, a key can be shown, there or not, and put, but for a key that is another and whose hash is the same. -/
theorem put_of {f : Nat → Dg} (i : Nat) (w : Dg) (vals : ∀ j, f j ≠ Dg.zero → Val H All j (f j)) (free : ∀ j, f j ≠ Dg.zero → placeOf H j = placeOf H i → j = i) :
    ∃ r', Put H All i (f i) w (mapRoot H f) r' := by
  have fits : KeysUnder H 0 (placeOf H i) f := fun _ _ r hr => absurd hr (Nat.not_lt_zero r)
  have := rises_of (H := H) (i := i) w (n := 7) (q := 1) (f := only H 0 (digit 0 (placeOf H i)) f) rfl (vals_only vals) (fun j hj => free j (only_ne hj).2) fits.only
  obtain ⟨sibs, u, u', T', len, p, p', r⟩ := level_of (n := 7) (q := 0) (f := f) (by simpa [only] using this)
  exact ⟨T', u, u', sibs, len, p, p', r⟩

#assert_std_axioms place_inj Rises.opens put_opens found_opens found_unique whole_found whole_inj put_of

end PanZk.Zkvm.SolanaSquared.Book
