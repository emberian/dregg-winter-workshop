-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# Taking one entry out of a packed Merkle table

A table of fewer than `2 ^ d` entries is committed to by the root of the tree of depth `d` with the entries at its first leaves and `z` at the
others. Whoever takes the entry at `at_` out of it has the later entries each move one place down. Between the two roots everything before
`at_` stays, so a program can compute both from one *frontier*: for each bit of `at_` that is set, one node over a block of entries before it.

The frontier comes from the prover and nothing says that it is of the table. `take_sound` needs no such premise: when the frontier with the
taken entry and the later ones gives the root of a table, then the taken entry is that table's at that place, the later ones are all of its later
ones, and the frontier with the later ones alone gives the root of the table without the entry. Or two of the pairs that were hashed on the two
sides differ and have the same hash (`Clash`, which names them).

The later entries must not be `z`. A leaf that is `z` is one that is not there, so a prover could else say that there are more entries than there are, and a
table that has none left would be committed to as one that has some (`tooth_a_zero_entry_hides_that_the_table_is_empty`).

`push` and `finish` are what the regions `flow_collect_push` and `flow_collect_finalize` of `SolanaSquaredPool5FlowCollect` compute.
-/

namespace PanZk.Pool.PackedTable

set_option autoImplicit false

variable {D : Type} (node : D → D → D)

/-- The layer above the leaves `f`. -/
def above (f : Nat → D) (i : Nat) : D := node (f (2 * i)) (f (2 * i + 1))

/-- The root of the tree of depth `d` with the leaves `f`. -/
def root : Nat → (Nat → D) → D
  | 0, f => f 0
  | d + 1, f => root d (above node f)

/-- The pairs hashed for it. -/
def asks : Nat → (Nat → D) → List (D × D)
  | 0, _ => []
  | d + 1, f => (List.range (2 ^ d)).map (fun i => (f (2 * i), f (2 * i + 1))) ++ asks d (above node f)

/-- The left child of node `i` above the leaves `g`, which are there from `at_` on: `s` stands for the one before. -/
def left (s : D) (at_ : Nat) (g : Nat → D) (i : Nat) : D := if 2 * i < at_ then s else g (2 * i)

def aboveFrom (s : D) (at_ : Nat) (g : Nat → D) (i : Nat) : D := node (left s at_ g i) (g (2 * i + 1))

/-- The root by the frontier `slots` (lowest first) of the leaves before `at_`, and the leaves `g` from there on. -/
def spine (z : D) : Nat → List D → Nat → (Nat → D) → D
  | 0, _, _, g => g 0
  | d + 1, slots, at_, g => spine z d slots.tail (at_ / 2) (aboveFrom node (slots.headD z) at_ g)

/-- The pairs hashed for it. -/
def spineAsks (z : D) : Nat → List D → Nat → (Nat → D) → List (D × D)
  | 0, _, _, _ => []
  | d + 1, slots, at_, g =>
    (List.range (2 ^ d)).map (fun i => (left (slots.headD z) at_ g i, g (2 * i + 1))) ++
      spineAsks z d slots.tail (at_ / 2) (aboveFrom node (slots.headD z) at_ g)

/-- A pair of the first list and one of the second that differ and have the same hash. -/
def Clash (a b : List (D × D)) : Prop := ∃ x ∈ a, ∃ y ∈ b, x ≠ y ∧ node x.1 x.2 = node y.1 y.2

variable {node}

theorem Clash.mono {a b a' b' : List (D × D)} (h : Clash node a b) (ha : ∀ x ∈ a, x ∈ a') (hb : ∀ x ∈ b, x ∈ b') : Clash node a' b' :=
  let ⟨x, hx, y, hy, h⟩ := h
  ⟨x, ha x hx, y, hb y hy, h⟩

/-- Compare the two finite traces. Repeating an identical input is allowed.
This is a reference check on the enumerated trees, outside the frontier program. -/
def hasClash [DecidableEq D] (node : D → D → D) (a b : List (D × D)) : Bool :=
  a.any fun x => b.any fun y => decide (x ≠ y ∧ node x.1 x.2 = node y.1 y.2)

theorem hasClash_iff [DecidableEq D] (a b : List (D × D)) :
    hasClash node a b = true ↔ Clash node a b := by
  simp only [hasClash, List.any_eq_true, decide_eq_true_eq, Clash]

theorem no_clash_of_consistent [DecidableEq D] {a b : List (D × D)}
    (ok : hasClash node a b = false) : ¬ Clash node a b :=
  fun h => Bool.false_ne_true (ok.symm.trans ((hasClash_iff a b).2 h))

theorem root_congr {f g : Nat → D} : ∀ {d : Nat}, (∀ i, i < 2 ^ d → f i = g i) → root node d f = root node d g
  | 0, h => h 0 (by simp)
  | d + 1, h => by
    refine root_congr (d := d) fun i hi => ?_
    rw [Nat.pow_succ] at h
    simp only [above, h (2 * i) (by omega), h (2 * i + 1) (by omega)]

/-- **The frontier of an equal root is the table's.** -/
theorem root_eq_spine {z : D} : ∀ (d : Nat) (slots : List D) (at_ : Nat) (f g : Nat → D), at_ < 2 ^ d →
    root node d f = spine node z d slots at_ g →
    Clash node (asks node d f) (spineAsks node z d slots at_ g) ∨
      ((∀ i, at_ ≤ i → i < 2 ^ d → f i = g i) ∧
        ∀ h, spine node z d slots at_ h = root node d (fun i => if i < at_ then f i else h i))
  | 0, _, at_, f, g, lt, e => by
    have a0 : at_ = 0 := by simpa using lt
    subst a0
    refine .inr ⟨fun i _ hi => ?_, fun h => by simp [spine, root]⟩
    obtain rfl : i = 0 := by simpa using hi
    exact e
  | d + 1, slots, at_, f, g, lt, e => by
    have lt' : at_ / 2 < 2 ^ d := by rw [Nat.pow_succ] at lt; omega
    rcases root_eq_spine d slots.tail (at_ / 2) (above node f) (aboveFrom node (slots.headD z) at_ g) lt' e with c | ⟨same, any⟩
    · exact .inl (c.mono (fun _ h => List.mem_append_right _ h) fun _ h => List.mem_append_right _ h)
    · by_cases all : ∀ i, at_ / 2 ≤ i → i < 2 ^ d → f (2 * i) = left (slots.headD z) at_ g i ∧ f (2 * i + 1) = g (2 * i + 1)
      · refine .inr ⟨fun i hi h2 => ?_, fun h => ?_⟩
        · rw [Nat.pow_succ] at h2
          obtain ⟨l, r⟩ := all (i / 2) (by omega) (by omega)
          rcases Nat.mod_two_eq_zero_or_one i with p | p
          · rw [show 2 * (i / 2) = i by omega, left, ite_eq_right (by omega), show 2 * (i / 2) = i by omega] at l
            exact l
          · rw [show 2 * (i / 2) + 1 = i by omega] at r
            exact r
        · show spine node z d slots.tail (at_ / 2) (aboveFrom node (slots.headD z) at_ h) = _
          rw [any, root]
          refine root_congr fun i hi => ?_
          show (if i < at_ / 2 then above node f i else aboveFrom node (slots.headD z) at_ h i) =
            node (if 2 * i < at_ then f (2 * i) else h (2 * i)) (if 2 * i + 1 < at_ then f (2 * i + 1) else h (2 * i + 1))
          by_cases b : i < at_ / 2
          · rw [ite_eq_left b, ite_eq_left (by omega), ite_eq_left (by omega)]; rfl
          · rw [ite_eq_right b, ite_eq_right (show ¬ 2 * i + 1 < at_ by omega), aboveFrom, left]
            by_cases c : 2 * i < at_
            · have l := (all i (by omega) hi).1
              rw [left, ite_eq_left c] at l
              rw [ite_eq_left c, ite_eq_left c, l]
            · rw [ite_eq_right c, ite_eq_right c]
      · refine .inl ?_
        have ⟨i, hi⟩ := Classical.not_forall.1 all
        simp only [Classical.not_imp] at hi
        obtain ⟨h1, h2, ne⟩ := hi
        refine ⟨(f (2 * i), f (2 * i + 1)), List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 h2, rfl⟩),
          (left (slots.headD z) at_ g i, g (2 * i + 1)), List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 h2, rfl⟩), ?_, same i h1 h2⟩
        intro eq
        exact ne ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩

/-! ## What a run computes -/

variable (node)

/-- The frontier after one more leaf: at the lowest bit of the count that is not set the carry is kept, and below it the slots are joined to it. -/
def push (z : D) : Nat → Nat → D → List D → List D
  | 0, _, _, _ => []
  | d + 1, n, c, slots =>
    if n % 2 = 1 then z :: push z d (n / 2) (node (slots.headD z) c) slots.tail else c :: slots.tail

/-- The root of a frontier of `n` leaves, where `acc` is the node to its right and `emp` one over nothing. -/
def finish (z : D) : Nat → Nat → List D → D → D → D
  | 0, _, _, acc, _ => acc
  | d + 1, n, slots, acc, emp =>
    finish z d (n / 2) slots.tail (if n % 2 = 1 then node (slots.headD z) acc else node acc emp) (node emp emp)

/-- Push the leaves `g at_, g (at_ + 1), ...`, `n` of them. -/
def pushes (z : D) (d at_ : Nat) (g : Nat → D) : Nat → List D → List D
  | 0, slots => slots
  | n + 1, slots => push node z d (at_ + n) (g (at_ + n)) (pushes z d at_ g n slots)

variable {node}

private theorem pushes_layer {z s : D} {d at_ : Nat} {g : Nat → D} {slots : List D} : ∀ n,
    ∃ t, pushes node z (d + 1) at_ g n (s :: slots) =
        t :: pushes node z d (at_ / 2) (aboveFrom node s at_ g) ((at_ + n) / 2 - at_ / 2) slots ∧
      ((at_ + n) % 2 = 1 → t = left s at_ g ((at_ + n) / 2))
  | 0 => by
    refine ⟨s, by simp [pushes], fun h => ?_⟩
    rw [left, ite_eq_left (by omega)]
  | n + 1 => by
    obtain ⟨t, e, ht⟩ := pushes_layer (z := z) (s := s) (d := d) (at_ := at_) (g := g) (slots := slots) n
    rw [pushes, e, push]
    by_cases p : (at_ + n) % 2 = 1
    · refine ⟨z, ?_, fun h => by omega⟩
      rw [ite_eq_left p, List.headD_cons, List.tail_cons, ht p,
        show (at_ + (n + 1)) / 2 - at_ / 2 = ((at_ + n) / 2 - at_ / 2) + 1 by omega, pushes,
        show at_ / 2 + ((at_ + n) / 2 - at_ / 2) = (at_ + n) / 2 by omega]
      have r : aboveFrom node s at_ g ((at_ + n) / 2) = node (left s at_ g ((at_ + n) / 2)) (g (at_ + n)) := by
        rw [aboveFrom, show 2 * ((at_ + n) / 2) + 1 = at_ + n by omega]
      rw [r]
    · refine ⟨g (at_ + n), ?_, fun _ => ?_⟩
      · rw [ite_eq_right p, List.tail_cons, show (at_ + (n + 1)) / 2 = (at_ + n) / 2 by omega]
      · rw [left, ite_eq_right (by omega), show 2 * ((at_ + (n + 1)) / 2) = at_ + n by omega]

/-- **A run computes the root by the frontier**: the leaves `g` pushed, and nothing after them. -/
theorem finish_pushes {z : D} : ∀ (d at_ n : Nat) (slots : List D) (g : Nat → D) (emp : D), slots.length = d → at_ + n < 2 ^ d →
    (∀ j, at_ + n < j → g j = emp) →
    finish node z d (at_ + n) (pushes node z d at_ g n slots) (g (at_ + n)) emp = spine node z d slots at_ g
  | 0, at_, n, _, g, emp, _, lt, _ => by
    have : at_ + n = 0 := by simpa using lt
    rw [this]; rfl
  | d + 1, at_, n, [], _, _, len, _, _ => by simp at len
  | d + 1, at_, n, s :: slots, g, emp, len, lt, rest => by
    obtain ⟨t, e, ht⟩ := pushes_layer (node := node) (z := z) (s := s) (d := d) (at_ := at_) (g := g) (slots := slots) n
    rw [Nat.pow_succ] at lt
    have acc : (if (at_ + n) % 2 = 1 then node t (g (at_ + n)) else node (g (at_ + n)) emp) = aboveFrom node s at_ g ((at_ + n) / 2) := by
      by_cases p : (at_ + n) % 2 = 1
      · rw [ite_eq_left p, ht p, aboveFrom, show 2 * ((at_ + n) / 2) + 1 = at_ + n by omega]
      · rw [ite_eq_right p, aboveFrom, left, ite_eq_right (by omega), show 2 * ((at_ + n) / 2) = at_ + n by omega, rest (at_ + n + 1) (by omega)]
    rw [e, finish, List.headD_cons, List.tail_cons, acc, spine, List.headD_cons, List.tail_cons]
    have ih := finish_pushes (z := z) d (at_ / 2) ((at_ + n) / 2 - at_ / 2) slots (aboveFrom node s at_ g) (node emp emp)
      (by simpa using len) (by omega) (fun j hj => by
        rw [aboveFrom, left, ite_eq_right (by omega), rest _ (by omega), rest _ (by omega)])
    rw [show at_ / 2 + ((at_ + n) / 2 - at_ / 2) = (at_ + n) / 2 by omega] at ih
    exact ih

/-! ## Tables -/

/-- The leaves of a table. -/
def leaves (z : D) (l : List D) (i : Nat) : D := l.getD i z

variable (node) in
/-- What a table is committed to by. -/
def commit (z : D) (d : Nat) (l : List D) : D := root node d (leaves z l)

/-- The leaves `l` from `at_` on. -/
def from_ (z : D) (at_ : Nat) (l : List D) (i : Nat) : D := l.getD (i - at_) z

private theorem from_after {z : D} {at_ : Nat} {l : List D} {j : Nat} (h : at_ + l.length < j) : from_ z at_ l j = z := by
  rw [from_, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

private theorem from_end {z : D} (at_ : Nat) (l : List D) : from_ z at_ l (at_ + l.length) = z := by
  rw [from_, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

variable (node) in
/-- Push the leaves `l`, the first as number `n`. -/
def pushAll (z : D) (d : Nat) : Nat → List D → List D → List D
  | _, [], slots => slots
  | n, x :: l, slots => pushAll z d (n + 1) l (push node z d n x slots)

theorem pushAll_snoc {z : D} {d : Nat} {x : D} : ∀ (l : List D) (n : Nat) (slots : List D),
    pushAll node z d n (l ++ [x]) slots = push node z d (n + l.length) x (pushAll node z d n l slots)
  | [], _, _ => rfl
  | y :: l, n, slots => by
    rw [List.cons_append, pushAll, pushAll_snoc l, pushAll, List.length_cons, show n + 1 + l.length = n + (l.length + 1) by omega]

theorem pushAll_eq {z : D} {d at_ : Nat} {l slots : List D} : ∀ i, i ≤ l.length →
    pushAll node z d at_ (l.take i) slots = pushes node z d at_ (from_ z at_ l) i slots
  | 0, _ => rfl
  | i + 1, h => by
    rw [List.take_succ_eq_append_getElem (by omega), pushAll_snoc, pushAll_eq i (by omega), pushes, List.length_take, Nat.min_eq_left (by omega), from_,
      show at_ + i - at_ = i by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl

variable (node) in
/-- The root that a run ends with, that pushes `l` onto the frontier of `at_` leaves. -/
def ran (z : D) (d at_ : Nat) (slots l : List D) : D :=
  finish node z d (at_ + l.length) (pushAll node z d at_ l slots) z z

theorem ran_spine {z : D} {d at_ : Nat} {slots l : List D} (len : slots.length = d) (lt : at_ + l.length < 2 ^ d) :
    ran node z d at_ slots l = spine node z d slots at_ (from_ z at_ l) := by
  have h := finish_pushes (node := node) (z := z) d at_ l.length slots (from_ z at_ l) z len lt fun j hj => from_after hj
  rwa [from_end, ← pushAll_eq l.length (Nat.le_refl _), List.take_length] at h

/-- **An accepted removal is of the entry at that place, and leaves the table without it.** `t` is any table without a `z` whose commitment the first run
ends with. Else a pair that `t`'s commitment hashes and one that the run hashes clash. -/
theorem take_sound {z : D} {d at_ : Nat} {slots t later : List D} {x : D} (len : slots.length = d) (lt : at_ + (later.length + 1) < 2 ^ d)
    (short : t.length < 2 ^ d) (whole : ∀ y ∈ t, y ≠ z) (real : ∀ y ∈ later, y ≠ z) (hx : x ≠ z)
    (before : ran node z d at_ slots (x :: later) = commit node z d t) :
    (∃ early, early.length = at_ ∧ t = early ++ x :: later ∧ ran node z d at_ slots later = commit node z d (early ++ later)) ∨
      Clash node (asks node d (leaves z t)) (spineAsks node z d slots at_ (from_ z at_ (x :: later))) := by
  rw [ran_spine len lt] at before
  rcases root_eq_spine d slots at_ (leaves z t) (from_ z at_ (x :: later)) (by omega) before.symm with c | ⟨same, any⟩
  · exact .inr c
  refine .inl ?_
  have is : ∀ i, i < (x :: later).length → t.getD (at_ + i) z = (x :: later).getD i z := fun i hi => by
    have h := same (at_ + i) (by omega) (by simp only [List.length_cons] at hi; omega)
    rwa [from_, show at_ + i - at_ = i by omega] at h
  have notz : ∀ i, i < (x :: later).length → (x :: later).getD i z ≠ z := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rcases List.mem_cons.1 (List.getElem_mem hi) with e | m
    · exact fun h => hx (e ▸ h)
    · exact real _ m
  have size : t.length = at_ + (later.length + 1) := by
    rcases Nat.lt_trichotomy t.length (at_ + (later.length + 1)) with h | h | h
    · refine absurd ?_ (notz later.length (by simp))
      rw [← is later.length (by simp), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    · exact h
    · have e := same (at_ + (later.length + 1)) (by omega) lt
      rw [show later.length + 1 = (x :: later).length from rfl, from_end, leaves, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa using h)] at e
      exact absurd e (whole _ (List.getElem_mem _))
  have drop : t.drop at_ = x :: later := by
    apply List.ext_getElem (by simp [size])
    intro i h1 h2
    have e := is i h2
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem (by simp only [List.length_cons] at h2; omega)] at e
    rw [List.getElem_drop]; exact e
  have taken : (t.take at_).length = at_ := by rw [List.length_take]; omega
  refine ⟨t.take at_, taken, by rw [← drop, List.take_append_drop], ?_⟩
  rw [ran_spine len (by omega), any, commit]
  refine root_congr fun i _ => ?_
  show _ = (t.take at_ ++ later).getD i z
  by_cases b : i < at_
  · rw [ite_eq_left b, leaves, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getElem?_take_of_lt b]
  · rw [ite_eq_right b, from_, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), taken]

/-- When the commitment and the submitted spine agree on the inputs of
each shared digest, removal is exact. No property of any other hash call is needed. -/
theorem take_checked [DecidableEq D] {z : D} {d at_ : Nat} {slots t later : List D} {x : D}
    (len : slots.length = d) (lt : at_ + (later.length + 1) < 2 ^ d)
    (short : t.length < 2 ^ d) (whole : ∀ y ∈ t, y ≠ z) (real : ∀ y ∈ later, y ≠ z) (hx : x ≠ z)
    (before : ran node z d at_ slots (x :: later) = commit node z d t)
    (ok : hasClash node (asks node d (leaves z t))
      (spineAsks node z d slots at_ (from_ z at_ (x :: later))) = false) :
    ∃ early, early.length = at_ ∧ t = early ++ x :: later ∧
      ran node z d at_ slots later = commit node z d (early ++ later) :=
  (take_sound len lt short whole real hx before).resolve_right (no_clash_of_consistent ok)

/-- A different suffix at an accepted root exhibits a clash on the actual two traces. -/
theorem clash_of_wrong_suffix {z : D} {d at_ : Nat} {slots t later : List D} {x : D}
    (len : slots.length = d) (lt : at_ + (later.length + 1) < 2 ^ d)
    (short : t.length < 2 ^ d) (whole : ∀ y ∈ t, y ≠ z) (real : ∀ y ∈ later, y ≠ z) (hx : x ≠ z)
    (before : ran node z d at_ slots (x :: later) = commit node z d t)
    (wrong : t.drop at_ ≠ x :: later) :
    Clash node (asks node d (leaves z t)) (spineAsks node z d slots at_ (from_ z at_ (x :: later))) := by
  refine (take_sound len lt short whole real hx before).resolve_left ?_
  rintro ⟨early, el, rfl, _⟩
  exact wrong (by rw [List.drop_left' el])

/-- On a one-entry table both traces ask for the same pair. This
removal passes the check even for a non-injective node function. -/
theorem single_entry_checked [DecidableEq D] (z x : D) (hx : x ≠ z) :
    ∃ early, early.length = 0 ∧ [x] = early ++ [x] ∧
      ran node z 1 0 [z] [] = commit node z 1 (early ++ []) := by
  refine take_checked (later := []) (x := x) rfl (by simp) (by simp)
    (by simpa using hx) (by simp) hx rfl ?_
  change hasClash node [(x,z)] [(x,z)] = false
  simp [hasClash]

/-- **Why a later entry must not be `z`.** A table has the one entry `x`. A run that says a `z` follows it begins with the table's root, and after it the run counts one
entry under the root of the table that has none. -/
#tooth tooth_a_zero_entry_hides_that_the_table_is_empty : ∀ {D : Type} (node : D → D → D) (z x : D) (d : Nat), 2 < 2 ^ d →
    ran node z d 0 (List.replicate d z) [x, z] = commit node z d [x] ∧ ran node z d 0 (List.replicate d z) [z] = commit node z d [] := by
  intro D node z x d lt
  have low : ∀ (d : Nat) (g : Nat → D), spine node z d (List.replicate d z) 0 g = root node d g := by
    intro d
    induction d with
    | zero => intro g; rfl
    | succ d ih =>
      intro g
      rw [spine, List.replicate_succ, List.tail_cons, show 0 / 2 = 0 from rfl, ih, root]
      exact root_congr fun i _ => by simp [aboveFrom, left, above]
  have none (l : List D) (i : Nat) (h : l.length ≤ i) : l.getD i z = z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl
  constructor
  · rw [ran_spine (by simp) (by simpa using lt), low, commit]
    refine root_congr fun i _ => ?_
    match i with
    | 0 => rfl
    | 1 => rfl
    | i + 2 => exact (none [x, z] _ (by simp)).trans (none [x] _ (by simp)).symm
  · rw [ran_spine (by simp) (by simp only [List.length_cons, List.length_nil]; omega), low, commit]
    refine root_congr fun i _ => ?_
    match i with
    | 0 => rfl
    | i + 1 => exact (none [z] _ (by simp)).trans (none [] _ (by simp)).symm

#assert_std_axioms hasClash_iff no_clash_of_consistent take_checked clash_of_wrong_suffix single_entry_checked
#assert_std_axioms root_eq_spine finish_pushes ran_spine take_sound tooth_a_zero_entry_hides_that_the_table_is_empty

end PanZk.Pool.PackedTable
