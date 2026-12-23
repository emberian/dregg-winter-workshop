-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms

/-! # `Dsig.Compiler.Wqo`: when a specializer that watches its history must stop

A relation is a well-quasi-order here when every infinite sequence has an earlier element related to a
later one. Reflexivity and transitivity are not asked for: the stopping argument does not use them.

* `Wqo.product`, `Wqo.finite_key`, `Wqo.higman`: closure under pairs, equality of a key with finitely
  many values, and Higman's lemma for the subword relation.
* `homeoEmbed_wqo`: Kruskal's theorem for the homeomorphic embedding of trees whose tags lie below a bound,
  by the minimal bad sequence argument of Nash-Williams.
* `badExt_wf`: extending a history by an element that no earlier one is related to is a well-founded step.

`Dsig.Compiler.LoopSupercompile` drives a loop until a configuration embeds an earlier one. -/

namespace Dsig.Compiler.Wqo

set_option autoImplicit false

variable {α β : Type}

/-- Some earlier element of the sequence is related to a later one. -/
def Good (R : α → α → Prop) (f : Nat → α) : Prop := ∃ i j, i < j ∧ R (f i) (f j)

/-- Every infinite sequence is good. -/
def Wqo (R : α → α → Prop) : Prop := ∀ f : Nat → α, Good R f

theorem Wqo.mono {R S : α → α → Prop} (w : Wqo R) (h : ∀ a b, R a b → S a b) : Wqo S :=
  fun f => let ⟨i, j, lt, r⟩ := w f; ⟨i, j, lt, h _ _ r⟩

theorem Wqo.pullback {R : β → β → Prop} (w : Wqo R) (g : α → β) :
    Wqo (fun a b => R (g a) (g b)) :=
  fun f => w (fun i => g (f i))

private def Increasing (u : Nat → Nat) : Prop := ∀ ⦃i j⦄, i < j → u i < u j

private theorem increasing_of_succ {u : Nat → Nat} (h : ∀ i, u i < u (i+1)) : Increasing u := by
  intro i j lt
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with a | rfl
    · exact Nat.lt_trans (ih a) (h j)
    · exact h i

private theorem enumerate {P : Nat → Prop} (h : ∀ n, ∃ k, n ≤ k ∧ P k) :
    ∃ u, Increasing u ∧ ∀ n, P (u n) := by
  let u : Nat → Nat := Nat.rec (h 0).choose (fun _ k => (h (k+1)).choose)
  exact ⟨u, increasing_of_succ (fun i => (h (u i + 1)).choose_spec.1),
    fun n => by
      cases n with
      | zero => exact (h 0).choose_spec.2
      | succ i => exact (h (u i+1)).choose_spec.2⟩

/-- A sequence over a finite list takes one value infinitely often. -/
private theorem monoColor (L : List α) (f : Nat → α) (mem : ∀ i, f i ∈ L) :
    ∃ a u, Increasing u ∧ ∀ i, f (u i) = a := by
  classical
  induction L generalizing f with
  | nil => exact absurd (mem 0) (List.not_mem_nil)
  | cons a L ih =>
    by_cases h : ∀ n, ∃ k, n ≤ k ∧ f k = a
    · obtain ⟨u, hu, hf⟩ := enumerate h
      exact ⟨a, u, hu, hf⟩
    · simp only [Classical.not_forall, not_exists, not_and] at h
      obtain ⟨n, hn⟩ := h
      obtain ⟨b, u, hu, hb⟩ := ih (fun i => f (n+i)) fun i =>
        (List.mem_cons.mp (mem _)).resolve_left (hn _ (by omega))
      exact ⟨b, fun i => n + u i, fun _ _ lt => Nat.add_lt_add_left (hu lt) _, hb⟩

/-- Infinite two-colour Ramsey thinning. Each row keeps a monochromatic tail of
the row before it, and the diagonal colour occurs infinitely often. -/
private theorem homogeneous (P : Nat → Nat → Prop) :
    ∃ u, Increasing u ∧ ((∀ i j, i < j → P (u i) (u j)) ∨
                          (∀ i j, i < j → ¬ P (u i) (u j))) := by
  classical
  let color i j := decide (P i j)
  have thin (r : Nat → Nat) := monoColor [true, false] (fun k => color (r 0) (r (k+1)))
    (fun _ => by cases color _ _ <;> simp)
  let pick r := (thin r).choose_spec.choose
  let rows : Nat → Nat → Nat := Nat.rec (fun i : Nat => i) (fun _ r i => r (pick r i + 1))
  let diag i := rows i 0
  have inc (n : Nat) : Increasing (rows n) := by
    induction n with
    | zero => exact fun _ _ h => h
    | succ n ih => exact fun _ _ h => ih (Nat.succ_lt_succ ((thin _).choose_spec.choose_spec.1 h))
  have later (i j : Nat) (h : i < j) (k : Nat) :
      rows i 0 < rows j k ∧ color (rows i 0) (rows j k) = (thin (rows i)).choose := by
    induction j generalizing k with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt | rfl
      · exact ih lt (pick (rows j) k + 1)
      · exact ⟨inc i (Nat.zero_lt_succ _), (thin _).choose_spec.choose_spec.2 k⟩
  obtain ⟨c, u, hu, hc⟩ := monoColor [true, false] (fun i => (thin (rows i)).choose)
    (fun i => by cases (thin (rows i)).choose <;> simp)
  refine ⟨fun i => diag (u i), fun _ _ h => (later _ _ (hu h) 0).1, ?_⟩
  have eqc i j (h : i < j) := (later _ _ (hu h) 0).2.trans (hc i)
  cases c with
  | false => exact Or.inr fun i j h => of_decide_eq_false (eqc i j h)
  | true => exact Or.inl fun i j h => of_decide_eq_true (eqc i j h)

theorem Wqo.product {R : α → α → Prop} {S : β → β → Prop} (r : Wqo R) (s : Wqo S) :
    Wqo (fun (a b : α × β) => R a.1 b.1 ∧ S a.2 b.2) := by
  intro f
  obtain ⟨u, hu, yes | no⟩ := homogeneous fun i j => R (f i).1 (f j).1
  · obtain ⟨i, j, h, q⟩ := s fun k => (f (u k)).2
    exact ⟨_, _, hu h, yes i j h, q⟩
  · obtain ⟨i, j, h, q⟩ := r fun k => (f (u k)).1
    exact False.elim (no i j h q)

/-- Equality of a key that ranges over a finite list. -/
theorem Wqo.finite_key (L : List β) (key : α → β) (mem : ∀ a, key a ∈ L) :
    Wqo (fun a b : α => key a = key b) := by
  intro f
  obtain ⟨_, u, hu, h⟩ := monoColor L (fun i => key (f i)) fun i => mem (f i)
  exact ⟨_, _, hu (Nat.zero_lt_succ 0), (h 0).trans (h 1).symm⟩

theorem Wqo.finite_eq (L : List α) : Wqo (fun (a b : {x // x ∈ L}) => a.val = b.val) :=
  Wqo.finite_key L (fun a : {x // x ∈ L} => a.val) (fun a => a.property)

private theorem least {P : α → Prop} (weight : α → Nat) (ex : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → weight a ≤ weight b := by
  classical
  obtain ⟨a, ha⟩ := ex
  induction e : weight a using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases smaller : ∃ b, P b ∧ weight b < n
    · obtain ⟨b, hb, lt⟩ := smaller
      exact ih _ lt b hb rfl
    · exact ⟨a, ha, fun b hb => by
        rw [e]; exact Nat.le_of_not_lt (fun lt => smaller ⟨b, hb, lt⟩)⟩

private abbrev Agree (n : Nat) (f g : Nat → α) : Prop := ∀ i, i < n → f i = g i

/-- A bad sequence that is least in weight at every position among the bad
continuations of its own prefix. -/
private theorem minimal {R : α → α → Prop} (weight : α → Nat) (bad : ¬ Wqo R) :
    ∃ f, ¬ Good R f ∧ ∀ n g, Agree n f g → ¬ Good R g → weight (f n) ≤ weight (g n) := by
  classical
  obtain ⟨b, hb⟩ := Classical.not_forall.mp bad
  let BadSeq := {s : Nat → α // ¬ Good R s}
  have step (n : Nat) (s : BadSeq) := least (fun t : BadSeq => weight (t.val n))
    (P := fun t => Agree n s.val t.val) ⟨s, fun _ _ => rfl⟩
  let rows : Nat → BadSeq := Nat.rec (⟨b, hb⟩ : BadSeq) (fun n s => (step n s).choose)
  let f i := (rows (i+1)).val i
  have stable (i n) (lt : i < n) : f i = (rows n).val i := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with q | rfl
      · exact (ih q).trans ((step n (rows n)).choose_spec.1 i q)
      · rfl
  refine ⟨f, ?_, ?_⟩
  · rintro ⟨i, j, h, rel⟩
    rw [stable i (j+1) (by omega), stable j (j+1) (by omega)] at rel
    exact (rows (j+1)).property ⟨i, j, h, rel⟩
  · intro n g agree hg
    exact (step n (rows n)).choose_spec.2 ⟨g, hg⟩
      fun i hi => (stable i n hi).symm.trans (agree i hi)

/-- The strictly lighter pieces of a minimal bad sequence are well-quasi-ordered,
provided a relation into a piece extends to its owner. -/
private theorem pieces {R : α → α → Prop} {f : Nat → α} {weight : α → Nat}
    (bad : ¬ Good R f)
    (minim : ∀ n g, Agree n f g → ¬ Good R g → weight (f n) ≤ weight (g n))
    (piece : α → α → Prop)
    (small : ∀ {x y}, piece x y → weight x < weight y)
    (dive : ∀ {x y z}, R x y → piece y z → R x z) :
    Wqo (fun (a b : {x // ∃ n, piece x (f n)}) => R a.val b.val) := by
  classical
  intro s
  apply Classical.byContradiction
  intro hs
  let owner i := (s i).property.choose
  obtain ⟨k, _, hk⟩ := least owner (P := fun _ => True) ⟨0, trivial⟩
  let n := owner k
  let g i := if i < n then f i else (s (k + (i-n))).val
  have minimality := minim n g (fun i hi => by simp [g, hi])
  have hbad : ¬ Good R g := by
    rintro ⟨i, j, lt, rel⟩
    by_cases hj : j < n
    · exact bad ⟨i, j, lt, by simpa [g, hj, Nat.lt_trans lt hj] using rel⟩
    · by_cases hi : i < n
      · simp [g, hi, hj] at rel
        have hn := hk (k + (j-n)) trivial
        exact bad ⟨i, _, Nat.lt_of_lt_of_le hi hn, dive rel (s _).property.choose_spec⟩
      · exact hs ⟨k+(i-n), k+(j-n), by omega, by simpa [g, hi, hj] using rel⟩
  have le := minimality hbad
  have lt := small (s k).property.choose_spec
  exact (Nat.not_lt_of_ge (by simpa [g, n, owner] using le)) lt

/-- Subword embedding of lists. -/
inductive ListEmbed (R : α → α → Prop) : List α → List α → Prop where
  | nil {bs} : ListEmbed R [] bs
  | skip {as bs b} : ListEmbed R as bs → ListEmbed R as (b :: bs)
  | cons {a b as bs} : R a b → ListEmbed R as bs → ListEmbed R (a :: as) (b :: bs)

/-- Higman's lemma: the subword relation over a well-quasi-order is one. -/
theorem Wqo.higman {R : α → α → Prop} (w : Wqo R) : Wqo (ListEmbed R) := by
  classical
  apply Classical.byContradiction
  intro h
  obtain ⟨f, bad, m⟩ := minimal List.length h
  let tail (xs ys : List α) := ∃ a, ys = a :: xs
  have tails := pieces bad m tail (by rintro _ _ ⟨_, rfl⟩; simp)
    (by rintro _ _ _ r ⟨_, rfl⟩; exact .skip r)
  have nonempty (i) : ∃ a as, f i = a :: as := by
    cases e : f i with
    | nil => exact False.elim (bad ⟨i, i+1, by omega, e ▸ .nil⟩)
    | cons a as => exact ⟨a, as, rfl⟩
  let head i := (nonempty i).choose
  let rest i := (nonempty i).choose_spec.choose
  have eqn i : f i = head i :: rest i := (nonempty i).choose_spec.choose_spec
  obtain ⟨i, j, lt, hr, ht⟩ := Wqo.product w tails
    (fun i => (head i, ⟨rest i, i, head i, eqn i⟩))
  exact bad ⟨i, j, lt, by rw [eqn i, eqn j]; exact .cons hr ht⟩

private theorem ListEmbed.project (v : α → β) {R : β → β → Prop} {xs ys : List α}
    (h : ListEmbed (fun x y => R (v x) (v y)) xs ys) : ListEmbed R (xs.map v) (ys.map v) := by
  induction h with
  | nil => exact .nil
  | skip _ ih => exact .skip ih
  | cons h _ ih => exact .cons h ih

/-! ## Kruskal's theorem -/

/-- First-order trees with numbers as tags. -/
inductive TreeTerm where
  | leaf (tag : Nat)
  | unary (tag : Nat) (child : TreeTerm)
  | bin (tag : Nat) (left right : TreeTerm)
  deriving DecidableEq, Repr

/-- Homeomorphic embedding: `s` is `t` with some nodes left out. Either `s` embeds in a subtree of `t`, or
the roots agree and the subtrees embed in order. -/
def homeoEmbed (s : TreeTerm) : TreeTerm → Bool
  | .leaf b =>
      match s with
      | .leaf a => a == b
      | _ => false
  | .unary b t₁ =>
      let dive := homeoEmbed s t₁
      match s with
      | .unary a s₁ => (a == b && homeoEmbed s₁ t₁) || dive
      | _ => dive
  | .bin b t₁ t₂ =>
      let dive := homeoEmbed s t₁ || homeoEmbed s t₂
      match s with
      | .bin a s₁ s₂ => (a == b && homeoEmbed s₁ t₁ && homeoEmbed s₂ t₂) || dive
      | _ => dive

/-- Every tag is below `m`. -/
def TagsBelow (m : Nat) : TreeTerm → Prop
  | .leaf t => t < m
  | .unary t c => t < m ∧ TagsBelow m c
  | .bin t l r => t < m ∧ TagsBelow m l ∧ TagsBelow m r

/-- Immediate subtrees. -/
def children : TreeTerm → List TreeTerm
  | .leaf _ => []
  | .unary _ c => [c]
  | .bin _ l r => [l, r]

/-- Root constructor and tag as one number. Two trees couple at the root
exactly when their keys agree. -/
def rootKey : TreeTerm → Nat
  | .leaf t => 3 * t
  | .unary t _ => 3 * t + 1
  | .bin t _ _ => 3 * t + 2

def treeSize : TreeTerm → Nat
  | .leaf _ => 1
  | .unary _ c => 1 + treeSize c
  | .bin _ l r => 1 + treeSize l + treeSize r

private theorem child_small {x y : TreeTerm} (h : x ∈ children y) : treeSize x < treeSize y := by
  cases y with
  | leaf _ => simp [children] at h
  | unary _ c =>
    simp only [children, List.mem_singleton] at h
    subst h
    simp [treeSize]
  | bin _ l r =>
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [treeSize] <;> omega

private theorem child_inSig {m : Nat} {x y : TreeTerm}
    (hy : TagsBelow m y) (h : x ∈ children y) : TagsBelow m x := by
  cases y with
  | leaf _ => simp [children] at h
  | unary _ c =>
    simp only [children, List.mem_singleton] at h
    subst h
    exact hy.2
  | bin _ l r =>
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact hy.2.1
    · exact hy.2.2

private theorem rootKey_lt {m : Nat} {t : TreeTerm} (h : TagsBelow m t) :
    rootKey t < 3 * m := by
  cases t with
  | leaf t => have h' : t < m := h; simp only [rootKey]; omega
  | unary t _ => have h' : t < m := h.1; simp only [rootKey]; omega
  | bin t _ _ => have h' : t < m := h.1; simp only [rootKey]; omega

/-- Diving: an embedding into a subtree is an embedding into the tree. -/
theorem homeoEmbed_dive {x y z : TreeTerm} (rel : homeoEmbed x y = true)
    (mem : y ∈ children z) : homeoEmbed x z = true := by
  cases z with
  | leaf _ => simp [children] at mem
  | unary _ c =>
    simp only [children, List.mem_singleton] at mem
    subst mem
    cases x <;> simp [homeoEmbed, rel]
  | bin _ l r =>
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> cases x <;> simp [homeoEmbed, rel]

/-- Coupling: equal roots and pointwise embedded subtrees. -/
private theorem homeoEmbed_couple {x y : TreeTerm} (key : rootKey x = rootKey y)
    (args : ListEmbed (fun a b => homeoEmbed a b = true) (children x) (children y)) :
    homeoEmbed x y = true := by
  cases x with
  | leaf a =>
    cases y with
    | leaf b =>
      have : a = b := by simp only [rootKey] at key; omega
      simp [homeoEmbed, this]
    | unary _ _ => simp only [rootKey] at key; omega
    | bin _ _ _ => simp only [rootKey] at key; omega
  | unary a s =>
    cases y with
    | leaf _ => simp only [rootKey] at key; omega
    | unary b t =>
      have tag : a = b := by simp only [rootKey] at key; omega
      simp only [children] at args
      cases args with
      | skip p => cases p
      | cons r _ => simp [homeoEmbed, tag, r]
    | bin _ _ _ => simp only [rootKey] at key; omega
  | bin a s₁ s₂ =>
    cases y with
    | leaf _ => simp only [rootKey] at key; omega
    | unary _ _ => simp only [rootKey] at key; omega
    | bin b t₁ t₂ =>
      have tag : a = b := by simp only [rootKey] at key; omega
      simp only [children] at args
      cases args with
      | skip p =>
        cases p with
        | skip q => cases q
        | cons _ q => cases q
      | cons r p =>
        cases p with
        | skip q => cases q
        | cons r' _ => simp [homeoEmbed, tag, r, r']

/-- **Kruskal's theorem for the whistle.** In every infinite sequence of trees
with bounded tags, some tree embeds homeomorphically in a later one. -/
theorem homeoEmbed_wqo (m : Nat) :
    Wqo (fun a b : {t : TreeTerm // TagsBelow m t} =>
      homeoEmbed a.val b.val = true) := by
  classical
  apply Classical.byContradiction
  intro h
  obtain ⟨f, bad, least⟩ := minimal (fun t => treeSize t.val) h
  let piece (x y : {t : TreeTerm // TagsBelow m t}) := x.val ∈ children y.val
  have pool := pieces bad least piece (fun mem => child_small mem)
    (fun hr hmem => homeoEmbed_dive hr hmem)
  let Pool := {x : {t : TreeTerm // TagsBelow m t} // ∃ i, piece x (f i)}
  let fields (i : Nat) : List Pool := (children (f i).val).attach.map fun a =>
    ⟨⟨a.val, child_inSig (f i).property a.property⟩, i, a.property⟩
  have keys : Wqo (fun a b : {t : TreeTerm // TagsBelow m t} =>
      rootKey a.val = rootKey b.val) :=
    Wqo.finite_key (List.range (3 * m))
      (fun a : {t : TreeTerm // TagsBelow m t} => rootKey a.val)
      (fun a => List.mem_range.mpr (rootKey_lt a.property))
  obtain ⟨i, j, lt, eqKey, args⟩ := Wqo.product keys (Wqo.higman pool)
    (fun i => (f i, fields i))
  have rel := ListEmbed.project (R := fun a b : TreeTerm => homeoEmbed a b = true)
    (fun a : Pool => a.val.val) args
  have fieldsMap (i : Nat) : (fields i).map (fun a : Pool => a.val.val) = children (f i).val := by
    simp only [fields, List.map_map]
    exact List.attach_map_subtype_val _
  rw [fieldsMap i, fieldsMap j] at rel
  exact bad ⟨i, j, lt, homeoEmbed_couple eqKey rel⟩

/-! ## Histories that avoid the whistle -/

/-- `ys` extends the history `xs` by one admissible element that no element of
`xs` is related to. -/
def BadExt (P : α → Prop) (R : α → α → Prop) (ys xs : List α) : Prop :=
  ∃ t, ys = t :: xs ∧ P t ∧ ∀ a ∈ xs, ¬ R a t

/-- Over a well-quasi-order a history can be extended only finitely often
while the whistle stays silent. -/
theorem badExt_wf {P : α → Prop} {R : α → α → Prop}
    (w : Wqo (fun a b : {x // P x} => R a.val b.val)) : WellFounded (BadExt P R) := by
  classical
  constructor
  intro xs
  apply Classical.byContradiction
  intro notAcc
  let Unacc := {ys : List α // ¬ Acc (BadExt P R) ys}
  have step (s : Unacc) : ∃ t : {t // P t}, (∀ a ∈ s.val, ¬ R a t.val) ∧
      ¬ Acc (BadExt P R) (t.val :: s.val) := by
    apply Classical.byContradiction
    intro no
    apply s.property
    constructor
    rintro _ ⟨t, rfl, ok, avoids⟩
    exact Classical.byContradiction fun h => no ⟨⟨t, ok⟩, avoids, h⟩
  let next (s : Unacc) : Unacc := ⟨(step s).choose.val :: s.val, (step s).choose_spec.2⟩
  let states : Nat → Unacc := Nat.rec ⟨xs, notAcc⟩ (fun _ s => next s)
  let f i := (step (states i)).choose
  have mem (i j : Nat) (lt : i < j) : (f i).val ∈ (states j).val := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h | rfl
      · exact .tail _ (ih h)
      · exact .head _
  obtain ⟨i, j, lt, rel⟩ := w f
  exact (step (states j)).choose_spec.1 _ (mem i j lt) rel

#assert_std_axioms Wqo.higman homeoEmbed_wqo badExt_wf

end Dsig.Compiler.Wqo
