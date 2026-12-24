-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Prelude.CountingGame

/-!
# Finite distributions and their distance

A distribution is a uniform draw from `Fin card` followed by a function (`SampleDist`). The distance of two of them is
the total variation distance, computed exactly as a rational (`SampleDist.tv`): half the sum, over the outcomes, of the
difference of their probabilities. Proved here: the triangle inequality, that a function applied to both outcomes does
not increase the distance, that a bijection of the coins which preserves the samples gives distance zero, and that two
experiments which agree outside a bad event are no further apart than the share of coins on which it happens
(`tv_le_of_bad`, in the counts of `Dsig.Prelude.CountingGame`).

`Dsig.Prelude.Emulation` measures an environment's advantage with this distance.
-/

namespace Dsig.Prelude.FinDist

set_option autoImplicit false

open Dsig.Prelude.CountingGame (qsum qsum_succ countBadFin)

/-! ## Nonnegative rationals -/

/-- A nonnegative rational `num / den` with a positive denominator, not reduced. -/
structure QProb where
  num    : Nat
  den    : Nat
  denPos : 0 < den
  deriving DecidableEq, Repr

namespace QProb

/-- `0 / 1`. -/
def zero : QProb := ⟨0, 1, Nat.zero_lt_one⟩

/-- The sum, over the product of the denominators. -/
def add (a b : QProb) : QProb :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

/-- `a ≤ b`, by cross-multiplication. -/
def le (a b : QProb) : Prop :=
  a.num * b.den ≤ b.num * a.den

theorem le_trans {a b c : QProb} (hab : a.le b) (hbc : b.le c) : a.le c := by
  unfold le at *
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Nat.mul_le_mul_right c.den hab
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Nat.mul_le_mul_right a.den hbc
  have heq1 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have heq2 : a.num * b.den * c.den = (a.num * c.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den c.den, ← Nat.mul_assoc]
  have heq3 : c.num * b.den * a.den = (c.num * a.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  have h3 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    rw [← heq2, ← heq3]
    exact Nat.le_trans h1 (heq1 ▸ h2)
  exact Nat.le_of_mul_le_mul_right h3 b.denPos

theorem add_le_add {p₁ p₂ q₁ q₂ : QProb}
    (hp : QProb.le p₁ p₂) (hq : QProb.le q₁ q₂) :
    QProb.le (QProb.add p₁ q₁) (QProb.add p₂ q₂) := by
  unfold QProb.le at hp hq ⊢
  unfold QProb.add
  dsimp only
  have h1 : p₁.num * q₁.den * (p₂.den * q₂.den) ≤ p₂.num * q₂.den * (p₁.den * q₁.den) := by
    have hMul := Nat.mul_le_mul_right (q₁.den * q₂.den) hp
    have hL : p₁.num * p₂.den * (q₁.den * q₂.den) = p₁.num * q₁.den * (p₂.den * q₂.den) := by
      simp only [Nat.mul_assoc]
      exact congrArg (p₁.num * ·) (by rw [← Nat.mul_assoc p₂.den q₁.den q₂.den,
        Nat.mul_comm p₂.den q₁.den, Nat.mul_assoc])
    have hR : p₂.num * p₁.den * (q₁.den * q₂.den) = p₂.num * q₂.den * (p₁.den * q₁.den) := by
      simp only [Nat.mul_assoc]
      exact congrArg (p₂.num * ·) (by rw [← Nat.mul_assoc p₁.den q₁.den q₂.den,
        Nat.mul_comm (p₁.den * q₁.den) q₂.den])
    rwa [hL, hR] at hMul
  have h2 : q₁.num * p₁.den * (p₂.den * q₂.den) ≤ q₂.num * p₂.den * (p₁.den * q₁.den) := by
    have hMul := Nat.mul_le_mul_right (p₁.den * p₂.den) hq
    have hL : q₁.num * q₂.den * (p₁.den * p₂.den) = q₁.num * p₁.den * (p₂.den * q₂.den) := by
      simp only [Nat.mul_assoc]
      exact congrArg (q₁.num * ·) (by rw [← Nat.mul_assoc q₂.den p₁.den p₂.den,
        Nat.mul_comm q₂.den p₁.den, Nat.mul_assoc p₁.den q₂.den p₂.den,
        Nat.mul_comm q₂.den p₂.den])
    have hR : q₂.num * q₁.den * (p₁.den * p₂.den) = q₂.num * p₂.den * (p₁.den * q₁.den) := by
      simp only [Nat.mul_assoc]
      exact congrArg (q₂.num * ·) (by rw [← Nat.mul_assoc q₁.den p₁.den p₂.den,
        Nat.mul_comm (q₁.den * p₁.den) p₂.den, Nat.mul_comm q₁.den p₁.den])
    rwa [hL, hR] at hMul
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add h1 h2

end QProb

/-! ## Lists: membership, no duplicates, all of `Fin n` -/

/-- Whether `x` is in the list. -/
def memBool {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | y :: ys => if x = y then true else memBool x ys

theorem memBool_eq_true_iff {α : Type} [DecidableEq α] (x : α) :
    (l : List α) → (memBool x l = true ↔ x ∈ l)
  | [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | y :: ys => by
    dsimp only [memBool]
    if hxy : x = y then
      subst hxy
      simp only [↓reduceIte]
      exact ⟨fun _ => .head _, fun _ => trivial⟩
    else
      simp only [hxy, ↓reduceIte]
      rw [memBool_eq_true_iff x ys]
      constructor
      · intro htl; exact .tail _ htl
      · intro hMem
        cases List.mem_cons.mp hMem with
        | inl hEq => exact absurd hEq hxy
        | inr hTl => exact hTl

theorem memBool_eq_false_iff {α : Type} [DecidableEq α] (x : α) (l : List α) :
    memBool x l = false ↔ x ∉ l := by
  cases h : memBool x l with
  | false =>
    refine ⟨?_, fun _ => rfl⟩
    intro _ hIn
    have hT := (memBool_eq_true_iff x l).mpr hIn
    rw [h] at hT
    cases hT
  | true =>
    exact ⟨(fun hF => by cases hF), fun hNot => absurd ((memBool_eq_true_iff x l).mp h) hNot⟩

/-- The list has no duplicates. -/
inductive VecNodup {α : Type} : List α → Prop where
  | nil  : VecNodup []
  | cons {x : α} {xs : List α} (hNotMem : x ∉ xs) (hTail : VecNodup xs) : VecNodup (x :: xs)

/-- The elements of `Fin n` in order. -/
def finRange : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 =>
    ⟨0, Nat.zero_lt_succ n⟩ ::
      (finRange n).map (fun j => ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

theorem mem_finRange : {n : Nat} → (i : Fin n) → i ∈ finRange n
  | 0, i => Fin.elim0 i
  | n + 1, ⟨0, _⟩ => .head _
  | n + 1, ⟨k + 1, hk⟩ => by
    unfold finRange
    apply List.Mem.tail
    exact List.mem_map.mpr ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩,
      mem_finRange ⟨k, Nat.lt_of_succ_lt_succ hk⟩, rfl⟩

private theorem mapSucc_nodup {n : Nat} :
    (l : List (Fin n)) → VecNodup l →
      VecNodup (l.map (fun j : Fin n => (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1))))
  | [], .nil => .nil
  | x :: xs, .cons hNot hTl => by
    refine .cons ?_ (mapSucc_nodup xs hTl)
    intro hIn
    obtain ⟨y, hyIn, hyEq⟩ := List.mem_map.mp hIn
    have hxy : y = x := Fin.ext (Nat.succ.inj (congrArg Fin.val hyEq))
    subst hxy
    exact hNot hyIn

theorem nodup_finRange : (n : Nat) → VecNodup (finRange n)
  | 0 => .nil
  | n + 1 => by
    unfold finRange
    refine .cons ?_ (mapSucc_nodup (finRange n) (nodup_finRange n))
    intro hMem
    obtain ⟨j, _, hjEq⟩ := List.mem_map.mp hMem
    have hv : j.val + 1 = 0 := congrArg Fin.val hjEq
    cases hv

/-- The list without the first occurrence of `a`. -/
def eraseOne {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseOne a xs

/-! ## Sums, differences and counts -/

/-- The sum of a list. -/
def listSumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSumNat xs

/-- The absolute difference of two natural numbers. -/
def absDiff (a b : Nat) : Nat :=
  (a - b) + (b - a)

/-- How often `x` occurs in the list. -/
def countIn {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => (if y = x then 1 else 0) + countIn x ys

/-- The list with one occurrence of each of its elements. -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if memBool x xs then dedupList xs else x :: dedupList xs

/-! ## Distributions and their distance -/

/-- A distribution given by a uniform draw from `Fin card` and what each draw yields. -/
structure SampleDist (α : Type) where
  card    : Nat
  cardPos : 0 < card
  sample  : Fin card → α

namespace SampleDist

/-- The outcome of every draw, in order. -/
def vals {α : Type} (d : SampleDist α) : List α :=
  (finRange d.card).map d.sample

/-- The distribution of `f` of an outcome. -/
def map {α β : Type} (f : α → β) (d : SampleDist α) : SampleDist β where
  card    := d.card
  cardPos := d.cardPos
  sample  := fun i => f (d.sample i)

/-- Total variation distance: `∑ₓ |countₓ d₁ * card d₂ - countₓ d₂ * card d₁|` over `2 * card d₁ * card d₂`, with `x`
ranging over the outcomes of either. -/
def tv {α : Type} [DecidableEq α] (d₁ d₂ : SampleDist α) : QProb where
  num := listSumNat ((dedupList (d₁.vals ++ d₂.vals)).map fun x =>
    absDiff (countIn x d₁.vals * d₂.card) (countIn x d₂.vals * d₁.card))
  den := 2 * d₁.card * d₂.card
  denPos := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) d₁.cardPos) d₂.cardPos

end SampleDist

/-! ## Lemmas on sums, supports and counts -/

theorem listSumNat_map_add {α : Type} (l : List α) (f g : α → Nat) :
    listSumNat (l.map fun x => f x + g x) = listSumNat (l.map f) + listSumNat (l.map g) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, listSumNat, ih]
    exact Nat.add_add_add_comm _ _ _ _

theorem listSumNat_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : listSumNat (l.map f) ≤ listSumNat (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [List.map_cons, listSumNat]
    exact Nat.add_le_add (h a (.head _)) (ih (fun y hy => h y (.tail _ hy)))

theorem listSumNat_map_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    listSumNat (l.map fun x => f x * c) = listSumNat (l.map f) * c := by
  induction l with
  | nil => simp [listSumNat]
  | cons a as ih => simp only [List.map_cons, listSumNat, ih, Nat.add_mul]

theorem listSumNat_map_const {α : Type} (l : List α) (c : Nat) :
    listSumNat (l.map fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [listSumNat]
  | cons _ as ih =>
    simp only [List.map_cons, List.length_cons, listSumNat, ih, Nat.succ_mul]
    exact Nat.add_comm _ _

theorem listSumNat_map_swap {α β : Type} (as : List α) (bs : List β) (f : α → β → Nat) :
    listSumNat (as.map fun a => listSumNat (bs.map fun b => f a b)) =
      listSumNat (bs.map fun b => listSumNat (as.map fun a => f a b)) := by
  induction as with
  | nil =>
    simp only [List.map_nil, listSumNat]
    rw [listSumNat_map_const, Nat.mul_zero]
  | cons a rest ih =>
    simp only [List.map_cons, listSumNat, ih]
    rw [← listSumNat_map_add]

theorem listSumNat_map_eq_zero {α : Type} (l : List α) (f : α → Nat)
    (h : ∀ x ∈ l, f x = 0) : listSumNat (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    change f a + listSumNat (as.map f) = 0
    rw [h a (.head _), ih (fun y hy => h y (.tail _ hy))]

theorem listSumNat_map_single {α : Type} [DecidableEq α] (l : List α)
    (hNodup : VecNodup l) (a : α) (ha : a ∈ l) (c : Nat) :
    listSumNat (l.map fun x => if a = x then c else 0) = c := by
  induction hNodup with
  | nil => cases ha
  | @cons x xs hNot _ ih =>
    simp only [List.map_cons, listSumNat]
    cases List.mem_cons.mp ha with
    | inl hEq =>
      subst hEq
      have hRest : listSumNat (xs.map fun y => if a = y then c else 0) = 0 :=
        listSumNat_map_eq_zero xs _ (fun y hy => by
          have hne : a ≠ y := fun e => hNot (e ▸ hy)
          simp [hne])
      simp [hRest]
    | inr hTl =>
      have hne : a ≠ x := fun e => hNot (e ▸ hTl)
      simp [hne, ih hTl]

theorem mem_dedupList_iff {α : Type} [DecidableEq α] (y : α) :
    (l : List α) → (y ∈ dedupList l ↔ y ∈ l)
  | [] => Iff.rfl
  | x :: xs => by
    unfold dedupList
    cases hMem : memBool x xs with
    | true =>
      simp only [↓reduceIte, mem_dedupList_iff y xs]
      have hxIn : x ∈ xs := (memBool_eq_true_iff x xs).mp hMem
      constructor
      · intro h; exact .tail _ h
      · intro h
        cases List.mem_cons.mp h with
        | inl heq => subst heq; exact hxIn
        | inr htl => exact htl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_dedupList_iff y xs]

theorem nodup_dedupList {α : Type} [DecidableEq α] : (l : List α) → VecNodup (dedupList l)
  | [] => .nil
  | x :: xs => by
    unfold dedupList
    cases hMem : memBool x xs with
    | true =>
      simp only [↓reduceIte]
      exact nodup_dedupList xs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hxNot : x ∉ xs := (memBool_eq_false_iff x xs).mp hMem
      exact .cons (fun hIn => hxNot ((mem_dedupList_iff x xs).mp hIn)) (nodup_dedupList xs)

private theorem eraseOne_nodup_local {α : Type} [DecidableEq α] (a : α) :
    {l : List α} → VecNodup l → VecNodup (eraseOne a l)
  | [], .nil => .nil
  | x :: xs, .cons hNot hTl => by
    unfold eraseOne
    if hxa : x = a then
      simp only [hxa, ↓reduceIte]; exact hTl
    else
      simp only [hxa, ↓reduceIte]
      refine .cons ?_ (eraseOne_nodup_local a hTl)
      intro hIn
      have hSub : ∀ {m : List α} {z : α}, z ∈ eraseOne a m → z ∈ m := by
        intro m
        induction m with
        | nil => intro _ h; cases h
        | cons u us ih =>
          intro z hz
          unfold eraseOne at hz
          if hua : u = a then
            simp only [hua, ↓reduceIte] at hz; exact .tail _ hz
          else
            simp only [hua, ↓reduceIte] at hz
            cases List.mem_cons.mp hz with
            | inl he => subst he; exact .head _
            | inr ht => exact .tail _ (ih ht)
      exact hNot (hSub hIn)

private theorem mem_eraseOne_iff_local {α : Type} [DecidableEq α] {a y : α} :
    {l : List α} → VecNodup l → (y ∈ eraseOne a l ↔ y ∈ l ∧ y ≠ a)
  | [], .nil => ⟨(fun h => by cases h), (fun h => by cases h.1)⟩
  | x :: xs, .cons hNot hTl => by
    unfold eraseOne
    if hxa : x = a then
      subst hxa
      simp only [↓reduceIte]
      constructor
      · intro hy; exact ⟨.tail _ hy, fun hEq => hNot (hEq ▸ hy)⟩
      · rintro ⟨hy, hne⟩
        cases List.mem_cons.mp hy with
        | inl hEq => exact absurd hEq hne
        | inr htl => exact htl
    else
      simp only [hxa, ↓reduceIte, List.mem_cons, mem_eraseOne_iff_local hTl]
      constructor
      · rintro (rfl | ⟨hy, hne⟩)
        · exact ⟨Or.inl rfl, hxa⟩
        · exact ⟨Or.inr hy, hne⟩
      · rintro ⟨rfl | hy, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hy, hne⟩

private theorem listSumNat_map_eraseOne {α : Type} [DecidableEq α] (f : α → Nat) (a : α) :
    {l : List α} → a ∈ l → listSumNat (l.map f) = f a + listSumNat ((eraseOne a l).map f)
  | [], h => by cases h
  | x :: xs, h => by
    unfold eraseOne
    if hxa : x = a then
      subst hxa; simp only [↓reduceIte, List.map_cons, listSumNat]
    else
      simp only [hxa, ↓reduceIte, List.map_cons, listSumNat]
      cases List.mem_cons.mp h with
      | inl hax => exact absurd hax.symm hxa
      | inr htl => rw [listSumNat_map_eraseOne f a htl, Nat.add_left_comm]

theorem listSumNat_map_eq_of_support {α : Type} [DecidableEq α] (f : α → Nat) :
    (s₁ s₂ : List α) → VecNodup s₁ → VecNodup s₂ →
    (∀ x, f x ≠ 0 → (x ∈ s₁ ↔ x ∈ s₂)) →
    listSumNat (s₁.map f) = listSumNat (s₂.map f)
  | [], s₂, _, _, hSupp => by
    simp only [List.map_nil, listSumNat]
    symm
    exact listSumNat_map_eq_zero s₂ f (fun x hx => by
      by_cases h0 : f x = 0
      · exact h0
      · exact False.elim (by cases (hSupp x h0).mpr hx))
  | a :: as, s₂, .cons hNotInAs hAsNodup, hS2Nodup, hSupp => by
    simp only [List.map_cons, listSumNat]
    by_cases hfa : f a = 0
    · rw [hfa, Nat.zero_add]
      apply listSumNat_map_eq_of_support f as s₂ hAsNodup hS2Nodup
      intro x hfx
      have hne : x ≠ a := fun hEq => hfx (hEq ▸ hfa)
      constructor
      · intro hx; exact (hSupp x hfx).mp (.tail _ hx)
      · intro hx
        cases List.mem_cons.mp ((hSupp x hfx).mpr hx) with
        | inl hEq => exact absurd hEq hne
        | inr htl => exact htl
    · have haIn2 : a ∈ s₂ := (hSupp a hfa).mp (.head _)
      rw [listSumNat_map_eraseOne f a haIn2]
      refine congrArg (f a + ·) ?_
      apply listSumNat_map_eq_of_support f as (eraseOne a s₂) hAsNodup (eraseOne_nodup_local a hS2Nodup)
      intro x hfx
      rw [mem_eraseOne_iff_local hS2Nodup]
      constructor
      · intro hx
        have hne : x ≠ a := fun e => hNotInAs (e ▸ hx)
        exact ⟨(hSupp x hfx).mp (.tail _ hx), hne⟩
      · rintro ⟨hx2, hne⟩
        cases List.mem_cons.mp ((hSupp x hfx).mpr hx2) with
        | inl hEq => exact absurd hEq hne
        | inr htl => exact htl

theorem countIn_eq_zero_of_not_mem {α : Type} [DecidableEq α] (x : α) :
    {xs : List α} → x ∉ xs → countIn x xs = 0
  | [], _ => rfl
  | a :: as, hNot => by
    have hne : a ≠ x := fun e => hNot (e ▸ .head _)
    have hTl : x ∉ as := fun h => hNot (.tail _ h)
    simp [countIn, hne, countIn_eq_zero_of_not_mem x hTl]

private theorem countIn_map_eq_sum {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (y : β) (supp : List α) (hNodup : VecNodup supp) (xs : List α)
    (hCover : ∀ x ∈ xs, x ∈ supp) :
    countIn y (xs.map f) = listSumNat (supp.map fun x => if f x = y then countIn x xs else 0) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, countIn]
    symm
    exact listSumNat_map_eq_zero supp _ (fun x _ => by split <;> rfl)
  | cons a as ih =>
    have ha : a ∈ supp := hCover a (.head _)
    have hAs : ∀ x ∈ as, x ∈ supp := fun x hx => hCover x (.tail _ hx)
    simp only [List.map_cons, countIn, ih hAs]
    have hSplit :
        (fun x => if f x = y then (if a = x then 1 else 0) + countIn x as else 0) =
        (fun x => (if a = x then (if f a = y then 1 else 0) else 0) +
                  (if f x = y then countIn x as else 0)) := by
      funext x
      by_cases hax : a = x
      · subst hax; by_cases hfy : f a = y <;> simp [hfy]
      · by_cases hfy : f x = y <;> simp [hax, hfy]
    rw [hSplit, listSumNat_map_add, listSumNat_map_single supp hNodup a ha]

private theorem absDiff_triangle (a b c : Nat) :
    absDiff a c ≤ absDiff a b + absDiff b c := by
  unfold absDiff; omega

private theorem absDiff_add_le (a₁ a₂ b₁ b₂ : Nat) :
    absDiff (a₁ + a₂) (b₁ + b₂) ≤ absDiff a₁ b₁ + absDiff a₂ b₂ := by
  unfold absDiff; omega

theorem absDiff_mul_right (a b c : Nat) :
    absDiff (a * c) (b * c) = absDiff a b * c := by
  unfold absDiff
  rw [← Nat.sub_mul, ← Nat.sub_mul, ← Nat.add_mul]

theorem absDiff_sum_le {α : Type} (l : List α) (f g : α → Nat) :
    absDiff (listSumNat (l.map f)) (listSumNat (l.map g)) ≤
      listSumNat (l.map fun x => absDiff (f x) (g x)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [List.map_cons, listSumNat]
    exact Nat.le_trans (absDiff_add_le _ _ _ _) (Nat.add_le_add_left ih _)

private theorem tvNum_over_supp {α : Type} [DecidableEq α] (d₁ d₂ : SampleDist α)
    (supp : List α) (hNodup : VecNodup supp)
    (h1 : ∀ x ∈ d₁.vals, x ∈ supp) (h2 : ∀ x ∈ d₂.vals, x ∈ supp) :
    listSumNat (supp.map fun x =>
      absDiff (countIn x d₁.vals * d₂.card) (countIn x d₂.vals * d₁.card)) =
      (SampleDist.tv d₁ d₂).num := by
  unfold SampleDist.tv
  dsimp only
  apply listSumNat_map_eq_of_support _ supp (dedupList (d₁.vals ++ d₂.vals)) hNodup (nodup_dedupList _)
  intro x hne
  have hIn : x ∈ d₁.vals ∨ x ∈ d₂.vals := by
    by_cases ha : x ∈ d₁.vals
    · exact Or.inl ha
    · by_cases hb : x ∈ d₂.vals
      · exact Or.inr hb
      · exfalso
        rw [countIn_eq_zero_of_not_mem x ha, countIn_eq_zero_of_not_mem x hb] at hne
        simp [absDiff] at hne
  rcases hIn with hx | hy
  · exact ⟨fun _ => (mem_dedupList_iff x _).mpr (List.mem_append_left _ hx), fun _ => h1 x hx⟩
  · exact ⟨fun _ => (mem_dedupList_iff x _).mpr (List.mem_append_right _ hy), fun _ => h2 x hy⟩

/-! ## Laws of the distance -/

/-- A function applied to both outcomes does not increase the distance. -/
theorem sampleDist_tv_map_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (d₁ d₂ : SampleDist α) :
    QProb.le (SampleDist.tv (d₁.map f) (d₂.map f)) (SampleDist.tv d₁ d₂) := by
  unfold QProb.le
  have hDenEq : (SampleDist.tv (d₁.map f) (d₂.map f)).den = (SampleDist.tv d₁ d₂).den := rfl
  rw [hDenEq]
  apply Nat.mul_le_mul_right
  let suppA := dedupList (d₁.vals ++ d₂.vals)
  have hNodupA : VecNodup suppA := nodup_dedupList _
  have hCov1 : ∀ x ∈ d₁.vals, x ∈ suppA := fun x hx =>
    (mem_dedupList_iff x _).mpr (List.mem_append_left _ hx)
  have hCov2 : ∀ x ∈ d₂.vals, x ∈ suppA := fun x hx =>
    (mem_dedupList_iff x _).mpr (List.mem_append_right _ hx)
  let suppB := dedupList (suppA.map f)
  have hNodupB : VecNodup suppB := nodup_dedupList _
  have hMapVals1 : (d₁.map f).vals = d₁.vals.map f := by
    unfold SampleDist.vals SampleDist.map
    rw [List.map_map]; rfl
  have hMapVals2 : (d₂.map f).vals = d₂.vals.map f := by
    unfold SampleDist.vals SampleDist.map
    rw [List.map_map]; rfl
  have hCovB1 : ∀ y ∈ (d₁.map f).vals, y ∈ suppB := by
    intro y hy
    rw [hMapVals1] at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (mem_dedupList_iff (f x) _).mpr (List.mem_map.mpr ⟨x, hCov1 x hx, rfl⟩)
  have hCovB2 : ∀ y ∈ (d₂.map f).vals, y ∈ suppB := by
    intro y hy
    rw [hMapVals2] at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (mem_dedupList_iff (f x) _).mpr (List.mem_map.mpr ⟨x, hCov2 x hx, rfl⟩)
  rw [← tvNum_over_supp (d₁.map f) (d₂.map f) suppB hNodupB hCovB1 hCovB2]
  have hCard1 : (d₁.map f).card = d₁.card := rfl
  have hCard2 : (d₂.map f).card = d₂.card := rfl
  rw [hCard1, hCard2, hMapVals1, hMapVals2]
  have hStep :
      listSumNat (suppB.map fun y =>
        absDiff (countIn y (d₁.vals.map f) * d₂.card) (countIn y (d₂.vals.map f) * d₁.card)) ≤
      listSumNat (suppB.map fun y =>
        listSumNat (suppA.map fun x =>
          if f x = y then absDiff (countIn x d₁.vals * d₂.card) (countIn x d₂.vals * d₁.card) else 0)) := by
    apply listSumNat_map_le
    intro y _
    rw [countIn_map_eq_sum f y suppA hNodupA d₁.vals hCov1,
        countIn_map_eq_sum f y suppA hNodupA d₂.vals hCov2,
        ← listSumNat_map_mul_right, ← listSumNat_map_mul_right]
    refine Nat.le_trans (absDiff_sum_le suppA _ _) (listSumNat_map_le suppA _ _ fun x _ => ?_)
    by_cases hfy : f x = y
    · simp [hfy]
    · simp [hfy, absDiff]
  refine Nat.le_trans hStep ?_
  rw [listSumNat_map_swap]
  have hEq :
      listSumNat (suppA.map fun x =>
        listSumNat (suppB.map fun y =>
          if f x = y then absDiff (countIn x d₁.vals * d₂.card) (countIn x d₂.vals * d₁.card) else 0)) =
      (SampleDist.tv d₁ d₂).num := by
    unfold SampleDist.tv
    dsimp only
    refine congrArg listSumNat ?_
    have hMap : ∀ l : List α, (∀ x ∈ l, x ∈ suppA) →
        l.map (fun x => listSumNat (suppB.map fun y =>
          if f x = y then absDiff (countIn x d₁.vals * d₂.card) (countIn x d₂.vals * d₁.card) else 0)) =
        l.map (fun x => absDiff (countIn x d₁.vals * d₂.card) (countIn x d₂.vals * d₁.card)) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [List.map_cons]
        have haInB : f a ∈ suppB :=
          (mem_dedupList_iff (f a) _).mpr (List.mem_map.mpr ⟨a, hl a (.head _), rfl⟩)
        rw [listSumNat_map_single suppB hNodupB (f a) haInB, ih (fun z hz => hl z (.tail _ hz))]
    exact hMap suppA (fun _ hx => hx)
  exact Nat.le_of_eq hEq

/-- The triangle inequality. -/
theorem sampleDistTv_triangle {α : Type} [DecidableEq α]
    (d₁ d₂ d₃ : SampleDist α) :
    QProb.le (SampleDist.tv d₁ d₃) (QProb.add (SampleDist.tv d₁ d₂) (SampleDist.tv d₂ d₃)) := by
  let supp := dedupList ((d₁.vals ++ d₂.vals) ++ d₃.vals)
  have hNodup : VecNodup supp := nodup_dedupList _
  have h1 : ∀ x ∈ d₁.vals, x ∈ supp := fun x hx =>
    (mem_dedupList_iff x _).mpr (List.mem_append_left _ (List.mem_append_left _ hx))
  have h2 : ∀ x ∈ d₂.vals, x ∈ supp := fun x hx =>
    (mem_dedupList_iff x _).mpr (List.mem_append_left _ (List.mem_append_right _ hx))
  have h3 : ∀ x ∈ d₃.vals, x ∈ supp := fun x hx =>
    (mem_dedupList_iff x _).mpr (List.mem_append_right _ hx)
  have hNum13 := tvNum_over_supp d₁ d₃ supp hNodup h1 h3
  have hNum12 := tvNum_over_supp d₁ d₂ supp hNodup h1 h2
  have hNum23 := tvNum_over_supp d₂ d₃ supp hNodup h2 h3
  -- Prove scaled numerator inequality: `tv(1,3).num * d₂.card ≤ tv(1,2).num * d₃.card + tv(2,3).num * d₁.card`.
  have hCore :
      (SampleDist.tv d₁ d₃).num * d₂.card ≤
        (SampleDist.tv d₁ d₂).num * d₃.card + (SampleDist.tv d₂ d₃).num * d₁.card := by
    rw [← hNum13, ← hNum12, ← hNum23,
        ← listSumNat_map_mul_right, ← listSumNat_map_mul_right, ← listSumNat_map_mul_right,
        ← listSumNat_map_add]
    apply listSumNat_map_le
    intro x _
    rw [← absDiff_mul_right, ← absDiff_mul_right, ← absDiff_mul_right]
    have hA : countIn x d₁.vals * d₃.card * d₂.card = countIn x d₁.vals * d₂.card * d₃.card := by
      rw [Nat.mul_assoc, Nat.mul_comm d₃.card d₂.card, ← Nat.mul_assoc]
    have hB : countIn x d₂.vals * d₁.card * d₃.card = countIn x d₂.vals * d₃.card * d₁.card := by
      rw [Nat.mul_assoc, Nat.mul_comm d₁.card d₃.card, ← Nat.mul_assoc]
    have hC : countIn x d₃.vals * d₁.card * d₂.card = countIn x d₃.vals * d₂.card * d₁.card := by
      rw [Nat.mul_assoc, Nat.mul_comm d₁.card d₂.card, ← Nat.mul_assoc]
    rw [hA, hC]
    exact hB ▸ absDiff_triangle
      (countIn x d₁.vals * d₂.card * d₃.card)
      (countIn x d₂.vals * d₁.card * d₃.card)
      (countIn x d₃.vals * d₂.card * d₁.card)
  -- Scale `hCore` by `4 * d₁.card * d₂.card * d₃.card` to match `QProb.le`.
  unfold QProb.le QProb.add
  dsimp only
  have hDen12 : (SampleDist.tv d₁ d₂).den = 2 * d₁.card * d₂.card := rfl
  have hDen23 : (SampleDist.tv d₂ d₃).den = 2 * d₂.card * d₃.card := rfl
  have hDen13 : (SampleDist.tv d₁ d₃).den = 2 * d₁.card * d₃.card := rfl
  rw [hDen12, hDen23, hDen13]
  have hScaled := Nat.mul_le_mul_right (4 * d₁.card * d₂.card * d₃.card) hCore
  have hL :
      (SampleDist.tv d₁ d₃).num * (2 * d₁.card * d₂.card * (2 * d₂.card * d₃.card)) =
      (SampleDist.tv d₁ d₃).num * d₂.card * (4 * d₁.card * d₂.card * d₃.card) := by
    have h4 : 2 * d₁.card * d₂.card * (2 * d₂.card * d₃.card) =
        d₂.card * (4 * d₁.card * d₂.card * d₃.card) := by
      simp only [Nat.mul_assoc]
      have : 2 * (d₁.card * (d₂.card * (2 * (d₂.card * d₃.card)))) =
          d₂.card * (4 * (d₁.card * (d₂.card * d₃.card))) := by
        -- Pure commutative-associative rearrangement
        have h22 : (2 : Nat) * 2 = 4 := rfl
        calc 2 * (d₁.card * (d₂.card * (2 * (d₂.card * d₃.card))))
            = 2 * (d₁.card * (2 * (d₂.card * (d₂.card * d₃.card)))) := by
                rw [← Nat.mul_assoc d₂.card 2, Nat.mul_comm d₂.card 2, Nat.mul_assoc]
          _ = 2 * (2 * (d₁.card * (d₂.card * (d₂.card * d₃.card)))) := by
                rw [← Nat.mul_assoc d₁.card 2, Nat.mul_comm d₁.card 2, Nat.mul_assoc]
          _ = 4 * (d₁.card * (d₂.card * (d₂.card * d₃.card))) := by
                rw [← Nat.mul_assoc, h22]
          _ = 4 * (d₂.card * (d₁.card * (d₂.card * d₃.card))) := by
                rw [← Nat.mul_assoc d₁.card d₂.card, Nat.mul_comm d₁.card d₂.card, Nat.mul_assoc]
          _ = d₂.card * (4 * (d₁.card * (d₂.card * d₃.card))) := by
                rw [← Nat.mul_assoc 4 d₂.card, Nat.mul_comm 4 d₂.card, Nat.mul_assoc]
      exact this
    rw [h4, ← Nat.mul_assoc]
  have hR :
      ((SampleDist.tv d₁ d₂).num * (2 * d₂.card * d₃.card) +
       (SampleDist.tv d₂ d₃).num * (2 * d₁.card * d₂.card)) * (2 * d₁.card * d₃.card) =
      ((SampleDist.tv d₁ d₂).num * d₃.card + (SampleDist.tv d₂ d₃).num * d₁.card) *
        (4 * d₁.card * d₂.card * d₃.card) := by
    rw [Nat.add_mul, Nat.add_mul]
    congr 1
    · have h1 : (2 * d₂.card * d₃.card) * (2 * d₁.card * d₃.card) =
          d₃.card * (4 * d₁.card * d₂.card * d₃.card) := by
        simp only [Nat.mul_assoc]
        have h22 : (2 : Nat) * 2 = 4 := rfl
        calc 2 * (d₂.card * (d₃.card * (2 * (d₁.card * d₃.card))))
            = 2 * (d₂.card * (2 * (d₃.card * (d₁.card * d₃.card)))) := by
                rw [← Nat.mul_assoc d₃.card 2, Nat.mul_comm d₃.card 2, Nat.mul_assoc]
          _ = 2 * (2 * (d₂.card * (d₃.card * (d₁.card * d₃.card)))) := by
                rw [← Nat.mul_assoc d₂.card 2, Nat.mul_comm d₂.card 2, Nat.mul_assoc]
          _ = 4 * (d₂.card * (d₃.card * (d₁.card * d₃.card))) := by
                rw [← Nat.mul_assoc, h22]
          _ = 4 * (d₃.card * (d₂.card * (d₁.card * d₃.card))) := by
                rw [← Nat.mul_assoc d₂.card d₃.card, Nat.mul_comm d₂.card d₃.card, Nat.mul_assoc]
          _ = d₃.card * (4 * (d₂.card * (d₁.card * d₃.card))) := by
                rw [← Nat.mul_assoc 4 d₃.card, Nat.mul_comm 4 d₃.card, Nat.mul_assoc]
          _ = d₃.card * (4 * (d₁.card * (d₂.card * d₃.card))) := by
                rw [← Nat.mul_assoc d₂.card d₁.card, Nat.mul_comm d₂.card d₁.card, Nat.mul_assoc]
      rw [Nat.mul_assoc, h1, ← Nat.mul_assoc]
    · have h2 : (2 * d₁.card * d₂.card) * (2 * d₁.card * d₃.card) =
          d₁.card * (4 * d₁.card * d₂.card * d₃.card) := by
        simp only [Nat.mul_assoc]
        have h22 : (2 : Nat) * 2 = 4 := rfl
        calc 2 * (d₁.card * (d₂.card * (2 * (d₁.card * d₃.card))))
            = 2 * (d₁.card * (2 * (d₂.card * (d₁.card * d₃.card)))) := by
                rw [← Nat.mul_assoc d₂.card 2, Nat.mul_comm d₂.card 2, Nat.mul_assoc]
          _ = 2 * (2 * (d₁.card * (d₂.card * (d₁.card * d₃.card)))) := by
                rw [← Nat.mul_assoc d₁.card 2, Nat.mul_comm d₁.card 2, Nat.mul_assoc]
          _ = 4 * (d₁.card * (d₂.card * (d₁.card * d₃.card))) := by
                rw [← Nat.mul_assoc, h22]
          _ = d₁.card * (4 * (d₂.card * (d₁.card * d₃.card))) := by
                rw [← Nat.mul_assoc 4 d₁.card, Nat.mul_comm 4 d₁.card, Nat.mul_assoc]
          _ = d₁.card * (4 * (d₁.card * (d₂.card * d₃.card))) := by
                rw [← Nat.mul_assoc d₂.card d₁.card, Nat.mul_comm d₂.card d₁.card, Nat.mul_assoc]
      rw [Nat.mul_assoc, h2, ← Nat.mul_assoc]
  rw [hL, hR]
  exact hScaled

/-- At distance zero every outcome has the same probability in both. -/
theorem tv_zero_counts {α : Type} [DecidableEq α] {d e : SampleDist α}
    (h : (SampleDist.tv d e).num = 0) (x : α) :
    countIn x d.vals * e.card = countIn x e.vals * d.card := by
  have term : ∀ {l : List α} {f : α → Nat}, listSumNat (l.map f) = 0 → x ∈ l → f x = 0 := by
    intro l f
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, listSumNat, List.mem_cons]
      rintro hz (rfl | hm)
      · omega
      · exact ih (by omega) hm
  by_cases hx : x ∈ d.vals ++ e.vals
  · have ht := term (l := dedupList (d.vals ++ e.vals))
      (f := fun y => absDiff (countIn y d.vals * e.card) (countIn y e.vals * d.card))
      h ((mem_dedupList_iff _ _).mpr hx)
    unfold absDiff at ht
    omega
  · rw [countIn_eq_zero_of_not_mem x (fun hm => hx (List.mem_append_left _ hm)),
        countIn_eq_zero_of_not_mem x (fun hm => hx (List.mem_append_right _ hm)),
        Nat.zero_mul, Nat.zero_mul]

/-- Where every outcome has the same probability in both, the distance is zero. -/
theorem counts_tv_zero {α : Type} [DecidableEq α] {d e : SampleDist α}
    (h : ∀ x, countIn x d.vals * e.card = countIn x e.vals * d.card) :
    (SampleDist.tv d e).num = 0 := by
  refine listSumNat_map_eq_zero (dedupList (d.vals ++ e.vals))
    (fun y => absDiff (countIn y d.vals * e.card) (countIn y e.vals * d.card)) ?_
  intro x _
  change absDiff (countIn x d.vals * e.card) (countIn x e.vals * d.card) = 0
  rw [h, absDiff, Nat.sub_self]

theorem sampleDist_tv_zero_symm {α : Type} [DecidableEq α] {d e : SampleDist α}
    (h : (SampleDist.tv d e).num = 0) : (SampleDist.tv e d).num = 0 :=
  counts_tv_zero fun x => (tv_zero_counts h x).symm

theorem sampleDist_tv_self {α : Type} [DecidableEq α] (d : SampleDist α) :
    (SampleDist.tv d d).num = 0 := counts_tv_zero fun _ => rfl

theorem countIn_map_eq_listSumNat {α β : Type} [DecidableEq α]
    (x : α) (s : β → α) (l : List β) :
    countIn x (l.map s) = listSumNat (l.map fun i => if s i = x then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, countIn, listSumNat, ih]

private theorem vecNodup_map_inj {α β : Type} (f : α → β)
    (hInj : ∀ a b, f a = f b → a = b) :
    {l : List α} → VecNodup l → VecNodup (l.map f)
  | [], .nil => .nil
  | _ :: _, .cons hNot hTl =>
    .cons (fun hIn => by
      obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hIn
      exact hNot (hInj y _ hyEq ▸ hy)) (vecNodup_map_inj f hInj hTl)

/-- A bijection of the coins that preserves the samples preserves the count of every outcome. -/
theorem sampleDist_countIn_eq_of_bijection {α : Type} [DecidableEq α]
    (d₁ d₂ : SampleDist α)
    (f : Fin d₁.card → Fin d₂.card) (g : Fin d₂.card → Fin d₁.card)
    (hgf : ∀ i, g (f i) = i) (hfg : ∀ j, f (g j) = j)
    (hSample : ∀ i, d₂.sample (f i) = d₁.sample i) (x : α) :
    countIn x d₁.vals = countIn x d₂.vals := by
  unfold SampleDist.vals
  rw [countIn_map_eq_listSumNat, countIn_map_eq_listSumNat]
  have hMapEq :
      (finRange d₁.card).map (fun i => if d₁.sample i = x then 1 else 0) =
      ((finRange d₁.card).map f).map (fun j => if d₂.sample j = x then 1 else 0) := by
    rw [List.map_map]
    refine congrArg (fun fn => List.map fn (finRange d₁.card)) ?_
    funext i
    dsimp only [Function.comp]
    rw [hSample i]
  rw [hMapEq]
  have hInj : ∀ a b : Fin d₁.card, f a = f b → a = b := by
    intro a b hEq
    have := congrArg g hEq
    rwa [hgf a, hgf b] at this
  apply listSumNat_map_eq_of_support _ ((finRange d₁.card).map f) (finRange d₂.card)
    (vecNodup_map_inj f hInj (nodup_finRange d₁.card)) (nodup_finRange d₂.card)
  intro j _
  constructor
  · intro _; exact mem_finRange j
  · intro _; exact List.mem_map.mpr ⟨g j, mem_finRange (g j), hfg j⟩

/-- Two distributions related by a bijection of the coins that preserves the samples are at distance zero. -/
theorem sampleDist_tv_zero_of_bijection {α : Type} [DecidableEq α]
    (d₁ d₂ : SampleDist α) (hCard : d₁.card = d₂.card)
    (f : Fin d₁.card → Fin d₂.card) (g : Fin d₂.card → Fin d₁.card)
    (hgf : ∀ i, g (f i) = i) (hfg : ∀ j, f (g j) = j)
    (hSample : ∀ i, d₂.sample (f i) = d₁.sample i) :
    (SampleDist.tv d₁ d₂).num = 0 := by
  unfold SampleDist.tv
  dsimp only
  apply listSumNat_map_eq_zero
  intro x _
  rw [sampleDist_countIn_eq_of_bijection d₁ d₂ f g hgf hfg hSample x, hCard,
      absDiff, Nat.sub_self]

/-- Distance zero is within every bound. -/
theorem sampleDist_tv_zero_le {α : Type} [DecidableEq α]
    {d₁ d₂ : SampleDist α} {ε : QProb}
    (hZero : (SampleDist.tv d₁ d₂).num = 0) :
    QProb.le (SampleDist.tv d₁ d₂) ε := by
  unfold QProb.le
  rw [hZero, Nat.zero_mul]
  exact Nat.zero_le _

/-- A bound on the distance from `d₂` holds from any `d₁` at distance zero of it. -/
theorem sampleDist_tv_le_of_zero_left {α : Type} [DecidableEq α]
    {d₁ d₂ d₃ : SampleDist α} {ε : QProb}
    (hZero : (SampleDist.tv d₁ d₂).num = 0)
    (hLe : QProb.le (SampleDist.tv d₂ d₃) ε) :
    QProb.le (SampleDist.tv d₁ d₃) ε := by
  have hTri := sampleDistTv_triangle d₁ d₂ d₃
  have hAddZero : QProb.le (QProb.add (SampleDist.tv d₁ d₂) (SampleDist.tv d₂ d₃))
      (SampleDist.tv d₂ d₃) := by
    unfold QProb.le QProb.add
    dsimp only
    rw [hZero, Nat.zero_mul, Nat.zero_add, Nat.mul_assoc,
        Nat.mul_comm (SampleDist.tv d₁ d₂).den (SampleDist.tv d₂ d₃).den, ← Nat.mul_assoc]
    exact Nat.le_refl _
  exact QProb.le_trans hTri (QProb.le_trans hAddZero hLe)

/-- A bound on the distance to `d₂` holds to any `d₃` at distance zero of it. -/
theorem sampleDist_tv_le_of_zero_right {α : Type} [DecidableEq α]
    {d₁ d₂ d₃ : SampleDist α} {ε : QProb}
    (hZero : (SampleDist.tv d₂ d₃).num = 0)
    (hLe : QProb.le (SampleDist.tv d₁ d₂) ε) :
    QProb.le (SampleDist.tv d₁ d₃) ε := by
  have hTri := sampleDistTv_triangle d₁ d₂ d₃
  have hAddZero : QProb.le (QProb.add (SampleDist.tv d₁ d₂) (SampleDist.tv d₂ d₃))
      (SampleDist.tv d₁ d₂) := by
    unfold QProb.le QProb.add
    dsimp only
    rw [hZero, Nat.zero_mul, Nat.add_zero, Nat.mul_assoc,
        Nat.mul_comm (SampleDist.tv d₂ d₃).den (SampleDist.tv d₁ d₂).den, ← Nat.mul_assoc]
    exact Nat.le_refl _
  exact QProb.le_trans hTri (QProb.le_trans hAddZero hLe)

/-! ## Distributions of one bit -/

private theorem countIn_bool_add : (l : List Bool) → countIn true l + countIn false l = l.length
  | [] => rfl
  | b :: l => by
    have ih := countIn_bool_add l
    cases b <;> simp [countIn] <;> omega

theorem length_finRange : (n : Nat) → (finRange n).length = n
  | 0 => rfl
  | n + 1 => by simp only [finRange, List.length_cons, List.length_map, length_finRange n]

/-- A bit that some involution of the coins flips is `true` as often as `false`. -/
theorem countIn_true_eq_false_of_flip (d : SampleDist Bool) (f : Fin d.card → Fin d.card) (hf : ∀ i, f (f i) = i)
    (hflip : ∀ i, d.sample (f i) = !d.sample i) : countIn true d.vals = countIn false d.vals := by
  have hnot : countIn true d.vals = countIn true (d.map not).vals :=
    sampleDist_countIn_eq_of_bijection d (d.map not) f f hf hf
      (fun i => by show (!d.sample (f i)) = d.sample i; rw [hflip, Bool.not_not]) true
  have h₁ : countIn true (d.map not).vals =
      listSumNat ((finRange d.card).map fun i => if (!d.sample i) = true then 1 else 0) :=
    countIn_map_eq_listSumNat true (fun i => !d.sample i) (finRange d.card)
  have h₂ : countIn false d.vals = listSumNat ((finRange d.card).map fun i => if d.sample i = false then 1 else 0) :=
    countIn_map_eq_listSumNat false d.sample (finRange d.card)
  rw [hnot, h₁, h₂]
  refine congrArg (fun k => listSumNat ((finRange d.card).map k)) (funext fun i => ?_)
  cases d.sample i <;> rfl

/-- A bit that is always `true` and one that is `true` as often as `false` are at distance one half. -/
theorem sampleDist_tv_half (d e : SampleDist Bool) (hd : ∀ i, d.sample i = true)
    (he : countIn true e.vals = countIn false e.vals) : (SampleDist.tv d e).num * 2 = (SampleDist.tv d e).den := by
  have hlen : ∀ d : SampleDist Bool, countIn true d.vals + countIn false d.vals = d.card := fun d => by
    rw [countIn_bool_add, SampleDist.vals, List.length_map, length_finRange]
  have hd0 : countIn false d.vals = 0 := countIn_eq_zero_of_not_mem false fun hmem => by
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hmem
    rw [hd i] at hi
    cases hi
  have hd1 : countIn true d.vals = d.card := by have := hlen d; omega
  have hecard := hlen e
  have hnum := tvNum_over_supp d e [true, false] (.cons (by decide) (.cons (by decide) .nil))
    (fun x _ => by cases x <;> simp) (fun x _ => by cases x <;> simp)
  simp only [List.map_cons, List.map_nil, listSumNat] at hnum
  rw [hd0, hd1, he] at hnum
  rw [he] at hecard
  have key : ∀ m n k x : Nat, k + k = n → absDiff (m * n) (k * m) + (absDiff (0 * n) (k * m) + 0) = x →
      x * 2 = 2 * m * n := by
    intro m n k x hn hx
    subst hn
    have hm : m * (k + k) = k * m + k * m := by rw [Nat.mul_add, Nat.mul_comm]
    rw [Nat.mul_assoc, hm]
    rw [hm, Nat.zero_mul] at hx
    unfold absDiff at hx
    omega
  exact key d.card e.card (countIn false e.vals) _ hecard hnum

/-! ## The distance and the counting games -/

private theorem absDiff_le_add (a b : Nat) : absDiff a b ≤ a + b := by
  unfold absDiff; omega

private theorem qsum_succ_first : (n : Nat) → (f : Fin (n + 1) → Nat) →
    qsum (n + 1) f = f ⟨0, Nat.zero_lt_succ n⟩ + qsum n (fun i => f i.succ)
  | 0, f => by
    show 0 + f ⟨0, Nat.zero_lt_succ 0⟩ = f ⟨0, Nat.zero_lt_succ 0⟩ + 0
    omega
  | n + 1, f => by
    rw [qsum_succ (n + 1) f, qsum_succ_first n (fun i => f i.castSucc), qsum_succ n (fun i => f i.succ)]
    exact Nat.add_assoc _ _ _

/-- The sum over the list of `Fin n` is the sum `qsum` of the counting games. -/
theorem listSumNat_finRange : (n : Nat) → (f : Fin n → Nat) →
    listSumNat ((finRange n).map f) = qsum n f
  | 0, _ => rfl
  | n + 1, f => by
    rw [qsum_succ_first, ← listSumNat_finRange n (fun i => f i.succ)]
    show f ⟨0, Nat.zero_lt_succ n⟩ + listSumNat (((finRange n).map
      (fun j => (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1)))).map f) = _
    rw [List.map_map]
    first | done | rfl

/-- Two experiments on one coin space that agree unless a bad event happens are within the bad event's share of the coins. -/
theorem tv_le_of_bad {α : Type} [DecidableEq α] (n : Nat) (hn : 0 < n) (real ideal : Fin n → α) (bad : Fin n → Bool)
    (h : ∀ c : Fin n, bad c = false → real c = ideal c) :
    QProb.le (SampleDist.tv ⟨n, hn, real⟩ ⟨n, hn, ideal⟩) ⟨countBadFin n bad, n, hn⟩ := by
  let vals (e : Fin n → α) : List α := (⟨n, hn, e⟩ : SampleDist α).vals
  let hits (e : Fin n → α) (x : α) : Nat := listSumNat ((finRange n).map fun i => if e i = x then 1 else 0)
  let supp : List α := dedupList (vals real ++ vals ideal)
  have hcount : ∀ (e : Fin n → α) (x : α), countIn x (vals e) = hits e x := fun e x =>
    countIn_map_eq_listSumNat x e (finRange n)
  have hreal : ∀ i, real i ∈ supp := fun i => (mem_dedupList_iff _ _).mpr
    (List.mem_append_left _ (List.mem_map.mpr ⟨i, mem_finRange i, rfl⟩))
  have hideal : ∀ i, ideal i ∈ supp := fun i => (mem_dedupList_iff _ _).mpr
    (List.mem_append_right _ (List.mem_map.mpr ⟨i, mem_finRange i, rfl⟩))
  have hnodup : VecNodup supp := nodup_dedupList _
  -- An outcome's count moves only on bad coins, by at most one for `real` and one for `ideal`.
  have hpoint : ∀ x : α, absDiff (hits real x) (hits ideal x) ≤
      listSumNat ((finRange n).map fun i =>
        if bad i then (if real i = x then 1 else 0) + (if ideal i = x then 1 else 0) else 0) := by
    intro x
    refine Nat.le_trans (absDiff_sum_le _ _ _) (listSumNat_map_le _ _ _ fun i _ => ?_)
    show absDiff (if real i = x then 1 else 0) (if ideal i = x then 1 else 0) ≤
      if bad i then (if real i = x then 1 else 0) + (if ideal i = x then 1 else 0) else 0
    cases hb : bad i with
    | false => rw [h i hb]; simp [absDiff]
    | true => exact absDiff_le_add _ _
  -- Summed over the outcomes, each bad coin counts twice.
  have hcoin : ∀ i : Fin n, listSumNat (supp.map fun x =>
        if bad i then (if real i = x then 1 else 0) + (if ideal i = x then 1 else 0) else 0) ≤
      (if bad i then 1 else 0) * 2 := by
    intro i
    cases bad i with
    | false =>
      exact Nat.le_trans
        (Nat.le_of_eq (listSumNat_map_eq_zero supp _ fun x _ => ite_eq_right Bool.false_ne_true)) (Nat.zero_le _)
    | true =>
      have htwo : listSumNat (supp.map fun x =>
          (if real i = x then 1 else 0) + (if ideal i = x then 1 else 0)) = 2 := by
        rw [listSumNat_map_add, listSumNat_map_single supp hnodup _ (hreal i),
          listSumNat_map_single supp hnodup _ (hideal i)]
      exact Nat.le_of_eq htwo
  have hcore : listSumNat (supp.map fun x => absDiff (hits real x) (hits ideal x)) ≤ countBadFin n bad * 2 := by
    refine Nat.le_trans (listSumNat_map_le supp _ _ fun x _ => hpoint x) ?_
    rw [listSumNat_map_swap]
    refine Nat.le_trans (listSumNat_map_le (finRange n) _ _ fun i _ => hcoin i) ?_
    rw [listSumNat_map_mul_right, listSumNat_finRange]
    exact Nat.le_refl _
  have hnum : (SampleDist.tv ⟨n, hn, real⟩ ⟨n, hn, ideal⟩).num =
      listSumNat (supp.map fun x => absDiff (hits real x) (hits ideal x)) * n := by
    rw [← listSumNat_map_mul_right]
    refine congrArg (fun f => listSumNat (supp.map f)) (funext fun x => ?_)
    show absDiff (countIn x (vals real) * n) (countIn x (vals ideal) * n) = absDiff (hits real x) (hits ideal x) * n
    rw [hcount, hcount, absDiff_mul_right]
  show (SampleDist.tv ⟨n, hn, real⟩ ⟨n, hn, ideal⟩).num * n ≤ countBadFin n bad * (2 * n * n)
  rw [hnum]
  have hscaled := Nat.mul_le_mul_right (n * n) hcore
  simp only [Nat.mul_assoc] at hscaled ⊢
  exact hscaled

end Dsig.Prelude.FinDist

#assert_std_axioms
  Dsig.Prelude.FinDist.QProb.le_trans
  Dsig.Prelude.FinDist.QProb.add_le_add
  Dsig.Prelude.FinDist.memBool_eq_true_iff
  Dsig.Prelude.FinDist.memBool_eq_false_iff
  Dsig.Prelude.FinDist.mem_finRange
  Dsig.Prelude.FinDist.nodup_finRange
  Dsig.Prelude.FinDist.listSumNat_map_add
  Dsig.Prelude.FinDist.listSumNat_map_le
  Dsig.Prelude.FinDist.listSumNat_map_mul_right
  Dsig.Prelude.FinDist.listSumNat_map_const
  Dsig.Prelude.FinDist.listSumNat_map_swap
  Dsig.Prelude.FinDist.listSumNat_map_eq_zero
  Dsig.Prelude.FinDist.listSumNat_map_single
  Dsig.Prelude.FinDist.mem_dedupList_iff
  Dsig.Prelude.FinDist.nodup_dedupList
  Dsig.Prelude.FinDist.listSumNat_map_eq_of_support
  Dsig.Prelude.FinDist.countIn_eq_zero_of_not_mem
  Dsig.Prelude.FinDist.absDiff_mul_right
  Dsig.Prelude.FinDist.absDiff_sum_le
  Dsig.Prelude.FinDist.sampleDist_tv_map_le
  Dsig.Prelude.FinDist.sampleDistTv_triangle
  Dsig.Prelude.FinDist.tv_zero_counts
  Dsig.Prelude.FinDist.counts_tv_zero
  Dsig.Prelude.FinDist.sampleDist_tv_zero_symm
  Dsig.Prelude.FinDist.sampleDist_tv_self
  Dsig.Prelude.FinDist.countIn_map_eq_listSumNat
  Dsig.Prelude.FinDist.sampleDist_countIn_eq_of_bijection
  Dsig.Prelude.FinDist.sampleDist_tv_zero_of_bijection
  Dsig.Prelude.FinDist.sampleDist_tv_zero_le
  Dsig.Prelude.FinDist.sampleDist_tv_le_of_zero_left
  Dsig.Prelude.FinDist.sampleDist_tv_le_of_zero_right
  Dsig.Prelude.FinDist.listSumNat_finRange
  Dsig.Prelude.FinDist.tv_le_of_bad
  Dsig.Prelude.FinDist.length_finRange
  Dsig.Prelude.FinDist.countIn_true_eq_false_of_flip
  Dsig.Prelude.FinDist.sampleDist_tv_half
