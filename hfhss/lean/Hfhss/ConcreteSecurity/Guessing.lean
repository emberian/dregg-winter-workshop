import Hfhss.ConcreteSecurity.Dual

/-!
# Candidate lists over a product distribution (`ConcreteSecurity/Guessing.lean`)

The hybrid attack guesses `g` secret coordinates with a list of `N` distinct candidate vectors.
A coordinate takes value index `i` with probability `w[i] / W`, `W = Σ w`; a vector `v` has
weight `wt w v = Π w[v_j]` and probability `wt w v / W^g`.

`guess_weigh` is the bound that replaces the estimator's enumeration of the probability-ordered
list: for **every** list `S` of distinct vectors of length `g` and every natural `Λ`,

  `Λ · Σ_{v ∈ S} wt v  ≤  |S| · Λ² + (Σ_i w[i]²)^g`.

It follows from `x Λ ≤ Λ² + x²` applied to each weight and `Σ_v wt(v)² = (Σ_i w[i]²)^g`. In
probability terms: mass `≤ λ N + 2^(-g H₂) / λ` with `H₂` the collision entropy of one coordinate.
`GuessList.tradeoff` restates it over the field for all `g ≥ g₀` at once.
-/

namespace Hfhss.ConcreteSecurity

open Lean.Grind Std

attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

namespace Guess

/-- Weight of a vector of value indices. -/
def wt (w : List Nat) : List Nat → Nat
  | [] => 1
  | i :: v => w.getD i 0 * wt w v

/-- Sum of `f` over a list. -/
def lsum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: l => f x + lsum f l

/-- All vectors of length `g` with entries below `k`. -/
def allVecs (k : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | g + 1 => (List.range k).flatMap (fun i => (allVecs k g).map (i :: ·))

theorem lsum_append {α : Type} (f : α → Nat) : ∀ l₁ l₂ : List α, lsum f (l₁ ++ l₂) = lsum f l₁ + lsum f l₂
  | [], _ => by simp [lsum]
  | x :: l₁, l₂ => by simp [lsum, lsum_append f l₁ l₂]; omega

theorem lsum_map_cons (w : List Nat) (i : Nat) : ∀ A : List (List Nat),
    lsum (wt w) (A.map (i :: ·)) = w.getD i 0 * lsum (wt w) A
  | [] => by simp [lsum]
  | v :: A => by simp [lsum, wt, lsum_map_cons w i A, Nat.mul_add]

theorem lsum_flatMap (w : List Nat) (A : List (List Nat)) : ∀ L : List Nat,
    lsum (wt w) (L.flatMap (fun i => A.map (i :: ·))) = lsum (fun i => w.getD i 0) L * lsum (wt w) A
  | [] => by simp [lsum]
  | i :: L => by
    simp only [List.flatMap_cons, lsum_append, lsum_map_cons, lsum, lsum_flatMap w A L, Nat.add_mul]

theorem lsum_allVecs (w : List Nat) (k : Nat) : ∀ g : Nat,
    lsum (wt w) (allVecs k g) = lsum (fun i => w.getD i 0) (List.range k) ^ g
  | 0 => by simp [allVecs, lsum, wt]
  | g + 1 => by
    simp only [allVecs, lsum_flatMap, lsum_allVecs w k g, Nat.pow_succ]; exact Nat.mul_comm _ _

theorem mem_allVecs (k : Nat) : ∀ (v : List Nat), (∀ i ∈ v, i < k) → v ∈ allVecs k v.length
  | [], _ => by simp [allVecs]
  | i :: v, h => by
    simp only [List.length_cons, allVecs, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨i, h i (List.mem_cons_self ..), v,
      mem_allVecs k v (fun j hj => h j (List.mem_cons_of_mem _ hj)), rfl⟩

theorem lsum_erase {α : Type} [DecidableEq α] (f : α → Nat) (a : α) : ∀ L : List α, a ∈ L →
    lsum f L = f a + lsum f (L.erase a)
  | [], h => by cases h
  | x :: L, h => by
    by_cases hx : x = a
    · subst hx; simp [lsum]
    · have ha : a ∈ L := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hx
        · exact h
      have hxa : (x == a) = false := by simpa using hx
      simp only [lsum, List.erase_cons, hxa, lsum_erase f a L ha]
      simp only [Bool.false_eq_true, ite_false, lsum]
      omega

/-- The sum over a duplicate-free list contained in `L` is at most the sum over `L`. -/
theorem lsum_le_of_nodup_subset {α : Type} [DecidableEq α] (f : α → Nat) : ∀ (S L : List α),
    S.Nodup → (∀ v ∈ S, v ∈ L) → lsum f S ≤ lsum f L
  | [], _, _, _ => Nat.zero_le _
  | a :: S, L, hnd, hsub => by
    have haL : a ∈ L := hsub a (List.mem_cons_self ..)
    have hnd' := List.nodup_cons.mp hnd
    have hsub' : ∀ v ∈ S, v ∈ L.erase a := by
      intro v hv
      have hva : v ≠ a := fun h => hnd'.1 (h ▸ hv)
      exact (List.mem_erase_of_ne hva).mpr (hsub v (List.mem_cons_of_mem _ hv))
    have ih := lsum_le_of_nodup_subset f S (L.erase a) hnd'.2 hsub'
    rw [lsum_erase f a L haL]
    simp only [lsum]
    omega

/-- Squared weights. -/
def sq (w : List Nat) : List Nat := w.map (fun x => x * x)

theorem getD_sq (w : List Nat) (i : Nat) : (sq w).getD i 0 = w.getD i 0 * w.getD i 0 := by
  unfold sq
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp

theorem wt_sq (w : List Nat) : ∀ v : List Nat, wt (sq w) v = wt w v * wt w v
  | [] => rfl
  | i :: v => by
    simp only [wt, getD_sq, wt_sq w v]
    ac_rfl

theorem lsum_getD_range : ∀ w : List Nat, lsum (fun i => w.getD i 0) (List.range w.length) = w.sum := by
  intro w
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.length_cons, List.range_succ_eq_map]
    have hmap : ∀ L : List Nat, lsum (fun i => (x :: w).getD i 0) (L.map Nat.succ) = lsum (fun i => w.getD i 0) L := by
      intro L
      induction L with
      | nil => rfl
      | cons j L ihL =>
        show (x :: w).getD (j + 1) 0 + lsum (fun i => (x :: w).getD i 0) (L.map Nat.succ)
          = w.getD j 0 + lsum (fun i => w.getD i 0) L
        rw [ihL]; rfl
    show (x :: w).getD 0 0 + lsum (fun i => (x :: w).getD i 0) ((List.range w.length).map Nat.succ) = _
    rw [hmap, ih, List.sum_cons]; rfl

theorem weigh_one (x Λ : Nat) : x * Λ ≤ Λ * Λ + x * x := by
  rcases Nat.le_total x Λ with h | h
  · exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.le_add_right _ _)
  · exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_left _ _)

theorem weigh_list (w : List Nat) (Λ : Nat) : ∀ S : List (List Nat),
    lsum (wt w) S * Λ ≤ S.length * (Λ * Λ) + lsum (wt (sq w)) S
  | [] => by simp [lsum]
  | v :: S => by
    have h1 := weigh_one (wt w v) Λ
    have h2 := weigh_list w Λ S
    simp only [lsum, List.length_cons, Nat.add_mul, wt_sq]
    omega

/-- **Weighing bound.** For every list `S` of distinct vectors of length `g` over the support and
    every `Λ`: `Λ · Σ_S wt ≤ |S| · Λ² + (Σ w²)^g`. -/
theorem guess_weigh (w : List Nat) (g Λ : Nat) (S : List (List Nat)) (hnd : S.Nodup)
    (hS : ∀ v ∈ S, v.length = g ∧ ∀ i ∈ v, i < w.length) :
    lsum (wt w) S * Λ ≤ S.length * (Λ * Λ) + (sq w).sum ^ g := by
  have hsub : ∀ v ∈ S, v ∈ allVecs w.length g := by
    intro v hv
    obtain ⟨hl, hi⟩ := hS v hv
    rw [← hl]; exact mem_allVecs _ v hi
  have h1 := lsum_le_of_nodup_subset (wt (sq w)) S _ hnd hsub
  have hlen : (sq w).length = w.length := by simp [sq]
  rw [← hlen, lsum_allVecs, lsum_getD_range] at h1
  have h2 := weigh_list w Λ S
  omega

/-- Total mass: `Σ_S wt ≤ W^g`. -/
theorem guess_total (w : List Nat) (g : Nat) (S : List (List Nat)) (hnd : S.Nodup)
    (hS : ∀ v ∈ S, v.length = g ∧ ∀ i ∈ v, i < w.length) :
    lsum (wt w) S ≤ w.sum ^ g := by
  have hsub : ∀ v ∈ S, v ∈ allVecs w.length g := by
    intro v hv
    obtain ⟨hl, hi⟩ := hS v hv
    rw [← hl]; exact mem_allVecs _ v hi
  have h1 := lsum_le_of_nodup_subset (wt w) S _ hnd hsub
  rwa [lsum_allVecs, lsum_getD_range] at h1

end Guess

section Field

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

/-- A list of `N` distinct candidate vectors for `g` coordinates, drawn from the support of the
    weights `w`, whose total probability is at least `mass > 0`. -/
def GuessList (w : List Nat) (g N : Nat) (mass : K) : Prop :=
  ∃ S : List (List Nat), S.Nodup ∧ (∀ v ∈ S, v.length = g ∧ ∀ i ∈ v, i < w.length) ∧ S.length = N ∧
    0 < mass ∧ mass * ((w.sum : Nat) : K) ^ g ≤ ((Guess.lsum (Guess.wt w) S : Nat) : K)

namespace GuessList

variable {w : List Nat} {g N : Nat} {mass : K}

theorem mass_pos (h : GuessList w g N mass) : 0 < mass := by
  obtain ⟨S, _, _, _, hm, _⟩ := h; exact hm

theorem mass_le_one (h : GuessList w g N mass) (hW : 0 < w.sum) : mass ≤ 1 := by
  obtain ⟨S, hnd, hS, _, _, hμ⟩ := h
  have h1 := OrderedRing.natCast_le_natCast_of_le (R := K) _ _ (Guess.guess_total w g S hnd hS)
  rw [Semiring.natCast_pow] at h1
  have hp : (0 : K) < ((w.sum : Nat) : K) ^ g := pow_pos' (natCast_pos' hW) g
  apply le_of_mul_le_mul_left' hp
  grind

theorem N_pos (h : GuessList w g N mass) (hW : 0 < w.sum) : 0 < N := by
  obtain ⟨S, _, _, hlen, hm, hμ⟩ := h
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · exfalso
    have hS : S = [] := List.length_eq_zero_iff.mp (hlen.trans h0)
    subst hS
    have hp : (0 : K) < ((w.sum : Nat) : K) ^ g := pow_pos' (natCast_pos' hW) g
    have := OrderedRing.mul_pos hm hp
    have h00 : ((Guess.lsum (Guess.wt w) [] : Nat) : K) = 0 := by
      show ((0 : Nat) : K) = 0; grind
    grind
  · exact h0

/-- **Mass / list-size trade-off, uniform in `g ≥ g₀`.** With `W = Σ w` and `M₂ = Σ w²`:
    `mass · Λ · W^g₀ ≤ N · Λ² + M₂^g₀` for every natural `Λ`. -/
theorem tradeoff (h : GuessList w g N mass) (hW : 0 < w.sum) (hM : (Guess.sq w).sum ≤ w.sum * w.sum)
    {g₀ : Nat} (hg : g₀ ≤ g) (Λ : Nat) :
    mass * (Λ : K) * ((w.sum : Nat) : K) ^ g₀
      ≤ (N : K) * ((Λ : K) * (Λ : K)) + (((Guess.sq w).sum : Nat) : K) ^ g₀ := by
  obtain ⟨S, hnd, hS, hlen, hm, hμ⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k, g = g₀ + k := ⟨g - g₀, by omega⟩
  have hw := Guess.guess_weigh w (g₀ + k) (Λ * w.sum ^ k) S hnd hS
  rw [hlen] at hw
  have hpow : (Guess.sq w).sum ^ (g₀ + k) ≤ (Guess.sq w).sum ^ g₀ * (w.sum ^ k * w.sum ^ k) := by
    rw [Nat.pow_add, ← Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM k)
  have hN : Guess.lsum (Guess.wt w) S * (Λ * w.sum ^ k)
      ≤ (N * (Λ * Λ) + (Guess.sq w).sum ^ g₀) * (w.sum ^ k * w.sum ^ k) := by
    have e : N * (Λ * w.sum ^ k * (Λ * w.sum ^ k)) = N * (Λ * Λ) * (w.sum ^ k * w.sum ^ k) := by ac_rfl
    rw [Nat.add_mul, ← e]
    omega
  have hK := OrderedRing.natCast_le_natCast_of_le (R := K) _ _ hN
  simp only [Semiring.natCast_mul, Semiring.natCast_add, Semiring.natCast_pow] at hK
  rw [Semiring.pow_add] at hμ
  have hWk : (0 : K) < ((w.sum : Nat) : K) ^ k := pow_pos' (natCast_pos' hW) k
  have hΛ : (0 : K) ≤ (Λ : K) := OrderedRing.natCast_nonneg
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right hμ
    (show (0 : K) ≤ (Λ : K) * ((w.sum : Nat) : K) ^ k from OrderedRing.mul_nonneg hΛ (Preorder.le_of_lt hWk))
  apply le_of_mul_le_mul_left' (OrderedRing.mul_pos hWk hWk)
  generalize ((w.sum : Nat) : K) ^ k = Wk at *
  generalize ((w.sum : Nat) : K) ^ g₀ = W0 at *
  generalize (((Guess.sq w).sum : Nat) : K) ^ g₀ = M0 at *
  generalize ((Guess.lsum (Guess.wt w) S : Nat) : K) = μ at *
  generalize (Λ : K) = L at *
  generalize (N : K) = n at *
  grind

end GuessList

end Field

end Hfhss.ConcreteSecurity
