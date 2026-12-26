-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Prelude.FinDist

/-! # Counting pretender triples (BEEP, Theorem 3.4)

For each seed choose one consistent pretender per bad challenge. Two
different challenges determine a line. At most `K` chosen points lie on
that line, so a seed with at least `t` bad challenges contributes at least
`t (t-1) (t-K)` ordered triples. In the other direction the lists of
possible pretenders are fixed before the seed is drawn. A given off-line
triple can be consistent for at most `E` seeds.

The seed list counts draws with multiplicity. No enumeration of all
codewords or all prover replies is required. -/

namespace Dsig.Crypto.Beep

open Classical Dsig.Prelude.FinDist
set_option autoImplicit false

variable {A C Z : Type}

/-- The total weight dominates the number of entries above a threshold,
times the threshold. -/
private theorem mass {X : Type} (xs : List X) (w : X → Nat) (k : Nat)
    (b : X → Bool) (h : ∀ x, b x → k ≤ w x) :
    xs.countP b * k ≤ listSumNat (xs.map w) := by
  induction xs with
  | nil => simp [listSumNat]
  | cons x xs ih =>
    rw [List.countP_cons, Nat.add_mul, Nat.add_comm, List.map_cons, listSumNat]
    refine Nat.add_le_add ?_ ih
    by_cases hb : b x
    · simpa [hb] using h x hb
    · simp [hb]

/-- Distinct challenges can each contribute a point, even when the list
of candidates contains duplicates. -/
private theorem representatives (pool : List (A × C)) (w : A × C → Nat)
    (xs : List A) (f : A → C) (k : Nat) (hn : xs.Nodup)
    (h : ∀ a ∈ xs, (a, f a) ∈ pool ∧ k ≤ w (a, f a)) :
    xs.length * k ≤ listSumNat (pool.map w) := by
  let b := fun p => decide (k ≤ w p)
  have sub : xs ⊆ (pool.filter b).map Prod.fst := by
    intro a ha
    obtain ⟨hm, hw⟩ := h a ha
    exact List.mem_map.2 ⟨(a, f a), List.mem_filter.2 ⟨hm, decide_eq_true hw⟩, rfl⟩
  have le := hn.length_le_of_subset sub
  rw [List.length_map, ← List.countP_eq_length_filter] at le
  exact Nat.le_trans (Nat.mul_le_mul_right k le) (mass pool w k b fun _ hb => of_decide_eq_true hb)

/-- Discard at most `d` exceptions before counting representatives. -/
private theorem except (pool : List (A × C)) (w : A × C → Nat)
    (xs : List A) (f : A → C) (k d : Nat) (hn : xs.Nodup)
    (good : A → Prop)
    (few : ∀ ys : List A, ys.Nodup → (∀ a ∈ ys, a ∈ xs ∧ ¬good a) → ys.length ≤ d)
    (h : ∀ a ∈ xs, good a → (a, f a) ∈ pool ∧ k ≤ w (a, f a)) :
    (xs.length - d) * k ≤ listSumNat (pool.map w) := by
  let b := fun a => decide (good a)
  have bound := few (xs.filter (fun a => ¬b a)) (hn.sublist List.filter_sublist) (by
    intro a ha
    simpa [b] using List.mem_filter.1 ha)
  have part := List.length_eq_countP_add_countP b (l := xs)
  simp only [List.countP_eq_length_filter] at part
  have size : xs.length - d ≤ (xs.filter b).length := by omega
  refine Nat.le_trans (Nat.mul_le_mul_right k size)
    (representatives pool w _ f k (hn.sublist List.filter_sublist) ?_)
  intro a ha
  obtain ⟨hm, hg⟩ := List.mem_filter.1 ha
  exact h a hm (of_decide_eq_true hg)

/-- Exchange the order of two finite sums and use a uniform cap. -/
private theorem swap_cap {X : Type} (zs : List Z) (xs : List X)
    (w : Z → X → Nat) (k : Nat)
    (cap : ∀ x, listSumNat (zs.map fun z => w z x) ≤ k) :
    listSumNat (zs.map fun z => listSumNat (xs.map (w z))) ≤ xs.length * k := by
  rw [listSumNat_map_swap zs xs w, ← listSumNat_map_const xs k]
  exact listSumNat_map_le _ _ _ (fun x _ => cap x)

private theorem hits (zs : List Z) (b : Z → Bool) :
    listSumNat (zs.map fun z => if b z then 1 else 0) = zs.countP b := by
  induction zs with
  | nil => rfl
  | cons z zs ih => rw [List.countP_cons, List.map_cons, listSumNat, ih, Nat.add_comm]

private theorem pool_exists (As : List A) (pret : A → C → Prop) {L : Nat}
    (hlists : ∀ a, ∃ cs : List C, cs.length ≤ L ∧ ∀ c, pret a c → c ∈ cs) :
    ∃ pool : List (A × C), pool.length ≤ As.length * L ∧
      ∀ a ∈ As, ∀ c, pret a c → (a,c) ∈ pool := by
  induction As with
  | nil => exact ⟨[], by simp⟩
  | cons a as ih =>
    obtain ⟨cs, hc, cover⟩ := hlists a
    obtain ⟨pool, hp, tail⟩ := ih
    refine ⟨(cs.map fun c => (a,c)) ++ pool, ?_, ?_⟩
    · rw [List.length_append, List.length_map, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add hp hc
    intro b hb c hc
    rcases List.mem_cons.1 hb with rfl | hb
    · exact List.mem_append.2 (.inl (List.mem_map.2 ⟨c, cover c hc, rfl⟩))
    · exact List.mem_append.2 (.inr (tail b hb c hc))

/-- Ordered triple count, with an arbitrary bad-seed threshold. This
includes the affine case, where the challenge set has size `q²`. -/
theorem counting_bound_at [Nonempty C] (As : List A) (Zs : List Z)
    (pret : A → C → Prop) (consistent : Z → A → C → Prop)
    (off : (A × C) → (A × C) → (A × C) → Prop) (t : Nat)
    {K L E : Nat} (hn : As.Nodup)
    (hlists : ∀ a, ∃ cs : List C, cs.length ≤ L ∧ ∀ c, pret a c → c ∈ cs)
    (hline : ∀ (p q : A × C), p.1 ≠ q.1 → ∀ (xs : List A) (f : A → C),
      xs.Nodup → (∀ a ∈ xs, pret a (f a)) →
      (∀ a ∈ xs, ¬ off p q (a, f a)) → xs.length ≤ K)
    (hfreq : ∀ p q r, off p q r → Zs.countP (fun z =>
      decide (consistent z p.1 p.2 ∧ consistent z q.1 q.2 ∧ consistent z r.1 r.2)) ≤ E) :
    Zs.countP (fun z => decide (t ≤ As.countP (fun a =>
      decide (∃ c, pret a c ∧ consistent z a c)))) * (t * (t - 1) * (t - K)) ≤
      (As.length * L)^3 * E := by
  obtain ⟨pool, hlen, cover⟩ := pool_exists As pret hlists
  let hit := fun z (p q r : A × C) =>
    decide (consistent z p.1 p.2 ∧ consistent z q.1 q.2 ∧ consistent z r.1 r.2)
  let w := fun z p q r => if off p q r then (if hit z p q r then 1 else 0) else 0
  let w₂ := fun z p q => listSumNat (pool.map (w z p q))
  let w₁ := fun z p => listSumNat (pool.map (w₂ z p))
  let total := fun z => listSumNat (pool.map (w₁ z))
  have upper : listSumNat (Zs.map total) ≤ (As.length * L)^3 * E := by
    have le : pool.length * (pool.length * (pool.length * E)) ≤ (As.length * L)^3 * E := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_two, ← Nat.pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlen _)
    refine Nat.le_trans (swap_cap Zs pool w₁ _ ?_) le
    intro p
    refine swap_cap Zs pool (fun z => w₂ z p) _ ?_
    intro q
    refine swap_cap Zs pool (fun z => w z p q) _ ?_
    intro r
    by_cases ho : off p q r
    · simp only [w, ho, ↓reduceIte]
      rw [hits Zs (fun z => hit z p q r)]
      exact hfreq p q r ho
    · simp only [w, ho, ↓reduceIte, listSumNat_map_const, Nat.mul_zero, Nat.zero_le]
  refine Nat.le_trans (mass Zs total _ _ ?_) upper
  intro z hz
  let xs := As.filter fun a => decide (∃ c, pret a c ∧ consistent z a c)
  have hxs : xs.Nodup := hn.sublist List.filter_sublist
  have size : t ≤ xs.length := by
    rw [show xs.length = _ from (List.countP_eq_length_filter (l := As)
      (p := fun a => decide (∃ c, pret a c ∧ consistent z a c))).symm]
    exact of_decide_eq_true hz
  have select : ∀ a, ∃ c, a ∈ xs → pret a c ∧ consistent z a c := by
    intro a
    by_cases ha : a ∈ xs
    · obtain ⟨c, hc⟩ := of_decide_eq_true (List.mem_filter.1 ha).2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨Classical.choice (inferInstance : Nonempty C), fun h => False.elim (ha h)⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice select
  have mem : ∀ a ∈ xs, (a, f a) ∈ pool :=
    fun a ha => cover a (List.mem_filter.1 ha).1 _ (hf a ha).1
  rw [Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_right _ size)
    (representatives pool (w₁ z) xs f _ hxs ?_)
  intro a ha
  refine ⟨mem a ha, Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right size 1))
    (except pool (w₂ z (a, f a)) xs f _ 1 hxs (fun b => a ≠ b) ?_ ?_)⟩
  · intro ys hy he
    apply List.Nodup.length_le_of_subset (l₂ := [a]) hy
    intro b hb
    exact List.mem_singleton.2 (Classical.byContradiction (fun h => (he b hb).2 (Ne.symm h)))
  intro b hb hab
  refine ⟨mem b hb, ?_⟩
  rw [← Nat.mul_one (t - K)]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right size K))
    (except pool (w z (a,f a) (b,f b)) xs f 1 K hxs
      (fun c => off (a, f a) (b, f b) (c, f c)) ?_ ?_)
  · intro ys hy he
    exact hline (a, f a) (b, f b) hab ys f hy
      (fun c hc => (hf c (he c hc).1).1) (fun c hc => (he c hc).2)
  intro c hc ho
  exact ⟨mem c hc, by simp [w, ho, hit, (hf a ha).2, (hf b hb).2, (hf c hc).2]⟩

/-- With `t = K + 1`, the denominator is at least `K²`. In particular
take `K = ⌊δ n⌋ + 1` for scalar folding. -/
theorem counting_bound [Nonempty C] (As : List A) (Zs : List Z)
    (pret : A → C → Prop) (consistent : Z → A → C → Prop)
    (off : (A × C) → (A × C) → (A × C) → Prop)
    {K L E : Nat} (hn : As.Nodup)
    (hlists : ∀ a, ∃ cs : List C, cs.length ≤ L ∧ ∀ c, pret a c → c ∈ cs)
    (hline : ∀ (p q : A × C), p.1 ≠ q.1 → ∀ (xs : List A) (f : A → C),
      xs.Nodup → (∀ a ∈ xs, pret a (f a)) →
      (∀ a ∈ xs, ¬ off p q (a, f a)) → xs.length ≤ K)
    (hfreq : ∀ p q r, off p q r → Zs.countP (fun z =>
      decide (consistent z p.1 p.2 ∧ consistent z q.1 q.2 ∧ consistent z r.1 r.2)) ≤ E) :
    Zs.countP (fun z => decide (K < As.countP (fun a =>
      decide (∃ c, pret a c ∧ consistent z a c)))) * K^2 ≤ (As.length * L)^3 * E := by
  have h := counting_bound_at As Zs pret consistent off (K + 1) hn hlists hline hfreq
  have le : K^2 ≤ (K+1) * (K+1-1) * (K+1-K) := by
    rw [Nat.pow_two, show K+1-1 = K by omega, show K+1-K = 1 by omega, Nat.mul_one]
    exact Nat.mul_le_mul_right _ (Nat.le_succ K)
  exact Nat.le_trans (Nat.mul_le_mul_left _ le) h

#assert_std_axioms counting_bound_at counting_bound
end Dsig.Crypto.Beep
