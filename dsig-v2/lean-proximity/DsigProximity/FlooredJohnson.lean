module

public import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Theorem

/-!
# `[CWYZ26]` Theorem 4.10 with the floored Johnson factor

ArkLib (`Verified-zkEVM/ArkLib`, commit `3470fb8379b9e195829cf3c5fb5d632792a68811`) proves
`[CWYZ26]` Theorem 4.10 as `ReedSolomon.exists_affineExceptional_finset_card_map_le_of_interpolation`
with the real Johnson factor `J = n (B - d - 1) / (B² - n (d + 1))`. Bound (4.13) of the paper, and
the accounting's `levelBound`, use `⌊J⌋`. The persistent count goes through a label count whose
number of labels `#T` is a natural number with `#T (B² - n (d + 1)) ≤ n (B - d - 1)`, so
`#T ≤ ⌊J⌋` already; this module keeps that floor instead of passing to `ℝ`.

* `card_le_mul_div_of_fiber_card_le_of_inter_card_le`: the labelled Johnson count in `ℕ`
  (ArkLib's `Finset.card_le_of_fiber_card_le_of_inter_card_le`, floored).
* `card_isAffineExceptional_persistent_map_le_floor`: Lemma 4.5 with `⌊J⌋`
  (ArkLib's `ReedSolomon.card_isAffineExceptional_persistent_map_le`, floored).
* `exists_affineExceptional_finset_card_map_le_floor`: Theorem 4.10 with `⌊J⌋`, at any natural
  thresholds `d + 1 ≤ B < A ≤ n` and any interpolation budgets `(m, D, M)` meeting ArkLib's surplus
  condition (no `η`: ArkLib's internal lemmas take `A` and `B` directly).

`persistentPair` and `card_inter_affinePersistenceSet_le` are `private` in ArkLib's
`ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Persistent.lean`
(lines 90 to 166 at the commit above); they are copied here with their bodies unchanged.
`upstream/arklib-floored-johnson.patch` is the same content as a change to ArkLib itself.
-/

@[expose] public section

open Polynomial Finset ReedSolomon Polynomial.SymbolicInterpolation

namespace DsigProximity

/-- The labelled Johnson count with the floor kept: members with distinct labels have sets
meeting in at most `D` points, each label has at most `M` members, and every set has at least `A`
points of an `n`-point type with `n D < A²`; then there are at most `⌊n (A - D) / (A² - n D)⌋ · M`
members. -/
theorem card_le_mul_div_of_fiber_card_le_of_inter_card_le {α β ι : Type*} [DecidableEq β]
    [Fintype ι] [DecidableEq ι] (C : Finset α) (π : α → β) (S : α → Finset ι) {A D M : ℕ}
    (hden : Fintype.card ι * D < A * A) (hclose : ∀ c ∈ C, A ≤ (S c).card)
    (hpair : ∀ c ∈ C, ∀ c' ∈ C, π c ≠ π c' → (S c ∩ S c').card ≤ D)
    (hfiber : ∀ c ∈ C, (C.filter fun c' ↦ π c' = π c).card ≤ M) :
    C.card ≤ Fintype.card ι * (A - D) / (A * A - Fintype.card ι * D) * M := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, -⟩
  · simp
  have : Nonempty α := ⟨c₀⟩
  set T := C.image π
  have hCT : C.card ≤ M * T.card := card_le_mul_card_image C M fun p hp ↦ by
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hp
    exact hfiber c hc
  have hrep : ∀ p ∈ T, ∃ c ∈ C, π c = p := fun p hp ↦ mem_image.mp hp
  choose! rep hrepC hrepπ using hrep
  have hJ := card_mul_sq_sub_card_mul_le_of_inter_card_le T (S ∘ rep) A D
    (fun p hp ↦ hclose _ (hrepC p hp)) fun p hp p' hp' hne ↦
      hpair _ (hrepC p hp) _ (hrepC p' hp') (by rwa [hrepπ p hp, hrepπ p' hp'])
  have hT : T.card ≤ Fintype.card ι * (A - D) / (A * A - Fintype.card ι * D) :=
    (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hden)).mpr hJ
  calc C.card ≤ M * T.card := hCT
    _ ≤ M * (Fintype.card ι * (A - D) / (A * A - Fintype.card ι * D)) :=
        Nat.mul_le_mul_left M hT
    _ = _ := Nat.mul_comm _ _

variable {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι]

/-- Copy of ArkLib's `private` `ReedSolomon.persistentPair` (`Persistent.lean:91` at
`3470fb83`), body unchanged: the rational pair `(P - (α + β X) H / L, H / L)`. -/
noncomputable def persistentPair (α β : F) (P H L : F[X]) : RatFunc F × RatFunc F :=
  (algebraMap F[X] (RatFunc F) P - algebraMap F[X] (RatFunc F) (affineMultiplier α β) *
      (algebraMap F[X] (RatFunc F) H / algebraMap F[X] (RatFunc F) L),
    algebraMap F[X] (RatFunc F) H / algebraMap F[X] (RatFunc F) L)

open Classical in
/-- Copy of ArkLib's `private` `ReedSolomon.card_inter_affinePersistenceSet_le`
(`Persistent.lean:99` at `3470fb83`), statement and proof unchanged: persistence sets for
candidates of degree at most `d` with distinct rational pairs have at most `d + 1` common
points. -/
theorem card_inter_affinePersistenceSet_le {domain : ι ↪ F} {f g : ι → F} {d : ℕ}
    {α₀ β₀ α₁ β₁ : F} {P₀ H₀ L₀ P₁ H₁ L₁ : F[X]} (hP₀ : P₀.degree ≤ d) (hP₁ : P₁.degree ≤ d)
    (hL₀ : L₀ ≠ 0) (hL₁ : L₁ ≠ 0) (hL₀d : L₀.degree ≤ 1) (hL₁d : L₁.degree ≤ 1)
    (hH₀ : H₀.degree ≤ d) (hH₁ : H₁.degree ≤ d)
    (hne : persistentPair α₀ β₀ P₀ H₀ L₀ ≠ persistentPair α₁ β₁ P₁ H₁ L₁) :
    #(affinePersistenceSet domain f g α₀ β₀ P₀ H₀ L₀ ∩
      affinePersistenceSet domain f g α₁ β₁ P₁ H₁ L₁) ≤
      d + 1 := by
  set s := affinePersistenceSet domain f g α₀ β₀ P₀ H₀ L₀ ∩
      affinePersistenceSet domain f g α₁ β₁ P₁ H₁ L₁
  have hmem : ∀ i ∈ s, (P₀.eval (domain i) = f i + (α₀ + β₀ * domain i) * g i ∧
      H₀.eval (domain i) = L₀.eval (domain i) * g i) ∧
      (P₁.eval (domain i) = f i + (α₁ + β₁ * domain i) * g i ∧
      H₁.eval (domain i) = L₁.eval (domain i) * g i) := by
    intro i hi
    simp only [s, mem_inter, mem_affinePersistenceSet] at hi
    exact ⟨⟨hi.1.1, hi.1.2.2⟩, ⟨hi.2.1, hi.2.2.2⟩⟩
  have hinj : Set.InjOn domain (s : Set ι) := domain.injective.injOn
  have hL₀' : algebraMap F[X] (RatFunc F) L₀ ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hL₀
  have hL₁' : algebraMap F[X] (RatFunc F) L₁ ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hL₁
  have nP₀ := natDegree_le_of_degree_le hP₀
  have nP₁ := natDegree_le_of_degree_le hP₁
  have nH₀ := natDegree_le_of_degree_le hH₀
  have nH₁ := natDegree_le_of_degree_le hH₁
  have nL₀ : L₀.natDegree ≤ 1 := natDegree_le_of_degree_le hL₀d
  have nL₁ : L₁.natDegree ≤ 1 := natDegree_le_of_degree_le hL₁d
  have nA₀ : (affineMultiplier α₀ β₀).natDegree ≤ 1 :=
    natDegree_le_of_degree_le (degree_affineMultiplier_le α₀ β₀)
  have nA₁ : (affineMultiplier α₁ β₁).natDegree ≤ 1 :=
    natDegree_le_of_degree_le (degree_affineMultiplier_le α₁ β₁)
  by_cases hG : algebraMap F[X] (RatFunc F) H₀ / algebraMap F[X] (RatFunc F) L₀ =
      algebraMap F[X] (RatFunc F) H₁ / algebraMap F[X] (RatFunc F) L₁
  · -- Equal second components: the first components differ.
    set R := (P₀ - P₁) * L₀ - (affineMultiplier α₀ β₀ - affineMultiplier α₁ β₁) * H₀
    have hR : R ≠ 0 := by
      intro hR
      refine hne (Prod.ext ?_ hG)
      have hR' := congrArg (algebraMap F[X] (RatFunc F)) hR
      simp only [R, map_sub, map_mul, map_zero] at hR'
      simp only [persistentPair, ← hG]
      field_simp
      linear_combination hR'
    refine (card_le_natDegree_of_injOn_of_eval_eq_zero hR hinj fun i hi ↦ ?_).trans ?_
    · obtain ⟨⟨h0, h0'⟩, ⟨h1, -⟩⟩ := hmem i hi
      simp only [R, eval_sub, eval_mul, eval_affineMultiplier, h0, h1, h0']
      ring
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_mul_le).trans (by have := natDegree_sub_le P₀ P₁; omega)
      · exact (natDegree_mul_le).trans (by
          have := natDegree_sub_le (affineMultiplier α₀ β₀) (affineMultiplier α₁ β₁); omega)
  · -- Distinct second components.
    set R := H₀ * L₁ - H₁ * L₀
    have hR : R ≠ 0 := by
      intro hR
      refine hG ?_
      have hR' := congrArg (algebraMap F[X] (RatFunc F)) hR
      simp only [R, map_sub, map_mul, map_zero] at hR'
      rw [div_eq_div_iff hL₀' hL₁']
      linear_combination hR'
    refine (card_le_natDegree_of_injOn_of_eval_eq_zero hR hinj fun i hi ↦ ?_).trans ?_
    · obtain ⟨⟨-, h0⟩, ⟨-, h1⟩⟩ := hmem i hi
      simp only [R, eval_sub, eval_mul, h0, h1]
      ring
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_mul_le).trans (by omega)
      · exact (natDegree_mul_le).trans (by omega)

open Classical in
/-- `[CWYZ26]` Lemma 4.5 with the floored Johnson factor: for challenges from a finite type `K`
through `φ : K ↪ E`, with `n = |ι|`, `q = |K|` and `n (d + 1) < B²`, at most
`⌊n (B - d - 1) / (B² - n (d + 1))⌋ · max q (n choose 2)` challenges have a persistent exceptional
candidate at agreement loss one. The proof is ArkLib's
`ReedSolomon.card_isAffineExceptional_persistent_map_le` with the label count kept in `ℕ`. -/
theorem card_isAffineExceptional_persistent_map_le_floor {K E : Type*} [Fintype K] [Field E]
    [DecidableEq E] (domain : ι ↪ E) (f g : ι → E) (φ : K ↪ E) {d A B : ℕ}
    (hJ : Fintype.card ι * (d + 1) < B * B) :
    #{c : K × K | ∃ P, IsAffineExceptional domain f g d A 1 (φ c.1) (φ c.2) P ∧
        IsAffinePersistent domain f g d B (φ c.1) (φ c.2) P} ≤
      Fintype.card ι * (B - (d + 1)) / (B * B - Fintype.card ι * (d + 1)) *
        max (Fintype.card K) ((Fintype.card ι).choose 2) := by
  set C : Finset (K × K) := {c : K × K | ∃ P,
    IsAffineExceptional domain f g d A 1 (φ c.1) (φ c.2) P ∧
      IsAffinePersistent domain f g d B (φ c.1) (φ c.2) P}
  set M := max (Fintype.card K) ((Fintype.card ι).choose 2)
  have hdata : ∀ c : K × K, ∃ P H L : E[X], c ∈ C →
      IsAffineExceptional domain f g d A 1 (φ c.1) (φ c.2) P ∧ L ≠ 0 ∧ L.degree ≤ 1 ∧
        H.degree ≤ d ∧ B ≤ #(affinePersistenceSet domain f g (φ c.1) (φ c.2) P H L) := by
    intro c
    by_cases hc : c ∈ C
    · obtain ⟨P, hex, H, L, hL, hLd, hH, hB⟩ := (mem_filter.mp hc).2
      exact ⟨P, H, L, fun _ ↦ ⟨hex, hL, hLd, hH, hB⟩⟩
    · exact ⟨0, 0, 0, fun h ↦ absurd h hc⟩
  choose P H L hdata using hdata
  set π : K × K → RatFunc E × RatFunc E := fun c ↦
    persistentPair (φ c.1) (φ c.2) (P c) (H c) (L c)
  exact card_le_mul_div_of_fiber_card_le_of_inter_card_le C π
    (fun c ↦ affinePersistenceSet domain f g (φ c.1) (φ c.2) (P c) (H c) (L c)) (M := M) hJ
    (fun c hc ↦ (hdata c hc).2.2.2.2) (fun c hc c' hc' hne ↦
      card_inter_affinePersistenceSet_le (hdata c hc).1.1 (hdata c' hc').1.1 (hdata c hc).2.1
        (hdata c' hc').2.1 (hdata c hc).2.2.1 (hdata c' hc').2.2.1 (hdata c hc).2.2.2.1
        (hdata c' hc').2.2.2.1 hne) fun c hc ↦ by
    -- Each rational pair accounts for at most `M` challenges.
    refine (card_le_card fun c' hc' ↦ ?_).trans
      (card_isAffineExceptional_ratFunc_map_le domain f g φ (d := d) (A := A) (π c).1 (π c).2)
    rw [mem_filter] at hc' ⊢
    refine ⟨mem_univ _, P c', ?_, (hdata c' hc'.1).1⟩
    rw [← hc'.2]
    simp only [π, persistentPair]
    ring

/-- **`[CWYZ26]` Theorem 4.10 with the floored Johnson factor**, at natural thresholds.

Let `φ : K ↪ E` map a finite type of challenges into a finite field, `n = |ι|`, `q = |K|`, and
`1 ≤ d`, `d + 1 ≤ B < A ≤ n`, `n (d + 1) < B²`. If the interpolation budgets `(m, D, M)` meet
ArkLib's surplus condition `n ∑_{s < m} (m - s)(D + 1 - s) < ∑_{j ≤ M} (mA - D - dj)(D + 1 - j)`,
then a set of at most `⌊n (B - d - 1) / (B² - n (d + 1))⌋ · max q (n choose 2) +
D² + 4 d² M² D³ (n / (A - B))²` challenges contains every challenge that has an exceptional
candidate at threshold `A` and agreement loss one. ArkLib's
`exists_affineExceptional_finset_card_map_le_of_interpolation` is the same statement with the real
Johnson factor and `A`, `B` given by `η`; the proof is ArkLib's, with the floored persistent
count. -/
theorem exists_affineExceptional_finset_card_map_le_floor {K E : Type*} [Fintype K] [Field E]
    [Finite E] [DecidableEq E] (domain : ι ↪ E) (f g : ι → E) (φ : K ↪ E) {d A B m D M : ℕ}
    (hd : 1 ≤ d) (hdB : d + 1 ≤ B) (hBA : B < A) (hAn : A ≤ Fintype.card ι)
    (hJ : Fintype.card ι * (d + 1) < B * B)
    (hsurplus : Fintype.card ι * (constraintSupport m (D + 1)).card <
      (monomialSupport d (m * A - D) (M + 1) (D + 1)).card) :
    ∃ Ex : Finset (K × K), (#Ex : ℝ) ≤
        ((Fintype.card ι * (B - (d + 1)) / (B * B - Fintype.card ι * (d + 1)) *
          max (Fintype.card K) ((Fintype.card ι).choose 2) : ℕ) : ℝ) +
        (D ^ 2 + 4 * d ^ 2 * M ^ 2 * D ^ 3 * ((Fintype.card ι : ℝ) / (A - B : ℕ)) ^ 2) ∧
      ∀ c ∉ Ex, ∀ P, ¬ IsAffineExceptional domain f g d A 1 (φ c.1) (φ c.2) P := by
  classical
  obtain ⟨Q, hQ, -⟩ := exists_isAffineInterpolant domain f g hsurplus
  -- The nonpersistent challenges are counted in `E²`; their preimage in `K²` is no larger.
  obtain ⟨Ex₀, hcard, hgood⟩ := exists_finset_card_le_forall_isAffinePersistent_of_interpolant
    domain f g hQ hd (by omega) hBA hAn
  set Ex₁ : Finset (K × K) := {c | (φ c.1, φ c.2) ∈ Ex₀}
  have h₁ : (#Ex₁ : ℝ) ≤ #Ex₀ := by
    refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun c ↦ (φ c.1, φ c.2))
      (fun c hc ↦ (Finset.mem_filter.mp hc).2) fun c _ c' _ h ↦ ?_)
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (φ.injective h.1) (φ.injective h.2)
  -- The persistent challenges are counted directly in `K²`, with the floor.
  set Pset : Finset (K × K) := {c | ∃ P, IsAffineExceptional domain f g d A 1 (φ c.1) (φ c.2) P ∧
    IsAffinePersistent domain f g d B (φ c.1) (φ c.2) P}
  have hpers : (#Pset : ℝ) ≤
      ((Fintype.card ι * (B - (d + 1)) / (B * B - Fintype.card ι * (d + 1)) *
        max (Fintype.card K) ((Fintype.card ι).choose 2) : ℕ) : ℝ) := by
    exact_mod_cast card_isAffineExceptional_persistent_map_le_floor domain f g φ (A := A) hJ
  refine ⟨Pset ∪ Ex₁, ?_, fun c hc P hP ↦ ?_⟩
  · calc (#(Pset ∪ Ex₁) : ℝ) ≤ #Pset + #Ex₁ := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ _ := by linarith
  · have hc₁ : (φ c.1, φ c.2) ∉ Ex₀ := fun h ↦
      hc (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    exact hc (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, P, hP, hgood _ hc₁ P hP⟩))

end DsigProximity
