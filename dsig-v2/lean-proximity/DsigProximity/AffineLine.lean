module

public import CslibFrontier.Foundations.Data.Code.ProximityGap.Johnson

/-!
# The affine combiner from the scalar Johnson-regime correlated-agreement theorem

The opening folds two words `f, g` on a domain `dom` into `f + (α + β x) g`. For a fixed `β` this is
the line `u₀ + α u₁` with `u₀ = f + β x g` and `u₁ = g`, so cslib-frontier's
`Cslib.Code.exists_correlatedAgreement_line_johnson` (`[BCIKS20]` Theorem 5.1, Johnson regime, over
any field of any characteristic and any injective domain, with explicit Guruswami–Sudan parameters
`(m, D)` and exceptional count `johnsonCurveBound`) applies to it.

What it gives (`affineCA_of_many_alpha`, `card_close_pairs_le`): if more than
`J = johnsonCurveBound n m (k - 1) D 1 n` coefficients `α` put `f + (α + β x) g` within distance
`e` of `RS[k]` (degree `< k`) for one `β`, then `f` and `g` agree on a common set of `n - e`
points with polynomials of degree `< k + 1` and `< k`. Contrapositively, for a pair without such a
common explanation, at most `q J` of the `q^2` coefficient pairs `(α, β)` are close.

How this differs from `[CWYZ26]` Theorem 4.10, which `CWYZ26_AffineBaseFoldSound` assumes:
* it is correlated agreement, not mutual correlated agreement: the explaining set is some set of
  `n - e` points, not the agreement set of the particular close polynomial;
* the witness of `f` has degree `< k + 1` where Theorem 4.10's has degree `< k` (`≤ d`), and the
  witness of `g` degree `< k` where Theorem 4.10's has degree `< k - 1`;
* the error is `J / q` with `J = O(n^2 m^6 / ρ)`, where Theorem 4.10 has `l_B / q + O(n^2) / q^2`.
-/

@[expose] public section

open Polynomial Finset Cslib.Code

namespace DsigProximity

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] [DecidableEq ι]

/-- The affine combination `x ↦ f(x) + (α + β x) g(x)` on the domain `dom`. -/
def affineWord (dom : ι → F) (f g : ι → F) (α β : F) : ι → F :=
  fun i => f i + (α + β * dom i) * g i

/-- `f` and `g` agree on a common set of at least `n - e` points with a codeword of `RS[k + 1]`
and one of `RS[k]` respectively. -/
def AffineCA (dom : ι → F) (k e : Nat) (f g : ι → F) : Prop :=
  ∃ D' : Finset ι, Fintype.card ι - e ≤ #D' ∧
    ∃ Fw ∈ reedSolomon dom (k + 1), ∃ G ∈ reedSolomon dom k, ∀ i ∈ D', f i = Fw i ∧ g i = G i

omit [Fintype ι] [DecidableEq ι] in
/-- `x ↦ v₀(x) - β x v₁(x)` is a codeword of `RS[k + 1]` when `v₀, v₁` are codewords of `RS[k]`. -/
theorem sub_mul_mem_reedSolomon {dom : ι → F} {k : Nat} {v₀ v₁ : ι → F}
    (h₀ : v₀ ∈ reedSolomon dom k) (h₁ : v₁ ∈ reedSolomon dom k) (β : F) :
    (fun i => v₀ i - β * dom i * v₁ i) ∈ reedSolomon dom (k + 1) := by
  obtain ⟨p₀, hp₀, rfl⟩ := mem_reedSolomon.mp h₀
  obtain ⟨p₁, hp₁, rfl⟩ := mem_reedSolomon.mp h₁
  refine mem_reedSolomon.mpr ⟨p₀ - C β * X * p₁, ?_, ?_⟩
  · have h1 : (C β * X * p₁).degree < ((k + 1 : Nat) : WithBot Nat) := by
      by_cases hz : p₁ = 0
      · simp [hz]
      · have hnat : p₁.natDegree < k := by
          rw [degree_eq_natDegree hz] at hp₁; exact_mod_cast hp₁
        have hCX : (C β * X).natDegree ≤ 1 := (natDegree_C_mul_le β X).trans natDegree_X_le
        have hlt : (C β * X * p₁).natDegree < k + 1 :=
          lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add_right hCX _)) (by omega)
        exact degree_le_natDegree.trans_lt (by exact_mod_cast hlt)
    have h0 : p₀.degree < ((k + 1 : Nat) : WithBot Nat) :=
      hp₀.trans_le (by exact_mod_cast Nat.le_succ k)
    exact (degree_sub_le _ _).trans_lt (max_lt h0 h1)
  · funext i
    simp only [eval_sub, eval_mul, eval_C, eval_X]

omit [DecidableEq ι] in
/-- **Correlated agreement for one `β`.** Under the explicit Guruswami–Sudan conditions of
`Cslib.Code.exists_correlatedAgreement_line_johnson`, if more than
`johnsonCurveBound n m (k - 1) D 1 n` coefficients `α` put `f + (α + β x) g` within distance `e`
of `RS[k]`, then `AffineCA dom k e f g`. -/
theorem affineCA_of_many_alpha {dom : ι → F} (hdom : Function.Injective dom) {k e m D : Nat}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hk_le : k ≤ Fintype.card ι - e)
    (hinterp : Fintype.card ι * (m * (m + 1) / 2) < #(Sudan.monomials (k - 1) D))
    (hroot : D < m * (Fintype.card ι - e)) (f g : ι → F) (β : F) (T : Finset F)
    (hT : ProximityGap.johnsonCurveBound (Fintype.card ι) m (k - 1) D 1 (Fintype.card ι) < #T)
    (hclose : ∀ α ∈ T, ∃ c ∈ reedSolomon dom k, hammingDist (affineWord dom f g α β) c ≤ e) :
    AffineCA dom k e f g := by
  have hline : ∀ α ∈ T, ∃ c ∈ reedSolomon dom k,
      hammingDist ((fun i => f i + β * dom i * g i) + α • g) c ≤ e := by
    intro α hα
    obtain ⟨c, hc, hd⟩ := hclose α hα
    refine ⟨c, hc, le_of_eq_of_le ?_ hd⟩
    congr 1
    funext i
    simp only [affineWord, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨D', hD', v₀, hv₀, v₁, hv₁, hagree⟩ :=
    exists_correlatedAgreement_line_johnson hdom hk hm hk_le hinterp hroot _ g T hT hline
  refine ⟨D', hD', _, sub_mul_mem_reedSolomon hv₀ hv₁ β, v₁, hv₁, fun i hi => ?_⟩
  obtain ⟨h0, h1⟩ := hagree i hi
  refine ⟨?_, h1⟩
  rw [← h1]
  linear_combination h0

open Classical in
/-- **The affine combiner's close coefficient pairs.** For words `f, g` without a common
explanation `AffineCA dom k e f g`, at most `q · johnsonCurveBound n m (k - 1) D 1 n` of the `q^2`
pairs `(α, β)` put `f + (α + β x) g` within distance `e` of `RS[k]`. -/
theorem card_close_pairs_le [Fintype F] {dom : ι → F} (hdom : Function.Injective dom)
    {k e m D : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) (hk_le : k ≤ Fintype.card ι - e)
    (hinterp : Fintype.card ι * (m * (m + 1) / 2) < #(Sudan.monomials (k - 1) D))
    (hroot : D < m * (Fintype.card ι - e)) (f g : ι → F) (hno : ¬ AffineCA dom k e f g) :
    #(univ.filter fun p : F × F =>
        ∃ c ∈ reedSolomon dom k, hammingDist (affineWord dom f g p.1 p.2) c ≤ e) ≤
      Fintype.card F *
        ProximityGap.johnsonCurveBound (Fintype.card ι) m (k - 1) D 1 (Fintype.card ι) := by
  classical
  set J := ProximityGap.johnsonCurveBound (Fintype.card ι) m (k - 1) D 1 (Fintype.card ι)
  let close : F → F → Prop := fun α β =>
    ∃ c ∈ reedSolomon dom k, hammingDist (affineWord dom f g α β) c ≤ e
  have hβ : ∀ β : F, #(univ.filter fun α => close α β) ≤ J := by
    intro β
    by_contra hlt
    exact hno (affineCA_of_many_alpha hdom hk hm hk_le hinterp hroot f g β
      (univ.filter fun α => close α β) (Nat.lt_of_not_le hlt) fun α hα => (mem_filter.mp hα).2)
  have hsub : (univ.filter fun p : F × F => close p.1 p.2) ⊆
      univ.biUnion fun β => (univ.filter fun α => close α β).image fun α => (α, β) := by
    intro p hp
    refine mem_biUnion.mpr ⟨p.2, mem_univ _, mem_image.mpr ⟨p.1, ?_, rfl⟩⟩
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
  calc #(univ.filter fun p : F × F => close p.1 p.2)
      ≤ #(univ.biUnion fun β => (univ.filter fun α => close α β).image fun α => (α, β)) :=
        card_le_card hsub
    _ ≤ ∑ β : F, #((univ.filter fun α => close α β).image fun α => (α, β)) := card_biUnion_le
    _ ≤ ∑ _β : F, J := sum_le_sum fun β _ => card_image_le.trans (hβ β)
    _ = Fintype.card F * J := by rw [sum_const, card_univ, smul_eq_mul]

end DsigProximity
