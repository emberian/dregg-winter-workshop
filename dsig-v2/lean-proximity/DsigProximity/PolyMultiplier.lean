/-
SPDX-License-Identifier: AGPL-3.0-or-later
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators

/-!
# The polynomial-multiplier test for Reed–Solomon rows

Rows `w₁, …, wₘ : ι → F` sit on distinct points `dom : ι → F` of a finite field `F` with `q`
elements. The verifier draws multipliers `B₁, …, Bₘ` of degree at most `s`, uniformly (`m (s + 1)`
coefficients, `Chal`), and the prover answers with one polynomial `p` of degree below `k + s`
(`Resp`). Column `j` passes when `p(xⱼ) = Σᵢ Bᵢ(xⱼ) wᵢ(j)`. An honest row is a polynomial of degree
below `k`, so the honest answer passes everywhere. Scalar multipliers are the case `s = 0`.

For a set `T` of columns, the challenges that admit an answer passing all of `T` form a subspace
`K T` of the challenge space (`mem_K`), so a uniform challenge lies in it with probability
`q ^ (-defect T)`, where `defect T` is the codimension (`card_filter_mem_K`). The theorems:

* `exists_denominator`: if `defect T ≤ s`, then every fixed combination `v = Σᵢ rᵢ wᵢ` of the rows,
  each row in particular, satisfies `D v = P` on `T` with `D ≠ 0`, `deg D ≤ defect T` and
  `deg P < k + s`: on `T` it is the fraction `P / D` (at the roots of `D` in `T`, `P` vanishes and
  `v` is unconstrained, which is how a codeword with at most `deg D` errors appears).
  `exists_common_denominator` takes the product of the rows' denominators (degree `≤ m · defect`).
  `fraction_unique` says two such explanations on `k + 2s` columns are the same fraction.
* `exists_subset_card_eq_defect`: inside any set of at least `c ≥ k + s` columns sits one of exactly
  `c` columns whose defect is at least `min (defect T) (c - (k + s))`.
* `card_bad_le` (the gap): for `c ≥ k + 2s + 1`, at most `C(n, c) · q ^ (m(s+1) - (s+1))`
  challenges admit an answer that passes `c` or more columns on which the defect exceeds `s`.
  Every other answer passing `c` or more columns certifies, through `exists_denominator`, that on
  its own agreement set the rows are fractions with denominators of degree at most `s`.
* `card_accept_not_fraction_le` (with `t` uniform queries after the answer): for any prover
  strategy `π`, the pairs (challenge, queries) that pass every query while the answer's agreement
  set is not a set of at least `c` columns with defect at most `s` number at most
  `C(n, c) q^(m(s+1)-(s+1)) n^t + q^(m(s+1)) (c - 1)^t`; that is, probability at most
  `C(n, c) / q^(s+1) + ((c - 1)/n)^t`. `error_le_of_budget` turns two budget inequalities into
  `2^-λ`, and the `rows` section checks them at concrete sizes.

Sharpness:
* `mem_K_of_card_le`: any challenge has an answer passing any `k + s` chosen columns, for any rows.
* `defect_le_card_sub` and `fraction_of_card_le`: every row of every word is such a fraction on every
  set of at most `k + 2s` columns, so the fraction conclusion carries information only from
  `k + 2s + 1` columns on, the threshold of `card_bad_le`.
* `pole_card_K` and `pole_agree_le`: the single row `x ↦ 1 / (x - α)` with `α` off the domain
  agrees with every polynomial of degree below `k + s` on at most `k + s` columns, yet passes all
  `n` columns with probability exactly `1 / q`. The conclusion "fraction" cannot be replaced by
  "close to a codeword" at any error below `1 / q`.

The query term is where the test pays: an answer has to agree with `c ≈ k + 2s` columns where the
Johnson-regime analysis of scalar combinations needs `√(k n)`, so each query is worth
`log₂ (n / (c - 1))` bits rather than `log₂ √(n / k)`.
-/

@[expose] public section

open Polynomial Finset

namespace DsigProximity.PolyMultiplier

variable {F : Type*} [Field F]

/-! ### Polynomials from coefficient vectors -/

/-- The polynomial with coefficient vector `a`. -/
noncomputable def toPoly {n : ℕ} (a : Fin n → F) : F[X] := ∑ l : Fin n, C (a l) * X ^ (l : ℕ)

theorem coeff_toPoly {n : ℕ} (a : Fin n → F) (j : ℕ) :
    (toPoly a).coeff j = if h : j < n then a ⟨j, h⟩ else 0 := by
  simp only [toPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro l _ hl
      have : j ≠ (l : ℕ) := fun hj => hl (Fin.ext hj.symm)
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro l _
    have : j ≠ (l : ℕ) := fun hj => h (hj ▸ l.isLt)
    simp [this]

theorem eval_toPoly {n : ℕ} (a : Fin n → F) (x : F) :
    (toPoly a).eval x = ∑ l : Fin n, a l * x ^ (l : ℕ) := by
  simp [toPoly, eval_finsetSum]

theorem degree_toPoly_lt {n : ℕ} (a : Fin n → F) : (toPoly a).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_toPoly, dite_eq_right_iff.mpr (fun h => absurd h (by omega))]

theorem natDegree_lt_of_degree_lt {p : F[X]} {n : ℕ} (hn : 0 < n) (h : p.degree < n) :
    p.natDegree < n := by
  by_cases hp : p = 0
  · simp [hp, hn]
  · exact (natDegree_lt_iff_degree_lt hp).mpr h

theorem natDegree_toPoly_lt {n : ℕ} (a : Fin n → F) (hn : 0 < n) : (toPoly a).natDegree < n :=
  natDegree_lt_of_degree_lt hn (degree_toPoly_lt a)

theorem toPoly_add {n : ℕ} (a b : Fin n → F) : toPoly (a + b) = toPoly a + toPoly b := by
  simp [toPoly, Finset.sum_add_distrib, add_mul]

theorem toPoly_sub {n : ℕ} (a b : Fin n → F) : toPoly (a - b) = toPoly a - toPoly b := by
  simp [toPoly, Finset.sum_sub_distrib, sub_mul]

theorem toPoly_smul {n : ℕ} (c : F) (a : Fin n → F) : toPoly (c • a) = C c * toPoly a := by
  simp [toPoly, Finset.mul_sum, mul_assoc]

theorem toPoly_zero {n : ℕ} : toPoly (0 : Fin n → F) = 0 := by simp [toPoly]

theorem toPoly_eq_zero_iff {n : ℕ} (a : Fin n → F) : toPoly a = 0 ↔ a = 0 := by
  constructor
  · intro h
    funext l
    have := congrArg (fun p => p.coeff (l : ℕ)) h
    simpa [coeff_toPoly, l.isLt] using this
  · rintro rfl; exact toPoly_zero

/-- The first `n` coefficients of `p`. -/
noncomputable def ofPoly (p : F[X]) (n : ℕ) : Fin n → F := fun l => p.coeff l

theorem toPoly_ofPoly {p : F[X]} {n : ℕ} (h : p.degree < n) : toPoly (ofPoly p n) = p := by
  ext j
  rw [coeff_toPoly]
  split_ifs with hj
  · rfl
  · symm
    apply coeff_eq_zero_of_degree_lt
    exact lt_of_lt_of_le h (by exact_mod_cast (not_lt.mp hj))

/-! ### The test -/

/-- A challenge: `m` multipliers of degree at most `s`, as coefficient vectors. -/
abbrev Chal (F : Type*) (m s : ℕ) := Fin m → Fin (s + 1) → F

/-- An answer: a polynomial of degree below `k + s`, as a coefficient vector. -/
abbrev Resp (F : Type*) (k s : ℕ) := Fin (k + s) → F

variable {ι : Type*}

/-- The challenged word at column `j`: `Σᵢ Bᵢ(xⱼ) wᵢ(j)`. -/
noncomputable def comb {m s : ℕ} (dom : ι → F) (w : Fin m → ι → F) (b : Chal F m s) (j : ι) : F :=
  ∑ i, (toPoly (b i)).eval (dom j) * w i j

theorem comb_add {m s : ℕ} (dom : ι → F) (w : Fin m → ι → F) (b b' : Chal F m s) (j : ι) :
    comb dom w (b + b') j = comb dom w b j + comb dom w b' j := by
  simp only [comb, Pi.add_apply, toPoly_add, eval_add, add_mul, Finset.sum_add_distrib]

theorem comb_smul {m s : ℕ} (dom : ι → F) (w : Fin m → ι → F) (c : F) (b : Chal F m s) (j : ι) :
    comb dom w (c • b) j = c * comb dom w b j := by
  simp only [comb, Pi.smul_apply, toPoly_smul, eval_mul, eval_C, Finset.mul_sum, mul_assoc]

variable [DecidableEq F] [Fintype ι] [DecidableEq ι]

/-- The columns on which the answer `a` passes the challenge `b`. -/
noncomputable def agree {m k s : ℕ} (dom : ι → F) (w : Fin m → ι → F) (b : Chal F m s)
    (a : Resp F k s) : Finset ι :=
  univ.filter (fun j => (toPoly a).eval (dom j) = comb dom w b j)

/-- The residual of a (challenge, answer) pair on the columns of `T`; its kernel is the set of pairs
that pass all of `T`. -/
noncomputable def resid {m : ℕ} (dom : ι → F) (w : Fin m → ι → F) (k s : ℕ) (T : Finset ι) :
    (Chal F m s × Resp F k s) →ₗ[F] (T → F) where
  toFun x := fun j => (toPoly x.2).eval (dom j) - comb dom w x.1 j
  map_add' x y := by
    funext j
    simp only [Prod.fst_add, Prod.snd_add, toPoly_add, eval_add, comb_add, Pi.add_apply]
    ring
  map_smul' c x := by
    funext j
    simp only [Prod.smul_fst, Prod.smul_snd, toPoly_smul, eval_mul, eval_C, comb_smul,
      RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The challenges that admit an answer passing every column of `T`. -/
noncomputable def K {m : ℕ} (dom : ι → F) (w : Fin m → ι → F) (k s : ℕ) (T : Finset ι) :
    Submodule F (Chal F m s) :=
  (LinearMap.ker (resid dom w k s T)).map (LinearMap.fst F _ _)

variable {m : ℕ} (dom : ι → F) (w : Fin m → ι → F) (k s : ℕ)

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
theorem mem_K {T : Finset ι} {b : Chal F m s} :
    b ∈ K dom w k s T ↔ ∃ a : Resp F k s, ∀ j ∈ T, (toPoly a).eval (dom j) = comb dom w b j := by
  constructor
  · rintro ⟨⟨b', a⟩, hx, rfl⟩
    refine ⟨a, fun j hj => ?_⟩
    have := congrFun (LinearMap.mem_ker.mp hx) ⟨j, hj⟩
    simpa [resid, sub_eq_zero] using this
  · rintro ⟨a, ha⟩
    refine ⟨(b, a), LinearMap.mem_ker.mpr ?_, rfl⟩
    funext j
    simp [resid, ha j j.2]

omit [DecidableEq ι] in
theorem mem_K_agree (b : Chal F m s) (a : Resp F k s) : b ∈ K dom w k s (agree dom w b a) :=
  (mem_K dom w k s).mpr ⟨a, fun _ hj => (mem_filter.mp hj).2⟩

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
theorem K_anti {T T' : Finset ι} (h : T ⊆ T') : K dom w k s T' ≤ K dom w k s T := by
  intro b hb
  obtain ⟨a, ha⟩ := (mem_K dom w k s).mp hb
  exact (mem_K dom w k s).mpr ⟨a, fun j hj => ha j (h hj)⟩

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
theorem finrank_chal : Module.finrank F (Chal F m s) = m * (s + 1) := by
  rw [Module.finrank_pi_fintype]
  simp

/-- The rank defect of `T`: the codimension of `K T`. A uniform challenge admits an answer passing
all of `T` with probability `q ^ (-defect T)` (`card_filter_mem_K`). -/
noncomputable def defect (T : Finset ι) : ℕ :=
  m * (s + 1) - Module.finrank F (K dom w k s T)

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
theorem finrank_K_le (T : Finset ι) : Module.finrank F (K dom w k s T) ≤ m * (s + 1) := by
  have := Submodule.finrank_le (K dom w k s T)
  rwa [finrank_chal] at this

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
theorem finrank_K_add_defect (T : Finset ι) :
    Module.finrank F (K dom w k s T) + defect dom w k s T = m * (s + 1) := by
  have := finrank_K_le dom w k s T
  unfold defect
  omega

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
theorem defect_mono {T T' : Finset ι} (h : T ⊆ T') : defect dom w k s T ≤ defect dom w k s T' := by
  have := Submodule.finrank_mono (K_anti dom w k s h)
  have h1 := finrank_K_add_defect dom w k s T
  have h2 := finrank_K_add_defect dom w k s T'
  omega

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
open Classical in
/-- The number of challenges admitting an answer that passes all of `T` is `q ^ dim K T`. -/
theorem card_filter_mem_K [Fintype F] (T : Finset ι) :
    (univ.filter (fun b : Chal F m s => b ∈ K dom w k s T)).card
      = Fintype.card F ^ Module.finrank F (K dom w k s T) := by
  rw [← Fintype.card_subtype]
  exact Module.card_eq_pow_finrank

/-! ### Answers are unique on `k + s` columns -/

variable {dom}

omit [Fintype ι] [DecidableEq ι] in
theorem resp_unique (hdom : Function.Injective dom) (hk : 0 < k + s) {T : Finset ι}
    (hT : k + s ≤ T.card) {b : Chal F m s} {a a' : Resp F k s}
    (ha : ∀ j ∈ T, (toPoly a).eval (dom j) = comb dom w b j)
    (ha' : ∀ j ∈ T, (toPoly a').eval (dom j) = comb dom w b j) : a = a' := by
  have h0 : toPoly (a - a') = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (T.image dom)
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      rw [toPoly_sub, eval_sub, ha j hj, ha' j hj, sub_self]
    · rw [Finset.card_image_of_injective _ hdom]
      exact lt_of_lt_of_le (natDegree_toPoly_lt _ hk) hT
  exact sub_eq_zero.mp ((toPoly_eq_zero_iff _).mp h0)

omit [Fintype ι] in
/-- If a larger set admits fewer challenges, one more column already cuts them down. -/
theorem exists_insert_lt (hdom : Function.Injective dom) (hk : 0 < k + s) {T T' : Finset ι}
    (hc : k + s ≤ T'.card) (hlt : K dom w k s T < K dom w k s T') :
    ∃ j ∈ T, j ∉ T' ∧ K dom w k s (insert j T') < K dom w k s T' := by
  obtain ⟨b, hb', hb⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨a, ha⟩ := (mem_K dom w k s).mp hb'
  have : ∃ j ∈ T, (toPoly a).eval (dom j) ≠ comb dom w b j := by
    by_contra hcon
    push Not at hcon
    exact hb ((mem_K dom w k s).mpr ⟨a, hcon⟩)
  obtain ⟨j, hjT, hj⟩ := this
  have hjT' : j ∉ T' := fun h => hj (ha j h)
  refine ⟨j, hjT, hjT', lt_of_le_of_ne (K_anti dom w k s (subset_insert _ _)) ?_⟩
  intro heq
  have hb'' : b ∈ K dom w k s (insert j T') := heq ▸ hb'
  obtain ⟨a', ha'⟩ := (mem_K dom w k s).mp hb''
  have : a' = a :=
    resp_unique w k s hdom hk hc (fun j' hj' => ha' j' (mem_insert_of_mem hj')) ha
  exact hj (this ▸ ha' j (mem_insert_self _ _))

omit [Fintype ι] in
/-- Inside any `T` of at least `c ≥ k + s` columns there is a set of exactly `c` columns whose
defect is at least `min (defect T) (c - (k + s))`. -/
theorem exists_subset_card_eq_defect (hdom : Function.Injective dom) (hk : 0 < k + s)
    {T : Finset ι} {c : ℕ} (hkc : k + s ≤ c) (hcT : c ≤ T.card) :
    ∃ T' ⊆ T, T'.card = c ∧ min (defect dom w k s T) (c - (k + s)) ≤ defect dom w k s T' := by
  have key : ∀ r, r ≤ min (defect dom w k s T) (c - (k + s)) →
      ∃ T' ⊆ T, T'.card = k + s + r ∧ r ≤ defect dom w k s T' := by
    intro r
    induction r with
    | zero =>
      intro _
      obtain ⟨T', h1, h2⟩ := Finset.exists_subset_card_eq (le_trans hkc hcT)
      exact ⟨T', h1, by simpa using h2, Nat.zero_le _⟩
    | succ r ih =>
      intro hr
      have hr' : r ≤ min (defect dom w k s T) (c - (k + s)) := by omega
      obtain ⟨T', hT', hcard, hdef⟩ := ih hr'
      have hmin1 : r + 1 ≤ defect dom w k s T := le_trans hr (min_le_left _ _)
      have hmin2 : r + 1 ≤ c - (k + s) := le_trans hr (min_le_right _ _)
      by_cases hd : r + 1 ≤ defect dom w k s T'
      · obtain ⟨j, hjT, hjT'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T') (t := T)
          (by omega)
        refine ⟨insert j T', insert_subset hjT hT', ?_, ?_⟩
        · rw [card_insert_of_notMem hjT']; omega
        · exact le_trans hd (defect_mono dom w k s (subset_insert _ _))
      · have hdT' : defect dom w k s T' = r := by omega
        have hlt : K dom w k s T < K dom w k s T' := by
          refine lt_of_le_of_ne (K_anti dom w k s hT') ?_
          intro heq
          have : defect dom w k s T = defect dom w k s T' := by unfold defect; rw [heq]
          omega
        obtain ⟨j, hjT, hjT', hlt'⟩ :=
          exists_insert_lt w k s hdom hk (T := T) (T' := T') (by omega) hlt
        refine ⟨insert j T', insert_subset hjT hT', ?_, ?_⟩
        · rw [card_insert_of_notMem hjT']; omega
        · have h1 := Submodule.finrank_lt_finrank_of_lt hlt'
          have h2 := finrank_K_add_defect dom w k s T'
          have h3 := finrank_K_add_defect dom w k s (insert j T')
          omega
  obtain ⟨T', hT', hcard, hdef⟩ := key _ le_rfl
  obtain ⟨U, hTU, hUT, hUc⟩ := Finset.exists_subsuperset_card_eq hT'
    (by rw [hcard]; have := min_le_right (defect dom w k s T) (c - (k + s)); omega) hcT
  exact ⟨U, hUT, hUc, le_trans hdef (defect_mono dom w k s hTU)⟩

/-! ### Small defect: every fixed combination of the rows is a fraction -/

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
theorem finrank_comap_ge {V W : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] (f : V →ₗ[F] W) (p : Submodule F W) :
    Module.finrank F V ≤ Module.finrank F (p.comap f) + (Module.finrank F W - Module.finrank F p) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (p.mkQ ∘ₗ f)
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at h1
  have h2 : Module.finrank F (LinearMap.range (p.mkQ ∘ₗ f)) ≤ Module.finrank F (W ⧸ p) :=
    Submodule.finrank_le _
  have h3 := Submodule.finrank_quotient_add_finrank p
  omega

/-- Multipliers `rᵢ D(X)` with `D` of degree at most `e`, as a linear map from the coefficients of
`D`. -/
noncomputable def lift (r : Fin m → F) {e : ℕ} : (Fin (e + 1) → F) →ₗ[F] Chal F m s where
  toFun d := fun i a => r i * (if h : (a : ℕ) < e + 1 then d ⟨a, h⟩ else 0)
  map_add' d d' := by
    funext i a
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c d := by
    funext i a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

omit [DecidableEq F] in
theorem toPoly_lift (r : Fin m → F) {e : ℕ} (he : e ≤ s) (d : Fin (e + 1) → F) (i : Fin m) :
    toPoly ((lift s r d) i) = C (r i) * toPoly d := by
  ext j
  rw [coeff_toPoly, coeff_C_mul, coeff_toPoly]
  by_cases hj : j < e + 1
  · have hj' : j < s + 1 := by omega
    have hje : j ≤ e := by omega
    simp [lift, hj, hj', hje]
  · have hje : ¬ j ≤ e := by omega
    by_cases hj' : j < s + 1
    · simp [lift, hj, hj', hje]
    · simp [hj, hj']

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
theorem comb_lift (r : Fin m → F) {e : ℕ} (he : e ≤ s) (d : Fin (e + 1) → F) (j : ι) :
    comb dom w (lift s r d) j = (toPoly d).eval (dom j) * ∑ i, r i * w i j := by
  simp only [comb, toPoly_lift s r he, eval_mul, eval_C, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
/-- **Fractions.** If the defect of `T` is at most `s`, every fixed combination `Σᵢ rᵢ wᵢ` of the
rows satisfies `D · v = P` on `T` with `D ≠ 0` of degree at most `defect T` and `P` of degree below
`k + s`. -/
theorem exists_denominator (r : Fin m → F) {T : Finset ι} (hd : defect dom w k s T ≤ s) :
    ∃ D : F[X], D ≠ 0 ∧ D.natDegree ≤ defect dom w k s T ∧ ∃ P : F[X], P.degree < (k + s : ℕ) ∧
      ∀ j ∈ T, D.eval (dom j) * ∑ i, r i * w i j = P.eval (dom j) := by
  set e := defect dom w k s T with he
  have h := finrank_comap_ge (lift s r (e := e)) (K dom w k s T)
  rw [Module.finrank_fin_fun, finrank_chal] at h
  have hK := finrank_K_add_defect dom w k s T
  have hpos : Module.finrank F ((K dom w k s T).comap (lift s r (e := e))) ≠ 0 := by omega
  have hne : (K dom w k s T).comap (lift s r (e := e)) ≠ ⊥ :=
    fun hb => hpos (by rw [hb]; exact finrank_bot F _)
  obtain ⟨d, hdmem, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨a, ha⟩ := (mem_K dom w k s).mp (Submodule.mem_comap.mp hdmem)
  refine ⟨toPoly d, fun h0 => hd0 ((toPoly_eq_zero_iff d).mp h0), ?_, toPoly a,
    degree_toPoly_lt a, fun j hj => ?_⟩
  · have := natDegree_toPoly_lt d (Nat.succ_pos e)
    omega
  · rw [ha j hj, comb_lift w s r hd]

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
/-- A row as a combination. -/
theorem sum_single_mul (i : Fin m) (j : ι) :
    ∑ i', (if i' = i then (1 : F) else 0) * w i' j = w i j := by
  simp

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
/-- **A common denominator.** If the defect of `T` is at most `s`, the rows have a common
denominator on `T`: `D wᵢ = Pᵢ` on `T` for every row, `D ≠ 0` of degree at most `m · defect T`,
`Pᵢ` of degree at most `(m - 1) · defect T + (k + s - 1)`. -/
theorem exists_common_denominator (hks : 0 < k + s) {T : Finset ι} (hd : defect dom w k s T ≤ s) :
    ∃ D : F[X], D ≠ 0 ∧ D.natDegree ≤ m * defect dom w k s T ∧
      ∃ P : Fin m → F[X], ∀ i, (P i).natDegree ≤ (m - 1) * defect dom w k s T + (k + s - 1) ∧
        ∀ j ∈ T, D.eval (dom j) * w i j = (P i).eval (dom j) := by
  have hrow : ∀ i : Fin m, ∃ D : F[X], D ≠ 0 ∧ D.natDegree ≤ defect dom w k s T ∧
      ∃ P : F[X], P.degree < (k + s : ℕ) ∧ ∀ j ∈ T, D.eval (dom j) * w i j = P.eval (dom j) := by
    intro i
    obtain ⟨D, hD0, hDd, P, hP, hPT⟩ :=
      exists_denominator w k s (fun i' => if i' = i then (1 : F) else 0) hd
    exact ⟨D, hD0, hDd, P, hP, fun j hj => by rw [← hPT j hj, sum_single_mul]⟩
  choose D hD0 hDd P hP hPT using hrow
  refine ⟨∏ i, D i, Finset.prod_ne_zero_iff.mpr (fun i _ => hD0 i), ?_,
    fun i => (∏ l ∈ univ.erase i, D l) * P i, fun i => ⟨?_, fun j hj => ?_⟩⟩
  · calc (∏ i, D i).natDegree ≤ ∑ i, (D i).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _i : Fin m, defect dom w k s T := Finset.sum_le_sum (fun i _ => hDd i)
      _ = m * defect dom w k s T := by simp
  · calc ((∏ l ∈ univ.erase i, D l) * P i).natDegree
        ≤ (∏ l ∈ univ.erase i, D l).natDegree + (P i).natDegree := natDegree_mul_le
      _ ≤ (m - 1) * defect dom w k s T + (k + s - 1) := by
        gcongr
        · calc (∏ l ∈ univ.erase i, D l).natDegree ≤ ∑ l ∈ univ.erase i, (D l).natDegree :=
                natDegree_prod_le _ _
            _ ≤ ∑ _l ∈ univ.erase i, defect dom w k s T := Finset.sum_le_sum (fun l _ => hDd l)
            _ = (m - 1) * defect dom w k s T := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ i), card_univ,
                Fintype.card_fin, smul_eq_mul]
        · have := natDegree_lt_of_degree_lt hks (hP i)
          omega
  · rw [← Finset.mul_prod_erase univ D (mem_univ i), eval_mul, eval_mul, eval_prod,
      ← hPT i j hj]
    ring

omit [Fintype ι] [DecidableEq ι] in
/-- **The fraction is unique.** Two explanations `D v = P`, `D' v = P'` of one word on at least
`k + 2s` columns, denominators of degree at most `s` and numerators of degree below `k + s`, are
the same fraction: `D' P = D P'`. -/
theorem fraction_unique (hdom : Function.Injective dom) (hk : 0 < k) {T : Finset ι}
    (hT : k + 2 * s ≤ T.card) {v : ι → F} {D D' P P' : F[X]}
    (hD : D.natDegree ≤ s) (hD' : D'.natDegree ≤ s)
    (hP : P.degree < (k + s : ℕ)) (hP' : P'.degree < (k + s : ℕ))
    (h : ∀ j ∈ T, D.eval (dom j) * v j = P.eval (dom j))
    (h' : ∀ j ∈ T, D'.eval (dom j) * v j = P'.eval (dom j)) : D' * P = D * P' := by
  have hks : 0 < k + s := by omega
  have hPn := natDegree_lt_of_degree_lt hks hP
  have hPn' := natDegree_lt_of_degree_lt hks hP'
  have hz : D' * P - D * P' = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (T.image dom)
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      rw [eval_sub, eval_mul, eval_mul, ← h j hj, ← h' j hj]
      ring
    · rw [Finset.card_image_of_injective _ hdom]
      calc (D' * P - D * P').natDegree ≤ max (D' * P).natDegree (D * P').natDegree :=
            natDegree_sub_le _ _
        _ ≤ s + (k + s - 1) := by
          apply max_le
          · exact natDegree_mul_le.trans (by omega)
          · exact natDegree_mul_le.trans (by omega)
        _ < T.card := by omega
  exact sub_eq_zero.mp hz

/-! ### The gap -/

open Classical in
/-- The challenges admitting an answer that passes at least `c` columns on which the defect
exceeds `s`. -/
noncomputable def badChal [Fintype F] (dom : ι → F) (w : Fin m → ι → F) (k s c : ℕ) :
    Finset (Chal F m s) :=
  univ.filter (fun b => ∃ a : Resp F k s,
    c ≤ (agree dom w b a).card ∧ s + 1 ≤ defect dom w k s (agree dom w b a))

open Classical in
/-- **The gap.** For `c ≥ k + 2s + 1`, at most `C(n, c) · q ^ (m(s+1) - (s+1))` challenges admit an
answer that passes `c` or more columns on which the defect exceeds `s`: probability at most
`C(n, c) / q ^ (s + 1)`. -/
theorem card_bad_le [Fintype F] (hdom : Function.Injective dom) (hk : 0 < k) {c : ℕ}
    (hc : k + 2 * s + 1 ≤ c) :
    (badChal dom w k s c).card
      ≤ (Fintype.card ι).choose c * Fintype.card F ^ (m * (s + 1) - (s + 1)) := by
  set S := (powersetCard c (univ : Finset ι)).filter (fun T => s + 1 ≤ defect dom w k s T)
  have hsub : badChal dom w k s c ⊆
      S.biUnion (fun T => univ.filter (fun b : Chal F m s => b ∈ K dom w k s T)) := by
    intro b hb
    obtain ⟨a, hca, hda⟩ := (mem_filter.mp hb).2
    have hbA := mem_K_agree dom w k s b a
    obtain ⟨T', hT'A, hT'c, hmin⟩ :=
      exists_subset_card_eq_defect w k s hdom (by omega) (by omega : k + s ≤ c) hca
    have hT'd : s + 1 ≤ defect dom w k s T' := le_trans (le_min hda (by omega)) hmin
    simp only [mem_biUnion, mem_filter, mem_powersetCard, mem_univ, true_and, S]
    exact ⟨T', ⟨⟨subset_univ _, hT'c⟩, hT'd⟩, K_anti dom w k s hT'A hbA⟩
  calc (badChal dom w k s c).card
      ≤ (S.biUnion (fun T => univ.filter (fun b : Chal F m s => b ∈ K dom w k s T))).card :=
        card_le_card hsub
    _ ≤ ∑ T ∈ S, (univ.filter (fun b : Chal F m s => b ∈ K dom w k s T)).card := card_biUnion_le
    _ ≤ ∑ _T ∈ S, Fintype.card F ^ (m * (s + 1) - (s + 1)) := by
        apply Finset.sum_le_sum
        intro T hT
        rw [card_filter_mem_K]
        have h1 := (mem_filter.mp hT).2
        have h2 := finrank_K_add_defect dom w k s T
        exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
    _ = S.card * Fintype.card F ^ (m * (s + 1) - (s + 1)) := by rw [sum_const, smul_eq_mul]
    _ ≤ (Fintype.card ι).choose c * Fintype.card F ^ (m * (s + 1) - (s + 1)) := by
        gcongr
        calc S.card ≤ (powersetCard c (univ : Finset ι)).card := card_filter_le _ _
          _ = (Fintype.card ι).choose c := by rw [card_powersetCard, card_univ]

/-! ### With queries -/

open Classical in
/-- **Soundness of the test with `t` queries.** For a prover strategy `π` (the answer as a
function of the challenge) and `t` uniform queries drawn after the answer, the pairs that pass every
query while the answer's agreement set is not a set of at least `c` columns with defect at most `s`
number at most `C(n, c) q^(m(s+1)-(s+1)) n^t + q^(m(s+1)) (c - 1)^t`. Divided by the
`q^(m(s+1)) n^t` pairs, the probability is at most `C(n, c)/q^(s+1) + ((c - 1)/n)^t`. Outside
that event, `exists_denominator` applies to the agreement set. -/
theorem card_accept_not_fraction_le [Fintype F] (hdom : Function.Injective dom) (hk : 0 < k)
    {c t : ℕ} (hc : k + 2 * s + 1 ≤ c) (π : Chal F m s → Resp F k s) :
    (univ.filter (fun bq : Chal F m s × (Fin t → ι) =>
        (∀ l, bq.2 l ∈ agree dom w bq.1 (π bq.1)) ∧
        ¬ (c ≤ (agree dom w bq.1 (π bq.1)).card ∧
          defect dom w k s (agree dom w bq.1 (π bq.1)) ≤ s))).card
      ≤ (Fintype.card ι).choose c * Fintype.card F ^ (m * (s + 1) - (s + 1)) * Fintype.card ι ^ t
        + Fintype.card F ^ (m * (s + 1)) * (c - 1) ^ t := by
  set Bad := badChal dom w k s c
  have hb : ∀ b : Chal F m s,
      (univ.filter (fun q : Fin t → ι => (∀ l, q l ∈ agree dom w b (π b)) ∧
        ¬ (c ≤ (agree dom w b (π b)).card ∧ defect dom w k s (agree dom w b (π b)) ≤ s))).card
        ≤ if b ∈ Bad then Fintype.card ι ^ t else (c - 1) ^ t := by
    intro b
    split_ifs with hB
    · calc _ ≤ (univ : Finset (Fin t → ι)).card := card_filter_le _ _
        _ = Fintype.card ι ^ t := by rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    · by_cases hA : c ≤ (agree dom w b (π b)).card ∧ defect dom w k s (agree dom w b (π b)) ≤ s
      · simp [hA]
      · have hsmall : (agree dom w b (π b)).card ≤ c - 1 := by
          by_contra hcon
          apply hB
          have hc1 : c ≤ (agree dom w b (π b)).card := by omega
          refine mem_filter.mpr ⟨mem_univ _, π b, hc1, ?_⟩
          by_contra hd
          exact hA ⟨hc1, by omega⟩
        calc _ ≤ (Fintype.piFinset (fun _ : Fin t => agree dom w b (π b))).card := by
              apply card_le_card
              intro q hq
              exact Fintype.mem_piFinset.mpr (mem_filter.mp hq).2.1
          _ = (agree dom w b (π b)).card ^ t := by
              rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
          _ ≤ (c - 1) ^ t := Nat.pow_le_pow_left hsmall t
  rw [Finset.card_filter, Fintype.sum_prod_type]
  calc ∑ b : Chal F m s, ∑ q : Fin t → ι, _
      = ∑ b : Chal F m s, (univ.filter (fun q : Fin t → ι => (∀ l, q l ∈ agree dom w b (π b)) ∧
          ¬ (c ≤ (agree dom w b (π b)).card ∧
            defect dom w k s (agree dom w b (π b)) ≤ s))).card := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Finset.card_filter]
    _ ≤ ∑ b : Chal F m s, (if b ∈ Bad then Fintype.card ι ^ t else (c - 1) ^ t) :=
        Finset.sum_le_sum (fun b _ => hb b)
    _ = Bad.card * Fintype.card ι ^ t
          + (univ.filter (fun b : Chal F m s => b ∉ Bad)).card * (c - 1) ^ t := by
        rw [Finset.sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ (Fintype.card ι).choose c * Fintype.card F ^ (m * (s + 1) - (s + 1)) * Fintype.card ι ^ t
          + Fintype.card F ^ (m * (s + 1)) * (c - 1) ^ t := by
        gcongr
        · exact card_bad_le w k s hdom hk hc
        · calc (univ.filter (fun b : Chal F m s => b ∉ Bad)).card
              ≤ (univ : Finset (Chal F m s)).card := card_filter_le _ _
            _ = Fintype.card F ^ (m * (s + 1)) := by
              rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
                Fintype.card_fin, ← pow_mul, mul_comm]

/-- Two budget inequalities make the error of `card_accept_not_fraction_le` at most `2 ^ (-λ)`:
`2^λ · (count) ≤ q^(m(s+1)) n^t` once `2^(λ+1) C(n, c) ≤ q^(s+1)` and
`2^(λ+1) (c - 1)^t ≤ n^t`. -/
theorem error_le_of_budget {q n N s c t lam : ℕ} (hsN : s + 1 ≤ N)
    (h1 : 2 ^ (lam + 1) * n.choose c ≤ q ^ (s + 1)) (h2 : 2 ^ (lam + 1) * (c - 1) ^ t ≤ n ^ t) :
    2 ^ lam * (n.choose c * q ^ (N - (s + 1)) * n ^ t + q ^ N * (c - 1) ^ t) ≤ q ^ N * n ^ t := by
  have hq : q ^ N = q ^ (N - (s + 1)) * q ^ (s + 1) := by rw [← pow_add]; congr 1; omega
  have e1 : 2 * (2 ^ lam * (n.choose c * q ^ (N - (s + 1)) * n ^ t))
      ≤ q ^ (N - (s + 1)) * q ^ (s + 1) * n ^ t := by
    calc 2 * (2 ^ lam * (n.choose c * q ^ (N - (s + 1)) * n ^ t))
        = (2 ^ (lam + 1) * n.choose c) * q ^ (N - (s + 1)) * n ^ t := by ring
      _ ≤ q ^ (s + 1) * q ^ (N - (s + 1)) * n ^ t := by gcongr
      _ = q ^ (N - (s + 1)) * q ^ (s + 1) * n ^ t := by ring
  have e2 : 2 * (2 ^ lam * (q ^ N * (c - 1) ^ t)) ≤ q ^ N * n ^ t := by
    calc 2 * (2 ^ lam * (q ^ N * (c - 1) ^ t)) = q ^ N * (2 ^ (lam + 1) * (c - 1) ^ t) := by ring
      _ ≤ q ^ N * n ^ t := by gcongr
  rw [← hq] at e1
  have : 2 * (2 ^ lam * (n.choose c * q ^ (N - (s + 1)) * n ^ t + q ^ N * (c - 1) ^ t))
      ≤ 2 * (q ^ N * n ^ t) := by nlinarith
  omega

/-! ### Sharpness -/

omit [DecidableEq F] [Fintype ι] in
/-- On at most `k + s` columns every challenge has a passing answer, whatever the rows: a
threshold of `k + s` or fewer columns says nothing. -/
theorem mem_K_of_card_le (hdom : Function.Injective dom) {T : Finset ι} (hT : T.card ≤ k + s)
    (b : Chal F m s) : b ∈ K dom w k s T := by
  set p := Lagrange.interpolate T dom (fun j => comb dom w b j)
  have hinj : Set.InjOn dom T := hdom.injOn
  have hp : p.degree < (k + s : ℕ) :=
    lt_of_lt_of_le (Lagrange.degree_interpolate_lt _ hinj) (by exact_mod_cast hT)
  refine (mem_K dom w k s).mpr ⟨ofPoly p (k + s), fun j hj => ?_⟩
  rw [toPoly_ofPoly hp]
  exact Lagrange.eval_interpolate_at_node _ hinj hj

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
theorem finrank_prod_chal_resp :
    Module.finrank F (Chal F m s × Resp F k s) = m * (s + 1) + (k + s) := by
  rw [Module.finrank_prod, finrank_chal, Module.finrank_fin_fun]

omit [DecidableEq ι] in
/-- The defect of `T` is at most `|T| - (k + s)`. -/
theorem defect_le_card_sub (hdom : Function.Injective dom) (hks : 0 < k + s) {T : Finset ι}
    (hT : k + s ≤ T.card) : defect dom w k s T ≤ T.card - (k + s) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (resid dom w k s T)
  rw [finrank_prod_chal_resp] at hrn
  have hr : Module.finrank F (LinearMap.range (resid dom w k s T)) ≤ T.card := by
    have := Submodule.finrank_le (LinearMap.range (resid dom w k s T))
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  have hinj : Function.Injective ((LinearMap.fst F (Chal F m s) (Resp F k s)) ∘ₗ
      (LinearMap.ker (resid dom w k s T)).subtype) := by
    rintro ⟨⟨b, a⟩, hx⟩ ⟨⟨b', a'⟩, hy⟩ hxy
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearMap.fst_apply] at hxy
    subst hxy
    have hx' : ∀ j ∈ T, (toPoly a).eval (dom j) = comb dom w b j := fun j hj => by
      have := congrFun (LinearMap.mem_ker.mp hx) ⟨j, hj⟩
      simpa [resid, sub_eq_zero] using this
    have hy' : ∀ j ∈ T, (toPoly a').eval (dom j) = comb dom w b j := fun j hj => by
      have := congrFun (LinearMap.mem_ker.mp hy) ⟨j, hj⟩
      simpa [resid, sub_eq_zero] using this
    have := resp_unique w k s hdom hks hT hx' hy'
    subst this
    rfl
  have hK : Module.finrank F (K dom w k s T)
      = Module.finrank F (LinearMap.ker (resid dom w k s T)) := by
    have := LinearMap.finrank_range_of_inj hinj
    rwa [LinearMap.range_comp, Submodule.range_subtype] at this
  have := finrank_K_add_defect dom w k s T
  omega

omit [DecidableEq ι] in
/-- **Every word is a fraction on `k + 2s` columns.** On any set of between `k + s` and `k + 2s`
columns, every fixed combination of any rows is a fraction with a denominator of degree at most `s`:
the conclusion of `exists_denominator` carries information only from `k + 2s + 1` columns on, which
is the threshold of `card_bad_le`. -/
theorem fraction_of_card_le (hdom : Function.Injective dom) (hks : 0 < k + s) (r : Fin m → F)
    {T : Finset ι} (hT1 : k + s ≤ T.card) (hT2 : T.card ≤ k + 2 * s) :
    ∃ D : F[X], D ≠ 0 ∧ D.natDegree ≤ s ∧ ∃ P : F[X], P.degree < (k + s : ℕ) ∧
      ∀ j ∈ T, D.eval (dom j) * ∑ i, r i * w i j = P.eval (dom j) := by
  have hd : defect dom w k s T ≤ s := by
    have := defect_le_card_sub w k s hdom hks hT1
    omega
  obtain ⟨D, hD0, hDd, P, hP, hPT⟩ := exists_denominator w k s r hd
  exact ⟨D, hD0, hDd.trans hd, P, hP, hPT⟩

/-! ### The pole: a fraction that is far from every codeword -/

section Pole

variable {α : F}

/-- The single row `x ↦ 1 / (x - α)`. -/
noncomputable def pole (dom : ι → F) (α : F) : Fin 1 → ι → F := fun _ j => (dom j - α)⁻¹

omit [DecidableEq ι] in
/-- The challenges of the single pole row that admit an answer on every column are exactly those
whose multiplier vanishes at `α`. -/
theorem mem_K_pole_iff (hdom : Function.Injective dom) (hα : ∀ j, dom j ≠ α) (hk : 0 < k)
    (hn : k + s < Fintype.card ι) (b : Chal F 1 s) :
    b ∈ K dom (pole dom α) k s univ ↔ (toPoly (b 0)).eval α = 0 := by
  have hcomb : ∀ j, comb dom (pole dom α) b j = (toPoly (b 0)).eval (dom j) * (dom j - α)⁻¹ := by
    intro j; simp [comb, pole]
  constructor
  · intro hb
    obtain ⟨a, ha⟩ := (mem_K dom (pole dom α) k s).mp hb
    set Q := (X - C α) * toPoly a - toPoly (b 0)
    have hQ : Q = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hdom
      · intro j
        have hj := ha j (mem_univ j)
        rw [hcomb j] at hj
        have hne : dom j - α ≠ 0 := sub_ne_zero.mpr (hα j)
        simp only [Q, eval_sub, eval_mul, eval_X, eval_C, hj]
        field_simp
        ring
      · have ha' := natDegree_toPoly_lt a (by omega : 0 < k + s)
        have hb' := natDegree_toPoly_lt (b 0) (Nat.succ_pos s)
        calc Q.natDegree ≤ max ((X - C α) * toPoly a).natDegree (toPoly (b 0)).natDegree :=
              natDegree_sub_le _ _
          _ ≤ k + s := by
            apply max_le
            · calc ((X - C α) * toPoly a).natDegree ≤ (X - C α).natDegree + (toPoly a).natDegree :=
                    natDegree_mul_le
                _ ≤ 1 + (k + s - 1) :=
                    Nat.add_le_add (natDegree_X_sub_C_le α)
                      (by omega)
                _ = k + s := by omega
            · omega
          _ < Fintype.card ι := hn
    have := congrArg (eval α) hQ
    simpa [Q] using this
  · intro h0
    set B := toPoly (b 0)
    have hfac : (X - C α) * (B /ₘ (X - C α)) = B := mul_divByMonic_eq_iff_isRoot.mpr h0
    have hdeg : (B /ₘ (X - C α)).degree < (k + s : ℕ) := by
      by_cases hB : B = 0
      · simp [hB]
      · calc (B /ₘ (X - C α)).degree < B.degree :=
              degree_divByMonic_lt _ _ hB (by rw [degree_X_sub_C]; exact zero_lt_one)
          _ < (s + 1 : ℕ) := degree_toPoly_lt _
          _ ≤ (k + s : ℕ) := by exact_mod_cast (by omega : s + 1 ≤ k + s)
    refine (mem_K dom (pole dom α) k s).mpr ⟨ofPoly (B /ₘ (X - C α)) (k + s), fun j _ => ?_⟩
    rw [toPoly_ofPoly hdeg, hcomb j]
    have hne : dom j - α ≠ 0 := sub_ne_zero.mpr (hα j)
    have hev := congrArg (eval (dom j)) hfac
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hev
    rw [← hev]
    field_simp

/-- The evaluation of the multiplier at `α`, a linear functional on the challenges. -/
noncomputable def evAt (α : F) : Chal F 1 s →ₗ[F] F where
  toFun b := (toPoly (b 0)).eval α
  map_add' b b' := by simp [toPoly_add]
  map_smul' c b := by simp [toPoly_smul]

omit [DecidableEq F] [Fintype ι] [DecidableEq ι] in
theorem evAt_surjective (α : F) : Function.Surjective (evAt s α) := by
  intro y
  refine ⟨fun _ a => if (a : ℕ) = 0 then y else 0, ?_⟩
  simp only [evAt, LinearMap.coe_mk, AddHom.coe_mk, eval_toPoly]
  rw [Finset.sum_eq_single ⟨0, Nat.succ_pos s⟩]
  · simp
  · intro l _ hl
    have : (l : ℕ) ≠ 0 := fun h => hl (Fin.ext h)
    simp [this]
  · simp

omit [DecidableEq ι] in
open Classical in
/-- **The pole passes with probability exactly `1 / q`:** `q ^ s` of the `q ^ (s + 1)` challenges
admit an answer on all `n` columns. -/
theorem pole_card_K [Fintype F] (hdom : Function.Injective dom) (hα : ∀ j, dom j ≠ α) (hk : 0 < k)
    (hn : k + s < Fintype.card ι) :
    (univ.filter (fun b : Chal F 1 s => b ∈ K dom (pole dom α) k s univ)).card
      = Fintype.card F ^ s := by
  have hK : K dom (pole dom α) k s univ = LinearMap.ker (evAt s α) := by
    ext b
    rw [mem_K_pole_iff k s hdom hα hk hn, LinearMap.mem_ker]
    rfl
  rw [card_filter_mem_K, hK]
  congr 1
  have hrn := LinearMap.finrank_range_add_finrank_ker (evAt s α)
  rw [LinearMap.range_eq_top.mpr (evAt_surjective s α), finrank_top, Module.finrank_self,
    finrank_chal] at hrn
  omega

omit [DecidableEq ι] in
/-- **The pole is far from every codeword:** it agrees with any polynomial of degree below `k + s`
on at most `k + s` columns. -/
theorem pole_agree_le (hdom : Function.Injective dom) (hα : ∀ j, dom j ≠ α) {u : F[X]}
    (hu : u.degree < (k + s : ℕ)) (hks : 0 < k + s) :
    (univ.filter (fun j => u.eval (dom j) = (dom j - α)⁻¹)).card ≤ k + s := by
  by_contra hcon
  push Not at hcon
  set R := (X - C α) * u - 1
  have hR : R = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      ((univ.filter (fun j => u.eval (dom j) = (dom j - α)⁻¹)).image dom)
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hj' := (mem_filter.mp hj).2
      have hne : dom j - α ≠ 0 := sub_ne_zero.mpr (hα j)
      simp only [R, eval_sub, eval_mul, eval_X, eval_C, eval_one, hj']
      field_simp
      ring
    · rw [Finset.card_image_of_injective _ hdom]
      have hun := natDegree_lt_of_degree_lt hks hu
      calc R.natDegree ≤ max ((X - C α) * u).natDegree (1 : F[X]).natDegree := natDegree_sub_le _ _
        _ ≤ k + s := by
          apply max_le
          · calc ((X - C α) * u).natDegree ≤ (X - C α).natDegree + u.natDegree := natDegree_mul_le
              _ ≤ 1 + (k + s - 1) :=
                  Nat.add_le_add (natDegree_X_sub_C_le α)
                    (by omega)
              _ = k + s := by omega
          · simp
        _ < _ := hcon
  have := congrArg (eval α) hR
  simp [R] at this

end Pole

end DsigProximity.PolyMultiplier
