module

public import DsigProximity.Remaining
public import DsigProximity.FlooredJohnson

/-!
# `[CWYZ26]` Theorem 4.10 at the accounting's bound

`cwyz26_thm4_10 : CWYZ26_Thm4_10`. The proof transports
`exists_affineExceptional_finset_card_map_le_floor` (ArkLib's Theorem 4.10 with the Johnson factor
floored, `DsigProximity.FlooredJohnson`) to `levelBound`:

* the thresholds are `A` and `B = levelB n d A` themselves (no `η`);
* `surplus_of_interpolationHolds`: the accounting's interpolation check, (4.5) with orders up to
  `min (m - 1, M)` in closed form, implies ArkLib's condition with every order `s < m`. When
  (4.5) holds, `M ≥ m - 1` or `M = D` (`le_or_eq_of_interpolationHolds`), and in both cases the two
  constraint counts are equal;
* `isAffineExceptional_of_exceptional`: our `Exceptional` gives ArkLib's `IsAffineExceptional` at
  agreement loss `1` (degrees `natDegree ≤ d`, `≤ d - 1` against `degree ≤ d`, `< d`, for `d ≥ 1`);
* `max q (n choose 2) = q` for `n ≤ 2^64`, and `ceilDiv` bounds the real interpolation term.
-/

@[expose] public section

open Polynomial Finset ReedSolomon Polynomial.SymbolicInterpolation

namespace DsigProximity

/-! ### Closed forms of the interpolation sums -/

theorem sum_range_succ_id (j : ℕ) : ∑ i ∈ range (j + 1), i = j * (j + 1) / 2 := by
  have h : (∑ i ∈ range (j + 1), i) * 2 = j * (j + 1) := by
    induction j with
    | zero => simp
    | succ k ih => rw [sum_range_succ, add_mul, ih]; ring
  omega

theorem sum_range_succ_sq (j : ℕ) :
    ∑ i ∈ range (j + 1), i ^ 2 = j * (j + 1) * (2 * j + 1) / 6 := by
  have h : (∑ i ∈ range (j + 1), i ^ 2) * 6 = j * (j + 1) * (2 * j + 1) := by
    induction j with
    | zero => simp
    | succ k ih => rw [sum_range_succ, add_mul, ih]; ring
  omega

/-- `∑_{s ≤ j} (x - a s)(y - s)` in closed form, when no factor truncates: with
`S₁ = j (j + 1) / 2` and `S₂ = j (j + 1)(2 j + 1) / 6`, the sum plus `(x + a y) S₁` is
`x y (j + 1) + a S₂`. -/
theorem sum_sub_mul_sub_add {x y a j : ℕ} (hx : a * j ≤ x) (hy : j ≤ y) :
    (∑ s ∈ range (j + 1), (x - a * s) * (y - s)) + (x + a * y) * (j * (j + 1) / 2) =
      x * y * (j + 1) + a * (j * (j + 1) * (2 * j + 1) / 6) := by
  rw [← sum_range_succ_id, ← sum_range_succ_sq]
  zify
  have hterm : ∀ s ∈ range (j + 1), ((x - a * s : ℕ) : ℤ) * ((y - s : ℕ) : ℤ) =
      (x : ℤ) * y - (x + a * y) * s + a * s ^ 2 := by
    intro s hs
    have hs' : s ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hs)
    rw [Nat.cast_sub ((Nat.mul_le_mul_left a hs').trans hx), Nat.cast_sub (hs'.trans hy)]
    push_cast
    ring
  rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, sum_const, card_range, ← mul_sum,
    ← mul_sum]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-! ### The accounting's interpolation check implies ArkLib's surplus -/

/-- What `interpolationHolds n d a m D = some M` says, unpacked: `m a ≥ D + 1`,
`M = min D ⌊(m a - D - 1) / d⌋ ≥ 1`, and (4.5) in the closed form the accounting computes. -/
theorem interpolationHolds_spec {n d a m D M : ℕ} (h : interpolationHolds n d a m D = some M) :
    D + 1 ≤ m * a ∧ M = min D ((m * a - D - 1) / d) ∧ 1 ≤ M ∧
      (m * a - D + d * (D + 1)) * (M * (M + 1) / 2) +
          n * (m * (D + 1) * (min (m - 1) M + 1) +
            min (m - 1) M * (min (m - 1) M + 1) * (2 * min (m - 1) M + 1) / 6) <
        (m * a - D) * (D + 1) * (M + 1) + d * (M * (M + 1) * (2 * M + 1) / 6) +
          n * (m + (D + 1)) * (min (m - 1) M * (min (m - 1) M + 1) / 2) := by
  unfold interpolationHolds at h
  rcases hM : interpolationM d a m D with _ | M'
  · rw [hM] at h; cases h
  rw [hM] at h
  dsimp only at h
  split_ifs at h with hcond
  cases h
  simp only [powerSums] at hcond
  unfold interpolationM at hM
  dsimp only at hM
  split_ifs at hM with hma hM1
  cases hM
  exact ⟨by omega, rfl, hM1, hcond⟩

theorem one_le_of_interpolationHolds {n d a m D M : ℕ}
    (h : interpolationHolds n d a m D = some M) : 1 ≤ d := by
  obtain ⟨-, hM, hM1, -⟩ := interpolationHolds_spec h
  by_contra hd
  have : d = 0 := by omega
  subst this
  simp at hM
  omega

/-- When (4.5) holds, `M ≥ m - 1` or `M = D`: otherwise `M = ⌊(m a - D - 1) / d⌋`, so every
monomial row `(m a - D - d j)(D + 1 - j)` is at most the matching constraint row
`n (D + 1 - j)(m - j)` (`d < n`, `m ≥ M + 2`), and the monomials cannot outnumber the
constraints. -/
theorem le_or_eq_of_interpolationHolds {n d a m D M : ℕ} (hdn : d < n)
    (h : interpolationHolds n d a m D = some M) : m - 1 ≤ M ∨ M = D := by
  obtain ⟨hma, hM, hM1, hcond⟩ := interpolationHolds_spec h
  have hd : 1 ≤ d := one_le_of_interpolationHolds h
  by_contra hcon
  push Not at hcon
  obtain ⟨hMm, hMD⟩ := hcon
  have hMD' : M < D := lt_of_le_of_ne (hM ▸ min_le_left _ _) hMD
  have hMeq : M = (m * a - D - 1) / d := by
    rcases le_total D ((m * a - D - 1) / d) with hle | hle
    · rw [min_eq_left hle] at hM; omega
    · rwa [min_eq_right hle] at hM
  set c := m * a - D with hc
  have hcM : c ≤ d * (M + 1) := by
    have := Nat.lt_div_mul_add (a := c - 1) (b := d) hd
    rw [← hMeq] at this
    have h1 : 1 ≤ c := by omega
    have e : d * (M + 1) = M * d + d := by ring
    omega
  have hdM : d * M ≤ c := by
    have := Nat.div_mul_le_self (c - 1) d
    rw [← hMeq, Nat.mul_comm] at this
    exact this.trans (Nat.sub_le _ _)
  have hJ : min (m - 1) M = M := min_eq_right (by omega)
  rw [hJ] at hcond
  -- (4.5) in sum form.
  have hR := sum_sub_mul_sub_add (x := c) (y := D + 1) (a := d) (j := M) hdM (by omega)
  have hL := sum_sub_mul_sub_add (x := D + 1) (y := m) (a := 1) (j := M) (by omega) (by omega)
  have hlt : n * ∑ s ∈ range (M + 1), (D + 1 - 1 * s) * (m - s) <
      ∑ s ∈ range (M + 1), (c - d * s) * (D + 1 - s) := by
    zify at hR hL hcond ⊢
    nlinarith [hR, hL, hcond]
  -- Termwise, the monomial rows are at most the constraint rows.
  have hle : ∑ s ∈ range (M + 1), (c - d * s) * (D + 1 - s) ≤
      n * ∑ s ∈ range (M + 1), (D + 1 - 1 * s) * (m - s) := by
    rw [mul_sum]
    refine sum_le_sum fun s hs ↦ ?_
    have hs' : s ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hs)
    have h1 : c - d * s ≤ d * (M + 1 - s) := by
      rw [Nat.mul_sub]; exact Nat.sub_le_sub_right hcM _
    have h2 : d * (M + 1 - s) ≤ n * (m - s) := Nat.mul_le_mul hdn.le (by omega)
    calc (c - d * s) * (D + 1 - s) ≤ n * (m - s) * (D + 1 - s) :=
          Nat.mul_le_mul_right _ (h1.trans h2)
      _ = n * ((D + 1 - 1 * s) * (m - s)) := by rw [one_mul]; ring
  omega

/-- **The accounting's interpolation check implies ArkLib's surplus condition** at the same
`(m, D, M)` and threshold `a`, for `d < n`. -/
theorem surplus_of_interpolationHolds {n d a m D M : ℕ} (hdn : d < n)
    (h : interpolationHolds n d a m D = some M) :
    n * (constraintSupport m (D + 1)).card <
      (monomialSupport d (m * a - D) (M + 1) (D + 1)).card := by
  obtain ⟨hma, hM, hM1, hcond⟩ := interpolationHolds_spec h
  have hcase := le_or_eq_of_interpolationHolds hdn h
  have hMD : M ≤ D := hM ▸ min_le_left _ _
  have hd : 1 ≤ d := one_le_of_interpolationHolds h
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at hma
    · exact hm
  set c := m * a - D with hc
  have hdM : d * M ≤ c := by
    have h1 : M ≤ (m * a - D - 1) / d := hM ▸ min_le_right _ _
    have := (Nat.le_div_iff_mul_le hd).mp h1
    rw [Nat.mul_comm] at this
    exact this.trans (Nat.sub_le _ _)
  set J := min (m - 1) M with hJdef
  have hJm : J + 1 ≤ m := by omega
  have hJM : J ≤ M := min_le_right _ _
  rw [card_constraintSupport, card_monomialSupport]
  -- Constraint rows of order `s > J` vanish.
  have hsplit : ∑ s ∈ range m, (D + 1 - s) * (m - s) =
      ∑ s ∈ range (J + 1), (D + 1 - 1 * s) * (m - s) := by
    rw [← sum_range_add_sum_Ico _ hJm, sum_eq_zero (s := Ico (J + 1) m), add_zero]
    · simp only [one_mul]
    · intro s hs
      rw [mem_Ico] at hs
      have : D + 1 - s = 0 := by omega
      rw [this, zero_mul]
  rw [hsplit]
  have hR := sum_sub_mul_sub_add (x := c) (y := D + 1) (a := d) (j := M) hdM (by omega)
  have hL := sum_sub_mul_sub_add (x := D + 1) (y := m) (a := 1) (j := J) (by omega) (by omega)
  zify at hR hL hcond ⊢
  nlinarith [hR, hL, hcond]

/-! ### Our exceptional pairs are ArkLib's -/

/-- `Exceptional` (the paper's Definition 3.1 at loss `1`, as `CWYZ26_Thm4_10` states it) gives
ArkLib's `IsAffineExceptional` at loss `1` on the embedding `⟨dom, hdom⟩`, for `d ≥ 1`. -/
theorem isAffineExceptional_of_exceptional {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {dom : ι → F} (hdom : Function.Injective dom) {f g : ι → F} {d A : ℕ} (hd : 1 ≤ d)
    {α β : F} (h : Exceptional dom f g d A α β) :
    ∃ P, IsAffineExceptional ⟨dom, hdom⟩ f g d A 1 α β P := by
  obtain ⟨P, hP, hA, hno⟩ := h
  have hset : polynomialAgreementSet ⟨dom, hdom⟩
      (combinedWord ⟨dom, hdom⟩ f g (affineMultiplier α β)) P = affineAgree dom f g α β P := by
    ext i
    simp [affineAgree, polynomialAgreementSet]
  refine ⟨P, degree_le_of_natDegree_le hP, by rw [hset]; exact hA, fun F₀ G₀ hF hG hW ↦
    hno ⟨F₀, G₀, natDegree_le_of_degree_le hF, ?_, ?_, ?_⟩⟩
  · by_cases hG0 : G₀ = 0
    · simp [hG0]
    · have := (natDegree_lt_iff_degree_lt hG0).mpr hG
      omega
  · simpa [affineMultiplier] using hW.1
  · have h2 := hW.2
    unfold agreementLoss at h2
    rw [hset] at h2
    simpa using h2

/-! ### The theorem -/

/-- `⌈x / y⌉` as the accounting computes it bounds the real quotient. -/
theorem div_le_ceilDiv (x y : ℕ) (hy : 0 < y) : (x : ℝ) / y ≤ ceilDiv x y := by
  unfold ceilDiv
  rw [div_le_iff₀ (by exact_mod_cast hy)]
  have h1 := Nat.div_add_mod (x + y - 1) y
  have h2 := Nat.mod_lt (x + y - 1) hy
  have h3 : x ≤ (x + y - 1) / y * y := by
    rw [Nat.mul_comm]
    generalize y * ((x + y - 1) / y) = t at h1 ⊢
    omega
  exact_mod_cast h3

/-- **`[CWYZ26]` Theorem 4.10 at the accounting's bound.** -/
theorem cwyz26_thm4_10 : CWYZ26_Thm4_10 := by
  intro F _ _ _ hq ι _ dom hdom d A m bigD N hN f g
  classical
  set n := Fintype.card ι with hn
  unfold levelBound at hN
  dsimp only at hN
  split_ifs at hN with h1 h2 h3
  set b := levelB n d A with hb
  rcases hj : johnsonList n b (d + 1) with _ | lB
  · simp [hj] at hN
  rcases hi : interpolationHolds n d A m bigD with _ | M
  · simp [hj, hi] at hN
  simp only [hj, hi, Option.some.injEq] at hN
  unfold johnsonList at hj
  split_ifs at hj with hj1 hj2
  have hj' : n * (b - (d + 1)) / (b * b - n * (d + 1)) = lB := by simpa using hj
  have hd : 1 ≤ d := one_le_of_interpolationHolds hi
  have hAn : A ≤ n := by omega
  have hden : n * (d + 1) < b * b := by omega
  have hdn : d < n := by
    have hbn : b < n := by omega
    have : b * b < n * n := Nat.mul_lt_mul'' hbn hbn
    nlinarith
  obtain ⟨Ex, hEx, hgood⟩ := exists_affineExceptional_finset_card_map_le_floor (K := F) (E := F)
    ⟨dom, hdom⟩ f g (Function.Embedding.refl F) (d := d) (A := A) (B := b) (m := m) (D := bigD)
    (M := M) hd h3.1.le h3.2 hAn hden (surplus_of_interpolationHolds hdn hi)
  -- Every exceptional pair lies in `Ex`.
  have hsub : #(univ.filter fun p : F × F => Exceptional dom f g d A p.1 p.2) ≤ #Ex := by
    refine card_le_card fun p hp ↦ ?_
    by_contra hpEx
    obtain ⟨P, hP⟩ := isAffineExceptional_of_exceptional hdom hd (mem_filter.mp hp).2
    exact hgood p hpEx P hP
  -- `max q (n choose 2) = q`.
  have hmax : max (Fintype.card F) (n.choose 2) = 2 ^ logField := by
    rw [hq]
    refine max_eq_left ?_
    have h64 : n ≤ 2 ^ 64 := by omega
    calc n.choose 2 ≤ n * n := by
            rw [Nat.choose_two_right]; exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul h64 h64
      _ = 2 ^ 128 := by rw [← pow_add]
      _ ≤ 2 ^ logField := Nat.pow_le_pow_right (by norm_num) (by unfold logField; norm_num)
  rw [hmax, hj', ← hn] at hEx
  have hk : 0 < A - b := by omega
  have hk' : ((A - b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hceil := div_le_ceilDiv (4 * d * d * M * M * bigD ^ 3 * n * n) ((A - b) * (A - b))
    (Nat.mul_pos hk hk)
  have heq : 4 * (d : ℝ) ^ 2 * (M : ℝ) ^ 2 * (bigD : ℝ) ^ 3 * ((n : ℝ) / ((A - b : ℕ) : ℝ)) ^ 2 =
      ((4 * d * d * M * M * bigD ^ 3 * n * n : ℕ) : ℝ) / (((A - b) * (A - b) : ℕ) : ℝ) := by
    push_cast
    field_simp
  have hreal : (#(univ.filter fun p : F × F => Exceptional dom f g d A p.1 p.2) : ℝ) ≤ N := by
    calc _ ≤ (#Ex : ℝ) := by exact_mod_cast hsub
      _ ≤ _ := hEx
      _ ≤ (N : ℝ) := by
          rw [← hN]
          push_cast at hceil heq ⊢
          have hsq : (bigD : ℝ) ^ 2 = bigD * bigD := sq _
          linarith [hceil, heq, hsq]
  exact_mod_cast hreal

/-! ### The theorem is used where it says something -/

/-- `row24_level1`'s level (`n = 2^20`, `d = 2^17`, `A = 381187`, `(m, D) = (876, 19458)`): the
accounting's bound, exactly. It is `65 · 2^320 + D² + ⌈4 d² M² D³ n² / (A - B)²⌉` with `B = 375957`
and `M = 2547`, about `2^-313` of the `q^2` pairs. -/
theorem row24_levelBound : levelBound (2 ^ 20) (2 ^ 17) 381187 876 19458 = some
    138839157334859155355676410901020887449175793953182430046557704640460953985415047338417559607685357
    := by
  decide +kernel

/-- The shipped row with `bitVars = 13` (`w = 7`, `r = 1`, `f = 6`, `c = 786433`,
`(m, D) = (18, 53)`) at its fold: `n = 2^7`, `d = 2^6`, `A = 97`; `B = 93`, `M = 26`,
`⌊J⌋ = 10`. -/
theorem row13_level1 : level 7 1 6 786433 1 = some (2 ^ 7, 2 ^ 6, 97) ∧
    levelBound (2 ^ 7) (2 ^ 6) 97 18 53 = some
    21359870359209100823950217061695521146027045223566527699470416078222197257806405501918094181796601
    := by
  decide +kernel

theorem row24_bound_lt :
    138839157334859155355676410901020887449175793953182430046557704640460953985415047338417559607685357
      < 2 ^ logField * 2 ^ logField := by
  decide +kernel

theorem row13_bound_lt :
    21359870359209100823950217061695521146027045223566527699470416078222197257806405501918094181796601
      < 2 ^ logField * 2 ^ logField := by
  decide +kernel

/-- Words with an exceptional pair: `f = 0` and `g` the indicator of two points `i₀ ≠ i₁`. At
`(α, β) = (0, 0)` the zero polynomial agrees with `f + (α + β x) g = 0` everywhere, and any witness
`G` of degree at most `d - 1` that misses `g` on at most one point vanishes on at least `n - 3 ≥ d`
points, so `G = 0`, which misses `g` at both `i₀` and `i₁`. -/
theorem exceptional_two_point {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] [DecidableEq ι]
    {dom : ι → F} (hdom : Function.Injective dom) {d A : ℕ} (hd : 1 ≤ d)
    (hA : A ≤ Fintype.card ι) (hdn : d + 3 ≤ Fintype.card ι) {i₀ i₁ : ι} (hne : i₀ ≠ i₁) :
    Exceptional dom 0 (fun i => if i = i₀ ∨ i = i₁ then 1 else 0) d A 0 0 := by
  set g : ι → F := fun i => if i = i₀ ∨ i = i₁ then 1 else 0 with hg
  have hall : affineAgree dom 0 g 0 0 0 = univ := by
    ext i
    simp [affineAgree]
  refine ⟨0, by simp, by rw [hall, card_univ]; exact hA, ?_⟩
  rintro ⟨Fw, G, -, hG, -, hloss⟩
  set S := (affineAgree dom 0 g 0 0 0).filter
    (fun i => Fw.eval (dom i) ≠ (0 : ι → F) i ∨ G.eval (dom i) ≠ g i) with hS
  have hmemS : ∀ i, G.eval (dom i) ≠ g i → i ∈ S := fun i hi ↦ by
    rw [hS, mem_filter, hall]
    exact ⟨mem_univ _, Or.inr hi⟩
  have hG0 : G = 0 := by
    set Z := (univ.filter fun i => i ≠ i₀ ∧ i ≠ i₁) \ S
    have hpair : #(univ.filter fun i => ¬ (i ≠ i₀ ∧ i ≠ i₁)) ≤ 2 := by
      refine (card_le_card fun i hi ↦ ?_).trans (card_le_two (a := i₀) (b := i₁))
      have := (mem_filter.mp hi).2
      simp only [mem_insert, mem_singleton]
      tauto
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset ι))
      (fun i => i ≠ i₀ ∧ i ≠ i₁)
    have hZ : #(univ.filter fun i => i ≠ i₀ ∧ i ≠ i₁) - #S ≤ #Z := le_card_sdiff _ _
    rw [card_univ] at hsplit
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' G (Z.image dom) ?_ ?_
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨hi1, hi2⟩ := mem_sdiff.mp hi
      have hgi : g i = 0 := by
        have := (mem_filter.mp hi1).2
        simp [hg, this.1, this.2]
      by_contra hne'
      exact hi2 (hmemS i (by rw [hgi]; exact hne'))
    · rw [card_image_of_injective _ hdom]
      omega
  have h0 : i₀ ∈ S := hmemS i₀ (by simp [hG0, hg])
  have h1 : i₁ ∈ S := hmemS i₁ (by simp [hG0, hg])
  have h2 : 2 ≤ #S := by
    have := card_le_card (show ({i₀, i₁} : Finset ι) ⊆ S from by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
    rwa [card_pair hne] at this
  omega

open Classical in
/-- **The bound at `row24_level1` is not vacuous.** On any field of `2^320` elements and any
injective domain of `2^20` points, the two-point words have between `1` and `N` exceptional pairs,
`N` the accounting's bound, below `q^2`. -/
theorem row24_count_pos_le (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 2 ^ logField) (ι : Type) [Fintype ι] [DecidableEq ι] (dom : ι → F)
    (hdom : Function.Injective dom) (hn : Fintype.card ι = 2 ^ 20) {i₀ i₁ : ι} (hne : i₀ ≠ i₁) :
    1 ≤ #(univ.filter fun p : F × F =>
        Exceptional dom 0 (fun i => if i = i₀ ∨ i = i₁ then 1 else 0) (2 ^ 17) 381187 p.1 p.2) ∧
      #(univ.filter fun p : F × F =>
        Exceptional dom 0 (fun i => if i = i₀ ∨ i = i₁ then 1 else 0) (2 ^ 17) 381187 p.1 p.2) ≤
      138839157334859155355676410901020887449175793953182430046557704640460953985415047338417559607685357
      := by
  refine ⟨card_pos.mpr ⟨(0, 0), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, ?_⟩
  · exact exceptional_two_point hdom (by norm_num) (by rw [hn]; norm_num) (by rw [hn]; norm_num)
      hne
  · exact cwyz26_thm4_10 F hq ι dom hdom (2 ^ 17) 381187 876 19458 _ (hn ▸ row24_levelBound) _ _

open Classical in
/-- The same at the bitVars-13 level: `2^7` points, `d = 2^6`, `A = 97`. -/
theorem row13_count_pos_le (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 2 ^ logField) (ι : Type) [Fintype ι] [DecidableEq ι] (dom : ι → F)
    (hdom : Function.Injective dom) (hn : Fintype.card ι = 2 ^ 7) {i₀ i₁ : ι} (hne : i₀ ≠ i₁) :
    1 ≤ #(univ.filter fun p : F × F =>
        Exceptional dom 0 (fun i => if i = i₀ ∨ i = i₁ then 1 else 0) (2 ^ 6) 97 p.1 p.2) ∧
      #(univ.filter fun p : F × F =>
        Exceptional dom 0 (fun i => if i = i₀ ∨ i = i₁ then 1 else 0) (2 ^ 6) 97 p.1 p.2) ≤
      21359870359209100823950217061695521146027045223566527699470416078222197257806405501918094181796601
      := by
  refine ⟨card_pos.mpr ⟨(0, 0), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, ?_⟩
  · exact exceptional_two_point hdom (by norm_num) (by rw [hn]; norm_num) (by rw [hn]; norm_num)
      hne
  · exact cwyz26_thm4_10 F hq ι dom hdom (2 ^ 6) 97 18 53 _ (hn ▸ row13_level1.2) _ _

end DsigProximity
