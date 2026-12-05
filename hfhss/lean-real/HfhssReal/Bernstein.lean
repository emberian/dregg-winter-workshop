import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Hfhss.BernsteinAndEveryday80

/-!
# Mechanized Bernstein Sub-Gaussian Tail Bound (`HfhssReal/Bernstein.lean`)

Proves Bernstein's sub-Gaussian / sub-exponential concentration inequality over `ℝ` using Mathlib's
`Real.exp` and links it directly to the Mathlib-free certified rational enclosures of
`Hfhss.BernsteinAndEveryday80`:

1. **Pointwise Bernstein MGF inequality (`exp_le_bernstein_quad`)**:
   For `|x| ≤ M` (`M ≥ 0`), `lam ≥ 0`, `lam * M < 3`:
   `Real.exp (lam * x) ≤ 1 + lam * x + (lam^2 * x^2 / 2) / (1 - lam * M / 3)`.
2. **Single-variable MGF bound (`single_mgf_le_exp`)**:
   For a discrete zero-mean random variable `X` with `|X| ≤ M` and `E[X^2] ≤ v`:
   `E[exp(lam * X)] ≤ exp((lam^2 * v / 2) / (1 - lam * M / 3))`.
3. **Chernoff / Markov inequality (`fin_prob_markov_exp`) & Full Two-Sided Bernstein Tail Bound (`bernstein_tail_bound`)**:
   For independent zero-mean bounded random variables `X_i` (`|X_i| ≤ M`, `∑ Var(X_i) ≤ V`, `V > 0`, `τ ≥ 0`):
   `Pr[|∑ X_i| ≥ τ] ≤ 2 * Real.exp (- τ^2 / (2 * (V + M * τ / 3)))`.
4. **Certified Bridge (`bernstein_tail_le_two_pow_neg_of_cert`)**:
   Every rational certificate `Hfhss.BernsteinAndEveryday80.bernsteinTailBelow vNum vDen mNum mDen tau targetBits`
   implies `2 * Real.exp (- τ^2 / (2 * (V + M * τ / 3))) ≤ 2^(-targetBits)` over `ℝ`,
   giving real-valued decryption failure bounds (`≤ 2^-80` / `≤ 2^-64` union for `Standard128`,
   `≤ 2^-52` / `≤ 2^-36` union for `Everyday80`) for every deployed row.
-/

namespace HfhssReal.Bernstein

open scoped BigOperators
open Hfhss.BernsteinAndEveryday80

/-! ## 1. Elementary Exponential Bounds via `Real.add_one_le_exp` and Mean Value Theorem -/

/-- For all `t ≤ 0`, `Real.exp t ≤ 1 + t + t^2 / 2`. -/
theorem exp_le_quad_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    Real.exp t ≤ 1 + t + t ^ 2 / 2 := by
  let g : ℝ → ℝ := fun u => 1 + u + u ^ 2 / 2 - Real.exp u
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (1 + u - Real.exp u) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) + x) 1 u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id u)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
      have hp := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      convert hp using 1; ring
    have h3 : HasDerivAt (fun x : ℝ => 1 + x + x ^ 2 / 2) (1 + u) u := h1.fun_add h2
    exact h3.fun_sub (Real.hasDerivAt_exp u)
  have hanti : Antitone g := by
    apply antitone_of_deriv_nonpos (fun u => (hg_deriv u).differentiableAt)
    intro u
    rw [(hg_deriv u).deriv]
    have hexp := Real.add_one_le_exp u
    linarith
  have hle : g 0 ≤ g t := hanti ht
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hle
  dsimp only [g] at hle
  linarith

/-- For all `u ≥ 0`, `(1 - u / 3) * (Real.exp u - 1 - u) ≤ u^2 / 2`. -/
theorem bernstein_aux_nonneg {u : ℝ} (hu : 0 ≤ u) :
    (1 - u / 3) * (Real.exp u - 1 - u) ≤ u ^ 2 / 2 := by
  let h : ℝ → ℝ := fun x => 1 + 2 / 3 * x + 1 / 6 * x ^ 2 - (1 - x / 3) * Real.exp x
  let h1 : ℝ → ℝ := fun x => 2 / 3 + x / 3 - (2 / 3 - x / 3) * Real.exp x
  have hh1_deriv : ∀ x : ℝ, HasDerivAt h1 ((1 - (1 - x) * Real.exp x) / 3) x := by
    intro x
    have ha : HasDerivAt (fun t : ℝ => (2 : ℝ) / 3 + t / 3) (1 / 3) x := by
      simpa using (hasDerivAt_const x (2 / 3 : ℝ)).fun_add ((hasDerivAt_id x).div_const (3 : ℝ))
    have hb : HasDerivAt (fun t : ℝ => (2 : ℝ) / 3 - t / 3) (-(1 / 3)) x := by
      simpa using (hasDerivAt_const x (2 / 3 : ℝ)).fun_sub ((hasDerivAt_id x).div_const (3 : ℝ))
    have hc := hb.fun_mul (Real.hasDerivAt_exp x)
    convert ha.fun_sub hc using 1
    ring
  have hh1_mono : Monotone h1 := by
    apply monotone_of_deriv_nonneg (fun x => (hh1_deriv x).differentiableAt)
    intro x
    rw [(hh1_deriv x).deriv]
    have hexp := Real.add_one_le_exp (-x)
    have hmul : (-x + 1) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
      mul_le_mul_of_nonneg_right hexp (le_of_lt (Real.exp_pos x))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have hh1_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ h1 x := by
    intro x hx
    have h0 : h1 0 = 0 := by simp [h1]
    linarith [hh1_mono hx]
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (h1 x) x := by
    intro x
    have ha : HasDerivAt (fun t : ℝ => (1 : ℝ) + 2 / 3 * t) (2 / 3) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id x).const_mul (2 / 3 : ℝ))
    have hb : HasDerivAt (fun t : ℝ => (1 : ℝ) / 6 * t ^ 2) (x / 3) x := by
      have := (hasDerivAt_pow 2 x).const_mul (1 / 6 : ℝ)
      convert this using 1; ring
    have hc : HasDerivAt (fun t : ℝ => (1 : ℝ) - t / 3) (-(1 / 3)) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).div_const (3 : ℝ))
    have hd := hc.fun_mul (Real.hasDerivAt_exp x)
    convert (ha.fun_add hb).fun_sub hd using 1
    simp only [h1]; ring
  have hh_mono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    · exact (continuous_iff_continuousAt.mpr (fun x => (hh_deriv x).differentiableAt.continuousAt)).continuousOn
    · exact (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt)
    · intro x hx
      rw [(hh_deriv x).deriv]
      exact hh1_nonneg x (le_of_lt (by simpa [interior_Ici] using hx))
  have hh0 : h 0 = 0 := by simp [h]
  have hge : h 0 ≤ h u := hh_mono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
  rw [hh0] at hge
  dsimp only [h] at hge
  linarith

/-- **Pointwise Bernstein MGF inequality**: for `|x| ≤ M` (`M ≥ 0`), `lam ≥ 0`, and `lam * M < 3`,
    `Real.exp (lam * x) ≤ 1 + lam * x + (lam^2 * x^2 / 2) / (1 - lam * M / 3)`. -/
theorem exp_le_bernstein_quad {x M lam : ℝ} (hM : 0 ≤ M) (hx : |x| ≤ M)
    (hlam : 0 ≤ lam) (hsmall : lam * M < 3) :
    Real.exp (lam * x) ≤ 1 + lam * x + (lam ^ 2 * x ^ 2 / 2) / (1 - lam * M / 3) := by
  have hden_pos : 0 < 1 - lam * M / 3 := by linarith
  have hden_le1 : 1 - lam * M / 3 ≤ 1 := by
    have : 0 ≤ lam * M := mul_nonneg hlam hM
    linarith
  by_cases hxn : x ≤ 0
  · have htx : lam * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam hxn
    have hq := exp_le_quad_of_nonpos htx
    have hsq : (lam * x) ^ 2 / 2 = lam ^ 2 * x ^ 2 / 2 := by ring
    have hsq_nn : 0 ≤ lam ^ 2 * x ^ 2 / 2 := by positivity
    have hdiv : lam ^ 2 * x ^ 2 / 2 ≤ (lam ^ 2 * x ^ 2 / 2) / (1 - lam * M / 3) := by
      rw [le_div_iff₀ hden_pos]
      nlinarith
    linarith
  · push Not at hxn
    have hx_le : x ≤ M := (le_abs_self x).trans hx
    have ht_nn : 0 ≤ lam * x := mul_nonneg hlam (le_of_lt hxn)
    have haux := bernstein_aux_nonneg ht_nn
    have hden_t : 1 - lam * M / 3 ≤ 1 - lam * x / 3 := by
      have : lam * x ≤ lam * M := mul_le_mul_of_nonneg_left hx_le hlam
      linarith
    have hden_t_pos : 0 < 1 - lam * x / 3 := lt_of_lt_of_le hden_pos hden_t
    have h1 : Real.exp (lam * x) - 1 - lam * x ≤ ((lam * x) ^ 2 / 2) / (1 - lam * x / 3) := by
      rw [le_div_iff₀ hden_t_pos]
      linarith
    have h2 : ((lam * x) ^ 2 / 2) / (1 - lam * x / 3) ≤ ((lam * x) ^ 2 / 2) / (1 - lam * M / 3) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_t
    have hsq : (lam * x) ^ 2 / 2 = lam ^ 2 * x ^ 2 / 2 := by ring
    rw [hsq] at h1 h2
    linarith

/-! ## 2. Discrete Finite Product Probability Spaces & Full Two-Sided Bernstein Tail Bound -/

/-- A discrete finite random variable `(α, p, X)` with nonnegative weights `p` summing to `1`. -/
structure FinRV where
  α : Type
  [fintype : Fintype α]
  p : α → ℝ
  val : α → ℝ
  p_nonneg : ∀ a, 0 ≤ p a
  p_sum : ∑ a : α, p a = 1

attribute [instance] FinRV.fintype

/-- Expectation of a function on a finite random variable. -/
def FinRV.expect (Z : FinRV) (f : Z.α → ℝ) : ℝ := ∑ a : Z.α, Z.p a * f a

/-- **Single-variable Bernstein MGF bound**: if `E[Z] = 0`, `|Z| ≤ M`, and `E[Z^2] ≤ v`, then
    `E[exp(lam * Z)] ≤ exp((lam^2 * v / 2) / (1 - lam * M / 3))`. -/
theorem single_mgf_le_exp (Z : FinRV) {M v lam : ℝ}
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hsmall : lam * M < 3)
    (hmean : Z.expect Z.val = 0)
    (hbound : ∀ a, |Z.val a| ≤ M)
    (hvar : Z.expect (fun a => Z.val a ^ 2) ≤ v) :
    Z.expect (fun a => Real.exp (lam * Z.val a)) ≤ Real.exp ((lam ^ 2 * v / 2) / (1 - lam * M / 3)) := by
  have hden_pos : 0 < 1 - lam * M / 3 := by linarith
  have hpt : ∀ a : Z.α, Z.p a * Real.exp (lam * Z.val a) ≤
      Z.p a * (1 + lam * Z.val a + (lam ^ 2 * Z.val a ^ 2 / 2) / (1 - lam * M / 3)) := by
    intro a
    exact mul_le_mul_of_nonneg_left (exp_le_bernstein_quad hM (hbound a) hlam hsmall) (Z.p_nonneg a)
  have hsum : Z.expect (fun a => Real.exp (lam * Z.val a)) ≤
      1 + (lam ^ 2 * v / 2) / (1 - lam * M / 3) := by
    unfold FinRV.expect at hmean hvar ⊢
    calc
      ∑ a : Z.α, Z.p a * Real.exp (lam * Z.val a)
        ≤ ∑ a : Z.α, Z.p a * (1 + lam * Z.val a + (lam ^ 2 * Z.val a ^ 2 / 2) / (1 - lam * M / 3)) :=
          Finset.sum_le_sum (fun a _ => hpt a)
      _ = (∑ a : Z.α, Z.p a) + lam * (∑ a : Z.α, Z.p a * Z.val a) +
          ((lam ^ 2 / 2) / (1 - lam * M / 3)) * (∑ a : Z.α, Z.p a * Z.val a ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · congr 1
            · simp
            · apply Finset.sum_congr rfl; intro a _; ring
          · apply Finset.sum_congr rfl; intro a _; ring
      _ = 1 + 0 + ((lam ^ 2 / 2) / (1 - lam * M / 3)) * (∑ a : Z.α, Z.p a * Z.val a ^ 2) := by
          rw [Z.p_sum, hmean, mul_zero]
      _ ≤ 1 + ((lam ^ 2 / 2) / (1 - lam * M / 3)) * v := by
          have hc : 0 ≤ (lam ^ 2 / 2) / (1 - lam * M / 3) := by positivity
          linarith [mul_le_mul_of_nonneg_left hvar hc]
      _ = 1 + (lam ^ 2 * v / 2) / (1 - lam * M / 3) := by ring
  have hexp := Real.add_one_le_exp ((lam ^ 2 * v / 2) / (1 - lam * M / 3))
  linarith

/-- Product sample space for `n` independent finite random variables `Z : Fin n → FinRV`. -/
abbrev ProdSpace {n : ℕ} (Z : Fin n → FinRV) := ∀ i : Fin n, (Z i).α

/-- Product probability weight `P ω = ∏ i, p_i (ω i)`. -/
def prodProb {n : ℕ} (Z : Fin n → FinRV) (ω : ProdSpace Z) : ℝ :=
  ∏ i : Fin n, (Z i).p (ω i)

theorem prodProb_nonneg {n : ℕ} (Z : Fin n → FinRV) (ω : ProdSpace Z) :
    0 ≤ prodProb Z ω :=
  Finset.prod_nonneg (fun i _ => (Z i).p_nonneg (ω i))

/-- Sum of `n` independent random variables `S ω = ∑ i, Z_i (ω i)`. -/
def sumRV {n : ℕ} (Z : Fin n → FinRV) (ω : ProdSpace Z) : ℝ :=
  ∑ i : Fin n, (Z i).val (ω i)

/-- **MGF factorization for independent sums**:
    `E[exp(lam * ∑ Z_i)] = ∏_i E[exp(lam * Z_i)]`. -/
theorem prod_mgf_eq {n : ℕ} (Z : Fin n → FinRV) (lam : ℝ) :
    (∑ ω : ProdSpace Z, prodProb Z ω * Real.exp (lam * sumRV Z ω)) =
      ∏ i : Fin n, (Z i).expect (fun a => Real.exp (lam * (Z i).val a)) := by
  unfold FinRV.expect prodProb sumRV
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]

/-- **Chernoff / exponential Markov inequality** on any finite probability space. -/
theorem fin_prob_markov_exp {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Ω → ℝ) (S : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) {lam τ : ℝ} (hlam : 0 ≤ lam) :
    (∑ ω : Ω, if τ ≤ S ω then P ω else 0) ≤
      Real.exp (-lam * τ) * (∑ ω : Ω, P ω * Real.exp (lam * S ω)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ω _
  by_cases h : τ ≤ S ω
  · simp only [h, ↓reduceIte]
    have hmul : Real.exp (-lam * τ) * (P ω * Real.exp (lam * S ω))
        = P ω * Real.exp (lam * (S ω - τ)) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    rw [hmul]
    have hge1 : 1 ≤ Real.exp (lam * (S ω - τ)) := by
      have hnn : 0 ≤ lam * (S ω - τ) := mul_nonneg hlam (by linarith)
      linarith [Real.add_one_le_exp (lam * (S ω - τ))]
    nlinarith [hP ω]
  · simp only [h, ↓reduceIte]
    have hpos1 : 0 ≤ Real.exp (-lam * τ) := le_of_lt (Real.exp_pos _)
    have hpos2 : 0 ≤ Real.exp (lam * S ω) := le_of_lt (Real.exp_pos _)
    exact mul_nonneg hpos1 (mul_nonneg (hP ω) hpos2)

/-- **One-sided Bernstein upper tail bound**:
    For independent zero-mean `Z_i` (`|Z_i| ≤ M`, `∑ E[Z_i^2] ≤ V`, `V > 0`, `M ≥ 0`, `τ ≥ 0`):
    `Pr[∑ Z_i ≥ τ] ≤ exp(-τ^2 / (2 * (V + M * τ / 3)))`. -/
theorem bernstein_upper_tail {n : ℕ} (Z : Fin n → FinRV) {M V τ : ℝ}
    (hM : 0 ≤ M) (hV : 0 < V) (hτ : 0 ≤ τ)
    (hmean : ∀ i, (Z i).expect (Z i).val = 0)
    (hbound : ∀ i a, |(Z i).val a| ≤ M)
    (hvar : (∑ i : Fin n, (Z i).expect (fun a => (Z i).val a ^ 2)) ≤ V) :
    (∑ ω : ProdSpace Z, if τ ≤ sumRV Z ω then prodProb Z ω else 0) ≤
      Real.exp (-(τ ^ 2) / (2 * (V + M * τ / 3))) := by
  classical
  have hdenV : 0 < V + M * τ / 3 := by nlinarith [mul_nonneg hM hτ]
  let lam : ℝ := τ / (V + M * τ / 3)
  have hlam : 0 ≤ lam := div_nonneg hτ (le_of_lt hdenV)
  have hsmall : lam * M < 3 := by
    dsimp only [lam]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hdenV]
    linarith
  have h1m : 1 - lam * M / 3 = V / (V + M * τ / 3) := by
    dsimp only [lam]; field_simp; ring
  have h1m_pos : 0 < 1 - lam * M / 3 := by rw [h1m]; positivity
  have hmarkov := fin_prob_markov_exp (prodProb Z) (sumRV Z) (prodProb_nonneg Z) (τ := τ) hlam
  rw [prod_mgf_eq Z lam] at hmarkov
  have hmgf_prod :
      (∏ i : Fin n, (Z i).expect (fun a => Real.exp (lam * (Z i).val a))) ≤
        Real.exp ((lam ^ 2 * V / 2) / (1 - lam * M / 3)) := by
    have hterm : ∀ i : Fin n,
        (Z i).expect (fun a => Real.exp (lam * (Z i).val a)) ≤
          Real.exp ((lam ^ 2 * (Z i).expect (fun a => (Z i).val a ^ 2) / 2) / (1 - lam * M / 3)) :=
      fun i => single_mgf_le_exp (Z i) hM hlam hsmall (hmean i) (hbound i) (le_refl _)
    have hnn : ∀ i : Fin n, 0 ≤ (Z i).expect (fun a => Real.exp (lam * (Z i).val a)) := by
      intro i; unfold FinRV.expect
      exact Finset.sum_nonneg (fun a _ => mul_nonneg ((Z i).p_nonneg a) (le_of_lt (Real.exp_pos _)))
    have hprod_step :
        (∏ i : Fin n, (Z i).expect (fun a => Real.exp (lam * (Z i).val a))) ≤
        (∏ i : Fin n, Real.exp ((lam ^ 2 * (Z i).expect (fun a => (Z i).val a ^ 2) / 2) / (1 - lam * M / 3))) := by
      have hgen : ∀ (s : Finset (Fin n)),
          (∏ i ∈ s, (Z i).expect (fun a => Real.exp (lam * (Z i).val a))) ≤
          (∏ i ∈ s, Real.exp ((lam ^ 2 * (Z i).expect (fun a => (Z i).val a ^ 2) / 2) / (1 - lam * M / 3))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hterm a) ih (Finset.prod_nonneg (fun i _ => hnn i)) (le_of_lt (Real.exp_pos _))
      exact hgen Finset.univ
    calc
      ∏ i : Fin n, (Z i).expect (fun a => Real.exp (lam * (Z i).val a))
        ≤ ∏ i : Fin n, Real.exp ((lam ^ 2 * (Z i).expect (fun a => (Z i).val a ^ 2) / 2) / (1 - lam * M / 3)) := hprod_step
      _ = Real.exp (∑ i : Fin n, (lam ^ 2 * (Z i).expect (fun a => (Z i).val a ^ 2) / 2) / (1 - lam * M / 3)) := by
          rw [Real.exp_sum]
      _ = Real.exp (((lam ^ 2 / 2) / (1 - lam * M / 3)) * (∑ i : Fin n, (Z i).expect (fun a => (Z i).val a ^ 2))) := by
          congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ Real.exp (((lam ^ 2 / 2) / (1 - lam * M / 3)) * V) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left hvar (by positivity)
      _ = Real.exp ((lam ^ 2 * V / 2) / (1 - lam * M / 3)) := by congr 1; ring
  have hcomb : Real.exp (-lam * τ) * Real.exp ((lam ^ 2 * V / 2) / (1 - lam * M / 3))
      = Real.exp (-(τ ^ 2) / (2 * (V + M * τ / 3))) := by
    rw [← Real.exp_add]
    congr 1
    rw [h1m]
    dsimp only [lam]
    field_simp
    ring
  calc
    (∑ ω : ProdSpace Z, if τ ≤ sumRV Z ω then prodProb Z ω else 0)
      ≤ Real.exp (-lam * τ) * (∏ i : Fin n, (Z i).expect (fun a => Real.exp (lam * (Z i).val a))) := hmarkov
    _ ≤ Real.exp (-lam * τ) * Real.exp ((lam ^ 2 * V / 2) / (1 - lam * M / 3)) :=
        mul_le_mul_of_nonneg_left hmgf_prod (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-(τ ^ 2) / (2 * (V + M * τ / 3))) := hcomb

/-- Negating each finite random variable preserves weights, zero mean, `|·| ≤ M`, and variance. -/
def negRV (Z : FinRV) : FinRV where
  α := Z.α
  fintype := Z.fintype
  p := Z.p
  val := fun a => -(Z.val a)
  p_nonneg := Z.p_nonneg
  p_sum := Z.p_sum

/-- **Full Two-Sided Bernstein Sub-Gaussian Tail Bound (`bernstein_tail_bound`)**:
    For independent zero-mean bounded random variables `Z_i` (`E[Z_i] = 0`, `|Z_i| ≤ M`,
    `∑ Var(Z_i) ≤ V`, `V > 0`, `M ≥ 0`, `τ ≥ 0`):
    `Pr[|∑ Z_i| ≥ τ] ≤ 2 * Real.exp (-τ^2 / (2 * (V + M * τ / 3)))`. -/
theorem bernstein_tail_bound {n : ℕ} (Z : Fin n → FinRV) {M V τ : ℝ}
    (hM : 0 ≤ M) (hV : 0 < V) (hτ : 0 ≤ τ)
    (hmean : ∀ i, (Z i).expect (Z i).val = 0)
    (hbound : ∀ i a, |(Z i).val a| ≤ M)
    (hvar : (∑ i : Fin n, (Z i).expect (fun a => (Z i).val a ^ 2)) ≤ V) :
    (∑ ω : ProdSpace Z, if τ ≤ |sumRV Z ω| then prodProb Z ω else 0) ≤
      2 * Real.exp (-(τ ^ 2) / (2 * (V + M * τ / 3))) := by
  classical
  have hup := bernstein_upper_tail Z hM hV hτ hmean hbound hvar
  let Zn : Fin n → FinRV := fun i => negRV (Z i)
  have hmeanN : ∀ i, (Zn i).expect (Zn i).val = 0 := by
    intro i; unfold FinRV.expect Zn negRV
    simp only [mul_neg, Finset.sum_neg_distrib, neg_eq_zero]
    exact hmean i
  have hboundN : ∀ i a, |(Zn i).val a| ≤ M := by
    intro i a; simpa [Zn, negRV, abs_neg] using hbound i a
  have hvarN : (∑ i : Fin n, (Zn i).expect (fun a => (Zn i).val a ^ 2)) ≤ V := by
    have heq : (∑ i : Fin n, (Zn i).expect (fun a => (Zn i).val a ^ 2))
        = (∑ i : Fin n, (Z i).expect (fun a => (Z i).val a ^ 2)) := by
      apply Finset.sum_congr rfl; intro i _
      unfold FinRV.expect Zn negRV
      apply Finset.sum_congr rfl; intro a _
      simp
    rw [heq]; exact hvar
  have hlo := bernstein_upper_tail Zn hM hV hτ hmeanN hboundN hvarN
  have hlo' : (∑ ω : ProdSpace Z, if τ ≤ -sumRV Z ω then prodProb Z ω else 0) ≤
      Real.exp (-(τ ^ 2) / (2 * (V + M * τ / 3))) := by
    have heq : (∑ ω : ProdSpace Z, if τ ≤ -sumRV Z ω then prodProb Z ω else 0)
        = (∑ ω : ProdSpace Zn, if τ ≤ sumRV Zn ω then prodProb Zn ω else 0) := by
      apply Finset.sum_congr rfl
      intro ω _
      have hs : sumRV Zn ω = -sumRV Z ω := by
        simp [sumRV, Zn, negRV, Finset.sum_neg_distrib]
      have hp : prodProb Zn ω = prodProb Z ω := rfl
      rw [hs, hp]
    rw [heq]; exact hlo
  have hunion :
      (∑ ω : ProdSpace Z, if τ ≤ |sumRV Z ω| then prodProb Z ω else 0) ≤
        (∑ ω : ProdSpace Z, if τ ≤ sumRV Z ω then prodProb Z ω else 0) +
        (∑ ω : ProdSpace Z, if τ ≤ -sumRV Z ω then prodProb Z ω else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ω _
    have hnn := prodProb_nonneg Z ω
    by_cases h1 : τ ≤ sumRV Z ω <;> by_cases h2 : τ ≤ -sumRV Z ω
    · have habs : τ ≤ |sumRV Z ω| := le_trans h1 (le_abs_self _)
      simp only [h1, h2, habs, ↓reduceIte]; linarith
    · have habs : τ ≤ |sumRV Z ω| := le_trans h1 (le_abs_self _)
      simp only [h1, h2, habs, ↓reduceIte]; linarith
    · have habs : τ ≤ |sumRV Z ω| := le_trans h2 (neg_le_abs _)
      simp only [h1, h2, habs, ↓reduceIte]; linarith
    · have habs : ¬ (τ ≤ |sumRV Z ω|) := by
        intro ha
        rcases le_abs.mp ha with h | h
        · exact h1 h
        · exact h2 h
      simp only [h1, h2, habs, ↓reduceIte]; linarith
  linarith

/-! ## 3. Bridge from Mathlib-Free `bernsteinTailBelow` Certificates to Real `2^(-targetBits)` Bounds -/

/-- `Real.log 2 < 693147181 / 1000000000` (from Mathlib's `Real.log_two_lt_d9`). -/
theorem log_two_lt_ln2Hi : Real.log 2 < (ln2HiNum : ℝ) / (ln2HiDen : ℝ) := by
  have h := Real.log_two_lt_d9
  unfold ln2HiNum ln2HiDen
  norm_num at h ⊢
  linarith

/-- **Certified Bridge (`bernstein_tail_le_two_pow_neg_of_cert`)**:
    Whenever the Mathlib-free integer certificate `bernsteinTailBelow vNum vDen mNum mDen tau targetBits`
    holds (with `vNum > 0`), the real Bernstein tail bound satisfies
    `2 * exp(-τ^2 / (2 * (V + M * τ / 3))) ≤ (2 : ℝ) ^ (-(targetBits : ℝ))`! -/
theorem bernstein_tail_le_two_pow_neg_of_cert {vNum vDen mNum mDen tau targetBits : ℕ}
    (hvPos : 0 < vNum)
    (hcert : bernsteinTailBelow vNum vDen mNum mDen tau targetBits) :
    let V : ℝ := (vNum : ℝ) / (vDen : ℝ)
    let M : ℝ := (mNum : ℝ) / (mDen : ℝ)
    2 * Real.exp (-((tau : ℝ) ^ 2) / (2 * (V + M * (tau : ℝ) / 3))) ≤
      (2 : ℝ) ^ (-(targetBits : ℝ)) := by
  intro V M
  have hvDenPos : (0 : ℝ) < (vDen : ℝ) := Nat.cast_pos.mpr hcert.1
  have hmDenPos : (0 : ℝ) < (mDen : ℝ) := Nat.cast_pos.mpr hcert.2.1
  have hVpos : 0 < V := div_pos (Nat.cast_pos.mpr hvPos) hvDenPos
  have hMnn : 0 ≤ M := div_nonneg (Nat.cast_nonneg mNum) (le_of_lt hmDenPos)
  have hden : 0 < V + M * (tau : ℝ) / 3 := by positivity
  have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hln2_lt := log_two_lt_ln2Hi
  -- Cast the exact integer certificate to `ℝ`.
  have hcast :
      (2 : ℝ) * ((targetBits : ℝ) + 1) * (ln2HiNum : ℝ) *
        (3 * (vNum : ℝ) * (mDen : ℝ) + (mNum : ℝ) * (tau : ℝ) * (vDen : ℝ))
      ≤ 3 * (vDen : ℝ) * (mDen : ℝ) * (ln2HiDen : ℝ) * ((tau : ℝ) * (tau : ℝ)) := by
    exact_mod_cast hcert.2.2
  have hlnDenPos : (0 : ℝ) < (ln2HiDen : ℝ) := by unfold ln2HiDen; norm_num
  have hVM_eq : V + M * (tau : ℝ) / 3
      = (3 * (vNum : ℝ) * (mDen : ℝ) + (mNum : ℝ) * (tau : ℝ) * (vDen : ℝ)) /
        (3 * (vDen : ℝ) * (mDen : ℝ)) := by
    dsimp only [V, M]; field_simp
  have hratio : ((targetBits : ℝ) + 1) * Real.log 2 ≤ (tau : ℝ) ^ 2 / (2 * (V + M * (tau : ℝ) / 3)) := by
    have hstep1 : ((targetBits : ℝ) + 1) * Real.log 2 ≤ ((targetBits : ℝ) + 1) * ((ln2HiNum : ℝ) / (ln2HiDen : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hln2_lt) (by positivity)
    have hstep2 : ((targetBits : ℝ) + 1) * ((ln2HiNum : ℝ) / (ln2HiDen : ℝ))
        ≤ (tau : ℝ) ^ 2 / (2 * (V + M * (tau : ℝ) / 3)) := by
      rw [le_div_iff₀ (by linarith : 0 < 2 * (V + M * (tau : ℝ) / 3)), hVM_eq]
      have hprodPos : (0 : ℝ) < (ln2HiDen : ℝ) * (3 * (vDen : ℝ) * (mDen : ℝ)) := by positivity
      have hrew : ((targetBits : ℝ) + 1) * ((ln2HiNum : ℝ) / (ln2HiDen : ℝ)) *
            (2 * ((3 * (vNum : ℝ) * (mDen : ℝ) + (mNum : ℝ) * (tau : ℝ) * (vDen : ℝ)) /
              (3 * (vDen : ℝ) * (mDen : ℝ))))
          = (2 * ((targetBits : ℝ) + 1) * (ln2HiNum : ℝ) *
              (3 * (vNum : ℝ) * (mDen : ℝ) + (mNum : ℝ) * (tau : ℝ) * (vDen : ℝ))) /
            ((ln2HiDen : ℝ) * (3 * (vDen : ℝ) * (mDen : ℝ))) := by ring
      rw [hrew, div_le_iff₀ hprodPos]
      nlinarith
    exact le_trans hstep1 hstep2
  -- Convert `exp(-x)` bound to `2^(-targetBits)`: `2 * exp(-((targetBits + 1) * ln 2)) = 2^(-targetBits)`.
  have h2eq : (2 : ℝ) * Real.exp (-(((targetBits : ℝ) + 1) * Real.log 2)) = (2 : ℝ) ^ (-(targetBits : ℝ)) := by
    rw [Real.rpow_def_of_pos two_pos]
    nth_rw 1 [← Real.exp_log two_pos]
    rw [← Real.exp_add]
    congr 1; ring
  have hexp_le : Real.exp (-((tau : ℝ) ^ 2) / (2 * (V + M * (tau : ℝ) / 3)))
      ≤ Real.exp (-(((targetBits : ℝ) + 1) * Real.log 2)) := by
    apply Real.exp_le_exp.mpr
    have hneg : -((tau : ℝ) ^ 2) / (2 * (V + M * (tau : ℝ) / 3))
        = -((tau : ℝ) ^ 2 / (2 * (V + M * (tau : ℝ) / 3))) := by ring
    linarith
  linarith [mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 2)]

/-- **End-to-End Real Bernstein Decryption-Noise Failure Bound for Every Deployed Row**:
    For ANY deployed `Standard128` (`perEntryBits = 80`) or `Everyday80` (`perEntryBits = 52`) row `r`
    and any `r.k` independent zero-mean noise-weight terms `Z_i` with `|Z_i| ≤ 3 * r.L` and
    `∑ Var(Z_i) ≤ (3 / 4) * r.colL2Sq`, the probability that `|∑ Z_i| ≥ r.tau` is strictly
    `≤ 2 ^ (-(r.perEntryBits : ℝ))` (`≤ 2^-80` for `Standard128`, `≤ 2^-52` for `Everyday80`). -/
theorem deployed_row_real_bernstein_bound (r : DeployedRow) (hv : r.Valid) (hk : 0 < r.k) (hL : 0 < r.L)
    (Z : Fin r.k → FinRV)
    (hmean : ∀ i, (Z i).expect (Z i).val = 0)
    (hbound : ∀ i a, |(Z i).val a| ≤ (3 * r.L : ℕ))
    (hvar : (∑ i : Fin r.k, (Z i).expect (fun a => (Z i).val a ^ 2)) ≤ ((3 * r.colL2Sq : ℕ) : ℝ) / 4) :
    (∑ ω : ProdSpace Z, if (r.tau : ℝ) ≤ |sumRV Z ω| then prodProb Z ω else 0) ≤
      (2 : ℝ) ^ (-(r.perEntryBits : ℝ)) := by
  have hcert : bernsteinTailBelow (3 * r.colL2Sq) 4 (3 * r.L) 1 r.tau r.perEntryBits :=
    hv.2.2.2.2.2.2.2.1
  have hvPos : 0 < 3 * r.colL2Sq := by
    unfold DeployedRow.colL2Sq
    have : 0 < r.L * r.L := Nat.mul_pos hL hL
    have : 0 < r.k * (r.L * r.L) := Nat.mul_pos hk this
    omega
  have hVpos : (0 : ℝ) < ((3 * r.colL2Sq : ℕ) : ℝ) / 4 := by
    have : (0 : ℝ) < ((3 * r.colL2Sq : ℕ) : ℝ) := Nat.cast_pos.mpr hvPos
    linarith
  have hMnn : (0 : ℝ) ≤ (3 * r.L : ℕ) := Nat.cast_nonneg _
  have hτnn : (0 : ℝ) ≤ (r.tau : ℝ) := Nat.cast_nonneg _
  have htail := bernstein_tail_bound Z hMnn hVpos hτnn hmean hbound hvar
  have hbridge := bernstein_tail_le_two_pow_neg_of_cert hvPos hcert
  have hM1 : ((3 * r.L : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = ((3 * r.L : ℕ) : ℝ) := by simp
  rw [hM1] at hbridge
  exact le_trans htail hbridge

/-- Concrete real-number instantiation on `std128_k17408_l127` (`≤ 2^-80` per entry)
    and `ev80_k17408_l1` (`≤ 2^-52` per entry). -/
theorem deployed_std128_k17408_l127_real_tail :
    2 * Real.exp (-((std128_k17408_l127.tau : ℝ) ^ 2) /
      (2 * (((3 * std128_k17408_l127.colL2Sq : ℕ) : ℝ) / 4 +
            ((3 * std128_k17408_l127.L : ℕ) : ℝ) * (std128_k17408_l127.tau : ℝ) / 3)))
      ≤ (2 : ℝ) ^ (-(80 : ℝ)) := by
  have hv := (all_standard128_rows_valid std128_k17408_l127 (by simp [allStandard128Rows])).1
  have h := bernstein_tail_le_two_pow_neg_of_cert (by decide) hv.2.2.2.2.2.2.2.1
  have hb : (std128_k17408_l127.perEntryBits : ℝ) = (80 : ℝ) := by
    show ((80 : ℕ) : ℝ) = (80 : ℝ); norm_num
  simpa [hb] using h

theorem deployed_ev80_k17408_l1_real_tail :
    2 * Real.exp (-((ev80_k17408_l1.tau : ℝ) ^ 2) /
      (2 * (((3 * ev80_k17408_l1.colL2Sq : ℕ) : ℝ) / 4 +
            ((3 * ev80_k17408_l1.L : ℕ) : ℝ) * (ev80_k17408_l1.tau : ℝ) / 3)))
      ≤ (2 : ℝ) ^ (-(52 : ℝ)) := by
  have hv := (all_everyday80_single_prime_rows_valid ev80_k17408_l1 (by simp [allEveryday80SinglePrimeRows])).1
  have h := bernstein_tail_le_two_pow_neg_of_cert (by decide) hv.2.2.2.2.2.2.2.1
  have hb : (ev80_k17408_l1.perEntryBits : ℝ) = (52 : ℝ) := by
    show ((52 : ℕ) : ℝ) = (52 : ℝ); norm_num
  simpa [hb] using h

end HfhssReal.Bernstein

/-- info: 'HfhssReal.Bernstein.exp_le_bernstein_quad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HfhssReal.Bernstein.exp_le_bernstein_quad

/-- info: 'HfhssReal.Bernstein.bernstein_tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HfhssReal.Bernstein.bernstein_tail_bound

/-- info: 'HfhssReal.Bernstein.bernstein_tail_le_two_pow_neg_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HfhssReal.Bernstein.bernstein_tail_le_two_pow_neg_of_cert

/-- info: 'HfhssReal.Bernstein.deployed_row_real_bernstein_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HfhssReal.Bernstein.deployed_row_real_bernstein_bound

/-- info: 'HfhssReal.Bernstein.deployed_std128_k17408_l127_real_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HfhssReal.Bernstein.deployed_std128_k17408_l127_real_tail

/-- info: 'HfhssReal.Bernstein.deployed_ev80_k17408_l1_real_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HfhssReal.Bernstein.deployed_ev80_k17408_l1_real_tail
