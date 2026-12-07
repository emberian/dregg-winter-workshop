import Dsig.Crypto.PadsInterpolation

/-!
# `Dsig.Crypto.CosetZkBaseFold`

Machine-checked foundations for **Disjoint-Coset Interleaved Zero-Knowledge BaseFold**
(`crates/dsig-binfield/src/zk_basefold.rs`), closing the deferred pad-independence lemma
(Binius64 Lemma 7.2) and formalizing the Protocol 7.1 interleaved mask fold:

1. **Refutation of unshifted LCH pad independence (`unshifted_eval_at_zero_leaks_word0`)**:
   On the unshifted linear subspace `U^(0) = span(β_0, …, β_{d0 - 1})`, `0 ∈ U^(0)` forces every
   normalized subspace polynomial `W_hat_j(0) = 0` (`j ≥ 0`), hence every non-constant novel-basis
   polynomial `X_S(0) = 0` (`S > 0`). Thus evaluating the binary Möbius transform `mobius m P` at
   `α = 0` yields `P 0` verbatim, so any upper-subcube pad `R` (`R 0 = 0`) contributes `0` at `α = 0`
   and leaks `P 0` in cleartext.

2. **Upper-subcube Möbius factorization & disjoint coset non-vanishing
   (`disjoint_coset_prefactor_nonzero`)**:
   For an upper pad subcube `P_r = {y < 2^m : ∀ j ∈ [κ, m), y.testBit j = true} = [2^m - 2^κ, 2^m)`,
   a table `P` supported on `P_r` preserves its support under `mobius m`, and its LCH evaluation
   factors as `upperPrefactor β m κ α * lchEval β κ (mobius κ r) α`, where
   `upperPrefactor β m κ α = ∏_{j = κ}^{m - 1} W_hat_j(α)`. On any disjoint affine coset
   `shift + U_{d0}` (`shift ∉ U_{d0}`, `m ≤ d0`), every coset point avoids every subspace `U_j`
   (`j ≤ d0`), making `upperPrefactor` strictly nonzero everywhere on the coset.

3. **Surjectivity of the upper-subcube pad restriction (`coset_pad_restriction_surjective`)**:
   Over any characteristic-2 field `F`, `mobius κ` is an involution on `< 2^κ` and the normalized
   novel basis `{X_hat_S}_{S < 2^κ}` is degree-triangular with nonzero leading coefficients.
   Combining Newton interpolation (`PadsInterpolation.interpolate`) with
   `disjoint_coset_prefactor_nonzero`, for every set of `q ≤ 2^κ` distinct coset points and every
   target vector `v`, there exists a pad table `P` supported strictly on `P_r` opening to `v`
   (closing Binius64 Lemma 7.2). Instantiated concretely on both `GF2_64` and `BinExt320` for both
   `shift = X^{d0}` (`d0 < 64`) and `shift = X^{63}` (`d0 ≤ 63`).

4. **Protocol 7.1 interleaved mask fold (`interleaved_mask_fold_bijection`,
   `interleaved_mask_fold_affine_soundness`) & trace-zero soundness**:
   For any `γ ≠ 0`, `ω ↦ (1 - γ) M + γ ω` (in char 2: `(1 + γ) M + γ ω`) is a bijection with
   explicit two-sided inverse; and whenever `⟨M, T⟩ ≠ s`, the affine error
   `(1 - γ)(⟨M, T⟩ - s) + γ(⟨ω, T⟩ - s') = 0` has at most one root `γ ∈ F`.
-/

namespace Dsig.Crypto.CosetZkBaseFold

set_option autoImplicit false
set_option Elab.async false

open Lean.Grind
open Dsig.Crypto.ZkSumcheckChar2 (psum psum_add psum_sub psum_mul_left psum_congr psum_single
  pprod pprod_congr pprod_tail_one)
open Dsig.Crypto.PadsInterpolation (Poly basis InSpan inSpan_of_poly interpolate poly_mono
  subspacePt subspacePoly novelBasis subspacePt_eq_psum novelBasis_eq_pprod novelBasis_eq_basis
  pprod_ne_zero pprod_eq_zero mul_ne_zero' psum_zero' exists_two_pow_add_lt
  fieldOfLawfulField binExtStdBasis subspacePt_binExtStdBasis subspacePt_binExtStdBasis_inj
  binExt320_two_eq_zero xorLowBits xorLowBits_eq_mod)

/-! ## Arithmetic & `psum` / `pprod` helpers -/

section Helpers

variable {F : Type} [CommRing F]

theorem psum_split (a b : Nat) (f : Nat → F) :
    psum (a + b) f = psum a f + psum b (fun i => f (a + i)) := by
  induction b with
  | zero => simp only [Nat.add_zero, psum]; grind
  | succ b ih =>
      rw [show a + (b + 1) = (a + b) + 1 from rfl, psum, ih, psum]
      grind

theorem pprod_split (a b : Nat) (f : Nat → F) :
    pprod (a + b) f = pprod a f * pprod b (fun i => f (a + i)) := by
  induction b with
  | zero => simp only [Nat.add_zero, pprod]; grind
  | succ b ih =>
      rw [show a + (b + 1) = (a + b) + 1 from rfl, pprod, ih, pprod]
      grind

theorem pprod_mul (n : Nat) (f g : Nat → F) :
    pprod n (fun i => f i * g i) = pprod n f * pprod n g := by
  induction n with
  | zero => simp only [pprod]; grind
  | succ n ih => simp only [pprod, ih]; grind

theorem psum_zero_of (n : Nat) (f : Nat → F) (h : ∀ i, i < n → f i = 0) : psum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [psum, ih (fun i hi => h i (by omega)), h n (Nat.lt_succ_self n)]
      grind

end Helpers

/-! ## Normalized Lin–Chung–Han novel basis, Möbius transform & unshifted leakage -/

section NormalizedLch

variable {F : Type} [Field F]

/-- Normalized Lin–Chung–Han subspace polynomial `W_hat_j(X) = W_j(X) / W_j(β_j)`. -/
def normSubspacePoly (β : Nat → F) (j : Nat) (X : F) : F :=
  subspacePoly β j X * (subspacePoly β j (β j))⁻¹

/-- Normalized novel-basis polynomial `X_hat_S(X) = ∏_{b : S.testBit b} W_hat_b(X)`. -/
def normNovelBasis (β : Nat → F) (S : Nat) (X : F) : F :=
  pprod S (fun b => if S.testBit b then normSubspacePoly β b X else 1)

/-- Normalization scalar relating `normNovelBasis` to monic `novelBasis`:
`X_hat_S(X) = normScale β S * X_S(X)`. -/
def normScale (β : Nat → F) (S : Nat) : F :=
  pprod S (fun b => if S.testBit b then (subspacePoly β b (β b))⁻¹ else 1)

/-- Evaluate `2^m` normalized novel-basis coefficients `c` at `α`. -/
def lchEval (β : Nat → F) (m : Nat) (c : Nat → F) (α : F) : F :=
  psum (2 ^ m) (fun S => c S * normNovelBasis β S α)

/-- Binary Möbius (zeta) transform over `{0, 1}^m`: `mobius m P S = Σ_{y < 2^m, (y &&& S) = y} P y`. -/
def mobius (m : Nat) (P : Nat → F) (S : Nat) : F :=
  psum (2 ^ m) (fun y => if (y &&& S) == y then P y else 0)

theorem normNovelBasis_eq_pprod (β : Nat → F) {S m : Nat} (hS : S < 2 ^ m) (X : F) :
    normNovelBasis β S X = pprod m (fun b => if S.testBit b then normSubspacePoly β b X else 1) := by
  unfold normNovelBasis
  let f : Nat → F := fun b => if S.testBit b then normSubspacePoly β b X else 1
  change pprod S f = pprod m f
  have hf_S : ∀ b, S ≤ b → f b = 1 := fun b hb => by
    have hlt : S < 2 ^ b := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) hb)
    simp [f, Nat.testBit_lt_two_pow hlt]
  have hf_m : ∀ b, m ≤ b → f b = 1 := fun b hb => by
    have hlt : S < 2 ^ b := Nat.lt_of_lt_of_le hS (Nat.pow_le_pow_right (by decide) hb)
    simp [f, Nat.testBit_lt_two_pow hlt]
  by_cases hSm : S ≤ m
  · rw [show m = S + (m - S) by omega, pprod_tail_one S f hf_S (m - S)]
  · rw [show S = m + (S - m) by omega, pprod_tail_one m f hf_m (S - m)]

theorem normNovelBasis_eq_scale_mul_novelBasis (β : Nat → F) (S : Nat) (X : F) :
    normNovelBasis β S X = normScale β S * novelBasis β S X := by
  unfold normNovelBasis normScale novelBasis
  rw [← pprod_mul]
  refine pprod_congr S _ _ fun b _ => ?_
  by_cases hb : S.testBit b = true
  · simp only [hb, ↓reduceIte, normSubspacePoly]; grind
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]; grind

theorem normScale_ne_zero (β : Nat → F) {S m : Nat} (hS : S < 2 ^ m)
    (hnorm : ∀ b, b < m → subspacePoly β b (β b) ≠ 0) :
    normScale β S ≠ 0 := by
  unfold normScale
  let f : Nat → F := fun b => if S.testBit b then (subspacePoly β b (β b))⁻¹ else 1
  have hf_S : ∀ b, S ≤ b → f b = 1 := fun b hb => by
    have hlt : S < 2 ^ b := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) hb)
    simp [f, Nat.testBit_lt_two_pow hlt]
  have hf_m : ∀ b, m ≤ b → f b = 1 := fun b hb => by
    have hlt : S < 2 ^ b := Nat.lt_of_lt_of_le hS (Nat.pow_le_pow_right (by decide) hb)
    simp [f, Nat.testBit_lt_two_pow hlt]
  have heq : pprod S f = pprod m f := by
    by_cases hSm : S ≤ m
    · rw [show m = S + (m - S) by omega, pprod_tail_one S f hf_S (m - S)]
    · rw [show S = m + (S - m) by omega, pprod_tail_one m f hf_m (S - m)]
  change pprod S f ≠ 0
  rw [heq]
  refine pprod_ne_zero f m fun b hb => ?_
  dsimp only [f]
  by_cases htb : S.testBit b = true
  · simp only [htb, ↓reduceIte]
    intro hinv
    have h1 := Field.mul_inv_cancel (hnorm b hb)
    rw [hinv] at h1
    have h01 : (0 : F) = 1 := by grind
    exact Field.zero_ne_one h01
  · simp only [htb, Bool.false_eq_true, ↓reduceIte]
    exact fun h => Field.zero_ne_one h.symm

theorem mobius_add (m : Nat) (P Q : Nat → F) (S : Nat) :
    mobius m (fun y => P y + Q y) S = mobius m P S + mobius m Q S := by
  unfold mobius
  rw [← psum_add]
  refine psum_congr (2 ^ m) _ _ fun y _ => ?_
  by_cases h : (y &&& S) == y
  · simp [h]
  · simp [h]; grind

theorem mobius_zero (m : Nat) (P : Nat → F) : mobius m P 0 = P 0 := by
  unfold mobius
  have h1 : psum (2 ^ m) (fun y => if (y &&& 0) == y then P y else 0) =
      psum (2 ^ m) (fun y => if y = 0 then P y else 0) := by
    refine psum_congr (2 ^ m) _ _ fun y _ => ?_
    by_cases hy : y = 0
    · subst hy; simp
    · simp [hy, Ne.symm hy]
  rw [h1, psum_single]
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  simp [hpos]

theorem subspacePt_zero (β : Nat → F) : subspacePt β 0 = 0 := rfl

theorem subspacePoly_at_zero (β : Nat → F) (j : Nat) : subspacePoly β j 0 = 0 := by
  unfold subspacePoly
  exact pprod_eq_zero _ 0 (by rw [subspacePt_zero]; grind) (2 ^ j) (Nat.two_pow_pos j)

theorem normSubspacePoly_at_zero (β : Nat → F) (j : Nat) : normSubspacePoly β j 0 = 0 := by
  unfold normSubspacePoly
  rw [subspacePoly_at_zero]
  grind

theorem normNovelBasis_zero (β : Nat → F) (α : F) : normNovelBasis β 0 α = 1 := rfl

theorem normNovelBasis_pos_at_zero (β : Nat → F) {S : Nat} (hS : 0 < S) :
    normNovelBasis β S 0 = 0 := by
  obtain ⟨l, r, hr, hSe⟩ := exists_two_pow_add_lt S hS
  have hlt : l < S := by
    have := Nat.lt_two_pow_self (n := l)
    omega
  have hbit : S.testBit l = true := by
    rw [hSe, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hr]; rfl
  unfold normNovelBasis
  exact pprod_eq_zero _ l (by simp [hbit, normSubspacePoly_at_zero]) S hlt

/-- **Refutation of unshifted Binius64 Lemma 7.2 at `α = 0`.**
Evaluating the LCH encoding of `mobius m P` at `α = 0` yields `P 0` verbatim. -/
theorem unshifted_eval_at_zero_leaks_word0 (β : Nat → F) (m : Nat) (P : Nat → F) :
    lchEval β m (mobius m P) 0 = P 0 := by
  unfold lchEval
  have hsingle : psum (2 ^ m) (fun S => mobius m P S * normNovelBasis β S 0) =
      psum (2 ^ m) (fun S => if S = 0 then mobius m P S * normNovelBasis β S 0 else 0) := by
    refine psum_congr (2 ^ m) _ _ fun S _ => ?_
    by_cases hS : S = 0
    · simp [hS]
    · simp only [hS, ↓reduceIte]
      rw [normNovelBasis_pos_at_zero β (by omega)]
      grind
  rw [hsingle, psum_single]
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  simp only [hpos, ↓reduceIte, normNovelBasis_zero, mobius_zero]
  grind

/-- Any pad `R` with `R 0 = 0` (such as any pad placed in upper slack `P_r` with `κ < m`)
contributes `0` at `α = 0` on the unshifted linear domain, leaking `D 0` in cleartext. -/
theorem unshifted_upper_pad_leaks_word0 (β : Nat → F) (m : Nat) (D R : Nat → F) (hR0 : R 0 = 0) :
    lchEval β m (mobius m (fun y => D y + R y)) 0 = D 0 := by
  rw [unshifted_eval_at_zero_leaks_word0, hR0]
  grind

/-! ## Upper Pad Subcube `P_r`, Möbius Involution & Factorization -/

/-- The bitmask of the upper `m - κ` variables (`bits κ .. m - 1` all set to `1`), equal to `2^m - 2^κ`. -/
def hiMask (m κ : Nat) : Nat := (2 ^ (m - κ) - 1) * 2 ^ κ

/-- Membership in the upper pad subcube `P_r = {y ∈ {0,1}^m : y_κ = … = y_{m-1} = 1}`. -/
def inUpperSubcube (m κ y : Nat) : Prop :=
  y < 2 ^ m ∧ ∀ j, κ ≤ j → j < m → y.testBit j = true

/-- Table supported strictly on the upper pad subcube `P_r`, holding `r y_lo` at `hiMask m κ + y_lo`. -/
def padTable (m κ : Nat) (r : Nat → F) (y : Nat) : F :=
  if hiMask m κ ≤ y ∧ y < 2 ^ m then r (y - hiMask m κ) else 0

theorem hiMask_add_two_pow {m κ : Nat} (hκ : κ ≤ m) : hiMask m κ + 2 ^ κ = 2 ^ m := by
  unfold hiMask
  have hpos : 1 ≤ 2 ^ (m - κ) := Nat.two_pow_pos (m - κ)
  have hmul : (2 ^ (m - κ) - 1) * 2 ^ κ + 1 * 2 ^ κ = 2 ^ (m - κ) * 2 ^ κ := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hpos]
  rw [Nat.one_mul] at hmul
  rw [hmul, ← Nat.pow_add, show m - κ + κ = m by omega]

/-- Bit `j` of `q * 2^κ + yLo` when `yLo < 2^κ`. -/
theorem testBit_mul_two_pow_add {q κ yLo j : Nat} (hy : yLo < 2 ^ κ) :
    (q * 2 ^ κ + yLo).testBit j = if j < κ then yLo.testBit j else q.testBit (j - κ) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hj : j < κ
  · simp only [hj, ↓reduceIte]
    have hpow : 2 ^ κ = 2 ^ (κ - j) * 2 ^ j := by
      rw [← Nat.pow_add, show κ - j + j = κ by omega]
    have hdiv : (q * 2 ^ κ + yLo) / 2 ^ j = q * 2 ^ (κ - j) + yLo / 2 ^ j := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (q * 2 ^ (κ - j)) (2 ^ j),
        Nat.mul_add_div (Nat.two_pow_pos j)]
    have heven : 2 ^ (κ - j) = 2 * 2 ^ (κ - j - 1) := by
      calc 2 ^ (κ - j) = 2 ^ ((κ - j - 1) + 1) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ (κ - j - 1) * 2 := Nat.pow_succ _ _
        _ = 2 * 2 ^ (κ - j - 1) := Nat.mul_comm _ _
    rw [hdiv, heven, Nat.and_comm 1 _, Nat.and_comm 1 _, Nat.and_one_is_mod, Nat.and_one_is_mod]
    have hmod : (q * (2 * 2 ^ (κ - j - 1)) + yLo / 2 ^ j) % 2 = (yLo / 2 ^ j) % 2 := by
      rw [show q * (2 * 2 ^ (κ - j - 1)) = 2 * (q * 2 ^ (κ - j - 1)) by
        rw [Nat.mul_left_comm], Nat.mul_add_mod]
    rw [hmod]
  · simp only [hj, ↓reduceIte]
    have hpow : 2 ^ j = 2 ^ κ * 2 ^ (j - κ) := by
      rw [← Nat.pow_add, show κ + (j - κ) = j by omega]
    have hdiv : (q * 2 ^ κ + yLo) / 2 ^ j = q / 2 ^ (j - κ) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm q (2 ^ κ),
        Nat.mul_add_div (Nat.two_pow_pos κ), Nat.div_eq_of_lt hy, Nat.add_zero]
    rw [hdiv]

theorem hiMask_testBit {m κ j : Nat} (hκ : κ ≤ m) :
    (hiMask m κ).testBit j = (decide (κ ≤ j) && decide (j < m)) := by
  unfold hiMask
  have h := testBit_mul_two_pow_add (q := 2 ^ (m - κ) - 1) (κ := κ) (yLo := 0) (j := j) (Nat.two_pow_pos κ)
  rw [Nat.add_zero, Nat.zero_testBit, Nat.testBit_two_pow_sub_one] at h
  rw [h]
  by_cases hj : j < κ
  · have : ¬ κ ≤ j := by omega
    simp [hj, this]
  · have hkj : κ ≤ j := by omega
    by_cases hjm : j < m
    · have : j - κ < m - κ := by omega
      simp [hj, hkj, hjm, this]
    · have : ¬ j - κ < m - κ := by omega
      simp [hj, hkj, hjm, this]

theorem hiMask_add_testBit {m κ yLo j : Nat} (hκ : κ ≤ m) (hy : yLo < 2 ^ κ) :
    (hiMask m κ + yLo).testBit j =
      if j < κ then yLo.testBit j else (decide (κ ≤ j) && decide (j < m)) := by
  unfold hiMask
  rw [testBit_mul_two_pow_add hy, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < κ
  · simp [hj]
  · have hkj : κ ≤ j := by omega
    by_cases hjm : j < m
    · have : j - κ < m - κ := by omega
      simp [hj, hkj, hjm, this]
    · have : ¬ j - κ < m - κ := by omega
      simp [hj, hkj, hjm, this]

theorem hiMask_add_inUpperSubcube {m κ yLo : Nat} (hκ : κ ≤ m) (hy : yLo < 2 ^ κ) :
    inUpperSubcube m κ (hiMask m κ + yLo) := by
  refine ⟨by have := hiMask_add_two_pow hκ; omega, fun j h1 h2 => ?_⟩
  rw [hiMask_add_testBit hκ hy]
  have : ¬ j < κ := by omega
  simp [this, h1, h2]

theorem padTable_zero_outside {m κ : Nat} (hκ : κ ≤ m) (r : Nat → F) (y : Nat)
    (hy : y < 2 ^ m) (hout : ¬ inUpperSubcube m κ y) :
    padTable m κ r y = 0 := by
  unfold padTable
  rcases Nat.lt_or_ge y (hiMask m κ) with hlt | hge
  · have : ¬ (hiMask m κ ≤ y ∧ y < 2 ^ m) := by omega
    simp [this]
  · exfalso
    have hyLo : y - hiMask m κ < 2 ^ κ := by have := hiMask_add_two_pow hκ; omega
    have heq : y = hiMask m κ + (y - hiMask m κ) := by omega
    apply hout
    rw [heq]
    exact hiMask_add_inUpperSubcube hκ hyLo

theorem and_eq_self_upper {m κ yLo sLo : Nat} (hκ : κ ≤ m) (hy : yLo < 2 ^ κ) (hs : sLo < 2 ^ κ) :
    (((hiMask m κ + yLo) &&& (hiMask m κ + sLo)) == (hiMask m κ + yLo)) = ((yLo &&& sLo) == yLo) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < κ
    · have hbit := congrArg (fun n => n.testBit j) h
      rw [Nat.testBit_and, hiMask_add_testBit hκ hy, hiMask_add_testBit hκ hs] at hbit
      simpa [hj, Nat.testBit_and] using hbit
    · have hy0 : yLo.testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [Nat.testBit_and, hy0]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, hiMask_add_testBit hκ hy, hiMask_add_testBit hκ hs]
    by_cases hj : j < κ
    · have hbit := congrArg (fun n => n.testBit j) h
      simpa [hj, Nat.testBit_and] using hbit
    · simp [hj]

theorem mobius_padTable_zero_below {m κ S : Nat} (r : Nat → F) (hS : S < hiMask m κ) :
    mobius m (padTable m κ r) S = 0 := by
  unfold mobius
  refine psum_zero_of (2 ^ m) _ fun y hy => ?_
  by_cases hsub : (y &&& S) == y
  · have hle : y ≤ S := by
      have heq : y &&& S = y := beq_iff_eq.mp hsub
      rw [← heq]
      exact Nat.and_le_right
    have : ¬ (hiMask m κ ≤ y ∧ y < 2 ^ m) := by omega
    simp [hsub, padTable, this]
  · simp [hsub]

theorem mobius_padTable_upper {m κ sLo : Nat} (hκ : κ ≤ m) (r : Nat → F) (hs : sLo < 2 ^ κ) :
    mobius m (padTable m κ r) (hiMask m κ + sLo) = mobius κ r sLo := by
  unfold mobius
  rw [← hiMask_add_two_pow hκ, psum_split]
  have hlow : psum (hiMask m κ)
      (fun y => if (y &&& (hiMask m κ + sLo)) == y then padTable m κ r y else 0) = 0 := by
    refine psum_zero_of (hiMask m κ) _ fun y hy => ?_
    have : ¬ (hiMask m κ ≤ y ∧ y < 2 ^ m) := by omega
    simp [padTable, this]
  rw [hlow]
  have hhi : psum (2 ^ κ)
      (fun yLo => if ((hiMask m κ + yLo) &&& (hiMask m κ + sLo)) == (hiMask m κ + yLo)
        then padTable m κ r (hiMask m κ + yLo) else 0) =
      psum (2 ^ κ) (fun yLo => if (yLo &&& sLo) == yLo then r yLo else 0) := by
    refine psum_congr (2 ^ κ) _ _ fun yLo hy => ?_
    rw [and_eq_self_upper hκ hy hs]
    have hlt : hiMask m κ + yLo < 2 ^ m := by have := hiMask_add_two_pow hκ; omega
    have hge : hiMask m κ ≤ hiMask m κ + yLo := Nat.le_add_right _ _
    simp [padTable, hge, hlt, Nat.add_sub_cancel_left]
  rw [hhi]
  grind

/-! ### Binary Möbius involution in characteristic 2 -/

theorem and_eq_self_low_bit {k y S : Nat} (hy : y < 2 ^ k) (hS : S < 2 ^ k) :
    ((2 ^ k + y &&& S) == 2 ^ k + y) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have hbit := congrArg (fun n => n.testBit k) h
  rw [Nat.testBit_and, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hy,
    Nat.testBit_lt_two_pow hS] at hbit
  simp at hbit

theorem and_eq_self_add_high_left {k y S : Nat} (hy : y < 2 ^ k) (hS : S < 2 ^ k) :
    ((y &&& (2 ^ k + S)) == y) = ((y &&& S) == y) := by
  have hbit_high : ∀ b, (2 ^ k + S).testBit b = if b < k then S.testBit b else decide (b = k) := by
    intro b
    have h := testBit_mul_two_pow_add (q := 1) (κ := k) (yLo := S) (j := b) hS
    rw [Nat.one_mul] at h
    rw [h]
    by_cases hb : b < k
    · simp [hb]
    · simp only [hb, ↓reduceIte]
      by_cases hbk : b = k
      · subst hbk; simp
      · have hpos : 0 < b - k := by omega
        have hlt : (1 : Nat) < 2 ^ (b - k) := by
          have : 2 ^ 1 ≤ 2 ^ (b - k) := Nat.pow_le_pow_right (by decide) hpos
          omega
        simp [hbk, Nat.testBit_lt_two_pow hlt]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor <;> intro h <;> apply Nat.eq_of_testBit_eq <;> intro b
  · have hb := congrArg (fun n => n.testBit b) h
    by_cases hbk : b < k
    · rw [Nat.testBit_and, hbit_high b] at hb
      simpa [hbk, Nat.testBit_and] using hb
    · have hy0 : y.testBit b = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [Nat.testBit_and, hy0]
  · have hb := congrArg (fun n => n.testBit b) h
    by_cases hbk : b < k
    · rw [Nat.testBit_and, hbit_high b]
      simpa [hbk, Nat.testBit_and] using hb
    · have hy0 : y.testBit b = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [Nat.testBit_and, hy0]

theorem and_eq_self_add_high_both {k y S : Nat} (hy : y < 2 ^ k) (hS : S < 2 ^ k) :
    (((2 ^ k + y) &&& (2 ^ k + S)) == (2 ^ k + y)) = ((y &&& S) == y) := by
  have h := and_eq_self_upper (m := k + 1) (κ := k) (Nat.le_succ k) hy hS
  have hmask : hiMask (k + 1) k = 2 ^ k := by
    simp [hiMask]
  rwa [hmask] at h

theorem mobius_succ_low {k S : Nat} (f : Nat → F) (hS : S < 2 ^ k) :
    mobius (k + 1) f S = mobius k f S := by
  unfold mobius
  rw [Nat.pow_succ, Nat.mul_two, psum_split]
  have hhi : psum (2 ^ k) (fun y => if ((2 ^ k + y) &&& S) == (2 ^ k + y) then f (2 ^ k + y) else 0) = 0 := by
    refine psum_zero_of (2 ^ k) _ fun y hy => ?_
    rw [and_eq_self_low_bit hy hS]
    rfl
  rw [hhi]
  grind

theorem mobius_succ_high {k S : Nat} (f : Nat → F) (hS : S < 2 ^ k) :
    mobius (k + 1) f (2 ^ k + S) = mobius k f S + mobius k (fun y => f (2 ^ k + y)) S := by
  unfold mobius
  rw [Nat.pow_succ, Nat.mul_two, psum_split]
  have h1 : psum (2 ^ k) (fun y => if (y &&& (2 ^ k + S)) == y then f y else 0) =
      psum (2 ^ k) (fun y => if (y &&& S) == y then f y else 0) :=
    psum_congr (2 ^ k) _ _ fun y hy => by rw [and_eq_self_add_high_left hy hS]
  have h2 : psum (2 ^ k) (fun y => if ((2 ^ k + y) &&& (2 ^ k + S)) == (2 ^ k + y) then f (2 ^ k + y) else 0) =
      psum (2 ^ k) (fun y => if (y &&& S) == y then f (2 ^ k + y) else 0) :=
    psum_congr (2 ^ k) _ _ fun y hy => by rw [and_eq_self_add_high_both hy hS]
  rw [h1, h2]

theorem mobius_congr (k : Nat) (f g : Nat → F) (S : Nat) (h : ∀ y, y < 2 ^ k → f y = g y) :
    mobius k f S = mobius k g S := by
  unfold mobius
  exact psum_congr (2 ^ k) _ _ fun y hy => by rw [h y hy]

/-- Over any characteristic-2 field, the binary Möbius transform is an involution on `< 2^k`. -/
theorem mobius_involution (h2 : (2 : F) = 0) :
    ∀ (k : Nat) (c : Nat → F) (S : Nat), S < 2 ^ k → mobius k (mobius k c) S = c S
  | 0, c, S, hS => by
      have : S = 0 := by omega
      subst this
      rw [mobius_zero, mobius_zero]
  | k + 1, c, S, hS => by
      by_cases hlow : S < 2 ^ k
      · rw [mobius_succ_low (mobius (k + 1) c) hlow]
        have hcongr : mobius k (mobius (k + 1) c) S = mobius k (mobius k c) S :=
          mobius_congr k _ _ S fun y hy => mobius_succ_low c hy
        rw [hcongr, mobius_involution h2 k c S hlow]
      · have hS' : S - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hS; omega
        have heq : S = 2 ^ k + (S - 2 ^ k) := by omega
        rw [heq, mobius_succ_high (mobius (k + 1) c) hS']
        have hleft : mobius k (mobius (k + 1) c) (S - 2 ^ k) = c (S - 2 ^ k) := by
          have hc : mobius k (mobius (k + 1) c) (S - 2 ^ k) = mobius k (mobius k c) (S - 2 ^ k) :=
            mobius_congr k _ _ (S - 2 ^ k) fun y hy => mobius_succ_low c hy
          rw [hc, mobius_involution h2 k c (S - 2 ^ k) hS']
        have hright : mobius k (fun y => mobius (k + 1) c (2 ^ k + y)) (S - 2 ^ k) =
            c (S - 2 ^ k) + c (2 ^ k + (S - 2 ^ k)) := by
          have hc : mobius k (fun y => mobius (k + 1) c (2 ^ k + y)) (S - 2 ^ k) =
              mobius k (fun y => mobius k c y + mobius k (fun z => c (2 ^ k + z)) y) (S - 2 ^ k) :=
            mobius_congr k _ _ (S - 2 ^ k) fun y hy => mobius_succ_high c hy
          rw [hc, mobius_add, mobius_involution h2 k c (S - 2 ^ k) hS',
            mobius_involution h2 k (fun z => c (2 ^ k + z)) (S - 2 ^ k) hS']
        rw [hleft, hright]
        have hself : c (S - 2 ^ k) + c (S - 2 ^ k) = 2 * c (S - 2 ^ k) := by grind
        calc c (S - 2 ^ k) + (c (S - 2 ^ k) + c (2 ^ k + (S - 2 ^ k)))
            = (c (S - 2 ^ k) + c (S - 2 ^ k)) + c (2 ^ k + (S - 2 ^ k)) := by grind
          _ = 2 * c (S - 2 ^ k) + c (2 ^ k + (S - 2 ^ k)) := by rw [hself]
          _ = c (2 ^ k + (S - 2 ^ k)) := by rw [h2]; grind

/-! ### Prefactor factorization of upper-subcube evaluations -/

/-- The upper-subcube prefactor `∏_{j = κ}^{m - 1} W_hat_j(α)`. -/
def upperPrefactor (β : Nat → F) (m κ : Nat) (α : F) : F :=
  pprod (m - κ) (fun t => normSubspacePoly β (κ + t) α)

theorem normNovelBasis_upper_factor (β : Nat → F) {m κ sLo : Nat} (hκ : κ ≤ m) (hs : sLo < 2 ^ κ)
    (α : F) :
    normNovelBasis β (hiMask m κ + sLo) α =
      upperPrefactor β m κ α * normNovelBasis β sLo α := by
  have hlt : hiMask m κ + sLo < 2 ^ m := by have := hiMask_add_two_pow hκ; omega
  rw [normNovelBasis_eq_pprod β hlt α, normNovelBasis_eq_pprod β hs α]
  have hsplit := pprod_split κ (m - κ)
    (fun b => if (hiMask m κ + sLo).testBit b then normSubspacePoly β b α else 1)
  rw [show κ + (m - κ) = m by omega] at hsplit
  rw [hsplit]
  have hlo : pprod κ (fun b => if (hiMask m κ + sLo).testBit b then normSubspacePoly β b α else 1) =
      pprod κ (fun b => if sLo.testBit b then normSubspacePoly β b α else 1) := by
    refine pprod_congr κ _ _ fun b hb => ?_
    rw [hiMask_add_testBit hκ hs]
    simp [hb]
  have hhi : pprod (m - κ)
      (fun t => if (hiMask m κ + sLo).testBit (κ + t) then normSubspacePoly β (κ + t) α else 1) =
      upperPrefactor β m κ α := by
    unfold upperPrefactor
    refine pprod_congr (m - κ) _ _ fun t ht => ?_
    rw [hiMask_add_testBit hκ hs]
    have h1 : ¬ κ + t < κ := by omega
    have h2 : κ ≤ κ + t := Nat.le_add_right κ t
    have h3 : κ + t < m := by omega
    simp [h1, h2, h3]
  rw [hlo, hhi]
  grind

/-- **Upper-subcube LCH factorization**: a table supported on `P_r` evaluates at `α` to
`(∏_{j = κ}^{m - 1} W_hat_j(α)) · g(α)`, where `g` is the degree-`< 2^κ` LCH polynomial of `mobius κ r`. -/
theorem upper_subcube_eval_factorization (β : Nat → F) {m κ : Nat} (hκ : κ ≤ m)
    (r : Nat → F) (α : F) :
    lchEval β m (mobius m (padTable m κ r)) α =
      upperPrefactor β m κ α * lchEval β κ (mobius κ r) α := by
  unfold lchEval
  rw [← hiMask_add_two_pow hκ, psum_split]
  have hlow : psum (hiMask m κ) (fun S => mobius m (padTable m κ r) S * normNovelBasis β S α) = 0 := by
    refine psum_zero_of (hiMask m κ) _ fun S hS => ?_
    rw [mobius_padTable_zero_below r hS]
    grind
  rw [hlow]
  have hhi : psum (2 ^ κ)
      (fun sLo => mobius m (padTable m κ r) (hiMask m κ + sLo) *
        normNovelBasis β (hiMask m κ + sLo) α) =
      upperPrefactor β m κ α * psum (2 ^ κ) (fun sLo => mobius κ r sLo * normNovelBasis β sLo α) := by
    rw [← psum_mul_left]
    refine psum_congr (2 ^ κ) _ _ fun sLo hs => ?_
    rw [mobius_padTable_upper hκ r hs, normNovelBasis_upper_factor β hκ hs α]
    grind
  rw [hhi]
  grind

/-! ## Disjoint Affine Coset Non-Vanishing (`disjoint_coset_prefactor_nonzero`) -/

/-- Point `u` of the affine coset `shift + U_{d0}` (`u < 2^d0`). -/
def cosetPt (β : Nat → F) (shift : F) (u : Nat) : F :=
  shift + subspacePt β u

theorem subspacePt_two_pow (β : Nat → F) (j : Nat) : subspacePt β (2 ^ j) = β j := by
  have hlt : 2 ^ j < 2 ^ (j + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos j; omega
  rw [subspacePt_eq_psum β hlt]
  have hsingle : psum (j + 1) (fun b => if (2 ^ j).testBit b then β b else 0) =
      psum (j + 1) (fun b => if b = j then β b else 0) := by
    refine psum_congr (j + 1) _ _ fun b _ => ?_
    rw [Nat.testBit_two_pow]
    by_cases hbj : b = j
    · subst hbj; simp
    · simp [hbj, Ne.symm hbj]
  rw [hsingle, psum_single]
  simp

theorem subspacePoly_basis_ne_zero (β : Nat → F) {d0 j : Nat} (hj : j < d0)
    (hinj : ∀ u v, u < 2 ^ d0 → v < 2 ^ d0 → subspacePt β u = subspacePt β v → u = v) :
    subspacePoly β j (β j) ≠ 0 := by
  unfold subspacePoly
  refine pprod_ne_zero _ (2 ^ j) fun k hk hsub => ?_
  have heq : subspacePt β (2 ^ j) = subspacePt β k := by rw [subspacePt_two_pow]; grind
  have h1 : 2 ^ j < 2 ^ d0 := Nat.pow_lt_pow_right (by decide) hj
  have h2 : k < 2 ^ d0 := Nat.lt_trans hk h1
  have := hinj (2 ^ j) k h1 h2 heq
  omega

/-- **Disjoint-coset prefactor non-vanishing.**
Whenever `β_0, …, β_{d0-1}` are `F_2`-linearly independent (`subspacePt β` injective on `< 2^d0`)
and the affine coset `shift + U_{d0}` is disjoint from `U_{d0}` (`∀ u k < 2^d0, shift + U_u ≠ U_k`),
every subspace polynomial `W_j`, every normalized `W_hat_j`, and the upper-subcube prefactor
`∏_{j=κ}^{m-1} W_hat_j` are strictly nonzero at every coset point (`κ ≤ m ≤ d0`). -/
theorem disjoint_coset_prefactor_nonzero (β : Nat → F) (shift : F) {m κ d0 u : Nat}
    (hκ : κ ≤ m) (hm : m ≤ d0) (hu : u < 2 ^ d0)
    (hinj : ∀ a b, a < 2 ^ d0 → b < 2 ^ d0 → subspacePt β a = subspacePt β b → a = b)
    (hdisj : ∀ a b, a < 2 ^ d0 → b < 2 ^ d0 → cosetPt β shift a ≠ subspacePt β b) :
    (∀ j, j ≤ d0 → subspacePoly β j (cosetPt β shift u) ≠ 0) ∧
    (∀ j, j < d0 → normSubspacePoly β j (cosetPt β shift u) ≠ 0) ∧
    upperPrefactor β m κ (cosetPt β shift u) ≠ 0 := by
  have hW : ∀ j, j ≤ d0 → subspacePoly β j (cosetPt β shift u) ≠ 0 := by
    intro j hj
    unfold subspacePoly
    refine pprod_ne_zero _ (2 ^ j) fun k hk hsub => ?_
    have hk_d0 : k < 2 ^ d0 := Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hj)
    exact hdisj u k hu hk_d0 (by grind)
  have hWhat : ∀ j, j < d0 → normSubspacePoly β j (cosetPt β shift u) ≠ 0 := by
    intro j hj
    unfold normSubspacePoly
    have h1 := hW j (by omega)
    have h2 : (subspacePoly β j (β j))⁻¹ ≠ 0 := by
      intro hinv
      have hmul := Field.mul_inv_cancel (subspacePoly_basis_ne_zero β hj hinj)
      rw [hinv] at hmul
      have h01 : (0 : F) = 1 := by grind
      exact Field.zero_ne_one h01
    exact mul_ne_zero' h1 h2
  refine ⟨hW, hWhat, ?_⟩
  unfold upperPrefactor
  exact pprod_ne_zero _ (m - κ) fun t ht => hWhat (κ + t) (by omega)

theorem cosetPt_ne_of_ne (β : Nat → F) (shift : F) {d0 i j : Nat}
    (hinj : ∀ a b, a < 2 ^ d0 → b < 2 ^ d0 → subspacePt β a = subspacePt β b → a = b)
    (hi : i < 2 ^ d0) (hj : j < 2 ^ d0) (hne : i ≠ j) :
    cosetPt β shift i ≠ cosetPt β shift j := by
  intro heq
  unfold cosetPt at heq
  exact hne (hinj i j hi hj (by grind))

/-! ## Closing Binius64 Lemma 7.2 (`coset_pad_restriction_surjective`) -/

/-- **Binius64 Lemma 7.2 (Disjoint-Coset Upper-Subcube Pad Independence).**
Over any characteristic-2 field `F`, for any `κ ≤ m ≤ d0`, any `q ≤ 2^κ` distinct coset points
`cosetPt β shift (qIdx i)` on a disjoint affine coset (`shift ∉ U_{d0}`), and any target vector
`v : Nat → F`, there exists a pad table `P : Nat → F` supported strictly on the upper subcube
`P_r = {y < 2^m : y_κ = … = y_{m-1} = 1}` whose LCH encoding `lchEval β m (mobius m P)` hits `v i`
at every queried coset point `i < q`. -/
theorem coset_pad_restriction_surjective (h2 : (2 : F) = 0) (β : Nat → F) (shift : F)
    {m κ d0 q : Nat} (qIdx : Nat → Nat) (v : Nat → F)
    (hκ : κ ≤ m) (hm : m ≤ d0) (hq : q ≤ 2 ^ κ)
    (hinj : ∀ a b, a < 2 ^ d0 → b < 2 ^ d0 → subspacePt β a = subspacePt β b → a = b)
    (hdisj : ∀ a b, a < 2 ^ d0 → b < 2 ^ d0 → cosetPt β shift a ≠ subspacePt β b)
    (hqIdx : ∀ i, i < q → qIdx i < 2 ^ d0)
    (hqDist : ∀ i j, i < q → j < q → i ≠ j → qIdx i ≠ qIdx j) :
    ∃ P : Nat → F,
      (∀ y, y < 2 ^ m → ¬ inUpperSubcube m κ y → P y = 0) ∧
      ∀ i, i < q → lchEval β m (mobius m P) (cosetPt β shift (qIdx i)) = v i := by
  let x : Nat → F := fun i => cosetPt β shift (qIdx i)
  let w : Nat → F := fun i => upperPrefactor β m κ (x i)
  have hw : ∀ i, i < q → w i ≠ 0 := fun i hi =>
    (disjoint_coset_prefactor_nonzero β shift hκ hm (hqIdx i hi) hinj hdisj).2.2
  have hdist : ∀ i j, i < q → j < q → i ≠ j → x i ≠ x j := fun i j hi hj hij =>
    cosetPt_ne_of_ne β shift hinj (hqIdx i hi) (hqIdx j hj) (hqDist i j hi hj hij)
  -- Step 1: Interpolate `g` of degree `< q ≤ 2^κ` with `g(x_i) = v_i * w_i⁻¹`.
  obtain ⟨g, hg, hgx⟩ := interpolate x (fun i => v i * (w i)⁻¹) q hdist
  -- Step 2: Expand `g` in the monic novel basis `{novelBasis β j}_{j < 2^κ}`.
  obtain ⟨C, _, hlead, hbasis⟩ := novelBasis_eq_basis β
  obtain ⟨p, hp⟩ := inSpan_of_poly C hlead (poly_mono hq hg)
  -- Step 3: Rescale coefficients for the normalized novel basis: `c_j = p_j * (normScale β j)⁻¹`.
  let c : Nat → F := fun j => p j * (normScale β j)⁻¹
  have hnorm : ∀ b, b < d0 → subspacePoly β b (β b) ≠ 0 :=
    fun b hb => subspacePoly_basis_ne_zero β hb hinj
  have hc_eval : ∀ α, lchEval β κ c α = g α := by
    intro α
    rw [hp α]
    unfold lchEval
    refine psum_congr (2 ^ κ) _ _ fun j hj => ?_
    have hj_d0 : j < 2 ^ d0 :=
      Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega))
    have hsc : normScale β j ≠ 0 := normScale_ne_zero β hj_d0 hnorm
    rw [normNovelBasis_eq_scale_mul_novelBasis, hbasis j α]
    have hinv := Field.mul_inv_cancel hsc
    dsimp only [c]
    calc p j * (normScale β j)⁻¹ * (normScale β j * basis C j α)
        = p j * ((normScale β j * (normScale β j)⁻¹) * basis C j α) := by grind
      _ = p j * basis C j α := by rw [hinv]; grind
  -- Step 4: Invert `mobius κ` via involution (`r = mobius κ c`) and embed into `P_r`.
  let r : Nat → F := mobius κ c
  let P : Nat → F := padTable m κ r
  refine ⟨P, fun y hy hout => padTable_zero_outside hκ r y hy hout, fun i hi => ?_⟩
  show lchEval β m (mobius m (padTable m κ r)) (x i) = v i
  rw [upper_subcube_eval_factorization β hκ r (x i)]
  have hmob : lchEval β κ (mobius κ r) (x i) = lchEval β κ c (x i) := by
    unfold lchEval
    refine psum_congr (2 ^ κ) _ _ fun s hs => ?_
    rw [mobius_involution h2 κ c s hs]
  rw [hmob, hc_eval (x i), hgx i hi]
  have hwinv := Field.mul_inv_cancel (hw i hi)
  calc w i * (v i * (w i)⁻¹) = v i * (w i * (w i)⁻¹) := by grind
    _ = v i := by rw [hwinv]; grind

/-- Additive masking corollary: for any data table `D` and any target evaluations `v` on `q ≤ 2^κ`
distinct coset points, there is a pad `P` supported strictly on `P_r` such that `D + P` opens to `v`. -/
theorem coset_pad_masks_arbitrary_data (h2 : (2 : F) = 0) (β : Nat → F) (shift : F)
    {m κ d0 q : Nat} (qIdx : Nat → Nat) (D v : Nat → F)
    (hκ : κ ≤ m) (hm : m ≤ d0) (hq : q ≤ 2 ^ κ)
    (hinj : ∀ a b, a < 2 ^ d0 → b < 2 ^ d0 → subspacePt β a = subspacePt β b → a = b)
    (hdisj : ∀ a b, a < 2 ^ d0 → b < 2 ^ d0 → cosetPt β shift a ≠ subspacePt β b)
    (hqIdx : ∀ i, i < q → qIdx i < 2 ^ d0)
    (hqDist : ∀ i j, i < q → j < q → i ≠ j → qIdx i ≠ qIdx j) :
    ∃ P : Nat → F,
      (∀ y, y < 2 ^ m → ¬ inUpperSubcube m κ y → P y = 0) ∧
      ∀ i, i < q →
        lchEval β m (mobius m (fun y => D y + P y)) (cosetPt β shift (qIdx i)) = v i := by
  obtain ⟨P, hsupp, hhit⟩ := coset_pad_restriction_surjective h2 β shift qIdx
    (fun i => v i - lchEval β m (mobius m D) (cosetPt β shift (qIdx i)))
    hκ hm hq hinj hdisj hqIdx hqDist
  refine ⟨P, hsupp, fun i hi => ?_⟩
  have hlin : lchEval β m (mobius m (fun y => D y + P y)) (cosetPt β shift (qIdx i)) =
      lchEval β m (mobius m D) (cosetPt β shift (qIdx i)) +
      lchEval β m (mobius m P) (cosetPt β shift (qIdx i)) := by
    unfold lchEval
    rw [← psum_add]
    refine psum_congr (2 ^ m) _ _ fun S _ => ?_
    rw [mobius_add]; grind
  rw [hlin, hhit i hi]
  grind

end NormalizedLch

/-! ## Protocol 7.1 Interleaved Mask Fold: Bijection & Affine Soundness -/

section InterleavedMaskFold

variable {F : Type} [Field F]

/-- Linear interpolation fold `M^γ = (1 - γ) M + γ ω`. -/
def lerpFold {ι : Type} (γ : F) (M ω : ι → F) (i : ι) : F :=
  (1 - γ) * M i + γ * ω i

/-- Explicit inverse `ω = γ⁻¹ (G - (1 - γ) M)` for `γ ≠ 0`. -/
def lerpUnfold {ι : Type} (γ : F) (M G : ι → F) (i : ι) : F :=
  γ⁻¹ * (G i - (1 - γ) * M i)

/-- Characteristic-2 form `(1 + γ) M + γ ω`. -/
def lerpFoldChar2 {ι : Type} (γ : F) (M ω : ι → F) (i : ι) : F :=
  (1 + γ) * M i + γ * ω i

theorem lerpFoldChar2_eq_lerpFold {ι : Type} (h2 : (2 : F) = 0) (γ : F) (M ω : ι → F) :
    lerpFoldChar2 γ M ω = lerpFold γ M ω := by
  funext i
  unfold lerpFoldChar2 lerpFold
  have hneg : -γ = γ := by
    have : γ + γ = 2 * γ := by grind
    rw [h2] at this
    grind
  grind

/-- **Protocol 7.1 Mask-Fold Bijection**: for every `γ ≠ 0` and every fixed `M`, the map
`ω ↦ (1 - γ) M + γ ω` (in char 2: `(1 + γ) M + γ ω`) is a bijection with explicit two-sided
inverse `lerpUnfold γ M`. -/
theorem interleaved_mask_fold_bijection {ι : Type} {γ : F} (hγ : γ ≠ 0) (M : ι → F) :
    (∀ ω : ι → F, lerpUnfold γ M (lerpFold γ M ω) = ω) ∧
    (∀ G : ι → F, lerpFold γ M (lerpUnfold γ M G) = G) := by
  have hinv := Field.mul_inv_cancel hγ
  constructor
  · intro ω; funext i
    unfold lerpUnfold lerpFold
    calc γ⁻¹ * ((1 - γ) * M i + γ * ω i - (1 - γ) * M i)
        = (γ * γ⁻¹) * ω i := by grind
      _ = ω i := by rw [hinv]; grind
  · intro G; funext i
    unfold lerpUnfold lerpFold
    calc (1 - γ) * M i + γ * (γ⁻¹ * (G i - (1 - γ) * M i))
        = (1 - γ) * M i + (γ * γ⁻¹) * (G i - (1 - γ) * M i) := by grind
      _ = G i := by rw [hinv]; grind

/-- Characteristic-2 specialization: `ω ↦ (1 + γ) M + γ ω` is a bijection for every `γ ≠ 0`. -/
theorem interleaved_mask_fold_char2_bijection {ι : Type} (h2 : (2 : F) = 0) {γ : F} (hγ : γ ≠ 0)
    (M : ι → F) :
    (∀ ω : ι → F, lerpUnfold γ M (lerpFoldChar2 γ M ω) = ω) ∧
    (∀ G : ι → F, lerpFoldChar2 γ M (lerpUnfold γ M G) = G) := by
  have ⟨hl, hr⟩ := interleaved_mask_fold_bijection (ι := ι) hγ M
  exact ⟨fun ω => by rw [lerpFoldChar2_eq_lerpFold h2]; exact hl ω,
    fun G => by rw [lerpFoldChar2_eq_lerpFold h2]; exact hr G⟩

/-- Inner product `⟨A, T⟩ = Σ_{i < n} A i * T i`. -/
def ip (n : Nat) (A T : Nat → F) : F :=
  psum n (fun i => A i * T i)

theorem ip_lerpFold (n : Nat) (γ : F) (M ω T : Nat → F) :
    ip n (lerpFold γ M ω) T = (1 - γ) * ip n M T + γ * ip n ω T := by
  unfold ip lerpFold
  rw [← psum_mul_left, ← psum_mul_left, ← psum_add]
  exact psum_congr n _ _ fun i _ => by grind

/-- **Protocol 7.1 Affine Soundness**: if `⟨M, T⟩ ≠ s`, then for ANY `ω` and ANY claimed mask
target `s'`, the folded claim `⟨(1 - γ) M + γ ω, T⟩ = (1 - γ) s + γ s'` (equivalently
`(1 - γ)(⟨M, T⟩ - s) + γ(⟨ω, T⟩ - s') = 0`) holds for **at most one** `γ ∈ F`. -/
theorem interleaved_mask_fold_affine_soundness (n : Nat) (M ω T : Nat → F) (s s' : F)
    (hfalse : ip n M T ≠ s) (γ₁ γ₂ : F)
    (h1 : (1 - γ₁) * (ip n M T - s) + γ₁ * (ip n ω T - s') = 0)
    (h2 : (1 - γ₂) * (ip n M T - s) + γ₂ * (ip n ω T - s') = 0) :
    γ₁ = γ₂ := by
  let a := ip n M T - s
  let b := ip n ω T - s'
  have ha : a ≠ 0 := fun h => hfalse (by dsimp only [a] at h; grind)
  have hba : b - a ≠ 0 := by
    intro h
    have he1 : a + γ₁ * (b - a) = 0 := by dsimp only [a, b]; grind
    rw [h] at he1
    exact ha (by grind)
  have hdiff : (γ₁ - γ₂) * (b - a) = 0 := by
    have he1 : a + γ₁ * (b - a) = 0 := by dsimp only [a, b]; grind
    have he2 : a + γ₂ * (b - a) = 0 := by dsimp only [a, b]; grind
    grind
  have hinv := Field.mul_inv_cancel hba
  have hz : γ₁ - γ₂ = 0 := by
    calc γ₁ - γ₂ = (γ₁ - γ₂) * ((b - a) * (b - a)⁻¹) := by rw [hinv]; grind
      _ = ((γ₁ - γ₂) * (b - a)) * (b - a)⁻¹ := by grind
      _ = 0 := by rw [hdiff]; grind
  grind

/-- Characteristic-2 form: `(1 + γ)(⟨M, T⟩ - s) + γ(⟨ω, T⟩ - s') = 0` has at most one root `γ`
whenever `⟨M, T⟩ ≠ s`. -/
theorem interleaved_mask_fold_char2_affine_soundness (h2 : (2 : F) = 0)
    (n : Nat) (M ω T : Nat → F) (s s' : F) (hfalse : ip n M T ≠ s) (γ₁ γ₂ : F)
    (h1 : (1 + γ₁) * (ip n M T - s) + γ₁ * (ip n ω T - s') = 0)
    (h2' : (1 + γ₂) * (ip n M T - s) + γ₂ * (ip n ω T - s') = 0) :
    γ₁ = γ₂ := by
  have heq : ∀ γ : F, (1 + γ) * (ip n M T - s) + γ * (ip n ω T - s') =
      (1 - γ) * (ip n M T - s) + γ * (ip n ω T - s') := by
    intro γ
    have hneg : -γ = γ := by
      have h0 : γ + γ = 2 * γ := by grind
      rw [h2] at h0
      grind
    grind
  exact interleaved_mask_fold_affine_soundness n M ω T s s' hfalse γ₁ γ₂
    (by rwa [← heq γ₁]) (by rwa [← heq γ₂])

/-- Artin–Schreier trace-zero property: for any additive Frobenius-invariant trace map in char 2,
`Tr(t^2 + t) = 0`, so masking `S_k + c_k ρ` by `t_k^2 + t_k` preserves trace identically. -/
theorem artin_schreier_trace_zero (h2 : (2 : F) = 0) (Tr : F → F)
    (hadd : ∀ x y, Tr (x + y) = Tr x + Tr y) (hfrob : ∀ x, Tr (x * x) = Tr x) (t : F) :
    Tr (t * t + t) = 0 := by
  rw [hadd, hfrob]
  have : Tr t + Tr t = 2 * Tr t := by grind
  rw [this, h2]; grind

end InterleavedMaskFold

/-! ## Concrete `GF2_64` and `BinExt320` Instantiations (`shift = X^{d0}` and `shift = X^{63}`) -/

section ConcreteFields

open Dsig.Piop (CommRingOps LawfulField)
open Dsig.BinField (GF2_64 BinExt320 K)

abbrev instFieldGF2_64 : Field GF2_64 := fieldOfLawfulField GF2_64
attribute [instance] instFieldGF2_64

theorem gf2_64_two_eq_zero : (2 : GF2_64) = 0 := by
  apply GF2_64.ext
  decide +kernel

/-- The standard `GF(2)`-basis `{1, X, …, X^63}` of `GF2_64`. -/
def gf64StdBasis (r : Nat) : GF2_64 := GF2_64.ofNat (2 ^ r)

theorem gf64_add_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    GF2_64.ofNat a + GF2_64.ofNat b = GF2_64.ofNat (a ^^^ b) := by
  apply GF2_64.ext
  have hxor : a ^^^ b < 2 ^ 64 := Nat.xor_lt_two_pow ha hb
  show (GF2_64.ofNat a).val ^^^ (GF2_64.ofNat b).val = (GF2_64.ofNat (a ^^^ b)).val
  simp [GF2_64.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hxor]

theorem gf64_ofNat_zero : GF2_64.ofNat 0 = (0 : GF2_64) := rfl

theorem subspacePt_gf64StdBasis_psum (k : Nat) : ∀ m : Nat, m ≤ 64 →
    psum m (fun b => if k.testBit b then gf64StdBasis b else 0) = GF2_64.ofNat (xorLowBits k m)
  | 0, _ => rfl
  | m + 1, hm => by
      simp only [psum, xorLowBits]
      rw [subspacePt_gf64StdBasis_psum k m (by omega)]
      have hlow : xorLowBits k m < 2 ^ 64 := by
        rw [xorLowBits_eq_mod]
        exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos m))
          (Nat.pow_le_pow_right (by decide) (by omega))
      by_cases hkb : k.testBit m = true
      · simp only [hkb, ↓reduceIte, gf64StdBasis]
        exact gf64_add_ofNat hlow (Nat.pow_lt_pow_right (by decide) (by omega))
      · simp only [Bool.not_eq_true] at hkb
        simp only [hkb, Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
        exact Semiring.add_zero _

theorem subspacePt_gf64StdBasis {k : Nat} (hk : k < 2 ^ 64) :
    subspacePt gf64StdBasis k = GF2_64.ofNat k := by
  rw [subspacePt_eq_psum gf64StdBasis hk, subspacePt_gf64StdBasis_psum k 64 (Nat.le_refl 64),
    xorLowBits_eq_mod, Nat.mod_eq_of_lt hk]

theorem subspacePt_gf64StdBasis_inj {d0 : Nat} (hd0 : d0 ≤ 64) :
    ∀ a b, a < 2 ^ d0 → b < 2 ^ d0 → subspacePt gf64StdBasis a = subspacePt gf64StdBasis b → a = b := by
  intro a b ha hb heq
  have ha64 : a < 2 ^ 64 := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hd0)
  have hb64 : b < 2 ^ 64 := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hd0)
  rw [subspacePt_gf64StdBasis ha64, subspacePt_gf64StdBasis hb64] at heq
  have hv := congrArg GF2_64.val heq
  simpa [GF2_64.ofNat, Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hb64] using hv

/-- Any shift `shiftBit ∈ [d0, 64)` (in particular BOTH `shift = X^{d0}` and `shift = X^{63}` for
`d0 ≤ 63`) yields a coset `X^{shiftBit} + U_{d0}` strictly disjoint from `U_{d0}` in `GF2_64`. -/
theorem gf64_coset_disjoint {d0 shiftBit : Nat} (hd0 : d0 ≤ shiftBit) (hsb : shiftBit < 64) :
    ∀ a b, a < 2 ^ d0 → b < 2 ^ d0 →
      cosetPt gf64StdBasis (gf64StdBasis shiftBit) a ≠ subspacePt gf64StdBasis b := by
  intro a b ha hb heq
  have ha64 : a < 2 ^ 64 :=
    Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
  have hb64 : b < 2 ^ 64 :=
    Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
  have hs64 : 2 ^ shiftBit < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hsb
  unfold cosetPt at heq
  rw [subspacePt_gf64StdBasis ha64, subspacePt_gf64StdBasis hb64] at heq
  unfold gf64StdBasis at heq
  rw [gf64_add_ofNat hs64 ha64] at heq
  have hv := congrArg GF2_64.val heq
  have hxor64 : 2 ^ shiftBit ^^^ a < 2 ^ 64 := Nat.xor_lt_two_pow hs64 ha64
  simp only [GF2_64.ofNat, Nat.mod_eq_of_lt hxor64, Nat.mod_eq_of_lt hb64] at hv
  have hbit := congrArg (fun n => n.testBit shiftBit) hv
  have ha_bit : a.testBit shiftBit = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hd0))
  have hb_bit : b.testBit shiftBit = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hd0))
  rw [Nat.testBit_xor, Nat.testBit_two_pow, ha_bit, hb_bit] at hbit
  simp at hbit

/-- **Concrete Binius64 Lemma 7.2 over `GF2_64`** for any shift `X^{shiftBit}` (`d0 ≤ shiftBit < 64`,
covering BOTH `X^{d0}` and `X^{63}` for all `d0 ≤ 63`). -/
theorem gf64_coset_pad_restriction_surjective {m κ d0 shiftBit q : Nat} (qIdx : Nat → Nat)
    (v : Nat → GF2_64) (hκ : κ ≤ m) (hm : m ≤ d0) (hd0 : d0 ≤ shiftBit) (hsb : shiftBit < 64)
    (hq : q ≤ 2 ^ κ)
    (hqIdx : ∀ i, i < q → qIdx i < 2 ^ d0)
    (hqDist : ∀ i j, i < q → j < q → i ≠ j → qIdx i ≠ qIdx j) :
    ∃ P : Nat → GF2_64,
      (∀ y, y < 2 ^ m → ¬ inUpperSubcube m κ y → P y = 0) ∧
      ∀ i, i < q →
        lchEval gf64StdBasis m (mobius m P)
          (cosetPt gf64StdBasis (gf64StdBasis shiftBit) (qIdx i)) = v i :=
  coset_pad_restriction_surjective gf2_64_two_eq_zero gf64StdBasis (gf64StdBasis shiftBit) qIdx v
    hκ hm hq (subspacePt_gf64StdBasis_inj (by omega)) (gf64_coset_disjoint hd0 hsb) hqIdx hqDist

/-- **Concrete disjoint-coset prefactor non-vanishing over `GF2_64`** for both `shift = X^{d0}`
and `shift = X^{63}` (`d0 ≤ 63`). -/
theorem gf64_disjoint_coset_prefactor_nonzero {m κ d0 shiftBit u : Nat}
    (hκ : κ ≤ m) (hm : m ≤ d0) (hd0 : d0 ≤ shiftBit) (hsb : shiftBit < 64) (hu : u < 2 ^ d0) :
    upperPrefactor gf64StdBasis m κ (cosetPt gf64StdBasis (gf64StdBasis shiftBit) u) ≠ 0 :=
  (disjoint_coset_prefactor_nonzero gf64StdBasis (gf64StdBasis shiftBit) hκ hm hu
    (subspacePt_gf64StdBasis_inj (by omega)) (gf64_coset_disjoint hd0 hsb)).2.2

/-- Same disjointness in `BinExt320` for any shift `X^{shiftBit}` (`d0 ≤ shiftBit < 64`). -/
theorem binExt_coset_disjoint {d0 shiftBit : Nat} (hd0 : d0 ≤ shiftBit) (hsb : shiftBit < 64) :
    ∀ a b, a < 2 ^ d0 → b < 2 ^ d0 →
      cosetPt binExtStdBasis (binExtStdBasis shiftBit) a ≠ subspacePt binExtStdBasis b := by
  intro a b ha hb heq
  have ha64 : a < 2 ^ 64 :=
    Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
  have hb64 : b < 2 ^ 64 :=
    Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
  have hs64 : 2 ^ shiftBit < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hsb
  unfold cosetPt at heq
  rw [subspacePt_binExtStdBasis ha64, subspacePt_binExtStdBasis hb64] at heq
  unfold binExtStdBasis at heq
  rw [Dsig.Crypto.PadsInterpolation.binExt_ofWords0_add hs64 ha64] at heq
  have hhead := congrArg (fun x : BinExt320 => x.1.headD CommRingOps.zero) heq
  have hval := congrArg GF2_64.val hhead
  have hxor64 : 2 ^ shiftBit ^^^ a < 2 ^ 64 := Nat.xor_lt_two_pow hs64 ha64
  simp only [BinExt320.ofWords, List.headD, GF2_64.ofNat, Nat.mod_eq_of_lt hxor64,
    Nat.mod_eq_of_lt hb64] at hval
  have hbit := congrArg (fun n => n.testBit shiftBit) hval
  have ha_bit : a.testBit shiftBit = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hd0))
  have hb_bit : b.testBit shiftBit = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hd0))
  rw [Nat.testBit_xor, Nat.testBit_two_pow, ha_bit, hb_bit] at hbit
  simp at hbit

/-- **Concrete Binius64 Lemma 7.2 over `BinExt320`** for any shift `X^{shiftBit}` (`d0 ≤ shiftBit < 64`). -/
theorem binExt_coset_pad_restriction_surjective {m κ d0 shiftBit q : Nat} (qIdx : Nat → Nat)
    (v : Nat → BinExt320) (hκ : κ ≤ m) (hm : m ≤ d0) (hd0 : d0 ≤ shiftBit) (hsb : shiftBit < 64)
    (hq : q ≤ 2 ^ κ)
    (hqIdx : ∀ i, i < q → qIdx i < 2 ^ d0)
    (hqDist : ∀ i j, i < q → j < q → i ≠ j → qIdx i ≠ qIdx j) :
    ∃ P : Nat → BinExt320,
      (∀ y, y < 2 ^ m → ¬ inUpperSubcube m κ y → P y = 0) ∧
      ∀ i, i < q →
        lchEval binExtStdBasis m (mobius m P)
          (cosetPt binExtStdBasis (binExtStdBasis shiftBit) (qIdx i)) = v i :=
  coset_pad_restriction_surjective binExt320_two_eq_zero binExtStdBasis (binExtStdBasis shiftBit)
    qIdx v hκ hm hq
    (fun a b ha hb => subspacePt_binExtStdBasis_inj (d0 := 63) (by omega) a b
      (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))))
    (binExt_coset_disjoint hd0 hsb) hqIdx hqDist

end ConcreteFields

end Dsig.Crypto.CosetZkBaseFold
