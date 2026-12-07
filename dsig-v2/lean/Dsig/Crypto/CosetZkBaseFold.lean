import Dsig.Crypto.PadsInterpolation

/-!
# `Dsig.Crypto.CosetZkBaseFold`

Machine-checked foundations for **Disjoint-Coset Interleaved Zero-Knowledge BaseFold**
(`crates/dsig-binfield/src/zk_basefold.rs`), closing the deferred pad-independence lemma
(Binius64 Lemma 7.2), Artin–Schreier trace-masking uniformity, trace-check soundness, and the
round-0 HVZK simulator bijection:

1. **Refutation of unshifted LCH pad independence (`unshifted_eval_at_zero_leaks_word0`,
   `unshifted_eval_at_beta0_leaks_word1`, `unshifted_upper_pad_vanishes_on_Um1`)**:
   On the unshifted linear subspace `U^(0) = span(β_0, …, β_{d0 - 1})`, evaluating `mobius m P`
   at `α = 0` yields `P 0` verbatim, evaluating at `α = β 0` (concretely `α = 1`) yields `P 1`
   verbatim, and every upper-subcube pad (`κ < m`) vanishes identically across the entire
   `2^{m-1}`-element linear subspace `U_{m-1}`.

2. **Upper-subcube Möbius factorization & disjoint coset non-vanishing
   (`disjoint_coset_prefactor_nonzero`)**:
   For an upper pad subcube `P_r = {y < 2^m : ∀ j ∈ [κ, m), y.testBit j = true} = [2^m - 2^κ, 2^m)`,
   a table `P` supported on `P_r` preserves its support under `mobius m`, and its LCH evaluation
   factors as `upperPrefactor β m κ α * lchEval β κ (mobius κ r) α`, where
   `upperPrefactor β m κ α = ∏_{j = κ}^{m - 1} W_hat_j(α)`. On any disjoint affine coset
   `shift + U_{d0}` (`shift ∉ U_{d0}`, `m ≤ d0`), every coset point avoids every subspace `U_j`
   (`j ≤ d0`), making `upperPrefactor` strictly nonzero everywhere on the coset.

3. **Surjectivity of the upper-subcube pad restriction (`coset_pad_restriction_surjective`)**:
   Closing Binius64 Lemma 7.2 for arbitrary `q ≤ 2^κ` distinct coset points on `GF2_64` and
   `BinExt320` for both `shift = X^{d0}` and `shift = X^{63}`.

4. **Protocol 7.1 interleaved mask fold (`interleaved_mask_fold_bijection`,
   `interleaved_mask_fold_affine_soundness`), 2-to-1 Artin–Schreier uniformity onto `ker Tr`
   (`kerTr_card_half`, `artin_schreier_fiber_eq_two`, `trace_mask_uniform_on_kerTr`, and concrete
   `GF2_64` instantiation), `δ`-batched trace-claim soundness (`trace_claim_delta_soundness`),
   and the round-0 HVZK simulator bijection (`coset_zk_basefold_hvzk_uniform`)**.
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

theorem subspacePoly_zero_eq (β : Nat → F) (X : F) : subspacePoly β 0 X = X := by
  unfold subspacePoly
  simp only [Nat.pow_zero, pprod, subspacePt_zero]
  grind

theorem normSubspacePoly_zero_at_beta0 (β : Nat → F) (hβ0 : β 0 ≠ 0) :
    normSubspacePoly β 0 (β 0) = 1 := by
  unfold normSubspacePoly
  rw [subspacePoly_zero_eq]
  exact Field.mul_inv_cancel hβ0

theorem subspacePt_one (β : Nat → F) : subspacePt β 1 = β 0 := by
  have hlt : 1 < 2 ^ 1 := by decide
  rw [subspacePt_eq_psum β hlt]
  simp [psum]
  grind

theorem subspacePoly_vanishes_on_subspace (β : Nat → F) {j u : Nat} (hu : u < 2 ^ j) :
    subspacePoly β j (subspacePt β u) = 0 := by
  unfold subspacePoly
  exact pprod_eq_zero _ u (by grind) (2 ^ j) hu

theorem normSubspacePoly_vanishes_on_subspace (β : Nat → F) {j u : Nat} (hu : u < 2 ^ j) :
    normSubspacePoly β j (subspacePt β u) = 0 := by
  unfold normSubspacePoly
  rw [subspacePoly_vanishes_on_subspace β hu]
  grind

theorem normSubspacePoly_pos_at_beta0 (β : Nat → F) {j : Nat} (hj : 1 ≤ j) :
    normSubspacePoly β j (β 0) = 0 := by
  rw [← subspacePt_one β]
  have h1 : 1 < 2 ^ j := by
    have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
    omega
  exact normSubspacePoly_vanishes_on_subspace β h1

theorem normNovelBasis_one_at_beta0 (β : Nat → F) (hβ0 : β 0 ≠ 0) :
    normNovelBasis β 1 (β 0) = 1 := by
  unfold normNovelBasis
  simp only [pprod, Nat.testBit_zero]
  rw [normSubspacePoly_zero_at_beta0 β hβ0]
  grind

theorem normNovelBasis_ge_two_at_beta0 (β : Nat → F) {S : Nat} (hS : 2 ≤ S) :
    normNovelBasis β S (β 0) = 0 := by
  obtain ⟨l, r, hr, hhalf⟩ := exists_two_pow_add_lt (S / 2) (by omega)
  have hbit : S.testBit (l + 1) = true := by
    rw [Nat.testBit_succ, hhalf, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hr]
    rfl
  have hlt : l + 1 < S := by
    have hpow : l < 2 ^ l := Nat.lt_two_pow_self
    omega
  unfold normNovelBasis
  exact pprod_eq_zero _ (l + 1) (by simp [hbit, normSubspacePoly_pos_at_beta0 β (Nat.succ_le_succ (Nat.zero_le l))]) S hlt

theorem mobius_one {m : Nat} (hm : 1 ≤ m) (P : Nat → F) : mobius m P 1 = P 0 + P 1 := by
  unfold mobius
  have h2m : 2 ≤ 2 ^ m := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  rw [show 2 ^ m = 2 + (2 ^ m - 2) by omega, psum_split]
  have htail : psum (2 ^ m - 2) (fun i => if ((2 + i) &&& 1) == (2 + i) then P (2 + i) else 0) = 0 := by
    refine psum_zero_of (2 ^ m - 2) _ fun i _ => ?_
    have hne : (2 + i) &&& 1 ≠ 2 + i := by
      have hle : (2 + i) &&& 1 ≤ 1 := Nat.and_le_right
      omega
    have hbf : (((2 + i) &&& 1) == (2 + i)) = false := beq_eq_false_iff_ne.mpr hne
    rw [hbf]
    rfl
  rw [htail]
  simp only [psum]
  grind

/-- **Refutation of unshifted Binius64 Lemma 7.2 at `α = β 0` (concretely `α = 1`, `Enc(P)[1] = P(1)`).**
Over any characteristic-2 field with `β 0 ≠ 0` and `m ≥ 1`, evaluating the unshifted LCH encoding
of `mobius m P` at `β 0` returns `P 1` verbatim. -/
theorem unshifted_eval_at_beta0_leaks_word1 (h2 : (2 : F) = 0) (β : Nat → F) (hβ0 : β 0 ≠ 0)
    {m : Nat} (hm : 1 ≤ m) (P : Nat → F) :
    lchEval β m (mobius m P) (β 0) = P 1 := by
  unfold lchEval
  have h2m : 2 ≤ 2 ^ m := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  rw [show 2 ^ m = 2 + (2 ^ m - 2) by omega, psum_split]
  have htail : psum (2 ^ m - 2) (fun i => mobius m P (2 + i) * normNovelBasis β (2 + i) (β 0)) = 0 := by
    refine psum_zero_of (2 ^ m - 2) _ fun i _ => ?_
    rw [normNovelBasis_ge_two_at_beta0 β (by omega)]
    grind
  rw [htail]
  simp only [psum, normNovelBasis_zero, normNovelBasis_one_at_beta0 β hβ0, mobius_zero, mobius_one hm]
  have hself : P 0 + P 0 = 2 * P 0 := by grind
  calc 0 + P 0 * 1 + (P 0 + P 1) * 1 + 0
      = (P 0 + P 0) + P 1 := by grind
    _ = 2 * P 0 + P 1 := by rw [hself]
    _ = P 1 := by rw [h2]; grind

/-- Any pad `R` with `R 1 = 0` (including every upper-subcube pad `padTable m κ r` with `κ < m`, `m ≥ 2`)
contributes `0` at `α = β 0` on the unshifted linear domain, leaking `D 1` in cleartext. -/
theorem unshifted_upper_pad_leaks_word1 (h2 : (2 : F) = 0) (β : Nat → F) (hβ0 : β 0 ≠ 0)
    {m : Nat} (hm : 1 ≤ m) (D R : Nat → F) (hR1 : R 1 = 0) :
    lchEval β m (mobius m (fun y => D y + R y)) (β 0) = D 1 := by
  rw [unshifted_eval_at_beta0_leaks_word1 h2 β hβ0 hm, hR1]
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

/-- **Half-domain subspace vanishing (`U_{m-1}`):** on the unshifted linear domain, `upperPrefactor`
vanishes identically at every point of the `2^{m-1}`-element subspace `U_{m-1}` whenever `κ < m`. -/
theorem unshifted_upper_prefactor_vanishes_on_Um1 (β : Nat → F) {m κ u : Nat}
    (hκ : κ < m) (hu : u < 2 ^ (m - 1)) :
    upperPrefactor β m κ (subspacePt β u) = 0 := by
  unfold upperPrefactor
  have ht : m - 1 - κ < m - κ := by omega
  refine pprod_eq_zero _ (m - 1 - κ) ?_ (m - κ) ht
  have heq : κ + (m - 1 - κ) = m - 1 := by omega
  rw [heq]
  exact normSubspacePoly_vanishes_on_subspace β hu

/-- Consequently, EVERY upper-subcube pad `padTable m κ r` (`κ < m`) evaluates identically to `0`
on all `2^{m-1}` points of `U_{m-1}` (not merely at `0` and `β 0`). -/
theorem unshifted_upper_pad_vanishes_on_Um1 (β : Nat → F) {m κ u : Nat}
    (hκ : κ < m) (r : Nat → F) (hu : u < 2 ^ (m - 1)) :
    lchEval β m (mobius m (padTable m κ r)) (subspacePt β u) = 0 := by
  rw [upper_subcube_eval_factorization β (Nat.le_of_lt hκ) r (subspacePt β u),
    unshifted_upper_prefactor_vanishes_on_Um1 β hκ hu]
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

theorem padTable_add {m κ : Nat} (r₁ r₂ : Nat → F) (y : Nat) :
    padTable m κ (fun j => r₁ j + r₂ j) y = padTable m κ r₁ y + padTable m κ r₂ y := by
  unfold padTable
  by_cases h : hiMask m κ ≤ y ∧ y < 2 ^ m
  · simp [h]
  · simp [h]; grind

theorem lchEval_add (β : Nat → F) (m : Nat) (c₁ c₂ : Nat → F) (α : F) :
    lchEval β m (fun S => c₁ S + c₂ S) α = lchEval β m c₁ α + lchEval β m c₂ α := by
  unfold lchEval
  rw [← psum_add]
  exact psum_congr (2 ^ m) _ _ fun _ _ => by grind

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

/-! ## 2-to-1 Artin–Schreier Map `t ↦ t^2 + t` Uniformity Bijection onto `ker Tr` -/

section ArtinSchreierUniformity

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
      have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
      have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
      have ha_nt : a ∉ t := (List.nodup_cons.mp hnd).1
      have hsub' : ∀ x, x ∈ t → x ∈ l₂.erase a := fun x hx =>
        (List.mem_erase_of_ne (fun h : x = a => ha_nt (h ▸ hx))).mpr (hsub x (List.mem_cons_of_mem a hx))
      have ih := nodup_length_le_of_subset hnd_t hsub'
      have hlen : (l₂.erase a).length + 1 = l₂.length := by
        rw [List.length_erase_of_mem ha]
        have hpos : 0 < l₂.length := List.length_pos_of_mem ha
        omega
      simp only [List.length_cons]
      omega

theorem nodup_map_of_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: t, hnd, hinj => by
      have ha_nt : a ∉ t := (List.nodup_cons.mp hnd).1
      have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, nodup_map_of_inj hnd_t fun x y hx hy =>
        hinj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy)⟩
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
      have hya := hinj y a (List.mem_cons_of_mem a hy) (List.mem_cons_self ..) hfy
      exact ha_nt (hya ▸ hy)

theorem nodup_length_eq_of_bij {α β : Type} [DecidableEq α] [DecidableEq β]
    {l₁ : List α} {l₂ : List β} (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (f : α → β) (g : β → α)
    (hf_mem : ∀ x, x ∈ l₁ → f x ∈ l₂)
    (hg_mem : ∀ y, y ∈ l₂ → g y ∈ l₁)
    (hfg : ∀ x, x ∈ l₁ → g (f x) = x)
    (hgf : ∀ y, y ∈ l₂ → f (g y) = y) :
    l₁.length = l₂.length := by
  have h12 : l₁.length ≤ l₂.length := by
    have hnd : (l₁.map f).Nodup := nodup_map_of_inj h1 fun x y hx hy h => by
      have hx' := hfg x hx
      have hy' := hfg y hy
      rw [← hx', ← hy', h]
    have hsub : ∀ b, b ∈ l₁.map f → b ∈ l₂ := fun b hb => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      exact hf_mem x hx
    have hle := nodup_length_le_of_subset hnd hsub
    simpa [List.length_map] using hle
  have h21 : l₂.length ≤ l₁.length := by
    have hnd : (l₂.map g).Nodup := nodup_map_of_inj h2 fun x y hx hy h => by
      have hx' := hgf x hx
      have hy' := hgf y hy
      rw [← hx', ← hy', h]
    have hsub : ∀ a, a ∈ l₂.map g → a ∈ l₁ := fun a ha => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      exact hg_mem y hy
    have hle := nodup_length_le_of_subset hnd hsub
    simpa [List.length_map] using hle
  omega

theorem list_partition_length {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | a :: t => by
      have ih := list_partition_length p t
      cases hp : p a <;> simp [hp] <;> omega

section Char2Algebra

variable {F : Type} [Field F]

/-- Artin–Schreier map `t ↦ t^2 + t`. -/
def asMap (t : F) : F := t * t + t

theorem char2_add_self (h2 : (2 : F) = 0) (x : F) : x + x = 0 := by
  have h : x + x = 2 * x := by grind
  rw [h, h2]; grind

theorem char2_neg_eq (h2 : (2 : F) = 0) (x : F) : -x = x := by
  have h := char2_add_self h2 x
  grind

theorem char2_sq_add (h2 : (2 : F) = 0) (x y : F) : (x + y) * (x + y) = x * x + y * y := by
  have hmid : x * y + y * x = 0 := by
    have h : x * y + y * x = (x * y) + (x * y) := by grind
    rw [h, char2_add_self h2]
  calc (x + y) * (x + y) = x * x + (x * y + y * x) + y * y := by grind
    _ = x * x + y * y := by rw [hmid]; grind

/-- **Exact 2-to-1 fiber characterization**: over any char-2 field, `t₁^2 + t₁ = t₂^2 + t₂`
holds iff `t₁ = t₂` or `t₁ = t₂ + 1`. -/
theorem asMap_eq_iff (h2 : (2 : F) = 0) (t₁ t₂ : F) :
    asMap t₁ = asMap t₂ ↔ t₁ = t₂ ∨ t₁ = t₂ + 1 := by
  constructor
  · intro heq
    unfold asMap at heq
    have hprod : (t₁ + t₂) * (t₁ + t₂ + 1) = 0 := by
      have hsq := char2_sq_add h2 t₁ t₂
      have hadd := char2_add_self h2 (t₂ * t₂ + t₂)
      calc (t₁ + t₂) * (t₁ + t₂ + 1) = (t₁ + t₂) * (t₁ + t₂) + (t₁ + t₂) := by grind
        _ = (t₁ * t₁ + t₁) + (t₂ * t₂ + t₂) := by rw [hsq]; grind
        _ = (t₂ * t₂ + t₂) + (t₂ * t₂ + t₂) := by rw [heq]
        _ = 0 := hadd
    by_cases h1 : t₁ + t₂ = 0
    · left
      have := char2_add_self h2 t₂
      grind
    · right
      have hinv := Field.mul_inv_cancel h1
      have h2' : t₁ + t₂ + 1 = 0 := by
        calc t₁ + t₂ + 1 = ((t₁ + t₂)⁻¹ * (t₁ + t₂)) * (t₁ + t₂ + 1) := by
              rw [show (t₁ + t₂)⁻¹ * (t₁ + t₂) = (t₁ + t₂) * (t₁ + t₂)⁻¹ by grind, hinv]; grind
          _ = (t₁ + t₂)⁻¹ * ((t₁ + t₂) * (t₁ + t₂ + 1)) := by grind
          _ = 0 := by rw [hprod]; grind
      have := char2_add_self h2 t₂
      grind
  · rintro (rfl | rfl)
    · rfl
    · unfold asMap
      rw [char2_sq_add h2 t₂ 1]
      have h11 : (1 : F) + 1 = 0 := char2_add_self h2 1
      calc t₂ * t₂ + 1 * 1 + (t₂ + 1) = t₂ * t₂ + t₂ + (1 + 1) := by grind
        _ = t₂ * t₂ + t₂ := by rw [h11]; grind

end Char2Algebra

variable {F : Type} [Field F] [DecidableEq F]

/-- **`|ker Tr| = |F| / 2`**: over any finite char-2 field `F` with a trace map `Tr : F → {0, 1}`
and `∃ ρ, Tr ρ = 1`, translation `x ↦ x + ρ` bijects `ker Tr` onto `{x : Tr x = 1}`, so
`2 * |ker Tr| = |F|`. -/
theorem kerTr_card_half (h2 : (2 : F) = 0) (elems : List F)
    (hnodup : elems.Nodup) (hmem : ∀ x : F, x ∈ elems)
    (Tr : F → F) (hadd : ∀ x y, Tr (x + y) = Tr x + Tr y)
    (hbit : ∀ x, Tr x = 0 ∨ Tr x = 1) (hsurj : ∃ ρ : F, Tr ρ = 1) :
    2 * (elems.filter (fun x => decide (Tr x = 0))).length = elems.length := by
  obtain ⟨ρ, hρ⟩ := hsurj
  let kerL := elems.filter (fun x => decide (Tr x = 0))
  let oneL := elems.filter (fun x => !decide (Tr x = 0))
  have hpart := list_partition_length (fun x => decide (Tr x = 0)) elems
  have hker_nd : kerL.Nodup := hnodup.filter _
  have hone_nd : oneL.Nodup := hnodup.filter _
  have hbij : kerL.length = oneL.length :=
    nodup_length_eq_of_bij hker_nd hone_nd (fun x => x + ρ) (fun x => x + ρ)
      (fun x hx => by
        rw [List.mem_filter] at hx ⊢
        refine ⟨hmem _, ?_⟩
        have hx0 : Tr x = 0 := of_decide_eq_true hx.2
        have htr : Tr (x + ρ) = 1 := by rw [hadd, hx0, hρ]; grind
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, htr]
        exact fun h => Field.zero_ne_one h.symm)
      (fun y hy => by
        rw [List.mem_filter] at hy ⊢
        refine ⟨hmem _, ?_⟩
        have hyne : Tr y ≠ 0 := by simpa [Bool.not_eq_true'] using hy.2
        have hy1 : Tr y = 1 := (hbit y).resolve_left hyne
        have htr : Tr (y + ρ) = 0 := by rw [hadd, hy1, hρ]; exact char2_add_self h2 1
        simp [htr])
      (fun x _ => by have := char2_add_self h2 ρ; calc x + ρ + ρ = x + (ρ + ρ) := by grind
        _ = x := by rw [this]; grind)
      (fun y _ => by have := char2_add_self h2 ρ; calc y + ρ + ρ = y + (ρ + ρ) := by grind
        _ = y := by rw [this]; grind)
  dsimp only [kerL, oneL] at hbij
  omega

/-- Odd-degree specialization: whenever `Tr 1 = 1`, `2 * |ker Tr| = |F|`. -/
theorem kerTr_card_half_of_trace_one (h2 : (2 : F) = 0) (elems : List F)
    (hnodup : elems.Nodup) (hmem : ∀ x : F, x ∈ elems)
    (Tr : F → F) (hadd : ∀ x y, Tr (x + y) = Tr x + Tr y)
    (hbit : ∀ x, Tr x = 0 ∨ Tr x = 1) (h1 : Tr 1 = 1) :
    2 * (elems.filter (fun x => decide (Tr x = 0))).length = elems.length :=
  kerTr_card_half h2 elems hnodup hmem Tr hadd hbit ⟨1, h1⟩

theorem asMap_fiber_eq_two_of_mem (h2 : (2 : F) = 0) (elems : List F)
    (hnodup : elems.Nodup) (hmem : ∀ x : F, x ∈ elems) {z t₀ : F} (ht : asMap t₀ = z) :
    (elems.filter (fun t => decide (asMap t = z))).length = 2 := by
  have hne : t₀ ≠ t₀ + 1 := fun h => by
    have h01 : (0 : F) = 1 := by grind
    exact Field.zero_ne_one h01
  have hpair_nd : ([t₀, t₀ + 1] : List F).Nodup := by simp [hne]
  have hfib_nd : (elems.filter (fun t => decide (asMap t = z))).Nodup := hnodup.filter _
  have heq := nodup_length_eq_of_bij hfib_nd hpair_nd id id
    (fun t ht_mem => by
      rw [List.mem_filter] at ht_mem
      have htz : asMap t = z := of_decide_eq_true ht_mem.2
      rw [← ht] at htz
      rcases (asMap_eq_iff h2 t t₀).mp htz with rfl | rfl <;> simp)
    (fun t ht_mem => by
      rw [List.mem_filter]
      refine ⟨hmem t, _root_.decide_eq_true ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_mem
      rw [← ht]
      exact (asMap_eq_iff h2 t t₀).mpr ht_mem)
    (fun _ _ => rfl) (fun _ _ => rfl)
  simpa using heq

theorem asMap_fiber_le_two (h2 : (2 : F) = 0) (elems : List F)
    (hnodup : elems.Nodup) (hmem : ∀ x : F, x ∈ elems) (z : F) :
    (elems.filter (fun t => decide (asMap t = z))).length ≤ 2 := by
  by_cases h : ∃ t₀ : F, asMap t₀ = z
  · obtain ⟨t₀, ht₀⟩ := h
    rw [asMap_fiber_eq_two_of_mem h2 elems hnodup hmem ht₀]
    exact Nat.le_refl 2
  · have hemp : elems.filter (fun t => decide (asMap t = z)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro t _
      simp only [decide_eq_true_eq]
      exact fun hz => h ⟨t, hz⟩
    rw [hemp]; simp

private def fiberSum (dom zs : List F) : Nat :=
  match zs with
  | [] => 0
  | z :: rest => (dom.filter (fun t => decide (asMap t = z))).length + fiberSum dom rest

private theorem fiberSum_cons_dom (a : F) (dom : List F) :
    ∀ zs : List F, zs.Nodup → asMap a ∈ zs →
      fiberSum (a :: dom) zs = fiberSum dom zs + 1
  | [], _, hmem => by simp at hmem
  | z :: rest, hnd, hmem => by
      have hz_nr : z ∉ rest := (List.nodup_cons.mp hnd).1
      have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
      simp only [fiberSum, List.filter_cons]
      by_cases hEq : asMap a = z
      · have hnot : asMap a ∉ rest := hEq ▸ hz_nr
        have hrest : ∀ l : List F, asMap a ∉ l → fiberSum (a :: dom) l = fiberSum dom l := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons w ws ih =>
              intro hna
              have hne : asMap a ≠ w := fun h => hna (h ▸ List.mem_cons_self ..)
              have hna' : asMap a ∉ ws := fun h => hna (List.mem_cons_of_mem w h)
              simp [fiberSum, decide_eq_false hne, ih hna']
        simp [decide_eq_true hEq, hrest rest hnot]
        omega
      · have hmem' : asMap a ∈ rest := by
          simp only [List.mem_cons] at hmem
          exact hmem.resolve_left hEq
        simp [decide_eq_false hEq, fiberSum_cons_dom a dom rest hnd_r hmem']
        omega

private theorem fiberSum_eq_dom_length (zs : List F) (hnd : zs.Nodup) :
    ∀ dom : List F, (∀ t, t ∈ dom → asMap t ∈ zs) → fiberSum dom zs = dom.length
  | [], _ => by
      induction zs with
      | nil => rfl
      | cons _ rest ih => simp [fiberSum, ih (List.nodup_cons.mp hnd).2]
  | a :: dom, hall => by
      rw [fiberSum_cons_dom a dom zs hnd (hall a (List.mem_cons_self ..)),
        fiberSum_eq_dom_length zs hnd dom (fun t ht => hall t (List.mem_cons_of_mem a ht)),
        List.length_cons]

private theorem fiberSum_le_two_mul (dom : List F) (hle : ∀ z, (dom.filter (fun t => decide (asMap t = z))).length ≤ 2) :
    ∀ zs : List F, fiberSum dom zs ≤ 2 * zs.length
  | [] => by simp [fiberSum]
  | z :: rest => by
      have h1 := hle z
      have h2 := fiberSum_le_two_mul dom hle rest
      simp only [fiberSum, List.length_cons]
      omega

private theorem fiberSum_lt_two_mul (dom : List F) (hle : ∀ z, (dom.filter (fun t => decide (asMap t = z))).length ≤ 2) :
    ∀ zs : List F, ∀ z₀, z₀ ∈ zs → (dom.filter (fun t => decide (asMap t = z₀))).length < 2 →
      fiberSum dom zs < 2 * zs.length
  | [], _, hmem, _ => by simp at hmem
  | z :: rest, z₀, hmem, hlt => by
      simp only [List.mem_cons] at hmem
      simp only [fiberSum, List.length_cons]
      rcases hmem with rfl | hrest
      · have h2 := fiberSum_le_two_mul dom hle rest
        omega
      · have h1 := hle z
        have h2 := fiberSum_lt_two_mul dom hle rest z₀ hrest hlt
        omega

/-- **Artin–Schreier exact 2-to-1 uniformity onto `ker Tr`**: over any finite char-2 field `F`,
every `z ∈ ker Tr` has exact fiber cardinality `2` under `t ↦ t^2 + t` (in particular the map is
surjective onto `ker Tr` and uniform 2-to-1). -/
theorem artin_schreier_fiber_eq_two (h2 : (2 : F) = 0) (elems : List F)
    (hnodup : elems.Nodup) (hmem : ∀ x : F, x ∈ elems)
    (Tr : F → F) (hadd : ∀ x y, Tr (x + y) = Tr x + Tr y)
    (hfrob : ∀ x, Tr (x * x) = Tr x)
    (hbit : ∀ x, Tr x = 0 ∨ Tr x = 1) (hsurj : ∃ ρ : F, Tr ρ = 1)
    {z : F} (hz : Tr z = 0) :
    (elems.filter (fun t => decide (t * t + t = z))).length = 2 := by
  let kerL := elems.filter (fun x => decide (Tr x = 0))
  have hker_nd : kerL.Nodup := hnodup.filter _
  have hall : ∀ t, t ∈ elems → asMap t ∈ kerL := fun t _ => by
    rw [List.mem_filter]
    exact ⟨hmem _, decide_eq_true (artin_schreier_trace_zero h2 Tr hadd hfrob t)⟩
  have hsum : fiberSum elems kerL = elems.length := fiberSum_eq_dom_length kerL hker_nd elems hall
  have hhalf : 2 * kerL.length = elems.length := kerTr_card_half h2 elems hnodup hmem Tr hadd hbit hsurj
  have hle := asMap_fiber_le_two h2 elems hnodup hmem
  have hz_mem : z ∈ kerL := List.mem_filter.mpr ⟨hmem z, decide_eq_true hz⟩
  have hlen_le : (elems.filter (fun t => decide (asMap t = z))).length ≤ 2 := hle z
  have hnot_lt : ¬ (elems.filter (fun t => decide (asMap t = z))).length < 2 := by
    intro hlt
    have hstrict := fiberSum_lt_two_mul elems hle kerL z hz_mem hlt
    omega
  change (elems.filter (fun t => decide (asMap t = z))).length = 2
  omega

/-- Surjectivity onto `ker Tr` (Hilbert's Theorem 90 for finite char-2 fields). -/
theorem artin_schreier_surjective_kerTr (h2 : (2 : F) = 0) (elems : List F)
    (hnodup : elems.Nodup) (hmem : ∀ x : F, x ∈ elems)
    (Tr : F → F) (hadd : ∀ x y, Tr (x + y) = Tr x + Tr y)
    (hfrob : ∀ x, Tr (x * x) = Tr x)
    (hbit : ∀ x, Tr x = 0 ∨ Tr x = 1) (hsurj : ∃ ρ : F, Tr ρ = 1)
    {z : F} (hz : Tr z = 0) :
    ∃ t : F, t * t + t = z := by
  have hlen := artin_schreier_fiber_eq_two h2 elems hnodup hmem Tr hadd hfrob hbit hsurj hz
  cases hf : elems.filter (fun t => decide (t * t + t = z)) with
  | nil => rw [hf] at hlen; simp at hlen
  | cons t _ =>
      have ht : t ∈ elems.filter (fun t => decide (t * t + t = z)) := by rw [hf]; exact List.mem_cons_self ..
      exact ⟨t, of_decide_eq_true (List.mem_filter.mp ht).2⟩

/-- Fiber outside `ker Tr` is empty (`0` preimages). -/
theorem artin_schreier_fiber_zero_outside (h2 : (2 : F) = 0) (elems : List F)
    (Tr : F → F) (hadd : ∀ x y, Tr (x + y) = Tr x + Tr y)
    (hfrob : ∀ x, Tr (x * x) = Tr x)
    {z : F} (hz : Tr z ≠ 0) :
    (elems.filter (fun t => decide (t * t + t = z))).length = 0 := by
  have hemp : elems.filter (fun t => decide (t * t + t = z)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro t _
    simp only [decide_eq_true_eq]
    intro heq
    apply hz
    rw [← heq]
    exact artin_schreier_trace_zero h2 Tr hadd hfrob t
  rw [hemp]; rfl

/-- **Trace-masking uniformity theorem (`U_k = S_k + c_k · ρ + t_k^2 + t_k`)**:
given any witness sum `S` with `Tr S = c` (`c ∈ {0, 1}`) and `Tr ρ = 1`, as `t` ranges uniformly
over `F`, `U = S + c * ρ + t^2 + t` hits EVERY `u ∈ ker Tr` with exact fiber size `2` and every
`u ∉ ker Tr` with fiber size `0` — completely independent of `S`. -/
theorem trace_mask_uniform_on_kerTr (h2 : (2 : F) = 0) (elems : List F)
    (hnodup : elems.Nodup) (hmem : ∀ x : F, x ∈ elems)
    (Tr : F → F) (hadd : ∀ x y, Tr (x + y) = Tr x + Tr y)
    (hfrob : ∀ x, Tr (x * x) = Tr x)
    (hbit : ∀ x, Tr x = 0 ∨ Tr x = 1) {ρ S c : F}
    (hρ : Tr ρ = 1) (hc : c = 0 ∨ c = 1) (hS : Tr S = c) (u : F) :
    (elems.filter (fun t => decide (S + c * ρ + (t * t + t) = u))).length =
      if Tr u = 0 then 2 else 0 := by
  have hpred : (fun t => decide (S + c * ρ + (t * t + t) = u)) =
      (fun t => decide (t * t + t = u + S + c * ρ)) := by
    funext t
    apply decide_eq_decide.mpr
    have hs := char2_add_self h2 S
    have hcr := char2_add_self h2 (c * ρ)
    constructor <;> intro h <;> grind
  rw [hpred]
  have htr_cρ : Tr (c * ρ) = c := by
    rcases hc with rfl | rfl
    · have h0 : Tr 0 = 0 := by
        have h := hadd 0 0
        have : (0 : F) + 0 = 0 := by grind
        rw [this] at h; grind
      have : (0 : F) * ρ = 0 := by grind
      rw [this, h0]
    · have : (1 : F) * ρ = ρ := by grind
      rw [this, hρ]
  have htr_rhs : Tr (u + S + c * ρ) = Tr u := by
    rw [hadd, hadd, hS, htr_cρ]
    have := char2_add_self h2 c
    calc Tr u + c + c = Tr u + (c + c) := by grind
      _ = Tr u := by rw [this]; grind
  by_cases hu : Tr u = 0
  · simp only [hu, ↓reduceIte]
    exact artin_schreier_fiber_eq_two h2 elems hnodup hmem Tr hadd hfrob hbit ⟨ρ, hρ⟩ (by rw [htr_rhs, hu])
  · simp only [hu, ↓reduceIte]
    exact artin_schreier_fiber_zero_outside h2 elems Tr hadd hfrob (by rw [htr_rhs]; exact hu)

end ArtinSchreierUniformity

/-! ## Trace-Claim Soundness Under `δ` and `η_tr` Batching Challenges -/

section TraceCheckSoundness

variable {F E : Type} [Field F] [Field E]

/-- Zero Artin–Schreier defect `S + u + c * ρ = t^2 + t` with `Tr u = 0`, `Tr ρ = 1`, `c ∈ {0, 1}`
forces `Tr S = c`. -/
theorem trace_zero_defect_implies_claim_bit (h2 : (2 : F) = 0)
    (Tr : F → F) (hadd : ∀ x y, Tr (x + y) = Tr x + Tr y) (hfrob : ∀ x, Tr (x * x) = Tr x)
    {S u t c ρ : F} (hu : Tr u = 0) (hρ : Tr ρ = 1) (hc : c = 0 ∨ c = 1)
    (hdef : S + u + c * ρ + (t * t + t) = 0) :
    Tr S = c := by
  have h0 : Tr 0 = 0 := by
    have h := hadd 0 0
    have hz : (0 : F) + 0 = 0 := by grind
    rw [hz] at h; grind
  have htr_cρ : Tr (c * ρ) = c := by
    rcases hc with rfl | rfl
    · have : (0 : F) * ρ = 0 := by grind
      rw [this, h0]
    · have : (1 : F) * ρ = ρ := by grind
      rw [this, hρ]
  have htr := congrArg Tr hdef
  rw [hadd, hadd, hadd, hu, htr_cρ, artin_schreier_trace_zero h2 Tr hadd hfrob t, h0] at htr
  have hself := char2_add_self h2 c
  grind

theorem psum_sq_char2 (h2 : (2 : E) = 0) (n : Nat) (f : Nat → E) :
    psum n f * psum n f = psum n (fun k => f k * f k) := by
  induction n with
  | zero => simp only [psum]; grind
  | succ n ih =>
      simp only [psum]
      rw [char2_sq_add h2, ih]

theorem field_hom_inj (emb : F → E) (hone : emb 1 = 1)
    (hmul : ∀ x y, emb (x * y) = emb x * emb y)
    {x : F} (hx : x ≠ 0) : emb x ≠ 0 := by
  intro hez
  have h1 : emb (x * x⁻¹) = 1 := by rw [Field.mul_inv_cancel hx, hone]
  rw [hmul, hez] at h1
  have h01 : (0 : E) = 1 := by grind
  exact Field.zero_ne_one h01

/-- **`Tr(S_k) = bit_k(claim)` soundness under the `δ` batching challenge**:
if the prover committed `(S, t, u, r, b)` with a false trace claim on some coordinate `k₀ < K`
(`Tr (S k₀) ≠ c k₀`, while the verifier checked `Tr (u k₀) = 0`), then for any two challenges
`δ, δ'` agreeing on all `k ≠ k₀` that BOTH satisfy Eq 1 (`a = r + ∑ δ_k emb(t_k)`) and Eq 2
(`b + ∑ δ_k^2 emb(S_k + t_k) = a^2 + ∑ δ_k^2 emb(u_k + c_k ρ)`), necessarily `δ k₀ = δ' k₀`
(at most 1 bad challenge per coordinate, soundness error `≤ 1 / |E|`). -/
theorem trace_claim_delta_soundness
    (h2F : (2 : F) = 0) (h2E : (2 : E) = 0)
    (Tr : F → F) (hTrAdd : ∀ x y, Tr (x + y) = Tr x + Tr y) (hTrFrob : ∀ x, Tr (x * x) = Tr x)
    (emb : F → E) (hEmb1 : emb 1 = 1)
    (hEmbAdd : ∀ x y, emb (x + y) = emb x + emb y) (hEmbMul : ∀ x y, emb (x * y) = emb x * emb y)
    {K k₀ : Nat} (hk₀ : k₀ < K)
    (S t u c : Nat → F) (ρ : F) (r b : E)
    (hρ : Tr ρ = 1) (hu : Tr (u k₀) = 0) (hc : c k₀ = 0 ∨ c k₀ = 1)
    (hfalse : Tr (S k₀) ≠ c k₀)
    (δ δ' : Nat → E) (a a' : E)
    (hagree : ∀ k, k < K → k ≠ k₀ → δ k = δ' k)
    (heq1 : a = r + psum K (fun k => δ k * emb (t k)))
    (heq2 : b + psum K (fun k => (δ k * δ k) * emb (S k + t k)) =
      a * a + psum K (fun k => (δ k * δ k) * emb (u k + c k * ρ)))
    (heq1' : a' = r + psum K (fun k => δ' k * emb (t k)))
    (heq2' : b + psum K (fun k => (δ' k * δ' k) * emb (S k + t k)) =
      a' * a' + psum K (fun k => (δ' k * δ' k) * emb (u k + c k * ρ))) :
    δ k₀ = δ' k₀ := by
  let defect : Nat → F := fun k => S k + u k + c k * ρ + (t k * t k + t k)
  have hdef_ne : defect k₀ ≠ 0 := fun h0 =>
    hfalse (trace_zero_defect_implies_claim_bit h2F Tr hTrAdd hTrFrob hu hρ hc h0)
  have hemb_ne : emb (defect k₀) ≠ 0 := field_hom_inj emb hEmb1 hEmbMul hdef_ne
  -- Reduce Eq 1 + Eq 2 to `(b + r^2) + ∑ δ_k^2 * emb(defect k) = 0`.
  have hreduce : ∀ (d : Nat → E) (av : E),
      av = r + psum K (fun k => d k * emb (t k)) →
      b + psum K (fun k => (d k * d k) * emb (S k + t k)) =
        av * av + psum K (fun k => (d k * d k) * emb (u k + c k * ρ)) →
      b + r * r + psum K (fun k => (d k * d k) * emb (defect k)) = 0 := by
    intro d av h1 h2
    have hav2 : av * av = r * r + psum K (fun k => (d k * d k) * emb (t k * t k)) := by
      rw [h1, char2_sq_add h2E, psum_sq_char2 h2E]
      congr 1
      refine psum_congr K _ _ fun k _ => ?_
      rw [hEmbMul]; grind
    rw [hav2] at h2
    have hsum_eq : psum K (fun k => (d k * d k) * emb (defect k)) =
        psum K (fun k => (d k * d k) * emb (S k + t k)) +
        psum K (fun k => (d k * d k) * emb (u k + c k * ρ)) +
        psum K (fun k => (d k * d k) * emb (t k * t k)) := by
      rw [← psum_add, ← psum_add]
      refine psum_congr K _ _ fun k _ => ?_
      dsimp only [defect]
      rw [hEmbAdd, hEmbAdd, hEmbAdd, hEmbAdd, hEmbAdd, hEmbAdd]
      grind
    rw [hsum_eq]
    have hself := char2_add_self h2E (r * r + psum K (fun k => (d k * d k) * emb (t k * t k)) +
      psum K (fun k => (d k * d k) * emb (u k + c k * ρ)))
    calc b + r * r + (psum K (fun k => (d k * d k) * emb (S k + t k)) +
            psum K (fun k => (d k * d k) * emb (u k + c k * ρ)) +
            psum K (fun k => (d k * d k) * emb (t k * t k)))
        = (b + psum K (fun k => (d k * d k) * emb (S k + t k))) +
            (r * r + psum K (fun k => (d k * d k) * emb (t k * t k)) +
              psum K (fun k => (d k * d k) * emb (u k + c k * ρ))) := by grind
      _ = (r * r + psum K (fun k => (d k * d k) * emb (t k * t k)) +
            psum K (fun k => (d k * d k) * emb (u k + c k * ρ))) +
          (r * r + psum K (fun k => (d k * d k) * emb (t k * t k)) +
            psum K (fun k => (d k * d k) * emb (u k + c k * ρ))) := by rw [h2]
      _ = 0 := hself
  have hR1 := hreduce δ a heq1 heq2
  have hR2 := hreduce δ' a' heq1' heq2'
  have hdiff_sum : psum K (fun k => (δ k * δ k + δ' k * δ' k) * emb (defect k)) = 0 := by
    have hlin : psum K (fun k => (δ k * δ k + δ' k * δ' k) * emb (defect k)) =
        psum K (fun k => (δ k * δ k) * emb (defect k)) +
        psum K (fun k => (δ' k * δ' k) * emb (defect k)) := by
      rw [← psum_add]
      exact psum_congr K _ _ fun k _ => by grind
    rw [hlin]
    have hbr := char2_add_self h2E (b + r * r)
    calc psum K (fun k => (δ k * δ k) * emb (defect k)) +
            psum K (fun k => (δ' k * δ' k) * emb (defect k))
        = (b + r * r + psum K (fun k => (δ k * δ k) * emb (defect k))) +
          (b + r * r + psum K (fun k => (δ' k * δ' k) * emb (defect k))) +
          ((b + r * r) + (b + r * r)) := by grind
      _ = 0 := by rw [hR1, hR2, hbr]; grind
  have hsingle : psum K (fun k => (δ k * δ k + δ' k * δ' k) * emb (defect k)) =
      (δ k₀ * δ k₀ + δ' k₀ * δ' k₀) * emb (defect k₀) := by
    have hc' : psum K (fun k => (δ k * δ k + δ' k * δ' k) * emb (defect k)) =
        psum K (fun k => if k = k₀ then (δ k * δ k + δ' k * δ' k) * emb (defect k) else 0) := by
      refine psum_congr K _ _ fun k hk => ?_
      by_cases hkk : k = k₀
      · simp [hkk]
      · simp only [hkk, ↓reduceIte]
        rw [hagree k hk hkk, char2_add_self h2E]
        grind
    rw [hc', psum_single]
    simp [hk₀]
  rw [hsingle] at hdiff_sum
  have hsq0 : (δ k₀ + δ' k₀) * (δ k₀ + δ' k₀) = 0 := by
    rw [char2_sq_add h2E]
    have hinv := Field.mul_inv_cancel hemb_ne
    calc δ k₀ * δ k₀ + δ' k₀ * δ' k₀
        = ((δ k₀ * δ k₀ + δ' k₀ * δ' k₀) * emb (defect k₀)) * (emb (defect k₀))⁻¹ := by
            calc δ k₀ * δ k₀ + δ' k₀ * δ' k₀
                = (δ k₀ * δ k₀ + δ' k₀ * δ' k₀) * (emb (defect k₀) * (emb (defect k₀))⁻¹) := by rw [hinv]; grind
              _ = ((δ k₀ * δ k₀ + δ' k₀ * δ' k₀) * emb (defect k₀)) * (emb (defect k₀))⁻¹ := by grind
      _ = 0 := by rw [hdiff_sum]; grind
  by_cases hd : δ k₀ + δ' k₀ = 0
  · have := char2_add_self h2E (δ' k₀)
    grind
  · exfalso
    have hinv := Field.mul_inv_cancel hd
    have hz : δ k₀ + δ' k₀ = 0 := by
      calc δ k₀ + δ' k₀ = ((δ k₀ + δ' k₀) * (δ k₀ + δ' k₀)) * (δ k₀ + δ' k₀)⁻¹ := by
            calc δ k₀ + δ' k₀ = (δ k₀ + δ' k₀) * ((δ k₀ + δ' k₀) * (δ k₀ + δ' k₀)⁻¹) := by rw [hinv]; grind
              _ = ((δ k₀ + δ' k₀) * (δ k₀ + δ' k₀)) * (δ k₀ + δ' k₀)⁻¹ := by grind
        _ = 0 := by rw [hsq0]; grind
    exact hd hz

/-- `η_tr` batching soundness: if either Eq 1 (`e1 ≠ 0`) or Eq 2 (`e2 ≠ 0`) fails, then
`e1 + η * e2 = 0` holds for at most one challenge `η ∈ E`. -/
theorem trace_eta_batch_soundness (e1 e2 : E) (hfail : e1 ≠ 0 ∨ e2 ≠ 0) (η₁ η₂ : E)
    (h1 : e1 + η₁ * e2 = 0) (h2 : e1 + η₂ * e2 = 0) : η₁ = η₂ := by
  have he2 : e2 ≠ 0 := by
    intro hz
    rw [hz] at h1
    rcases hfail with h1ne | h2ne
    · exact h1ne (by grind)
    · exact h2ne hz
  have hdiff : (η₁ - η₂) * e2 = 0 := by grind
  have hinv := Field.mul_inv_cancel he2
  have hz : η₁ - η₂ = 0 := by
    calc η₁ - η₂ = ((η₁ - η₂) * e2) * e2⁻¹ := by
          calc η₁ - η₂ = (η₁ - η₂) * (e2 * e2⁻¹) := by rw [hinv]; grind
            _ = ((η₁ - η₂) * e2) * e2⁻¹ := by grind
      _ = 0 := by rw [hdiff]; grind
  grind

end TraceCheckSoundness

/-! ## Round-0 `CosetZkBaseFold` HVZK Simulator Bijection (`coset_zk_basefold_hvzk_uniform`) -/

section CosetHvzkBijection

variable {F E : Type} [Field F] [Field E] [DecidableEq F]

/-- Round-0 prover secret coins of `CosetZkBaseFold`:
upper-subcube LCH pad `padR`, `K` Artin–Schreier trace masks `tTrace`, trace linear mask `rTrace`,
and Protocol 7.1 interleaved mask table `omega`. -/
structure CosetRound0Coins (F E : Type) where
  padR : Nat → F
  tTrace : Nat → F
  rTrace : E
  omega : Nat → E

/-- Round-0 verifier view of `CosetZkBaseFold`:
trace masks `uTrace`, batched linear trace opening `aTrace`, `q ≤ 2^κ` queried coset codeword
openings `openedM`, the full Protocol 7.1 folded table `foldedOracle` (`P^γ`), and the mask
evaluation claim `maskClaim = ⟨ω, W⟩`. -/
structure CosetRound0View (F E : Type) where
  uTrace : Nat → F
  aTrace : E
  openedM : Nat → F
  foldedOracle : Nat → E
  maskClaim : E

/-- Deterministic verifier-view function for witness `(D, S)` under coins `coins`. -/
def cosetRound0View (β : Nat → F) (shift : F) (emb : F → E)
    (m κ K : Nat) (qIdx : Nat → Nat) (c : Nat → F) (ρ : F)
    (δ W : Nat → E) (γ : E)
    (D S : Nat → F) (coins : CosetRound0Coins F E) : CosetRound0View F E where
  uTrace k := S k + c k * ρ + (coins.tTrace k * coins.tTrace k + coins.tTrace k)
  aTrace := coins.rTrace + psum K (fun k => δ k * emb (coins.tTrace k))
  openedM i := lchEval β m (mobius m (fun y => D y + padTable m κ coins.padR y))
    (cosetPt β shift (qIdx i))
  foldedOracle y := lerpFoldChar2 γ (fun j => emb (D j + padTable m κ coins.padR j)) coins.omega y
  maskClaim := ip (2 ^ m) coins.omega W

/-- **Round-0 `CosetZkBaseFold` HVZK Simulator Bijection (`coset_zk_basefold_hvzk_uniform`)**:
For ANY two witnesses `(D₁, S₁)` and `(D₂, S₂)` agreeing on the public trace claim bits
`∀ k < K, Tr (S₁ k) = c k ∧ Tr (S₂ k) = c k` and the public linear evaluation claim
`⟨emb ∘ D₁, W⟩ = ⟨emb ∘ D₂, W⟩` (with `W` vanishing on the upper pad subcube `P_r`), any `γ ≠ 0`,
and any `q ≤ 2^κ` distinct coset query indices, there exists an explicit **self-inverse bijection**
`φ : CosetRound0Coins F E → CosetRound0Coins F E` (`∀ coins, φ (φ coins) = coins`) such that
for EVERY coin tuple `coins`, switching witness `(D₁, S₁)` to `(D₂, S₂)` under `φ coins` produces
the **exact same round-0 verifier view** across all five components (`uTrace`, `aTrace`, all `q`
coset openings `openedM`, the entire folded oracle `P^γ`, and the mask claim `⟨ω, W⟩`). -/
theorem coset_zk_basefold_hvzk_uniform
    (h2F : (2 : F) = 0) (h2E : (2 : E) = 0)
    (elems : List F) (hnodup : elems.Nodup) (hmem : ∀ x : F, x ∈ elems)
    (Tr : F → F) (hTrAdd : ∀ x y, Tr (x + y) = Tr x + Tr y)
    (hTrFrob : ∀ x, Tr (x * x) = Tr x) (hTrBit : ∀ x, Tr x = 0 ∨ Tr x = 1)
    (emb : F → E) (hEmb0 : emb 0 = 0)
    (hEmbAdd : ∀ x y, emb (x + y) = emb x + emb y)
    (β : Nat → F) (shift : F) {m κ d0 q K : Nat}
    (hκ : κ ≤ m) (hm : m ≤ d0) (hq : q ≤ 2 ^ κ)
    (hinj : ∀ a b, a < 2 ^ d0 → b < 2 ^ d0 → subspacePt β a = subspacePt β b → a = b)
    (hdisj : ∀ a b, a < 2 ^ d0 → b < 2 ^ d0 → cosetPt β shift a ≠ subspacePt β b)
    (qIdx : Nat → Nat)
    (hqIdx : ∀ i, i < q → qIdx i < 2 ^ d0)
    (hqDist : ∀ i j, i < q → j < q → i ≠ j → qIdx i ≠ qIdx j)
    (c : Nat → F) (ρ : F) (hρ : Tr ρ = 1)
    (δ W : Nat → E) (hWpad : ∀ y, y < 2 ^ m → inUpperSubcube m κ y → W y = 0)
    {γ : E} (hγ : γ ≠ 0)
    (D₁ S₁ D₂ S₂ : Nat → F)
    (hTrS : ∀ k, k < K → Tr (S₁ k) = c k ∧ Tr (S₂ k) = c k)
    (hEval : ip (2 ^ m) (fun y => emb (D₁ y)) W = ip (2 ^ m) (fun y => emb (D₂ y)) W) :
    ∃ φ : CosetRound0Coins F E → CosetRound0Coins F E,
      (∀ coins, φ (φ coins) = coins) ∧
      ∀ coins,
        let v₁ := cosetRound0View β shift emb m κ K qIdx c ρ δ W γ D₁ S₁ coins
        let v₂ := cosetRound0View β shift emb m κ K qIdx c ρ δ W γ D₂ S₂ (φ coins)
        (∀ k, k < K → v₂.uTrace k = v₁.uTrace k) ∧
        v₂.aTrace = v₁.aTrace ∧
        (∀ i, i < q → v₂.openedM i = v₁.openedM i) ∧
        (∀ y, y < 2 ^ m → v₂.foldedOracle y = v₁.foldedOracle y) ∧
        v₂.maskClaim = v₁.maskClaim := by
  -- Step 1: Extract Artin–Schreier shift `Δt k` satisfying `Δt k ^ 2 + Δt k = S₁ k + S₂ k` for `k < K`.
  have hExDeltaT : ∀ k, k < K → ∃ dt : F, dt * dt + dt = S₁ k + S₂ k := fun k hk => by
    have ⟨h1, h2⟩ := hTrS k hk
    have htr0 : Tr (S₁ k + S₂ k) = 0 := by rw [hTrAdd, h1, h2]; exact char2_add_self h2F (c k)
    exact artin_schreier_surjective_kerTr h2F elems hnodup hmem Tr hTrAdd hTrFrob hTrBit ⟨ρ, hρ⟩ htr0
  let Δt : Nat → F := fun k =>
    if hk : k < K then Classical.choose (hExDeltaT k hk) else 0
  have hΔt : ∀ k, k < K → Δt k * Δt k + Δt k = S₁ k + S₂ k := fun k hk => by
    simp only [Δt, hk, ↓reduceDIte]
    exact Classical.choose_spec (hExDeltaT k hk)
  -- Step 2: Extract upper-subcube pad shift `Δr` canceling `Enc_coset(D₁ + D₂)` on all `q` queries.
  let diffTarget : Nat → F := fun i =>
    lchEval β m (mobius m D₁) (cosetPt β shift (qIdx i)) +
    lchEval β m (mobius m D₂) (cosetPt β shift (qIdx i))
  obtain ⟨PΔ, hPΔ_supp, hPΔ_hit⟩ := coset_pad_restriction_surjective h2F β shift qIdx diffTarget
    hκ hm hq hinj hdisj hqIdx hqDist
  let Δr : Nat → F := fun yLo => PΔ (hiMask m κ + yLo)
  have hPadEq : ∀ y, y < 2 ^ m → padTable m κ Δr y = PΔ y := fun y hy => by
    unfold padTable
    by_cases hge : hiMask m κ ≤ y
    · simp only [hge, hy, and_self, ↓reduceIte, Δr]
      congr 1; omega
    · simp only [hge, false_and, ↓reduceIte]
      have hout : ¬ inUpperSubcube m κ y := by
        intro hin
        have hlt : y < hiMask m κ := by omega
        -- Any `y` in `inUpperSubcube m κ` satisfies `hiMask m κ ≤ y`.
        have hmask_le : hiMask m κ ≤ y := by
          have : (hiMask m κ &&& y) = hiMask m κ := by
            apply Nat.eq_of_testBit_eq
            intro j
            rw [Nat.testBit_and, hiMask_testBit hκ]
            by_cases hkj : κ ≤ j
            · by_cases hjm : j < m
              · simp [hkj, hjm, hin.2 j hkj hjm]
              · simp [hkj, hjm]
            · simp [hkj]
          rw [← this]
          exact Nat.and_le_right
        omega
      exact (hPΔ_supp y hy hout).symm
  -- Step 3: Define the explicit involution `φ` on round-0 coins.
  let ΔrTrace : E := psum K (fun k => δ k * emb (Δt k))
  let Δω : Nat → E := fun y => γ⁻¹ * (1 + γ) * emb (D₁ y + D₂ y + padTable m κ Δr y)
  let φ : CosetRound0Coins F E → CosetRound0Coins F E := fun coins =>
    { padR := fun yLo => coins.padR yLo + Δr yLo
      tTrace := fun k => coins.tTrace k + Δt k
      rTrace := coins.rTrace + ΔrTrace
      omega := fun y => coins.omega y + Δω y }
  refine ⟨φ, ?_, ?_⟩
  · -- Involution: `φ (φ coins) = coins` in char 2.
    intro coins
    cases coins with
    | mk padR tTrace rTrace omega =>
        dsimp only [φ]
        congr 1
        · funext yLo; have := char2_add_self h2F (Δr yLo); calc padR yLo + Δr yLo + Δr yLo = padR yLo + (Δr yLo + Δr yLo) := by grind
            _ = padR yLo := by rw [this]; grind
        · funext k; have := char2_add_self h2F (Δt k); calc tTrace k + Δt k + Δt k = tTrace k + (Δt k + Δt k) := by grind
            _ = tTrace k := by rw [this]; grind
        · have := char2_add_self h2E ΔrTrace; calc rTrace + ΔrTrace + ΔrTrace = rTrace + (ΔrTrace + ΔrTrace) := by grind
            _ = rTrace := by rw [this]; grind
        · funext y; have := char2_add_self h2E (Δω y); calc omega y + Δω y + Δω y = omega y + (Δω y + Δω y) := by grind
            _ = omega y := by rw [this]; grind
  · -- Exact preservation of ALL 5 components of `CosetRound0View`!
    intro coins
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- 1. `uTrace k` identical for all `k < K`.
      intro k hk
      dsimp only [cosetRound0View, φ]
      rw [char2_sq_add h2F (coins.tTrace k) (Δt k)]
      have hdt := hΔt k hk
      have hs2 := char2_add_self h2F (S₂ k)
      calc S₂ k + c k * ρ + (coins.tTrace k * coins.tTrace k + Δt k * Δt k + (coins.tTrace k + Δt k))
          = S₂ k + c k * ρ + (coins.tTrace k * coins.tTrace k + coins.tTrace k) + (Δt k * Δt k + Δt k) := by grind
        _ = S₂ k + c k * ρ + (coins.tTrace k * coins.tTrace k + coins.tTrace k) + (S₁ k + S₂ k) := by rw [hdt]
        _ = S₁ k + c k * ρ + (coins.tTrace k * coins.tTrace k + coins.tTrace k) + (S₂ k + S₂ k) := by grind
        _ = S₁ k + c k * ρ + (coins.tTrace k * coins.tTrace k + coins.tTrace k) := by rw [hs2]; grind
    · -- 2. `aTrace` identical.
      dsimp only [cosetRound0View, φ, ΔrTrace]
      have hsplit : psum K (fun k => δ k * emb (coins.tTrace k + Δt k)) =
          psum K (fun k => δ k * emb (coins.tTrace k)) + psum K (fun k => δ k * emb (Δt k)) := by
        rw [← psum_add]
        refine psum_congr K _ _ fun k _ => ?_
        rw [hEmbAdd]; grind
      rw [hsplit]
      have hself := char2_add_self h2E (psum K (fun k => δ k * emb (Δt k)))
      calc coins.rTrace + psum K (fun k => δ k * emb (Δt k)) +
              (psum K (fun k => δ k * emb (coins.tTrace k)) + psum K (fun k => δ k * emb (Δt k)))
          = coins.rTrace + psum K (fun k => δ k * emb (coins.tTrace k)) +
              (psum K (fun k => δ k * emb (Δt k)) + psum K (fun k => δ k * emb (Δt k))) := by grind
        _ = coins.rTrace + psum K (fun k => δ k * emb (coins.tTrace k)) := by rw [hself]; grind
    · -- 3. All `q ≤ 2^κ` coset openings `openedM i` identical.
      intro i hi
      dsimp only [cosetRound0View, φ]
      have hpad_lch : lchEval β m (mobius m (padTable m κ Δr)) (cosetPt β shift (qIdx i)) =
          diffTarget i := by
        have hmc : mobius m (padTable m κ Δr) = mobius m PΔ := by
          funext S; exact mobius_congr m _ _ S hPadEq
        rw [hmc]
        exact hPΔ_hit i hi
      have hdecomp : ∀ (D P : Nat → F),
          lchEval β m (mobius m (fun y => D y + P y)) (cosetPt β shift (qIdx i)) =
          lchEval β m (mobius m D) (cosetPt β shift (qIdx i)) +
          lchEval β m (mobius m P) (cosetPt β shift (qIdx i)) := fun D P => by
        have hm' : mobius m (fun y => D y + P y) = fun S => mobius m D S + mobius m P S := by
          funext S; exact mobius_add m D P S
        rw [hm', lchEval_add]
      have hpad2 : (fun y => D₂ y + padTable m κ (fun yLo => coins.padR yLo + Δr yLo) y) =
          (fun y => (D₂ y + padTable m κ coins.padR y) + padTable m κ Δr y) := by
        funext y; rw [padTable_add]; grind
      rw [hpad2, hdecomp, hdecomp D₂ _, hdecomp D₁ _, hpad_lch]
      dsimp only [diffTarget]
      have hself := char2_add_self h2F (lchEval β m (mobius m D₂) (cosetPt β shift (qIdx i)))
      calc lchEval β m (mobius m D₂) (cosetPt β shift (qIdx i)) +
              lchEval β m (mobius m (padTable m κ coins.padR)) (cosetPt β shift (qIdx i)) +
              (lchEval β m (mobius m D₁) (cosetPt β shift (qIdx i)) +
                lchEval β m (mobius m D₂) (cosetPt β shift (qIdx i)))
          = lchEval β m (mobius m D₁) (cosetPt β shift (qIdx i)) +
              lchEval β m (mobius m (padTable m κ coins.padR)) (cosetPt β shift (qIdx i)) +
              (lchEval β m (mobius m D₂) (cosetPt β shift (qIdx i)) +
                lchEval β m (mobius m D₂) (cosetPt β shift (qIdx i))) := by grind
        _ = lchEval β m (mobius m D₁) (cosetPt β shift (qIdx i)) +
              lchEval β m (mobius m (padTable m κ coins.padR)) (cosetPt β shift (qIdx i)) := by
            rw [hself]; grind
    · -- 4. Protocol 7.1 folded oracle `P^γ` identical at ALL `y < 2^m`.
      intro y _
      dsimp only [cosetRound0View, φ, lerpFoldChar2, Δω]
      rw [padTable_add, hEmbAdd, hEmbAdd, hEmbAdd, hEmbAdd, hEmbAdd]
      have hinv := Field.mul_inv_cancel hγ
      have hmul : γ * (γ⁻¹ * (1 + γ) * (emb (D₁ y) + emb (D₂ y) + emb (padTable m κ Δr y))) =
          (1 + γ) * (emb (D₁ y) + emb (D₂ y) + emb (padTable m κ Δr y)) := by
        calc γ * (γ⁻¹ * (1 + γ) * (emb (D₁ y) + emb (D₂ y) + emb (padTable m κ Δr y)))
            = (γ * γ⁻¹) * ((1 + γ) * (emb (D₁ y) + emb (D₂ y) + emb (padTable m κ Δr y))) := by grind
          _ = (1 + γ) * (emb (D₁ y) + emb (D₂ y) + emb (padTable m κ Δr y)) := by rw [hinv]; grind
      have hsD2 := char2_add_self h2E ((1 + γ) * emb (D₂ y))
      have hsP := char2_add_self h2E ((1 + γ) * emb (padTable m κ Δr y))
      calc (1 + γ) * (emb (D₂ y) + (emb (padTable m κ coins.padR y) + emb (padTable m κ Δr y))) +
              γ * (coins.omega y + γ⁻¹ * (1 + γ) * (emb (D₁ y) + emb (D₂ y) + emb (padTable m κ Δr y)))
          = (1 + γ) * (emb (D₂ y) + emb (padTable m κ coins.padR y) + emb (padTable m κ Δr y)) +
              γ * coins.omega y +
              γ * (γ⁻¹ * (1 + γ) * (emb (D₁ y) + emb (D₂ y) + emb (padTable m κ Δr y))) := by grind
        _ = (1 + γ) * (emb (D₂ y) + emb (padTable m κ coins.padR y) + emb (padTable m κ Δr y)) +
              γ * coins.omega y +
              (1 + γ) * (emb (D₁ y) + emb (D₂ y) + emb (padTable m κ Δr y)) := by rw [hmul]
        _ = (1 + γ) * (emb (D₁ y) + emb (padTable m κ coins.padR y)) + γ * coins.omega y +
              ((1 + γ) * emb (D₂ y) + (1 + γ) * emb (D₂ y)) +
              ((1 + γ) * emb (padTable m κ Δr y) + (1 + γ) * emb (padTable m κ Δr y)) := by grind
        _ = (1 + γ) * (emb (D₁ y) + emb (padTable m κ coins.padR y)) + γ * coins.omega y := by
            rw [hsD2, hsP]; grind
    · -- 5. Mask evaluation claim `⟨ω, W⟩` identical (since `⟨emb ∘ D₁, W⟩ = ⟨emb ∘ D₂, W⟩` and `W` vanishes on `P_r`).
      dsimp only [cosetRound0View, φ, ip, Δω]
      have hsplit : psum (2 ^ m) (fun y => (coins.omega y + γ⁻¹ * (1 + γ) * emb (D₁ y + D₂ y + padTable m κ Δr y)) * W y) =
          psum (2 ^ m) (fun y => coins.omega y * W y) +
          (γ⁻¹ * (1 + γ)) * (
            psum (2 ^ m) (fun y => emb (D₁ y) * W y) +
            psum (2 ^ m) (fun y => emb (D₂ y) * W y) +
            psum (2 ^ m) (fun y => emb (padTable m κ Δr y) * W y)) := by
        rw [← psum_add, ← psum_add, ← psum_mul_left, ← psum_add]
        refine psum_congr (2 ^ m) _ _ fun y _ => ?_
        rw [hEmbAdd, hEmbAdd]; grind
      rw [hsplit]
      have hpad_ip : psum (2 ^ m) (fun y => emb (padTable m κ Δr y) * W y) = 0 := by
        refine psum_zero_of (2 ^ m) _ fun y hy => ?_
        by_cases hin : inUpperSubcube m κ y
        · rw [hWpad y hy hin]; grind
        · rw [padTable_zero_outside hκ Δr y hy hin, hEmb0]; grind
      have hD_cancel : psum (2 ^ m) (fun y => emb (D₁ y) * W y) +
          psum (2 ^ m) (fun y => emb (D₂ y) * W y) = 0 := by
        have hEq : psum (2 ^ m) (fun y => emb (D₁ y) * W y) =
            psum (2 ^ m) (fun y => emb (D₂ y) * W y) := hEval
        rw [hEq]
        exact char2_add_self h2E _
      rw [hpad_ip, hD_cancel]
      grind

end CosetHvzkBijection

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

/-- Concrete `Enc(P)[1] = P(1)` unshifted leak over `GF2_64` (`gf64StdBasis 0 = 1`). -/
theorem gf64_unshifted_eval_at_one_leaks_word1 {m : Nat} (hm : 1 ≤ m) (P : Nat → GF2_64) :
    lchEval gf64StdBasis m (mobius m P) (1 : GF2_64) = P 1 := by
  have hb0 : gf64StdBasis 0 = (1 : GF2_64) := rfl
  rw [← hb0]
  exact unshifted_eval_at_beta0_leaks_word1 gf2_64_two_eq_zero gf64StdBasis
    (by rw [hb0]; exact fun h => Field.zero_ne_one h.symm) hm P

/-- Concrete `Enc(P)[1] = P(1)` unshifted leak over `BinExt320` (`binExtStdBasis 0 = 1`). -/
theorem binExt_unshifted_eval_at_one_leaks_word1 {m : Nat} (hm : 1 ≤ m) (P : Nat → BinExt320) :
    lchEval binExtStdBasis m (mobius m P) (1 : BinExt320) = P 1 := by
  have hb0 : binExtStdBasis 0 = (1 : BinExt320) := by
    apply K.ext
    decide +kernel
  rw [← hb0]
  exact unshifted_eval_at_beta0_leaks_word1 binExt320_two_eq_zero binExtStdBasis
    (by rw [hb0]; exact fun h => Field.zero_ne_one h.symm) hm P

/-- Iterated Frobenius `x ↦ x^(2^i)` on `GF2_64`. -/
def gf64Frob : Nat → GF2_64 → GF2_64
  | 0, x => x
  | i + 1, x => let y := gf64Frob i x; y * y

/-- Absolute field trace `Tr_{GF(2^64)/GF(2)}(x) = ∑_{i=0}^{63} x^(2^i)` on `GF2_64`. -/
def gf64Trace (x : GF2_64) : GF2_64 :=
  psum 64 (fun i => gf64Frob i x)

theorem gf64Frob_add (i : Nat) (x y : GF2_64) :
    gf64Frob i (x + y) = gf64Frob i x + gf64Frob i y := by
  induction i with
  | zero => rfl
  | succ i ih =>
      simp only [gf64Frob, ih]
      exact char2_sq_add gf2_64_two_eq_zero _ _

theorem gf64Frob_mul (i : Nat) (x y : GF2_64) :
    gf64Frob i (x * y) = gf64Frob i x * gf64Frob i y := by
  induction i with
  | zero => rfl
  | succ i ih =>
      simp only [gf64Frob, ih]
      grind

theorem gf64Frob_zero (i : Nat) : gf64Frob i (0 : GF2_64) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [gf64Frob, ih]; grind

theorem gf64Frob_one (i : Nat) : gf64Frob i (1 : GF2_64) = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [gf64Frob, ih]; grind

theorem gf64Frob_psum (i n : Nat) (f : Nat → GF2_64) :
    gf64Frob i (psum n f) = psum n (fun k => gf64Frob i (f k)) := by
  induction n with
  | zero => exact gf64Frob_zero i
  | succ n ih => simp only [psum, gf64Frob_add, ih]

theorem gf64Frob64_X : gf64Frob 64 GF2_64.X = GF2_64.X := by
  apply GF2_64.ext
  decide +kernel

private def basisStepOK : Bool :=
  (List.range 63).all fun r => gf64StdBasis (r + 1) == gf64StdBasis r * GF2_64.X

private theorem basisStepOK_eq : basisStepOK = true := by decide +kernel

theorem gf64StdBasis_succ (r : Nat) (hr : r + 1 < 64) :
    gf64StdBasis (r + 1) = gf64StdBasis r * GF2_64.X := by
  have h := basisStepOK_eq
  simp only [basisStepOK, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h r (by omega)

theorem gf64Frob64_basis : ∀ r, r < 64 → gf64Frob 64 (gf64StdBasis r) = gf64StdBasis r := by
  intro r hr
  induction r with
  | zero => exact gf64Frob_one 64
  | succ r ih =>
      rw [gf64StdBasis_succ r hr, gf64Frob_mul, ih (by omega), gf64Frob64_X]

theorem gf64Frob64_id (x : GF2_64) : gf64Frob 64 x = x := by
  have hx : x = psum 64 (fun b => if x.val.testBit b then gf64StdBasis b else 0) := by
    have h := subspacePt_gf64StdBasis x.isLt
    rw [subspacePt_eq_psum gf64StdBasis x.isLt, GF2_64.ofNat_val] at h
    exact h.symm
  calc gf64Frob 64 x
      = gf64Frob 64 (psum 64 (fun b => if x.val.testBit b then gf64StdBasis b else 0)) :=
          congrArg (gf64Frob 64) hx
    _ = psum 64 (fun b => gf64Frob 64 (if x.val.testBit b then gf64StdBasis b else 0)) :=
          gf64Frob_psum 64 64 _
    _ = psum 64 (fun b => if x.val.testBit b then gf64StdBasis b else 0) := by
          refine psum_congr 64 _ _ fun b hb => ?_
          by_cases htb : x.val.testBit b = true
          · simp only [htb, ↓reduceIte, gf64Frob64_basis b hb]
          · simp only [htb, Bool.false_eq_true, ↓reduceIte, gf64Frob_zero]
    _ = x := hx.symm

theorem gf64Trace_add (x y : GF2_64) : gf64Trace (x + y) = gf64Trace x + gf64Trace y := by
  unfold gf64Trace
  rw [← psum_add]
  exact psum_congr 64 _ _ fun i _ => gf64Frob_add i x y

theorem gf64Frob_sq (i : Nat) (x : GF2_64) : gf64Frob i (x * x) = gf64Frob (i + 1) x := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [gf64Frob, ih]

theorem gf64Trace_frob (x : GF2_64) : gf64Trace (x * x) = gf64Trace x := by
  unfold gf64Trace
  have h1 : psum 64 (fun i => gf64Frob i (x * x)) = psum 64 (fun i => gf64Frob (i + 1) x) :=
    psum_congr 64 _ _ fun i _ => gf64Frob_sq i x
  rw [h1]
  have hshift : psum 64 (fun i => gf64Frob i x) + gf64Frob 64 x =
      gf64Frob 0 x + psum 64 (fun i => gf64Frob (i + 1) x) := by
    let f : Nat → GF2_64 := fun i => gf64Frob i x
    have hsplit : psum (1 + 64) f = psum 1 f + psum 64 (fun i => f (1 + i)) := psum_split 1 64 f
    have hp1 : psum 1 f = f 0 := by show (0 : GF2_64) + f 0 = f 0; grind
    have hc : psum 64 (fun i => f (1 + i)) = psum 64 (fun i => f (i + 1)) :=
      psum_congr 64 _ _ fun i _ => by rw [Nat.add_comm]
    calc psum 64 f + f 64 = psum (64 + 1) f := rfl
      _ = psum (1 + 64) f := rfl
      _ = psum 1 f + psum 64 (fun i => f (1 + i)) := hsplit
      _ = f 0 + psum 64 (fun i => f (i + 1)) := by rw [hp1, hc]
  rw [gf64Frob64_id x] at hshift
  change psum 64 (fun i => gf64Frob (i + 1) x) = psum 64 (fun i => gf64Frob i x)
  have hself := char2_add_self gf2_64_two_eq_zero x
  have h0 : gf64Frob 0 x = x := rfl
  rw [h0] at hshift
  grind

theorem gf64Trace_bit (x : GF2_64) : gf64Trace x = 0 ∨ gf64Trace x = 1 := by
  have hsq : gf64Trace x * gf64Trace x = gf64Trace x := by
    have hmul : gf64Trace x * gf64Trace x = psum 64 (fun i => gf64Frob i x * gf64Frob i x) := by
      unfold gf64Trace
      exact psum_sq_char2 gf2_64_two_eq_zero 64 (fun i => gf64Frob i x)
    have hc : psum 64 (fun i => gf64Frob i x * gf64Frob i x) = gf64Trace (x * x) := by
      unfold gf64Trace
      refine psum_congr 64 _ _ fun i _ => ?_
      rw [gf64Frob_sq]; rfl
    rw [hmul, hc, gf64Trace_frob]
  by_cases h0 : gf64Trace x = 0
  · exact Or.inl h0
  · right
    have hinv := Field.mul_inv_cancel h0
    calc gf64Trace x = (gf64Trace x * gf64Trace x) * (gf64Trace x)⁻¹ := by
          calc gf64Trace x = gf64Trace x * (gf64Trace x * (gf64Trace x)⁻¹) := by rw [hinv]; grind
            _ = (gf64Trace x * gf64Trace x) * (gf64Trace x)⁻¹ := by grind
      _ = gf64Trace x * (gf64Trace x)⁻¹ := by rw [hsq]
      _ = 1 := hinv

/-- Concrete trace-1 witness in `GF2_64`: `Tr_{GF(2^64)/GF(2)}(X^63) = 1`. -/
theorem gf64Trace_X63_eq_one : gf64Trace (gf64StdBasis 63) = 1 := by
  apply GF2_64.ext
  decide +kernel

/-- Concrete `GF2_64` `ker Tr` cardinality: `|ker gf64Trace| = 2^63`. -/
theorem gf64_kerTr_card_eq :
    (GF2_64.elems.filter (fun x => decide (gf64Trace x = 0))).length = 2 ^ 63 := by
  have h := kerTr_card_half gf2_64_two_eq_zero GF2_64.elems GF2_64.nodup_elems GF2_64.mem_elems
    gf64Trace gf64Trace_add gf64Trace_bit ⟨gf64StdBasis 63, gf64Trace_X63_eq_one⟩
  rw [GF2_64.length_elems] at h
  omega

/-- Concrete `GF2_64` Artin–Schreier 2-to-1 uniformity onto `ker gf64Trace`. -/
theorem gf64_artin_schreier_fiber_eq_two {z : GF2_64} (hz : gf64Trace z = 0) :
    (GF2_64.elems.filter (fun t => decide (t * t + t = z))).length = 2 :=
  artin_schreier_fiber_eq_two gf2_64_two_eq_zero GF2_64.elems GF2_64.nodup_elems GF2_64.mem_elems
    gf64Trace gf64Trace_add gf64Trace_frob gf64Trace_bit ⟨gf64StdBasis 63, gf64Trace_X63_eq_one⟩ hz

/-- Concrete `GF2_64` trace-masking uniformity: `U = S + c·ρ + t^2 + t` is uniform 2-to-1 on
`ker gf64Trace` whenever `gf64Trace S = c` (`c ∈ {0, 1}`, `gf64Trace ρ = 1`). -/
theorem gf64_trace_mask_uniform_on_kerTr {ρ S c : GF2_64}
    (hρ : gf64Trace ρ = 1) (hc : c = 0 ∨ c = 1) (hS : gf64Trace S = c) (u : GF2_64) :
    (GF2_64.elems.filter (fun t => decide (S + c * ρ + (t * t + t) = u))).length =
      if gf64Trace u = 0 then 2 else 0 :=
  trace_mask_uniform_on_kerTr gf2_64_two_eq_zero GF2_64.elems GF2_64.nodup_elems GF2_64.mem_elems
    gf64Trace gf64Trace_add gf64Trace_frob gf64Trace_bit hρ hc hS u

end ConcreteFields

end Dsig.Crypto.CosetZkBaseFold
