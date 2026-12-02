import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Agreement
import ArkLib.Data.CodingTheory.ReedSolomon.HiddenDerivative.Parameters.Johnson.FiniteBounds
import ArkLib.Data.Probability.Instances
import DsigArk.Johnson
import Dsig.ConcreteSecurity.WhirShipped

/-!
# The Johnson-linear agreement bound of the WHIR schedules, from ArkLib

`arkMca d k theta` is the mutual correlated agreement error, in ArkLib's sense, of the
Reed-Solomon codes of dimension `k` on `2^d` points of `E = GF(p^5)`: the largest fraction of
challenges `x ∈ E` at which `CoreDefinitions.IsMCA` holds for the affine line generator
`x ↦ (1, x)`, ArkLib's `ReedSolomon.code dom k` and a pair of words, at relative distance
`1 - theta`, over every domain and word pair. `arkMca_eq_mcaError` identifies it with
`⨆ dom, CoreDefinitions.mcaError (AffineLineGenerator E) (ReedSolomon.code dom k) (1 - theta)`.

`arkMca_le_jlCodeMca` proves the agreement half of
`Dsig.ConcreteSecurity.Whir.DKT26_Thm5_12_JohnsonLinear_Preprint` for it, from ArkLib's proof of
Dao-Kominers-Thaler (ePrint 2026/2056) Theorem 5.12: `ReedSolomon.johnson_lineMCA_probability`
bounds the error by `johnsonE0 / |E|`, and `ReedSolomon.HiddenDerivative.johnsonE0_lt_closed` bounds
`johnsonE0` by `(8/3) n t^3 / rho_-`. With the list half (`DsigArk.Johnson.arkList_johnson`),
`arkModel_DKT26` is the whole hypothesis for the interpretation `arkModel`, and the shipped
Johnson-linear schedules' round-by-round bound rests on `ACFY24_Thm5_2_RbrTerms` and, for
schedules with proof of work, `ProofOfWork_RbrTerms_AsAnalysed` (`shippedJL_rbr_ark`), and the
Johnson-linear pair openings' on `PairRbrTerms_AsAnalysed` and `PairProofOfWork_RbrTerms_AsAnalysed`
(`shippedPairsJL_rbr_ark`). Those four, `CDHZ25_QromEnvelope` and `RomEnvelope_AsStated` remain
named hypotheses: no model of the WHIR verifier or of its compiled
argument defines `rbr`, `qrom` or `rom`.
-/

open Finset Dsig.ConcreteSecurity Dsig.ConcreteSecurity.Whir CoreDefinitions DsigArk
open scoped ProbabilityTheory ENNReal

namespace DsigArk.JL

/-- A fraction as a real number. -/
noncomputable def fr (x : Frac) : ℝ := (x.num : ℝ) / x.den

theorem fr_den_pos (x : Frac) : (0 : ℝ) < x.den := by exact_mod_cast x.pos

open Classical in
/-- The challenges `x ∈ E` at which ArkLib's mutual correlated agreement event holds for the
word pair `U` and the dimension-`k` code on `dom`, at relative distance `1 - theta`. -/
noncomputable def badSet {n : ℕ} (dom : Fin n ↪ E) (k : ℕ) (theta : Frac) (U : Fin 2 → Fin n → E) :
    Finset E :=
  univ.filter fun x => IsMCA (AffineLineGenerator E) (ReedSolomon.code dom k) x U (1 - fr theta)

/-- **ArkLib's mutual correlated agreement error of the dimension-`k` Reed-Solomon codes on `2^d`
points of `E`**, at agreement `theta`, as a fraction over `|E|`: the most bad challenges over
every domain and word pair. -/
noncomputable def arkMca (d k : ℕ) (theta : Frac) : Frac :=
  overE (sSup {b | ∃ (dom : Fin (2 ^ d) ↪ E) (U : Fin 2 → Fin (2 ^ d) → E), b = #(badSet dom k theta U)})

theorem prob_eq {n : ℕ} (dom : Fin n ↪ E) (k : ℕ) (theta : Frac) (U : Fin 2 → Fin n → E) :
    Pr_{let x ←$ᵖ E}[IsMCA (AffineLineGenerator E) (ReedSolomon.code dom k) x U (1 - fr theta)]
      = ENNReal.ofReal ((#(badSet dom k theta U) : ℝ) / fieldE) := by
  classical
  rw [← card_E]
  unfold badSet
  convert Probability.prob_uniform_eq_ofReal (F := E) _

theorem badSet_card_le {n : ℕ} (dom : Fin n ↪ E) (k : ℕ) (theta : Frac) (U : Fin 2 → Fin n → E) :
    #(badSet dom k theta U) ≤ fieldE :=
  card_E ▸ card_le_univ _

/-- `arkMca` is ArkLib's `mcaError`, the worst case over the domains of `2^d` points. -/
theorem arkMca_eq_mcaError (d k : ℕ) (theta : Frac) :
    ENNReal.ofReal (((arkMca d k theta).num : ℝ) / (arkMca d k theta).den)
      = ⨆ dom : Fin (2 ^ d) ↪ E, mcaError (AffineLineGenerator E) (ReedSolomon.code dom k) (1 - fr theta) := by
  set S := {b | ∃ (dom : Fin (2 ^ d) ↪ E) (U : Fin 2 → Fin (2 ^ d) → E), b = #(badSet dom k theta U)}
  have hbdd : BddAbove S := ⟨fieldE, by rintro b ⟨dom, U, rfl⟩; exact badSet_card_le dom k theta U⟩
  show ENNReal.ofReal (((sSup S : ℕ) : ℝ) / fieldE) = _
  apply le_antisymm
  · by_cases hne : S.Nonempty
    · obtain ⟨dom, U, hS⟩ := Nat.sSup_mem hne hbdd
      rw [hS, ← prob_eq]
      exact le_iSup_of_le dom (le_iSup_of_le U le_rfl)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
      simp
  · refine iSup_le fun dom => iSup_le fun U => ?_
    rw [prob_eq]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast le_csSup hbdd ⟨dom, U, rfl⟩

/-- `x / y ≤ ceil (x / y)` for the `Nat` ceiling division of `Whir.lean`. -/
theorem le_ceilDiv (x y : ℕ) (hy : 0 < y) : (x : ℝ) / y ≤ (ceilDiv x y : ℕ) := by
  rw [div_le_iff₀ (by exact_mod_cast hy)]
  have h := Nat.div_add_mod (x + y - 1) y
  have hm := Nat.mod_lt (x + y - 1) hy
  have : x ≤ ceilDiv x y * y := by
    unfold ceilDiv
    generalize (x + y - 1) / y = q at *
    generalize (x + y - 1) % y = r at *
    rw [Nat.mul_comm q]
    omega
  exact_mod_cast this

/-- **The count.** For the dimension-`(D+1)` code on `n` points with `1 ≤ D ≤ n - 2`, an
agreement `theta ≤ 1` and a fraction `s ≥ sqrt (D / n)` below `theta`, at most
`(2 m + 1)^3 n^2 / (3 D)` challenges are bad, `m = max (ceil (s / (2 (theta - s))), 3)`: from
`ReedSolomon.johnson_lineMCA_probability` at `eta = theta - sqrt (D / n)` and
`ReedSolomon.HiddenDerivative.johnsonE0_lt_closed`. -/
theorem card_badSet_lt {n D : ℕ} (hD : 1 ≤ D) (hDn : D + 2 ≤ n) (s theta : Frac)
    (hsq : D * (s.den * s.den) ≤ s.num * s.num * n) (hst : s.num * theta.den < theta.num * s.den)
    (hθ1 : theta.num ≤ theta.den) (dom : Fin n ↪ E) (U : Fin 2 → Fin n → E) :
    #(badSet dom (D + 1) theta U) * (3 * D) <
      (2 * Nat.max (ceilDiv (s.num * theta.den) (2 * (theta.num * s.den - s.num * theta.den))) 3 + 1) ^ 3
        * n ^ 2 := by
  classical
  set m := Nat.max (ceilDiv (s.num * theta.den) (2 * (theta.num * s.den - s.num * theta.den))) 3 with hm
  set ρ : ℝ := ReedSolomon.HiddenDerivative.johnsonRhoMinus n D with hρdef
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hρ : ρ = (D : ℝ) / n := rfl
  have hρpos : 0 < ρ := by rw [hρ]; positivity
  have hsden := fr_den_pos s
  have hθden := fr_den_pos theta
  -- `sqrt rho_- ≤ s < theta ≤ 1`
  have hs0 : 0 ≤ fr s := by unfold fr; positivity
  have hsr : √ρ ≤ fr s := by
    rw [Real.sqrt_le_left hs0]
    rw [hρ, fr, div_pow, div_le_div_iff₀ hn (by positivity), sq, sq]
    exact_mod_cast hsq
  have hst' : fr s < fr theta := by
    unfold fr
    rw [div_lt_div_iff₀ hsden hθden]
    exact_mod_cast hst
  have hθle : fr theta ≤ 1 := by
    unfold fr
    rw [div_le_one hθden]
    exact_mod_cast hθ1
  set eta : ℝ := fr theta - √ρ with heta_def
  have heta : 0 < eta := by rw [heta_def]; linarith
  have hagree : ReedSolomon.HiddenDerivative.johnsonAgreement n D eta = fr theta := by
    unfold ReedSolomon.HiddenDerivative.johnsonAgreement; rw [← hρdef, heta_def]; ring
  have ha : ReedSolomon.HiddenDerivative.johnsonAgreement n D eta ≤ 1 := hagree ▸ hθle
  have hDn' : D ≤ n - 2 := by omega
  -- ArkLib: the error is at most `johnsonE0 / |E|`, and `johnsonE0 < (8/3) n t^3 / rho_-`
  have hmca := ReedSolomon.johnson_lineMCA_probability n D eta hD hDn' heta ha (F := E) dom
  have hAn : ⌈ReedSolomon.HiddenDerivative.johnsonAgreement n D eta * n⌉₊ ≤ n :=
    Nat.ceil_le.mpr (by nlinarith [hn])
  have hE0 := ReedSolomon.HiddenDerivative.johnsonE0_lt_closed hD hDn' heta ha (Nat.le_ceil _) hAn
  set E0 := ReedSolomon.HiddenDerivative.johnsonE0 n D ⌈ReedSolomon.HiddenDerivative.johnsonAgreement n D eta * n⌉₊ eta
  have hU : Pr_{let x ←$ᵖ E}[IsMCA (AffineLineGenerator E) (ReedSolomon.code dom (D + 1)) x U
      (1 - ReedSolomon.HiddenDerivative.johnsonAgreement n D eta)]
      ≤ mcaError (AffineLineGenerator E) (ReedSolomon.code dom (D + 1))
        (1 - ReedSolomon.HiddenDerivative.johnsonAgreement n D eta) :=
    le_iSup (fun U => Pr_{let x ←$ᵖ E}[IsMCA (AffineLineGenerator E) (ReedSolomon.code dom (D + 1)) x U
      (1 - ReedSolomon.HiddenDerivative.johnsonAgreement n D eta)]) U
  rw [hagree, prob_eq] at hU
  rw [hagree] at hmca
  have hle := le_trans (le_trans hU hmca) (min_le_right _ _)
  rw [card_E] at hle
  have hE : (0 : ℝ) < fieldE := by exact_mod_cast fieldE_pos
  -- the multiplicity: `johnsonM n D eta ≤ m`
  have hM : ReedSolomon.HiddenDerivative.johnsonM n D eta ≤ m := by
    have hm' : m = max (ceilDiv (s.num * theta.den) (2 * (theta.num * s.den - s.num * theta.den))) 3 := rfl
    rw [hm']
    unfold ReedSolomon.HiddenDerivative.johnsonM
    refine max_le_max ?_ le_rfl
    rw [Nat.ceil_le, ← hρdef]
    have hy : 0 < 2 * (theta.num * s.den - s.num * theta.den) := by omega
    have hY : (0 : ℝ) < ((2 * (theta.num * s.den - s.num * theta.den) : ℕ) : ℝ) := by exact_mod_cast hy
    refine le_trans ?_ (le_ceilDiv _ _ hy)
    have hxb : √ρ * (s.den : ℝ) ≤ s.num := (le_div_iff₀ hsden).mp hsr
    have hce : (s.num : ℝ) * theta.den * ((theta.num : ℝ) / theta.den) = s.num * theta.num := by
      field_simp
    rw [div_le_div_iff₀ (by linarith) hY]
    push_cast [Nat.cast_sub hst.le]
    rw [heta_def]
    unfold fr
    nlinarith [mul_le_mul_of_nonneg_left hxb (Nat.cast_nonneg theta.num : (0 : ℝ) ≤ theta.num), hce]
  have hT : ReedSolomon.HiddenDerivative.johnsonT n D eta ≤ (m : ℝ) + 1 / 2 := by
    unfold ReedSolomon.HiddenDerivative.johnsonT
    have : (ReedSolomon.HiddenDerivative.johnsonM n D eta : ℝ) ≤ m := by exact_mod_cast hM
    linarith
  have hT0 : 0 ≤ ReedSolomon.HiddenDerivative.johnsonT n D eta := by
    unfold ReedSolomon.HiddenDerivative.johnsonT; positivity
  have hclosed : (8 / 3 : ℝ) * n * ReedSolomon.HiddenDerivative.johnsonT n D eta ^ 3 / ρ
      ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 3 * (n : ℝ) ^ 2 / (3 * D) := by
    have h3 : ReedSolomon.HiddenDerivative.johnsonT n D eta ^ 3 ≤ ((m : ℝ) + 1 / 2) ^ 3 := pow_le_pow_left₀ hT0 hT 3
    have hD0 : (D : ℝ) ≠ 0 := by positivity
    have e1 : (8 / 3 : ℝ) * n * ReedSolomon.HiddenDerivative.johnsonT n D eta ^ 3 / ρ
        = (8 * (n : ℝ) ^ 2 / (3 * D)) * ReedSolomon.HiddenDerivative.johnsonT n D eta ^ 3 := by
      rw [hρ]; field_simp; try ring
    have e2 : ((2 * m + 1 : ℕ) : ℝ) ^ 3 * (n : ℝ) ^ 2 / (3 * D)
        = (8 * (n : ℝ) ^ 2 / (3 * D)) * ((m : ℝ) + 1 / 2) ^ 3 := by
      push_cast; field_simp; try ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  -- from `ofReal (#bad / |E|) ≤ ofReal (E0 / |E|)` to the count
  rcases (ENNReal.ofReal_le_ofReal_iff').mp hle with h | h
  · have hb : (#(badSet dom (D + 1) theta U) : ℝ) ≤ E0 := by
      rwa [div_le_div_iff_of_pos_right hE] at h
    have : (#(badSet dom (D + 1) theta U) : ℝ) * (3 * D) < ((2 * m + 1 : ℕ) : ℝ) ^ 3 * (n : ℝ) ^ 2 := by
      have := lt_of_le_of_lt hb (lt_of_lt_of_le hE0 hclosed)
      rwa [lt_div_iff₀ (by positivity)] at this
    exact_mod_cast this
  · have h0 : #(badSet dom (D + 1) theta U) = 0 := by
      have : (#(badSet dom (D + 1) theta U) : ℝ) ≤ 0 := by
        rwa [div_le_iff₀ hE, zero_mul] at h
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    rw [h0, zero_mul]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))

/-- **`[DKT26]` Theorem 5.12 for the WHIR codes, from ArkLib.** For the dimension-`k` code on `2^d`
points at an agreement `theta` meeting `jlCodeCert`, ArkLib's mutual correlated agreement error
is at most `jlCodeMca d k theta`. -/
theorem arkMca_le_jlCodeMca {d k : ℕ} {theta : Frac} (hc : jlCodeCert d k theta = true) :
    arkMca d k theta ≤ jlCodeMca d k theta := by
  simp only [jlCodeCert, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hk2, hkn⟩, hsq⟩, hst⟩, hθ1⟩ := hc
  have hsq' := (Frac.le_def _ _).mp hsq
  have hst' := (Frac.lt_def _ _).mp hst
  have hθ1' := (Frac.le_def _ _).mp hθ1
  obtain ⟨D, rfl⟩ : ∃ D, k = D + 1 := ⟨k - 1, by omega⟩
  generalize hs : sqrtHi (rhoMinus d (D + 1)) = s at hsq' hst'
  have hsq'' : D * (s.den * s.den) ≤ s.num * s.num * 2 ^ d := by
    have := hsq'
    simp only [rhoMinus, Nat.add_sub_cancel] at this
    exact this
  have hθ1'' : theta.num ≤ theta.den := by
    have : theta.num * 1 ≤ 1 * theta.den := hθ1'
    omega
  set N := (2 * jlM d (D + 1) theta + 1) ^ 3 * (2 ^ d) ^ 2
  have hcount : ∀ (dom : Fin (2 ^ d) ↪ E) (U : Fin 2 → Fin (2 ^ d) → E),
      #(badSet dom (D + 1) theta U) * (3 * D) ≤ N := by
    intro dom U
    show _ ≤ (2 * jlM d (D + 1) theta + 1) ^ 3 * (2 ^ d) ^ 2
    have := card_badSet_lt (by omega) (by omega) s theta hsq'' hst' hθ1'' dom U
    have hjlM : jlM d (D + 1) theta
        = Nat.max (ceilDiv (s.num * theta.den) (2 * (theta.num * s.den - s.num * theta.den))) 3 := by
      simp only [jlM, hs]
    rw [hjlM]
    exact this.le
  have hpos : 0 < 3 * D := by omega
  have hS : sSup {b | ∃ (dom : Fin (2 ^ d) ↪ E) (U : Fin 2 → Fin (2 ^ d) → E),
      b = #(badSet dom (D + 1) theta U)} ≤ N / (3 * D) := by
    apply csSup_le'
    rintro b ⟨dom, U, rfl⟩
    exact (Nat.le_div_iff_mul_le hpos).mpr (hcount dom U)
  have hden : 0 < 3 * (D + 1 - 1) * fieldE := by simpa using Nat.mul_pos hpos fieldE_pos
  unfold arkMca jlCodeMca Frac.ofDiv
  rw [dif_pos hden]
  show _ * (3 * (D + 1 - 1) * fieldE) ≤ N * fieldE
  rw [Nat.add_sub_cancel, ← Nat.mul_assoc]
  refine Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_right _ hS) (Nat.div_mul_le_self _ _))

/-- The interpretation of `Unmodelled` whose list size and agreement error are those of ArkLib's
Reed-Solomon codes over `E`. `rbr`, `qrom` and `rom` stay free: the WHIR hypotheses are the only
constraints on them. -/
noncomputable def arkModel (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac) : Unmodelled :=
  ⟨Johnson.arkList, arkMca, rbr, qrom, rom⟩

theorem arkModel_rbr (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac) :
    (arkModel rbr qrom rom).rbr = rbr := rfl
theorem arkModel_qrom (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac) :
    (arkModel rbr qrom rom).qrom = qrom := rfl
theorem arkModel_rom (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac) :
    (arkModel rbr qrom rom).rom = rom := rfl

/-- **`DKT26_Thm5_12_JohnsonLinear_Preprint` holds for ArkLib's Reed-Solomon codes over `E`**:
the list half by the Johnson bound, the agreement half by ArkLib's proof of `[DKT26]`
Theorem 5.12. -/
theorem arkModel_DKT26 (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac) :
    DKT26_Thm5_12_JohnsonLinear_Preprint (arkModel rbr qrom rom) :=
  ⟨fun d rho sHi j h0 hS hj => Johnson.arkList_johnson d rho sHi j h0 hS hj,
   fun _ _ _ hc => arkMca_le_jlCodeMca hc⟩

/-- **The shipped Johnson-linear schedules, round-by-round**, for ArkLib's Reed-Solomon codes:
`rbr ≤ 2^-264` under the WHIR round-by-round claims `ACFY24_Thm5_2_RbrTerms` and
`ProofOfWork_RbrTerms_AsAnalysed` alone. -/
theorem shippedJL_rbr_ark (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac)
    (hW : ACFY24_Thm5_2_RbrTerms (arkModel rbr qrom rom))
    (hG : ProofOfWork_RbrTerms_AsAnalysed (arkModel rbr qrom rom)) : ∀ p ∈ shippedJL, rbr p.2 ≤ Frac.twoNeg 264 := by
  have h := shippedJL_rbr _ (arkModel_DKT26 rbr qrom rom) hW hG
  rwa [arkModel_rbr] at h

/-- The shipped Johnson-linear schedules at `2^64` quantum queries: at most `2^-128` under
`ACFY24_Thm5_2_RbrTerms` and `CDHZ25_QromEnvelope`. -/
theorem shippedJL_qrom_ark (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac)
    (hW : ACFY24_Thm5_2_RbrTerms (arkModel rbr qrom rom))
    (hG : ProofOfWork_RbrTerms_AsAnalysed (arkModel rbr qrom rom)) (hQ : CDHZ25_QromEnvelope (arkModel rbr qrom rom)) :
    ∀ p ∈ shippedJL, qrom p.2 logQueryBudget ≤ Frac.twoNeg targetBits := by
  have h := shippedJL_qrom _ (arkModel_DKT26 rbr qrom rom) hW hG hQ
  rwa [arkModel_qrom] at h

/-- The shipped Johnson-linear schedules at `2^64` classical queries: at most `2^-200` under
`ACFY24_Thm5_2_RbrTerms` and `RomEnvelope_AsStated`. -/
theorem shippedJL_rom_ark (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac)
    (hW : ACFY24_Thm5_2_RbrTerms (arkModel rbr qrom rom))
    (hG : ProofOfWork_RbrTerms_AsAnalysed (arkModel rbr qrom rom)) (hR : RomEnvelope_AsStated (arkModel rbr qrom rom)) :
    ∀ p ∈ shippedJL, rom p.2 logQueryBudget ≤ Frac.twoNeg 200 := by
  have h := shippedJL_rom _ (arkModel_DKT26 rbr qrom rom) hW hG hR
  rwa [arkModel_rom] at h

/-- **The shipped Johnson-linear pair openings** (`n = 8..28`), for ArkLib's Reed-Solomon codes:
`rbrPair ≤ 2^-264` under the pair analyses `PairRbrTerms_AsAnalysed` and
`PairProofOfWork_RbrTerms_AsAnalysed` alone. -/
theorem shippedPairsJL_rbr_ark (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac)
    (rbrPair : PairSchedule → Frac) (hW : PairRbrTerms_AsAnalysed (arkModel rbr qrom rom) rbrPair)
    (hG : PairProofOfWork_RbrTerms_AsAnalysed (arkModel rbr qrom rom) rbrPair) :
    ∀ p ∈ shippedPairsJL, rbrPair p ≤ Frac.twoNeg 264 :=
  shippedPairsJL_rbr _ rbrPair (arkModel_DKT26 rbr qrom rom) hW hG

/-- The shipped Johnson-linear pair openings at `2^64` quantum queries: at most `2^-128` under
`PairRbrTerms_AsAnalysed` and `PairQromEnvelope`. -/
theorem shippedPairsJL_qrom_ark (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac)
    (rbrPair : PairSchedule → Frac) (qromPair : PairSchedule → ℕ → Frac)
    (hW : PairRbrTerms_AsAnalysed (arkModel rbr qrom rom) rbrPair)
    (hG : PairProofOfWork_RbrTerms_AsAnalysed (arkModel rbr qrom rom) rbrPair) (hQ : PairQromEnvelope rbrPair qromPair) :
    ∀ p ∈ shippedPairsJL, qromPair p logQueryBudget ≤ Frac.twoNeg targetBits :=
  shippedPairsJL_qrom _ rbrPair qromPair (arkModel_DKT26 rbr qrom rom) hW hG hQ

end DsigArk.JL
