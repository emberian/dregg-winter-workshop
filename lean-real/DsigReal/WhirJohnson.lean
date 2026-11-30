import DsigReal.WhirUD
import Mathlib.Tactic.Ring

/-!
# List sizes of the Johnson-regime WHIR rounds, from the Johnson bound

`rsList_johnson`: at agreement `johnsonTheta sHi j = sHi (1 + j/1024)` with `rho ≤ sHi^2`, a
word has at most `johnsonList rho j = ceil (512 / (j rho))` codewords of any Reed-Solomon code
on `2^d` points of `E` with rate at most `rho`. This is the list-size half of
`BCIKS20_Thm1_5_Johnson` and of `DKT26_Thm5_12_JohnsonLinear_Preprint`, proved for the
Reed-Solomon interpretation `rsModel`; the agreement halves are stated here as named hypotheses
about the defined `rsMca`, `BCGM25_L9_3_JohnsonMca` and `DKT26_Thm5_12_JohnsonLinearMca_Preprint`.

`rsMca` counts `ReedSolomon.badChallenges`, this package's mutual correlated agreement event.
The Mathlib package `lean-arklib` proves the Johnson-linear agreement half for ArkLib's event
(`CoreDefinitions.IsMCA` of the affine line generator) from ArkLib's proof of `[DKT26]`
Theorem 5.12; the two packages are on different Lean and Mathlib versions and the two events are
not identified here, so `DKT26_Thm5_12_JohnsonLinearMca_Preprint` stays a hypothesis in this one.
-/

open Finset Dsig.ConcreteSecurity Dsig.ConcreteSecurity.Whir DsigReal.ReedSolomon DsigReal.WhirUD

namespace DsigReal.WhirJohnson

/-- The arithmetic of `rsList_johnson`: from the Johnson bound at agreement `t ≥ sHi (1 + J/1024) n`
with `rho ≤ sHi^2` and dimension `k ≤ rho n`, `L J rho ≤ 512`. -/
theorem johnson_arith (L t n k A B R D J : ℕ) (hθ : A * (1024 + J) * n ≤ t * (B * 1024))
    (hρ : R * (B * B) ≤ A * A * D) (hk : k * D ≤ R * n) (hjohn : L * t ^ 2 ≤ n * t + L * n * (k - 1))
    (htn : t ≤ n) (hB : 0 < B) (hn : 0 < n) : L * (J * R) ≤ 512 * D := by
  have s1 : L * t ^ 2 ≤ n * n + L * n * k := by
    have : n * t ≤ n * n := Nat.mul_le_mul_left _ htn
    have : L * n * (k - 1) ≤ L * n * k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  have s2 : (A * (1024 + J) * n) ^ 2 ≤ (t * (B * 1024)) ^ 2 := Nat.pow_le_pow_left hθ 2
  have s3 : L * R * (B * B) * ((1024 + J) ^ 2 * n ^ 2) ≤ L * (A * A * D) * ((1024 + J) ^ 2 * n ^ 2) := by
    have := Nat.mul_le_mul_right ((1024 + J) ^ 2 * n ^ 2) (Nat.mul_le_mul_left L hρ)
    rwa [← Nat.mul_assoc L R] at this
  have s4 : L * (A * A * D) * ((1024 + J) ^ 2 * n ^ 2) = L * D * (A * (1024 + J) * n) ^ 2 := by ring
  have s5 : L * D * (A * (1024 + J) * n) ^ 2 ≤ L * D * (t * (B * 1024)) ^ 2 := Nat.mul_le_mul_left _ s2
  have s6 : L * D * (t * (B * 1024)) ^ 2 = D * (B * B * 1024 ^ 2) * (L * t ^ 2) := by ring
  have s7 : D * (B * B * 1024 ^ 2) * (L * t ^ 2) ≤ D * (B * B * 1024 ^ 2) * (n * n + L * n * k) :=
    Nat.mul_le_mul_left _ s1
  have s8 : D * (B * B * 1024 ^ 2) * (n * n + L * n * k)
      = D * (B * B * 1024 ^ 2) * (n * n) + B * B * 1024 ^ 2 * L * n * (k * D) := by ring
  have s9 : B * B * 1024 ^ 2 * L * n * (k * D) ≤ B * B * 1024 ^ 2 * L * n * (R * n) := Nat.mul_le_mul_left _ hk
  have s10 : L * R * (B * B) * ((1024 + J) ^ 2 * n ^ 2)
      = L * R * (B * B) * (n * n) * (2048 * J + J ^ 2) + B * B * 1024 ^ 2 * L * n * (R * n) := by ring
  have s11 : L * R * (B * B) * (n * n) * (2048 * J + J ^ 2) ≤ D * (B * B * 1024 ^ 2) * (n * n) := by
    have := le_trans s3 (le_of_eq s4) |>.trans s5 |>.trans (le_of_eq s6) |>.trans s7 |>.trans (le_of_eq s8)
    rw [s10] at this
    omega
  have s12 : (L * (J * R) * 2048) * (B * B * (n * n)) ≤ (512 * D * 2048) * (B * B * (n * n)) := by
    have e1 : L * R * (B * B) * (n * n) * (2048 * J) = (L * (J * R) * 2048) * (B * B * (n * n)) := by ring
    have e2 : D * (B * B * 1024 ^ 2) * (n * n) = (512 * D * 2048) * (B * B * (n * n)) := by ring
    have : L * R * (B * B) * (n * n) * (2048 * J) ≤ L * R * (B * B) * (n * n) * (2048 * J + J ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    rw [← e1, ← e2]; exact le_trans this s11
  have hpos : 0 < B * B * (n * n) := by positivity
  have := Nat.le_of_mul_le_mul_right s12 hpos
  omega

theorem agreeSize_le {theta : Frac} {n a : ℕ} (h : theta.num * n ≤ a * theta.den) : agreeSize theta n ≤ a := by
  unfold agreeSize
  have hp := theta.pos
  rw [Nat.div_le_iff_le_mul_add_pred hp, Nat.mul_comm theta.den a]
  omega

/-- **Johnson list size.** At agreement `sHi (1 + j/1024)` with `rho ≤ sHi^2` and `rho > 0`, a
word has at most `ceil (512 / (j rho))` codewords of any Reed-Solomon code on `2^d` points of
`E` with rate at most `rho`. -/
theorem rsList_johnson (d : ℕ) (rho sHi : Frac) (j : ℕ) (h0 : 0 < rho.num) (hS : rho ≤ sHi * sHi)
    (hj : 1 ≤ j) : rsList d rho (johnsonTheta sHi j) ≤ johnsonList rho j := by
  classical
  apply csSup_le'
  rintro m ⟨dom, k, w, hk, rfl⟩
  set cs := univ.filter fun c => IsCodeword dom k c ∧
    (johnsonTheta sHi j).num * 2 ^ d ≤ #(agreeSet w c) * (johnsonTheta sHi j).den
  set t := agreeSize (johnsonTheta sHi j) (2 ^ d)
  have hcs : ∀ c ∈ cs, IsCodeword dom k c ∧ t ≤ #(agreeSet w c) := by
    intro c hc
    simp only [cs, mem_filter, mem_univ, true_and] at hc
    exact ⟨hc.1, agreeSize_le hc.2⟩
  rcases cs.eq_empty_or_nonempty with he | ⟨c, hc⟩
  · rw [he]; simp
  have htn : t ≤ 2 ^ d := le_trans (hcs c hc).2 (by simpa using card_le_univ (agreeSet w c))
  have hθ := le_agreeSize_mul (johnsonTheta sHi j) (2 ^ d)
  have hρ : rho.num * (sHi.den * sHi.den) ≤ sHi.num * sHi.num * rho.den := hS
  have hL := johnson_arith #cs t (2 ^ d) k sHi.num sHi.den rho.num rho.den j hθ hρ
    hk (johnson cs hcs) htn sHi.pos (Nat.pow_pos (by decide))
  have hJR : 0 < j * rho.num := Nat.mul_pos (by omega) h0
  unfold johnsonList ceilDiv
  rw [Nat.le_div_iff_mul_le hJR]
  omega

/-- **Named hypothesis (not proved here).** The mutual correlated agreement error of
the Reed-Solomon code of rate exactly `rho` over `E` in the Johnson regime, at agreement
`sHi (1 + j/1024)` with `sLo^2 ≤ rho ≤ sHi^2`: at most `(m + 1/2)^7 n^2 / (3 rho sLo |E|)`,
`m = max (ceil (512/j), 3)`.
This is the agreement half of `BCIKS20_Thm1_5_Johnson`, with the same source: `[BCIKS20]`
Theorem 1.5 in its mutual form, the reference `schedule.rs` cites as `[BCGM25]` Lemma 9.3, with
`eta = sqrt rho * j / 1024`; here it is a statement about the defined `rsMca`. -/
def BCGM25_L9_3_JohnsonMca : Prop :=
  ∀ (d k : ℕ) (rho sLo sHi : Frac) (j : ℕ), k * rho.den = rho.num * 2 ^ d → 0 < rho.num →
    sLo * sLo ≤ rho → rho ≤ sHi * sHi → 0 < sLo.num → 1 ≤ j → j < 1024 → johnsonTheta sHi j < 1 →
    rsMca d k (johnsonTheta sHi j) ≤ johnsonMca d rho sLo j

/-- **Named hypothesis (a 2026 preprint; not proved here).** The linear-`n` mutual correlated
agreement error of each exact Reed-Solomon code over `E`: for the dimension-`k` code on `n = 2^d`
points at an agreement `theta` meeting `jlCodeCert`, at most
`(8/3) n (m + 1/2)^3 / (rho_- |E|)`, `rho_- = (k - 1)/n` (`jlCodeMca`). This is the agreement
half of `DKT26_Thm5_12_JohnsonLinear_Preprint`, with the same source (Dao, Kominers, Thaler,
ePrint 2026/2056, Theorem 5.12), as a statement about the defined `rsMca`. -/
def DKT26_Thm5_12_JohnsonLinearMca_Preprint : Prop :=
  ∀ (d k : ℕ) (theta : Frac), jlCodeCert d k theta = true → rsMca d k theta ≤ jlCodeMca d k theta

theorem johnson_of_BCGM25 (h : BCGM25_L9_3_JohnsonMca) (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac) :
    BCIKS20_Thm1_5_Johnson (rsModel rbr qrom rom) :=
  ⟨fun d rho _ sHi j h0 _ hhi _ hj _ _ => rsList_johnson d rho sHi j h0 hhi hj, h⟩

theorem johnsonLinear_of_DKT26 (h : DKT26_Thm5_12_JohnsonLinearMca_Preprint) (rbr : Schedule → Frac)
    (qrom rom : Schedule → ℕ → Frac) : DKT26_Thm5_12_JohnsonLinear_Preprint (rsModel rbr qrom rom) :=
  ⟨fun d rho sHi j h0 hhi hj => rsList_johnson d rho sHi j h0 hhi hj, h⟩

/-- **Johnson schedule, round-by-round** (the one Johnson schedule, `n = 11` without zero
knowledge): at most `2^-264` under the Johnson agreement hypothesis and the WHIR claim. -/
theorem shippedJ_rbr_rs (h : BCGM25_L9_3_JohnsonMca) (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac)
    (hW : ACFY24_Thm5_2_RbrTerms (rsModel rbr qrom rom)) : ∀ p ∈ shippedJ, rbr p.2 ≤ Frac.twoNeg 264 := by
  have h' := shippedJ_rbr _ (johnson_of_BCGM25 h rbr qrom rom) hW
  rwa [rsModel_rbr] at h'

theorem shippedJ_qrom_rs (h : BCGM25_L9_3_JohnsonMca) (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac)
    (hW : ACFY24_Thm5_2_RbrTerms (rsModel rbr qrom rom)) (hQ : CDHZ25_QromEnvelope (rsModel rbr qrom rom)) :
    ∀ p ∈ shippedJ, qrom p.2 logQueryBudget ≤ Frac.twoNeg targetBits := by
  have h' := shippedJ_qrom _ (johnson_of_BCGM25 h rbr qrom rom) hW hQ
  rwa [rsModel_qrom] at h'

theorem shippedJ_rom_rs (h : BCGM25_L9_3_JohnsonMca) (rbr : Schedule → Frac) (qrom rom : Schedule → ℕ → Frac)
    (hW : ACFY24_Thm5_2_RbrTerms (rsModel rbr qrom rom)) (hR : RomEnvelope_AsStated (rsModel rbr qrom rom)) :
    ∀ p ∈ shippedJ, rom p.2 logQueryBudget ≤ Frac.twoNeg 200 := by
  have h' := shippedJ_rom _ (johnson_of_BCGM25 h rbr qrom rom) hW hR
  rwa [rsModel_rom] at h'

/-- **Johnson-linear schedules, round-by-round** (the 33 ring-switch and dark-coord schedules). -/
theorem shippedJL_rbr_rs (h : DKT26_Thm5_12_JohnsonLinearMca_Preprint) (rbr : Schedule → Frac)
    (qrom rom : Schedule → ℕ → Frac) (hW : ACFY24_Thm5_2_RbrTerms (rsModel rbr qrom rom)) :
    ∀ p ∈ shippedJL, rbr p.2 ≤ Frac.twoNeg 264 := by
  have h' := shippedJL_rbr _ (johnsonLinear_of_DKT26 h rbr qrom rom) hW
  rwa [rsModel_rbr] at h'

theorem shippedJL_qrom_rs (h : DKT26_Thm5_12_JohnsonLinearMca_Preprint) (rbr : Schedule → Frac)
    (qrom rom : Schedule → ℕ → Frac) (hW : ACFY24_Thm5_2_RbrTerms (rsModel rbr qrom rom))
    (hQ : CDHZ25_QromEnvelope (rsModel rbr qrom rom)) :
    ∀ p ∈ shippedJL, qrom p.2 logQueryBudget ≤ Frac.twoNeg targetBits := by
  have h' := shippedJL_qrom _ (johnsonLinear_of_DKT26 h rbr qrom rom) hW hQ
  rwa [rsModel_qrom] at h'

theorem shippedJL_rom_rs (h : DKT26_Thm5_12_JohnsonLinearMca_Preprint) (rbr : Schedule → Frac)
    (qrom rom : Schedule → ℕ → Frac) (hW : ACFY24_Thm5_2_RbrTerms (rsModel rbr qrom rom))
    (hR : RomEnvelope_AsStated (rsModel rbr qrom rom)) :
    ∀ p ∈ shippedJL, rom p.2 logQueryBudget ≤ Frac.twoNeg 200 := by
  have h' := shippedJL_rom _ (johnsonLinear_of_DKT26 h rbr qrom rom) hW hR
  rwa [rsModel_rom] at h'

end DsigReal.WhirJohnson
