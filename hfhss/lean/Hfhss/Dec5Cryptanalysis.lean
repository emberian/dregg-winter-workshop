import Hfhss.StreamReinsPire
import Hfhss.CarryRoundingAndFolding
import Hfhss.DeepSoundness

/-!
# December 5 Mechanized Cryptanalysis & Verified Algebraic Fixes (`Hfhss/Dec5Cryptanalysis.lean`)

Standalone mechanization (`0 sorry`, standard Lean kernel axioms only) of four cryptanalytic
attacks uncovered during the December 5 adversarial review and their exact algebraic fixes:

1. **Attack & Fix 1 (`Trap 2B` — Degree-`(d + m)` Polynomial-Division Secret Leak vs. Full-Degree Masking)**:
   Over any field `F`, if a party opens `P(X) = R_d(X) + C̄(X) U(X)` where public `C̄(X)` has exact
   degree `m ≥ 1` (`C̄_m ≠ 0`), secret-carrying `U(X)` has degree `≤ d_U`, and mask `R_d(X)` has
   degree `≤ d`:
   - Whenever `d < d_U + m`, polynomial back-substitution from public `C̄` and the high-degree
     coefficients `{P_k : k > d}` uniquely recovers every secret coordinate `U_t` with `d < t + m`
     **completely independently of `R_d`** (`trap2b_high_deg_backsub_leaks`). In particular:
     - For `deg U ≤ d` and `m = ℓ - 1 ≥ 1`, all `ℓ - 1` top coefficients of `U` leak (`trap2b_top_coeffs_leaked`);
     - For `deg U ≤ ℓ - 1` and `m > d`, **all `ℓ` coordinates** of `U` leak (`trap2b_full_secret_leaked_of_gt`).
   - Conversely, masking with `R_{d_U + m}` of degree `≤ d_U + m` yields an explicit two-sided
     secret-independent bijection on `Fin (d_U + m + 1) → F` (`full_degree_mask_bijection`).

2. **Attack & Fix 2 (`NOMAI` Alg. 8 Missing-`+w` Zero-Corruption vs. Unsigned-Shift `2^(b-f)` Formula)**:
   Over Mersenne prime `p = 2^b - 1` (`b ≥ 3`, `1 ≤ f ≤ b - 2`), with signed input
   `x ∈ [-2^(b-2), 2^(b-2))`, `x̃ = x + 2^(b-2)`, mask `r ∈ [0, p)`, and `c = (x̃ + r) mod p`:
   - Exact wrap-around identity: `w = (1 - c_msb) * r_msb` holds across the entire valid domain
     `[-2^(b-2), 2^(b-2))` (`mersenne_wrap_bit_eq`), and fails right at the boundary `x = 2^(b-2)`
     (`mersenne_wrap_boundary_sharp`).
   - `NOMAI` Alg. 8 drops `+w`: at `x = 0` and `r = 3 * 2^(b-2)` (where `r_msb = 1 ∧ c_msb = 0`),
     `nomaiAlg8` outputs **`-1`** instead of `0` for every `b ≥ 3, 1 ≤ f ≤ b - 2` (`nomai_alg8_zero_corrupts_to_neg_one`).
   - Our Unsigned-Shift `2^(b-f)` formula satisfies `unsignedShiftTrunc - nomaiAlg8 = w` and the
     exact wrap-around identity `unsignedShiftTrunc b f x r = x / 2^f + ((x % 2^f) + (r % 2^f) + w) / 2^f`,
     bounding truncation error strictly inside `{0, 1}` (`unsigned_shift_trunc_exact`).

3. **Attack & Fix 3 (Separate `SCRAPE` Secret-Mismatch Attack vs. `μ`-Quotient `SCRAPE`)**:
   Over genuine univariate polynomials `List R` (`CommRing R` / `Field F`):
   - Separate degree-`d` and degree-`2d` checks accept malicious double-sharings `(f_d, f_{2d})`
     that satisfy `deg f_d ≤ d`, `deg f_{2d} ≤ 2d` (and pass every dual-RS `SCRAPE` check) while
     encoding different secrets `f_d(β_0) ≠ f_{2d}(β_0)` (`scrape_separate_secret_mismatch_attack`).
   - With vanishing polynomial `μ(X) = ∏_{j=0}^{ℓ-1} (X - β_j)`: `f_{2d} - f_d = μ * q` implies
     `f_{2d}(β_j) = f_d(β_j)` for **every** slot `j ∈ Fin ℓ` over any `CommRing R`
     (`mu_quotient_scrape_sound`), and over any `Field F` with distinct slots `β_j`, slot agreement
     plus `deg f_d ≤ d, deg f_{2d} ≤ 2d` (`ℓ ≤ 2d`) holds **if and only if** `∃ q` of degree
     `≤ 2d - ℓ` with `f_{2d} - f_d = μ * q` (`mu_quotient_scrape_iff`).

4. **Attack & Fix 4 (`ChunkBuf` Reciprocal-Free GDN Equivalence & Undecayed vs. Decayed Error Feedback)**:
   Over any `CommRing R` (including `α_τ = 0`, zero invertibility assumed):
   - By induction on `τ ∈ {0, …, W - 1}`, the coupled `ChunkBuf` recurrence
     `u_τ = Γ_τ (M_0ᵀ k_τ) + ∑_{s < τ} γ_{τ, s} (k_sᵀ k_τ) d_s`, `d_τ = β_τ (v_τ - u_τ)` and its
     rank-`W` flush `M_next = Γ_{W-1} M_0 + ∑_{s < W} γ_{W-1, s} k_s d_sᵀ` equal the exact
     step-by-step GDN recurrence `S_{τ+1} = α_τ S_τ + k_τ d_τᵀ` (`chunkBuf_matches_step_gdn`),
     whereas factored-reciprocal fails at `α_τ = 0` (`factored_reciprocal_impossible_at_zero_gate`).
   - At `α_t = 0`, undecayed Error Feedback injects nonzero stale residual `r_{t-1}` into `S_{t+1}`,
     whereas Decayed EF (`α_t r_{t-1}`) zeroes it identically and matches `α_t (Ŝ_t + r_{t-1}) + k_t d_tᵀ`
     for all `α_t` (`undecayed_vs_decayed_error_feedback`).
-/

namespace Hfhss.Dec5Cryptanalysis

open Lean.Grind Hfhss.StreamReinsPire

attribute [local instance] Semiring.natCast Ring.intCast

/-- Bijectivity predicate (`Injective ∧ Surjective`) in standalone Lean 4 core. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

/-! ## 1. Attack & Fix 1: `Trap 2B` Degree-`(d + m)` Polynomial-Division Leak vs. Full Masking -/

section Trap2B

variable {R : Type} [CommRing R]

/-- Polynomial over `R` represented by its coefficient sequence `k ↦ p_k` satisfies `deg p ≤ d`. -/
def DegLe (p : Nat → R) (d : Nat) : Prop :=
  ∀ k : Nat, d < k → p k = 0

/-- Coefficientwise sum of two polynomials. -/
def polyAddSeq (p q : Nat → R) : Nat → R := fun k => p k + q k

/-- Coefficientwise difference of two polynomials. -/
def polySubSeq (p q : Nat → R) : Nat → R := fun k => p k - q k

/-- Cauchy convolution product `(p * q)_k = ∑_{i=0}^k p_i q_{k - i}`. -/
def polyMulSeq (p q : Nat → R) : Nat → R :=
  fun k => sumTo (fun i => p i * q (k - i)) (k + 1)

theorem degLe_add {p q : Nat → R} {d : Nat} (hp : DegLe p d) (hq : DegLe q d) :
    DegLe (polyAddSeq p q) d := by
  intro k hk
  unfold polyAddSeq
  rw [hp k hk, hq k hk]
  grind

theorem sumTo_zero_of_all_zero {f : Nat → R} : ∀ n : Nat, (∀ i, i < n → f i = 0) → sumTo f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumTo]
    rw [sumTo_zero_of_all_zero n (fun i hi => h i (by omega)), h n (by omega)]
    grind

theorem sumTo_split_prefix (f : Nat → R) (a : Nat) : ∀ b : Nat,
    sumTo f (a + b) = sumTo f a + sumTo (fun j => f (a + j)) b
  | 0 => by simp only [Nat.add_zero, sumTo]; grind
  | b + 1 => by
    have heq : a + (b + 1) = (a + b) + 1 := by omega
    rw [heq]
    simp only [sumTo]
    rw [sumTo_split_prefix f a b]
    grind

theorem degLe_mul {p q : Nat → R} {d1 d2 : Nat} (hp : DegLe p d1) (hq : DegLe q d2) :
    DegLe (polyMulSeq p q) (d1 + d2) := by
  intro k hk
  unfold polyMulSeq
  apply sumTo_zero_of_all_zero
  intro i _hi
  by_cases hi1 : d1 < i
  · rw [hp i hi1]; grind
  · have hi2 : d2 < k - i := by omega
    rw [hq (k - i) hi2]; grind

/-- Key identity at index `t + m` when `deg C̄ ≤ m`: coefficients of `C̄` above `m` vanish,
    isolating `C̄_m * U_t` plus a linear combination purely of strictly higher terms `U_{t + m - i}` (`i < m`). -/
theorem polyMulSeq_coeff_at_shift {Cbar U : Nat → R} {m : Nat} (hC : DegLe Cbar m) (t : Nat) :
    polyMulSeq Cbar U (t + m) =
      sumTo (fun i => Cbar i * U (t + m - i)) m + Cbar m * U t := by
  unfold polyMulSeq
  have hsplit : (t + m) + 1 = (m + 1) + t := by omega
  rw [hsplit, sumTo_split_prefix _ (m + 1) t]
  have htail : sumTo (fun j => Cbar (m + 1 + j) * U (t + m - (m + 1 + j))) t = 0 := by
    apply sumTo_zero_of_all_zero
    intro j _
    rw [hC (m + 1 + j) (by omega)]
    grind
  rw [htail]
  simp only [sumTo, Nat.add_sub_cancel_right]
  grind

end Trap2B

section Trap2BField

variable {F : Type} [Field F]

/-- Single back-substitution step recovering `U_t` from `P_{t + m}`, `C̄`, and already-recovered
    coefficients `acc` at indices `> t`. -/
def backsubStep (Cbar P : Nat → F) (m : Nat) (acc : Nat → F) (t : Nat) : Nat → F :=
  let higher := sumTo (fun i => Cbar i * acc (t + m - i)) m
  let ut := (P (t + m) - higher) / Cbar m
  fun s => if s = t then ut else acc s

/-- `steps`-step top-down polynomial division extractor starting from degree `dU` down to `dU + 1 - steps`.
    Reads **only** public `C̄` and opened coefficients `P_k` at indices `k = t + m`. -/
def recoverTopDown (Cbar P : Nat → F) (m dU : Nat) : Nat → (Nat → F)
  | 0 => fun _ => 0
  | k + 1 => backsubStep Cbar P m (recoverTopDown Cbar P m dU k) (dU - k)

/-- **Core Trap 2B Theorem (`trap2b_high_deg_backsub_leaks`)**:
    Over any field `F`, suppose `deg U ≤ dU`, public `deg C̄ ≤ m` with leading coefficient `C̄_m ≠ 0`,
    and mask `deg R_d ≤ d`. For any `steps ≤ dU + 1` such that `d < (dU + 1 - steps) + m`,
    `recoverTopDown Cbar (R_d + C̄ * U) m dU steps` recovers `U_s` **identically** for every `s ≥ dU + 1 - steps`
    regardless of the mask `R_d`! -/
theorem trap2b_high_deg_backsub_leaks
    (Cbar U Rd : Nat → F) (m dU d steps : Nat)
    (hC_deg : DegLe Cbar m) (hC_nz : Cbar m ≠ 0)
    (hU_deg : DegLe U dU) (hR_deg : DegLe Rd d)
    (hsteps_le : steps ≤ dU + 1)
    (hhigh : d < (dU + 1 - steps) + m) :
    ∀ s : Nat, dU + 1 - steps ≤ s →
      recoverTopDown Cbar (polyAddSeq Rd (polyMulSeq Cbar U)) m dU steps s = U s := by
  induction steps with
  | zero =>
    intro s hs
    simp only [Nat.sub_zero] at hs
    simp only [recoverTopDown]
    exact (hU_deg s (by omega)).symm
  | succ k ih =>
    have hk_le : k ≤ dU := by omega
    have ih' := ih (by omega) (by omega)
    intro s hs
    simp only [recoverTopDown, backsubStep]
    by_cases hst : s = dU - k
    · rw [ite_eq_left_iff.mpr (fun h => absurd hst h)]
      subst hst
      have hRd_zero : Rd (dU - k + m) = 0 := hR_deg (dU - k + m) (by omega)
      have hP_eq : polyAddSeq Rd (polyMulSeq Cbar U) (dU - k + m) =
          sumTo (fun i => Cbar i * U (dU - k + m - i)) m + Cbar m * U (dU - k) := by
        unfold polyAddSeq
        rw [hRd_zero, polyMulSeq_coeff_at_shift hC_deg (dU - k)]
        grind
      have hhigher_eq :
          sumTo (fun i => Cbar i * recoverTopDown Cbar (polyAddSeq Rd (polyMulSeq Cbar U)) m dU k (dU - k + m - i)) m =
            sumTo (fun i => Cbar i * U (dU - k + m - i)) m := by
        apply sumTo_congr
        intro i hi
        rw [ih' (dU - k + m - i) (by omega)]
      rw [hP_eq, hhigher_eq]
      grind
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hst)]
      exact ih' s (by omega)

/-- **Attack 1A (`trap2b_top_coeffs_leaked`, `S1` §2.4 exact degree-`(d + ℓ - 1)` leak)**:
    When `deg U ≤ d`, `C̄` has degree `m = ℓ - 1 ≥ 1` (`C̄_m ≠ 0`), and a party masks `C̄ * U`
    only by `deg R_d ≤ d`, all `m = ℓ - 1` top coefficients `U_{d - m + 1}, …, U_d` are uniquely
    determined by `P = R_d + C̄ * U` completely independently of `R_d`. -/
theorem trap2b_top_coeffs_leaked
    (Cbar U Rd : Nat → F) (d ℓ : Nat)
    (_hℓ : 2 ≤ ℓ) (hd : ℓ - 1 ≤ d + 1)
    (hC_deg : DegLe Cbar (ℓ - 1)) (hC_nz : Cbar (ℓ - 1) ≠ 0)
    (hU_deg : DegLe U d) (hR_deg : DegLe Rd d) :
    ∀ s : Nat, d + 1 - (ℓ - 1) ≤ s →
      recoverTopDown Cbar (polyAddSeq Rd (polyMulSeq Cbar U)) (ℓ - 1) d (ℓ - 1) s = U s :=
  trap2b_high_deg_backsub_leaks Cbar U Rd (ℓ - 1) d d (ℓ - 1)
    hC_deg hC_nz hU_deg hR_deg (by omega) (by omega)

/-- **Attack 1B (`trap2b_full_secret_leaked_of_gt`)**:
    When `deg U ≤ ℓ - 1` (`1 ≤ ℓ`), `deg C̄ = m` (`C̄_m ≠ 0`) with `d < m`, and a party opens
    `P = R_d + C̄ * U` with `deg R_d ≤ d`, **every** coordinate `U_s` (`s : Nat`) is uniquely recovered
    from `P` independently of `R_d` — hence no two distinct secrets `U ≠ U'` can ever produce the
    same opened polynomial under any degree-`≤ d` masks! -/
theorem trap2b_full_secret_leaked_of_gt
    (Cbar U : Nat → F) (d m ℓ : Nat)
    (hℓ : 1 ≤ ℓ) (hdm : d < m)
    (hC_deg : DegLe Cbar m) (hC_nz : Cbar m ≠ 0)
    (hU_deg : DegLe U (ℓ - 1)) :
    (∀ Rd : Nat → F, DegLe Rd d → ∀ s : Nat,
      recoverTopDown Cbar (polyAddSeq Rd (polyMulSeq Cbar U)) m (ℓ - 1) ℓ s = U s) ∧
    (∀ (U' Rd Rd' : Nat → F), DegLe U' (ℓ - 1) → DegLe Rd d → DegLe Rd' d →
      polyAddSeq Rd (polyMulSeq Cbar U) = polyAddSeq Rd' (polyMulSeq Cbar U') → U = U') := by
  have hrec : ∀ (V Rd : Nat → F), DegLe V (ℓ - 1) → DegLe Rd d → ∀ s : Nat,
      recoverTopDown Cbar (polyAddSeq Rd (polyMulSeq Cbar V)) m (ℓ - 1) ℓ s = V s := by
    intro V Rd hV hR s
    exact trap2b_high_deg_backsub_leaks Cbar V Rd m (ℓ - 1) d ℓ
      hC_deg hC_nz hV hR (by omega) (by omega) s (by omega)
  refine ⟨fun Rd hR => hrec U Rd hU_deg hR, ?_⟩
  intro U' Rd Rd' hU' hR hR' heq
  funext s
  have h1 := hrec U Rd hU_deg hR s
  have h2 := hrec U' Rd' hU' hR' s
  rw [heq] at h1
  exact h1.symm.trans h2

/-- Embed a bounded coefficient tuple `Fin (D + 1) → F` as a polynomial sequence of degree `≤ D`. -/
def ofFinPoly {D : Nat} (v : Fin (D + 1) → F) : Nat → F :=
  fun k => if _hk : k ≤ D then v ⟨k, by omega⟩ else 0

/-- Truncate a polynomial sequence to its `D + 1` coefficients `0, …, D`. -/
def toFinPoly (D : Nat) (p : Nat → F) : Fin (D + 1) → F :=
  fun i => p i.val

theorem degLe_ofFinPoly {D : Nat} (v : Fin (D + 1) → F) : DegLe (ofFinPoly v) D := by
  intro k hk
  unfold ofFinPoly
  have hnot : ¬ (k ≤ D) := by omega
  simp [hnot]

/-- Full-degree `(d_U + m)` masking map on `Fin (d_U + m + 1) → F`: `R ↦ R + C̄ * U`. -/
def fullDegreeMaskMap (dU m : Nat) (Cbar U : Nat → F) (R : Fin (dU + m + 1) → F) :
    Fin (dU + m + 1) → F :=
  toFinPoly (dU + m) (polyAddSeq (ofFinPoly R) (polyMulSeq Cbar U))

/-- Explicit inverse unmasking map on `Fin (d_U + m + 1) → F`: `P ↦ P - C̄ * U`. -/
def fullDegreeUnmaskMap (dU m : Nat) (Cbar U : Nat → F) (P : Fin (dU + m + 1) → F) :
    Fin (dU + m + 1) → F :=
  toFinPoly (dU + m) (polySubSeq (ofFinPoly P) (polyMulSeq Cbar U))

/-- Genuine opening transcript predicate on full polynomials `Nat → F` (no coordinate truncation):
    `ValidOpening maskDeg Cbar U P` holds iff there exists a mask `R : Nat → F` of degree `≤ maskDeg`
    such that `P = R + C̄ * U` across all coefficients `k : Nat`. -/
def ValidOpening (maskDeg : Nat) (Cbar U P : Nat → F) : Prop :=
  ∃ R : Nat → F, DegLe R maskDeg ∧ P = polyAddSeq R (polyMulSeq Cbar U)

/-- **Fix 1 (`full_degree_mask_bijection`)**:
    Over full polynomials `Nat → F` (not merely truncated tuples), suppose `deg C̄ ≤ m` and `deg U ≤ d_U`:
    1. **Zero truncation loss**: `ofFinPoly (fullDegreeMaskMap ...) = ofFinPoly R + C̄ * U` everywhere on `Nat`.
    2. **Two-sided bijection** on bounded coefficient tuples `Fin (d_U + m + 1) → F`.
    3. **Exact conditional secret-independence on full polynomials (`maskDeg = d_U + m`)**: for **every**
       observed polynomial `P : Nat → F` with `DegLe P (d_U + m)` and **every** candidate secret `U' : Nat → F`
       with `DegLe U' d_U`, there is a **unique** degree-`≤ d_U + m` mask `R' = P - C̄ * U'` producing `P`
       (so every secret `U'` has identical conditional fiber cardinality `1` given `P`).
    4. **Sharp contrast under under-degree masking (`maskDeg = d < d_U + m`)**: whenever `C̄_m ≠ 0` and two
       candidate secrets `U₁, U₂` (`DegLe U₁ d_U`, `DegLe U₂ d_U`) differ on any coordinate `s` with `d < s + m`,
       their valid opening sets are **strictly disjoint** (`ValidOpening d Cbar U₁ P → ¬ ValidOpening d Cbar U₂ P`). -/
theorem full_degree_mask_bijection
    (dU m : Nat) (Cbar U : Nat → F)
    (hC_deg : DegLe Cbar m) (hU_deg : DegLe U dU) :
    (∀ R : Fin (dU + m + 1) → F,
      ofFinPoly (fullDegreeMaskMap dU m Cbar U R) = polyAddSeq (ofFinPoly R) (polyMulSeq Cbar U)) ∧
    IsBijective (fullDegreeMaskMap dU m Cbar U) ∧
    (∀ (U' P : Nat → F), DegLe U' dU → DegLe P (dU + m) →
      ∃ R' : Nat → F,
        (DegLe R' (dU + m) ∧ P = polyAddSeq R' (polyMulSeq Cbar U')) ∧
        ∀ R1 : Nat → F, P = polyAddSeq R1 (polyMulSeq Cbar U') → R1 = R') ∧
    (∀ (d s : Nat) (U1 U2 P : Nat → F),
      Cbar m ≠ 0 → DegLe U1 dU → DegLe U2 dU → d < s + m → U1 s ≠ U2 s →
      ValidOpening d Cbar U1 P → ¬ ValidOpening d Cbar U2 P) := by
  have hCU_deg : DegLe (polyMulSeq Cbar U) (m + dU) := degLe_mul hC_deg hU_deg
  have hlin_inv : ∀ (V : Nat → F),
      (∀ R : Fin (dU + m + 1) → F,
        fullDegreeUnmaskMap dU m Cbar V (fullDegreeMaskMap dU m Cbar V R) = R) ∧
      (∀ P : Fin (dU + m + 1) → F,
        fullDegreeMaskMap dU m Cbar V (fullDegreeUnmaskMap dU m Cbar V P) = P) := by
    intro V
    constructor
    · intro R
      funext ⟨k, hk⟩
      unfold fullDegreeUnmaskMap fullDegreeMaskMap toFinPoly ofFinPoly polySubSeq polyAddSeq
      have hle : k ≤ dU + m := by omega
      simp only [hle, ↓reduceDIte]
      grind
    · intro P
      funext ⟨k, hk⟩
      unfold fullDegreeMaskMap fullDegreeUnmaskMap toFinPoly ofFinPoly polyAddSeq polySubSeq
      have hle : k ≤ dU + m := by omega
      simp only [hle, ↓reduceDIte]
      grind
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R
    funext k
    by_cases hk : k ≤ dU + m
    · simp only [ofFinPoly, fullDegreeMaskMap, toFinPoly, polyAddSeq, hk, ↓reduceDIte]
    · have hCU0 : polyMulSeq Cbar U k = 0 := hCU_deg k (by omega)
      simp only [ofFinPoly, polyAddSeq, hk, ↓reduceDIte, hCU0]
      grind
  · obtain ⟨hleft, hright⟩ := hlin_inv U
    exact ⟨fun R1 R2 heq => by have := congrArg (fullDegreeUnmaskMap dU m Cbar U) heq; rwa [hleft, hleft] at this,
           fun P => ⟨fullDegreeUnmaskMap dU m Cbar U P, hright P⟩⟩
  · intro U' P hU' hP
    have hCU'_deg : DegLe (polyMulSeq Cbar U') (m + dU) := degLe_mul hC_deg hU'
    refine ⟨polySubSeq P (polyMulSeq Cbar U'), ⟨?_, ?_⟩, ?_⟩
    · intro k hk
      unfold polySubSeq
      rw [hP k hk, hCU'_deg k (by omega)]
      grind
    · funext k
      unfold polyAddSeq polySubSeq
      grind
    · intro R1 hR1
      funext k
      have hk := congrFun hR1 k
      unfold polyAddSeq at hk
      unfold polySubSeq
      grind
  · intro d s U1 U2 P hC_nz hU1 hU2 hhigh hdiff ⟨R1, hR1_deg, hP1⟩ ⟨R2, hR2_deg, hP2⟩
    by_cases hs_le : s ≤ dU
    · let steps := dU + 1 - s
      have h1 := trap2b_high_deg_backsub_leaks Cbar U1 R1 m dU d steps
        hC_deg hC_nz hU1 hR1_deg (by omega) (by omega) s (by omega)
      have h2 := trap2b_high_deg_backsub_leaks Cbar U2 R2 m dU d steps
        hC_deg hC_nz hU2 hR2_deg (by omega) (by omega) s (by omega)
      rw [← hP1] at h1
      rw [← hP2] at h2
      exact hdiff (h1.symm.trans h2)
    · exact hdiff ((hU1 s (by omega)).trans (hU2 s (by omega)).symm)

end Trap2BField

/-! ## 2. Attack & Fix 2: `NOMAI` Alg. 8 Zero-Corruption vs. Unsigned-Shift `2^(b-f)` Formula -/

section MersenneTrunc

/-- Mersenne modulus `p = 2^b - 1`. -/
def mersenneMod (b : Nat) : Int := (2 : Int) ^ b - 1

/-- Opened masked value `c = (x + 2^(b-2) + r) mod (2^b - 1)`. -/
def mersenneOpened (b : Nat) (x r : Int) : Int :=
  (x + (2 : Int) ^ (b - 2) + r) % mersenneMod b

/-- MSB bit `⌊z / 2^(b-1)⌋` for `z ∈ [0, 2^b - 1)`. -/
def msbBit (b : Nat) (z : Int) : Int :=
  z / ((2 : Int) ^ (b - 1))

/-- True integer wrap indicator `w = 1[x + 2^(b-2) + r ≥ 2^b - 1]`. -/
def mersenneWrapBit (b : Nat) (x r : Int) : Int :=
  if mersenneMod b ≤ x + (2 : Int) ^ (b - 2) + r then 1 else 0

/-- `NOMAI` Alg. 8 local signed Mersenne shift `⌊z / 2^f⌋ - msb(z) * (2^(b-f) - 1)`. -/
def nomaiLocalTrunc (b f : Nat) (z : Int) : Int :=
  z / ((2 : Int) ^ f) - msbBit b z * ((2 : Int) ^ (b - f) - 1)

/-- `NOMAI` Alg. 8 unshifted truncation output (omitting `+w`). -/
def nomaiAlg8 (b f : Nat) (x r : Int) : Int :=
  let c := mersenneOpened b x r
  let rMsb := msbBit b r
  let cMsb := msbBit b c
  nomaiLocalTrunc b f c - nomaiLocalTrunc b f r +
    cMsb * (1 - rMsb) * ((2 : Int) ^ (b - f) - 1) - (2 : Int) ^ (b - f - 2)

/-- Fixed Unsigned-Shift `2^(b-f)` dense truncation formula (`S1` §2.2). -/
def unsignedShiftTrunc (b f : Nat) (x r : Int) : Int :=
  let c := mersenneOpened b x r
  let rMsb := msbBit b r
  let cMsb := msbBit b c
  (c / ((2 : Int) ^ f)) - (r / ((2 : Int) ^ f)) +
    (1 - cMsb) * rMsb * ((2 : Int) ^ (b - f)) - (2 : Int) ^ (b - f - 2)

private theorem two_pow_int_pos : ∀ k : Nat, (0 : Int) < (2 : Int) ^ k
  | 0 => by decide
  | k + 1 => by
    rw [Int.pow_succ]
    have := two_pow_int_pos k
    omega

private theorem two_pow_succ_int (k : Nat) : (2 : Int) ^ (k + 1) = 2 * (2 : Int) ^ k := by
  rw [Int.pow_succ, Int.mul_comm]

private theorem two_pow_add_int (a : Nat) : ∀ b : Nat, (2 : Int) ^ (a + b) = (2 : Int) ^ a * (2 : Int) ^ b
  | 0 => by simp [Int.pow_zero]
  | b + 1 => by
    have heq : a + (b + 1) = (a + b) + 1 := by omega
    rw [heq, Int.pow_succ, two_pow_add_int a b, Int.pow_succ, Int.mul_assoc]

private theorem two_pow_ge_two {f : Nat} (hf : 1 ≤ f) : (2 : Int) ≤ (2 : Int) ^ f := by
  have hf_eq : f = 1 + (f - 1) := by omega
  rw [hf_eq, two_pow_add_int]
  have h1 : (2 : Int) ^ 1 = 2 := rfl
  have hp : (0 : Int) < (2 : Int) ^ (f - 1) := two_pow_int_pos (f - 1)
  rw [h1]
  omega

private theorem int_ediv_unique_range (q rem d : Int) (hd : 0 < d) (hlo : 0 ≤ rem) (hhi : rem < d) :
    (q * d + rem) / d = q ∧ (q * d + rem) % d = rem := by
  have hd_ne : d ≠ 0 := by omega
  have h1 : (q * d + rem) / d = q := by
    rw [Int.add_comm, Int.add_mul_ediv_right _ _ hd_ne, Int.ediv_eq_zero_of_lt hlo hhi]
    omega
  have h2 : (q * d + rem) % d = rem := by
    rw [Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hlo hhi]
  exact ⟨h1, h2⟩

/-- **Exact Wrap-Bit Theorem (`mersenne_wrap_bit_eq`, `S1` Theorem 2.1)**:
    For every `b ≥ 2`, every signed `x ∈ [-2^(b-2), 2^(b-2))`, and every mask `r ∈ [0, 2^b - 1)`,
    the wrap bit `w` equals `(1 - c_msb) * r_msb` identically (`0` failure probability), and
    `c = x̃ + r - w * (2^b - 1)`. -/
theorem mersenne_wrap_bit_eq
    (b : Nat) (hb : 2 ≤ b) (x r : Int)
    (hx_lo : -((2 : Int) ^ (b - 2)) ≤ x) (hx_hi : x < (2 : Int) ^ (b - 2))
    (hr_lo : 0 ≤ r) (hr_hi : r < mersenneMod b) :
    let c := mersenneOpened b x r
    let w := mersenneWrapBit b x r
    w = (1 - msbBit b c) * msbBit b r ∧
    c = (x + (2 : Int) ^ (b - 2) + r) - w * mersenneMod b := by
  dsimp only
  unfold mersenneMod at hr_hi
  unfold mersenneOpened mersenneWrapBit msbBit mersenneMod
  let h := (2 : Int) ^ (b - 2)
  have hh_pos : 0 < h := two_pow_int_pos (b - 2)
  have hb1 : (2 : Int) ^ (b - 1) = 2 * h := by
    have : b - 1 = (b - 2) + 1 := by omega
    rw [this, two_pow_succ_int]
  have hb0 : (2 : Int) ^ b = 4 * h := by
    have : b = (b - 2) + 2 := by omega
    rw [this, two_pow_add_int]; have h4 : (2 : Int) ^ 2 = 4 := rfl; rw [h4]; dsimp [h]; omega
  rw [hb0] at hr_hi ⊢
  rw [hb1]
  have hp_pos : 0 < 4 * h - 1 := by omega
  let xtilde := x + h
  have hxt_lo : 0 ≤ xtilde := by dsimp [xtilde, h]; omega
  have hxt_hi : xtilde ≤ 2 * h - 1 := by dsimp [xtilde, h]; omega
  by_cases hrmsb : r < 2 * h
  · have hr_div : r / (2 * h) = 0 := Int.ediv_eq_zero_of_lt hr_lo hrmsb
    have hsum_lt : xtilde + r < 4 * h - 1 := by omega
    have hnot : ¬ (4 * h - 1 ≤ x + (2 : Int) ^ (b - 2) + r) := by dsimp [xtilde, h] at hsum_lt; omega
    have hc_eq : (x + (2 : Int) ^ (b - 2) + r) % (4 * h - 1) = x + (2 : Int) ^ (b - 2) + r :=
      Int.emod_eq_of_lt (by dsimp [xtilde, h] at hxt_lo; omega) (by dsimp [xtilde, h] at hsum_lt; omega)
    simp only [hnot, ↓reduceIte, hc_eq, hr_div, Int.mul_zero, Int.zero_mul, Int.sub_zero]
    exact ⟨trivial, trivial⟩
  · have hr_div : r / (2 * h) = 1 := by
      have h1 := (int_ediv_unique_range 1 (r - 2 * h) (2 * h) (by omega) (by omega) (by omega)).1
      have heq : 1 * (2 * h) + (r - 2 * h) = r := by omega
      rwa [heq] at h1
    by_cases hwrap : 4 * h - 1 ≤ x + (2 : Int) ^ (b - 2) + r
    · have hc_eq : (x + (2 : Int) ^ (b - 2) + r) % (4 * h - 1) = x + (2 : Int) ^ (b - 2) + r - (4 * h - 1) := by
        have h2 := (int_ediv_unique_range 1 (x + h + r - (4 * h - 1)) (4 * h - 1) hp_pos
          (by dsimp [h]; omega) (by dsimp [xtilde, h] at hxt_hi; dsimp [h]; omega)).2
        have heq : 1 * (4 * h - 1) + (x + h + r - (4 * h - 1)) = x + (2 : Int) ^ (b - 2) + r := by
          dsimp [h]; omega
        rwa [heq] at h2
      have hc_div : (x + (2 : Int) ^ (b - 2) + r - (4 * h - 1)) / (2 * h) = 0 :=
        Int.ediv_eq_zero_of_lt (by omega) (by dsimp [xtilde, h] at hxt_hi; dsimp [h]; omega)
      simp only [hwrap, ↓reduceIte, hc_eq, hr_div, hc_div]
      omega
    · have hc_eq : (x + (2 : Int) ^ (b - 2) + r) % (4 * h - 1) = x + (2 : Int) ^ (b - 2) + r :=
        Int.emod_eq_of_lt (by dsimp [xtilde, h] at hxt_lo; omega) (by omega)
      have hc_div : (x + (2 : Int) ^ (b - 2) + r) / (2 * h) = 1 := by
        have h1 := (int_ediv_unique_range 1 (x + h + r - 2 * h) (2 * h) (by omega)
          (by dsimp [xtilde, h] at hxt_lo; dsimp [h]; omega) (by dsimp [h]; omega)).1
        have heq : 1 * (2 * h) + (x + h + r - 2 * h) = x + (2 : Int) ^ (b - 2) + r := by
          dsimp [h]; omega
        rwa [heq] at h1
      simp only [hwrap, ↓reduceIte, hc_eq, hr_div, hc_div]
      omega

/-- **Boundary Sharpness (`mersenne_wrap_boundary_sharp`, `S1` Theorem 2.1)**:
    One tick past `[-2^(b-2), 2^(b-2))`, at `x = 2^(b-2)` and `r = 2^(b-1) - 1`,
    `x̃ + r = 2^b - 1 = p` wraps (`w = 1`) while `(1 - c_msb) * r_msb = 0 ≠ 1`. -/
theorem mersenne_wrap_boundary_sharp (b : Nat) (hb : 2 ≤ b) :
    let x := (2 : Int) ^ (b - 2)
    let r := (2 : Int) ^ (b - 1) - 1
    let c := mersenneOpened b x r
    mersenneWrapBit b x r = 1 ∧ (1 - msbBit b c) * msbBit b r = 0 := by
  dsimp only
  unfold mersenneOpened mersenneWrapBit msbBit mersenneMod
  let h := (2 : Int) ^ (b - 2)
  have hh_pos : 0 < h := two_pow_int_pos (b - 2)
  have hb1 : (2 : Int) ^ (b - 1) = 2 * h := by
    have : b - 1 = (b - 2) + 1 := by omega
    rw [this, two_pow_succ_int]
  have hb0 : (2 : Int) ^ b = 4 * h := by
    have : b = (b - 2) + 2 := by omega
    rw [this, two_pow_add_int]; have h4 : (2 : Int) ^ 2 = 4 := rfl; rw [h4]; dsimp [h]; omega
  rw [hb1, hb0]
  have hsum : (2 : Int) ^ (b - 2) + (2 : Int) ^ (b - 2) + (2 * h - 1) = 4 * h - 1 := by
    dsimp [h]; omega
  rw [hsum, Int.emod_self]
  have hr_div : (2 * h - 1) / (2 * h) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have h0_div : (0 : Int) / (2 * h) = 0 := Int.zero_ediv _
  simp only [Int.le_refl, ↓reduceIte, h0_div, hr_div]
  decide

/-- **Attack 2 (`nomai_alg8_zero_corrupts_to_neg_one`, `S1` §2.2)**:
    1. Across the entire valid domain `x ∈ [-2^(b-2), 2^(b-2))` and `r ∈ [0, 2^b - 1)`,
       `unsignedShiftTrunc b f x r - nomaiAlg8 b f x r = w` (`NOMAI` Alg. 8 omits `+w`).
    2. Specifically at **`x = 0`** and `r = 3 * 2^(b-2)` (for **every** `b ≥ 3` and `1 ≤ f ≤ b - 2`,
       including `M61` `b = 61, f = 16` and `M31` `b = 31, f = 12`), we have `r_msb = 1 ∧ c_msb = 0`,
       and **`nomaiAlg8 b f 0 r = -1`** (corrupting zero!) while **`unsignedShiftTrunc b f 0 r = 0`**. -/
theorem nomai_alg8_zero_corrupts_to_neg_one
    (b f : Nat) (hb : 3 ≤ b) (hf1 : 1 ≤ f) (hf2 : f ≤ b - 2) :
    (∀ x r : Int, -((2 : Int) ^ (b - 2)) ≤ x → x < (2 : Int) ^ (b - 2) →
      0 ≤ r → r < mersenneMod b →
      unsignedShiftTrunc b f x r - nomaiAlg8 b f x r = mersenneWrapBit b x r) ∧
    (let r0 := 3 * ((2 : Int) ^ (b - 2))
     0 ≤ r0 ∧ r0 < mersenneMod b ∧
     msbBit b r0 = 1 ∧
     msbBit b (mersenneOpened b 0 r0) = 0 ∧
     nomaiAlg8 b f 0 r0 = -1 ∧
     unsignedShiftTrunc b f 0 r0 = 0) := by
  constructor
  · intro x r hx_lo hx_hi hr_lo hr_hi
    have hw := (mersenne_wrap_bit_eq b (by omega) x r hx_lo hx_hi hr_lo hr_hi).1
    have hrmsb01 : msbBit b r = 0 ∨ msbBit b r = 1 := by
      unfold msbBit
      unfold mersenneMod at hr_hi
      have hb0 : (2 : Int) ^ b = 2 * ((2 : Int) ^ (b - 1)) := by
        have hb_eq : b = (b - 1) + 1 := by omega
        conv => lhs; rw [hb_eq, two_pow_succ_int]
      rw [hb0] at hr_hi
      have hp1 : (0 : Int) < (2 : Int) ^ (b - 1) := two_pow_int_pos (b - 1)
      by_cases hlt : r < (2 : Int) ^ (b - 1)
      · left; exact Int.ediv_eq_zero_of_lt hr_lo hlt
      · right
        have h1 := (int_ediv_unique_range 1 (r - (2 : Int) ^ (b - 1)) ((2 : Int) ^ (b - 1)) hp1 (by omega) (by omega)).1
        have heq : 1 * ((2 : Int) ^ (b - 1)) + (r - (2 : Int) ^ (b - 1)) = r := by omega
        rwa [heq] at h1
    have hcmsb01 : msbBit b (mersenneOpened b x r) = 0 ∨ msbBit b (mersenneOpened b x r) = 1 := by
      unfold msbBit mersenneOpened mersenneMod
      have hp_pos : (0 : Int) < (2 : Int) ^ b - 1 := by have := two_pow_ge_two (f := b) (by omega); omega
      have hc_lo := Int.emod_nonneg (x + (2 : Int) ^ (b - 2) + r) (by omega : (2 : Int) ^ b - 1 ≠ 0)
      have hc_hi := Int.emod_lt_of_pos (x + (2 : Int) ^ (b - 2) + r) hp_pos
      have hb0 : (2 : Int) ^ b = 2 * ((2 : Int) ^ (b - 1)) := by
        have hb_eq : b = (b - 1) + 1 := by omega
        conv => lhs; rw [hb_eq, two_pow_succ_int]
      rw [hb0] at hc_hi
      have hp1 : (0 : Int) < (2 : Int) ^ (b - 1) := two_pow_int_pos (b - 1)
      by_cases hlt : (x + (2 : Int) ^ (b - 2) + r) % (2 * (2 : Int) ^ (b - 1) - 1) < (2 : Int) ^ (b - 1)
      · left; rw [hb0]; exact Int.ediv_eq_zero_of_lt (by rwa [← hb0]) hlt
      · right
        rw [hb0]
        let c := (x + (2 : Int) ^ (b - 2) + r) % (2 * (2 : Int) ^ (b - 1) - 1)
        have h1 := (int_ediv_unique_range 1 (c - (2 : Int) ^ (b - 1)) ((2 : Int) ^ (b - 1)) hp1 (by omega) (by omega)).1
        have heq : 1 * ((2 : Int) ^ (b - 1)) + (c - (2 : Int) ^ (b - 1)) = c := by omega
        rwa [heq] at h1
    rw [hw]
    unfold unsignedShiftTrunc nomaiAlg8 nomaiLocalTrunc
    dsimp only
    rcases hrmsb01 with hr | hr <;> rcases hcmsb01 with hc | hc <;>
      simp only [hr, hc] <;> omega
  · dsimp only
    let k := b - f - 2
    have hbf2 : b - 2 = k + f := by omega
    have hbf : b - f = k + 2 := by omega
    have hb1 : b - 1 = (k + f) + 1 := by omega
    have hb0 : b = (k + f) + 2 := by omega
    let F := (2 : Int) ^ f
    let K := (2 : Int) ^ k
    have hF_ge2 : 2 ≤ F := two_pow_ge_two hf1
    have hK_pos : 1 ≤ K := by have := two_pow_int_pos k; dsimp [K]; omega
    have hpow_b2 : (2 : Int) ^ (b - 2) = K * F := by rw [hbf2, two_pow_add_int]
    have hpow_b1 : (2 : Int) ^ (b - 1) = 2 * (K * F) := by rw [hb1, two_pow_succ_int, two_pow_add_int]
    have hpow_b : (2 : Int) ^ b = 4 * (K * F) := by
      rw [hb0, two_pow_add_int]; have h4 : (2 : Int) ^ 2 = 4 := rfl; rw [h4, two_pow_add_int]; dsimp [K, F]; omega
    have hpow_bf : (2 : Int) ^ (b - f) = 4 * K := by
      rw [hbf, two_pow_add_int]; have h4 : (2 : Int) ^ 2 = 4 := rfl; rw [h4]; dsimp [K]; omega
    have hKF_ge2 : 2 ≤ K * F := by
      have := Int.mul_le_mul hK_pos hF_ge2 (by omega) (by omega)
      omega
    have hr0_bounds : 0 ≤ 3 * ((2 : Int) ^ (b - 2)) ∧ 3 * ((2 : Int) ^ (b - 2)) < mersenneMod b := by
      unfold mersenneMod; rw [hpow_b2, hpow_b]; omega
    have hc_val : mersenneOpened b 0 (3 * ((2 : Int) ^ (b - 2))) = 1 := by
      unfold mersenneOpened mersenneMod
      rw [hpow_b2, hpow_b]
      have hsum : 0 + K * F + 3 * (K * F) = 1 * (4 * (K * F) - 1) + 1 := by omega
      rw [hsum]
      exact (int_ediv_unique_range 1 1 (4 * (K * F) - 1) (by omega) (by omega) (by omega)).2
    have hrmsb : msbBit b (3 * ((2 : Int) ^ (b - 2))) = 1 := by
      unfold msbBit
      rw [hpow_b2, hpow_b1]
      have hsum : 3 * (K * F) = 1 * (2 * (K * F)) + K * F := by omega
      rw [hsum]
      exact (int_ediv_unique_range 1 (K * F) (2 * (K * F)) (by omega) (by omega) (by omega)).1
    have hcmsb : msbBit b (mersenneOpened b 0 (3 * ((2 : Int) ^ (b - 2)))) = 0 := by
      rw [hc_val]; unfold msbBit; rw [hpow_b1]
      exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
    have hc_sh : (1 : Int) / ((2 : Int) ^ f) = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by dsimp [F] at hF_ge2; omega)
    have hr_sh : (3 * ((2 : Int) ^ (b - 2))) / ((2 : Int) ^ f) = 3 * K := by
      rw [hpow_b2, ← Int.mul_assoc]
      exact Int.mul_ediv_cancel _ (by dsimp [F] at hF_ge2; omega : (2 : Int) ^ f ≠ 0)
    have hunsigned : unsignedShiftTrunc b f 0 (3 * ((2 : Int) ^ (b - 2))) = 0 := by
      unfold unsignedShiftTrunc
      dsimp only
      rw [hcmsb, hrmsb, hc_val, hc_sh, hr_sh, hpow_bf]
      dsimp [K, k]
      omega
    have hnomai : nomaiAlg8 b f 0 (3 * ((2 : Int) ^ (b - 2))) = -1 := by
      unfold nomaiAlg8 nomaiLocalTrunc
      dsimp only
      rw [hcmsb, hrmsb, hc_val, hc_sh, hr_sh, hpow_bf]
      dsimp [K, k]
      omega
    exact ⟨hr0_bounds.1, hr0_bounds.2, hrmsb, hcmsb, hnomai, hunsigned⟩

/-- **Fix 2 (`unsigned_shift_trunc_exact`, `S1` §2.2)**:
    For every `b ≥ 2`, `0 ≤ f ≤ b - 2`, `x ∈ [-2^(b-2), 2^(b-2))`, and `r ∈ [0, 2^b - 1)`:
    1. Exact wrap-around quotient identity:
       `unsignedShiftTrunc b f x r = x / 2^f + ((x % 2^f) + (r % 2^f) + w) / 2^f`, and
    2. Strict 1-ULP non-negative rounding bound (`0` wrap errors, `0` negative bias):
       `0 ≤ unsignedShiftTrunc b f x r - x / 2^f ≤ 1`. -/
theorem unsigned_shift_trunc_exact
    (b f : Nat) (hb : 2 ≤ b) (hf : f ≤ b - 2)
    (x r : Int)
    (hx_lo : -((2 : Int) ^ (b - 2)) ≤ x) (hx_hi : x < (2 : Int) ^ (b - 2))
    (hr_lo : 0 ≤ r) (hr_hi : r < mersenneMod b) :
    let F := (2 : Int) ^ f
    let w := mersenneWrapBit b x r
    unsignedShiftTrunc b f x r = x / F + (x % F + r % F + w) / F ∧
    0 ≤ unsignedShiftTrunc b f x r - x / F ∧
    unsignedShiftTrunc b f x r - x / F ≤ 1 := by
  dsimp only
  obtain ⟨hw_eq, hc_eq⟩ := mersenne_wrap_bit_eq b hb x r hx_lo hx_hi hr_lo hr_hi
  let F := (2 : Int) ^ f
  let K := (2 : Int) ^ (b - f - 2)
  let BF := (2 : Int) ^ (b - f)
  have hF_pos : 0 < F := two_pow_int_pos f
  have hF_ne : F ≠ 0 := by omega
  have hpow_b2 : (2 : Int) ^ (b - 2) = K * F := by
    have : b - 2 = (b - f - 2) + f := by omega
    rw [this, two_pow_add_int]
  have hpow_b : (2 : Int) ^ b = BF * F := by
    have : b = (b - f) + f := by omega
    rw [this, two_pow_add_int]
  let w := mersenneWrapBit b x r
  have hw_01 : w = 0 ∨ w = 1 := by
    unfold w mersenneWrapBit
    by_cases hcnd : mersenneMod b ≤ x + (2 : Int) ^ (b - 2) + r
    · right; simp [hcnd]
    · left; simp [hcnd]
  have hx_decomp := Int.mul_ediv_add_emod x F
  have hr_decomp := Int.mul_ediv_add_emod r F
  have hx_mod_lo : 0 ≤ x % F := Int.emod_nonneg x hF_ne
  have hx_mod_hi : x % F < F := Int.emod_lt_of_pos x hF_pos
  have hr_mod_lo : 0 ≤ r % F := Int.emod_nonneg r hF_ne
  have hr_mod_hi : r % F < F := Int.emod_lt_of_pos r hF_pos
  have hc_lin : mersenneOpened b x r =
      (x / F + K + r / F - w * BF) * F + (x % F + r % F + w) := by
    rw [hc_eq]
    unfold mersenneMod
    rw [hpow_b2, hpow_b]
    dsimp [w] at *
    have hmul : (x / F + K + r / F - mersenneWrapBit b x r * BF) * F =
        F * (x / F) + K * F + F * (r / F) - mersenneWrapBit b x r * (BF * F) := by
      rw [Int.sub_mul, Int.add_mul, Int.add_mul, Int.mul_comm (x / F) F,
          Int.mul_comm (r / F) F, Int.mul_assoc]
    rw [hmul, Int.mul_sub, Int.mul_one]
    omega
  let eps := (x % F + r % F + w) / F
  let rem := (x % F + r % F + w) % F
  have heps_decomp := Int.mul_ediv_add_emod (x % F + r % F + w) F
  have hrem_lo : 0 ≤ rem := Int.emod_nonneg _ hF_ne
  have hrem_hi : rem < F := Int.emod_lt_of_pos _ hF_pos
  have hc_div : mersenneOpened b x r / F = (x / F + K + r / F - w * BF) + eps := by
    have hc_lin2 : mersenneOpened b x r = ((x / F + K + r / F - w * BF) + eps) * F + rem := by
      rw [Int.add_mul, Int.mul_comm eps F]
      dsimp [eps, rem] at heps_decomp ⊢
      omega
    rw [hc_lin2]
    exact (int_ediv_unique_range _ rem F hF_pos hrem_lo hrem_hi).1
  have hmain : unsignedShiftTrunc b f x r = x / F + eps := by
    unfold unsignedShiftTrunc
    dsimp only
    change mersenneOpened b x r / F - r / F +
      (1 - msbBit b (mersenneOpened b x r)) * msbBit b r * BF - K = x / F + eps
    have hw_eq' : w = (1 - msbBit b (mersenneOpened b x r)) * msbBit b r := hw_eq
    rw [← hw_eq', hc_div]
    omega
  have heps_01 : 0 ≤ eps ∧ eps ≤ 1 := by
    dsimp [eps]
    have hsum_lo : 0 ≤ x % F + r % F + w := by rcases hw_01 with h0 | h1 <;> omega
    have hsum_hi : x % F + r % F + w < 2 * F := by rcases hw_01 with h0 | h1 <;> omega
    by_cases hltF : x % F + r % F + w < F
    · rw [Int.ediv_eq_zero_of_lt hsum_lo hltF]; omega
    · have h1 := (int_ediv_unique_range 1 (x % F + r % F + w - F) F hF_pos (by omega) (by omega)).1
      have heq : 1 * F + (x % F + r % F + w - F) = x % F + r % F + w := by omega
      rw [heq] at h1
      rw [h1]; omega
  dsimp [F, w, eps] at hmain heps_01 ⊢
  rw [hmain]
  exact ⟨rfl, by omega, by omega⟩

end MersenneTrunc

/-! ## 3. Attack & Fix 3: Separate `SCRAPE` Secret-Mismatch Attack vs. `μ`-Quotient `SCRAPE` -/

section MuQuotientScrape

variable {R : Type} [CommRing R]

/-- Univariate polynomial `c_0 + c_1 X + …` represented as `List R`, evaluated by Horner's rule. -/
def polyEval : List R → R → R
  | [], _ => 0
  | c :: cs, x => c + x * polyEval cs x

/-- Coefficient `k` of a `List R` polynomial (`0` past the end of the list). -/
def polyCoeff : List R → Nat → R
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, k + 1 => polyCoeff as k

/-- Coefficientwise polynomial addition on `List R`. -/
def polyAdd : List R → List R → List R
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

/-- Scalar multiplication `c * p(X)`. -/
def polyScale (c : R) : List R → List R
  | [] => []
  | a :: as => (c * a) :: polyScale c as

/-- Polynomial negation `-p(X)`. -/
def polyNeg : List R → List R
  | [] => []
  | a :: as => (-a) :: polyNeg as

/-- Polynomial subtraction `p(X) - q(X)`. -/
def polySub (p q : List R) : List R :=
  polyAdd p (polyNeg q)

/-- Cauchy polynomial multiplication on `List R`. -/
def polyMul : List R → List R → List R
  | [], _ => []
  | c :: cs, q => polyAdd (polyScale c q) (0 :: polyMul cs q)

/-- Formal degree bound: `deg p ≤ d` (all coefficients at index `> d` are `0`). -/
def PolyDegLe (p : List R) (d : Nat) : Prop :=
  ∀ k : Nat, d < k → polyCoeff p k = 0

theorem polyDegLe_of_length : ∀ {p : List R} {d : Nat}, p.length ≤ d + 1 → PolyDegLe p d
  | [], _, _, _, _ => rfl
  | _ :: _, _, hlen, 0, hk => by omega
  | _ :: as, 0, hlen, k + 1, _hk => by
    simp only [List.length] at hlen
    cases as with
    | nil => rfl
    | cons _ _ => simp only [List.length] at hlen; omega
  | _ :: as, d + 1, hlen, k + 1, hk => by
    simp only [List.length] at hlen
    exact polyDegLe_of_length (by omega : as.length ≤ d + 1) k (by omega)

theorem polyEval_add : ∀ (p q : List R) (x : R),
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x
  | [], q, x => by simp only [polyAdd, polyEval]; grind
  | a :: as, [], x => by simp only [polyAdd, polyEval]; grind
  | a :: as, b :: bs, x => by
    simp only [polyAdd, polyEval, polyEval_add as bs x]
    grind

theorem polyEval_scale (c : R) : ∀ (p : List R) (x : R),
    polyEval (polyScale c p) x = c * polyEval p x
  | [], x => by simp only [polyScale, polyEval]; grind
  | a :: as, x => by
    simp only [polyScale, polyEval, polyEval_scale c as x]
    grind

theorem polyEval_neg : ∀ (p : List R) (x : R),
    polyEval (polyNeg p) x = -polyEval p x
  | [], x => by simp only [polyNeg, polyEval]; grind
  | a :: as, x => by
    simp only [polyNeg, polyEval, polyEval_neg as x]
    grind

theorem polyEval_sub (p q : List R) (x : R) :
    polyEval (polySub p q) x = polyEval p x - polyEval q x := by
  unfold polySub
  rw [polyEval_add, polyEval_neg]
  grind

theorem polyEval_mul : ∀ (p q : List R) (x : R),
    polyEval (polyMul p q) x = polyEval p x * polyEval q x
  | [], q, x => by simp only [polyMul, polyEval]; grind
  | c :: cs, q, x => by
    simp only [polyMul, polyEval, polyEval_add, polyEval_scale, polyEval_mul cs q x]
    grind

/-- Monic linear factor `X - β` (`[-β, 1]`). -/
def linFactor (β : R) : List R := [-β, 1]

theorem polyEval_linFactor (β x : R) : polyEval (linFactor β) x = x - β := by
  simp only [linFactor, polyEval]
  grind

/-- Slot-vanishing polynomial `μ(X) = ∏_{b ∈ βs} (X - b)`. -/
def vanishingList : List R → List R
  | [] => [1]
  | β :: βs => polyMul (linFactor β) (vanishingList βs)

/-- Slot-vanishing polynomial `μ(X) = ∏_{j=0}^{ℓ-1} (X - β_j)` over `Fin ℓ → R`. -/
def vanishingPoly {ℓ : Nat} (β : Fin ℓ → R) : List R :=
  vanishingList (List.ofFn β)

theorem polyEval_vanishingList_mem (x : R) : ∀ (βs : List R),
    x ∈ βs → polyEval (vanishingList βs) x = 0
  | [], h => nomatch h
  | b :: bs, h => by
    simp only [vanishingList, polyEval_mul, polyEval_linFactor]
    rcases List.mem_cons.mp h with rfl | hm
    · grind
    · rw [polyEval_vanishingList_mem x bs hm]; grind

theorem polyEval_vanishingPoly_slot {ℓ : Nat} (β : Fin ℓ → R) (j : Fin ℓ) :
    polyEval (vanishingPoly β) (β j) = 0 := by
  unfold vanishingPoly
  exact polyEval_vanishingList_mem (β j) (List.ofFn β) (List.mem_ofFn.mpr ⟨j, rfl⟩)

/-- Ring power `x^k` in any `CommRing R`. -/
def powR (x : R) : Nat → R
  | 0 => 1
  | k + 1 => x * powR x k

theorem polyEval_eq_sumTo_powR : ∀ (f : List R) (x : R),
    polyEval f x = sumTo (fun k => polyCoeff f k * powR x k) f.length
  | [], _ => rfl
  | c :: cs, x => by
    simp only [polyEval, List.length_cons, sumTo_succ_shift, polyCoeff, powR]
    rw [polyEval_eq_sumTo_powR cs x, mul_sumTo']
    have h1 : c * 1 = c := by grind
    rw [h1]
    congr 1
    apply sumTo_congr
    intro k _
    grind

/-- `v : Fin N → R` is a dual Reed-Solomon codeword of degree bound `degBound` on evaluation
    points `α : Fin N → R` iff `∑_{i < N} v_i · α_i^k = 0` for every `k ≤ degBound`. -/
def IsDualCodeword {N : Nat} (α : Fin N → R) (degBound : Nat) (v : Fin N → R) : Prop :=
  ∀ k : Nat, k ≤ degBound → sumTo (fun i => if hi : i < N then v ⟨i, hi⟩ * powR (α ⟨i, hi⟩) k else 0) N = 0

/-- Genuine dual-RS `SCRAPE` check on `N` party evaluation points `α : Fin N → R`:
    the polynomial's share vector `(f(α_0), …, f(α_{N-1}))` is orthogonal to every dual codeword `v`. -/
def PassesDualScrape {N : Nat} (α : Fin N → R) (degBound : Nat) (f : List R) : Prop :=
  ∀ v : Fin N → R, IsDualCodeword α degBound v →
    sumTo (fun i => if hi : i < N then v ⟨i, hi⟩ * polyEval f (α ⟨i, hi⟩) else 0) N = 0

theorem passesDualScrape_of_length {N : Nat} (α : Fin N → R) (degBound : Nat) (f : List R)
    (hlen : f.length ≤ degBound + 1) : PassesDualScrape α degBound f := by
  intro v hv
  have hexp : ∀ i : Nat,
      (if hi : i < N then v ⟨i, hi⟩ * polyEval f (α ⟨i, hi⟩) else 0) =
      sumTo (fun k => polyCoeff f k * (if hi : i < N then v ⟨i, hi⟩ * powR (α ⟨i, hi⟩) k else 0)) f.length := by
    intro i
    by_cases hi : i < N
    · simp only [hi, ↓reduceDIte]
      rw [polyEval_eq_sumTo_powR f (α ⟨i, hi⟩), mul_sumTo']
      apply sumTo_congr
      intro k _
      grind
    · simp only [hi, ↓reduceDIte]
      symm
      apply sumTo_zero_of_all_zero
      intro k _
      grind
  rw [sumTo_congr _ _ N (fun i _ => hexp i), sumTo_comm]
  apply sumTo_zero_of_all_zero
  intro k hk
  rw [← mul_sumTo', hv k (by omega)]
  grind

/-- Concrete separate degree-check predicate: `deg f_d ≤ d ∧ deg f_{2d} ≤ 2 * d`. -/
def SeparateDegreeCheck (d : Nat) (f_d f_2d : List R) : Prop :=
  PolyDegLe f_d d ∧ PolyDegLe f_2d (2 * d)

/-- **Attack 3 (`scrape_separate_secret_mismatch_attack`, `S1` §3.2 `Dealer #77`)**:
    For any nontrivial ring (`(1 : R) ≠ 0`), any `d ≥ 1`, any `ℓ ≥ 1`, any `N` party evaluation points
    `α : Fin N → R` (`2 * d < N`, pairwise distinct), any packed slot points `β : Fin ℓ → R`, and any
    target secret value `s₀ : R`, the explicit non-constant polynomials
    `f_d(X) = s₀ + (X - β_0)` (`deg = 1 ≤ d`) and `f_{2d}(X) = (s₀ + 1) + (X - β_0)^2` (`deg = 2 ≤ 2d`)
    satisfy:
    1. `SeparateDegreeCheck d f_d f_{2d}` (`PolyDegLe f_d d ∧ PolyDegLe f_{2d} (2 * d)`),
    2. **Both pass every dual-RS `SCRAPE` check on `α`** (`PassesDualScrape α d f_d ∧ PassesDualScrape α (2 * d) f_{2d}`),
    3. Genuinely non-constant leading terms (`polyCoeff f_d 1 = 1 ∧ polyCoeff f_{2d} 2 = 1`),
    4. Yet `f_d(β_0) = s₀ ≠ s₀ + 1 = f_{2d}(β_0)` (secret-mismatch poisoning)! -/
theorem scrape_separate_secret_mismatch_attack
    (h10 : (1 : R) ≠ 0) {N : Nat} (d ℓ : Nat) (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ)
    (α : Fin N → R) (β : Fin ℓ → R) (s0 : R) :
    let β0 := β ⟨0, hℓ⟩
    let f_d : List R := [s0 - β0, 1]
    let f_2d : List R := [(s0 + 1) + β0 * β0, -(2 * β0), 1]
    SeparateDegreeCheck d f_d f_2d ∧
    PassesDualScrape α d f_d ∧
    PassesDualScrape α (2 * d) f_2d ∧
    polyCoeff f_d 1 = 1 ∧
    polyCoeff f_2d 2 = 1 ∧
    polyEval f_d β0 = s0 ∧
    polyEval f_2d β0 = s0 + 1 ∧
    polyEval f_d β0 ≠ polyEval f_2d β0 := by
  intro β0 f_d f_2d
  refine ⟨⟨polyDegLe_of_length (by simp [f_d]; omega),
           polyDegLe_of_length (by simp [f_2d]; omega)⟩,
          passesDualScrape_of_length α d f_d (by simp [f_d]; omega),
          passesDualScrape_of_length α (2 * d) f_2d (by simp [f_2d]; omega),
          rfl, rfl, ?_, ?_, ?_⟩
  · simp only [f_d, polyEval]; grind
  · simp only [f_2d, polyEval]; grind
  · simp only [f_d, f_2d, polyEval]
    intro heq
    have h01 : (0 : R) = 1 := by grind
    exact h10 h01.symm

/-- Algebraic slot implication of divisibility `f_{2d} - f_d = μ * q` over any `CommRing R`. -/
theorem mu_quotient_div_implies_slot_eq
    {ℓ : Nat} (β : Fin ℓ → R) (f_d f_2d q : List R)
    (hdiv : ∀ x : R, polyEval (polySub f_2d f_d) x = polyEval (polyMul (vanishingPoly β) q) x) :
    ∀ j : Fin ℓ, polyEval f_2d (β j) = polyEval f_d (β j) := by
  intro j
  have hj := hdiv (β j)
  rw [polyEval_sub, polyEval_mul, polyEval_vanishingPoly_slot β j] at hj
  grind

/-- Synthetic division of `p(X)` by `(X - β)`: returns `(quotient, remainder)` with
    `p(X) = (X - β) * quotient(X) + remainder` and `quotient.length = p.length - 1`. -/
def synDivLinear (β : R) : List R → List R × R
  | [] => ([], 0)
  | [c] => ([], c)
  | c :: c2 :: cs =>
    let qr := synDivLinear β (c2 :: cs)
    (qr.2 :: qr.1, c + β * qr.2)

theorem synDivLinear_spec (β : R) : ∀ (p : List R),
    (synDivLinear β p).2 = polyEval p β ∧
    (synDivLinear β p).1.length = p.length - 1 ∧
    ∀ x : R, polyEval p x = polyEval (polyMul (linFactor β) (synDivLinear β p).1) x + (synDivLinear β p).2
  | [] => by
    refine ⟨rfl, rfl, fun x => ?_⟩
    simp only [synDivLinear, polyEval_mul, polyEval]
    grind
  | [c] => by
    refine ⟨by simp only [synDivLinear, polyEval]; grind, rfl, fun x => ?_⟩
    simp only [synDivLinear, polyEval_mul, polyEval]
    grind
  | c :: c2 :: cs => by
    obtain ⟨hrem, hlen, hdec⟩ := synDivLinear_spec β (c2 :: cs)
    refine ⟨?_, ?_, ?_⟩
    · simp only [synDivLinear]
      rw [hrem]
      simp only [polyEval]
    · simp only [synDivLinear, List.length] at hlen ⊢
      omega
    · intro x
      simp only [synDivLinear]
      have hx := hdec x
      rw [polyEval_mul, polyEval_linFactor] at hx ⊢
      change c + x * polyEval (c2 :: cs) x =
        (x - β) * ((synDivLinear β (c2 :: cs)).2 + x * polyEval (synDivLinear β (c2 :: cs)).1 x) +
          (c + β * (synDivLinear β (c2 :: cs)).2)
      rw [hx]
      grind

end MuQuotientScrape

section MuQuotientScrapeField

variable {F : Type} [Field F]

private theorem polyAdd_length_le : ∀ (p q : List F) (n : Nat),
    p.length ≤ n → q.length ≤ n → (polyAdd p q).length ≤ n
  | [], q, n, _, hq => by simpa [polyAdd] using hq
  | a :: as, [], n, hp, _ => by simpa [polyAdd] using hp
  | a :: as, b :: bs, 0, hp, _ => by simp at hp
  | a :: as, b :: bs, n + 1, hp, hq => by
    simp only [polyAdd, List.length] at hp hq ⊢
    have := polyAdd_length_le as bs n (by omega) (by omega)
    omega

private theorem polyNeg_length (p : List F) : (polyNeg p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [polyNeg, ih]

private theorem polySub_length_le (p q : List F) (n : Nat)
    (hp : p.length ≤ n) (hq : q.length ≤ n) : (polySub p q).length ≤ n := by
  unfold polySub
  apply polyAdd_length_le p (polyNeg q) n hp
  rw [polyNeg_length]
  exact hq

/-- Iterated Factor Theorem over any field `F`: if `h(X)` has `h.length ≤ D + 1` (`ℓ ≤ D`) and
    vanishes at pairwise-distinct roots `βs` (`βs.length = ℓ`), then `h(X)` equals
    `vanishingList βs * q(X)` pointwise with `q.length ≤ (D - ℓ) + 1` (`deg q ≤ D - ℓ`). -/
theorem vanishingList_divides_of_roots :
    ∀ (βs : List F) (D : Nat) (h : List F),
      βs.Pairwise (· ≠ ·) →
      βs.length ≤ D →
      h.length ≤ D + 1 →
      (∀ b ∈ βs, polyEval h b = 0) →
      ∃ q : List F, q.length ≤ (D - βs.length) + 1 ∧
        ∀ x : F, polyEval h x = polyEval (polyMul (vanishingList βs) q) x
  | [], D, h, _, _, hlen, _ =>
    ⟨h, by simpa using hlen, fun x => by simp [vanishingList, polyEval_mul, polyEval]; grind⟩
  | b :: bs, D, h, hpw, hblen, hlen, hroots => by
    obtain ⟨hrem, hqlen, hdec⟩ := synDivLinear_spec b h
    let q1 := (synDivLinear b h).1
    have hb0 : polyEval h b = 0 := hroots b (List.mem_cons_self ..)
    have hrem0 : (synDivLinear b h).2 = 0 := hrem.trans hb0
    have hq1_eval : ∀ x : F, polyEval h x = (x - b) * polyEval q1 x := by
      intro x
      have hx := hdec x
      rw [hrem0, polyEval_mul, polyEval_linFactor] at hx
      dsimp [q1]; grind
    obtain ⟨hne_b, hpw_bs⟩ := List.pairwise_cons.mp hpw
    have hq1_roots : ∀ b' ∈ bs, polyEval q1 b' = 0 := by
      intro b' hb'
      have h0 : polyEval h b' = 0 := hroots b' (List.mem_cons_of_mem b hb')
      rw [hq1_eval b'] at h0
      have hdiff_ne : b' - b ≠ 0 := by
        have hbb : b ≠ b' := hne_b b' hb'
        grind
      by_cases hq0 : polyEval q1 b' = 0
      · exact hq0
      · exfalso
        have := congrArg (fun z => (b' - b)⁻¹ * z) h0
        grind
    have hD1 : bs.length ≤ D - 1 := by simp at hblen; omega
    have hq1_len : q1.length ≤ (D - 1) + 1 := by dsimp [q1]; omega
    obtain ⟨q, hq_len, hq_eq⟩ :=
      vanishingList_divides_of_roots bs (D - 1) q1 hpw_bs hD1 hq1_len hq1_roots
    refine ⟨q, ?_, ?_⟩
    · simp only [List.length] at hblen ⊢
      have : D - 1 - bs.length = D - (bs.length + 1) := by omega
      omega
    · intro x
      rw [hq1_eval x, hq_eq x]
      simp only [vanishingList, polyEval_mul, polyEval_linFactor]
      grind

/-- **Fix 3B — Exact `iff` Characterization of `μ`-Quotient `SCRAPE` (`mu_quotient_scrape_iff`, `S1` §3.2)**:
    Over any field `F` with pairwise distinct packed slots `β : Fin ℓ → F` and `ℓ ≤ 2 * d`:
    for any polynomials `f_d` (`f_d.length ≤ d + 1`) and `f_{2d}` (`f_{2d}.length ≤ 2 * d + 1`),
    `f_{2d}(β_j) = f_d(β_j)` holds for **every** slot `j ∈ Fin ℓ` **if and only if** there exists a
    quotient polynomial `q` of degree `≤ 2 * d - ℓ` (`PolyDegLe q (2 * d - ℓ)`) such that
    `(f_{2d} - f_d)(x) = (μ * q)(x)` for all `x : F`. -/
theorem mu_quotient_scrape_iff
    {ℓ d : Nat} (hℓ : ℓ ≤ 2 * d) (β : Fin ℓ → F)
    (hdistinct : ∀ i j : Fin ℓ, i ≠ j → β i ≠ β j)
    (f_d f_2d : List F)
    (hfd : f_d.length ≤ d + 1) (hf2d : f_2d.length ≤ 2 * d + 1) :
    (∀ j : Fin ℓ, polyEval f_2d (β j) = polyEval f_d (β j)) ↔
      ∃ q : List F, PolyDegLe q (2 * d - ℓ) ∧
        ∀ x : F, polyEval (polySub f_2d f_d) x = polyEval (polyMul (vanishingPoly β) q) x := by
  constructor
  · intro hslots
    have hpw : (List.ofFn β).Pairwise (· ≠ ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_ofFn]
      exact hdistinct ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (by intro h; cases h; omega)
    have hdiff_len : (polySub f_2d f_d).length ≤ 2 * d + 1 :=
      polySub_length_le f_2d f_d (2 * d + 1) hf2d (by omega)
    have hroots : ∀ b ∈ List.ofFn β, polyEval (polySub f_2d f_d) b = 0 := by
      intro b hb
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
      rw [polyEval_sub, hslots j]
      grind
    obtain ⟨q, hq_len, hq_eq⟩ :=
      vanishingList_divides_of_roots (List.ofFn β) (2 * d) (polySub f_2d f_d)
        hpw (by simpa using hℓ) hdiff_len hroots
    simp only [List.length_ofFn] at hq_len
    exact ⟨q, polyDegLe_of_length hq_len, hq_eq⟩
  · rintro ⟨q, hq_deg, hdiv⟩
    exact mu_quotient_div_implies_slot_eq β f_d f_2d q hdiv

private theorem polyScale_length (c : F) : ∀ (p : List F), (polyScale c p).length = p.length
  | [] => rfl
  | _ :: as => by simp [polyScale, polyScale_length c as]

private theorem polyMul_length_le :
    ∀ (p q : List F) (dp dq : Nat),
      p.length ≤ dp + 1 → q.length ≤ dq + 1 → (polyMul p q).length ≤ (dp + dq) + 1
  | [], _, _, _, _, _ => by simp [polyMul]
  | [c], q, dp, dq, _, hq => by
    simp only [polyMul]
    apply polyAdd_length_le
    · rw [polyScale_length]; omega
    · simp
  | c :: c2 :: cs, q, 0, _, hp, _ => by simp at hp
  | c :: c2 :: cs, q, dp + 1, dq, hp, hq => by
    change (polyAdd (polyScale c q) (0 :: polyMul (c2 :: cs) q)).length ≤ (dp + 1 + dq) + 1
    apply polyAdd_length_le
    · rw [polyScale_length]; omega
    · simp only [List.length]
      have ih := polyMul_length_le (c2 :: cs) q dp dq (by simp only [List.length] at hp ⊢; omega) hq
      omega

private theorem vanishingList_length_le : ∀ (βs : List F), (vanishingList βs).length ≤ βs.length + 1
  | [] => by simp [vanishingList]
  | b :: bs => by
    simp only [vanishingList, List.length]
    have hmul := polyMul_length_le (linFactor b) (vanishingList bs) 1 bs.length
      (by simp [linFactor]) (vanishingList_length_le bs)
    omega

private theorem polyEval_eq_zero_of_distinct_roots :
    ∀ (αs : List F) (p : List F),
      αs.Pairwise (· ≠ ·) →
      p.length ≤ αs.length →
      (∀ a ∈ αs, polyEval p a = 0) →
      ∀ x : F, polyEval p x = 0
  | [], p, _, hlen, _, x => by
    cases p with
    | nil => rfl
    | cons _ _ => simp at hlen
  | a :: as, p, hpw, hlen, hroots, x => by
    obtain ⟨hrem, hqlen, hdec⟩ := synDivLinear_spec a p
    let q1 := (synDivLinear a p).1
    have ha0 : polyEval p a = 0 := hroots a (List.mem_cons_self ..)
    have hrem0 : (synDivLinear a p).2 = 0 := hrem.trans ha0
    have hq1_eval : ∀ z : F, polyEval p z = (z - a) * polyEval q1 z := by
      intro z
      have hz := hdec z
      rw [hrem0, polyEval_mul, polyEval_linFactor] at hz
      dsimp [q1]; grind
    obtain ⟨hne_a, hpw_as⟩ := List.pairwise_cons.mp hpw
    have hq1_roots : ∀ a' ∈ as, polyEval q1 a' = 0 := by
      intro a' ha'
      have h0 : polyEval p a' = 0 := hroots a' (List.mem_cons_of_mem a ha')
      rw [hq1_eval a'] at h0
      have hdiff_ne : a' - a ≠ 0 := by have := hne_a a' ha'; grind
      by_cases hq0 : polyEval q1 a' = 0
      · exact hq0
      · exfalso
        have := congrArg (fun z => (a' - a)⁻¹ * z) h0
        grind
    have hq1_zero := polyEval_eq_zero_of_distinct_roots as q1 hpw_as
      (by simp at hlen; dsimp [q1]; omega) hq1_roots x
    rw [hq1_eval x, hq1_zero]
    grind

/-- **Fix 3C — Sharewise Verifier Soundness (`mu_quotient_share_check_sound`, `S1` §3.2)**:
    Why `deg q ≤ 2 * d - ℓ` is load-bearing on party shares: when `SCRAPE` enforces `f_d.length ≤ d + 1`,
    `f_{2d}.length ≤ 2 * d + 1`, and **`q.length ≤ (2 * d - ℓ) + 1`** (`ℓ ≤ 2 * d`), and `2 * d + 1`
    parties with pairwise distinct evaluation points `α : Fin (2 * d + 1) → F` verify sharewise that
    `f_{2d}(α_i) - f_d(α_i) = μ(α_i) * q(α_i)`, the polynomial `(f_{2d} - f_d) - μ * q` has degree
    `≤ 2 * d` with `2 * d + 1` distinct roots — forcing `f_{2d} - f_d = μ * q` identically and
    `f_{2d}(β_j) = f_d(β_j)` at **every** secret slot `j ∈ Fin ℓ`! -/
theorem mu_quotient_share_check_sound
    {ℓ d : Nat} (hℓ : ℓ ≤ 2 * d)
    (β : Fin ℓ → F) (α : Fin (2 * d + 1) → F)
    (hα_distinct : ∀ i j : Fin (2 * d + 1), i ≠ j → α i ≠ α j)
    (f_d f_2d q : List F)
    (hfd : f_d.length ≤ d + 1)
    (hf2d : f_2d.length ≤ 2 * d + 1)
    (hq : q.length ≤ (2 * d - ℓ) + 1)
    (hshares : ∀ i : Fin (2 * d + 1),
      polyEval f_2d (α i) - polyEval f_d (α i) = polyEval (vanishingPoly β) (α i) * polyEval q (α i)) :
    (∀ x : F, polyEval (polySub f_2d f_d) x = polyEval (polyMul (vanishingPoly β) q) x) ∧
    (∀ j : Fin ℓ, polyEval f_2d (β j) = polyEval f_d (β j)) := by
  let diff := polySub (polySub f_2d f_d) (polyMul (vanishingPoly β) q)
  have hvan_len : (vanishingPoly β).length ≤ ℓ + 1 := by
    unfold vanishingPoly
    have h := vanishingList_length_le (List.ofFn β)
    simpa using h
  have hmul_len : (polyMul (vanishingPoly β) q).length ≤ 2 * d + 1 := by
    have h := polyMul_length_le (vanishingPoly β) q ℓ (2 * d - ℓ) hvan_len hq
    omega
  have hdiff_len : diff.length ≤ 2 * d + 1 :=
    polySub_length_le _ _ (2 * d + 1)
      (polySub_length_le f_2d f_d (2 * d + 1) hf2d (by omega)) hmul_len
  have hpw : (List.ofFn α).Pairwise (· ≠ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hα_distinct ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (by intro h; cases h; omega)
  have hroots : ∀ a ∈ List.ofFn α, polyEval diff a = 0 := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    dsimp [diff]
    rw [polyEval_sub, polyEval_sub, polyEval_mul, hshares i]
    grind
  have hzero := polyEval_eq_zero_of_distinct_roots (List.ofFn α) diff hpw
    (by simpa using hdiff_len) hroots
  have hident : ∀ x : F, polyEval (polySub f_2d f_d) x = polyEval (polyMul (vanishingPoly β) q) x := by
    intro x
    have hx := hzero x
    dsimp [diff] at hx
    rw [polyEval_sub] at hx
    grind
  exact ⟨hident, mu_quotient_div_implies_slot_eq β f_d f_2d q hident⟩

private theorem synDivLinear_all_zero_imp (a : F) : ∀ (p : List F),
    (synDivLinear a p).2 = 0 → (∀ c ∈ (synDivLinear a p).1, c = 0) → ∀ c ∈ p, c = 0
  | [], _, _, _, hc => nomatch hc
  | [c], hrem, _, x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    simpa [synDivLinear] using hrem
  | c :: c2 :: cs, hrem, hq0, x, hx => by
    simp only [synDivLinear] at hrem hq0
    have hremTail : (synDivLinear a (c2 :: cs)).2 = 0 := hq0 _ (List.mem_cons_self ..)
    have hqTail : ∀ u ∈ (synDivLinear a (c2 :: cs)).1, u = 0 :=
      fun u hu => hq0 u (List.mem_cons_of_mem _ hu)
    have htail0 := synDivLinear_all_zero_imp a (c2 :: cs) hremTail hqTail
    rcases List.mem_cons.mp hx with rfl | hrest
    · rw [hremTail] at hrem; grind
    · exact htail0 x hrest

private theorem polyEval_zero_of_all_zero : ∀ (p : List F) (x : F),
    (∀ c ∈ p, c = 0) → polyEval p x = 0
  | [], _, _ => rfl
  | c :: cs, x, h => by
    simp only [polyEval]
    rw [h c (List.mem_cons_self ..), polyEval_zero_of_all_zero cs x (fun u hu => h u (List.mem_cons_of_mem c hu))]
    grind

private theorem exists_finCount_pos_of_fin {N : Nat} (P : Fin N → Bool) :
    (∀ i : Fin N, P i = false) → Hfhss.finCount N P = 0 := by
  induction N with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [Hfhss.finCount, h ⟨n, Nat.lt_succ_self n⟩, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact ih (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Constructive root bound for `polyEval` over any finite field enumeration `enum : Fin card → F`:
    a polynomial of length `≤ D + 1` with at least one nonzero coefficient has at most `D` roots in `enum`. -/
theorem polyEval_roots_finCount_le [DecidableEq F] {card : Nat}
    (enum : Fin card → F) (hinj : Function.Injective enum) :
    ∀ (D : Nat) (p : List F),
      p.length ≤ D + 1 → (∃ c ∈ p, c ≠ 0) →
      Hfhss.finCount card (fun r : Fin card => decide (polyEval p (enum r) = 0)) ≤ D
  | 0, p, hlen, ⟨c, hcmem, hcnz⟩ => by
    cases p with
    | nil => cases hcmem
    | cons c0 tail =>
      cases tail with
      | nil =>
        simp only [List.mem_singleton] at hcmem
        subst hcmem
        have hall : ∀ r : Fin card, decide (polyEval [c] (enum r) = 0) = false := by
          intro r
          rw [decide_eq_false_iff_not]
          simp only [polyEval]
          intro h0
          apply hcnz
          grind
        rw [exists_finCount_pos_of_fin _ hall]
        omega
      | cons _ _ => simp at hlen
  | D + 1, p, hlen, ⟨c, hcmem, hcnz⟩ => by
    by_cases hex : ∃ r0 : Fin card, polyEval p (enum r0) = 0
    · obtain ⟨r0, hr0⟩ := hex
      let a := enum r0
      obtain ⟨hrem, hqlen, hdec⟩ := synDivLinear_spec a p
      let q1 := (synDivLinear a p).1
      have hrem0 : (synDivLinear a p).2 = 0 := hrem.trans hr0
      have hq1_nz : ∃ u ∈ q1, u ≠ 0 := by
        apply Classical.byContradiction
        intro hnot
        have hall0 : ∀ u ∈ q1, u = 0 := fun u hu =>
          Classical.byContradiction (fun hunz => hnot ⟨u, hu, hunz⟩)
        exact hcnz (synDivLinear_all_zero_imp a p hrem0 hall0 c hcmem)
      have hq1_bound := polyEval_roots_finCount_le enum hinj D q1 (by dsimp [q1]; omega) hq1_nz
      have hcov : ∀ r : Fin card,
          decide (polyEval p (enum r) = 0) = true →
          (decide (r = r0) || decide (polyEval q1 (enum r) = 0)) = true := by
        intro r hr
        rw [decide_eq_true_eq] at hr
        have hx := hdec (enum r)
        rw [hr, hrem0, polyEval_mul, polyEval_linFactor] at hx
        by_cases hrr0 : r = r0
        · simp [hrr0]
        · have hne : enum r - a ≠ 0 := by
            intro h0
            have heq : enum r = enum r0 := by dsimp [a] at h0; grind
            exact hrr0 (hinj heq)
          have hq0 : polyEval q1 (enum r) = 0 := by
            by_cases hqz : polyEval q1 (enum r) = 0
            · exact hqz
            · exfalso
              have := congrArg (fun z => (enum r - a)⁻¹ * z) hx
              grind
          simp [hq0]
      have hmono := Hfhss.finCount_mono hcov
      have hor := Hfhss.finCount_or_le card (fun r => decide (r = r0))
        (fun r => decide (polyEval q1 (enum r) = 0))
      have hone : Hfhss.finCount card (fun r => decide (r = r0)) ≤ 1 := by
        apply Hfhss.finCount_le_one_of_unique
        intro i j hi hj
        rw [decide_eq_true_eq] at hi hj
        exact hi.trans hj.symm
      omega
    · have hall : ∀ r : Fin card, decide (polyEval p (enum r) = 0) = false := by
        intro r
        simp only [decide_eq_false_iff_not]
        intro h0
        exact hex ⟨r, h0⟩
      rw [exists_finCount_pos_of_fin _ hall]
      omega

/-- **Fix 3D — Full Non-Vacuous `μ`-Quotient `SCRAPE` Soundness (`mu_quotient_scrape_sound`)**:
    Over any finite field `[Field F] [DecidableEq F]` enumerated by injective `enum : Fin card → F`
    (`0 < card`), with explicit degree bounds `f_d.length ≤ d + 1`, `f_2d.length ≤ 2 * d + 1`,
    `ℓ ≤ 2 * d`, `2 * d < N`, pairwise distinct slots `β : Fin ℓ → F`, and pairwise distinct party
    evaluation points `α : Fin N → F`:
    1. **Exact divisibility `iff` slot agreement**: `(∀ j : Fin ℓ, f_2d(β_j) = f_d(β_j))` holds
       iff `∃ q` of degree `≤ 2 * d - ℓ` (`PolyDegLe q (2 * d - ℓ)`) with `f_2d - f_d = μ * q`.
    2. **Sharewise verification over `N > 2 * d` points**: for any `q` with `q.length ≤ (2 * d - ℓ) + 1`,
       agreement `(f_2d - f_d)(α_i) = μ(α_i) * q(α_i)` on all `i : Fin N` forces `f_2d(β_j) = f_d(β_j)`
       at every secret slot `j : Fin ℓ`.
    3. **Schwartz-Zippel soundness `≤ (2 * d) / |F|` on a random evaluation probe `r ∈ F`**:
       whenever `∃ j : Fin ℓ, f_2d(β_j) ≠ f_d(β_j)`, for ANY `q` with `q.length ≤ (2 * d - ℓ) + 1`,
       the probability that `r` accepts `(f_2d - f_d)(r) = μ(r) * q(r)` is `≤ (2 * d) / card`.
    4. **Schwartz-Zippel soundness `≤ (2 * d) / |F|` on a random Vandermonde dual-share probe**:
       whenever `∃ j : Fin ℓ, f_2d(β_j) ≠ f_d(β_j)`, for ANY `q` with `q.length ≤ (2 * d - ℓ) + 1`,
       the sharewise discrepancy vector `Δ_i = (f_2d - f_d)(α_i) - μ(α_i) * q(α_i)` (`i < 2 * d + 1`)
       passes the random dual linear probe `∑_{i=0}^{2d} Δ_i · r^i = 0` with probability `≤ (2 * d) / card`! -/
theorem mu_quotient_scrape_sound [DecidableEq F]
    {ℓ d N card : Nat} (hℓ : ℓ ≤ 2 * d) (hN : 2 * d < N) (hcard : 0 < card)
    (β : Fin ℓ → F) (hβ_distinct : ∀ i j : Fin ℓ, i ≠ j → β i ≠ β j)
    (α : Fin N → F) (hα_distinct : ∀ i j : Fin N, i ≠ j → α i ≠ α j)
    (enum : Fin card → F) (henum_inj : Function.Injective enum)
    (f_d f_2d : List F)
    (hfd : f_d.length ≤ d + 1) (hf2d : f_2d.length ≤ 2 * d + 1) :
    ((∀ j : Fin ℓ, polyEval f_2d (β j) = polyEval f_d (β j)) ↔
      ∃ q : List F, PolyDegLe q (2 * d - ℓ) ∧
        ∀ x : F, polyEval (polySub f_2d f_d) x = polyEval (polyMul (vanishingPoly β) q) x) ∧
    (∀ q : List F, q.length ≤ (2 * d - ℓ) + 1 →
      (∀ i : Fin N,
        polyEval f_2d (α i) - polyEval f_d (α i) = polyEval (vanishingPoly β) (α i) * polyEval q (α i)) →
      ∀ j : Fin ℓ, polyEval f_2d (β j) = polyEval f_d (β j)) ∧
    (∀ q : List F, q.length ≤ (2 * d - ℓ) + 1 →
      (∃ j : Fin ℓ, polyEval f_2d (β j) ≠ polyEval f_d (β j)) →
      Hfhss.RatProb.le
        (Hfhss.finUniformProb card hcard (fun r : Fin card =>
          decide (polyEval f_2d (enum r) - polyEval f_d (enum r) =
            polyEval (vanishingPoly β) (enum r) * polyEval q (enum r))))
        ⟨2 * d, card, hcard⟩) ∧
    (∀ q : List F, q.length ≤ (2 * d - ℓ) + 1 →
      (∃ j : Fin ℓ, polyEval f_2d (β j) ≠ polyEval f_d (β j)) →
      let disc : Fin (2 * d + 1) → F := fun i =>
        let ai := α ⟨i.val, by omega⟩
        polyEval f_2d ai - polyEval f_d ai - polyEval (vanishingPoly β) ai * polyEval q ai
      Hfhss.RatProb.le
        (Hfhss.finUniformProb card hcard (fun r : Fin card =>
          decide (polyEval (List.ofFn disc) (enum r) = 0)))
        ⟨2 * d, card, hcard⟩) := by
  let αSub : Fin (2 * d + 1) → F := fun i => α ⟨i.val, by omega⟩
  have hαSub_dist : ∀ i j : Fin (2 * d + 1), i ≠ j → αSub i ≠ αSub j := by
    intro i j hij
    apply hα_distinct ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    intro heq
    exact hij (Fin.ext (congrArg (Fin.val : Fin N → Nat) heq))
  have hvan_len : (vanishingPoly β).length ≤ ℓ + 1 := by
    unfold vanishingPoly
    simpa using vanishingList_length_le (List.ofFn β)
  refine ⟨mu_quotient_scrape_iff hℓ β hβ_distinct f_d f_2d hfd hf2d, ?_, ?_, ?_⟩
  · intro q hq hshares
    exact (mu_quotient_share_check_sound hℓ β αSub hαSub_dist f_d f_2d q hfd hf2d hq
      (fun i => hshares ⟨i.val, by omega⟩)).2
  · intro q hq ⟨j0, hj0⟩
    let diff := polySub (polySub f_2d f_d) (polyMul (vanishingPoly β) q)
    have hmul_len : (polyMul (vanishingPoly β) q).length ≤ 2 * d + 1 := by
      have h := polyMul_length_le (vanishingPoly β) q ℓ (2 * d - ℓ) hvan_len hq
      omega
    have hdiff_len : diff.length ≤ 2 * d + 1 :=
      polySub_length_le _ _ (2 * d + 1)
        (polySub_length_le f_2d f_d (2 * d + 1) hf2d (by omega)) hmul_len
    have hdiff_nz : ∃ c ∈ diff, c ≠ 0 := by
      apply Classical.byContradiction
      intro hnot
      have hall0 : ∀ c ∈ diff, c = 0 := fun c hc =>
        Classical.byContradiction (fun hcnz => hnot ⟨c, hc, hcnz⟩)
      have h0 := polyEval_zero_of_all_zero diff (β j0) hall0
      dsimp [diff] at h0
      rw [polyEval_sub, polyEval_sub, polyEval_mul, polyEval_vanishingPoly_slot β j0] at h0
      apply hj0
      grind
    have hcnt := polyEval_roots_finCount_le enum henum_inj (2 * d) diff hdiff_len hdiff_nz
    have hpred_eq :
        Hfhss.finCount card (fun r : Fin card =>
          decide (polyEval f_2d (enum r) - polyEval f_d (enum r) =
            polyEval (vanishingPoly β) (enum r) * polyEval q (enum r))) ≤
        Hfhss.finCount card (fun r : Fin card => decide (polyEval diff (enum r) = 0)) := by
      apply Hfhss.finCount_mono
      intro r hr
      rw [decide_eq_true_eq] at hr ⊢
      dsimp [diff]
      rw [polyEval_sub, polyEval_sub, polyEval_mul, hr]
      grind
    unfold Hfhss.RatProb.le Hfhss.finUniformProb
    dsimp only
    exact Nat.mul_le_mul_right card (Nat.le_trans hpred_eq hcnt)
  · intro q hq ⟨j0, hj0⟩
    dsimp only
    let disc : Fin (2 * d + 1) → F := fun i =>
      let ai := α ⟨i.val, by omega⟩
      polyEval f_2d ai - polyEval f_d ai - polyEval (vanishingPoly β) ai * polyEval q ai
    have hdisc_nz : ∃ c ∈ List.ofFn disc, c ≠ 0 := by
      apply Classical.byContradiction
      intro hnot
      have hshares : ∀ i : Fin (2 * d + 1),
          polyEval f_2d (αSub i) - polyEval f_d (αSub i) =
            polyEval (vanishingPoly β) (αSub i) * polyEval q (αSub i) := by
        intro i
        have hmem : disc i ∈ List.ofFn disc := List.mem_ofFn.mpr ⟨i, rfl⟩
        have h0 : disc i = 0 := Classical.byContradiction (fun hnz => hnot ⟨disc i, hmem, hnz⟩)
        dsimp [disc, αSub] at h0 ⊢
        grind
      exact hj0 ((mu_quotient_share_check_sound hℓ β αSub hαSub_dist f_d f_2d q hfd hf2d hq hshares).2 j0)
    have hlen : (List.ofFn disc).length ≤ 2 * d + 1 := by simp
    have hcnt := polyEval_roots_finCount_le enum henum_inj (2 * d) (List.ofFn disc) hlen hdisc_nz
    unfold Hfhss.RatProb.le Hfhss.finUniformProb
    dsimp only
    exact Nat.mul_le_mul_right card hcnt

end MuQuotientScrapeField

/-! ## 4. Attack & Fix 4: `ChunkBuf` Reciprocal-Free GDN & Undecayed vs. Decayed Error Feedback -/

section ChunkBufAndErrorFeedback

variable {R : Type} [CommRing R]

/-- Inner product `k_sᵀ k_τ = ∑_{i < dk} k_s[i] * k_τ[i]`. -/
def vecDot (dk : Nat) (u v : Nat → R) : R :=
  sumTo (fun i => u i * v i) dk

/-- Matrix-transpose contraction `(Mᵀ k)[j] = ∑_{i < dk} M[i, j] * k[i]`. -/
def matTransMulVec (dk : Nat) (M : Nat → Nat → R) (x : Nat → R) (j : Nat) : R :=
  sumTo (fun i => M i j * x i) dk

/-- Coupled step-by-step Gated-DeltaNet recurrence over `τ = 0, 1, …`:
    `u_τ = (α_τ S_τ)ᵀ k_τ`, `d_τ = β_τ (v_τ - u_τ)`, `S_{τ+1} = α_τ S_τ + k_τ d_τᵀ`. -/
def gdnStepState (dk : Nat) (M0 : Nat → Nat → R) (α β : Nat → R) (k v : Nat → Nat → R) :
    Nat → (Nat → Nat → R)
  | 0 => M0
  | τ + 1 =>
    let S := gdnStepState dk M0 α β k v τ
    let u := fun j => matTransMulVec dk (fun i j' => α τ * S i j') (k τ) j
    let d := fun j => β τ * (v τ j - u j)
    fun i j => α τ * S i j + k τ i * d j

def gdnStepU (dk : Nat) (M0 : Nat → Nat → R) (α β : Nat → R) (k v : Nat → Nat → R) (τ j : Nat) : R :=
  matTransMulVec dk (fun i j' => α τ * gdnStepState dk M0 α β k v τ i j') (k τ) j

def gdnStepD (dk : Nat) (M0 : Nat → Nat → R) (α β : Nat → R) (k v : Nat → Nat → R) (τ j : Nat) : R :=
  β τ * (v τ j - gdnStepU dk M0 α β k v τ j)

/-- Reciprocal-free base decay scalar `Γ_τ = ∏_{r=0}^τ α_r` (`Γ_0 = α_0`, `Γ_{τ+1} = α_{τ+1} * Γ_τ`). -/
def chunkGamma (α : Nat → R) : Nat → R
  | 0 => α 0
  | τ + 1 => α (τ + 1) * chunkGamma α τ

/-- Reciprocal-free buffer decay scalar `γ_{τ, s} = ∏_{r=s+1}^τ α_r` (`1` for `τ ≤ s`). -/
def chunkBufDecay (α : Nat → R) (s : Nat) : Nat → R
  | 0 => 1
  | τ + 1 => if τ + 1 ≤ s then 1 else α (τ + 1) * chunkBufDecay α s τ

theorem chunkBufDecay_self (α : Nat → R) (s : Nat) : chunkBufDecay α s s = 1 := by
  cases s with
  | zero => rfl
  | succ s => simp [chunkBufDecay]

theorem chunkBufDecay_succ_of_le (α : Nat → R) {s τ : Nat} (h : s ≤ τ) :
    chunkBufDecay α s (τ + 1) = α (τ + 1) * chunkBufDecay α s τ := by
  simp only [chunkBufDecay]
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' (by omega))]

/-- Unrolled state formula for arbitrary write sequence `d_0, d_1, …`. -/
def rawStepState (M0 : Nat → Nat → R) (α : Nat → R) (k d : Nat → Nat → R) :
    Nat → (Nat → Nat → R)
  | 0 => M0
  | τ + 1 => fun i j => α τ * rawStepState M0 α k d τ i j + k τ i * d τ j

/-- Rank-`W` `ChunkBuf` state flush after `W = τ + 1` steps (`S3` §2.3):
    `M_next = Γ_τ M_0 + ∑_{s < τ + 1} γ_{τ, s} k_s d_sᵀ`. -/
def chunkBufFlush (M0 : Nat → Nat → R) (α : Nat → R) (k d : Nat → Nat → R) (τ : Nat) :
    Nat → Nat → R :=
  fun i j =>
    chunkGamma α τ * M0 i j +
      sumTo (fun s => chunkBufDecay α s τ * (k s i * d s j)) (τ + 1)

theorem rawStepState_eq_chunkBufFlush (M0 : Nat → Nat → R) (α : Nat → R) (k d : Nat → Nat → R) :
    ∀ (τ i j : Nat), rawStepState M0 α k d (τ + 1) i j = chunkBufFlush M0 α k d τ i j
  | 0, i, j => by
    simp only [rawStepState, chunkBufFlush, chunkGamma, sumTo, chunkBufDecay_self]
    grind
  | τ + 1, i, j => by
    have ih := rawStepState_eq_chunkBufFlush M0 α k d τ i j
    change α (τ + 1) * rawStepState M0 α k d (τ + 1) i j + k (τ + 1) i * d (τ + 1) j =
      chunkBufFlush M0 α k d (τ + 1) i j
    rw [ih]
    unfold chunkBufFlush
    have hstep : sumTo (fun s => chunkBufDecay α s (τ + 1) * (k s i * d s j)) (τ + 1 + 1) =
        sumTo (fun s => chunkBufDecay α s (τ + 1) * (k s i * d s j)) (τ + 1) +
          chunkBufDecay α (τ + 1) (τ + 1) * (k (τ + 1) i * d (τ + 1) j) := rfl
    rw [hstep, chunkBufDecay_self]
    simp only [chunkGamma]
    have hsum :
        sumTo (fun s => chunkBufDecay α s (τ + 1) * (k s i * d s j)) (τ + 1) =
          α (τ + 1) * sumTo (fun s => chunkBufDecay α s τ * (k s i * d s j)) (τ + 1) := by
      rw [mul_sumTo']
      apply sumTo_congr
      intro s hs
      rw [chunkBufDecay_succ_of_le α (by omega)]
      grind
    rw [hsum]
    grind

/-- Unrolled `ChunkBuf` contraction `u_τ = Γ_τ (M_0ᵀ k_τ) + ∑_{s < τ} γ_{τ, s} (k_sᵀ k_τ) d_s`
    for arbitrary write vectors `d`. -/
def rawChunkU (dk : Nat) (M0 : Nat → Nat → R) (α : Nat → R) (k d : Nat → Nat → R) (τ j : Nat) : R :=
  chunkGamma α τ * matTransMulVec dk M0 (k τ) j +
    sumTo (fun s => chunkBufDecay α s τ * (vecDot dk (k s) (k τ) * d s j)) τ

theorem rawStepU_eq_rawChunkU (dk : Nat) (M0 : Nat → Nat → R) (α : Nat → R) (k d : Nat → Nat → R) :
    ∀ (τ j : Nat),
      matTransMulVec dk (fun i j' => α τ * rawStepState M0 α k d τ i j') (k τ) j =
        rawChunkU dk M0 α k d τ j
  | 0, j => by
    unfold rawChunkU matTransMulVec
    simp only [rawStepState, chunkGamma, sumTo]
    rw [mul_sumTo']
    have hz : ∀ x : R, x + 0 = x := fun _ => by grind
    rw [hz]
    apply sumTo_congr
    intro i _
    grind
  | τ + 1, j => by
    unfold rawChunkU matTransMulVec
    have hexpand : ∀ i,
        α (τ + 1) * rawStepState M0 α k d (τ + 1) i j * k (τ + 1) i =
          chunkGamma α (τ + 1) * (M0 i j * k (τ + 1) i) +
            sumTo (fun s => chunkBufDecay α s (τ + 1) * (k s i * k (τ + 1) i * d s j)) (τ + 1) := by
      intro i
      rw [rawStepState_eq_chunkBufFlush]
      unfold chunkBufFlush
      simp only [chunkGamma]
      have hmul :
          sumTo (fun s => chunkBufDecay α s (τ + 1) * (k s i * k (τ + 1) i * d s j)) (τ + 1) =
            α (τ + 1) * k (τ + 1) i *
              sumTo (fun s => chunkBufDecay α s τ * (k s i * d s j)) (τ + 1) := by
        rw [mul_sumTo']
        apply sumTo_congr
        intro s hs
        rw [chunkBufDecay_succ_of_le α (by omega)]
        grind
      rw [hmul]
      grind
    rw [sumTo_congr _ _ dk (fun i _ => hexpand i), sumTo_add, ← mul_sumTo', sumTo_comm]
    congr 1
    apply sumTo_congr
    intro s _
    unfold vecDot
    rw [← sumTo_mul_right, mul_sumTo']

/-- Purely structural prefix accumulator for `ChunkBuf`'s `(u_s, d_s)` buffer (`s < n`),
    computing each step solely from frozen `M_0` and prior buffered `(k_s, d_s)`. -/
def chunkBufPrefix (dk : Nat) (M0 : Nat → Nat → R) (α β : Nat → R) (k v : Nat → Nat → R) :
    Nat → (Nat → (Nat → R) × (Nat → R))
  | 0 => fun _ => (fun _ => 0, fun _ => 0)
  | τ + 1 =>
    let prev := chunkBufPrefix dk M0 α β k v τ
    let uCur := fun j =>
      chunkGamma α τ * matTransMulVec dk M0 (k τ) j +
        sumTo (fun s => chunkBufDecay α s τ * (vecDot dk (k s) (k τ) * (prev s).2 j)) τ
    let dCur := fun j => β τ * (v τ j - uCur j)
    fun t => if t = τ then (uCur, dCur) else prev t

def chunkBufU (dk : Nat) (M0 : Nat → Nat → R) (α β : Nat → R) (k v : Nat → Nat → R) (τ : Nat) : Nat → R :=
  (chunkBufPrefix dk M0 α β k v (τ + 1) τ).1

def chunkBufD (dk : Nat) (M0 : Nat → Nat → R) (α β : Nat → R) (k v : Nat → Nat → R) (τ : Nat) : Nat → R :=
  (chunkBufPrefix dk M0 α β k v (τ + 1) τ).2

private theorem chunkBufPrefix_stable (dk : Nat) (M0 : Nat → Nat → R) (α β : Nat → R)
    (k v : Nat → Nat → R) (s : Nat) :
    ∀ n : Nat, s < n →
      chunkBufPrefix dk M0 α β k v n s = chunkBufPrefix dk M0 α β k v (s + 1) s
  | 0, hs => by omega
  | n + 1, hs => by
    by_cases heq : s = n
    · subst heq; rfl
    · conv => lhs; simp only [chunkBufPrefix, heq, ↓reduceIte]
      exact chunkBufPrefix_stable dk M0 α β k v s n (by omega)

private theorem chunkBufU_eq_rawChunkU (dk : Nat) (M0 : Nat → Nat → R) (α β : Nat → R)
    (k v : Nat → Nat → R) (τ j : Nat) :
    chunkBufU dk M0 α β k v τ j = rawChunkU dk M0 α k (chunkBufD dk M0 α β k v) τ j := by
  unfold chunkBufU chunkBufPrefix rawChunkU chunkBufD
  simp only [↓reduceIte]
  congr 1
  apply sumTo_congr
  intro s hs
  rw [chunkBufPrefix_stable dk M0 α β k v s τ hs]

private theorem chunkBufD_eq_beta (dk : Nat) (M0 : Nat → Nat → R) (α β : Nat → R)
    (k v : Nat → Nat → R) (τ j : Nat) :
    chunkBufD dk M0 α β k v τ j = β τ * (v τ j - chunkBufU dk M0 α β k v τ j) := by
  unfold chunkBufD chunkBufU chunkBufPrefix
  simp only [↓reduceIte]

private theorem rawStepState_congr_d (M0 : Nat → Nat → R) (α : Nat → R) (k d1 d2 : Nat → Nat → R) :
    ∀ τ : Nat, (∀ s < τ, d1 s = d2 s) → rawStepState M0 α k d1 τ = rawStepState M0 α k d2 τ
  | 0, _ => rfl
  | τ + 1, h => by
    funext i j
    simp only [rawStepState]
    rw [rawStepState_congr_d M0 α k d1 d2 τ (fun s hs => h s (by omega)), h τ (by omega)]

private theorem gdnStepState_eq_rawStepState (dk : Nat) (M0 : Nat → Nat → R) (α β : Nat → R)
    (k v : Nat → Nat → R) :
    ∀ τ : Nat, gdnStepState dk M0 α β k v τ = rawStepState M0 α k (gdnStepD dk M0 α β k v) τ
  | 0 => rfl
  | τ + 1 => by
    funext i j
    simp only [gdnStepState, rawStepState]
    rw [← gdnStepState_eq_rawStepState dk M0 α β k v τ]
    rfl

/-- **Fix 4A (`chunkBuf_matches_step_gdn`, `S3` §2.3)**:
    Over **any** commutative ring `R` (including `α_τ = 0` — zero invertibility required!):
    1. At every step `τ`, `chunkBufU` (`u_τ = Γ_τ (M_0ᵀ k_τ) + ∑_{s < τ} γ_{τ, s} (k_sᵀ k_τ) d_s`)
       and `chunkBufD` match the exact coupled step-by-step GDN recurrence `(gdnStepU, gdnStepD)`
       (`S_{τ+1} = α_τ S_τ + k_τ d_τᵀ`), and
    2. For any chunk window `W ≥ 1`, the rank-`W` lazy flush
       `M_next = Γ_{W-1} M_0 + ∑_{s < W} γ_{W-1, s} k_s d_sᵀ` equals `gdnStepState ... W` entrywise! -/
theorem chunkBuf_matches_step_gdn
    (dk : Nat) (M0 : Nat → Nat → R) (α β : Nat → R) (k v : Nat → Nat → R) :
    (∀ τ : Nat,
      chunkBufU dk M0 α β k v τ = gdnStepU dk M0 α β k v τ ∧
      chunkBufD dk M0 α β k v τ = gdnStepD dk M0 α β k v τ) ∧
    (∀ (W : Nat), 1 ≤ W → ∀ i j : Nat,
      chunkBufFlush M0 α k (chunkBufD dk M0 α β k v) (W - 1) i j =
        gdnStepState dk M0 α β k v W i j) := by
  have hUD : ∀ n : Nat, ∀ τ < n,
      chunkBufU dk M0 α β k v τ = gdnStepU dk M0 α β k v τ ∧
      chunkBufD dk M0 α β k v τ = gdnStepD dk M0 α β k v τ := by
    intro n
    induction n with
    | zero => intro τ h; omega
    | succ n ih =>
      intro τ hτ
      by_cases hlt : τ < n
      · exact ih τ hlt
      · have heq : τ = n := by omega
        subst heq
        have hstate_eq : gdnStepState dk M0 α β k v τ =
            rawStepState M0 α k (chunkBufD dk M0 α β k v) τ := by
          rw [gdnStepState_eq_rawStepState]
          exact rawStepState_congr_d M0 α k _ _ τ (fun s hs => (ih s hs).2.symm)
        have hu_eq : chunkBufU dk M0 α β k v τ = gdnStepU dk M0 α β k v τ := by
          funext j
          rw [chunkBufU_eq_rawChunkU, ← rawStepU_eq_rawChunkU]
          unfold gdnStepU
          rw [hstate_eq]
        have hd_eq : chunkBufD dk M0 α β k v τ = gdnStepD dk M0 α β k v τ := by
          funext j
          rw [chunkBufD_eq_beta, hu_eq]
          rfl
        exact ⟨hu_eq, hd_eq⟩
  have hUD_all : ∀ τ : Nat,
      chunkBufU dk M0 α β k v τ = gdnStepU dk M0 α β k v τ ∧
      chunkBufD dk M0 α β k v τ = gdnStepD dk M0 α β k v τ :=
    fun τ => hUD (τ + 1) τ (by omega)
  refine ⟨hUD_all, ?_⟩
  intro W hW i j
  have hW_eq : (W - 1) + 1 = W := by omega
  rw [← rawStepState_eq_chunkBufFlush, hW_eq, gdnStepState_eq_rawStepState]
  have hst := rawStepState_congr_d M0 α k (chunkBufD dk M0 α β k v) (gdnStepD dk M0 α β k v) W
    (fun s _ => (hUD_all s).2)
  exact congrFun (congrFun hst i) j

/-- **Attack 4A (`factored_reciprocal_impossible_at_zero_gate`, `S3` §2.2 Trap #2)**:
    In any nontrivial commutative ring (`(1 : R) ≠ 0`), whenever a reset gate sets `α_τ = 0`,
    the cumulative decay `Γ_τ` vanishes and has **no** multiplicative inverse `Γ_τ⁻¹` in `R`
    (breaking Factored-Reciprocal `Ŝ_{τ+1} = Ŝ_τ + Γ_{τ+1}⁻¹ k_τ d_τᵀ`!). -/
theorem factored_reciprocal_impossible_at_zero_gate
    (h10 : (1 : R) ≠ 0) (α : Nat → R) (τ : Nat) (hzero : α τ = 0) :
    chunkGamma α τ = 0 ∧ ¬ ∃ inv : R, chunkGamma α τ * inv = 1 := by
  have hg0 : chunkGamma α τ = 0 := by
    cases τ with
    | zero => simpa [chunkGamma] using hzero
    | succ t => simp [chunkGamma, hzero]; grind
  refine ⟨hg0, ?_⟩
  rintro ⟨inv, hinv⟩
  rw [hg0] at hinv
  have h01 : (0 : R) = 1 := by grind
  exact h10 h01.symm

/-- Undecayed Error Feedback state update (`S3` §2.2 Trap #3, `arXiv:2611.38968` Eq. 11):
    adds pre-reset residual `r_{t-1}` without multiplying by `α_t`. -/
def undecayedEfUpdate (αt : R) (Shat rPrev : Nat → Nat → R) (kt dt : Nat → R) : Nat → Nat → R :=
  fun i j => αt * Shat i j + kt i * dt j + rPrev i j

/-- Decayed Error Feedback state update (`S3` §2.2 & §2.3 Fix):
    decays the quantization residual `r_{t-1}` by `α_t` alongside `Ŝ_t`. -/
def decayedEfUpdate (αt : R) (Shat rPrev : Nat → Nat → R) (kt dt : Nat → R) : Nat → Nat → R :=
  fun i j => αt * Shat i j + αt * rPrev i j + kt i * dt j

/-- **Attack & Fix 4B (`undecayed_vs_decayed_error_feedback`, `S3` §2.2 & §2.3)**:
    Let `S_true = Ŝ_t + r_{t-1}` be the exact decomposition of pre-step state into quantized state `Ŝ_t`
    plus rounding residual `r_{t-1}`, so the ideal post-step state is `S_ideal = α_t S_true + k_t d_tᵀ`:
    1. **Exactness for all `α_t`**: `decayedEfUpdate` equals `S_ideal` identically for every `α_t`.
    2. **Reset-gate cleanliness at `α_t = 0`**: `decayedEfUpdate 0 Ŝ_t r_{t-1} k_t d_t = k_t d_tᵀ`
       (completely zeroing any pre-reset residual `r_{t-1}`!).
    3. **Stale ghost injection under Undecayed EF at `α_t = 0`**: `undecayedEfUpdate 0` injects `r_{t-1}`
       verbatim (`k_t d_tᵀ + r_{t-1}`), corrupting `(i, j)` whenever `r_{t-1}[i, j] ≠ 0`! -/
theorem undecayed_vs_decayed_error_feedback
    (Shat rPrev : Nat → Nat → R) (kt dt : Nat → R) :
    (∀ αt : R, ∀ i j : Nat,
      decayedEfUpdate αt Shat rPrev kt dt i j =
        αt * (Shat i j + rPrev i j) + kt i * dt j) ∧
    (∀ i j : Nat,
      decayedEfUpdate 0 Shat rPrev kt dt i j = kt i * dt j) ∧
    (∀ i j : Nat,
      undecayedEfUpdate 0 Shat rPrev kt dt i j - kt i * dt j = rPrev i j) ∧
    (∀ i j : Nat, rPrev i j ≠ 0 →
      undecayedEfUpdate 0 Shat rPrev kt dt i j ≠ kt i * dt j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro αt i j; unfold decayedEfUpdate; grind
  · intro i j; unfold decayedEfUpdate; grind
  · intro i j; unfold undecayedEfUpdate; grind
  · intro i j hne heq
    unfold undecayedEfUpdate at heq
    apply hne
    grind

end ChunkBufAndErrorFeedback

section ChunkBufFixedPointDrift

/-- Fixed-point `ChunkBuf` flush state `(M_hat, r_prev)` under **Decayed Error Feedback**
    (matching `ChunkBufClear::flush_chunk` in `bonsai-model/src/layer_rns.rs`):
    at fixed-point scale `A > 0` (`A = 2^{f_a}`), given integer truncation `trunc : Int → Int`,
    per-chunk decay `γ t` (`≈ A · Γ_{W-1}`), and per-chunk exact update `U t` (at scale `2^{f_S + f_a}`):
    `r_dec = trunc (γ t * r_prev)`, `m_raw = γ t * M_hat + U t + r_dec`,
    `M_next = trunc m_raw`, `r_next = m_raw - A * M_next`. -/
def chunkFlushDecayedState (A : Int) (trunc : Int → Int) (M0 : Int) (γ U : Nat → Int) :
    Nat → Int × Int
  | 0 => (M0, 0)
  | t + 1 =>
    let st := chunkFlushDecayedState A trunc M0 γ U t
    let rDec := trunc (γ t * st.2)
    let mRaw := γ t * st.1 + U t + rDec
    let mNext := trunc mRaw
    (mNext, mRaw - A * mNext)

/-- Fixed-point `ChunkBuf` flush state `(M_hat, r_prev)` under **Undecayed Error Feedback**
    (`1 * r_prev` added without multiplying by `γ t`). -/
def chunkFlushUndecayedState (A : Int) (trunc : Int → Int) (M0 : Int) (γ U : Nat → Int) :
    Nat → Int × Int
  | 0 => (M0, 0)
  | t + 1 =>
    let st := chunkFlushUndecayedState A trunc M0 γ U t
    let mRaw := γ t * st.1 + U t + st.2
    let mNext := trunc mRaw
    (mNext, mRaw - A * mNext)

/-- Represented fixed-point state `S_rep = A * M_hat + r_prev` at scale `2^{f_S + f_a}`. -/
def repState (A : Int) (st : Int × Int) : Int :=
  A * st.1 + st.2

/-- Ideal (untruncated) chunk-flush state scaled by `A^t`:
    `idealFlushScaled A M0 γ U t = A^t * S_ideal(t)` where `S_ideal(0) = A * M0` and
    `A * S_ideal(t + 1) = γ t * S_ideal(t) + A * U t`. -/
def idealFlushScaled (A : Int) (M0 : Int) (γ U : Nat → Int) : Nat → Int
  | 0 => A * M0
  | t + 1 => γ t * idealFlushScaled A M0 γ U t + A ^ (t + 1) * U t

/-- Undecayed unit-feedback error recurrence `e(t + 1) = 1 * e(t) + c` starting from `0`. -/
def undecayedErrorSeq (c : Int) : Nat → Int
  | 0 => 0
  | t + 1 => undecayedErrorSeq c t + c

/-- Decayed error recurrence scaled by `A^t`: `e_scaled(t + 1) = γ t * e_scaled(t) + A^(t + 1) * c`
    (exact integer scaling of `e(t + 1) = (γ t / A) * e(t) + c`). -/
def decayedErrorScaled (A : Int) (γ : Nat → Int) (c : Int) : Nat → Int
  | 0 => 0
  | t + 1 => γ t * decayedErrorScaled A γ c t + A ^ (t + 1) * c

private theorem int_natAbs_pow_nat (A : Nat) : ∀ t : Nat, ((A : Int) ^ t).natAbs = A ^ t
  | 0 => rfl
  | t + 1 => by
    rw [Int.pow_succ, Int.natAbs_mul, int_natAbs_pow_nat A t, Int.natAbs_natCast, Nat.pow_succ]

private theorem chunkFlushDecayed_err_step (A : Int) (trunc : Int → Int) (M0 : Int) (γ U : Nat → Int) (t : Nat) :
    let st := chunkFlushDecayedState A trunc M0 γ U t
    let st1 := chunkFlushDecayedState A trunc M0 γ U (t + 1)
    let err := A ^ t * repState A st - idealFlushScaled A M0 γ U t
    let err1 := A ^ (t + 1) * repState A st1 - idealFlushScaled A M0 γ U (t + 1)
    let δ := A * trunc (γ t * st.2) - γ t * st.2
    err1 = γ t * err + A ^ t * δ := by
  dsimp only [chunkFlushDecayedState, repState, idealFlushScaled]
  have hpow : A ^ (t + 1) = A ^ t * A := Int.pow_succ A t
  rw [hpow]
  grind

private theorem undecayedErrorSeq_eq (c : Int) : ∀ t : Nat, undecayedErrorSeq c t = (t : Int) * c
  | 0 => by simp [undecayedErrorSeq]
  | t + 1 => by
    simp only [undecayedErrorSeq, undecayedErrorSeq_eq c t, Int.natCast_add, Int.natCast_one]
    grind

private theorem chunkFlushUndecayed_reset_linear (A : Nat) (hA : 0 < A) (u : Int) (hu0 : 0 < u) :
    ∀ t : Nat, (t : Int) * u < (A : Int) →
      chunkFlushUndecayedState (A : Int) (fun x => x / (A : Int)) 0 (fun _ => 0) (fun _ => u) t =
        (0, (t : Int) * u)
  | 0, _ => by simp [chunkFlushUndecayedState]
  | t + 1, hlt => by
    have hlt_prev : (t : Int) * u < (A : Int) := by
      have hsucc : ((t + 1 : Nat) : Int) * u = (t : Int) * u + u := by
        rw [Int.natCast_add, Int.natCast_one]; grind
      omega
    have ih := chunkFlushUndecayed_reset_linear A hA u hu0 t hlt_prev
    simp only [chunkFlushUndecayedState]
    rw [ih]
    dsimp only
    have hraw : 0 * (0 : Int) + u + (t : Int) * u = ((t + 1 : Nat) : Int) * u := by
      rw [Int.natCast_add, Int.natCast_one]; grind
    rw [hraw]
    have hnonneg : (0 : Int) ≤ ((t + 1 : Nat) : Int) * u :=
      Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
    have hdiv : (((t + 1 : Nat) : Int) * u) / (A : Int) = 0 :=
      Int.ediv_eq_zero_of_lt hnonneg hlt
    rw [hdiv]
    simp

/-- **Fix 4C — Fixed-Point `ChunkBuf` Truncation Drift Bound (`chunkBuf_fixedpoint_drift_bound`)**:
    Over exact fixed-point integer arithmetic at scale `A > 0` (`A = 2^{f_a}`), suppose `Γ < A`
    (strict contraction `|Γ_{W-1}| ≤ Γ / A < 1`), `∀ t, |γ t| ≤ Γ`, and `trunc : Int → Int` has
    per-step truncation error `∀ x, |A * trunc x - x| ≤ E`:
    1. **Uniform geometric bound for Decayed EF (`chunkFlushDecayedState`) across ALL steps `t : Nat`**:
       for every `t : Nat`, the scaled discrepancy `err_t = A^t · S_rep(t) - S_ideal_scaled(t)` satisfies
       `(A - Γ) · |err_t| ≤ A^t · E` (i.e., `|S_rep(t) - S_ideal(t)| ≤ E / (A - Γ)` uniformly for all `t`,
       independent of `t`!).
    2. **Exact zero drift for Decayed EF vs. linear growth for Undecayed EF at reset (`γ = 0`)**:
       under floor truncation `· / A` with constant sub-ULP input `0 < u < A`, for every `t ≥ 1` with
       `t * u < A`, Decayed EF tracks `S_ideal(t) = u` with `0` error while Undecayed EF (`1 * r_prev`)
       accumulates `repState - u = (t - 1) * u` linearly!
    3. **Unbounded-horizon separation (`1 * R_prev` vs. `|γ_t / A| ≤ Γ / A < 1`)**:
       for any positive per-step bias `c > 0`, undecayed feedback `undecayedErrorSeq c t = t * c` exceeds
       **every** finite bound `B : Nat`, whereas decayed feedback satisfies `(A - Γ) · |decayedErrorScaled| ≤ A^(t + 1) · c`
       (i.e., `≤ A · c / (A - Γ)`) uniformly for all `t : Nat`! -/
theorem chunkBuf_fixedpoint_drift_bound
    (A Γ E : Nat) (hΓ : Γ < A)
    (trunc : Int → Int) (htrunc : ∀ x : Int, ((A : Int) * trunc x - x).natAbs ≤ E)
    (M0 : Int) (γ U : Nat → Int) (hγ : ∀ t : Nat, (γ t).natAbs ≤ Γ) :
    (∀ t : Nat,
      let st := chunkFlushDecayedState (A : Int) trunc M0 γ U t
      (A - Γ) * ((A : Int) ^ t * repState (A : Int) st - idealFlushScaled (A : Int) M0 γ U t).natAbs ≤
        A ^ t * E) ∧
    (∀ (u : Int), 0 < u → ∀ t : Nat, 1 ≤ t → (t : Int) * u < (A : Int) →
      repState (A : Int) (chunkFlushDecayedState (A : Int) (fun x => x / (A : Int)) 0 (fun _ => 0) (fun _ => u) t) = u ∧
      repState (A : Int) (chunkFlushUndecayedState (A : Int) (fun x => x / (A : Int)) 0 (fun _ => 0) (fun _ => u) t) - u =
        ((t - 1 : Nat) : Int) * u) ∧
    (∀ (c : Int), 0 < c →
      (∀ B : Nat, ∃ t : Nat, (B : Int) < undecayedErrorSeq c t) ∧
      (∀ t : Nat, (A - Γ) * (decayedErrorScaled (A : Int) γ c t).natAbs ≤ A ^ (t + 1) * c.natAbs)) := by
  have hA_pos : 0 < A := by omega
  have hsum_AG : Γ + (A - Γ) = A := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro t
    induction t with
    | zero =>
      simp [chunkFlushDecayedState, repState, idealFlushScaled]
    | succ t ih =>
      dsimp only at ih ⊢
      have hstep := chunkFlushDecayed_err_step (A : Int) trunc M0 γ U t
      dsimp only at hstep
      rw [hstep]
      let st := chunkFlushDecayedState (A : Int) trunc M0 γ U t
      let err := (A : Int) ^ t * repState (A : Int) st - idealFlushScaled (A : Int) M0 γ U t
      let δ := (A : Int) * trunc (γ t * st.2) - γ t * st.2
      have htri : (γ t * err + (A : Int) ^ t * δ).natAbs ≤
          (γ t).natAbs * err.natAbs + A ^ t * δ.natAbs := by
        have h1 := Int.natAbs_add_le (γ t * err) ((A : Int) ^ t * δ)
        rw [Int.natAbs_mul, Int.natAbs_mul, int_natAbs_pow_nat] at h1
        exact h1
      have hterm1 : (γ t).natAbs * err.natAbs ≤ Γ * err.natAbs :=
        Nat.mul_le_mul_right err.natAbs (hγ t)
      have hterm2 : A ^ t * δ.natAbs ≤ A ^ t * E :=
        Nat.mul_le_mul_left (A ^ t) (htrunc (γ t * st.2))
      have hcomb : (γ t * err + (A : Int) ^ t * δ).natAbs ≤ Γ * err.natAbs + A ^ t * E := by
        omega
      calc
        (A - Γ) * (γ t * err + (A : Int) ^ t * δ).natAbs
          ≤ (A - Γ) * (Γ * err.natAbs + A ^ t * E) := Nat.mul_le_mul_left (A - Γ) hcomb
        _ = Γ * ((A - Γ) * err.natAbs) + (A - Γ) * (A ^ t * E) := by
            rw [Nat.mul_add, ← Nat.mul_assoc (A - Γ) Γ, Nat.mul_comm (A - Γ) Γ, Nat.mul_assoc]
        _ ≤ Γ * (A ^ t * E) + (A - Γ) * (A ^ t * E) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left Γ ih) _
        _ = (Γ + (A - Γ)) * (A ^ t * E) := (Nat.add_mul Γ (A - Γ) _).symm
        _ = A ^ (t + 1) * E := by
            rw [hsum_AG, ← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm A (A ^ t)]
  · intro u hu t ht1 hlt
    have hdec_eq : repState (A : Int)
        (chunkFlushDecayedState (A : Int) (fun x => x / (A : Int)) 0 (fun _ => 0) (fun _ => u) t) = u := by
      cases t with
      | zero => omega
      | succ k =>
        simp only [chunkFlushDecayedState, repState]
        have h0div : (0 : Int) / (A : Int) = 0 := Int.zero_ediv _
        have hzero : 0 * (chunkFlushDecayedState (A : Int) (fun x => x / (A : Int)) 0 (fun _ => 0) (fun _ => u) k).2 = 0 :=
          Int.zero_mul _
        rw [hzero, h0div]
        grind
    have hund := chunkFlushUndecayed_reset_linear A hA_pos u hu t hlt
    refine ⟨hdec_eq, ?_⟩
    rw [hund]
    simp only [repState, Int.mul_zero, Int.zero_add]
    have ht_eq : (t : Int) = ((t - 1 : Nat) : Int) + 1 := by omega
    rw [ht_eq]
    grind
  · intro c hc
    refine ⟨?_, ?_⟩
    · intro B
      refine ⟨B + 1, ?_⟩
      rw [undecayedErrorSeq_eq]
      have hge : ((B + 1 : Nat) : Int) * 1 ≤ ((B + 1 : Nat) : Int) * c :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
      omega
    · intro t
      induction t with
      | zero => simp [decayedErrorScaled]
      | succ t ih =>
        simp only [decayedErrorScaled]
        have htri : (γ t * decayedErrorScaled (A : Int) γ c t + (A : Int) ^ (t + 1) * c).natAbs ≤
            Γ * (decayedErrorScaled (A : Int) γ c t).natAbs + A ^ (t + 1) * c.natAbs := by
          have h1 := Int.natAbs_add_le (γ t * decayedErrorScaled (A : Int) γ c t) ((A : Int) ^ (t + 1) * c)
          rw [Int.natAbs_mul, Int.natAbs_mul, int_natAbs_pow_nat] at h1
          have h2 := Nat.mul_le_mul_right (decayedErrorScaled (A : Int) γ c t).natAbs (hγ t)
          omega
        calc
          (A - Γ) * (γ t * decayedErrorScaled (A : Int) γ c t + (A : Int) ^ (t + 1) * c).natAbs
            ≤ (A - Γ) * (Γ * (decayedErrorScaled (A : Int) γ c t).natAbs + A ^ (t + 1) * c.natAbs) :=
              Nat.mul_le_mul_left (A - Γ) htri
          _ = Γ * ((A - Γ) * (decayedErrorScaled (A : Int) γ c t).natAbs) + (A - Γ) * (A ^ (t + 1) * c.natAbs) := by
              rw [Nat.mul_add, ← Nat.mul_assoc (A - Γ) Γ, Nat.mul_comm (A - Γ) Γ, Nat.mul_assoc]
          _ ≤ Γ * (A ^ (t + 1) * c.natAbs) + (A - Γ) * (A ^ (t + 1) * c.natAbs) :=
              Nat.add_le_add_right (Nat.mul_le_mul_left Γ ih) _
          _ = (Γ + (A - Γ)) * (A ^ (t + 1) * c.natAbs) := (Nat.add_mul Γ (A - Γ) _).symm
          _ = A ^ (t + 1 + 1) * c.natAbs := by
              rw [hsum_AG, ← Nat.mul_assoc, Nat.mul_comm A (A ^ (t + 1)), ← Nat.pow_succ]

end ChunkBufFixedPointDrift

/-! ## 5. Kernel Axiom Verification (`#guard_msgs in #print axioms`) -/

/-- info: 'Hfhss.Dec5Cryptanalysis.trap2b_high_deg_backsub_leaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trap2b_high_deg_backsub_leaks

/-- info: 'Hfhss.Dec5Cryptanalysis.trap2b_top_coeffs_leaked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trap2b_top_coeffs_leaked

/-- info: 'Hfhss.Dec5Cryptanalysis.trap2b_full_secret_leaked_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trap2b_full_secret_leaked_of_gt

/-- info: 'Hfhss.Dec5Cryptanalysis.full_degree_mask_bijection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms full_degree_mask_bijection

/-- info: 'Hfhss.Dec5Cryptanalysis.mersenne_wrap_bit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mersenne_wrap_bit_eq

/-- info: 'Hfhss.Dec5Cryptanalysis.mersenne_wrap_boundary_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mersenne_wrap_boundary_sharp

/-- info: 'Hfhss.Dec5Cryptanalysis.nomai_alg8_zero_corrupts_to_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nomai_alg8_zero_corrupts_to_neg_one

/-- info: 'Hfhss.Dec5Cryptanalysis.unsigned_shift_trunc_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unsigned_shift_trunc_exact

/--
info: 'Hfhss.Dec5Cryptanalysis.scrape_separate_secret_mismatch_attack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scrape_separate_secret_mismatch_attack

/-- info: 'Hfhss.Dec5Cryptanalysis.mu_quotient_scrape_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mu_quotient_scrape_sound

/-- info: 'Hfhss.Dec5Cryptanalysis.mu_quotient_scrape_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mu_quotient_scrape_iff

/-- info: 'Hfhss.Dec5Cryptanalysis.mu_quotient_share_check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mu_quotient_share_check_sound

/-- info: 'Hfhss.Dec5Cryptanalysis.chunkBuf_matches_step_gdn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chunkBuf_matches_step_gdn

/-- info: 'Hfhss.Dec5Cryptanalysis.chunkBuf_fixedpoint_drift_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chunkBuf_fixedpoint_drift_bound

/--
info: 'Hfhss.Dec5Cryptanalysis.factored_reciprocal_impossible_at_zero_gate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms factored_reciprocal_impossible_at_zero_gate

/-- info: 'Hfhss.Dec5Cryptanalysis.undecayed_vs_decayed_error_feedback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms undecayed_vs_decayed_error_feedback

end Hfhss.Dec5Cryptanalysis
