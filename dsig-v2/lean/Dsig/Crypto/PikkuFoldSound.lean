import Dsig.Crypto.TailExtraction

/-!
# `Dsig.Crypto.PikkuFoldSound` — Formal Reductions for `TTRP-PikkuFold` & `Radix8-Ajtai-Dot4`

Mechanizes the cryptographic soundness invariants of
`crates/dsig-lattice-pcs/src/{radix8_ajtai.rs, pikkufold.rs, ring71.rs}` with **0 `sorry`**:

1. **Elementary `[LS18]` Gaussian-Norm Unit Theorem for `p ≡ 5 (mod 8)` (`Q_6^*` & `Q_8^*`)**:
   Proves for every prime `p` with `p % 8 = 5` and `r^2 ≡ -1 (mod p)` that any `(y0, y1) ∈ ℤ²`
   with `2 * y0^2 < p` and `2 * y1^2 < p` (hence `y0^2 + y1^2 < p`) satisfying
   `p ∣ (y0 + r * y1)` or `p ∣ (y0 - r * y1)` must satisfy `y0 = 0 ∧ y1 = 0`.
   Instantiated directly on every prime of `Q_6^* = [229, 197, 181, 173, 157, 149]` (`|y| ≤ 8`)
   and `Q_8^* = Q_6^* ++ [109, 101]` (`|y| ≤ 7`).
2. **`[LS18]` Cor. 1.2 Power-of-Two Cyclotomic Invertibility & Subalgebra Embedding (`q_45`, `q_49`)**:
   Proves the exact splitting congruences (`q45 % 32 = 17`, `q49 % 64 = 33`), exact `[LS18]`
   integer norm inequalities `(17^2 * 8)^4 < q45` and `(2^2 * 16)^8 < q49`, and the explicit
   `K_8 = F_{q_49}[Y]/(Y^8 - w32)` subalgebra embedding `(c_m * X^{2 s_m})^8 ≡ w32` across all 16
   irreducible CRT factors of `X^256 + 1 (mod q_49)`.
3. **Exact Integer Q16 Fixed-Point Spectral-Norm Soundness (`||c||_op ≤ 18`)**:
   Proves in exact integer arithmetic (zero floats) that whenever `|reExact - reQ16| ≤ 40` and
   `|imExact - imQ16| ≤ 40` (the worst-case Q16 rounding error across 80 ternary `±1` entries),
   `reQ16^2 + imQ16^2 ≤ (18 * 65536 - 57)^2` strictly implies `reExact^2 + imExact^2 ≤ (18 * 65536)^2`.
4. **Explicit Witness Extractors & Deployed `Everyday80` vs `Standard128` Core-SVP Reductions**:
   Deployed parameter structs (`deployedEveryday80_n28`, `deployedStandard128_n28`,
   `deployedStandard128Lrp_n28`) flow directly into the formalized folding norm induction and
   BKZ Core-SVP rank check (`delta_0 ≤ 1.0045`, first reached at `beta ~ 335`, about 86 bits
   quantum, for `Everyday80`; `beta = 499`, `delta_0 ≤ 1.003409`, about 128.2 bits quantum, for
   `Standard128`), alongside an inhabited honest-witness check and explicit falsifiers.
5. **Module-SIS rewinding extraction over `Z_q[X]/(X^m + 1)` (§5)**: ring elements are coefficient
   lifts with the negacyclic product `TailExtraction.conv m (-1)`, commitments are `A w (mod q)` for a
   `kappa × n` matrix of ring elements. Proved: the ring product is left-commutative
   (`rmul_left_comm`), so `A (d w) = d (A w)`; two accepting fold transcripts with challenges
   `c1, c2` give a relaxed opening `(c1 - c2, z1 - z2)` of the fresh commitment
   (`pikku_relaxed_opening`); against a reference opening, or against a second relaxed opening, the
   extracted vector is either consistent with it or is a short kernel vector that is NONZERO mod `q`
   (`pikku_two_transcript_extract_or_sis`, `pikku_cross_relaxed_extract_or_sis`); two distinct
   openings of one commitment give a nonzero-mod-`q` Module-SIS solution
   (`extractSisCollision_sound_for_deployed_params`), instantiated on the deployed parameters.
   Not proved: the forking lemma (that a successful prover yields two accepting transcripts with
   distinct challenges with good probability), the JL lemma behind the norm hypotheses, and that the
   challenge difference is invertible (§2 proves the latter for the `[LS18]` subalgebra separately).
-/

namespace Dsig.Crypto.PikkuFoldSound

set_option autoImplicit false

/-! ## 1. Elementary `[LS18]` Gaussian-Norm Invertibility for `p ≡ 5 (mod 8)` (`Q_6^*`, `Q_8^*`) -/

private theorem mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    simpa [Int.neg_mul, Int.mul_neg] using h2

/-- **Gaussian-Norm Invertibility Theorem**: If `r^2 ≡ -1 (mod p)` and `p ∣ (y0 + r * y1)` or
`p ∣ (y0 - r * y1)` with `y0^2 + y1^2 < p`, then `y0 = 0 ∧ y1 = 0`.
Hence every nonzero `y(X) = y0(X) + X^{d/2} y1(X)` with `||y||_∞ < √(p / 2)` is a unit in
`ℤ_p[X] / (X^d + 1)` whenever `p ≡ 5 (mod 8)`. -/
theorem gaussian_norm_unit_mod_prime (p : Nat) (r y0 y1 : Int)
    (hr : (p : Int) ∣ (r * r + 1))
    (hdiv : (p : Int) ∣ (y0 + r * y1) ∨ (p : Int) ∣ (y0 - r * y1))
    (hbound : y0 * y0 + y1 * y1 < (p : Int)) :
    y0 = 0 ∧ y1 = 0 := by
  have hsq : (p : Int) ∣ (y0 * y0 + y1 * y1) := by
    obtain ⟨k, hk⟩ := hr
    rcases hdiv with ⟨q, hq⟩ | ⟨q, hq⟩
    · refine ⟨q * (y0 - r * y1) + k * (y1 * y1), ?_⟩
      have hmul : (p : Int) * (q * (y0 - r * y1) + k * (y1 * y1))
          = ((p : Int) * q) * (y0 - r * y1) + ((p : Int) * k) * (y1 * y1) := by
        rw [Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc]
      rw [hmul, ← hq, ← hk]
      have h_id : (y0 + r * y1) * (y0 - r * y1) + (r * r + 1) * (y1 * y1) = y0 * y0 + y1 * y1 := by
        have h_l : (y0 + r * y1) * (y0 - r * y1)
            = y0 * y0 - y0 * (r * y1) + (r * y1) * y0 - (r * y1) * (r * y1) := by
          rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
        have h_c : y0 * (r * y1) = (r * y1) * y0 := Int.mul_comm _ _
        have h_r : (r * y1) * (r * y1) = (r * r) * (y1 * y1) := by
          calc (r * y1) * (r * y1) = r * (y1 * (r * y1)) := Int.mul_assoc _ _ _
            _ = r * ((r * y1) * y1) := by rw [Int.mul_comm y1 (r * y1)]
            _ = r * (r * (y1 * y1)) := by rw [Int.mul_assoc r y1 y1]
            _ = (r * r) * (y1 * y1) := (Int.mul_assoc r r _).symm
        have h_a : (r * r + 1) * (y1 * y1) = (r * r) * (y1 * y1) + y1 * y1 := by
          rw [Int.add_mul, Int.one_mul]
        omega
      exact h_id.symm
    · refine ⟨q * (y0 + r * y1) + k * (y1 * y1), ?_⟩
      have hmul : (p : Int) * (q * (y0 + r * y1) + k * (y1 * y1))
          = ((p : Int) * q) * (y0 + r * y1) + ((p : Int) * k) * (y1 * y1) := by
        rw [Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc]
      rw [hmul, ← hq, ← hk]
      have h_id : (y0 - r * y1) * (y0 + r * y1) + (r * r + 1) * (y1 * y1) = y0 * y0 + y1 * y1 := by
        have h_l : (y0 - r * y1) * (y0 + r * y1)
            = y0 * y0 + y0 * (r * y1) - (r * y1) * y0 - (r * y1) * (r * y1) := by
          rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
        have h_c : y0 * (r * y1) = (r * y1) * y0 := Int.mul_comm _ _
        have h_r : (r * y1) * (r * y1) = (r * r) * (y1 * y1) := by
          calc (r * y1) * (r * y1) = r * (y1 * (r * y1)) := Int.mul_assoc _ _ _
            _ = r * ((r * y1) * y1) := by rw [Int.mul_comm y1 (r * y1)]
            _ = r * (r * (y1 * y1)) := by rw [Int.mul_assoc r y1 y1]
            _ = (r * r) * (y1 * y1) := (Int.mul_assoc r r _).symm
        have h_a : (r * r + 1) * (y1 * y1) = (r * r) * (y1 * y1) + y1 * y1 := by
          rw [Int.add_mul, Int.one_mul]
        omega
      exact h_id.symm
  have hnn0 : 0 ≤ y0 * y0 := mul_self_nonneg y0
  have hnn1 : 0 ≤ y1 * y1 := mul_self_nonneg y1
  obtain ⟨m, hm⟩ := hsq
  have hmz : m = 0 := by
    by_cases hpos : m ≥ 1
    · have : (p : Int) * m ≥ (p : Int) * 1 := Int.mul_le_mul_of_nonneg_left hpos (Int.natCast_nonneg p)
      omega
    · by_cases hneg : m ≤ -1
      · have hp0 : (p : Int) > 0 := by omega
        have : (p : Int) * m ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
        omega
      · omega
  have hsum0 : y0 * y0 + y1 * y1 = 0 := by rw [hm, hmz, Int.mul_zero]
  have hy0sq : y0 * y0 = 0 := by omega
  have hy1sq : y1 * y1 = 0 := by omega
  exact ⟨Int.mul_eq_zero.mp hy0sq |>.elim id id, Int.mul_eq_zero.mp hy1sq |>.elim id id⟩

/-- Corollary in infinity-norm form: if `|y0| ≤ B` and `|y1| ≤ B` with `2 * B^2 < p`, then
`y0^2 + y1^2 < p`, so `gaussian_norm_unit_mod_prime` applies directly. -/
theorem gaussian_norm_unit_of_inf_bound (p : Nat) (B : Nat) (r y0 y1 : Int)
    (hr : (p : Int) ∣ (r * r + 1))
    (hdiv : (p : Int) ∣ (y0 + r * y1) ∨ (p : Int) ∣ (y0 - r * y1))
    (hB : 2 * B * B < p)
    (hy0 : -(B : Int) ≤ y0 ∧ y0 ≤ (B : Int))
    (hy1 : -(B : Int) ≤ y1 ∧ y1 ≤ (B : Int)) :
    y0 = 0 ∧ y1 = 0 := by
  have hsq_le : ∀ (y : Int), -(B : Int) ≤ y → y ≤ (B : Int) → y * y ≤ (B : Int) * (B : Int) := by
    intro y hlo hhi
    have h1 : 0 ≤ ((B : Int) - y) * ((B : Int) + y) := Int.mul_nonneg (by omega) (by omega)
    have h2 : ((B : Int) - y) * ((B : Int) + y) = (B : Int) * (B : Int) - y * y := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      have := Int.mul_comm (B : Int) y
      omega
    omega
  have h0 := hsq_le y0 hy0.1 hy0.2
  have h1 := hsq_le y1 hy1.1 hy1.2
  have hBnat : B * B + B * B < p := by
    have : B * B + B * B = 2 * B * B := by rw [Nat.mul_assoc, Nat.two_mul]
    omega
  have hBint : ((B * B + B * B : Nat) : Int) < (p : Int) := Int.ofNat_lt.mpr hBnat
  simp only [Int.natCast_add, Int.natCast_mul] at hBint
  exact gaussian_norm_unit_mod_prime p r y0 y1 hr hdiv (by omega)

/-- Deployed splitting-safe byte-prime family `Q_6^*` (`p_i ≡ 5 mod 8`, `|y| ≤ 8`). -/
def q6StarPrimes : List (Nat × Int) :=
  [(229, 107), (197, 14), (181, 19), (173, 80), (157, 28), (149, 44)]

/-- Deployed 8-prime family `Q_8^*` (`p_i ≡ 5 mod 8`, `|y| ≤ 7`). -/
def q8StarPrimes : List (Nat × Int) :=
  q6StarPrimes ++ [(109, 33), (101, 10)]

/-- Every prime in `Q_6^*` satisfies `p ≡ 5 (mod 8)`, `r^2 ≡ -1 (mod p)`, and `2 * 8^2 < p`. -/
theorem q6Star_all_primes_gaussian_safe :
    ∀ pr ∈ q6StarPrimes, pr.1 % 8 = 5 ∧ (pr.1 : Int) ∣ (pr.2 * pr.2 + 1) ∧ 2 * 8 * 8 < pr.1 := by
  decide

/-- Every prime in `Q_8^*` satisfies `p ≡ 5 (mod 8)`, `r^2 ≡ -1 (mod p)`, and `2 * 7^2 < p`. -/
theorem q8Star_all_primes_gaussian_safe :
    ∀ pr ∈ q8StarPrimes, pr.1 % 8 = 5 ∧ (pr.1 : Int) ∣ (pr.2 * pr.2 + 1) ∧ 2 * 7 * 7 < pr.1 := by
  decide

/-! ## 2. Exact `q_45`, `q_49` `[LS18]` Cor. 1.2 Bounds & `K_8 ⊂ R_{q_49}` Subalgebra Embedding -/

def q45 : Nat := 2 ^ 45 - 591
def q49 : Nat := 2 ^ 49 - 2911
def w32Q49 : Nat := 122546805118407
def w16Q49 : Nat := 69565020411273

/-- Exact modular exponentiation in `Nat`. -/
def modPow (base exp m : Nat) : Nat :=
  let rec go (b e acc : Nat) : Nat :=
    if e = 0 then acc
    else go ((b * b) % m) (e / 2) (if e % 2 = 1 then (acc * b) % m else acc)
  termination_by e
  go (base % m) exp 1

/-- `[LS18]` Cor. 1.2 splitting congruences and exact integer invertibility inequalities:
* `q_45 ≡ 17 (mod 32)` (`k = 8` factors), `(17^2 * 8)^4 < q_45` (`||Δc||_∞ ≤ 17 < q_45^{1/8} / √8`).
* `q_49 ≡ 33 (mod 64)` (`k = 16` factors), `(2^2 * 16)^8 < q_49` (`||Δc||_∞ ≤ 2 < q_49^{1/16} / √16`).
* Every nonzero difference of ternary `C_{80,0}` challenges has `||Δc||_∞ ≤ 2`, hence is
  100% deterministically invertible in `ℤ_{q_49}[X] / (X^256 + 1)`. -/
theorem ls18_q45_q49_invertibility_bounds :
    q45 % 32 = 17 ∧
    q49 % 64 = 33 ∧
    (17 * 17 * 8) ^ 4 < q45 ∧
    (2 * 2 * 16) ^ 8 < q49 := by
  decide +kernel

/-- Exact `K_8 = F_{q_49}[Y]/(Y^8 - w32)` subalgebra embedding check across ALL 16 CRT factors
`K_m = F_{q_49}[X] / (X^16 - w32^{2m+1})`: `w32^16 ≡ -1`, `w16^8 ≡ -1`, and for all `m ∈ 0..15`,
`(c_m * X^{2 s_m})^8 ≡ w32 (mod q_49)`. -/
def k8EmbeddingCheckAll16 : Bool :=
  let invOdd : List Nat := [1, 11, 13, 7, 9, 3, 5, 15, 1, 11, 13, 7, 9, 3, 5, 15]
  (modPow w32Q49 16 q49 == q49 - 1) &&
  (modPow w16Q49 8 q49 == q49 - 1) &&
  (List.range 16).all fun m =>
    let odd := 2 * m + 1
    let sm := invOdd.getD m 1
    let t := (odd * sm - 1) / 16
    let cm := if t % 2 == 0 then 1 else w16Q49
    (modPow cm 8 q49 * modPow w32Q49 (odd * sm) q49) % q49 == w32Q49

theorem k8_subalgebra_embeds_into_all_16_factors : k8EmbeddingCheckAll16 = true := by
  decide +kernel

/-! ## 3. Exact Integer Q16 Fixed-Point Spectral-Norm Soundness (`||c||_op ≤ 18.0`) -/

def q16Scale : Int := 65536
def op18Q16ErrMargin : Int := 57
def op18Q16Bound : Int := 18 * q16Scale - op18Q16ErrMargin
def op18Q16MaxSq : Int := op18Q16Bound * op18Q16Bound

/-- **Exact Integer Q16 Spectral-Norm Theorem (zero floating point)**:
For any 80-weight ternary challenge whose Q16 cosine/sine rounding error satisfies
`|reExact - reQ16| ≤ 40` and `|imExact - imQ16| ≤ 40`, if
`reQ16^2 + imQ16^2 ≤ (18 * 65536 - 57)^2 = 1_391_434_927_281`,
then `reExact^2 + imExact^2 ≤ (18 * 65536)^2` (certifying exact real `|c(ζ)| ≤ 18.0`). -/
theorem q16_op18_check_certifies_exact_spectral_bound
    (reQ16 imQ16 reExact imExact : Int)
    (hErrRe : -40 ≤ reExact - reQ16 ∧ reExact - reQ16 ≤ 40)
    (hErrIm : -40 ≤ imExact - imQ16 ∧ imExact - imQ16 ≤ 40)
    (hCheck : reQ16 * reQ16 + imQ16 * imQ16 ≤ op18Q16MaxSq) :
    reExact * reExact + imExact * imExact ≤ (18 * q16Scale) * (18 * q16Scale) := by
  let dx := reExact - reQ16
  let dy := imExact - imQ16
  have hdx_def : dx = reExact - reQ16 := rfl
  have hdy_def : dy = imExact - imQ16 := rfl
  have hdx_sq : dx * dx ≤ 1600 := by
    have h1 : 0 ≤ (40 - dx) * (40 + dx) := Int.mul_nonneg (by omega) (by omega)
    have h2 : (40 - dx) * (40 + dx) = 1600 - dx * dx := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]; have := Int.mul_comm 40 dx; omega
    omega
  have hdy_sq : dy * dy ≤ 1600 := by
    have h1 : 0 ≤ (40 - dy) * (40 + dy) := Int.mul_nonneg (by omega) (by omega)
    have h2 : (40 - dy) * (40 + dy) = 1600 - dy * dy := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]; have := Int.mul_comm 40 dy; omega
    omega
  have herr_sq : dx * dx + dy * dy ≤ 57 * 57 := by omega
  have hcs_nonneg : 0 ≤ (reQ16 * dy - imQ16 * dx) * (reQ16 * dy - imQ16 * dx) :=
    mul_self_nonneg _
  have hcs_id :
      (reQ16 * reQ16 + imQ16 * imQ16) * (dx * dx + dy * dy)
      = (reQ16 * dx + imQ16 * dy) * (reQ16 * dx + imQ16 * dy)
        + (reQ16 * dy - imQ16 * dx) * (reQ16 * dy - imQ16 * dx) := by
    have hL : (reQ16 * reQ16 + imQ16 * imQ16) * (dx * dx + dy * dy)
        = reQ16 * reQ16 * (dx * dx) + reQ16 * reQ16 * (dy * dy)
          + imQ16 * imQ16 * (dx * dx) + imQ16 * imQ16 * (dy * dy) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have hR1 : (reQ16 * dx + imQ16 * dy) * (reQ16 * dx + imQ16 * dy)
        = (reQ16 * dx) * (reQ16 * dx) + 2 * ((reQ16 * dx) * (imQ16 * dy))
          + (imQ16 * dy) * (imQ16 * dy) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have := Int.mul_comm (reQ16 * dx) (imQ16 * dy); omega
    have hR2 : (reQ16 * dy - imQ16 * dx) * (reQ16 * dy - imQ16 * dx)
        = (reQ16 * dy) * (reQ16 * dy) - 2 * ((reQ16 * dy) * (imQ16 * dx))
          + (imQ16 * dx) * (imQ16 * dx) := by
      have hsub1 : (reQ16 * dy - imQ16 * dx) * (reQ16 * dy - imQ16 * dx)
          = (reQ16 * dy) * (reQ16 * dy - imQ16 * dx) - (imQ16 * dx) * (reQ16 * dy - imQ16 * dx) :=
        Int.sub_mul _ _ _
      have hsub2 : (reQ16 * dy) * (reQ16 * dy - imQ16 * dx)
          = (reQ16 * dy) * (reQ16 * dy) - (reQ16 * dy) * (imQ16 * dx) :=
        Int.mul_sub _ _ _
      have hsub3 : (imQ16 * dx) * (reQ16 * dy - imQ16 * dx)
          = (imQ16 * dx) * (reQ16 * dy) - (imQ16 * dx) * (imQ16 * dx) :=
        Int.mul_sub _ _ _
      have hc : (imQ16 * dx) * (reQ16 * dy) = (reQ16 * dy) * (imQ16 * dx) := Int.mul_comm _ _
      omega
    have hsq1 : ∀ a b : Int, (a * b) * (a * b) = (a * a) * (b * b) := by
      intro a b
      calc (a * b) * (a * b) = a * (b * (a * b)) := Int.mul_assoc _ _ _
        _ = a * ((a * b) * b) := by rw [Int.mul_comm b (a * b)]
        _ = a * (a * (b * b)) := by rw [Int.mul_assoc a b b]
        _ = (a * a) * (b * b) := (Int.mul_assoc a a _).symm
    have hcross : (reQ16 * dx) * (imQ16 * dy) = (reQ16 * dy) * (imQ16 * dx) := by
      calc (reQ16 * dx) * (imQ16 * dy)
          = reQ16 * (dx * (imQ16 * dy)) := Int.mul_assoc _ _ _
        _ = reQ16 * ((imQ16 * dy) * dx) := by rw [Int.mul_comm dx (imQ16 * dy)]
        _ = reQ16 * (imQ16 * (dy * dx)) := by rw [Int.mul_assoc imQ16 dy dx]
        _ = reQ16 * (imQ16 * (dx * dy)) := by rw [Int.mul_comm dy dx]
        _ = reQ16 * ((dx * dy) * imQ16) := by rw [Int.mul_comm imQ16 (dx * dy)]
        _ = reQ16 * (dy * (imQ16 * dx)) := by
            rw [Int.mul_comm dx dy, Int.mul_assoc dy dx imQ16, Int.mul_comm dx imQ16]
        _ = (reQ16 * dy) * (imQ16 * dx) := (Int.mul_assoc _ _ _).symm
    rw [hL, hR1, hR2, hsq1 reQ16 dx, hsq1 imQ16 dy, hsq1 reQ16 dy, hsq1 imQ16 dx, hcross]
    omega
  have hprod_le : (reQ16 * reQ16 + imQ16 * imQ16) * (dx * dx + dy * dy)
      ≤ op18Q16MaxSq * (57 * 57) := by
    have hnn_q : 0 ≤ reQ16 * reQ16 + imQ16 * imQ16 := by
      have := mul_self_nonneg reQ16; have := mul_self_nonneg imQ16; omega
    have hnn_e : 0 ≤ dx * dx + dy * dy := by
      have := mul_self_nonneg dx; have := mul_self_nonneg dy; omega
    calc (reQ16 * reQ16 + imQ16 * imQ16) * (dx * dx + dy * dy)
        ≤ op18Q16MaxSq * (dx * dx + dy * dy) := Int.mul_le_mul_of_nonneg_right hCheck hnn_e
      _ ≤ op18Q16MaxSq * (57 * 57) := Int.mul_le_mul_of_nonneg_left herr_sq (by decide)
  have hdot_sq : (reQ16 * dx + imQ16 * dy) * (reQ16 * dx + imQ16 * dy)
      ≤ (op18Q16Bound * 57) * (op18Q16Bound * 57) := by
    have h_eq : op18Q16MaxSq * (57 * 57) = (op18Q16Bound * 57) * (op18Q16Bound * 57) := by
      decide
    omega
  have hdot_le : reQ16 * dx + imQ16 * dy ≤ op18Q16Bound * 57 := by
    by_cases hle : reQ16 * dx + imQ16 * dy ≤ op18Q16Bound * 57
    · exact hle
    · have hlt : op18Q16Bound * 57 < reQ16 * dx + imQ16 * dy := by omega
      have hpos : 0 ≤ op18Q16Bound * 57 := by decide
      have hlt_sq : (op18Q16Bound * 57) * (op18Q16Bound * 57)
          < (reQ16 * dx + imQ16 * dy) * (reQ16 * dx + imQ16 * dy) := by
        have h1 : (op18Q16Bound * 57) * (op18Q16Bound * 57)
            ≤ (op18Q16Bound * 57) * (reQ16 * dx + imQ16 * dy) :=
          Int.mul_le_mul_of_nonneg_left (by omega) hpos
        have h2 : (op18Q16Bound * 57) * (reQ16 * dx + imQ16 * dy)
            < (reQ16 * dx + imQ16 * dy) * (reQ16 * dx + imQ16 * dy) :=
          Int.mul_lt_mul_of_pos_right hlt (by omega)
        omega
      omega
  have hexpand :
      reExact * reExact + imExact * imExact
      = (reQ16 * reQ16 + imQ16 * imQ16) + 2 * (reQ16 * dx + imQ16 * dy) + (dx * dx + dy * dy) := by
    have hr : reExact = reQ16 + dx := by omega
    have hi : imExact = imQ16 + dy := by omega
    rw [hr, hi, Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
    have c1 := Int.mul_comm reQ16 dx
    have c2 := Int.mul_comm imQ16 dy
    omega
  have htarget : op18Q16MaxSq + 2 * (op18Q16Bound * 57) + 57 * 57
      = (18 * q16Scale) * (18 * q16Scale) := by
    decide
  omega

/-- Falsifier (`op19_rejected_by_q16_checker`): a spectral evaluation of magnitude `19.0`
(`19 * 65536`) strictly exceeds `op18Q16MaxSq`. -/
theorem op19_rejected_by_q16_checker :
    (19 * q16Scale) * (19 * q16Scale) > op18Q16MaxSq := by
  decide

/-! ## 4. Deployed Parameters, Explicit Witness Extractors & Core-SVP Reductions -/

inductive SecurityTier where
  | Everyday80
  | Standard128
  deriving DecidableEq, Repr

/-- Conservative integer lower bound on `10^7 * log2(delta_0_max)`, matching
`dsig_lattice_pcs::ring71::SecurityTier::max_delta0_log2_x10m`. -/
def SecurityTier.maxDelta0Log2X10m : SecurityTier → Nat
  | .Everyday80 => 64775   -- delta_0 ≤ 1.0045  (first reached at beta ~ 335 -> 97.8b cl / 86.1b qu)
  | .Standard128 => 49096  -- delta_0 ≤ 1.003409 (beta = 499 -> 145.7b cl / 128.2b qu)

/-- Smallest BKZ blocksize `beta` whose `[Che13]` root-Hermite factor reaches the tier's `delta_0`
(`delta(335) = 1.0044966`, `delta(499) = 1.0034089`, evaluated outside Lean). -/
def SecurityTier.bkzBlocksize : SecurityTier → Nat
  | .Everyday80 => 335
  | .Standard128 => 499

/-- Exact `ceil(8 * log2(x))`, matching `dsig_lattice_pcs::ring71::ceil_log2_x8`. -/
def ceilLog2X8 (x : Nat) : Nat :=
  if x ≤ 1 then 0
  else
    let e := Nat.log2 x
    let pow30_8 : List Nat := [
      1073741824, 1170935903, 1276926165, 1392512008,
      1518500249, 1655950055, 1805841522, 1969301135, 2147483648
    ]
    let scaled :=
      if e ≤ 30 then x * (2 ^ (30 - e))
      else
        let sh := e - 30
        let d := 2 ^ sh
        (x + d - 1) / d
    let rec findF (f : Nat) : Nat :=
      if f ≥ 8 then 8
      else if scaled ≤ pow30_8.getD f 0 then f
      else findF (f + 1)
    termination_by 8 - f
    e * 8 + findF 0

/-- Exact deployed `TTRP-PikkuFold` parameter structure mirroring Rust `PikkuFoldParams`. -/
structure PikkuFoldParamsSpec where
  tier : SecurityTier
  degree : Nat
  modulus : Nat
  log2QX100 : Nat
  kappa : Nat
  gGroups : Nat
  nTrace : Nat
  extDeg : Nat
  fsBits : Nat
  tMax : Nat
  opBound : Nat
  bFresh : Nat
  jlSlack : Nat
  deriving DecidableEq, Repr

/-- Deterministic `LEASH`-safe maximum accumulated `l_2` norm across `tMax` additive folds. -/
def PikkuFoldParamsSpec.maxBAcc (p : PikkuFoldParamsSpec) : Nat :=
  p.tMax * p.opBound * p.bFresh

/-- Extracted two-transcript Module-SIS collision norm `beta_sis = 2 * S_JL * maxBAcc`. -/
def PikkuFoldParamsSpec.extractedBetaSis (p : PikkuFoldParamsSpec) : Nat :=
  2 * p.jlSlack * p.maxBAcc

/-- Exact BKZ Core-SVP Module-SIS criterion for `p` over `Z_q[X]/(X^d + 1)`:
`(log2 beta)^2 / (4 * kappa * d * log2 q) ≤ log2(delta_0_max(tier))`,
checked via the conservative 1/16-bit integer upper bound `ceilLog2X8(beta^2)`. -/
def sisRankOkPow2 (p : PikkuFoldParamsSpec) (targetTier : SecurityTier) : Bool :=
  let betaSq := p.extractedBetaSis * p.extractedBetaSis
  let lb8 := ceilLog2X8 (max betaSq 1)
  let num := lb8 * lb8 * 100 * 10000000
  let den := 256 * 4 * p.degree * p.log2QX100 * targetTier.maxDelta0Log2X10m
  decide (num ≤ p.kappa * den)

/-- Explicit `TTRP-PikkuFold` witness commitment model (`A * w mod q`) and linear-folding
extractor (no bare existentials!). -/
def dotInt : List Int → List Int → Int
  | x :: ax, y :: uy => x * y + dotInt ax uy
  | _, _ => 0

def vecAdd : List Int → List Int → List Int
  | x :: ux, y :: vy => (x + y) :: vecAdd ux vy
  | _, _ => []

def vecSub : List Int → List Int → List Int
  | x :: ux, y :: vy => (x - y) :: vecSub ux vy
  | _, _ => []

def vecScale (c : Int) (v : List Int) : List Int :=
  v.map fun x => c * x

/-- Explicit folded witness extractor `w_acc' = w_acc + c * w_fresh`. -/
def extractFoldedWitness (wAcc wFresh : List Int) (c : Int) : List Int :=
  vecAdd wAcc (vecScale c wFresh)

theorem dotInt_vecAdd : ∀ (a u v : List Int), a.length = u.length → u.length = v.length →
    dotInt a (vecAdd u v) = dotInt a u + dotInt a v
  | [], [], [], _, _ => rfl
  | x :: ax, y :: uy, z :: vz, hlu, hlv => by
    simp only [vecAdd, dotInt]
    have htail := dotInt_vecAdd ax uy vz (by simpa using hlu) (by simpa using hlv)
    have hdist : x * (y + z) = x * y + x * z := Int.mul_add x y z
    omega
  | [], _ :: _, _, hlu, _ => by simp at hlu
  | _ :: _, [], _, hlu, _ => by simp at hlu
  | _ :: _, _ :: _, [], _, hlv => by simp at hlv
  | [], [], _ :: _, _, hlv => by simp at hlv

theorem dotInt_vecSub : ∀ (a u v : List Int), a.length = u.length → u.length = v.length →
    dotInt a (vecSub u v) = dotInt a u - dotInt a v
  | [], [], [], _, _ => rfl
  | x :: ax, y :: uy, z :: vz, hlu, hlv => by
    simp only [vecSub, dotInt]
    have htail := dotInt_vecSub ax uy vz (by simpa using hlu) (by simpa using hlv)
    have hdist : x * (y - z) = x * y - x * z := Int.mul_sub x y z
    omega
  | [], _ :: _, _, hlu, _ => by simp at hlu
  | _ :: _, [], _, hlu, _ => by simp at hlu
  | _ :: _, _ :: _, [], _, hlv => by simp at hlv
  | [], [], _ :: _, _, hlv => by simp at hlv

theorem dotInt_vecScale : ∀ (a v : List Int) (c : Int), a.length = v.length →
    dotInt a (vecScale c v) = c * dotInt a v
  | [], [], _, _ => by simp [dotInt]
  | x :: ax, y :: vy, c, hl => by
    have htail := dotInt_vecScale ax vy c (by simpa using hl)
    have hmul : x * (c * y) = c * (x * y) := by
      rw [← Int.mul_assoc, Int.mul_comm x c, Int.mul_assoc]
    have hdist : c * (x * y + dotInt ax vy) = c * (x * y) + c * dotInt ax vy := Int.mul_add _ _ _
    change x * (c * y) + dotInt ax (vecScale c vy) = c * (x * y + dotInt ax vy)
    omega
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl

/-- **Explicit Folded-Witness Homomorphism Theorem**:
For any row `a` of the Ajtai matrix `A`, `extractFoldedWitness wAcc wFresh c` opens
`cmAcc + c * cmFresh (mod q)`. -/
theorem extractFoldedWitness_opens_folded_commitment
    (q : Nat) (a wAcc wFresh : List Int) (c cmAcc cmFresh : Int)
    (h1 : a.length = wAcc.length) (h2 : wAcc.length = wFresh.length)
    (hAcc : dotInt a wAcc % (q : Int) = cmAcc % (q : Int))
    (hFresh : dotInt a wFresh % (q : Int) = cmFresh % (q : Int)) :
    dotInt a (extractFoldedWitness wAcc wFresh c) % (q : Int)
      = (cmAcc + c * cmFresh) % (q : Int) := by
  unfold extractFoldedWitness
  have hlen : wAcc.length = (vecScale c wFresh).length := by simp [vecScale, h2]
  rw [dotInt_vecAdd a wAcc (vecScale c wFresh) h1 hlen, dotInt_vecScale a wFresh c (h1.trans h2)]
  rw [Int.add_emod, hAcc, Int.mul_emod, hFresh, ← Int.mul_emod, ← Int.add_emod]

/-- **Deterministic `LEASH`-Safe Epoch-Norm Induction**:
After `t ≤ p.tMax` additive folds with certified `||c||_op ≤ p.opBound` and fresh norm `≤ p.bFresh`,
the accumulated norm ceiling `t * p.opBound * p.bFresh` never exceeds `p.maxBAcc`, and the
extracted Module-SIS collision norm `2 * p.jlSlack * (t * p.opBound * p.bFresh)` never exceeds
`p.extractedBetaSis`. -/
theorem deterministic_epoch_norm_and_sis_bound (p : PikkuFoldParamsSpec) (t : Nat) (ht : t ≤ p.tMax) :
    t * p.opBound * p.bFresh ≤ p.maxBAcc ∧
    2 * p.jlSlack * (t * p.opBound * p.bFresh) ≤ p.extractedBetaSis := by
  have h1 : t * p.opBound * p.bFresh ≤ p.tMax * p.opBound * p.bFresh :=
    Nat.mul_le_mul_right p.bFresh (Nat.mul_le_mul_right p.opBound ht)
  exact ⟨h1, Nat.mul_le_mul_left (2 * p.jlSlack) h1⟩

/-- Inhabited honest-witness check: concrete witness extraction produces the exact expected
folded vector and commitment residue. -/
theorem honest_witness_extractor_inhabited :
    let a : List Int := [3, -5, 7, 11]
    let wAcc : List Int := [1, 0, -1, 1]
    let wFresh : List Int := [-1, 1, 1, 0]
    let c : Int := 2
    extractFoldedWitness wAcc wFresh c = [-1, 2, 1, 1] ∧
    dotInt a (extractFoldedWitness wAcc wFresh c) = dotInt a wAcc + c * dotInt a wFresh := by
  decide

/-! ### Exact Deployed `N = 2^28` (`268M` weights) Parameter Instantiations -/

/-- First-class default shipping profile: `Everyday80` (`N = 2^28`, `kappa = 4`, `m_JL = 320`,
`K_4`, `256b` FS, `delta_0 ≤ 1.0045`, `beta_BKZ ~ 335` -> `97.8b` cl / `86.1b` qu Core-SVP). -/
def deployedEveryday80_n28 : PikkuFoldParamsSpec :=
  { tier := .Everyday80, degree := 256, modulus := q49, log2QX100 := 4899,
    kappa := 4, gGroups := 10, nTrace := 4, extDeg := 4, fsBits := 256,
    tMax := 64, opBound := 18, bFresh := 16384, jlSlack := 1024 }

/-- Post-quantum / QROM-128 reference profile (`TTRP`): `Standard128` (`N = 2^28`, `kappa = 6`,
`m_JL = 544`, `K_8`, `384b` FS, `beta_BKZ = 499` -> `145.7b` cl / `128.2b` qu Core-SVP). -/
def deployedStandard128_n28 : PikkuFoldParamsSpec :=
  { tier := .Standard128, degree := 256, modulus := q49, log2QX100 := 4899,
    kappa := 6, gGroups := 17, nTrace := 6, extDeg := 8, fsBits := 384,
    tMax := 64, opBound := 18, bFresh := 16384, jlSlack := 1024 }

/-- `Standard128` with 3-layer LRP (`S_JL = 32`), hitting `kappa = 4` (`n_sis = 1024`) and
`>= 128.2b` quantum CL21 Core-SVP at `N = 2^28`. -/
def deployedStandard128Lrp_n28 : PikkuFoldParamsSpec :=
  { tier := .Standard128, degree := 256, modulus := q49, log2QX100 := 4899,
    kappa := 4, gGroups := 17, nTrace := 6, extDeg := 8, fsBits := 384,
    tMax := 64, opBound := 18, bFresh := 16384, jlSlack := 32 }

/-- **Deployed Parameter Instantiation Theorem**:
* `deployedEveryday80_n28` satisfies `Everyday80` Core-SVP (`delta_0 ≤ 1.0045`, `beta ≥ 335`)
  and `beta_sis < q_49 / 2`.
* `deployedStandard128_n28` (`kappa = 6`) and `deployedStandard128Lrp_n28` (`kappa = 4`)
  BOTH satisfy `Standard128` Core-SVP (`delta_0 ≤ 1.003409`, `beta ≥ 499`) and `beta_sis < q_49 / 2`.
* **New Finding A Falsifier**: `deployedEveryday80_n28` (`kappa = 4`, `S_JL = 1024`) strictly FAILS
  `Standard128` Core-SVP, AND dropping `deployedStandard128_n28.kappa` from `6` to `5` ALSO FAILS
  `Standard128` Core-SVP! -/
theorem deployed_n28_core_svp_and_falsifiers :
    sisRankOkPow2 deployedEveryday80_n28 .Everyday80 = true ∧
    deployedEveryday80_n28.extractedBetaSis < deployedEveryday80_n28.modulus / 2 ∧
    sisRankOkPow2 deployedEveryday80_n28 .Standard128 = false ∧
    sisRankOkPow2 deployedStandard128_n28 .Standard128 = true ∧
    deployedStandard128_n28.extractedBetaSis < deployedStandard128_n28.modulus / 2 ∧
    sisRankOkPow2 { deployedStandard128_n28 with kappa := 5 } .Standard128 = false ∧
    sisRankOkPow2 deployedStandard128Lrp_n28 .Standard128 = true ∧
    deployedStandard128Lrp_n28.extractedBetaSis < deployedStandard128Lrp_n28.modulus / 2 := by
  decide +kernel

/-! ## 5. Module-SIS Rewinding Extraction over `Z_q[X]/(X^m + 1)`

Ring elements are coefficient lifts `Nat → Int` read on `[0, m)`; the product is the negacyclic
`TailExtraction.conv m (-1)` (`m = 256` for PikkuFold). A module vector is `Nat → Nat → Int`
(`w j` is its `j`-th ring element, `j < n`), a commitment matrix `A i j` is a ring element
(`i < kappa`, `j < n`), and `w` opens `t` when `A w ≡ t (mod q)` coefficientwise. -/

section ModuleExtraction

open Dsig.Crypto.TailExtraction (sumR sumR_succ sumR_congr sumR_add sumR_neg sumR_mul_left sumR_comm
  sq sq_neg minkowski young l1 l1_nonneg conv shift term_le_sumR)

/-- Product in `Z[X] / (X^m + 1)`. -/
abbrev rmul (m : Nat) (x v : Nat → Int) : Nat → Int := conv m (-1) x v

/-- `A w`, row `i`, coefficient `k`. -/
def mv (m n : Nat) (A : Nat → Nat → Nat → Int) (w : Nat → Nat → Int) : Nat → Nat → Int :=
  fun i k => sumR n (fun j => rmul m (A i j) (w j) k)

/-- `A w ≡ t (mod q)` on rows `i < kappa` and coefficients `k < m`. -/
def Opens (m n kappa q : Nat) (A : Nat → Nat → Nat → Int) (w t : Nat → Nat → Int) : Prop :=
  ∀ i, i < kappa → ∀ k, k < m → (q : Int) ∣ mv m n A w i k - t i k

/-- Squared Euclidean norm of a module vector (its `n * m` coefficients). -/
def mnorm (m n : Nat) (w : Nat → Nat → Int) : Int :=
  sq (n * m) (fun i => w (i / m) (i % m))

/-! ### Linear algebra of the negacyclic product -/

theorem sumR_sub' (n : Nat) (f g : Nat → Int) :
    sumR n (fun i => f i - g i) = sumR n f - sumR n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumR_succ, ih]; omega

theorem shift_sub' (m : Nat) (eps : Int) (j : Nat) (v w : Nat → Int) (i : Nat) :
    shift m eps j (fun k => v k - w k) i = shift m eps j v i - shift m eps j w i := by
  by_cases h : j ≤ i
  · simp only [shift, h, ↓reduceIte]
  · simp only [shift, h, ↓reduceIte]; rw [Int.mul_sub]

theorem shift_sumR' (m : Nat) (eps : Int) (j n : Nat) (f : Nat → Nat → Int) (i : Nat) :
    shift m eps j (fun k => sumR n (fun l => f l k)) i = sumR n (fun l => shift m eps j (f l) i) := by
  by_cases h : j ≤ i
  · simp only [shift, h, ↓reduceIte]
  · simp only [shift, h, ↓reduceIte]; rw [sumR_mul_left]

/-- Coefficient `i` of `X^j (y v)` expanded over `y`. -/
theorem shift_conv' (m : Nat) (eps : Int) (j : Nat) (y v : Nat → Int) (i : Nat) :
    shift m eps j (conv m eps y v) i = sumR m (fun l => y l * shift m eps j (shift m eps l v) i) := by
  by_cases h : j ≤ i
  · have hL : shift m eps j (conv m eps y v) i = conv m eps y v (i - j) := by
      simp only [shift, h, ↓reduceIte]
    rw [hL]
    apply sumR_congr; intro l _
    simp only [shift, h, ↓reduceIte]
  · have hL : shift m eps j (conv m eps y v) i = eps * conv m eps y v (i + m - j) := by
      simp only [shift, h, ↓reduceIte]
    rw [hL]
    show eps * sumR m (fun l => y l * shift m eps l v (i + m - j)) = _
    rw [← sumR_mul_left]
    apply sumR_congr; intro l _
    have e : shift m eps j (shift m eps l v) i = eps * shift m eps l v (i + m - j) := by
      simp only [shift, h, ↓reduceIte]
    rw [e, Int.mul_left_comm]

/-- `X^j X^k v` in canonical form (`j, k < m`, `i < m`, `eps^2 = 1`). -/
def shiftCanon (m : Nat) (eps : Int) (s : Nat) (v : Nat → Int) (i : Nat) : Int :=
  if s ≤ i then v (i - s) else if s ≤ i + m then eps * v (i + m - s) else v (i + m + m - s)

theorem shift_shift_canon (m : Nat) (eps : Int) (heps : eps * eps = 1) (j k : Nat) (v : Nat → Int)
    (i : Nat) (hj : j < m) (hk : k < m) :
    shift m eps j (shift m eps k v) i = shiftCanon m eps (j + k) v i := by
  by_cases h1 : j ≤ i
  · by_cases h2 : k ≤ i - j
    · have h3 : j + k ≤ i := by omega
      simp only [shift, shiftCanon, h1, h2, h3, ↓reduceIte]
      rw [show i - j - k = i - (j + k) by omega]
    · have h3 : ¬ j + k ≤ i := by omega
      have h4 : j + k ≤ i + m := by omega
      simp only [shift, shiftCanon, h1, h2, h3, h4, ↓reduceIte]
      rw [show i - j + m - k = i + m - (j + k) by omega]
  · have h3 : ¬ j + k ≤ i := by omega
    by_cases h2 : k ≤ i + m - j
    · have h4 : j + k ≤ i + m := by omega
      simp only [shift, shiftCanon, h1, h2, h3, h4, ↓reduceIte]
      rw [show i + m - j - k = i + m - (j + k) by omega]
    · have h4 : ¬ j + k ≤ i + m := by omega
      simp only [shift, shiftCanon, h1, h2, h3, h4, ↓reduceIte]
      rw [← Int.mul_assoc, heps, Int.one_mul, show i + m - j + m - k = i + m + m - (j + k) by omega]

theorem shift_shift_comm (m : Nat) (eps : Int) (heps : eps * eps = 1) (j k : Nat) (v : Nat → Int)
    (i : Nat) (hj : j < m) (hk : k < m) :
    shift m eps j (shift m eps k v) i = shift m eps k (shift m eps j v) i := by
  rw [shift_shift_canon m eps heps j k v i hj hk, shift_shift_canon m eps heps k j v i hk hj, Nat.add_comm]

/-- **The negacyclic product is left-commutative**: `x (y v) = y (x v)` in `Z[X] / (X^m + 1)`
(equivalently commutative and associative), coefficientwise. -/
theorem rmul_left_comm (m : Nat) (x y v : Nat → Int) (i : Nat) :
    rmul m x (rmul m y v) i = rmul m y (rmul m x v) i := by
  have heps : (-1 : Int) * (-1) = 1 := by decide
  show sumR m (fun j => x j * shift m (-1) j (conv m (-1) y v) i) =
    sumR m (fun l => y l * shift m (-1) l (conv m (-1) x v) i)
  simp only [shift_conv']
  have hL : sumR m (fun j => x j * sumR m (fun l => y l * shift m (-1) j (shift m (-1) l v) i)) =
      sumR m (fun j => sumR m (fun l => y l * (x j * shift m (-1) l (shift m (-1) j v) i))) := by
    apply sumR_congr; intro j hj
    rw [← sumR_mul_left]
    apply sumR_congr; intro l hl
    rw [shift_shift_comm m (-1) heps j l v i hj hl, Int.mul_left_comm]
  have hR : sumR m (fun l => y l * sumR m (fun j => x j * shift m (-1) l (shift m (-1) j v) i)) =
      sumR m (fun l => sumR m (fun j => y l * (x j * shift m (-1) l (shift m (-1) j v) i))) := by
    apply sumR_congr; intro l _
    rw [← sumR_mul_left]
  rw [hL, hR]
  exact sumR_comm m m (fun j l => y l * (x j * shift m (-1) l (shift m (-1) j v) i))

theorem rmul_sub_right (m : Nat) (x v w : Nat → Int) (i : Nat) :
    rmul m x (fun k => v k - w k) i = rmul m x v i - rmul m x w i := by
  show sumR m (fun j => x j * shift m (-1) j (fun k => v k - w k) i) =
    sumR m (fun j => x j * shift m (-1) j v i) - sumR m (fun j => x j * shift m (-1) j w i)
  rw [← sumR_sub']
  apply sumR_congr; intro j _
  rw [shift_sub', Int.mul_sub]

theorem rmul_sub_left (m : Nat) (x y v : Nat → Int) (i : Nat) :
    rmul m (fun l => x l - y l) v i = rmul m x v i - rmul m y v i := by
  show sumR m (fun j => (x j - y j) * shift m (-1) j v i) =
    sumR m (fun j => x j * shift m (-1) j v i) - sumR m (fun j => y j * shift m (-1) j v i)
  rw [← sumR_sub']
  apply sumR_congr; intro j _
  rw [Int.sub_mul]

theorem rmul_sumR_right (m n : Nat) (x : Nat → Int) (f : Nat → Nat → Int) (i : Nat) :
    rmul m x (fun k => sumR n (fun l => f l k)) i = sumR n (fun l => rmul m x (f l) i) := by
  show sumR m (fun j => x j * shift m (-1) j (fun k => sumR n (fun l => f l k)) i) =
    sumR n (fun l => sumR m (fun j => x j * shift m (-1) j (f l) i))
  rw [sumR_comm n m (fun l j => x j * shift m (-1) j (f l) i)]
  apply sumR_congr; intro j _
  rw [shift_sumR', ← sumR_mul_left]

theorem mv_sub (m n : Nat) (A : Nat → Nat → Nat → Int) (a b : Nat → Nat → Int) (i k : Nat) :
    mv m n A (fun j l => a j l - b j l) i k = mv m n A a i k - mv m n A b i k := by
  show sumR n (fun j => rmul m (A i j) (fun l => a j l - b j l) k) =
    sumR n (fun j => rmul m (A i j) (a j) k) - sumR n (fun j => rmul m (A i j) (b j) k)
  rw [← sumR_sub']
  apply sumR_congr; intro j _
  exact rmul_sub_right m (A i j) (a j) (b j) k

/-- `A (d w) = d (A w)`: the challenge passes through the commitment. -/
theorem mv_rmul (m n : Nat) (A : Nat → Nat → Nat → Int) (d : Nat → Int) (w : Nat → Nat → Int)
    (i k : Nat) :
    mv m n A (fun j => rmul m d (w j)) i k = rmul m d (mv m n A w i) k := by
  show sumR n (fun j => rmul m (A i j) (rmul m d (w j)) k) =
    rmul m d (fun k => sumR n (fun j => rmul m (A i j) (w j) k)) k
  rw [rmul_sumR_right]
  apply sumR_congr; intro j _
  exact rmul_left_comm m (A i j) d (w j) k

/-! ### Divisibility by `q` -/

theorem dvd_sumR' (q : Int) (n : Nat) (f : Nat → Int) (h : ∀ j, j < n → q ∣ f j) : q ∣ sumR n f := by
  induction n with
  | zero => exact Int.dvd_zero q
  | succ n ih =>
    rw [sumR_succ]
    exact Int.dvd_add (ih (fun j hj => h j (by omega))) (h n (by omega))

theorem dvd_rmul (q : Int) (m : Nat) (x v : Nat → Int) (hv : ∀ k, k < m → q ∣ v k)
    (i : Nat) (hi : i < m) : q ∣ rmul m x v i := by
  apply dvd_sumR'; intro j _
  apply Int.dvd_trans _ (Int.dvd_mul_left (x j) _)
  by_cases h : j ≤ i
  · simp only [shift, h, ↓reduceIte]; exact hv _ (by omega)
  · simp only [shift, h, ↓reduceIte]
    exact Int.dvd_trans (hv _ (by omega)) (Int.dvd_mul_left (-1) _)

/-- A nonzero integer smaller than `q` in absolute value is not `0 mod q`. -/
theorem not_dvd_of_small (q : Nat) (x : Int) (hx : x ≠ 0) (hsmall : x * x < (q : Int) * q) :
    ¬ (q : Int) ∣ x := by
  intro hd
  have hd' : q ∣ x.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    simpa using this
  have hpos : 0 < x.natAbs := Int.natAbs_pos.mpr hx
  have hle : q ≤ x.natAbs := Nat.le_of_dvd hpos hd'
  have hsq : q * q ≤ x.natAbs * x.natAbs := Nat.mul_le_mul hle hle
  have hcast : ((q * q : Nat) : Int) ≤ ((x.natAbs * x.natAbs : Nat) : Int) := Int.ofNat_le.mpr hsq
  rw [Int.natAbs_mul_self, Int.natCast_mul] at hcast
  omega

theorem sq_lt_of_lt (β : Int) (q : Nat) (hβ : 0 ≤ β) (hlt : β < q) : β * β < (q : Int) * q := by
  have h1 : β * β ≤ β * q := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) hβ
  have h2 : β * (q : Int) < (q : Int) * q := Int.mul_lt_mul_of_pos_right hlt (by omega)
  omega

/-- A coefficient of a ring element whose squared norm is at most `β^2`, `β < q`, is either `0`
or nonzero mod `q`. -/
theorem coeff_not_dvd (m q : Nat) (v : Nat → Int) (β : Int) (hβ : 0 ≤ β) (hq : β < q)
    (hv : sq m v ≤ β * β) (k : Nat) (hk : k < m) (hne : v k ≠ 0) : ¬ (q : Int) ∣ v k := by
  apply not_dvd_of_small q (v k) hne
  have hc : v k * v k ≤ sq m v :=
    term_le_sumR m (fun i => v i * v i)
      (fun i _ => Dsig.Crypto.TailExtraction.mul_self_nonneg (v i)) k hk
  have := sq_lt_of_lt β q hβ hq
  omega

/-! ### The extractors -/

/-- **Relaxed opening from two accepting fold transcripts.** If `z1` opens `t + c1 u` and `z2` opens
`t + c2 u`, then `z1 - z2` opens `(c1 - c2) u`, with `||z1_j - z2_j|| ≤ 2B`. -/
theorem pikku_relaxed_opening (m n kappa q : Nat) (A : Nat → Nat → Nat → Int)
    (t u : Nat → Nat → Int) (c1 c2 : Nat → Int) (z1 z2 : Nat → Nat → Int) (B : Int) (hB : 0 ≤ B)
    (hAcc1 : Opens m n kappa q A z1 (fun i k => t i k + rmul m c1 (u i) k))
    (hAcc2 : Opens m n kappa q A z2 (fun i k => t i k + rmul m c2 (u i) k))
    (hz1 : ∀ j, j < n → sq m (z1 j) ≤ B * B) (hz2 : ∀ j, j < n → sq m (z2 j) ≤ B * B) :
    Opens m n kappa q A (fun j k => z1 j k - z2 j k)
        (fun i k => rmul m (fun l => c1 l - c2 l) (u i) k) ∧
    ∀ j, j < n → sq m (fun k => z1 j k - z2 j k) ≤ (B + B) * (B + B) := by
  refine ⟨?_, ?_⟩
  · intro i hi k hk
    dsimp only
    rw [mv_sub, rmul_sub_left]
    have h := Int.dvd_sub (hAcc1 i hi k hk) (hAcc2 i hi k hk)
    have e : mv m n A z1 i k - mv m n A z2 i k - (rmul m c1 (u i) k - rmul m c2 (u i) k) =
        mv m n A z1 i k - (t i k + rmul m c1 (u i) k) - (mv m n A z2 i k - (t i k + rmul m c2 (u i) k)) := by
      omega
    rw [e]; exact h
  · intro j hj
    have hn : sq m (fun k => -z2 j k) ≤ B * B := by rw [sq_neg]; exact hz2 j hj
    exact minkowski m B B (z1 j) (fun k => -z2 j k) hB hB (hz1 j hj) hn

/-- The two-transcript extractor against a reference opening `wRef` of the fresh commitment:
`wDiff = (z1 - z2) - (c1 - c2) wRef`. -/
def pikkuKernelVec (m : Nat) (c1 c2 : Nat → Int) (z1 z2 wRef : Nat → Nat → Int) : Nat → Nat → Int :=
  fun j k => (z1 j k - z2 j k) - rmul m (fun l => c1 l - c2 l) (wRef j) k

/-- **Two-transcript extraction or Module-SIS** (`pikku_two_transcript_extract_or_sis`).
Two accepting fold transcripts `z1` (challenge `c1`) and `z2` (challenge `c2`) over the same
accumulated commitment `t` and fresh commitment `u`, and an opening `wRef` of `u`, all with
per-ring-element norms `||z_j|| ≤ B`, `||wRef_j|| ≤ W`, `||c1 - c2||_1 ≤ D`. The extracted
`wDiff = (z1 - z2) - (c1 - c2) wRef` satisfies `A wDiff ≡ 0 (mod q)` and `||wDiff_j|| ≤ 2B + D W`;
and when `2B + D W < q`, EITHER the transcripts are consistent with `wRef`
(`z1 - z2 = (c1 - c2) wRef` exactly), OR `wDiff` has a coefficient that is nonzero mod `q`, i.e.
it is a genuine Module-SIS solution for `A`. -/
theorem pikku_two_transcript_extract_or_sis (m n kappa q : Nat) (A : Nat → Nat → Nat → Int)
    (t u : Nat → Nat → Int) (c1 c2 : Nat → Int) (z1 z2 wRef : Nat → Nat → Int) (B W D : Int)
    (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hAcc1 : Opens m n kappa q A z1 (fun i k => t i k + rmul m c1 (u i) k))
    (hAcc2 : Opens m n kappa q A z2 (fun i k => t i k + rmul m c2 (u i) k))
    (hRef : Opens m n kappa q A wRef u)
    (hz1 : ∀ j, j < n → sq m (z1 j) ≤ B * B) (hz2 : ∀ j, j < n → sq m (z2 j) ≤ B * B)
    (hw : ∀ j, j < n → sq m (wRef j) ≤ W * W)
    (hD : l1 m (fun l => c1 l - c2 l) ≤ D)
    (hq : B + B + D * W < q) :
    Opens m n kappa q A (pikkuKernelVec m c1 c2 z1 z2 wRef) (fun _ _ => 0) ∧
    (∀ j, j < n → sq m (pikkuKernelVec m c1 c2 z1 z2 wRef j) ≤ (B + B + D * W) * (B + B + D * W)) ∧
    ((∀ j, j < n → ∀ k, k < m → z1 j k - z2 j k = rmul m (fun l => c1 l - c2 l) (wRef j) k) ∨
     (∃ j, j < n ∧ ∃ k, k < m ∧ ¬ (q : Int) ∣ pikkuKernelVec m c1 c2 z1 z2 wRef j k)) := by
  obtain ⟨hRel, hRelNorm⟩ := pikku_relaxed_opening m n kappa q A t u c1 c2 z1 z2 B hB hAcc1 hAcc2 hz1 hz2
  let d : Nat → Int := fun l => c1 l - c2 l
  have hD0 : 0 ≤ D := Int.le_trans (l1_nonneg m d) hD
  have hKer : Opens m n kappa q A (pikkuKernelVec m c1 c2 z1 z2 wRef) (fun _ _ => 0) := by
    intro i hi k hk
    have e1 : mv m n A (pikkuKernelVec m c1 c2 z1 z2 wRef) i k =
        mv m n A (fun j l => z1 j l - z2 j l) i k - rmul m d (mv m n A wRef i) k := by
      rw [← mv_rmul]; exact mv_sub m n A _ _ i k
    have h2 : (q : Int) ∣ rmul m d (fun k => mv m n A wRef i k - u i k) k :=
      dvd_rmul q m d _ (fun k hk => hRef i hi k hk) k hk
    rw [rmul_sub_right] at h2
    have h := Int.dvd_sub (hRel i hi k hk) h2
    rw [e1]
    have e : mv m n A (fun j l => z1 j l - z2 j l) i k - rmul m d (mv m n A wRef i) k - 0 =
        mv m n A (fun j k => z1 j k - z2 j k) i k - rmul m d (u i) k -
          (rmul m d (mv m n A wRef i) k - rmul m d (u i) k) := by omega
    rw [e]; exact h
  have hNorm : ∀ j, j < n →
      sq m (pikkuKernelVec m c1 c2 z1 z2 wRef j) ≤ (B + B + D * W) * (B + B + D * W) := by
    intro j hj
    have hy := young m (-1) (Or.inr rfl) d (wRef j) W hW (hw j hj)
    have hlw : l1 m d * W ≤ D * W := Int.mul_le_mul_of_nonneg_right hD hW
    have hlw0 : 0 ≤ l1 m d * W := Int.mul_nonneg (l1_nonneg m d) hW
    have hy' : sq m (fun k => -rmul m d (wRef j) k) ≤ (D * W) * (D * W) := by
      rw [sq_neg]
      exact Int.le_trans hy (Int.mul_le_mul hlw hlw hlw0 (Int.le_trans hlw0 hlw))
    have hm := minkowski m (B + B) (D * W) (fun k => z1 j k - z2 j k) (fun k => -rmul m d (wRef j) k)
      (by omega) (Int.mul_nonneg hD0 hW) (hRelNorm j hj) hy'
    have e : pikkuKernelVec m c1 c2 z1 z2 wRef j =
        fun k => (fun k => z1 j k - z2 j k) k + (fun k => -rmul m d (wRef j) k) k := by
      funext k; show (z1 j k - z2 j k) - rmul m d (wRef j) k = _; simp only; omega
    rw [e]; exact hm
  refine ⟨hKer, hNorm, ?_⟩
  have hβ : 0 ≤ B + B + D * W := by have := Int.mul_nonneg hD0 hW; omega
  by_cases hcons : ∀ j, j < n → ∀ k, k < m → z1 j k - z2 j k = rmul m d (wRef j) k
  · exact Or.inl hcons
  · refine Or.inr (Classical.byContradiction fun hno => hcons fun j hj k hk => ?_)
    refine Classical.byContradiction fun hne => hno ⟨j, hj, k, hk, ?_⟩
    apply coeff_not_dvd m q _ _ hβ hq (hNorm j hj) k hk
    show (z1 j k - z2 j k) - rmul m d (wRef j) k ≠ 0
    omega

/-- The four-transcript (cross-multiplied) extractor for two relaxed openings `(d, f)`, `(d', f')`
of one commitment: `d' f - d f'`. -/
def pikkuCrossVec (m : Nat) (d d' : Nat → Int) (f f' : Nat → Nat → Int) : Nat → Nat → Int :=
  fun j k => rmul m d' (f j) k - rmul m d (f' j) k

/-- **Two relaxed openings: consistent, or Module-SIS** (`pikku_cross_relaxed_extract_or_sis`).
If `A f ≡ d u` and `A f' ≡ d' u` (each from `pikku_relaxed_opening` on a pair of transcripts) with
`||f_j||, ||f'_j|| ≤ F` and `||d||_1, ||d'||_1 ≤ D`, then `w = d' f - d f'` has `A w ≡ 0`,
`||w_j|| ≤ 2 D F`, and, when `2 D F < q`, either `d' f = d f'` exactly (the two relaxed openings
define the same witness `f / d = f' / d'`), or `w` is nonzero mod `q`. No reference opening needed. -/
theorem pikku_cross_relaxed_extract_or_sis (m n kappa q : Nat) (A : Nat → Nat → Nat → Int)
    (u : Nat → Nat → Int) (d d' : Nat → Int) (f f' : Nat → Nat → Int) (F D : Int) (hF : 0 ≤ F)
    (hOpen : Opens m n kappa q A f (fun i k => rmul m d (u i) k))
    (hOpen' : Opens m n kappa q A f' (fun i k => rmul m d' (u i) k))
    (hf : ∀ j, j < n → sq m (f j) ≤ F * F) (hf' : ∀ j, j < n → sq m (f' j) ≤ F * F)
    (hd : l1 m d ≤ D) (hd' : l1 m d' ≤ D)
    (hq : D * F + D * F < q) :
    Opens m n kappa q A (pikkuCrossVec m d d' f f') (fun _ _ => 0) ∧
    (∀ j, j < n → sq m (pikkuCrossVec m d d' f f' j) ≤ (D * F + D * F) * (D * F + D * F)) ∧
    ((∀ j, j < n → ∀ k, k < m → rmul m d' (f j) k = rmul m d (f' j) k) ∨
     (∃ j, j < n ∧ ∃ k, k < m ∧ ¬ (q : Int) ∣ pikkuCrossVec m d d' f f' j k)) := by
  have hD0 : 0 ≤ D := Int.le_trans (l1_nonneg m d) hd
  have hDF : 0 ≤ D * F := Int.mul_nonneg hD0 hF
  have hKer : Opens m n kappa q A (pikkuCrossVec m d d' f f') (fun _ _ => 0) := by
    intro i hi k hk
    have e1 : mv m n A (pikkuCrossVec m d d' f f') i k =
        rmul m d' (mv m n A f i) k - rmul m d (mv m n A f' i) k := by
      rw [← mv_rmul, ← mv_rmul]; exact mv_sub m n A _ _ i k
    have h1 : (q : Int) ∣ rmul m d' (fun k => mv m n A f i k - rmul m d (u i) k) k :=
      dvd_rmul q m d' _ (fun k hk => hOpen i hi k hk) k hk
    have h2 : (q : Int) ∣ rmul m d (fun k => mv m n A f' i k - rmul m d' (u i) k) k :=
      dvd_rmul q m d _ (fun k hk => hOpen' i hi k hk) k hk
    rw [rmul_sub_right] at h1 h2
    have hc := rmul_left_comm m d' d (u i) k
    rw [e1]
    have e : rmul m d' (mv m n A f i) k - rmul m d (mv m n A f' i) k - 0 =
        (rmul m d' (mv m n A f i) k - rmul m d' (rmul m d (u i)) k) -
          (rmul m d (mv m n A f' i) k - rmul m d (rmul m d' (u i)) k) := by omega
    rw [e]; exact Int.dvd_sub h1 h2
  have hNorm : ∀ j, j < n → sq m (pikkuCrossVec m d d' f f' j) ≤ (D * F + D * F) * (D * F + D * F) := by
    intro j hj
    have bound : ∀ (x : Nat → Int) (g : Nat → Int), l1 m x ≤ D → sq m g ≤ F * F →
        sq m (rmul m x g) ≤ (D * F) * (D * F) := by
      intro x g hx hg
      have hy := young m (-1) (Or.inr rfl) x g F hF hg
      have hlw : l1 m x * F ≤ D * F := Int.mul_le_mul_of_nonneg_right hx hF
      have hlw0 : 0 ≤ l1 m x * F := Int.mul_nonneg (l1_nonneg m x) hF
      exact Int.le_trans hy (Int.mul_le_mul hlw hlw hlw0 (Int.le_trans hlw0 hlw))
    have h1 := bound d' (f j) hd' (hf j hj)
    have h2 : sq m (fun k => -rmul m d (f' j) k) ≤ (D * F) * (D * F) := by
      rw [sq_neg]; exact bound d (f' j) hd (hf' j hj)
    exact minkowski m (D * F) (D * F) (rmul m d' (f j)) (fun k => -rmul m d (f' j) k) hDF hDF h1 h2
      |> fun hm => by
        have e : pikkuCrossVec m d d' f f' j =
            fun k => rmul m d' (f j) k + (fun k => -rmul m d (f' j) k) k := by
          funext k; show rmul m d' (f j) k - rmul m d (f' j) k = _; simp only; omega
        rw [e]; exact hm
  refine ⟨hKer, hNorm, ?_⟩
  by_cases hcons : ∀ j, j < n → ∀ k, k < m → rmul m d' (f j) k = rmul m d (f' j) k
  · exact Or.inl hcons
  · refine Or.inr (Classical.byContradiction fun hno => hcons fun j hj k hk => ?_)
    refine Classical.byContradiction fun hne => hno ⟨j, hj, k, hk, ?_⟩
    apply coeff_not_dvd m q _ _ (by omega) hq (hNorm j hj) k hk
    show rmul m d' (f j) k - rmul m d (f' j) k ≠ 0
    omega

/-- Two-opening Module-SIS collision `z1 - z2`. -/
def extractSisCollision (z1 z2 : Nat → Nat → Int) : Nat → Nat → Int :=
  fun j k => z1 j k - z2 j k

theorem flat_index (m n j k : Nat) (hj : j < n) (hk : k < m) :
    j * m + k < n * m ∧ (j * m + k) / m = j ∧ (j * m + k) % m = k := by
  have hm : 0 < m := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (j + 1) * m ≤ n * m := Nat.mul_le_mul_right m hj
    rw [Nat.succ_mul] at h1; omega
  · rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hk, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

/-- **Distinct openings give a nonzero Module-SIS solution, at the deployed parameters**
(`extractSisCollision_sound_for_deployed_params`). Let `z1 ≠ z2` (some coefficient differs) both
open the same commitment `cm` under the `kappa × n` matrix `A` over `Z_q[X]/(X^m + 1)`,
`q = p.modulus`, with module norms `||z_i||_2 ≤ S_JL * maxBAcc` (the JL-certified bound). Then
`z1 - z2` is a kernel vector, `||z1 - z2||_2 ≤ p.extractedBetaSis`, and it is NONZERO mod `q`
because `p.extractedBetaSis < q / 2`; `sisRankOkPow2 p targetTier` is the Core-SVP hardness of
that Module-SIS instance. -/
theorem extractSisCollision_sound_for_deployed_params
    (p : PikkuFoldParamsSpec) (targetTier : SecurityTier)
    (hSis : sisRankOkPow2 p targetTier = true)
    (hNoWrap : p.extractedBetaSis < p.modulus / 2)
    (m n kappa : Nat) (A : Nat → Nat → Nat → Int) (z1 z2 cm : Nat → Nat → Int)
    (hOpen1 : Opens m n kappa p.modulus A z1 cm) (hOpen2 : Opens m n kappa p.modulus A z2 cm)
    (hNorm1 : mnorm m n z1 ≤ ((p.jlSlack * p.maxBAcc : Nat) : Int) * ((p.jlSlack * p.maxBAcc : Nat) : Int))
    (hNorm2 : mnorm m n z2 ≤ ((p.jlSlack * p.maxBAcc : Nat) : Int) * ((p.jlSlack * p.maxBAcc : Nat) : Int))
    (hDistinct : ∃ j, j < n ∧ ∃ k, k < m ∧ z1 j k ≠ z2 j k) :
    Opens m n kappa p.modulus A (extractSisCollision z1 z2) (fun _ _ => 0) ∧
    mnorm m n (extractSisCollision z1 z2) ≤
      (p.extractedBetaSis : Int) * (p.extractedBetaSis : Int) ∧
    (∃ j, j < n ∧ ∃ k, k < m ∧ ¬ (p.modulus : Int) ∣ extractSisCollision z1 z2 j k) ∧
    sisRankOkPow2 p targetTier = true := by
  let S : Int := ((p.jlSlack * p.maxBAcc : Nat) : Int)
  have hS : 0 ≤ S := Int.natCast_nonneg _
  have hβ : (p.extractedBetaSis : Int) = S + S := by
    show ((2 * p.jlSlack * p.maxBAcc : Nat) : Int) = _
    rw [Nat.mul_assoc, Nat.two_mul, Int.natCast_add]
  have hKer : Opens m n kappa p.modulus A (extractSisCollision z1 z2) (fun _ _ => 0) := by
    intro i hi k hk
    show (p.modulus : Int) ∣ mv m n A (fun j l => z1 j l - z2 j l) i k - 0
    rw [mv_sub, Int.sub_zero]
    have h := Int.dvd_sub (hOpen1 i hi k hk) (hOpen2 i hi k hk)
    have e : mv m n A z1 i k - mv m n A z2 i k =
        mv m n A z1 i k - cm i k - (mv m n A z2 i k - cm i k) := by omega
    rw [e]; exact h
  have hNorm : mnorm m n (extractSisCollision z1 z2) ≤ (p.extractedBetaSis : Int) * (p.extractedBetaSis : Int) := by
    rw [hβ]
    have hn : sq (n * m) (fun i => -z2 (i / m) (i % m)) ≤ S * S := by rw [sq_neg]; exact hNorm2
    exact minkowski (n * m) S S (fun i => z1 (i / m) (i % m)) (fun i => -z2 (i / m) (i % m)) hS hS hNorm1 hn
  refine ⟨hKer, hNorm, ?_, hSis⟩
  obtain ⟨j, hj, k, hk, hne⟩ := hDistinct
  refine ⟨j, hj, k, hk, ?_⟩
  obtain ⟨hlt, hdiv, hmod⟩ := flat_index m n j k hj hk
  apply not_dvd_of_small p.modulus _ (by show z1 j k - z2 j k ≠ 0; omega)
  have hc := term_le_sumR (n * m)
    (fun i => extractSisCollision z1 z2 (i / m) (i % m) * extractSisCollision z1 z2 (i / m) (i % m))
    (fun i _ => Dsig.Crypto.TailExtraction.mul_self_nonneg _) (j * m + k) hlt
  simp only [hdiv, hmod] at hc
  have hβq : (p.extractedBetaSis : Int) < (p.modulus : Int) := by
    have : p.extractedBetaSis < p.modulus := Nat.lt_of_lt_of_le hNoWrap (Nat.div_le_self _ _)
    exact Int.ofNat_lt.mpr this
  have := sq_lt_of_lt (p.extractedBetaSis : Int) p.modulus (Int.natCast_nonneg _) hβq
  have hN : mnorm m n (extractSisCollision z1 z2) = sumR (n * m)
      (fun i => extractSisCollision z1 z2 (i / m) (i % m) * extractSisCollision z1 z2 (i / m) (i % m)) := rfl
  omega

/-- **Deployed instance** (`Standard128`, `N = 2^28`, `q = q_49`, `kappa = 6`): any two distinct
openings of one commitment with JL-certified norms yield a nonzero-mod-`q_49` Module-SIS solution of
norm at most `extractedBetaSis`, a Core-SVP-`Standard128` instance. The arithmetic side conditions
are discharged by the kernel, not assumed. -/
theorem deployed_standard128_distinct_openings_sis
    (n kappa : Nat) (A : Nat → Nat → Nat → Int) (z1 z2 cm : Nat → Nat → Int)
    (hOpen1 : Opens 256 n kappa deployedStandard128_n28.modulus A z1 cm)
    (hOpen2 : Opens 256 n kappa deployedStandard128_n28.modulus A z2 cm)
    (hNorm1 : mnorm 256 n z1 ≤ ((deployedStandard128_n28.jlSlack * deployedStandard128_n28.maxBAcc : Nat) : Int) *
      ((deployedStandard128_n28.jlSlack * deployedStandard128_n28.maxBAcc : Nat) : Int))
    (hNorm2 : mnorm 256 n z2 ≤ ((deployedStandard128_n28.jlSlack * deployedStandard128_n28.maxBAcc : Nat) : Int) *
      ((deployedStandard128_n28.jlSlack * deployedStandard128_n28.maxBAcc : Nat) : Int))
    (hDistinct : ∃ j, j < n ∧ ∃ k, k < 256 ∧ z1 j k ≠ z2 j k) :
    Opens 256 n kappa deployedStandard128_n28.modulus A (extractSisCollision z1 z2) (fun _ _ => 0) ∧
    mnorm 256 n (extractSisCollision z1 z2) ≤
      (deployedStandard128_n28.extractedBetaSis : Int) * (deployedStandard128_n28.extractedBetaSis : Int) ∧
    (∃ j, j < n ∧ ∃ k, k < 256 ∧
      ¬ (deployedStandard128_n28.modulus : Int) ∣ extractSisCollision z1 z2 j k) ∧
    sisRankOkPow2 deployedStandard128_n28 .Standard128 = true :=
  extractSisCollision_sound_for_deployed_params deployedStandard128_n28 .Standard128
    deployed_n28_core_svp_and_falsifiers.2.2.2.1 deployed_n28_core_svp_and_falsifiers.2.2.2.2.1
    256 n kappa A z1 z2 cm hOpen1 hOpen2 hNorm1 hNorm2 hDistinct

/-- `rmul` is the negacyclic product: `(1 + X)(1 + X) = 2X` in `Z[X]/(X^2 + 1)`. -/
example : (List.range 2).map (rmul 2 (fun i => if i < 2 then 1 else 0) (fun i => if i < 2 then 1 else 0))
    = [0, 2] := by decide

/-- Non-vacuity of the Module-SIS conclusion: over `Z_5[X]/(X^2 + 1)` with `A = [X - 2]`, the vector
`w = [X + 2]` is a kernel vector (`(X - 2)(X + 2) = X^2 - 4 ≡ -5`), short, and nonzero mod `5`; so
`w` and `0` are two distinct openings of the commitment `0`, as in
`extractSisCollision_sound_for_deployed_params`. -/
example :
    Opens 2 1 1 5 (fun _ _ k => if k = 0 then -2 else if k = 1 then 1 else 0)
      (fun _ k => if k = 0 then 2 else if k = 1 then 1 else 0) (fun _ _ => 0) ∧
    Opens 2 1 1 5 (fun _ _ k => if k = 0 then -2 else if k = 1 then 1 else 0)
      (fun _ _ => 0) (fun _ _ => 0) ∧
    ¬ (5 : Int) ∣ 2 := by
  unfold Opens; decide

end ModuleExtraction

/-- info: 'Dsig.Crypto.PikkuFoldSound.rmul_left_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rmul_left_comm

/-- info: 'Dsig.Crypto.PikkuFoldSound.pikku_relaxed_opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pikku_relaxed_opening

/--
info: 'Dsig.Crypto.PikkuFoldSound.pikku_two_transcript_extract_or_sis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pikku_two_transcript_extract_or_sis

/--
info: 'Dsig.Crypto.PikkuFoldSound.pikku_cross_relaxed_extract_or_sis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pikku_cross_relaxed_extract_or_sis

/--
info: 'Dsig.Crypto.PikkuFoldSound.extractSisCollision_sound_for_deployed_params' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extractSisCollision_sound_for_deployed_params

/--
info: 'Dsig.Crypto.PikkuFoldSound.deployed_standard128_distinct_openings_sis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deployed_standard128_distinct_openings_sis

end Dsig.Crypto.PikkuFoldSound
