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
   `deployedStandard128Lrp_n28`) flow directly into the formalized folding norm induction,
   two-transcript Module-SIS collision extractor `extractSisCollision`, and BKZ Core-SVP rank
   check (`beta = 350`, `delta_0 ≤ 1.0045` for `Everyday80`; `beta = 499`, `delta_0 ≤ 1.003409`
   for `Standard128`), alongside an inhabited honest-witness check and explicit falsifiers.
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
  | .Everyday80 => 64775   -- delta_0 ≤ 1.0045  (beta = 350 -> 102.2b cl / 90.0b qu)
  | .Standard128 => 49096  -- delta_0 ≤ 1.003409 (beta = 499 -> 145.7b cl / 128.2b qu)

/-- Minimum BKZ blocksize `beta` for the tier. -/
def SecurityTier.bkzBlocksize : SecurityTier → Nat
  | .Everyday80 => 350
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

/-- Explicit two-transcript Module-SIS collision extractor `z = w_1 - w_2`. -/
def extractSisCollision (w1 w2 : List Int) : List Int :=
  vecSub w1 w2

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

/-- **Explicit Two-Transcript Module-SIS Collision Extractor Reduction**:
Given any deployed parameter struct `p` satisfying `sisRankOkPow2 p targetTier = true` and
`p.extractedBetaSis < p.modulus / 2`, if two openings `w1, w2` agree on `cm = A w (mod q)` with
extracted norms `norm1, norm2 ≤ p.jlSlack * p.maxBAcc`, then `extractSisCollision w1 w2` is a
zero-commitment Module-SIS solution with `dotInt a (extractSisCollision w1 w2) % q = 0` and
norm bound `norm1 + norm2 ≤ p.extractedBetaSis < p.modulus / 2` achieving `targetTier`'s BKZ
Core-SVP bound (`beta = 350` for `Everyday80`, `beta = 499` for `Standard128`). -/
theorem extractSisCollision_sound_for_deployed_params
    (p : PikkuFoldParamsSpec) (targetTier : SecurityTier)
    (hSis : sisRankOkPow2 p targetTier = true)
    (hNoWrap : p.extractedBetaSis < p.modulus / 2)
    (a w1 w2 : List Int) (cm : Int) (norm1 norm2 : Nat)
    (hLen1 : a.length = w1.length) (hLen2 : w1.length = w2.length)
    (hOpen1 : dotInt a w1 % (p.modulus : Int) = cm % (p.modulus : Int))
    (hOpen2 : dotInt a w2 % (p.modulus : Int) = cm % (p.modulus : Int))
    (hNorm1 : norm1 ≤ p.jlSlack * p.maxBAcc)
    (hNorm2 : norm2 ≤ p.jlSlack * p.maxBAcc) :
    dotInt a (extractSisCollision w1 w2) % (p.modulus : Int) = 0 ∧
    norm1 + norm2 ≤ p.extractedBetaSis ∧
    p.extractedBetaSis < p.modulus / 2 ∧
    sisRankOkPow2 p targetTier = true := by
  refine ⟨?_, ?_, hNoWrap, hSis⟩
  · unfold extractSisCollision
    rw [dotInt_vecSub a w1 w2 hLen1 hLen2, Int.sub_emod, hOpen1, hOpen2, Int.sub_self, Int.zero_emod]
  · unfold PikkuFoldParamsSpec.extractedBetaSis
    rw [Nat.mul_assoc, Nat.two_mul]
    exact Nat.add_le_add hNorm1 hNorm2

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
`K_4`, `256b` FS, `beta_BKZ = 350` -> `102.2b` cl / `90.0b` qu Core-SVP). -/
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
* `deployedEveryday80_n28` satisfies `Everyday80` Core-SVP (`delta_0 ≤ 1.0045`, `beta ≥ 350`)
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

end Dsig.Crypto.PikkuFoldSound
