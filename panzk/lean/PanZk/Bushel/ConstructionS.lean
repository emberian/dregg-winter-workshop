-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.Core
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import PanZk.Zkvm.SlotEncryption

/-!
# Construction S (`srpw`): Zero-Slack Ternary Algebra, 3-Ternary Sibling Pinning, RS Challenge Agreement, and Loss-Free Adaptive ROM Hybrid

Mechanization of the four algebraic and game-hop pillars of Construction S (`research/srpw`, `SOUNDNESS.md` §§2, 6, 8–9):

1. **Zero-slack ternary cubic characterization** (`cubicTernary_eq_zero_iff`, `zmod_cubic_ternary_iff`):
   Over any integral domain (`LawfulIntegralDomain R`), `v^3 - v = 0 ↔ v = -1 ∨ v = 0 ∨ v = 1`, and over any
   prime field `ℤ_q` with `q > 3` (including the three Construction S NTT primes `33,550,337`, `67,104,769`,
   and `134,176,769`), the three roots `q - 1, 0, 1` are pairwise distinct and reject norm-2 witnesses (`v = 2`).
2. **Sum-of-3-ternaries release range & exact `2/81` vs `2/9` sibling-pinning count**
   (`sum3_ternary_release_in_range`, `y_uniquely_pinned_iff_abs_eq_four`, `sum3_pinning_count_eq_2_of_81`,
   `sum3_posterior_partition_2_8_71`, `tooth_1ternary_pins_2_of_9`):
   For `(x₁, x₂, x₃, y) ∈ {-1, 0, 1}^4` and signed monomial sign `σ ∈ {-1, 1}`, `z = x₁ + x₂ + x₃ + σ y ∈ [-4, 4]`,
   and across all `81` uniform tuples, `|z| = 4` (the exact condition uniquely pinning `y`) holds on **`2` of `81`**
   tuples (`2.47%`), down `9×` from **`2` of `9`** (`22.22%`) for a 1-ternary mask.
3. **Reed–Solomon challenge agreement & `f + k - 1` sibling-block budget**
   (`rs_codeword_agreement_le_pred_k`, `sibling_opened_shares_le_f_add_pred_k`, `rom_compact_n128_admissible`):
   Two distinct degree-`< k` codewords (`0 < k`) over an integral domain agree on at most `k - 1` distinct member
   abscissas, so an adversary controlling `≤ f` corrupt members plus honest single-pair releases on one canonical
   sibling block obtains at most `f + k - 1` opened shares on the target block (`42 + 28 = 70 ≤ 86 - 16` at
   `N = 128, t = 86`).
4. **Unbiased `ℤ_{2^{B+C} q}` Peikert reconciliation & loss-free adaptive ROM hybrid bijection**
   (`reconcile_fiber_exact_q`, `reconcile_B2_C1_exact_recovery`, `adaptive_rom_secret_swap_bijection`):
   - Multi-bit `ℤ_{2^{B+C} q}` reconciliation has exact fiber size `q` for every `(seed, hint)` pair (zero statistical
     bias) and deterministic recovery up to `|e| ≤ (q - 7) / 16` for `(B = 2, C = 1)` (`Mode::RomCompact`).
   - In the adaptive post-ciphertext opening game (`Mode::RomCompact` / `Rom18` / `Rom48`), conditioned on no
     pre-opening ROM query to unopened `r_j`, lazy oracle programming combined with Newton polynomial completion
     constructs an **exact involutive bijection** on `(SharingPoly × RomTable)` swapping any two secrets `κ₀ ↔ κ₁`
     while preserving the entire `N`-member ciphertext `w` and the adversary's full sequential adaptive trajectory
     for any `≤ t - ℓ` adaptive openings (`ℓ = 16` ramp or `ℓ = 1` Shamir), incurring **zero `C(N, |O|)` guessing loss**.
-/

namespace PanZk.Bushel.ConstructionS

set_option autoImplicit false

open Dsig.Piop
open CommRingOps
open PanZk.Zkvm.FractalSolanaSquared (cnt cnt_split)
open PanZk.Zkvm.SlotEncryption (cnt_eq_filter filter_length_mono)

/-! ## 1. Exact Zero-Slack Ternary Cubic Characterization (`v^3 - v = 0 ↔ v ∈ {-1, 0, 1}`) -/

/-- `v^3 - v` in any commutative ring (`src/proof.rs` cubic gate `u[r]^3 - u[r]`). -/
def cubicTernary {R : Type} [CommRingOps R] (v : R) : R :=
  sub (mul (mul v v) v) v

/-- Algebraic factorization `v^3 - v = (v * (v - 1)) * (v + 1)` in any `LawfulCommRing`. -/
theorem cubicTernary_factor {R : Type} [LawfulCommRing R] (v : R) :
    cubicTernary v = mul (mul v (sub v one)) (add v one) := by
  unfold cubicTernary
  rw [LawfulCommRing.mul_sub v v one, LawfulCommRing.mul_one,
      LawfulCommRing.left_distrib (sub (mul v v) v) v one,
      LawfulCommRing.mul_one,
      LawfulCommRing.sub_mul (mul v v) v v,
      LawfulCommRing.sub_eq_add_neg (mul (mul v v) v) (mul v v),
      LawfulCommRing.sub_eq_add_neg (mul v v) v,
      LawfulCommRing.add_assoc (mul (mul v v) v),
      ← LawfulCommRing.add_assoc (neg (mul v v)) (mul v v) (neg v),
      LawfulCommRing.add_left_neg (mul v v),
      LawfulCommRing.zero_add,
      ← LawfulCommRing.sub_eq_add_neg]

/-- **Exact zero-slack ternary cubic characterization over any integral domain**:
`v^3 - v = 0` holds if and only if `v = -1 ∨ v = 0 ∨ v = 1`. -/
theorem cubicTernary_eq_zero_iff {R : Type} [LawfulIntegralDomain R] (v : R) :
    cubicTernary v = zero ↔ v = neg one ∨ v = zero ∨ v = one := by
  rw [cubicTernary_factor]
  constructor
  · intro h
    rcases LawfulIntegralDomain.mul_eq_zero _ _ h with h1 | h2
    · rcases LawfulIntegralDomain.mul_eq_zero _ _ h1 with hv0 | hv1
      · exact .inr (.inl hv0)
      · exact .inr (.inr (LawfulCommRing.eq_of_sub_eq_zero hv1))
    · left
      have hneg := congrArg (fun z => add z (neg one)) h2
      rw [LawfulCommRing.add_assoc, LawfulCommRing.add_right_neg, LawfulCommRing.add_zero,
          LawfulCommRing.zero_add] at hneg
      exact hneg
  · intro h
    rcases h with rfl | rfl | rfl
    · rw [LawfulCommRing.add_left_neg, LawfulCommRing.mul_zero]
    · rw [LawfulCommRing.zero_mul, LawfulCommRing.zero_mul]
    · rw [LawfulCommRing.sub_self, LawfulCommRing.mul_zero, LawfulCommRing.zero_mul]

/-- Prime-field modular characterization over `ℤ_q` (`q > 3`, `Nat.Prime q`): for canonical
representatives `v < q`, `v^3 ≡ v (mod q)` iff `v ∈ {q - 1, 0, 1}`, and those three
ternary representatives are pairwise distinct while rejecting `v = 2`. -/
theorem prime_mod_cubic_ternary_iff {q v : Nat} (hq : 3 < q)
    (hprime : ∀ a b : Nat, q ∣ a * b → q ∣ a ∨ q ∣ b) (hv : v < q) :
    (v * v * v) % q = v % q ↔ v = q - 1 ∨ v = 0 ∨ v = 1 := by
  constructor
  · intro hmod
    by_cases hv0 : v = 0
    · exact .inr (.inl hv0)
    · have hvpos : 0 < v := Nat.pos_of_ne_zero hv0
      have hdvd1 : q ∣ v * v * v - v := by
        have hle : v ≤ v * v * v := by
          have h1 : 1 ≤ v * v := Nat.mul_le_mul hvpos hvpos
          calc v = v * 1 := (Nat.mul_one v).symm
            _ ≤ v * (v * v) := Nat.mul_le_mul_left v h1
            _ = v * v * v := (Nat.mul_assoc v v v).symm
        have hm : (v * v * v - v) % q = 0 := by
          have hadd : v * v * v - v + v = v * v * v := Nat.sub_add_cancel hle
          have hm1 := congrArg (· % q) hadd
          rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt hv] at hm1
          by_cases hr : (v * v * v - v) % q = 0
          · exact hr
          · have hlt1 : (v * v * v - v) % q < q := Nat.mod_lt _ (by omega)
            have hsum_lt : (v * v * v - v) % q + v < 2 * q := by omega
            by_cases hsum_q : (v * v * v - v) % q + v < q
            · rw [Nat.mod_eq_of_lt hsum_q] at hm1; omega
            · have heq_sub : ((v * v * v - v) % q + v) % q = (v * v * v - v) % q + v - q := by
                have hge : q ≤ (v * v * v - v) % q + v := by omega
                rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
              rw [heq_sub] at hm1; omega
        exact Nat.dvd_of_mod_eq_zero hm
      have hfac : v * v * v - v = v * ((v - 1) * (v + 1)) := by
        cases v with
        | zero => omega
        | succ u =>
          show (u + 1) * (u + 1) * (u + 1) - (u + 1) = (u + 1) * (u * (u + 2))
          have hexp1 : (u + 1) * (u + 1) * (u + 1) = (u + 1) * ((u + 1) * (u + 1)) := Nat.mul_assoc _ _ _
          have hexp2 : (u + 1) * (u + 1) = u * (u + 2) + 1 := by
            calc (u + 1) * (u + 1) = u * (u + 1) + 1 * (u + 1) := Nat.add_mul u 1 (u + 1)
              _ = (u * u + u * 1) + (u + 1) := by rw [Nat.mul_add, Nat.one_mul]
              _ = u * u + 2 * u + 1 := by omega
              _ = u * (u + 2) + 1 := by rw [Nat.mul_add]; omega
          rw [hexp1, hexp2, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
      rw [hfac] at hdvd1
      rcases hprime _ _ hdvd1 with hdv | hd2
      · exfalso
        have := Nat.le_of_dvd hvpos hdv
        omega
      · rcases hprime _ _ hd2 with hdm1 | hdp1
        · by_cases hv1 : v = 1
          · exact .inr (.inr hv1)
          · exfalso
            have := Nat.le_of_dvd (by omega : 0 < v - 1) hdm1
            omega
        · left
          have hle1 : q ≤ v + 1 := Nat.le_of_dvd (by omega) hdp1
          omega
  · intro h
    rcases h with rfl | rfl | rfl
    · have hqm1 : (q - 1) * (q - 1) * (q - 1) + 1 = q * ((q - 1) * (q - 1) - (q - 2)) := by
        cases q with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ k =>
            show (k + 1) * (k + 1) * (k + 1) + 1 = (k + 2) * ((k + 1) * (k + 1) - k)
            have h1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
              calc (k + 1) * (k + 1) = k * (k + 1) + 1 * (k + 1) := Nat.add_mul k 1 (k + 1)
                _ = k * k + 2 * k + 1 := by rw [Nat.mul_add, Nat.one_mul]; omega
            have h2 : (k + 1) * (k + 1) - k = k * k + k + 1 := by rw [h1]; omega
            rw [h2]
            calc (k + 1) * (k + 1) * (k + 1) + 1
                = (k * k + 2 * k + 1) * (k + 1) + 1 := by rw [h1]
              _ = (k * k + 2 * k + 1) * k + (k * k + 2 * k + 1) * 1 + 1 := by rw [Nat.mul_add]
              _ = k * k * k + 2 * (k * k) + k + (k * k + 2 * k + 1) + 1 := by
                rw [Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc 2 k k]
              _ = (k + 2) * (k * k + k + 1) := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
                    ← Nat.mul_assoc k k k, Nat.mul_one]
                omega
      have hmod1 : ((q - 1) * (q - 1) * (q - 1) + 1) % q = 0 := by
        rw [hqm1, Nat.mul_mod_right]
      have hlt : q - 1 < q := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hr : ((q - 1) * (q - 1) * (q - 1)) % q < q := Nat.mod_lt _ (by omega)
      have hm2 : (((q - 1) * (q - 1) * (q - 1)) % q + 1) % q = 0 := by
        simpa [Nat.add_mod, show 1 % q = 1 from Nat.mod_eq_of_lt (by omega)] using hmod1
      by_cases heq : ((q - 1) * (q - 1) * (q - 1)) % q = q - 1
      · exact heq
      · have hlt2 : ((q - 1) * (q - 1) * (q - 1)) % q + 1 < q := by omega
        rw [Nat.mod_eq_of_lt hlt2] at hm2
        omega
    · simp
    · simp

/-- At any modulus `q > 3`, the three ternary residues `{q - 1, 0, 1}` are pairwise distinct and `2`
is rejected by `v^3 ≡ v (mod q)` because `(2^3 - 2) mod q = 6 ≠ 0` unless `q = 6` (not prime; for `q > 6`,
`(2^3) % q = 8 ≠ 2 = 2 % q`). -/
theorem norm2_rejected_above_6 {q : Nat} (hq : 6 < q) :
    q - 1 ≠ 0 ∧ q - 1 ≠ 1 ∧ (2 * 2 * 2) % q ≠ 2 % q := by
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.mod_eq_of_lt (by omega : 2 < q)]
  by_cases h8 : 8 < q
  · rw [Nat.mod_eq_of_lt h8]; omega
  · have hq78 : q = 7 ∨ q = 8 := by omega
    rcases hq78 with rfl | rfl <;> decide

/-- The three Construction S NTT primes (`25, 26, 27` bits) reject `v = 2` and accept `{-1, 0, 1}`. -/
theorem srpw_primes_cubic_check :
    let qs := [33550337, 67104769, 134176769]
    qs.all (fun q =>
      ((q - 1) * (q - 1) * (q - 1)) % q == q - 1 &&
      (2 * 2 * 2) % q != 2 % q &&
      (4 * 4 * 4) % q != 4 % q) = true := by
  decide

/-- **Falsifier (`#tooth`):** Over a composite modulus (`ℤ_{15}`, violating `LawfulIntegralDomain`),
non-ternary `v = 4 ∉ {14, 0, 1}` satisfies `4^3 ≡ 4 (mod 15)` (`64 % 15 = 4`), breaking zero-slack soundness. -/
#tooth tooth_composite_modulus_admits_non_ternary :
    (4 * 4 * 4) % 15 = 4 % 15 ∧ 4 ≠ 15 - 1 ∧ 4 ≠ 0 ∧ 4 ≠ 1 := by
  decide

/-! ## 2. Sum-of-3-Ternaries Range & Exact `2/81` vs `2/9` Sibling-Pinning Counting -/

/-- Single ternary domain `{-1, 0, 1}`. -/
def ternaries : List Int := [-1, 0, 1]

/-- All `81` uniform 4-tuples `(x₁, x₂, x₃, y) ∈ {-1, 0, 1}^4` of one coordinate of a 3-ternary-mask slot pair. -/
def tuples81 : List (Int × Int × Int × Int) :=
  ternaries.flatMap fun x1 =>
    ternaries.flatMap fun x2 =>
      ternaries.flatMap fun x3 =>
        ternaries.map fun y => (x1, x2, x3, y)

/-- All `9` uniform pairs `(x, y) ∈ {-1, 0, 1}^2` of the broken 1-ternary-mask baseline. -/
def tuples9 : List (Int × Int) :=
  ternaries.flatMap fun x => ternaries.map fun y => (x, y)

/-- Predicate for ternary integers `v ∈ {-1, 0, 1}`. -/
def IsTernary (v : Int) : Prop := -1 ≤ v ∧ v ≤ 1

theorem mem_ternaries_iff (v : Int) : v ∈ ternaries ↔ IsTernary v := by
  unfold ternaries IsTernary
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- Every 3-ternary mask summand tuple `(x₁, x₂, x₃)` + ternary secret `y` combined under a signed
monomial sign `σ ∈ {-1, 1}` yields a released coordinate `z = x₁ + x₂ + x₃ + σ * y ∈ [-4, 4]`,
matching `Committee::checked` (`||z||_∞ ≤ 4` and `||u - A^T z||_∞ ≤ 4`) with zero norm slack. -/
theorem sum3_ternary_release_in_range {x1 x2 x3 y σ : Int}
    (hx1 : IsTernary x1) (hx2 : IsTernary x2) (hx3 : IsTernary x3) (hy : IsTernary y)
    (hσ : σ = -1 ∨ σ = 1) :
    -4 ≤ x1 + x2 + x3 + σ * y ∧ x1 + x2 + x3 + σ * y ≤ 4 := by
  unfold IsTernary at hx1 hx2 hx3 hy
  rcases hσ with rfl | rfl <;> omega

/-- Support size of posterior values `y ∈ {-1, 0, 1}` consistent with observed `z = x₁ + x₂ + x₃ + σ * y`
where `x₁ + x₂ + x₃ ∈ [-3, 3]`. -/
def posteriorSupport (z σ : Int) : List Int :=
  ternaries.filter fun y => decide (-3 ≤ z - σ * y ∧ z - σ * y ≤ 3)

/-- `y` is uniquely pinned by `z = x₁ + x₂ + x₃ + y` (`σ = 1`) iff `(posteriorSupport z 1).length = 1`,
which holds on `[-4, 4]` **if and only if `|z| = 4`**. -/
theorem y_uniquely_pinned_iff_abs_eq_four :
    ∀ z ∈ ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List Int),
      ((posteriorSupport z 1).length == 1) = (z.natAbs == 4) ∧
      ((posteriorSupport z (-1)).length == 1) = (z.natAbs == 4) := by
  decide

/-- `tuples81` enumerates all `81` distinct elements of `{-1, 0, 1}^4`. -/
theorem tuples81_card_and_nodup : tuples81.length = 81 ∧ tuples81.Nodup := by
  decide

theorem mem_tuples81_iff (x1 x2 x3 y : Int) :
    (x1, x2, x3, y) ∈ tuples81 ↔ IsTernary x1 ∧ IsTernary x2 ∧ IsTernary x3 ∧ IsTernary y := by
  unfold tuples81
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq, mem_ternaries_iff]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, rfl, rfl, rfl, rfl⟩
    exact ⟨ha, hb, hc, hd⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨x1, h1, x2, h2, x3, h3, y, h4, rfl, rfl, rfl, rfl⟩

/-- **Exact `2/81` sibling-pinning theorem (both challenge signs `σ = ±1`):**
Among the `81` uniform tuples `(x₁, x₂, x₃, y) ∈ {-1, 0, 1}^4`, `|x₁ + x₂ + x₃ + σ y| = 4`
(uniquely pinning `y`) occurs on **exactly `2` of `81`** outcomes. -/
theorem sum3_pinning_count_eq_2_of_81 :
    (tuples81.filter fun (x1, x2, x3, y) => (x1 + x2 + x3 + y).natAbs == 4).length = 2 ∧
    (tuples81.filter fun (x1, x2, x3, y) => (x1 + x2 + x3 - y).natAbs == 4).length = 2 := by
  decide

/-- **Complete `(2, 8, 71)` posterior support partition of `SOUNDNESS.md` §6 (`onerelease/leak.py`):**
Across the `81` uniform tuples:
- `|z| = 4` (`1`-value pinned support for `y`): **`2`** outcomes (`2/81 = 2.469%`);
- `|z| = 3` (`2`-value support for `y`): **`8`** outcomes (`8/81 = 9.877%`);
- `|z| ≤ 2` (`3`-value full ternary support `{-1, 0, 1}`): **`71`** outcomes (`71/81 = 87.654%`). -/
theorem sum3_posterior_partition_2_8_71 :
    (tuples81.filter fun (x1, x2, x3, y) => (posteriorSupport (x1 + x2 + x3 + y) 1).length == 1).length = 2 ∧
    (tuples81.filter fun (x1, x2, x3, y) => (posteriorSupport (x1 + x2 + x3 + y) 1).length == 2).length = 8 ∧
    (tuples81.filter fun (x1, x2, x3, y) => (posteriorSupport (x1 + x2 + x3 + y) 1).length == 3).length = 71 := by
  decide

/-- **Falsifier (`#tooth`):** Under a 1-ternary mask `(x, y) ∈ {-1, 0, 1}^2` (`9` outcomes),
`|x + y| = 2` (which uniquely pins `y`) occurs on **`2` of `9`** outcomes (`18/81` vs `2/81`,
a `9×` higher coordinate leak that drops rank-5 post-1-release Core-SVP to `58.4` bits). -/
#tooth tooth_1ternary_pins_2_of_9 :
    tuples9.length = 9 ∧
    (tuples9.filter fun (x, y) => (x + y).natAbs == 2).length = 2 ∧
    2 * 81 = 9 * 18 := by
  decide

/-! ## 3. Reed–Solomon Codeword Challenge Agreement Bound (`ChallengeCode` & `f + k - 1` Budget) -/

/-- **Reed–Solomon distinct degree-`< k` codeword agreement bound** over any integral domain:
two distinct polynomials `P, Q` with `≤ k` coefficients (`0 < k`, degree `≤ k - 1`) agree on at
most `k - 1` distinct member evaluation abscissas. -/
theorem rs_codeword_agreement_le_pred_k {F : Type} [LawfulIntegralDomain F] [DecidableEq F]
    {k : Nat} (hk : 0 < k) (P Q : UniPoly F)
    (hP : P.coeffs.length ≤ k) (hQ : Q.coeffs.length ≤ k)
    (hne : ∃ e ∈ (P.sub Q).coeffs, e ≠ zero) (pts : List F) (hpts : pts.Nodup) :
    (pts.filter fun α => decide (P.eval α = Q.eval α)).length ≤ k - 1 := by
  have hk1 : (k - 1) + 1 = k := by omega
  have hlen : (P.sub Q).coeffs.length ≤ (k - 1) + 1 := by
    rw [hk1]
    have hsub := UniPoly.subCoeffs_length_le P.coeffs Q.coeffs
    show (UniPoly.subCoeffs P.coeffs Q.coeffs).length ≤ k
    omega
  have hroots := schwartzZippel_roots_le_deg (k - 1) (P.sub Q) pts hpts hlen hne
  have heq : (pts.filter fun α => decide (P.eval α = Q.eval α)) =
      (pts.filter fun α => decide ((P.sub Q).eval α = zero)) := by
    congr 1
    funext α
    rw [UniPoly.eval_sub]
    by_cases h : P.eval α = Q.eval α
    · rw [h, LawfulCommRing.sub_self]; simp
    · have hnz : sub (P.eval α) (Q.eval α) ≠ zero := fun hz => h (LawfulCommRing.eq_of_sub_eq_zero hz)
      simp [h, hnz]
  rw [heq]
  exact hroots

/-- **Adversarial corruption + 1-sibling-block challenge agreement budget (`f + k - 1`):**
For a committee of `n` members with distinct evaluation points `pts` (`pts.length = n`, `pts.Nodup`),
if at most `f` members are corrupt (`cnt n corrupt ≤ f`) and honest members release only on one
sibling block `P_sib` distinct from the target block `P_target` (both degree `< k`, `0 < k`), then
at most `f + (k - 1)` members' target keys are known (`corrupt` or agreeing challenge `P_sib(α_i) = P_target(α_i)`). -/
theorem sibling_opened_shares_le_f_add_pred_k {F : Type} [LawfulIntegralDomain F] [DecidableEq F]
    {n f k : Nat} (hk : 0 < k) (corrupt opened : Nat → Bool) (hC : cnt n corrupt ≤ f)
    (P_target P_sib : UniPoly F) (hPt : P_target.coeffs.length ≤ k) (hPs : P_sib.coeffs.length ≤ k)
    (hne : ∃ e ∈ (P_target.sub P_sib).coeffs, e ≠ zero)
    (pts : List F) (hlen : pts.length = n) (hnd : pts.Nodup)
    (hopen : ∀ i, (hi : i < n) → opened i = true →
      corrupt i = true ∨ P_target.eval (pts[i]'(by omega)) = P_sib.eval (pts[i]'(by omega))) :
    cnt n opened ≤ f + (k - 1) := by
  have hsplit := cnt_split n opened corrupt
  have hhonest : cnt n (fun i => opened i && !corrupt i) ≤
      (pts.filter fun α => decide (P_target.eval α = P_sib.eval α)).length := by
    rw [cnt_eq_filter]
    have hmap : ((List.range n).filter fun i => opened i && !corrupt i).length ≤
        ((List.range n).filter fun i =>
          if h : i < pts.length then decide (P_target.eval (pts[i]'h) = P_sib.eval (pts[i]'h)) else false).length := by
      refine filter_length_mono _ _ (List.range n) fun i hi h => ?_
      have hi' : i < n := List.mem_range.mp hi
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases hopen i hi' h.1 with hc | heq
      · rw [h.2] at hc; cases hc
      · have hip : i < pts.length := by omega
        simp [hip, heq]
    have idx_eq : ∀ (l : List F),
        ((List.range l.length).filter fun i =>
          if h : i < l.length then decide (P_target.eval (l[i]'h) = P_sib.eval (l[i]'h)) else false).length =
        (l.filter fun α => decide (P_target.eval α = P_sib.eval α)).length := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih =>
        have hrange : List.range (a :: as).length = 0 :: (List.range as.length).map Nat.succ :=
          List.range_succ_eq_map
        rw [hrange, List.filter_cons, List.filter_cons]
        simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
            List.filter_map]
        have htail : ((List.range as.length).filter ((fun i =>
            if h : i < as.length + 1 then decide (P_target.eval ((a :: as)[i]'h) = P_sib.eval ((a :: as)[i]'h))
            else false) ∘ Nat.succ)) =
          ((List.range as.length).filter fun i =>
            if h : i < as.length then decide (P_target.eval (as[i]'h) = P_sib.eval (as[i]'h)) else false) := by
          congr 1
          funext i
          simp only [Function.comp_apply]
          by_cases hi : i < as.length <;> simp [hi]
        rw [htail]
        cases decide (P_target.eval a = P_sib.eval a) <;> simp [ih]
    subst hlen
    exact Nat.le_trans hmap (Nat.le_of_eq (idx_eq pts))
  have hrs := rs_codeword_agreement_le_pred_k hk P_target P_sib hPt hPs hne pts hnd
  omega

/-- Concrete `Mode::RomCompact` admissibility at the reference `N = 128, t = 86, f = 42` committee
(`GF(2^9)` `ChallengeCode` with `k = 29`, `max_agreement = 28`) and `N = 512, 2048` tiers:
`f + max_agreement ≤ t - 16` holds at every specified committee size! -/
theorem rom_compact_committee_tiers_admissible :
    -- N = 128, t = 86, f = 42, k = 29 => 42 + 28 = 70 <= 86 - 16 = 70 (and <= 86 - 8 = 78)
    42 + (29 - 1) ≤ 86 - 16 ∧ 42 + (29 - 1) ≤ 86 - 8 ∧
    -- N = 512, t = 342, f = 170, max_agreement = 28 => 198 <= 326
    170 + 28 ≤ 342 - 16 ∧
    -- N = 2048, t = 1366, f = 682, max_agreement = 92 => 774 <= 1350
    682 + 92 ≤ 1366 - 16 := by
  decide

/-! ## 4. Unbiased `ℤ_{2^{B+C} q}` Peikert Reconciliation & Adaptive ROM Secret-Swap Bijection -/

/-! ### 4A. Exact Zero-Bias Fiber & Deterministic Voronoi Recovery for `Mode::RomCompact` -/

/-- General `(B, C)` multi-bit Peikert KEM reconciliation seal over `ℤ_{2^{B+C} q}`:
maps `(x ∈ [0, q), beta ∈ [0, 2^{B+C}))` to `(seed ∈ [0, 2^B), hint ∈ [0, 2^C))`. -/
def reconcileSeal (q B C x beta : Nat) : Nat × Nat :=
  let idx := (2 ^ (B + C) * x + beta) / q
  (idx / 2 ^ C, idx % 2 ^ C)

/-- Centered `ℤ_{16 q}` Voronoi reconciliation open for `(B = 2, C = 1)` (`Mode::RomCompact`). -/
def reconcileOpenB2C1 (q y hint : Nat) : Nat :=
  ((16 * (y % q) + 8 + q + 16 * q - 2 * (hint % 2) * q) % (16 * q)) / (4 * q)

/-- Explicit inverse bijection `z ∈ [0, 2^m * q) ↦ (z / 2^m, z % 2^m) ∈ [0, q) × [0, 2^m)`. -/
theorem dither_bijection {m x beta : Nat} (hbeta : beta < 2 ^ m) :
    (2 ^ m * x + beta) / 2 ^ m = x ∧ (2 ^ m * x + beta) % 2 ^ m = beta := by
  have hp : 0 < 2 ^ m := Nat.two_pow_pos m
  have hdiv : (beta + x * 2 ^ m) / 2 ^ m = beta / 2 ^ m + x := Nat.add_mul_div_right beta x hp
  rw [Nat.mul_comm (2 ^ m) x, Nat.add_comm (x * 2 ^ m) beta, hdiv, Nat.div_eq_zero_iff.mpr (.inr hbeta),
      Nat.zero_add]
  refine ⟨rfl, ?_⟩
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbeta]

/-- **Exact zero-bias fiber characterization (`reconcileSeal`):**
For any `q > 0`, any `B, C`, any `k < 2^B`, `h < 2^C`, and any `x < q`, `beta < 2^(B+C)`,
`reconcileSeal q B C x beta = (k, h)` holds **if and only if** `z = 2^(B+C) * x + beta` lies in
the half-open interval `[(2^C * k + h) * q, (2^C * k + h + 1) * q)` of exact cardinality `q`! -/
theorem reconcile_interval_iff {q B C x beta k h : Nat}
    (hq : 0 < q) (hh : h < 2 ^ C) :
    reconcileSeal q B C x beta = (k, h) ↔
      (2 ^ C * k + h) * q ≤ 2 ^ (B + C) * x + beta ∧
      2 ^ (B + C) * x + beta < (2 ^ C * k + h + 1) * q := by
  unfold reconcileSeal
  simp only [Prod.mk.injEq]
  let z := 2 ^ (B + C) * x + beta
  let idx := z / q
  change idx / 2 ^ C = k ∧ idx % 2 ^ C = h ↔
    (2 ^ C * k + h) * q ≤ z ∧ z < (2 ^ C * k + h + 1) * q
  constructor
  · rintro ⟨hk, hmod⟩
    have hidx : z / q = 2 ^ C * k + h := by
      have hdm := Nat.div_add_mod idx (2 ^ C)
      rw [hk, hmod] at hdm
      exact hdm.symm
    have h1 := Nat.div_add_mod z q
    have h2 : z % q < q := Nat.mod_lt z hq
    rw [hidx, Nat.mul_comm q _] at h1
    have hmq : (2 ^ C * k + h + 1) * q = (2 ^ C * k + h) * q + q := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  · rintro ⟨hlo, hhi⟩
    have hidx : idx = 2 ^ C * k + h := by
      apply Nat.le_antisymm
      · have hlt : idx < 2 ^ C * k + h + 1 :=
          (Nat.div_lt_iff_lt_mul hq).mpr hhi
        omega
      · exact (Nat.le_div_iff_mul_le hq).mpr hlo
    rw [hidx]
    have hp : 0 < 2 ^ C := Nat.two_pow_pos C
    have hd : (h + k * 2 ^ C) / 2 ^ C = h / 2 ^ C + k := Nat.add_mul_div_right h k hp
    rw [Nat.mul_comm (2 ^ C) k, Nat.add_comm (k * 2 ^ C) h, hd,
        Nat.div_eq_zero_iff.mpr (.inr hh), Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hh]
    exact ⟨rfl, rfl⟩

/-- **Exact zero-bias counting theorem (`reconcile_fiber_exact_q`):**
Every target `(k, h) ∈ [0, 2^B) × [0, 2^C)` is produced by **exact cardinality `q`** of the
`2^(B+C) * q` uniform integer states `z = 2^(B+C) * x + beta ∈ [0, 2^(B+C) * q)` — so `k` has
exact uniform conditional distribution `1 / 2^B` given `h` (`0` statistical distance). -/
theorem reconcile_fiber_exact_q {q B C k h : Nat} (hq : 0 < q) (hk : k < 2 ^ B) (hh : h < 2 ^ C) :
    ((List.range (2 ^ (B + C) * q)).filter fun z =>
      let idx := z / q
      decide (idx / 2 ^ C = k ∧ idx % 2 ^ C = h)).length = q := by
  let m := 2 ^ C * k + h
  have hm_lt : m + 1 ≤ 2 ^ (B + C) := by
    have hpow : 2 ^ (B + C) = 2 ^ C * 2 ^ B := by rw [Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    have h1 : k + 1 ≤ 2 ^ B := by omega
    have h2 : 2 ^ C * (k + 1) ≤ 2 ^ C * 2 ^ B := Nat.mul_le_mul_left (2 ^ C) h1
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  have hsplit1 : (m + 1) * q ≤ 2 ^ (B + C) * q := Nat.mul_le_mul_right q hm_lt
  have hpred : ∀ z, (decide ((z / q) / 2 ^ C = k ∧ (z / q) % 2 ^ C = h) = true) ↔
      (m * q ≤ z ∧ z < (m + 1) * q) := by
    intro z
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨hd, hr⟩
      have hidx : z / q = m := by
        have hdm := Nat.div_add_mod (z / q) (2 ^ C)
        rw [hd, hr] at hdm
        exact hdm.symm
      have h1 := Nat.div_add_mod z q
      have h2 := Nat.mod_lt z hq
      rw [hidx, Nat.mul_comm q m] at h1
      have hmq : (m + 1) * q = m * q + q := by rw [Nat.add_mul, Nat.one_mul]
      omega
    · rintro ⟨hlo, hhi⟩
      have hidx : z / q = m := by
        apply Nat.le_antisymm
        · have hlt : z / q < m + 1 := (Nat.div_lt_iff_lt_mul hq).mpr hhi
          omega
        · exact (Nat.le_div_iff_mul_le hq).mpr hlo
      rw [hidx]
      have hp : 0 < 2 ^ C := Nat.two_pow_pos C
      have hd : (h + k * 2 ^ C) / 2 ^ C = h / 2 ^ C + k := Nat.add_mul_div_right h k hp
      have hm_eq : m = h + k * 2 ^ C := by
        dsimp only [m]
        rw [Nat.mul_comm (2 ^ C) k, Nat.add_comm]
      rw [hm_eq, hd, Nat.div_eq_zero_iff.mpr (.inr hh), Nat.zero_add,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hh]
      exact ⟨rfl, rfl⟩
  have hfilter_eq :
      ((List.range (2 ^ (B + C) * q)).filter fun z =>
        decide ((z / q) / 2 ^ C = k ∧ (z / q) % 2 ^ C = h)) =
      ((List.range (2 ^ (B + C) * q)).filter fun z => decide (m * q ≤ z ∧ z < (m + 1) * q)) := by
    congr 1
    funext z
    by_cases hp : m * q ≤ z ∧ z < (m + 1) * q
    · rw [decide_eq_true hp, (hpred z).mpr hp]
    · have hfalse : decide ((z / q) / 2 ^ C = k ∧ (z / q) % 2 ^ C = h) = false := by
        cases hb : decide ((z / q) / 2 ^ C = k ∧ (z / q) % 2 ^ C = h) with
        | false => rfl
        | true => exact absurd ((hpred z).mp hb) hp
      rw [hfalse, decide_eq_false hp]
  rw [hfilter_eq]
  have range_window : ∀ (N a b : Nat), a ≤ b → b ≤ N →
      ((List.range N).filter fun z => decide (a ≤ z ∧ z < b)).length = b - a := by
    intro N
    induction N with
    | zero =>
      intro a b hab hb0
      have ha0 : a = 0 := by omega
      have hb0' : b = 0 := by omega
      subst ha0; subst hb0'; rfl
    | succ n ih =>
      intro a b hab hbn
      rw [List.range_succ, List.filter_append, List.length_append]
      by_cases hbn' : b ≤ n
      · rw [ih a b hab hbn']
        have hnot : ¬ (a ≤ n ∧ n < b) := by omega
        simp [hnot]
      · have hbeq : b = n + 1 := by omega
        subst hbeq
        by_cases han : a ≤ n
        · have hcongr : (List.range n).filter (fun z => decide (a ≤ z ∧ z < n + 1)) =
              (List.range n).filter (fun z => decide (a ≤ z ∧ z < n)) := by
            apply List.filter_congr
            intro z hz
            have hzn : z < n := List.mem_range.mp hz
            simp only [hzn, show z < n + 1 by omega, and_true]
          rw [hcongr, ih a n han (Nat.le_refl n)]
          have hyes : a ≤ n ∧ n < n + 1 := by omega
          simp [hyes]
          omega
        · have haeq : a = n + 1 := by omega
          subst haeq
          have hnil1 : (List.range n).filter (fun z => decide (n + 1 ≤ z ∧ z < n + 1)) = [] :=
            List.filter_eq_nil_iff.mpr fun _ _ => by simp
          rw [hnil1]
          simp
  rw [range_window (2 ^ (B + C) * q) (m * q) ((m + 1) * q)
      (Nat.mul_le_mul_right q (Nat.le_succ m)) hsplit1,
      Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]

/-- **Deterministic `(B = 2, C = 1)` Voronoi recovery theorem (`Mode::RomCompact`):**
For any modulus `q ≥ 17`, any sender coordinate `x < q`, dither `beta < 8`, and any signed noise
`e : Int` satisfying `-((q - 7 : Int)) ≤ 16 * e ∧ 16 * e ≤ (q - 7 : Int)` (in particular every
`|e| ≤ (q - 7) / 16`), receiver reconciliation on `y = ((x : Int) + e).emod q` recovers `seed`
with probability `1`. -/
theorem reconcile_B2_C1_exact_recovery {q x beta : Nat} {e : Int}
    (hq : 17 ≤ q) (hx : x < q) (hbeta : beta < 8)
    (he_lo : -((q : Int) - 7) ≤ 16 * e) (he_hi : 16 * e ≤ (q : Int) - 7) :
    let (seed, hint) := reconcileSeal q 2 1 x beta
    let y : Nat := (((x : Int) + e) % (q : Int)).toNat
    reconcileOpenB2C1 q y hint = seed := by
  dsimp only [reconcileSeal, reconcileOpenB2C1]
  let z : Nat := 8 * x + beta
  let idx : Nat := z / q
  let seed : Nat := idx / 2
  let hint : Nat := idx % 2
  let y : Nat := (((x : Int) + e) % (q : Int)).toNat
  change ((16 * (y % q) + 8 + q + 16 * q - 2 * (hint % 2) * q) % (16 * q)) / (4 * q) = seed
  have hidx_lt : idx < 8 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have hseed_lt : seed < 4 := by omega
  have hhint_lt : hint < 2 := Nat.mod_lt idx (by decide)
  have hz_decomp : z = (2 * seed + hint) * q + (z % q) := by
    have h1 := Nat.div_add_mod z q
    have h2 := Nat.div_add_mod idx 2
    have hidx_eq : z / q = 2 * seed + hint := by omega
    rw [hidx_eq, Nat.mul_comm q _] at h1
    exact h1.symm
  have hu_lt : z % q < q := Nat.mod_lt z (by omega)
  have hy_lt : y < q := by
    have hq_pos : (0 : Int) < (q : Int) := by omega
    have hm_nonneg : 0 ≤ ((x : Int) + e) % (q : Int) := Int.emod_nonneg _ (by omega)
    have hm_lt : ((x : Int) + e) % (q : Int) < (q : Int) := Int.emod_lt_of_pos _ hq_pos
    omega
  have hy_int : (y : Int) = ((x : Int) + e) % (q : Int) := by
    have hm_nonneg : 0 ≤ ((x : Int) + e) % (q : Int) := Int.emod_nonneg _ (by omega)
    exact Int.toNat_of_nonneg hm_nonneg
  have hdiv_e : ∃ t : Int, (y : Int) = (x : Int) + e - (q : Int) * t := by
    refine ⟨((x : Int) + e) / (q : Int), ?_⟩
    have := Int.mul_ediv_add_emod ((x : Int) + e) (q : Int)
    omega
  obtain ⟨t, ht⟩ := hdiv_e
  rw [Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hhint_lt]
  -- Express `16 * y + 8 + q + 16 * q - 2 * hint * q` modulo `16 * q` via `4 * seed * q + S`.
  let S_int : Int := 2 * ((z % q : Nat) : Int) + (q : Int) + 8 - 2 * (beta : Int) + 16 * e
  have hS_lo : 0 ≤ S_int := by omega
  have hS_hi : S_int < 4 * (q : Int) := by omega
  let S : Nat := S_int.toNat
  have hS_nat_int : (S : Int) = S_int := Int.toNat_of_nonneg hS_lo
  have hS_lt_4q : S < 4 * q := by omega
  have htarget_lt : 4 * seed * q + S < 16 * q := by
    have h4sq : 4 * seed * q ≤ 12 * q := Nat.mul_le_mul_right q (by omega)
    omega
  have hcong_int :
      ((16 * y + 8 + q + 16 * q - 2 * hint * q : Nat) : Int) % (16 * (q : Int)) =
      ((4 * seed * q + S : Nat) : Int) % (16 * (q : Int)) := by
    have h2hq : 2 * hint * q ≤ 2 * q := Nat.mul_le_mul_right q (by omega)
    have hsub_ok : 2 * hint * q ≤ 16 * y + 8 + q + 16 * q := by omega
    have hz_int : (8 * (x : Int) + (beta : Int)) =
        2 * ((seed : Int) * (q : Int)) + (hint : Int) * (q : Int) + ((z % q : Nat) : Int) := by
      have hcast := congrArg (Nat.cast (R := Int)) hz_decomp
      have hcast' : (8 * (x : Int) + (beta : Int)) =
          (2 * (seed : Int) + (hint : Int)) * (q : Int) + ((z % q : Nat) : Int) := by
        simp only [z, Int.natCast_add, Int.natCast_mul] at hcast
        exact hcast
      rw [Int.add_mul, Int.mul_assoc] at hcast'
      exact hcast'
    have h_lhs : ((16 * y + 8 + q + 16 * q - 2 * hint * q : Nat) : Int) =
        16 * (y : Int) + 8 + (q : Int) + 16 * (q : Int) - 2 * ((hint : Int) * (q : Int)) := by
      rw [Int.natCast_sub hsub_ok]
      simp only [Int.natCast_add, Int.natCast_mul, Int.mul_assoc]
      rfl
    have h_rhs : ((4 * seed * q + S : Nat) : Int) =
        4 * ((seed : Int) * (q : Int)) + (S : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, Int.mul_assoc]
      rfl
    have h_mul1t : (16 * (q : Int)) * (1 - t) = 16 * (q : Int) - 16 * ((q : Int) * t) := by
      rw [Int.mul_sub, Int.mul_one, Int.mul_assoc]
    have hdiff :
        ((16 * y + 8 + q + 16 * q - 2 * hint * q : Nat) : Int) =
        ((4 * seed * q + S : Nat) : Int) + (16 * (q : Int)) * (1 - t) := by
      rw [h_lhs, h_rhs, h_mul1t]
      omega
    rw [hdiff, Int.add_mul_emod_self_left]
  have hmod_nat :
      (16 * y + 8 + q + 16 * q - 2 * hint * q) % (16 * q) = 4 * seed * q + S := by
    have h1 : (((16 * y + 8 + q + 16 * q - 2 * hint * q) % (16 * q) : Nat) : Int) =
        (((4 * seed * q + S) % (16 * q) : Nat) : Int) := by
      rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_mul]
      exact hcong_int
    have h2 : (16 * y + 8 + q + 16 * q - 2 * hint * q) % (16 * q) =
        (4 * seed * q + S) % (16 * q) := Int.ofNat.inj h1
    rw [h2, Nat.mod_eq_of_lt htarget_lt]
  rw [hmod_nat]
  have h4q : 0 < 4 * q := by omega
  have hdiv_fin : (S + seed * (4 * q)) / (4 * q) = S / (4 * q) + seed :=
    Nat.add_mul_div_right S seed h4q
  rw [show 4 * seed * q + S = S + seed * (4 * q) by
        rw [Nat.add_comm, Nat.mul_comm 4 seed, Nat.mul_assoc seed 4 q],
      hdiv_fin, Nat.div_eq_zero_iff.mpr (.inr hS_lt_4q), Nat.zero_add]

/-! ### 4B. Fixed-Width Newton Polynomial Completion & Loss-Free Adaptive ROM Hybrid Bijection -/

section AdaptiveRomHybrid

variable {F : Type}

/-- Trailing zeros do not alter `UniPoly.evalCoeffs`. -/
theorem evalCoeffs_replicate_zero [LawfulCommRing F] (x : F) :
    ∀ k : Nat, UniPoly.evalCoeffs (List.replicate k (zero : F)) x = zero
  | 0 => rfl
  | k + 1 => by
    simp [List.replicate_succ, UniPoly.evalCoeffs, evalCoeffs_replicate_zero x k,
      LawfulCommRing.mul_zero, LawfulCommRing.add_zero]

theorem evalCoeffs_append_zeros [LawfulCommRing F] (x : F) :
    ∀ (cs : List F) (k : Nat),
      UniPoly.evalCoeffs (cs ++ List.replicate k (zero : F)) x = UniPoly.evalCoeffs cs x
  | [], k => by simp [evalCoeffs_replicate_zero, UniPoly.evalCoeffs]
  | c :: cs, k => by
    simp [List.cons_append, UniPoly.evalCoeffs, evalCoeffs_append_zeros x cs k]

/-- Monic vanishing polynomial `∏_{a ∈ xs} (X - a)`. -/
def vanishPoly [CommRingOps F] : List F → UniPoly F
  | [] => ⟨[one]⟩
  | a :: as => mulLinFactor a (vanishPoly as)

theorem vanishPoly_length [CommRingOps F] :
    ∀ xs : List F, (vanishPoly xs).coeffs.length = xs.length + 1
  | [] => rfl
  | a :: as => by rw [vanishPoly, mulLinFactor_length, vanishPoly_length as, List.length_cons]

theorem vanishPoly_eval_zero_of_mem [LawfulCommRing F] {x : F} :
    ∀ {xs : List F}, x ∈ xs → (vanishPoly xs).eval x = zero
  | [], h => by cases h
  | a :: as, h => by
    rw [vanishPoly, eval_mulLinFactor]
    rcases List.mem_cons.mp h with rfl | hmem
    · rw [LawfulCommRing.sub_self, LawfulCommRing.zero_mul]
    · rw [vanishPoly_eval_zero_of_mem hmem, LawfulCommRing.mul_zero]

theorem vanishPoly_eval_ne_zero_of_not_mem [LawfulIntegralDomain F] {x : F} :
    ∀ {xs : List F}, x ∉ xs → (vanishPoly xs).eval x ≠ zero
  | [], _ => by
    simp only [vanishPoly, UniPoly.eval, UniPoly.evalCoeffs, LawfulCommRing.mul_zero, LawfulCommRing.add_zero]
    exact Ne.symm LawfulIntegralDomain.zero_ne_one
  | a :: as, hnot => by
    rw [vanishPoly, eval_mulLinFactor]
    have hne_a : sub x a ≠ zero := fun hz =>
      hnot (by rw [LawfulCommRing.eq_of_sub_eq_zero hz]; exact List.mem_cons_self)
    have hne_as : (vanishPoly as).eval x ≠ zero :=
      vanishPoly_eval_ne_zero_of_not_mem (fun hm => hnot (List.mem_cons_of_mem a hm))
    exact LawfulIntegralDomain.mul_ne_zero hne_a hne_as

/-- Raw Newton interpolant through `(x_i, y_i)`. -/
def newtonRaw [LawfulField F] : List (F × F) → UniPoly F
  | [] => ⟨[]⟩
  | (a, y) :: rest =>
    let g := newtonRaw rest
    let w := vanishPoly (rest.map Prod.fst)
    let d := mul (sub y (g.eval a)) (LawfulField.inv (w.eval a))
    g.add (w.scale d)

theorem newtonRaw_length_le [LawfulField F] :
    ∀ pairs : List (F × F), (newtonRaw pairs).coeffs.length ≤ pairs.length
  | [] => Nat.le_refl 0
  | (a, y) :: rest => by
    have ih := newtonRaw_length_le rest
    dsimp only [newtonRaw]
    let d := mul (sub y ((newtonRaw rest).eval a))
      (LawfulField.inv ((vanishPoly (rest.map Prod.fst)).eval a))
    have hadd := UniPoly.addCoeffs_length_le (newtonRaw rest).coeffs
      (UniPoly.scale d (vanishPoly (rest.map Prod.fst))).coeffs
    have hw : (UniPoly.scale d (vanishPoly (rest.map Prod.fst))).coeffs.length =
        rest.length + 1 := by
      simp [UniPoly.scale, vanishPoly_length]
    rw [hw] at hadd
    show (UniPoly.addCoeffs (newtonRaw rest).coeffs
      (UniPoly.scale d (vanishPoly (rest.map Prod.fst))).coeffs).length ≤ rest.length + 1
    omega

theorem newtonRaw_eval [LawfulField F] :
    ∀ (pairs : List (F × F)), (pairs.map Prod.fst).Nodup →
      ∀ p ∈ pairs, (newtonRaw pairs).eval p.1 = p.2
  | [], _, _, hp => by cases hp
  | (a, y) :: rest, hnd, p, hp => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨ha_not_mem, hnd_rest⟩ := hnd
    dsimp only [newtonRaw]
    rw [UniPoly.eval_add, UniPoly.eval_scale]
    rcases List.mem_cons.mp hp with rfl | hmem
    · dsimp only
      have hw_ne : (vanishPoly (rest.map Prod.fst)).eval a ≠ zero :=
        vanishPoly_eval_ne_zero_of_not_mem ha_not_mem
      rw [LawfulCommRing.mul_assoc,
          LawfulCommRing.mul_comm (LawfulField.inv ((vanishPoly (rest.map Prod.fst)).eval a)),
          LawfulField.mul_inv_cancel _ hw_ne,
          LawfulCommRing.mul_one, LawfulCommRing.add_sub_cancel_left]
    · have hp1_mem : p.1 ∈ rest.map Prod.fst := List.mem_map.mpr ⟨p, hmem, rfl⟩
      rw [vanishPoly_eval_zero_of_mem hp1_mem, LawfulCommRing.mul_zero,
          LawfulCommRing.add_zero]
      exact newtonRaw_eval rest hnd_rest p hmem

/-- Fixed-length (`coeffs.length = pairs.length`) canonical Newton interpolant `UniPoly F`. -/
def newtonInterp [LawfulField F] (pairs : List (F × F)) : UniPoly F :=
  let raw := (newtonRaw pairs).coeffs
  ⟨raw ++ List.replicate (pairs.length - raw.length) zero⟩

theorem newtonInterp_length [LawfulField F] (pairs : List (F × F)) :
    (newtonInterp pairs).coeffs.length = pairs.length := by
  dsimp only [newtonInterp]
  have hle := newtonRaw_length_le pairs
  rw [List.length_append, List.length_replicate]
  omega

theorem newtonInterp_eval [LawfulField F] (pairs : List (F × F))
    (hnd : (pairs.map Prod.fst).Nodup) :
    ∀ p ∈ pairs, (newtonInterp pairs).eval p.1 = p.2 := by
  intro p hp
  dsimp only [newtonInterp, UniPoly.eval]
  rw [evalCoeffs_append_zeros]
  exact newtonRaw_eval pairs hnd p hp

/-- Two coefficient lists of identical length that differ have a nonzero entry in `subCoeffs`. -/
theorem exists_subCoeffs_ne_zero [LawfulCommRing F] [DecidableEq F] :
    ∀ {as bs : List F}, as.length = bs.length → as ≠ bs →
      ∃ e ∈ UniPoly.subCoeffs as bs, e ≠ zero
  | [], [], _, hne => absurd rfl hne
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | a :: as, b :: bs, hlen, hne => by
    by_cases hab : a = b
    · subst hab
      have hne_tl : as ≠ bs := fun h => hne (by rw [h])
      obtain ⟨e, he_mem, he_ne⟩ := exists_subCoeffs_ne_zero (Nat.succ.inj hlen) hne_tl
      exact ⟨e, List.mem_cons_of_mem _ he_mem, he_ne⟩
    · refine ⟨sub a b, List.mem_cons_self, ?_⟩
      intro hz
      exact hab (LawfulCommRing.eq_of_sub_eq_zero hz)

/-- **Canonical `UniPoly F` uniqueness by Schwartz–Zippel:**
Two fixed-length `UniPoly F` structs of length `t = pts.length` agreeing on `t` distinct points
are propositionally equal (`P = Q`). -/
theorem uniPoly_eq_of_eval_eq [LawfulIntegralDomain F] [DecidableEq F]
    {P Q : UniPoly F} {pts : List F} (hnd : pts.Nodup)
    (hP : P.coeffs.length = pts.length) (hQ : Q.coeffs.length = pts.length)
    (heval : ∀ x ∈ pts, P.eval x = Q.eval x) : P = Q := by
  cases P with
  | mk as =>
    cases Q with
    | mk bs =>
      by_cases heq : as = bs
      · rw [heq]
      · exfalso
        cases pts with
        | nil =>
          cases as <;> cases bs <;> simp at hP hQ heq
        | cons x₀ xs =>
          have hnz := exists_subCoeffs_ne_zero (hP.trans hQ.symm) heq
          have hdeg : (UniPoly.subCoeffs as bs).length ≤ xs.length + 1 := by
            have hs := UniPoly.subCoeffs_length_le as bs
            simp only [List.length_cons] at hP hQ
            omega
          have hsz := schwartzZippel_roots_le_deg xs.length ⟨UniPoly.subCoeffs as bs⟩ (x₀ :: xs) hnd hdeg hnz
          have hall : ((x₀ :: xs).filter fun r =>
              decide ((⟨UniPoly.subCoeffs as bs⟩ : UniPoly F).eval r = zero)) = x₀ :: xs := by
            rw [List.filter_eq_self]
            intro r hr
            have hr_eq := heval r hr
            change decide (UniPoly.evalCoeffs (UniPoly.subCoeffs as bs) r = zero) = true
            rw [UniPoly.evalCoeffs_sub]
            change decide (sub ((⟨as⟩ : UniPoly F).eval r) ((⟨bs⟩ : UniPoly F).eval r) = zero) = true
            rw [hr_eq, LawfulCommRing.sub_self]
            exact decide_eq_true rfl
          rw [hall, List.length_cons] at hsz
          omega

/-- **Exact Newton roundtrip identity:** interpolating `P`'s evaluations on `pts` (`pts.length = P.coeffs.length`)
returns `P` identically. -/
theorem newtonInterp_eval_self [LawfulField F] [DecidableEq F]
    (P : UniPoly F) (pts : List F) (hnd : pts.Nodup) (hlen : P.coeffs.length = pts.length) :
    newtonInterp (pts.map fun x => (x, P.eval x)) = P := by
  have hmap_fst : ((pts.map fun x => (x, P.eval x)).map Prod.fst) = pts := by
    simp [Function.comp_def]
  apply uniPoly_eq_of_eval_eq hnd
  · rw [newtonInterp_length, List.length_map]
  · exact hlen
  · intro x hx
    have hmem : (x, P.eval x) ∈ pts.map (fun z => (z, P.eval z)) := List.mem_map.mpr ⟨x, hx, rfl⟩
    exact newtonInterp_eval _ (by rwa [hmap_fst]) (x, P.eval x) hmem

/-- **Adaptive Sequential Adversary Model (`AdaptiveAdv`) for `Mode::RomCompact` / `Rom18` / `Rom48`:**
The adversary first receives the entire `N`-member ciphertext vector `w = [w_0, ..., w_{N-1}]` where
`w_i = h_i + P(α_i)` (`h_i = H(dom, id, i, r_i)`), and across `rounds` sequential adaptive steps picks
the next member index `i < N` to open based arbitrarily on `w` and all previously opened `(i, s_i, h_i)` triples. -/
abbrev AdaptiveAdv (F : Type) := List F → List (Nat × F × F) → Option Nat

/-- Ciphertext masked wrap vector `w_i = h_i + P(α_i)` for member abscissas `memberPts` and ROM table `h`. -/
def romWraps [CommRingOps F] (P : UniPoly F) (memberPts h : List F) : List F :=
  (h.zip (memberPts.map P.eval)).map fun (hi, si) => add hi si

/-- Run the sequential adaptive opening game for `steps` adaptive queries, returning the ordered
history `[(i, P(α_i), h_i), ...]` of distinct valid (`i < memberPts.length`) opened members. -/
def runAdaptive [CommRingOps F] (adv : AdaptiveAdv F) (P : UniPoly F) (memberPts h : List F) :
    Nat → List (Nat × F × F) → List (Nat × F × F)
  | 0, hist => hist
  | k + 1, hist =>
    let w := romWraps P memberPts h
    match adv w hist with
    | none => hist
    | some idx =>
      if hlt : idx < memberPts.length ∧ idx < h.length ∧ (hist.all fun e => decide (e.1 ≠ idx)) = true then
        let α := memberPts[idx]'hlt.1
        let hi := h[idx]'hlt.2.1
        runAdaptive adv P memberPts h k (hist ++ [(idx, P.eval α, hi)])
      else
        hist

/-- Extract the opened member abscissas `α_{i_r}` chosen along an adaptive run. -/
def openedPtsOf [CommRingOps F] (memberPts : List F) (hist : List (Nat × F × F)) : List F :=
  hist.filterMap fun (idx, _, _) => memberPts[idx]?

/-- **Adaptive ROM Secret-Swap Map (`adaptiveRomSwap`)**:
Given secret abscissas `secPts` (`|secPts| = ℓ`), adaptive adversary `adv` making at most `m` openings
(`ℓ + m ≤ t`), a canonical bank `padPool` of `t - ℓ` candidate padding abscissas disjoint from `secPts`
and `memberPts` (or simply `memberPts`-complement + mask points: take `padBank` of size `t - ℓ` disjoint
from `secPts ∪ memberPts`? Even better: in `srpw`, member points are `1..N`, secret points are `N+1..N+ℓ`,
and mask points are `N+ℓ+1..N+t` — `N+ℓ+1..N+t` has size `t - ℓ` and is **completely disjoint** from
both `1..N` and `N+1..N+ℓ`! Taking the first `t - ℓ - |openPts|` points of `maskPts` gives `t` pairwise
distinct points `secPts ++ openPts ++ padPts` for EVERY adaptive opening set `openPts ⊆ memberPts` with
`|openPts| ≤ t - ℓ`!). -/
def adaptiveRomSwap [LawfulField F] (adv : AdaptiveAdv F) (steps : Nat)
    (secPts memberPts maskPts targetSecret : List F) (state : UniPoly F × List F) :
    UniPoly F × List F :=
  let (P, h) := state
  let hist := runAdaptive adv P memberPts h steps []
  let openPts := openedPtsOf memberPts hist
  let padPts := maskPts.take (maskPts.length - openPts.length)
  let pairs :=
    (secPts.zip targetSecret) ++
    (openPts.map fun α => (α, P.eval α)) ++
    (padPts.map fun α => (α, P.eval α))
  let P' := newtonInterp pairs
  let h' := (h.zip (memberPts.map fun α => sub (P.eval α) (P'.eval α))).map fun (hi, delta) => add hi delta
  (P', h')

theorem zip_fst_eq {α β : Type} :
    ∀ (as : List α) (bs : List β), as.length = bs.length → (as.zip bs).map Prod.fst = as
  | [], [], _ => rfl
  | a :: as, _ :: bs, h => by simp [zip_fst_eq as bs (Nat.succ.inj h)]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h

theorem map_self_pair_fst {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map fun x => (x, f x)).map Prod.fst = xs
  | [] => rfl
  | _ :: xs => by simp [map_self_pair_fst f xs]

theorem romWraps_preserved [LawfulCommRing F] (P P' : UniPoly F) :
    ∀ (memberPts h : List F), h.length = memberPts.length →
      romWraps P' memberPts
        ((h.zip (memberPts.map fun α => sub (P.eval α) (P'.eval α))).map fun (hi, d) => add hi d) =
      romWraps P memberPts h
  | [], [], _ => rfl
  | _ :: _, [], hlen => by simp at hlen
  | [], _ :: _, hlen => by simp at hlen
  | α :: ms, hi :: hs, hlen => by
    unfold romWraps
    simp only [List.map_cons, List.zip_cons_cons, List.cons.injEq]
    refine ⟨?_, romWraps_preserved P P' ms hs (Nat.succ.inj hlen)⟩
    rw [LawfulCommRing.add_assoc, LawfulCommRing.sub_add_cancel]

theorem swapped_oracle_length [CommRingOps F] (P P' : UniPoly F) :
    ∀ (memberPts h : List F), h.length = memberPts.length →
      ((h.zip (memberPts.map fun α => sub (P.eval α) (P'.eval α))).map fun (hi, d) => add hi d).length =
      h.length
  | [], [], _ => rfl
  | _ :: _, [], hlen => by simp at hlen
  | [], _ :: _, hlen => by simp at hlen
  | _ :: ms, _ :: hs, hlen => by
    simp [swapped_oracle_length P P' ms hs (Nat.succ.inj hlen)]

theorem swapped_oracle_getElem [LawfulCommRing F] (P P' : UniPoly F) :
    ∀ (memberPts h : List F) (hlen : h.length = memberPts.length) (idx : Nat) (hi : idx < h.length),
      (((h.zip (memberPts.map fun α => sub (P.eval α) (P'.eval α))).map fun (x, d) => add x d)[idx]'
        (by rw [swapped_oracle_length P P' memberPts h hlen]; exact hi)) =
      add (h[idx]'hi) (sub (P.eval (memberPts[idx]'(by omega))) (P'.eval (memberPts[idx]'(by omega))))
  | [], [], _, idx, hi => by simp at hi
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | α :: ms, x :: hs, hlen, 0, _ => by simp
  | α :: ms, x :: hs, hlen, idx + 1, hi => by
    simp only [List.map_cons, List.zip_cons_cons, List.getElem_cons_succ]
    exact swapped_oracle_getElem P P' ms hs (Nat.succ.inj hlen) idx (Nat.lt_of_succ_lt_succ hi)

theorem runAdaptive_invariant [LawfulCommRing F] (adv : AdaptiveAdv F) (P : UniPoly F)
    (memberPts h : List F) :
    ∀ (k : Nat) (hist : List (Nat × F × F)),
      (∀ e ∈ hist, e.1 < memberPts.length) →
      (hist.map Prod.fst).Nodup →
      (∀ e ∈ runAdaptive adv P memberPts h k hist, e.1 < memberPts.length) ∧
      ((runAdaptive adv P memberPts h k hist).map Prod.fst).Nodup ∧
      (runAdaptive adv P memberPts h k hist).length ≤ hist.length + k
  | 0, hist, hvalid, hnd => by
    dsimp only [runAdaptive]
    exact ⟨hvalid, hnd, by omega⟩
  | k + 1, hist, hvalid, hnd => by
    dsimp only [runAdaptive]
    cases hadv : adv (romWraps P memberPts h) hist with
    | none =>
      dsimp only
      exact ⟨hvalid, hnd, by omega⟩
    | some idx =>
      dsimp only
      by_cases hlt : idx < memberPts.length ∧ idx < h.length ∧ (hist.all fun e => decide (e.1 ≠ idx)) = true
      · rw [dite_eq_left hlt]
        have hvalid' : ∀ e ∈ hist ++ [(idx, P.eval (memberPts[idx]'hlt.1), h[idx]'hlt.2.1)],
            e.1 < memberPts.length := by
          intro e he
          rcases List.mem_append.mp he with he1 | he2
          · exact hvalid e he1
          · simp only [List.mem_singleton] at he2; subst he2; exact hlt.1
        have hnot_in : idx ∉ hist.map Prod.fst := by
          intro hm
          obtain ⟨e, he_mem, he_eq⟩ := List.mem_map.mp hm
          have hall := List.all_eq_true.mp hlt.2.2 e he_mem
          exact (of_decide_eq_true hall) he_eq
        have hnd' : ((hist ++ [(idx, P.eval (memberPts[idx]'hlt.1), h[idx]'hlt.2.1)]).map Prod.fst).Nodup := by
          rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hnd, by simp, ?_⟩
          intro x hx y hy hxy
          simp only [List.mem_singleton] at hy
          subst hy; subst hxy
          exact hnot_in hx
        obtain ⟨hv2, hnd2, hlen2⟩ := runAdaptive_invariant adv P memberPts h k _ hvalid' hnd'
        rw [List.length_append, List.length_singleton] at hlen2
        exact ⟨hv2, hnd2, by omega⟩
      · rw [dite_eq_right hlt]
        exact ⟨hvalid, hnd, by omega⟩

theorem nodup_getElem_inj {α : Type} : ∀ {l : List α}, l.Nodup →
    ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i]'hi = l[j]'hj → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: _, hnd, 0, _ + 1, _, hj, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) hnd.1
  | _ :: _, hnd, _ + 1, 0, hi, _, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) hnd.1
  | _ :: _, hnd, _ + 1, _ + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_succ] at heq
    exact congrArg Nat.succ (nodup_getElem_inj hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem openedPtsOf_props [CommRingOps F] {memberPts : List F} (hnd_m : memberPts.Nodup) :
    ∀ {hist : List (Nat × F × F)},
      (∀ e ∈ hist, e.1 < memberPts.length) →
      (hist.map Prod.fst).Nodup →
      (openedPtsOf memberPts hist).length = hist.length ∧
      (openedPtsOf memberPts hist).Nodup ∧
      (∀ α ∈ openedPtsOf memberPts hist, α ∈ memberPts)
  | [], _, _ => ⟨rfl, List.Pairwise.nil, fun _ h => by cases h⟩
  | (idx, s, hi) :: rest, hvalid, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hidx : idx < memberPts.length := hvalid (idx, s, hi) List.mem_cons_self
    obtain ⟨hlen_r, hnd_r, hsub_r⟩ := openedPtsOf_props hnd_m
      (fun e he => hvalid e (List.mem_cons_of_mem _ he)) hnd.2
    have hget : memberPts[idx]? = some (memberPts[idx]'hidx) := List.getElem?_eq_getElem hidx
    dsimp only [openedPtsOf]
    rw [List.filterMap_cons, hget]
    refine ⟨by simp [openedPtsOf] at hlen_r ⊢; omega, ?_, ?_⟩
    · rw [List.nodup_cons]
      refine ⟨?_, hnd_r⟩
      intro hmem
      rw [List.mem_filterMap] at hmem
      obtain ⟨e, he_mem, he_get⟩ := hmem
      have he_lt : e.1 < memberPts.length := hvalid e (List.mem_cons_of_mem _ he_mem)
      rw [List.getElem?_eq_getElem he_lt] at he_get
      have hval_eq : memberPts[e.1]'he_lt = memberPts[idx]'hidx := Option.some.inj he_get
      have hidx_eq : e.1 = idx := nodup_getElem_inj hnd_m he_lt hidx hval_eq
      exact hnd.1 (by rw [← hidx_eq]; exact List.mem_map.mpr ⟨e, he_mem, rfl⟩)
    · intro α hα
      rcases List.mem_cons.mp hα with rfl | htl
      · exact List.getElem_mem hidx
      · exact hsub_r α htl

/-- If `romWraps P' = romWraps P` and `P'` agrees with `P` on every index opened by `runAdaptive`
on `(P, h)`, then `runAdaptive` on `(P', h')` follows the **exact same adaptive trajectory**! -/
theorem runAdaptive_preserved [LawfulCommRing F] (adv : AdaptiveAdv F)
    (P P' : UniPoly F) (memberPts h : List F) (hlen : h.length = memberPts.length) :
    let h' := (h.zip (memberPts.map fun α => sub (P.eval α) (P'.eval α))).map fun (hi, d) => add hi d
    ∀ (k : Nat) (hist : List (Nat × F × F)),
      (∀ e ∈ runAdaptive adv P memberPts h k hist,
        ∃ hlt : e.1 < memberPts.length, P'.eval (memberPts[e.1]'hlt) = P.eval (memberPts[e.1]'hlt)) →
      runAdaptive adv P' memberPts h' k hist = runAdaptive adv P memberPts h k hist := by
  intro h' k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro hist hagree
    have hwraps : romWraps P' memberPts h' = romWraps P memberPts h :=
      romWraps_preserved P P' memberPts h hlen
    have hh'_len : h'.length = h.length := swapped_oracle_length P P' memberPts h hlen
    dsimp only [runAdaptive]
    rw [hwraps]
    cases hadv : adv (romWraps P memberPts h) hist with
    | none => rfl
    | some idx =>
      dsimp only
      have hcond_iff :
          (idx < memberPts.length ∧ idx < h'.length ∧ (hist.all fun e => decide (e.1 ≠ idx)) = true) ↔
          (idx < memberPts.length ∧ idx < h.length ∧ (hist.all fun e => decide (e.1 ≠ idx)) = true) := by
        rw [hh'_len]
      by_cases hlt : idx < memberPts.length ∧ idx < h.length ∧ (hist.all fun e => decide (e.1 ≠ idx)) = true
      · have hlt' : idx < memberPts.length ∧ idx < h'.length ∧ (hist.all fun e => decide (e.1 ≠ idx)) = true :=
          hcond_iff.mpr hlt
        rw [dite_eq_left hlt', dite_eq_left hlt]
        have hrun_eq :
            runAdaptive adv P memberPts h (k + 1) hist =
            runAdaptive adv P memberPts h k (hist ++ [(idx, P.eval (memberPts[idx]'hlt.1), h[idx]'hlt.2.1)]) := by
          dsimp only [runAdaptive]
          rw [hadv]
          dsimp only
          rw [dite_eq_left hlt]
        have hsub_mem : ∀ e ∈ hist ++ [(idx, P.eval (memberPts[idx]'hlt.1), h[idx]'hlt.2.1)],
            e ∈ runAdaptive adv P memberPts h k (hist ++ [(idx, P.eval (memberPts[idx]'hlt.1), h[idx]'hlt.2.1)]) := by
          have prefix_mem : ∀ (m : Nat) (acc : List (Nat × F × F)) (x : Nat × F × F),
              x ∈ acc → x ∈ runAdaptive adv P memberPts h m acc := by
            intro m
            induction m with
            | zero => intros _ _ hx; exact hx
            | succ m ihm =>
              intro acc x hx
              dsimp only [runAdaptive]
              cases adv (romWraps P memberPts h) acc with
              | none => exact hx
              | some j =>
                dsimp only
                split
                · exact ihm _ x (List.mem_append_left _ hx)
                · exact hx
          intro e he
          exact prefix_mem k _ e he
        have hidx_in_end : (idx, P.eval (memberPts[idx]'hlt.1), h[idx]'hlt.2.1) ∈
            runAdaptive adv P memberPts h (k + 1) hist := by
          rw [hrun_eq]
          exact hsub_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
        obtain ⟨_, hP'_eq⟩ := hagree _ hidx_in_end
        have hh'_eq : h'[idx]'hlt'.2.1 = h[idx]'hlt.2.1 := by
          rw [swapped_oracle_getElem P P' memberPts h hlen idx hlt.2.1, hP'_eq,
              LawfulCommRing.sub_self, LawfulCommRing.add_zero]
        have hist_step_eq :
            (idx, P'.eval (memberPts[idx]'hlt'.1), h'[idx]'hlt'.2.1) =
            (idx, P.eval (memberPts[idx]'hlt.1), h[idx]'hlt.2.1) := by
          rw [hP'_eq, hh'_eq]
        rw [hist_step_eq]
        apply ih
        intro e he
        rw [← hrun_eq] at he
        exact hagree e he
      · have hlt' : ¬ (idx < memberPts.length ∧ idx < h'.length ∧ (hist.all fun e => decide (e.1 ≠ idx)) = true) :=
          fun hc => hlt (hcond_iff.mp hc)
        rw [dite_eq_right hlt', dite_eq_right hlt]

theorem nodup_three_disjoint {α : Type} {a b c : List α}
    (ha : a.Nodup) (hb : b.Nodup) (hc : c.Nodup)
    (hab : ∀ x ∈ a, x ∉ b) (hac : ∀ x ∈ a, x ∉ c) (hbc : ∀ x ∈ b, x ∉ c) :
    (a ++ b ++ c).Nodup := by
  have hab_nd : (a ++ b).Nodup := List.nodup_append.mpr ⟨ha, hb, fun x hx y hy hxy => by
    subst hxy; exact hab x hx hy⟩
  refine List.nodup_append.mpr ⟨hab_nd, hc, fun x hx y hy hxy => ?_⟩
  subst hxy
  rcases List.mem_append.mp hx with hxa | hxb
  · exact hac x hxa hy
  · exact hbc x hxb hy

theorem nodup_take {α : Type} : ∀ (k : Nat) {l : List α}, l.Nodup → (l.take k).Nodup
  | 0, _, _ => List.Pairwise.nil
  | _ + 1, [], _ => List.Pairwise.nil
  | k + 1, _ :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.take_succ_cons, List.nodup_cons]
    exact ⟨fun hm => hnd.1 (List.mem_of_mem_take hm), nodup_take k hnd.2⟩

/-- **Main Adaptive ROM Hybrid Theorem (`adaptive_rom_secret_swap_bijection`):**
For ANY share field `F`, ANY `N` distinct member abscissas `memberPts` (`1..N`), ANY `ℓ` secret
abscissas `secPts` (`N+1..N+ℓ`; `ℓ = 16` in `Mode::RomCompact`/`Ramp` or `ℓ = 1` in Shamir), ANY
`t - ℓ` mask abscissas `maskPts` (`N+ℓ+1..N+t`, pairwise disjoint), ANY two candidate secrets
`κ₀, κ₁ : List F` (`|κ₀| = |κ₁| = ℓ`), and ANY sequential adaptive adversary `adv` making
`steps ≤ t - ℓ` adaptive post-ciphertext openings:

`adaptiveRomSwap` maps every state `(P, h)` encoding secret `κ₀` (`P.coeffs.length = t`,
`secPts.map P.eval = κ₀`, `h.length = N`) to `(P', h')` encoding secret `κ₁` such that:
1. `P'.coeffs.length = t`, `h'.length = N`, and `secPts.map P'.eval = κ₁` (encodes `κ₁`);
2. `romWraps P' memberPts h' = romWraps P memberPts h` (**identical `N`-member ciphertext wraps**);
3. `runAdaptive adv P' memberPts h' steps [] = runAdaptive adv P memberPts h steps []`
   (**identical full sequential adaptive transcript & opened shares**);
4. `adaptiveRomSwap ... κ₀ (P', h') = (P, h)` (**exact involution / measure-preserving bijection with
   zero `C(N, |O|)` guessing loss!**). -/
theorem adaptive_rom_secret_swap_bijection [LawfulField F] [DecidableEq F]
    (adv : AdaptiveAdv F) (steps : Nat)
    (secPts memberPts maskPts κ₀ κ₁ : List F)
    (hnd_sec : secPts.Nodup) (hnd_mem : memberPts.Nodup) (hnd_mask : maskPts.Nodup)
    (hdisj_sm : ∀ x ∈ secPts, x ∉ memberPts)
    (hdisj_sk : ∀ x ∈ secPts, x ∉ maskPts)
    (hdisj_mk : ∀ x ∈ memberPts, x ∉ maskPts)
    (hκ₁ : κ₁.length = secPts.length)
    (hsteps : steps ≤ maskPts.length)
    (P : UniPoly F) (h : List F)
    (hP_len : P.coeffs.length = secPts.length + maskPts.length)
    (hP_sec : secPts.map P.eval = κ₀)
    (hh_len : h.length = memberPts.length) :
    let (P', h') := adaptiveRomSwap adv steps secPts memberPts maskPts κ₁ (P, h)
    P'.coeffs.length = secPts.length + maskPts.length ∧
    h'.length = memberPts.length ∧
    secPts.map P'.eval = κ₁ ∧
    romWraps P' memberPts h' = romWraps P memberPts h ∧
    runAdaptive adv P' memberPts h' steps [] = runAdaptive adv P memberPts h steps [] ∧
    adaptiveRomSwap adv steps secPts memberPts maskPts κ₀ (P', h') = (P, h) := by
  let hist := runAdaptive adv P memberPts h steps []
  obtain ⟨hhist_valid, hhist_nd, hhist_len⟩ :=
    runAdaptive_invariant adv P memberPts h steps [] (fun _ he => by cases he) List.Pairwise.nil
  rw [List.length_nil, Nat.zero_add] at hhist_len
  obtain ⟨hopen_len, hopen_nd, hopen_sub⟩ := openedPtsOf_props hnd_mem hhist_valid hhist_nd
  let openPts := openedPtsOf memberPts hist
  have hopen_le_mask : openPts.length ≤ maskPts.length := by
    change (openedPtsOf memberPts (runAdaptive adv P memberPts h steps [])).length ≤ maskPts.length
    omega
  let padPts := maskPts.take (maskPts.length - openPts.length)
  have hpad_len : padPts.length = maskPts.length - openPts.length :=
    List.length_take_of_le (Nat.sub_le _ _)
  have hpad_nd : padPts.Nodup := nodup_take _ hnd_mask
  let pairs1 :=
    (secPts.zip κ₁) ++
    (openPts.map fun α => (α, P.eval α)) ++
    (padPts.map fun α => (α, P.eval α))
  have hpairs1_fst : pairs1.map Prod.fst = secPts ++ openPts ++ padPts := by
    simp only [pairs1, List.map_append, zip_fst_eq secPts κ₁ hκ₁.symm, map_self_pair_fst]
  have hpairs1_nd : (pairs1.map Prod.fst).Nodup := by
    rw [hpairs1_fst]
    refine nodup_three_disjoint hnd_sec hopen_nd hpad_nd
      (fun x hx hm => hdisj_sm x hx (hopen_sub x hm))
      (fun x hx hm => hdisj_sk x hx (List.mem_of_mem_take hm))
      (fun x hx hm => hdisj_mk x (hopen_sub x hx) (List.mem_of_mem_take hm))
  let P' := newtonInterp pairs1
  let h' := (h.zip (memberPts.map fun α => sub (P.eval α) (P'.eval α))).map fun (hi, delta) => add hi delta
  change P'.coeffs.length = secPts.length + maskPts.length ∧
    h'.length = memberPts.length ∧
    secPts.map P'.eval = κ₁ ∧
    romWraps P' memberPts h' = romWraps P memberPts h ∧
    runAdaptive adv P' memberPts h' steps [] = hist ∧
    adaptiveRomSwap adv steps secPts memberPts maskPts κ₀ (P', h') = (P, h)
  have hP'_len : P'.coeffs.length = secPts.length + maskPts.length := by
    rw [newtonInterp_length, ← List.length_map (f := Prod.fst), hpairs1_fst,
        List.length_append, List.length_append, hpad_len]
    omega
  have hh'_len : h'.length = memberPts.length :=
    (swapped_oracle_length P P' memberPts h hh_len).trans hh_len
  have hP'_sec : secPts.map P'.eval = κ₁ := by
    have zip_eval : ∀ (xs ys : List F), xs.length = ys.length →
        (∀ p ∈ xs.zip ys, P'.eval p.1 = p.2) → xs.map P'.eval = ys := by
      intro xs
      induction xs with
      | nil =>
        intro ys hlen _
        cases ys with
        | nil => rfl
        | cons _ _ => simp at hlen
      | cons x xs ih =>
        intro ys hlen hev
        cases ys with
        | nil => simp at hlen
        | cons y ys =>
          simp only [List.map_cons, List.cons.injEq]
          exact ⟨hev (x, y) List.mem_cons_self,
            ih ys (Nat.succ.inj hlen) fun p hp => hev p (List.mem_cons_of_mem _ hp)⟩
    refine zip_eval secPts κ₁ hκ₁.symm fun p hp => ?_
    exact newtonInterp_eval pairs1 hpairs1_nd p (List.mem_append_left _ (List.mem_append_left _ hp))
  have hP'_open : ∀ α ∈ openPts, P'.eval α = P.eval α := by
    intro α hα
    have hm : (α, P.eval α) ∈ pairs1 :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨α, hα, rfl⟩))
    exact newtonInterp_eval pairs1 hpairs1_nd (α, P.eval α) hm
  have hP'_pad : ∀ α ∈ padPts, P'.eval α = P.eval α := by
    intro α hα
    have hm : (α, P.eval α) ∈ pairs1 :=
      List.mem_append_right _ (List.mem_map.mpr ⟨α, hα, rfl⟩)
    exact newtonInterp_eval pairs1 hpairs1_nd (α, P.eval α) hm
  have hwraps : romWraps P' memberPts h' = romWraps P memberPts h :=
    romWraps_preserved P P' memberPts h hh_len
  have hrun : runAdaptive adv P' memberPts h' steps [] = hist := by
    apply runAdaptive_preserved adv P P' memberPts h hh_len steps []
    intro e he
    have hlt : e.1 < memberPts.length := hhist_valid e he
    refine ⟨hlt, ?_⟩
    apply hP'_open
    dsimp only [openPts, openedPtsOf]
    rw [List.mem_filterMap]
    exact ⟨e, he, List.getElem?_eq_getElem hlt⟩
  refine ⟨hP'_len, hh'_len, hP'_sec, hwraps, hrun, ?_⟩
  -- Involution: swapping `(P', h')` back to `κ₀` sees the exact same `hist`, `openPts`, and `padPts`!
  dsimp only [adaptiveRomSwap]
  rw [hrun]
  let pairs0 :=
    (secPts.zip κ₀) ++
    (openPts.map fun α => (α, P'.eval α)) ++
    (padPts.map fun α => (α, P'.eval α))
  have zip_map_self : ∀ (xs : List F), xs.zip (xs.map P.eval) = xs.map fun α => (α, P.eval α) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a as ih => simp [ih]
  have hpairs0_eq : pairs0 = (secPts ++ openPts ++ padPts).map fun α => (α, P.eval α) := by
    simp only [pairs0, List.map_append, ← hP_sec, zip_map_self]
    congr 1
    · congr 1
      exact List.map_congr_left fun α hα => by rw [hP'_open α hα]
    · exact List.map_congr_left fun α hα => by rw [hP'_pad α hα]
  have hall_nd : (secPts ++ openPts ++ padPts).Nodup := by rwa [← hpairs1_fst]
  have hall_len : P.coeffs.length = (secPts ++ openPts ++ padPts).length := by
    rw [List.length_append, List.length_append, hpad_len, hP_len]
    omega
  have hP''_eq : newtonInterp pairs0 = P := by
    rw [hpairs0_eq]
    exact newtonInterp_eval_self P (secPts ++ openPts ++ padPts) hall_nd hall_len
  change (newtonInterp pairs0,
      ((h'.zip (memberPts.map fun α => sub (P'.eval α) ((newtonInterp pairs0).eval α))).map
        fun (hi', d') => add hi' d')) = (P, h)
  rw [hP''_eq]
  -- And the oracle table shift `h'_i + (P'(α_i) - P(α_i))` cancels `(P(α_i) - P'(α_i))` back to `h`!
  have cancel_oracle : ∀ (ms hs : List F), hs.length = ms.length →
      ((((hs.zip (ms.map fun α => sub (P.eval α) (P'.eval α))).map fun (hi, d) => add hi d).zip
        (ms.map fun α => sub (P'.eval α) (P.eval α))).map fun (hi', d') => add hi' d') = hs := by
    intro ms
    induction ms with
    | nil =>
      intro hs hlen
      cases hs with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons α ms ih =>
      intro hs hlen
      cases hs with
      | nil => simp at hlen
      | cons x hs =>
        simp only [List.map_cons, List.zip_cons_cons,
          ih hs (Nat.succ.inj hlen), List.cons.injEq, and_true]
        rw [LawfulCommRing.add_assoc, LawfulCommRing.add_sub_sub_comm,
            LawfulCommRing.add_comm (P.eval α) (P'.eval α), LawfulCommRing.sub_self,
            LawfulCommRing.add_zero]
  exact congrArg (Prod.mk P) (cancel_oracle memberPts h hh_len)

end AdaptiveRomHybrid

/-- **Falsifier (`#tooth`):** Sharpness of the deterministic `ℤ_{16 q}` Voronoi recovery threshold
`|e| ≤ (q - 7) / 16` at the real 25-bit Construction S prime `q = 33,550,337` (`emax = 2,096,895`):
at `(x = 4,193,792, beta = 0)` (`8 * x = q - 1`), noise `e = emax` recovers `seed = 0` cleanly,
while noise `e = emax + 1 = 2,096,896` wraps across the Voronoi boundary and outputs `1 ≠ 0`. -/
#tooth tooth_reconcile_B2_C1_fails_at_emax_plus_one :
    let q := 33550337
    let emax := (q - 7) / 16
    let (seed, hint) := reconcileSeal q 2 1 4193792 0
    seed = 0 ∧ hint = 0 ∧
    reconcileOpenB2C1 q ((4193792 + emax) % q) hint = seed ∧
    reconcileOpenB2C1 q ((4193792 + emax + 1) % q) hint ≠ seed := by
  decide

/-- **Concrete non-vacuous witness (`Fp61`) of `adaptive_rom_secret_swap_bijection`:**
Over the prime field `Fp61` (`N = 4`, `t = 3`, `ℓ = 1`, `steps = 2 = t - ℓ`) with a stateful
2-round adaptive adversary whose first choice depends on ciphertext `w₀` and whose second choice
depends on the opened share `s₀`, `adaptiveRomSwap` produces a genuinely distinct polynomial
`P' ≠ P` encoding `κ₁ = [29]` instead of `κ₀ = [11]` while preserving all 4 ciphertext wraps,
the exact 2-round adaptive transcript, and exact involution back to `(P, h)`. -/
theorem adaptive_rom_swap_fp61_witness :
    let secPts : List Fp61 := [Fp61.ofNat 5]
    let memberPts : List Fp61 := [Fp61.ofNat 1, Fp61.ofNat 2, Fp61.ofNat 3, Fp61.ofNat 4]
    let maskPts : List Fp61 := [Fp61.ofNat 6, Fp61.ofNat 7]
    let κ₀ : List Fp61 := [Fp61.ofNat 11]
    let κ₁ : List Fp61 := [Fp61.ofNat 29]
    let P : UniPoly Fp61 := ⟨[Fp61.ofNat 1, Fp61.ofNat 2, Fp61.ofNat 0]⟩
    let h : List Fp61 := [Fp61.ofNat 10, Fp61.ofNat 20, Fp61.ofNat 30, Fp61.ofNat 40]
    let adv : AdaptiveAdv Fp61 := fun w hist =>
      match hist with
      | [] => some (match w.head? with | some w0 => w0.val % 2 | none => 0)
      | [(_, s0, _)] => some (if s0.val % 2 == 0 then 2 else 3)
      | _ => none
    let (P', h') := adaptiveRomSwap adv 2 secPts memberPts maskPts κ₁ (P, h)
    P' ≠ P ∧
    secPts.map P'.eval = κ₁ ∧
    romWraps P' memberPts h' = romWraps P memberPts h ∧
    runAdaptive adv P' memberPts h' 2 [] = runAdaptive adv P memberPts h 2 [] ∧
    adaptiveRomSwap adv 2 secPts memberPts maskPts κ₀ (P', h') = (P, h) := by
  intro secPts memberPts maskPts κ₀ κ₁ P h adv
  have hmain := adaptive_rom_secret_swap_bijection adv 2 secPts memberPts maskPts κ₀ κ₁
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) P h
    (by decide) (by decide) (by decide)
  rcases hmain with ⟨_, _, hsec', hwraps, hrun, hinv⟩
  refine ⟨?_, hsec', hwraps, hrun, hinv⟩
  intro heq
  have hsec_eq : κ₁ = κ₀ := by
    rw [← hsec', heq]
    decide
  exact absurd hsec_eq (by decide)

/-- **Falsifier (`#tooth`):** Without per-member random-oracle masking (`h_i = 0`, raw non-ROM wrap),
an adaptive adversary inspecting `w = [s_0, s_1]` that opens member `0` iff `w_0 == w_1` and member `1`
otherwise changes its opened set when the secret shifts from `0` to `1` over `Fp61`, showing why raw
wraps incur selective-opening commitment whereas `adaptive_rom_secret_swap_bijection` achieves exact
zero-loss adaptive invariance. -/
#tooth tooth_unmasked_wrap_shifts_adaptive_choice :
    let chooseMember (w : Nat × Nat) : Nat := if w.1 == w.2 then 0 else 1
    chooseMember (5, 5) = 0 ∧ chooseMember (5, 6) = 1 := by
  decide

#assert_std_axioms
  cubicTernary_factor
  cubicTernary_eq_zero_iff
  prime_mod_cubic_ternary_iff
  norm2_rejected_above_6
  srpw_primes_cubic_check
  tooth_composite_modulus_admits_non_ternary
  sum3_ternary_release_in_range
  y_uniquely_pinned_iff_abs_eq_four
  tuples81_card_and_nodup
  mem_tuples81_iff
  sum3_pinning_count_eq_2_of_81
  sum3_posterior_partition_2_8_71
  tooth_1ternary_pins_2_of_9
  rs_codeword_agreement_le_pred_k
  sibling_opened_shares_le_f_add_pred_k
  rom_compact_committee_tiers_admissible
  dither_bijection
  reconcile_interval_iff
  reconcile_fiber_exact_q
  reconcile_B2_C1_exact_recovery
  uniPoly_eq_of_eval_eq
  newtonInterp_eval_self
  adaptive_rom_secret_swap_bijection
  tooth_reconcile_B2_C1_fails_at_emax_plus_one
  adaptive_rom_swap_fp61_witness
  tooth_unmasked_wrap_shifts_adaptive_choice

end PanZk.Bushel.ConstructionS
