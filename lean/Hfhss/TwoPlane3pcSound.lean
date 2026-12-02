import Hfhss.AuthenticatedShares
import Hfhss.SettlementSoundness
import Hfhss.RnsTruncation
import Hfhss.DarkPouw
import Hfhss.WeightRandomizer
import Hfhss.GdnChunk

/-!
# Low-Round Two-Plane 3PC Soundness, Parallel-Prefix GDN Scan, & 2-Step Newton `rsqrt`

Mechanizes three core security and correctness pillars of the two-plane `Zm = F_p61 × F_m61`
three-party computation engine (`crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc/{ring.rs, ringmpc.rs, rnsgates.rs, rnsspline.rs}`):

1. **Zero-Divisor MAC Cryptanalysis on `Zm = Z_{p61} × Z_{m61}` & `Ext2` Repair**:
   - `product_ring_scalar_mac_zero_divisor_bound` & `scalar_mac_zero_divisor_forgery`:
     Proves that under naive componentwise scalar MACs `mac = (α_1 * x_1, α_2 * x_2)` over
     `Zm = Z_{p61} × Z_{m61}`, any zero-divisor deviation `(0, δ_2)` (`δ_2 ≠ 0`) passes plane 1
     with probability `1` (all `p61` keys) and plane 2 with probability `1 / m61`, giving exact
     forgery probability `1 / m61 ≈ 2^-61` (and NOT `1 / (p61 * m61) ≈ 2^-122`).
   - `ext2_product_mac_sound`:
     Authenticating over `Ext2(p61) × Ext2(m61)` (two independent base-field MAC tags per plane)
     bounds EVERY nonzero `(δ_1, δ_2) ≠ (0, 0)` — including both zero-divisors `(0, δ_2)` and
     `(δ_1, 0)` — to forgery probability `≤ max(p61^-2, m61^-2) = p61^-2 < 2^-121`.
   - `gl2_coupled_mac_sound`:
     Over a common prime field `F` (such as `Fp61`), authenticating a pair `(x_1, x_2) ∈ F^2` with
     a secret `2×2` key matrix bounds every nonzero `(δ_1, δ_2) ≠ (0, 0)` to `≤ |F|^-2` (`< 2^-121`).
2. **Parallel-Prefix GDN Scan Equivalence (`gdn_prefix_scan_eq_sequential`)**:
   - Models affine state transitions `S_t = A_t S_{t-1} + B_t` over any ring `R` (`AffineStep R d k`).
   - Proves strict associativity `(A_2, B_2) ∘ (A_1, B_1) = (A_2 A_1, A_2 B_1 + B_2)` (`affine_step_assoc`),
     exact equivalence of ANY binary scan tree (balanced binary tree, Blelloch, Hillis-Steele) to
     sequential `for ti in 0..t` execution (`gdn_prefix_scan_eq_sequential`), exact algebraic match
     to the Gated DeltaNet recurrence `A_t = α_t (I - β_t k_t k_t^T), B_t = β_t k_t v_t^T`
     (`gdn_affine_step_matches_delta_rule`), and `⌈log_2 T⌉` depth of balanced trees (`balanced_tree_depth_le_ceil_log2`).
3. **2-Step Newton `rsqrt` Quadratic Convergence Enclosure**:
   - Proves exact algebraic error recurrences `newton_rel_err_step` (`ε_{k+1} = ε_k^2 (3 - ε_k) / 2`)
     and `newton_residual_step` (`1 - x y_{k+1}^2 = (1 - x y_k^2)^2 (3 + (1 - x y_k^2)) / 4`).
   - Proves over any ordered field `K`:
     - for one-sided seed `0 ≤ ε_0 ≤ 2^-7`: `0 ≤ ε_2 ≤ (3/2)^3 ε_0^4 < 2^-26` and `0 ≤ 1 - x y_2^2 < 2^-25`;
     - for two-sided seed `|ε_0| ≤ 2^-7`: `0 ≤ ε_2 < 2^-26` and `0 ≤ 1 - x y_2^2 < 2^-25`;
     - for residual seed `|1 - x y_0^2| ≤ 2^-7`: `0 ≤ 1 - x y_2^2 ≤ (3/2)^3 (1 - x y_0^2)^4 < 2^-26`.
-/

namespace Hfhss.TwoPlane3pcSound

open Lean.Grind Std
open Hfhss
open Hfhss.DarkPouw
open Hfhss.DarkPouw.Settlement
open Hfhss.DarkPouw.WeightRandomizer (mat_one_mul)

/-! ## 1. Zero-Divisor MAC Cryptanalysis on `Zm = Z_{p61} × Z_{m61}` & `Ext2` Repair -/

/-- Prime field `GF(m61)` with `m61 = 2^61 - 1` (`SettlementSoundness.m61_is_prime`). -/
abbrev Fm61 := Fin m61

instance : NeZero p61 := ⟨by decide⟩
instance : NeZero m61 := ⟨by decide⟩

/-- Modular affine root count over a prime `p`: for `a ≢ 0 (mod p)`, at most `1` residue `x < p`
    satisfies `(a * x + b) % p = 0`. -/
theorem prime_affine_count_le_one {p : Nat} (hp : IsPrimeC p) (hp2 : 2 ≤ p) (a b : Nat)
    (ha : a % p ≠ 0) :
    finCount p (fun x => decide ((a * x.val + b) % p == 0)) ≤ 1 := by
  apply finCount_le_one_of_unique
  intro i j hi hj
  have hi0 : (a * i.val + b) % p = 0 := by simpa using hi
  have hj0 : (a * j.val + b) % p = 0 := by simpa using hj
  have hp_pos : 0 < p := by omega
  have hcop : Nat.Coprime a p := by
    show Nat.gcd a p = 1
    rw [Nat.gcd_comm, Nat.gcd_rec]
    exact hp (a % p) (Nat.pos_of_ne_zero ha) (Nat.mod_lt a hp_pos)
  apply Fin.ext
  rcases Nat.le_total i.val j.val with hle | hle
  · have hdvd : p ∣ a * (j.val - i.val) := by
      have hsub : a * j.val + b = (a * i.val + b) + a * (j.val - i.val) := by
        rw [Nat.mul_sub_left_distrib]
        have : a * i.val ≤ a * j.val := Nat.mul_le_mul_left a hle
        omega
      have hmod : (a * (j.val - i.val)) % p = 0 := by
        have h1 : p ∣ a * i.val + b := Nat.dvd_of_mod_eq_zero hi0
        have h2 : p ∣ a * j.val + b := Nat.dvd_of_mod_eq_zero hj0
        rw [hsub] at h2
        exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right h1).mp h2)
      exact Nat.dvd_of_mod_eq_zero hmod
    have hdj : p ∣ j.val - i.val := hcop.symm.dvd_of_dvd_mul_left hdvd
    have hlt : j.val - i.val < p := by have := j.isLt; omega
    have hz : j.val - i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdj hlt
    omega
  · have hdvd : p ∣ a * (i.val - j.val) := by
      have hsub : a * i.val + b = (a * j.val + b) + a * (i.val - j.val) := by
        rw [Nat.mul_sub_left_distrib]
        have : a * j.val ≤ a * i.val := Nat.mul_le_mul_left a hle
        omega
      have hmod : (a * (i.val - j.val)) % p = 0 := by
        have h1 : p ∣ a * j.val + b := Nat.dvd_of_mod_eq_zero hj0
        have h2 : p ∣ a * i.val + b := Nat.dvd_of_mod_eq_zero hi0
        rw [hsub] at h2
        exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right h1).mp h2)
      exact Nat.dvd_of_mod_eq_zero hmod
    have hdi : p ∣ i.val - j.val := hcop.symm.dvd_of_dvd_mul_left hdvd
    have hlt : i.val - j.val < p := by have := i.isLt; omega
    have hz : i.val - j.val = 0 := Nat.eq_zero_of_dvd_of_lt hdi hlt
    omega

/-- Componentwise MAC check predicate on plane `p`: accepts unknown key `α : Fin p` for deviation
    `(δ, ε')` iff `(α * δ) % p = ε' % p`. -/
def planeMacAccept (p δ ε' : Nat) (α : Fin p) : Bool :=
  decide ((α.val * δ) % p == ε' % p)

theorem planeMacAccept_zero_dev (p : Nat) :
    finCount p (planeMacAccept p 0 0) = p := by
  have hall : planeMacAccept p 0 0 = fun _ => true := by
    funext α; simp [planeMacAccept]
  rw [hall, finCount_const_true]

theorem planeMacAccept_nonzero_le_one {p : Nat} (hp : IsPrimeC p) (hp2 : 2 ≤ p) (δ ε' : Nat)
    (hδ : δ % p ≠ 0) :
    finCount p (planeMacAccept p δ ε') ≤ 1 := by
  have hp_pos : 0 < p := by omega
  let b := (p - ε' % p) % p
  have hfun : planeMacAccept p δ ε' = fun α : Fin p => decide ((δ * α.val + b) % p == 0) := by
    funext α
    simp only [planeMacAccept, beq_iff_eq, decide_eq_decide]
    have hlt1 : ε' % p < p := Nat.mod_lt ε' hp_pos
    have hlt2 : (α.val * δ) % p < p := Nat.mod_lt _ hp_pos
    rw [Nat.mul_comm δ α.val]
    constructor
    · intro h
      have : (α.val * δ + b) % p = ((α.val * δ) % p + b) % p := by
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p), ← Nat.add_mod]
      rw [this, h]
      dsimp only [b]
      by_cases hz : ε' % p = 0
      · simp [hz]
      · have hmod : (p - ε' % p) % p = p - ε' % p := Nat.mod_eq_of_lt (by omega)
        rw [hmod, Nat.add_sub_cancel' (by omega), Nat.mod_self]
    · intro h
      have h1 : ((α.val * δ) % p + b) % p = 0 := by
        have hstep : ((α.val * δ) % p + b) % p = (α.val * δ + b) % p := by
          rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p), ← Nat.add_mod]
        rw [hstep]; exact h
      dsimp only [b] at h1
      by_cases hz : ε' % p = 0
      · rw [hz, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hlt2] at h1
        omega
      · have hmod : (p - ε' % p) % p = p - ε' % p := Nat.mod_eq_of_lt (by omega)
        rw [hmod] at h1
        have hlt_sum : (α.val * δ) % p + (p - ε' % p) < 2 * p := by omega
        by_cases hge : (α.val * δ) % p + (p - ε' % p) < p
        · rw [Nat.mod_eq_of_lt hge] at h1; omega
        · have heq : (α.val * δ) % p + (p - ε' % p) = p + ((α.val * δ) % p + (p - ε' % p) - p) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h1
          omega
  rw [hfun]
  exact prime_affine_count_le_one hp hp2 δ b hδ

/-- Exact count of accepting key pairs `(α_1, α_2) ∈ Fin n1 × Fin n2` for independent plane predicates
    `P1` and `P2` equals `finCount n1 P1 * finCount n2 P2`. -/
def pairAcceptCount (n1 n2 : Nat) (P1 : Fin n1 → Bool) (P2 : Fin n2 → Bool) : Nat :=
  finCount n1 P1 * finCount n2 P2

/-- **Product-ring zero-divisor MAC cryptanalysis (`product_ring_scalar_mac_zero_divisor_bound`)**:
    Over `Zm = Z_{p61} × Z_{m61}` with naive componentwise scalar MAC `mac = (α_1 x_1, α_2 x_2)`:
    - For ANY zero-divisor deviation `(0, δ_2)` (`δ_2 ≢ 0 mod m61`) and `(0, ε'_2)`:
      plane 1 accepts ALL `p61` keys (probability `1`), plane 2 accepts at most `1` key
      (probability `≤ 1 / m61`), so total accepting pairs satisfy `count ≤ p61` out of `p61 * m61`.
    - Specifically at `ε'_2 = 0`, `α_2 = 0` accepts plane 2 (`count = p61` EXACTLY!), achieving
      forgery probability `p61 / (p61 * m61) = 1 / m61 > 2^-62` (61-bit security, NOT 122-bit!). -/
theorem product_ring_scalar_mac_zero_divisor_bound (δ2 ε2' : Nat) (hδ2 : δ2 % m61 ≠ 0) :
    finCount p61 (planeMacAccept p61 0 0) = p61 ∧
    finCount m61 (planeMacAccept m61 δ2 ε2') ≤ 1 ∧
    pairAcceptCount p61 m61 (planeMacAccept p61 0 0) (planeMacAccept m61 δ2 ε2') ≤ p61 := by
  have h1 := planeMacAccept_zero_dev p61
  have h2 := planeMacAccept_nonzero_le_one m61_is_prime (by decide) δ2 ε2' hδ2
  refine ⟨h1, h2, ?_⟩
  unfold pairAcceptCount
  rw [h1]
  exact Nat.le_trans (Nat.mul_le_mul_left p61 h2) (by omega)

/-- **Concrete Zero-Divisor Forgery Falsifier (`scalar_mac_zero_divisor_forgery`)**:
    For the nonzero zero-divisor `(0, 1) ∈ Z_{p61} × Z_{m61}` with forged MAC offset `(0, 0)`,
    plane 1 accepts EVERY `α_1 < p61` (`finCount = p61`), plane 2 accepts `α_2 = 0` (so `finCount ≥ 1`,
    in fact `= 1`), giving exact forgery probability `1 / m61 > 2^-62`! -/
theorem scalar_mac_zero_divisor_forgery :
    finCount p61 (planeMacAccept p61 0 0) = p61 ∧
    planeMacAccept m61 1 0 ⟨0, by decide⟩ = true ∧
    1 ≤ finCount m61 (planeMacAccept m61 1 0) ∧
    finCount m61 (planeMacAccept m61 1 0) ≤ 1 ∧
    p61 * 2 ^ 61 > p61 * m61 := by
  have h1 := planeMacAccept_zero_dev p61
  have hacc : planeMacAccept m61 1 0 ⟨0, by decide⟩ = true := by decide
  have hge1 : 1 ≤ finCount m61 (planeMacAccept m61 1 0) := by
    have haux : ∀ n (f : Fin n → Bool) (i : Fin n), f i = true → 1 ≤ finCount n f := by
      intro n
      induction n with
      | zero => intro _ i; exact Fin.elim0 i
      | succ n ih =>
        intro f i hi
        simp only [finCount]
        by_cases hlast : i.val = n
        · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
          rw [← heq, hi]; simp only [↓reduceIte]; omega
        · have hlt : i.val < n := by have := i.isLt; omega
          have := ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, hlt⟩ hi
          omega
    exact haux m61 (planeMacAccept m61 1 0) ⟨0, by decide⟩ hacc
  have hle1 := planeMacAccept_nonzero_le_one m61_is_prime (by decide) 1 0 (by decide)
  exact ⟨h1, hacc, hge1, hle1, by decide⟩

/-- **Degree-2 Extension MAC Repair (`ext2_product_mac_sound`)**:
    Authenticate `(x_1, x_2) ∈ Z_{p61} × Z_{m61}` over `Ext2(p61) × Ext2(m61)` with two independent
    base-field MAC keys per plane: `((α_{1,0}, α_{1,1}), (α_{2,0}, α_{2,1}))` (key-space cardinality
    `p61^2 * m61^2`). For ANY nonzero deviation `(δ_1, δ_2)` (i.e. `δ_1 ≢ 0 mod p61` OR
    `δ_2 ≢ 0 mod m61`, including ALL zero divisors!), the number of accepting keys out of
    `p61^2 * m61^2` satisfies `acceptCount * 2^121 < p61^2 * m61^2` (forgery probability `< 2^-121`)! -/
def ext2AcceptCount (δ1 ε10 ε11 δ2 ε20 ε21 : Nat) : Nat :=
  (finCount p61 (planeMacAccept p61 δ1 ε10) * finCount p61 (planeMacAccept p61 δ1 ε11)) *
  (finCount m61 (planeMacAccept m61 δ2 ε20) * finCount m61 (planeMacAccept m61 δ2 ε21))

theorem finCount_le_card (n : Nat) (f : Fin n → Bool) : finCount n f ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [finCount]
    have := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    cases h : f ⟨n, Nat.lt_succ_self n⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]; omega

theorem two_pow_121_lt_p61_sq' : 2 ^ 121 < p61 * p61 := by decide
theorem two_pow_121_lt_m61_sq' : 2 ^ 121 < m61 * m61 := by decide

theorem ext2_product_mac_sound (δ1 ε10 ε11 δ2 ε20 ε21 : Nat)
    (hne : δ1 % p61 ≠ 0 ∨ δ2 % m61 ≠ 0) :
    ext2AcceptCount δ1 ε10 ε11 δ2 ε20 ε21 * 2 ^ 121 < (p61 * p61) * (m61 * m61) := by
  unfold ext2AcceptCount
  have hp0 := finCount_le_card p61 (planeMacAccept p61 δ1 ε10)
  have hp1 := finCount_le_card p61 (planeMacAccept p61 δ1 ε11)
  have hm0 := finCount_le_card m61 (planeMacAccept m61 δ2 ε20)
  have hm1 := finCount_le_card m61 (planeMacAccept m61 δ2 ε21)
  have hpos : 0 < (p61 * p61) * (m61 * m61) := by decide
  rcases hne with h1 | h2
  · have hc0 := planeMacAccept_nonzero_le_one p61_is_prime (by decide) δ1 ε10 h1
    have hc1 := planeMacAccept_nonzero_le_one p61_is_prime (by decide) δ1 ε11 h1
    have hprod_p : finCount p61 (planeMacAccept p61 δ1 ε10) * finCount p61 (planeMacAccept p61 δ1 ε11) ≤ 1 := by
      exact Nat.le_trans (Nat.mul_le_mul hc0 hc1) (by decide)
    have hprod_m : finCount m61 (planeMacAccept m61 δ2 ε20) * finCount m61 (planeMacAccept m61 δ2 ε21) ≤ m61 * m61 :=
      Nat.mul_le_mul hm0 hm1
    have htot : (finCount p61 (planeMacAccept p61 δ1 ε10) * finCount p61 (planeMacAccept p61 δ1 ε11)) *
        (finCount m61 (planeMacAccept m61 δ2 ε20) * finCount m61 (planeMacAccept m61 δ2 ε21)) ≤ m61 * m61 := by
      exact Nat.le_trans (Nat.mul_le_mul hprod_p hprod_m) (by omega)
    have hmul : (finCount p61 (planeMacAccept p61 δ1 ε10) * finCount p61 (planeMacAccept p61 δ1 ε11)) *
        (finCount m61 (planeMacAccept m61 δ2 ε20) * finCount m61 (planeMacAccept m61 δ2 ε21)) * 2 ^ 121
        ≤ (m61 * m61) * 2 ^ 121 := Nat.mul_le_mul_right (2 ^ 121) htot
    have hlt : (m61 * m61) * 2 ^ 121 < (m61 * m61) * (p61 * p61) :=
      Nat.mul_lt_mul_of_pos_left two_pow_121_lt_p61_sq' (by decide)
    rw [Nat.mul_comm (m61 * m61) (p61 * p61)] at hlt
    exact Nat.lt_of_le_of_lt hmul hlt
  · have hc0 := planeMacAccept_nonzero_le_one m61_is_prime (by decide) δ2 ε20 h2
    have hc1 := planeMacAccept_nonzero_le_one m61_is_prime (by decide) δ2 ε21 h2
    have hprod_m : finCount m61 (planeMacAccept m61 δ2 ε20) * finCount m61 (planeMacAccept m61 δ2 ε21) ≤ 1 := by
      exact Nat.le_trans (Nat.mul_le_mul hc0 hc1) (by decide)
    have hprod_p : finCount p61 (planeMacAccept p61 δ1 ε10) * finCount p61 (planeMacAccept p61 δ1 ε11) ≤ p61 * p61 :=
      Nat.mul_le_mul hp0 hp1
    have htot : (finCount p61 (planeMacAccept p61 δ1 ε10) * finCount p61 (planeMacAccept p61 δ1 ε11)) *
        (finCount m61 (planeMacAccept m61 δ2 ε20) * finCount m61 (planeMacAccept m61 δ2 ε21)) ≤ p61 * p61 := by
      exact Nat.le_trans (Nat.mul_le_mul hprod_p hprod_m) (by omega)
    have hmul : (finCount p61 (planeMacAccept p61 δ1 ε10) * finCount p61 (planeMacAccept p61 δ1 ε11)) *
        (finCount m61 (planeMacAccept m61 δ2 ε20) * finCount m61 (planeMacAccept m61 δ2 ε21)) * 2 ^ 121
        ≤ (p61 * p61) * 2 ^ 121 := Nat.mul_le_mul_right (2 ^ 121) htot
    have hlt : (p61 * p61) * 2 ^ 121 < (p61 * p61) * (m61 * m61) :=
      Nat.mul_lt_mul_of_pos_left two_pow_121_lt_m61_sq' (by decide)
    exact Nat.lt_of_le_of_lt hmul hlt

/-- **Cross-coupled `2×2` key-matrix MAC over any prime `p` (`gl2_coupled_mac_sound`)**:
    Authenticating a pair `(x_1, x_2) ∈ F_p^2` by `m = K x` with uniform `K = [[k00, k01], [k10, k11]]`
    bounds EVERY nonzero `(δ_1, δ_2)` (including `(0, δ_2)` and `(δ_1, 0)`) to at most `p^2` accepting
    key matrices out of `p^4` (probability `≤ 1 / p^2`, `< 2^-121` at `p = p61`)! -/
def row2Loop (p δ1 δ2 ε' : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => row2Loop p δ1 δ2 ε' k + finCount p (fun k1 => decide ((k * δ1 + k1.val * δ2) % p == ε' % p))

def row2Count (p δ1 δ2 ε' : Nat) : Nat := row2Loop p δ1 δ2 ε' p

private def col1Count (p δ1 ε' : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => col1Count p δ1 ε' k + if (k * δ1) % p == ε' % p then 1 else 0

theorem row2Loop_le_p {p : Nat} (hp : IsPrimeC p) (hp2 : 2 ≤ p) (δ1 δ2 ε' : Nat)
    (hne : δ1 % p ≠ 0 ∨ δ2 % p ≠ 0) :
    ∀ m, m ≤ p → row2Loop p δ1 δ2 ε' m ≤ (if δ2 % p ≠ 0 then m else p) := by
  intro m hm
  have hp_pos : 0 < p := by omega
  by_cases h2 : δ2 % p ≠ 0
  · rw [ite_eq_left_iff.mpr (fun h => absurd h2 h)]
    induction m with
    | zero => exact Nat.le_refl 0
    | succ k ih =>
      have hk := ih (by omega)
      have hrow : finCount p (fun k1 => decide ((k * δ1 + k1.val * δ2) % p == ε' % p)) ≤ 1 := by
        let b := (k * δ1 + (p - ε' % p)) % p
        have hfun : (fun k1 : Fin p => decide ((k * δ1 + k1.val * δ2) % p == ε' % p))
            = (fun k1 : Fin p => decide ((δ2 * k1.val + b) % p == 0)) := by
          funext k1
          simp only [beq_iff_eq, decide_eq_decide]
          have hlt1 : ε' % p < p := Nat.mod_lt ε' hp_pos
          have hlt2 : (k * δ1 + k1.val * δ2) % p < p := Nat.mod_lt _ hp_pos
          have hrew : (δ2 * k1.val + b) % p = ((k * δ1 + k1.val * δ2) % p + (p - ε' % p)) % p := by
            dsimp only [b]
            have h1 : (δ2 * k1.val + (k * δ1 + (p - ε' % p)) % p) % p
                = (δ2 * k1.val + (k * δ1 + (p - ε' % p))) % p := by
              rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p), ← Nat.add_mod]
            rw [h1]
            have h2' : δ2 * k1.val + (k * δ1 + (p - ε' % p)) = (k * δ1 + k1.val * δ2) + (p - ε' % p) := by
              rw [Nat.mul_comm δ2 k1.val]; omega
            rw [h2', Nat.add_mod ((k * δ1 + k1.val * δ2) % p), Nat.mod_mod_of_dvd _ (Nat.dvd_refl p), ← Nat.add_mod]
          rw [hrew]
          constructor
          · intro h; rw [h]
            by_cases hz : ε' % p = 0
            · simp [hz]
            · rw [Nat.add_sub_cancel' (by omega), Nat.mod_self]
          · intro h
            by_cases hz : ε' % p = 0
            · rw [hz, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at h; omega
            · by_cases hlt : (k * δ1 + k1.val * δ2) % p + (p - ε' % p) < p
              · rw [Nat.mod_eq_of_lt hlt] at h; omega
              · have heq : (k * δ1 + k1.val * δ2) % p + (p - ε' % p)
                    = p + ((k * δ1 + k1.val * δ2) % p + (p - ε' % p) - p) := by omega
                rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h; omega
        rw [hfun]
        exact prime_affine_count_le_one hp hp2 δ2 b h2
      simp only [row2Loop]
      omega
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h2)]
    have h2z : δ2 % p = 0 := Classical.not_not.mp h2
    have h1 : δ1 % p ≠ 0 := hne.resolve_right h2
    have hsimp : ∀ k, (fun k1 : Fin p => decide ((k * δ1 + k1.val * δ2) % p == ε' % p))
        = (fun _ : Fin p => decide ((k * δ1) % p == ε' % p)) := by
      intro k; funext k1
      have hm0 : (k1.val * δ2) % p = 0 := by
        rw [Nat.mul_mod, h2z, Nat.mul_zero, Nat.zero_mod]
      have : (k * δ1 + k1.val * δ2) % p = (k * δ1) % p := by
        rw [Nat.add_mod, hm0, Nat.add_zero, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p)]
      simp [this]
    have hloop_eq : ∀ n, row2Loop p δ1 δ2 ε' n = p * col1Count p δ1 ε' n := by
      intro n
      induction n with
      | zero => simp [row2Loop, col1Count]
      | succ k ih =>
        simp only [row2Loop, col1Count, ih, hsimp k]
        by_cases hc : ((k * δ1) % p == ε' % p) = true
        · simp only [hc, decide_true, ↓reduceIte]
          rw [finCount_const_true p, Nat.mul_add, Nat.mul_one]
        · have hcf : ((k * δ1) % p == ε' % p) = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, decide_false, ↓reduceIte, Nat.add_zero]
          have hzero : ∀ r, finCount r (fun _ : Fin r => false) = 0 := by
            intro r; induction r with | zero => rfl | succ r ihr => simp [finCount, ihr]
          rw [hzero p, Nat.add_zero]
    rw [hloop_eq m]
    have haux : ∀ n (hn : n ≤ p),
        col1Count p δ1 ε' n = finCount n (fun i : Fin n => planeMacAccept p δ1 ε' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩) := by
      intro n hn
      induction n with
      | zero => rfl
      | succ k ih =>
        simp only [col1Count, finCount, planeMacAccept, ih (by omega)]
        by_cases hc : ((k * δ1) % p == ε' % p) = true
        · simp [hc]
        · have hcf : ((k * δ1) % p == ε' % p) = false := Bool.eq_false_iff.mpr hc
          simp [hcf]
    have hmono : ∀ a b (hab : a ≤ b) (hb : b ≤ p) (f : Fin p → Bool),
        finCount a (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_trans hab hb)⟩)
        ≤ finCount b (fun i : Fin b => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hb⟩) := by
      intro a b hab hb f
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0
        exact Nat.le_refl 0
      | succ b ih =>
        by_cases heq : a = b + 1
        · subst heq; exact Nat.le_refl _
        · have := ih (by omega) (by omega)
          simp only [finCount]
          omega
    have hcnt_le : col1Count p δ1 ε' m ≤ finCount p (planeMacAccept p δ1 ε') := by
      rw [haux m hm]
      exact hmono m p hm (Nat.le_refl p) (planeMacAccept p δ1 ε')
    have h1le := planeMacAccept_nonzero_le_one hp hp2 δ1 ε' h1
    have hle1 : col1Count p δ1 ε' m ≤ 1 := Nat.le_trans hcnt_le h1le
    exact Nat.le_trans (Nat.mul_le_mul_left p hle1) (by omega)

/-- Every nonzero `(δ_1, δ_2) ∈ F_p^2` passes a `2×2` key-matrix MAC for at most `p^2` of `p^4` keys
    (`≤ 1 / p^2`, hence `< 2^-121` at `p = p61`). -/
theorem gl2_coupled_mac_sound {p : Nat} (hp : IsPrimeC p) (hp2 : 2 ≤ p)
    (δ1 δ2 ε0' ε1' : Nat) (hne : δ1 % p ≠ 0 ∨ δ2 % p ≠ 0) :
    row2Count p δ1 δ2 ε0' * row2Count p δ1 δ2 ε1' ≤ p * p := by
  have hr0 : row2Count p δ1 δ2 ε0' ≤ p := by
    have h := row2Loop_le_p hp hp2 δ1 δ2 ε0' hne p (Nat.le_refl p)
    unfold row2Count
    split at h <;> exact h
  have hr1 : row2Count p δ1 δ2 ε1' ≤ p := by
    have h := row2Loop_le_p hp hp2 δ1 δ2 ε1' hne p (Nat.le_refl p)
    unfold row2Count
    split at h <;> exact h
  exact Nat.mul_le_mul hr0 hr1

/-! ## 2. Parallel-Prefix GDN Scan Equivalence (`gdn_prefix_scan_eq_sequential`) -/

section ParallelPrefixGdn

variable {R : Type} [Ring R]

/-- An affine matrix state transition `S ↦ A * S + B` over any ring `R`. -/
structure AffineStep (R : Type) [Ring R] (d k : Nat) where
  A : DarkPouw.Mat R d d
  B : DarkPouw.Mat R d k

def AffineStep.apply {d k : Nat} (st : AffineStep R d k) (S : DarkPouw.Mat R d k) : DarkPouw.Mat R d k :=
  st.A * S + st.B

/-- Composition `(A_2, B_2) ∘ (A_1, B_1) = (A_2 * A_1, A_2 * B_1 + B_2)`. -/
def AffineStep.comp {d k : Nat} (s2 s1 : AffineStep R d k) : AffineStep R d k :=
  ⟨s2.A * s1.A, s2.A * s1.B + s2.B⟩

def AffineStep.id (d k : Nat) : AffineStep R d k :=
  ⟨matOne d, fun _ _ => 0⟩

theorem affine_step_apply_comp {d k : Nat} (s2 s1 : AffineStep R d k) (S : DarkPouw.Mat R d k) :
    (s2.comp s1).apply S = s2.apply (s1.apply S) := by
  unfold AffineStep.apply AffineStep.comp
  rw [mat_mul_add, mat_mul_assoc]
  exact mat_ext fun i j => by
    show (s2.A * (s1.A * S)) i j + ((s2.A * s1.B) i j + s2.B i j)
       = ((s2.A * (s1.A * S)) i j + (s2.A * s1.B) i j) + s2.B i j
    grind

/-- **Strict associativity of affine state composition (`affine_step_assoc`)**:
    `((A_3, B_3) ∘ (A_2, B_2)) ∘ (A_1, B_1) = (A_3, B_3) ∘ ((A_2, B_2) ∘ (A_1, B_1))`
    over ANY ring `R` (including `Int`, `Fp61`, `Fm61`, `Zm`). -/
theorem affine_step_assoc {d k : Nat} (s3 s2 s1 : AffineStep R d k) :
    (s3.comp s2).comp s1 = s3.comp (s2.comp s1) := by
  unfold AffineStep.comp
  congr 1
  · exact mat_mul_assoc s3.A s2.A s1.A
  · rw [mat_mul_add, mat_mul_assoc]
    exact mat_ext fun i j => by
      show (s3.A * (s2.A * s1.B)) i j + ((s3.A * s2.B) i j + s3.B i j)
         = ((s3.A * (s2.A * s1.B)) i j + (s3.A * s2.B) i j) + s3.B i j
      grind

theorem affine_step_id_apply {d k : Nat} (S : DarkPouw.Mat R d k) :
    (AffineStep.id (R := R) d k).apply S = S := by
  unfold AffineStep.apply AffineStep.id
  rw [mat_one_mul]
  exact mat_ext fun i j => by show S i j + 0 = S i j; grind

/-- Sequential execution `for ti in 0..t: S <- step_ti.apply S` over a chronological list of steps. -/
def seqScan {d k : Nat} (S0 : DarkPouw.Mat R d k) : List (AffineStep R d k) → DarkPouw.Mat R d k
  | [] => S0
  | st :: rest => seqScan (st.apply S0) rest

theorem seqScan_append {d k : Nat} (S0 : DarkPouw.Mat R d k) (l1 l2 : List (AffineStep R d k)) :
    seqScan S0 (l1 ++ l2) = seqScan (seqScan S0 l1) l2 := by
  induction l1 generalizing S0 with
  | nil => rfl
  | cons st rest ih => exact ih (st.apply S0)

/-- Arbitrary binary scan reduction tree (models balanced binary tree, Blelloch, Hillis-Steele,
    or any parallel parenthesization). -/
inductive ScanTree (α : Type) where
  | leaf (a : α)
  | node (left right : ScanTree α)

def ScanTree.leaves {α : Type} : ScanTree α → List α
  | .leaf a => [a]
  | .node l r => l.leaves ++ r.leaves

def ScanTree.depth {α : Type} : ScanTree α → Nat
  | .leaf _ => 0
  | .node l r => 1 + max l.depth r.depth

/-- Parallel tree reduction of affine steps: `node l r` evaluates `l` and `r` in parallel and
    composes `(reduce r) ∘ (reduce l)`. -/
def ScanTree.reduce {d k : Nat} : ScanTree (AffineStep R d k) → AffineStep R d k
  | .leaf st => st
  | .node l r => r.reduce.comp l.reduce

/-- **Parallel-Prefix GDN Scan Equivalence (`gdn_prefix_scan_eq_sequential`)**:
    For EVERY binary reduction tree `tree` (balanced binary tree, Blelloch, Hillis-Steele, or any
    parenthesization) and EVERY initial state `S0`, applying `tree.reduce` to `S0` computes the
    EXACT same state as sequential `for ti in 0..t` execution over `tree.leaves`! -/
theorem gdn_prefix_scan_eq_sequential {d k : Nat}
    (tree : ScanTree (AffineStep R d k)) (S0 : DarkPouw.Mat R d k) :
    tree.reduce.apply S0 = seqScan S0 tree.leaves := by
  induction tree generalizing S0 with
  | leaf st => rfl
  | node l r ihl ihr =>
    simp only [ScanTree.reduce, ScanTree.leaves]
    rw [affine_step_apply_comp, ihl S0, ihr (seqScan S0 l.leaves), seqScan_append]

private theorem take_half_ne_nil {α : Type} (a b : α) (rest : List α) :
    (a :: b :: rest).take ((a :: b :: rest).length / 2) ≠ [] := by
  intro h
  have hlen : ((a :: b :: rest).take ((a :: b :: rest).length / 2)).length = 0 := by rw [h]; rfl
  rw [List.length_take] at hlen
  simp at hlen
  omega

private theorem drop_half_ne_nil {α : Type} (a b : α) (rest : List α) :
    (a :: b :: rest).drop ((a :: b :: rest).length / 2) ≠ [] := by
  intro h
  have hlen : ((a :: b :: rest).drop ((a :: b :: rest).length / 2)).length = 0 := by rw [h]; rfl
  rw [List.length_drop] at hlen
  simp at hlen
  omega

/-- Balanced binary-tree builder on a nonempty list (`depth ≤ ⌈log_2 n⌉`). -/
def buildBalancedTree {α : Type} : (xs : List α) → xs ≠ [] → ScanTree α
  | [a], _ => .leaf a
  | a :: b :: rest, _ =>
    let xs := a :: b :: rest
    .node (buildBalancedTree (xs.take (xs.length / 2)) (take_half_ne_nil a b rest))
          (buildBalancedTree (xs.drop (xs.length / 2)) (drop_half_ne_nil a b rest))
termination_by xs => xs.length
decreasing_by
  · simp; omega
  · simp; omega

theorem buildBalancedTree_leaves {α : Type} (xs : List α) (hne : xs ≠ []) :
    (buildBalancedTree xs hne).leaves = xs := by
  match xs with
  | [a] => simp [buildBalancedTree, ScanTree.leaves]
  | a :: b :: rest =>
    unfold buildBalancedTree
    simp only [ScanTree.leaves]
    rw [buildBalancedTree_leaves, buildBalancedTree_leaves, List.take_append_drop]
termination_by xs.length
decreasing_by
  · simp; omega
  · simp; omega

/-- Depth bound of the balanced binary tree: `length ≤ 2 ^ d → (buildBalancedTree xs hne).depth ≤ d`
    (so `depth ≤ ⌈log_2 T⌉`!). -/
theorem balanced_tree_depth_le_ceil_log2 {α : Type} :
    ∀ (d : Nat) (xs : List α) (hne : xs ≠ []), xs.length ≤ 2 ^ d →
      (buildBalancedTree xs hne).depth ≤ d := by
  intro d
  induction d with
  | zero =>
    intro xs hne hlen
    match xs with
    | [a] => simp [buildBalancedTree, ScanTree.depth]
    | a :: b :: rest => simp at hlen
  | succ d ih =>
    intro xs hne hlen
    match xs with
    | [a] => simp [buildBalancedTree, ScanTree.depth]
    | a :: b :: rest =>
      unfold buildBalancedTree
      simp only [ScanTree.depth]
      have htake : ((a :: b :: rest).take ((a :: b :: rest).length / 2)).length ≤ 2 ^ d := by
        rw [List.length_take]
        have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hdrop : ((a :: b :: rest).drop ((a :: b :: rest).length / 2)).length ≤ 2 ^ d := by
        rw [List.length_drop]
        have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hdl := ih _ (take_half_ne_nil a b rest) htake
      have hdr := ih _ (drop_half_ne_nil a b rest) hdrop
      omega

/-- **GDN Affine Transition Matrix (`gdnAffineStep`)**:
    Over any commutative ring `R`, `A_t = α_t (I - β_t k_t k_t^T)` and `B_t = β_t k_t v_t^T`
    satisfy `(gdnAffineStep α β k v).apply S = α S + k (β (v - (α S)^T k))^T`, proving that the
    Gated DeltaNet recurrence is an exact instance of `AffineStep`! -/
def gdnAffineStep {R : Type} [CommRing R] {d kv : Nat}
    (α β : R) (k : Fin d → R) (v : Fin kv → R) : AffineStep R d kv where
  A := fun i r => α * (matOne d i r - β * (k i * k r))
  B := fun i j => β * (k i * v j)

theorem gdn_affine_step_matches_delta_rule {R : Type} [CommRing R] {d kv : Nat}
    (α β : R) (k : Fin d → R) (v : Fin kv → R) (S : DarkPouw.Mat R d kv) :
    (gdnAffineStep α β k v).apply S
      = fun i j =>
          let u_j := ringSum d (fun r => (α * S r j) * k r)
          let δ_j := β * (v j - u_j)
          α * S i j + k i * δ_j := by
  apply mat_ext
  intro i j
  show ringSum d (fun r => (α * (matOne d i r - β * (k i * k r))) * S r j) + β * (k i * v j) = _
  have hsplit : ringSum d (fun r => (α * (matOne d i r - β * (k i * k r))) * S r j)
      = ringSum d (fun r => α * (matOne d i r * S r j)) -
        ringSum d (fun r => (k i * β) * ((α * S r j) * k r)) := by
    have hsub : ∀ n (f g : Fin n → R), ringSum n f - ringSum n g = ringSum n (fun r => f r - g r) := by
      intro n; induction n with
      | zero => intro _ _; show (0 : R) - 0 = 0; grind
      | succ n ih =>
        intro f g; rw [ringSum_succ, ringSum_succ, ringSum_succ]
        have := ih (fun t => f ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩)
                   (fun t => g ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩)
        grind
    rw [hsub]
    exact ringSum_congr fun r => by grind
  rw [hsplit]
  have hsmul : ∀ (c : R) (n : Nat) (f : Fin n → R), ringSum n (fun r => c * f r) = c * ringSum n f := by
    intro c n; induction n with
    | zero => intro _; show (0 : R) = c * 0; grind
    | succ n ih => intro f; rw [ringSum_succ, ringSum_succ, ih]; grind
  have h1 : ringSum d (fun r => α * (matOne d i r * S r j)) = α * S i j := by
    rw [hsmul]
    have hm : ringSum d (fun r => matOne d i r * S r j) = S i j :=
      congrFun (congrFun (mat_one_mul S) i) j
    rw [hm]
  have h2 : ringSum d (fun r => (k i * β) * ((α * S r j) * k r))
      = (k i * β) * ringSum d (fun r => (α * S r j) * k r) := hsmul _ d _
  rw [h1, h2]
  grind

/-- Balanced parallel-prefix GDN execution at `T = 48` (deployed Bonsai-27B sequence length):
    takes depth `≤ 6 = ⌈log_2 48⌉` and equals sequential execution identically. -/
theorem gdn_balanced_prefix_48_depth {d kv : Nat}
    (steps : List (AffineStep R d kv)) (hne : steps ≠ []) (hlen : steps.length = 48)
    (S0 : DarkPouw.Mat R d kv) :
    (buildBalancedTree steps hne).depth ≤ 6 ∧
    (buildBalancedTree steps hne).reduce.apply S0 = seqScan S0 steps := by
  refine ⟨balanced_tree_depth_le_ceil_log2 6 steps hne (by omega), ?_⟩
  rw [gdn_prefix_scan_eq_sequential, buildBalancedTree_leaves]

end ParallelPrefixGdn

/-! ## 3. 2-Step Newton `rsqrt` Quadratic Convergence Enclosure -/

section NewtonRsqrt

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast

/-- One Newton-Raphson `rsqrt` step: `y_{k+1} = y_k * (3 - x * y_k^2) / 2`. -/
def newtonStep (x y : K) : K := y * (3 - x * (y * y)) / 2

/-- **Exact algebraic residual recurrence (`newton_residual_step`)**:
    Let `r_k = 1 - x * y_k^2`. Then `1 - x * (newtonStep x y_k)^2 = r_k^2 * (3 + r_k) / 4`. -/
theorem newton_residual_step (x y : K) :
    let r := 1 - x * (y * y)
    1 - x * (newtonStep x y * newtonStep x y) = r * r * (3 + r) / 4 := by
  have h2 : (2 : K) ≠ 0 := by grind
  have h4 : (4 : K) ≠ 0 := by grind
  unfold newtonStep
  grind

/-- **Exact algebraic relative-error recurrence (`newton_rel_err_step`)**:
    If `x * s^2 = 1` (i.e. `s = x^{-1/2}`) and `y = (1 - ε) * s`, then
    `newtonStep x y = (1 - ε^2 * (3 - ε) / 2) * s`! -/
theorem newton_rel_err_step (x s ε : K) (hs : x * (s * s) = 1) :
    newtonStep x ((1 - ε) * s) = (1 - ε * ε * (3 - ε) / 2) * s := by
  have h2 : (2 : K) ≠ 0 := by grind
  unfold newtonStep
  grind

/-- Pure polynomial 2-step residual enclosure (free of `newtonStep` unfolding so `grind` closes instantly). -/
private theorem newton_residual_two_step_poly (r0 : K)
    (hlo : -(1 / 128 : K) ≤ r0) (hhi : r0 ≤ (1 / 128 : K)) :
    let r1 := r0 * r0 * (3 + r0) / 4
    let r2 := r1 * r1 * (3 + r1) / 4
    0 ≤ r2 ∧
    r2 ≤ (27 / 8 : K) * (r0 * r0 * r0 * r0) ∧
    r2 < (1 / 67108864 : K) := by
  intro r1 r2
  have hr0_sq_nn : (0 : K) ≤ r0 * r0 := by
    rcases LinearOrder.trichotomy (0 : K) r0 with h | h | h
    · exact OrderedRing.mul_nonneg (Preorder.le_of_lt h) (Preorder.le_of_lt h)
    · rw [← h]; grind
    · have hn : (0 : K) ≤ -r0 := by grind
      have := OrderedRing.mul_nonneg hn hn
      grind
  have hr0_sq_le : r0 * r0 ≤ (1 / 16384 : K) := by
    have ha : (0 : K) ≤ r0 + (1 / 128 : K) := by grind
    have hb : (0 : K) ≤ (1 / 128 : K) - r0 := by grind
    have := OrderedRing.mul_nonneg ha hb
    grind
  have hr1_nn : (0 : K) ≤ r1 := by
    have h3 : (0 : K) ≤ (3 + r0) / 4 := by grind
    have := OrderedRing.mul_nonneg hr0_sq_nn h3
    grind
  have hr1_le_r0sq : r1 ≤ r0 * r0 := by
    have h2 : (0 : K) ≤ 1 - (3 + r0) / 4 := by grind
    have := OrderedRing.mul_nonneg hr0_sq_nn h2
    grind
  have hr1_le : r1 ≤ (1 / 16384 : K) := by grind
  have hr1_sq_nn : (0 : K) ≤ r1 * r1 := OrderedRing.mul_nonneg hr1_nn hr1_nn
  have hr1_sq_le_r04 : r1 * r1 ≤ (r0 * r0) * (r0 * r0) := by
    have ha : (0 : K) ≤ r0 * r0 - r1 := by grind
    have hb : (0 : K) ≤ r0 * r0 + r1 := by grind
    have := OrderedRing.mul_nonneg ha hb
    grind
  have hr2_nn : (0 : K) ≤ r2 := by
    have h3 : (0 : K) ≤ (3 + r1) / 4 := by grind
    have := OrderedRing.mul_nonneg hr1_sq_nn h3
    grind
  have hr2_le_r1sq : r2 ≤ r1 * r1 := by
    have h2 : (0 : K) ≤ 1 - (3 + r1) / 4 := by grind
    have := OrderedRing.mul_nonneg hr1_sq_nn h2
    grind
  have hr04_nn : (0 : K) ≤ (r0 * r0) * (r0 * r0) := OrderedRing.mul_nonneg hr0_sq_nn hr0_sq_nn
  have hr04_le : (r0 * r0) * (r0 * r0) ≤ (1 / 268435456 : K) := by
    have ha : (0 : K) ≤ (1 / 16384 : K) - r0 * r0 := by grind
    have hb : (0 : K) ≤ (1 / 16384 : K) + r0 * r0 := by grind
    have := OrderedRing.mul_nonneg ha hb
    grind
  refine ⟨hr2_nn, ?_, ?_⟩
  · have hpos : (0 : K) ≤ (19 / 8 : K) := by grind
    have := OrderedRing.mul_nonneg hpos hr04_nn
    grind
  · grind

/-- **2-step Newton `rsqrt` enclosure for residual seed (`|1 - x y_0^2| ≤ 2^-7`)**:
    In 2 steps, `0 ≤ 1 - x y_2^2 ≤ (3/2)^3 * (1 - x y_0^2)^4 < 2^-26` (in fact `< 2^-29`)! -/
theorem newton_rsqrt_two_step_residual_bound (x y0 : K)
    (hlo : -(1 / 128 : K) ≤ 1 - x * (y0 * y0)) (hhi : 1 - x * (y0 * y0) ≤ (1 / 128 : K)) :
    let r0 := 1 - x * (y0 * y0)
    let y1 := newtonStep x y0
    let y2 := newtonStep x y1
    let r2 := 1 - x * (y2 * y2)
    0 ≤ r2 ∧
    r2 ≤ (27 / 8 : K) * (r0 * r0 * r0 * r0) ∧
    r2 < (1 / 67108864 : K) := by
  intro r0 y1 y2 r2
  have hr1 : 1 - x * (y1 * y1) = r0 * r0 * (3 + r0) / 4 := newton_residual_step x y0
  have hr2 : r2 = (1 - x * (y1 * y1)) * (1 - x * (y1 * y1)) * (3 + (1 - x * (y1 * y1))) / 4 :=
    newton_residual_step x y1
  rw [hr2, hr1]
  exact newton_residual_two_step_poly r0 hlo hhi

/-- Pure polynomial 2-step relative-error enclosure (one-sided `0 ≤ ε_0 ≤ 2^-7`). -/
private theorem newton_rel_err_two_step_poly (ε0 : K)
    (hlo : 0 ≤ ε0) (hhi : ε0 ≤ (1 / 128 : K)) :
    let ε1 := ε0 * ε0 * (3 - ε0) / 2
    let ε2 := ε1 * ε1 * (3 - ε1) / 2
    0 ≤ ε2 ∧
    ε2 ≤ (27 / 8 : K) * (ε0 * ε0 * ε0 * ε0) ∧
    ε2 < (1 / 67108864 : K) ∧
    0 ≤ 2 * ε2 - ε2 * ε2 ∧
    2 * ε2 - ε2 * ε2 ≤ 2 * ε2 ∧
    2 * ε2 - ε2 * ε2 < (1 / 33554432 : K) := by
  intro ε1 ε2
  have he0_sq_nn : (0 : K) ≤ ε0 * ε0 := OrderedRing.mul_nonneg hlo hlo
  have he0_sq_le : ε0 * ε0 ≤ (1 / 16384 : K) := by
    have ha : (0 : K) ≤ (1 / 128 : K) - ε0 := by grind
    have hb : (0 : K) ≤ (1 / 128 : K) + ε0 := by grind
    have := OrderedRing.mul_nonneg ha hb
    grind
  have he1_nn : (0 : K) ≤ ε1 := by
    have h3 : (0 : K) ≤ (3 - ε0) / 2 := by grind
    have := OrderedRing.mul_nonneg he0_sq_nn h3
    grind
  have he1_le : ε1 ≤ (3 / 2 : K) * (ε0 * ε0) := by
    have h1 : (0 : K) ≤ ε0 / 2 := by grind
    have := OrderedRing.mul_nonneg he0_sq_nn h1
    grind
  have he1_sq_nn : (0 : K) ≤ ε1 * ε1 := OrderedRing.mul_nonneg he1_nn he1_nn
  have he1_sq_le : ε1 * ε1 ≤ (9 / 4 : K) * ((ε0 * ε0) * (ε0 * ε0)) := by
    have ha : (0 : K) ≤ (3 / 2 : K) * (ε0 * ε0) - ε1 := by grind
    have hb : (0 : K) ≤ (3 / 2 : K) * (ε0 * ε0) + ε1 := by grind
    have := OrderedRing.mul_nonneg ha hb
    grind
  have he1_small : ε1 ≤ (3 / 32768 : K) := by grind
  have he2_nn : (0 : K) ≤ ε2 := by
    have h3 : (0 : K) ≤ (3 - ε1) / 2 := by grind
    have := OrderedRing.mul_nonneg he1_sq_nn h3
    grind
  have he2_le_32 : ε2 ≤ (3 / 2 : K) * (ε1 * ε1) := by
    have h1 : (0 : K) ≤ ε1 / 2 := by grind
    have := OrderedRing.mul_nonneg he1_sq_nn h1
    grind
  have he2_le_cube : ε2 ≤ (27 / 8 : K) * (ε0 * ε0 * ε0 * ε0) := by
    have h32 : (0 : K) ≤ (3 / 2 : K) := by grind
    have hdiff : (0 : K) ≤ (9 / 4 : K) * ((ε0 * ε0) * (ε0 * ε0)) - ε1 * ε1 := by grind
    have := OrderedRing.mul_nonneg h32 hdiff
    grind
  have he04_le : ε0 * ε0 * ε0 * ε0 ≤ (1 / 268435456 : K) := by
    have ha : (0 : K) ≤ (1 / 16384 : K) - ε0 * ε0 := by grind
    have hb : (0 : K) ≤ (1 / 16384 : K) + ε0 * ε0 := by grind
    have := OrderedRing.mul_nonneg ha hb
    grind
  have he2_lt : ε2 < (1 / 67108864 : K) := by
    have hpos : (0 : K) ≤ (27 / 8 : K) := by grind
    have hdiff : (0 : K) ≤ (1 / 268435456 : K) - ε0 * ε0 * ε0 * ε0 := by grind
    have := OrderedRing.mul_nonneg hpos hdiff
    grind
  have he2_sq_nn : (0 : K) ≤ ε2 * ε2 := OrderedRing.mul_nonneg he2_nn he2_nn
  have hres_nn : (0 : K) ≤ 2 * ε2 - ε2 * ε2 := by
    have h2 : (0 : K) ≤ 2 - ε2 := by grind
    have := OrderedRing.mul_nonneg he2_nn h2
    grind
  exact ⟨he2_nn, he2_le_cube, he2_lt, hres_nn, by grind, by grind⟩

/-- **2-step Newton `rsqrt` enclosure for one-sided relative-error seed (`0 ≤ ε_0 ≤ 2^-7`)**:
    When `y_0 = (1 - ε_0) * x^{-1/2}` with `0 ≤ ε_0 ≤ 2^-7`, 2 Newton steps give:
    1. `0 ≤ ε_2 ≤ (3/2)^3 * ε_0^4 < 2^-26` (`27 / 2^31 < 1 / 2^26`), and
    2. `0 ≤ 1 - x * y_2^2 ≤ 2 * (3/2)^3 * ε_0^4 < 2^-25`! -/
theorem newton_rsqrt_two_step_rel_err_bound (x s ε0 : K) (hs : x * (s * s) = 1)
    (hlo : 0 ≤ ε0) (hhi : ε0 ≤ (1 / 128 : K)) :
    let y0 := (1 - ε0) * s
    let y1 := newtonStep x y0
    let y2 := newtonStep x y1
    let ε1 := ε0 * ε0 * (3 - ε0) / 2
    let ε2 := ε1 * ε1 * (3 - ε1) / 2
    y2 = (1 - ε2) * s ∧
    0 ≤ ε2 ∧
    ε2 ≤ (27 / 8 : K) * (ε0 * ε0 * ε0 * ε0) ∧
    ε2 < (1 / 67108864 : K) ∧
    0 ≤ 1 - x * (y2 * y2) ∧
    1 - x * (y2 * y2) ≤ 2 * ε2 ∧
    1 - x * (y2 * y2) < (1 / 33554432 : K) := by
  intro y0 y1 y2 ε1 ε2
  have hy1 : y1 = (1 - ε1) * s := newton_rel_err_step x s ε0 hs
  have hy2 : y2 = (1 - ε2) * s := by
    dsimp only [y2]; rw [hy1]; exact newton_rel_err_step x s ε1 hs
  have hres_eq : 1 - x * (y2 * y2) = 2 * ε2 - ε2 * ε2 := by
    rw [hy2]
    have : x * (((1 - ε2) * s) * ((1 - ε2) * s)) = (1 - ε2) * (1 - ε2) * (x * (s * s)) := by grind
    rw [this, hs]
    grind
  have hp := newton_rel_err_two_step_poly ε0 hlo hhi
  rw [hres_eq]
  exact ⟨hy2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩

/-- **2-step Newton `rsqrt` enclosure for two-sided relative-error seed (`|ε_0| ≤ 2^-7`)**:
    Even when `ε_0 ∈ [-2^-7, 2^-7]`, 2 Newton steps satisfy `0 ≤ ε_2 < 2^-26` and `0 ≤ 1 - x y_2^2 < 2^-25`! -/
private theorem newton_rel_err_two_step_twosided_poly (ε0 : K)
    (hlo : -(1 / 128 : K) ≤ ε0) (hhi : ε0 ≤ (1 / 128 : K)) :
    let ε1 := ε0 * ε0 * (3 - ε0) / 2
    let ε2 := ε1 * ε1 * (3 - ε1) / 2
    0 ≤ ε2 ∧
    ε2 < (1 / 67108864 : K) ∧
    0 ≤ 2 * ε2 - ε2 * ε2 ∧
    2 * ε2 - ε2 * ε2 < (1 / 33554432 : K) := by
  intro ε1 ε2
  have he0_sq_nn : (0 : K) ≤ ε0 * ε0 := by
    rcases LinearOrder.trichotomy (0 : K) ε0 with h | h | h
    · exact OrderedRing.mul_nonneg (Preorder.le_of_lt h) (Preorder.le_of_lt h)
    · rw [← h]; grind
    · have hn : (0 : K) ≤ -ε0 := by grind
      have := OrderedRing.mul_nonneg hn hn
      grind
  have he0_sq_le : ε0 * ε0 ≤ (1 / 16384 : K) := by
    have ha : (0 : K) ≤ ε0 + (1 / 128 : K) := by grind
    have hb : (0 : K) ≤ (1 / 128 : K) - ε0 := by grind
    have := OrderedRing.mul_nonneg ha hb
    grind
  have he1_nn : (0 : K) ≤ ε1 := by
    have h3 : (0 : K) ≤ (3 - ε0) / 2 := by grind
    have := OrderedRing.mul_nonneg he0_sq_nn h3
    grind
  have he1_le : ε1 ≤ (385 / 256 : K) * (ε0 * ε0) := by
    have h1 : (0 : K) ≤ (385 / 256 : K) - (3 - ε0) / 2 := by grind
    have := OrderedRing.mul_nonneg he0_sq_nn h1
    grind
  have he1_ub : ε1 ≤ (385 / 4194304 : K) := by
    have hpos : (0 : K) ≤ (385 / 256 : K) := by grind
    have hdiff : (0 : K) ≤ (1 / 16384 : K) - ε0 * ε0 := by grind
    have := OrderedRing.mul_nonneg hpos hdiff
    grind
  have he1_sq_nn : (0 : K) ≤ ε1 * ε1 := OrderedRing.mul_nonneg he1_nn he1_nn
  have he1_sq_ub : ε1 * ε1 ≤ (385 / 4194304 : K) * (385 / 4194304 : K) := by
    have ha : (0 : K) ≤ (385 / 4194304 : K) - ε1 := by grind
    have hb : (0 : K) ≤ (385 / 4194304 : K) + ε1 := by grind
    have := OrderedRing.mul_nonneg ha hb
    grind
  have he2_nn : (0 : K) ≤ ε2 := by
    have h3 : (0 : K) ≤ (3 - ε1) / 2 := by grind
    have := OrderedRing.mul_nonneg he1_sq_nn h3
    grind
  have he2_le_32 : ε2 ≤ (3 / 2 : K) * (ε1 * ε1) := by
    have h1 : (0 : K) ≤ ε1 / 2 := by grind
    have := OrderedRing.mul_nonneg he1_sq_nn h1
    grind
  have he2_lt : ε2 < (1 / 67108864 : K) := by
    have hpos : (0 : K) ≤ (3 / 2 : K) := by grind
    have hdiff : (0 : K) ≤ (385 / 4194304 : K) * (385 / 4194304 : K) - ε1 * ε1 := by grind
    have := OrderedRing.mul_nonneg hpos hdiff
    grind
  have he2_sq_nn : (0 : K) ≤ ε2 * ε2 := OrderedRing.mul_nonneg he2_nn he2_nn
  have hres_nn : (0 : K) ≤ 2 * ε2 - ε2 * ε2 := by
    have h2 : (0 : K) ≤ 2 - ε2 := by grind
    have := OrderedRing.mul_nonneg he2_nn h2
    grind
  exact ⟨he2_nn, he2_lt, hres_nn, by grind⟩

theorem newton_rsqrt_two_step_twosided_rel_err_bound (x s ε0 : K) (hs : x * (s * s) = 1)
    (hlo : -(1 / 128 : K) ≤ ε0) (hhi : ε0 ≤ (1 / 128 : K)) :
    let y0 := (1 - ε0) * s
    let y1 := newtonStep x y0
    let y2 := newtonStep x y1
    let ε1 := ε0 * ε0 * (3 - ε0) / 2
    let ε2 := ε1 * ε1 * (3 - ε1) / 2
    y2 = (1 - ε2) * s ∧
    0 ≤ ε2 ∧
    ε2 < (1 / 67108864 : K) ∧
    0 ≤ 1 - x * (y2 * y2) ∧
    1 - x * (y2 * y2) < (1 / 33554432 : K) := by
  intro y0 y1 y2 ε1 ε2
  have hy1 : y1 = (1 - ε1) * s := newton_rel_err_step x s ε0 hs
  have hy2 : y2 = (1 - ε2) * s := by
    dsimp only [y2]; rw [hy1]; exact newton_rel_err_step x s ε1 hs
  have hres_eq : 1 - x * (y2 * y2) = 2 * ε2 - ε2 * ε2 := by
    rw [hy2]
    have : x * (((1 - ε2) * s) * ((1 - ε2) * s)) = (1 - ε2) * (1 - ε2) * (x * (s * s)) := by grind
    rw [this, hs]
    grind
  have hp := newton_rel_err_two_step_twosided_poly ε0 hlo hhi
  rw [hres_eq]
  exact ⟨hy2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩

end NewtonRsqrt

end Hfhss.TwoPlane3pcSound
