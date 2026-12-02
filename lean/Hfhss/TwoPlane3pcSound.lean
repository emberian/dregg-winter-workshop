import Hfhss.AuthenticatedShares
import Hfhss.SettlementSoundness
import Hfhss.RnsTruncation
import Hfhss.DarkPouw
import Hfhss.WeightRandomizer
import Hfhss.GdnChunk

/-!
# Low-Round Two-Plane 3PC Soundness, `Ext2P61`/`Ext2M61` Batched MACs, Parallel-Prefix GDN Scan, & 2-Step Newton `rsqrt`

Mechanizes four core security and correctness pillars of the two-plane `Zm = F_p61 × F_m61`
three-party computation engine (`crates/dark-3pc-core/src/mpc/ring.rs`,
`crates/dark-pouw/src/threshold_decrypt.rs`, and
`crates/dark-pouw/src/bin/bonsai27b_full_layer0_3proc/{ring.rs, ringmpc.rs, rnsgates.rs, rnsspline.rs}`):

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
4. **Constructive `Ext2P61` & `Ext2M61` Fields, Polynomial Irreducibility, & Batched `verify_all_macs` Soundness**:
   - Constructs `fm61Field : FinFieldSpec Fm61` (`m61 = 2^61 - 1`), `Ext2P61 = GF(p61)[u]/(u^2 - 3)`,
     and `Ext2M61 = GF(m61)[i]/(i^2 + 1)` matching Rust character-for-character, with non-root proofs
     (`u2_sub_3_no_root_fp61`, `i2_add_1_no_root_fm61`, `neg_one_qnr_mod_m61`), degree-normalized
     polynomial irreducibility (`u2_sub_3_irreducible_fp61`, `i2_add_1_irreducible_fm61`), non-vanishing
     norms (`normExt2P61_ne_zero`, `normExt2M61_ne_zero`), and full `FinFieldSpec` instances
     (`ext2P61Field`, `ext2M61Field`).
   - Proves the sharp `< 2^-121.97` bound `p61_sq_gt_two_pow_121_97` (`2^12197 < (p61^2)^100 < (m61^2)^100`),
     models 3-custodian `verify_all_macs` (`ext2_batch_mac_complete`, `ext2_batch_mac_tot_eq_lincomb`,
     `corrupt_custodian_verify_eq_committed_lincomb`), proves batched linear-combination soundness
     `< 2^-121.97` independent of batch size `L` (`ext2_batch_lincomb_sound_lt_2pow_neg121_97`),
     joint key + batch-challenge 3PC soundness `< 2 / p61^2 < 2^-120.97` across all zero-divisor
     deviations (`ext2_two_plane_batch_mac_joint_sound`), and refutes reducible product-ring batch
     weights (`rejects_product_ring_batch_weight_zero_divisor`: `1 / p61 > 2^-61` vs `< 2^-121.97`).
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

/-! ## 4. Constructive `Ext2P61` & `Ext2M61` Fields, Polynomial Irreducibility, & Batched `Ext2` 3PC MAC Soundness -/

section Ext2FieldsAndBatchMac

/-- Residue `n mod p61` in `Fp61 = GF(p61)`. -/
def fp61OfNat (n : Nat) : Fp61 := ⟨n % p61, Nat.mod_lt n (by decide)⟩

/-- Residue `n mod m61` in `Fm61 = GF(m61)`. -/
def fm61OfNat (n : Nat) : Fm61 := ⟨n % m61, Nat.mod_lt n (by decide)⟩

/-- Constructive prime field `GF(m61)` (`m61 = 2^61 - 1`). -/
def fm61Field : FinFieldSpec Fm61 :=
  mkPrimeFieldSpec m61 (by decide) m61_is_prime

/-- Quadratic extension element `a0 + a1 * u` in `GF(p61)[u] / (u^2 - 3)` (`Ext2P61` in Rust). -/
structure Ext2P61 where
  a0 : Fp61
  a1 : Fp61
  deriving DecidableEq, Repr

namespace Ext2P61

def zero : Ext2P61 := ⟨fp61Field.zero, fp61Field.zero⟩
def one : Ext2P61 := ⟨fp61Field.one, fp61Field.zero⟩
def genU : Ext2P61 := ⟨fp61Field.zero, fp61Field.one⟩

def add (a b : Ext2P61) : Ext2P61 :=
  ⟨fp61Field.add a.a0 b.a0, fp61Field.add a.a1 b.a1⟩

def sub (a b : Ext2P61) : Ext2P61 :=
  ⟨fp61Field.sub a.a0 b.a0, fp61Field.sub a.a1 b.a1⟩

def neg (a : Ext2P61) : Ext2P61 :=
  ⟨fp61Field.neg a.a0, fp61Field.neg a.a1⟩

def scale (x : Ext2P61) (s : Fp61) : Ext2P61 :=
  ⟨fp61Field.mul s x.a0, fp61Field.mul s x.a1⟩

/-- Exact `Ext2P61` multiplication `(a0*b0 + 3*a1*b1, a0*b1 + a1*b0)` matching Rust `Ext2P61::mul`. -/
def mul (a b : Ext2P61) : Ext2P61 :=
  ⟨fp61Field.add (fp61Field.mul a.a0 b.a0) (fp61Field.mul (fp61OfNat 3) (fp61Field.mul a.a1 b.a1)),
   fp61Field.add (fp61Field.mul a.a0 b.a1) (fp61Field.mul a.a1 b.a0)⟩

end Ext2P61

abbrev mulExt2P61 : Ext2P61 → Ext2P61 → Ext2P61 := Ext2P61.mul

theorem ext2P61_genU_sq :
    Ext2P61.mul Ext2P61.genU Ext2P61.genU = ⟨fp61OfNat 3, fp61Field.zero⟩ ∧
    Ext2P61.sub (Ext2P61.mul Ext2P61.genU Ext2P61.genU) ⟨fp61OfNat 3, fp61Field.zero⟩ = Ext2P61.zero := by
  decide

/-- Quadratic extension element `a0 + a1 * i` in `GF(m61)[i] / (i^2 + 1)` (`Ext2M61` in Rust). -/
structure Ext2M61 where
  a0 : Fm61
  a1 : Fm61
  deriving DecidableEq, Repr

namespace Ext2M61

def zero : Ext2M61 := ⟨fm61Field.zero, fm61Field.zero⟩
def one : Ext2M61 := ⟨fm61Field.one, fm61Field.zero⟩
def genI : Ext2M61 := ⟨fm61Field.zero, fm61Field.one⟩

def add (a b : Ext2M61) : Ext2M61 :=
  ⟨fm61Field.add a.a0 b.a0, fm61Field.add a.a1 b.a1⟩

def sub (a b : Ext2M61) : Ext2M61 :=
  ⟨fm61Field.sub a.a0 b.a0, fm61Field.sub a.a1 b.a1⟩

def neg (a : Ext2M61) : Ext2M61 :=
  ⟨fm61Field.neg a.a0, fm61Field.neg a.a1⟩

def scale (x : Ext2M61) (s : Fm61) : Ext2M61 :=
  ⟨fm61Field.mul s x.a0, fm61Field.mul s x.a1⟩

/-- Exact `Ext2M61` multiplication `(a0*b0 - a1*b1, a0*b1 + a1*b0)` matching Rust `Ext2M61::mul`. -/
def mul (a b : Ext2M61) : Ext2M61 :=
  ⟨fm61Field.sub (fm61Field.mul a.a0 b.a0) (fm61Field.mul a.a1 b.a1),
   fm61Field.add (fm61Field.mul a.a0 b.a1) (fm61Field.mul a.a1 b.a0)⟩

end Ext2M61

abbrev mulExt2M61 : Ext2M61 → Ext2M61 → Ext2M61 := Ext2M61.mul

theorem ext2M61_genI_sq :
    Ext2M61.mul Ext2M61.genI Ext2M61.genI = ⟨fm61Field.neg fm61Field.one, fm61Field.zero⟩ ∧
    Ext2M61.add (Ext2M61.mul Ext2M61.genI Ext2M61.genI) Ext2M61.one = Ext2M61.zero := by
  decide

/-! ### `CommRing` Adapter & Generic Pure Quadratic Algebra over `FinFieldSpec` -/

private def specNatCast {E : Type} [DecidableEq E] (F : FinFieldSpec E) : Nat → E
  | 0 => F.zero
  | n + 1 => F.add (specNatCast F n) F.one

private def specIntCast {E : Type} [DecidableEq E] (F : FinFieldSpec E) : Int → E
  | .ofNat n => specNatCast F n
  | .negSucc n => F.neg (specNatCast F (n + 1))

private theorem spec_neg_zero {E : Type} [DecidableEq E] (F : FinFieldSpec E) :
    F.neg F.zero = F.zero := by
  have h := F.add_neg F.zero
  rw [F.zero_add] at h
  exact h

private theorem spec_neg_neg {E : Type} [DecidableEq E] (F : FinFieldSpec E) (a : E) :
    F.neg (F.neg a) = a := by
  apply F.add_left_cancel (a := F.neg a)
  rw [F.add_neg, F.neg_add]

@[instance_reducible] private def specToCommRing {E : Type} [DecidableEq E] (F : FinFieldSpec E) :
    Lean.Grind.CommRing E where
  add := F.add
  mul := F.mul
  neg := F.neg
  sub := F.sub
  natCast := ⟨specNatCast F⟩
  ofNat := fun n => ⟨specNatCast F n⟩
  intCast := ⟨specIntCast F⟩
  nsmul := ⟨fun n x => F.mul (specNatCast F n) x⟩
  zsmul := ⟨fun i x => F.mul (specIntCast F i) x⟩
  npow := ⟨fun x n => FinFieldSpec.pow F x n⟩
  add_zero := F.add_zero
  add_comm := F.add_comm
  add_assoc := F.add_assoc
  mul_assoc := F.mul_assoc
  mul_one := fun a => by show F.mul a (F.add F.zero F.one) = a; rw [F.zero_add, F.mul_one]
  one_mul := fun a => by show F.mul (F.add F.zero F.one) a = a; rw [F.zero_add, F.one_mul]
  left_distrib := F.left_distrib
  right_distrib := F.right_distrib
  zero_mul := F.zero_mul
  mul_zero := F.mul_zero
  pow_zero := fun _ => by show F.one = F.add F.zero F.one; rw [F.zero_add]
  pow_succ := fun a _ => F.mul_comm a _
  ofNat_succ := fun n => by
    show F.add (specNatCast F n) F.one = F.add (specNatCast F n) (F.add F.zero F.one)
    rw [F.zero_add]
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := F.neg_add
  sub_eq_add_neg := F.sub_eq_add_neg
  neg_zsmul := fun i a => by
    show F.mul (specIntCast F (-i)) a = F.neg (F.mul (specIntCast F i) a)
    rw [← F.neg_mul]
    congr 1
    match i with
    | .ofNat 0 => exact (spec_neg_zero F).symm
    | .ofNat (_ + 1) => rfl
    | .negSucc _ => exact (spec_neg_neg F _).symm
  zsmul_natCast_eq_nsmul := fun _ _ => rfl
  intCast_ofNat := fun _ => rfl
  intCast_neg := fun i => by
    show specIntCast F (-i) = F.neg (specIntCast F i)
    match i with
    | .ofNat 0 => exact (spec_neg_zero F).symm
    | .ofNat (_ + 1) => rfl
    | .negSucc _ => exact (spec_neg_neg F _).symm
  mul_comm := F.mul_comm

private theorem spec_one_eq {E : Type} [DecidableEq E] (F : FinFieldSpec E) :
    F.one = (letI := specToCommRing F; (1 : E)) := by
  show F.one = F.add F.zero F.one
  rw [F.zero_add]

section PureQuadRing
variable {R : Type} [CommRing R]

private theorem cr_eval_add (x a b pa pq : R) :
    (a + b) + x * (pa + pq) = (a + x * pa) + (b + x * pq) := by grind

private theorem cr_eval_scale (x c b pq : R) :
    c * b + x * (c * pq) = c * (b + x * pq) := by grind

private theorem cr_eval_mul (x c pcs pq : R) :
    c * pq + (0 + x * (pcs * pq)) = (c + x * pcs) * pq := by grind

private theorem cr_linear_root (g0 g1 inv1 : R) (h : g1 * inv1 = 1) :
    g0 + ((-g0 * inv1) * g1) = 0 := by grind

private theorem cr_eval_quad_sub (c root o : R) (ho : o = 1) :
    -c + root * (0 + root * (o + root * 0)) = root * root - c := by subst ho; grind

private theorem cr_norm_sub_id (c a0 a1 inv1 o : R) (ho : o = 1) (h : a1 * inv1 = o) :
    (a0 * inv1) * (a0 * inv1) - c = (a0 * a0 - c * (a1 * a1)) * (inv1 * inv1) := by subst ho; grind

private theorem cr_norm_add_id (a0 a1 inv1 o : R) (ho : o = 1) (h : a1 * inv1 = o) :
    (a0 * inv1) * (a0 * inv1) + o = (a0 * a0 + a1 * a1) * (inv1 * inv1) := by subst ho; grind

private theorem cr_quad_add_mul_assoc0 (c a0 a1 b0 b1 d0 d1 : R) :
    (a0 * b0 + c * (a1 * b1)) * d0 + c * ((a0 * b1 + a1 * b0) * d1) =
    a0 * (b0 * d0 + c * (b1 * d1)) + c * (a1 * (b0 * d1 + b1 * d0)) := by grind

private theorem cr_quad_add_mul_assoc1 (c a0 a1 b0 b1 d0 d1 : R) :
    (a0 * b0 + c * (a1 * b1)) * d1 + (a0 * b1 + a1 * b0) * d0 =
    a0 * (b0 * d1 + b1 * d0) + a1 * (b0 * d0 + c * (b1 * d1)) := by grind

private theorem cr_quad_add_mul_comm0 (c a0 a1 b0 b1 : R) :
    a0 * b0 + c * (a1 * b1) = b0 * a0 + c * (b1 * a1) := by grind

private theorem cr_quad_add_mul_comm1 (a0 a1 b0 b1 : R) :
    a0 * b1 + a1 * b0 = b0 * a1 + b1 * a0 := by grind

private theorem cr_quad_add_mul_one0 (c a0 a1 o : R) (ho : o = 1) :
    a0 * o + c * (a1 * 0) = a0 := by subst ho; grind

private theorem cr_quad_add_mul_one1 (a0 a1 o : R) (ho : o = 1) :
    a0 * 0 + a1 * o = a1 := by subst ho; grind

private theorem cr_quad_add_distrib0 (c a0 a1 b0 b1 d0 d1 : R) :
    a0 * (b0 + d0) + c * (a1 * (b1 + d1)) =
    (a0 * b0 + c * (a1 * b1)) + (a0 * d0 + c * (a1 * d1)) := by grind

private theorem cr_quad_add_distrib1 (a0 a1 b0 b1 d0 d1 : R) :
    a0 * (b1 + d1) + a1 * (b0 + d0) =
    (a0 * b1 + a1 * b0) + (a0 * d1 + a1 * d0) := by grind

private theorem cr_quad_add_inv0 (c a0 a1 inv o : R) (ho : o = 1)
    (h : (a0 * a0 - c * (a1 * a1)) * inv = o) :
    a0 * (a0 * inv) + c * (a1 * (-a1 * inv)) = o := by subst ho; grind

private theorem cr_quad_add_inv1 (a0 a1 inv : R) :
    a0 * (-a1 * inv) + a1 * (a0 * inv) = 0 := by grind

private theorem cr_quad_sub_mul_assoc0 (a0 a1 b0 b1 d0 d1 : R) :
    (a0 * b0 - a1 * b1) * d0 - (a0 * b1 + a1 * b0) * d1 =
    a0 * (b0 * d0 - b1 * d1) - a1 * (b0 * d1 + b1 * d0) := by grind

private theorem cr_quad_sub_mul_assoc1 (a0 a1 b0 b1 d0 d1 : R) :
    (a0 * b0 - a1 * b1) * d1 + (a0 * b1 + a1 * b0) * d0 =
    a0 * (b0 * d1 + b1 * d0) + a1 * (b0 * d0 - b1 * d1) := by grind

private theorem cr_quad_sub_mul_comm0 (a0 a1 b0 b1 : R) :
    a0 * b0 - a1 * b1 = b0 * a0 - b1 * a1 := by grind

private theorem cr_quad_sub_mul_one0 (a0 a1 o : R) (ho : o = 1) :
    a0 * o - a1 * 0 = a0 := by subst ho; grind

private theorem cr_quad_sub_distrib0 (a0 a1 b0 b1 d0 d1 : R) :
    a0 * (b0 + d0) - a1 * (b1 + d1) =
    (a0 * b0 - a1 * b1) + (a0 * d0 - a1 * d1) := by grind

private theorem cr_quad_sub_inv0 (a0 a1 inv o : R) (ho : o = 1)
    (h : (a0 * a0 + a1 * a1) * inv = o) :
    a0 * (a0 * inv) - a1 * (-a1 * inv) = o := by subst ho; grind

end PureQuadRing

/-! ### Quadratic Non-Residues & Polynomial Irreducibility of `u^2 - 3` mod `p61` and `i^2 + 1` mod `m61` -/

/-- `u^2 - 3` has no root in `Fp61 = GF(p61)`. -/
theorem u2_sub_3_no_root_fp61 (x : Fp61) :
    fp61Field.sub (fp61Field.mul x x) (fp61OfNat 3) ≠ fp61Field.zero := by
  intro h
  have hneg3 : fp61Field.neg (fp61OfNat 3) = ⟨p61 - 3, by rw [p61_eq_dec]; omega⟩ := by decide
  have hz0 : (⟨0, p61_pos⟩ : Fp61) = fp61Field.zero := rfl
  rw [fp61Field.sub_eq_add_neg, hneg3] at h
  apply three_qnr_mod_p61 x
  rw [hz0, fp61Field.zero_mul, fp61Field.zero_add]
  exact h

/-- `i^2 + 1` has no root in `Fm61 = GF(m61)` (`m61 = 2^61 - 1 ≡ 3 (mod 4)`). -/
theorem i2_add_1_no_root_fm61 (x : Fm61) :
    fm61Field.add (fm61Field.mul x x) fm61Field.one ≠ fm61Field.zero := by
  intro hroot
  have hx_nz : x ≠ fm61Field.zero := by
    intro hx0
    subst hx0
    rw [fm61Field.zero_mul, fm61Field.zero_add] at hroot
    exact fm61Field.one_ne_zero hroot
  have hsq_neg1 : fm61Field.mul x x = fm61Field.neg fm61Field.one := by
    have h1 := congrArg (fun z => fm61Field.add z (fm61Field.neg fm61Field.one)) hroot
    rw [fm61Field.add_assoc, fm61Field.add_neg, fm61Field.add_zero, fm61Field.zero_add] at h1
    exact h1
  have hneg1_val : (fm61Field.neg fm61Field.one).val = m61 - 1 := by decide
  have hx_sq : (x.val * x.val) % m61 = m61 - 1 := by
    have hv := congrArg Fin.val hsq_neg1
    rw [hneg1_val] at hv
    exact hv
  have hpow_sq : ∀ k : Nat, ((x.val * x.val) ^ k) % m61 = ((m61 - 1) ^ k) % m61 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod ((x.val * x.val) ^ k) (x.val * x.val),
          ih, hx_sq, Nat.mod_mul_mod]
  have hsq_m : ((m61 - 1) * (m61 - 1)) % m61 = 1 := by decide
  have hodd_pow : ∀ j : Nat, ((m61 - 1) ^ (2 * j + 1)) % m61 = m61 - 1 := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      have hexp : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      rw [hexp, Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc,
          Nat.mul_mod ((m61 - 1) ^ (2 * j + 1)), ih, hsq_m, Nat.mul_one,
          Nat.mod_eq_of_lt (by decide)]
  let k0 : Nat := 2 ^ 59 - 1
  have hk0 : (m61 - 1) / 2 = 2 * k0 + 1 := by decide
  have h2k : 2 * ((m61 - 1) / 2) = m61 - 1 := by decide
  have h1 := hpow_sq ((m61 - 1) / 2)
  have hpow2 : (x.val * x.val) ^ ((m61 - 1) / 2) = x.val ^ (m61 - 1) := by
    have : x.val * x.val = x.val ^ 2 := by simp [Nat.pow_succ]
    rw [this, ← Nat.pow_mul, h2k]
  rw [hpow2] at h1
  have hferm := fm61Field.pow_card_sub_one_eq_one x hx_nz
  have hferm_val := congrArg Fin.val hferm
  have hcard_m : fm61Field.card = m61 := rfl
  have hone_m : fm61Field.one.val = 1 := rfl
  rw [hcard_m, hone_m] at hferm_val
  unfold fm61Field at hferm_val
  rw [pow_finPrime_eq (by decide) m61_is_prime x (m61 - 1)] at hferm_val
  rw [hferm_val, hk0, hodd_pow k0] at h1
  have hm_dec : m61 - 1 = 2305843009213693950 := by decide
  omega

/-- `-1` is a quadratic non-residue modulo `m61 = 2^61 - 1`. -/
theorem neg_one_qnr_mod_m61 (x : Fm61) :
    fm61Field.mul x x ≠ fm61Field.neg fm61Field.one := by
  intro h
  apply i2_add_1_no_root_fm61 x
  rw [h, fm61Field.neg_add]

/-- Coefficient `k` of a univariate polynomial `p : List B` (`0` past `p.length`). -/
def polyCoef {B : Type} [DecidableEq B] (F : FinFieldSpec B) (p : List B) (k : Nat) : B :=
  p.getD k F.zero

/-- Extensional polynomial equality (comparing all coefficients `k : Nat`, invariant to trailing zeros). -/
def PolyEq {B : Type} [DecidableEq B] (F : FinFieldSpec B) (p q : List B) : Prop :=
  ∀ k : Nat, polyCoef F p k = polyCoef F q k

/-- Polynomial addition over `F : FinFieldSpec B`. -/
def polyAdd {B : Type} [DecidableEq B] (F : FinFieldSpec B) : List B → List B → List B
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => F.add a b :: polyAdd F p q

/-- Scalar-polynomial multiplication over `F : FinFieldSpec B`. -/
def polyScale {B : Type} [DecidableEq B] (F : FinFieldSpec B) (c : B) (q : List B) : List B :=
  q.map (F.mul c)

/-- Cauchy schoolbook polynomial multiplication over `F : FinFieldSpec B`. -/
def polyMul {B : Type} [DecidableEq B] (F : FinFieldSpec B) : List B → List B → List B
  | [], _ => []
  | c :: cs, q => polyAdd F (polyScale F c q) (F.zero :: polyMul F cs q)

/-- Strip trailing zero coefficients so degree cannot be inflated by `[..., 0]`. -/
def polyTrim {B : Type} [DecidableEq B] (F : FinFieldSpec B) : List B → List B
  | [] => []
  | c :: cs =>
    if polyTrim F cs == [] && c == F.zero then [] else c :: polyTrim F cs

/-- Canonical degree of `p : List B` (`0` for constant/zero polynomials; `deg [a0, ..., ad] = d` when `ad ≠ 0`). -/
def polyDeg {B : Type} [DecidableEq B] (F : FinFieldSpec B) (p : List B) : Nat :=
  (polyTrim F p).length - 1

private theorem polyCoef_nil {B : Type} [DecidableEq B] (F : FinFieldSpec B) (k : Nat) :
    polyCoef F [] k = F.zero := rfl

private theorem polyCoef_cons_zero {B : Type} [DecidableEq B] (F : FinFieldSpec B) (a : B) (p : List B) :
    polyCoef F (a :: p) 0 = a := rfl

private theorem polyCoef_cons_succ {B : Type} [DecidableEq B] (F : FinFieldSpec B) (a : B) (p : List B) (k : Nat) :
    polyCoef F (a :: p) (k + 1) = polyCoef F p k := rfl

private theorem polyCoef_gt_length_zero {B : Type} [DecidableEq B] (F : FinFieldSpec B) :
    ∀ (p : List B) (k : Nat), p.length ≤ k → polyCoef F p k = F.zero
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: ps, k + 1, h => polyCoef_gt_length_zero F ps k (by simp at h; omega)

private theorem polyCoef_polyTrim {B : Type} [DecidableEq B] (F : FinFieldSpec B) :
    ∀ (p : List B) (k : Nat), polyCoef F (polyTrim F p) k = polyCoef F p k
  | [], _ => rfl
  | c :: cs, k => by
    simp only [polyTrim]
    by_cases hcond : (polyTrim F cs == [] && c == F.zero) = true
    · simp only [hcond, ↓reduceIte]
      have hpair := Bool.and_eq_true_iff.mp hcond
      have ht : polyTrim F cs = [] := eq_of_beq hpair.1
      have hc : c = F.zero := eq_of_beq hpair.2
      cases k with
      | zero => simp [polyCoef_nil, polyCoef_cons_zero, hc]
      | succ k' =>
        rw [polyCoef_nil, polyCoef_cons_succ, ← polyCoef_polyTrim F cs k', ht, polyCoef_nil]
    · have hcf : (polyTrim F cs == [] && c == F.zero) = false := Bool.eq_false_iff.mpr hcond
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      cases k with
      | zero => rfl
      | succ k' => exact polyCoef_polyTrim F cs k'

private theorem polyTrim_last_nz {B : Type} [DecidableEq B] (F : FinFieldSpec B) :
    ∀ (p : List B), polyTrim F p ≠ [] →
      polyCoef F (polyTrim F p) ((polyTrim F p).length - 1) ≠ F.zero
  | [], h => False.elim (h rfl)
  | c :: cs, h => by
    cases hb : (polyTrim F cs == [] && c == F.zero)
    · have htrim_eq : polyTrim F (c :: cs) = c :: polyTrim F cs := by
        simp only [polyTrim, hb, Bool.false_eq_true, ↓reduceIte]
      rw [htrim_eq]
      cases ht : polyTrim F cs with
      | nil =>
        simp only [List.length_cons, List.length_nil, Nat.sub_self, polyCoef_cons_zero]
        intro hc0
        rw [ht, hc0] at hb
        simp at hb
      | cons d ds =>
        have ih := polyTrim_last_nz F cs (by rw [ht]; simp)
        rw [ht] at ih
        simpa [List.length_cons, polyCoef_cons_succ] using ih
    · exfalso
      apply h
      simp only [polyTrim, hb, ↓reduceIte]

private theorem polyCoef_polyAdd {B : Type} [DecidableEq B] (F : FinFieldSpec B) :
    ∀ (p q : List B) (k : Nat), polyCoef F (polyAdd F p q) k = F.add (polyCoef F p k) (polyCoef F q k)
  | [], q, k => by simp [polyAdd, polyCoef_nil, F.zero_add]
  | a :: p, [], k => by simp [polyAdd, polyCoef_nil, F.add_zero]
  | a :: p, b :: q, 0 => rfl
  | a :: p, b :: q, k + 1 => polyCoef_polyAdd F p q k

private theorem polyCoef_polyScale {B : Type} [DecidableEq B] (F : FinFieldSpec B) (c : B) :
    ∀ (q : List B) (k : Nat), polyCoef F (polyScale F c q) k = F.mul c (polyCoef F q k)
  | [], _ => by simp [polyScale, polyCoef_nil, F.mul_zero]
  | _ :: _, 0 => rfl
  | _ :: q, k + 1 => polyCoef_polyScale F c q k

private theorem polyCoef_polyMul_zero_left {B : Type} [DecidableEq B] (F : FinFieldSpec B) :
    ∀ (g h : List B), (∀ i, polyCoef F g i = F.zero) → ∀ k, polyCoef F (polyMul F g h) k = F.zero
  | [], _, _, _ => rfl
  | c :: cs, h, hg, k => by
    have hc0 : c = F.zero := hg 0
    have hcs : ∀ i, polyCoef F cs i = F.zero := fun i => hg (i + 1)
    simp only [polyMul]
    rw [polyCoef_polyAdd, polyCoef_polyScale, hc0, F.zero_mul, F.zero_add]
    cases k with
    | zero => rfl
    | succ k' => exact polyCoef_polyMul_zero_left F cs h hcs k'

private theorem polyCoef_polyMul_top {B : Type} [DecidableEq B] (F : FinFieldSpec B) (h : List B) (n : Nat)
    (hh : ∀ j, n < j → polyCoef F h j = F.zero) :
    ∀ (g : List B) (m : Nat),
      (∀ i, m < i → polyCoef F g i = F.zero) →
      (∀ k, m + n < k → polyCoef F (polyMul F g h) k = F.zero) ∧
      polyCoef F (polyMul F g h) (m + n) = F.mul (polyCoef F g m) (polyCoef F h n)
  | [], m, _ => by
    refine ⟨fun _ _ => rfl, ?_⟩
    simp [polyMul, polyCoef_nil, F.zero_mul]
  | c :: cs, 0, hg => by
    have hcs : ∀ i, polyCoef F cs i = F.zero := fun i => hg (i + 1) (Nat.zero_lt_succ i)
    have hmul0 := polyCoef_polyMul_zero_left F cs h hcs
    simp only [Nat.zero_add]
    refine ⟨fun k hk => ?_, ?_⟩
    · simp only [polyMul]
      rw [polyCoef_polyAdd, polyCoef_polyScale, hh k hk, F.mul_zero, F.zero_add]
      cases k with
      | zero => omega
      | succ k' => exact hmul0 k'
    · simp only [polyMul, polyCoef_cons_zero]
      rw [polyCoef_polyAdd, polyCoef_polyScale]
      cases n with
      | zero => simp [polyCoef_cons_zero, F.add_zero]
      | succ n' => rw [polyCoef_cons_succ, hmul0 n', F.add_zero]
  | c :: cs, m + 1, hg => by
    have hcs : ∀ i, m < i → polyCoef F cs i = F.zero := fun i hi => hg (i + 1) (Nat.succ_lt_succ hi)
    obtain ⟨ih_hi, ih_top⟩ := polyCoef_polyMul_top F h n hh cs m hcs
    refine ⟨fun k hk => ?_, ?_⟩
    · cases k with
      | zero => omega
      | succ k' =>
        simp only [polyMul]
        rw [polyCoef_polyAdd, polyCoef_polyScale, hh (k' + 1) (by omega), F.mul_zero, F.zero_add,
            polyCoef_cons_succ]
        exact ih_hi k' (by omega)
    · have hsum_eq : (m + 1) + n = (m + n) + 1 := by omega
      rw [hsum_eq]
      simp only [polyMul, polyCoef_cons_succ]
      rw [polyCoef_polyAdd, polyCoef_polyScale, hh ((m + n) + 1) (by omega), F.mul_zero, F.zero_add,
          polyCoef_cons_succ, ih_top]

private theorem evalPoly_polyAdd_local {B : Type} [DecidableEq B] (F : FinFieldSpec B) (x : B) :
    ∀ (p q : List B), F.evalPoly (polyAdd F p q) x = F.add (F.evalPoly p x) (F.evalPoly q x)
  | [], q => by simp [polyAdd, FinFieldSpec.evalPoly, F.zero_add]
  | a :: p, [] => by simp [polyAdd, FinFieldSpec.evalPoly, F.add_zero]
  | a :: p, b :: q => by
    simp only [polyAdd, FinFieldSpec.evalPoly]
    rw [evalPoly_polyAdd_local F x p q]
    exact @cr_eval_add B (specToCommRing F) x a b (F.evalPoly p x) (F.evalPoly q x)

private theorem evalPoly_polyScale_local {B : Type} [DecidableEq B] (F : FinFieldSpec B) (x c : B) :
    ∀ (q : List B), F.evalPoly (polyScale F c q) x = F.mul c (F.evalPoly q x)
  | [] => by simp [polyScale, FinFieldSpec.evalPoly, F.mul_zero]
  | b :: q => by
    show F.add (F.mul c b) (F.mul x (F.evalPoly (polyScale F c q) x)) =
         F.mul c (F.add b (F.mul x (F.evalPoly q x)))
    rw [evalPoly_polyScale_local F x c q]
    exact @cr_eval_scale B (specToCommRing F) x c b (F.evalPoly q x)

private theorem evalPoly_polyMul_local {B : Type} [DecidableEq B] (F : FinFieldSpec B) (x : B) :
    ∀ (p q : List B), F.evalPoly (polyMul F p q) x = F.mul (F.evalPoly p x) (F.evalPoly q x)
  | [], _ => by simp [polyMul, FinFieldSpec.evalPoly, F.zero_mul]
  | c :: cs, q => by
    simp only [polyMul]
    rw [evalPoly_polyAdd_local, evalPoly_polyScale_local]
    simp only [FinFieldSpec.evalPoly]
    rw [evalPoly_polyMul_local F x cs q]
    exact @cr_eval_mul B (specToCommRing F) x c (F.evalPoly cs x) (F.evalPoly q x)

private theorem evalPoly_zero_of_all_zero {B : Type} [DecidableEq B] (F : FinFieldSpec B) (x : B) :
    ∀ (p : List B), (∀ k, polyCoef F p k = F.zero) → F.evalPoly p x = F.zero
  | [], _ => rfl
  | c :: cs, hp => by
    have hc0 : c = F.zero := hp 0
    simp only [FinFieldSpec.evalPoly]
    rw [hc0, evalPoly_zero_of_all_zero F x cs (fun k => hp (k + 1)), F.mul_zero, F.add_zero]

private theorem evalPoly_of_polyEq {B : Type} [DecidableEq B] (F : FinFieldSpec B) (x : B) :
    ∀ (p q : List B), PolyEq F p q → F.evalPoly p x = F.evalPoly q x
  | [], [], _ => rfl
  | [], b :: qs, heq =>
    (evalPoly_zero_of_all_zero F x (b :: qs) (fun k => (heq k).symm)).symm
  | a :: ps, [], heq =>
    evalPoly_zero_of_all_zero F x (a :: ps) heq
  | a :: ps, b :: qs, heq => by
    have hab : a = b := heq 0
    simp only [FinFieldSpec.evalPoly]
    rw [hab, evalPoly_of_polyEq F x ps qs (fun k => heq (k + 1))]

private theorem evalPoly_deg_le_one {B : Type} [DecidableEq B] (F : FinFieldSpec B) (x : B) :
    ∀ (g : List B), (∀ i, 1 < i → polyCoef F g i = F.zero) →
      F.evalPoly g x = F.add (polyCoef F g 0) (F.mul x (polyCoef F g 1))
  | [], _ => by simp [FinFieldSpec.evalPoly, polyCoef_nil, F.mul_zero, F.add_zero]
  | [g0], _ => by simp [FinFieldSpec.evalPoly, polyCoef, F.mul_zero, F.add_zero]
  | g0 :: g1 :: rest, hg => by
    have hrest : ∀ k, polyCoef F rest k = F.zero := fun k => hg (k + 2) (by omega)
    simp only [FinFieldSpec.evalPoly, polyCoef_cons_zero, polyCoef_cons_succ]
    rw [evalPoly_zero_of_all_zero F x rest hrest, F.mul_zero, F.add_zero]

/-- **General Quadratic Polynomial Irreducibility over `FinFieldSpec`**:
    If `X^2 - c` has no root in `F`, then NO polynomials `g, h : List B` of positive canonical
    degree (`1 ≤ polyDeg F g`, `1 ≤ polyDeg F h`) satisfy `PolyEq F (polyMul F g h) [-c, 0, 1]`
    (nor `polyMul F g h = [-c, 0, 1]`). -/
theorem quad_irreducible_of_no_root {B : Type} [DecidableEq B] (F : FinFieldSpec B) (c : B)
    (hno_root : ∀ x : B, F.sub (F.mul x x) c ≠ F.zero)
    (g h : List B) (hdg : 1 ≤ polyDeg F g) (hdh : 1 ≤ polyDeg F h) :
    ¬ PolyEq F (polyMul F g h) [F.neg c, F.zero, F.one] ∧
    polyMul F g h ≠ [F.neg c, F.zero, F.one] := by
  have hnot_eq : ¬ PolyEq F (polyMul F g h) [F.neg c, F.zero, F.one] := by
    intro heq
    let dg := polyDeg F g
    let dh := polyDeg F h
    have htg_ne : polyTrim F g ≠ [] := by
      intro ht; unfold polyDeg at hdg; rw [ht] at hdg; simp at hdg
    have hth_ne : polyTrim F h ≠ [] := by
      intro ht; unfold polyDeg at hdh; rw [ht] at hdh; simp at hdh
    have htg_len : (polyTrim F g).length = dg + 1 := by
      cases ht : polyTrim F g with
      | nil => exact False.elim (htg_ne ht)
      | cons _ ts => dsimp [dg, polyDeg]; rw [ht]; simp
    have hth_len : (polyTrim F h).length = dh + 1 := by
      cases ht : polyTrim F h with
      | nil => exact False.elim (hth_ne ht)
      | cons _ ts => dsimp [dh, polyDeg]; rw [ht]; simp
    have hg_lead : polyCoef F g dg ≠ F.zero := by
      rw [← polyCoef_polyTrim F g dg]
      have : (polyTrim F g).length - 1 = dg := by omega
      rw [← this]
      exact polyTrim_last_nz F g htg_ne
    have hh_lead : polyCoef F h dh ≠ F.zero := by
      rw [← polyCoef_polyTrim F h dh]
      have : (polyTrim F h).length - 1 = dh := by omega
      rw [← this]
      exact polyTrim_last_nz F h hth_ne
    have hg_hi : ∀ i, dg < i → polyCoef F g i = F.zero := by
      intro i hi
      rw [← polyCoef_polyTrim F g i]
      exact polyCoef_gt_length_zero F (polyTrim F g) i (by omega)
    have hh_hi : ∀ j, dh < j → polyCoef F h j = F.zero := by
      intro j hj
      rw [← polyCoef_polyTrim F h j]
      exact polyCoef_gt_length_zero F (polyTrim F h) j (by omega)
    have htop := (polyCoef_polyMul_top F h dh hh_hi g dg hg_hi).2
    have hprod_nz : polyCoef F (polyMul F g h) (dg + dh) ≠ F.zero := by
      rw [htop]
      exact F.mul_ne_zero hg_lead hh_lead
    have hsum_le2 : dg + dh ≤ 2 := by
      by_cases hle : dg + dh ≤ 2
      · exact hle
      · exfalso
        apply hprod_nz
        rw [heq (dg + dh)]
        exact polyCoef_gt_length_zero F [F.neg c, F.zero, F.one] (dg + dh) (by simp; omega)
    have hdg1 : dg = 1 := by omega
    have hg1_nz : polyCoef F g 1 ≠ F.zero := hdg1 ▸ hg_lead
    have hg_deg1 : ∀ i, 1 < i → polyCoef F g i = F.zero := fun i hi => hg_hi i (by omega)
    let g0 := polyCoef F g 0
    let g1 := polyCoef F g 1
    let root := F.mul (F.neg g0) (F.inv g1)
    have hg_root : F.evalPoly g root = F.zero := by
      rw [evalPoly_deg_le_one F root g hg_deg1]
      have hinv : F.mul g1 (F.inv g1) = (letI := specToCommRing F; (1 : B)) := by
        rw [← spec_one_eq F]
        exact F.mul_inv_cancel g1 hg1_nz
      exact @cr_linear_root B (specToCommRing F) g0 g1 (F.inv g1) hinv
    have hev := evalPoly_of_polyEq F root _ _ heq
    rw [evalPoly_polyMul_local, hg_root, F.zero_mul] at hev
    have hrhs : F.evalPoly [F.neg c, F.zero, F.one] root = F.sub (F.mul root root) c := by
      simp only [FinFieldSpec.evalPoly]
      exact @cr_eval_quad_sub B (specToCommRing F) c root F.one (spec_one_eq F)
    rw [hrhs] at hev
    exact hno_root root hev.symm
  exact ⟨hnot_eq, fun hlist => hnot_eq (fun k => by rw [hlist])⟩

private theorem quad_irreducible_add_of_no_root {B : Type} [DecidableEq B] (F : FinFieldSpec B) (d : B)
    (hno_root : ∀ x : B, F.add (F.mul x x) d ≠ F.zero)
    (g h : List B) (hdg : 1 ≤ polyDeg F g) (hdh : 1 ≤ polyDeg F h) :
    ¬ PolyEq F (polyMul F g h) [d, F.zero, F.one] ∧
    polyMul F g h ≠ [d, F.zero, F.one] := by
  have hno_sub : ∀ x : B, F.sub (F.mul x x) (F.neg d) ≠ F.zero := by
    intro x
    rw [F.sub_eq_add_neg, spec_neg_neg F]
    exact hno_root x
  have hirr := quad_irreducible_of_no_root F (F.neg d) hno_sub g h hdg hdh
  rw [spec_neg_neg F] at hirr
  exact hirr

/-- **`u^2 - 3` is irreducible in `Fp61[u]`**:
    no positive-degree polynomials `g, h : List Fp61` satisfy `g * h = [-3, 0, 1]`. -/
theorem u2_sub_3_irreducible_fp61 (g h : List Fp61)
    (hdg : 1 ≤ polyDeg fp61Field g) (hdh : 1 ≤ polyDeg fp61Field h) :
    ¬ PolyEq fp61Field (polyMul fp61Field g h)
        [fp61Field.neg (fp61OfNat 3), fp61Field.zero, fp61Field.one] ∧
    polyMul fp61Field g h ≠ [fp61Field.neg (fp61OfNat 3), fp61Field.zero, fp61Field.one] :=
  quad_irreducible_of_no_root fp61Field (fp61OfNat 3) u2_sub_3_no_root_fp61 g h hdg hdh

/-- **`i^2 + 1` is irreducible in `Fm61[i]`**:
    no positive-degree polynomials `g, h : List Fm61` satisfy `g * h = [1, 0, 1]`. -/
theorem i2_add_1_irreducible_fm61 (g h : List Fm61)
    (hdg : 1 ≤ polyDeg fm61Field g) (hdh : 1 ≤ polyDeg fm61Field h) :
    ¬ PolyEq fm61Field (polyMul fm61Field g h) [fm61Field.one, fm61Field.zero, fm61Field.one] ∧
    polyMul fm61Field g h ≠ [fm61Field.one, fm61Field.zero, fm61Field.one] :=
  quad_irreducible_add_of_no_root fm61Field fm61Field.one i2_add_1_no_root_fm61 g h hdg hdh

/-! ### Norms, Inverses, `Fin` Bijections, and `FinFieldSpec` Instances for `Ext2P61` & `Ext2M61` -/

/-- Norm `a0^2 - 3 * a1^2` on `Ext2P61` matching Rust `p61_inv`. -/
def normExt2P61 (a : Ext2P61) : Fp61 :=
  fp61Field.sub (fp61Field.mul a.a0 a.a0) (fp61Field.mul (fp61OfNat 3) (fp61Field.mul a.a1 a.a1))

theorem normExt2P61_ne_zero (a : Ext2P61) (ha : a ≠ Ext2P61.zero) :
    normExt2P61 a ≠ fp61Field.zero := by
  intro hnz
  by_cases ha1 : a.a1 = fp61Field.zero
  · have ha0 : a.a0 ≠ fp61Field.zero := fun h0 => ha (by cases a; subst h0 ha1; rfl)
    unfold normExt2P61 at hnz
    rw [ha1, fp61Field.mul_zero, fp61Field.mul_zero, fp61Field.sub_eq_add_neg,
        spec_neg_zero fp61Field, fp61Field.add_zero] at hnz
    exact fp61Field.mul_ne_zero ha0 ha0 hnz
  · let inv1 := fp61Field.inv a.a1
    let x := fp61Field.mul a.a0 inv1
    have hinv : fp61Field.mul a.a1 inv1 = fp61Field.one := fp61Field.mul_inv_cancel a.a1 ha1
    have hsq : fp61Field.sub (fp61Field.mul x x) (fp61OfNat 3) =
        fp61Field.mul (normExt2P61 a) (fp61Field.mul inv1 inv1) :=
      @cr_norm_sub_id Fp61 (specToCommRing fp61Field) (fp61OfNat 3) a.a0 a.a1 inv1 fp61Field.one
        (spec_one_eq fp61Field) hinv
    rw [hnz, fp61Field.zero_mul] at hsq
    exact u2_sub_3_no_root_fp61 x hsq

/-- Multiplicative inverse `(a0 * norm⁻¹, -a1 * norm⁻¹)` in `Ext2P61` (`0 ↦ 0`) matching Rust `p61_inv`. -/
def invExt2P61 (a : Ext2P61) : Ext2P61 :=
  let inv := fp61Field.inv (normExt2P61 a)
  ⟨fp61Field.mul a.a0 inv, fp61Field.mul (fp61Field.neg a.a1) inv⟩

/-- Norm `a0^2 + a1^2` on `Ext2M61` matching Rust `m61_e2_inv`. -/
def normExt2M61 (a : Ext2M61) : Fm61 :=
  fm61Field.add (fm61Field.mul a.a0 a.a0) (fm61Field.mul a.a1 a.a1)

theorem normExt2M61_ne_zero (a : Ext2M61) (ha : a ≠ Ext2M61.zero) :
    normExt2M61 a ≠ fm61Field.zero := by
  intro hnz
  by_cases ha1 : a.a1 = fm61Field.zero
  · have ha0 : a.a0 ≠ fm61Field.zero := fun h0 => ha (by cases a; subst h0 ha1; rfl)
    unfold normExt2M61 at hnz
    rw [ha1, fm61Field.mul_zero, fm61Field.add_zero] at hnz
    exact fm61Field.mul_ne_zero ha0 ha0 hnz
  · let inv1 := fm61Field.inv a.a1
    let x := fm61Field.mul a.a0 inv1
    have hinv : fm61Field.mul a.a1 inv1 = fm61Field.one := fm61Field.mul_inv_cancel a.a1 ha1
    have hsq : fm61Field.add (fm61Field.mul x x) fm61Field.one =
        fm61Field.mul (normExt2M61 a) (fm61Field.mul inv1 inv1) :=
      @cr_norm_add_id Fm61 (specToCommRing fm61Field) a.a0 a.a1 inv1 fm61Field.one
        (spec_one_eq fm61Field) hinv
    rw [hnz, fm61Field.zero_mul] at hsq
    exact i2_add_1_no_root_fm61 x hsq

/-- Multiplicative inverse `(a0 * norm⁻¹, -a1 * norm⁻¹)` in `Ext2M61` (`0 ↦ 0`) matching Rust `m61_e2_inv`. -/
def invExt2M61 (a : Ext2M61) : Ext2M61 :=
  let inv := fm61Field.inv (normExt2M61 a)
  ⟨fm61Field.mul a.a0 inv, fm61Field.mul (fm61Field.neg a.a1) inv⟩

private theorem finPair_bound {q : Nat} (a0 a1 : Fin q) : a0.val + q * a1.val < q * q := by
  have hle : 1 + a1.val ≤ q := by have := a1.isLt; omega
  have hmul : q * (1 + a1.val) ≤ q * q := Nat.mul_le_mul_left q hle
  rw [Nat.mul_add, Nat.mul_one] at hmul
  have := a0.isLt
  omega

private theorem finDiv_bound {q : Nat} (i : Fin (q * q)) : i.val / q < q := by
  by_cases hge : q ≤ i.val / q
  · have hm := Nat.mul_le_mul_left q hge
    have hd := Nat.div_add_mod i.val q
    have := i.isLt
    omega
  · omega

private theorem finPair_rem_quot {q : Nat} (a0 a1 : Fin q) :
    (a0.val + q * a1.val) % q = a0.val ∧ (a0.val + q * a1.val) / q = a1.val := by
  have hrem : (a0.val + q * a1.val) % q = a0.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a0.isLt]
  refine ⟨hrem, ?_⟩
  have hdiv := Nat.div_add_mod (a0.val + q * a1.val) q
  rw [hrem] at hdiv
  by_cases hlt : (a0.val + q * a1.val) / q < a1.val
  · have := Nat.mul_le_mul_left q (by omega : (a0.val + q * a1.val) / q + 1 ≤ a1.val)
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  · by_cases hgt : a1.val < (a0.val + q * a1.val) / q
    · have := Nat.mul_le_mul_left q (by omega : a1.val + 1 ≤ (a0.val + q * a1.val) / q)
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    · omega

def ext2P61ToFin (u : Ext2P61) : Fin (p61 * p61) :=
  ⟨u.a0.val + p61 * u.a1.val, finPair_bound u.a0 u.a1⟩

def ext2P61OfFin (i : Fin (p61 * p61)) : Ext2P61 :=
  ⟨⟨i.val % p61, Nat.mod_lt _ (by decide)⟩, ⟨i.val / p61, finDiv_bound i⟩⟩

def ext2M61ToFin (u : Ext2M61) : Fin (m61 * m61) :=
  ⟨u.a0.val + m61 * u.a1.val, finPair_bound u.a0 u.a1⟩

def ext2M61OfFin (i : Fin (m61 * m61)) : Ext2M61 :=
  ⟨⟨i.val % m61, Nat.mod_lt _ (by decide)⟩, ⟨i.val / m61, finDiv_bound i⟩⟩

/-- Constructive `FinFieldSpec` for `Ext2P61 = GF(p61)[u] / (u^2 - 3)` (`card = p61 * p61`). -/
def ext2P61Field : FinFieldSpec Ext2P61 where
  card := p61 * p61
  card_gt_one := by decide
  zero := Ext2P61.zero
  one := Ext2P61.one
  add := Ext2P61.add
  sub := Ext2P61.sub
  neg := Ext2P61.neg
  mul := Ext2P61.mul
  inv := invExt2P61
  toFin := ext2P61ToFin
  ofFin := ext2P61OfFin
  toFin_ofFin := fun i => Fin.ext (by
    dsimp [ext2P61ToFin, ext2P61OfFin]
    have hd := Nat.div_add_mod i.val p61; omega)
  ofFin_toFin := fun u => by
    obtain ⟨hr, hq⟩ := finPair_rem_quot u.a0 u.a1
    cases u; dsimp [ext2P61ToFin, ext2P61OfFin] at hr hq ⊢
    congr <;> exact Fin.ext (by assumption)
  add_assoc := fun a b c => by simp [Ext2P61.add, fp61Field.add_assoc]
  add_comm := fun a b => by simp [Ext2P61.add, fp61Field.add_comm]
  add_zero := fun a => by cases a; simp [Ext2P61.add, Ext2P61.zero, fp61Field.add_zero]
  add_neg := fun a => by simp [Ext2P61.add, Ext2P61.neg, Ext2P61.zero, fp61Field.add_neg]
  sub_eq_add_neg := fun a b => by simp [Ext2P61.sub, Ext2P61.add, Ext2P61.neg, fp61Field.sub_eq_add_neg]
  mul_assoc := fun a b c => by
    unfold Ext2P61.mul; congr 1
    · exact @cr_quad_add_mul_assoc0 Fp61 (specToCommRing fp61Field) (fp61OfNat 3) a.a0 a.a1 b.a0 b.a1 c.a0 c.a1
    · exact @cr_quad_add_mul_assoc1 Fp61 (specToCommRing fp61Field) (fp61OfNat 3) a.a0 a.a1 b.a0 b.a1 c.a0 c.a1
  mul_comm := fun a b => by
    unfold Ext2P61.mul; congr 1
    · exact @cr_quad_add_mul_comm0 Fp61 (specToCommRing fp61Field) (fp61OfNat 3) a.a0 a.a1 b.a0 b.a1
    · exact @cr_quad_add_mul_comm1 Fp61 (specToCommRing fp61Field) a.a0 a.a1 b.a0 b.a1
  mul_one := fun a => by
    cases a with | mk a0 a1 =>
    unfold Ext2P61.mul Ext2P61.one; congr 1
    · exact @cr_quad_add_mul_one0 Fp61 (specToCommRing fp61Field) (fp61OfNat 3) a0 a1 fp61Field.one (spec_one_eq fp61Field)
    · exact @cr_quad_add_mul_one1 Fp61 (specToCommRing fp61Field) a0 a1 fp61Field.one (spec_one_eq fp61Field)
  left_distrib := fun a b c => by
    unfold Ext2P61.mul Ext2P61.add; congr 1
    · exact @cr_quad_add_distrib0 Fp61 (specToCommRing fp61Field) (fp61OfNat 3) a.a0 a.a1 b.a0 b.a1 c.a0 c.a1
    · exact @cr_quad_add_distrib1 Fp61 (specToCommRing fp61Field) a.a0 a.a1 b.a0 b.a1 c.a0 c.a1
  one_ne_zero := fun h => fp61Field.one_ne_zero (congrArg Ext2P61.a0 h)
  mul_inv_cancel := fun a ha => by
    have hnz := normExt2P61_ne_zero a ha
    have hinv : fp61Field.mul (normExt2P61 a) (fp61Field.inv (normExt2P61 a)) = fp61Field.one :=
      fp61Field.mul_inv_cancel (normExt2P61 a) hnz
    unfold Ext2P61.mul invExt2P61 Ext2P61.one; dsimp only; congr 1
    · exact @cr_quad_add_inv0 Fp61 (specToCommRing fp61Field) (fp61OfNat 3) a.a0 a.a1
        (fp61Field.inv (normExt2P61 a)) fp61Field.one (spec_one_eq fp61Field) hinv
    · exact @cr_quad_add_inv1 Fp61 (specToCommRing fp61Field) a.a0 a.a1 (fp61Field.inv (normExt2P61 a))

/-- Constructive `FinFieldSpec` for `Ext2M61 = GF(m61)[i] / (i^2 + 1)` (`card = m61 * m61`). -/
def ext2M61Field : FinFieldSpec Ext2M61 where
  card := m61 * m61
  card_gt_one := by decide
  zero := Ext2M61.zero
  one := Ext2M61.one
  add := Ext2M61.add
  sub := Ext2M61.sub
  neg := Ext2M61.neg
  mul := Ext2M61.mul
  inv := invExt2M61
  toFin := ext2M61ToFin
  ofFin := ext2M61OfFin
  toFin_ofFin := fun i => Fin.ext (by
    dsimp [ext2M61ToFin, ext2M61OfFin]
    have hd := Nat.div_add_mod i.val m61; omega)
  ofFin_toFin := fun u => by
    obtain ⟨hr, hq⟩ := finPair_rem_quot u.a0 u.a1
    cases u; dsimp [ext2M61ToFin, ext2M61OfFin] at hr hq ⊢
    congr <;> exact Fin.ext (by assumption)
  add_assoc := fun a b c => by simp [Ext2M61.add, fm61Field.add_assoc]
  add_comm := fun a b => by simp [Ext2M61.add, fm61Field.add_comm]
  add_zero := fun a => by cases a; simp [Ext2M61.add, Ext2M61.zero, fm61Field.add_zero]
  add_neg := fun a => by simp [Ext2M61.add, Ext2M61.neg, Ext2M61.zero, fm61Field.add_neg]
  sub_eq_add_neg := fun a b => by simp [Ext2M61.sub, Ext2M61.add, Ext2M61.neg, fm61Field.sub_eq_add_neg]
  mul_assoc := fun a b c => by
    unfold Ext2M61.mul; congr 1
    · exact @cr_quad_sub_mul_assoc0 Fm61 (specToCommRing fm61Field) a.a0 a.a1 b.a0 b.a1 c.a0 c.a1
    · exact @cr_quad_sub_mul_assoc1 Fm61 (specToCommRing fm61Field) a.a0 a.a1 b.a0 b.a1 c.a0 c.a1
  mul_comm := fun a b => by
    unfold Ext2M61.mul; congr 1
    · exact @cr_quad_sub_mul_comm0 Fm61 (specToCommRing fm61Field) a.a0 a.a1 b.a0 b.a1
    · exact @cr_quad_add_mul_comm1 Fm61 (specToCommRing fm61Field) a.a0 a.a1 b.a0 b.a1
  mul_one := fun a => by
    cases a with | mk a0 a1 =>
    unfold Ext2M61.mul Ext2M61.one; congr 1
    · exact @cr_quad_sub_mul_one0 Fm61 (specToCommRing fm61Field) a0 a1 fm61Field.one (spec_one_eq fm61Field)
    · exact @cr_quad_add_mul_one1 Fm61 (specToCommRing fm61Field) a0 a1 fm61Field.one (spec_one_eq fm61Field)
  left_distrib := fun a b c => by
    unfold Ext2M61.mul Ext2M61.add; congr 1
    · exact @cr_quad_sub_distrib0 Fm61 (specToCommRing fm61Field) a.a0 a.a1 b.a0 b.a1 c.a0 c.a1
    · exact @cr_quad_add_distrib1 Fm61 (specToCommRing fm61Field) a.a0 a.a1 b.a0 b.a1 c.a0 c.a1
  one_ne_zero := fun h => fm61Field.one_ne_zero (congrArg Ext2M61.a0 h)
  mul_inv_cancel := fun a ha => by
    have hnz := normExt2M61_ne_zero a ha
    have hinv : fm61Field.mul (normExt2M61 a) (fm61Field.inv (normExt2M61 a)) = fm61Field.one :=
      fm61Field.mul_inv_cancel (normExt2M61 a) hnz
    unfold Ext2M61.mul invExt2M61 Ext2M61.one; dsimp only; congr 1
    · exact @cr_quad_sub_inv0 Fm61 (specToCommRing fm61Field) a.a0 a.a1
        (fm61Field.inv (normExt2M61 a)) fm61Field.one (spec_one_eq fm61Field) hinv
    · exact @cr_quad_add_inv1 Fm61 (specToCommRing fm61Field) a.a0 a.a1 (fm61Field.inv (normExt2M61 a))

/-! ### Sharp `< 2^-121.97` Fractional Bit Bound & Product-Space Counting Lemmas -/

set_option exponentiation.threshold 16384

private theorem pow_pos_local {a : Nat} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by simp
  | n + 1 => Nat.mul_pos (pow_pos_local ha n) ha

private theorem pow_le_pow_left_local {a b : Nat} (h : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul (pow_le_pow_left_local h n) h

private theorem pow_lt_pow_left_local {a b : Nat} (h : a < b) : ∀ n : Nat, 0 < n → a ^ n < b ^ n
  | 0, hn => by omega
  | 1, _ => by simpa [Nat.pow_succ] using h
  | n + 2, _ => by
    have ih := pow_lt_pow_left_local h (n + 1) (by omega)
    have hb_pos : 0 < b := by omega
    rw [Nat.pow_succ b (n + 1), Nat.pow_succ a (n + 1)]
    exact Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left (a ^ (n + 1)) (Nat.le_of_lt h))
      (Nat.mul_lt_mul_of_pos_right ih hb_pos)

/-- **Sharp `< 2^-121.97` Numerical Bound (`p61_sq_gt_two_pow_121_97`)**:
    `2 * log_2(p61) = 121.977369... > 121.97` and `2 * log_2(m61) = 121.999... > 121.97`,
    certified in the Lean kernel via `127 * 2^54 < p61` and `2^1397 < 127^200`. -/
theorem p61_sq_gt_two_pow_121_97 :
    2 ^ 12197 < (p61 * p61) ^ 100 ∧ 2 ^ 12197 < (m61 * m61) ^ 100 := by
  have hcore : 2 ^ 1397 < 127 ^ 200 := by decide
  have hmul2 : 2 ^ 1397 * 2 ^ 10800 < 127 ^ 200 * 2 ^ 10800 :=
    Nat.mul_lt_mul_of_pos_right hcore (pow_pos_local (by decide) 10800)
  have hlhs : 2 ^ 1397 * 2 ^ 10800 = 2 ^ 12197 := by rw [← Nat.pow_add]
  have hrhs : 127 ^ 200 * 2 ^ 10800 = ((127 * 2 ^ 54) * (127 * 2 ^ 54)) ^ 100 := by
    have h54 : 2 ^ 10800 = (2 ^ 54) ^ 200 := by rw [← Nat.pow_mul]
    rw [h54, ← Nat.mul_pow 127 (2 ^ 54) 200]
  rw [hlhs, hrhs] at hmul2
  have hlt_p : (127 * 2 ^ 54) * (127 * 2 ^ 54) < p61 * p61 := by decide
  have hp : 2 ^ 12197 < (p61 * p61) ^ 100 :=
    Nat.lt_trans hmul2 (pow_lt_pow_left_local hlt_p 100 (by decide))
  have hlt_m : p61 * p61 < m61 * m61 := by decide
  have hm : 2 ^ 12197 < (m61 * m61) ^ 100 :=
    Nat.lt_trans hp (pow_lt_pow_left_local hlt_m 100 (by decide))
  exact ⟨hp, hm⟩

private theorem ext2P61_toFin_ofFin (i : Fin (p61 * p61)) : ext2P61ToFin (ext2P61OfFin i) = i :=
  ext2P61Field.toFin_ofFin i

private theorem ext2P61_ofFin_toFin (u : Ext2P61) : ext2P61OfFin (ext2P61ToFin u) = u :=
  ext2P61Field.ofFin_toFin u

private theorem ext2M61_toFin_ofFin (i : Fin (m61 * m61)) : ext2M61ToFin (ext2M61OfFin i) = i :=
  ext2M61Field.toFin_ofFin i

private theorem ext2M61_ofFin_toFin (u : Ext2M61) : ext2M61OfFin (ext2M61ToFin u) = u :=
  ext2M61Field.ofFin_toFin u

private theorem div_lt_of_lt_mul {k M N : Nat} (hk : k < M * N) : k / N < M := by
  by_cases hge : M ≤ k / N
  · have hm := Nat.mul_le_mul_left N hge
    have hd := Nat.div_add_mod k N
    rw [Nat.mul_comm M N] at hk
    omega
  · omega

private theorem mul_add_div_eq {m N : Nat} (j : Fin N) :
    (m * N + j.val) / N = m := by
  have hrem : (m * N + j.val) % N = j.val := by
    rw [Nat.mul_comm m N, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hd := Nat.div_add_mod (m * N + j.val) N
  rw [hrem] at hd
  by_cases hlt : (m * N + j.val) / N < m
  · have := Nat.mul_le_mul_left N (by omega : (m * N + j.val) / N + 1 ≤ m)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm N m] at this; omega
  · by_cases hgt : m < (m * N + j.val) / N
    · have := Nat.mul_le_mul_left N (by omega : m + 1 ≤ (m * N + j.val) / N)
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm N m] at this; omega
    · omega

private theorem finCount_const_false : ∀ n : Nat, finCount n (fun _ : Fin n => false) = 0
  | 0 => rfl
  | n + 1 => by simp [finCount, finCount_const_false n]

private theorem finCount_pos_of_true : ∀ (n : Nat) (P : Fin n → Bool) (w : Fin n),
    P w = true → 1 ≤ finCount n P
  | 0, _, w, _ => Fin.elim0 w
  | n + 1, P, w, hw => by
    simp only [finCount]
    by_cases hlast : w.val = n
    · have heq : w = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      rw [← heq, hw]; simp only [↓reduceIte]; omega
    · have hlt : w.val < n := by have := w.isLt; omega
      have := finCount_pos_of_true n (fun j => P ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨w.val, hlt⟩ hw
      omega

private theorem finCount_eq_one_of_unique_witness {n : Nat} (P : Fin n → Bool) (w : Fin n)
    (hw : P w = true) (huniq : ∀ i : Fin n, P i = true → i = w) :
    finCount n P = 1 := by
  have hge := finCount_pos_of_true n P w hw
  have hle : finCount n P ≤ 1 := by
    apply finCount_le_one_of_unique
    intro i j hi hj
    rw [huniq i hi, huniq j hj]
  omega

/-- Exact multiplicative factorization of `finCount` over `Fin (M * N)` for independent predicates. -/
theorem finCount_mul_prod : ∀ (M N : Nat) (hN : 0 < N) (P1 : Fin M → Bool) (P2 : Fin N → Bool),
    finCount (M * N) (fun k =>
      P1 ⟨k.val / N, div_lt_of_lt_mul k.isLt⟩ &&
      P2 ⟨k.val % N, Nat.mod_lt _ hN⟩) =
    finCount M P1 * finCount N P2
  | 0, N, _, _, _ => by
    rw [finCount_cast (Nat.zero_mul N)]
    simp [finCount]
  | m + 1, N, hN, P1, P2 => by
    have hm_eq : (m + 1) * N = m * N + N := by rw [Nat.add_mul, Nat.one_mul]
    rw [finCount_cast hm_eq, finCount_add_split (m * N) N]
    have ih := finCount_mul_prod m N hN (fun q => P1 ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩) P2
    dsimp only at ih ⊢
    rw [ih]
    have htail : (fun j : Fin N =>
        P1 ⟨(m * N + j.val) / N, div_lt_of_lt_mul (by have := j.isLt; omega)⟩ &&
        P2 ⟨(m * N + j.val) % N, Nat.mod_lt _ hN⟩) =
        (fun j : Fin N => P1 ⟨m, Nat.lt_succ_self m⟩ && P2 j) := by
      funext j
      have hd : (m * N + j.val) / N = m := mul_add_div_eq j
      have hr : (m * N + j.val) % N = j.val := by
        rw [Nat.mul_comm m N, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have h1 : (⟨(m * N + j.val) / N, div_lt_of_lt_mul (by have := j.isLt; omega)⟩ : Fin (m + 1)) =
          ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hd
      have h2 : (⟨(m * N + j.val) % N, Nat.mod_lt _ hN⟩ : Fin N) = j := Fin.ext hr
      rw [h1, h2]
    rw [htail]
    simp only [finCount]
    cases hb : P1 ⟨m, Nat.lt_succ_self m⟩
    · simp [finCount_const_false]
    · simp [Nat.add_mul]

/-- Stratified Fubini bound over `Fin (M * N)`: fibers with `bad q = false` have count `≤ B`,
    while fibers with `bad q = true` have count `≤ A + B`. -/
private theorem finCount_mul_split_bad : ∀ (M N A B : Nat),
    ∀ (P : Fin (M * N) → Bool) (bad : Fin M → Bool),
    (∀ q : Fin M, bad q = false →
      finCount N (fun r : Fin N => P ⟨q.val * N + r.val, by
        have hle : (q.val + 1) * N ≤ M * N := Nat.mul_le_mul_right N q.isLt
        rw [Nat.add_mul, Nat.one_mul] at hle; have := r.isLt; omega⟩) ≤ B) →
    (∀ q : Fin M, bad q = true →
      finCount N (fun r : Fin N => P ⟨q.val * N + r.val, by
        have hle : (q.val + 1) * N ≤ M * N := Nat.mul_le_mul_right N q.isLt
        rw [Nat.add_mul, Nat.one_mul] at hle; have := r.isLt; omega⟩) ≤ A + B) →
    finCount (M * N) P ≤ finCount M bad * A + M * B
  | 0, N, _, _, P, _, _, _ => by
    rw [finCount_cast (Nat.zero_mul N)]
    simp [finCount]
  | m + 1, N, A, B, P, bad, hgood, hbad => by
    have hm_eq : (m + 1) * N = m * N + N := by rw [Nat.add_mul, Nat.one_mul]
    rw [finCount_cast hm_eq, finCount_add_split (m * N) N]
    dsimp only
    have ih := finCount_mul_split_bad m N A B
      (fun i => P ⟨i.val, by have := i.isLt; omega⟩)
      (fun q => bad ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩)
      (fun q hq => hgood ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ hq)
      (fun q hq => hbad ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ hq)
    let cBad := finCount m (fun q => bad ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩)
    change finCount (m * N) (fun i => P ⟨i.val, _⟩) ≤ cBad * A + m * B at ih
    have hmb : (m + 1) * B = m * B + B := by rw [Nat.add_mul, Nat.one_mul]
    simp only [finCount]
    cases hb : bad ⟨m, Nat.lt_succ_self m⟩
    · have hlast := hgood ⟨m, Nat.lt_succ_self m⟩ hb
      dsimp only at hlast
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      change _ ≤ cBad * A + (m + 1) * B
      omega
    · have hlast := hbad ⟨m, Nat.lt_succ_self m⟩ hb
      dsimp only at hlast
      have hca : (cBad + 1) * A = cBad * A + A := by rw [Nat.add_mul, Nat.one_mul]
      simp only [↓reduceIte]
      change _ ≤ (cBad + 1) * A + (m + 1) * B
      omega

/-- Constructive base-`|E|` encoding `VecE d → Fin (|E|^d)` inverse to `decodeVecE`. -/
def encodeVecE {E : Type} [DecidableEq E] (F : FinFieldSpec E) :
    (d : Nat) → VecE (E := E) d → Fin (F.card ^ d)
  | 0, _ => ⟨0, by simp⟩
  | d + 1, v =>
    let pref := encodeVecE F d (fun k => v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
    let last := F.toFin (v ⟨d, Nat.lt_succ_self d⟩)
    ⟨pref.val * F.card + last.val, by
      rw [Nat.pow_succ F.card d]
      have hle : (pref.val + 1) * F.card ≤ F.card ^ d * F.card :=
        Nat.mul_le_mul_right F.card pref.isLt
      rw [Nat.add_mul, Nat.one_mul] at hle
      have := last.isLt; omega⟩

theorem decodeVecE_encodeVecE {E : Type} [DecidableEq E] (F : FinFieldSpec E) :
    ∀ (d : Nat) (v : VecE (E := E) d), decodeVecE F d (encodeVecE F d v) = v
  | 0, v => funext fun j => Fin.elim0 j
  | d + 1, v => by
    funext j
    let pref := encodeVecE F d (fun k => v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
    let last := F.toFin (v ⟨d, Nat.lt_succ_self d⟩)
    have hdiv : (pref.val * F.card + last.val) / F.card = pref.val := mul_add_div_eq last
    have hrem : (pref.val * F.card + last.val) % F.card = last.val := by
      rw [Nat.mul_comm pref.val F.card, Nat.mul_add_mod, Nat.mod_eq_of_lt last.isLt]
    unfold decodeVecE encodeVecE
    by_cases hjd : j.val = d
    · simp only [hjd, ↓reduceDIte]
      have heq_fin : (⟨(pref.val * F.card + last.val) % F.card,
          Nat.mod_lt _ (by have := F.card_gt_one; omega)⟩ : Fin F.card) = last := Fin.ext hrem
      rw [heq_fin]
      dsimp [last]
      rw [F.ofFin_toFin]
      exact congrArg v (Fin.ext hjd.symm)
    · simp only [hjd, ↓reduceDIte]
      have heq_pref : (⟨(pref.val * F.card + last.val) / F.card,
          by
            have hpow : F.card ^ (d + 1) = F.card ^ d * F.card := Nat.pow_succ F.card d
            rw [hdiv]; exact pref.isLt⟩ : Fin (F.card ^ d)) = pref := Fin.ext hdiv
      rw [heq_pref]
      have ih := congrFun (decodeVecE_encodeVecE F d (fun k => v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩))
        ⟨j.val, by have := j.isLt; omega⟩
      exact ih

theorem encodeVecE_decodeVecE {E : Type} [DecidableEq E] (F : FinFieldSpec E) :
    ∀ (d : Nat) (idx : Fin (F.card ^ d)), encodeVecE F d (decodeVecE F d idx) = idx
  | 0, idx => by
    apply Fin.ext
    have hlt : idx.val < 1 := by simpa using idx.isLt
    change 0 = idx.val
    omega
  | d + 1, idx => by
    have hc_pos : 0 < F.card := by have := F.card_gt_one; omega
    have hdiv_lt : idx.val / F.card < F.card ^ d := by
      have hlt : idx.val < F.card ^ d * F.card := by
        rw [← Nat.pow_succ F.card d]; exact idx.isLt
      exact div_lt_of_lt_mul hlt
    let q : Fin (F.card ^ d) := ⟨idx.val / F.card, hdiv_lt⟩
    let rem : Fin F.card := ⟨idx.val % F.card, Nat.mod_lt _ hc_pos⟩
    have hlast : decodeVecE F (d + 1) idx ⟨d, Nat.lt_succ_self d⟩ = F.ofFin rem := by
      unfold decodeVecE
      simp only [↓reduceDIte]
      exact congrArg F.ofFin (Fin.ext rfl)
    have hpref : (fun k : Fin d => decodeVecE F (d + 1) idx ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) =
        decodeVecE F d q := by
      funext k
      conv => lhs; unfold decodeVecE
      have hk_ne : k.val ≠ d := by have := k.isLt; omega
      simp [hk_ne, q]
    unfold encodeVecE
    apply Fin.ext
    dsimp only
    rw [hpref, encodeVecE_decodeVecE F d q, hlast, F.toFin_ofFin]
    dsimp [q, rem]
    have hd := Nat.div_add_mod idx.val F.card
    rw [Nat.mul_comm (idx.val / F.card) F.card]
    exact hd

/-! ### Batched `Ext2(p61) × Ext2(m61)` Linear Combinations & `verify_all_macs` 3PC Protocol -/

/-- Batched `Ext2P61` linear combination `∑_{k < L} chi_k * res_k` matching `verify_all_macs`. -/
def ext2LinCombP61 {L : Nat} (chis residuals : Fin L → Ext2P61) : Ext2P61 :=
  sumFinE ext2P61Field (fun k => Ext2P61.mul (chis k) (residuals k))

/-- Batched `Ext2M61` linear combination `∑_{k < L} chi_k * res_k` matching `verify_all_macs`. -/
def ext2LinCombM61 {L : Nat} (chis residuals : Fin L → Ext2M61) : Ext2M61 :=
  sumFinE ext2M61Field (fun k => Ext2M61.mul (chis k) (residuals k))

private theorem sumRangeE_congr {E : Type} [DecidableEq E] (F : FinFieldSpec E) :
    ∀ (n : Nat) (f g : Nat → E), (∀ k, k < n → f k = g k) → sumRangeE F n f = sumRangeE F n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [sumRangeE]
    rw [sumRangeE_congr F n f g (fun k hk => h k (by omega)), h n (Nat.lt_succ_self n)]

private theorem sumRangeE_zero {E : Type} [DecidableEq E] (F : FinFieldSpec E) :
    ∀ n : Nat, sumRangeE F n (fun _ => F.zero) = F.zero
  | 0 => rfl
  | n + 1 => by simp [sumRangeE, sumRangeE_zero F n, F.add_zero]

private theorem sumRangeE_add {E : Type} [DecidableEq E] (F : FinFieldSpec E) :
    ∀ (n : Nat) (f g : Nat → E),
      sumRangeE F n (fun k => F.add (f k) (g k)) = F.add (sumRangeE F n f) (sumRangeE F n g)
  | 0, _, _ => by simp [sumRangeE, F.add_zero]
  | n + 1, f, g => by
    simp only [sumRangeE, sumRangeE_add F n f g]
    rw [F.add_assoc, ← F.add_assoc (sumRangeE F n g) (f n) (g n),
        F.add_comm (sumRangeE F n g) (f n), F.add_assoc (f n), ← F.add_assoc]

private theorem sumFinE_congr {E : Type} [DecidableEq E] (F : FinFieldSpec E) {L : Nat}
    (f g : Fin L → E) (h : ∀ k : Fin L, f k = g k) : sumFinE F f = sumFinE F g := by
  unfold sumFinE
  exact sumRangeE_congr F L _ _ fun k hk => by simp [hk, h ⟨k, hk⟩]

private theorem sumFinE_zero {E : Type} [DecidableEq E] (F : FinFieldSpec E) (L : Nat) :
    sumFinE F (fun _ : Fin L => F.zero) = F.zero := by
  unfold sumFinE
  rw [sumRangeE_congr F L _ (fun _ => F.zero) (fun k hk => by simp [hk]), sumRangeE_zero]

private theorem sumFinE_add {E : Type} [DecidableEq E] (F : FinFieldSpec E) {L : Nat}
    (f g : Fin L → E) :
    sumFinE F (fun k => F.add (f k) (g k)) = F.add (sumFinE F f) (sumFinE F g) := by
  unfold sumFinE
  rw [← sumRangeE_add]
  exact sumRangeE_congr F L _ _ fun k hk => by simp [hk]

theorem ext2LinCombP61_eq_dotE {L : Nat} (chis residuals : Fin L → Ext2P61) :
    ext2LinCombP61 chis residuals = dotE ext2P61Field residuals chis :=
  sumFinE_congr ext2P61Field _ _ fun k => ext2P61Field.mul_comm (chis k) (residuals k)

theorem ext2LinCombM61_eq_dotE {L : Nat} (chis residuals : Fin L → Ext2M61) :
    ext2LinCombM61 chis residuals = dotE ext2M61Field residuals chis :=
  sumFinE_congr ext2M61Field _ _ fun k => ext2M61Field.mul_comm (chis k) (residuals k)

private theorem cr_scale_embed_p61_0 {R : Type} [CommRing R] (c x0 x1 s : R) :
    s * x0 = x0 * s + c * (x1 * 0) := by grind

private theorem cr_scale_embed_p61_1 {R : Type} [CommRing R] (x0 x1 s : R) :
    s * x1 = x0 * 0 + x1 * s := by grind

private theorem cr_scale_embed_m61_0 {R : Type} [CommRing R] (x0 x1 s : R) :
    s * x0 = x0 * s - x1 * 0 := by grind

/-- Base-field embedding `s ↦ (s, 0)` into `Ext2P61` turns `.scale s` into field multiplication. -/
def embedFp61 (s : Fp61) : Ext2P61 := ⟨s, fp61Field.zero⟩

/-- Base-field embedding `s ↦ (s, 0)` into `Ext2M61` turns `.scale s` into field multiplication. -/
def embedFm61 (s : Fm61) : Ext2M61 := ⟨s, fm61Field.zero⟩

theorem ext2P61_scale_eq_mul_embed (x : Ext2P61) (s : Fp61) :
    x.scale s = Ext2P61.mul x (embedFp61 s) := by
  unfold Ext2P61.scale Ext2P61.mul embedFp61; congr 1
  · exact @cr_scale_embed_p61_0 Fp61 (specToCommRing fp61Field) (fp61OfNat 3) x.a0 x.a1 s
  · exact @cr_scale_embed_p61_1 Fp61 (specToCommRing fp61Field) x.a0 x.a1 s

theorem ext2M61_scale_eq_mul_embed (x : Ext2M61) (s : Fm61) :
    x.scale s = Ext2M61.mul x (embedFm61 s) := by
  unfold Ext2M61.scale Ext2M61.mul embedFm61; congr 1
  · exact @cr_scale_embed_m61_0 Fm61 (specToCommRing fm61Field) x.a0 x.a1 s
  · exact @cr_scale_embed_p61_1 Fm61 (specToCommRing fm61Field) x.a0 x.a1 s

theorem embedFp61_add (a b : Fp61) :
    embedFp61 (fp61Field.add a b) = Ext2P61.add (embedFp61 a) (embedFp61 b) := by
  simp [embedFp61, Ext2P61.add, fp61Field.add_zero]

theorem embedFp61_sub (a b : Fp61) :
    embedFp61 (fp61Field.sub a b) = Ext2P61.sub (embedFp61 a) (embedFp61 b) := by
  simp [embedFp61, Ext2P61.sub, fp61Field.sub_self]

theorem embedFm61_add (a b : Fm61) :
    embedFm61 (fm61Field.add a b) = Ext2M61.add (embedFm61 a) (embedFm61 b) := by
  simp [embedFm61, Ext2M61.add, fm61Field.add_zero]

theorem embedFm61_sub (a b : Fm61) :
    embedFm61 (fm61Field.sub a b) = Ext2M61.sub (embedFm61 a) (embedFm61 b) := by
  simp [embedFm61, Ext2M61.sub, fm61Field.sub_self]

/-- 3-custodian share sums matching `threshold_decrypt.rs`. -/
def sum3Fp61 (v : Fin 3 → Fp61) : Fp61 :=
  fp61Field.add (fp61Field.add (v 0) (v 1)) (v 2)

def sum3Fm61 (v : Fin 3 → Fm61) : Fm61 :=
  fm61Field.add (fm61Field.add (v 0) (v 1)) (v 2)

def sum3Ext2P61 (v : Fin 3 → Ext2P61) : Ext2P61 :=
  Ext2P61.add (Ext2P61.add (v 0) (v 1)) (v 2)

def sum3Ext2M61 (v : Fin 3 → Ext2M61) : Ext2M61 :=
  Ext2M61.add (Ext2M61.add (v 0) (v 1)) (v 2)

/-- Pair-key to `alpha` mapping `[delta_1 + delta_2, delta_0, 0]` matching `TwoPlaneExt2Engine::new`. -/
def alphaOfDeltaP (deltaP : Fin 3 → Ext2P61) : Fin 3 → Ext2P61
  | ⟨0, _⟩ => Ext2P61.add (deltaP 1) (deltaP 2)
  | ⟨1, _⟩ => deltaP 0
  | ⟨2, _⟩ => Ext2P61.zero

def alphaOfDeltaQ (deltaQ : Fin 3 → Ext2M61) : Fin 3 → Ext2M61
  | ⟨0, _⟩ => Ext2M61.add (deltaQ 1) (deltaQ 2)
  | ⟨1, _⟩ => deltaQ 0
  | ⟨2, _⟩ => Ext2M61.zero

private theorem cr_alpha_sum {R : Type} [CommRing R] (d0 d1 d2 : R) :
    ((d1 + d2) + d0) + 0 = (d0 + d1) + d2 := by grind

theorem sum3Ext2P61_alphaOfDeltaP (deltaP : Fin 3 → Ext2P61) :
    sum3Ext2P61 (alphaOfDeltaP deltaP) = sum3Ext2P61 deltaP :=
  @cr_alpha_sum Ext2P61 (specToCommRing ext2P61Field) (deltaP 0) (deltaP 1) (deltaP 2)

theorem sum3Ext2M61_alphaOfDeltaQ (deltaQ : Fin 3 → Ext2M61) :
    sum3Ext2M61 (alphaOfDeltaQ deltaQ) = sum3Ext2M61 deltaQ :=
  @cr_alpha_sum Ext2M61 (specToCommRing ext2M61Field) (deltaQ 0) (deltaQ 1) (deltaQ 2)

/-- Per-custodian `sigma_p[p]` and `sigma_q[p]` accumulators in `verify_all_macs` (`threshold_decrypt.rs:601-612`). -/
def partySigmaP {L : Nat} (alphaP : Fin 3 → Ext2P61)
    (openedP : Fin L → Fp61) (mp' : Fin L → Fin 3 → Ext2P61)
    (chiP : Fin L → Ext2P61) (p : Fin 3) : Ext2P61 :=
  ext2LinCombP61 chiP (fun k => Ext2P61.sub (mp' k p) ((alphaP p).scale (openedP k)))

def partySigmaQ {L : Nat} (alphaQ : Fin 3 → Ext2M61)
    (openedQ : Fin L → Fm61) (mq' : Fin L → Fin 3 → Ext2M61)
    (chiQ : Fin L → Ext2M61) (p : Fin 3) : Ext2M61 :=
  ext2LinCombM61 chiQ (fun k => Ext2M61.sub (mq' k p) ((alphaQ p).scale (openedQ k)))

/-- Reconstructed `tot_p = sigma_p[0] + sigma_p[1] + sigma_p[2]` and `tot_q` (`threshold_decrypt.rs:614-621`). -/
def batchTotP {L : Nat} (alphaP : Fin 3 → Ext2P61)
    (openedP : Fin L → Fp61) (mp' : Fin L → Fin 3 → Ext2P61)
    (chiP : Fin L → Ext2P61) : Ext2P61 :=
  sum3Ext2P61 (partySigmaP alphaP openedP mp' chiP)

def batchTotQ {L : Nat} (alphaQ : Fin 3 → Ext2M61)
    (openedQ : Fin L → Fm61) (mq' : Fin L → Fin 3 → Ext2M61)
    (chiQ : Fin L → Ext2M61) : Ext2M61 :=
  sum3Ext2M61 (partySigmaQ alphaQ openedQ mq' chiQ)

/-- Boolean acceptance predicate of `verify_all_macs` (`tot_p == 0 && tot_q == 0`). -/
def verifyAllMacsAccept {L : Nat}
    (alphaP : Fin 3 → Ext2P61) (alphaQ : Fin 3 → Ext2M61)
    (openedP : Fin L → Fp61) (openedQ : Fin L → Fm61)
    (mp' : Fin L → Fin 3 → Ext2P61) (mq' : Fin L → Fin 3 → Ext2M61)
    (chiP : Fin L → Ext2P61) (chiQ : Fin L → Ext2M61) : Bool :=
  (batchTotP alphaP openedP mp' chiP == Ext2P61.zero) &&
  (batchTotQ alphaQ openedQ mq' chiQ == Ext2M61.zero)

private theorem cr_three_party_term {R : Type} [CommRing R]
    (chi m0 m1 m2 m0' m1' m2' a0 a1 a2 sv o : R)
    (hm : (m0 + m1) + m2 = ((a0 + a1) + a2) * sv) :
    (chi * (m0' - a0 * o) + chi * (m1' - a1 * o)) + chi * (m2' - a2 * o) =
    chi * ((((m0' + m1') + m2') - ((m0 + m1) + m2)) - ((a0 + a1) + a2) * (o - sv)) := by grind

/-- **Algebraic Residual Decomposition (`ext2_batch_mac_tot_eq_lincomb`)**:
    Under the honest MAC share invariants `sum3 (mp k) = globalDp.scale (sum3 (vp k))` and
    `sum3 (mq k) = globalDq.scale (sum3 (vq k))`, the reconstructed check totals equal
    `totP = ∑_k chiP k * (macErrP k - globalDp.scale (valErrP k))` and
    `totQ = ∑_k chiQ k * (macErrQ k - globalDq.scale (valErrQ k))`. -/
theorem ext2_batch_mac_tot_eq_lincomb {L : Nat}
    (alphaP : Fin 3 → Ext2P61) (alphaQ : Fin 3 → Ext2M61)
    (vp : Fin L → Fin 3 → Fp61) (vq : Fin L → Fin 3 → Fm61)
    (mp : Fin L → Fin 3 → Ext2P61) (mq : Fin L → Fin 3 → Ext2M61)
    (hmp : ∀ k : Fin L, sum3Ext2P61 (mp k) = (sum3Ext2P61 alphaP).scale (sum3Fp61 (vp k)))
    (hmq : ∀ k : Fin L, sum3Ext2M61 (mq k) = (sum3Ext2M61 alphaQ).scale (sum3Fm61 (vq k)))
    (openedP : Fin L → Fp61) (openedQ : Fin L → Fm61)
    (mp' : Fin L → Fin 3 → Ext2P61) (mq' : Fin L → Fin 3 → Ext2M61)
    (chiP : Fin L → Ext2P61) (chiQ : Fin L → Ext2M61) :
    let globalDp := sum3Ext2P61 alphaP
    let globalDq := sum3Ext2M61 alphaQ
    let valErrP := fun k => fp61Field.sub (openedP k) (sum3Fp61 (vp k))
    let valErrQ := fun k => fm61Field.sub (openedQ k) (sum3Fm61 (vq k))
    let macErrP := fun k => Ext2P61.sub (sum3Ext2P61 (mp' k)) (sum3Ext2P61 (mp k))
    let macErrQ := fun k => Ext2M61.sub (sum3Ext2M61 (mq' k)) (sum3Ext2M61 (mq k))
    batchTotP alphaP openedP mp' chiP =
      ext2LinCombP61 chiP (fun k => Ext2P61.sub (macErrP k) (globalDp.scale (valErrP k))) ∧
    batchTotQ alphaQ openedQ mq' chiQ =
      ext2LinCombM61 chiQ (fun k => Ext2M61.sub (macErrQ k) (globalDq.scale (valErrQ k))) := by
  constructor
  · unfold batchTotP sum3Ext2P61 partySigmaP ext2LinCombP61
    show ext2P61Field.add
      (ext2P61Field.add
        (sumFinE ext2P61Field fun k => Ext2P61.mul (chiP k) (Ext2P61.sub (mp' k 0) ((alphaP 0).scale (openedP k))))
        (sumFinE ext2P61Field fun k => Ext2P61.mul (chiP k) (Ext2P61.sub (mp' k 1) ((alphaP 1).scale (openedP k)))))
      (sumFinE ext2P61Field fun k => Ext2P61.mul (chiP k) (Ext2P61.sub (mp' k 2) ((alphaP 2).scale (openedP k)))) = _
    rw [← sumFinE_add, ← sumFinE_add]
    apply sumFinE_congr ext2P61Field
    intro k
    have hk := hmp k
    rw [ext2P61_scale_eq_mul_embed] at hk
    simp only [ext2P61_scale_eq_mul_embed, embedFp61_sub]
    exact @cr_three_party_term Ext2P61 (specToCommRing ext2P61Field)
      (chiP k) (mp k 0) (mp k 1) (mp k 2) (mp' k 0) (mp' k 1) (mp' k 2)
      (alphaP 0) (alphaP 1) (alphaP 2) (embedFp61 (sum3Fp61 (vp k))) (embedFp61 (openedP k)) hk
  · unfold batchTotQ sum3Ext2M61 partySigmaQ ext2LinCombM61
    show ext2M61Field.add
      (ext2M61Field.add
        (sumFinE ext2M61Field fun k => Ext2M61.mul (chiQ k) (Ext2M61.sub (mq' k 0) ((alphaQ 0).scale (openedQ k))))
        (sumFinE ext2M61Field fun k => Ext2M61.mul (chiQ k) (Ext2M61.sub (mq' k 1) ((alphaQ 1).scale (openedQ k)))))
      (sumFinE ext2M61Field fun k => Ext2M61.mul (chiQ k) (Ext2M61.sub (mq' k 2) ((alphaQ 2).scale (openedQ k)))) = _
    rw [← sumFinE_add, ← sumFinE_add]
    apply sumFinE_congr ext2M61Field
    intro k
    have hk := hmq k
    rw [ext2M61_scale_eq_mul_embed] at hk
    simp only [ext2M61_scale_eq_mul_embed, embedFm61_sub]
    exact @cr_three_party_term Ext2M61 (specToCommRing ext2M61Field)
      (chiQ k) (mq k 0) (mq k 1) (mq k 2) (mq' k 0) (mq' k 1) (mq' k 2)
      (alphaQ 0) (alphaQ 1) (alphaQ 2) (embedFm61 (sum3Fm61 (vq k))) (embedFm61 (openedQ k)) hk

private theorem cr_honest_zero_term {R : Type} [CommRing R] (chi m g v : R) :
    chi * ((m - m) - g * (v - v)) = 0 := by grind

/-- **Completeness of `verify_all_macs` (`ext2_batch_mac_complete`)**:
    Honest openings `openedP k = sum3 (vp k)`, `openedQ k = sum3 (vq k)` and honest MAC shares
    `(mp, mq)` yield `totP = 0 ∧ totQ = 0` (`verifyAllMacsAccept = true`) for ALL keys and ALL
    batch challenge vectors `(chiP, chiQ)`. -/
theorem ext2_batch_mac_complete {L : Nat}
    (alphaP : Fin 3 → Ext2P61) (alphaQ : Fin 3 → Ext2M61)
    (vp : Fin L → Fin 3 → Fp61) (vq : Fin L → Fin 3 → Fm61)
    (mp : Fin L → Fin 3 → Ext2P61) (mq : Fin L → Fin 3 → Ext2M61)
    (hmp : ∀ k : Fin L, sum3Ext2P61 (mp k) = (sum3Ext2P61 alphaP).scale (sum3Fp61 (vp k)))
    (hmq : ∀ k : Fin L, sum3Ext2M61 (mq k) = (sum3Ext2M61 alphaQ).scale (sum3Fm61 (vq k)))
    (chiP : Fin L → Ext2P61) (chiQ : Fin L → Ext2M61) :
    batchTotP alphaP (fun k => sum3Fp61 (vp k)) mp chiP = Ext2P61.zero ∧
    batchTotQ alphaQ (fun k => sum3Fm61 (vq k)) mq chiQ = Ext2M61.zero ∧
    verifyAllMacsAccept alphaP alphaQ (fun k => sum3Fp61 (vp k)) (fun k => sum3Fm61 (vq k))
      mp mq chiP chiQ = true := by
  obtain ⟨hp, hq⟩ := ext2_batch_mac_tot_eq_lincomb alphaP alphaQ vp vq mp mq hmp hmq
    (fun k => sum3Fp61 (vp k)) (fun k => sum3Fm61 (vq k)) mp mq chiP chiQ
  have hp0 : batchTotP alphaP (fun k => sum3Fp61 (vp k)) mp chiP = Ext2P61.zero := by
    rw [hp]
    unfold ext2LinCombP61
    rw [sumFinE_congr ext2P61Field _ (fun _ => ext2P61Field.zero)]
    · exact sumFinE_zero ext2P61Field L
    · intro k
      dsimp only
      rw [ext2P61_scale_eq_mul_embed, embedFp61_sub]
      exact @cr_honest_zero_term Ext2P61 (specToCommRing ext2P61Field)
        (chiP k) (sum3Ext2P61 (mp k)) (sum3Ext2P61 alphaP) (embedFp61 (sum3Fp61 (vp k)))
  have hq0 : batchTotQ alphaQ (fun k => sum3Fm61 (vq k)) mq chiQ = Ext2M61.zero := by
    rw [hq]
    unfold ext2LinCombM61
    rw [sumFinE_congr ext2M61Field _ (fun _ => ext2M61Field.zero)]
    · exact sumFinE_zero ext2M61Field L
    · intro k
      dsimp only
      rw [ext2M61_scale_eq_mul_embed, embedFm61_sub]
      exact @cr_honest_zero_term Ext2M61 (specToCommRing ext2M61Field)
        (chiQ k) (sum3Ext2M61 (mq k)) (sum3Ext2M61 alphaQ) (embedFm61 (sum3Fm61 (vq k)))
  refine ⟨hp0, hq0, ?_⟩
  unfold verifyAllMacsAccept
  simp [hp0, hq0]

/-! ### Batched `Ext2(p61) × Ext2(m61)` Linear-Combination Soundness (`< 2^-121.97`) -/

/-- Acceptance predicate on the joint challenge space `Fin ((p61 * p61)^L * (m61 * m61)^L)`. -/
def ext2BatchChallengeAccept {L : Nat} (resP : Fin L → Ext2P61) (resQ : Fin L → Ext2M61)
    (idx : Fin ((p61 * p61) ^ L * (m61 * m61) ^ L)) : Bool :=
  let hNQ : 0 < (m61 * m61) ^ L := card_pow_pos ext2M61Field L
  let idxP : Fin ((p61 * p61) ^ L) := ⟨idx.val / ((m61 * m61) ^ L), div_lt_of_lt_mul idx.isLt⟩
  let idxQ : Fin ((m61 * m61) ^ L) := ⟨idx.val % ((m61 * m61) ^ L), Nat.mod_lt _ hNQ⟩
  let chiP := decodeVecE ext2P61Field L idxP
  let chiQ := decodeVecE ext2M61Field L idxQ
  (ext2LinCombP61 chiP resP == Ext2P61.zero) &&
  (ext2LinCombM61 chiQ resQ == Ext2M61.zero)

/-- Exact count of accepting `(chiP, chiQ)` challenge pairs out of `(p61 * p61)^L * (m61 * m61)^L`. -/
def ext2BatchAcceptCount {L : Nat} (resP : Fin L → Ext2P61) (resQ : Fin L → Ext2M61) : Nat :=
  finCount ((p61 * p61) ^ L * (m61 * m61) ^ L) (ext2BatchChallengeAccept resP resQ)

private theorem frac_bit_bound_of_mul_le {A Q T : Nat}
    (hQ : 2 ^ 12197 < Q ^ 100) (hT : 0 < T) (hle : A * Q ≤ T) :
    A ^ 100 * 2 ^ 12197 < T ^ 100 := by
  have hpow : A ^ 100 * Q ^ 100 ≤ T ^ 100 := by
    rw [← Nat.mul_pow A Q 100]
    exact pow_le_pow_left_local hle 100
  rcases Nat.eq_zero_or_pos A with rfl | hApos
  · have h0 : 0 ^ 100 = 0 := by decide
    rw [h0, Nat.zero_mul]
    exact pow_lt_pow_left_local hT 100 (by decide)
  · have hA100 : 0 < A ^ 100 := pow_lt_pow_left_local hApos 100 (by decide)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hQ hA100) hpow

/-- **Batched `Ext2(p61) × Ext2(m61)` Linear-Combination Soundness (`ext2_batch_lincomb_sound_lt_2pow_neg121_97`)**:
    Directly over `ext2P61Field` and `ext2M61Field` (using their field inverses!), for ANY batch
    length `L` and ANY residual pair `(resP, resQ)` with `∃ k0 : Fin L, resP k0 ≠ 0 ∨ resQ k0 ≠ 0`
    (including zero-divisor residuals `(0, rQ)` and `(rP, 0)`!), the accepting challenge count
    out of `(p61^2)^L * (m61^2)^L` satisfies:
    1. `acceptCount * (p61 * p61) ≤ (p61 * p61)^L * (m61 * m61)^L`, and
    2. `acceptCount^100 * 2^12197 < ((p61 * p61)^L * (m61 * m61)^L)^100` (`< 2^-121.97`, independent of `L`!). -/
theorem ext2_batch_lincomb_sound_lt_2pow_neg121_97 {L : Nat}
    (resP : Fin L → Ext2P61) (resQ : Fin L → Ext2M61)
    (hne : ∃ k0 : Fin L, resP k0 ≠ Ext2P61.zero ∨ resQ k0 ≠ Ext2M61.zero) :
    ext2BatchAcceptCount resP resQ * (p61 * p61) ≤ (p61 * p61) ^ L * (m61 * m61) ^ L ∧
    (ext2BatchAcceptCount resP resQ) ^ 100 * 2 ^ 12197 <
      ((p61 * p61) ^ L * (m61 * m61) ^ L) ^ 100 := by
  have hNQ : 0 < (m61 * m61) ^ L := card_pow_pos ext2M61Field L
  have hNP : 0 < (p61 * p61) ^ L := card_pow_pos ext2P61Field L
  let PP : Fin ((p61 * p61) ^ L) → Bool :=
    fun idxP => ext2LinCombP61 (decodeVecE ext2P61Field L idxP) resP == Ext2P61.zero
  let PQ : Fin ((m61 * m61) ^ L) → Bool :=
    fun idxQ => ext2LinCombM61 (decodeVecE ext2M61Field L idxQ) resQ == Ext2M61.zero
  have hprod : ext2BatchAcceptCount resP resQ =
      finCount ((p61 * p61) ^ L) PP * finCount ((m61 * m61) ^ L) PQ :=
    finCount_mul_prod ((p61 * p61) ^ L) ((m61 * m61) ^ L) hNQ PP PQ
  obtain ⟨k0, hk0⟩ := hne
  have hL_eq : (L - 1) + 1 = L := by have := k0.isLt; omega
  have hmul_le : ext2BatchAcceptCount resP resQ * (p61 * p61) ≤
      (p61 * p61) ^ L * (m61 * m61) ^ L := by
    rw [hprod]
    rcases hk0 with hp_nz | hq_nz
    · have hcP : finCount ((p61 * p61) ^ L) PP ≤ (p61 * p61) ^ (L - 1) := by
        have hfun : PP = fun idxP => dotE ext2P61Field resP (decodeVecE ext2P61Field L idxP) == ext2P61Field.zero := by
          funext idxP; dsimp [PP]; rw [ext2LinCombP61_eq_dotE]; rfl
        rw [hfun]
        exact dotE_zero_count_le_pow_pred ext2P61Field L resP ⟨k0, hp_nz⟩
      have hcQ : finCount ((m61 * m61) ^ L) PQ ≤ (m61 * m61) ^ L := finCount_le_card _ _
      have hp_pow : (p61 * p61) ^ (L - 1) * (p61 * p61) = (p61 * p61) ^ L := by
        rw [← Nat.pow_succ (p61 * p61) (L - 1)]
        exact congrArg ((p61 * p61) ^ ·) hL_eq
      calc
        (finCount ((p61 * p61) ^ L) PP * finCount ((m61 * m61) ^ L) PQ) * (p61 * p61)
          = (finCount ((p61 * p61) ^ L) PP * (p61 * p61)) * finCount ((m61 * m61) ^ L) PQ := by
              rw [Nat.mul_assoc, Nat.mul_comm (finCount ((m61 * m61) ^ L) PQ), ← Nat.mul_assoc]
        _ ≤ ((p61 * p61) ^ (L - 1) * (p61 * p61)) * (m61 * m61) ^ L :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ hcP) hcQ
        _ = (p61 * p61) ^ L * (m61 * m61) ^ L := by rw [hp_pow]
    · have hcQ : finCount ((m61 * m61) ^ L) PQ ≤ (m61 * m61) ^ (L - 1) := by
        have hfun : PQ = fun idxQ => dotE ext2M61Field resQ (decodeVecE ext2M61Field L idxQ) == ext2M61Field.zero := by
          funext idxQ; dsimp [PQ]; rw [ext2LinCombM61_eq_dotE]; rfl
        rw [hfun]
        exact dotE_zero_count_le_pow_pred ext2M61Field L resQ ⟨k0, hq_nz⟩
      have hcP : finCount ((p61 * p61) ^ L) PP ≤ (p61 * p61) ^ L := finCount_le_card _ _
      have hpm : p61 * p61 ≤ m61 * m61 := by decide
      have hm_pow : (m61 * m61) ^ (L - 1) * (m61 * m61) = (m61 * m61) ^ L := by
        rw [← Nat.pow_succ (m61 * m61) (L - 1)]
        exact congrArg ((m61 * m61) ^ ·) hL_eq
      calc
        (finCount ((p61 * p61) ^ L) PP * finCount ((m61 * m61) ^ L) PQ) * (p61 * p61)
          = finCount ((p61 * p61) ^ L) PP * (finCount ((m61 * m61) ^ L) PQ * (p61 * p61)) :=
              Nat.mul_assoc _ _ _
        _ ≤ (p61 * p61) ^ L * ((m61 * m61) ^ (L - 1) * (m61 * m61)) :=
              Nat.mul_le_mul hcP (Nat.mul_le_mul hcQ hpm)
        _ = (p61 * p61) ^ L * (m61 * m61) ^ L := by rw [hm_pow]
  refine ⟨hmul_le, frac_bit_bound_of_mul_le p61_sq_gt_two_pow_121_97.1 (Nat.mul_pos hNP hNQ) hmul_le⟩

/-! ### Joint Key + Batch-Challenge End-to-End 3PC Soundness (`ext2_two_plane_batch_mac_joint_sound`) -/

/-- `k`-th residual in `Ext2P61` as a function of the unknown custodian pair-key `deltaP ∈ Ext2P61`,
    with adversary-known pair-key sum `knownDp`, value deviation `valErrP`, and committed `macErrP`. -/
def committedResP {L : Nat} (knownDp : Ext2P61) (valErrP : Fin L → Fp61)
    (macErrP : Fin L → Ext2P61) (deltaP : Ext2P61) (k : Fin L) : Ext2P61 :=
  Ext2P61.sub (macErrP k) ((Ext2P61.add knownDp deltaP).scale (valErrP k))

/-- `k`-th residual in `Ext2M61` as a function of the unknown custodian pair-key `deltaQ ∈ Ext2M61`. -/
def committedResQ {L : Nat} (knownDq : Ext2M61) (valErrQ : Fin L → Fm61)
    (macErrQ : Fin L → Ext2M61) (deltaQ : Ext2M61) (k : Fin L) : Ext2M61 :=
  Ext2M61.sub (macErrQ k) ((Ext2M61.add knownDq deltaQ).scale (valErrQ k))

/-- Dealer MAC share constructor (`threshold_decrypt.rs::dealer_auth_planes`) parameterized by `globalDp`. -/
def dealerMacSharesP (globalDp : Ext2P61) (vpVal : Fp61) (mask0 mask1 : Ext2P61) : Fin 3 → Ext2P61
  | ⟨0, _⟩ => mask0
  | ⟨1, _⟩ => mask1
  | ⟨2, _⟩ => Ext2P61.sub (Ext2P61.sub (globalDp.scale vpVal) mask0) mask1

def dealerMacSharesQ (globalDq : Ext2M61) (vqVal : Fm61) (mask0 mask1 : Ext2M61) : Fin 3 → Ext2M61
  | ⟨0, _⟩ => mask0
  | ⟨1, _⟩ => mask1
  | ⟨2, _⟩ => Ext2M61.sub (Ext2M61.sub (globalDq.scale vqVal) mask0) mask1

private theorem cr_dealer_sum {R : Type} [CommRing R] (t m0 m1 : R) :
    (m0 + m1) + ((t - m0) - m1) = t := by grind

/-- Adversary additive MAC tampering on corrupted custodian `c : Fin 3`. -/
def tamperCustodianMacP (c : Fin 3) (m : Fin 3 → Ext2P61) (err : Ext2P61) (p : Fin 3) : Ext2P61 :=
  if p == c then Ext2P61.add (m p) err else m p

def tamperCustodianMacQ (c : Fin 3) (m : Fin 3 → Ext2M61) (err : Ext2M61) (p : Fin 3) : Ext2M61 :=
  if p == c then Ext2M61.add (m p) err else m p

private theorem cr_tamper_sum0 {R : Type} [CommRing R] (m0 m1 m2 e : R) :
    (((m0 + e) + m1) + m2) - ((m0 + m1) + m2) = e := by grind
private theorem cr_tamper_sum1 {R : Type} [CommRing R] (m0 m1 m2 e : R) :
    ((m0 + (m1 + e)) + m2) - ((m0 + m1) + m2) = e := by grind
private theorem cr_tamper_sum2 {R : Type} [CommRing R] (m0 m1 m2 e : R) :
    ((m0 + m1) + (m2 + e)) - ((m0 + m1) + m2) = e := by grind

/-- Exact bridge from 3-custodian `verifyAllMacsAccept` with 1 corrupted custodian `c : Fin 3`
    (unknown pair-key `(deltaP, deltaQ)`) to `committedResP` and `committedResQ`. -/
theorem corrupt_custodian_verify_eq_committed_lincomb {L : Nat}
    (c : Fin 3) (knownDp : Ext2P61) (knownDq : Ext2M61)
    (deltaP : Ext2P61) (deltaQ : Ext2M61)
    (alphaP : Fin 3 → Ext2P61) (alphaQ : Fin 3 → Ext2M61)
    (halphaP : sum3Ext2P61 alphaP = Ext2P61.add knownDp deltaP)
    (halphaQ : sum3Ext2M61 alphaQ = Ext2M61.add knownDq deltaQ)
    (vp : Fin L → Fin 3 → Fp61) (vq : Fin L → Fin 3 → Fm61)
    (maskP0 maskP1 : Fin L → Ext2P61) (maskQ0 maskQ1 : Fin L → Ext2M61)
    (openedP : Fin L → Fp61) (openedQ : Fin L → Fm61)
    (macErrP : Fin L → Ext2P61) (macErrQ : Fin L → Ext2M61)
    (chiP : Fin L → Ext2P61) (chiQ : Fin L → Ext2M61) :
    let mp := fun k => dealerMacSharesP (Ext2P61.add knownDp deltaP) (sum3Fp61 (vp k)) (maskP0 k) (maskP1 k)
    let mq := fun k => dealerMacSharesQ (Ext2M61.add knownDq deltaQ) (sum3Fm61 (vq k)) (maskQ0 k) (maskQ1 k)
    let mp' := fun k => tamperCustodianMacP c (mp k) (macErrP k)
    let mq' := fun k => tamperCustodianMacQ c (mq k) (macErrQ k)
    let valErrP := fun k => fp61Field.sub (openedP k) (sum3Fp61 (vp k))
    let valErrQ := fun k => fm61Field.sub (openedQ k) (sum3Fm61 (vq k))
    verifyAllMacsAccept alphaP alphaQ openedP openedQ mp' mq' chiP chiQ =
      ((ext2LinCombP61 chiP (committedResP knownDp valErrP macErrP deltaP) == Ext2P61.zero) &&
       (ext2LinCombM61 chiQ (committedResQ knownDq valErrQ macErrQ deltaQ) == Ext2M61.zero)) := by
  intro mp mq mp' mq' valErrP valErrQ
  have hmp : ∀ k : Fin L, sum3Ext2P61 (mp k) = (sum3Ext2P61 alphaP).scale (sum3Fp61 (vp k)) := by
    intro k; rw [halphaP]
    exact @cr_dealer_sum Ext2P61 (specToCommRing ext2P61Field)
      ((Ext2P61.add knownDp deltaP).scale (sum3Fp61 (vp k))) (maskP0 k) (maskP1 k)
  have hmq : ∀ k : Fin L, sum3Ext2M61 (mq k) = (sum3Ext2M61 alphaQ).scale (sum3Fm61 (vq k)) := by
    intro k; rw [halphaQ]
    exact @cr_dealer_sum Ext2M61 (specToCommRing ext2M61Field)
      ((Ext2M61.add knownDq deltaQ).scale (sum3Fm61 (vq k))) (maskQ0 k) (maskQ1 k)
  obtain ⟨htotP, htotQ⟩ := ext2_batch_mac_tot_eq_lincomb alphaP alphaQ vp vq mp mq hmp hmq
    openedP openedQ mp' mq' chiP chiQ
  have htamP : ∀ k : Fin L, Ext2P61.sub (sum3Ext2P61 (mp' k)) (sum3Ext2P61 (mp k)) = macErrP k := by
    intro k
    rcases c with ⟨cv, hcv⟩
    have hc3 : cv = 0 ∨ cv = 1 ∨ cv = 2 := by omega
    rcases hc3 with rfl | rfl | rfl
    · exact @cr_tamper_sum0 Ext2P61 (specToCommRing ext2P61Field) (mp k 0) (mp k 1) (mp k 2) (macErrP k)
    · exact @cr_tamper_sum1 Ext2P61 (specToCommRing ext2P61Field) (mp k 0) (mp k 1) (mp k 2) (macErrP k)
    · exact @cr_tamper_sum2 Ext2P61 (specToCommRing ext2P61Field) (mp k 0) (mp k 1) (mp k 2) (macErrP k)
  have htamQ : ∀ k : Fin L, Ext2M61.sub (sum3Ext2M61 (mq' k)) (sum3Ext2M61 (mq k)) = macErrQ k := by
    intro k
    rcases c with ⟨cv, hcv⟩
    have hc3 : cv = 0 ∨ cv = 1 ∨ cv = 2 := by omega
    rcases hc3 with rfl | rfl | rfl
    · exact @cr_tamper_sum0 Ext2M61 (specToCommRing ext2M61Field) (mq k 0) (mq k 1) (mq k 2) (macErrQ k)
    · exact @cr_tamper_sum1 Ext2M61 (specToCommRing ext2M61Field) (mq k 0) (mq k 1) (mq k 2) (macErrQ k)
    · exact @cr_tamper_sum2 Ext2M61 (specToCommRing ext2M61Field) (mq k 0) (mq k 1) (mq k 2) (macErrQ k)
  unfold verifyAllMacsAccept
  rw [htotP, htotQ]
  have hcP : (fun k => Ext2P61.sub (Ext2P61.sub (sum3Ext2P61 (mp' k)) (sum3Ext2P61 (mp k)))
      ((sum3Ext2P61 alphaP).scale (valErrP k))) = committedResP knownDp valErrP macErrP deltaP := by
    funext k; rw [htamP k, halphaP]; rfl
  have hcQ : (fun k => Ext2M61.sub (Ext2M61.sub (sum3Ext2M61 (mq' k)) (sum3Ext2M61 (mq k)))
      ((sum3Ext2M61 alphaQ).scale (valErrQ k))) = committedResQ knownDq valErrQ macErrQ deltaQ := by
    funext k; rw [htamQ k, halphaQ]; rfl
  rw [hcP, hcQ]

private theorem cr_res_eq_zero_iff {R : Type} [CommRing R] (m kd d v : R)
    (h : m - (kd + d) * v = 0) : v * d + (kd * v - m) = 0 := by grind

private theorem committedResP_zero_count_le_one {L : Nat}
    (knownDp : Ext2P61) (valErrP : Fin L → Fp61) (macErrP : Fin L → Ext2P61)
    (k0 : Fin L) (hval : valErrP k0 ≠ fp61Field.zero) :
    finCount (p61 * p61) (fun i =>
      committedResP knownDp valErrP macErrP (ext2P61OfFin i) k0 == Ext2P61.zero) ≤ 1 := by
  apply finCount_le_one_of_unique
  intro i1 i2 h1 h2
  have eq1 : committedResP knownDp valErrP macErrP (ext2P61OfFin i1) k0 = Ext2P61.zero := eq_of_beq h1
  have eq2 : committedResP knownDp valErrP macErrP (ext2P61OfFin i2) k0 = Ext2P61.zero := eq_of_beq h2
  unfold committedResP at eq1 eq2
  rw [ext2P61_scale_eq_mul_embed] at eq1 eq2
  have hv_nz : embedFp61 (valErrP k0) ≠ ext2P61Field.zero :=
    fun hz => hval (congrArg Ext2P61.a0 hz)
  have l1 := @cr_res_eq_zero_iff Ext2P61 (specToCommRing ext2P61Field)
    (macErrP k0) knownDp (ext2P61OfFin i1) (embedFp61 (valErrP k0)) eq1
  have l2 := @cr_res_eq_zero_iff Ext2P61 (specToCommRing ext2P61Field)
    (macErrP k0) knownDp (ext2P61OfFin i2) (embedFp61 (valErrP k0)) eq2
  have hof := ext2P61Field.linear_unique hv_nz l1 l2
  have htf := congrArg ext2P61ToFin hof
  rw [ext2P61_toFin_ofFin, ext2P61_toFin_ofFin] at htf
  exact htf

private theorem committedResQ_zero_count_le_one {L : Nat}
    (knownDq : Ext2M61) (valErrQ : Fin L → Fm61) (macErrQ : Fin L → Ext2M61)
    (k0 : Fin L) (hval : valErrQ k0 ≠ fm61Field.zero) :
    finCount (m61 * m61) (fun i =>
      committedResQ knownDq valErrQ macErrQ (ext2M61OfFin i) k0 == Ext2M61.zero) ≤ 1 := by
  apply finCount_le_one_of_unique
  intro i1 i2 h1 h2
  have eq1 : committedResQ knownDq valErrQ macErrQ (ext2M61OfFin i1) k0 = Ext2M61.zero := eq_of_beq h1
  have eq2 : committedResQ knownDq valErrQ macErrQ (ext2M61OfFin i2) k0 = Ext2M61.zero := eq_of_beq h2
  unfold committedResQ at eq1 eq2
  rw [ext2M61_scale_eq_mul_embed] at eq1 eq2
  have hv_nz : embedFm61 (valErrQ k0) ≠ ext2M61Field.zero :=
    fun hz => hval (congrArg Ext2M61.a0 hz)
  have l1 := @cr_res_eq_zero_iff Ext2M61 (specToCommRing ext2M61Field)
    (macErrQ k0) knownDq (ext2M61OfFin i1) (embedFm61 (valErrQ k0)) eq1
  have l2 := @cr_res_eq_zero_iff Ext2M61 (specToCommRing ext2M61Field)
    (macErrQ k0) knownDq (ext2M61OfFin i2) (embedFm61 (valErrQ k0)) eq2
  have hof := ext2M61Field.linear_unique hv_nz l1 l2
  have htf := congrArg ext2M61ToFin hof
  rw [ext2M61_toFin_ofFin, ext2M61_toFin_ofFin] at htf
  exact htf

/-- Count of key pairs `(Δ_p, Δ_q) ∈ Ext2P61 × Ext2M61` (`(p61^2) * (m61^2)` total) annihilating
    the `k0`-th residual in both planes. -/
def ext2ResZeroKeyPairCount {L : Nat}
    (knownDp : Ext2P61) (knownDq : Ext2M61)
    (valErrP : Fin L → Fp61) (valErrQ : Fin L → Fm61)
    (macErrP : Fin L → Ext2P61) (macErrQ : Fin L → Ext2M61)
    (k0 : Fin L) : Nat :=
  finCount ((p61 * p61) * (m61 * m61)) fun idx =>
    let iP : Fin (p61 * p61) := ⟨idx.val / (m61 * m61), div_lt_of_lt_mul idx.isLt⟩
    let iQ : Fin (m61 * m61) := ⟨idx.val % (m61 * m61), Nat.mod_lt _ (by decide)⟩
    (committedResP knownDp valErrP macErrP (ext2P61OfFin iP) k0 == Ext2P61.zero) &&
    (committedResQ knownDq valErrQ macErrQ (ext2M61OfFin iQ) k0 == Ext2M61.zero)

private theorem pow_succ_left_eq (Q L : Nat) : Q ^ (L + 1) = Q * Q ^ L := by
  rw [Nat.pow_succ, Nat.mul_comm]

/-- Count of accepting `(Δ_p, chiP)` pairs in `Ext2P61 × Ext2P61^L` (`(p61^2)^(L + 1)` total). -/
def ext2PlanePJointAcceptCount {L : Nat}
    (knownDp : Ext2P61) (valErrP : Fin L → Fp61) (macErrP : Fin L → Ext2P61) : Nat :=
  let Q := p61 * p61
  finCount (Q ^ (L + 1)) fun idx =>
    have hlt : idx.val < Q * Q ^ L := by rw [← pow_succ_left_eq Q L]; exact idx.isLt
    let iKey : Fin Q := ⟨idx.val / (Q ^ L), div_lt_of_lt_mul hlt⟩
    let iChi : Fin (Q ^ L) := ⟨idx.val % (Q ^ L), Nat.mod_lt _ (card_pow_pos ext2P61Field L)⟩
    ext2LinCombP61 (decodeVecE ext2P61Field L iChi)
      (committedResP knownDp valErrP macErrP (ext2P61OfFin iKey)) == Ext2P61.zero

/-- Count of accepting `(Δ_q, chiQ)` pairs in `Ext2M61 × Ext2M61^L` (`(m61^2)^(L + 1)` total). -/
def ext2PlaneQJointAcceptCount {L : Nat}
    (knownDq : Ext2M61) (valErrQ : Fin L → Fm61) (macErrQ : Fin L → Ext2M61) : Nat :=
  let Q := m61 * m61
  finCount (Q ^ (L + 1)) fun idx =>
    have hlt : idx.val < Q * Q ^ L := by rw [← pow_succ_left_eq Q L]; exact idx.isLt
    let iKey : Fin Q := ⟨idx.val / (Q ^ L), div_lt_of_lt_mul hlt⟩
    let iChi : Fin (Q ^ L) := ⟨idx.val % (Q ^ L), Nat.mod_lt _ (card_pow_pos ext2M61Field L)⟩
    ext2LinCombM61 (decodeVecE ext2M61Field L iChi)
      (committedResQ knownDq valErrQ macErrQ (ext2M61OfFin iKey)) == Ext2M61.zero

/-- Full two-plane joint `(Δ_p, chiP, Δ_q, chiQ)` accepting count out of `(p61^2)^(L+1) * (m61^2)^(L+1)`. -/
def ext2TwoPlaneJointAcceptCount {L : Nat}
    (knownDp : Ext2P61) (knownDq : Ext2M61)
    (valErrP : Fin L → Fp61) (valErrQ : Fin L → Fm61)
    (macErrP : Fin L → Ext2P61) (macErrQ : Fin L → Ext2M61) : Nat :=
  let MP := (p61 * p61) ^ (L + 1)
  let MQ := (m61 * m61) ^ (L + 1)
  finCount (MP * MQ) fun idx =>
    have hMQ : 0 < MQ := card_pow_pos ext2M61Field (L + 1)
    let idxP : Fin MP := ⟨idx.val / MQ, div_lt_of_lt_mul idx.isLt⟩
    let idxQ : Fin MQ := ⟨idx.val % MQ, Nat.mod_lt _ hMQ⟩
    have hltP : idxP.val < (p61 * p61) * (p61 * p61) ^ L := by
      rw [← pow_succ_left_eq (p61 * p61) L]; exact idxP.isLt
    have hltQ : idxQ.val < (m61 * m61) * (m61 * m61) ^ L := by
      rw [← pow_succ_left_eq (m61 * m61) L]; exact idxQ.isLt
    let iKeyP : Fin (p61 * p61) := ⟨idxP.val / ((p61 * p61) ^ L), div_lt_of_lt_mul hltP⟩
    let iChiP : Fin ((p61 * p61) ^ L) :=
      ⟨idxP.val % ((p61 * p61) ^ L), Nat.mod_lt _ (card_pow_pos ext2P61Field L)⟩
    let iKeyQ : Fin (m61 * m61) := ⟨idxQ.val / ((m61 * m61) ^ L), div_lt_of_lt_mul hltQ⟩
    let iChiQ : Fin ((m61 * m61) ^ L) :=
      ⟨idxQ.val % ((m61 * m61) ^ L), Nat.mod_lt _ (card_pow_pos ext2M61Field L)⟩
    (ext2LinCombP61 (decodeVecE ext2P61Field L iChiP)
      (committedResP knownDp valErrP macErrP (ext2P61OfFin iKeyP)) == Ext2P61.zero) &&
    (ext2LinCombM61 (decodeVecE ext2M61Field L iChiQ)
      (committedResQ knownDq valErrQ macErrQ (ext2M61OfFin iKeyQ)) == Ext2M61.zero)

private theorem joint_120_97_of_lt_two {J Q R : Nat}
    (hQ : 2 ^ 12197 < Q ^ 100) (hR : 0 < R) (hlt : J < 2 * R) :
    J ^ 100 * 2 ^ 12097 < (Q * R) ^ 100 := by
  have hj100 : J ^ 100 < (2 * R) ^ 100 := pow_lt_pow_left_local hlt 100 (by decide)
  rw [Nat.mul_pow 2 R 100] at hj100
  have hmul1 : J ^ 100 * 2 ^ 12097 < (2 ^ 100 * R ^ 100) * 2 ^ 12097 :=
    Nat.mul_lt_mul_of_pos_right hj100 (pow_pos_local (by decide) 12097)
  have hrew : (2 ^ 100 * R ^ 100) * 2 ^ 12097 = 2 ^ 12197 * R ^ 100 := by
    rw [Nat.mul_assoc, Nat.mul_comm (R ^ 100), ← Nat.mul_assoc, ← Nat.pow_add]
  rw [hrew] at hmul1
  have hR100 : 0 < R ^ 100 := pow_lt_pow_left_local hR 100 (by decide)
  have hmul2 : 2 ^ 12197 * R ^ 100 < Q ^ 100 * R ^ 100 :=
    Nat.mul_lt_mul_of_pos_right hQ hR100
  rw [← Nat.mul_pow Q R 100] at hmul2
  exact Nat.lt_trans hmul1 hmul2

private theorem plane_joint_bound_generic {E : Type} [DecidableEq E]
    (F : FinFieldSpec E) (Q : Nat) (hcard : F.card = Q)
    (hQ_121 : 2 ^ 12197 < Q ^ 100)
    {L : Nat} (res : E → Fin L → E) (k0 : Fin L)
    (hbad_le1 : finCount Q (fun q => res (F.ofFin (hcard ▸ q)) k0 == F.zero) ≤ 1) :
    let jointCnt := finCount (Q ^ (L + 1)) fun idx =>
      have hlt : idx.val < Q * Q ^ L := by rw [← pow_succ_left_eq Q L]; exact idx.isLt
      let iKey : Fin Q := ⟨idx.val / (Q ^ L), div_lt_of_lt_mul hlt⟩
      let iChi : Fin (Q ^ L) := ⟨idx.val % (Q ^ L), Nat.mod_lt _ (hcard ▸ card_pow_pos F L)⟩
      dotE F (res (F.ofFin (hcard ▸ iKey))) (decodeVecE F L (hcard ▸ iChi)) == F.zero
    jointCnt ≤ (2 * Q - 1) * Q ^ (L - 1) ∧
    jointCnt < 2 * Q ^ L ∧
    jointCnt ^ 100 * 2 ^ 12097 < (Q ^ (L + 1)) ^ 100 := by
  subst hcard
  intro jointCnt
  have hQ_gt1 : 1 < F.card := F.card_gt_one
  have hQL_pos : 0 < F.card ^ L := card_pow_pos F L
  have hQL1_pos : 0 < F.card ^ (L - 1) := card_pow_pos F (L - 1)
  have hL_eq : (L - 1) + 1 = L := by have := k0.isLt; omega
  have hQL_split : F.card * F.card ^ (L - 1) = F.card ^ L := by
    rw [Nat.mul_comm, ← Nat.pow_succ F.card (L - 1)]
    exact congrArg (F.card ^ ·) hL_eq
  let A := (F.card - 1) * F.card ^ (L - 1)
  let B := F.card ^ (L - 1)
  have hAB : A + B = F.card ^ L := by
    dsimp [A, B]
    have : (F.card - 1) * F.card ^ (L - 1) + F.card ^ (L - 1) =
        ((F.card - 1) + 1) * F.card ^ (L - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [this, show (F.card - 1) + 1 = F.card by omega, hQL_split]
  let bad : Fin F.card → Bool := fun q => res (F.ofFin q) k0 == F.zero
  let P' : Fin (F.card * F.card ^ L) → Bool := fun idx =>
    let iKey : Fin F.card := ⟨idx.val / (F.card ^ L), div_lt_of_lt_mul idx.isLt⟩
    let iChi : Fin (F.card ^ L) := ⟨idx.val % (F.card ^ L), Nat.mod_lt _ hQL_pos⟩
    dotE F (res (F.ofFin iKey)) (decodeVecE F L iChi) == F.zero
  have hcast : jointCnt = finCount (F.card * F.card ^ L) P' :=
    finCount_cast (pow_succ_left_eq F.card L) _
  have hfib_eq : ∀ (q : Fin F.card),
      (fun r : Fin (F.card ^ L) => P' ⟨q.val * F.card ^ L + r.val, by
        have hle : (q.val + 1) * F.card ^ L ≤ F.card * F.card ^ L := Nat.mul_le_mul_right _ q.isLt
        rw [Nat.add_mul, Nat.one_mul] at hle; have := r.isLt; omega⟩) =
      (fun r : Fin (F.card ^ L) => dotE F (res (F.ofFin q)) (decodeVecE F L r) == F.zero) := by
    intro q; funext r
    have hd : (q.val * F.card ^ L + r.val) / (F.card ^ L) = q.val := mul_add_div_eq r
    have hr : (q.val * F.card ^ L + r.val) % (F.card ^ L) = r.val := by
      rw [Nat.mul_comm q.val (F.card ^ L), Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    dsimp [P']
    have hq_eq : (⟨(q.val * F.card ^ L + r.val) / (F.card ^ L),
        div_lt_of_lt_mul (by
          have hle : (q.val + 1) * F.card ^ L ≤ F.card * F.card ^ L := Nat.mul_le_mul_right _ q.isLt
          rw [Nat.add_mul, Nat.one_mul] at hle; have := r.isLt; omega)⟩ : Fin F.card) = q := Fin.ext hd
    have hr_eq : (⟨(q.val * F.card ^ L + r.val) % (F.card ^ L), Nat.mod_lt _ hQL_pos⟩ : Fin (F.card ^ L)) = r := Fin.ext hr
    rw [hq_eq, hr_eq]
  have hsplit := finCount_mul_split_bad F.card (F.card ^ L) A B P' bad
    (fun q hgood => by
      rw [hfib_eq q]
      have hnz : res (F.ofFin q) k0 ≠ F.zero := by
        intro hz; dsimp [bad] at hgood; rw [hz] at hgood; simp at hgood
      exact dotE_zero_count_le_pow_pred F L _ ⟨k0, hnz⟩)
    (fun _ _ => by rw [hAB]; exact finCount_le_card _ _)
  have hle_2Q1 : jointCnt ≤ (2 * F.card - 1) * F.card ^ (L - 1) := by
    rw [hcast]
    have hstep1 : finCount F.card bad * A + F.card * B ≤ 1 * A + F.card * B :=
      Nat.add_le_add_right (Nat.mul_le_mul_right A hbad_le1) (F.card * B)
    have hstep2 : 1 * A + F.card * B = (2 * F.card - 1) * F.card ^ (L - 1) := by
      dsimp [A, B]
      rw [Nat.one_mul, ← Nat.add_mul]
      exact congrArg (· * F.card ^ (L - 1)) (by omega)
    rw [hstep2] at hstep1
    exact Nat.le_trans hsplit hstep1
  have hlt_2QL : jointCnt < 2 * F.card ^ L := by
    have hstrict : (2 * F.card - 1) * F.card ^ (L - 1) < (2 * F.card) * F.card ^ (L - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) hQL1_pos
    rw [Nat.mul_assoc 2 F.card, hQL_split] at hstrict
    exact Nat.lt_of_le_of_lt hle_2Q1 hstrict
  have h120 : jointCnt ^ 100 * 2 ^ 12097 < (F.card ^ (L + 1)) ^ 100 := by
    rw [pow_succ_left_eq F.card L]
    exact joint_120_97_of_lt_two hQ_121 hQL_pos hlt_2QL
  exact ⟨hle_2Q1, hlt_2QL, h120⟩

private theorem planeP_joint_bound {L : Nat}
    (knownDp : Ext2P61) (valErrP : Fin L → Fp61) (macErrP : Fin L → Ext2P61)
    (k0 : Fin L) (hval : valErrP k0 ≠ fp61Field.zero) :
    let Q := p61 * p61
    ext2PlanePJointAcceptCount knownDp valErrP macErrP ≤ (2 * Q - 1) * Q ^ (L - 1) ∧
    ext2PlanePJointAcceptCount knownDp valErrP macErrP < 2 * Q ^ L ∧
    (ext2PlanePJointAcceptCount knownDp valErrP macErrP) ^ 100 * 2 ^ 12097 < (Q ^ (L + 1)) ^ 100 := by
  have hgen := plane_joint_bound_generic ext2P61Field (p61 * p61) rfl p61_sq_gt_two_pow_121_97.1
    (committedResP knownDp valErrP macErrP) k0
    (committedResP_zero_count_le_one knownDp valErrP macErrP k0 hval)
  have heq : ext2PlanePJointAcceptCount knownDp valErrP macErrP =
      finCount ((p61 * p61) ^ (L + 1)) (fun idx =>
        have hlt : idx.val < (p61 * p61) * (p61 * p61) ^ L := by
          rw [← pow_succ_left_eq (p61 * p61) L]; exact idx.isLt
        let iKey : Fin (p61 * p61) := ⟨idx.val / ((p61 * p61) ^ L), div_lt_of_lt_mul hlt⟩
        let iChi : Fin ((p61 * p61) ^ L) :=
          ⟨idx.val % ((p61 * p61) ^ L), Nat.mod_lt _ (card_pow_pos ext2P61Field L)⟩
        dotE ext2P61Field (committedResP knownDp valErrP macErrP (ext2P61Field.ofFin iKey))
          (decodeVecE ext2P61Field L iChi) == ext2P61Field.zero) := by
    unfold ext2PlanePJointAcceptCount
    dsimp only
    congr 1; funext idx
    rw [ext2LinCombP61_eq_dotE]; rfl
  rw [heq]
  exact hgen

private theorem planeQ_joint_bound {L : Nat}
    (knownDq : Ext2M61) (valErrQ : Fin L → Fm61) (macErrQ : Fin L → Ext2M61)
    (k0 : Fin L) (hval : valErrQ k0 ≠ fm61Field.zero) :
    let Q := m61 * m61
    ext2PlaneQJointAcceptCount knownDq valErrQ macErrQ ≤ (2 * Q - 1) * Q ^ (L - 1) ∧
    ext2PlaneQJointAcceptCount knownDq valErrQ macErrQ < 2 * Q ^ L ∧
    (ext2PlaneQJointAcceptCount knownDq valErrQ macErrQ) ^ 100 * 2 ^ 12097 < (Q ^ (L + 1)) ^ 100 := by
  have hgen := plane_joint_bound_generic ext2M61Field (m61 * m61) rfl p61_sq_gt_two_pow_121_97.2
    (committedResQ knownDq valErrQ macErrQ) k0
    (committedResQ_zero_count_le_one knownDq valErrQ macErrQ k0 hval)
  have heq : ext2PlaneQJointAcceptCount knownDq valErrQ macErrQ =
      finCount ((m61 * m61) ^ (L + 1)) (fun idx =>
        have hlt : idx.val < (m61 * m61) * (m61 * m61) ^ L := by
          rw [← pow_succ_left_eq (m61 * m61) L]; exact idx.isLt
        let iKey : Fin (m61 * m61) := ⟨idx.val / ((m61 * m61) ^ L), div_lt_of_lt_mul hlt⟩
        let iChi : Fin ((m61 * m61) ^ L) :=
          ⟨idx.val % ((m61 * m61) ^ L), Nat.mod_lt _ (card_pow_pos ext2M61Field L)⟩
        dotE ext2M61Field (committedResQ knownDq valErrQ macErrQ (ext2M61Field.ofFin iKey))
          (decodeVecE ext2M61Field L iChi) == ext2M61Field.zero) := by
    unfold ext2PlaneQJointAcceptCount
    dsimp only
    congr 1; funext idx
    rw [ext2LinCombM61_eq_dotE]; rfl
  rw [heq]
  exact hgen

/-- **Joint Key + Batch-Challenge End-to-End 3PC Soundness (`ext2_two_plane_batch_mac_joint_sound`)**:
    When 1 custodian's key component `(Δ_p, Δ_q) ∈ Ext2P61 × Ext2M61` is unknown to the adversary
    and ANY entry `k0 : Fin L` has a nonzero value deviation `valErrP k0 ≠ 0 ∨ valErrQ k0 ≠ 0`
    (including zero-divisors `(0, δ_q)` and `(δ_p, 0)`!), for ANY `macErrP, macErrQ` committed
    before `(chiP, chiQ)`:
    1. Single-entry key annihilation: at most `1` key in the active plane (`≤ 1 / p61^2 < 2^-121.97`
       across `(p61^2) * (m61^2)`, and `≤ 1` key pair when both planes deviate) makes the `k0`-th
       residual vanish;
    2. Joint `(Δ_p, chiP)` (resp. `(Δ_q, chiQ)`) acceptance: when `valErrP k0 ≠ 0`, at most
       `(2 * p61^2 - 1) * (p61^2)^(L - 1) < 2 * (p61^2)^L` of `(p61^2)^(L + 1)` pairs accept
       (`< 2^-120.97`), and symmetrically for `(Δ_q, chiQ)` when `valErrQ k0 ≠ 0`;
    3. Full two-plane joint `(Δ_p, chiP, Δ_q, chiQ)` acceptance: across ALL nonzero deviations
       (including zero-divisors `(0, δ_q)` and `(δ_p, 0)`), acceptance probability is strictly
       `< 2 / p61^2 < 2^-120.97`! -/
theorem ext2_two_plane_batch_mac_joint_sound {L : Nat}
    (knownDp : Ext2P61) (knownDq : Ext2M61)
    (valErrP : Fin L → Fp61) (valErrQ : Fin L → Fm61)
    (macErrP : Fin L → Ext2P61) (macErrQ : Fin L → Ext2M61)
    (k0 : Fin L) (hne : valErrP k0 ≠ fp61Field.zero ∨ valErrQ k0 ≠ fm61Field.zero) :
    let keyZeroCnt := ext2ResZeroKeyPairCount knownDp knownDq valErrP valErrQ macErrP macErrQ k0
    let jointP := ext2PlanePJointAcceptCount knownDp valErrP macErrP
    let jointQ := ext2PlaneQJointAcceptCount knownDq valErrQ macErrQ
    let jointAll := ext2TwoPlaneJointAcceptCount knownDp knownDq valErrP valErrQ macErrP macErrQ
    keyZeroCnt * (p61 * p61) ≤ (p61 * p61) * (m61 * m61) ∧
    keyZeroCnt ^ 100 * 2 ^ 12197 < ((p61 * p61) * (m61 * m61)) ^ 100 ∧
    (valErrP k0 ≠ fp61Field.zero ∧ valErrQ k0 ≠ fm61Field.zero → keyZeroCnt ≤ 1) ∧
    (valErrP k0 ≠ fp61Field.zero →
      jointP ≤ (2 * (p61 * p61) - 1) * (p61 * p61) ^ (L - 1) ∧
      jointP < 2 * (p61 * p61) ^ L ∧
      jointP ^ 100 * 2 ^ 12097 < ((p61 * p61) ^ (L + 1)) ^ 100) ∧
    (valErrQ k0 ≠ fm61Field.zero →
      jointQ ≤ (2 * (m61 * m61) - 1) * (m61 * m61) ^ (L - 1) ∧
      jointQ < 2 * (m61 * m61) ^ L ∧
      jointQ ^ 100 * 2 ^ 12097 < ((m61 * m61) ^ (L + 1)) ^ 100) ∧
    jointAll ^ 100 * 2 ^ 12097 < ((p61 * p61) ^ (L + 1) * (m61 * m61) ^ (L + 1)) ^ 100 := by
  intro keyZeroCnt jointP jointQ jointAll
  let KP : Fin (p61 * p61) → Bool :=
    fun iP => committedResP knownDp valErrP macErrP (ext2P61OfFin iP) k0 == Ext2P61.zero
  let KQ : Fin (m61 * m61) → Bool :=
    fun iQ => committedResQ knownDq valErrQ macErrQ (ext2M61OfFin iQ) k0 == Ext2M61.zero
  have hkey_prod : keyZeroCnt = finCount (p61 * p61) KP * finCount (m61 * m61) KQ :=
    finCount_mul_prod (p61 * p61) (m61 * m61) (by decide) KP KQ
  have hkey_le : keyZeroCnt * (p61 * p61) ≤ (p61 * p61) * (m61 * m61) := by
    rw [hkey_prod]
    rcases hne with hp | hq
    · have hc1 : finCount (p61 * p61) KP ≤ 1 := committedResP_zero_count_le_one knownDp valErrP macErrP k0 hp
      have hc2 : finCount (m61 * m61) KQ ≤ m61 * m61 := finCount_le_card (m61 * m61) KQ
      calc
        _ ≤ (1 * (m61 * m61)) * (p61 * p61) :=
          Nat.mul_le_mul_right (p61 * p61) (Nat.mul_le_mul hc1 hc2)
        _ = (p61 * p61) * (m61 * m61) := by rw [Nat.one_mul, Nat.mul_comm]
    · have hc1 : finCount (p61 * p61) KP ≤ p61 * p61 := finCount_le_card (p61 * p61) KP
      have hc2 : finCount (m61 * m61) KQ ≤ 1 := committedResQ_zero_count_le_one knownDq valErrQ macErrQ k0 hq
      have hpm : p61 * p61 ≤ m61 * m61 := by decide
      calc
        _ ≤ ((p61 * p61) * 1) * (m61 * m61) :=
          Nat.mul_le_mul (Nat.mul_le_mul hc1 hc2) hpm
        _ = (p61 * p61) * (m61 * m61) := by rw [Nat.mul_one]
  have hkey_121 : keyZeroCnt ^ 100 * 2 ^ 12197 < ((p61 * p61) * (m61 * m61)) ^ 100 :=
    frac_bit_bound_of_mul_le p61_sq_gt_two_pow_121_97.1 (by decide) hkey_le
  have hkey_both : valErrP k0 ≠ fp61Field.zero ∧ valErrQ k0 ≠ fm61Field.zero → keyZeroCnt ≤ 1 := by
    rintro ⟨hp, hq⟩
    rw [hkey_prod]
    have hc1 := committedResP_zero_count_le_one knownDp valErrP macErrP k0 hp
    have hc2 := committedResQ_zero_count_le_one knownDq valErrQ macErrQ k0 hq
    exact Nat.le_trans (Nat.mul_le_mul hc1 hc2) (by decide)
  have hMQ_pos : 0 < (m61 * m61) ^ (L + 1) := card_pow_pos ext2M61Field (L + 1)
  have hMP_pos : 0 < (p61 * p61) ^ (L + 1) := card_pow_pos ext2P61Field (L + 1)
  let JP_fn : Fin ((p61 * p61) ^ (L + 1)) → Bool := fun idxP =>
    have hltP : idxP.val < (p61 * p61) * (p61 * p61) ^ L := by
      rw [← pow_succ_left_eq (p61 * p61) L]; exact idxP.isLt
    let iKeyP : Fin (p61 * p61) := ⟨idxP.val / ((p61 * p61) ^ L), div_lt_of_lt_mul hltP⟩
    let iChiP : Fin ((p61 * p61) ^ L) :=
      ⟨idxP.val % ((p61 * p61) ^ L), Nat.mod_lt _ (card_pow_pos ext2P61Field L)⟩
    ext2LinCombP61 (decodeVecE ext2P61Field L iChiP)
      (committedResP knownDp valErrP macErrP (ext2P61OfFin iKeyP)) == Ext2P61.zero
  let JQ_fn : Fin ((m61 * m61) ^ (L + 1)) → Bool := fun idxQ =>
    have hltQ : idxQ.val < (m61 * m61) * (m61 * m61) ^ L := by
      rw [← pow_succ_left_eq (m61 * m61) L]; exact idxQ.isLt
    let iKeyQ : Fin (m61 * m61) := ⟨idxQ.val / ((m61 * m61) ^ L), div_lt_of_lt_mul hltQ⟩
    let iChiQ : Fin ((m61 * m61) ^ L) :=
      ⟨idxQ.val % ((m61 * m61) ^ L), Nat.mod_lt _ (card_pow_pos ext2M61Field L)⟩
    ext2LinCombM61 (decodeVecE ext2M61Field L iChiQ)
      (committedResQ knownDq valErrQ macErrQ (ext2M61OfFin iKeyQ)) == Ext2M61.zero
  have hjoint_prod : jointAll = jointP * jointQ :=
    finCount_mul_prod ((p61 * p61) ^ (L + 1)) ((m61 * m61) ^ (L + 1)) hMQ_pos JP_fn JQ_fn
  have hjoint_all_120 : jointAll ^ 100 * 2 ^ 12097 <
      ((p61 * p61) ^ (L + 1) * (m61 * m61) ^ (L + 1)) ^ 100 := by
    rw [hjoint_prod]
    rcases hne with hp | hq
    · obtain ⟨_, hltP, _⟩ := planeP_joint_bound knownDp valErrP macErrP k0 hp
      have hleQ : jointQ ≤ (m61 * m61) ^ (L + 1) := finCount_le_card _ _
      have hlt_all : jointP * jointQ < 2 * ((p61 * p61) ^ L * (m61 * m61) ^ (L + 1)) := by
        calc
          jointP * jointQ ≤ jointP * (m61 * m61) ^ (L + 1) := Nat.mul_le_mul_left jointP hleQ
          _ < (2 * (p61 * p61) ^ L) * (m61 * m61) ^ (L + 1) :=
            Nat.mul_lt_mul_of_pos_right hltP hMQ_pos
          _ = 2 * ((p61 * p61) ^ L * (m61 * m61) ^ (L + 1)) := Nat.mul_assoc _ _ _
      have hR_pos : 0 < (p61 * p61) ^ L * (m61 * m61) ^ (L + 1) :=
        Nat.mul_pos (card_pow_pos ext2P61Field L) hMQ_pos
      have hstep := joint_120_97_of_lt_two p61_sq_gt_two_pow_121_97.1 hR_pos hlt_all
      have htot_eq : (p61 * p61) * ((p61 * p61) ^ L * (m61 * m61) ^ (L + 1)) =
          (p61 * p61) ^ (L + 1) * (m61 * m61) ^ (L + 1) := by
        rw [← Nat.mul_assoc, ← pow_succ_left_eq (p61 * p61) L]
      rw [htot_eq] at hstep
      exact hstep
    · obtain ⟨_, hltQ, _⟩ := planeQ_joint_bound knownDq valErrQ macErrQ k0 hq
      have hleP : jointP ≤ (p61 * p61) ^ (L + 1) := finCount_le_card _ _
      have hlt_all : jointP * jointQ < 2 * ((p61 * p61) ^ (L + 1) * (m61 * m61) ^ L) := by
        calc
          jointP * jointQ ≤ (p61 * p61) ^ (L + 1) * jointQ := Nat.mul_le_mul_right jointQ hleP
          _ < (p61 * p61) ^ (L + 1) * (2 * (m61 * m61) ^ L) :=
            Nat.mul_lt_mul_of_pos_left hltQ hMP_pos
          _ = 2 * ((p61 * p61) ^ (L + 1) * (m61 * m61) ^ L) := by
            rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
      have hR_pos : 0 < (p61 * p61) ^ (L + 1) * (m61 * m61) ^ L :=
        Nat.mul_pos hMP_pos (card_pow_pos ext2M61Field L)
      have hstep := joint_120_97_of_lt_two p61_sq_gt_two_pow_121_97.2 hR_pos hlt_all
      have htot_eq : (m61 * m61) * ((p61 * p61) ^ (L + 1) * (m61 * m61) ^ L) =
          (p61 * p61) ^ (L + 1) * (m61 * m61) ^ (L + 1) := by
        rw [Nat.mul_comm (m61 * m61), Nat.mul_assoc, Nat.mul_comm ((m61 * m61) ^ L),
            ← pow_succ_left_eq (m61 * m61) L]
      rw [htot_eq] at hstep
      exact hstep
  exact ⟨hkey_le, hkey_121, hkey_both,
         fun hp => planeP_joint_bound knownDp valErrP macErrP k0 hp,
         fun hq => planeQ_joint_bound knownDq valErrQ macErrQ k0 hq,
         hjoint_all_120⟩

/-! ### Negative Falsifier: Product-Ring Batch Weights vs Irreducible `Ext2P61` (`rejects_product_ring_batch_weight_zero_divisor`) -/

/-- Componentwise multiplication on `Fp61 × Fp61` (reducible product ring `Fp61[u]/(u^2 - u)`). -/
def prodRingMulP61 (c r : Ext2P61) : Ext2P61 :=
  ⟨fp61Field.mul c.a0 r.a0, fp61Field.mul c.a1 r.a1⟩

/-- **Negative Falsifier (`rejects_product_ring_batch_weight_zero_divisor`)**:
    If batch weights `chi` were drawn from the reducible product ring `Fp61 × Fp61` with
    componentwise multiplication `(c0 * r0, c1 * r1)` instead of the irreducible extension field
    `Ext2P61 = GF(p61)[u]/(u^2 - 3)`:
    1. Any nonzero residual `(r0, 0)` (`r0 ≠ 0`) is annihilated by EVERY challenge `(0, c1)`
       (`finCount = p61` out of `p61^2`, exact collision probability `1 / p61 > 2^-61`);
    2. By contrast, in `Ext2P61` (`u^2 = 3`), for EVERY nonzero `rExt : Ext2P61` (`rExt ≠ 0`),
       `mulExt2P61 chi rExt = 0` holds ONLY at `chi = 0` (`finCount = 1` out of `p61^2`, `< 2^-121.97`)! -/
theorem rejects_product_ring_batch_weight_zero_divisor
    (r0 : Fp61) (hr0 : r0 ≠ fp61Field.zero)
    (rExt : Ext2P61) (hrExt : rExt ≠ Ext2P61.zero) :
    (⟨r0, fp61Field.zero⟩ : Ext2P61) ≠ Ext2P61.zero ∧
    (∀ c1 : Fp61, prodRingMulP61 ⟨fp61Field.zero, c1⟩ ⟨r0, fp61Field.zero⟩ = Ext2P61.zero) ∧
    finCount (p61 * p61) (fun i =>
      prodRingMulP61 (ext2P61OfFin i) ⟨r0, fp61Field.zero⟩ == Ext2P61.zero) = p61 ∧
    p61 * 2 ^ 61 > p61 * p61 ∧
    finCount (p61 * p61) (fun i =>
      mulExt2P61 (ext2P61OfFin i) rExt == Ext2P61.zero) = 1 ∧
    (finCount (p61 * p61) (fun i =>
      mulExt2P61 (ext2P61OfFin i) rExt == Ext2P61.zero)) ^ 100 * 2 ^ 12197 < (p61 * p61) ^ 100 := by
  have hnz_r : (⟨r0, fp61Field.zero⟩ : Ext2P61) ≠ Ext2P61.zero :=
    fun h => hr0 (congrArg Ext2P61.a0 h)
  have hall_c1 : ∀ c1 : Fp61, prodRingMulP61 ⟨fp61Field.zero, c1⟩ ⟨r0, fp61Field.zero⟩ = Ext2P61.zero := by
    intro c1
    unfold prodRingMulP61 Ext2P61.zero
    rw [fp61Field.zero_mul, fp61Field.mul_zero]
  have hprod_cnt : finCount (p61 * p61) (fun i =>
      prodRingMulP61 (ext2P61OfFin i) ⟨r0, fp61Field.zero⟩ == Ext2P61.zero) = p61 := by
    let P1 : Fin p61 → Bool := fun _ => true
    let P2 : Fin p61 → Bool := fun c0 => c0 == fp61Field.zero
    have hfun : (fun i : Fin (p61 * p61) =>
        prodRingMulP61 (ext2P61OfFin i) ⟨r0, fp61Field.zero⟩ == Ext2P61.zero) =
      (fun i : Fin (p61 * p61) =>
        P1 ⟨i.val / p61, div_lt_of_lt_mul i.isLt⟩ &&
        P2 ⟨i.val % p61, Nat.mod_lt _ (by decide)⟩) := by
      funext i
      dsimp [P1, P2, prodRingMulP61, ext2P61OfFin]
      rw [fp61Field.mul_zero, Bool.true_and]
      cases hb : (⟨i.val % p61, Nat.mod_lt _ (by decide)⟩ : Fp61) == fp61Field.zero
      · have hne0 : (⟨i.val % p61, Nat.mod_lt _ (by decide)⟩ : Fp61) ≠ fp61Field.zero := by
          intro hz; rw [hz] at hb; simp at hb
        have hmul_nz := fp61Field.mul_ne_zero hne0 hr0
        cases hm : (⟨fp61Field.mul ⟨i.val % p61, Nat.mod_lt _ (by decide)⟩ r0, fp61Field.zero⟩ : Ext2P61) == Ext2P61.zero
        · rfl
        · exfalso; exact hmul_nz (congrArg Ext2P61.a0 (eq_of_beq hm))
      · have heq0 : (⟨i.val % p61, Nat.mod_lt _ (by decide)⟩ : Fp61) = fp61Field.zero := eq_of_beq hb
        rw [heq0, fp61Field.zero_mul]
        rfl
    rw [hfun, finCount_mul_prod p61 p61 (by decide) P1 P2, finCount_const_true p61]
    have hp2_one : finCount p61 P2 = 1 :=
      finCount_eq_one_of_unique_witness P2 fp61Field.zero (by simp [P2])
        (fun i hi => eq_of_beq hi)
    rw [hp2_one, Nat.mul_one]
  have hext_cnt : finCount (p61 * p61) (fun i =>
      mulExt2P61 (ext2P61OfFin i) rExt == Ext2P61.zero) = 1 := by
    apply finCount_eq_one_of_unique_witness _ (ext2P61ToFin Ext2P61.zero)
    · rw [ext2P61_ofFin_toFin]
      show (ext2P61Field.mul ext2P61Field.zero rExt == Ext2P61.zero) = true
      rw [ext2P61Field.zero_mul]
      exact beq_self_eq_true Ext2P61.zero
    · intro i hi
      have hmul0 : ext2P61Field.mul (ext2P61OfFin i) rExt = ext2P61Field.zero := eq_of_beq hi
      have hchi0 : ext2P61OfFin i = ext2P61Field.zero := by
        by_cases hz : ext2P61OfFin i = ext2P61Field.zero
        · exact hz
        · exfalso; exact ext2P61Field.mul_ne_zero hz hrExt hmul0
      have htf := congrArg ext2P61ToFin hchi0
      rw [ext2P61_toFin_ofFin] at htf
      exact htf
  have h121 : (finCount (p61 * p61) (fun i =>
      mulExt2P61 (ext2P61OfFin i) rExt == Ext2P61.zero)) ^ 100 * 2 ^ 12197 < (p61 * p61) ^ 100 := by
    rw [hext_cnt]
    have h1 : 1 ^ 100 = 1 := by decide
    rw [h1, Nat.one_mul]
    exact p61_sq_gt_two_pow_121_97.1
  exact ⟨hnz_r, hall_c1, hprod_cnt, by decide, hext_cnt, h121⟩

end Ext2FieldsAndBatchMac

/-! ## 5. Kernel Axiom Footprint & Non-Vacuity Audits -/

#audit_hfhss_theorem ext2P61_genU_sq
#audit_hfhss_theorem ext2M61_genI_sq
#audit_hfhss_theorem u2_sub_3_no_root_fp61
#audit_hfhss_theorem i2_add_1_no_root_fm61
#audit_hfhss_theorem neg_one_qnr_mod_m61
#audit_hfhss_theorem quad_irreducible_of_no_root
#audit_hfhss_theorem u2_sub_3_irreducible_fp61
#audit_hfhss_theorem i2_add_1_irreducible_fm61
#audit_hfhss_theorem normExt2P61_ne_zero
#audit_hfhss_theorem normExt2M61_ne_zero
#audit_hfhss_theorem p61_sq_gt_two_pow_121_97
#audit_hfhss_theorem decodeVecE_encodeVecE
#audit_hfhss_theorem encodeVecE_decodeVecE
#audit_hfhss_theorem ext2_batch_mac_tot_eq_lincomb
#audit_hfhss_theorem ext2_batch_mac_complete
#audit_hfhss_theorem ext2_batch_lincomb_sound_lt_2pow_neg121_97
#audit_hfhss_theorem corrupt_custodian_verify_eq_committed_lincomb
#audit_hfhss_theorem ext2_two_plane_batch_mac_joint_sound
#audit_hfhss_theorem rejects_product_ring_batch_weight_zero_divisor

/-- info: 'Hfhss.TwoPlane3pcSound.product_ring_scalar_mac_zero_divisor_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms product_ring_scalar_mac_zero_divisor_bound

/-- info: 'Hfhss.TwoPlane3pcSound.scalar_mac_zero_divisor_forgery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scalar_mac_zero_divisor_forgery

/-- info: 'Hfhss.TwoPlane3pcSound.ext2_product_mac_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ext2_product_mac_sound

/-- info: 'Hfhss.TwoPlane3pcSound.gl2_coupled_mac_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gl2_coupled_mac_sound

/-- info: 'Hfhss.TwoPlane3pcSound.affine_step_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affine_step_assoc

/-- info: 'Hfhss.TwoPlane3pcSound.gdn_prefix_scan_eq_sequential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gdn_prefix_scan_eq_sequential

/-- info: 'Hfhss.TwoPlane3pcSound.gdn_affine_step_matches_delta_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gdn_affine_step_matches_delta_rule

/-- info: 'Hfhss.TwoPlane3pcSound.gdn_balanced_prefix_48_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gdn_balanced_prefix_48_depth

/-- info: 'Hfhss.TwoPlane3pcSound.newton_rsqrt_two_step_residual_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms newton_rsqrt_two_step_residual_bound

/-- info: 'Hfhss.TwoPlane3pcSound.newton_rsqrt_two_step_rel_err_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms newton_rsqrt_two_step_rel_err_bound

/-- info: 'Hfhss.TwoPlane3pcSound.newton_rsqrt_two_step_twosided_rel_err_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms newton_rsqrt_two_step_twosided_rel_err_bound

/-- info: 'Hfhss.TwoPlane3pcSound.u2_sub_3_no_root_fp61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms u2_sub_3_no_root_fp61

/-- info: 'Hfhss.TwoPlane3pcSound.i2_add_1_no_root_fm61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms i2_add_1_no_root_fm61

/-- info: 'Hfhss.TwoPlane3pcSound.neg_one_qnr_mod_m61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms neg_one_qnr_mod_m61

/-- info: 'Hfhss.TwoPlane3pcSound.quad_irreducible_of_no_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quad_irreducible_of_no_root

/-- info: 'Hfhss.TwoPlane3pcSound.u2_sub_3_irreducible_fp61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms u2_sub_3_irreducible_fp61

/-- info: 'Hfhss.TwoPlane3pcSound.i2_add_1_irreducible_fm61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms i2_add_1_irreducible_fm61

/-- info: 'Hfhss.TwoPlane3pcSound.normExt2P61_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normExt2P61_ne_zero

/-- info: 'Hfhss.TwoPlane3pcSound.normExt2M61_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normExt2M61_ne_zero

/-- info: 'Hfhss.TwoPlane3pcSound.p61_sq_gt_two_pow_121_97' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms p61_sq_gt_two_pow_121_97

/-- info: 'Hfhss.TwoPlane3pcSound.ext2_batch_mac_tot_eq_lincomb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ext2_batch_mac_tot_eq_lincomb

/-- info: 'Hfhss.TwoPlane3pcSound.ext2_batch_mac_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ext2_batch_mac_complete

/-- info: 'Hfhss.TwoPlane3pcSound.ext2_batch_lincomb_sound_lt_2pow_neg121_97' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ext2_batch_lincomb_sound_lt_2pow_neg121_97

/-- info: 'Hfhss.TwoPlane3pcSound.corrupt_custodian_verify_eq_committed_lincomb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms corrupt_custodian_verify_eq_committed_lincomb

/-- info: 'Hfhss.TwoPlane3pcSound.ext2_two_plane_batch_mac_joint_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ext2_two_plane_batch_mac_joint_sound

/-- info: 'Hfhss.TwoPlane3pcSound.rejects_product_ring_batch_weight_zero_divisor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rejects_product_ring_batch_weight_zero_divisor

end Hfhss.TwoPlane3pcSound
