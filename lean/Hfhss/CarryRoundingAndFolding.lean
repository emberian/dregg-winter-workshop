import Hfhss.Riesel61
import Hfhss.TracedMatrixHss

/-!
# Carry-Extracted Rounding, `Hole B` Slack Falsifier, Ozaki CRT, `Φ₈₁` Lookup & Adjoint GDN

Standalone zero-Mathlib mechanization of:
1. **Universal Theorem 1 (`damgard_divisible_modulus_carry_rounding`, `2026/1058`)**:
   Exact 3-custodian carry-extracted rounding for `q = Δ * t` (`c ≤ 2` and exact cancellation
   of arbitrary mod-`q` wrap count `k`).
2. **Theorem 2 (`hole_b_u64_wrap_counterexample`, `exact_euclid_quot_rem_unique`, &
   `symphony_approx_slack_forgery`)**: Constructive `u64` BFV `ct × ct` wraparound refutation,
   exact Euclidean quotient-remainder uniqueness, and universal `Hole B` quotient forgery under
   approximate digit bounds.
3. **Theorem 3 (`ozaki_crt8_and_crt17_injective` & `crt_unique_of_pairwise_coprime`)**:
   Pairwise coprimality of the 8-byte and 17-byte Ozaki CRT bases, dynamic-range dominance over
   `2 * 256 * ((p61 - 1)/2)^2`, `i32` diagonal non-overflow, and universal CRT injectivity.
4. **Theorem 4 (`phi81_monomial_constant_term_lookup`)**: Exact signed-range monomial lookup
   in `Z[X]/(X^54 + X^27 + 1)` via `t_Φ(X) = -∑_{i=1}^{26} i X^{54 - i}`.
5. **Universal Theorem 5 (`adjoint_projected_gdn_identity`)**: Summation-by-parts backward
   adjoint identity for `Gated DeltaNet` fast-weight evolution over arbitrary horizon `T` and
   dimension `d`, plus rank-1 probe matrix-free specialization.
-/

namespace Hfhss

/-! ## 1. Universal Theorem 1: Damgård `q = Δ * t` 3-Custodian Carry-Extracted Rounding -/

/-- Exact integer quotient identity underlying `2026/1058` divisible-modulus conversion. -/
theorem damgard_carry_quotient_eq
    (Δ t x k z0 z1 z2 : Nat)
    (hΔ : 0 < Δ)
    (hsum : z0 + z1 + z2 = x + k * (Δ * t)) :
    z0 / Δ + z1 / Δ + z2 / Δ + (z0 % Δ + z1 % Δ + z2 % Δ) / Δ = x / Δ + k * t := by
  let q0 := z0 / Δ
  let q1 := z1 / Δ
  let q2 := z2 / Δ
  let r0 := z0 % Δ
  let r1 := z1 % Δ
  let r2 := z2 % Δ
  let c := (r0 + r1 + r2) / Δ
  let rSum := (r0 + r1 + r2) % Δ
  have hz0_eq : Δ * q0 + r0 = z0 := Nat.div_add_mod z0 Δ
  have hz1_eq : Δ * q1 + r1 = z1 := Nat.div_add_mod z1 Δ
  have hz2_eq : Δ * q2 + r2 = z2 := Nat.div_add_mod z2 Δ
  have hc_eq : Δ * c + rSum = r0 + r1 + r2 := Nat.div_add_mod (r0 + r1 + r2) Δ
  have hx_eq : Δ * (x / Δ) + x % Δ = x := Nat.div_add_mod x Δ
  have hrSum_lt : rSum < Δ := Nat.mod_lt _ hΔ
  have hx_lt : x % Δ < Δ := Nat.mod_lt x hΔ
  have hk_assoc : k * (Δ * t) = Δ * (k * t) := by
    rw [← Nat.mul_assoc, Nat.mul_comm k Δ, Nat.mul_assoc]
  have hlin : Δ * (q0 + q1 + q2 + c) + rSum = Δ * (x / Δ + k * t) + x % Δ := by
    have lhs_exp : Δ * (q0 + q1 + q2 + c) + rSum = z0 + z1 + z2 := by
      calc
        Δ * (q0 + q1 + q2 + c) + rSum
          = Δ * q0 + Δ * q1 + Δ * q2 + (Δ * c + rSum) := by
            simp only [Nat.left_distrib, Nat.add_assoc]
        _ = (Δ * q0 + r0) + (Δ * q1 + r1) + (Δ * q2 + r2) := by
            rw [hc_eq]; omega
        _ = z0 + z1 + z2 := by rw [hz0_eq, hz1_eq, hz2_eq]
    have rhs_exp : Δ * (x / Δ + k * t) + x % Δ = x + k * (Δ * t) := by
      calc
        Δ * (x / Δ + k * t) + x % Δ
          = (Δ * (x / Δ) + x % Δ) + Δ * (k * t) := by
            rw [Nat.left_distrib]; omega
        _ = x + k * (Δ * t) := by rw [hx_eq, hk_assoc]
    omega
  by_cases hlt : q0 + q1 + q2 + c < x / Δ + k * t
  · have hle : Δ * (q0 + q1 + q2 + c + 1) ≤ Δ * (x / Δ + k * t) :=
      Nat.mul_le_mul_left Δ (by omega)
    rw [Nat.left_distrib, Nat.mul_one] at hle
    dsimp [q0, q1, q2, r0, r1, r2, c, rSum] at *
    omega
  · by_cases hgt : x / Δ + k * t < q0 + q1 + q2 + c
    · have hle : Δ * (x / Δ + k * t + 1) ≤ Δ * (q0 + q1 + q2 + c) :=
        Nat.mul_le_mul_left Δ (by omega)
      rw [Nat.left_distrib, Nat.mul_one] at hle
      dsimp [q0, q1, q2, r0, r1, r2, c, rSum] at *
      omega
    · dsimp [q0, q1, q2, r0, r1, r2, c] at hlt hgt ⊢
      omega

/-- **Universal Theorem 1 (`2026/1058`)**: 2-bit carry bound and exact zero-cliff rounding mod `t`. -/
theorem damgard_divisible_modulus_carry_rounding
    (Δ t x k z0 z1 z2 : Nat)
    (hΔ : 0 < Δ) (_ht : 0 < t)
    (_hz0 : z0 < Δ * t) (_hz1 : z1 < Δ * t) (_hz2 : z2 < Δ * t)
    (hsum : z0 + z1 + z2 = x + k * (Δ * t)) :
    let q0 := z0 / Δ
    let q1 := z1 / Δ
    let q2 := z2 / Δ
    let r0 := z0 % Δ
    let r1 := z1 % Δ
    let r2 := z2 % Δ
    let c := (r0 + r1 + r2) / Δ
    c ≤ 2 ∧ (q0 + q1 + q2 + c) % t = (x / Δ) % t := by
  dsimp only
  have hr0 : z0 % Δ < Δ := Nat.mod_lt z0 hΔ
  have hr1 : z1 % Δ < Δ := Nat.mod_lt z1 hΔ
  have hr2 : z2 % Δ < Δ := Nat.mod_lt z2 hΔ
  have hc_le : (z0 % Δ + z1 % Δ + z2 % Δ) / Δ ≤ 2 := by
    apply Classical.byContradiction
    intro hgt
    have hge3 : 3 ≤ (z0 % Δ + z1 % Δ + z2 % Δ) / Δ := by omega
    have hmul : Δ * 3 ≤ Δ * ((z0 % Δ + z1 % Δ + z2 % Δ) / Δ) := Nat.mul_le_mul_left Δ hge3
    have hdiv := Nat.div_add_mod (z0 % Δ + z1 % Δ + z2 % Δ) Δ
    omega
  refine ⟨hc_le, ?_⟩
  rw [damgard_carry_quotient_eq Δ t x k z0 z1 z2 hΔ hsum]
  rw [Nat.mul_comm k t, Nat.add_mul_mod_self_left]

/-! ## 2. Theorem 2: `Hole B` `u64` Wraparound Counterexample & Approximate-Slack Forgery -/

/-- **Theorem 2a**: Wrapping `a * b` modulo `Q = 2^64` corrupts BFV `ct × ct` rescaling. -/
theorem hole_b_u64_wrap_counterexample :
    let Q := 2 ^ 64
    let t := 2 ^ 16
    let a := 2 ^ 33
    let b := 2 ^ 32
    a < Q / 2 ∧ b < Q / 2 ∧
    ((a * b) % Q * t) / Q = 0 ∧
    (a * b * t) / Q = 2 ^ 17 ∧
    ((a * b) % Q * t) / Q ≠ (a * b * t) / Q := by
  refine ⟨by omega, by omega, rfl, rfl, by omega⟩

/-- Exact Euclidean remainder bounds `[0, Q)` uniquely pin both quotient `y` and remainder `s`. -/
theorem exact_euclid_quot_rem_unique (Q y1 s1 y2 s2 : Nat)
    (hs1 : s1 < Q) (hs2 : s2 < Q)
    (heq : y1 * Q + s1 = y2 * Q + s2) :
    y1 = y2 ∧ s1 = s2 := by
  have hy : y1 = y2 := by
    by_cases hlt : y1 < y2
    · have hle : (y1 + 1) * Q ≤ y2 * Q := Nat.mul_le_mul_right Q (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hle
      omega
    · by_cases hgt : y2 < y1
      · have hle : (y2 + 1) * Q ≤ y1 * Q := Nat.mul_le_mul_right Q (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hle
        omega
      · omega
  subst hy
  exact ⟨rfl, by omega⟩

/-- Signed 3-limb base-`2^w` digit evaluation `d0 + d1 * 2^w + d2 * 2^(2w)`. -/
def evalDigits3 (w : Nat) (d0 d1 d2 : Int) : Int :=
  d0 + d1 * (2 ^ w : Int) + d2 * (2 ^ (2 * w) : Int)

private theorem base_decomp3_nat (w Q : Nat) :
    (Q % 2 ^ w) + ((Q / 2 ^ w) % 2 ^ w) * 2 ^ w + (Q / 2 ^ (2 * w)) * 2 ^ (2 * w) = Q := by
  have h1 : 2 ^ w * (Q / 2 ^ w) + Q % 2 ^ w = Q := Nat.div_add_mod Q (2 ^ w)
  have h2 : 2 ^ w * ((Q / 2 ^ w) / 2 ^ w) + (Q / 2 ^ w) % 2 ^ w = Q / 2 ^ w :=
    Nat.div_add_mod (Q / 2 ^ w) (2 ^ w)
  have hdiv2 : (Q / 2 ^ w) / 2 ^ w = Q / 2 ^ (2 * w) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    exact congrArg (fun k => Q / 2 ^ k) (by omega)
  have hpow2 : 2 ^ w * 2 ^ w = 2 ^ (2 * w) := by
    rw [← Nat.pow_add]
    exact congrArg (2 ^ ·) (by omega)
  rw [hdiv2] at h2
  have hterm3 : (Q / 2 ^ (2 * w)) * 2 ^ (2 * w) = 2 ^ w * (2 ^ w * (Q / 2 ^ (2 * w))) := by
    rw [← hpow2, Nat.mul_comm _ (2 ^ w * 2 ^ w), Nat.mul_assoc]
  have hterm2 : ((Q / 2 ^ w) % 2 ^ w) * 2 ^ w = 2 ^ w * ((Q / 2 ^ w) % 2 ^ w) :=
    Nat.mul_comm _ _
  calc
    (Q % 2 ^ w) + ((Q / 2 ^ w) % 2 ^ w) * 2 ^ w + (Q / 2 ^ (2 * w)) * 2 ^ (2 * w)
      = Q % 2 ^ w + (2 ^ w * ((Q / 2 ^ w) % 2 ^ w) + 2 ^ w * (2 ^ w * (Q / 2 ^ (2 * w)))) := by
        rw [hterm2, hterm3, Nat.add_assoc]
    _ = Q % 2 ^ w + 2 ^ w * (2 ^ w * (Q / 2 ^ (2 * w)) + (Q / 2 ^ w) % 2 ^ w) := by
        rw [← Nat.left_distrib, Nat.add_comm ((Q / 2 ^ w) % 2 ^ w)]
    _ = Q % 2 ^ w + 2 ^ w * (Q / 2 ^ w) := by rw [h2]
    _ = Q := by rw [Nat.add_comm]; exact h1

/-- **Theorem 2b**: Relaxed approximate digit bounds `|d'_i| ≤ B'` (`B' ≥ 2 * 2^w`) admit explicit
    `Hole B` quotient forgery `y' = y - 1, s' = s + Q` while satisfying the rescale identity. -/
theorem symphony_approx_slack_forgery
    (w Q : Nat) (y : Int) (d0 d1 d2 : Nat) (B' : Int)
    (hQ_lt : Q < 2 ^ (3 * w))
    (hd0 : d0 < 2 ^ w) (hd1 : d1 < 2 ^ w) (hd2 : d2 < 2 ^ w)
    (hB' : 2 * (2 ^ w : Int) ≤ B') :
    ∃ (y' d0' d1' d2' : Int),
      y' = y - 1 ∧
      y' ≠ y ∧
      (Q : Int) * y' + evalDigits3 w d0' d1' d2' =
        (Q : Int) * y + evalDigits3 w (d0 : Int) (d1 : Int) (d2 : Int) ∧
      d0'.natAbs < B'.toNat ∧ d1'.natAbs < B'.toNat ∧ d2'.natAbs < B'.toNat := by
  let q0 := Q % 2 ^ w
  let q1 := (Q / 2 ^ w) % 2 ^ w
  let q2 := Q / 2 ^ (2 * w)
  have hbw_pos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hq0_lt : q0 < 2 ^ w := Nat.mod_lt Q hbw_pos
  have hq1_lt : q1 < 2 ^ w := Nat.mod_lt _ hbw_pos
  have hq2_lt : q2 < 2 ^ w := by
    have hpow3 : 2 ^ (3 * w) = 2 ^ (2 * w) * 2 ^ w := by
      rw [← Nat.pow_add]
      exact congrArg (2 ^ ·) (by omega)
    apply Classical.byContradiction
    intro hge
    have hle : 2 ^ (2 * w) * 2 ^ w ≤ 2 ^ (2 * w) * q2 :=
      Nat.mul_le_mul_left (2 ^ (2 * w)) (by omega)
    have hdiv := Nat.div_add_mod Q (2 ^ (2 * w))
    dsimp [q2] at hle
    rw [← hpow3] at hle
    omega
  have hQ_decomp := base_decomp3_nat w Q
  have hpow_cast : (2 ^ w : Int) = ((2 ^ w : Nat) : Int) := (Int.natCast_pow 2 w).symm
  refine ⟨y - 1, (d0 + q0 : Nat), (d1 + q1 : Nat), (d2 + q2 : Nat), rfl, by omega, ?_, ?_, ?_, ?_⟩
  · unfold evalDigits3
    have hQ_int :
        ((q0 : Int) + (q1 : Int) * (2 ^ w : Int) + (q2 : Int) * (2 ^ (2 * w) : Int)) = (Q : Int) := by
      have hc := congrArg (fun n : Nat => (n : Int)) hQ_decomp
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at hc
      exact hc
    calc
      (Q : Int) * (y - 1) + ((d0 + q0 : Nat) + (d1 + q1 : Nat) * (2 ^ w : Int) + (d2 + q2 : Nat) * (2 ^ (2 * w) : Int))
        = (Q : Int) * y - (Q : Int) +
            ((d0 : Int) + (d1 : Int) * (2 ^ w : Int) + (d2 : Int) * (2 ^ (2 * w) : Int)) +
            ((q0 : Int) + (q1 : Int) * (2 ^ w : Int) + (q2 : Int) * (2 ^ (2 * w) : Int)) := by
            simp only [Int.natCast_add, Int.add_mul, Int.mul_sub, Int.mul_one]
            omega
      _ = (Q : Int) * y + ((d0 : Int) + (d1 : Int) * (2 ^ w : Int) + (d2 : Int) * (2 ^ (2 * w) : Int)) := by
            rw [hQ_int]; omega
  · rw [hpow_cast] at hB'
    have : ((d0 + q0 : Nat) : Int).natAbs = d0 + q0 := rfl
    rw [this]; omega
  · rw [hpow_cast] at hB'
    have : ((d1 + q1 : Nat) : Int).natAbs = d1 + q1 := rfl
    rw [this]; omega
  · rw [hpow_cast] at hB'
    have : ((d2 + q2 : Nat) : Int).natAbs = d2 + q2 := rfl
    rw [this]; omega

/-! ## 3. Theorem 3: Ozaki 8-Byte & 17-Byte CRT Injectivity & `i32` Non-Overflow -/

/-- 8-byte Ozaki/CRT modulus basis (`≤ 256`). -/
def crt8Moduli : List Nat :=
  [256, 255, 253, 251, 247, 241, 239, 233]

/-- 17-byte Ozaki/CRT modulus basis (`≤ 256`) covering `2 * 256 * ((p61 - 1)/2)^2`. -/
def crt17Moduli : List Nat :=
  [256, 255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181]

/-- Product of a list of natural-number moduli. -/
def prodList : List Nat → Nat
  | [] => 1
  | m :: ms => m * prodList ms

/-- Pairwise coprimality predicate on a list of natural numbers. -/
def PairwiseCoprime : List Nat → Prop
  | [] => True
  | m :: ms => (∀ k ∈ ms, Nat.gcd m k = 1) ∧ PairwiseCoprime ms

theorem coprime_prodList : ∀ (m : Nat) (ms : List Nat),
    (∀ k ∈ ms, Nat.gcd m k = 1) → Nat.gcd m (prodList ms) = 1
  | m, [], _ => Nat.gcd_one_right m
  | m, k :: ms, h => by
    unfold prodList
    have hk : Nat.Coprime m k := h k (.head ms)
    have hms : Nat.Coprime m (prodList ms) :=
      coprime_prodList m ms (fun x hx => h x (.tail k hx))
    exact Nat.Coprime.mul_right hk hms

theorem prodList_dvd_of_pairwise_coprime : ∀ (mods : List Nat) (d : Nat),
    PairwiseCoprime mods →
    (∀ m ∈ mods, m ∣ d) →
    prodList mods ∣ d
  | [], _, _, _ => Nat.one_dvd _
  | m :: ms, d, ⟨hhead, htail⟩, hdvd => by
    unfold prodList
    have hm_dvd : m ∣ d := hdvd m (.head ms)
    have hms_dvd : prodList ms ∣ d :=
      prodList_dvd_of_pairwise_coprime ms d htail (fun k hk => hdvd k (.tail m hk))
    have hcop : Nat.Coprime m (prodList ms) := coprime_prodList m ms hhead
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hm_dvd hms_dvd

theorem int_euclid_decomp_nat (x : Int) (m : Nat) :
    x = (m : Int) * (x / (m : Int)) + x % (m : Int) := by
  cases m with
  | zero =>
    simp
  | succ m' =>
    cases x with
    | ofNat n =>
      have hn : (m' + 1) * (n / (m' + 1)) + n % (m' + 1) = n := Nat.div_add_mod n (m' + 1)
      have hed : (Int.ofNat n) / ((m' + 1 : Nat) : Int) = Int.ofNat (n / (m' + 1)) := rfl
      have hem : (Int.ofNat n) % ((m' + 1 : Nat) : Int) = Int.ofNat (n % (m' + 1)) := rfl
      rw [hed, hem]
      have hc := congrArg (fun k : Nat => (k : Int)) hn.symm
      simp only [Int.natCast_add, Int.natCast_mul] at hc
      exact hc
    | negSucc n =>
      have hn : (m' + 1) * (n / (m' + 1)) + n % (m' + 1) = n := Nat.div_add_mod n (m' + 1)
      have hrem_lt : n % (m' + 1) < m' + 1 := Nat.mod_lt n (by omega)
      have hed : (Int.negSucc n) / ((m' + 1 : Nat) : Int) = Int.negSucc (n / (m' + 1)) := rfl
      have hem : (Int.negSucc n) % ((m' + 1 : Nat) : Int) =
          Int.subNatNat (m' + 1) (n % (m' + 1) + 1) := rfl
      have hsub : Int.subNatNat (m' + 1) (n % (m' + 1) + 1) =
          (((m' + 1) - (n % (m' + 1) + 1) : Nat) : Int) := by
        unfold Int.subNatNat
        have hle : (n % (m' + 1) + 1) - (m' + 1) = 0 := by omega
        simp [hle]
      rw [hed, hem, hsub]
      have hneg1 : Int.negSucc n = -((n : Int) + 1) := rfl
      have hneg2 : Int.negSucc (n / (m' + 1)) = -(((n / (m' + 1) : Nat) : Int) + 1) := rfl
      rw [hneg1, hneg2]
      have hmul_neg : ((m' + 1 : Nat) : Int) * -(((n / (m' + 1) : Nat) : Int) + 1) =
          -(((m' + 1) * (n / (m' + 1)) + (m' + 1) : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul, Int.mul_neg, Int.mul_add, Int.mul_one]
      rw [hmul_neg]
      omega

theorem int_emod_nat_bounds {m : Nat} (hm : 0 < m) (x : Int) :
    0 ≤ x % (m : Int) ∧ x % (m : Int) < (m : Int) := by
  cases m with
  | zero => omega
  | succ m' =>
    cases x with
    | ofNat n =>
      have hem : ((n : Int)) % ((m' + 1 : Nat) : Int) = ((n % (m' + 1) : Nat) : Int) := rfl
      have hlt : n % (m' + 1) < m' + 1 := Nat.mod_lt n (by omega)
      change 0 ≤ ((n : Int)) % ((m' + 1 : Nat) : Int) ∧ ((n : Int)) % ((m' + 1 : Nat) : Int) < ((m' + 1 : Nat) : Int)
      rw [hem]; omega
    | negSucc n =>
      have hem : (Int.negSucc n) % ((m' + 1 : Nat) : Int) =
          Int.subNatNat (m' + 1) (n % (m' + 1) + 1) := rfl
      have hlt : n % (m' + 1) < m' + 1 := Nat.mod_lt n (by omega)
      have hsub : Int.subNatNat (m' + 1) (n % (m' + 1) + 1) =
          (((m' + 1) - (n % (m' + 1) + 1) : Nat) : Int) := by
        unfold Int.subNatNat
        have hle : (n % (m' + 1) + 1) - (m' + 1) = 0 := by omega
        simp [hle]
      rw [hem, hsub]; omega

private theorem dvd_natAbs_sub_of_emod_eq {x y : Int} {m : Nat}
    (h : x % (m : Int) = y % (m : Int)) :
    m ∣ (x - y).natAbs := by
  have hx := int_euclid_decomp_nat x m
  have hy := int_euclid_decomp_nat y m
  have hdiff : x - y = (m : Int) * (x / (m : Int) - y / (m : Int)) := by
    rw [Int.mul_sub]
    omega
  refine ⟨(x / (m : Int) - y / (m : Int)).natAbs, ?_⟩
  calc
    (x - y).natAbs = ((m : Int) * (x / (m : Int) - y / (m : Int))).natAbs := by rw [hdiff]
    _ = (m : Int).natAbs * (x / (m : Int) - y / (m : Int)).natAbs := Int.natAbs_mul _ _
    _ = m * (x / (m : Int) - y / (m : Int)).natAbs := rfl

/-- **Universal CRT Uniqueness**: Any two integers within `prodList mods` matching mod every `m ∈ mods` are equal. -/
theorem crt_unique_of_pairwise_coprime
    (mods : List Nat) (x y : Int)
    (hcop : PairwiseCoprime mods)
    (hbnd : (x - y).natAbs < prodList mods)
    (hmod : ∀ m ∈ mods, x % (m : Int) = y % (m : Int)) :
    x = y := by
  have hdvd : prodList mods ∣ (x - y).natAbs :=
    prodList_dvd_of_pairwise_coprime mods (x - y).natAbs hcop
      (fun m hm => dvd_natAbs_sub_of_emod_eq (hmod m hm))
  by_cases hz : (x - y).natAbs = 0
  · have hsub0 : x - y = 0 := Int.natAbs_eq_zero.mp hz
    omega
  · have hle : prodList mods ≤ (x - y).natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hdvd
    omega

theorem crt8_pairwise_coprime : PairwiseCoprime crt8Moduli := by
  simp only [crt8Moduli, PairwiseCoprime, List.mem_cons, List.not_mem_nil,
             or_false, forall_eq_or_imp, forall_eq, and_true]
  repeat (first | constructor | rfl | (intro _ h; exact False.elim h))

theorem crt17_pairwise_coprime : PairwiseCoprime crt17Moduli := by
  simp only [crt17Moduli, PairwiseCoprime, List.mem_cons, List.not_mem_nil,
             or_false, forall_eq_or_imp, forall_eq, and_true]
  repeat (first | constructor | rfl | (intro _ h; exact False.elim h))

theorem crt17_prod_gt_ozaki_bound :
    prodList crt17Moduli > 2 * 256 * ((p61 - 1) / 2) ^ 2 := by
  have hp : prodList crt17Moduli =
      256 * 255 * 253 * 251 * 247 * 241 * 239 * 233 * 229 *
      227 * 223 * 211 * 199 * 197 * 193 * 191 * 181 := by
    simp [crt17Moduli, prodList]
  have hrhs : 2 * 256 * ((p61 - 1) / 2) ^ 2 = 2 * 256 * ((2287828610704211969 - 1) / 2) ^ 2 := rfl
  rw [hp, hrhs]
  omega

theorem ozaki_i32_diag_no_overflow : 8 * 256 * 255 * 255 < 2 ^ 31 - 1 := by
  omega

/-- **Theorem 3 (`ozaki_crt8_and_crt17_injective`)**: Bundled Ozaki CRT basis & injectivity certificate. -/
theorem ozaki_crt8_and_crt17_injective :
    PairwiseCoprime crt8Moduli ∧
    PairwiseCoprime crt17Moduli ∧
    prodList crt17Moduli > 2 * 256 * ((p61 - 1) / 2) ^ 2 ∧
    8 * 256 * 255 * 255 < 2 ^ 31 - 1 ∧
    (∀ (x y : Int), (x - y).natAbs < prodList crt17Moduli →
      (∀ m ∈ crt17Moduli, x % (m : Int) = y % (m : Int)) → x = y) :=
  ⟨crt8_pairwise_coprime,
   crt17_pairwise_coprime,
   crt17_prod_gt_ozaki_bound,
   ozaki_i32_diag_no_overflow,
   fun x y hb hm => crt_unique_of_pairwise_coprime crt17Moduli x y crt17_pairwise_coprime hb hm⟩

/-! ## 4. Theorem 4: Exact Monomial Lookup in `Z[X]/(X^54 + X^27 + 1)` (`Φ₈₁`) -/

/-- Element of the 3-power cyclotomic ring `Z[X]/(X^54 + X^27 + 1)` (`Φ₈₁`, degree 54). -/
abbrev PolyPhi81 := Fin 54 → Int

/-- Constant term `p(0)` of an element in `Z[X]/(X^54 + X^27 + 1)`. -/
def constTermPhi81 (p : PolyPhi81) : Int := p ⟨0, by omega⟩

/-- Monomial `X^k` (`0 ≤ k < 54`) in `Z[X]/(X^54 + X^27 + 1)`. -/
def monomialPhi81 (k : Fin 54) : PolyPhi81 :=
  fun j => if j = k then 1 else 0

/-- Exact multiplication in `Z[X]/(X^54 + X^27 + 1)` using:
    - `X^{54 + r} = -X^{27 + r} - X^r` (`0 ≤ r < 27`), and
    - `X^{81 + r} = +X^r` (`0 ≤ r < 27`, since `(X^27 - 1)(X^54 + X^27 + 1) = X^81 - 1`). -/
def mulPhi81 (a b : PolyPhi81) : PolyPhi81 :=
  fun j =>
    finSum fun u : Fin 54 => finSum fun v : Fin 54 =>
      let e := u.val + v.val
      let coeff :=
        if e < 54 then
          if e = j.val then 1 else 0
        else if e < 81 then
          (if e - 27 = j.val then -1 else 0) + (if e - 54 = j.val then -1 else 0)
        else
          if e - 81 = j.val then 1 else 0
      coeff * (a u * b v)

/-- Soundness witness for `mulPhi81`: every monomial pair `X^u * X^v` (`u, v < 54`) satisfies
    `X^{u+v} = Q_{u,v}(X) * (X^54 + X^27 + 1) + R_{u,v}(X)` at every evaluation point `x : Int`. -/
theorem mulPhi81_monomial_reduction_sound (u v : Fin 54) (x : Int) :
    let e := u.val + v.val
    ∃ q : Int,
      x ^ e = q * (x ^ 54 + x ^ 27 + 1) +
        (if e < 54 then x ^ e
         else if e < 81 then -(x ^ (e - 27)) - x ^ (e - 54)
         else x ^ (e - 81)) := by
  intro e
  by_cases h54 : e < 54
  · refine ⟨0, ?_⟩
    simp [h54]
  · by_cases h81 : e < 81
    · refine ⟨x ^ (e - 54), ?_⟩
      simp only [h54, h81, ↓reduceIte]
      have he1 : (e - 54) + 54 = e := by omega
      have he2 : (e - 54) + 27 = e - 27 := by omega
      calc
        x ^ e = x ^ ((e - 54) + 54) := by rw [he1]
        _ = x ^ (e - 54) * x ^ 54 := Int.pow_add x (e - 54) 54
        _ = x ^ (e - 54) * (x ^ 54 + x ^ 27 + 1) + (-(x ^ (e - 27)) - x ^ (e - 54)) := by
          rw [Int.mul_add, Int.mul_add, ← Int.pow_add, ← Int.pow_add, he1, he2, Int.mul_one]
          omega
    · refine ⟨x ^ (e - 81) * (x ^ 27 - 1), ?_⟩
      simp only [h54, h81, ↓reduceIte]
      have he81 : (e - 81) + 81 = e := by omega
      have hcube : (x ^ 27 - 1) * (x ^ 54 + x ^ 27 + 1) = x ^ 81 - 1 := by
        have h54_eq : x ^ 54 = x ^ 27 * x ^ 27 := by rw [← Int.pow_add]
        have h81_eq : x ^ 81 = x ^ 27 * (x ^ 27 * x ^ 27) := by
          rw [← h54_eq, ← Int.pow_add]
        rw [h54_eq, h81_eq]
        simp only [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_one]
        omega
      calc
        x ^ e = x ^ ((e - 81) + 81) := by rw [he81]
        _ = x ^ (e - 81) * x ^ 81 := Int.pow_add x (e - 81) 81
        _ = x ^ (e - 81) * (x ^ 27 - 1) * (x ^ 54 + x ^ 27 + 1) + x ^ (e - 81) := by
          rw [Int.mul_assoc, hcube, Int.mul_sub, Int.mul_one]
          omega

/-- Lookup table polynomial `t_Φ(X) = -∑_{i=1}^{26} i * X^{54 - i}` in `Z[X]/(X^54 + X^27 + 1)`. -/
def tPhi81 : PolyPhi81 :=
  fun v => if 27 < v.val then -((54 - v.val : Nat) : Int) else 0

/-- **Theorem 4 (`phi81_monomial_constant_term_lookup`)**: Exact signed lookup over `Φ₈₁`. -/
theorem phi81_monomial_constant_term_lookup (k : Fin 54) :
    constTermPhi81 (mulPhi81 (monomialPhi81 k) tPhi81) =
      if k.val = 0 ∨ k.val = 27 then 0
      else if k.val < 27 then (k.val : Int)
      else -((k.val - 27 : Nat) : Int) := by
  unfold constTermPhi81 mulPhi81 monomialPhi81 tPhi81
  rw [finSum_eq_single k]
  · simp only [↓reduceIte, Int.one_mul]
    by_cases hk0 : k.val = 0
    · simp only [hk0, true_or, ↓reduceIte]
      apply finSum_eq_zero
      intro v
      by_cases hv : 27 < v.val
      · have hv0 : v.val ≠ 0 := by omega
        have hlt54 : v.val < 54 := v.isLt
        simp [hv, hv0, hlt54]
      · simp [hv]
    · by_cases hk27 : k.val = 27
      · simp only [hk27, or_true, ↓reduceIte]
        apply finSum_eq_zero
        intro v
        by_cases hv : 27 < v.val
        · have hnot54 : ¬ (27 + v.val < 54) := by omega
          have h81 : 27 + v.val < 81 := by have := v.isLt; omega
          have hv0 : v.val ≠ 0 := by omega
          have h2 : 27 + v.val - 54 ≠ 0 := by omega
          simp [hv, hnot54, h81, hv0, h2]
        · simp [hv]
      · by_cases hlt27 : k.val < 27
        · have hor : ¬ (k.val = 0 ∨ k.val = 27) := by omega
          simp only [hor, hlt27, ↓reduceIte]
          let v0 : Fin 54 := ⟨54 - k.val, by omega⟩
          rw [finSum_eq_single v0]
          · have hv0_gt : 27 < v0.val := by dsimp [v0]; omega
            have he_eq : k.val + v0.val = 54 := by dsimp [v0]; omega
            have hsub : 54 - v0.val = k.val := by dsimp [v0]; omega
            simp [hv0_gt, he_eq, hsub]
          · intro v hv_ne
            have hvv : v.val ≠ 54 - k.val := fun hv_eq => hv_ne (Fin.ext hv_eq)
            by_cases hv_gt : 27 < v.val
            · by_cases he54 : k.val + v.val < 54
              · have hv0 : v.val ≠ 0 := by omega
                simp [hv_gt, he54, hk0, hv0]
              · have he81 : k.val + v.val < 81 := by have := v.isLt; omega
                have h1 : k.val + v.val - 27 ≠ 0 := by omega
                have h2 : k.val + v.val - 54 ≠ 0 := by omega
                simp [hv_gt, he54, he81, h1, h2]
            · simp [hv_gt]
        · have hor : ¬ (k.val = 0 ∨ k.val = 27) := by omega
          simp only [hor, hlt27, ↓reduceIte]
          let v0 : Fin 54 := ⟨81 - k.val, by have := k.isLt; omega⟩
          rw [finSum_eq_single v0]
          · have hv0_gt : 27 < v0.val := by dsimp [v0]; have := k.isLt; omega
            have he_eq : k.val + v0.val = 81 := by dsimp [v0]; have := k.isLt; omega
            have hsub : 54 - v0.val = k.val - 27 := by dsimp [v0]; have := k.isLt; omega
            simp [hv0_gt, he_eq, hsub]
          · intro v hv_ne
            have hvv : v.val ≠ 81 - k.val := fun hv_eq => hv_ne (Fin.ext hv_eq)
            by_cases hv_gt : 27 < v.val
            · have hnot54 : ¬ (k.val + v.val < 54) := by omega
              by_cases he81 : k.val + v.val < 81
              · have h1 : k.val + v.val - 27 ≠ 0 := by omega
                have h2 : k.val + v.val - 54 ≠ 0 := by omega
                simp [hv_gt, hnot54, he81, h1, h2]
              · have h3 : k.val + v.val - 81 ≠ 0 := by have := k.isLt; have := v.isLt; omega
                simp [hv_gt, hnot54, he81, h3]
            · simp [hv_gt]
  · intro u hu_ne
    apply finSum_eq_zero
    intro v
    simp [hu_ne]

/-! ## 5. Universal Theorem 5: Adjoint-Projected `Gated DeltaNet` Identity -/

/-- Frobenius inner product `⟨A, B⟩_F = ∑_{i, j} A_{i,j} * B_{i,j}`. -/
def matInner {d : Nat} (A B : Mat d) : Int :=
  finSum fun i : Fin d => finSum fun j : Fin d => A i j * B i j

def vecDot {d : Nat} (x y : Fin d → Int) : Int :=
  finSum fun i : Fin d => x i * y i

def matVec {d : Nat} (A : Mat d) (v : Fin d → Int) (i : Fin d) : Int :=
  finSum fun j : Fin d => A i j * v j

def zeroMat {d : Nat} : Mat d := fun _ _ => 0

def addMat {d : Nat} (A B : Mat d) : Mat d := fun i j => A i j + B i j

def scaleMat {d : Nat} (c : Int) (A : Mat d) : Mat d := fun i j => c * A i j

theorem matInner_zero_right {d : Nat} (A : Mat d) : matInner A zeroMat = 0 := by
  unfold matInner zeroMat
  apply finSum_eq_zero
  intro i
  apply finSum_eq_zero
  intro j
  simp

theorem matInner_add_left {d : Nat} (A B C : Mat d) :
    matInner (addMat A B) C = matInner A C + matInner B C := by
  unfold matInner addMat
  rw [← finSum_add]
  apply finSum_congr; intro i
  rw [← finSum_add]
  apply finSum_congr; intro j
  exact Int.add_mul (A i j) (B i j) (C i j)

theorem matInner_add_right {d : Nat} (A B C : Mat d) :
    matInner A (addMat B C) = matInner A B + matInner A C := by
  unfold matInner addMat
  rw [← finSum_add]
  apply finSum_congr; intro i
  rw [← finSum_add]
  apply finSum_congr; intro j
  exact Int.mul_add (A i j) (B i j) (C i j)

theorem matInner_scale_left {d : Nat} (c : Int) (A B : Mat d) :
    matInner (scaleMat c A) B = c * matInner A B := by
  unfold matInner scaleMat
  rw [← finSum_mul_left]
  apply finSum_congr; intro i
  rw [← finSum_mul_left]
  apply finSum_congr; intro j
  exact Int.mul_assoc c (A i j) (B i j)

theorem matInner_scale_right {d : Nat} (A : Mat d) (c : Int) (B : Mat d) :
    matInner A (scaleMat c B) = c * matInner A B := by
  unfold matInner scaleMat
  rw [← finSum_mul_left]
  apply finSum_congr; intro i
  rw [← finSum_mul_left]
  apply finSum_congr; intro j
  rw [← Int.mul_assoc, Int.mul_comm (A i j) c, Int.mul_assoc]

/-- Forward fast-weight state trajectory `S_{t+1} = α_t S_t + β_t (k_t ⊗ u_tᵀ)`. -/
def gdnStates {d : Nat} (S0 : Mat d) (α β : Nat → Int) (k u : Nat → Fin d → Int) : Nat → Mat d
  | 0 => S0
  | t + 1 => addMat (scaleMat (α t) (gdnStates S0 α β k u t))
                    (scaleMat (β t) (outerProd (k t) (u t)))

/-- Backward adjoint recurrence `A_T = 0`, `A_t = α_t A_{t+1} + M_t` (`0 ≤ t < T`). -/
def gdnAdjointStep {d : Nat} (T : Nat) (α : Nat → Int) (M : Nat → Mat d) (t : Nat) : Mat d :=
  if h : t < T then
    addMat (scaleMat (α t) (gdnAdjointStep T α M (t + 1))) (M t)
  else
    zeroMat
termination_by T - t
decreasing_by omega

/-- Step-indexed summation by parts for arbitrary horizon `T` and dimension `d`. -/
theorem adjoint_projected_gdn_step_identity
    {d : Nat} (T : Nat) (S0 : Mat d) (α β : Nat → Int)
    (k u : Nat → Fin d → Int) (M : Nat → Mat d) :
    let S := gdnStates S0 α β k u
    let A := gdnAdjointStep T α M
    rangeSum T (fun t => matInner (S t) (M t)) =
      matInner S0 (A 0) +
      rangeSum T (fun t => β t * matInner (outerProd (k t) (u t)) (A (t + 1))) := by
  intro S A
  have htele : ∀ n : Nat, n ≤ T →
      matInner (S n) (A n) + rangeSum n (fun t => matInner (S t) (M t)) =
        matInner S0 (A 0) +
        rangeSum n (fun t => β t * matInner (outerProd (k t) (u t)) (A (t + 1))) := by
    intro n hn
    induction n with
    | zero =>
      simp [rangeSum, S, gdnStates]
    | succ n ih =>
      have ih_n := ih (by omega)
      have hn_lt : n < T := by omega
      have hAn : A n = addMat (scaleMat (α n) (A (n + 1))) (M n) := by
        dsimp [A]
        conv => lhs; unfold gdnAdjointStep
        simp [hn_lt]
      have hSn : S (n + 1) = addMat (scaleMat (α n) (S n)) (scaleMat (β n) (outerProd (k n) (u n))) :=
        rfl
      have hstep :
          matInner (S (n + 1)) (A (n + 1)) - matInner (S n) (A n) =
            β n * matInner (outerProd (k n) (u n)) (A (n + 1)) - matInner (S n) (M n) := by
        rw [hSn, hAn, matInner_add_left, matInner_scale_left, matInner_scale_left,
            matInner_add_right, matInner_scale_right]
        omega
      simp only [rangeSum]
      omega
  have hT := htele T (Nat.le_refl T)
  have hAT : A T = zeroMat := by
    dsimp [A]
    conv => lhs; unfold gdnAdjointStep
    simp
  rw [hAT, matInner_zero_right] at hT
  omega

/-- Post-update backward adjoint `A` for probing `⟨S_{t+1}, M_{t+1}⟩` across `t = 0 .. T - 1`
    (`A_{T+1} = 0`, `A_s = α_s A_{s+1} + M_s` for `1 ≤ s ≤ T`, and `A_0 = α_0 A_1`). -/
def gdnAdjointPost {d : Nat} (T : Nat) (α : Nat → Int) (M : Nat → Mat d) : Nat → Mat d :=
  gdnAdjointStep (T + 1) α (fun s => if s = 0 then zeroMat else M s)

private theorem rangeSum_succ_shift (f : Nat → Int) : ∀ n : Nat,
    rangeSum (n + 1) (fun s => if s = 0 then 0 else f (s - 1)) = rangeSum n f
  | 0 => by simp [rangeSum]
  | n + 1 => by
    change rangeSum (n + 1) (fun s => if s = 0 then 0 else f (s - 1)) +
             (if n + 1 = 0 then 0 else f ((n + 1) - 1)) = rangeSum n f + f n
    rw [rangeSum_succ_shift f n]
    have hsub : (n + 1) - 1 = n := by omega
    simp [hsub]

/-- **Universal Theorem 5 (`adjoint_projected_gdn_identity`)**: Backward adjoint identity for
    post-update probes `∑_{t < T} ⟨S_{t+1}, M_{t+1}⟩` over ANY horizon `T` and dimension `d`. -/
theorem adjoint_projected_gdn_identity
    {d : Nat} (T : Nat) (S0 : Mat d) (α β : Nat → Int)
    (k u : Nat → Fin d → Int) (M : Nat → Mat d) :
    let S := gdnStates S0 α β k u
    let A := gdnAdjointPost T α M
    rangeSum T (fun t => matInner (S (t + 1)) (M (t + 1))) =
      matInner S0 (A 0) +
      rangeSum T (fun t => β t * matInner (outerProd (k t) (u t)) (A (t + 1))) := by
  intro S A
  let M' : Nat → Mat d := fun s => if s = 0 then zeroMat else M s
  have hlhs : rangeSum (T + 1) (fun s => matInner (S s) (M' s)) =
      rangeSum T (fun t => matInner (S (t + 1)) (M (t + 1))) := by
    have hcongr : rangeSum (T + 1) (fun s => matInner (S s) (M' s)) =
        rangeSum (T + 1) (fun s => if s = 0 then 0 else matInner (S ((s - 1) + 1)) (M ((s - 1) + 1))) := by
      apply rangeSum_congr
      intro s _
      by_cases hs0 : s = 0
      · subst hs0; simp [M', matInner_zero_right]
      · have hs_eq : (s - 1) + 1 = s := by omega
        simp [hs0, M', hs_eq]
    rw [hcongr, rangeSum_succ_shift (fun t => matInner (S (t + 1)) (M (t + 1))) T]
  have hAT1 : A (T + 1) = zeroMat := by
    dsimp [A, gdnAdjointPost]
    conv => lhs; unfold gdnAdjointStep
    simp
  have hrhs :
      rangeSum (T + 1) (fun t => β t * matInner (outerProd (k t) (u t)) (A (t + 1))) =
      rangeSum T (fun t => β t * matInner (outerProd (k t) (u t)) (A (t + 1))) := by
    simp [rangeSum, hAT1, matInner_zero_right]
  have hstep := adjoint_projected_gdn_step_identity (T + 1) S0 α β k u M'
  dsimp only at hstep
  change rangeSum (T + 1) (fun t => matInner (S t) (M' t)) =
    matInner S0 (A 0) +
      rangeSum (T + 1) (fun t => β t * matInner (outerProd (k t) (u t)) (A (t + 1))) at hstep
  rw [hlhs, hrhs] at hstep
  exact hstep

/-- Rank-1 probe reduction: `⟨k ⊗ uᵀ, A⟩_F = ⟨k, A u⟩`, eliminating intermediate `d × d` matrices. -/
theorem matInner_outerProd_eq_vecDot_matVec {d : Nat} (k u : Fin d → Int) (A : Mat d) :
    matInner (outerProd k u) A = vecDot k (matVec A u) := by
  unfold matInner outerProd vecDot matVec
  apply finSum_congr; intro i
  calc
    finSum (fun j : Fin d => k i * u j * A i j)
      = finSum (fun j : Fin d => k i * (A i j * u j)) := by
        apply finSum_congr; intro j
        rw [Int.mul_assoc, Int.mul_comm (u j) (A i j)]
    _ = k i * finSum (fun j : Fin d => A i j * u j) := finSum_mul_left (k i) _

/-- Matrix-free vector recurrence for two-term rank-1 probes `M_t = q_t λ_tᵀ + k_{t+1} μ_{t+1}ᵀ`:
    `(A_t v)` updates purely via scalar dot products `⟨λ_t, v⟩` and `⟨μ_{t+1}, v⟩`. -/
theorem adjoint_rank1_probe_matvec_step
    {d : Nat} (α_t : Int) (A_next : Mat d)
    (q_t lam_t k_next mu_next v : Fin d → Int) (i : Fin d) :
    let M_t := addMat (outerProd q_t lam_t) (outerProd k_next mu_next)
    matVec (addMat (scaleMat α_t A_next) M_t) v i =
      α_t * matVec A_next v i + vecDot lam_t v * q_t i + vecDot mu_next v * k_next i := by
  intro M_t
  dsimp only [M_t]
  unfold matVec addMat scaleMat outerProd vecDot
  have hdist :
      (finSum fun j : Fin d => (α_t * A_next i j + (q_t i * lam_t j + k_next i * mu_next j)) * v j) =
      (finSum fun j : Fin d => α_t * A_next i j * v j + (q_t i * lam_t j * v j + k_next i * mu_next j * v j)) := by
    apply finSum_congr; intro j
    rw [Int.add_mul, Int.add_mul]
  rw [hdist, finSum_add, finSum_add]
  have h1 : finSum (fun j : Fin d => α_t * A_next i j * v j) =
      α_t * finSum (fun j : Fin d => A_next i j * v j) := by
    rw [← finSum_mul_left]
    apply finSum_congr; intro j; exact Int.mul_assoc _ _ _
  have h2 : finSum (fun j : Fin d => q_t i * lam_t j * v j) =
      finSum (fun j : Fin d => lam_t j * v j) * q_t i := by
    rw [← finSum_mul_right]
    apply finSum_congr; intro j
    rw [Int.mul_assoc, Int.mul_comm (q_t i), Int.mul_assoc]
  have h3 : finSum (fun j : Fin d => k_next i * mu_next j * v j) =
      finSum (fun j : Fin d => mu_next j * v j) * k_next i := by
    rw [← finSum_mul_right]
    apply finSum_congr; intro j
    rw [Int.mul_assoc, Int.mul_comm (k_next i), Int.mul_assoc]
  rw [h1, h2, h3]
  omega

end Hfhss
