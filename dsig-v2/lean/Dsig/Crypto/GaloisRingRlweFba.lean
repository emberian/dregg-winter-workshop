import Dsig.Tactics.AxiomAudit

/-!
# `Dsig.Crypto.GaloisRingRlweFba` — Galois Ring `GR(2^128, 5)`, Threshold `RLWE mod 2^128`
# Monotone-Curve Dark Batch Clearing, and Sqrt-Free Integer Fenchel `@farkas_cert`

Mechanizes the mathematical core of `crates/dsig-dark-coord/src/gr128_flow_fba.rs`:

1. **Plain `Z_{2^128}` Non-Invertibility Separation (`even_diff_no_inverse_mod_pow2`)**:
   Every even difference `(3 - 1)` (or general `2 * d`) is a zero divisor with no multiplicative
   inverse modulo `2^k` (`k > 0`), ruling out standard Shamir Lagrange interpolation over `Z_{2^128}`.
2. **Galois Ring `GR(2^128, 5) = Z_{2^128}[Y] / (Y^5 + Y^2 + 1)` & 7-Step Hensel Lifting**:
   - `gf32_irred_no_zero_divisors`: `GF(2)[Y] / (Y^5 + Y^2 + 1)` has zero divisors `= {0}` (`decide +kernel`).
   - `hensel_lift_pow` / `hensel_lift_128`: starting from any mod-2 inverse `a * u_0 ≡ 1 (mod 2)`,
     iterating `u_{s+1} = u_s * (2 - a * u_s)` 7 times satisfies `a * u_7 ≡ 1 (mod 2^128)`.
   - `gr128_all_31_points_pairwise_diffs_invertible`: for ANY 31 lifts `α_0, ..., α_30` distinct
     and nonzero mod 2 (canonical lifts or Teichmuller lifts), all `31 * 30` pairwise differences
     `α_i - α_j` (`i ≠ j`) and all `31` points `α_i` have exact Hensel inverses mod `2^128`.
   - `shamir_gr128_reconstruct_exact`: general `(t, N)` Shamir Lagrange interpolation over
     `GR(2^128, 5)` recovers `P(0)` exactly mod `2^128` with zero `N!` scaling.
3. **Monotone Step-Curve No-Spoofing & Exact `RLWE mod 2^128` Rounding**:
   - `idempotent_mod_pow2`: `Z_{2^k}` has no non-trivial idempotents (`b * (b - 1) ≡ 0 → b ∈ {0, 1}`).
   - `monotone_step_curve_no_spoof` & `monotone_buy_curve_no_spoof`: boolean-gated monotone step
     curves `v_k = b_k * amt` with `amt ≤ bal ≤ B_max` and `M * B_max < 2^48` aggregate to a
     monotone, non-negative, wrap-free demand curve `< 2^48`.
   - `rlwe128_round_decode_exact`: with `Delta = 2^80`, any message `m < 2^48` plus total noise
     `e ∈ [-2^79, 2^79)` decodes bit-for-bit to `m`.
4. **Sqrt-Free Integer Fenchel `@farkas_cert` Soundness**:
   - `farkas_sqrt_floor_upper_bounds_exact_root`: `n_i * s_i^2 ≤ d_i * ν1 * ν2 * R1 * R2` implies
     `2 * s_i ≤ 2 * sqrt(...)` and `arb_hat(ν, s_i) ≥ arb(ν)` with zero floating-point arithmetic.
   - `farkas_pool_upper_bounds_trade_dir12`, `farkas_pool_upper_bounds_trade_dir21`, and
     `farkas_pool_deadzone_sound`: direct completing-the-square proofs (zero `Real`, zero `sqrt`)
     that EVERY feasible constant-product trade `Δ ∈ T_i` has profit `≤ arb_hat(ν, s_i)`.
   - `farkas_cert_global_gap_sound`: global weak duality and `ε`-optimality gap soundness across
     arbitrary multi-pool + limit-order-book networks.
5. **Verified, Batch-Bound Threshold Decryption & Per-Order Complementary Slackness**:
   - `raw_partial_decrypt_zero_divisor_query_leaks` / `raw_partial_decrypt_two_queries_recover_share`:
     a partial decryption of the chosen ciphertext `c1 = 2^62` reveals `s_tilde mod 2^66`, and a
     second query `c1 = 1` pins `s_tilde` uniquely: the reason decryption accepts only an
     `AdmittedBatch` of proof-verified orders.
   - `projection_row_pair_detects_large_coordinate`, `shift_coordinate_is_large`,
     `verifiable_partial_shift_detection_sound`: a partial decryption shifted by `2^80 * δ`
     (`δ ≢ 0 mod 2^48`) has an error coordinate outside the `2^73` proof window, so each binary
     projection row rejects with probability `≥ 1/2`.
   - `honest_smudge_projection_fits_window`: honest `n = 8192` smudging (`|e| < 6 * 2^56`) always
     fits the 73-bit window (completeness).
   - `rlwe128_batch_noise_cbd2_le`: verified order proofs (`|u|, |e0|, |e1| < 2^17`) and the dealer's
     `CBD(2)` secret and public-key error (`|s|, |e_pk| ≤ 2`) bound the batch noise of `1024` orders
     plus the re-randomizer by `1025 * (4n + 1) * 2^17 ≤ 2^43` at `n = 8192`.
   - `rlwe128_batch_smudge_budget_exact`: the deployed constants (message at bit 80, batch noise
     `≤ 2^43`, `t ≤ 31` verified partials each `< 2^73`) decode exactly.
   - `per_order_complementary_slackness_prevents_surplus_theft`: complementary slackness at the
     uniform price gives users the whole book conjugate and the bucket-wise maximal surplus.
-/

namespace Dsig.Crypto.GaloisRingRlweFba

set_option autoImplicit false
set_option Elab.async false

/-! ## 1. Plain `Z_{2^128}` Non-Invertibility Separation -/

/-- Over `Z_{2^k}` (`k > 0`), the difference `3 - 1 = 2` has no multiplicative inverse. -/
theorem even_diff_no_inverse_mod_pow2 (k : Nat) (inv : Int) (hk : 0 < k) :
    ¬ ((2 ^ k : Int) ∣ ((3 - 1) * inv - 1)) := by
  intro ⟨q, hq⟩
  have h2dvd : (2 : Int) ∣ (2 ^ k : Int) := by
    cases k with
    | zero => omega
    | succ m => exact ⟨2 ^ m, by rw [Int.pow_succ, Int.mul_comm]⟩
  obtain ⟨t, ht⟩ := h2dvd
  have : 2 * inv - 1 = 2 * (t * q) := by
    calc 2 * inv - 1 = (3 - 1) * inv - 1 := by omega
      _ = (2 ^ k : Int) * q := hq
      _ = (2 * t) * q := by rw [ht]
      _ = 2 * (t * q) := Int.mul_assoc 2 t q
  omega

/-- Concrete specialization at `k = 128`: `(3 - 1) * inv % 2^128 ≠ 1` for every `inv : Int`. -/
theorem even_diff_no_inverse_mod_2_128 (inv : Int) :
    ((3 - 1) * inv) % (2 ^ 128 : Int) ≠ 1 := by
  intro h
  have hdvd : (2 ^ 128 : Int) ∣ ((3 - 1) * inv - 1) :=
    ⟨((3 - 1) * inv) / (2 ^ 128 : Int), by omega⟩
  exact even_diff_no_inverse_mod_pow2 128 inv (by decide) hdvd

/-- General separation: NO even difference `2 * d` is invertible modulo `2^128`. -/
theorem any_even_diff_no_inverse_mod_2_128 (d inv : Int) :
    ((2 * d) * inv) % (2 ^ 128 : Int) ≠ 1 := by
  intro h
  have hdvd : (2 ^ 128 : Int) ∣ ((2 * d) * inv - 1) :=
    ⟨((2 * d) * inv) / (2 ^ 128 : Int), by omega⟩
  obtain ⟨q, hq⟩ := hdvd
  have hpow : (2 ^ 128 : Int) = 2 * (2 ^ 127 : Int) := by
    rw [show (128 : Nat) = 127 + 1 from rfl, Int.pow_succ, Int.mul_comm]
  rw [hpow, Int.mul_assoc] at hq
  omega

/-! ## 2. Galois Ring `GR(2^128, 5) = Z_{2^128}[Y] / (Y^5 + Y^2 + 1)` & Hensel Lifting -/

/-- Exact element of `Z[Y] / (Y^5 + Y^2 + 1)` represented by its five integer coefficients. -/
structure Poly5 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  deriving DecidableEq, Repr

namespace Poly5

def zero : Poly5 := ⟨0, 0, 0, 0, 0⟩
def one : Poly5 := ⟨1, 0, 0, 0, 0⟩
def ofInt (k : Int) : Poly5 := ⟨k, 0, 0, 0, 0⟩

def add (a b : Poly5) : Poly5 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4⟩

def sub (a b : Poly5) : Poly5 :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4⟩

def neg (a : Poly5) : Poly5 :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4⟩

/-- Exact multiplication in `Z[Y] / (Y^5 + Y^2 + 1)` using:
    `Y^5 = -Y^2 - 1`, `Y^6 = -Y^3 - Y`, `Y^7 = -Y^4 - Y^2`, `Y^8 = -Y^3 + Y^2 + 1`. -/
def mul (a b : Poly5) : Poly5 :=
  let s0 := a.c0 * b.c0
  let s1 := a.c0 * b.c1 + a.c1 * b.c0
  let s2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let s3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let s4 := a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0
  let s5 := a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1
  let s6 := a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2
  let s7 := a.c3 * b.c4 + a.c4 * b.c3
  let s8 := a.c4 * b.c4
  ⟨s0 - s5 + s8, s1 - s6, s2 - s5 - s7 + s8, s3 - s6 - s8, s4 - s7⟩

theorem ext {a b : Poly5} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2)
    (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4) : a = b := by
  cases a; cases b; simp_all

theorem add_comm (a b : Poly5) : add a b = add b a := by
  cases a; cases b; apply ext <;> simp only [add] <;> omega

theorem add_assoc (a b c : Poly5) : add (add a b) c = add a (add b c) := by
  cases a; cases b; cases c; apply ext <;> simp only [add] <;> omega

theorem zero_add (a : Poly5) : add zero a = a := by
  cases a; apply ext <;> simp only [add, zero] <;> omega

theorem add_zero (a : Poly5) : add a zero = a := by
  cases a; apply ext <;> simp only [add, zero] <;> omega

theorem sub_self (a : Poly5) : sub a a = zero := by
  cases a; apply ext <;> simp only [sub, zero] <;> omega

theorem sub_zero (a : Poly5) : sub a zero = a := by
  cases a; apply ext <;> simp only [sub, zero] <;> omega

theorem sub_add_cancel (a b : Poly5) : add (sub a b) b = a := by
  cases a; cases b; apply ext <;> simp only [add, sub] <;> omega

theorem mul_comm (a b : Poly5) : mul a b = mul b a := by
  cases a; cases b; apply ext <;> simp only [mul] <;> grind

theorem one_mul (a : Poly5) : mul one a = a := by
  cases a; apply ext <;> simp only [mul, one] <;> grind

theorem mul_one (a : Poly5) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem zero_mul (a : Poly5) : mul zero a = zero := by
  cases a; apply ext <;> simp only [mul, zero] <;> grind

theorem mul_zero (a : Poly5) : mul a zero = zero := by
  rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Poly5) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a; cases b; cases c; apply ext <;> simp only [mul, add] <;> grind

theorem right_distrib (a b c : Poly5) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_sub (a b c : Poly5) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  cases a; cases b; cases c; apply ext <;> simp only [mul, sub] <;> grind

theorem sub_mul (a b c : Poly5) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem mul_assoc (a b c : Poly5) : mul (mul a b) c = mul a (mul b c) := by
  cases a; cases b; cases c; apply ext <;> simp only [mul] <;> grind

theorem ofInt_two_eq : ofInt 2 = add one one := by
  apply ext <;> simp [ofInt, add, one]

/-- Core algebraic identity powering quadratic Hensel-Newton convergence:
    `1 - a * (u * (2 - a * u)) = (1 - a * u)^2` in `Z[Y] / (Y^5 + Y^2 + 1)`. -/
theorem hensel_identity (a u : Poly5) :
    sub one (mul a (mul u (sub (ofInt 2) (mul a u)))) =
      mul (sub one (mul a u)) (sub one (mul a u)) := by
  rw [← mul_assoc a u, ofInt_two_eq]
  generalize mul a u = x
  rw [mul_sub x (add one one) x, left_distrib x one one, mul_one]
  rw [sub_mul one x (sub one x), one_mul, mul_sub x one x, mul_one]
  cases x; apply ext <;> simp only [sub, add, one] <;> omega

end Poly5

/-- Componentwise divisibility `m ∣ x` in `Z[Y] / (Y^5 + Y^2 + 1)`. -/
def DvdMod (m : Int) (x : Poly5) : Prop :=
  (m ∣ x.c0) ∧ (m ∣ x.c1) ∧ (m ∣ x.c2) ∧ (m ∣ x.c3) ∧ (m ∣ x.c4)

/-- Ring congruence `x ≡ y (mod m)` in `Z[Y] / (Y^5 + Y^2 + 1)`. -/
def CongMod (m : Int) (x y : Poly5) : Prop :=
  DvdMod m (Poly5.sub x y)

theorem congMod_refl (m : Int) (x : Poly5) : CongMod m x x := by
  rw [CongMod, Poly5.sub_self]
  exact ⟨⟨0, by simp [Poly5.zero]⟩, ⟨0, by simp [Poly5.zero]⟩, ⟨0, by simp [Poly5.zero]⟩,
    ⟨0, by simp [Poly5.zero]⟩, ⟨0, by simp [Poly5.zero]⟩⟩

theorem congMod_symm {m : Int} {x y : Poly5} (h : CongMod m x y) : CongMod m y x := by
  obtain ⟨⟨q0, h0⟩, ⟨q1, h1⟩, ⟨q2, h2⟩, ⟨q3, h3⟩, ⟨q4, h4⟩⟩ := h
  simp only [Poly5.sub] at h0 h1 h2 h3 h4
  refine ⟨⟨-q0, ?_⟩, ⟨-q1, ?_⟩, ⟨-q2, ?_⟩, ⟨-q3, ?_⟩, ⟨-q4, ?_⟩⟩ <;>
    simp only [Poly5.sub, Int.mul_neg] <;> omega

theorem congMod_trans {m : Int} {x y z : Poly5} (hxy : CongMod m x y) (hyz : CongMod m y z) :
    CongMod m x z := by
  obtain ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩, ⟨a4, ha4⟩⟩ := hxy
  obtain ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩, ⟨b2, hb2⟩, ⟨b3, hb3⟩, ⟨b4, hb4⟩⟩ := hyz
  simp only [Poly5.sub] at ha0 ha1 ha2 ha3 ha4 hb0 hb1 hb2 hb3 hb4
  refine ⟨⟨a0 + b0, ?_⟩, ⟨a1 + b1, ?_⟩, ⟨a2 + b2, ?_⟩, ⟨a3 + b3, ?_⟩, ⟨a4 + b4, ?_⟩⟩ <;>
    simp only [Poly5.sub, Int.mul_add] <;> omega

theorem congMod_add {m : Int} {a b c d : Poly5} (h1 : CongMod m a b) (h2 : CongMod m c d) :
    CongMod m (Poly5.add a c) (Poly5.add b d) := by
  obtain ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩, ⟨a4, ha4⟩⟩ := h1
  obtain ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩, ⟨b2, hb2⟩, ⟨b3, hb3⟩, ⟨b4, hb4⟩⟩ := h2
  simp only [Poly5.sub] at ha0 ha1 ha2 ha3 ha4 hb0 hb1 hb2 hb3 hb4
  refine ⟨⟨a0 + b0, ?_⟩, ⟨a1 + b1, ?_⟩, ⟨a2 + b2, ?_⟩, ⟨a3 + b3, ?_⟩, ⟨a4 + b4, ?_⟩⟩ <;>
    simp only [Poly5.sub, Poly5.add, Int.mul_add] <;> omega

theorem congMod_sub {m : Int} {a b c d : Poly5} (h1 : CongMod m a b) (h2 : CongMod m c d) :
    CongMod m (Poly5.sub a c) (Poly5.sub b d) := by
  obtain ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩, ⟨a4, ha4⟩⟩ := h1
  obtain ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩, ⟨b2, hb2⟩, ⟨b3, hb3⟩, ⟨b4, hb4⟩⟩ := h2
  simp only [Poly5.sub] at ha0 ha1 ha2 ha3 ha4 hb0 hb1 hb2 hb3 hb4
  refine ⟨⟨a0 - b0, ?_⟩, ⟨a1 - b1, ?_⟩, ⟨a2 - b2, ?_⟩, ⟨a3 - b3, ?_⟩, ⟨a4 - b4, ?_⟩⟩ <;>
    simp only [Poly5.sub, Int.mul_sub] <;> omega

/-- Product of `m`-divisible and `n`-divisible elements of `Poly5` is `m * n`-divisible. -/
theorem dvdMod_mul {m n : Int} {x y : Poly5} (hx : DvdMod m x) (hy : DvdMod n y) :
    DvdMod (m * n) (Poly5.mul x y) := by
  obtain ⟨⟨x0, hx0⟩, ⟨x1, hx1⟩, ⟨x2, hx2⟩, ⟨x3, hx3⟩, ⟨x4, hx4⟩⟩ := hx
  obtain ⟨⟨y0, hy0⟩, ⟨y1, hy1⟩, ⟨y2, hy2⟩, ⟨y3, hy3⟩, ⟨y4, hy4⟩⟩ := hy
  let q := Poly5.mul ⟨x0, x1, x2, x3, x4⟩ ⟨y0, y1, y2, y3, y4⟩
  refine ⟨⟨q.c0, ?_⟩, ⟨q.c1, ?_⟩, ⟨q.c2, ?_⟩, ⟨q.c3, ?_⟩, ⟨q.c4, ?_⟩⟩ <;>
    (simp only [q, Poly5.mul]; rw [hx0, hx1, hx2, hx3, hx4, hy0, hy1, hy2, hy3, hy4]; grind)

theorem dvdMod_mul_left {m : Int} (a : Poly5) {x : Poly5} (hx : DvdMod m x) :
    DvdMod m (Poly5.mul a x) := by
  have ha : DvdMod 1 a := ⟨⟨a.c0, by omega⟩, ⟨a.c1, by omega⟩, ⟨a.c2, by omega⟩,
    ⟨a.c3, by omega⟩, ⟨a.c4, by omega⟩⟩
  have h := dvdMod_mul ha hx
  simpa [Int.one_mul] using h

theorem congMod_mul_left {m : Int} (a : Poly5) {x y : Poly5} (h : CongMod m x y) :
    CongMod m (Poly5.mul a x) (Poly5.mul a y) := by
  rw [CongMod, ← Poly5.mul_sub]
  exact dvdMod_mul_left a h

theorem congMod_mul_right {m : Int} {x y : Poly5} (h : CongMod m x y) (a : Poly5) :
    CongMod m (Poly5.mul x a) (Poly5.mul y a) := by
  rw [Poly5.mul_comm x a, Poly5.mul_comm y a]
  exact congMod_mul_left a h

theorem congMod_mul {m : Int} {a b c d : Poly5} (h1 : CongMod m a b) (h2 : CongMod m c d) :
    CongMod m (Poly5.mul a c) (Poly5.mul b d) :=
  congMod_trans (congMod_mul_right h1 c) (congMod_mul_left b h2)

/-- Single Hensel-Newton inverse-lifting step `u |-> u * (2 - a * u)`. -/
def henselStep (a u : Poly5) : Poly5 :=
  Poly5.mul u (Poly5.sub (Poly5.ofInt 2) (Poly5.mul a u))

/-- Iterate Hensel-Newton inverse lifting `s` times. -/
def henselLift (a u0 : Poly5) : Nat → Poly5
  | 0 => u0
  | s + 1 => henselStep a (henselLift a u0 s)

/-- Quadratic Hensel convergence step: `a * u ≡ 1 (mod m)` implies `a * henselStep a u ≡ 1 (mod m^2)`. -/
theorem hensel_step_sq {m : Int} {a u : Poly5} (h : CongMod m (Poly5.mul a u) Poly5.one) :
    CongMod (m * m) (Poly5.mul a (henselStep a u)) Poly5.one := by
  have h1 : DvdMod m (Poly5.sub Poly5.one (Poly5.mul a u)) := congMod_symm h
  have h2 : DvdMod (m * m) (Poly5.mul (Poly5.sub Poly5.one (Poly5.mul a u))
      (Poly5.sub Poly5.one (Poly5.mul a u))) := dvdMod_mul h1 h1
  rw [← Poly5.hensel_identity a u] at h2
  exact congMod_symm h2

/-- Inductive Hensel lifting: `s` steps lift a mod-2 inverse to an exact inverse mod `2^(2^s)`. -/
theorem hensel_lift_pow : ∀ (s : Nat) (a u0 : Poly5),
    CongMod 2 (Poly5.mul a u0) Poly5.one →
    CongMod ((2 : Int) ^ (2 ^ s)) (Poly5.mul a (henselLift a u0 s)) Poly5.one
  | 0, _, _, h => by simpa [henselLift] using h
  | s + 1, a, u0, h => by
      have ih := hensel_lift_pow s a u0 h
      have hsq := hensel_step_sq ih
      have hexp : ((2 : Int) ^ (2 ^ s)) * ((2 : Int) ^ (2 ^ s)) = (2 : Int) ^ (2 ^ (s + 1)) := by
        rw [← Int.pow_add, Nat.pow_succ, Nat.mul_two]
      rw [hexp] at hsq
      exact hsq

/-- **7-Step Hensel Lifting Theorem for `GR(2^128, 5)`**:
    Any element `a` with mod-2 inverse `u0` satisfies `a * henselLift a u0 7 ≡ 1 (mod 2^128)`. -/
theorem hensel_lift_128 (a u0 : Poly5) (h : CongMod 2 (Poly5.mul a u0) Poly5.one) :
    CongMod (2 ^ 128 : Int) (Poly5.mul a (henselLift a u0 7)) Poly5.one := by
  have h7 := hensel_lift_pow 7 a u0 h
  simpa [show (2 : Nat) ^ 7 = 128 by decide] using h7

/-! ### Mod-2 Quotient Field `GF(2^5) = F_2[Y] / (Y^5 + Y^2 + 1)` -/

/-- Shift-and-XOR multiplication in `GF(2^5) = F_2[Y] / (Y^5 + Y^2 + 1)` on 5-bit words `0..31`. -/
def gf32Mul (a b : Nat) : Nat :=
  let a := a &&& 31
  let b := b &&& 31
  let r0 := if (b &&& 1) != 0 then a else 0
  let r1 := r0 ^^^ (if ((b >>> 1) &&& 1) != 0 then a <<< 1 else 0)
  let r2 := r1 ^^^ (if ((b >>> 2) &&& 1) != 0 then a <<< 2 else 0)
  let r3 := r2 ^^^ (if ((b >>> 3) &&& 1) != 0 then a <<< 3 else 0)
  let r4 := r3 ^^^ (if ((b >>> 4) &&& 1) != 0 then a <<< 4 else 0)
  let s8 := if ((r4 >>> 8) &&& 1) != 0 then r4 ^^^ (0b100101 <<< 3) else r4
  let s7 := if ((s8 >>> 7) &&& 1) != 0 then s8 ^^^ (0b100101 <<< 2) else s8
  let s6 := if ((s7 >>> 6) &&& 1) != 0 then s7 ^^^ (0b100101 <<< 1) else s7
  let s5 := if ((s6 >>> 5) &&& 1) != 0 then s6 ^^^ 0b100101 else s6
  s5 &&& 31

/-- Square-and-multiply inverse `a^30` in `GF(2^5)`. -/
def gf32Inv (a : Nat) : Nat :=
  let a2 := gf32Mul a a
  let a4 := gf32Mul a2 a2
  let a8 := gf32Mul a4 a4
  let a16 := gf32Mul a8 a8
  gf32Mul a2 (gf32Mul a4 (gf32Mul a8 a16))

/-- Canonical binary lift of a 5-bit word into `Poly5`. -/
def ofBits5 (w : Nat) : Poly5 :=
  ⟨Int.ofNat ((w >>> 0) &&& 1),
   Int.ofNat ((w >>> 1) &&& 1),
   Int.ofNat ((w >>> 2) &&& 1),
   Int.ofNat ((w >>> 3) &&& 1),
   Int.ofNat ((w >>> 4) &&& 1)⟩

/-- Parity bit `(x % 2).toNat` in `{0, 1}` for any `x : Int`. -/
def parityBit (x : Int) : Nat := (x % 2).toNat

/-- Reduce a `Poly5` element modulo 2 into a 5-bit `GF(2^5)` word in `0..31`. -/
def mod2Bits5 (x : Poly5) : Nat :=
  parityBit x.c0 + 2 * parityBit x.c1 + 4 * parityBit x.c2 +
    8 * parityBit x.c3 + 16 * parityBit x.c4

theorem parityBit_lt2 (x : Int) : parityBit x < 2 := by
  unfold parityBit
  have h1 : 0 ≤ x % 2 := Int.emod_nonneg x (by decide)
  have h2 : x % 2 < 2 := Int.emod_lt_of_pos x (by decide)
  omega

theorem ofBits5_mod2Bits5_cong (x : Poly5) : CongMod 2 x (ofBits5 (mod2Bits5 x)) := by
  have hb0 := parityBit_lt2 x.c0
  have hb1 := parityBit_lt2 x.c1
  have hb2 := parityBit_lt2 x.c2
  have hb3 := parityBit_lt2 x.c3
  have hb4 := parityBit_lt2 x.c4
  have hbit : ∀ (b0 b1 b2 b3 b4 : Nat),
      b0 < 2 → b1 < 2 → b2 < 2 → b3 < 2 → b4 < 2 →
      let w := b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4
      ((w >>> 0) &&& 1) = b0 ∧ ((w >>> 1) &&& 1) = b1 ∧
      ((w >>> 2) &&& 1) = b2 ∧ ((w >>> 3) &&& 1) = b3 ∧ ((w >>> 4) &&& 1) = b4 := by
    intro b0 b1 b2 b3 b4 h0 h1 h2 h3 h4
    rcases (show b0 = 0 ∨ b0 = 1 by omega) with rfl | rfl <;>
    rcases (show b1 = 0 ∨ b1 = 1 by omega) with rfl | rfl <;>
    rcases (show b2 = 0 ∨ b2 = 1 by omega) with rfl | rfl <;>
    rcases (show b3 = 0 ∨ b3 = 1 by omega) with rfl | rfl <;>
    rcases (show b4 = 0 ∨ b4 = 1 by omega) with rfl | rfl <;>
    decide
  have ⟨e0, e1, e2, e3, e4⟩ := hbit _ _ _ _ _ hb0 hb1 hb2 hb3 hb4
  have hp : ∀ z : Int, (2 : Int) ∣ (z - Int.ofNat (parityBit z)) := fun z => by
    unfold parityBit
    have htn : Int.ofNat (z % 2).toNat = z % 2 := Int.toNat_of_nonneg (Int.emod_nonneg z (by decide))
    exact ⟨z / 2, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Poly5.sub, ofBits5, mod2Bits5]
  · rw [e0]; exact hp x.c0
  · rw [e1]; exact hp x.c1
  · rw [e2]; exact hp x.c2
  · rw [e3]; exact hp x.c3
  · rw [e4]; exact hp x.c4

theorem mod2Bits5_lt32 (x : Poly5) : mod2Bits5 x < 32 := by
  have hb0 := parityBit_lt2 x.c0
  have hb1 := parityBit_lt2 x.c1
  have hb2 := parityBit_lt2 x.c2
  have hb3 := parityBit_lt2 x.c3
  have hb4 := parityBit_lt2 x.c4
  unfold mod2Bits5
  omega

/-- Kernel check: `GF(2)[Y] / (Y^5 + Y^2 + 1)` has no nonzero zero divisors (`Y^5 + Y^2 + 1` is
    irreducible over `GF(2)` and `GF(2^5)` is a 32-element field). -/
theorem gf32_irred_no_zero_divisors :
    ∀ a b : Nat, 0 < a → a < 32 → 0 < b → b < 32 → gf32Mul a b ≠ 0 := by
  have h : (List.range 32).all (fun a =>
      a == 0 || (List.range 32).all (fun b => b == 0 || gf32Mul a b != 0)) = true := by
    decide +kernel
  intro a b ha0 ha32 hb0 hb32
  have h1 := List.all_eq_true.mp h a (List.mem_range.mpr ha32)
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with h0 | hrest
  · omega
  · have h2 := List.all_eq_true.mp hrest b (List.mem_range.mpr hb32)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h2
    rcases h2 with h0 | hnz
    · omega
    · exact hnz

/-- Decidable check that `x ≡ y (mod 2)` in `Poly5`. -/
def congMod2Bool (x y : Poly5) : Bool :=
  (x.c0 - y.c0) % 2 == 0 &&
  (x.c1 - y.c1) % 2 == 0 &&
  (x.c2 - y.c2) % 2 == 0 &&
  (x.c3 - y.c3) % 2 == 0 &&
  (x.c4 - y.c4) % 2 == 0

theorem congMod2_of_bool {x y : Poly5} (h : congMod2Bool x y = true) : CongMod 2 x y := by
  simp only [congMod2Bool, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  refine ⟨Int.dvd_of_emod_eq_zero h0, Int.dvd_of_emod_eq_zero h1,
    Int.dvd_of_emod_eq_zero h2, Int.dvd_of_emod_eq_zero h3, Int.dvd_of_emod_eq_zero h4⟩

/-- Kernel check on all 31 nonzero `GF(2^5)` elements: `ofBits5 w * ofBits5 (gf32Inv w) ≡ 1 (mod 2)`. -/
theorem gf32_all_nonzero_inv_mod2 :
    ∀ w : Nat, 0 < w → w < 32 →
      CongMod 2 (Poly5.mul (ofBits5 w) (ofBits5 (gf32Inv w))) Poly5.one := by
  have h : (List.range 32).all (fun w =>
      w == 0 || congMod2Bool (Poly5.mul (ofBits5 w) (ofBits5 (gf32Inv w))) Poly5.one) = true := by
    decide +kernel
  intro w hw0 hw32
  have hw := List.all_eq_true.mp h w (List.mem_range.mpr hw32)
  simp only [Bool.or_eq_true, beq_iff_eq] at hw
  rcases hw with h0 | hok
  · omega
  · exact congMod2_of_bool hok

/-- Explicit 7-step Hensel inverse in `GR(2^128, 5)`. -/
def henselInv128 (a : Poly5) : Poly5 :=
  henselLift a (ofBits5 (gf32Inv (mod2Bits5 a))) 7

/-- **Every `Poly5` element nonzero mod 2 is an invertible unit in `GR(2^128, 5)`** with explicit
    7-step Hensel inverse `henselInv128 a`. -/
theorem gr128_unit_inv_128 (a : Poly5) (hnz : mod2Bits5 a ≠ 0) :
    CongMod (2 ^ 128 : Int) (Poly5.mul a (henselInv128 a)) Poly5.one := by
  have hw0 : 0 < mod2Bits5 a := Nat.pos_of_ne_zero hnz
  have hw32 : mod2Bits5 a < 32 := mod2Bits5_lt32 a
  have hinv2 := gf32_all_nonzero_inv_mod2 (mod2Bits5 a) hw0 hw32
  have ha2 := ofBits5_mod2Bits5_cong a
  have hmul2 : CongMod 2 (Poly5.mul a (ofBits5 (gf32Inv (mod2Bits5 a)))) Poly5.one :=
    congMod_trans (congMod_mul_right ha2 _) hinv2
  exact hensel_lift_128 a (ofBits5 (gf32Inv (mod2Bits5 a))) hmul2

theorem mod2Bits5_sub_ne_zero {a b : Poly5} (hne : mod2Bits5 a ≠ mod2Bits5 b) :
    mod2Bits5 (Poly5.sub a b) ≠ 0 := by
  intro hz
  have hsub := ofBits5_mod2Bits5_cong (Poly5.sub a b)
  rw [hz] at hsub
  -- ofBits5 0 = zero, so 2 ∣ (a.c_k - b.c_k) for every k => parityBit a.c_k = parityBit b.c_k.
  have hpar : ∀ x y : Int, (2 : Int) ∣ (x - y) → parityBit x = parityBit y := by
    intro x y ⟨q, hq⟩
    unfold parityBit
    omega
  obtain ⟨h0, h1, h2, h3, h4⟩ := hsub
  simp only [Poly5.sub, ofBits5] at h0 h1 h2 h3 h4
  have e0 := hpar a.c0 b.c0 (by simpa using h0)
  have e1 := hpar a.c1 b.c1 (by simpa using h1)
  have e2 := hpar a.c2 b.c2 (by simpa using h2)
  have e3 := hpar a.c3 b.c3 (by simpa using h3)
  have e4 := hpar a.c4 b.c4 (by simpa using h4)
  apply hne
  unfold mod2Bits5
  rw [e0, e1, e2, e3, e4]

/-- **All 31 Evaluation Points in `GR(2^128, 5)` Have Invertible Pairwise Differences**:
    For ANY 31 lifts `α : Nat → Poly5` with distinct nonzero mod-2 reductions (`mod2Bits5 (α i) = i + 1`,
    covering both canonical binary lifts and Teichmuller lifts), every `α i` and every pairwise
    difference `α i - α j` (`i ≠ j`) is a unit mod `2^128` with explicit 7-step Hensel inverse. -/
theorem gr128_all_31_points_pairwise_diffs_invertible (α : Nat → Poly5)
    (hα : ∀ i, i < 31 → mod2Bits5 (α i) = i + 1) :
    (∀ i, i < 31 → CongMod (2 ^ 128 : Int) (Poly5.mul (α i) (henselInv128 (α i))) Poly5.one) ∧
    (∀ i j, i < 31 → j < 31 → i ≠ j →
      CongMod (2 ^ 128 : Int)
        (Poly5.mul (Poly5.sub (α i) (α j)) (henselInv128 (Poly5.sub (α i) (α j)))) Poly5.one) := by
  constructor
  · intro i hi
    apply gr128_unit_inv_128
    rw [hα i hi]
    omega
  · intro i j hi hj hij
    apply gr128_unit_inv_128
    apply mod2Bits5_sub_ne_zero
    rw [hα i hi, hα j hj]
    omega

/-! ### Exact General `(t, N)` Shamir Lagrange Reconstruction over `GR(2^128, 5)` -/

/-- Evaluate a polynomial `coeffs : List Poly5` (`c_0 + c_1*Z + ...`) at `x` via Horner's rule. -/
def evalPoly5 : List Poly5 → Poly5 → Poly5
  | [], _ => Poly5.zero
  | c :: cs, x => Poly5.add c (Poly5.mul x (evalPoly5 cs x))

/-- Polynomial addition over `Poly5`. -/
def addPoly5 : List Poly5 → List Poly5 → List Poly5
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => Poly5.add a b :: addPoly5 as bs

/-- Polynomial scalar multiplication over `Poly5`. -/
def scalePoly5 (s : Poly5) : List Poly5 → List Poly5
  | [] => []
  | a :: as => Poly5.mul s a :: scalePoly5 s as

/-- Multiply polynomial `p(Z)` by linear factor `(Z - r)`. -/
def mulLinearPoly5 (r : Poly5) (p : List Poly5) : List Poly5 :=
  addPoly5 (Poly5.zero :: p) (scalePoly5 (Poly5.neg r) p)

theorem evalPoly5_add : ∀ (p q : List Poly5) (x : Poly5),
    evalPoly5 (addPoly5 p q) x = Poly5.add (evalPoly5 p x) (evalPoly5 q x)
  | [], q, x => by simp [addPoly5, evalPoly5, Poly5.zero_add]
  | a :: as, [], x => by simp [addPoly5, evalPoly5, Poly5.add_zero]
  | a :: as, b :: bs, x => by
      simp only [addPoly5, evalPoly5, evalPoly5_add as bs x, Poly5.left_distrib]
      cases a; cases b; cases Poly5.mul x (evalPoly5 as x); cases Poly5.mul x (evalPoly5 bs x)
      apply Poly5.ext <;> simp only [Poly5.add] <;> omega

theorem evalPoly5_scale (s : Poly5) : ∀ (p : List Poly5) (x : Poly5),
    evalPoly5 (scalePoly5 s p) x = Poly5.mul s (evalPoly5 p x)
  | [], x => by simp [scalePoly5, evalPoly5, Poly5.mul_zero]
  | a :: as, x => by
      simp only [scalePoly5, evalPoly5, evalPoly5_scale s as x, Poly5.left_distrib]
      rw [← Poly5.mul_assoc x s, Poly5.mul_comm x s, Poly5.mul_assoc s x]

theorem evalPoly5_mulLinear (r : Poly5) (p : List Poly5) (x : Poly5) :
    evalPoly5 (mulLinearPoly5 r p) x = Poly5.mul (Poly5.sub x r) (evalPoly5 p x) := by
  unfold mulLinearPoly5
  rw [evalPoly5_add, evalPoly5_scale]
  simp only [evalPoly5, Poly5.zero_add]
  rw [Poly5.sub_mul]
  cases Poly5.mul x (evalPoly5 p x)
  cases r; cases evalPoly5 p x
  apply Poly5.ext <;> simp only [Poly5.add, Poly5.sub, Poly5.mul, Poly5.neg] <;> grind

/-- Exact algebraic remainder theorem: `evalPoly5 p x - evalPoly5 p r = (x - r) * q(x)`
    for an explicit quotient polynomial `q` of length `< p.length`. -/
def divLinearPoly5 (r : Poly5) : List Poly5 → List Poly5
  | [] => []
  | _ :: [] => []
  | _ :: c :: cs =>
      let q := divLinearPoly5 r (c :: cs)
      Poly5.add c (Poly5.mul r (evalPoly5 cs r)) :: q

theorem divLinearPoly5_length (r : Poly5) : ∀ (p : List Poly5),
    (divLinearPoly5 r p).length ≤ p.length - 1
  | [] => by simp [divLinearPoly5]
  | [_] => by simp [divLinearPoly5]
  | _ :: c :: cs => by
      have ih := divLinearPoly5_length r (c :: cs)
      simp only [divLinearPoly5, List.length_cons] at ih ⊢
      omega

theorem evalPoly5_sub_eq_factor (r : Poly5) : ∀ (p : List Poly5) (x : Poly5),
    Poly5.sub (evalPoly5 p x) (evalPoly5 p r) =
      Poly5.mul (Poly5.sub x r) (evalPoly5 (divLinearPoly5 r p) x)
  | [], x => by simp [evalPoly5, divLinearPoly5, Poly5.sub_self, Poly5.mul_zero]
  | [a], x => by
      simp only [evalPoly5, divLinearPoly5, Poly5.mul_zero, Poly5.add_zero, Poly5.sub_self]
  | a :: c :: cs, x => by
      have ih := evalPoly5_sub_eq_factor r (c :: cs) x
      simp only [evalPoly5, divLinearPoly5] at ih ⊢
      -- Goal: (a + x * eval (c::cs) x) - (a + r * eval (c::cs) r)
      --     = (x - r) * ((c + r * eval cs r) + x * eval (divLinear r (c::cs)) x)
      -- Since (x - r) * eval (divLinear r (c::cs)) x = eval (c::cs) x - eval (c::cs) r by ih!
      have hmid :
          Poly5.mul (Poly5.sub x r)
            (Poly5.add (Poly5.add c (Poly5.mul r (evalPoly5 cs r)))
              (Poly5.mul x (evalPoly5 (divLinearPoly5 r (c :: cs)) x))) =
          Poly5.add
            (Poly5.mul (Poly5.sub x r) (Poly5.add c (Poly5.mul r (evalPoly5 cs r))))
            (Poly5.mul x (Poly5.mul (Poly5.sub x r) (evalPoly5 (divLinearPoly5 r (c :: cs)) x))) := by
        rw [Poly5.left_distrib]
        congr 1
        rw [← Poly5.mul_assoc (Poly5.sub x r) x, Poly5.mul_comm (Poly5.sub x r) x, Poly5.mul_assoc]
      rw [hmid, ← ih]
      generalize Poly5.add c (Poly5.mul x (evalPoly5 cs x)) = u
      generalize Poly5.add c (Poly5.mul r (evalPoly5 cs r)) = v
      rw [Poly5.sub_mul, Poly5.mul_sub]
      cases a; cases Poly5.mul x u; cases Poly5.mul x v; cases Poly5.mul r v
      apply Poly5.ext <;> simp only [Poly5.add, Poly5.sub] <;> omega

/-- Lagrange basis polynomial `L_j(Z) = ∏_{k ≠ j} (Z - α_k) * (α_j - α_k)^{-1}` over `GR(2^128, 5)`. -/
def lagrangeBasisPoly (pts : List Poly5) (pt : Poly5) : List Poly5 :=
  pts.foldl
    (fun acc q =>
      let inv := henselInv128 (Poly5.sub pt q)
      scalePoly5 inv (mulLinearPoly5 q acc))
    [Poly5.one]

theorem evalPoly5_lagrangeBasis_self (pt : Poly5) :
    ∀ (others : List Poly5) (init : List Poly5),
      (∀ q ∈ others, mod2Bits5 pt ≠ mod2Bits5 q) →
      CongMod (2 ^ 128 : Int)
        (evalPoly5 (others.foldl (fun acc q =>
          scalePoly5 (henselInv128 (Poly5.sub pt q)) (mulLinearPoly5 q acc)) init) pt)
        (evalPoly5 init pt)
  | [], init, _ => congMod_refl _ _
  | q :: qs, init, hne => by
      simp only [List.foldl_cons]
      have h1 := evalPoly5_lagrangeBasis_self pt qs
        (scalePoly5 (henselInv128 (Poly5.sub pt q)) (mulLinearPoly5 q init))
        (fun y hy => hne y (List.mem_cons_of_mem q hy))
      refine congMod_trans h1 ?_
      rw [evalPoly5_scale, evalPoly5_mulLinear, ← Poly5.mul_assoc, Poly5.mul_comm (henselInv128 _)]
      have hinv := gr128_unit_inv_128 (Poly5.sub pt q)
        (mod2Bits5_sub_ne_zero (hne q List.mem_cons_self))
      have hstep := congMod_mul_right hinv (evalPoly5 init pt)
      rwa [Poly5.one_mul] at hstep

theorem evalPoly5_lagrangeBasis_other (pt target : Poly5) :
    ∀ (others : List Poly5) (init : List Poly5),
      target ∈ others →
      evalPoly5 (others.foldl (fun acc q =>
        scalePoly5 (henselInv128 (Poly5.sub pt q)) (mulLinearPoly5 q acc)) init) target = Poly5.zero
  | [], _, hmem => absurd hmem List.not_mem_nil
  | q :: qs, init, hmem => by
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · -- At this step, `(target - target) = zero`, so `evalPoly5 = zero`, preserved by remaining folds.
        have hzero : ∀ (rest : List Poly5) (p : List Poly5),
            evalPoly5 p target = Poly5.zero →
            evalPoly5 (rest.foldl (fun acc q =>
              scalePoly5 (henselInv128 (Poly5.sub pt q)) (mulLinearPoly5 q acc)) p) target = Poly5.zero := by
          intro rest
          induction rest with
          | nil => intro p hp; exact hp
          | cons r rs ihr =>
              intro p hp
              simp only [List.foldl_cons]
              apply ihr
              rw [evalPoly5_scale, evalPoly5_mulLinear, hp, Poly5.mul_zero, Poly5.mul_zero]
        apply hzero
        rw [evalPoly5_scale, evalPoly5_mulLinear, Poly5.sub_self, Poly5.zero_mul, Poly5.mul_zero]
      · exact evalPoly5_lagrangeBasis_other pt target qs _ hrest

/-- Root-vanishing uniqueness over `GR(2^128, 5)`: any polynomial `Q(Z)` of length `≤ pts.length`
    that vanishes modulo `2^128` at `pts` (all pairwise distinct mod 2) evaluates to `0 (mod 2^128)`
    at EVERY `x : Poly5` (in particular `Q(0) ≡ 0 (mod 2^128)`). -/
theorem poly5_zero_of_roots_gr128 :
    ∀ (pts : List Poly5) (p : List Poly5),
      p.length ≤ pts.length →
      pts.Pairwise (fun a b => mod2Bits5 a ≠ mod2Bits5 b) →
      (∀ r ∈ pts, CongMod (2 ^ 128 : Int) (evalPoly5 p r) Poly5.zero) →
      ∀ x : Poly5, CongMod (2 ^ 128 : Int) (evalPoly5 p x) Poly5.zero
  | [], p, hlen, _, _, x => by
      simp only [List.length_nil] at hlen
      have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      exact congMod_refl _ _
  | r :: rs, p, hlen, hpw, hroots, x => by
      obtain ⟨hneq_r, hpw_rs⟩ := List.pairwise_cons.mp hpw
      have hr0 : CongMod (2 ^ 128 : Int) (evalPoly5 p r) Poly5.zero := hroots r List.mem_cons_self
      let q := divLinearPoly5 r p
      have hq_len : q.length ≤ rs.length := by
        have hdl := divLinearPoly5_length r p
        simp only [List.length_cons] at hlen
        dsimp only [q]
        omega
      have hq_roots : ∀ r' ∈ rs, CongMod (2 ^ 128 : Int) (evalPoly5 q r') Poly5.zero := by
        intro r' hr'
        have hr'0 := hroots r' (List.mem_cons_of_mem r hr')
        have hdiff : CongMod (2 ^ 128 : Int)
            (Poly5.sub (evalPoly5 p r') (evalPoly5 p r)) Poly5.zero := by
          have := congMod_sub hr'0 hr0
          rwa [Poly5.sub_self] at this
        rw [evalPoly5_sub_eq_factor r p r'] at hdiff
        have hinv := gr128_unit_inv_128 (Poly5.sub r' r)
          (mod2Bits5_sub_ne_zero (Ne.symm (hneq_r r' hr')))
        have hmul := congMod_mul_left (henselInv128 (Poly5.sub r' r)) hdiff
        rw [Poly5.mul_zero, ← Poly5.mul_assoc, Poly5.mul_comm (henselInv128 _)] at hmul
        have h1 := congMod_mul_right hinv (evalPoly5 q r')
        rw [Poly5.one_mul] at h1
        exact congMod_trans (congMod_symm h1) hmul
      have hqx := poly5_zero_of_roots_gr128 rs q hq_len hpw_rs hq_roots x
      have hfac := evalPoly5_sub_eq_factor r p x
      have hsub : CongMod (2 ^ 128 : Int) (Poly5.sub (evalPoly5 p x) (evalPoly5 p r)) Poly5.zero := by
        rw [hfac]
        have := congMod_mul_left (Poly5.sub x r) hqx
        rwa [Poly5.mul_zero] at this
      have hadd := congMod_add hsub hr0
      rw [Poly5.sub_add_cancel, Poly5.zero_add] at hadd
      exact hadd

/-- Lagrange weight `L_i(0)` for evaluation point `pts[i]` among `pts`. -/
def lagrangeWeightAtZero (pts : List Poly5) (idx : Nat) : Poly5 :=
  match pts[idx]? with
  | none => Poly5.zero
  | some pt =>
      let others := (pts.zipIdx).filterMap fun (q, j) => if j == idx then none else some q
      evalPoly5 (lagrangeBasisPoly others pt) Poly5.zero

/-- **General `(t, N)` Shamir Lagrange Reconstruction Theorem over `GR(2^128, 5)`**:
    For ANY secret polynomial `P(Z)` of degree `< t` (`P.length ≤ pts.length`) evaluated at `t`
    distinct-mod-2 points `pts`, the Lagrange-interpolated polynomial `L(Z)` agrees with `P(Z)`
    at `Z = 0` modulo `2^128` — exact recovery with ZERO `N!` scaling! -/
theorem shamir_gr128_reconstruct_exact (pts : List Poly5) (P : List Poly5)
    (hlen : P.length ≤ pts.length)
    (hpw : pts.Pairwise (fun a b => mod2Bits5 a ≠ mod2Bits5 b))
    (L : List Poly5) (hLlen : L.length ≤ pts.length)
    (hagree : ∀ r ∈ pts, CongMod (2 ^ 128 : Int) (evalPoly5 L r) (evalPoly5 P r)) :
    CongMod (2 ^ 128 : Int) (evalPoly5 L Poly5.zero) (evalPoly5 P Poly5.zero) := by
  -- Difference polynomial D(Z) = L(Z) - P(Z) has length ≤ pts.length and vanishes at all r ∈ pts.
  let negP := scalePoly5 (Poly5.neg Poly5.one) P
  let D := addPoly5 L negP
  have hD_eval : ∀ x, evalPoly5 D x = Poly5.sub (evalPoly5 L x) (evalPoly5 P x) := by
    intro x
    simp only [D, negP, evalPoly5_add, evalPoly5_scale]
    cases evalPoly5 L x; cases evalPoly5 P x
    apply Poly5.ext <;> simp only [Poly5.add, Poly5.sub, Poly5.mul, Poly5.neg, Poly5.one] <;> grind
  have hlen_add : ∀ (a b : List Poly5), (addPoly5 a b).length ≤ max a.length b.length := by
    intro a
    induction a with
    | nil => intro b; simp [addPoly5]
    | cons x xs ih =>
        intro b
        cases b with
        | nil => simp [addPoly5]
        | cons y ys =>
            simp only [addPoly5, List.length_cons]
            have := ih ys
            omega
  have hlen_scale : ∀ (s : Poly5) (a : List Poly5), (scalePoly5 s a).length = a.length := by
    intro s a
    induction a with
    | nil => rfl
    | cons x xs ih => simp [scalePoly5, ih]
  have hDlen : D.length ≤ pts.length := by
    have h1 := hlen_add L negP
    have h2 := hlen_scale (Poly5.neg Poly5.one) P
    dsimp only [D, negP] at h1 ⊢
    omega
  have hDroots : ∀ r ∈ pts, CongMod (2 ^ 128 : Int) (evalPoly5 D r) Poly5.zero := by
    intro r hr
    rw [hD_eval r]
    have h := hagree r hr
    unfold CongMod at h ⊢
    rwa [Poly5.sub_zero]
  have hD0 := poly5_zero_of_roots_gr128 pts D hDlen hpw hDroots Poly5.zero
  rw [hD_eval Poly5.zero] at hD0
  unfold CongMod at hD0 ⊢
  rwa [Poly5.sub_zero] at hD0

/-! ## 3. Monotone Step Curves, No-Spoofing, & Exact `RLWE mod 2^128` Rounding -/

/-- `Z_{2^k}` has no non-trivial idempotents: `2^k ∣ b*(b - 1)` implies `2^k ∣ b` or `2^k ∣ (b - 1)`. -/
theorem idempotent_mod_pow2 (k : Nat) (b : Int) (h : (2 ^ k : Int) ∣ b * (b - 1)) :
    ((2 ^ k : Int) ∣ b) ∨ ((2 ^ k : Int) ∣ (b - 1)) := by
  -- Either b is even (so b - 1 is odd, coprime to 2^k) or b is odd (coprime to 2^k).
  have hcop : ∀ (m : Nat) (u v : Int),
      u % 2 = 1 → (2 ^ m : Int) ∣ u * v → (2 ^ m : Int) ∣ v := by
    intro m
    induction m with
    | zero => intro u v _ _; exact ⟨v, by simp⟩
    | succ m ih =>
        intro u v hu ⟨q, hq⟩
        have h2v : (2 : Int) ∣ v := by
          have hpow : (2 ^ (m + 1) : Int) = 2 * (2 ^ m : Int) := by
            rw [Int.pow_succ, Int.mul_comm]
          rw [hpow, Int.mul_assoc] at hq
          have huv_even : (u * v) % 2 = 0 := by omega
          have hmul := Int.mul_emod u v 2
          rw [hu, Int.one_mul] at hmul
          have hv0 : v % 2 = 0 := by omega
          exact Int.dvd_of_emod_eq_zero hv0
        obtain ⟨v', rfl⟩ := h2v
        have hpow : (2 ^ (m + 1) : Int) = 2 * (2 ^ m : Int) := by
          rw [Int.pow_succ, Int.mul_comm]
        have hdiv : (2 ^ m : Int) ∣ u * v' := by
          refine ⟨q, ?_⟩
          have : 2 * (u * v') = 2 * ((2 ^ m : Int) * q) := by
            calc 2 * (u * v') = u * (2 * v') := by grind
              _ = (2 ^ (m + 1) : Int) * q := hq
              _ = 2 * ((2 ^ m : Int) * q) := by rw [hpow, Int.mul_assoc]
          omega
        obtain ⟨w, hw⟩ := ih u v' hu hdiv
        refine ⟨w, ?_⟩
        calc 2 * v' = 2 * ((2 ^ m : Int) * w) := by rw [hw]
          _ = (2 ^ (m + 1) : Int) * w := by rw [hpow, Int.mul_assoc]
  by_cases hb : b % 2 = 1
  · right
    exact hcop k b (b - 1) hb h
  · left
    have hb0 : b % 2 = 0 := by
      have h1 := Int.emod_nonneg b (by decide : (2 : Int) ≠ 0)
      have h2 := Int.emod_lt_of_pos b (by decide : (0 : Int) < 2)
      omega
    have hbm1 : (b - 1) % 2 = 1 := by omega
    rw [Int.mul_comm] at h
    exact hcop k (b - 1) b hbm1 h

/-- Finite sum `Σ_{i < m} f i` over `Nat`. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumNat f m + f m

theorem sumNat_mono {f g : Nat → Nat} :
    ∀ m, (∀ i, i < m → f i ≤ g i) → sumNat f m ≤ sumNat g m
  | 0, _ => Nat.le_refl 0
  | m + 1, h => by
      have ih := sumNat_mono m (fun i hi => h i (by omega))
      have hm := h m (by omega)
      simp only [sumNat]
      omega

theorem sumNat_le_mul {f : Nat → Nat} {cap : Nat} :
    ∀ m, (∀ i, i < m → f i ≤ cap) → sumNat f m ≤ m * cap
  | 0, _ => by simp [sumNat]
  | m + 1, h => by
      have ih := sumNat_le_mul m (fun i hi => h i (by omega))
      have hm := h m (by omega)
      simp only [sumNat, Nat.add_mul, Nat.one_mul]
      omega

/-- Bitwise monotonicity gate `(b0 &&& (1 ^^^ b1)) = 0` on boolean values `b0, b1 ∈ {0, 1}` is
    equivalent to `b0 ≤ b1`. -/
theorem bit_monotone_le {b0 b1 : Nat} (hb0 : b0 = 0 ∨ b0 = 1) (hb1 : b1 = 0 ∨ b1 = 1)
    (hgate : (b0 &&& (1 ^^^ b1)) = 0) : b0 ≤ b1 := by
  rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> simp_all

/-- **Monotone Boolean-Gated Step-Curve No-Spoofing Theorem (Sell / Non-Decreasing Curve)**:
    If each of `M` traders submits `v_i(k) = b_i(k) * amt_i` with `b_i(k) ∈ {0, 1}`,
    `(b_i(k) &&& (1 ^^^ b_i(k+1))) = 0`, `amt_i ≤ bal_i ≤ B_max`, and `M * B_max < 2^48`,
    then the aggregate curve `D(k) = Σ_{i < M} v_i(k)` is monotonically non-decreasing and
    strictly bounded inside `[0, M * B_max] ⊂ [0, 2^48)` (preventing negative-wrap spoofing). -/
theorem monotone_step_curve_no_spoof (M B B_max : Nat)
    (b : Nat → Nat → Nat) (amt bal : Nat → Nat) (v : Nat → Nat → Nat)
    (hbool : ∀ i, i < M → ∀ k, k < B → b i k = 0 ∨ b i k = 1)
    (hmono : ∀ i, i < M → ∀ k, k + 1 < B → (b i k &&& (1 ^^^ b i (k + 1))) = 0)
    (hgate : ∀ i, i < M → ∀ k, k < B → v i k = b i k * amt i)
    (hbal : ∀ i, i < M → amt i ≤ bal i ∧ bal i ≤ B_max)
    (hcap : M * B_max < 2 ^ 48) :
    (∀ k, k + 1 < B → sumNat (fun i => v i k) M ≤ sumNat (fun i => v i (k + 1)) M) ∧
    (∀ k, k < B → sumNat (fun i => v i k) M ≤ M * B_max ∧ sumNat (fun i => v i k) M < 2 ^ 48) := by
  constructor
  · intro k hk
    apply sumNat_mono
    intro i hi
    rw [hgate i hi k (by omega), hgate i hi (k + 1) hk]
    have hle : b i k ≤ b i (k + 1) :=
      bit_monotone_le (hbool i hi k (by omega)) (hbool i hi (k + 1) hk) (hmono i hi k hk)
    exact Nat.mul_le_mul_right (amt i) hle
  · intro k hk
    have hle : sumNat (fun i => v i k) M ≤ M * B_max := by
      apply sumNat_le_mul
      intro i hi
      rw [hgate i hi k hk]
      have ⟨h1, h2⟩ := hbal i hi
      rcases hbool i hi k hk with hb0 | hb1
      · rw [hb0, Nat.zero_mul]; omega
      · rw [hb1, Nat.one_mul]; omega
    exact ⟨hle, Nat.lt_of_le_of_lt hle hcap⟩

/-- Symmetric non-increasing buy-curve theorem (`b_i(k+1) ≤ b_i(k)`). -/
theorem monotone_buy_curve_no_spoof (M B B_max : Nat)
    (b : Nat → Nat → Nat) (amt bal : Nat → Nat) (v : Nat → Nat → Nat)
    (hbool : ∀ i, i < M → ∀ k, k < B → b i k = 0 ∨ b i k = 1)
    (hmono : ∀ i, i < M → ∀ k, k + 1 < B → (b i (k + 1) &&& (1 ^^^ b i k)) = 0)
    (hgate : ∀ i, i < M → ∀ k, k < B → v i k = b i k * amt i)
    (hbal : ∀ i, i < M → amt i ≤ bal i ∧ bal i ≤ B_max)
    (hcap : M * B_max < 2 ^ 48) :
    (∀ k, k + 1 < B → sumNat (fun i => v i (k + 1)) M ≤ sumNat (fun i => v i k) M) ∧
    (∀ k, k < B → sumNat (fun i => v i k) M ≤ M * B_max ∧ sumNat (fun i => v i k) M < 2 ^ 48) := by
  constructor
  · intro k hk
    apply sumNat_mono
    intro i hi
    rw [hgate i hi (k + 1) hk, hgate i hi k (by omega)]
    have hle : b i (k + 1) ≤ b i k :=
      bit_monotone_le (hbool i hi (k + 1) hk) (hbool i hi k (by omega)) (hmono i hi k hk)
    exact Nat.mul_le_mul_right (amt i) hle
  · intro k hk
    have hle : sumNat (fun i => v i k) M ≤ M * B_max := by
      apply sumNat_le_mul
      intro i hi
      rw [hgate i hi k hk]
      have ⟨h1, h2⟩ := hbal i hi
      rcases hbool i hi k hk with hb0 | hb1
      · rw [hb0, Nat.zero_mul]; omega
      · rw [hb1, Nat.one_mul]; omega
    exact ⟨hle, Nat.lt_of_le_of_lt hle hcap⟩

/-- **Exact `RLWE mod 2^128` Rounding Recovery (`Delta = 2^80`)**:
    For any unsigned 48-bit aggregate message `m < 2^48` and ANY total noise `e ∈ [-2^79, 2^79)`,
    nearest-multiple rounding `((2^80 * m + e + 2^79) % 2^128) / 2^80` recovers `m` exactly. -/
theorem rlwe128_round_decode_exact (m : Nat) (e : Int)
    (hm : m < 2 ^ 48) (hlo : -(2 ^ 79 : Int) ≤ e) (hhi : e < (2 ^ 79 : Int)) :
    (((2 ^ 80 : Int) * (m : Int) + e + (2 ^ 79 : Int)) % (2 ^ 128 : Int)) / (2 ^ 80 : Int) =
      (m : Int) := by
  have hDelta : (2 ^ 80 : Int) = 2 * (2 ^ 79 : Int) := by
    rw [show (80 : Nat) = 79 + 1 from rfl, Int.pow_succ, Int.mul_comm]
  have hQ : (2 ^ 128 : Int) = (2 ^ 80 : Int) * (2 ^ 48 : Int) := by
    rw [← Int.pow_add]
  have hrem_lo : 0 ≤ e + (2 ^ 79 : Int) := by omega
  have hrem_hi : e + (2 ^ 79 : Int) < (2 ^ 80 : Int) := by omega
  have hval_lo : 0 ≤ (2 ^ 80 : Int) * (m : Int) + e + (2 ^ 79 : Int) := by
    have : 0 ≤ (2 ^ 80 : Int) * (m : Int) := Int.mul_nonneg (by decide) (Int.natCast_nonneg m)
    omega
  have hval_hi : (2 ^ 80 : Int) * (m : Int) + e + (2 ^ 79 : Int) < (2 ^ 128 : Int) := by
    have hm1 : (m : Int) + 1 ≤ (2 ^ 48 : Int) := by omega
    have hmul : (2 ^ 80 : Int) * ((m : Int) + 1) ≤ (2 ^ 80 : Int) * (2 ^ 48 : Int) :=
      Int.mul_le_mul_of_nonneg_left hm1 (by decide)
    rw [Int.mul_add, Int.mul_one, ← hQ] at hmul
    omega
  rw [Int.emod_eq_of_lt hval_lo hval_hi]
  have hrewrite :
      (2 ^ 80 : Int) * (m : Int) + e + (2 ^ 79 : Int) =
        (e + (2 ^ 79 : Int)) + (2 ^ 80 : Int) * (m : Int) := by omega
  rw [hrewrite, Int.add_mul_ediv_left _ _ (by decide : (2 ^ 80 : Int) ≠ 0),
    Int.ediv_eq_zero_of_lt hrem_lo hrem_hi, Int.zero_add]


/-! ## 4. Sqrt-Free Integer Fenchel `@farkas_cert` Soundness -/

/-- Constant-product AMM pool with reserves `(R1, R2)` and fee `γ = n_fee / d_fee ∈ (0, 1]`. -/
structure AmmPool where
  R1 : Nat
  R2 : Nat
  n_fee : Nat
  d_fee : Nat
  hR1 : 0 < R1
  hR2 : 0 < R2
  hn : 0 < n_fee
  hnd : n_fee ≤ d_fee

/-- Strictly positive integer dual prices `(ν1, ν2)`. -/
structure DualPrices where
  nu1 : Nat
  nu2 : Nat
  h1 : 0 < nu1
  h2 : 0 < nu2

/-- Certified arbitrage direction for an AMM pool in `@farkas_cert`. -/
inductive PoolCertDir where
  | dir12
  | dir21
  | deadzone
  deriving DecidableEq, Repr

/-- Pure integer sqrt-free per-pool verification predicate in `@farkas_cert`. -/
def poolCertOk (pool : AmmPool) (nu : DualPrices) (dir : PoolCertDir) (s : Nat) : Prop :=
  match dir with
  | .dir12 =>
      pool.n_fee * s * s ≤ pool.d_fee * nu.nu1 * nu.nu2 * pool.R1 * pool.R2
  | .dir21 =>
      pool.n_fee * s * s ≤ pool.d_fee * nu.nu1 * nu.nu2 * pool.R1 * pool.R2
  | .deadzone =>
      pool.n_fee * nu.nu2 * pool.R2 ≤ pool.d_fee * nu.nu1 * pool.R1 ∧
      pool.n_fee * nu.nu1 * pool.R1 ≤ pool.d_fee * nu.nu2 * pool.R2

/-- Cleared-denominator integer numerator of `arb_hat_i(ν, s)` over denominator `pool.n_fee`. -/
def arbHatNum (pool : AmmPool) (nu : DualPrices) (dir : PoolCertDir) (s : Nat) : Int :=
  match dir with
  | .dir12 =>
      (pool.n_fee * nu.nu2 * pool.R2 + pool.d_fee * nu.nu1 * pool.R1 : Int) -
        2 * (pool.n_fee : Int) * (s : Int)
  | .dir21 =>
      (pool.n_fee * nu.nu1 * pool.R1 + pool.d_fee * nu.nu2 * pool.R2 : Int) -
        2 * (pool.n_fee : Int) * (s : Int)
  | .deadzone => 0

/-- **Sqrt-Floor Comparison Lemma**:
    For ANY non-negative rational/scaled square root `r = r_num / r_den` (`r_den > 0`) satisfying
    `n_fee * r^2 = d_fee * ν1 * ν2 * R1 * R2` (i.e., `n_fee * r_num^2 = d_fee * ν1 * ν2 * R1 * R2 * r_den^2`),
    the sqrt-free integer check `n_fee * s^2 ≤ d_fee * ν1 * ν2 * R1 * R2` implies `s ≤ r`, and hence
    the integer dual objective `arbHatNum` upper-bounds the exact irrational dual `ν2 R2 + (d/n) ν1 R1 - 2r`. -/
theorem farkas_sqrt_floor_upper_bounds_exact_root
    (pool : AmmPool) (nu : DualPrices) (s r_num r_den : Nat)
    (_hden : 0 < r_den)
    (hroot : pool.n_fee * r_num * r_num = pool.d_fee * nu.nu1 * nu.nu2 * pool.R1 * pool.R2 * r_den * r_den)
    (hwit : pool.n_fee * s * s ≤ pool.d_fee * nu.nu1 * nu.nu2 * pool.R1 * pool.R2) :
    s * r_den ≤ r_num ∧
    (pool.n_fee * nu.nu2 * pool.R2 + pool.d_fee * nu.nu1 * pool.R1 : Int) * (r_den : Int) -
      2 * (pool.n_fee : Int) * (r_num : Int) ≤
    arbHatNum pool nu .dir12 s * (r_den : Int) := by
  have hsq : pool.n_fee * (s * r_den) * (s * r_den) ≤ pool.n_fee * r_num * r_num := by
    rw [hroot]
    have h1 : (pool.n_fee * s * s) * (r_den * r_den) ≤
        (pool.d_fee * nu.nu1 * nu.nu2 * pool.R1 * pool.R2) * (r_den * r_den) :=
      Nat.mul_le_mul_right (r_den * r_den) hwit
    have hl : pool.n_fee * (s * r_den) * (s * r_den) = (pool.n_fee * s * s) * (r_den * r_den) := by
      grind
    have hr : pool.d_fee * nu.nu1 * nu.nu2 * pool.R1 * pool.R2 * r_den * r_den =
        (pool.d_fee * nu.nu1 * nu.nu2 * pool.R1 * pool.R2) * (r_den * r_den) := by
      grind
    rw [hl, hr]
    exact h1
  have hsq' : (s * r_den) * (s * r_den) ≤ r_num * r_num := by
    have h1 : pool.n_fee * ((s * r_den) * (s * r_den)) ≤ pool.n_fee * (r_num * r_num) := by
      simpa [Nat.mul_assoc] using hsq
    exact Nat.le_of_mul_le_mul_left h1 pool.hn
  have hsle : s * r_den ≤ r_num := by
    by_cases h : s * r_den ≤ r_num
    · exact h
    · have hlt : r_num < s * r_den := by omega
      have : r_num * r_num < (s * r_den) * (s * r_den) := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      omega
  refine ⟨hsle, ?_⟩
  unfold arbHatNum
  have hmul : (2 * (pool.n_fee : Int)) * ((s * r_den : Nat) : Int) ≤
      (2 * (pool.n_fee : Int)) * (r_num : Int) :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hsle) (by omega)
  simp only [Int.natCast_mul] at hmul ⊢
  grind

/-- **Direct Completing-the-Square Pool Upper Bound (Direction 1 → 2, ZERO `Real`, ZERO `sqrt`)**:
    For ANY rational feasible trade `δ1 = d1_num / q ≥ 0`, `λ2 = l2_num / q ∈ [0, R2]` (`q > 0`)
    satisfying the constant-product invariant `(d_fee * R1 * q + n_fee * d1_num) * (R2 * q - l2_num) ≥ d_fee * R1 * R2 * q^2`,
    the sqrt-free witness `n_fee * s^2 ≤ d_fee * ν1 * ν2 * R1 * R2` certifies
    `ν2 * λ2 - ν1 * δ1 ≤ arbHatNum / n_fee`. -/
theorem farkas_pool_upper_bounds_trade_dir12
    (pool : AmmPool) (nu : DualPrices) (s : Nat)
    (q d1_num l2_num : Nat) (_hq : 0 < q) (hl2 : l2_num ≤ pool.R2 * q)
    (hinv : (pool.d_fee * pool.R1 * q + pool.n_fee * d1_num) * (pool.R2 * q - l2_num) ≥
      pool.d_fee * pool.R1 * pool.R2 * q * q)
    (hwit : poolCertOk pool nu .dir12 s) :
    (pool.n_fee : Int) * ((nu.nu2 : Int) * (l2_num : Int) - (nu.nu1 : Int) * (d1_num : Int)) ≤
      arbHatNum pool nu .dir12 s * (q : Int) := by
  let x : Int := (pool.d_fee * pool.R1 * q + pool.n_fee * d1_num : Nat)
  let y : Int := (pool.R2 * q - l2_num : Nat)
  let lhs : Int := (pool.n_fee : Int) * (nu.nu2 : Int) * y + (nu.nu1 : Int) * x
  let rhs : Int := 2 * (pool.n_fee : Int) * (s : Int) * (q : Int)
  have hx_nn : 0 ≤ x := Int.natCast_nonneg _
  have hy_nn : 0 ≤ y := Int.natCast_nonneg _
  have hlhs_nn : 0 ≤ lhs := by
    have h1 : 0 ≤ (pool.n_fee : Int) * (nu.nu2 : Int) * y :=
      Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) hy_nn
    have h2 : 0 ≤ (nu.nu1 : Int) * x := Int.mul_nonneg (Int.natCast_nonneg _) hx_nn
    omega
  have hrhs_nn : 0 ≤ rhs := by
    exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
      (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
  have hsq_nn : ∀ t : Int, 0 ≤ t * t := fun t =>
    match Int.le_total 0 t with
    | .inl h => Int.mul_nonneg h h
    | .inr h => Int.mul_nonneg_of_nonpos_of_nonpos h h
  have hxy : ((pool.d_fee * pool.R1 * pool.R2 * q * q : Nat) : Int) ≤ x * y := by
    have h := Int.ofNat_le.mpr hinv
    simpa only [x, y, Int.natCast_mul] using h
  have hwit_z : ((pool.n_fee * s * s : Nat) : Int) ≤
      ((pool.d_fee * nu.nu1 * nu.nu2 * pool.R1 * pool.R2 : Nat) : Int) :=
    Int.ofNat_le.mpr hwit
  -- Key completing-the-square identity:
  -- lhs^2 - rhs^2 = (n*nu2*y - nu1*x)^2 + 4*n*nu1*nu2*(x*y - d*R1*R2*q^2)
  --                 + 4*n*q^2*(d*nu1*nu2*R1*R2 - n*s^2) >= 0.
  have hdiff_sq :
      lhs * lhs - rhs * rhs =
        ((pool.n_fee : Int) * (nu.nu2 : Int) * y - (nu.nu1 : Int) * x) *
          ((pool.n_fee : Int) * (nu.nu2 : Int) * y - (nu.nu1 : Int) * x) +
        4 * (pool.n_fee : Int) * (nu.nu1 : Int) * (nu.nu2 : Int) *
          (x * y - ((pool.d_fee * pool.R1 * pool.R2 * q * q : Nat) : Int)) +
        4 * (pool.n_fee : Int) * ((q : Int) * (q : Int)) *
          (((pool.d_fee * nu.nu1 * nu.nu2 * pool.R1 * pool.R2 : Nat) : Int) -
            ((pool.n_fee * s * s : Nat) : Int)) := by
    simp only [lhs, rhs, Int.natCast_mul]
    grind
  have ht1 : 0 ≤ ((pool.n_fee : Int) * (nu.nu2 : Int) * y - (nu.nu1 : Int) * x) *
      ((pool.n_fee : Int) * (nu.nu2 : Int) * y - (nu.nu1 : Int) * x) :=
    hsq_nn _
  have ht2 : 0 ≤ 4 * (pool.n_fee : Int) * (nu.nu1 : Int) * (nu.nu2 : Int) *
      (x * y - ((pool.d_fee * pool.R1 * pool.R2 * q * q : Nat) : Int)) := by
    apply Int.mul_nonneg
    · exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
        (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
    · omega
  have ht3 : 0 ≤ 4 * (pool.n_fee : Int) * ((q : Int) * (q : Int)) *
      (((pool.d_fee * nu.nu1 * nu.nu2 * pool.R1 * pool.R2 : Nat) : Int) -
        ((pool.n_fee * s * s : Nat) : Int)) := by
    apply Int.mul_nonneg
    · exact Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
        (hsq_nn _)
    · omega
  have hsq_le : rhs * rhs ≤ lhs * lhs := by omega
  have hle : rhs ≤ lhs := by
    cases Int.le_total rhs lhs with
    | inl h => exact h
    | inr hge =>
        cases Int.lt_or_eq_of_le hge with
        | inr heq => omega
        | inl h1 =>
            have ha : lhs * lhs ≤ lhs * rhs := Int.mul_le_mul_of_nonneg_left (by omega) hlhs_nn
            have hb : lhs * rhs < rhs * rhs := Int.mul_lt_mul_of_pos_right h1 (by omega)
            omega
  -- Translate `2 * n * s * q ≤ n * nu2 * (R2*q - l2) + nu1 * (d*R1*q + n*d1)` directly to goal!
  have hy_eq : y = (pool.R2 : Int) * (q : Int) - (l2_num : Int) := by
    simp only [y]
    omega
  have hx_eq : x = (pool.d_fee : Int) * (pool.R1 : Int) * (q : Int) + (pool.n_fee : Int) * (d1_num : Int) := by
    simp only [x, Int.natCast_add, Int.natCast_mul]
  unfold arbHatNum
  simp only [lhs, rhs] at hle
  rw [hy_eq, hx_eq] at hle
  grind

/-- **Direct Completing-the-Square Pool Upper Bound (Direction 2 → 1, ZERO `Real`, ZERO `sqrt`)**. -/
theorem farkas_pool_upper_bounds_trade_dir21
    (pool : AmmPool) (nu : DualPrices) (s : Nat)
    (q d2_num l1_num : Nat) (hq : 0 < q) (hl1 : l1_num ≤ pool.R1 * q)
    (hinv : (pool.d_fee * pool.R2 * q + pool.n_fee * d2_num) * (pool.R1 * q - l1_num) ≥
      pool.d_fee * pool.R1 * pool.R2 * q * q)
    (hwit : poolCertOk pool nu .dir21 s) :
    (pool.n_fee : Int) * ((nu.nu1 : Int) * (l1_num : Int) - (nu.nu2 : Int) * (d2_num : Int)) ≤
      arbHatNum pool nu .dir21 s * (q : Int) := by
  let poolSwap : AmmPool := ⟨pool.R2, pool.R1, pool.n_fee, pool.d_fee, pool.hR2, pool.hR1, pool.hn, pool.hnd⟩
  let nuSwap : DualPrices := ⟨nu.nu2, nu.nu1, nu.h2, nu.h1⟩
  have hinvSwap : (poolSwap.d_fee * poolSwap.R1 * q + poolSwap.n_fee * d2_num) * (poolSwap.R2 * q - l1_num) ≥
      poolSwap.d_fee * poolSwap.R1 * poolSwap.R2 * q * q := by
    simp only [poolSwap]
    have : pool.d_fee * pool.R2 * pool.R1 * q * q = pool.d_fee * pool.R1 * pool.R2 * q * q := by grind
    omega
  have hwitSwap : poolCertOk poolSwap nuSwap .dir12 s := by
    simp only [poolCertOk, poolSwap, nuSwap] at hwit ⊢
    have : pool.d_fee * nu.nu2 * nu.nu1 * pool.R2 * pool.R1 =
        pool.d_fee * nu.nu1 * nu.nu2 * pool.R1 * pool.R2 := by grind
    omega
  have hres := farkas_pool_upper_bounds_trade_dir12 poolSwap nuSwap s q d2_num l1_num hq hl1 hinvSwap hwitSwap
  simpa [poolSwap, nuSwap, arbHatNum] using hres

/-- **Fee-Deadzone Soundness**: Under the deadzone inequalities, EVERY feasible trade in EITHER
    direction has non-positive arbitrage profit (`≤ 0`). -/
theorem farkas_pool_deadzone_sound
    (pool : AmmPool) (nu : DualPrices) (hdead : poolCertOk pool nu .deadzone 0) :
    (∀ (q d1_num l2_num : Nat), 0 < q → l2_num ≤ pool.R2 * q →
      (pool.d_fee * pool.R1 * q + pool.n_fee * d1_num) * (pool.R2 * q - l2_num) ≥
        pool.d_fee * pool.R1 * pool.R2 * q * q →
      (pool.n_fee : Int) * ((nu.nu2 : Int) * (l2_num : Int) - (nu.nu1 : Int) * (d1_num : Int)) ≤ 0) ∧
    (∀ (q d2_num l1_num : Nat), 0 < q → l1_num ≤ pool.R1 * q →
      (pool.d_fee * pool.R2 * q + pool.n_fee * d2_num) * (pool.R1 * q - l1_num) ≥
        pool.d_fee * pool.R1 * pool.R2 * q * q →
      (pool.n_fee : Int) * ((nu.nu1 : Int) * (l1_num : Int) - (nu.nu2 : Int) * (d2_num : Int)) ≤ 0) := by
  obtain ⟨hd12, hd21⟩ := hdead
  -- Helper proving direction 1->2 under `n * nu2 * R2 ≤ d * nu1 * R1`.
  have hdir : ∀ (R1 R2 n d nu1 nu2 q d1 l2 : Nat),
      0 < R1 → 0 < d → 0 < q → l2 ≤ R2 * q →
      n * nu2 * R2 ≤ d * nu1 * R1 →
      (d * R1 * q + n * d1) * (R2 * q - l2) ≥ d * R1 * R2 * q * q →
      (n : Int) * ((nu2 : Int) * (l2 : Int) - (nu1 : Int) * (d1 : Int)) ≤ 0 := by
    intro R1 R2 n d nu1 nu2 q d1 l2 hR1 hd hq hl2 hband hinv
    let x : Int := (d * R1 * q + n * d1 : Nat)
    have hx_pos : 0 < x := by
      have h1 : 0 < d * R1 * q := Nat.mul_pos (Nat.mul_pos hd hR1) hq
      simp only [x]
      omega
    -- Show x * (n * (nu2 * l2 - nu1 * d1)) ≤ 0.
    -- Step 1: x * (R2 * q - l2) ≥ d * R1 * R2 * q^2  =>  x * l2 ≤ R2 * q * (x - d * R1 * q) = R2 * q * (n * d1).
    have hxl2 : x * (l2 : Int) ≤ (R2 : Int) * (q : Int) * ((n : Int) * (d1 : Int)) := by
      have hinv_z : ((d * R1 * R2 * q * q : Nat) : Int) ≤ x * ((R2 * q - l2 : Nat) : Int) := by
        simpa only [x, Int.natCast_mul] using Int.ofNat_le.mpr hinv
      have hsub : ((R2 * q - l2 : Nat) : Int) = (R2 : Int) * (q : Int) - (l2 : Int) := by omega
      rw [hsub] at hinv_z
      simp only [x, Int.natCast_add, Int.natCast_mul] at hinv_z ⊢
      grind
    -- Step 2: n * nu2 * R2 ≤ d * nu1 * R1  =>  n * nu2 * R2 * q ≤ nu1 * d * R1 * q ≤ nu1 * x.
    have hband_z : (n : Int) * (nu2 : Int) * (R2 : Int) * (q : Int) ≤ (nu1 : Int) * x := by
      have hb : ((n * nu2 * R2 : Nat) : Int) ≤ ((d * nu1 * R1 : Nat) : Int) := Int.ofNat_le.mpr hband
      have hbq : ((n * nu2 * R2 : Nat) : Int) * (q : Int) ≤ ((d * nu1 * R1 : Nat) : Int) * (q : Int) :=
        Int.mul_le_mul_of_nonneg_right hb (Int.natCast_nonneg q)
      have hnd1 : 0 ≤ (nu1 : Int) * ((n : Int) * (d1 : Int)) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      simp only [x, Int.natCast_add, Int.natCast_mul] at hbq ⊢
      grind
    -- Combine: x * (n * nu2 * l2) = n * nu2 * (x * l2) ≤ (n * nu2 * R2 * q) * (n * d1) ≤ (nu1 * x) * (n * d1).
    have hprod : x * ((n : Int) * ((nu2 : Int) * (l2 : Int) - (nu1 : Int) * (d1 : Int))) ≤ 0 := by
      have h1 : (n : Int) * (nu2 : Int) * (x * (l2 : Int)) ≤
          (n : Int) * (nu2 : Int) * ((R2 : Int) * (q : Int) * ((n : Int) * (d1 : Int))) :=
        Int.mul_le_mul_of_nonneg_left hxl2
          (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      have h2 : ((n : Int) * (nu2 : Int) * (R2 : Int) * (q : Int)) * ((n : Int) * (d1 : Int)) ≤
          ((nu1 : Int) * x) * ((n : Int) * (d1 : Int)) :=
        Int.mul_le_mul_of_nonneg_right hband_z
          (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      grind
    cases Int.le_total ((n : Int) * ((nu2 : Int) * (l2 : Int) - (nu1 : Int) * (d1 : Int))) 0 with
    | inl h => exact h
    | inr hge =>
        cases Int.lt_or_eq_of_le hge with
        | inr heq => omega
        | inl hgt =>
            have : 0 < x * ((n : Int) * ((nu2 : Int) * (l2 : Int) - (nu1 : Int) * (d1 : Int))) :=
              Int.mul_pos hx_pos hgt
            omega
  constructor
  · intro q d1 l2 hq hl2 hinv
    exact hdir pool.R1 pool.R2 pool.n_fee pool.d_fee nu.nu1 nu.nu2 q d1 l2
      pool.hR1 (Nat.lt_of_lt_of_le pool.hn pool.hnd) hq hl2 hd12 hinv
  · intro q d2 l1 hq hl1 hinv
    have hinv' : (pool.d_fee * pool.R2 * q + pool.n_fee * d2) * (pool.R1 * q - l1) ≥
        pool.d_fee * pool.R2 * pool.R1 * q * q := by
      have : pool.d_fee * pool.R2 * pool.R1 * q * q = pool.d_fee * pool.R1 * pool.R2 * q * q := by grind
      omega
    exact hdir pool.R2 pool.R1 pool.n_fee pool.d_fee nu.nu2 nu.nu1 q d2 l1
      pool.hR2 (Nat.lt_of_lt_of_le pool.hn pool.hnd) hq hl1 hd21 hinv'

/-- Unified feasible integer trade `(delta1, delta2)` on an `AmmPool`. -/
def PoolTradeFeasible (pool : AmmPool) (delta1 delta2 : Int) : Prop :=
  (delta1 = 0 ∧ delta2 = 0) ∨
  (∃ d1 l2 : Nat, delta1 = -(d1 : Int) ∧ delta2 = (l2 : Int) ∧ l2 ≤ pool.R2 ∧
    (pool.d_fee * pool.R1 + pool.n_fee * d1) * (pool.R2 - l2) ≥ pool.d_fee * pool.R1 * pool.R2) ∨
  (∃ l1 d2 : Nat, delta1 = (l1 : Int) ∧ delta2 = -(d2 : Int) ∧ l1 ≤ pool.R1 ∧
    (pool.d_fee * pool.R2 + pool.n_fee * d2) * (pool.R1 - l1) ≥ pool.d_fee * pool.R1 * pool.R2)

/-- For ANY valid per-pool `@farkas_cert` witness `(dir, s)` and ANY feasible integer trade
    `(delta1, delta2)` on `pool`, `n_fee * (nu1 * delta1 + nu2 * delta2) ≤ arbHatNum pool nu dir s`. -/
theorem farkas_pool_unified_bound (pool : AmmPool) (nu : DualPrices)
    (dir : PoolCertDir) (s : Nat) (delta1 delta2 : Int)
    (hcert : poolCertOk pool nu dir s)
    (hfeas : PoolTradeFeasible pool delta1 delta2) :
    (pool.n_fee : Int) * ((nu.nu1 : Int) * delta1 + (nu.nu2 : Int) * delta2) ≤
      arbHatNum pool nu dir s := by
  -- Note: For dir12, a reverse trade (dir21) could in principle happen only if active;
  -- check both directions under dir12/dir21:
  -- Actually, in dir12, if someone trades in reverse (tendering d2, receiving l1):
  -- we prove `arbHatNum >= 0` AND show the symmetric completing-the-square works directly
  -- because for `delta1 = l1, delta2 = -d2`, `n_fee * (nu1*l1 - nu2*d2) <= n*nu2*R2 + d*nu1*R1 - 2*n*s`
  -- WAIT: for reverse trade, we have `n*nu1*R1 + d*nu2*R2 - 2*n*s` vs `n*nu2*R2 + d*nu1*R1 - 2*n*s`!
  -- Notice `n <= d` and in `dir12` we have `n*nu2*R2 > d*nu1*R1` => `d*nu2*R2 >= n*nu2*R2 > d*nu1*R1 >= n*nu1*R1`
  -- Wait: if `n*nu2*R2 > d*nu1*R1`, then `n*nu1*R1 <= d*nu1*R1 < n*nu2*R2 <= d*nu2*R2`, so the REVERSE
  -- direction is STRICTLY IN THE DEADZONE (`n*nu1*R1 <= d*nu2*R2`), hence reverse trade profit <= 0 <= arbHatNum!
  have harb_nn : ∀ (dir' : PoolCertDir), poolCertOk pool nu dir' s → 0 ≤ arbHatNum pool nu dir' s := by
    intro dir' hc'
    cases dir' with
    | deadzone => simp [arbHatNum]
    | dir12 =>
        have h0 := farkas_pool_upper_bounds_trade_dir12 pool nu s 1 0 0 (by decide) (by omega)
          (by simp) hc'
        simpa using h0
    | dir21 =>
        have h0 := farkas_pool_upper_bounds_trade_dir21 pool nu s 1 0 0 (by decide) (by omega)
          (by simp; grind) hc'
        simpa using h0
  have hdead_one : ∀ (R1 R2 n d nu1 nu2 d1 l2 : Nat),
      0 < R1 → 0 < d → l2 ≤ R2 →
      n * nu2 * R2 ≤ d * nu1 * R1 →
      (d * R1 + n * d1) * (R2 - l2) ≥ d * R1 * R2 →
      (n : Int) * ((nu2 : Int) * (l2 : Int) - (nu1 : Int) * (d1 : Int)) ≤ 0 := by
    intro R1 R2 n d nu1 nu2 d1 l2 hR1 hd hl2 hband hinv
    let x : Int := (d * R1 + n * d1 : Nat)
    have hx_pos : 0 < x := by
      have : 0 < d * R1 := Nat.mul_pos hd hR1
      simp only [x]; omega
    have hxl2 : x * (l2 : Int) ≤ (R2 : Int) * ((n : Int) * (d1 : Int)) := by
      have hinv_z : ((d * R1 * R2 : Nat) : Int) ≤ x * ((R2 - l2 : Nat) : Int) := by
        simpa only [x, Int.natCast_mul] using Int.ofNat_le.mpr hinv
      have hsub : ((R2 - l2 : Nat) : Int) = (R2 : Int) - (l2 : Int) := by omega
      rw [hsub] at hinv_z
      simp only [x, Int.natCast_add, Int.natCast_mul] at hinv_z ⊢
      grind
    have hband_z : (n : Int) * (nu2 : Int) * (R2 : Int) ≤ (nu1 : Int) * x := by
      have hb : ((n * nu2 * R2 : Nat) : Int) ≤ ((d * nu1 * R1 : Nat) : Int) := Int.ofNat_le.mpr hband
      have hnd1 : 0 ≤ (nu1 : Int) * ((n : Int) * (d1 : Int)) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      simp only [x, Int.natCast_add, Int.natCast_mul] at hb ⊢; grind
    have hprod : x * ((n : Int) * ((nu2 : Int) * (l2 : Int) - (nu1 : Int) * (d1 : Int))) ≤ 0 := by
      have h1 : (n : Int) * (nu2 : Int) * (x * (l2 : Int)) ≤
          (n : Int) * (nu2 : Int) * ((R2 : Int) * ((n : Int) * (d1 : Int))) :=
        Int.mul_le_mul_of_nonneg_left hxl2
          (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      have h2 : ((n : Int) * (nu2 : Int) * (R2 : Int)) * ((n : Int) * (d1 : Int)) ≤
          ((nu1 : Int) * x) * ((n : Int) * (d1 : Int)) :=
        Int.mul_le_mul_of_nonneg_right hband_z
          (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      grind
    cases Int.le_total ((n : Int) * ((nu2 : Int) * (l2 : Int) - (nu1 : Int) * (d1 : Int))) 0 with
    | inl h => exact h
    | inr hge =>
        cases Int.lt_or_eq_of_le hge with
        | inr heq => omega
        | inl hgt =>
            have : 0 < x * ((n : Int) * ((nu2 : Int) * (l2 : Int) - (nu1 : Int) * (d1 : Int))) :=
              Int.mul_pos hx_pos hgt
            omega
  rcases hfeas with ⟨rfl, rfl⟩ | ⟨d1, l2, rfl, rfl, hl2, hinv⟩ | ⟨l1, d2, rfl, rfl, hl1, hinv⟩
  · simpa using harb_nn dir hcert
  · -- Trade is in Direction 1 -> 2: delta1 = -d1, delta2 = +l2.
    cases dir with
    | dir12 =>
        have h := farkas_pool_upper_bounds_trade_dir12 pool nu s 1 d1 l2 (by decide) (by omega)
          (by simpa [Nat.mul_one] using hinv) hcert
        have heq : (nu.nu1 : Int) * -(d1 : Int) + (nu.nu2 : Int) * (l2 : Int) =
            (nu.nu2 : Int) * (l2 : Int) - (nu.nu1 : Int) * (d1 : Int) := by grind
        rw [heq]; simpa using h
    | deadzone =>
        have h := (farkas_pool_deadzone_sound pool nu hcert).1 1 d1 l2 (by decide) (by omega)
          (by simpa [Nat.mul_one] using hinv)
        have heq : (nu.nu1 : Int) * -(d1 : Int) + (nu.nu2 : Int) * (l2 : Int) =
            (nu.nu2 : Int) * (l2 : Int) - (nu.nu1 : Int) * (d1 : Int) := by grind
        rw [heq]; simpa [arbHatNum] using h
    | dir21 =>
        -- Either `n * nu2 * R2 ≤ d * nu1 * R1` (deadzone for dir 1->2 => profit ≤ 0 ≤ arbHatNum),
        -- or `n * nu2 * R2 > d * nu1 * R1` => `n*nu2*R2 + d*nu1*R1 ≤ n*nu1*R1 + d*nu2*R2`!
        -- Wait: `n*nu2*R2 + d*nu1*R1 - (n*nu1*R1 + d*nu2*R2) = (d - n)*(nu1*R1 - nu2*R2)`!
        -- If `nu2*R2 ≥ nu1*R1`, then `(d - n)*(nu1*R1 - nu2*R2) ≤ 0`, so `arbHat(dir12) ≤ arbHat(dir21)`!
        -- If `nu2*R2 < nu1*R1`, then since `n ≤ d`, `n*nu2*R2 < n*nu1*R1 ≤ d*nu1*R1`, so deadzone!
        by_cases hband : pool.n_fee * nu.nu2 * pool.R2 ≤ pool.d_fee * nu.nu1 * pool.R1
        · have hle0 := hdead_one pool.R1 pool.R2 pool.n_fee pool.d_fee nu.nu1 nu.nu2 d1 l2
            pool.hR1 (Nat.lt_of_lt_of_le pool.hn pool.hnd) hl2 hband hinv
          have hnn := harb_nn .dir21 hcert
          have heq : (nu.nu1 : Int) * -(d1 : Int) + (nu.nu2 : Int) * (l2 : Int) =
              (nu.nu2 : Int) * (l2 : Int) - (nu.nu1 : Int) * (d1 : Int) := by grind
          rw [heq]; omega
        · have h12 := farkas_pool_upper_bounds_trade_dir12 pool nu s 1 d1 l2 (by decide) (by omega)
            (by simpa [Nat.mul_one] using hinv) hcert
          have hcmp : nu.nu1 * pool.R1 ≤ nu.nu2 * pool.R2 := by
            by_cases h : nu.nu1 * pool.R1 ≤ nu.nu2 * pool.R2
            · exact h
            · have h2 : pool.n_fee * (nu.nu2 * pool.R2) ≤ pool.d_fee * (nu.nu1 * pool.R1) :=
                Nat.mul_le_mul pool.hnd (by omega)
              have : pool.n_fee * nu.nu2 * pool.R2 ≤ pool.d_fee * nu.nu1 * pool.R1 := by
                simpa [Nat.mul_assoc] using h2
              exact absurd this hband
          have hgap : arbHatNum pool nu .dir12 s ≤ arbHatNum pool nu .dir21 s := by
            unfold arbHatNum
            have hdn : (0 : Int) ≤ (pool.d_fee : Int) - (pool.n_fee : Int) := by
              have := pool.hnd; omega
            have hr : (0 : Int) ≤ (nu.nu2 : Int) * (pool.R2 : Int) - (nu.nu1 : Int) * (pool.R1 : Int) := by
              have h := Int.ofNat_le.mpr hcmp
              simp only [Int.natCast_mul] at h; omega
            have hprod := Int.mul_nonneg hdn hr
            grind
          have heq : (nu.nu1 : Int) * -(d1 : Int) + (nu.nu2 : Int) * (l2 : Int) =
              (nu.nu2 : Int) * (l2 : Int) - (nu.nu1 : Int) * (d1 : Int) := by grind
          rw [heq]
          have h12' : (pool.n_fee : Int) * ((nu.nu2 : Int) * (l2 : Int) - (nu.nu1 : Int) * (d1 : Int)) ≤
              arbHatNum pool nu .dir12 s := by simpa using h12
          omega
  · -- Trade is in Direction 2 -> 1: delta1 = +l1, delta2 = -d2.
    cases dir with
    | dir21 =>
        have h := farkas_pool_upper_bounds_trade_dir21 pool nu s 1 d2 l1 (by decide) (by omega)
          (by simpa [Nat.mul_one] using hinv) hcert
        have heq : (nu.nu1 : Int) * (l1 : Int) + (nu.nu2 : Int) * -(d2 : Int) =
            (nu.nu1 : Int) * (l1 : Int) - (nu.nu2 : Int) * (d2 : Int) := by grind
        rw [heq]; simpa using h
    | deadzone =>
        have h := (farkas_pool_deadzone_sound pool nu hcert).2 1 d2 l1 (by decide) (by omega)
          (by simpa [Nat.mul_one] using hinv)
        have heq : (nu.nu1 : Int) * (l1 : Int) + (nu.nu2 : Int) * -(d2 : Int) =
            (nu.nu1 : Int) * (l1 : Int) - (nu.nu2 : Int) * (d2 : Int) := by grind
        rw [heq]; simpa [arbHatNum] using h
    | dir12 =>
        by_cases hband : pool.n_fee * nu.nu1 * pool.R1 ≤ pool.d_fee * nu.nu2 * pool.R2
        · have hinv' : (pool.d_fee * pool.R2 + pool.n_fee * d2) * (pool.R1 - l1) ≥
              pool.d_fee * pool.R2 * pool.R1 := by
            have : pool.d_fee * pool.R2 * pool.R1 = pool.d_fee * pool.R1 * pool.R2 := by grind
            omega
          have hle0 := hdead_one pool.R2 pool.R1 pool.n_fee pool.d_fee nu.nu2 nu.nu1 d2 l1
            pool.hR2 (Nat.lt_of_lt_of_le pool.hn pool.hnd) hl1 hband hinv'
          have hnn := harb_nn .dir12 hcert
          have heq : (nu.nu1 : Int) * (l1 : Int) + (nu.nu2 : Int) * -(d2 : Int) =
              (nu.nu1 : Int) * (l1 : Int) - (nu.nu2 : Int) * (d2 : Int) := by grind
          rw [heq]; omega
        · have h21 := farkas_pool_upper_bounds_trade_dir21 pool nu s 1 d2 l1 (by decide) (by omega)
            (by simpa [Nat.mul_one] using hinv) hcert
          have hcmp : nu.nu2 * pool.R2 ≤ nu.nu1 * pool.R1 := by
            by_cases h : nu.nu2 * pool.R2 ≤ nu.nu1 * pool.R1
            · exact h
            · have h2 : pool.n_fee * (nu.nu1 * pool.R1) ≤ pool.d_fee * (nu.nu2 * pool.R2) :=
                Nat.mul_le_mul pool.hnd (by omega)
              have : pool.n_fee * nu.nu1 * pool.R1 ≤ pool.d_fee * nu.nu2 * pool.R2 := by
                simpa [Nat.mul_assoc] using h2
              exact absurd this hband
          have hgap : arbHatNum pool nu .dir21 s ≤ arbHatNum pool nu .dir12 s := by
            unfold arbHatNum
            have hdn : (0 : Int) ≤ (pool.d_fee : Int) - (pool.n_fee : Int) := by
              have := pool.hnd; omega
            have hr : (0 : Int) ≤ (nu.nu1 : Int) * (pool.R1 : Int) - (nu.nu2 : Int) * (pool.R2 : Int) := by
              have h := Int.ofNat_le.mpr hcmp
              simp only [Int.natCast_mul] at h; omega
            have hprod := Int.mul_nonneg hdn hr
            grind
          have heq : (nu.nu1 : Int) * (l1 : Int) + (nu.nu2 : Int) * -(d2 : Int) =
              (nu.nu1 : Int) * (l1 : Int) - (nu.nu2 : Int) * (d2 : Int) := by grind
          rw [heq]
          have h21' : (pool.n_fee : Int) * ((nu.nu1 : Int) * (l1 : Int) - (nu.nu2 : Int) * (d2 : Int)) ≤
              arbHatNum pool nu .dir21 s := by simpa using h21
          omega

/-! ### Multi-Pool + Limit-Order-Book Global Weak Duality & Gap Certificate Soundness -/

/-- Integer sum `Σ_{i < m} f i`. -/
def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => sumInt f m + f m

theorem sumInt_add (f g : Nat → Int) : ∀ m, sumInt (fun i => f i + g i) m = sumInt f m + sumInt g m
  | 0 => rfl
  | m + 1 => by simp only [sumInt, sumInt_add f g m]; omega

theorem sumInt_sub (f g : Nat → Int) : ∀ m, sumInt (fun i => f i - g i) m = sumInt f m - sumInt g m
  | 0 => rfl
  | m + 1 => by simp only [sumInt, sumInt_sub f g m]; omega

theorem sumInt_mul_left (c : Int) (f : Nat → Int) : ∀ m, sumInt (fun i => c * f i) m = c * sumInt f m
  | 0 => by simp [sumInt]
  | m + 1 => by simp only [sumInt, sumInt_mul_left c f m, Int.mul_add]

theorem sumInt_le {f g : Nat → Int} : ∀ m, (∀ i, i < m → f i ≤ g i) → sumInt f m ≤ sumInt g m
  | 0, _ => Int.le_refl 0
  | m + 1, h => by
      have ih := sumInt_le m (fun i hi => h i (by omega))
      have hm := h m (by omega)
      simp only [sumInt]; omega

/-- Positive part `max(x, 0)` on `Int`. -/
def posPart (x : Int) : Int := if 0 ≤ x then x else 0

theorem linear_box_le_posPart (c : Int) (x cap : Nat) (hx : x ≤ cap) :
    c * (x : Int) ≤ posPart c * (cap : Int) := by
  unfold posPart
  split
  · have hxc : (x : Int) ≤ (cap : Int) := Int.ofNat_le.mpr hx
    exact Int.mul_le_mul_of_nonneg_left hxc (by assumption)
  · have hle0 : c * (x : Int) ≤ 0 := by
      have hx0 : 0 ≤ (x : Int) := Int.natCast_nonneg x
      have hc0 : c ≤ 0 := by omega
      exact Int.mul_nonpos_of_nonpos_of_nonneg hc0 hx0
    simpa using hle0

/-- Scaled limit-book Fenchel conjugate `U_bar_book(nu1)`. -/
def bookDual (B : Nat) (prices buyCap sellCap : Nat → Nat) (nu1 : Nat) : Int :=
  sumInt (fun k => posPart ((prices k : Int) - (nu1 : Int)) * (buyCap k : Int)) B +
  sumInt (fun k => posPart ((nu1 : Int) - (prices k : Int)) * (sellCap k : Int)) B

/-- Primal batch utility `U(xBuy, xSell, delta2)` in `nu2`-scaled quote units. -/
def primalUtility (B P : Nat) (prices : Nat → Nat) (nu2 : Nat)
    (xBuy xSell : Nat → Nat) (delta2 : Nat → Int) : Int :=
  sumInt (fun k => (prices k : Int) * (xBuy k : Int) - (prices k : Int) * (xSell k : Int)) B +
  sumInt (fun i => (nu2 : Int) * delta2 i) P

/-- Scaled integer dual objective `D_lcm * g_hat(nu, s)` across limit book + `P` AMM pools. -/
def dualUpperScaled (B P D_lcm : Nat) (prices buyCap sellCap : Nat → Nat)
    (pools : Nat → AmmPool) (nu : DualPrices) (dirs : Nat → PoolCertDir) (s : Nat → Nat) : Int :=
  (D_lcm : Int) * bookDual B prices buyCap sellCap nu.nu1 +
  sumInt (fun i => ((D_lcm / (pools i).n_fee : Nat) : Int) * arbHatNum (pools i) nu (dirs i) (s i)) P

/-- **Global Sqrt-Free Integer Fenchel `@farkas_cert` Weak Duality & Gap Soundness**:
    Given `P` AMM pools, a `B`-tick limit order book, positive dual prices `nu`, a common
    denominator `D_lcm > 0` divisible by every `pool_i.n_fee`, and per-pool integer floor witnesses
    `s_i` satisfying `poolCertOk`:
    1. **Global Weak Duality**: EVERY feasible network allocation `(xBuy, xSell, delta1, delta2)`
       satisfies `D_lcm * U(xBuy, xSell, delta2) ≤ dualUpperScaled`.
    2. **Global `ε`-Optimality**: If a primal allocation with utility `U_star` passes the integer
       gap check `dualUpperScaled - D_lcm * U_star ≤ D_lcm * eps`, then EVERY feasible competitor
       allocation satisfies `U(competitor) - U_star ≤ eps`! -/
theorem farkas_cert_global_gap_sound
    (B P D_lcm : Nat) (hD : 0 < D_lcm)
    (prices buyCap sellCap : Nat → Nat)
    (pools : Nat → AmmPool) (nu : DualPrices)
    (dirs : Nat → PoolCertDir) (s : Nat → Nat)
    (hdvd : ∀ i, i < P → (pools i).n_fee ∣ D_lcm)
    (hcert : ∀ i, i < P → poolCertOk (pools i) nu (dirs i) (s i))
    (xBuy xSell : Nat → Nat) (delta1 delta2 : Nat → Int)
    (hbuy : ∀ k, k < B → xBuy k ≤ buyCap k)
    (hsell : ∀ k, k < B → xSell k ≤ sellCap k)
    (hfeas : ∀ i, i < P → PoolTradeFeasible (pools i) (delta1 i) (delta2 i))
    (hcons : sumInt (fun k => (xBuy k : Int) - (xSell k : Int)) B = sumInt delta1 P) :
    (D_lcm : Int) * primalUtility B P prices nu.nu2 xBuy xSell delta2 ≤
      dualUpperScaled B P D_lcm prices buyCap sellCap pools nu dirs s ∧
    (∀ (U_star : Int) (eps : Nat),
      dualUpperScaled B P D_lcm prices buyCap sellCap pools nu dirs s - (D_lcm : Int) * U_star ≤
        (D_lcm : Int) * (eps : Int) →
      primalUtility B P prices nu.nu2 xBuy xSell delta2 - U_star ≤ (eps : Int)) := by
  -- 1. Limit book Lagrangian bound:
  --    Σ (p_k * xBuy_k - p_k * xSell_k) - nu1 * Σ (xBuy_k - xSell_k)
  --    = Σ (p_k - nu1) * xBuy_k + Σ (nu1 - p_k) * xSell_k ≤ bookDual.
  have hbook :
      sumInt (fun k => (prices k : Int) * (xBuy k : Int) - (prices k : Int) * (xSell k : Int)) B -
        (nu.nu1 : Int) * sumInt (fun k => (xBuy k : Int) - (xSell k : Int)) B ≤
      bookDual B prices buyCap sellCap nu.nu1 := by
    rw [← sumInt_mul_left (nu.nu1 : Int), ← sumInt_sub]
    have hsplit :
        sumInt (fun k =>
          ((prices k : Int) * (xBuy k : Int) - (prices k : Int) * (xSell k : Int)) -
            (nu.nu1 : Int) * ((xBuy k : Int) - (xSell k : Int))) B =
        sumInt (fun k => ((prices k : Int) - (nu.nu1 : Int)) * (xBuy k : Int)) B +
        sumInt (fun k => ((nu.nu1 : Int) - (prices k : Int)) * (xSell k : Int)) B := by
      rw [← sumInt_add]
      have hcongr : ∀ (f g : Nat → Int) (m : Nat), (∀ k, k < m → f k = g k) → sumInt f m = sumInt g m := by
        intro f g m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
            intro h
            simp only [sumInt, ih (fun k hk => h k (by omega)), h m (by omega)]
      apply hcongr
      intro k _
      grind
    rw [hsplit]
    unfold bookDual
    have hb1 := sumInt_le B (fun k hk =>
      linear_box_le_posPart ((prices k : Int) - (nu.nu1 : Int)) (xBuy k) (buyCap k) (hbuy k hk))
    have hb2 := sumInt_le B (fun k hk =>
      linear_box_le_posPart ((nu.nu1 : Int) - (prices k : Int)) (xSell k) (sellCap k) (hsell k hk))
    omega
  -- 2. Pool Lagrangian bound scaled by D_lcm:
  --    D_lcm * (nu1 * delta1_i + nu2 * delta2_i) = (D_lcm / n_i) * (n_i * (nu1 * delta1_i + nu2 * delta2_i))
  --    ≤ (D_lcm / n_i) * arbHatNum_i.
  have hpools :
      (D_lcm : Int) * sumInt (fun i => (nu.nu1 : Int) * delta1 i + (nu.nu2 : Int) * delta2 i) P ≤
      sumInt (fun i => ((D_lcm / (pools i).n_fee : Nat) : Int) * arbHatNum (pools i) nu (dirs i) (s i)) P := by
    rw [← sumInt_mul_left (D_lcm : Int)]
    apply sumInt_le
    intro i hi
    have hbound := farkas_pool_unified_bound (pools i) nu (dirs i) (s i) (delta1 i) (delta2 i)
      (hcert i hi) (hfeas i hi)
    have hmul_eq : (D_lcm : Int) = ((D_lcm / (pools i).n_fee : Nat) : Int) * ((pools i).n_fee : Int) := by
      have hdiv := Nat.div_mul_cancel (hdvd i hi)
      rw [← Int.natCast_mul, hdiv]
    rw [hmul_eq, Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_left hbound (Int.natCast_nonneg _)
  -- 3. Combine book + pools using Asset-1 conservation `hcons`!
  have hweak :
      (D_lcm : Int) * primalUtility B P prices nu.nu2 xBuy xSell delta2 ≤
        dualUpperScaled B P D_lcm prices buyCap sellCap pools nu dirs s := by
    have hD_nn : (0 : Int) ≤ (D_lcm : Int) := Int.natCast_nonneg D_lcm
    have hbook_D := Int.mul_le_mul_of_nonneg_left hbook hD_nn
    have hsum_pools :
        sumInt (fun i => (nu.nu1 : Int) * delta1 i + (nu.nu2 : Int) * delta2 i) P =
          (nu.nu1 : Int) * sumInt delta1 P + sumInt (fun i => (nu.nu2 : Int) * delta2 i) P := by
      rw [sumInt_add, sumInt_mul_left]
    rw [hsum_pools] at hpools
    unfold primalUtility dualUpperScaled
    rw [hcons] at hbook_D
    grind
  refine ⟨hweak, ?_⟩
  intro U_star eps hgap
  have hD_pos : (0 : Int) < (D_lcm : Int) := by omega
  have hmul : (D_lcm : Int) * (primalUtility B P prices nu.nu2 xBuy xSell delta2 - U_star) ≤
      (D_lcm : Int) * (eps : Int) := by
    rw [Int.mul_sub]
    omega
  cases Int.le_total (primalUtility B P prices nu.nu2 xBuy xSell delta2 - U_star) (eps : Int) with
  | inl h => exact h
  | inr hge =>
      cases Int.lt_or_eq_of_le hge with
      | inr heq => omega
      | inl hlt =>
          have : (D_lcm : Int) * (eps : Int) <
              (D_lcm : Int) * (primalUtility B P prices nu.nu2 xBuy xSell delta2 - U_star) :=
            Int.mul_lt_mul_of_pos_left hlt hD_pos
          omega

/-! ## 5. Verified, Batch-Bound Threshold Decryption and Per-Order Complementary Slackness -/

/-! ### 5.1 Exact power-of-two numerals (kernel-evaluated) -/

theorem pow2_42 : (2 : Int) ^ 42 = 4398046511104 := by decide +kernel
theorem pow2_48 : (2 : Int) ^ 48 = 281474976710656 := by decide +kernel
theorem pow2_59 : (2 : Int) ^ 59 = 576460752303423488 := by decide +kernel
theorem pow2_61 : (2 : Int) ^ 61 = 2305843009213693952 := by decide +kernel
theorem pow2_62 : (2 : Int) ^ 62 = 4611686018427387904 := by decide +kernel
theorem pow2_66 : (2 : Int) ^ 66 = 73786976294838206464 := by decide +kernel
theorem pow2_73 : (2 : Int) ^ 73 = 9444732965739290427392 := by decide +kernel
theorem pow2_80 : (2 : Int) ^ 80 = 1208925819614629174706176 := by decide +kernel
theorem pow2_128 : (2 : Int) ^ 128 = 340282366920938463463374607431768211456 := by decide +kernel

theorem sumInt_congr {f g : Nat → Int} : ∀ m, (∀ k, k < m → f k = g k) → sumInt f m = sumInt g m
  | 0, _ => rfl
  | m + 1, h => by
      simp only [sumInt]
      rw [sumInt_congr m (fun k hk => h k (by omega)), h m (by omega)]

/-- `|Σ_{j<t} e_j| ≤ t * B` whenever every `|e_j| ≤ B`. -/
theorem sumInt_bounded (e : Nat → Int) (B : Int) :
    ∀ t, (∀ j, j < t → -B ≤ e j ∧ e j ≤ B) →
      -((t : Int) * B) ≤ sumInt e t ∧ sumInt e t ≤ (t : Int) * B
  | 0, _ => by simp only [sumInt]; omega
  | t + 1, h => by
      have ih := sumInt_bounded e B t (fun j hj => h j (by omega))
      have ht := h t (by omega)
      have hc : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
      simp only [sumInt]
      rw [hc, Int.add_mul, Int.one_mul]
      omega

/-! ### 5.2 Why decryption of caller-chosen ciphertexts is banned (zero-divisor oracle) -/

/-- **Zero-divisor query leak**: a raw partial decryption of the chosen ciphertext `c1 = 2^62`
    returns `d = 2^62 * s_tilde + e`. With smudging `|e| < 2^61` (the deployed bound is
    `|e| < 6 * 2^56 < 2^59`), rounding at `2^62` reveals `s_tilde mod 2^66` EXACTLY. `2^62` is a
    zero divisor of `Z_{2^128}`; over a prime modulus no such query exists. This is why
    decryption only accepts an `AdmittedBatch` whose `c1` is a sum of proof-verified orders plus a
    transcript-derived re-randomizer. -/
theorem raw_partial_decrypt_zero_divisor_query_leaks (s e : Int)
    (hlo : -(2 ^ 61 : Int) ≤ e) (hhi : e < (2 ^ 61 : Int)) :
    (((2 ^ 62 : Int) * s + e + 2 ^ 61) % (2 ^ 128 : Int)) / (2 ^ 62 : Int) =
      s % (2 ^ 66 : Int) := by
  simp only [pow2_61, pow2_62, pow2_66, pow2_128] at hlo hhi ⊢
  omega

/-- **Two raw queries recover a custodian's converted share**: the replies to `c1 = 2^62` and
    `c1 = 1` (each smudged by `|e| < 2^59`) determine `s_tilde in [0, 2^128)` uniquely. -/
theorem raw_partial_decrypt_two_queries_recover_share (s s' e1 e1' e2 e2' : Int)
    (hs : 0 ≤ s ∧ s < (2 ^ 128 : Int)) (hs' : 0 ≤ s' ∧ s' < (2 ^ 128 : Int))
    (he1 : -(2 ^ 59 : Int) ≤ e1 ∧ e1 < (2 ^ 59 : Int))
    (he1' : -(2 ^ 59 : Int) ≤ e1' ∧ e1' < (2 ^ 59 : Int))
    (he2 : -(2 ^ 59 : Int) ≤ e2 ∧ e2 < (2 ^ 59 : Int))
    (he2' : -(2 ^ 59 : Int) ≤ e2' ∧ e2' < (2 ^ 59 : Int))
    (hq1 : ((2 ^ 62 : Int) * s + e1) % (2 ^ 128 : Int) =
      ((2 ^ 62 : Int) * s' + e1') % (2 ^ 128 : Int))
    (hq2 : (s + e2) % (2 ^ 128 : Int) = (s' + e2') % (2 ^ 128 : Int)) :
    s = s' := by
  simp only [pow2_59, pow2_62, pow2_128] at hs hs' he1 he1' he2 he2' hq1 hq2
  omega

/-! ### 5.3 Projection range proofs detect a shifted partial decryption -/

/-- `y + T`, reduced into `[0, 2^128)`, lands in the proof window `[0, W)`. -/
def InWindow (T W y : Int) : Prop :=
  (y + T) % (2 ^ 128 : Int) < W

/-- The centered representative of `x mod 2^128` has magnitude at least `W`. -/
def CenteredAtLeast (W x : Int) : Prop :=
  W ≤ x % (2 ^ 128 : Int) ∧ x % (2 ^ 128 : Int) ≤ (2 ^ 128 : Int) - W

/-- Two window members differ by less than `W` mod `2^128`, so they cannot differ by a value of
    centered magnitude `≥ W`. -/
theorem window_pair_excludes_large_difference (a x T W : Int) (hW : 0 < W)
    (hlarge : CenteredAtLeast W x) : ¬ (InWindow T W a ∧ InWindow T W (a + x)) := by
  unfold InWindow CenteredAtLeast at *
  simp only [pow2_128] at *
  omega

/-- Binary projection `<r, e> = Σ_{k<n, r_k} e_k`. -/
def proj (r : Nat → Bool) (e : Nat → Int) (n : Nat) : Int :=
  sumInt (fun k => if r k then e k else 0) n

theorem proj_toggle (e : Nat → Int) (i : Nat) (r r' : Nat → Bool)
    (hagree : ∀ k, k ≠ i → r' k = r k) (hri : r i = false) (hri' : r' i = true) :
    ∀ n, i < n → proj r' e n = proj r e n + e i
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
      unfold proj
      simp only [sumInt]
      by_cases hin : i < n
      · have ih := proj_toggle e i r r' hagree hri hri' n hin
        unfold proj at ih
        rw [ih, hagree n (by omega)]
        omega
      · have hi : i = n := by omega
        rw [← hi]
        have hc : sumInt (fun k => if r' k then e k else 0) i =
            sumInt (fun k => if r k then e k else 0) i :=
          sumInt_congr i (fun k hk => by rw [hagree k (by omega)])
        rw [hc, hri, hri']
        simp

/-- **Per-row detection**: if coordinate `i` of the claimed error vector has centered magnitude
    `≥ W`, then for EVERY pair of projection rows that differ only in bit `i`, at most one row
    accepts. The rows partition into such pairs, so each independent row accepts with
    probability `≤ 1/2`, and `k` rows with probability `≤ 2^-k`. -/
theorem projection_row_pair_detects_large_coordinate (e : Nat → Int) (n i : Nat) (hi : i < n)
    (r r' : Nat → Bool) (hagree : ∀ k, k ≠ i → r' k = r k) (hri : r i = false)
    (hri' : r' i = true) (T W : Int) (hW : 0 < W) (hlarge : CenteredAtLeast W (e i)) :
    ¬ (InWindow T W (proj r e n) ∧ InWindow T W (proj r' e n)) := by
  rw [proj_toggle e i r r' hagree hri hri' n hi]
  exact window_pair_excludes_large_difference (proj r e n) (e i) T W hW hlarge

/-- A `2^80 * δ` shift of any coefficient (`δ ≢ 0 mod 2^48`, i.e. a nonzero change of the
    decoded 48-bit message) on top of an error `|e| < 2^73` has centered magnitude `≥ 2^73`. -/
theorem shift_coordinate_is_large (e δ : Int)
    (he : -(2 ^ 73 : Int) < e ∧ e < (2 ^ 73 : Int)) (hδ : δ % (2 ^ 48 : Int) ≠ 0) :
    CenteredAtLeast (2 ^ 73) (e + (2 ^ 80 : Int) * δ) := by
  unfold CenteredAtLeast
  simp only [pow2_48, pow2_73, pow2_80, pow2_128] at *
  omega

/-- **Verifiable partial decryption: shift-detection soundness.** A custodian publishing
    `d_j' = d_j + 2^80 * δ * X^i` has claimed error `e_j' = e_j + 2^80 * δ * X^i`. For every pair
    of projection rows differing only at coordinate `i`, at most one accepts the `2^73` window, so
    each of the 130 independent rows rejects with probability `≥ 1/2`. -/
theorem verifiable_partial_shift_detection_sound (e : Nat → Int) (n i : Nat) (hi : i < n)
    (δ : Int) (he : -(2 ^ 73 : Int) < e i ∧ e i < (2 ^ 73 : Int)) (hδ : δ % (2 ^ 48 : Int) ≠ 0)
    (r r' : Nat → Bool) (hagree : ∀ k, k ≠ i → r' k = r k) (hri : r i = false)
    (hri' : r' i = true) (T : Int) :
    ¬ (InWindow T (2 ^ 73) (proj r (fun k => if k = i then e k + 2 ^ 80 * δ else e k) n) ∧
       InWindow T (2 ^ 73) (proj r' (fun k => if k = i then e k + 2 ^ 80 * δ else e k) n)) := by
  have hl : CenteredAtLeast (2 ^ 73) ((fun k => if k = i then e k + 2 ^ 80 * δ else e k) i) := by
    show CenteredAtLeast (2 ^ 73) (if i = i then e i + 2 ^ 80 * δ else e i)
    rw [ite_eq_left rfl]
    exact shift_coordinate_is_large (e i) δ he hδ
  exact projection_row_pair_detects_large_coordinate _ n i hi r r' hagree hri hri' T _
    (by decide) hl

/-- **Completeness of the honest smudging window** (`n = 8192`): honest Irwin-Hall smudging
    `|e_k| < 6 * 2^56` projects into `[-T, T]` with `T = 8192 * 6 * 2^56`, and `2T < 2^73`, so the
    honest prover's 73-bit window always fits. -/
theorem honest_smudge_projection_fits_window (e : Nat → Int) (r : Nat → Bool)
    (he : ∀ k, k < 8192 → -(6 * 2 ^ 56 : Int) < e k ∧ e k < 6 * 2 ^ 56) :
    0 ≤ proj r e 8192 + 8192 * (6 * 2 ^ 56) ∧
      proj r e 8192 + 8192 * (6 * 2 ^ 56) < (2 ^ 73 : Int) := by
  have h56 : (0 : Int) < 2 ^ 56 := by decide
  have hb := sumInt_bounded (fun k => if r k then e k else 0) (6 * 2 ^ 56) 8192 (fun j hj => by
    have := he j hj
    split <;> omega)
  have hcap : (2 : Int) * (8192 * (6 * 2 ^ 56)) < 2 ^ 73 := by decide +kernel
  unfold proj
  omega

/-- **Batch noise of the deployed parameters**: per order `|e_pk * u + e0 + e1 * s|` is at most
    `(2n + 1 + 2n) * 2^17` (each of the `n` products of a negacyclic convolution has one factor `≤ 2`
    from `CBD(2)` and one `< 2^17` from the range proof), over `1024` orders and the re-randomizer. -/
theorem rlwe128_batch_noise_cbd2_le :
    (1024 + 1) * ((2 * 8192 + 1 + 2 * 8192) * 2 ^ 17) ≤ (2 ^ 43 : Nat) := by decide

/-- **Verified threshold decryption decodes exactly (deployed constants)**: message at bit 80
    (`m < 2^48`), batch noise `|e_batch| ≤ 2^43` (`rlwe128_batch_noise_cbd2_le`), and `t ≤ 31`
    verified partials each with `|e_j| < 2^73` (the smudging proof window; honest smudging is
    `|e_j| < 6 * 2^56`). A malicious
    custodian whose proof verifies can bias its error anywhere inside the window and still
    cannot change a single decoded bit. -/
theorem rlwe128_batch_smudge_budget_exact (m t : Nat) (e_batch : Int) (e : Nat → Int)
    (hm : m < 2 ^ 48) (ht : t ≤ 31)
    (hb : -(2 ^ 43 : Int) ≤ e_batch ∧ e_batch ≤ (2 ^ 43 : Int))
    (he : ∀ j, j < t → -(2 ^ 73 : Int) < e j ∧ e j < (2 ^ 73 : Int)) :
    (((2 ^ 80 : Int) * (m : Int) + (e_batch + sumInt e t) + (2 ^ 79 : Int)) % (2 ^ 128 : Int)) /
      (2 ^ 80 : Int) = (m : Int) := by
  have hs := sumInt_bounded e (2 ^ 73) t (fun j hj => by have := he j hj; omega)
  have htB : (t : Int) * 2 ^ 73 ≤ 31 * 2 ^ 73 :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
  have hcap : (2 : Int) ^ 43 + 31 * 2 ^ 73 < 2 ^ 79 := by decide +kernel
  exact rlwe128_round_decode_exact m (e_batch + sumInt e t) hm (by omega) (by omega)

/-! ### 5.4 Per-order complementary slackness: no solver surplus theft -/

/-- **Per-order complementary slackness prevents surplus theft.** At the uniform settlement price
    `nu1`, suppose every bucket strictly in the money is filled completely and every bucket
    strictly out of the money is filled zero (only the bucket priced exactly at `nu1` may be
    rationed). Then:
    1. users capture the ENTIRE limit-book Fenchel conjugate `bookDual(nu1)`; and
    2. bucket by bucket, no feasible alternative fill gives users more surplus.
    A solver-inserted order therefore cannot receive any user's surplus: every in-the-money
    user already holds its maximum, and an order at the marginal tick earns `(nu1 - nu1) * y = 0`. -/
theorem per_order_complementary_slackness_prevents_surplus_theft
    (B : Nat) (prices buyCap sellCap xBuy xSell : Nat → Nat) (nu1 : Nat)
    (hbuyIn : ∀ k, k < B → nu1 < prices k → xBuy k = buyCap k)
    (hbuyOut : ∀ k, k < B → prices k < nu1 → xBuy k = 0)
    (hsellIn : ∀ k, k < B → prices k < nu1 → xSell k = sellCap k)
    (hsellOut : ∀ k, k < B → nu1 < prices k → xSell k = 0) :
    sumInt (fun k => ((prices k : Int) - (nu1 : Int)) * (xBuy k : Int)) B +
        sumInt (fun k => ((nu1 : Int) - (prices k : Int)) * (xSell k : Int)) B =
      bookDual B prices buyCap sellCap nu1 ∧
    (∀ (yBuy ySell : Nat → Nat), (∀ k, k < B → yBuy k ≤ buyCap k) →
      (∀ k, k < B → ySell k ≤ sellCap k) → ∀ k, k < B →
        ((prices k : Int) - (nu1 : Int)) * (yBuy k : Int) ≤
          ((prices k : Int) - (nu1 : Int)) * (xBuy k : Int) ∧
        ((nu1 : Int) - (prices k : Int)) * (ySell k : Int) ≤
          ((nu1 : Int) - (prices k : Int)) * (xSell k : Int)) := by
  have h0 : ((0 : Nat) : Int) = 0 := rfl
  refine ⟨?_, ?_⟩
  · unfold bookDual
    have hb : sumInt (fun k => ((prices k : Int) - (nu1 : Int)) * (xBuy k : Int)) B =
        sumInt (fun k => posPart ((prices k : Int) - (nu1 : Int)) * (buyCap k : Int)) B := by
      apply sumInt_congr
      intro k hk
      unfold posPart
      rcases Nat.lt_trichotomy nu1 (prices k) with hlt | heq | hgt
      · rw [ite_eq_left (show (0 : Int) ≤ (prices k : Int) - (nu1 : Int) by omega), hbuyIn k hk hlt]
      · have : (prices k : Int) - (nu1 : Int) = 0 := by omega
        rw [this]
        simp
      · rw [ite_eq_right (show ¬ ((0 : Int) ≤ (prices k : Int) - (nu1 : Int)) by omega),
          hbuyOut k hk hgt, h0, Int.mul_zero, Int.zero_mul]
    have hs : sumInt (fun k => ((nu1 : Int) - (prices k : Int)) * (xSell k : Int)) B =
        sumInt (fun k => posPart ((nu1 : Int) - (prices k : Int)) * (sellCap k : Int)) B := by
      apply sumInt_congr
      intro k hk
      unfold posPart
      rcases Nat.lt_trichotomy (prices k) nu1 with hlt | heq | hgt
      · rw [ite_eq_left (show (0 : Int) ≤ (nu1 : Int) - (prices k : Int) by omega), hsellIn k hk hlt]
      · have : (nu1 : Int) - (prices k : Int) = 0 := by omega
        rw [this]
        simp
      · rw [ite_eq_right (show ¬ ((0 : Int) ≤ (nu1 : Int) - (prices k : Int)) by omega),
          hsellOut k hk hgt, h0, Int.mul_zero, Int.zero_mul]
    rw [hb, hs]
  · intro yBuy ySell hyb hys k hk
    have hyb' : (yBuy k : Int) ≤ (buyCap k : Int) := Int.ofNat_le.mpr (hyb k hk)
    have hys' : (ySell k : Int) ≤ (sellCap k : Int) := Int.ofNat_le.mpr (hys k hk)
    have hy0 : (0 : Int) ≤ (yBuy k : Int) := Int.natCast_nonneg _
    have hs0 : (0 : Int) ≤ (ySell k : Int) := Int.natCast_nonneg _
    constructor
    · rcases Nat.lt_trichotomy nu1 (prices k) with hlt | heq | hgt
      · rw [hbuyIn k hk hlt]
        exact Int.mul_le_mul_of_nonneg_left hyb' (by omega)
      · have : (prices k : Int) - (nu1 : Int) = 0 := by omega
        rw [this]
        simp
      · rw [hbuyOut k hk hgt, h0, Int.mul_zero]
        exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hy0
    · rcases Nat.lt_trichotomy (prices k) nu1 with hlt | heq | hgt
      · rw [hsellIn k hk hlt]
        exact Int.mul_le_mul_of_nonneg_left hys' (by omega)
      · have : (nu1 : Int) - (prices k : Int) = 0 := by omega
        rw [this]
        simp
      · rw [hsellOut k hk hgt, h0, Int.mul_zero]
        exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hs0

/-! ## 6. Compile-Time IACR Axiom & Vacuity Audit -/

#audit_iacr_theorems [
  even_diff_no_inverse_mod_pow2,
  even_diff_no_inverse_mod_2_128,
  any_even_diff_no_inverse_mod_2_128,
  hensel_lift_pow,
  hensel_lift_128,
  gf32_irred_no_zero_divisors,
  gf32_all_nonzero_inv_mod2,
  gr128_unit_inv_128,
  gr128_all_31_points_pairwise_diffs_invertible,
  shamir_gr128_reconstruct_exact,
  idempotent_mod_pow2,
  monotone_step_curve_no_spoof,
  monotone_buy_curve_no_spoof,
  rlwe128_round_decode_exact,
  rlwe128_batch_noise_cbd2_le,
  rlwe128_batch_smudge_budget_exact,
  farkas_sqrt_floor_upper_bounds_exact_root,
  farkas_pool_upper_bounds_trade_dir12,
  farkas_pool_upper_bounds_trade_dir21,
  farkas_pool_deadzone_sound,
  farkas_pool_unified_bound,
  farkas_cert_global_gap_sound,
  sumInt_bounded,
  raw_partial_decrypt_zero_divisor_query_leaks,
  raw_partial_decrypt_two_queries_recover_share,
  window_pair_excludes_large_difference,
  proj_toggle,
  projection_row_pair_detects_large_coordinate,
  shift_coordinate_is_large,
  verifiable_partial_shift_detection_sound,
  honest_smudge_projection_fits_window,
  per_order_complementary_slackness_prevents_surplus_theft
]

end Dsig.Crypto.GaloisRingRlweFba
