-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import PanZk.Pool.Pool5SpendSlabEmit

/-!
# Hint-MLWE Homomorphic Flow Curves (`R_q = ℤ_q[X]/(X^256 + 1)`, 122-Bit 2-Prime NTT CRT)

Mechanization of the confidential flow-curve auction front-end (`panzk-zkvm`,
`solana_squared::flow_curve`):

1. **122-Bit 2-Prime CRT & Exact 256-Point Radix-2 Negacyclic NTT (`Q0`, `Q1`)**:
   - `q0 = 0x1fc0_0000_0000_0001` (`2^61 - 2^54 + 1`, Riesel-61, `≡ 1 mod 512`) with primitive
     512th root `psi0 = 0x1a2a_004f_1a88_74f6`.
   - `q1 = 0x1fff_ffff_fffd_e001` (`2^61 - 139263`, `≡ 1 mod 8192`) with primitive 512th root
     `psi1 = 0x1aa8_c38b_4bd5_0051`.
   - Exact Garner CRT reconstruction (`crtReconstruct_lt_modulusQ`, `crtReconstruct_mod_q0`,
     `crtReconstruct_mod_q1`, `crtReconstruct_of_mods`).
   - Exact Cooley–Tukey / Gentleman–Sande radix-2 256-point negacyclic NTT & inverse NTT
     (`ntt256Q0`, `intt256Q0`, `ntt256Q1`, `intt256Q1`, `crtNtt256`, `crtIntt256`), universal
     two-sided invertibility (`intt256Q0_ntt256Q0`, `ntt256Q0_intt256Q0`, `crtIntt256_crtNtt256`,
     `crtNtt256_crtIntt256`), additive homomorphism (`crtNtt256_add`, `crtIntt256_add`), and
     bit-exact KAT agreement with `flow_curve.rs` (`rust_ntt_kat_agreement`).
2. **26-NTT `Pool5Spend` Binding Soundness (`flowOrderNttSat_sound`)**:
   - Evaluates `25` matrix-row NTT products (`Â_i · r̂_o`) and `1` inner-product NTT (`⟨b̂_agg, r̂_o⟩`)
     at module rank `k = flowRank = 25` (`N_lat = 6,400`, `>= 134`-bit PQ Core-SVP MLWE security
     at `log₂ Q ≈ 121.99`) tying `(buySteps, sellSteps)` in a funded `DRGPOOL5` `note5Commit` escrow
     note to `(u_o, w_o)` with bounded `(r_o, etilde_1, etilde_2)` — proving every proof-passing
     order satisfies the exact Module-LWE decryption equation with bounded intrinsic noise and valid
     funded collateral (eliminating malformed-vector batch poisoning in `O(1)` constraints
     independent of `N`).
3. **Homomorphic Batch Summation & Prefix-Sum Excess-Demand Exactness**:
   - `batchNoise_roundDelta` budgets one error per order and one combined flood. The downstream
     module `FlowOrderNoise` derives the errors from the NTT and opens the summed ciphertext.
   - `roundDelta_exact_of_noise_lt_half`: whenever `|E_total| < Δ / 2` (`2^81`), nearest-multiple
     rounding recovers the exact integer step-delta `∑_o δ_o` with zero error.
   - `prefix_sum_excess_demand_exact_and_monotone`: cumulative `buyDemandByTick` (suffix sum over
     `0..127`) and `sellSupplyByTick` (prefix sum over `128..255`) equal the exact point-by-point
     sums of all individual orders' demand/supply curves and satisfy monotone non-increasing excess
     demand across `0..127`.
4. **`2f`-Share Collusion View-Hiding Bijection (`flow_2f_collusion_view_hiding_bijection`)**:
   - Constructive two-sided bijection (`LeftInverse` and `RightInverse` in `Type`, zero
     `Classical.choice`) on honest dealer degree-`2f` Shamir randomness over `R_{Q0} × R_{Q1}^{25}`
     mapping any candidate secret `s₀ ↔ s₁` while leaving all `m ≤ 2f` colluding validators' shares
     identically unchanged, plus batch-hint pad bijection hiding individual orders behind the
     batch aggregate.
-/

namespace PanZk.Pool.FlowCurve

open PanZk.Pool.Pool5Spend (note5Commit)

set_option autoImplicit false

/-! ## 1. 122-Bit 2-Prime CRT Constants & Garner Reconstruction -/

/-- Riesel-61 prime `Q0 = 2^61 - 2^54 + 1` (`≡ 1 mod 512`). -/
def q0 : Nat := 0x1fc0_0000_0000_0001

/-- Second 61-bit NTT prime `Q1 = 2^61 - 139263` (`≡ 1 mod 8192`). -/
def q1 : Nat := 0x1fff_ffff_fffd_e001

/-- Composite 122-bit modulus `Q = Q0 * Q1`. -/
def modulusQ : Nat := q0 * q1

/-- Primitive 512th root of unity modulo `q0` (`psi0^256 ≡ -1 mod q0`). -/
def psi0 : Nat := 0x1a2a_004f_1a88_74f6

/-- Primitive 512th root of unity modulo `q1` (`psi1^256 ≡ -1 mod q1`). -/
def psi1 : Nat := 0x1aa8_c38b_4bd5_0051

/-- `256⁻¹ mod q0`. -/
def inv256Q0 : Nat := 0x1fa0_4000_0000_0001

/-- `256⁻¹ mod q1`. -/
def inv256Q1 : Nat := 0x1fdf_ffff_fffd_e221

/-- `q0⁻¹ mod q1` for Garner CRT reconstruction. -/
def q0InvModQ1 : Nat := 0x109a_74f8_6e8c_0721

/-- Message scaling shift `log₂(Δ) = 82` (`Δ = 2^82`). -/
def flowDeltaShift : Nat := 82

/-- Message scaling factor `Δ = 2^82`. -/
def flowDelta : Nat := 2 ^ 82

/-- Structurally recursive fuel-bounded modular exponentiation for kernel evaluation. -/
def powModFuel : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | fuel + 1, base, exp, m =>
    if exp = 0 then 1 % m
    else
      let half := powModFuel fuel ((base * base) % m) (exp / 2) m
      if exp % 2 = 1 then (base * half) % m else half

def powMod (base exp m : Nat) : Nat := powModFuel exp base exp m

theorem q0_eq_riesel : q0 = (1 <<< 61) - (1 <<< 54) + 1 := rfl
theorem q1_eq_def : q1 = (1 <<< 61) - 139263 := rfl
theorem q0_lt_q1 : q0 < q1 := by decide

theorem psi0_root512_spec : powMod psi0 256 q0 = q0 - 1 ∧ powMod psi0 512 q0 = 1 := ⟨rfl, rfl⟩
theorem psi1_root512_spec : powMod psi1 256 q1 = q1 - 1 ∧ powMod psi1 512 q1 = 1 := ⟨rfl, rfl⟩
theorem inv256_spec : (256 * inv256Q0) % q0 = 1 ∧ (256 * inv256Q1) % q1 = 1 := ⟨rfl, rfl⟩
theorem q0InvModQ1_spec : (q0 * q0InvModQ1) % q1 = 1 := rfl

private theorem q0_mul_mod_q1_zero_imp {d : Nat} (hd : d < q1) (hz : (q0 * d) % q1 = 0) :
    d = 0 := by
  have h1 : ((q0 * q0InvModQ1) * d) % q1 = 0 := by
    have heq : (q0 * q0InvModQ1) * d = q0InvModQ1 * (q0 * d) := by
      rw [Nat.mul_comm q0 q0InvModQ1, Nat.mul_assoc]
    rw [heq, Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
  rw [Nat.mul_mod, q0InvModQ1_spec, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hd] at h1
  exact h1

/-- Garner CRT reconstruction from `(r0 mod q0, r1 mod q1)` into `[0, q0 * q1)`. -/
def crtReconstruct (r0 r1 : Nat) : Nat :=
  let diff := (r1 + q1 - r0 % q1) % q1
  let t := (diff * q0InvModQ1) % q1
  r0 + q0 * t

theorem crtReconstruct_lt_modulusQ {r0 r1 : Nat} (h0 : r0 < q0) :
    crtReconstruct r0 r1 < modulusQ := by
  unfold crtReconstruct modulusQ
  dsimp only
  have hq1_pos : 0 < q1 := by unfold q1; omega
  have ht : (((r1 + q1 - r0 % q1) % q1) * q0InvModQ1) % q1 < q1 := Nat.mod_lt _ hq1_pos
  have hmul : q0 * ((((r1 + q1 - r0 % q1) % q1) * q0InvModQ1) % q1) ≤ q0 * (q1 - 1) :=
    Nat.mul_le_mul_left q0 (by omega)
  have hq1_eq : 1 + (q1 - 1) = q1 := by unfold q1; omega
  have hsplit : q0 + q0 * (q1 - 1) = q0 * q1 := by
    calc q0 + q0 * (q1 - 1) = q0 * 1 + q0 * (q1 - 1) := by rw [Nat.mul_one]
      _ = q0 * (1 + (q1 - 1)) := (Nat.mul_add q0 1 (q1 - 1)).symm
      _ = q0 * q1 := by rw [hq1_eq]
  omega

theorem crtReconstruct_mod_q0 {r0 r1 : Nat} (h0 : r0 < q0) :
    (crtReconstruct r0 r1) % q0 = r0 := by
  unfold crtReconstruct
  dsimp only
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]

theorem crtReconstruct_mod_q1 {r0 r1 : Nat} (h1 : r1 < q1) :
    (crtReconstruct r0 r1) % q1 = r1 := by
  unfold crtReconstruct
  dsimp only
  have hq1_pos : 0 < q1 := by unfold q1; omega
  let diff := (r1 + q1 - r0 % q1) % q1
  have hdiff_lt : diff < q1 := Nat.mod_lt _ hq1_pos
  have hprod : (q0 * ((diff * q0InvModQ1) % q1)) % q1 = diff := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hcomm : q0 * (diff * q0InvModQ1) = diff * (q0 * q0InvModQ1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q0 diff, Nat.mul_assoc]
    rw [hcomm, Nat.mul_mod, q0InvModQ1_spec, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hdiff_lt]
  rw [Nat.add_mod, hprod]
  have hr0_lt : r0 % q1 < q1 := Nat.mod_lt _ hq1_pos
  dsimp only [diff]
  rw [Nat.add_mod_mod]
  have hsum : r0 % q1 + (r1 + q1 - r0 % q1) = r1 + q1 := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt h1]

/-- Exact CRT uniqueness & round-trip for every `x < q0 * q1`. -/
theorem crtReconstruct_of_mods (x : Nat) (hx : x < modulusQ) :
    crtReconstruct (x % q0) (x % q1) = x := by
  have hq1_pos : 0 < q1 := by unfold q1; omega
  let y := crtReconstruct (x % q0) (x % q1)
  have hy_q1 : y % q1 = x % q1 := crtReconstruct_mod_q1 (Nat.mod_lt x hq1_pos)
  let tx := x / q0
  let ty := (((x % q1 + q1 - (x % q0) % q1) % q1) * q0InvModQ1) % q1
  have hx_decomp : x = x % q0 + q0 * tx := (Nat.mod_add_div x q0).symm
  have hy_decomp : y = x % q0 + q0 * ty := rfl
  have htx_lt : tx < q1 := by
    unfold modulusQ at hx
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
  have hty_lt : ty < q1 := Nat.mod_lt _ hq1_pos
  suffices h_eq : ty = tx by
    calc y = x % q0 + q0 * ty := hy_decomp
      _ = x % q0 + q0 * tx := by rw [h_eq]
      _ = x := hx_decomp.symm
  by_cases hle : tx ≤ ty
  · have hd_lt : ty - tx < q1 := Nat.lt_of_le_of_lt (Nat.sub_le ty tx) hty_lt
    have hmul_eq : x % q0 + q0 * ty = (x % q0 + q0 * tx) + q0 * (ty - tx) := by
      rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hle]
    have hm1 : y % q1 = (x + q0 * (ty - tx)) % q1 := by
      congr 1
      exact hy_decomp.trans (hmul_eq.trans (congrArg (fun z => z + q0 * (ty - tx)) hx_decomp.symm))
    rw [hy_q1] at hm1
    have hzero : (q0 * (ty - tx)) % q1 = 0 := by
      have ha : (x % q1 + (q0 * (ty - tx)) % q1) % q1 = x % q1 := by
        rw [← Nat.add_mod, ← hm1]
      have hb : (q0 * (ty - tx)) % q1 < q1 := Nat.mod_lt _ hq1_pos
      have hc : x % q1 < q1 := Nat.mod_lt _ hq1_pos
      by_cases hs : x % q1 + (q0 * (ty - tx)) % q1 < q1
      · rw [Nat.mod_eq_of_lt hs] at ha; omega
      · have hge : q1 ≤ x % q1 + (q0 * (ty - tx)) % q1 := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at ha; omega
    have hd0 : ty - tx = 0 := q0_mul_mod_q1_zero_imp hd_lt hzero
    omega
  · have hle' : ty ≤ tx := by omega
    have hd_lt : tx - ty < q1 := Nat.lt_of_le_of_lt (Nat.sub_le tx ty) htx_lt
    have hmul_eq : x % q0 + q0 * tx = (x % q0 + q0 * ty) + q0 * (tx - ty) := by
      rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hle']
    have hm1 : x % q1 = (y + q0 * (tx - ty)) % q1 := by
      congr 1
      exact hx_decomp.trans (hmul_eq.trans (congrArg (fun z => z + q0 * (tx - ty)) hy_decomp.symm))
    rw [← hy_q1] at hm1
    have hzero : (q0 * (tx - ty)) % q1 = 0 := by
      have ha : (y % q1 + (q0 * (tx - ty)) % q1) % q1 = y % q1 := by
        rw [← Nat.add_mod, ← hm1]
      have hb : (q0 * (tx - ty)) % q1 < q1 := Nat.mod_lt _ hq1_pos
      have hc : y % q1 < q1 := Nat.mod_lt _ hq1_pos
      by_cases hs : y % q1 + (q0 * (tx - ty)) % q1 < q1
      · rw [Nat.mod_eq_of_lt hs] at ha; omega
      · have hge : q1 ≤ y % q1 + (q0 * (tx - ty)) % q1 := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at ha; omega
    have hd0 : tx - ty = 0 := q0_mul_mod_q1_zero_imp hd_lt hzero
    omega

/-! ## 2. Exact Radix-2 256-Point Negacyclic NTT & Inverse NTT Over `Q0` and `Q1` -/

/-- 8-bit reversal matching `u8::reverse_bits` in `flow_curve.rs`. -/
def bitrev8 (x : Nat) : Nat :=
  ((x &&& 1) <<< 7) |||
  (((x >>> 1) &&& 1) <<< 6) |||
  (((x >>> 2) &&& 1) <<< 5) |||
  (((x >>> 3) &&& 1) <<< 4) |||
  (((x >>> 4) &&& 1) <<< 3) |||
  (((x >>> 5) &&& 1) <<< 2) |||
  (((x >>> 6) &&& 1) <<< 1) |||
  ((x >>> 7) &&& 1)

def zetaAt (q psi k : Nat) : Nat := powMod psi (bitrev8 k) q
def zetaInvAt (q psi k : Nat) : Nat := powMod (zetaAt q psi k) (q - 2) q

def checkZetaInverses (q psi : Nat) : Bool :=
  (List.range 256).all fun k =>
    ((zetaInvAt q psi k * zetaAt q psi k) % q == 1) &&
    (zetaAt q psi k < q) &&
    (zetaInvAt q psi k < q)

theorem zetasQ0_valid : checkZetaInverses q0 psi0 = true := by decide +kernel
theorem zetasQ1_valid : checkZetaInverses q1 psi1 = true := by decide +kernel

private theorem extract_zeta_inv {q psi : Nat} (hok : checkZetaInverses q psi = true)
    {k : Nat} (hk : k < 256) :
    (zetaInvAt q psi k * zetaAt q psi k) % q = 1 := by
  unfold checkZetaInverses at hok
  rw [List.all_eq_true] at hok
  have hm := hok k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  exact hm.1.1

private theorem mod_lt_two_mul {a q : Nat} (_hq : 0 < q) (ha : a < 2 * q) :
    a % q = if a < q then a else a - q := by
  by_cases h : a < q
  · simp [h, Nat.mod_eq_of_lt h]
  · have hge : q ≤ a := by omega
    have hlt : a - q < q := by omega
    simp [h, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]

private theorem butterfly_sum_eq_two_mul {q u t : Nat} (hq : 0 < q) (hu : u < q) (ht : t < q) :
    (((u + t) % q) + ((u + q - t) % q)) % q = (2 * u) % q := by
  have h1 : u + t < 2 * q := by omega
  have h2 : u + q - t < 2 * q := by omega
  rw [mod_lt_two_mul hq h1, mod_lt_two_mul hq h2]
  have h3 : (if u + t < q then u + t else u + t - q) +
      (if u + q - t < q then u + q - t else u + q - t - q) < 2 * q := by
    split <;> split <;> omega
  rw [mod_lt_two_mul hq h3, mod_lt_two_mul hq (by omega : 2 * u < 2 * q)]
  split <;> split <;> split <;> split <;> omega

private theorem butterfly_diff_eq_two_mul {q u t : Nat} (hq : 0 < q) (hu : u < q) (ht : t < q) :
    (((u + t) % q) + q - ((u + q - t) % q)) % q = (2 * t) % q := by
  have h1 : u + t < 2 * q := by omega
  have h2 : u + q - t < 2 * q := by omega
  rw [mod_lt_two_mul hq h1, mod_lt_two_mul hq h2]
  have h3 : (if u + t < q then u + t else u + t - q) + q -
      (if u + q - t < q then u + q - t else u + q - t - q) < 2 * q := by
    split <;> split <;> omega
  rw [mod_lt_two_mul hq h3, mod_lt_two_mul hq (by omega : 2 * t < 2 * q)]
  split <;> split <;> split <;> split <;> omega

private theorem mul_mod_right (a b q : Nat) : (a * (b % q)) % q = (a * b) % q :=
  Nat.mul_mod_mod a b q

private theorem mul_mod_left (a b q : Nat) : ((a % q) * b) % q = (a * b) % q :=
  Nat.mod_mul_mod a b q

private theorem add_mul_mod_of_mod (c x y q : Nat) :
    (c + x * (y % q)) % q = (c + x * y) % q := by
  rw [Nat.add_mod c, mul_mod_right x y q, ← Nat.add_mod]

private theorem mod_add_mul_mod_of_mod (c x y q : Nat) :
    (c % q + x * (y % q)) % q = (c + x * y) % q := by
  rw [Nat.mod_add_mod, add_mul_mod_of_mod]

private theorem add_mod_congr {q x1 x2 y1 y2 : Nat}
    (hx : x1 % q = x2 % q) (hy : y1 % q = y2 % q) :
    (x1 + y1) % q = (x2 + y2) % q := by
  rw [Nat.add_mod x1, hx, hy, ← Nat.add_mod]

private theorem mul_comm_mod_inner (a b c q : Nat) :
    (a * ((b * c) % q)) % q = (b * ((a * c) % q)) % q := by
  rw [mul_mod_right, mul_mod_right, ← Nat.mul_assoc, Nat.mul_comm a b, Nat.mul_assoc]

private theorem mul_add_mod_distrib (z x y q : Nat) :
    (z * ((x + y) % q)) % q = ((z * (x % q)) % q + (z * (y % q)) % q) % q := by
  rw [mul_mod_right, mul_mod_right z x q, mul_mod_right z y q, ← Nat.add_mod, Nat.mul_add]

private theorem mul_inv_cancel_mod {q a b v : Nat} (hinv : (a * b) % q = 1) (hv : v < q) :
    (a * ((b * v) % q)) % q = v := by
  rw [mul_mod_right, ← Nat.mul_assoc, ← mul_mod_left (a * b) v q,
      hinv, Nat.one_mul, Nat.mod_eq_of_lt hv]

private theorem mul_two_mul_cancel_mod {q zi z v : Nat}
    (hinv : (zi * z) % q = 1) (hv : v < q) :
    (zi * ((2 * ((z * v) % q)) % q)) % q = (2 * v) % q := by
  rw [mul_mod_right]
  have h1 : zi * (2 * ((z * v) % q)) = 2 * (zi * ((z * v) % q)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm zi 2, Nat.mul_assoc]
  rw [h1, ← mul_mod_right 2 (zi * ((z * v) % q)) q, mul_inv_cancel_mod hinv hv]

private theorem mod_eq_of_shift {q x y : Nat}
    (heq : x = y ∨ x + q = y ∨ y + q = x) : x % q = y % q := by
  rcases heq with rfl | rfl | rfl
  · rfl
  · rw [Nat.add_mod_right]
  · rw [Nat.add_mod_right]

private theorem subMod_add_swap_mod_zero {q a b : Nat} (hq : 0 < q) :
    (((a % q + q - b % q) % q) + ((b % q + q - a % q) % q)) % q = 0 := by
  have ha : a % q < q := Nat.mod_lt _ hq
  have hb : b % q < q := Nat.mod_lt _ hq
  by_cases h : a % q = b % q
  · have hsub : b % q + q - b % q = q := by omega
    rw [h, hsub, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
  · by_cases hlt : a % q < b % q
    · rw [Nat.mod_eq_of_lt (by omega : a % q + q - b % q < q)]
      have hge : q ≤ b % q + q - a % q := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : b % q + q - a % q - q < q)]
      have hsum : (a % q + q - b % q) + (b % q + q - a % q - q) = q := by omega
      rw [hsum, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega : b % q + q - a % q < q)]
      have hge : q ≤ a % q + q - b % q := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : a % q + q - b % q - q < q)]
      have hsum : (a % q + q - b % q - q) + (b % q + q - a % q) = q := by omega
      rw [hsum, Nat.mod_self]

private theorem subMod_add_distrib {q u1 u2 t1 t2 : Nat} (_hq : 0 < q)
    (hu1 : u1 < q) (hu2 : u2 < q) (ht1 : t1 < q) (ht2 : t2 < q) :
    (((u1 + u2) % q) + q - ((t1 + t2) % q)) % q =
      (((u1 + q - t1) % q) + ((u2 + q - t2) % q)) % q := by
  have step : ∀ a : Nat, a < 2 * q → (a < q ∧ a % q = a) ∨ (q ≤ a ∧ a % q = a - q) := by
    intro a ha
    by_cases h : a < q
    · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
    · have hge : q ≤ a := by omega
      exact Or.inr ⟨hge, by rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]⟩
  rcases step (u1 + u2) (by omega) with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
  rcases step (t1 + t2) (by omega) with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
  rcases step (u1 + q - t1) (by omega) with ⟨h3, e3⟩ | ⟨h3, e3⟩ <;>
  rcases step (u2 + q - t2) (by omega) with ⟨h4, e4⟩ | ⟨h4, e4⟩
  all_goals
    rw [e1, e2, e3, e4]
    exact mod_eq_of_shift (by omega)

private theorem stage_idx_add_len_lt {idx len : Nat} (hidx : idx < 256)
    (hdiv : (2 * len) ∣ 256) (hlt : idx % (2 * len) < len) :
    idx + len < 256 := by
  rcases hdiv with ⟨m, hm⟩
  let block := idx / (2 * len)
  have hdecomp : idx = (2 * len) * block + idx % (2 * len) := (Nat.div_add_mod idx (2 * len)).symm
  have hmul_lt : (2 * len) * block < (2 * len) * m := by omega
  have hb_lt : block < m := Nat.lt_of_mul_lt_mul_left hmul_lt
  have hb_le : (2 * len) * (block + 1) ≤ (2 * len) * m := Nat.mul_le_mul_left (2 * len) hb_lt
  rw [Nat.mul_add, Nat.mul_one] at hb_le
  omega

/-- One Cooley–Tukey radix-2 butterfly stage at half-block width `len` (`2 * len ∣ 256`). -/
def ctStage (q psi len : Nat) (hdiv : (2 * len) ∣ 256) (_hpos : 0 < len)
    (a : Fin 256 → Nat) : Fin 256 → Nat :=
  fun idx =>
    let block := idx.val / (2 * len)
    let offset := idx.val % (2 * len)
    let k := 128 / len + block
    let z := zetaAt q psi k
    if hlt : offset < len then
      have hhi : idx.val + len < 256 := stage_idx_add_len_lt idx.isLt hdiv hlt
      let u := a idx % q
      let t := (z * (a ⟨idx.val + len, hhi⟩ % q)) % q
      (u + t) % q
    else
      have hlo_le : len ≤ idx.val := by
        have hdecomp : idx.val = (2 * len) * block + offset := (Nat.div_add_mod idx.val (2 * len)).symm
        omega
      let u := a ⟨idx.val - len, by omega⟩ % q
      let t := (z * (a idx % q)) % q
      (u + q - t) % q

/-- One Gentleman–Sande radix-2 inverse butterfly stage at half-block width `len` (`2 * len ∣ 256`). -/
def gsStage (q psi len : Nat) (hdiv : (2 * len) ∣ 256) (_hpos : 0 < len)
    (b : Fin 256 → Nat) : Fin 256 → Nat :=
  fun idx =>
    let block := idx.val / (2 * len)
    let offset := idx.val % (2 * len)
    let k := 128 / len + block
    let zi := zetaInvAt q psi k
    if hlt : offset < len then
      have hhi : idx.val + len < 256 := stage_idx_add_len_lt idx.isLt hdiv hlt
      ((b idx % q) + (b ⟨idx.val + len, hhi⟩ % q)) % q
    else
      have hlo_le : len ≤ idx.val := by
        have hdecomp : idx.val = (2 * len) * block + offset := (Nat.div_add_mod idx.val (2 * len)).symm
        omega
      let x := b ⟨idx.val - len, by omega⟩ % q
      let y := b idx % q
      (zi * ((x + q - y) % q)) % q

private theorem stage_index_shift_hi {idx len : Nat} (_hpos : 0 < len)
    (hlt : idx % (2 * len) < len) :
    (idx + len) / (2 * len) = idx / (2 * len) ∧ ¬ ((idx + len) % (2 * len) < len) := by
  let B := idx / (2 * len)
  let r := idx % (2 * len)
  have hd : idx = (2 * len) * B + r := (Nat.div_add_mod idx (2 * len)).symm
  have hr_hi : r + len < 2 * len := by omega
  have heq : idx + len = (r + len) + (2 * len) * B := by omega
  have hdiv : (idx + len) / (2 * len) = B := by
    rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr_hi, Nat.zero_add]
  have hmod : (idx + len) % (2 * len) = r + len := by
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_hi]
  exact ⟨hdiv, by rw [hmod]; omega⟩

private theorem stage_index_shift_lo {idx len : Nat} (hpos : 0 < len)
    (hge : ¬ (idx % (2 * len) < len)) :
    len ≤ idx ∧ (idx - len) / (2 * len) = idx / (2 * len) ∧ (idx - len) % (2 * len) < len := by
  let B := idx / (2 * len)
  let r := idx % (2 * len)
  have hd : idx = (2 * len) * B + r := (Nat.div_add_mod idx (2 * len)).symm
  have hr_bound : r < 2 * len := Nat.mod_lt idx (by omega)
  have hr_ge : len ≤ r := by omega
  have hlen_le : len ≤ idx := by omega
  have hr_lo : r - len < 2 * len := by omega
  have heq : idx - len = (r - len) + (2 * len) * B := by omega
  have hdiv : (idx - len) / (2 * len) = B := by
    rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr_lo, Nat.zero_add]
  have hmod : (idx - len) % (2 * len) = r - len := by
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lo]
  exact ⟨hlen_le, hdiv, by rw [hmod]; omega⟩

private theorem stage_k_lt_256 {idx len : Nat} (hidx : idx < 256) (hpos : 0 < len)
    (hd128 : len ∣ 128) : 128 / len + idx / (2 * len) < 256 := by
  rcases hd128 with ⟨m, hm⟩
  have h128_div : 128 / len = m := by
    rw [hm, Nat.mul_div_right m hpos]
  have h256 : 256 = (2 * len) * m := by
    rw [Nat.mul_assoc, ← hm]
  have hb_lt : idx / (2 * len) < m :=
    Nat.div_lt_of_lt_mul (by rw [← h256]; exact hidx)
  have hm_le : m ≤ 128 := by
    calc m = 1 * m := (Nat.one_mul m).symm
      _ ≤ len * m := Nat.mul_le_mul_right m hpos
      _ = 128 := hm.symm
  omega

/-- Single-stage inverse law: `gsStage (ctStage a) i = (2 * (a i % q)) % q`. -/
theorem gsStage_ctStage {q psi len : Nat} (hq : 1 < q)
    (hok : checkZetaInverses q psi = true)
    (hdiv : (2 * len) ∣ 256) (hd128 : len ∣ 128) (hpos : 0 < len)
    (a : Fin 256 → Nat) :
    gsStage q psi len hdiv hpos (ctStage q psi len hdiv hpos a) = fun i => (2 * (a i % q)) % q := by
  funext idx
  have hq0 : 0 < q := by omega
  unfold gsStage
  dsimp only
  by_cases hlt : idx.val % (2 * len) < len
  · rw [dite_eq_left hlt]
    obtain ⟨hdiv_hi, hnlt_hi⟩ := stage_index_shift_hi hpos hlt
    have hhi_lt : idx.val + len < 256 := stage_idx_add_len_lt idx.isLt hdiv hlt
    have hct_lo : ctStage q psi len hdiv hpos a idx =
        ((a idx % q) + (zetaAt q psi (128 / len + idx.val / (2 * len)) * (a ⟨idx.val + len, hhi_lt⟩ % q)) % q) % q := by
      unfold ctStage; dsimp only; rw [dite_eq_left hlt]
    have hct_hi : ctStage q psi len hdiv hpos a ⟨idx.val + len, hhi_lt⟩ =
        ((a idx % q) + q - (zetaAt q psi (128 / len + idx.val / (2 * len)) * (a ⟨idx.val + len, hhi_lt⟩ % q)) % q) % q := by
      unfold ctStage; dsimp only
      rw [dite_eq_right hnlt_hi, hdiv_hi]
      have hfin : (⟨idx.val + len - len, by omega⟩ : Fin 256) = idx := Fin.ext (by dsimp; omega)
      rw [hfin]
    rw [hct_lo, hct_hi, Nat.mod_mod, Nat.mod_mod]
    exact butterfly_sum_eq_two_mul hq0 (Nat.mod_lt _ hq0) (Nat.mod_lt _ hq0)
  · rw [dite_eq_right hlt]
    obtain ⟨hlen_le, hdiv_lo, hlt_lo⟩ := stage_index_shift_lo hpos hlt
    have hct_lo : ctStage q psi len hdiv hpos a ⟨idx.val - len, by omega⟩ =
        ((a ⟨idx.val - len, by omega⟩ % q) +
         (zetaAt q psi (128 / len + idx.val / (2 * len)) * (a idx % q)) % q) % q := by
      unfold ctStage; dsimp only
      rw [dite_eq_left hlt_lo, hdiv_lo]
      have hfin : (⟨idx.val - len + len, by omega⟩ : Fin 256) = idx := Fin.ext (by dsimp; omega)
      rw [hfin]
    have hct_hi : ctStage q psi len hdiv hpos a idx =
        ((a ⟨idx.val - len, by omega⟩ % q) + q -
         (zetaAt q psi (128 / len + idx.val / (2 * len)) * (a idx % q)) % q) % q := by
      unfold ctStage; dsimp only; rw [dite_eq_right hlt]
    rw [hct_lo, hct_hi, Nat.mod_mod, Nat.mod_mod]
    have hdiff := butterfly_diff_eq_two_mul hq0
      (Nat.mod_lt (a ⟨idx.val - len, by omega⟩) hq0)
      (Nat.mod_lt (zetaAt q psi (128 / len + idx.val / (2 * len)) * (a idx % q)) hq0)
    rw [hdiff]
    let k := 128 / len + idx.val / (2 * len)
    have hk : k < 256 := stage_k_lt_256 idx.isLt hpos hd128
    have hinv := extract_zeta_inv hok hk
    exact mul_two_mul_cancel_mod hinv (Nat.mod_lt (a idx) hq0)

/-- Reverse single-stage inverse law: `ctStage (gsStage b) i = (2 * (b i % q)) % q`. -/
theorem ctStage_gsStage {q psi len : Nat} (hq : 1 < q)
    (hok : checkZetaInverses q psi = true)
    (hdiv : (2 * len) ∣ 256) (hd128 : len ∣ 128) (hpos : 0 < len)
    (b : Fin 256 → Nat) :
    ctStage q psi len hdiv hpos (gsStage q psi len hdiv hpos b) = fun i => (2 * (b i % q)) % q := by
  funext idx
  have hq0 : 0 < q := by omega
  let k := 128 / len + idx.val / (2 * len)
  have hk : k < 256 := stage_k_lt_256 idx.isLt hpos hd128
  have hinv : (zetaAt q psi k * zetaInvAt q psi k) % q = 1 := by
    rw [Nat.mul_comm]; exact extract_zeta_inv hok hk
  unfold ctStage
  dsimp only
  by_cases hlt : idx.val % (2 * len) < len
  · rw [dite_eq_left hlt]
    obtain ⟨hdiv_hi, hnlt_hi⟩ := stage_index_shift_hi hpos hlt
    have hhi_lt : idx.val + len < 256 := stage_idx_add_len_lt idx.isLt hdiv hlt
    have hgs_lo : gsStage q psi len hdiv hpos b idx =
        ((b idx % q) + (b ⟨idx.val + len, hhi_lt⟩ % q)) % q := by
      unfold gsStage; dsimp only; rw [dite_eq_left hlt]
    have hgs_hi : gsStage q psi len hdiv hpos b ⟨idx.val + len, hhi_lt⟩ =
        (zetaInvAt q psi k * (((b idx % q) + q - (b ⟨idx.val + len, hhi_lt⟩ % q)) % q)) % q := by
      unfold gsStage; dsimp only
      rw [dite_eq_right hnlt_hi, hdiv_hi]
      have hfin : (⟨idx.val + len - len, by omega⟩ : Fin 256) = idx := Fin.ext (by dsimp; omega)
      rw [hfin]
    rw [hgs_lo, hgs_hi, Nat.mod_mod, Nat.mod_mod,
        mul_inv_cancel_mod hinv (Nat.mod_lt _ hq0)]
    exact butterfly_sum_eq_two_mul hq0 (Nat.mod_lt _ hq0) (Nat.mod_lt _ hq0)
  · rw [dite_eq_right hlt]
    obtain ⟨_, hdiv_lo, hlt_lo⟩ := stage_index_shift_lo hpos hlt
    have hgs_lo : gsStage q psi len hdiv hpos b ⟨idx.val - len, by omega⟩ =
        ((b ⟨idx.val - len, by omega⟩ % q) + (b idx % q)) % q := by
      unfold gsStage; dsimp only
      rw [dite_eq_left hlt_lo]
      have hfin : (⟨idx.val - len + len, by omega⟩ : Fin 256) = idx := Fin.ext (by dsimp; omega)
      rw [hfin]
    have hgs_hi : gsStage q psi len hdiv hpos b idx =
        (zetaInvAt q psi k * (((b ⟨idx.val - len, by omega⟩ % q) + q - (b idx % q)) % q)) % q := by
      unfold gsStage; dsimp only; rw [dite_eq_right hlt]
    rw [hgs_lo, hgs_hi, Nat.mod_mod, Nat.mod_mod,
        mul_inv_cancel_mod hinv (Nat.mod_lt _ hq0)]
    exact butterfly_diff_eq_two_mul hq0 (Nat.mod_lt _ hq0) (Nat.mod_lt _ hq0)

def polyAddMod (q : Nat) (a b : Fin 256 → Nat) : Fin 256 → Nat :=
  fun i => (a i + b i) % q

def polySubMod (q : Nat) (a b : Fin 256 → Nat) : Fin 256 → Nat :=
  fun i => (a i % q + q - b i % q) % q

def polyScaleMod (q c : Nat) (a : Fin 256 → Nat) : Fin 256 → Nat :=
  fun i => (c * (a i % q)) % q

private theorem scale_subMod {q c u t : Nat} (hq : 0 < q) (_hu : u < q) (ht : t < q) :
    (((c * u) % q) + q - ((c * t) % q)) % q = (c * ((u + q - t) % q)) % q := by
  have h1 : ((((c * u) % q) + q - ((c * t) % q)) % q + (c * t) % q) % q = (c * u) % q := by
    rw [Nat.mod_add_mod]
    have hct : (c * t) % q < q := Nat.mod_lt _ hq
    have heq : (c * u) % q + q - (c * t) % q + (c * t) % q = (c * u) % q + q := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_mod]
  have h2 : ((c * ((u + q - t) % q)) % q + (c * t) % q) % q = (c * u) % q := by
    rw [mul_mod_right c (u + q - t) q, ← Nat.add_mod, ← Nat.mul_add]
    have heq : u + q - t + t = u + q := by omega
    rw [heq, Nat.mul_add, Nat.add_mul_mod_self_right]
  have hA : (((c * u) % q) + q - ((c * t) % q)) % q < q := Nat.mod_lt _ hq
  have hB : (c * ((u + q - t) % q)) % q < q := Nat.mod_lt _ hq
  have hC : (c * t) % q < q := Nat.mod_lt _ hq
  rw [mod_lt_two_mul hq (by omega)] at h1
  rw [mod_lt_two_mul hq (by omega)] at h2
  split at h1 <;> split at h2 <;> omega

theorem ctStage_scale {q psi len c : Nat} (hq : 0 < q) (hdiv : (2 * len) ∣ 256) (hpos : 0 < len)
    (a : Fin 256 → Nat) :
    ctStage q psi len hdiv hpos (polyScaleMod q c a) =
      polyScaleMod q c (ctStage q psi len hdiv hpos a) := by
  funext idx
  unfold ctStage polyScaleMod
  dsimp only
  by_cases hlt : idx.val % (2 * len) < len
  · rw [dite_eq_left hlt, dite_eq_left hlt]
    simp only [Nat.mod_mod]
    rw [mul_comm_mod_inner (zetaAt q psi _) c, ← Nat.add_mod, ← Nat.mul_add, ← mul_mod_right]
  · rw [dite_eq_right hlt, dite_eq_right hlt]
    simp only [Nat.mod_mod]
    let u := a ⟨idx.val - len, by
      have hd := (Nat.div_add_mod idx.val (2 * len)).symm; omega⟩ % q
    let t := (zetaAt q psi (128 / len + idx.val / (2 * len)) * (a idx % q)) % q
    change (((c * u) % q) + q -
        ((zetaAt q psi (128 / len + idx.val / (2 * len)) * ((c * (a idx % q)) % q)) % q)) % q =
      (c * (((u + q - t) % q))) % q
    rw [mul_comm_mod_inner (zetaAt q psi _) c]
    exact scale_subMod hq (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)

theorem gsStage_scale {q psi len c : Nat} (hq : 0 < q) (hdiv : (2 * len) ∣ 256) (hpos : 0 < len)
    (b : Fin 256 → Nat) :
    gsStage q psi len hdiv hpos (polyScaleMod q c b) =
      polyScaleMod q c (gsStage q psi len hdiv hpos b) := by
  funext idx
  unfold gsStage polyScaleMod
  dsimp only
  by_cases hlt : idx.val % (2 * len) < len
  · rw [dite_eq_left hlt, dite_eq_left hlt]
    simp only [Nat.mod_mod]
    rw [← Nat.add_mod, ← Nat.mul_add, ← mul_mod_right]
  · rw [dite_eq_right hlt, dite_eq_right hlt]
    simp only [Nat.mod_mod]
    let x := b ⟨idx.val - len, by
      have hd := (Nat.div_add_mod idx.val (2 * len)).symm; omega⟩ % q
    let y := b idx % q
    change (zetaInvAt q psi (128 / len + idx.val / (2 * len)) *
        ((((c * x) % q) + q - ((c * y) % q)) % q)) % q =
      (c * (((zetaInvAt q psi (128 / len + idx.val / (2 * len)) * ((x + q - y) % q)) % q))) % q
    rw [scale_subMod hq (Nat.mod_lt _ hq) (Nat.mod_lt _ hq),
        mul_comm_mod_inner (zetaInvAt q psi _) c]

theorem ctStage_add {q psi len : Nat} (hq : 0 < q) (hdiv : (2 * len) ∣ 256) (hpos : 0 < len)
    (a1 a2 : Fin 256 → Nat) :
    ctStage q psi len hdiv hpos (polyAddMod q a1 a2) =
      polyAddMod q (ctStage q psi len hdiv hpos a1) (ctStage q psi len hdiv hpos a2) := by
  funext idx
  unfold ctStage polyAddMod
  dsimp only
  by_cases hlt : idx.val % (2 * len) < len
  · rw [dite_eq_left hlt, dite_eq_left hlt, dite_eq_left hlt]
    simp only [Nat.mod_mod]
    let z := zetaAt q psi (128 / len + idx.val / (2 * len))
    have hhi_lt : idx.val + len < 256 := stage_idx_add_len_lt idx.isLt hdiv hlt
    change (((a1 idx + a2 idx) % q) + (z * ((a1 ⟨idx.val + len, hhi_lt⟩ + a2 ⟨idx.val + len, hhi_lt⟩) % q)) % q) % q = _
    rw [mul_add_mod_distrib z, Nat.add_mod (a1 idx) (a2 idx) q]
    generalize a1 idx % q = u1
    generalize a2 idx % q = u2
    generalize (z * (a1 ⟨idx.val + len, hhi_lt⟩ % q)) % q = t1
    generalize (z * (a2 ⟨idx.val + len, hhi_lt⟩ % q)) % q = t2
    simp only [Nat.add_mod_mod, Nat.mod_add_mod]
    congr 1
    omega
  · rw [dite_eq_right hlt, dite_eq_right hlt, dite_eq_right hlt]
    simp only [Nat.mod_mod]
    let z := zetaAt q psi (128 / len + idx.val / (2 * len))
    have hlo_le : len ≤ idx.val := by
      have hd := (Nat.div_add_mod idx.val (2 * len)).symm; omega
    change (((a1 ⟨idx.val - len, by omega⟩ + a2 ⟨idx.val - len, by omega⟩) % q) + q -
        (z * ((a1 idx + a2 idx) % q)) % q) % q = _
    rw [mul_add_mod_distrib z, Nat.add_mod (a1 ⟨idx.val - len, by omega⟩)]
    exact subMod_add_distrib hq (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)

theorem gsStage_add {q psi len : Nat} (hq : 0 < q) (hdiv : (2 * len) ∣ 256) (hpos : 0 < len)
    (b1 b2 : Fin 256 → Nat) :
    gsStage q psi len hdiv hpos (polyAddMod q b1 b2) =
      polyAddMod q (gsStage q psi len hdiv hpos b1) (gsStage q psi len hdiv hpos b2) := by
  funext idx
  unfold gsStage polyAddMod
  dsimp only
  by_cases hlt : idx.val % (2 * len) < len
  · rw [dite_eq_left hlt, dite_eq_left hlt, dite_eq_left hlt]
    simp only [Nat.mod_mod]
    have hhi_lt : idx.val + len < 256 := stage_idx_add_len_lt idx.isLt hdiv hlt
    rw [Nat.add_mod (b1 idx), Nat.add_mod (b1 ⟨idx.val + len, hhi_lt⟩)]
    generalize b1 idx % q = u1
    generalize b2 idx % q = u2
    generalize b1 ⟨idx.val + len, hhi_lt⟩ % q = v1
    generalize b2 ⟨idx.val + len, hhi_lt⟩ % q = v2
    simp only [Nat.add_mod_mod, Nat.mod_add_mod]
    congr 1
    omega
  · rw [dite_eq_right hlt, dite_eq_right hlt, dite_eq_right hlt]
    simp only [Nat.mod_mod]
    have hlo_le : len ≤ idx.val := by
      have hd := (Nat.div_add_mod idx.val (2 * len)).symm; omega
    rw [Nat.add_mod (b1 ⟨idx.val - len, by omega⟩), Nat.add_mod (b1 idx)]
    rw [subMod_add_distrib hq (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)]
    let zi := zetaInvAt q psi (128 / len + idx.val / (2 * len))
    generalize ((b1 ⟨idx.val - len, by omega⟩ % q) + q - (b1 idx % q)) % q = d1
    generalize ((b2 ⟨idx.val - len, by omega⟩ % q) + q - (b2 idx % q)) % q = d2
    change (zi * ((d1 + d2) % q)) % q = ((zi * d1) % q + (zi * d2) % q) % q
    rw [mul_mod_right, Nat.mul_add, Nat.add_mod]

/-- Full 8-stage radix-2 256-point Cooley–Tukey negacyclic NTT modulo `q`. -/
def ntt256 (q psi : Nat) (a : Fin 256 → Nat) : Fin 256 → Nat :=
  let s128 := ctStage q psi 128 ⟨1, rfl⟩ (by decide) a
  let s64  := ctStage q psi 64  ⟨2, rfl⟩ (by decide) s128
  let s32  := ctStage q psi 32  ⟨4, rfl⟩ (by decide) s64
  let s16  := ctStage q psi 16  ⟨8, rfl⟩ (by decide) s32
  let s8   := ctStage q psi 8   ⟨16, rfl⟩ (by decide) s16
  let s4   := ctStage q psi 4   ⟨32, rfl⟩ (by decide) s8
  let s2   := ctStage q psi 2   ⟨64, rfl⟩ (by decide) s4
  ctStage q psi 1 ⟨128, rfl⟩ (by decide) s2

/-- Full 8-stage radix-2 256-point Gentleman–Sande inverse negacyclic NTT modulo `q`. -/
def intt256 (q psi inv256 : Nat) (b : Fin 256 → Nat) : Fin 256 → Nat :=
  let g1   := gsStage q psi 1   ⟨128, rfl⟩ (by decide) b
  let g2   := gsStage q psi 2   ⟨64, rfl⟩  (by decide) g1
  let g4   := gsStage q psi 4   ⟨32, rfl⟩  (by decide) g2
  let g8   := gsStage q psi 8   ⟨16, rfl⟩  (by decide) g4
  let g16  := gsStage q psi 16  ⟨8, rfl⟩   (by decide) g8
  let g32  := gsStage q psi 32  ⟨4, rfl⟩   (by decide) g16
  let g64  := gsStage q psi 64  ⟨2, rfl⟩   (by decide) g32
  let g128 := gsStage q psi 128 ⟨1, rfl⟩   (by decide) g64
  polyScaleMod q inv256 g128

def ntt256Q0 : (Fin 256 → Nat) → (Fin 256 → Nat) := ntt256 q0 psi0
def intt256Q0 : (Fin 256 → Nat) → (Fin 256 → Nat) := intt256 q0 psi0 inv256Q0
def ntt256Q1 : (Fin 256 → Nat) → (Fin 256 → Nat) := ntt256 q1 psi1
def intt256Q1 : (Fin 256 → Nat) → (Fin 256 → Nat) := intt256 q1 psi1 inv256Q1

private theorem polyScaleMod_comp (q c1 c2 : Nat) (a : Fin 256 → Nat) :
    polyScaleMod q c1 (polyScaleMod q c2 a) = polyScaleMod q ((c1 * c2) % q) a := by
  funext i
  unfold polyScaleMod
  rw [Nat.mod_mod, Nat.mul_mod c1, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
      Nat.mul_mod (c1 * c2), Nat.mod_mod, ← Nat.mul_mod]

private theorem polyScaleMod_one {q : Nat} (a : Fin 256 → Nat) (ha : ∀ i, a i < q) :
    polyScaleMod q 1 a = a := by
  funext i
  unfold polyScaleMod
  rw [Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (ha i)]

/-- Universal two-sided invertibility of the 256-point radix-2 negacyclic NTT modulo `q`. -/
theorem intt256_ntt256_eq {q psi inv256 : Nat} (hq : 1 < q)
    (hok : checkZetaInverses q psi = true)
    (hinv256 : (inv256 * 256) % q = 1)
    (a : Fin 256 → Nat) (ha : ∀ i, a i < q) :
    intt256 q psi inv256 (ntt256 q psi a) = a := by
  have hqp : 0 < q := by omega
  unfold intt256 ntt256
  dsimp only
  have h1   := gsStage_ctStage (len := 1)   hq hok ⟨128, rfl⟩ ⟨128, rfl⟩ (by decide)
  have h2   := gsStage_ctStage (len := 2)   hq hok ⟨64, rfl⟩  ⟨64, rfl⟩  (by decide)
  have h4   := gsStage_ctStage (len := 4)   hq hok ⟨32, rfl⟩  ⟨32, rfl⟩  (by decide)
  have h8   := gsStage_ctStage (len := 8)   hq hok ⟨16, rfl⟩  ⟨16, rfl⟩  (by decide)
  have h16  := gsStage_ctStage (len := 16)  hq hok ⟨8, rfl⟩   ⟨8, rfl⟩   (by decide)
  have h32  := gsStage_ctStage (len := 32)  hq hok ⟨4, rfl⟩   ⟨4, rfl⟩   (by decide)
  have h64  := gsStage_ctStage (len := 64)  hq hok ⟨2, rfl⟩   ⟨2, rfl⟩   (by decide)
  have h128 := gsStage_ctStage (len := 128) hq hok ⟨1, rfl⟩   ⟨1, rfl⟩   (by decide)
  change polyScaleMod q inv256 _ = a
  have asScale : ∀ f : Fin 256 → Nat, (fun i => (2 * (f i % q)) % q) = polyScaleMod q 2 f :=
    fun _ => rfl
  rw [h1, asScale, gsStage_scale hqp, h2, asScale, polyScaleMod_comp,
      gsStage_scale hqp, h4, asScale, polyScaleMod_comp,
      gsStage_scale hqp, h8, asScale, polyScaleMod_comp,
      gsStage_scale hqp, h16, asScale, polyScaleMod_comp,
      gsStage_scale hqp, h32, asScale, polyScaleMod_comp,
      gsStage_scale hqp, h64, asScale, polyScaleMod_comp,
      gsStage_scale hqp, h128, asScale, polyScaleMod_comp, polyScaleMod_comp]
  refine (congrArg (fun c => polyScaleMod q c a) (?_ : _ = (inv256 * 256) % q)).trans ?_
  · simp only [Nat.mul_mod_mod, Nat.mod_mul_mod]
    congr 1
    omega
  · rw [hinv256, polyScaleMod_one a ha]

theorem ntt256_intt256_eq {q psi inv256 : Nat} (hq : 1 < q)
    (hok : checkZetaInverses q psi = true)
    (hinv256 : (256 * inv256) % q = 1)
    (b : Fin 256 → Nat) (hb : ∀ i, b i < q) :
    ntt256 q psi (intt256 q psi inv256 b) = b := by
  have hqp : 0 < q := by omega
  unfold ntt256 intt256
  dsimp only
  have h128 := ctStage_gsStage (len := 128) hq hok ⟨1, rfl⟩   ⟨1, rfl⟩   (by decide)
  have h64  := ctStage_gsStage (len := 64)  hq hok ⟨2, rfl⟩   ⟨2, rfl⟩   (by decide)
  have h32  := ctStage_gsStage (len := 32)  hq hok ⟨4, rfl⟩   ⟨4, rfl⟩   (by decide)
  have h16  := ctStage_gsStage (len := 16)  hq hok ⟨8, rfl⟩   ⟨8, rfl⟩   (by decide)
  have h8   := ctStage_gsStage (len := 8)   hq hok ⟨16, rfl⟩  ⟨16, rfl⟩  (by decide)
  have h4   := ctStage_gsStage (len := 4)   hq hok ⟨32, rfl⟩  ⟨32, rfl⟩  (by decide)
  have h2   := ctStage_gsStage (len := 2)   hq hok ⟨64, rfl⟩  ⟨64, rfl⟩  (by decide)
  have h1   := ctStage_gsStage (len := 1)   hq hok ⟨128, rfl⟩ ⟨128, rfl⟩ (by decide)
  have asScale : ∀ f : Fin 256 → Nat, (fun i => (2 * (f i % q)) % q) = polyScaleMod q 2 f :=
    fun _ => rfl
  rw [ctStage_scale hqp, h128, asScale, polyScaleMod_comp,
      ctStage_scale hqp, h64, asScale, polyScaleMod_comp,
      ctStage_scale hqp, h32, asScale, polyScaleMod_comp,
      ctStage_scale hqp, h16, asScale, polyScaleMod_comp,
      ctStage_scale hqp, h8, asScale, polyScaleMod_comp,
      ctStage_scale hqp, h4, asScale, polyScaleMod_comp,
      ctStage_scale hqp, h2, asScale, polyScaleMod_comp,
      ctStage_scale hqp, h1, asScale, polyScaleMod_comp]
  have h256_mod : (((((((((inv256 * 2) % q) * 2) % q * 2) % q * 2) % q * 2) % q * 2) % q * 2) % q * 2) % q =
      (256 * inv256) % q := by
    simp only [Nat.mod_mul_mod]
    rw [Nat.mul_comm inv256 2]
    have : 2 * inv256 * 2 * 2 * 2 * 2 * 2 * 2 * 2 = 256 * inv256 := by omega
    rw [this]
  rw [h256_mod, hinv256, polyScaleMod_one b hb]

theorem ntt256_add {q psi : Nat} (hq : 0 < q) (a1 a2 : Fin 256 → Nat) :
    ntt256 q psi (polyAddMod q a1 a2) = polyAddMod q (ntt256 q psi a1) (ntt256 q psi a2) := by
  unfold ntt256
  simp only [ctStage_add hq]

theorem intt256_add {q psi inv256 : Nat} (hq : 0 < q) (b1 b2 : Fin 256 → Nat) :
    intt256 q psi inv256 (polyAddMod q b1 b2) =
      polyAddMod q (intt256 q psi inv256 b1) (intt256 q psi inv256 b2) := by
  unfold intt256
  simp only [gsStage_add hq]
  funext i
  unfold polyScaleMod polyAddMod
  dsimp only
  rw [Nat.mod_mod]
  exact mul_add_mod_distrib inv256 _ _ q

theorem intt256Q0_ntt256Q0 (a : Fin 256 → Nat) (ha : ∀ i, a i < q0) :
    intt256Q0 (ntt256Q0 a) = a :=
  intt256_ntt256_eq (by unfold q0; omega) zetasQ0_valid
    (by rw [Nat.mul_comm]; exact inv256_spec.1) a ha

theorem ntt256Q0_intt256Q0 (b : Fin 256 → Nat) (hb : ∀ i, b i < q0) :
    ntt256Q0 (intt256Q0 b) = b :=
  ntt256_intt256_eq (by unfold q0; omega) zetasQ0_valid inv256_spec.1 b hb

theorem intt256Q1_ntt256Q1 (a : Fin 256 → Nat) (ha : ∀ i, a i < q1) :
    intt256Q1 (ntt256Q1 a) = a :=
  intt256_ntt256_eq (by unfold q1; omega) zetasQ1_valid
    (by rw [Nat.mul_comm]; exact inv256_spec.2) a ha

theorem ntt256Q1_intt256Q1 (b : Fin 256 → Nat) (hb : ∀ i, b i < q1) :
    ntt256Q1 (intt256Q1 b) = b :=
  ntt256_intt256_eq (by unfold q1; omega) zetasQ1_valid inv256_spec.2 b hb

/-- Bit-exact KAT agreement with `panzk_zkvm::solana_squared::flow_curve::tests::crt_ntt_roundtrip_negacyclic_convolution_and_lean_kat`. -/
theorem rust_ntt_kat_agreement :
    let a0 : Fin 256 → Nat := fun i => (17 * i.val * i.val + 5 * i.val + 3) % q0
    let a1 : Fin 256 → Nat := fun i => (17 * i.val * i.val + 5 * i.val + 3) % q1
    ntt256Q0 a0 ⟨0, by decide⟩ = 933438932959405866 ∧
    ntt256Q0 a0 ⟨1, by decide⟩ = 1483459353827318404 ∧
    ntt256Q1 a1 ⟨0, by decide⟩ = 266190237862487250 ∧
    ntt256Q1 a1 ⟨1, by decide⟩ = 2245139251867000032 := by
  decide +kernel

/-! ### Two-Prime CRT Ring `R_q = R_{Q0} × R_{Q1}` Operations -/

/-- Element of `R_{Q0} × R_{Q1}` (`256` pairs of residues `(r0, r1)`). -/
abbrev CrtPoly := Fin 256 → Nat × Nat

def CrtPoly.Canonical (p : CrtPoly) : Prop :=
  ∀ i : Fin 256, (p i).1 < q0 ∧ (p i).2 < q1

def crtZero : CrtPoly := fun _ => (0, 0)

def crtAdd (a b : CrtPoly) : CrtPoly :=
  fun i => (((a i).1 + (b i).1) % q0, ((a i).2 + (b i).2) % q1)

def crtSub (a b : CrtPoly) : CrtPoly :=
  fun i => (((a i).1 % q0 + q0 - (b i).1 % q0) % q0, ((a i).2 % q1 + q1 - (b i).2 % q1) % q1)

def crtPointwiseMul (a b : CrtPoly) : CrtPoly :=
  fun i => (((a i).1 * (b i).1) % q0, ((a i).2 * (b i).2) % q1)

def crtNtt256 (p : CrtPoly) : CrtPoly :=
  let n0 := ntt256Q0 (fun i => (p i).1)
  let n1 := ntt256Q1 (fun i => (p i).2)
  fun i => (n0 i, n1 i)

def crtIntt256 (p : CrtPoly) : CrtPoly :=
  let n0 := intt256Q0 (fun i => (p i).1)
  let n1 := intt256Q1 (fun i => (p i).2)
  fun i => (n0 i, n1 i)

private theorem ctStage_lt {q psi len : Nat} (hq : 0 < q)
    (hdiv : (2 * len) ∣ 256) (hpos : 0 < len)
    (a : Fin 256 → Nat) (i : Fin 256) : ctStage q psi len hdiv hpos a i < q := by
  unfold ctStage
  dsimp only
  split <;> exact Nat.mod_lt _ hq

theorem crtNtt256_canonical (p : CrtPoly) : (crtNtt256 p).Canonical := by
  intro i
  unfold crtNtt256 ntt256Q0 ntt256Q1 ntt256
  dsimp only
  constructor
  · exact ctStage_lt (by unfold q0; omega) _ _ _ i
  · exact ctStage_lt (by unfold q1; omega) _ _ _ i

theorem crtIntt256_canonical (p : CrtPoly) : (crtIntt256 p).Canonical := by
  intro i
  unfold crtIntt256 intt256Q0 intt256Q1 intt256 polyScaleMod
  exact ⟨Nat.mod_lt _ (by unfold q0; omega), Nat.mod_lt _ (by unfold q1; omega)⟩

theorem crtIntt256_crtNtt256 (p : CrtPoly) (hp : p.Canonical) :
    crtIntt256 (crtNtt256 p) = p := by
  unfold crtIntt256 crtNtt256
  dsimp only
  rw [intt256Q0_ntt256Q0 _ (fun i => (hp i).1), intt256Q1_ntt256Q1 _ (fun i => (hp i).2)]

theorem crtNtt256_crtIntt256 (p : CrtPoly) (hp : p.Canonical) :
    crtNtt256 (crtIntt256 p) = p := by
  unfold crtNtt256 crtIntt256
  dsimp only
  rw [ntt256Q0_intt256Q0 _ (fun i => (hp i).1), ntt256Q1_intt256Q1 _ (fun i => (hp i).2)]

theorem crtNtt256_add (a b : CrtPoly) :
    crtNtt256 (crtAdd a b) = crtAdd (crtNtt256 a) (crtNtt256 b) := by
  have h0 := ntt256_add (q := q0) (psi := psi0) (by unfold q0; omega) (fun i => (a i).1) (fun i => (b i).1)
  have h1 := ntt256_add (q := q1) (psi := psi1) (by unfold q1; omega) (fun i => (a i).2) (fun i => (b i).2)
  funext i
  exact Prod.ext (congrFun h0 i) (congrFun h1 i)

theorem crtIntt256_add (a b : CrtPoly) :
    crtIntt256 (crtAdd a b) = crtAdd (crtIntt256 a) (crtIntt256 b) := by
  have h0 := intt256_add (q := q0) (psi := psi0) (inv256 := inv256Q0) (by unfold q0; omega)
    (fun i => (a i).1) (fun i => (b i).1)
  have h1 := intt256_add (q := q1) (psi := psi1) (inv256 := inv256Q1) (by unfold q1; omega)
    (fun i => (a i).2) (fun i => (b i).2)
  funext i
  exact Prod.ext (congrFun h0 i) (congrFun h1 i)

/-! ## 3. Rank-`flowRank` Hint-MLWE Encryption, 26-NTT `Pool5Spend` Hook & Batch Summation -/

/-- Module-LWE rank `k = 25` (`N_lat = 25 * 256 = 6,400`, `>= 134.2b` Chailloux-Loyer PQ /
    `138.3b` `0.265β` PQ / `152.4b` classical Core-SVP MLWE security at `log₂ Q ≈ 121.99`). -/
def flowRank : Nat := 25

/-- Rank-`k` vector over `R_q`. -/
abbrev CrtVec (k : Nat) := Fin k → CrtPoly

/-- Rank-`25` Hint-MLWE vector over `R_q` (`k = flowRank = 25`). -/
abbrev CrtVecFlow := CrtVec flowRank

/-- Modular sum of `f : Fin n → Nat` modulo `q`. -/
def sumFinMod (q : Nat) : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => (sumFinMod q n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩) % q

private theorem sumFinMod_lt {q : Nat} (hq : 0 < q) : ∀ (n : Nat) (f : Fin n → Nat),
    sumFinMod q n f < q
  | 0, _ => hq
  | _ + 1, _ => Nat.mod_lt _ hq

private theorem sumFinMod_zero (q : Nat) : ∀ n : Nat, sumFinMod q n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by simp [sumFinMod, sumFinMod_zero q n]

private theorem sumFinMod_mod (q : Nat) : ∀ (n : Nat) (f : Fin n → Nat),
    sumFinMod q n (fun i => f i % q) = sumFinMod q n f
  | 0, _ => rfl
  | n + 1, f => by
    simp only [sumFinMod]
    rw [sumFinMod_mod q n (fun i => f i.castSucc), Nat.add_mod_mod]

private theorem sumFinMod_congr (q : Nat) : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i % q = g i % q) → sumFinMod q n f = sumFinMod q n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [sumFinMod]
    rw [sumFinMod_congr q (fun i => h i.castSucc), Nat.add_mod, h ⟨n, Nat.lt_succ_self n⟩, ← Nat.add_mod]

private theorem sumFinMod_add (q : Nat) : ∀ (n : Nat) (f g : Fin n → Nat),
    sumFinMod q n (fun i => f i + g i) = (sumFinMod q n f + sumFinMod q n g) % q
  | 0, _, _ => by simp [sumFinMod]
  | n + 1, f, g => by
    simp only [sumFinMod]
    rw [sumFinMod_add q n (fun i => f i.castSucc) (fun i => g i.castSucc)]
    simp only [Nat.mod_add_mod, Nat.add_mod_mod]
    congr 1; omega

private theorem sumFinMod_mul_left (q c : Nat) : ∀ (n : Nat) (f : Fin n → Nat),
    sumFinMod q n (fun i => c * f i) = (c * sumFinMod q n f) % q
  | 0, _ => by simp [sumFinMod]
  | n + 1, f => by
    simp only [sumFinMod]
    rw [sumFinMod_mul_left q c n (fun i => f i.castSucc)]
    rw [mul_mod_right, Nat.mul_add, Nat.mod_add_mod]

private theorem sumFinMod_mul_right (q c : Nat) (n : Nat) (f : Fin n → Nat) :
    sumFinMod q n (fun i => f i * c) = (sumFinMod q n f * c) % q := by
  have h1 : (fun i => f i * c) = (fun i => c * f i) := funext fun i => Nat.mul_comm _ _
  rw [h1, sumFinMod_mul_left, Nat.mul_comm]

private theorem sumFinMod_swap (q : Nat) : ∀ (m n : Nat) (F : Fin m → Fin n → Nat),
    sumFinMod q m (fun i => sumFinMod q n (fun j => F i j)) =
      sumFinMod q n (fun j => sumFinMod q m (fun i => F i j))
  | 0, n, _ => (sumFinMod_zero q n).symm
  | m + 1, n, F => by
    simp only [sumFinMod]
    rw [sumFinMod_swap q m n (fun i j => F i.castSucc j)]
    rw [← sumFinMod_add q n]
    exact (sumFinMod_mod q n _).symm

/-- Modular inner product over `Fin k`. -/
def dotMod (q k : Nat) (u v : Fin k → Nat) : Nat :=
  sumFinMod q k (fun i => u i * v i)

/-- Inner product `⟨u, v⟩` in `R_{Q0} × R_{Q1}` over arbitrary rank `k`. -/
def crtDot {k : Nat} (u v : CrtVec k) : CrtPoly :=
  fun idx =>
    (dotMod q0 k (fun i => (u i idx).1) (fun i => (v i idx).1),
     dotMod q1 k (fun i => (u i idx).2) (fun i => (v i idx).2))

/-- Matrix-vector product `Â · r̂` in NTT domain (`k` NTT inner products). -/
def crtMatVec {k : Nat} (aHat : Fin k → CrtVec k) (rHat : CrtVec k) : CrtVec k :=
  fun i => crtDot (aHat i) rHat

/-- Transpose matrix-vector product `Âᵀ · ŝ` in NTT domain. -/
def crtMatTransposeVec {k : Nat} (aHat : Fin k → CrtVec k) (sHat : CrtVec k) : CrtVec k :=
  fun j => crtDot (fun i => aHat i j) sHat

theorem crtDot_canonical {k : Nat} (u v : CrtVec k) : (crtDot u v).Canonical := fun _ =>
  ⟨sumFinMod_lt (by unfold q0; omega) k _, sumFinMod_lt (by unfold q1; omega) k _⟩

private theorem mod_transpose (q k : Nat)
    (A : Fin k → Fin k → Nat) (s r : Fin k → Nat) :
    dotMod q k s (fun i => dotMod q k (A i) r) =
      dotMod q k (fun j => dotMod q k (fun i => A i j) s) r := by
  unfold dotMod
  have hL : sumFinMod q k (fun i => s i * sumFinMod q k (fun j => A i j * r j)) =
      sumFinMod q k (fun i => sumFinMod q k (fun j => s i * (A i j * r j))) :=
    sumFinMod_congr q fun i => by rw [sumFinMod_mul_left, Nat.mod_mod]
  have hR : sumFinMod q k (fun j => sumFinMod q k (fun i => A i j * s i) * r j) =
      sumFinMod q k (fun j => sumFinMod q k (fun i => (A i j * s i) * r j)) :=
    sumFinMod_congr q fun j => by rw [sumFinMod_mul_right, Nat.mod_mod]
  rw [hL, hR, sumFinMod_swap]
  refine sumFinMod_congr q fun j => congrArg (· % q) ?_
  exact sumFinMod_congr q fun i => by
    rw [← Nat.mul_assoc, Nat.mul_comm (s i) (A i j)]

/-- Exact rank-`k` NTT transpose adjoint identity: `⟨ŝ, Â · r̂⟩ = ⟨Âᵀ · ŝ, r̂⟩` in `R_{Q0} × R_{Q1}`. -/
theorem crtDot_matVec_eq_transpose {k : Nat} (aHat : Fin k → CrtVec k) (sHat rHat : CrtVec k) :
    crtDot sHat (crtMatVec aHat rHat) = crtDot (crtMatTransposeVec aHat sHat) rHat := by
  funext idx
  apply Prod.ext
  · exact mod_transpose q0 k (fun i j => (aHat i j idx).1) (fun i => (sHat i idx).1) (fun j => (rHat j idx).1)
  · exact mod_transpose q1 k (fun i j => (aHat i j idx).2) (fun i => (sHat i idx).2) (fun j => (rHat j idx).2)

/-- Step-delta schedule over `128` buy ticks (`0..127`) and `128` sell ticks (`128..255`). -/
structure FlowStepSchedule where
  buySteps : Fin 128 → Nat
  sellSteps : Fin 128 → Nat

def sumTicks (f : Fin 128 → Nat) : Nat :=
  (List.finRange 128).foldl (fun acc t => acc + f t) 0

/-- Scaled plaintext polynomial `Δ · δ_o` in `R_{Q0} × R_{Q1}`. -/
def encodeScaledSchedule (sched : FlowStepSchedule) : CrtPoly :=
  fun i =>
    let v := if h : i.val < 128 then sched.buySteps ⟨i.val, h⟩ else sched.sellSteps ⟨i.val - 128, by omega⟩
    ((flowDelta * v) % q0, (flowDelta * v) % q1)

def encodeIntPoly (e : Fin 256 → Int) : CrtPoly :=
  fun i =>
    let r0 := ((e i) % (q0 : Int)).toNat
    let r1 := ((e i) % (q1 : Int)).toNat
    (r0, r1)

def IntNormLe (B : Nat) (e : Fin 256 → Int) : Prop :=
  ∀ i : Fin 256, (e i).natAbs ≤ B

/-- Funded `DRGPOOL5` escrow opening bound to a `FlowStepSchedule`. -/
structure EscrowNoteOpening where
  asset : List (BitVec 64)
  amount : BitVec 64
  owner : List (BitVec 64)
  appTag : List (BitVec 64)
  salt : List (BitVec 64)

/-- **26-NTT `Pool5Spend` Relation (`FlowOrderNttSat`)**:
    Evaluates the `flowRank` (`25`) matrix-row NTT products `Â_i · r̂_o` and `1` inner-product NTT
    `⟨b̂_agg, r̂_o⟩`, verifies `note5Commit` matches `escrowCm`, checks funded collateral cover for
    both buy and sell step totals, and bounds `(r_o, etilde_1, etilde_2)`. -/
structure FlowOrderNttSat
    (aHat : Fin flowRank → CrtVecFlow)
    (bAggHat : CrtVecFlow)
    (collateralPerLot : Nat)
    (expectedAppTag : FlowStepSchedule → List (BitVec 64))
    (escrowCm : List (BitVec 64))
    (uDecomp : CrtVecFlow)
    (wDecomp : CrtPoly)
    (rRaw : Fin flowRank → Fin 256 → Int)
    (e1Tilde : Fin flowRank → Fin 256 → Int)
    (e2Tilde : Fin 256 → Int)
    (sched : FlowStepSchedule)
    (note : EscrowNoteOpening) : Prop where
  cm_eq : note5Commit note.asset note.amount note.owner note.appTag note.salt = escrowCm
  app_tag_eq : note.appTag = expectedAppTag sched
  buy_funded : sumTicks sched.buySteps * collateralPerLot ≤ note.amount.toNat
  sell_funded : sumTicks sched.sellSteps * collateralPerLot ≤ note.amount.toNat
  r_short : ∀ k : Fin flowRank, IntNormLe 4 (rRaw k)
  e1_short : ∀ k : Fin flowRank, IntNormLe (4 + 2 ^ 15) (e1Tilde k)
  e2_short : IntNormLe (4 + 2 ^ 17) e2Tilde
  u_ntt_rel :
    let rHat : CrtVecFlow := fun k => crtNtt256 (encodeIntPoly (rRaw k))
    ∀ i : Fin flowRank, uDecomp i = crtAdd (crtIntt256 (crtMatVec aHat rHat i)) (encodeIntPoly (e1Tilde i))
  w_ntt_rel :
    let rHat : CrtVecFlow := fun k => crtNtt256 (encodeIntPoly (rRaw k))
    wDecomp = crtAdd (crtAdd (crtIntt256 (crtDot bAggHat rHat)) (encodeIntPoly e2Tilde))
                     (encodeScaledSchedule sched)

theorem intNormLe_of_range {B : Nat} {e : Fin 256 → Int} (lo : ∀ i, -(B : Int) ≤ e i) (hi : ∀ i, e i ≤ B) : IntNormLe B e :=
  fun i => by have := lo i; have := hi i; omega

/-- The NTT formulas satisfy the relation given the funding and noise bounds. -/
theorem flowOrderNttSat_of_formulas (aHat : Fin flowRank → CrtVecFlow) (bAggHat : CrtVecFlow) (collateralPerLot : Nat)
    (expectedAppTag : FlowStepSchedule → List (BitVec 64)) (rRaw e1Tilde : Fin flowRank → Fin 256 → Int) (e2Tilde : Fin 256 → Int)
    (sched : FlowStepSchedule) (asset owner salt : List (BitVec 64)) (amount : BitVec 64)
    (buy : sumTicks sched.buySteps * collateralPerLot ≤ amount.toNat) (sell : sumTicks sched.sellSteps * collateralPerLot ≤ amount.toNat)
    (hr : ∀ k, IntNormLe 4 (rRaw k)) (h1 : ∀ k, IntNormLe (4 + 2 ^ 15) (e1Tilde k)) (h2 : IntNormLe (4 + 2 ^ 17) e2Tilde) :
    let rHat : CrtVecFlow := fun k => crtNtt256 (encodeIntPoly (rRaw k))
    FlowOrderNttSat aHat bAggHat collateralPerLot expectedAppTag (note5Commit asset amount owner (expectedAppTag sched) salt)
      (fun i => crtAdd (crtIntt256 (crtMatVec aHat rHat i)) (encodeIntPoly (e1Tilde i)))
      (crtAdd (crtAdd (crtIntt256 (crtDot bAggHat rHat)) (encodeIntPoly e2Tilde)) (encodeScaledSchedule sched))
      rRaw e1Tilde e2Tilde sched ⟨asset, amount, owner, expectedAppTag sched, salt⟩ :=
  ⟨rfl, rfl, buy, sell, hr, h1, h2, fun _ => rfl, rfl⟩

/-- Construct the public commitment and ciphertext in Lean, checking the opening,
funding and coefficient bounds before returning them. -/
def makeFlowOrderNtt (aHat : Fin flowRank → CrtVecFlow) (bAggHat : CrtVecFlow) (collateralPerLot : Nat)
    (expectedAppTag : FlowStepSchedule → List (BitVec 64)) (rRaw e1Tilde : Fin flowRank → Fin 256 → Int)
    (e2Tilde : Fin 256 → Int) (sched : FlowStepSchedule) (note : EscrowNoteOpening) :
    Option (List (BitVec 64) × CrtVecFlow × CrtPoly) :=
  if note.appTag = expectedAppTag sched ∧
      sumTicks sched.buySteps * collateralPerLot ≤ note.amount.toNat ∧
      sumTicks sched.sellSteps * collateralPerLot ≤ note.amount.toNat ∧
      (∀ k i, (rRaw k i).natAbs ≤ 4) ∧ (∀ k i, (e1Tilde k i).natAbs ≤ 4 + 2 ^ 15) ∧
      (∀ i, (e2Tilde i).natAbs ≤ 4 + 2 ^ 17) then
    let rHat : CrtVecFlow := fun k => crtNtt256 (encodeIntPoly (rRaw k))
    some (note5Commit note.asset note.amount note.owner note.appTag note.salt,
      fun i => crtAdd (crtIntt256 (crtMatVec aHat rHat i)) (encodeIntPoly (e1Tilde i)),
      crtAdd (crtAdd (crtIntt256 (crtDot bAggHat rHat)) (encodeIntPoly e2Tilde)) (encodeScaledSchedule sched))
  else none

/-- For fixed private inputs the Lean constructor returns precisely the satisfying
public outputs. This statement concerns the Lean computation alone. -/
theorem flowOrderNttSat_complete (aHat : Fin flowRank → CrtVecFlow) (bAggHat : CrtVecFlow) (collateralPerLot : Nat)
    (expectedAppTag : FlowStepSchedule → List (BitVec 64)) (rRaw e1Tilde : Fin flowRank → Fin 256 → Int)
    (e2Tilde : Fin 256 → Int) (sched : FlowStepSchedule) (note : EscrowNoteOpening)
    (cm : List (BitVec 64)) (u : CrtVecFlow) (w : CrtPoly) :
    makeFlowOrderNtt aHat bAggHat collateralPerLot expectedAppTag rRaw e1Tilde e2Tilde sched note = some (cm, u, w) ↔
      FlowOrderNttSat aHat bAggHat collateralPerLot expectedAppTag cm u w rRaw e1Tilde e2Tilde sched note := by
  unfold makeFlowOrderNtt
  split
  · next ok =>
    obtain ⟨tag, buy, sell, hr, h1, h2⟩ := ok
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, tag, buy, sell, hr, h1, h2, fun _ => rfl, rfl⟩
    · intro sat
      exact ⟨sat.cm_eq, (funext sat.u_ntt_rel).symm, sat.w_ntt_rel.symm⟩
  · next bad =>
    constructor
    · intro e; cases e
    · intro sat
      exact False.elim (bad ⟨sat.app_tag_eq, sat.buy_funded, sat.sell_funded, sat.r_short, sat.e1_short, sat.e2_short⟩)

/-- Every correctly tagged, funded opening admits a successful execution. In
particular the caller need not supply a proof that a short witness exists.
Zero coefficients serve only as an existence witness here. -/
theorem funded_order_constructible
    (aHat : Fin flowRank → CrtVecFlow) (bAggHat : CrtVecFlow) (collateralPerLot : Nat)
    (expectedAppTag : FlowStepSchedule → List (BitVec 64)) (sched : FlowStepSchedule)
    (note : EscrowNoteOpening) (tag : note.appTag = expectedAppTag sched)
    (buy : sumTicks sched.buySteps * collateralPerLot ≤ note.amount.toNat)
    (sell : sumTicks sched.sellSteps * collateralPerLot ≤ note.amount.toNat) :
    ∃ cm u w, makeFlowOrderNtt aHat bAggHat collateralPerLot expectedAppTag
        (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) sched note = some (cm, u, w) ∧
      FlowOrderNttSat aHat bAggHat collateralPerLot expectedAppTag cm u w
        (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) sched note := by
  have sat := flowOrderNttSat_of_formulas aHat bAggHat collateralPerLot expectedAppTag
    (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) sched note.asset note.owner note.salt
    note.amount buy sell (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
  rw [← tag] at sat
  exact ⟨_, _, _, (flowOrderNttSat_complete _ _ _ _ _ _ _ _ _ _ _ _).mpr sat, sat⟩

/-- Keeping the constructor's ciphertext and opening while replacing the
commitment fails the relation, even with all the original short witnesses. -/
#tooth changed_commitment_refused :
    ∀ {a : Fin flowRank → CrtVecFlow} {b : CrtVecFlow} {price : Nat}
      {tag : FlowStepSchedule → List (BitVec 64)} {r e₁ : Fin flowRank → Fin 256 → Int}
      {e₂ : Fin 256 → Int} {s : FlowStepSchedule} {n : EscrowNoteOpening}
      {cm cm' : List (BitVec 64)} {u : CrtVecFlow} {w : CrtPoly},
    makeFlowOrderNtt a b price tag r e₁ e₂ s n = some (cm, u, w) → cm ≠ cm' →
      ¬ FlowOrderNttSat a b price tag cm' u w r e₁ e₂ s n := by
  intro a b price tag r e₁ e₂ s n cm cm' u w built changed sat
  have orig := (flowOrderNttSat_complete _ _ _ _ _ _ _ _ _ _ _ _).mp built
  exact changed (orig.cm_eq.symm.trans sat.cm_eq)

theorem crtDot_add_right {k : Nat} (u v1 v2 : CrtVec k) :
    crtDot u (fun i => crtAdd (v1 i) (v2 i)) = crtAdd (crtDot u v1) (crtDot u v2) := by
  funext idx
  unfold crtDot crtAdd dotMod
  apply Prod.ext
  · dsimp only
    rw [← sumFinMod_add]
    exact sumFinMod_congr q0 fun i => by rw [mul_mod_right, Nat.mul_add]
  · dsimp only
    rw [← sumFinMod_add]
    exact sumFinMod_congr q1 fun i => by rw [mul_mod_right, Nat.mul_add]

theorem crtDot_add_left {k : Nat} (u1 u2 v : CrtVec k) :
    crtDot (fun i => crtAdd (u1 i) (u2 i)) v = crtAdd (crtDot u1 v) (crtDot u2 v) := by
  funext idx
  unfold crtDot crtAdd dotMod
  apply Prod.ext
  · dsimp only
    rw [← sumFinMod_add]
    exact sumFinMod_congr q0 fun i => by rw [mul_mod_left, Nat.add_mul]
  · dsimp only
    rw [← sumFinMod_add]
    exact sumFinMod_congr q1 fun i => by rw [mul_mod_left, Nat.add_mul]

/-- **26-NTT `Pool5Spend` Binding Soundness (`flowOrderNttSat_sound`)**:
    When `b̂_agg = Âᵀ · ŝ + ê_pk` at rank `k = flowRank = 25`, every order satisfying
    `FlowOrderNttSat` is backed by a funded `note5Commit` escrow note AND satisfies the exact
    Module-LWE cancellation law
    `w_o = sᵀ u_o + (⟨e_pk, r_o⟩ + etilde_2 - ⟨s, etilde_1⟩) + Δ · δ_o` (stated addition-positively
    as `w_o + ⟨s, etilde_1⟩ = sᵀ u_o + ⟨e_pk, r_o⟩ + etilde_2 + Δ · δ_o` in `R_{Q0} × R_{Q1}`),
    preventing malformed-vector batch poisoning in `O(1)` constraints independent of `N`. -/
theorem flowOrderNttSat_sound
    (aHat : Fin flowRank → CrtVecFlow)
    (sHat ePkHat : CrtVecFlow)
    (collateralPerLot : Nat)
    (expectedAppTag : FlowStepSchedule → List (BitVec 64))
    (escrowCm : List (BitVec 64))
    (uDecomp : CrtVecFlow)
    (wDecomp : CrtPoly)
    (rRaw : Fin flowRank → Fin 256 → Int)
    (e1Tilde : Fin flowRank → Fin 256 → Int)
    (e2Tilde : Fin 256 → Int)
    (sched : FlowStepSchedule)
    (note : EscrowNoteOpening)
    (hsat : FlowOrderNttSat aHat (fun j => crtAdd (crtMatTransposeVec aHat sHat j) (ePkHat j))
      collateralPerLot expectedAppTag escrowCm uDecomp wDecomp rRaw e1Tilde e2Tilde sched note) :
    let rHat : CrtVecFlow := fun k => crtNtt256 (encodeIntPoly (rRaw k))
    let e1Hat : CrtVecFlow := fun k => crtNtt256 (encodeIntPoly (e1Tilde k))
    let uHat : CrtVecFlow := fun k => crtNtt256 (uDecomp k)
    note5Commit note.asset note.amount note.owner note.appTag note.salt = escrowCm ∧
    sumTicks sched.buySteps * collateralPerLot ≤ note.amount.toNat ∧
    sumTicks sched.sellSteps * collateralPerLot ≤ note.amount.toNat ∧
    crtAdd wDecomp (crtIntt256 (crtDot sHat e1Hat)) =
      crtAdd (crtIntt256 (crtDot sHat uHat))
             (crtAdd (crtAdd (crtIntt256 (crtDot ePkHat rHat)) (encodeIntPoly e2Tilde))
                     (encodeScaledSchedule sched)) := by
  intro rHat e1Hat uHat
  refine ⟨hsat.cm_eq, hsat.buy_funded, hsat.sell_funded, ?_⟩
  have huHat_eq : ∀ i : Fin flowRank, uHat i = crtAdd (crtMatVec aHat rHat i) (e1Hat i) := by
    intro i
    dsimp only [uHat, e1Hat]
    rw [hsat.u_ntt_rel i, crtNtt256_add, crtNtt256_crtIntt256]
    exact crtDot_canonical (aHat i) rHat
  have hsDotU : crtDot sHat uHat =
      crtAdd (crtDot (crtMatTransposeVec aHat sHat) rHat) (crtDot sHat e1Hat) := by
    have hfun : uHat = fun i => crtAdd (crtMatVec aHat rHat i) (e1Hat i) := funext huHat_eq
    rw [hfun, crtDot_add_right, crtDot_matVec_eq_transpose]
  have hbDotR : crtDot (fun j => crtAdd (crtMatTransposeVec aHat sHat j) (ePkHat j)) rHat =
      crtAdd (crtDot (crtMatTransposeVec aHat sHat) rHat) (crtDot ePkHat rHat) :=
    crtDot_add_left _ _ _
  rw [hsat.w_ntt_rel, hbDotR, hsDotU, crtIntt256_add, crtIntt256_add]
  funext idx
  unfold crtAdd
  dsimp only
  apply Prod.ext
  · simp only [Nat.add_mod_mod, Nat.mod_add_mod]; congr 1; omega
  · simp only [Nat.add_mod_mod, Nat.mod_add_mod]; congr 1; omega

/-! ## 4. Homomorphic Summation Linearity, Exact Rounding & Prefix-Sum Demand/Supply Curves -/

/-- Sum a batch of CRT polynomials. -/
def crtSumBatch : List CrtPoly → CrtPoly
  | [] => crtZero
  | p :: ps => crtAdd p (crtSumBatch ps)

/-- Sum a batch of `FlowStepSchedule`s coefficient-by-coefficient. -/
def sumSchedules : List FlowStepSchedule → FlowStepSchedule
  | [] => ⟨fun _ => 0, fun _ => 0⟩
  | s :: ss =>
    let rest := sumSchedules ss
    ⟨fun t => s.buySteps t + rest.buySteps t, fun t => s.sellSteps t + rest.sellSteps t⟩

/-- **Homomorphic Batch Summation Linearity (`encodeScaledSchedule_sum_linear`)**:
    Summing encoded scaled step schedules in `R_{Q0} × R_{Q1}` equals the encoding of the summed
    step schedules across arbitrarily many orders in a batch. -/
theorem encodeScaledSchedule_sum_linear : ∀ (orders : List FlowStepSchedule),
    crtSumBatch (orders.map encodeScaledSchedule) = encodeScaledSchedule (sumSchedules orders)
  | [] => by
    funext i
    unfold crtSumBatch crtZero encodeScaledSchedule sumSchedules
    dsimp only
    split <;> simp
  | s :: ss => by
    rw [List.map_cons, crtSumBatch, encodeScaledSchedule_sum_linear ss]
    have hs : sumSchedules (s :: ss) =
        ⟨fun t => s.buySteps t + (sumSchedules ss).buySteps t,
         fun t => s.sellSteps t + (sumSchedules ss).sellSteps t⟩ := rfl
    rw [hs]
    funext i
    unfold crtAdd encodeScaledSchedule
    dsimp only
    by_cases h : i.val < 128
    · simp only [h, dite_true]
      apply Prod.ext <;> dsimp only <;> rw [Nat.mul_add, ← Nat.add_mod]
    · simp only [h, dite_false]
      apply Prod.ext <;> dsimp only <;> rw [Nat.mul_add, ← Nat.add_mod]

/-- Exact nearest-multiple rounding `(Δ · M + E + Δ/2) / Δ = M` when `|E| < Δ / 2`. -/
def roundDeltaInt (val : Int) : Int :=
  (val + (flowDelta / 2 : Nat)) / (flowDelta : Int)

theorem roundDelta_exact_of_noise_lt_half (m : Nat) (err : Int)
    (hlo : -((flowDelta / 2 : Nat) : Int) ≤ err)
    (hhi : err < ((flowDelta / 2 : Nat) : Int)) :
    roundDeltaInt ((flowDelta : Int) * (m : Int) + err) = (m : Int) := by
  unfold roundDeltaInt
  have hD : (flowDelta : Nat) = 2 * (flowDelta / 2) := by
    unfold flowDelta; decide
  have hrem_nn : 0 ≤ err + ((flowDelta / 2 : Nat) : Int) := by omega
  have hrem_lt : err + ((flowDelta / 2 : Nat) : Int) < (flowDelta : Int) := by omega
  have hrewrite : (flowDelta : Int) * (m : Int) + err + ((flowDelta / 2 : Nat) : Int) =
      (err + ((flowDelta / 2 : Nat) : Int)) + (flowDelta : Int) * (m : Int) := by omega
  rw [hrewrite, Int.add_mul_ediv_left _ _ (by unfold flowDelta; decide),
      Int.ediv_eq_zero_of_lt hrem_nn hrem_lt, Int.zero_add]

/-- A coefficient of either inner product has `flowRank * 256` signed products.
`s` and `pk` bound the secret and public-key error in the coefficient domain. -/
def orderNoiseBound (s pk r e₁ e₂ : Nat) : Nat :=
  flowRank * (256 * (pk * r)) + e₂ + flowRank * (256 * (s * e₁))

theorem natAbs_sum_map_le {α : Type} (xs : List α) (f : α → Int) (C : Nat)
    (h : ∀ x ∈ xs, (f x).natAbs ≤ C) : (xs.map f).sum.natAbs ≤ xs.length * C := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The combined flood is subtracted once, after summing the orders. The strict
budget keeps both signs away from a rounding tie. -/
theorem batchNoise_roundDelta {α : Type} (orders : List α) (noise : α → Int) (flood : Int)
    {B C F : Nat} (count : orders.length ≤ B)
    (short : ∀ o ∈ orders, (noise o).natAbs ≤ C) (hf : flood.natAbs ≤ F)
    (budget : B * C + F < flowDelta / 2) :
    let err := (orders.map noise).sum - flood
    err.natAbs < flowDelta / 2 ∧
      ∀ m : Nat, roundDeltaInt ((flowDelta : Int) * m + err) = (m : Int) := by
  intro err
  have h := Nat.le_trans (natAbs_sum_map_le orders noise C short) (Nat.mul_le_mul_right C count)
  have small : err.natAbs < flowDelta / 2 := by unfold err; omega
  exact ⟨small, fun m => roundDelta_exact_of_noise_lt_half m err (by omega) (by omega)⟩

/-- `FlowKeyDeal::deal_seeded` adds up to 2048 dealers' short keys.
Even the wider admission cuts fit `FLOW_MAX_DECRYPT_NOISE` with these
aggregate keys and a flood of 2048 differences of 64-bit words. -/
theorem rank25_admission_budget :
    flowRank * 256 = 6400 ∧
    2 ^ 38 * orderNoiseBound (2048 * 4) (2048 * 4) 8 (2 ^ 16) (2 ^ 18) + 2048 * 2 ^ 64 <
      2 ^ 80 ∧ 2 ^ 80 < flowDelta / 2 := by decide

#tooth positive_half_delta_rounds_up :
    roundDeltaInt ((flowDelta / 2 : Nat) : Int) = 1 := by decide

/-- Suffix sum `D(t) = ∑_{j = t}^{127} buySteps(j)` (cumulative buy demand at price tick `t`). -/
def suffixSumFrom (f : Fin 128 → Nat) : Nat → Nat
  | 0 => 0
  | rem + 1 =>
    let idx := 128 - (rem + 1)
    (if h : idx < 128 then f ⟨idx, h⟩ else 0) + suffixSumFrom f rem

def buyDemandByTick (sched : FlowStepSchedule) (t : Fin 128) : Nat :=
  suffixSumFrom sched.buySteps (128 - t.val)

/-- Prefix sum `S(t) = ∑_{j = 0}^{t} sellSteps(j)` (cumulative sell supply at price tick `t`). -/
def prefixSumTo (f : Fin 128 → Nat) : Nat → Nat
  | 0 => f ⟨0, by decide⟩
  | k + 1 => prefixSumTo f k + (if h : k + 1 < 128 then f ⟨k + 1, h⟩ else 0)

def sellSupplyByTick (sched : FlowStepSchedule) (t : Fin 128) : Nat :=
  prefixSumTo sched.sellSteps t.val

/-- Net excess demand `D(t) - S(t)` over `Int`. -/
def excessDemandAt (sched : FlowStepSchedule) (t : Fin 128) : Int :=
  (buyDemandByTick sched t : Int) - (sellSupplyByTick sched t : Int)

private theorem suffixSumFrom_add (f g : Fin 128 → Nat) : ∀ rem : Nat,
    suffixSumFrom (fun j => f j + g j) rem = suffixSumFrom f rem + suffixSumFrom g rem
  | 0 => rfl
  | rem + 1 => by
    simp only [suffixSumFrom, suffixSumFrom_add f g rem]
    split <;> omega

private theorem prefixSumTo_add (f g : Fin 128 → Nat) : ∀ k : Nat,
    prefixSumTo (fun j => f j + g j) k = prefixSumTo f k + prefixSumTo g k
  | 0 => rfl
  | k + 1 => by
    simp only [prefixSumTo, prefixSumTo_add f g k]
    split <;> omega

private theorem suffixSumFrom_mono (f : Fin 128 → Nat) : ∀ {r1 r2 : Nat}, r1 ≤ r2 →
    suffixSumFrom f r1 ≤ suffixSumFrom f r2
  | r1, 0, h => by
    have : r1 = 0 := by omega
    subst this; exact Nat.le_refl _
  | r1, r2 + 1, h => by
    by_cases heq : r1 = r2 + 1
    · subst heq; exact Nat.le_refl _
    · have ih := suffixSumFrom_mono f (r1 := r1) (r2 := r2) (by omega)
      exact Nat.le_trans ih (Nat.le_add_left _ _)

private theorem prefixSumTo_mono (f : Fin 128 → Nat) : ∀ {k1 k2 : Nat}, k1 ≤ k2 →
    prefixSumTo f k1 ≤ prefixSumTo f k2
  | k1, 0, h => by
    have : k1 = 0 := by omega
    subst this; exact Nat.le_refl _
  | k1, k2 + 1, h => by
    by_cases heq : k1 = k2 + 1
    · subst heq; exact Nat.le_refl _
    · have ih := prefixSumTo_mono f (k1 := k1) (k2 := k2) (by omega)
      exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Sum of an individual order metric across a list of orders at tick `t`. -/
def sumCurveAt (metric : FlowStepSchedule → Fin 128 → Nat)
    (orders : List FlowStepSchedule) (t : Fin 128) : Nat :=
  (orders.map (fun o => metric o t)).sum

/-- **Prefix-Sum Demand/Supply Exactness & Excess-Demand Monotonicity**:
    1. `buyDemandByTick` of the reconstructed aggregate schedule equals the exact sum of every
       individual order's buy demand at every tick `t ∈ 0..127`.
    2. `sellSupplyByTick` equals the exact sum of every individual order's sell supply at every
       tick `t ∈ 0..127`.
    3. `buyDemandByTick` is monotonically non-increasing, `sellSupplyByTick` is monotonically
       non-decreasing, and `excessDemandAt` is monotonically non-increasing across `0..127`. -/
theorem prefix_sum_excess_demand_exact_and_monotone (orders : List FlowStepSchedule) :
    (∀ t : Fin 128, buyDemandByTick (sumSchedules orders) t = sumCurveAt buyDemandByTick orders t) ∧
    (∀ t : Fin 128, sellSupplyByTick (sumSchedules orders) t = sumCurveAt sellSupplyByTick orders t) ∧
    (∀ t1 t2 : Fin 128, t1.val ≤ t2.val →
      buyDemandByTick (sumSchedules orders) t2 ≤ buyDemandByTick (sumSchedules orders) t1 ∧
      sellSupplyByTick (sumSchedules orders) t1 ≤ sellSupplyByTick (sumSchedules orders) t2 ∧
      excessDemandAt (sumSchedules orders) t2 ≤ excessDemandAt (sumSchedules orders) t1) := by
  refine ⟨?_, ?_, ?_⟩
  · induction orders with
    | nil =>
      intro t
      unfold buyDemandByTick sumSchedules sumCurveAt
      dsimp only
      suffices ∀ r, suffixSumFrom (fun _ => 0) r = 0 from this _
      intro r; induction r with
      | zero => rfl
      | succ r ih => simp [suffixSumFrom, ih]
    | cons s ss ih =>
      intro t
      unfold buyDemandByTick sumSchedules
      rw [suffixSumFrom_add]
      change buyDemandByTick s t + buyDemandByTick (sumSchedules ss) t =
        buyDemandByTick s t + sumCurveAt buyDemandByTick ss t
      rw [ih t]
  · induction orders with
    | nil =>
      intro t
      unfold sellSupplyByTick sumSchedules sumCurveAt
      dsimp only
      suffices ∀ k, prefixSumTo (fun _ => 0) k = 0 from this _
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp [prefixSumTo, ih]
    | cons s ss ih =>
      intro t
      unfold sellSupplyByTick sumSchedules
      rw [prefixSumTo_add]
      change sellSupplyByTick s t + sellSupplyByTick (sumSchedules ss) t =
        sellSupplyByTick s t + sumCurveAt sellSupplyByTick ss t
      rw [ih t]
  · intro t1 t2 hle
    have hb : buyDemandByTick (sumSchedules orders) t2 ≤ buyDemandByTick (sumSchedules orders) t1 :=
      suffixSumFrom_mono _ (by omega)
    have hs : sellSupplyByTick (sumSchedules orders) t1 ≤ sellSupplyByTick (sumSchedules orders) t2 :=
      prefixSumTo_mono _ hle
    refine ⟨hb, hs, ?_⟩
    unfold excessDemandAt
    omega

/-! ## 5. Constructive `2f`-Share Collusion View-Hiding Bijection (`0 Classical.choice`) -/

/-- Horner polynomial evaluation modulo `q`: `evalMod q [c₀, c₁, …] x = (c₀ + x · (c₁ + …)) % q`. -/
def evalMod (q : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, x => (c + x * evalMod q cs x) % q

/-- Multiply polynomial `p(X)` by `(1 - invA · X)` modulo `q`. -/
def mulOneSubInvX (q invA : Nat) : List Nat → List Nat
  | [] => []
  | c :: cs =>
    let rest := mulOneSubInvX q invA cs
    c % q :: (List.zipWith (fun a b => (a + b) % q)
      (rest ++ [0])
      ((c * (q - invA % q)) % q :: List.replicate rest.length 0))

/-- Normalized vanishing polynomial `Z(X) = ∏_{k < m} (1 - α_k⁻¹ X)` modulo `q`:
    `Z(0) = 1`, `length = m + 1`, and `Z(α_k) = 0` whenever `(invAlpha k * alpha k) % q = 1`. -/
def normVanishMod (q : Nat) : List Nat → List Nat
  | [] => [1 % q]
  | invA :: rest =>
    let p := normVanishMod q rest
    let scaled := p.map fun c => (c * (q - invA % q)) % q
    let rec addLists : List Nat → List Nat → List Nat
      | [], ys => ys
      | xs, [] => xs
      | x :: xs, y :: ys => (x + y) % q :: addLists xs ys
    addLists (p ++ [0]) (0 :: scaled)

private theorem addLists_length (q : Nat) : ∀ (xs ys : List Nat),
    xs.length = ys.length → (normVanishMod.addLists q xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | _ :: xs, _ :: ys, h => by
    simp only [normVanishMod.addLists, List.length_cons] at h ⊢
    rw [addLists_length q xs ys (by omega)]

private theorem evalMod_lt {q : Nat} (hq : 0 < q) : ∀ (ps : List Nat) (x : Nat), evalMod q ps x < q
  | [], _ => hq
  | _ :: _, _ => Nat.mod_lt _ hq

private theorem evalMod_addLists (q x : Nat) : ∀ (xs ys : List Nat),
    (evalMod q (normVanishMod.addLists q xs ys) x) = (evalMod q xs x + evalMod q ys x) % q
  | [], [] => by simp [normVanishMod.addLists, evalMod]
  | [], _ :: _ => by simp only [normVanishMod.addLists, evalMod, Nat.zero_add, Nat.mod_mod]
  | _ :: _, [] => by simp only [normVanishMod.addLists, evalMod, Nat.add_zero, Nat.mod_mod]
  | a :: as, b :: bs => by
    simp only [normVanishMod.addLists, evalMod, evalMod_addLists q x as bs]
    rw [mod_add_mul_mod_of_mod, Nat.mul_add, Nat.mod_add_mod, Nat.add_mod_mod]
    congr 1
    omega

private theorem evalMod_append_zero (q x : Nat) : ∀ (p : List Nat),
    evalMod q (p ++ [0]) x = evalMod q p x
  | [] => by simp [evalMod]
  | c :: cs => by simp [evalMod, evalMod_append_zero q x cs]

private theorem evalMod_scale (q s x : Nat) : ∀ (p : List Nat),
    evalMod q (p.map fun c => (c * s) % q) x = (evalMod q p x * s) % q
  | [] => by simp [evalMod]
  | c :: cs => by
    simp only [List.map_cons, evalMod, evalMod_scale q s x cs]
    rw [mod_add_mul_mod_of_mod, mul_mod_left, Nat.add_mul, Nat.mul_assoc]

private theorem normVanishMod_spec {q : Nat} (hq : 1 < q) : ∀ (invs : List Nat),
    (normVanishMod q invs).length = invs.length + 1 ∧
    (normVanishMod q invs).headD 0 = 1 ∧
    ∀ x : Nat, evalMod q (normVanishMod q invs) x =
      invs.foldr (fun invA acc => (acc * ((1 + x * (q - invA % q)) % q)) % q) 1
  | [] => by
    have h1 : 1 % q = 1 := Nat.mod_eq_of_lt hq
    refine ⟨rfl, by simp [normVanishMod, h1], fun x => by simp [normVanishMod, evalMod, h1]⟩
  | invA :: rest => by
    obtain ⟨hlen, hhead, heval⟩ := normVanishMod_spec hq rest
    refine ⟨?_, ?_, ?_⟩
    · unfold normVanishMod
      rw [addLists_length]
      · simp [hlen]
      · simp [hlen]
    · unfold normVanishMod
      cases hp : normVanishMod q rest with
      | nil => rw [hp] at hlen; simp at hlen
      | cons c0 cs =>
        rw [hp] at hhead
        dsimp at hhead
        subst hhead
        simp [normVanishMod.addLists, Nat.mod_eq_of_lt hq]
    · intro x
      unfold normVanishMod
      rw [evalMod_addLists, evalMod_append_zero]
      dsimp only [evalMod, List.foldr]
      rw [Nat.zero_add, evalMod_scale, heval x]
      rw [Nat.add_mod_mod, add_mul_mod_of_mod, mul_mod_right]
      congr 1
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc x,
          Nat.mul_comm x (rest.foldr _ 1), Nat.mul_assoc]

/-- Extract the `d` coefficients of a `Fin d → Fin q` vector as a `List Nat`. -/
def finVals {q : Nat} : (d : Nat) → (Fin d → Fin q) → List Nat
  | 0, _ => []
  | d + 1, r => (r ⟨0, Nat.zero_lt_succ d⟩).val :: finVals d (fun j => r j.succ)

/-- Zero-default coefficient lookup by index. -/
def coeffAt : List Nat → Nat → Nat
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, n + 1 => coeffAt cs n

private theorem coeffAt_nil (n : Nat) : coeffAt [] n = 0 := by
  cases n <;> rfl

/-- Shamir degree-`d` polynomial evaluation modulo `q`: `s + ∑_{j < d} rand(j) · α^{j+1} (mod q)`. -/
def shamirShareMod (q d s : Nat) (rand : Fin d → Fin q) (alpha : Nat) : Nat :=
  evalMod q (s % q :: finVals d rand) alpha

/-- Degree-`d` dealer randomness shift over `Fin d → Fin q` swapping `s₀ ↔ s₁` across `m ≤ d`
    corrupt evaluation points with modular inverses `invs`. -/
def shiftShamirRand (q : Nat) (hq : 1 < q) {d : Nat} (invs : List Nat)
    (s0 s1 : Nat) (rand : Fin d → Fin q) : Fin d → Fin q :=
  let zTail := (normVanishMod q invs).drop 1
  let delta := (s1 % q + q - s0 % q) % q
  fun j =>
    ⟨((rand j).val + delta * coeffAt zTail j.val) % q, Nat.mod_lt _ (by omega)⟩

private theorem evalMod_finVals_add_pad {q : Nat} (hq : 1 < q) (x delta : Nat) :
    ∀ (d : Nat) (r : Fin d → Fin q) (zs : List Nat), zs.length ≤ d →
      evalMod q (finVals d (fun j =>
        (⟨((r j).val + delta * coeffAt zs j.val) % q, Nat.mod_lt _ (by omega)⟩ : Fin q))) x =
      (evalMod q (finVals d r) x + delta * evalMod q zs x) % q
  | 0, _, zs, hle => by
    have hz : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz
    simp [finVals, evalMod]
  | d + 1, r, [], _ => by
    have hqp : 0 < q := by omega
    have ih := evalMod_finVals_add_pad hq x delta d (fun j => r j.succ) [] (Nat.zero_le d)
    simp only [finVals, evalMod, coeffAt_nil, Nat.mul_zero, Nat.add_zero] at ih ⊢
    rw [ih, Nat.mod_eq_of_lt (r ⟨0, Nat.zero_lt_succ d⟩).isLt,
        Nat.mod_eq_of_lt (evalMod_lt hqp _ x),
        Nat.mod_eq_of_lt (Nat.mod_lt _ hqp)]
  | d + 1, r, z0 :: zRest, hle => by
    simp only [List.length_cons] at hle
    have ih := evalMod_finVals_add_pad hq x delta d (fun j => r j.succ) zRest (by omega)
    have hsucc : ∀ j : Fin d, coeffAt (z0 :: zRest) j.succ.val = coeffAt zRest j.val :=
      fun _ => rfl
    have hzero : coeffAt (z0 :: zRest) (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).val = z0 := rfl
    simp only [finVals, evalMod, hzero, hsucc] at ih ⊢
    rw [ih, mod_add_mul_mod_of_mod, mod_add_mul_mod_of_mod]
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc x delta,
        Nat.mul_comm x delta, Nat.mul_assoc delta x]
    congr 1
    omega

/-- Shamir shares hide the secret at every sharing degree `d` (threshold `d + 1`): for any coalition
    of `m ≤ d` seats, `shiftShamirRand` is a two-sided bijection on the dealer's randomness that
    exchanges the secrets `s₀ ↔ s₁` and leaves every coalition share unchanged. -/
theorem shamir_collusion_view_hiding_bijection
    {q : Nat} (hq : 1 < q) (d : Nat)
    (alphas invs : List Nat)
    (hlen_eq : alphas.length = invs.length)
    (hcorrupt_le : invs.length ≤ d)
    (hinv_pairs : ∀ p ∈ alphas.zip invs, (p.2 * p.1) % q = 1)
    (s0 s1 : Nat) :
    let fwd := shiftShamirRand q hq (d := d) invs s0 s1
    let bwd := shiftShamirRand q hq (d := d) invs s1 s0
    Function.LeftInverse bwd fwd ∧
    Function.RightInverse bwd fwd ∧
    (∀ (rand : Fin d → Fin q) (alpha : Nat), alpha ∈ alphas →
      shamirShareMod q d s1 (fwd rand) alpha =
        shamirShareMod q d s0 rand alpha) := by
  intro fwd bwd
  have hqp : 0 < q := by omega
  have hcancel_delta : (((s0 % q + q - s1 % q) % q) + ((s1 % q + q - s0 % q) % q)) % q = 0 :=
    subMod_add_swap_mod_zero hqp
  refine ⟨?_, ?_, ?_⟩
  · intro rand
    funext j
    apply Fin.ext
    dsimp only [fwd, bwd, shiftShamirRand]
    rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mul,
        Nat.add_mod ((rand j).val), Nat.mul_mod (_ + _),
        Nat.add_comm ((s1 % q + q - s0 % q) % q), hcancel_delta, Nat.zero_mul,
        Nat.zero_mod, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (rand j).isLt]
  · intro rand
    funext j
    apply Fin.ext
    dsimp only [fwd, bwd, shiftShamirRand]
    rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mul,
        Nat.add_mod ((rand j).val), Nat.mul_mod (_ + _), hcancel_delta, Nat.zero_mul,
        Nat.zero_mod, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (rand j).isLt]
  · intro rand alpha hmem
    unfold shamirShareMod evalMod
    dsimp only [fwd, shiftShamirRand]
    obtain ⟨hzLen, hzHead, hzEval⟩ := normVanishMod_spec hq invs
    let zTail := (normVanishMod q invs).drop 1
    have hzTailLen : zTail.length ≤ d := by
      dsimp only [zTail]; rw [List.length_drop]; omega
    rw [evalMod_finVals_add_pad hq alpha ((s1 % q + q - s0 % q) % q) d rand zTail hzTailLen]
    have hzZero : evalMod q (normVanishMod q invs) alpha = 0 := by
      rw [hzEval alpha]
      have hex : ∃ invA ∈ invs, (invA * alpha) % q = 1 := by
        have hfind : ∀ (as ivs : List Nat), as.length = ivs.length →
            (∀ p ∈ as.zip ivs, (p.2 * p.1) % q = 1) → alpha ∈ as →
            ∃ invA ∈ ivs, (invA * alpha) % q = 1 := by
          intro as
          induction as with
          | nil => intro _ _ _ hm; cases hm
          | cons a as ih =>
            intro ivs hlen hpairs hm
            cases ivs with
            | nil => simp at hlen
            | cons iv ivs =>
              rcases List.mem_cons.mp hm with rfl | hrest
              · exact ⟨iv, List.mem_cons_self, hpairs (alpha, iv) List.mem_cons_self⟩
              · obtain ⟨iv', hm', heq'⟩ := ih ivs (by simp at hlen; omega)
                  (fun p hp => hpairs p (List.mem_cons_of_mem _ hp)) hrest
                exact ⟨iv', List.mem_cons_of_mem _ hm', heq'⟩
        exact hfind alphas invs hlen_eq hinv_pairs hmem
      obtain ⟨invA, hmemInv, hmul1⟩ := hex
      have hfac0 : (1 + alpha * (q - invA % q)) % q = 0 := by
        have hinv_lt : invA % q < q := Nat.mod_lt _ hqp
        have hmul_comm : (alpha * (invA % q)) % q = 1 := by
          rw [mul_mod_right, Nat.mul_comm, hmul1]
        have hsum : ((1 + alpha * (q - invA % q)) % q + (alpha * (invA % q)) % q) % q = 1 % q := by
          rw [← Nat.add_mod, Nat.add_assoc, ← Nat.mul_add]
          have : q - invA % q + invA % q = q := by omega
          rw [this, Nat.add_mul_mod_self_right]
        rw [hmul_comm, Nat.mod_eq_of_lt hq] at hsum
        have hA : (1 + alpha * (q - invA % q)) % q < q := Nat.mod_lt _ hqp
        rw [mod_lt_two_mul hqp (by omega)] at hsum
        split at hsum <;> omega
      suffices hfold : ∀ l : List Nat, invA ∈ l →
          l.foldr (fun iv acc => (acc * ((1 + alpha * (q - iv % q)) % q)) % q) 1 = 0 from
        hfold invs hmemInv
      intro l hmemL
      induction l with
      | nil => cases hmemL
      | cons iv ivs ih =>
        rcases List.mem_cons.mp hmemL with rfl | hrest
        · simp [List.foldr, hfac0]
        · simp only [List.foldr, ih hrest, Nat.zero_mul, Nat.zero_mod]
    have hzCons : normVanishMod q invs = 1 :: zTail := by
      dsimp only [zTail]
      cases hp : normVanishMod q invs with
      | nil => rw [hp] at hzLen; simp at hzLen
      | cons c0 cs =>
        rw [hp] at hzHead
        dsimp at hzHead
        subst hzHead
        rfl
    rw [hzCons, evalMod] at hzZero
    generalize evalMod q (finVals d rand) alpha = R
    generalize evalMod q zTail alpha = Zt at hzZero ⊢
    let delta := (s1 % q + q - s0 % q) % q
    have haZx : (alpha * Zt) % q = q - 1 := by
      have hm : (alpha * Zt) % q < q := Nat.mod_lt _ hqp
      have h1 : (1 + (alpha * Zt) % q) % q = 0 := by
        rw [Nat.add_mod_mod]
        exact hzZero
      rw [mod_lt_two_mul hqp (by omega)] at h1
      split at h1 <;> omega
    change (s1 % q + alpha * ((R + delta * Zt) % q)) % q = (s0 % q + alpha * R) % q
    rw [add_mul_mod_of_mod, Nat.mul_add, ← Nat.add_assoc]
    have hcomm_adz : alpha * (delta * Zt) = delta * (alpha * Zt) := by
      rw [← Nat.mul_assoc, Nat.mul_comm alpha delta, Nat.mul_assoc]
    rw [hcomm_adz, ← Nat.add_mod_mod, ← mul_mod_right delta (alpha * Zt) q, haZx]
    have hdelta_q1 : (delta * (q - 1)) % q = (s0 % q + q - s1 % q) % q := by
      have hd_lt : delta < q := Nat.mod_lt _ hqp
      by_cases hd0 : delta = 0
      · have hs_eq : s1 % q = s0 % q := by
          dsimp only [delta] at hd0
          have ha : s0 % q < q := Nat.mod_lt _ hqp
          have hb : s1 % q < q := Nat.mod_lt _ hqp
          rw [mod_lt_two_mul hqp (by omega)] at hd0
          split at hd0 <;> omega
        have hsub : s0 % q + q - s0 % q = q := by omega
        rw [hd0, Nat.zero_mul, Nat.zero_mod, hs_eq, hsub, Nat.mod_self]
      · have hprod : delta * (q - 1) = delta * q - delta := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have hrew : delta * q - delta = (q - delta) + (delta - 1) * q := by
          have h1 : (delta - 1 + 1) * q = (delta - 1) * q + q := by
            rw [Nat.add_mul, Nat.one_mul]
          have h2 : delta - 1 + 1 = delta := by omega
          rw [h2] at h1
          omega
        rw [hprod, hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hdelta : delta = (s1 % q + q - s0 % q) % q := rfl
        clear_value delta
        have ha : s0 % q < q := Nat.mod_lt _ hqp
        have hb : s1 % q < q := Nat.mod_lt _ hqp
        rw [mod_lt_two_mul hqp (by omega)] at hdelta
        rw [mod_lt_two_mul hqp (by omega : s0 % q + q - s1 % q < 2 * q)]
        split at hdelta <;> split <;> omega
    rw [hdelta_q1, Nat.add_mod_mod]
    have hrearr : (s1 % q + alpha * R) + (s0 % q + q - s1 % q) = (s0 % q + alpha * R) + q := by
      have hb : s1 % q < q := Nat.mod_lt _ hqp
      omega
    rw [hrearr, Nat.add_mod_right]

/-- **Constructive `2f`-Share Collusion View-Hiding Bijection (`flow_2f_collusion_view_hiding_bijection`)**:
    For any prime modulus `q > 1` (`q0` or `q1`), threshold degree `d = 2f`, and any coalition of
    `m ≤ 2f` corrupt validator seats `(alphas, invs)` with `∀ (α, invA) ∈ zip alphas invs, (invA * α) % q = 1`:
    `shiftShamirRand q hq invs s0 s1` and `shiftShamirRand q hq invs s1 s0` form an **exact
    two-sided bijection** (`LeftInverse` and `RightInverse`, `0 Classical.choice`) on the dealer's
    randomness `(Fin (2 * f) → Fin q)` preserving **every** corrupt validator's share identically
    (`shamirShareMod q (2 * f) s1 (fwd rand) α = shamirShareMod q (2 * f) s0 rand α`)! -/
theorem flow_2f_collusion_view_hiding_bijection
    {q : Nat} (hq : 1 < q) (f : Nat)
    (alphas invs : List Nat)
    (hlen_eq : alphas.length = invs.length)
    (hcorrupt_le : invs.length ≤ 2 * f)
    (hinv_pairs : ∀ p ∈ alphas.zip invs, (p.2 * p.1) % q = 1)
    (s0 s1 : Nat) :
    let fwd := shiftShamirRand q hq (d := 2 * f) invs s0 s1
    let bwd := shiftShamirRand q hq (d := 2 * f) invs s1 s0
    Function.LeftInverse bwd fwd ∧
    Function.RightInverse bwd fwd ∧
    (∀ (rand : Fin (2 * f) → Fin q) (alpha : Nat), alpha ∈ alphas →
      shamirShareMod q (2 * f) s1 (fwd rand) alpha =
        shamirShareMod q (2 * f) s0 rand alpha) :=
  shamir_collusion_view_hiding_bijection hq (2 * f) alphas invs hlen_eq hcorrupt_le hinv_pairs s0 s1

/-- Canonical CRT ring pad-translation bijection on canonical `Fin 256 → Fin q0 × Fin q1` Hint-MLWE
    batch flood pads: for any two batch unmasked partial decryptions `su0, su1 : CrtPoly` of two
    order batches sharing the same aggregate demand curve, translating the honest Hint-MLWE flood
    pad produces an identical `4,096 B` batch partial decryption (`su1 + fwd(pad) = su0 + pad`). -/
abbrev CanonicalCrtPad := Fin 256 → Fin q0 × Fin q1

def padToCrtPoly (pad : CanonicalCrtPad) : CrtPoly :=
  fun i => ((pad i).1.val, (pad i).2.val)

def shiftBatchHintPad (su0 su1 : CrtPoly) (pad : CanonicalCrtPad) : CanonicalCrtPad :=
  fun i =>
    let d0 := ((su0 i).1 % q0 + q0 - (su1 i).1 % q0) % q0
    let d1 := ((su0 i).2 % q1 + q1 - (su1 i).2 % q1) % q1
    (⟨((pad i).1.val + d0) % q0, Nat.mod_lt _ (by unfold q0; omega)⟩,
     ⟨((pad i).2.val + d1) % q1, Nat.mod_lt _ (by unfold q1; omega)⟩)

theorem batch_hint_pad_view_hiding_bijection (su0 su1 : CrtPoly) :
    let fwd := shiftBatchHintPad su0 su1
    let bwd := shiftBatchHintPad su1 su0
    Function.LeftInverse bwd fwd ∧
    Function.RightInverse bwd fwd ∧
    (∀ pad : CanonicalCrtPad,
      crtAdd su1 (padToCrtPoly (fwd pad)) = crtAdd su0 (padToCrtPoly pad)) := by
  intro fwd bwd
  have hq0 : 0 < q0 := by unfold q0; omega
  have hq1 : 0 < q1 := by unfold q1; omega
  have hCancel : ∀ (q : Nat) (hq : 0 < q) (a b p : Nat) (_hp : p < q),
      ((p + (a % q + q - b % q) % q) % q + (b % q + q - a % q) % q) % q = p := by
    intro q hq a b p hp
    rw [Nat.mod_add_mod, Nat.add_assoc]
    have h0 : ((a % q + q - b % q) % q + (b % q + q - a % q) % q) % q = 0 :=
      subMod_add_swap_mod_zero hq
    rw [Nat.add_mod p, h0, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hp]
  have hSwap : ∀ (q : Nat) (hq : 0 < q) (a b p : Nat),
      (b + (p + (a % q + q - b % q) % q) % q) % q = (a + p) % q := by
    intro q hq a b p
    have hb : b % q < q := Nat.mod_lt _ hq
    rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_mod_mod, Nat.add_assoc, ← Nat.mod_add_mod]
    have heq : b % q + (p + (a % q + q - b % q)) = (a % q + p) + q := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_add_mod]
  refine ⟨?_, ?_, ?_⟩
  · intro pad; funext i; apply Prod.ext <;> apply Fin.ext
    · exact hCancel q0 hq0 (su0 i).1 (su1 i).1 (pad i).1.val (pad i).1.isLt
    · exact hCancel q1 hq1 (su0 i).2 (su1 i).2 (pad i).2.val (pad i).2.isLt
  · intro pad; funext i; apply Prod.ext <;> apply Fin.ext
    · exact hCancel q0 hq0 (su1 i).1 (su0 i).1 (pad i).1.val (pad i).1.isLt
    · exact hCancel q1 hq1 (su1 i).2 (su0 i).2 (pad i).2.val (pad i).2.isLt
  · intro pad; funext i; apply Prod.ext
    · exact hSwap q0 hq0 (su0 i).1 (su1 i).1 (pad i).1.val
    · exact hSwap q1 hq1 (su0 i).2 (su1 i).2 (pad i).2.val

#assert_std_axioms
  q0_eq_riesel
  q1_eq_def
  psi0_root512_spec
  psi1_root512_spec
  inv256_spec
  q0InvModQ1_spec
  crtReconstruct_lt_modulusQ
  crtReconstruct_mod_q0
  crtReconstruct_mod_q1
  crtReconstruct_of_mods
  zetasQ0_valid
  zetasQ1_valid
  intt256_ntt256_eq
  ntt256_intt256_eq
  intt256Q0_ntt256Q0
  ntt256Q0_intt256Q0
  intt256Q1_ntt256Q1
  ntt256Q1_intt256Q1
  rust_ntt_kat_agreement
  crtIntt256_crtNtt256
  crtNtt256_crtIntt256
  crtNtt256_add
  crtIntt256_add
  crtDot_canonical
  crtDot_add_right
  crtDot_add_left
  crtDot_matVec_eq_transpose
  flowOrderNttSat_of_formulas flowOrderNttSat_complete
  funded_order_constructible changed_commitment_refused
  flowOrderNttSat_sound
  encodeScaledSchedule_sum_linear
  roundDelta_exact_of_noise_lt_half
  natAbs_sum_map_le batchNoise_roundDelta rank25_admission_budget positive_half_delta_rounds_up
  prefix_sum_excess_demand_exact_and_monotone
  shamir_collusion_view_hiding_bijection
  flow_2f_collusion_view_hiding_bijection
  batch_hint_pad_view_hiding_bijection

end PanZk.Pool.FlowCurve
