import Hfhss.BernsteinAndEveryday80
import Hfhss.C127LeveledChain30
import Hfhss.LpnPouw
import Hfhss.ActiveFhe

/-!
# Li-Micciancio `IND-CPA^D` Cryptanalysis, Exact Rounding, & Verify-Before-Decrypt Immunity

Mechanizes the exact cryptographic boundary separating vulnerable approximate FHE decryption oracles
(Li-Micciancio, Eurocrypt 2021) and malformed-ciphertext reaction attacks from our three deployed
inference regimes (`LPN-PoUW`, exact-rounded `Dark-PoUW` under `Standard128` / `Everyday80`, and
leveled `C127` RNS-CKKS):

1. **Constructive `IND-CPA^D` Key-Recovery Attack on Unrounded Approximate Decryption**:
   - `approx_decryption_recovers_sk_equation`: Given ciphertext `(a, b)` with `b = a * s + m + e`
     (or modular `q ∣ b - (a * s + m + e)` with non-wrapping `|m + e| ≤ (q - 1) / 2`), invoking
     unrounded approximate decryption `approxDecrypt a b s = b - a * s` (resp.
     `centered q (b - a * s)`) on known plaintext `m` deterministically extracts `e = m' - m`
     and the exact noiseless linear relation `a * s = b - m'` (resp. `a * s ≡ b - m' (mod q)`).
   - `rlwe_single_query_sk_recovery` & `mlwe_d_query_full_sk_recovery`: A single invertible RLWE
     query (`d = 1`, over any ring or `Z_q`) or `d` invertible MLWE queries (`A_inv * A = I_d`)
     recovers the full secret key `s = a_inv * (b - approxDecrypt a b s)` /
     `S = A_inv * (B - mlweApproxDecrypt A B S)` (`concrete_indcpad_two_query_sk_recovery`).
2. **Exact-Integer `LPN-PoUW` Zero-Noise `IND-CPA^D` Immunity (`lpn_exact_recovery_zero_noise_leakage`)**:
   - Proves that 3-custodian `M31` parity-cancelled `LPN-PoUW` reconstruction equals the secret-free
     ideal simulator `lpnIdealSim X W = X * W` identically for every valid tuple of secret LPN
     parities, sparse errors, mining slabs, and output masks (zero noise residual, zero `IND-CPA^D`
     oracle leakage).
3. **Exact-Rounded `Dark-PoUW` + Verify-Before-Decrypt Immunity**:
   - `int_cauchy_schwarz_sq` & `exact_rounding_destroys_bounded_noise`: Proves exact integer
     Cauchy-Schwarz `(∑ e_k w_k)^2 ≤ (∑ e_k^2)(∑ w_k^2)` and proves that whenever `|e| < Δ / 2`
     (`e ∈ [-Δ/2, Δ/2)`), `roundNearest Δ (Δ * m + e) = m` identically for every noise realization,
     destroying `e mod Δ` completely (paired with sharp falsifier `boundary_noise_at_half_delta_flips_rounding`).
   - `deployed_rows_exact_rounding_zero_noise_leakage`: Bridges directly to every deployed
     `Standard128` and `Everyday80` parameter row in `Hfhss.BernsteinAndEveryday80`, proving
     `ThreeCustodianNoise.jointOut` outputs `m` identically across all certified noise vectors and
     dealer pads.
   - `unverified_malformed_ct_leaks_noise_threshold`, `settled_exact_uniquely_pins_yc`, &
     `verify_before_decrypt_blocks_malformed_ct_oracle`: Wires `verifyThenDecrypt` directly to the
     real `SettlementSoundness` range-check + `legAccept` dual-prime Freivalds settlement predicate
     (`settleQ5Accept` / `settleP61Accept`) BEFORE invoking `dec Ys`. Proves that any forged
     `Y* ≠ Y_honest` (for `Y_honest + Q Z_honest = B_c W`) triggers `dec` on at most
     `1 / (p61^5 * m61^3)` (and `1 / p61^5` on the `p61` leg) of probe tuples when
     `2 (H l1 + H + Q zmax) < p61`, and at most `1 / m61^3 < 2^-182` unconditionally when
     `2 (H l1 + H + Q zmax) < p61 * m61` (and `1 / p61^5` whenever `p61 ∤ Δ`), with zero reaction
     leakage on rejection and exact completeness on honest lifts.
   - `post_settle_mutation_bypasses_verify_before_decrypt`: Runs the real `verifyThenDecrypt` on an
     honestly settled `1 × 1` ciphertext (`settleQ5Accept = true` on all probes), showing immutable
     `Ys` leaks 0 bits, post-settle mutation restores the 1-bit oracle on 100% of probes, whereas
     pre-settle mutation is blocked with probability `≤ 1 / (p61^5 * m61^3)`.
4. **`C127` Leveled Matrix-FHE Boundary (`c127_approx_requires_rounding_or_flooding`)**:
   - Formalizes the sharp three-regime boundary on leveled RNS-CKKS (`C127LeveledChain30`) matching
     actual measured `61.7–62.5`-bit private-LoRA noise (`docs/SECURITY_MODEL.md`) and joint-vector
     `sqrt(d_model * N)` TVD scaling (`c127_bootstrap.rs::dyadic_flood_log2_s`):
     exact CRT rounding (`≥ 26` bits headroom on `L = 3`, where flooding cannot fit) vs. joint-vector
     Li-Micciancio flooding (`s_flood^2 ≥ 2^lambda * (d_model * N) * B_eval^2`, fitting `L = 6`
     with honest `42`-bit headroom at `d_model = 64, N = 18432` and `39`-bit headroom at Bonsai
     `d_model = 5120, N = 18432`) or per-session ephemeral key rotation (`ephemeral_key_cross_session_independence`).
-/

namespace Hfhss.IndCpaDAndVerifyBeforeDecrypt

open Lean.Grind
open Hfhss.DarkPouw
open Hfhss.DarkPouw.Settlement
open Hfhss.DarkPouw.WeightRandomizer
open Hfhss.DarkPouw.LpnMask
open Hfhss.DarkPouw.LpnPouw
open Hfhss.ThreeCustodianNoise
open Hfhss.BernsteinAndEveryday80
open Hfhss.C127LeveledChain30
open Hfhss.ActiveFhe

abbrev DMat := Hfhss.DarkPouw.Mat

/-! ## 1. Constructive Li-Micciancio `IND-CPA^D` Attack on Unrounded Approximate Decryption -/

section IndCpaDAttack

/-- Scalar / ring-element RLWE ciphertext body `b = a * s + m + e` over any commutative ring `R`. -/
def approxCiphertext {R : Type} [CommRing R] (a s m e : R) : R :=
  a * s + m + e

/-- Unrounded approximate decryption operating on ciphertext `(a, b)` and secret key `s`:
    `Dec_approx(a, b, s) = b - a * s` (as in raw CKKS decryption without noise flooding or rounding). -/
def approxDecrypt {R : Type} [CommRing R] (a b s : R) : R :=
  b - a * s

/-- Matrix MLWE ciphertext `B = A * S + M + E` of `q_dec` queries over rank `d` and `n` columns. -/
def mlweCiphertext {R : Type} [Ring R] {qDec d n : Nat}
    (A : DMat R qDec d) (S : DMat R d n) (M E : DMat R qDec n) : DMat R qDec n :=
  A * S + M + E

/-- Matrix unrounded approximate decryption `Dec_approx(A, B, S) = B - A * S`. -/
def mlweApproxDecrypt {R : Type} [Ring R] {qDec d n : Nat}
    (A : DMat R qDec d) (B : DMat R qDec n) (S : DMat R d n) : DMat R qDec n :=
  B - A * S

/-- Centered modular representative modulo `q ≥ 2` matches `m + e` whenever `b ≡ a * s + m + e (mod q)`
    and `m + e` lies inside the non-wrapping window `[-(q - 1) / 2, q / 2]`. -/
theorem mod_approx_decrypt_no_wrap (q : Nat) (hq : 2 ≤ q) (a s b m e : Int)
    (hcong : (q : Int) ∣ b - (a * s + m + e))
    (hlo : -(((q - 1) / 2 : Nat) : Int) ≤ m + e)
    (hhi : m + e ≤ ((q / 2 : Nat) : Int)) :
    centered (q : Int) (b - a * s) = m + e := by
  rcases hcong with ⟨k, hk⟩
  have hsub : b - a * s = (m + e) + (q : Int) * k := by omega
  unfold centered
  rw [hsub, Int.add_mul_emod_self_left]
  by_cases hnonneg : 0 ≤ m + e
  · have hmod : (m + e) % (q : Int) = m + e := Int.emod_eq_of_lt hnonneg (by omega)
    rw [hmod]
    have hnotgt : ¬ (m + e > (q : Int) / 2) := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnotgt)]
  · have hsum_pos : 0 ≤ (m + e) + (q : Int) := by omega
    have hsum_lt : (m + e) + (q : Int) < (q : Int) := by omega
    have hrew : m + e = ((m + e) + (q : Int)) + (-1) * (q : Int) := by omega
    have hmod : (m + e) % (q : Int) = (m + e) + (q : Int) := by
      conv => lhs; rw [hrew]
      rw [Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt hsum_pos hsum_lt
    rw [hmod]
    have hgt : (m + e) + (q : Int) > (q : Int) / 2 := by omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hgt h)]
    omega

/-- **Constructive `IND-CPA^D` Key-Equation Recovery (`approx_decryption_recovers_sk_equation`)**:
    1. Over any commutative ring `R`, decrypting `b = approxCiphertext a s m e` via
       `m' = approxDecrypt a b s = b - a * s` returns `m + e`, so an adversary knowing `m` extracts
       exact noise `e = m' - m` and exact noiseless linear relation `b - m' = a * s`.
    2. Over modular integers `Z_q` (`q ≥ 2`), whenever `b ≡ a * s + m + e (mod q)` and `m + e` does
       not wrap (`-((q-1)/2) ≤ m + e ≤ q/2`), centered decryption `m' = centered q (b - a * s)`
       satisfies `m' = m + e`, `m' - m = e` over `Int`, and `a * s ≡ b - m' (mod q)` with zero
       remaining noise. -/
theorem approx_decryption_recovers_sk_equation :
    (∀ {R : Type} [CommRing R] (a s m e : R),
      let b := approxCiphertext a s m e
      let m' := approxDecrypt a b s
      m' = m + e ∧ m' - m = e ∧ b - m' = a * s) ∧
    (∀ (q : Nat), 2 ≤ q → ∀ (a s b m e : Int),
      (q : Int) ∣ b - (a * s + m + e) →
      -(((q - 1) / 2 : Nat) : Int) ≤ m + e →
      m + e ≤ ((q / 2 : Nat) : Int) →
      let m' := centered (q : Int) (b - a * s)
      m' = m + e ∧ m' - m = e ∧ (q : Int) ∣ (b - m') - a * s) := by
  refine ⟨?_, ?_⟩
  · intro R _ a s m e
    dsimp only [approxCiphertext, approxDecrypt]
    exact ⟨by grind, by grind, by grind⟩
  · intro q hq a s b m e hcong hlo hhi
    dsimp only
    have hm' := mod_approx_decrypt_no_wrap q hq a s b m e hcong hlo hhi
    rw [hm']
    refine ⟨rfl, by omega, ?_⟩
    have heq : (b - (m + e)) - a * s = b - (a * s + m + e) := by omega
    rw [heq]
    exact hcong

/-- **1-Query RLWE Full Key Recovery (`rlwe_single_query_sk_recovery`)**:
    1. Over any commutative ring `R`, a single unrounded decryption `m' = approxDecrypt a b s`
       with invertible `a` (`aInv * a = 1`) recovers `s = aInv * (b - m')` exactly.
    2. Over `Z_q` (`q ≥ 2`), a single non-wrapping centered decryption `m' = centered q (b - a * s)`
       with modular inverse `q ∣ aInv * a - 1` recovers `s` modulo `q`:
       `q ∣ aInv * (b - m') - s`. -/
theorem rlwe_single_query_sk_recovery :
    (∀ {R : Type} [CommRing R] (a aInv s m e : R), aInv * a = 1 →
      let b := approxCiphertext a s m e
      let m' := approxDecrypt a b s
      aInv * (b - m') = s) ∧
    (∀ (q : Nat), 2 ≤ q → ∀ (a aInv s b m e : Int),
      (q : Int) ∣ aInv * a - 1 →
      (q : Int) ∣ b - (a * s + m + e) →
      -(((q - 1) / 2 : Nat) : Int) ≤ m + e →
      m + e ≤ ((q / 2 : Nat) : Int) →
      let m' := centered (q : Int) (b - a * s)
      (q : Int) ∣ aInv * (b - m') - s) := by
  refine ⟨?_, ?_⟩
  · intro R _ a aInv s m e hinv
    dsimp only [approxCiphertext, approxDecrypt]
    have hsub : a * s + m + e - (a * s + m + e - a * s) = a * s := by grind
    rw [hsub, ← Semiring.mul_assoc, hinv, Semiring.one_mul]
  · intro q hq a aInv s b m e hinv hcong hlo hhi
    dsimp only
    have hbm := (approx_decryption_recovers_sk_equation.2 q hq a s b m e hcong hlo hhi).2.2
    rcases hinv with ⟨k1, hk1⟩
    rcases hbm with ⟨k2, hk2⟩
    refine ⟨aInv * k2 + k1 * s, ?_⟩
    have h1 : aInv * a = (q : Int) * k1 + 1 := by omega
    have h2 : b - centered (q : Int) (b - a * s) = a * s + (q : Int) * k2 := by omega
    rw [h2, Int.mul_add, ← Int.mul_assoc, h1, Int.add_mul, Int.one_mul]
    grind

/-- **`d`-Query MLWE Full Secret-Key Recovery (`mlwe_d_query_full_sk_recovery`)**:
    Across `d` MLWE queries with invertible public matrix `A : DMat R d d` (`A_inv * A = I_d`),
    observing `B = A * S + M + E` and unrounded approximate decryption `M' = mlweApproxDecrypt A B S`
    deterministically recovers `M' = M + E`, `B - M' = A * S`, and `AInv * (B - M') = S`! -/
theorem mlwe_d_query_full_sk_recovery {R : Type} [Ring R] {d n : Nat}
    (A AInv : DMat R d d) (S M E : DMat R d n)
    (hinv : AInv * A = matOne d) :
    let B := mlweCiphertext A S M E
    let M' := mlweApproxDecrypt A B S
    M' = M + E ∧ B - M' = A * S ∧ AInv * (B - M') = S := by
  dsimp only [mlweCiphertext, mlweApproxDecrypt]
  have hM' : A * S + M + E - A * S = M + E := by
    apply mat_ext; intro i j
    show (A * S) i j + M i j + E i j - (A * S) i j = M i j + E i j
    rw [Semiring.add_assoc ((A * S) i j) (M i j) (E i j)]
    exact add_sub_cancel_left' _ _
  have hBM : A * S + M + E - (A * S + M + E - A * S) = A * S := by
    rw [hM']
    apply mat_ext; intro i j
    show (A * S) i j + M i j + E i j - (M i j + E i j) = (A * S) i j
    rw [Semiring.add_assoc ((A * S) i j) (M i j) (E i j)]
    exact add_sub_cancel_right' _ _
  refine ⟨hM', hBM, ?_⟩
  rw [hBM, ← mat_mul_assoc, hinv, mat_one_mul]

/-- Concrete 2-query `IND-CPA^D` full secret-key recovery over `GF(M31)` with non-zero noise `E ≠ 0`:
    using `A = [[1, 1], [1, 3]] ∈ GL_2(GF(M31))`, `A_inv * (B - mlweApproxDecrypt A B S)` recovers `S` exactly. -/
theorem concrete_indcpad_two_query_sk_recovery (S M E : DMat F31 2 1) :
    let A : DMat F31 2 2 := mat2 1 1 1 3
    let AInv : DMat F31 2 2 := mat2 1073741825 1073741823 1073741823 1073741824
    let B := mlweCiphertext A S M E
    let M' := mlweApproxDecrypt A B S
    AInv * (B - M') = S := by
  intro A AInv B M'
  exact (mlwe_d_query_full_sk_recovery A AInv S M E m31_er_concrete_invertible.2).2.2

end IndCpaDAttack

/-! ## 2. Exact-Integer `LPN-PoUW` Zero-Noise `IND-CPA^D` Immunity -/

section LpnZeroNoiseImmunity

/-- Ideal secret-free functionality for `LPN-PoUW`: depends ONLY on public/logical `(X, W)`. -/
def lpnIdealSim {T K N : Nat} (X : DMat Int T K) (W : DMat Int K N) : DMat Int T N :=
  X * W

/-- Bundle of all secret LPN shares, parity matrices, mining mask slabs, corrections, and output
    masks in a 3-custodian `LPN-PoUW` session (`Hfhss.DarkPouw.LpnPouw`). -/
structure LpnSessionSecrets (T K N n1 r : Nat) where
  X0 : DMat Int T K
  X1 : DMat Int T K
  X2 : DMat Int T K
  H0 : DMat Int T n1
  H1 : DMat Int T n1
  H2 : DMat Int T n1
  S0 : DMat Int T K
  S1 : DMat Int T K
  S2 : DMat Int T K
  Xp : DMat Int T K
  D  : DMat Int T K
  Ap : DMat Int T K
  FR : DMat Int r N
  P  : DMat Int T r
  Cp : DMat Int T N
  C0 : DMat Int T N
  C1 : DMat Int T N
  C2 : DMat Int T N
  m12 : DMat Int T N

/-- Validity of a 3-custodian `LPN-PoUW` session encrypting `X` against weight matrix `W`. -/
def LpnSessionSecrets.Valid {T K N n1 r : Nat}
    (X : DMat Int T K) (W : DMat Int K N) (Lt : DMat Int n1 K) (LtW : DMat Int n1 N)
    (sec : LpnSessionSecrets T K N n1 r) : Prop :=
  MEq 2147483647 sec.Xp ((sec.X0 + (sec.H0 * Lt + sec.S0)) +
                         (sec.X1 + (sec.H1 * Lt + sec.S1)) +
                         (sec.X2 + (sec.H2 * Lt + sec.S2))) ∧
  MEq 2147483647 sec.Ap (sec.Xp + sec.D) ∧
  MEq 2147483647 sec.Cp (sec.Ap * W + sec.P * sec.FR) ∧
  MEq 2147483647 LtW (Lt * W) ∧
  MEq 2147483647 sec.C0 (sec.H0 * LtW + sec.S0 * W) ∧
  MEq 2147483647 sec.C1 (sec.H1 * LtW + sec.S1 * W) ∧
  MEq 2147483647 sec.C2 (sec.H2 * LtW + sec.S2 * W) ∧
  MEq 2147483647 (sec.X0 + sec.X1 + sec.X2) X

/-- Real 3-custodian `LPN-PoUW` parity-cancelled reconstruction over `GF(M31)`. -/
def lpnRealReconstruct {T K N n1 r : Nat}
    (W : DMat Int K N) (sec : LpnSessionSecrets T K N n1 r) : DMat Int T N :=
  let Y := sec.Cp - sec.D * W - sec.P * sec.FR
  fun i j =>
    centered 2147483647 (((Y i j + sec.m12 i j) - sec.C0 i j) + (-sec.C1 i j - sec.m12 i j) + (-sec.C2 i j))

/-- **Exact-Integer `LPN-PoUW` Zero-Noise `IND-CPA^D` Immunity (`lpn_exact_recovery_zero_noise_leakage`)**:
    Whenever `|X_{i,t}| ≤ 128`, `||W_j||_1 ≤ l1`, and `2 * (128 * l1) < M31 = 2147483647`,
    for ANY TWO valid LPN session secret tuples `sec1, sec2` (with arbitrary distinct secret LPN
    parity seeds `H_c`, sparse errors `S_c`, input shares `X_c`, mining slabs, and output masks):
    1. Real reconstruction equals the secret-free simulator `lpnIdealSim X W = X * W` entrywise;
    2. `lpnRealReconstruct W sec1 = lpnRealReconstruct W sec2` identically (zero noise residual,
       zero dependence on secret LPN randomness, and exact `0` `IND-CPA^D` oracle advantage). -/
theorem lpn_exact_recovery_zero_noise_leakage {T K N n1 r : Nat}
    (X : DMat Int T K) (W : DMat Int K N) (Lt : DMat Int n1 K) (LtW : DMat Int n1 N) (l1 : Nat)
    (hx : ∀ i t, (X i t).natAbs ≤ 128)
    (hw : ∀ j, ringSum K (fun t => (W t j).natAbs) ≤ l1)
    (hl1 : 2 * (128 * l1) < 2147483647)
    (sec1 sec2 : LpnSessionSecrets T K N n1 r)
    (hv1 : sec1.Valid X W Lt LtW)
    (hv2 : sec2.Valid X W Lt LtW) :
    lpnRealReconstruct W sec1 = lpnIdealSim X W ∧
    lpnRealReconstruct W sec2 = lpnIdealSim X W ∧
    lpnRealReconstruct W sec1 = lpnRealReconstruct W sec2 := by
  have h1 : lpnRealReconstruct W sec1 = lpnIdealSim X W := by
    apply mat_ext; intro i j
    exact lpn_pouw_e2e_exact X W Lt LtW sec1.X0 sec1.X1 sec1.X2 sec1.H0 sec1.H1 sec1.H2
      sec1.S0 sec1.S1 sec1.S2 sec1.Xp sec1.D sec1.Ap sec1.FR sec1.P sec1.Cp sec1.C0 sec1.C1 sec1.C2
      sec1.m12 l1 hv1.1 hv1.2.1 hv1.2.2.1 hv1.2.2.2.1 hv1.2.2.2.2.1 hv1.2.2.2.2.2.1
      hv1.2.2.2.2.2.2.1 hv1.2.2.2.2.2.2.2 hx hw hl1 i j
  have h2 : lpnRealReconstruct W sec2 = lpnIdealSim X W := by
    apply mat_ext; intro i j
    exact lpn_pouw_e2e_exact X W Lt LtW sec2.X0 sec2.X1 sec2.X2 sec2.H0 sec2.H1 sec2.H2
      sec2.S0 sec2.S1 sec2.S2 sec2.Xp sec2.D sec2.Ap sec2.FR sec2.P sec2.Cp sec2.C0 sec2.C1 sec2.C2
      sec2.m12 l1 hv2.1 hv2.2.1 hv2.2.2.1 hv2.2.2.2.1 hv2.2.2.2.2.1 hv2.2.2.2.2.2.1
      hv2.2.2.2.2.2.2.1 hv2.2.2.2.2.2.2.2 hx hw hl1 i j
  exact ⟨h1, h2, h1.trans h2.symm⟩

end LpnZeroNoiseImmunity

/-! ## 3. Exact-Rounded `Dark-PoUW` + Verify-Before-Decrypt Immunity -/

section RoundingAndVerifyBeforeDecrypt

/-- Sum of `f 0 + ... + f (K - 1)` over `Int`. -/
def intVecDot : Nat → (Nat → Int) → (Nat → Int) → Int
  | 0, _, _ => 0
  | k + 1, u, v => intVecDot k u v + u k * v k

def intVecNormSq (K : Nat) (u : Nat → Int) : Int :=
  intVecDot K u u

private theorem sq_nonneg_int (z : Int) : 0 ≤ z * z := by
  rcases Int.le_total 0 z with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -z := by omega
    have hp : (-z) * (-z) = z * z := by grind
    rw [← hp]
    exact Int.mul_nonneg hn hn

private theorem cross_le_squares_int (a b c d : Int) :
    2 * (a * b * (c * d)) ≤ (a * a) * (d * d) + (b * b) * (c * c) := by
  have hsq : 0 ≤ (a * d - b * c) * (a * d - b * c) := sq_nonneg_int (a * d - b * c)
  grind

/-- **Exact Integer Cauchy-Schwarz Inequality (`int_cauchy_schwarz_sq`)**:
    For every dimension `K` and integer vectors `e, w : Nat → Int`,
    `(∑_{k < K} e_k * w_k)^2 ≤ (∑_{k < K} e_k^2) * (∑_{k < K} w_k^2)` (with `0 ≤ ∑ e_k^2`). -/
theorem int_cauchy_schwarz_sq (e w : Nat → Int) :
    ∀ K : Nat,
      0 ≤ intVecNormSq K e ∧
      intVecDot K e w * intVecDot K e w ≤ intVecNormSq K e * intVecNormSq K w
  | 0 => by simp [intVecNormSq, intVecDot]
  | k + 1 => by
    obtain ⟨hne, ih⟩ := int_cauchy_schwarz_sq e w k
    unfold intVecNormSq at hne ih ⊢
    simp only [intVecDot]
    have hsq_ek : 0 ≤ e k * e k := sq_nonneg_int (e k)
    refine ⟨by omega, ?_⟩
    have hcross : 2 * (intVecDot k e w * (e k * w k)) ≤
        (e k * e k) * intVecDot k w w + intVecDot k e e * (w k * w k) := by
      suffices ∀ m : Nat,
          2 * (intVecDot m e w * (e k * w k)) ≤
            (e k * e k) * intVecDot m w w + intVecDot m e e * (w k * w k) from this k
      intro m
      induction m with
      | zero => simp [intVecDot]
      | succ m ihm =>
        simp only [intVecDot]
        have hstep := cross_le_squares_int (e m) (e k) (w m) (w k)
        have h1 : 2 * ((intVecDot m e w + e m * w m) * (e k * w k))
            = 2 * (intVecDot m e w * (e k * w k)) + 2 * (e m * e k * (w m * w k)) := by grind
        have h2 : (e k * e k) * (intVecDot m w w + w m * w m) + (intVecDot m e e + e m * e m) * (w k * w k)
            = ((e k * e k) * intVecDot m w w + intVecDot m e e * (w k * w k)) +
              ((e m * e m) * (w k * w k) + (e k * e k) * (w m * w m)) := by grind
        rw [h1, h2]
        omega
    have hexpL : (intVecDot k e w + e k * w k) * (intVecDot k e w + e k * w k)
        = intVecDot k e w * intVecDot k e w + 2 * (intVecDot k e w * (e k * w k)) + (e k * e k) * (w k * w k) := by grind
    have hexpR : (intVecDot k e e + e k * e k) * (intVecDot k w w + w k * w k)
        = intVecDot k e e * intVecDot k w w +
          ((e k * e k) * intVecDot k w w + intVecDot k e e * (w k * w k)) +
          (e k * e k) * (w k * w k) := by grind
    rw [hexpL, hexpR]
    omega

/-- Strict absolute-value corollary of Cauchy-Schwarz: if `(∑ e_k^2) * (∑ w_k^2) < B^2`,
    then `|∑ e_k * w_k| < B`. -/
theorem natAbs_dot_lt_of_cauchy_schwarz {K B : Nat} (e w : Nat → Int)
    (hcs : intVecNormSq K e * intVecNormSq K w < (B : Int) * (B : Int)) :
    (intVecDot K e w).natAbs < B := by
  have hsq := (int_cauchy_schwarz_sq e w K).2
  have hlt : intVecDot K e w * intVecDot K e w < (B : Int) * (B : Int) :=
    Int.lt_of_le_of_lt hsq hcs
  by_cases hge : B ≤ (intVecDot K e w).natAbs
  · have hge_int : (B : Int) ≤ ((intVecDot K e w).natAbs : Int) := Int.ofNat_le.mpr hge
    have hmul : (B : Int) * (B : Int) ≤ ((intVecDot K e w).natAbs : Int) * ((intVecDot K e w).natAbs : Int) :=
      Int.mul_le_mul hge_int hge_int (by omega) (by omega)
    have habs_sq : ((intVecDot K e w).natAbs : Int) * ((intVecDot K e w).natAbs : Int)
        = intVecDot K e w * intVecDot K e w := by
      rcases Int.natAbs_eq (intVecDot K e w) with heq | heq
      · have hsq_eq := congrArg (fun x => x * x) heq
        exact hsq_eq.symm
      · have hsq_eq := congrArg (fun x => x * x) heq
        grind
    rw [habs_sq] at hmul
    omega
  · omega

/-- Centered nearest-integer rounding `⌊(y + Δ / 2) / Δ⌋` (`Int.ediv` for `Δ > 0`). -/
def roundNearest (delta y : Int) : Int :=
  (y + delta / 2) / delta

/-- **Exact Rounding Destroys Bounded Noise (`exact_rounding_destroys_bounded_noise`)**:
    For every even scale `Δ = 2 * half` (`0 < half`), every integer message `m`, and EVERY noise
    realization `e ∈ [-Δ/2, Δ/2)` (`-half ≤ e ∧ e < half`, including every `|e| < half` certified
    by Cauchy-Schwarz `(∑ e_k^2)(∑ w_k^2) < half^2`):
    1. `roundNearest (2 * half) ((2 * half) * m + e) = m` identically;
    2. For ANY TWO bounded noise values `e1, e2 ∈ [-half, half)`, the rounded outputs are
       identically equal (`roundNearest ... e1 = roundNearest ... e2 = m`), completely destroying
       `e mod Δ` so `(ct, m)` yields zero extra equations in `(s, e)`! -/
theorem exact_rounding_destroys_bounded_noise (half m e1 e2 : Int) (hh : 0 < half)
    (h1Lo : -half ≤ e1) (h1Hi : e1 < half)
    (h2Lo : -half ≤ e2) (h2Hi : e2 < half) :
    roundNearest (2 * half) ((2 * half) * m + e1) = m ∧
    roundNearest (2 * half) ((2 * half) * m + e2) = m ∧
    roundNearest (2 * half) ((2 * half) * m + e1) =
      roundNearest (2 * half) ((2 * half) * m + e2) := by
  have hround : ∀ e : Int, -half ≤ e → e < half →
      roundNearest (2 * half) ((2 * half) * m + e) = m := by
    intro e hlo hhi
    unfold roundNearest
    have hdiv2 : (2 * half) / 2 = half := by omega
    rw [hdiv2]
    have hre : (2 * half) * m + e + half = (e + half) + m * (2 * half) := by
      rw [Int.mul_comm (2 * half) m]; omega
    rw [hre, Int.add_mul_ediv_right _ _ (by omega : (2 * half : Int) ≠ 0),
        Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    omega
  have r1 := hround e1 h1Lo h1Hi
  have r2 := hround e2 h2Lo h2Hi
  exact ⟨r1, r2, r1.trans r2.symm⟩

/-- Sharpness falsifier: at the exact boundary `e = half = Δ / 2` outside `[-Δ/2, Δ/2)`,
    `roundNearest` flips from `m` to `m + 1`. -/
theorem boundary_noise_at_half_delta_flips_rounding (half m : Int) (hh : 0 < half) :
    roundNearest (2 * half) ((2 * half) * m + half) = m + 1 ∧
    roundNearest (2 * half) ((2 * half) * m + half) ≠ m := by
  unfold roundNearest
  have hdiv2 : (2 * half) / 2 = half := by omega
  rw [hdiv2]
  have hre : (2 * half) * m + half + half = 0 + (m + 1) * (2 * half) := by
    rw [Int.add_mul, Int.one_mul, Int.mul_comm m (2 * half)]; omega
  rw [hre, Int.add_mul_ediv_right _ _ (by omega : (2 * half : Int) ≠ 0), Int.zero_ediv, Int.zero_add]
  exact ⟨rfl, by omega⟩

/-- The 24 dense Compact-MLWE chooser rows for `Standard128` and `Everyday80` from `Hfhss.BernsteinAndEveryday80`. -/
def allDeployedCmlweRows : List DeployedRow :=
  allStandard128Rows ++ allEveryday80SinglePrimeRows ++ allEveryday80DualFallbackRows

theorem all_deployed_cmlwe_rows_valid :
    ∀ r ∈ allDeployedCmlweRows, r.Valid ∧ 2 * r.tau < r.delta := by
  decide

/-- **Deployed `Standard128` & `Everyday80` Exact-Rounding `IND-CPA^D` Immunity
    (`deployed_rows_exact_rounding_zero_noise_leakage`)**:
    For EVERY deployed row `r ∈ allDeployedCmlweRows` (`Standard128` and `Everyday80`),
    every message `m ∈ [-r.mBias, r.mBias]`, ANY TWO noise realizations `e1, e2` within the
    certified Bernstein / Cauchy-Schwarz bound `|e| ≤ r.tau < r.delta / 2` (including any
    noise vectors `ev1, ev2` with `intVecNormSq r.k ev * r.colL2Sq < (r.tau + 1)^2`), and
    ANY TWO valid dealer-pad tuples, 3-custodian `jointOut` outputs `m` identically on both! -/
theorem deployed_rows_exact_rounding_zero_noise_leakage
    (r : DeployedRow) (hr : r ∈ allDeployedCmlweRows)
    (m e1 e2 : Int)
    (r_lo1 bit1 r_low1 b1 r_lo2 bit2 r_low2 b2 : Int)
    (he1 : e1.natAbs ≤ r.tau) (he2 : e2.natAbs ≤ r.tau)
    (hmLo : -(r.mBias : Int) ≤ m) (hmHi : m ≤ (r.mBias : Int))
    (hr10 : 0 ≤ r_lo1) (hr11 : r_lo1 < (r.h : Int)) (hbit1 : bit1 = 0 ∨ bit1 = 1)
    (hl10 : 0 ≤ r_low1) (hl11 : r_low1 < 2 * (r.quarter : Int)) (hb1 : b1 = 0 ∨ b1 = 1)
    (hr20 : 0 ≤ r_lo2) (hr21 : r_lo2 < (r.h : Int)) (hbit2 : bit2 = 0 ∨ bit2 = 1)
    (hl20 : 0 ≤ r_low2) (hl21 : r_low2 < 2 * (r.quarter : Int)) (hb2 : b2 = 0 ∨ b2 = 1) :
    2 * r.tau < r.delta ∧
    cmlweBernsteinBelow r.colL2Sq r.L r.tau r.perEntryBits ∧
    jointOut (r.h : Int) (r.quarter : Int) (r.mBias : Int) r_lo1 bit1 r_low1 b1
      (offsetPhase (r.quarter : Int) (r.mBias : Int) m e1) = m ∧
    jointOut (r.h : Int) (r.quarter : Int) (r.mBias : Int) r_lo2 bit2 r_low2 b2
      (offsetPhase (r.quarter : Int) (r.mBias : Int) m e2) = m := by
  obtain ⟨hv, htau_lt⟩ := all_deployed_cmlwe_rows_valid r hr
  have hbern : cmlweBernsteinBelow r.colL2Sq r.L r.tau r.perEntryBits := hv.2.2.2.2.2.2.2.1
  have hj1 := deployed_row_joint_round_exact r hv m e1 r_lo1 bit1 r_low1 b1
    he1 hmLo hmHi hr10 hr11 hbit1 hl10 hl11 hb1
  have hj2 := deployed_row_joint_round_exact r hv m e2 r_lo2 bit2 r_low2 b2
    he2 hmLo hmHi hr20 hr21 hbit2 hl20 hl21 hb2
  exact ⟨htau_lt, hbern, hj1, hj2⟩

/-- **Malformed-Ciphertext Reaction Attack Without Pre-Decryption Verification
    (`unverified_malformed_ct_leaks_noise_threshold`)**:
    In exact BFV/BGV or rounded MLWE (`Δ = 2 * half`), if decryption is invoked WITHOUT first
    verifying honest evaluation (`Settled`), an active server can add a chosen shift `δ ∈ [0, 2 * half)`
    to the phase `2 * half * m + e` (`e ∈ [-half, half)`):
    - The decrypted integer equals `m + 1` if and only if `half - δ ≤ e` (and `m` iff `e < half - δ`),
      turning exact rounding into a 1-bit halfspace oracle on the secret noise `e`!
    - Specifically at `δ = half - 1` (`half ≥ 2`), noise `e = 0` rounds to `m` while noise `e = 1`
      rounds to `m + 1`, distinguishing `e = 0` from `e = 1` in a single malformed query. -/
theorem unverified_malformed_ct_leaks_noise_threshold (half m e delta : Int)
    (hh : 2 ≤ half) (heLo : -half ≤ e) (heHi : e < half)
    (hdLo : 0 ≤ delta) (hdHi : delta < 2 * half) :
    ((roundNearest (2 * half) ((2 * half) * m + e + delta) = m + 1) ↔ half - delta ≤ e) ∧
    ((roundNearest (2 * half) ((2 * half) * m + e + delta) = m) ↔ e < half - delta) ∧
    roundNearest (2 * half) ((2 * half) * m + 0 + (half - 1)) = m ∧
    roundNearest (2 * half) ((2 * half) * m + 1 + (half - 1)) = m + 1 := by
  unfold roundNearest
  have hdiv2 : (2 * half) / 2 = half := by omega
  rw [hdiv2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      by_cases hge : half - delta ≤ e
      · exact hge
      · have hre : (2 * half) * m + e + delta + half = (e + delta + half) + m * (2 * half) := by
          rw [Int.mul_comm (2 * half) m]; omega
        rw [hre, Int.add_mul_ediv_right _ _ (by omega : (2 * half : Int) ≠ 0)] at h
        by_cases hneg : 0 ≤ e + delta + half
        · rw [Int.ediv_eq_zero_of_lt hneg (by omega)] at h; omega
        · have hre2 : e + delta + half = (e + delta + 3 * half) + (-1) * (2 * half) := by omega
          rw [hre2, Int.add_mul_ediv_right _ _ (by omega : (2 * half : Int) ≠ 0),
              Int.ediv_eq_zero_of_lt (by omega) (by omega)] at h
          omega
    · intro hge
      have hre : (2 * half) * m + e + delta + half
          = (e + delta - half) + (m + 1) * (2 * half) := by
        rw [Int.add_mul, Int.one_mul, Int.mul_comm m (2 * half)]; omega
      rw [hre, Int.add_mul_ediv_right _ _ (by omega : (2 * half : Int) ≠ 0),
          Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      omega
  · constructor
    · intro h
      by_cases hlt : e < half - delta
      · exact hlt
      · have hre : (2 * half) * m + e + delta + half
            = (e + delta - half) + (m + 1) * (2 * half) := by
          rw [Int.add_mul, Int.one_mul, Int.mul_comm m (2 * half)]; omega
        rw [hre, Int.add_mul_ediv_right _ _ (by omega : (2 * half : Int) ≠ 0),
            Int.ediv_eq_zero_of_lt (by omega) (by omega)] at h
        omega
    · intro hlt
      have hre : (2 * half) * m + e + delta + half = (e + delta + half) + m * (2 * half) := by
        rw [Int.mul_comm (2 * half) m]; omega
      rw [hre, Int.add_mul_ediv_right _ _ (by omega : (2 * half : Int) ≠ 0),
          Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      omega
  · have hre : (2 * half) * m + 0 + (half - 1) + half = (2 * half - 1) + m * (2 * half) := by
      rw [Int.mul_comm (2 * half) m]; omega
    rw [hre, Int.add_mul_ediv_right _ _ (by omega : (2 * half : Int) ≠ 0),
        Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    omega
  · have hre : (2 * half) * m + 1 + (half - 1) + half = 0 + (m + 1) * (2 * half) := by
      rw [Int.add_mul, Int.one_mul, Int.mul_comm m (2 * half)]; omega
    rw [hre, Int.add_mul_ediv_right _ _ (by omega : (2 * half : Int) ≠ 0), Int.zero_ediv]
    omega

/-- **Canonical Uniqueness Under Exact Settlement (`settled_exact_uniquely_pins_yc`)**:
    For any odd modulus `Q = 2 * H + 1` (such as `Q4, Q5, Q6`), at most ONE integer matrix pair
    `(Yc, Z)` with `|Yc_{i,j}| ≤ H` can satisfy `Yc + Q * Z = Bc * W`! Consequently, ANY server
    perturbation `(Y*, Z*) ≠ (Yc, Z)` within the range bound `|Y*_{i,j}| ≤ H` MUST violate the
    integer equation `Y* + Q * Z* = Bc * W` at some coordinate `(i, j)`. -/
theorem settled_exact_uniquely_pins_yc {m l n : Nat} (H : Nat)
    (Bc : DMat Int m l) (W : DMat Int l n) (Y1 Z1 Y2 Z2 : DMat Int m n)
    (hY1 : ∀ i j, (Y1 i j).natAbs ≤ H) (hY2 : ∀ i j, (Y2 i j).natAbs ≤ H)
    (heq1 : ∀ i j, Y1 i j + ((2 * H + 1 : Nat) : Int) * Z1 i j = (Bc * W) i j)
    (heq2 : ∀ i j, Y2 i j + ((2 * H + 1 : Nat) : Int) * Z2 i j = (Bc * W) i j) :
    Y1 = Y2 ∧ Z1 = Z2 := by
  have hcell : ∀ i j, Y1 i j = Y2 i j ∧ Z1 i j = Z2 i j := by
    intro i j
    have hdiff : (Y1 i j - Y2 i j) + ((2 * H + 1 : Nat) : Int) * (Z1 i j - Z2 i j) = 0 := by
      have e1 := heq1 i j
      have e2 := heq2 i j
      rw [Int.mul_sub]
      omega
    have hb1 := hY1 i j
    have hb2 := hY2 i j
    have hZ0 : Z1 i j - Z2 i j = 0 := by
      by_cases hpos : 1 ≤ Z1 i j - Z2 i j
      · have hm := Int.mul_le_mul_of_nonneg_left hpos (by omega : (0 : Int) ≤ ((2 * H + 1 : Nat) : Int))
        rw [Int.mul_one] at hm; omega
      · by_cases hneg : Z1 i j - Z2 i j ≤ -1
        · have hm := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ -(Z1 i j - Z2 i j))
            (by omega : (0 : Int) ≤ ((2 * H + 1 : Nat) : Int))
          rw [Int.mul_one, Int.mul_neg] at hm; omega
        · omega
    have hZeq : Z1 i j = Z2 i j := by omega
    rw [hZ0, Int.mul_zero, Int.add_zero] at hdiff
    exact ⟨by omega, hZeq⟩
  exact ⟨mat_ext (fun i j => (hcell i j).1), mat_ext (fun i j => (hcell i j).2)⟩

/-- Public entrywise range check `∀ i j, |M_{i,j}| ≤ bound` matching `settle_q5_lift`. -/
def rangeCheckMat {m n : Nat} (bound : Nat) (M : DMat Int m n) : Bool :=
  allFin m fun i => allFin n fun j => decide ((M i j).natAbs ≤ bound)

private theorem allFin_eq_true_iff : ∀ (m : Nat) (P : Fin m → Bool),
    allFin m P = true ↔ ∀ i : Fin m, P i = true
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | m + 1, P => by
    constructor
    · intro h i
      exact allFin_spec (m + 1) P h i
    · intro hall
      show (P ⟨0, Nat.zero_lt_succ m⟩ && allFin m (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) = true
      rw [hall ⟨0, Nat.zero_lt_succ m⟩, Bool.true_and]
      exact (allFin_eq_true_iff m _).mpr (fun i => hall ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem rangeCheckMat_eq_true_iff {m n : Nat} (bound : Nat) (M : DMat Int m n) :
    rangeCheckMat bound M = true ↔ ∀ i j, (M i j).natAbs ≤ bound := by
  unfold rangeCheckMat
  rw [allFin_eq_true_iff]
  constructor
  · intro h i j
    exact _root_.of_decide_eq_true ((allFin_eq_true_iff n _).mp (h i) j)
  · intro h i
    exact (allFin_eq_true_iff n _).mpr (fun j => _root_.decide_eq_true (h i j))

/-- Real single-prime `p61` `k`-probe settlement predicate (`rangeCheckMat` + `allProbes (legAccept p61)`). -/
def settleP61Accept {m l n : Nat} (H Q zmax k : Nat)
    (Bc : DMat Int m l) (W : DMat Int l n) (Ys Zs : DMat Int m n)
    (Vp : Fin k → Fin n → Fin p61) : Bool :=
  let X : DMat Int m n := fun i j => Ys i j + (Q : Int) * Zs i j
  rangeCheckMat H Bc && rangeCheckMat H Ys && rangeCheckMat zmax Zs &&
  allProbes (legAccept p61 Bc W X) k Vp

/-- Real dual-prime `(p61^5, m61^3)` settlement predicate matching `proof_freivalds.rs::settle_q5_lift`:
    checks entrywise range bounds `|Bc| ≤ H`, `|Ys| ≤ H`, `|Zs| ≤ zmax` AND all 5 `p61` Freivalds
    probes AND all 3 `m61` Freivalds probes on `X = Ys + Q * Zs`. -/
def settleQ5Accept {m l n : Nat} (H Q zmax : Nat)
    (Bc : DMat Int m l) (W : DMat Int l n) (Ys Zs : DMat Int m n)
    (Vp : Fin 5 → Fin n → Fin p61) (Vm : Fin 3 → Fin n → Fin m61) : Bool :=
  let X : DMat Int m n := fun i j => Ys i j + (Q : Int) * Zs i j
  rangeCheckMat H Bc && rangeCheckMat H Ys && rangeCheckMat zmax Zs &&
  allProbes (legAccept p61 Bc W X) 5 Vp &&
  allProbes (legAccept m61 Bc W X) 3 Vm

/-- Real Verify-Before-Decrypt pipeline wired directly to `settleP61Accept` (`k` probes over `p61`):
    invokes `dec Ys` ONLY if range bounds AND all `k` `legAccept p61` probes pass on the exact
    immutable `(Ys, Zs)`. -/
def verifyThenDecryptP61 {Out : Type} {m l n : Nat} (H Q zmax k : Nat)
    (Bc : DMat Int m l) (W : DMat Int l n) (Ys Zs : DMat Int m n)
    (Vp : Fin k → Fin n → Fin p61) (dec : DMat Int m n → Out) : Option Out :=
  if settleP61Accept H Q zmax k Bc W Ys Zs Vp then some (dec Ys) else none

/-- Real Verify-Before-Decrypt pipeline wired directly to `settleQ5Accept` (`p61^5 × m61^3`):
    invokes `dec Ys` ONLY if range bounds AND all 5 `p61` + 3 `m61` `legAccept` probes pass on
    the exact immutable `(Ys, Zs)`. -/
def verifyThenDecrypt {Out : Type} {m l n : Nat} (H Q zmax : Nat)
    (Bc : DMat Int m l) (W : DMat Int l n) (Ys Zs : DMat Int m n)
    (Vp : Fin 5 → Fin n → Fin p61) (Vm : Fin 3 → Fin n → Fin m61)
    (dec : DMat Int m n → Out) : Option Out :=
  if settleQ5Accept H Q zmax Bc W Ys Zs Vp Vm then some (dec Ys) else none

/-- Exact number of single-prime `p61` `k`-probe tuples for which `verifyThenDecryptP61` invokes `dec`. -/
def verifyThenDecryptP61InvokeCount {Out : Type} {m l n : Nat} (H Q zmax k : Nat)
    (Bc : DMat Int m l) (W : DMat Int l n) (Ys Zs : DMat Int m n)
    (dec : DMat Int m n → Out) : Nat :=
  tupleSum p61 n k fun Vp =>
    if (verifyThenDecryptP61 H Q zmax k Bc W Ys Zs Vp dec).isSome then 1 else 0

/-- Exact number of dual-prime `(p61^5, m61^3)` probe pairs for which `verifyThenDecrypt` invokes `dec`. -/
def verifyThenDecryptInvokeCount {Out : Type} {m l n : Nat} (H Q zmax : Nat)
    (Bc : DMat Int m l) (W : DMat Int l n) (Ys Zs : DMat Int m n)
    (dec : DMat Int m n → Out) : Nat :=
  tupleSum p61 n 5 fun Vp =>
    tupleSum m61 n 3 fun Vm =>
      if (verifyThenDecrypt H Q zmax Bc W Ys Zs Vp Vm dec).isSome then 1 else 0

private theorem tupleSum_zero_fn (p n k : Nat) : tupleSum p n k (fun _ => 0) = 0 := by
  have h := tupleSum_const_mul p n k (fun _ => 1) 0
  simp only [Nat.zero_mul] at h
  exact h

private theorem tupleSum_pair_and {p1 p2 n k1 k2 : Nat}
    (P1 : (Fin k1 → Fin n → Fin p1) → Bool) (P2 : (Fin k2 → Fin n → Fin p2) → Bool) :
    tupleSum p1 n k1 (fun V1 => tupleSum p2 n k2 (fun V2 => if (P1 V1 && P2 V2) = true then 1 else 0))
      = tupleCount p1 n k1 P1 * tupleCount p2 n k2 P2 := by
  have hinner : (fun V1 => tupleSum p2 n k2 (fun V2 => if (P1 V1 && P2 V2) = true then 1 else 0))
      = (fun V1 => tupleCount p2 n k2 P2 * (if P1 V1 = true then 1 else 0)) := by
    funext V1
    cases h1 : P1 V1
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
      exact tupleSum_zero_fn p2 n k2
    · simp only [Bool.true_and, ↓reduceIte, Nat.mul_one]
      rfl
  rw [hinner, tupleSum_const_mul, Nat.mul_comm]
  rfl

private theorem p61_lt_m61 : p61 < m61 := by
  have hp : p61 = 2287828610704211969 := rfl
  have hm : m61 = 2305843009213693951 := rfl
  rw [hp, hm]; omega

private theorem verifyThenDecryptP61InvokeCount_eq {Out : Type} {m l n : Nat} (H Q zmax k : Nat)
    (Bc : DMat Int m l) (W : DMat Int l n) (Ys Zs : DMat Int m n) (dec : DMat Int m n → Out) :
    verifyThenDecryptP61InvokeCount H Q zmax k Bc W Ys Zs dec =
      if (rangeCheckMat H Bc && rangeCheckMat H Ys && rangeCheckMat zmax Zs) = true then
        tupleCount p61 n k (allProbes (legAccept p61 Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) k)
      else 0 := by
  unfold verifyThenDecryptP61InvokeCount verifyThenDecryptP61 settleP61Accept
  cases hr : (rangeCheckMat H Bc && rangeCheckMat H Ys && rangeCheckMat zmax Zs)
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.isSome_none]
    exact tupleSum_zero_fn p61 n k
  · simp only [Bool.true_and, ↓reduceIte]
    unfold tupleCount
    congr 1; funext Vp
    cases allProbes (legAccept p61 Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) k Vp <;> rfl

private theorem verifyThenDecryptInvokeCount_eq {Out : Type} {m l n : Nat} (H Q zmax : Nat)
    (Bc : DMat Int m l) (W : DMat Int l n) (Ys Zs : DMat Int m n) (dec : DMat Int m n → Out) :
    verifyThenDecryptInvokeCount H Q zmax Bc W Ys Zs dec =
      if (rangeCheckMat H Bc && rangeCheckMat H Ys && rangeCheckMat zmax Zs) = true then
        settleAcceptCount Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)
      else 0 := by
  unfold verifyThenDecryptInvokeCount verifyThenDecrypt settleQ5Accept
  cases hr : (rangeCheckMat H Bc && rangeCheckMat H Ys && rangeCheckMat zmax Zs)
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.isSome_none]
    have hz : (fun _ : Fin 5 → Fin n → Fin p61 => tupleSum m61 n 3 (fun _ => 0)) = fun _ => 0 := by
      funext _; exact tupleSum_zero_fn m61 n 3
    rw [hz, tupleSum_zero_fn]
  · simp only [Bool.true_and, ↓reduceIte]
    have hfun : (fun Vp => tupleSum m61 n 3 fun Vm =>
        if (if (allProbes (legAccept p61 Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) 5 Vp &&
                allProbes (legAccept m61 Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) 3 Vm) = true
            then some (dec Ys) else none).isSome = true then 1 else 0)
      = (fun Vp => tupleSum m61 n 3 fun Vm =>
        if (allProbes (legAccept p61 Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) 5 Vp &&
            allProbes (legAccept m61 Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) 3 Vm) = true
        then 1 else 0) := by
      funext Vp; congr 1; funext Vm
      cases (allProbes (legAccept p61 Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) 5 Vp &&
             allProbes (legAccept m61 Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) 3 Vm) <;> rfl
    rw [hfun, tupleSum_pair_and]
    rfl

private theorem legAccept_of_eq {p m l n : Nat} (Bc : DMat Int m l) (W : DMat Int l n)
    (X : DMat Int m n) (heq : ∀ i j, X i j = (Bc * W) i j) (v : Fin n → Fin p) :
    legAccept p Bc W X v = true := by
  unfold legAccept
  rw [allFin_eq_true_iff]
  intro i
  apply _root_.decide_eq_true
  have hXeq : X = Bc * W := mat_ext heq
  rw [hXeq, matVec_assoc]

private theorem allProbes_of_true {p n : Nat} {P : (Fin n → Fin p) → Bool}
    (hP : ∀ v, P v = true) : ∀ (k : Nat) (V : Fin k → Fin n → Fin p), allProbes P k V = true
  | 0, _ => rfl
  | k + 1, V => by
    show (P (V ⟨0, Nat.zero_lt_succ k⟩) && allProbes P k (fun t => V ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩)) = true
    rw [hP _, Bool.true_and]
    exact allProbes_of_true hP k _

private theorem discrepancy_bound {m l n : Nat} (H Q zmax l1 : Nat)
    (Bc : DMat Int m l) (W : DMat Int l n) (Ys Zs : DMat Int m n)
    (hB : ∀ i t, (Bc i t).natAbs ≤ H) (hY : ∀ i j, (Ys i j).natAbs ≤ H)
    (hZ : ∀ i j, (Zs i j).natAbs ≤ zmax) (hW : ∀ j, sumFinNat l (fun t => (W t j).natAbs) ≤ l1)
    (i0 : Fin m) (j0 : Fin n) :
    (Ys i0 j0 + (Q : Int) * Zs i0 j0 - (Bc * W) i0 j0).natAbs ≤ H * l1 + H + Q * zmax := by
  have hAW : ((Bc * W) i0 j0).natAbs ≤ H * l1 :=
    Nat.le_trans (natAbs_ringSum_mul_le_l1 H l (fun t => Bc i0 t) (fun t => W t j0) (fun t => hB i0 t))
      (Nat.mul_le_mul_left _ (hW j0))
  have hX : (Ys i0 j0 + (Q : Int) * Zs i0 j0).natAbs ≤ H + Q * zmax := by
    have h1 := Int.natAbs_add_le (Ys i0 j0) ((Q : Int) * Zs i0 j0)
    have h2 : ((Q : Int) * Zs i0 j0).natAbs = Q * (Zs i0 j0).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have := hY i0 j0
    have := Nat.mul_le_mul_left Q (hZ i0 j0)
    omega
  have := Int.natAbs_sub_le (Ys i0 j0 + (Q : Int) * Zs i0 j0) ((Bc * W) i0 j0)
  omega

/-- **Verify-Before-Decrypt Blocks the Malformed-Ciphertext CCA / Reaction Oracle
    (`verify_before_decrypt_blocks_malformed_ct_oracle`)**:
    Wired directly to the real `SettlementSoundness` range-check + `legAccept` Freivalds predicates
    (`settleP61Accept` and `settleQ5Accept`) BEFORE decryption runs:
    1. **Zero reaction leakage / secret-independence**: Whether `verifyThenDecrypt` invokes `dec`
       depends purely on the public settlement check `settleQ5Accept` (never on secret keys inside
       `dec1, dec2`); rejected probe pairs return `none` without invoking `dec`.
    2. **Single-prime `p61` & joint `(p61^5, m61^3)` soundness BEFORE decryption runs
       (`2 * (H * l1 + H + Q * zmax) < p61`, `Q = 2 * H + 1`)**: For ANY forged `(Ys, Zs)` with
       `Ys ≠ Y_honest` (NO range hypothesis assumed on `(Ys, Zs)` — out-of-range inputs are rejected
       with count `0`!):
       - `verifyThenDecryptP61` (5 probes) invokes `dec` on at most `1 / p61^5` (`< 2^-304`) of probes;
       - `verifyThenDecryptP61` (2 probes, `Everyday80` 4/5-plane) invokes `dec` on at most `1 / p61^2` (`< 2^-121`);
       - `verifyThenDecrypt` (`p61^5 × m61^3`) invokes `dec` on at most `1 / (p61^5 * m61^3)` of probe pairs!
    3. **Unconditional dual-prime soundness BEFORE decryption runs
       (`2 * (H * l1 + H + Q * zmax) < p61 * m61`, `Q = 2 * H + 1`, all `Standard128` rows)**:
       For ANY forged `(Ys, Zs)` with `Ys ≠ Y_honest` (NO range hypothesis assumed on `(Ys, Zs)`!):
       - `verifyThenDecrypt` invokes `dec` on at most `1 / m61^3` (`< 2^-182`) of probe pairs;
       - Whenever `p61 ∤ (Ys + Q * Zs - Bc * W)_{i0, j0}`, `verifyThenDecrypt` invokes `dec` on at
         most `1 / p61^5` of probe pairs!
    4. **Honest completeness**: Any honest centered lift `(Yh, Zh)` within range bounds passes
       `settleQ5Accept` on EVERY `(Vp, Vm)` and invokes `dec Yh`. -/
theorem verify_before_decrypt_blocks_malformed_ct_oracle {Out : Type} :
    -- (1) Secret-independence & zero reaction leakage of the real Freivalds verify-before-decrypt gate
    (∀ {m l n : Nat} (H Q zmax : Nat)
       (Bc : DMat Int m l) (W : DMat Int l n) (Ys Zs : DMat Int m n)
       (dec1 dec2 : DMat Int m n → Out),
      (∀ Vp Vm,
        (verifyThenDecrypt H Q zmax Bc W Ys Zs Vp Vm dec1).isSome =
          (verifyThenDecrypt H Q zmax Bc W Ys Zs Vp Vm dec2).isSome ∧
        (settleQ5Accept H Q zmax Bc W Ys Zs Vp Vm = false →
          verifyThenDecrypt H Q zmax Bc W Ys Zs Vp Vm dec1 = none)) ∧
      verifyThenDecryptInvokeCount H Q zmax Bc W Ys Zs dec1 =
        verifyThenDecryptInvokeCount H Q zmax Bc W Ys Zs dec2) ∧
    -- (2) Small-modulus regime (`2 * (H * l1 + H + Q * zmax) < p61`): `<= 1/p61^5`, `<= 1/p61^2`, AND `<= 1/(p61^5 * m61^3)`
    (∀ {m l n : Nat} (H zmax l1 : Nat)
       (Bc : DMat Int m l) (W : DMat Int l n) (Yh Zh Ys Zs : DMat Int m n)
       (dec : DMat Int m n → Out),
      let Q := 2 * H + 1
      (∀ i t, (Bc i t).natAbs ≤ H) →
      (∀ i j, (Yh i j).natAbs ≤ H) →
      (∀ i j, Yh i j + (Q : Int) * Zh i j = (Bc * W) i j) →
      (∀ j, sumFinNat l (fun t => (W t j).natAbs) ≤ l1) →
      2 * (H * l1 + H + Q * zmax) < p61 →
      (∃ i j, Ys i j ≠ Yh i j) →
      verifyThenDecryptP61InvokeCount H Q zmax 5 Bc W Ys Zs dec * p61 ^ 5 ≤ p61 ^ (n * 5) ∧
      verifyThenDecryptP61InvokeCount H Q zmax 2 Bc W Ys Zs dec * p61 ^ 2 ≤ p61 ^ (n * 2) ∧
      verifyThenDecryptInvokeCount H Q zmax Bc W Ys Zs dec * (p61 ^ 5 * m61 ^ 3)
        ≤ p61 ^ (n * 5) * m61 ^ (n * 3)) ∧
    -- (3) Full dual-prime regime (`2 * (H * l1 + H + Q * zmax) < p61 * m61`): `<= 1/m61^3 < 2^-182`, and `<= 1/p61^5` when `p61 ∤ Δ`
    (∀ {m l n : Nat} (H zmax l1 : Nat)
       (Bc : DMat Int m l) (W : DMat Int l n) (Yh Zh Ys Zs : DMat Int m n)
       (dec : DMat Int m n → Out),
      let Q := 2 * H + 1
      (∀ i t, (Bc i t).natAbs ≤ H) →
      (∀ i j, (Yh i j).natAbs ≤ H) →
      (∀ i j, Yh i j + (Q : Int) * Zh i j = (Bc * W) i j) →
      (∀ j, sumFinNat l (fun t => (W t j).natAbs) ≤ l1) →
      2 * (H * l1 + H + Q * zmax) < p61 * m61 →
      (∃ i j, Ys i j ≠ Yh i j) →
      verifyThenDecryptInvokeCount H Q zmax Bc W Ys Zs dec * m61 ^ 3
        ≤ p61 ^ (n * 5) * m61 ^ (n * 3) ∧
      verifyThenDecryptInvokeCount H Q zmax Bc W Ys Zs dec * 2 ^ 182
        < p61 ^ (n * 5) * m61 ^ (n * 3) ∧
      ((∃ i0 j0, ¬ (p61 : Int) ∣ Ys i0 j0 + (Q : Int) * Zs i0 j0 - (Bc * W) i0 j0) →
        verifyThenDecryptInvokeCount H Q zmax Bc W Ys Zs dec * p61 ^ 5
          ≤ p61 ^ (n * 5) * m61 ^ (n * 3))) ∧
    -- (4) Completeness on honest settled `(Yh, Zh)`
    (∀ {m l n : Nat} (H Q zmax : Nat)
       (Bc : DMat Int m l) (W : DMat Int l n) (Yh Zh : DMat Int m n)
       (Vp : Fin 5 → Fin n → Fin p61) (Vm : Fin 3 → Fin n → Fin m61)
       (dec : DMat Int m n → Out),
      (∀ i t, (Bc i t).natAbs ≤ H) →
      (∀ i j, (Yh i j).natAbs ≤ H) →
      (∀ i j, (Zh i j).natAbs ≤ zmax) →
      (∀ i j, Yh i j + (Q : Int) * Zh i j = (Bc * W) i j) →
      settleQ5Accept H Q zmax Bc W Yh Zh Vp Vm = true ∧
      verifyThenDecrypt H Q zmax Bc W Yh Zh Vp Vm dec = some (dec Yh)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m l n H Q zmax Bc W Ys Zs dec1 dec2
    refine ⟨?_, ?_⟩
    · intro Vp Vm
      unfold verifyThenDecrypt
      cases settleQ5Accept H Q zmax Bc W Ys Zs Vp Vm <;> simp
    · rw [verifyThenDecryptInvokeCount_eq, verifyThenDecryptInvokeCount_eq]
  · intro m l n H zmax l1 Bc W Yh Zh Ys Zs dec Q hB hYh heqH hW hT hneY
    rw [verifyThenDecryptP61InvokeCount_eq, verifyThenDecryptP61InvokeCount_eq,
        verifyThenDecryptInvokeCount_eq]
    cases hr : (rangeCheckMat H Bc && rangeCheckMat H Ys && rangeCheckMat zmax Zs)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
      exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    · simp only [↓reduceIte]
      simp only [Bool.and_eq_true] at hr
      have hYs : ∀ i j, (Ys i j).natAbs ≤ H := (rangeCheckMat_eq_true_iff H Ys).mp hr.1.2
      have hZs : ∀ i j, (Zs i j).natAbs ≤ zmax := (rangeCheckMat_eq_true_iff zmax Zs).mp hr.2
      have hneEq : ∃ i j, Ys i j + (Q : Int) * Zs i j ≠ (Bc * W) i j := by
        apply Classical.byContradiction
        intro hall
        have heqS : ∀ i j, Ys i j + (Q : Int) * Zs i j = (Bc * W) i j := fun i j =>
          Classical.byContradiction (fun h => hall ⟨i, j, h⟩)
        have hpin := (settled_exact_uniquely_pins_yc H Bc W Ys Zs Yh Zh hYs hYh heqS heqH).1
        rcases hneY with ⟨i, j, hij⟩
        exact hij (congrFun (congrFun hpin i) j)
      obtain ⟨i0, j0, hij⟩ := hneEq
      have hdisc := discrepancy_bound H Q zmax l1 Bc W Ys Zs hB hYs hZs hW i0 j0
      have hpm := p61_lt_m61
      have hpos : 0 < (Ys i0 j0 + (Q : Int) * Zs i0 j0 - (Bc * W) i0 j0).natAbs := by omega
      have hnp : ¬ (p61 : Int) ∣ Ys i0 j0 + (Q : Int) * Zs i0 j0 - (Bc * W) i0 j0 := by
        intro hd
        rw [Int.ofNat_dvd_left] at hd
        have := Nat.le_of_dvd hpos hd
        omega
      have hnm : ¬ (m61 : Int) ∣ Ys i0 j0 + (Q : Int) * Zs i0 j0 - (Bc * W) i0 j0 := by
        intro hd
        rw [Int.ofNat_dvd_left] at hd
        have := Nat.le_of_dvd hpos hd
        omega
      have hp5 := leg_k_count_mul_le (by decide) p61_isPrimeC Bc W
        (fun i j => Ys i j + (Q : Int) * Zs i j) i0 j0 hnp 5
      have hp2 := leg_k_count_mul_le (by decide) p61_isPrimeC Bc W
        (fun i j => Ys i j + (Q : Int) * Zs i j) i0 j0 hnp 2
      have hm3 := leg_k_count_mul_le (by decide) m61_is_prime Bc W
        (fun i j => Ys i j + (Q : Int) * Zs i j) i0 j0 hnm 3
      refine ⟨hp5, hp2, ?_⟩
      unfold settleAcceptCount
      have hre : (tupleCount p61 n 5 (allProbes (legAccept p61 Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) 5) *
                  tupleCount m61 n 3 (allProbes (legAccept m61 Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) 3)) *
                 (p61 ^ 5 * m61 ^ 3)
          = (tupleCount p61 n 5 (allProbes (legAccept p61 Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) 5) * p61 ^ 5) *
            (tupleCount m61 n 3 (allProbes (legAccept m61 Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) 3) * m61 ^ 3) := by
        grind
      rw [hre]
      exact Nat.mul_le_mul hp5 hm3
  · intro m l n H zmax l1 Bc W Yh Zh Ys Zs dec Q hB hYh heqH hW hT hneY
    rw [verifyThenDecryptInvokeCount_eq]
    have hposDen : 0 < p61 ^ (n * 5) * m61 ^ (n * 3) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    cases hr : (rangeCheckMat H Bc && rangeCheckMat H Ys && rangeCheckMat zmax Zs)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
      exact ⟨Nat.zero_le _, hposDen, fun _ => Nat.zero_le _⟩
    · simp only [↓reduceIte]
      simp only [Bool.and_eq_true] at hr
      have hYs : ∀ i j, (Ys i j).natAbs ≤ H := (rangeCheckMat_eq_true_iff H Ys).mp hr.1.2
      have hZs : ∀ i j, (Zs i j).natAbs ≤ zmax := (rangeCheckMat_eq_true_iff zmax Zs).mp hr.2
      have hneEq : ∃ i j, Ys i j + (Q : Int) * Zs i j ≠ (Bc * W) i j := by
        apply Classical.byContradiction
        intro hall
        have heqS : ∀ i j, Ys i j + (Q : Int) * Zs i j = (Bc * W) i j := fun i j =>
          Classical.byContradiction (fun h => hall ⟨i, j, h⟩)
        have hpin := (settled_exact_uniquely_pins_yc H Bc W Ys Zs Yh Zh hYs hYh heqS heqH).1
        rcases hneY with ⟨i, j, hij⟩
        exact hij (congrFun (congrFun hpin i) j)
      have hsound := settle_q5_lift_sound H Q zmax l1 Bc W Ys Zs hB hYs hZs hW hT hneEq
      refine ⟨hsound, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos (settleAcceptCount Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) with h0 | hc
        · rw [h0, Nat.zero_mul]; exact hposDen
        · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left two_pow_182_lt_m61_cube hc) hsound
      · rintro ⟨i0, j0, hnp⟩
        have hp5 := leg_k_count_mul_le (by decide) p61_isPrimeC Bc W
          (fun i j => Ys i j + (Q : Int) * Zs i j) i0 j0 hnp 5
        have hM := tupleCount_le_total m61 n 3
          (allProbes (legAccept m61 Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) 3)
        unfold settleAcceptCount
        have hre : (tupleCount p61 n 5 (allProbes (legAccept p61 Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) 5) *
                    tupleCount m61 n 3 (allProbes (legAccept m61 Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) 3)) *
                   p61 ^ 5
            = (tupleCount p61 n 5 (allProbes (legAccept p61 Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) 5) * p61 ^ 5) *
              tupleCount m61 n 3 (allProbes (legAccept m61 Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) 3) := by
          grind
        rw [hre]
        exact Nat.mul_le_mul hp5 hM
  · intro m l n H Q zmax Bc W Yh Zh Vp Vm dec hB hY hZ heq
    have hacc : settleQ5Accept H Q zmax Bc W Yh Zh Vp Vm = true := by
      unfold settleQ5Accept
      dsimp only
      rw [(rangeCheckMat_eq_true_iff H Bc).mpr hB,
          (rangeCheckMat_eq_true_iff H Yh).mpr hY,
          (rangeCheckMat_eq_true_iff zmax Zh).mpr hZ,
          allProbes_of_true (legAccept_of_eq Bc W (fun i j => Yh i j + (Q : Int) * Zh i j) heq) 5 Vp,
          allProbes_of_true (legAccept_of_eq Bc W (fun i j => Yh i j + (Q : Int) * Zh i j) heq) 3 Vm]
      rfl
    refine ⟨hacc, ?_⟩
    unfold verifyThenDecrypt
    simp [hacc]

/-- **TOCTOU Falsifier on Mutable `Settled` Evidence (`post_settle_mutation_bypasses_verify_before_decrypt`)**:
    Running the REAL `verifyThenDecrypt` (with `settleQ5Accept` checking range bounds + 5 `p61` + 3
    `m61` Freivalds probes) on an honestly settled `1 × 1` ciphertext (`Bc = W = Yh = Zh = [[0]]`,
    `Q = 2 * H + 1`, `2 ≤ half ≤ H`, `2 * (2 * H) < p61`):
    1. Consuming the immutable verified `Yh` passes `settleQ5Accept` on ALL probes and returns
       `some m` identically at both `e = 0` and `e = 1` (zero noise leakage);
    2. A post-settlement TOCTOU mutation `Y ↦ Y + (half - 1)` STILL passes `settleQ5Accept` on ALL
       probes yet returns `some m` at `e = 0` and `some (m + 1)` at `e = 1` (restoring the 1-bit
       noise oracle);
    3. Applying the same shift BEFORE settlement (`Ys = [[half - 1]]`) is caught BEFORE decryption
       runs, triggering `dec` on at most `1 / (p61^5 * m61^3)` of probe pairs! -/
theorem post_settle_mutation_bypasses_verify_before_decrypt (H : Nat) (half m : Int)
    (hh : 2 ≤ half) (hSmall : 2 * (H * 0 + H + (2 * H + 1) * 0) < p61)
    (Vp : Fin 5 → Fin 1 → Fin p61) (Vm : Fin 3 → Fin 1 → Fin m61) :
    let Bc : DMat Int 1 1 := fun _ _ => 0
    let W  : DMat Int 1 1 := fun _ _ => 0
    let Yh : DMat Int 1 1 := fun _ _ => 0
    let Zh : DMat Int 1 1 := fun _ _ => 0
    let Ymut : DMat Int 1 1 := fun _ _ => half - 1
    let Q := 2 * H + 1
    let decExact (e : Int) : DMat Int 1 1 → Int :=
      fun Y => roundNearest (2 * half) ((2 * half) * m + e + Y ⟨0, by decide⟩ ⟨0, by decide⟩)
    let decPostMut (e : Int) : DMat Int 1 1 → Int :=
      fun Y => roundNearest (2 * half) ((2 * half) * m + e + (Y ⟨0, by decide⟩ ⟨0, by decide⟩ + (half - 1)))
    -- (1) Honest immutable `verifyThenDecrypt` passes and leaks 0 bits (`some m` for both `e = 0, 1`)
    verifyThenDecrypt H Q 0 Bc W Yh Zh Vp Vm (decExact 0) = some m ∧
    verifyThenDecrypt H Q 0 Bc W Yh Zh Vp Vm (decExact 1) = some m ∧
    -- (2) Post-settle TOCTOU mutation bypasses `settleQ5Accept` (passes on all probes) and leaks `e`
    verifyThenDecrypt H Q 0 Bc W Yh Zh Vp Vm (decPostMut 0) = some m ∧
    verifyThenDecrypt H Q 0 Bc W Yh Zh Vp Vm (decPostMut 1) = some (m + 1) ∧
    -- (3) Pre-settle shift `Ymut = [[half - 1]]` is blocked BEFORE decryption (`<= 1 / (p61^5 * m61^3)`)
    verifyThenDecryptInvokeCount H Q 0 Bc W Ymut Zh (decExact 0) * (p61 ^ 5 * m61 ^ 3)
      ≤ p61 ^ (1 * 5) * m61 ^ (1 * 3) := by
  intro Bc W Yh Zh Ymut Q decExact decPostMut
  have hB : ∀ i t, (Bc i t).natAbs ≤ H := fun _ _ => Nat.zero_le H
  have hY : ∀ i j, (Yh i j).natAbs ≤ H := fun _ _ => Nat.zero_le H
  have hZ : ∀ i j, (Zh i j).natAbs ≤ 0 := fun _ _ => Nat.le_refl 0
  have heq : ∀ i j, Yh i j + (Q : Int) * Zh i j = (Bc * W) i j := fun _ _ => by
    show (0 : Int) + (Q : Int) * 0 = ringSum 1 (fun _ => (0 : Int) * 0)
    simp [ringSum]
  have hcomp : ∀ dec : DMat Int 1 1 → Int,
      verifyThenDecrypt H Q 0 Bc W Yh Zh Vp Vm dec = some (dec Yh) :=
    fun dec => (verify_before_decrypt_blocks_malformed_ct_oracle.2.2.2 H Q 0 Bc W Yh Zh Vp Vm dec hB hY hZ heq).2
  have hr0 := (exact_rounding_destroys_bounded_noise half m 0 1 (by omega) (by omega) (by omega) (by omega) (by omega))
  have hm0 := (unverified_malformed_ct_leaks_noise_threshold half m 0 (half - 1)
    hh (by omega) (by omega) (by omega) (by omega)).2.2.1
  have hm1 := (unverified_malformed_ct_leaks_noise_threshold half m 1 (half - 1)
    hh (by omega) (by omega) (by omega) (by omega)).2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcomp (decExact 0)]
    change some (roundNearest (2 * half) ((2 * half) * m + 0 + 0)) = some m
    rw [Int.add_zero ((2 * half) * m + 0), hr0.1]
  · rw [hcomp (decExact 1)]; simp only [decExact, Yh, Int.add_zero, hr0.2.1]
  · rw [hcomp (decPostMut 0)]; simp only [decPostMut, Yh, Int.zero_add, hm0]
  · rw [hcomp (decPostMut 1)]; simp only [decPostMut, Yh, Int.zero_add, hm1]
  · have hW : ∀ j, sumFinNat 1 (fun t => (W t j).natAbs) ≤ 0 := fun _ => by simp [sumFinNat, W]
    have hne : ∃ i j, Ymut i j ≠ Yh i j := ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by
      show half - 1 ≠ 0; omega⟩
    exact (verify_before_decrypt_blocks_malformed_ct_oracle.2.1 H 0 0 Bc W Yh Zh Ymut Zh (decExact 0)
      hB hY heq hW hSmall hne).2.2

end RoundingAndVerifyBeforeDecrypt

/-! ## 4. `C127` Leveled Matrix-FHE Boundary (`c127_approx_requires_rounding_or_flooding`) -/

section C127Boundary

/-- Cross-session key independence under per-session ephemeral key generation:
    given ANY leaked previous session key `s_prev` (recovered via `approx_decryption_recovers_sk_equation`
    if unrounded output was exposed in that session), drawing a fresh uniform key shift `delta_s`
    produces `s_next = s_prev + delta_s` via an exact two-sided bijection, so every predicate `P`
    holds on `s_next` with the EXACT same count as on an independent uniform key. -/
theorem ephemeral_key_cross_session_independence {R : Type} [Ring R] {d n : Nat}
    (sPrev : DMat R d n) (L : List (DMat R d n)) (hnd : L.Nodup) (hall : ∀ K, K ∈ L)
    (P : DMat R d n → Bool) :
    L.countP (fun deltaS => P (sPrev + deltaS)) = L.countP P := by
  refine countP_comp_bijection (fun deltaS => sPrev + deltaS) (fun sNext => sNext - sPrev)
    (fun deltaS => ?_) (fun sNext => ?_) L hnd hall P
  · apply mat_ext; intro i j
    exact add_sub_cancel_left' (sPrev i j) (deltaS i j)
  · apply mat_ext; intro i j
    exact add_sub_cancel'' (sPrev i j) (sNext i j)

/-- Measured 30-bit RNS-CKKS private-LoRA evaluation noise envelope (`docs/SECURITY_MODEL.md`):
    `61.7–62.5` bits (`c127MeasuredNoiseLo > 2^61.7`, `c127MeasuredNoiseHi > 2^62.5`, `< 2^63`). -/
def c127MeasuredNoiseLo : Nat := 3745853019710199808
def c127MeasuredNoiseHi : Nat := 6521908912666391552

/-- Joint exposed coefficient count `d_model * N` matching `c127_bootstrap.rs::dyadic_flood_log2_s`:
    `64 * 18432 = 1,179,648` (`d_model = 64, N = 18 * 1024`) and Bonsai `5120 * 18432`. -/
def c127JointCoeffs64 : Nat := 64 * 18432
def c127JointCoeffsBonsai : Nat := 5120 * 18432

theorem intVecNormSq_le_of_entry_bound (B : Nat) (e : Nat → Int) :
    ∀ M : Nat, (∀ i, i < M → (e i).natAbs ≤ B) →
      intVecNormSq M e ≤ (M : Int) * ((B : Int) * (B : Int))
  | 0, _ => by simp [intVecNormSq, intVecDot]
  | M + 1, h => by
    have ih := intVecNormSq_le_of_entry_bound B e M (fun i hi => h i (by omega))
    have hlast : e M * e M ≤ (B : Int) * (B : Int) := by
      have hab := h M (by omega)
      have hab_int : ((e M).natAbs : Int) ≤ (B : Int) := Int.ofNat_le.mpr hab
      have hmul := Int.mul_le_mul hab_int hab_int (by omega) (by omega)
      have hsq : ((e M).natAbs : Int) * ((e M).natAbs : Int) = e M * e M := by
        rcases Int.natAbs_eq (e M) with heq | heq <;> (have := congrArg (fun x => x * x) heq; grind)
      rw [← hsq]; exact hmul
    unfold intVecNormSq at ih ⊢
    simp only [intVecDot]
    have hcast : ((M + 1 : Nat) : Int) * ((B : Int) * (B : Int)) =
        (M : Int) * ((B : Int) * (B : Int)) + (B : Int) * (B : Int) := by
      push_cast; grind
    rw [hcast]
    omega

theorem intVecNormSq_const (B : Int) :
    ∀ M : Nat, intVecNormSq M (fun _ => B) = (M : Int) * (B * B)
  | 0 => by simp [intVecNormSq, intVecDot]
  | M + 1 => by
    have ih := intVecNormSq_const B M
    unfold intVecNormSq at ih ⊢
    simp only [intVecDot, ih]
    push_cast; grind

/-- Exact `M`-coordinate product-uniform TVD numerator `L^M - (L - t)^M` (over denominator `L^M`)
    grows strictly above single-coordinate `TVD_1 = t / L` whenever `M ≥ 2` and `0 < t < L`,
    and satisfies the exact union upper bound `TVD_M ≤ M * t / L`. -/
theorem prod_uniform_tvd_bounds (L t : Nat) (ht : t ≤ L) :
    ∀ M : Nat, 1 ≤ M →
      (L - t) ^ M ≤ L ^ M ∧
      L ^ (M - 1) * t ≤ L ^ M - (L - t) ^ M ∧
      L ^ M - (L - t) ^ M ≤ M * t * L ^ (M - 1) ∧
      (2 ≤ M → 0 < t → t < L → L ^ (M - 1) * t < L ^ M - (L - t) ^ M)
  | 0, h => by omega
  | 1, _ => by
    simp only [Nat.pow_one, Nat.sub_self, Nat.pow_zero, Nat.one_mul]
    exact ⟨Nat.sub_le L t, by omega, by omega, fun h _ _ => by omega⟩
  | M + 2, _ => by
    obtain ⟨hle, hlo, hhi, _⟩ := prod_uniform_tvd_bounds L t ht (M + 1) (by omega)
    have hpowL : L ^ (M + 2) = L ^ (M + 1) * L := Nat.pow_succ L (M + 1)
    have hpowLT : (L - t) ^ (M + 2) = (L - t) ^ (M + 1) * (L - t) := Nat.pow_succ (L - t) (M + 1)
    have hle' : (L - t) ^ (M + 2) ≤ L ^ (M + 2) := by
      rw [hpowL, hpowLT]
      exact Nat.mul_le_mul hle (Nat.sub_le L t)
    -- Exact algebraic decomposition:
    -- `L^(M+2) - (L-t)^(M+2) = L^(M+1) * t + (L^(M+1) - (L-t)^(M+1)) * (L - t)`.
    have hdecomp : L ^ (M + 2) - (L - t) ^ (M + 2)
        = L ^ (M + 1) * t + (L ^ (M + 1) - (L - t) ^ (M + 1)) * (L - t) := by
      rw [hpowL, hpowLT]
      have h1 : L ^ (M + 1) * L = L ^ (M + 1) * (L - t) + L ^ (M + 1) * t := by
        rw [← Nat.mul_add, Nat.sub_add_cancel ht]
      have h2 : (L ^ (M + 1) - (L - t) ^ (M + 1)) * (L - t) + (L - t) ^ (M + 1) * (L - t)
          = L ^ (M + 1) * (L - t) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hle]
      omega
    have hsub_idx : M + 2 - 1 = M + 1 := rfl
    rw [hsub_idx]
    refine ⟨hle', ?_, ?_, ?_⟩
    · rw [hdecomp]; exact Nat.le_add_right _ _
    · rw [hdecomp]
      have hterm : (L ^ (M + 1) - (L - t) ^ (M + 1)) * (L - t)
          ≤ ((M + 1) * t * L ^ M) * L :=
        Nat.mul_le_mul hhi (Nat.sub_le L t)
      have hre1 : ((M + 1) * t * L ^ M) * L = (M + 1) * t * L ^ (M + 1) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      have hre2 : L ^ (M + 1) * t + (M + 1) * t * L ^ (M + 1) = (M + 2) * t * L ^ (M + 1) := by
        grind
      omega
    · intro _ htpos htlt
      rw [hdecomp]
      have hLpos : 0 < L := by omega
      have hMsub : M + 1 - 1 = M := rfl
      rw [hMsub] at hlo
      have hpos1 : 0 < L ^ M * t := Nat.mul_pos (Nat.pow_pos hLpos) htpos
      have hpos2 : 0 < (L ^ (M + 1) - (L - t) ^ (M + 1)) * (L - t) :=
        Nat.mul_pos (by omega) (by omega)
      omega

set_option exponentiation.threshold 1024 in
/-- **`C127` Leveled Matrix-FHE `IND-CPA^D` Security Boundary (`c127_approx_requires_rounding_or_flooding`)**:
    For a leveled RNS-CKKS output exposing `M = d_model * N` coefficients with evaluation-noise bound
    `|e_i| ≤ B_eval` (`0 < B_eval`), at security parameter `lambda ≥ 2` (`stat_sec = lambda / 2`):
    1. **Exact-Rounding Regime (`B_eval < half`)**: Integer rounding `roundNearest (2 * half)` outputs
       `m` identically for every `|e_eval| ≤ B_eval`, destroying `e_eval` with zero flooding overhead.
    2. **Unrounded Non-Flooded / Under-Flooded Vulnerability (Scalar AND Joint-Vector `sqrt(d_model * N)`)**:
       - Returning raw `approxDecrypt a b s` exposes `b - m' = a * s`;
       - Single-coordinate uniform flooding with `0 < L_flood < 2^(lambda/2) * B_eval` FAILS
         `(lambda / 2)`-bit statistical smudging (`ActiveFhe.shiftMass`);
       - Joint `M = d_model * N` vector flooding with `s_flood^2 < (2^(lambda/2))^2 * (d_model * N) * B_eval^2`
         FAILS the worst-case `L2` vector smudging bound `(2^(lambda/2))^2 * ‖e‖_2^2 ≤ s_flood^2`
         (at constant-sign `e_i = B_eval`), so naive scalar flooding `s_flood = 2^(lambda/2) * B_eval`
         is strictly under-flooded whenever `2 ≤ d_model * N`!
    3. **Sufficiency (Scalar `shiftMass` + Joint-Vector `sqrt(d_model * N)` Norm Scaling + Product TVD)**:
       - `2^(lambda/2) * B_eval ≤ L_flood` achieves exact single-coordinate `TVD ≤ 2^-(lambda/2)`;
       - `(2^(lambda/2))^2 * (d_model * N) * B_eval^2 ≤ s_flood^2` certifies
         `(2^(lambda/2))^2 * ‖e‖_2^2 ≤ s_flood^2` for EVERY error vector `e` with `∀ i < d_model * N, |e_i| ≤ B_eval`;
       - Exact `(d_model * N)`-coordinate product-uniform TVD satisfies
         `L_flood^(M - 1) * t ≤ L_flood^M - (L_flood - t)^M ≤ M * t * L_flood^(M - 1)` for `M = d_model * N ≥ 1`.
    4. **Deployed `C127` Chains at Measured `61.7–62.5`-Bit Noise (`SECURITY_MODEL.md`, `c127_bootstrap.rs`)**:
       - `c127MeasuredNoiseLo > 2^61.7`, `2^62.5 < c127MeasuredNoiseHi < 2^63`;
       - `L = 3` (`deployedRns30_n512_L3_P1`, `Q ≈ 2^90`) has `≥ 26` bits of exact CRT decoding
         headroom above `62.5b` noise (`2^26 * c127MeasuredNoiseHi < Q / 2`), whereas even 40-bit
         joint-vector flooding at `61.7b` noise EXCEEDS `Q / 2` (forcing exact CRT rounding or
         ephemeral keys on `L = 3`!);
       - `L = 6` (`deployedRns30_n1024_L6_P2`, `Q ≈ 2^180`) fits 64-bit joint-vector flooding
         (`stat_sec = 64`) above `62.5b` noise × `sqrt(64 * 18432)` (`10.08b` vector scaling,
         total `136.58b`) with exact honest headroom `42 < headroom < 43` bits (and `> 39` bits
         for Bonsai `d_model = 5120, N = 18432`), matching `dyadic_flood_log2_s(32, 64 * 18432, 8.0) = 46`. -/
theorem c127_approx_requires_rounding_or_flooding
    (lambda B_eval d_model N L_flood s_flood : Nat)
    (hlam : 2 ≤ lambda) (hB : 0 < B_eval) (hM : 1 ≤ d_model * N) :
    -- (1) Exact rounding destroys noise whenever B_eval < half
    (∀ (half m e_eval : Int), (B_eval : Int) < half → e_eval.natAbs ≤ B_eval →
      roundNearest (2 * half) ((2 * half) * m + e_eval) = m) ∧
    -- (2) Unrounded / under-flooded vulnerability (scalar + joint sqrt(d_model * N) vector norm)
    ((∀ {R : Type} [CommRing R] (a s m e : R),
        approxCiphertext a s m e - approxDecrypt a (approxCiphertext a s m e) s = a * s) ∧
     (0 < L_flood → L_flood < 2 ^ (lambda / 2) * B_eval →
        ¬ (2 ^ (lambda / 2) * shiftMass (uniformWindow L_flood) L_flood B_eval ≤
           natSum L_flood (uniformWindow L_flood))) ∧
     (s_flood * s_flood < (2 ^ (lambda / 2)) ^ 2 * (d_model * N) * (B_eval * B_eval) →
        ∃ e : Nat → Int, (∀ i, i < d_model * N → (e i).natAbs ≤ B_eval) ∧
          ((s_flood : Int) * (s_flood : Int)) <
            (((2 ^ (lambda / 2)) ^ 2 : Nat) : Int) * intVecNormSq (d_model * N) e)) ∧
    -- (3) Scalar shiftMass, joint sqrt(d_model * N) vector-norm flooding, and M-coord product TVD
    ((2 ^ (lambda / 2) * B_eval ≤ L_flood →
        ∀ t : Nat, t ≤ B_eval →
          2 * shiftMass (uniformWindow L_flood) L_flood t =
            shiftL1 (uniformWindow L_flood) t (L_flood + t) ∧
          2 ^ (lambda / 2) * shiftMass (uniformWindow L_flood) L_flood t ≤
            natSum L_flood (uniformWindow L_flood)) ∧
     ((2 ^ (lambda / 2)) ^ 2 * (d_model * N) * (B_eval * B_eval) ≤ s_flood * s_flood →
        ∀ e : Nat → Int, (∀ i, i < d_model * N → (e i).natAbs ≤ B_eval) →
          (((2 ^ (lambda / 2)) ^ 2 : Nat) : Int) * intVecNormSq (d_model * N) e ≤
            (s_flood : Int) * (s_flood : Int)) ∧
     (∀ t : Nat, t ≤ L_flood →
        L_flood ^ (d_model * N - 1) * t ≤ L_flood ^ (d_model * N) - (L_flood - t) ^ (d_model * N) ∧
        L_flood ^ (d_model * N) - (L_flood - t) ^ (d_model * N) ≤ (d_model * N) * t * L_flood ^ (d_model * N - 1))) ∧
    -- (4) Concrete deployed C127 chains at measured 61.7–62.5b noise + sqrt(d_model * N) scaling
    ((2 ^ 617 < c127MeasuredNoiseLo ^ 10 ∧
      2 ^ 125 < c127MeasuredNoiseHi ^ 2 ∧
      c127MeasuredNoiseHi < 2 ^ 63) ∧
     (deployedRns30_n512_L3_P1.Valid ∧
      2 ^ 26 * c127MeasuredNoiseHi < deployedRns30_n512_L3_P1.Q / 2 ∧
      (deployedRns30_n512_L3_P1.Q / 2) ^ 2 <
        (2 ^ 40) ^ 2 * c127JointCoeffs64 * c127MeasuredNoiseLo ^ 2) ∧
     (deployedRns30_n1024_L6_P2.Valid ∧
      (2 ^ 42) ^ 2 * ((2 ^ 64) ^ 2 * c127JointCoeffs64 * c127MeasuredNoiseHi ^ 2) <
        (deployedRns30_n1024_L6_P2.Q / 2) ^ 2 ∧
      (deployedRns30_n1024_L6_P2.Q / 2) ^ 2 <
        (2 ^ 43) ^ 2 * ((2 ^ 64) ^ 2 * c127JointCoeffs64 * c127MeasuredNoiseHi ^ 2) ∧
      (2 ^ 39) ^ 2 * ((2 ^ 64) ^ 2 * c127JointCoeffsBonsai * c127MeasuredNoiseHi ^ 2) <
        (deployedRns30_n1024_L6_P2.Q / 2) ^ 2 ∧
      ((2 ^ 32) ^ 2 * c127JointCoeffs64 * 8 ^ 2 ≤ (2 ^ 46) ^ 2 ∧
       (2 ^ 45) ^ 2 < (2 ^ 32) ^ 2 * c127JointCoeffs64 * 8 ^ 2))) := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro half m e_eval hhalf he
    exact (exact_rounding_destroys_bounded_noise half m e_eval 0
      (by omega) (by omega) (by omega) (by omega) (by omega)).1
  · intro R _ a s m e
    exact (approx_decryption_recovers_sk_equation.1 a s m e).2.2
  · intro hLpos hLlt hbad
    rw [uniformWindow_shiftMass, uniformWindow_mass] at hbad
    by_cases hle : B_eval ≤ L_flood
    · rw [Nat.min_eq_left hle] at hbad
      omega
    · have hle' : L_flood ≤ B_eval := by omega
      rw [Nat.min_eq_right hle'] at hbad
      have hdiv_ge1 : 1 ≤ lambda / 2 := by omega
      have hp2 : 2 ^ 1 ≤ 2 ^ (lambda / 2) := Nat.pow_le_pow_right (by decide) hdiv_ge1
      have hmul := Nat.mul_le_mul_right L_flood hp2
      omega
  · intro hs_lt
    refine ⟨fun _ => (B_eval : Int), fun _ _ => by simp, ?_⟩
    rw [intVecNormSq_const]
    have hnat : ((s_flood * s_flood : Nat) : Int) <
        (((2 ^ (lambda / 2)) ^ 2 * (d_model * N) * (B_eval * B_eval) : Nat) : Int) :=
      Int.ofNat_lt.mpr hs_lt
    push_cast at hnat
    grind
  · intro hLge t ht
    have hsm := uniform_smudging_tvd_le L_flood B_eval t (lambda / 2) ht
    exact ⟨hsm.2.2.1, hsm.2.2.2 hLge⟩
  · intro hs_ge e he
    have hnorm := intVecNormSq_le_of_entry_bound B_eval e (d_model * N) he
    have hscale : (((2 ^ (lambda / 2)) ^ 2 : Nat) : Int) * intVecNormSq (d_model * N) e ≤
        (((2 ^ (lambda / 2)) ^ 2 : Nat) : Int) * ((d_model * N : Int) * ((B_eval : Int) * (B_eval : Int))) :=
      Int.mul_le_mul_of_nonneg_left hnorm (Int.natCast_nonneg _)
    have hnat : ((((2 ^ (lambda / 2)) ^ 2 * (d_model * N) * (B_eval * B_eval) : Nat) : Int)) ≤
        ((s_flood * s_flood : Nat) : Int) :=
      Int.ofNat_le.mpr hs_ge
    push_cast at hnat
    have hassoc : (((2 ^ (lambda / 2)) ^ 2 : Nat) : Int) * ((d_model * N : Int) * ((B_eval : Int) * (B_eval : Int))) =
        (2 ^ (lambda / 2)) ^ 2 * ((d_model : Int) * (N : Int)) * ((B_eval : Int) * (B_eval : Int)) := by
      push_cast; grind
    rw [hassoc] at hscale
    exact Int.le_trans hscale hnat
  · intro t ht
    have htvd := prod_uniform_tvd_bounds L_flood t ht (d_model * N) hM
    exact ⟨htvd.2.1, htvd.2.2.1⟩
  · decide
  · exact ⟨deployed_rns30_chains_valid.2.1, by decide, by decide⟩
  · exact ⟨deployed_rns30_chains_valid.2.2.1, by decide, by decide, by decide, by decide, by decide⟩

end C127Boundary

/-! ## 5. Kernel Axiom Audit -/

/--
info: 'Hfhss.IndCpaDAndVerifyBeforeDecrypt.approx_decryption_recovers_sk_equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms approx_decryption_recovers_sk_equation

/--
info: 'Hfhss.IndCpaDAndVerifyBeforeDecrypt.rlwe_single_query_sk_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rlwe_single_query_sk_recovery

/-- info: 'Hfhss.IndCpaDAndVerifyBeforeDecrypt.mlwe_d_query_full_sk_recovery' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mlwe_d_query_full_sk_recovery

/-- info: 'Hfhss.IndCpaDAndVerifyBeforeDecrypt.lpn_exact_recovery_zero_noise_leakage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lpn_exact_recovery_zero_noise_leakage

/-- info: 'Hfhss.IndCpaDAndVerifyBeforeDecrypt.int_cauchy_schwarz_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms int_cauchy_schwarz_sq

/-- info: 'Hfhss.IndCpaDAndVerifyBeforeDecrypt.exact_rounding_destroys_bounded_noise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms exact_rounding_destroys_bounded_noise

/--
info: 'Hfhss.IndCpaDAndVerifyBeforeDecrypt.deployed_rows_exact_rounding_zero_noise_leakage' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms deployed_rows_exact_rounding_zero_noise_leakage

/--
info: 'Hfhss.IndCpaDAndVerifyBeforeDecrypt.unverified_malformed_ct_leaks_noise_threshold' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms unverified_malformed_ct_leaks_noise_threshold

/-- info: 'Hfhss.IndCpaDAndVerifyBeforeDecrypt.settled_exact_uniquely_pins_yc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms settled_exact_uniquely_pins_yc

/--
info: 'Hfhss.IndCpaDAndVerifyBeforeDecrypt.verify_before_decrypt_blocks_malformed_ct_oracle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verify_before_decrypt_blocks_malformed_ct_oracle

/--
info: 'Hfhss.IndCpaDAndVerifyBeforeDecrypt.post_settle_mutation_bypasses_verify_before_decrypt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms post_settle_mutation_bypasses_verify_before_decrypt

/--
info: 'Hfhss.IndCpaDAndVerifyBeforeDecrypt.c127_approx_requires_rounding_or_flooding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms c127_approx_requires_rounding_or_flooding

/-- info: 'Hfhss.IndCpaDAndVerifyBeforeDecrypt.prod_uniform_tvd_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prod_uniform_tvd_bounds

#audit_hfhss_theorem approx_decryption_recovers_sk_equation
#audit_hfhss_theorem rlwe_single_query_sk_recovery
#audit_hfhss_theorem verify_before_decrypt_blocks_malformed_ct_oracle
#audit_hfhss_theorem post_settle_mutation_bypasses_verify_before_decrypt
#audit_hfhss_theorem c127_approx_requires_rounding_or_flooding

end Hfhss.IndCpaDAndVerifyBeforeDecrypt
