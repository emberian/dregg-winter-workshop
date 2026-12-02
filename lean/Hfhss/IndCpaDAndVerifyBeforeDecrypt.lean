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
   - `approx_decryption_recovers_sk_equation`: Given `(a, b)` with `b = a * s + m + e` (or modular
     `q ∣ b - (a * s + m + e)` with non-wrapping `|m + e| ≤ (q - 1) / 2`) and unrounded approximate
     decryption output `m' = m + e`, an adversary knowing `m` deterministically extracts `e = m' - m`
     and the exact noiseless linear equation `a * s = b - m'`.
   - `rlwe_single_query_sk_recovery` & `mlwe_d_query_full_sk_recovery`: A single invertible RLWE
     query (`d = 1`) or `d` invertible MLWE queries (`A_inv * A = I_d`) recovers the full secret
     key `s = A_inv * (B - M')` (`concrete_indcpad_two_query_sk_recovery` over `GF(M31)`).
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
     `verify_before_decrypt_blocks_malformed_ct_oracle`: Shows that decrypting a server-perturbed
     ciphertext without prior settlement leaks a 1-bit threshold oracle on `e`, whereas running
     algebraic `Settled` (`B_c W = Y_c + Q Z_wrap`) BEFORE touching `s` uniquely pins `(Y_c, Z_wrap)`
     and rejects any malformed `(Y*, Z*)` with error `≤ 1 / p61^2` (`< 2^-121`) on single-prime
     `Everyday80` rows, `≤ 1 / (p61 * m61)` on coprime dual-prime 1-probe checks, `< 2^-121` on
     `Everyday80` 6-plane rows, and `< 2^-182` on `Standard128` rows.
4. **`C127` Leveled Matrix-FHE Boundary (`c127_approx_requires_rounding_or_flooding`)**:
   - Formalizes the sharp three-regime boundary on leveled RNS-CKKS (`C127LeveledChain30`):
     exact output rounding (`|e_eval| < Δ / 2`) vs. Li-Micciancio statistical flooding
     (`L_flood ≥ 2^(λ/2) * B_eval`, proved both necessary and sufficient via `ActiveFhe.shiftMass`)
     or per-session ephemeral key rotation (`ephemeral_key_cross_session_independence`).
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

/-- Unrounded approximate decryption oracle `Dec_approx(ct) = m + e` (as in raw CKKS decryption). -/
def approxDecryptOracle {R : Type} [CommRing R] (m e : R) : R :=
  m + e

/-- Matrix MLWE ciphertext `B = A * S + M + E` of `q_dec` queries over rank `d` and `n` columns. -/
def mlweCiphertext {R : Type} [Ring R] {qDec d n : Nat}
    (A : DMat R qDec d) (S : DMat R d n) (M E : DMat R qDec n) : DMat R qDec n :=
  A * S + M + E

/-- Matrix unrounded approximate decryption oracle returning `M' = M + E`. -/
def mlweApproxOracle {R : Type} [Ring R] {qDec n : Nat} (M E : DMat R qDec n) : DMat R qDec n :=
  M + E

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
    1. Over any commutative ring `R`, observing `(a, b = a * s + m + e)` together with the unrounded
       approximate decryption `m' = m + e` of known plaintext `m` deterministically reveals the exact
       noise `e = m' - m` AND the exact noiseless linear relation `a * s = b - m'`.
    2. Over modular integers `Z_q` (`q ≥ 2`), whenever `b ≡ a * s + m + e (mod q)` and `m + e` does
       not wrap (`-((q-1)/2) ≤ m + e ≤ q/2`), centered decryption `m' = centered q (b - a * s)`
       satisfies `m' - m = e` over `Int` and `a * s ≡ b - m' (mod q)` with zero remaining noise! -/
theorem approx_decryption_recovers_sk_equation :
    (∀ {R : Type} [CommRing R] (a s m e : R),
      let b := approxCiphertext a s m e
      let m' := approxDecryptOracle m e
      m' - m = e ∧ b - m' = a * s) ∧
    (∀ (q : Nat), 2 ≤ q → ∀ (a s b m e : Int),
      (q : Int) ∣ b - (a * s + m + e) →
      -(((q - 1) / 2 : Nat) : Int) ≤ m + e →
      m + e ≤ ((q / 2 : Nat) : Int) →
      let m' := centered (q : Int) (b - a * s)
      m' - m = e ∧ (q : Int) ∣ (b - m') - a * s) := by
  refine ⟨?_, ?_⟩
  · intro R _ a s m e
    dsimp only [approxCiphertext, approxDecryptOracle]
    exact ⟨by grind, by grind⟩
  · intro q hq a s b m e hcong hlo hhi
    dsimp only
    have hm' := mod_approx_decrypt_no_wrap q hq a s b m e hcong hlo hhi
    rw [hm']
    refine ⟨by omega, ?_⟩
    have heq : (b - (m + e)) - a * s = b - (a * s + m + e) := by omega
    rw [heq]
    exact hcong

/-- **1-Query RLWE Full Key Recovery (`rlwe_single_query_sk_recovery`)**:
    In RLWE (`d = 1` over `R = Z_q[X]/(X^N + 1)`), a SINGLE unrounded approximate decryption query
    whose public polynomial `a` has multiplicative inverse `a_inv` (`a_inv * a = 1`) recovers the
    entire secret key `s = a_inv * (b - m')`. -/
theorem rlwe_single_query_sk_recovery {R : Type} [CommRing R]
    (a aInv s m e : R) (hinv : aInv * a = 1) :
    let b := approxCiphertext a s m e
    let m' := approxDecryptOracle m e
    aInv * (b - m') = s := by
  dsimp only [approxCiphertext, approxDecryptOracle]
  have hsub : a * s + m + e - (m + e) = a * s := by grind
  rw [hsub, ← Semiring.mul_assoc, hinv, Semiring.one_mul]

/-- **`d`-Query MLWE Full Secret-Key Recovery (`mlwe_d_query_full_sk_recovery`)**:
    Across `d` MLWE queries with invertible public matrix `A : DMat R d d` (`A_inv * A = I_d`),
    observing `B = A * S + M + E` and unrounded approximate oracle output `M' = M + E`
    deterministically recovers the entire secret key matrix `S = A_inv * (B - M')`! -/
theorem mlwe_d_query_full_sk_recovery {R : Type} [Ring R] {d n : Nat}
    (A AInv : DMat R d d) (S M E : DMat R d n)
    (hinv : AInv * A = matOne d) :
    let B := mlweCiphertext A S M E
    let M' := mlweApproxOracle M E
    B - M' = A * S ∧ AInv * (B - M') = S := by
  dsimp only [mlweCiphertext, mlweApproxOracle]
  have hBM : A * S + M + E - (M + E) = A * S := by
    apply mat_ext; intro i j
    show (A * S) i j + M i j + E i j - (M i j + E i j) = (A * S) i j
    rw [Semiring.add_assoc ((A * S) i j) (M i j) (E i j)]
    exact add_sub_cancel_right' _ _
  refine ⟨hBM, ?_⟩
  rw [hBM, ← mat_mul_assoc, hinv, mat_one_mul]

/-- Concrete 2-query `IND-CPA^D` full secret-key recovery over `GF(M31)` with non-zero noise `E ≠ 0`:
    using `A = [[1, 1], [1, 3]] ∈ GL_2(GF(M31))`, `A_inv * (B - (M + E))` recovers `S` exactly. -/
theorem concrete_indcpad_two_query_sk_recovery (S M E : DMat F31 2 1) :
    let A : DMat F31 2 2 := mat2 1 1 1 3
    let AInv : DMat F31 2 2 := mat2 1073741825 1073741823 1073741823 1073741824
    let B := mlweCiphertext A S M E
    let M' := mlweApproxOracle M E
    AInv * (B - M') = S := by
  intro A AInv B M'
  exact (mlwe_d_query_full_sk_recovery A AInv S M E m31_er_concrete_invertible.2).2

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

/-- Verify-Before-Decrypt pipeline: evaluates `dec ()` ONLY if public settlement `settled` accepted;
    returns `none` without invoking `dec` whenever `settled = false`. -/
def verifyThenDecrypt {Out : Type} (settled : Bool) (dec : Unit → Out) : Option Out :=
  if settled then some (dec ()) else none

private theorem p61_lt_m61 : p61 < m61 := by
  have hp : p61 = 2287828610704211969 := rfl
  have hm : m61 = 2305843009213693951 := rfl
  rw [hp, hm]; omega

/-- **Verify-Before-Decrypt Blocks the Malformed-Ciphertext CCA / Reaction Oracle
    (`verify_before_decrypt_blocks_malformed_ct_oracle`)**:
    1. **Zero reaction leakage on rejection**: Whether `verifyThenDecrypt settled dec` accepts or
       rejects (`isSome`) depends purely on the public settlement bit `settled` and is identical
       across ALL secret key / noise states `dec1, dec2` (`settled = false → none` without calling `dec`).
    2. **Single-prime `GF(p61)` 2-probe bound (`≤ 1 / p61^2 < 2^-121`)**: Whenever
       `2 * (H * l1 + H + Q * zmax) < p61` (all 4-plane and 5-plane `Everyday80` rows), ANY
       server-crafted `(Ys, Zs)` within `|Ys| ≤ H, |Zs| ≤ zmax` with `Ys + Q * Zs ≠ Bc * W`
       (which by `settled_exact_uniquely_pins_yc` includes EVERY `Ys ≠ Y_honest`) is rejected
       except on at most `1 / p61^2` (`< 2^-121`) of probe tuples.
    3. **Coprime dual-prime `(p61, m61)` 1-probe joint bound (`≤ 1 / (p61 * m61)`)**: Whenever
       `0 < |Ys_{i0,j0} + Q * Zs_{i0,j0} - (Bc * W)_{i0,j0}| < p61` (so neither `p61` nor
       `m61 > p61` divides the discrepancy), even 1 probe per prime accepts on at most
       `1 / (p61 * m61)` (`< 2^-121`) of probe pairs!
    4. **Unconditional dual-prime `(p61, m61)` bounds across ALL `Everyday80` 6-plane and `Standard128` rows**:
       Whenever `2 * (H * l1 + H + Q * zmax) < p61 * m61`, EVERY non-zero deviation is rejected
       except with probability `< 2^-121` (2 probes/prime, `Everyday80` 6-plane) and `< 2^-182`
       (5 `p61` + 3 `m61` probes, `Standard128`). -/
theorem verify_before_decrypt_blocks_malformed_ct_oracle {Out : Type} :
    -- (1) Secret-independence of the verify-before-decrypt gate
    (∀ (settled : Bool) (dec1 dec2 : Unit → Out),
      (verifyThenDecrypt settled dec1).isSome = (verifyThenDecrypt settled dec2).isSome ∧
      (settled = false → verifyThenDecrypt settled dec1 = none)) ∧
    -- (2) Single-prime 2-probe `GF(p61)` bound `<= 1 / p61^2`
    (∀ {m l n : Nat} (H Q zmax l1 : Nat)
       (Bc : DMat Int m l) (W : DMat Int l n) (Ys Zs : DMat Int m n),
      (∀ i t, (Bc i t).natAbs ≤ H) →
      (∀ i j, (Ys i j).natAbs ≤ H) →
      (∀ i j, (Zs i j).natAbs ≤ zmax) →
      (∀ j, sumFinNat l (fun t => (W t j).natAbs) ≤ l1) →
      2 * (H * l1 + H + Q * zmax) < p61 →
      (∃ i j, Ys i j + (Q : Int) * Zs i j ≠ (Bc * W) i j) →
      tupleCount p61 n 2 (allProbes (legAccept p61 Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) 2) * p61 ^ 2
        ≤ p61 ^ (n * 2)) ∧
    -- (3) Dual-prime 1-probe `(p61, m61)` bound `<= 1 / (p61 * m61)` on deviations `< p61`
    (∀ {m l n : Nat} (Q : Nat)
       (Bc : DMat Int m l) (W : DMat Int l n) (Ys Zs : DMat Int m n) (i0 : Fin m) (j0 : Fin n),
      let X := fun i j => Ys i j + (Q : Int) * Zs i j
      Ys i0 j0 + (Q : Int) * Zs i0 j0 ≠ (Bc * W) i0 j0 →
      (Ys i0 j0 + (Q : Int) * Zs i0 j0 - (Bc * W) i0 j0).natAbs < p61 →
      (vecCount p61 n (legAccept p61 Bc W X) * vecCount m61 n (legAccept m61 Bc W X)) * (p61 * m61)
        ≤ p61 ^ n * m61 ^ n) ∧
    -- (4) Unconditional dual-prime 2-probe (`< 2^-121`) and Standard128 (`<= m61^-3 < 2^-182`) bounds
    (∀ {m l n : Nat} (H Q zmax l1 : Nat)
       (Bc : DMat Int m l) (W : DMat Int l n) (Ys Zs : DMat Int m n),
      (∀ i t, (Bc i t).natAbs ≤ H) →
      (∀ i j, (Ys i j).natAbs ≤ H) →
      (∀ i j, (Zs i j).natAbs ≤ zmax) →
      (∀ j, sumFinNat l (fun t => (W t j).natAbs) ≤ l1) →
      2 * (H * l1 + H + Q * zmax) < p61 * m61 →
      (∃ i j, Ys i j + (Q : Int) * Zs i j ≠ (Bc * W) i j) →
      (tupleCount p61 n 2 (allProbes (legAccept p61 Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) 2) *
       tupleCount m61 n 2 (allProbes (legAccept m61 Bc W (fun i j => Ys i j + (Q : Int) * Zs i j)) 2)) * 2 ^ 121
        < p61 ^ (n * 2) * m61 ^ (n * 2) ∧
      settleAcceptCount Bc W (fun i j => Ys i j + (Q : Int) * Zs i j) * m61 ^ 3
        ≤ p61 ^ (n * 5) * m61 ^ (n * 3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro settled dec1 dec2
    cases settled <;> simp [verifyThenDecrypt]
  · intro m l n H Q zmax l1 Bc W Ys Zs hB hY hZ hW hT hne
    exact single_prime_p61_settlement_sound_when_twice_bound_lt_p61 H Q zmax l1 2 Bc W Ys Zs
      hB hY hZ hW hT hne
  · intro m l n Q Bc W Ys Zs i0 j0 X hne hlt_p61
    have hpm := p61_lt_m61
    have hpos : 0 < (X i0 j0 - (Bc * W) i0 j0).natAbs := by
      dsimp only [X]
      omega
    have hnp : ¬ (p61 : Int) ∣ X i0 j0 - (Bc * W) i0 j0 := by
      intro hd
      rw [Int.ofNat_dvd_left] at hd
      have := Nat.le_of_dvd hpos hd
      dsimp only [X] at this
      omega
    have hnm : ¬ (m61 : Int) ∣ X i0 j0 - (Bc * W) i0 j0 := by
      intro hd
      rw [Int.ofNat_dvd_left] at hd
      have := Nat.le_of_dvd hpos hd
      dsimp only [X] at this
      omega
    have hp_leg := leg_count_mul_le (by decide) p61_isPrimeC Bc W X i0 j0 hnp
    have hm_leg := leg_count_mul_le (by decide) m61_is_prime Bc W X i0 j0 hnm
    have hre : (vecCount p61 n (legAccept p61 Bc W X) * vecCount m61 n (legAccept m61 Bc W X)) * (p61 * m61)
        = (vecCount p61 n (legAccept p61 Bc W X) * p61) *
          (vecCount m61 n (legAccept m61 Bc W X) * m61) := by
      let a := vecCount p61 n (legAccept p61 Bc W X)
      let b := vecCount m61 n (legAccept m61 Bc W X)
      change (a * b) * (p61 * m61) = (a * p61) * (b * m61)
      rw [Nat.mul_assoc a b (p61 * m61), ← Nat.mul_assoc b p61 m61,
          Nat.mul_comm b p61, Nat.mul_assoc p61 b m61, ← Nat.mul_assoc a p61 (b * m61)]
    rw [hre]
    exact Nat.mul_le_mul hp_leg hm_leg
  · intro m l n H Q zmax l1 Bc W Ys Zs hB hY hZ hW hT hne
    exact ⟨dual_prime_two_probe_settlement_sound H Q zmax l1 Bc W Ys Zs hB hY hZ hW hT hne,
           settle_q5_lift_sound H Q zmax l1 Bc W Ys Zs hB hY hZ hW hT hne⟩

/-- **TOCTOU Falsifier on Mutable `Settled` Evidence (`post_settle_mutation_bypasses_verify_before_decrypt`)**:
    `verify_before_decrypt_blocks_malformed_ct_oracle` requires the decryption phase `dec` to consume
    the EXACT immutable `Y_c` verified by `settled`. If `Settled` exposes `y_c` as a mutable field and
    a caller mutates `y_c ↦ y_c + (half - 1)` after `settled = true`, `verifyThenDecrypt` returns
    `some m` at `e = 0` and `some (m + 1)` at `e = 1` — restoring the 1-bit noise oracle! -/
theorem post_settle_mutation_bypasses_verify_before_decrypt (half m : Int) (hh : 2 ≤ half) :
    verifyThenDecrypt true (fun () =>
      roundNearest (2 * half) ((2 * half) * m + 0 + (half - 1))) = some m ∧
    verifyThenDecrypt true (fun () =>
      roundNearest (2 * half) ((2 * half) * m + 1 + (half - 1))) = some (m + 1) := by
  have h0 := (unverified_malformed_ct_leaks_noise_threshold half m 0 (half - 1)
    hh (by omega) (by omega) (by omega) (by omega)).2.2.1
  have h1 := (unverified_malformed_ct_leaks_noise_threshold half m 1 (half - 1)
    hh (by omega) (by omega) (by omega) (by omega)).2.2.2
  unfold verifyThenDecrypt
  simp only [↓reduceIte, h0, h1, and_self]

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

/-- **`C127` Leveled Matrix-FHE `IND-CPA^D` Security Boundary (`c127_approx_requires_rounding_or_flooding`)**:
    For a leveled RNS-CKKS output ciphertext `(b, a)` (`Hfhss.C127LeveledChain30`) with phase
    `b + a * s = (2 * half) * m + e_eval` and evaluation-noise bound `|e_eval| ≤ B_eval` (`0 < B_eval`),
    at security parameter `lambda ≥ 2` (`1 ≤ lambda / 2`):
    1. **Exact-Rounding Regime (`B_eval < half`)**: Integer rounding `roundNearest (2 * half)` outputs
       `m` identically for every `|e_eval| ≤ B_eval`, destroying `e_eval` with zero flooding overhead.
    2. **Unrounded Non-Flooded / Under-Flooded Vulnerability (`L_flood < 2^(lambda/2) * B_eval`)**:
       - Returning raw `m + e_eval` exposes `b - (m + e_eval) = a * s` (`approx_decryption_recovers_sk_equation`);
       - Adding uniform flood noise on `[0, L_flood)` with `0 < L_flood < 2^(lambda/2) * B_eval` FAILS
         `(lambda / 2)`-bit statistical smudging at shift `B_eval`:
         `¬ (2 ^ (lambda / 2) * shiftMass (uniformWindow L_flood) L_flood B_eval ≤ natSum L_flood (uniformWindow L_flood))`!
    3. **Li-Micciancio Noise-Flooding Sufficiency (`2^(lambda/2) * B_eval ≤ L_flood`) & Deployed `C127` Chain**:
       Whenever `2^(lambda/2) * B_eval ≤ L_flood`, for EVERY evaluation noise magnitude `t ≤ B_eval`,
       exact `L1/2` statistical distance satisfies `TVD ≤ B_eval / L_flood ≤ 2^-(lambda / 2)`
       (`2 ^ (lambda / 2) * shiftMass (uniformWindow L_flood) L_flood t ≤ natSum L_flood (uniformWindow L_flood)`),
       and the deployed 6-level GPU/TPU chain `deployedRns30_n1024_L6_P2` (`Q > 2^179`) has >115 bits
       of modulus headroom above both `lambda = 80` (`2^40` flood) and `lambda = 128` (`2^64` flood)! -/
theorem c127_approx_requires_rounding_or_flooding
    (lambda B_eval L_flood : Nat) (hlam : 2 ≤ lambda) (hB : 0 < B_eval) :
    -- (1) Exact rounding destroys noise whenever B_eval < half
    (∀ (half m e_eval : Int), (B_eval : Int) < half → e_eval.natAbs ≤ B_eval →
      roundNearest (2 * half) ((2 * half) * m + e_eval) = m) ∧
    -- (2) Under-flooded unrounded output fails 2^-(lambda/2) statistical drowning (and unflooded leaks a*s)
    ((∀ {R : Type} [CommRing R] (a s m e : R),
        approxCiphertext a s m e - approxDecryptOracle m e = a * s) ∧
     (0 < L_flood → L_flood < 2 ^ (lambda / 2) * B_eval →
        ¬ (2 ^ (lambda / 2) * shiftMass (uniformWindow L_flood) L_flood B_eval ≤
           natSum L_flood (uniformWindow L_flood)))) ∧
    -- (3) Flood window >= 2^(lambda/2) * B_eval achieves exact TVD <= 2^-(lambda/2), and deployed C127 Q > 2^179 fits 64-bit flood
    ((2 ^ (lambda / 2) * B_eval ≤ L_flood →
        ∀ t : Nat, t ≤ B_eval →
          2 * shiftMass (uniformWindow L_flood) L_flood t =
            shiftL1 (uniformWindow L_flood) t (L_flood + t) ∧
          2 ^ (lambda / 2) * shiftMass (uniformWindow L_flood) L_flood t ≤
            natSum L_flood (uniformWindow L_flood)) ∧
     (deployedRns30_n1024_L6_P2.Valid ∧ 2 ^ (128 / 2) * 2 ^ 50 < deployedRns30_n1024_L6_P2.Q)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro half m e_eval hhalf he
    exact (exact_rounding_destroys_bounded_noise half m e_eval 0
      (by omega) (by omega) (by omega) (by omega) (by omega)).1
  · intro R _ a s m e
    exact (approx_decryption_recovers_sk_equation.1 a s m e).2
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
  · intro hLge t ht
    have hsm := uniform_smudging_tvd_le L_flood B_eval t (lambda / 2) ht
    exact ⟨hsm.2.2.1, hsm.2.2.2 hLge⟩
  · exact ⟨deployed_rns30_chains_valid.2.2.1, by decide⟩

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

end Hfhss.IndCpaDAndVerifyBeforeDecrypt
