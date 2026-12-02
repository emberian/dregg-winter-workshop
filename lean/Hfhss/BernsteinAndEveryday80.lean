import Hfhss.DarkPouw
import Hfhss.MaxFreeSoftmax
import Hfhss.Tactics
import Hfhss.ThreeCustodianNoise
import Hfhss.SettlementSoundness
import Hfhss.TracedMatrixHss

/-!
# Bernstein Sub-Gaussian Enclosures, `Standard128` vs. `Everyday80` Reductions, & Compact Mod-`Q` Hints

Mechanizes the deployed Compact-MLWE parameters and reductions of `dark-pouw.h` / `dark-pouw.cpp`
and `crates/dark-pouw/src/{bonsai_ternary_pouw.rs, private_finetune.rs}`:

1. **Certified Rational Bernstein Tail Enclosure (`bernsteinTailBelow`)**:
   Using the rational upper bound `ln 2 < 693147181 / 1000000000` (proved in `lean-real/HfhssReal/Bernstein.lean`
   against Mathlib's `Real.log_two_lt_d9` and linked directly to the real Bernstein tail theorem
   `Pr[|∑ z_i| ≥ τ] ≤ 2 * exp(-τ^2 / (2 (V + M τ / 3)))`), certifies `2 * exp(-τ^2 / (2 (V + M τ / 3))) ≤ 2^(-targetBits)`
   purely via exact integer arithmetic.
2. **Exact Deployed `Standard128` & `Everyday80` Parameter Rows Fed Into Decryption & Settlement**:
   - `PRIMES = [251, 241, 239, 233, 229, 227]`, `Q4 = 3,368,562,317`, `Q5 = 771,400,770,593`, `Q6 = 175,107,974,924,611`.
   - `CMLWE_D_LWE_BY_PLANES` (`Standard128`: `2560`) and `CMLWE_D_LWE_80_BY_PLANES` (`Everyday80`: `4: 1216, 5: 1472, 6: 1792`).
   - All `K ∈ {5120, 6144, 17408}` and `L ∈ {1, 12, 16, 127}` rows verified for Bernstein tail (`2^-80` / `2^-64` union
     for `Standard128`, `2^-52` / `2^-36` union for `Everyday80`), exact `ThreeCustodianNoise.jointOut` recovery inside
     `|e| < Δ/4`, and Freivalds settlement soundness.
   - **Single-prime `p61` settlement threshold (`single_prime_p61_settlement_sound_when_twice_bound_lt_p61`)**:
     proves 2-probe `GF(p61)` settlement has error `≤ p61^-2 < 2^-121` whenever `2 * totalBound < p61`,
     instantiated for every 4-plane and 5-plane `Everyday80` row.
   - **Concrete falsifier (`overflows_single_prime_p61_at_q6_k17408_l127`)**:
     proves that at `Everyday80` with `6` planes (`Q6`, `K = 17408`, `L = 127`), `2 * totalBound > p61`,
     and constructs an admissible forged `(Y_c, Z_wrap)` within `(|Y_c| ≤ H6, |Z_wrap| ≤ z_max)` that passes
     100% of single-prime `p61` probes while failing exact integer equality — proving fallback to `(p61, M61)`
     is mandatory (where 2-probe dual-prime soundness still gives `< 2^-121`).
   - **Activation-window falsifier (`aligned_activation_exceeds_bernstein_mbias_at_q4_k17408`)**:
     shows why the dense `K = 17408, L = 1` Everyday80 chooser moves from four to five planes.
3. **Exact Mod-`Q` Hint Linearity (`crt_partials_eq_mod_q_hint`) & Lossless `int16 + Outlier` Packing (`pack_i16_lossless`)**.
-/

namespace Hfhss.BernsteinAndEveryday80

open Hfhss.DarkPouw
open Hfhss.DarkPouw.Settlement
open Hfhss.ThreeCustodianNoise

/-! ## 1. Certified Rational Bernstein Exponent Inequality -/

/-- Exact rational upper bound on `ln 2` (`693147181 / 1000000000 > ln 2`), certified in `HfhssReal.Bernstein`. -/
def ln2HiNum : Nat := 693147181
def ln2HiDen : Nat := 1000000000

/-- Exact integer certificate for `τ^2 / (2 * (V + M * τ / 3) * (ln2HiNum / ln2HiDen)) ≥ targetBits + 1`,
    where `V = vNum / vDen` and `M = mNum / mDen`.
    Since `ln 2 < ln2HiNum / ln2HiDen`, this implies
    `2 * exp(-τ^2 / (2 * (V + M * τ / 3))) ≤ 2^(-targetBits)` over `ℝ` (`HfhssReal.Bernstein`). -/
def bernsteinTailBelow (vNum vDen mNum mDen tau targetBits : Nat) : Prop :=
  0 < vDen ∧ 0 < mDen ∧
  2 * (targetBits + 1) * ln2HiNum * (3 * vNum * mDen + mNum * tau * vDen)
    ≤ 3 * vDen * mDen * ln2HiDen * (tau * tau)

instance (vNum vDen mNum mDen tau targetBits : Nat) :
    Decidable (bernsteinTailBelow vNum vDen mNum mDen tau targetBits) := by
  unfold bernsteinTailBelow; infer_instance

/-- Monotonicity: a larger `targetBits` certificate implies every smaller `targetBits' ≤ targetBits`. -/
theorem bernsteinTailBelow_mono {vNum vDen mNum mDen tau b1 b2 : Nat}
    (hb : b1 ≤ b2) (h : bernsteinTailBelow vNum vDen mNum mDen tau b2) :
    bernsteinTailBelow vNum vDen mNum mDen tau b1 := by
  refine ⟨h.1, h.2.1, ?_⟩
  have h1 : 2 * (b1 + 1) ≤ 2 * (b2 + 1) := by omega
  have h2 := Nat.mul_le_mul_right (ln2HiNum * (3 * vNum * mDen + mNum * tau * vDen)) h1
  have hlhs : 2 * (b1 + 1) * ln2HiNum * (3 * vNum * mDen + mNum * tau * vDen)
      = 2 * (b1 + 1) * (ln2HiNum * (3 * vNum * mDen + mNum * tau * vDen)) := by
    rw [Nat.mul_assoc]
  have hrhs : 2 * (b2 + 1) * ln2HiNum * (3 * vNum * mDen + mNum * tau * vDen)
      = 2 * (b2 + 1) * (ln2HiNum * (3 * vNum * mDen + mNum * tau * vDen)) := by
    rw [Nat.mul_assoc]
  have h3 := h.2.2
  rw [hrhs] at h3
  rw [hlhs]
  exact Nat.le_trans h2 h3

/-- 3-custodian `cmlwe` noise (`e_p ∈ {-1, 0, 1}` w.p. `(1/8, 3/4, 1/8)` each):
    per-coordinate sum `e_k = e_{0,k} + e_{1,k} + e_{2,k}` has exact variance `3/4` and `|e_k| ≤ 3`.
    Against column weights with `∑ w_k^2 ≤ colL2Sq` and `|w_k| ≤ L`, `V = 3 * colL2Sq / 4` and `M = 3 * L`. -/
def cmlweBernsteinBelow (colL2Sq L tau targetBits : Nat) : Prop :=
  bernsteinTailBelow (3 * colL2Sq) 4 (3 * L) 1 tau targetBits

instance (colL2Sq L tau targetBits : Nat) : Decidable (cmlweBernsteinBelow colL2Sq L tau targetBits) := by
  unfold cmlweBernsteinBelow; infer_instance

/-- Variance verification of a single custodian's noise draw (`-1, 0, +1` with weights `1 : 6 : 1`,
    total `8`, mean `0`, variance `2 / 8 = 1 / 4`), so 3 independent custodians have variance `3 / 4`. -/
theorem cmlwe_single_and_three_custodian_noise_var :
    ((-1 : Int) * 1 + 0 * 6 + 1 * 1 = 0) ∧
    (1 * ((-1 : Int) * (-1)) + 6 * (0 * 0) + 1 * (1 * 1) = 2) ∧
    (3 * 2 * 4 = 3 * 8) := by
  decide

/-! ## 2. Exact Deployed `Standard128` & `Everyday80` Parameter Structs (`dark-pouw.h`) -/

def cmlwePrimes : List Nat := [251, 241, 239, 233, 229, 227]
def primes4 : List Nat := [251, 241, 239, 233]
def primes5 : List Nat := [251, 241, 239, 233, 229]
def primes6 : List Nat := [251, 241, 239, 233, 229, 227]

def Q4 : Nat := prodList primes4
def Q5 : Nat := prodList primes5
def Q6 : Nat := prodList primes6

def H4 : Nat := (Q4 - 1) / 2
def H5 : Nat := (Q5 - 1) / 2
def H6 : Nat := (Q6 - 1) / 2

theorem deployed_moduli_values :
    Q4 = 3368562317 ∧ H4 = 1684281158 ∧
    Q5 = 771400770593 ∧ H5 = 385700385296 ∧
    Q6 = 175107974924611 ∧ H6 = 87553987462305 := by
  decide

inductive SecurityLevel where
  | standard128
  | everyday80
  deriving DecidableEq, Repr

/-- Exact `CMLWE_D_LWE_BY_PLANES` and `CMLWE_D_LWE_80_BY_PLANES` tables from `dark-pouw.h`. -/
def minSecureDLwe : SecurityLevel → Nat → Nat
  | .standard128, 1 => 2560
  | .standard128, 2 => 2560
  | .standard128, 3 => 2560
  | .standard128, 4 => 2560
  | .standard128, 5 => 2560
  | .standard128, 6 => 2560
  | .standard128, 7 => 3072
  | .standard128, 8 => 3584
  | .standard128, 9 => 4096
  | .everyday80, 1 => 512
  | .everyday80, 2 => 640
  | .everyday80, 3 => 960
  | .everyday80, 4 => 1216
  | .everyday80, 5 => 1472
  | .everyday80, 6 => 1792
  | .everyday80, 7 => 2048
  | .everyday80, 8 => 2368
  | .everyday80, 9 => 2624
  | _, _ => 0

/-- Successful branch of `cmlwe_d_lwe_refusal`, including invalid plane counts. -/
def dimensionAccepted (sec : SecurityLevel) (planes d : Nat) : Bool :=
  decide (1 ≤ planes ∧ planes ≤ 9 ∧ minSecureDLwe sec planes ≤ d ∧ d % 16 = 0)

def modulusOfPlanes : Nat → Nat
  | 4 => Q4
  | 5 => Q5
  | 6 => Q6
  | _ => 0

/-- Settlement `z_max` and `total_bound` matching `dark-pouw.cpp:3013-3014` and `private_finetune.rs:552-556`. -/
def zMaxOf (q colL1 : Nat) : Nat :=
  (((q - 1) / 2) * (colL1 + 1)) / q + 1

def totalBoundOf (q colL1 : Nat) : Nat :=
  let h := (q - 1) / 2
  let zm := zMaxOf q colL1
  h * colL1 + h + q * zm

/-- A deployed Compact-MLWE parameter row (`dark-pouw.h` / `choose_params_3pc`). -/
structure DeployedRow where
  sec : SecurityLevel
  nPlanes : Nat
  dLwe : Nat
  k : Nat
  L : Nat
  deltaBits : Nat
  mBias : Nat
  perEntryBits : Nat
  unionLog2Entries : Nat
  unionBits : Nat
  settleProbes : Nat
  useDualM61 : Bool

def DeployedRow.q (r : DeployedRow) : Nat := modulusOfPlanes r.nPlanes
def DeployedRow.h (r : DeployedRow) : Nat := (r.q - 1) / 2
def DeployedRow.delta (r : DeployedRow) : Nat := 2 ^ r.deltaBits
def DeployedRow.quarter (r : DeployedRow) : Nat := 2 ^ (r.deltaBits - 2)
def DeployedRow.tau (r : DeployedRow) : Nat := r.quarter - 1
def DeployedRow.colL1 (r : DeployedRow) : Nat := r.k * r.L
def DeployedRow.colL2Sq (r : DeployedRow) : Nat := r.k * (r.L * r.L)
def DeployedRow.zMax (r : DeployedRow) : Nat := zMaxOf r.q r.colL1
def DeployedRow.totalBound (r : DeployedRow) : Nat := totalBoundOf r.q r.colL1

/-- Structural admissibility of a deployed row:
    1. `dLwe ≥ minSecureDLwe sec nPlanes` and `dLwe % 16 = 0`;
    2. `deltaBits ≥ 2` and `joint_round` window covers `[-mBias, mBias]`;
    3. Bernstein tail `< 2^(-perEntryBits)` per entry and `unionBits + unionLog2Entries ≤ perEntryBits`;
    4. Settlement modulus covers `2 * totalBound`: `< p61` if single-prime, else `< p61 * m61`. -/
def DeployedRow.Valid (r : DeployedRow) : Prop :=
  0 < r.q ∧
  minSecureDLwe r.sec r.nPlanes ≤ r.dLwe ∧
  r.dLwe % 16 = 0 ∧
  2 ≤ r.deltaBits ∧
  0 < r.mBias ∧
  r.delta * (2 * r.mBias) + r.delta / 2 ≤ r.h ∧
  r.unionBits + r.unionLog2Entries ≤ r.perEntryBits ∧
  cmlweBernsteinBelow r.colL2Sq r.L r.tau r.perEntryBits ∧
  (if r.useDualM61 then 2 * r.totalBound < p61 * m61 else 2 * r.totalBound < p61)

instance (r : DeployedRow) : Decidable r.Valid := by
  unfold DeployedRow.Valid; infer_instance

/-- Deployed `Standard128` rows (`K ∈ {5120, 6144, 17408}`, `L ∈ {1, 12, 16, 127}`,
    `P < 2^-80` per entry, `P < 2^-64` union over `2^16`, 3-probe dual `(p61, M61)` settlement). -/
def std128_k5120_l1   : DeployedRow := ⟨.standard128, 4, 2560,  5120,   1, 12,   205599, 80, 16, 64, 3, true⟩
def std128_k6144_l1   : DeployedRow := ⟨.standard128, 4, 2560,  6144,   1, 12,   205599, 80, 16, 64, 3, true⟩
def std128_k17408_l1  : DeployedRow := ⟨.standard128, 5, 2560, 17408,   1, 13,  2210816, 80, 16, 64, 3, true⟩
def std128_k5120_l12  : DeployedRow := ⟨.standard128, 5, 2560,  5120,  12, 16,  2942659, 80, 16, 64, 3, true⟩
def std128_k6144_l12  : DeployedRow := ⟨.standard128, 5, 2560,  6144,  12, 16,  2942659, 80, 16, 64, 3, true⟩
def std128_k17408_l12 : DeployedRow := ⟨.standard128, 5, 2560, 17408,  12, 16,  2942659, 80, 16, 64, 3, true⟩
def std128_k5120_l16  : DeployedRow := ⟨.standard128, 5, 2560,  5120,  16, 16,  2942659, 80, 16, 64, 3, true⟩
def std128_k6144_l16  : DeployedRow := ⟨.standard128, 5, 2560,  6144,  16, 16,  2942659, 80, 16, 64, 3, true⟩
def std128_k17408_l16 : DeployedRow := ⟨.standard128, 6, 2560, 17408,  16, 17, 35373056, 80, 16, 64, 3, true⟩
def std128_k5120_l127 : DeployedRow := ⟨.standard128, 6, 2560,  5120, 127, 19, 82580480, 80, 16, 64, 3, true⟩
def std128_k6144_l127 : DeployedRow := ⟨.standard128, 6, 2560,  6144, 127, 19, 83497988, 80, 16, 64, 3, true⟩
def std128_k17408_l127 : DeployedRow := ⟨.standard128, 6, 2560, 17408, 127, 20, 41748993, 80, 16, 64, 3, true⟩

/-- Deployed `Everyday80` rows (`K ∈ {5120, 6144, 17408}`, `L ∈ {1, 12, 16, 127}`,
    Plane count depends on both the width and the group scale, with
    `P < 2^-52` per entry, `P < 2^-36` union over `2^16`, 2-probe single-prime `p61` at 4/5 planes
    and automatic dual-prime `(p61, M61)` fallback at 6 planes). -/
def ev80_k5120_l1    : DeployedRow := ⟨.everyday80, 4, 1216,  5120,   1, 12,   205599, 52, 16, 36, 2, false⟩
def ev80_k6144_l1    : DeployedRow := ⟨.everyday80, 4, 1216,  6144,   1, 12,   205599, 52, 16, 36, 2, false⟩
def ev80_k17408_l1   : DeployedRow := ⟨.everyday80, 5, 1472, 17408,   1, 12,  2210816, 52, 16, 36, 2, false⟩
def ev80_k5120_l12   : DeployedRow := ⟨.everyday80, 5, 1472,  5120,  12, 15,  5885320, 52, 16, 36, 2, false⟩
def ev80_k6144_l12   : DeployedRow := ⟨.everyday80, 5, 1472,  6144,  12, 15,  5885320, 52, 16, 36, 2, false⟩
def ev80_k17408_l12  : DeployedRow := ⟨.everyday80, 5, 1472, 17408,  12, 16,  2942659, 52, 16, 36, 2, false⟩
def ev80_k5120_l16   : DeployedRow := ⟨.everyday80, 5, 1472,  5120,  16, 16,  2942659, 52, 16, 36, 2, false⟩
def ev80_k6144_l16   : DeployedRow := ⟨.everyday80, 5, 1472,  6144,  16, 16,  2942659, 52, 16, 36, 2, false⟩
def ev80_k17408_l16  : DeployedRow := ⟨.everyday80, 6, 1792, 17408,  16, 16, 35373056, 52, 16, 36, 2, true⟩
def ev80_k5120_l127  : DeployedRow := ⟨.everyday80, 6, 1792,  5120, 127, 19, 82580480, 52, 16, 36, 2, true⟩
def ev80_k6144_l127  : DeployedRow := ⟨.everyday80, 6, 1792,  6144, 127, 19, 83497988, 52, 16, 36, 2, true⟩
def ev80_k17408_l127 : DeployedRow := ⟨.everyday80, 6, 1792, 17408, 127, 19, 83497988, 52, 16, 36, 2, true⟩

def allStandard128Rows : List DeployedRow :=
  [std128_k5120_l1, std128_k6144_l1, std128_k17408_l1,
   std128_k5120_l12, std128_k6144_l12, std128_k17408_l12,
   std128_k5120_l16, std128_k6144_l16, std128_k17408_l16,
   std128_k5120_l127, std128_k6144_l127, std128_k17408_l127]

def allEveryday80SinglePrimeRows : List DeployedRow :=
  [ev80_k5120_l1, ev80_k6144_l1, ev80_k17408_l1,
   ev80_k5120_l12, ev80_k6144_l12, ev80_k17408_l12,
   ev80_k5120_l16, ev80_k6144_l16]

def allEveryday80DualFallbackRows : List DeployedRow :=
  [ev80_k17408_l16, ev80_k5120_l127, ev80_k6144_l127, ev80_k17408_l127]

/-- Every deployed `Standard128` row satisfies `DeployedRow.Valid` (LWE dim, rounding window,
    Bernstein `< 2^-80` per entry / `< 2^-64` union, and `(p61, M61)` settlement range). -/
theorem all_standard128_rows_valid :
    ∀ r ∈ allStandard128Rows, r.Valid ∧ r.useDualM61 = true ∧ r.settleProbes = 3 := by
  decide

/-- Every deployed `Everyday80` 4-plane and 5-plane row satisfies `DeployedRow.Valid` with
    single-prime `p61` settlement (`2 * totalBound < p61`, Bernstein `< 2^-52` / `< 2^-36` union). -/
theorem all_everyday80_single_prime_rows_valid :
    ∀ r ∈ allEveryday80SinglePrimeRows, r.Valid ∧ r.useDualM61 = false ∧ r.settleProbes = 2 := by
  decide

/-- Every deployed `Everyday80` 6-plane row satisfies `DeployedRow.Valid` with
    dual-prime `(p61, M61)` fallback (`2 * totalBound < p61 * M61`, 2 probes each). -/
theorem all_everyday80_dual_fallback_rows_valid :
    ∀ r ∈ allEveryday80DualFallbackRows, r.Valid ∧ r.useDualM61 = true ∧ r.settleProbes = 2 := by
  decide

/-- Cross-check the dense `choose_params_3pc` table against the integer parts of
the chooser and the ciphertext-lift branch. The weight-scanning API uses the
observed norms of each quantized matrix and can select a different row. -/
theorem dense_chooser_windows_and_probes :
    let rows := allStandard128Rows ++ allEveryday80SinglePrimeRows ++ allEveryday80DualFallbackRows
    rows.length = 24 ∧
    (∀ sec ∈ [SecurityLevel.standard128, .everyday80], ∀ k ∈ [5120, 6144, 17408],
      ∀ scale ∈ [1, 12, 16, 127], rows.any (fun r => r.sec == sec && r.k == k && r.L == scale)) ∧
    ∀ r ∈ rows, dimensionAccepted r.sec r.nPlanes r.dLwe = true ∧
      r.dLwe = minSecureDLwe r.sec r.nPlanes ∧
      r.mBias = min (127 * r.colL1) (((r.h - r.delta / 2) / r.delta - 1) / 2) ∧
      14 * r.colL1 ≤ r.mBias ∧
      r.useDualM61 = !(decide (r.sec = .everyday80 ∧ 2 * r.totalBound < p61)) := by decide

/-! ## 3. Deployed Row -> Exact Joint-Rounding Reduction -/

/-- Any valid deployed row decrypts `m ∈ [-mBias, mBias]` with zero error for every dealer pad
    whenever the realized inner-product noise `e` satisfies `|e| ≤ r.tau` (which holds except with
    Bernstein probability `≤ 2^(-r.perEntryBits)` per entry). -/
theorem deployed_row_joint_round_exact (r : DeployedRow) (hv : r.Valid)
    (m e r_lo bit r_low b : Int)
    (he : e.natAbs ≤ r.tau)
    (hmLo : -(r.mBias : Int) ≤ m) (hmHi : m ≤ (r.mBias : Int))
    (hr0 : 0 ≤ r_lo) (hr1 : r_lo < (r.h : Int)) (hbit : bit = 0 ∨ bit = 1)
    (hl0 : 0 ≤ r_low) (hl1 : r_low < 2 * (r.quarter : Int)) (hb : b = 0 ∨ b = 1) :
    jointOut (r.h : Int) (r.quarter : Int) (r.mBias : Int) r_lo bit r_low b
      (offsetPhase (r.quarter : Int) (r.mBias : Int) m e) = m := by
  have hdb : 2 ≤ r.deltaBits := hv.2.2.2.1
  have hqnat : 0 < r.quarter := Nat.pow_pos (by decide)
  have hqpos : 0 < (r.quarter : Int) := by omega
  have hdelta_eq : r.delta = 4 * r.quarter := by
    unfold DeployedRow.delta DeployedRow.quarter
    have : r.deltaBits = (r.deltaBits - 2) + 2 := by omega
    conv => lhs; rw [this, Nat.pow_add]
    omega
  have hwin : 4 * (r.quarter : Int) * (m + (r.mBias : Int)) + 2 * (r.quarter : Int) ≤ (r.h : Int) := by
    have hwinNat : r.delta * (2 * r.mBias) + r.delta / 2 ≤ r.h := hv.2.2.2.2.2.1
    rw [hdelta_eq] at hwinNat
    have hhalf_eq : 4 * r.quarter / 2 = 2 * r.quarter := by omega
    rw [hhalf_eq] at hwinNat
    have hwinInt : 4 * (r.quarter : Int) * (2 * (r.mBias : Int)) + 2 * (r.quarter : Int) ≤ (r.h : Int) := by
      have hcast : ((4 * r.quarter * (2 * r.mBias) + 2 * r.quarter : Nat) : Int) ≤ (r.h : Int) :=
        Int.ofNat_le.mpr hwinNat
      push_cast at hcast
      omega
    have hsum : m + (r.mBias : Int) ≤ 2 * (r.mBias : Int) := by omega
    have hmul : 4 * (r.quarter : Int) * (m + (r.mBias : Int))
        ≤ 4 * (r.quarter : Int) * (2 * (r.mBias : Int)) :=
      Int.mul_le_mul_of_nonneg_left hsum (by omega)
    omega
  have htau : (r.tau : Int) = (r.quarter : Int) - 1 := by
    unfold DeployedRow.tau
    omega
  apply joint_round_exact (r.h : Int) (r.quarter : Int) (r.mBias : Int) m e r_lo bit r_low b hqpos
    (by omega) (by omega) (by omega) hwin hr0 hr1 hbit hl0 hl1 hb

/-- Feed the squared, integer Cauchy–Schwarz guard into the deployed decoder.
The hypothesis uses the exact norms of this input and weight column. -/
theorem joint_round_exact_of_squared_norm_guard (r : DeployedRow) (hv : r.Valid)
    (x w : Fin r.k → Int) (e r_lo bit r_low b : Int)
    (hGuard : MaxFreeSoftmax.sqn r.k x * MaxFreeSoftmax.sqn r.k w ≤ (r.mBias : Int) * r.mBias)
    (he : e.natAbs ≤ r.tau) (hr0 : 0 ≤ r_lo) (hr1 : r_lo < (r.h : Int))
    (hbit : bit = 0 ∨ bit = 1) (hl0 : 0 ≤ r_low) (hl1 : r_low < 2 * (r.quarter : Int))
    (hb : b = 0 ∨ b = 1) :
    let m := MaxFreeSoftmax.dotZ r.k x w
    jointOut (r.h : Int) (r.quarter : Int) (r.mBias : Int) r_lo bit r_low b
      (offsetPhase (r.quarter : Int) (r.mBias : Int) m e) = m := by
  have h := Int.le_trans (MaxFreeSoftmax.cauchy_schwarz r.k x w) hGuard
  obtain ⟨lo, hi⟩ := MaxFreeSoftmax.abs_le_of_sq_le _ _ (Int.natCast_nonneg _) h
  exact deployed_row_joint_round_exact r hv _ e r_lo bit r_low b he lo hi hr0 hr1 hbit hl0 hl1 hb

/-! ## 4. Single-Prime `p61` & Dual-Prime `(p61, M61)` Freivalds Settlement Threshold Theorems -/

theorem two_pow_121_lt_p61_sq : 2 ^ 121 < p61 ^ 2 := by decide
theorem two_pow_121_lt_m61_sq : 2 ^ 121 < m61 ^ 2 := by decide

/-- **Single-prime `p61` settlement threshold theorem**:
    Whenever `2 * (H * l1 + H + Q * z_max) < p61`, ANY forged `(Y_c, Z_wrap)` within the range checks
    (`|B_c|, |Y_c| ≤ H`, `|Z_wrap| ≤ z_max`, `||W_j||_1 ≤ l1`) whose integer equation
    `Y_c + Q * Z_wrap ≠ B_c * W` fails at some entry `(i0, j0)` is NOT divisible by `p61`, so
    `s` independent `GF(p61)` probes accept on at most a `p61^-s` fraction of probe tuples. -/
theorem single_prime_p61_settlement_sound_when_twice_bound_lt_p61 {m l n : Nat}
    (H Q zmax l1 s : Nat) (Bc : DarkPouw.Mat Int m l) (W : DarkPouw.Mat Int l n) (Yc Z : DarkPouw.Mat Int m n)
    (hB : ∀ i t, (Bc i t).natAbs ≤ H) (hY : ∀ i j, (Yc i j).natAbs ≤ H)
    (hZ : ∀ i j, (Z i j).natAbs ≤ zmax) (hW : ∀ j, sumFinNat l (fun t => (W t j).natAbs) ≤ l1)
    (hT : 2 * (H * l1 + H + Q * zmax) < p61)
    (hne : ∃ i j, Yc i j + (Q : Int) * Z i j ≠ (Bc * W) i j) :
    tupleCount p61 n s (allProbes (legAccept p61 Bc W (fun i j => Yc i j + (Q : Int) * Z i j)) s) * p61 ^ s
      ≤ p61 ^ (n * s) := by
  obtain ⟨i0, j0, hij⟩ := hne
  have hAW : ((Bc * W) i0 j0).natAbs ≤ H * l1 :=
    Nat.le_trans (natAbs_ringSum_mul_le_l1 H l (fun t => Bc i0 t) (fun t => W t j0) (fun t => hB i0 t))
      (Nat.mul_le_mul_left _ (hW j0))
  have hX : (Yc i0 j0 + (Q : Int) * Z i0 j0).natAbs ≤ H + Q * zmax := by
    have h1 := Int.natAbs_add_le (Yc i0 j0) ((Q : Int) * Z i0 j0)
    have h2 : ((Q : Int) * Z i0 j0).natAbs = Q * (Z i0 j0).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have := hY i0 j0
    have := Nat.mul_le_mul_left Q (hZ i0 j0)
    omega
  have hdiff_lt : (Yc i0 j0 + (Q : Int) * Z i0 j0 - (Bc * W) i0 j0).natAbs < p61 := by
    have := Int.natAbs_sub_le (Yc i0 j0 + (Q : Int) * Z i0 j0) ((Bc * W) i0 j0)
    omega
  have hndvd : ¬ ((p61 : Nat) : Int) ∣ (Yc i0 j0 + (Q : Int) * Z i0 j0) - (Bc * W) i0 j0 := by
    intro hd
    rw [Int.ofNat_dvd_left] at hd
    have hpos : 0 < (Yc i0 j0 + (Q : Int) * Z i0 j0 - (Bc * W) i0 j0).natAbs := by omega
    have hle := Nat.le_of_dvd hpos hd
    omega
  have hleg := leg_count_mul_le (by decide) p61_is_prime
    Bc W (fun i j => Yc i j + (Q : Int) * Z i j) i0 j0 hndvd
  exact tupleCount_allProbes_le p61 n _ hleg s

/-- At `s = 2` probes (`Everyday80` 4-plane & 5-plane rows), single-prime `p61` settlement has
    strict forgery probability `< 2^-121` (`p61^-2 < 2^-121.9`). -/
theorem everyday80_single_prime_row_lt_2pow_neg121 {m n : Nat}
    (r : DeployedRow) (hr : r ∈ allEveryday80SinglePrimeRows)
    (Bc : DarkPouw.Mat Int m r.k) (W : DarkPouw.Mat Int r.k n) (Yc Z : DarkPouw.Mat Int m n)
    (hB : ∀ i t, (Bc i t).natAbs ≤ r.h) (hY : ∀ i j, (Yc i j).natAbs ≤ r.h)
    (hZ : ∀ i j, (Z i j).natAbs ≤ r.zMax) (hW : ∀ j, sumFinNat r.k (fun t => (W t j).natAbs) ≤ r.colL1)
    (hne : ∃ i j, Yc i j + (r.q : Int) * Z i j ≠ (Bc * W) i j) :
    tupleCount p61 n 2 (allProbes (legAccept p61 Bc W (fun i j => Yc i j + (r.q : Int) * Z i j)) 2) * 2 ^ 121
      < p61 ^ (n * 2) := by
  have ⟨hval, hdual, _⟩ := all_everyday80_single_prime_rows_valid r hr
  have hT : 2 * (r.h * r.colL1 + r.h + r.q * r.zMax) < p61 := by
    have h9 := hval.2.2.2.2.2.2.2.2
    rw [hdual] at h9
    simpa [DeployedRow.totalBound, totalBoundOf, DeployedRow.h, DeployedRow.zMax] using h9
  have hcnt := single_prime_p61_settlement_sound_when_twice_bound_lt_p61 r.h r.q r.zMax r.colL1 2
    Bc W Yc Z hB hY hZ hW hT hne
  have hpos : 0 < p61 ^ (n * 2) := Nat.pow_pos (by decide)
  rcases Nat.eq_zero_or_pos (tupleCount p61 n 2 (allProbes (legAccept p61 Bc W (fun i j => Yc i j + (r.q : Int) * Z i j)) 2)) with h0 | hc
  · rw [h0, Nat.zero_mul]; exact hpos
  · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left two_pow_121_lt_p61_sq hc) hcnt

/-- Prime and mask width of each `field_stream::next_below` settlement draw. -/
inductive ProbeField where
  | settledP61 | settledM61 | lpnM31

def ProbeField.modulus : ProbeField → Nat
  | .settledP61 => p61 | .settledM61 => m61 | .lpnM31 => 2 ^ 31 - 1

def ProbeField.bits : ProbeField → Nat
  | .settledP61 | .settledM61 => 61 | .lpnM31 => 31

/-- The doubling loop stops at the stated width, before any u64 shift can wrap. -/
theorem ProbeField.mask_width (f : ProbeField) :
    2 ^ (f.bits - 1) < f.modulus ∧ f.modulus ≤ 2 ^ f.bits ∧ f.bits < 64 := by
  cases f <;> decide

/-- One iteration. A rejected word causes the C++ sampler to draw again. -/
def ProbeField.draw (f : ProbeField) (word : UInt64) : Option Nat :=
  let masked := word.toNat &&& (2 ^ f.bits - 1)
  if masked < f.modulus then some masked else none

/-- Every accepted residue has the same set of possible high parts. Each high
part encodes a distinct 64-bit word and division recovers it. Thus one uniform
word, conditioned on acceptance, gives a uniform residue in each of the three
deployed fields. This is a counting statement about the sampler input. -/
theorem probe_draw_uniform_fibers (f : ProbeField) (residue : Fin f.modulus) :
    (∀ hi : Fin (2 ^ (64 - f.bits)),
      let word := UInt64.ofNat (hi.val * 2 ^ f.bits + residue.val)
      f.draw word = some residue.val ∧ word.toNat / 2 ^ f.bits = hi.val) ∧
    (∀ word : UInt64, f.draw word = some residue.val →
      word.toNat / 2 ^ f.bits < 2 ^ (64 - f.bits) ∧
      word.toNat = word.toNat / 2 ^ f.bits * 2 ^ f.bits + residue.val) := by
  have hr := residue.isLt
  have hmask := (f.mask_width).2.1
  constructor
  · intro hi
    have hh := hi.isLt
    cases f <;> simp only [ProbeField.draw, ProbeField.bits, ProbeField.modulus,
      Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_ofNat'] at * <;>
      split <;> simp_all <;> omega
  · intro word hw
    have h64 := word.toNat_lt
    cases f <;> simp only [ProbeField.draw, ProbeField.bits, ProbeField.modulus,
      Nat.and_two_pow_sub_one_eq_mod] at * <;> split at hw <;> simp_all <;> omega

/-- C++ checks the same number of columns over both primes in a dual-prime lift. -/
theorem dual_prime_probe_settlement_sound {m l n : Nat}
    (s bits : Nat) (hpBits : 2 ^ bits < p61 ^ s) (hmBits : 2 ^ bits < m61 ^ s)
    (H Q zmax l1 : Nat) (Bc : DarkPouw.Mat Int m l) (W : DarkPouw.Mat Int l n) (Yc Z : DarkPouw.Mat Int m n)
    (hB : ∀ i t, (Bc i t).natAbs ≤ H) (hY : ∀ i j, (Yc i j).natAbs ≤ H)
    (hZ : ∀ i j, (Z i j).natAbs ≤ zmax) (hW : ∀ j, sumFinNat l (fun t => (W t j).natAbs) ≤ l1)
    (hT : 2 * (H * l1 + H + Q * zmax) < p61 * m61)
    (hne : ∃ i j, Yc i j + (Q : Int) * Z i j ≠ (Bc * W) i j) :
    (tupleCount p61 n s (allProbes (legAccept p61 Bc W (fun i j => Yc i j + (Q : Int) * Z i j)) s) *
     tupleCount m61 n s (allProbes (legAccept m61 Bc W (fun i j => Yc i j + (Q : Int) * Z i j)) s)) * 2 ^ bits
      < p61 ^ (n * s) * m61 ^ (n * s) := by
  obtain ⟨i0, j0, hij⟩ := hne
  let X : DarkPouw.Mat Int m n := fun i j => Yc i j + (Q : Int) * Z i j
  have hAW : ((Bc * W) i0 j0).natAbs ≤ H * l1 :=
    Nat.le_trans (natAbs_ringSum_mul_le_l1 H l (fun t => Bc i0 t) (fun t => W t j0) (fun t => hB i0 t))
      (Nat.mul_le_mul_left _ (hW j0))
  have hX : (X i0 j0).natAbs ≤ H + Q * zmax := by
    dsimp only [X]
    have h1 := Int.natAbs_add_le (Yc i0 j0) ((Q : Int) * Z i0 j0)
    have h2 : ((Q : Int) * Z i0 j0).natAbs = Q * (Z i0 j0).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have := hY i0 j0; have := Nat.mul_le_mul_left Q (hZ i0 j0); omega
  have hlt : (X i0 j0 - (Bc * W) i0 j0).natAbs < p61 * m61 := by
    have := Int.natAbs_sub_le (X i0 j0) ((Bc * W) i0 j0); omega
  have hcop := p61_m61_coprime
  have hndvd : ¬ ((p61 : Nat) : Int) ∣ X i0 j0 - (Bc * W) i0 j0 ∨
               ¬ ((m61 : Nat) : Int) ∣ X i0 j0 - (Bc * W) i0 j0 := by
    by_cases hp : ((p61 : Nat) : Int) ∣ X i0 j0 - (Bc * W) i0 j0
    · right; intro hm
      rw [Int.ofNat_dvd_left] at hp hm
      have hboth := hcop.mul_dvd_of_dvd_of_dvd hp hm
      have hne' : X i0 j0 ≠ (Bc * W) i0 j0 := hij
      have hpos : 0 < (X i0 j0 - (Bc * W) i0 j0).natAbs := by omega
      have := Nat.le_of_dvd hpos hboth
      omega
    · exact Or.inl hp
  have hp_triv : tupleCount p61 n s (allProbes (legAccept p61 Bc W X) s) ≤ p61 ^ (n * s) :=
    tupleCount_le_total p61 n s (allProbes (legAccept p61 Bc W X) s)
  have hm_triv : tupleCount m61 n s (allProbes (legAccept m61 Bc W X) s) ≤ m61 ^ (n * s) :=
    tupleCount_le_total m61 n s (allProbes (legAccept m61 Bc W X) s)
  have hpos : 0 < p61 ^ (n * s) * m61 ^ (n * s) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  rcases Nat.eq_zero_or_pos (tupleCount p61 n s (allProbes (legAccept p61 Bc W X) s) *
      tupleCount m61 n s (allProbes (legAccept m61 Bc W X) s)) with h0 | hc
  · rw [h0, Nat.zero_mul]; exact hpos
  · rcases hndvd with hnp | hnm
    · have hleg := leg_k_count_mul_le (by decide) p61_is_prime Bc W X i0 j0 hnp s
      apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hpBits hc)
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul hleg hm_triv
    · have hleg := leg_k_count_mul_le (by decide) m61_is_prime Bc W X i0 j0 hnm s
      apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hmBits hc)
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul hp_triv hleg

/-- **Dual-prime 2-probe fallback soundness (`Everyday80` 6-plane rows)**:
    When `2 * totalBound < p61 * m61` and `2` independent probes are checked over BOTH `p61` and `m61`,
    any forgery passes on at most a `p61^-2 < 2^-121` fraction of `(p61^2 × m61^2)^n` probe tuples. -/
theorem dual_prime_two_probe_settlement_sound {m l n : Nat}
    (H Q zmax l1 : Nat) (Bc : DarkPouw.Mat Int m l) (W : DarkPouw.Mat Int l n) (Yc Z : DarkPouw.Mat Int m n)
    (hB : ∀ i t, (Bc i t).natAbs ≤ H) (hY : ∀ i j, (Yc i j).natAbs ≤ H)
    (hZ : ∀ i j, (Z i j).natAbs ≤ zmax) (hW : ∀ j, sumFinNat l (fun t => (W t j).natAbs) ≤ l1)
    (hT : 2 * (H * l1 + H + Q * zmax) < p61 * m61)
    (hne : ∃ i j, Yc i j + (Q : Int) * Z i j ≠ (Bc * W) i j) :
    (tupleCount p61 n 2 (allProbes (legAccept p61 Bc W (fun i j => Yc i j + (Q : Int) * Z i j)) 2) *
     tupleCount m61 n 2 (allProbes (legAccept m61 Bc W (fun i j => Yc i j + (Q : Int) * Z i j)) 2)) * 2 ^ 121
      < p61 ^ (n * 2) * m61 ^ (n * 2) :=
  dual_prime_probe_settlement_sound 2 121 two_pow_121_lt_p61_sq two_pow_121_lt_m61_sq
    H Q zmax l1 Bc W Yc Z hB hY hZ hW hT hne

/-- **Standard128 3-probe dual-prime settlement soundness (`≤ p61^-3 < 2^-182`)**:
    The ciphertext-lift verifier samples three columns in each field. -/
theorem standard128_row_settlement_sound {m n : Nat}
    (r : DeployedRow) (hr : r ∈ allStandard128Rows)
    (Bc : DarkPouw.Mat Int m r.k) (W : DarkPouw.Mat Int r.k n) (Yc Z : DarkPouw.Mat Int m n)
    (hB : ∀ i t, (Bc i t).natAbs ≤ r.h) (hY : ∀ i j, (Yc i j).natAbs ≤ r.h)
    (hZ : ∀ i j, (Z i j).natAbs ≤ r.zMax) (hW : ∀ j, sumFinNat r.k (fun t => (W t j).natAbs) ≤ r.colL1)
    (hne : ∃ i j, Yc i j + (r.q : Int) * Z i j ≠ (Bc * W) i j) :
    let X := fun i j => Yc i j + (r.q : Int) * Z i j
    (tupleCount p61 n 3 (allProbes (legAccept p61 Bc W X) 3) *
     tupleCount m61 n 3 (allProbes (legAccept m61 Bc W X) 3)) * 2 ^ 182
      < p61 ^ (n * 3) * m61 ^ (n * 3) := by
  have ⟨hval, hdual, _⟩ := all_standard128_rows_valid r hr
  have hT : 2 * (r.h * r.colL1 + r.h + r.q * r.zMax) < p61 * m61 := by
    have h9 := hval.2.2.2.2.2.2.2.2
    rw [hdual] at h9
    simpa [DeployedRow.totalBound, totalBoundOf, DeployedRow.h, DeployedRow.zMax] using h9
  exact dual_prime_probe_settlement_sound 3 182 (by decide) two_pow_182_lt_m61_cube
    r.h r.q r.zMax r.colL1 Bc W Yc Z hB hY hZ hW hT hne

/-- **Concrete Falsifier (`overflows_single_prime_p61_at_q6_k17408_l127`)**:
    At `Everyday80` with `6` planes (`Q6 = 175,107,974,924,611`, `K = 17408`, `L = 127`):
    1. `2 * totalBound >= p61` (`774,258,283,167,844,104,038 > p61`), while `2 * totalBound < p61 * m61`;
    2. There exists an admissible forged `(Y_c, Z_wrap)` with `|Y_c| = 42,918,314,169,254 ≤ H6` and
       `|Z_wrap| = 13,065 ≤ z_max = 1,105,409` satisfying `Y_c + Q6 * Z_wrap = p61 ≠ 0 = B_c * W`,
       which passes EVERY single-prime `GF(p61)` probe (`vecCount p61 1 ... = p61`)!
    This proves that single-prime `p61` settlement is unsound at `Q6, K = 17408, L = 127` and that
    the dynamic `use_m61 = !(is_80 && 2 * total_bound < P61)` fallback is load-bearing. -/
theorem overflows_single_prime_p61_at_q6_k17408_l127 :
    ¬ (2 * ev80_k17408_l127.totalBound < p61) ∧
    2 * ev80_k17408_l127.totalBound < p61 * m61 ∧
    (let Bc : DarkPouw.Mat Int 1 1 := fun _ _ => 0
     let W  : DarkPouw.Mat Int 1 1 := fun _ _ => 0
     let Yc : DarkPouw.Mat Int 1 1 := fun _ _ => 42918314169254
     let Zw : DarkPouw.Mat Int 1 1 := fun _ _ => 13065
     (42918314169254 : Nat) ≤ H6 ∧
     (13065 : Nat) ≤ ev80_k17408_l127.zMax ∧
     Yc ⟨0, by decide⟩ ⟨0, by decide⟩ + (Q6 : Int) * Zw ⟨0, by decide⟩ ⟨0, by decide⟩ = (p61 : Int) ∧
     Yc ⟨0, by decide⟩ ⟨0, by decide⟩ + (Q6 : Int) * Zw ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ (Bc * W) ⟨0, by decide⟩ ⟨0, by decide⟩ ∧
     vecCount p61 1 (legAccept p61 Bc W (fun i j => Yc i j + (Q6 : Int) * Zw i j)) = p61 ^ 1) := by
  refine ⟨by decide, by decide, ?_⟩
  intro Bc W Yc Zw
  have hAW : ∀ i j, (Bc * W) i j = 0 := fun _ _ => rfl
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rw [hAW]; decide
  · exact rejects_one_prime_leg_accepts_every_probe Bc W (fun i j => Yc i j + (Q6 : Int) * Zw i j)
      (fun i j => by
        rw [hAW, Int.sub_zero]
        have heq : Yc i j + (Q6 : Int) * Zw i j = (p61 : Int) := by decide
        rw [heq]; exact Int.dvd_refl _)

/-- A four-plane envelope at width 17408 would lose the aligned dot product.
The dense Everyday80 chooser moves this case to five planes. -/
theorem aligned_activation_exceeds_bernstein_mbias_at_q4_k17408 :
    let q4Bias := ((H4 - 4096 / 2) / 4096 - 1) / 2
    q4Bias < 127 * ev80_k17408_l1.colL1 ∧
    jointOut (H4 : Int) 1024 (q4Bias : Int) 0 0 0 0
      (offsetPhase 1024 (q4Bias : Int) 2210816 0) ≠ 2210816 ∧
    ev80_k17408_l1.nPlanes = 5 ∧ ev80_k17408_l1.mBias = 2210816 := by decide

/-! ## 5. Exact Mod-`Q` Hint Linearity (`crt_partials_eq_mod_q_hint`) -/

/-- Pairwise coprimality of a list of moduli. -/
def PairwiseCoprime : List Nat → Prop
  | [] => True
  | p :: ps => (∀ q ∈ ps, Nat.Coprime p q) ∧ PairwiseCoprime ps

def decPairwiseCoprime : (ps : List Nat) → Decidable (PairwiseCoprime ps)
  | [] => isTrue trivial
  | p :: ps =>
    letI := decPairwiseCoprime ps
    inferInstanceAs (Decidable ((∀ q ∈ ps, Nat.Coprime p q) ∧ PairwiseCoprime ps))

instance (ps : List Nat) : Decidable (PairwiseCoprime ps) := decPairwiseCoprime ps

theorem coprime_prodList_of_all {p : Nat} :
    ∀ ps : List Nat, (∀ q ∈ ps, Nat.Coprime p q) → Nat.Coprime p (prodList ps)
  | [], _ => Nat.coprime_one_right p
  | q :: ps, h =>
    Nat.Coprime.mul_right (h q List.mem_cons_self)
      (coprime_prodList_of_all ps (fun r hr => h r (List.mem_cons_of_mem q hr)))

/-- CRT divisibility for any pairwise-coprime prime list: if every `p ∈ ps` divides `x : Int`,
    then `prodList ps` divides `x`. -/
theorem prodList_dvd_int_of_all_dvd :
    ∀ (ps : List Nat), PairwiseCoprime ps → ∀ (x : Int),
      (∀ p ∈ ps, (p : Int) ∣ x) → (prodList ps : Int) ∣ x
  | [], _, _, _ => by simp [prodList]
  | p :: ps, ⟨hp, hps⟩, x, h => by
    have hd1 : (p : Int) ∣ x := h p List.mem_cons_self
    have hd2 : (prodList ps : Int) ∣ x :=
      prodList_dvd_int_of_all_dvd ps hps x (fun q hq => h q (List.mem_cons_of_mem p hq))
    have hcop : Nat.Coprime p (prodList ps) := coprime_prodList_of_all ps hp
    rw [Int.ofNat_dvd_left] at hd1 hd2 ⊢
    simpa [prodList] using hcop.mul_dvd_of_dvd_of_dvd hd1 hd2

theorem dvd_prodList_of_mem {p : Nat} : ∀ ps : List Nat, p ∈ ps → p ∣ prodList ps
  | [], h => nomatch h
  | q :: ps, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.dvd_mul_right p (prodList ps)
    · exact Nat.dvd_trans (dvd_prodList_of_mem ps h') (Nat.dvd_mul_left (prodList ps) q)

/-- Exact divisibility of matrix congruence (`MEq`): `m ∣ (U - V) i j` for all `i, j`. -/
def MatCong (m : Int) {r c : Nat} (U V : DarkPouw.Mat Int r c) : Prop :=
  ∀ i j, m ∣ U i j - V i j

theorem matCong_mul_right {m : Int} {r k c : Nat} {U V : DarkPouw.Mat Int r k} (W : DarkPouw.Mat Int k c)
    (h : MatCong m U V) : MatCong m (U * W) (V * W) := by
  intro i j
  have hsub : (U * W) i j - (V * W) i j = ringSum k (fun t => (U i t - V i t) * W t j) := by
    show ringSum k (fun t => U i t * W t j) - ringSum k (fun t => V i t * W t j) = _
    have h1 : ∀ n (f g : Fin n → Int), ringSum n f - ringSum n g = ringSum n (fun t => f t - g t) := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ n ih =>
        intro f g
        rw [ringSum_succ, ringSum_succ, ringSum_succ]
        have := ih (fun t => f ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩)
                   (fun t => g ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩)
        omega
    rw [h1]
    exact ringSum_congr (fun t => by grind)
  rw [hsub]
  have hsum : ∀ n (f g : Fin n → Int), (∀ t, m ∣ f t) → m ∣ ringSum n (fun t => f t * g t) := by
    intro n
    induction n with
    | zero => intro _ _ _; exact Int.dvd_zero _
    | succ n ih =>
      intro f g hf
      rw [ringSum_succ]
      exact Int.dvd_add (Int.dvd_trans (hf _) (Int.dvd_mul_right _ _)) (ih _ _ (fun t => hf _))
  exact hsum k (fun t => U i t - V i t) (fun t => W t j) (fun t => h i t)

def matMod (p : Int) {r c : Nat} (A : DarkPouw.Mat Int r c) : DarkPouw.Mat Int r c :=
  fun i j => A i j % p

/-- **Exact Mod-`Q` Hint Linearity (`crt_partials_eq_mod_q_hint`)**:
    For pairwise coprime plane moduli `ps` with product `Q = prodList ps`:
    if `AS ≡ A * S_p (mod Q)` and `U` is the CRT reconstruction of the per-plane partial products
    (`∀ p ∈ ps`, `U ≡ ((AS mod p) * W) (mod p)`), then `U ≡ A * (S_p * W) (mod Q)` identically! -/
theorem crt_partials_eq_mod_q_hint {T d K N : Nat} (ps : List Nat) (hcop : PairwiseCoprime ps)
    (A : DarkPouw.Mat Int T d) (Sp : DarkPouw.Mat Int d K) (W : DarkPouw.Mat Int K N)
    (AS : DarkPouw.Mat Int T K) (U : DarkPouw.Mat Int T N)
    (hAS : MatCong (prodList ps : Int) AS (A * Sp))
    (hCRT : ∀ p ∈ ps, MatCong (p : Int) U (matMod (p : Int) AS * W)) :
    MatCong (prodList ps : Int) U (A * (Sp * W)) := by
  intro i j
  apply prodList_dvd_int_of_all_dvd ps hcop
  intro p hp
  have hpQ : (p : Int) ∣ (prodList ps : Int) := Int.ofNat_dvd.mpr (dvd_prodList_of_mem ps hp)
  have hASp : MatCong (p : Int) AS (A * Sp) := fun a b => Int.dvd_trans hpQ (hAS a b)
  have hmodp : MatCong (p : Int) (matMod (p : Int) AS) AS := by
    intro a b
    unfold matMod
    refine ⟨-(AS a b / (p : Int)), ?_⟩
    have := Int.mul_ediv_add_emod (AS a b) (p : Int)
    rw [Int.mul_neg]; omega
  have h1 : (p : Int) ∣ U i j - (matMod (p : Int) AS * W) i j := hCRT p hp i j
  have h2 : (p : Int) ∣ (matMod (p : Int) AS * W) i j - (AS * W) i j := matCong_mul_right W hmodp i j
  have h3 : (p : Int) ∣ (AS * W) i j - ((A * Sp) * W) i j := matCong_mul_right W hASp i j
  have hassoc : ((A * Sp) * W) i j = (A * (Sp * W)) i j := by
    rw [mat_mul_assoc]
  rw [← hassoc]
  have hsum : U i j - ((A * Sp) * W) i j =
      (U i j - (matMod (p : Int) AS * W) i j) + ((matMod (p : Int) AS * W) i j - (AS * W) i j) +
      ((AS * W) i j - ((A * Sp) * W) i j) := by omega
  rw [hsum]
  exact Int.dvd_add (Int.dvd_add h1 h2) h3

/-- Deployed `primes4`, `primes5`, and `primes6` are pairwise coprime, instantiating `crt_partials_eq_mod_q_hint`
    directly at `Q4`, `Q5`, and `Q6`. -/
theorem deployed_primes_pairwise_coprime :
    PairwiseCoprime primes4 ∧ PairwiseCoprime primes5 ∧ PairwiseCoprime primes6 := by
  decide

/-! ## 6. Lossless `int16 + Sparse Outlier` Hint Packing (`pack_i16_lossless`) -/

/-- `cmlwe_hints::pack_i16()` dense `int16` slot: keeps `v` if `|v| ≤ 32767`, else `0`. -/
def clampOrZeroI16 (v : Int) : Int :=
  if -32767 ≤ v ∧ v ≤ 32767 then v else 0

/-- `cmlwe_hints::pack_i16()` sparse `int32` outlier slot: `0` if `|v| ≤ 32767`, else `v`. -/
def sparseOutlierI32 (v : Int) : Int :=
  if -32767 ≤ v ∧ v ≤ 32767 then 0 else v

/-- **Lossless `int16 + Outlier` decomposition (`pack_i16_lossless`)**:
    For EVERY `u : Int`, `(clampOrZeroI16 u, sparseOutlierI32 u)` stores a valid `int16` in `[-32767, 32767]`
    and reconstructs `u` with `0` error. -/
theorem pack_i16_lossless (u : Int) :
    clampOrZeroI16 u + sparseOutlierI32 u = u ∧
    -32767 ≤ clampOrZeroI16 u ∧ clampOrZeroI16 u ≤ 32767 := by
  unfold clampOrZeroI16 sparseOutlierI32
  split <;> omega

/-- Sparse outlier list built from a length-`d` hint vector (matching `hints.overflow[p]`). -/
def collectOutliers (u : Nat → Int) : Nat → List (Nat × Int)
  | 0 => []
  | k + 1 =>
    let rest := collectOutliers u k
    if -32767 ≤ u k ∧ u k ≤ 32767 then rest else rest ++ [(k, u k)]

/-- Contribution of sparse outlier list to coordinate `idx`. -/
def lookupOutlierSum (idx : Nat) : List (Nat × Int) → Int
  | [] => 0
  | (i, v) :: rest => (if i = idx then v else 0) + lookupOutlierSum idx rest

theorem lookupOutlierSum_append (idx : Nat) (l1 l2 : List (Nat × Int)) :
    lookupOutlierSum idx (l1 ++ l2) = lookupOutlierSum idx l1 + lookupOutlierSum idx l2 := by
  induction l1 with
  | nil => simp [lookupOutlierSum]
  | cons p rest ih =>
    simp only [List.cons_append, lookupOutlierSum, ih]
    omega

theorem lookupOutlierSum_collectOutliers (u : Nat → Int) :
    ∀ n idx, lookupOutlierSum idx (collectOutliers u n) =
      if idx < n then sparseOutlierI32 (u idx) else 0
  | 0, idx => by simp [collectOutliers, lookupOutlierSum]
  | n + 1, idx => by
    simp only [collectOutliers]
    have ih := lookupOutlierSum_collectOutliers u n idx
    by_cases hfit : -32767 ≤ u n ∧ u n ≤ 32767
    · rw [ite_eq_left_iff.mpr (fun h => absurd hfit h), ih]
      by_cases hlt : idx < n
      · have hlt1 : idx < n + 1 := by omega
        rw [ite_eq_left_iff.mpr (fun h => absurd hlt h), ite_eq_left_iff.mpr (fun h => absurd hlt1 h)]
      · by_cases heq : idx = n
        · subst heq
          have hlt1 : idx < idx + 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.lt_irrefl idx)),
              ite_eq_left_iff.mpr (fun h => absurd hlt1 h)]
          unfold sparseOutlierI32; rw [ite_eq_left_iff.mpr (fun h => absurd hfit h)]
        · have hlt1 : ¬ idx < n + 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hlt), ite_eq_right_iff.mpr (fun h => absurd h hlt1)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hfit), lookupOutlierSum_append, ih]
      simp only [lookupOutlierSum, Int.add_zero]
      by_cases hlt : idx < n
      · have hne : n ≠ idx := by omega
        have hlt1 : idx < n + 1 := by omega
        rw [ite_eq_left_iff.mpr (fun h => absurd hlt h),
            ite_eq_right_iff.mpr (fun h => absurd h hne),
            ite_eq_left_iff.mpr (fun h => absurd hlt1 h), Int.add_zero]
      · by_cases heq : idx = n
        · subst heq
          have hlt1 : idx < idx + 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.lt_irrefl idx)),
              ite_eq_left_iff.mpr (fun h => absurd rfl h),
              ite_eq_left_iff.mpr (fun h => absurd hlt1 h), Int.zero_add]
          unfold sparseOutlierI32; rw [ite_eq_right_iff.mpr (fun h => absurd h hfit)]
        · have hne : n ≠ idx := by omega
          have hlt1 : ¬ idx < n + 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hlt),
              ite_eq_right_iff.mpr (fun h => absurd h hne),
              ite_eq_right_iff.mpr (fun h => absurd h hlt1), Int.add_zero]

/-- **Vector-level exact `pack_i16` + sparse outlier dot-product reconstruction**:
    Evaluating `a · u16 + ∑_{(k, v) ∈ overflow} a_k * v` (as `cmlwe_prepare_decrypt` in `dark-pouw.cpp:3684-3751`
    does) equals `∑_{k < d} a_k * u_k` identically with ZERO error! -/
def outlierDot (a : Nat → Int) : List (Nat × Int) → Int
  | [] => 0
  | (i, v) :: rest => a i * v + outlierDot a rest

theorem outlierDot_append (a : Nat → Int) (l1 l2 : List (Nat × Int)) :
    outlierDot a (l1 ++ l2) = outlierDot a l1 + outlierDot a l2 := by
  induction l1 with
  | nil => simp [outlierDot]
  | cons p rest ih => simp only [List.cons_append, outlierDot, ih]; omega

theorem pack_i16_dot_lossless (a u : Nat → Int) :
    ∀ d, rangeSum d (fun k => a k * clampOrZeroI16 (u k)) + outlierDot a (collectOutliers u d)
      = rangeSum d (fun k => a k * u k)
  | 0 => rfl
  | d + 1 => by
    have ih := pack_i16_dot_lossless a u d
    simp only [rangeSum, collectOutliers]
    by_cases hfit : -32767 ≤ u d ∧ u d ≤ 32767
    · have hc : clampOrZeroI16 (u d) = u d := by
        unfold clampOrZeroI16; exact ite_eq_left_iff.mpr (fun h => absurd hfit h)
      rw [ite_eq_left_iff.mpr (fun h => absurd hfit h), hc]
      omega
    · have hc : clampOrZeroI16 (u d) = 0 := by
        unfold clampOrZeroI16; exact ite_eq_right_iff.mpr (fun h => absurd h hfit)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hfit), hc, outlierDot_append]
      simp only [outlierDot, Int.mul_zero, Int.add_zero]
      omega

#audit_hfhss_theorem ProbeField.mask_width
/-- info: 'Hfhss.BernsteinAndEveryday80.ProbeField.mask_width' does not depend on any axioms -/
#guard_msgs in
#print axioms ProbeField.mask_width
#audit_hfhss_theorem probe_draw_uniform_fibers
/-- info: 'Hfhss.BernsteinAndEveryday80.probe_draw_uniform_fibers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms probe_draw_uniform_fibers

#audit_hfhss_theorem dense_chooser_windows_and_probes
/-- info: 'Hfhss.BernsteinAndEveryday80.dense_chooser_windows_and_probes' does not depend on any axioms -/
#guard_msgs in
#print axioms dense_chooser_windows_and_probes
#audit_hfhss_theorem joint_round_exact_of_squared_norm_guard
#audit_hfhss_theorem dual_prime_probe_settlement_sound
#audit_hfhss_theorem standard128_row_settlement_sound
/-- info: 'Hfhss.BernsteinAndEveryday80.joint_round_exact_of_squared_norm_guard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms joint_round_exact_of_squared_norm_guard
/-- info: 'Hfhss.BernsteinAndEveryday80.dual_prime_probe_settlement_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dual_prime_probe_settlement_sound

end Hfhss.BernsteinAndEveryday80
