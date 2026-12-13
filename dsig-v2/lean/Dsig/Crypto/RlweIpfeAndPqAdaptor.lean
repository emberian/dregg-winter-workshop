import Dsig.Tactics.StdAxioms
import Dsig.Prelude.CountingGame
import Dsig.Prelude.ProbabilisticRelationalHoare
import Dsig.Crypto.SecGatedRelease

/-!
# `Dsig.Crypto.RlweIpfeAndPqAdaptor` — Mechanized Soundness, Orthogonal-Kernel `pRHL` Privacy, Uniform Rejection Hiding & Boundary-Leakage Cryptanalytic Teeth

Mechanizes `rlwe_ipfe.rs` (`0`-round Post-Quantum `RLWE-IPFE` with `QuerySubspaceGuard`) and
`pq_adaptor_sig.rs` (Committee-Free 2-Party Post-Quantum Lattice Adaptor Signatures over `Ring71`)
on `CountingGame`, `ProbabilisticRelationalHoare`, and `SecGatedRelease` (zero Mathlib):
1. **RLWE-IPFE:** `shipped_ipfe_profiles_noise_valid`, `roundScale_exact_of_bounded_err`,
   `rlwe_ipfe_eval_correct`, `rlwe_ipfe_sk_orthogonal_shift_invariant`,
   `rlwe_ipfe_orthogonal_kernel_prhl_zero_loss`, `rlwe_ipfe_ind_cpa_prhl_reduction`, and negative
   tooth `tooth_full_rank_ipfe_queries_recover_x`.
2. **PQ Lattice Adaptor:** `pq_adaptor_adapt_completeness`, `pq_adaptor_extract_sound`,
   `pq_adaptor_sis_witness_uniqueness`, `pq_adaptor_presig_witness_independent`, and cryptanalytic
   boundary-leakage tooth `tooth_untightened_adaptor_box_leaks_witness_sign`.
-/

namespace Dsig.Crypto.RlweIpfeAndPqAdaptor
set_option autoImplicit false
open Dsig.Prelude.CountingGame Dsig.Prelude.ProbabilisticRelationalHoare Dsig.Crypto.SecGatedRelease

/-! ## 1. Internal Finite-Sum & Modular Helper Lemmas -/

private theorem qsumInt_sub (n : Nat) (f g : Fin n → Int) :
    qsumInt n (fun i => f i - g i) = qsumInt n f - qsumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [qsumInt, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]; omega

private theorem qsumInt_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    qsumInt n (fun i => f i * c) = qsumInt n f * c := by
  have hc : (fun i : Fin n => f i * c) = (fun i : Fin n => c * f i) := funext fun _ => Int.mul_comm _ _
  rw [hc, qsumInt_mul_left, Int.mul_comm]

private theorem qsumInt_comm' (m n : Nat) (f : Fin m → Fin n → Int) :
    qsumInt m (fun i => qsumInt n (fun j => f i j)) = qsumInt n (fun j => qsumInt m (fun i => f i j)) := by
  induction m with
  | zero => exact (by simp [qsumInt_const] : qsumInt n (fun _ => (0 : Int)) = 0).symm
  | succ m ih => simp only [qsumInt]; rw [ih (fun i j => f i.castSucc j), ← qsumInt_add]

private theorem qsumInt_natAbs_le' : ∀ (n : Nat) (f : Fin n → Int),
    (qsumInt n f).natAbs ≤ qsum n (fun i => (f i).natAbs)
  | 0, _ => Nat.le_refl 0
  | m + 1, f => by
    simp only [qsumInt, qsum]
    have htri := Int.natAbs_add_le (qsumInt m (fun i => f i.castSucc)) (f (Fin.last m))
    have ih := qsumInt_natAbs_le' m (fun i => f i.castSucc)
    omega

private theorem isNone_findFin?_iff' {n : Nat} (pred : Fin n → Bool) :
    (findFin? n pred).isNone = true ↔ ∀ i : Fin n, pred i = false := by
  constructor
  · intro h i
    cases hf : findFin? n pred with
    | none => exact findFin?_none hf i
    | some _ => rw [hf] at h; simp at h
  · intro h
    cases hf : findFin? n pred with
    | none => rfl
    | some idx => have ht := findFin?_some hf; rw [h idx] at ht; nomatch ht

private theorem centeredMod_eq_of_modEqQ_half {q : Nat} (hq : 3 ≤ q) {noisy target : Int}
    (hMod : ModEqQ (q : Int) noisy target)
    (hSmall : target.natAbs ≤ (q - 1) / 2) :
    centeredMod q noisy = target := by
  rcases hMod with ⟨t, ht⟩
  have hrew : noisy = target + t * (q : Int) := by omega
  rw [hrew]
  unfold centeredMod
  rw [Int.add_mul_emod_self_right]
  by_cases hnn : 0 ≤ target
  · have hlt : target < (q : Int) := by omega
    rw [Int.emod_eq_of_lt hnn hlt]
    dsimp only
    split <;> omega
  · have hlo : 0 ≤ target + (q : Int) := by omega
    have hhi : target + (q : Int) < (q : Int) := by omega
    have hmod : target % (q : Int) = target + (q : Int) := by
      have h1 := Int.add_mul_emod_self_right target 1 (q : Int)
      rw [Int.one_mul] at h1
      rw [← h1]
      exact Int.emod_eq_of_lt hlo hhi
    rw [hmod]
    dsimp only
    split <;> omega

/-- Map any `z : Int` canonically into `Fin q` (`q > 0`) via Euclidean remainder `z % q`. -/
def intToFinMod {q : Nat} (hq : 0 < q) (z : Int) : Fin q :=
  let r := z % (q : Int)
  have hr0 : 0 ≤ r := Int.emod_nonneg z (by omega)
  have hr1 : r < (q : Int) := Int.emod_lt_of_pos z (by omega)
  ⟨r.toNat, by omega⟩

theorem intToFinMod_eq_of_modEqQ {q : Nat} (hq : 0 < q) {z₁ z₂ : Int}
    (h : ModEqQ (q : Int) z₁ z₂) :
    intToFinMod hq z₁ = intToFinMod hq z₂ := by
  rcases h with ⟨t, ht⟩
  have hz : z₁ = z₂ + t * (q : Int) := by omega
  apply Fin.ext
  dsimp [intToFinMod]
  rw [hz, Int.add_mul_emod_self_right]

theorem intToFinMod_modEqQ_self {q : Nat} (hq : 0 < q) (z : Int) :
    ModEqQ (q : Int) (((intToFinMod hq z).val : Nat) : Int) z := by
  have hr0 : 0 ≤ z % (q : Int) := Int.emod_nonneg z (by omega)
  have hcast : (((intToFinMod hq z).val : Nat) : Int) = z % (q : Int) := by
    dsimp [intToFinMod]
    omega
  rw [hcast]
  have hdiv := Int.emod_add_mul_ediv z (q : Int)
  refine ⟨-(z / (q : Int)), ?_⟩
  rw [Int.neg_mul, Int.mul_comm (z / (q : Int)) (q : Int)]
  omega

/-! ## 2. `0`-Round Post-Quantum `RLWE-IPFE` Concrete Pins, Exact Rounding & `pRHL` Privacy -/

/-- Worst-case per-coordinate LWE + smudging noise formula from `IpfeParams::per_coord_noise_bound`
in `rlwe_ipfe.rs`. -/
def ipfePerCoordNoise (k etaS etaEnc bSmudge : Nat) : Nat :=
  2 * k * ring71InfExpansion * etaS * etaEnc + bSmudge

/-- Worst-case inner-product noise formula from `IpfeParams::noise_bound` in `rlwe_ipfe.rs`. -/
def ipfeNoiseBound (d bW k etaS etaEnc bSmudge : Nat) : Nat :=
  d * bW * ipfePerCoordNoise k etaS etaEnc bSmudge

/-- Quantization grid step `Δ = ⌊q / (2 * (d * B_x * B_w) + 2)⌋` from `rlwe_ipfe.rs`. -/
def ipfeDelta (q d bX bW : Nat) : Nat :=
  q / (2 * (d * bX * bW) + 2)

/-- Worst-case functional key norm `d * B_w * η_s` from `IpfeParams::max_functional_key_norm`. -/
def ipfeMaxKeyNorm (d bW etaS : Nat) : Nat :=
  d * bW * etaS

/-- Complete predicate capturing **all** deterministic exact-recovery inequalities checked by
`IpfeParams::satisfies_exact_recovery_bound` in `rlwe_ipfe.rs` (`Δ ≥ 2`, `0 < nb < ⌊q/4⌋`,
`K_max < ⌊q/4⌋ - nb`, `2 * nb < Δ`, `Δ * K_max + nb ≤ ⌊(q-1)/2⌋`, and `d * B_w * η_s < ⌊(q-1)/4⌋`). -/
def IpfeRecoveryValid (q d bX bW k etaS etaEnc bSmudge : Nat) : Prop :=
  let kMax := d * bX * bW
  let nb := ipfeNoiseBound d bW k etaS etaEnc bSmudge
  let delta := ipfeDelta q d bX bW
  let halfP := (q - 1) / 2
  2 ≤ delta ∧
  0 < nb ∧
  nb < q / 4 ∧
  kMax < q / 4 - nb ∧
  2 * nb < delta ∧
  delta * kMax + nb ≤ halfP ∧
  ipfeMaxKeyNorm d bW etaS < halfP / 2

/-- **Shipped `Ring71` `RLWE-IPFE` Concrete Parameter Safety Theorem (`shipped_ipfe_profiles_noise_valid`).**
Verifies BKZ-hardened `Standard128` (`k = 43, η = 4`) at `d = 256` and `d = 1024` (`B_x = B_w = 128,
B_smudge = 32768`) and `Everyday80` (`k = 31, η = 4`) at `d = 256` (`B_x = B_w = 256, B_smudge = 32768`)
over `p61`. -/
theorem shipped_ipfe_profiles_noise_valid :
    IpfeRecoveryValid p61 256 128 128 43 4 4 32768 ∧
    IpfeRecoveryValid p61 1024 128 128 43 4 4 32768 ∧
    IpfeRecoveryValid p61 256 256 256 31 4 4 32768 := by
  unfold IpfeRecoveryValid; decide

/-- Nearest-grid Euclidean rounding `⌊(2 * z + Δ) / (2 * Δ)⌋` matching `eval_inner_product`. -/
def roundScale (delta : Nat) (z : Int) : Int :=
  (2 * z + (delta : Int)) / (2 * (delta : Int))

/-- **Exact Nearest-Grid Rounding Lemma (`roundScale_exact_of_bounded_err`).**
Whenever `2 * |err| < Δ`, `roundScale Δ (Δ * y + err) = y` for every signed integer `y : Int`. -/
theorem roundScale_exact_of_bounded_err {delta : Nat} (hDelta : 0 < delta)
    (y err : Int) (hErr : 2 * err.natAbs < delta) :
    roundScale delta ((delta : Int) * y + err) = y := by
  unfold roundScale
  let m : Int := 2 * (delta : Int)
  let rem : Int := 2 * err + (delta : Int)
  have hm_ne : m ≠ 0 := by dsimp [m]; omega
  have hrem_lo : 0 ≤ rem := by dsimp [rem]; omega
  have hrem_hi : rem < m := by dsimp [rem, m]; omega
  have hrew : 2 * ((delta : Int) * y + err) + (delta : Int) = rem + y * m := by
    dsimp [rem, m]
    have h1 : 2 * ((delta : Int) * y + err) = 2 * ((delta : Int) * y) + 2 * err :=
      Int.mul_add 2 ((delta : Int) * y) err
    have h2 : 2 * ((delta : Int) * y) = y * (2 * (delta : Int)) := by
      rw [← Int.mul_assoc 2 (delta : Int) y, Int.mul_comm (2 * (delta : Int)) y]
    omega
  rw [hrew, Int.add_mul_ediv_right rem y hm_ne, Int.ediv_eq_zero_of_lt hrem_lo hrem_hi]
  omega

/-- `0`-round `Ring71` `RLWE-IPFE` ciphertext `(u ∈ Ring71^k, v ∈ Z^d)`. -/
structure IpfeCt (k d : Nat) where
  u : Fin (k * deg71) → Int
  v : Fin d → Int

/-- Master public key column `b_i = A^T * s_i + e_{p, i}` over `Ring71^k` (in `adj₀` representation). -/
def ipfeMpkCol {k d : Nat}
    (aMat : Fin (k * deg71) → Fin (k * deg71) → Int)
    (sCols ePCols : Fin d → Fin k → Ring71Elem)
    (i : Fin d) (col : Fin k) (j : Fin deg71) : Int :=
  qsumInt k (fun row =>
    qsumInt deg71 (fun c =>
      aMat (ring71FlatIdx row c) (ring71FlatIdx col j) * ring71Adj0 (sCols i row) c)) +
  ring71Adj0 (ePCols i col) j

/-- Unreduced integer `Ring71` `RLWE-IPFE` ciphertext representative before reduction modulo `q`. -/
def ipfeEncryptRaw {k d : Nat} (delta : Nat)
    (aMat : Fin (k * deg71) → Fin (k * deg71) → Int)
    (bCols : Fin d → Fin k → Ring71Elem)
    (rVec eUVec : Fin k → Ring71Elem)
    (eVVec : Fin d → Int)
    (x : Fin d → Int) : IpfeCt k d :=
  { u := fun z =>
      qsumInt k (fun col =>
        qsumInt deg71 (fun j => aMat z (ring71FlatIdx col j) * rVec col j)) +
      eUVec (ring71UnflatRow z) (ring71UnflatCol z)
    v := fun i =>
      qsumInt k (fun col => qsumInt deg71 (fun j => bCols i col j * rVec col j)) +
      eVVec i + (delta : Int) * x i }

/-- Functional secret key `sk_w = ∑_{i < d} w_i * s_i` over `Ring71^k` (`k * 70` flattened coordinates). -/
def ipfeDeriveKey {kLat d : Nat}
    (sCols : Fin d → Fin kLat → Int) (w : Fin d → Int) : Fin kLat → Int :=
  fun row => qsumInt d (fun i => w i * sCols i row)

/-- Flatten `sCols : Fin d → Fin k → Ring71Elem` into `adj₀` module coordinates `Fin d → Fin (k * deg71) → Int`. -/
def ipfeFlattenAdj0 {k d : Nat} (sCols : Fin d → Fin k → Ring71Elem) :
    Fin d → Fin (k * deg71) → Int :=
  fun i z => ring71Adj0 (sCols i (ring71UnflatRow z)) (ring71UnflatCol z)

/-- `0`-round non-interactive inner-product evaluator `round_Δ(centeredMod q (⟨w, v⟩ - (⟨sk_w, u⟩)_0))`. -/
def ipfeEval {k d : Nat} (q delta : Nat)
    (ct : IpfeCt k d) (w : Fin d → Int) (skW : Fin (k * deg71) → Int) : Int :=
  let raw := qsumInt d (fun i => w i * ct.v i) - qsumInt (k * deg71) (fun z => skW z * ct.u z)
  roundScale delta (centeredMod q raw)

/-- **`0`-Round `Ring71` `RLWE-IPFE` Decryption Correctness Theorem (`rlwe_ipfe_eval_correct`).**
For any `Ring71^k` ciphertext `ct` congruent modulo `q` to `ipfeEncryptRaw` under `b_i = A^T s_i + e_{p, i}`
and short bounded `Ring71` vectors `(s_i, e_{p, i}, r, e_u)` (`deg71 = 70`, `ring71InfExpansion = 140`),
`ipfeEval q Δ ct w sk_w` recovers the exact integer inner product `⟨w, x⟩ = ∑_{i < d} w_i * x_i`
whenever the exact Rust `ipfeNoiseBound` inequalities (`2 * ipfeNoiseBound < Δ` and
`Δ * (d * B_x * B_w) + ipfeNoiseBound ≤ (q - 1) / 2`) hold! -/
theorem rlwe_ipfe_eval_correct {k d : Nat}
    (q delta bX bW etaS etaEnc bSmudge : Nat)
    (hq : 4 ≤ q) (hDelta : 0 < delta)
    (aMat : Fin (k * deg71) → Fin (k * deg71) → Int)
    (sCols ePCols : Fin d → Fin k → Ring71Elem)
    (rVec eUVec : Fin k → Ring71Elem)
    (eVVec x w : Fin d → Int)
    (ct : IpfeCt k d)
    (hCtU : ∀ z : Fin (k * deg71),
      ModEqQ (q : Int) (ct.u z)
        ((ipfeEncryptRaw delta aMat (ipfeMpkCol aMat sCols ePCols) rVec eUVec eVVec x).u z))
    (hCtV : ∀ i : Fin d,
      ModEqQ (q : Int) (ct.v i)
        ((ipfeEncryptRaw delta aMat (ipfeMpkCol aMat sCols ePCols) rVec eUVec eVVec x).v i))
    (hx : ∀ i : Fin d, (x i).natAbs ≤ bX)
    (hw : ∀ i : Fin d, (w i).natAbs ≤ bW)
    (hs : ∀ (i : Fin d) (row : Fin k) (c : Fin deg71), (sCols i row c).natAbs ≤ etaS)
    (heP : ∀ (i : Fin d) (col : Fin k) (c : Fin deg71), (ePCols i col c).natAbs ≤ etaS)
    (hr : ∀ (col : Fin k) (c : Fin deg71), (rVec col c).natAbs ≤ etaEnc)
    (heU : ∀ (row : Fin k) (c : Fin deg71), (eUVec row c).natAbs ≤ etaEnc)
    (heV : ∀ i : Fin d, (eVVec i).natAbs ≤ bSmudge)
    (hRound : 2 * ipfeNoiseBound d bW k etaS etaEnc bSmudge < delta)
    (hWrap : delta * (d * bX * bW) + ipfeNoiseBound d bW k etaS etaEnc bSmudge ≤ (q - 1) / 2) :
    ipfeEval q delta ct w (ipfeDeriveKey (ipfeFlattenAdj0 sCols) w) =
      qsumInt d (fun i => w i * x i) := by
  let rawCt := ipfeEncryptRaw delta aMat (ipfeMpkCol aMat sCols ePCols) rVec eUVec eVVec x
  let sFlat := ipfeFlattenAdj0 sCols
  let skW := ipfeDeriveKey sFlat w
  have hSplit : ∀ (F : Fin (k * deg71) → Int),
      qsumInt k (fun row => qsumInt deg71 (fun c => F (ring71FlatIdx row c))) =
        qsumInt (k * deg71) F :=
    qsumInt_prod_deg71_split k
  have hModRaw : ModEqQ (q : Int)
      (qsumInt d (fun i => w i * ct.v i) - qsumInt (k * deg71) (fun z => skW z * ct.u z))
      (qsumInt d (fun i => w i * rawCt.v i) - qsumInt (k * deg71) (fun z => skW z * rawCt.u z)) := by
    refine modEqQ_sub ?_ ?_
    · exact modEqQ_qsumInt (fun i => modEqQ_mul_left (w i) (hCtV i))
    · exact modEqQ_qsumInt (fun z => modEqQ_mul_left (skW z) (hCtU z))
  let coordErr : Fin d → Int := fun i =>
    qsumInt k (fun col => ring71Dot0 (ePCols i col) (rVec col)) -
    qsumInt k (fun row => ring71Dot0 (sCols i row) (eUVec row)) + eVVec i
  let totalErr : Int := qsumInt d (fun i => w i * coordErr i)
  have hAlg : qsumInt d (fun i => w i * rawCt.v i) - qsumInt (k * deg71) (fun z => skW z * rawCt.u z) =
      (delta : Int) * qsumInt d (fun i => w i * x i) + totalErr := by
    have hSkU : qsumInt (k * deg71) (fun z => skW z * rawCt.u z) =
        qsumInt d (fun i => w i * qsumInt (k * deg71) (fun z => sFlat i z * rawCt.u z)) := by
      dsimp [skW, ipfeDeriveKey]
      have h1 : (fun z : Fin (k * deg71) => qsumInt d (fun i => w i * sFlat i z) * rawCt.u z) =
          (fun z : Fin (k * deg71) => qsumInt d (fun i => w i * (sFlat i z * rawCt.u z))) := by
        funext z; rw [← qsumInt_mul_right]; apply qsumInt_congr_fn; intro i; rw [Int.mul_assoc]
      rw [h1, qsumInt_comm' (k * deg71) d]
      apply qsumInt_congr_fn; intro i; exact qsumInt_mul_left (w i) (k * deg71) _
    rw [hSkU, ← qsumInt_sub]
    have hPerI : ∀ i : Fin d,
        w i * rawCt.v i - w i * qsumInt (k * deg71) (fun z => sFlat i z * rawCt.u z) =
          (delta : Int) * (w i * x i) + w i * coordErr i := by
      intro i
      let rFlat : Fin (k * deg71) → Int := fun z =>
        rVec (ring71UnflatRow z) (ring71UnflatCol z)
      have hsIdx : ∀ (row : Fin k) (c : Fin deg71),
          sFlat i (ring71FlatIdx row c) = ring71Adj0 (sCols i row) c := by
        intro row c; dsimp [sFlat, ipfeFlattenAdj0]
        rw [ring71UnflatRow_flatIdx, ring71UnflatCol_flatIdx]
      have hrIdx : ∀ (col : Fin k) (j : Fin deg71),
          rFlat (ring71FlatIdx col j) = rVec col j := by
        intro col j; dsimp [rFlat]
        rw [ring71UnflatRow_flatIdx, ring71UnflatCol_flatIdx]
      have hVExp : rawCt.v i =
          qsumInt (k * deg71) (fun u =>
            qsumInt (k * deg71) (fun z => aMat z u * sFlat i z) * rFlat u) +
          qsumInt k (fun col => ring71Dot0 (ePCols i col) (rVec col)) +
          eVVec i + (delta : Int) * x i := by
        dsimp [rawCt, ipfeEncryptRaw, ipfeMpkCol]
        have hB : qsumInt k (fun col => qsumInt deg71 (fun j =>
              (qsumInt k (fun row => qsumInt deg71 (fun c =>
                aMat (ring71FlatIdx row c) (ring71FlatIdx col j) * ring71Adj0 (sCols i row) c)) +
               ring71Adj0 (ePCols i col) j) * rVec col j)) =
            qsumInt (k * deg71) (fun u =>
              qsumInt (k * deg71) (fun z => aMat z u * sFlat i z) * rFlat u) +
            qsumInt k (fun col => ring71Dot0 (ePCols i col) (rVec col)) := by
          have hInner : ∀ (col : Fin k) (j : Fin deg71),
              qsumInt k (fun row => qsumInt deg71 (fun c =>
                aMat (ring71FlatIdx row c) (ring71FlatIdx col j) * ring71Adj0 (sCols i row) c)) =
              qsumInt (k * deg71) (fun z => aMat z (ring71FlatIdx col j) * sFlat i z) := by
            intro col j
            rw [← hSplit (fun z => aMat z (ring71FlatIdx col j) * sFlat i z)]
            apply qsumInt_congr_fn; intro row; apply qsumInt_congr_fn; intro c
            rw [hsIdx row c]
          have hAdd : qsumInt k (fun col => qsumInt deg71 (fun j =>
                (qsumInt k (fun row => qsumInt deg71 (fun c =>
                  aMat (ring71FlatIdx row c) (ring71FlatIdx col j) * ring71Adj0 (sCols i row) c)) +
                 ring71Adj0 (ePCols i col) j) * rVec col j)) =
              qsumInt k (fun col => qsumInt deg71 (fun j =>
                qsumInt (k * deg71) (fun z => aMat z (ring71FlatIdx col j) * sFlat i z) *
                  rFlat (ring71FlatIdx col j))) +
              qsumInt k (fun col => ring71Dot0 (ePCols i col) (rVec col)) := by
            rw [← qsumInt_add]
            apply qsumInt_congr_fn; intro col
            unfold ring71Dot0
            rw [← qsumInt_add]
            apply qsumInt_congr_fn; intro j
            rw [hInner col j, hrIdx col j, Int.add_mul]
          rw [hAdd, hSplit (fun u => qsumInt (k * deg71) (fun z => aMat z u * sFlat i z) * rFlat u)]
        rw [hB]
      have hUExp : qsumInt (k * deg71) (fun z => sFlat i z * rawCt.u z) =
          qsumInt (k * deg71) (fun z =>
            sFlat i z * qsumInt (k * deg71) (fun u => aMat z u * rFlat u)) +
          qsumInt k (fun row => ring71Dot0 (sCols i row) (eUVec row)) := by
        rw [← hSplit (fun z => sFlat i z * rawCt.u z)]
        have h1 : ∀ (row : Fin k) (c : Fin deg71),
            rawCt.u (ring71FlatIdx row c) =
              qsumInt (k * deg71) (fun u => aMat (ring71FlatIdx row c) u * rFlat u) +
              eUVec row c := by
          intro row c
          dsimp [rawCt, ipfeEncryptRaw]
          rw [ring71UnflatRow_flatIdx, ring71UnflatCol_flatIdx]
          apply congrArg (· + eUVec row c)
          rw [← hSplit (fun u => aMat (ring71FlatIdx row c) u * rFlat u)]
          apply qsumInt_congr_fn; intro col; apply qsumInt_congr_fn; intro j
          rw [hrIdx col j]
        have h2 : qsumInt k (fun row => qsumInt deg71 (fun c =>
              sFlat i (ring71FlatIdx row c) * rawCt.u (ring71FlatIdx row c))) =
            qsumInt k (fun row => qsumInt deg71 (fun c =>
              sFlat i (ring71FlatIdx row c) *
                qsumInt (k * deg71) (fun u => aMat (ring71FlatIdx row c) u * rFlat u))) +
            qsumInt k (fun row => ring71Dot0 (sCols i row) (eUVec row)) := by
          rw [← qsumInt_add]
          apply qsumInt_congr_fn; intro row
          unfold ring71Dot0
          rw [← qsumInt_add]
          apply qsumInt_congr_fn; intro c
          rw [h1 row c, hsIdx row c, Int.mul_add]
        rw [h2, hSplit (fun z => sFlat i z * qsumInt (k * deg71) (fun u => aMat z u * rFlat u))]
      have hSwapA : qsumInt (k * deg71) (fun u =>
            qsumInt (k * deg71) (fun z => aMat z u * sFlat i z) * rFlat u) =
          qsumInt (k * deg71) (fun z =>
            sFlat i z * qsumInt (k * deg71) (fun u => aMat z u * rFlat u)) := by
        have hL : (fun u : Fin (k * deg71) =>
              qsumInt (k * deg71) (fun z => aMat z u * sFlat i z) * rFlat u) =
            (fun u : Fin (k * deg71) =>
              qsumInt (k * deg71) (fun z => sFlat i z * (aMat z u * rFlat u))) := by
          funext u; rw [← qsumInt_mul_right]
          apply qsumInt_congr_fn; intro z
          rw [Int.mul_comm (aMat z u) (sFlat i z), Int.mul_assoc]
        rw [hL, qsumInt_comm' (k * deg71) (k * deg71)]
        apply qsumInt_congr_fn; intro z
        exact qsumInt_mul_left (sFlat i z) (k * deg71) _
      rw [hVExp, hUExp, hSwapA, ← Int.mul_sub]
      dsimp [coordErr]
      have hSub : (qsumInt (k * deg71) (fun z => sFlat i z * qsumInt (k * deg71) (fun u => aMat z u * rFlat u)) +
            qsumInt k (fun col => ring71Dot0 (ePCols i col) (rVec col)) + eVVec i + (delta : Int) * x i) -
          (qsumInt (k * deg71) (fun z => sFlat i z * qsumInt (k * deg71) (fun u => aMat z u * rFlat u)) +
            qsumInt k (fun row => ring71Dot0 (sCols i row) (eUVec row))) =
          (delta : Int) * x i +
            (qsumInt k (fun col => ring71Dot0 (ePCols i col) (rVec col)) -
             qsumInt k (fun row => ring71Dot0 (sCols i row) (eUVec row)) + eVVec i) := by
        omega
      rw [hSub, Int.mul_add, ← Int.mul_assoc, Int.mul_comm (w i) (delta : Int), Int.mul_assoc]
    rw [qsumInt_congr_fn hPerI, qsumInt_add, qsumInt_mul_left]
  rw [hAlg] at hModRaw
  have hIpBound : (qsumInt d (fun i => w i * x i)).natAbs ≤ d * bX * bW := by
    refine Nat.le_trans (qsumInt_natAbs_le' d _) ?_
    have h1 : qsum d (fun i => (w i * x i).natAbs) ≤ d * (bW * bX) := by
      apply qsum_le_mul; intro i; rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hw i) (hx i)
    have hcomm : d * (bW * bX) = d * bX * bW := by rw [Nat.mul_comm bW bX, Nat.mul_assoc]
    omega
  have hErrBound : totalErr.natAbs ≤ ipfeNoiseBound d bW k etaS etaEnc bSmudge := by
    dsimp [totalErr]
    unfold ipfeNoiseBound ipfePerCoordNoise
    refine Nat.le_trans (qsumInt_natAbs_le' d _) ?_
    have hPerCoord : ∀ i : Fin d,
        (coordErr i).natAbs ≤ 2 * k * ring71InfExpansion * etaS * etaEnc + bSmudge := by
      intro i
      dsimp [coordErr]
      have ht1 := Int.natAbs_add_le
        (qsumInt k (fun col => ring71Dot0 (ePCols i col) (rVec col)) -
         qsumInt k (fun row => ring71Dot0 (sCols i row) (eUVec row)))
        (eVVec i)
      have ht2 := Int.natAbs_add_le
        (qsumInt k (fun col => ring71Dot0 (ePCols i col) (rVec col)))
        (-qsumInt k (fun row => ring71Dot0 (sCols i row) (eUVec row)))
      rw [Int.natAbs_neg] at ht2
      have hb1 : (qsumInt k (fun col => ring71Dot0 (ePCols i col) (rVec col))).natAbs ≤
          k * (ring71InfExpansion * etaS * etaEnc) := by
        refine Nat.le_trans (qsumInt_natAbs_le' k _) ?_
        apply qsum_le_mul; intro col
        exact ring71Dot0_natAbs_le (ePCols i col) (rVec col) etaS etaEnc (heP i col) (hr col)
      have hb2 : (qsumInt k (fun row => ring71Dot0 (sCols i row) (eUVec row))).natAbs ≤
          k * (ring71InfExpansion * etaS * etaEnc) := by
        refine Nat.le_trans (qsumInt_natAbs_le' k _) ?_
        apply qsum_le_mul; intro row
        exact ring71Dot0_natAbs_le (sCols i row) (eUVec row) etaS etaEnc (hs i row) (heU row)
      have hb3 := heV i
      have h2k : k * (ring71InfExpansion * etaS * etaEnc) +
          k * (ring71InfExpansion * etaS * etaEnc) =
          2 * k * ring71InfExpansion * etaS * etaEnc := by
        simp only [Nat.mul_assoc]; omega
      omega
    have hMul : qsum d (fun i => (w i * coordErr i).natAbs) ≤
        d * (bW * (2 * k * ring71InfExpansion * etaS * etaEnc + bSmudge)) := by
      apply qsum_le_mul; intro i
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hw i) (hPerCoord i)
    rwa [← Nat.mul_assoc] at hMul
  have hTargetSmall :
      ((delta : Int) * qsumInt d (fun i => w i * x i) + totalErr).natAbs ≤ (q - 1) / 2 := by
    have htri := Int.natAbs_add_le ((delta : Int) * qsumInt d (fun i => w i * x i)) totalErr
    rw [Int.natAbs_mul, Int.natAbs_natCast] at htri
    have hdm := Nat.mul_le_mul_left delta hIpBound
    omega
  unfold ipfeEval
  dsimp only
  rw [centeredMod_eq_of_modEqQ_half (by omega) hModRaw hTargetSmall]
  exact roundScale_exact_of_bounded_err hDelta _ totalErr (by omega)

/-! ## 3. `RLWE-IPFE` Orthogonal-Kernel `pRHL` Hiding & Full-Rank Reconstruction Tooth -/

/-- **Orthogonal Master-Secret Shift Invariance (`rlwe_ipfe_sk_orthogonal_shift_invariant`).**
In the Agrawal–Libert–Stehlé security reduction, embedding an unknown Module-LWE secret `sStar`
along `δ = x₀ - x₁` (`s'_i = s_i + (x₀_i - x₁_i) * sStar`) leaves **every** issued functional key
`sk_{W j}` identically unchanged whenever `W · (x₀ - x₁) = 0` (`⟨W j, x₀⟩ = ⟨W j, x₁⟩`). -/
theorem rlwe_ipfe_sk_orthogonal_shift_invariant {kLat d Q : Nat}
    (sBase : Fin d → Fin kLat → Int)
    (sStar : Fin kLat → Int)
    (W : Fin Q → Fin d → Int)
    (x₀ x₁ : Fin d → Int)
    (hOrtho : ∀ j : Fin Q,
      qsumInt d (fun i => W j i * x₀ i) = qsumInt d (fun i => W j i * x₁ i)) :
    let sShifted : Fin d → Fin kLat → Int := fun i row =>
      sBase i row + (x₀ i - x₁ i) * sStar row
    ∀ j : Fin Q, ipfeDeriveKey sShifted (W j) = ipfeDeriveKey sBase (W j) := by
  intro sShifted j
  funext row
  unfold ipfeDeriveKey
  dsimp [sShifted]
  have hexp : (fun i : Fin d => W j i * (sBase i row + (x₀ i - x₁ i) * sStar row)) =
      (fun i : Fin d => W j i * sBase i row + (W j i * x₀ i - W j i * x₁ i) * sStar row) := by
    funext i
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_sub]
  rw [hexp, qsumInt_add, qsumInt_mul_right, qsumInt_sub, hOrtho j]
  omega

/-- Ideal ALS16 orthogonal-embedding joint view `(auxView, issuedKeys, v_0..v_{d-1})` over
`Fin (nAux * q)`: given auxiliary MLWE/smudging coins `aux : Aux` (defining `baseV aux : Fin d → Int`
and `sBase aux : Fin d → Fin kLat → Int`) and uniform scalar carrier `vStar : Fin q` embedded along
`δ = x₀ - x₁`, outputs the joint view for challenge `b = false` (`x₀`) vs `b = true` (`x₁`). -/
def ipfeIdealOrthogonalView {Aux : Type} {nAux q kLat d Q : Nat} (hq : 0 < q)
    (auxDist : Dist nAux Aux)
    (sBase : Aux → Fin d → Fin kLat → Int)
    (baseV : Aux → Fin d → Int)
    (W : Fin Q → Fin d → Int)
    (delta : Nat) (x₀ x₁ : Fin d → Int) (b : Bool) :
    Dist (nAux * q) (Aux × (Fin Q → Fin kLat → Int) × (Fin d → Fin q)) :=
  auxDist.bind (fun aux => fun vStar : Fin q =>
    let xb := if b then x₁ else x₀
    let keys := fun j => ipfeDeriveKey (sBase aux) (W j)
    let vVec := fun i =>
      intToFinMod hq
        (baseV aux i + (x₀ i - x₁ i) * (vStar.val : Int) + (delta : Int) * xb i)
    (aux, keys, vVec))

/-- **Orthogonal-Kernel Zero-Loss `pRHL` Indistinguishability (`rlwe_ipfe_orthogonal_kernel_prhl_zero_loss`).**
Because `x₀ = x₁ + δ` (`δ = x₀ - x₁`) holds simultaneously across all `d` coordinates and `sStar`
cancels identically out of all `Q` functional keys when `W · (x₀ - x₁) = 0`, the single cyclic
bijection `vStar ↦ (vStar + Δ) mod q` couples the entire `d`-coordinate ciphertext and `Q`-key
joint view between `x₀` and `x₁` with **exact `0` distinguishing loss** (`PrhlTriple ... Eq 0`)! -/
theorem rlwe_ipfe_orthogonal_kernel_prhl_zero_loss {Aux : Type} {nAux q kLat d Q : Nat}
    (hq : 0 < q)
    (auxDist : Dist nAux Aux)
    (sBase : Aux → Fin d → Fin kLat → Int)
    (baseV : Aux → Fin d → Int)
    (W : Fin Q → Fin d → Int)
    (delta : Nat) (x₀ x₁ : Fin d → Int) :
    PrhlTriple (nAux * q)
      (ipfeIdealOrthogonalView hq auxDist sBase baseV W delta x₀ x₁ false)
      (ipfeIdealOrthogonalView hq auxDist sBase baseV W delta x₀ x₁ true)
      Eq 0 := by
  have hAux : PrhlTriple nAux auxDist auxDist Eq 0 :=
    prhl_bijection_zero_loss nAux auxDist auxDist Eq id (fun _ _ h => h) (fun _ => rfl)
  have hFiber : ∀ a₁ a₂ : Aux, a₁ = a₂ →
      PrhlTriple q
        (fun vStar : Fin q =>
          (a₁, (fun j => ipfeDeriveKey (sBase a₁) (W j)),
           fun i => intToFinMod hq
             (baseV a₁ i + (x₀ i - x₁ i) * (vStar.val : Int) + (delta : Int) * x₀ i)))
        (fun vStar : Fin q =>
          (a₂, (fun j => ipfeDeriveKey (sBase a₂) (W j)),
           fun i => intToFinMod hq
             (baseV a₂ i + (x₀ i - x₁ i) * (vStar.val : Int) + (delta : Int) * x₁ i)))
        Eq 0 := by
    intro a₁ a₂ ha
    subst ha
    refine prhl_bijection_zero_loss q _ _ Eq
      (modShift hq delta) (modShift_injective hq delta) ?_
    intro vStar
    apply congrArg (fun vv => (a₁, (fun j => ipfeDeriveKey (sBase a₁) (W j)), vv))
    funext i
    apply intToFinMod_eq_of_modEqQ hq
    have hShiftMod : ModEqQ (q : Int)
        ((vStar.val : Int) + (delta : Int))
        (((modShift hq delta vStar).val : Nat) : Int) := by
      dsimp [modShift]
      let quotNat := (vStar.val + delta) / q
      let remNat := (vStar.val + delta) % q
      have hdiv : quotNat * q + remNat = vStar.val + delta := by
        dsimp [quotNat, remNat]; rw [Nat.mul_comm]; exact Nat.div_add_mod (vStar.val + delta) q
      have hmulCast : ((quotNat * q : Nat) : Int) = (quotNat : Int) * (q : Int) :=
        Int.natCast_mul quotNat q
      refine ⟨(quotNat : Int), ?_⟩
      change ((vStar.val : Int) + (delta : Int)) - (remNat : Int) = (quotNat : Int) * (q : Int)
      omega
    have hScaled := modEqQ_mul_left (x₀ i - x₁ i) hShiftMod
    rcases hScaled with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have halg : (x₀ i - x₁ i) * ((vStar.val : Int) + (delta : Int)) + (delta : Int) * x₁ i =
        (x₀ i - x₁ i) * (vStar.val : Int) + (delta : Int) * x₀ i := by
      rw [Int.mul_add]
      have hdx : (x₀ i - x₁ i) * (delta : Int) + (delta : Int) * x₁ i = (delta : Int) * x₀ i := by
        rw [Int.mul_comm (x₀ i - x₁ i) (delta : Int), ← Int.mul_add]
        have hx : (x₀ i - x₁ i) + x₁ i = x₀ i := by omega
        rw [hx]
      omega
    omega
  have hBind := prhl_bind hAux hFiber
  simpa [ipfeIdealOrthogonalView] using hBind

/-- **Multi-Hop `RLWE-IPFE` IND-CPA Reduction (`rlwe_ipfe_ind_cpa_prhl_reduction`).**
Composes the `b = false` (`x₀`) and `b = true` (`x₁`) Module-LWE + smudging `PrhlTriple` hops
with `rlwe_ipfe_orthogonal_kernel_prhl_zero_loss` (`+ 0` ideal loss). -/
theorem rlwe_ipfe_ind_cpa_prhl_reduction {Aux : Type} {nAux q kLat d Q : Nat}
    (hq : 0 < q)
    (realExp : Bool → Dist (nAux * q) (Aux × (Fin Q → Fin kLat → Int) × (Fin d → Fin q)))
    (auxDist : Dist nAux Aux)
    (sBase : Aux → Fin d → Fin kLat → Int)
    (baseV : Aux → Fin d → Int)
    (W : Fin Q → Fin d → Int)
    (delta : Nat) (x₀ x₁ : Fin d → Int)
    (eps₀ eps₁ : Nat)
    (hHop₀ : PrhlTriple (nAux * q)
      (realExp false)
      (ipfeIdealOrthogonalView hq auxDist sBase baseV W delta x₀ x₁ false) Eq eps₀)
    (hHop₁ : PrhlTriple (nAux * q)
      (realExp true)
      (ipfeIdealOrthogonalView hq auxDist sBase baseV W delta x₀ x₁ true) Eq eps₁)
    (D : Aux × (Fin Q → Fin kLat → Int) × (Fin d → Fin q) → Bool) :
    natAbsDiff ((realExp false).mass D) ((realExp true).mass D) ≤ eps₀ + eps₁ := by
  have h0 := prhl_triple_distinguisher_bound hHop₀ D D (fun _ _ h => congrArg D h)
  have h1 := prhl_triple_distinguisher_bound hHop₁ D D (fun _ _ h => congrArg D h)
  have hIdeal := prhl_triple_distinguisher_bound
    (rlwe_ipfe_orthogonal_kernel_prhl_zero_loss hq auxDist sBase baseV W delta x₀ x₁)
    D D (fun _ _ h => congrArg D h)
  have hTri1 := natAbsDiff_triangle
    ((realExp false).mass D)
    ((ipfeIdealOrthogonalView hq auxDist sBase baseV W delta x₀ x₁ false).mass D)
    ((realExp true).mass D)
  have hTri2 := natAbsDiff_triangle
    ((ipfeIdealOrthogonalView hq auxDist sBase baseV W delta x₀ x₁ false).mass D)
    ((ipfeIdealOrthogonalView hq auxDist sBase baseV W delta x₀ x₁ true).mass D)
    ((realExp true).mass D)
  unfold natAbsDiff at h0 h1 hIdeal hTri1 hTri2 ⊢
  omega

/-- Reconstruct coordinate `i` of `x` from `d` inner-product answers `y_j = ⟨W_j, x⟩` using a
cleared integer adjugate / left-inverse `wInv` (`wInv * W = detW * I_d`). -/
def reconstructFromFullRankQueries {d : Nat}
    (wInv : Fin d → Fin d → Int) (detW : Int) (ipAnswers : Fin d → Int) (i : Fin d) : Int :=
  qsumInt d (fun j => wInv i j * ipAnswers j) / detW

private theorem qsumInt_kronecker_delta {d : Nat} (i : Fin d) (detW : Int) (x : Fin d → Int) :
    qsumInt d (fun c => (if i = c then detW else 0) * x c) = detW * x i := by
  induction d with
  | zero => nomatch i
  | succ m ih =>
    simp only [qsumInt]
    by_cases hlast : i = Fin.last m
    · subst hlast
      have hhead : qsumInt m (fun c : Fin m =>
            (if Fin.last m = c.castSucc then detW else 0) * x c.castSucc) = 0 := by
        have h0 : (fun c : Fin m => (if Fin.last m = c.castSucc then detW else 0) * x c.castSucc) =
            (fun _ : Fin m => (0 : Int)) := by
          funext c
          have hne : Fin.last m ≠ c.castSucc := by
            intro h; have hv := congrArg Fin.val h; dsimp [Fin.last] at hv; have := c.isLt; omega
          simp [hne]
        rw [h0, qsumInt_const, Int.mul_zero]
      simp [hhead]
    · have hlt : i.val < m := by
        have := i.isLt
        by_cases h : i.val < m
        · exact h
        · exfalso; apply hlast; apply Fin.ext; dsimp [Fin.last]; omega
      let i₀ : Fin m := ⟨i.val, hlt⟩
      have hi_eq : i₀.castSucc = i := Fin.ext rfl
      have hhead : qsumInt m (fun c : Fin m =>
            (if i = c.castSucc then detW else 0) * x c.castSucc) =
          qsumInt m (fun c : Fin m => (if i₀ = c then detW else 0) * x c.castSucc) := by
        apply qsumInt_congr_fn; intro c
        by_cases hic : i₀ = c
        · subst hic; rw [hi_eq]; simp
        · have hne : i ≠ c.castSucc := by
            intro hc; apply hic
            rw [← hi_eq] at hc
            have hval : i₀.castSucc.val = c.castSucc.val := congrArg Fin.val hc
            exact Fin.ext hval
          simp [hic, hne]
      rw [hhead, ih i₀ (fun c => x c.castSucc)]
      have hxi : x i₀.castSucc = x i := congrArg x hi_eq
      simp [hlast, hxi]

/-- **Negative Privacy Tooth (`tooth_full_rank_ipfe_queries_recover_x`).**
If a key issuer omits `QuerySubspaceGuard` (`rank(W) < d`) and issues `d` linearly independent
functional keys `W : Fin d → Fin d → Int` (`wInv · W = detW · I_d`, `detW ≠ 0`), then **every**
coordinate of `x` is reconstructed exactly from the `0`-round inner-product outputs! -/
theorem tooth_full_rank_ipfe_queries_recover_x {d : Nat}
    (W wInv : Fin d → Fin d → Int) (detW : Int) (hDet : detW ≠ 0)
    (hLeftInv : ∀ i c : Fin d,
      qsumInt d (fun j => wInv i j * W j c) = if i = c then detW else 0)
    (x : Fin d → Int) :
    let ipAnswers : Fin d → Int := fun j => qsumInt d (fun c => W j c * x c)
    ∀ i : Fin d, reconstructFromFullRankQueries wInv detW ipAnswers i = x i := by
  intro ipAnswers i
  unfold reconstructFromFullRankQueries
  have hComb : qsumInt d (fun j => wInv i j * ipAnswers j) = detW * x i := by
    dsimp [ipAnswers]
    have h1 : (fun j : Fin d => wInv i j * qsumInt d (fun c => W j c * x c)) =
        (fun j : Fin d => qsumInt d (fun c => (wInv i j * W j c) * x c)) := by
      funext j
      rw [← qsumInt_mul_left]
      apply qsumInt_congr_fn; intro c
      rw [Int.mul_assoc]
    rw [h1, qsumInt_comm' d d]
    have h2 : (fun c : Fin d => qsumInt d (fun j => (wInv i j * W j c) * x c)) =
        (fun c : Fin d => (if i = c then detW else 0) * x c) := by
      funext c
      rw [qsumInt_mul_right, hLeftInv i c]
    rw [h2, qsumInt_kronecker_delta]
  rw [hComb, Int.mul_comm detW (x i), Int.mul_ediv_cancel (x i) hDet]

/-! ## 4. PQ Lattice Adaptor Completeness, Witness Extraction, Uniform Rejection Hiding & Boundary Tooth -/

/-- Pre-signature `(wCommit, cChal, zTilde)` locked to statement `yStmt = A · y`. -/
structure AdaptorPreSig (k m : Nat) where
  wCommit : Fin k → Int
  cChal : Int
  zTilde : Fin m → Int

/-- Standard public lattice signature `(wCommit, cChal, z)`. -/
structure AdaptorSig (k m : Nat) where
  wCommit : Fin k → Int
  cChal : Int
  z : Fin m → Int

/-- Pre-signature verifier checking tightened norm `‖z_tilde‖_∞ ≤ gammaPre`, Fiat–Shamir challenge
consistency `cChal = roChal pk msg wCommit`, and `A · z_tilde - cChal · pk + Y ≡ wCommit (mod q)`. -/
def preverifyBool {k m : Nat} (q gammaPre : Nat)
    (roChal : (Fin k → Int) → Nat → (Fin k → Int) → Int)
    (aMat : Fin k → Fin m → Int) (pk : Fin k → Int) (msg : Nat)
    (yStmt : Fin k → Int) (ps : AdaptorPreSig k m) : Bool :=
  let okNorm := (findFin? m (fun j => decide (gammaPre < (ps.zTilde j).natAbs))).isNone
  let okChal := decide (ps.cChal = roChal pk msg ps.wCommit)
  let okRel := (findFin? k (fun r =>
    let lhs := qsumInt m (fun j => aMat r j * ps.zTilde j) - ps.cChal * pk r + yStmt r
    decide (centeredMod q (lhs - ps.wCommit r) ≠ 0))).isNone
  okNorm && okChal && okRel

/-- Standard public signature verifier checking `‖z‖_∞ ≤ gammaSig`, `cChal = roChal pk msg wCommit`,
and `A · z - cChal · pk ≡ wCommit (mod q)` (zero knowledge of `yStmt`!). -/
def verifyBool {k m : Nat} (q gammaSig : Nat)
    (roChal : (Fin k → Int) → Nat → (Fin k → Int) → Int)
    (aMat : Fin k → Fin m → Int) (pk : Fin k → Int) (msg : Nat)
    (sig : AdaptorSig k m) : Bool :=
  let okNorm := (findFin? m (fun j => decide (gammaSig < (sig.z j).natAbs))).isNone
  let okChal := decide (sig.cChal = roChal pk msg sig.wCommit)
  let okRel := (findFin? k (fun r =>
    let lhs := qsumInt m (fun j => aMat r j * sig.z j) - sig.cChal * pk r
    decide (centeredMod q (lhs - sig.wCommit r) ≠ 0))).isNone
  okNorm && okChal && okRel

/-- Seller adaptation `z = z_tilde + y`. -/
def adaptPreSig {k m : Nat} (ps : AdaptorPreSig k m) (yWit : Fin m → Int) : AdaptorSig k m :=
  { wCommit := ps.wCommit, cChal := ps.cChal, z := fun j => ps.zTilde j + yWit j }

/-- **PQ Lattice Adaptor Adaptation Completeness (`pq_adaptor_adapt_completeness`).**
Every `ps` passing `preverifyBool` (`‖z_tilde‖_∞ ≤ gammaPre`) and valid short witness `yWit`
(`A · yWit ≡ Y mod q`, `‖yWit‖_∞ ≤ bY`) with `gammaPre + bY ≤ gammaSig` adapts with `0` aborts. -/
theorem pq_adaptor_adapt_completeness {k m : Nat}
    (q gammaPre bY gammaSig : Nat) (hq : 4 ≤ q) (hRadiusBound : gammaPre + bY ≤ gammaSig)
    (roChal : (Fin k → Int) → Nat → (Fin k → Int) → Int)
    (aMat : Fin k → Fin m → Int) (pk : Fin k → Int) (msg : Nat)
    (yStmt : Fin k → Int) (ps : AdaptorPreSig k m) (yWit : Fin m → Int)
    (hPre : preverifyBool q gammaPre roChal aMat pk msg yStmt ps = true)
    (hWitRel : ∀ r : Fin k, ModEqQ (q : Int) (qsumInt m (fun j => aMat r j * yWit j)) (yStmt r))
    (hWitNorm : ∀ j : Fin m, (yWit j).natAbs ≤ bY) :
    verifyBool q gammaSig roChal aMat pk msg (adaptPreSig ps yWit) = true := by
  unfold preverifyBool at hPre
  simp only [Bool.and_eq_true, isNone_findFin?_iff'] at hPre
  rcases hPre with ⟨⟨hNormPre, hChalPre⟩, hRelPre⟩
  unfold verifyBool adaptPreSig
  simp only [Bool.and_eq_true, isNone_findFin?_iff']
  refine ⟨⟨?_, hChalPre⟩, ?_⟩
  · intro j
    have hz : (ps.zTilde j).natAbs ≤ gammaPre := Nat.not_lt.mp (of_decide_eq_false (hNormPre j))
    have hy := hWitNorm j
    have htri := Int.natAbs_add_le (ps.zTilde j) (yWit j)
    exact decide_eq_false (by omega)
  · intro r
    have hcm0 : centeredMod q
        (qsumInt m (fun j => aMat r j * ps.zTilde j) - ps.cChal * pk r + yStmt r - ps.wCommit r) = 0 :=
      Classical.not_not.mp (of_decide_eq_false (hRelPre r))
    have hPreMod := centeredMod_modEqQ q
      (qsumInt m (fun j => aMat r j * ps.zTilde j) - ps.cChal * pk r + yStmt r - ps.wCommit r)
    rw [hcm0] at hPreMod
    have hExpand : qsumInt m (fun j => aMat r j * (ps.zTilde j + yWit j)) =
        qsumInt m (fun j => aMat r j * ps.zTilde j) + qsumInt m (fun j => aMat r j * yWit j) := by
      rw [show (fun j : Fin m => aMat r j * (ps.zTilde j + yWit j)) =
            (fun j : Fin m => aMat r j * ps.zTilde j + aMat r j * yWit j) from
            funext fun _ => Int.mul_add _ _ _, qsumInt_add]
    rw [hExpand]
    rcases hPreMod with ⟨t1, ht1⟩; rcases hWitRel r with ⟨t2, ht2⟩
    have hZeroMod : ModEqQ (q : Int)
        (qsumInt m (fun j => aMat r j * ps.zTilde j) +
         qsumInt m (fun j => aMat r j * yWit j) - ps.cChal * pk r - ps.wCommit r) 0 :=
      ⟨t1 + t2, by rw [Int.add_mul]; omega⟩
    rw [centeredMod_eq_of_modEqQ_half (by omega) hZeroMod (by simp)]; decide

/-- **PQ Lattice Adaptor Atomic Witness Extraction Soundness (`pq_adaptor_extract_sound`).**
Accepting `verifyBool` and `preverifyBool` on matching `wCommit` unconditionally yields
`A · (z - z_tilde) ≡ Y (mod q)` and `‖z - z_tilde‖_∞ ≤ gammaSig + gammaPre` (`B_extract`). -/
theorem pq_adaptor_extract_sound {k m : Nat}
    (q gammaPre gammaSig : Nat)
    (roChal : (Fin k → Int) → Nat → (Fin k → Int) → Int)
    (aMat : Fin k → Fin m → Int) (pk : Fin k → Int) (msg : Nat)
    (yStmt : Fin k → Int) (ps : AdaptorPreSig k m) (sig : AdaptorSig k m)
    (hVer : verifyBool q gammaSig roChal aMat pk msg sig = true)
    (hPre : preverifyBool q gammaPre roChal aMat pk msg yStmt ps = true)
    (hCommit : sig.wCommit = ps.wCommit) :
    let yExt : Fin m → Int := fun j => sig.z j - ps.zTilde j
    (∀ r : Fin k, ModEqQ (q : Int) (qsumInt m (fun j => aMat r j * yExt j)) (yStmt r)) ∧
    (∀ j : Fin m, (yExt j).natAbs ≤ gammaSig + gammaPre) := by
  intro yExt
  unfold verifyBool at hVer; unfold preverifyBool at hPre
  simp only [Bool.and_eq_true, isNone_findFin?_iff'] at hVer hPre
  rcases hVer with ⟨⟨hNormSig, hChalSig⟩, hRelSig⟩
  rcases hPre with ⟨⟨hNormPre, hChalPre⟩, hRelPre⟩
  have hChalEq : sig.cChal = ps.cChal := by
    rw [of_decide_eq_true hChalSig, of_decide_eq_true hChalPre, hCommit]
  constructor
  · intro r
    have hcmSig : centeredMod q
        (qsumInt m (fun j => aMat r j * sig.z j) - sig.cChal * pk r - sig.wCommit r) = 0 :=
      Classical.not_not.mp (of_decide_eq_false (hRelSig r))
    have hcmPre : centeredMod q
        (qsumInt m (fun j => aMat r j * ps.zTilde j) - ps.cChal * pk r + yStmt r - ps.wCommit r) = 0 :=
      Classical.not_not.mp (of_decide_eq_false (hRelPre r))
    have hmSig := centeredMod_modEqQ q
      (qsumInt m (fun j => aMat r j * sig.z j) - sig.cChal * pk r - sig.wCommit r)
    have hmPre := centeredMod_modEqQ q
      (qsumInt m (fun j => aMat r j * ps.zTilde j) - ps.cChal * pk r + yStmt r - ps.wCommit r)
    rw [hcmSig] at hmSig; rw [hcmPre] at hmPre
    have hSub : qsumInt m (fun j => aMat r j * yExt j) =
        qsumInt m (fun j => aMat r j * sig.z j) - qsumInt m (fun j => aMat r j * ps.zTilde j) := by
      dsimp [yExt]
      rw [show (fun j : Fin m => aMat r j * (sig.z j - ps.zTilde j)) =
            (fun j : Fin m => aMat r j * sig.z j - aMat r j * ps.zTilde j) from
            funext fun _ => Int.mul_sub _ _ _, qsumInt_sub]
    rw [hSub]
    rcases hmSig with ⟨t1, ht1⟩; rcases hmPre with ⟨t2, ht2⟩
    refine ⟨t1 - t2, ?_⟩; rw [hCommit, hChalEq] at ht1; rw [Int.sub_mul]; omega
  · intro j
    have h1 : (sig.z j).natAbs ≤ gammaSig := Nat.not_lt.mp (of_decide_eq_false (hNormSig j))
    have h2 : (ps.zTilde j).natAbs ≤ gammaPre := Nat.not_lt.mp (of_decide_eq_false (hNormPre j))
    dsimp [yExt]
    have htri := Int.natAbs_add_le (sig.z j) (-ps.zTilde j)
    rw [Int.natAbs_neg] at htri
    omega

/-- **Module-SIS Witness Uniqueness (`pq_adaptor_sis_witness_uniqueness`).**
Any extracted `yExt` differing from the seller's witness `yOrig` (`A · yOrig ≡ Y mod q`,
`‖yOrig‖_∞ ≤ bY`) yields a non-zero short Module-SIS kernel vector `δy = yExt - yOrig` with
`A · δy ≡ 0 (mod q)` and `‖δy‖_∞ ≤ bExtract + bY`. -/
theorem pq_adaptor_sis_witness_uniqueness {k m : Nat}
    (q bExtract bY : Nat) (aMat : Fin k → Fin m → Int) (yStmt : Fin k → Int) (yExt yOrig : Fin m → Int)
    (hExtRel : ∀ r : Fin k, ModEqQ (q : Int) (qsumInt m (fun j => aMat r j * yExt j)) (yStmt r))
    (hExtNorm : ∀ j : Fin m, (yExt j).natAbs ≤ bExtract)
    (hOrigRel : ∀ r : Fin k, ModEqQ (q : Int) (qsumInt m (fun j => aMat r j * yOrig j)) (yStmt r))
    (hOrigNorm : ∀ j : Fin m, (yOrig j).natAbs ≤ bY)
    (hDiff : ∃ j : Fin m, yExt j ≠ yOrig j) :
    let deltaY : Fin m → Int := fun j => yExt j - yOrig j
    (∃ j : Fin m, deltaY j ≠ 0) ∧
    (∀ r : Fin k, ModEqQ (q : Int) (qsumInt m (fun j => aMat r j * deltaY j)) 0) ∧
    (∀ j : Fin m, (deltaY j).natAbs ≤ bExtract + bY) := by
  intro deltaY; rcases hDiff with ⟨j₀, hj₀⟩
  refine ⟨⟨j₀, by dsimp [deltaY]; omega⟩, fun r => ?_, fun j => ?_⟩
  · dsimp [deltaY]
    rw [show (fun j : Fin m => aMat r j * (yExt j - yOrig j)) =
          (fun j : Fin m => aMat r j * yExt j - aMat r j * yOrig j) from
          funext fun _ => Int.mul_sub _ _ _, qsumInt_sub]
    simpa [Int.sub_self] using modEqQ_sub (hExtRel r) (hOrigRel r)
  · dsimp [deltaY]; have htri := Int.natAbs_add_le (yExt j) (-yOrig j)
    rw [Int.natAbs_neg] at htri; have := hExtNorm j; have := hOrigNorm j; omega

/-- Single-coordinate tightened rejection-sampling trial over `r ∈ [-Γ, Γ]` (`Fin (2 * Γ + 1)`),
aligned directly with `pq_adaptor_sig.rs::presign` (`z_tilde = r + c * s`, with `y` absent from the
rejection box test!): outputs `some (r + cs)` when `|r + cs| ≤ Γ'` and `none` (abort) otherwise. -/
def adaptorRejectionTrial (gamma1 gammaPre : Nat) (cs : Int) :
    Dist (2 * gamma1 + 1) (Option Int) :=
  fun idx =>
    let zTilde := ((idx.val : Int) - (gamma1 : Int)) + cs
    if zTilde.natAbs ≤ gammaPre then some zTilde else none

/-- **Tightened Rejection Box Zero-Loss Key & Witness Independence (`pq_adaptor_presig_witness_independent`).**
Whenever `|cs₁| ≤ B_sk`, `|cs₂| ≤ B_sk`, `|y₁| ≤ B_y`, `|y₂| ≤ B_y`, and `Γ' + B_sk + B_y ≤ Γ`,
`adaptorRejectionTrial Γ Γ' cs` (`z_tilde = r + c · s`, independent of `y`!) couples via a cyclic-shift
bijection on `Fin (2 * Γ + 1)` with **zero modular wraparound** on `[-Γ', Γ']`, proving
`PrhlTriple (2 * Γ + 1) (adaptorRejectionTrial Γ Γ' cs₁) (adaptorRejectionTrial Γ Γ' cs₂) Eq 0` —
i.e., **100% statistical independence of `c·s` and `y` (`0` abort leakage and `0` distribution shift)**! -/
theorem pq_adaptor_presig_witness_independent
    (gamma1 gammaPre bSk bY : Nat)
    (hRadiusBound : gammaPre + bSk + bY ≤ gamma1)
    (cs₁ cs₂ y₁ y₂ : Int)
    (hcs₁ : cs₁.natAbs ≤ bSk) (hcs₂ : cs₂.natAbs ≤ bSk)
    (_hy₁ : y₁.natAbs ≤ bY) (_hy₂ : y₂.natAbs ≤ bY) :
    PrhlTriple (2 * gamma1 + 1)
      (adaptorRejectionTrial gamma1 gammaPre cs₁)
      (adaptorRejectionTrial gamma1 gammaPre cs₂)
      Eq 0 ∧
    ∀ D : Option Int → Bool,
      (adaptorRejectionTrial gamma1 gammaPre cs₁).mass D =
      (adaptorRejectionTrial gamma1 gammaPre cs₂).mass D := by
  let N := 2 * gamma1 + 1
  have hN : 0 < N := by dsimp [N]; omega
  let piFwd : Fin N → Fin N := fun i => intToFinMod hN ((i.val : Int) + cs₁ - cs₂)
  let piInv : Fin N → Fin N := fun j => intToFinMod hN ((j.val : Int) + cs₂ - cs₁)
  have hLeftInv : ∀ i : Fin N, piInv (piFwd i) = i := by
    intro i
    have hm := intToFinMod_modEqQ_self hN ((i.val : Int) + cs₁ - cs₂)
    rcases hm with ⟨t, ht⟩
    have hmod : ModEqQ (N : Int) ((((piFwd i).val : Nat) : Int) + cs₂ - cs₁) (i.val : Int) := by
      refine ⟨t, ?_⟩; dsimp [piFwd] at ht ⊢; omega
    have heq := intToFinMod_eq_of_modEqQ hN hmod
    have hself : intToFinMod hN (i.val : Int) = i := by
      apply Fin.ext
      dsimp [intToFinMod]
      have h1 : (i.val : Int) % (N : Int) = (i.val : Int) :=
        Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)
      rw [h1]; omega
    dsimp [piInv]
    exact heq.trans hself
  have hPiInj : Function.Injective piFwd := by
    intro x y hxy
    have := congrArg piInv hxy
    simpa [hLeftInv] using this
  have hPointwise : ∀ i : Fin N,
      adaptorRejectionTrial gamma1 gammaPre cs₁ i =
      adaptorRejectionTrial gamma1 gammaPre cs₂ (piFwd i) := by
    intro i
    unfold adaptorRejectionTrial
    let z₁ := ((i.val : Int) - (gamma1 : Int)) + cs₁
    let z₂ := (((piFwd i).val : Int) - (gamma1 : Int)) + cs₂
    change (if z₁.natAbs ≤ gammaPre then some z₁ else none) =
           (if z₂.natAbs ≤ gammaPre then some z₂ else none)
    by_cases hz₁ : z₁.natAbs ≤ gammaPre
    · have hRangeLo : 0 ≤ (i.val : Int) + cs₁ - cs₂ := by
        dsimp [z₁] at hz₁ ⊢; omega
      have hRangeHi : (i.val : Int) + cs₁ - cs₂ < (N : Int) := by
        dsimp [z₁, N] at hz₁ ⊢; omega
      have hPiVal : (((piFwd i).val : Nat) : Int) = (i.val : Int) + cs₁ - cs₂ := by
        dsimp [piFwd, intToFinMod]
        rw [Int.emod_eq_of_lt hRangeLo hRangeHi]; omega
      have hzEq : z₂ = z₁ := by
        dsimp [z₁, z₂] at hPiVal ⊢; omega
      rw [hzEq]
    · have hz₂_not : ¬ (z₂.natAbs ≤ gammaPre) := by
        intro hz₂
        have hRangeLo2 : 0 ≤ ((piFwd i).val : Int) + cs₂ - cs₁ := by
          dsimp [z₂] at hz₂ ⊢; omega
        have hRangeHi2 : ((piFwd i).val : Int) + cs₂ - cs₁ < (N : Int) := by
          dsimp [z₂, N] at hz₂ ⊢; omega
        have hInvVal : (((piInv (piFwd i)).val : Nat) : Int) =
            ((piFwd i).val : Int) + cs₂ - cs₁ := by
          dsimp [piInv, intToFinMod]
          rw [Int.emod_eq_of_lt hRangeLo2 hRangeHi2]; omega
        rw [hLeftInv i] at hInvVal
        have hzEq : z₁ = z₂ := by
          dsimp [z₁, z₂] at hInvVal ⊢; omega
        rw [hzEq] at hz₁
        exact hz₁ hz₂
      simp [hz₁, hz₂_not]
  have hTriple : PrhlTriple N
      (adaptorRejectionTrial gamma1 gammaPre cs₁)
      (adaptorRejectionTrial gamma1 gammaPre cs₂) Eq 0 :=
    prhl_bijection_zero_loss N _ _ Eq piFwd hPiInj hPointwise
  refine ⟨hTriple, ?_⟩
  intro D
  exact prhl_bijection_eq_mass N _ _ piFwd hPiInj hPointwise D

/-- Untightened (buggy) pre-signature adaptation distribution: samples `z_tilde` uniformly over
`[-(Γ - B_sk), Γ - B_sk]` (`boxRad = Γ - B_sk`, forgetting `- B_y`!) and outputs `z = z_tilde + y`. -/
def untightenedAdaptedDist (boxRad : Nat) (y : Int) : Dist (2 * boxRad + 1) Int :=
  fun idx => ((idx.val : Int) - (boxRad : Int)) + y

/-- Upper-boundary overflow distinguisher `D(z) := (boxRad < z)`. -/
def untightenedOverflowD (boxRad : Nat) (z : Int) : Bool :=
  decide ((boxRad : Int) < z)

/-- **Cryptanalytic Negative Tooth (`tooth_untightened_adaptor_box_leaks_witness_sign`).**
If a naive lattice adaptor checks `|z_tilde| ≤ Γ - B_sk` (`boxRad`) WITHOUT subtracting `B_y`,
then:
1. At the valid pre-signature boundary `z_tilde = +boxRad` (`|z_tilde| ≤ boxRad`), any positive
   witness `yPos ≥ 1` overflows `boxRad < |z_tilde + yPos|` (causing `verify` to reject!), whereas
   any non-positive witness `yNeg ≤ 0` (`|yNeg| ≤ boxRad`) stays inside `|z_tilde + yNeg| ≤ boxRad`;
2. Under uniform `z_tilde ← [-boxRad, boxRad]`, the boundary distinguisher `untightenedOverflowD`
   has mass `≥ 1` on `yPos ≥ 1` and exact mass `0` on `yNeg ≤ 0`, leaking `sign(y)` with strictly
   positive distinguishing gap `natAbsDiff ≥ 1`! -/
theorem tooth_untightened_adaptor_box_leaks_witness_sign
    (boxRad : Nat) (yPos yNeg : Int)
    (hyPos : 1 ≤ yPos) (hyNeg : yNeg ≤ 0) (hyNegBound : yNeg.natAbs ≤ boxRad) :
    let idxMax : Fin (2 * boxRad + 1) := Fin.last (2 * boxRad)
    let zTildeMax : Int := (idxMax.val : Int) - (boxRad : Int)
    -- (1) Boundary pre-signature is valid under the untightened check, yet overflows iff `y > 0`:
    zTildeMax.natAbs ≤ boxRad ∧
    boxRad < (zTildeMax + yPos).natAbs ∧
    (zTildeMax + yNeg).natAbs ≤ boxRad ∧
    -- (2) Strict statistical distinguisher leakage (`mass ≥ 1` vs `mass = 0`):
    1 ≤ (untightenedAdaptedDist boxRad yPos).mass (untightenedOverflowD boxRad) ∧
    (untightenedAdaptedDist boxRad yNeg).mass (untightenedOverflowD boxRad) = 0 ∧
    1 ≤ natAbsDiff
      ((untightenedAdaptedDist boxRad yPos).mass (untightenedOverflowD boxRad))
      ((untightenedAdaptedDist boxRad yNeg).mass (untightenedOverflowD boxRad)) := by
  intro idxMax zTildeMax
  have hzMax : zTildeMax = (boxRad : Int) := by
    dsimp [zTildeMax, idxMax, Fin.last]; omega
  have h1 : zTildeMax.natAbs ≤ boxRad := by rw [hzMax]; omega
  have h2 : boxRad < (zTildeMax + yPos).natAbs := by rw [hzMax]; omega
  have h3 : (zTildeMax + yNeg).natAbs ≤ boxRad := by rw [hzMax]; omega
  have hMassPos : 1 ≤ (untightenedAdaptedDist boxRad yPos).mass (untightenedOverflowD boxRad) := by
    change 1 ≤ qsum (2 * boxRad + 1) (fun i =>
      if untightenedOverflowD boxRad (((i.val : Int) - (boxRad : Int)) + yPos) then 1 else 0)
    simp only [qsum]
    have hLastHit : untightenedOverflowD boxRad
        ((((Fin.last (2 * boxRad)).val : Int) - (boxRad : Int)) + yPos) = true := by
      unfold untightenedOverflowD; dsimp [Fin.last]; exact decide_eq_true (by omega)
    rw [hLastHit]; simp only [↓reduceIte]; omega
  have hMassNeg : (untightenedAdaptedDist boxRad yNeg).mass (untightenedOverflowD boxRad) = 0 := by
    change qsum (2 * boxRad + 1) (fun i =>
      if untightenedOverflowD boxRad (((i.val : Int) - (boxRad : Int)) + yNeg) then 1 else 0) = 0
    have hZeroFn : (fun i : Fin (2 * boxRad + 1) =>
          if untightenedOverflowD boxRad (((i.val : Int) - (boxRad : Int)) + yNeg) then 1 else 0) =
        (fun _ : Fin (2 * boxRad + 1) => 0) := by
      funext i
      have hFalse : untightenedOverflowD boxRad (((i.val : Int) - (boxRad : Int)) + yNeg) = false := by
        unfold untightenedOverflowD; have := i.isLt; exact decide_eq_false (by omega)
      simp [hFalse]
    rw [hZeroFn, qsum_const, Nat.mul_zero]
  refine ⟨h1, h2, h3, hMassPos, hMassNeg, ?_⟩
  unfold natAbsDiff
  omega

end Dsig.Crypto.RlweIpfeAndPqAdaptor

#assert_std_axioms
  Dsig.Crypto.RlweIpfeAndPqAdaptor.intToFinMod_eq_of_modEqQ
  Dsig.Crypto.RlweIpfeAndPqAdaptor.intToFinMod_modEqQ_self
  Dsig.Crypto.RlweIpfeAndPqAdaptor.shipped_ipfe_profiles_noise_valid
  Dsig.Crypto.RlweIpfeAndPqAdaptor.roundScale_exact_of_bounded_err
  Dsig.Crypto.RlweIpfeAndPqAdaptor.rlwe_ipfe_eval_correct
  Dsig.Crypto.RlweIpfeAndPqAdaptor.rlwe_ipfe_sk_orthogonal_shift_invariant
  Dsig.Crypto.RlweIpfeAndPqAdaptor.rlwe_ipfe_orthogonal_kernel_prhl_zero_loss
  Dsig.Crypto.RlweIpfeAndPqAdaptor.rlwe_ipfe_ind_cpa_prhl_reduction
  Dsig.Crypto.RlweIpfeAndPqAdaptor.tooth_full_rank_ipfe_queries_recover_x
  Dsig.Crypto.RlweIpfeAndPqAdaptor.pq_adaptor_adapt_completeness
  Dsig.Crypto.RlweIpfeAndPqAdaptor.pq_adaptor_extract_sound
  Dsig.Crypto.RlweIpfeAndPqAdaptor.pq_adaptor_sis_witness_uniqueness
  Dsig.Crypto.RlweIpfeAndPqAdaptor.pq_adaptor_presig_witness_independent
  Dsig.Crypto.RlweIpfeAndPqAdaptor.tooth_untightened_adaptor_box_leaks_witness_sign
