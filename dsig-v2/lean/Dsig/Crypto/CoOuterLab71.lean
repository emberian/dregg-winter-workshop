import Dsig.Piop.Core
import Dsig.Piop.Ext5Inv
import Dsig.ConcreteSecurity.Frac
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import Dsig.Prelude.CountingGame
import Dsig.Prelude.ProbabilisticRelationalHoare

/-!
# `Dsig.Crypto.CoOuterLab71` — Mechanized Non-Wraparound, Homomorphic `Ring71` Commitment Aggregation, `pRHL` Smudging Drowning, `#tooth` `FastBool` Leakage Falsifier & `ePrint 2025/1026` Pre-Opening Gate Soundness

Mechanizes the five cryptographic obligations of the malicious `(t, N)` homomorphic `Ring71`
collaborative prover `coOuterLab71` (`dsig-v2/crates/dsig-lattice-pcs/src/co_outerlab71.rs`) with
zero Mathlib, zero custom axioms, and complete proofs throughout:

1. **4-Limb Base-`2^11` + 40-Bit Smudging Non-Wraparound Below `p61 = 2^61 - 2^54 + 1`:**
   - `recompose4Limbs_natAbs_le`, `telescopingShare_exact_sum`, `telescopingShare_fits_coverage`:
     telescoping 40-bit-smudged integer shares sum **identically** to `w` over `ℤ` and fit inside
     `4` balanced base-`2^11` limbs (`≤ 8_791_795_956_735 < 2^43`).
   - `no_mod_p61_wrap_of_bounded_shares`: for every `N ≤ 2^16 = 65_536` (covering the runtime cap
     `coOuterLabProtocolMaxSeats = 256`) and any `N` 4-limb base-`2^11` shares,
     `|∑_{i < N} [w]_i| < (p61 - 1) / 2` and the centered modulo-`p61` lift of
     `∑_{i < N} ([w]_i mod p61)` equals the exact integer sum `∑_{i < N} [w]_i` (`0` wraparound!).
   - `signed_subset_range_gate_sound`: boolean subset-sum range constraints `b_j (b_j - 1) = 0` and
     `w = ∑_{j < K} W_j b_j - maxAbs` with `∑ W_j = 2 · maxAbs` enforce `|w| ≤ maxAbs`.
2. **Homomorphic `Ring71` Ajtai Commitment Aggregation, `pRHL` Smudging & Shifted-Box Conditioning:**
   - `homomorphic_ajtai_commit_sum` & `homomorphic_blinded_ajtai_commit_sum`: over any
     `LawfulCommRing R` (instantiating `Ring71 = Z_{p61}[X] / Φ_71(X)`),
     `∑_{i < N} (A · w_i) = A · (∑_{i < N} w_i)` and
     `∑_{i < N} (A_x w_i + A_bl e_i) = A_x (∑_i w_i) + A_bl (∑_i e_i)` (`0` MPC hashes).
   - `smudging_drowning_prhl_triple`, `smudging_drowning_distinguisher_bound`, and
     `smudging_drowning_40bit_frac_bound`: constructive `pRHL` coupling for 40-bit smudging.
   - `shifted_box_trial_prhl_zero_loss`, `shifted_box_accept_mass_eq`,
     `shifted_box_accept_prob_eq`, `conditionedShiftedBoxDist_mass_eq_trial_some_mass`, and
     `shifted_box_conditioned_prhl_zero_loss`: formalizes `Y ← [-M, M)`, shift `|δ| ≤ B`,
     `Z = Y + δ` conditioned on `Z ∈ [-(M - B), M - B)`, proving `0`-loss `pRHL` independence from
     `δ` AND witness-independent acceptance probability `(2 * (M - B)) / (2 * M)`, paired with
     `tooth_untightened_box_leaks_shift` proving boundary leakage when `B` is not subtracted.
3. **Sharp `#tooth` Cryptanalytic Falsifiers (Guardrails 2 & 4):**
   - `tooth_unmasked_fastbool_projection_distinguishes_prob_one`: running an unmasked integer linear
     projection (`FastBool` `y = T · w`) directly on private binary witness shares distinguishes two
     valid witnesses sharing the exact same public linear statement and Hamming weight with
     **probability `1`** (`natAbsDiff = n` out of `n` coins).
   - `tooth_gadget_inv_nonlinear_sum_mismatch`: concrete base-`2^11` counterexample proving
     `G^{-1}(t₁ + t₂) ≠ G^{-1}(t₁) + G^{-1}(t₂)` (necessity of `mlwe_hiding` before `G^{-1}`).
4. **`ePrint 2025/1026` Pre-Opening Randomized Check `[lambda] * [R_batch] == 0` Soundness:**
   - `pre_open_randomized_check_soundness_le_inv_Q`,
     `pre_open_randomized_check_soundness_p61_pow5`,
     `ext5_pre_open_randomized_check_unconditional`, and
     `pre_open_nonzero_lambda_zero_leakage_prhl`: over any finite field of size `Q` and
     **unconditionally** over `Dsig.Piop.Ext5` (`|Ext5| = p61^5 > 2^304`), any non-satisfying
     combined witness (`∃ j, R_j ≠ 0`) passes `λ * (∑_j ρ_j R_j) = 0` (`λ ≠ 0`) with probability
     `≤ 1 / p61^5 ≤ 2^-304`, while uniform `λ` hides which nonzero invalid residual occurred with
     **exact `0` `pRHL` loss**!
-/

namespace Dsig.Crypto.CoOuterLab71

set_option autoImplicit false

open Dsig.Piop
open Dsig.ConcreteSecurity
open Dsig.Prelude.CountingGame
open Dsig.Prelude.ProbabilisticRelationalHoare
open CommRingOps LawfulCommRing

/-! ## 1. 4-Limb Base-`2^11` + 40-Bit Smudging Exact Integer-Sum Non-Wraparound Below `p61` -/

/-- Prime modulus `p61 = 2^61 - 2^54 + 1 = 2287828610704211969` of `Ring71 = Z_{p61}[X] / Φ_71(X)`. -/
abbrev p61 : Nat := Dsig.Piop.p61

/-- Centered lift half-modulus `(p61 - 1) / 2 = 1143914305352105984`. -/
def halfP61 : Nat := 1143914305352105984

theorem halfP61_eq : halfP61 = (p61 - 1) / 2 ∧ 2 * halfP61 + 1 = p61 := by
  unfold halfP61 p61 Dsig.Piop.p61; decide

/-- Witness share limb width (`11` bits) and count (`4` limbs = `44` bits). -/
def coOuterLabLimbBits : Nat := 11
def coOuterLabLimbs : Nat := 4
def coOuterLabLimbInf : Nat := 1024
def coOuterLabSmudgeBound : Nat := 2 ^ 40
def coOuterLabMaxWitnessAbs : Nat := 2 ^ 30
def coOuterLabProtocolMaxSeats : Nat := 256
def coOuterLabMaxSeats : Nat := 65536

/-- Exact symmetric coverage `1023 * (2^44 - 1) / 2047 = 8_791_795_956_735` of 4 balanced base-`2^11`
digits in `[-1023, 1024]`. -/
def coOuterLabBalancedCoverage : Nat := 8791795956735

theorem coOuterLabBalancedCoverage_eq :
    coOuterLabBalancedCoverage = 1023 * (2 ^ 44 - 1) / 2047 := by
  unfold coOuterLabBalancedCoverage; decide

/-- Worst-case magnitude `1024 * (1 + 2^11 + 2^22 + 2^33) = 8_800_390_087_680` of any 4 digits
with `|d_l| ≤ 1024`. -/
def coOuterLab4LimbMax : Nat := 8800390087680

theorem coOuterLab4LimbMax_eq :
    coOuterLab4LimbMax = coOuterLabLimbInf * (1 + 2 ^ 11 + 2 ^ 22 + 2 ^ 33) := by
  unfold coOuterLab4LimbMax coOuterLabLimbInf; decide

/-- Recompose 4 base-`2^11` signed integer digits `(d₀, d₁, d₂, d₃)` over `ℤ`. -/
def recompose4Limbs (d₀ d₁ d₂ d₃ : Int) : Int :=
  d₀ + (2048 : Int) * d₁ + (4194304 : Int) * d₂ + (8589934592 : Int) * d₃

/-- Centered representative of `x mod p61` in `[-(p61 - 1)/2, (p61 - 1)/2]`. -/
def centeredModP61 (x : Int) : Int :=
  let r := x % (p61 : Int)
  if r ≤ (halfP61 : Int) then r else r - (p61 : Int)

theorem recompose4Limbs_natAbs_le (d₀ d₁ d₂ d₃ : Int)
    (h0 : d₀.natAbs ≤ coOuterLabLimbInf)
    (h1 : d₁.natAbs ≤ coOuterLabLimbInf)
    (h2 : d₂.natAbs ≤ coOuterLabLimbInf)
    (h3 : d₃.natAbs ≤ coOuterLabLimbInf) :
    (recompose4Limbs d₀ d₁ d₂ d₃).natAbs ≤ coOuterLab4LimbMax := by
  unfold recompose4Limbs coOuterLab4LimbMax coOuterLabLimbInf at *
  omega

/-- Telescoping 40-bit-smudged `(t, N)` share (`N = m + 2 ≥ 2`):
`[w]_0 = w + s_0`, `[w]_{k+1} = s_{k+1} - s_k` (`k < m`), `[w]_{m+1} = -s_m`. -/
def telescopingShare (m : Nat) (w : Int) (s : Fin (m + 1) → Int) (i : Fin (m + 2)) : Int :=
  if h0 : i.val = 0 then
    w + s ⟨0, Nat.zero_lt_succ m⟩
  else if hlast : i.val = m + 1 then
    - s ⟨m, Nat.lt_succ_self m⟩
  else
    s ⟨i.val, by omega⟩ - s ⟨i.val - 1, by omega⟩

private theorem telescoping_prefix_sum : ∀ (k m : Nat) (hk : k ≤ m) (w : Int) (s : Fin (m + 1) → Int),
    qsumInt (k + 1) (fun j => telescopingShare m w s ⟨j.val, by omega⟩) =
      w + s ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, m, _, w, s => by
    simp [qsumInt, telescopingShare]
  | k + 1, m, hk, w, s => by
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have ih := telescoping_prefix_sum k m hk' w s
    rw [show qsumInt (k + 1 + 1) (fun j => telescopingShare m w s ⟨j.val, by omega⟩) =
        qsumInt (k + 1) (fun j => telescopingShare m w s ⟨j.val, by omega⟩) +
        telescopingShare m w s ⟨k + 1, by omega⟩ from rfl]
    rw [ih]
    unfold telescopingShare
    have hne0 : ¬ (k + 1 = 0) := by omega
    have hnelast : ¬ (k + 1 = m + 1) := by omega
    simp only [hne0, hnelast, ↓reduceDIte]
    have hidx : (⟨k + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨k, Nat.lt_succ_of_le hk'⟩ := by
      apply Fin.ext; dsimp
    rw [hidx]
    omega

/-- **Exact Integer Sum of Telescoping Smudged Shares (`telescopingShare_exact_sum`).** -/
theorem telescopingShare_exact_sum (m : Nat) (w : Int) (s : Fin (m + 1) → Int) :
    qsumInt (m + 2) (telescopingShare m w s) = w := by
  have hstep : qsumInt (m + 2) (telescopingShare m w s) =
      qsumInt (m + 1) (fun j => telescopingShare m w s ⟨j.val, by omega⟩) +
      telescopingShare m w s ⟨m + 1, by omega⟩ := rfl
  rw [hstep, telescoping_prefix_sum m m (Nat.le_refl m) w s]
  unfold telescopingShare
  have hne0 : ¬ (m + 1 = 0) := by omega
  simp only [hne0, ↓reduceDIte]
  omega

/-- Every 40-bit-smudged telescoping share fits strictly inside `coOuterLabBalancedCoverage`
(`4` balanced base-`2^11` limbs) for **all** `N = m + 2 ≥ 2`! -/
theorem telescopingShare_fits_coverage (m : Nat) (w : Int) (s : Fin (m + 1) → Int)
    (hw : w.natAbs ≤ coOuterLabMaxWitnessAbs)
    (hs : ∀ k : Fin (m + 1), (s k).natAbs ≤ coOuterLabSmudgeBound)
    (i : Fin (m + 2)) :
    (telescopingShare m w s i).natAbs ≤ coOuterLabBalancedCoverage := by
  have hsm : coOuterLabSmudgeBound = 1099511627776 := by unfold coOuterLabSmudgeBound; decide
  have hmw : coOuterLabMaxWitnessAbs = 1073741824 := by unfold coOuterLabMaxWitnessAbs; decide
  unfold telescopingShare
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceDIte]
    have h1 := hs ⟨0, Nat.zero_lt_succ m⟩
    unfold coOuterLabBalancedCoverage at *
    omega
  · simp only [h0, ↓reduceDIte]
    by_cases hlast : i.val = m + 1
    · simp only [hlast, ↓reduceDIte]
      have h1 := hs ⟨m, Nat.lt_succ_self m⟩
      unfold coOuterLabBalancedCoverage at *
      omega
    · simp only [hlast, ↓reduceDIte]
      have h1 := hs ⟨i.val, by omega⟩
      have h2 := hs ⟨i.val - 1, by omega⟩
      unfold coOuterLabBalancedCoverage at *
      omega

private theorem qsumInt_natAbs_le_sum : ∀ (n : Nat) (f : Fin n → Int),
    (qsumInt n f).natAbs ≤ qsum n (fun i => (f i).natAbs)
  | 0, _ => Nat.le_refl 0
  | n + 1, f => by
    simp only [qsumInt, qsum]
    have htri := Int.natAbs_add_le (qsumInt n (fun i => f i.castSucc)) (f (Fin.last n))
    have ih := qsumInt_natAbs_le_sum n (fun i => f i.castSucc)
    omega

private theorem qsumInt_emod_eq : ∀ (n : Nat) (M : Int) (f : Fin n → Int),
    (qsumInt n (fun i => (f i) % M)) % M = (qsumInt n f) % M
  | 0, M, _ => rfl
  | n + 1, M, f => by
    simp only [qsumInt]
    rw [Int.add_emod, qsumInt_emod_eq n M (fun i => f i.castSucc),
        Int.emod_emod, ← Int.add_emod]

/-- Any integer `S` with `|S| ≤ halfP61` is recovered **identically** by `centeredModP61 S`
with zero modular wraparound. -/
theorem centeredModP61_of_natAbs_le_half (S : Int) (hS : S.natAbs ≤ halfP61) :
    centeredModP61 S = S := by
  unfold centeredModP61 p61 Dsig.Piop.p61 halfP61 at *
  dsimp only
  have hp : ((2287828610704211969 : Nat) : Int) = (2287828610704211969 : Int) := rfl
  have hh : ((1143914305352105984 : Nat) : Int) = (1143914305352105984 : Int) := rfl
  rw [hp, hh]
  by_cases hnonneg : 0 ≤ S
  · have hlt : S < 2287828610704211969 := by omega
    have hmod : S % 2287828610704211969 = S := Int.emod_eq_of_lt hnonneg hlt
    rw [hmod]
    have hle : S ≤ 1143914305352105984 := by omega
    simp [hle]
  · have h1 : 0 ≤ S + 2287828610704211969 := by omega
    have h2 : S + 2287828610704211969 < 2287828610704211969 := by omega
    have hmod : S % 2287828610704211969 = S + 2287828610704211969 := by
      have hm := Int.add_emod_right S (2287828610704211969 : Int)
      rw [Int.emod_eq_of_lt h1 h2] at hm
      exact hm.symm
    rw [hmod]
    have hnot : ¬ (S + 2287828610704211969 ≤ 1143914305352105984) := by omega
    simp only [hnot, ↓reduceIte]
    omega

/-- **Guardrail 1 Main Theorem (`no_mod_p61_wrap_of_bounded_shares`).**
For any seat count `N ≤ 2^16 = 65_536` and any `N` 4-limb base-`2^11` witness shares
(`∀ i, |share i| ≤ coOuterLab4LimbMax`, covering both `coOuterLabBalancedCoverage` and `±1024` 4-limb
digits):
1. The exact integer sum `∑_{i < N} share_i` satisfies `|∑_{i < N} share_i| < (p61 - 1) / 2`, and
2. The centered `mod p61` representative of the modular share sum `∑_{i < N} (share_i mod p61)`
   is **identically equal** to the exact integer sum `∑_{i < N} share_i` (`0` wraparound!). -/
theorem no_mod_p61_wrap_of_bounded_shares (N : Nat) (hN : N ≤ coOuterLabMaxSeats)
    (share : Fin N → Int) (hBound : ∀ i : Fin N, (share i).natAbs ≤ coOuterLab4LimbMax) :
    (qsumInt N share).natAbs < halfP61 ∧
      centeredModP61 (qsumInt N (fun i => (share i) % (p61 : Int))) = qsumInt N share := by
  have h1 : (qsumInt N share).natAbs ≤ qsum N (fun i => (share i).natAbs) :=
    qsumInt_natAbs_le_sum N share
  have h2 : qsum N (fun i => (share i).natAbs) ≤ N * coOuterLab4LimbMax :=
    qsum_le_mul hBound
  have h3 : N * coOuterLab4LimbMax ≤ coOuterLabMaxSeats * coOuterLab4LimbMax :=
    Nat.mul_le_mul_right coOuterLab4LimbMax hN
  have hlt : coOuterLabMaxSeats * coOuterLab4LimbMax < halfP61 := by
    unfold coOuterLabMaxSeats coOuterLab4LimbMax halfP61
    decide
  have habs_lt : (qsumInt N share).natAbs < halfP61 := by omega
  refine ⟨habs_lt, ?_⟩
  unfold centeredModP61
  rw [qsumInt_emod_eq N (p61 : Int) share]
  exact centeredModP61_of_natAbs_le_half (qsumInt N share) (Nat.le_of_lt habs_lt)

/-! ## 2. Homomorphic `Ring71` Ajtai Commitment Aggregation & `pRHL` Smudging Drowning -/

section HomomorphicAjtai

variable {R : Type} [LawfulCommRing R]

/-- Componentwise vector addition over `R` (`Ring71^κ`). -/
def vecAdd : List R → List R → List R
  | [], _ => []
  | _, [] => []
  | a :: xs, b :: ys => add a b :: vecAdd xs ys

/-- Zero vector of length `k` over `R`. -/
def zeroVec : Nat → List R
  | 0 => []
  | k + 1 => zero :: zeroVec k

/-- Inner product `⟨row, v⟩` over `R`. -/
def vecDot : List R → List R → R
  | [], _ => zero
  | _, [] => zero
  | a :: rs, x :: xs => add (mul a x) (vecDot rs xs)

/-- Ajtai matrix-vector product `A · w` over `R`. -/
def matMulVec (A : List (List R)) (w : List R) : List R :=
  A.map (fun row => vecDot row w)

/-- Sum `∑_{i < N} f i` of `N` length-`d` vectors over `R`. -/
def sumVec (d : Nat) : Nat → (Nat → List R) → List R
  | 0, _ => zeroVec d
  | n + 1, f => vecAdd (sumVec d n f) (f n)

theorem zeroVec_length (k : Nat) : (zeroVec (R := R) k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [zeroVec, ih]

theorem vecAdd_length : ∀ (u v : List R), u.length = v.length → (vecAdd u v).length = u.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp [vecAdd, vecAdd_length xs ys h]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem sumVec_length (d : Nat) : ∀ (n : Nat) (f : Nat → List R),
    (∀ i < n, (f i).length = d) → (sumVec d n f).length = d
  | 0, _, _ => zeroVec_length d
  | n + 1, f, hf => by
    simp only [sumVec]
    have hprev := sumVec_length d n f (fun i hi => hf i (by omega))
    have hlast := hf n (by omega)
    rw [vecAdd_length _ _ (hprev.trans hlast.symm), hprev]

theorem vecDot_zeroVec : ∀ (row : List R) (d : Nat), vecDot row (zeroVec d) = zero
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: rs, d + 1 => by
    simp [zeroVec, vecDot, mul_zero, zero_add, vecDot_zeroVec rs d]

theorem matMulVec_zeroVec (A : List (List R)) (d : Nat) :
    matMulVec A (zeroVec (R := R) d) = zeroVec A.length := by
  induction A with
  | nil => rfl
  | cons row rest ih =>
    show vecDot row (zeroVec d) :: matMulVec rest (zeroVec d) = zero :: zeroVec rest.length
    rw [vecDot_zeroVec, ih]

theorem vecDot_add_right : ∀ (row u v : List R),
    row.length = u.length → u.length = v.length →
    vecDot row (vecAdd u v) = add (vecDot row u) (vecDot row v)
  | [], [], [], _, _ => by simp [vecDot, add_zero]
  | a :: rs, x :: xs, y :: ys, h1, h2 => by
    simp only [List.length_cons, Nat.succ.injEq] at h1 h2
    simp only [vecAdd, vecDot]
    rw [vecDot_add_right rs xs ys h1 h2, left_distrib]
    rw [add_assoc (mul a x) (mul a y), ← add_assoc (mul a y) (vecDot rs xs) (vecDot rs ys),
        add_comm (mul a y) (vecDot rs xs), add_assoc (vecDot rs xs) (mul a y) (vecDot rs ys),
        ← add_assoc (mul a x) (vecDot rs xs)]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h

theorem matMulVec_add_right (A : List (List R)) (u v : List R)
    (hA : ∀ row ∈ A, row.length = u.length) (huv : u.length = v.length) :
    matMulVec A (vecAdd u v) = vecAdd (matMulVec A u) (matMulVec A v) := by
  induction A with
  | nil => rfl
  | cons row rest ih =>
    simp only [matMulVec, List.map_cons, vecAdd]
    have hrow : row.length = u.length := hA row (List.mem_cons_self ..)
    have hrest : ∀ r ∈ rest, r.length = u.length := fun r hr => hA r (List.mem_cons_of_mem _ hr)
    rw [vecDot_add_right row u v hrow huv]
    exact congrArg (add (vecDot row u) (vecDot row v) :: ·) (ih hrest)

theorem vecAdd_assoc : ∀ (u v w : List R),
    u.length = v.length → v.length = w.length →
    vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w)
  | [], [], [], _, _ => rfl
  | a :: xs, b :: ys, c :: zs, h1, h2 => by
    simp only [List.length_cons, Nat.succ.injEq] at h1 h2
    simp [vecAdd, add_assoc, vecAdd_assoc xs ys zs h1 h2]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h

theorem vecAdd_comm : ∀ (u v : List R), u.length = v.length → vecAdd u v = vecAdd v u
  | [], [], _ => rfl
  | a :: xs, b :: ys, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp [vecAdd, add_comm, vecAdd_comm xs ys h]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem vecAdd_zero_left : ∀ (u : List R), vecAdd (zeroVec u.length) u = u
  | [] => rfl
  | a :: xs => by simp [zeroVec, vecAdd, zero_add, vecAdd_zero_left xs]

/-- **Homomorphic `Ring71` Ajtai Commitment Aggregation (`homomorphic_ajtai_commit_sum`).**
Over any `LawfulCommRing R` (`Ring71 = Z_{p61}[X] / Φ_71(X)`), summing `N` seats' local Ajtai
commitment shares `A · w_i` (`0` MPC hashes!) equals the Ajtai commitment `A · (∑_{i < N} w_i)`
of the aggregated witness `∑_{i < N} w_i`. -/
theorem homomorphic_ajtai_commit_sum (A : List (List R)) (dim : Nat)
    (hA : ∀ row ∈ A, row.length = dim) :
    ∀ (N : Nat) (w : Nat → List R),
      (∀ i < N, (w i).length = dim) →
      sumVec A.length N (fun i => matMulVec A (w i)) = matMulVec A (sumVec dim N w)
  | 0, _, _ => (matMulVec_zeroVec A dim).symm
  | n + 1, w, hw => by
    simp only [sumVec]
    have ih := homomorphic_ajtai_commit_sum A dim hA n w (fun i hi => hw i (by omega))
    have hlen_sum : (sumVec dim n w).length = dim :=
      sumVec_length dim n w (fun i hi => hw i (by omega))
    have hA_sum : ∀ row ∈ A, row.length = (sumVec dim n w).length :=
      fun row hr => (hA row hr).trans hlen_sum.symm
    have huv : (sumVec dim n w).length = (w n).length :=
      hlen_sum.trans (hw n (by omega)).symm
    rw [ih, matMulVec_add_right A (sumVec dim n w) (w n) hA_sum huv]

/-- **Blinded Homomorphic Tier-1 Commitment Aggregation (`homomorphic_blinded_ajtai_commit_sum`).**
Summing `N` `mlwe_hiding`-blinded commitment shares `t_i = A_x w_i + A_bl e_i` yields
`A_x (∑_{i < N} w_i) + A_bl (∑_{i < N} e_i)` prior to public `G^{-1}` decomposition (Guardrail 4). -/
theorem homomorphic_blinded_ajtai_commit_sum (Ax Abl : List (List R))
    (kappa dimW dimE : Nat)
    (hLenX : Ax.length = kappa) (hLenBl : Abl.length = kappa)
    (hAx : ∀ row ∈ Ax, row.length = dimW)
    (hAbl : ∀ row ∈ Abl, row.length = dimE) :
    ∀ (N : Nat) (w e : Nat → List R),
      (∀ i < N, (w i).length = dimW) →
      (∀ i < N, (e i).length = dimE) →
      sumVec kappa N (fun i => vecAdd (matMulVec Ax (w i)) (matMulVec Abl (e i))) =
        vecAdd (matMulVec Ax (sumVec dimW N w)) (matMulVec Abl (sumVec dimE N e))
  | 0, _, _, _, _ => by
    simp only [sumVec]
    rw [matMulVec_zeroVec Ax dimW, matMulVec_zeroVec Abl dimE, hLenX, hLenBl]
    have hz := vecAdd_zero_left (zeroVec (R := R) kappa)
    rw [zeroVec_length] at hz
    exact hz.symm
  | n + 1, w, e, hw, he => by
    simp only [sumVec]
    have ih := homomorphic_blinded_ajtai_commit_sum Ax Abl kappa dimW dimE hLenX hLenBl hAx hAbl n w e
      (fun i hi => hw i (by omega)) (fun i hi => he i (by omega))
    rw [ih]
    have hsumW : (sumVec dimW n w).length = dimW := sumVec_length dimW n w (fun i hi => hw i (by omega))
    have hsumE : (sumVec dimE n e).length = dimE := sumVec_length dimE n e (fun i hi => he i (by omega))
    rw [matMulVec_add_right Ax (sumVec dimW n w) (w n)
          (fun r hr => (hAx r hr).trans hsumW.symm) (hsumW.trans (hw n (by omega)).symm),
        matMulVec_add_right Abl (sumVec dimE n e) (e n)
          (fun r hr => (hAbl r hr).trans hsumE.symm) (hsumE.trans (he n (by omega)).symm)]
    have l1 : (matMulVec Ax (sumVec dimW n w)).length = kappa := by simp [matMulVec, hLenX]
    have l2 : (matMulVec Abl (sumVec dimE n e)).length = kappa := by simp [matMulVec, hLenBl]
    have l3 : (matMulVec Ax (w n)).length = kappa := by simp [matMulVec, hLenX]
    have l4 : (matMulVec Abl (e n)).length = kappa := by simp [matMulVec, hLenBl]
    have l34 : (vecAdd (matMulVec Ax (w n)) (matMulVec Abl (e n))).length = kappa := by
      rw [vecAdd_length _ _ (l3.trans l4.symm), l3]
    have l24 : (vecAdd (matMulVec Abl (sumVec dimE n e)) (matMulVec Abl (e n))).length = kappa := by
      rw [vecAdd_length _ _ (l2.trans l4.symm), l2]
    rw [vecAdd_assoc _ _ _ (l1.trans l2.symm) (l2.trans l34.symm),
        ← vecAdd_assoc (matMulVec Abl (sumVec dimE n e)) (matMulVec Ax (w n)) (matMulVec Abl (e n))
            (l2.trans l3.symm) (l3.trans l4.symm),
        vecAdd_comm (matMulVec Abl (sumVec dimE n e)) (matMulVec Ax (w n)) (l2.trans l3.symm),
        vecAdd_assoc (matMulVec Ax (w n)) (matMulVec Abl (sumVec dimE n e)) (matMulVec Abl (e n))
            (l3.trans l2.symm) (l2.trans l4.symm),
        ← vecAdd_assoc (matMulVec Ax (sumVec dimW n w)) (matMulVec Ax (w n)) _
            (l1.trans l3.symm) (l3.trans l24.symm)]

end HomomorphicAjtai

/-- Centered uniform smudging distribution `u + v` for `u ← [-B, B]` (`2 * B + 1` equiprobable coins). -/
def smudgeDist (B : Nat) (v : Int) : Dist (2 * B + 1) Int :=
  fun u => ((u.val : Int) - (B : Int)) + v

private def cyclicSubPerm (M d : Nat) (hd : d ≤ M) (u : Fin M) : Fin M :=
  if _ : d ≤ u.val then
    ⟨u.val - d, by omega⟩
  else
    ⟨u.val + M - d, by omega⟩

private def cyclicAddPerm (M d : Nat) (hd : d ≤ M) (w : Fin M) : Fin M :=
  if h : w.val + d < M then
    ⟨w.val + d, h⟩
  else
    ⟨w.val + d - M, by omega⟩

private theorem cyclicAdd_cyclicSub {M d : Nat} (hd : d ≤ M) (u : Fin M) :
    cyclicAddPerm M d hd (cyclicSubPerm M d hd u) = u := by
  unfold cyclicSubPerm cyclicAddPerm
  by_cases h1 : d ≤ u.val
  · simp only [h1, ↓reduceDIte]
    have h2 : u.val - d + d < M := by have := u.isLt; omega
    simp only [h2, ↓reduceDIte]
    apply Fin.ext; dsimp; omega
  · simp only [h1, ↓reduceDIte]
    have h2 : ¬ (u.val + M - d + d < M) := by omega
    simp only [h2, ↓reduceDIte]
    apply Fin.ext; dsimp; omega

private theorem cyclicSubPerm_injective (M d : Nat) (hd : d ≤ M) :
    Function.Injective (cyclicSubPerm M d hd) := by
  intro x y hxy
  have h := congrArg (cyclicAddPerm M d hd) hxy
  simpa [cyclicAdd_cyclicSub] using h

private theorem countBad_val_lt_le : ∀ (n d : Nat),
    countBadFin n (fun u => decide (u.val < d)) ≤ d
  | 0, _ => Nat.zero_le _
  | m + 1, d => by
    unfold countBadFin countBad
    simp only [id_eq, qsum]
    have hcast : qsum m (fun i : Fin m => if decide (i.castSucc.val < d) then 1 else 0) =
        qsum m (fun i : Fin m => if decide (i.val < d) then 1 else 0) :=
      qsum_congr (fun _ => rfl)
    rw [hcast]
    have hbound : qsum m (fun i : Fin m => if decide (i.val < d) then 1 else 0) ≤ m := by
      have h1 := qsum_le_mul (n := m) (c := 1)
        (f := fun i : Fin m => if decide (i.val < d) then 1 else 0)
        (fun _ => by split <;> omega)
      omega
    have ih : qsum m (fun i : Fin m => if decide (i.val < d) then 1 else 0) ≤ d :=
      countBad_val_lt_le m d
    have hfin : (Fin.last m).val = m := rfl
    by_cases hlast : (Fin.last m).val < d
    · simp only [hlast, decide_true, ↓reduceIte]; omega
    · simp only [hlast, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih

private theorem smudging_prhl_nonneg (B d Δ : Nat) (v₀ v₁ : Int)
    (hdiff : v₁ - v₀ = (d : Int)) (hdΔ : d ≤ Δ) (hΔ : Δ ≤ 2 * B + 1) :
    PrhlTriple (2 * B + 1) (smudgeDist B v₀) (smudgeDist B v₁) Eq Δ := by
  have hdM : d ≤ 2 * B + 1 := Nat.le_trans hdΔ hΔ
  let π := cyclicSubPerm (2 * B + 1) d hdM
  let bad : Fin (2 * B + 1) → Bool := fun u => decide (u.val < d)
  refine prhl_conseq
    (prhl_perm_upto_bad (2 * B + 1) (smudgeDist B v₀) (smudgeDist B v₁) Eq π
      (cyclicSubPerm_injective (2 * B + 1) d hdM) bad ?_)
    (fun _ _ h => h)
    (Nat.le_trans (countBad_val_lt_le (2 * B + 1) d) hdΔ)
  intro u hbu
  have hge : d ≤ u.val := by
    dsimp [bad] at hbu
    by_cases hlt : u.val < d
    · simp [hlt] at hbu
    · omega
  dsimp [smudgeDist, π, cyclicSubPerm]
  simp only [hge, ↓reduceDIte]
  omega

/-- **Constructive `pRHL` Statistical Smudging Drowning Bound (`smudging_drowning_prhl_triple`).** -/
theorem smudging_drowning_prhl_triple (B Δ : Nat) (v₀ v₁ : Int)
    (hDiff : (v₁ - v₀).natAbs ≤ Δ) (hΔ : Δ ≤ 2 * B + 1) :
    PrhlTriple (2 * B + 1) (smudgeDist B v₀) (smudgeDist B v₁) Eq Δ := by
  by_cases hle : v₀ ≤ v₁
  · let d : Nat := (v₁ - v₀).natAbs
    have hd_eq : v₁ - v₀ = (d : Int) := by dsimp [d]; omega
    exact smudging_prhl_nonneg B d Δ v₀ v₁ hd_eq hDiff hΔ
  · let d : Nat := (v₀ - v₁).natAbs
    have hd_eq : v₀ - v₁ = (d : Int) := by dsimp [d]; omega
    have hdΔ : d ≤ Δ := by dsimp [d]; omega
    have hrev := smudging_prhl_nonneg B d Δ v₁ v₀ hd_eq hdΔ hΔ
    rcases hrev with ⟨π₁, π₂, bad, hπ₁, hπ₂, hR, hbad⟩
    exact ⟨π₂, π₁, bad, hπ₂, hπ₁, fun i hb => (hR i hb).symm, hbad⟩

/-- **Smudging Distinguisher Advantage Bound (`smudging_drowning_distinguisher_bound`).** -/
theorem smudging_drowning_distinguisher_bound (B Δ : Nat) (v₀ v₁ : Int)
    (hDiff : (v₁ - v₀).natAbs ≤ Δ) (hΔ : Δ ≤ 2 * B + 1) (D : Int → Bool) :
    natAbsDiff ((smudgeDist B v₀).mass D) ((smudgeDist B v₁).mass D) ≤ Δ :=
  prhl_triple_distinguisher_bound (smudging_drowning_prhl_triple B Δ v₀ v₁ hDiff hΔ)
    D D (fun _ _ h => congrArg D h)

/-- Concrete 40-bit smudging fractional distinguishing bound: for binary/ternary secrets
`v₀, v₁ ∈ {-1, 0, 1}` (`|v₁ - v₀| ≤ 2`) and `B = 2^40`, distinguishing advantage is `≤ 2^-40`! -/
theorem smudging_drowning_40bit_frac_bound (v₀ v₁ : Int)
    (hDiff : (v₁ - v₀).natAbs ≤ 2) (D : Int → Bool) :
    (⟨natAbsDiff ((smudgeDist coOuterLabSmudgeBound v₀).mass D)
                 ((smudgeDist coOuterLabSmudgeBound v₁).mass D),
      2 * coOuterLabSmudgeBound + 1, Nat.succ_pos (2 * coOuterLabSmudgeBound)⟩ : Frac) ≤
      Frac.twoNeg 40 := by
  have hΔ : 2 ≤ 2 * coOuterLabSmudgeBound + 1 := by
    unfold coOuterLabSmudgeBound; omega
  have hmass := smudging_drowning_distinguisher_bound coOuterLabSmudgeBound 2 v₀ v₁ hDiff hΔ D
  rw [Frac.le_twoNeg_iff]
  dsimp
  have hmul := Nat.mul_le_mul_right (2 ^ 40) hmass
  unfold coOuterLabSmudgeBound at *
  omega

/-- Reference uniform distribution on `[-(A : Int), (A : Int))` (`2 * A` equiprobable integers). -/
def acceptedSingleBoxDist (A : Nat) : Dist (2 * A) Int :=
  fun u => (u.val : Int) - (A : Int)

/-- Tightened single-box acceptance predicate `z ∈ [-(M - B), M - B)` (`Guardrail 3`). -/
def inAcceptBox (M B : Nat) (z : Int) : Bool :=
  decide (-(((M - B : Nat) : Int)) ≤ z ∧ z < ((M - B : Nat) : Int))

private theorem inAcceptBox_eq_true (M B : Nat) (z : Int)
    (h : -(((M - B : Nat) : Int)) ≤ z ∧ z < ((M - B : Nat) : Int)) :
    inAcceptBox M B z = true := by
  unfold inAcceptBox; exact decide_eq_true h

private theorem inAcceptBox_eq_false (M B : Nat) (z : Int)
    (h : ¬ (-(((M - B : Nat) : Int)) ≤ z ∧ z < ((M - B : Nat) : Int))) :
    inAcceptBox M B z = false := by
  unfold inAcceptBox; exact decide_eq_false h

private theorem qsum_zero_of_all_zero : ∀ (n : Nat) (f : Fin n → Nat),
    (∀ i : Fin n, f i = 0) → qsum n f = 0
  | 0, _, _ => rfl
  | m + 1, f, hf => by
    simp only [qsum, hf (Fin.last m), qsum_zero_of_all_zero m _ (fun i => hf i.castSucc)]

/-- Actual shifted-box pre-open rejection experiment:
sample `Y` uniformly from `[-M, M)` (`2 * M` equiprobable points), add secret shift `δ = c * x`,
and output `some (Y + δ)` if `Y + δ ∈ [-(M - B), M - B)` or `none` on pre-open rejection. -/
def shiftedBoxTrialDist (M B : Nat) (δ : Int) : Dist (2 * M) (Option Int) :=
  fun u =>
    let z : Int := ((u.val : Int) - (M : Int)) + δ
    if inAcceptBox M B z then some z else none

private theorem shifted_box_trial_prhl_nonneg (M B d : Nat) (δ₁ δ₂ : Int)
    (hBM : B ≤ M) (hδ₁ : δ₁.natAbs ≤ B) (hδ₂ : δ₂.natAbs ≤ B)
    (hd : δ₂ - δ₁ = (d : Int)) :
    PrhlTriple (2 * M) (shiftedBoxTrialDist M B δ₁) (shiftedBoxTrialDist M B δ₂) Eq 0 := by
  have hd2M : d ≤ 2 * M := by omega
  let π := cyclicSubPerm (2 * M) d hd2M
  refine prhl_bijection_zero_loss (2 * M)
    (shiftedBoxTrialDist M B δ₁) (shiftedBoxTrialDist M B δ₂) Eq π
    (cyclicSubPerm_injective (2 * M) d hd2M) ?_
  intro u
  have hu := u.isLt
  simp only [shiftedBoxTrialDist, π, cyclicSubPerm]
  by_cases hge : d ≤ u.val
  · simp only [hge, ↓reduceDIte]
    have hz : (((u.val - d : Nat) : Int) - (M : Int)) + δ₂ =
              ((u.val : Int) - (M : Int)) + δ₁ := by omega
    simp only [hz]
  · simp only [hge, ↓reduceDIte]
    have h1 : ¬ (-(((M - B : Nat) : Int)) ≤ ((u.val : Int) - (M : Int)) + δ₁ ∧
                 ((u.val : Int) - (M : Int)) + δ₁ < ((M - B : Nat) : Int)) := by omega
    have h2 : ¬ (-(((M - B : Nat) : Int)) ≤ (((u.val + 2 * M - d : Nat) : Int) - (M : Int)) + δ₂ ∧
                 (((u.val + 2 * M - d : Nat) : Int) - (M : Int)) + δ₂ < ((M - B : Nat) : Int)) := by
      omega
    simp only [inAcceptBox_eq_false M B _ h1, inAcceptBox_eq_false M B _ h2, Bool.false_eq_true, ↓reduceIte]

/-- **Guardrail 3 Shifted-Box Trial Zero-Loss `pRHL` Theorem (`shifted_box_trial_prhl_zero_loss`).**
For ANY two secret shifts `δ₁, δ₂` satisfying `|δ₁| ≤ B` and `|δ₂| ≤ B` (`B ≤ M`), the shifted-box
rejection experiment `Y + δ` (`Y ← [-M, M)`, outputting `some (Y + δ)` iff `Y + δ ∈ [-(M - B), M - B)`
and `none` otherwise) has **exact `0` `pRHL` distinguishing loss** between `δ₁` and `δ₂`! -/
theorem shifted_box_trial_prhl_zero_loss (M B : Nat) (δ₁ δ₂ : Int)
    (hBM : B ≤ M) (hδ₁ : δ₁.natAbs ≤ B) (hδ₂ : δ₂.natAbs ≤ B) :
    PrhlTriple (2 * M) (shiftedBoxTrialDist M B δ₁) (shiftedBoxTrialDist M B δ₂) Eq 0 := by
  by_cases hle : δ₁ ≤ δ₂
  · let d : Nat := (δ₂ - δ₁).natAbs
    have hd : δ₂ - δ₁ = (d : Int) := by dsimp [d]; omega
    exact shifted_box_trial_prhl_nonneg M B d δ₁ δ₂ hBM hδ₁ hδ₂ hd
  · let d : Nat := (δ₁ - δ₂).natAbs
    have hd : δ₁ - δ₂ = (d : Int) := by dsimp [d]; omega
    have hrev := shifted_box_trial_prhl_nonneg M B d δ₂ δ₁ hBM hδ₂ hδ₁ hd
    rcases hrev with ⟨π₁, π₂, bad, hπ₁, hπ₂, hR, hbad⟩
    exact ⟨π₂, π₁, bad, hπ₂, hπ₁, fun i hb => (hR i hb).symm, hbad⟩

private theorem qsum_interval_count : ∀ (n lo len : Nat), lo + len ≤ n →
    qsum n (fun u : Fin n => if decide (lo ≤ u.val ∧ u.val < lo + len) then 1 else 0) = len
  | 0, lo, len, h => by
    have hlen : len = 0 := by omega
    subst hlen; rfl
  | m + 1, lo, len, h => by
    simp only [qsum]
    have hcast : qsum m (fun i : Fin m =>
        if decide (lo ≤ i.castSucc.val ∧ i.castSucc.val < lo + len) then 1 else 0) =
        qsum m (fun i : Fin m => if decide (lo ≤ i.val ∧ i.val < lo + len) then 1 else 0) :=
      qsum_congr (fun _ => rfl)
    rw [hcast]
    have hfin : (Fin.last m).val = m := rfl
    rw [hfin]
    by_cases hle : lo + len ≤ m
    · have ih := qsum_interval_count m lo len hle
      have hnot : ¬ (lo ≤ m ∧ m < lo + len) := by omega
      rw [ih, decide_eq_false hnot]
      rfl
    · cases len with
      | zero =>
        have hlo : lo = m + 1 := by omega
        subst hlo
        have hz : qsum m (fun i : Fin m =>
            if decide (m + 1 ≤ i.val ∧ i.val < m + 1 + 0) then 1 else 0) = 0 := by
          apply qsum_zero_of_all_zero; intro i
          have hn : ¬ (m + 1 ≤ i.val ∧ i.val < m + 1 + 0) := by have := i.isLt; omega
          rw [decide_eq_false hn]; rfl
        have hn_last : ¬ (m + 1 ≤ m ∧ m < m + 1 + 0) := by omega
        rw [hz, decide_eq_false hn_last]
        rfl
      | succ len' =>
        have heq_m : lo + len' = m := by omega
        have hhead : qsum m (fun i : Fin m =>
            if decide (lo ≤ i.val ∧ i.val < lo + (len' + 1)) then 1 else 0) =
            qsum m (fun i : Fin m =>
              if decide (lo ≤ i.val ∧ i.val < lo + len') then 1 else 0) := by
          apply qsum_congr; intro i
          have hi := i.isLt
          by_cases h1 : lo ≤ i.val ∧ i.val < lo + len'
          · have h2 : lo ≤ i.val ∧ i.val < lo + (len' + 1) := by omega
            rw [decide_eq_true h1, decide_eq_true h2]
          · have h2 : ¬ (lo ≤ i.val ∧ i.val < lo + (len' + 1)) := by omega
            rw [decide_eq_false h1, decide_eq_false h2]
        rw [hhead, qsum_interval_count m lo len' (by omega)]
        have hlast : lo ≤ m ∧ m < lo + (len' + 1) := by omega
        rw [decide_eq_true hlast]
        rfl

/-- **Exact Witness-Independent Acceptance Count (`shifted_box_accept_mass_eq`).**
For ANY shift `δ` with `|δ| ≤ B` (`B ≤ M`), exactly `2 * (M - B)` out of `2 * M` mask draws
land inside `[-(M - B), M - B)`, completely independent of `δ`! -/
theorem shifted_box_accept_mass_eq (M B : Nat) (δ : Int)
    (hBM : B ≤ M) (hδ : δ.natAbs ≤ B) :
    (shiftedBoxTrialDist M B δ).mass Option.isSome = 2 * (M - B) := by
  have hprhl := shifted_box_trial_prhl_zero_loss M B δ 0 hBM hδ (by simp)
  have hdiff := prhl_triple_distinguisher_bound hprhl Option.isSome Option.isSome
    (fun _ _ h => congrArg Option.isSome h)
  have heq0 : (shiftedBoxTrialDist M B δ).mass Option.isSome =
      (shiftedBoxTrialDist M B 0).mass Option.isSome :=
    (natAbsDiff_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero hdiff)
  rw [heq0]
  unfold Dist.mass countFin count
  simp only [id_eq]
  have hcongr : qsum (2 * M) (fun u : Fin (2 * M) =>
      if (shiftedBoxTrialDist M B 0 u).isSome then 1 else 0) =
      qsum (2 * M) (fun u : Fin (2 * M) =>
        if decide (B ≤ u.val ∧ u.val < B + 2 * (M - B)) then 1 else 0) := by
    apply qsum_congr; intro u
    simp only [shiftedBoxTrialDist]
    by_cases h : B ≤ u.val ∧ u.val < B + 2 * (M - B)
    · have hz : -(((M - B : Nat) : Int)) ≤ ((u.val : Int) - (M : Int)) + 0 ∧
                ((u.val : Int) - (M : Int)) + 0 < ((M - B : Nat) : Int) := by omega
      simp only [inAcceptBox_eq_true M B _ hz, decide_eq_true h, ↓reduceIte, Option.isSome_some]
    · have hz : ¬ (-(((M - B : Nat) : Int)) ≤ ((u.val : Int) - (M : Int)) + 0 ∧
                   ((u.val : Int) - (M : Int)) + 0 < ((M - B : Nat) : Int)) := by omega
      simp only [inAcceptBox_eq_false M B _ hz, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, Option.isSome_none]
  rw [hcongr]
  exact qsum_interval_count (2 * M) B (2 * (M - B)) (by omega)

/-- Exact acceptance probability fraction of `shiftedBoxTrialDist M B δ` (`0 < M`). -/
def shiftedBoxAcceptProb (M B : Nat) (hM : 0 < M) (δ : Int) : Frac :=
  ⟨(shiftedBoxTrialDist M B δ).mass Option.isSome, 2 * M, by omega⟩

/-- **Exact Witness-Independent Acceptance Probability (`shifted_box_accept_prob_eq`).**
For any `0 < M`, `B ≤ M`, and shift `|δ| ≤ B`, the acceptance probability fraction is
identically `(2 * (M - B)) / (2 * M)` (independent of the secret witness shift `δ`). -/
theorem shifted_box_accept_prob_eq (M B : Nat) (hM : 0 < M) (δ : Int)
    (hBM : B ≤ M) (hδ : δ.natAbs ≤ B) :
    shiftedBoxAcceptProb M B hM δ = ⟨2 * (M - B), 2 * M, by omega⟩ := by
  unfold shiftedBoxAcceptProb
  simp only [shifted_box_accept_mass_eq M B δ hBM hδ]

/-- First accepted mask index `(B - δ) ∈ [0, 2 * B]` inside `Fin (2 * M)` for `|δ| ≤ B`. -/
def acceptStartOffset (B : Nat) (δ : Int) : Nat :=
  ((B : Int) - δ).toNat

/-- Explicit conditioned distribution of `Z = Y + δ` restricted to the `2 * (M - B)` accepted
mask draws `u ∈ [B - δ, B - δ + 2 * (M - B))` where `Y + δ ∈ [-(M - B), M - B)`. -/
def conditionedShiftedBoxDist (M B : Nat) (δ : Int)
    (_hBM : B ≤ M) (_hδ : δ.natAbs ≤ B) : Dist (2 * (M - B)) Int :=
  fun k => (((acceptStartOffset B δ + k.val : Nat) : Int) - (M : Int)) + δ

theorem conditionedShiftedBoxDist_apply_eq (M B : Nat) (δ : Int)
    (hBM : B ≤ M) (hδ : δ.natAbs ≤ B) (k : Fin (2 * (M - B))) :
    conditionedShiftedBoxDist M B δ hBM hδ k = acceptedSingleBoxDist (M - B) k := by
  dsimp [conditionedShiftedBoxDist, acceptedSingleBoxDist, acceptStartOffset]
  omega

/-- **Exact Conditioning Equivalence (`conditionedShiftedBoxDist_mass_eq_trial_some_mass`).**
For every distinguisher `D : Int → Bool`, the mass of `D` under `conditionedShiftedBoxDist M B δ`
equals the exact count of accepted `some z` draws satisfying `D z` in `shiftedBoxTrialDist M B δ`. -/
theorem conditionedShiftedBoxDist_mass_eq_trial_some_mass (M B : Nat) (δ : Int)
    (hBM : B ≤ M) (hδ : δ.natAbs ≤ B) (D : Int → Bool) :
    (conditionedShiftedBoxDist M B δ hBM hδ).mass D =
      (shiftedBoxTrialDist M B δ).mass (fun o => match o with | some z => D z | none => false) := by
  let P : Option Int → Bool := fun o => match o with | some z => D z | none => false
  have hprhl := shifted_box_trial_prhl_zero_loss M B δ 0 hBM hδ (by simp)
  have hdiff := prhl_triple_distinguisher_bound hprhl P P (fun _ _ h => congrArg P h)
  have heq0 : (shiftedBoxTrialDist M B δ).mass P = (shiftedBoxTrialDist M B 0).mass P :=
    (natAbsDiff_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero hdiff)
  change (conditionedShiftedBoxDist M B δ hBM hδ).mass D = (shiftedBoxTrialDist M B δ).mass P
  rw [heq0]
  have hcond_eq : (conditionedShiftedBoxDist M B δ hBM hδ).mass D =
      (acceptedSingleBoxDist (M - B)).mass D := by
    unfold Dist.mass countFin count
    apply qsum_congr; intro k
    simp only [id_eq, conditionedShiftedBoxDist_apply_eq M B δ hBM hδ k]
  rw [hcond_eq]
  unfold Dist.mass countFin count
  simp only [id_eq]
  have hlen : 2 * M = (B + 2 * (M - B)) + B := by omega
  rw [qsum_cast hlen, qsum_add_split (B + 2 * (M - B)) B, qsum_add_split B (2 * (M - B))]
  have hlo0 : qsum B (fun i : Fin B =>
      if P (shiftedBoxTrialDist M B 0 (Fin.cast hlen.symm ⟨i.val, by omega⟩)) then 1 else 0) = 0 := by
    apply qsum_zero_of_all_zero; intro i
    have hi := i.isLt
    have hn : ¬ (-(((M - B : Nat) : Int)) ≤ ((i.val : Int) - (M : Int)) + 0 ∧
                 ((i.val : Int) - (M : Int)) + 0 < ((M - B : Nat) : Int)) := by omega
    simp only [P, shiftedBoxTrialDist, Fin.val_cast, inAcceptBox_eq_false M B _ hn, Bool.false_eq_true, ↓reduceIte]
  have hhi0 : qsum B (fun j : Fin B =>
      if P (shiftedBoxTrialDist M B 0
        (Fin.cast hlen.symm ⟨B + 2 * (M - B) + j.val, by omega⟩)) then 1 else 0) = 0 := by
    apply qsum_zero_of_all_zero; intro j
    have hj := j.isLt
    have hn : ¬ (-(((M - B : Nat) : Int)) ≤ (((B + 2 * (M - B) + j.val : Nat) : Int) - (M : Int)) + 0 ∧
                 (((B + 2 * (M - B) + j.val : Nat) : Int) - (M : Int)) + 0 < ((M - B : Nat) : Int)) := by
      omega
    simp only [P, shiftedBoxTrialDist, Fin.val_cast, inAcceptBox_eq_false M B _ hn, Bool.false_eq_true, ↓reduceIte]
  have hmid : qsum (2 * (M - B)) (fun k : Fin (2 * (M - B)) =>
      if P (shiftedBoxTrialDist M B 0 (Fin.cast hlen.symm ⟨B + k.val, by omega⟩)) then 1 else 0) =
      qsum (2 * (M - B)) (fun k : Fin (2 * (M - B)) =>
        if D (acceptedSingleBoxDist (M - B) k) then 1 else 0) := by
    apply qsum_congr; intro k
    have hk := k.isLt
    have hyes : -(((M - B : Nat) : Int)) ≤ (((B + k.val : Nat) : Int) - (M : Int)) + 0 ∧
                (((B + k.val : Nat) : Int) - (M : Int)) + 0 < ((M - B : Nat) : Int) := by omega
    simp only [P, shiftedBoxTrialDist, Fin.val_cast, inAcceptBox_eq_true M B _ hyes, ↓reduceIte]
    have hval : (((B + k.val : Nat) : Int) - (M : Int)) + 0 =
                acceptedSingleBoxDist (M - B) k := by
      dsimp [acceptedSingleBoxDist]; omega
    rw [hval]
  rw [hlo0, hhi0, hmid]
  omega

/-- **Guardrail 3 Conditioned Shifted-Box Zero-Loss `pRHL` Theorem (`shifted_box_conditioned_prhl_zero_loss`).**
Conditioned on acceptance `Z ∈ [-(M - B), M - B)`, any two secret shifts `δ₁, δ₂` with `|δ₁| ≤ B`
and `|δ₂| ≤ B` induce the **exact same uniform distribution** on `[-(M - B), M - B)` (`0` `pRHL` loss),
and match `acceptedSingleBoxDist (M - B)` with `0` loss! -/
theorem shifted_box_conditioned_prhl_zero_loss (M B : Nat) (δ₁ δ₂ : Int)
    (hBM : B ≤ M) (hδ₁ : δ₁.natAbs ≤ B) (hδ₂ : δ₂.natAbs ≤ B) :
    PrhlTriple (2 * (M - B))
      (conditionedShiftedBoxDist M B δ₁ hBM hδ₁)
      (conditionedShiftedBoxDist M B δ₂ hBM hδ₂) Eq 0 ∧
    PrhlTriple (2 * (M - B))
      (conditionedShiftedBoxDist M B δ₁ hBM hδ₁)
      (acceptedSingleBoxDist (M - B)) Eq 0 := by
  refine ⟨?_, ?_⟩
  · refine prhl_bijection_zero_loss (2 * (M - B))
      (conditionedShiftedBoxDist M B δ₁ hBM hδ₁)
      (conditionedShiftedBoxDist M B δ₂ hBM hδ₂) Eq id (fun _ _ h => h) ?_
    intro k
    simp only [id_eq, conditionedShiftedBoxDist_apply_eq]
  · refine prhl_bijection_zero_loss (2 * (M - B))
      (conditionedShiftedBoxDist M B δ₁ hBM hδ₁)
      (acceptedSingleBoxDist (M - B)) Eq id (fun _ _ h => h) ?_
    intro k
    simp only [id_eq, conditionedShiftedBoxDist_apply_eq]

/-- **Guardrail 3 `#tooth` Boundary-Leak Falsifier (`tooth_untightened_box_leaks_shift`).**
If the acceptance window is NOT tightened by the shift bound `B` (`B_window = 0`, checking
`Z ∈ [-M, M)` instead of `[-(M - B), M - B)`), then even a `+1` shift (`δ = 1` vs `δ = 0`, `M ≥ 1`)
leaks via BOTH the rejection rate (`2 * M` vs `2 * M - 1` accepted coins) AND the boundary point
`some (-M)` (`mass = 1` under `δ = 0` vs `mass = 0` under `δ = 1`)! -/
#tooth tooth_untightened_box_leaks_shift :
    ∀ (M : Nat), 0 < M →
      let boundaryPred : Option Int → Bool := fun o =>
        match o with | some z => decide (z == -(M : Int)) | none => false
      (shiftedBoxTrialDist M 0 0).mass Option.isSome = 2 * M ∧
      (shiftedBoxTrialDist M 0 1).mass Option.isSome = 2 * M - 1 ∧
      natAbsDiff ((shiftedBoxTrialDist M 0 0).mass boundaryPred)
                 ((shiftedBoxTrialDist M 0 1).mass boundaryPred) = 1 := by
  intro M hM boundaryPred
  have hacc0 : (shiftedBoxTrialDist M 0 0).mass Option.isSome = 2 * M := by
    have h := shifted_box_accept_mass_eq M 0 0 (Nat.zero_le M) (by simp)
    simpa using h
  have hacc1 : (shiftedBoxTrialDist M 0 1).mass Option.isSome = 2 * M - 1 := by
    unfold Dist.mass countFin count
    simp only [id_eq]
    have hcongr : qsum (2 * M) (fun u : Fin (2 * M) =>
        if (shiftedBoxTrialDist M 0 1 u).isSome then 1 else 0) =
        qsum (2 * M) (fun u : Fin (2 * M) =>
          if decide (0 ≤ u.val ∧ u.val < 0 + (2 * M - 1)) then 1 else 0) := by
      apply qsum_congr; intro u
      have hu := u.isLt
      simp only [shiftedBoxTrialDist]
      by_cases h : 0 ≤ u.val ∧ u.val < 0 + (2 * M - 1)
      · have hz : -(((M - 0 : Nat) : Int)) ≤ ((u.val : Int) - (M : Int)) + 1 ∧
                  ((u.val : Int) - (M : Int)) + 1 < ((M - 0 : Nat) : Int) := by omega
        simp only [inAcceptBox_eq_true M 0 _ hz, decide_eq_true h, ↓reduceIte, Option.isSome_some]
      · have hz : ¬ (-(((M - 0 : Nat) : Int)) ≤ ((u.val : Int) - (M : Int)) + 1 ∧
                     ((u.val : Int) - (M : Int)) + 1 < ((M - 0 : Nat) : Int)) := by omega
        simp only [inAcceptBox_eq_false M 0 _ hz, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, Option.isSome_none]
    rw [hcongr]
    exact qsum_interval_count (2 * M) 0 (2 * M - 1) (by omega)
  have hb0 : (shiftedBoxTrialDist M 0 0).mass boundaryPred = 1 := by
    unfold Dist.mass countFin count
    simp only [id_eq]
    have hcongr : qsum (2 * M) (fun u : Fin (2 * M) =>
        if boundaryPred (shiftedBoxTrialDist M 0 0 u) then 1 else 0) =
        qsum (2 * M) (fun u : Fin (2 * M) =>
          if decide (0 ≤ u.val ∧ u.val < 0 + 1) then 1 else 0) := by
      apply qsum_congr; intro u
      have hu := u.isLt
      have hyes : -(((M - 0 : Nat) : Int)) ≤ ((u.val : Int) - (M : Int)) + 0 ∧
                  ((u.val : Int) - (M : Int)) + 0 < ((M - 0 : Nat) : Int) := by omega
      simp only [boundaryPred, shiftedBoxTrialDist, inAcceptBox_eq_true M 0 _ hyes, ↓reduceIte]
      by_cases hu0 : u.val = 0
      · have h1 : (((u.val : Int) - (M : Int)) + 0 == -(M : Int)) = true := by
          rw [beq_iff_eq]; omega
        have h2 : 0 ≤ u.val ∧ u.val < 0 + 1 := by omega
        rw [h1, decide_eq_true h2]; rfl
      · have h1 : (((u.val : Int) - (M : Int)) + 0 == -(M : Int)) = false := by
          rw [beq_eq_false_iff_ne]; omega
        have h2 : ¬ (0 ≤ u.val ∧ u.val < 0 + 1) := by omega
        rw [h1, decide_eq_false h2]; rfl
    rw [hcongr]
    exact qsum_interval_count (2 * M) 0 1 (by omega)
  have hb1 : (shiftedBoxTrialDist M 0 1).mass boundaryPred = 0 := by
    unfold Dist.mass countFin count
    simp only [id_eq]
    apply qsum_zero_of_all_zero; intro u
    simp only [boundaryPred, shiftedBoxTrialDist]
    by_cases hyes : -(((M - 0 : Nat) : Int)) ≤ ((u.val : Int) - (M : Int)) + 1 ∧
                    ((u.val : Int) - (M : Int)) + 1 < ((M - 0 : Nat) : Int)
    · simp only [inAcceptBox_eq_true M 0 _ hyes, ↓reduceIte]
      have hne : (((u.val : Int) - (M : Int)) + 1 == -(M : Int)) = false := by
        rw [beq_eq_false_iff_ne]; omega
      rw [hne]; rfl
    · simp only [inAcceptBox_eq_false M 0 _ hyes, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hacc0, hacc1, ?_⟩
  rw [hb0, hb1]
  rfl

/-- Boolean subset-sum signed integer range gate soundness (`BoundedLinearActivation` &
`HadamardGatedPayload` in `co_outerlab71.rs`): if every bit `b_j` satisfies `b_j * (b_j - 1) = 0` over
`ℤ` and `w = ∑_{j < K} W_j * b_j - maxAbs` with `∑_{j < K} W_j = 2 * maxAbs`, then `|w| ≤ maxAbs`! -/
private theorem qsumInt_subset_bounds : ∀ (K : Nat) (W : Fin K → Nat) (b : Fin K → Int),
    (∀ j : Fin K, b j = 0 ∨ b j = 1) →
    0 ≤ qsumInt K (fun j => (W j : Int) * b j) ∧
    qsumInt K (fun j => (W j : Int) * b j) ≤ (qsum K W : Int)
  | 0, _, _, _ => ⟨by simp [qsumInt], by simp [qsumInt, qsum]⟩
  | k + 1, W, b, hb => by
    simp only [qsumInt, qsum]
    have ih := qsumInt_subset_bounds k (fun i => W i.castSucc) (fun i => b i.castSucc)
      (fun i => hb i.castSucc)
    rcases hb (Fin.last k) with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega

theorem signed_subset_range_gate_sound (K maxAbs : Nat)
    (W : Fin K → Nat) (b : Fin K → Int) (w : Int)
    (hBool : ∀ j : Fin K, b j * (b j - 1) = 0)
    (hWeights : qsum K W = 2 * maxAbs)
    (hRecon : w = qsumInt K (fun j => (W j : Int) * b j) - (maxAbs : Int)) :
    w.natAbs ≤ maxAbs := by
  have hb01 : ∀ j : Fin K, b j = 0 ∨ b j = 1 := by
    intro j
    have hj := hBool j
    by_cases h0 : b j = 0
    · exact Or.inl h0
    · by_cases h1 : b j = 1
      · exact Or.inr h1
      · exfalso
        have hpos_or_neg : b j < 0 ∨ 2 ≤ b j := by omega
        rcases hpos_or_neg with hlt | hge
        · have : 0 < b j * (b j - 1) := Int.mul_pos_of_neg_of_neg hlt (by omega)
          omega
        · have : 0 < b j * (b j - 1) := Int.mul_pos (by omega) (by omega)
          omega
  have ⟨hlo, hhi⟩ := qsumInt_subset_bounds K W b hb01
  omega

/-! ## 3. Sharp `#tooth` Cryptanalytic Falsifiers (Guardrails 2 & 4) -/

/-- Boolean witness validity + public linear constraint `w_0 + w_1 = 1` + Hamming weight `1`. -/
def validPrivateBitPair (w : List Int) : Bool :=
  match w with
  | [w0, w1] =>
    decide (w0 * (w0 - 1) = 0 ∧ w1 * (w1 - 1) = 0 ∧ w0 + w1 = 1 ∧ w0 * w0 + w1 * w1 = 1)
  | _ => false

/-- Unmasked integer linear projection `y = ⟨T_row, w⟩` (modelling `FastBool` `y = T · w`). -/
def unmaskedLinearProj : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | t :: ts, x :: xs => t * x + unmaskedLinearProj ts xs

/-- Unmasked `FastBool` transcript distribution over `n` coins (`y = ⟨T_row, w⟩` sent in the clear). -/
def unmaskedFastBoolTranscript (n : Nat) (tRow w : List Int) : Dist n Int :=
  Dist.const n (unmaskedLinearProj tRow w)

/-- **Guardrail 2 `#tooth` Falsifier (`tooth_unmasked_fastbool_projection_distinguishes_prob_one`).**
Two distinct valid binary witnesses `w⁰ = [1, 0]` and `w¹ = [0, 1]` satisfy the exact same public
linear constraint `w_0 + w_1 = 1` AND the exact same Hamming weight `∑ w_k^2 = 1`, yet a single
unmasked ternary projection row `T_row = [1, -1]` (`FastBool` on private bits) produces
distinguishing mass `n` vs `0` (`natAbsDiff = n` out of `n` coins = **probability `1`**)! -/
#tooth tooth_unmasked_fastbool_projection_distinguishes_prob_one :
    validPrivateBitPair [1, 0] = true ∧
    validPrivateBitPair [0, 1] = true ∧
    ∀ (n : Nat),
      let D : Int → Bool := fun y => decide (y == 1)
      natAbsDiff ((unmaskedFastBoolTranscript n [1, -1] [1, 0]).mass D)
                 ((unmaskedFastBoolTranscript n [1, -1] [0, 1]).mass D) = n := by
  refine ⟨by decide, by decide, ?_⟩
  intro n
  have hp0 : unmaskedLinearProj [1, -1] [1, 0] = 1 := rfl
  have hp1 : unmaskedLinearProj [1, -1] [0, 1] = -1 := rfl
  unfold unmaskedFastBoolTranscript Dist.const Dist.mass countFin count
  rw [hp0, hp1]
  simp only [show decide ((1 : Int) == 1) = true from rfl,
             show decide ((-1 : Int) == 1) = false from rfl,
             ↓reduceIte, Bool.false_eq_true, qsum_const, Nat.mul_one, Nat.mul_zero]
  unfold natAbsDiff
  omega

/-- Balanced base-`2^11` low digit `d ∈ (-1024, 1024]` matching `ring71::digit_pow2(cur, 11)`. -/
def balancedDigit11 (cur : Int) : Int × Int :=
  let rem := cur % 2048
  let d := if rem > 1024 then rem - 2048 else rem
  (d, (cur - d) / 2048)

/-- **Guardrail 4 `#tooth` Falsifier (`tooth_gadget_inv_nonlinear_sum_mismatch`).** -/
#tooth tooth_gadget_inv_nonlinear_sum_mismatch :
    let (d1, c1) := balancedDigit11 700
    let (d2, c2) := balancedDigit11 700
    let (dSum, cSum) := balancedDigit11 (700 + 700)
    (d1 + d2, c1 + c2) ≠ (dSum, cSum) ∧ (d1 + d2).natAbs > coOuterLabLimbInf := by
  decide

/-! ## 4. `ePrint 2025/1026` Pre-Opening Randomized Check `[lambda] * [R_batch] == 0` Soundness -/

/-- Exact cardinality `|Ext5| = p61^5 > 2^304` of the challenge extension field `Fp61^5`,
expressed directly as the 5-fold product so `finProdSplit`/`finProdJoin` need zero casts. -/
def ext5Card : Nat := (((p61 * p61) * p61) * p61) * p61

theorem ext5Card_eq_pow5 : ext5Card = p61 ^ 5 := rfl

theorem ext5Card_pos : 0 < ext5Card := by
  unfold ext5Card p61 Dsig.Piop.p61; decide

set_option exponentiation.threshold 512 in
theorem two_pow_304_le_ext5Card : 2 ^ 304 ≤ ext5Card := by
  unfold ext5Card p61 Dsig.Piop.p61; decide

/-- Minimal finite-field witness over `Fin Q` sufficient for Schwartz-Zippel linear batching and
one-time multiplicative masking on `Fin Q \ {zero}`. -/
structure FinFieldModel (Q : Nat) where
  hQ : 1 < Q
  zero : Fin Q
  add : Fin Q → Fin Q → Fin Q
  neg : Fin Q → Fin Q
  mul : Fin Q → Fin Q → Fin Q
  inv : Fin Q → Fin Q
  add_zero : ∀ a, add a zero = a
  mul_zero : ∀ a, mul a zero = zero
  mul_eq_zero_iff : ∀ a b, mul a b = zero ↔ a = zero ∨ b = zero
  linear_solve_unique : ∀ (s r x : Fin Q), r ≠ zero →
    (add s (mul x r) = zero ↔ x = mul (neg s) (inv r))
  nonzero_mul_bijective : ∀ (r : Fin Q), r ≠ zero →
    Function.Injective (fun x : Fin Q => mul x r)

/-- Decode a packed challenge index `ω : Fin (Q ^ L)` into `L` independent uniform field draws. -/
def decodeChallengeTuple (Q : Nat) : (L : Nat) → Fin (Q ^ L) → (Fin L → Fin Q)
  | 0, _, j => nomatch j
  | m + 1, w, j =>
    let p := finProdSplit (Fin.cast (Nat.pow_succ Q m) w)
    if h : j.val < m then
      decodeChallengeTuple Q m p.1 ⟨j.val, h⟩
    else
      p.2

/-- Linear batch residual `R_batch(ρ) = ∑_{j < L} ρ_j * R_j` over `FinFieldModel Q`. -/
def batchResidual {Q : Nat} (F : FinFieldModel Q) :
    (L : Nat) → (Fin L → Fin Q) → (Fin L → Fin Q) → Fin Q
  | 0, _, _ => F.zero
  | m + 1, rho, res =>
    F.add
      (batchResidual F m (fun i => rho i.castSucc) (fun i => res i.castSucc))
      (F.mul (rho (Fin.last m)) (res (Fin.last m)))

private theorem batchResidual_congr_rho {Q : Nat} (F : FinFieldModel Q) :
    ∀ (L : Nat) (r1 r2 res : Fin L → Fin Q),
      (∀ i, r1 i = r2 i) → batchResidual F L r1 res = batchResidual F L r2 res
  | 0, _, _, _, _ => rfl
  | m + 1, r1, r2, res, h => by
    simp only [batchResidual]
    rw [batchResidual_congr_rho F m _ _ _ (fun i => h i.castSucc), h (Fin.last m)]

private theorem qsum_eq_zero_of_all_zero : ∀ (k : Nat) (f : Fin k → Nat),
    (∀ i, f i = 0) → qsum k f = 0
  | 0, _, _ => rfl
  | k + 1, f, hf => by
    simp only [qsum]
    rw [qsum_eq_zero_of_all_zero k (fun i => f i.castSucc) (fun i => hf i.castSucc), hf (Fin.last k)]

private theorem count_fin_eq_target_le_one : ∀ (n : Nat) (target : Fin n),
    qsum n (fun x : Fin n => if decide (x = target) then 1 else 0) ≤ 1
  | 0, t => nomatch t
  | m + 1, t => by
    simp only [qsum]
    by_cases hlast : Fin.last m = t
    · have hzero : qsum m (fun i : Fin m => if decide (i.castSucc = t) then 1 else 0) = 0 := by
        apply qsum_eq_zero_of_all_zero
        intro i
        have hne : i.castSucc ≠ t := by
          intro hc; rw [← hlast] at hc
          have hv := congrArg Fin.val hc; dsimp [Fin.last] at hv; have := i.isLt; omega
        have hdf : decide (i.castSucc = t) = false := decide_eq_false hne
        rw [hdf]; rfl
      rw [hzero]
      have hdt : decide (Fin.last m = t) = true := decide_eq_true hlast
      rw [hdt]; decide
    · have hlt : t.val < m := by
        have := t.isLt
        by_cases h : t.val < m
        · exact h
        · exfalso; apply hlast; apply Fin.ext; dsimp [Fin.last]; omega
      let t₀ : Fin m := ⟨t.val, hlt⟩
      have heq : qsum m (fun i : Fin m => if decide (i.castSucc = t) then 1 else 0) =
          qsum m (fun i : Fin m => if decide (i = t₀) then 1 else 0) := by
        apply qsum_congr; intro i
        by_cases hi : i = t₀
        · have hcs : i.castSucc = t := by subst hi; exact Fin.ext rfl
          rw [decide_eq_true hi, decide_eq_true hcs]
        · have hne : i.castSucc ≠ t := by
            intro hc; apply hi
            have hv : i.castSucc.val = t.val := congrArg Fin.val hc
            exact Fin.ext hv
          rw [decide_eq_false hi, decide_eq_false hne]
      rw [heq, decide_eq_false hlast]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact count_fin_eq_target_le_one m t₀

/-- False-pass count of `[lambda] * [R_batch(ρ)] == 0` over all `Q^L` challenge tuples `ρ`. -/
def preOpenFalsePassCount {Q : Nat} (F : FinFieldModel Q) (L : Nat)
    (lam : Fin Q) (res : Fin L → Fin Q) : Nat :=
  countBadFin (Q ^ L) (fun w =>
    decide (F.mul lam (batchResidual F L (decodeChallengeTuple Q L w) res) = F.zero))

private theorem pre_open_false_pass_count_mul_le {Q : Nat} (F : FinFieldModel Q)
    (lam : Fin Q) (hLam : lam ≠ F.zero) :
    ∀ (L : Nat) (res : Fin L → Fin Q),
      (∃ j : Fin L, res j ≠ F.zero) →
      preOpenFalsePassCount F L lam res * Q ≤ Q ^ L
  | 0, _, ⟨j, _⟩ => nomatch j
  | m + 1, res, ⟨j, hj⟩ => by
    unfold preOpenFalsePassCount countBadFin countBad
    simp only [id_eq]
    have hpow : Q ^ (m + 1) = Q ^ m * Q := Nat.pow_succ Q m
    rw [qsum_cast hpow, qsum_mul_prod (Q ^ m) Q]
    have hcast_id : ∀ (u : Fin (Q ^ m)) (v : Fin Q),
        Fin.cast hpow (Fin.cast hpow.symm (finProdJoin u v)) = finProdJoin u v :=
      fun _ _ => Fin.ext rfl
    by_cases hlast : res (Fin.last m) ≠ F.zero
    · have hrow : qsum (Q ^ m) (fun u =>
          qsum Q (fun v =>
            if decide (F.mul lam (batchResidual F (m + 1)
              (decodeChallengeTuple Q (m + 1) (Fin.cast hpow.symm (finProdJoin u v))) res) = F.zero)
            then 1 else 0)) ≤ qsum (Q ^ m) (fun _ => 1) := by
        apply qsum_le_qsum; intro u
        let s := batchResidual F m (decodeChallengeTuple Q m u) (fun i => res i.castSucc)
        let target := F.mul (F.neg s) (F.inv (res (Fin.last m)))
        have hcongr : qsum Q (fun v =>
            if decide (F.mul lam (batchResidual F (m + 1)
              (decodeChallengeTuple Q (m + 1) (Fin.cast hpow.symm (finProdJoin u v))) res) = F.zero)
            then 1 else 0) =
            qsum Q (fun v => if decide (v = target) then 1 else 0) := by
          apply qsum_congr; intro v
          have hstep : batchResidual F (m + 1)
              (decodeChallengeTuple Q (m + 1) (Fin.cast hpow.symm (finProdJoin u v))) res =
              F.add s (F.mul v (res (Fin.last m))) := by
            simp only [batchResidual, decodeChallengeTuple, hcast_id, finProdSplit_join]
            have hinit : batchResidual F m
                (fun i : Fin m => if h : i.castSucc.val < m then decodeChallengeTuple Q m u ⟨i.castSucc.val, h⟩ else v)
                (fun i => res i.castSucc) = s := by
              apply batchResidual_congr_rho; intro i
              have hi_lt : i.castSucc.val < m := i.isLt
              simp only [hi_lt, ↓reduceDIte]
              rfl
            have hfin : ¬ ((Fin.last m).val < m) := by dsimp [Fin.last]; omega
            rw [hinit]
            simp only [hfin, ↓reduceDIte]
          rw [hstep]
          have hiff : (F.mul lam (F.add s (F.mul v (res (Fin.last m)))) = F.zero) ↔ (v = target) := by
            rw [F.mul_eq_zero_iff]
            constructor
            · rintro (hl | hr)
              · exact absurd hl hLam
              · exact (F.linear_solve_unique s (res (Fin.last m)) v hlast).mp hr
            · intro hv
              exact Or.inr ((F.linear_solve_unique s (res (Fin.last m)) v hlast).mpr hv)
          by_cases hv : v = target
          · have hm : F.mul lam (F.add s (F.mul v (res (Fin.last m)))) = F.zero := hiff.mpr hv
            rw [decide_eq_true hm, decide_eq_true hv]
          · have hm : F.mul lam (F.add s (F.mul v (res (Fin.last m)))) ≠ F.zero :=
              fun hc => hv (hiff.mp hc)
            rw [decide_eq_false hm, decide_eq_false hv]
        rw [hcongr]
        exact count_fin_eq_target_le_one Q target
      rw [qsum_const, Nat.mul_one] at hrow
      exact Nat.le_trans (Nat.mul_le_mul_right Q hrow) (Nat.le_of_eq hpow.symm)
    · have hres_last : res (Fin.last m) = F.zero := by
        by_cases h : res (Fin.last m) = F.zero
        · exact h
        · exact absurd h hlast
      have hj_lt : j.val < m := by
        have := j.isLt
        by_cases h : j.val < m
        · exact h
        · have heq : j = Fin.last m := by apply Fin.ext; dsimp [Fin.last]; omega
          rw [heq] at hj
          exact absurd hres_last hj
      let j₀ : Fin m := ⟨j.val, hj_lt⟩
      have hj₀ : res j₀.castSucc ≠ F.zero := by
        have hcs : j₀.castSucc = j := Fin.ext rfl
        rw [hcs]; exact hj
      have ih := pre_open_false_pass_count_mul_le F lam hLam m (fun i => res i.castSucc) ⟨j₀, hj₀⟩
      have hconst_v : qsum (Q ^ m) (fun u =>
          qsum Q (fun v =>
            if decide (F.mul lam (batchResidual F (m + 1)
              (decodeChallengeTuple Q (m + 1) (Fin.cast hpow.symm (finProdJoin u v))) res) = F.zero)
            then 1 else 0)) =
          preOpenFalsePassCount F m lam (fun i => res i.castSucc) * Q := by
        unfold preOpenFalsePassCount countBadFin countBad
        simp only [id_eq]
        rw [← qsum_mul_right]
        apply qsum_congr; intro u
        have hinner : qsum Q (fun v =>
            if decide (F.mul lam (batchResidual F (m + 1)
              (decodeChallengeTuple Q (m + 1) (Fin.cast hpow.symm (finProdJoin u v))) res) = F.zero)
            then 1 else 0) =
            qsum Q (fun _ =>
              if decide (F.mul lam (batchResidual F m (decodeChallengeTuple Q m u) (fun i => res i.castSucc)) = F.zero)
              then 1 else 0) := by
          apply qsum_congr; intro v
          have hstep : batchResidual F (m + 1)
              (decodeChallengeTuple Q (m + 1) (Fin.cast hpow.symm (finProdJoin u v))) res =
              batchResidual F m (decodeChallengeTuple Q m u) (fun i => res i.castSucc) := by
            simp only [batchResidual, decodeChallengeTuple, hcast_id, finProdSplit_join,
              hres_last, F.mul_zero, F.add_zero]
            apply batchResidual_congr_rho; intro i
            have hi_lt : i.castSucc.val < m := i.isLt
            simp only [hi_lt, ↓reduceDIte]
            rfl
          rw [hstep]
        rw [hinner, qsum_const, Nat.mul_comm]
      rw [hconst_v]
      exact Nat.le_trans (Nat.mul_le_mul_right Q ih) (Nat.le_of_eq hpow.symm)

/-- Exact false-pass probability fraction of `[lambda] * [R_batch] == 0`. -/
def preOpenFalsePassProb {Q : Nat} (F : FinFieldModel Q) (L : Nat)
    (lam : Fin Q) (res : Fin L → Fin Q) : Frac :=
  ⟨preOpenFalsePassCount F L lam res, Q ^ L,
   Nat.pow_pos (Nat.lt_trans Nat.zero_lt_one F.hQ)⟩

/-- **Guardrail 5 Theorem (`pre_open_randomized_check_soundness_le_inv_Q`, `ePrint 2025/1026`).** -/
theorem pre_open_randomized_check_soundness_le_inv_Q {Q : Nat} (F : FinFieldModel Q)
    (L : Nat) (lam : Fin Q) (hLam : lam ≠ F.zero)
    (res : Fin L → Fin Q) (hInvalid : ∃ j : Fin L, res j ≠ F.zero) :
    preOpenFalsePassProb F L lam res ≤ ⟨1, Q, Nat.lt_trans Nat.zero_lt_one F.hQ⟩ := by
  rw [Frac.le_def]
  dsimp [preOpenFalsePassProb]
  rw [Nat.one_mul]
  exact pre_open_false_pass_count_mul_le F lam hLam L res hInvalid

set_option exponentiation.threshold 512 in
/-- **Concrete `Ext5 = GF(p61^5)` Pre-Opening Soundness Bound (`≤ 1 / p61^5 ≤ 2^-304`).** -/
theorem pre_open_randomized_check_soundness_p61_pow5 (F : FinFieldModel ext5Card)
    (L : Nat) (lam : Fin ext5Card) (hLam : lam ≠ F.zero)
    (res : Fin L → Fin ext5Card) (hInvalid : ∃ j : Fin L, res j ≠ F.zero) :
    preOpenFalsePassProb F L lam res ≤ ⟨1, p61 ^ 5, ext5Card_pos⟩ ∧
      (⟨1, p61 ^ 5, ext5Card_pos⟩ : Frac) ≤ Frac.twoNeg 304 := by
  refine ⟨pre_open_randomized_check_soundness_le_inv_Q F L lam hLam res hInvalid, ?_⟩
  rw [Frac.le_twoNeg_iff]
  unfold p61 Dsig.Piop.p61; decide

/-- **Zero Invalid-Residual Magnitude Leakage (`pre_open_nonzero_lambda_zero_leakage_prhl`).** -/
theorem pre_open_nonzero_lambda_zero_leakage_prhl {Q : Nat} (F : FinFieldModel Q)
    (r₀ r₁ : Fin Q) (hr₀ : r₀ ≠ F.zero) (hr₁ : r₁ ≠ F.zero) :
    PrhlTriple Q (fun lam : Fin Q => F.mul lam r₀) (fun lam : Fin Q => F.mul lam r₁) Eq 0 := by
  have hinj₁ : Function.Injective (fun x : Fin Q => F.mul x r₁) :=
    F.nonzero_mul_bijective r₁ hr₁
  have hinj₀ : Function.Injective (fun x : Fin Q => F.mul x r₀) :=
    F.nonzero_mul_bijective r₀ hr₀
  let findPre : (y : Fin Q) → Fin Q := fun y =>
    match findFin? Q (fun x => decide (F.mul x r₁ = y)) with
    | some x => x
    | none => F.zero
  have hPreSpec : ∀ y : Fin Q, F.mul (findPre y) r₁ = y := by
    intro y
    obtain ⟨x₀, hx₀⟩ := fin_surjective_of_injective (fun x => F.mul x r₁) hinj₁ y
    dsimp [findPre]
    cases hfind : findFin? Q (fun x => decide (F.mul x r₁ = y)) with
    | some x =>
      exact of_decide_eq_true (findFin?_some hfind)
    | none =>
      have hall := findFin?_none hfind x₀
      simp [hx₀] at hall
  let π : Fin Q → Fin Q := fun lam => findPre (F.mul lam r₀)
  have hπ_inj : Function.Injective π := by
    intro a b hab
    have h1 : F.mul (π a) r₁ = F.mul (π b) r₁ := congrArg (fun z => F.mul z r₁) hab
    rw [hPreSpec (F.mul a r₀), hPreSpec (F.mul b r₀)] at h1
    exact hinj₀ h1
  exact prhl_bijection_zero_loss Q
    (fun lam => F.mul lam r₀)
    (fun lam => F.mul lam r₁)
    Eq π hπ_inj (fun lam => (hPreSpec (F.mul lam r₀)).symm)

/-- Constructive base-`p61` bijection `Fin ext5Card ≃ Dsig.Piop.Ext5` (zero casts), transporting
`LawfulField Dsig.Piop.Ext5` (`Dsig.Piop.Ext5Inv`) to an unconditional `FinFieldModel ext5Card`! -/
def finToExt5 (w : Fin ext5Card) : Dsig.Piop.Ext5 :=
  let s4 := finProdSplit w
  let s3 := finProdSplit s4.1
  let s2 := finProdSplit s3.1
  let s1 := finProdSplit s2.1
  ⟨⟨s1.1.val, s1.1.isLt⟩, ⟨s1.2.val, s1.2.isLt⟩, ⟨s2.2.val, s2.2.isLt⟩,
   ⟨s3.2.val, s3.2.isLt⟩, ⟨s4.2.val, s4.2.isLt⟩⟩

def ext5ToFin (e : Dsig.Piop.Ext5) : Fin ext5Card :=
  let j1 := finProdJoin ⟨e.c0.val, e.c0.isLt⟩ ⟨e.c1.val, e.c1.isLt⟩
  let j2 := finProdJoin j1 ⟨e.c2.val, e.c2.isLt⟩
  let j3 := finProdJoin j2 ⟨e.c3.val, e.c3.isLt⟩
  finProdJoin j3 ⟨e.c4.val, e.c4.isLt⟩

theorem finToExt5_ext5ToFin (e : Dsig.Piop.Ext5) : finToExt5 (ext5ToFin e) = e := by
  rcases e with ⟨⟨v0, h0⟩, ⟨v1, h1⟩, ⟨v2, h2⟩, ⟨v3, h3⟩, ⟨v4, h4⟩⟩
  simp [finToExt5, ext5ToFin, finProdSplit_join]

theorem ext5ToFin_finToExt5 (w : Fin ext5Card) : ext5ToFin (finToExt5 w) = w := by
  dsimp [finToExt5, ext5ToFin]
  simp only [finProdJoin_split]
  exact finProdJoin_split w

/-- Unconditional `FinFieldModel ext5Card` constructed directly from `LawfulField Dsig.Piop.Ext5`! -/
def ext5FinFieldModel : FinFieldModel ext5Card where
  hQ := by unfold ext5Card p61 Dsig.Piop.p61; decide
  zero := ext5ToFin CommRingOps.zero
  add a b := ext5ToFin (CommRingOps.add (finToExt5 a) (finToExt5 b))
  neg a := ext5ToFin (CommRingOps.neg (finToExt5 a))
  mul a b := ext5ToFin (CommRingOps.mul (finToExt5 a) (finToExt5 b))
  inv a := ext5ToFin (LawfulField.inv (finToExt5 a))
  add_zero a := by
    rw [finToExt5_ext5ToFin, LawfulCommRing.add_zero, ext5ToFin_finToExt5]
  mul_zero a := by
    rw [finToExt5_ext5ToFin, LawfulCommRing.mul_zero]
  mul_eq_zero_iff a b := by
    constructor
    · intro h
      have h1 := congrArg finToExt5 h
      simp only [finToExt5_ext5ToFin] at h1
      rcases LawfulIntegralDomain.mul_eq_zero _ _ h1 with ha | hb
      · left; rw [← ext5ToFin_finToExt5 a, ha]
      · right; rw [← ext5ToFin_finToExt5 b, hb]
    · rintro (rfl | rfl)
      · rw [finToExt5_ext5ToFin, LawfulCommRing.zero_mul]
      · rw [finToExt5_ext5ToFin, LawfulCommRing.mul_zero]
  linear_solve_unique s r x hr := by
    have hr' : finToExt5 r ≠ (CommRingOps.zero : Dsig.Piop.Ext5) := fun hc => by
      apply hr; rw [← ext5ToFin_finToExt5 r, hc]
    constructor
    · intro h
      have h1 := congrArg finToExt5 h
      simp only [finToExt5_ext5ToFin] at h1
      have h2 : CommRingOps.mul (finToExt5 x) (finToExt5 r) = CommRingOps.neg (finToExt5 s) := by
        have hadd := congrArg (CommRingOps.add (CommRingOps.neg (finToExt5 s))) h1
        rw [← LawfulCommRing.add_assoc, LawfulCommRing.add_left_neg, LawfulCommRing.zero_add,
            LawfulCommRing.add_zero] at hadd
        exact hadd
      have h3 := congrArg (fun z => CommRingOps.mul z (LawfulField.inv (finToExt5 r))) h2
      rw [LawfulCommRing.mul_assoc, LawfulField.mul_inv_cancel _ hr', LawfulCommRing.mul_one] at h3
      rw [← ext5ToFin_finToExt5 x, h3]
      simp only [finToExt5_ext5ToFin]
    · intro hx
      subst hx
      simp only [finToExt5_ext5ToFin]
      rw [LawfulCommRing.mul_assoc,
          LawfulCommRing.mul_comm (LawfulField.inv (finToExt5 r)) (finToExt5 r),
          LawfulField.mul_inv_cancel _ hr', LawfulCommRing.mul_one,
          LawfulCommRing.add_right_neg]
  nonzero_mul_bijective r hr := by
    have hr' : finToExt5 r ≠ (CommRingOps.zero : Dsig.Piop.Ext5) := fun hc => by
      apply hr; rw [← ext5ToFin_finToExt5 r, hc]
    intro a b hab
    have h1 := congrArg finToExt5 hab
    simp only [finToExt5_ext5ToFin] at h1
    have h2 := LawfulIntegralDomain.mul_right_cancel hr' h1
    rw [← ext5ToFin_finToExt5 a, ← ext5ToFin_finToExt5 b, h2]

/-- **Unconditional `Ext5 = GF(p61^5)` Pre-Opening Gate Soundness (`≤ 1 / p61^5 ≤ 2^-304`)!** -/
theorem ext5_pre_open_randomized_check_unconditional
    (L : Nat) (lam : Fin ext5Card) (hLam : lam ≠ ext5FinFieldModel.zero)
    (res : Fin L → Fin ext5Card) (hInvalid : ∃ j : Fin L, res j ≠ ext5FinFieldModel.zero) :
    preOpenFalsePassProb ext5FinFieldModel L lam res ≤ ⟨1, p61 ^ 5, ext5Card_pos⟩ ∧
      (⟨1, p61 ^ 5, ext5Card_pos⟩ : Frac) ≤ Frac.twoNeg 304 :=
  pre_open_randomized_check_soundness_p61_pow5 ext5FinFieldModel L lam hLam res hInvalid

/-! ## 5. Standard-Axiom Audit (`propext`, `Classical.choice`, `Quot.sound` ONLY) -/

#assert_std_axioms
  recompose4Limbs_natAbs_le
  telescopingShare_exact_sum
  telescopingShare_fits_coverage
  centeredModP61_of_natAbs_le_half
  no_mod_p61_wrap_of_bounded_shares
  homomorphic_ajtai_commit_sum
  homomorphic_blinded_ajtai_commit_sum
  smudging_drowning_prhl_triple
  smudging_drowning_distinguisher_bound
  smudging_drowning_40bit_frac_bound
  shifted_box_trial_prhl_zero_loss
  shifted_box_accept_mass_eq
  shifted_box_accept_prob_eq
  conditionedShiftedBoxDist_mass_eq_trial_some_mass
  shifted_box_conditioned_prhl_zero_loss
  tooth_untightened_box_leaks_shift
  signed_subset_range_gate_sound
  tooth_unmasked_fastbool_projection_distinguishes_prob_one
  tooth_gadget_inv_nonlinear_sum_mismatch
  pre_open_randomized_check_soundness_le_inv_Q
  pre_open_randomized_check_soundness_p61_pow5
  pre_open_nonzero_lambda_zero_leakage_prhl
  finToExt5_ext5ToFin
  ext5ToFin_finToExt5
  ext5_pre_open_randomized_check_unconditional

end Dsig.Crypto.CoOuterLab71
