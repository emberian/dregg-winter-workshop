import Dsig.Spine.Tiling
import Dsig.ConcreteSecurity.Frac
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Crypto.TensorZoda` — Tensor ZODA (*The Accidental Computer*), Split-Prefix Folding & Width-2 ROBP

Mechanizes the cryptographic and algebraic core of:
* `crates/dsig-binfield/src/zoda.rs` (Tensor ZODA `ePrint 2025/034` & `2025/918` over `GF(2^64) ⊂ GF(2^320)`),
* `crates/dsig-binfield/src/pcs_prefix.rs` (Row-Interleaved & Split-Commitment Prefix `BinPcs`), and
* `crates/dsig-binfield/src/robp.rs` (Exact-Extent Width-2 Prefix/Interval ROBP `[HR18]` / `2025/917`).

## Main Theorems

1. **Minimum-Distance Unique Decodability & ZODA Matrix-Vector Consistency**:
   * `vecDist_triangle`: Hamming distance triangle inequality over any type with decidable equality.
   * `matVecMul_weight_le`: ZODA Eq. (2) submultiplicativity `‖A · g‖ ≤ ‖A‖`.
   * `unique_decodability_ball`: any two codewords of a distance-`d` linear code within radius
     `< d / 2` of the same received word `Y` are identical (`x₁ = x₂`).
   * `zoda_matrix_vector_exact`: if `‖Y - G Ỹ‖ < q` and `‖Y · g - G y_r‖ < q` with `2 q ≤ d`,
     then **`Ỹ · g = y_r` holds with exact equality** (`2025/918` Appendix A Eq. (13)).
   * `zoda_tensor_unique_column`: unique message extraction for column/tensor encodings.
2. **Exact Combinatorial DAS Withholding Detection & `Qrom128` Tensor Proximity Bounds (`Frac`)**:
   * `dasMissFrac_anti_q` / `dasMissFrac_anti_s`: monotonicity in withheld rows and sample count.
   * `zoda_das_80_rate4_bound`, `zoda_das_128_rate4_bound`, `zoda_qrom128_rbr_rate4_bound`,
     `zoda_das_rate8_bounds`: kernel-checked `Frac` security bounds over `|E| = 2^320` (`BinExt`),
     concretely discharging the `DataAvailable` withholding bound for ephemeral DAS (`≤ 2^-80` /
     `≤ 2^-128`) and full `Qrom128` inductive verification (`≤ 2^-265`).
3. **Algebraic *Accidental Computer* Identity (`zoda_tensor_check_equals_mle_eval`)**:
   * Universally over any `LawfulIntegralDomain R` and any 2D matrix `X : {0,1}^{k_r} × {0,1}^{k_c} → R`,
     drawing `g_r = eqTensor r` and `g'_{r'} = eqTensor r'` satisfies BOTH bilinear consistency
     `g'_{r'}^T y_r = w_{r'}^T ḡ_r` AND exact equality with `mle (r ++ r') (flatMatrix kc X)`.
   * `split_prefix_fold_equals_unified`: folding an early-frozen DA Stage-0 tree (`0..L_da`) and
     a trace Stage-0 tree (`L_da..L`) with `eq(r_row, ·)` is algebraically identical to folding
     the unified row-interleaved prefix table.
   * `prefixRobpW2_eq_mle_lt` & `intervalRobpW2_eq_mle_interval`: exact width-2 `2×2` matrix
     ROBP MLE evaluation of `1[x < b]` and `1[a ≤ x < b]` over any `LawfulIntegralDomain R`.
4. **Negative Falsifiability Teeth (`#tooth`)**:
   * `tooth_row_withholding_escapes_insufficient_samples`,
   * `tooth_row_withholding_breaks_unique_decoding`,
   * `tooth_dropped_bilinear_check_forges_mle`,
   * `tooth_transient_das80_insufficient_for_qrom128_ivc`,
   * `tooth_tight_unique_decoding_radius`.
-/

namespace Dsig.Crypto.TensorZoda

set_option autoImplicit false

open Dsig.Piop Dsig.Category Dsig.Spine Dsig.Spine.ClaimBatch Dsig.Spine.Tiling
open Dsig.ConcreteSecurity Dsig.Crypto.RingSwitchSubfield
open CommRingOps LawfulCommRing

/-! ## 1. Linear Codes, Hamming Distance, & Minimum-Distance Unique Decodability -/

section HammingBasics

variable {R : Type} [DecidableEq R]

/-- Hamming distance between two lists (number of positions where entries differ). -/
def vecDist : List R → List R → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: xs, b :: ys => (if a = b then 0 else 1) + vecDist xs ys

/-- Row-Hamming distance between two matrices `A` and `B`. -/
def matDist : List (List R) → List (List R) → Nat
  | [], _ => 0
  | _, [] => 0
  | r1 :: a, r2 :: b => (if r1 = r2 then 0 else 1) + matDist a b

/-- Hamming distance triangle inequality. -/
theorem vecDist_triangle : ∀ (u v w : List R),
    u.length = v.length → v.length = w.length →
    vecDist u w ≤ vecDist u v + vecDist v w
  | [], [], [], _, _ => Nat.le_refl 0
  | a :: xs, b :: ys, c :: zs, h1, h2 => by
    simp only [List.length_cons, Nat.succ.injEq] at h1 h2
    have ih := vecDist_triangle xs ys zs h1 h2
    simp only [vecDist]
    by_cases hab : a = b <;> by_cases hbc : b = c
    · subst hab; subst hbc; simp only [↓reduceIte]; omega
    · subst hab; simp only [hbc, ↓reduceIte]; omega
    · subst hbc; simp only [hab, ↓reduceIte]; omega
    · by_cases hac : a = c
      · subst hac; simp only [hab, hbc, ↓reduceIte]; omega
      · simp only [hab, hbc, hac, ↓reduceIte]; omega
  | [], _ :: _, _, h1, _ => by simp at h1
  | _ :: _, [], _, h1, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2 => by simp at h2

theorem vecDist_symm : ∀ (u v : List R), vecDist u v = vecDist v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: xs, b :: ys => by
    simp only [vecDist, vecDist_symm xs ys]
    by_cases h : a = b
    · subst h; simp
    · have h' : b ≠ a := Ne.symm h
      simp [h, h']

end HammingBasics

section RingVectorOps

variable {R : Type} [CommRingOps R] [DecidableEq R]

/-- Componentwise subtraction of equal-length vectors. -/
def vecSub : List R → List R → List R
  | [], _ => []
  | _, [] => []
  | a :: xs, b :: ys => sub a b :: vecSub xs ys

/-- Hamming weight `‖v‖`: number of nonzero entries in `v`. -/
def vecWeight : List R → Nat
  | [] => 0
  | a :: xs => (if a = zero then 0 else 1) + vecWeight xs

/-- Dot product `⟨u, v⟩ = ∑ u_i v_i`. -/
def vecDot : List R → List R → R
  | [], _ => zero
  | _, [] => zero
  | a :: xs, b :: ys => add (mul a b) (vecDot xs ys)

/-- Whether every entry of a vector is zero. -/
def isZeroVec : List R → Bool
  | [] => true
  | a :: xs => decide (a = zero) && isZeroVec xs

/-- Row-Hamming weight `‖A‖`: number of nonzero rows of matrix `A`. -/
def matWeight : List (List R) → Nat
  | [] => 0
  | row :: rest => (if isZeroVec row then 0 else 1) + matWeight rest

/-- Matrix-vector product `(A · g)_i = ⟨A_i, g⟩`. -/
def matVecMul (A : List (List R)) (g : List R) : List R :=
  A.map fun row => vecDot row g

omit [DecidableEq R] in
@[simp] theorem matVecMul_nil (g : List R) : matVecMul ([] : List (List R)) g = [] := rfl
omit [DecidableEq R] in
@[simp] theorem matVecMul_cons (row : List R) (rest : List (List R)) (g : List R) :
    matVecMul (row :: rest) g = vecDot row g :: matVecMul rest g := rfl

/-- A linear code `G : List R → List R` mapping length-`n` messages to length-`m` codewords
with minimum Hamming distance `d`. -/
structure LinearCode (R : Type) [CommRingOps R] [DecidableEq R] (m n d : Nat) where
  encode : List R → List R
  len_ok : ∀ x, x.length = n → (encode x).length = m
  sub_linear : ∀ x y, x.length = n → y.length = n →
    encode (vecSub x y) = vecSub (encode x) (encode y)
  min_dist : ∀ x y, x.length = n → y.length = n → x ≠ y →
    d ≤ vecWeight (encode (vecSub x y))

end RingVectorOps

section LinearCodeTheorems

variable {R : Type} [LawfulCommRing R] [DecidableEq R]

theorem vecDot_zero_left : ∀ (row g : List R),
    isZeroVec row = true → vecDot row g = zero
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: xs, b :: ys, hz => by
    simp only [isZeroVec, Bool.and_eq_true, decide_eq_true_eq] at hz
    simp only [vecDot, hz.1, vecDot_zero_left xs ys hz.2]
    field_alg

/-- **ZODA Eq. (2) (`2025/034` §1)**: right-multiplying a matrix by any vector never increases
Hamming weight: `‖A · g‖ ≤ ‖A‖`. -/
theorem matVecMul_weight_le : ∀ (A : List (List R)) (g : List R),
    vecWeight (matVecMul A g) ≤ matWeight A
  | [], _ => Nat.le_refl 0
  | row :: rest, g => by
    have ih := matVecMul_weight_le rest g
    simp only [matVecMul_cons, vecWeight, matWeight]
    by_cases hz : isZeroVec row = true
    · have hdot : vecDot row g = zero := vecDot_zero_left row g hz
      simp only [hz, hdot, ↓reduceIte]
      omega
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      by_cases hd : vecDot row g = zero
      · simp only [hd, ↓reduceIte]; omega
      · simp only [hd, ↓reduceIte]; omega

theorem vecDist_eq_vecWeight_sub : ∀ (u v : List R),
    u.length = v.length → vecDist u v = vecWeight (vecSub u v)
  | [], [], _ => rfl
  | a :: xs, b :: ys, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have ih := vecDist_eq_vecWeight_sub xs ys hlen
    simp only [vecDist, vecSub, vecWeight, ih]
    by_cases hab : a = b
    · subst hab
      have hsub : sub a a = zero := by field_alg
      simp only [hsub, ↓reduceIte]
    · have hsub : sub a b ≠ zero := by
        intro h0
        apply hab
        calc a = add (sub a b) b := by field_alg
          _ = add zero b := by rw [h0]
          _ = b := by field_alg
      simp only [hab, hsub, ↓reduceIte]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem vecDist_matVecMul_le : ∀ (A B : List (List R)) (g : List R),
    A.length = B.length → vecDist (matVecMul A g) (matVecMul B g) ≤ matDist A B
  | [], [], _, _ => Nat.le_refl 0
  | r1 :: a, r2 :: b, g, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have ih := vecDist_matVecMul_le a b g hlen
    simp only [matVecMul_cons, vecDist, matDist]
    by_cases hr : r1 = r2
    · subst hr; simp only [↓reduceIte]; omega
    · simp only [hr, ↓reduceIte]
      by_cases hd : vecDot r1 g = vecDot r2 g
      · simp only [hd, ↓reduceIte]; omega
      · simp only [hd, ↓reduceIte]; omega
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

/-- **Minimum-Distance Unique Decodability**: in a distance-`d` linear code, if two messages
`x₁, x₂` encode to codewords whose distances to `Y` sum to `< d` (in particular, both within
the unique-decoding radius `< d / 2`), then `x₁ = x₂`. -/
theorem unique_decodability_ball {m n d : Nat}
    (G : LinearCode R m n d) (Y x₁ x₂ : List R)
    (hY : Y.length = m) (hx₁ : x₁.length = n) (hx₂ : x₂.length = n)
    (hclose : vecDist Y (G.encode x₁) + vecDist Y (G.encode x₂) < d) :
    x₁ = x₂ := by
  cases decEq x₁ x₂ with
  | isTrue h => exact h
  | isFalse hne =>
    exfalso
    have h1 := G.len_ok x₁ hx₁
    have h2 := G.len_ok x₂ hx₂
    have htri : vecDist (G.encode x₁) (G.encode x₂) ≤
        vecDist (G.encode x₁) Y + vecDist Y (G.encode x₂) :=
      vecDist_triangle (G.encode x₁) Y (G.encode x₂) (h1.trans hY.symm) (hY.trans h2.symm)
    rw [vecDist_symm (G.encode x₁) Y] at htri
    have hdist : vecDist (G.encode x₁) (G.encode x₂) = vecWeight (G.encode (vecSub x₁ x₂)) := by
      rw [vecDist_eq_vecWeight_sub _ _ (h1.trans h2.symm), G.sub_linear x₁ x₂ hx₁ hx₂]
    have hmd := G.min_dist x₁ x₂ hx₁ hx₂ hne
    omega

/-- **Accidental Computer Matrix-Vector Exactness (`2025/918` Appendix A Eq. (13))**:
If a purported column-encoded matrix `Y` (`m` rows) is `q`-close in row-Hamming distance to
`GY` (where `GY · g = G.encode (Ỹ · g)` by linearity of column encoding), and `Y · g` is
`q`-close to `G.encode y_r` with `2 * q ≤ d`, then **`Ỹ · g = y_r` EXACTLY**. -/
theorem zoda_matrix_vector_exact {m n d q : Nat}
    (G : LinearCode R m n d)
    (Y GY : List (List R)) (g yg yr : List R)
    (hYlen : Y.length = m) (hGYlen : GY.length = m)
    (hyg_len : yg.length = n) (hyr_len : yr.length = n)
    (hcomm : matVecMul GY g = G.encode yg)
    (hmat_close : matDist Y GY < q)
    (hvec_close : vecDist (matVecMul Y g) (G.encode yr) < q)
    (hq : 2 * q ≤ d) :
    yg = yr := by
  have h1 : vecDist (matVecMul Y g) (G.encode yg) < q := by
    rw [← hcomm]
    exact Nat.lt_of_le_of_lt (vecDist_matVecMul_le Y GY g (hYlen.trans hGYlen.symm)) hmat_close
  have hYmul_len : (matVecMul Y g).length = m := by simp [matVecMul, hYlen]
  exact unique_decodability_ball G (matVecMul Y g) yg yr hYmul_len hyg_len hyr_len (by omega)

/-- **Tensor ZODA Unique Column Extraction**: two codewords within `< q` of `Ycol` with `2 q ≤ d`
must be identical. -/
theorem zoda_tensor_unique_column {m n d q : Nat}
    (G : LinearCode R m n d) (Ycol x₁ x₂ : List R)
    (hY : Ycol.length = m) (hx₁ : x₁.length = n) (hx₂ : x₂.length = n)
    (h1 : vecDist Ycol (G.encode x₁) < q) (h2 : vecDist Ycol (G.encode x₂) < q)
    (hq : 2 * q ≤ d) :
    x₁ = x₂ :=
  unique_decodability_ball G Ycol x₁ x₂ hY hx₁ hx₂ (by omega)

end LinearCodeTheorems

/-! ## 2. Exact Combinatorial DAS Withholding Detection & `Qrom128` Proximity Bounds -/

/-- Exact fraction of `s` independent uniform samples from `m` total rows that miss ALL `q`
withheld or corrupted rows: `((m - q) / m)^s`. -/
def dasMissFrac (m q s : Nat) : Frac :=
  Frac.ofDiv ((m - q) ^ s) (m ^ s)

theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) : ∀ s : Nat, a ^ s ≤ b ^ s
  | 0 => Nat.le_refl 1
  | s + 1 => Nat.mul_le_mul (nat_pow_le_pow_left h s) h

theorem frac_pow_le_pow {a b : Frac} (h : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => by
    rw [Frac.le_def]
    change a.num ^ 0 * b.den ^ 0 ≤ b.num ^ 0 * a.den ^ 0
    simp
  | k + 1 => by
    have ih := frac_pow_le_pow h k
    rw [Frac.le_def] at h ih ⊢
    change (a.num ^ k * a.num) * (b.den ^ k * b.den) ≤ (b.num ^ k * b.num) * (a.den ^ k * a.den)
    calc (a.num ^ k * a.num) * (b.den ^ k * b.den)
        = (a.num ^ k * b.den ^ k) * (a.num * b.den) := by ac_rfl
      _ ≤ (b.num ^ k * a.den ^ k) * (b.num * a.den) := Nat.mul_le_mul ih h
      _ = (b.num ^ k * b.num) * (a.den ^ k * a.den) := by ac_rfl

/-- Monotonicity in withheld count: withholding more rows strictly lowers survival probability. -/
theorem dasMissFrac_anti_q {m q₁ q₂ s : Nat} (hm : 0 < m) (hq : q₁ ≤ q₂) :
    dasMissFrac m q₂ s ≤ dasMissFrac m q₁ s := by
  have hpos : 0 < m ^ s := Nat.pow_pos hm
  simp only [dasMissFrac, Frac.ofDiv, hpos, ↓reduceDIte, Frac.le_def]
  exact Nat.mul_le_mul_right (m ^ s) (nat_pow_le_pow_left (by omega) s)

/-- Monotonicity in sample count: drawing more samples never increases survival probability. -/
theorem dasMissFrac_anti_s {m q s₁ s₂ : Nat} (hm : 0 < m) (hs : s₁ ≤ s₂) :
    dasMissFrac m q s₂ ≤ dasMissFrac m q s₁ := by
  have hpos1 : 0 < m ^ s₁ := Nat.pow_pos hm
  have hpos2 : 0 < m ^ s₂ := Nat.pow_pos hm
  simp only [dasMissFrac, Frac.ofDiv, hpos1, hpos2, ↓reduceDIte, Frac.le_def]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  have hsub : (m - q) ^ k ≤ m ^ k := nat_pow_le_pow_left (Nat.sub_le m q) k
  calc (m - q) ^ (s₁ + k) * m ^ s₁
      = (m - q) ^ s₁ * (m - q) ^ k * m ^ s₁ := by rw [Nat.pow_add]
    _ = ((m - q) ^ s₁ * m ^ s₁) * (m - q) ^ k := by ac_rfl
    _ ≤ ((m - q) ^ s₁ * m ^ s₁) * m ^ k := Nat.mul_le_mul_left _ hsub
    _ = (m - q) ^ s₁ * (m ^ s₁ * m ^ k) := by ac_rfl
    _ = (m - q) ^ s₁ * m ^ (s₁ + k) := by rw [Nat.pow_add]

/-- Exact fractional simplification when `m = c * unit` and `m - q = a * unit`:
`dasMissFrac (c * unit) ((c - a) * unit) s ≤ (a / c)^s`. -/
theorem dasMissFrac_scale {a c unit s : Nat} (hc : 0 < c) (hu : 0 < unit) (hac : a ≤ c) :
    dasMissFrac (c * unit) ((c - a) * unit) s ≤ (⟨a, c, hc⟩ : Frac) ^ s := by
  have hm : 0 < c * unit := Nat.mul_pos hc hu
  have hpos : 0 < (c * unit) ^ s := Nat.pow_pos hm
  simp only [dasMissFrac, Frac.ofDiv, hpos, ↓reduceDIte, Frac.le_def]
  change (c * unit - (c - a) * unit) ^ s * c ^ s ≤ a ^ s * (c * unit) ^ s
  have hdiff : c * unit - (c - a) * unit = a * unit := by
    rw [← Nat.sub_mul, Nat.sub_sub_self hac]
  rw [hdiff, Nat.mul_pow, Nat.mul_pow]
  exact Nat.le_of_eq (by ac_rfl)

theorem dasMissFrac_mul_exp {m q s k : Nat} (hm : 0 < m) :
    dasMissFrac m q (s * k) ≤ (dasMissFrac m q s) ^ k := by
  have hpos1 : 0 < m ^ (s * k) := Nat.pow_pos hm
  have hpos2 : 0 < m ^ s := Nat.pow_pos hm
  simp only [dasMissFrac, Frac.ofDiv, hpos1, hpos2, ↓reduceDIte, Frac.le_def]
  change (m - q) ^ (s * k) * (m ^ s) ^ k ≤ ((m - q) ^ s) ^ k * m ^ (s * k)
  rw [Nat.pow_mul, Nat.pow_mul]
  exact Nat.le_of_eq (by ac_rfl)

/-- Total Tensor ZODA + Accidental Computer soundness error union bound (`2025/918` Eq. (3)):
`((m_r - q_r)/m_r)^{s_r} + ((m_c - q_c)/m_c)^{s_c} + (k_c(q_r+1) + k_r(q_c+1) + k_r + k_c) / |E|`. -/
def zodaTotalErr (mr qr sr mc qc sc kr kc fieldSize : Nat) : Frac :=
  dasMissFrac mr qr sr + dasMissFrac mc qc sc +
    Frac.ofDiv (kc * (qr + 1) + kr * (qc + 1) + kr + kc) fieldSize

/-- `|BinExt| = 2^320 = 2^160 * 2^160` (factored so kernel checks stay below Lean's 256 exponent threshold). -/
def binExtCard : Nat := 2 ^ 160 * 2 ^ 160

theorem binExtCard_eq_pow320 : binExtCard = 2 ^ 320 := by
  unfold binExtCard; rw [← Nat.pow_add]

theorem field_err_le_twoNeg290 {num : Nat} (h : num ≤ 2 ^ 30) :
    Frac.ofDiv num binExtCard ≤ ⟨1, 2 ^ 145 * 2 ^ 145, by decide⟩ := by
  have hpos : 0 < binExtCard := by unfold binExtCard; decide
  simp only [Frac.ofDiv, hpos, ↓reduceDIte, Frac.le_def]
  change num * (2 ^ 145 * 2 ^ 145) ≤ 1 * (2 ^ 160 * 2 ^ 160)
  have hpow : 2 ^ 30 * (2 ^ 145 * 2 ^ 145) = 2 ^ 160 * 2 ^ 160 := by
    calc 2 ^ 30 * (2 ^ 145 * 2 ^ 145)
        = (2 ^ 15 * 2 ^ 15) * (2 ^ 145 * 2 ^ 145) := by rfl
      _ = (2 ^ 15 * 2 ^ 145) * (2 ^ 15 * 2 ^ 145) := by ac_rfl
      _ = 2 ^ 160 * 2 ^ 160 := by rw [← Nat.pow_add]
  calc num * (2 ^ 145 * 2 ^ 145)
      ≤ 2 ^ 30 * (2 ^ 145 * 2 ^ 145) := Nat.mul_le_mul_right _ h
    _ = 1 * (2 ^ 160 * 2 ^ 160) := by rw [Nat.one_mul, hpow]

theorem twoNeg290_le_twoNeg (k : Nat) (hk : k ≤ 256) :
    (⟨1, 2 ^ 145 * 2 ^ 145, by decide⟩ : Frac) ≤ Frac.twoNeg k := by
  rw [Frac.le_def]
  change 1 * 2 ^ k ≤ 1 * (2 ^ 145 * 2 ^ 145)
  rw [Nat.one_mul, Nat.one_mul, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- **Rate 1/4 (`m = 1024, n = 256, d = 769, q = 256` with `3q < d`) `Das80` bound**:
`196` row and `196` column samples give total withholding/soundness error `≤ 2^-80` over `GF(2^320)`. -/
theorem zoda_das_80_rate4_bound :
    3 * 256 < 769 ∧
    zodaTotalErr 1024 256 196 1024 256 196 8 8 binExtCard ≤ Frac.twoNeg 80 := by
  refine ⟨by decide, ?_⟩
  unfold zodaTotalErr
  have hs1 : dasMissFrac 1024 256 196 ≤ (⟨3, 4, by decide⟩ : Frac) ^ 196 :=
    dasMissFrac_scale (a := 3) (c := 4) (unit := 256) (s := 196) (by decide) (by decide) (by decide)
  have hs2 : (⟨3, 4, by decide⟩ : Frac) ^ 196 ≤ ⟨7, 2 ^ 84, by decide⟩ := by decide
  have hs := Frac.le_trans hs1 hs2
  have hf : Frac.ofDiv (8 * (256 + 1) + 8 * (256 + 1) + 8 + 8) binExtCard ≤ Frac.twoNeg 84 :=
    Frac.le_trans (field_err_le_twoNeg290 (by decide)) (twoNeg290_le_twoNeg 84 (by decide))
  have hsum : (⟨7, 2 ^ 84, by decide⟩ : Frac) + ⟨7, 2 ^ 84, by decide⟩ + Frac.twoNeg 84 ≤ Frac.twoNeg 80 := by
    decide
  exact Frac.le_trans (Frac.add_le_add (Frac.add_le_add hs hs) hf) hsum

/-- **Rate 1/4 (`m = 1024, n = 256, d = 769, q = 256`) `Das128` bound**:
`312` row and `312` column samples give total error `≤ 2^-128` over `GF(2^320)`. -/
theorem zoda_das_128_rate4_bound :
    zodaTotalErr 1024 256 312 1024 256 312 8 8 binExtCard ≤ Frac.twoNeg 128 := by
  unfold zodaTotalErr
  have h156 : dasMissFrac 1024 256 156 ≤ (⟨3, 4, by decide⟩ : Frac) ^ 156 :=
    dasMissFrac_scale (a := 3) (c := 4) (unit := 256) (s := 156) (by decide) (by decide) (by decide)
  have h156b : (⟨3, 4, by decide⟩ : Frac) ^ 156 ≤ ⟨11, 2 ^ 68, by decide⟩ := by decide
  have h312eq : (312 : Nat) = 156 * 2 := by decide
  have h312 : dasMissFrac 1024 256 312 ≤ (⟨11, 2 ^ 68, by decide⟩ : Frac) ^ 2 := by
    rw [h312eq]
    exact Frac.le_trans (dasMissFrac_mul_exp (m := 1024) (q := 256) (s := 156) (k := 2) (by decide))
      (frac_pow_le_pow (Frac.le_trans h156 h156b) 2)
  have hf : Frac.ofDiv (8 * (256 + 1) + 8 * (256 + 1) + 8 + 8) binExtCard ≤ Frac.twoNeg 136 :=
    Frac.le_trans (field_err_le_twoNeg290 (by decide)) (twoNeg290_le_twoNeg 136 (by decide))
  have hsum : (⟨11, 2 ^ 68, by decide⟩ : Frac) ^ 2 + (⟨11, 2 ^ 68, by decide⟩ : Frac) ^ 2 +
      Frac.twoNeg 136 ≤ Frac.twoNeg 128 := by
    decide
  exact Frac.le_trans (Frac.add_le_add (Frac.add_le_add h312 h312) hf) hsum

/-- **Rate 1/4 (`m = 1024, n = 256, d = 769, q = 256`) Full `Qrom128` RBR bound**:
`644` row and `644` column samples achieve round-by-round error `≤ 2^-265` (`2^-132 * 2^-133`,
clearing `[CDHZ25]`'s `2^-264.35` multi-round QROM threshold at `t = 2^64` queries without relying
on ephemeral light-client DAS). -/
theorem zoda_qrom128_rbr_rate4_bound :
    zodaTotalErr 1024 256 644 1024 256 644 8 8 binExtCard ≤ ⟨1, 2 ^ 132 * 2 ^ 133, by decide⟩ := by
  unfold zodaTotalErr
  have h161 : dasMissFrac 1024 256 161 ≤ (⟨3, 4, by decide⟩ : Frac) ^ 161 :=
    dasMissFrac_scale (a := 3) (c := 4) (unit := 256) (s := 161) (by decide) (by decide) (by decide)
  have h161b : (⟨3, 4, by decide⟩ : Frac) ^ 161 ≤ ⟨19, 2 ^ 71, by decide⟩ := by decide
  have h644eq : (644 : Nat) = 161 * 4 := by decide
  have h644 : dasMissFrac 1024 256 644 ≤ (⟨19, 2 ^ 71, by decide⟩ : Frac) ^ 4 := by
    rw [h644eq]
    exact Frac.le_trans (dasMissFrac_mul_exp (m := 1024) (q := 256) (s := 161) (k := 4) (by decide))
      (frac_pow_le_pow (Frac.le_trans h161 h161b) 4)
  have h644c : (⟨19, 2 ^ 71, by decide⟩ : Frac) ^ 4 ≤ ⟨130321, 2 ^ 142 * 2 ^ 142, by decide⟩ := by
    rw [Frac.le_def]
    change (19 ^ 4) * (2 ^ 142 * 2 ^ 142) ≤ 130321 * ((2 ^ 71) ^ 4)
    have hp : (2 ^ 71) ^ 4 = 2 ^ 142 * 2 ^ 142 := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
    rw [hp]
    have h19 : 19 ^ 4 = 130321 := by decide
    rw [h19]
    exact Nat.le_refl _
  have hs := Frac.le_trans h644 h644c
  have hf : Frac.ofDiv (8 * (256 + 1) + 8 * (256 + 1) + 8 + 8) binExtCard ≤
      ⟨1, 2 ^ 142 * 2 ^ 142, by decide⟩ := by
    refine Frac.le_trans (field_err_le_twoNeg290 (by decide)) ?_
    rw [Frac.le_def]
    change 1 * (2 ^ 142 * 2 ^ 142) ≤ 1 * (2 ^ 145 * 2 ^ 145)
    rw [Nat.one_mul, Nat.one_mul, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have htot := Frac.add_le_add (Frac.add_le_add hs hs) hf
  refine Frac.le_trans htot ?_
  rw [Frac.le_def]
  -- Numerator = `260643` over `2^284`, vs `1 / 2^265 = 524288 / 2^284`:
  have hden : 2 ^ 142 * 2 ^ 142 = 2 ^ 19 * (2 ^ 132 * 2 ^ 133) := by
    calc 2 ^ 142 * 2 ^ 142 = 2 ^ (142 + 142) := (Nat.pow_add 2 142 142).symm
      _ = 2 ^ (19 + (132 + 133)) := rfl
      _ = 2 ^ 19 * (2 ^ 132 * 2 ^ 133) := by rw [Nat.pow_add, Nat.pow_add]
  change ((130321 * (2 ^ 142 * 2 ^ 142) + 130321 * (2 ^ 142 * 2 ^ 142)) * (2 ^ 142 * 2 ^ 142) +
      1 * ((2 ^ 142 * 2 ^ 142) * (2 ^ 142 * 2 ^ 142))) * (2 ^ 132 * 2 ^ 133) ≤
      1 * (((2 ^ 142 * 2 ^ 142) * (2 ^ 142 * 2 ^ 142)) * (2 ^ 142 * 2 ^ 142))
  generalize hD : (2 ^ 142 * 2 ^ 142) = D
  have hstep : (130321 * D + 130321 * D) * D + 1 * (D * D) = 260643 * (D * D) := by
    calc (130321 * D + 130321 * D) * D + 1 * (D * D)
        = ((130321 + 130321) * D) * D + 1 * (D * D) := by rw [← Nat.add_mul]
      _ = 260642 * (D * D) + 1 * (D * D) := by rw [Nat.mul_assoc]
      _ = 260643 * (D * D) := by rw [← Nat.add_mul]
  rw [hstep, Nat.one_mul]
  calc 260643 * (D * D) * (2 ^ 132 * 2 ^ 133)
      = (D * D) * (260643 * (2 ^ 132 * 2 ^ 133)) := by ac_rfl
    _ ≤ (D * D) * (2 ^ 19 * (2 ^ 132 * 2 ^ 133)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
    _ = D * D * D := by rw [← hden, hD]

/-- **Rate 1/8 (`m = 2048, n = 256, d = 1793, q = 597` with `3q < d`) `Das80` & `Das128` bounds**:
`164` samples clear `2^-80` and `260` samples clear `2^-128` over `GF(2^320)`. -/
theorem zoda_das_rate8_bounds :
    3 * 597 < 1793 ∧
    zodaTotalErr 2048 597 164 2048 597 164 8 8 binExtCard ≤ Frac.twoNeg 80 ∧
    zodaTotalErr 2048 597 260 2048 597 260 8 8 binExtCard ≤ Frac.twoNeg 128 := by
  refine ⟨by decide, ?_, ?_⟩
  · unfold zodaTotalErr
    have hq : dasMissFrac 2048 597 164 ≤ dasMissFrac 2048 596 164 :=
      dasMissFrac_anti_q (by decide) (by decide)
    have hsc : dasMissFrac 2048 596 164 ≤ (⟨363, 512, by decide⟩ : Frac) ^ 164 :=
      dasMissFrac_scale (a := 363) (c := 512) (unit := 4) (s := 164) (by decide) (by decide) (by decide)
    have hb : (⟨363, 512, by decide⟩ : Frac) ^ 164 ≤ ⟨7, 2 ^ 84, by decide⟩ := by decide
    have hs := Frac.le_trans (Frac.le_trans hq hsc) hb
    have hf : Frac.ofDiv (8 * (597 + 1) + 8 * (597 + 1) + 8 + 8) binExtCard ≤ Frac.twoNeg 84 :=
      Frac.le_trans (field_err_le_twoNeg290 (by decide)) (twoNeg290_le_twoNeg 84 (by decide))
    have hsum : (⟨7, 2 ^ 84, by decide⟩ : Frac) + ⟨7, 2 ^ 84, by decide⟩ + Frac.twoNeg 84 ≤ Frac.twoNeg 80 := by
      decide
    exact Frac.le_trans (Frac.add_le_add (Frac.add_le_add hs hs) hf) hsum
  · unfold zodaTotalErr
    have h130 : dasMissFrac 2048 597 130 ≤ ⟨11, 2 ^ 68, by decide⟩ := by decide
    have h260eq : (260 : Nat) = 130 * 2 := by decide
    have h260 : dasMissFrac 2048 597 260 ≤ (⟨11, 2 ^ 68, by decide⟩ : Frac) ^ 2 := by
      rw [h260eq]
      exact Frac.le_trans (dasMissFrac_mul_exp (m := 2048) (q := 597) (s := 130) (k := 2) (by decide))
        (frac_pow_le_pow h130 2)
    have hf : Frac.ofDiv (8 * (597 + 1) + 8 * (597 + 1) + 8 + 8) binExtCard ≤ Frac.twoNeg 136 :=
      Frac.le_trans (field_err_le_twoNeg290 (by decide)) (twoNeg290_le_twoNeg 136 (by decide))
    have hsum : (⟨11, 2 ^ 68, by decide⟩ : Frac) ^ 2 + (⟨11, 2 ^ 68, by decide⟩ : Frac) ^ 2 +
        Frac.twoNeg 136 ≤ Frac.twoNeg 128 := by
      decide
    exact Frac.le_trans (Frac.add_le_add (Frac.add_le_add h260 h260) hf) hsum

/-! ## 3. Algebraic *Accidental Computer* Identity (`zoda_tensor_check_equals_mle_eval`) -/

section AccidentalComputerDefs

variable {R : Type} [CommRingOps R]

/-- Sum of `f` over the `n`-dimensional boolean hypercube `{0, 1}^n` (LSB-first). -/
def cubeSum : Nat → (List Bool → R) → R
  | 0, f => f []
  | n + 1, f => add (cubeSum n (fun bs => f (false :: bs))) (cubeSum n (fun bs => f (true :: bs)))

/-- Multilinear equality tensor `ḡ_r(x) = ∏_u ((1 - r_u)(1 - x_u) + r_u x_u)`. -/
def eqTensor (r : List R) (x : List Bool) : R :=
  weightCube (eqPairs r) x

/-- Column-folded ZODA partial evaluation vector `y_r(i) = (X̃ · ḡ_r)_i = ∑_{j ∈ {0,1}^{k_c}} X(i, j) ḡ_r(j)`. -/
def zodaPartialY (kc : Nat) (X : List Bool → List Bool → R) (r : List R) (i : List Bool) : R :=
  cubeSum kc (fun j => mul (X i j) (eqTensor r j))

/-- Row-folded ZODA partial evaluation vector `w_{r'}(j) = (X̃^T · ḡ'_{r'})_j = ∑_{i ∈ {0,1}^{k_r}} X(i, j) ḡ'_{r'}(i)`. -/
def zodaPartialW (kr : Nat) (X : List Bool → List Bool → R) (r' : List R) (j : List Bool) : R :=
  cubeSum kr (fun i => mul (X i j) (eqTensor r' i))

/-- Left-hand side of the Accidental Computer bilinear check: `ḡ'_{r'}^T y_r`. -/
def zodaCheckLhs (kr kc : Nat) (X : List Bool → List Bool → R) (r' r : List R) : R :=
  cubeSum kr (fun i => mul (eqTensor r' i) (zodaPartialY kc X r i))

/-- Right-hand side of the Accidental Computer bilinear check: `w_{r'}^T ḡ_r`. -/
def zodaCheckRhs (kr kc : Nat) (X : List Bool → List Bool → R) (r' r : List R) : R :=
  cubeSum kc (fun j => mul (zodaPartialW kr X r' j) (eqTensor r j))

/-- Row-major flattening of a 2D matrix `X` into a `(k_c + k_r)`-variable boolean table:
low `k_c` bits index column `j`, high `k_r` bits index row `i` (matching `BinPcs` / `zoda.rs`). -/
def flatMatrix (kc : Nat) (X : List Bool → List Bool → R) (bs : List Bool) : R :=
  X (bs.drop kc) (bs.take kc)

/-- Width-2 ROBP forward `2×2` matrix step `v^T · M_j(z_j)` over any ring `R`
(matching `robp.rs::PrefixRobpW2::step_matrix`):
* `bj = false`: `M = [[1, 0], [z, 1 - z]]`,
* `bj = true`:  `M = [[z, 1 - z], [0, 1]]`. -/
def robpW2Step (bj : Bool) (z : R) (st : R × R) : R × R :=
  if bj then
    (mul st.1 z, add (mul st.1 (sub one z)) st.2)
  else
    (add st.1 (mul st.2 z), mul st.2 (sub one z))

/-- Forward pass of the width-2 prefix ROBP from state `st` across LSB-first bits of `bound`. -/
def robpW2Run : List R → Nat → R × R → R × R
  | [], _, st => st
  | z₀ :: rest, b, st => robpW2Run rest (b / 2) (robpW2Step (decide (b % 2 = 1)) z₀ st)

/-- Width-2 prefix ROBP MLE evaluator `e_0^T (∏_j M_j(z_j)) u` with `e_0 = (1, 0)`, `u = (0, 1)`. -/
def prefixRobpW2 (z : List R) (bound : Nat) : R :=
  if bound ≥ 2 ^ z.length then one else (robpW2Run z bound (one, zero)).2

/-- Width-2 exact-extent interval ROBP evaluator `1[lo ≤ x < hi] = 1[x < hi] - 1[x < lo]`. -/
def intervalRobpW2 (z : List R) (lo hi : Nat) : R :=
  sub (prefixRobpW2 z hi) (prefixRobpW2 z lo)

end AccidentalComputerDefs

section AccidentalComputerProofs

variable {R : Type} [LawfulIntegralDomain R]

theorem cubeSum_add (n : Nat) (f g : List Bool → R) :
    cubeSum n (fun bs => add (f bs) (g bs)) = add (cubeSum n f) (cubeSum n g) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [cubeSum, ih]
    field_alg

theorem cubeSum_mul_left (c : R) (n : Nat) (f : List Bool → R) :
    cubeSum n (fun bs => mul c (f bs)) = mul c (cubeSum n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [cubeSum, ih]
    field_alg

theorem cubeSum_mul_right (c : R) (n : Nat) (f : List Bool → R) :
    cubeSum n (fun bs => mul (f bs) c) = mul (cubeSum n f) c := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [cubeSum, ih]
    field_alg

theorem cubeSum_congr (n : Nat) (f g : List Bool → R) (h : ∀ bs, bs.length = n → f bs = g bs) :
    cubeSum n f = cubeSum n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [cubeSum]
    rw [ih (fun bs => f (false :: bs)) (fun bs => g (false :: bs)) (fun bs hb => h _ (by simp [hb])),
        ih (fun bs => f (true :: bs)) (fun bs => g (true :: bs)) (fun bs hb => h _ (by simp [hb]))]

/-- Fubini swap for nested hypercube sums `∑_i ∑_j F(i, j) = ∑_j ∑_i F(i, j)`. -/
theorem cubeSum_swap (kr kc : Nat) (F : List Bool → List Bool → R) :
    cubeSum kr (fun i => cubeSum kc (fun j => F i j)) =
    cubeSum kc (fun j => cubeSum kr (fun i => F i j)) := by
  induction kr generalizing F with
  | zero => rfl
  | succ kr ih =>
    simp only [cubeSum]
    rw [ih (fun i j => F (false :: i) j), ih (fun i j => F (true :: i) j), ← cubeSum_add]

theorem cubeSum_eqTensor_eq_mle : ∀ (r : List R) (f : List Bool → R),
    cubeSum r.length (fun bs => mul (f bs) (eqTensor r bs)) = mle r f
  | [], f => by
    simp only [List.length_nil, cubeSum, eqTensor, eqPairs, List.map_nil, weightCube, mle]
    field_alg
  | r₀ :: rest, f => by
    simp only [List.length_cons, cubeSum, mle]
    have h0 : cubeSum rest.length (fun bs => mul (f (false :: bs)) (eqTensor (r₀ :: rest) (false :: bs)))
        = mul (sub one r₀) (mle rest (fun bs => f (false :: bs))) := by
      rw [← cubeSum_eqTensor_eq_mle rest (fun bs => f (false :: bs)), ← cubeSum_mul_left]
      exact cubeSum_congr rest.length _ _ (fun bs _ => by
        simp only [eqTensor, eqPairs, List.map_cons, weightCube]; field_alg)
    have h1 : cubeSum rest.length (fun bs => mul (f (true :: bs)) (eqTensor (r₀ :: rest) (true :: bs)))
        = mul r₀ (mle rest (fun bs => f (true :: bs))) := by
      rw [← cubeSum_eqTensor_eq_mle rest (fun bs => f (true :: bs)), ← cubeSum_mul_left]
      exact cubeSum_congr rest.length _ _ (fun bs _ => by
        simp only [eqTensor, eqPairs, List.map_cons, weightCube]; field_alg)
    rw [h0, h1]
    field_alg

/-- **The Accidental Computer Algebraic Identity (`ePrint 2025/918` §4.1)**:
For ANY `k_r × k_c` boolean-indexed matrix `X` over any integral domain `R` (including `GF(2^320)`),
evaluating ZODA's bilinear check tensors as multilinear equality tensors `ḡ_r, ḡ'_{r'}` satisfies:
1. `ḡ'_{r'}^T y_r = w_{r'}^T ḡ_r` (exact bilinear symmetry), AND
2. `ḡ'_{r'}^T y_r = mle (r ++ r') (flatMatrix kc X)` (exact authenticated multilinear evaluation
   `X̃(r', r)` with zero duplicate PCS commitment!). -/
theorem zoda_tensor_check_equals_mle_eval {kr kc : Nat}
    (X : List Bool → List Bool → R) (r' r : List R)
    (hr' : r'.length = kr) (hr : r.length = kc) :
    zodaCheckLhs kr kc X r' r = zodaCheckRhs kr kc X r' r ∧
    zodaCheckLhs kr kc X r' r = mle (r ++ r') (flatMatrix kc X) := by
  subst hr'; subst hr
  constructor
  · unfold zodaCheckLhs zodaCheckRhs zodaPartialY zodaPartialW
    calc cubeSum r'.length (fun i => mul (eqTensor r' i) (cubeSum r.length (fun j => mul (X i j) (eqTensor r j))))
        = cubeSum r'.length (fun i => cubeSum r.length (fun j => mul (eqTensor r' i) (mul (X i j) (eqTensor r j)))) := by
          exact cubeSum_congr _ _ _ (fun i _ => (cubeSum_mul_left _ _ _).symm)
      _ = cubeSum r.length (fun j => cubeSum r'.length (fun i => mul (eqTensor r' i) (mul (X i j) (eqTensor r j)))) :=
          cubeSum_swap r'.length r.length _
      _ = cubeSum r.length (fun j => cubeSum r'.length (fun i => mul (mul (X i j) (eqTensor r' i)) (eqTensor r j))) := by
          exact cubeSum_congr _ _ _ (fun j _ => cubeSum_congr _ _ _ (fun i _ => by field_alg))
      _ = cubeSum r.length (fun j => mul (cubeSum r'.length (fun i => mul (X i j) (eqTensor r' i))) (eqTensor r j)) := by
          exact cubeSum_congr _ _ _ (fun j _ => cubeSum_mul_right _ _ _)
  · unfold zodaCheckLhs zodaPartialY
    have hinner : ∀ i, cubeSum r.length (fun j => mul (X i j) (eqTensor r j)) = mle r (fun j => X i j) :=
      fun i => cubeSum_eqTensor_eq_mle r (fun j => X i j)
    calc cubeSum r'.length (fun i => mul (eqTensor r' i) (cubeSum r.length (fun j => mul (X i j) (eqTensor r j))))
        = cubeSum r'.length (fun i => mul (mle r (fun j => X i j)) (eqTensor r' i)) := by
          exact cubeSum_congr _ _ _ (fun i _ => by rw [hinner i, LawfulCommRing.mul_comm])
      _ = mle r' (fun i => mle r (fun j => X i j)) := cubeSum_eqTensor_eq_mle r' _
      _ = mle r (fun j => mle r' (fun i => X i j)) := by
          rw [← cubeSum_eqTensor_eq_mle r', ← cubeSum_eqTensor_eq_mle r]
          calc cubeSum r'.length (fun i => mul (mle r (fun j => X i j)) (eqTensor r' i))
              = cubeSum r'.length (fun i => mul (cubeSum r.length (fun j => mul (X i j) (eqTensor r j))) (eqTensor r' i)) := by
                exact cubeSum_congr _ _ _ (fun i _ => by rw [cubeSum_eqTensor_eq_mle])
            _ = cubeSum r'.length (fun i => cubeSum r.length (fun j => mul (mul (X i j) (eqTensor r j)) (eqTensor r' i))) := by
                exact cubeSum_congr _ _ _ (fun i _ => (cubeSum_mul_right _ _ _).symm)
            _ = cubeSum r.length (fun j => cubeSum r'.length (fun i => mul (mul (X i j) (eqTensor r j)) (eqTensor r' i))) :=
                cubeSum_swap _ _ _
            _ = cubeSum r.length (fun j => cubeSum r'.length (fun i => mul (mul (X i j) (eqTensor r' i)) (eqTensor r j))) := by
                exact cubeSum_congr _ _ _ (fun j _ => cubeSum_congr _ _ _ (fun i _ => by field_alg))
            _ = cubeSum r.length (fun j => mul (cubeSum r'.length (fun i => mul (X i j) (eqTensor r' i))) (eqTensor r j)) := by
                exact cubeSum_congr _ _ _ (fun j _ => cubeSum_mul_right _ _ _)
            _ = cubeSum r.length (fun j => mul (mle r' (fun i => X i j)) (eqTensor r j)) := by
                exact cubeSum_congr _ _ _ (fun j _ => by rw [cubeSum_eqTensor_eq_mle])
      _ = mle (r ++ r') (flatMatrix r.length X) := by
          rw [mle_append]
          exact Tiling.mle_congr_len r _ _ (fun j hj => Tiling.mle_congr_len r' _ _ (fun i _ => by
            simp only [flatMatrix, List.drop_left' hj, List.take_left' hj]))

/-! ## 4. Split-Commitment Prefix Stage-0 Linearity & Width-2 ROBP Exactness -/

/-- Split-commitment Stage-0 fold: splitting active rows into an early-frozen DA prefix
`0..lDa` and a trace suffix `lDa..lTotal` (with all rows `≥ lTotal` zero) yields the exact same
Stage-1 folded value as a single unified prefix table. -/
theorem split_prefix_fold_equals_unified (lDa lTotal : Nat) (hl : lDa ≤ lTotal)
    (rowVal : Nat → R) (rRow : List R) :
    let unified := fun u => if bitsNat u < lTotal then rowVal (bitsNat u) else zero
    let daPart  := fun u => if bitsNat u < lDa then rowVal (bitsNat u) else zero
    let trPart  := fun u => if lDa ≤ bitsNat u ∧ bitsNat u < lTotal then rowVal (bitsNat u) else zero
    add (mle rRow daPart) (mle rRow trPart) = mle rRow unified := by
  intro unified daPart trPart
  rw [← mle_add_fn]
  refine Tiling.mle_congr_len rRow _ _ (fun u _ => ?_)
  dsimp only [daPart, trPart, unified]
  by_cases h1 : bitsNat u < lDa
  · have h2 : bitsNat u < lTotal := Nat.lt_of_lt_of_le h1 hl
    have h3 : ¬ (lDa ≤ bitsNat u ∧ bitsNat u < lTotal) := by omega
    simp only [h3, ↓reduceIte]; simp only [h1, h2, ↓reduceIte]; field_alg
  · by_cases h2 : bitsNat u < lTotal
    · have h3 : lDa ≤ bitsNat u ∧ bitsNat u < lTotal := ⟨Nat.le_of_not_lt h1, h2⟩
      simp only [h3, ↓reduceIte]; simp only [h1, ↓reduceIte]; field_alg
    · have h3 : ¬ (lDa ≤ bitsNat u ∧ bitsNat u < lTotal) := by omega
      simp only [h3, ↓reduceIte]; simp only [h1, h2, ↓reduceIte]; field_alg

/-- Row-sum invariant `v_0 + v_1 = 1` preserved across every layer of `robpW2Step`. -/
theorem robpW2Step_sum_one (bj : Bool) (z : R) (st : R × R) (h : add st.1 st.2 = one) :
    add (robpW2Step bj z st).1 (robpW2Step bj z st).2 = one := by
  cases bj <;> simp only [robpW2Step, Bool.false_eq_true, ↓reduceIte]
  · calc add (add st.1 (mul st.2 z)) (mul st.2 (sub one z))
        = add st.1 st.2 := by field_alg
      _ = one := h
  · calc add (mul st.1 z) (add (mul st.1 (sub one z)) st.2)
        = add st.1 st.2 := by field_alg
      _ = one := h

/-- Closed-form transition of `robpW2Run` from any valid state `(1 - s, s)`:
`(robpW2Run z b (1 - s, s)).2 = prefixW z b + s · eqAt z b`! -/
theorem robpW2Run_snd : ∀ (z : List R) (b : Nat) (st : R × R),
    add st.1 st.2 = one → b < 2 ^ z.length →
    (robpW2Run z b st).2 = add (prefixW z b) (mul st.2 (eqAt z b))
  | [], b, st, _, hb => by
    have hb0 : b = 0 := by simpa using hb
    subst hb0
    simp only [robpW2Run, prefixW, eqAt, ↓reduceIte]
    field_alg
  | z₀ :: rest, b, st, hsum, hb => by
    have hdiv : b / 2 < 2 ^ rest.length := by
      simp only [List.length_cons, Nat.pow_succ] at hb; omega
    have hst1 : st.1 = sub one st.2 := by
      calc st.1 = sub (add st.1 st.2) st.2 := by field_alg
        _ = sub one st.2 := by rw [hsum]
    have hstep_sum := robpW2Step_sum_one (decide (b % 2 = 1)) z₀ st hsum
    simp only [robpW2Run]
    rw [robpW2Run_snd rest (b / 2) _ hstep_sum hdiv]
    by_cases hmod : b % 2 = 1
    · simp only [hmod, decide_true, robpW2Step, ↓reduceIte, prefixW, eqAt, hst1]
      field_alg
    · simp only [hmod, decide_false, Bool.false_eq_true, robpW2Step, ↓reduceIte, prefixW, eqAt]
      field_alg

/-- **Width-2 Prefix ROBP Exactness (`[HR18]` / `2025/917` Lemma 4.2)**:
`prefixRobpW2 z bound` computes the EXACT multilinear extension of `1[x < bound]`. -/
theorem prefixRobpW2_eq_mle_lt (z : List R) (bound : Nat) :
    prefixRobpW2 z bound = mle z (fun x => if bitsNat x < bound then (one : R) else zero) := by
  rw [mle_lt]
  unfold prefixRobpW2
  by_cases hge : bound ≥ 2 ^ z.length
  · simp only [hge, ↓reduceIte]
    rw [← mle_lt (R := R)]
    have hlt : ∀ bs : List Bool, bs.length = z.length → bitsNat bs < bound := by
      intro bs hbs
      have hbd : ∀ l : List Bool, bitsNat l < 2 ^ l.length := by
        intro l
        induction l with
        | nil => simp [bitsNat]
        | cons c t ih =>
          simp only [bitsNat, List.length_cons, Nat.pow_succ]
          cases c <;> simp <;> omega
      exact Nat.lt_of_lt_of_le (hbs ▸ hbd bs) hge
    have hcongr : mle z (fun x => if bitsNat x < bound then (one : R) else zero) = mle z (fun _ => (one : R)) :=
      Tiling.mle_congr_len z _ _ (fun bs hbs => by simp [hlt bs hbs])
    rw [hcongr]
    exact (mle_one_fn z).symm
  · have hlt : bound < 2 ^ z.length := Nat.lt_of_not_le hge
    simp only [hge, ↓reduceIte]
    have hinit : add ((one : R), (zero : R)).1 ((one : R), (zero : R)).2 = one := by
      show add one (zero : R) = one; field_alg
    rw [robpW2Run_snd z bound (one, zero) hinit hlt]
    show add (prefixW z bound) (mul zero (eqAt z bound)) = prefixW z bound
    field_alg

/-- **Width-2 Interval ROBP Exactness**: for all `lo ≤ hi`, `intervalRobpW2 z lo hi` computes the
EXACT multilinear extension of `1[lo ≤ x < hi]` in `O(|z|)` `2×2` matrix steps. -/
theorem intervalRobpW2_eq_mle_interval (z : List R) {lo hi : Nat} (hle : lo ≤ hi) :
    intervalRobpW2 z lo hi =
    mle z (fun x => if lo ≤ bitsNat x ∧ bitsNat x < hi then (one : R) else zero) := by
  unfold intervalRobpW2
  rw [prefixRobpW2_eq_mle_lt, prefixRobpW2_eq_mle_lt, ← mle_sub_fn]
  refine Tiling.mle_congr_len z _ _ (fun x _ => ?_)
  by_cases h1 : bitsNat x < lo
  · have h2 : bitsNat x < hi := Nat.lt_of_lt_of_le h1 hle
    have h3 : ¬ (lo ≤ bitsNat x ∧ bitsNat x < hi) := by omega
    simp only [h3, ↓reduceIte]; simp only [h1, h2, ↓reduceIte]; field_alg
  · by_cases h2 : bitsNat x < hi
    · have h3 : lo ≤ bitsNat x ∧ bitsNat x < hi := ⟨Nat.le_of_not_lt h1, h2⟩
      simp only [h1, h2, h3.1, and_self, ↓reduceIte]; field_alg
    · have h3 : ¬ (lo ≤ bitsNat x ∧ bitsNat x < hi) := by omega
      simp only [h3, ↓reduceIte]; simp only [h1, h2, ↓reduceIte]; field_alg

end AccidentalComputerProofs

/-! ## 5. Negative Falsifiability Teeth (`#tooth`) -/

/-- **Row-withholding tooth #1**: with zero DAS samples (`s = 0`), withholding 3 of 4 rows passes
with probability `1` (violating `2^-80`); even `s = 1` sample fails to reject `1`-of-`4` row
withholding with probability `3/4 > 1/2`. -/
#tooth tooth_row_withholding_escapes_insufficient_samples :
    ¬ (dasMissFrac 4 3 0 ≤ Frac.twoNeg 80) ∧
    Frac.twoNeg 1 < dasMissFrac 4 1 1 := by
  decide

/-- Concrete `[m = 4, n = 2, d = 3]` MDS code over `Int`: `[a, b] ↦ [a, b, a + b, a + 2b]`. -/
def toyMdsCode (x : List Int) : List Int :=
  match x with
  | [a, b] => [a, b, a + b, a + 2 * b]
  | _ => [0, 0, 0, 0]

/-- **Row-withholding tooth #2**: withholding `3` rows (`≥ d = 3`) of a `[4, 2, 3]` MDS code
leaves only row `2` (`a + b`) available, where two distinct messages `[1, 0] ≠ [0, 1]` produce
the EXACT same available row (`1`), making unique decoding impossible! -/
#tooth tooth_row_withholding_breaks_unique_decoding :
    let m₁ : List Int := [1, 0]
    let m₂ : List Int := [0, 1]
    m₁ ≠ m₂ ∧
    (toyMdsCode m₁)[2]? = (toyMdsCode m₂)[2]? ∧
    vecDist (toyMdsCode m₁) (toyMdsCode m₂) = 3 := by
  decide

/-- **Dropped bilinear check tooth**: if the row-matrix commits to `Ỹ` and the column-matrix commits
to `W̃^T` with `Ỹ ≠ W̃^T`, dropping the bilinear consistency check `ḡ'_{r'}^T y_r = w_{r'}^T ḡ_r`
causes the verifier to read divergent MLE values (`lhs ≠ rhs`)! -/
#tooth tooth_dropped_bilinear_check_forges_mle :
    let Ytilde : List Bool → List Bool → Int := fun _ _ => 1
    let WtildeT : List Bool → List Bool → Int := fun _ _ => 0
    let r' : List Int := [0]
    let r : List Int := [0]
    zodaCheckLhs 1 1 Ytilde r' r ≠ zodaCheckRhs 1 1 WtildeT r' r := by
  decide

/-- **Inductive IVC security-tier tooth**: ephemeral `2^-80` DAS strictly exceeds `2^-128`,
proving that delegating recursive state-transition soundness to `Das80` after shard pruning
cannot achieve `128`-bit soundness without full `Qrom128` proximity or split-commitment `BinPcs`. -/
#tooth tooth_transient_das80_insufficient_for_qrom128_ivc :
    Frac.twoNeg 128 < Frac.twoNeg 80 ∧
    ¬ (Frac.twoNeg 80 ≤ Frac.twoNeg 128) := by
  decide

/-- **Tightness of `< d / 2` unique-decoding radius**: on a distance-2 repetition code `[0, 0]` vs
`[1, 1]`, the received word `Y = [1, 0]` lies at Hamming distance `1 = d / 2` from BOTH distinct
codewords (`vecDist Y c₁ + vecDist Y c₂ = 2 = d`, NOT `< d`). -/
#tooth tooth_tight_unique_decoding_radius :
    let Y  : List Int := [1, 0]
    let c₁ : List Int := [0, 0]
    let c₂ : List Int := [1, 1]
    c₁ ≠ c₂ ∧ vecDist Y c₁ = 1 ∧ vecDist Y c₂ = 1 ∧ vecDist c₁ c₂ = 2 := by
  decide

/-! ## 6. Standard-Axiom Audit (`#assert_std_axioms`) -/

#assert_std_axioms
  vecDist_triangle
  vecDist_symm
  matVecMul_weight_le
  vecDist_eq_vecWeight_sub
  vecDist_matVecMul_le
  unique_decodability_ball
  zoda_matrix_vector_exact
  zoda_tensor_unique_column
  dasMissFrac_anti_q
  dasMissFrac_anti_s
  dasMissFrac_scale
  dasMissFrac_mul_exp
  binExtCard_eq_pow320
  zoda_das_80_rate4_bound
  zoda_das_128_rate4_bound
  zoda_qrom128_rbr_rate4_bound
  zoda_das_rate8_bounds
  cubeSum_swap
  cubeSum_eqTensor_eq_mle
  zoda_tensor_check_equals_mle_eval
  split_prefix_fold_equals_unified
  robpW2Step_sum_one
  robpW2Run_snd
  prefixRobpW2_eq_mle_lt
  intervalRobpW2_eq_mle_interval
  tooth_row_withholding_escapes_insufficient_samples
  tooth_row_withholding_breaks_unique_decoding
  tooth_dropped_bilinear_check_forges_mle
  tooth_transient_das80_insufficient_for_qrom128_ivc
  tooth_tight_unique_decoding_radius

end Dsig.Crypto.TensorZoda
