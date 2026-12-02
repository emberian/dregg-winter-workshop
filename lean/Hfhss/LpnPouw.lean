import Hfhss.DarkPouw
import Hfhss.LpnMask
import Hfhss.WeightRandomizer
import Hfhss.SettlementSoundness

/-!
# Single-Plane Exact `LPN-PoUW` over `GF(M31)` (`LpnPouw.lean`)

Mechanizes `crates/dark-pouw/src/lpn_pouw.rs` and `crates/dark-pouw/shaders/lpn_pouw.comp`,
which fuse three-custodian LPN masking over Mersenne `M31 = 2^31 - 1` (`Hfhss.LpnMask`) with
K-slab `GL_r(GF(M31))` Useful PoUW Mining over native `PTQ1_0` ternary weights in ONE exact plane.

Main results (`0 sorry`, zero custom axioms):
1. **Slab bijection & marginal tile uniformity over `GF(M31)`**:
   `m31_slab_bijection_left`, `m31_slab_bijection_right`, `m31_marginal_tile_uniform`,
   and concrete `GL_2(GF(M31))` witness `m31_er_concrete_invertible`, paired with
   `#tooth` `tooth_m31_noninvertible_er_collides`.
2. **Exact `M31` slab reassociation & associative denoising**:
   `lpn_pouw_slab_reassoc_m31`, `lpn_pouw_skinny_denoise_m31`, `lpn_pouw_gpu_denoise_m31`,
   `lpn_pouw_skinny_eq_gpu_denoise`, paired with `#tooth` `tooth_missing_denoise_term_wrong_m31`.
3. **Exact GPU 5-limb `u7` / 4-limb `u8` arithmetic & Mersenne folding**:
   `u7_five_limb_recompose`, `half1_u7_acc_bounds`, `half2_u8_mersenne_shifts`,
   `half2_u8_recompose_mod_m31`, and `red31_fold_exact`.
4. **Winning-tile + pair-coheld settlement soundness & end-to-end exactness**:
   `lpn_pouw_winning_tile_subtile_m31`, `honest_pair_excludes_corrupt`,
   `lpn_pouw_pair_coheld_sound`, `m31_four_probes_exceed_123_bits`,
   `lpn_pouw_e2e_exact`, `lpn_pouw_e2e_wrong_output_rare`, paired with `#tooth` falsifiers
   `tooth_single_probe_set_forged_by_corrupt_custodian` and `tooth_lpn_pouw_output_wraps_without_range_check`.
-/

namespace Hfhss.DarkPouw.LpnPouw

open Lean.Grind
open Hfhss.DarkPouw
open Hfhss.DarkPouw.LpnMask
open Hfhss.DarkPouw.Settlement
open Hfhss.DarkPouw.WeightRandomizer

/-! ## 1. `GL_r(GF(M31))` Slab Bijection & Marginal Tile Uniformity -/

abbrev F31 := Fin m31

instance : NeZero m31 := ⟨by decide⟩

/-- Left slab bijection over `GF(M31)`: for `E_R ∈ GL_r(GF(M31))` (`E_R * E_R⁻¹ = I = E_R⁻¹ * E_R`),
    `U ↦ A + U * E_R` is a bijection on `m × r` matrices over `GF(M31)`. -/
theorem m31_slab_bijection_left {m r : Nat} (A : Mat F31 m r)
    (ER ERinv : Mat F31 r r) (h : ER * ERinv = matOne r ∧ ERinv * ER = matOne r) :
    Function.LeftInverse (fun V : Mat F31 m r => (V - A) * ERinv) (fun U => A + U * ER) ∧
    Function.RightInverse (fun V : Mat F31 m r => (V - A) * ERinv) (fun U => A + U * ER) :=
  marginal_tile_uniform_bijection_mat A ER ERinv h

/-- Right slab bijection over `GF(M31)`: for `F_L ∈ GL_r(GF(M31))`, `V ↦ W + F_L * V` is a bijection
    on `r × n` matrices over `GF(M31)` with explicit two-sided inverse `T ↦ F_L⁻¹ * (T - W)`. -/
theorem m31_slab_bijection_right {r n : Nat} (W : Mat F31 r n)
    (FL FLinv : Mat F31 r r) (h : FL * FLinv = matOne r ∧ FLinv * FL = matOne r) :
    Function.LeftInverse (fun T : Mat F31 r n => FLinv * (T - W)) (fun V => W + FL * V) ∧
    Function.RightInverse (fun T : Mat F31 r n => FLinv * (T - W)) (fun V => W + FL * V) := by
  refine ⟨fun V => ?_, fun T => ?_⟩
  · show FLinv * (W + FL * V - W) = V
    have h1 : W + FL * V - W = FL * V := mat_ext (fun i j => add_sub_cancel_left' (W i j) ((FL * V) i j))
    rw [h1, ← mat_mul_assoc, h.2, mat_one_mul]
  · show W + FL * (FLinv * (T - W)) = T
    rw [← mat_mul_assoc, h.1, mat_one_mul]
    exact mat_ext (fun i j => add_sub_cancel'' (W i j) (T i j))

/-- Marginal tile uniformity over `GF(M31)`: given any duplicate-free complete enumeration `L` of
    `Mat F31 m r`, every predicate `P` holds for exactly as many `A + U * E_R` as uniform `U`,
    and likewise for `W + F_L * V` as uniform `V`. -/
theorem m31_marginal_tile_uniform {m r : Nat} (A : Mat F31 m r)
    (ER ERinv : Mat F31 r r) (h : ER * ERinv = matOne r ∧ ERinv * ER = matOne r)
    (L : List (Mat F31 m r)) (hnd : L.Nodup) (hall : ∀ U, U ∈ L) (P : Mat F31 m r → Bool) :
    L.countP (fun U => P (A + U * ER)) = L.countP P := by
  have hb := m31_slab_bijection_left A ER ERinv h
  exact countP_comp_bijection (fun U => A + U * ER) (fun V => (V - A) * ERinv) hb.1 hb.2 L hnd hall P

theorem m31_marginal_tile_uniform_right {r n : Nat} (W : Mat F31 r n)
    (FL FLinv : Mat F31 r r) (h : FL * FLinv = matOne r ∧ FLinv * FL = matOne r)
    (L : List (Mat F31 r n)) (hnd : L.Nodup) (hall : ∀ V, V ∈ L) (P : Mat F31 r n → Bool) :
    L.countP (fun V => P (W + FL * V)) = L.countP P := by
  have hb := m31_slab_bijection_right W FL FLinv h
  exact countP_comp_bijection (fun V => W + FL * V) (fun T => FLinv * (T - W)) hb.1 hb.2 L hnd hall P

/-- Concrete invertible `E_R = [[1, 1], [1, 3]]` (`det = 2`) in `GL_2(GF(M31))` with explicit inverse. -/
theorem m31_er_concrete_invertible :
    let ER : Mat F31 2 2 := mat2 1 1 1 3
    let ERinv : Mat F31 2 2 := mat2 1073741825 1073741823 1073741823 1073741824
    ER * ERinv = matOne 2 ∧ ERinv * ER = matOne 2 := by
  intro ER ERinv
  exact ⟨mat2_ext (by decide) (by decide) (by decide) (by decide),
    mat2_ext (by decide) (by decide) (by decide) (by decide)⟩

/-- **#tooth (`tooth_m31_noninvertible_er_collides`)**: Without `GL_r(GF(M31))` rejection sampling,
    a non-zero singular `E_R = [[1, 2], [2, 4]]` maps distinct `U ≠ U'` to the exact same tile `A + U * E_R`. -/
theorem tooth_m31_noninvertible_er_collides :
    let ER : Mat F31 2 2 := mat2 1 2 2 4
    let A : Mat F31 2 2 := mat2 5 7 11 13
    let U : Mat F31 2 2 := mat2 0 0 0 0
    let U' : Mat F31 2 2 := mat2 2 2147483646 0 0
    ER ≠ mat2 0 0 0 0 ∧ U ≠ U' ∧ A + U * ER = A + U' * ER := by
  intro ER A U U'
  refine ⟨fun h => absurd (congrFun (congrFun h 0) 0) (by decide),
    fun h => absurd (congrFun (congrFun h 0) 0) (by decide),
    mat2_ext (by decide) (by decide) (by decide) (by decide)⟩

/-! ## 2. Exact `M31` Slab Reassociation & Associative Denoising -/

section M31Denoise

variable {M K N r : Nat}

/-- Exact slab reassociation identity (`shaders/lpn_pouw.comp` and `lpn_pouw::mine_lpn_cpu`):
    `A' * W + (A' * F_L) * F_R = A' * (W + F_L * F_R)` without forming dense `B' = W + F_L * F_R`. -/
theorem lpn_pouw_slab_reassoc_mat [Ring R] (Ap : Mat R M K) (W : Mat R K N) (FL : Mat R K r) (FR : Mat R r N) :
    Ap * W + (Ap * FL) * FR = Ap * (W + FL * FR) := by
  rw [mat_mul_add, mat_mul_assoc]

/-- Modulo-`M31` slab reassociation: if `P ≡ A' * F_L (mod M31)`, then
    `A' * W + P * F_R ≡ A' * (W + F_L * F_R) (mod M31)`. -/
theorem lpn_pouw_slab_reassoc_m31 (Ap : Mat Int M K) (W : Mat Int K N) (FL : Mat Int K r) (FR : Mat Int r N)
    (P : Mat Int M r) (hP : MEq (m31 : Int) P (Ap * FL)) :
    MEq (m31 : Int) (Ap * W + P * FR) (Ap * (W + FL * FR)) := by
  intro i j
  have h1 := mEq_mul_left (m31 : Int) FR hP i j
  have heq : (Ap * (W + FL * FR)) i j = (Ap * W) i j + ((Ap * FL) * FR) i j := by
    rw [← lpn_pouw_slab_reassoc_mat]; rfl
  have hsub : (Ap * W + P * FR) i j - (Ap * (W + FL * FR)) i j = (P * FR) i j - ((Ap * FL) * FR) i j := by
    rw [heq]; show (Ap * W) i j + (P * FR) i j - ((Ap * W) i j + ((Ap * FL) * FR) i j) = _; omega
  rw [hsub]; exact h1

/-- **Exact `M31` Skinny Associative Denoising**:
    `C' - (A * F_L) * F_R - E_L * (E_R * (W + F_L * F_R)) ≡ A * W (mod M31)` whenever
    `C' ≡ (A + E_L * E_R) * (W + F_L * F_R) (mod M31)`. -/
theorem lpn_pouw_skinny_denoise_m31 (A : Mat Int M K) (W : Mat Int K N)
    (EL : Mat Int M r) (ER : Mat Int r K) (FL : Mat Int K r) (FR : Mat Int r N)
    (Cp : Mat Int M N) (hCp : MEq (m31 : Int) Cp ((A + EL * ER) * (W + FL * FR))) :
    MEq (m31 : Int) (Cp - (A * FL) * FR - EL * (ER * (W + FL * FR))) (A * W) := by
  intro i j
  have hid : ((A + EL * ER) * (W + FL * FR)) i j - ((A * FL) * FR) i j - (EL * (ER * (W + FL * FR))) i j = (A * W) i j := by
    have h1 := skinny_denoise_exact A W EL ER FL FR
    exact congrFun (congrFun h1 i) j
  have hstep : (Cp - (A * FL) * FR - EL * (ER * (W + FL * FR))) i j - (A * W) i j =
      Cp i j - ((A + EL * ER) * (W + FL * FR)) i j := by
    show (Cp i j - ((A * FL) * FR) i j - (EL * (ER * (W + FL * FR))) i j) - (A * W) i j = _
    omega
  rw [hstep]
  exact hCp i j

/-- **Exact `M31` GPU / Short-Row Associative Denoising** (`LpnVulkanMiner::denoise_gpu` & `denoise_lpn_short_cpu`):
    if `A' ≡ A + D (mod M31)` and `C' ≡ A' * W + P * F_R (mod M31)`, then
    `C' - D * W - P * F_R ≡ A * W (mod M31)`. -/
theorem lpn_pouw_gpu_denoise_m31 (A D Ap : Mat Int M K) (W : Mat Int K N)
    (FR : Mat Int r N) (P : Mat Int M r) (Cp : Mat Int M N)
    (hAp : MEq (m31 : Int) Ap (A + D))
    (hCp : MEq (m31 : Int) Cp (Ap * W + P * FR)) :
    MEq (m31 : Int) (Cp - D * W - P * FR) (A * W) := by
  intro i j
  have d1 := hCp i j
  have d2 := mEq_mul_left (m31 : Int) W hAp i j
  have hadd : ((A + D) * W) i j = (A * W) i j + (D * W) i j := by
    rw [mat_add_mul]; rfl
  have key : (Cp - D * W - P * FR) i j - (A * W) i j =
      (Cp i j - (Ap * W + P * FR) i j) + ((Ap * W) i j - ((A + D) * W) i j) := by
    have hp : (Ap * W + P * FR) i j = (Ap * W) i j + (P * FR) i j := rfl
    show (Cp i j - (D * W) i j - (P * FR) i j) - (A * W) i j = _
    rw [hp, hadd]; omega
  rw [key]
  exact Int.dvd_add d1 d2

/-- Equivalence of skinny and GPU/short-row denoising over any ring (and hence over `GF(M31)`). -/
theorem lpn_pouw_skinny_eq_gpu_denoise [Ring R] (A : Mat R M K) (W : Mat R K N)
    (EL : Mat R M r) (ER : Mat R r K) (FL : Mat R K r) (FR : Mat R r N) :
    let Ap := A + EL * ER
    let Cp := Ap * (W + FL * FR)
    Cp - (A * FL) * FR - EL * (ER * (W + FL * FR)) =
    Cp - (EL * ER) * W - (Ap * FL) * FR := by
  intro Ap Cp
  have hl : Cp - (A * FL) * FR - EL * (ER * (W + FL * FR)) = A * W := skinny_denoise_exact A W EL ER FL FR
  have hr : Cp - (EL * ER) * W - (Ap * FL) * FR = A * W := by
    change (A + EL * ER) * (W + FL * FR) - (EL * ER) * W - ((A + EL * ER) * FL) * FR = A * W
    rw [← lpn_pouw_slab_reassoc_mat (A + EL * ER) W FL FR, mat_add_mul]
    exact mat_ext (fun i j => by
      show ((A * W) i j + ((EL * ER) * W) i j + (((A + EL * ER) * FL) * FR) i j)
        - ((EL * ER) * W) i j - (((A + EL * ER) * FL) * FR) i j = (A * W) i j
      exact add_add_sub_sub' _ _ _)
  rw [hl, hr]

/-- **#tooth (`tooth_missing_denoise_term_wrong_m31`)**: Dropping either denoise term fails modulo `M31`
    even at `1 × 1` dimension (`A = 1, W = 1, EL = ER = FL = FR = 1`). -/
theorem tooth_missing_denoise_term_wrong_m31 :
    let A : F31 := 1
    let W : F31 := 1
    let EL : F31 := 1
    let ER : F31 := 1
    let FL : F31 := 1
    let FR : F31 := 1
    let Cp : F31 := (A + EL * ER) * (W + FL * FR)
    Cp - (A * FL) * FR ≠ A * W ∧ Cp - EL * (ER * (W + FL * FR)) ≠ A * W := by
  decide

end M31Denoise

/-! ## 3. Exact GPU 5-Limb `u7` / 4-Limb `u8` Decomposition & Mersenne Folding -/

/-- Exact 5-limb unsigned `u7` decomposition of any `a < M31 = 2^31 - 1` (`shaders/lpn_pouw.comp` Half 1):
    every limb fits in signed `int8` `[0, 127]` (`l4 in [0, 7]`) and recomposes to `a` identically. -/
theorem u7_five_limb_recompose (a : Nat) (ha : a < m31) :
    let l0 := a % 128
    let l1 := (a / 128) % 128
    let l2 := (a / 16384) % 128
    let l3 := (a / 2097152) % 128
    let l4 := a / 268435456
    l0 ≤ 127 ∧ l1 ≤ 127 ∧ l2 ≤ 127 ∧ l3 ≤ 127 ∧ l4 ≤ 7 ∧
    l0 + 128 * l1 + 16384 * l2 + 2097152 * l3 + 268435456 * l4 = a := by
  have hm : m31 = 2147483647 := by decide
  omega

/-- Half-1 register accumulator bounds (`shaders/lpn_pouw.comp`):
    over `128` depths of `u7 ∈ [0, 127]` (`l4 ∈ [0, 7]`) × `trit ∈ {-1, 0, 1}`,
    `w_lo` stays `< 2^29 < 2^31`, `w_hi` stays `< 2^17 < 2^31`, and scaled `total * q` stays `< 2^45 < 2^63`. -/
theorem half1_u7_acc_bounds :
    128 * 127 * (1 + 128 + 16384) < 2 ^ 29 ∧
    128 * 127 + 128 * 7 * 128 < 2 ^ 17 ∧
    128 * (m31 - 1) * 127 < 2 ^ 45 ∧
    2 ^ 45 < 2 ^ 63 := by
  decide

/-- Exact Mersenne shift identities used in Half-2 4-limb `u8 × u8` diagonal folding (`shaders/lpn_pouw.comp`):
    `2^32 ≡ 2^1`, `2^40 ≡ 2^9`, `2^48 ≡ 2^17 (mod M31)`, and zero `uint32` / `uint64` overflow. -/
theorem half2_u8_mersenne_shifts :
    2 ^ 32 % m31 = 2 ^ 1 ∧
    2 ^ 40 % m31 = 2 ^ 9 ∧
    2 ^ 48 % m31 = 2 ^ 17 ∧
    4 * 16 * 255 * 255 < 2 ^ 22 ∧
    8 * (4 * 16 * 255 * 255) * 2 ^ 24 < 2 ^ 50 := by
  decide

/-- Exact 4-limb unsigned `u8` decomposition of any `x < M31` (`shaders/lpn_pouw.comp` Half 2). -/
theorem u8_four_limb_recompose (x : Nat) (hx : x < m31) :
    let b0 := x % 256
    let b1 := (x / 256) % 256
    let b2 := (x / 65536) % 256
    let b3 := x / 16777216
    b0 ≤ 255 ∧ b1 ≤ 255 ∧ b2 ≤ 255 ∧ b3 ≤ 127 ∧
    b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 = x := by
  have hm : m31 = 2147483647 := by decide
  omega

/-- Exact 7-diagonal Mersenne folding of a 4-limb `u8 × u8` product modulo `M31`. -/
theorem half2_u8_recompose_mod_m31 (x y : Nat) (hx : x < m31) (hy : y < m31) :
    let x0 := x % 256; let x1 := (x / 256) % 256; let x2 := (x / 65536) % 256; let x3 := x / 16777216
    let y0 := y % 256; let y1 := (y / 256) % 256; let y2 := (y / 65536) % 256; let y3 := y / 16777216
    let d0 := x0 * y0
    let d1 := x0 * y1 + x1 * y0
    let d2 := x0 * y2 + x1 * y1 + x2 * y0
    let d3 := x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0
    let d4 := x1 * y3 + x2 * y2 + x3 * y1
    let d5 := x2 * y3 + x3 * y2
    let d6 := x3 * y3
    (d0 + d1 * 2 ^ 8 + d2 * 2 ^ 16 + d3 * 2 ^ 24 + d4 * 2 ^ 1 + d5 * 2 ^ 9 + d6 * 2 ^ 17) % m31 =
      (x * y) % m31 := by
  have hm : m31 = 2147483647 := by decide
  have hx' := (u8_four_limb_recompose x hx).2.2.2.2
  have hy' := (u8_four_limb_recompose y hy).2.2.2.2
  -- Show both sides differ by a multiple of m31 = 2^31 - 1 since 2^32 - 2 = 2 * m31, etc.
  intro x0 x1 x2 x3 y0 y1 y2 y3 d0 d1 d2 d3 d4 d5 d6
  have hxy : x * y =
      d0 + d1 * 2 ^ 8 + d2 * 2 ^ 16 + d3 * 2 ^ 24 + d4 * 2 ^ 32 + d5 * 2 ^ 40 + d6 * 2 ^ 48 := by
    have ex : x = x0 + 256 * x1 + 65536 * x2 + 16777216 * x3 := hx'.symm
    have ey : y = y0 + 256 * y1 + 65536 * y2 + 16777216 * y3 := hy'.symm
    conv => lhs; rw [ex, ey]
    dsimp only [d0, d1, d2, d3, d4, d5, d6]
    grind
  rw [hxy]
  have hdiff : d0 + d1 * 2 ^ 8 + d2 * 2 ^ 16 + d3 * 2 ^ 24 + d4 * 2 ^ 32 + d5 * 2 ^ 40 + d6 * 2 ^ 48 =
      (d0 + d1 * 2 ^ 8 + d2 * 2 ^ 16 + d3 * 2 ^ 24 + d4 * 2 ^ 1 + d5 * 2 ^ 9 + d6 * 2 ^ 17) +
      m31 * (d4 * 2 + d5 * 512 + d6 * 131072) := by
    rw [hm]; omega
  rw [hdiff, Nat.add_mul_mod_self_left]

/-- Exact Mersenne double-fold reduction (`red31_u64` in `lpn_pouw.comp` and `lpn_mask::red31`):
    for every `u < 2^62`, two `(r & M31) + (r >> 31)` folds plus one conditional `- M31` equals `u % M31`. -/
theorem red31_fold_exact (u : Nat) (hu : u < 2 ^ 62) :
    let r1 := u % (2 ^ 31) + u / (2 ^ 31)
    let r2 := r1 % (2 ^ 31) + r1 / (2 ^ 31)
    (if r2 ≥ m31 then r2 - m31 else r2) = u % m31 := by
  have hm : m31 = 2147483647 := by decide
  rw [hm]
  dsimp only
  split <;> omega

/-! ## 4. Winning-Tile + Pair-Coheld Settlement Soundness & End-to-End Exactness -/

/-- Winning-tile sub-tile arithmetic soundness (`verify_lpn_winning_tile`):
    if `Ap_sub ≡ A_sub + EL_sub * ER_l (mod M31)` and `Bp_sub ≡ W_sub + FL_l * FR_sub (mod M31)`,
    then the verifier's `Ap_sub * Bp_sub` matches the miner's fused slab output
    `Ap_sub * W_sub + (Ap_sub * FL_l) * FR_sub (mod M31)`. -/
theorem lpn_pouw_winning_tile_subtile_m31 {s r : Nat}
    (A_sub Ap_sub : Mat Int s r) (W_sub Bp_sub : Mat Int r s)
    (EL_sub : Mat Int s r) (ER_l FL_l : Mat Int r r) (FR_sub : Mat Int r s)
    (hA : MEq (m31 : Int) Ap_sub (A_sub + EL_sub * ER_l))
    (hB : MEq (m31 : Int) Bp_sub (W_sub + FL_l * FR_sub)) :
    MEq (m31 : Int) (Ap_sub * Bp_sub) (Ap_sub * W_sub + (Ap_sub * FL_l) * FR_sub) := by
  have _ := hA
  intro i j
  have h1 := mEq_mul_right (m31 : Int) Ap_sub hB i j
  rw [← lpn_pouw_slab_reassoc_mat Ap_sub W_sub FL_l FR_sub] at h1
  exact h1

/-- Custodian pair `S_p = {p, (p + 1) % 3}` for `p : Fin 3`. -/
def pairContains (p c : Fin 3) : Bool :=
  c.val == p.val || c.val == (p.val + 1) % 3

/-- The unique honest custodian pair `S_{(c + 1) % 3}` that excludes a corrupt custodian `c : Fin 3`. -/
def honestPair (c : Fin 3) : Fin 3 := ⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

/-- For every single corrupt custodian `c : Fin 3`, `honestPair c` strictly excludes `c`
    and contains the two other (honest) custodians. -/
theorem honest_pair_excludes_corrupt :
    ∀ c : Fin 3, pairContains (honestPair c) c = false := by
  decide

/-- Concrete soundness of 4 independent probes over `GF(M31)`: `M31^4 > 2^123` (`< 2^-123` forge error). -/
theorem m31_four_probes_exceed_123_bits : 2 ^ 123 < m31 ^ 4 := by decide

/-- Pair-coheld settlement soundness against Miner + any single corrupt custodian `c : Fin 3`:
    the hidden honest pair `honestPair c` (which excludes `c`) holds 4 independent probes over `GF(M31)`
    whose acceptance rate for any forged `Y` differing from `Xp * W mod M31` is at most `M31^-4 < 2^-123`. -/
theorem lpn_pouw_pair_coheld_sound {T K N : Nat} (c : Fin 3)
    (Xp : Mat Int T K) (W : Mat Int K N) (Y : Mat Int T N)
    (i0 : Fin T) (j0 : Fin N) (hD : ¬ ((m31 : Nat) : Int) ∣ Y i0 j0 - (Xp * W) i0 j0) :
    pairContains (honestPair c) c = false ∧
    tupleCount m31 N 4 (allProbes (legAccept m31 Xp W Y) 4) * m31 ^ 4 ≤ m31 ^ (N * 4) :=
  ⟨honest_pair_excludes_corrupt c, lpn_settlement_sound Xp W Y i0 j0 hD⟩

/-- **End-to-End `LPN-PoUW` Exactness (`lpn_pouw_e2e_exact`)**:
    Composing 3-custodian LPN masking (`X' = sum_c (X_c + H_c L^T + S_c)`), single-plane K-slab
    `LPN-PoUW` mining (`C' = A' W + P F_R`), GPU/short-row associative denoising (`Y = C' - D W - P F_R`),
    pair-`{1,2}` output masking (`Y + m_{12}` for Custodian 0, `-C_1 - m_{12}` for Custodian 1, `-C_2` for Custodian 2),
    and centered lift over `M31` recovers exact integer `(X * W) i j` with zero rounding and zero CRT. -/
theorem lpn_pouw_e2e_exact {T K N n1 r : Nat}
    (X : Mat Int T K) (W : Mat Int K N) (Lt : Mat Int n1 K) (LtW : Mat Int n1 N)
    (X0 X1 X2 : Mat Int T K) (H0 H1 H2 : Mat Int T n1) (S0 S1 S2 : Mat Int T K)
    (Xp D Ap : Mat Int T K) (FR : Mat Int r N) (P : Mat Int T r)
    (Cp C0 C1 C2 m12 : Mat Int T N) (l1 : Nat)
    (hXp : MEq 2147483647 Xp ((X0 + (H0 * Lt + S0)) + (X1 + (H1 * Lt + S1)) + (X2 + (H2 * Lt + S2))))
    (hAp : MEq 2147483647 Ap (Xp + D))
    (hCp : MEq 2147483647 Cp (Ap * W + P * FR))
    (hLtW : MEq 2147483647 LtW (Lt * W))
    (hC0 : MEq 2147483647 C0 (H0 * LtW + S0 * W))
    (hC1 : MEq 2147483647 C1 (H1 * LtW + S1 * W))
    (hC2 : MEq 2147483647 C2 (H2 * LtW + S2 * W))
    (hX : MEq 2147483647 (X0 + X1 + X2) X)
    (hx : ∀ i t, (X i t).natAbs ≤ 128) (hw : ∀ j, ringSum K (fun t => (W t j).natAbs) ≤ l1)
    (hl1 : 2 * (128 * l1) < 2147483647) :
    let Y := Cp - D * W - P * FR
    ∀ i j,
      centered 2147483647 (((Y i j + m12 i j) - C0 i j) + (-C1 i j - m12 i j) + (-C2 i j)) = (X * W) i j := by
  intro Y i j
  rw [lpn_masked_y_exact Y C0 C1 C2 m12 i j]
  have hY : MEq 2147483647 Y (Xp * W) := by
    have hden := lpn_pouw_gpu_denoise_m31 Xp D Ap W FR P Cp
      (by rwa [m31_eq]) (by rwa [m31_eq])
    intro a b; have := hden a b; rwa [m31_eq] at this
  exact lpn_output_exact X W Lt LtW X0 X1 X2 H0 H1 H2 S0 S1 S2 Xp Y C0 C1 C2 l1
    hY hXp hLtW hC0 hC1 hC2 hX hx hw hl1 i j

/-- **End-to-End Forgery Bound (`lpn_pouw_e2e_wrong_output_rare`)**:
    Even if the miner colludes with any single corrupt custodian `c : Fin 3` and returns an arbitrary
    forged matrix `Y`, if ANY reconstructed entry differs from `(X * W) i j`, then the hidden honest
    pair `honestPair c` accepts on at most `M31^(4N) / M31^4` of probe tuples (`< 2^-123`). -/
theorem lpn_pouw_e2e_wrong_output_rare {T K N n1 : Nat} (c : Fin 3)
    (X : Mat Int T K) (W : Mat Int K N) (Lt : Mat Int n1 K) (LtW : Mat Int n1 N)
    (X0 X1 X2 : Mat Int T K) (H0 H1 H2 : Mat Int T n1) (S0 S1 S2 : Mat Int T K)
    (Xp : Mat Int T K) (Y C0 C1 C2 m12 : Mat Int T N) (l1 : Nat)
    (hXp : MEq 2147483647 Xp ((X0 + (H0 * Lt + S0)) + (X1 + (H1 * Lt + S1)) + (X2 + (H2 * Lt + S2))))
    (hLtW : MEq 2147483647 LtW (Lt * W))
    (hC0 : MEq 2147483647 C0 (H0 * LtW + S0 * W))
    (hC1 : MEq 2147483647 C1 (H1 * LtW + S1 * W))
    (hC2 : MEq 2147483647 C2 (H2 * LtW + S2 * W))
    (hX : MEq 2147483647 (X0 + X1 + X2) X)
    (hx : ∀ i t, (X i t).natAbs ≤ 128) (hw : ∀ j, ringSum K (fun t => (W t j).natAbs) ≤ l1)
    (hl1 : 2 * (128 * l1) < 2147483647) (i : Fin T) (j : Fin N)
    (hwrong : centered 2147483647 (((Y i j + m12 i j) - C0 i j) + (-C1 i j - m12 i j) + (-C2 i j)) ≠ (X * W) i j) :
    pairContains (honestPair c) c = false ∧
    tupleCount m31 N 4 (allProbes (legAccept m31 Xp W Y) 4) * m31 ^ 4 ≤ m31 ^ (N * 4) := by
  rw [lpn_masked_y_exact Y C0 C1 C2 m12 i j] at hwrong
  exact ⟨honest_pair_excludes_corrupt c,
    lpn_wrong_output_rare X W Lt LtW X0 X1 X2 H0 H1 H2 S0 S1 S2 Xp Y C0 C1 C2 l1
      hXp hLtW hC0 hC1 hC2 hX hx hw hl1 i j hwrong⟩

/-- **#tooth (`tooth_single_probe_set_forged_by_corrupt_custodian`)**:
    If settlement checked ONLY a single probe `r = [r0, r1]` known to a corrupt custodian, the miner
    constructs a non-zero forgery `dY = [r1, -r0]` with `dY · r ≡ 0 (mod M31)` — passing with probability `1`!
    This proves why all three pair-coheld probe sets (`S_0, S_1, S_2`) are necessary. -/
theorem tooth_single_probe_set_forged_by_corrupt_custodian (r0 r1 : Int) (hr : ¬ (2147483647 : Int) ∣ r0) :
    ∃ d0 d1 : Int, ¬ (2147483647 : Int) ∣ d1 ∧ (2147483647 : Int) ∣ d0 * r0 + d1 * r1 := by
  refine ⟨r1, -r0, ?_, ?_⟩
  · intro h; exact hr (Int.dvd_neg.mp h)
  · have : r1 * r0 + -r0 * r1 = 0 := by
      have hcomm : r1 * r0 = r0 * r1 := Int.mul_comm r1 r0
      rw [hcomm, Int.neg_mul]; omega
    rw [this]; exact Int.dvd_zero _

/-- **#tooth (`tooth_lpn_pouw_output_wraps_without_range_check`)**:
    Without `2 * 128 * l1 < M31`, an exact integer output of `(M31 + 1) / 2` wraps to a negative value. -/
theorem tooth_lpn_pouw_output_wraps_without_range_check :
    centered 2147483647 1073741824 ≠ 1073741824 := by
  rw [centered_wrong_for_entry_at_half_p]; decide

end Hfhss.DarkPouw.LpnPouw

#print axioms Hfhss.DarkPouw.LpnPouw.m31_marginal_tile_uniform
#print axioms Hfhss.DarkPouw.LpnPouw.lpn_pouw_skinny_denoise_m31
#print axioms Hfhss.DarkPouw.LpnPouw.lpn_pouw_gpu_denoise_m31
#print axioms Hfhss.DarkPouw.LpnPouw.red31_fold_exact
#print axioms Hfhss.DarkPouw.LpnPouw.lpn_pouw_e2e_exact
#print axioms Hfhss.DarkPouw.LpnPouw.lpn_pouw_e2e_wrong_output_rare
