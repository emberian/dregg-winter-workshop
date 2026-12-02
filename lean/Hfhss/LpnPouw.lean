import Hfhss.Tactics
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
   `#counterexample` `rejects_m31_noninvertible_er_collides`.
2. **Exact `M31` slab reassociation & associative denoising**:
   `lpn_pouw_slab_reassoc_m31`, `lpn_pouw_skinny_denoise_m31`, `lpn_pouw_gpu_denoise_m31`,
   `lpn_pouw_skinny_eq_gpu_denoise`, paired with `#counterexample` `rejects_missing_denoise_term_wrong_m31`.
3. **Exact GPU 5-limb `u7` / 4-limb `u8` arithmetic & Mersenne folding**:
   `u7_five_limb_recompose`, `half1_u7_acc_bounds`, `half2_u8_mersenne_shifts`,
   `half2_u8_recompose_mod_m31`, and `red31_fold_exact`.
4. **Winning-tile + pair-coheld settlement soundness & end-to-end exactness**:
   `lpn_pouw_winning_tile_subtile_m31`, `honest_pair_excludes_corrupt`,
   `lpn_pouw_pair_coheld_sound`, `m31_four_probes_exceed_123_bits`,
   `lpn_pouw_e2e_exact`, `lpn_pouw_e2e_wrong_output_rare`, paired with `#counterexample` falsifiers
   `rejects_single_probe_set_forged_by_corrupt_custodian` and `rejects_lpn_pouw_output_wraps_without_range_check`.
-/

namespace Hfhss.DarkPouw.LpnPouw

open Lean.Grind
open Hfhss.DarkPouw
open Hfhss.DarkPouw.LpnMask
open Hfhss.DarkPouw.Settlement
open Hfhss.DarkPouw.WeightRandomizer

/-- Numerator of the cumulative projective first moment in `lpn_parameters`.
At weight one there are `k` projective words. The next weight multiplies the
current binomial coefficient by `(k-w)/(w+1)` and adds one nonzero symbol. -/
private def projectivePrefix (k : Nat) : Nat → Nat × Nat
  | 0 => (0, k)
  | w + 1 =>
    let (before, term) := projectivePrefix k w
    (before + term, term * (k - (w + 1)) * (m31 - 1) / (w + 2))

/-- `lpn_parameters` stops at the first cumulative mass strictly above
`2^-40`. Compare both sides of that transition over a common denominator. -/
def crossesDualFloor (k w : Nat) : Bool :=
  let (before, term) := projectivePrefix k (w - 1)
  let denominator := m31 ^ 1024
  decide (before * 2 ^ 40 ≤ denominator ∧ denominator < (before + term) * 2 ^ 40)

/-- Both fixed-support miss probabilities used by the C++ selector, including
the Prange support of size `LPN_DIM`. Dropping one error fails the dual test. -/
def meetsLpnProfile (k w errors bits : Nat) : Bool :=
  dualOk k w errors bits && dualOk k 1024 errors bits && !dualOk k w (errors - 1) bits

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 2048 in
theorem deployed_lpn_profile_crossings :
    [(5120, 913), (6144, 905), (17408, 864)].all (fun (k, w) => crossesDualFloor k w) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem deployed_lpn_error_counts :
    [(5120, 913, 291, 85), (6144, 905, 358, 85), (17408, 864, 1119, 85),
     (5120, 913, 437, 130), (6144, 905, 539, 130), (17408, 864, 1681, 130)].all
      (fun (k, w, errors, bits) => meetsLpnProfile k w errors bits) = true := by
  decide +kernel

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

/-- **Counterexample (`rejects_m31_noninvertible_er_collides`)**: Without `GL_r(GF(M31))` rejection sampling,
    a non-zero singular `E_R = [[1, 2], [2, 4]]` maps distinct `U ≠ U'` to the exact same tile `A + U * E_R`. -/
theorem rejects_m31_noninvertible_er_collides :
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

/-- **Counterexample (`rejects_missing_denoise_term_wrong_m31`)**: Dropping either denoise term fails modulo `M31`
    even at `1 × 1` dimension (`A = 1, W = 1, EL = ER = FL = FR = 1`). -/
theorem rejects_missing_denoise_term_wrong_m31 :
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
  hfhss_bound [show m31 = 2147483647 from rfl]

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
  hfhss_bound [show m31 = 2147483647 from rfl]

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

/-- For a fixed opened left tile, the right opening suffices for slab reassociation. -/
theorem slab_product_of_right_opening {s r : Nat}
    (Ap_sub : Mat Int s r) (W_sub Bp_sub : Mat Int r s)
    (FL_l : Mat Int r r) (FR_sub : Mat Int r s)
    (hB : MEq (m31 : Int) Bp_sub (W_sub + FL_l * FR_sub)) :
    MEq (m31 : Int) (Ap_sub * Bp_sub) (Ap_sub * W_sub + (Ap_sub * FL_l) * FR_sub) := by
  rw [lpn_pouw_slab_reassoc_mat]
  exact mEq_mul_right _ Ap_sub hB

/-- Both opened tiles determine the checked product modulo M31. -/
theorem lpn_pouw_winning_tile_subtile_m31 {s r : Nat}
    (A_sub Ap_sub : Mat Int s r) (W_sub Bp_sub : Mat Int r s)
    (EL_sub : Mat Int s r) (ER_l FL_l : Mat Int r r) (FR_sub : Mat Int r s)
    (hA : MEq (m31 : Int) Ap_sub (A_sub + EL_sub * ER_l))
    (hB : MEq (m31 : Int) Bp_sub (W_sub + FL_l * FR_sub)) :
    MEq (m31 : Int) (Ap_sub * Bp_sub)
      ((A_sub + EL_sub * ER_l) * W_sub + ((A_sub + EL_sub * ER_l) * FL_l) * FR_sub) := by
  intro i j
  have left := mEq_mul_left _ Bp_sub hA i j
  have right := slab_product_of_right_opening (A_sub + EL_sub * ER_l) W_sub Bp_sub FL_l FR_sub hB i j
  have cancel (x y z : Int) : (x - y) + (y - z) = x - z := by omega
  simpa only [cancel] using Int.dvd_add left right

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

/-- **Counterexample (`rejects_single_probe_set_forged_by_corrupt_custodian`)**:
    If settlement checked ONLY a single probe `r = [r0, r1]` known to a corrupt custodian, the miner
    constructs a non-zero forgery `dY = [r1, -r0]` with `dY · r ≡ 0 (mod M31)` — passing with probability `1`!
    This proves why all three pair-coheld probe sets (`S_0, S_1, S_2`) are necessary. -/
theorem rejects_single_probe_set_forged_by_corrupt_custodian (r0 r1 : Int) (hr : ¬ (2147483647 : Int) ∣ r0) :
    ∃ d0 d1 : Int, ¬ (2147483647 : Int) ∣ d1 ∧ (2147483647 : Int) ∣ d0 * r0 + d1 * r1 := by
  refine ⟨r1, -r0, ?_, ?_⟩
  · intro h; exact hr (Int.dvd_neg.mp h)
  · have : r1 * r0 + -r0 * r1 = 0 := by
      have hcomm : r1 * r0 = r0 * r1 := Int.mul_comm r1 r0
      rw [hcomm, Int.neg_mul]; omega
    rw [this]; exact Int.dvd_zero _

/-- **Counterexample (`rejects_lpn_pouw_output_wraps_without_range_check`)**:
    Without `2 * 128 * l1 < M31`, an exact integer output of `(M31 + 1) / 2` wraps to a negative value. -/
theorem rejects_lpn_pouw_output_wraps_without_range_check :
    centered 2147483647 1073741824 ≠ 1073741824 := by
  rw [centered_wrong_for_entry_at_half_p]; decide

/-! ## 5. Deterministic 1-Pass HRW Work Distribution & Burned-Base-Fee Dominance -/

section ParallelWorkAndFees

/-- Deterministic 1-pass mining seed `sigma = H(prev || job_id || miner_pk)` with NO free nonce `eta`. -/
def onePassSeed {Prev JobId MinerPk Seed : Type}
    (H : Prev → JobId → MinerPk → Seed) (prev : Prev) (jobId : JobId) (minerPk : MinerPk) : Seed :=
  H prev jobId minerPk

/-- Under a 1-pass seed `sigma = H(prev || job_id || miner_pk)`, fixing `(prev, job_id, miner_pk)`
    uniquely determines the mining seed (zero free-nonce grinding). -/
theorem one_pass_seed_deterministic {Prev JobId MinerPk Seed : Type}
    (H : Prev → JobId → MinerPk → Seed) (prev : Prev) (jobId : JobId) (minerPk : MinerPk) :
    ∀ s1 s2, s1 = onePassSeed H prev jobId minerPk → s2 = onePassSeed H prev jobId minerPk → s1 = s2 := by
  intro s1 s2 h1 h2; rw [h1, h2]

/-- Argmax helper over `k + 1` miners `0 .. k` for HRW rendezvous scoring `sc : Fin M → Nat`. -/
def hrwBestUpTo {M : Nat} (sc : Fin M → Nat) : (k : Nat) → k < M → Fin M
  | 0, hk => ⟨0, hk⟩
  | k + 1, hk =>
    let best := hrwBestUpTo sc k (Nat.lt_of_succ_lt hk)
    let cur : Fin M := ⟨k + 1, hk⟩
    if sc best < sc cur then cur else best

/-- HRW rendezvous primary miner for job `j` among `M > 0` miners. -/
def hrwPrimary {JobId : Type} {M : Nat} (hM : 0 < M)
    (score : JobId → Fin M → Nat) (j : JobId) : Fin M :=
  hrwBestUpTo (score j) (M - 1) (by omega)

theorem hrwBestUpTo_ge {M : Nat} (sc : Fin M → Nat) :
    ∀ (k : Nat) (hk : k < M) (m : Fin M), m.val ≤ k → sc m ≤ sc (hrwBestUpTo sc k hk)
  | 0, hk, m, hm => by
    have h0 : m = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero hm)
    subst h0; exact Nat.le_refl _
  | k + 1, hk, m, hm => by
    simp only [hrwBestUpTo]
    by_cases hcmp : sc (hrwBestUpTo sc k (Nat.lt_of_succ_lt hk)) < sc ⟨k + 1, hk⟩
    · simp only [hcmp, ↓reduceIte]
      by_cases hmk : m.val = k + 1
      · have heq : m = ⟨k + 1, hk⟩ := Fin.ext hmk
        rw [heq]; exact Nat.le_refl _
      · have ih := hrwBestUpTo_ge sc k (Nat.lt_of_succ_lt hk) m (by omega)
        omega
    · simp only [hcmp, ↓reduceIte]
      by_cases hmk : m.val = k + 1
      · have heq : m = ⟨k + 1, hk⟩ := Fin.ext hmk
        rw [heq]; omega
      · exact hrwBestUpTo_ge sc k (Nat.lt_of_succ_lt hk) m (by omega)

/-- `hrwPrimary` achieves the global maximum score across all `M` miners, and when scores are
    tie-free (`Injective (score j)`), every other miner has strictly lower score. -/
theorem hrwPrimary_unique_max {JobId : Type} {M : Nat} (hM : 0 < M)
    (score : JobId → Fin M → Nat) (j : JobId) :
    (∀ m : Fin M, score j m ≤ score j (hrwPrimary hM score j)) ∧
    ((∀ m1 m2 : Fin M, score j m1 = score j m2 → m1 = m2) →
      ∀ m : Fin M, m ≠ hrwPrimary hM score j → score j m < score j (hrwPrimary hM score j)) := by
  have hmax : ∀ m : Fin M, score j m ≤ score j (hrwPrimary hM score j) := fun m =>
    hrwBestUpTo_ge (score j) (M - 1) (by omega) m (by have := m.isLt; omega)
  refine ⟨hmax, ?_⟩
  intro hinj m hne
  have hle := hmax m
  have hne_sc : score j m ≠ score j (hrwPrimary hM score j) := fun heq => hne (hinj m _ heq)
  omega

/-- Primary-window job queue assigned to miner `m : Fin M` by HRW rendezvous. -/
def hrwQueue {JobId : Type} {M : Nat} (hM : 0 < M)
    (score : JobId → Fin M → Nat) (jobs : List JobId) (m : Fin M) : List JobId :=
  jobs.filter (fun j => hrwPrimary hM score j == m)

/-- **Disjointness of HRW primary queues**: no job belongs to two distinct miners' primary windows. -/
theorem hrw_queues_disjoint {JobId : Type} {M : Nat} (hM : 0 < M)
    (score : JobId → Fin M → Nat) (jobs : List JobId) (m1 m2 : Fin M) (hne : m1 ≠ m2) (j : JobId) :
    ¬ (j ∈ hrwQueue hM score jobs m1 ∧ j ∈ hrwQueue hM score jobs m2) := by
  intro ⟨h1, h2⟩
  simp only [hrwQueue, List.mem_filter, beq_iff_eq] at h1 h2
  exact hne (h1.2.symm.trans h2.2)

/-- Sum of queue lengths over the first `k` miners (`0 .. k-1`). -/
def queueLenSum {JobId : Type} {M : Nat} (hM : 0 < M)
    (score : JobId → Fin M → Nat) (jobs : List JobId) : (k : Nat) → k ≤ M → Nat
  | 0, _ => 0
  | k + 1, hk =>
    queueLenSum hM score jobs k (Nat.le_of_succ_le hk) +
    (hrwQueue hM score jobs ⟨k, hk⟩).length

private theorem queueLenSum_cons {JobId : Type} {M : Nat} (hM : 0 < M)
    (score : JobId → Fin M → Nat) (j : JobId) (rest : List JobId) :
    ∀ (k : Nat) (hk : k ≤ M),
      queueLenSum hM score (j :: rest) k hk
        = queueLenSum hM score rest k hk + if (hrwPrimary hM score j).val < k then 1 else 0
  | 0, _ => by simp [queueLenSum]
  | k + 1, hk => by
    simp only [queueLenSum, hrwQueue, List.filter_cons]
    rw [queueLenSum_cons hM score j rest k (Nat.le_of_succ_le hk)]
    by_cases heq : hrwPrimary hM score j = ⟨k, hk⟩
    · have hval : (hrwPrimary hM score j).val = k := congrArg Fin.val heq
      have h1 : ¬ (hrwPrimary hM score j).val < k := by omega
      have h2 : (hrwPrimary hM score j).val < k + 1 := by omega
      have hbeq : (hrwPrimary hM score j == ⟨k, hk⟩) = true := by simp [heq]
      rw [hbeq, ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_left_iff.mpr (fun h => absurd h2 h)]
      simp only [↓reduceIte, List.length_cons]
      omega
    · have hval : (hrwPrimary hM score j).val ≠ k := fun hv => heq (Fin.ext hv)
      have hbeq : (hrwPrimary hM score j == ⟨k, hk⟩) = false := beq_false_of_ne heq
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : (hrwPrimary hM score j).val < k
      · have hlt1 : (hrwPrimary hM score j).val < k + 1 := by omega
        rw [ite_eq_left_iff.mpr (fun h => absurd hlt h), ite_eq_left_iff.mpr (fun h => absurd hlt1 h)]; omega
      · have hlt1 : ¬ (hrwPrimary hM score j).val < k + 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hlt), ite_eq_right_iff.mpr (fun h => absurd h hlt1)]; omega

private theorem queueLenSum_total {JobId : Type} {M : Nat} (hM : 0 < M)
    (score : JobId → Fin M → Nat) (jobs : List JobId) :
    queueLenSum hM score jobs M (Nat.le_refl M) = jobs.length := by
  induction jobs with
  | nil =>
    suffices ∀ k (hk : k ≤ M), queueLenSum hM score ([] : List JobId) k hk = 0 from
      this M (Nat.le_refl M)
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => simp [queueLenSum, hrwQueue, ih (Nat.le_of_succ_le hk)]
  | cons j rest ih =>
    rw [queueLenSum_cons, ih]
    have hlt : (hrwPrimary hM score j).val < M := (hrwPrimary hM score j).isLt
    simp [hlt]

/-- **Zero-Duplicate HRW Parallel Work Distribution (`hrw_m_miners_disjoint_zero_duplicate_work`)**:
    Under deterministic 1-pass HRW rendezvous assignment across `M > 0` miners:
    1. Every pair of distinct miners `m1 ≠ m2` picking any jobs `pick m1 ∈ hrwQueue m1`,
       `pick m2 ∈ hrwQueue m2` execute strictly disjoint jobs (`pick m1 ≠ pick m2`);
    2. The sum of all `M` miners' primary-window queue lengths equals `jobs.length` identically,
       giving **0 duplicate work** (`queueLenSum - jobs.length = 0`). -/
theorem hrw_m_miners_disjoint_zero_duplicate_work {JobId : Type} {M : Nat} (hM : 0 < M)
    (score : JobId → Fin M → Nat) (jobs : List JobId)
    (pick : Fin M → JobId) (hpick : ∀ m, pick m ∈ hrwQueue hM score jobs m) :
    (∀ m1 m2 : Fin M, m1 ≠ m2 → pick m1 ≠ pick m2) ∧
    queueLenSum hM score jobs M (Nat.le_refl M) = jobs.length ∧
    queueLenSum hM score jobs M (Nat.le_refl M) - jobs.length = 0 := by
  have hdisj : ∀ m1 m2 : Fin M, m1 ≠ m2 → pick m1 ≠ pick m2 := by
    intro m1 m2 hne heq
    have h1 := hpick m1
    have h2 := hpick m2
    rw [heq] at h1
    exact hrw_queues_disjoint hM score jobs m1 m2 hne (pick m2) ⟨h1, h2⟩
  have hsum := queueLenSum_total hM score jobs
  exact ⟨hdisj, hsum, by omega⟩

/-- **Falsifier (`shared_best_job_without_hrw_duplicates_all_miners`)**:
    Without HRW rendezvous partitioning, if `M ≥ 2` miners all pick the same highest-tip job
    `j_best`, every distinct pair collides and total duplicate executions equal `M - 1 > 0`. -/
theorem shared_best_job_without_hrw_duplicates_all_miners {JobId : Type} {M : Nat} (hM : 2 ≤ M)
    (j_best : JobId) :
    let pick : Fin M → JobId := fun _ => j_best
    (∃ m1 m2 : Fin M, m1 ≠ m2 ∧ pick m1 = pick m2) ∧ 0 < M - 1 := by
  refine ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, rfl⟩, by omega⟩
  intro h
  have hv : (0 : Nat) = 1 := congrArg Fin.val h
  exact Nat.zero_ne_one hv

/-! ### Burned-Base-Fee & Idle-Discount Strict Economic Dominance -/

section FeeDominance

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- Net miner payoff for executing a real user job (block reward `E_blk` + user tip `f_tip`;
    base fee `f_base` was paid by the user and burned). -/
def minerNetUser (E_blk f_tip : K) : K := E_blk + f_tip

/-- Net miner payoff for wash-mining a self-posted job: pays `f_base + f_tip`, recovers `f_tip`,
    permanently burns `f_base`, netting `E_blk - f_base`. -/
def minerNetSelfDeal (E_blk f_base : K) : K := E_blk - f_base

/-- Net expected miner payoff for mining an idle canonical vector with discounted ticket weight `γ < 1`. -/
def minerNetIdle (E_blk gamma : K) : K := gamma * E_blk

/-- **Burned-Base-Fee Strict Economic Dominance (`burned_base_fee_strict_dominance`)**:
    When `E_blk > 0`, every job burns base fee `f_base > 0` and pays tip `f_tip ≥ 0`, and idle
    canonical vectors carry ticket weight `gamma < 1`:
    1. Real user jobs strictly dominate wash-mining by exact margin `f_base + f_tip > 0`;
    2. Real user jobs strictly dominate idle fallback by exact margin `(1 - gamma) * E_blk + f_tip > 0`;
    3. Whenever `f_base > (1 - gamma) * E_blk`, even idle fallback strictly dominates wash-mining. -/
theorem burned_base_fee_strict_dominance (E_blk f_base f_tip gamma : K)
    (hE : 0 < E_blk) (hBase : 0 < f_base) (hTip : 0 ≤ f_tip) (hGamma : gamma < 1) :
    minerNetUser E_blk f_tip - minerNetSelfDeal E_blk f_base = f_base + f_tip ∧
    minerNetSelfDeal E_blk f_base < minerNetUser E_blk f_tip ∧
    minerNetUser E_blk f_tip - minerNetIdle E_blk gamma = (1 - gamma) * E_blk + f_tip ∧
    minerNetIdle E_blk gamma < minerNetUser E_blk f_tip ∧
    ((1 - gamma) * E_blk < f_base → minerNetSelfDeal E_blk f_base < minerNetIdle E_blk gamma) := by
  unfold minerNetUser minerNetSelfDeal minerNetIdle
  have h1g : (0 : K) < 1 - gamma := by grind
  have hidle_gap : (0 : K) < (1 - gamma) * E_blk := OrderedRing.mul_pos h1g hE
  refine ⟨by grind, by grind, by grind, by grind, fun h => by grind⟩

/-- **Falsifier (`zero_base_fee_permits_free_wash_mining`)**:
    When `f_base = 0` and `f_tip = 0` (no burned base fee), wash-mining matches zero-tip user mining
    and strictly beats idle fallback (`gamma < 1`), incentivizing self-dealing whenever the pool is empty. -/
theorem zero_base_fee_permits_free_wash_mining (E_blk gamma : K)
    (hE : 0 < E_blk) (hGamma : gamma < 1) :
    minerNetSelfDeal E_blk (0 : K) = minerNetUser E_blk (0 : K) ∧
    minerNetIdle E_blk gamma < minerNetSelfDeal E_blk (0 : K) := by
  unfold minerNetSelfDeal minerNetUser minerNetIdle
  have h1g : (0 : K) < 1 - gamma := by grind
  have hpos : (0 : K) < (1 - gamma) * E_blk := OrderedRing.mul_pos h1g hE
  exact ⟨by grind, by grind⟩

end FeeDominance

end ParallelWorkAndFees

end Hfhss.DarkPouw.LpnPouw

/-- info: 'Hfhss.DarkPouw.LpnPouw.m31_marginal_tile_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnPouw.m31_marginal_tile_uniform
/-- info: 'Hfhss.DarkPouw.LpnPouw.lpn_pouw_skinny_denoise_m31' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnPouw.lpn_pouw_skinny_denoise_m31
/-- info: 'Hfhss.DarkPouw.LpnPouw.lpn_pouw_gpu_denoise_m31' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnPouw.lpn_pouw_gpu_denoise_m31
/-- info: 'Hfhss.DarkPouw.LpnPouw.red31_fold_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnPouw.red31_fold_exact
/-- info: 'Hfhss.DarkPouw.LpnPouw.lpn_pouw_e2e_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnPouw.lpn_pouw_e2e_exact
/-- info: 'Hfhss.DarkPouw.LpnPouw.lpn_pouw_e2e_wrong_output_rare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnPouw.lpn_pouw_e2e_wrong_output_rare

#audit_hfhss_theorem Hfhss.DarkPouw.LpnPouw.lpn_pouw_winning_tile_subtile_m31
#audit_hfhss_theorem Hfhss.DarkPouw.LpnPouw.deployed_lpn_profile_crossings
#audit_hfhss_theorem Hfhss.DarkPouw.LpnPouw.deployed_lpn_error_counts
/-- info: 'Hfhss.DarkPouw.LpnPouw.lpn_pouw_winning_tile_subtile_m31' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnPouw.lpn_pouw_winning_tile_subtile_m31
/-- info: 'Hfhss.DarkPouw.LpnPouw.deployed_lpn_profile_crossings' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnPouw.deployed_lpn_profile_crossings
/-- info: 'Hfhss.DarkPouw.LpnPouw.deployed_lpn_error_counts' does not depend on any axioms -/
#guard_msgs in
#print axioms Hfhss.DarkPouw.LpnPouw.deployed_lpn_error_counts
