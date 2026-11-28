import Dsig.Tooth

/-!
# `Dsig.Attacks.PaperAttacksAndDefenses` — Mechanized Cryptanalytic Attacks & Defenses (`Lean v4.36.0`)

Machine-checked algebraic replications (`0 sorry`, `0 native_decide`) of the four core literature
attacks and matching defenses underpinning `dsig-v2` and `Dark-PoUW`:
1. **Attack 1 (`2504.09971` Dense-Blinding Economic Collapse vs Rank-`r` `1 + 6r/n` & `2611.13131` Backfire)**:
   - Exact matrix-denoising identities & MAC counters for `c = 3` dense blinding vs `c = 1 + 6r/n`
     Algorithm 6.4 skinny rank-`r` blinding,
   - Strict dominance of `A = B = 0` empty mining whenever `κ < (c - 1) * R_block` vs strict
     dominance of useful rank-`r` mining whenever `n * κ > 6 * r * R_block` (`κ > (6r/n) * R_block`),
   - Hull–Sattath (`2611.13131`) Jevons rebound backfire iff elasticity `γ > 1 + R`.
2. **Attack 2 (`2504.09971` Appendix-A Self-Canceling Kernel Leak & `Z_256` Mod-2 Singularity Bias vs `F_251`)**:
   - Left-kernel invariance & rank-1 tile collapse under orthogonal/invertible `A' = A R, B' = Rᵀ B`,
   - General `r × r` mod-2 singularity over `Z_256`: `128 · w` zero-divisor collisions + LSB parity
     invariant (non-injective, non-surjective), vs exact tile bijection over prime `F_251`.
3. **Attack 3 (`Crites–Stewart 2025/2046` Affine Line Beyond Unique/Johnson vs Folded RS `2601.10047`)**:
   - Explicit `RS(F_13, D, k = 2)` (`n = 5`, `δ = 2/5 > 1 - √(2/5)`) affine line `u_0 + z · u_1`
     where `10 > n = 5` challenges land within `δ` despite zero `(1 - δ)` correlated agreement,
   - Contrasted with unique-decoding (`f = 1`) and multiplicative coset-folded `FRS` (`0` exceptions).
4. **Attack 4 (`CKS26` `2026/2546` Imperfect-Scaling `r_t(q)` Bias & `Dumezy HEnbane` `2026/1460` Kernel Collapse)**:
   - Exact `nu_bias q t mu = (q % t) * mu` vanishing iff `t ∣ q` + IND-CPA-D zero-sum drift,
   - Constructive group-theoretic proof of Dumezy's `HEnbane` zero-test equivalence
     (`(∀ g ∈ Γ, ψ g ∈ Λ' ↔ φ g ∈ Λ) ↔ (ker ψ ∩ Γ ⊆ φ⁻¹(Λ))`) & `Aut(T)`-orbit key collapse.
-/

namespace Dsig.Attacks

set_option autoImplicit false

/-! ## Section 1: `2504.09971` Dense-Blinding Collapse vs Rank-`r` `1 + 6r/n` & `2611.13131` Backfire -/

/-- Constructive finite sum over `Fin n` valued in `Int`. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

theorem finSum_add (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih]
    omega

theorem finSum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Int.mul_add]

theorem finSum_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Int.add_mul]

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_comm : ∀ (m n : Nat) (f : Fin m → Fin n → Int),
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j))
  | 0, n, _ => (finSum_zero n).symm
  | m + 1, n, f => by
    simp only [finSum, finSum_comm m n, finSum_add]

/-- Rectangular `m × n` integer matrix. -/
abbrev Mat (m n : Nat) := Fin m → Fin n → Int

def matAdd {m n : Nat} (A B : Mat m n) : Mat m n := fun i j => A i j + B i j
def matSub {m n : Nat} (A B : Mat m n) : Mat m n := fun i j => A i j - B i j
def matMul {m k n : Nat} (A : Mat m k) (B : Mat k n) : Mat m n :=
  fun i j => finSum k (fun t => A i t * B t j)

/-- Exact scalar multiply-accumulate count of naive `(m × k) · (k × n)` GEMM. -/
def gemmMacs (m k n : Nat) : Nat := m * k * n

theorem matMul_add_left {m k n : Nat} (A₁ A₂ : Mat m k) (B : Mat k n) :
    matMul (matAdd A₁ A₂) B = matAdd (matMul A₁ B) (matMul A₂ B) := by
  funext i j
  simp only [matMul, matAdd, Int.add_mul, finSum_add]

theorem matMul_add_right {m k n : Nat} (A : Mat m k) (B₁ B₂ : Mat k n) :
    matMul A (matAdd B₁ B₂) = matAdd (matMul A B₁) (matMul A B₂) := by
  funext i j
  simp only [matMul, matAdd, Int.mul_add, finSum_add]

theorem matMul_assoc {m k l n : Nat} (A : Mat m k) (B : Mat k l) (C : Mat l n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul, ← finSum_mul_right, ← finSum_mul_left, Int.mul_assoc]
  exact finSum_comm l k (fun t s => A i s * (B s t * C t j))

/-- Dense `(A + E)(B + F)` denoising identity (`2504.09971` §2, Eq. 2.1): requires 3 full `n × n` GEMMs. -/
theorem denseDecode_exact {n : Nat} (A B E F : Mat n n) :
    matSub (matMul (matAdd A E) (matAdd B F))
      (matAdd (matMul A F) (matMul E (matAdd B F))) = matMul A B := by
  rw [matMul_add_left, matMul_add_right]
  funext i j
  simp only [matSub, matAdd]
  omega

/-- Skinny rank-`r` denoising identity (`2504.09971` Algorithm 6.4): recovers `A · B` exactly
    using 1 full `n × n` GEMM plus 6 skinny `(n, r, n)` GEMMs (`E_L E_R`, `F_L F_R`, `A F_L`,
    `(A F_L) F_R`, `E_R (B + F_L F_R)`, and `E_L (E_R (B + F_L F_R))`). -/
theorem skinnyRankRDecode_exact {n r : Nat}
    (A B : Mat n n) (EL FL : Mat n r) (ER FR : Mat r n) :
    let E := matMul EL ER
    let F := matMul FL FR
    let C' := matMul (matAdd A E) (matAdd B F)
    let C'' := matAdd (matMul (matMul A FL) FR) (matMul EL (matMul ER (matAdd B F)))
    matSub C' C'' = matMul A B := by
  dsimp only
  rw [matMul_assoc A FL FR, ← matMul_assoc EL ER (matAdd B (matMul FL FR))]
  exact denseDecode_exact A B (matMul EL ER) (matMul FL FR)

/-- Exact MAC budget of Algorithm 6.4: `n^3 + 6 n^2 r = n^2 (n + 6 r)` vs `3 n^3` for dense blinding. -/
def densePouwMacs (n : Nat) : Nat :=
  gemmMacs n n n + gemmMacs n n n + gemmMacs n n n

def skinnyPouwMacs (n r : Nat) : Nat :=
  gemmMacs n n n +
    (gemmMacs n r n + gemmMacs n r n + gemmMacs n r n +
     gemmMacs n r n + gemmMacs r n n + gemmMacs n r n)

theorem skinnyPouwMacs_ratio (n r : Nat) :
    densePouwMacs n = 3 * (n * n * n) ∧
    skinnyPouwMacs n r = (n * n) * (n + 6 * r) := by
  simp only [densePouwMacs, skinnyPouwMacs, gemmMacs]
  constructor
  · omega
  · have h1 : r * n * n = n * r * n := by
      rw [Nat.mul_comm r n]
    rw [h1]
    have h2 : n * n * n + (n * r * n + n * r * n + n * r * n + n * r * n + n * r * n + n * r * n) =
        n * n * n + 6 * (n * r * n) := by omega
    rw [h2, Nat.mul_add]
    have h3 : 6 * (n * r * n) = n * n * (6 * r) := by
      calc 6 * (n * r * n)
        _ = 6 * (n * (r * n)) := by rw [Nat.mul_assoc n r n]
        _ = 6 * (n * (n * r)) := by rw [Nat.mul_comm r n]
        _ = 6 * (n * n * r) := by rw [← Nat.mul_assoc n n r]
        _ = n * n * (6 * r) := by
          rw [Nat.mul_comm 6 (n * n * r), Nat.mul_assoc (n * n) r 6, Nat.mul_comm r 6]
    rw [h3]

/-- **Attack 1a (`attack1_c_overhead_dominated_iff`)**: Under fixed compute budget of `c` baseline
    MatMuls (`c > 1`), empty `A = B = 0` mining yields `c` lottery tickets (`c * R_block`), strictly
    dominating `c`-overhead useful mining (`R_block + κ`) iff external fee `κ < (c - 1) * R_block`. -/
theorem attack1_c_overhead_dominated_iff (c R_block κ : Int) :
    R_block + κ < c * R_block ↔ κ < (c - 1) * R_block := by
  rw [Int.sub_mul, Int.one_mul]
  constructor <;> (intro _; omega)

/-- Concrete `#tooth` at `c = 3` (dense `(A + E)(B + F)`): even when the external client pays a FULL
    block reward (`κ = R_block > 0`), useful mining (`2 R_block`) loses strictly to `A = B = 0` (`3 R_block`)! -/
#tooth tooth_dense_c3_dominated_even_at_full_block_fee :
    ∀ R_block : Int, 0 < R_block → R_block + R_block < 3 * R_block := by
  intro R_block hR; omega

/-- **Defense 1b (`defense1_skinny_rank_r_strictly_dominant_iff`)**: Normalizing over equal compute
    (`n` skinny rank-`r` runs costing `n(n + 6r)` units vs `n + 6r` empty runs costing `n(n + 6r)` units,
    overhead `c = 1 + 6r/n`), useful mining strictly dominates empty mining iff `n * κ > 6 * r * R_block`
    (i.e. `κ > (6r / n) * R_block`). -/
theorem defense1_skinny_rank_r_strictly_dominant_iff (n r R_block κ : Int) :
    (n + 6 * r) * R_block < n * (R_block + κ) ↔ 6 * r * R_block < n * κ := by
  rw [Int.add_mul, Int.mul_add]
  constructor <;> (intro _; omega)

/-- **Attack 1c (`attack1_hull_sattath_jevons_backfire`, `arXiv:2611.13131` Proposition 1)**:
    In scaled integer linear demand (`D > 0`, discount `δ = d / D > 0`, elasticity `γ > 0`,
    break-even `R_num = d * (D + γ * d)` representing `R = R_num / D^2`), post-PoUW electricity
    `D * (D + γ * d)` strictly exceeds pre-PoUW electricity `D^2 + R_num` iff `D^2 * γ > D^2 + R_num`
    (i.e. `γ > 1 + R`). -/
theorem attack1_hull_sattath_jevons_backfire (D d γ : Int)
    (hD : 0 < D) (hd : 0 < d) (hγ : 0 < γ) :
    let R_num := d * (D + γ * d)
    D * D + R_num < D * (D + γ * d) ↔ D * D + R_num < D * D * γ := by
  dsimp only
  have hdistr : D * (D + γ * d) = D * D + D * (γ * d) := Int.mul_add D D (γ * d)
  rw [hdistr]
  have hrhs : (D * γ - D) * (D * γ) = γ * (D * D * γ - D * D) := by
    rw [Int.sub_mul, Int.mul_sub]
    have a1 : D * γ * (D * γ) = γ * (D * D * γ) := by
      calc D * γ * (D * γ)
        _ = γ * D * (D * γ) := by rw [Int.mul_comm D γ]
        _ = γ * (D * (D * γ)) := by rw [Int.mul_assoc]
        _ = γ * (D * D * γ) := by rw [← Int.mul_assoc D D γ]
    have a2 : D * (D * γ) = γ * (D * D) := by
      rw [← Int.mul_assoc D D γ, Int.mul_comm (D * D) γ]
    rw [a1, a2]
  have hlhs : (γ * d) * (D + γ * d) = γ * (d * (D + γ * d)) := Int.mul_assoc γ d _
  have heq_mul : D * (γ * d) = d * (D * γ) := by
    rw [Int.mul_comm D (γ * d), Int.mul_assoc γ d D, Int.mul_comm γ (d * D), Int.mul_assoc d D γ]
  constructor
  · intro hlt
    have h1 : d * (D + γ * d) < d * (D * γ) := by omega
    have h3 : D + γ * d < D * γ := by
      apply Decidable.byContradiction
      intro hle
      have hmul : d * (D * γ) ≤ d * (D + γ * d) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have hu_pos : 0 < γ * d := Int.mul_pos hγ hd
    have step1 : (γ * d) * (D + γ * d) < (D * γ - D) * (D + γ * d) :=
      Int.mul_lt_mul_of_pos_right (by omega) (by omega)
    have step2 : (D * γ - D) * (D + γ * d) ≤ (D * γ - D) * (D * γ) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hquad : γ * (d * (D + γ * d)) < γ * (D * D * γ - D * D) := by omega
    have hdiv : d * (D + γ * d) < D * D * γ - D * D := by
      apply Decidable.byContradiction
      intro hle
      have hmul : γ * (D * D * γ - D * D) ≤ γ * (d * (D + γ * d)) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    omega
  · intro hgt
    have hdiv : d * (D + γ * d) < D * D * γ - D * D := by omega
    have hquad0 : γ * (d * (D + γ * d)) < γ * (D * D * γ - D * D) :=
      Int.mul_lt_mul_of_pos_left hdiv hγ
    have hquad : (γ * d) * (D + γ * d) < (D * γ - D) * (D * γ) := by omega
    have hu_lt_v : γ * d < D * γ - D := by
      apply Decidable.byContradiction
      intro hle
      have hDγ_pos : 0 < D * γ := Int.mul_pos hD hγ
      have step1 : (D * γ - D) * (D * γ) ≤ (γ * d) * (D * γ) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have step2 : (γ * d) * (D * γ) ≤ (γ * d) * (D + γ * d) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt (Int.mul_pos hγ hd))
      omega
    have hlt_mul : d * (D + γ * d) < d * (D * γ) :=
      Int.mul_lt_mul_of_pos_left (by omega) hd
    omega


/-! ## Section 2: `2504.09971` Appendix-A Self-Canceling Leak & `Z_256` Bias vs `F_251` Bijection -/

/-- `v` lies in the left kernel of `A` (`vᵀ A = 0`). -/
def isLeftKernel {m n : Nat} (A : Mat m n) (v : Fin m → Int) : Prop :=
  ∀ k : Fin n, finSum m (fun i => v i * A i k) = 0

/-- **Attack 2a (`attack2_appendixA_leftKernel_leak`)**: In `2504.09971` Appendix A (`rrPoW`),
    self-canceling right-rotation `A' = A · R` preserves EVERY left-kernel relation of `A`
    identically across all columns, leaking low-rank / padded structure regardless of `R`. -/
theorem attack2_appendixA_leftKernel_leak {m n : Nat}
    (A : Mat m n) (R : Mat n n) (v : Fin m → Int) (hv : isLeftKernel A v) :
    isLeftKernel (matMul A R) v := by
  intro k
  have hv' : ∀ j : Fin n, finSum m (fun i => v i * A i j) = 0 := hv
  simp only [matMul, ← finSum_mul_left, ← Int.mul_assoc]
  rw [finSum_comm m n]
  simp only [finSum_mul_right, hv', Int.zero_mul, finSum_zero]

def rankOneMat {m n : Nat} (u : Fin m → Int) (w : Fin n → Int) : Mat m n :=
  fun i k => u i * w k

/-- **Attack 2b (`attack2_appendixA_rankOne_tile_collapse`)**: On rank-1 inputs `A = u wᵀ` and
    `B = x yᵀ`, every `r × r` partial tile `∑_{c < r} (A R)_{I_a, K_c} (Rᵀ B)_{K_c, J_b}` in
    Appendix A Eq. (A.1) collapses to a single scalar `S(R)` times `u_{I_a} y_{J_b}` (`1` degree
    of freedom instead of `r^2`). -/
theorem attack2_appendixA_rankOne_tile_collapse {m n p r : Nat}
    (u : Fin m → Int) (w x : Fin n → Int) (y : Fin p → Int)
    (R Rt : Mat n n) (I : Fin r → Fin m) (K : Fin r → Fin n) (J : Fin r → Fin p) :
    let A' := matMul (rankOneMat u w) R
    let B' := matMul Rt (rankOneMat x y)
    let alpha := fun c : Fin r => finSum n (fun t => w t * R t (K c))
    let beta := fun c : Fin r => finSum n (fun s => Rt (K c) s * x s)
    let tileScale := finSum r (fun c => alpha c * beta c)
    ∀ (a b : Fin r),
      finSum r (fun c => A' (I a) (K c) * B' (K c) (J b)) = u (I a) * tileScale * y (J b) := by
  dsimp only
  intro a b
  have hA : ∀ c : Fin r,
      matMul (rankOneMat u w) R (I a) (K c) =
        u (I a) * finSum n (fun t => w t * R t (K c)) := by
    intro c; simp only [matMul, rankOneMat, Int.mul_assoc, finSum_mul_left]
  have hB : ∀ c : Fin r,
      matMul Rt (rankOneMat x y) (K c) (J b) =
        finSum n (fun s => Rt (K c) s * x s) * y (J b) := by
    intro c; simp only [matMul, rankOneMat, ← Int.mul_assoc, finSum_mul_right]
  have hmul4 : ∀ p1 q1 r1 s1 : Int, (p1 * q1) * (r1 * s1) = p1 * (q1 * r1) * s1 := by
    intro p1 q1 r1 s1
    calc (p1 * q1) * (r1 * s1)
      _ = p1 * (q1 * (r1 * s1)) := Int.mul_assoc p1 q1 (r1 * s1)
      _ = p1 * ((q1 * r1) * s1) := by rw [← Int.mul_assoc q1 r1 s1]
      _ = p1 * (q1 * r1) * s1 := (Int.mul_assoc p1 (q1 * r1) s1).symm
  have hterm : (fun c : Fin r =>
        matMul (rankOneMat u w) R (I a) (K c) * matMul Rt (rankOneMat x y) (K c) (J b)) =
      (fun c : Fin r =>
        u (I a) * (finSum n (fun t => w t * R t (K c)) *
          finSum n (fun s => Rt (K c) s * x s)) * y (J b)) := by
    funext c
    rw [hA c, hB c]
    exact hmul4 _ _ _ _
  rw [hterm, finSum_mul_right, finSum_mul_left]

/-- Row-vector × `2 × 2` matrix multiplication modulo `m` (`m > 0`). -/
def mulVec2Mod (m : Nat) (hm : 0 < m)
    (M : Fin 2 → Fin 2 → Fin m) (x : Fin 2 → Fin m) : Fin 2 → Fin m :=
  fun j => ⟨((x 0).val * (M 0 j).val + (x 1).val * (M 1 j).val) % m, Nat.mod_lt _ hm⟩

/-- Integer matrix `[[1, 1], [1, 3]]` (`det_Z = 2 ≠ 0`, full rank `r = 2` over `Q`, singular mod 2)
    embedded into composite ring `Z_256`. -/
def mCrit256 : Fin 2 → Fin 2 → Fin 256
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨3, by decide⟩

def shift128Vec (x : Fin 2 → Fin 256) : Fin 2 → Fin 256 :=
  fun i => ⟨((x i).val + 128) % 256, Nat.mod_lt _ (by decide)⟩

/-- **Attack 2c (`attack2_z256_mod2_singular_lsb_bias`)**: Over `Z_256` (`m_0 = 2^8`), multiplying
    by `mCrit256` (`det = 2`, full `Q`-rank 2, singular mod 2) forces 100% of outputs to satisfy
    `y_0 % 2 = y_1 % 2`, biasing LSB parity to a deterministic invariant! -/
theorem attack2_z256_mod2_singular_lsb_bias (x : Fin 2 → Fin 256) :
    (mulVec2Mod 256 (by decide) mCrit256 x 0).val % 2 =
      (mulVec2Mod 256 (by decide) mCrit256 x 1).val % 2 := by
  simp only [mulVec2Mod, mCrit256]
  omega

/-- **Attack 2d (`attack2_z256_fails_bijection`)**: Over `Z_256`, `mulVec2Mod 256 _ mCrit256` is
    NEITHER injective (every `x` collides with `x + (128, 128)`) NOR surjective (`(1, 0)` has zero
    preimages). -/
theorem attack2_z256_fails_bijection :
    (∀ x : Fin 2 → Fin 256,
      shift128Vec x ≠ x ∧
      mulVec2Mod 256 (by decide) mCrit256 (shift128Vec x) =
        mulVec2Mod 256 (by decide) mCrit256 x) ∧
    (¬ ∃ x : Fin 2 → Fin 256,
      mulVec2Mod 256 (by decide) mCrit256 x =
        fun j => if j.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩) := by
  constructor
  · intro x
    constructor
    · intro heq
      have h0 := congrArg (fun v => (v 0).val) heq
      simp only [shift128Vec] at h0
      have hx0 := (x 0).isLt
      omega
    · funext j
      apply Fin.ext
      match j with
      | ⟨0, _⟩ =>
        simp only [mulVec2Mod, shift128Vec, mCrit256]
        omega
      | ⟨1, _⟩ =>
        simp only [mulVec2Mod, shift128Vec, mCrit256]
        omega
      | ⟨k + 2, hk⟩ => omega
  · rintro ⟨x, hx⟩
    have hbias := attack2_z256_mod2_singular_lsb_bias x
    rw [hx] at hbias
    simp at hbias

/-- Prime field `F_251` arithmetic (`p = 251`, largest 8-bit Ozaki-II prime). -/
abbrev F251 := Fin 251

def f251Add (a b : F251) : F251 := ⟨(a.val + b.val) % 251, Nat.mod_lt _ (by decide)⟩
def f251Sub (a b : F251) : F251 := ⟨(a.val + 251 - b.val) % 251, Nat.mod_lt _ (by decide)⟩
def f251Mul (a b : F251) : F251 := ⟨(a.val * b.val) % 251, Nat.mod_lt _ (by decide)⟩

def f251Sum : (r : Nat) → (Fin r → F251) → F251
  | 0, _ => ⟨0, by decide⟩
  | r + 1, f => f251Add (f251Sum r (fun i => f i.castSucc)) (f (Fin.last r))

theorem f251Add_comm (a b : F251) : f251Add a b = f251Add b a := by
  apply Fin.ext; simp [f251Add, Nat.add_comm]

theorem f251Add_assoc (a b c : F251) : f251Add (f251Add a b) c = f251Add a (f251Add b c) := by
  apply Fin.ext; simp [f251Add]; omega

theorem f251Add_sub_cancel (a b : F251) : f251Sub (f251Add a b) a = b := by
  apply Fin.ext; simp [f251Add, f251Sub]; have := a.isLt; have := b.isLt; omega

theorem f251Sub_add_cancel (a b : F251) : f251Add a (f251Sub b a) = b := by
  apply Fin.ext; simp [f251Add, f251Sub]; have := a.isLt; have := b.isLt; omega

theorem f251Mul_assoc (a b c : F251) : f251Mul (f251Mul a b) c = f251Mul a (f251Mul b c) := by
  apply Fin.ext
  simp only [f251Mul, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem f251Mul_add (a b c : F251) :
    f251Mul a (f251Add b c) = f251Add (f251Mul a b) (f251Mul a c) := by
  apply Fin.ext
  simp only [f251Mul, f251Add, Nat.mul_mod_mod]
  rw [← Nat.add_mod, ← Nat.mul_add]

theorem f251Add_mul (a b c : F251) :
    f251Mul (f251Add a b) c = f251Add (f251Mul a c) (f251Mul b c) := by
  apply Fin.ext
  simp only [f251Mul, f251Add, Nat.mod_mul_mod]
  rw [← Nat.add_mod, ← Nat.add_mul]

theorem f251Sum_zero (r : Nat) : f251Sum r (fun _ => ⟨0, by decide⟩) = ⟨0, by decide⟩ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [f251Sum, ih]
    rfl

theorem f251Sum_add (r : Nat) (f g : Fin r → F251) :
    f251Sum r (fun i => f251Add (f i) (g i)) = f251Add (f251Sum r f) (f251Sum r g) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [f251Sum, ih]
    apply Fin.ext
    simp only [f251Add]
    omega

theorem f251Sum_mul_left (r : Nat) (c : F251) (f : Fin r → F251) :
    f251Sum r (fun i => f251Mul c (f i)) = f251Mul c (f251Sum r f) := by
  induction r with
  | zero =>
    apply Fin.ext; simp [f251Sum, f251Mul]
  | succ r ih =>
    simp only [f251Sum, ih, f251Mul_add]

theorem f251Sum_mul_right (r : Nat) (f : Fin r → F251) (c : F251) :
    f251Sum r (fun i => f251Mul (f i) c) = f251Mul (f251Sum r f) c := by
  induction r with
  | zero =>
    apply Fin.ext; simp [f251Sum, f251Mul]
  | succ r ih =>
    simp only [f251Sum, ih, f251Add_mul]

theorem f251Sum_comm : ∀ (m n : Nat) (f : Fin m → Fin n → F251),
    f251Sum m (fun i => f251Sum n (fun j => f i j)) =
      f251Sum n (fun j => f251Sum m (fun i => f i j))
  | 0, n, _ => (f251Sum_zero n).symm
  | m + 1, n, f => by
    simp only [f251Sum, f251Sum_comm m n, f251Sum_add]

abbrev Tile251 (m n : Nat) := Fin m → Fin n → F251

def tile251Add {m n : Nat} (A B : Tile251 m n) : Tile251 m n := fun i j => f251Add (A i j) (B i j)
def tile251Sub {m n : Nat} (A B : Tile251 m n) : Tile251 m n := fun i j => f251Sub (A i j) (B i j)
def tile251Mul {m k n : Nat} (A : Tile251 m k) (B : Tile251 k n) : Tile251 m n :=
  fun i j => f251Sum k (fun t => f251Mul (A i t) (B t j))
def tile251Id (r : Nat) : Tile251 r r :=
  fun i j => if i = j then ⟨1, by decide⟩ else ⟨0, by decide⟩

theorem tile251Mul_assoc {m k l n : Nat}
    (A : Tile251 m k) (B : Tile251 k l) (C : Tile251 l n) :
    tile251Mul (tile251Mul A B) C = tile251Mul A (tile251Mul B C) := by
  funext i j
  simp only [tile251Mul, ← f251Sum_mul_right, ← f251Sum_mul_left, f251Mul_assoc]
  exact f251Sum_comm l k (fun t s => f251Mul (A i s) (f251Mul (B s t) (C t j)))

theorem f251Sum_delta : ∀ (r : Nat) (j : Fin r) (f : Fin r → F251),
    f251Sum r (fun t => if t = j then f t else ⟨0, by decide⟩) = f j
  | 0, j, _ => Fin.elim0 j
  | r + 1, j, f => by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ j.isLt) with hj | hj
    · have hjeq : j = Fin.last r := Fin.ext hj
      subst hjeq
      have hpre : (fun i : Fin r =>
          if i.castSucc = Fin.last r then f i.castSucc else (⟨0, by decide⟩ : F251)) =
          (fun _ => ⟨0, by decide⟩) := by
        funext i
        have hne : i.castSucc ≠ Fin.last r := by
          intro h; exact Nat.ne_of_lt i.isLt (congrArg Fin.val h)
        simp [hne]
      simp only [f251Sum, hpre, f251Sum_zero, ↓reduceIte]
      apply Fin.ext; simp [f251Add]
    · let j' : Fin r := ⟨j.val, hj⟩
      have hjeq : j = j'.castSucc := Fin.ext rfl
      rw [hjeq]
      have hlast : Fin.last r ≠ j'.castSucc := by
        intro h; have := congrArg Fin.val h; exact Nat.ne_of_gt hj this
      have hpre : (fun i : Fin r =>
          if i.castSucc = j'.castSucc then f i.castSucc else (⟨0, by decide⟩ : F251)) =
          (fun i : Fin r => if i = j' then f i.castSucc else ⟨0, by decide⟩) := by
        funext i
        have heq : (i.castSucc = j'.castSucc) ↔ (i = j') :=
          ⟨fun h => Fin.ext (congrArg (@Fin.val (r + 1)) h), fun h => congrArg Fin.castSucc h⟩
        by_cases hi : i = j' <;> simp [heq, hi]
      simp only [f251Sum, hpre, f251Sum_delta r j' (fun i => f i.castSucc), hlast, ↓reduceIte]
      apply Fin.ext; simp [f251Add]

theorem tile251Mul_id_right {m r : Nat} (X : Tile251 m r) :
    tile251Mul X (tile251Id r) = X := by
  funext i j
  simp only [tile251Mul, tile251Id]
  have h : (fun t : Fin r => f251Mul (X i t) (if t = j then ⟨1, by decide⟩ else ⟨0, by decide⟩)) =
      (fun t : Fin r => if t = j then X i t else ⟨0, by decide⟩) := by
    funext t
    by_cases htj : t = j
    · simp only [htj, ↓reduceIte]; apply Fin.ext; simp [f251Mul]
    · simp only [htj, ↓reduceIte]; apply Fin.ext; simp [f251Mul]
  rw [h, f251Sum_delta]

/-- **Defense 2a (`defense2_fp251_invertible_tile_bijection`)**: Over prime `F_251`, for EVERY tile
    shape `m × r`, EVERY plaintext tile `Atile`, and EVERY invertible `r × r` block `ER` of `E_R`,
    the perturbed tile map `X ↦ Atile + X · ER` admits an exact two-sided inverse (hence is both
    injective and surjective — an exact uniform bijection with zero parity bias). -/
theorem defense2_fp251_invertible_tile_bijection {m r : Nat}
    (Atile : Tile251 m r) (ER ERInv : Tile251 r r)
    (hRight : tile251Mul ER ERInv = tile251Id r)
    (hLeft : tile251Mul ERInv ER = tile251Id r) :
    let enc := fun X : Tile251 m r => tile251Add Atile (tile251Mul X ER)
    let dec := fun Y : Tile251 m r => tile251Mul (tile251Sub Y Atile) ERInv
    (∀ X, dec (enc X) = X) ∧ (∀ Y, enc (dec Y) = Y) := by
  dsimp only
  constructor
  · intro X
    have hsub : tile251Sub (tile251Add Atile (tile251Mul X ER)) Atile = tile251Mul X ER := by
      funext i j; exact f251Add_sub_cancel (Atile i j) _
    rw [hsub, tile251Mul_assoc, hRight, tile251Mul_id_right]
  · intro Y
    rw [tile251Mul_assoc, hLeft, tile251Mul_id_right]
    funext i j; exact f251Sub_add_cancel (Atile i j) (Y i j)

def mCrit251 : Tile251 2 2
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨3, by decide⟩

def mCrit251Inv : Tile251 2 2
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨127, by decide⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨125, by decide⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨125, by decide⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨126, by decide⟩

private theorem fin2_cases {P : Fin 2 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (i : Fin 2) : P i := by
  rcases i with ⟨iv, hi⟩
  cases iv with
  | zero => exact h0
  | succ n =>
    cases n with
    | zero => exact h1
    | succ m => exact False.elim (by omega)

/-- **Defense 2b (`defense2_fp251_mCrit_invertible`)**: The EXACT SAME integer matrix `[[1, 1], [1, 3]]`
    that suffered 2-to-1 collisions and 100% LSB parity bias over `Z_256` is invertible over `F_251`
    (`det = 2`, `2⁻¹ ≡ 126 mod 251`), inducing an exact uniform bijection on every `m × 2` tile! -/
theorem defense2_fp251_mCrit_invertible :
    tile251Mul mCrit251 mCrit251Inv = tile251Id 2 ∧
    tile251Mul mCrit251Inv mCrit251 = tile251Id 2 := by
  have r00 : tile251Mul mCrit251 mCrit251Inv ⟨0, by decide⟩ ⟨0, by decide⟩ = tile251Id 2 ⟨0, by decide⟩ ⟨0, by decide⟩ := by decide
  have r01 : tile251Mul mCrit251 mCrit251Inv ⟨0, by decide⟩ ⟨1, by decide⟩ = tile251Id 2 ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
  have r10 : tile251Mul mCrit251 mCrit251Inv ⟨1, by decide⟩ ⟨0, by decide⟩ = tile251Id 2 ⟨1, by decide⟩ ⟨0, by decide⟩ := by decide
  have r11 : tile251Mul mCrit251 mCrit251Inv ⟨1, by decide⟩ ⟨1, by decide⟩ = tile251Id 2 ⟨1, by decide⟩ ⟨1, by decide⟩ := by decide
  have l00 : tile251Mul mCrit251Inv mCrit251 ⟨0, by decide⟩ ⟨0, by decide⟩ = tile251Id 2 ⟨0, by decide⟩ ⟨0, by decide⟩ := by decide
  have l01 : tile251Mul mCrit251Inv mCrit251 ⟨0, by decide⟩ ⟨1, by decide⟩ = tile251Id 2 ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
  have l10 : tile251Mul mCrit251Inv mCrit251 ⟨1, by decide⟩ ⟨0, by decide⟩ = tile251Id 2 ⟨1, by decide⟩ ⟨0, by decide⟩ := by decide
  have l11 : tile251Mul mCrit251Inv mCrit251 ⟨1, by decide⟩ ⟨1, by decide⟩ = tile251Id 2 ⟨1, by decide⟩ ⟨1, by decide⟩ := by decide
  exact ⟨funext fun i => funext fun j =>
           @fin2_cases (fun i' => tile251Mul mCrit251 mCrit251Inv i' j = tile251Id 2 i' j)
             (@fin2_cases (fun j' => tile251Mul mCrit251 mCrit251Inv ⟨0, by decide⟩ j' = tile251Id 2 ⟨0, by decide⟩ j') r00 r01 j)
             (@fin2_cases (fun j' => tile251Mul mCrit251 mCrit251Inv ⟨1, by decide⟩ j' = tile251Id 2 ⟨1, by decide⟩ j') r10 r11 j) i,
         funext fun i => funext fun j =>
           @fin2_cases (fun i' => tile251Mul mCrit251Inv mCrit251 i' j = tile251Id 2 i' j)
             (@fin2_cases (fun j' => tile251Mul mCrit251Inv mCrit251 ⟨0, by decide⟩ j' = tile251Id 2 ⟨0, by decide⟩ j') l00 l01 j)
             (@fin2_cases (fun j' => tile251Mul mCrit251Inv mCrit251 ⟨1, by decide⟩ j' = tile251Id 2 ⟨1, by decide⟩ j') l10 l11 j) i⟩


/-! ## Section 3: `Crites–Stewart` (`2025/2046`) Affine Line Counterexample vs Coset-Folded RS (`2601.10047`) -/

def finAll : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => finAll n (fun i => p i.castSucc) && p (Fin.last n)

def finAny : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p => finAny n (fun i => p i.castSucc) || p (Fin.last n)

def finCount : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p => finCount n (fun i => p i.castSucc) + (if p (Fin.last n) then 1 else 0)

theorem finAll_eq_true_iff : ∀ (n : Nat) (p : Fin n → Bool),
    finAll n p = true ↔ ∀ i : Fin n, p i = true
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, p => by
    simp only [finAll, Bool.and_eq_true, finAll_eq_true_iff n]
    constructor
    · rintro ⟨hpre, hlast⟩ i
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with hi | hi
      · have h : i = Fin.last n := Fin.ext hi; subst h; exact hlast
      · have h : (⟨i.val, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
        rw [← h]; exact hpre ⟨i.val, hi⟩
    · intro hall; exact ⟨fun i => hall i.castSucc, hall (Fin.last n)⟩

theorem finAny_eq_true_iff : ∀ (n : Nat) (p : Fin n → Bool),
    finAny n p = true ↔ ∃ i : Fin n, p i = true
  | 0, _ => by
    simp only [finAny]
    exact ⟨fun h => Bool.noConfusion h, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | n + 1, p => by
    simp only [finAny, Bool.or_eq_true, finAny_eq_true_iff n]
    constructor
    · rintro (⟨i, hi⟩ | hlast)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last n, hlast⟩
    · rintro ⟨i, hi⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with h | h
      · have heq : i = Fin.last n := Fin.ext h; subst heq; exact Or.inr hi
      · have heq : (⟨i.val, h⟩ : Fin n).castSucc = i := Fin.ext rfl
        rw [← heq] at hi; exact Or.inl ⟨⟨i.val, h⟩, hi⟩

theorem finCount_mono : ∀ (n : Nat) (p q : Fin n → Bool),
    (∀ i : Fin n, p i = true → q i = true) → finCount n p ≤ finCount n q
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, p, q, h => by
    simp only [finCount]
    have ih := finCount_mono n (fun i => p i.castSucc) (fun i => q i.castSucc) (fun i => h i.castSucc)
    have hlast := h (Fin.last n)
    cases hp : p (Fin.last n) <;> cases hq : q (Fin.last n)
    · simp; exact ih
    · simp; omega
    · exfalso; have := hlast hp; rw [hq] at this; cases this
    · simp; omega

abbrev F13 := Fin 13

def f13Add (a b : F13) : F13 := ⟨(a.val + b.val) % 13, Nat.mod_lt _ (by decide)⟩
def f13Sub (a b : F13) : F13 := ⟨(a.val + 13 - b.val) % 13, Nat.mod_lt _ (by decide)⟩
def f13Neg (a : F13) : F13 := ⟨(13 - a.val) % 13, Nat.mod_lt _ (by decide)⟩
def f13Mul (a b : F13) : F13 := ⟨(a.val * b.val) % 13, Nat.mod_lt _ (by decide)⟩

/-- Evaluation domain `D = [0, 1, 2, 4, 7] ⊂ F_13` (`n = 5` distinct elements) for `RS(F_13, D, k = 2)`. -/
def rsDom : Fin 5 → F13
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨7, by decide⟩

theorem rsDom_injective : ∀ i j : Fin 5, rsDom i = rsDom j → i = j := by
  have h : finAll 5 (fun i => finAll 5 (fun j => !(decide (rsDom i = rsDom j)) || decide (i = j))) = true := by
    decide
  intro i j hij
  have h1 := ((finAll_eq_true_iff 5 _).mp h) i
  have h2 := ((finAll_eq_true_iff 5 _).mp h1) j
  simp [hij] at h2
  exact h2

/-- Codeword of `RS(F_13, rsDom, k = 2)`: evaluations of `a + b · X` (`deg < 2`, rate `ρ = 2/5`). -/
def rsCodeword (a b : F13) : Fin 5 → F13 :=
  fun i => f13Add a (f13Mul b (rsDom i))

def rsHammingDist (u v : Fin 5 → F13) : Nat :=
  finCount 5 (fun i => !(decide (u i = v i)))

def InRsBall (w : Fin 5 → F13) (f : Nat) : Prop :=
  ∃ a b : F13, rsHammingDist w (rsCodeword a b) ≤ f

def inRsBallBool (w : Fin 5 → F13) (f : Nat) : Bool :=
  finAny 13 (fun a => finAny 13 (fun b => decide (rsHammingDist w (rsCodeword a b) ≤ f)))

theorem inRsBallBool_iff (w : Fin 5 → F13) (f : Nat) :
    inRsBallBool w f = true ↔ InRsBall w f := by
  simp only [inRsBallBool, InRsBall, finAny_eq_true_iff, decide_eq_true_eq]

/-- Correlated agreement of density `≥ minAgree / 5`: a single coordinate subset `S` of size
    `≥ minAgree` on which `u0` and `u1` simultaneously agree with `RS(F_13, rsDom, 2)` codewords. -/
def HasCorrelatedAgreement (u0 u1 : Fin 5 → F13) (minAgree : Nat) : Prop :=
  ∃ (S : Fin 5 → Bool) (a0 b0 a1 b1 : F13),
    minAgree ≤ finCount 5 S ∧
    ∀ i : Fin 5, S i = true → u0 i = rsCodeword a0 b0 i ∧ u1 i = rsCodeword a1 b1 i

/-- Shifted Crites–Stewart affine line `csLine z = csU0 + z · csU1` over `F_13`:
    `csU1(x) = x^2`, `csU0(x) = x^3 + 11 x^2` on `D = [0, 1, 2, 4, 7]`. -/
def csU1 : Fin 5 → F13 := fun i => f13Mul (rsDom i) (rsDom i)
def csU0 : Fin 5 → F13 :=
  fun i => f13Add (f13Mul (rsDom i) (csU1 i)) (f13Mul ⟨11, by decide⟩ (csU1 i))
def csLine (z : F13) : Fin 5 → F13 :=
  fun i => f13Add (csU0 i) (f13Mul z (csU1 i))

/-- **Attack 3 (`attack3_crites_stewart_unfolded_line_exceeds_n`)**:
    For `RS(F_13, D, k = 2)` (`n = 5`, error budget `f = 2`, relative radius `δ = 2/5`):
    1. `δ = 2/5` lies strictly above unique decoding (`2f = 4 > n - k = 3`), strictly above the
       Johnson bound `1 - √(k/n)` (`(n - f)^2 = 9 < k * n = 10`), and strictly below capacity (`f = 2 < n - k = 3`);
    2. Both `csU0` and `csU1` lie strictly outside radius `f = 2` from the code;
    3. `(csU0, csU1)` have **NO** correlated agreement on any `n - f = 3` coordinates;
    4. Yet **10 > n = 5** (`2n` out of `13`!) challenges `z ∈ F_13` satisfy `csLine z ∈ B(RS, 2)`! -/
theorem attack3_crites_stewart_unfolded_line_exceeds_n :
    let n := 5; let k := 2; let f := 2
    (2 * f > n - k ∧ (n - f) * (n - f) < k * n ∧ f < n - k) ∧
    (¬ InRsBall csU0 f ∧ ¬ InRsBall csU1 f) ∧
    (¬ HasCorrelatedAgreement csU0 csU1 (n - f)) ∧
    (finCount 13 (fun z => inRsBallBool (csLine z) f) = 10 ∧
      n < finCount 13 (fun z => inRsBallBool (csLine z) f) ∧
      ∀ z : F13, inRsBallBool (csLine z) f = true → InRsBall (csLine z) f) := by
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_⟩
  · constructor
    · intro h; have hb := (inRsBallBool_iff csU0 2).mpr h
      have hf : inRsBallBool csU0 2 = false := by decide
      rw [hf] at hb; cases hb
    · intro h; have hb := (inRsBallBool_iff csU1 2).mpr h
      have hf : inRsBallBool csU1 2 = false := by decide
      rw [hf] at hb; cases hb
  · rintro ⟨S, a0, b0, a1, b1, hcard, hagree⟩
    have hu1_bound : finAll 13 (fun a => finAll 13 (fun b =>
        decide (finCount 5 (fun i => decide (csU1 i = rsCodeword a b i)) ≤ 2))) = true := by decide
    have hb1 := ((finAll_eq_true_iff 13 _).mp (((finAll_eq_true_iff 13 _).mp hu1_bound) a1)) b1
    have hle2 : finCount 5 (fun i => decide (csU1 i = rsCodeword a1 b1 i)) ≤ 2 := of_decide_eq_true hb1
    have hmono : finCount 5 S ≤ finCount 5 (fun i => decide (csU1 i = rsCodeword a1 b1 i)) :=
      finCount_mono 5 S _ (fun i hi => decide_eq_true (hagree i hi).2)
    omega
  · refine ⟨by decide, by decide, fun z hz => (inRsBallBool_iff (csLine z) 2).mp hz⟩

/-- **Defense 3a (`defense3_unique_decoding_radius_safe`)**: Inside unique decoding (`f = 1`,
    `δ = 1/5 ≤ (1 - ρ)/2`), ZERO challenges `z ∈ F_13` bring `csLine z` within distance `1` of `RS`. -/
theorem defense3_unique_decoding_radius_safe :
    finCount 13 (fun z => inRsBallBool (csLine z) 1) = 0 ∧
    ∀ z : F13, ¬ InRsBall (csLine z) 1 := by
  have hall : finAll 13 (fun z => !(inRsBallBool (csLine z) 1)) = true := by decide
  refine ⟨by decide, fun z hz => ?_⟩
  have h1 := ((finAll_eq_true_iff 13 _).mp hall) z
  have h2 := (inRsBallBool_iff (csLine z) 1).mpr hz
  rw [h2] at h1; cases h1

theorem f13_no_zero_divisors (a b : F13) (hab : f13Mul a b = ⟨0, by decide⟩) :
    a = ⟨0, by decide⟩ ∨ b = ⟨0, by decide⟩ := by
  have hall : finAll 13 (fun x => finAll 13 (fun y =>
      !(decide (f13Mul x y = ⟨0, by decide⟩)) ||
      (decide (x = ⟨0, by decide⟩) || decide (y = ⟨0, by decide⟩)))) = true := by decide
  have hxy := ((finAll_eq_true_iff 13 _).mp (((finAll_eq_true_iff 13 _).mp hall) a)) b
  simp [hab] at hxy
  exact hxy

def evalPoly13 : List F13 → F13 → F13
  | [], _ => ⟨0, by decide⟩
  | c :: cs, x => f13Add c (f13Mul x (evalPoly13 cs x))

def divLinear13 : List F13 → F13 → List F13
  | [], _ => []
  | [_], _ => []
  | _ :: b :: cs, r => f13Add b (f13Mul r (evalPoly13 cs r)) :: divLinear13 (b :: cs) r

theorem f13Add_comm (a b : F13) : f13Add a b = f13Add b a := by
  apply Fin.ext; simp [f13Add, Nat.add_comm]

theorem f13Add_assoc (a b c : F13) : f13Add (f13Add a b) c = f13Add a (f13Add b c) := by
  apply Fin.ext; simp [f13Add]; omega

theorem f13Add_zero_right (a : F13) : f13Add a ⟨0, by decide⟩ = a := by
  apply Fin.ext; change (a.val + 0) % 13 = a.val; have := a.isLt; omega

theorem f13Add_zero_left (a : F13) : f13Add ⟨0, by decide⟩ a = a := by
  rw [f13Add_comm]; exact f13Add_zero_right a

theorem f13Mul_zero_right (a : F13) : f13Mul a ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  apply Fin.ext; change (a.val * 0) % 13 = 0; omega

theorem f13Mul_comm (a b : F13) : f13Mul a b = f13Mul b a := by
  apply Fin.ext; simp [f13Mul, Nat.mul_comm]

theorem f13Mul_assoc (a b c : F13) : f13Mul (f13Mul a b) c = f13Mul a (f13Mul b c) := by
  apply Fin.ext; simp only [f13Mul, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem f13Mul_add (a b c : F13) :
    f13Mul a (f13Add b c) = f13Add (f13Mul a b) (f13Mul a c) := by
  apply Fin.ext; simp only [f13Mul, f13Add, Nat.mul_mod_mod]; rw [← Nat.add_mod, ← Nat.mul_add]

theorem f13Add_mul (a b c : F13) :
    f13Mul (f13Add a b) c = f13Add (f13Mul a c) (f13Mul b c) := by
  apply Fin.ext; simp only [f13Mul, f13Add, Nat.mod_mul_mod]; rw [← Nat.add_mod, ← Nat.add_mul]

theorem f13Sub_add_cancel (x r : F13) : f13Add (f13Sub x r) r = x := by
  apply Fin.ext; change ((x.val + 13 - r.val) % 13 + r.val) % 13 = x.val
  have := x.isLt; have := r.isLt; omega

theorem f13Sub_eq_zero (a b : F13) (h : f13Sub a b = ⟨0, by decide⟩) : a = b := by
  apply Fin.ext
  have hv : (a.val + 13 - b.val) % 13 = 0 := congrArg Fin.val h
  have := a.isLt; have := b.isLt; omega

theorem evalPoly13_divLinear13 : ∀ (p : List F13) (r x : F13),
    evalPoly13 p x = f13Add (f13Mul (f13Sub x r) (evalPoly13 (divLinear13 p r) x)) (evalPoly13 p r)
  | [], _, _ => by apply Fin.ext; simp [evalPoly13, divLinear13, f13Add, f13Mul]
  | [c], r, x => by apply Fin.ext; simp [evalPoly13, divLinear13, f13Add, f13Mul]
  | c :: b :: cs, r, x => by
    have ih := evalPoly13_divLinear13 (b :: cs) r x
    have h_head : evalPoly13 (c :: b :: cs) x = f13Add c (f13Mul x (evalPoly13 (b :: cs) x)) := rfl
    rw [h_head, ih]
    simp only [divLinear13, evalPoly13]
    let u := evalPoly13 (divLinear13 (b :: cs) r) x
    let w := f13Add b (f13Mul r (evalPoly13 cs r))
    have h2 : f13Mul x (f13Mul (f13Sub x r) u) = f13Mul (f13Sub x r) (f13Mul x u) := by
      rw [← f13Mul_assoc, f13Mul_comm x (f13Sub x r), f13Mul_assoc]
    have h3 : f13Mul x w = f13Add (f13Mul (f13Sub x r) w) (f13Mul r w) := by
      conv => lhs; rw [← f13Sub_add_cancel x r]
      exact f13Add_mul (f13Sub x r) r w
    calc f13Add c (f13Mul x (f13Add (f13Mul (f13Sub x r) u) w))
      _ = f13Add c (f13Add (f13Mul (f13Sub x r) (f13Mul x u)) (f13Add (f13Mul (f13Sub x r) w) (f13Mul r w))) := by
          rw [f13Mul_add, h2, h3]
      _ = f13Add c (f13Add (f13Add (f13Mul (f13Sub x r) (f13Mul x u)) (f13Mul (f13Sub x r) w)) (f13Mul r w)) := by
          rw [← f13Add_assoc (f13Mul (f13Sub x r) (f13Mul x u))]
      _ = f13Add c (f13Add (f13Mul (f13Sub x r) (f13Add w (f13Mul x u))) (f13Mul r w)) := by
          rw [← f13Mul_add, f13Add_comm (f13Mul x u) w]
      _ = f13Add (f13Add c (f13Mul (f13Sub x r) (f13Add w (f13Mul x u)))) (f13Mul r w) := by
          rw [← f13Add_assoc c]
      _ = f13Add (f13Add (f13Mul (f13Sub x r) (f13Add w (f13Mul x u))) c) (f13Mul r w) := by
          rw [f13Add_comm c]
      _ = f13Add (f13Mul (f13Sub x r) (f13Add w (f13Mul x u))) (f13Add c (f13Mul r w)) := by
          rw [f13Add_assoc]

theorem divLinear13_length : ∀ (p : List F13) (r : F13),
    (divLinear13 p r).length = p.length - 1
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: b :: cs, r => by
    simp only [divLinear13, List.length_cons]
    rw [divLinear13_length (b :: cs) r]
    simp

/-- Over the field `F_13`, if `evalPoly13 p` vanishes on a `Nodup` list `rs` with `p.length ≤ rs.length`,
    then every coefficient of `p` is `0`. -/
theorem poly13_eq_zero_of_roots : ∀ (rs : List F13) (p : List F13),
    rs.Nodup → p.length ≤ rs.length → (∀ r ∈ rs, evalPoly13 p r = ⟨0, by decide⟩) →
    ∀ c ∈ p, c = ⟨0, by decide⟩
  | [], p, _, hlen, _, c, hc => by
    cases p with
    | nil => cases hc
    | cons _ _ => simp at hlen
  | r :: rs, p, hnd, hlen, hroots, c, hc => by
    cases p with
    | nil => cases hc
    | cons c0 tail =>
      cases tail with
      | nil =>
        have hr0 := hroots r (List.Mem.head rs)
        simp only [evalPoly13, f13Mul_zero_right, f13Add_zero_right] at hr0
        simp only [List.mem_singleton] at hc
        rw [hc, hr0]
      | cons c1 cs =>
        have ⟨hr_not_mem, hnd_rs⟩ := List.nodup_cons.mp hnd
        let q := divLinear13 (c0 :: c1 :: cs) r
        have hq_len : q.length ≤ rs.length := by
          dsimp only [q]
          rw [divLinear13_length]
          simp only [List.length_cons] at hlen ⊢
          omega
        have hr_zero : evalPoly13 (c0 :: c1 :: cs) r = ⟨0, by decide⟩ := hroots r (List.Mem.head rs)
        have hq_roots : ∀ x ∈ rs, evalPoly13 q x = ⟨0, by decide⟩ := by
          intro x hx
          have hx0 := hroots x (List.Mem.tail r hx)
          rw [evalPoly13_divLinear13 (c0 :: c1 :: cs) r x, hr_zero, f13Add_zero_right] at hx0
          rcases f13_no_zero_divisors _ _ hx0 with hxr | hqx
          · exfalso; exact hr_not_mem (f13Sub_eq_zero x r hxr ▸ hx)
          · exact hqx
        have hq_all0 := poly13_eq_zero_of_roots rs q hnd_rs hq_len hq_roots
        have hev0 : ∀ l : List F13, (∀ x ∈ l, x = (⟨0, by decide⟩ : F13)) →
            evalPoly13 l r = ⟨0, by decide⟩ := by
          intro l hl
          induction l with
          | nil => rfl
          | cons y ys ihys =>
            rw [evalPoly13, hl y (List.Mem.head ys), ihys (fun x hx => hl x (List.Mem.tail y hx)),
                f13Mul_zero_right, f13Add_zero_right]
        have htail0 : ∀ (a0 : F13) (t : List F13),
            (∀ d ∈ divLinear13 (a0 :: t) r, d = ⟨0, by decide⟩) →
            ∀ d ∈ t, d = ⟨0, by decide⟩ := by
          intro a0 t
          induction t generalizing a0 with
          | nil => intro _ _ hd; cases hd
          | cons b0 bs ihbs =>
            cases bs with
            | nil =>
              intro hdiv d hd
              have hb0 := hdiv (f13Add b0 (f13Mul r ⟨0, by decide⟩)) (List.Mem.head [])
              rw [f13Mul_zero_right, f13Add_zero_right] at hb0
              simp only [List.mem_singleton] at hd
              rw [hd, hb0]
            | cons b1 bs' =>
              intro hdiv d hd
              have hrest := ihbs b0 (fun x hx => hdiv x (List.Mem.tail _ hx))
              rcases List.mem_cons.mp hd with rfl | hmem
              · have hhead := hdiv (f13Add d (f13Mul r (evalPoly13 (b1 :: bs') r))) (List.Mem.head _)
                rw [hev0 (b1 :: bs') hrest, f13Mul_zero_right, f13Add_zero_right] at hhead
                exact hhead
              · exact hrest d hmem
        have hcs0 := htail0 c0 (c1 :: cs) hq_all0
        rcases List.mem_cons.mp hc with rfl | hcmem
        · rw [evalPoly13, hev0 (c1 :: cs) hcs0, f13Mul_zero_right, f13Add_zero_right] at hr_zero
          exact hr_zero
        · exact hcs0 c hcmem

/-- Five disjoint multiplicative coset blocks `(x, 2x mod 13)` in `F_13*` (`m = 2`, `10` distinct points). -/
def frsBlocks : Fin 5 → F13 × F13
  | ⟨0, _⟩ => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | ⟨1, _⟩ => (⟨4, by decide⟩, ⟨8, by decide⟩)
  | ⟨2, _⟩ => (⟨3, by decide⟩, ⟨6, by decide⟩)
  | ⟨3, _⟩ => (⟨12, by decide⟩, ⟨11, by decide⟩)
  | ⟨4, _⟩ => (⟨9, by decide⟩, ⟨5, by decide⟩)

def frsCodeword (c0 c1 c2 c3 : F13) (i : Fin 5) : F13 × F13 :=
  let b := frsBlocks i
  (evalPoly13 [c0, c1, c2, c3] b.1, evalPoly13 [c0, c1, c2, c3] b.2)

def frsLineScalar (z x : F13) : F13 :=
  evalPoly13 [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, z] x

def frsLine (z : F13) (i : Fin 5) : F13 × F13 :=
  let b := frsBlocks i
  (frsLineScalar z b.1, frsLineScalar z b.2)

theorem evalPoly13_zipAdd : ∀ (p q : List F13) (x : F13),
    p.length = q.length →
    evalPoly13 (List.zipWith f13Add p q) x = f13Add (evalPoly13 p x) (evalPoly13 q x)
  | [], [], _, _ => rfl
  | a :: as, b :: bs, x, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.zipWith_cons_cons, evalPoly13, evalPoly13_zipAdd as bs x hlen, f13Mul_add]
    calc f13Add (f13Add a b) (f13Add (f13Mul x (evalPoly13 as x)) (f13Mul x (evalPoly13 bs x)))
      _ = f13Add a (f13Add b (f13Add (f13Mul x (evalPoly13 as x)) (f13Mul x (evalPoly13 bs x)))) :=
          f13Add_assoc _ _ _
      _ = f13Add a (f13Add (f13Add b (f13Mul x (evalPoly13 as x))) (f13Mul x (evalPoly13 bs x))) := by
          rw [← f13Add_assoc b]
      _ = f13Add a (f13Add (f13Add (f13Mul x (evalPoly13 as x)) b) (f13Mul x (evalPoly13 bs x))) := by
          rw [f13Add_comm b]
      _ = f13Add a (f13Add (f13Mul x (evalPoly13 as x)) (f13Add b (f13Mul x (evalPoly13 bs x)))) := by
          rw [f13Add_assoc (f13Mul x (evalPoly13 as x))]
      _ = f13Add (f13Add a (f13Mul x (evalPoly13 as x))) (f13Add b (f13Mul x (evalPoly13 bs x))) :=
          (f13Add_assoc _ _ _).symm

/-- **Defense 3b (`defense3_folded_rs_eliminates_line_exceptions`, `Jeronimo–Liu–Rajpal 2601.10047`)**:
    Over `FRS(F_13, m = 2, N = 5, k = 4)` (exact same rate `ρ = 4/10 = 2/5` and relative block radius
    `δ = 2/5`, requiring `3`-block = `6`-point agreement), FOR ALL challenges `z ∈ F_13` and ALL
    codewords `(c0, c1, c2, c3)`, `frsLine z` (`x^4 + z x^5`) CANNOT agree on any 3 distinct blocks! -/
theorem defense3_folded_rs_eliminates_line_exceptions
    (z c0 c1 c2 c3 : F13) (i0 i1 i2 : Fin 5)
    (h01 : i0.val < i1.val) (h12 : i1.val < i2.val) :
    ¬ (frsLine z i0 = frsCodeword c0 c1 c2 c3 i0 ∧
       frsLine z i1 = frsCodeword c0 c1 c2 c3 i1 ∧
       frsLine z i2 = frsCodeword c0 c1 c2 c3 i2) := by
  rintro ⟨he0, he1, he2⟩
  let pts : List F13 := [(frsBlocks i0).1, (frsBlocks i0).2, (frsBlocks i1).1,
    (frsBlocks i1).2, (frsBlocks i2).1, (frsBlocks i2).2]
  have hnd_all : finAll 5 (fun a => finAll 5 (fun b => finAll 5 (fun c =>
      !(decide (a.val < b.val && b.val < c.val)) ||
      decide ([(frsBlocks a).1, (frsBlocks a).2, (frsBlocks b).1,
        (frsBlocks b).2, (frsBlocks c).1, (frsBlocks c).2].Nodup)))) = true := by decide
  have hnd : pts.Nodup := by
    have h := ((finAll_eq_true_iff 5 _).mp (((finAll_eq_true_iff 5 _).mp
      (((finAll_eq_true_iff 5 _).mp hnd_all) i0)) i1)) i2
    have hcond : decide (i0.val < i1.val && i1.val < i2.val) = true :=
      decide_eq_true (Bool.and_eq_true_iff.mpr ⟨decide_eq_true h01, decide_eq_true h12⟩)
    rw [hcond] at h
    exact of_decide_eq_true h
  let diff : List F13 := [f13Neg c0, f13Neg c1, f13Neg c2, f13Neg c3, ⟨1, by decide⟩, z]
  have hroot : ∀ x : F13, frsLineScalar z x = evalPoly13 [c0, c1, c2, c3] x →
      evalPoly13 diff x = ⟨0, by decide⟩ := by
    intro x heq
    let padC : List F13 := [c0, c1, c2, c3, ⟨0, by decide⟩, ⟨0, by decide⟩]
    have hpad : evalPoly13 padC x = evalPoly13 [c0, c1, c2, c3] x := by
      simp [padC, evalPoly13, f13Mul, f13Add]
    have hneg : ∀ a : F13, f13Add a (f13Neg a) = ⟨0, by decide⟩ := by
      intro a; apply Fin.ext; change (a.val + (13 - a.val) % 13) % 13 = 0; have := a.isLt; omega
    have hzip : List.zipWith f13Add padC diff =
        [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, z] := by
      simp only [padC, diff, List.zipWith_cons_cons, List.zipWith_nil_right, hneg, f13Add_zero_left]
    have hsum := evalPoly13_zipAdd padC diff x rfl
    rw [hzip, hpad, ← heq] at hsum
    change frsLineScalar z x = f13Add (frsLineScalar z x) (evalPoly13 diff x) at hsum
    have hv := congrArg Fin.val hsum
    simp only [f13Add] at hv
    have hs_lt := (frsLineScalar z x).isLt
    have hd_lt := (evalPoly13 diff x).isLt
    apply Fin.ext
    change (evalPoly13 diff x).val = 0
    omega
  have hpts_zero : ∀ r ∈ pts, evalPoly13 diff r = ⟨0, by decide⟩ := by
    intro r hr
    simp only [pts, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hroot _ (congrArg Prod.fst he0)
    · exact hroot _ (congrArg Prod.snd he0)
    · exact hroot _ (congrArg Prod.fst he1)
    · exact hroot _ (congrArg Prod.snd he1)
    · exact hroot _ (congrArg Prod.fst he2)
    · exact hroot _ (congrArg Prod.snd he2)
  have hlen6 : diff.length ≤ pts.length := by simp [diff, pts]
  have h1_zero := poly13_eq_zero_of_roots pts diff hnd hlen6 hpts_zero ⟨1, by decide⟩ (by simp [diff])
  cases h1_zero


/-! ## Section 4: `CKS26` (`2026/2546`) Scaling Bias & `Dumezy HEnbane` (`2026/1460`) Kernel Collapse -/

/-- `CKS26` (`ePrint 2026/2546`, Appendix A.2) BFV scaling remainder drift `ν(μ) = (q mod t) · μ`. -/
def nu_bias (q t mu : Nat) : Nat := (q % t) * mu

/-- Exact BFV scaling decomposition: `t · ⌊q / t⌋ · μ + ν_bias(q, t, μ) = q · μ`. -/
theorem attack4_cks26_scaling_identity (q t mu : Nat) :
    t * (q / t) * mu + nu_bias q t mu = q * mu := by
  calc t * (q / t) * mu + (q % t) * mu
    _ = (t * (q / t) + q % t) * mu := (Nat.add_mul _ _ _).symm
    _ = q * mu := by rw [Nat.div_add_mod]

/-- **Attack 4a & Defense 4a (`attack4_cks26_nu_bias_vanishes_iff_dvd`)**:
    The BFV zero-sum combination bias `nu_bias q t mu = (q % t) * mu` vanishes identically for
    all plaintexts `mu` **if and only if** `t ∣ q` (`r_t(q) = 0`). -/
theorem attack4_cks26_nu_bias_vanishes_iff_dvd (q t : Nat) :
    (∀ mu : Nat, nu_bias q t mu = 0) ↔ t ∣ q := by
  constructor
  · intro h
    have h1 := h 1
    simp only [nu_bias, Nat.mul_one] at h1
    exact Nat.dvd_of_mod_eq_zero h1
  · intro hdvd mu
    simp only [nu_bias, Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_mul]

/-- Concrete `#tooth`: at `q = 29, t = 5` (`5 ∤ 29`), summing `t = 5` noiseless encryptions keeps
    `μ = 0` inside the BFV correctness ball (`2 t · ν < q`) while pushing `μ = 1` outside it
    (`10 · 4 = 40 ≥ 29`, leaking `μ` to an IND-CPA-D decryption oracle), whereas `q = 30, t = 5`
    (`5 ∣ 30`) has zero drift for every `μ`! -/
#tooth tooth_cks26_imperfect_scaling_crosses_bfv_threshold :
    (2 * 5 * nu_bias 29 5 0 < 29 ∧ ¬ (2 * 5 * nu_bias 29 5 1 < 29)) ∧
    (∀ mu : Nat, 2 * 5 * nu_bias 30 5 mu < 30) := by
  refine ⟨by decide, fun mu => ?_⟩
  have hz : nu_bias 30 5 mu = 0 := (attack4_cks26_nu_bias_vanishes_iff_dvd 30 5).mpr ⟨6, rfl⟩ mu
  rw [hz]
  decide

/-- Minimal constructive group structure (`0` Mathlib imports). -/
structure GroupOps (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one

def IsGroupHom {G H : Type} (GP : GroupOps G) (HP : GroupOps H) (f : G → H) : Prop :=
  ∀ x y : G, f (GP.mul x y) = HP.mul (f x) (f y)

def IsSubgroup {G : Type} (GP : GroupOps G) (S : G → Prop) : Prop :=
  S GP.one ∧ (∀ a b : G, S a → S b → S (GP.mul a b)) ∧ (∀ a : G, S a → S (GP.inv a))

theorem hom_one {G H : Type} (GP : GroupOps G) (HP : GroupOps H)
    (f : G → H) (hf : IsGroupHom GP HP f) : f GP.one = HP.one := by
  have h1 : HP.mul (f GP.one) (f GP.one) = f GP.one := by
    rw [← hf GP.one GP.one, GP.one_mul]
  calc f GP.one
    _ = HP.mul HP.one (f GP.one) := (HP.one_mul _).symm
    _ = HP.mul (HP.mul (HP.inv (f GP.one)) (f GP.one)) (f GP.one) := by rw [HP.inv_mul_cancel]
    _ = HP.mul (HP.inv (f GP.one)) (HP.mul (f GP.one) (f GP.one)) := HP.mul_assoc _ _ _
    _ = HP.mul (HP.inv (f GP.one)) (f GP.one) := by rw [h1]
    _ = HP.one := HP.inv_mul_cancel _

theorem hom_inv {G H : Type} (GP : GroupOps G) (HP : GroupOps H)
    (f : G → H) (hf : IsGroupHom GP HP f) (x : G) : f (GP.inv x) = HP.inv (f x) := by
  calc f (GP.inv x)
    _ = HP.mul (f (GP.inv x)) HP.one := (HP.mul_one _).symm
    _ = HP.mul (f (GP.inv x)) (HP.mul (f x) (HP.inv (f x))) := by rw [HP.mul_inv_cancel]
    _ = HP.mul (HP.mul (f (GP.inv x)) (f x)) (HP.inv (f x)) := (HP.mul_assoc _ _ _).symm
    _ = HP.mul (f GP.one) (HP.inv (f x)) := by rw [← hf (GP.inv x) x, GP.inv_mul_cancel]
    _ = HP.inv (f x) := by rw [hom_one GP HP f hf, HP.one_mul]

/-- Transported zero-ciphertext subgroup `H_ψ = ψ(φ⁻¹(Λ))` (`Dumezy 2026/1460` §3.2). -/
def transportedZero {P T Q : Type} (φ : P → T) (Λ : T → Prop) (ψ : P → Q) (y : Q) : Prop :=
  ∃ l : P, Λ (φ l) ∧ ψ l = y

/-- **Attack 4b (`attack4_henbane_zero_test_iff_kernel_criterion`, `Dumezy HEnbane 2026/1460` Prop. 2)**:
    Let `φ : P → T` be the secret evaluation homomorphism with zero-masking subgroup `Λ ≤ T`,
    and let `Γ ⊆ P` be the union of ciphertext cosets (`φ⁻¹(Λ) ⊆ Γ` and `φ⁻¹(Λ) · Γ ⊆ Γ`).
    For ANY candidate homomorphism `ψ : P → Q` with `Λ' = ψ(φ⁻¹(Λ))`,
    `(∀ g ∈ Γ, ψ g ∈ Λ' ↔ φ g ∈ Λ)` holds **if and only if** `ker ψ ∩ Γ ⊆ φ⁻¹(Λ)`! -/
theorem attack4_henbane_zero_test_iff_kernel_criterion {P T Q : Type}
    (PP : GroupOps P) (TP : GroupOps T) (QP : GroupOps Q)
    (φ : P → T) (hφ : IsGroupHom PP TP φ)
    (ψ : P → Q) (hψ : IsGroupHom PP QP ψ)
    (Λ : T → Prop) (hΛ : IsSubgroup TP Λ)
    (Γ : P → Prop)
    (hΓ_left : ∀ l g : P, Λ (φ l) → Γ g → Γ (PP.mul l g)) :
    let Λ' := transportedZero φ Λ ψ
    (∀ g : P, Γ g → (Λ' (ψ g) ↔ Λ (φ g))) ↔
      (∀ k : P, Γ k → ψ k = QP.one → Λ (φ k)) := by
  dsimp only
  constructor
  · intro heq k hΓk hψk
    have h1_in_Λ' : transportedZero φ Λ ψ (ψ k) := by
      refine ⟨PP.one, ?_, ?_⟩
      · rw [hom_one PP TP φ hφ]; exact hΛ.1
      · rw [hom_one PP QP ψ hψ, hψk]
    exact (heq k hΓk).mp h1_in_Λ'
  · intro hker g hΓg
    constructor
    · rintro ⟨l, hφl, hψl⟩
      let k := PP.mul (PP.inv l) g
      have hφ_invl : Λ (φ (PP.inv l)) := by
        rw [hom_inv PP TP φ hφ l]; exact hΛ.2.2 (φ l) hφl
      have hΓk : Γ k := hΓ_left (PP.inv l) g hφ_invl hΓg
      have hψk : ψ k = QP.one := by
        dsimp only [k]
        rw [hψ (PP.inv l) g, hom_inv PP QP ψ hψ l, hψl, QP.inv_mul_cancel]
      have hφk : Λ (φ k) := hker k hΓk hψk
      have hg_eq : g = PP.mul l k := by
        dsimp only [k]
        rw [← PP.mul_assoc, PP.mul_inv_cancel, PP.one_mul]
      rw [hg_eq, hφ l k]
      exact hΛ.2.1 (φ l) (φ k) hφl hφk
    · intro hφg
      exact ⟨g, hφg, rfl⟩

/-- General subgroup-preimage equivalence for arbitrary target subgroup `Λ' ≤ Q`. -/
theorem attack4_henbane_preimage_equivalence {P T Q : Type}
    (Γ : P → Prop) (φ : P → T) (ψ : P → Q) (Λ : T → Prop) (Λ' : Q → Prop) :
    (∀ g : P, Γ g → (Λ' (ψ g) ↔ Λ (φ g))) ↔
      ((∀ g : P, Γ g → Λ (φ g) → Λ' (ψ g)) ∧ (∀ g : P, Γ g → Λ' (ψ g) → Λ (φ g))) :=
  ⟨fun h => ⟨fun g hg h1 => (h g hg).mpr h1, fun g hg h2 => (h g hg).mp h2⟩,
   fun ⟨h1, h2⟩ g hg => ⟨h2 g hg, h1 g hg⟩⟩

def klein4Ops : GroupOps (Bool × Bool) where
  mul x y := (xor x.1 y.1, xor x.2 y.2)
  one := (false, false)
  inv x := x
  mul_assoc a b c := by cases a; cases b; cases c; simp [Bool.bne_assoc]
  one_mul a := by cases a; simp
  mul_one a := by cases a; simp
  inv_mul_cancel a := by cases a; simp
  mul_inv_cancel a := by cases a; simp

def z2Ops : GroupOps Bool where
  mul := xor
  one := false
  inv x := x
  mul_assoc := Bool.bne_assoc
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide
  mul_inv_cancel := by decide

/-- Concrete `#tooth`: a **non-injective** quotient homomorphism `ψ : Z_2 × Z_2 → Z_2` (`ker ψ ≠ {1}`)
    still satisfies `ker ψ ∩ Γ ⊆ φ⁻¹(Λ)` and decrypts 100% of ciphertexts identically! -/
#tooth tooth_henbane_noninjective_hom_collapses_key :
    let φ : Bool × Bool → Bool × Bool := id
    let ψ : Bool × Bool → Bool := Prod.fst
    let Λ : Bool × Bool → Prop := fun x => x = (false, false)
    let Γ : Bool × Bool → Prop := fun x => x.2 = false
    (∃ k : Bool × Bool, k ≠ klein4Ops.one ∧ ψ k = z2Ops.one) ∧
    (∀ g : Bool × Bool, Γ g → (transportedZero φ Λ ψ (ψ g) ↔ Λ (φ g))) := by
  dsimp only
  refine ⟨⟨(false, true), by decide, rfl⟩, ?_⟩
  exact (attack4_henbane_zero_test_iff_kernel_criterion klein4Ops klein4Ops z2Ops
    id (fun _ _ => rfl) Prod.fst (fun _ _ => rfl)
    (fun x => x = (false, false))
    ⟨rfl, by rintro _ _ rfl rfl; rfl, by rintro _ rfl; rfl⟩
    (fun x => x.2 = false)
    (by rintro _ ⟨g1, g2⟩ rfl hg; simpa [klein4Ops] using hg)).mpr
    (by rintro ⟨k1, k2⟩ hk2 hk1; cases k1 <;> cases k2 <;> simp [z2Ops] at hk1 hk2 ⊢)

end Dsig.Attacks
