/-!
# Bivariate Gentry-Lee Trace Contraction, Traced-Axis HSS & Reversed-Column `M1`

Standalone zero-Mathlib mechanization of:
1. Finite summation combinators (`rangeSum`, `finSum`) and Fubini/indicator lemmas over `Int`.
2. Bivariate polynomial ring `R'_n = Z[X, Y]/(X^n + 1, Y^n + 1)` represented as `Mat n` for
   arbitrary `n : Nat`, with negacyclic actions `mulX`, `mulY`, `mulXInv`, `mulYInv`, and
   genuine multiplication-operator ring trace `traceMul`.
3. **Theorem 1 (`traceMul_eq_matmul_transpose`)**: `traceMul u v = U * Vᵀ` for all `n`.
4. **Theorem 2 (`traced_axis_hss_commutes`)**: `traceMul (mulY s u) v = traceMul u (mulYInv s v)`
   for all `n`, all secrets `s`, and all `u, v`, proved via universal negacyclic adjointness.
5. **Theorem 3 (`first_axis_hss_counterexample`)**: Constructive refutation at `n = 2` when the
   secret is placed on the first axis (`mulX`).
6. **Theorem 4 (`reversed_col_dual_readout` & `reversed_col_rank1_update`)**: Universal 1D
   reversed-column dual readout (`W * x` at `(i + 1) * d` and `Wᵀ * q` at `d * d + d - j`)
   and collision-free rank-1 outer product `P_bk * P_u = E_hat (bk ⊗ uᵀ)`.
-/

namespace Hfhss

/-! ## 1. Standalone Finite Sums over `Nat` Ranges and `Fin n` -/

/-- Sum `f 0 + f 1 + ... + f (n - 1)`. -/
def rangeSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => rangeSum n f + f n

/-- Sum over all `i : Fin n`. -/
def finSum {n : Nat} (f : Fin n → Int) : Int :=
  rangeSum n (fun k => if h : k < n then f ⟨k, h⟩ else 0)

theorem rangeSum_congr {n : Nat} {f g : Nat → Int} (h : ∀ k, k < n → f k = g k) :
    rangeSum n f = rangeSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rangeSum]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem rangeSum_zero (n : Nat) : rangeSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rangeSum, ih]

theorem rangeSum_eq_zero {n : Nat} {f : Nat → Int} (h : ∀ k, k < n → f k = 0) :
    rangeSum n f = 0 :=
  (rangeSum_congr h).trans (rangeSum_zero n)

theorem rangeSum_const (n : Nat) (c : Int) : rangeSum n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih =>
    simp only [rangeSum, ih]
    have : ((n + 1 : Nat) : Int) * c = (n : Int) * c + c := by
      rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    omega

theorem rangeSum_add (n : Nat) (f g : Nat → Int) :
    rangeSum n (fun k => f k + g k) = rangeSum n f + rangeSum n g := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih => simp only [rangeSum, ih]; omega

theorem rangeSum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    rangeSum n (fun k => c * f k) = c * rangeSum n f := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih => simp only [rangeSum, ih, Int.mul_add]

theorem rangeSum_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    rangeSum n (fun k => f k * c) = rangeSum n f * c := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih => simp only [rangeSum, ih, Int.add_mul]

theorem rangeSum_comm (m n : Nat) (f : Nat → Nat → Int) :
    rangeSum m (fun i => rangeSum n (fun j => f i j)) =
      rangeSum n (fun j => rangeSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp [rangeSum, rangeSum_zero]
  | succ m ih =>
    simp only [rangeSum, ih, ← rangeSum_add]

/-- Collapsing a `rangeSum` that vanishes outside a single index `k0 < n`. -/
theorem rangeSum_eq_single {n : Nat} (k0 : Nat) (hk0 : k0 < n) (f : Nat → Int)
    (hzero : ∀ k, k < n → k ≠ k0 → f k = 0) :
    rangeSum n f = f k0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [rangeSum]
    by_cases heq : k0 = n
    · subst heq
      have hz : rangeSum k0 f = 0 :=
        rangeSum_eq_zero (fun k hk => hzero k (by omega) (by omega))
      omega
    · have hk_lt : k0 < n := by omega
      rw [ih hk_lt (fun k hk hne => hzero k (by omega) hne), hzero n (by omega) (Ne.symm heq)]
      omega

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i : Fin n, f i = g i) :
    finSum f = finSum g := by
  unfold finSum
  apply rangeSum_congr
  intro k hk
  simp [hk, h ⟨k, hk⟩]

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => 0) = 0 := by
  unfold finSum
  apply rangeSum_eq_zero
  intro k hk; simp [hk]

theorem finSum_eq_zero {n : Nat} {f : Fin n → Int} (h : ∀ i : Fin n, f i = 0) :
    finSum f = 0 :=
  (finSum_congr h).trans (finSum_zero n)

theorem finSum_const {n : Nat} (c : Int) : finSum (fun _ : Fin n => c) = (n : Int) * c := by
  unfold finSum
  rw [rangeSum_congr (g := fun _ => c)]
  · exact rangeSum_const n c
  · intro k hk; simp [hk]

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  unfold finSum
  rw [← rangeSum_add]
  apply rangeSum_congr
  intro k hk
  simp [hk]

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  unfold finSum
  rw [← rangeSum_mul_left]
  apply rangeSum_congr
  intro k hk
  simp [hk]

theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  unfold finSum
  rw [← rangeSum_mul_right]
  apply rangeSum_congr
  intro k hk
  simp [hk]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j)) := by
  unfold finSum
  calc
    rangeSum m (fun i => if hi : i < m then rangeSum n (fun j => if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0)
      = rangeSum m (fun i => rangeSum n (fun j => if hi : i < m then if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0)) := by
        apply rangeSum_congr
        intro i hi
        simp [hi]
    _ = rangeSum n (fun j => rangeSum m (fun i => if hi : i < m then if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0)) :=
        rangeSum_comm m n _
    _ = rangeSum n (fun j => if hj : j < n then rangeSum m (fun i => if hi : i < m then f ⟨i, hi⟩ ⟨j, hj⟩ else 0) else 0) := by
        apply rangeSum_congr
        intro j hj
        simp [hj]

theorem finSum_eq_single {n : Nat} (i0 : Fin n) (f : Fin n → Int)
    (hzero : ∀ i : Fin n, i ≠ i0 → f i = 0) :
    finSum f = f i0 := by
  unfold finSum
  rw [rangeSum_eq_single i0.val i0.isLt]
  · simp [i0.isLt]
  · intro k hk hne
    simp only [hk, ↓reduceDIte]
    apply hzero
    intro heq
    exact hne (congrArg Fin.val heq)

/-! ## 2. Negacyclic Univariate & Bivariate Polynomial Rings `R'_n` -/

/-- Bivariate polynomial in `Z[X, Y]/(X^n + 1, Y^n + 1)` (equivalently an `n × n` integer matrix). -/
abbrev Mat (n : Nat) := Fin n → Fin n → Int

/-- Negacyclic polynomial multiplication in `Z[Z]/(Z^n + 1)`. -/
def mulNegacyclic {n : Nat} (a b : Fin n → Int) (i : Fin n) : Int :=
  finSum fun k : Fin n => finSum fun l : Fin n =>
    if k.val + l.val = i.val then a k * b l
    else if k.val + l.val = n + i.val then -(a k * b l)
    else 0

/-- Negacyclic conjugation automorphism `Z ↦ Z^{-1} = -Z^{n-1}` in `Z[Z]/(Z^n + 1)`. -/
def conjNegacyclic {n : Nat} (b : Fin n → Int) (l : Fin n) : Int :=
  if hl : l.val = 0 then b l
  else -b ⟨n - l.val, by have := l.isLt; omega⟩

/-- Conjugated negacyclic multiplication `b(Z) ↦ s(Z^{-1}) * b(Z) mod (Z^n + 1)`. -/
def mulNegacyclicInv {n : Nat} (s b : Fin n → Int) : Fin n → Int :=
  mulNegacyclic (conjNegacyclic s) b

/-- Univariate negacyclic action along the first axis `X` (`s(X) * u(X, Y)`). -/
def mulX {n : Nat} (s : Fin n → Int) (u : Mat n) : Mat n :=
  fun i k => mulNegacyclic s (fun i' => u i' k) i

/-- Conjugated univariate action along the first axis `X` (`s(X^{-1}) * u(X, Y)`). -/
def mulXInv {n : Nat} (s : Fin n → Int) (u : Mat n) : Mat n :=
  fun i k => mulNegacyclicInv s (fun i' => u i' k) i

/-- Univariate negacyclic action along the second (traced) axis `Y` (`s(Y) * u(X, Y)`). -/
def mulY {n : Nat} (s : Fin n → Int) (u : Mat n) : Mat n :=
  fun i k => mulNegacyclic s (u i) k

/-- Conjugated univariate action along the second (traced) axis `Y` (`s(Y^{-1}) * v(X, Y)`). -/
def mulYInv {n : Nat} (s : Fin n → Int) (v : Mat n) : Mat n :=
  fun j k => mulNegacyclicInv s (v j) k

/-- Standard monomial basis element `Z^r` in `Z[Z]/(Z^n + 1)`. -/
def basisNegacyclic {n : Nat} (r : Fin n) (m : Fin n) : Int :=
  if m = r then 1 else 0

/-- Genuine algebra trace `Tr_{Z[Z]/(Z^n+1) / Z}(p)` = matrix trace of multiplication by `p(Z)`. -/
def ringTraceNegacyclic {n : Nat} (p : Fin n → Int) : Int :=
  finSum fun r : Fin n => mulNegacyclic p (basisNegacyclic r) r

/-- Gentry-Lee normalized polynomial trace contraction `(1/n) Tr_Z(u(X, Z) * v(Y, Z^{-1}))`. -/
def traceMul {n : Nat} (u v : Mat n) : Mat n :=
  fun i j =>
    if 0 < n then
      ringTraceNegacyclic (mulNegacyclic (u i) (conjNegacyclic (v j))) / (n : Int)
    else 0

/-! ## 3. Universal Theorem 1: `traceMul` Equals Matrix-Transpose Multiplication `U * Vᵀ` -/

/-- Off-diagonal monomials `Z^k` (`k > 0`) are traceless, so `Tr_Z(p) = n * p_0`. -/
theorem ringTraceNegacyclic_eq_n_mul_zero {n : Nat} (p : Fin n → Int) (hn : 0 < n) :
    ringTraceNegacyclic p = (n : Int) * p ⟨0, hn⟩ := by
  unfold ringTraceNegacyclic
  have hdiag : ∀ r : Fin n, mulNegacyclic p (basisNegacyclic r) r = p ⟨0, hn⟩ := by
    intro r
    unfold mulNegacyclic basisNegacyclic
    rw [finSum_eq_single ⟨0, hn⟩]
    · rw [finSum_eq_single r]
      · simp
      · intro l hlr
        simp [hlr]
    · intro k hk0
      have hk_pos : k.val ≠ 0 := fun hv => hk0 (Fin.ext hv)
      apply finSum_eq_zero
      intro l
      by_cases hlr : l = r
      · subst hlr
        have hkn : k.val ≠ n := by have := k.isLt; omega
        simp [hk_pos, hkn]
      · simp [hlr]
  rw [finSum_congr hdiag, finSum_const]

/-- Constant term of `a(Z) * b(Z^{-1}) mod (Z^n + 1)` equals the inner product `∑ k, a_k * b_k`. -/
theorem mulNegacyclic_conj_zero {n : Nat} (a b : Fin n → Int) (hn : 0 < n) :
    mulNegacyclic a (conjNegacyclic b) ⟨0, hn⟩ = finSum (fun k : Fin n => a k * b k) := by
  have hn_ne : n ≠ 0 := by omega
  unfold mulNegacyclic
  apply finSum_congr
  intro k
  by_cases hk0 : k.val = 0
  · rw [finSum_eq_single ⟨0, hn⟩]
    · have hk_eq : k = ⟨0, hn⟩ := Fin.ext hk0
      subst hk_eq
      simp [conjNegacyclic]
    · intro l hl0
      have hlv : l.val ≠ 0 := fun hv => hl0 (Fin.ext hv)
      have hln : l.val ≠ n := by have := l.isLt; omega
      simp [hk0, hlv, hln]
  · let l0 : Fin n := ⟨n - k.val, by have := k.isLt; omega⟩
    rw [finSum_eq_single l0]
    · have h2 : k.val + l0.val = n := by dsimp [l0]; have := k.isLt; omega
      have hl0_ne : l0.val ≠ 0 := by dsimp [l0]; have := k.isLt; omega
      have hsub : (⟨n - l0.val, by have := l0.isLt; omega⟩ : Fin n) = k := by
        apply Fin.ext; dsimp [l0]; have := k.isLt; omega
      simp [h2, hn_ne, conjNegacyclic, hl0_ne, hsub, Int.mul_neg, Int.neg_neg]
    · intro l hne
      have hlv : l.val ≠ n - k.val := fun hv => hne (Fin.ext hv)
      have h2 : k.val + l.val ≠ n := by have := k.isLt; omega
      simp [hk0, h2]

/-- **Universal Theorem 1**: Gentry-Lee polynomial trace contraction computes `U * Vᵀ` for all `n`. -/
theorem traceMul_eq_matmul_transpose {n : Nat} (u v : Mat n) (i j : Fin n) :
    traceMul u v i j = finSum (fun k : Fin n => u i k * v j k) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  unfold traceMul
  simp only [hn, ↓reduceIte]
  rw [ringTraceNegacyclic_eq_n_mul_zero _ hn, mulNegacyclic_conj_zero _ _ hn]
  have hn_ne : (n : Int) ≠ 0 := by omega
  exact Int.mul_ediv_cancel_left _ hn_ne

/-! ## 4. Universal Theorem 2: Traced-Axis HSS Secret Commutation -/

/-- Universal adjointness of negacyclic convolution with `Z ↦ Z^{-1}` conjugation over `Fin n`. -/
theorem negacyclic_adjoint {n : Nat} (s a b : Fin n → Int) :
    finSum (fun z : Fin n => mulNegacyclic s a z * b z) =
      finSum (fun z : Fin n => a z * mulNegacyclicInv s b z) := by
  unfold mulNegacyclicInv mulNegacyclic
  have lhs_swap :
      finSum (fun z : Fin n =>
        (finSum fun k : Fin n => finSum fun l : Fin n =>
          if k.val + l.val = z.val then s k * a l
          else if k.val + l.val = n + z.val then -(s k * a l)
          else 0) * b z)
      = finSum (fun l : Fin n => finSum (fun z : Fin n =>
          finSum (fun k : Fin n =>
            if k.val + l.val = z.val then s k * a l * b z
            else if k.val + l.val = n + z.val then -(s k * a l * b z)
            else 0))) := by
    calc
      _ = finSum (fun z : Fin n => finSum (fun k : Fin n => finSum (fun l : Fin n =>
            (if k.val + l.val = z.val then s k * a l
             else if k.val + l.val = n + z.val then -(s k * a l)
             else 0) * b z))) := by
            apply finSum_congr; intro z
            rw [← finSum_mul_right]
            apply finSum_congr; intro k
            rw [← finSum_mul_right]
      _ = finSum (fun z : Fin n => finSum (fun l : Fin n => finSum (fun k : Fin n =>
            if k.val + l.val = z.val then s k * a l * b z
            else if k.val + l.val = n + z.val then -(s k * a l * b z)
            else 0))) := by
            apply finSum_congr; intro z
            rw [finSum_comm]
            apply finSum_congr; intro l
            apply finSum_congr; intro k
            split
            · rfl
            · split
              · rw [Int.neg_mul]
              · simp
      _ = _ := finSum_comm _
  have rhs_swap :
      finSum (fun l : Fin n =>
        a l * (finSum fun m : Fin n => finSum fun z : Fin n =>
          if m.val + z.val = l.val then conjNegacyclic s m * b z
          else if m.val + z.val = n + l.val then -(conjNegacyclic s m * b z)
          else 0))
      = finSum (fun l : Fin n => finSum (fun z : Fin n =>
          finSum (fun m : Fin n =>
            if m.val + z.val = l.val then a l * (conjNegacyclic s m * b z)
            else if m.val + z.val = n + l.val then -(a l * (conjNegacyclic s m * b z))
            else 0))) := by
    apply finSum_congr; intro l
    rw [← finSum_mul_left]
    calc
      finSum (fun m : Fin n => a l * finSum (fun z : Fin n =>
          if m.val + z.val = l.val then conjNegacyclic s m * b z
          else if m.val + z.val = n + l.val then -(conjNegacyclic s m * b z)
          else 0))
        = finSum (fun m : Fin n => finSum (fun z : Fin n =>
            if m.val + z.val = l.val then a l * (conjNegacyclic s m * b z)
            else if m.val + z.val = n + l.val then -(a l * (conjNegacyclic s m * b z))
            else 0)) := by
            apply finSum_congr; intro m
            rw [← finSum_mul_left]
            apply finSum_congr; intro z
            split
            · rfl
            · split
              · rw [Int.mul_neg]
              · simp
      _ = _ := finSum_comm _
  rw [lhs_swap, rhs_swap]
  apply finSum_congr; intro l
  apply finSum_congr; intro z
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le l.val) l.isLt
  have hn_ne : n ≠ 0 := by omega
  by_cases hlz_eq : l.val = z.val
  · rw [finSum_eq_single ⟨0, hn⟩, finSum_eq_single ⟨0, hn⟩]
    · simp [hlz_eq, conjNegacyclic, Int.mul_left_comm, Int.mul_comm]
    · intro m hm0
      have hmv : m.val ≠ 0 := fun hv => hm0 (Fin.ext hv)
      have h1 : m.val + z.val ≠ l.val := by omega
      have h2 : m.val + z.val ≠ n + l.val := by have := m.isLt; omega
      simp [h1, h2]
    · intro k hk0
      have hkv : k.val ≠ 0 := fun hv => hk0 (Fin.ext hv)
      have h1 : k.val + l.val ≠ z.val := by omega
      have h2 : k.val + l.val ≠ n + z.val := by have := k.isLt; omega
      simp [h1, h2]
  · by_cases hlz_lt : l.val < z.val
    · let k0 : Fin n := ⟨z.val - l.val, by have := z.isLt; omega⟩
      let m0 : Fin n := ⟨n + l.val - z.val, by have := z.isLt; omega⟩
      rw [finSum_eq_single k0, finSum_eq_single m0]
      · have hk1 : k0.val + l.val = z.val := by dsimp [k0]; omega
        have hm2 : m0.val + z.val = n + l.val := by dsimp [m0]; have := z.isLt; omega
        have hm_ne0 : m0.val ≠ 0 := by dsimp [m0]; have := z.isLt; omega
        have hsub : (⟨n - m0.val, by have := m0.isLt; omega⟩ : Fin n) = k0 := by
          apply Fin.ext; dsimp [m0, k0]; have := z.isLt; omega
        simp [hk1, hm2, hn_ne, conjNegacyclic, hm_ne0, hsub,
              Int.mul_neg, Int.neg_neg, Int.mul_left_comm, Int.mul_comm]
      · intro m hm_ne
        have hmv : m.val ≠ n + l.val - z.val := fun hv => hm_ne (Fin.ext hv)
        have h1 : m.val + z.val ≠ l.val := by omega
        have h2 : m.val + z.val ≠ n + l.val := by have := z.isLt; omega
        simp [h1, h2]
      · intro k hk_ne
        have hkv : k.val ≠ z.val - l.val := fun hv => hk_ne (Fin.ext hv)
        have h1 : k.val + l.val ≠ z.val := by omega
        have h2 : k.val + l.val ≠ n + z.val := by have := k.isLt; have := z.isLt; omega
        simp [h1, h2]
    · have hzl_lt : z.val < l.val := by omega
      let k0 : Fin n := ⟨n + z.val - l.val, by have := l.isLt; omega⟩
      let m0 : Fin n := ⟨l.val - z.val, by have := l.isLt; omega⟩
      rw [finSum_eq_single k0, finSum_eq_single m0]
      · have hk2 : k0.val + l.val = n + z.val := by dsimp [k0]; have := l.isLt; omega
        have hm1 : m0.val + z.val = l.val := by dsimp [m0]; omega
        have hm_ne0 : m0.val ≠ 0 := by dsimp [m0]; omega
        have hsub : (⟨n - m0.val, by have := m0.isLt; omega⟩ : Fin n) = k0 := by
          apply Fin.ext; dsimp [m0, k0]; have := l.isLt; omega
        simp [hk2, hm1, hn_ne, conjNegacyclic, hm_ne0, hsub,
              Int.mul_neg, Int.mul_left_comm, Int.mul_comm]
      · intro m hm_ne
        have hmv : m.val ≠ l.val - z.val := fun hv => hm_ne (Fin.ext hv)
        have h1 : m.val + z.val ≠ l.val := by omega
        have h2 : m.val + z.val ≠ n + l.val := by have := m.isLt; have := l.isLt; omega
        simp [h1, h2]
      · intro k hk_ne
        have hkv : k.val ≠ n + z.val - l.val := fun hv => hk_ne (Fin.ext hv)
        have h1 : k.val + l.val ≠ z.val := by omega
        have h2 : k.val + l.val ≠ n + z.val := by have := l.isLt; omega
        simp [h1, h2]

/-- **Universal Theorem 2**: Traced-axis univariate HSS secret `s` commutes across `traceMul`. -/
theorem traced_axis_hss_commutes {n : Nat} (s : Fin n → Int) (u v : Mat n) :
    traceMul (mulY s u) v = traceMul u (mulYInv s v) := by
  funext i j
  rw [traceMul_eq_matmul_transpose, traceMul_eq_matmul_transpose]
  exact negacyclic_adjoint s (u i) (v j)

/-! ## 5. Theorem 3: First-Axis Secret Placement Fails (`n = 2` Counterexample) -/

/-- **Theorem 3**: Placing the HSS secret on the untraced first axis `mulX` fails to commute. -/
theorem first_axis_hss_counterexample :
    ∃ (s : Fin 2 → Int) (u v : Mat 2),
      traceMul (mulX s u) v ≠ traceMul u (mulXInv s v) := by
  let s : Fin 2 → Int := fun i => if i.val = 1 then 1 else 0
  let u : Mat 2 := fun i k => if i.val = 0 ∧ k.val = 0 then 1 else 0
  let v : Mat 2 := fun j k => if j.val = 0 ∧ k.val = 0 then 1 else 0
  refine ⟨s, u, v, ?_⟩
  intro heq
  have h10 := congrFun (congrFun heq ⟨1, by omega⟩) ⟨0, by omega⟩
  rw [traceMul_eq_matmul_transpose, traceMul_eq_matmul_transpose] at h10
  simp [finSum, rangeSum, mulX, mulXInv, mulNegacyclicInv, mulNegacyclic, conjNegacyclic, s, u, v] at h10

/-! ## 6. Universal Theorem 4: Reversed-Column `M1` Dual Readout & Rank-1 Outer Product -/

/-- Univariate polynomial in `Z[X]` represented by its finitely-supported coefficient function. -/
abbrev Poly1D := Nat → Int

/-- Exact Cauchy convolution `(f * g)_m = ∑_{a = 0}^m f_a * g_{m - a}` in `Z[X]`. -/
def polyMul1D (f g : Poly1D) (m : Nat) : Int :=
  rangeSum (m + 1) (fun a => f a * g (m - a))

/-- Reversed-column matrix embedding `E_hat(W)(X) = ∑_{i,j < d} W_{i,j} X^{(i + 1)d - j}`. -/
def E_hat {d : Nat} (W : Mat d) (m : Nat) : Int :=
  finSum fun i : Fin d => finSum fun j : Fin d =>
    if (i.val + 1) * d - j.val = m then W i j else 0

/-- Forward-readout vector polynomial `P_x(X) = ∑_{j < d} x_j X^j`. -/
def P_x {d : Nat} (x : Fin d → Int) (m : Nat) : Int :=
  if h : m < d then x ⟨m, h⟩ else 0

/-- Transpose-readout query polynomial `Q_q(X) = ∑_{i < d} q_i X^{(d - i) d}`. -/
def Q_q {d : Nat} (q : Fin d → Int) (m : Nat) : Int :=
  finSum fun i : Fin d => if (d - i.val) * d = m then q i else 0

/-- Rank-1 outer-product left vector polynomial `P_bk(X) = ∑_{i < d} bk_i X^{i d + 1}`. -/
def P_bk {d : Nat} (bk : Fin d → Int) (m : Nat) : Int :=
  finSum fun i : Fin d => if i.val * d + 1 = m then bk i else 0

/-- Rank-1 outer-product right vector polynomial `P_u(X) = ∑_{j < d} u_j X^{d - 1 - j}`. -/
def P_u {d : Nat} (u : Fin d → Int) (m : Nat) : Int :=
  finSum fun j : Fin d => if d - 1 - j.val = m then u j else 0

/-- Rank-1 outer product matrix `(bk ⊗ uᵀ)_{i, j} = bk_i * u_j`. -/
def outerProd {d : Nat} (bk u : Fin d → Int) : Mat d :=
  fun i j => bk i * u j

private theorem rangeSum_finSum_comm {m d : Nat} (f : Nat → Fin d → Int) :
    rangeSum m (fun a => finSum (fun i => f a i)) =
      finSum (fun i => rangeSum m (fun a => f a i)) := by
  unfold finSum
  rw [rangeSum_comm]
  apply rangeSum_congr
  intro k hk
  simp [hk]

/-- Forward readout `(E_hat W * P_x x)` extracts `(W * x)_i` at exponent `(i + 1) * d`. -/
theorem reversed_col_forward_readout {d : Nat} (W : Mat d) (x : Fin d → Int) (i : Fin d) :
    polyMul1D (E_hat W) (P_x x) ((i.val + 1) * d) =
      finSum (fun j : Fin d => W i j * x j) := by
  let M := (i.val + 1) * d
  change polyMul1D (E_hat W) (P_x x) M = finSum (fun j : Fin d => W i j * x j)
  unfold polyMul1D E_hat
  have hswap :
      rangeSum (M + 1) (fun a =>
        (finSum fun i' : Fin d => finSum fun j : Fin d =>
          if (i'.val + 1) * d - j.val = a then W i' j else 0) * P_x x (M - a))
      = finSum (fun i' : Fin d => finSum (fun j : Fin d =>
          rangeSum (M + 1) (fun a =>
            if (i'.val + 1) * d - j.val = a then W i' j * P_x x (M - a) else 0))) := by
    calc
      _ = rangeSum (M + 1) (fun a => finSum (fun i' : Fin d => finSum (fun j : Fin d =>
            if (i'.val + 1) * d - j.val = a then W i' j * P_x x (M - a) else 0))) := by
            apply rangeSum_congr; intro a _
            rw [← finSum_mul_right]
            apply finSum_congr; intro i'
            rw [← finSum_mul_right]
            apply finSum_congr; intro j
            split <;> simp
      _ = finSum (fun i' : Fin d => rangeSum (M + 1) (fun a => finSum (fun j : Fin d =>
            if (i'.val + 1) * d - j.val = a then W i' j * P_x x (M - a) else 0))) :=
            rangeSum_finSum_comm _
      _ = _ := by
            apply finSum_congr; intro i'
            exact rangeSum_finSum_comm _
  rw [hswap]
  rw [finSum_eq_single i]
  · apply finSum_congr; intro j
    let a0 := (i.val + 1) * d - j.val
    have ha0_lt : a0 < M + 1 := by dsimp [a0, M]; omega
    rw [rangeSum_eq_single a0 ha0_lt]
    · have hsub : M - a0 = j.val := by
        have hjd : j.val < (i.val + 1) * d := by
          have : 1 * d ≤ (i.val + 1) * d := Nat.mul_le_mul_right d (by omega)
          have := j.isLt; omega
        dsimp [M, a0]; omega
      simp [a0, P_x, hsub, j.isLt]
    · intro a _ hne
      have : (i.val + 1) * d - j.val ≠ a := fun hv => hne hv.symm
      simp [this]
  · intro i' hi'
    have hiv : i'.val ≠ i.val := fun hv => hi' (Fin.ext hv)
    apply finSum_eq_zero
    intro j
    apply rangeSum_eq_zero
    intro a ha_lt
    by_cases ha_eq : (i'.val + 1) * d - j.val = a
    · simp only [ha_eq, ↓reduceIte]
      by_cases hlt_i : i'.val < i.val
      · have hmul_le : (i'.val + 1) * d ≤ i.val * d := Nat.mul_le_mul_right d (by omega)
        have hMa_ge : d ≤ M - a := by
          have : M = i.val * d + d := by dsimp [M]; rw [Nat.add_mul, Nat.one_mul]
          omega
        have hnot_lt : ¬ (M - a < d) := by omega
        simp [P_x, hnot_lt]
      · have hmul_ge : (i.val + 2) * d ≤ (i'.val + 1) * d := Nat.mul_le_mul_right d (by omega)
        have : (i.val + 2) * d = M + d := by
          calc
            (i.val + 2) * d = ((i.val + 1) + 1) * d := rfl
            _ = (i.val + 1) * d + 1 * d := Nat.add_mul _ _ d
            _ = M + d := by dsimp [M]; rw [Nat.one_mul]
        have := j.isLt
        omega
    · simp [ha_eq]

/-- Transpose readout `(E_hat W * Q_q q)` extracts `(Wᵀ * q)_j` at exponent `d * d + d - j`. -/
theorem reversed_col_transpose_readout {d : Nat} (W : Mat d) (q : Fin d → Int) (j : Fin d) :
    polyMul1D (E_hat W) (Q_q q) (d * d + d - j.val) =
      finSum (fun i : Fin d => W i j * q i) := by
  let M := d * d + d - j.val
  change polyMul1D (E_hat W) (Q_q q) M = finSum (fun i : Fin d => W i j * q i)
  unfold polyMul1D E_hat Q_q
  have hswap :
      rangeSum (M + 1) (fun a =>
        (finSum fun i' : Fin d => finSum fun j' : Fin d =>
          if (i'.val + 1) * d - j'.val = a then W i' j' else 0) *
        (finSum fun i : Fin d => if (d - i.val) * d = M - a then q i else 0))
      = finSum (fun i : Fin d => finSum (fun i' : Fin d => finSum (fun j' : Fin d =>
          rangeSum (M + 1) (fun a =>
            if (i'.val + 1) * d - j'.val = a ∧ (d - i.val) * d = M - a then W i' j' * q i else 0)))) := by
    calc
      _ = rangeSum (M + 1) (fun a => finSum (fun i : Fin d => finSum (fun i' : Fin d => finSum (fun j' : Fin d =>
            if (i'.val + 1) * d - j'.val = a ∧ (d - i.val) * d = M - a then W i' j' * q i else 0)))) := by
            apply rangeSum_congr; intro a _
            rw [← finSum_mul_left]
            apply finSum_congr; intro i
            rw [← finSum_mul_right]
            apply finSum_congr; intro i'
            rw [← finSum_mul_right]
            apply finSum_congr; intro j'
            by_cases h1 : (i'.val + 1) * d - j'.val = a <;>
              by_cases h2 : (d - i.val) * d = M - a <;>
              simp [h1, h2]
      _ = finSum (fun i : Fin d => rangeSum (M + 1) (fun a => finSum (fun i' : Fin d => finSum (fun j' : Fin d =>
            if (i'.val + 1) * d - j'.val = a ∧ (d - i.val) * d = M - a then W i' j' * q i else 0)))) :=
            rangeSum_finSum_comm _
      _ = _ := by
            apply finSum_congr; intro i
            rw [rangeSum_finSum_comm]
            apply finSum_congr; intro i'
            exact rangeSum_finSum_comm _
  rw [hswap]
  apply finSum_congr; intro i
  rw [finSum_eq_single i]
  · rw [finSum_eq_single j]
    · let a0 := (i.val + 1) * d - j.val
      have hj_le : j.val < (i.val + 1) * d := by
        have : 1 * d ≤ (i.val + 1) * d := Nat.mul_le_mul_right d (by omega)
        have := j.isLt; omega
      have hsum_eq : a0 + (d - i.val) * d = M := by
        have hadd : (i.val + 1) * d + (d - i.val) * d = d * d + d := by
          calc
            (i.val + 1) * d + (d - i.val) * d = ((i.val + 1) + (d - i.val)) * d := (Nat.add_mul _ _ d).symm
            _ = (d + 1) * d := by congr 1; have := i.isLt; omega
            _ = d * d + d := by rw [Nat.add_mul, Nat.one_mul]
        dsimp [a0, M]; omega
      have ha0_lt : a0 < M + 1 := by omega
      rw [rangeSum_eq_single a0 ha0_lt]
      · have h2 : (d - i.val) * d = M - a0 := by omega
        simp [a0, h2]
      · intro a _ hne
        have : ¬ ((i.val + 1) * d - j.val = a ∧ (d - i.val) * d = M - a) := by
          rintro ⟨h1, _⟩; exact hne h1.symm
        simp [this]
    · intro j' hj'
      have hjv : j'.val ≠ j.val := fun hv => hj' (Fin.ext hv)
      apply rangeSum_eq_zero
      intro a ha_lt
      have hnot : ¬ ((i.val + 1) * d - j'.val = a ∧ (d - i.val) * d = M - a) := by
        rintro ⟨h1, h2⟩
        have hj'_le : j'.val < (i.val + 1) * d := by
          have : 1 * d ≤ (i.val + 1) * d := Nat.mul_le_mul_right d (by omega)
          have := j'.isLt; omega
        have hadd : (i.val + 1) * d + (d - i.val) * d = d * d + d := by
          calc
            (i.val + 1) * d + (d - i.val) * d = ((i.val + 1) + (d - i.val)) * d := (Nat.add_mul _ _ d).symm
            _ = (d + 1) * d := by congr 1; have := i.isLt; omega
            _ = d * d + d := by rw [Nat.add_mul, Nat.one_mul]
        dsimp [M] at ha_lt h2
        have := j.isLt
        omega
      simp [hnot]
  · intro i' hi'
    have hiv : i'.val ≠ i.val := fun hv => hi' (Fin.ext hv)
    apply finSum_eq_zero
    intro j'
    apply rangeSum_eq_zero
    intro a ha_lt
    have hnot : ¬ ((i'.val + 1) * d - j'.val = a ∧ (d - i.val) * d = M - a) := by
      rintro ⟨h1, h2⟩
      have hj'_le : j'.val < (i'.val + 1) * d := by
        have : 1 * d ≤ (i'.val + 1) * d := Nat.mul_le_mul_right d (by omega)
        have := j'.isLt; omega
      dsimp [M] at ha_lt h2
      have := i.isLt; have := i'.isLt; have := j.isLt; have := j'.isLt
      by_cases hlt : i'.val < i.val
      · have hle_k : (i'.val + 1) + (d - i.val) ≤ d := by omega
        have hmul_le : ((i'.val + 1) + (d - i.val)) * d ≤ d * d := Nat.mul_le_mul_right d hle_k
        rw [Nat.add_mul] at hmul_le
        omega
      · have hge_k : d + 2 ≤ (i'.val + 1) + (d - i.val) := by omega
        have hmul_ge : (d + 2) * d ≤ ((i'.val + 1) + (d - i.val)) * d := Nat.mul_le_mul_right d hge_k
        rw [Nat.add_mul, Nat.add_mul] at hmul_ge
        omega
    simp [hnot]

/-- **Universal Theorem 4a (`reversed_col_dual_readout`)**: Simultaneous `W * x` and `Wᵀ * q` extraction. -/
theorem reversed_col_dual_readout {d : Nat} (W : Mat d) (x q : Fin d → Int) :
    (∀ i : Fin d, polyMul1D (E_hat W) (P_x x) ((i.val + 1) * d) = finSum (fun j : Fin d => W i j * x j)) ∧
    (∀ j : Fin d, polyMul1D (E_hat W) (Q_q q) (d * d + d - j.val) = finSum (fun i : Fin d => W i j * q i)) :=
  ⟨reversed_col_forward_readout W x, reversed_col_transpose_readout W q⟩

/-- **Universal Theorem 4b (`reversed_col_rank1_update`)**: `P_bk * P_u = E_hat (bk ⊗ uᵀ)` with zero off-grid interference. -/
theorem reversed_col_rank1_update {d : Nat} (bk u : Fin d → Int) :
    polyMul1D (P_bk bk) (P_u u) = E_hat (outerProd bk u) ∧
    (∀ m : Nat, (m = 0 ∨ d * d < m) → polyMul1D (P_bk bk) (P_u u) m = 0) := by
  have heq : ∀ m : Nat, polyMul1D (P_bk bk) (P_u u) m = E_hat (outerProd bk u) m := by
    intro m
    unfold polyMul1D P_bk P_u E_hat outerProd
    have hswap :
        rangeSum (m + 1) (fun a =>
          (finSum fun i : Fin d => if i.val * d + 1 = a then bk i else 0) *
          (finSum fun j : Fin d => if d - 1 - j.val = m - a then u j else 0))
        = finSum (fun i : Fin d => finSum (fun j : Fin d =>
            rangeSum (m + 1) (fun a =>
              if i.val * d + 1 = a ∧ d - 1 - j.val = m - a then bk i * u j else 0))) := by
      calc
        _ = rangeSum (m + 1) (fun a => finSum (fun i : Fin d => finSum (fun j : Fin d =>
              if i.val * d + 1 = a ∧ d - 1 - j.val = m - a then bk i * u j else 0))) := by
              apply rangeSum_congr; intro a _
              rw [← finSum_mul_right]
              apply finSum_congr; intro i
              rw [← finSum_mul_left]
              apply finSum_congr; intro j
              by_cases h1 : i.val * d + 1 = a <;>
                by_cases h2 : d - 1 - j.val = m - a <;>
                simp [h1, h2]
        _ = finSum (fun i : Fin d => rangeSum (m + 1) (fun a => finSum (fun j : Fin d =>
              if i.val * d + 1 = a ∧ d - 1 - j.val = m - a then bk i * u j else 0))) :=
              rangeSum_finSum_comm _
        _ = _ := by
              apply finSum_congr; intro i
              exact rangeSum_finSum_comm _
    rw [hswap]
    apply finSum_congr; intro i
    apply finSum_congr; intro j
    have hid_sum : (i.val * d + 1) + (d - 1 - j.val) = (i.val + 1) * d - j.val := by
      have h1 : (i.val + 1) * d = i.val * d + d := by rw [Nat.add_mul, Nat.one_mul]
      have := j.isLt; omega
    by_cases hm : (i.val + 1) * d - j.val = m
    · let a0 := i.val * d + 1
      have ha0_lt : a0 < m + 1 := by dsimp [a0]; omega
      rw [rangeSum_eq_single a0 ha0_lt]
      · have h2 : d - 1 - j.val = m - a0 := by dsimp [a0]; omega
        simp [a0, h2, hm]
      · intro a _ hne
        have : ¬ (i.val * d + 1 = a ∧ d - 1 - j.val = m - a) := by
          rintro ⟨h1, _⟩; exact hne h1.symm
        simp [this]
    · simp only [hm, ↓reduceIte]
      apply rangeSum_eq_zero
      intro a _
      have : ¬ (i.val * d + 1 = a ∧ d - 1 - j.val = m - a) := by
        rintro ⟨h1, h2⟩; omega
      simp [this]
  refine ⟨funext heq, ?_⟩
  intro m hm_off
  rw [heq m]
  unfold E_hat
  apply finSum_eq_zero
  intro i
  apply finSum_eq_zero
  intro j
  have h1 : 1 * d ≤ (i.val + 1) * d := Nat.mul_le_mul_right d (by omega)
  have h2 : (i.val + 1) * d ≤ d * d := Nat.mul_le_mul_right d (by have := i.isLt; omega)
  have hne : (i.val + 1) * d - j.val ≠ m := by have := j.isLt; omega
  simp [hne]

end Hfhss
