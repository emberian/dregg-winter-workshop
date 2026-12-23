import Dsig.Tactics.StdAxioms
/-!
# `Dsig.Crypto.TailExtraction` — the extraction loss of a JL-bounded fold in the exact-l2 tail

The tail of the retired `crates/dsig-lattice-pcs/src/tail.rs` (deleted; `outer_lab.rs` replaced
it) folds `z = sum_b x^(k_b) u_b` without decomposing, and bounds the committed input `u` by a JL projection. Given accepting transcripts,
the extractor has the committed blocks `u_b` (with `||u_b||_2 <= U_b` from the modular JL lemma) and
the accepted output `z` (with `||z||_2 <= Z`, checked by the verifier or by the next projection).
Both `z` and `sum_b x^(k_b) u_b` open the folded commitment, so their difference `w` is in the kernel
of the commitment matrix: it is either zero, or a Module-SIS solution. This file bounds its norm.

Elements are coefficient lifts in `Z[X] / (X^m - eps)`: `eps = -1, m = 64` for the shipped ring,
`eps = 1, m = 71` for `Phi_71` (the product of lifts in `Z[X] / (X^71 - 1)` reduces to the product in
`Z[X] / Phi_71`, and the Euclidean norm of a lift bounds the canonical norm of the element). Vectors
are `Nat → Int`, read on `[0, m)`; norms are kept squared and bounds are integers, so no square
roots appear.

* `minkowski`: `||a||^2 <= A^2`, `||b||^2 <= B^2` give `||a + b||^2 <= (A + B)^2`.
* `sq_shift`: a signed cyclic shift (multiplication by `X^j`) preserves the l2 norm.
* `young`: `||x * v||_2 <= ||x||_1 ||v||_2` for the signed cyclic product.
* `l1_conv_le`: `||x * y||_1 <= ||x||_1 ||y||_1`, so `||x^k||_1 <= ||x||_1^k`.
* `fold_residual_bound`: `||z - sum_b x^(k_b) u_b||_2 <= Z + sum_b L_b U_b` when
  `||x^(k_b)||_1 <= L_b`. With `U_b <= 16 B_in / sqrt 30` (JL) and `L_b = ||x||_1^(k_b)`, this is
  the norm `tail.rs`'s `sis_bound_sq` charges; the challenge enters only through `||x||_1`.
* `fold_residual_pow_bound`: the same with the powers computed by `cpow`, `L_b = L^(k_b)`.

`standard128_slb_union_bound` checks, in exact natural-number arithmetic, that the sum of every
`Standard128` soundness-error term of an `SLB1` / `SLBZ` opening is below `2^-128`; the per-term
bounds it adds up (Schwartz-Zippel degrees, set sizes, the JL lemma's `2^-128`) are stated there and
derived in the Rust doc of `ring71::slb_soundness_terms`, not mechanized here.

What this does not prove: the modular JL lemma (cited: [BS23, Lemma 2.2], from [GHL21]); the
extractor's rewinding; and the rounds before the tail, which keep the shipped protocol's
Vandermonde-relaxed extraction (every tail fold, the first included, has a projected input). For
`Phi_71` the norm here is the lift norm; `tail.rs` prices Module-SIS in that geometry.
-/

namespace Dsig.Crypto.TailExtraction

set_option autoImplicit false

/-! ## Finite sums -/

/-- `sum_(i < n) f i`. -/
def sumR : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

@[simp] theorem sumR_zero (f : Nat → Int) : sumR 0 f = 0 := rfl
@[simp] theorem sumR_succ (n : Nat) (f : Nat → Int) : sumR (n + 1) f = sumR n f + f n := rfl

theorem sumR_const_zero (n : Nat) : sumR n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  rw [← Int.natAbs_mul_self']
  exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem eq_zero_of_mul_self (a : Int) (h : a * a = 0) : a = 0 :=
  (Int.mul_eq_zero.mp h).elim id id

theorem sumR_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) : sumR n f = sumR n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumR_succ]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumR_add (n : Nat) (f g : Nat → Int) : sumR n (fun i => f i + g i) = sumR n f + sumR n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumR_succ, ih]; omega

theorem sumR_neg (n : Nat) (f : Nat → Int) : sumR n (fun i => -f i) = -sumR n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumR_succ, ih]; omega

theorem sumR_mul_left (n : Nat) (c : Int) (f : Nat → Int) : sumR n (fun i => c * f i) = c * sumR n f := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sumR_succ, ih, Int.mul_add]

theorem sumR_mul_right (n : Nat) (c : Int) (f : Nat → Int) : sumR n (fun i => f i * c) = sumR n f * c := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sumR_succ, ih, Int.add_mul]

theorem sumR_le (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i ≤ g i) : sumR n f ≤ sumR n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumR_succ]
    exact Int.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem sumR_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumR n f := by
  have := sumR_le n (fun _ => 0) f h
  rw [sumR_const_zero] at this
  exact this

/-- A nonnegative term is at most the sum. -/
theorem term_le_sumR (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) (k : Nat) (hk : k < n) :
    f k ≤ sumR n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumR_succ]
    by_cases hkn : k = n
    · subst hkn
      have := sumR_nonneg k f (fun i hi => h i (by omega))
      omega
    · have := ih (fun i hi => h i (by omega)) (by omega)
      have := h n (by omega)
      omega

/-- `sum_(i < a + b) f i = sum_(i < a) f i + sum_(i < b) f (a + i)`. -/
theorem sumR_split (a b : Nat) (f : Nat → Int) : sumR (a + b) f = sumR a f + sumR b (fun i => f (a + i)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, sumR_succ, ih, sumR_succ]
    omega

/-- Exchange of a double sum. -/
theorem sumR_comm (n m : Nat) (f : Nat → Nat → Int) :
    sumR n (fun i => sumR m (fun j => f i j)) = sumR m (fun j => sumR n (fun i => f i j)) := by
  induction n with
  | zero => simp only [sumR_zero]; exact (sumR_const_zero m).symm
  | succ n ih =>
    simp only [sumR_succ]
    rw [ih, sumR_add]

/-! ## Squared norms and inner products -/

/-- `||v||_2^2` over `[0, m)`. -/
def sq (m : Nat) (v : Nat → Int) : Int := sumR m (fun i => v i * v i)

/-- `<a, b>` over `[0, m)`. -/
def ip (m : Nat) (a b : Nat → Int) : Int := sumR m (fun i => a i * b i)

theorem sq_nonneg (m : Nat) (v : Nat → Int) : 0 ≤ sq m v :=
  sumR_nonneg m _ (fun i _ => mul_self_nonneg (v i))

theorem sq_add (m : Nat) (a b : Nat → Int) :
    sq m (fun i => a i + b i) = sq m a + sq m b + 2 * ip m a b := by
  unfold sq ip
  have : ∀ i, (a i + b i) * (a i + b i) = a i * a i + b i * b i + 2 * (a i * b i) := by
    intro i; simp only [Int.add_mul, Int.mul_add, Int.two_mul, Int.mul_comm (b i) (a i)]; omega
  rw [sumR_congr m _ _ (fun i _ => this i), sumR_add, sumR_add, sumR_mul_left]

theorem sq_smul (m : Nat) (c : Int) (v : Nat → Int) : sq m (fun i => c * v i) = c * c * sq m v := by
  unfold sq
  rw [← sumR_mul_left]
  apply sumR_congr
  intro i _
  simp only [Int.mul_assoc, Int.mul_left_comm (v i) c]

theorem sq_neg (m : Nat) (v : Nat → Int) : sq m (fun i => -v i) = sq m v := by
  unfold sq
  apply sumR_congr
  intro i _
  simp [Int.neg_mul_neg]

/-- `2 A B <a, b> <= B^2 ||a||^2 + A^2 ||b||^2`, from `||B a - A b||^2 >= 0`. -/
theorem two_mul_ip_le (m : Nat) (A B : Int) (a b : Nat → Int) :
    2 * (A * B) * ip m a b ≤ B * B * sq m a + A * A * sq m b := by
  have h := sq_nonneg m (fun i => B * a i + (-A) * b i)
  rw [sq_add, sq_smul, sq_smul] at h
  have hip : ip m (fun i => B * a i) (fun i => -A * b i) = -(A * B) * ip m a b := by
    unfold ip
    rw [← sumR_mul_left]
    apply sumR_congr
    intro i _
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_inj]
    simp only [Int.mul_assoc, Int.mul_left_comm (a i) A, Int.mul_left_comm B A]
  rw [hip] at h
  have hAA : -A * -A = A * A := Int.neg_mul_neg A A
  rw [hAA] at h
  have e : 2 * (-(A * B) * ip m a b) = -(2 * (A * B) * ip m a b) := by
    simp only [Int.neg_mul, Int.mul_neg, Int.mul_assoc]
  omega

/-- If `||a||^2 <= 0` the inner product with anything vanishes. -/
theorem ip_eq_zero_of_sq_nonpos (m : Nat) (a b : Nat → Int) (h : sq m a ≤ 0) : ip m a b = 0 := by
  unfold ip
  have hz : ∀ i, i < m → a i = 0 := by
    intro i hi
    have hle := term_le_sumR m (fun i => a i * a i) (fun i _ => mul_self_nonneg (a i)) i hi
    have h0 : a i * a i = 0 := by
      have := mul_self_nonneg (a i)
      unfold sq at h
      omega
    exact eq_zero_of_mul_self _ h0
  have : sumR m (fun i => a i * b i) = sumR m (fun _ => 0) := sumR_congr m _ _ (fun i hi => by simp [hz i hi])
  rw [this, sumR_const_zero]

/-- `<a, b> <= A B` when `||a|| <= A` and `||b|| <= B`. -/
theorem ip_le (m : Nat) (A B : Int) (a b : Nat → Int) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : sq m a ≤ A * A) (hb : sq m b ≤ B * B) : ip m a b ≤ A * B := by
  by_cases hA0 : A = 0
  · subst hA0
    have := ip_eq_zero_of_sq_nonpos m a b (by simpa using ha)
    simp [this]
  by_cases hB0 : B = 0
  · subst hB0
    have := ip_eq_zero_of_sq_nonpos m b a (by simpa using hb)
    have hc : ip m a b = ip m b a := by
      unfold ip; apply sumR_congr; intro i _; exact Int.mul_comm _ _
    simp [hc, this]
  have hpos : 0 < A * B := Int.mul_pos (by omega) (by omega)
  have key := two_mul_ip_le m A B a b
  have h1 : B * B * sq m a ≤ B * B * (A * A) := Int.mul_le_mul_of_nonneg_left ha (mul_self_nonneg B)
  have h2 : A * A * sq m b ≤ A * A * (B * B) := Int.mul_le_mul_of_nonneg_left hb (mul_self_nonneg A)
  have e : B * B * (A * A) + A * A * (B * B) = (2 * (A * B)) * (A * B) := by
    rw [show B * B * (A * A) = (A * B) * (A * B) by ac_rfl, show A * A * (B * B) = (A * B) * (A * B) by ac_rfl,
      Int.mul_assoc 2, Int.two_mul]
  have hlt : 2 * (A * B) * ip m a b ≤ (2 * (A * B)) * (A * B) := by omega
  exact Int.le_of_mul_le_mul_left hlt (by omega)

/-- Minkowski, squared: `||a + b||^2 <= (A + B)^2`. -/
theorem minkowski (m : Nat) (A B : Int) (a b : Nat → Int) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : sq m a ≤ A * A) (hb : sq m b ≤ B * B) : sq m (fun i => a i + b i) ≤ (A + B) * (A + B) := by
  rw [sq_add]
  have := ip_le m A B a b hA hB ha hb
  have e : (A + B) * (A + B) = A * A + B * B + 2 * (A * B) := by
    simp only [Int.add_mul, Int.mul_add, Int.two_mul, Int.mul_comm B A]; omega
  rw [e]
  omega

/-! ## Sums of vectors -/

/-- `sum_(j < n) w_j`, coordinatewise. -/
def vsum (n : Nat) (w : Nat → Nat → Int) : Nat → Int := fun i => sumR n (fun j => w j i)

theorem minkowski_sum (m n : Nat) (w : Nat → Nat → Int) (A : Nat → Int)
    (hA : ∀ j, j < n → 0 ≤ A j) (hw : ∀ j, j < n → sq m (w j) ≤ A j * A j) :
    sq m (vsum n w) ≤ sumR n A * sumR n A := by
  induction n with
  | zero =>
    unfold sq vsum
    simp only [sumR_zero, Int.mul_zero]
    exact Int.le_of_eq (sumR_const_zero m)
  | succ n ih =>
    have hs : vsum (n + 1) w = fun i => vsum n w i + w n i := by
      funext i; rfl
    rw [hs, sumR_succ]
    exact minkowski m _ _ _ _ (sumR_nonneg n A (fun j hj => hA j (by omega))) (hA n (by omega))
      (ih (fun j hj => hA j (by omega)) (fun j hj => hw j (by omega))) (hw n (by omega))

/-! ## The signed cyclic product -/

/-- Multiplication by `X^j` in `Z[X] / (X^m - eps)`, for `j < m`: coefficient `i` of `X^j v`. -/
def shift (m : Nat) (eps : Int) (j : Nat) (v : Nat → Int) : Nat → Int := fun i =>
  if j ≤ i then v (i - j) else eps * v (i + m - j)

/-- `sum_(i < m) phi (X^j v)_i = sum_(i < m) phi v_i` for an even `phi` and `eps = +-1`. -/
theorem sumR_shift (m : Nat) (eps : Int) (heps : eps = 1 ∨ eps = -1) (j : Nat) (hj : j < m) (v : Nat → Int)
    (phi : Int → Int) (hphi : ∀ t, phi (-t) = phi t) :
    sumR m (fun i => phi (shift m eps j v i)) = sumR m (fun i => phi (v i)) := by
  have hphi' : ∀ t, phi (eps * t) = phi t := by
    intro t; rcases heps with h | h <;> simp [h, hphi]
  have L : sumR m (fun i => phi (shift m eps j v i))
      = sumR j (fun i => phi (shift m eps j v i)) + sumR (m - j) (fun i => phi (shift m eps j v (j + i))) := by
    have := sumR_split j (m - j) (fun i => phi (shift m eps j v i))
    rwa [show j + (m - j) = m by omega] at this
  have R : sumR m (fun i => phi (v i))
      = sumR (m - j) (fun i => phi (v i)) + sumR j (fun i => phi (v (m - j + i))) := by
    have := sumR_split (m - j) j (fun i => phi (v i))
    rwa [show m - j + j = m by omega] at this
  -- The first `j` coefficients wrap: `(X^j v)_i = eps v_(i + m - j)` for `i < j`.
  have h1 : sumR j (fun i => phi (shift m eps j v i)) = sumR j (fun i => phi (v (m - j + i))) := by
    apply sumR_congr; intro i hi
    simp only [shift, show ¬ j ≤ i by omega, ite_false, hphi']
    congr 2; omega
  have h2 : sumR (m - j) (fun i => phi (shift m eps j v (j + i))) = sumR (m - j) (fun i => phi (v i)) := by
    apply sumR_congr; intro i _
    simp only [shift, show j ≤ j + i by omega, ite_true]
    congr 2; omega
  rw [L, R, h1, h2]
  omega

theorem sq_shift (m : Nat) (eps : Int) (heps : eps = 1 ∨ eps = -1) (j : Nat) (hj : j < m) (v : Nat → Int) :
    sq m (shift m eps j v) = sq m v :=
  sumR_shift m eps heps j hj v (fun t => t * t) (fun t => Int.neg_mul_neg t t)

/-- The product `x * v` in `Z[X] / (X^m - eps)`: `sum_(j < m) x_j X^j v`. -/
def conv (m : Nat) (eps : Int) (x v : Nat → Int) : Nat → Int :=
  vsum m (fun j i => x j * shift m eps j v i)

/-- `||x||_1` over `[0, m)`. -/
def l1 (m : Nat) (x : Nat → Int) : Int := sumR m (fun i => (x i).natAbs)

theorem l1_nonneg (m : Nat) (x : Nat → Int) : 0 ≤ l1 m x :=
  sumR_nonneg m _ (fun _ _ => Int.natCast_nonneg _)

/-- Young's inequality, squared: `||x * v||^2 <= (||x||_1 V)^2` when `||v||^2 <= V^2`. -/
theorem young (m : Nat) (eps : Int) (heps : eps = 1 ∨ eps = -1) (x v : Nat → Int) (V : Int) (hV : 0 ≤ V)
    (hv : sq m v ≤ V * V) : sq m (conv m eps x v) ≤ (l1 m x * V) * (l1 m x * V) := by
  have h := minkowski_sum m m (fun j i => x j * shift m eps j v i) (fun j => (x j).natAbs * V)
    (fun j _ => Int.mul_nonneg (Int.natCast_nonneg _) hV)
    (fun j hj => by
      show sq m (fun i => x j * shift m eps j v i) ≤ _
      rw [sq_smul, sq_shift m eps heps j hj]
      have ha : ((x j).natAbs : Int) * (x j).natAbs = x j * x j := Int.natAbs_mul_self' (x j)
      have e : ((x j).natAbs : Int) * V * ((x j).natAbs * V) = x j * x j * (V * V) := by
        rw [← ha]; simp only [Int.mul_assoc, Int.mul_left_comm V]
      rw [e]
      exact Int.mul_le_mul_of_nonneg_left hv (mul_self_nonneg _))
  unfold conv
  rw [sumR_mul_right] at h
  exact h

/-- `|sum f| <= sum |f|`. -/
theorem natAbs_sumR_le (n : Nat) (f : Nat → Int) : ((sumR n f).natAbs : Int) ≤ sumR n (fun i => (f i).natAbs) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sumR_succ]
    have := Int.natAbs_add_le (sumR n f) (f n)
    omega

/-- `||x * y||_1 <= ||x||_1 ||y||_1`. -/
theorem l1_conv_le (m : Nat) (eps : Int) (heps : eps = 1 ∨ eps = -1) (x y : Nat → Int) :
    l1 m (conv m eps x y) ≤ l1 m x * l1 m y := by
  unfold l1 conv vsum
  have step : ∀ i, (((sumR m (fun j => x j * shift m eps j y i))).natAbs : Int)
      ≤ sumR m (fun j => ((x j).natAbs : Int) * (shift m eps j y i).natAbs) := by
    intro i
    refine Int.le_trans (natAbs_sumR_le m _) (Int.le_of_eq ?_)
    apply sumR_congr; intro j _
    rw [Int.natAbs_mul]; simp
  refine Int.le_trans (sumR_le m _ _ (fun i _ => step i)) ?_
  rw [sumR_comm]
  refine Int.le_of_eq ?_
  rw [← sumR_mul_right]
  apply sumR_congr; intro j hj
  rw [sumR_mul_left]
  congr 1
  exact sumR_shift m eps heps j hj y (fun t => (t.natAbs : Int)) (fun t => by simp)

/-- `x^k` in `Z[X] / (X^m - eps)`. -/
def cpow (m : Nat) (eps : Int) (x : Nat → Int) : Nat → Nat → Int
  | 0 => fun i => if i = 0 then 1 else 0
  | k + 1 => conv m eps x (cpow m eps x k)

theorem l1_cpow_le (m : Nat) (hm : 0 < m) (eps : Int) (heps : eps = 1 ∨ eps = -1) (x : Nat → Int) (L : Int)
    (hx : l1 m x ≤ L) : ∀ k, l1 m (cpow m eps x k) ≤ L ^ k
  | 0 => by
    unfold l1 cpow
    have : sumR m (fun i => ((if i = 0 then (1 : Int) else 0).natAbs : Int)) = 1 := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_comm, sumR_split]
      have h0 : sumR m' (fun i => ((if 1 + i = 0 then (1 : Int) else 0).natAbs : Int)) = 0 := by
        clear hm hx
        induction m' with
        | zero => rfl
        | succ m' ih => simp only [sumR_succ, ih]; simp
      rw [h0]; rfl
    rw [this]; simp
  | k + 1 => by
    show l1 m (conv m eps x (cpow m eps x k)) ≤ L ^ (k + 1)
    refine Int.le_trans (l1_conv_le m eps heps x _) ?_
    rw [Int.pow_succ, Int.mul_comm (L ^ k) L]
    exact Int.mul_le_mul hx (l1_cpow_le m hm eps heps x L hx k) (l1_nonneg m _) (Int.le_trans (l1_nonneg m x) hx)

/-! ## The fold residual -/

/-- **The extraction loss of one fold.** If `||z|| <= Z`, `||u_b|| <= U_b` and `||p_b||_1 <= L_b`
for `b < a`, then `||z - sum_b p_b * u_b||_2 <= Z + sum_b L_b U_b`. Here `p_b = x^(k_b)`, `u_b` the
committed blocks bound by the JL projection, `z` the accepted fold output: the right-hand side is the
Module-SIS norm at which the two openings of the folded commitment must agree. -/
theorem fold_residual_bound (m : Nat) (eps : Int) (heps : eps = 1 ∨ eps = -1) (a : Nat)
    (z : Nat → Int) (p u : Nat → Nat → Int) (Z : Int) (U L : Nat → Int)
    (hZ0 : 0 ≤ Z) (hz : sq m z ≤ Z * Z)
    (hU0 : ∀ b, b < a → 0 ≤ U b) (hu : ∀ b, b < a → sq m (u b) ≤ U b * U b)
    (hp : ∀ b, b < a → l1 m (p b) ≤ L b) :
    sq m (fun i => z i - sumR a (fun b => conv m eps (p b) (u b) i))
      ≤ (Z + sumR a (fun b => L b * U b)) * (Z + sumR a (fun b => L b * U b)) := by
  -- The residual as one sum of `a + 1` vectors: `z`, then `-(p_b * u_b)`.
  let w : Nat → Nat → Int := fun j i => if j = 0 then z i else -conv m eps (p (j - 1)) (u (j - 1)) i
  let A : Nat → Int := fun j => if j = 0 then Z else L (j - 1) * U (j - 1)
  have hres : (fun i => z i - sumR a (fun b => conv m eps (p b) (u b) i)) = vsum (1 + a) w := by
    funext i
    unfold vsum
    rw [sumR_split]
    have e0 : sumR 1 (fun j => w j i) = z i := by simp [w]
    have e1 : sumR a (fun j => w (1 + j) i) = -sumR a (fun b => conv m eps (p b) (u b) i) := by
      rw [← sumR_neg]; apply sumR_congr; intro j _
      simp only [w, show 1 + j ≠ 0 by omega, ite_false, show 1 + j - 1 = j by omega]
    rw [e0, e1]; omega
  have hsum : sumR (1 + a) A = Z + sumR a (fun b => L b * U b) := by
    rw [sumR_split]
    have e0 : sumR 1 A = Z := by simp [A]
    have e1 : sumR a (fun j => A (1 + j)) = sumR a (fun b => L b * U b) := by
      apply sumR_congr; intro j _
      simp only [A, show 1 + j ≠ 0 by omega, ite_false, show 1 + j - 1 = j by omega]
    rw [e0, e1]
  rw [hres, ← hsum]
  apply minkowski_sum
  · intro j hj
    by_cases h0 : j = 0
    · simp [A, h0, hZ0]
    · simp only [A, h0, ↓reduceIte]
      have hL : 0 ≤ L (j - 1) := Int.le_trans (l1_nonneg m _) (hp (j - 1) (by omega))
      exact Int.mul_nonneg hL (hU0 (j - 1) (by omega))
  · intro j hj
    by_cases h0 : j = 0
    · simp only [w, A, h0, ↓reduceIte]
      exact hz
    · simp only [w, A, h0, ↓reduceIte]
      rw [sq_neg]
      have hb : j - 1 < a := by omega
      have hy := young m eps heps (p (j - 1)) (u (j - 1)) (U (j - 1)) (hU0 _ hb) (hu _ hb)
      have hl := hp _ hb
      have hl0 := l1_nonneg m (p (j - 1))
      have hU := hU0 _ hb
      have hmono : l1 m (p (j - 1)) * U (j - 1) ≤ L (j - 1) * U (j - 1) := Int.mul_le_mul_of_nonneg_right hl hU
      have hn : 0 ≤ l1 m (p (j - 1)) * U (j - 1) := Int.mul_nonneg hl0 hU
      exact Int.le_trans hy (Int.mul_le_mul hmono hmono hn (Int.le_trans hn hmono))

/-- `fold_residual_bound` for the fold `z = sum_b x^(a-1-b) u_b` of `lab.rs` / `tail.rs`, with the
powers computed in the ring and `||x||_1 <= L`: the loss is `Z + sum_b L^(a-1-b) U_b`. -/
theorem fold_residual_pow_bound (m : Nat) (hm : 0 < m) (eps : Int) (heps : eps = 1 ∨ eps = -1) (a : Nat)
    (x z : Nat → Int) (u : Nat → Nat → Int) (Z L : Int) (U : Nat → Int)
    (hZ0 : 0 ≤ Z) (hz : sq m z ≤ Z * Z) (hx : l1 m x ≤ L)
    (hU0 : ∀ b, b < a → 0 ≤ U b) (hu : ∀ b, b < a → sq m (u b) ≤ U b * U b) :
    sq m (fun i => z i - sumR a (fun b => conv m eps (cpow m eps x (a - 1 - b)) (u b) i))
      ≤ (Z + sumR a (fun b => L ^ (a - 1 - b) * U b)) * (Z + sumR a (fun b => L ^ (a - 1 - b) * U b)) :=
  fold_residual_bound m eps heps a z (fun b => cpow m eps x (a - 1 - b)) u Z U (fun b => L ^ (a - 1 - b))
    hZ0 hz hU0 hu (fun b _ => l1_cpow_le m hm eps heps x L hx (a - 1 - b))

/-! ## The tail's parameters

The arity-2 tail folds of `tail.rs` (`z = x u_0 + u_1`) with every block bound by the projection's
`U`: the loss is `Z + (L + 1) U`, where `L = 68` for the `Phi_71` challenges (34 coefficients in
`{+-1, +-2}`) and `L = 16` for the shipped ring's (16 coefficients `+-1`). `tail.rs`'s
`chal_weight(L, 2) = L + 1` is this factor. -/

theorem arity2_residual_bound (m : Nat) (hm : 0 < m) (eps : Int) (heps : eps = 1 ∨ eps = -1)
    (x z : Nat → Int) (u : Nat → Nat → Int) (Z L U : Int)
    (hZ0 : 0 ≤ Z) (hz : sq m z ≤ Z * Z) (hx : l1 m x ≤ L) (hU0 : 0 ≤ U)
    (hu : ∀ b, b < 2 → sq m (u b) ≤ U * U) :
    sq m (fun i => z i - sumR 2 (fun b => conv m eps (cpow m eps x (2 - 1 - b)) (u b) i))
      ≤ (Z + (L + 1) * U) * (Z + (L + 1) * U) := by
  have h := fold_residual_pow_bound m hm eps heps 2 x z u Z L (fun _ => U) hZ0 hz hx (fun _ _ => hU0) hu
  have e : sumR 2 (fun b => L ^ (2 - 1 - b) * U) = (L + 1) * U := by
    simp only [sumR_succ, sumR_zero, show 2 - 1 - 0 = 1 by rfl, show 2 - 1 - 1 = 0 by rfl, Int.pow_succ,
      Int.pow_zero, Int.one_mul, Int.add_mul]
    omega
  rw [e] at h
  exact h

/-! ## Outer-committed LaBRADOR Cauchy-Schwarz residual & pre-tail relaxed two-transcript binding

1. `outer_lab_fold_residual_bound`: when folding `a` blocks `u_0, ..., u_{a-1}` with `||u_b||_2 <= U_b`,
   total squared norm `sum_b U_b^2 <= U_tot^2`, and challenge `l_1` bounds `||c_b||_1 <= L_b` with
   `sum_b L_b^2 <= L_tot^2`, Cauchy-Schwarz (`ip_le`) tightens `fold_residual_bound` to
   `||z - sum_b c_b u_b||_2 <= Z + L_tot * U_tot`. This is the bound over `Z[X] / (X^m ± 1)`
   (`conv m eps`). The Rust `outer_lab::outer_lab_sis_bound_sq_for_tier` works modulo `Phi_71` and
   takes `L_b` to be the operator-norm ceiling there (`113` at `Everyday80`, `124` at
   `Standard128`), not `||c||_1 = 46`: `OuterLabSound.multi_ring_outer_lab_sis_bound` is that one.
2. `relaxed_two_transcript_binding_bound`: for the 2-tier `Ring71` PCS leaf matrix `A`, two
   relaxed openings `(d, f)` and `(d', f')` extracted from rewinding row challenge `c_k` satisfy
   `||d||_1, ||d'||_1 <= 2 L` and `||f||_2, ||f'||_2 <= 2 B_ext`, so their kernel difference
   `d' * f - d * f'` satisfies `||d' * f - d * f'||_2 <= 8 L B_ext` (the shape of `params.rs`'s
   `beta_a_sq = (8 * op2 * b_ext)^2`, whose `op2` is the `Phi_71` ceiling `113` or `124`).
3. `sisRankOk71`: the integer criterion of `ring71::sis_rank_ring71_for_tier` at `Everyday80`,
   `delta_0 <= 1.0045`. That root-Hermite factor is first reached by BKZ at `beta ~ 335`
   (`0.292 beta ~ 97.8` bits classical, `0.257 beta ~ 86.1` bits quantum Core-SVP), so this is the
   `Everyday80` tier, not a 128-bit tier. `sisRankOk71At` parameterises the target, and
   `sisRankOk71Standard128` checks `delta_0 <= 1.003409` (`beta ~ 499`, `0.257 * 499 ~ 128.2` bits
   quantum). -/

/-- **Cauchy-Schwarz block-fold residual bound.** If `sum_b L_b^2 <= L_tot^2` and
`sum_b U_b^2 <= U_tot^2`, then `||z - sum_b c_b u_b||_2^2 <= (Z + L_tot * U_tot)^2`. -/
theorem outer_lab_fold_residual_bound (m : Nat) (eps : Int) (heps : eps = 1 ∨ eps = -1) (a : Nat)
    (z : Nat → Int) (c u : Nat → Nat → Int) (Z L_tot U_tot : Int) (U L : Nat → Int)
    (hZ0 : 0 ≤ Z) (hz : sq m z ≤ Z * Z)
    (hLtot0 : 0 ≤ L_tot) (hUtot0 : 0 ≤ U_tot)
    (hL0 : ∀ b, b < a → 0 ≤ L b) (hc : ∀ b, b < a → l1 m (c b) ≤ L b)
    (hU0 : ∀ b, b < a → 0 ≤ U b) (hu : ∀ b, b < a → sq m (u b) ≤ U b * U b)
    (hLsq : sq a L ≤ L_tot * L_tot) (hUsq : sq a U ≤ U_tot * U_tot) :
    sq m (fun i => z i - sumR a (fun b => conv m eps (c b) (u b) i))
      ≤ (Z + L_tot * U_tot) * (Z + L_tot * U_tot) := by
  have hres := fold_residual_bound m eps heps a z c u Z U L hZ0 hz hU0 hu hc
  have hcs : sumR a (fun b => L b * U b) ≤ L_tot * U_tot :=
    ip_le a L_tot U_tot L U hLtot0 hUtot0 hLsq hUsq
  have hsum0 : 0 ≤ sumR a (fun b => L b * U b) :=
    sumR_nonneg a _ (fun b hb => Int.mul_nonneg (hL0 b hb) (hU0 b hb))
  have hmono : Z + sumR a (fun b => L b * U b) ≤ Z + L_tot * U_tot := by omega
  have hnn : 0 ≤ Z + sumR a (fun b => L b * U b) := by omega
  exact Int.le_trans hres (Int.mul_le_mul hmono hmono hnn (Int.le_trans hnn hmono))

/-- **Pre-tail relaxed two-transcript binding bound (`8 L B_ext`).**
Given two relaxed openings `(d, f)` and `(d', f')` of the same commitment `t_k = A s_k` with
`||d||_1, ||d'||_1 <= 2 L` and `||f||_2, ||f'||_2 <= 2 B`, their cross-multiplied kernel vector
`d' * f - d * f'` has squared Euclidean lift norm at most `(8 L B)^2`, independent of row count `m`. -/
theorem relaxed_two_transcript_binding_bound (m : Nat) (eps : Int) (heps : eps = 1 ∨ eps = -1)
    (d d' f f' : Nat → Int) (L B : Int)
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hd : l1 m d ≤ 2 * L) (hd' : l1 m d' ≤ 2 * L)
    (hf : sq m f ≤ (2 * B) * (2 * B)) (hf' : sq m f' ≤ (2 * B) * (2 * B)) :
    sq m (fun i => conv m eps d' f i - conv m eps d f' i)
      ≤ (8 * L * B) * (8 * L * B) := by
  have h2B : 0 ≤ 2 * B := by omega
  have h4LB : 0 ≤ 4 * L * B := Int.mul_nonneg (by omega) hB
  have h1 : sq m (conv m eps d' f) ≤ (4 * L * B) * (4 * L * B) := by
    have hy := young m eps heps d' f (2 * B) h2B hf
    have hmul : l1 m d' * (2 * B) ≤ (2 * L) * (2 * B) := Int.mul_le_mul_of_nonneg_right hd' h2B
    have hnn : 0 ≤ l1 m d' * (2 * B) := Int.mul_nonneg (l1_nonneg m d') h2B
    have heq : (2 * L) * (2 * B) = 4 * L * B := by
      rw [← Int.mul_assoc, Int.mul_assoc 2 L 2, Int.mul_comm L 2, ← Int.mul_assoc,
        show (2 : Int) * 2 = 4 by rfl]
    rw [heq] at hmul
    exact Int.le_trans hy (Int.mul_le_mul hmul hmul hnn (Int.le_trans hnn hmul))
  have h2 : sq m (fun i => -conv m eps d f' i) ≤ (4 * L * B) * (4 * L * B) := by
    rw [sq_neg]
    have hy := young m eps heps d f' (2 * B) h2B hf'
    have hmul : l1 m d * (2 * B) ≤ (2 * L) * (2 * B) := Int.mul_le_mul_of_nonneg_right hd h2B
    have hnn : 0 ≤ l1 m d * (2 * B) := Int.mul_nonneg (l1_nonneg m d) h2B
    have heq : (2 * L) * (2 * B) = 4 * L * B := by
      rw [← Int.mul_assoc, Int.mul_assoc 2 L 2, Int.mul_comm L 2, ← Int.mul_assoc,
        show (2 : Int) * 2 = 4 by rfl]
    rw [heq] at hmul
    exact Int.le_trans hy (Int.mul_le_mul hmul hmul hnn (Int.le_trans hnn hmul))
  have hm := minkowski m (4 * L * B) (4 * L * B) (conv m eps d' f) (fun i => -conv m eps d f' i) h4LB h4LB h1 h2
  have hsub : (fun i => conv m eps d' f i - conv m eps d f' i)
      = (fun i => conv m eps d' f i + -conv m eps d f' i) := by
    funext i; omega
  have h8 : 4 * L * B + 4 * L * B = 8 * L * B := by
    rw [← Int.add_mul, ← Int.add_mul, show (4 : Int) + 4 = 8 by rfl]
  rw [hsub, ← h8]
  exact hm

/-- Conservative integer root-Hermite check for `Ring71` (`deg = 70`, `log2 p61 >= 60.98`) against a
target `delta_0` given as `ld = floor(10^7 * log2 delta_0)`: with `lb8 >= 8 * log2(beta_sq * 71^(1/70))`
(1/16-bit precision on `log2 beta`) it checks `(log2 beta)^2 <= 4 * (70 kappa) * log2 q * log2 delta_0`,
the Core-SVP condition that finding a Module-SIS solution of norm `beta` needs root-Hermite factor at
most `delta_0`. Rounding `ld` down only makes the check stricter. -/
def sisRankOk71At (ld lb8 kappa : Nat) : Bool :=
  decide (lb8 * lb8 * 1_000_000_000 ≤ kappa * (256 * 4 * 70 * 6098 * ld))

/-- `Everyday80` target: `floor(10^7 * log2 1.0045) >= 64775`. -/
def ring71LdEveryday80 : Nat := 64_775

/-- `Standard128` target: `floor(10^7 * log2 1.003409) >= 49096` (see
`standard128_log2_delta_rational_certificate`). -/
def ring71LdStandard128 : Nat := 49_096

/-- The `ring71::sis_rank_ring71_for_tier` criterion at `delta_0 <= 1.0045`: the `Everyday80` tier
(BKZ `beta ~ 335`, about 86 bits quantum Core-SVP). Kept under this name because
`OuterLabSound.sisRankOk71Exact` calls it; `sisRankOk71_eq_everyday80` identifies it. -/
def sisRankOk71 (lb8 kappa : Nat) : Bool :=
  decide (lb8 * lb8 * 1_000_000_000 ≤ kappa * (256 * 4 * 70 * 6098 * 64_775))

def sisRankOk71Everyday80 (lb8 kappa : Nat) : Bool := sisRankOk71At ring71LdEveryday80 lb8 kappa

def sisRankOk71Standard128 (lb8 kappa : Nat) : Bool := sisRankOk71At ring71LdStandard128 lb8 kappa

theorem sisRankOk71_eq_everyday80 (lb8 kappa : Nat) :
    sisRankOk71 lb8 kappa = sisRankOk71Everyday80 lb8 kappa := rfl

/-- A larger target `log2 delta_0` only weakens the check. -/
theorem sisRankOk71At_mono (ld1 ld2 lb8 kappa : Nat) (hld : ld1 ≤ ld2)
    (h : sisRankOk71At ld1 lb8 kappa = true) : sisRankOk71At ld2 lb8 kappa = true := by
  unfold sisRankOk71At at *
  have h' := of_decide_eq_true h
  apply decide_eq_true
  exact Nat.le_trans h' (Nat.mul_le_mul_left kappa (Nat.mul_le_mul_left (256 * 4 * 70 * 6098) hld))

/-- `Standard128` is the stricter tier: passing it implies passing `Everyday80`. -/
theorem sisRankOk71_standard128_imp_everyday80 (lb8 kappa : Nat)
    (h : sisRankOk71Standard128 lb8 kappa = true) : sisRankOk71Everyday80 lb8 kappa = true :=
  sisRankOk71At_mono ring71LdStandard128 ring71LdEveryday80 lb8 kappa (by decide) h

/-- **`Everyday80` Module-SIS ranks of the 2-tier `Ring71` PCS and the 3-round outer `LaBRADOR`**
(`delta_0 <= 1.0045`, about 86 bits quantum / 98 bits classical Core-SVP):
- `root` / `u_v` (`kappa_0 = 3`, `log2 beta <= 17.5 -> lb8 <= 280`),
- leaf matrix `A` (`kappa_1 = 6`, `log2 beta <= 25.0 -> lb8 <= 400`),
- `OuterLab` round 0 (`k = 5`, `log2 beta <= 23.0 -> lb8 <= 368`),
- `OuterLab` round 1 (`k = 7`, `log2 beta <= 27.0 -> lb8 <= 432`),
- `OuterLab` round 2 (`k = 9`, `log2 beta <= 31.0 -> lb8 <= 496`).
Each rank is also the minimum for this tier (`kappa - 1` fails). The statement is about the five
numbers `lb8`: that they bound the norms of a proof's matrices is the comment's, not the theorem's
(`OuterLabSound.deployed_plans_nv_16_20_24_verified` recomputes norms from six whole schedules). -/
theorem sis_rank_ring71_tiers_everyday80 :
    (sisRankOk71Everyday80 280 3 = true ∧ sisRankOk71Everyday80 280 2 = false) ∧
    (sisRankOk71Everyday80 400 6 = true ∧ sisRankOk71Everyday80 400 5 = false) ∧
    (sisRankOk71Everyday80 368 5 = true ∧ sisRankOk71Everyday80 368 4 = false) ∧
    (sisRankOk71Everyday80 432 7 = true ∧ sisRankOk71Everyday80 432 6 = false) ∧
    (sisRankOk71Everyday80 496 9 = true ∧ sisRankOk71Everyday80 496 8 = false) := by decide

/-- **The same ranks do NOT reach `Standard128`** (`delta_0 <= 1.003409`): every one of the five
deployed tiers fails the 128-bit check, and the minimal `Standard128` ranks are
`(4, 8, 7, 9, 12)` (each passes, each `kappa - 1` fails). -/
theorem sis_rank_ring71_tiers_standard128 :
    (sisRankOk71Standard128 280 3 = false ∧ sisRankOk71Standard128 400 6 = false ∧
      sisRankOk71Standard128 368 5 = false ∧ sisRankOk71Standard128 432 7 = false ∧
      sisRankOk71Standard128 496 9 = false) ∧
    (sisRankOk71Standard128 280 4 = true ∧ sisRankOk71Standard128 400 8 = true ∧
      sisRankOk71Standard128 368 7 = true ∧ sisRankOk71Standard128 432 9 = true ∧
      sisRankOk71Standard128 496 12 = true) ∧
    (sisRankOk71Standard128 400 7 = false ∧ sisRankOk71Standard128 368 6 = false ∧
      sisRankOk71Standard128 432 8 = false ∧ sisRankOk71Standard128 496 11 = false) := by decide

/-- **Rational certificate for the `Standard128` constant.** With `u = 0.003409`, the analytic facts
`ln(1 + u) >= u - u^2 / 2` and `ln 2 <= 0.693148` (cited, not proved here) give
`log2(1.003409) >= (u - u^2/2) / 0.693148`; this checks that the right side is at least
`0.0049096`, so `ring71LdStandard128 = 49096` rounds `10^7 * log2 delta_0` down. The same for
`Everyday80` with `u = 0.0045` and `64775`. Scaled by `2 * 10^12` and `10^6` to stay in `Nat`. -/
theorem standard128_log2_delta_rational_certificate :
    ring71LdStandard128 * 693_148 * 2_000_000 ≤ (2 * 3_409 * 1_000_000 - 3_409 * 3_409) * 10_000_000 ∧
    ring71LdEveryday80 * 693_148 * 2_000_000 ≤ (2 * 4_500 * 1_000_000 - 4_500 * 4_500) * 10_000_000 := by
  decide

/-- **Bit levels of the two tiers** in the Core-SVP model (`0.292 beta` classical, `0.257 beta`
quantum), at the smallest BKZ blocksizes reaching the tier's root-Hermite factor under the
`[Che13]` estimate `delta(beta) = ((beta / (2 pi e)) (pi beta)^(1/beta))^(1/(2(beta - 1)))`
(evaluated outside Lean: `delta(335) = 1.0044966 <= 1.0045`, `delta(499) = 1.0034089 <= 1.003409`):
`Everyday80` gives `0.257 * 335 = 86.095` bits quantum, which is at least 80 and below 128;
`Standard128` gives `0.257 * 499 = 128.243 >= 128.2` quantum and `0.292 * 499 = 145.708` classical.
Scaled by `1000`. -/
theorem ring71_tier_core_svp_bits :
    80_000 ≤ 257 * 335 ∧ 257 * 335 < 128_000 ∧ 292 * 335 < 128_000 ∧
    128_200 ≤ 257 * 499 ∧ 145_700 ≤ 292 * 499 := by decide

/-- Exact binomial coefficient `C(n, k)` by Pascal's recurrence. -/
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

/-- Exact factorial `k!`. -/
def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

/-- Falling factorial `n * (n - 1) * ... * (n - k + 1)`. -/
def fallingNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => (n + 1) * fallingNat n k

private theorem chooseNat_zero (n : Nat) : chooseNat n 0 = 1 := by
  cases n <;> rfl

private theorem chooseNat_mul (n k : Nat) :
    (k + 1) * chooseNat (n + 1) (k + 1) = (n + 1) * chooseNat n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      change (k + 2) * 0 = 1 * 0
      rw [Nat.mul_zero, Nat.mul_zero]
  | succ n ih =>
    cases k with
    | zero =>
      have h0 := ih 0
      rw [chooseNat_zero] at h0
      change 1 * chooseNat (n + 1) 1 = (n + 1) * 1 at h0
      rw [Nat.one_mul, Nat.mul_one] at h0
      change 1 * (chooseNat (n + 1) 0 + chooseNat (n + 1) 1) = (n + 2) * chooseNat (n + 1) 0
      rw [chooseNat_zero, Nat.one_mul, Nat.mul_one, h0, Nat.add_comm]
    | succ k =>
      change (k + 2) * (chooseNat (n + 1) (k + 1) + chooseNat (n + 1) (k + 2)) =
        (n + 2) * chooseNat (n + 1) (k + 1)
      rw [Nat.mul_add, ih (k + 1)]
      have h1 : (k + 2) * chooseNat (n + 1) (k + 1) =
          chooseNat (n + 1) (k + 1) + (k + 1) * chooseNat (n + 1) (k + 1) := by
        rw [Nat.succ_mul, Nat.add_comm]
      rw [h1, ih k, Nat.add_assoc, ← Nat.mul_add]
      change chooseNat (n + 1) (k + 1) + (n + 1) * chooseNat (n + 1) (k + 1) =
        (n + 2) * chooseNat (n + 1) (k + 1)
      rw [Nat.add_comm, ← Nat.succ_mul]

private theorem factNat_mul_chooseNat (n k : Nat) :
    factNat k * chooseNat n k = fallingNat n k := by
  induction k generalizing n with
  | zero =>
    cases n <;> rfl
  | succ k ih =>
    cases n with
    | zero =>
      change factNat (k + 1) * 0 = 0
      exact Nat.mul_zero _
    | succ n =>
      calc factNat (k + 1) * chooseNat (n + 1) (k + 1)
          = (k + 1) * factNat k * chooseNat (n + 1) (k + 1) := rfl
        _ = factNat k * ((k + 1) * chooseNat (n + 1) (k + 1)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm]
        _ = factNat k * ((n + 1) * chooseNat n k) := by rw [chooseNat_mul]
        _ = (n + 1) * (factNat k * chooseNat n k) := by rw [Nat.mul_left_comm]
        _ = (n + 1) * fallingNat n k := by rw [ih n]
        _ = fallingNat (n + 1) (k + 1) := rfl

/-- `chooseNat` as `fallingNat n k / factNat k`: `O(k)` multiplications instead of Pascal's
`O(C(n, k))` additions. The compiler substitutes it for every `chooseNat` call
(`chooseNat_eq_chooseNatFast`), so compiled closed terms such as `chalSet30_11Card` are cheap to
initialize; the kernel still reduces `chooseNat` itself. -/
def chooseNatFast (n k : Nat) : Nat := fallingNat n k / factNat k

private theorem factNat_pos : ∀ k, 0 < factNat k
  | 0 => Nat.one_pos
  | k + 1 => Nat.mul_pos (Nat.succ_pos k) (factNat_pos k)

@[csimp] theorem chooseNat_eq_chooseNatFast : @chooseNat = @chooseNatFast := by
  funext n k
  unfold chooseNatFast
  rw [← factNat_mul_chooseNat, Nat.mul_div_cancel_left _ (factNat_pos k)]

private theorem chooseNat_70_30 : chooseNat 70 30 = 55_347_740_058_143_507_128 := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < factNat 30 by decide)
  rw [factNat_mul_chooseNat]
  decide

private theorem chooseNat_40_11 : chooseNat 40 11 = 2_311_801_440 := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < factNat 11 by decide)
  rw [factNat_mul_chooseNat]
  decide

/-- Exact cardinality of `C_{30, 11}` (`30` entries in `{-1, +1}`, `11` entries in `{-2, +2}` in
`Phi_71`), matching `ring71::CHAL71_STD128_T1 = 30`, `ring71::CHAL71_STD128_T2 = 11`:
`|C_{30, 11}| = C(70, 30) * C(40, 11) * 2^41 = 281_371_589_999_889_004_028_792_350_965_777_448_304_640`. -/
def chalSet30_11Card : Nat := chooseNat 70 30 * chooseNat 40 11 * 2 ^ 41

/-- **`Standard128` `Ring71` challenge-set soundness & operator-norm ceiling (`M2`).**
- `||c||_1 = 30 + 2 * 11 = 52`, `||c||_2^2 = 30 + 4 * 11 = 74`, `70 * 74 = 5180 <= 72^2`,
  giving proven `Phi_71` power-basis operator-norm ceiling `CHAL71_STD128_OP2_CEIL = 52 + 72 = 124`.
- With `CHAL71_STD128_MAX_TRIALS = 32` grinding trials per fold, one round's degree-2 error
  `2 * 32 / |C_{30, 11}|` is below `2^-131`. The sum over all rounds together with every other
  soundness term is `standard128_slb_union_bound`. -/
theorem standard128_chal30_11_soundness_and_op2 :
    (30 + 2 * 11 = 52 ∧ 30 + 4 * 11 = 74 ∧ 70 * 74 ≤ 72 * 72 ∧ 52 + 72 = 124) ∧
    (32 * 2 * 2 ^ 131 < chalSet30_11Card) := by
  unfold chalSet30_11Card
  rw [chooseNat_70_30, chooseNat_40_11]
  decide

private theorem chooseNat_162_46 :
    chooseNat 162 46 = 65_861_204_304_078_999_596_003_272_585_035_025_125_600 := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < factNat 46 by decide)
  rw [factNat_mul_chooseNat]
  decide

/-- Exact cardinality of the Tier-0 row-fold challenge set `C_243` (weight-46 balanced elements of
`R_243`, indexed by their support), matching `labinius71::R243_CHAL_WEIGHT = 46`. -/
def chalSet243Card : Nat := chooseNat 162 46

/-- The `Ring71` base field prime `p = 2^61 - 2^54 + 1` (`dsig_field::fp::P`). -/
def ring71Prime : Nat := 2 ^ 61 - 2 ^ 54 + 1

/-- Exact sum of fractions `sum num_i / den_i`, as `(numerator, denominator)`. -/
def fracSum : List (Nat × Nat) → Nat × Nat
  | [] => (0, 1)
  | (a, b) :: t => ((fracSum t).1 * b + a * (fracSum t).2, (fracSum t).2 * b)

/-- Every soundness-error term of an `SLB1` / `SLBZ` opening at `Standard128`, as `num / den`, for
`k` `OuterLab` rounds, `T` fold trials per round, Tier-0 rank `kappa0` and hypercube dimension `n`
(the derivation of each term is the doc of `ring71::slb_soundness_terms`):
1. Tier-0 row fold, `64` accepted nonces over `C_243`: `64 / C(162, 46)`.
2. `SLBZ` combination challenges `kappa_1, mu_1, mu_2` (degree `<= 320`, drawn after the same
   nonce): `64 * 320 / 2^162`.
3. `OuterLab` degree-2 folds: `k * 2 * T / |C_{30, 11}|`.
4. JL: two independent `256`-row projections per round, each failing with probability
   `<= 2^-128` (the cited modular JL lemma): `k / 2^256`.
5. Round 0's three independent trace + Tier-0 CRT + parity copies, each of total degree
   `<= 3 kappa0 + 161` over `F_p`: `(3 kappa0 + 162)^3 / p^3`.
6. Later rounds' three `F_p` trace equations: `(k - 1) / p^3`.
7. Trace-ring batching with `g_t` from a set of size `p^3`: `k / p^3`.
8. `GF(p^70)` power batching of `< 2^64` relations: `k 2^64 / p^70`.
9. `GF(2^320)` claim batching, mask and `n` degree-2 rounds: `(2^64 + 2 n + 2) / 2^320`.
10. Ring switching: `lambda` (degree `319`), `n - 7` degree-2 rounds, mask: `(319 + 2 (n - 7) + 2) / 2^162`. -/
def standard128SlbTerms (k T kappa0 n : Nat) : List (Nat × Nat) :=
  [(64, chalSet243Card),
   (64 * 320, 2 ^ 162),
   (k * 2 * T, chalSet30_11Card),
   (k, 2 ^ 256),
   ((3 * kappa0 + 162) ^ 3, ring71Prime ^ 3),
   (k - 1, ring71Prime ^ 3),
   (k, ring71Prime ^ 3),
   (k * 2 ^ 64, ring71Prime ^ 70),
   (2 ^ 64 + 2 * n + 2, 2 ^ 320),
   (319 + 2 * (n - 7) + 2, 2 ^ 162)]

set_option exponentiation.threshold 512 in
/-- **`Standard128` complete union bound.** For the covered envelope (`k = 4` `OuterLab` rounds,
`T = 32` fold trials, `kappa0 = 32`, `n = 24`; every term is monotone in each parameter and the
deployed `SLB1` / `SLBZ` configurations lie inside it, checked by
`labinius71::tests::standard128_slb1_slbz_union_bound_below_2_minus_128`), the exact sum of all
ten terms is strictly below `2^-128`, and in fact below `(2/3) 2^-128 < 2^-128.58`. -/
theorem standard128_slb_union_bound :
    (fracSum (standard128SlbTerms 4 32 32 24)).1 * 2 ^ 128 < (fracSum (standard128SlbTerms 4 32 32 24)).2 ∧
    3 * ((fracSum (standard128SlbTerms 4 32 32 24)).1 * 2 ^ 128) <
      2 * (fracSum (standard128SlbTerms 4 32 32 24)).2 := by
  unfold standard128SlbTerms chalSet243Card chalSet30_11Card ring71Prime
  rw [chooseNat_70_30, chooseNat_40_11, chooseNat_162_46]
  decide

/-- The product formula is the ring product: `(1 + X) (1 + X^2) = 1 + X + X^2 + X^3` in
`Z[X] / (X^3 + 1)` reduces `X^3` to `-1`, giving `X + X^2`. -/
example : (List.range 3).map (conv 3 (-1) (fun i => if i ≤ 1 then 1 else 0) (fun i => if i = 0 ∨ i = 2 then 1 else 0))
    = [0, 1, 1] := by decide

#assert_std_axioms sis_rank_ring71_tiers_everyday80

#assert_std_axioms sis_rank_ring71_tiers_standard128

#assert_std_axioms sisRankOk71_standard128_imp_everyday80

#assert_std_axioms standard128_chal30_11_soundness_and_op2

#assert_std_axioms standard128_slb_union_bound

#assert_std_axioms chooseNat_eq_chooseNatFast

end Dsig.Crypto.TailExtraction
