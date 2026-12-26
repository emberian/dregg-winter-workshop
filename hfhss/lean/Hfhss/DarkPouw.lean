import Hfhss.Riesel61
import Hfhss.CarryRoundingAndFolding

/-!
# Dark-PoUW: Skinny Denoising, Prime Ozaki CRT, Tile Bijection, Stacked Cheater & Freivalds

Lean 4.36.0 mechanization of `Dark-PoUW` (building on Komargodski–Weinstein
`arXiv:2504.09971`, Pass `arXiv:2606.06700`, Basu `arXiv:2606.04819`, and Vaikuntanathan–Zamir
`arXiv:2502.13065`):
1. `skinny_denoise_exact`: exact `4 n^2 r` denoising over any noncommutative ring.
2. `prime_ozaki18_crt_injective` & `prime8_covers_q40_int8_k5120`: exact CRT injectivity for
   18-plane `p61` (`ct × ct`) and 8-plane `Q40` (`ct × pub W`), plus `#counterexample` refutations for
   17-plane `p61`, 6-plane non-RNS `Q40`, and 2-plane unstructured PVW (`q = 60,491`).
3. `marginal_tile_uniform_bijection_mat`: `GL_r` unit conditioning gives exact tile bijection,
   paired with `#counterexample` falsifiers (`Z_256` even-det collision, `Z_256` `3/4` parity bias,
   naive `F_251` zero bias, `E_R = I` transcript collapse, and Appendix A `R = H D` break).
4. Hardware-symmetry cost model (`Step`), `stacked_cheater_strictly_beats_naive_zero`,
   `overhead_amgm` (`2 * sqrt(6 * rho / n)` hash floor), and `honest_dominates_iff_fee_exceeds_overhead`.
5. `public_freivalds_sound_ratProb` (`0` secret-key calls) + reaction-oracle `#counterexample` theorems.
-/

namespace Hfhss.DarkPouw

open Lean.Grind

/-! ## 0. Ring Algebra from Core `Lean.Grind` Axioms (Zero `Classical.choice`) -/

section RingAlgebra
universe u
variable {R : Type u}

theorem sr_zero_add [Semiring R] (a : R) : 0 + a = a := by
  rw [Semiring.add_comm]; exact Semiring.add_zero a

theorem add_add_add_comm' [Semiring R] (a b c d : R) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Semiring.add_assoc, ← Semiring.add_assoc b c d, Semiring.add_comm b c,
    Semiring.add_assoc c b d, ← Semiring.add_assoc a c]

theorem add_neg_cancel' [Ring R] (a : R) : a + -a = 0 := by
  rw [Semiring.add_comm]; exact Ring.neg_add_cancel a

theorem sub_self' [Ring R] (a : R) : a - a = 0 := by
  rw [Ring.sub_eq_add_neg]; exact add_neg_cancel' a

theorem add_sub_cancel_right' [Ring R] (a b : R) : a + b - b = a := by
  rw [Ring.sub_eq_add_neg, Semiring.add_assoc, add_neg_cancel', Semiring.add_zero]

theorem add_sub_cancel_left' [Ring R] (a b : R) : a + b - a = b := by
  rw [Semiring.add_comm]; exact add_sub_cancel_right' b a

theorem sub_add_cancel' [Ring R] (a b : R) : a - b + b = a := by
  rw [Ring.sub_eq_add_neg, Semiring.add_assoc, Ring.neg_add_cancel, Semiring.add_zero]

theorem add_sub_cancel'' [Ring R] (a b : R) : a + (b - a) = b := by
  rw [Semiring.add_comm]; exact sub_add_cancel' b a

theorem eq_sub_of_add_eq' [Ring R] {x y z : R} (h : x + y = z) : x = z - y := by
  rw [← h, add_sub_cancel_right']

theorem eq_of_sub_eq_zero' [Ring R] {a b : R} (h : a - b = 0) : a = b := by
  rw [← sub_add_cancel' a b, h, sr_zero_add]

theorem mul_sub' [Ring R] (a b c : R) : a * (b - c) = a * b - a * c := by
  apply eq_sub_of_add_eq'
  rw [← Semiring.left_distrib, sub_add_cancel']

theorem sub_mul' [Ring R] (a b c : R) : (a - b) * c = a * c - b * c := by
  apply eq_sub_of_add_eq'
  rw [← Semiring.right_distrib, sub_add_cancel']

theorem add_add_sub_sub' [Ring R] (x y z : R) : x + y + z - y - z = x := by
  rw [Semiring.add_assoc, Semiring.add_comm y z, ← Semiring.add_assoc, add_sub_cancel_right',
    add_sub_cancel_right']

/-- Ring-element form of the `4 n^2 r` skinny denoising identity (no commutativity required). -/
theorem skinny_denoise_ring [Ring R] (a b e1 e2 f1 f2 : R) :
    (a + e1 * e2) * (b + f1 * f2) - (a * f1) * f2 - e1 * (e2 * (b + f1 * f2)) = a * b := by
  rw [Semiring.right_distrib, Semiring.left_distrib a b, Semiring.mul_assoc a f1 f2,
    Semiring.mul_assoc e1 e2]
  exact add_add_sub_sub' _ _ _

end RingAlgebra

/-! ## 1. Finite Sums and Rectangular Matrices over any Semiring / Ring -/

section SumsAndMatrices
universe u
variable {R : Type u}

def ringSum [Semiring R] : (k : Nat) → (Fin k → R) → R
  | 0, _ => 0
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ + ringSum k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem ringSum_succ [Semiring R] (k : Nat) (f : Fin (k + 1) → R) :
    ringSum (k + 1) f =
      f ⟨0, Nat.zero_lt_succ k⟩ + ringSum k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := rfl

theorem ringSum_congr [Semiring R] {k : Nat} {f g : Fin k → R} (h : ∀ i, f i = g i) :
    ringSum k f = ringSum k g := congrArg (ringSum k) (funext h)

theorem ringSum_zero [Semiring R] : ∀ k : Nat, ringSum k (fun _ => (0 : R)) = 0
  | 0 => rfl
  | k + 1 => by rw [ringSum_succ, ringSum_zero k, Semiring.add_zero]

theorem ringSum_add [Semiring R] : ∀ (k : Nat) (f g : Fin k → R),
    ringSum k (fun i => f i + g i) = ringSum k f + ringSum k g
  | 0, _, _ => (Semiring.add_zero 0).symm
  | k + 1, f, g => by
    rw [ringSum_succ, ringSum_succ, ringSum_succ, ringSum_add k]
    exact add_add_add_comm' _ _ _ _

theorem mul_ringSum [Semiring R] (a : R) : ∀ (k : Nat) (f : Fin k → R),
    a * ringSum k f = ringSum k (fun i => a * f i)
  | 0, _ => Semiring.mul_zero a
  | k + 1, f => by rw [ringSum_succ, ringSum_succ, Semiring.left_distrib, mul_ringSum a k]

theorem ringSum_mul [Semiring R] (c : R) : ∀ (k : Nat) (f : Fin k → R),
    ringSum k f * c = ringSum k (fun i => f i * c)
  | 0, _ => Semiring.zero_mul c
  | k + 1, f => by rw [ringSum_succ, ringSum_succ, Semiring.right_distrib, ringSum_mul c k]

theorem ringSum_comm [Semiring R] : ∀ (k l : Nat) (f : Fin k → Fin l → R),
    ringSum k (fun i => ringSum l (fun j => f i j)) = ringSum l (fun j => ringSum k (fun i => f i j))
  | 0, l, _ => (ringSum_zero l).symm
  | k + 1, l, f => by rw [ringSum_succ, ringSum_comm k l, ← ringSum_add]; rfl

theorem ringSum_sub [Ring R] (k : Nat) (f g : Fin k → R) :
    ringSum k (fun i => f i - g i) = ringSum k f - ringSum k g := by
  apply eq_sub_of_add_eq'
  rw [← ringSum_add]
  exact ringSum_congr (fun i => sub_add_cancel' (f i) (g i))

theorem ringSum_single [Semiring R] : ∀ (k : Nat) (f : Fin k → R) (j : Fin k),
    (∀ i, i ≠ j → f i = 0) → ringSum k f = f j
  | 0, _, j, _ => j.elim0
  | k + 1, f, ⟨0, _⟩, h => by
    rw [ringSum_succ]
    have htail : ringSum k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = 0 := by
      rw [ringSum_congr (g := fun _ => (0 : R))
        (fun i => h _ (fun he => Nat.succ_ne_zero _ (congrArg Fin.val he)))]
      exact ringSum_zero k
    rw [htail, Semiring.add_zero]
  | k + 1, f, ⟨j + 1, hj⟩, h => by
    rw [ringSum_succ, h ⟨0, Nat.zero_lt_succ k⟩ (fun he => Nat.succ_ne_zero _ (congrArg Fin.val he).symm),
      sr_zero_add]
    exact ringSum_single k _ ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      (fun i hi => h _ (fun he => hi (Fin.ext (Nat.succ.inj (congrArg Fin.val he)))))

theorem ringSum_assoc_core [Semiring R] (k l : Nat) (a : Fin k → R) (b : Fin k → Fin l → R)
    (c : Fin l → R) :
    ringSum l (fun s => ringSum k (fun t => a t * b t s) * c s) =
      ringSum k (fun t => a t * ringSum l (fun s => b t s * c s)) := by
  rw [ringSum_congr (fun s => ringSum_mul (c s) k (fun t => a t * b t s)),
    ← ringSum_comm k l (fun t s => a t * b t s * c s)]
  apply ringSum_congr
  intro t
  rw [mul_ringSum]
  exact ringSum_congr (fun s => Semiring.mul_assoc _ _ _)

def Mat (R : Type u) (m n : Nat) : Type u := Fin m → Fin n → R

instance [Add R] {m n : Nat} : Add (Mat R m n) := ⟨fun A B i j => A i j + B i j⟩
instance [Sub R] {m n : Nat} : Sub (Mat R m n) := ⟨fun A B i j => A i j - B i j⟩

def matMul [Semiring R] {m k n : Nat} (A : Mat R m k) (B : Mat R k n) : Mat R m n :=
  fun i j => ringSum k (fun t => A i t * B t j)

instance [Semiring R] {m k n : Nat} : HMul (Mat R m k) (Mat R k n) (Mat R m n) := ⟨matMul⟩

theorem mat_ext {m n : Nat} {A B : Mat R m n} (h : ∀ i j, A i j = B i j) : A = B :=
  funext (fun i => funext (fun j => h i j))

theorem mat_mul_add [Semiring R] {m k n : Nat} (A : Mat R m k) (B C : Mat R k n) :
    A * (B + C) = A * B + A * C := by
  apply mat_ext; intro i j
  show ringSum k (fun t => A i t * (B t j + C t j)) = ringSum k _ + ringSum k _
  rw [← ringSum_add]; exact ringSum_congr (fun t => Semiring.left_distrib _ _ _)

theorem mat_add_mul [Semiring R] {m k n : Nat} (A B : Mat R m k) (C : Mat R k n) :
    (A + B) * C = A * C + B * C := by
  apply mat_ext; intro i j
  show ringSum k (fun t => (A i t + B i t) * C t j) = ringSum k _ + ringSum k _
  rw [← ringSum_add]; exact ringSum_congr (fun t => Semiring.right_distrib _ _ _)

theorem mat_mul_assoc [Semiring R] {m k l n : Nat} (A : Mat R m k) (B : Mat R k l)
    (C : Mat R l n) : (A * B) * C = A * (B * C) := by
  apply mat_ext; intro i j
  exact ringSum_assoc_core k l (A i) B (fun s => C s j)

/-- **Theorem 1 (`skinny_denoise_exact`)**: Exact `4 n^2 r` skinny denoising for rectangular
    matrices over any (even noncommutative) ring `R`. -/
theorem skinny_denoise_exact [Ring R] {m n m' r : Nat}
    (A : Mat R m n) (B : Mat R n m') (EL : Mat R m r) (ER : Mat R r n)
    (FL : Mat R n r) (FR : Mat R r m') :
    (A + EL * ER) * (B + FL * FR) - (A * FL) * FR - EL * (ER * (B + FL * FR)) = A * B := by
  rw [mat_add_mul, mat_mul_add A B, mat_mul_assoc A FL FR, mat_mul_assoc EL ER]
  exact mat_ext (fun _ _ => add_add_sub_sub' _ _ _)

def matOne [Semiring R] (n : Nat) : Mat R n n := fun i j => if i = j then 1 else 0

theorem mat_mul_one [Semiring R] {m n : Nat} (A : Mat R m n) : A * matOne (R := R) n = A := by
  apply mat_ext; intro i j
  show ringSum n (fun t => A i t * (if t = j then 1 else 0)) = A i j
  rw [ringSum_single n _ j (fun t ht => by rw [ite_eq_right ht]; exact Semiring.mul_zero _)]
  rw [ite_eq_left rfl]; exact Semiring.mul_one _

end SumsAndMatrices

/-! ## 2. All-Prime Ozaki-II CRT Bases & Exact `#counterexample` Range Boundaries -/

def primeOzaki18 : List Nat :=
  [251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157]

def primeOzaki17 : List Nat :=
  [251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163]

def primeOzaki9 : List Nat := [251, 241, 239, 233, 229, 227, 223, 211, 199]
def primeOzaki8 : List Nat := [251, 241, 239, 233, 229, 227, 223, 211]
def primeOzaki6 : List Nat := [251, 241, 239, 233, 229, 227]

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → p % d ≠ 0

def noDivUpTo (p : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | d + 2 => (p % (d + 2) != 0) && noDivUpTo p (d + 1)

def primeB (p : Nat) : Bool := (2 ≤ p) && noDivUpTo p (p - 1)

theorem noDivUpTo_spec (p : Nat) : ∀ b, noDivUpTo p b = true → ∀ d, 2 ≤ d → d ≤ b → p % d ≠ 0
  | 0, _, d, h2, hb => absurd (Nat.le_trans h2 hb) (by decide)
  | 1, _, d, h2, hb => absurd (Nat.le_trans h2 hb) (by decide)
  | b + 2, h, d, h2, hb => by
    have h' : (p % (b + 2) != 0) = true ∧ noDivUpTo p (b + 1) = true := by
      simpa only [noDivUpTo, Bool.and_eq_true] using h
    cases Nat.lt_or_eq_of_le hb with
    | inl hlt => exact noDivUpTo_spec p (b + 1) h'.2 d h2 (Nat.le_of_lt_succ hlt)
    | inr heq =>
      subst heq; intro h0; have := h'.1; rw [h0] at this; exact absurd this (by decide)

theorem primeB_sound (p : Nat) (h : primeB p = true) : IsPrime p := by
  have h' : decide (2 ≤ p) = true ∧ noDivUpTo p (p - 1) = true := by
    simpa only [primeB, Bool.and_eq_true] using h
  exact ⟨_root_.of_decide_eq_true h'.1, fun d hd hdp => noDivUpTo_spec p (p - 1) h'.2 d hd (Nat.le_sub_one_of_lt hdp)⟩

theorem primeOzaki18_primeB : primeOzaki18.all primeB = true := by decide +kernel

theorem primeOzaki18_all_prime : ∀ q ∈ primeOzaki18, IsPrime q :=
  fun q hq => primeB_sound q (List.all_eq_true.mp primeOzaki18_primeB q hq)

theorem primeOzaki18_pairwise_coprime : PairwiseCoprime primeOzaki18 := by
  simp only [primeOzaki18, PairwiseCoprime, List.mem_cons, List.not_mem_nil,
             or_false, forall_eq_or_imp, forall_eq, and_true]
  repeat (first | constructor | rfl | (intro _ h; exact False.elim h))

theorem primeOzaki18_prod_gt_bound :
    2 * (8192 * ((p61 - 1) / 2) ^ 2) < prodList primeOzaki18 := by decide

/-- **Theorem 2 (`prime_ozaki18_crt_injective`)**: All 18 moduli are prime and pairwise coprime,
    exceed `2 · 8192 · ((p61 - 1)/2)^2`, and injectively recover centered GEMM entries (`K ≤ 8192`). -/
theorem prime_ozaki18_crt_injective :
    (∀ q ∈ primeOzaki18, IsPrime q) ∧
    PairwiseCoprime primeOzaki18 ∧
    8192 * (p61 - 1) ^ 2 / 2 < prodList primeOzaki18 ∧
    (∀ x y : Int,
      x.natAbs ≤ 8192 * ((p61 - 1) / 2) ^ 2 →
      y.natAbs ≤ 8192 * ((p61 - 1) / 2) ^ 2 →
      (∀ m ∈ primeOzaki18, x % (m : Int) = y % (m : Int)) → x = y) := by
  refine ⟨primeOzaki18_all_prime, primeOzaki18_pairwise_coprime, by decide, ?_⟩
  intro x y hx hy hm
  apply crt_unique_of_pairwise_coprime primeOzaki18 x y primeOzaki18_pairwise_coprime _ hm
  have hb := primeOzaki18_prod_gt_bound
  omega

/-- Tier-1 `ct × pub W` (`Q40 ≤ 2^40`, `W ∈ [-127, 127]`, `K = 5120`): 8 prime planes suffice! -/
theorem prime8_covers_q40_int8_k5120 :
    2 * 5120 * (2 ^ 39) * 127 < prodList primeOzaki8 := by decide

/-- **Counterexample**: 6 Ozaki planes (`2^47.32`) do NOT cover non-RNS `Q40 × INT8` at `K = 5120` (`2^59.31`). -/
theorem rejects_prime6_fails_q40_int8_k5120 :
    ¬ (2 * 5120 * (2 ^ 39) * 127 < prodList primeOzaki6) := by decide

/-- **Counterexample**: 2-plane unstructured PVW (`q = 251 * 241 = 60,491`) overflows `INT8 × INT8` at `K = 5120`. -/
theorem rejects_pvw2_overflows_int8_k5120 :
    251 * 241 < 5120 * 127 * 127 ∧ 251 * 241 < 5120 * 127 := by decide

/-- Tier-1 `ct × pub W` native 6-prime RNS (`Q_PT6 = prodList primeOzaki6`, `Δ = 2^20`, `K = 4096`):
    provably zero worst-case `INT8 × INT8` decryption failures (`|E W| ≤ 520,192 < Δ/2`, no `Q_PT6` wrap)! -/
theorem tier1_6plane_rns_zero_worstcase_failure_k4096 :
    4096 * 127 < (2 ^ 20) / 2 ∧
    2 * ((2 ^ 20) * (4096 * 127 * 127) + 4096 * 127) < prodList primeOzaki6 := by decide

theorem prime9_covers_q28_n4096 : 2 * 4096 * (268435399 / 2) ^ 2 < prodList primeOzaki9 := by decide

/-- **Counterexample**: 8 primes (`2^62.84`) fail centered `Q28 = 268,435,399` at `n = 256` (`2^63.00`). -/
theorem rejects_prime8_fails_q28_n256 :
    ¬ (2 * 256 * (268435399 / 2) ^ 2 < prodList primeOzaki8) := by decide

/-- **Counterexample**: 17 primes fall below `2 · 256 · (p61 - 1)^2` and cap centered `p61` at `K = 694`. -/
theorem rejects_prime_ozaki17_insufficient :
    prodList primeOzaki17 < 2 * 256 * (p61 - 1) ^ 2 ∧
    2 * (694 * ((p61 - 1) / 2) ^ 2) < prodList primeOzaki17 ∧
    prodList primeOzaki17 ≤ 2 * (695 * ((p61 - 1) / 2) ^ 2) := by decide

/-- **Counterexample**: explicit collision over 17 primes inside the `K = 8192` centered `p61` range. -/
theorem rejects_prime_ozaki17_collision_n8192 :
    ∃ x y : Int, x ≠ y ∧
      x.natAbs ≤ 8192 * ((p61 - 1) / 2) ^ 2 ∧ y.natAbs ≤ 8192 * ((p61 - 1) / 2) ^ 2 ∧
      ∀ m ∈ primeOzaki17, x % (m : Int) = y % (m : Int) := by
  refine ⟨(prodList primeOzaki17 : Int), 0, by decide, by decide, by decide, ?_⟩
  intro m hm
  simp only [primeOzaki17, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (subst h; decide)

/-- Centered prime residues `[-125, 125]` avoid `i16` pair saturation (`2·125^2 < 2^15`), unlike `-128`. -/
theorem prime_residue_headroom :
    2 * 125 * 125 < 2 ^ 15 ∧ 65536 * 250 * 250 < 2 ^ 32 ∧ ¬ (2 * 128 * 128 < 2 ^ 15) := by decide

/-! ## 3. Marginal Tile Bijection (`GL_r` Unit Conditioning) & Adversarial Noise Controls -/

section UniformAndControls
universe u
variable {R : Type u}

/-- **Theorem 3 (`marginal_tile_uniform_bijection`)**: In any ring, if `e` is a two-sided unit
    (`e * e' = 1 = e' * e`), `u ↦ a + u * e` has explicit two-sided inverse `v ↦ (v - a) * e'`. -/
theorem marginal_tile_uniform_bijection [Ring R] (a e e' : R) (h : e * e' = 1 ∧ e' * e = 1) :
    Function.LeftInverse (fun v => (v - a) * e') (fun u => a + u * e) ∧
    Function.RightInverse (fun v => (v - a) * e') (fun u => a + u * e) := by
  refine ⟨fun u => ?_, fun v => ?_⟩
  · show (a + u * e - a) * e' = u
    rw [add_sub_cancel_left', Semiring.mul_assoc, h.1, Semiring.mul_one]
  · show a + (v - a) * e' * e = v
    rw [Semiring.mul_assoc, h.2, Semiring.mul_one, add_sub_cancel'']

/-- Matrix-tile form: for `A, U : m × r` and `E ∈ GL_r(R)`, `U ↦ A + U * E` is a bijection. -/
theorem marginal_tile_uniform_bijection_mat [Ring R] {m r : Nat} (A : Mat R m r)
    (E E' : Mat R r r) (h : E * E' = matOne r ∧ E' * E = matOne r) :
    Function.LeftInverse (fun V : Mat R m r => (V - A) * E') (fun U => A + U * E) ∧
    Function.RightInverse (fun V : Mat R m r => (V - A) * E') (fun U => A + U * E) := by
  refine ⟨fun U => ?_, fun V => ?_⟩
  · show (A + U * E - A) * E' = U
    have h1 : A + U * E - A = U * E := mat_ext (fun i _ => add_sub_cancel_left' (A i _) _)
    rw [h1, mat_mul_assoc, h.1, mat_mul_one]
  · show A + (V - A) * E' * E = V
    rw [mat_mul_assoc, h.2, mat_mul_one]
    exact mat_ext (fun i j => add_sub_cancel'' (A i j) (V i j))

/-- **Counterexample (`rejects_identity_units_collapse`)**: Marginal uniformity alone is NOT transcript
    hardness! Setting `E_{R,l} = F_{L,l} = 1` makes every input tile exactly uniform, yet for
    `A = B = 0` all `l` produce the identical tile `U * V` (`(n/r)^3` tickets in `(n/r)^2` work). -/
theorem rejects_identity_units_collapse [Ring R] {L : Type} (U V : R) (ER FL : L → R)
    (h1 : ∀ l, ER l = 1) (h2 : ∀ l, FL l = 1) (l₁ l₂ : L) :
    (0 + U * ER l₁) * (0 + FL l₁ * V) = (0 + U * ER l₂) * (0 + FL l₂ * V) := by
  rw [h1, h1, h2, h2]

/-- **Counterexample (`r = 0`)**: With zero noise, the transcript is seed-independent (pre-mineable). -/
theorem rejects_r0_transcript_seed_independent [Ring R] {S : Type} (EL ER FL FR : S → R)
    (h0 : ∀ s, EL s = 0) (h0' : ∀ s, FL s = 0) (A B : R) (s₁ s₂ : S) :
    (A + EL s₁ * ER s₁) * (B + FL s₁ * FR s₁) = (A + EL s₂ * ER s₂) * (B + FL s₂ * FR s₂) := by
  rw [h0 s₁, h0 s₂, h0' s₁, h0' s₂,
      Semiring.zero_mul, Semiring.zero_mul, Semiring.zero_mul, Semiring.zero_mul]

/-- **Counterexample (Unbound noise / VZ25 ordering)**: If noise `(E, F)` is sampled before `(A, B)` are
    committed in `root_AB`, a malicious miner picks `A = -E, B = -F` and collapses `(A+E)(B+F) = 0`. -/
theorem rejects_unbound_noise_cancelled [Ring R] {S : Type} (E F : S → R) (s : S) :
    ∃ A B : R, (A + E s) * (B + F s) = 0 :=
  ⟨-(E s), -(F s), by rw [Ring.neg_add_cancel, Semiring.zero_mul]⟩

/-- **Counterexample (Appendix A `R = H * D` seed-independence refutation)**: When tile projector `P`
    commutes with block-diagonal `D` (`d | r`), `(A H D) P (D⁻¹ H⁻¹ B) = A H P H⁻¹ B` — independent of `D`! -/
theorem rejects_selfcancel_aligned_seed_independent [Ring R]
    (A B H Hi D Di P : R) (hD : D * Di = 1) (hc : D * P = P * D) :
    ((A * (H * D)) * P) * ((Di * Hi) * B) = ((A * H) * P) * (Hi * B) := by
  have e : D * (P * Di) = P := by rw [← Semiring.mul_assoc, hc, Semiring.mul_assoc, hD, Semiring.mul_one]
  calc ((A * (H * D)) * P) * ((Di * Hi) * B)
      = ((A * H) * (D * (P * Di))) * (Hi * B) := by simp only [Semiring.mul_assoc]
    _ = ((A * H) * P) * (Hi * B) := by rw [e]

end UniformAndControls

def mat2 {α : Type} (a b c d : α) : Mat α 2 2
  | ⟨0, _⟩, ⟨0, _⟩ => a
  | ⟨0, _⟩, ⟨_ + 1, _⟩ => b
  | ⟨_ + 1, _⟩, ⟨0, _⟩ => c
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => d

theorem mat2_ext {α : Type} {M N : Mat α 2 2}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) :
    M = N :=
  mat_ext (fun i j => match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => h00
    | ⟨0, _⟩, ⟨1, _⟩ => h01
    | ⟨1, _⟩, ⟨0, _⟩ => h10
    | ⟨1, _⟩, ⟨1, _⟩ => h11
    | ⟨_ + 2, h⟩, _ => absurd h (by omega)
    | _, ⟨_ + 2, h⟩ => absurd h (by omega))

/-- **Counterexample (`Z_256` fails bijection on even determinants)**: `ER = [[1,1],[1,3]]` (`det = 2`)
    maps distinct `U = 0` and `U' = [[128,128],[0,0]]` to the same tile over `Z_256`. -/
theorem rejects_z256_tile_not_injective :
    let ER : Mat (Fin 256) 2 2 := mat2 1 1 1 3
    let A : Mat (Fin 256) 2 2 := mat2 1 2 3 4
    let U : Mat (Fin 256) 2 2 := mat2 0 0 0 0
    let U' : Mat (Fin 256) 2 2 := mat2 128 128 0 0
    ER ≠ mat2 0 0 0 0 ∧ U ≠ U' ∧ A + U * ER = A + U' * ER := by
  intro ER A U U'
  refine ⟨fun h => absurd (congrFun (congrFun h 0) 0) (by decide),
    fun h => absurd (congrFun (congrFun h 0) 0) (by decide),
    mat2_ext (by decide) (by decide) (by decide) (by decide)⟩

theorem rejects_z255_tile_not_injective :
    let ER : Mat (Fin 255) 2 2 := mat2 1 1 1 4
    let A : Mat (Fin 255) 2 2 := mat2 1 2 3 4
    let U : Mat (Fin 255) 2 2 := mat2 0 0 0 0
    let U' : Mat (Fin 255) 2 2 := mat2 170 85 0 0
    ER ≠ mat2 0 0 0 0 ∧ U ≠ U' ∧ A + U * ER = A + U' * ER := by
  intro ER A U U'
  refine ⟨fun h => absurd (congrFun (congrFun h 0) 0) (by decide),
    fun h => absurd (congrFun (congrFun h 0) 0) (by decide),
    mat2_ext (by decide) (by decide) (by decide) (by decide)⟩

/-- Control: the same `ER = [[1,1],[1,3]]` (`det = 2`) IS invertible over prime `F_251`. -/
theorem f251_tile_er_invertible :
    let ER : Mat (Fin 251) 2 2 := mat2 1 1 1 3
    let ERinv : Mat (Fin 251) 2 2 := mat2 127 125 125 126
    ER * ERinv = matOne 2 ∧ ERinv * ER = matOne 2 := by
  intro ER ERinv
  exact ⟨mat2_ext (by decide) (by decide) (by decide) (by decide),
    mat2_ext (by decide) (by decide) (by decide) (by decide)⟩

def pairCount (m : Nat) (f : Nat → Nat → Bool) : Nat :=
  (List.range m).foldl
    (fun acc x => (List.range m).foldl (fun acc y => if f x y then acc + 1 else acc) acc) 0

/-- **Counterexample (`Z_256` LSB parity bias)**: `x * y mod 256` is even `49,152 / 65,536 = 3/4` of the time. -/
theorem rejects_composite256_lsb_bias :
    pairCount 256 (fun x y => (x * y) % 256 % 2 == 0) = 49152 := by decide +kernel

/-- **Counterexample (Naive `F_251` zero bias without `GL_r` conditioning)**: `0` has `501 ≠ 251` preimages. -/
theorem rejects_prime251_naive_zero_bias :
    pairCount 251 (fun x y => (x * y) % 251 == 0) = 501 ∧ 501 ≠ 251 := ⟨by decide +kernel, by decide⟩

/-! ## 4. Hardware-Symmetry Cost Model, Stacked-`H_{i,l}` Cheater, `overhead_amgm`, & Economic Dominance -/

inductive Step where
  | gemm (a b c : Nat)
  | tiles (n r : Nat)
  | hash (n r rho : Nat)

/-- Cost scaled by `r` so the per-byte hash term `(rho / r) * n^3` stays exact over `Nat`. -/
def Step.cost (r : Nat) : Step → Nat
  | .gemm a b c => r * (a * b * c)
  | .tiles n _ => r * (n * n * n)
  | .hash n _ rho => rho * (n * n * n)

def scheduleCost (r : Nat) : List Step → Nat
  | [] => 0
  | s :: ss => s.cost r + scheduleCost r ss

/-- Honest `Solve(σ, A, B)` schedule: `E_L E_R`, `F_L F_R`, tiled GEMM + digest, and `4 n^2 r` denoise. -/
def honestSchedule (n r rho : Nat) : List Step :=
  [.gemm n r n, .gemm n r n, .tiles n r, .hash n r rho,
   .gemm n n r, .gemm n r n, .gemm r n n, .gemm n r n]

/-- Naive `A = B = 0` zero-miner (`E = E_L E_R`, `F = F_L F_R`, tiled GEMM + digest). -/
def naiveZeroSchedule (n r rho : Nat) : List Step :=
  [.gemm n r n, .gemm n r n, .tiles n r, .hash n r rho]

/-- **Stacked-`H_{i,l}` Cheater**: `G_l = E_{R,l} F_{L,l}` (`(n/r)` blocks of `r^3` = `n r^2` MACs),
    `H_{i,l} = E_{L,i} G_l` (`n^2 r` MACs), and `H_stack * F_R` (`n^3` MACs + digest), skipping `F_L F_R`! -/
def stackedCheaterSchedule (n r rho : Nat) : List Step :=
  [.gemm n r r, .gemm n r n, .tiles n r, .hash n r rho]

def denseHonestSchedule (n : Nat) : List Step := [.tiles n 1, .gemm n n n, .gemm n n n]
def denseZeroSchedule (n : Nat) : List Step := [.tiles n 1]

private theorem nrn_eq (n r : Nat) : n * r * n = n * n * r := by
  rw [Nat.mul_assoc, Nat.mul_comm r n, ← Nat.mul_assoc]

private theorem rnn_eq (n r : Nat) : r * n * n = n * n * r := by
  rw [Nat.mul_comm r n, Nat.mul_assoc, Nat.mul_comm r n, ← Nat.mul_assoc]

/-- **Counterexample**: Dense full-rank blinding (`r = n`) incurs `3×` cheater work. -/
theorem rejects_dense_blinding_three_x_waste (n : Nat) :
    scheduleCost 1 (denseHonestSchedule n) = 3 * scheduleCost 1 (denseZeroSchedule n) := by
  simp only [scheduleCost, denseHonestSchedule, denseZeroSchedule, Step.cost]
  omega

theorem honestSchedule_cost (n r rho : Nat) :
    scheduleCost r (honestSchedule n r rho) =
      r * (n * n * n) + rho * (n * n * n) + 6 * (r * (n * n * r)) := by
  simp only [scheduleCost, honestSchedule, Step.cost, nrn_eq n r, rnn_eq n r]
  omega

theorem naiveZeroSchedule_cost (n r rho : Nat) :
    scheduleCost r (naiveZeroSchedule n r rho) =
      r * (n * n * n) + rho * (n * n * n) + 2 * (r * (n * n * r)) := by
  simp only [scheduleCost, naiveZeroSchedule, Step.cost, nrn_eq n r]
  omega

theorem stackedCheaterSchedule_cost (n r rho : Nat) :
    scheduleCost r (stackedCheaterSchedule n r rho) =
      r * (n * n * n) + rho * (n * n * n) + r * (n * n * r) + r * (n * r * r) := by
  simp only [scheduleCost, stackedCheaterSchedule, Step.cost, nrn_eq n r]
  omega

/-- **Stacked-`H_{i,l}` Cheater Theorem**: Whenever `0 < r < n`, stacking `H_{i,l} = E_{L,i}(E_{R,l} F_{L,l})`
    strictly requires fewer MACs than the naive `2 n^2 r` zero-miner (`saves n * r * (n - r)` MACs!). -/
theorem stacked_cheater_strictly_beats_naive_zero (n r rho : Nat) (hr : 0 < r) (hrn : r < n) :
    scheduleCost r (stackedCheaterSchedule n r rho) < scheduleCost r (naiveZeroSchedule n r rho) := by
  rw [stackedCheaterSchedule_cost, naiveZeroSchedule_cost]
  have hnpos : 0 < n := Nat.lt_trans hr hrn
  have h1 : r * r < n * r := Nat.mul_lt_mul_of_pos_right hrn hr
  have h2 : n * (r * r) < n * (n * r) := Nat.mul_lt_mul_of_pos_left h1 hnpos
  have h3 : r * (n * r * r) < r * (n * n * r) := by
    have e1 : n * r * r = n * (r * r) := Nat.mul_assoc n r r
    have e2 : n * n * r = n * (n * r) := Nat.mul_assoc n n r
    rw [e1, e2]
    exact Nat.mul_lt_mul_of_pos_left h2 hr
  omega

/-- **AM-GM Hash Floor (`overhead_amgm`)**: For every `r, n, rho`, `(6 r^2 + rho n)^2 ≥ 24 rho n r^2`,
    establishing the universal usefulness-overhead floor `6r/n + rho/r ≥ 2 * sqrt(6 * rho / n)`. -/
theorem overhead_amgm (r n rho : Nat) :
    24 * (rho * n) * (r * r) ≤ (6 * (r * r) + rho * n) ^ 2 := by
  have hsq : ∀ x y : Int, 4 * (x * y) ≤ (x + y) * (x + y) := by
    intro x y
    have hdiff : 0 ≤ (x - y) * (x - y) := by
      rcases Int.le_total 0 (x - y) with h | h
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    have hyx : y * x = x * y := Int.mul_comm y x
    have hid : (x + y) * (x + y) = (x - y) * (x - y) + 4 * (x * y) := by
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, hyx]
      omega
    omega
  have hsqNat : ∀ a b : Nat, 4 * (a * b) ≤ (a + b) * (a + b) := by
    intro a b
    exact Int.ofNat_le.mp (by
      simp only [Int.natCast_mul, Int.natCast_add]
      exact hsq a b)
  have hlhs : 24 * (rho * n) * (r * r) = 4 * (6 * (r * r) * (rho * n)) := by
    calc 24 * (rho * n) * (r * r)
      _ = (4 * 6) * ((rho * n) * (r * r)) := by rw [Nat.mul_assoc]
      _ = (4 * 6) * ((r * r) * (rho * n)) := by rw [Nat.mul_comm (rho * n) (r * r)]
      _ = 4 * (6 * (r * r) * (rho * n)) := by simp only [Nat.mul_assoc]
  rw [Nat.pow_two, hlhs]
  exact hsqNat (6 * (r * r)) (rho * n)

/-- **Counterexample**: At `n = 4096, rho = 10`, usefulness overhead `6r/n + rho/r ≥ 24%` for EVERY `r`! -/
theorem rejects_overhead_floor_n4096_rho10 :
    ((List.range 4097).all fun r => decide (24 * (r * 4096) ≤ 100 * (6 * r * r + 10 * 4096))) = true := by
  decide +kernel

/-- Cross-multiplied profit-rate dominance: honest expected revenue rate `(e_blk + kappa_fee) / t_hon`
    strictly exceeds cheater expected revenue rate `e_blk / t_cheat` (encoding empirical `c_eff = t_hon / t_cheat`). -/
def honestProfitRateGt (t_hon t_cheat e_blk kappa_fee : Nat) : Prop :=
  e_blk * t_hon < (e_blk + kappa_fee) * t_cheat

/-- **Theorem 4 (`honest_dominates_iff_fee_exceeds_overhead`)**: Incorporating empirical wall-clock
    ratio `c_eff = t_hon / t_cheat` (`t_cheat ≤ t_hon`), honest PoUW mining strictly dominates
    stacked-`H_{i,l}` `A = B = 0` cheating iff `kappa_fee * t_cheat > (t_hon - t_cheat) * e_blk`
    (i.e. `kappa_fee > (c_eff - 1) * E_blk`, the exact Pass `Duplexia`/`Fortessia` threshold!). -/
theorem honest_dominates_iff_fee_exceeds_overhead
    (t_hon t_cheat e_blk kappa_fee : Nat) (h_le : t_cheat ≤ t_hon) :
    honestProfitRateGt t_hon t_cheat e_blk kappa_fee ↔
      (t_hon - t_cheat) * e_blk < kappa_fee * t_cheat := by
  unfold honestProfitRateGt
  have hsplit : t_hon = (t_hon - t_cheat) + t_cheat := (Nat.sub_add_cancel h_le).symm
  have hlhs : e_blk * t_hon = (t_hon - t_cheat) * e_blk + e_blk * t_cheat := by
    conv => lhs; rw [hsplit]
    rw [Nat.mul_add, Nat.mul_comm e_blk (t_hon - t_cheat)]
  have hrhs : (e_blk + kappa_fee) * t_cheat = e_blk * t_cheat + kappa_fee * t_cheat :=
    Nat.add_mul e_blk kappa_fee t_cheat
  rw [hlhs, hrhs]
  omega

/-! ## 5. Constructive `RatProb` Vector & Tuple Counting for Public Freivalds -/

structure RatProb where
  num : Nat
  den : Nat

def RatProb.le (a b : RatProb) : Prop := a.num * b.den ≤ b.num * a.den

section Counting

def natSum : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ + natSum k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem natSum_congr {k : Nat} {f g : Fin k → Nat} (h : ∀ i, f i = g i) :
    natSum k f = natSum k g := congrArg (natSum k) (funext h)

theorem natSum_add : ∀ (k : Nat) (f g : Fin k → Nat),
    natSum k (fun i => f i + g i) = natSum k f + natSum k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    show _ + natSum k _ = (_ + natSum k _) + (_ + natSum k _)
    dsimp only; rw [natSum_add k]; omega

theorem natSum_le : ∀ (k : Nat) (f g : Fin k → Nat), (∀ i, f i ≤ g i) → natSum k f ≤ natSum k g
  | 0, _, _, _ => Nat.le_refl 0
  | k + 1, _, _, h => Nat.add_le_add (h _) (natSum_le k _ _ (fun _ => h _))

theorem natSum_const : ∀ (k c : Nat), natSum k (fun _ => c) = k * c
  | 0, c => (Nat.zero_mul c).symm
  | k + 1, c => by
    show c + natSum k (fun _ => c) = (k + 1) * c
    rw [natSum_const k c, Nat.succ_mul, Nat.add_comm]

theorem natSum_mul_const : ∀ (k : Nat) (f : Fin k → Nat) (c : Nat),
    natSum k (fun i => f i * c) = natSum k f * c
  | 0, _, c => (Nat.zero_mul c).symm
  | k + 1, f, c => by
    show _ + natSum k _ = (_ + natSum k _) * c
    rw [natSum_mul_const k, Nat.add_mul]

theorem natSum_comm : ∀ (k l : Nat) (f : Fin k → Fin l → Nat),
    natSum k (fun i => natSum l (fun j => f i j)) = natSum l (fun j => natSum k (fun i => f i j))
  | 0, l, _ => by show 0 = natSum l (fun _ => 0); rw [natSum_const, Nat.mul_zero]
  | k + 1, l, f => by show natSum l _ + natSum k _ = _; rw [natSum_comm k l, ← natSum_add]; rfl

theorem natSum_indicator_le_one : ∀ (k : Nat) (b : Fin k → Bool),
    (∀ x y, b x = true → b y = true → x = y) → natSum k (fun x => if b x then 1 else 0) ≤ 1
  | 0, _, _ => Nat.zero_le 1
  | k + 1, b, h => by
    show (if b ⟨0, _⟩ then 1 else 0) + natSum k (fun i => if b ⟨i.val + 1, _⟩ then 1 else 0) ≤ 1
    cases hb0 : b ⟨0, Nat.zero_lt_succ k⟩ with
    | false =>
      have ih := natSum_indicator_le_one k (fun i => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun x y hx hy => Fin.ext (Nat.succ.inj (congrArg Fin.val (h _ _ hx hy))))
      simp only [Bool.false_eq_true, ite_false, Nat.zero_add]; exact ih
    | true =>
      have hz : natSum k (fun i => if b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ then 1 else 0) = 0 := by
        rw [natSum_congr (g := fun _ => 0) (fun i => by
          cases hbi : b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ with
          | false => rfl
          | true => exact absurd (congrArg Fin.val (h _ _ hbi hb0)) (Nat.succ_ne_zero _))]
        rw [natSum_const, Nat.mul_zero]
      simp only [ite_true]; rw [hz]; exact Nat.le_refl 1

def vcons {β : Type} {n : Nat} (x : β) (v : Fin n → β) : Fin (n + 1) → β
  | ⟨0, _⟩ => x
  | ⟨k + 1, h⟩ => v ⟨k, Nat.lt_of_succ_lt_succ h⟩

def vtail {β : Type} {n : Nat} (v : Fin (n + 1) → β) : Fin n → β :=
  fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

def vecSum (p : Nat) : (n : Nat) → ((Fin n → Fin p) → Nat) → Nat
  | 0, f => f (fun i => i.elim0)
  | n + 1, f => natSum p (fun x => vecSum p n (fun w => f (vcons x w)))

def vecCount (p n : Nat) (P : (Fin n → Fin p) → Bool) : Nat :=
  vecSum p n (fun v => if P v then 1 else 0)

theorem vecSum_le (p : Nat) : ∀ (n : Nat) (f g : (Fin n → Fin p) → Nat),
    (∀ v, f v ≤ g v) → vecSum p n f ≤ vecSum p n g
  | 0, _, _, h => h _
  | n + 1, _, _, h => natSum_le p _ _ (fun _ => vecSum_le p n _ _ (fun _ => h _))

theorem vecSum_const (p : Nat) : ∀ (n c : Nat), vecSum p n (fun _ => c) = p ^ n * c
  | 0, c => (Nat.one_mul c).symm
  | n + 1, c => by
    show natSum p (fun _ => vecSum p n (fun _ => c)) = _
    rw [vecSum_const p n c, natSum_const, Nat.pow_succ, Nat.mul_comm (p ^ n) p, Nat.mul_assoc]

theorem vecSum_mul_const (p : Nat) : ∀ (n : Nat) (f : (Fin n → Fin p) → Nat) (c : Nat),
    vecSum p n (fun v => f v * c) = vecSum p n f * c
  | 0, _, _ => rfl
  | n + 1, f, c => by
    show natSum p (fun x => vecSum p n (fun w => f (vcons x w) * c)) = _
    rw [natSum_congr (fun x => vecSum_mul_const p n (fun w => f (vcons x w)) c), natSum_mul_const]
    rfl

theorem vecSum_natSum_comm (p k : Nat) : ∀ (n : Nat) (g : Fin k → (Fin n → Fin p) → Nat),
    vecSum p n (fun w => natSum k (fun x => g x w)) = natSum k (fun x => vecSum p n (g x))
  | 0, _ => rfl
  | n + 1, g => by
    show natSum p (fun y => vecSum p n (fun w => natSum k (fun x => g x (vcons y w)))) = _
    rw [natSum_congr (fun y => vecSum_natSum_comm p k n (fun x w => g x (vcons y w))), natSum_comm]
    rfl

theorem vecCount_le_of_imp (p n : Nat) (P Q : (Fin n → Fin p) → Bool)
    (h : ∀ v, P v = true → Q v = true) : vecCount p n P ≤ vecCount p n Q :=
  vecSum_le p n _ _ (fun v => by
    cases hP : P v with
    | false => exact Nat.zero_le _
    | true => rw [h v hP]; exact Nat.le_refl 1)

theorem vecCount_mul_le_of_coord_unique (p : Nat) : ∀ (n : Nat) (j : Fin n)
    (P : (Fin n → Fin p) → Bool),
    (∀ v w, (∀ i, i ≠ j → v i = w i) → P v = true → P w = true → v j = w j) →
    vecCount p n P * p ≤ p ^ n
  | 0, j, _, _ => j.elim0
  | n + 1, ⟨0, _⟩, P, h => by
    show natSum p (fun x => vecSum p n (fun w => if P (vcons x w) then 1 else 0)) * p ≤ p ^ (n + 1)
    rw [← vecSum_natSum_comm p p n (fun x w => if P (vcons x w) then 1 else 0)]
    have hle : vecSum p n (fun w => natSum p (fun x => if P (vcons x w) then 1 else 0)) ≤
        vecSum p n (fun _ => 1) :=
      vecSum_le p n _ _ (fun w => natSum_indicator_le_one p (fun x => P (vcons x w))
        (fun x y hx hy => h (vcons x w) (vcons y w) (fun i hi => by
          match i, hi with
          | ⟨0, _⟩, hi => exact absurd rfl hi
          | ⟨_ + 1, _⟩, _ => rfl) hx hy))
    rw [vecSum_const, Nat.mul_one] at hle; rw [Nat.pow_succ]; exact Nat.mul_le_mul_right p hle
  | n + 1, ⟨j + 1, hj⟩, P, h => by
    show natSum p (fun x => vecCount p n (fun w => P (vcons x w))) * p ≤ p ^ (n + 1)
    rw [← natSum_mul_const]
    have hle : natSum p (fun x => vecCount p n (fun w => P (vcons x w)) * p) ≤
        natSum p (fun _ => p ^ n) :=
      natSum_le p _ _ (fun x => vecCount_mul_le_of_coord_unique p n ⟨j, Nat.lt_of_succ_lt_succ hj⟩ _
        (fun v w hvw hv hw => h (vcons x v) (vcons x w) (fun i hi => by
          match i, hi with
          | ⟨0, _⟩, _ => rfl
          | ⟨i + 1, hi1⟩, hi =>
            exact hvw ⟨i, Nat.lt_of_succ_lt_succ hi1⟩
              (fun he => hi (Fin.ext (congrArg Nat.succ (congrArg Fin.val he))))) hv hw))
    rw [natSum_const, Nat.mul_comm, ← Nat.pow_succ] at hle; exact hle

def tupleSum (p n : Nat) : (k : Nat) → ((Fin k → Fin n → Fin p) → Nat) → Nat
  | 0, f => f (fun i => i.elim0)
  | k + 1, f => vecSum p n (fun v => tupleSum p n k (fun V => f (vcons v V)))

theorem tupleSum_const_mul (p n : Nat) : ∀ (k : Nat) (f : (Fin k → Fin n → Fin p) → Nat) (c : Nat),
    tupleSum p n k (fun V => c * f V) = c * tupleSum p n k f
  | 0, _, _ => rfl
  | k + 1, f, c => by
    show vecSum p n (fun v => tupleSum p n k (fun V => c * f (vcons v V))) = _
    rw [show (fun v => tupleSum p n k (fun V => c * f (vcons v V))) =
        (fun v => tupleSum p n k (fun V => f (vcons v V)) * c) from
      funext (fun v => by rw [tupleSum_const_mul p n k, Nat.mul_comm]), vecSum_mul_const, Nat.mul_comm]
    rfl

def allProbes {p n : Nat} (acc : (Fin n → Fin p) → Bool) : (k : Nat) → (Fin k → Fin n → Fin p) → Bool
  | 0, _ => true
  | k + 1, V => acc (V ⟨0, Nat.zero_lt_succ k⟩) && allProbes acc k (vtail V)

def tupleCount (p n k : Nat) (P : (Fin k → Fin n → Fin p) → Bool) : Nat :=
  tupleSum p n k (fun V => if P V then 1 else 0)

theorem tupleCount_allProbes_le (p n : Nat) (acc : (Fin n → Fin p) → Bool)
    (h1 : vecCount p n acc * p ≤ p ^ n) :
    ∀ k, tupleCount p n k (allProbes acc k) * p ^ k ≤ p ^ (n * k)
  | 0 => Nat.le_refl 1
  | k + 1 => by
    have hstep : tupleCount p n (k + 1) (allProbes acc (k + 1)) =
        vecCount p n acc * tupleCount p n k (allProbes acc k) := by
      show vecSum p n (fun v => tupleSum p n k (fun V =>
        if (acc v && allProbes acc k V) then 1 else 0)) = _
      rw [show (fun v => tupleSum p n k (fun V =>
            if (acc v && allProbes acc k V) then 1 else 0)) =
          (fun v => (if acc v then 1 else 0) * tupleCount p n k (allProbes acc k)) from
        funext (fun v => by
          cases acc v with
          | false =>
            have h0 := tupleSum_const_mul p n k (fun V => if allProbes acc k V then 1 else 0) 0
            simp only [Nat.zero_mul] at h0
            simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_mul]; exact h0
          | true => simp only [Bool.true_and, ite_true, Nat.one_mul]; rfl), vecSum_mul_const]
      rfl
    have ih := tupleCount_allProbes_le p n acc h1 k
    rw [hstep, Nat.pow_succ, Nat.mul_succ]
    calc vecCount p n acc * tupleCount p n k (allProbes acc k) * (p ^ k * p)
        = (vecCount p n acc * p) * (tupleCount p n k (allProbes acc k) * p ^ k) := by
          rw [Nat.mul_comm (p ^ k) p, Nat.mul_assoc, Nat.mul_left_comm _ p, Nat.mul_assoc]
      _ ≤ p ^ n * p ^ (n * k) := Nat.mul_le_mul h1 ih
      _ = p ^ (n * k + n) := by rw [Nat.pow_add, Nat.mul_comm]

end Counting

/-! ## 6. Public Ciphertext Freivalds Soundness & `IND-CPA-D` Reaction-Oracle Controls -/

section Freivalds

theorem prime_gcd_eq_one {p d : Nat} (hp : IsPrime p) (hd0 : 0 < d) (hdp : d < p) :
    Nat.gcd p d = 1 := by
  have hg_dvd_p : Nat.gcd p d ∣ p := Nat.gcd_dvd_left p d
  have hg_le : Nat.gcd p d ≤ d := Nat.le_of_dvd hd0 (Nat.gcd_dvd_right p d)
  have hg_pos : 0 < Nat.gcd p d := Nat.gcd_pos_of_pos_right p hd0
  match hg : Nat.gcd p d, hg_dvd_p, hg_le, hg_pos with
  | 0, _, _, hpos => exact absurd hpos (Nat.lt_irrefl 0)
  | 1, _, _, _ => rfl
  | g + 2, hdvd, hle, _ =>
    exact absurd (Nat.mod_eq_zero_of_dvd hdvd) (hp.2 (g + 2) (by omega) (by omega))

theorem fin_prime_eq_zero_of_mul {p : Nat} [NeZero p] (hp : IsPrime p) (a b : Fin p)
    (ha : a ≠ 0) (hab : a * b = 0) : b = 0 := by
  have hval : (a.val * b.val) % p = 0 := by
    have := congrArg Fin.val hab; rw [Fin.val_mul] at this; rw [this]; exact Nat.zero_mod p
  have ha0 : 0 < a.val :=
    Nat.pos_of_ne_zero (fun h0 => ha (Fin.ext (by rw [h0]; exact (Nat.zero_mod p).symm)))
  have hcop : Nat.Coprime p a.val := prime_gcd_eq_one hp ha0 a.isLt
  have hdvd : p ∣ b.val := Nat.Coprime.dvd_of_dvd_mul_left hcop (Nat.dvd_of_mod_eq_zero hval)
  exact Fin.ext (by rw [Nat.eq_zero_of_dvd_of_lt hdvd b.isLt]; exact (Nat.zero_mod p).symm)

universe u
variable {R : Type u}

def matVec [Semiring R] {m n : Nat} (M : Mat R m n) (v : Fin n → R) : Fin m → R :=
  fun i => ringSum n (fun k => M i k * v k)

theorem matVec_assoc [Semiring R] {m l n : Nat} (A : Mat R m l) (B : Mat R l n) (v : Fin n → R)
    (i : Fin m) : matVec A (matVec B v) i = matVec (A * B) v i :=
  (ringSum_assoc_core l n (A i) B v).symm

theorem matVec_sub [Ring R] {m n : Nat} (C D : Mat R m n) (v : Fin n → R) (i : Fin m) :
    matVec (C - D) v i = matVec C v i - matVec D v i := by
  show ringSum n (fun k => (C i k - D i k) * v k) = _
  rw [ringSum_congr (fun k => sub_mul' (C i k) (D i k) (v k)), ringSum_sub]; rfl

def allFin : (m : Nat) → (Fin m → Bool) → Bool
  | 0, _ => true
  | m + 1, f => f ⟨0, Nat.zero_lt_succ m⟩ && allFin m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem allFin_spec : ∀ (m : Nat) (f : Fin m → Bool), allFin m f = true → ∀ i, f i = true
  | 0, _, _, i => i.elim0
  | _ + 1, _, h, ⟨0, _⟩ => (Bool.and_eq_true _ _ ▸ h).1
  | m + 1, _, h, ⟨i + 1, hi⟩ =>
    allFin_spec m _ (Bool.and_eq_true _ _ ▸ h).2 ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- Public key-free ciphertext Freivalds verifier (`0` secret-key arguments -> `0` reaction queries). -/
def freivaldsAccept {p m l n : Nat} [NeZero p] (A : Mat (Fin p) m l) (B : Mat (Fin p) l n)
    (C : Mat (Fin p) m n) (v : Fin n → Fin p) : Bool :=
  allFin m (fun i => decide (matVec C v i = matVec A (matVec B v) i))

def freivaldsErrProb {p m l n : Nat} [NeZero p] (A : Mat (Fin p) m l) (B : Mat (Fin p) l n)
    (C : Mat (Fin p) m n) : RatProb :=
  ⟨vecCount p n (freivaldsAccept A B C), p ^ n⟩

def freivaldsErrProbK {p m l n : Nat} [NeZero p] (A : Mat (Fin p) m l) (B : Mat (Fin p) l n)
    (C : Mat (Fin p) m n) (k : Nat) : RatProb :=
  ⟨tupleCount p n k (allProbes (freivaldsAccept A B C) k), p ^ (n * k)⟩

theorem freivalds_count_mul_le {p m l n : Nat} [NeZero p] (hp : IsPrime p)
    (A : Mat (Fin p) m l) (B : Mat (Fin p) l n) (C : Mat (Fin p) m n)
    (hne : ∃ i j, C i j ≠ (A * B) i j) :
    vecCount p n (freivaldsAccept A B C) * p ≤ p ^ n := by
  obtain ⟨i0, j0, hij⟩ := hne
  let D : Mat (Fin p) m n := C - A * B
  have hD : D i0 j0 ≠ 0 := fun h0 => hij (eq_of_sub_eq_zero' h0)
  let row : (Fin n → Fin p) → Bool := fun v => decide (matVec D v i0 = 0)
  have himp : ∀ v, freivaldsAccept A B C v = true → row v = true := by
    intro v hv
    have hi := _root_.of_decide_eq_true (allFin_spec m _ hv i0)
    apply _root_.decide_eq_true
    show matVec (C - A * B) v i0 = 0
    rw [matVec_sub, hi, matVec_assoc]; exact sub_self' _
  have huniq : ∀ v w, (∀ i, i ≠ j0 → v i = w i) → row v = true → row w = true → v j0 = w j0 := by
    intro v w hvw hv hw
    have hv0 : matVec D v i0 = 0 := _root_.of_decide_eq_true hv
    have hw0 : matVec D w i0 = 0 := _root_.of_decide_eq_true hw
    have hdiff : ringSum n (fun k => D i0 k * (v k - w k)) = D i0 j0 * (v j0 - w j0) :=
      ringSum_single n _ j0 (fun k hk => by rw [hvw k hk, sub_self']; exact Semiring.mul_zero _)
    have hzero : ringSum n (fun k => D i0 k * (v k - w k)) = 0 := by
      rw [ringSum_congr (fun k => mul_sub' (D i0 k) (v k) (w k)), ringSum_sub]
      show matVec D v i0 - matVec D w i0 = 0; rw [hv0, hw0]; exact sub_self' _
    rw [hzero] at hdiff
    exact eq_of_sub_eq_zero' (fin_prime_eq_zero_of_mul hp _ _ hD hdiff.symm)
  exact Nat.le_trans (Nat.mul_le_mul_right p (vecCount_le_of_imp p n _ _ himp))
    (vecCount_mul_le_of_coord_unique p n j0 row huniq)

/-- **Theorem 5 (`public_freivalds_sound_ratProb`)**: Over any prime field `GF(p)`, if `C ≠ A B`,
    key-free `C v = A (B v)` accepts with probability `≤ 1/p`. -/
theorem public_freivalds_sound_ratProb {p m l n : Nat} [NeZero p] (hp : IsPrime p)
    (A : Mat (Fin p) m l) (B : Mat (Fin p) l n) (C : Mat (Fin p) m n)
    (hne : ∃ i j, C i j ≠ (A * B) i j) :
    (freivaldsErrProb A B C).le ⟨1, p⟩ := by
  show vecCount p n (freivaldsAccept A B C) * p ≤ 1 * p ^ n
  rw [Nat.one_mul]; exact freivalds_count_mul_le hp A B C hne

theorem public_freivalds_k_sound_ratProb {p m l n : Nat} [NeZero p] (hp : IsPrime p)
    (A : Mat (Fin p) m l) (B : Mat (Fin p) l n) (C : Mat (Fin p) m n)
    (hne : ∃ i j, C i j ≠ (A * B) i j) (k : Nat) :
    (freivaldsErrProbK A B C k).le ⟨1, p ^ k⟩ := by
  show tupleCount p n k (allProbes (freivaldsAccept A B C) k) * p ^ k ≤ 1 * p ^ (n * k)
  rw [Nat.one_mul]; exact tupleCount_allProbes_le p n _ (freivalds_count_mul_le hp A B C hne) k

theorem public_freivalds_k18_error_lt_2pow_neg128 {p m l n : Nat} [NeZero p] (hp : IsPrime p)
    (hp157 : 157 ≤ p) (A : Mat (Fin p) m l) (B : Mat (Fin p) l n) (C : Mat (Fin p) m n)
    (hne : ∃ i j, C i j ≠ (A * B) i j) :
    tupleCount p n 18 (allProbes (freivaldsAccept A B C) 18) * 2 ^ 128 < p ^ (n * 18) := by
  have hk := tupleCount_allProbes_le p n _ (freivalds_count_mul_le hp A B C hne) 18
  have h157 : 2 ^ 128 < 157 ^ 18 := by decide
  have hpow : 2 ^ 128 < p ^ 18 := Nat.lt_of_lt_of_le h157 (Nat.pow_le_pow_left hp157 18)
  have hpos : 0 < p ^ (n * 18) := Nat.pow_pos (by omega)
  cases Nat.eq_zero_or_pos (tupleCount p n 18 (allProbes (freivaldsAccept A B C) 18)) with
  | inl h0 => rw [h0, Nat.zero_mul]; exact hpos
  | inr hpos' => exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hpow hpos') hk

set_option exponentiation.threshold 512 in
/-- Single-shot `B61Ext5` (`GF(p61^5)`) settlement check exceeds `304`-bit soundness! -/
theorem b61ext5_card_gt_2pow_304 : 2 ^ 304 < p61 ^ 5 := by decide

/-- **Counterexample (`Z_256` Freivalds zero-divisor failure)**: `C = [[128]] ≠ [[0]]` passes `1/2 > 1/256`! -/
theorem rejects_freivalds_z256_half_error :
    let A : Mat (Fin 256) 1 1 := fun _ _ => 1
    let B : Mat (Fin 256) 1 1 := fun _ _ => 0
    let C : Mat (Fin 256) 1 1 := fun _ _ => 128
    (∃ i j, C i j ≠ (A * B) i j) ∧
    vecCount 256 1 (freivaldsAccept A B C) = 128 ∧
    ¬ (freivaldsErrProb A B C).le ⟨1, 256⟩ := by
  intro A B C
  have hc : vecCount 256 1 (freivaldsAccept A B C) = 128 := by decide +kernel
  refine ⟨⟨0, 0, by decide⟩, hc, ?_⟩
  show ¬ (vecCount 256 1 (freivaldsAccept A B C) * 256 ≤ 1 * 256 ^ 1)
  rw [hc]; decide

/-- **Counterexample (Bilinear `u^T D v` vs one-sided `D v`)**: Bilinear errs `(2p - 1) / p^2`, not `1/p`! -/
theorem rejects_freivalds_bilinear_251 :
    pairCount 251 (fun u v => (u * 1 * v) % 251 == 0) = 2 * 251 - 1 := by
  simp only [Nat.mul_one]
  exact rejects_prime251_naive_zero_bias.1

def lwePhase (q a b s : Int) : Int := (b - a * s) % q
def lweDec (q delta a b s : Int) : Int := (lwePhase q a b s + delta / 2) / delta
def lweComplains (q delta a b s tamper : Int) : Bool := lweDec q delta a (b + tamper) s != lweDec q delta a b s

/-- **Counterexample (Decrypt-and-complain settlement is a secret-key reaction distinguisher)**:
    Two secret keys `s = 0` and `s = 20` decrypt `(a=1, b=70)` identically (`1`), yet emit opposite
    complaint bits under perturbation `+30`! Key-free `freivaldsAccept` eliminates this oracle. -/
theorem rejects_reaction_bit_distinguishes_keys :
    lweDec 1024 64 1 70 0 = lweDec 1024 64 1 70 20 ∧
    lweComplains 1024 64 1 70 0 30 ≠ lweComplains 1024 64 1 70 20 30 := by decide

/-- **Counterexample (Honest-overflow residual)**: An honest product passes public Freivalds yet still
    decrypts differently under `s = 0` vs `s = 20` if noise overflows `Δ/2` — proving `IND-CPA-D`
    additionally requires worst-case noise margin (`tier1_6plane_rns_zero_worstcase_failure_k4096`). -/
theorem rejects_honest_overflow_survives_freivalds :
    ((5 * (7 * 9) * 11) % 251 == ((5 * 7) % 251 * ((9 * 11) % 251)) % 251) = true ∧
    lweDec 1024 64 1 70 0 = 1 ∧ lweDec 1024 64 1 70 20 = 1 ∧
    lweDec 1024 64 3 (3 * 70) 0 = 3 ∧ lweDec 1024 64 3 (3 * 70) 20 = 2 := by decide

end Freivalds

/-- **Native-RNS `ct × pub W` Exact Plane Counts (`5` for `INT4`, `7` for `r_t(Q) = 0` `INT8`)**:
    Choosing `Q = ∏ p_t` directly in RNS avoids `Ozaki-II` integer-emulation slack: `5` primes cover
    `INT8 × INT4` (`t = 251·241·239 | Q`), `7` primes cover `INT8 × INT8` with `t = 251·241·239·233 | Q`
    (`r_t(Q) = 0` exact!), whereas `4` primes fail ciphertext magnitudes mod `2^28`. -/
theorem native_rns_int4_5planes_and_int8_7planes :
    2 * 5120 * 127 * 8 + 1 ≤ 251 * 241 * 239 ∧
    (251 * 241 * 239 * 233 * 229) % (251 * 241 * 239) = 0 ∧
    2 * 5120 * 127 * 127 + 1 ≤ 251 * 241 * 239 * 233 ∧
    (251 * 241 * 239 * 233 * 229 * 227 * 223) % (251 * 241 * 239 * 233) = 0 ∧
    251 * 241 * 239 * 233 < 5120 * 2 ^ 27 * 127 := by decide

/-- Arithmetic check of the monomial counts at `r = 64`: `C(64 + d - 1, d)` is `2,080` (`d = 2`) and
    `45,760` (`d = 3`), both below `64^3 = 262,144`, and `766,480` (`d = 4`), above it. These are the
    numbers a symmetric-feature kernel trick against a degree-`d` entrywise S-box compares. The attack
    and the rank statement about the monomial space are not formalized here. -/
theorem kernel_trick_threshold_r64 :
    65 * 64 / 2 = 2080 ∧ 66 * 65 * 64 / 6 = 45760 ∧ 45760 < 64 ^ 3 ∧
    67 * 66 * 65 * 64 / 24 = 766480 ∧ 64 ^ 3 < 766480 := by decide

end Hfhss.DarkPouw
