import DragonsBreath.LinearAlgebra
import DragonsBreath.DropletSwarm

/-!
# Positive cryptanalysis: lower bounds against whole attack classes

Six results, each about a class of attacks rather than one script. Everything is stated for
arbitrary finite fields, codes and groups, with no dependency beyond the Lean toolchain.

1. `dual_distance_fools_low_degree`. Let `A` be an `n x k` matrix over a finite field `F` such
   that every nonzero `w` with `w^T A = 0` has at least `d` nonzero entries (the code `{A x}` has
   dual distance at least `d`). Then any set of fewer than `d` coordinates of a uniform codeword
   is jointly uniform, so every function of fewer than `d` coordinates, and every finite sum of
   such functions, has the same expectation on a uniform codeword as on a uniform vector. The
   statement is the cross-multiplied identity `|F^n| * sum_x f(A x) = |F^k| * sum_c f(c)` for values
   in any commutative ring; `junta_expectation_avg` gives the averages for rational values.
   It is a statement about the feature space of low-degree attacks (linearization, bounded-degree
   spectral methods), not about arbitrary functions of a low-degree polynomial: a function
   such as `psi(x_1 + ... + x_n)` depends on every coordinate and may distinguish.
2. `noisy_character_bias` and `noisy_character_bias_le`. Under i.i.d. Bernoulli(`tau`) noise a
   Walsh character of weight `w` has expectation exactly `(1 - 2 tau)^w`, and at most
   `|1 - 2 tau|^d` in absolute value when `w >= d`. Hardness of learning parity with noise is an
   assumption of the surrounding protocol and is not part of this file.
3. `matrix_ring_has_no_proper_two_sided_ideal` and `matrix_hom_injective_of_ne_zero`. The matrix
   ring `M_n(F)` over a field has only the trivial two-sided ideals, so every additive and
   multiplicative map out of it that is not identically zero is injective: no nontrivial quotient
   exists. That the Weyl-Pauli twisted group algebra is isomorphic to `M_n(F)` is the
   Stone-von Neumann theorem and is not formalized here.
4. `nested_security`. For a view `Z + M` with ramp randomness `Z` and an independent mask `M`
   over a finite abelian group: if the ramp part is uniform the view is exactly uniform whatever
   the mask distribution is; and for any ramp distribution, the total variation distance of the
   view from uniform is at most that of the mask. Probabilities are rational numbers.
5. `cohort_intersection_expectation`, `sticky_vs_random_cohort_separation`, and
   `deployed_b128_cohort_separation`. Separates naive per-turn random `B`-of-`U` anonymity-cohort
   re-sampling (`1 + (B - 1) * ((B - 1) / (U - 1))^m`, collapsing to `< 2` expected survivors at
   `T = 3` turns for `CohortSize::B128` out of `U = 4097`) from `EpochDirectory` sticky cohort
   pinning (`= B` intra-epoch, `1 + (B - 1) * (1 - c)^m` under `StickyCohortGuard` churn `c <= 1/20`,
   and deterministic worst-case floor `>= B - e * d_max` across `e` bounded-churn epochs).
6. `postcommit_freivalds_exact_cheat_rate` and `coded_kn_relay_disjoint_recovery`. Proves exact
   two-phase post-commit Schwartz-Zippel fibre cardinality (`acceptCount * |F| = |F^w|` for any
   committed `y != X W`, `0` false positives for `y = X W`) and `1`-tick `0`-retry `(K, N)` coded
   packet recovery across `N` `3`-hop relay-disjoint circuits when `<= N - K` relays drop/corrupt.
-/

namespace DragonsBreath.PositiveCryptanalysis

open Lean.Grind DragonsBreath FinEnum

universe u v w

/-! ## 1. Dual distance and low-degree features -/

section DualDistance

variable {F : Type u} [Fld F] [DecidableEq F] {n k : Nat}

/-- Number of nonzero entries of a vector. -/
def wt (w : Fin n → F) : Nat := (List.finRange n).countP (fun i => w i != 0)

/-- Every nonzero `w` with `w^T A = 0` has at least `d` nonzero entries: the code `{A x}` has dual
distance at least `d`. -/
def DualDistanceGE (A : Fin n → Fin k → F) (d : Nat) : Prop :=
  ∀ w : Fin n → F, (∃ i, w i ≠ 0) → vecMul w A = (fun _ => 0) → d ≤ wt w

/-- Extension by zero along an injective coordinate selection `σ : Fin m → Fin n`. -/
def extend {m : Nat} (σ : Fin m → Fin n) (v : Fin m → F) : Fin n → F :=
  fun i => fsum m (fun j => if σ j = i then v j else 0)

theorem extend_apply {m : Nat} {σ : Fin m → Fin n} (hσ : Function.Injective σ) (v : Fin m → F)
    (j : Fin m) : extend σ v (σ j) = v j := by
  unfold extend
  rw [fsum_single _ j (fun j' hj' => by
    have : σ j' ≠ σ j := fun h => hj' (hσ h)
    simp [this])]
  simp

theorem vecMul_extend {m : Nat} (σ : Fin m → Fin n) (v : Fin m → F) (A : Fin n → Fin k → F) :
    vecMul (extend σ v) A = vecMul v (fun j => A (σ j)) := by
  funext t
  unfold vecMul extend
  have h1 : ∀ i, fsum m (fun j => if σ j = i then v j else 0) * A i t =
      fsum m (fun j => (if σ j = i then v j else 0) * A i t) := fun i => by rw [fsum_mul]
  rw [fsum_congr h1, fsum_comm]
  refine fsum_congr (fun j => ?_)
  rw [fsum_single _ (σ j) (fun i hi => by simp [Ne.symm hi]; grind)]
  simp

theorem wt_extend_le {m : Nat} (σ : Fin m → Fin n) (v : Fin m → F) : wt (extend σ v) ≤ m := by
  unfold wt
  rw [List.countP_eq_length_filter]
  have hsub : (List.finRange n).filter (fun i => extend σ v i != 0) ⊆ (List.finRange m).map σ := by
    intro i hi
    have hne : extend σ v i ≠ 0 := by simpa using (List.mem_filter.mp hi).2
    apply List.mem_map.mpr
    apply Classical.byContradiction
    intro hno
    apply hne
    unfold extend
    exact (fsum_congr (g := fun _ => (0 : F)) (fun j => by
      have : σ j ≠ i := fun h => hno ⟨j, List.mem_finRange j, h⟩
      simp [this])).trans (fsum_const_zero m)
  have := List.Nodup.length_le_of_subset ((List.nodup_finRange n).filter _) hsub
  simpa using this

/-- If the dual distance is at least `d`, any `m < d` selected rows of `A` are independent. -/
theorem restrict_independent {m : Nat} {A : Fin n → Fin k → F} {d : Nat} (hd : DualDistanceGE A d)
    (σ : Fin m → Fin n) (hσ : Function.Injective σ) (hm : m < d) :
    ∀ w : Fin m → F, vecMul w (fun j => A (σ j)) = (fun _ => 0) → ∀ j, w j = 0 := by
  intro w hw j
  apply Classical.byContradiction
  intro hne
  have hW : ∃ i, extend σ w i ≠ 0 := ⟨σ j, by rw [extend_apply hσ]; exact hne⟩
  have h1 := hd (extend σ w) hW (by rw [vecMul_extend]; exact hw)
  have h2 := wt_extend_le σ w
  omega

/-- Any set of fewer than `d` coordinates of a uniform codeword is uniform: the restriction of
the code to them is onto. -/
theorem restrictCode_surjective {m : Nat} {A : Fin n → Fin k → F} {d : Nat}
    (hd : DualDistanceGE A d) (σ : Fin m → Fin n) (hσ : Function.Injective σ) (hm : m < d)
    (v : Fin m → F) : ∃ x : Fin k → F, mulVec (fun j => A (σ j)) x = v :=
  mulVec_surjective _ (restrict_independent hd σ hσ hm) v

end DualDistance

section Features

variable {F : Type u} [Fld F] [DecidableEq F] [FinEnum F] {n k : Nat}
  {R : Type v} [CommRing R]

/-- A function of the coordinates `σ 0, ..., σ (m-1)` of a vector in `F^n`. -/
structure Junta (F : Type u) (R : Type v) (n : Nat) where
  m : Nat
  σ : Fin m → Fin n
  h : (Fin m → F) → R

/-- Value of a junta at a point. -/
def Junta.eval (J : Junta F R n) (c : Fin n → F) : R := J.h (fun j => c (J.σ j))

theorem mulVec_add_hom {m : Nat} (A : Fin m → Fin k → F) (x y : Fin k → F) :
    mulVec A (x + y) = mulVec A x + mulVec A y := by
  funext i
  exact mulVec_add A x y i

/-- Junta form. If the code `{A x}` has dual distance at least `d`, a function of fewer
than `d` coordinates has the same expectation on a uniform codeword as on a uniform vector:
`|F^n| * sum_x f(A x) = |F^k| * sum_c f(c)`. -/
theorem junta_expectation_eq {A : Fin n → Fin k → F} {d : Nat} (hd : DualDistanceGE A d)
    (J : Junta F R n) (hinj : Function.Injective J.σ) (hm : J.m < d) :
    ncast (card (Fin n → F)) * esum (Fin k → F) (fun x => J.eval (mulVec A x)) =
      ncast (card (Fin k → F)) * esum (Fin n → F) J.eval := by
  classical
  let A' : Fin J.m → Fin k → F := fun j => A (J.σ j)
  have add1 : ∀ x y : Fin k → F, mulVec A' (x + y) = mulVec A' x + mulVec A' y :=
    fun x y => mulVec_add_hom A' x y
  have s1 : ∀ v : Fin J.m → F, ∃ x, mulVec A' x = v := restrictCode_surjective hd J.σ hinj hm
  let proj : (Fin n → F) → (Fin J.m → F) := fun c j => c (J.σ j)
  have add2 : ∀ x y : Fin n → F, proj (x + y) = proj x + proj y := fun x y => rfl
  have s2 : ∀ v : Fin J.m → F, ∃ c, proj c = v := fun v =>
    ⟨extend J.σ v, funext fun j => extend_apply hinj v j⟩
  have e1 := esum_comp_surj (R := R) (fun x : Fin k → F => mulVec A' x) add1 s1 J.h
  have e2 := esum_comp_surj (R := R) proj add2 s2 J.h
  have c1 := card_eq_fibre_mul (fun x : Fin k → F => mulVec A' x) add1 s1
  have c2 := card_eq_fibre_mul proj add2 s2
  have l1 : esum (Fin k → F) (fun x => J.eval (mulVec A x)) =
      esum (Fin k → F) (fun x => J.h (mulVec A' x)) := rfl
  have l2 : esum (Fin n → F) J.eval = esum (Fin n → F) (fun c => J.h (proj c)) := rfl
  rw [l1, l2, e1, e2, c1, c2, ncast_mul, ncast_mul]
  grind

/-- A sum of functions each depending on fewer than `d` coordinates: this contains every
monomial of degree below `d` under any post-processing, every Walsh character of weight below
`d`, and all linear combinations of these. -/
def LowFeature (d : Nat) (f : (Fin n → F) → R) : Prop :=
  ∃ L : List (Junta F R n), (∀ J ∈ L, J.m < d ∧ Function.Injective J.σ) ∧
    ∀ c, f c = lsum (L.map (fun J => J.eval c))

/-- Theorem 1 (`dual_distance_fools_low_degree`). Every low-degree feature test has the same
expectation on a uniform codeword of a code with dual distance at least `d` as on a uniform
vector, i.e. its advantage is exactly zero. -/
theorem dual_distance_fools_low_degree {A : Fin n → Fin k → F} {d : Nat}
    (hd : DualDistanceGE A d) (f : (Fin n → F) → R) (hf : LowFeature d f) :
    ncast (card (Fin n → F)) * esum (Fin k → F) (fun x => f (mulVec A x)) =
      ncast (card (Fin k → F)) * esum (Fin n → F) f := by
  obtain ⟨L, hL, hfL⟩ := hf
  have step : ∀ (X : Type u) [FinEnum X] (g : X → Fin n → F),
      esum X (fun x => f (g x)) = lsum (L.map (fun J => esum X (fun x => J.eval (g x)))) := by
    intro X _ g
    unfold esum
    rw [← lsum_comm (elems (α := X)) L (fun x J => J.eval (g x))]
    exact lsum_map_congr (fun x _ => hfL (g x))
  have s1 := step (Fin k → F) (fun x => mulVec A x)
  have s2 := step (Fin n → F) (fun c => c)
  rw [s1, show esum (Fin n → F) f = esum (Fin n → F) (fun c => f c) from rfl, s2,
    ← lsum_map_mul_left, ← lsum_map_mul_left]
  exact lsum_map_congr (fun J hJ => junta_expectation_eq hd J (hL J hJ).2 (hL J hJ).1)

end Features

/-! ## Rational order facts -/

/-- Absolute value of a rational. -/
def qabs (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem qabs_of_nonneg {x : Rat} (h : 0 ≤ x) : qabs x = x := by unfold qabs; simp [h]

theorem qabs_of_nonpos {x : Rat} (h : x ≤ 0) : qabs x = -x := by
  unfold qabs
  by_cases h0 : 0 ≤ x
  · have : x = 0 := by grind
    simp [this]
  · simp [h0]

theorem qabs_nonneg (x : Rat) : 0 ≤ qabs x := by
  unfold qabs; split <;> grind

theorem qabs_add_le (x y : Rat) : qabs (x + y) ≤ qabs x + qabs y := by
  unfold qabs; split <;> split <;> split <;> grind

theorem qabs_sub_comm (x y : Rat) : qabs (x - y) = qabs (y - x) := by
  unfold qabs; split <;> split <;> grind

theorem qabs_mul (x y : Rat) : qabs (x * y) = qabs x * qabs y := by
  rcases (Rat.le_total : (0 : Rat) ≤ x ∨ x ≤ 0) with hx | hx <;>
    rcases (Rat.le_total : (0 : Rat) ≤ y ∨ y ≤ 0) with hy | hy
  · have := Rat.mul_nonneg hx hy
    rw [qabs_of_nonneg hx, qabs_of_nonneg hy, qabs_of_nonneg this]
  · have := Rat.mul_nonneg hx (show 0 ≤ -y by grind)
    have h2 : x * y ≤ 0 := by grind
    rw [qabs_of_nonneg hx, qabs_of_nonpos hy, qabs_of_nonpos h2]; grind
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) hy
    have h2 : x * y ≤ 0 := by grind
    rw [qabs_of_nonpos hx, qabs_of_nonneg hy, qabs_of_nonpos h2]; grind
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind)
    have h2 : 0 ≤ x * y := by grind
    rw [qabs_of_nonpos hx, qabs_of_nonpos hy, qabs_of_nonneg h2]; grind

theorem lsum_nonneg : ∀ l : List Rat, (∀ x ∈ l, 0 ≤ x) → 0 ≤ lsum l
  | [], _ => by simp <;> grind
  | x :: l, h => by
    have := lsum_nonneg l (fun y hy => h y (List.mem_cons_of_mem x hy))
    have := h x (by simp)
    simp <;> grind

theorem lsum_le : ∀ l : List Rat, ∀ m : List Rat, l.length = m.length →
    (∀ i (h1 : i < l.length) (h2 : i < m.length), l[i] ≤ m[i]) → lsum l ≤ lsum m
  | [], [], _, _ => by simp <;> grind
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: l, y :: m, h, hle => by
    have h1 : l.length = m.length := by simpa using h
    have := lsum_le l m h1 (fun i h1 h2 => hle (i + 1) (by simpa using h1) (by simpa using h2))
    have := hle 0 (by simp) (by simp)
    simp at this ⊢
    grind

theorem lsum_abs_le : ∀ l : List Rat, qabs (lsum l) ≤ lsum (l.map qabs)
  | [] => by simp [qabs] <;> grind
  | x :: l => by
    have := lsum_abs_le l
    have := qabs_add_le x (lsum l)
    simp <;> grind

/-! ## 2. Noisy Walsh characters -/

section Noisy

variable {R : Type u} [CommRing R]

/-- `x^n` by recursion on `n`; `pw_eq_pow` identifies it with the ring power. -/
def pw (x : R) : Nat → R
  | 0 => 1
  | n + 1 => pw x n * x

theorem pw_eq_pow (x : R) (n : Nat) : pw x n = x ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; rfl
  | succ n ih => rw [Semiring.pow_succ, ← ih]; rfl

/-- Product of `f 0, ..., f (n-1)`. -/
def fprod : (n : Nat) → (Fin n → R) → R
  | 0, _ => 1
  | n + 1, f => f 0 * fprod n (fun i => f i.succ)

theorem fprod_mul (n : Nat) (f g : Fin n → R) :
    fprod n (fun i => f i * g i) = fprod n f * fprod n g := by
  induction n with
  | zero => simp [fprod]; grind
  | succ n ih => simp only [fprod, ih (fun i => f i.succ) (fun i => g i.succ)]; grind

theorem countP_finRange_succ (n : Nat) (P : Fin (n + 1) → Bool) :
    (List.finRange (n + 1)).countP P =
      (if P 0 then 1 else 0) + (List.finRange n).countP (fun i => P i.succ) := by
  rw [List.finRange_succ, List.countP_cons, List.countP_map]
  have e : (List.finRange n).countP (P ∘ Fin.succ) = (List.finRange n).countP (fun i => P i.succ) := rfl
  rw [e]
  cases P 0 <;> simp <;> omega

theorem fprod_ite_pw (c : R) : ∀ (n : Nat) (P : Fin n → Bool),
    fprod n (fun i => if P i then c else 1) = pw c ((List.finRange n).countP P)
  | 0, P => by simp [fprod, pw]
  | n + 1, P => by
    rw [countP_finRange_succ]
    simp only [fprod]
    rw [fprod_ite_pw c n (fun i => P i.succ)]
    cases h : P 0
    · simp [Semiring.one_mul]
    · have : 1 + (List.finRange n).countP (fun i => P i.succ) =
          (List.finRange n).countP (fun i => P i.succ) + 1 := by omega
      simp only [ite_true, this]
      exact CommSemiring.mul_comm _ _

/-- `sum over e : Fin n -> gamma of prod_i g i (e i) = prod_i (sum over x of g i x)`. -/
theorem esum_fprod {γ : Type v} [FinEnum γ] : ∀ (n : Nat) (g : Fin n → γ → R),
    esum (Fin n → γ) (fun e => fprod n (fun i => g i (e i))) = fprod n (fun i => esum γ (g i))
  | 0, g => by rw [esum_pi_zero]; rfl
  | n + 1, g => by
    rw [esum_pi_succ]
    have ih := esum_fprod n (fun i => g i.succ)
    have h1 : ∀ x : γ, esum (Fin n → γ) (fun g' => fprod (n + 1) (fun i => g i (cons x g' i))) =
        g 0 x * fprod n (fun i => esum γ (g i.succ)) := by
      intro x
      rw [← ih, ← esum_mul_left]
      exact esum_congr (fun g' => by simp [fprod])
    rw [esum_congr h1, esum_mul_right]
    rfl

theorem esum_bool (f : Bool → R) : esum Bool f = f false + f true := by
  unfold esum
  show lsum ([false, true].map f) = _
  simp; grind

/-- Probability of the noise vector `e` under i.i.d. Bernoulli(`tau`) noise. -/
def noiseProb {n : Nat} (τ : R) (e : Fin n → Bool) : R :=
  fprod n (fun i => if e i then τ else 1 - τ)

/-- The Walsh character `(-1)^(a . e)`. -/
def walsh {n : Nat} (a e : Fin n → Bool) : R :=
  fprod n (fun i => if a i && e i then (-1 : R) else 1)

/-- Hamming weight of a Boolean vector. -/
def wtB {n : Nat} (a : Fin n → Bool) : Nat := (List.finRange n).countP (fun i => a i)

/-- Exact bias (`noisy_character_bias`). For i.i.d. Bernoulli(`tau`) noise `e`, the expected
value of the Walsh character `(-1)^(a . e)` is exactly `(1 - 2 tau)^(wt a)`. The identity holds
in every commutative ring. -/
theorem noisy_character_bias {n : Nat} (τ : R) (a : Fin n → Bool) :
    esum (Fin n → Bool) (fun e => noiseProb τ e * walsh a e) = (1 - 2 * τ) ^ wtB a := by
  have h1 : ∀ e : Fin n → Bool, noiseProb τ e * walsh a e =
      fprod n (fun i => (if e i then τ else 1 - τ) * (if a i && e i then (-1 : R) else 1)) := by
    intro e; unfold noiseProb walsh; rw [fprod_mul]
  rw [esum_congr h1]
  rw [esum_fprod n (fun i b => (if b then τ else 1 - τ) * (if a i && b then (-1 : R) else 1))]
  have h3 : ∀ i, esum Bool (fun b => (if b then τ else 1 - τ) * (if a i && b then (-1 : R) else 1))
      = if a i then 1 - 2 * τ else 1 := by
    intro i
    rw [esum_bool]
    cases h : a i <;> simp <;> grind
  rw [fprod_congr' h3, fprod_ite_pw, pw_eq_pow]
  rfl
  where
    fprod_congr' {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) : fprod n f = fprod n g := by
      have : f = g := funext h
      rw [this]

end Noisy

section NoisyBound

/-- Bias bound (`noisy_character_bias_le`). A character of weight at least `d` has noisy bias at
most `|1 - 2 tau|^d` when `|1 - 2 tau| <= 1`, for rational `tau`. -/
theorem noisy_character_bias_le {n : Nat} (τ : Rat) (hτ : qabs (1 - 2 * τ) ≤ 1) (a : Fin n → Bool)
    (d : Nat) (hw : d ≤ wtB a) :
    qabs (esum (Fin n → Bool) (fun e => noiseProb τ e * walsh a e)) ≤ (qabs (1 - 2 * τ)) ^ d := by
  rw [noisy_character_bias, ← pw_eq_pow, ← pw_eq_pow]
  generalize 1 - 2 * τ = t at hτ ⊢
  have habs : ∀ w, qabs (pw t w) = pw (qabs t) w := by
    intro w
    induction w with
    | zero =>
      show qabs (1 : Rat) = 1
      exact qabs_of_nonneg (by decide)
    | succ w ih => simp only [pw]; rw [qabs_mul, ih]
  have hnn : ∀ w, 0 ≤ pw (qabs t) w := by
    intro w
    induction w with
    | zero => simp [pw]; grind
    | succ w ih =>
      simp only [pw]
      exact Rat.mul_nonneg ih (qabs_nonneg t)
  have hmono : ∀ j, pw (qabs t) (d + j) ≤ pw (qabs t) d := by
    intro j
    induction j with
    | zero => exact Rat.le_refl
    | succ j ih =>
      show pw (qabs t) (d + j) * qabs t ≤ _
      have h1 := Rat.mul_le_mul_of_nonneg_left hτ (hnn (d + j))
      have : pw (qabs t) (d + j) * 1 = pw (qabs t) (d + j) := by grind
      grind
  rw [habs]
  have := hmono (wtB a - d)
  rw [show d + (wtB a - d) = wtB a by omega] at this
  exact this

end NoisyBound

/-! ## 3. Simplicity of matrix rings -/

section MatrixRing

variable {K : Type u} [Fld K] {n : Nat}

/-- Square matrices over `K`. -/
abbrev Mat (K : Type u) (n : Nat) := Fin n → Fin n → K

namespace Mat

/-- Matrix product. -/
def mul (A B : Mat K n) : Mat K n := fun i j => fsum n (fun l => A i l * B l j)

/-- Matrix sum. -/
def add (A B : Mat K n) : Mat K n := fun i j => A i j + B i j

/-- The zero matrix. -/
def zero : Mat K n := fun _ _ => 0

/-- The identity matrix. -/
def one : Mat K n := fun i j => if i = j then 1 else 0

/-- The matrix unit with a single entry `1` at `(p, q)`. -/
def unit (p q : Fin n) : Mat K n := fun i j => (if i = p then 1 else 0) * (if j = q then 1 else 0)

/-- The scalar matrix `c * I`. -/
def scalar (c : K) : Mat K n := fun i j => if i = j then c else 0

/-- Sum of a family of matrices. -/
def sum (m : Nat) (f : Fin m → Mat K n) : Mat K n := fun i j => fsum m (fun p => f p i j)

theorem mul_one (B : Mat K n) : mul B one = B := by
  funext i j
  exact fsum_ite_mul' j (fun l => B i l)

theorem unit_mul (p i : Fin n) (A : Mat K n) :
    mul (unit p i) A = fun r c => (if r = p then (1 : K) else 0) * A i c := by
  funext r c
  unfold mul unit
  rw [fsum_congr (g := fun l => (if r = p then (1 : K) else 0) * ((if l = i then (1 : K) else 0) * A l c))
    (fun l => by grind), ← mul_fsum, fsum_ite_mul]

theorem mul_unit (B : Mat K n) (j q : Fin n) :
    mul B (unit j q) = fun r d => B r j * (if d = q then (1 : K) else 0) := by
  funext r d
  unfold mul unit
  rw [fsum_congr (g := fun l => (B r l * (if l = j then (1 : K) else 0)) * (if d = q then (1 : K) else 0))
    (fun l => by grind), ← fsum_mul, fsum_ite_mul']

theorem scalar_mul (c : K) (M : Mat K n) : mul (scalar c) M = fun r d => c * M r d := by
  funext r d
  unfold mul scalar
  rw [fsum_congr (g := fun l => c * ((if l = r then (1 : K) else 0) * M l d)) (fun l => by
    by_cases h : r = l
    · subst h; simp; grind
    · have : l ≠ r := fun e => h e.symm
      simp [h, this]; grind), ← mul_fsum, fsum_ite_mul]

theorem unit_sandwich (p i j q : Fin n) (A : Mat K n) :
    mul (mul (unit p i) A) (unit j q) = fun r d => A i j * unit p q r d := by
  rw [unit_mul, mul_unit]
  funext r d
  unfold unit
  grind

theorem one_eq_sum_unit : (one : Mat K n) = sum n (fun p => unit p p) := by
  funext r c
  unfold one sum unit
  by_cases h : r = c
  · subst h
    rw [fsum_single _ r (fun p hp => by simp [Ne.symm hp]; grind)]
    simp <;> grind
  · have : c ≠ r := fun e => h e.symm
    rw [fsum_single _ r (fun p hp => by simp [Ne.symm hp]; grind)]
    simp [h, this] <;> grind

end Mat

/-- A two-sided ideal of `M_n(K)`, as a predicate closed under addition and multiplication by
arbitrary matrices on both sides. -/
structure IsTwoSidedIdeal (I : Mat K n → Prop) : Prop where
  zero_mem : I Mat.zero
  add_mem : ∀ A B, I A → I B → I (Mat.add A B)
  mul_left : ∀ X A, I A → I (Mat.mul X A)
  mul_right : ∀ A X, I A → I (Mat.mul A X)

theorem IsTwoSidedIdeal.sum_mem {I : Mat K n → Prop} (hI : IsTwoSidedIdeal I) :
    ∀ (m : Nat) (f : Fin m → Mat K n), (∀ p, I (f p)) → I (Mat.sum m f)
  | 0, f, _ => by
    have : Mat.sum 0 f = Mat.zero := rfl
    rw [this]; exact hI.zero_mem
  | m + 1, f, h => by
    have : Mat.sum (m + 1) f = Mat.add (f 0) (Mat.sum m (fun p => f p.succ)) := rfl
    rw [this]
    exact hI.add_mem _ _ (h 0) (hI.sum_mem m _ (fun p => h _))

/-- An ideal containing a matrix with a nonzero entry contains every matrix. -/
theorem IsTwoSidedIdeal.eq_top {I : Mat K n → Prop} (hI : IsTwoSidedIdeal I) {A : Mat K n}
    (hA : I A) {i j : Fin n} (hij : A i j ≠ 0) : ∀ B, I B := by
  have hE : ∀ p q, I (Mat.unit p q) := by
    intro p q
    have h1 := hI.mul_right _ (Mat.unit j q) (hI.mul_left (Mat.unit p i) A hA)
    have h3 := hI.mul_left (Mat.scalar (Fld.inv (A i j))) _ h1
    have e : Mat.mul (Mat.scalar (Fld.inv (A i j)))
        (Mat.mul (Mat.mul (Mat.unit p i) A) (Mat.unit j q)) = Mat.unit p q := by
      rw [Mat.unit_sandwich, Mat.scalar_mul]
      funext r d
      have := Fld.mul_inv_cancel _ hij
      grind
    rw [e] at h3
    exact h3
  have hOne : I (Mat.one : Mat K n) := by
    rw [Mat.one_eq_sum_unit]
    exact hI.sum_mem n _ (fun p => hE p p)
  intro B
  have := hI.mul_left B _ hOne
  rwa [Mat.mul_one] at this

/-- `matrix_ring_has_no_proper_two_sided_ideal`. Every two-sided ideal of `M_n(K)` over a field
`K` is zero or everything. -/
theorem matrix_ring_has_no_proper_two_sided_ideal (I : Mat K n → Prop) (hI : IsTwoSidedIdeal I) :
    (∀ A, I A → A = Mat.zero) ∨ (∀ A, I A) := by
  by_cases h : ∃ A, I A ∧ ∃ i j, A i j ≠ 0
  · obtain ⟨A, hA, i, j, hij⟩ := h
    exact Or.inr (hI.eq_top hA hij)
  · refine Or.inl (fun A hA => ?_)
    funext i j
    exact Classical.byContradiction (fun hne => h ⟨A, hA, i, j, hne⟩)

/-- `matrix_hom_injective_of_ne_zero`. A map from `M_n(K)` to a ring that preserves sums and
products and is not identically zero is injective: `M_n(K)` has no nontrivial quotient. -/
theorem matrix_hom_injective_of_ne_zero {S : Type v} [Ring S] (f : Mat K n → S)
    (hadd : ∀ A B, f (Mat.add A B) = f A + f B) (hmul : ∀ A B, f (Mat.mul A B) = f A * f B)
    (hne : ∃ A, f A ≠ 0) : Function.Injective f := by
  have hz : f Mat.zero = 0 := by
    have h := hadd Mat.zero Mat.zero
    have e : Mat.add (Mat.zero : Mat K n) Mat.zero = Mat.zero := by
      funext i j; unfold Mat.add Mat.zero; grind
    rw [e] at h
    grind
  have hI : IsTwoSidedIdeal (fun X : Mat K n => f X = 0) :=
    { zero_mem := hz
      add_mem := fun A B hA hB => by rw [hadd, hA, hB]; grind
      mul_left := fun X A hA => by rw [hmul, hA]; grind
      mul_right := fun A X hA => by rw [hmul, hA]; grind }
  intro A B hAB
  let D : Mat K n := fun i j => A i j - B i j
  have hD : Mat.add D B = A := by
    funext i j; unfold Mat.add; show A i j - B i j + B i j = A i j; grind
  have hfD : f D = 0 := by
    have h := hadd D B
    rw [hD] at h
    grind
  funext i j
  apply Classical.byContradiction
  intro hne'
  have hDij : D i j ≠ 0 := fun h0 => hne' (Fld.eq_of_sub_eq_zero h0)
  obtain ⟨M, hM⟩ := hne
  exact hM (hI.eq_top hfD hDij M)

/-- Unital form: a ring homomorphism from `M_n(K)` into a nonzero ring is injective. -/
theorem matrix_hom_injective {S : Type v} [Ring S] (f : Mat K n → S)
    (hadd : ∀ A B, f (Mat.add A B) = f A + f B) (hmul : ∀ A B, f (Mat.mul A B) = f A * f B)
    (hone : f Mat.one = 1) (hS : (1 : S) ≠ 0) : Function.Injective f :=
  matrix_hom_injective_of_ne_zero f hadd hmul ⟨Mat.one, by rw [hone]; exact hS⟩

end MatrixRing

/-! ## 4. Ramp plus mask -/

section Nested

theorem esum_sub {α : Type v} [FinEnum α] {R : Type u} [CommRing R] (f g : α → R) :
    esum α (fun a => f a - g a) = esum α f - esum α g := by
  have h := esum_add (α := α) (fun a => f a - g a) g
  have e : esum α (fun a => (f a - g a) + g a) = esum α f := esum_congr (fun a => by grind)
  rw [e] at h
  grind

theorem esum_le {α : Type v} [FinEnum α] (f g : α → Rat) (h : ∀ a, f a ≤ g a) :
    esum α f ≤ esum α g := by
  unfold esum
  apply lsum_le
  · simp
  · intro i h1 h2
    simp only [List.getElem_map]
    exact h _

theorem esum_nonneg {α : Type v} [FinEnum α] (f : α → Rat) (h : ∀ a, 0 ≤ f a) : 0 ≤ esum α f := by
  unfold esum
  apply lsum_nonneg
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact h a

theorem qabs_esum_le {α : Type v} [FinEnum α] (f : α → Rat) :
    qabs (esum α f) ≤ esum α (fun a => qabs (f a)) := by
  unfold esum
  have := lsum_abs_le ((elems (α := α)).map f)
  rw [List.map_map] at this
  exact this

theorem ncast_pos_rat : ∀ c : Nat, 0 < c → (0 : Rat) < ncast c
  | 0, h => by omega
  | c + 1, _ => by
    rw [ncast_succ]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp; grind
    · have := ncast_pos_rat c hc
      grind

section Averages

variable {F : Type u} [Fld F] [DecidableEq F] [FinEnum F] {n k : Nat}

theorem card_fn_pos : 0 < card (Fin n → F) :=
  have : Inhabited (Fin n → F) := ⟨fun _ => 0⟩
  card_pos

/-- Averages version of `dual_distance_fools_low_degree` for rational-valued tests. -/
theorem dual_distance_fools_low_degree_avg {A : Fin n → Fin k → F} {d : Nat}
    (hd : DualDistanceGE A d) (f : (Fin n → F) → Rat) (hf : LowFeature d f) :
    esum (Fin k → F) (fun x => f (mulVec A x)) / ncast (card (Fin k → F)) =
      esum (Fin n → F) f / ncast (card (Fin n → F)) := by
  have h := dual_distance_fools_low_degree hd f hf
  have h1 := ncast_pos_rat _ (card_fn_pos (F := F) (n := n))
  have h2 := ncast_pos_rat _ (card_fn_pos (F := F) (n := k))
  generalize (ncast (card (Fin n → F)) : Rat) = N at *
  generalize (ncast (card (Fin k → F)) : Rat) = M at *
  generalize esum (Fin k → F) (fun x => f (mulVec A x)) = S at *
  generalize esum (Fin n → F) f = T at *
  have hN : N ≠ 0 := by grind
  have hM : M ≠ 0 := by grind
  grind

end Averages

variable {G : Type u} [FinEnum G] [IntModule G]

/-- Distribution of `Z + M` for independent `Z ~ p`, `M ~ q`. -/
def conv (p q : G → Rat) (v : G) : Rat := esum G (fun z => p z * q (v - z))

/-- The uniform distribution. -/
def unif : G → Rat := fun _ => 1 / ncast (card G)

/-- Total variation distance `(1/2) sum_v |p v - q v|`. -/
def tv (p q : G → Rat) : Rat := esum G (fun v => qabs (p v - q v)) / 2

theorem tv_nonneg (p q : G → Rat) : 0 ≤ tv p q := by
  unfold tv
  have := esum_nonneg (fun v => qabs (p v - q v)) (fun v => qabs_nonneg _)
  grind

theorem tv_symm (p q : G → Rat) : tv p q = tv q p := by
  unfold tv
  rw [esum_congr (fun v => qabs_sub_comm (p v) (q v))]

theorem tv_triangle (p q r : G → Rat) : tv p r ≤ tv p q + tv q r := by
  unfold tv
  have h : esum G (fun v => qabs (p v - r v)) ≤
      esum G (fun v => qabs (p v - q v)) + esum G (fun v => qabs (q v - r v)) := by
    rw [← esum_add]
    apply esum_le
    intro v
    have := qabs_add_le (p v - q v) (q v - r v)
    have e : p v - q v + (q v - r v) = p v - r v := by grind
    rw [e] at this
    exact this
  grind

theorem conv_unif_right (p : G → Rat) (hp : esum G p = 1) : conv p unif = unif := by
  funext v
  unfold conv unif
  rw [esum_mul_right, hp]
  grind

theorem conv_unif_left (q : G → Rat) (hq : esum G q = 1) : conv unif q = unif := by
  funext v
  unfold conv unif
  rw [esum_mul_left]
  have : esum G (fun z => q (v - z)) = esum G q :=
    esum_equiv (fun z => v - z) (fun z => v - z) (fun z => by grind) (fun z => by grind) q
  rw [this, hq]
  grind

/-- Adding an independent noise term cannot increase total variation distance. -/
theorem tv_conv_le (p a b : G → Rat) (hp : ∀ z, 0 ≤ p z) (hp1 : esum G p = 1) :
    tv (conv p a) (conv p b) ≤ tv a b := by
  unfold tv
  have step1 : ∀ v, qabs (conv p a v - conv p b v) ≤
      esum G (fun z => p z * qabs (a (v - z) - b (v - z))) := by
    intro v
    have e : conv p a v - conv p b v = esum G (fun z => p z * (a (v - z) - b (v - z))) := by
      unfold conv
      rw [← esum_sub]
      exact esum_congr (fun z => by grind)
    rw [e]
    have h := qabs_esum_le (fun z => p z * (a (v - z) - b (v - z)))
    have heq : esum G (fun z => qabs (p z * (a (v - z) - b (v - z)))) =
        esum G (fun z => p z * qabs (a (v - z) - b (v - z))) :=
      esum_congr (fun z => by rw [qabs_mul, qabs_of_nonneg (hp z)])
    rw [heq] at h
    exact h
  have step2 : ∀ z, esum G (fun v => p z * qabs (a (v - z) - b (v - z))) =
      p z * esum G (fun w => qabs (a w - b w)) := by
    intro z
    rw [esum_mul_left]
    congr 1
    exact esum_equiv (fun v => v - z) (fun w => w + z) (fun v => by grind) (fun w => by grind)
      (fun w => qabs (a w - b w))
  have : esum G (fun v => qabs (conv p a v - conv p b v)) ≤ esum G (fun w => qabs (a w - b w)) := by
    calc esum G (fun v => qabs (conv p a v - conv p b v))
        ≤ esum G (fun v => esum G (fun z => p z * qabs (a (v - z) - b (v - z)))) := esum_le _ _ step1
      _ = esum G (fun z => esum G (fun v => p z * qabs (a (v - z) - b (v - z)))) := esum_comm _
      _ = esum G (fun z => p z * esum G (fun w => qabs (a w - b w))) := esum_congr step2
      _ = esum G (fun w => qabs (a w - b w)) := by rw [esum_mul_right, hp1]; grind
  grind

/-- Theorem 4 (`nested_security`). Let the view be `Z + M` with `Z ~ ramp` and `M ~ mask`
independent probability distributions on a finite abelian group.
* If the ramp part is uniform, the view is exactly uniform for every mask distribution.
* For every ramp distribution, the view is within `tv mask unif` of uniform, so two views (for
  two different ramp distributions, e.g. two secrets) are within `2 * tv mask unif` of each other:
  the view is at least as hard to distinguish as the mask alone. -/
theorem nested_security (ramp mask ramp' : G → Rat)
    (hr : ∀ z, 0 ≤ ramp z) (hr1 : esum G ramp = 1)
    (hr' : ∀ z, 0 ≤ ramp' z) (hr1' : esum G ramp' = 1)
    (hm1 : esum G mask = 1) :
    (ramp = unif → conv ramp mask = unif)
    ∧ tv (conv ramp mask) unif ≤ tv mask unif
    ∧ tv (conv ramp mask) (conv ramp' mask) ≤ 2 * tv mask unif := by
  have hA : tv (conv ramp mask) unif ≤ tv mask unif := by
    have := tv_conv_le ramp mask unif hr hr1
    rw [conv_unif_right ramp hr1] at this
    exact this
  have hB : tv (conv ramp' mask) unif ≤ tv mask unif := by
    have := tv_conv_le ramp' mask unif hr' hr1'
    rw [conv_unif_right ramp' hr1'] at this
    exact this
  refine ⟨?_, hA, ?_⟩
  · intro h; subst h; exact conv_unif_left mask hm1
  · have := tv_triangle (conv ramp mask) unif (conv ramp' mask)
    rw [tv_symm unif] at this
    grind

end Nested

/-! ## A concrete code satisfying the hypothesis -/

section Example

/-- `Z/2` as a field. -/
noncomputable local instance fin2Fld : Fld (Fin 2) := primeFld 2 ⟨by decide, fun d h1 h2 => by omega⟩

/-- Generator matrix of the `[3, 2]` even-weight code over `F_2`; its dual is the repetition code,
of minimum weight `3`. -/
def parityA : Fin 3 → Fin 2 → Fin 2
  | 0, 0 => 1
  | 0, 1 => 0
  | 1, 0 => 0
  | 1, 1 => 1
  | 2, _ => 1

theorem parity_dual_distance : DualDistanceGE parityA 3 := by
  intro w ⟨i, hi⟩ hw
  have e0 := congrFun hw 0
  have e1 := congrFun hw 1
  unfold vecMul at e0 e1
  simp only [fsum, parityA] at e0 e1
  have hwt : wt w = (if w 0 != 0 then 1 else 0) + ((if w 1 != 0 then 1 else 0) +
      (if w 2 != 0 then 1 else 0)) := by
    unfold wt
    rw [countP_finRange_succ, countP_finRange_succ, countP_finRange_succ]
    simp
  have e0' : w 0 * 1 + (w 1 * 0 + (w 2 * 1 + 0)) = 0 := e0
  have e1' : w 0 * 0 + (w 1 * 1 + (w 2 * 1 + 0)) = 0 := e1
  have hne : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
    match i, hi with
    | 0, hi => exact Or.inl hi
    | 1, hi => exact Or.inr (Or.inl hi)
    | 2, hi => exact Or.inr (Or.inr hi)
  rw [hwt]
  revert e0' e1' hne
  generalize w 0 = a
  generalize w 1 = b
  generalize w 2 = c
  revert a b c
  decide

/-- Instance of Theorem 1: every function of at most two coordinates of a uniform codeword of the
`[3, 2]` even-weight code has the same expectation as under the uniform distribution on `F_2^3`. -/
theorem parity_code_low_feature (f : (Fin 3 → Fin 2) → Int) (hf : LowFeature 3 f) :
    ncast (card (Fin 3 → Fin 2)) * esum (Fin 2 → Fin 2) (fun x => f (mulVec parityA x)) =
      ncast (card (Fin 2 → Fin 2)) * esum (Fin 3 → Fin 2) f :=
  dual_distance_fools_low_degree parity_dual_distance f hf

/-- The bound is sharp: the parity of all three coordinates is a function of three coordinates
and is constant on the code, so it distinguishes. -/
theorem parity_code_three_coordinates_distinguish :
    ¬ (ncast (card (Fin 3 → Fin 2)) *
        esum (Fin 2 → Fin 2) (fun x => (if (mulVec parityA x) 0 + (mulVec parityA x) 1 +
          (mulVec parityA x) 2 = 0 then (1 : Int) else 0)) =
      ncast (card (Fin 2 → Fin 2)) *
        esum (Fin 3 → Fin 2) (fun c => (if c 0 + c 1 + c 2 = 0 then (1 : Int) else 0))) := by
  decide

end Example

/-! ## 5. Cohort-intersection de-anonymization separation: random re-sampling vs sticky `EpochDirectory` -/

section CohortIntersection

/-- Indicator that a decoy remains in the cohort across all `m` turn transitions (`m + 1` turns). -/
def allStay {R : Type u} [CommRing R] {m : Nat} (stay : Fin m → Bool) : R :=
  fprod m (fun i => if stay i then (1 : R) else 0)

/-- Exact survival expectation `sum_{stay} Pr_rho[stay] * allStay(stay) = rho^m` in any commutative ring. -/
theorem decoy_all_turns_survival_prob {R : Type u} [CommRing R] {m : Nat} (ρ : R) :
    esum (Fin m → Bool) (fun stay => noiseProb ρ stay * allStay stay) = ρ ^ m := by
  have h1 : ∀ stay : Fin m → Bool, noiseProb ρ stay * allStay stay =
      fprod m (fun i => (if stay i then ρ else 1 - ρ) * (if stay i then (1 : R) else 0)) := by
    intro stay; unfold noiseProb allStay; rw [fprod_mul]
  rw [esum_congr h1]
  let g : Fin m → Bool → R := fun _ b => (if b then ρ else 1 - ρ) * (if b then (1 : R) else 0)
  calc
    esum (Fin m → Bool) (fun e => fprod m (fun i => g i (e i)))
      = fprod m (fun i => esum Bool (g i)) := esum_fprod m g
    _ = ρ ^ m := by
      have h2 : ∀ i : Fin m, esum Bool (g i) = ρ := by
        intro i; dsimp [g]; rw [esum_bool]; simp; grind
      have hcongr : (fun i : Fin m => esum Bool (g i)) = (fun _ : Fin m => ρ) := funext h2
      have hconst : ∀ k : Nat, fprod k (fun _ => ρ) = pw ρ k := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          simp only [fprod, pw, ih]
          exact CommSemiring.mul_comm _ _
      rw [hcongr, hconst, pw_eq_pow]

/-- Expected intersection cardinality `|C_0 ∩ ... ∩ C_m|` of the sender (`1`) plus `B - 1`
    independent cohort decoys each retained per transition with probability `ρ`. -/
def expectedCohortIntersection {R : Type u} [CommRing R] (B m : Nat) (ρ : R) : R :=
  1 + ncast (B - 1) * esum (Fin m → Bool) (fun stay => noiseProb ρ stay * allStay stay)

private theorem pw_one_eq {R : Type u} [CommRing R] : ∀ k : Nat, pw (1 : R) k = 1
  | 0 => rfl
  | k + 1 => by simp only [pw, pw_one_eq k]; exact Semiring.mul_one 1

/-- Theorem 5a (`cohort_intersection_expectation`).
    1. For any retention probability `ρ`, `expectedCohortIntersection B m ρ = 1 + (B - 1) * ρ^m`.
    2. For intra-epoch sticky `EpochDirectory` cohort pinning (`ρ = 1`, `1 ≤ B`), the expected
       intersection size is identically `B` for every conversation length `m`. -/
theorem cohort_intersection_expectation {R : Type u} [CommRing R] (B m : Nat) (ρ : R) :
    expectedCohortIntersection B m ρ = 1 + ncast (B - 1) * (ρ ^ m) ∧
    (1 ≤ B → expectedCohortIntersection B m (1 : R) = ncast B) := by
  have hclosed : expectedCohortIntersection B m ρ = 1 + ncast (B - 1) * (ρ ^ m) := by
    unfold expectedCohortIntersection
    rw [decoy_all_turns_survival_prob]
  refine ⟨hclosed, fun hB => ?_⟩
  unfold expectedCohortIntersection
  rw [decoy_all_turns_survival_prob, ← pw_eq_pow, pw_one_eq]
  have hBsucc : B = (B - 1) + 1 := by omega
  conv => rhs; rw [hBsucc, ncast_succ]
  grind

private theorem ncast_rat : ∀ k : Nat, ncast (R := Rat) k = (k : Rat)
  | 0 => rfl
  | k + 1 => by rw [ncast_succ, ncast_rat k]; push_cast; rfl

private theorem rat_pow_nonneg {x : Rat} (hx : 0 ≤ x) : ∀ m : Nat, 0 ≤ pw x m
  | 0 => by simp [pw]; grind
  | m + 1 => by simp only [pw]; exact Rat.mul_nonneg (rat_pow_nonneg hx m) hx

private theorem rat_pow_strict_mono {x y : Rat} (hx : 0 ≤ x) (hxy : x < y) :
    ∀ m : Nat, 1 ≤ m → pw x m < pw y m
  | 0, hm => by omega
  | 1, _ => by simpa [pw] using hxy
  | m + 2, _ => by
    have ih := rat_pow_strict_mono hx hxy (m + 1) (by omega)
    have hy_pos : 0 < y := by grind
    have hxm_nn : 0 ≤ pw x (m + 1) := rat_pow_nonneg hx (m + 1)
    change pw x (m + 1) * x < pw y (m + 1) * y
    have hle : pw x (m + 1) * x ≤ pw x (m + 1) * y :=
      Rat.mul_le_mul_of_nonneg_left (by grind) hxm_nn
    have hlt : pw x (m + 1) * y < pw y (m + 1) * y := by
      have hd : 0 < (pw y (m + 1) - pw x (m + 1)) * y :=
        Rat.mul_pos (by grind) hy_pos
      grind
    grind

private theorem cohort_drop_floor_aux {α : Type v} [DecidableEq α] (c0 : List α) :
    ∀ (epochs : List (List α)) (d_max : Nat),
      (∀ ci ∈ epochs, (c0.filter (fun u => !decide (u ∈ ci))).length ≤ d_max) →
      c0.length ≤ (c0.filter (fun u => epochs.all (fun ci => decide (u ∈ ci)))).length + epochs.length * d_max
  | [], d_max, _ => by
    have htrue : c0.filter (fun _ => true) = c0 := by
      induction c0 with | nil => rfl | cons x xs ih => simp [ih]
    simp [htrue]
  | ci :: rest, d_max, hdrop => by
    have hp := hdrop ci List.mem_cons_self
    have ih := cohort_drop_floor_aux c0 rest d_max (fun cj hcj => hdrop cj (List.mem_cons_of_mem ci hcj))
    have hsplit : ∀ xs : List α,
        xs.length ≤ (xs.filter (fun u => decide (u ∈ ci) && rest.all (fun cj => decide (u ∈ cj)))).length +
                    (xs.filter (fun u => !decide (u ∈ ci))).length +
                    (xs.filter (fun u => !(rest.all (fun cj => decide (u ∈ cj))))).length := by
      intro xs; induction xs with
      | nil => simp
      | cons x xs' ihr =>
        simp only [List.filter_cons, List.length_cons]
        cases decide (x ∈ ci) <;> cases rest.all (fun cj => decide (x ∈ cj)) <;> simp_all <;> omega
    have hcompl : ∀ xs : List α,
        (xs.filter (fun u => rest.all (fun cj => decide (u ∈ cj)))).length +
        (xs.filter (fun u => !(rest.all (fun cj => decide (u ∈ cj))))).length = xs.length := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs' ihr =>
        simp only [List.filter_cons, List.length_cons]
        cases rest.all (fun cj => decide (x ∈ cj)) <;> simp_all <;> omega
    have h1 := hsplit c0
    have h2 := hcompl c0
    simp only [List.all_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Theorem 5b (`sticky_vs_random_cohort_separation`).
    For any cohort size `B ≥ 2` and multi-turn horizon `m ≥ 1`:
    1. Whenever naive random retention `ρ_rand = (B - 1) / (U - 1)` satisfies `0 ≤ ρ_rand < 1 - c`
       (`c` the `StickyCohortGuard` per-epoch churn cap), random re-sampling strictly degrades
       expected anonymity relative to sticky `EpochDirectory` cohort pinning:
       `expectedCohortIntersection B m ρ_rand < expectedCohortIntersection B m (1 - c)`.
    2. Against an arbitrary (even correlated/adversarial) churn schedule `epochs` where at most
       `d_max` members of initial cohort `c0` (`c0.length = B`) depart per epoch, the deterministic
       intersection `c0 ∩ ⋂ epochs` retains at least `B - epochs.length * d_max` members. -/
theorem sticky_vs_random_cohort_separation {α : Type v} [DecidableEq α]
    (B m d_max : Nat) (hB : 2 ≤ B) (hm : 1 ≤ m)
    (ρ_rand c : Rat) (hρ0 : 0 ≤ ρ_rand) (hgap : ρ_rand < 1 - c)
    (c0 : List α) (hc0 : c0.length = B) (epochs : List (List α))
    (hChurn : ∀ ci ∈ epochs, (c0.filter (fun u => !decide (u ∈ ci))).length ≤ d_max) :
    expectedCohortIntersection B m ρ_rand < expectedCohortIntersection B m (1 - c) ∧
    B - epochs.length * d_max ≤ (c0.filter (fun u => epochs.all (fun ci => decide (u ∈ ci)))).length := by
  refine ⟨?_, ?_⟩
  · rw [(cohort_intersection_expectation B m ρ_rand).1,
        (cohort_intersection_expectation B m (1 - c)).1,
        ← pw_eq_pow, ← pw_eq_pow]
    have hp := rat_pow_strict_mono hρ0 hgap m hm
    have hBpos : (0 : Rat) < ((B - 1 : Nat) : Rat) := by
      exact_mod_cast (show 0 < B - 1 by omega)
    rw [ncast_rat]
    have hprod : ((B - 1 : Nat) : Rat) * (pw (1 - c) m - pw ρ_rand m) > 0 :=
      Rat.mul_pos hBpos (by grind)
    grind
  · have h := cohort_drop_floor_aux c0 epochs d_max hChurn
    rw [hc0] at h
    omega

/-- Theorem 5c (`deployed_b128_cohort_separation`).
    At deployed `CohortSize::B128` (`B = 128`, directory population `U = 4097`, `StickyCohortGuard`
    churn bound `c = 1 / 20`):
    - Naive per-turn random re-sampling (`ρ_rand = 127 / 4096`) collapses to strictly fewer than `2`
      expected survivors after just `T = 3` turns (`m = 2` transitions).
    - Intra-epoch sticky `EpochDirectory` pinning preserves all `128` members (`m = 2` and `m = 14`).
    - Across `2` epoch boundaries (`5%` independent churn) sticky pinning retains `> 115` expected members
      (deterministic worst-case floor `128 - 2 * 6 = 116`), and across `14` epoch boundaries (`15` epochs)
      retains `> 62` expected members. -/
theorem deployed_b128_cohort_separation :
    expectedCohortIntersection 128 2 (127 / 4096 : Rat) < 2 ∧
    expectedCohortIntersection 128 2 (1 : Rat) = 128 ∧
    expectedCohortIntersection 128 2 (19 / 20 : Rat) > 115 ∧
    expectedCohortIntersection 128 14 (19 / 20 : Rat) > 62 := by
  rw [(cohort_intersection_expectation 128 2 (127 / 4096 : Rat)).1,
      (cohort_intersection_expectation 128 2 (1 : Rat)).2 (by decide),
      (cohort_intersection_expectation 128 2 (19 / 20 : Rat)).1,
      (cohort_intersection_expectation 128 14 (19 / 20 : Rat)).1,
      ← pw_eq_pow, ← pw_eq_pow, ← pw_eq_pow,
      ncast_rat, ncast_rat]
  dsimp only [pw]
  refine ⟨by grind, by grind, by grind, by grind⟩

end CohortIntersection

/-! ## 6. Post-commit Freivalds fibre exactness & `DRGCODE1` coded `(K, N)` relay-disjoint recovery -/

section PostCommitAndCodedOnion

/-- Inner product `⟨u, v⟩ = sum_j u_j * v_j` over `F^w`. -/
def dotVec {F : Type u} [Fld F] {w : Nat} (u v : Fin w → F) : F :=
  fsum w (fun j => u j * v j)

/-- Honest strip matvec `y = X W ∈ F^w` (`y_col = sum_row X_row * W_{row, col}`). -/
def honestMatVec {F : Type u} [Fld F] {K w : Nat} (X : Fin K → F) (W : Fin K → Fin w → F) : Fin w → F :=
  fun col => fsum K (fun row => X row * W row col)

/-- Verifier spark projection `u = W γ ∈ F^K` (`u_row = sum_col W_{row, col} * γ_col`). -/
def sparkProbe {F : Type u} [Fld F] {K w : Nat} (W : Fin K → Fin w → F) (γ : Fin w → F) : Fin K → F :=
  fun row => fsum w (fun col => W row col * γ col)

theorem dotVec_honestMatVec {F : Type u} [Fld F] {K w : Nat}
    (X : Fin K → F) (W : Fin K → Fin w → F) (γ : Fin w → F) :
    dotVec (honestMatVec X W) γ = dotVec X (sparkProbe W γ) := by
  unfold dotVec honestMatVec sparkProbe
  have hL : ∀ col : Fin w, fsum K (fun row => X row * W row col) * γ col =
      fsum K (fun row => X row * (W row col * γ col)) := by
    intro col; rw [fsum_mul]; exact fsum_congr (fun row => by grind)
  have hR : ∀ row : Fin K, X row * fsum w (fun col => W row col * γ col) =
      fsum w (fun col => X row * (W row col * γ col)) := by
    intro row; rw [mul_fsum]
  rw [fsum_congr hL, fsum_congr hR, fsum_comm]

/-- Theorem 6a (`postcommit_freivalds_exact_cheat_rate`).
    For any finite field `F` (`[Fld F] [DecidableEq F] [FinEnum F]`) and any Phase-1 adversary
    `adv : (Fin K → F) → (Fin K → Fin w → F) → (Fin w → F)` committing `y := adv X W` before
    `γ : Fin w → F` is sampled:
    1. Honest Completeness (`0` false positives): `dotVec (honestMatVec X W) γ = dotVec X (sparkProbe W γ)`
       for every `γ ∈ F^w` (proved by `fsum_comm`, zero `P → P`).
    2. Exact Schwartz–Zippel Fibre Cardinality: Whenever `adv X W ≠ honestMatVec X W`, the
       accepting challenge set `{γ ∈ F^w | dotVec (adv X W) γ - dotVec X (sparkProbe W γ) = 0}` has
       exact cardinality `|F^w| / |F|` (`acceptCount * card F = card (Fin w → F)`), i.e. cheat
       probability identically `1 / |F|`! -/
theorem postcommit_freivalds_exact_cheat_rate
    {F : Type u} [Fld F] [DecidableEq F] [FinEnum F] {K w : Nat}
    (adv : (Fin K → F) → (Fin K → Fin w → F) → (Fin w → F))
    (X : Fin K → F) (W : Fin K → Fin w → F) :
    (∀ γ : Fin w → F, dotVec (honestMatVec X W) γ = dotVec X (sparkProbe W γ)) ∧
    (adv X W ≠ honestMatVec X W →
      fibreCount (fun γ : Fin w → F => dotVec (adv X W) γ - dotVec X (sparkProbe W γ)) 0 * card F =
        card (Fin w → F)) := by
  refine ⟨dotVec_honestMatVec X W, fun hNe => ?_⟩
  let y := adv X W
  let hY := honestMatVec X W
  let φ : (Fin w → F) → F := fun γ => dotVec y γ - dotVec X (sparkProbe W γ)
  have hφ_eq : ∀ γ : Fin w → F, φ γ = fsum w (fun j => (y j - hY j) * γ j) := by
    intro γ
    dsimp only [φ, hY]
    rw [← dotVec_honestMatVec X W γ]
    unfold dotVec
    have hsub : fsum w (fun j => y j * γ j) - fsum w (fun j => honestMatVec X W j * γ j) =
        fsum w (fun j => y j * γ j + -1 * (honestMatVec X W j * γ j)) := by
      have hneg : -fsum w (fun j => honestMatVec X W j * γ j) =
          fsum w (fun j => -1 * (honestMatVec X W j * γ j)) := by
        rw [← fsum_neg]; exact fsum_congr (fun j => by grind)
      have : fsum w (fun j => y j * γ j) - fsum w (fun j => honestMatVec X W j * γ j) =
          fsum w (fun j => y j * γ j) + -fsum w (fun j => honestMatVec X W j * γ j) := by grind
      rw [this, hneg, ← fsum_add]
    rw [hsub]
    exact fsum_congr (fun j => by grind)
  have hAdd : ∀ γ₁ γ₂ : Fin w → F, φ (γ₁ + γ₂) = φ γ₁ + φ γ₂ := by
    intro γ₁ γ₂
    rw [hφ_eq, hφ_eq, hφ_eq, ← fsum_add]
    exact fsum_congr (fun j => by simp only [pi_add_apply]; grind)
  have hex : ∃ j₀ : Fin w, y j₀ - hY j₀ ≠ 0 := by
    apply Classical.byContradiction
    intro hno
    apply hNe
    funext j
    apply Fld.eq_of_sub_eq_zero
    exact Classical.byContradiction (fun hj => hno ⟨j, hj⟩)
  obtain ⟨j₀, hj₀⟩ := hex
  have hSurj : ∀ b : F, ∃ γ : Fin w → F, φ γ = b := by
    intro b
    refine ⟨fun j => if j = j₀ then Fld.inv (y j₀ - hY j₀) * b else 0, ?_⟩
    rw [hφ_eq]
    rw [fsum_single _ j₀ (fun j hj => by simp [hj]; grind)]
    simp only [↓reduceIte]
    have hinv := Fld.mul_inv_cancel (y j₀ - hY j₀) hj₀
    calc
      (y j₀ - hY j₀) * (Fld.inv (y j₀ - hY j₀) * b)
        = ((y j₀ - hY j₀) * Fld.inv (y j₀ - hY j₀)) * b := (Semiring.mul_assoc _ _ _).symm
      _ = b := by rw [hinv, Semiring.one_mul]
  exact (card_eq_fibre_mul φ hAdd hSurj).symm

/-- A message coded over `N` circuits survives `N - K` bad relays (`onion/crates/dregg-onion/src/coded.rs`).

Circuit `c` runs over the relays `relayAt c 0 .. relayAt c 2`, no relay serves twice, and `c` carries the evaluation
at `α c` of the polynomial with coefficients `msg`. A faulty relay may do anything to the circuits it is on (`hit`);
what arrives on the others is what was sent. Then:

* at most one circuit is hit per faulty relay;
* some `K` circuits are not hit;
* any `K` distinct circuits that are not hit give back `msg`, by interpolation of what arrived on them. -/
theorem coded_kn_relay_disjoint_recovery
    {F : Type u} [Fld F] [DecidableEq F] {RelayId : Type v} [DecidableEq RelayId]
    {K N : Nat} (hKN : K ≤ N)
    (relayAt : Fin N → Fin 3 → RelayId)
    (hDisjoint : ∀ c₁ h₁ c₂ h₂, relayAt c₁ h₁ = relayAt c₂ h₂ → c₁ = c₂ ∧ h₁ = h₂)
    (faultyRelays : List RelayId) (hFaults : faultyRelays.length ≤ N - K)
    (msg : Fin K → F) (α : Fin N → F) (hα : Function.Injective α) (arrived : Fin N → F) :
    let hit : Fin N → Bool := fun c =>
      decide (relayAt c 0 ∈ faultyRelays ∨ relayAt c 1 ∈ faultyRelays ∨ relayAt c 2 ∈ faultyRelays)
    (∀ c, hit c = false → arrived c = DropletSwarm.eval (List.ofFn msg) (α c)) →
    ((List.finRange N).filter hit).length ≤ faultyRelays.length ∧
    (∃ pick : Fin K → Fin N, Function.Injective pick ∧ ∀ j, hit (pick j) = false) ∧
    (∀ pick : Fin K → Fin N, Function.Injective pick → (∀ j, hit (pick j) = false) →
      (fun t : Fin K => DropletSwarm.coef
        (DropletSwarm.interpolate (fun j => α (pick j)) (fun j => arrived (pick j))) t.val) = msg) := by
  intro hit hArrived
  let badCircuits := (List.finRange N).filter hit
  let goodCircuits := (List.finRange N).filter (fun c => !hit c)
  let wit : Fin N → RelayId := fun c =>
    if relayAt c 0 ∈ faultyRelays then relayAt c 0
    else if relayAt c 1 ∈ faultyRelays then relayAt c 1
    else relayAt c 2
  have hwit_inj : Function.Injective wit := by
    intro c₁ c₂ heq
    dsimp only [wit] at heq
    split at heq <;> split at heq
    all_goals try exact (hDisjoint _ _ _ _ heq).1
    all_goals (
      split at heq
      all_goals try exact (hDisjoint _ _ _ _ heq).1
      all_goals (split at heq <;> exact (hDisjoint _ _ _ _ heq).1))
  have hwit_sub : badCircuits.map wit ⊆ faultyRelays := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨c, hc, rfl⟩
    have hhit : relayAt c 0 ∈ faultyRelays ∨ relayAt c 1 ∈ faultyRelays ∨ relayAt c 2 ∈ faultyRelays :=
      of_decide_eq_true (List.mem_filter.mp hc).2
    dsimp only [wit]
    rcases hhit with h0 | h1 | h2 <;> split <;> try assumption
    all_goals (split <;> assumption)
  have hMapNd : (badCircuits.map wit).Nodup :=
    DropletSwarm.nodup_map_inj wit hwit_inj ((List.nodup_finRange N).filter _)
  have hBadLe : badCircuits.length ≤ faultyRelays.length := by
    simpa using List.Nodup.length_le_of_subset hMapNd hwit_sub
  have hPart : badCircuits.length + goodCircuits.length = N := by
    dsimp only [badCircuits, goodCircuits]
    have hsum : ∀ xs : List (Fin N),
        (xs.filter hit).length + (xs.filter (fun c => !hit c)).length = xs.length := by
      intro xs; induction xs with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.filter_cons, List.length_cons]
        cases hit x <;> simp_all <;> omega
    rw [hsum, List.length_finRange]
  have hGoodGe : K ≤ goodCircuits.length := by omega
  have hGoodNd : goodCircuits.Nodup := (List.nodup_finRange N).filter _
  refine ⟨hBadLe, ⟨fun j => goodCircuits[j.val]'(Nat.lt_of_lt_of_le j.isLt hGoodGe), ?_, ?_⟩, ?_⟩
  · intro a b hab
    rcases Nat.lt_trichotomy a.val b.val with h | h | h
    · exact absurd hab (List.pairwise_iff_getElem.mp hGoodNd _ _ _ (Nat.lt_of_lt_of_le b.isLt hGoodGe) h)
    · exact Fin.ext h
    · exact absurd hab.symm (List.pairwise_iff_getElem.mp hGoodNd _ _ _ (Nat.lt_of_lt_of_le a.isLt hGoodGe) h)
  · intro j
    have hm := (List.mem_filter.mp
      (List.getElem_mem (l := goodCircuits) (Nat.lt_of_lt_of_le j.isLt hGoodGe))).2
    simpa using hm
  · intro pick hPick hOk
    let pts : Fin K → F := fun j => α (pick j)
    let vals : Fin K → F := fun j => arrived (pick j)
    have hPts : Function.Injective pts := fun a b h => hPick (hα h)
    let recovered : Fin K → F := fun t => DropletSwarm.coef (DropletSwarm.interpolate pts vals) t.val
    have hListEq : List.ofFn recovered = List.ofFn msg := by
      apply DropletSwarm.eq_of_agree ((List.finRange K).map pts)
        (DropletSwarm.nodup_map_inj pts hPts (List.nodup_finRange K)) _ _
        (by simp) (by simp)
      intro s hs
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
      dsimp only [recovered]
      rw [DropletSwarm.eval_ofFn_coef _ K _ (DropletSwarm.length_interpolate_le pts vals),
        DropletSwarm.eval_interpolate hPts]
      exact hArrived (pick j) (hOk j)
    show recovered = msg
    funext i
    have := congrArg (fun l => l[i.val]?) hListEq
    simpa [List.getElem?_ofFn] using this

end PostCommitAndCodedOnion

end DragonsBreath.PositiveCryptanalysis
