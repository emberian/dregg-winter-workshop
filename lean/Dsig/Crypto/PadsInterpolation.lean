import Dsig.Crypto.ZkBaseFold

/-!
# `Dsig.Crypto.PadsInterpolation`

The algebra of [Dia25, Lemma 4.4], which `Dsig.Crypto.ZkBaseFold` assumed as `RightInverse`.

In the hiding BaseFold the pads are the coefficients of the high basis polynomials
`X_{2^l + j} = W_l · X_j` (`j < κ`), and the lemma says that for distinct domain points `u_i`
(`i < q ≤ κ`) at which `W_l` does not vanish, every target `(v_i)` is the pads' contribution
`Σ_j p_j X_{2^l+j}(u_i)` for some pads `p`. Here:

* `interpolate`: over a field, for distinct points `x_0, …, x_{k-1}` and any targets there is a
  polynomial of degree `< k` through them (Newton's construction: add a multiple of
  `Π_{i<k} (X - x_i)`, which vanishes at the earlier points and not at the next).
* `inSpan_of_poly`: if `h_j` has degree `j` with a nonzero leading coefficient (`h_j(X) =
  Σ_{t ≤ j} C_{j,t} X^t`, `C_{j,j} ≠ 0`), every polynomial of degree `< K` is a combination of
  `h_0, …, h_{K-1}`.
* `pads_right_inverse`: hence a shape whose high basis values factor as
  `H_{j,i} = w_i · h_j(x_i)` with distinct `x_i`, nonzero `w_i` and `q ≤ κ` has a right inverse
  of the pads map, and `basefold_simulator_of_triangular_pads` is
  `Dsig.Crypto.ZkBaseFold.basefold_simulator_bijection` without the hypothesis `hA`.

What this leaves to the concrete basis, as hypotheses of `pads_right_inverse`: that the novel
basis factors (`X_{2^l + j} = W_l · X_j`, so `w_i = W_l(u_i)` and `h_j = X_j`), that `X_j` has
degree `j` with a nonzero leading coefficient (it is a product of subspace polynomials of degrees
`2^b` for the bits `b` of `j`), and that `W_l` has no zero on the evaluation domain (the domain
`X^{d_0} + span(1, …, X^{d_0 - 1})` misses `span(1, …, X^{l-1})`, the zero set of `W_l`). The
Rust tests in `crates/dsig-binfield/src/zk_pcs.rs` check these on the shipped domain:
`pads_factor_has_no_zero_on_the_domain` (and that on the linear subspace its zeros are exactly
`span(1, …, X^{l-1})`), `high_basis_is_the_factor_times_the_low_basis` (every pad `j < κ`, and
`q = κ`), and `low_basis_has_degree_j` (`X_j` has degree exactly `j`, for the `j` it tries).
None of these is proved here. Distinctness of the queried points is what `sample_queries` gives (distinct fibers,
and the points of one fiber are distinct).

`no_right_inverse_with_repeated_points`: two equal queried points with equal weights give every
pad vector the same value at both, so there is no right inverse; `pads_map_not_onto_with_a_zero_factor`:
a zero `w_i` makes the target `1` at `i` unreachable.

[Dia25] Diamond. Zero-knowledge polynomial commitment in binary fields. ePrint 2025/1015.
-/

namespace Dsig.Crypto.PadsInterpolation

set_option autoImplicit false

open Lean.Grind
open Dsig.Crypto.ZkSumcheckChar2 (psum psum_add psum_mul_left psum_congr pprod)
open Dsig.Crypto.ZkBaseFold (Shape Coins RightInverse high view phi phiInv
  basefold_simulator_bijection phi_left_inverse)

section Field

variable {F : Type} [Field F]

theorem mul_ne_zero' {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have : b = a⁻¹ * (a * b) := by
    have h1 := Field.mul_inv_cancel ha
    calc b = (a * a⁻¹) * b := by rw [h1]; grind
      _ = a⁻¹ * (a * b) := by grind
  rw [h] at this; apply hb; rw [this]; grind

theorem pprod_ne_zero (f : Nat → F) : ∀ n, (∀ i, i < n → f i ≠ 0) → pprod n f ≠ 0
  | 0, _ => by simp only [pprod]; exact fun h => Field.zero_ne_one h.symm
  | n + 1, h => by
      simp only [pprod]
      exact mul_ne_zero' (pprod_ne_zero f n fun i hi => h i (by omega)) (h n (by omega))

theorem pprod_eq_zero (f : Nat → F) (i : Nat) (hf : f i = 0) : ∀ n, i < n → pprod n f = 0
  | 0, h => absurd h (by omega)
  | n + 1, h => by
      simp only [pprod]
      by_cases hi : i = n
      · subst hi; rw [hf]; grind
      · rw [pprod_eq_zero f i hf n (by omega)]; grind

/-- `f` is a polynomial of degree `< d`. -/
def Poly (d : Nat) (f : F → F) : Prop := ∃ a : Nat → F, ∀ X, f X = psum d (fun t => a t * X ^ t)

theorem psum_zero' (n : Nat) : psum n (fun _ => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [psum, ih]; grind

theorem poly_zero (d : Nat) : Poly d (fun _ => (0 : F)) :=
  ⟨fun _ => 0, fun X => by rw [psum_congr _ _ (fun _ => 0) fun _ _ => by grind, psum_zero']⟩

theorem poly_mono {d e : Nat} (h : d ≤ e) {f : F → F} (hf : Poly d f) : Poly e f := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun t => if t < d then a t else 0, fun X => ?_⟩
  rw [ha]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact psum_congr _ _ _ fun t ht => by simp [ht]
  | succ k ih =>
      rw [← Nat.add_assoc]; simp only [psum]
      rw [← ih (by omega)]
      have : ¬ d + k < d := by omega
      simp only [this, ↓reduceIte]; grind

theorem poly_add {d : Nat} {f g : F → F} (hf : Poly d f) (hg : Poly d g) : Poly d (fun X => f X + g X) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  refine ⟨fun t => a t + b t, fun X => ?_⟩
  dsimp only
  rw [ha, hb, ← psum_add]
  exact psum_congr _ _ _ fun t _ => by grind

theorem poly_smul {d : Nat} (c : F) {f : F → F} (hf : Poly d f) : Poly d (fun X => c * f X) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun t => c * a t, fun X => ?_⟩
  dsimp only
  rw [ha, ← psum_mul_left]
  exact psum_congr _ _ _ fun t _ => by grind

/-- Multiplying by `X - c` raises the degree bound by one. -/
theorem poly_mul_linear {d : Nat} (c : F) {f : F → F} (hf : Poly d f) :
    Poly (d + 1) (fun X => (X - c) * f X) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun t => (if t = 0 then 0 else a (t - 1)) - (if t < d then c * a t else 0), fun X => ?_⟩
  dsimp only
  rw [ha]
  -- `(X - c) Σ_{t<d} a_t X^t = Σ_{t<d} a_t X^{t+1} - Σ_{t<d} c a_t X^t`, and both sums are the
  -- `d + 1`-term sums of the two parts of the coefficient.
  have shift : ∀ n, psum (n + 1) (fun t => (if t = 0 then 0 else a (t - 1)) * X ^ t) =
      psum n (fun t => a t * X ^ (t + 1)) := by
    intro n
    induction n with
    | zero => simp only [psum]; simp; grind
    | succ n ih =>
        rw [psum, ih]; simp only [psum]
        have : n + 1 ≠ 0 := by omega
        simp only [this, ↓reduceIte, Nat.add_sub_cancel]
  have low : psum (d + 1) (fun t => (if t < d then c * a t else 0) * X ^ t) =
      psum d (fun t => c * a t * X ^ t) := by
    simp only [psum]
    rw [psum_congr d _ (fun t => c * a t * X ^ t) fun t ht => by simp [ht]]
    simp only [Nat.lt_irrefl, ↓reduceIte]; grind
  have split : psum (d + 1) (fun t => ((if t = 0 then 0 else a (t - 1)) -
      (if t < d then c * a t else 0)) * X ^ t) =
      psum (d + 1) (fun t => (if t = 0 then 0 else a (t - 1)) * X ^ t) -
        psum (d + 1) (fun t => (if t < d then c * a t else 0) * X ^ t) := by
    rw [← Dsig.Crypto.ZkSumcheckChar2.psum_sub]
    exact psum_congr _ _ _ fun t _ => by grind
  rw [split, shift, low]
  have e1 : psum d (fun t => a t * X ^ (t + 1)) = X * psum d (fun t => a t * X ^ t) := by
    rw [← psum_mul_left]; exact psum_congr _ _ _ fun t _ => by grind
  have e2 : psum d (fun t => c * a t * X ^ t) = c * psum d (fun t => a t * X ^ t) := by
    rw [← psum_mul_left]; exact psum_congr _ _ _ fun t _ => by grind
  rw [e1, e2]; grind

/-- `Π_{i<k} (X - x_i)` has degree `< k + 1`. -/
theorem poly_newton (x : Nat → F) : ∀ k, Poly (k + 1) (fun X => pprod k (fun i => X - x i))
  | 0 => ⟨fun t => if t = 0 then 1 else 0, fun X => by simp [pprod, psum]; grind⟩
  | k + 1 => by
      have h := poly_mul_linear (x k) (poly_newton x k)
      obtain ⟨a, ha⟩ := h
      exact ⟨a, fun X => by rw [← ha]; simp only [pprod]; grind⟩

/-- **Newton interpolation.** Through `k` distinct points passes a polynomial of degree `< k` with
any values. -/
theorem interpolate (x u : Nat → F) :
    ∀ k, (∀ i j, i < k → j < k → i ≠ j → x i ≠ x j) →
      ∃ g : F → F, Poly k g ∧ ∀ i, i < k → g (x i) = u i
  | 0, _ => ⟨fun _ => 0, poly_zero 0, fun i hi => absurd hi (by omega)⟩
  | k + 1, hd => by
      obtain ⟨g, hg, hgx⟩ := interpolate x u k fun i j hi hj hij => hd i j (by omega) (by omega) hij
      let n : F → F := fun X => pprod k (fun i => X - x i)
      have hn0 : n (x k) ≠ 0 := by
        refine pprod_ne_zero _ k fun i hi h => ?_
        exact hd k i (by omega) (by omega) (by omega) (by grind)
      let d : F := (u k - g (x k)) * (n (x k))⁻¹
      refine ⟨fun X => g X + d * n X, poly_add (poly_mono (by omega) hg) (poly_smul d (poly_newton x k)), ?_⟩
      intro i hi
      by_cases hik : i = k
      · subst hik
        show g (x i) + (u i - g (x i)) * (n (x i))⁻¹ * n (x i) = u i
        have := Field.mul_inv_cancel hn0
        calc g (x i) + (u i - g (x i)) * (n (x i))⁻¹ * n (x i)
            = g (x i) + (u i - g (x i)) * (n (x i) * (n (x i))⁻¹) := by grind
          _ = u i := by rw [this]; grind
      · have hz : n (x i) = 0 := pprod_eq_zero _ i (by grind) k (by omega)
        show g (x i) + d * n (x i) = u i
        rw [hz, hgx i (by omega)]; grind

/-! ## A degree-triangular basis spans the polynomials of low degree -/

variable (C : Nat → Nat → F)

/-- `h_j(X) = Σ_{t ≤ j} C_{j,t} X^t`. -/
def basis (j : Nat) (X : F) : F := psum (j + 1) (fun t => C j t * X ^ t)

/-- `f` is a combination of `h_0, …, h_{K-1}`. -/
def InSpan (K : Nat) (f : F → F) : Prop := ∃ p : Nat → F, ∀ X, f X = psum K (fun j => p j * basis C j X)

theorem inSpan_add {K : Nat} {f g : F → F} (hf : InSpan C K f) (hg : InSpan C K g) :
    InSpan C K (fun X => f X + g X) := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg
  exact ⟨fun j => p j + q j, fun X => by dsimp only; rw [hp, hq, ← psum_add]; exact psum_congr _ _ _ fun j _ => by grind⟩

theorem inSpan_smul {K : Nat} (c : F) {f : F → F} (hf : InSpan C K f) : InSpan C K (fun X => c * f X) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨fun j => c * p j, fun X => by dsimp only; rw [hp, ← psum_mul_left]; exact psum_congr _ _ _ fun j _ => by grind⟩

theorem inSpan_basis {K k : Nat} (hk : k < K) : InSpan C K (basis C k) := by
  refine ⟨fun j => if j = k then 1 else 0, fun X => ?_⟩
  have := Dsig.Crypto.ZkSumcheckChar2.psum_single K k (fun j => basis C j X)
  simp only [hk, ↓reduceIte] at this
  rw [← this]
  refine psum_congr _ _ _ fun j _ => ?_
  by_cases h : j = k
  · subst h; simp only [ite_true]; grind
  · simp only [h, ite_false]; grind

theorem inSpan_psum {K : Nat} (f : Nat → F → F) :
    ∀ n, (∀ t, t < n → InSpan C K (f t)) → InSpan C K (fun X => psum n (fun t => f t X))
  | 0, _ => ⟨fun _ => 0, fun X => by simp only [psum]; rw [psum_congr _ _ (fun _ => 0) fun _ _ => by grind, psum_zero']⟩
  | n + 1, h => by
      have := inSpan_add C (inSpan_psum f n fun t ht => h t (by omega)) (h n (by omega))
      obtain ⟨p, hp⟩ := this
      exact ⟨p, fun X => by simp only [psum]; exact hp X⟩

/-- Every monomial `X^k`, `k < K`, is in the span (by strong induction, solving the triangular
system from `h_k`). -/
theorem inSpan_pow (hlead : ∀ j, C j j ≠ 0) {K : Nat} : ∀ k, k < K → InSpan C K (fun X => X ^ k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    -- `X^k = C_kk⁻¹ (h_k(X) - Σ_{t<k} C_kt X^t)`.
    have hlow : InSpan C K (fun X => psum k (fun t => C k t * X ^ t)) :=
      inSpan_psum C _ k fun t ht => inSpan_smul C (C k t) (ih t ht (by omega))
    have hdiff : InSpan C K (fun X => (C k k)⁻¹ * (basis C k X + (-1) * psum k (fun t => C k t * X ^ t))) :=
      inSpan_smul C _ (inSpan_add C (inSpan_basis C hk) (inSpan_smul C (-1) hlow))
    obtain ⟨p, hp⟩ := hdiff
    refine ⟨p, fun X => ?_⟩
    rw [← hp X]
    have hb : basis C k X = psum k (fun t => C k t * X ^ t) + C k k * X ^ k := rfl
    dsimp only
    rw [hb]
    have := Field.mul_inv_cancel (hlead k)
    calc X ^ k = (C k k * (C k k)⁻¹) * X ^ k := by rw [this]; grind
      _ = _ := by grind

/-- **Every polynomial of degree `< K` is a combination of `h_0, …, h_{K-1}`.** -/
theorem inSpan_of_poly (hlead : ∀ j, C j j ≠ 0) {K : Nat} {f : F → F} (hf : Poly K f) : InSpan C K f := by
  obtain ⟨a, ha⟩ := hf
  have := inSpan_psum C (fun t X => a t * X ^ t) K fun t ht => inSpan_smul C (a t) (inSpan_pow C hlead t ht)
  obtain ⟨p, hp⟩ := this
  exact ⟨p, fun X => by rw [ha]; exact hp X⟩

/-! ## Lemma 4.4 -/

/-- **The pads map is onto the queried points** ([Dia25, Lemma 4.4]): if the high basis values
are `H_{j,i} = w_i h_j(x_i)` with `h_j` degree-triangular, the `x_i` distinct, the `w_i` nonzero
and `q ≤ κ`, the pads map has a right inverse. -/
theorem pads_right_inverse (S : Shape F) (x w : Nat → F)
    (hH : ∀ j i, j < S.κ → i < S.q → S.H j i = w i * basis C j (x i))
    (hlead : ∀ j, C j j ≠ 0) (hw : ∀ i, i < S.q → w i ≠ 0)
    (hdist : ∀ i j, i < S.q → j < S.q → i ≠ j → x i ≠ x j) (hq : S.q ≤ S.κ) :
    ∃ Ainv : (Nat → F) → Nat → F, RightInverse S Ainv := by
  have hex : ∀ v : Nat → F, ∃ p : Nat → F, ∀ i, i < S.q → high S p i = v i := by
    intro v
    obtain ⟨g, hg, hgx⟩ := interpolate x (fun i => v i * (w i)⁻¹) S.q hdist
    obtain ⟨p, hp⟩ := inSpan_of_poly C hlead (poly_mono hq hg)
    refine ⟨p, fun i hi => ?_⟩
    unfold high
    have e : psum S.κ (fun j => p j * S.H j i) = w i * psum S.κ (fun j => p j * basis C j (x i)) := by
      rw [← psum_mul_left]
      exact psum_congr _ _ _ fun j hj => by rw [hH j i hj hi]; grind
    rw [e, ← hp (x i), hgx i hi]
    have := Field.mul_inv_cancel (hw i hi)
    calc w i * (v i * (w i)⁻¹) = v i * (w i * (w i)⁻¹) := by grind
      _ = v i := by rw [this]; grind
  exact ⟨fun v => Classical.choose (hex v), fun v i hi => Classical.choose_spec (hex v) i hi⟩

/-- **The hiding BaseFold's simulator with Lemma 4.4 discharged**: `basefold_simulator_bijection`
for a shape whose pads factor through a degree-triangular basis at distinct points with nonzero
weights. -/
theorem basefold_simulator_of_triangular_pads (S : Shape F) (x w : Nat → F)
    (hH : ∀ j i, j < S.κ → i < S.q → S.H j i = w i * basis C j (x i))
    (hlead : ∀ j, C j j ≠ 0) (hw : ∀ i, i < S.q → w i ≠ 0)
    (hdist : ∀ i j, i < S.q → j < S.q → i ≠ j → x i ≠ x j) (hq : S.q ≤ S.κ)
    (t₁ t₂ : Nat → F) (hclaim : ZkBaseFold.query S t₁ = ZkBaseFold.query S t₂) (α : F) :
    ∃ Ainv : (Nat → F) → Nat → F, ∀ c : Coins F,
      view S α t₁ c.p c.a c.b =
        view S α t₂ (phi S Ainv α t₁ t₂ c).p (phi S Ainv α t₁ t₂ c).a (phi S Ainv α t₁ t₂ c).b ∧
      phiInv S Ainv α t₁ t₂ (phi S Ainv α t₁ t₂ c) = c := by
  obtain ⟨Ainv, hA⟩ := pads_right_inverse C S x w hH hlead hw hdist hq
  exact ⟨Ainv, fun c => ⟨basefold_simulator_bijection S Ainv hA t₁ t₂ hclaim α c,
    phi_left_inverse S Ainv α t₁ t₂ c⟩⟩

end Field

/-! ## The hypotheses are needed -/

/-- **Repeated points.** If queried points `0` and `1` coincide with equal weights, every pad vector
opens to the same value at both, so the target `(0, 1)` is not reached: the pads map has no right
inverse, and `pads_right_inverse` needs `hdist`. -/
theorem pads_map_not_onto_with_repeated_points {F : Type} [Field F] (S : Shape F) (C : Nat → Nat → F)
    (x w : Nat → F) (hx : x 0 = x 1) (hw : w 0 = w 1)
    (hH : ∀ j i, j < S.κ → i < 2 → S.H j i = w i * basis C j (x i)) :
    ¬ ∃ p : Nat → F, high S p 0 = 0 ∧ high S p 1 = 1 := by
  rintro ⟨p, h0, h1⟩
  have : high S p 0 = high S p 1 := by
    unfold high
    exact psum_congr _ _ _ fun j hj => by rw [hH j 0 hj (by omega), hH j 1 hj (by omega), hx, hw]
  rw [h0, h1] at this
  exact Field.zero_ne_one this

/-- With repeated points the shape has no right inverse at all. -/
theorem no_right_inverse_with_repeated_points {F : Type} [Field F] (S : Shape F) (C : Nat → Nat → F)
    (x w : Nat → F) (hq : 2 ≤ S.q) (hx : x 0 = x 1) (hw : w 0 = w 1)
    (hH : ∀ j i, j < S.κ → i < 2 → S.H j i = w i * basis C j (x i)) :
    ∀ Ainv : (Nat → F) → Nat → F, ¬ RightInverse S Ainv := by
  intro Ainv hA
  let v : Nat → F := fun i => if i = 0 then 0 else 1
  exact pads_map_not_onto_with_repeated_points S C x w hx hw hH
    ⟨Ainv v, by rw [hA v 0 (by omega)]; rfl, by rw [hA v 1 (by omega)]; rfl⟩

/-- A zero weight `w_i` makes every pad vector contribute `0` at `i`, so the target `1` is not
reached. -/
theorem pads_map_not_onto_with_a_zero_factor {F : Type} [Field F] (S : Shape F) (C : Nat → Nat → F)
    (x w : Nat → F) (i : Nat) (hw : w i = 0)
    (hH : ∀ j, j < S.κ → S.H j i = w i * basis C j (x i)) :
    ∀ p : Nat → F, high S p i ≠ 1 := by
  intro p h
  unfold high at h
  rw [psum_congr _ _ (fun _ => 0) fun j hj => by rw [hH j hj, hw]; grind, psum_zero'] at h
  exact Field.zero_ne_one h

end Dsig.Crypto.PadsInterpolation
