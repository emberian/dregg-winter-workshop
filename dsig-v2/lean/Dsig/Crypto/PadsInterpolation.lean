import Dsig.Crypto.ZkBaseFold
import Dsig.BinField.BinExt

/-!
# `Dsig.Crypto.PadsInterpolation`

The algebra and concrete Lin–Chung–Han novel-basis instantiation of [Dia25, Lemma 4.4], discharging
`Dsig.Crypto.ZkBaseFold.RightInverse` (and its `κ`-windowed form).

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
* `pads_right_inverse` / `pads_right_inverse_windowed`: hence a shape whose high basis values
  factor as `H_{j,i} = w_i · h_j(x_i)` with distinct `x_i`, nonzero `w_i` and `q ≤ κ` has a right
  inverse of the pads map supported on `j < κ`.
* Concrete Lin–Chung–Han novel basis on the affine evaluation domain (`subspacePt`, `subspacePoly`,
  `novelBasis`, `affinePt`):
  - `novelBasis_high_eq`: for `j < 2^l`, `novelBasis β (2^l + j) X = subspacePoly β l X * novelBasis β j X`.
  - `novelBasis_eq_basis`: every `subspacePoly β b` is monic of exact degree `2^b`, products of
    monic polynomials of degrees `d₁, d₂` are monic of degree `d₁ + d₂` (`monicDeg_mul`), and hence
    `novelBasis β j` is monic degree-triangular (`C j j = 1`).
  - `subspacePoly_affine_ne_zero`: when `subspacePt β` is injective on `< 2^(d_0 + 1)`, the pad
    factor `W_l` has no zero on `affinePt β d_0 idx` (`l ≤ d_0`, `idx < 2^d_0`).
  - `novelBaseFold_right_inverse`: discharges `RightInverse S Ainv ∧ (∀ v j, S.κ ≤ j → Ainv v j = 0)`
    for any BaseFold shape on the novel-basis affine domain.
  - `binExtNovelBaseFold_right_inverse` and `zkPcsFiber_right_inverse`: instantiate directly on
    `F = BinExt320` with the shipped basis `β r = BinExt320.ofWords (2^r) 0 0 0 0` (`d_0 < 64`) and
    stage-0 fiber openings (`queries * 2^fold_0 = κ ≤ 2^l`).

Negative theorems: `no_right_inverse_with_repeated_points` (repeated queried points with equal
weights break right-invertibility), `pads_map_not_onto_with_a_zero_factor` (a zero weight `w_i`
makes target `1` unreachable), and `affine_shift_in_low_subspace_vanishes_pad_factor` (without an
affine shift outside `span(β_0, …, β_{l-1})`, `W_l` vanishes on the low subspace so the pads map
has no right inverse when a query hits it).

[Dia25] Diamond. Zero-knowledge polynomial commitment in binary fields. ePrint 2025/1015.
-/

namespace Dsig.Crypto.PadsInterpolation

set_option autoImplicit false

open Lean.Grind
open Dsig.Crypto.ZkSumcheckChar2 (psum psum_add psum_sub psum_mul_left psum_congr pprod pprod_congr)
open Dsig.Crypto.ZkBaseFold (Shape Coins RightInverse WindowedRightInverse windowPads
  windowPads_zero_of_le rightInverse_windowPads high view phi phiInv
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

/-- `pads_right_inverse` with output pads supported on `j < S.κ`. -/
theorem pads_right_inverse_windowed (S : Shape F) (x w : Nat → F)
    (hH : ∀ j i, j < S.κ → i < S.q → S.H j i = w i * basis C j (x i))
    (hlead : ∀ j, C j j ≠ 0) (hw : ∀ i, i < S.q → w i ≠ 0)
    (hdist : ∀ i j, i < S.q → j < S.q → i ≠ j → x i ≠ x j) (hq : S.q ≤ S.κ) :
    ∃ Ainv : (Nat → F) → Nat → F, RightInverse S Ainv ∧ ∀ v j, S.κ ≤ j → Ainv v j = 0 := by
  obtain ⟨Ainv, hA⟩ := pads_right_inverse C S x w hH hlead hw hdist hq
  exact ⟨windowPads S.κ Ainv, rightInverse_windowPads S Ainv hA, windowPads_zero_of_le S.κ Ainv⟩

end Field

/-! ## Concrete Lin–Chung–Han novel basis on the affine domain -/

section NovelBasis

variable {F : Type} [Field F]

theorem psum_tail_zero (m : Nat) (f : Nat → F) (h : ∀ b, m ≤ b → f b = 0) :
    ∀ d : Nat, psum (m + d) f = psum m f
  | 0 => rfl
  | d + 1 => by
      rw [show m + (d + 1) = (m + d) + 1 from rfl]
      simp only [psum, psum_tail_zero m f h d, h (m + d) (Nat.le_add_right m d)]
      grind

/-- Point `k` of the `GF(2)`-span of `β`: `Σ_{b : k.testBit b} β_b`. -/
def subspacePt (β : Nat → F) (k : Nat) : F :=
  psum k (fun b => if k.testBit b then β b else 0)

/-- The subspace polynomial `W_m(X) = Π_{k < 2^m} (X - subspacePt β k)`. -/
def subspacePoly (β : Nat → F) (m : Nat) (X : F) : F :=
  pprod (2 ^ m) (fun k => X - subspacePt β k)

/-- The Lin–Chung–Han novel basis polynomial `X_j(X) = Π_{b : j.testBit b} W_b(X)`. -/
def novelBasis (β : Nat → F) (j : Nat) (X : F) : F :=
  pprod j (fun b => if j.testBit b then subspacePoly β b X else 1)

/-- Point `idx` of the affine domain `β_{d_0} + span(β_0, …, β_{d_0 - 1})`. -/
def affinePt (β : Nat → F) (d0 idx : Nat) : F :=
  subspacePt β (2 ^ d0 + idx)

theorem testBit_false_of_lt_two_pow {k b : Nat} (hk : k < 2 ^ b) : k.testBit b = false :=
  Nat.testBit_lt_two_pow hk

theorem subspacePt_eq_psum (β : Nat → F) {k m : Nat} (hk : k < 2 ^ m) :
    subspacePt β k = psum m (fun b => if k.testBit b then β b else 0) := by
  unfold subspacePt
  let f : Nat → F := fun b => if k.testBit b then β b else 0
  change psum k f = psum m f
  have hf_k : ∀ b, k ≤ b → f b = 0 := fun b hb => by
    have hlt : k < 2 ^ b := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) hb)
    simp [f, Nat.testBit_lt_two_pow hlt]
  have hf_m : ∀ b, m ≤ b → f b = 0 := fun b hb => by
    have hlt : k < 2 ^ b := Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hb)
    simp [f, Nat.testBit_lt_two_pow hlt]
  by_cases hkm : k ≤ m
  · rw [show m = k + (m - k) by omega, psum_tail_zero k f hf_k (m - k)]
  · rw [show k = m + (k - m) by omega, psum_tail_zero m f hf_m (k - m)]

theorem novelBasis_eq_pprod (β : Nat → F) {j m : Nat} (hj : j < 2 ^ m) (X : F) :
    novelBasis β j X = pprod m (fun b => if j.testBit b then subspacePoly β b X else 1) := by
  unfold novelBasis
  let f : Nat → F := fun b => if j.testBit b then subspacePoly β b X else 1
  change pprod j f = pprod m f
  have hf_j : ∀ b, j ≤ b → f b = 1 := fun b hb => by
    have hlt : j < 2 ^ b := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) hb)
    simp [f, Nat.testBit_lt_two_pow hlt]
  have hf_m : ∀ b, m ≤ b → f b = 1 := fun b hb => by
    have hlt : j < 2 ^ b := Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) hb)
    simp [f, Nat.testBit_lt_two_pow hlt]
  by_cases hjm : j ≤ m
  · rw [show m = j + (m - j) by omega, Dsig.Crypto.ZkSumcheckChar2.pprod_tail_one j f hf_j (m - j)]
  · rw [show j = m + (j - m) by omega, Dsig.Crypto.ZkSumcheckChar2.pprod_tail_one m f hf_m (j - m)]

/-- **Factorization of the high novel basis**: for `j < 2^l`,
`X_{2^l + j}(X) = W_l(X) · X_j(X)`. -/
theorem novelBasis_high_eq (β : Nat → F) {l j : Nat} (hj : j < 2 ^ l) (X : F) :
    novelBasis β (2 ^ l + j) X = subspacePoly β l X * novelBasis β j X := by
  have hlt : 2 ^ l + j < 2 ^ (l + 1) := by rw [Nat.pow_succ]; omega
  rw [novelBasis_eq_pprod β hlt X, novelBasis_eq_pprod β hj X]
  simp only [pprod]
  have htop : (2 ^ l + j).testBit l = true := by
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj]; rfl
  have hlow : pprod l (fun b => if (2 ^ l + j).testBit b then subspacePoly β b X else 1) =
      pprod l (fun b => if j.testBit b then subspacePoly β b X else 1) :=
    pprod_congr l _ _ fun b hb => by rw [Nat.testBit_two_pow_add_gt hb]
  rw [htop, hlow]
  simp only [↓reduceIte]
  grind

theorem subspacePt_two_pow_add (β : Nat → F) {l j : Nat} (hj : j < 2 ^ l) :
    subspacePt β (2 ^ l + j) = subspacePt β j + β l := by
  have hlt : 2 ^ l + j < 2 ^ (l + 1) := by rw [Nat.pow_succ]; omega
  rw [subspacePt_eq_psum β hlt, subspacePt_eq_psum β hj]
  simp only [psum]
  have htop : (2 ^ l + j).testBit l = true := by
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj]; rfl
  have hlow : psum l (fun b => if (2 ^ l + j).testBit b then β b else 0) =
      psum l (fun b => if j.testBit b then β b else 0) :=
    psum_congr l _ _ fun b hb => by rw [Nat.testBit_two_pow_add_gt hb]
  rw [htop, hlow]
  simp only [↓reduceIte]

/-- `f` is a monic polynomial of exact degree `d`: `f(X) = g(X) + X^d` with `deg g < d`. -/
def MonicDeg (d : Nat) (f : F → F) : Prop :=
  ∃ g : F → F, Poly d g ∧ ∀ X, f X = g X + X ^ d

theorem monicDeg_one : MonicDeg 0 (fun _ : F => (1 : F)) :=
  ⟨fun _ => 0, poly_zero 0, fun X => by have := Semiring.pow_zero X; grind⟩

theorem poly_mul_pow_X : ∀ (k : Nat) {d : Nat} {f : F → F}, Poly d f →
    Poly (d + k) (fun X => f X * X ^ k)
  | 0, d, f, hf => by
      obtain ⟨a, ha⟩ := hf
      exact ⟨a, fun X => by rw [Nat.add_zero, ← ha X]; have := Semiring.pow_zero X; grind⟩
  | k + 1, d, f, hf => by
      have ih := poly_mul_pow_X k hf
      have hlin := poly_mul_linear 0 ih
      obtain ⟨a, ha⟩ := hlin
      refine ⟨a, fun X => ?_⟩
      rw [show d + (k + 1) = d + k + 1 by omega, ← ha X]
      have := Semiring.pow_succ X k
      grind

theorem poly_mul_poly {d₁ d₂ : Nat} {f g : F → F} (hf : Poly d₁ f) (hg : Poly d₂ g) :
    Poly (d₁ + d₂) (fun X => f X * g X) := by
  obtain ⟨b, hb⟩ := hg
  have hstep : ∀ n, n ≤ d₂ → Poly (d₁ + d₂) (fun X => psum n (fun j => b j * (f X * X ^ j))) := by
    intro n hn
    induction n with
    | zero =>
        refine ⟨fun _ => 0, fun X => ?_⟩
        simp only [psum]
        rw [psum_congr _ _ (fun _ => 0) fun _ _ => by grind, psum_zero']
    | succ n ih =>
        have h1 := ih (by omega)
        have h2 := poly_mono (show d₁ + n ≤ d₁ + d₂ by omega) (poly_smul (b n) (poly_mul_pow_X n hf))
        obtain ⟨c, hc⟩ := poly_add h1 h2
        exact ⟨c, fun X => by simp only [psum]; exact hc X⟩
  obtain ⟨c, hc⟩ := hstep d₂ (Nat.le_refl d₂)
  refine ⟨c, fun X => ?_⟩
  dsimp only
  rw [← hc X, hb X, ← psum_mul_left]
  exact psum_congr _ _ _ fun j _ => by grind

theorem pow_add_eq (X : F) : ∀ d₁ d₂ : Nat, X ^ (d₁ + d₂) = X ^ d₁ * X ^ d₂
  | d₁, 0 => by rw [Nat.add_zero]; have := Semiring.pow_zero X; grind
  | d₁, d₂ + 1 => by
      rw [show d₁ + (d₂ + 1) = (d₁ + d₂) + 1 from rfl, Semiring.pow_succ, Semiring.pow_succ,
        pow_add_eq X d₁ d₂]
      grind

/-- **Product of monic polynomials.** Multiplying monic polynomials of degrees `d₁` and `d₂` gives
a monic polynomial of exact degree `d₁ + d₂`. -/
theorem monicDeg_mul {d₁ d₂ : Nat} {f g : F → F} (hf : MonicDeg d₁ f) (hg : MonicDeg d₂ g) :
    MonicDeg (d₁ + d₂) (fun X => f X * g X) := by
  obtain ⟨lf, hlf, hfeq⟩ := hf
  obtain ⟨lg, hlg, hgeq⟩ := hg
  have h1 : Poly (d₁ + d₂) (fun X => lf X * lg X) := poly_mul_poly hlf hlg
  have h2 : Poly (d₁ + d₂) (fun X => lf X * X ^ d₂) := poly_mul_pow_X d₂ hlf
  have h3 : Poly (d₁ + d₂) (fun X => lg X * X ^ d₁) := by
    rw [Nat.add_comm]; exact poly_mul_pow_X d₁ hlg
  refine ⟨fun X => (lf X * lg X + lf X * X ^ d₂) + lg X * X ^ d₁, poly_add (poly_add h1 h2) h3, fun X => ?_⟩
  dsimp only
  rw [hfeq X, hgeq X, pow_add_eq X d₁ d₂]
  grind

theorem monicDeg_linear (c : F) : MonicDeg 1 (fun X => X - c) := by
  refine ⟨fun _ => -c, ⟨fun t => if t = 0 then -c else 0, fun X => ?_⟩, fun X => ?_⟩
  · simp only [psum, ↓reduceIte]; have := Semiring.pow_zero X; grind
  · have := Semiring.pow_succ X 0; have := Semiring.pow_zero X; grind

theorem monicDeg_pprod_linear (x : Nat → F) : ∀ k, MonicDeg k (fun X => pprod k (fun i => X - x i))
  | 0 => ⟨fun _ => 0, poly_zero 0, fun X => by simp only [pprod]; have := Semiring.pow_zero X; grind⟩
  | k + 1 => by
      obtain ⟨lg, hlg, hgeq⟩ := monicDeg_mul (monicDeg_pprod_linear x k) (monicDeg_linear (x k))
      exact ⟨lg, hlg, fun X => by simp only [pprod]; exact hgeq X⟩

/-- Every subspace polynomial `W_b` is monic of exact degree `2^b`. -/
theorem subspacePoly_monicDeg (β : Nat → F) (b : Nat) : MonicDeg (2 ^ b) (subspacePoly β b) :=
  monicDeg_pprod_linear (subspacePt β) (2 ^ b)

theorem exists_two_pow_add_lt : ∀ j : Nat, 0 < j → ∃ l r : Nat, r < 2 ^ l ∧ j = 2 ^ l + r
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => ⟨0, 0, by decide, rfl⟩
  | j + 2, _ => by
      obtain ⟨l, r, hr, hj⟩ := exists_two_pow_add_lt (j + 1) (by omega)
      by_cases hr1 : r + 1 < 2 ^ l
      · exact ⟨l, r + 1, hr1, by omega⟩
      · have hreq : r + 1 = 2 ^ l := by omega
        refine ⟨l + 1, 0, Nat.two_pow_pos (l + 1), ?_⟩
        rw [Nat.pow_succ]; omega

/-- Every novel-basis polynomial `X_j` is monic of exact degree `j`. -/
theorem novelBasis_monicDeg (β : Nat → F) : ∀ j : Nat, MonicDeg j (novelBasis β j) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hj : j = 0
    · subst hj
      exact ⟨fun _ => 0, poly_zero 0, fun X => by
        simp only [novelBasis, pprod]; have := Semiring.pow_zero X; grind⟩
    · obtain ⟨l, r, hr, hjeq⟩ := exists_two_pow_add_lt j (by omega)
      have hrlt : r < j := by have := Nat.two_pow_pos l; omega
      obtain ⟨lg, hlg, hgeq⟩ := monicDeg_mul (subspacePoly_monicDeg β l) (ih r hrlt)
      refine ⟨lg, ?_, fun X => ?_⟩
      · rwa [← hjeq] at hlg
      · rw [hjeq, novelBasis_high_eq β hr X]
        exact hgeq X

theorem monicDeg_to_coeffs {d : Nat} {f : F → F} (hf : MonicDeg d f) :
    ∃ a : Nat → F, a d = 1 ∧ ∀ X, f X = psum (d + 1) (fun t => a t * X ^ t) := by
  obtain ⟨g, ⟨a, ha⟩, hfg⟩ := hf
  refine ⟨fun t => if t < d then a t else 1, by simp, fun X => ?_⟩
  rw [hfg X, ha X]
  simp only [psum, Nat.lt_irrefl, ↓reduceIte, Semiring.one_mul]
  rw [psum_congr d (fun t => (if t < d then a t else 1) * X ^ t) (fun t => a t * X ^ t)
    fun t ht => by simp only [ht, ↓reduceIte]]

/-- **Monic degree-triangularity of the novel basis**: there is a coefficient table `C` with unit
diagonal `C j j = 1` (`C j j ≠ 0`) representing every `novelBasis β j` as `basis C j`. -/
theorem novelBasis_eq_basis (β : Nat → F) :
    ∃ C : Nat → Nat → F, (∀ j, C j j = 1) ∧ (∀ j, C j j ≠ 0) ∧
      ∀ j X, novelBasis β j X = basis C j X := by
  have hex : ∀ j, ∃ a : Nat → F, a j = 1 ∧ ∀ X, novelBasis β j X = psum (j + 1) (fun t => a t * X ^ t) :=
    fun j => monicDeg_to_coeffs (novelBasis_monicDeg β j)
  let C : Nat → Nat → F := fun j => Classical.choose (hex j)
  refine ⟨C, fun j => (Classical.choose_spec (hex j)).1, fun j => ?_, fun j X => ?_⟩
  · dsimp only [C]
    rw [(Classical.choose_spec (hex j)).1]
    exact fun h => Field.zero_ne_one h.symm
  · exact (Classical.choose_spec (hex j)).2 X

/-- **Non-vanishing of `W_l` on the affine domain**: when `subspacePt β` is injective on
`< 2^(d0 + 1)` (`β_0, …, β_{d0}` are `GF(2)`-linearly independent), `W_l` has no zero on
`affinePt β d0 idx` (`l ≤ d0`, `idx < 2^d0`). -/
theorem subspacePoly_affine_ne_zero (β : Nat → F) {l d0 idx : Nat}
    (hinj : ∀ u v, u < 2 ^ (d0 + 1) → v < 2 ^ (d0 + 1) → subspacePt β u = subspacePt β v → u = v)
    (hl : l ≤ d0) (hidx : idx < 2 ^ d0) :
    subspacePoly β l (affinePt β d0 idx) ≠ 0 := by
  unfold subspacePoly affinePt
  refine pprod_ne_zero _ (2 ^ l) fun k hk hsub => ?_
  have heq : subspacePt β (2 ^ d0 + idx) = subspacePt β k := by grind
  have hk_d0 : k < 2 ^ d0 := Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hl)
  have hu : 2 ^ d0 + idx < 2 ^ (d0 + 1) := by rw [Nat.pow_succ]; omega
  have hv : k < 2 ^ (d0 + 1) := by rw [Nat.pow_succ]; omega
  have := hinj (2 ^ d0 + idx) k hu hv heq
  omega

theorem affinePt_ne_of_ne (β : Nat → F) {d0 i j : Nat}
    (hinj : ∀ u v, u < 2 ^ (d0 + 1) → v < 2 ^ (d0 + 1) → subspacePt β u = subspacePt β v → u = v)
    (hi : i < 2 ^ d0) (hj : j < 2 ^ d0) (hne : i ≠ j) :
    affinePt β d0 i ≠ affinePt β d0 j := by
  intro heq
  have hu : 2 ^ d0 + i < 2 ^ (d0 + 1) := by rw [Nat.pow_succ]; omega
  have hv : 2 ^ d0 + j < 2 ^ (d0 + 1) := by rw [Nat.pow_succ]; omega
  have := hinj (2 ^ d0 + i) (2 ^ d0 + j) hu hv heq
  omega

/-- **Concrete Lin–Chung–Han Lemma 4.4 (`RightInverse` with `κ`-windowing).**
For any BaseFold shape `S` on `l` message variables with `l ≤ d0`, `κ ≤ 2^l` pads, and `q ≤ κ`
distinct queried indices `qIdx i < 2^d0` on the affine domain, the pads map has a right inverse
`Ainv` supported on `j < S.κ`. -/
theorem novelBaseFold_right_inverse (S : Shape F) (β : Nat → F) (l d0 : Nat) (qIdx : Nat → Nat)
    (hl : l ≤ d0) (hκ : S.κ ≤ 2 ^ l) (hq : S.q ≤ S.κ)
    (hinj : ∀ u v, u < 2 ^ (d0 + 1) → v < 2 ^ (d0 + 1) → subspacePt β u = subspacePt β v → u = v)
    (hqIdx : ∀ i, i < S.q → qIdx i < 2 ^ d0)
    (hqDist : ∀ i j, i < S.q → j < S.q → i ≠ j → qIdx i ≠ qIdx j)
    (hH : ∀ j i, j < S.κ → i < S.q → S.H j i = novelBasis β (2 ^ l + j) (affinePt β d0 (qIdx i))) :
    ∃ Ainv : (Nat → F) → Nat → F, RightInverse S Ainv ∧ ∀ v j, S.κ ≤ j → Ainv v j = 0 := by
  obtain ⟨C, _, hlead, hbasis⟩ := novelBasis_eq_basis β
  let x : Nat → F := fun i => affinePt β d0 (qIdx i)
  let w : Nat → F := fun i => subspacePoly β l (x i)
  refine pads_right_inverse_windowed C S x w (fun j i hj hi => ?_) hlead (fun i hi => ?_)
    (fun i j hi hj hij => ?_) hq
  · rw [hH j i hj hi, novelBasis_high_eq β (Nat.lt_of_lt_of_le hj hκ) (x i), hbasis j (x i)]
  · exact subspacePoly_affine_ne_zero β hinj hl (hqIdx i hi)
  · exact affinePt_ne_of_ne β hinj (hqIdx i hi) (hqIdx j hj) (hqDist i j hi hj hij)

/-- `basefold_simulator_bijection` with Lemma 4.4 discharged from the concrete novel-basis affine
domain and `κ`-windowed pads. -/
theorem novelBaseFold_simulator (S : Shape F) (β : Nat → F) (l d0 : Nat) (qIdx : Nat → Nat)
    (hl : l ≤ d0) (hκ : S.κ ≤ 2 ^ l) (hq : S.q ≤ S.κ)
    (hinj : ∀ u v, u < 2 ^ (d0 + 1) → v < 2 ^ (d0 + 1) → subspacePt β u = subspacePt β v → u = v)
    (hqIdx : ∀ i, i < S.q → qIdx i < 2 ^ d0)
    (hqDist : ∀ i j, i < S.q → j < S.q → i ≠ j → qIdx i ≠ qIdx j)
    (hH : ∀ j i, j < S.κ → i < S.q → S.H j i = novelBasis β (2 ^ l + j) (affinePt β d0 (qIdx i)))
    (t₁ t₂ : Nat → F) (hclaim : ZkBaseFold.query S t₁ = ZkBaseFold.query S t₂) (α : F) :
    ∃ Ainv : (Nat → F) → Nat → F, WindowedRightInverse S Ainv ∧ ∀ c : Coins F,
      view S α t₁ c.p c.a c.b =
        view S α t₂ (phi S Ainv α t₁ t₂ c).p (phi S Ainv α t₁ t₂ c).a (phi S Ainv α t₁ t₂ c).b ∧
      phiInv S Ainv α t₁ t₂ (phi S Ainv α t₁ t₂ c) = c := by
  obtain ⟨Ainv, hA, hw⟩ := novelBaseFold_right_inverse S β l d0 qIdx hl hκ hq hinj hqIdx hqDist hH
  exact ⟨Ainv, ⟨hA, hw⟩, fun c => ⟨basefold_simulator_bijection S Ainv hA t₁ t₂ hclaim α c,
    phi_left_inverse S Ainv α t₁ t₂ c⟩⟩

end NovelBasis

/-! ## `BinExt320` field instance and shipped `ZkPcsParams` instantiation -/

section BinExtField

open Dsig.Piop (CommRingOps LawfulCommRing LawfulIntegralDomain LawfulField)
open Dsig.BinField (GF2_64 BinExt320 K)

def lfNatCast {K₀ : Type} [CommRingOps K₀] : Nat → K₀
  | 0 => CommRingOps.zero
  | 1 => CommRingOps.one
  | n + 2 => CommRingOps.add (lfNatCast (n + 1)) CommRingOps.one

def lfPow {K₀ : Type} [CommRingOps K₀] (a : K₀) : Nat → K₀
  | 0 => CommRingOps.one
  | n + 1 => CommRingOps.mul (lfPow a n) a

def lfIntCast {K₀ : Type} [CommRingOps K₀] : Int → K₀
  | Int.ofNat n => lfNatCast n
  | Int.negSucc n => CommRingOps.neg (lfNatCast (n + 1))

def lfZPow {K₀ : Type} [LawfulField K₀] (a : K₀) : Int → K₀
  | Int.ofNat n => lfPow a n
  | Int.negSucc n => LawfulField.inv (lfPow a (n + 1))

/-- Bridge any `Dsig.Piop.LawfulField` to a `Lean.Grind.Field` (defined as an `abbrev` rather than
a global blanket instance to avoid colliding with `Int`'s built-in `CommRing` instance). -/
abbrev fieldOfLawfulField (K₀ : Type) [LF : LawfulField K₀] : Field K₀ :=
  let instAdd : Add K₀ := ⟨CommRingOps.add⟩
  let instMul : Mul K₀ := ⟨CommRingOps.mul⟩
  let instNeg : Neg K₀ := ⟨CommRingOps.neg⟩
  let instSub : Sub K₀ := ⟨CommRingOps.sub⟩
  let instInv : Inv K₀ := ⟨LawfulField.inv⟩
  let instDiv : Div K₀ := ⟨fun a b => CommRingOps.mul a (LawfulField.inv b)⟩
  let instNatCast : NatCast K₀ := ⟨lfNatCast⟩
  let instOfNat : (n : Nat) → OfNat K₀ n := fun n => ⟨lfNatCast n⟩
  let instNSmul : SMul Nat K₀ := ⟨fun n a => CommRingOps.mul (lfNatCast n) a⟩
  let instNPow : HPow K₀ Nat K₀ := ⟨lfPow⟩
  let instIntCast : IntCast K₀ := ⟨lfIntCast⟩
  let instZSmul : SMul Int K₀ := ⟨fun i a => CommRingOps.mul (lfIntCast i) a⟩
  let instZPow : HPow K₀ Int K₀ := ⟨lfZPow⟩
  have hinv1 : LawfulField.inv (CommRingOps.one : K₀) = CommRingOps.one := by
    have h10 : (CommRingOps.one : K₀) ≠ CommRingOps.zero := fun h => LF.zero_ne_one h.symm
    have hm := LF.mul_inv_cancel CommRingOps.one h10
    rwa [LawfulCommRing.one_mul] at hm
  have hinv_inv : ∀ x : K₀, LawfulField.inv (LawfulField.inv x) = x := fun x => by
    by_cases hx : x = CommRingOps.zero
    · rw [hx, LF.inv_zero, LF.inv_zero]
    · have hix : LawfulField.inv x ≠ CommRingOps.zero := fun hi => by
        have hm := LF.mul_inv_cancel x hx
        rw [hi, LawfulCommRing.mul_zero] at hm
        exact LF.zero_ne_one hm
      have hm1 := LF.mul_inv_cancel (LawfulField.inv x) hix
      have hm2 := LF.mul_inv_cancel x hx
      rw [LawfulCommRing.mul_comm] at hm2
      exact LawfulIntegralDomain.mul_left_cancel hix (hm1.trans hm2.symm)
  have hicast_neg : ∀ i : Int, lfIntCast (K₀ := K₀) (-i) = CommRingOps.neg (lfIntCast i) := fun i => by
    cases i with
    | ofNat n =>
      cases n with
      | zero => exact (LawfulCommRing.neg_zero K₀).symm
      | succ k => rfl
    | negSucc k => exact (LawfulCommRing.neg_neg (lfNatCast (k + 1))).symm
  let instSemi : Semiring K₀ :=
    @Semiring.mk K₀ instAdd instMul instNatCast instOfNat instNSmul instNPow
      LawfulCommRing.add_zero
      LawfulCommRing.add_comm
      LawfulCommRing.add_assoc
      LawfulCommRing.mul_assoc
      LawfulCommRing.mul_one
      LawfulCommRing.one_mul
      LawfulCommRing.left_distrib
      LawfulCommRing.right_distrib
      LawfulCommRing.zero_mul
      LawfulCommRing.mul_zero
      (fun _ => rfl)
      (fun _ _ => rfl)
      (fun a => by
        cases a with
        | zero => exact (LawfulCommRing.zero_add CommRingOps.one).symm
        | succ k => rfl)
      (fun _ => rfl)
      (fun _ _ => rfl)
  let instRing : Ring K₀ :=
    @Ring.mk K₀ instSemi instNeg instSub instIntCast instZSmul
      LawfulCommRing.add_left_neg
      LawfulCommRing.sub_eq_add_neg
      (fun i a => by
        change CommRingOps.mul (lfIntCast (-i)) a = CommRingOps.neg (CommRingOps.mul (lfIntCast i) a)
        rw [hicast_neg, LawfulCommRing.neg_mul])
      (fun _ _ => rfl)
      (fun _ => rfl)
      hicast_neg
  let instCommRing : CommRing K₀ :=
    @CommRing.mk K₀ instRing LawfulCommRing.mul_comm
  @Field.mk K₀ instCommRing instInv instDiv instZPow
    (fun _ _ => rfl)
    LF.zero_ne_one
    LF.inv_zero
    (fun {a} ha => LF.mul_inv_cancel a ha)
    (fun _ => rfl)
    (fun _ _ => rfl)
    (fun a n => by
      cases n with
      | ofNat k =>
        cases k with
        | zero => exact hinv1.symm
        | succ m => rfl
      | negSucc m => exact (hinv_inv _).symm)

abbrev instFieldBinExt320 : Field BinExt320 := fieldOfLawfulField BinExt320
attribute [instance] instFieldBinExt320

theorem binExt320_two_eq_zero : (2 : BinExt320) = 0 := by
  apply K.ext
  decide +kernel

/-- The shipped `GF(2)`-basis of `GF(2^64) ⊂ BinExt320`: `β r = X^r = ofWords (2^r) 0 0 0 0`. -/
def binExtStdBasis (r : Nat) : BinExt320 :=
  BinExt320.ofWords (2 ^ r) 0 0 0 0

/-- Accumulate the low `m` bits of `k` via XOR. -/
def xorLowBits (k : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => xorLowBits k m ^^^ (if k.testBit m then 2 ^ m else 0)

theorem xorLowBits_testBit (k : Nat) : ∀ m i : Nat,
    (xorLowBits k m).testBit i = (decide (i < m) && k.testBit i)
  | 0, i => by simp [xorLowBits]
  | m + 1, i => by
      simp only [xorLowBits, Nat.testBit_xor, xorLowBits_testBit k m i]
      by_cases hkm : k.testBit m = true
      · simp only [hkm, ↓reduceIte, Nat.testBit_two_pow]
        by_cases him : i < m
        · have hne : ¬ (m = i) := by omega
          have hi1 : i < m + 1 := by omega
          simp [him, hne, hi1]
        · by_cases heq : m = i
          · subst heq; simp [hkm]
          · have hni1 : ¬ (i < m + 1) := by omega
            simp [him, heq, hni1]
      · simp only [Bool.not_eq_true] at hkm
        simp only [hkm, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.xor_false]
        by_cases heq : i = m
        · subst heq; simp [hkm]
        · have hiff : (i < m) = (i < m + 1) := propext ⟨by omega, by omega⟩
          simp [hiff]

theorem xorLowBits_eq_mod (k m : Nat) : xorLowBits k m = k % 2 ^ m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [xorLowBits_testBit, Nat.testBit_mod_two_pow]

theorem binExt_ofWords0_zero : BinExt320.ofWords 0 0 0 0 0 = (0 : BinExt320) := by
  apply K.ext
  decide +kernel

theorem binExt_ofWords0_add {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BinExt320.ofWords a 0 0 0 0 + BinExt320.ofWords b 0 0 0 0 =
      BinExt320.ofWords (a ^^^ b) 0 0 0 0 := by
  apply K.ext
  have hxor : a ^^^ b < 2 ^ 64 := Nat.xor_lt_two_pow ha hb
  change Dsig.BinField.padd [GF2_64.ofNat a, GF2_64.ofNat 0, GF2_64.ofNat 0, GF2_64.ofNat 0, GF2_64.ofNat 0]
      [GF2_64.ofNat b, GF2_64.ofNat 0, GF2_64.ofNat 0, GF2_64.ofNat 0, GF2_64.ofNat 0] =
    [GF2_64.ofNat (a ^^^ b), GF2_64.ofNat 0, GF2_64.ofNat 0, GF2_64.ofNat 0, GF2_64.ofNat 0]
  simp only [Dsig.BinField.padd]
  congr 1
  apply GF2_64.ext
  show (GF2_64.ofNat a).val ^^^ (GF2_64.ofNat b).val = (GF2_64.ofNat (a ^^^ b)).val
  simp [GF2_64.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hxor]

theorem subspacePt_binExtStdBasis_psum (k : Nat) : ∀ m : Nat, m ≤ 64 →
    psum m (fun b => if k.testBit b then binExtStdBasis b else 0) =
      BinExt320.ofWords (xorLowBits k m) 0 0 0 0
  | 0, _ => by simp [psum, xorLowBits, binExt_ofWords0_zero]
  | m + 1, hm => by
      simp only [psum, xorLowBits]
      rw [subspacePt_binExtStdBasis_psum k m (by omega)]
      have hlow : xorLowBits k m < 2 ^ 64 := by
        rw [xorLowBits_eq_mod]
        exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos m))
          (Nat.pow_le_pow_right (by decide) (by omega))
      by_cases hkb : k.testBit m = true
      · simp only [hkb, ↓reduceIte, binExtStdBasis]
        exact binExt_ofWords0_add hlow (Nat.pow_lt_pow_right (by decide) (by omega))
      · simp only [Bool.not_eq_true] at hkb
        simp only [hkb, Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
        exact Semiring.add_zero _

/-- On `< 2^64`, `subspacePt binExtStdBasis k` is literally `BinExt320.ofWords k 0 0 0 0`
(matching `BinExt::from_gf64(GF2_64(k))` in `zk_pcs.rs`). -/
theorem subspacePt_binExtStdBasis {k : Nat} (hk : k < 2 ^ 64) :
    subspacePt binExtStdBasis k = BinExt320.ofWords k 0 0 0 0 := by
  rw [subspacePt_eq_psum binExtStdBasis hk, subspacePt_binExtStdBasis_psum k 64 (Nat.le_refl 64),
    xorLowBits_eq_mod, Nat.mod_eq_of_lt hk]

/-- `subspacePt binExtStdBasis` is injective on `< 2^64`, hence on `< 2^(d0 + 1)` whenever
`d0 < 64` (in particular `d0 ≤ 61 < 64`). -/
theorem subspacePt_binExtStdBasis_inj {d0 : Nat} (hd0 : d0 < 64) :
    ∀ u v, u < 2 ^ (d0 + 1) → v < 2 ^ (d0 + 1) →
      subspacePt binExtStdBasis u = subspacePt binExtStdBasis v → u = v := by
  intro u v hu hv heq
  have hu64 : u < 2 ^ 64 := Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega))
  have hv64 : v < 2 ^ 64 := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
  rw [subspacePt_binExtStdBasis hu64, subspacePt_binExtStdBasis hv64] at heq
  have hhead : (BinExt320.ofWords u 0 0 0 0).1.headD CommRingOps.zero =
      (BinExt320.ofWords v 0 0 0 0).1.headD CommRingOps.zero := congrArg (fun x => x.1.headD CommRingOps.zero) heq
  have hval : (GF2_64.ofNat u).val = (GF2_64.ofNat v).val := congrArg GF2_64.val hhead
  simpa [GF2_64.ofNat, Nat.mod_eq_of_lt hu64, Nat.mod_eq_of_lt hv64] using hval

/-- **Concrete Lemma 4.4 over `BinExt320`** with the shipped `GF(2)`-basis `binExtStdBasis` and
`d0 < 64` (including `d0 ≤ 61 < 64`). -/
theorem binExtNovelBaseFold_right_inverse (S : Shape BinExt320) (l d0 : Nat) (qIdx : Nat → Nat)
    (hl : l ≤ d0) (hd0 : d0 < 64) (hκ : S.κ ≤ 2 ^ l) (hq : S.q ≤ S.κ)
    (hqIdx : ∀ i, i < S.q → qIdx i < 2 ^ d0)
    (hqDist : ∀ i j, i < S.q → j < S.q → i ≠ j → qIdx i ≠ qIdx j)
    (hH : ∀ j i, j < S.κ → i < S.q →
      S.H j i = novelBasis binExtStdBasis (2 ^ l + j) (affinePt binExtStdBasis d0 (qIdx i))) :
    ∃ Ainv : (Nat → BinExt320) → Nat → BinExt320,
      RightInverse S Ainv ∧ ∀ v j, S.κ ≤ j → Ainv v j = 0 :=
  novelBaseFold_right_inverse S binExtStdBasis l d0 qIdx hl hκ hq
    (subspacePt_binExtStdBasis_inj hd0) hqIdx hqDist hH

/-- Parameters of `ZkPcsParams` (`zk_pcs.rs`): `vars = l`, `d0 = l + 1 + logInvRate < 64`,
`queries` stage-0 fibers of width `2^fold0`, and `pads = queries * 2^fold0 ≤ 2^l`. -/
structure ZkPcsModelParams where
  vars : Nat
  logInvRate : Nat
  fold0 : Nat
  queries : Nat
  pads : Nat
  hd0 : vars + 1 + logInvRate < 64
  hfold0 : fold0 ≤ vars + 1 + logInvRate
  hpads_eq : pads = queries * 2 ^ fold0
  hpads_le : pads ≤ 2 ^ vars

/-- Domain index of opened symbol `i` (`i = a * 2^fold0 + off`) from stage-0 fiber list `fib`. -/
def fiberQueryIdx (fold0 : Nat) (fib : Nat → Nat) (i : Nat) : Nat :=
  fib (i / 2 ^ fold0) * 2 ^ fold0 + i % 2 ^ fold0

theorem fiberQueryIdx_lt {d0 fold0 : Nat} (hfold : fold0 ≤ d0) {fib : Nat → Nat} {i queries : Nat}
    (hi : i < queries * 2 ^ fold0) (hfib : ∀ a, a < queries → fib a < 2 ^ (d0 - fold0)) :
    fiberQueryIdx fold0 fib i < 2 ^ d0 := by
  unfold fiberQueryIdx
  have hw : 0 < 2 ^ fold0 := Nat.two_pow_pos fold0
  have ha : i / 2 ^ fold0 < queries := (Nat.div_lt_iff_lt_mul hw).mpr hi
  have hf := hfib _ ha
  have hrem : i % 2 ^ fold0 < 2 ^ fold0 := Nat.mod_lt i hw
  have hpow : 2 ^ (d0 - fold0) * 2 ^ fold0 = 2 ^ d0 := by
    rw [← Nat.pow_add, show d0 - fold0 + fold0 = d0 by omega]
  have hle : (fib (i / 2 ^ fold0) + 1) * 2 ^ fold0 ≤ 2 ^ d0 := by
    rw [ ← hpow]; exact Nat.mul_le_mul_right _ hf
  rw [Nat.add_mul, Nat.one_mul] at hle
  omega

theorem fiberQueryIdx_ne_of_ne {fold0 queries : Nat} {fib : Nat → Nat}
    (hfibDist : ∀ a b, a < queries → b < queries → a ≠ b → fib a ≠ fib b)
    {i j : Nat} (hi : i < queries * 2 ^ fold0) (hj : j < queries * 2 ^ fold0) (hne : i ≠ j) :
    fiberQueryIdx fold0 fib i ≠ fiberQueryIdx fold0 fib j := by
  intro heq
  unfold fiberQueryIdx at heq
  have hw : 0 < 2 ^ fold0 := Nat.two_pow_pos fold0
  have hri : i % 2 ^ fold0 < 2 ^ fold0 := Nat.mod_lt i hw
  have hrj : j % 2 ^ fold0 < 2 ^ fold0 := Nat.mod_lt j hw
  have hmod : (fib (i / 2 ^ fold0) * 2 ^ fold0 + i % 2 ^ fold0) % 2 ^ fold0 =
      (fib (j / 2 ^ fold0) * 2 ^ fold0 + j % 2 ^ fold0) % 2 ^ fold0 := congrArg (· % 2 ^ fold0) heq
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hri,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrj] at hmod
  have hmul : fib (i / 2 ^ fold0) * 2 ^ fold0 = fib (j / 2 ^ fold0) * 2 ^ fold0 := by omega
  have hfeq : fib (i / 2 ^ fold0) = fib (j / 2 ^ fold0) :=
    Nat.eq_of_mul_eq_mul_right hw hmul
  have hai : i / 2 ^ fold0 < queries := (Nat.div_lt_iff_lt_mul hw).mpr hi
  have haj : j / 2 ^ fold0 < queries := (Nat.div_lt_iff_lt_mul hw).mpr hj
  have hdiv : i / 2 ^ fold0 = j / 2 ^ fold0 :=
    Classical.byContradiction fun hne' => hfibDist _ _ hai haj hne' hfeq
  have hi_eq := Nat.div_add_mod i (2 ^ fold0)
  have hj_eq := Nat.div_add_mod j (2 ^ fold0)
  rw [hdiv, hmod] at hi_eq
  exact hne (hi_eq.symm.trans hj_eq)

/-- **Concrete Lemma 4.4 for `ZkPcsParams` over `BinExt320`** (`queries * 2^fold0 = κ ≤ 2^l`):
distinct stage-0 fibers open `q = κ` distinct affine-domain points with a `κ`-windowed right
inverse. -/
theorem zkPcsFiber_right_inverse (P : ZkPcsModelParams) (S : Shape BinExt320) (fib : Nat → Nat)
    (hκ : S.κ = P.pads) (hq : S.q = P.pads)
    (hfib : ∀ a, a < P.queries → fib a < 2 ^ ((P.vars + 1 + P.logInvRate) - P.fold0))
    (hfibDist : ∀ a b, a < P.queries → b < P.queries → a ≠ b → fib a ≠ fib b)
    (hH : ∀ j i, j < S.κ → i < S.q →
      S.H j i = novelBasis binExtStdBasis (2 ^ P.vars + j)
        (affinePt binExtStdBasis (P.vars + 1 + P.logInvRate) (fiberQueryIdx P.fold0 fib i))) :
    ∃ Ainv : (Nat → BinExt320) → Nat → BinExt320,
      RightInverse S Ainv ∧ ∀ v j, S.κ ≤ j → Ainv v j = 0 := by
  refine binExtNovelBaseFold_right_inverse S P.vars (P.vars + 1 + P.logInvRate)
    (fiberQueryIdx P.fold0 fib) (by omega) P.hd0 (by rw [hκ]; exact P.hpads_le) (by omega)
    (fun i hi => fiberQueryIdx_lt P.hfold0 (by rw [← P.hpads_eq, ← hq]; exact hi) hfib)
    (fun i j hi hj hne => fiberQueryIdx_ne_of_ne hfibDist
      (by rw [← P.hpads_eq, ← hq]; exact hi) (by rw [← P.hpads_eq, ← hq]; exact hj) hne)
    hH

end BinExtField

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

/-- **Why the affine shift `X^{d_0}` outside the low subspace is required.** Every point
`subspacePt β k` in the low subspace (`k < 2^l`, including `0 = subspacePt β 0` on the unshifted
linear domain) is a root of `W_l = subspacePoly β l`, so every high novel-basis polynomial
`X_{2^l + j}` (`j < 2^l`) vanishes there. -/
theorem affine_shift_in_low_subspace_vanishes_pad_factor {F : Type} [Field F] (β : Nat → F)
    {l k : Nat} (hk : k < 2 ^ l) :
    subspacePoly β l (subspacePt β k) = 0 ∧
      ∀ j, j < 2 ^ l → novelBasis β (2 ^ l + j) (subspacePt β k) = 0 := by
  have hw : subspacePoly β l (subspacePt β k) = 0 := by
    unfold subspacePoly
    exact pprod_eq_zero _ k (by grind) (2 ^ l) hk
  refine ⟨hw, fun j hj => ?_⟩
  rw [novelBasis_high_eq β hj, hw]
  grind

/-- On the unshifted linear domain (or any domain whose query `0` hits `subspacePt β k` with
`k < 2^l`, such as `k = 0`), the pads map has no right inverse. -/
theorem unshifted_linear_domain_no_right_inverse {F : Type} [Field F] (S : Shape F) (β : Nat → F)
    {l k : Nat} (hk : k < 2 ^ l) (hκ : S.κ ≤ 2 ^ l) (hq : 1 ≤ S.q)
    (hH0 : ∀ j, j < S.κ → S.H j 0 = novelBasis β (2 ^ l + j) (subspacePt β k)) :
    ∀ Ainv : (Nat → F) → Nat → F, ¬ RightInverse S Ainv := by
  intro Ainv hA
  have hvan := (affine_shift_in_low_subspace_vanishes_pad_factor β hk).2
  have h1 : high S (Ainv (fun _ => 1)) 0 = 1 := hA (fun _ => 1) 0 (by omega)
  unfold high at h1
  rw [psum_congr _ _ (fun _ => 0) (fun j hj => by
    rw [hH0 j hj, hvan j (Nat.lt_of_lt_of_le hj hκ)]; grind), psum_zero'] at h1
  exact Field.zero_ne_one h1

end Dsig.Crypto.PadsInterpolation
