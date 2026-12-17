import Dsig.Crypto.OpeningPads
import Dsig.Crypto.CosetZkBaseFold

/-!
# `Dsig.Crypto.CosetPads`

H1 of `Dsig.Crypto.OpeningMask` (the pads reach the opened fibers) on the coset domain the code
evaluates on, with no hypothesis on the pad factor: `OpeningPads.block_pads_reach` with its `hP`
proved.

## What is proved

* `subspacePoly_succ`: `W_(t+1)(X) = W_t(X) W_t(X - β_t)` over any field.
* `subspacePoly_add`: in characteristic 2, `W_t(X + Y) = W_t(X) + W_t(Y)`.
  `subspacePoly_succ_char_two` is the step `W_(t+1) = W_t (W_t + W_t(β_t))` that follows.
* `subspacePoly_eq_zero_iff`: `W_t(Y) = 0` exactly at the `2^t` points of `span(β_0, .., β_(t-1))`.
* `subspacePoly_affine_ne_basis`, `coset_coord_ne_one`: on the coset `β_D + span(β_0, .., β_(D-1))`
  (`PadsInterpolation.affinePt β D idx`), with `β_0, .., β_D` independent, `W_t(X) ≠ W_t(β_t)` for
  `t < D`; so the normalized coordinate `W_t(X) / W_t(β_t)` is not `1`, and
  `coset_padFactor_ne_zero`: the pad factor `prod_(s ≤ t < s + n) (1 - W_t(X) / W_t(β_t))` is not
  zero when `s + n ≤ D`. The sentence of `pcs_uniform.rs` "On the coset the product is nonzero at
  every point".
* `coset_pads_reach`: `block_pads_reach` at distinct coset points with that normalization, no `hP`.
* The folded domain. `foldedBasis β f c t = c W_f(β_(f+t))` is the basis after `f` fold steps
  (any nonzero scale `c`), and `affinePt (foldedBasis β f c) (D - f) idx` is the image of the
  fiber `{affinePt β D (idx 2^f + j) : j < 2^f}` under `c W_f` (`folded_affinePt`).
  `foldedBasis_independent`: the image of an independent `β_0, .., β_D` is independent, offset
  included (`W_f` is linear with kernel `span(β_0, .., β_(f-1))`).
  `subspacePoly_foldedBasis`: `W'_t(c W_f(X)) = c^(2^t) W_(f+t)(X)` (with `c = 1` it is
  `W'_t ∘ W_f = W_(f+t)`), and `normCoord_folded`: the normalized coordinates of the image are the
  normalized coordinates `f + t` of the point, and `folded_blockFib_eq`: reading the rows at a
  folded point is reading them at the coordinates `f, f + 1, ..` of any point of its fiber.
  `folded_coset_pads_reach`: H1 on the step-`f` domain with no further hypothesis.
* The code's recursion. `codeStep` is one step of `Subspaces::on_coset` (`pcs.rs`: `tw = b / b_0`,
  next `tw^2 + tw`, the offset carried as the last basis element), `codeBasis β f` its `f`-fold
  iterate. `codeStep_eq`: a step is `W_1` of the step's basis over `b_0^2`.
  `codeBasis_eq_foldedBasis`: the iterate is `foldedBasis β f c` with `c ≠ 0`.
  `code_step_pads_reach`: H1 on the domain the code reaches after `f` steps.
* Over `GF(2^64)` with the basis `X^0, X^1, ..` of the code (`CosetZkBaseFold.gf64StdBasis`, the
  bits of a word): `gf64_independent` (`X^0, .., X^D` independent for `D < 64`), `gf64_affinePt`
  (coset point `idx` is the word `2^D + idx`), and `gf64_coset_pads_reach`,
  `gf64_folded_coset_pads_reach`, `gf64_code_step_pads_reach` for every `D < 64`.

## Instances and teeth

* Over `GF(4)`: `β_0 = 1`, `β_1 = w` are independent (`gf4_independent`); rows of two words, one
  pad, one opened coset point (`gf4_coset_pads_reach`); the coordinates at the coset points are
  `w` and `w^2` and at `β_0` it is `1` (`example`s).
* `subspace_padFactor_eq_zero`: at a point of the subspace itself (`X = β_(s+j)`, not on the
  coset) a coordinate is `1` and the factor is zero (`OpeningPads.padFactor_eq_zero`);
  `gf4_subspace_pads_do_not_reach`: opened at `β_0`, the pads do not reach the fiber
  (`OpeningPads.block_pads_do_not_reach`).

## What stays a hypothesis

* That the code's row `u` of the first stage, read at an opened fiber, is `blockFib`'s
  multilinear read of the row at the folded point: the row layout (`UniformPlan::code_index`) and
  the code's evaluation of a row in the normalized novel basis are not modelled here. The
  coordinates themselves are the code's: `codeBasis_eq_foldedBasis` and `normCoord_folded` (the
  normalized coordinates do not depend on the scale, so `point(step, idx) = affinePt / b_0` has the
  same ones).
-/

namespace Dsig.Crypto.CosetPads

set_option autoImplicit false

open Lean.Grind
open Dsig.Crypto.ZkSumcheckChar2 (psum psum_congr psum_mul_left psum_add pprod pprod_congr)
open Dsig.Crypto.PadsInterpolation (subspacePt subspacePoly affinePt subspacePt_eq_psum
  subspacePt_two_pow_add subspacePoly_affine_ne_zero affinePt_ne_of_ne pprod_ne_zero pprod_eq_zero
  mul_ne_zero')
open Dsig.Crypto.CosetZkBaseFold (pprod_split psum_split pprod_mul char2_neg_eq char2_add_self
  subspacePoly_zero_eq subspacePoly_at_zero subspacePoly_vanishes_on_subspace subspacePt_two_pow
  subspacePoly_basis_ne_zero testBit_mul_two_pow_add)
open Dsig.Crypto.OpeningPads (mlRead padFactor highCoords padFactor_eq_zero blockPad blockFib
  block_pads_reach)
open Dsig.Crypto.OpeningMask (PadsReachFibers)

section Subspace

variable {F : Type} [Field F]

/-- **The recursion of the subspace polynomial**: `W_(t+1)(X) = W_t(X) W_t(X - β_t)`. The points of
`span(β_0, .., β_t)` are those of `span(β_0, .., β_(t-1))` and their translates by `β_t`. -/
theorem subspacePoly_succ (β : Nat → F) (t : Nat) (X : F) :
    subspacePoly β (t + 1) X = subspacePoly β t X * subspacePoly β t (X - β t) := by
  unfold subspacePoly
  rw [show 2 ^ (t + 1) = 2 ^ t + 2 ^ t by rw [Nat.pow_succ]; omega, pprod_split]
  congr 1
  apply pprod_congr
  intro k hk
  rw [subspacePt_two_pow_add β hk]
  grind

/-- **Additivity in characteristic 2**: `W_t(X + Y) = W_t(X) + W_t(Y)`. -/
theorem subspacePoly_add (h2 : (2 : F) = 0) (β : Nat → F) :
    ∀ (t : Nat) (X Y : F), subspacePoly β t (X + Y) = subspacePoly β t X + subspacePoly β t Y
  | 0, X, Y => by simp only [subspacePoly_zero_eq]
  | t + 1, X, Y => by
    have ih := subspacePoly_add h2 β t
    have hsub : ∀ Z, subspacePoly β t (Z - β t) = subspacePoly β t Z + subspacePoly β t (β t) := by
      intro Z
      have hn := char2_neg_eq h2 (β t)
      rw [show Z - β t = Z + β t by grind]
      exact ih Z (β t)
    rw [subspacePoly_succ, subspacePoly_succ, subspacePoly_succ, hsub, hsub, hsub, ih X Y]
    have hAB := char2_add_self h2 (subspacePoly β t X * subspacePoly β t Y)
    grind

/-- The step in characteristic 2: `W_(t+1) = W_t (W_t + W_t(β_t))`. -/
theorem subspacePoly_succ_char_two (h2 : (2 : F) = 0) (β : Nat → F) (t : Nat) (X : F) :
    subspacePoly β (t + 1) X = subspacePoly β t X * (subspacePoly β t X + subspacePoly β t (β t)) := by
  have hn := char2_neg_eq h2 (β t)
  rw [subspacePoly_succ, show X - β t = X + β t by grind, subspacePoly_add h2]

/-- `W_t(X - Y) = W_t(X) - W_t(Y)` in characteristic 2. -/
theorem subspacePoly_sub (h2 : (2 : F) = 0) (β : Nat → F) (t : Nat) (X Y : F) :
    subspacePoly β t (X - Y) = subspacePoly β t X - subspacePoly β t Y := by
  have hY := char2_neg_eq h2 Y
  have hW := char2_neg_eq h2 (subspacePoly β t Y)
  rw [show X - Y = X + Y by grind, subspacePoly_add h2]
  grind

/-- A product over a field is zero exactly when a factor is. -/
theorem pprod_eq_zero_iff (f : Nat → F) (n : Nat) : pprod n f = 0 ↔ ∃ i, i < n ∧ f i = 0 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    exact pprod_ne_zero f n (fun i hi hfi => hne ⟨i, hi, hfi⟩) h
  · rintro ⟨i, hi, hfi⟩
    exact pprod_eq_zero f i hfi n hi

/-- **The zero set**: `W_t(Y) = 0` exactly at the points of `span(β_0, .., β_(t-1))`. -/
theorem subspacePoly_eq_zero_iff (β : Nat → F) (t : Nat) (Y : F) :
    subspacePoly β t Y = 0 ↔ ∃ k, k < 2 ^ t ∧ Y = subspacePt β k := by
  unfold subspacePoly
  rw [pprod_eq_zero_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, by grind⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, by rw [h]; grind⟩

end Subspace

section Coset

variable {F : Type} [Field F]

/-- `β_0, .., β_D` are independent over `GF(2)`: their `2^(D+1)` subspace points are distinct. -/
def Independent (β : Nat → F) (D : Nat) : Prop :=
  ∀ u v, u < 2 ^ (D + 1) → v < 2 ^ (D + 1) → subspacePt β u = subspacePt β v → u = v

theorem Independent.lower {β : Nat → F} {D : Nat} (hind : Independent β D) :
    ∀ u v, u < 2 ^ D → v < 2 ^ D → subspacePt β u = subspacePt β v → u = v := by
  intro u v hu hv
  have hle : 2 ^ D ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact hind u v (by omega) (by omega)

/-- With `β_0, .., β_t` independent, `W_t(β_t) ≠ 0`: the normalization is defined. -/
theorem basis_norm_ne_zero {β : Nat → F} {D t : Nat} (hind : Independent β D) (ht : t ≤ D) :
    subspacePoly β t (β t) ≠ 0 :=
  subspacePoly_basis_ne_zero β (d0 := D + 1) (by omega) hind

/-- **On the coset `W_t` misses `W_t(β_t)`.** With `β_0, .., β_D` independent, `t < D` and `X` a
point of `β_D + span(β_0, .., β_(D-1))`: `W_t(X) ≠ W_t(β_t)`. Otherwise `W_(t+1)(X) =
W_t(X) (W_t(X) + W_t(β_t))` would be zero, and `W_(t+1)` has no zero on the coset
(`PadsInterpolation.subspacePoly_affine_ne_zero`). -/
theorem subspacePoly_affine_ne_basis (h2 : (2 : F) = 0) {β : Nat → F} {D t idx : Nat}
    (hind : Independent β D) (ht : t < D) (hidx : idx < 2 ^ D) :
    subspacePoly β t (affinePt β D idx) ≠ subspacePoly β t (β t) := by
  intro heq
  have hW := subspacePoly_affine_ne_zero β hind (show t + 1 ≤ D by omega) hidx
  rw [subspacePoly_succ_char_two h2, heq, char2_add_self h2] at hW
  exact hW (by grind)

/-- The normalized coordinate `W_t(X) / W_t(β_t)` of a coset point is not `1` (`t < D`). -/
theorem coset_coord_ne_one (h2 : (2 : F) = 0) {β : Nat → F} {D t idx : Nat}
    (hind : Independent β D) (ht : t < D) (hidx : idx < 2 ^ D) :
    (subspacePoly β t (β t))⁻¹ * subspacePoly β t (affinePt β D idx) ≠ 1 := by
  intro h
  have hc := basis_norm_ne_zero hind (Nat.le_of_lt ht)
  apply subspacePoly_affine_ne_basis h2 hind ht hidx
  have hinv := Field.mul_inv_cancel hc
  calc subspacePoly β t (affinePt β D idx)
      = (subspacePoly β t (β t) * (subspacePoly β t (β t))⁻¹) * subspacePoly β t (affinePt β D idx) := by
        rw [hinv]; grind
    _ = subspacePoly β t (β t) * ((subspacePoly β t (β t))⁻¹ * subspacePoly β t (affinePt β D idx)) := by
        grind
    _ = subspacePoly β t (β t) := by rw [h]; grind

/-- The pad factor is not zero when no coordinate in its range is `1`. -/
theorem padFactor_ne_zero (s : Nat) (a : Nat → F) :
    ∀ n : Nat, (∀ j, j < n → a (s + j) ≠ 1) → padFactor s a n ≠ 0
  | 0, _ => fun h => Field.zero_ne_one h.symm
  | n + 1, h => by
    simp only [padFactor]
    refine mul_ne_zero' ?_ (padFactor_ne_zero s a n fun j hj => h j (by omega))
    intro h0
    exact h n (by omega) (by grind)

/-- The normalization `κ t = 1 / W_t(β_t)` of the code. -/
def normKappa (β : Nat → F) (t : Nat) : F := (subspacePoly β t (β t))⁻¹

/-- **The pad factor is not zero on the coset**: with `β_0, .., β_D` independent and `s + n ≤ D`,
`prod_(s ≤ t < s + n) (1 - W_t(X) / W_t(β_t)) ≠ 0` at every point `X` of the coset. -/
theorem coset_padFactor_ne_zero (h2 : (2 : F) = 0) {β : Nat → F} {D s n idx : Nat}
    (hind : Independent β D) (hsn : s + n ≤ D) (hidx : idx < 2 ^ D) :
    padFactor s (fun t => normKappa β t * subspacePoly β t (affinePt β D idx)) n ≠ 0 :=
  padFactor_ne_zero s _ n fun j hj => coset_coord_ne_one h2 hind (by omega) hidx

/-- The read of `2^m` values depends on the coordinates `a 0, .., a (m - 1)` only. -/
theorem mlRead_congr_coords : ∀ (m : Nat) (a a' val : Nat → F), (∀ t, t < m → a t = a' t) →
    mlRead m a val = mlRead m a' val
  | 0, _, _, _, _ => rfl
  | m + 1, a, a', val, h => by
    have ih : ∀ v, mlRead m a v = mlRead m a' v :=
      fun v => mlRead_congr_coords m a a' v (fun t ht => h t (by omega))
    simp only [mlRead, ih, h m (by omega)]

theorem blockFib_congr_kappa {U : Type} (β κ κ' : Nat → F) (m q : Nat) (X : Nat → F)
    (h : ∀ t, t < m → κ t = κ' t) :
    blockFib (U := U) β κ m q X = blockFib (U := U) β κ' m q X := by
  funext x k
  simp only [blockFib]
  by_cases hk : k.2 < q
  · simp only [hk, ↓reduceIte]
    exact mlRead_congr_coords m _ _ _ fun t ht => by rw [h t ht]
  · simp only [hk, ↓reduceIte]

/-- **H1 on the coset.** Rows of `2^(s + n)` words with a pad block of `2^s` words each, at most
`2^s` distinct opened points of the coset `β_D + span(β_0, .., β_(D-1))`, read at the normalized
coordinates `W_t(X) / W_t(β_t)`, `s + n ≤ D`: the pads reach the opened fibers.
Hypotheses: `h2` is the characteristic of the field (`GF(2^64)`: `CosetZkBaseFold.gf2_64_two_eq_zero`);
`hind` is the independence of the basis with its offset (`GF(2^64)`, `X^i`:
`CosetZkBaseFold.subspacePt_gf64StdBasis_inj`; the folded basis: `foldedBasis_independent`);
`hsn`, `hq`, `hidx`, `hdist` are the shape of the opening (row length, pad block, opened indices
on the domain, distinct). -/
theorem coset_pads_reach {U : Type} (h2 : (2 : F) = 0) (β : Nat → F) (D s n q : Nat)
    (hind : Independent β D) (hsn : s + n ≤ D) (hq : q ≤ 2 ^ s) (idx : Nat → Nat)
    (hidx : ∀ i, i < q → idx i < 2 ^ D)
    (hdist : ∀ i j, i < q → j < q → i ≠ j → idx i ≠ idx j) :
    PadsReachFibers (blockPad s) (fun _ => false)
      (blockFib (U := U) β (normKappa β) (s + n) q (fun i => affinePt β D (idx i))) := by
  let κ' : Nat → F := fun t => if t < s + n then normKappa β t else 1
  have hκ' : ∀ t, κ' t ≠ 0 := by
    intro t
    by_cases ht : t < s + n
    · simp only [κ', ht, ↓reduceIte, normKappa]
      intro h0
      have hinv := Field.mul_inv_cancel (basis_norm_ne_zero hind (show t ≤ D by omega))
      rw [h0] at hinv
      exact Field.zero_ne_one (α := F) (by grind)
    · simp only [κ', ht, ↓reduceIte]
      exact fun h => Field.zero_ne_one h.symm
  rw [blockFib_congr_kappa β (normKappa β) κ' (s + n) q _ fun t ht => by simp only [κ', ht, ↓reduceIte]]
  refine block_pads_reach β κ' hκ' s n q hq _
    (fun i j hi hj hij => affinePt_ne_of_ne β hind (hidx i hi) (hidx j hj) (hdist i j hi hj hij))
    fun i hi => padFactor_ne_zero s _ n fun j hj => ?_
  have hlt : s + j < s + n := by omega
  simp only [κ', hlt, ↓reduceIte]
  exact coset_coord_ne_one h2 hind (by omega) (hidx i hi)

/-- **Tooth: a point of the subspace.** At `X = β_t` (in the subspace, not on the coset) the
coordinate `t` is `1` and the pad factor over `s ≤ t < s + n` is zero. -/
theorem subspace_padFactor_eq_zero (h2 : (2 : F) = 0) {β : Nat → F} {D s n j : Nat}
    (hind : Independent β D) (hsn : s + n ≤ D) (hj : j < n) :
    padFactor s (fun t => normKappa β t * subspacePoly β t (β (s + j))) n = 0 := by
  apply padFactor_eq_zero h2
  have hmem : ∀ m, j < m → normKappa β (s + j) * subspacePoly β (s + j) (β (s + j)) ∈
      highCoords s (fun t => normKappa β t * subspacePoly β t (β (s + j))) m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      simp only [highCoords]
      by_cases hjm : j = m
      · subst hjm; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (by omega))
  have h1 : normKappa β (s + j) * subspacePoly β (s + j) (β (s + j)) = 1 := by
    simp only [normKappa]
    have := Field.mul_inv_cancel (basis_norm_ne_zero hind (show s + j ≤ D by omega))
    grind
  rw [← h1]
  exact hmem n hj

end Coset

/-! ## The folded domain -/

section Folded

variable {F : Type} [Field F]

theorem subspacePt_scale (c : F) (γ : Nat → F) (k : Nat) :
    subspacePt (fun t => c * γ t) k = c * subspacePt γ k := by
  unfold subspacePt
  rw [← psum_mul_left]
  apply psum_congr
  intro b _
  by_cases hb : k.testBit b <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] <;> grind

/-- `W_t` maps a sum to the sum of the images (characteristic 2). -/
theorem subspacePoly_psum (h2 : (2 : F) = 0) (β : Nat → F) (t : Nat) (g : Nat → F) :
    ∀ n : Nat, subspacePoly β t (psum n g) = psum n (fun i => subspacePoly β t (g i))
  | 0 => subspacePoly_at_zero β t
  | n + 1 => by
    simp only [psum]
    rw [subspacePoly_add h2, subspacePoly_psum h2 β t g n]

/-- `W_t` maps the points of `span(γ)` to the points of `span(W_t(γ))` (characteristic 2). -/
theorem subspacePoly_subspacePt (h2 : (2 : F) = 0) (β γ : Nat → F) (t k : Nat) :
    subspacePoly β t (subspacePt γ k) = subspacePt (fun b => subspacePoly β t (γ b)) k := by
  unfold subspacePt
  rw [subspacePoly_psum h2]
  apply psum_congr
  intro b _
  by_cases hb : k.testBit b <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, subspacePoly_at_zero]

theorem mul_two_pow_add_lt {f M v j : Nat} (hv : v < 2 ^ M) (hj : j < 2 ^ f) :
    v * 2 ^ f + j < 2 ^ (M + f) := by
  have h1 : (v + 1) * 2 ^ f ≤ 2 ^ M * 2 ^ f := Nat.mul_le_mul_right (2 ^ f) hv
  rw [Nat.succ_mul] at h1
  rw [Nat.pow_add]
  omega

/-- Point `k 2^f + j` of `span(β)` (`j < 2^f`) is point `k` of `span(β_f, β_(f+1), ..)` plus point
`j` of `span(β_0, .., β_(f-1))`. -/
theorem subspacePt_shift (β : Nat → F) (f k j : Nat) (hj : j < 2 ^ f) :
    subspacePt β (k * 2 ^ f + j) = subspacePt (fun t => β (f + t)) k + subspacePt β j := by
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have hlt : k * 2 ^ f + j < 2 ^ (f + k) := by
    rw [Nat.add_comm f k]; exact mul_two_pow_add_lt hk hj
  rw [subspacePt_eq_psum β hlt, subspacePt_eq_psum (fun t => β (f + t)) hk, subspacePt_eq_psum β hj,
    psum_split]
  have hlo : psum f (fun b => if (k * 2 ^ f + j).testBit b then β b else 0)
      = psum f (fun b => if j.testBit b then β b else 0) :=
    psum_congr _ _ _ fun b hb => by rw [testBit_mul_two_pow_add hj]; simp only [hb, ↓reduceIte]
  have hhi : psum k (fun i => if (k * 2 ^ f + j).testBit (f + i) then β (f + i) else 0)
      = psum k (fun i => if k.testBit i then β (f + i) else 0) :=
    psum_congr _ _ _ fun i _ => by
      rw [testBit_mul_two_pow_add hj]
      have hn : ¬ f + i < f := by omega
      simp only [hn, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [hlo, hhi]
  grind

/-- The basis after `f` fold steps: `c W_f(β_(f+t))`, any nonzero scale `c`. -/
def foldedBasis (β : Nat → F) (f : Nat) (c : F) (t : Nat) : F :=
  c * subspacePoly β f (β (f + t))

theorem subspacePt_foldedBasis (h2 : (2 : F) = 0) (β : Nat → F) (f : Nat) (c : F) (k : Nat) :
    subspacePt (foldedBasis β f c) k = c * subspacePoly β f (subspacePt β (k * 2 ^ f)) := by
  have hk0 := subspacePt_shift β f k 0 (Nat.two_pow_pos f)
  rw [Nat.add_zero, CosetZkBaseFold.subspacePt_zero] at hk0
  rw [hk0, Semiring.add_zero (subspacePt (fun t => β (f + t)) k), subspacePoly_subspacePt h2,
    ← subspacePt_scale]
  rfl

/-- `W_f` is constant on each fiber `{k 2^f + j : j < 2^f}`. -/
theorem subspacePoly_fiber (h2 : (2 : F) = 0) (β : Nat → F) (f k j : Nat) (hj : j < 2 ^ f) :
    subspacePoly β f (subspacePt β (k * 2 ^ f + j)) = subspacePoly β f (subspacePt β (k * 2 ^ f)) := by
  have hk0 := subspacePt_shift β f k 0 (Nat.two_pow_pos f)
  rw [Nat.add_zero] at hk0
  rw [subspacePt_shift β f k j hj, hk0, subspacePoly_add h2, subspacePoly_add h2,
    subspacePoly_vanishes_on_subspace β hj, CosetZkBaseFold.subspacePt_zero, subspacePoly_at_zero]

/-- **The image of a fiber.** Point `idx` of the coset of the folded domain is the image under
`c W_f` of every point `idx 2^f + j` (`j < 2^f`) of the coset `β_D + span(β_0, .., β_(D-1))`. -/
theorem folded_affinePt (h2 : (2 : F) = 0) (β : Nat → F) (c : F) {D f idx j : Nat} (hf : f ≤ D)
    (hj : j < 2 ^ f) :
    affinePt (foldedBasis β f c) (D - f) idx = c * subspacePoly β f (affinePt β D (idx * 2 ^ f + j)) := by
  unfold affinePt
  have hD : 2 ^ D + (idx * 2 ^ f + j) = (2 ^ (D - f) + idx) * 2 ^ f + j := by
    rw [Nat.add_mul, ← Nat.pow_add, Nat.sub_add_cancel hf, Nat.add_assoc]
  rw [subspacePt_foldedBasis h2, hD, subspacePoly_fiber h2 β f _ j hj]

/-- **The folded basis is independent, offset included.** If `β_0, .., β_D` are independent and
`f ≤ D`, so are the `D - f + 1` elements `c W_f(β_f), .., c W_f(β_D)` (`c ≠ 0`): `W_f` is linear
with kernel `span(β_0, .., β_(f-1))` (`subspacePoly_eq_zero_iff`). -/
theorem foldedBasis_independent (h2 : (2 : F) = 0) {β : Nat → F} {D f : Nat} (c : F) (hc : c ≠ 0)
    (hind : Independent β D) (hf : f ≤ D) : Independent (foldedBasis β f c) (D - f) := by
  intro u v hu hv heq
  rw [subspacePt_foldedBasis h2, subspacePt_foldedBasis h2] at heq
  have hW : subspacePoly β f (subspacePt β (u * 2 ^ f)) = subspacePoly β f (subspacePt β (v * 2 ^ f)) := by
    have hinv := Field.mul_inv_cancel hc
    calc subspacePoly β f (subspacePt β (u * 2 ^ f))
        = (c * c⁻¹) * subspacePoly β f (subspacePt β (u * 2 ^ f)) := by rw [hinv]; grind
      _ = c⁻¹ * (c * subspacePoly β f (subspacePt β (u * 2 ^ f))) := by grind
      _ = c⁻¹ * (c * subspacePoly β f (subspacePt β (v * 2 ^ f))) := by rw [heq]
      _ = (c * c⁻¹) * subspacePoly β f (subspacePt β (v * 2 ^ f)) := by grind
      _ = subspacePoly β f (subspacePt β (v * 2 ^ f)) := by rw [hinv]; grind
  have hz : subspacePoly β f (subspacePt β (u * 2 ^ f) - subspacePt β (v * 2 ^ f)) = 0 := by
    rw [subspacePoly_sub h2, hW]; grind
  obtain ⟨j, hj, hjeq⟩ := (subspacePoly_eq_zero_iff β f _).1 hz
  have hv0 := subspacePt_shift β f v 0 (Nat.two_pow_pos f)
  rw [Nat.add_zero, CosetZkBaseFold.subspacePt_zero] at hv0
  have hsum : subspacePt β (u * 2 ^ f) = subspacePt β (v * 2 ^ f + j) := by
    rw [subspacePt_shift β f v j hj, ← Semiring.add_zero (subspacePt (fun t => β (f + t)) v), ← hv0]
    grind
  have hM : D - f + 1 + f = D + 1 := by omega
  have hu' : u * 2 ^ f + 0 < 2 ^ (D + 1) := hM ▸ mul_two_pow_add_lt hu (Nat.two_pow_pos f)
  have hv' : v * 2 ^ f + j < 2 ^ (D + 1) := hM ▸ mul_two_pow_add_lt hv hj
  have hidx := hind _ _ (by simpa using hu') hv' hsum
  have hpos := Nat.two_pow_pos f
  have hdu : u * 2 ^ f / 2 ^ f = u := Nat.mul_div_cancel u hpos
  have hdv : (v * 2 ^ f + j) / 2 ^ f = v := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hj, Nat.add_zero]
  rw [← hdu, ← hdv, hidx]

theorem pow_ne_zero' {c : F} (hc : c ≠ 0) : ∀ n : Nat, c ^ n ≠ 0
  | 0 => by rw [Semiring.pow_zero]; exact fun h => Field.zero_ne_one h.symm
  | n + 1 => by rw [Semiring.pow_succ]; exact mul_ne_zero' (pow_ne_zero' hc n) hc

/-- **Composition of subspace polynomials.** The subspace polynomial `W'_t` of the folded basis
after `c W_f` is `c^(2^t) W_(f+t)`; with `c = 1`, `W'_t ∘ W_f = W_(f+t)`. -/
theorem subspacePoly_foldedBasis (h2 : (2 : F) = 0) (β : Nat → F) (f : Nat) (c : F) :
    ∀ (t : Nat) (X : F), subspacePoly (foldedBasis β f c) t (c * subspacePoly β f X)
      = c ^ (2 ^ t) * subspacePoly β (f + t) X
  | 0, X => by
    rw [subspacePoly_zero_eq, Nat.add_zero, Nat.pow_zero, Semiring.pow_succ, Semiring.pow_zero]
    grind
  | t + 1, X => by
    have ih := subspacePoly_foldedBasis h2 β f c t
    have hstep : c * subspacePoly β f X - foldedBasis β f c t
        = c * subspacePoly β f (X - β (f + t)) := by
      rw [subspacePoly_sub h2]; unfold foldedBasis; grind
    rw [subspacePoly_succ, hstep, ih, ih, show f + (t + 1) = (f + t) + 1 from rfl, subspacePoly_succ,
      show 2 ^ (t + 1) = 2 ^ t + 2 ^ t by rw [Nat.pow_succ]; omega,
      Dsig.Crypto.PadsInterpolation.pow_add_eq]
    grind

/-- **The normalized coordinates compose.** The normalized coordinate `t` of the folded domain at
the image `c W_f(X)` of a point is the normalized coordinate `f + t` of the point (`c ≠ 0`). -/
theorem normCoord_folded (h2 : (2 : F) = 0) (β : Nat → F) (f : Nat) {c : F} (hc : c ≠ 0) (t : Nat)
    (X : F) :
    normKappa (foldedBasis β f c) t * subspacePoly (foldedBasis β f c) t (c * subspacePoly β f X)
      = normKappa β (f + t) * subspacePoly β (f + t) X := by
  unfold normKappa
  have hb : foldedBasis β f c t = c * subspacePoly β f (β (f + t)) := rfl
  rw [hb, subspacePoly_foldedBasis h2, subspacePoly_foldedBasis h2]
  have he := pow_ne_zero' hc (2 ^ t)
  generalize c ^ (2 ^ t) = e at he ⊢
  generalize subspacePoly β (f + t) (β (f + t)) = A
  generalize subspacePoly β (f + t) X = B
  by_cases hA : A = 0
  · subst hA
    rw [show e * 0 = (0 : F) by grind, Field.inv_zero]
    grind
  · have heA := Field.mul_inv_cancel (mul_ne_zero' he hA)
    have hA' := Field.mul_inv_cancel hA
    have he' := Field.mul_inv_cancel he
    calc (e * A)⁻¹ * (e * B) = (e * A)⁻¹ * (e * A) * (A⁻¹ * B) := by
          rw [show (e * A)⁻¹ * (e * A) * (A⁻¹ * B) = (e * A)⁻¹ * (e * B) * (A * A⁻¹) by grind, hA']
          grind
      _ = A⁻¹ * B := by rw [show (e * A)⁻¹ * (e * A) = (e * A) * (e * A)⁻¹ by grind, heA]; grind

/-- **The fibers of the folded domain are reads at the point's own coordinates.** Reading the rows
at point `idx i` of the folded coset with the folded normalized coordinates is reading them at
the normalized coordinates `f, f + 1, ..` of any point `idx i 2^f + j i` (`j i < 2^f`) of the
opened fiber. -/
theorem folded_blockFib_eq {U : Type} (h2 : (2 : F) = 0) (β : Nat → F) {D f : Nat} {c : F}
    (hc : c ≠ 0) (hf : f ≤ D) (m q : Nat) (idx j : Nat → Nat) (hj : ∀ i, j i < 2 ^ f) :
    blockFib (U := U) (foldedBasis β f c) (normKappa (foldedBasis β f c)) m q
        (fun i => affinePt (foldedBasis β f c) (D - f) (idx i))
      = fun x k => if k.2 < q then
          mlRead m (fun t => normKappa β (f + t)
            * subspacePoly β (f + t) (affinePt β D (idx k.2 * 2 ^ f + j k.2))) (fun y => x (k.1, y))
          else 0 := by
  funext x k
  simp only [blockFib]
  by_cases hk : k.2 < q
  · simp only [hk, ↓reduceIte]
    apply mlRead_congr_coords
    intro t _
    rw [folded_affinePt h2 β c hf (hj k.2), normCoord_folded h2 β f hc]
  · simp only [hk, ↓reduceIte]

/-- **H1 on the folded domain.** The step-`f` domain of an independent coset is again an
independent coset (`foldedBasis_independent`), so `coset_pads_reach` holds there: rows of
`2^(s + n)` words with a pad block of `2^s` words, `f + s + n ≤ D`, at most `2^s` distinct opened
points `idx i < 2^(D - f)` of the folded coset. Hypotheses: `h2`, `hind` as in `coset_pads_reach`;
`hc` is the code's normalization (`1 / b_0` at each step, nonzero); the rest is the shape of the
opening. -/
theorem folded_coset_pads_reach {U : Type} (h2 : (2 : F) = 0) (β : Nat → F) (D f s n q : Nat)
    (c : F) (hc : c ≠ 0) (hind : Independent β D) (hfsn : f + s + n ≤ D) (hq : q ≤ 2 ^ s)
    (idx : Nat → Nat) (hidx : ∀ i, i < q → idx i < 2 ^ (D - f))
    (hdist : ∀ i j, i < q → j < q → i ≠ j → idx i ≠ idx j) :
    PadsReachFibers (blockPad s) (fun _ => false)
      (blockFib (U := U) (foldedBasis β f c) (normKappa (foldedBasis β f c)) (s + n) q
        (fun i => affinePt (foldedBasis β f c) (D - f) (idx i))) :=
  coset_pads_reach h2 _ (D - f) s n q (foldedBasis_independent h2 c hc hind (by omega)) (by omega)
    hq idx hidx hdist

/-- One step of `Subspaces::on_coset` (`pcs.rs`) with the coset offset as the last basis element:
`tw = b_(i+1) / b_0`, next `tw^2 + tw`. The code applies the same map to the offset
(`o = shift / b_0`, next `o^2 + o`) and drops `b_0`. -/
def codeStep (b : Nat → F) (i : Nat) : F :=
  b (i + 1) * (b 0)⁻¹ * (b (i + 1) * (b 0)⁻¹) + b (i + 1) * (b 0)⁻¹

/-- The basis (offset last) after `f` steps of `Subspaces::on_coset`. -/
def codeBasis (β : Nat → F) : Nat → Nat → F
  | 0 => β
  | f + 1 => codeStep (codeBasis β f)

/-- A step of the code is `W_1` of the step's basis, scaled by `1 / b_0^2`. -/
theorem codeStep_eq (h2 : (2 : F) = 0) (b : Nat → F) (hb : b 0 ≠ 0) (i : Nat) :
    codeStep b i = ((b 0)⁻¹ * (b 0)⁻¹) * subspacePoly b 1 (b (i + 1)) := by
  rw [subspacePoly_succ, subspacePoly_zero_eq, subspacePoly_zero_eq]
  unfold codeStep
  have hinv := Field.mul_inv_cancel hb
  have hn := char2_neg_eq h2 (b 0)
  generalize b (i + 1) = y
  generalize (b 0)⁻¹ = z at hinv ⊢
  have e1 : y - b 0 = y + b 0 := by grind
  rw [e1]
  have e2 : z * z * (y * (y + b 0)) = y * z * (y * z) + y * z * (b 0 * z) := by grind
  rw [e2, show b 0 * z = 1 by grind]
  grind

/-- **The code's recursion lands on the folded basis.** After `f ≤ D` steps of
`Subspaces::on_coset` on an independent `β_0, .., β_D`, the basis is `foldedBasis β f c` for a
nonzero `c` (`c_(f+1) = 1 / W_f(β_f)^2`). -/
theorem codeBasis_eq_foldedBasis (h2 : (2 : F) = 0) {β : Nat → F} {D : Nat} (hind : Independent β D) :
    ∀ f : Nat, f ≤ D → ∃ c : F, c ≠ 0 ∧ codeBasis β f = foldedBasis β f c
  | 0, _ => ⟨1, fun h => Field.zero_ne_one h.symm, by
      funext t
      simp only [codeBasis, foldedBasis, subspacePoly_zero_eq, Nat.zero_add]
      grind⟩
  | f + 1, hf => by
    obtain ⟨c, hc, hcb⟩ := codeBasis_eq_foldedBasis h2 hind f (by omega)
    have hb0 : foldedBasis β f c 0 ≠ 0 :=
      mul_ne_zero' hc (basis_norm_ne_zero hind (show f + 0 ≤ D by omega))
    refine ⟨(foldedBasis β f c 0)⁻¹ * (foldedBasis β f c 0)⁻¹ * c ^ (2 ^ 1), ?_, ?_⟩
    · have hi : (foldedBasis β f c 0)⁻¹ ≠ 0 := by
        intro h0
        have := Field.mul_inv_cancel hb0
        rw [h0] at this
        exact Field.zero_ne_one (α := F) (by grind)
      exact mul_ne_zero' (mul_ne_zero' hi hi) (pow_ne_zero' hc _)
    · funext i
      simp only [codeBasis]
      rw [hcb, codeStep_eq h2 _ hb0]
      have hpt : foldedBasis β f c (i + 1) = c * subspacePoly β f (β (f + (i + 1))) := rfl
      rw [hpt, subspacePoly_foldedBasis h2 β f c 1, show f + (i + 1) = f + 1 + i by omega]
      unfold foldedBasis
      grind

/-- **H1 on the code's step-`f` domain.** The basis and offset that `Subspaces::on_coset` reaches
after `f` steps carry `coset_pads_reach` with no hypothesis beyond the shape, the characteristic
and the independence of the starting basis with its offset (`gf64_independent` for the code). -/
theorem code_step_pads_reach {U : Type} (h2 : (2 : F) = 0) (β : Nat → F) (D f s n q : Nat)
    (hind : Independent β D) (hfsn : f + s + n ≤ D) (hq : q ≤ 2 ^ s) (idx : Nat → Nat)
    (hidx : ∀ i, i < q → idx i < 2 ^ (D - f))
    (hdist : ∀ i j, i < q → j < q → i ≠ j → idx i ≠ idx j) :
    PadsReachFibers (blockPad s) (fun _ => false)
      (blockFib (U := U) (codeBasis β f) (normKappa (codeBasis β f)) (s + n) q
        (fun i => affinePt (codeBasis β f) (D - f) (idx i))) := by
  obtain ⟨c, hc, hcb⟩ := codeBasis_eq_foldedBasis h2 hind f (by omega)
  rw [hcb]
  exact folded_coset_pads_reach h2 β D f s n q c hc hind hfsn hq idx hidx hdist

end Folded

/-! ## The code's domain over `GF(2^64)` -/

section GF64

open Dsig.BinField (GF2_64)
open Dsig.Crypto.CosetZkBaseFold (gf64StdBasis gf2_64_two_eq_zero subspacePt_gf64StdBasis
  subspacePt_gf64StdBasis_inj)

/-- The basis `X^0, .., X^D` of `GF(2^64)` (the bits of a word) is independent for `D < 64`. -/
theorem gf64_independent {D : Nat} (hD : D < 64) : Independent gf64StdBasis D :=
  subspacePt_gf64StdBasis_inj (by omega)

/-- Point `idx` of the coset is the word `2^D + idx`: `X^D` plus the word `idx`, the code's
`Subspaces::coset(D, ..)` at step 0. -/
theorem gf64_affinePt {D idx : Nat} (hD : D < 64) (hidx : idx < 2 ^ D) :
    affinePt gf64StdBasis D idx = GF2_64.ofNat (2 ^ D + idx) := by
  unfold affinePt
  have hlt : 2 ^ D + idx < 2 ^ 64 := by
    have h1 : 2 ^ D + 2 ^ D ≤ 2 ^ 64 := by
      rw [← Nat.mul_two, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) hD
    omega
  exact subspacePt_gf64StdBasis hlt

/-- **H1 on the code's coset over `GF(2^64)`**, every `D < 64`. -/
theorem gf64_coset_pads_reach {U : Type} (D s n q : Nat) (hD : D < 64) (hsn : s + n ≤ D)
    (hq : q ≤ 2 ^ s) (idx : Nat → Nat) (hidx : ∀ i, i < q → idx i < 2 ^ D)
    (hdist : ∀ i j, i < q → j < q → i ≠ j → idx i ≠ idx j) :
    PadsReachFibers (blockPad s) (fun _ => false)
      (blockFib (U := U) gf64StdBasis (normKappa gf64StdBasis) (s + n) q
        (fun i => affinePt gf64StdBasis D (idx i))) :=
  coset_pads_reach gf2_64_two_eq_zero gf64StdBasis D s n q (gf64_independent hD) hsn hq idx hidx hdist

/-- **H1 on the code's step-`f` domain over `GF(2^64)`**, every `D < 64`, any nonzero scale. -/
theorem gf64_folded_coset_pads_reach {U : Type} (D f s n q : Nat) (c : GF2_64) (hc : c ≠ 0)
    (hD : D < 64) (hfsn : f + s + n ≤ D) (hq : q ≤ 2 ^ s) (idx : Nat → Nat)
    (hidx : ∀ i, i < q → idx i < 2 ^ (D - f))
    (hdist : ∀ i j, i < q → j < q → i ≠ j → idx i ≠ idx j) :
    PadsReachFibers (blockPad s) (fun _ => false)
      (blockFib (U := U) (foldedBasis gf64StdBasis f c) (normKappa (foldedBasis gf64StdBasis f c))
        (s + n) q (fun i => affinePt (foldedBasis gf64StdBasis f c) (D - f) (idx i))) :=
  folded_coset_pads_reach gf2_64_two_eq_zero gf64StdBasis D f s n q c hc (gf64_independent hD) hfsn
    hq idx hidx hdist

/-- **H1 on the step-`f` domain of `Subspaces::coset(D, ..)`** over `GF(2^64)`: the basis
`X^0, .., X^(D-1)` with offset `X^D`, after `f` steps of the code's recursion, every `D < 64`. -/
theorem gf64_code_step_pads_reach {U : Type} (D f s n q : Nat) (hD : D < 64) (hfsn : f + s + n ≤ D)
    (hq : q ≤ 2 ^ s) (idx : Nat → Nat) (hidx : ∀ i, i < q → idx i < 2 ^ (D - f))
    (hdist : ∀ i j, i < q → j < q → i ≠ j → idx i ≠ idx j) :
    PadsReachFibers (blockPad s) (fun _ => false)
      (blockFib (U := U) (codeBasis gf64StdBasis f) (normKappa (codeBasis gf64StdBasis f)) (s + n) q
        (fun i => affinePt (codeBasis gf64StdBasis f) (D - f) (idx i))) :=
  code_step_pads_reach gf2_64_two_eq_zero gf64StdBasis D f s n q (gf64_independent hD) hfsn hq idx
    hidx hdist

end GF64

/-! ## Over `GF(4)`: the coset `β_1 + span(β_0)` and the subspace point `β_0` -/

section GF4

open Dsig.Crypto.OpeningMask (G4)
open Dsig.Crypto.OpeningPads (gf4Beta gf4Pts instFieldG4 block_pads_do_not_reach)

/-- `β_0 = 1`, `β_1 = w` are independent. -/
theorem gf4_independent : Independent gf4Beta 1 := by
  intro u v hu hv h
  have h4 : (2 : Nat) ^ (1 + 1) = 4 := rfl
  rw [h4] at hu hv
  have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
  have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

/-- The coset points are `w` and `w^2`, and their normalized coordinate `0` is neither `0` nor `1`;
at the subspace point `β_0 = 1` it is `1`. -/
example : affinePt gf4Beta 1 0 = gf4Pts 0 ∧ affinePt gf4Beta 1 1 = gf4Pts 1 := by decide
example : normKappa gf4Beta 0 * subspacePoly gf4Beta 0 (gf4Pts 0) = G4.w ∧
    normKappa gf4Beta 0 * subspacePoly gf4Beta 0 (gf4Pts 1) = G4.w2 ∧
    normKappa gf4Beta 0 * subspacePoly gf4Beta 0 (gf4Beta 0) = 1 := by decide

/-- The instance: rows of two words, one of them the pad, one opened point of the coset. -/
theorem gf4_coset_pads_reach {U : Type} (i0 : Nat) (hi0 : i0 < 2) :
    PadsReachFibers (blockPad 0) (fun _ => false)
      (blockFib (U := U) gf4Beta (normKappa gf4Beta) (0 + 1) 1 (fun _ => affinePt gf4Beta 1 i0)) :=
  coset_pads_reach (by decide) gf4Beta 1 0 1 1 gf4_independent (by decide) (by decide)
    (fun _ => i0) (fun _ _ => hi0) (fun _ _ hi hj hij => absurd (by omega) hij)

/-- **Tooth: the subspace point.** The same rows opened at `β_0 = 1`, in the subspace and not on the
coset: the coordinate is `1` and the pads do not reach the fiber. -/
theorem gf4_subspace_pads_do_not_reach {U : Type} (u : U) :
    ¬ PadsReachFibers (blockPad 0) (fun _ => false)
      (blockFib (U := U) gf4Beta (normKappa gf4Beta) (0 + 1) 1 (fun _ => gf4Beta 0)) :=
  block_pads_do_not_reach u gf4Beta (normKappa gf4Beta) (fun _ => gf4Beta 0) (by decide)

end GF4

#assert_std_axioms subspacePoly_succ
#assert_std_axioms subspacePoly_add
#assert_std_axioms subspacePoly_succ_char_two
#assert_std_axioms subspacePoly_sub
#assert_std_axioms pprod_eq_zero_iff
#assert_std_axioms subspacePoly_eq_zero_iff
#assert_std_axioms Independent.lower
#assert_std_axioms basis_norm_ne_zero
#assert_std_axioms subspacePoly_affine_ne_basis
#assert_std_axioms coset_coord_ne_one
#assert_std_axioms padFactor_ne_zero
#assert_std_axioms coset_padFactor_ne_zero
#assert_std_axioms mlRead_congr_coords
#assert_std_axioms blockFib_congr_kappa
#assert_std_axioms coset_pads_reach
#assert_std_axioms subspace_padFactor_eq_zero
#assert_std_axioms subspacePt_scale
#assert_std_axioms subspacePoly_psum
#assert_std_axioms subspacePoly_subspacePt
#assert_std_axioms mul_two_pow_add_lt
#assert_std_axioms subspacePt_shift
#assert_std_axioms subspacePt_foldedBasis
#assert_std_axioms subspacePoly_fiber
#assert_std_axioms folded_affinePt
#assert_std_axioms foldedBasis_independent
#assert_std_axioms pow_ne_zero'
#assert_std_axioms subspacePoly_foldedBasis
#assert_std_axioms normCoord_folded
#assert_std_axioms folded_blockFib_eq
#assert_std_axioms folded_coset_pads_reach
#assert_std_axioms gf64_independent
#assert_std_axioms gf64_affinePt
#assert_std_axioms gf64_coset_pads_reach
#assert_std_axioms gf64_folded_coset_pads_reach
#assert_std_axioms codeStep_eq
#assert_std_axioms codeBasis_eq_foldedBasis
#assert_std_axioms code_step_pads_reach
#assert_std_axioms gf64_code_step_pads_reach
#assert_std_axioms gf4_independent
#assert_std_axioms gf4_coset_pads_reach
#assert_std_axioms gf4_subspace_pads_do_not_reach

end Dsig.Crypto.CosetPads
