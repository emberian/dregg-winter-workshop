import Dsig.Crypto.OpeningMask
import Dsig.Crypto.PadsInterpolation

/-!
# `Dsig.Crypto.OpeningPads`

H1 of `Dsig.Crypto.OpeningMask` (the pads reach the opened fibers) for `2^s` opened positions:
interpolation on the pad block of each row.

## The model

A row of `2^m` words is read at an opened point through its multilinear extension at the point's
coordinates, `mlRead m a val`. The coordinates are `a t = κ t * W_t(X)`: `W_t` the subspace
polynomial `PadsInterpolation.subspacePoly β t`, `X` the point, `κ t` a nonzero normalization
(`1 / W_t(β_t)` in the code). The pad block of a row is its first `2^s` words.

## What is proved

* `mlRead_pad_block`: a row that is zero off its pad block reads as `padFactor s a n` times the
  read of the block, `padFactor s a n = prod_(s ≤ t < s + n) (1 - a t)`. In characteristic 2 the
  factor is `FiberPads.padWeight` of the high coordinates (`padFactor_eq_padWeight`), and a block
  of two words is the block of `FiberPads.two_pads_explain` (`mlRead_one_char_two`).
* **A1**, `mlRead_reaches_novel`: every combination of the novel basis polynomials
  `X_0, .., X_(2^s - 1)` is the read of some `2^s` values. The multilinear form of the block and
  the novel basis span the same functions of `X`.
* **A2**, `pad_block_interpolates`: at `q ≤ 2^s` distinct points with nonzero factors the `2^s`
  pad values reach any targets (Newton interpolation, `PadsInterpolation.interpolate`, through
  A1).
* **A3**, `block_pads_reach`: `OpeningMask.PadsReachFibers` for a table of rows of `2^(s + n)`
  words with a pad block of `2^s` words each (`blockPad`, `blockFib`), at most `2^s` distinct
  opened points, the pad factor not zero at any of them.

## Instances and teeth

* Over `Rat`: two pad words at two points (`rat_pad_block_two_points`); rows of four words, two of
  them pads, two opened points, factors `-1` and `-5` (`rat_padFactor`, `rat_block_pads_reach`).
* Over `GF(4)` (`OpeningMask.G4`, a field by `instFieldG4`): two pad words at the two points of the
  coset `β_1 + span(β_0)`, where the coordinate is neither `0` nor `1` (`gf4_coords`,
  `gf4_pad_block_two_points`).
* Teeth of A2: equal points with different targets, a zero factor, and one point more than pad
  words (`pad_block_equal_points`, `pad_block_zero_factor`, `pad_block_too_many_points`, and
  `rat_*` on concrete points).
* Tooth of A1: with `κ 0 = 0` the read does not depend on `X` and `X_1` is not reached
  (`mlRead_does_not_reach_with_zero_kappa`).
* Tooth of A3: where the coordinate is `1` the factor is zero (`padFactor_eq_zero`) and the pads
  do not reach the fiber (`block_pads_do_not_reach`, `rat_block_pads_do_not_reach`).

## What stays a hypothesis

* That the pad factor is not zero at the opened points (`hP`). `Dsig.Crypto.CosetPads` proves it
  on the coset (`coset_padFactor_ne_zero`, from the additivity `subspacePoly_add`) and discharges
  it in `coset_pads_reach`.
* That the opening's fibers are `blockFib`: for the rows of the first stage, `β` is the basis of
  the folded domain and `X i` the image of fiber `i` under the fold's subspace polynomial.
  `CosetPads` proves the domain side: the composition `W'_t(c W_f) = c^(2^t) W_(f+t)`
  (`subspacePoly_foldedBasis`), the folded basis independent (`foldedBasis_independent`), the
  code's recursion landing on it (`codeBasis_eq_foldedBasis`) and H1 there
  (`code_step_pads_reach`). `Dsig.Crypto.OpeningShipped` proves the row side: the code's
  codeword at an opened fiber is a read of `blockFib` over the rows (`codeword_fiber`).
-/

namespace Dsig.Crypto.OpeningPads

set_option autoImplicit false

open Lean.Grind
open Dsig.Crypto.ZkSumcheckChar2 (psum psum_mul_left psum_congr pprod)
open Dsig.Crypto.PadsInterpolation (Poly interpolate basis InSpan inSpan_of_poly subspacePt
  subspacePoly novelBasis novelBasis_high_eq novelBasis_eq_basis poly_mono)
open Dsig.Crypto.OpeningMask (G4 add zero Additive Supp Off uniform PadsReachFibers)

section Read

variable {F : Type} [CommRing F]

/-- The multilinear extension of the `2^s` values `val 0, .., val (2^s - 1)` at the coordinates
`a 0, .., a (s - 1)`, the top variable first. -/
def mlRead : (s : Nat) → (a : Nat → F) → (val : Nat → F) → F
  | 0, _, val => val 0
  | s + 1, a, val => (1 - a s) * mlRead s a val + a s * mlRead s a (fun y => val (2 ^ s + y))

/-- It reads the first `2^s` values only. -/
theorem mlRead_congr (a : Nat → F) : ∀ (s : Nat) (val val' : Nat → F),
    (∀ y, y < 2 ^ s → val y = val' y) → mlRead s a val = mlRead s a val'
  | 0, _, _, h => h 0 (by decide)
  | s + 1, val, val', h => by
    simp only [mlRead]
    rw [mlRead_congr a s val val' (fun y hy => h y (by rw [Nat.pow_succ]; omega)),
      mlRead_congr a s (fun y => val (2 ^ s + y)) (fun y => val' (2 ^ s + y))
        (fun y hy => h (2 ^ s + y) (by rw [Nat.pow_succ]; omega))]

theorem mlRead_add (a : Nat → F) : ∀ (s : Nat) (val val' : Nat → F),
    mlRead s a (fun y => val y + val' y) = mlRead s a val + mlRead s a val'
  | 0, _, _ => rfl
  | s + 1, val, val' => by
    simp only [mlRead]
    rw [mlRead_add a s val val', mlRead_add a s (fun y => val (2 ^ s + y)) (fun y => val' (2 ^ s + y))]
    grind

theorem mlRead_zero (a : Nat → F) : ∀ s : Nat, mlRead s a (fun _ => 0) = 0
  | 0 => rfl
  | s + 1 => by simp only [mlRead, mlRead_zero a s]; grind

/-- One variable: the two values under `1 - a 0` and `a 0`. -/
theorem mlRead_one (a val : Nat → F) : mlRead 1 a val = (1 - a 0) * val 0 + a 0 * val 1 := rfl

/-- In characteristic 2 that is the block of two pads of `FiberPads.two_pads_explain`. -/
theorem mlRead_one_char_two (h2 : (2 : F) = 0) (a val : Nat → F) :
    mlRead 1 a val = (1 + a 0) * val 0 + a 0 * val 1 := by
  rw [mlRead_one]; grind

/-- The weight of a row's pad block of `2^s` words in a row of `2^(s + n)` words:
`prod_(s ≤ t < s + n) (1 - a t)`. -/
def padFactor (s : Nat) (a : Nat → F) : Nat → F
  | 0 => 1
  | n + 1 => (1 - a (s + n)) * padFactor s a n

/-- The coordinates `a (s + n - 1), .., a s`. -/
def highCoords (s : Nat) (a : Nat → F) : Nat → List F
  | 0 => []
  | n + 1 => a (s + n) :: highCoords s a n

/-- In characteristic 2 the factor is `FiberPads.padWeight` of the high coordinates. -/
theorem padFactor_eq_padWeight (h2 : (2 : F) = 0) (s : Nat) (a : Nat → F) :
    ∀ n : Nat, padFactor s a n = FiberPads.padWeight (highCoords s a n)
  | 0 => rfl
  | n + 1 => by
    simp only [padFactor, highCoords, FiberPads.padWeight, padFactor_eq_padWeight h2 s a n]; grind

/-- A row that is zero off its pad block reads as the factor times the read of the block. -/
theorem mlRead_pad_block (a : Nat → F) (s : Nat) (val : Nat → F) (h : ∀ y, 2 ^ s ≤ y → val y = 0) :
    ∀ n : Nat, mlRead (s + n) a val = padFactor s a n * mlRead s a val
  | 0 => by simp only [Nat.add_zero, padFactor]; grind
  | n + 1 => by
    rw [show s + (n + 1) = (s + n) + 1 from rfl]
    have hz : (fun y => val (2 ^ (s + n) + y)) = fun _ => 0 := by
      funext y
      have hle : 2 ^ s ≤ 2 ^ (s + n) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right s n)
      exact h _ (by omega)
    simp only [mlRead, padFactor]
    rw [hz, mlRead_zero, mlRead_pad_block a s val h n]; grind

/-- A sum over `m + n` terms as its first `m` and its last `n`. -/
theorem psum_append (f : Nat → F) (m : Nat) : ∀ n : Nat,
    psum (m + n) f = psum m f + psum n (fun c => f (m + c))
  | 0 => by simp only [Nat.add_zero, psum]; grind
  | n + 1 => by
    rw [show m + (n + 1) = (m + n) + 1 from rfl]
    simp only [psum, psum_append f m n]; grind

end Read

section Basis

variable {F : Type} [Field F]

/-- **A1, the change of basis.** With nonzero normalizations `κ t`, every combination of the first
`2^s` novel basis polynomials is the multilinear read of some `2^s` values at the coordinates
`κ t * W_t(X)`. -/
theorem mlRead_reaches_novel (β κ : Nat → F) (hκ : ∀ t, κ t ≠ 0) :
    ∀ (s : Nat) (p : Nat → F), ∃ val : Nat → F, ∀ X,
      mlRead s (fun t => κ t * subspacePoly β t X) val
        = psum (2 ^ s) (fun c => p c * novelBasis β c X)
  | 0, p => ⟨fun _ => p 0, fun X => by
      simp only [mlRead, Nat.pow_zero, psum, novelBasis, pprod]; grind⟩
  | s + 1, p => by
      obtain ⟨val1, h1⟩ := mlRead_reaches_novel β κ hκ s p
      obtain ⟨val2, h2⟩ := mlRead_reaches_novel β κ hκ s (fun c => (κ s)⁻¹ * p (2 ^ s + c))
      refine ⟨fun y => if y < 2 ^ s then val1 y else val1 (y - 2 ^ s) + val2 (y - 2 ^ s), fun X => ?_⟩
      have hinv := Field.mul_inv_cancel (hκ s)
      have hlo : mlRead s (fun t => κ t * subspacePoly β t X)
          (fun y => if y < 2 ^ s then val1 y else val1 (y - 2 ^ s) + val2 (y - 2 ^ s))
          = mlRead s (fun t => κ t * subspacePoly β t X) val1 :=
        mlRead_congr _ s _ _ (fun y hy => by simp only [hy, ↓reduceIte])
      have hhi : mlRead s (fun t => κ t * subspacePoly β t X)
          (fun y => if 2 ^ s + y < 2 ^ s then val1 (2 ^ s + y)
            else val1 (2 ^ s + y - 2 ^ s) + val2 (2 ^ s + y - 2 ^ s))
          = mlRead s (fun t => κ t * subspacePoly β t X) val1
            + mlRead s (fun t => κ t * subspacePoly β t X) val2 := by
        rw [← mlRead_add]
        apply mlRead_congr
        intro y _
        have hlt : ¬ 2 ^ s + y < 2 ^ s := by omega
        simp only [hlt, ↓reduceIte, Nat.add_sub_cancel_left]
      have hup : psum (2 ^ s) (fun c => p (2 ^ s + c) * novelBasis β (2 ^ s + c) X)
          = κ s * subspacePoly β s X
            * psum (2 ^ s) (fun c => (κ s)⁻¹ * p (2 ^ s + c) * novelBasis β c X) := by
        rw [← psum_mul_left]
        apply psum_congr
        intro c hc
        rw [novelBasis_high_eq β hc X]
        grind
      simp only [mlRead]
      rw [hlo, hhi, h1 X, h2 X, show 2 ^ (s + 1) = 2 ^ s + 2 ^ s by rw [Nat.pow_succ]; omega,
        psum_append, hup]
      grind

/-- **A2, the pad block interpolates.** At `q ≤ 2^s` distinct points with nonzero factors `P i`,
the `2^s` pad values reach any targets. -/
theorem pad_block_interpolates (β κ : Nat → F) (hκ : ∀ t, κ t ≠ 0) (s q : Nat) (hq : q ≤ 2 ^ s)
    (X P v : Nat → F) (hdist : ∀ i j, i < q → j < q → i ≠ j → X i ≠ X j)
    (hP : ∀ i, i < q → P i ≠ 0) :
    ∃ val : Nat → F, ∀ i, i < q →
      P i * mlRead s (fun t => κ t * subspacePoly β t (X i)) val = v i := by
  obtain ⟨g, hg, hgx⟩ := interpolate X (fun i => v i * (P i)⁻¹) q hdist
  obtain ⟨C, -, hlead, hC⟩ := novelBasis_eq_basis β
  obtain ⟨p, hp⟩ := inSpan_of_poly C hlead (poly_mono hq hg)
  obtain ⟨val, hval⟩ := mlRead_reaches_novel β κ hκ s p
  refine ⟨val, fun i hi => ?_⟩
  rw [hval (X i), psum_congr _ _ (fun c => p c * basis C c (X i)) (fun c _ => by rw [hC]),
    ← hp (X i), hgx i hi]
  have hinv := Field.mul_inv_cancel (hP i hi)
  calc P i * (v i * (P i)⁻¹) = v i * (P i * (P i)⁻¹) := by grind
    _ = v i := by rw [hinv]; grind

/-- **Tooth: equal points.** Two opened points that are equal, with equal factors, read the same
combination of the block: different targets are out of reach. -/
theorem pad_block_equal_points (β κ : Nat → F) (s q : Nat) (X P v : Nat → F) (i j : Nat)
    (hi : i < q) (hj : j < q) (hX : X i = X j) (hP : P i = P j) (hv : v i ≠ v j) :
    ¬ ∃ val : Nat → F, ∀ k, k < q →
      P k * mlRead s (fun t => κ t * subspacePoly β t (X k)) val = v k := by
  rintro ⟨val, h⟩
  have h1 := h i hi
  have h2 := h j hj
  rw [hX, hP] at h1
  exact hv (h1.symm.trans h2)

/-- **Tooth: a zero factor.** Where the factor is zero the target `1` is out of reach. -/
theorem pad_block_zero_factor (β κ : Nat → F) (s q : Nat) (X P v : Nat → F) (i : Nat) (hi : i < q)
    (hP : P i = 0) (hv : v i = 1) :
    ¬ ∃ val : Nat → F, ∀ k, k < q →
      P k * mlRead s (fun t => κ t * subspacePoly β t (X k)) val = v k := by
  rintro ⟨val, h⟩
  have h1 := h i hi
  rw [hP, hv] at h1
  apply Field.zero_ne_one (α := F)
  rw [← h1]; grind

/-- **Tooth: one point too many.** One pad word (`s = 0`) and two points: the targets `0` and `1`
are out of reach, wherever the points are. -/
theorem pad_block_too_many_points (β κ X : Nat → F) :
    ¬ ∃ val : Nat → F, ∀ i, i < 2 →
      (1 : F) * mlRead 0 (fun t => κ t * subspacePoly β t (X i)) val = if i = 0 then 0 else 1 := by
  rintro ⟨val, h⟩
  have h0 : (1 : F) * val 0 = 0 := h 0 (by decide)
  have h1 : (1 : F) * val 0 = 1 := h 1 (by decide)
  exact Field.zero_ne_one (h0.symm.trans h1)

/-- **Tooth of A1: a zero normalization.** With `κ 0 = 0` the read of two values does not depend
on `X`, and the novel basis polynomial `X_1(X) = X` is not reached. -/
theorem mlRead_does_not_reach_with_zero_kappa (β : Nat → F) :
    ¬ ∃ val : Nat → F, ∀ X : F, mlRead 1 (fun t => (0 : F) * subspacePoly β t X) val
      = psum (2 ^ 1) (fun c => (if c = 1 then 1 else 0) * novelBasis β c X) := by
  rintro ⟨val, h⟩
  have ht : Nat.testBit 1 0 = true := by decide
  have h21 : (2 : Nat) ^ 1 = 1 + 1 := by decide
  have h20 : (2 : Nat) ^ 0 = 0 + 1 := by decide
  have h0 := h 0
  have h1 := h 1
  simp only [mlRead_one, h21, psum, novelBasis, pprod, subspacePoly, h20, subspacePt, ht, ↓reduceIte,
    Nat.zero_ne_one] at h0 h1
  apply Field.zero_ne_one (α := F)
  grind

/-! ## H1 for a table of rows with a pad block each -/

/-- The pad block of every row: its first `2^s` words. -/
def blockPad {U : Type} (s : Nat) : U × Nat → Bool := fun i => decide (i.2 < 2 ^ s)

/-- The opened fibers of a table of rows `u : U` of `2^m` words: at each of the `q` opened points
`X i`, every row's multilinear read at the coordinates `κ t * W_t(X i)`. -/
def blockFib {U : Type} (β κ : Nat → F) (m q : Nat) (X : Nat → F) (x : U × Nat → F) : U × Nat → F :=
  fun k => if k.2 < q then mlRead m (fun t => κ t * subspacePoly β t (X k.2)) (fun y => x (k.1, y))
    else 0

theorem blockFib_additive {U : Type} (β κ : Nat → F) (m q : Nat) (X : Nat → F) :
    Additive (blockFib (U := U) β κ m q X) := by
  intro x y
  funext k
  by_cases hk : k.2 < q
  · simp only [blockFib, add, hk, ↓reduceIte]
    exact mlRead_add _ m _ _
  · simp only [blockFib, add, hk, ↓reduceIte]; grind

/-- **A3: H1 for `2^s` opened points.** Rows of `2^(s + n)` words with a pad block of `2^s` words
each, at most `2^s` distinct opened points, the pad factor not zero at any of them: the pads
reach the opened fibers. -/
theorem block_pads_reach {U : Type} (β κ : Nat → F) (hκ : ∀ t, κ t ≠ 0) (s n q : Nat)
    (hq : q ≤ 2 ^ s) (X : Nat → F) (hdist : ∀ i j, i < q → j < q → i ≠ j → X i ≠ X j)
    (hP : ∀ i, i < q → padFactor s (fun t => κ t * subspacePoly β t (X i)) n ≠ 0) :
    PadsReachFibers (blockPad s) (fun _ => false) (blockFib (U := U) β κ (s + n) q X) := by
  intro d _
  have hex : ∀ u : U, ∃ val : Nat → F, ∀ i, i < q →
      padFactor s (fun t => κ t * subspacePoly β t (X i)) n
        * mlRead s (fun t => κ t * subspacePoly β t (X i)) val
      = -(mlRead (s + n) (fun t => κ t * subspacePoly β t (X i)) (fun y => d (u, y))) :=
    fun u => pad_block_interpolates β κ hκ s q hq X _ _ hdist hP
  refine ⟨fun k => if k.2 < 2 ^ s then Classical.choose (hex k.1) k.2 else 0, ?_, ?_⟩
  · intro k hk
    have hlt : ¬ k.2 < 2 ^ s := by simpa [blockPad] using hk
    simp only [hlt, ↓reduceIte]
  · funext k
    by_cases hk : k.2 < q
    · have hspec := Classical.choose_spec (hex k.1) k.2 hk
      have hblock := mlRead_pad_block (fun t => κ t * subspacePoly β t (X k.2)) s
        (fun y => if y < 2 ^ s then Classical.choose (hex k.1) y else 0)
        (fun y hy => by
          have hlt : ¬ y < 2 ^ s := by omega
          simp only [hlt, ↓reduceIte]) n
      have hcongr := mlRead_congr (fun t => κ t * subspacePoly β t (X k.2)) s
        (fun y => if y < 2 ^ s then Classical.choose (hex k.1) y else 0) (Classical.choose (hex k.1))
        (fun y hy => by simp only [hy, ↓reduceIte])
      simp only [blockFib, add, zero, hk, ↓reduceIte]
      rw [mlRead_add, hblock, hcongr, hspec]
      grind
    · simp only [blockFib, zero, hk, ↓reduceIte]

/-- The tooth of the layout carries over: where a high coordinate is `1` the factor is zero
(`FiberPads.padWeight_eq_zero`). -/
theorem padFactor_eq_zero (h2 : (2 : F) = 0) (s : Nat) (a : Nat → F) (n : Nat)
    (h : (1 : F) ∈ highCoords s a n) : padFactor s a n = 0 := by
  rw [padFactor_eq_padWeight h2, FiberPads.padWeight_eq_zero h2 _ h]

/-- **Tooth of A3: a zero factor.** Rows of two words, one of them the pad, one opened point at
which the coordinate is `1`: the fiber reads the data word alone and the pads do not reach it. -/
theorem block_pads_do_not_reach {U : Type} (u : U) (β κ X : Nat → F)
    (h : κ 0 * subspacePoly β 0 (X 0) = 1) :
    ¬ PadsReachFibers (blockPad 0) (fun _ => false) (blockFib (U := U) β κ (0 + 1) 1 X) := by
  intro hreach
  have hd : Off (uniform (blockPad (U := U) 0) (fun _ => false))
      (fun k : U × Nat => if k.2 = 1 then (1 : F) else 0) := by
    intro k hk
    have hk0 : k.2 = 0 := by simpa [uniform, blockPad] using hk
    simp only [hk0, Nat.zero_ne_one, ↓reduceIte]
  obtain ⟨g, hg, hF⟩ := hreach _ hd
  have hg1 : g (u, 1) = 0 := hg (u, 1) (by simp [blockPad])
  have hk := congrFun hF (u, 0)
  simp only [blockFib, Nat.zero_add, Nat.lt_one_iff, ↓reduceIte, mlRead_one, h, add, zero, hg1] at hk
  apply Field.zero_ne_one (α := F)
  grind

end Basis

/-! ## Over `Rat`: a pad block of two words, two opened points, rows of four words -/

/-- `β_0 = 1`, `β_1 = 2`. -/
def ratBeta : Nat → Rat := fun b => if b = 0 then 1 else 2

/-- Two opened points. -/
def ratPts : Nat → Rat := fun i => if i = 0 then 2 else 3

theorem ratPts_distinct : ∀ i j, i < 2 → j < 2 → i ≠ j → ratPts i ≠ ratPts j := by
  intro i j hi hj hij
  have hi' : i = 0 ∨ i = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> first | exact absurd rfl hij | decide

/-- The instance for A2: two pad words reach any two values at the two points. -/
theorem rat_pad_block_two_points (v : Nat → Rat) :
    ∃ val : Nat → Rat, ∀ i, i < 2 →
      (1 : Rat) * mlRead 1 (fun t => (1 : Rat) * subspacePoly ratBeta t (ratPts i)) val = v i :=
  pad_block_interpolates ratBeta (fun _ => 1) (fun _ => by decide) 1 2 (by decide) ratPts (fun _ => 1) v
    ratPts_distinct (fun _ _ => by decide)

/-- The pad factor of rows of four words at the two points: `1 - X (X - 1)`, that is `-1` and
`-5`. -/
theorem rat_padFactor :
    padFactor 1 (fun t => (1 : Rat) * subspacePoly ratBeta t (ratPts 0)) 1 = -1 ∧
    padFactor 1 (fun t => (1 : Rat) * subspacePoly ratBeta t (ratPts 1)) 1 = -5 := by
  have ht : Nat.testBit 1 0 = true := by decide
  have h2 : (2 : Nat) ^ 1 = 1 + 1 := by decide
  constructor <;>
    simp only [padFactor, subspacePoly, h2, pprod, subspacePt, psum, ratBeta, ratPts, ht, ↓reduceIte,
      Nat.add_zero, Nat.one_ne_zero] <;> grind

/-- The instance for A3: rows of four words, two of them pads, two opened points. -/
theorem rat_block_pads_reach {U : Type} :
    PadsReachFibers (blockPad 1) (fun _ => false)
      (blockFib (U := U) ratBeta (fun _ => (1 : Rat)) (1 + 1) 2 ratPts) := by
  apply block_pads_reach ratBeta (fun _ => 1) (fun _ => by decide) 1 1 2 (by decide) ratPts
    ratPts_distinct
  intro i hi
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl | rfl
  · rw [rat_padFactor.1]; decide
  · rw [rat_padFactor.2]; decide

/-- The tooth for A3 over `Rat`: one opened point at `X = 1 = β_0`, where the coordinate is
`1`. -/
theorem rat_block_pads_do_not_reach :
    ¬ PadsReachFibers (blockPad 0) (fun _ => false)
      (blockFib (U := Unit) ratBeta (fun _ => (1 : Rat)) (0 + 1) 1 (fun _ => 1)) := by
  apply block_pads_do_not_reach ()
  have h20 : (2 : Nat) ^ 0 = 0 + 1 := by decide
  simp only [subspacePoly, h20, pprod, subspacePt, psum]
  grind

/-- The teeth over `Rat`: equal points, a zero factor, one point too many. -/
theorem rat_equal_points :
    ¬ ∃ val : Nat → Rat, ∀ k, k < 2 →
      (1 : Rat) * mlRead 1 (fun t => (1 : Rat) * subspacePoly ratBeta t ((fun _ => (2 : Rat)) k)) val
        = (fun k => if k = 0 then (0 : Rat) else 1) k :=
  pad_block_equal_points ratBeta (fun _ => 1) 1 2 (fun _ => 2) (fun _ => 1) _ 0 1 (by decide) (by decide)
    rfl rfl (by decide)

theorem rat_zero_factor :
    ¬ ∃ val : Nat → Rat, ∀ k, k < 2 →
      (fun k => if k = 0 then (0 : Rat) else 1) k
        * mlRead 1 (fun t => (1 : Rat) * subspacePoly ratBeta t (ratPts k)) val = (fun _ => (1 : Rat)) k :=
  pad_block_zero_factor ratBeta (fun _ => 1) 1 2 ratPts _ _ 0 (by decide) rfl rfl

theorem rat_too_many_points :
    ¬ ∃ val : Nat → Rat, ∀ i, i < 2 →
      (1 : Rat) * mlRead 0 (fun t => (1 : Rat) * subspacePoly ratBeta t (ratPts i)) val
        = if i = 0 then 0 else 1 :=
  pad_block_too_many_points ratBeta (fun _ => 1) ratPts

/-! ## Over `GF(4)`: the two points of a coset, a pad block of two words -/

/-- The inverse in `GF(4)`. -/
def g4inv : G4 → G4
  | .o => .o
  | .i => .i
  | .w => .w2
  | .w2 => .w

def g4zpow (a : G4) : Int → G4
  | Int.ofNat n => G4.pow a n
  | Int.negSucc n => g4inv (G4.pow a (n + 1))

instance instFieldG4 : Field G4 where
  inv := g4inv
  div := fun a b => a * g4inv b
  zpow := ⟨g4zpow⟩
  div_eq_mul_inv := fun _ _ => rfl
  zero_ne_one := by decide
  inv_zero := rfl
  mul_inv_cancel := by
    intro a ha
    cases a <;> first | rfl | exact absurd rfl ha
  zpow_zero := fun _ => rfl
  zpow_succ := fun _ _ => rfl
  zpow_neg := by
    intro a n
    cases n with
    | ofNat k =>
      cases k with
      | zero => rfl
      | succ k => rfl
    | negSucc k =>
      show G4.pow a (k + 1) = g4inv (g4inv (G4.pow a (k + 1)))
      cases G4.pow a (k + 1) <;> rfl

/-- `β_0 = 1`, `β_1 = w`. -/
def gf4Beta : Nat → G4 := fun b => if b = 0 then 1 else G4.w

/-- The coset `β_1 + span(β_0)`: the points `w` and `w + 1`. -/
def gf4Pts : Nat → G4 := fun i => if i = 0 then G4.w else G4.w2

/-- At them the coordinate `W_0(X) / W_0(β_0) = X` is neither `0` nor `1`. -/
theorem gf4_coords :
    subspacePoly gf4Beta 0 (gf4Pts 0) = G4.w ∧ subspacePoly gf4Beta 0 (gf4Pts 1) = G4.w2 := by
  decide

/-- The instance for A2 in characteristic 2: two pad words reach any two values at the two points
of the coset. -/
theorem gf4_pad_block_two_points (v : Nat → G4) :
    ∃ val : Nat → G4, ∀ i, i < 2 →
      (1 : G4) * mlRead 1 (fun t => (1 : G4) * subspacePoly gf4Beta t (gf4Pts i)) val = v i := by
  apply pad_block_interpolates gf4Beta (fun _ => 1) (fun _ => by decide) 1 2 (by decide) gf4Pts
    (fun _ => 1) v
  · intro i j hi hj hij
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> first | exact absurd rfl hij | decide
  · intro _ _; decide

#assert_std_axioms instFieldG4
#assert_std_axioms mlRead_congr
#assert_std_axioms mlRead_add
#assert_std_axioms mlRead_zero
#assert_std_axioms mlRead_one
#assert_std_axioms mlRead_one_char_two
#assert_std_axioms padFactor_eq_padWeight
#assert_std_axioms mlRead_pad_block
#assert_std_axioms psum_append
#assert_std_axioms mlRead_reaches_novel
#assert_std_axioms pad_block_interpolates
#assert_std_axioms pad_block_equal_points
#assert_std_axioms pad_block_zero_factor
#assert_std_axioms pad_block_too_many_points
#assert_std_axioms mlRead_does_not_reach_with_zero_kappa
#assert_std_axioms blockFib_additive
#assert_std_axioms block_pads_reach
#assert_std_axioms padFactor_eq_zero
#assert_std_axioms block_pads_do_not_reach
#assert_std_axioms ratPts_distinct
#assert_std_axioms rat_pad_block_two_points
#assert_std_axioms rat_padFactor
#assert_std_axioms rat_block_pads_reach
#assert_std_axioms rat_block_pads_do_not_reach
#assert_std_axioms rat_equal_points
#assert_std_axioms rat_zero_factor
#assert_std_axioms rat_too_many_points
#assert_std_axioms gf4_coords
#assert_std_axioms gf4_pad_block_two_points

end Dsig.Crypto.OpeningPads
