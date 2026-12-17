import Dsig.Crypto.CosetPads
import Dsig.Crypto.RowRank

/-!
# `Dsig.Crypto.OpeningShipped`

`OpeningMask.MaskedKer` for the uniform opening as `UniformPlan` (`pcs_uniform.rs`) lays out and
commits the table, from the two ranks the prover checks before it returns an opening.

## What is proved

* The encoding. `lchEval_mobius`: `commit` (`pcs.rs`: Möbius transform of the words, then the
  normalized novel basis `prod_i What_i(x)^(c_i)`) is, in characteristic 2, the multilinear read
  of the words at the normalized coordinates `What_i(x)`. `tableIndex`, `codeIndex` transcribe
  `UniformPlan::table_index`, `code_index` (`tableIndex_eq`, `codeIndex_eq`, `#guard`s).
  `codeword_rows`: the codeword of a table committed in code order is the read over the `2^f0`
  rows (coordinates `What_0 .. What_(f0-1)`) of each row's read (coordinates `What_f0 ..`).
  `codeword_fiber`, `codeFib_eq`: at the `2^f0` points of an opened stage-0 fiber the codeword is
  the read over the rows of `OpeningPads.blockFib` on the step-`f0` domain
  (`CosetPads.foldedBasis β f0 c`), so `codeFib_zero`: `blockFib` zero makes the code's opened
  fibers zero, and `maskedKer_of_fib_zero` carries `MaskedKer` from one to the other.
* The code's scale. `codePoint` transcribes `Subspaces::point(step, idx)`; `codePoint_eq`: it is
  `affinePt (b / b_0) d idx`; `codePoint_coords`: its normalized coordinates are those of
  `affinePt b d idx`.
* H2 beyond the six-word model. `mlRead_poly`: a row read is a polynomial of degree below `2^rb`
  in the point; `poly_factor`, `poly_vanish`: the factor theorem at `q` distinct points;
  `mlRead_reaches_poly`: every polynomial of degree below `2^rb` is a row read. `stage` is the
  polynomial after the first stage `sum_u (c_u0 + c_u1 w) f_u(w)` limb by limb, `pencil` the
  uniform rows' weights, `uniTable` the rows `V e_v` (`UniformPlan::family`'s `V w^i`).
  `stage_rowsReach`: H2 from `Reaches (pencil c0) (pencil c1) N0` and `N0 + q ≤ 2^rb`, with
  `hfac` and `hstage` of `OpeningMask.rowsReach_of_reaches` proved.
* Coefficients from values. `coeffs_zero_of_roots`: a polynomial of `n` coefficients vanishing
  at `n` distinct points has zero coefficients; `basis_coeffs_zero_of_roots` the same in a
  triangular basis; `gf64_novel_coeffs_unique`: over `GF(2^64)` the coefficients in the novel
  basis (up to `2^64` of them) are a function of the polynomial's values. So `stage`, observed as
  the function `w ↦ S(w)`, determines the coefficients `first_stage` sends.
* Assembled. `coset_maskedKer`: `MaskedKer` on a coset from H1 (`CosetPads.coset_pads_reach`),
  `Reaches` at `N0` and `KernelReachesEarlyKer`. `code_maskedKer`: the same for the code's opened
  fibers `codeFib`. `gf64_shipped_maskedKer`: over `GF(2^64)` on the coset `X^D + span(X^i)` with
  the step-`f0` domain the code reaches (`codeBasis`, in the code's scale), `N0 = 1`;
  `gf64_shipped_points`: its opened points are `Subspaces::point(f0, idx)`. Its first rank
  hypothesis is the pivot count the prover computes (`RowRank`). `leastBound 16 = 1`,
  `padBits`, and the shapes of `UniformPlan::for_slab_128` (`planShapeOk`) are `#guard`s.

## Tooth

* `poly_vanish_repeated_fails`: at a repeated point the factor theorem fails.

## What stays a hypothesis

* The second rank: `KernelReachesEarlyKer` is the rank `UniformPlan::general_position` checks.
  The first is not a hypothesis: `gf64_shipped_maskedKer` takes the pivot count of
  `FlatMatrix::eliminate` on `pencil_flat(weights, 1)` (`RowRank.eliminate`, `RowRank.pencilMat`)
  and `RowRank.reaches_of_rank` gives `Reaches (pencil c0) (pencil c1) 1` from it.
* The weights `c_u0, c_u1` are parameters: that they are the stage's weights of the unit rows
  (`first_stage` on a unit row, `FiberPads.affine_fold_weights`) is not restated.
* The converse of `codeFib_zero` (the fiber map over the rows is injective) is not needed for
  `MaskedKer` and is not proved.
-/

namespace Dsig.Crypto.OpeningShipped

set_option autoImplicit false

open Lean.Grind
open Dsig.Crypto.ZkSumcheckChar2 (psum psum_congr psum_mul_left psum_add psum_sub pprod pprod_congr)
open Dsig.Crypto.PadsInterpolation (Poly poly_zero poly_mono poly_add poly_smul poly_mul_linear
  poly_mul_poly poly_mul_pow_X MonicDeg subspacePt subspacePoly affinePt affinePt_ne_of_ne
  pprod_ne_zero pprod_eq_zero mul_ne_zero' psum_zero' subspacePoly_monicDeg subspacePt_two_pow_add
  novelBasis_eq_basis inSpan_of_poly basis)
open Dsig.Crypto.CosetZkBaseFold (psum_split char2_neg_eq char2_add_self mobius lchEval
  normSubspacePoly normNovelBasis mobius_succ_low mobius_succ_high normNovelBasis_eq_pprod
  subspacePoly_zero_eq)
open Dsig.Crypto.OpeningPads (mlRead mlRead_add mlRead_zero mlRead_congr mlRead_reaches_novel
  blockPad blockFib blockFib_additive)
open Dsig.Crypto.OpeningMask (add zero Additive Supp Off uniform PadsReachFibers RowsReachStage
  KernelReachesEarlyKer MaskedKer VanishesOn Reaches conv rowsReach_of_reaches_le maskedKer_of_three)
open Dsig.Crypto.CosetPads (Independent normKappa coset_pads_reach mlRead_congr_coords
  basis_norm_ne_zero foldedBasis folded_affinePt normCoord_folded subspacePt_shift subspacePt_scale
  foldedBasis_independent)

/-! ## The encoding -/

section Encoding

variable {F : Type} [Field F]

theorem mlRead_lin (a : Nat → F) : ∀ (s : Nat) (c d : F) (v v' : Nat → F),
    mlRead s a (fun y => c * v y + d * v' y) = c * mlRead s a v + d * mlRead s a v'
  | 0, _, _, _, _ => rfl
  | s + 1, c, d, v, v' => by
    simp only [mlRead]
    rw [mlRead_lin a s c d v v', mlRead_lin a s c d (fun y => v (2 ^ s + y)) (fun y => v' (2 ^ s + y))]
    grind

/-- Reading the high `m` variables last: `2^(f + m)` values as `2^m` reads of `2^f` values. -/
theorem mlRead_split (a : Nat → F) (f : Nat) : ∀ (m : Nat) (val : Nat → F),
    mlRead (f + m) a val
      = mlRead m (fun t => a (f + t)) (fun y => mlRead f a (fun u => val (y * 2 ^ f + u)))
  | 0, val => by
    simp only [Nat.add_zero, mlRead, Nat.zero_mul, Nat.zero_add]
  | m + 1, val => by
    rw [show f + (m + 1) = (f + m) + 1 from rfl]
    simp only [mlRead]
    rw [mlRead_split a f m val, mlRead_split a f m (fun y => val (2 ^ (f + m) + y))]
    have hidx : ∀ y u, (2 ^ m + y) * 2 ^ f + u = 2 ^ (f + m) + (y * 2 ^ f + u) := by
      intro y u
      rw [Nat.add_mul, Nat.pow_add, Nat.mul_comm (2 ^ f) (2 ^ m)]
      omega
    simp only [hidx]

/-- The two reads commute. -/
theorem mlRead_comm (a b : Nat → F) (m : Nat) : ∀ (f : Nat) (g : Nat → Nat → F),
    mlRead m b (fun y => mlRead f a (fun u => g y u)) = mlRead f a (fun u => mlRead m b (fun y => g y u))
  | 0, _ => rfl
  | f + 1, g => by
    simp only [mlRead]
    rw [mlRead_lin b m, mlRead_comm a b m f g, mlRead_comm a b m f (fun y u => g y (2 ^ f + u))]

theorem normNovelBasis_high (β : Nat → F) {m S : Nat} (hS : S < 2 ^ m) (X : F) :
    normNovelBasis β (2 ^ m + S) X = normSubspacePoly β m X * normNovelBasis β S X := by
  have hlt : 2 ^ m + S < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
  rw [normNovelBasis_eq_pprod β hlt X, normNovelBasis_eq_pprod β hS X]
  simp only [pprod]
  have htop : (2 ^ m + S).testBit m = true := by
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hS]; rfl
  have hlow : pprod m (fun b => if (2 ^ m + S).testBit b then normSubspacePoly β b X else 1) =
      pprod m (fun b => if S.testBit b then normSubspacePoly β b X else 1) :=
    pprod_congr m _ _ fun b hb => by rw [Nat.testBit_two_pow_add_gt hb]
  rw [htop, hlow]
  simp only [↓reduceIte]
  grind

/-- **The code's encoding is the multilinear read.** `commit` (`pcs.rs`) takes the Möbius
transform of the words (`mobius_gf64`) as the coefficients of the normalized novel basis
`prod_i What_i(x)^(c_i)` and evaluates (`lchEval`). In characteristic 2 that is the multilinear
read of the words at the normalized coordinates `What_i(x)`. -/
theorem lchEval_mobius (h2 : (2 : F) = 0) (β : Nat → F) :
    ∀ (m : Nat) (P : Nat → F) (x : F),
      lchEval β m (mobius m P) x = mlRead m (fun i => normSubspacePoly β i x) P
  | 0, P, x => by
    simp [lchEval, mobius, psum, normNovelBasis, pprod, mlRead]
    grind
  | m + 1, P, x => by
    have ih := lchEval_mobius h2 β m
    unfold lchEval at ih ⊢
    rw [Nat.pow_succ, Nat.mul_two, psum_split]
    have hlo : psum (2 ^ m) (fun S => mobius (m + 1) P S * normNovelBasis β S x)
        = psum (2 ^ m) (fun S => mobius m P S * normNovelBasis β S x) :=
      psum_congr _ _ _ fun S hS => by rw [mobius_succ_low P hS]
    have hhi : psum (2 ^ m) (fun S => mobius (m + 1) P (2 ^ m + S) * normNovelBasis β (2 ^ m + S) x)
        = normSubspacePoly β m x * (psum (2 ^ m) (fun S => mobius m P S * normNovelBasis β S x)
          + psum (2 ^ m) (fun S => mobius m (fun y => P (2 ^ m + y)) S * normNovelBasis β S x)) := by
      rw [← psum_add, ← psum_mul_left]
      exact psum_congr _ _ _ fun S hS => by
        rw [mobius_succ_high P hS, normNovelBasis_high β hS]; grind
    rw [hlo, hhi, ih P x, ih (fun y => P (2 ^ m + y)) x]
    simp only [mlRead]
    have hn := char2_neg_eq h2 (normSubspacePoly β m x * mlRead m (fun i => normSubspacePoly β i x) P)
    grind

/-! ### The layout of `UniformPlan` -/

/-- `UniformPlan::table_index`: the word committed at `c` is the table's word of row `c mod 2^f0`,
column `c >> f0`. -/
def tableIndex (f0 rb c : Nat) : Nat := ((c &&& (2 ^ f0 - 1)) <<< rb) ||| (c >>> f0)

/-- `UniformPlan::code_index`: the row moves to the low `f0` bits. -/
def codeIndex (f0 rb t : Nat) : Nat := ((t &&& (2 ^ rb - 1)) <<< f0) ||| (t >>> rb)

theorem tableIndex_eq {f0 rb y u : Nat} (hy : y < 2 ^ rb) (hu : u < 2 ^ f0) :
    tableIndex f0 rb (y * 2 ^ f0 + u) = u * 2 ^ rb + y := by
  unfold tableIndex
  have hmod : (y * 2 ^ f0 + u) % 2 ^ f0 = u := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
  have hdiv : (y * 2 ^ f0 + u) / 2 ^ f0 = y := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos f0), Nat.div_eq_of_lt hu, Nat.add_zero]
  rw [Nat.and_two_pow_sub_one_eq_mod, hmod, Nat.shiftRight_eq_div_pow, hdiv,
    ← Nat.shiftLeft_add_eq_or_of_lt hy, Nat.shiftLeft_eq]

theorem codeIndex_eq {f0 rb y u : Nat} (hy : y < 2 ^ rb) (hu : u < 2 ^ f0) :
    codeIndex f0 rb (u * 2 ^ rb + y) = y * 2 ^ f0 + u := by
  unfold codeIndex
  have hmod : (u * 2 ^ rb + y) % 2 ^ rb = y := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  have hdiv : (u * 2 ^ rb + y) / 2 ^ rb = u := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos rb), Nat.div_eq_of_lt hy, Nat.add_zero]
  rw [Nat.and_two_pow_sub_one_eq_mod, hmod, Nat.shiftRight_eq_div_pow, hdiv,
    ← Nat.shiftLeft_add_eq_or_of_lt hu, Nat.shiftLeft_eq]

#guard tableIndex 5 7 (codeIndex 5 7 1234) == 1234
#guard codeIndex 5 7 (tableIndex 5 7 4000) == 4000
#guard tableIndex 5 7 ((3 <<< 5) ||| 17) == (17 <<< 7) ||| 3

/-- The table of `2^f0` rows of `2^rb` words as a function of `(row, word)`. -/
def rowsOf (rb : Nat) (T : Nat → F) : Nat × Nat → F := fun k => T (k.1 * 2 ^ rb + k.2)

/-- The codeword `UniformPlan::commit` commits, at a point `x` of the domain: `commit` of the
words in code order (`code_order[code_index(t)] = table[t]`, so word `c` is the table's word
`table_index(c)`), as `lchEval` of their Möbius transform. -/
def codeword (β : Nat → F) (f0 rb : Nat) (T : Nat → F) (x : F) : F :=
  lchEval β (f0 + rb) (mobius (f0 + rb) (fun c => T (tableIndex f0 rb c))) x

/-- **The codeword is a read of the rows.** At any point `x`, the codeword is the read over the
`2^f0` rows, at the coordinates `What_0(x), .., What_(f0-1)(x)`, of each row's read at the
coordinates `What_f0(x), .., What_(f0+rb-1)(x)`. -/
theorem codeword_rows (h2 : (2 : F) = 0) (β : Nat → F) (f0 rb : Nat) (T : Nat → F) (x : F) :
    codeword β f0 rb T x
      = mlRead f0 (fun i => normSubspacePoly β i x)
          (fun u => mlRead rb (fun t => normSubspacePoly β (f0 + t) x) (fun y => rowsOf rb T (u, y))) := by
  unfold codeword
  rw [lchEval_mobius h2, mlRead_split _ f0 rb, ← mlRead_comm]
  apply mlRead_congr
  intro u hu
  apply mlRead_congr
  intro y hy
  simp only [rowsOf]
  rw [tableIndex_eq hy hu]

/-- The normalized coordinate is the code's normalization times the subspace polynomial. -/
theorem normSubspacePoly_eq (β : Nat → F) (t : Nat) (x : F) :
    normSubspacePoly β t x = normKappa β t * subspacePoly β t x := by
  unfold normSubspacePoly normKappa; grind

/-- **The opened fibers are the rows' reads at the folded point.** At a point `idx 2^f0 + j` of the
coset (`j < 2^f0`, a point of the stage-0 fiber of `idx`), the codeword is the read over the rows
of `blockFib`'s value of each row: the row read at the folded point `idx` of the step-`f0` domain
`foldedBasis β f0 c` (any `c ≠ 0`), with that domain's normalized coordinates. -/
theorem codeword_fiber (h2 : (2 : F) = 0) (β : Nat → F) {D f0 : Nat} (hf : f0 ≤ D) {c : F}
    (hc : c ≠ 0) (rb q : Nat) (idx : Nat → Nat) (T : Nat → F) {i j : Nat} (hi : i < q)
    (hj : j < 2 ^ f0) :
    codeword β f0 rb T (affinePt β D (idx i * 2 ^ f0 + j))
      = mlRead f0 (fun t => normSubspacePoly β t (affinePt β D (idx i * 2 ^ f0 + j)))
          (fun u => blockFib (U := Nat) (foldedBasis β f0 c) (normKappa (foldedBasis β f0 c)) rb q
            (fun i => affinePt (foldedBasis β f0 c) (D - f0) (idx i)) (rowsOf rb T) (u, i)) := by
  rw [codeword_rows h2]
  congr 1
  funext u
  simp only [blockFib, hi, ↓reduceIte]
  apply mlRead_congr_coords
  intro t _
  rw [folded_affinePt h2 β c hf hj, normCoord_folded h2 β f0 hc, normSubspacePoly_eq]

/-! ### The code's coordinates: `Subspaces::point` -/

/-- `Subspaces::point(step, idx)` on a step whose basis is `b`, offset carried as `b d`:
`(idx & 1) + offsets[step] + sum of tw[i] over the set bits of idx >> 1`, with
`tw[i] = b_(i+1) / b_0` and `offsets[step] = b_d / b_0`. -/
def codePoint (b : Nat → F) (d idx : Nat) : F :=
  (if idx % 2 = 1 then 1 else 0) + (b d * (b 0)⁻¹ + subspacePt (fun i => b (i + 1) * (b 0)⁻¹) (idx / 2))

/-- The basis in the code's scale: `b / b_0` (`tw` with `1` in front). -/
def twiddleBasis (b : Nat → F) (t : Nat) : F := (b 0)⁻¹ * b t

/-- **`point(step, idx)` is `affinePt / b_0`.** -/
theorem codePoint_eq (b : Nat → F) (hb : b 0 ≠ 0) {d idx : Nat} (hidx : idx < 2 ^ d) :
    codePoint b d idx = affinePt (twiddleBasis b) d idx := by
  unfold affinePt
  rw [subspacePt_two_pow_add _ hidx]
  have hsplit := subspacePt_shift (twiddleBasis b) 1 (idx / 2) (idx % 2) (Nat.mod_lt _ (by decide))
  rw [show idx / 2 * 2 ^ 1 + idx % 2 = idx by omega] at hsplit
  rw [hsplit]
  have hinv := Field.mul_inv_cancel hb
  have hlow : subspacePt (twiddleBasis b) (idx % 2) = if idx % 2 = 1 then 1 else 0 := by
    have h2 : idx % 2 = 0 ∨ idx % 2 = 1 := by omega
    rcases h2 with h | h
    · rw [h]; rfl
    · rw [h, Dsig.Crypto.CosetZkBaseFold.subspacePt_one]
      simp only [twiddleBasis, ↓reduceIte]; grind
  have hhigh : subspacePt (fun t => twiddleBasis b (1 + t)) (idx / 2)
      = subspacePt (fun i => b (i + 1) * (b 0)⁻¹) (idx / 2) := by
    congr 1; funext i; simp only [twiddleBasis]; rw [Nat.add_comm 1 i]; grind
  rw [hlow, hhigh]
  unfold codePoint twiddleBasis
  grind

theorem twiddleBasis_eq_foldedBasis (b : Nat → F) : twiddleBasis b = foldedBasis b 0 (b 0)⁻¹ := by
  funext t
  simp only [twiddleBasis, foldedBasis, subspacePoly_zero_eq, Nat.zero_add]

/-- **The code's scale has the same normalized coordinates.** The normalized coordinates of
`point(step, idx)` in the basis `b / b_0` are those of `affinePt b d idx` in `b`. -/
theorem codePoint_coords (h2 : (2 : F) = 0) (b : Nat → F) (hb : b 0 ≠ 0) {d idx : Nat}
    (hidx : idx < 2 ^ d) (t : Nat) :
    normKappa (twiddleBasis b) t * subspacePoly (twiddleBasis b) t (codePoint b d idx)
      = normKappa b t * subspacePoly b t (affinePt b d idx) := by
  have hi : (b 0)⁻¹ ≠ 0 := by
    intro h0
    have := Field.mul_inv_cancel hb
    rw [h0] at this
    exact Field.zero_ne_one (α := F) (by grind)
  have hpt : codePoint b d idx = (b 0)⁻¹ * subspacePoly b 0 (affinePt b d idx) := by
    rw [codePoint_eq b hb hidx, subspacePoly_zero_eq]
    unfold affinePt
    rw [← subspacePt_scale]
    rfl
  rw [hpt, twiddleBasis_eq_foldedBasis, normCoord_folded h2 b 0 hi t, Nat.zero_add]

/-! ### The opened fibers of the code -/

/-- A table of `(row, word)` as the flat table of `UniformPlan` (`row << rb | word`). -/
def flat (rb : Nat) (x : Nat × Nat → F) (t : Nat) : F := x (t / 2 ^ rb, t % 2 ^ rb)

/-- The code's opened stage-0 fibers: at opened fiber `i < q` (folded index `idx i`), the
codeword at its `2^f0` points `idx i 2^f0 + j`. -/
def codeFib (β : Nat → F) (f0 rb q D : Nat) (idx : Nat → Nat) (x : Nat × Nat → F) :
    Nat × Nat → F :=
  fun k => if k.1 < q ∧ k.2 < 2 ^ f0 then codeword β f0 rb (flat rb x) (affinePt β D (idx k.1 * 2 ^ f0 + k.2))
    else 0

omit [Field F] in
theorem rowsOf_flat (rb : Nat) (x : Nat × Nat → F) {u y : Nat} (hy : y < 2 ^ rb) :
    rowsOf rb (flat rb x) (u, y) = x (u, y) := by
  simp only [rowsOf, flat]
  have hmod : (u * 2 ^ rb + y) % 2 ^ rb = y := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  have hdiv : (u * 2 ^ rb + y) / 2 ^ rb = u := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos rb), Nat.div_eq_of_lt hy, Nat.add_zero]
  rw [hmod, hdiv]

theorem blockFib_rowsOf_flat (β κ : Nat → F) (rb q : Nat) (X : Nat → F) (x : Nat × Nat → F) :
    blockFib (U := Nat) β κ rb q X (rowsOf rb (flat rb x)) = blockFib (U := Nat) β κ rb q X x := by
  funext k
  simp only [blockFib]
  by_cases hk : k.2 < q
  · simp only [hk, ↓reduceIte]
    exact mlRead_congr _ rb _ _ fun y hy => rowsOf_flat rb x hy
  · simp only [hk, ↓reduceIte]

/-- **The code's fibers are a function of `blockFib`.** At opened fiber `i` and fiber point `j`,
the codeword is the read over the rows of `blockFib` of the table on the step-`f0` domain. -/
theorem codeFib_eq (h2 : (2 : F) = 0) (β : Nat → F) {D f0 : Nat} (hf : f0 ≤ D) {c : F} (hc : c ≠ 0)
    (rb q : Nat) (idx : Nat → Nat) (x : Nat × Nat → F) {i j : Nat} (hi : i < q) (hj : j < 2 ^ f0) :
    codeFib β f0 rb q D idx x (i, j)
      = mlRead f0 (fun t => normSubspacePoly β t (affinePt β D (idx i * 2 ^ f0 + j)))
          (fun u => blockFib (U := Nat) (foldedBasis β f0 c) (normKappa (foldedBasis β f0 c)) rb q
            (fun i => affinePt (foldedBasis β f0 c) (D - f0) (idx i)) x (u, i)) := by
  simp only [codeFib, hi, hj, and_self, ↓reduceIte]
  rw [codeword_fiber h2 β hf hc rb q idx (flat rb x) hi hj, blockFib_rowsOf_flat]

theorem codeFib_zero (h2 : (2 : F) = 0) (β : Nat → F) {D f0 : Nat} (hf : f0 ≤ D) {c : F} (hc : c ≠ 0)
    (rb q : Nat) (idx : Nat → Nat) (x : Nat × Nat → F)
    (hx : blockFib (U := Nat) (foldedBasis β f0 c) (normKappa (foldedBasis β f0 c)) rb q
      (fun i => affinePt (foldedBasis β f0 c) (D - f0) (idx i)) x = zero) :
    codeFib β f0 rb q D idx x = zero := by
  funext k
  by_cases hk : k.1 < q ∧ k.2 < 2 ^ f0
  · rw [show k = (k.1, k.2) from rfl, codeFib_eq h2 β hf hc rb q idx x hk.1 hk.2, hx]
    exact mlRead_zero _ f0
  · simp only [codeFib, hk, ↓reduceIte, zero]

theorem codeFib_additive (h2 : (2 : F) = 0) (β : Nat → F) {D f0 : Nat} (hf : f0 ≤ D) {c : F}
    (hc : c ≠ 0) (rb q : Nat) (idx : Nat → Nat) : Additive (codeFib β f0 rb q D idx) := by
  intro x y
  funext k
  by_cases hk : k.1 < q ∧ k.2 < 2 ^ f0
  · simp only [add]
    rw [show k = (k.1, k.2) from rfl, codeFib_eq h2 β hf hc rb q idx _ hk.1 hk.2,
      codeFib_eq h2 β hf hc rb q idx x hk.1 hk.2, codeFib_eq h2 β hf hc rb q idx y hk.1 hk.2,
      blockFib_additive]
    exact mlRead_add _ f0 _ _
  · simp only [codeFib, add, hk, ↓reduceIte]; grind

/-- What the view of `blockFib` hides, the view of the code's fibers hides. -/
theorem maskedKer_of_fib_zero {Idx KF KF' KS KL KW : Type} {unif : Idx → Bool}
    {Fib : (Idx → F) → KF → F} {Fib' : (Idx → F) → KF' → F} {S : (Idx → F) → KS → F}
    {LR : (Idx → F) → KL → F} {W : (Idx → F) → KW → F} (hF : ∀ x, Fib x = zero → Fib' x = zero)
    (hm : MaskedKer unif Fib S LR W) : MaskedKer unif Fib' S LR W := by
  intro d hd hW
  obtain ⟨u, hu, h1, h2, h3⟩ := hm d hd hW
  exact ⟨u, hu, hF _ h1, h2, h3⟩

end Encoding

/-! ## Polynomials in one variable -/

section Polys

variable {F : Type} [Field F]

theorem poly_congr {d : Nat} {f g : F → F} (h : ∀ X, f X = g X) (hf : Poly d f) : Poly d g := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun X => by rw [← h X, ha X]⟩

theorem poly_const {d : Nat} (hd : 0 < d) (c : F) : Poly d (fun _ => c) :=
  poly_mono hd ⟨fun _ => c, fun X => by simp only [psum]; have := Semiring.pow_zero X; grind⟩

theorem poly_sub {d : Nat} {f g : F → F} (hf : Poly d f) (hg : Poly d g) :
    Poly d (fun X => f X - g X) :=
  poly_congr (fun X => by grind) (poly_add hf (poly_smul (-1) hg))

theorem poly_monic_mul {d e : Nat} {w h : F → F} (hw : MonicDeg d w) (hh : Poly e h) :
    Poly (d + e) (fun X => w X * h X) := by
  obtain ⟨g, hg, hgw⟩ := hw
  have h1 := poly_mul_poly hg hh
  have h2 := poly_mul_pow_X d hh
  rw [Nat.add_comm e d] at h2
  exact poly_congr (fun X => by rw [hgw X]; grind) (poly_add h1 h2)

theorem poly_psum {d : Nat} (g : Nat → F → F) :
    ∀ n, (∀ i, i < n → Poly d (g i)) → Poly d (fun X => psum n (fun i => g i X))
  | 0, _ => poly_congr (fun _ => rfl) (poly_zero d)
  | n + 1, h => poly_add (poly_psum g n fun i hi => h i (by omega)) (h n (by omega))

/-- **A row read is a polynomial of degree below `2^m`** in the point. -/
theorem mlRead_poly (β κ : Nat → F) :
    ∀ (m : Nat) (val : Nat → F), Poly (2 ^ m) (fun X => mlRead m (fun t => κ t * subspacePoly β t X) val)
  | 0, val => poly_const (by decide) (val 0)
  | m + 1, val => by
    have hL := mlRead_poly β κ m val
    have hH := mlRead_poly β κ m (fun y => val (2 ^ m + y))
    have hle : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hprod := poly_smul (κ m) (poly_monic_mul (subspacePoly_monicDeg β m) (poly_sub hH hL))
    rw [show 2 ^ m + 2 ^ m = 2 ^ (m + 1) by rw [Nat.pow_succ]; omega] at hprod
    refine poly_congr (fun X => ?_) (poly_add (poly_mono hle hL) hprod)
    simp only [mlRead]
    grind

/-- `X^t - c^t = (X - c) geo c X t`. -/
def geo (c X : F) : Nat → F
  | 0 => 0
  | t + 1 => X * geo c X t + c ^ t

theorem geo_mul (c X : F) : ∀ t, (X - c) * geo c X t = X ^ t - c ^ t
  | 0 => by
    simp only [geo]
    have h1 := Semiring.pow_zero X
    have h2 := Semiring.pow_zero c
    grind
  | t + 1 => by
    simp only [geo]
    have ih := geo_mul c X t
    have h1 := Semiring.pow_succ X t
    have h2 := Semiring.pow_succ c t
    grind

theorem geo_poly (c : F) : ∀ t, Poly t (fun X => geo c X t)
  | 0 => poly_congr (fun _ => rfl) (poly_zero 0)
  | t + 1 => poly_congr (fun X => by simp only [geo]; grind)
      (poly_add (poly_mul_linear 0 (geo_poly c t)) (poly_const (by omega) (c ^ t)))

/-- **The factor theorem.** A polynomial of degree below `n + 1` with a root `c` is `X - c` times
one of degree below `n`. -/
theorem poly_factor (c : F) {n : Nat} {f : F → F} (hf : Poly (n + 1) f) (hc : f c = 0) :
    ∃ g, Poly n g ∧ ∀ X, f X = (X - c) * g X := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun X => psum (n + 1) (fun t => a t * geo c X t),
    poly_psum _ (n + 1) fun t ht => poly_smul (a t) (poly_mono (by omega) (geo_poly c t)), fun X => ?_⟩
  calc f X = f X - f c := by rw [hc]; grind
    _ = psum (n + 1) (fun t => a t * X ^ t - a t * c ^ t) := by rw [ha X, ha c, psum_sub]
    _ = psum (n + 1) (fun t => (X - c) * (a t * geo c X t)) :=
        psum_congr _ _ _ fun t _ => by have := geo_mul c X t; grind
    _ = (X - c) * psum (n + 1) (fun t => a t * geo c X t) := psum_mul_left _ _ _

theorem eq_zero_of_mul_eq_zero {a b : F} (h : a * b = 0) (ha : a ≠ 0) : b = 0 := by
  have hinv := Field.mul_inv_cancel ha
  calc b = (a * a⁻¹) * b := by rw [hinv]; grind
    _ = a⁻¹ * (a * b) := by grind
    _ = 0 := by rw [h]; grind

/-- `V(X) = prod_(i < q) (X - x_i)`. -/
def vanishPoly (q : Nat) (x : Nat → F) (X : F) : F := pprod q (fun i => X - x i)

theorem vanishPoly_root (q : Nat) (x : Nat → F) {i : Nat} (hi : i < q) : vanishPoly q x (x i) = 0 :=
  pprod_eq_zero _ i (by grind) q hi

/-- **Roots at `q` distinct points.** A polynomial of degree below `n` vanishing at `q` distinct
points is `V` times one of degree below `n - q`. -/
theorem poly_vanish (x : Nat → F) :
    ∀ (q : Nat) {n : Nat} {f : F → F}, Poly n f → (∀ i, i < q → f (x i) = 0) →
      (∀ i j, i < q → j < q → i ≠ j → x i ≠ x j) →
      ∃ g, Poly (n - q) g ∧ ∀ X, f X = vanishPoly q x X * g X
  | 0, n, f, hf, _, _ => ⟨f, hf, fun X => by simp only [vanishPoly, pprod]; grind⟩
  | q + 1, n, f, hf, hroot, hdist => by
    obtain ⟨g, hg, hfg⟩ := poly_vanish x q hf (fun i hi => hroot i (by omega))
      (fun i j hi hj => hdist i j (by omega) (by omega))
    have hVq : vanishPoly q x (x q) ≠ 0 :=
      pprod_ne_zero _ q fun i hi h0 => hdist q i (by omega) (by omega) (by omega) (by grind)
    have hgq : g (x q) = 0 := by
      have := hroot q (by omega)
      rw [hfg] at this
      exact eq_zero_of_mul_eq_zero this hVq
    rcases hnq : n - q with _ | k
    · rw [hnq] at hg
      obtain ⟨a, ha⟩ := hg
      refine ⟨fun _ => 0, poly_zero _, fun X => ?_⟩
      rw [hfg X, ha X]
      simp only [psum]
      grind
    · rw [hnq] at hg
      obtain ⟨g', hg', hgg'⟩ := poly_factor (x q) hg hgq
      refine ⟨g', by rw [show n - (q + 1) = k by omega]; exact hg', fun X => ?_⟩
      rw [hfg X, hgg' X]
      simp only [vanishPoly, pprod]
      grind

/-- **Every polynomial of degree below `2^m` is a row read**, at coordinates with nonzero
normalizations (`OpeningPads.mlRead_reaches_novel` through the novel basis). -/
theorem mlRead_reaches_poly (β κ : Nat → F) (m : Nat) (hκ : ∀ t, t < m → κ t ≠ 0) {p : F → F}
    (hp : Poly (2 ^ m) p) : ∃ val : Nat → F, ∀ X, mlRead m (fun t => κ t * subspacePoly β t X) val = p X := by
  let κ' : Nat → F := fun t => if t < m then κ t else 1
  have hκ' : ∀ t, κ' t ≠ 0 := by
    intro t
    by_cases ht : t < m
    · simp only [κ', ht, ↓reduceIte]; exact hκ t ht
    · simp only [κ', ht, ↓reduceIte]; exact fun h => Field.zero_ne_one h.symm
  obtain ⟨C, -, hlead, hC⟩ := novelBasis_eq_basis β
  obtain ⟨pc, hpc⟩ := inSpan_of_poly C hlead hp
  obtain ⟨val, hval⟩ := mlRead_reaches_novel β κ' hκ' m pc
  refine ⟨val, fun X => ?_⟩
  rw [mlRead_congr_coords m _ (fun t => κ' t * subspacePoly β t X) val
    (fun t ht => by simp only [κ', ht, ↓reduceIte]), hval X,
    psum_congr _ _ (fun c => pc c * basis C c X) (fun c _ => by rw [hC]), ← hpc X]

theorem psum_comm (f : Nat → Nat → F) (m : Nat) :
    ∀ n, psum n (fun i => psum m (fun j => f i j)) = psum m (fun j => psum n (fun i => f i j))
  | 0 => by simp only [psum]; exact (psum_zero' m).symm
  | n + 1 => by simp only [psum]; rw [psum_comm f m n, ← psum_add]

theorem psum_shift_pow (B : Nat → F) (w : F) :
    ∀ N, psum (N + 1) (fun d => (if d = 0 then 0 else B (d - 1)) * w ^ d)
      = psum N (fun d => B d * w ^ (d + 1))
  | 0 => by simp only [psum, ↓reduceIte]; grind
  | N + 1 => by
    rw [show N + 1 + 1 = (N + 1) + 1 from rfl]
    simp only [psum]
    rw [← psum_shift_pow B w N]
    simp only [psum, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

theorem lin_identity_core (w : F) (N : Nat) (A B : Nat → F) (hA : A N = 0) :
    psum N (fun d => w ^ d * A d) + psum N (fun d => w ^ (d + 1) * B d)
      = psum (N + 1) (fun d => (A d + (if d = 0 then 0 else B (d - 1))) * w ^ d) := by
  rw [psum_congr (N + 1) _ (fun d => A d * w ^ d + (if d = 0 then 0 else B (d - 1)) * w ^ d)
    (fun d _ => by grind), psum_add, psum_shift_pow]
  simp only [psum]
  rw [hA, psum_congr N (fun d => w ^ d * A d) (fun d => A d * w ^ d) (fun _ _ => by grind),
    psum_congr N (fun d => w ^ (d + 1) * B d) (fun d => B d * w ^ (d + 1)) (fun _ _ => by grind)]
  grind

/-- `sum_v (c0_v + w c1_v) sum_(d < N) a_(d,v) w^d` coefficient by coefficient. -/
theorem lin_identity (w : F) (n N : Nat) (c0 c1 : Nat → F) (a : Nat → Nat → F)
    (ha : ∀ v, a N v = 0) :
    psum n (fun v => (c0 v + w * c1 v) * psum N (fun d => a d v * w ^ d))
      = psum (N + 1) (fun d => (psum n (fun v => c0 v * a d v)
          + (if d = 0 then 0 else psum n (fun v => c1 v * a (d - 1) v))) * w ^ d) := by
  have step1 : ∀ v, (c0 v + w * c1 v) * psum N (fun d => a d v * w ^ d)
      = psum N (fun d => w ^ d * (c0 v * a d v)) + psum N (fun d => w ^ (d + 1) * (c1 v * a d v)) := by
    intro v
    rw [show (c0 v + w * c1 v) * psum N (fun d => a d v * w ^ d)
        = c0 v * psum N (fun d => a d v * w ^ d) + (w * c1 v) * psum N (fun d => a d v * w ^ d) by grind,
      ← psum_mul_left, ← psum_mul_left]
    congr 1
    · exact psum_congr _ _ _ fun d _ => by grind
    · exact psum_congr _ _ _ fun d _ => by have := Semiring.pow_succ w d; grind
  rw [psum_congr _ _ _ fun v _ => step1 v, psum_add,
    psum_comm (fun v d => w ^ d * (c0 v * a d v)) N n,
    psum_comm (fun v d => w ^ (d + 1) * (c1 v * a d v)) N n]
  simp only [psum_mul_left]
  apply lin_identity_core w N (fun d => psum n (fun v => c0 v * a d v)) (fun d => psum n (fun v => c1 v * a d v))
  rw [psum_congr n _ (fun _ => 0) (fun v _ => by rw [ha v]; grind), psum_zero']

/-- **Coefficients from values.** A polynomial `Σ_(i < n) a_i X^i` that vanishes at `n` distinct
points has every coefficient zero. -/
theorem coeffs_zero_of_roots : ∀ (n : Nat) (a x : Nat → F),
    (∀ i j, i < n → j < n → i ≠ j → x i ≠ x j) →
    (∀ j, j < n → psum n (fun i => a i * x j ^ i) = 0) → ∀ i, i < n → a i = 0
  | 0, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, a, x, hdist, hroot, i, hi => by
    obtain ⟨g, ⟨m, hm⟩, hgw⟩ := Dsig.Crypto.PadsInterpolation.monicDeg_pprod_linear x n
    have hP : ∀ X, psum n (fun t => (a t - a n * m t) * X ^ t)
        = psum (n + 1) (fun t => a t * X ^ t) - a n * pprod n (fun k => X - x k) := by
      intro X
      have hg := hgw X
      simp only at hg
      rw [hg, hm X]
      simp only [psum]
      rw [psum_congr n _ (fun t => a t * X ^ t - a n * (m t * X ^ t)) (fun t _ => by grind), psum_sub,
        psum_mul_left]
      grind
    have hlow : ∀ t, t < n → a t - a n * m t = 0 := by
      apply coeffs_zero_of_roots n (fun t => a t - a n * m t) x
        (fun i j hi hj hij => hdist i j (by omega) (by omega) hij)
      intro j hj
      rw [hP (x j), hroot j (by omega), pprod_eq_zero _ j (by grind) n hj]
      grind
    have han : a n = 0 := by
      have h0 := hP (x n)
      rw [hroot n (by omega), psum_congr n _ (fun _ => 0) (fun t ht => by rw [hlow t ht]; grind),
        psum_zero'] at h0
      have hV : pprod n (fun k => x n - x k) ≠ 0 :=
        pprod_ne_zero _ n fun k hk h0 => hdist n k (by omega) (by omega) (by omega) (by grind)
      exact eq_zero_of_mul_eq_zero (show pprod n (fun k => x n - x k) * a n = 0 by grind) hV
    by_cases hin : i = n
    · rw [hin]; exact han
    · have := hlow i (by omega); rw [han] at this; grind

/-- **Coefficients in a triangular basis from values.** If `Σ_(j < n) d_j h_j`, `h_j = basis C j`
of degree `j` with `C j j ≠ 0`, vanishes at `n` distinct points, every `d_j` is zero. -/
theorem basis_coeffs_zero_of_roots (C : Nat → Nat → F) (hlead : ∀ j, C j j ≠ 0) :
    ∀ (n : Nat) (d x : Nat → F), (∀ i j, i < n → j < n → i ≠ j → x i ≠ x j) →
      (∀ k, k < n → psum n (fun j => d j * basis C j (x k)) = 0) → ∀ j, j < n → d j = 0
  | 0, _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, d, x, hdist, hroot, j, hj => by
    let e : Nat → F := fun t => psum (n + 1) (fun i => if t < i + 1 then d i * C i t else 0)
    have hexp : ∀ X, psum (n + 1) (fun i => d i * basis C i X) = psum (n + 1) (fun t => e t * X ^ t) := by
      intro X
      have hrow : ∀ i, i < n + 1 → d i * basis C i X
          = psum (n + 1) (fun t => (if t < i + 1 then d i * C i t else 0) * X ^ t) := by
        intro i hi
        unfold basis
        rw [← psum_mul_left, ← Dsig.Crypto.ZkSumcheckChar2.psum_below _ (i + 1) (n - i),
          show i + 1 + (n - i) = n + 1 by omega]
        exact psum_congr _ _ _ fun t _ => by by_cases ht : t < i + 1 <;> simp only [ht, ↓reduceIte] <;> grind
      rw [psum_congr _ _ _ hrow, psum_comm]
      exact psum_congr _ _ _ fun t _ => by
        simp only [e]
        rw [← psum_congr (n + 1) (fun i => (if t < i + 1 then d i * C i t else 0) * X ^ t) _ (fun _ _ => rfl)]
        induction n + 1 with
        | zero => simp only [psum]; grind
        | succ k ih => simp only [psum]; rw [ih]; grind
    have hen : e n = d n * C n n := by
      simp only [e, psum]
      rw [psum_congr n _ (fun _ => 0) (fun i hi => by simp only [show ¬ n < i + 1 by omega, ↓reduceIte]),
        psum_zero']
      simp only [show n < n + 1 by omega, ↓reduceIte]
      grind
    have he := coeffs_zero_of_roots (n + 1) e x hdist (fun k hk => by rw [← hexp]; exact hroot k hk) n
      (by omega)
    have hdn : d n = 0 := by
      rw [hen] at he
      exact eq_zero_of_mul_eq_zero (show C n n * d n = 0 by grind) (hlead n)
    by_cases hjn : j = n
    · rw [hjn]; exact hdn
    · apply basis_coeffs_zero_of_roots C hlead n d x
        (fun i j hi hj hij => hdist i j (by omega) (by omega) hij) _ j (by omega)
      intro k hk
      have := hroot k (by omega)
      simp only [psum] at this
      rw [hdn] at this
      grind

end Polys

/-! ## H2 on the rows as polynomials in `w` -/

section Stage

variable {F : Type} [Field F] {R : Type}

/-- Row `u` of a table read at a point `w` of the step-`f0` domain: a polynomial in `w` of degree
below `2^rb` (`mlRead_poly`). -/
def rowRead (γ κ : Nat → F) (rb : Nat) (x : Nat × Nat → F) (u : Nat) (w : F) : F :=
  mlRead rb (fun t => κ t * subspacePoly γ t w) (fun y => x (u, y))

/-- The polynomial after the first stage, `S(w) = sum_u (c_u0 + c_u1 w) f_u(w)`
(`FiberPads.affine_fold_weights`), limb `r` of its value at `w`. The weights `c_u0`, `c_u1` are in
`GF(2^64)^5` (`R` the five limbs) and the rows' words in `GF(2^64)`. -/
def stage (γ κ : Nat → F) (rb rows : Nat) (c0 c1 : Nat → R → F) (x : Nat × Nat → F) : F × R → F :=
  fun p => psum rows (fun u => (c0 u p.2 + p.1 * c1 u p.2) * rowRead γ κ rb x u p.1)

/-- The last `J` of the `rows` rows are uniform throughout (`UniformPlan::is_uniform`). -/
def uniRow (rows J : Nat) : Nat × Nat → Bool := fun k => decide (rows - J ≤ k.1 ∧ k.1 < rows)

/-- One weight of the uniform rows' pencil, `e ↦ sum_v c_v e_v` (`UniformPlan::pencil_flat`). -/
def pencil (rows J : Nat) (c : Nat → R → F) : (Nat → F) → R → F :=
  fun e r => psum J (fun v => c (rows - J + v) r * e v)

/-- `V(w) T(w)` with `T` of `N + 1` coefficients in `w`. -/
def stageOut (q : Nat) (X : Nat → F) (N : Nat) (T : Nat → R → F) : F × R → F :=
  fun p => vanishPoly q X p.1 * psum (N + 1) (fun d => T d p.2 * p.1 ^ d)

theorem stage_additive (γ κ : Nat → F) (rb rows : Nat) (c0 c1 : Nat → R → F) :
    Additive (stage γ κ rb rows c0 c1) := by
  intro x y
  funext p
  show psum rows _ = psum rows _ + psum rows _
  rw [← psum_add]
  refine psum_congr _ _ _ fun u _ => ?_
  have hr : rowRead γ κ rb (add x y) u p.1 = rowRead γ κ rb x u p.1 + rowRead γ κ rb y u p.1 :=
    mlRead_add _ rb _ _
  rw [hr]; grind

theorem pencil_additive (rows J : Nat) (c : Nat → R → F) : Additive (pencil rows J c) := by
  intro e e'
  funext r
  show psum J _ = psum J _ + psum J _
  rw [← psum_add]
  exact psum_congr _ _ _ fun v _ => by simp only [add]; grind

theorem conv_apply (C0 C1 : (Nat → F) → R → F) (e : Nat → Nat → F) (d : Nat) (r : R) :
    conv C0 C1 e d r = C0 (e d) r + (if d = 0 then 0 else C1 (e (d - 1)) r) := by
  cases d with
  | zero => simp only [conv, ↓reduceIte]; grind
  | succ d => simp only [conv, add, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

/-- A row whose read is `p`, when there is one. -/
noncomputable def rowOf (γ κ : Nat → F) (rb : Nat) (p : F → F) : Nat → F := by
  classical
  exact if h : ∃ val : Nat → F, ∀ w, mlRead rb (fun t => κ t * subspacePoly γ t w) val = p w
    then Classical.choose h else fun _ => 0

theorem rowOf_spec (γ κ : Nat → F) (rb : Nat) (p : F → F)
    (h : ∃ val : Nat → F, ∀ w, mlRead rb (fun t => κ t * subspacePoly γ t w) val = p w) (w : F) :
    mlRead rb (fun t => κ t * subspacePoly γ t w) (rowOf γ κ rb p) = p w := by
  unfold rowOf
  rw [dite_eq_left h]
  exact Classical.choose_spec h w

/-- Uniform row `v`'s polynomial `V(w) e_v(w)`, `e_v(w) = sum_(d < N) e_(d,v) w^d`
(`UniformPlan::family`'s rows `V w^i`). -/
def uniPoly (q : Nat) (X : Nat → F) (N : Nat) (e : Nat → Nat → F) (v : Nat) (w : F) : F :=
  vanishPoly q X w * psum N (fun d => e d v * w ^ d)

/-- The table with the uniform rows `V e_v` and nothing else. -/
noncomputable def uniTable (γ κ : Nat → F) (rb rows J q : Nat) (X : Nat → F) (N : Nat)
    (e : Nat → Nat → F) : Nat × Nat → F :=
  fun k => if rows - J ≤ k.1 ∧ k.1 < rows then rowOf γ κ rb (uniPoly q X N e (k.1 - (rows - J))) k.2
    else 0

theorem uniPoly_poly (q : Nat) (X : Nat → F) {N rb : Nat} (hN : q + N ≤ 2 ^ rb) (e : Nat → Nat → F)
    (v : Nat) : Poly (2 ^ rb) (uniPoly q X N e v) :=
  poly_mono hN (poly_monic_mul (Dsig.Crypto.PadsInterpolation.monicDeg_pprod_linear X q)
    ⟨fun d => e d v, fun _ => rfl⟩)

theorem rowRead_uniTable_off (γ κ : Nat → F) (rb rows J q : Nat) (X : Nat → F) (N : Nat)
    (e : Nat → Nat → F) {u : Nat} (hu : ¬ (rows - J ≤ u ∧ u < rows)) (w : F) :
    rowRead γ κ rb (uniTable γ κ rb rows J q X N e) u w = 0 := by
  have hz : (fun y => uniTable γ κ rb rows J q X N e (u, y)) = fun _ => 0 := by
    funext y; exact ite_eq_right hu
  unfold rowRead
  rw [hz]
  exact mlRead_zero _ rb

theorem rowRead_uniTable_on (γ κ : Nat → F) (rb rows J q : Nat) (X : Nat → F) (N : Nat)
    (hκ : ∀ t, t < rb → κ t ≠ 0) (hN : q + N ≤ 2 ^ rb) (hJ : J ≤ rows) (e : Nat → Nat → F)
    {v : Nat} (hv : v < J) (w : F) :
    rowRead γ κ rb (uniTable γ κ rb rows J q X N e) (rows - J + v) w = uniPoly q X N e v w := by
  have hc : rows - J ≤ rows - J + v ∧ rows - J + v < rows := by omega
  have hz : (fun y => uniTable γ κ rb rows J q X N e (rows - J + v, y))
      = rowOf γ κ rb (uniPoly q X N e v) := by
    funext y
    show (if rows - J ≤ rows - J + v ∧ rows - J + v < rows then _ else 0) = _
    rw [ite_eq_left hc, Nat.add_sub_cancel_left]
  unfold rowRead
  rw [hz]
  exact rowOf_spec γ κ rb _ (mlRead_reaches_poly γ κ rb hκ (uniPoly_poly q X hN e v)) w

/-- **H2 for the opening's stage.** The rows of `2^rb` words read at `q` distinct points `X i` of
the step-`f0` domain (`blockFib`), the stage polynomial `sum_u (c_u0 + c_u1 w) f_u(w)`, the last
`J` rows uniform: if the uniform rows' pencil reaches every target of `N0 + 1` coefficients from
`N0`, and `N0 + q ≤ 2^rb`, the uniform rows reach the stage polynomial without touching the
fibers. `hfac` is the factor theorem (`poly_vanish`) on each row, `hstage` the product with `V`.
Hypotheses: `hreach` is the first rank `UniformPlan::family` checks (`pencil_flat(weights, n0)` of
rank `5 (n0 + 1)`); `hκ` the normalizations (`CosetPads.basis_norm_ne_zero`); `hdist` distinct
opened points (`affinePt_ne_of_ne`); `hJ`, `hN` the plan's shape. -/
theorem stage_rowsReach (h2 : (2 : F) = 0) (γ κ : Nat → F) (rb : Nat) (hκ : ∀ t, t < rb → κ t ≠ 0)
    (rows J q N0 : Nat) (hJ : J ≤ rows) (hN : N0 + q ≤ 2 ^ rb) (X : Nat → F)
    (hdist : ∀ i j, i < q → j < q → i ≠ j → X i ≠ X j) (c0 c1 : Nat → R → F)
    (hreach : Reaches (pencil rows J c0) (pencil rows J c1) N0) :
    RowsReachStage (uniRow rows J) (blockFib (U := Nat) γ κ rb q X) (stage γ κ rb rows c0 c1) := by
  have hNq : q + (2 ^ rb - q) ≤ 2 ^ rb := by omega
  refine rowsReach_of_reaches_le h2 (stage_additive γ κ rb rows c0 c1) (pencil_additive rows J c0)
    (pencil_additive rows J c1) (N := 2 ^ rb - q) (by omega)
    (uniTable γ κ rb rows J q X (2 ^ rb - q)) (stageOut q X (2 ^ rb - q)) ?_ ?_ ?_ ?_ hreach
  · -- hsupp
    intro e k hk
    have hk' : ¬ (rows - J ≤ k.1 ∧ k.1 < rows) := by simpa [uniRow] using hk
    exact ite_eq_right hk'
  · -- hfib
    intro e
    funext k
    show (if k.2 < q then rowRead γ κ rb (uniTable γ κ rb rows J q X (2 ^ rb - q) e) k.1 (X k.2) else 0) = 0
    by_cases hk : k.2 < q
    · rw [ite_eq_left hk]
      by_cases hu : rows - J ≤ k.1 ∧ k.1 < rows
      · have hv : k.1 = rows - J + (k.1 - (rows - J)) := by omega
        rw [hv, rowRead_uniTable_on γ κ rb rows J q X _ hκ hNq hJ e (by omega)]
        unfold uniPoly
        rw [vanishPoly_root q X hk]; grind
      · exact rowRead_uniTable_off γ κ rb rows J q X _ e hu _
    · rw [ite_eq_right hk]
  · -- hstage
    intro e he
    funext p
    obtain ⟨w, r⟩ := p
    show psum rows (fun u => (c0 u r + w * c1 u r) * rowRead γ κ rb (uniTable γ κ rb rows J q X _ e) u w)
      = vanishPoly q X w * psum (2 ^ rb - q + 1) (fun d => conv (pencil rows J c0) (pencil rows J c1) e d r * w ^ d)
    have hsplit := psum_split (rows - J) J
      (fun u => (c0 u r + w * c1 u r) * rowRead γ κ rb (uniTable γ κ rb rows J q X (2 ^ rb - q) e) u w)
    rw [Nat.sub_add_cancel hJ] at hsplit
    rw [hsplit, psum_congr (rows - J) _ (fun _ => 0) (fun u hu => by
        rw [rowRead_uniTable_off γ κ rb rows J q X _ e (by omega)]; grind), psum_zero',
      psum_congr J _ (fun v => vanishPoly q X w * ((c0 (rows - J + v) r + w * c1 (rows - J + v) r)
          * psum (2 ^ rb - q) (fun d => e d v * w ^ d))) (fun v hv => by
        rw [rowRead_uniTable_on γ κ rb rows J q X _ hκ hNq hJ e hv]; unfold uniPoly; grind),
      psum_mul_left, lin_identity w J (2 ^ rb - q) _ _ e (fun v => congrFun (he _ (Nat.le_refl _)) v)]
    have hc : ∀ d, conv (pencil rows J c0) (pencil rows J c1) e d r
        = psum J (fun v => c0 (rows - J + v) r * e d v)
          + (if d = 0 then 0 else psum J (fun v => c1 (rows - J + v) r * e (d - 1) v)) := by
      intro d; rw [conv_apply]; rfl
    simp only [hc]
    grind
  · -- hfac
    intro x hx
    have hrow : ∀ u, ∃ a : Nat → F, ∀ w,
        rowRead γ κ rb x u w = vanishPoly q X w * psum (2 ^ rb - q) (fun d => a d * w ^ d) := by
      intro u
      have hroot : ∀ i, i < q → rowRead γ κ rb x u (X i) = 0 := by
        intro i hi
        have := congrFun hx (u, i)
        exact (ite_eq_left hi).symm.trans this
      obtain ⟨g, hg, hfg⟩ := poly_vanish X q (mlRead_poly γ κ rb (fun y => x (u, y))) hroot hdist
      obtain ⟨a, ha⟩ := hg
      exact ⟨a, fun w => (hfg w).trans (by rw [ha w])⟩
    let a : Nat → Nat → F := fun d u => if d < 2 ^ rb - q then Classical.choose (hrow u) d else 0
    have hx' : ∀ u w, rowRead γ κ rb x u w = vanishPoly q X w * psum (2 ^ rb - q) (fun d => a d u * w ^ d) := by
      intro u w
      rw [Classical.choose_spec (hrow u) w]
      congr 1
      exact psum_congr _ _ _ fun d hd => by simp only [a, hd, ↓reduceIte]
    let T : Nat → R → F := fun d r => if d ≤ 2 ^ rb - q then
      psum rows (fun v => c0 v r * a d v) + (if d = 0 then 0 else psum rows (fun v => c1 v r * a (d - 1) v))
      else 0
    refine ⟨T, fun i hi => ?_, ?_⟩
    · funext r
      have : ¬ i ≤ 2 ^ rb - q := by omega
      simp only [T, this, ↓reduceIte, zero]
    · funext p
      obtain ⟨w, r⟩ := p
      show psum rows (fun u => (c0 u r + w * c1 u r) * rowRead γ κ rb x u w)
        = vanishPoly q X w * psum (2 ^ rb - q + 1) (fun d => T d r * w ^ d)
      rw [psum_congr rows _ (fun u => vanishPoly q X w * ((c0 u r + w * c1 u r)
          * psum (2 ^ rb - q) (fun d => a d u * w ^ d))) (fun u _ => by rw [hx' u w]; grind),
        psum_mul_left, lin_identity w rows (2 ^ rb - q) _ _ a (fun v => by simp [a])]
      congr 1
      exact psum_congr _ _ _ fun d hd => by
        have : d ≤ 2 ^ rb - q := by omega
        simp only [T, this, ↓reduceIte]

/-- H1 with more uniform words: the pads alone reach the fibers. -/
theorem padsReach_rows {Idx KF : Type} {pad row : Idx → Bool} {Fib : (Idx → F) → KF → F}
    (h : PadsReachFibers pad (fun _ => false) Fib) : PadsReachFibers pad row Fib := by
  intro d hd
  apply h d
  intro i hi
  apply hd i
  simp only [uniform, Bool.or_false] at hi
  simp only [uniform, hi, Bool.true_or]

theorem inv_ne_zero' {a : F} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h0
  have := Field.mul_inv_cancel ha
  rw [h0] at this
  exact Field.zero_ne_one (α := F) (by grind)

/-- **`MaskedKer` on a coset from the two ranks.** Rows of `2^(s + n)` words, a pad block of `2^s`
words each, the last `J` rows uniform, `q ≤ 2^s` distinct opened points of the coset
`γ_D + span(γ_0, .., γ_(D-1))`, `s + n ≤ D`: H1 is `CosetPads.coset_pads_reach`, H2 is
`stage_rowsReach`, H3 is `hearly`. Hypotheses: `hreach` is the first rank `UniformPlan::family`
checks and `hearly` the second rank `UniformPlan::general_position` checks (both read the coins
and public values only, and the prover checks both before it returns an opening); `hW`, `hWu`
the word claim, linear and reading no uniform word (`UniformPlan::open` refuses one that does);
`hind` the domain (`foldedBasis_independent`, `CosetPads.gf64_independent`); the rest the shape. -/
theorem coset_maskedKer {KL KW : Type} (h2 : (2 : F) = 0) (γ : Nat → F) (D s n q rows J N0 : Nat)
    (hind : Independent γ D) (hsn : s + n ≤ D) (hq : q ≤ 2 ^ s) (hN : N0 + q ≤ 2 ^ (s + n))
    (hJ : J ≤ rows) (idx : Nat → Nat) (hidx : ∀ i, i < q → idx i < 2 ^ D)
    (hdist : ∀ i j, i < q → j < q → i ≠ j → idx i ≠ idx j) (c0 c1 : Nat → R → F)
    (LR : (Nat × Nat → F) → KL → F) (W : (Nat × Nat → F) → KW → F) (hW : Additive W)
    (hWu : VanishesOn (uniform (blockPad s) (uniRow rows J)) W)
    (hreach : Reaches (pencil rows J c0) (pencil rows J c1) N0)
    (hearly : KernelReachesEarlyKer (uniRow rows J)
      (blockFib (U := Nat) γ (normKappa γ) (s + n) q (fun i => affinePt γ D (idx i)))
      (stage γ (normKappa γ) (s + n) rows c0 c1) LR W) :
    MaskedKer (uniform (blockPad s) (uniRow rows J))
      (blockFib (U := Nat) γ (normKappa γ) (s + n) q (fun i => affinePt γ D (idx i)))
      (stage γ (normKappa γ) (s + n) rows c0 c1) LR W :=
  maskedKer_of_three (blockFib_additive _ _ _ _ _) (stage_additive _ _ _ _ _ _) hW hWu
    (padsReach_rows (coset_pads_reach h2 γ D s n q hind hsn hq idx hidx hdist))
    (stage_rowsReach h2 γ (normKappa γ) (s + n)
      (fun t ht => inv_ne_zero' (basis_norm_ne_zero hind (by omega))) rows J q N0 hJ hN _
      (fun i j hi hj hij => affinePt_ne_of_ne γ hind (hidx i hi) (hidx j hj) (hdist i j hi hj hij))
      c0 c1 hreach)
    hearly

/-- **`MaskedKer` for the code's opened fibers.** The same, with the fibers the opening shows:
the codeword of the table (`UniformPlan::commit`'s layout) at the `2^f0` points of each opened
stage-0 fiber of the coset `β_D + span(β_0, .., β_(D-1))`; the rows are read on the step-`f0`
domain `foldedBasis β f0 c` (`c ≠ 0`, the code's scale for `c = 1 / W_f0(β_f0)`). With `J = 16`
the least bound is `N0 = 1` (`leastBound`), which `n ≥ 1` (`pad_bits < row_bits`, checked by
`UniformPlan::validate`) leaves room for. -/
theorem code_maskedKer {KL KW : Type} (h2 : (2 : F) = 0) (β : Nat → F) (D f0 s n q rows J : Nat)
    (c : F) (hc : c ≠ 0) (hind : Independent β D) (hfsn : f0 + s + n ≤ D) (hq : q ≤ 2 ^ s)
    (hn : 1 ≤ n) (hJ : J ≤ rows) (idx : Nat → Nat) (hidx : ∀ i, i < q → idx i < 2 ^ (D - f0))
    (hdist : ∀ i j, i < q → j < q → i ≠ j → idx i ≠ idx j) (c0 c1 : Nat → R → F)
    (LR : (Nat × Nat → F) → KL → F) (W : (Nat × Nat → F) → KW → F) (hW : Additive W)
    (hWu : VanishesOn (uniform (blockPad s) (uniRow rows J)) W)
    (hreach : Reaches (pencil rows J c0) (pencil rows J c1) 1)
    (hearly : KernelReachesEarlyKer (uniRow rows J)
      (blockFib (U := Nat) (foldedBasis β f0 c) (normKappa (foldedBasis β f0 c)) (s + n) q
        (fun i => affinePt (foldedBasis β f0 c) (D - f0) (idx i)))
      (stage (foldedBasis β f0 c) (normKappa (foldedBasis β f0 c)) (s + n) rows c0 c1) LR W) :
    MaskedKer (uniform (blockPad s) (uniRow rows J)) (codeFib β f0 (s + n) q D idx)
      (stage (foldedBasis β f0 c) (normKappa (foldedBasis β f0 c)) (s + n) rows c0 c1) LR W := by
  have hN : 1 + q ≤ 2 ^ (s + n) := by
    have h1 : 2 ^ (s + 1) ≤ 2 ^ (s + n) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at h1
    have := Nat.two_pow_pos s
    omega
  exact maskedKer_of_fib_zero (fun x hx => codeFib_zero h2 β (by omega) hc (s + n) q idx x hx)
    (coset_maskedKer h2 _ (D - f0) s n q rows J 1 (foldedBasis_independent h2 c hc hind (by omega))
      (by omega) hq hN hJ idx hidx hdist c0 c1 LR W hW hWu hreach hearly)

end Stage

/-! ## The shipped plans over `GF(2^64)` -/

section Shipped

open Dsig.BinField (GF2_64)
open Dsig.Crypto.CosetZkBaseFold (gf64StdBasis gf2_64_two_eq_zero)
open Dsig.Crypto.CosetPads (codeBasis codeBasis_eq_foldedBasis gf64_independent)

/-- `UniformPlan::family`'s least bound `n0 = 5.div_ceil(J - 5)`. -/
def leastBound (J : Nat) : Nat := (5 + (J - 5) - 1) / (J - 5)

/-- `UniformPlan::from_params`'s `pad_bits = (queries + 2).next_power_of_two().trailing_zeros()`. -/
def padBits (queries : Nat) : Nat := Nat.log2 (Nat.nextPowerOfTwo (queries + 2))

/-- `MIN_UNIFORM_ROWS_128 = 16` gives `n0 = 1`. -/
example : leastBound 16 = 1 := by decide

#guard leastBound 16 == 1
#guard padBits 59 == 6
#guard padBits 64 == 7
-- `pad_bits` leaves `q + 2 ≤ 2^pad_bits` for every query count up to `4096`; the opening
-- itself refuses `q > 2^pad_bits` (`UniformPlan::check_shape`).
#guard (List.range 4096).all fun q => q + 2 ≤ 2 ^ padBits q

/-- The shape conditions of `gf64_shipped_maskedKer` for a plan of `2^bitVars` bits:
`D = word_vars + log_inv_rate < 64`, `pad_bits < row_bits`, `f0 + row_bits ≤ D`, `J ≤ 2^f0`. -/
def planShapeOk (bitVars logInvRate f0 padBits J : Nat) : Bool :=
  let D := bitVars - 6 + logInvRate
  let rb := bitVars - 6 - f0
  decide (D < 64 ∧ padBits < rb ∧ f0 + rb ≤ D ∧ J ≤ 2 ^ f0)

-- The `UniformPlan::for_slab_128` micro-shapes (`pcs_uniform.rs`): `19`/`Classical128`
-- (rate `1/16`, `f0 = 5`, `pad_bits = 7`), `19`/`Qrom128` (rate `1/32`), `18`/`Classical128`
-- (rate `1/64`, `pad_bits = 6`, `queries = 59`).
#guard planShapeOk 19 4 5 7 16
#guard planShapeOk 19 5 5 7 16
#guard planShapeOk 18 6 5 (padBits 59) 16

/-- **`MaskedKer` for the shipped uniform opening over `GF(2^64)`.** The table of `2^f0` rows of
`2^(s + n)` words, the last `J` uniform, the first `2^s` words of every row a pad block, committed
by `UniformPlan::commit` on the coset `X^D + span(X^0, .., X^(D-1))` (`D < 64`); `q ≤ 2^s` opened
stage-0 fibers; the stage polynomial in the coordinate `w` of the code's step-`f0` domain
(`twiddleBasis (codeBasis X^i f0)`, whose points are `Subspaces::point(f0, idx)`,
`codePoint_eq`). The weights `c0 u`, `c1 u` of row `u` are in `GF(2^64)^5` (`Fin 5` the limbs).
Hypotheses, each a check the prover makes before it returns an opening, from coins and public
values only: `hrank`, that `FlatMatrix::eliminate` finds a pivot in each of the `10` rows of the
uniform rows' pencil `pencil_flat(weights, 1)` (`UniformPlan::family`; `RowRank.reaches_of_rank`
turns it into `Reaches` at `n0 = 1`); `hearly`, the second rank `UniformPlan::general_position`
checks. `hW`, `hWu`: the word claim is linear and reads no uniform word (`UniformPlan::open`
refuses one that does). The rest is the plan's shape (`planShapeOk`, `check_shape`). -/
theorem gf64_shipped_maskedKer {KL KW : Type} (D f0 s n q J : Nat) (hD : D < 64)
    (hfsn : f0 + s + n ≤ D) (hq : q ≤ 2 ^ s) (hn : 1 ≤ n) (hJ0 : 0 < J) (hJ : J ≤ 2 ^ f0)
    (idx : Nat → Nat) (hidx : ∀ i, i < q → idx i < 2 ^ (D - f0))
    (hdist : ∀ i j, i < q → j < q → i ≠ j → idx i ≠ idx j) (c0 c1 : Nat → Fin 5 → GF2_64)
    (LR : (Nat × Nat → GF2_64) → KL → GF2_64) (W : (Nat × Nat → GF2_64) → KW → GF2_64)
    (hW : Additive W) (hWu : VanishesOn (uniform (blockPad s) (uniRow (2 ^ f0) J)) W)
    (hrank : (RowRank.eliminate (5 * (1 + 1)) (J * 1)
      (RowRank.pencilMat J 1 (fun v => c0 (2 ^ f0 - J + v)) (fun v => c1 (2 ^ f0 - J + v)))).2.length
        = 5 * (1 + 1))
    (hearly : KernelReachesEarlyKer (uniRow (2 ^ f0) J)
      (blockFib (U := Nat) (twiddleBasis (codeBasis gf64StdBasis f0))
        (normKappa (twiddleBasis (codeBasis gf64StdBasis f0))) (s + n) q
        (fun i => affinePt (twiddleBasis (codeBasis gf64StdBasis f0)) (D - f0) (idx i)))
      (stage (twiddleBasis (codeBasis gf64StdBasis f0))
        (normKappa (twiddleBasis (codeBasis gf64StdBasis f0))) (s + n) (2 ^ f0) c0 c1) LR W) :
    MaskedKer (uniform (blockPad s) (uniRow (2 ^ f0) J)) (codeFib gf64StdBasis f0 (s + n) q D idx)
      (stage (twiddleBasis (codeBasis gf64StdBasis f0))
        (normKappa (twiddleBasis (codeBasis gf64StdBasis f0))) (s + n) (2 ^ f0) c0 c1) LR W := by
  have hreach : Reaches (pencil (2 ^ f0) J c0) (pencil (2 ^ f0) J c1) 1 :=
    RowRank.reaches_of_rank gf2_64_two_eq_zero J 1 hJ0 _ _ hrank
  have hind := gf64_independent hD
  obtain ⟨c, hc, hcb⟩ := codeBasis_eq_foldedBasis gf2_64_two_eq_zero hind f0 (by omega)
  have hb0 : foldedBasis gf64StdBasis f0 c 0 ≠ 0 :=
    mul_ne_zero' hc (basis_norm_ne_zero hind (show f0 + 0 ≤ D by omega))
  have hγ : twiddleBasis (codeBasis gf64StdBasis f0)
      = foldedBasis gf64StdBasis f0 ((foldedBasis gf64StdBasis f0 c 0)⁻¹ * c) := by
    rw [hcb]; funext t; simp only [twiddleBasis, foldedBasis]; grind
  rw [hγ] at hearly ⊢
  exact code_maskedKer gf2_64_two_eq_zero gf64StdBasis D f0 s n q (2 ^ f0) J _
    (mul_ne_zero' (inv_ne_zero' hb0) hc) hind hfsn hq hn hJ idx hidx hdist c0 c1 LR W hW hWu
    hreach hearly

/-- The opened points of `gf64_shipped_maskedKer` are the code's `Subspaces::point(f0, idx)`. -/
theorem gf64_shipped_points (D f0 idx : Nat) (hD : D < 64) (hf : f0 ≤ D) (hidx : idx < 2 ^ (D - f0)) :
    affinePt (twiddleBasis (codeBasis gf64StdBasis f0)) (D - f0) idx
      = codePoint (codeBasis gf64StdBasis f0) (D - f0) idx := by
  have hind := gf64_independent hD
  obtain ⟨c, hc, hcb⟩ := codeBasis_eq_foldedBasis gf2_64_two_eq_zero hind f0 hf
  have hb0 : codeBasis gf64StdBasis f0 0 ≠ 0 := by
    rw [hcb]; exact mul_ne_zero' hc (basis_norm_ne_zero hind (show f0 + 0 ≤ D by omega))
  exact (codePoint_eq _ hb0 hidx).symm

/-- `GF2_64::new` is injective below `2^64`. -/
theorem gf64_ofNat_ne {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (hij : i ≠ j) :
    GF2_64.ofNat i ≠ GF2_64.ofNat j := by
  intro h
  have := congrArg GF2_64.val h
  simp only [GF2_64.ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  exact hij this

/-- **Over `GF(2^64)` a polynomial's coefficients are a function of its values.** In a triangular
basis (`basis C`, `C j j ≠ 0`) with at most `2^64` coefficients, two coefficient vectors with
the same polynomial function are equal. -/
theorem gf64_basis_coeffs_unique (C : Nat → Nat → GF2_64) (hlead : ∀ j, C j j ≠ 0) (n : Nat)
    (hn : n ≤ 2 ^ 64) (d d' : Nat → GF2_64)
    (h : ∀ X, psum n (fun j => d j * basis C j X) = psum n (fun j => d' j * basis C j X)) :
    ∀ j, j < n → d j = d' j := by
  intro j hj
  have hz := basis_coeffs_zero_of_roots C hlead n (fun j => d j - d' j) GF2_64.ofNat
    (fun i k hi hk hik => gf64_ofNat_ne (by omega) (by omega) hik)
    (fun k _ => by
      rw [psum_congr n _ (fun j => d j * basis C j (GF2_64.ofNat k) - d' j * basis C j (GF2_64.ofNat k))
        (fun _ _ => by grind), psum_sub, h]
      grind) j hj
  have : d j - d' j = 0 := hz
  grind

/-- **The stage polynomial's coefficients are a function of `stage`.** The opening sends the
polynomial after the first stage as its coefficients in the novel basis of the step-`f0` domain
(`first_stage`: `2^rb` low coefficients and the high one); `stage` observes it as the function
`w ↦ S(w)`. The novel basis is triangular (`PadsInterpolation.novelBasis_eq_basis`), so two
tables whose `stage` functions agree send the same coefficients, for any number of coefficients
up to `2^64`. -/
theorem gf64_novel_coeffs_unique (β : Nat → GF2_64) (n : Nat) (hn : n ≤ 2 ^ 64) (d d' : Nat → GF2_64)
    (h : ∀ X, psum n (fun j => d j * Dsig.Crypto.PadsInterpolation.novelBasis β j X)
      = psum n (fun j => d' j * Dsig.Crypto.PadsInterpolation.novelBasis β j X)) :
    ∀ j, j < n → d j = d' j := by
  obtain ⟨C, -, hlead, hC⟩ := novelBasis_eq_basis β
  exact gf64_basis_coeffs_unique C hlead n hn d d' fun X => by
    rw [psum_congr n _ (fun j => d j * Dsig.Crypto.PadsInterpolation.novelBasis β j X)
        (fun j _ => by rw [hC]),
      psum_congr n (fun j => d' j * basis C j X) (fun j => d' j * Dsig.Crypto.PadsInterpolation.novelBasis β j X)
        (fun j _ => by rw [hC])]
    exact h X

/-- **Tooth of the factor theorem: repeated points.** `X` vanishes at `0` and `0` but is not
`X^2` times a polynomial of degree below `2 - 2`: `poly_vanish` needs distinct points. -/
theorem poly_vanish_repeated_fails :
    ¬ ∃ g : Rat → Rat, Poly (2 - 2) g ∧ ∀ X : Rat, X = vanishPoly 2 (fun _ => (0 : Rat)) X * g X := by
  rintro ⟨g, ⟨a, ha⟩, h⟩
  have h1 := h 1
  rw [ha 1] at h1
  simp only [Nat.sub_self, psum] at h1
  grind

end Shipped

#assert_std_axioms mlRead_lin
#assert_std_axioms mlRead_split
#assert_std_axioms mlRead_comm
#assert_std_axioms normNovelBasis_high
#assert_std_axioms lchEval_mobius
#assert_std_axioms tableIndex_eq
#assert_std_axioms codeIndex_eq
#assert_std_axioms codeword_rows
#assert_std_axioms normSubspacePoly_eq
#assert_std_axioms codeword_fiber
#assert_std_axioms codePoint_eq
#assert_std_axioms twiddleBasis_eq_foldedBasis
#assert_std_axioms codePoint_coords
#assert_std_axioms rowsOf_flat
#assert_std_axioms blockFib_rowsOf_flat
#assert_std_axioms codeFib_eq
#assert_std_axioms codeFib_zero
#assert_std_axioms codeFib_additive
#assert_std_axioms maskedKer_of_fib_zero
#assert_std_axioms poly_congr
#assert_std_axioms poly_const
#assert_std_axioms poly_sub
#assert_std_axioms poly_monic_mul
#assert_std_axioms poly_psum
#assert_std_axioms mlRead_poly
#assert_std_axioms geo_mul
#assert_std_axioms geo_poly
#assert_std_axioms poly_factor
#assert_std_axioms eq_zero_of_mul_eq_zero
#assert_std_axioms vanishPoly_root
#assert_std_axioms poly_vanish
#assert_std_axioms mlRead_reaches_poly
#assert_std_axioms psum_comm
#assert_std_axioms psum_shift_pow
#assert_std_axioms lin_identity_core
#assert_std_axioms lin_identity
#assert_std_axioms stage_additive
#assert_std_axioms pencil_additive
#assert_std_axioms conv_apply
#assert_std_axioms rowOf_spec
#assert_std_axioms uniPoly_poly
#assert_std_axioms rowRead_uniTable_off
#assert_std_axioms rowRead_uniTable_on
#assert_std_axioms stage_rowsReach
#assert_std_axioms padsReach_rows
#assert_std_axioms inv_ne_zero'
#assert_std_axioms coset_maskedKer
#assert_std_axioms code_maskedKer
#assert_std_axioms gf64_shipped_maskedKer
#assert_std_axioms gf64_shipped_points
#assert_std_axioms poly_vanish_repeated_fails
#assert_std_axioms coeffs_zero_of_roots
#assert_std_axioms basis_coeffs_zero_of_roots
#assert_std_axioms gf64_ofNat_ne
#assert_std_axioms gf64_basis_coeffs_unique
#assert_std_axioms gf64_novel_coeffs_unique

end Dsig.Crypto.OpeningShipped
