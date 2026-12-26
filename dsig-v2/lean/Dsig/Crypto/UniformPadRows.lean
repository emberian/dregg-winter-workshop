-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.UniformCouplingRank

/-! Five independent columns in the uniform opening kernel.

Extend the q opened positions by five distinct positions of the same folded
coset. They are coordinates for measuring independence, not new queries in
the protocol. Column j is the Newton polynomial through the first q+j
roots, in the first pad block of the selected data row. Compensating in
the last J rows cannot change these five reads. The rank on a *different*
observation (the claim-batch messages) is a separate obligation. -/

namespace Dsig.Crypto.UniformZkWholeProofHvzk.PadRows
open Lean.Grind Dsig.Crypto.OpeningMask Dsig.Crypto.OpeningShipped
open Dsig.Crypto.OpeningPads Dsig.Crypto.CosetPads
open Dsig.Crypto.PadsInterpolation (subspacePoly affinePt affinePt_ne_of_ne
  poly_newton poly_mono mul_ne_zero' pprod_ne_zero)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.BinField (GF2_64)
open Dsig.Crypto.CosetZkBaseFold (gf64StdBasis gf2_64_two_eq_zero)
set_option autoImplicit false

variable {F : Type} [Field F]

section Elimination
open Dsig.Crypto.RowRank
variable [DecidableEq F]

/-- Elimination does not change the trailing submatrix of a lower triangular matrix. -/
private theorem trailing (m : Nat) : ∀ (k c : Nat) (M : Nat → Nat → F) (ps : List Nat),
    c + k = m → ps.length = c →
    (∀ i, c ≤ i → i < m → M i i ≠ 0) →
    (∀ i j, c ≤ i → i < j → j < m → M i j = 0) →
    (elimFrom m c k (M, ps)).2.length = m
  | 0, c, _, ps, hm, hl, _, _ => by simp only [elimFrom]; omega
  | k+1, c, M, ps, hm, hl, hd, hz => by
    have hc : c < m := by omega
    have pivot : findPivot M c c (m-c) = some c := by
      rw [show m-c = k+1 by omega, findPivot, ite_eq_left (hd c (by omega) hc)]
    let T := scaleFrom (swapFrom M c c c) c c ((swapFrom M c c c) c c)⁻¹
    have stepEq : step m (M,ps) c = (clearFrom T m c c, ps ++ [c]) := by
      simp only [step, hl, Nat.not_le_of_lt hc, ↓reduceIte, pivot, T]
    have same (i j : Nat) (hi : c < i) (hj : c < j) (hj' : j < m) :
        clearFrom T m c c i j = M i j := by
      have z := hz c j (by omega) hj hj'
      simp [clearFrom, T, scaleFrom, swapFrom, show i ≠ c by omega, z, Nat.le_of_lt hj] <;> grind
    rw [elimFrom, stepEq]
    refine trailing m k (c+1) _ _ (by omega) (by simp [hl]) ?_ ?_
    · intro i hi hi'
      rw [same i i hi hi hi']
      exact hd i (by omega) hi'
    · intro i j hi hij hj
      rw [same i j hi (by omega) hj]
      exact hz i j (by omega) hij hj

theorem triangular_pivots (m : Nat) (M : Nat → Nat → F)
    (hd : ∀ i, i < m → M i i ≠ 0) (hz : ∀ i j, i < j → j < m → M i j = 0) :
    (eliminate m m M).2.length = m :=
  trailing m m 0 M [] (Nat.zero_add _) rfl (fun i _ => hd i) (fun i j _ => hz i j)
end Elimination

abbrev Table (F : Type) := Nat × Nat → F
abbrev width (r : Row) := Dsig.ConcreteSecurity.BinPcsPlan.padBits r.queries
abbrev rows (r : Row) := 2 ^ r.folds.headD 0

/-- Newton column in data row u, written in table order before the code transpose. -/
noncomputable def column (r : Row) (γ X : Nat → F) (u j : Nat) : Table F :=
  fun p => if p.1 = u ∧ p.2 < 2 ^ width r then
    rowOf γ (normKappa γ) (width r) (vanishPoly (r.queries+j) X) p.2 else 0

theorem supported (r : Row) (γ X : Nat → F) (u j : Nat) :
    Supp (blockPad (width r)) (column r γ X u j) := by
  intro p hp
  have h : ¬ p.2 < 2 ^ width r := by simpa [blockPad] using hp
  simp [column, h]

theorem read_column (r : Row) (hr : r ∈ shippedHidingRows) (γ X : Nat → F)
    (n : Nat) (hk : ∀ t, t < width r → normKappa γ t ≠ 0)
    (u j v : Nat) (hj : j < 5) (z : F) :
    rowRead γ (normKappa γ) (width r+n) (column r γ X u j) v z =
    if v = u then padFactor (width r) (fun t => normKappa γ t * subspacePoly γ t z) n *
      vanishPoly (r.queries+j) X z else 0 := by
  by_cases h : v = u
  · subst v
    have hd : 5 ≤ 2 ^ width r - r.queries :=
      of_decide_eq_true (List.all_eq_true.mp shippedHidingRows_pad_null_ge_five r hr)
    have hp := poly_mono (show r.queries+j+1 ≤ 2 ^ width r by omega)
      (poly_newton X (r.queries+j))
    rw [ite_eq_left rfl, rowRead, mlRead_pad_block _ (width r) _ (fun y hy => by
      simp [column, Nat.not_lt_of_ge hy])]
    congr 1
    rw [← rowOf_spec γ (normKappa γ) (width r) (vanishPoly (r.queries+j) X)
      (mlRead_reaches_poly _ _ _ hk hp) z]
    exact mlRead_congr _ _ _ _ fun y hy => by simp [column, hy]
  · simp only [rowRead, column, h, false_and, ↓reduceIte, mlRead_zero]

theorem silent (r : Row) (hr : r ∈ shippedHidingRows) (γ X : Nat → F)
    (n : Nat) (hk : ∀ t, t < width r → normKappa γ t ≠ 0) (u j : Nat) (hj : j < 5) :
    blockFib γ (normKappa γ) (width r+n) r.queries X (column r γ X u j) = zero := by
  funext p
  unfold blockFib
  split
  · rename_i hi
    change rowRead _ _ _ _ _ _ = (0 : F)
    rw [read_column r hr γ X n hk u j _ hj, vanishPoly_root _ _ (by omega)]
    split <;> grind
  · rfl

/-- Preserve the selected data row through both corrections. Mere existence of
an opening-kernel vector would allow the zero vector for every input. -/
private theorem compensate {KF KS KL KW : Type} {pad row : Nat × Nat → Bool}
    {Fib : Table F → KF → F} {S : Table F → KS → F}
    {LR : Table F → KL → F} {W : Table F → KW → F}
    (hFib : Additive Fib) (hS : Additive S)
    (hWu : VanishesOn (uniform pad row) W)
    (hrows : RowsReachStage row Fib S) (hearly : KernelReachesEarlyKer row Fib S LR W)
    (p : Table F) (hp : Supp pad p) (hf : Fib p = zero) :
    ∃ x, Supp (uniform pad row) x ∧ Fib x = zero ∧ S x = zero ∧ LR x = zero ∧
      ∀ a, row a = false → x a = p a := by
  obtain ⟨e, he, fe, se⟩ := hrows p hf
  have fpe : Fib (add p e) = zero := by rw [hFib p e, hf, fe, add_zero_zero]
  have we : W (add p e) = zero := by
    apply hWu
    intro a ha
    simp only [uniform, Bool.or_eq_false_iff] at ha
    simp [add, hp a ha.1, he a ha.2] <;> grind
  obtain ⟨z, hz, fz, sz, l⟩ := hearly (add p e) we fpe se
  refine ⟨add (add p e) z, ?_, ?_, ?_, l, ?_⟩
  · intro a ha
    simp only [uniform, Bool.or_eq_false_iff] at ha
    simp [add, hp a ha.1, he a ha.2, hz a ha.2] <;> grind
  · rw [hFib _ z, fpe, fz, add_zero_zero]
  · rw [hS _ z, se, sz, add_zero_zero]
  · intro a ha
    simp [add, he a ha, hz a ha] <;> grind

/-- Five additional row reads give a lower triangular matrix. -/
def probes (r : Row) (γ X : Nat → F) (n u : Nat) (x : Nat → Table F) (i j : Nat) :=
  rowRead γ (normKappa γ) (width r+n) (x j) u (X (r.queries+i))

abbrev domain (γ : Nat → F) (D : Nat) (idx : Nat → Nat) :=
  fun i => affinePt γ D (idx i)

theorem five_pivots [DecidableEq F] (h2 : (2 : F) = 0) (r : Row) (hr : r ∈ shippedHidingRows)
    (γ : Nat → F) (D n u : Nat) (hind : Independent γ D) (hs : width r + n ≤ D)
    (idx : Nat → Nat) (hi : ∀ i, i < r.queries + 5 → idx i < 2 ^ D)
    (hd : ∀ i j, i < r.queries + 5 → j < r.queries + 5 → i ≠ j → idx i ≠ idx j)
    (x : Nat → Table F)
    (rowEq : ∀ j, j < 5 → ∀ y, x j (u,y) = column r γ (domain γ D idx) u j (u,y)) :
    (Dsig.Crypto.RowRank.eliminate 5 5 (probes r γ (domain γ D idx) n u x)).2.length = 5 := by
  let X := domain γ D idx
  have hk : ∀ t, t < width r → normKappa γ t ≠ 0 :=
    fun t ht => inv_ne_zero' (basis_norm_ne_zero hind (by omega))
  have read (i j : Nat) (hj : j < 5) :
      probes r γ X n u x i j =
      padFactor (width r) (fun t => normKappa γ t * subspacePoly γ t (X (r.queries+i))) n *
        vanishPoly (r.queries+j) X (X (r.queries+i)) := by
    have e := read_column r hr γ X n hk u j u hj (X (r.queries+i))
    rw [ite_eq_left rfl] at e
    refine Eq.trans ?_ e
    exact mlRead_congr _ _ _ _ fun y _ => rowEq j hj y
  apply triangular_pivots
  · intro i h
    rw [read i i h]
    apply mul_ne_zero' (coset_padFactor_ne_zero h2 hind hs (hi _ (by omega)))
    unfold vanishPoly
    apply pprod_ne_zero
    intro a ha he
    have ne : X (r.queries+i) ≠ X a := affinePt_ne_of_ne γ hind
      (hi _ (by omega)) (hi _ (by omega)) (hd _ _ (by omega) (by omega) (by omega))
    exact ne (by grind)
  · intro i j hij hj
    rw [read i j hj, vanishPoly_root _ _ (Nat.add_lt_add_left hij _)]
    grind

abbrev f0 (r : Row) := r.folds.headD 0
abbrev gamma (r : Row) := twiddleBasis (codeBasis gf64StdBasis (f0 r))

/-- Use the opening's actual folded basis, its pencil test and its early
rank, as in gf64_shipped_maskedKer. Only the first q indices are opened.
The last five are arbitrary fresh indices. No quiet-column or five-pivot
hypothesis enters this result. -/
theorem shipped_columns {KL KW : Type} (r : Row) (hr : r ∈ shippedHidingRows)
    (D n J u : Nat) (hD : D < 64) (hs : f0 r + width r + n ≤ D)
    (hJ : 0 < J) (hu : u < rows r - J)
    (idx : Nat → Nat) (hi : ∀ i, i < r.queries + 5 → idx i < 2 ^ (D-f0 r))
    (hd : ∀ i j, i < r.queries + 5 → j < r.queries + 5 → i ≠ j → idx i ≠ idx j)
    (c0 c1 : Nat → Fin 5 → GF2_64)
    (LR : Table GF2_64 → KL → GF2_64) (W : Table GF2_64 → KW → GF2_64)
    (hw : VanishesOn (uniform (blockPad (width r)) (uniRow (rows r) J)) W)
    (rank : (Dsig.Crypto.RowRank.eliminate (5*(1+1)) (J*1)
      (Dsig.Crypto.RowRank.pencilMat J 1 (fun v => c0 (rows r-J+v)) (fun v => c1 (rows r-J+v)))).2.length
        = 5*(1+1))
    (early : KernelReachesEarlyKer (uniRow (rows r) J)
      (blockFib (gamma r) (normKappa (gamma r)) (width r+n) r.queries (domain (gamma r) (D-f0 r) idx))
      (stage (gamma r) (normKappa (gamma r)) (width r+n) (rows r) c0 c1) LR W) :
    ∃ x : Nat → Table GF2_64,
      (∀ j, j < 5 →
        Supp (uniform (blockPad (width r)) (uniRow (rows r) J)) (x j) ∧
        codeFib gf64StdBasis (f0 r) (width r+n) r.queries D idx (x j) = zero ∧
        stage (gamma r) (normKappa (gamma r)) (width r+n) (rows r) c0 c1 (x j) = zero ∧
        LR (x j) = zero ∧ W (x j) = zero) ∧
      (Dsig.Crypto.RowRank.eliminate 5 5
        (probes r (gamma r) (domain (gamma r) (D-f0 r) idx) n u x)).2.length = 5 := by
  have h2 := gf2_64_two_eq_zero
  have ind := gf64_independent hD
  have hf : f0 r ≤ D := by omega
  obtain ⟨a, ha, eq⟩ := codeBasis_eq_foldedBasis h2 ind (f0 r) hf
  have h0 : foldedBasis gf64StdBasis (f0 r) a 0 ≠ 0 :=
    mul_ne_zero' ha (basis_norm_ne_zero ind (by omega))
  let b := (foldedBasis gf64StdBasis (f0 r) a 0)⁻¹ * a
  have hb := mul_ne_zero' (inv_ne_zero' h0) ha
  have g : gamma r = foldedBasis gf64StdBasis (f0 r) b := by
    unfold gamma
    rw [eq]
    funext t
    simp only [twiddleBasis, b, foldedBasis]
    grind
  have hind : Independent (gamma r) (D-f0 r) := by
    rw [g]
    exact foldedBasis_independent h2 b hb ind hf
  have hk : ∀ t, t < width r+n → normKappa (gamma r) t ≠ 0 :=
    fun t ht => inv_ne_zero' (basis_norm_ne_zero hind (by omega))
  have hdims : 5 ≤ 2 ^ width r - r.queries :=
    of_decide_eq_true (List.all_eq_true.mp shippedHidingRows_pad_null_ge_five r hr)
  have hn : 1 + r.queries ≤ 2 ^ (width r+n) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show width r ≤ width r+n by omega)
    omega
  let X := domain (gamma r) (D-f0 r) idx
  have reach : Reaches (pencil (rows r) J c0) (pencil (rows r) J c1) 1 :=
    Dsig.Crypto.RowRank.reaches_of_rank h2 J 1 hJ _ _ rank
  have stageOk := stage_rowsReach h2 (gamma r) _ (width r+n) hk (rows r) J r.queries 1
    (by omega) hn X (fun i j h i' ne => affinePt_ne_of_ne _ hind
      (hi i (by omega)) (hi j (by omega)) (hd i j (by omega) (by omega) ne)) c0 c1 reach
  have pass (v : Table GF2_64) :
      blockFib (gamma r) (normKappa (gamma r)) (width r+n) r.queries X v = zero →
      codeFib gf64StdBasis (f0 r) (width r+n) r.queries D idx v = zero := by
    unfold X domain
    rw [g]
    exact codeFib_zero h2 gf64StdBasis hf hb (width r+n) r.queries idx v
  have make (j : Nat) (hj : j < 5) := compensate (blockFib_additive _ _ _ _ _)
    (stage_additive _ _ _ _ _ _) hw stageOk early (column r (gamma r) X u j)
    (supported _ _ _ _ _) (silent r hr _ _ _ (fun t ht => hk t (by omega)) _ j hj)
  let x : Nat → Table GF2_64 := fun j => if h : j < 5 then Classical.choose (make j h) else zero
  refine ⟨x, ?_, five_pivots h2 r hr _ _ n u hind (by omega) idx hi hd x ?_⟩
  · intro j hj
    simp only [x, dite_eq_left hj]
    obtain ⟨sup, fib, st, lr, _⟩ := Classical.choose_spec (make j hj)
    exact ⟨sup, pass _ fib, st, lr, hw _ sup⟩
  · intro j hj y
    rw [show x j = Classical.choose (make j hj) by simp [x, hj]]
    exact (Classical.choose_spec (make j hj)).2.2.2.2 (u,y) (by simp [uniRow, Nat.not_le_of_lt hu])

#assert_std_axioms triangular_pivots read_column silent five_pivots shipped_columns
end Dsig.Crypto.UniformZkWholeProofHvzk.PadRows
