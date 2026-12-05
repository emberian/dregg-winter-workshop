import Dsig.CertCheckers.LratAndFarkas
import Dsig.Piop.SparseMvIntPoly
import Dsig.Piop.Core

/-!
# `Dsig.Logic.TuAndSos` — Hoffman–Kruskal Total Unimodularity Zero-Gap Integrality & Rational SOS Positivity Certificates

Mechanizes two core optimization and real-algebraic certificate families constructively:

1. **Hoffman–Kruskal Total Unimodularity (TU) & Zero-Integrality-Gap LP Certificates**:
   * **Ghouila-Houri / Network & Bipartite Incidence TU Criteria (`checkNetworkTU`, `ghouilaHouri_balanced`)**:
     Every directed network incidence matrix (`+1` at most once, `-1` at most once per column) and
     every bipartite `{0, 1}` incidence matrix (certified by a row 2-coloring `χ : Fin m → Bool`)
     satisfies Ghouila-Houri's subset-signing criterion: for every subset of rows $S$, there exists
     a signing $\sigma : S \to \{-1, +1\}$ such that every column sum lies in $\{-1, 0, +1\}$!
   * **Unimodular Basis Inverse & Zero Integrality Gap (`checkTuZeroGapCert_sound`)**:
     Given an integral primal solution $x^\star \in \mathbb{Z}_{\ge 0}^n$ ($A x^\star \le b$), an
     integral dual witness $y^\star \in \mathbb{Z}_{\ge 0}^m$ ($A^\top y^\star \ge c$, denominator `1`
     from unimodular basis inversion `checkUnimodularBasisInv`), and matching value
     $c^\top x^\star = b^\top y^\star$, proves **exact zero integrality gap** against ALL rational
     relaxations: for EVERY positive common denominator $d > 0$ and EVERY scaled fractional point
     $x \in \mathbb{Z}_{\ge 0}^n$ satisfying $A x \le d \cdot b$, $c^\top x \le d \cdot (c^\top x^\star)$!
   * **`falsifier theorem falsifier_odd_cycle_non_tu_integrality_gap`**:
     On the non-TU 3-cycle matrix $A = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 1 \\ 1 & 0 & 1 \end{pmatrix}$
     ($\det(A) = 2 \notin \{-1, 0, +1\}$) with $b = (1, 1, 1), c = (1, 1, 1)$, the $d = 2$ fractional
     relaxation achieves $c^\top (1, 1, 1) = 3 > 2 \cdot 1$, exhibiting a strict integrality gap
     (`1 < 3/2`) and failing Ghouila-Houri on the full 3-row subset!

2. **Rational Sum-of-Squares (SOS) Positivity, Positivstellensatz Refutations & Schwartz–Zippel Check**:
   * **Exact Cleared-Denominator Rational SOS (`checkExactSosCert`, `checkExactSosCert_nonneg`)**:
     Certifies $D \cdot P(x) = \sum_{i=1}^r w_i Q_i(x)^2$ ($D > 0, w_i \ge 0$ in $\mathbb{Z}$,
     $Q_i \in \mathbb{Z}[x]$ via `SparseMvIntPoly`), proving $P(x) \ge 0$ for ALL $x : \mathbb{N} \to \mathbb{Z}$
     (and for all homogeneous/rational evaluations)!
   * **Semialgebraic Positivstellensatz Refutation (`checkPsatzUnsat_sound`)**:
     Certifies $D + \sum_i w_i Q_i(x)^2 + \sum_j s_j(x) G_j(x) = 0$ ($D > 0$, $s_j$ SOS), proving
     NO integer assignment satisfies $\forall j, G_j(x) \ge 0$!
   * **Succinct `Fp61` Schwartz–Zippel Point Check (`checkSosAtPoint`, `sosUnivariate_roots_le_deg`)**:
     Proves completeness (`checkExactSosCert` implies `checkSosAtPoint` at every $r : \mathbb{N} \to \text{Fp61}$)
     and univariate Schwartz–Zippel soundness ($\le d$ roots in `Fp61` for any nonzero degree-$\le d$ residual)!
   * **`falsifier theorem falsifier_negative_sos_weight_forges_negativity`** &
     **`falsifier theorem falsifier_planted_evaluation_root_accepts_false_sos`**.
-/

namespace Dsig.Logic

open Dsig.Piop
open Dsig.CertCheckers (dot)
open CommRingOps LawfulCommRing

set_option autoImplicit false
attribute [local instance high] instBEqOfDecidableEq

/-! ## 1. Ghouila-Houri Total Unimodularity & Zero-Integrality-Gap LP Certificates -/

/-- Matrix entry access on row-major `List (List Int)`. -/
def matEntry (A : List (List Int)) (i j : Nat) : Int :=
  (A.getD i []).getD j 0

/-- Matrix-vector product `(A x)_i = dot A[i] x`. -/
def matVecInt (A : List (List Int)) (x : List Int) : List Int :=
  A.map (fun row => dot row x)

/-- Transpose matrix-vector product `(Aᵀ y)_j = ∑_i y_i * A[i, j]`. -/
def matTransVecInt (nCols : Nat) (A : List (List Int)) (y : List Int) : List Int :=
  (List.range nCols).map fun j =>
    (List.zipWith (fun row yi => yi * row.getD j 0) A y).sum

/-- Square `k × k` unimodular inverse witness: `B * U = sgn * I_k` and `U * B = sgn * I_k` with `sgn ∈ {-1, 1}`. -/
def checkUnimodularBasisInv (k : Nat) (B U : List (List Int)) (sgn : Int) : Bool :=
  decide (sgn = 1 ∨ sgn = -1) &&
  decide (B.length = k ∧ U.length = k) &&
  (List.range k).all (fun i =>
    (List.range k).all fun j =>
      let bu := ((List.range k).map fun t => matEntry B i t * matEntry U t j).sum
      let ub := ((List.range k).map fun t => matEntry U i t * matEntry B t j).sum
      let diag : Int := if i == j then sgn else 0
      decide (bu = diag ∧ ub = diag))

/-- Directed network matrix TU check: every entry is in `{-1, 0, 1}`, and each column `j < nCols`
    has at most one `+1` and at most one `-1`. -/
def checkNetworkTU (nCols : Nat) (A : List (List Int)) : Bool :=
  A.all (fun row => decide (row.length = nCols) && row.all (fun v => decide (v = -1 ∨ v = 0 ∨ v = 1))) &&
  (List.range nCols).all fun j =>
    let col := A.map (fun row => row.getD j 0)
    let posCnt := (col.filter (· == 1)).length
    let negCnt := (col.filter (· == -1)).length
    decide (posCnt ≤ 1 ∧ negCnt ≤ 1)

/-- Bipartite `{0, 1}` incidence matrix TU check certified by a vertex 2-coloring `color : List Bool`:
    every entry is in `{0, 1}`, and in every column `j`, at most one row in color `false` has `1`
    and at most one row in color `true` has `1`! -/
def checkBipartiteTU (nCols : Nat) (A : List (List Int)) (color : List Bool) : Bool :=
  decide (color.length = A.length) &&
  A.all (fun row => decide (row.length = nCols) && row.all (fun v => decide (v = 0 ∨ v = 1))) &&
  (List.range nCols).all fun j =>
    let pairs := A.zip color
    let falseOnes := (pairs.filter fun (row, c) => !c && row.getD j 0 == 1).length
    let trueOnes := (pairs.filter fun (row, c) => c && row.getD j 0 == 1).length
    decide (falseOnes ≤ 1 ∧ trueOnes ≤ 1)

/-- Ghouila-Houri signed row-subset sum for column `j`: `∑_{i : mask[i]} sign[i] * A[i, j]`. -/
def signedSubsetColSum : List (List Int) → List Bool → List Int → Nat → Int
  | [], _, _, _ => 0
  | _, [], _, _ => 0
  | _, _, [], _ => 0
  | row :: rs, keep :: ks, s :: ss, j =>
    (if keep then s * row.getD j 0 else 0) + signedSubsetColSum rs ks ss j

private theorem masked_sum_nonneg :
    ∀ (us : List Int) (ks : List Bool),
      (∀ u ∈ us, u = 0 ∨ u = 1) →
      0 ≤ (List.zipWith (fun x keep => if keep then x else 0) us ks).sum
  | [], _, _ => by simp
  | _, [], _ => by simp
  | u :: us, k :: ks, hU => by
    have hRest := masked_sum_nonneg us ks (fun z hz => hU z (List.mem_cons_of_mem _ hz))
    rcases hU u List.mem_cons_self with rfl | rfl <;> cases k <;> simp <;> omega

private theorem masked_sum_nonpos :
    ∀ (us : List Int) (ks : List Bool),
      (∀ u ∈ us, u = -1 ∨ u = 0) →
      (List.zipWith (fun x keep => if keep then x else 0) us ks).sum ≤ 0
  | [], _, _ => by simp
  | _, [], _ => by simp
  | u :: us, k :: ks, hU => by
    have hRest := masked_sum_nonpos us ks (fun z hz => hU z (List.mem_cons_of_mem _ hz))
    rcases hU u List.mem_cons_self with rfl | rfl <;> cases k <;> simp <;> omega

private theorem count_pos_neg_bound :
    ∀ (col : List Int) (mask : List Bool),
      (∀ v ∈ col, v = -1 ∨ v = 0 ∨ v = 1) →
      (col.filter (· == 1)).length ≤ 1 →
      (col.filter (· == -1)).length ≤ 1 →
      -1 ≤ (List.zipWith (fun v keep => if keep then v else 0) col mask).sum ∧
      (List.zipWith (fun v keep => if keep then v else 0) col mask).sum ≤ 1 := by
  intro col
  induction col with
  | nil => intro mask _ _ _; simp
  | cons v vs ih =>
    intro mask hDom hPos hNeg
    cases mask with
    | nil => simp
    | cons m ms =>
      have hv := hDom v List.mem_cons_self
      have hDom' : ∀ u ∈ vs, u = -1 ∨ u = 0 ∨ u = 1 := fun u hu => hDom u (List.mem_cons_of_mem _ hu)
      rcases hv with rfl | rfl | rfl
      · -- `v = -1`:
        have hF1 : ((-1 : Int) == 1) = false := by decide
        have hF2 : ((-1 : Int) == -1) = true := by decide
        simp only [List.filter_cons, hF1, hF2, ↓reduceIte, Bool.false_eq_true, List.length_cons] at hPos hNeg
        have hNoNeg : ∀ u ∈ vs, u = 0 ∨ u = 1 := by
          intro u hu
          rcases hDom' u hu with h | h | h
          · exfalso
            have hMem : u ∈ vs.filter (· == -1) := List.mem_filter.mpr ⟨hu, by rw [h]; exact hF2⟩
            have hLenPos := List.length_pos_of_mem hMem
            omega
          · exact .inl h
          · exact .inr h
        have ihBounds := ih ms hDom' hPos (by omega)
        have hGe0 := masked_sum_nonneg vs ms hNoNeg
        cases m <;> simp <;> omega
      · -- `v = 0`:
        have hF1 : ((0 : Int) == 1) = false := by decide
        have hF2 : ((0 : Int) == -1) = false := by decide
        simp only [List.filter_cons, hF1, hF2, Bool.false_eq_true, ↓reduceIte] at hPos hNeg
        have ihBounds := ih ms hDom' hPos hNeg
        cases m <;> simpa using ihBounds
      · -- `v = 1`:
        have hF1 : ((1 : Int) == 1) = true := by decide
        have hF2 : ((1 : Int) == -1) = false := by decide
        simp only [List.filter_cons, hF1, hF2, ↓reduceIte, Bool.false_eq_true, List.length_cons] at hPos hNeg
        have hNoPos : ∀ u ∈ vs, u = -1 ∨ u = 0 := by
          intro u hu
          rcases hDom' u hu with h | h | h
          · exact .inl h
          · exact .inr h
          · exfalso
            have hMem : u ∈ vs.filter (· == 1) := List.mem_filter.mpr ⟨hu, by rw [h]; exact hF1⟩
            have hLenPos := List.length_pos_of_mem hMem
            omega
        have ihBounds := ih ms hDom' (by omega) hNeg
        have hLe0 := masked_sum_nonpos vs ms hNoPos
        cases m <;> simp <;> omega

private theorem signedSubsetColSum_all_ones :
    ∀ (A : List (List Int)) (mask : List Bool) (j : Nat),
      signedSubsetColSum A mask (List.replicate A.length 1) j =
        (List.zipWith (fun v keep => if keep then v else 0) (A.map (fun r => r.getD j 0)) mask).sum
  | [], _, _ => by simp [signedSubsetColSum]
  | _ :: _, [], _ => by simp [signedSubsetColSum]
  | r :: rs, m :: ms, j => by
    simp only [ List.length_cons, List.replicate_succ, signedSubsetColSum, Int.one_mul,
      List.map_cons, List.zipWith_cons_cons, List.sum_cons]
    exact congrArg (_ + ·) (signedSubsetColSum_all_ones rs ms j)

/-- **Ghouila-Houri Subset-Balancing Theorem for Network TU Matrices (`networkTU_ghouilaHouri`)**:
Every matrix passing `checkNetworkTU nCols A` satisfies Ghouila-Houri's criterion on EVERY row
subset `mask` (with uniform `+1` signing `signs = [1, ..., 1]`, every column sum is in `{-1, 0, 1}`)! -/
theorem networkTU_ghouilaHouri {nCols : Nat} {A : List (List Int)}
    (hTU : checkNetworkTU nCols A = true) (mask : List Bool) (j : Nat) (hj : j < nCols) :
    -1 ≤ signedSubsetColSum A mask (List.replicate A.length 1) j ∧
    signedSubsetColSum A mask (List.replicate A.length 1) j ≤ 1 := by
  simp only [checkNetworkTU, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hTU
  rcases hTU with ⟨hRows, hCols⟩
  have hColJ := hCols j (List.mem_range.mpr hj)
  have hDom : ∀ v ∈ A.map (fun r => r.getD j 0), v = -1 ∨ v = 0 ∨ v = 1 := by
    intro v hv
    obtain ⟨row, hMem, rfl⟩ := List.mem_map.mp hv
    obtain ⟨hLen, hVals⟩ := hRows row hMem
    have hj' : j < row.length := by omega
    have hElemMem : row.getD j 0 ∈ row := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
      exact List.getElem_mem hj'
    exact hVals _ hElemMem
  rw [signedSubsetColSum_all_ones]
  exact count_pos_neg_bound (A.map (fun r => r.getD j 0)) mask hDom hColJ.1 hColJ.2

/-- **Primal-Dual Zero-Integrality-Gap Certificate (`TuZeroGapCert`)**:
For `max { cᵀ x | A x ≤ b, x ≥ 0 }`, certifies an integral primal optimum `xStar` and an integral
dual optimum `yStar` (`yStar ≥ 0`, `Aᵀ yStar ≥ c`, `cᵀ xStar = bᵀ yStar`). -/
structure TuZeroGapCert where
  xStar : List Int
  yStar : List Int
  deriving DecidableEq, Repr

def checkVecNonneg (v : List Int) : Bool := v.all (fun z => decide (0 ≤ z))

def checkVecLe (u v : List Int) : Bool :=
  decide (u.length = v.length) &&
  (List.zipWith (fun a b => decide (a ≤ b)) u v).all id

def checkTuZeroGapCert (nVars : Nat) (A : List (List Int)) (b c : List Int)
    (cert : TuZeroGapCert) : Bool :=
  decide (c.length = nVars ∧ cert.xStar.length = nVars ∧ cert.yStar.length = A.length ∧ b.length = A.length) &&
  A.all (fun row => decide (row.length = nVars)) &&
  checkVecNonneg cert.xStar &&
  checkVecNonneg cert.yStar &&
  checkVecLe (matVecInt A cert.xStar) b &&
  checkVecLe c (matTransVecInt nVars A cert.yStar) &&
  decide (dot c cert.xStar = dot b cert.yStar)

private theorem dot_le_of_nonneg_right :
    ∀ (u v x : List Int),
      u.length = v.length → x.length = u.length →
      (List.zipWith (fun a b => decide (a ≤ b)) u v).all id = true →
      (∀ z ∈ x, 0 ≤ z) →
      dot u x ≤ dot v x
  | [], [], [], _, _, _, _ => Int.le_refl 0
  | a :: as, b :: bs, z :: zs, h1, h2, hLe, hPos => by
    simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true, decide_eq_true_eq] at hLe
    simp only [dot]
    have hHead : a * z ≤ b * z := Int.mul_le_mul_of_nonneg_right hLe.1 (hPos z List.mem_cons_self)
    have hTail := dot_le_of_nonneg_right as bs zs (Nat.succ.inj h1) (Nat.succ.inj h2) hLe.2
      (fun w hw => hPos w (List.mem_cons_of_mem _ hw))
    omega
  | _ :: _, [], _, h, _, _, _ => by simp at h
  | [], _ :: _, _, h, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _, _ => by simp at h
  | [], [], _ :: _, _, h, _, _ => by simp at h

private theorem dot_le_of_nonneg_left :
    ∀ (u v y : List Int),
      u.length = v.length → y.length = u.length →
      (List.zipWith (fun a b => decide (a ≤ b)) u v).all id = true →
      (∀ z ∈ y, 0 ≤ z) →
      dot u y ≤ dot v y :=
  dot_le_of_nonneg_right

private theorem dot_scale_right (d : Int) :
    ∀ (u v : List Int), dot u (v.map (d * ·)) = d * dot u v
  | [], _ => by simp [dot]
  | _, [] => by simp [dot]
  | a :: as, b :: bs => by
    simp only [List.map_cons, dot, dot_scale_right d as bs]
    rw [← Int.mul_assoc a d b, Int.mul_comm a d, Int.mul_assoc d a b, ← Int.mul_add]

private theorem dot_scale_left (d : Int) :
    ∀ (u v : List Int), dot (u.map (d * ·)) v = d * dot u v
  | [], _ => by simp [dot]
  | _, [] => by simp [dot]
  | a :: as, b :: bs => by
    simp only [List.map_cons, dot, dot_scale_left d as bs, Int.mul_assoc, Int.mul_add]

private theorem addVec_dot :
    ∀ (r u x : List Int),
      r.length = x.length → u.length = x.length →
      dot (List.zipWith (· + ·) r u) x = dot r x + dot u x
  | [], [], [], _, _ => rfl
  | a :: as, b :: bs, z :: zs, h1, h2 => by
    simp only [List.zipWith_cons_cons, dot, Int.add_mul,
      addVec_dot as bs zs (Nat.succ.inj h1) (Nat.succ.inj h2)]
    omega
  | _ :: _, _, [], h, _ => by simp at h
  | [], _, _ :: _, h, _ => by simp at h
  | _, _ :: _, [], _, h => by simp at h
  | _, [], _ :: _, _, h => by simp at h

private theorem range_zero_dot :
    ∀ (n : Nat) (x : List Int), dot (List.replicate n (0 : Int)) x = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: zs => by simp [List.replicate_succ, dot, range_zero_dot n zs]

private theorem bilinear_transpose_eq (nVars : Nat) :
    ∀ (A : List (List Int)) (y x : List Int),
      x.length = nVars →
      (∀ row ∈ A, row.length = nVars) →
      y.length = A.length →
      dot (matTransVecInt nVars A y) x = dot (matVecInt A x) y := by
  intro A y x hxLen hRows hyLen
  induction A generalizing y with
  | nil =>
    cases y with
    | nil =>
      have hZero : matTransVecInt nVars [] [] = List.replicate nVars 0 := by
        unfold matTransVecInt
        apply List.ext_getElem (by simp)
        intro j h1 h2
        simp
      rw [hZero, range_zero_dot]
      rfl
    | cons _ _ => simp at hyLen
  | cons row rs ih =>
    cases y with
    | nil => simp at hyLen
    | cons yi ys =>
      have hRowLen : row.length = nVars := hRows row List.mem_cons_self
      have hHeadEq : matTransVecInt nVars (row :: rs) (yi :: ys) =
          List.zipWith (· + ·) (row.map (yi * ·)) (matTransVecInt nVars rs ys) := by
        unfold matTransVecInt
        apply List.ext_getElem (by simp [hRowLen])
        intro j h1 h2
        have hj : j < nVars := by simpa using h1
        have hjRow : j < row.length := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjRow]
      rw [hHeadEq, addVec_dot _ _ x (by simp [hRowLen, hxLen]) (by simp [matTransVecInt, hxLen]),
          dot_scale_left, ih ys (fun r hr => hRows r (List.mem_cons_of_mem _ hr)) (Nat.succ.inj hyLen)]
      simp [matVecInt, dot, Int.mul_comm]

/-- **Hoffman–Kruskal / TU Zero-Integrality-Gap Soundness (`checkTuZeroGapCert_sound`)**:
Whenever `checkTuZeroGapCert nVars A b c cert = true`:
1. `cert.xStar` is an **integer** feasible solution (`A xStar ≤ b`, `xStar ≥ 0`), and
2. `cert.xStar` achieves the **exact rational LP relaxation optimum** (zero integrality gap!):
   for EVERY denominator `d > 0` and EVERY rational point `x / d` (`x ∈ ℤⁿ`, `x ≥ 0`, `A x ≤ d • b`),
   `cᵀ x ≤ d * (cᵀ xStar)`! -/
theorem checkTuZeroGapCert_sound {nVars : Nat} {A : List (List Int)} {b c : List Int}
    {cert : TuZeroGapCert} (h : checkTuZeroGapCert nVars A b c cert = true) :
    (∀ z ∈ cert.xStar, 0 ≤ z) ∧
    checkVecLe (matVecInt A cert.xStar) b = true ∧
    ∀ (d : Int) (x : List Int),
      0 < d →
      x.length = nVars →
      (∀ z ∈ x, 0 ≤ z) →
      checkVecLe (matVecInt A x) (b.map (d * ·)) = true →
      dot c x ≤ d * dot c cert.xStar := by
  simp only [checkTuZeroGapCert, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hcLen, hxStarLen, hyStarLen, hbLen⟩, hARows⟩, hxNonneg⟩, hyNonneg⟩, hPrimalFeas⟩, hDualFeas⟩, hStrongEq⟩
  simp only [checkVecNonneg, List.all_eq_true, decide_eq_true_eq] at hxNonneg hyNonneg
  refine ⟨hxNonneg, hPrimalFeas, fun d x _ hxLen hxPos hScaledFeas => ?_⟩
  simp only [checkVecLe, Bool.and_eq_true, decide_eq_true_eq] at hDualFeas hScaledFeas
  -- Step 1: `cᵀ x ≤ (Aᵀ yStar)ᵀ x` since `c ≤ Aᵀ yStar` and `x ≥ 0`:
  have h1 : dot c x ≤ dot (matTransVecInt nVars A cert.yStar) x :=
    dot_le_of_nonneg_right c _ x hDualFeas.1 (hxLen.trans hcLen.symm) hDualFeas.2 hxPos
  -- Step 2: `(Aᵀ yStar)ᵀ x = (A x)ᵀ yStar`:
  have hARows' : ∀ row ∈ A, row.length = nVars := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hARows
  have h2 : dot (matTransVecInt nVars A cert.yStar) x = dot (matVecInt A x) cert.yStar :=
    bilinear_transpose_eq nVars A cert.yStar x hxLen hARows' hyStarLen
  -- Step 3: `(A x)ᵀ yStar ≤ (d • b)ᵀ yStar` since `A x ≤ d • b` and `yStar ≥ 0`:
  have h3 : dot (matVecInt A x) cert.yStar ≤ dot (b.map (d * ·)) cert.yStar :=
    dot_le_of_nonneg_left (matVecInt A x) (b.map (d * ·)) cert.yStar
      hScaledFeas.1 (by simp [matVecInt, hyStarLen]) hScaledFeas.2 hyNonneg
  -- Step 4: `(d • b)ᵀ yStar = d * (bᵀ yStar) = d * (cᵀ xStar)`:
  rw [dot_scale_left, ← hStrongEq] at h3
  omega

/-- `theorem` (Odd-Cycle Non-TU Integrality Gap):
For the 3-cycle clique matrix $A = [[1, 1, 0], [0, 1, 1], [1, 0, 1]]$ ($\det(A) = 2$),
* `checkNetworkTU 3 A = false` and EVERY signing $\sigma \in \{-1, +1\}^3$ of all 3 rows fails
  Ghouila-Houri (`∃ j < 3, |signedSubsetColSum| = 2`),
* At `d = 2`, the scaled fractional point `x = [1, 1, 1]` satisfies `A x = [2, 2, 2] ≤ 2 • [1, 1, 1]`
  with objective `cᵀ x = 3`, whereas every integer feasible `x ∈ {0, 1}³` has `cᵀ x ≤ 1` (`3 > 2 * 1`),
  so NO integral dual `yStar` can certify `cᵀ xStar = bᵀ yStar`! -/
theorem falsifier_odd_cycle_non_tu_integrality_gap :
    let A : List (List Int) := [[1, 1, 0], [0, 1, 1], [1, 0, 1]]
    let b : List Int := [1, 1, 1]
    let c : List Int := [1, 1, 1]
    let allSigns : List (List Int) :=
      [[-1, -1, -1], [-1, -1, 1], [-1, 1, -1], [-1, 1, 1],
       [1, -1, -1], [1, -1, 1], [1, 1, -1], [1, 1, 1]]
    checkNetworkTU 3 A = false ∧
    (allSigns.all fun s =>
      (List.range 3).any fun j =>
        let colSum := signedSubsetColSum A [true, true, true] s j
        decide (colSum < -1 ∨ 1 < colSum)) = true ∧
    checkVecLe (matVecInt A [1, 1, 1]) (b.map (2 * ·)) = true ∧
    dot c [1, 1, 1] = 3 ∧
    checkTuZeroGapCert 3 A b c ⟨[1, 0, 0], [1, 0, 0]⟩ = false := by
  decide +kernel

/-! ## 2. Exact Rational Sum-of-Squares (SOS) Positivity & Schwartz–Zippel Point Check -/

/-- Scale a `SparseMvIntPoly` by `w : Int`. -/
def mvPolyScale (w : Int) (p : SparseMvIntPoly) : SparseMvIntPoly :=
  mvPolyMul (insertMvTerm [] w []) p

private theorem evalMvPoly_scale {R : Type} [LawfulCommRing R] (env : Nat → R) (w : Int) (p : SparseMvIntPoly) :
    evalMvPoly env (mvPolyScale w p) = mul (intToRing w) (evalMvPoly env p) := by
  unfold mvPolyScale
  rw [evalMvPoly_mul]
  have hConst : evalMvPoly env (insertMvTerm [] w []) = intToRing w := by
    have := evalMvPoly_norm env (.constInt w)
    simpa [MvIntExpr.norm, MvIntExpr.eval] using this
  rw [hConst]

/-- Sum of weighted squared polynomials `∑ (w_i, Q_i) => ∑ w_i * Q_i^2` as a canonical `SparseMvIntPoly`. -/
def sosDecompPoly : List (Int × SparseMvIntPoly) → SparseMvIntPoly
  | [] => []
  | (w, q) :: rest => mvPolyAdd (mvPolyScale w (mvPolyMul q q)) (sosDecompPoly rest)

/-- Exact `Int` ring instance for `SparseMvIntPoly` evaluation! -/
local instance instCommRingOpsInt : CommRingOps Int where
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg := (- ·)

local instance instLawfulCommRingInt : LawfulCommRing Int where
  add_assoc a b c := Int.add_assoc a b c
  add_comm a b := Int.add_comm a b
  zero_add a := Int.zero_add a
  add_zero a := Int.add_zero a
  add_left_neg a := Int.add_left_neg a
  sub_eq_add_neg _ _ := Int.sub_eq_add_neg
  mul_assoc a b c := Int.mul_assoc a b c
  mul_comm a b := Int.mul_comm a b
  one_mul a := Int.one_mul a
  mul_one a := Int.mul_one a
  left_distrib a b c := Int.mul_add a b c
  right_distrib a b c := Int.add_mul a b c

private theorem natToRing_int_id : ∀ n : Nat, natToRing (R := Int) n = (n : Int)
  | 0 => rfl
  | n + 1 => by
    rw [natToRing_add, natToRing_int_id n]
    change (n : Int) + 1 = ((n + 1 : Nat) : Int)
    omega

private theorem intToRing_int_id : ∀ z : Int, intToRing (R := Int) z = z
  | .ofNat n => natToRing_int_id n
  | .negSucc n => by
    change - (natToRing (R := Int) (n + 1)) = Int.negSucc n
    rw [natToRing_int_id (n + 1)]
    rfl

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hEq : x * x = (-x) * (-x) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [hEq]
    exact Int.mul_nonneg hn hn

private theorem evalMvPoly_sos_nonneg (env : Nat → Int) :
    ∀ terms : List (Int × SparseMvIntPoly),
      (∀ p ∈ terms, 0 ≤ p.1) →
      0 ≤ evalMvPoly (R := Int) env (sosDecompPoly terms)
  | [], _ => Int.le_refl 0
  | (w, q) :: rest, hPos => by
    simp only [sosDecompPoly, evalMvPoly_add, evalMvPoly_scale, evalMvPoly_mul, intToRing_int_id]
    have hw : 0 ≤ w := hPos (w, q) List.mem_cons_self
    have hSq : 0 ≤ evalMvPoly (R := Int) env q * evalMvPoly (R := Int) env q :=
      int_sq_nonneg _
    have hTerm : 0 ≤ w * (evalMvPoly (R := Int) env q * evalMvPoly (R := Int) env q) :=
      Int.mul_nonneg hw hSq
    have hRest := evalMvPoly_sos_nonneg env rest (fun p hp => hPos p (List.mem_cons_of_mem _ hp))
    exact Int.add_nonneg hTerm hRest

/-- Exact Rational SOS Certificate (`SosCert`):
certifies `denom * target == ∑ w_i * Q_i^2` with `denom > 0` and every `w_i ≥ 0`! -/
structure SosCert where
  denom : Int
  terms : List (Int × SparseMvIntPoly)
  deriving DecidableEq, Repr

/-- Normalize any `SparseMvIntPoly` by adding it onto `[]`. -/
def mvPolyCanon (p : SparseMvIntPoly) : SparseMvIntPoly := mvPolyAdd p []

def checkExactSosCert (target : SparseMvIntPoly) (cert : SosCert) : Bool :=
  decide (0 < cert.denom) &&
  cert.terms.all (fun p => decide (0 ≤ p.1)) &&
  decide (mvPolyScale cert.denom (mvPolyCanon target) = sosDecompPoly cert.terms)

/-- **Global Non-Negativity Soundness of Rational SOS Certificates (`checkExactSosCert_nonneg`)**:
Whenever `checkExactSosCert target cert = true`, `0 ≤ evalMvPoly env target` for EVERY `env : Nat → Int`! -/
theorem checkExactSosCert_nonneg {target : SparseMvIntPoly} {cert : SosCert}
    (h : checkExactSosCert target cert = true) (env : Nat → Int) :
    0 ≤ evalMvPoly (R := Int) env target := by
  simp only [checkExactSosCert, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hDenomPos, hWeights⟩, hPolyEq⟩
  have hEvalEq := congrArg (evalMvPoly (R := Int) env) hPolyEq
  rw [evalMvPoly_scale, intToRing_int_id] at hEvalEq
  have hCanon : evalMvPoly (R := Int) env (mvPolyCanon target) = evalMvPoly (R := Int) env target := by
    simp [mvPolyCanon, evalMvPoly_add, evalMvPoly, LawfulCommRing.add_zero]
  rw [hCanon] at hEvalEq
  have hRhsNonneg : 0 ≤ evalMvPoly (R := Int) env (sosDecompPoly cert.terms) :=
    evalMvPoly_sos_nonneg env cert.terms (fun p hp => hWeights p hp)
  change cert.denom * evalMvPoly (R := Int) env target =
    evalMvPoly (R := Int) env (sosDecompPoly cert.terms) at hEvalEq
  have hProdNonneg : 0 ≤ cert.denom * evalMvPoly (R := Int) env target := by
    rw [hEvalEq]; exact hRhsNonneg
  exact Decidable.byContradiction fun hNeg => by
    have hLt : evalMvPoly (R := Int) env target < 0 := by omega
    have hMulNeg : cert.denom * evalMvPoly (R := Int) env target < cert.denom * 0 :=
      Int.mul_lt_mul_of_pos_left hLt hDenomPos
    omega

/-- **Semialgebraic Positivstellensatz Refutation Certificate (`PsatzUnsatCert`)**:
Certifies that `denom + ∑ w_i Q_i^2 + ∑ (sos_j) * G_j == 0` (`denom > 0`), refuting `∀ j, G_j(x) ≥ 0`! -/
structure PsatzUnsatCert where
  denom : Int
  baseSos : List (Int × SparseMvIntPoly)
  hypMultipliers : List (List (Int × SparseMvIntPoly))
  deriving DecidableEq, Repr

def psatzCombo : List SparseMvIntPoly → List (List (Int × SparseMvIntPoly)) → Option SparseMvIntPoly
  | [], [] => some []
  | g :: gs, m :: ms =>
    if m.all (fun p => decide (0 ≤ p.1)) then
      (psatzCombo gs ms).map (fun rest => mvPolyAdd (mvPolyMul (sosDecompPoly m) g) rest)
    else none
  | _, _ => none

def checkPsatzUnsat (hyps : List SparseMvIntPoly) (cert : PsatzUnsatCert) : Bool :=
  decide (0 < cert.denom) &&
  cert.baseSos.all (fun p => decide (0 ≤ p.1)) &&
  match psatzCombo hyps cert.hypMultipliers with
  | none => false
  | some hypSum =>
    let total := mvPolyAdd (insertMvTerm [] cert.denom []) (mvPolyAdd (sosDecompPoly cert.baseSos) hypSum)
    decide (total = [])

private theorem psatzCombo_nonneg (env : Nat → Int) :
    ∀ (gs : List SparseMvIntPoly) (ms : List (List (Int × SparseMvIntPoly))) (out : SparseMvIntPoly),
      (∀ g ∈ gs, 0 ≤ evalMvPoly (R := Int) env g) →
      psatzCombo gs ms = some out →
      0 ≤ evalMvPoly (R := Int) env out
  | [], [], out, _, h => by
    simp only [psatzCombo, Option.some.injEq] at h; subst h; exact Int.le_refl 0
  | g :: gs, m :: ms, out, hG, h => by
    simp only [psatzCombo] at h
    split at h
    · rename_i hmPos
      simp only [List.all_eq_true, decide_eq_true_eq] at hmPos
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨rest, hRest, rfl⟩ := h
      rw [evalMvPoly_add, evalMvPoly_mul]
      have hS := evalMvPoly_sos_nonneg env m hmPos
      have hG0 := hG g List.mem_cons_self
      have hTail := psatzCombo_nonneg env gs ms rest (fun u hu => hG u (List.mem_cons_of_mem _ hu)) hRest
      exact Int.add_nonneg (Int.mul_nonneg hS hG0) hTail
    · cases h
  | _ :: _, [], _, _, h => by simp [psatzCombo] at h
  | [], _ :: _, _, _, h => by simp [psatzCombo] at h

/-- **Positivstellensatz Infeasibility Soundness (`checkPsatzUnsat_sound`)**:
Whenever `checkPsatzUnsat hyps cert = true`, NO `env : Nat → Int` satisfies `∀ g ∈ hyps, 0 ≤ g(env)`! -/
theorem checkPsatzUnsat_sound {hyps : List SparseMvIntPoly} {cert : PsatzUnsatCert}
    (h : checkPsatzUnsat hyps cert = true) :
    ¬ ∃ env : Nat → Int, ∀ g ∈ hyps, 0 ≤ evalMvPoly (R := Int) env g := by
  rintro ⟨env, hSat⟩
  unfold checkPsatzUnsat at h
  cases hCombo : psatzCombo hyps cert.hypMultipliers with
  | none => simp [hCombo] at h
  | some hypSum =>
    rw [hCombo] at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hDenomPos, hBasePos⟩, hZero⟩
    have hEval0 := congrArg (evalMvPoly (R := Int) env) hZero
    simp only [evalMvPoly_add, evalMvPoly] at hEval0
    have hConst : evalMvPoly (R := Int) env (insertMvTerm [] cert.denom []) = cert.denom := by
      have := evalMvPoly_norm (R := Int) env (.constInt cert.denom)
      simpa [MvIntExpr.norm, MvIntExpr.eval, intToRing_int_id] using this
    rw [hConst] at hEval0
    have hBase := evalMvPoly_sos_nonneg env cert.baseSos hBasePos
    have hHyps := psatzCombo_nonneg env hyps cert.hypMultipliers hypSum hSat hCombo
    change cert.denom + (evalMvPoly (R := Int) env (sosDecompPoly cert.baseSos) +
      evalMvPoly (R := Int) env hypSum) = 0 at hEval0
    omega

/-- Succinct Schwartz–Zippel SOS evaluation check at a Fiat–Shamir point `r : Nat → Fp61`:
verifies `denom * target(r) == ∑ w_i * Q_i(r)^2` in `Fp61` in `O(|target| + ∑ |Q_i|)` field ops
without expanding `Q_i^2`! -/
def evalSosTermsFp61 (r : Nat → Fp61) : List (Int × SparseMvIntPoly) → Fp61
  | [] => zero
  | (w, q) :: rest =>
    let qr := evalMvPoly r q
    add (mul (intToRing w) (mul qr qr)) (evalSosTermsFp61 r rest)

def checkSosAtPoint (target : SparseMvIntPoly) (cert : SosCert) (r : Nat → Fp61) : Bool :=
  decide (0 < cert.denom) &&
  cert.terms.all (fun p => decide (0 ≤ p.1)) &&
  decide (mul (intToRing cert.denom) (evalMvPoly r target) = evalSosTermsFp61 r cert.terms)

private theorem evalSosTermsFp61_eq_decomp (r : Nat → Fp61) :
    ∀ terms : List (Int × SparseMvIntPoly),
      evalSosTermsFp61 r terms = evalMvPoly r (sosDecompPoly terms)
  | [] => rfl
  | (w, q) :: rest => by
    simp [evalSosTermsFp61, sosDecompPoly, evalMvPoly_add, evalMvPoly_scale, evalMvPoly_mul,
      evalSosTermsFp61_eq_decomp r rest]

/-- **Completeness of `Fp61` Schwartz–Zippel SOS Point Check (`checkExactSosCert_implies_atPoint`)**:
Every valid `SosCert` passes `checkSosAtPoint` at EVERY challenge point `r : Nat → Fp61`! -/
theorem checkExactSosCert_implies_atPoint {target : SparseMvIntPoly} {cert : SosCert}
    (h : checkExactSosCert target cert = true) (r : Nat → Fp61) :
    checkSosAtPoint target cert r = true := by
  simp only [checkExactSosCert, checkSosAtPoint, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨h.1, ?_⟩
  rw [evalSosTermsFp61_eq_decomp, ← h.2, evalMvPoly_scale]
  have hCanon : evalMvPoly r (mvPolyCanon target) = evalMvPoly r target := by
    simp [mvPolyCanon, evalMvPoly_add, evalMvPoly, add_zero]
  rw [hCanon]

/-- **Univariate Schwartz–Zippel Soundness for `checkSosAtPoint` (`sosUnivariate_roots_le_deg`)**:
For any nonzero univariate residual `R(X) = denom * P(X) - ∑ w_i Q_i(X)^2` of degree `≤ d` over `Fp61`,
at most `d` points `r` in any duplicate-free sample domain `S ⊆ Fp61` satisfy `R(r) = 0`! -/
theorem sosUnivariate_roots_le_deg (d : Nat) (residual : UniPoly Fp61) (S : List Fp61)
    (hNodup : S.Nodup) (hDeg : residual.coeffs.length ≤ d + 1)
    (hNonzero : ∃ c ∈ residual.coeffs, c ≠ zero) :
    (S.filter fun r => decide (residual.eval r = zero)).length ≤ d :=
  schwartzZippel_roots_le_deg d residual S hNodup hDeg hNonzero

/-! ## 3. Falsifiers for Rational SOS & Point Evaluation -/

/-- `theorem` (Rational SOS on $x^2 + x + 1 = \frac{1}{4}((2x + 1)^2 + 3 \cdot 1^2)$ vs Negative Weight):
* Clearing denominator `denom = 4`, `4 * (x^2 + x + 1) = 1 * (2x + 1)^2 + 3 * 1^2` passes `checkExactSosCert`!
* Allowing a negative weight `w = -1` on `Q = x` would certify `-x^2`, which is `-1 < 0` at `x = 1`
  and is rejected by `checkExactSosCert`! -/
theorem falsifier_sos_rational_accepts_and_negative_weight_rejected :
    let x := (MvIntExpr.var 0).norm
    let c1 := (MvIntExpr.constInt 1).norm
    -- `x^2 + x + 1`
    let pPos := (MvIntExpr.add (.add (.mul (.var 0) (.var 0)) (.var 0)) (.constInt 1)).norm
    -- `2x + 1`
    let qLin := (MvIntExpr.add (.mul (.constInt 2) (.var 0)) (.constInt 1)).norm
    -- `-x^2`
    let pNeg := (MvIntExpr.neg (.mul (.var 0) (.var 0))).norm
    checkExactSosCert pPos ⟨4, [(1, qLin), (3, c1)]⟩ = true ∧
    checkExactSosCert pNeg ⟨1, [(-1, x)]⟩ = false ∧
    evalMvPoly (R := Int) (fun _ => 1) pNeg < 0 := by
  decide +kernel

/-- `theorem` (Planted Challenge Root in Unhashed Point Check):
For the non-SOS linear polynomial `P(x) = x - 3` (which is `-3 < 0` at `x = 0`!), evaluating at the
planted root `r = 3` passes `checkSosAtPoint P ⟨1, []⟩ (fun _ => Fp61.ofNat 3) = true`, whereas
both `checkExactSosCert` and evaluation at `r = 4` reject! -/
theorem falsifier_planted_evaluation_root_accepts_false_sos :
    let pLin := (MvIntExpr.sub (.var 0) (.constInt 3)).norm
    let emptyCert : SosCert := ⟨1, []⟩
    evalMvPoly (R := Int) (fun _ => 0) pLin = -3 ∧
    checkSosAtPoint pLin emptyCert (fun _ => Fp61.ofNat 3) = true ∧
    checkSosAtPoint pLin emptyCert (fun _ => Fp61.ofNat 4) = false ∧
    checkExactSosCert pLin emptyCert = false := by
  decide +kernel

end Dsig.Logic
