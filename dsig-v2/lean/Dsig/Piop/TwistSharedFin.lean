-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSharedIdent

/-!
# `Dsig.Piop.TwistSharedFin` — the reduction's last check and claim, on the true values

* `fin3_true`: if the row sent at `r_6` is the true row there (on its used entries), the
  verifier's `reduction_summand` from it is the reduction terms' value on the extensions. The
  verifier reads only used entries (`fullOf_congr`, `incOf_congr`), and every value it reads off a
  row is linear in the row (`mle_facOf`, `mle_incAt`, `mle_linkOf`).
* `red_defect`: the reduction's claim plus what the reduction sums is `wpoly` of the weights.
-/

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing

namespace Shared

namespace SInst

variable {R : Type} [LawfulCommRing R] (I : SInst R)

/-! ## 1. Values read off a row are linear in it -/

/-- The true row at a point. -/
def trueRow (rs : List R) (e : Nat) : R := mle (fun j => I.row e j) rs

theorem mle_fullOf (rs : List R) (i v : Nat) :
    mle (fun j => I.fullOf (fun e => I.row e j) i v) rs = I.fullOf (I.trueRow rs) i v := by
  unfold fullOf
  by_cases hv : v = 0
  · simp only [hv, ↓reduceIte]; rw [mle_add, mle_const, mle_sumTo]; rfl
  · simp only [hv, ↓reduceIte]; rfl

theorem mle_facOf (rs : List R) (i : Nat) (w : Nat → R) :
    mle (fun j => I.facOf (fun e => I.row e j) i w) rs = I.facOf (I.trueRow rs) i w := by
  unfold facOf
  rw [mle_sumTo]
  apply sumTo_congr
  intro v _
  rw [mle_scale, mle_fullOf]

theorem mle_incOf (rs : List R) (l : Nat) : mle (fun j => I.incOf (fun e => I.row e j) l) rs = I.incOf (I.trueRow rs) l := by
  unfold incOf
  rw [mle_sumTo]
  apply sumTo_congr
  intro u _
  rw [mle_scale]; rfl

theorem mle_incAt (rs rho5 : List R) : mle (fun j => I.incAt (fun e => I.row e j) rho5) rs = I.incAt (I.trueRow rs) rho5 := by
  unfold incAt
  rw [mle_sumTo]
  apply sumTo_congr
  intro l _
  rw [mle_scale, mle_incOf]

theorem mle_bitOfRow (rs : List R) (q : Nat) : mle (fun j => I.bitOfRow (fun e => I.row e j) q) rs = I.bitOfRow (I.trueRow rs) q := by
  unfold bitOfRow
  rw [mle_sumTo]
  apply sumTo_congr
  intro v _
  split
  · exact mle_fullOf I rs _ _
  · exact mle_const zero rs

theorem mle_linkOf (rs : List R) (lam : Nat → R) : mle (fun j => I.linkOf (fun e => I.row e j) lam) rs = I.linkOf (I.trueRow rs) lam := by
  unfold linkOf
  rw [mle_sumTo]
  apply sumTo_congr
  intro q _
  rw [mle_scale, mle_bitOfRow]

/-! ## 2. The verifier reads only used entries -/

theorem rowOff_succ (i : Nat) : I.rowOff (i + 1) = I.rowOff i + I.stride i := by
  unfold rowOff
  rw [List.range_succ, List.map_append, List.sum_append]
  simp [Nat.add_assoc]

theorem rowOff_mono (i : Nat) : ∀ k, I.rowOff i ≤ I.rowOff (i + k)
  | 0 => Nat.le_refl _
  | k + 1 => by rw [← Nat.add_assoc, rowOff_succ]; exact Nat.le_trans (rowOff_mono i k) (Nat.le_add_right _ _)

theorem rowOff_le_used (i : Nat) (hi : i < I.d) : I.rowOff i + I.stride i ≤ I.rowUsed := by
  rw [← rowOff_succ]
  have := rowOff_mono I (i + 1) (I.d - (i + 1))
  rw [show i + 1 + (I.d - (i + 1)) = I.d by omega] at this
  exact this

theorem incRows_le_used : I.W * I.n ≤ I.rowUsed := by
  have := rowOff_mono I 0 I.d
  rw [Nat.zero_add] at this
  refine Nat.le_trans ?_ this
  unfold rowOff; simp

theorem fullOf_congr (r r' : Nat → R) (h : ∀ e, e < I.rowUsed → r e = r' e) (i v : Nat) (hi : i < I.d)
    (hv : v < 2 ^ I.wd i) : I.fullOf r i v = I.fullOf r' i v := by
  have hle := rowOff_le_used I i hi
  unfold fullOf
  split
  · congr 1
    apply sumTo_congr
    intro t ht
    exact h _ (by omega)
  · have : I.stride i = 2 ^ I.wd i - 1 := rfl
    exact h _ (by omega)

theorem facOf_congr (r r' : Nat → R) (h : ∀ e, e < I.rowUsed → r e = r' e) (i : Nat) (hi : i < I.d) (w : Nat → R) :
    I.facOf r i w = I.facOf r' i w := by
  unfold facOf
  apply sumTo_congr
  intro v hv
  rw [fullOf_congr I r r' h i v hi hv]

theorem incAt_congr (r r' : Nat → R) (h : ∀ e, e < I.rowUsed → r e = r' e) (rho5 : List R) :
    I.incAt r rho5 = I.incAt r' rho5 := by
  have hle := incRows_le_used I
  unfold incAt incOf
  apply sumTo_congr
  intro l hl
  congr 1
  apply sumTo_congr
  intro u hu
  have : I.W * l + u < I.W * I.n := by
    have := Nat.mul_le_mul_left I.W (show l + 1 ≤ I.n by omega)
    rw [Nat.mul_succ] at this; omega
  rw [h _ (by omega)]

theorem wds_lt (p : Nat) (hp : p < I.nw) : I.wc p < I.d := by
  have hm : I.wc p ∈ I.wds := by
    unfold wc; rw [getD_lt _ _ _ hp]; exact List.getElem_mem hp
  unfold wds at hm
  exact List.mem_range.mp (List.mem_filter.mp hm).1

theorem wbp_lt (q : Nat) (hq : q < I.nb) : (I.wbp.getD q (0, 0)).1 < I.d := by
  have hm : I.wbp.getD q (0, 0) ∈ I.wbp := by rw [getD_lt _ _ _ hq]; exact List.getElem_mem hq
  generalize I.wbp.getD q (0, 0) = z at hm ⊢
  unfold wbp at hm
  split at hm
  case isFalse => exact absurd hm List.not_mem_nil
  obtain ⟨i, hi, hmi⟩ := List.mem_flatMap.mp hm
  obtain ⟨t, _, ht⟩ := List.mem_map.mp hmi
  rw [← ht]
  unfold wds at hi
  exact List.mem_range.mp (List.mem_filter.mp hi).1

theorem linkOf_congr (r r' : Nat → R) (h : ∀ e, e < I.rowUsed → r e = r' e) (lam : Nat → R) :
    I.linkOf r lam = I.linkOf r' lam := by
  unfold linkOf bitOfRow
  apply sumTo_congr
  intro q hq
  congr 1
  apply sumTo_congr
  intro v hv
  split
  · exact fullOf_congr I r r' h _ v (wbp_lt I q hq) hv
  · rfl

theorem foldl_congr_mem (g g' : Nat → R) : ∀ (l : List Nat) (c : R), (∀ i, i ∈ l → g i = g' i) →
    l.foldl (fun a i => mul a (g i)) c = l.foldl (fun a i => mul a (g' i)) c
  | [], _, _ => rfl
  | i :: l, c, h => by
    show l.foldl _ (mul c (g i)) = l.foldl _ (mul c (g' i))
    rw [h i List.mem_cons_self]
    exact foldl_congr_mem g g' l _ (fun i' hi' => h i' (List.mem_cons_of_mem _ hi'))

/-- `reduction_summand` reads only the digits' factors. -/
theorem summandV_congr (wh5 wlink winc wovf : R) (mu : Nat → R) (eqc eq5 eqp inc link : R) (f f' : Nat → Nat → R)
    (hd : 0 < I.d) (h : ∀ i, i < I.d → ∀ k, f i k = f' i k) :
    I.summandV wh5 wlink winc wovf mu eqc eq5 eqp inc link f = I.summandV wh5 wlink winc wovf mu eqc eq5 eqp inc link f' := by
  have hmir : sumTo (fun p => mul (mul (mu p) (f (I.wc p) 0)) (f (I.wc p) 8)) I.nw
      = sumTo (fun p => mul (mul (mu p) (f' (I.wc p) 0)) (f' (I.wc p) 8)) I.nw :=
    sumTo_congr _ (fun p hp => by rw [h _ (wds_lt I p hp), h _ (wds_lt I p hp)])
  have hms : (List.range (I.d - 1)).map (fun i => (f (i + 1) 0, f (i + 1) 1, f (i + 1) 2))
      = (List.range (I.d - 1)).map (fun i => (f' (i + 1) 0, f' (i + 1) 1, f' (i + 1) 2)) :=
    List.map_congr_left (fun i hi => by
      have : i + 1 < I.d := by have := List.mem_range.mp hi; omega
      rw [h _ this, h _ this, h _ this])
  unfold summandV
  rw [hmir, hms, h 0 hd 3, h 0 hd 4, h 0 hd 5, h 0 hd 6, h 0 hd 7,
    foldl_congr_mem (fun i => f i 0) (fun i => f' i 0) _ _ (fun i hi => h i (List.mem_range.mp hi) 0),
    foldl_congr_mem (fun i => f (i + 1) 2) (fun i => f' (i + 1) 2) _ _ (fun i hi => h (i + 1)
      (by have := List.mem_range.mp hi; omega) 2)]

end SInst

/-! ## 3. The verifier's last check on the true row, and the reduction's claim -/

namespace V

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (I : SInst R) (P : SProver R)

/-- The reduction's terms at the challenges of `u`. -/
def redT (u : List R) : List (Term R) :=
  I.redTerms (wH5 I u) (wLink I u) (wInc I u) (wOvf I u) (mu I u) (lam I u) (xa I u) (rho I u) (rho5 I u)
    (yc I u) (r5 I u) (rp I u)

/-- **The last reduction check on the true row** is the terms' value on the extensions. -/
theorem fin3_true (u : List R) (hd : 0 < I.d) (hy : (yc I u).length = I.τ) (hr5 : (r5 I u).length = I.τ)
    (hr : (rp I u).length = I.τ) (h6 : (r6 I u).length = I.τ)
    (hrow : ∀ e, e < I.rowUsed → rowM I P u e = I.trueRow (r6 I u) e) :
    fin3 I P u = evalMle (redT I u) (r6 I u) := by
  rw [evalMle_eq, redT, SInst.evalWith_redTerms]
  unfold fin3
  have he : ∀ y : List R, y.length = I.τ → mle (Factor.full (eqTab y)).tab (r6 I u) = eqPoints y (r6 I u) :=
    fun y hy' => mle_eqTab y (r6 I u) (by rw [hy', h6])
  rw [he _ hy, he _ hr5, he _ hr]
  show _ = I.summandV _ _ _ _ _ _ _ _ (mle (fun j => I.incAt (fun e => I.row e j) (rho5 I u)) (r6 I u))
    (mle (fun j => I.linkOf (fun e => I.row e j) (lam I u)) (r6 I u))
    (fun i k => mle (fun j => I.facOf (fun e => I.row e j) i (I.wt (xa I u) (rho I u) (rho5 I u) i k)) (r6 I u))
  rw [SInst.mle_incAt, SInst.mle_linkOf, SInst.incAt_congr I _ _ hrow, SInst.linkOf_congr I _ _ hrow]
  apply SInst.summandV_congr I _ _ _ _ _ _ _ _ _ _ _ _ hd
  intro i hi k
  rw [SInst.mle_facOf, SInst.facOf_congr I _ _ hrow i hi]

/-- **The reduction's claim plus what the reduction sums** is `wpoly` of the weights: the
coefficients are the sent minus the true `RA~`, `H~`, `inc~`, the overflow term, the mirror
defects and the link defects. -/
theorem red_defect (u : List R) (hd : 0 < I.d) (hn : I.n ≤ 2 ^ I.wd 0) (hρ : I.ν = 0 → rho I u = [] ∧ rho5 I u = [])
    (hy : (yc I u).length = I.τ) (hr5 : (r5 I u).length = I.τ) (hr : (rp I u).length = I.τ) :
    add (claim3 I P u) (cubeSum (redT I u) I.τ)
      = wpoly (add (raE I P u) (mle (I.RAx (xa I u) (rho I u)) (yc I u)))
          (add (h5E I P u) (mle (I.RAx (xa I u) (rho5 I u)) (r5 I u)))
          (add (inc5E I P u) (mle (I.incT5 (rho5 I u)) (r5 I u))) (I.OvfT (xa I u) (rp I u))
          ((List.range I.nw).map (fun p => add (mirrorRhs (I.xi (xa I u) (I.wc p))) (I.MirL (xa I u) (yc I u) p)))
          ((List.range I.nb).map (fun q => add (lkE I P u q) (mle (I.bitT q) (rp I u)))) (ws I u) := by
  rw [redT, SInst.cubeSum_red I _ _ _ _ _ _ hd hn hρ hy hr5 hr]
  unfold wpoly claim3
  simp only [List.length_map, List.length_range]
  have hM : sumTo (fun p => mul ((ws I u).getD (4 + p) zero)
        (((List.range I.nw).map (fun p => add (mirrorRhs (I.xi (xa I u) (I.wc p))) (I.MirL (xa I u) (yc I u) p))).getD p zero)) I.nw
      = add (sumTo (fun p => mul (mu I u p) (mirrorRhs (I.xi (xa I u) (I.wc p)))) I.nw)
          (sumTo (fun p => mul (mu I u p) (I.MirL (xa I u) (yc I u) p)) I.nw) := by
    rw [← sumTo_add]
    apply sumTo_congr
    intro p hp
    rw [getD_lt ((List.range I.nw).map (fun p => add (mirrorRhs (I.xi (xa I u) (I.wc p))) (I.MirL (xa I u) (yc I u) p))) p zero
      (by rw [List.length_map, List.length_range]; exact hp), List.getElem_map, List.getElem_range, left_distrib]
    rfl
  have hL : mul ((ws I u).getD 1 zero) (sumTo (fun q => mul ((ws I u).getD (4 + I.nw + q) zero)
        (((List.range I.nb).map (fun q => add (lkE I P u q) (mle (I.bitT q) (rp I u)))).getD q zero)) I.nb)
      = add (sumTo (fun q => mul (mul (wLink I u) (lam I u q)) (lkE I P u q)) I.nb)
          (mul (wLink I u) (sumTo (fun q => mul (lam I u q) (mle (I.bitT q) (rp I u))) I.nb)) := by
    rw [← sumTo_scale, ← sumTo_scale, ← sumTo_add]
    apply sumTo_congr
    intro q hq
    rw [getD_lt ((List.range I.nb).map (fun q => add (lkE I P u q) (mle (I.bitT q) (rp I u)))) q zero
      (by rw [List.length_map, List.length_range]; exact hq), List.getElem_map, List.getElem_range, left_distrib, left_distrib]
    show add (mul (wLink I u) (mul (lam I u q) (lkE I P u q))) _ = add (mul (mul (wLink I u) (lam I u q)) (lkE I P u q)) _
    rw [mul_assoc]
    rfl
  rw [hM, hL]
  unfold wH5 wInc wOvf
  simp only [left_distrib]
  ac_rfl

end V

end Shared

end Dsig.Piop.Twist
