-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSharedFin

/-!
# `Dsig.Piop.TwistSharedStages` — the stages of the one-address Twist verifier

Each state `G_k` holds when every check so far passes, every value sent so far that a later
stage resolves is still true, and no defect is exposed; from a state in which it fails, the next
challenges restore it on a counted set:

* `G1` (after read checking): the read check passes on the true `RA~`, `Val~`, the read and link
  values are the consumer's, and the mirror defects, the overflow term and the link defects
  vanish at the challenges (`stage1` in `Dsig.Piop.TwistSharedSound`);
* `stage2`: value evaluation (degree 3, `ν + τ` rounds) restores `H~` and `inc~`;
* `stage3`: the weights (`weights_zero_count`, at most 2) restore the reduction's claim;
* `stage4`: the reduction (degree `max(d + 1, 3)`, `τ` rounds) restores the row at `r_6`;
* `stage5`: the row point (`rv`) restores the row claim;
* `stage6`: `e` (at most 1) restores the read value;
* `stage7`: the lane sum-check (degree 2, `L` rounds) restores the consumer's read claim.
-/

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing

namespace Shared

namespace V

section States

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (I : SInst R) (P : SProver R) (node : Nat → R)

/-- The consumer's read word at `(ρ, r')`. -/
def TRv (u : List R) : R := mle I.rvW (rho I u ++ rp I u)
def RAt (u : List R) : R := mle (fun e => I.RAs (rho I u) (e % 2 ^ I.κ) (e / 2 ^ I.κ)) (xa I u ++ yc I u)
def Valt (u : List R) : R := mle (fun e => I.Vals (e % 2 ^ I.κ) (e / 2 ^ I.κ)) (xa I u ++ yc I u)
def H5t (u : List R) : R := mle (fun e => I.Hx (xa I u) (e % I.n) (e / I.n)) (rho5 I u ++ r5 I u)
def Inc5t (u : List R) : R := mle (fun e => I.incW (e % I.n) (e / I.n)) (rho5 I u ++ r5 I u)

abbrev MirZero (u : List R) : Prop :=
  ∀ p, p < I.nw → I.MirL (xa I u) (yc I u) p = mirrorRhs (I.xi (xa I u) (I.wc p))
abbrev OvfZero (u : List R) : Prop := I.OvfT (xa I u) (rp I u) = zero
abbrev LinkZero (u : List R) : Prop := ∀ q, q < I.nb → mle (I.RaBit (I.bitOf q)) (rp I u) = mle (I.bitT q) (rp I u)
abbrev RvGood (u : List R) : Prop := rvE I P u = TRv I u

abbrev G1 (u : List R) : Prop :=
  Chk1 I P node u ∧ RvGood I P u ∧ LinksOk I P u ∧ raE I P u = RAt I u ∧ valE I P u = Valt I u
    ∧ MirZero I u ∧ OvfZero I u ∧ LinkZero I u
abbrev G2 (u : List R) : Prop :=
  Chk1 I P node u ∧ Chk2 I P node u ∧ RvGood I P u ∧ LinksOk I P u ∧ raE I P u = RAt I u
    ∧ h5E I P u = H5t I u ∧ inc5E I P u = Inc5t I u ∧ MirZero I u ∧ OvfZero I u ∧ LinkZero I u
abbrev G3 (u : List R) : Prop :=
  Chk1 I P node u ∧ Chk2 I P node u ∧ RvGood I P u ∧ LinksOk I P u ∧ claim3 I P u = cubeSum (redT I u) I.τ
abbrev G4 (u : List R) : Prop :=
  Chk1 I P node u ∧ Chk2 I P node u ∧ RvGood I P u ∧ LinksOk I P u ∧ Chk3 I P node u
    ∧ ∀ e, e < I.rowUsed → rowM I P u e = I.trueRow (r6 I u) e
abbrev G5 (u : List R) : Prop :=
  Chk1 I P node u ∧ Chk2 I P node u ∧ RvGood I P u ∧ LinksOk I P u ∧ Chk3 I P node u ∧ RowOk I P u
abbrev G6 (u : List R) : Prop :=
  Chk1 I P node u ∧ Chk2 I P node u ∧ LinksOk I P u ∧ Chk3 I P node u ∧ RowOk I P u
    ∧ mul (ech I u) (rvE I P u) = mul (ech I u) (TRv I u)
abbrev G7 (u : List R) : Prop := Accepts I P node u ∧ ClaimsHold I P u

variable (p s : List R)

theorem TRv_app (h : I.o1 ≤ p.length) : TRv I (p ++ s) = TRv I p := by
  unfold TRv; rw [rho_app I p s h, rp_app I p s (by soffs)]
theorem rvGood_app (h : I.o1 ≤ p.length) : RvGood I P (p ++ s) = RvGood I P p := by
  simp only [RvGood, rvE_app I P p s h, TRv_app I p s h]
theorem RAt_app (h : I.a1 ≤ p.length) : RAt I (p ++ s) = RAt I p := by
  unfold RAt; rw [rho_app I p s (by soffs), xa_app I p s h, yc_app I p s h]
theorem mirZero_app (h : I.a1 ≤ p.length) : MirZero I (p ++ s) = MirZero I p := by
  simp only [MirZero, xa_app I p s h, yc_app I p s h]
theorem ovfZero_app (h : I.a1 ≤ p.length) : OvfZero I (p ++ s) = OvfZero I p := by
  simp only [OvfZero, xa_app I p s h, rp_app I p s (by soffs)]
theorem linkZero_app (h : I.o1 ≤ p.length) : LinkZero I (p ++ s) = LinkZero I p := by
  simp only [LinkZero, rp_app I p s (by soffs)]
theorem H5t_app (h : I.a2 ≤ p.length) : H5t I (p ++ s) = H5t I p := by
  unfold H5t; rw [xa_app I p s (by soffs), rho5_app I p s h, r5_app I p s h]
theorem Inc5t_app (h : I.a2 ≤ p.length) : Inc5t I (p ++ s) = Inc5t I p := by
  unfold Inc5t; rw [rho5_app I p s h, r5_app I p s h]
theorem redT_app (h : I.a3 ≤ p.length) : redT I (p ++ s) = redT I p := by
  unfold redT wH5 wLink wInc wOvf mu lam
  rw [ws_app I p s h, xa_app I p s (by soffs), rho_app I p s (by soffs), rho5_app I p s (by soffs),
    yc_app I p s (by soffs), r5_app I p s (by soffs), rp_app I p s (by soffs)]

end States

/-! ## Stages 2–7 -/

section Stages

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (I : SInst R) (P : SProver R) (node : Nat → R)

theorem add_eq_zero_char2 (h2 : Char2 R) (a b : R) : add a b = zero ↔ a = b := by
  constructor
  · intro h
    calc a = add (add a b) b := by rw [add_assoc, add_self_char2 h2, add_zero]
      _ = b := by rw [h, zero_add]
  · intro h; rw [h, add_self_char2 h2]

theorem seg_len (u : List R) (m k : Nat) (h : m + k ≤ u.length) : (seg u m k).length = k := seg_length u m k h

/-- **Stage 2**: value evaluation. -/
theorem stage2 (h2 : Char2 R) (S : List R) (hS : S.Nodup) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 4) (p : List R) (hp : p ∈ tuples S I.a1) (hG : decide (G1 I P node p) = false) :
    ((tuples S (I.ν + I.τ)).filter (fun s => decide (G2 I P node (p ++ s)))).length * S.length
      ≤ (3 * (I.ν + I.τ)) * S.length ^ (I.ν + I.τ) := by
  have hpl : p.length = I.a1 := tuples_length S _ p hp
  have hxl : (xa I p).length = I.κ := seg_len _ _ _ (by rw [hpl]; soffs)
  have hyl : (yc I p).length = I.τ := seg_len _ _ _ (by rw [hpl]; soffs)
  by_cases hC : Chk1 I P node p ∧ RvGood I P p ∧ LinksOk I P p ∧ raE I P p = RAt I p ∧ MirZero I p
      ∧ OvfZero I p ∧ LinkZero I p
  · obtain ⟨c1, hrv, hl, hra, hm, ho, hlz⟩ := hC
    have hv : valE I P p ≠ Valt I p := fun h => (of_decide_eq_false hG) ⟨c1, hrv, hl, hra, h, hm, ho, hlz⟩
    have hne : claim2 I P p ≠ cubeSum (I.valueTerms (xa I p) (yc I p)) (I.ν + I.τ) := by
      rw [← SInst.claim2_true I h2 _ _ hxl hyl]
      intro h
      exact hv (add_right_cancel h)
    have hsc := sumcheck_sound_terms_nodes S hS node h0 h1 (I.ν + I.τ) (I.valueTerms (xa I p) (yc I p))
      (I.valueTerms_valid _ _) (fun _ => 3) (fun _ => hnd) (fun t ht i => I.valueTerms_deg _ _ t ht i)
      (fun pref => P.value (p ++ pref)) (claim2 I P p) hne
    rw [degSum_const _ 3 _ 0 (fun _ _ => rfl), Nat.mul_comm (I.ν + I.τ) 3] at hsc
    refine count_mono S _ _ _ _ (fun s hs hG2 => ?_) hsc
    have hsl : s.length = I.ν + I.τ := tuples_length S _ s hs
    obtain ⟨_, c2, _, _, _, hh5, hinc, _⟩ := of_decide_eq_true hG2
    have hpt : pt2 I (p ++ s) = s := seg_right p s hpl hsl
    have hsplit : pt2 I (p ++ s) = rho5 I (p ++ s) ++ r5 I (p ++ s) := seg_split _ _ _ _
    have hul : (p ++ s).length = I.a2 := by rw [List.length_append, hpl, hsl]; rfl
    have hc2 : run2 I P node (p ++ s) = some (fin2 I P (p ++ s)) := c2
    unfold run2 at hc2
    rw [List.take_left' hpl, claim2_app I P p s (by soffs), hpt] at hc2
    apply decide_eq_true
    rw [hc2]
    congr 1
    have hs_eq : s = rho5 I (p ++ s) ++ r5 I (p ++ s) := hpt.symm.trans hsplit
    conv => rhs; rw [hs_eq]
    rw [SInst.evalMle_value I (xa I p) (yc I p) (rho5 I (p ++ s)) (r5 I (p ++ s))
      (seg_len _ _ _ (by rw [hul]; soffs)) (seg_len _ _ _ (by rw [hul]; soffs)) hyl]
    unfold fin2
    rw [hh5, hinc, yc_app I p s (by soffs)]
    unfold H5t Inc5t
    rw [xa_app I p s (by soffs)]
  · have : (tuples S (I.ν + I.τ)).filter (fun s => decide (G2 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨a, _, b, c, d, _, _, e, f, g⟩ := of_decide_eq_true h
        rw [chk1_app I P node p s (by soffs)] at a
        rw [rvGood_app I P p s (by soffs)] at b
        rw [linksOk_app I P p s (by soffs)] at c
        rw [raE_app I P p s (by soffs), RAt_app I p s (by soffs)] at d
        rw [mirZero_app I p s (by soffs)] at e
        rw [ovfZero_app I p s (by soffs)] at f
        rw [linkZero_app I p s (by soffs)] at g
        exact hC ⟨a, b, c, d, e, f, g⟩)
    rw [this]; simp

/-- **Stage 3**: the weights. -/
theorem stage3 (h2 : Char2 R) (S : List R) (hS : S.Nodup) (hd : 0 < I.d) (hn : I.n ≤ 2 ^ I.wd 0)
    (p : List R) (hp : p ∈ tuples S I.a2) (hG : decide (G2 I P node p) = false) :
    ((tuples S (4 + I.nw + I.nb)).filter (fun s => decide (G3 I P node (p ++ s)))).length * S.length
      ≤ 2 * S.length ^ (4 + I.nw + I.nb) := by
  have hpl : p.length = I.a2 := tuples_length S _ p hp
  have hxl : (xa I p).length = I.κ := seg_len _ _ _ (by rw [hpl]; soffs)
  have hyl : (yc I p).length = I.τ := seg_len _ _ _ (by rw [hpl]; soffs)
  have hrl : (rp I p).length = I.τ := by unfold rp; rw [List.length_take]; soffs
  have hrhol : (rho I p).length = I.ν := seg_len _ _ _ (by rw [hpl]; soffs)
  have hr5l : (r5 I p).length = I.τ := seg_len _ _ _ (by rw [hpl]; soffs)
  have hrho5l : (rho5 I p).length = I.ν := seg_len _ _ _ (by rw [hpl]; soffs)
  have hρ : I.ν = 0 → rho I p = [] ∧ rho5 I p = [] := fun h0 =>
    ⟨List.eq_nil_of_length_eq_zero (hrhol.trans h0), List.eq_nil_of_length_eq_zero (hrho5l.trans h0)⟩
  by_cases hC : Chk1 I P node p ∧ Chk2 I P node p ∧ RvGood I P p ∧ LinksOk I P p
  · obtain ⟨c1, c2, hrv, hl⟩ := hC
    have hbad : ¬ (raE I P p = RAt I p ∧ h5E I P p = H5t I p ∧ inc5E I P p = Inc5t I p ∧ MirZero I p
        ∧ OvfZero I p ∧ LinkZero I p) :=
      fun h => (of_decide_eq_false hG) ⟨c1, c2, hrv, hl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    have hz : ∀ a b : R, add a b = zero ↔ a = b := fun a b => add_eq_zero_char2 h2 a b
    have hne := weights_zero_count S hS
      (add (raE I P p) (mle (I.RAx (xa I p) (rho I p)) (yc I p)))
      (add (h5E I P p) (mle (I.RAx (xa I p) (rho5 I p)) (r5 I p)))
      (add (inc5E I P p) (mle (I.incT5 (rho5 I p)) (r5 I p))) (I.OvfT (xa I p) (rp I p))
      ((List.range I.nw).map (fun q => add (mirrorRhs (I.xi (xa I p) (I.wc q))) (I.MirL (xa I p) (yc I p) q)))
      ((List.range I.nb).map (fun q => add (lkE I P p q) (mle (I.bitT q) (rp I p)))) (by
        rintro ⟨hA, hB0, hB2, hB3, hM, hL⟩
        apply hbad
        refine ⟨?_, ?_, ?_, ?_, hB3, ?_⟩
        · rw [RAt, SInst.mle_RAs I _ _ _ hxl]; exact (hz _ _).mp hA
        · rw [H5t, SInst.mle_H5 I _ _ _ hrho5l]; exact (hz _ _).mp hB0
        · rw [Inc5t, SInst.mle_inc5 I _ _ hrho5l]; exact (hz _ _).mp hB2
        · intro q hq
          have := hM _ (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩)
          exact ((hz _ _).mp this).symm
        · intro q hq
          have := hL _ (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩)
          rw [← hl q hq]; exact (hz _ _).mp this)
    simp only [List.length_map, List.length_range] at hne
    refine count_mono S _ _ _ _ (fun s hs hG3 => ?_) hne
    have hsl : s.length = 4 + I.nw + I.nb := tuples_length S _ s hs
    obtain ⟨_, _, _, _, hc⟩ := of_decide_eq_true hG3
    have hws : ws I (p ++ s) = s := seg_right p s hpl hsl
    have hd' := red_defect I P (p ++ s) hd hn (by rw [rho_app I p s (by soffs), rho5_app I p s (by soffs)]; exact hρ)
      (by rw [yc_app I p s (by soffs)]; exact hyl) (by rw [r5_app I p s (by soffs)]; exact hr5l)
      (by rw [rp_app I p s (by soffs)]; exact hrl)
    rw [hc, add_self_char2 h2, hws, raE_app I P p s (by soffs), h5E_app I P p s (by soffs),
      inc5E_app I P p s (by soffs), xa_app I p s (by soffs), rho_app I p s (by soffs), yc_app I p s (by soffs),
      rho5_app I p s (by soffs), r5_app I p s (by soffs), rp_app I p s (by soffs), lkE_app I P p s (by soffs)] at hd'
    exact decide_eq_true hd'.symm
  · have : (tuples S (4 + I.nw + I.nb)).filter (fun s => decide (G3 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨a, b, c, d, _⟩ := of_decide_eq_true h
        rw [chk1_app I P node p s (by soffs)] at a
        rw [chk2_app I P node p s (by soffs)] at b
        rw [rvGood_app I P p s (by soffs)] at c
        rw [linksOk_app I P p s (by soffs)] at d
        exact hC ⟨a, b, c, d⟩)
    rw [this]; simp

/-- **Stage 4**: the reduction sum-check. -/
theorem stage4 (S : List R) (hS : S.Nodup) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node (I.redDeg + 1)) (hd : 0 < I.d) (p : List R) (hp : p ∈ tuples S I.a3)
    (hG : decide (G3 I P node p) = false) :
    ((tuples S I.τ).filter (fun s => decide (G4 I P node (p ++ s)))).length * S.length
      ≤ (I.τ * I.redDeg) * S.length ^ I.τ := by
  have hpl : p.length = I.a3 := tuples_length S _ p hp
  have hyl : (yc I p).length = I.τ := seg_len _ _ _ (by rw [hpl]; soffs)
  have hrl : (rp I p).length = I.τ := by unfold rp; rw [List.length_take]; soffs
  have hr5l : (r5 I p).length = I.τ := seg_len _ _ _ (by rw [hpl]; soffs)
  by_cases hC : Chk1 I P node p ∧ Chk2 I P node p ∧ RvGood I P p ∧ LinksOk I P p
  · obtain ⟨c1, c2, hrv, hl⟩ := hC
    have hne : claim3 I P p ≠ cubeSum (redT I p) I.τ := fun h => (of_decide_eq_false hG) ⟨c1, c2, hrv, hl, h⟩
    have hsc := sumcheck_sound_terms_nodes S hS node h0 h1 I.τ (redT I p)
      (tfull_valid (I.redTerms_full _ _ _ _ _ _ _ _ _ _ _ _)) (fun _ => I.redDeg) (fun _ => hnd)
      (fun t ht i => Nat.le_trans (termDeg_le_len t i) (I.redTerms_len hd _ _ _ _ _ _ _ _ _ _ _ _ t ht))
      (fun pref => P.reduce (p ++ pref)) (claim3 I P p) hne
    rw [degSum_const _ I.redDeg _ 0 (fun _ _ => rfl)] at hsc
    refine count_mono S _ _ _ _ (fun s hs hG4 => ?_) hsc
    have hsl : s.length = I.τ := tuples_length S _ s hs
    obtain ⟨_, _, _, _, c3, hrow⟩ := of_decide_eq_true hG4
    have hr6 : r6 I (p ++ s) = s := seg_right p s hpl hsl
    have hc3 : run3 I P node (p ++ s) = some (fin3 I P (p ++ s)) := c3
    unfold run3 at hc3
    rw [List.take_left' hpl, claim3_app I P p s (by soffs), hr6] at hc3
    apply decide_eq_true
    rw [hc3]
    congr 1
    rw [fin3_true I P (p ++ s) hd (by rw [yc_app I p s (by soffs)]; exact hyl) (by rw [r5_app I p s (by soffs)]; exact hr5l)
      (by rw [rp_app I p s (by soffs)]; exact hrl) (by rw [hr6, hsl]) hrow, redT_app I p s (by soffs), hr6]
  · have : (tuples S I.τ).filter (fun s => decide (G4 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨a, b, c, d, _⟩ := of_decide_eq_true h
        rw [chk1_app I P node p s (by soffs)] at a
        rw [chk2_app I P node p s (by soffs)] at b
        rw [rvGood_app I P p s (by soffs)] at c
        rw [linksOk_app I P p s (by soffs)] at d
        exact hC ⟨a, b, c, d⟩)
    rw [this]; simp

theorem sumTo_sub' (f g : Nat → R) : ∀ n, sumTo (fun i => sub (f i) (g i)) n = sub (sumTo f n) (sumTo g n)
  | 0 => (LawfulCommRing.sub_self zero).symm
  | n + 1 => by
    show add (sumTo _ n) (sub (f n) (g n)) = sub (add (sumTo f n) (f n)) (add (sumTo g n) (g n))
    rw [sumTo_sub' f g n, add_sub_sub_comm]

/-- The row table's extension at `(row_point, r_6)` from the true row at `r_6`. -/
theorem mle_Rw (s r6 : List R) (hs : s.length = I.rv) :
    mle I.Rw (s ++ r6) = sumTo (fun e => mul (eqTab s e) (I.trueRow r6 e)) (2 ^ I.rv) := by
  have h1 := mle_pair (fun e j => I.Rw (e + 2 ^ I.rv * j)) s r6
  rw [hs] at h1
  have hc : mle I.Rw (s ++ r6) = mle (fun x => I.Rw (x % 2 ^ I.rv + 2 ^ I.rv * (x / 2 ^ I.rv))) (s ++ r6) := by
    congr 1; funext x; rw [Nat.mod_add_div]
  rw [hc, h1, ← mle_swap (fun e j => I.Rw (e + 2 ^ I.rv * j)) s r6, mle_eq_sum, hs]
  rfl

/-- The sent row, zero past its used entries, minus the true row at `r_6`. -/
def rowDiff (u : List R) (e : Nat) : R := sub (if e < I.rowUsed then rowM I P u e else zero) (I.trueRow (r6 I u) e)

theorem rowDiff_app (p s : List R) (h : I.a4 ≤ p.length) : rowDiff I P (p ++ s) = rowDiff I P p := by
  unfold rowDiff; rw [rowM_app I P p s h, r6_app I p s h]

theorem rowDiff_ne (u : List R) (e : Nat) (he : e < I.rowUsed) (hne : rowM I P u e ≠ I.trueRow (r6 I u) e) :
    rowDiff I P u e ≠ zero := by
  intro h
  apply hne
  have := (LawfulIntegralDomain.sub_eq_zero_iff _ _).mp h
  simp only [he, ↓reduceIte] at this
  exact this

/-- The row claim holds where the sent row's difference from the true one vanishes. -/
theorem rowDiff_zero (hrv : I.rowUsed ≤ 2 ^ I.rv) (u : List R) (hl : (rowPt I u).length = I.rv) (hrow : RowOk I P u) :
    mle (rowDiff I P u) (rowPt I u) = zero := by
  unfold RowOk at hrow
  rw [mle_Rw I _ _ hl] at hrow
  rw [mle_eq_sum, hl]
  simp only [rowDiff, LawfulCommRing.mul_sub]
  rw [sumTo_sub', ← hrow]
  have hext : sumTo (fun e => mul (eqTab (rowPt I u) e) (if e < I.rowUsed then rowM I P u e else zero)) (2 ^ I.rv)
      = sumTo (fun e => mul (rowM I P u e) (eqTab (rowPt I u) e)) I.rowUsed := by
    obtain ⟨k, hk⟩ : ∃ k, 2 ^ I.rv = I.rowUsed + k := ⟨2 ^ I.rv - I.rowUsed, by omega⟩
    rw [hk, sumTo_split, sumTo_eq_zero k (fun i _ => by
      simp only [show ¬ (I.rowUsed + i < I.rowUsed) by omega, ↓reduceIte, LawfulCommRing.mul_zero]), add_zero]
    apply sumTo_congr
    intro e he
    simp only [he, ↓reduceIte]
    exact mul_comm _ _
  rw [hext, LawfulCommRing.sub_self]

/-- **Stage 5**: the row point. -/
theorem stage5 (S : List R) (hS : S.Nodup) (hrv : I.rowUsed ≤ 2 ^ I.rv) (p : List R) (hp : p ∈ tuples S I.a4)
    (hG : decide (G4 I P node p) = false) :
    ((tuples S I.rv).filter (fun s => decide (G5 I P node (p ++ s)))).length * S.length
      ≤ I.rv * S.length ^ I.rv := by
  have hpl : p.length = I.a4 := tuples_length S _ p hp
  by_cases hC : Chk1 I P node p ∧ Chk2 I P node p ∧ RvGood I P p ∧ LinksOk I P p ∧ Chk3 I P node p
  · obtain ⟨c1, c2, hrv', hl, c3⟩ := hC
    have hbad : ∃ e, e < I.rowUsed ∧ rowM I P p e ≠ I.trueRow (r6 I p) e :=
      Classical.byContradiction (fun hno => (of_decide_eq_false hG) ⟨c1, c2, hrv', hl, c3, fun e he =>
        Classical.byContradiction (fun hne => hno ⟨e, he, hne⟩)⟩)
    obtain ⟨e0, he0, hne0⟩ := hbad
    refine count_mono S _ _ _ _ (fun s hs hG5 => ?_)
      (mle_zero_count S hS (rowDiff I P p) I.rv ⟨e0, by omega, rowDiff_ne I P p e0 he0 hne0⟩)
    have hsl : s.length = I.rv := tuples_length S _ s hs
    obtain ⟨_, _, _, _, _, hrow⟩ := of_decide_eq_true hG5
    have hrp : rowPt I (p ++ s) = s := seg_right p s hpl hsl
    have := rowDiff_zero I P hrv (p ++ s) (by rw [hrp]; exact hsl) hrow
    rw [hrp, rowDiff_app I P p s (by soffs)] at this
    exact decide_eq_true this
  · have : (tuples S I.rv).filter (fun s => decide (G5 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨a, b, c, d, e, _⟩ := of_decide_eq_true h
        rw [chk1_app I P node p s (by soffs)] at a
        rw [chk2_app I P node p s (by soffs)] at b
        rw [rvGood_app I P p s (by soffs)] at c
        rw [linksOk_app I P p s (by soffs)] at d
        rw [chk3_app I P node p s (by soffs)] at e
        exact hC ⟨a, b, c, d, e⟩)
    rw [this]; simp

/-- **Stage 6**: `e`. -/
theorem stage6 (S : List R) (hS : S.Nodup) (p : List R) (hp : p ∈ tuples S I.a5)
    (hG : decide (G5 I P node p) = false) :
    ((tuples S 1).filter (fun s => decide (G6 I P node (p ++ s)))).length * S.length
      ≤ 1 * S.length ^ 1 := by
  have hpl : p.length = I.a5 := tuples_length S _ p hp
  by_cases hC : Chk1 I P node p ∧ Chk2 I P node p ∧ LinksOk I P p ∧ Chk3 I P node p ∧ RowOk I P p
  · obtain ⟨c1, c2, hl, c3, hrow⟩ := hC
    have hne : sub (rvE I P p) (TRv I p) ≠ zero := fun h =>
      (of_decide_eq_false hG) ⟨c1, c2, (LawfulIntegralDomain.sub_eq_zero_iff _ _).mp h, hl, c3, hrow⟩
    have hz := affine_zero_count S hS [sub (rvE I P p) (TRv I p)] zero ⟨_, List.mem_singleton_self _, hne⟩
    have hz' : ((tuples S 1).filter (fun gs => decide (linComb zero [sub (rvE I P p) (TRv I p)] gs = zero))).length
        * S.length ≤ 1 * S.length ^ 1 := by rw [Nat.one_mul]; exact hz
    refine count_mono S _ _ _ _ (fun s hs hG6 => ?_) hz'
    obtain ⟨_, _, _, _, _, he⟩ := of_decide_eq_true hG6
    have hsl : s.length = 1 := tuples_length S _ s hs
    obtain ⟨g, rfl⟩ : ∃ g, s = [g] := by
      match s, hsl with
      | [g], _ => exact ⟨g, rfl⟩
    have hech : ech I (p ++ [g]) = g := by
      unfold ech
      rw [List.take_of_length_le (by rw [List.length_append, hpl]; soffs)]
      rw [show I.a5 = p.length by rw [hpl]]
      simp
    rw [hech, rvE_app I P p [g] (by soffs), TRv_app I p [g] (by soffs)] at he
    apply decide_eq_true
    show add zero (mul g (sub (rvE I P p) (TRv I p))) = zero
    rw [zero_add, LawfulCommRing.mul_sub, he, LawfulCommRing.sub_self]
  · have : (tuples S 1).filter (fun s => decide (G6 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨a, b, c, d, e, _⟩ := of_decide_eq_true h
        rw [chk1_app I P node p s (by soffs)] at a
        rw [chk2_app I P node p s (by soffs)] at b
        rw [linksOk_app I P p s (by soffs)] at c
        rw [chk3_app I P node p s (by soffs)] at d
        rw [rowOk_app I P p s (by soffs)] at e
        exact hC ⟨a, b, c, d, e⟩)
    rw [this]; simp

/-- **Stage 7**: the lane sum-check. -/
theorem stage7 (S : List R) (hS : S.Nodup) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 3) (p : List R) (hp : p ∈ tuples S I.a6)
    (hG : decide (G6 I P node p) = false) :
    ((tuples S I.L).filter (fun s => decide (G7 I P node (p ++ s)))).length * S.length
      ≤ (I.L * 2) * S.length ^ I.L := by
  have hpl : p.length = I.a6 := tuples_length S _ p hp
  by_cases hC : Chk1 I P node p ∧ Chk2 I P node p ∧ LinksOk I P p ∧ Chk3 I P node p ∧ RowOk I P p
  · obtain ⟨c1, c2, hl, c3, hrow⟩ := hC
    have h6 : mul (ech I p) (rvE I P p) ≠ mul (ech I p) (TRv I p) := fun h =>
      (of_decide_eq_false hG) ⟨c1, c2, hl, c3, hrow, h⟩
    let y := rho I p ++ rp I p
    let ts : List (Term R) := [(ech I p, [Factor.full (laneVal I.lw), Factor.full (laneFold I.lw I.Rv y)])]
    have hcube : cubeSum ts I.L = mul (ech I p) (TRv I p) := by
      unfold cubeSum TRv SInst.rvW
      rw [← sum_laneFold, ← sumTo_scale]
      apply sumTo_congr
      intro u _
      simp only [ts, evalTerms, prodAt, Factor.full, mul_one, add_zero]
      rfl
    have hne : mul (ech I p) (rvE I P p) ≠ cubeSum ts I.L := by rw [hcube]; exact h6
    have hvalid : TermsValid ts := by
      intro t ht f hf
      rw [List.mem_singleton.mp ht] at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> exact Factor.full_valid _
    have hsc := sumcheck_sound_terms_nodes S hS node h0 h1 I.L ts hvalid (fun _ => 2) (fun _ => hnd)
      (fun t ht i => by rw [List.mem_singleton.mp ht]; exact termDeg_le_len _ _)
      (fun pref => P.lane (p ++ pref)) (mul (ech I p) (rvE I P p)) hne
    rw [degSum_const _ 2 _ 0 (fun _ _ => rfl)] at hsc
    refine count_mono S _ _ _ _ (fun s hs hG7 => ?_) hsc
    have hsl : s.length = I.L := tuples_length S _ s hs
    obtain ⟨⟨_, _, _, c4⟩, _, hrv, _⟩ := of_decide_eq_true hG7
    have hlp : lanePt I (p ++ s) = s := seg_right p s hpl hsl
    have hc4 : run4 I P node (p ++ s) = some (fin4 I P (p ++ s)) := c4
    unfold run4 at hc4
    rw [List.take_left' hpl, ech_app I p s (by soffs), rvE_app I P p s (by soffs), hlp] at hc4
    apply decide_eq_true
    rw [hc4]
    congr 1
    unfold fin4
    rw [hlp, ech_app I p s (by soffs), hrv, hlp, rho_app I p s (by soffs), rp_app I p s (by soffs)]
    simp only [ts, evalMle, prodMle, Factor.full, mul_one, add_zero]
    rw [mle_laneVal I.lw s (by rw [hsl]; rfl), mle_laneFold I.lw I.Rv y s (by rw [hsl]; rfl)]
    ac_rfl
  · have : (tuples S I.L).filter (fun s => decide (G7 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨⟨a, b, d, _⟩, e, _, c⟩ := of_decide_eq_true h
        rw [chk1_app I P node p s (by soffs)] at a
        rw [chk2_app I P node p s (by soffs)] at b
        rw [linksOk_app I P p s (by soffs)] at c
        rw [chk3_app I P node p s (by soffs)] at d
        rw [rowOk_app I P p s (by soffs)] at e
        exact hC ⟨a, b, c, d, e⟩)
    rw [this]; simp

end Stages

end V

end Shared

end Dsig.Piop.Twist
