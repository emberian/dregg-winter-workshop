/-
# `Dsig.Piop.TwistWideStages` — the stages of the Twist verifier with one-hot digits

Each stage bounds, from a state in which some outstanding claim is false, the challenge values
after which every outstanding claim is true again:

1. `stage1`: `r'`, `rho`, `sigma`, `g`, the `(g₁, g₂)` pairs and the `λ`s, through
   `twist_wide_zero_check` and `batched_eq`;
2. `stage2`: the first sum-check (`mainTermsW`), degree 3 per address round and `d + 2` per
   cycle round;
3. `stagez`: the `z` weights, `(val_eval - Val~) + Σ_A z_A (L_A - true L_A)` (`batched_zero_count`
   with no point coordinates);
4. `stage3`: the second sum-check (`secondTerms`), degree `max(d + 2, 3)`;
5. `stage4`, `stage5`: the lane scalars and the lane sum-check, as with one-bit digits.
-/
import Dsig.Piop.TwistWideVerifier

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing

namespace Wide

theorem nwide_pos_length (cs : List Nat) (h : 0 < nwide cs) : 0 < cs.length := by
  cases cs with
  | nil => exact absurd h (by decide)
  | cons _ _ => exact Nat.succ_pos _

instance digClaim_decidable {R : Type} [LawfulCommRing R] [DecidableEq R] (cs : List Nat)
    (a : Nat → Nat) (A : Nat → Nat → R) (i : Nat) (x y : List R) (v : R) :
    Decidable (digClaim cs a A i x y v) := by
  unfold digClaim
  split <;> infer_instance

section ColT

variable {R : Type} [LawfulField R]

/-- One-hot column `p`'s digit table is its committed table. -/
theorem colT_eq_wTab (I : WInst R) (p : Nat) (hp : p < nwide I.cs) : colT I.cs I.C p = I.wTab p := by
  have h := (wideIdx_lt _ _ (wcol_mem _ _ hp)).2
  have hne : wd I.cs (wcol I.cs p).2 ≠ 1 := by omega
  unfold colT WInst.wTab digTab
  cases (wcol I.cs p).1 <;> simp [hne]

end ColT

namespace V

section Stages

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (I : WInst R) (P : WProver R) (node : Nat → R)

/-- **Stage 1**: from a bad instance, the word, orthogonality and link values and the first
claim are all true on at most `(tau + 2 kappa + 1 + 2 wide + links) / |S|` of the tuples. -/
theorem stage1 (S : List R) (hS : S.Nodup) (hw : ∀ i, i < I.cs.length → 0 < wd I.cs i)
    (h01 : ∀ p, p < nwide I.cs → ∀ m, m < 2 ^ wd I.cs (wcol I.cs p).2 → ∀ j, j < 2 ^ I.τ →
      colT I.cs I.C p (m + 2 ^ wd I.cs (wcol I.cs p).2 * j) = zero
        ∨ colT I.cs I.C p (m + 2 ^ wd I.cs (wcol I.cs p).2 * j) = one)
    (hra : ∀ j, j < 2 ^ I.τ → I.C.ra j < 2 ^ I.cs.sum) (hwa : ∀ j, j < 2 ^ I.τ → I.C.wa j < 2 ^ I.cs.sum)
    (hbad : ¬ I.data.Good) :
    ((tuples S I.a1).filter (fun u => decide (G1 I P u))).length * S.length
      ≤ (I.τ + (I.cs.sum + I.cs.sum) + (1 + 2 * nwide I.cs + I.data.links)) * S.length ^ I.a1 := by
  have h := twist_wide_zero_check S hS I.data hw h01 hra hwa hbad
  refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ ?_)) h
  intro u hu hG
  obtain ⟨hw', hL, hl, hc⟩ := of_decide_eq_true hG
  apply decide_eq_true
  have := batched_eq I P u (tuples_length S _ u hu) hw' hL hl
  rw [hc, LawfulCommRing.sub_self] at this
  exact this

theorem degSum_mainDegW (cs : List Nat) (τ : Nat) :
    degSum (mainDegW cs) 0 (cs.sum + τ) = cs.sum * 3 + τ * (cs.length + 2) := by
  rw [degSum_add, degSum_const _ 3 cs.sum 0 (fun i hi => by unfold mainDegW; rw [ite_eq_left (by omega)]),
    degSum_const _ (cs.length + 2) τ (0 + cs.sum)
      (fun i hi => by unfold mainDegW; rw [ite_eq_right (by omega)])]

/-- The digit claims give the digit tables' extensions. -/
theorem digits_mle (u : List R) (hxl : (xa I u).length = I.cs.sum) (hd : DigitsOk I P u) :
    ∀ i, i < I.cs.length →
      mle (digTab I.cs I.C.ra I.C.RA i) (digPt I.cs i (xa I u) ++ yc I u) = raE I P u i
        ∧ mle (digTab I.cs I.C.wa I.C.WA i) (digPt I.cs i (xa I u) ++ yc I u) = waE I P u i :=
  fun i hi => ⟨(digClaim_iff _ _ _ _ _ _ _ hxl).mp (hd i hi).1,
    (digClaim_iff _ _ _ _ _ _ _ hxl).mp (hd i hi).2⟩

/-- **Stage 2**: the first sum-check. -/
theorem stage2 (S : List R) (hS : S.Nodup) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node (I.cs.length + 3)) (hd : 0 < I.cs.length) (p : List R)
    (hp : p ∈ tuples S I.a1) (hG : decide (G1 I P p) = false) :
    ((tuples S (I.cs.sum + I.τ)).filter (fun s => decide (G2 I P node (p ++ s)))).length * S.length
      ≤ (I.cs.sum * 3 + I.τ * (I.cs.length + 2)) * S.length ^ (I.cs.sum + I.τ) := by
  have hpl : p.length = I.a1 := tuples_length S _ p hp
  by_cases hC : WordsOk I P p ∧ OrthLOk I P p ∧ LinksOk I P p
  · obtain ⟨hw, hL, hl⟩ := hC
    have hne : claim1 I P p ≠ cubeSum (mainTermsW I.cs (rp I p) (rho I p) (sigma I p) (batch I p) I.C
        I.data.vt) (I.cs.sum + I.τ) := fun h => (of_decide_eq_false hG) ⟨hw, hL, hl, h⟩
    have hsc := sumcheck_sound_terms_nodes S hS node h0 h1 (I.cs.sum + I.τ)
      (mainTermsW I.cs (rp I p) (rho I p) (sigma I p) (batch I p) I.C I.data.vt)
      (mainTermsW_valid _ _ _ _ _ _ _) (mainDegW I.cs)
      (fun m => nodesDistinct_mono node (by unfold mainDegW; split <;> omega) hnd)
      (mainTermsW_deg _ _ _ _ _ _ _ hd) (fun pref => P.main (p ++ pref)) (claim1 I P p) hne
    rw [degSum_mainDegW] at hsc
    refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun s hs hG2 => ?_))) hsc
    have hsl : s.length = I.cs.sum + I.τ := tuples_length S _ s hs
    obtain ⟨hc, _, _, hdg, _, hv⟩ := of_decide_eq_true hG2
    have hul : (p ++ s).length = I.a2 := by rw [List.length_append, hpl, hsl]; rfl
    have hpt : pt1 I (p ++ s) = s := seg_right p s hpl hsl
    have hsplit : pt1 I (p ++ s) = xa I (p ++ s) ++ yc I (p ++ s) := seg_split _ _ _ _
    have hxl : (xa I (p ++ s)).length = I.cs.sum := seg_length _ _ _ (by rw [hul]; woffs)
    have hyl : (yc I (p ++ s)).length = I.τ := seg_length _ _ _ (by rw [hul]; woffs)
    have hrpl : (rp I p).length = I.τ := by unfold rp; rw [List.length_take]; woffs
    have hrho : (rho I p).length = I.cs.sum := seg_length _ _ _ (by woffs)
    have hsig : (sigma I p).length = I.cs.sum := seg_length _ _ _ (by woffs)
    have hc' : run1 I P node (p ++ s) = some (fin1 I P (p ++ s)) := hc
    unfold run1 at hc'
    rw [List.take_left' hpl, claim1_app I P p s (by woffs), hpt] at hc'
    apply decide_eq_true
    rw [hc']
    congr 1
    have hs_eq : s = xa I (p ++ s) ++ yc I (p ++ s) := hpt.symm.trans hsplit
    conv => rhs; rw [hs_eq]
    rw [mainTermsW_evalMle I.cs (rp I p) (rho I p) (sigma I p) _ _ hxl (by rw [hrpl, hyl]) hrho hsig]
    have hdm := digits_mle I P (p ++ s) hxl hdg
    have hP1 : dProd I.cs I.C.ra I.C.RA (xa I (p ++ s)) (yc I (p ++ s))
        = prodTo (raE I P (p ++ s)) I.cs.length := prodTo_congr _ (fun i hi => (hdm i hi).1)
    have hP2 : dProd I.cs I.C.wa I.C.WA (xa I (p ++ s)) (yc I (p ++ s))
        = prodTo (waE I P (p ++ s)) I.cs.length := prodTo_congr _ (fun i hi => (hdm i hi).2)
    have hlin : sumTo (fun q => mul (wideCoefW I.cs (wcol I.cs q).2 (xa I (p ++ s))
          (digPt I.cs (wcol I.cs q).2 (rho I p)) (digPt I.cs (wcol I.cs q).2 (sigma I p))
          ((batch I p).g1 q) ((batch I p).g2 q) ((batch I p).lam q))
          (mle (colT I.cs I.C q) (digPt I.cs (wcol I.cs q).2 (xa I (p ++ s)) ++ yc I (p ++ s))))
          (nwide I.cs)
        = linear I P (p ++ s) := by
      unfold linear
      rw [rho_app I p s (by woffs), sigma_app I p s (by woffs), g1_app I p s (by woffs),
        g2_app I p s (by woffs), lam_app I p s (by woffs)]
      apply sumTo_congr
      intro q hq
      congr 1
      have hi := (wideIdx_lt _ _ (wcol_mem _ _ hq)).1
      unfold colT evOf
      cases hb : (wcol I.cs q).1
      · simp only [Bool.false_eq_true, ite_false]
        exact (hdm _ hi).1
      · simp only [ite_true]
        exact (hdm _ hi).2
    rw [hP1, hP2, hlin]
    unfold fin1
    rw [rp_app I p s (by woffs), gch_app I p s (by woffs), hv]
    rfl
  · have : (tuples S (I.cs.sum + I.τ)).filter (fun s => decide (G2 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨_, hw', hl', _, hL', _⟩ := of_decide_eq_true h
        rw [wordsOk_app I P p s (by woffs)] at hw'
        rw [linksOk_app I P p s (by woffs)] at hl'
        rw [orthLOk_app I P p s (by woffs)] at hL'
        exact hC ⟨hw', hL', hl'⟩)
    rw [this]
    simp

theorem alg_z (a b i X Y : R) : sub (add (sub a i) X) (add (sub b i) Y) = add (sub a b) (sub X Y) := by
  rw [← add_sub_sub_comm]
  congr 1
  rw [sub_eq_add_neg (sub a i), sub_eq_add_neg b i, neg_add, neg_neg, sub_eq_add_neg a i,
    add_add_add_comm, add_left_neg, add_zero, ← sub_eq_add_neg]

/-- The cube sum of the second sum-check is `Val~(r_addr, r_cycle) - Init~(r_addr) +
Σ_A z_A · true L_A`. -/
theorem cube2_eq (u : List R) (hrpl : (rp I u).length = I.τ) (hxl : (xa I u).length = I.cs.sum)
    (hyl : (yc I u).length = I.τ) :
    cubeSum (secondTerms I.cs (rp I u) (rho I u) (sigma I u) (xa I u) (zch I u) I.C (ltT I u) I.inc) I.τ
      = add (sub (mle I.data.vt (xa I u ++ yc I u)) (mle I.init (xa I u)))
          (sumTo (fun q => mul (zch I u q) (mle (fun j => mul (colPt I.cs I.C q (rho I u) j)
            (colPt I.cs I.C q (sigma I u) j)) (rp I u))) (nwide I.cs)) := by
  have h := secondTerms_cubeSum I.cs (rp I u) (rho I u) (sigma I u) (xa I u) (zch I u) I.C
    (ltT I u) I.inc
  rw [hrpl] at h
  rw [h]
  congr 1
  exact cycle_cube I.cs I.τ I.init I.C I.inc (xa I u) (yc I u) hxl hyl

/-- **Stage z**: the orthogonality weights. -/
theorem stagez (S : List R) (hS : S.Nodup) (p : List R) (hp : p ∈ tuples S I.a2)
    (hG : decide (G2 I P node p) = false) :
    ((tuples S (nwide I.cs)).filter (fun s => decide (Gz I P node (p ++ s)))).length * S.length
      ≤ nwide I.cs * S.length ^ nwide I.cs := by
  have hpl : p.length = I.a2 := tuples_length S _ p hp
  by_cases hC : Chk2 I P node p ∧ WordsOk I P p ∧ LinksOk I P p ∧ DigitsOk I P p
  · obtain ⟨c2, hw, hl, hd⟩ := hC
    have hno : ¬ (OrthLOk I P p ∧ valE I P p = mle I.data.vt (xa I p ++ yc I p)) :=
      fun h => (of_decide_eq_false hG) ⟨c2, hw, hl, hd, h.1, h.2⟩
    let tL : Nat → R := fun q => mle (fun j => mul (colPt I.cs I.C q (rho I p) j)
      (colPt I.cs I.C q (sigma I p) j)) (rp I p)
    let v₀ : Nat → R := fun _ => sub (valE I P p) (mle I.data.vt (xa I p ++ yc I p))
    let vs : List (Nat → R) := (List.range (nwide I.cs)).map (fun q _ => sub (oL I P p q) (tL q))
    have hne : ∃ v, v ∈ v₀ :: vs ∧ ∃ x, x < 2 ^ 0 ∧ v x ≠ zero := by
      apply Classical.byContradiction
      intro hz
      apply hno
      have hz' : ∀ v, v ∈ v₀ :: vs → v 0 = zero := fun v hv =>
        Classical.byContradiction (fun h => hz ⟨v, hv, 0, by decide, h⟩)
      refine ⟨fun q hq => ?_, LawfulCommRing.eq_of_sub_eq_zero (hz' v₀ List.mem_cons_self)⟩
      exact LawfulCommRing.eq_of_sub_eq_zero (hz' _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩)))
    have h := batched_zero_count S hS v₀ vs 0 hne
    have hvl : vs.length = nwide I.cs := by simp [vs]
    rw [hvl, Nat.zero_add] at h
    refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun s hs hGz => ?_))) h
    have hsl : s.length = nwide I.cs := tuples_length S _ s hs
    obtain ⟨_, _, _, _, hc⟩ := of_decide_eq_true hGz
    have hrpl : (rp I p).length = I.τ := by unfold rp; rw [List.length_take]; woffs
    have hxl : (xa I p).length = I.cs.sum := seg_length _ _ _ (by rw [hpl]; woffs)
    have hyl : (yc I p).length = I.τ := seg_length _ _ _ (by rw [hpl]; woffs)
    have hzq : ∀ q, q < nwide I.cs → zch I (p ++ s) q = s.getD q zero := by
      intro q hq
      unfold zch
      rw [List.take_of_length_le (by rw [List.length_append, hpl, hsl]; woffs),
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hpl]; omega), hpl, Nat.add_sub_cancel_left]
    rw [cube2_eq I (p ++ s) (by rw [rp_app I p s (by woffs)]; exact hrpl)
      (by rw [xa_app I p s (by woffs)]; exact hxl) (by rw [yc_app I p s (by woffs)]; exact hyl)] at hc
    unfold claim2 at hc
    rw [valE_app I P p s (by woffs), xa_app I p s (by woffs), yc_app I p s (by woffs),
      oL_app I P p s (by woffs), rho_app I p s (by woffs), sigma_app I p s (by woffs),
      rp_app I p s (by woffs)] at hc
    have hd0 := congrArg (fun x => sub x (add (sub (mle I.data.vt (xa I p ++ yc I p)) (mle I.init (xa I p)))
      (sumTo (fun q => mul (zch I (p ++ s) q) (tL q)) (nwide I.cs)))) hc
    rw [LawfulCommRing.sub_self, alg_z, ← sumTo_sub] at hd0
    apply decide_eq_true
    show linComb (v₀ 0) (vs.map (fun v => v 0)) s = zero
    rw [List.map_map, linComb_add, linComb_range]
    refine Eq.trans ?_ hd0
    congr 1
    apply sumTo_congr
    intro q hq
    rw [hzq q hq, ← LawfulCommRing.mul_sub]
    rfl
  · have : (tuples S (nwide I.cs)).filter (fun s => decide (Gz I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨a, b, c, d, _⟩ := of_decide_eq_true h
        rw [chk2_app I P node p s (by woffs)] at a
        rw [wordsOk_app I P p s (by woffs)] at b
        rw [linksOk_app I P p s (by woffs)] at c
        rw [digitsOk_app I P p s (by woffs)] at d
        exact hC ⟨a, b, c, d⟩)
    rw [this]
    simp

end Stages

end V

end Wide

end Dsig.Piop.Twist
