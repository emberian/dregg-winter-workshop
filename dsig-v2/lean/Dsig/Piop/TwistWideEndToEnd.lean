/-
# `Dsig.Piop.TwistWideEndToEnd` — soundness of the Twist verifier with one-hot digits

`twist_wide_sound`: for digit widths with at least one digit wider than one bit, 0/1-valued
one-hot tables, addresses below `2^kappa`, six lane bits and any prover strategy, if it is not
the case that every one-hot digit vector is a unit vector, the address bits are tied to it by
(L), and the trace the addresses define is consistent (`WInst.Good`), then the challenge tuples
on which the verifier accepts and every output claim holds number at most
`twistErrorNumerator kappa tau d wide links · |S|^(n - 1)`.

`twist_wide_sound_binExt` is the same statement at `BinExt320` with the Rust node map.
-/
import Dsig.Piop.TwistWideStages
import Dsig.Piop.TwistEndToEndBinExt

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing

namespace Wide

namespace WInst

variable {R : Type} [LawfulField R] (I : WInst R)

/-- The trace the columns describe. -/
def trace : Nat → Cycle R := fun j => ⟨I.C.ra j, wordOf I.lw I.Lrv j, I.C.wa j, wordOf I.lw I.Lwv j⟩

/-- The address column of one-hot column `p`. -/
def addr (p : Nat) : Nat → Nat := if (wcol I.cs p).1 then I.C.wa else I.C.ra

/-- **The good case**, on the committed tables: every one-hot digit vector is a unit vector,
(L) ties it to the address bits, and the trace the addresses define is consistent. -/
abbrev Good : Prop :=
  (∀ p, p < nwide I.cs → ∀ j, j < 2 ^ I.τ →
      IsUnitVector (fun m => I.wTab p (m + 2 ^ wd I.cs (wcol I.cs p).2 * j)) (2 ^ wd I.cs (wcol I.cs p).2))
    ∧ (∀ p, p < nwide I.cs → ∀ j, j < 2 ^ I.τ → ∀ t, t < wd I.cs (wcol I.cs p).2 →
      bitVal ((I.addr p j).testBit (off I.cs (wcol I.cs p).2 + t))
        = lW I.cs (wcol I.cs p).2 (I.wTab p) t j)
    ∧ TrueInc I.init I.trace I.inc (2 ^ I.τ) ∧ Consistent I.init I.trace (2 ^ I.τ)

theorem good_of_data (h : I.data.Good) : I.Good := by
  obtain ⟨hu, hl, ht, hc⟩ := h
  refine ⟨fun p hp j hj => ?_, fun p hp j hj t ht' => ?_, ht, hc⟩
  · rw [← colT_eq_wTab I p hp]; exact hu p hp j hj
  · rw [← colT_eq_wTab I p hp]; exact hl p hp j hj t ht'

end WInst

namespace V

section Stages

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (I : WInst R) (P : WProver R) (node : Nat → R)

/-- **Stage 3**: the second sum-check. -/
theorem stage3 (S : List R) (hS : S.Nodup) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node (I.cs.length + 3)) (hd : 0 < I.cs.length) (p : List R)
    (hp : p ∈ tuples S I.az) (hG : decide (Gz I P node p) = false) :
    ((tuples S I.τ).filter (fun s => decide (G3 I P node (p ++ s)))).length * S.length
      ≤ (I.τ * max (I.cs.length + 2) 3) * S.length ^ I.τ := by
  have hpl : p.length = I.az := tuples_length S _ p hp
  by_cases hC : Chk2 I P node p ∧ WordsOk I P p ∧ LinksOk I P p ∧ DigitsOk I P p
  · obtain ⟨c2, hw, hl, hdg⟩ := hC
    have hne : claim2 I P p ≠ cubeSum (secondTerms I.cs (rp I p) (rho I p) (sigma I p) (xa I p)
        (zch I p) I.C (ltT I p) I.inc) I.τ := fun h => (of_decide_eq_false hG) ⟨c2, hw, hl, hdg, h⟩
    have hsc := sumcheck_sound_terms_nodes S hS node h0 h1 I.τ
      (secondTerms I.cs (rp I p) (rho I p) (sigma I p) (xa I p) (zch I p) I.C (ltT I p) I.inc)
      (secondTerms_valid _ _ _ _ _ _ _ _ _) (fun _ => max (I.cs.length + 2) 3)
      (fun _ => nodesDistinct_mono node (by omega) hnd) (secondTerms_deg _ _ _ _ _ _ _ _ _)
      (fun pref => P.cycle (p ++ pref)) (claim2 I P p) hne
    rw [degSum_const _ (max (I.cs.length + 2) 3) I.τ 0 (fun _ _ => rfl)] at hsc
    refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun s hs hG3 => ?_))) hsc
    have hsl : s.length = I.τ := tuples_length S _ s hs
    obtain ⟨_, _, _, _, hc3, hd2, ho, hi⟩ := of_decide_eq_true hG3
    have hr2 : r2 I (p ++ s) = s := seg_right p s hpl hsl
    have hxl : (xa I p).length = I.cs.sum := seg_length _ _ _ (by rw [hpl]; woffs)
    have hyl : (yc I p).length = I.τ := seg_length _ _ _ (by rw [hpl]; woffs)
    have hrpl : (rp I p).length = I.τ := by unfold rp; rw [List.length_take]; woffs
    have hrho : (rho I p).length = I.cs.sum := seg_length _ _ _ (by woffs)
    have hsig : (sigma I p).length = I.cs.sum := seg_length _ _ _ (by woffs)
    have hc3' : run2 I P node (p ++ s) = some (fin2 I P (p ++ s)) := hc3
    unfold run2 at hc3'
    rw [List.take_left' hpl, claim2_app I P p s (by woffs), hr2] at hc3'
    apply decide_eq_true
    rw [hc3']
    congr 1
    rw [secondTerms_evalMle I.cs (rp I p) (rho I p) (sigma I p) (xa I p) (zch I p) I.C (ltT I p) I.inc
      s hxl hrho hsig (by rw [hrpl, hsl])]
    have hlt : mle (ltT I p) s = ltPoints s (yc I p) := by
      have := mle_ltTab s (yc I p) (by rw [hsl, hyl])
      rw [hsl] at this
      exact this
    have hW : prodTo (fun i => mle (digTab I.cs I.C.wa I.C.WA i) (digPt I.cs i (xa I p) ++ s)) I.cs.length
        = prodTo (wa2E I P (p ++ s)) I.cs.length := prodTo_congr _ (fun i hi => by
      have h := hd2 i hi
      rw [xa_app I p s (by woffs), hr2] at h
      exact (digClaim_iff _ _ _ _ _ _ _ hxl).mp h)
    have hO : sumTo (fun q => mul (mul (zch I p q) (mle (colT I.cs I.C q) (digPt I.cs (wcol I.cs q).2
          (rho I p) ++ s))) (mle (colT I.cs I.C q) (digPt I.cs (wcol I.cs q).2 (sigma I p) ++ s)))
          (nwide I.cs)
        = sumTo (fun q => mul (mul (zch I (p ++ s) q) (oR I P (p ++ s) q)) (oS I P (p ++ s) q))
          (nwide I.cs) := by
      apply sumTo_congr
      intro q hq
      obtain ⟨hoR, hoS⟩ := ho q hq
      rw [rho_app I p s (by woffs), hr2] at hoR
      rw [sigma_app I p s (by woffs), hr2] at hoS
      rw [zch_app I p s (by woffs), colT_eq_wTab I q hq, hoR, hoS]
    rw [hW, hO, hlt]
    unfold fin2
    rw [hr2, yc_app I p s (by woffs), rp_app I p s (by woffs), hi, hr2]
  · have : (tuples S I.τ).filter (fun s => decide (G3 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨a, b, c, d, _⟩ := of_decide_eq_true h
        rw [chk2_app I P node p s (by woffs)] at a
        rw [wordsOk_app I P p s (by woffs)] at b
        rw [linksOk_app I P p s (by woffs)] at c
        rw [digitsOk_app I P p s (by woffs)] at d
        exact hC ⟨a, b, c, d⟩)
    rw [this]
    simp

/-- **Stage 4**: the four lane scalars batch the word claims. -/
theorem stage4 (S : List R) (hS : S.Nodup) (p : List R) (hp : p ∈ tuples S I.a3)
    (hG : decide (G3 I P node p) = false) :
    ((tuples S 4).filter (fun s => decide (G4 I P node (p ++ s)))).length * S.length
      ≤ 4 * S.length ^ 4 := by
  have hpl : p.length = I.a3 := tuples_length S _ p hp
  by_cases hC : Chk2 I P node p ∧ Chk3 I P node p ∧ LinksOk I P p ∧ DigitsOk I P p
      ∧ Digits2Ok I P p ∧ OrthOk I P p
  · obtain ⟨c2, c3, l, d, d2, o⟩ := hC
    have hwi : ¬ (WordsOk I P p ∧ incE I P p = mle I.inc (r2 I p)) :=
      fun h => (of_decide_eq_false hG) ⟨c2, h.1, l, d, c3, d2, o, h.2⟩
    let as := List.zipWith sub (vals I P p) (trues I p)
    have hasl : as.length = 4 := rfl
    have hne : ∃ a, a ∈ as ∧ a ≠ zero := by
      apply Classical.byContradiction
      intro hno
      have hz : ∀ a, a ∈ as → a = zero :=
        fun a ha => Classical.byContradiction (fun h => hno ⟨a, ha, h⟩)
      apply hwi
      refine ⟨⟨eq_of_sub_eq_zero (hz _ ?_), eq_of_sub_eq_zero (hz _ ?_),
        eq_of_sub_eq_zero (hz _ ?_)⟩, eq_of_sub_eq_zero (hz _ ?_)⟩ <;> simp [as, vals, trues]
    have hlz := lin_zero_count S hS as hne
    rw [hasl] at hlz
    refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun s hs hG4 => ?_))) hlz
    have hsl : s.length = 4 := tuples_length S _ s hs
    obtain ⟨_, _, _, _, _, _, h3⟩ := of_decide_eq_true hG4
    have hes : es I (p ++ s) = s := seg_right p s hpl hsl
    unfold claim3 at h3
    rw [vals_app I P p s (by woffs), trues_app I p s (by woffs), hes] at h3
    apply decide_eq_true
    rw [linComb_eq_dot, zero_add]
    show dotList s (List.zipWith sub (vals I P p) (trues I p)) = zero
    rw [dotList_sub s (vals I P p) (trues I p) rfl]
    rw [linComb_eq_dot, linComb_eq_dot, zero_add, zero_add] at h3
    rw [h3, LawfulCommRing.sub_self]
  · have : (tuples S 4).filter (fun s => decide (G4 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨a, b, c, d, e, f, _⟩ := of_decide_eq_true h
        rw [chk2_app I P node p s (by woffs)] at a
        rw [chk3_app I P node p s (by woffs)] at b
        rw [linksOk_app I P p s (by woffs)] at c
        rw [digitsOk_app I P p s (by woffs)] at d
        rw [digits2Ok_app I P p s (by woffs)] at e
        rw [orthOk_app I P p s (by woffs)] at f
        exact hC ⟨a, b, c, d, e, f⟩)
    rw [this]
    simp

/-- **Stage 5**: the lane sum-check. -/
theorem stage5 (S : List R) (hS : S.Nodup) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node (I.cs.length + 3)) (hlw : I.lw.length = 6)
    (p : List R) (hp : p ∈ tuples S I.a4) (hG : decide (G4 I P node p) = false) :
    ((tuples S 6).filter (fun s => decide (G5 I P node (p ++ s)))).length * S.length
      ≤ 12 * S.length ^ 6 := by
  have hpl : p.length = I.a4 := tuples_length S _ p hp
  by_cases hC : Chk2 I P node p ∧ Chk3 I P node p ∧ LinksOk I P p ∧ DigitsOk I P p
      ∧ Digits2Ok I P p ∧ OrthOk I P p
  · obtain ⟨c2, c3, l, d, d2, o⟩ := hC
    have h3 : claim3 I P p ≠ linComb zero (trues I p) (es I p) :=
      fun h => (of_decide_eq_false hG) ⟨c2, c3, l, d, d2, o, h⟩
    let Ls : List (Nat → R) := [laneFold I.lw I.Lrv (rp I p), laneFold I.lw I.Lwv (rp I p),
      laneFold I.lw I.Linc (rp I p), laneFold I.lw I.Linc (r2 I p)]
    let ts := linTerms (laneVal I.lw) (es I p) Ls
    have hcube : cubeSum ts 6 = dotList (es I p) (trues I p) := by
      unfold cubeSum
      rw [← hlw, sumTo_congr _ (fun u _ => evalTerms_linTerms (laneVal I.lw) (es I p) Ls u),
        sumTo_dot]
      congr 1
      simp only [Ls, List.map_cons, List.map_nil, sum_laneFold, trues, WInst.inc]
    have hne : claim3 I P p ≠ cubeSum ts 6 := by
      rw [hcube]
      intro h
      apply h3
      rw [h, linComb_eq_dot, zero_add]
    have hvalid : TermsValid ts := by
      intro t ht f hf
      obtain ⟨c, tab, rfl⟩ := linTerms_mem _ _ _ t ht
      rcases List.mem_cons.mp hf with rfl | hf
      · exact Factor.full_valid _
      · rcases List.mem_singleton.mp hf with rfl
        exact Factor.full_valid _
    have hsc := sumcheck_sound_terms_nodes S hS node h0 h1 6 ts hvalid (fun _ => 2)
      (fun _ => nodesDistinct_mono node (by omega) hnd)
      (fun t ht i => by
        obtain ⟨c, tab, rfl⟩ := linTerms_mem _ _ _ t ht
        exact List.length_filter_le _ _)
      (fun pref => P.lane (p ++ pref)) (claim3 I P p) hne
    rw [degSum_const _ 2 6 0 (fun _ _ => rfl)] at hsc
    refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun s hs hG5 => ?_))) hsc
    have hsl : s.length = 6 := tuples_length S _ s hs
    obtain ⟨⟨_, _, c5⟩, _, _, _, _, hl⟩ := of_decide_eq_true hG5
    have hlp : lp I (p ++ s) = s := seg_right p s hpl hsl
    have c5' : run3 I P node (p ++ s) = some (fin3 I P (p ++ s)) := c5
    unfold run3 at c5'
    rw [List.take_left' hpl, claim3_app I P p s (by woffs), hlp] at c5'
    apply decide_eq_true
    rw [c5']
    congr 1
    rw [evalMle_linTerms, mle_laneVal I.lw s (by rw [hlw, hsl])]
    unfold fin3
    rw [hlp, es_app I p s (by woffs), linComb_eq_dot, zero_add, hl, hlp,
      rp_app I p s (by woffs), r2_app I p s (by woffs)]
    simp only [Ls, List.map_cons, List.map_nil, mle_laneFold I.lw _ _ s (by rw [hlw, hsl])]
  · have : (tuples S 6).filter (fun s => decide (G5 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨⟨a, b, _⟩, d, e, f, c, _⟩ := of_decide_eq_true h
        rw [chk2_app I P node p s (by woffs)] at a
        rw [chk3_app I P node p s (by woffs)] at b
        rw [linksOk_app I P p s (by woffs)] at c
        rw [digitsOk_app I P p s (by woffs)] at d
        rw [digits2Ok_app I P p s (by woffs)] at e
        rw [orthOk_app I P p s (by woffs)] at f
        exact hC ⟨a, b, c, d, e, f⟩)
    rw [this]
    simp

end Stages

end V

/-! ## The end-to-end statement -/

section Sound

variable {R : Type} [LawfulField R] [DecidableEq R]

theorem wide_numerator (κ τ d nw links : Nat) (hnw : 0 < nw) :
    τ + (κ + κ) + (1 + 2 * nw + links) + (κ * 3 + τ * (d + 2)) + nw + τ * max (d + 2) 3 + 4 + 12
      = twistErrorNumerator κ τ d nw links := by
  unfold twistErrorNumerator
  rw [ite_eq_right (by omega)]
  have e : (d + 3) * τ = (d + 2) * τ + τ := by
    rw [Nat.add_mul, Nat.add_mul]
    omega
  rw [Nat.mul_comm τ (d + 2), Nat.mul_comm τ (max (d + 2) 3), e]
  generalize (d + 2) * τ = m
  generalize max (d + 2) 3 * τ = M
  omega

open V in
/-- **Soundness of the Twist verifier with one-hot digits.**  For digit widths `cs` (all
positive, at least one wider than one bit), 0/1-valued one-hot tables, addresses below
`2^kappa` on the `2^tau` cycles, lane-bit word tables on six lane bits, a public initial memory
and any prover strategy: if it is not the case that every one-hot digit vector is a unit vector,
(L) ties the address bits to it, and the trace the addresses define is consistent, then the
challenge tuples on which the verifier accepts and every output claim holds on the columns'
extensions number at most `twistErrorNumerator kappa tau d wide links · |S|^(n - 1)`. -/
theorem twist_wide_sound (I : WInst R) (S : List R) (hS : S.Nodup) (node : Nat → R)
    (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node (I.cs.length + 3))
    (hwide : 0 < nwide I.cs) (hw : ∀ i, i < I.cs.length → 0 < wd I.cs i)
    (h01 : ∀ p, p < nwide I.cs → ∀ m, m < 2 ^ wd I.cs (wcol I.cs p).2 → ∀ j, j < 2 ^ I.τ →
      I.wTab p (m + 2 ^ wd I.cs (wcol I.cs p).2 * j) = zero
        ∨ I.wTab p (m + 2 ^ wd I.cs (wcol I.cs p).2 * j) = one)
    (hra : ∀ j, j < 2 ^ I.τ → I.C.ra j < 2 ^ I.cs.sum) (hwa : ∀ j, j < 2 ^ I.τ → I.C.wa j < 2 ^ I.cs.sum)
    (hlw : I.lw.length = 6) (P : WProver R) (hbad : ¬ I.Good) :
    ((tuples S I.a5).filter (fun t => decide (Accepts I P node t ∧ ClaimsHold I P t))).length
        * S.length
      ≤ twistErrorNumerator I.cs.sum I.τ I.cs.length (nwide I.cs) I.data.links * S.length ^ I.a5 := by
  have hd := nwide_pos_length I.cs hwide
  have h01' : ∀ p, p < nwide I.cs → ∀ m, m < 2 ^ wd I.cs (wcol I.cs p).2 → ∀ j, j < 2 ^ I.τ →
      colT I.cs I.C p (m + 2 ^ wd I.cs (wcol I.cs p).2 * j) = zero
        ∨ colT I.cs I.C p (m + 2 ^ wd I.cs (wcol I.cs p).2 * j) = one := by
    intro p hp m hm j hj
    rw [colT_eq_wTab I p hp]
    exact h01 p hp m hm j hj
  have h1' := stage1 I P S hS hw h01' hra hwa (fun h => hbad (I.good_of_data h))
  have h2 := count_compose S I.a1 (I.cs.sum + I.τ) _ _ (fun u => decide (G1 I P u))
    (fun u => decide (G2 I P node u)) h1'
    (fun p hp hG => stage2 I P node S hS h0 h1 hnd hd p hp hG)
  have hz := count_compose S I.a2 (nwide I.cs) _ _ (fun u => decide (G2 I P node u))
    (fun u => decide (Gz I P node u)) h2 (fun p hp hG => stagez I P node S hS p hp hG)
  have h3 := count_compose S I.az I.τ _ _ (fun u => decide (Gz I P node u))
    (fun u => decide (G3 I P node u)) hz
    (fun p hp hG => stage3 I P node S hS h0 h1 hnd hd p hp hG)
  have h4 := count_compose S I.a3 4 _ _ (fun u => decide (G3 I P node u))
    (fun u => decide (G4 I P node u)) h3 (fun p hp hG => stage4 I P node S hS p hp hG)
  have h5 := count_compose S I.a4 6 _ _ (fun u => decide (G4 I P node u))
    (fun u => decide (G5 I P node u)) h4
    (fun p hp hG => stage5 I P node S hS h0 h1 hnd hlw p hp hG)
  rw [wide_numerator I.cs.sum I.τ I.cs.length (nwide I.cs) I.data.links hwide] at h5
  exact h5

end Sound

open Dsig.BinField in
open V in
/-- **Soundness of the Twist verifier with one-hot digits over `GF(2^320)`.**  With challenges
drawn from all of `BinExt320` and the Rust node map `domain_node(i) = GF2_64(i)`, under the
hypotheses of `twist_wide_sound` and `d + 3 ≤ 2^64`. -/
theorem twist_wide_sound_binExt (I : WInst BinExt320) (hd : I.cs.length + 3 ≤ 2 ^ 64)
    (hwide : 0 < nwide I.cs) (hw : ∀ i, i < I.cs.length → 0 < wd I.cs i)
    (h01 : ∀ p, p < nwide I.cs → ∀ m, m < 2 ^ wd I.cs (wcol I.cs p).2 → ∀ j, j < 2 ^ I.τ →
      I.wTab p (m + 2 ^ wd I.cs (wcol I.cs p).2 * j) = CommRingOps.zero
        ∨ I.wTab p (m + 2 ^ wd I.cs (wcol I.cs p).2 * j) = CommRingOps.one)
    (hra : ∀ j, j < 2 ^ I.τ → I.C.ra j < 2 ^ I.cs.sum) (hwa : ∀ j, j < 2 ^ I.τ → I.C.wa j < 2 ^ I.cs.sum)
    (hlw : I.lw.length = 6) (P : WProver BinExt320) (hbad : ¬ I.Good) :
    ((tuples BinExt320.elems I.a5).filter
        (fun t => decide (Accepts I P binNode t ∧ ClaimsHold I P t))).length * 2 ^ 320
      ≤ twistErrorNumerator I.cs.sum I.τ I.cs.length (nwide I.cs) I.data.links * (2 ^ 320) ^ I.a5 := by
  have h := twist_wide_sound I BinExt320.elems BinExt320.nodup_elems binNode binNode_zero
    binNode_one (binNode_distinct _ hd) hwide hw h01 hra hwa hlw P hbad
  rwa [BinExt320.length_elems] at h

end Wide

end Dsig.Piop.Twist
