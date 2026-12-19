-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSegStages

/-!
# `Dsig.Piop.TwistSegSound` — soundness of the segment verifier

The remaining states of a segment's run:

* `stage4`: the reduction (degree `max(d + 1, 3)`, `τ` rounds) restores the row at `r_6`;
* `stage5`: the row point (`rv`) restores the row claim;
* `stageB`: `b*` (at most 1) restores the snapshots' blinded words from false snapshot values;
* `stage6`: the `e`s (at most 1) restore the words the lane sum-check reduces;
* `stage7`: the lane sum-check (degree 2, `L` rounds) restores the consumer's read claim and the
  snapshot claims.

`twist_seg_sound_tables`: if the tables are not good or the final snapshot is not the memory after
the last cycle, the accepting tuples on which every claim holds number at most
`segErrorNumerator · |S|^(n - 1)`.
-/

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing

namespace Shared

namespace G

section States

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (I : GInst R) (P : GProver R) (node : Nat → R)

/-- The table and the point of the lane sum-check's word `c`. -/
def tabC (c : Nat) : Nat → R := if c = 0 then I.Rv else if c = 1 then I.Mf else I.Mi
def ptC (u : List R) (c : Nat) : List R :=
  if c = 0 then V.rho I.toSInst u ++ V.rp I.toSInst u else V.xa I.toSInst u ++ [bst I u]
/-- The true words: the consumer's read word, the snapshots' blinded words at `r_addr`. -/
def TW (u : List R) (c : Nat) : R :=
  if c = 0 then V.TRv I.toSInst u else if c = 1 then blend (bst I u) (FdT I u) (FbT I u) else blend (bst I u) (IdT I u) (IbT I u)

abbrev G4 (u : List R) : Prop :=
  Chk1 I P node u ∧ Chk2 I P node u ∧ V.RvGood I.toSInst P.toSProver u ∧ LinksOk I P u ∧ MemGood I P u
    ∧ Chk3 I P node u ∧ ∀ e, e < I.rowUsed → rowM I P u e = I.trueRow (r6 I u) e
abbrev G5 (u : List R) : Prop :=
  Chk1 I P node u ∧ Chk2 I P node u ∧ V.RvGood I.toSInst P.toSProver u ∧ LinksOk I P u ∧ MemGood I P u
    ∧ Chk3 I P node u ∧ RowOk I P u
abbrev GB (u : List R) : Prop :=
  Chk1 I P node u ∧ Chk2 I P node u ∧ LinksOk I P u ∧ Chk3 I P node u ∧ RowOk I P u
    ∧ ∀ c, c < I.nE → word I P u c = TW I u c
abbrev G6 (u : List R) : Prop :=
  Chk1 I P node u ∧ Chk2 I P node u ∧ LinksOk I P u ∧ Chk3 I P node u ∧ RowOk I P u
    ∧ claim4 I P u = sumTo (fun c => mul (ech I u c) (TW I u c)) I.nE
abbrev G7 (u : List R) : Prop := Accepts I P node u ∧ ClaimsHold I P u

variable (p s : List R)

theorem ptC_app (h : I.cb ≤ p.length) : ptC I (p ++ s) = ptC I p := by
  funext c; unfold ptC
  rw [V.rho_app I.toSInst p s (by goffs), V.rp_app I.toSInst p s (by goffs), V.xa_app I.toSInst p s (by goffs),
    bst_app I p s h]
theorem TW_app (h : I.cb ≤ p.length) : TW I (p ++ s) = TW I p := by
  funext c; unfold TW
  rw [V.TRv_app I.toSInst p s (by goffs), bst_app I p s h, fdT_app I p s (by goffs), fbT_app I p s (by goffs),
    idT_app I p s (by goffs), ibT_app I p s (by goffs)]

end States

section Lemmas

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (I : GInst R)

/-- `M~(xs ++ [b]) = (1 + b) M~(xs, 0) + b M~(xs, 1)` in characteristic 2. -/
theorem mle_snoc (h2 : Char2 R) (v : Nat → R) (xs : List R) (b : R) :
    mle v (xs ++ [b]) = blend b (mle v xs) (mle (fun k => v (k + 2 ^ xs.length)) xs) := by
  rw [mle_append]
  unfold mle
  simp only [foldAll]
  unfold foldLow blend
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one, sub_char2 h2]
  simp only [right_distrib, left_distrib, one_mul]
  ac_rfl

/-- The true words are the extensions of the tables' words at their points. -/
theorem TW_eq (h2 : Char2 R) (u : List R)
    (hx : (V.xa I.toSInst u).length = I.κ) (c : Nat) (hc : c < I.nE) :
    TW I u c = mle (wordOf I.lw (tabC I c)) (ptC I u c) := by
  unfold TW tabC ptC
  by_cases h0 : c = 0
  · simp only [h0, ↓reduceIte]; rfl
  · by_cases h1 : c = 1
    · simp only [h1, ↓reduceIte, Nat.one_ne_zero]
      rw [mle_snoc h2, hx]; rfl
    · have hic : I.ic = true := by
        unfold GInst.nE at hc; split at hc <;> first | assumption | omega
      simp only [h0, h1, ↓reduceIte]
      rw [mle_snoc h2, hx]
      rfl

theorem cubeSum_rangeMap (f : Nat → Term R) (m : Nat) : ∀ n,
    cubeSum ((List.range n).map f) m = sumTo (fun c => cubeSum [f c] m) n
  | 0 => by simp [cubeSum, sumTo, evalTerms, sumTo_eq_zero]
  | n + 1 => by
    rw [List.range_succ, List.map_append, Wide.cubeSum_append, cubeSum_rangeMap f m n]
    rfl

theorem evalMle_rangeMap (f : Nat → Term R) (rs : List R) : ∀ n,
    evalMle ((List.range n).map f) rs = sumTo (fun c => evalMle [f c] rs) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, evalMle_append, evalMle_rangeMap f rs n]
    rfl

end Lemmas

section Stages

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (I : GInst R) (P : GProver R) (node : Nat → R)

/-- **Stage 4**: the reduction sum-check. -/
theorem stage4 (S : List R) (hS : S.Nodup) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node (I.redDeg + 1)) (hd : 0 < I.d) (p : List R) (hp : p ∈ tuples S I.c3)
    (hG : decide (G3 I P node p) = false) :
    ((tuples S I.τ).filter (fun s => decide (G4 I P node (p ++ s)))).length * S.length
      ≤ (I.τ * I.redDeg) * S.length ^ I.τ := by
  have hpl : p.length = I.c3 := tuples_length S _ p hp
  have hyl : (V.yc I.toSInst p).length = I.τ := V.seg_len _ _ _ (by rw [hpl]; goffs)
  have hrl : (V.rp I.toSInst p).length = I.τ := by unfold V.rp; rw [List.length_take]; goffs
  have hr5l : (r5 I p).length = I.τ := V.seg_len _ _ _ (by rw [hpl]; goffs)
  by_cases hC : Chk1 I P node p ∧ Chk2 I P node p ∧ V.RvGood I.toSInst P.toSProver p ∧ LinksOk I P p ∧ MemGood I P p
  · obtain ⟨c1, c2, hrv, hl, hmg⟩ := hC
    have hne : claim3 I P p ≠ cubeSum (redT I p) I.τ := fun h => (of_decide_eq_false hG) ⟨c1, c2, hrv, hl, hmg, h⟩
    have hsc := sumcheck_sound_terms_nodes S hS node h0 h1 I.τ (redT I p)
      (tfull_valid (I.redTerms_full _ _ _ _ _ _ _ _ _ _ _ _)) (fun _ => I.redDeg) (fun _ => hnd)
      (fun t ht i => Nat.le_trans (termDeg_le_len t i) (I.redTerms_len hd _ _ _ _ _ _ _ _ _ _ _ _ t ht))
      (fun pref => P.reduce (p ++ pref)) (claim3 I P p) hne
    rw [degSum_const _ I.redDeg _ 0 (fun _ _ => rfl)] at hsc
    refine count_mono S _ _ _ _ (fun s hs hG4 => ?_) hsc
    have hsl : s.length = I.τ := tuples_length S _ s hs
    obtain ⟨_, _, _, _, _, c3, hrow⟩ := of_decide_eq_true hG4
    have hr6 : r6 I (p ++ s) = s := seg_right p s hpl hsl
    have hc3 : run3 I P node (p ++ s) = some (fin3 I P (p ++ s)) := c3
    unfold run3 at hc3
    rw [List.take_left' hpl, claim3_app I P p s (by goffs), hr6] at hc3
    apply decide_eq_true
    rw [hc3]
    congr 1
    rw [fin3_true I P (p ++ s) hd (by rw [V.yc_app I.toSInst p s (by goffs)]; exact hyl)
      (by rw [r5_app I p s (by goffs)]; exact hr5l) (by rw [V.rp_app I.toSInst p s (by goffs)]; exact hrl)
      (by rw [hr6, hsl]) hrow, redT_app I p s (by goffs), hr6]
  · have : (tuples S I.τ).filter (fun s => decide (G4 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨a, b, c, d, e, _⟩ := of_decide_eq_true h
        rw [chk1_app I P node p s (by goffs)] at a
        rw [chk2_app I P node p s (by goffs)] at b
        rw [V.rvGood_app I.toSInst P.toSProver p s (by goffs)] at c
        rw [linksOk_app I P p s (by goffs)] at d
        rw [memGood_app I P p s (by goffs)] at e
        exact hC ⟨a, b, c, d, e⟩)
    rw [this]; simp

/-- **Stage 5**: the row point. -/
theorem stage5 (S : List R) (hS : S.Nodup) (hrv : I.rowUsed ≤ 2 ^ I.rv) (p : List R) (hp : p ∈ tuples S I.c4)
    (hG : decide (G4 I P node p) = false) :
    ((tuples S I.rv).filter (fun s => decide (G5 I P node (p ++ s)))).length * S.length
      ≤ I.rv * S.length ^ I.rv := by
  have hpl : p.length = I.c4 := tuples_length S _ p hp
  by_cases hC : Chk1 I P node p ∧ Chk2 I P node p ∧ V.RvGood I.toSInst P.toSProver p ∧ LinksOk I P p
      ∧ MemGood I P p ∧ Chk3 I P node p
  · obtain ⟨c1, c2, hrv', hl, hmg, c3⟩ := hC
    have hbad : ∃ e, e < I.rowUsed ∧ rowM I P p e ≠ I.trueRow (r6 I p) e :=
      Classical.byContradiction (fun hno => (of_decide_eq_false hG) ⟨c1, c2, hrv', hl, hmg, c3, fun e he =>
        Classical.byContradiction (fun hne => hno ⟨e, he, hne⟩)⟩)
    obtain ⟨e0, he0, hne0⟩ := hbad
    let D : Nat → R := fun e => sub (if e < I.rowUsed then rowM I P p e else zero) (I.trueRow (r6 I p) e)
    have hz := mle_zero_count S hS D I.rv ⟨e0, by omega, by
      intro h
      apply hne0
      have := (LawfulIntegralDomain.sub_eq_zero_iff _ _).mp h
      simp only [he0, ↓reduceIte] at this
      exact this⟩
    refine count_mono S _ _ _ _ (fun s hs hG5 => ?_) hz
    have hsl : s.length = I.rv := tuples_length S _ s hs
    obtain ⟨_, _, _, _, _, _, hrow⟩ := of_decide_eq_true hG5
    have hrp : rowPt I (p ++ s) = s := seg_right p s hpl hsl
    unfold RowOk at hrow
    rw [rowM_app I P p s (by goffs), hrp, r6_app I p s (by goffs), V.mle_Rw I.toSInst s _ hsl] at hrow
    apply decide_eq_true
    rw [mle_eq_sum, hsl]
    simp only [D, LawfulCommRing.mul_sub]
    rw [V.sumTo_sub', ← hrow]
    have hext : sumTo (fun e => mul (eqTab s e) (if e < I.rowUsed then rowM I P p e else zero)) (2 ^ I.rv)
        = sumTo (fun e => mul (rowM I P p e) (eqTab s e)) I.rowUsed := by
      obtain ⟨k, hk⟩ : ∃ k, 2 ^ I.rv = I.rowUsed + k := ⟨2 ^ I.rv - I.rowUsed, by omega⟩
      rw [hk, sumTo_split, sumTo_eq_zero k (fun i _ => by
        simp only [show ¬ (I.rowUsed + i < I.rowUsed) by omega, ↓reduceIte, LawfulCommRing.mul_zero]), add_zero]
      apply sumTo_congr
      intro e he
      simp only [he, ↓reduceIte]
      exact mul_comm _ _
    rw [hext, LawfulCommRing.sub_self]
  · have : (tuples S I.rv).filter (fun s => decide (G5 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨a, b, c, d, e, f, _⟩ := of_decide_eq_true h
        rw [chk1_app I P node p s (by goffs)] at a
        rw [chk2_app I P node p s (by goffs)] at b
        rw [V.rvGood_app I.toSInst P.toSProver p s (by goffs)] at c
        rw [linksOk_app I P p s (by goffs)] at d
        rw [memGood_app I P p s (by goffs)] at e
        rw [chk3_app I P node p s (by goffs)] at f
        exact hC ⟨a, b, c, d, e, f⟩)
    rw [this]; simp

/-- A blinded word catches a false pair: `(1 + b) m0 + b m1 = (1 + b) t0 + b t1` for at most one `b`
unless `(m0, m1) = (t0, t1)`. -/
theorem blend_count (h2 : Char2 R) (S : List R) (hS : S.Nodup) (m0 m1 t0 t1 : R) (hne : ¬ (m0 = t0 ∧ m1 = t1)) :
    ((tuples S 1).filter (fun s => decide (blend (s.getD 0 zero) m0 m1 = blend (s.getD 0 zero) t0 t1))).length * S.length
      ≤ 1 * S.length ^ 1 := by
  let d0 := add m0 t0
  let d1 := add m1 t1
  have key : ∀ b : R, blend b m0 m1 = blend b t0 t1 ↔ linComb d0 [add d0 d1] [b] = zero := by
    intro b
    rw [← V.add_eq_zero_char2 h2]
    show _ ↔ add d0 (mul b (add d0 d1)) = zero
    have e : add (blend b m0 m1) (blend b t0 t1)
        = add d0 (mul b (add d0 d1)) := by
      unfold blend
      simp only [d0, d1, left_distrib, right_distrib, one_mul]
      ac_rfl
    rw [e]
  by_cases hd : add d0 d1 = zero
  · have hd0 : d0 ≠ zero := by
      intro h0
      apply hne
      have h1 : d1 = zero := by rw [h0, zero_add] at hd; exact hd
      exact ⟨(V.add_eq_zero_char2 h2 _ _).mp h0, (V.add_eq_zero_char2 h2 _ _).mp h1⟩
    have : (tuples S 1).filter (fun s => decide (blend (s.getD 0 zero) m0 m1 = blend (s.getD 0 zero) t0 t1)) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        have := (key _).mp (of_decide_eq_true h)
        change add d0 (mul _ (add d0 d1)) = zero at this
        rw [hd, LawfulCommRing.mul_zero, add_zero] at this
        exact hd0 this)
    rw [this]; simp
  · have hz := affine_zero_count S hS [add d0 d1] d0 ⟨_, List.mem_singleton_self _, hd⟩
    refine count_mono S _ _ _ _ (fun s hs h => ?_) (by rw [Nat.one_mul]; exact hz)
    obtain ⟨g, rfl⟩ : ∃ g, s = [g] := by
      match s, tuples_length S _ s hs with
      | [g], _ => exact ⟨g, rfl⟩
    exact decide_eq_true ((key g).mp (of_decide_eq_true h))

/-- **Stage B**: `b*`. -/
theorem stageB (h2 : Char2 R) (hI : I.ic = true → ∀ k, k < 2 ^ I.κ → I.init k = I.dataW I.Mi k) (S : List R) (hS : S.Nodup)
    (p : List R) (hp : p ∈ tuples S I.c5) (hG : decide (G5 I P node p) = false) :
    ((tuples S 1).filter (fun s => decide (GB I P node (p ++ s)))).length * S.length ≤ 1 * S.length ^ 1 := by
  have hpl : p.length = I.c5 := tuples_length S _ p hp
  have hb : ∀ g : R, bst I (p ++ [g]) = g := by
    intro g
    unfold bst
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [hpl]
  have hwd : ∀ s : List R, s ∈ tuples S 1 → ∀ c, word I P (p ++ s) c
      = if c = 0 then V.rvE I.toSInst P.toSProver p
        else if c = 1 then blend (s.getD 0 zero) (memE I P p 0) (memE I P p 1)
        else blend (s.getD 0 zero) (memE I P p 2) (memE I P p 3) := by
    intro s hs c
    obtain ⟨g, rfl⟩ : ∃ g, s = [g] := by
      match s, tuples_length S _ s hs with
      | [g], _ => exact ⟨g, rfl⟩
    unfold word
    rw [V.rvE_app I.toSInst P.toSProver p [g] (by goffs), memE_app I P p [g] (by goffs), hb g]
    rfl
  have htw : ∀ s : List R, s ∈ tuples S 1 → ∀ c, TW I (p ++ s) c
      = if c = 0 then V.TRv I.toSInst p
        else if c = 1 then blend (s.getD 0 zero) (FdT I p) (FbT I p) else blend (s.getD 0 zero) (IdT I p) (IbT I p) := by
    intro s hs c
    obtain ⟨g, rfl⟩ : ∃ g, s = [g] := by
      match s, tuples_length S _ s hs with
      | [g], _ => exact ⟨g, rfl⟩
    unfold TW
    rw [V.TRv_app I.toSInst p [g] (by goffs), hb g, fdT_app I p [g] (by goffs), fbT_app I p [g] (by goffs),
      idT_app I p [g] (by goffs), ibT_app I p [g] (by goffs)]
    rfl
  by_cases hC : Chk1 I P node p ∧ Chk2 I P node p ∧ V.RvGood I.toSInst P.toSProver p ∧ LinksOk I P p
      ∧ Chk3 I P node p ∧ RowOk I P p
  · obtain ⟨c1, c2, hrv, hl, c3, hrow⟩ := hC
    have hmg : ¬ MemGood I P p := fun h => (of_decide_eq_false hG) ⟨c1, c2, hrv, hl, h, c3, hrow⟩
    by_cases hF : memE I P p 0 = FdT I p ∧ memE I P p 1 = FbT I p
    · -- The initial snapshot's values are false: it is committed.
      have hic : I.ic = true := Classical.byContradiction (fun h => hmg ⟨hF.1, hF.2, fun h' => absurd h' h⟩)
      have hId : mle I.init (V.xa I.toSInst p) = IdT I p := by
        unfold IdT
        have hxl : (V.xa I.toSInst p).length = I.κ := V.seg_len _ _ _ (by rw [hpl]; goffs)
        exact mle_congr _ (fun k hk => hI hic k (by rw [hxl] at hk; exact hk))
      have hne : ¬ (memE I P p 2 = IdT I p ∧ memE I P p 3 = IbT I p) :=
        fun h => hmg ⟨hF.1, hF.2, fun _ => ⟨h.1.trans hId.symm, h.2⟩⟩
      refine count_mono S _ _ _ _ (fun s hs h => ?_) (blend_count h2 S hS _ _ _ _ hne)
      obtain ⟨_, _, _, _, _, hw⟩ := of_decide_eq_true h
      have h2c : 2 < I.nE := by unfold GInst.nE; rw [hic]; decide
      have := hw 2 h2c
      rw [hwd s hs, htw s hs] at this
      exact decide_eq_true this
    · refine count_mono S _ _ _ _ (fun s hs h => ?_) (blend_count h2 S hS _ _ _ _ hF)
      obtain ⟨_, _, _, _, _, hw⟩ := of_decide_eq_true h
      have h1c : 1 < I.nE := by unfold GInst.nE; split <;> decide
      have := hw 1 h1c
      rw [hwd s hs, htw s hs] at this
      exact decide_eq_true this
  · have : (tuples S 1).filter (fun s => decide (GB I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s hs h => by
        obtain ⟨a, b, c, d, e, hw⟩ := of_decide_eq_true h
        rw [chk1_app I P node p s (by goffs)] at a
        rw [chk2_app I P node p s (by goffs)] at b
        rw [linksOk_app I P p s (by goffs)] at c
        rw [chk3_app I P node p s (by goffs)] at d
        rw [rowOk_app I P p s (by goffs)] at e
        have h0c : 0 < I.nE := by unfold GInst.nE; split <;> decide
        have hrv := hw 0 h0c
        rw [hwd s hs, htw s hs] at hrv
        exact hC ⟨a, b, hrv, c, d, e⟩)
    rw [this]; simp

/-- **Stage 6**: the `e`s. -/
theorem stage6 (S : List R) (hS : S.Nodup) (p : List R) (hp : p ∈ tuples S I.cb)
    (hG : decide (GB I P node p) = false) :
    ((tuples S I.nE).filter (fun s => decide (G6 I P node (p ++ s)))).length * S.length
      ≤ 1 * S.length ^ I.nE := by
  have hpl : p.length = I.cb := tuples_length S _ p hp
  by_cases hC : Chk1 I P node p ∧ Chk2 I P node p ∧ LinksOk I P p ∧ Chk3 I P node p ∧ RowOk I P p
  · obtain ⟨c1, c2, hl, c3, hrow⟩ := hC
    have hbad : ∃ c, c < I.nE ∧ word I P p c ≠ TW I p c :=
      Classical.byContradiction (fun hno => (of_decide_eq_false hG) ⟨c1, c2, hl, c3, hrow, fun c hc =>
        Classical.byContradiction (fun hne => hno ⟨c, hc, hne⟩)⟩)
    obtain ⟨c0, hc0, hne0⟩ := hbad
    let δ : Nat → R := fun c => sub (word I P p c) (TW I p c)
    have hz := affine_zero_count S hS ((List.range I.nE).map δ) zero
      ⟨δ c0, List.mem_map.mpr ⟨c0, List.mem_range.mpr hc0, rfl⟩,
        fun h => hne0 ((LawfulIntegralDomain.sub_eq_zero_iff _ _).mp h)⟩
    rw [List.length_map, List.length_range] at hz
    refine count_mono S _ _ _ _ (fun s hs hG6 => ?_) (by rw [Nat.one_mul]; exact hz)
    have hsl : s.length = I.nE := tuples_length S _ s hs
    obtain ⟨_, _, _, _, _, he⟩ := of_decide_eq_true hG6
    have hes : es I (p ++ s) = s := seg_right p s hpl hsl
    unfold claim4 ech at he
    rw [hes, word_app I P p s (by goffs), TW_app I p s (by goffs)] at he
    apply decide_eq_true
    rw [linComb_fun, zero_add]
    simp only [δ, LawfulCommRing.mul_sub]
    rw [V.sumTo_sub', he, LawfulCommRing.sub_self]
  · have : (tuples S I.nE).filter (fun s => decide (G6 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨a, b, c, d, e, _⟩ := of_decide_eq_true h
        rw [chk1_app I P node p s (by goffs)] at a
        rw [chk2_app I P node p s (by goffs)] at b
        rw [linksOk_app I P p s (by goffs)] at c
        rw [chk3_app I P node p s (by goffs)] at d
        rw [rowOk_app I P p s (by goffs)] at e
        exact hC ⟨a, b, c, d, e⟩)
    rw [this]; simp

/-- **Stage 7**: the lane sum-check. -/
theorem stage7 (h2 : Char2 R) (S : List R) (hS : S.Nodup)
    (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 3) (p : List R) (hp : p ∈ tuples S I.c6)
    (hG : decide (G6 I P node p) = false) :
    ((tuples S I.L).filter (fun s => decide (G7 I P node (p ++ s)))).length * S.length
      ≤ (I.L * 2) * S.length ^ I.L := by
  have hpl : p.length = I.c6 := tuples_length S _ p hp
  have hxl : (V.xa I.toSInst p).length = I.κ := V.seg_len _ _ _ (by rw [hpl]; goffs)
  by_cases hC : Chk1 I P node p ∧ Chk2 I P node p ∧ LinksOk I P p ∧ Chk3 I P node p ∧ RowOk I P p
  · obtain ⟨c1, c2, hl, c3, hrow⟩ := hC
    have h6 : claim4 I P p ≠ sumTo (fun c => mul (ech I p c) (TW I p c)) I.nE := fun h =>
      (of_decide_eq_false hG) ⟨c1, c2, hl, c3, hrow, h⟩
    let tm : Nat → Term R := fun c =>
      (ech I p c, [Factor.full (laneVal I.lw), Factor.full (laneFold I.lw (tabC I c) (ptC I p c))])
    let ts : List (Term R) := (List.range I.nE).map tm
    have hcube : cubeSum ts I.L = sumTo (fun c => mul (ech I p c) (TW I p c)) I.nE := by
      rw [cubeSum_rangeMap]
      apply sumTo_congr
      intro c hc
      rw [TW_eq I h2 p hxl c hc, ← sum_laneFold, ← sumTo_scale]
      unfold cubeSum
      apply sumTo_congr
      intro u _
      simp only [tm, evalTerms, prodAt, Factor.full, mul_one, add_zero]
    have hne : claim4 I P p ≠ cubeSum ts I.L := by rw [hcube]; exact h6
    have hvalid : TermsValid ts := by
      intro t ht f hf
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp ht
      simp only [tm, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> exact Factor.full_valid _
    have hsc := sumcheck_sound_terms_nodes S hS node h0 h1 I.L ts hvalid (fun _ => 2) (fun _ => hnd)
      (fun t ht i => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp ht
        exact Nat.le_trans (termDeg_le_len _ _) (by simp [tm]))
      (fun pref => P.lane (p ++ pref)) (claim4 I P p) hne
    rw [degSum_const _ 2 _ 0 (fun _ _ => rfl)] at hsc
    refine count_mono S _ _ _ _ (fun s hs hG7 => ?_) hsc
    have hsl : s.length = I.L := tuples_length S _ s hs
    obtain ⟨⟨_, _, _, c4⟩, _, hrv, _, hmem⟩ := of_decide_eq_true hG7
    have hlp : lanePt I (p ++ s) = s := seg_right p s hpl hsl
    have hc4 : run4 I P node (p ++ s) = some (fin4 I P (p ++ s)) := c4
    unfold run4 at hc4
    rw [List.take_left' hpl, claim4_app I P p s (by goffs), hlp] at hc4
    apply decide_eq_true
    rw [hc4]
    congr 1
    unfold fin4
    rw [hlp, ech_app I p s (by goffs), evalMle_rangeMap, ← sumTo_scale_right]
    apply sumTo_congr
    intro c hc
    simp only [tm, evalMle, prodMle, Factor.full, mul_one, add_zero]
    rw [mle_laneVal I.lw s (by rw [hsl]; rfl), mle_laneFold I.lw (tabC I c) (ptC I p c) s (by rw [hsl]; rfl)]
    have hlane : laneE I P (p ++ s) c = mle (tabC I c) (s ++ ptC I p c) := by
      unfold tabC ptC
      by_cases h0' : c = 0
      · simp only [h0', ↓reduceIte]
        rw [hrv, hlp, V.rho_app I.toSInst p s (by goffs), V.rp_app I.toSInst p s (by goffs)]
      · by_cases h1' : c = 1
        · simp only [h1', ↓reduceIte, Nat.one_ne_zero]
          rw [hmem.1, hlp, V.xa_app I.toSInst p s (by goffs), bst_app I p s (by goffs)]
        · have hic : I.ic = true := by
            unfold GInst.nE at hc; split at hc <;> first | assumption | omega
          have hc2 : c = 2 := by unfold GInst.nE at hc; rw [hic] at hc; simp at hc; omega
          simp only [h0', h1', ↓reduceIte]
          rw [hc2] at h0' h1' ⊢
          rw [hmem.2 hic, hlp, V.xa_app I.toSInst p s (by goffs), bst_app I p s (by goffs)]
    rw [hlane]
    ac_rfl
  · have : (tuples S I.L).filter (fun s => decide (G7 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨⟨a, b, d, _⟩, e, _, c, _⟩ := of_decide_eq_true h
        rw [chk1_app I P node p s (by goffs)] at a
        rw [chk2_app I P node p s (by goffs)] at b
        rw [linksOk_app I P p s (by goffs)] at c
        rw [chk3_app I P node p s (by goffs)] at d
        rw [rowOk_app I P p s (by goffs)] at e
        exact hC ⟨a, b, c, d, e⟩)
    rw [this]; simp

end Stages

end G


/-- **The flip counts of the segment verifier**, challenge by challenge: the whole execution's
first state and read checking, the final snapshot's defect at `r_addr` (`κ`), `h` (1), value
evaluation, the weights (2), the reduction, the row point, `b*` (1), the `e`s (1) and the lane
rounds. -/
def segSchedule (κ τ ν d rv L : Nat) : List Nat :=
  [(τ + ν) + (κ * 2 + τ * 3), κ, 1, 3 * (ν + τ), 2, τ * max (d + 1) 3, rv, 1, 1, L * 2]

/-- The soundness-error numerator of the segment verifier. -/
def segErrorNumerator (κ τ ν d rv L : Nat) : Nat := (segSchedule κ τ ν d rv L).sum

theorem segErrorNumerator_eq (κ τ ν d rv L : Nat) :
    segErrorNumerator κ τ ν d rv L
      = (τ + ν) + (κ * 2 + τ * 3) + κ + 1 + 3 * (ν + τ) + 2 + τ * max (d + 1) 3 + rv + 1 + 1 + L * 2 := by
  simp only [segErrorNumerator, segSchedule, List.sum_cons, List.sum_nil]
  omega

open G in
/-- **Soundness of a segment of the one-address Twist, on the tables.** Over a field of
characteristic 2, under the hypotheses of `twist_shared_sound_tables`, for an instance whose
committed initial snapshot (when there is one) holds `init` in its data half, and any prover
strategy: if the tables are not good or the final snapshot's data words are not the memory after
the last cycle, the challenge tuples on which the segment verifier accepts and every claim it
returns holds number at most `segErrorNumerator κ τ ν d rv L · |S|^(n - 1)`. -/
theorem twist_seg_sound_tables {R : Type} [LawfulField R] [DecidableEq R] (I : GInst R) (h2 : Char2 R)
    (S : List R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node (I.redDeg + 1)) (hd : 0 < I.d) (hw : ∀ i, i < I.d → 0 < I.wd i)
    (hn : I.n ≤ 2 ^ I.wd 0) (hrv : I.rowUsed ≤ 2 ^ I.rv) (hb : I.Bits)
    (hI : I.ic = true → ∀ k, k < 2 ^ I.κ → I.init k = I.dataW I.Mi k) (P : GProver R) (hbad : ¬ (I.TGood ∧ I.TF)) :
    ((tuples S I.c7).filter (fun t => decide (Accepts I P node t ∧ ClaimsHold I P t))).length * S.length
      ≤ segErrorNumerator I.κ I.τ I.ν I.d I.rv I.L * S.length ^ I.c7 := by
  have h3 : 3 ≤ I.redDeg := Nat.le_max_right _ _
  have hnd4 : NodesDistinct node 4 := nodesDistinct_mono node (by omega) hnd
  have hnd3 : NodesDistinct node 3 := nodesDistinct_mono node (by omega) hnd
  have s1 := stage1 I P node h2 S hS h0 h1 hnd4 hw hb hbad
  have sH := count_compose S I.a1 1 _ _ (fun u => decide (G1 I P node u)) (fun u => decide (GH I P node u)) s1
    (fun p hp hG => stageH I P node h2 S hS p hp hG)
  have s2 := count_compose S I.ah (I.ν + I.τ) _ _ (fun u => decide (GH I P node u)) (fun u => decide (G2 I P node u)) sH
    (fun p hp hG => stage2 I P node S hS h0 h1 hnd4 p hp hG)
  have s3 := count_compose S I.c2 (4 + I.nw + I.nb) _ _ (fun u => decide (G2 I P node u)) (fun u => decide (G3 I P node u))
    s2 (fun p hp hG => stage3 I P node h2 S hS hd hn p hp hG)
  have s4 := count_compose S I.c3 I.τ _ _ (fun u => decide (G3 I P node u)) (fun u => decide (G4 I P node u))
    s3 (fun p hp hG => stage4 I P node S hS h0 h1 hnd hd p hp hG)
  have s5 := count_compose S I.c4 I.rv _ _ (fun u => decide (G4 I P node u)) (fun u => decide (G5 I P node u))
    s4 (fun p hp hG => stage5 I P node S hS hrv p hp hG)
  have sB := count_compose S I.c5 1 _ _ (fun u => decide (G5 I P node u)) (fun u => decide (GB I P node u))
    s5 (fun p hp hG => stageB I P node h2 hI S hS p hp hG)
  have s6 := count_compose S I.cb I.nE _ _ (fun u => decide (GB I P node u)) (fun u => decide (G6 I P node u))
    sB (fun p hp hG => stage6 I P node S hS p hp hG)
  have s7 := count_compose S I.c6 I.L _ _ (fun u => decide (G6 I P node u)) (fun u => decide (G7 I P node u))
    s6 (fun p hp hG => stage7 I P node h2 S hS h0 h1 hnd3 p hp hG)
  rw [segErrorNumerator_eq]
  refine Nat.le_trans s7 (Nat.le_of_eq ?_)
  congr 1

end Shared

end Dsig.Piop.Twist
