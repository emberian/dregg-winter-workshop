-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSegVerifier

/-!
# `Dsig.Piop.TwistSegStages` — the first stages of the segment verifier

The states of `Dsig.Piop.TwistSharedStages`, with the segment's: the final snapshot's data words
are the memory after the last cycle at `r_addr` (`FinZero`), the snapshot values sent after read
checking are true (`MemGood`, carried until `b*`), and value evaluation sums
`(lt + h) H inc`:

* `stage1`: tables that are not good, or a final snapshot that is not the memory after the last
  cycle (its data words' defect at `r_addr`, `κ`);
* `stageH`: `h` (at most 1) restores value evaluation's claim from a false `Val~` or a final
  memory that differs from the tables' at `r_addr`;
* `stage2`: value evaluation (degree 3, `ν + τ` rounds) restores `H~` and `inc~`;
* `stage3`: the weights (at most 2) restore the reduction's claim.
-/

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing

namespace Shared

namespace GInst

variable {R : Type} [LawfulCommRing R] (I : GInst R)

/-- The final snapshot's data words are the memory after the last cycle. -/
abbrev TF : Prop := ∀ k, k < 2 ^ I.κ → I.dataW I.Mf k = I.Vals k (2 ^ I.τ)

/-- Value evaluation's summand with the final memory batched in: `(lt + h) H inc`, as two terms. -/
def valueTermsH (x y : List R) (h : R) : List (Term R) :=
  I.valueTerms x y ++ [(h, [Factor.full (fun e => I.Hx x (e % I.n) (e / I.n)), Factor.full (fun e => I.incW (e % I.n) (e / I.n))])]

theorem valueTermsH_valid (x y : List R) (h : R) : TermsValid (I.valueTermsH x y h) := by
  intro t ht f hf
  rcases List.mem_append.mp ht with ht | ht
  · exact I.valueTerms_valid x y t ht f hf
  · rw [List.mem_singleton.mp ht] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact Factor.full_valid _

theorem valueTermsH_deg (x y : List R) (h : R) : ∀ t, t ∈ I.valueTermsH x y h → ∀ i, termDeg t i ≤ 3 := by
  intro t ht i
  rcases List.mem_append.mp ht with ht | ht
  · exact I.valueTerms_deg x y t ht i
  · rw [List.mem_singleton.mp ht]
    exact Nat.le_trans (termDeg_le_len _ _) (by simp)

/-- **The batched value claim.** With the true `Val~`, value evaluation sums
`Val~ + Init~ + h (Val~(·, T) + Init~)`, `Val~(·, T)` the memory after the last cycle. -/
theorem claimH_true (h2 : Char2 R) (x y : List R) (hx : x.length = I.κ) (hy : y.length = I.τ) (h : R) :
    add (add (mle (fun e => I.Vals (e % 2 ^ I.κ) (e / 2 ^ I.κ)) (x ++ y)) (mle I.init x))
        (mul h (add (I.Valx x (2 ^ I.τ)) (mle I.init x)))
      = cubeSum (I.valueTermsH x y h) (I.ν + I.τ) := by
  rw [valueTermsH, Wide.cubeSum_append, ← I.claim2_true h2 x y hx hy]
  congr 1
  unfold cubeSum SInst.Valx
  rw [add_comm (mle I.init x), add_assoc, add_self_char2 h2, add_zero, Nat.pow_add]
  have he : ∀ e, evalTerms [(h, [Factor.full (fun e => I.Hx x (e % I.n) (e / I.n)),
        Factor.full (fun e => I.incW (e % I.n) (e / I.n))])] e
      = (fun l j => mul h (mul (I.Hx x l j) (I.incW l j))) (e % I.n) (e / I.n) := by
    intro e
    simp only [evalTerms, prodAt, Factor.full, mul_one, add_zero]
  rw [sumTo_congr _ (fun e _ => he e), show 2 ^ I.ν = I.n from rfl,
    sumTo_pair (fun l j => mul h (mul (I.Hx x l j) (I.incW l j))) I.n (Nat.two_pow_pos _), ← sumTo_scale]
  apply sumTo_congr
  intro j hj
  rw [show bitVal (decide (j < 2 ^ I.τ)) = (one : R) by simp [hj, bitVal], one_mul, sumTo_scale]

/-- The batched value check's right side on the extensions: `(lt + h) H~ inc~`. -/
theorem evalMle_valueH (x y rho5 r5 : List R) (hrho5 : rho5.length = I.ν) (hr5 : r5.length = I.τ) (hy : y.length = I.τ) (h : R) :
    evalMle (I.valueTermsH x y h) (rho5 ++ r5)
      = mul (mul (add (ltPoints r5 y) h) (mle (fun e => I.Hx x (e % I.n) (e / I.n)) (rho5 ++ r5)))
          (mle (fun e => I.incW (e % I.n) (e / I.n)) (rho5 ++ r5)) := by
  rw [valueTermsH, evalMle_append, I.evalMle_value x y rho5 r5 hrho5 hr5 hy]
  simp only [evalMle, prodMle, Factor.full, mul_one, add_zero]
  simp only [right_distrib, mul_assoc]

end GInst

namespace G

section States

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (I : GInst R) (P : GProver R) (node : Nat → R)

/-- The memory after the last cycle at `r_addr`, as the tables give it. -/
def Fint (u : List R) : R := I.Valx (V.xa I.toSInst u) (2 ^ I.τ)
def FdT (u : List R) : R := mle (I.dataW I.Mf) (V.xa I.toSInst u)
def FbT (u : List R) : R := mle (I.blindW I.Mf) (V.xa I.toSInst u)
def IdT (u : List R) : R := mle (I.dataW I.Mi) (V.xa I.toSInst u)
def IbT (u : List R) : R := mle (I.blindW I.Mi) (V.xa I.toSInst u)
def H5t (u : List R) : R := mle (fun e => I.Hx (V.xa I.toSInst u) (e % I.n) (e / I.n)) (rho5 I u ++ r5 I u)
def Inc5t (u : List R) : R := mle (fun e => I.incW (e % I.n) (e / I.n)) (rho5 I u ++ r5 I u)
/-- What value evaluation sums. -/
def S2 (u : List R) : R := cubeSum (I.valueTermsH (V.xa I.toSInst u) (V.yc I.toSInst u) (hc I u)) (I.ν + I.τ)

abbrev FinZero (u : List R) : Prop := FdT I u = Fint I u
/-- The snapshot values sent after read checking are the snapshots' at `r_addr` (the initial
memory's data half is `init`). -/
abbrev MemGood (u : List R) : Prop :=
  memE I P u 0 = FdT I u ∧ memE I P u 1 = FbT I u
    ∧ (I.ic = true → memE I P u 2 = mle I.init (V.xa I.toSInst u) ∧ memE I P u 3 = IbT I u)

abbrev G1 (u : List R) : Prop := V.G1 I.toSInst P.toSProver node u ∧ FinZero I u
abbrev GH (u : List R) : Prop :=
  Chk1 I P node u ∧ V.RvGood I.toSInst P.toSProver u ∧ LinksOk I P u
    ∧ V.raE I.toSInst P.toSProver u = V.RAt I.toSInst u ∧ claim2 I P u = S2 I u ∧ MemGood I P u
    ∧ V.MirZero I.toSInst u ∧ V.OvfZero I.toSInst u ∧ V.LinkZero I.toSInst u
abbrev G2 (u : List R) : Prop :=
  Chk1 I P node u ∧ Chk2 I P node u ∧ V.RvGood I.toSInst P.toSProver u ∧ LinksOk I P u
    ∧ V.raE I.toSInst P.toSProver u = V.RAt I.toSInst u ∧ h5E I P u = H5t I u ∧ inc5E I P u = Inc5t I u
    ∧ MemGood I P u ∧ V.MirZero I.toSInst u ∧ V.OvfZero I.toSInst u ∧ V.LinkZero I.toSInst u

/-- The reduction's terms at the challenges of `u`. -/
def redT (u : List R) : List (Term R) :=
  I.redTerms (wH5 I u) (wLink I u) (wInc I u) (wOvf I u) (mu I u) (lam I u) (V.xa I.toSInst u) (V.rho I.toSInst u)
    (rho5 I u) (V.yc I.toSInst u) (r5 I u) (V.rp I.toSInst u)

abbrev G3 (u : List R) : Prop :=
  Chk1 I P node u ∧ Chk2 I P node u ∧ V.RvGood I.toSInst P.toSProver u ∧ LinksOk I P u ∧ MemGood I P u
    ∧ claim3 I P u = cubeSum (redT I u) I.τ

variable (p s : List R)

theorem fint_app (h : I.a1 ≤ p.length) : Fint I (p ++ s) = Fint I p := by unfold Fint; rw [V.xa_app I.toSInst p s h]
theorem fdT_app (h : I.a1 ≤ p.length) : FdT I (p ++ s) = FdT I p := by unfold FdT; rw [V.xa_app I.toSInst p s h]
theorem fbT_app (h : I.a1 ≤ p.length) : FbT I (p ++ s) = FbT I p := by unfold FbT; rw [V.xa_app I.toSInst p s h]
theorem idT_app (h : I.a1 ≤ p.length) : IdT I (p ++ s) = IdT I p := by unfold IdT; rw [V.xa_app I.toSInst p s h]
theorem ibT_app (h : I.a1 ≤ p.length) : IbT I (p ++ s) = IbT I p := by unfold IbT; rw [V.xa_app I.toSInst p s h]
theorem memGood_app (h : I.a1 ≤ p.length) : MemGood I P (p ++ s) = MemGood I P p := by
  simp only [MemGood, memE_app I P p s h, fdT_app I p s h, fbT_app I p s h, ibT_app I p s h, V.xa_app I.toSInst p s h]
theorem H5t_app (h : I.c2 ≤ p.length) : H5t I (p ++ s) = H5t I p := by
  unfold H5t; rw [V.xa_app I.toSInst p s (by goffs), rho5_app I p s h, r5_app I p s h]
theorem Inc5t_app (h : I.c2 ≤ p.length) : Inc5t I (p ++ s) = Inc5t I p := by
  unfold Inc5t; rw [rho5_app I p s h, r5_app I p s h]
theorem S2_app (h : I.ah ≤ p.length) : S2 I (p ++ s) = S2 I p := by
  unfold S2; rw [V.xa_app I.toSInst p s (by goffs), V.yc_app I.toSInst p s (by goffs), hc_app I p s h]
theorem redT_app (h : I.c3 ≤ p.length) : redT I (p ++ s) = redT I p := by
  unfold redT wH5 wLink wInc wOvf mu lam
  rw [ws_app I p s h, V.xa_app I.toSInst p s (by goffs), V.rho_app I.toSInst p s (by goffs),
    rho5_app I p s (by goffs), V.yc_app I.toSInst p s (by goffs), r5_app I p s (by goffs),
    V.rp_app I.toSInst p s (by goffs)]

end States

/-! ## The stages -/

section Stages

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (I : GInst R) (P : GProver R) (node : Nat → R)

/-- **The first state**: tables that are not good, or a final snapshot that is not the memory
after the last cycle. -/
theorem stage1 (h2 : Char2 R) (S : List R) (hS : S.Nodup) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 4) (hw : ∀ i, i < I.d → 0 < I.wd i) (hb : I.Bits) (hbad : ¬ (I.TGood ∧ I.TF)) :
    ((tuples S I.a1).filter (fun u => decide (G1 I P node u))).length * S.length
      ≤ (((I.τ + I.ν) + (I.κ * 2 + I.τ * 3)) + I.κ) * S.length ^ I.a1 := by
  by_cases hT : I.TGood
  · have hF : ¬ I.TF := fun hF => hbad ⟨hT, hF⟩
    have : ∃ k, k < 2 ^ I.κ ∧ I.dataW I.Mf k ≠ I.Vals k (2 ^ I.τ) :=
      Classical.byContradiction (fun hno => hF (fun k hk => Classical.byContradiction (fun h => hno ⟨k, hk, h⟩)))
    obtain ⟨k0, hk0, hne⟩ := this
    let D : Nat → R := fun k => sub (I.dataW I.Mf k) (I.Vals k (2 ^ I.τ))
    have hA := mle_zero_count S hS D I.κ ⟨k0, hk0, fun h => hne ((LawfulIntegralDomain.sub_eq_zero_iff _ _).mp h)⟩
    have ha : I.a1 = I.o1 + (I.κ + I.τ) := rfl
    let B' : List R → Bool := fun u => decide (mle D (seg u I.o1 I.κ) = zero)
    have hmono : ∀ u, u ∈ tuples S I.a1 → decide (G1 I P node u) = true → B' u = true := by
      intro u hu hG
      have hul : u.length = I.a1 := tuples_length S _ u hu
      obtain ⟨_, hfz⟩ := of_decide_eq_true hG
      apply decide_eq_true
      have hxl : (V.xa I.toSInst u).length = I.κ := V.seg_len _ _ _ (by rw [hul]; soffs)
      show mle (fun k => sub (I.dataW I.Mf k) (I.Vals k (2 ^ I.τ))) (V.xa I.toSInst u) = zero
      rw [mle_sub, SInst.mle_Vals I.toSInst _ hxl]
      exact (LawfulIntegralDomain.sub_eq_zero_iff _ _).mpr hfz
    suffices hc : ((tuples S I.a1).filter B').length * S.length ≤ I.κ * S.length ^ I.a1 from
      count_weaken S _ _ _ _ (by omega) (count_mono S _ _ _ B' hmono hc)
    rw [ha]
    refine count_pad_left S I.o1 (I.κ + I.τ) I.κ _ (fun w => decide (mle D (w.take I.κ) = zero)) (fun q hq w _ => ?_)
      (count_pad_right S I.κ I.τ I.κ (fun x => decide (mle D x = zero)) _ (fun x hx y _ => by
        rw [take_app x y (Nat.le_of_eq (tuples_length S _ x hx).symm), List.take_of_length_le (Nat.le_of_eq (tuples_length S _ x hx))])
        hA)
    have hql : q.length = I.o1 := tuples_length S _ q hq
    show decide (mle D (seg (q ++ w) I.o1 I.κ) = zero) = _
    rw [show I.o1 = q.length + 0 by rw [hql]; rfl, V.seg_app_left]
    rfl
  · refine count_weaken S _ _ _ _ (by omega)
      (count_mono S _ _ _ (fun u => decide (V.G1 I.toSInst P.toSProver node u)) (fun u _ hG => decide_eq_true (of_decide_eq_true hG).1)
        (V.stage1 I.toSInst P.toSProver node h2 S hS h0 h1 hnd hw hb hT))

/-- **Stage H**: `h`. -/
theorem stageH (h2 : Char2 R) (S : List R) (hS : S.Nodup) (p : List R) (hp : p ∈ tuples S I.a1)
    (hG : decide (G1 I P node p) = false) :
    ((tuples S 1).filter (fun s => decide (GH I P node (p ++ s)))).length * S.length ≤ 1 * S.length ^ 1 := by
  have hpl : p.length = I.a1 := tuples_length S _ p hp
  have hxl : (V.xa I.toSInst p).length = I.κ := V.seg_len _ _ _ (by rw [hpl]; soffs)
  have hyl : (V.yc I.toSInst p).length = I.τ := V.seg_len _ _ _ (by rw [hpl]; soffs)
  by_cases hC : Chk1 I P node p ∧ V.RvGood I.toSInst P.toSProver p ∧ LinksOk I P p
      ∧ V.raE I.toSInst P.toSProver p = V.RAt I.toSInst p ∧ MemGood I P p ∧ V.MirZero I.toSInst p
      ∧ V.OvfZero I.toSInst p ∧ V.LinkZero I.toSInst p
  · obtain ⟨c1, hrv, hl, hra, hmg, hm, ho, hlz⟩ := hC
    have hbad : ¬ (V.valE I.toSInst P.toSProver p = V.Valt I.toSInst p ∧ FinZero I p) :=
      fun h => (of_decide_eq_false hG) ⟨⟨c1, hrv, hl, hra, h.1, hm, ho, hlz⟩, h.2⟩
    -- With the sent snapshot values true, the claim plus the sum is `δ_val + h δ_fin`.
    let dv := add (V.valE I.toSInst P.toSProver p) (V.Valt I.toSInst p)
    let df := add (FdT I p) (Fint I p)
    have hiw : initW I P p = mle I.init (V.xa I.toSInst p) := by
      unfold initW
      split
      · exact (hmg.2.2 (by assumption)).1
      · rfl
    have hhc : ∀ g : R, hc I (p ++ [g]) = g := by
      intro g
      unfold hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp [hpl]
    have key : ∀ g : R, (claim2 I P (p ++ [g]) = S2 I (p ++ [g])) ↔ linComb dv [df] [g] = zero := by
      intro g
      have hcl : claim2 I P (p ++ [g]) = add (add (V.valE I.toSInst P.toSProver p) (mle I.init (V.xa I.toSInst p)))
          (mul g (add (FdT I p) (mle I.init (V.xa I.toSInst p)))) := by
        unfold claim2
        rw [V.valE_app I.toSInst P.toSProver p [g] (by goffs), initW_app I P p [g] (by goffs),
          memE_app I P p [g] (by goffs), hiw, hmg.1, hhc g]
      have hs2 : S2 I (p ++ [g]) = add (add (V.Valt I.toSInst p) (mle I.init (V.xa I.toSInst p)))
          (mul g (add (Fint I p) (mle I.init (V.xa I.toSInst p)))) := by
        unfold S2
        rw [hhc g, V.xa_app I.toSInst p [g] (by omega), V.yc_app I.toSInst p [g] (by omega),
          ← I.claimH_true h2 _ _ hxl hyl g]
        rfl
      rw [hcl, hs2, ← V.add_eq_zero_char2 h2]
      show _ ↔ add dv (mul g df) = zero
      have e : add (add (add (V.valE I.toSInst P.toSProver p) (mle I.init (V.xa I.toSInst p)))
            (mul g (add (FdT I p) (mle I.init (V.xa I.toSInst p)))))
          (add (add (V.Valt I.toSInst p) (mle I.init (V.xa I.toSInst p)))
            (mul g (add (Fint I p) (mle I.init (V.xa I.toSInst p)))))
          = add (add dv (mul g df)) (add (add (mle I.init (V.xa I.toSInst p)) (mle I.init (V.xa I.toSInst p)))
              (add (mul g (mle I.init (V.xa I.toSInst p))) (mul g (mle I.init (V.xa I.toSInst p))))) := by
        simp only [dv, df, left_distrib]
        ac_rfl
      rw [e, add_self_char2 h2, add_self_char2 h2, add_zero, add_zero]
    by_cases hfz : FinZero I p
    · have hv : V.valE I.toSInst P.toSProver p ≠ V.Valt I.toSInst p := fun h => hbad ⟨h, hfz⟩
      have : (tuples S 1).filter (fun s => decide (GH I P node (p ++ s))) = [] :=
        List.filter_eq_nil_iff.mpr (fun s hs h => by
          obtain ⟨g, rfl⟩ : ∃ g, s = [g] := by
            match s, tuples_length S _ s hs with
            | [g], _ => exact ⟨g, rfl⟩
          obtain ⟨_, _, _, _, hc2, _⟩ := of_decide_eq_true h
          have := (key g).mp hc2
          show False
          have hdf : df = zero := (V.add_eq_zero_char2 h2 _ _).mpr hfz
          change add dv (mul g df) = zero at this
          rw [hdf, LawfulCommRing.mul_zero, add_zero] at this
          exact hv ((V.add_eq_zero_char2 h2 _ _).mp this))
      rw [this]; simp
    · have hne : df ≠ zero := fun h => hfz ((V.add_eq_zero_char2 h2 _ _).mp h)
      have hz := affine_zero_count S hS [df] dv ⟨_, List.mem_singleton_self _, hne⟩
      rw [show [df].length = 1 from rfl] at hz
      refine count_mono S _ _ _ _ (fun s hs hGH => ?_) (by rw [Nat.one_mul]; exact hz)
      obtain ⟨g, rfl⟩ : ∃ g, s = [g] := by
        match s, tuples_length S _ s hs with
        | [g], _ => exact ⟨g, rfl⟩
      obtain ⟨_, _, _, _, hc2, _⟩ := of_decide_eq_true hGH
      exact decide_eq_true ((key g).mp hc2)
  · have : (tuples S 1).filter (fun s => decide (GH I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨a, b, c, d, _, f, g, k, l⟩ := of_decide_eq_true h
        rw [chk1_app I P node p s (by goffs)] at a
        rw [V.rvGood_app I.toSInst P.toSProver p s (by goffs)] at b
        rw [linksOk_app I P p s (by goffs)] at c
        rw [V.raE_app I.toSInst P.toSProver p s (by goffs), V.RAt_app I.toSInst p s (by goffs)] at d
        rw [memGood_app I P p s (by goffs)] at f
        rw [V.mirZero_app I.toSInst p s (by goffs)] at g
        rw [V.ovfZero_app I.toSInst p s (by goffs)] at k
        rw [V.linkZero_app I.toSInst p s (by goffs)] at l
        exact hC ⟨a, b, c, d, f, g, k, l⟩)
    rw [this]; simp


/-- **Stage 2**: value evaluation. -/
theorem stage2 (S : List R) (hS : S.Nodup) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node 4) (p : List R) (hp : p ∈ tuples S I.ah) (hG : decide (GH I P node p) = false) :
    ((tuples S (I.ν + I.τ)).filter (fun s => decide (G2 I P node (p ++ s)))).length * S.length
      ≤ (3 * (I.ν + I.τ)) * S.length ^ (I.ν + I.τ) := by
  have hpl : p.length = I.ah := tuples_length S _ p hp
  have hyl : (V.yc I.toSInst p).length = I.τ := V.seg_len _ _ _ (by rw [hpl]; goffs)
  by_cases hC : Chk1 I P node p ∧ V.RvGood I.toSInst P.toSProver p ∧ LinksOk I P p
      ∧ V.raE I.toSInst P.toSProver p = V.RAt I.toSInst p ∧ MemGood I P p ∧ V.MirZero I.toSInst p
      ∧ V.OvfZero I.toSInst p ∧ V.LinkZero I.toSInst p
  · obtain ⟨c1, hrv, hl, hra, hmg, hm, ho, hlz⟩ := hC
    have hne : claim2 I P p ≠ S2 I p := fun h => (of_decide_eq_false hG) ⟨c1, hrv, hl, hra, h, hmg, hm, ho, hlz⟩
    have hsc := sumcheck_sound_terms_nodes S hS node h0 h1 (I.ν + I.τ)
      (I.valueTermsH (V.xa I.toSInst p) (V.yc I.toSInst p) (hc I p))
      (I.valueTermsH_valid _ _ _) (fun _ => 3) (fun _ => hnd) (fun t ht i => I.valueTermsH_deg _ _ _ t ht i)
      (fun pref => P.value (p ++ pref)) (claim2 I P p) hne
    rw [degSum_const _ 3 _ 0 (fun _ _ => rfl), Nat.mul_comm (I.ν + I.τ) 3] at hsc
    refine count_mono S _ _ _ _ (fun s hs hG2 => ?_) hsc
    have hsl : s.length = I.ν + I.τ := tuples_length S _ s hs
    obtain ⟨_, c2, _, _, _, hh5, hinc, _⟩ := of_decide_eq_true hG2
    have hpt : pt2 I (p ++ s) = s := seg_right p s hpl hsl
    have hsplit : pt2 I (p ++ s) = rho5 I (p ++ s) ++ r5 I (p ++ s) := seg_split _ _ _ _
    have hul : (p ++ s).length = I.c2 := by rw [List.length_append, hpl, hsl]; rfl
    have hc2 : run2 I P node (p ++ s) = some (fin2 I P (p ++ s)) := c2
    unfold run2 at hc2
    rw [List.take_left' hpl, claim2_app I P p s (by goffs), hpt] at hc2
    apply decide_eq_true
    rw [hc2]
    congr 1
    have hs_eq : s = rho5 I (p ++ s) ++ r5 I (p ++ s) := hpt.symm.trans hsplit
    conv => rhs; rw [hs_eq]
    rw [I.evalMle_valueH (V.xa I.toSInst p) (V.yc I.toSInst p) (rho5 I (p ++ s)) (r5 I (p ++ s))
      (V.seg_len _ _ _ (by rw [hul]; goffs)) (V.seg_len _ _ _ (by rw [hul]; goffs)) hyl]
    unfold fin2
    rw [hh5, hinc, V.yc_app I.toSInst p s (by goffs), hc_app I p s (by goffs)]
    unfold H5t Inc5t
    rw [V.xa_app I.toSInst p s (by goffs)]
  · have : (tuples S (I.ν + I.τ)).filter (fun s => decide (G2 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨a, _, b, c, d, _, _, e, f, g, k⟩ := of_decide_eq_true h
        rw [chk1_app I P node p s (by goffs)] at a
        rw [V.rvGood_app I.toSInst P.toSProver p s (by goffs)] at b
        rw [linksOk_app I P p s (by goffs)] at c
        rw [V.raE_app I.toSInst P.toSProver p s (by goffs), V.RAt_app I.toSInst p s (by goffs)] at d
        rw [memGood_app I P p s (by goffs)] at e
        rw [V.mirZero_app I.toSInst p s (by goffs)] at f
        rw [V.ovfZero_app I.toSInst p s (by goffs)] at g
        rw [V.linkZero_app I.toSInst p s (by goffs)] at k
        exact hC ⟨a, b, c, d, e, f, g, k⟩)
    rw [this]; simp

/-- **The last reduction check on the true row** is the terms' value on the extensions. -/
theorem fin3_true (u : List R) (hd : 0 < I.d) (hy : (V.yc I.toSInst u).length = I.τ) (hr5 : (r5 I u).length = I.τ)
    (hr : (V.rp I.toSInst u).length = I.τ) (h6 : (r6 I u).length = I.τ)
    (hrow : ∀ e, e < I.rowUsed → rowM I P u e = I.trueRow (r6 I u) e) :
    fin3 I P u = evalMle (redT I u) (r6 I u) := by
  rw [evalMle_eq, redT, SInst.evalWith_redTerms]
  unfold fin3
  have he : ∀ y : List R, y.length = I.τ → mle (Factor.full (eqTab y)).tab (r6 I u) = eqPoints y (r6 I u) :=
    fun y hy' => mle_eqTab y (r6 I u) (by rw [hy', h6])
  rw [he _ hy, he _ hr5, he _ hr]
  show _ = I.summandV _ _ _ _ _ _ _ _ (mle (fun j => I.incAt (fun e => I.row e j) (rho5 I u)) (r6 I u))
    (mle (fun j => I.linkOf (fun e => I.row e j) (lam I u)) (r6 I u))
    (fun i k => mle (fun j => I.facOf (fun e => I.row e j) i (I.wt (V.xa I.toSInst u) (V.rho I.toSInst u) (rho5 I u) i k)) (r6 I u))
  rw [SInst.mle_incAt, SInst.mle_linkOf, SInst.incAt_congr I.toSInst _ _ hrow, SInst.linkOf_congr I.toSInst _ _ hrow]
  apply SInst.summandV_congr I.toSInst _ _ _ _ _ _ _ _ _ _ _ _ hd
  intro i hi k
  rw [SInst.mle_facOf, SInst.facOf_congr I.toSInst _ _ hrow i hi]

/-- **The reduction's claim plus what the reduction sums**, as `V.red_defect`. -/
theorem red_defect (u : List R) (hd : 0 < I.d) (hn : I.n ≤ 2 ^ I.wd 0)
    (hρ : I.ν = 0 → V.rho I.toSInst u = [] ∧ rho5 I u = [])
    (hy : (V.yc I.toSInst u).length = I.τ) (hr5 : (r5 I u).length = I.τ) (hr : (V.rp I.toSInst u).length = I.τ) :
    add (claim3 I P u) (cubeSum (redT I u) I.τ)
      = wpoly (add (V.raE I.toSInst P.toSProver u) (mle (I.RAx (V.xa I.toSInst u) (V.rho I.toSInst u)) (V.yc I.toSInst u)))
          (add (h5E I P u) (mle (I.RAx (V.xa I.toSInst u) (rho5 I u)) (r5 I u)))
          (add (inc5E I P u) (mle (I.incT5 (rho5 I u)) (r5 I u))) (I.OvfT (V.xa I.toSInst u) (V.rp I.toSInst u))
          ((List.range I.nw).map (fun p => add (mirrorRhs (I.xi (V.xa I.toSInst u) (I.wc p))) (I.MirL (V.xa I.toSInst u) (V.yc I.toSInst u) p)))
          ((List.range I.nb).map (fun q => add (V.lkE I.toSInst P.toSProver u q) (mle (I.bitT q) (V.rp I.toSInst u)))) (ws I u) := by
  rw [redT, SInst.cubeSum_red I.toSInst _ _ _ _ _ _ hd hn hρ hy hr5 hr]
  unfold wpoly claim3
  simp only [List.length_map, List.length_range]
  have hM : sumTo (fun p => mul ((ws I u).getD (4 + p) zero)
        (((List.range I.nw).map (fun p => add (mirrorRhs (I.xi (V.xa I.toSInst u) (I.wc p))) (I.MirL (V.xa I.toSInst u) (V.yc I.toSInst u) p))).getD p zero)) I.nw
      = add (sumTo (fun p => mul (mu I u p) (mirrorRhs (I.xi (V.xa I.toSInst u) (I.wc p)))) I.nw)
          (sumTo (fun p => mul (mu I u p) (I.MirL (V.xa I.toSInst u) (V.yc I.toSInst u) p)) I.nw) := by
    rw [← sumTo_add]
    apply sumTo_congr
    intro p hp
    rw [getD_lt ((List.range I.nw).map (fun p => add (mirrorRhs (I.xi (V.xa I.toSInst u) (I.wc p))) (I.MirL (V.xa I.toSInst u) (V.yc I.toSInst u) p))) p zero
      (by rw [List.length_map, List.length_range]; exact hp), List.getElem_map, List.getElem_range, left_distrib]
    rfl
  have hL : mul ((ws I u).getD 1 zero) (sumTo (fun q => mul ((ws I u).getD (4 + I.nw + q) zero)
        (((List.range I.nb).map (fun q => add (V.lkE I.toSInst P.toSProver u q) (mle (I.bitT q) (V.rp I.toSInst u)))).getD q zero)) I.nb)
      = add (sumTo (fun q => mul (mul (wLink I u) (lam I u q)) (V.lkE I.toSInst P.toSProver u q)) I.nb)
          (mul (wLink I u) (sumTo (fun q => mul (lam I u q) (mle (I.bitT q) (V.rp I.toSInst u))) I.nb)) := by
    rw [← sumTo_scale, ← sumTo_scale, ← sumTo_add]
    apply sumTo_congr
    intro q hq
    rw [getD_lt ((List.range I.nb).map (fun q => add (V.lkE I.toSInst P.toSProver u q) (mle (I.bitT q) (V.rp I.toSInst u)))) q zero
      (by rw [List.length_map, List.length_range]; exact hq), List.getElem_map, List.getElem_range, left_distrib, left_distrib]
    show add (mul (wLink I u) (mul (lam I u q) (V.lkE I.toSInst P.toSProver u q))) _
      = add (mul (mul (wLink I u) (lam I u q)) (V.lkE I.toSInst P.toSProver u q)) _
    rw [mul_assoc]
    rfl
  rw [hM, hL]
  unfold wH5 wInc wOvf
  simp only [left_distrib]
  ac_rfl

/-- **Stage 3**: the weights. -/
theorem stage3 (h2 : Char2 R) (S : List R) (hS : S.Nodup) (hd : 0 < I.d) (hn : I.n ≤ 2 ^ I.wd 0)
    (p : List R) (hp : p ∈ tuples S I.c2) (hG : decide (G2 I P node p) = false) :
    ((tuples S (4 + I.nw + I.nb)).filter (fun s => decide (G3 I P node (p ++ s)))).length * S.length
      ≤ 2 * S.length ^ (4 + I.nw + I.nb) := by
  have hpl : p.length = I.c2 := tuples_length S _ p hp
  have hxl : (V.xa I.toSInst p).length = I.κ := V.seg_len _ _ _ (by rw [hpl]; goffs)
  have hyl : (V.yc I.toSInst p).length = I.τ := V.seg_len _ _ _ (by rw [hpl]; goffs)
  have hrl : (V.rp I.toSInst p).length = I.τ := by unfold V.rp; rw [List.length_take]; goffs
  have hrhol : (V.rho I.toSInst p).length = I.ν := V.seg_len _ _ _ (by rw [hpl]; goffs)
  have hr5l : (r5 I p).length = I.τ := V.seg_len _ _ _ (by rw [hpl]; goffs)
  have hrho5l : (rho5 I p).length = I.ν := V.seg_len _ _ _ (by rw [hpl]; goffs)
  have hρ : I.ν = 0 → V.rho I.toSInst p = [] ∧ rho5 I p = [] := fun h0 =>
    ⟨List.eq_nil_of_length_eq_zero (hrhol.trans h0), List.eq_nil_of_length_eq_zero (hrho5l.trans h0)⟩
  by_cases hC : Chk1 I P node p ∧ Chk2 I P node p ∧ V.RvGood I.toSInst P.toSProver p ∧ LinksOk I P p ∧ MemGood I P p
  · obtain ⟨c1, c2, hrv, hl, hmg⟩ := hC
    have hbad : ¬ (V.raE I.toSInst P.toSProver p = V.RAt I.toSInst p ∧ h5E I P p = H5t I p ∧ inc5E I P p = Inc5t I p
        ∧ V.MirZero I.toSInst p ∧ V.OvfZero I.toSInst p ∧ V.LinkZero I.toSInst p) :=
      fun h => (of_decide_eq_false hG) ⟨c1, c2, hrv, hl, h.1, h.2.1, h.2.2.1, hmg, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    have hz : ∀ a b : R, add a b = zero ↔ a = b := fun a b => V.add_eq_zero_char2 h2 a b
    have hne := weights_zero_count S hS
      (add (V.raE I.toSInst P.toSProver p) (mle (I.RAx (V.xa I.toSInst p) (V.rho I.toSInst p)) (V.yc I.toSInst p)))
      (add (h5E I P p) (mle (I.RAx (V.xa I.toSInst p) (rho5 I p)) (r5 I p)))
      (add (inc5E I P p) (mle (I.incT5 (rho5 I p)) (r5 I p))) (I.OvfT (V.xa I.toSInst p) (V.rp I.toSInst p))
      ((List.range I.nw).map (fun q => add (mirrorRhs (I.xi (V.xa I.toSInst p) (I.wc q))) (I.MirL (V.xa I.toSInst p) (V.yc I.toSInst p) q)))
      ((List.range I.nb).map (fun q => add (V.lkE I.toSInst P.toSProver p q) (mle (I.bitT q) (V.rp I.toSInst p)))) (by
        rintro ⟨hA, hB0, hB2, hB3, hM, hL⟩
        apply hbad
        refine ⟨?_, ?_, ?_, ?_, hB3, ?_⟩
        · rw [V.RAt, SInst.mle_RAs I.toSInst _ _ _ hxl]; exact (hz _ _).mp hA
        · rw [H5t, SInst.mle_H5 I.toSInst _ _ _ hrho5l]; exact (hz _ _).mp hB0
        · rw [Inc5t, SInst.mle_inc5 I.toSInst _ _ hrho5l]; exact (hz _ _).mp hB2
        · intro q hq
          have := hM _ (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩)
          exact ((hz _ _).mp this).symm
        · intro q hq
          have := hL _ (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩)
          rw [← hl q hq]; exact (hz _ _).mp this)
    simp only [List.length_map, List.length_range] at hne
    refine count_mono S _ _ _ _ (fun s hs hG3 => ?_) hne
    have hsl : s.length = 4 + I.nw + I.nb := tuples_length S _ s hs
    obtain ⟨_, _, _, _, _, hc⟩ := of_decide_eq_true hG3
    have hws : ws I (p ++ s) = s := seg_right p s hpl hsl
    have hd' := red_defect I P (p ++ s) hd hn
      (by rw [V.rho_app I.toSInst p s (by goffs), rho5_app I p s (by goffs)]; exact hρ)
      (by rw [V.yc_app I.toSInst p s (by goffs)]; exact hyl) (by rw [r5_app I p s (by goffs)]; exact hr5l)
      (by rw [V.rp_app I.toSInst p s (by goffs)]; exact hrl)
    rw [hc, add_self_char2 h2, hws, V.raE_app I.toSInst P.toSProver p s (by goffs), h5E_app I P p s (by goffs),
      inc5E_app I P p s (by goffs), V.xa_app I.toSInst p s (by goffs), V.rho_app I.toSInst p s (by goffs),
      V.yc_app I.toSInst p s (by goffs), rho5_app I p s (by goffs), r5_app I p s (by goffs),
      V.rp_app I.toSInst p s (by goffs), V.lkE_app I.toSInst P.toSProver p s (by goffs)] at hd'
    exact decide_eq_true hd'.symm
  · have : (tuples S (4 + I.nw + I.nb)).filter (fun s => decide (G3 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨a, b, c, d, e, _⟩ := of_decide_eq_true h
        rw [chk1_app I P node p s (by goffs)] at a
        rw [chk2_app I P node p s (by goffs)] at b
        rw [V.rvGood_app I.toSInst P.toSProver p s (by goffs)] at c
        rw [linksOk_app I P p s (by goffs)] at d
        rw [memGood_app I P p s (by goffs)] at e
        exact hC ⟨a, b, c, d, e⟩)
    rw [this]; simp

end Stages

end G

end Shared

end Dsig.Piop.Twist
