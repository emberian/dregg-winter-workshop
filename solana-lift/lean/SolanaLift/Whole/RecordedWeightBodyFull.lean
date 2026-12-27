-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedWeightBodyPart1
import SolanaLift.Whole.RecordedWeightBodyTail

/-!
# Complete `wpG` specification of `weightBodyG` (`Wired.lean:529-640`)

Combines Stages 1–8a (`RecordedWeightBodyPart1`), Stages 8b–9 (`step_body_flags_cps`
and `step_body_prod3_cps`), and Stages 10–13 (`step_weightBody_tail` in
`RecordedWeightBodyTail`).
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist RowsSpec
open SolanaLift.SolanaSquared.Whole (primitiveSteps afterSteps)
open SolanaLift.LastProof.Front (rowN hashN readN wireN)
open SolanaLift.LastProof.Sections (pubAt)
open SolanaLift.LastProof.Weigh
open CommRingOps LawfulCommRing

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

attribute [local irreducible] hashWeightsG

set_option maxHeartbeats 800000 in
/-- Stage 8b (`flags`, `atRow`, `mulAddTo w ofRow atRow`): 9 generator steps in CPS form. -/
private theorem step_body_flags_cps (E : Env) (I : Bytes) (p : Plan) (o : Opened) (name : List UInt64)
    (B gA w blkA ofRowA : Nat) {b20 : Build} {s20 : VSt} {X : Weigh.Pt Ext}
    (hwX : X.w.length = 5) (hpX : X.p.length = 6) (hrX : X.r.length = p.k)
    (hx_lo : pubAt p + 24 ≤ o.x)
    (hspare : o.x + 24 * p.n ≤ o.spare.1 ∧ o.spare.1 + 24 * o.spare.2 ≤ B)
    (_hsp24 : 24 ≤ o.spare.1)
    (hgA : gA = B + 48 * p.n) (hw : w = gA + 24 * 13) (hblkA : blkA = w + 168) (hofRA : ofRowA = w + 24 * 51)
    (hbn : b20.next = w + 24 * 52)
    (hfv20 : FrontValues p name I s20)
    (hx20 : ∀ i, ∀ h : i < p.n, s20.elts (o.x + 24 * i) = some (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega)))
    (hxb20 : ∀ i, ∀ h : i < p.n,
      s20.elts (B + 48 * i) = some (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))))
    (hgam20 : ∀ j, j < 13 → s20.elts (gA + 24 * j) = some (ringPow (Front.coins p name I).gamma j))
    (hblk20 : s20.elts (blkA + 24 * 31) = some (eqTab X.w 31))
    (hofR4 : s20.elts ofRowA = some (CommRingOps.mul
      (add (add (add (CommRingOps.mul (ringPow (Front.coins p name I).gamma 2) (Dsig.LastProof.comb3 (Front.coins p name I).beta (fun e => eqTab X.w e)))
                     (CommRingOps.mul (ringPow (Front.coins p name I).gamma 3) (Dsig.LastProof.comb3 (Front.coins p name I).beta (fun e => eqTab X.w (3 + e)))))
                (CommRingOps.mul (ringPow (Front.coins p name I).gamma 4) (Weigh.carriesW (Front.coins p name I).beta X.w)))
           (CommRingOps.mul (ringPow (Front.coins p name I).gamma 5) (eqTab X.w 27)))
      (Weigh.along (Front.coins p name I).beta X.p)))
    (rest : Nat → Gen Unit) (P : Unit → Build → Prop)
    (hcont : ∀ b29,
      let atRowA := w + 24 * 54
      let c := Front.coins p name I
      (∃ tail, b29.steps.toList = b20.steps.toList ++ tail ∧
        b29.next = w + 24 * 57 ∧ b29.marks = b20.marks ∧
        let s29 := afterSteps E I s20 (primitiveSteps tail)
        KeptOut w (w + 24 * 57) s20 s29 ∧
        (∀ z, w + 24 ≤ z → z + 24 ≤ w + 24 * 51 → s29.elts z = s20.elts z) ∧
        s29.elts atRowA = some (eqPoints c.r X.r) ∧
        inputs E I w (primitiveSteps tail) s20 =
          let al := Weigh.along c.beta X.p
          let rp := Weigh.rowPart X c.r
          let val := Dsig.LastProof.comb3 c.beta (fun e => eqTab X.w e)
          let quot := Dsig.LastProof.comb3 c.beta (fun e => eqTab X.w (3 + e))
          let carr := Weigh.carriesW c.beta X.w
          let kap := eqTab X.w 27
          [(.product, CommRingOps.mul (ringPow c.gamma 2) (Dsig.LastProof.combine c.gamma
            [CommRingOps.mul (CommRingOps.mul val al) rp,
             CommRingOps.mul (CommRingOps.mul quot al) rp,
             CommRingOps.mul (CommRingOps.mul carr al) rp,
             CommRingOps.mul (CommRingOps.mul kap al) rp,
             CommRingOps.mul (CommRingOps.mul (eqTab X.w 31) (eqTab X.p 0)) rp,
             CommRingOps.mul (CommRingOps.mul (eqTab X.w 31) (eqTab X.p 1)) rp,
             CommRingOps.mul (CommRingOps.mul (eqTab X.w 31) (eqTab X.p 2)) rp]))]) →
      wpG (rest atRowA) P b29) :
    let k := p.k
    let oneA := cellsN; let r := rowsR p (rowN p)
    let x := o.x; let xr := x + 24 * 11
    let co (i : Nat) : Nat := B + 48 * i
    let gam (i : Nat) : Nat := gA + 24 * i
    let block (bk : Nat) : Nat := blkA + 24 * bk
    wpG (do
          let flags ← fMulNew (gam 6) (co 5)
          mulAddTo flags (gam 7) (x + 24 * 5)
          mulTo flags flags (co 6)
          let third ← fMulNew (gam 8) (co 5)
          mulAddTo flags third (x + 24 * 6)
          for i in [7:11] do mulTo flags flags (co i)
          mulAddTo ofRowA flags (block 31)
          let atRow ← eqOf oneA r xr k
          mulAddTo w ofRowA atRow
          rest atRow) P b20 := by
  let c := Front.coins p name I
  have hn_eq : p.n = 11 + p.k := rfl
  have hC : cellsN = heap + 128 := rfl
  have hR : rowN p = cellsN + 24 * (2 * (11 + p.k) + 14) := rfl
  have hRp : rowsR p (rowN p) = rowN p + 96 + 24 * p.k + 1632 := rfl
  have hH : hashN p = rowN p + 24 * (2 * p.k + 89) := rfl
  have hD : readN p = hashN p + 24 * (11 + p.k + 14) := rfl
  have hW : wireN p = readN p + 24 * (p.k + 9) := rfl
  have hU : pubAt p = wireN p + 24 * (p.k + 9) := rfl
  have keepPre := fun {hi : Nat} {s' : VSt} (hk : KeptOut B hi s20 s') => bodyKeepPre hwX hpX hrX hx_lo hspare hfv20 hx20 hk
  have hxb5 : s20.elts (B + 48 * 5) = some (CommRingOps.sub one (X.p[0]'(by omega))) := by
    have h := hxb20 (5 + 0) (by omega); rw [body_xp_at hwX hpX hrX 0 (by decide)] at h; exact h
  have hx5 : s20.elts (o.x + 24 * 5) = some (X.p[0]'(by omega)) := by
    have h := hx20 (5 + 0) (by omega); rw [body_xp_at hwX hpX hrX 0 (by decide)] at h; exact h
  have hxb6 : s20.elts (B + 48 * 6) = some (CommRingOps.sub one (X.p[1]'(by omega))) := by
    have h := hxb20 (5 + 1) (by omega); rw [body_xp_at hwX hpX hrX 1 (by decide)] at h; exact h
  have hx6 : s20.elts (o.x + 24 * 6) = some (X.p[1]'(by omega)) := by
    have h := hx20 (5 + 1) (by omega); rw [body_xp_at hwX hpX hrX 1 (by decide)] at h; exact h
  rw [wpG_bind]
  refine wpG_mono (fMulNew (gA + 24 * 6) (B + 48 * 5)) (fun flA b21 ⟨t21, hs21, hflA, hn21, hm21, hfl0, hk21, hi21⟩ => ?_) b20
    (step_fMulNew E I w (gA + 24 * 6) (B + 48 * 5) (by rw [hbn]; omega)
      (hgam20 6 (by decide)) hxb5)
  rw [hbn] at hflA hn21 hk21; subst hflA
  let flA := w + 24 * 52
  let s21 := afterSteps E I s20 (primitiveSteps t21)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo flA (gA + 24 * 7) (o.x + 24 * 5)) (fun _ b22 ⟨t22, hs22, hn22, hm22, hfl1, hk22, hi22⟩ => ?_) b21
    (step_mulAddTo E I w flA (gA + 24 * 7) (o.x + 24 * 5) (by unfold flA; omega) hfl0
      ((hk21.1 _ (by omega)).trans (hgam20 7 (by decide)))
      ((hk21.1 _ (by omega)).trans hx5))
  let s22 := afterSteps E I s21 (primitiveSteps t22)
  rw [wpG_bind]
  refine wpG_mono (mulTo flA flA (B + 48 * 6)) (fun _ b23 ⟨t23, hs23, hn23, hm23, hfl2, hk23, hi23⟩ => ?_) b22
    (step_mulTo E I w flA flA (B + 48 * 6) (by unfold flA; omega) hfl1
      ((hk22.1 _ (by unfold flA; omega)).trans ((hk21.1 _ (by omega)).trans hxb6)))
  let s23 := afterSteps E I s22 (primitiveSteps t23)
  have hk_20_23 : KeptOut flA (flA + 24) s20 s23 := keptOut_trans hk21 (keptOut_trans hk22 hk23)
  have hn23' : b23.next = w + 24 * 53 := by rw [hn23, hn22, hn21]
  rw [wpG_bind]
  refine wpG_mono (fMulNew (gA + 24 * 8) (B + 48 * 5)) (fun thA b24 ⟨t24, hs24, hthA, hn24, hm24, hth0, hk24, hi24⟩ => ?_) b23
    (step_fMulNew E I w (gA + 24 * 8) (B + 48 * 5) (by rw [hn23']; omega)
      ((hk_20_23.1 _ (by unfold flA; omega)).trans (hgam20 8 (by decide)))
      ((hk_20_23.1 _ (by unfold flA; omega)).trans hxb5))
  rw [hn23'] at hthA hn24 hk24; subst hthA
  let thA := w + 24 * 53
  let s24 := afterSteps E I s23 (primitiveSteps t24)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo flA thA (o.x + 24 * 6)) (fun _ b25 ⟨t25, hs25, hn25, hm25, hfl3, hk25, hi25⟩ => ?_) b24
    (step_mulAddTo E I w flA thA (o.x + 24 * 6) (by unfold flA; omega)
      ((hk24.1 _ (by unfold flA; omega)).trans hfl2) hth0
      ((hk24.1 _ (by omega)).trans ((hk_20_23.1 _ (by unfold flA; omega)).trans hx6)))
  let s25 := afterSteps E I s24 (primitiveSteps t25)
  have hk_20_25 : KeptOut (w + 24 * 52) (w + 24 * 54) s20 s25 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by unfold flA; omega) hk_20_23)
      (keptOut_trans (keptOut_mono (by omega) (by omega) hk24) (keptOut_mono (by unfold flA; omega) (by unfold flA; omega) hk25))
  rw [wpG_bind]
  refine wpG_mono (for i in [7:11] do mulTo flA flA (B + 48 * i))
    (fun _ b26 ⟨t26, hs26, hn26, hm26, hfl4, hk26, hi26⟩ => ?_) b25
    (step_mulRange E I w flA 7 11 (fun i => B + 48 * i) (fv := fun j => CommRingOps.sub one (X.p.getD (2 + j) zero))
      (by decide) (by unfold flA; omega) hfl3
      (fun j hj1 hj2 => ⟨by
          have h := (hk_20_25.1 _ (by omega)).trans (hxb20 (5 + (2 + (j - 7))) (by omega))
          rw [body_xp_at hwX hpX hrX (2 + (j - 7)) (by omega),
              show B + 48 * (5 + (2 + (j - 7))) = B + 48 * j by omega] at h
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact h,
        by unfold flA; omega⟩))
  let s26 := afterSteps E I s25 (primitiveSteps t26)
  have hfl_eq : s26.elts flA = some (add (add (CommRingOps.mul (ringPow c.gamma 6) (eqTab X.p 0))
      (CommRingOps.mul (ringPow c.gamma 7) (eqTab X.p 1))) (CommRingOps.mul (ringPow c.gamma 8) (eqTab X.p 2))) := by
    rw [hfl4]; apply congrArg some
    have hget : ∀ m (hm : m < 6), X.p.getD m zero = X.p[m]'(by omega) := fun m hm => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hrf := row_flags_eq c.gamma X.p hpX; dsimp only at hrf
    rw [← hrf]
    simp only [Dsig.LastProof.prodTo, hget 2 (by decide), hget 3 (by decide), hget 4 (by decide), hget 5 (by decide)]
    field_alg
  have hk_20_26 : KeptOut (w + 24 * 52) (w + 24 * 54) s20 s26 :=
    keptOut_trans hk_20_25 (keptOut_mono (by unfold flA; omega) (by unfold flA; omega) hk26)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo ofRowA flA (blkA + 24 * 31))
    (fun _ b27 ⟨t27, hs27, hn27, hm27, hofR_fin, hk27, hi27⟩ => ?_) b26
    (step_mulAddTo E I w ofRowA flA (blkA + 24 * 31) (by omega)
      ((hk_20_26.1 _ (by omega)).trans hofR4) hfl_eq ((hk_20_26.1 _ (by omega)).trans hblk20))
  let s27 := afterSteps E I s26 (primitiveSteps t27)
  have hk_20_27 : KeptOut (w + 24 * 51) (w + 24 * 54) s20 s27 :=
    keptOut_trans (keptOut_mono (by omega) (Nat.le_refl _) hk_20_26) (keptOut_mono (by omega) (by omega) hk27)
  have hpre27 := keepPre (keptOut_mono (by omega) (Nat.le_refl _) hk_20_27)
  have hn27' : b27.next = w + 24 * 54 := by rw [hn27, hn26, hn25, hn24]
  have hr_len : c.r.length = p.k := by simp [c, Front.coins, coinsRows]
  rw [wpG_bind]
  refine wpG_mono (eqOf cellsN (rowsR p (rowN p)) (o.x + 24 * 11) p.k)
    (fun atRowA b28 ⟨t28, hs28, hatR, hn28, hm28, hatR_val, hk28, hi28⟩ => ?_) b27
    (step_eqOf E I w cellsN (rowsR p (rowN p)) (o.x + 24 * 11) p.k (as := c.r) (cs := X.r)
      (by rw [hn27']; omega) hpre27.1.one (by rw [hn27']; omega) hr_len hrX
      (fun j hj => by have := hpre27.1.r j hj; simpa [c, Front.coins, coinsRows] using this)
      (fun j hj => by rw [show o.x + 24 * 11 + 24 * j = o.x + 24 * (11 + j) by omega, ← body_xr_at hwX hpX hrX j hj]
                      exact hpre27.2 (11 + j) (by omega))
      (fun j hj => by rw [hn27']; omega) (fun j hj => by rw [hn27']; omega))
  rw [hn27'] at hatR hn28 hk28; subst hatR
  let atRowA := w + 24 * 54
  let s28 := afterSteps E I s27 (primitiveSteps t28)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo w ofRowA atRowA) (fun _ b29 ⟨t29, hs29, hn29, hm29, hk29, hi29⟩ => ?_) b28
    (step_mulAddTo_weight E I w ofRowA atRowA ((hk28.1 _ (by omega)).trans hofR_fin) hatR_val)
  let s29 := afterSteps E I s28 (primitiveSteps t29)
  have hp2_eq := prod2_eq c.gamma c.beta X c.r hpX (by rw [hrX, hr_len])
  have hk_20_28 : KeptOut (w + 24 * 51) (w + 24 * 57) s20 s28 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk_20_27) (keptOut_mono (by omega) (by omega) hk28)
  have hk_20_29 : KeptOut w (w + 24 * 57) s20 s29 :=
    keptOut_trans (keptOut_mono (by omega) (Nat.le_refl _) hk_20_28) (keptOut_mono (Nat.le_refl _) (by omega) hk29)
  have hev : afterSteps E I s20 (primitiveSteps (t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26 ++ t27 ++ t28 ++ t29)) = s29 := by
    simp only [primitiveSteps_append, afterSteps_append]; rfl
  refine hcont b29 ⟨t21 ++ t22 ++ t23 ++ t24 ++ t25 ++ t26 ++ t27 ++ t28 ++ t29,
    by simp only [hs29, hs28, hs27, hs26, hs25, hs24, hs23, hs22, hs21, List.append_assoc],
    by rw [hn29, hn28],
    by rw [hm29, hm28, hm27, hm26, hm25, hm24, hm23, hm22, hm21],
    by rw [hev]; exact hk_20_29,
    fun z hz1 hz2 => by rw [hev]; exact (hk29.1 z (by omega)).trans (hk_20_28.1 z (by omega)),
    by rw [hev]; exact (hk29.1 _ (by omega)).trans hatR_val,
    by simp only [primitiveSteps_append, inputs_append', afterSteps_append]
       rw [hi21, hi22, hi23, hi24, hi25, hi26, hi27, hi28, hi29]
       simp only [List.nil_append, List.append_nil]
       exact congrArg (fun x => [(Kind.product, x)]) hp2_eq⟩

set_option maxHeartbeats 800000 in
/-- Stage 9 (Product 3, `ofWords`): 6 generator steps in CPS form. -/
private theorem step_body_prod3_cps (E : Env) (I : Bytes) (p : Plan) (o : Opened) (name : List UInt64)
    (B gA w blkA alongA tA : Nat) {b29 : Build} {s29 : VSt} {X : Weigh.Pt Ext}
    (hwX : X.w.length = 5) (hpX : X.p.length = 6) (hrX : X.r.length = p.k)
    (hx_lo : pubAt p + 24 ≤ o.x)
    (hspare : o.x + 24 * p.n ≤ o.spare.1 ∧ o.spare.1 + 24 * o.spare.2 ≤ B)
    (_hsp24 : 24 ≤ o.spare.1)
    (hgA : gA = B + 48 * p.n) (hw : w = gA + 24 * 13) (hblkA : blkA = w + 168)
    (halA : alongA = w + 24 * 39) (htA : tA = w + 24 * 40)
    (hbn : b29.next = w + 24 * 57)
    (hfv29 : FrontValues p name I s29)
    (hx29 : ∀ i, ∀ h : i < p.n, s29.elts (o.x + 24 * i) = some (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega)))
    (hgam29 : ∀ i, i < 3 → s29.elts (gA + 24 * (9 + i)) = some (ringPow (Front.coins p name I).gamma (9 + i)))
    (hblk29 : ∀ j, j < 32 → s29.elts (blkA + 24 * j) = some (eqTab X.w j))
    (hal29 : s29.elts alongA = some (Weigh.along (Front.coins p name I).beta X.p))
    (rest : Gen Unit) (P : Unit → Build → Prop)
    (hcont : ∀ b35,
      let c := Front.coins p name I
      let S := splitOf p name I
      (∃ tail, b35.steps.toList = b29.steps.toList ++ tail ∧
        b35.next = w + 24 * 93 ∧ b35.marks = b29.marks ∧
        let s35 := afterSteps E I s29 (primitiveSteps tail)
        KeptOut w (w + 24 * 93) s29 s35 ∧
        (∀ z, (w + 24 ≤ z ∧ z + 24 ≤ tA) ∨ (tA + 24 ≤ z ∧ z + 24 ≤ w + 24 * 57) → s35.elts z = s29.elts z) ∧
        inputs E I w (primitiveSteps tail) s29 =
          let al := Weigh.along c.beta X.p
          [(.product, CommRingOps.mul (ringPow c.gamma 9) (Dsig.LastProof.combine c.gamma
            [CommRingOps.mul (CommRingOps.mul (Weigh.wordsFrom S.sl X.w 0) al) (mle (eqTab X.r) S.sh),
             CommRingOps.mul (CommRingOps.mul (Weigh.wordsFrom S.sl X.w 1) al) (mle (eqTab X.r) S.sh),
             CommRingOps.mul (CommRingOps.mul (Weigh.wordsFrom S.sl X.w 2) al) (mle (eqTab X.r) S.sh)]))]) →
      wpG rest P b35) :
    let k := p.k
    let oneA := cellsN; let naught := cellsN + 24
    let a := readN p + 24
    let x := o.x; let xr := x + 24 * 11
    let gam (i : Nat) : Nat := gA + 24 * i
    let block (bk : Nat) : Nat := blkA + 24 * bk
    wpG (do
          let low ← eqTableNew a 5
          let ofWords ← room 1
          copyTo ofWords naught
          for i in [0:3] do
            put (.dot tA low (block i) (32 - i))
            mulAddTo ofWords (gam (9 + i)) tA
          mulTo ofWords ofWords alongA
          mulAddTo w ofWords (← eqOf oneA (a + 24 * 5) xr k)
          rest) P b29 := by
  let c := Front.coins p name I
  let S := splitOf p name I
  have hn_eq : p.n = 11 + p.k := rfl
  have hC : cellsN = heap + 128 := rfl
  have hR : rowN p = cellsN + 24 * (2 * (11 + p.k) + 14) := rfl
  have hH : hashN p = rowN p + 24 * (2 * p.k + 89) := rfl
  have hD : readN p = hashN p + 24 * (11 + p.k + 14) := rfl
  have hW : wireN p = readN p + 24 * (p.k + 9) := rfl
  have hU : pubAt p = wireN p + 24 * (p.k + 9) := rfl
  have keepPre := fun {hi : Nat} {s' : VSt} (hk : KeptOut B hi s29 s') => bodyKeepPre hwX hpX hrX hx_lo hspare hfv29 hx29 hk
  rw [wpG_bind]
  refine wpG_mono (eqTableNew (readN p + 24) 5)
    (fun lowA b30 ⟨t30, hs30, hlowA, hn30, hm30, hlow30, hk30, hi30⟩ => ?_) b29
    (step_eqTableNew E I w (readN p + 24) 5 (s := s29) (by rw [hbn]; omega) S.hsl
      (fun j hj => by have := hfv29.a j (by omega); simpa [S, splitOf, c, Front.coins, coinsS] using this))
  rw [hbn] at hlowA hn30 hk30; subst hlowA
  let lowA := w + 24 * 57
  let s30 := afterSteps E I s29 (primitiveSteps t30)
  have hn30' : b30.next = w + 24 * 89 := by have := hn30; omega
  rw [wpG_bind, wpG_room, wpG_bind]
  rw [hn30']
  let ofWordsA := w + 24 * 89
  refine wpG_mono (copyTo ofWordsA (cellsN + 24)) (fun _ b31 ⟨t31, hs31, hn31, hm31, hofW0, hk31, hi31⟩ => ?_) _
    (step_copyTo E I w ofWordsA (cellsN + 24) (by unfold ofWordsA; omega) ((hk30.1 _ (by omega)).trans hfv29.naught))
  let s31 := afterSteps E I s30 (primitiveSteps t31)
  have hk_29_31 : KeptOut (w + 24 * 57) (w + 24 * 90) s29 s31 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk30) (keptOut_mono (by unfold ofWordsA; omega) (by unfold ofWordsA; omega) hk31)
  rw [wpG_bind]
  refine wpG_mono _ (fun _ b32 ⟨t32, hs32, hn32, hm32, hofW1, hk32, hi32⟩ => ?_) b31
    (step_ofWordsLoop E I w ofWordsA tA lowA blkA gA (by omega) (by unfold ofWordsA; omega)
      (by unfold ofWordsA; omega) hofW0
      (fun j hj => ⟨(hk31.1 _ (by unfold ofWordsA lowA; omega)).trans (hlow30 j hj), by unfold lowA ofWordsA; omega⟩)
      (fun j hj => ⟨(hk_29_31.1 _ (by omega)).trans (hblk29 j hj), by omega⟩)
      (fun i hi => ⟨(hk_29_31.1 _ (by omega)).trans (hgam29 i hi), by omega⟩))
  let s32 := afterSteps E I s31 (primitiveSteps t32)
  rw [wpG_bind]
  refine wpG_mono (mulTo ofWordsA ofWordsA alongA) (fun _ b33 ⟨t33, hs33, hn33, hm33, hofW2, hk33, hi33⟩ => ?_) b32
    (step_mulTo E I w ofWordsA ofWordsA alongA (by unfold ofWordsA; omega) hofW1
      ((hk32.1 _ (by omega) (by unfold ofWordsA; omega)).trans ((hk_29_31.1 _ (by omega)).trans hal29)))
  let s33 := afterSteps E I s32 (primitiveSteps t33)
  have hk32_out : KeptOut w (w + 24 * 90) s31 s32 :=
    ⟨fun z hz => hk32.1 z (by omega) (by unfold ofWordsA; omega),
     fun z hz => hk32.2 z (by omega) (by unfold ofWordsA; omega)⟩
  have hk_29_33 : KeptOut w (w + 24 * 90) s29 s33 :=
    keptOut_trans (keptOut_mono (by omega) (Nat.le_refl _) hk_29_31)
      (keptOut_trans hk32_out (keptOut_mono (by unfold ofWordsA; omega) (by unfold ofWordsA; omega) hk33))
  have hpre33 := keepPre (keptOut_mono (by omega) (Nat.le_refl _) hk_29_33)
  have hn33' : b33.next = w + 24 * 90 := by rw [hn33, hn32, hn31]
  have hsh_len : S.sh.length = p.k := by simp [S, splitOf, Front.coins, coinsS]
  rw [wpG_bind]
  refine wpG_mono (eqOf cellsN (readN p + 24 + 24 * 5) (o.x + 24 * 11) p.k)
    (fun eqSh b34 ⟨t34, hs34, heqSh, hn34, hm34, heqSh_val, hk34, hi34⟩ => ?_) b33
    (step_eqOf E I w cellsN (readN p + 24 + 24 * 5) (o.x + 24 * 11) p.k (as := S.sh) (cs := X.r)
      (by rw [hn33']; omega) hpre33.1.one (by rw [hn33']; omega) hsh_len hrX
      (fun j hj => by
        rw [show readN p + 24 + 24 * 5 + 24 * j = readN p + 24 + 24 * (5 + j) by omega]
        have := hpre33.1.a (5 + j) (by omega); simpa [S, splitOf, c, Front.coins, coinsS] using this)
      (fun j hj => by rw [show o.x + 24 * 11 + 24 * j = o.x + 24 * (11 + j) by omega, ← body_xr_at hwX hpX hrX j hj]
                      exact hpre33.2 (11 + j) (by omega))
      (fun j hj => by rw [hn33']; omega) (fun j hj => by rw [hn33']; omega))
  rw [hn33'] at heqSh hn34 hk34; subst heqSh
  let s34 := afterSteps E I s33 (primitiveSteps t34)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo w ofWordsA (w + 24 * 90)) (fun _ b35 ⟨t35, hs35, hn35, hm35, hk35, hi35⟩ => ?_) b34
    (step_mulAddTo_weight E I w ofWordsA (w + 24 * 90) ((hk34.1 _ (by unfold ofWordsA; omega)).trans hofW2) heqSh_val)
  let s35 := afterSteps E I s34 (primitiveSteps t35)
  have hp3_eq := prod3_eq c.gamma c.beta X S.sl S.sh (by rw [hrX, hsh_len])
  have hk_29_35 : KeptOut w (w + 24 * 93) s29 s35 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk_29_33)
      (keptOut_trans (keptOut_mono (by omega) (by omega) hk34) (keptOut_mono (Nat.le_refl _) (by omega) hk35))
  have hk_mid : ∀ z, (w + 24 ≤ z ∧ z + 24 ≤ tA) ∨ (tA + 24 ≤ z ∧ z + 24 ≤ w + 24 * 57) → s35.elts z = s29.elts z := fun z hz =>
    (hk35.1 z (by omega)).trans ((hk34.1 z (by omega)).trans ((hk33.1 z (by unfold ofWordsA; omega)).trans
      ((hk32.1 z (by omega) (by unfold ofWordsA; omega)).trans ((hk31.1 z (by unfold ofWordsA; omega)).trans
        (hk30.1 z (by omega))))))
  have hev : afterSteps E I s29 (primitiveSteps (t30 ++ t31 ++ t32 ++ t33 ++ t34 ++ t35)) = s35 := by
    simp only [primitiveSteps_append, afterSteps_append]; rfl
  refine hcont b35 ⟨t30 ++ t31 ++ t32 ++ t33 ++ t34 ++ t35,
    by simp only [hs35, hs34, hs33, hs32, hs31, hs30, List.append_assoc],
    by rw [hn35, hn34],
    by rw [hm35, hm34, hm33, hm32, hm31, hm30],
    by rw [hev]; exact hk_29_35,
    fun z hz => by rw [hev]; exact hk_mid z hz,
    by simp only [primitiveSteps_append, inputs_append', afterSteps_append]
       rw [hi30, hi31, hi32, hi33, hi34, hi35]
       simp only [List.nil_append, List.append_nil]
       exact congrArg (fun x => [(Kind.product, x)]) hp3_eq⟩

set_option maxHeartbeats 800000 in
/-- Complete `wpG` evaluation of `weightBodyG p o` (`Wired.lean:529-640`). -/
theorem step_weightBodyG (E : Env) (I : Bytes) (p : Plan) (o : Opened) (name : List UInt64)
    {b : Build} {s : VSt} {X : Weigh.Pt Ext}
    (hk5 : 5 ≤ p.k) (hk6 : p.cols.isSome = true → 6 ≤ p.k)
    (hnch1 : 1 ≤ p.nch) (hnch12 : p.nch ≤ 12) (hnch_fit : ∀ i, i < p.nch → 2 * i < p.k + 5)
    (hwX : X.w.length = 5) (hpX : X.p.length = 6) (hrX : X.r.length = p.k)
    (hx_lo : pubAt p + 24 ≤ o.x)
    (hspare : o.x + 24 * p.n ≤ o.spare.1 ∧ o.spare.1 + 24 * o.spare.2 ≤ b.next)
    (hsp24 : 24 ≤ o.spare.1)
    (hfv : FrontValues p name I s)
    (hx : ∀ i, ∀ h : i < p.n, s.elts (o.x + 24 * i) = some (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega)))
    (hnoPart : ∀ bx : Build, bx.next = closeN p b.next → bx.marks = b.marks →
      let w := b.next + 48 * p.n + 24 * 13
      let afterA := w + 24 * (118 + 4 * p.nch)
      let g : Gen Unit := withRoomsAt o.spare.1 o.spare.2 do
        let reads ← hashWeightsG p cellsN (cellsN + 24) (pubAt p) o.x b.next (w + 168) (hashN p) (hashN p + 24 * p.n)
        mulTo afterA afterA (pubAt p)
        mulTo afterA afterA (pubAt p)
        mulAddTo w reads afterA
      ((g.run { bx with steps := #[] }).2.steps.toList).all (fun st => !st.isPart) = true) :
    let B := b.next
    let w := B + 48 * p.n + 24 * 13
    let c := Front.coins p name I
    let S := splitOf p name I
    wpG (weightBodyG p o) (fun _ b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧
        b'.next = closeN p B ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        (∀ i, ∀ h : i < p.n,
          s'.elts (B + 48 * i) = some (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))) ∧
          s'.elts (B + 48 * i + 24) = some (CommRingOps.sub (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))
            (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))))) ∧
        KeptBody o.spare.1 (o.spare.1 + 24 * o.spare.2) B (closeN p B + 24 * hashWeightRooms p) s s' ∧
        inputs E I w (primitiveSteps tail) s =
          [(.seed, one)] ++ List.zipWith (fun a y => (.factor, eqBit a y)) X.all c.zeta ++
          groups c.gamma [1, 7, 3, 4 * p.nch, 1, 1] ((Weigh.closedH p.k p.nch p.cols c X S).drop 1) c.gamma) b := by
  let B := b.next
  let gA := B + 48 * p.n
  let w := gA + 24 * 13
  let blkA := w + 168
  let alongA := w + 24 * 39
  let tA := w + 24 * 40
  let valA := w + 24 * 41
  let quotA := w + 24 * 42
  let carA := w + 24 * 46
  let ofRowA := w + 24 * 51
  let atRowA := w + 24 * 54
  let c := Front.coins p name I
  let S := splitOf p name I
  unfold weightBodyG
  refine step_body_pre_cps E I p o name hwX hpX hrX hx_lo hspare hsp24 hfv hx _ _
    (fun b8 ⟨t1, hs1, hn1, hm1, hk1, hxb8, hgam8, hblk8, hal8, hi1⟩ => ?_)
  let s8 := afterSteps E I s (primitiveSteps t1)
  have hpre8 := bodyKeepPre hwX hpX hrX hx_lo hspare hfv hx hk1
  refine step_body_carries_cps E I p o name B gA w blkA hx_lo hspare hsp24 rfl rfl rfl hn1 hpre8.1 hblk8 _ _
    (fun b15 ⟨t2, hs2, hn2, hm2, hk2, hval15, hquot15, hcar15, hi2⟩ => ?_)
  let s15 := afterSteps E I s8 (primitiveSteps t2)
  have hk_0_15 : KeptOut B (w + 24 * 51) s s15 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk1) (keptOut_mono (by unfold w gA; omega) (Nat.le_refl _) hk2)
  have hgam15 : ∀ j, j < 13 → s15.elts (gA + 24 * j) = some (ringPow c.gamma j) := fun j hj =>
    (hk2.1 _ (by unfold gA w; omega)).trans (hgam8 j hj)
  have hblk15 : ∀ j, j < 32 → s15.elts (blkA + 24 * j) = some (eqTab X.w j) := fun j hj =>
    (hk2.1 _ (by unfold blkA; omega)).trans (hblk8 j hj)
  have hal15 : s15.elts alongA = some (Weigh.along c.beta X.p) := (hk2.1 _ (by unfold alongA; omega)).trans hal8
  refine step_body_ofRow_cps E I p name B gA w blkA alongA valA quotA carA
    rfl rfl rfl rfl rfl rfl rfl hn2 hgam15 hblk15 hal15 hval15 hquot15 hcar15 _ _
    (fun b20 ⟨t3, hs3, hn3, hm3, hk3, hofR4, hi3⟩ => ?_)
  let s20 := afterSteps E I s15 (primitiveSteps t3)
  have hk_0_20 : KeptOut B (w + 24 * 52) s s20 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk_0_15)
      (keptOut_mono (by unfold w gA; omega) (by omega) hk3)
  have hpre20 := bodyKeepPre hwX hpX hrX hx_lo hspare hfv hx hk_0_20
  have hxb20 : ∀ i, ∀ h : i < p.n,
      s20.elts (B + 48 * i) = some (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))) :=
    fun i hi => (hk3.1 _ (by unfold w gA; omega)).trans ((hk2.1 _ (by unfold w gA; omega)).trans (hxb8 i hi).1)
  have hgam20 : ∀ j, j < 13 → s20.elts (gA + 24 * j) = some (ringPow c.gamma j) := fun j hj =>
    (hk3.1 _ (by unfold gA w; omega)).trans (hgam15 j hj)
  have hblk20_31 : s20.elts (blkA + 24 * 31) = some (eqTab X.w 31) := (hk3.1 _ (by unfold blkA; omega)).trans (hblk15 31 (by decide))
  refine step_body_flags_cps E I p o name B gA w blkA ofRowA
    hwX hpX hrX hx_lo hspare hsp24 rfl rfl rfl rfl hn3 hpre20.1 hpre20.2 hxb20 hgam20 hblk20_31 hofR4 _ _
    (fun b29 ⟨t4, hs4, hn4, hm4, hk4, hmid4, hatR29, hi4⟩ => ?_)
  let s29 := afterSteps E I s20 (primitiveSteps t4)
  have hk_0_29 : KeptOut B (w + 24 * 57) s s29 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk_0_20) (keptOut_mono (by unfold w gA; omega) (Nat.le_refl _) hk4)
  have hpre29 := bodyKeepPre hwX hpX hrX hx_lo hspare hfv hx hk_0_29
  have hgam29 : ∀ j, j < 13 → s29.elts (gA + 24 * j) = some (ringPow c.gamma j) := fun j hj =>
    (hk4.1 _ (by unfold gA w; omega)).trans (hgam20 j hj)
  have hblk29 : ∀ j, j < 32 → s29.elts (blkA + 24 * j) = some (eqTab X.w j) := fun j hj =>
    (hmid4 _ (by unfold blkA; omega) (by unfold blkA; omega)).trans ((hk3.1 _ (by unfold blkA; omega)).trans (hblk15 j hj))
  have hal29 : s29.elts alongA = some (Weigh.along c.beta X.p) :=
    (hmid4 _ (by unfold alongA; omega) (by unfold alongA; omega)).trans ((hk3.1 _ (by unfold alongA; omega)).trans hal15)
  have hval29 : s29.elts valA = some (Dsig.LastProof.comb3 c.beta (fun e => eqTab X.w e)) :=
    (hmid4 _ (by unfold valA; omega) (by unfold valA; omega)).trans ((hk3.1 _ (by unfold valA; omega)).trans hval15)
  refine step_body_prod3_cps E I p o name B gA w blkA alongA tA
    hwX hpX hrX hx_lo hspare hsp24 rfl rfl rfl rfl rfl hn4 hpre29.1 hpre29.2
    (fun i hi => hgam29 (9 + i) (by omega)) hblk29 hal29 _ _
    (fun b35 ⟨t5, hs5, hn5, hm5, hk5', hmid5, hi5⟩ => ?_)
  let s35 := afterSteps E I s29 (primitiveSteps t5)
  have hk_0_35 : KeptOut B (w + 24 * 93) s s35 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk_0_29) (keptOut_mono (by unfold w gA; omega) (Nat.le_refl _) hk5')
  have hpre35 := bodyKeepPre hwX hpX hrX hx_lo hspare hfv hx hk_0_35
  have hxb35 : ∀ i, ∀ h : i < p.n,
      s35.elts (B + 48 * i) = some (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))) ∧
      s35.elts (B + 48 * i + 24) = some (CommRingOps.sub (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))
        (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega)))) := fun i hi =>
    ⟨(hk5'.1 _ (by unfold w gA; omega)).trans ((hk4.1 _ (by unfold w gA; omega)).trans (hxb20 i hi)),
     (hk5'.1 _ (by unfold w gA; omega)).trans ((hk4.1 _ (by unfold w gA; omega)).trans
       ((hk3.1 _ (by unfold w gA; omega)).trans ((hk2.1 _ (by unfold w gA; omega)).trans (hxb8 i hi).2)))⟩
  have hgam35 : s35.elts (gA + 24 * 12) = some (ringPow c.gamma 12) :=
    (hk5'.1 _ (by unfold gA w; omega)).trans (hgam29 12 (by decide))
  have hblk35 : ∀ j, j < 32 → s35.elts (blkA + 24 * j) = some (eqTab X.w j) := fun j hj =>
    (hmid5 _ (.inl (by unfold blkA tA; omega))).trans (hblk29 j hj)
  have hal35 : s35.elts alongA = some (Weigh.along c.beta X.p) :=
    (hmid5 _ (.inl (by unfold alongA tA; omega))).trans hal29
  have hval35 : s35.elts valA = some (Dsig.LastProof.comb3 c.beta (fun e => eqTab X.w e)) :=
    (hmid5 _ (.inr (by unfold tA valA; omega))).trans hval29
  have hatR35 : s35.elts atRowA = some (eqPoints c.r X.r) :=
    (hmid5 _ (.inr (by unfold tA atRowA; omega))).trans hatR29
  have hm35 : b35.marks = b.marks := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  refine wpG_mono _ (fun _ b36 ⟨t6, hs6, hn6, hm6, hxb6, hkb6, hi6⟩ => ?_) b35
    (step_weightBody_tail E I p o name B gA w blkA alongA tA valA atRowA hk5 hk6 hnch1 hnch12 hnch_fit hwX hpX hrX
      ⟨hsp24, hspare.1, hspare.2, hx_lo, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hn5⟩
      hpre35.1 hpre35.2 hxb35 hgam35 hblk35 hal35 hval35 hatR35
      (fun bx hbn hbm => hnoPart bx hbn (hbm.trans hm35)))
  have hev : afterSteps E I s (primitiveSteps (t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6)) = afterSteps E I s35 (primitiveSteps t6) := by
    simp only [primitiveSteps_append, afterSteps_append]; rfl
  refine ⟨t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6,
    by simp only [hs6, hs5, hs4, hs3, hs2, hs1, List.append_assoc],
    hn6, hm6.trans hm35, ?_, ?_, ?_⟩
  · rw [hev]; exact hxb6
  · rw [hev]
    exact keptBody_trans (keptBody_of_b (Nat.le_refl _) (by unfold closeN w gA; omega) hk_0_35) hkb6
  · simp only [primitiveSteps_append, inputs_append', afterSteps_append]
    rw [hi1, hi2, hi3, hi4, hi5, hi6]
    rw [groups_closedH p.k p.nch p.cols c X S, ← hashExpected_eq_combine p c.gamma X S.zc S.zw S.zp S.ki S.ku S.ke]
    dsimp only
    simp only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc]
    rfl

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.step_weightBodyG
