-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedWeightBodyTailA

/-!
# Tail specification (`step_weightBody_tail`) of `weightBodyG` (`Wired.lean:529-640`)

Combines Products 4–5 (`RecordedWeightBodyTailA`) with Product 6 (`step_prod6_cps`)
and Product 7 (`step_product7`).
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
/-- Stage 12 (Product 6, `off`): 5 generator steps in CPS form. -/
private theorem step_prod6_cps (E : Env) (I : Bytes) (p : Plan) (o : Opened) (name : List UInt64)
    (B gA w blkA alongA tA valA atRowA : Nat) {b18 : Build} {s18 : VSt} {X : Weigh.Pt Ext}
    (hwX : X.w.length = 5) (hpX : X.p.length = 6) (hrX : X.r.length = p.k)
    (hord : TailGeom p o B gA w blkA alongA tA valA atRowA)
    (hbn : b18.next = w + 24 * (120 + 4 * p.nch))
    (hfv : FrontValues p name I s18)
    (hx : ∀ i, ∀ h : i < p.n, s18.elts (o.x + 24 * i) = some (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega)))
    (hxb : ∀ i, ∀ h : i < p.n,
      s18.elts (B + 48 * i) = some (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))) ∧
      s18.elts (B + 48 * i + 24) = some (CommRingOps.sub (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))
        (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega)))))
    (hgam12 : s18.elts (gA + 24 * 12) = some (ringPow (Front.coins p name I).gamma 12))
    (hblk : ∀ j, j < 32 → s18.elts (blkA + 24 * j) = some (eqTab X.w j))
    (hal : s18.elts alongA = some (Weigh.along (Front.coins p name I).beta X.p))
    (hval : s18.elts valA = some (Dsig.LastProof.comb3 (Front.coins p name I).beta (fun e => eqTab X.w e)))
    (hatR : s18.elts atRowA = some (eqPoints (Front.coins p name I).r X.r))
    (haft18 : s18.elts (w + 24 * (118 + 4 * p.nch)) = some (ringPow (Front.coins p name I).gamma (12 + 4 * p.nch)))
    (rest : Gen Unit) (P : Unit → Build → Prop)
    (hcont : ∀ b23,
      (∃ tail, b23.steps.toList = b18.steps.toList ++ tail ∧
        b23.next = closeN p B ∧ b23.marks = b18.marks ∧
        let s23 := afterSteps E I s18 (primitiveSteps tail)
        let c := Front.coins p name I
        TailSafe w tA s18 s23 ∧
        s23.elts (w + 24 * (118 + 4 * p.nch)) = some (ringPow c.gamma (12 + 4 * p.nch)) ∧
        KeptOut w (closeN p B) s18 s23 ∧
        inputs E I w (primitiveSteps tail) s18 =
          [(.product, CommRingOps.mul (ringPow c.gamma (13 + 4 * p.nch))
            (CommRingOps.mul (CommRingOps.mul (eqTab X.w 31) (eqTab X.p 7)) (Weigh.rowPart X c.r)))]) →
      wpG rest P b23) :
    let gamma := pubAt p
    let x := o.x
    let co (i : Nat) : Nat := B + 48 * i
    let block (bk : Nat) : Nat := blkA + 24 * bk
    let afterA := w + 24 * (118 + 4 * p.nch)
    wpG (do
          let off ← fMulNew afterA gamma
          for i in [5:8] do mulTo off off (x + 24 * i)
          for i in [8:11] do mulTo off off (co i)
          mulTo off off (block 31)
          mulAddTo w off atRowA
          rest) P b18 := by
  let c := Front.coins p name I
  have hord' := hord; unfold TailGeom at hord'
  have hn_eq : p.n = 11 + p.k := rfl
  have hcn : closeN p B = w + 24 * (121 + 4 * p.nch) := by unfold closeN; omega
  have keepSafe := fun {s' : VSt} (hs : TailSafe w tA s18 s') => tailKeepSafe hwX hpX hrX hord hfv hx hxb hgam12 hblk hal hval hatR hs
  let afterA := w + 24 * (118 + 4 * p.nch)
  rw [wpG_bind]
  refine wpG_mono (fMulNew afterA (pubAt p)) (fun offA b19 ⟨t19, hs19, hoffA, hn19, hm19, hoff0, hk19, hi19⟩ => ?_) b18
    (step_fMulNew E I w afterA (pubAt p) (by rw [hbn]; omega) haft18 hfv.gamma)
  rw [hbn] at hoffA hn19 hk19; subst hoffA
  let offA := w + 24 * (120 + 4 * p.nch)
  let s19 := afterSteps E I s18 (primitiveSteps t19)
  have hsafe19 : TailSafe w tA s18 s19 := tailSafe_of_out (by omega) hk19
  rw [wpG_bind]
  refine wpG_mono (for i in [5:8] do mulTo offA offA (o.x + 24 * i))
    (fun _ b20 ⟨t20, hs20, hn20, hm20, hoff1, hk20, hi20⟩ => ?_) b19
    (step_mulRange E I w offA 5 8 (fun i => o.x + 24 * i) (fv := fun j => X.p.getD j zero)
      (by decide) (by unfold offA; omega) hoff0
      (fun j hj1 hj2 => ⟨by
          have h := (keepSafe hsafe19).2.1 (5 + (j - 5)) (by omega)
          rw [pt_xp_at hwX hpX hrX (j - 5) (by omega),
              show o.x + 24 * (5 + (j - 5)) = o.x + 24 * j by omega] at h
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact h,
        by unfold offA; omega⟩))
  let s20 := afterSteps E I s19 (primitiveSteps t20)
  have hsafe20 : TailSafe w tA s18 s20 := tailSafe_step_out hsafe19 (by unfold offA; omega) hk20
  rw [wpG_bind]
  refine wpG_mono (for i in [8:11] do mulTo offA offA (B + 48 * i))
    (fun _ b21 ⟨t21, hs21, hn21, hm21, hoff2, hk21, hi21⟩ => ?_) b20
    (step_mulRange E I w offA 8 11 (fun i => B + 48 * i) (fv := fun j => CommRingOps.sub one (X.p.getD (3 + j) zero))
      (by decide) (by unfold offA; omega) hoff1
      (fun j hj1 hj2 => ⟨by
          have h := ((keepSafe hsafe20).2.2.1 (5 + (3 + (j - 8))) (by omega)).1
          rw [pt_xp_at hwX hpX hrX (3 + (j - 8)) (by omega),
              show B + 48 * (5 + (3 + (j - 8))) = B + 48 * j by omega] at h
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact h,
        by unfold offA; omega⟩))
  let s21 := afterSteps E I s20 (primitiveSteps t21)
  have hsafe21 : TailSafe w tA s18 s21 := tailSafe_step_out hsafe20 (by unfold offA; omega) hk21
  rw [wpG_bind]
  refine wpG_mono (mulTo offA offA (blkA + 24 * 31))
    (fun _ b22 ⟨t22, hs22, hn22, hm22, hoff3, hk22, hi22⟩ => ?_) b21
    (step_mulTo E I w offA offA (blkA + 24 * 31) (by unfold offA; omega) hoff2 ((keepSafe hsafe21).2.2.2.2.1 31 (by decide)))
  let s22 := afterSteps E I s21 (primitiveSteps t22)
  have hsafe22 : TailSafe w tA s18 s22 := tailSafe_step_out hsafe21 (by unfold offA; omega) hk22
  have hoff_eq : s22.elts offA = some (CommRingOps.mul (ringPow c.gamma (13 + 4 * p.nch))
      (CommRingOps.mul (eqTab X.w 31) (eqTab X.p 7))) := by
    rw [hoff3]; apply congrArg some
    have hget : ∀ m (hm : m < 6), X.p.getD m zero = X.p[m]'(by omega) := fun m hm => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [← off_place7_eq X.p hpX,
        show CommRingOps.mul (ringPow c.gamma (12 + 4 * p.nch)) c.gamma = ringPow c.gamma (13 + 4 * p.nch) by
          rw [show 13 + 4 * p.nch = (12 + 4 * p.nch) + 1 by omega, ringPow_add' c.gamma (12 + 4 * p.nch) 1]
          exact congrArg (CommRingOps.mul _) (mul_one c.gamma).symm]
    simp only [Dsig.LastProof.prodTo, hget 0 (by decide), hget 1 (by decide), hget 2 (by decide),
               hget 3 (by decide), hget 4 (by decide), hget 5 (by decide)]
    field_alg
  rw [wpG_bind]
  refine wpG_mono (mulAddTo w offA atRowA) (fun _ b23 ⟨t23, hs23, hn23, hm23, hk23, hi23⟩ => ?_) b22
    (step_mulAddTo_weight E I w offA atRowA hoff_eq (keepSafe hsafe22).2.2.2.2.2.2.2)
  let s23 := afterSteps E I s22 (primitiveSteps t23)
  have hsafe23 : TailSafe w tA s18 s23 := tailSafe_step_w hsafe22 hk23
  have haft23 : s23.elts afterA = some (ringPow c.gamma (12 + 4 * p.nch)) :=
    (hk23.1 _ (by unfold afterA; omega)).trans ((hk22.1 _ (by unfold offA afterA; omega)).trans
      ((hk21.1 _ (by unfold offA afterA; omega)).trans ((hk20.1 _ (by unfold offA afterA; omega)).trans
        ((hk19.1 _ (by unfold afterA; omega)).trans haft18))))
  have hrp : eqPoints c.r X.r = Weigh.rowPart X c.r := by
    have hrl : c.r.length = p.k := by simp [c, Front.coins, coinsRows]
    unfold Weigh.rowPart
    rw [← mle_eqTab c.r X.r (by rw [hrl, hrX]), mle_eqTab_comm c.r X.r (by rw [hrl, hrX])]
  have hk_out : KeptOut w (closeN p B) s18 s23 := by
    have m19 : KeptOut w (closeN p B) s18 s19 := keptOut_mono (by omega) (by omega) hk19
    have m20 : KeptOut w (closeN p B) s19 s20 := keptOut_mono (by unfold offA; omega) (by unfold offA; omega) hk20
    have m21 : KeptOut w (closeN p B) s20 s21 := keptOut_mono (by unfold offA; omega) (by unfold offA; omega) hk21
    have m22 : KeptOut w (closeN p B) s21 s22 := keptOut_mono (by unfold offA; omega) (by unfold offA; omega) hk22
    have m23 : KeptOut w (closeN p B) s22 s23 := keptOut_mono (Nat.le_refl _) (by omega) hk23
    exact keptOut_trans m19 (keptOut_trans m20 (keptOut_trans m21 (keptOut_trans m22 m23)))
  have hev : afterSteps E I s18 (primitiveSteps (t19 ++ t20 ++ t21 ++ t22 ++ t23)) = s23 := by
    simp only [primitiveSteps_append, afterSteps_append]; rfl
  refine hcont b23 ⟨t19 ++ t20 ++ t21 ++ t22 ++ t23,
    by simp only [hs23, hs22, hs21, hs20, hs19, List.append_assoc],
    by rw [hn23, hn22, hn21, hn20, hn19, hcn]; omega,
    by rw [hm23, hm22, hm21, hm20, hm19],
    by rw [hev]; exact hsafe23,
    by rw [hev]; exact haft23,
    by rw [hev]; exact hk_out,
    by simp only [primitiveSteps_append, inputs_append', afterSteps_append]
       rw [hi19, hi20, hi21, hi22, hi23]
       simp only [List.nil_append, List.append_nil]
       exact congrArg (fun x => [(Kind.product, x)]) (by rw [hrp, mul_assoc])⟩

set_option maxHeartbeats 800000 in
/-- Steps 10–13 of `weightBodyG`: Products 4 (`hot`), 5 (`ofPublic`), 6 (`off`), and 7 (`hashWeightsG`). -/
theorem step_weightBody_tail (E : Env) (I : Bytes) (p : Plan) (o : Opened) (name : List UInt64)
    (B gA w blkA alongA tA valA atRowA : Nat) {b : Build} {s : VSt} {X : Weigh.Pt Ext}
    (hk5 : 5 ≤ p.k) (hk6 : p.cols.isSome = true → 6 ≤ p.k)
    (hnch1 : 1 ≤ p.nch) (hnch12 : p.nch ≤ 12) (hnch_fit : ∀ i, i < p.nch → 2 * i < p.k + 5)
    (hwX : X.w.length = 5) (hpX : X.p.length = 6) (hrX : X.r.length = p.k)
    (hord : 24 ≤ o.spare.1 ∧ o.x + 24 * p.n ≤ o.spare.1 ∧ o.spare.1 + 24 * o.spare.2 ≤ B ∧
      pubAt p + 24 ≤ o.x ∧ gA = B + 48 * p.n ∧ w = gA + 24 * 13 ∧
      blkA = w + 168 ∧ alongA = w + 24 * 39 ∧ tA = w + 24 * 40 ∧ valA = w + 24 * 41 ∧
      atRowA = w + 24 * 54 ∧ b.next = w + 24 * 93)
    (hfv : FrontValues p name I s)
    (hx : ∀ i, ∀ h : i < p.n, s.elts (o.x + 24 * i) = some (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega)))
    (hxb : ∀ i, ∀ h : i < p.n,
      s.elts (B + 48 * i) = some (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))) ∧
      s.elts (B + 48 * i + 24) = some (CommRingOps.sub (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))
        (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega)))))
    (hgam12 : s.elts (gA + 24 * 12) = some (ringPow (Front.coins p name I).gamma 12))
    (hblk : ∀ j, j < 32 → s.elts (blkA + 24 * j) = some (eqTab X.w j))
    (hal : s.elts alongA = some (Weigh.along (Front.coins p name I).beta X.p))
    (hval : s.elts valA = some (Dsig.LastProof.comb3 (Front.coins p name I).beta (fun e => eqTab X.w e)))
    (hatR : s.elts atRowA = some (eqPoints (Front.coins p name I).r X.r))
    (hnoPart : ∀ bx : Build, bx.next = closeN p B → bx.marks = b.marks →
      let afterA := w + 24 * (118 + 4 * p.nch)
      let g : Gen Unit := withRoomsAt o.spare.1 o.spare.2 do
        let reads ← hashWeightsG p cellsN (cellsN + 24) (pubAt p) o.x B blkA (hashN p) (hashN p + 24 * p.n)
        mulTo afterA afterA (pubAt p)
        mulTo afterA afterA (pubAt p)
        mulAddTo w reads afterA
      ((g.run { bx with steps := #[] }).2.steps.toList).all (fun st => !st.isPart) = true) :
    let c := Front.coins p name I
    let S := splitOf p name I
    let n := p.n; let k := p.k; let nch := p.nch; let cc := k + 5
    let oneA := cellsN; let naught := cellsN + 24; let xi := rowN p
    let zh := hashN p; let kappa := hashN p + 24 * n
    let a := readN p + 24; let r' := wireN p + 24; let gamma := pubAt p
    let x := o.x; let xr := x + 24 * 11
    let co (i : Nat) : Nat := B + 48 * i
    let gam (i : Nat) : Nat := gA + 24 * i
    let block (bk : Nat) : Nat := blkA + 24 * bk
    wpG (do
          let sixteen ← eqTableNew (x + 24 * 7) 4
          let pairs ← room nch
          let gc ← room 1
          copyTo gc oneA
          for i in [0:nch] do
            let at_ := pairs + 24 * i
            let e ← eqOf oneA (a + 48 * i) (x + 24 * 5) (if 2 * i + 1 < cc then 2 else 1)
            if 2 * i + 1 ≥ cc then mulTo e e (co 6)
            mulTo at_ e gc
            mulTo gc gc gamma
          let hot ← room 1
          copyTo hot naught
          for slot in [3, 2, 1, 0] do
            if slot < 3 then mulTo hot hot gc
            for bk in [0:3] do
              let cs := (List.range nch).filter fun i => (12 * slot + i) / 16 = bk
              if !cs.isEmpty then
                copyTo tA naught
                for i in cs do mulAddTo tA (pairs + 24 * i) (sixteen + 24 * ((12 * slot + i) % 16))
                mulAddTo hot tA (block (28 + bk))
          mulTo hot hot (gam 12)
          mulAddTo w hot (← eqOf oneA r' xr k)
          let ofPublic ← fMulNew valA alongA
          mulTo ofPublic ofPublic (← eqOf oneA xi xr 4)
          mulTo ofPublic ofPublic (xr + 24 * 4)
          for i in [16:n] do mulTo ofPublic ofPublic (co i)
          let after ← fMulNew gc gc
          let twice ← room 1
          copyTo twice after
          mulTo after after twice
          mulTo after after (gam 12)
          mulAddTo w ofPublic after
          let off ← fMulNew after gamma
          for i in [5:8] do mulTo off off (x + 24 * i)
          for i in [8:11] do mulTo off off (co i)
          mulTo off off (block 31)
          mulAddTo w off atRowA
          inFunction <| withRoomsAt o.spare.1 o.spare.2 do
            let reads ← hashWeightsG p oneA naught gamma x B blkA zh kappa
            mulTo after after gamma
            mulTo after after gamma
            mulAddTo w reads after)
      (fun _ b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = closeN p B ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          (∀ i, ∀ h : i < p.n,
            s'.elts (B + 48 * i) = some (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))) ∧
            s'.elts (B + 48 * i + 24) = some (CommRingOps.sub (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))
              (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))))) ∧
          KeptBody o.spare.1 (o.spare.1 + 24 * o.spare.2) B (closeN p B + 24 * hashWeightRooms p) s s' ∧
          inputs E I w (primitiveSteps tail) s =
            let al := Weigh.along c.beta X.p
            let rp := Weigh.rowPart X c.r
            let val := Dsig.LastProof.comb3 c.beta (fun e => eqTab X.w e)
            [(.product, CommRingOps.mul (ringPow c.gamma 12) (Dsig.LastProof.combine c.gamma
              ((List.range (4 * p.nch)).map fun i =>
                CommRingOps.mul (CommRingOps.mul (CommRingOps.mul (Weigh.pairOf c.s (X.p.take 2) (i % p.nch))
                  (eqTab (X.p.drop 2) ((12 * (i / p.nch) + i % p.nch) % 16)))
                  (eqTab X.w (28 + (12 * (i / p.nch) + i % p.nch) / 16))) (Weigh.rowPart X c.r2)))),
             (.product, CommRingOps.mul (ringPow c.gamma (12 + 4 * p.nch))
              (CommRingOps.mul (CommRingOps.mul val al)
                (CommRingOps.mul (mle (eqTab c.xi) (X.r.take 4)) (eqTab (X.r.drop 4) 1)))),
             (.product, CommRingOps.mul (ringPow c.gamma (13 + 4 * p.nch))
              (CommRingOps.mul (CommRingOps.mul (eqTab X.w 31) (eqTab X.p 7)) rp)),
             (.product, CommRingOps.mul (ringPow c.gamma (14 + 4 * p.nch))
              (hashExpected p c.gamma X S.zc S.zw S.zp S.ki S.ku S.ke))]) b := by
  have hg : TailGeom p o B gA w blkA alongA tA valA atRowA :=
    ⟨hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1, hord.2.2.2.2.1, hord.2.2.2.2.2.1,
     hord.2.2.2.2.2.2.1, hord.2.2.2.2.2.2.2.1, hord.2.2.2.2.2.2.2.2.1,
     hord.2.2.2.2.2.2.2.2.2.1, hord.2.2.2.2.2.2.2.2.2.2.1⟩
  refine step_prod4_cps E I p o name B gA w blkA alongA tA valA atRowA
    hnch1 hnch12 hnch_fit hwX hpX hrX hg hord.2.2.2.2.2.2.2.2.2.2.2
    hfv hx hxb hgam12 hblk hal hval hatR _ _ (fun b8 ⟨tsA, hsA, hnA, hmA, hsafeA, hgcA, hkA, hiA⟩ => ?_)
  let sA := afterSteps E I s (primitiveSteps tsA)
  have hkeepA := tailKeepSafe hwX hpX hrX hg hfv hx hxb hgam12 hblk hal hval hatR hsafeA
  refine step_prod5_cps E I p o name B gA w blkA alongA tA valA atRowA
    hk5 hwX hpX hrX hg hnA
    hkeepA.1 hkeepA.2.1 hkeepA.2.2.1 hkeepA.2.2.2.1 hkeepA.2.2.2.2.1
    hkeepA.2.2.2.2.2.1 hkeepA.2.2.2.2.2.2.1 hkeepA.2.2.2.2.2.2.2 hgcA _ _
    (fun b18 ⟨tsB, hsB, hnB, hmB, hsafeB, haftB, hkB, hiB⟩ => ?_)
  let sB := afterSteps E I sA (primitiveSteps tsB)
  have hkeepB := tailKeepSafe hwX hpX hrX hg hfv hx hxb hgam12 hblk hal hval hatR (tailSafe_trans hsafeA hsafeB)
  refine step_prod6_cps E I p o name B gA w blkA alongA tA valA atRowA
    hwX hpX hrX hg hnB
    hkeepB.1 hkeepB.2.1 hkeepB.2.2.1 hkeepB.2.2.2.1 hkeepB.2.2.2.2.1
    hkeepB.2.2.2.2.2.1 hkeepB.2.2.2.2.2.2.1 hkeepB.2.2.2.2.2.2.2 haftB _ _
    (fun b23 ⟨tsC, hsC, hnC, hmC, hsafeC, haftC, hkC, hiC⟩ => ?_)
  let sC := afterSteps E I sB (primitiveSteps tsC)
  have hkeepC := tailKeepSafe hwX hpX hrX hg hfv hx hxb hgam12 hblk hal hval hatR
    (tailSafe_trans (tailSafe_trans hsafeA hsafeB) hsafeC)
  have hm23 : b23.marks = b.marks := hmC.trans (hmB.trans hmA)
  have hkb_0_23 : KeptBody o.spare.1 (o.spare.1 + 24 * o.spare.2) B (closeN p B + 24 * hashWeightRooms p) s sC :=
    keptBody_of_b (by omega) (by omega) (keptOut_trans hkA (keptOut_trans hkB hkC))
  refine wpG_mono _ (fun _ b24 ⟨tsD, hsD, hnD, hmD, hxbD, hkbD, hiD⟩ => ?_) b23
    (step_product7 E I p o name B w blkA (w + 24 * (118 + 4 * p.nch)) hk5 hk6 hwX hpX hrX
      ⟨hord.1, hord.2.1, hord.2.2.1, by omega, hord.2.2.2.2.2.2.1, rfl, hnC, hord.2.2.2.1⟩
      hkeepC.1 hkeepC.2.1 hkeepC.2.2.1 hkeepC.2.2.2.2.1 haftC (hnoPart b23 hnC hm23))
  have hev : afterSteps E I s (primitiveSteps (tsA ++ tsB ++ tsC ++ tsD)) = afterSteps E I sC (primitiveSteps tsD) := by
    simp only [primitiveSteps_append, afterSteps_append]; rfl
  refine ⟨tsA ++ tsB ++ tsC ++ tsD,
    by simp only [hsD, hsC, hsB, hsA, List.append_assoc],
    hnD, hmD.trans hm23, ?_, ?_, ?_⟩
  · rw [hev]; exact hxbD
  · rw [hev]; exact keptBody_trans hkb_0_23 hkbD
  · simp only [primitiveSteps_append, inputs_append', afterSteps_append]
    rw [hiA, hiB, hiC, hiD]
    rfl

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.step_weightBody_tail
