-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedWeightBodyStep

/-!
# Complete `wpG` specification of `weightBodyG` (`Wired.lean:529-640`)

Combines steps 1–9 (Products 1–3, split into five small CPS stages) with steps
10–13 (`step_weightBody_tail` in `RecordedWeightBodyTail`), establishing that
`weightBodyG` emits
`[(.seed, 1)] ++ zipWith coordinate X.all c.zeta ++ groups c.gamma [1, 7, 3, 4 * p.nch, 1, 1] ((Weigh.closedH ...).drop 1) c.gamma`,
preserves `xb` (`[B, B + 48 * p.n)`), leaves memory outside
`[o.spare.1, o.spare.1 + 24 * o.spare.2) ∪ [B, closeN p B + 24 * hashWeightRooms p)` untouched,
and ends at `b'.next = closeN p B`.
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

theorem bodyKeepPre {I : Bytes} {p : Plan} {o : Opened} {name : List UInt64} {B hi : Nat}
    {s s' : VSt} {X : Weigh.Pt Ext}
    (hwX : X.w.length = 5) (hpX : X.p.length = 6) (hrX : X.r.length = p.k)
    (hx_lo : pubAt p + 24 ≤ o.x)
    (hspare : o.x + 24 * p.n ≤ o.spare.1 ∧ o.spare.1 + 24 * o.spare.2 ≤ B)
    (hfv : FrontValues p name I s)
    (hx : ∀ i, ∀ h : i < p.n, s.elts (o.x + 24 * i) = some (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega)))
    (hk : KeptOut B hi s s') :
    FrontValues p name I s' ∧
    (∀ i, ∀ h : i < p.n, s'.elts (o.x + 24 * i) = some (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))) := by
  have hn_eq : p.n = 11 + p.k := rfl
  have hC : cellsN = heap + 128 := rfl
  have hR : rowN p = cellsN + 24 * (2 * (11 + p.k) + 14) := rfl
  have hP : rowsPowers p (rowN p) = rowN p + 96 + 24 * p.k := rfl
  have hRp : rowsR p (rowN p) = rowN p + 96 + 24 * p.k + 1632 := rfl
  have hH : hashN p = rowN p + 24 * (2 * p.k + 89) := rfl
  have hD : readN p = hashN p + 24 * (11 + p.k + 14) := rfl
  have hW : wireN p = readN p + 24 * (p.k + 9) := rfl
  have hU : pubAt p = wireN p + 24 * (p.k + 9) := rfl
  have hk_le : ∀ z, z + 24 ≤ B → s'.elts z = s.elts z := fun z hz => hk.1 z (.inl hz)
  refine ⟨⟨(hk_le _ (by omega)).trans hfv.one, (hk_le _ (by omega)).trans hfv.naught,
    (hk_le _ (by omega)).trans hfv.zeta, (hk_le _ (by omega)).trans hfv.beta,
    fun i hi => (hk_le _ (by omega)).trans (hfv.z i hi),
    fun i hi => (hk_le _ (by omega)).trans (hfv.xi i hi),
    fun i hi => (hk_le _ (by omega)).trans (hfv.powers i hi),
    (hk_le _ (by omega)).trans hfv.b64, (hk_le _ (by omega)).trans hfv.b128, (hk_le _ (by omega)).trans hfv.b256,
    fun i hi => (hk_le _ (by omega)).trans (hfv.r i hi),
    fun i hi => (hk_le _ (by omega)).trans (hfv.zh i hi),
    fun hcol i hi => (hk_le _ (by omega)).trans (hfv.kappa hcol i hi),
    fun i hi => (hk_le _ (by omega)).trans (hfv.a i hi),
    fun i hi => (hk_le _ (by omega)).trans (hfv.r2 i hi),
    (hk_le _ (by omega)).trans hfv.gamma⟩,
    fun i hi => (hk_le _ (by omega)).trans (hx i hi)⟩

theorem body_xw_at {p : Plan} {X : Weigh.Pt Ext}
    (hwX : X.w.length = 5) (hpX : X.p.length = 6) (hrX : X.r.length = p.k)
    (i : Nat) (h : i < 5) :
    X.all[i]'(by simp [Weigh.Pt.all, hwX, hpX, hrX]; omega) = X.w[i]'(by omega) := by
  simp only [Weigh.Pt.all, List.getElem_append_left (by omega : i < X.w.length)]

theorem body_xp_at {p : Plan} {X : Weigh.Pt Ext}
    (hwX : X.w.length = 5) (hpX : X.p.length = 6) (hrX : X.r.length = p.k)
    (i : Nat) (h : i < 6) :
    X.all[5 + i]'(by simp [Weigh.Pt.all, hwX, hpX, hrX]; omega) = X.p[i]'(by omega) := by
  simp only [Weigh.Pt.all]
  rw [List.getElem_append_right (by omega : X.w.length ≤ 5 + i),
      List.getElem_append_left (by simp [hwX, hpX]; omega)]
  have heq : 5 + i - X.w.length = i := by omega
  simp only [heq]

theorem body_xr_at {p : Plan} {X : Weigh.Pt Ext}
    (hwX : X.w.length = 5) (hpX : X.p.length = 6) (hrX : X.r.length = p.k)
    (i : Nat) (h : i < p.k) :
    X.all[11 + i]'(by simp [Weigh.Pt.all, hwX, hpX, hrX]; omega) = X.r[i]'(by omega) := by
  simp only [Weigh.Pt.all]
  rw [List.getElem_append_right (by omega : X.w.length ≤ 11 + i),
      List.getElem_append_right (by simp [hwX, hpX]; omega)]
  have heq : 11 + i - X.w.length - X.p.length = i := by omega
  simp only [heq]

set_option maxHeartbeats 800000 in
/-- Stages 1–6 (`xb`, `g`, `weight`, Product 1, `blocks`, `along`/`t`): 8 generator steps in CPS form. -/
theorem step_body_pre_cps (E : Env) (I : Bytes) (p : Plan) (o : Opened) (name : List UInt64)
    {b : Build} {s : VSt} {X : Weigh.Pt Ext}
    (hwX : X.w.length = 5) (hpX : X.p.length = 6) (hrX : X.r.length = p.k)
    (hx_lo : pubAt p + 24 ≤ o.x)
    (hspare : o.x + 24 * p.n ≤ o.spare.1 ∧ o.spare.1 + 24 * o.spare.2 ≤ b.next)
    (_hsp24 : 24 ≤ o.spare.1)
    (hfv : FrontValues p name I s)
    (hx : ∀ i, ∀ h : i < p.n, s.elts (o.x + 24 * i) = some (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega)))
    (rest : Nat → Nat → Nat → Nat → Nat → Nat → Gen Unit) (P : Unit → Build → Prop)
    (hcont : ∀ b8,
      let B := b.next
      let gA := B + 48 * p.n
      let w := gA + 24 * 13
      let blkA := w + 168
      let alongA := w + 24 * 39
      let tA := w + 24 * 40
      let c := Front.coins p name I
      (∃ tail, b8.steps.toList = b.steps.toList ++ tail ∧
        b8.next = w + 24 * 41 ∧ b8.marks = b.marks ∧
        let s8 := afterSteps E I s (primitiveSteps tail)
        KeptOut B (w + 24 * 41) s s8 ∧
        (∀ i, ∀ h : i < p.n,
          s8.elts (B + 48 * i) = some (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))) ∧
          s8.elts (B + 48 * i + 24) = some (CommRingOps.sub (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))
            (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))))) ∧
        (∀ j, j < 13 → s8.elts (gA + 24 * j) = some (ringPow c.gamma j)) ∧
        (∀ j, j < 32 → s8.elts (blkA + 24 * j) = some (eqTab X.w j)) ∧
        s8.elts alongA = some (Weigh.along c.beta X.p) ∧
        inputs E I w (primitiveSteps tail) s =
          [(.seed, one)] ++ List.zipWith (fun a y => (.factor, eqBit a y)) X.all c.zeta ++
          [(.product, CommRingOps.mul c.gamma (mle (eqTab X.all) c.z))]) →
      wpG (rest B gA w blkA alongA tA) P b8) :
    let n := p.n
    let oneA := cellsN; let zeta := cellsN + 48; let z := cellsN + 120 + 24 * n
    let power (e : Nat) : Nat := rowsPowers p (rowN p) + 24 * e
    let gamma := pubAt p
    let x := o.x
    wpG (do
          let xb ← pairsG oneA x n
          let co (i : Nat) : Nat := xb + 48 * i
          let g ← room 13
          copyTo g oneA
          for i in [1:13] do mulTo (g + 24 * i) (g + 24 * (i - 1)) gamma
          let weight ← eqPowersExt oneA zeta xb n
          mulAddTo weight gamma (← eqOf oneA z x n)
          let blocks ← eqTableNew x 5
          let along ← room 1
          copyTo along oneA
          let t ← room 1
          for j in [0:6] do
            mulTo t (x + 24 * (5 + j)) (power (2 ^ j))
            addTo t t (co (5 + j))
            mulTo along along t
          rest xb g weight blocks along t) P b := by
  let B := b.next
  let gA := B + 48 * p.n
  let w := gA + 24 * 13
  let c := Front.coins p name I
  have hn_eq : p.n = 11 + p.k := rfl
  have hXall_len : X.all.length = p.n := by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX]; omega
  have hC : cellsN = heap + 128 := rfl
  have hR : rowN p = cellsN + 24 * (2 * (11 + p.k) + 14) := rfl
  have hP : rowsPowers p (rowN p) = rowN p + 96 + 24 * p.k := rfl
  have hH : hashN p = rowN p + 24 * (2 * p.k + 89) := rfl
  have hD : readN p = hashN p + 24 * (11 + p.k + 14) := rfl
  have hW : wireN p = readN p + 24 * (p.k + 9) := rfl
  have hU : pubAt p = wireN p + 24 * (p.k + 9) := rfl
  have hB24 : 24 ≤ B := by omega
  have hw24 : 24 ≤ w := by omega
  have keepPre := fun {hi : Nat} {s' : VSt} (hk : KeptOut B hi s s') => bodyKeepPre hwX hpX hrX hx_lo hspare hfv hx hk
  rw [wpG_bind]
  refine wpG_mono (pairsG cellsN o.x p.n)
    (fun xb b1 ⟨t1, hs1, hxb_eq, hn1, hm1, hxb1, hk1, hi1⟩ => ?_) b
    (step_pairsG E I w cellsN o.x p.n (xs := X.all) (by omega) ⟨hfv.one, by omega⟩ hXall_len
      (fun i hi => ⟨hx i hi, by omega⟩))
  subst hxb_eq
  let s1 := afterSteps E I s (primitiveSteps t1)
  have hfv1 := (keepPre hk1).1
  have hgam_assoc : ∀ {α : Type} (m1 m2 : Gen Unit) (m3 : Gen α) (Q : α → Build → Prop) (bx : Build),
      wpG (do m1; m2; m3) Q bx ↔ wpG ((do m1; m2) >>= fun _ => m3) Q bx := fun _ _ _ _ _ => by simp [wpG_bind]
  rw [wpG_bind, wpG_room, hgam_assoc, wpG_bind]
  dsimp only; rw [hn1]
  refine wpG_mono (do copyTo gA cellsN; for i in [1:13] do mulTo (gA + 24 * i) (gA + 24 * (i - 1)) (pubAt p))
    (fun _ b2 ⟨t2, hs2, hn2, hm2, hgam2, hk2, hi2⟩ => ?_) _
    (step_gammaPowers E I w gA cellsN (pubAt p) 13 (by decide) (by unfold gA w; omega)
      hfv1.one hfv1.gamma (by unfold gA; omega))
  let s2 := afterSteps E I s1 (primitiveSteps t2)
  have hk_0_2 : KeptOut B w s s2 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by unfold w gA; omega) hk1)
      (keptOut_mono (by unfold gA; omega) (by unfold gA w; omega) hk2)
  have hfv2 := (keepPre hk_0_2).1
  have hxb2 : ∀ i (h : i < p.n),
      s2.elts (B + 48 * i) = some (CommRingOps.sub one (X.all[i]'(by omega))) ∧
      s2.elts (B + 48 * i + 24) = some (CommRingOps.sub (X.all[i]'(by omega)) (CommRingOps.sub one (X.all[i]'(by omega)))) :=
    fun i hi => ⟨(hk2.1 _ (by unfold gA; omega)).trans (hxb1 i hi).1, (hk2.1 _ (by unfold gA; omega)).trans (hxb1 i hi).2⟩
  have hn2' : b2.next = w := by rw [hn2]
  rw [wpG_bind]
  refine wpG_mono (eqPowersExt cellsN (cellsN + 48) B p.n)
    (fun wA b3 ⟨t3, hs3, hwA, hn3, hm3, hk3, hi3⟩ => ?_) b2
    (step_eqPowersExt_weight E I w cellsN (cellsN + 48) B p.n hn2' hw24 hfv2.one hfv2.zeta
      (by omega) (by omega) hXall_len hxb2 (fun i hi => by unfold w gA; omega))
  subst hwA
  let s3 := afterSteps E I s2 (primitiveSteps t3)
  have hk_2_3 : KeptOut w (w + 96) s2 s3 := hk3
  have hk_0_3 : KeptOut B (w + 96) s s3 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk_0_2) (keptOut_mono (by unfold w gA; omega) (Nat.le_refl _) hk3)
  have hpre3 := keepPre hk_0_3
  rw [wpG_bind]
  have hz_len : c.z.length = p.n := by simp [c, Front.coins, coinsZ]
  refine wpG_mono (eqOf cellsN (cellsN + 120 + 24 * p.n) o.x p.n)
    (fun eqZ b4 ⟨t4, hs4, heqZ, hn4, hm4, heqZ_val, hk4, hi4⟩ => ?_) b3
    (step_eqOf E I w cellsN (cellsN + 120 + 24 * p.n) o.x p.n (as := c.z) (cs := X.all)
      (by rw [hn3]; omega) hpre3.1.one (by rw [hn3]; omega) hz_len hXall_len
      (fun j hj => by have := hpre3.1.z j hj; simpa [c, Front.coins, coinsZ] using this)
      (fun j hj => hpre3.2 j hj) (fun j hj => by rw [hn3]; omega) (fun j hj => by rw [hn3]; omega))
  rw [hn3] at heqZ hn4 hk4; subst heqZ
  let s4 := afterSteps E I s3 (primitiveSteps t4)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo w (pubAt p) (w + 96))
    (fun _ b5 ⟨t5, hs5, hn5, hm5, hk5', hi5⟩ => ?_) b4
    (step_mulAddTo_weight E I w (pubAt p) (w + 96) ((hk4.1 _ (by omega)).trans hpre3.1.gamma) heqZ_val)
  let s5 := afterSteps E I s4 (primitiveSteps t5)
  have hp1_eq : CommRingOps.mul c.gamma (eqPoints c.z X.all) = CommRingOps.mul c.gamma (mle (eqTab X.all) c.z) := by
    apply congrArg (CommRingOps.mul c.gamma)
    rw [← mle_eqTab c.z X.all (by rw [hz_len, hXall_len]), mle_eqTab_comm c.z X.all (by rw [hz_len, hXall_len])]
  have hk_2_5 : KeptOut w (w + 168) s2 s5 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk_2_3)
      (keptOut_trans (keptOut_mono (by omega) (Nat.le_refl _) hk4) (keptOut_mono (Nat.le_refl _) (by omega) hk5'))
  have hpre5 := keepPre (keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk_0_2) (keptOut_mono (by unfold w gA; omega) (Nat.le_refl _) hk_2_5))
  have hn5' : b5.next = w + 168 := by rw [hn5, hn4]
  rw [wpG_bind]
  refine wpG_mono (eqTableNew o.x 5) (fun blkA b6 ⟨t6, hs6, hblkA, hn6, hm6, hblk6, hk6', hi6⟩ => ?_) b5
    (step_eqTableNew E I w o.x 5 (s := s5) (by rw [hn5']; omega) hwX (fun j hj => by rw [← body_xw_at hwX hpX hrX j hj]; exact hpre5.2 j (by omega)))
  rw [hn5'] at hblkA hn6 hk6'; subst hblkA
  let blkA := w + 168
  let s6 := afterSteps E I s5 (primitiveSteps t6)
  have hk_2_6 : KeptOut w (w + 24 * 39) s2 s6 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk_2_5) (keptOut_mono (by omega) (by omega) hk6')
  have hpre6 := keepPre (keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk_0_2) (keptOut_mono (by unfold w gA; omega) (Nat.le_refl _) hk_2_6))
  have hn6' : b6.next = w + 24 * 39 := by have := hn6; omega
  rw [wpG_bind, wpG_room, wpG_bind]
  rw [hn6']
  let alongA := w + 24 * 39
  let tA := w + 24 * 40
  refine wpG_mono (copyTo alongA cellsN) (fun _ b7 ⟨t7, hs7, hn7, hm7, hal0, hk7, hi7⟩ => ?_) _
    (step_copyTo E I w alongA cellsN (by unfold alongA; omega) hpre6.1.one)
  let s7 := afterSteps E I s6 (primitiveSteps t7)
  have hn7' : b7.next = w + 24 * 40 := by have := hn7; dsimp only at this; omega
  rw [wpG_bind, wpG_room, wpG_bind]
  rw [hn7']
  have hk_2_7 : KeptOut w (w + 24 * 40) s2 s7 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk_2_6) (keptOut_mono (by unfold alongA; omega) (by unfold alongA; omega) hk7)
  have hpre7 := keepPre (keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk_0_2) (keptOut_mono (by unfold w gA; omega) (Nat.le_refl _) hk_2_7))
  refine wpG_mono _ (fun _ b8 ⟨t8, hs8, hn8, hm8, hal_val, hk8, hi8⟩ => ?_) _
    (step_along E I w alongA tA o.x (rowsPowers p (rowN p)) B hpX hal0 (by unfold alongA; omega) (by unfold tA alongA; omega)
      (fun j hj => ⟨by rw [← body_xp_at hwX hpX hrX j hj]; exact hpre7.2 (5 + j) (by omega), by unfold alongA; omega⟩)
      (fun j hj => ⟨hpre7.1.powers (2 ^ j) (by
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        by
          have hpow : 2 ^ j < 64 := by
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          unfold alongA w gA
          omega⟩)
      (fun j hj => ⟨by rw [← body_xp_at hwX hpX hrX j hj]; exact (hk_2_7.1 _ (by unfold w gA; omega)).trans (hxb2 (5 + j) (by omega)).1,
        by unfold alongA w gA; omega⟩))
  let s8 := afterSteps E I s7 (primitiveSteps t8)
  have hk_6_8 : KeptOut alongA (w + 24 * 41) s6 s8 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by unfold alongA; omega) hk7) (keptOut_mono (Nat.le_refl _) (by unfold alongA; omega) hk8)
  have hk_2_8 : KeptOut w (w + 24 * 41) s2 s8 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk_2_6) (keptOut_mono (by unfold alongA; omega) (Nat.le_refl _) hk_6_8)
  have hk_0_8 : KeptOut B (w + 24 * 41) s s8 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk_0_2) (keptOut_mono (by unfold w gA; omega) (Nat.le_refl _) hk_2_8)
  have hev : afterSteps E I s (primitiveSteps (t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8)) = s8 := by
    simp only [primitiveSteps_append, afterSteps_append]; rfl
  refine hcont b8 ⟨t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8,
    by simp only [hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1, List.append_assoc],
    by rw [hn8],
    by rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1],
    by rw [hev]; exact hk_0_8,
    fun i hi => by rw [hev]; exact ⟨(hk_2_8.1 _ (by unfold w gA; omega)).trans (hxb2 i hi).1,
                                    (hk_2_8.1 _ (by unfold w gA; omega)).trans (hxb2 i hi).2⟩,
    fun j hj => by rw [hev]; exact (hk_2_8.1 _ (by unfold w gA; omega)).trans (hgam2 j hj),
    fun j hj => by rw [hev]; exact (hk_6_8.1 _ (by unfold alongA w gA; omega)).trans (hblk6 j hj),
    by rw [hev]; exact hal_val,
    by simp only [primitiveSteps_append, inputs_append', afterSteps_append]
       rw [hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8]
       simp only [List.nil_append, List.append_nil, List.cons_append]
       apply congrArg (List.cons _)
       apply congrArg (List.zipWith (fun a y => (Kind.factor, eqBit a y)) X.all c.zeta ++ ·)
       exact congrArg (fun x => [(Kind.product, x)]) hp1_eq⟩

theorem wpG_for_drop_pure {m : Gen PUnit} {Q : Unit → Build → Prop} {b : Build}
    (h : wpG (do m; pure ()) Q b) : wpG m Q b := by
  rw [wpG_bind] at h
  simpa only [wpG_pure] using h

set_option maxHeartbeats 800000 in
/-- Stage 7 (`value`, `quotient`, `five`, `250`, `fourth`, `carries`): 7 generator steps in CPS form. -/
theorem step_body_carries_cps (E : Env) (I : Bytes) (p : Plan) (o : Opened) (name : List UInt64)
    (B gA w blkA : Nat) {b8 : Build} {s8 : VSt} {X : Weigh.Pt Ext}
    (hx_lo : pubAt p + 24 ≤ o.x)
    (hspare : o.x + 24 * p.n ≤ o.spare.1 ∧ o.spare.1 + 24 * o.spare.2 ≤ B)
    (_hsp24 : 24 ≤ o.spare.1)
    (hgA : gA = B + 48 * p.n) (hw : w = gA + 24 * 13) (hblkA : blkA = w + 168)
    (hbn : b8.next = w + 24 * 41)
    (hfv8 : FrontValues p name I s8)
    (hblk8 : ∀ j, j < 32 → s8.elts (blkA + 24 * j) = some (eqTab X.w j))
    (rest : Nat → Nat → Nat → Gen Unit) (P : Unit → Build → Prop)
    (hcont : ∀ b15,
      let valA := w + 24 * 41
      let quotA := w + 24 * 42
      let carA := w + 24 * 46
      let c := Front.coins p name I
      (∃ tail, b15.steps.toList = b8.steps.toList ++ tail ∧
        b15.next = w + 24 * 51 ∧ b15.marks = b8.marks ∧
        let s15 := afterSteps E I s8 (primitiveSteps tail)
        KeptOut (w + 24 * 41) (w + 24 * 51) s8 s15 ∧
        s15.elts valA = some (Dsig.LastProof.comb3 c.beta (fun e => eqTab X.w e)) ∧
        s15.elts quotA = some (Dsig.LastProof.comb3 c.beta (fun e => eqTab X.w (3 + e))) ∧
        s15.elts carA = some (Weigh.carriesW c.beta X.w) ∧
        inputs E I w (primitiveSteps tail) s8 = []) →
      wpG (rest valA quotA carA) P b15) :
    let naught := cellsN + 24
    let power (e : Nat) : Nat := rowsPowers p (rowN p) + 24 * e
    let b64 := rowsPowers p (rowN p) + 1536
    let b128 := rowsPowers p (rowN p) + 1560
    let b256 := rowsPowers p (rowN p) + 1584
    let block (bk : Nat) : Nat := blkA + 24 * bk
    wpG (do
          let value ← comb3New b128 b256 (block 0) (block 1) (block 2)
          let quotient ← comb3New b128 b256 (block 3) (block 4) (block 5)
          let five ← constant 5
          let fourth ← fMulNew (power 32) (← constant 250)
          let carries ← room 1
          copyTo carries naught
          let digit ← room 1
          for id in [2, 1, 0] do
            if id < 2 then mulTo carries carries b128
            let part ← room 1
            copyTo part naught
            for j in [2, 1, 0] do
              if j < 2 then mulTo part part five
              copyTo digit (block (6 + 6 * id + 2 * j))
              mulAddTo digit b64 (block (7 + 6 * id + 2 * j))
              addTo part part digit
            addTo part part part
            if id ≥ 1 then mulAddTo part fourth (block (23 + id))
            addTo carries carries part
          rest value quotient carries) P b8 := by
  have hn_eq : p.n = 11 + p.k := rfl
  have hC : cellsN = heap + 128 := rfl
  have hR : rowN p = cellsN + 24 * (2 * (11 + p.k) + 14) := rfl
  have hP : rowsPowers p (rowN p) = rowN p + 96 + 24 * p.k := rfl
  have hH : hashN p = rowN p + 24 * (2 * p.k + 89) := rfl
  have hD : readN p = hashN p + 24 * (11 + p.k + 14) := rfl
  have hW : wireN p = readN p + 24 * (p.k + 9) := rfl
  have hU : pubAt p = wireN p + 24 * (p.k + 9) := rfl
  rw [wpG_bind]
  refine wpG_mono (comb3New (rowsPowers p (rowN p) + 1560) (rowsPowers p (rowN p) + 1584) (blkA + 24 * 0) (blkA + 24 * 1) (blkA + 24 * 2))
    (fun valA b9 ⟨t9, hs9, hvalA, hn9, hm9, hval9, hk9, hi9⟩ => ?_) b8
    (step_comb3New E I w _ _ _ _ _ (by rw [hbn]; omega) hfv8.b128 hfv8.b256
      (hblk8 0 (by decide)) (hblk8 1 (by decide)) (hblk8 2 (by decide))
      (by rw [hbn]; omega) (by rw [hbn]; omega) (by rw [hbn]; omega) (by rw [hbn]; omega))
  rw [hbn] at hvalA hn9 hk9; subst hvalA
  let valA := w + 24 * 41
  let s9 := afterSteps E I s8 (primitiveSteps t9)
  have hn9' : b9.next = w + 24 * 42 := by omega
  rw [wpG_bind]
  refine wpG_mono (comb3New (rowsPowers p (rowN p) + 1560) (rowsPowers p (rowN p) + 1584) (blkA + 24 * 3) (blkA + 24 * 4) (blkA + 24 * 5))
    (fun quotA b10 ⟨t10, hs10, hquotA, hn10, hm10, hquot10, hk10, hi10⟩ => ?_) b9
    (step_comb3New E I w _ _ _ _ _ (by rw [hn9']; omega)
      ((hk9.1 _ (by omega)).trans hfv8.b128) ((hk9.1 _ (by omega)).trans hfv8.b256)
      ((hk9.1 _ (by omega)).trans (hblk8 3 (by decide)))
      ((hk9.1 _ (by omega)).trans (hblk8 4 (by decide)))
      ((hk9.1 _ (by omega)).trans (hblk8 5 (by decide)))
      (by rw [hn9']; omega) (by rw [hn9']; omega) (by rw [hn9']; omega) (by rw [hn9']; omega))
  rw [hn9'] at hquotA hn10 hk10; subst hquotA
  let quotA := w + 24 * 42
  let s10 := afterSteps E I s9 (primitiveSteps t10)
  have hn10' : b10.next = w + 24 * 43 := by omega
  rw [wpG_bind]
  refine wpG_mono (constant 5) (fun fiveA b11 ⟨t11, hs11, hfiveA, hn11, hm11, hfive11, hk11, hi11⟩ => ?_) b10
    (step_constant E I w 5 (s := s10) (by rw [hn10']; omega))
  rw [hn10'] at hfiveA hn11 hk11; subst hfiveA
  let fiveA := w + 24 * 43
  let s11 := afterSteps E I s10 (primitiveSteps t11)
  have hn11' : b11.next = w + 24 * 44 := by omega
  rw [wpG_bind]
  refine wpG_mono (constant 250) (fun c250 b12 ⟨t12, hs12, hc250, hn12, hm12, hc250_val, hk12, hi12⟩ => ?_) b11
    (step_constant E I w 250 (s := s11) (by rw [hn11']; omega))
  rw [hn11'] at hc250 hn12 hk12; subst hc250
  let s12 := afterSteps E I s11 (primitiveSteps t12)
  have hn12' : b12.next = w + 24 * 45 := by omega
  have hk_8_12 : KeptOut (w + 24 * 41) (w + 24 * 45) s8 s12 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk9)
      (keptOut_trans (keptOut_mono (by omega) (by omega) hk10)
        (keptOut_trans (keptOut_mono (by omega) (by omega) hk11) (keptOut_mono (by omega) (by omega) hk12)))
  rw [wpG_bind]
  refine wpG_mono (fMulNew (rowsPowers p (rowN p) + 24 * 32) (w + 24 * 44))
    (fun fourthA b13 ⟨t13, hs13, hfourthA, hn13, hm13, hfourth13, hk13, hi13⟩ => ?_) b12
    (step_fMulNew E I w (rowsPowers p (rowN p) + 24 * 32) (w + 24 * 44) (by rw [hn12']; omega)
      ((hk_8_12.1 _ (by omega)).trans (hfv8.powers 32 (by decide))) hc250_val)
  rw [hn12'] at hfourthA hn13 hk13; subst hfourthA
  let fourthA := w + 24 * 45
  let s13 := afterSteps E I s12 (primitiveSteps t13)
  have hk_8_13 : KeptOut (w + 24 * 41) (w + 24 * 46) s8 s13 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk_8_12) (keptOut_mono (by omega) (Nat.le_refl _) hk13)
  have hn13' : b13.next = w + 24 * 46 := by have := hn13; have := hn12; have := hn11; have := hn10; have := hn9; omega
  rw [wpG_bind, wpG_room, wpG_bind]
  rw [hn13']
  let carA := w + 24 * 46
  let digA := w + 24 * 47
  refine wpG_mono (copyTo carA (cellsN + 24)) (fun _ b14 ⟨t14, hs14, hn14, hm14, hcar0, hk14, hi14⟩ => ?_) _
    (step_copyTo E I w carA (cellsN + 24) (by unfold carA; omega) ((hk_8_13.1 _ (by omega)).trans hfv8.naught))
  let s14 := afterSteps E I s13 (primitiveSteps t14)
  have hn14' : b14.next = w + 24 * 47 := by have := hn14; dsimp only at this; omega
  rw [wpG_bind, wpG_room, wpG_bind]
  rw [hn14']
  have hk_8_14 : KeptOut (w + 24 * 41) (w + 24 * 47) s8 s14 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk_8_13) (keptOut_mono (by unfold carA; omega) (by unfold carA; omega) hk14)
  refine wpG_mono _ (fun _ b15 ⟨t15, hs15, hn15, hm15, hcar_val, hk15, hi15⟩ => ?_) _
    (wpG_for_drop_pure (step_carries E I w carA digA (cellsN + 24) (rowsPowers p (rowN p) + 1536) (rowsPowers p (rowN p) + 1560)
      fiveA fourthA blkA (β := betaC p name I) (xw := X.w) (by unfold carA; omega)
      ⟨by unfold digA carA; omega, by change w + 24 * 47 + 24 * 1 = carA + 48; unfold carA; omega⟩
      hcar0 ⟨(hk_8_14.1 _ (by omega)).trans hfv8.naught, by unfold carA; omega⟩
      ⟨(hk_8_14.1 _ (by omega)).trans hfv8.b64, by unfold carA; omega⟩
      ⟨(hk_8_14.1 _ (by omega)).trans hfv8.b128, by unfold carA; omega⟩
      ⟨(hk14.1 _ (by unfold carA fiveA; omega)).trans ((hk13.1 _ (by unfold fiveA; omega)).trans
        ((hk12.1 _ (by unfold fiveA; omega)).trans hfive11)), by unfold fiveA carA; omega⟩
      ⟨(hk14.1 _ (by unfold carA fourthA; omega)).trans hfourth13, by unfold fourthA carA; omega⟩
      (fun j hj => ⟨(hk_8_14.1 _ (by omega)).trans (hblk8 j hj), by unfold carA; omega⟩)))
  let s15 := afterSteps E I s14 (primitiveSteps t15)
  have hk_8_15 : KeptOut (w + 24 * 41) (w + 24 * 51) s8 s15 :=
    keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk_8_14) (keptOut_mono (by unfold carA; omega) (by unfold carA; omega) hk15)
  have hval15 : s15.elts valA = some (Dsig.LastProof.comb3 (Front.coins p name I).beta (fun e => eqTab X.w e)) := by
    have h := (hk15.1 _ (by unfold carA; omega)).trans ((hk14.1 _ (by unfold carA; omega)).trans
      ((hk13.1 _ (by omega)).trans ((hk12.1 _ (by omega)).trans
      ((hk11.1 _ (by omega)).trans ((hk10.1 _ (by omega)).trans hval9)))))
    rw [h]; apply congrArg some; unfold Dsig.LastProof.comb3; exact add_assoc _ _ _
  have hquot15 : s15.elts quotA = some (Dsig.LastProof.comb3 (Front.coins p name I).beta (fun e => eqTab X.w (3 + e))) := by
    have h := (hk15.1 _ (by unfold carA; omega)).trans ((hk14.1 _ (by unfold carA; omega)).trans
      ((hk13.1 _ (by omega)).trans ((hk12.1 _ (by omega)).trans
      ((hk11.1 _ (by omega)).trans hquot10))))
    rw [h]; apply congrArg some; unfold Dsig.LastProof.comb3; exact add_assoc _ _ _
  have hev : afterSteps E I s8 (primitiveSteps (t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15)) = s15 := by
    simp only [primitiveSteps_append, afterSteps_append]; rfl
  refine hcont b15 ⟨t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15,
    by simp only [hs15, hs14, hs13, hs12, hs11, hs10, hs9, List.append_assoc],
    by rw [hn15],
    by rw [hm15, hm14, hm13, hm12, hm11, hm10, hm9],
    by rw [hev]; exact hk_8_15,
    by rw [hev]; exact hval15,
    by rw [hev]; exact hquot15,
    by rw [hev]; exact hcar_val,
    by simp only [primitiveSteps_append, inputs_append', afterSteps_append]
       rw [hi9, hi10, hi11, hi12, hi13, hi14, hi15]
       simp only [List.append_nil]⟩

set_option maxHeartbeats 800000 in
/-- Stage 8a (`ofRow` accumulation): 5 generator steps in CPS form. -/
theorem step_body_ofRow_cps (E : Env) (I : Bytes) (p : Plan) (name : List UInt64)
    (B gA w blkA alongA valA quotA carA : Nat) {b15 : Build} {s15 : VSt} {X : Weigh.Pt Ext}
    (hgA : gA = B + 48 * p.n) (hw : w = gA + 24 * 13) (hblkA : blkA = w + 168)
    (halA : alongA = w + 24 * 39) (hvalA : valA = w + 24 * 41) (hquotA : quotA = w + 24 * 42) (hcarA : carA = w + 24 * 46)
    (hbn : b15.next = w + 24 * 51)
    (hgam15 : ∀ j, j < 13 → s15.elts (gA + 24 * j) = some (ringPow (Front.coins p name I).gamma j))
    (hblk15 : ∀ j, j < 32 → s15.elts (blkA + 24 * j) = some (eqTab X.w j))
    (hal15 : s15.elts alongA = some (Weigh.along (Front.coins p name I).beta X.p))
    (hval15 : s15.elts valA = some (Dsig.LastProof.comb3 (Front.coins p name I).beta (fun e => eqTab X.w e)))
    (hquot15 : s15.elts quotA = some (Dsig.LastProof.comb3 (Front.coins p name I).beta (fun e => eqTab X.w (3 + e))))
    (hcar15 : s15.elts carA = some (Weigh.carriesW (Front.coins p name I).beta X.w))
    (rest : Nat → Gen Unit) (P : Unit → Build → Prop)
    (hcont : ∀ b20,
      let ofRowA := w + 24 * 51
      let c := Front.coins p name I
      (∃ tail, b20.steps.toList = b15.steps.toList ++ tail ∧
        b20.next = w + 24 * 52 ∧ b20.marks = b15.marks ∧
        let s20 := afterSteps E I s15 (primitiveSteps tail)
        KeptOut ofRowA (ofRowA + 24) s15 s20 ∧
        s20.elts ofRowA = some (CommRingOps.mul
          (add (add (add (CommRingOps.mul (ringPow c.gamma 2) (Dsig.LastProof.comb3 c.beta (fun e => eqTab X.w e)))
                         (CommRingOps.mul (ringPow c.gamma 3) (Dsig.LastProof.comb3 c.beta (fun e => eqTab X.w (3 + e)))))
                    (CommRingOps.mul (ringPow c.gamma 4) (Weigh.carriesW c.beta X.w)))
               (CommRingOps.mul (ringPow c.gamma 5) (eqTab X.w 27)))
          (Weigh.along c.beta X.p)) ∧
        inputs E I w (primitiveSteps tail) s15 = []) →
      wpG (rest ofRowA) P b20) :
    let gam (i : Nat) : Nat := gA + 24 * i
    let block (bk : Nat) : Nat := blkA + 24 * bk
    wpG (do
          let ofRow ← fMulNew (gam 2) valA
          mulAddTo ofRow (gam 3) quotA
          mulAddTo ofRow (gam 4) carA
          mulAddTo ofRow (gam 5) (block 27)
          mulTo ofRow ofRow alongA
          rest ofRow) P b15 := by
  rw [wpG_bind]
  refine wpG_mono (fMulNew (gA + 24 * 2) valA) (fun ofRowA b16 ⟨t16, hs16, hofR, hn16, hm16, hofR0, hk16, hi16⟩ => ?_) b15
    (step_fMulNew E I w (gA + 24 * 2) valA (by rw [hbn]; omega) (hgam15 2 (by decide)) hval15)
  rw [hbn] at hofR hn16 hk16; subst hofR
  let ofRowA := w + 24 * 51
  let s16 := afterSteps E I s15 (primitiveSteps t16)
  rw [wpG_bind]
  refine wpG_mono (mulAddTo ofRowA (gA + 24 * 3) quotA) (fun _ b17 ⟨t17, hs17, hn17, hm17, hofR1, hk17, hi17⟩ => ?_) b16
    (step_mulAddTo E I w ofRowA (gA + 24 * 3) quotA (by unfold ofRowA; omega) hofR0
      ((hk16.1 _ (by omega)).trans (hgam15 3 (by decide)))
      ((hk16.1 _ (by omega)).trans hquot15))
  let s17 := afterSteps E I s16 (primitiveSteps t17)
  have hk_15_17 : KeptOut ofRowA (ofRowA + 24) s15 s17 := keptOut_trans hk16 hk17
  rw [wpG_bind]
  refine wpG_mono (mulAddTo ofRowA (gA + 24 * 4) carA) (fun _ b18 ⟨t18, hs18, hn18, hm18, hofR2, hk18, hi18⟩ => ?_) b17
    (step_mulAddTo E I w ofRowA (gA + 24 * 4) carA (by unfold ofRowA; omega) hofR1
      ((hk_15_17.1 _ (by unfold ofRowA; omega)).trans (hgam15 4 (by decide)))
      ((hk_15_17.1 _ (by unfold ofRowA; omega)).trans hcar15))
  let s18 := afterSteps E I s17 (primitiveSteps t18)
  have hk_15_18 : KeptOut ofRowA (ofRowA + 24) s15 s18 := keptOut_trans hk_15_17 hk18
  rw [wpG_bind]
  refine wpG_mono (mulAddTo ofRowA (gA + 24 * 5) (blkA + 24 * 27)) (fun _ b19 ⟨t19, hs19, hn19, hm19, hofR3, hk19, hi19⟩ => ?_) b18
    (step_mulAddTo E I w ofRowA (gA + 24 * 5) (blkA + 24 * 27) (by unfold ofRowA; omega) hofR2
      ((hk_15_18.1 _ (by unfold ofRowA; omega)).trans (hgam15 5 (by decide)))
      ((hk_15_18.1 _ (by unfold ofRowA; omega)).trans (hblk15 27 (by decide))))
  let s19 := afterSteps E I s18 (primitiveSteps t19)
  have hk_15_19 : KeptOut ofRowA (ofRowA + 24) s15 s19 := keptOut_trans hk_15_18 hk19
  rw [wpG_bind]
  refine wpG_mono (mulTo ofRowA ofRowA alongA) (fun _ b20 ⟨t20, hs20, hn20, hm20, hofR4, hk20, hi20⟩ => ?_) b19
    (step_mulTo E I w ofRowA ofRowA alongA (by unfold ofRowA; omega) hofR3
      ((hk_15_19.1 _ (by unfold ofRowA; omega)).trans hal15))
  let s20 := afterSteps E I s19 (primitiveSteps t20)
  have hk_15_20 : KeptOut ofRowA (ofRowA + 24) s15 s20 := keptOut_trans hk_15_19 hk20
  have hev : afterSteps E I s15 (primitiveSteps (t16 ++ t17 ++ t18 ++ t19 ++ t20)) = s20 := by
    simp only [primitiveSteps_append, afterSteps_append]; rfl
  refine hcont b20 ⟨t16 ++ t17 ++ t18 ++ t19 ++ t20,
    by simp only [hs20, hs19, hs18, hs17, hs16, List.append_assoc],
    by rw [hn20, hn19, hn18, hn17, hn16],
    by rw [hm20, hm19, hm18, hm17, hm16],
    by rw [hev]; exact hk_15_20,
    by rw [hev]; exact hofR4,
    by simp only [primitiveSteps_append, inputs_append', afterSteps_append]
       rw [hi16, hi17, hi18, hi19, hi20]
       simp only [List.append_nil]⟩

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.bodyKeepPre
  SolanaLift.LastProof.OpeningRun.Weight.step_body_pre_cps
  SolanaLift.LastProof.OpeningRun.Weight.step_body_carries_cps
  SolanaLift.LastProof.OpeningRun.Weight.step_body_ofRow_cps
