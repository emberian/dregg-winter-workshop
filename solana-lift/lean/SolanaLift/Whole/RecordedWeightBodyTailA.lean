-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedWeightBodyStep

/-!
# Tail specification (`step_weightBody_tail`) of `weightBodyG` (`Wired.lean:529-640`)

Evaluates steps 10–13 of `weightBodyG` (Products 4–7) via four small CPS stages
(`step_prod4_cps`, `step_prod5_cps`, `step_prod6_cps`, and `step_product7`),
keeping every tactic context small and fast.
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

/-- Preservation outside `{w, tA} ∪ [w + 24 * 93, ∞)` (and words below `w`). -/
abbrev TailSafe (w tA : Nat) (s s' : VSt) : Prop :=
  (∀ z, (z + 24 ≤ w ∨ w + 24 ≤ z) → (z + 24 ≤ tA ∨ tA + 24 ≤ z) → z + 24 ≤ w + 24 * 93 → s'.elts z = s.elts z) ∧
  (∀ z, z + 8 ≤ w → s'.wds z = s.wds z)

theorem tailSafe_refl {w tA : Nat} {s : VSt} : TailSafe w tA s s :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem tailSafe_trans {w tA : Nat} {s1 s2 s3 : VSt}
    (h1 : TailSafe w tA s1 s2) (h2 : TailSafe w tA s2 s3) : TailSafe w tA s1 s3 :=
  ⟨fun z a b c => (h2.1 z a b c).trans (h1.1 z a b c),
   fun z hz => (h2.2 z hz).trans (h1.2 z hz)⟩

theorem tailSafe_of_out {w tA lo hi : Nat} {s s' : VSt}
    (hlo : w + 24 * 93 ≤ lo) (hk : KeptOut lo hi s s') : TailSafe w tA s s' :=
  ⟨fun z _ _ hz => hk.1 z (by omega), fun z hz => hk.2 z (by omega)⟩

theorem tailSafe_step_out {w tA lo hi : Nat} {s s1 s2 : VSt}
    (hs : TailSafe w tA s s1) (hlo : w + 24 * 93 ≤ lo) (hk : KeptOut lo hi s1 s2) : TailSafe w tA s s2 :=
  tailSafe_trans hs (tailSafe_of_out hlo hk)

theorem tailSafe_step_w {w tA : Nat} {s s1 s2 : VSt}
    (hs : TailSafe w tA s s1) (hk : KeptOut w (w + 24) s1 s2) : TailSafe w tA s s2 :=
  ⟨fun z a b c => (hk.1 z a).trans (hs.1 z a b c),
   fun z hz => (hk.2 z (by omega)).trans (hs.2 z hz)⟩

theorem tailSafe_step_k2 {w tA hi : Nat} {s s1 s2 : VSt}
    (hs : TailSafe w tA s s1) (htA : w ≤ tA) (hhi : w + 24 * 93 ≤ hi) (hk : Keep2 tA hi s1 s2) : TailSafe w tA s s2 :=
  ⟨fun z a b c => (hk.1 z b (by omega)).trans (hs.1 z a b c),
   fun z hz => (hk.2 z (by omega) (by omega)).trans (hs.2 z hz)⟩

/-- Static address geometry shared across the tail stages. -/
abbrev TailGeom (p : Plan) (o : Opened) (B gA w blkA alongA tA valA atRowA : Nat) : Prop :=
  24 ≤ o.spare.1 ∧ o.x + 24 * p.n ≤ o.spare.1 ∧ o.spare.1 + 24 * o.spare.2 ≤ B ∧
    pubAt p + 24 ≤ o.x ∧ gA = B + 48 * p.n ∧ w = gA + 24 * 13 ∧
    blkA = w + 168 ∧ alongA = w + 24 * 39 ∧ tA = w + 24 * 40 ∧
    valA = w + 24 * 41 ∧ atRowA = w + 24 * 54

theorem tailKeepSafe {I : Bytes} {p : Plan} {o : Opened} {name : List UInt64}
    {B gA w blkA alongA tA valA atRowA : Nat} {s s' : VSt} {X : Weigh.Pt Ext}
    (hwX : X.w.length = 5) (hpX : X.p.length = 6) (hrX : X.r.length = p.k)
    (hord : TailGeom p o B gA w blkA alongA tA valA atRowA)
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
    (hs : TailSafe w tA s s') :
    FrontValues p name I s' ∧
    (∀ i, ∀ h : i < p.n, s'.elts (o.x + 24 * i) = some (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))) ∧
    (∀ i, ∀ h : i < p.n,
      s'.elts (B + 48 * i) = some (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))) ∧
      s'.elts (B + 48 * i + 24) = some (CommRingOps.sub (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))
        (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))))) ∧
    s'.elts (gA + 24 * 12) = some (ringPow (Front.coins p name I).gamma 12) ∧
    (∀ j, j < 32 → s'.elts (blkA + 24 * j) = some (eqTab X.w j)) ∧
    s'.elts alongA = some (Weigh.along (Front.coins p name I).beta X.p) ∧
    s'.elts valA = some (Dsig.LastProof.comb3 (Front.coins p name I).beta (fun e => eqTab X.w e)) ∧
    s'.elts atRowA = some (eqPoints (Front.coins p name I).r X.r) := by
  unfold TailGeom at hord
  have hn_eq : p.n = 11 + p.k := rfl
  have hC : cellsN = heap + 128 := rfl
  have hR : rowN p = cellsN + 24 * (2 * (11 + p.k) + 14) := rfl
  have hP : rowsPowers p (rowN p) = rowN p + 96 + 24 * p.k := rfl
  have hRp : rowsR p (rowN p) = rowN p + 96 + 24 * p.k + 1632 := rfl
  have hH : hashN p = rowN p + 24 * (2 * p.k + 89) := rfl
  have hD : readN p = hashN p + 24 * (11 + p.k + 14) := rfl
  have hW : wireN p = readN p + 24 * (p.k + 9) := rfl
  have hU : pubAt p = wireN p + 24 * (p.k + 9) := rfl
  have hk := hs.1
  refine ⟨⟨(hk _ (by omega) (by omega) (by omega)).trans hfv.one,
    (hk _ (by omega) (by omega) (by omega)).trans hfv.naught,
    (hk _ (by omega) (by omega) (by omega)).trans hfv.zeta,
    (hk _ (by omega) (by omega) (by omega)).trans hfv.beta,
    fun i hi => (hk _ (by omega) (by omega) (by omega)).trans (hfv.z i hi),
    fun i hi => (hk _ (by omega) (by omega) (by omega)).trans (hfv.xi i hi),
    fun i hi => (hk _ (by omega) (by omega) (by omega)).trans (hfv.powers i hi),
    (hk _ (by omega) (by omega) (by omega)).trans hfv.b64,
    (hk _ (by omega) (by omega) (by omega)).trans hfv.b128,
    (hk _ (by omega) (by omega) (by omega)).trans hfv.b256,
    fun i hi => (hk _ (by omega) (by omega) (by omega)).trans (hfv.r i hi),
    fun i hi => (hk _ (by omega) (by omega) (by omega)).trans (hfv.zh i hi),
    fun hcol i hi => (hk _ (by omega) (by omega) (by omega)).trans (hfv.kappa hcol i hi),
    fun i hi => (hk _ (by omega) (by omega) (by omega)).trans (hfv.a i hi),
    fun i hi => (hk _ (by omega) (by omega) (by omega)).trans (hfv.r2 i hi),
    (hk _ (by omega) (by omega) (by omega)).trans hfv.gamma⟩,
    fun i hi => (hk _ (by omega) (by omega) (by omega)).trans (hx i hi),
    fun i hi => ⟨(hk _ (by omega) (by omega) (by omega)).trans (hxb i hi).1,
                 (hk _ (by omega) (by omega) (by omega)).trans (hxb i hi).2⟩,
    (hk _ (by omega) (by omega) (by omega)).trans hgam12,
    fun j hj => (hk _ (by omega) (by omega) (by omega)).trans (hblk j hj),
    (hk _ (by omega) (by omega) (by omega)).trans hal,
    (hk _ (by omega) (by omega) (by omega)).trans hval,
    (hk _ (by omega) (by omega) (by omega)).trans hatR⟩

theorem pt_xp_at {p : Plan} {X : Weigh.Pt Ext}
    (hwX : X.w.length = 5) (hpX : X.p.length = 6) (hrX : X.r.length = p.k)
    (i : Nat) (h : i < 6) :
    X.all[5 + i]'(by simp [Weigh.Pt.all, hwX, hpX, hrX]; omega) = X.p[i]'(by omega) := by
  simp only [Weigh.Pt.all]
  rw [List.getElem_append_right (by omega : X.w.length ≤ 5 + i),
      List.getElem_append_left (by simp [hwX, hpX]; omega)]
  have heq : 5 + i - X.w.length = i := by omega
  simp only [heq]

theorem pt_xr_at {p : Plan} {X : Weigh.Pt Ext}
    (hwX : X.w.length = 5) (hpX : X.p.length = 6) (hrX : X.r.length = p.k)
    (i : Nat) (h : i < p.k) :
    X.all[11 + i]'(by simp [Weigh.Pt.all, hwX, hpX, hrX]; omega) = X.r[i]'(by omega) := by
  simp only [Weigh.Pt.all]
  rw [List.getElem_append_right (by omega : X.w.length ≤ 11 + i),
      List.getElem_append_right (by simp [hwX, hpX]; omega)]
  have heq : 11 + i - X.w.length - X.p.length = i := by omega
  simp only [heq]

set_option maxHeartbeats 800000 in
/-- Stage 10 (Product 4, `hot`): 8 generator steps in CPS form. -/
theorem step_prod4_cps (E : Env) (I : Bytes) (p : Plan) (o : Opened) (name : List UInt64)
    (B gA w blkA alongA tA valA atRowA : Nat) {b : Build} {s : VSt} {X : Weigh.Pt Ext}
    (hnch1 : 1 ≤ p.nch) (hnch12 : p.nch ≤ 12) (hnch_fit : ∀ i, i < p.nch → 2 * i < p.k + 5)
    (hwX : X.w.length = 5) (hpX : X.p.length = 6) (hrX : X.r.length = p.k)
    (hord : TailGeom p o B gA w blkA alongA tA valA atRowA)
    (hbn : b.next = w + 24 * 93)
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
    (rest : Nat → Gen Unit) (P : Unit → Build → Prop)
    (hcont : ∀ b8,
      (∃ tail, b8.steps.toList = b.steps.toList ++ tail ∧
        b8.next = w + 24 * (114 + 4 * p.nch) ∧ b8.marks = b.marks ∧
        let s8 := afterSteps E I s (primitiveSteps tail)
        let c := Front.coins p name I
        TailSafe w tA s s8 ∧
        s8.elts (w + 24 * (109 + p.nch)) = some (ringPow c.gamma p.nch) ∧
        KeptOut w (closeN p B) s s8 ∧
        inputs E I w (primitiveSteps tail) s =
          [(.product, CommRingOps.mul (ringPow c.gamma 12) (Dsig.LastProof.combine c.gamma
            ((List.range (4 * p.nch)).map fun i =>
              CommRingOps.mul (CommRingOps.mul (CommRingOps.mul (Weigh.pairOf c.s (X.p.take 2) (i % p.nch))
                (eqTab (X.p.drop 2) ((12 * (i / p.nch) + i % p.nch) % 16)))
                (eqTab X.w (28 + (12 * (i / p.nch) + i % p.nch) / 16))) (Weigh.rowPart X c.r2))))]) →
      wpG (rest (w + 24 * (109 + p.nch))) P b8) :
    let k := p.k; let nch := p.nch; let cc := k + 5
    let oneA := cellsN; let naught := cellsN + 24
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
          rest gc) P b := by
  let c := Front.coins p name I
  have hord' := hord; unfold TailGeom at hord'
  have hn_eq : p.n = 11 + p.k := rfl
  have hC : cellsN = heap + 128 := rfl
  have hR : rowN p = cellsN + 24 * (2 * (11 + p.k) + 14) := rfl
  have hH : hashN p = rowN p + 24 * (2 * p.k + 89) := rfl
  have hD : readN p = hashN p + 24 * (11 + p.k + 14) := rfl
  have hW : wireN p = readN p + 24 * (p.k + 9) := rfl
  have hU : pubAt p = wireN p + 24 * (p.k + 9) := rfl
  have hcn : closeN p B = w + 24 * (121 + 4 * p.nch) := by unfold closeN; omega
  have keepSafe := fun {s' : VSt} (hs : TailSafe w tA s s') => tailKeepSafe hwX hpX hrX hord hfv hx hxb hgam12 hblk hal hval hatR hs
  have hxp_drop2 : (X.p.drop 2).length = 4 := by rw [List.length_drop, hpX]
  rw [wpG_bind]
  refine wpG_mono (eqTableNew (o.x + 24 * 7) 4)
    (fun s16A b1 ⟨t1, hs1, hs16, hn1, hm1, h16_val, hk1, hi1⟩ => ?_) b
    (step_eqTableNew E I w (o.x + 24 * 7) 4 (s := s) (by omega) hxp_drop2
      (fun j hj => by
        rw [List.getElem_drop, show o.x + 24 * 7 + 24 * j = o.x + 24 * (5 + (2 + j)) by omega,
            ← pt_xp_at hwX hpX hrX (2 + j) (by omega)]
        exact hx (5 + (2 + j)) (by omega)))
  rw [hbn] at hs16 hn1 hk1; subst hs16
  let s16A := w + 24 * 93
  let s1 := afterSteps E I s (primitiveSteps t1)
  have hsafe1 : TailSafe w tA s s1 := tailSafe_of_out (Nat.le_refl _) hk1
  have hn1' : b1.next = w + 24 * 109 := by have := hn1; omega
  rw [wpG_bind, wpG_room, wpG_bind, wpG_room, wpG_bind]
  dsimp only; rw [hn1']
  let pairsA := w + 24 * 109
  let gcA := w + 24 * (109 + p.nch)
  rw [show w + 24 * 109 + 24 * p.nch = gcA by unfold gcA; omega]
  refine wpG_mono (copyTo gcA cellsN) (fun _ b2 ⟨t2, hs2, hn2, hm2, hgc0, hk2, hi2⟩ => ?_) _
    (step_copyTo E I w gcA cellsN (by unfold gcA; omega) (keepSafe hsafe1).1.one)
  let s2 := afterSteps E I s1 (primitiveSteps t2)
  have hsafe2 : TailSafe w tA s s2 := tailSafe_step_out hsafe1 (by unfold gcA; omega) hk2
  have hs_len : c.s.length = p.k + 5 := by simp [c, Front.coins, coinsS]
  rw [wpG_bind]
  refine wpG_mono _ (fun _ b3 ⟨t3, hs3, hn3, hm3, hpairs3, hgc3, hk3, hi3⟩ => ?_) b2
    (step_pairsLoop E I w cellsN (readN p + 24) o.x B (pubAt p) pairsA gcA (p.k + 5) p.nch
      hpX hs_len hnch_fit (by unfold pairsA; omega)
      ⟨by unfold gcA pairsA; omega, by have := hn2; dsimp only at this; unfold gcA at *; omega⟩
      hgc0 ⟨(keepSafe hsafe2).1.one, by unfold pairsA; omega⟩ ⟨(keepSafe hsafe2).1.gamma, by unfold pairsA; omega⟩
      (fun i hi => ⟨by have := (keepSafe hsafe2).1.a i hi; simpa [c, Front.coins, coinsS] using this, by unfold pairsA; omega⟩)
      (fun i hi => ⟨by rw [show o.x + 24 * 5 + 24 * i = o.x + 24 * (5 + i) by omega, ← pt_xp_at hwX hpX hrX i (by omega)]
                       exact (keepSafe hsafe2).2.1 (5 + i) (by omega), by unfold pairsA; omega⟩)
      ⟨by rw [← pt_xp_at hwX hpX hrX 1 (by decide)]; exact ((keepSafe hsafe2).2.2.1 6 (by omega)).1, by unfold pairsA; omega⟩)
  let s3 := afterSteps E I s2 (primitiveSteps t3)
  have hsafe3 : TailSafe w tA s s3 := tailSafe_step_out hsafe2 (by unfold pairsA; omega) hk3
  have hn3' : b3.next = w + 24 * (110 + 4 * p.nch) := by rw [hn3, hn2]; dsimp only; omega
  rw [wpG_bind, wpG_room, wpG_bind]
  rw [hn3']
  let hotA := w + 24 * (110 + 4 * p.nch)
  refine wpG_mono (copyTo hotA (cellsN + 24)) (fun _ b4 ⟨t4, hs4, hn4, hm4, hhot0, hk4, hi4⟩ => ?_) _
    (step_copyTo E I w hotA (cellsN + 24) (by unfold hotA; omega) (keepSafe hsafe3).1.naught)
  let s4 := afterSteps E I s3 (primitiveSteps t4)
  have hsafe4 : TailSafe w tA s s4 := tailSafe_step_out hsafe3 (by unfold hotA; omega) hk4
  rw [wpG_bind]
  refine wpG_mono _ (fun _ b5 ⟨t5, hs5, hn5, hm5, hhot5, hk5', hi5⟩ => ?_) b4
    (step_hotLoop E I w hotA tA gcA (cellsN + 24) pairsA s16A blkA p.nch hnch12
      (by omega) (by unfold hotA; omega) (by unfold hotA; omega) hhot0
      ⟨(keepSafe hsafe4).1.naught, by omega⟩
      ⟨(hk4.1 _ (by unfold hotA gcA; omega)).trans hgc3, by right; unfold gcA hotA; omega⟩
      (fun i hi => ⟨(hk4.1 _ (by unfold hotA pairsA; omega)).trans (hpairs3 i hi), by unfold pairsA hotA; omega⟩)
      (fun j hj => ⟨(hk4.1 _ (by unfold hotA s16A; omega)).trans
        ((hk3.1 _ (by unfold pairsA s16A; omega)).trans ((hk2.1 _ (by unfold gcA s16A; omega)).trans (h16_val j hj))),
        by unfold s16A hotA; omega⟩)
      (fun j hj => ⟨(keepSafe hsafe4).2.2.2.2.1 (28 + j) (by omega), by omega⟩))
  let s5 := afterSteps E I s4 (primitiveSteps t5)
  have hsafe5 : TailSafe w tA s s5 := tailSafe_step_k2 hsafe4 (by omega) (by unfold hotA; omega) hk5'
  rw [wpG_bind]
  refine wpG_mono (mulTo hotA hotA (gA + 24 * 12)) (fun _ b6 ⟨t6, hs6, hn6, hm6, hhot6, hk6', hi6⟩ => ?_) b5
    (step_mulTo E I w hotA hotA (gA + 24 * 12) (by unfold hotA; omega) hhot5 (keepSafe hsafe5).2.2.2.1)
  let s6 := afterSteps E I s5 (primitiveSteps t6)
  have hsafe6 : TailSafe w tA s s6 := tailSafe_step_out hsafe5 (by unfold hotA; omega) hk6'
  have hn6' : b6.next = w + 24 * (111 + 4 * p.nch) := by rw [hn6, hn5, hn4]; dsimp only; omega
  have hr2_len : c.r2.length = p.k := by simp [c, Front.coins, coinsR2]
  rw [wpG_bind]
  refine wpG_mono (eqOf cellsN (wireN p + 24) (o.x + 24 * 11) p.k)
    (fun eqR2 b7 ⟨t7, hs7, heqR2, hn7, hm7, heqR2_val, hk7, hi7⟩ => ?_) b6
    (step_eqOf E I w cellsN (wireN p + 24) (o.x + 24 * 11) p.k (as := c.r2) (cs := X.r)
      (by rw [hn6']; omega) (keepSafe hsafe6).1.one (by rw [hn6']; omega) hr2_len hrX
      (fun j hj => by have := (keepSafe hsafe6).1.r2 j hj; simpa [c, Front.coins, coinsR2] using this)
      (fun j hj => by rw [show o.x + 24 * 11 + 24 * j = o.x + 24 * (11 + j) by omega, ← pt_xr_at hwX hpX hrX j hj]
                      exact (keepSafe hsafe6).2.1 (11 + j) (by omega))
      (fun j hj => by rw [hn6']; omega) (fun j hj => by rw [hn6']; omega))
  rw [hn6'] at heqR2 hn7 hk7; subst heqR2
  let s7 := afterSteps E I s6 (primitiveSteps t7)
  have hsafe7 : TailSafe w tA s s7 := tailSafe_step_out hsafe6 (by omega) hk7
  rw [wpG_bind]
  refine wpG_mono (mulAddTo w hotA (w + 24 * (111 + 4 * p.nch)))
    (fun _ b8 ⟨t8, hs8, hn8, hm8, hk8, hi8⟩ => ?_) b7
    (step_mulAddTo_weight E I w hotA (w + 24 * (111 + 4 * p.nch)) ((hk7.1 _ (by unfold hotA; omega)).trans hhot6) heqR2_val)
  let s8 := afterSteps E I s7 (primitiveSteps t8)
  have hsafe8 : TailSafe w tA s s8 := tailSafe_step_w hsafe7 hk8
  have hp4_eq := prod4_eq c.gamma X c.s c.r2 p.nch hnch1 hnch12 (by rw [hrX, hr2_len])
  have hgc8 : s8.elts gcA = some (ringPow c.gamma p.nch) :=
    (hk8.1 _ (by unfold gcA; omega)).trans ((hk7.1 _ (by unfold gcA; omega)).trans
      ((hk6'.1 _ (by unfold hotA gcA; omega)).trans ((hk5'.1 _ (by unfold gcA; omega) (by unfold hotA gcA; omega)).trans
        ((hk4.1 _ (by unfold hotA gcA; omega)).trans hgc3))))
  have hk_out : KeptOut w (closeN p B) s s8 := by
    have m1 : KeptOut w (closeN p B) s s1 := keptOut_mono (by omega) (by omega) hk1
    have m2 : KeptOut w (closeN p B) s1 s2 := keptOut_mono (by unfold gcA; omega) (by unfold gcA; omega) hk2
    have m3 : KeptOut w (closeN p B) s2 s3 := keptOut_mono (by unfold pairsA; omega) (by rw [hn2]; dsimp only; unfold gcA; omega) hk3
    have m4 : KeptOut w (closeN p B) s3 s4 := keptOut_mono (by unfold hotA; omega) (by unfold hotA; omega) hk4
    have m5 : KeptOut w (closeN p B) s4 s5 := ⟨fun z' hz' => hk5'.1 z' (by omega) (by unfold hotA; omega),
                                              fun z' hz' => hk5'.2 z' (by omega) (by unfold hotA; omega)⟩
    have m6 : KeptOut w (closeN p B) s5 s6 := keptOut_mono (by unfold hotA; omega) (by unfold hotA; omega) hk6'
    have m7 : KeptOut w (closeN p B) s6 s7 := keptOut_mono (by omega) (by omega) hk7
    have m8 : KeptOut w (closeN p B) s7 s8 := keptOut_mono (Nat.le_refl _) (by omega) hk8
    exact keptOut_trans m1 (keptOut_trans m2 (keptOut_trans m3 (keptOut_trans m4
      (keptOut_trans m5 (keptOut_trans m6 (keptOut_trans m7 m8))))))
  have hev : afterSteps E I s (primitiveSteps (t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8)) = s8 := by
    simp only [primitiveSteps_append, afterSteps_append]; rfl
  refine hcont b8 ⟨t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7 ++ t8,
    by simp only [hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1, List.append_assoc],
    by rw [hn8, hn7]; omega,
    by rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1],
    by rw [hev]; exact hsafe8,
    by rw [hev]; exact hgc8,
    by rw [hev]; exact hk_out,
    by simp only [primitiveSteps_append, inputs_append', afterSteps_append]
       rw [hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8]
       simp only [List.nil_append, List.append_nil]
       exact congrArg (fun x => [(Kind.product, x)]) hp4_eq⟩

set_option maxHeartbeats 800000 in
/-- Stage 11 (Product 5, `ofPublic` + `after`): 10 generator steps in CPS form. -/
theorem step_prod5_cps (E : Env) (I : Bytes) (p : Plan) (o : Opened) (name : List UInt64)
    (B gA w blkA alongA tA valA atRowA : Nat) {b8 : Build} {s8 : VSt} {X : Weigh.Pt Ext}
    (hk5 : 5 ≤ p.k) (hwX : X.w.length = 5) (hpX : X.p.length = 6) (hrX : X.r.length = p.k)
    (hord : TailGeom p o B gA w blkA alongA tA valA atRowA)
    (hbn : b8.next = w + 24 * (114 + 4 * p.nch))
    (hfv : FrontValues p name I s8)
    (hx : ∀ i, ∀ h : i < p.n, s8.elts (o.x + 24 * i) = some (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega)))
    (hxb : ∀ i, ∀ h : i < p.n,
      s8.elts (B + 48 * i) = some (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))) ∧
      s8.elts (B + 48 * i + 24) = some (CommRingOps.sub (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))
        (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega)))))
    (hgam12 : s8.elts (gA + 24 * 12) = some (ringPow (Front.coins p name I).gamma 12))
    (hblk : ∀ j, j < 32 → s8.elts (blkA + 24 * j) = some (eqTab X.w j))
    (hal : s8.elts alongA = some (Weigh.along (Front.coins p name I).beta X.p))
    (hval : s8.elts valA = some (Dsig.LastProof.comb3 (Front.coins p name I).beta (fun e => eqTab X.w e)))
    (hatR : s8.elts atRowA = some (eqPoints (Front.coins p name I).r X.r))
    (hgc8 : s8.elts (w + 24 * (109 + p.nch)) = some (ringPow (Front.coins p name I).gamma p.nch))
    (rest : Nat → Gen Unit) (P : Unit → Build → Prop)
    (hcont : ∀ b18,
      (∃ tail, b18.steps.toList = b8.steps.toList ++ tail ∧
        b18.next = w + 24 * (120 + 4 * p.nch) ∧ b18.marks = b8.marks ∧
        let s18 := afterSteps E I s8 (primitiveSteps tail)
        let c := Front.coins p name I
        TailSafe w tA s8 s18 ∧
        s18.elts (w + 24 * (118 + 4 * p.nch)) = some (ringPow c.gamma (12 + 4 * p.nch)) ∧
        KeptOut w (closeN p B) s8 s18 ∧
        inputs E I w (primitiveSteps tail) s8 =
          [(.product, CommRingOps.mul (ringPow c.gamma (12 + 4 * p.nch))
            (CommRingOps.mul (CommRingOps.mul (Dsig.LastProof.comb3 c.beta (fun e => eqTab X.w e)) (Weigh.along c.beta X.p))
              (CommRingOps.mul (mle (eqTab c.xi) (X.r.take 4)) (eqTab (X.r.drop 4) 1))))]) →
      wpG (rest (w + 24 * (118 + 4 * p.nch))) P b18) :
    let n := p.n
    let oneA := cellsN; let xi := rowN p
    let x := o.x; let xr := x + 24 * 11
    let co (i : Nat) : Nat := B + 48 * i
    let gam (i : Nat) : Nat := gA + 24 * i
    let gcA := w + 24 * (109 + p.nch)
    wpG (do
          let ofPublic ← fMulNew valA alongA
          mulTo ofPublic ofPublic (← eqOf oneA xi xr 4)
          mulTo ofPublic ofPublic (xr + 24 * 4)
          for i in [16:n] do mulTo ofPublic ofPublic (co i)
          let after ← fMulNew gcA gcA
          let twice ← room 1
          copyTo twice after
          mulTo after after twice
          mulTo after after (gam 12)
          mulAddTo w ofPublic after
          rest after) P b8 := by
  let c := Front.coins p name I
  have hord' := hord; unfold TailGeom at hord'
  have hn_eq : p.n = 11 + p.k := rfl
  have hC : cellsN = heap + 128 := rfl
  have hR : rowN p = cellsN + 24 * (2 * (11 + p.k) + 14) := rfl
  have hH : hashN p = rowN p + 24 * (2 * p.k + 89) := rfl
  have hD : readN p = hashN p + 24 * (11 + p.k + 14) := rfl
  have hW : wireN p = readN p + 24 * (p.k + 9) := rfl
  have hU : pubAt p = wireN p + 24 * (p.k + 9) := rfl
  have hcn : closeN p B = w + 24 * (121 + 4 * p.nch) := by unfold closeN; omega
  have keepSafe := fun {s' : VSt} (hs : TailSafe w tA s8 s') => tailKeepSafe hwX hpX hrX hord hfv hx hxb hgam12 hblk hal hval hatR hs
  let gcA := w + 24 * (109 + p.nch)
  rw [wpG_bind]
  refine wpG_mono (fMulNew valA alongA) (fun ofPubA b9 ⟨t9, hs9, hofP, hn9, hm9, hofP0, hk9, hi9⟩ => ?_) b8
    (step_fMulNew E I w valA alongA (by rw [hbn]; omega) hval hal)
  rw [hbn] at hofP hn9 hk9; subst hofP
  let ofPubA := w + 24 * (114 + 4 * p.nch)
  let s9 := afterSteps E I s8 (primitiveSteps t9)
  have hsafe9 : TailSafe w tA s8 s9 := tailSafe_of_out (by omega) hk9
  have hxi_len : c.xi.length = 4 := by simp [c, Front.coins, coinsXi]
  have hxr4_len : (X.r.take 4).length = 4 := by rw [List.length_take, hrX]; omega
  rw [wpG_bind]
  refine wpG_mono (eqOf cellsN (rowN p) (o.x + 24 * 11) 4)
    (fun eqXi b10 ⟨t10, hs10, heqXi, hn10, hm10, heqXi_val, hk10, hi10⟩ => ?_) b9
    (step_eqOf E I w cellsN (rowN p) (o.x + 24 * 11) 4 (as := c.xi) (cs := X.r.take 4)
      (by rw [hn9]; omega) (keepSafe hsafe9).1.one (by rw [hn9]; omega) hxi_len hxr4_len
      (fun j hj => by have := (keepSafe hsafe9).1.xi j hj; simpa [c, Front.coins, coinsXi] using this)
      (fun j hj => by rw [List.getElem_take, show o.x + 24 * 11 + 24 * j = o.x + 24 * (11 + j) by omega,
                          ← pt_xr_at hwX hpX hrX j (by omega)]
                      exact (keepSafe hsafe9).2.1 (11 + j) (by omega))
      (fun j hj => by rw [hn9]; omega) (fun j hj => by rw [hn9]; omega))
  rw [hn9] at heqXi hn10 hk10; subst heqXi
  let s10 := afterSteps E I s9 (primitiveSteps t10)
  have hsafe10 : TailSafe w tA s8 s10 := tailSafe_step_out hsafe9 (by omega) hk10
  rw [wpG_bind]
  refine wpG_mono (mulTo ofPubA ofPubA (w + 24 * (114 + 4 * p.nch) + 24))
    (fun _ b11 ⟨t11, hs11, hn11, hm11, hofP1, hk11, hi11⟩ => ?_) b10
    (step_mulTo E I w ofPubA ofPubA _ (by unfold ofPubA; omega) ((hk10.1 _ (by unfold ofPubA; omega)).trans hofP0) heqXi_val)
  let s11 := afterSteps E I s10 (primitiveSteps t11)
  have hsafe11 : TailSafe w tA s8 s11 := tailSafe_step_out hsafe10 (by unfold ofPubA; omega) hk11
  rw [wpG_bind]
  have hmul12 :=
    step_mulTo E I w ofPubA ofPubA (o.x + 24 * 11 + 24 * 4) (by unfold ofPubA; omega) (b := b11) hofP1
      (by have h := (keepSafe hsafe11).2.1 (11 + 4) (by omega)
          rw [pt_xr_at hwX hpX hrX 4 (by omega), show o.x + 24 * (11 + 4) = o.x + 24 * 11 + 24 * 4 by omega] at h
          exact h)
  refine wpG_mono (mulTo ofPubA ofPubA (o.x + 24 * 11 + 24 * 4))
    (fun _ b12 ⟨t12, hs12, hn12, hm12, hofP2, hk12, hi12⟩ => ?_) b11 hmul12
  let s12 := afterSteps E I s11 (primitiveSteps t12)
  have hsafe12 : TailSafe w tA s8 s12 := tailSafe_step_out hsafe11 (by unfold ofPubA; omega) hk12
  rw [wpG_bind]
  refine wpG_mono (for i in [16 : p.n] do mulTo ofPubA ofPubA (B + 48 * i))
    (fun _ b13 ⟨t13, hs13, hn13, hm13, hofP3, hk13, hi13⟩ => ?_) b12
    (step_mulRange E I w ofPubA 16 p.n (fun i => B + 48 * i)
      (fv := fun j => CommRingOps.sub one (X.r.getD (5 + j) zero)) (by omega) (by unfold ofPubA; omega) hofP2
      (fun j hj1 hj2 => ⟨by
          have h := ((keepSafe hsafe12).2.2.1 (11 + (5 + (j - 16))) (by omega)).1
          rw [pt_xr_at hwX hpX hrX (5 + (j - 16)) (by omega),
              show B + 48 * (11 + (5 + (j - 16))) = B + 48 * j by omega] at h
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact h,
        by unfold ofPubA; omega⟩))
  let s13 := afterSteps E I s12 (primitiveSteps t13)
  have hsafe13 : TailSafe w tA s8 s13 := tailSafe_step_out hsafe12 (by unfold ofPubA; omega) hk13
  have hofP_eq : s13.elts ofPubA = some (CommRingOps.mul
      (CommRingOps.mul (Dsig.LastProof.comb3 c.beta (fun e => eqTab X.w e)) (Weigh.along c.beta X.p))
      (CommRingOps.mul (mle (eqTab c.xi) (X.r.take 4)) (eqTab (X.r.drop 4) 1))) := by
    rw [hofP3]; apply congrArg some
    rw [show p.n - 16 = X.r.length - 5 by omega, mul_assoc, pubRows_tail_eq X.r (by omega),
        ← mle_eqTab c.xi (X.r.take 4) (by rw [hxi_len, hxr4_len]), mul_assoc]
  have hn13' : b13.next = w + 24 * (118 + 4 * p.nch) := by rw [hn13, hn12, hn11, hn10]; omega
  have hgc13 : s13.elts gcA = some (ringPow c.gamma p.nch) :=
    (hk13.1 _ (by unfold ofPubA gcA; omega)).trans ((hk12.1 _ (by unfold ofPubA gcA; omega)).trans
      ((hk11.1 _ (by unfold ofPubA gcA; omega)).trans ((hk10.1 _ (by unfold gcA; omega)).trans
        ((hk9.1 _ (by unfold gcA; omega)).trans hgc8))))
  rw [wpG_bind]
  refine wpG_mono (fMulNew gcA gcA) (fun afterA b14 ⟨t14, hs14, haftA, hn14, hm14, haft0, hk14, hi14⟩ => ?_) b13
    (step_fMulNew E I w gcA gcA (by rw [hn13']; omega) hgc13 hgc13)
  rw [hn13'] at haftA hn14 hk14; subst haftA
  let afterA := w + 24 * (118 + 4 * p.nch)
  let s14 := afterSteps E I s13 (primitiveSteps t14)
  have hsafe14 : TailSafe w tA s8 s14 := tailSafe_step_out hsafe13 (by omega) hk14
  have hn14' : b14.next = w + 24 * (119 + 4 * p.nch) := by have := hn14; omega
  rw [wpG_bind, wpG_room, wpG_bind]
  rw [hn14']
  let twiceA := w + 24 * (119 + 4 * p.nch)
  refine wpG_mono (copyTo twiceA afterA) (fun _ b15 ⟨t15, hs15, hn15, hm15, htw, hk15, hi15⟩ => ?_) _
    (step_copyTo E I w twiceA afterA (by unfold twiceA; omega) haft0)
  let s15 := afterSteps E I s14 (primitiveSteps t15)
  have hsafe15 : TailSafe w tA s8 s15 := tailSafe_step_out hsafe14 (by unfold twiceA; omega) hk15
  rw [wpG_bind]
  refine wpG_mono (mulTo afterA afterA twiceA) (fun _ b16 ⟨t16, hs16, hn16, hm16, haft1, hk16, hi16⟩ => ?_) b15
    (step_mulTo E I w afterA afterA twiceA (by unfold afterA; omega) ((hk15.1 _ (by unfold twiceA afterA; omega)).trans haft0) htw)
  let s16 := afterSteps E I s15 (primitiveSteps t16)
  have hsafe16 : TailSafe w tA s8 s16 := tailSafe_step_out hsafe15 (by unfold afterA; omega) hk16
  rw [wpG_bind]
  refine wpG_mono (mulTo afterA afterA (gA + 24 * 12)) (fun _ b17 ⟨t17, hs17, hn17, hm17, haft2, hk17, hi17⟩ => ?_) b16
    (step_mulTo E I w afterA afterA (gA + 24 * 12) (by unfold afterA; omega) haft1 (keepSafe hsafe16).2.2.2.1)
  let s17 := afterSteps E I s16 (primitiveSteps t17)
  have hsafe17 : TailSafe w tA s8 s17 := tailSafe_step_out hsafe16 (by unfold afterA; omega) hk17
  have haft_eq : s17.elts afterA = some (ringPow c.gamma (12 + 4 * p.nch)) := by
    rw [haft2]; apply congrArg some; exact after_pow_eq c.gamma p.nch
  rw [wpG_bind]
  refine wpG_mono (mulAddTo w ofPubA afterA) (fun _ b18 ⟨t18, hs18, hn18, hm18, hk18, hi18⟩ => ?_) b17
    (step_mulAddTo_weight E I w ofPubA afterA
      ((hk17.1 _ (by unfold afterA ofPubA; omega)).trans ((hk16.1 _ (by unfold afterA ofPubA; omega)).trans
        ((hk15.1 _ (by unfold twiceA ofPubA; omega)).trans ((hk14.1 _ (by unfold ofPubA; omega)).trans hofP_eq))))
      haft_eq)
  let s18 := afterSteps E I s17 (primitiveSteps t18)
  have hsafe18 : TailSafe w tA s8 s18 := tailSafe_step_w hsafe17 hk18
  have haft18 : s18.elts afterA = some (ringPow c.gamma (12 + 4 * p.nch)) := (hk18.1 _ (by unfold afterA; omega)).trans haft_eq
  have hk_out : KeptOut w (closeN p B) s8 s18 := by
    have m9 : KeptOut w (closeN p B) s8 s9 := keptOut_mono (by omega) (by omega) hk9
    have m10 : KeptOut w (closeN p B) s9 s10 := keptOut_mono (by omega) (by omega) hk10
    have m11 : KeptOut w (closeN p B) s10 s11 := keptOut_mono (by unfold ofPubA; omega) (by unfold ofPubA; omega) hk11
    have m12 : KeptOut w (closeN p B) s11 s12 := keptOut_mono (by unfold ofPubA; omega) (by unfold ofPubA; omega) hk12
    have m13 : KeptOut w (closeN p B) s12 s13 := keptOut_mono (by unfold ofPubA; omega) (by unfold ofPubA; omega) hk13
    have m14 : KeptOut w (closeN p B) s13 s14 := keptOut_mono (by omega) (by omega) hk14
    have m15 : KeptOut w (closeN p B) s14 s15 := keptOut_mono (by unfold twiceA; omega) (by unfold twiceA; omega) hk15
    have m16 : KeptOut w (closeN p B) s15 s16 := keptOut_mono (by unfold afterA; omega) (by unfold afterA; omega) hk16
    have m17 : KeptOut w (closeN p B) s16 s17 := keptOut_mono (by unfold afterA; omega) (by unfold afterA; omega) hk17
    have m18 : KeptOut w (closeN p B) s17 s18 := keptOut_mono (Nat.le_refl _) (by omega) hk18
    exact keptOut_trans m9 (keptOut_trans m10 (keptOut_trans m11 (keptOut_trans m12 (keptOut_trans m13
      (keptOut_trans m14 (keptOut_trans m15 (keptOut_trans m16 (keptOut_trans m17 m18))))))))
  have hev : afterSteps E I s8 (primitiveSteps (t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18)) = s18 := by
    simp only [primitiveSteps_append, afterSteps_append]; rfl
  refine hcont b18 ⟨t9 ++ t10 ++ t11 ++ t12 ++ t13 ++ t14 ++ t15 ++ t16 ++ t17 ++ t18,
    by simp only [hs18, hs17, hs16, hs15, hs14, hs13, hs12, hs11, hs10, hs9, List.append_assoc],
    by rw [hn18, hn17, hn16, hn15]; dsimp only; omega,
    by rw [hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9],
    by rw [hev]; exact hsafe18,
    by rw [hev]; exact haft18,
    by rw [hev]; exact hk_out,
    by simp only [primitiveSteps_append, inputs_append', afterSteps_append]
       rw [hi9, hi10, hi11, hi12, hi13, hi14, hi15, hi16, hi17, hi18]
       simp only [List.nil_append, List.append_nil]
       exact congrArg (fun x => [(Kind.product, x)]) (mul_comm _ _)⟩

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.tailKeepSafe
  SolanaLift.LastProof.OpeningRun.Weight.step_prod4_cps
  SolanaLift.LastProof.OpeningRun.Weight.step_prod5_cps
