-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTableCert

/-! Powers, twiddles, and the nested scale loop of function 13. The induction variable is the outer frequency. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


abbrev BothTw := twOut 0 false ++ twOut 32 true

def InitFrame (F G : Mem) :=
  ∀ j, j < 28 ∨ 48 ≤ j ∧ j < powBase → reg G j = reg F j
def PowOK (F : Mem) := ∀ i, i < 16 →
  reg F (powBase+i) = power false i ∧ reg F (powBase+16+i) = power true i
def TwOK (F : Mem) := ∀ s, s < 4 → ∀ i, i < 2^s →
  reg F (twBase+8*s+i) = twiddle false s i ∧
  reg F (twBase+32+8*s+i) = twiddle true s i
def ScaleOK (n : Nat) (F : Mem) := ∀ m, m < n → ∀ i, i < 8 →
  reg F (scaleBase+8*m+i) = scaleFactor false m i ∧
  reg F (scaleBase+128+8*m+i) = scaleFactor true m i

structure BeforeScale (base F : Mem) : Prop where
  kept : InitFrame base F
  pow : PowOK F
  tw : TwOK F

structure InitOK (base F : Mem) : Prop extends BeforeScale base F where
  scale : ScaleOK 16 F

def ScaleInv (base F : Mem) :=
  BeforeScale base F ∧ ∃ m, m ≤ 16 ∧ Has (scales m) F ∧ ScaleOK m F

variable {base F G : Mem} {n : Nat}

theorem PowOK.read (h : Has powOut F) : PowOK F := by
  rw [powOut,has_app] at h
  exact fun i hi => ⟨has_row.mp h.1 i hi,has_row.mp h.2 i hi⟩

theorem TwOK.read (h : Has BothTw F) : TwOK F := by
  have get {d : Nat} {b : Bool} (p : Has (twOut d b) F) (s : Nat) (hs : s < 4) :
      Has (row (twBase+d+8*s) (2^s) (twiddle b s)) F :=
    fun x hx => p x (List.mem_flatMap.mpr ⟨s,List.mem_range.mpr hs,hx⟩)
  obtain ⟨u,v⟩ := has_app.mp h
  exact fun s hs i hi => ⟨has_row.mp (get u s hs) i hi,has_row.mp (get v s hs) i hi⟩

theorem TwOK.move (h : TwOK F) (keep : ∀ j, twBase ≤ j → j < scaleBase → reg G j = reg F j) :
    TwOK G := by
  intro s hs i hi
  have : 2^s ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ 3 by omega)
  unfold twBase scaleBase at *
  rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega)]
  exact h s hs i hi

theorem PowOK.move (h : PowOK F) (keep : ∀ j, powBase ≤ j → j < twBase → reg G j = reg F j) :
    PowOK G := by
  intro i hi
  unfold powBase twBase at *
  rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega)]
  exact h i hi

theorem BeforeScale.move (h : BeforeScale base F)
    (keep : ∀ i, i < 28 ∨ 48 ≤ i ∧ i < scaleBase → reg G i = reg F i) :
    BeforeScale base G := by
  refine ⟨fun i hi => (keep i ?_).trans (h.kept i hi),h.pow.move ?_,h.tw.move ?_⟩
  · unfold scaleBase powBase at *;omega
  all_goals intro i l r; apply keep; simp only [scaleBase,powBase,twBase] at l r ⊢;omega

def prepTables := ops pkfFnInitTables.body 4 ++ (ops (initAt 4) 2 ++ ops (initAt 6) 3)

theorem table_prep (e : Env) (F : Mem) : From e F (ScaleInv F) (seqList prepTables) := by
  refine chain (xs := ops pkfFnInitTables.body 4) (y := initOp 4)
    (ys := initOp 5 :: ops (initAt 6) 3)
    (checked e _ _ _ powCheck F (no_input F)) ?_
  apply C80.start
  intro g ⟨fg,hp⟩
  refine chain (xs := ops (initAt 4) 2) (y := initOp 6) (ys := [initOp 7,initOp 8])
    (checked e _ _ _ twCheck g (no_input g)) ?_
  apply C80.start
  intro u ⟨gu,ht⟩
  have p : BeforeScale F u := by
    refine ⟨?_,(PowOK.read hp).move ?_,TwOK.read ht⟩
    · intro j hj
      have l : powZone j = false := by simp only [powZone,zone,decide_eq_false_iff_not]; unfold powBase at *; omega
      have r : twZone j = false := by
        simp only [twZone,zone,decide_eq_false_iff_not];unfold powBase twBase at *;omega
      exact (gu j r).trans (fg j l)
    · intro j hj hlt
      apply gu
      simp only [twZone,zone,decide_eq_false_iff_not]
      unfold powBase at *;omega
  refine hoare_weaken (fun _ h => h) (imply ?_) (fun _ h => h) (checked e _ _ _ startCheck u (no_input u))
  intro v ⟨keep,h⟩
  refine ⟨p.move ?_,0,by decide,h,fun _ l => by omega⟩
  intro j hj;apply keep;simp only [justRegs,zone,decide_eq_false_iff_not,or_false];omega

theorem fill_scale_step (e : Env) :
    Exec e (fun f => ScaleInv base f ∧ wlt (reg f 30) 16 ≠ 0) (ScaleInv base) scaleBody := by
  apply C80.start
  intro f ⟨⟨p,m,_,args,earlier⟩,hc⟩
  have idx : reg f 30 = m := (has_cons.mp args).1
  rw [wlt_eq,ite01_ne_zero,idx] at hc
  refine hoare_weaken (fun _ h => h) (imply ?_) (fun _ h => h)
    (checked e _ _ _ (scale_cert m hc) f args)
  intro g ⟨keep,out⟩
  obtain ⟨args',out'⟩ := has_app.mp out
  obtain ⟨l,r⟩ := has_app.mp out'
  refine ⟨p.move ?_,m+1,hc,args',?_⟩
  · intro j hj;apply keep
    simp only [scaleZone,zone,decide_eq_false_iff_not]; unfold scaleBase at *;omega
  · intro k hk i hi
    by_cases eq : k = m
    · subst k;exact ⟨has_row.mp l i hi,has_row.mp r i hi⟩
    have a : scaleZone m (scaleBase+8*k+i) = false := by
      simp only [scaleZone,zone,decide_eq_false_iff_not]; unfold scaleBase;omega
    have b : scaleZone m (scaleBase+128+8*k+i) = false := by
      simp only [scaleZone,zone,decide_eq_false_iff_not];unfold scaleBase;omega
    rw [keep _ a,keep _ b]
    exact earlier k (by omega) i hi

theorem scale_loop (e : Env) : Exec e (ScaleInv base) (InitOK base) (initOp 9) := by
  change Exec e _ _ (whileDo (eLt (getVar 30) (pushNat 16)) scaleBody)
  refine loop (fun f => wlt (reg f 30) 16) (fun _ _ => rfl) (fill_scale_step e) ?_
  intro f inv stop
  obtain ⟨p,m,le,args,rows⟩ := inv
  have idx : reg f 30 = m := (has_cons.mp args).1
  rw [wlt_eq,ite01_eq_zero,idx] at stop
  exact ⟨p,(show m = 16 by omega) ▸ rows⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.table_prep
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale_loop
