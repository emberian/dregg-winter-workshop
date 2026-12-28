-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountHead

/-! The emitted continuation (region 28) implements a DataStep. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 1200

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

private theorem xorEq (xs ys : Words) (bx : Below xs n) (by' : Below ys n) :
    SemBWP mem sponge CallOk V g gVal n es (MlDsaBook.xorL xs ys)
      (fun o m _ => n ≤ m ∧ Below o m ∧ o.length = ys.length ∧
        vs V o = xorListSpec (vs V xs) (vs V ys)) := by
  induction xs generalizing ys n es with
  | nil =>
    unfold MlDsaBook.xorL
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, by', rfl, rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil =>
      unfold MlDsaBook.xorL
      exact .pure fun _ _ _ => ⟨Nat.le_refl _, .nil, rfl, rfl⟩
    | cons y ys =>
      unfold MlDsaBook.xorL
      bone (wp_xorW bx.head by'.head) with z ez
      refine (ih ys (bx.tail.mono (by omega)) (by'.tail.mono (by omega))).step ?_
      intro os _ _ _ ⟨_,bo,lo,vo⟩
      refine .pure fun _ _ _ => ⟨by omega, .cons (by omega) bo, congrArg Nat.succ lo, ?_⟩
      change V z.id :: vs V os = (V x.id ^^^ V y.id) :: xorListSpec (vs V xs) (vs V ys)
      rw [ez, vo]

theorem carriedTake {cs : List Word} (hs : cs.length = 30)
    (hv : ∀ j < 30, V (2+j) = cs.getD j 0#64) :
    vs V (MlDsaBook.carried 0 25) = cs.take 25 := by
  refine List.ext_getElem (by simp [vs, MlDsaBook.carried, hs]) fun i hi _ => ?_
  have hi25 : i < 25 := by simpa [vs, MlDsaBook.carried] using hi
  have hi30 : i < cs.length := by omega
  simp [vs, MlDsaBook.carried, hv i (by omega), List.getD_eq_getElem?_getD, hi30]

theorem dataBlock_bwp (hp : MlDsaBook.IsPerm sponge) (ih : Provides CallOk 28 30 (DataBlockOk mem)) :
    RegionBWP mem sponge CallOk 30 dataBlock (DataBlockOk mem) := by
  intro V es c left cs len h0 h1 hv
  unfold dataBlock k atCell
  mstep cW c0
  mstep leftW l1
  mstep oneW one26
  mstep bitsW bits29
  replace h0 := c0.trans h0
  replace h1 := l1.trans h1
  have vs26 := one26.trans (hv 26 (by decide))
  have vs29 := bits29.trans (hv 29 (by decide))
  bstep z ez
  bstep after ea
  bstep r1 e1
  bstep seven esev
  bstep r2 e2
  bstep token et
  mstep oldW old28
  have vs28 := old28.trans (hv 28 (by decide))
  bfrag bwp_padOf (by wlt) with pad ep
  mstep cntW cnt27
  have vs27 := cnt27.trans (hv 27 (by decide))
  refine (bwp_column 17 (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (blockFix ((V token.id).getLsbD 0)) ?_).step ?_
  · intro q w m s h hw
    unfold blockFix
    split
    · refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
      intro _ _ _ _ ⟨_,b,_,e⟩
      exact ⟨by omega,b,by rw [e,ez]⟩
    · exact .pure fun _ _ _ => ⟨Nat.le_refl _,hw,rfl⟩
  intro ⟨ws,cnt⟩ _ _ _ ⟨_,bw,bc,ew,ec,safe⟩
  dsimp only at bw bc ew ec safe ⊢
  have lw : ws.length = 17 := by rw [vsSize ew, List.length_map, List.length_range]
  mstep spillW spill25
  have vs25 := spill25.trans (hv 25 (by decide))
  refine (bwp_moved ws (by wlt) (by wlt) (bw.mono (by omega))).step ?_
  intro ⟨l,spill⟩ _ _ _ ⟨_,bl,bs,ll,el⟩
  dsimp only at bl bs ll el ⊢
  bstep limit7 ev7
  bstep limit2 ev2
  bstep limit ev
  bstep last elt
  bstep msb em
  bstep extra ee
  bone (wp_xorW (idx_lt (bl.mono (by omega)) (by omega) 16) (by wlt)) with top eT
  refine (xorEq _ _ (set_lt l top 16 (bl.mono (by omega)) (by wlt)) (by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hw
    have := List.mem_range.1 hi
    dsimp only; omega)).step ?_
  intro x _ _ _ ⟨_,bx,lx,ex⟩
  refine (vsPerm hp (by rw [lx]; simp [MlDsaBook.carried]) bx).step ?_
  intro st _ _ _ ⟨_,bst,lst,est⟩
  have e7 : (V seven.id).getLsbD 0 = dataBit (cs.getD 29 0#64) 1 := by
    rw [esev,e1,vs29,maskOf_getLsbD_zero]; rfl
  have etok : (V token.id).getLsbD 0 = dataBit (cs.getD 29 0#64) 2 := by
    rw [et,e2,vs29,maskOf_getLsbD_zero]; rfl
  have step : DataStep mem c left cs (vs V st) (V spill.id) (V cnt.id) ((V last.id).getLsbD 0) := by
    refine ⟨?_, ?_, ?_, ?_, by simp [vs,lst]⟩
    · rwa [ea,vs29,maskOf_getLsbD_zero,h0,h1,vs28,vs26] at safe
    · rwa [vs27,h0,h1] at ec
    · rw [elt,maskOf_getLsbD_zero,h1,ev,ev7,ev2,e7]
      cases dataBit (cs.getD 29 0#64) 1 <;> rfl
    · rw [e7,vs25,ew,ea,maskOf_getLsbD_zero,ep,vs26,vs29,h0,h1,etok] at el
      rw [idx_v (V := V) (i := 16) l (by omega),ee,em,ez] at eT
      dsimp only
      have lval := congrArg Prod.fst el
      have rval := congrArg Prod.snd el
      dsimp only at lval rval
      rw [est, ex, vsSet, carriedTake len hv, eT, lval, rval]
      exact ⟨rfl,rfl⟩
  bstep s136 es136
  bone (wp_leW (by wlt) (by wlt)) with enough een
  bstep d136 ed136
  bstep sub esub
  bstep old eold
  bstep more emore
  bstep rid erid
  bstep next enext
  bstep size esize
  bstep rem erem
  bstep three e3
  bstep bits ebits
  have cond : (V more.id).getLsbD 0 = !((V last.id).getLsbD 0) := by
    rw [emore,BitVec.getLsbD_not]; simp
  refine accountIf (P := DataBlockOk mem c left cs) (by wlt) ?_ ?_
  · intro g' m s h
    refine (bwp_callNextW (by wlt) (by wlt) (by wlt) (belowJoin (bst.mono (by omega))
      (.cons (by wlt) (.cons (by wlt) (.cons (by wlt) (.cons (by wlt) (.cons (by wlt) .nil))))))).weaken ?_
    intro o j _ _ ⟨_,bo,call,_⟩
    refine ⟨by omega,bo,fun ht => ?_⟩
    have subcall := ih _ (call ht) rfl erid (by simp [lst])
    have heq : (V last.id).getLsbD 0 = false := by simpa only [cond,Bool.not_eq_true'] using ht
    rw [heq] at step
    refine .more step ?_
    dsimp only at subcall
    rw [List.map_append] at subcall
    simp only [enext,h0,erem,h1,esize,List.map_cons,List.map_nil,vs26,eold,een,
      es136,esub,ed136,vs28,maskOf_getLsbD_zero,decide_eq_true_eq,ez,ebits,vs29,e3] at subcall
    exact subcall
  · intro g' m s h
    refine (bwp_dataFinish (bst.mono (by omega)) lst (by wlt)).weaken ?_
    intro o j _ _ ⟨le,bo,out⟩
    refine ⟨le,bo,fun hf => ?_⟩
    have heq : (V last.id).getLsbD 0 = true := by simpa only [cond,Bool.not_eq_false'] using hf
    rw [heq] at step
    exact .finish step (out (by rw [hf]; rfl))

#assert_std_axioms bwp_moved accountIf bwp_dataFinish dataBlock_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
