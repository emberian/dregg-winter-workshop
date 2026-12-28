-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountWires

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

variable {H : Comp} {Q : Asked} {Program Curve : RegionPost}


private def getTokenData (cells : Wire) (js : List Nat) :=
  js.mapM fun j => do consReadW (← atCell cells (11+j)).toConsPtr

private theorem tokenData_bwp {cells z : Wire} (bc : cells.id < n) (bz : z.id < n)
    (ez : V z.id = 0#64) (js : List Nat) :
    SemBWP mem sponge CallOk V g gVal n es (getTokenData cells js)
      (fun d m _ => n ≤ m ∧ ∀ i,
        (d.getD i (z,z)).1.id < m ∧ (d.getD i (z,z)).2.id < m ∧
        (V (d.getD i (z,z)).1.id,V (d.getD i (z,z)).2.id) =
          (js.map fun j => if gVal then mem (V cells.id + w64 (11+j)) else (0#64,0#64)).getD i (0#64,0#64)) := by
  induction js generalizing n es with
  | nil =>
    unfold getTokenData
    rw [List.mapM_nil]
    exact .pure fun _ _ _ => ⟨Nat.le_refl _,fun i => by simp [bz,ez]⟩
  | cons j js ih =>
    unfold getTokenData
    simp only [List.mapM_cons,sem_bind_assoc,atCell]
    refine (SemBWP.of_semWP (wp_addKW bc)).step ?_
    intro p _ _ _ ⟨_,bp,_,ep⟩
    refine (bwp_consReadW (p := p.toConsPtr) bp).step ?_
    intro pair _ _ _ ⟨_,ba,bb,e1,e0⟩
    refine (ih (by omega) (by omega)).step ?_
    intro d _ _ _ ⟨_,hd⟩
    refine .pure fun _ _ _ => ⟨by omega,fun i => ?_⟩
    cases i with
    | succ i => exact hd i
    | zero =>
      refine ⟨Nat.lt_of_lt_of_le ba (by omega),Nat.lt_of_lt_of_le bb (by omega),?_⟩
      rw [List.map_cons,List.getD_cons_zero,List.getD_cons_zero]
      cases h : gVal
      · exact Prod.ext (e0 h).1 (e0 h).2
      · have eq := e1 h
        dsimp only [W.toConsPtr] at eq
        rw [ep] at eq
        exact Prod.ext eq.1 eq.2

/-- The two holdings, the initial digest and the selected final digest are
available in that order. Their wire bounds persist to the point where the
changed-cell count is emitted, even when the second data call was skipped. -/
theorem ImagesW.bound_of_stages {h h' : Holds} {d d' : DW} {count : Wire}
    {m₁ m₂ m₃ m₄ : Nat}
    (before : h.Bound m₁) (after : h'.Bound m₂) (initial : d.Lt m₃) (final : d'.Lt m₄)
    (h12 : m₁ ≤ m₂) (h23 : m₂ ≤ m₃) (h34 : m₃ ≤ m₄) (last : m₄ ≤ n)
    (counted : count.id < n) :
    (ImagesW.mk h h' d d' count).Bound n := by
  have m3 := Nat.le_trans h34 last
  have m2 := Nat.le_trans h23 m3
  exact ⟨before.mono (Nat.le_trans h12 m2), after.mono m2, initial.mono m3,
    final.mono last, counted⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem checkImages_bwp (hs : IsComp H Q sponge)
    (head : Provides CallOk 27 1 (DataHeadOk mem))
    {w : AccountW} {a : AccessW} {i p : Word} {cs : List Word} {v : AccountView}
    (bw : w.Bound n) (hw : w.Reads mem V p cs v) (ba : a.Bound n) (ha : a.Reads V v)
    (rd : AccountRead mem Program i p cs v) (access : AccountAccess Curve v) :
    SemBWP mem sponge CallOk V g true n es (checkImagesW w a)
      (fun x m _ => n ≤ m ∧ x.Bound m ∧ AccountDataOk H Q mem v (x.val V) ∧
        V x.counted.id = cs.getD 9 0#64 + w64 (differentCells mem v.cells v.span)) := by
  obtain ⟨_,_,_,bk,_,bc,bm,_,_,bz,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := bw
  obtain ⟨_,_,_,_⟩ := ba
  obtain ⟨same,own,gone,ours⟩ := ha
  unfold checkImagesW k
  dsimp only
  refine bwp_withGuard_bind (by wlt) fun g' m s le _ => ?_
  refine (tokenData_bwp (cells := w.cells) (by omega) (by omega) hw.z [0,1,2,3,4,5,13,14,8]).weaken ?_
  intro d _ _ _ ⟨_,hd⟩
  rw [Bool.true_and,ours,maskOf_getLsbD_zero,hw.cells] at hd
  have vd (j : Nat) : (V (d.getD j (w.z,w.z)).1.id,V (d.getD j (w.z,w.z)).2.id) =
      (amountWords mem v.cells v.ours).getD j (0#64,0#64) := (hd j).2.2
  bstep there eth
  bstep sameT esT
  bstep ours' eo'
  have ours'Eq : V ours'.id = maskOf v.ours' := by
    rw [eo',esT,ours,same,eth,gone,maskOf_not_eq,maskOf_and,maskOf_and]; rfl
  refine (holds_bwp hs (zeroDLt (by wlt)) (bk.mono (by omega)) (by wlt) (by wlt)
    _ (fun j => Nat.lt_of_lt_of_le (hd j).1 (by omega)) (zeroDV hw.z) ours).step ?_
  intro h _ _ _ ⟨_,bh,hold⟩
  refine (holds_bwp hs (zeroDLt (by wlt)) (bk.mono (by omega)) (by wlt) (by wlt)
    _ (fun j => Nat.lt_of_lt_of_le (hd j).2.1 (by omega)) (zeroDV hw.z) ours'Eq).step ?_
  intro h' _ _ _ ⟨_,bh',hold'⟩
  have ld : (fun j => V (d.getD j (w.z,w.z)).1.id) =
      (fun j => ((amountWords mem v.cells v.ours).getD j (0#64,0#64)).1) :=
    funext fun j => congrArg Prod.fst (vd j)
  have rd' : (fun j => V (d.getD j (w.z,w.z)).2.id) =
      (fun j => ((amountWords mem v.cells v.ours).getD j (0#64,0#64)).2) :=
    funext fun j => congrArg Prod.snd (vd j)
  rw [hw.key,hw.len,ld] at hold
  rw [hw.key,hw.len',rd'] at hold'
  bstep id27 e27
  bfrag accKind_bwp (came := w.came) (gone := ⟨w.z.id⟩) false (by wlt) (by wlt)
    (by wlt) (bh.mono (by omega)) hw.one with kind eKind
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (Below.cons (by wlt) .nil)).step ?_
  intro r _ _ _ ⟨_,_,call,_⟩
  have oldOk := head _ (call rfl) rfl e27 rfl
  change DataHeadOk mem (V w.cells.id) (V kind.id) [V w.mark.id] (V r.id) at oldOk
  change V kind.id = kindBits false ((V w.came.id).getLsbD 0) (h.val V)
    ((V w.z.id).getLsbD 0) at eKind
  rw [hw.cells,hw.mark,eKind,hw.came,maskOf_getLsbD_zero,hw.z] at oldOk
  change DataHeadOk mem v.cells (kindBits false v.came (h.val V) false) [v.mark] (V r.id) at oldOk
  accRead ptr c old
  refine (readD_bwp (by wlt)).step ?_
  intro dg _ _ _ ⟨_,bg,edig⟩
  have dig := edig rfl
  rw [old.1] at dig
  bstep lenEq el
  bstep sameH esh
  bone (wp_isZeroW (by wlt)) with c0 ec0
  bstep still es
  bstep notStill ens
  bstep changed ech
  have changedEq : V changed.id = maskOf (v.changed (mem (V r.id)).2) := by
    rw [ech,ens,es,ec0,old.2,esh,el,hw.len,hw.len',same,gone,maskOf_and,maskOf_and,
      maskOf_not_eq,maskOf_or_maskOf]; rfl
  refine bwp_withGuard_bind (by wlt) fun g'' m' s' le' _ => ?_
  bstep id27' e27'
  bfrag accKind_bwp (came := w.came) (gone := a.gone) true (by wlt) (by wlt)
    (by wlt) (bh'.mono (by omega)) hw.one with kind' eKind'
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (Below.cons (by wlt) .nil)).step ?_
  intro r' _ _ _ ⟨_,_,call',_⟩
  refine (bwp_consReadW (by wlt)).step ?_
  intro ⟨ptr',c'⟩ _ _ _ ⟨_,bp',bc',new,_⟩
  dsimp only [W.toConsPtr] at bp' bc' new ⊢
  refine (readD_bwp bp').step ?_
  intro dg' _ _ _ ⟨_,bg',edig'⟩
  refine .pure fun _ _ _ => ?_
  dsimp only
  refine (muxD_bwp (by wlt) bg' (bg.mono (by omega))).step ?_
  intro out _ _ _ ⟨_,bout,eout⟩
  rw [changedEq,maskOf_getLsbD_zero] at eout
  have newOk (yes : v.changed (mem (V r.id)).2 = true) :
      DataHeadOk mem v.cells (kindBits true v.came (h'.val V) v.gone) [v.mark] (V r'.id) ∧
        out.v V = recAt mem (mem (V r'.id)).1 ∧ V c'.id = (mem (V r'.id)).2 := by
    have ht : (true && (V changed.id).getLsbD 0) = true := by rw [changedEq,maskOf_getLsbD_zero,yes] <;> rfl
    have ok := head _ (call' ht) rfl e27' rfl
    change DataHeadOk mem (V w.cells.id) (V kind'.id) [V w.mark.id] (V r'.id) at ok
    rw [hw.cells,hw.mark,eKind',hw.came,gone,maskOf_getLsbD_zero,maskOf_getLsbD_zero] at ok
    exact ⟨ok,by rw [eout,ite_eq_left yes,edig' ht,(new ht).1],(new ht).2⟩
  bstep nonOwner eno
  bstep eqLen eel
  bstep sameFields esf
  bfrag bwp_sameDW (bg.mono (by omega)) (bout.mono (by omega)) with sameDg esd
  bstep preserved epr
  accImp unchanged
  bstep notOwn no
  have amt := bh.2.2.2
  have amt' := bh'.2.2.2
  bstep sameA sameEq
  accImp amount
  bstep lt elt
  bstep selected esel
  bstep counted ecnt
  refine .pure fun _ _ _ => ⟨by omega,
    ImagesW.bound_of_stages bh bh' bg bout (by omega) (by omega) (by omega) (by omega) (by wlt),
    ⟨hold,hold',⟨_,oldOk,dig,fun yes => ⟨_,(newOk yes).1,(newOk yes).2.1⟩,fun no => ?_⟩,?_,?_⟩,?_⟩
  · change out.v V = dg.v V
    rw [eout,ite_eq_right (by simp [no])]
  · simpa only [ImagesW.val,eno,own,epr,esf,eel,hw.len,hw.len',same,esd,maskOf_not_eq,maskOf_and,
      maskOf_getLsbD_zero,Bool.not_eq_true',Bool.and_eq_true,decide_eq_true_eq] using unchanged
  · simpa only [ImagesW.val,Holds.val,no,own,sameEq,maskOf_not_eq,maskOf_getLsbD_zero,Bool.not_eq_true',
      decide_eq_true_eq] using amount
  · change V counted.id = _
    have eq := countLonger rd access (h' := h'.val V) (c' := V c'.id) oldOk
      (fun yes => ⟨_,(newOk yes).1,(newOk yes).2.2⟩)
    simp only [ecnt,hw.differ,esel,elt,hw.len,hw.len',maskOf_getLsbD_zero,decide_eq_true_eq,
      old.2,BitVec.add_assoc,eq]

#assert_std_axioms ImagesW.bound_of_stages checkImages_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
