-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountWires
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceBind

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

set_option maxHeartbeats 850000 in
set_option maxRecDepth 10000 in
/-- All effects, including guarded reads and calls, in emission order. -/
theorem account_stages :
    account = (do
      let w ← openAccountW
      let a ← checkAccessW w
      let x ← checkImagesW w a
      finishAccountW w x) := by
  unfold account openAccountW checkAccessW checkImagesW finishAccountW accBit
  -- Compare matching reads before pushing a continuation through a nested
  -- bind. The local flag and kind expressions have binds on both sides.
  repeat
    first
    | (with_reducible refine BindProof.pairEq ?_)
      intro x y
    | (with_reducible refine BindProof.bindEq ?_)
      intro x
    | with_reducible refine BindProof.pushBind ?_
    | with_reducible refine BindProof.pushPure ?_
  try with_reducible rfl

set_option maxHeartbeats 760000 in
set_option maxRecDepth 8192 in
theorem finishAccount_bwp (hs : IsComp H Q sponge)
    (ih : Provides CallOk 31 12 (AccountOk H Q mem Program Curve))
    {w : AccountW} {x : ImagesW} {i p : Word} {cs : List Word} {v : AccountView}
    (start : 15 ≤ n) (hv : ∀ j < 12, V (2+j) = cs.getD j 0#64)
    (bw : w.Bound n) (hw : w.Reads mem V p cs v) (bx : x.Bound n)
    (rd : AccountRead mem Program i p cs v) (access : AccountAccess Curve v)
    (data : AccountDataOk H Q mem v (x.val V))
    (count : V x.counted.id = cs.getD 9 0#64 + w64 (differentCells mem v.cells v.span)) :
    SemBWP mem sponge CallOk V g true n es (finishAccountW w x)
      (fun r _ _ => AccountOk H Q mem Program Curve i p cs (V r.id)) := by
  obtain ⟨_,_,_,bk,_,_,_,_,_,bz,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := bw
  obtain ⟨bh,bh',bd,bd',bc⟩ := bx
  have tx0 : (dwAt 2).v V = dgAt cs 0 :=
    Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide))
  have claim0 : (dwAt 6).v V = dgAt cs 4 :=
    Dg.ext (hv 4 (by decide)) (hv 5 (by decide)) (hv 6 (by decide)) (hv 7 (by decide))
  have zero := zeroDV hw.z
  unfold finishAccountW k atCell
  dsimp only
  bstep fee efe
  bstep paid epa
  bstep before eb
  have beforeEq : V before.id = v.before := by
    rw [eb,epa,efe,hw.lam,hw.payer,hw.z,maskOf_getLsbD_zero]; rfl
  refine (leafOf_bwp hs (zeroDLt (by wlt)) (bk.mono (by omega)) (bd.mono (by omega))
    (bh.mono (by omega)) (by wlt) zero).step ?_
  intro left _ _ _ ⟨_,bl,hleft⟩
  refine (leafOf_bwp hs (zeroDLt (by wlt)) (bk.mono (by omega)) (bd'.mono (by omega))
    (bh'.mono (by omega)) (by wlt) zero).step ?_
  intro right _ _ _ ⟨_,br,hright⟩
  dsimp only at hleft hright
  rw [hw.key,beforeEq] at hleft
  rw [hw.key,hw.lam'] at hright
  refine (chainM_bwp hs _ (zeroDLt (by wlt)) (by dall)).step ?_
  intro pair _ _ _ ⟨_,bp,hpair⟩
  have pairOk := hpair rfl
  simp only [List.map_cons,List.map_nil,hleft.1,hright.1,zero] at pairOk
  bstep six esix
  refine (hashD_bwp hs (dwAt_lt (by omega)) (bk.mono (by omega))).step ?_
  intro t _ _ _ ⟨_,bt,tq⟩
  have txq := tq rfl
  rw [tx0,hw.key] at txq
  refine (muxD_bwp (by wlt) (dwAt_lt (by omega)) bt).step ?_
  intro tx _ _ _ ⟨_,btx,etx⟩
  refine (chainM_bwp hs _ (dwAt_lt (by omega)) (by dall)).step ?_
  intro u _ _ _ ⟨_,bu,uq⟩
  have claimq := uq rfl
  have etag : (⟨six,w.z,w.z,w.z⟩ : DW).v V = ⟨6#64,0#64,0#64,0#64⟩ := by
    simp only [DW.v,esix,hw.z]
  simp only [List.map_cons,List.map_nil,etag,pairOk.1,claim0] at claimq
  refine (muxD_bwp (by wlt) (dwAt_lt (by omega)) bu).step ?_
  intro claim _ _ _ ⟨_,bcl,ecl⟩
  bstep sum esum
  bstep lost elost
  bstep next enext
  bstep more emore
  bstep rid erid
  mstep ptr vptr
  mstep flag vf
  let r : AccountAccum := ⟨tx.v V,claim.v V,V lost.id,V x.counted.id⟩
  have hashes : AccountHashes H Q mem cs v (x.val V) r := by
    rw [hw.program,maskOf_getLsbD_zero,tx0,txq.1] at etx
    rw [hw.program,maskOf_getLsbD_zero,claim0,claimq.1] at ecl
    rw [esum,hw.delta,hw.lam,hw.lam'] at elost
    exact ⟨hleft.2,hright.2,pairOk.2,txq.2,claimq.2,etx,ecl,elost,count⟩
  rw [hw.i,rd.index] at enext
  have cond : (V more.id).getLsbD 0 = decide ((i + 1#64).toNat < v.n.toNat) := by
    rw [emore,enext,hw.n,maskOf_getLsbD_zero]
  refine accountIf (P := AccountOk H Q mem Program Curve i p cs) (by wlt) ?_ ?_
  · intro g' m s le
    refine (bwp_callNextW (by wlt) (by wlt) (by wlt)
      (belowJoin (belowJoin (keyBelow (btx.mono (by omega))) (keyBelow (bcl.mono (by omega))))
        (.cons (by wlt) (.cons (by wlt) (.cons (by wlt) (.cons (by wlt) .nil)))))).weaken ?_
    intro o j _ _ ⟨_,bo,call,_⟩
    refine ⟨by omega,bo,fun ht => .more rd access data hashes (by simpa only [cond,decide_eq_true_eq] using ht) ?_⟩
    have child := ih _ (call ht) rfl erid (by simp [DW.wires])
    dsimp only at child
    simp only [List.map_append,List.map_cons,List.map_nil,enext,hw.ptr,vptr,vf,hv 10 (by decide),hv 11 (by decide)] at child
    exact child
  · intro g' m s le
    bfrag allocD_bwp (btx.mono (by omega)) with tptr etptr
    bfrag allocD_bwp (bcl.mono (by omega)) with cptr ecptr
    bstep did edid
    bstep sums esums
    bstep result eres
    refine .pure fun _ _ _ => ⟨by omega,by wlt,fun hf =>
      .finish rd access data hashes (by rw [cond,decide_eq_false_iff_not] at hf; exact Nat.le_of_not_lt hf) ?_⟩
    have yes : (!(V more.id).getLsbD 0) = true := by rw [hf]; rfl
    have hr := eres yes
    have hd := edid yes
    unfold AccountAccum.output
    dsimp only [W.fromConsPtr,W.fromHashPtr] at hr hd ⊢
    rw [hr]
    dsimp only
    rw [hd]
    exact ⟨etptr yes,ecptr yes,esums yes⟩

#assert_std_axioms account_stages finishAccount_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
