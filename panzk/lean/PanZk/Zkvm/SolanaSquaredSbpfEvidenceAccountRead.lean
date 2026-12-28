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

/-- Loop invariant for the first eleven cells. -/
theorem headerLoop_bwp {c cnt : Wire} (bc : c.id < n) (bt : cnt.id < n) :
    SemBWP mem sponge CallOk V g true n es
      (forIn (List.range 11) (([],[],cnt) : Words × Words × Wire) fun j a => do
        let (x,y) ← consReadW (← atCell c j).toConsPtr
        let d ← a.2.2 -w ⟨(← neZeroW (← xorW x y)).id⟩
        pure (ForInStep.yield (a.1 ++ [x], a.2.1 ++ [y],d)))
      (fun r m _ => n ≤ m ∧ Below r.1 m ∧ Below r.2.1 m ∧ r.2.2.id < m ∧
        vs V r.1 = accountHeader mem (V c.id) false ∧ vs V r.2.1 = accountHeader mem (V c.id) true ∧
        V r.2.2.id = V cnt.id + w64 (differentCells mem (V c.id) 11)) := by
  let I := fun (pre : List Nat) (r : Words × Words × Wire) (m : Nat) =>
    n ≤ m ∧ Below r.1 m ∧ Below r.2.1 m ∧ r.2.2.id < m ∧
    vs V r.1 = pre.map (fun i => (mem (V c.id + w64 i)).1) ∧
    vs V r.2.1 = pre.map (fun i => (mem (V c.id + w64 i)).2) ∧
    V r.2.2.id = V cnt.id + w64 (pre.filter (cellDiff mem (V c.id))).length
  refine (KvLeg.bwp_forIn_list _ _ I [] ([],[],cnt)
    ⟨Nat.le_refl _,.nil,.nil,bt,rfl,rfl,by simp [w64]⟩ ?_).weaken ?_
  · intro pre j post acc m s _ h
    obtain ⟨le,bb,ba,bd,eb,ea,ed⟩ := h
    refine (SemBWP.of_semWP (wp_addKW (Nat.lt_of_lt_of_le bc le))).step ?_
    intro p _ _ _ ⟨_,bp,_,ep⟩
    refine (bwp_consReadW (p := p.toConsPtr) bp).step ?_
    intro ⟨x,y⟩ _ _ _ ⟨_,bx,by',pair,_⟩
    obtain ⟨ex,ey⟩ := pair rfl
    dsimp only [W.toConsPtr] at bx by' ex ey ⊢
    rw [ep] at ex ey
    bone (wp_xorW bx by') with a e
    bstep b f
    bstep d hd
    refine .pure fun _ _ _ => ⟨by omega, by omega,
      belowJoin (bb.mono (by omega)) (.cons (by omega) .nil),
      belowJoin (ba.mono (by omega)) (.cons (by omega) .nil), by wlt, ?_, ?_, ?_⟩
    · change vs V (acc.1 ++ [x]) = _
      rw [show vs V (acc.1 ++ [x]) = vs V acc.1 ++ [V x.id] from List.map_append,
        eb,ex,List.map_append]; rfl
    · change vs V (acc.2.1 ++ [y]) = _
      rw [show vs V (acc.2.1 ++ [y]) = vs V acc.2.1 ++ [V y.id] from List.map_append,
        ea,ey,List.map_append]; rfl
    · have eq : V b.id = maskOf (cellDiff mem (V c.id) j) := by
        rw [f,e,ex,ey,BitVec.xor_comm]
        simp only [cellDiff,ne_eq,BitVec.xor_eq_zero_iff,w64] <;> rfl
      change V d.id = _
      dsimp only at hd
      rw [hd,ed,eq,countBit,BitVec.add_assoc,List.filter_append,List.length_append,
        MlDsaBook.w64_add,List.filter_cons]
      cases cellDiff mem (V c.id) j <;> rfl
  · intro r _ _ _ ⟨_,h⟩
    exact h

theorem accountBridge_bwp : SemBWP mem sponge CallOk V g gVal n es bridgeId
    (fun d m _ => n ≤ m ∧ d.Lt m ∧ d.v V = bridgeIdSpec) := by
  unfold bridgeId
  refine (bwp_literal _).step ?_
  intro l _ _ _ ⟨le,b,_,e⟩
  have h : 4 ≤ l.2.length := by rw [vsSize e]; decide
  exact .pure fun _ _ _ => ⟨le,headD_lt' b h,by rw [headD_v' (V := V) h,e]; rfl⟩

theorem openAccount_bwp (program : Provides CallOk 34 4 Program)
    {i p : Word} {cs : List Word} (ei : V 0 = i) (ep : V 1 = p)
    (hv : ∀ j < 12, V (2+j) = cs.getD j 0#64) :
    SemBWP mem sponge CallOk V ⟨14⟩ true 15 es openAccountW
      (fun w m _ => 15 ≤ m ∧ w.Bound m ∧ ∃ v,
        AccountRead mem Program i p cs v ∧ w.Reads mem V p cs v) := by
  unfold openAccountW k atCell
  mstep iW vi
  mstep pW vp
  mstep moreW moreEq
  mstep cnt vc
  mstep invokedPtr vptr
  replace ei := vi.trans ei
  replace ep := vp.trans ep
  refine (readD_bwp (by wlt)).step ?_
  intro inv _ _ _ ⟨_,bi,invEq⟩
  mstep hereW ehw
  bstep isHere ehere
  rw [ehw,hv 11 (by decide)] at ehere
  bstep z ez
  bstep one eo
  bstep mp emp
  accRead msg m1 hm
  bstep kp ekp
  accRead keys k1 hk
  accRead m0 head hh
  bstep r16 er16
  bstep c1 ec1
  bstep ro ero
  bstep r24 er24
  bstep c2 ec2
  bstep num en
  refine (bwp_keyAt rfl (by wlt) (by wlt)).step ?_
  intro key _ _ _ ⟨_,bk,ek⟩
  bstep off eoff
  bstep ptr ept
  accRead cells x0 hcells
  bstep cp ecp
  accRead mark cameW hmark
  bstep np enp
  accRead node root hnode
  bstep laterPtr ep3
  accRead later discard hlater
  bstep came ecame
  refine (headerLoop_bwp (by wlt) (by wlt)).step ?_
  intro ⟨b,a,diff⟩ _ _ _ ⟨_,bb,ba,bd,eb,ea,ed⟩
  dsimp only at bb ba bd eb ea ed ⊢
  have lb : b.length = 11 := by rw [vsSize eb]; simp [accountHeader]
  have la : a.length = 11 := by rw [vsSize ea]; simp [accountHeader]
  refine (sameD_bwp (headD_lt' (drop_lt bb 1) (by simp [lb])) (bk.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_,address⟩
  refine accountBridge_bwp.step ?_
  intro bridge _ _ _ ⟨_,bbr,ebr⟩
  bstep rid erid
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (keyBelow (bk.mono (by omega)))).step ?_
  intro name _ _ _ ⟨_,_,call,_⟩
  have lookup := program _ (call rfl) rfl erid rfl
  bstep found ef
  bfrag bwp_sameDW (bk.mono (by omega)) (zeroDLt (by wlt)) with system esys
  bfrag bwp_sameDW (bk.mono (by omega)) (bbr.mono (by omega)) with isBridge ebr'
  bstep special esp
  bstep isProgram eprog
  bone (wp_isZeroW (by wlt)) with payer epay
  bstep pos epos
  bstep beforeRO ebr0
  bstep writable ew
  bstep ff eff
  bfrag accBit_bwp 8 (by wlt) (by wlt) eo with b8 e8
  bone (wp_xorW (by wlt) (by wlt)) with f8 ef8
  bfrag accBit_bwp 16 (by wlt) (by wlt) eo with b16 e16
  bfrag accBit_bwp 24 (by wlt) (by wlt) eo with b24 e24
  bone (wp_xorW (by wlt) (by wlt)) with f24 ef24
  bone (wp_xorW (by wlt) (by wlt)) with flags eflags
  refine (SemBWP.of_semWP (wp_requireEqW (idx_lt (bb.mono (by omega)) (by omega) 0) (by wlt))).step ?_
  intro _ j _ _ ⟨_,_,eq⟩
  let v : AccountView := ⟨i,V num.id,V ro.id,key.v V,inv.v V,V cells.id,V mark.id,
    (V cameW.id).getLsbD 0,V root.id,V name.id,vs V b,vs V a,decide (cs.getD 11 0#64 ≠ 0#64)⟩
  have eprog' : V isProgram.id = maskOf v.program := by
    rw [eprog,ef,esp,esys,zeroDV ez,ebr',ebr,maskOf_or_maskOf,maskOf_or_maskOf]; rfl
  have epay' : V payer.id = maskOf v.payer := by rw [epay,ei]; rfl
  have ew' : V writable.id = maskOf v.writable := by
    rw [ew,epay',ebr0,epos,ei,maskOf_or_maskOf]; rfl
  have hlb : 4 ≤ (b.drop 5).length := by simp [lb]
  have hla : 4 ≤ (a.drop 5).length := by simp [la]
  have vd (xs : Words) (k : Nat) : vs V (xs.drop k) = (vs V xs).drop k := List.map_drop ..
  have hptr : V ptr.id = (mem (p + 3#64)).1 + (i <<< 2) := by
    rw [ept,eoff,hk.1,ekp,ep,ei]; rfl
  have hmsg : V msg.id = (mem (p + 2#64)).1 := by rw [hm.1,emp,ep]
  have eiv := invEq rfl
  rw [vptr,hv 10 (by decide)] at eiv
  have hd := hv 9 (by decide)
  rw [vc,hd] at ed
  refine .pure fun _ _ _ => ⟨by omega,
    ⟨by wlt,by wlt,by wlt,bk.mono (by omega),bi.mono (by omega),by wlt,by wlt,by wlt,
     by wlt,by wlt,by wlt,bbr.mono (by omega),by wlt,by wlt,by wlt,
     headD_lt' (drop_lt (bb.mono (by omega)) _) hlb,headD_lt' (drop_lt (ba.mono (by omega)) _) hla,
     idx_lt (bb.mono (by omega)) (by omega) _,idx_lt (ba.mono (by omega)) (by omega) _,
     idx_lt (bb.mono (by omega)) (by omega) _,idx_lt (ba.mono (by omega)) (by omega) _,by wlt,by wlt,by wlt⟩,
    v, ⟨rfl,?_,?_,?_,eiv,?_,eb,ea,?_,?_,rfl⟩,
    ⟨ei,ep,rfl,rfl,rfl,rfl,rfl,ecame,rfl,ez,eo,ebr,eprog',epay',ew',?_,?_,
      idx_v (V := V) (i := 9) b (by omega),idx_v (V := V) (i := 9) a (by omega),idx_v (V := V) (i := 10) b (by omega),idx_v (V := V) (i := 10) a (by omega),ed,ehere,moreEq.trans (hv 8 (by decide))⟩⟩
  · dsimp only [v]; rw [en,er24,ec2,hh.2,hmsg]; rfl
  · dsimp only [v]; rw [ero,er16,ec1,hh.2,hmsg]; rfl
  · dsimp only [v]; rw [ek,hmsg,ei]
  · dsimp only [v]
    dsimp only at lookup
    rw [hnode.1,enp,hlater.1,ep3,hptr] at lookup
    rw [← hptr]
    exact ⟨hcells.1,by rw [hmark.1,ecp],by rw [hmark.2,ecp],by rw [hnode.2,enp],
      by rw [hptr]; exact lookup⟩
  · have h := address rfl
    rw [headD_v' (V := V) (l := b.drop 1) (by simp [lb]),vd] at h
    exact h
  · have h := eq rfl
    rw [idx_v (V := V) (i := 0) b (by omega),eflags,ef8,eff,e8,ef24,e16,e24,epay',ew',eprog',
      maskOf_getLsbD_zero,maskOf_getLsbD_zero,maskOf_getLsbD_zero] at h
    exact h
  · rw [headD_v' (V := V) hlb,vd]; rfl
  · rw [headD_v' (V := V) hla,vd]; rfl

#assert_std_axioms headerLoop_bwp openAccount_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
