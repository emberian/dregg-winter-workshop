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


theorem token2022_bwp : SemBWP mem sponge CallOk V g true n es token2022Id
    (fun x j _ => n ≤ j ∧ x.Lt j ∧ x.v V = token2022Spec) := by
  unfold token2022Id k
  bstep a ea
  bstep b eb
  bstep c ec
  bstep d ed
  exact .pure fun _ _ _ => ⟨by omega, by dlt, by simp [DW.v,ea,eb,ec,ed,token2022Spec]⟩

theorem rent_bwp {x : Wire} (bx : x.id < n) : SemBWP mem sponge CallOk V g true n es (timesRent x)
    (fun r j _ => n ≤ j ∧ r.id < j ∧ V r.id = rentWord (V x.id)) := by
  unfold timesRent
  bstep a ea
  bstep b eb
  bstep c ec
  bstep d ed
  bstep e ee
  refine (SemBWP.of_semWP (wp_addW (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_,bnd,_,eq⟩
  exact ⟨by omega,bnd,by rw [eq,ed,eb,ea,ec,ee]; rfl⟩

macro "accTrap " h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_trapWhenW (by wlt))).step ?_
  intro _ _ _ _ ⟨_,_, $h⟩
  replace $h := guard_true $h))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkAccess_bwp (wallet : Provides CallOk 39 4 Curve) {w : AccountW}
    {p : Word} {cs : List Word} {v : AccountView} (bound : w.Bound n) (h : w.Reads mem V p cs v) :
    SemBWP mem sponge CallOk V g true n es (checkAccessW w)
      (fun a m _ => n ≤ m ∧ a.Bound m ∧ a.Reads V v ∧ AccountAccess Curve v) := by
  obtain ⟨_,_,_,bk,bi,_,_,_,_,bz,_,bb,_,_,_,bo,bo',_,_,_,_,_,_,_⟩ := bound
  unfold checkAccessW k atCell
  dsimp only
  bstep b57 e57
  bstep check1 bal
  bstep b57' e57'
  bstep check2 bal'
  bstep b23 e23
  bstep check3 len
  bstep lmax elmax
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_,_,growth⟩
  bfrag bwp_sameDW (bo.mono (by omega)) (bo'.mono (by omega)) with same esame
  bfrag bwp_sameDW (bo.mono (by omega)) (bi.mono (by omega)) with invoked einv
  bstep own eown
  bfrag bwp_sameDW (bo.mono (by omega)) (zeroDLt (by wlt)) with unowned eu
  bone (wp_isZeroW (by wlt)) with l0 el0
  bstep empty eempty
  bfrag bwp_sameDW (bo'.mono (by omega)) (zeroDLt (by wlt)) with unowned' eu'
  bone (wp_isZeroW (by wlt)) with l0' el0'
  bstep empty' eempty'
  bstep ordinary eord
  accImp signer
  bstep two etwo
  bfrag bwp_sameDW (bo.mono (by omega)) (by dlt) with loader eloader
  bstep hasOne em
  bstep prog1 ep1
  bone (wp_isZeroW (by wlt)) with zl ezl
  bstep prog2 ep2
  accImp loaderOK
  bstep equalLam eql
  bstep staticProg eprog
  accImp executable
  accImp payer
  bstep bare0 eb0
  bstep notCame enc
  bstep local0 eLocal
  bstep away eAway
  bstep bare eb
  have evs : V same.id = maskOf v.same := by rw [esame,h.owner,h.owner']; rfl
  have evo : V own.id = maskOf v.own := by
    rw [eown,einv,h.owner,h.invoked,h.writable,maskOf_and]; rfl
  have ev0 : V empty.id = maskOf v.empty := by
    rw [eempty,eu,zeroDV h.z,h.owner,el0,h.len,maskOf_and]; rfl
  have ev0' : V empty'.id = maskOf v.empty' := by
    rw [eempty',eu',zeroDV h.z,h.owner',el0',h.len',maskOf_and]; rfl
  have evord : V ordinary.id = maskOf (!v.program) := by rw [eord,h.program,maskOf_not_eq]
  have evb : (V bare.id).getLsbD 0 = (((!v.program && v.empty) && !v.came) && !v.here) := by
    rw [eb,eLocal,eb0,evord,ev0,enc,h.came,eAway,h.here,maskOf_not_eq,maskOf_not_eq,
      maskOf_and,maskOf_and,maskOf_and,maskOf_getLsbD_zero]
  refine bwp_withGuard_bind (by wlt) fun g' _ _ _ _ => ?_
  bstep rid erid
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (keyBelow (bk.mono (by omega)))).weaken ?_
  intro answer _ _ _ ⟨_,_,call,_⟩
  have walletOK : (((!v.program && v.empty) && !v.came) && !v.here) = true →
      ∃ ret, Curve v.root 0#64 v.key.words ret := by
    intro hg
    have r := wallet _ (call (by rw [evb,hg]; rfl)) rfl erid rfl
    change Curve (V w.root.id) (V w.z.id) (w.key.v V).words (V answer.id) at r
    rw [h.root,h.z,h.key] at r
    exact ⟨_,r⟩
  bstep readonly ero
  bstep eqLam erol
  accImp readOnly
  bstep other eother
  bone (wp_leW (by wlt) (by wlt)) with pays epays
  bstep intact eint
  accImp nonOwner
  bstep either ee
  bstep must ownerOK
  refine bwp_tokenId.step ?_
  intro token _ _ _ ⟨_,bt,et⟩
  refine (bwp_literal _).step ?_
  intro lit _ _ _ ⟨_,bl,_,vl⟩
  have ll : 4 ≤ lit.2.length := by rw [vsSize vl]; decide
  have belowEq : (headD lit.2).v V = belowSpec := by rw [headD_v' (V := V) ll,vl]; rfl
  bfrag bwp_sameDW (bo.mono (by omega)) (bt.mono (by omega)) with isT eiT
  refine token2022_bwp.step ?_
  intro id22 _ _ _ ⟨_,b22,e22⟩
  bfrag bwp_sameDW (bo.mono (by omega)) (b22.mono (by omega)) with is22 ei22
  bstep anyT eaT
  bstep cameT ecT
  bstep reassigned era
  bstep bad ebad
  accTrap keepsToken
  bstep keeps ekeeps
  bfrag bwp_sameDW (bo'.mono (by omega)) (bb.mono (by omega)) with bridge ebridge
  bfrag bwp_sameDW (bo'.mono (by omega)) ((headD_lt' bl ll).mono (by omega)) with below ebelow
  bstep protected_ eprot
  bstep stays estays
  bone (wp_isZeroW (by wlt)) with zeroLam ezero
  bstep notStays enst
  bstep closed eclosed
  bstep gone egone
  bone (wp_leW (by wlt) (by wlt)) with shrink eshrink
  accImp closing
  bstep bytes ebytes
  bfrag rent_bwp (by wlt) with rent erent
  bone (wp_leW (by wlt) (by wlt)) with covers ecovers
  bstep sameLen esl
  bone (wp_leW (by wlt) (by wlt)) with nopay enop
  bstep unchanged eunch
  bstep keepsRent ekr
  bstep ownHere eoh
  bstep rentDue erd
  bstep exempt eex
  bstep rentOK eok
  accImp rentCheck
  bstep nc enc'
  bstep tok0 et0
  bstep ours eours
  refine token2022_bwp.step ?_
  intro id' _ _ _ ⟨_,bt',et'⟩
  bfrag bwp_sameDW (bo.mono (by omega)) (bt'.mono (by omega)) with alt ealt
  bstep notGuest eng
  bstep reject erej
  accTrap token2022
  have evT : V isT.id = maskOf v.isToken := by rw [eiT,h.owner,et]; rfl
  have evT' : V anyT.id = maskOf (v.isToken || v.is2022) := by
    rw [eaT,evT,ei22,h.owner,e22,maskOf_or_maskOf]; rfl
  have evSt : V stays.id = maskOf v.stays := by
    rw [estays,ekeeps,evT',evs,eprot,ebridge,h.bridge,ebelow,belowEq,h.owner',
      maskOf_and,maskOf_or_maskOf,maskOf_or_maskOf]; rfl
  have evG : V gone.id = maskOf v.gone := by
    rw [egone,eclosed,ezero,h.lam',enst,evSt,evord,maskOf_not_eq,maskOf_and,maskOf_and]; rfl
  have evO : V ours.id = maskOf v.ours := by
    rw [eours,et0,enc',h.came,evT,evord,maskOf_not_eq,maskOf_and,maskOf_and]; rfl
  rw [e57,h.lam] at bal
  rw [e57',h.lam'] at bal'
  rw [e23,h.len] at len
  have lenB : v.len.toNat < 2^23 := len
  have growthB := growth rfl
  rw [elmax,h.len,h.len',BitVec.toNat_add,BitVec.toNat_ofNat] at growthB
  have twoEq : (⟨two,two,two,two⟩ : DW).v V = programOwner := by simp only [DW.v,etwo]; rfl
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt,by wlt,by wlt,by wlt⟩, ⟨evs,evo,evG,evO⟩,
    ⟨bal,bal',lenB,by omega,?_,?_,?_,?_,walletOK,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simpa only [h.payer,evord,maskOf_getLsbD_zero,Bool.not_eq_true'] using signer
  · simpa only [h.program,ep2,ep1,eloader,h.owner,twoEq,em,h.lam,h.one,ezl,h.len,
      maskOf_and,maskOf_getLsbD_zero,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using loaderOK
  · simpa only [h.program,eprog,evs,eql,h.lam,h.lam',maskOf_and,
      maskOf_getLsbD_zero,Bool.and_eq_true,decide_eq_true_eq] using executable
  · simpa only [h.payer,ev0,maskOf_getLsbD_zero] using payer
  · simpa only [ero,h.writable,erol,h.lam,h.lam',maskOf_not_eq,maskOf_getLsbD_zero,
      Bool.not_eq_true',decide_eq_true_eq] using readOnly
  · simpa only [eother,evo,eint,evs,epays,h.lam,h.lam',maskOf_not_eq,maskOf_and,
      maskOf_getLsbD_zero,Bool.not_eq_true',Bool.and_eq_true,decide_eq_true_eq] using nonOwner
  · simpa only [ee,evs,ev0',maskOf_or_maskOf,maskOf_getLsbD_zero] using ownerOK
  · simpa only [ebad,ecT,h.came,evT',era,evs,maskOf_not_eq,maskOf_and,
      maskOf_getLsbD_zero] using keepsToken
  · simpa only [evG,eshrink,h.len',h.len,maskOf_getLsbD_zero,decide_eq_true_eq] using closing
  · simp only [erd,eoh,evo,h.here,h.came,eok,eex,ev0',evG,ekr,ecovers,erent,ebytes,eunch,esl,enop,h.len,
      h.len',h.lam,h.lam',maskOf_and,maskOf_or_maskOf,maskOf_getLsbD_zero] at rentCheck
    intro hc
    simpa only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] using rentCheck hc
  · simpa only [AccountView.is2022,erej,ealt,h.owner,et',eng,h.came,maskOf_not_eq,maskOf_and,
      maskOf_getLsbD_zero] using token2022

#assert_std_axioms checkAccess_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
