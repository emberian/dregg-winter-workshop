-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountSpec

/-! The account amounts in the two ledger leaves. The token data fields
are taken from offsets 0..5, 13, 14 and 8 in the appropriate column.
All hash chains include evidence of the actual compression queries. -/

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

variable {H : Comp} {Q : Asked}

theorem leafOf_bwp (hs : IsComp H Q sponge) {zero key digest : DW} {h : Holds} {lam : Wire}
    (bz : zero.Lt n) (bk : key.Lt n) (bd : digest.Lt n) (bh : h.Bound n)
    (bl : lam.id < n) (ez : zero.v V = Dg.zero) :
    SemBWP mem sponge CallOk V g true n es (leafOf zero key digest h lam)
      (fun r m _ => n ≤ m ∧ r.Lt m ∧
        let l := accountLeaf (key.v V) (digest.v V) (h.val V) (V lam.id)
        r.v V = chain H l ∧ ChainIn H Q Dg.zero l) := by
  obtain ⟨_,_,_,_⟩ := bh
  unfold leafOf k
  bstep t3 e3
  bstep t2 e2
  bstep t1 e1
  bstep tag0 e0
  bstep tag et
  refine (chainM_bwp hs _ (bz.mono (by omega)) (by dall)).weaken ?_
  intro r _ _ _ ⟨_,b,eq⟩
  refine ⟨by omega,b,?_⟩
  have e := eq rfl
  have val : (⟨tag,lam,h.asset,h.amount⟩ : DW).v V =
      ⟨if (h.val V).mint then 3#64 else if (h.val V).token then 2#64 else 1#64,
        V lam.id,(h.val V).asset,(h.val V).amount⟩ := by
    simp only [Holds.val,DW.v,et,e0,e3,e2,e1]
    rfl
  simp only [List.map_cons,List.map_nil,ez,val] at e
  exact e

theorem holds_bwp (hs : IsComp H Q sponge) {zero key : DW} {ours : W .mask} {len : Wire}
    (bz : zero.Lt n) (bk : key.Lt n) (bo : ours.id < n) (bl : len.id < n)
    (d : Nat → Wire) (bd : ∀ i, (d i).id < n) (ez : zero.v V = Dg.zero)
    {oursB : Bool} (eo : V ours.id = maskOf oursB) :
    SemBWP mem sponge CallOk V g true n es (holds zero key ours len d)
      (fun r m _ => n ≤ m ∧ r.Bound m ∧
        HoldingOk H Q (key.v V) oursB (V len.id) (fun i => V (d i).id) (r.val V)) := by
  have b0 := bd 0
  have b1 := bd 1
  have b2 := bd 2
  have b3 := bd 3
  have b4 := bd 4
  have b5 := bd 5
  have b6 := bd 6
  have b7 := bd 7
  have b8 := bd 8
  have bza := bz.a
  unfold holds k
  bstep s82 e82
  bstep l82 el82
  bstep mint em
  bstep s165 e165
  bstep l165 el165
  bstep acct ea
  bstep layout el
  refine (bwp_impliesM rfl (by wlt) (by wlt)).step ?_
  intro _ _ _ _ ⟨_,layoutOK⟩
  bstep state esh
  bstep u8 eu8
  bstep st est
  bstep begun eb
  bstep low elo
  bstep u8' eu'
  bstep high ehi
  bstep native en
  bstep active eact
  bone (wp_isZeroW (by wlt)) with noNative enn
  bstep token et
  bstep either ee
  bfrag muxD_bwp (by wlt) (bk.mono (by omega)) (by dlt) with ofKey ekey
  bstep two etwo
  refine (chainM_bwp hs _ (bz.mono (by omega)) (by dall)).step ?_
  intro entry _ _ _ ⟨_,be,hentry⟩
  have eentry := hentry rfl
  have bea := be.a
  bone (wp_isZeroW (by wlt)) with zeroA e0
  bstep shr eShr
  bstep reserved eRes
  bstep isReserved er
  bstep bad1 e1
  bstep bad eBad
  refine (SemBWP.of_semWP (wp_trapWhenW (by wlt))).step ?_
  intro _ _ _ _ ⟨_,_,trap⟩
  bstep lo eL
  bstep hi eH
  bone (wp_xorW (by wlt) (by wlt)) with supply eSupply
  bstep amt eamt
  bstep amount eAmount
  bstep bound eBound
  bstep ignore hbound
  bstep asset eAsset
  have mintEq : V mint.id = maskOf (holdingMint oursB (V len.id)) := by
    rw [em,el82,e82,eo,maskOf_and]; rfl
  have acctEq : V acct.id = maskOf (holdingAccount oursB (V len.id)) := by
    rw [ea,el165,e165,eo,maskOf_and]; rfl
  have tokenEq : V token.id = maskOf (holdingToken oursB (V len.id) (fun i => V (d i).id)) := by
    rw [et,eact,acctEq,eb,est,esh,eu8,enn,en,elo,ehi,eu',maskOf_and,maskOf_and]; rfl
  have eitherEq : V either.id = maskOf ((V token.id).getLsbD 0 || (V mint.id).getLsbD 0) := by
    rw [ee,mintEq,tokenEq,maskOf_getLsbD_zero,maskOf_getLsbD_zero,maskOf_or_maskOf]
  have eza : V zero.a.id = 0#64 := congrArg Dg.a ez
  have name : ofKey.v V = holdingKey (key.v V) ((V mint.id).getLsbD 0) (fun i => V (d i).id) := ekey
  have eh : entry.v V = mintOf H (holdingKey (key.v V) ((V mint.id).getLsbD 0) (fun i => V (d i).id)) ∧
      ChainIn H Q Dg.zero (assetOfL (holdingKey (key.v V) ((V mint.id).getLsbD 0) (fun i => V (d i).id))) := by
    simp only [List.map_cons,List.map_nil,ez,name,show (⟨two,zero.a,zero.a,zero.a⟩ : DW).v V =
      ⟨2#64,0#64,0#64,0#64⟩ by simp [DW.v,etwo,eza]] at eentry
    exact eentry
  have eA := congrArg Dg.a eh.1
  change V entry.a.id = _ at eA
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt,by wlt,by wlt,by wlt⟩,
    ⟨?_,?_,?_,eh.2,?_,?_,?_,?_⟩⟩
  · rwa [el,eo,mintEq,acctEq,maskOf_or_maskOf,maskOf_getLsbD_zero,maskOf_getLsbD_zero] at layoutOK
  · exact (congrArg (fun x : Word => x.getLsbD 0) mintEq).trans (maskOf_getLsbD_zero _)
  · exact (congrArg (fun x : Word => x.getLsbD 0) tokenEq).trans (maskOf_getLsbD_zero _)
  · have h := trap rfl
    rw [eBad,eitherEq,e1,e0,er,eShr,eRes,eA,maskOf_or_maskOf,maskOf_and,maskOf_getLsbD_zero] at h
    exact h
  · dsimp only [Holds.val]
    rw [eAsset,eA,eitherEq]
  · dsimp only [Holds.val]
    rw [eAmount,eamt,eSupply,eL,eH,eitherEq]; rfl
  · rw [eBound] at hbound; exact hbound

#assert_std_axioms leafOf_bwp holds_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
