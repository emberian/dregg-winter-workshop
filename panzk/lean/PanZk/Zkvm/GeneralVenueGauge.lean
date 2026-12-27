-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.GeneralVenueSound
namespace PanZk.Zkvm.GeneralVenueBook
open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemDsl SemVmState SemVmRefine SemBookWP
open SolanaSquared.Book
open ProofFission.Book (low high wp_mulW minM_bwp sub_word)
open Margin (join readWide product wideAdd_bwp wideLt_bwp)
set_option autoImplicit false
set_option maxRecDepth 10000
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
namespace Gauge
macro "gprod" w:ident l:ident h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_mulW (by vlt) (by vlt))).step ?_
  intro $w _ _ _ ⟨_,⟨_,_⟩,$l,$h⟩))

macro "gdiv" h:ident : tactic => `(tactic| (
  refine (checkDiv_bwp (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro _ _ _ _ ⟨_,_,$h⟩))

macro "gacc" w:ident h:ident : tactic => `(tactic| (
  refine (accrue_bwp (by vlt) (by vlt) (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro $w _ _ _ ⟨_,⟨_,_⟩,$h⟩
  try dsimp only))

set_option maxHeartbeats 28000000 in
theorem step_region (H : Comp) :
    RegionSatisfiesContract book sponge (contracts H) (region 1 21 "gauge" step) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v e hi _ hv
  obtain ⟨x,y⟩ := inputs hv
  show SemBWP m sponge _ v _ true _ e step (fun r _ _ => Epoch H m (dgAt cs 0) (v r.id) true i (snapshot cs))
  rw [← x,← y,← hi]
  unfold step lit
  dsimp only
  bstep z hz
  refine (readD_bwp (by vlt)).step ?_
  intro a _ _ _ ⟨_,⟨_,_,_,_⟩,_⟩
  refine (SemBWP.of_semWP (wp_addKW (by vlt))).step ?_
  intro ptrRate _ _ _ ⟨_,_,_,hrate⟩
  try dsimp only
  refine (readD_bwp (by vlt)).step ?_
  intro rate _ _ _ ⟨_,⟨_,_,_,_⟩,_⟩
  refine (SemBWP.of_semWP (wp_addKW (by vlt))).step ?_
  intro ptrInc _ _ _ ⟨_,_,_,hinc⟩
  try dsimp only
  refine (readD_bwp (by vlt)).step ?_
  intro inc _ _ _ ⟨_,⟨_,_,_,_⟩,_⟩
  gread 8 t ht
  gread 10 budget hb
  gread 12 keeper hk
  gread 14 relay hr
  gread 2 place hplace
  bstep _here here
  gle time
  refine (widen_bwp (by vlt)).step ?_
  intro pair _ _ _ ⟨_,⟨_,_⟩,hwiden⟩
  gdiv epoch
  refine (SemBWP.of_semWP (wp_eqW (by vlt) (by vlt))).step ?_
  intro same _ _ _ ⟨_,_,_,hsame⟩
  try dsimp only
  refine (SemBWP.of_semWP (wp_muxW (by vlt) (by vlt) (by vlt))).step ?_
  intro spent _ _ _ ⟨_,_,_,hspent⟩
  try dsimp only
  refine (SemBWP.of_semWP (wp_subW (by vlt) (by vlt))).step ?_
  intro avail _ _ _ ⟨_,_,_,havail⟩
  try dsimp only
  bfrag satSub_bwp (by vlt) (by vlt) with remain hremain
  bfrag minM_bwp (by vlt) (by vlt) with room hroom
  bfrag satSub_bwp (by vlt) (by vlt) with deficit hdef
  gprod rateP rlo rhi
  gdiv liquidity
  refine (SemBWP.of_semWP (wp_subW (by vlt) (by vlt))).step ?_
  intro elapsed _ _ _ ⟨_,_,_,hel⟩
  try dsimp only
  bfrag capped_bwp (by vlt) (by vlt) (by vlt) with lp hlp
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with spent' hs'
  refine (SemBWP.of_semWP (wp_subW (by vlt) (by vlt))).step ?_
  intro endowment _ _ _ ⟨_,_,_,hend⟩
  try dsimp only
  gacc income hincome
  bstep den hden
  gprod compP clo chi
  gdiv compiler
  gprod keepP klo khi
  gdiv keeping
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with cut hcut
  gle covered
  refine (SemBWP.of_semWP (wp_subW (by vlt) (by vlt))).step ?_
  intro shares _ _ _ ⟨_,_,_,hshares⟩
  try dsimp only
  gacc fees hfees
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with pot hpot
  refine (SemBWP.of_semWP (wp_subW (by vlt) (by vlt))).step ?_
  intro age _ _ _ ⟨_,_,_,ha⟩
  try dsimp only
  bfrag quote_bwp (by exact ⟨by vlt,by vlt,by vlt,by vlt⟩) (by vlt) with tip htip
  bfrag minM_bwp (by vlt) (by vlt) with maxBack hmax
  bfrag minM_bwp (by vlt) (by vlt) with back hback
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with fp hfp
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with ip hip
  refine (SemBWP.of_semWP (wp_subW (by vlt) (by vlt))).step ?_
  intro kp _ _ _ ⟨_,_,_,hkp⟩
  try dsimp only
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with bp hbp
  refine (SemBWP.of_semWP (wp_subW (by vlt) (by vlt))).step ?_
  intro stale _ _ _ ⟨_,_,_,hst⟩
  try dsimp only
  bfrag quote_bwp (by exact ⟨by vlt,by vlt,by vlt,by vlt⟩) (by vlt) with reward hreward
  refine (SemBWP.of_semWP (wp_subW (by vlt) (by vlt))).step ?_
  intro rem _ _ _ ⟨_,_,_,hrem⟩
  try dsimp only
  bfrag minM_bwp (by vlt) (by vlt) with news hnews
  bfrag minM_bwp (by vlt) (by vlt) with bounty hbounty
  bstep _news en
  bstep _bounty eb
  refine (SemBWP.of_semWP (wp_neZeroW (by vlt))).step ?_
  intro trade _ _ _ ⟨_,_,_,htrade⟩
  try dsimp only
  refine (SemBWP.of_semWP (wp_muxW (by vlt) (by vlt) (by vlt))).step ?_
  intro last _ _ _ ⟨_,_,_,hlast⟩
  try dsimp only
  refine (SemBWP.of_semWP (wp_subW (by vlt) (by vlt))).step ?_
  intro net _ _ _ ⟨_,_,_,hnet⟩
  try dsimp only
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with gain hgain
  refine (SemBWP.of_semWP (wp_addKW (by vlt))).step ?_
  intro n _ _ _ ⟨_,_,_,hn⟩
  try dsimp only
  gread 24 count hcount
  refine (SemBWP.of_semWP (wp_ltW (by vlt) (by vlt))).step ?_
  intro more _ _ _ ⟨_,_,_,hmore⟩
  try dsimp only
  bstep one h1
  bstep two h2
  refine (SemBWP.of_semWP (wp_muxW (by vlt) (by vlt) (by vlt))).step ?_
  intro go _ _ _ ⟨_,_,_,hg⟩
  try dsimp only
  refine (SemBWP.of_semWP (wp_addKW (by vlt))).step ?_
  intro ptr _ _ _ ⟨_,_,_,hptr⟩
  try dsimp only
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro w hw
    simp only [DW.wires,dwAt,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> vlt
  intro r _ _ _ ⟨_,_,call,_⟩
  have c := call rfl rfl
  dsimp only at c
  rw [hg,hmore,maskOf_getLsbD_zero,h1,h2] at c
  let u : Snapshot := ⟨⟨v a.b.id,v spent'.id,v endowment.id,v a.a.id⟩,⟨v fp.id,v ip.id,v kp.id,v bp.id⟩,
    ⟨v fees.1.id,v fees.2.id,v income.1.id,v income.2.id⟩,⟨v last.id,v 19,v news.id,v bounty.id⟩,v gain.id⟩
  have later : Epoch H m ((dwAt 2).v v) (v r.id) (decide ((v n.id).toNat < (v count.a.id).toNat)) (v n.id) u := by
    cases less : decide ((v n.id).toNat < (v count.a.id).toNat) <;> rw [less] at c
    · exact .done c
    · exact c
  rw [hn] at later
  refine Epoch.step (a := a.v v) (rate := rate.v v) (spent := v spent.id) (room := v room.id)
    (lp := v lp.id) (cut := v cut.id) (shares := v shares.id) (pot := v pot.id) (back := v back.id) (u := u)
    ?_ (by rw [← hcount]; exact later)
  rw [hsame,maskOf_getLsbD_zero,hz] at hspent
  rw [havail,hremain] at hroom
  rw [hel,sub_word time] at hlp
  rw [htip,ha,hmax] at hback
  rw [hreward,hst,hrem] at hnews
  rw [htrade,maskOf_getLsbD_zero] at hlast
  have le : (v back.id).toNat ≤ (v a.d.id).toNat := Nat.le_trans
    (by rw [hback]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)) covered
  rw [hnet,sub_word le] at hgain
  rw [hwiden] at epoch
  unfold readWide at compiler keeping liquidity
  rw [clo,chi,product,hden] at compiler
  rw [klo,khi,product,hden] at keeping
  rw [rlo,rhi,product,hdef] at liquidity
  refine ⟨time,by rw [← hplace]; exact here,?_,?_,?_,?_,hlp,⟨rfl,hs',hend,rfl⟩,?_,?_,?_,⟨hcut,covered,?_⟩,?_,hpot,?_,
    ⟨hfp,hip,hkp,hbp⟩,?_,?_,?_,hgain⟩
  · rw [← ht]; exact epoch
  · simp only [snapshotV,DW.v,decide_eq_true_eq] at hspent ⊢
    exact hspent
  · rw [← hb]; exact hroom
  · rw [← ht]; exact liquidity
  · rw [← ht]; exact hincome
  · rw [← hb]; exact compiler
  · rw [← hb]; exact keeping
  · dsimp only [DW.v]
    rw [hshares,sub_word covered]
  · rw [← ht]; exact hfees
  · rw [← hk]; exact hback
  · rw [← hr]
    simp only [DW.v,en]
    exact hnews
  · rw [← hk]
    simp only [DW.v,eb]
    exact hbounty
  · simp only [u,snapshotV,DW.v,en,eb,hlast,decide_eq_true_eq]
    rfl

theorem sound (hs : IsComp H Q sponge) {r : SRec} (run : BookSem book mem sponge r)
    (entry : r.region = 0#64) (ok : r.status = 0#64) :
    Accepted H mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  have anch : checkBookAnchors book 0 = true := by
    apply SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel
  have all : ∀ s ∈ book.srcs, RegionSatisfiesContract book sponge (contracts H) s := by
    intro s h
    simp only [book,program,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact entry_region hs
    · exact step_region H
    · exact close_region hs
  exact prove_sembook_sound book 0 anch sponge (contracts H) all mem r run entry ok

#assert_std_axioms step_region entry_region close_region sound

end Gauge

end PanZk.Zkvm.GeneralVenueBook
