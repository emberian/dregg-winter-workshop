-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.GeneralVenueDealer

/-! A transaction of a variable-width dealer, from the regions of the
emitted state book. All sums over the matrix are natural numbers. -/
namespace PanZk.Zkvm.GeneralVenueBook.Dealer

open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemDsl SemVmState SemVmRefine SemBookWP
open SolanaSquared.Book
open ProofFission.Book (low high wp_mulW minM_bwp sub_word)
open Margin (join readWide product wideAdd_bwp wideLt_bwp wideMux_bwp)

set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem deviation {b : Bool} {x y z : Nat} (l : b = true ↔ x < y)
    (sub : z + (if b then x else y) = if b then y else x) :
    z = if x < y then y - x else x - y := by
  by_cases h : x < y
  · rw [l.mpr h] at sub
    simp only [ite_true] at sub
    rw [ite_eq_left h]; omega
  · have f : b = false := by cases b <;> simp_all <;> omega
    rw [f] at sub
    simp at sub
    rw [ite_eq_right h]; omega

theorem unbias {x y : Word} (hx : x.toNat < 2^62) (hy : y.toNat < 2^62) :
    (w64 (2^62) + x - y).toNat = 2^62 + x.toNat - y.toNat := by
  have b : (w64 (2^62)).toNat = 2^62 := rfl
  have plus := ProofFission.Book.add_word (x := w64 (2^62)) (y := x) (by omega)
  rw [sub_word (by omega),plus,b]

theorem leg_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 1 32 "leg" leg) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v es₁ hi hp hv
  obtain ⟨x,y,inv⟩ := legInputs hv
  show SemBWP m sponge _ v _ true _ es₁ leg (fun r _ _ => legStep H m (dgAt cs 0) (dgAt cs 4)
    (v r.id) true i p (inventories cs))
  rw [← x,← y,← inv,← hi,← hp]
  unfold leg lit
  dsimp only
  gread 8 t ht
  gread 10 a ha
  gread 16 sums hsums
  refine (readD_bwp (by vlt)).step ?_
  intro row _ _ _ ⟨_,⟨_,_,_,_⟩,hr⟩
  bstep z hz
  bstep bias hb
  bstep _a hA
  bstep _b hB
  bstep _c hC
  bstep _d hD
  bstep stock stock_
  bstep sent sent_
  bstep moved moved_
  bstep _physical same
  bstep biasAdd he
  bstep delta hd
  have hMul11 : ∀ x y ptr fl0 fl1,
      ContractCallOk (contracts H) m ⟨11#64, x, y, fl0, ptr, fl1, 0#64, []⟩ → join (m ptr).1 (m ptr).2 = x.toNat * y.toNat := by
    intro x y ptr fl0 fl1 hc; exact hc rfl
  refine (mulD_bwp (by vlt) (by vlt) hMul11).step ?_
  intro kd _ _ _ ⟨_,⟨_,_⟩,prod⟩
  try dsimp only
  bfrag wideLt_bwp (by vlt) (by vlt) (by vlt) (by vlt) with lt hlt
  refine (wideMux_bwp (by vlt) (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro big _ _ _ ⟨_,⟨_,_⟩,big_⟩
  refine (wideMux_bwp (by vlt) (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro little _ _ _ ⟨_,⟨_,_⟩,little_⟩
  refine (wideSub_bwp (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro dev _ _ _ ⟨_,⟨_,_⟩,hdev⟩
  refine (wideAdd_bwp (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro gross _ _ _ ⟨_,⟨_,_⟩,hgross⟩
  refine (Gauge.widen_bwp (by vlt)).step ?_
  intro widened _ _ _ ⟨_,⟨_,_⟩,hw⟩
  refine (wideAdd_bwp (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro total _ _ _ ⟨_,⟨_,_⟩,htotal⟩
  bfrag minM_bwp (by vlt) (by vlt) with lo hlo
  bstep high_ higher
  bstep hi_ hhi
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro old _ _ _ ⟨_,⟨_,_,_,_⟩,hOld⟩
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro new _ _ _ ⟨_,⟨_,_,_,_⟩,hNew⟩
  bstep units hunits
  gread 2 place hplace
  gread 4 middle hmid
  bfrag chainM_bwp hs _ (by dlt) (by dall) with updated hupdate
  bstep change_ hchange
  refine (muxD_bwp (by vlt) (by dlt) (by dlt)).step ?_
  intro rights _ _ _ ⟨_,⟨_,_,_,_⟩,hrights⟩
  bstep j hj
  bstep more hmore
  bstep one h1
  bstep two h2
  bstep go hgo
  bstep ptr hptr
  bfrag minM_bwp (by vlt) (by vlt) with minB hminB
  bfrag minM_bwp (by vlt) (by vlt) with minA hminA
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro wire hw
    simp only [DW.wires,dwAt,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> vlt
  intro r _ _ _ ⟨_,_,call,_⟩ htab pos bound _
  have c := call rfl rfl
  dsimp only at c
  rw [hgo,hmore,maskOf_getLsbD_zero,h1,h2] at c
  let s : Inventory := ⟨(dwAt 10).v v,old.v v,new.v v,readWide v total,readWide v gross,
    (v lo.id).toNat,(v hi_.id).toNat,(v minB.id).toNat,(v minA.id).toNat,rights.v v⟩
  have rest : legStep H m ((dwAt 2).v v) ((dwAt 6).v v) (v r.id)
      (decide ((v j.id).toNat < (v t.d.id).toNat)) (v j.id) (v ptr.id) s := by
    cases b : decide ((v j.id).toNat < (v t.d.id).toNat) <;> rw [b] at c <;> exact c
  rw [higher,maskOf_getLsbD_zero] at hhi
  have mx : (v hi_.id).toNat = max (v 27).toNat (v delta.id).toNat := by
    rw [hhi]
    simp only [decide_eq_true_eq]
    split <;> omega
  have step := rest htab pos bound (fun _ => by
    change (v lo.id).toNat ≤ (v hi_.id).toNat
    rw [hlo,mx]
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_max_right _ _))
  rw [little_,big_] at hdev
  have dev_ := deviation hlt hdev
  rw [hb] at hA hB hC hD
  rw [prod] at dev_
  have delta_ : (v delta.id).toNat = 2^62 + (v row.b.id).toNat - (v row.a.id).toNat := by
    rw [hd,he,hb]; exact unbias hB hA
  rw [stock_,moved_,sent_] at same
  rw [hchange,maskOf_getLsbD_zero,hunits,hupdate.1] at hrights
  apply Legs.leg (row.v v) (hr rfl) ⟨hA,hB,hC,hD⟩
  · unfold state
    rw [← ha]
    exact same
  · unfold param expected issuer
    rw [← ht,← hsums,← hplace,← hmid]
    unfold s at step
    rw [hj,hptr,(hOld rfl).1,(hNew rfl).1,htotal,hw,hgross,dev_,hlo,mx,delta_,hminB,hminA,hrights] at step
    simp only [DW.v,hz,hunits,List.map_cons,List.map_nil,decide_eq_true_eq] at step
    exact step

theorem sound (hs : IsComp H Q sponge) {r : SRec} (run : BookSem book mem sponge r)
    (entry : r.region = 0#64) (ok : r.status = 0#64) :
    Accepted H mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  have anch : checkBookAnchors book 0 = true := by
    apply SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel
  have all : ∀ s ∈ book.srcs, RegionSatisfiesContract book sponge (contracts H) s := by
    intro s h
    simp only [book,program,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact entry_region hs
    · exact leg_region hs
    · exact fees_region H
    · exact cell_region hs
    · exact row_region H
    · exact close_region hs
    · exact touched_region hs
    · exact settle_region hs
    · exact frac_region H
    · exact log_region H
    · exact mulShr62_region H
    · exact mulPair_region H
  exact prove_sembook_sound book 0 anch sponge (contracts H) all mem r run entry ok

#assert_std_axioms leg_region sound

end PanZk.Zkvm.GeneralVenueBook.Dealer
