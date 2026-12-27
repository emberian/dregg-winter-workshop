-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.GeneralVenueBook
import PanZk.Zkvm.SolanaSquaredBook.Rules
import PanZk.Zkvm.ProofFission.Lane
import PanZk.Zkvm.SemBookLookFree

namespace PanZk.Zkvm.GeneralVenueBook

open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemDsl SemVmState SemVmRefine SemBookWP
open SolanaSquared.Book

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

/-- The opening shared by all five programs, including both signed
gains and every word of the place of this particular leg. -/
def Paid (m : Heap) (ret : Word) (post : Dg) (first cash amount : Word) : Prop :=
  Small cash ∧ Small amount ∧ recAt m (m ret).1 = post ∧
  (List.range 17).map (spineWord m (m ret).2) =
    [first,cash,amount] ++ (recAt m 0#64).words ++ (recAt m 2#64).words ++
    (recAt m 4#64).words ++ [(m 6#64).1,(m 6#64).2]

theorem atD_bwp (i : Nat) :
    SemBWP mem sponge CallOk V g true n es (atD i) (fun x n' _ =>
      n ≤ n' ∧ x.Lt n' ∧ x.v V = recAt mem (w64 i)) := by
  unfold atD lit
  bstep a ha
  refine (readD_bwp (by wlt)).weaken ?_
  intro o _ _ l ⟨_,ho,h⟩
  exact ⟨by omega,ho,by rw [h rfl,ha]⟩

theorem finish_bwp {p : DW} {first cash amount : U} (hp : p.Lt n)
    (hf : first.id < n) (hc : cash.id < n) (ha : amount.id < n) :
    SemBWP mem sponge CallOk V g true n es (finish p first cash amount) (fun r _ _ =>
      Paid mem (V r.id) (p.v V) (V first.id) (V cash.id) (V amount.id)) := by
  unfold finish lit
  dsimp only [W.fromConsPtr, W.fromHashPtr]
  refine (smallM_bwp hc).step ?_
  intro _ _ _ _ ⟨_,c⟩
  refine (smallM_bwp (by wlt)).step ?_
  intro _ _ _ _ ⟨_,a⟩
  refine (atD_bwp 0).step ?_
  intro tx _ _ _ ⟨_,⟨_,_,_,_⟩,htx⟩
  refine (atD_bwp 2).step ?_
  intro place _ _ _ ⟨_,⟨_,_,_,_⟩,hp_⟩
  refine (atD_bwp 4).step ?_
  intro middle _ _ _ ⟨_,⟨_,_,_,_⟩,hm⟩
  bstep six hs
  bstep last hl
  bfrag allocD_bwp (by dlt) with root hr
  bstep zero hz
  bstep c16 e16
  bstep c15 e15
  bstep c14 e14
  bstep c13 e13
  bstep c12 e12
  bstep c11 e11
  bstep c10 e10
  bstep c9 e9
  bstep c8 e8
  bstep c7 e7
  bstep c6 e6
  bstep c5 e5
  bstep c4 e4
  bstep c3 e3
  bstep c2 e2
  bstep c1 e1
  bstep c0 e0
  bstep out eo
  refine .pure fun _ _ _ => ?_
  refine ⟨c rfl, a rfl, by rw [eo]; exact hr, ?_⟩
  rw [eo]
  change _ = [V first.id,V cash.id,V amount.id] ++ (recAt mem (w64 0)).words ++ (recAt mem (w64 2)).words ++ (recAt mem (w64 4)).words ++ [(mem 6#64).1,(mem 6#64).2]
  rw [← htx, ← hp_, ← hm]
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, Dg.words, DW.v]
  simp only [W.toConsPtr, hs, w64] at hl
  simp only [hl.1,hl.2]
  try rfl

#assert_std_axioms finish_bwp


theorem Margin.close_bwp (hs : IsComp H Q sponge) (size : 10 ≤ n) :
    SemBWP mem sponge CallOk V g true n es Margin.close (fun r _ _ =>
      let params := recAt mem (w64 8)
      (dwAt 2).v V = (dwAt 6).v V ∧
      Paid mem (V r.id) (H ((dwAt 2).v V) ⟨params.c,1#64,0#64,0#64⟩)
        params.a params.c 0#64) := by
  unfold Margin.close lit
  refine (atD_bwp 8).step ?_
  intro a _ _ _ ⟨_,⟨_,_,_,_⟩,ha⟩
  bstep z hz
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,he⟩
  bstep one hu
  bfrag hashD_bwp hs (by dlt) (by dlt) with post hp
  refine (finish_bwp (by dlt) (by wlt) (by wlt) (by wlt)).weaken ?_
  intro r _ _ _ paid
  refine ⟨he rfl, ?_⟩
  rw [← ha]
  rw [hp.1] at paid
  simp only [DW.v,hu,hz] at paid
  exact paid

theorem Bands.close_bwp (hs : IsComp H Q sponge) (size : 10 ≤ n) :
    SemBWP mem sponge CallOk V g true n es Bands.close (fun r _ _ =>
      let params := recAt mem (w64 8)
      (dwAt 2).v V = (dwAt 6).v V ∧
      Paid mem (V r.id) (H ((dwAt 2).v V) ⟨params.b,1#64,0#64,0#64⟩)
        params.a params.b 0#64) := by
  unfold Bands.close lit
  refine (atD_bwp 8).step ?_
  intro a _ _ _ ⟨_,⟨_,_,_,_⟩,ha⟩
  bstep z hz
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,he⟩
  bstep one hu
  bfrag hashD_bwp hs (by dlt) (by dlt) with post hp
  refine (finish_bwp (by dlt) (by wlt) (by wlt) (by wlt)).weaken ?_
  intro r _ _ _ paid
  refine ⟨he rfl, ?_⟩
  rw [← ha]
  rw [hp.1] at paid
  simp only [DW.v,hu,hz] at paid
  exact paid

theorem Gauge.close_bwp (hs : IsComp H Q sponge) (size : 23 ≤ n) :
    SemBWP mem sponge CallOk V g true n es Gauge.close (fun r _ _ =>
      let blocks := [dwAt 6,dwAt 10,dwAt 14,dwAt 18].map (DW.v V)
      V 9 = (recAt mem (w64 2)).b ∧ (V 22).toNat < 2^62 ∧
      Paid mem (V r.id) (chainFrom H ((dwAt 2).v V) blocks) (V 0) (V 22) 0#64) := by
  unfold Gauge.close lit
  refine (atD_bwp 2).step ?_
  intro a _ _ _ ⟨_,⟨_,_,_,_⟩,ha⟩
  bstep _ok he
  bstep cap hcap
  bstep _check hlim
  bfrag chainM_bwp hs _ (by dlt) (by dall) with post hp
  bstep z hz
  refine (finish_bwp (by dlt) (by wlt) (by wlt) (by wlt)).weaken ?_
  intro r _ _ _ paid
  rw [hp.1,hz] at paid
  rw [hcap] at hlim
  rw [← ha]
  exact ⟨he,hlim,paid⟩

/-- A dealer cannot omit the reserved account from the end of its transaction.
The closing compares this exact tx with the one of the ledger's leg. -/
theorem Dealer.settle_bwp (hs : IsComp H Q sponge) (size : 12 ≤ n) :
    SemBWP mem sponge CallOk V g true n es Dealer.settle (fun r _ _ =>
      let rights := chainFrom H Dg.zero [⟨28#64,0#64,0#64,0#64⟩, Dg.zero,Dg.zero,⟨tagPlain,0#64,0#64,0#64⟩]
      H ((dwAt 6).v V) rights = recAt mem (w64 0) ∧
      Paid mem (V r.id) ((dwAt 2).v V) (V 10) (V 11) 0#64) := by
  unfold Dealer.settle lit
  bstep z hz
  bstep tag ht
  bstep plain hp
  bfrag chainM_bwp hs _ (by dlt) (by dall) with rights hr
  bfrag hashD_bwp hs (by dlt) (by dlt) with tx ht'
  bfrag atD_bwp 0 with actual ha
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,he⟩
  refine (finish_bwp (by dlt) (by wlt) (by wlt) (by wlt)).weaken ?_
  intro r _ _ _ paid
  rw [hz] at paid
  refine ⟨?_,paid⟩
  have h := he rfl
  rw [ht'.1,ha,hr.1] at h
  simp only [List.map_cons,List.map_nil,DW.v,hz,ht,hp] at h
  exact h

#assert_std_axioms Margin.close_bwp Bands.close_bwp Gauge.close_bwp Dealer.settle_bwp


open ProofFission.Book (low high wp_mulW)

theorem Ladder.close_bwp (hs : IsComp H Q sponge) (size : 14 ≤ n) :
    SemBWP mem sponge CallOk V g true n es Ladder.close (fun r _ _ =>
      let a := recAt mem (w64 8)
      let b := low (a.a - a.c) (V 13)
      let d := low (a.a - a.d) (V 13)
      high (a.a - a.c) (V 13) = 0#64 ∧ high (a.a - a.d) (V 13) = 0#64 ∧
      b.toNat < 2^62 ∧ d.toNat < 2^62 ∧ (V 11).toNat < 2^62 ∧ (V 12).toNat < 2^62 ∧
      (dwAt 2).v V = H ((dwAt 6).v V) ⟨a.c,V 11,b,0#64⟩ ∧
      Paid mem (V r.id) (H ((dwAt 6).v V) ⟨a.d,V 12,d,0#64⟩)
        a.d (V 12 - V 11) (d - b)) := by
  unfold Ladder.close lit
  refine (atD_bwp 8).step ?_
  intro a _ _ _ ⟨_,⟨_,_,_,_⟩,ha⟩
  dsimp only
  bstep z hz
  bstep lim hl
  bstep _old po
  bstep _new pn
  bstep held ho
  refine (SemBWP.of_semWP (wp_mulW (by wlt) (by wlt))).step ?_
  intro base _ _ _ ⟨_,⟨_,_⟩,b1,b2⟩
  bstep left hn
  refine (SemBWP.of_semWP (wp_mulW (by wlt) (by wlt))).step ?_
  intro after _ _ _ ⟨_,⟨_,_⟩,d1,d2⟩
  bstep _pb zb
  bstep _pd zd
  bstep _bl pb
  bstep _dl pd
  bfrag hashD_bwp hs (by dlt) (by dlt) with pre hpre
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,he⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with post hp
  bstep quote hq
  bstep amount hx
  refine (finish_bwp (by dlt) (by wlt) (by wlt) (by wlt)).weaken ?_
  intro r _ _ _ paid
  have link := he rfl
  rw [hpre.1] at link
  rw [hp.1,hq,hx] at paid
  simp only [DW.v,hz,hl,b1,b2,d1,d2,ho,hn] at link paid zb zd po pn pb pd
  rw [← ha]
  exact ⟨zb,zd,pb,pd,po,pn,link,paid⟩

#assert_std_axioms Ladder.close_bwp


namespace Bands

def covered (H : Comp) (header initial final : Dg) (i : Word) : Prop :=
  ∃ xs : List Word, xs.length + i.toNat = header.a.toNat ∧
    (∀ x ∈ xs, x.toNat ≤ header.b.toNat) ∧
    (xs.foldl (fun (s : Dg × Word) x => (H s.1 ⟨s.2,x,0#64,0#64⟩, s.2 + 1#64)) (initial,i)).1 = final

def payment (H : Comp) (m : Heap) (terms : Dg) (r : Word) : Prop :=
  let a := recAt m (w64 8)
  Paid m r (H terms ⟨a.b,1#64,0#64,0#64⟩) a.a a.b 0#64

def Suffix (H : Comp) (m : Heap) (i : Word) (terms acc : Dg) (r : Word) : Prop :=
  let a := recAt m (w64 8)
  i.toNat < a.a.toNat → a.a.toNat < 2^62 → covered H a acc terms i ∧ payment H m terms r

def Accepted (H : Comp) (m : Heap) (pre terms : Dg) (r : Word) : Prop :=
  let a := recAt m (w64 8)
  pre = H terms Dg.zero ∧ 0 < a.a.toNat ∧
  covered H a (H ⟨w64 0x42414e445331,0#64,0#64,0#64⟩ a) terms 0#64 ∧ payment H m terms r

def contracts (H : Comp) : BookContracts book
  | 0, m, _, _, cs, r => Accepted H m (dgAt cs 0) (dgAt cs 4) r
  | 1, m, i, _, cs, r => Suffix H m i (dgAt cs 0) (dgAt cs 4) r
  | 2, m, _, _, cs, r => dgAt cs 0 = dgAt cs 4 ∧ payment H m (dgAt cs 0) r
  | _, _, _, _, _, _ => True

theorem inputs {cs : List Word} (hv : ∀ i < 8, V (2+i) = cs.getD i 0#64) :
    (dwAt 2).v V = dgAt cs 0 ∧ (dwAt 6).v V = dgAt cs 4 :=
  ⟨Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide)),
   Dg.ext (hv 4 (by decide)) (hv 5 (by decide)) (hv 6 (by decide)) (hv 7 (by decide))⟩

theorem close_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 2 8 "close" close) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m a b cs _ v e _ _ hv
  obtain ⟨x,y⟩ := inputs hv
  simp only [contracts, ← x, ← y]
  exact close_bwp hs (by decide)

theorem band_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 1 8 "band" band) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v e hi _ hv
  obtain ⟨x,y⟩ := inputs hv
  show SemBWP m sponge _ v _ true _ e band (fun r _ _ => Suffix H m i (dgAt cs 0) (dgAt cs 4) (v r.id))
  rw [← x,← y,← hi]
  unfold band lit
  dsimp only
  refine (atD_bwp 8).step ?_
  intro a _ _ _ ⟨_,⟨_,_,_,_⟩,ha⟩
  bstep z hz
  bstep t ht
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_,_,bound⟩
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro d _ _ _ ⟨_,⟨_,_,_,_⟩,hd⟩
  have hd := hd rfl
  bstep k hk
  bstep less hl
  bstep one h1
  bstep two h2
  bstep go hg
  bstep ptr hptr
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro w hw
    simp only [DW.wires,dwAt,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro r _ _ _ ⟨_,_,call,_⟩
  have c := call rfl rfl
  dsimp only at c
  rw [hg,hl,maskOf_getLsbD_zero,h1,h2] at c
  unfold Suffix
  rw [← ha]
  change (v 0).toNat < (v a.a.id).toNat → (v a.a.id).toNat < 2^62 → _
  intro l u
  have ne : (v k.id).toNat = (v 0).toNat + 1 := by
    change v k.id = v 0 + 1#64 at hk
    rw [hk, ProofFission.Book.add_word (by change (v 0).toNat + 1 < 18446744073709551616; omega)]
    rfl
  have digest : d.v v = H ((dwAt 6).v v) ⟨v 0,v t.1.id,0#64,0#64⟩ := by
    rw [hd.1]; simp only [DW.v,hz]; rfl
  split at c
  · rename_i less'
    change Suffix H m (v k.id) ((dwAt 2).v v) (d.v v) (v r.id) at c
    unfold Suffix at c
    rw [← ha] at c
    obtain ⟨⟨xs,len,hxs,root⟩,paid⟩ := c (of_decide_eq_true less') u
    refine ⟨⟨v t.1.id :: xs, by rw [List.length_cons]; change xs.length + (v k.id).toNat = (v a.a.id).toNat at len; change xs.length + 1 + (v 0).toNat = (v a.a.id).toNat; omega,
      List.forall_mem_cons.2 ⟨bound rfl,hxs⟩, ?_⟩,paid⟩
    rw [digest,hk] at root
    exact root
  · rename_i stop
    change (dwAt 2).v v = d.v v ∧ payment H m ((dwAt 2).v v) (v r.id) at c
    have end_ : ¬ (v k.id).toNat < (v a.a.id).toNat := by simpa using stop
    refine ⟨⟨[v t.1.id], ?_, ?_, digest.symm.trans c.1.symm⟩,c.2⟩
    · change 1 + (v 0).toNat = (v a.a.id).toNat
      omega
    · exact fun x hx => by rw [List.mem_singleton.mp hx]; exact bound rfl


theorem entry_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 0 8 "entry" entry) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v e _ _ hv
  obtain ⟨x,y⟩ := inputs hv
  show SemBWP m sponge _ v _ true _ e entry (fun r _ _ => Accepted H m (dgAt cs 0) (dgAt cs 4) (v r.id))
  rw [← x,← y]
  unfold entry next lit
  refine (atD_bwp 8).step ?_
  intro a _ _ _ ⟨_,⟨_,_,_,_⟩,ha⟩
  bstep z hz
  bstep _l hl
  bstep lim₁ h1
  bstep _u hu
  bstep lim₂ h2
  bstep _p hp
  bstep tag ht
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro d _ _ _ ⟨_,⟨_,_,_,_⟩,hd⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with old ho
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,he⟩
  bstep ptr hptr
  bstep one hone
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro w hw
    simp only [DW.wires,dwAt,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro r _ _ _ ⟨_,_,call,_⟩
  have c := call rfl rfl
  dsimp only at c
  rw [hone,hz] at c
  change Suffix H m 0#64 ((dwAt 6).v v) (d.v v) (v r.id) at c
  have start := he rfl
  rw [ho.1] at start
  simp only [DW.v,hz] at start
  have seed : d.v v = H ⟨w64 0x42414e445331,0#64,0#64,0#64⟩ (a.v v) := by
    rw [(hd rfl).1]
    simp only [DW.v,hz,ht]
    try rfl
  rw [hz] at hl
  rw [h1] at hu
  unfold Suffix at c
  unfold Accepted
  rw [← ha] at c ⊢
  rw [seed] at c
  exact ⟨start, hl, c hl hu⟩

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
    · exact band_region hs
    · exact close_region hs
  exact prove_sembook_sound book 0 anch sponge (contracts H) all mem r run entry ok

#assert_std_axioms entry_region band_region close_region sound

end Bands

end PanZk.Zkvm.GeneralVenueBook
