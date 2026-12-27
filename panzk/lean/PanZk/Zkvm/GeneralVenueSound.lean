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


namespace Ladder

/-- Cash and asset amounts of the two prefixes, at the same book digest
and lot size. Neither product loses its top word. -/
def End (H : Comp) (m : Heap) (pre digest : Dg) (old new size ret : Word) : Prop :=
  let a := recAt m (w64 8)
  let b := low (a.a - a.c) size
  let d := low (a.a - a.d) size
  high (a.a - a.c) size = 0#64 ∧ high (a.a - a.d) size = 0#64 ∧
  b.toNat < 2^62 ∧ d.toNat < 2^62 ∧ old.toNat < 2^62 ∧ new.toNat < 2^62 ∧
  pre = H digest ⟨a.c,old,b,0#64⟩ ∧
  Paid m ret (H digest ⟨a.d,new,d,0#64⟩) a.d (new - old) (d - b)

/-- Both cursors see the same ordered tick. Prefix sums are natural
numbers even though the signed *difference* is a word. -/
inductive Walk (H : Comp) (m : Heap) (pre : Dg) (size ret : Word) :
    Word → Dg → Word → Word → Word → Prop
  | done {i last old new : Word} {digest : Dg} (end_ : (recAt m (w64 8)).a.toNat ≤ i.toNat)
      (paid : End H m pre digest old new size ret) : Walk H m pre size ret i digest last old new
  | tick {i last old new old' new' : Word} {digest : Dg} (owner : Dg) (bin price : Word)
      (more : i.toNat < (recAt m (w64 8)).a.toNat)
      (sorted : last.toNat ≤ price.toNat) (issued : bin.toNat ≤ (recAt m (w64 8)).b.toNat)
      (before : old'.toNat = old.toNat + if i.toNat < (recAt m (w64 8)).c.toNat then price.toNat else 0)
      (after : new'.toNat = new.toNat + if i.toNat < (recAt m (w64 8)).d.toNat then price.toNat else 0)
      (rest : Walk H m pre size ret (i + 1#64) (H (H digest owner) ⟨bin,price,i,0#64⟩) price old' new') :
      Walk H m pre size ret i digest last old new

def Accepted (H : Comp) (m : Heap) (pre terms : Dg) (ret : Word) : Prop :=
  let a := recAt m (w64 8)
  terms.a = w64 0x4c414444455231 ∧ 0 < terms.b.toNat ∧ 0 < terms.c.toNat ∧
  a.c.toNat ≤ a.a.toNat ∧ a.d.toNat ≤ a.a.toNat ∧ a.a.toNat < 2^60 ∧
  Walk H m pre terms.c ret 0#64 (H terms ⟨a.a,a.b,0#64,0#64⟩) 0#64 0#64 0#64

def rest (H : Comp) (m : Heap) (i : Word) (cs : List Word) (r : Word) : Prop :=
  Walk H m (dgAt cs 0) (cs.getD 11 0#64) r i (dgAt cs 4) (cs.getD 8 0#64) (cs.getD 9 0#64) (cs.getD 10 0#64)

def contracts (H : Comp) : BookContracts book
  | 0, m, _, _, cs, r => Accepted H m (dgAt cs 0) (dgAt cs 4) r
  | 1, m, i, _, cs, r => rest H m i cs r
  | 2, m, i, _, cs, r => i.toNat < (recAt m (w64 8)).a.toNat → rest H m i cs r
  | 3, m, _, _, cs, r => End H m (dgAt cs 0) (dgAt cs 4) (cs.getD 9 0#64) (cs.getD 10 0#64) (cs.getD 11 0#64) r
  | _, _, _, _, _, _ => True

theorem inputs {cs : List Word} (hv : ∀ i < 12, V (2+i) = cs.getD i 0#64) :
    (dwAt 2).v V = dgAt cs 0 ∧ (dwAt 6).v V = dgAt cs 4 ∧ V 10 = cs.getD 8 0#64 ∧ V 11 = cs.getD 9 0#64 ∧
    V 12 = cs.getD 10 0#64 ∧ V 13 = cs.getD 11 0#64 :=
  ⟨Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide)),
   Dg.ext (hv 4 (by decide)) (hv 5 (by decide)) (hv 6 (by decide)) (hv 7 (by decide)),
   hv 8 (by decide),hv 9 (by decide),hv 10 (by decide),hv 11 (by decide)⟩

theorem close_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 3 12 "close" close) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v e _ _ hv
  obtain ⟨x,y,_,a,b,d⟩ := inputs hv
  simp only [contracts, ← x, ← y, ← a, ← b, ← d]
  exact close_bwp hs (by decide)

theorem scan_region (H : Comp) :
    RegionSatisfiesContract book sponge (contracts H) (region 1 12 "scan" scan) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v e hi _ hv
  obtain ⟨x,y,price,a,b,d⟩ := inputs hv
  show SemBWP m sponge _ v _ true _ e scan (fun r _ _ => rest H m i cs (v r.id))
  unfold rest
  rw [← x,← y,← price,← a,← b,← d,← hi]
  unfold scan lit
  dsimp only
  refine (atD_bwp 8).step ?_
  intro header _ _ _ ⟨_,⟨_,_,_,_⟩,ha⟩
  bstep more hm
  bstep two h2
  bstep three h3
  bstep go hg
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro w hw
    simp only [DW.wires,dwAt,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro r _ _ _ ⟨_,_,call,_⟩
  have c := call rfl rfl
  dsimp only at c
  rw [hg,hm,maskOf_getLsbD_zero,h2,h3] at c
  split at c
  · rename_i lt
    change (v 0).toNat < (recAt m (w64 8)).a.toNat → _ at c
    exact c (by rw [← ha]; exact of_decide_eq_true lt)
  · rename_i ge
    refine Walk.done ?_ c
    rw [← ha]
    exact Nat.le_of_not_lt fun h => ge (decide_eq_true h)


theorem plus_bwp {a b : U} (ha : a.id < n) (hb : b.id < n) :
    SemBWP mem sponge CallOk V g true n es (plus a b)
      (fun x n' _ => n ≤ n' ∧ x.id < n' ∧ (V x.id).toNat = (V a.id).toNat + (V b.id).toNat) := by
  unfold plus
  bstep sum h
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_,_,le⟩
  have l := le rfl
  rw [h,BitVec.toNat_add] at l
  refine .pure fun _ _ _ => ⟨by omega, by omega, ?_⟩
  rw [h, BitVec.toNat_add]
  omega

theorem prefixTerm (i cursor price : Word) :
    (if i.toNat < cursor.toNat then price else w64 0).toNat =
      if i.toNat < cursor.toNat then price.toNat else 0 := by
  by_cases lt : i.toNat < cursor.toNat <;> simp [lt,w64]

theorem tick_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 2 12 "tick" tick) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v e hi _ hv
  obtain ⟨x,y,price,a,b,d⟩ := inputs hv
  show SemBWP m sponge _ v _ true _ e tick (fun r _ _ => i.toNat < (recAt m (w64 8)).a.toNat → rest H m i cs (v r.id))
  unfold rest
  rw [← x,← y,← price,← a,← b,← d,← hi]
  unfold tick next lit
  dsimp only
  refine (atD_bwp 8).step ?_
  intro header _ _ _ ⟨_,⟨_,_,_,_⟩,ha⟩
  bfrag readD_bwp (by wlt) with owner ho
  bstep p2 h2
  bstep lot hlot
  bstep z hz
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_,_,sort⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_,_,bin⟩
  refine (chainM_bwp hs _ (by dlt) (by dall)).step ?_
  intro dig _ _ _ ⟨_,⟨_,_,_,_⟩,hashed⟩
  bstep l1 lt1
  bstep t1 ht1
  bfrag plus_bwp (by wlt) (by wlt) with old hOld
  bstep l2 lt2
  bstep t2 ht2
  bfrag plus_bwp (by wlt) (by wlt) with new hNew
  bstep j hj
  bstep ptr hptr
  bstep one h1
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro w hw
    simp only [DW.wires,dwAt,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro r _ _ _ ⟨_,_,call,_⟩ more
  have c := call rfl rfl
  dsimp only at c
  rw [h1,hj] at c
  change Walk H m ((dwAt 2).v v) (v 13) (v r.id) (v 0 + 1#64) (dig.v v) (v lot.2.id) (v old.id) (v new.id) at c
  have digest : dig.v v = H (H ((dwAt 6).v v) (owner.v v)) ⟨v lot.1.id,v lot.2.id,v 0,0#64⟩ := by
    rw [(hashed rfl).1]
    simp only [List.map_cons,List.map_nil,DW.v,hz]
    try rfl
  rw [digest] at c
  refine Walk.tick (owner.v v) (v lot.1.id) (v lot.2.id) more (sort rfl) ?_ ?_ ?_ c
  · rw [← ha]; exact bin rfl
  · rw [← ha,hOld,ht1,lt1,maskOf_getLsbD_zero,hz]
    simp only [decide_eq_true_eq, DW.v]
    rw [prefixTerm]
    try rfl
  · rw [← ha,hNew,ht2,lt2,maskOf_getLsbD_zero,hz]
    simp only [decide_eq_true_eq, DW.v]
    rw [prefixTerm]
    try rfl

theorem entry_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 0 8 "entry" entry) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v e _ _ hv
  obtain ⟨x,y⟩ := Bands.inputs hv
  show SemBWP m sponge _ v _ true _ e entry (fun r _ _ => Accepted H m (dgAt cs 0) (dgAt cs 4) (v r.id))
  rw [← x,← y]
  unfold entry next lit
  dsimp only
  bstep z hz
  bstep tag htag
  bstep _tag etag
  bstep _pos asset
  bstep _size size
  refine (atD_bwp 8).step ?_
  intro a _ _ _ ⟨_,⟨_,_,_,_⟩,ha⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_,_,old⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_,_,new⟩
  bstep cap hcap
  bstep _cap hc
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro dig _ _ _ ⟨_,⟨_,_,_,_⟩,hashed⟩
  bstep ptr hptr
  bstep one h1
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro w hw
    simp only [DW.wires,dwAt,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro r _ _ _ ⟨_,_,call,_⟩
  have c := call rfl rfl
  dsimp only at c
  rw [h1] at c
  change Walk H m ((dwAt 2).v v) (v 8) (v r.id) (v z.id) (dig.v v) (v z.id) (v z.id) (v z.id) at c
  rw [(hashed rfl).1] at c
  simp only [DW.v,hz] at c
  rw [htag] at etag
  rw [hz] at asset size
  rw [hcap] at hc
  unfold Accepted
  rw [← ha]
  exact ⟨etag,asset,size,old rfl,new rfl,hc,c⟩

theorem sound (hs : IsComp H Q sponge) {r : SRec} (run : BookSem book mem sponge r)
    (entry : r.region = 0#64) (ok : r.status = 0#64) :
    Accepted H mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  have anch : checkBookAnchors book 0 = true := by
    apply SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel
  have all : ∀ s ∈ book.srcs, RegionSatisfiesContract book sponge (contracts H) s := by
    intro s h
    simp only [book,program,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact entry_region hs
    · exact scan_region H
    · exact tick_region hs
    · exact close_region hs
  exact prove_sembook_sound book 0 anch sponge (contracts H) all mem r run entry ok

#assert_std_axioms entry_region scan_region tick_region close_region sound

end Ladder


namespace Margin

/-- Interpret a pair of words as an unsigned 128-bit accumulator. -/
def join (lo hi : Word) : Nat := lo.toNat + 18446744073709551616 * hi.toNat

def readWide (v : Nat → Word) (x : Wide) := join (v x.1.id) (v x.2.id)

theorem product (a b : Word) : join (low a b) (high a b) = a.toNat * b.toNat := by
  have small : a.toNat * b.toNat ≤ 18446744073709551615 * 18446744073709551615 :=
    Nat.mul_le_mul (by have := a.isLt; omega) (by have := b.isLt; omega)
  unfold join low high
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem carry (x y : Word) (hi : Nat) :
    (x+y).toNat + 18446744073709551616 *
      (hi + (if (x+y).toNat < x.toNat then w64 1 else w64 0).toNat) =
    x.toNat + y.toNat + 18446744073709551616 * hi := by
  rw [BitVec.toNat_add]
  split
  · rw [show (w64 1).toNat = 1 from rfl]; omega
  · rw [show (w64 0).toNat = 0 from rfl]; omega

theorem wideAdd_bwp {a b : Wide} (ha : a.1.id < n) (ha' : a.2.id < n) (hb : b.1.id < n) (hb' : b.2.id < n) :
    SemBWP mem sponge CallOk V g true n es (wideAdd a b) (fun o n' _ =>
      n ≤ n' ∧ (o.1.id < n' ∧ o.2.id < n') ∧ readWide V o = readWide V a + readWide V b) := by
  unfold wideAdd lit
  bstep lo hlo
  bstep lt hlt
  bstep one hu
  bstep z hz
  bstep c hc
  bfrag Ladder.plus_bwp (by wlt) (by wlt) with s hs
  bfrag Ladder.plus_bwp (by wlt) (by wlt) with hi hh
  refine .pure fun _ _ _ => ⟨by omega,⟨by dsimp only; omega, by dsimp only; omega⟩,?_⟩
  rw [hlt,maskOf_getLsbD_zero,hu,hz,hlo] at hc
  simp only [readWide,join,hh,hs,hc,hlo,decide_eq_true_eq]
  rw [carry]
  omega

theorem wideMux_bwp {c : W .mask} {a b : Wide} (hc : c.id < n)
    (ha : a.1.id < n) (ha' : a.2.id < n) (hb : b.1.id < n) (hb' : b.2.id < n) :
    SemBWP mem sponge CallOk V g true n es (wideMux c a b) (fun o n' _ =>
      n ≤ n' ∧ (o.1.id < n' ∧ o.2.id < n') ∧
      readWide V o = if (V c.id).getLsbD 0 then readWide V a else readWide V b) := by
  unfold wideMux
  bstep lo hlo
  bstep hi hhi
  refine .pure fun _ _ _ => ⟨by omega,⟨by dsimp only; omega, by dsimp only; omega⟩,?_⟩
  simp only [readWide,hlo,hhi]
  split <;> rfl

theorem wideLt_bwp {a b : Wide} (ha : a.1.id < n) (ha' : a.2.id < n) (hb : b.1.id < n) (hb' : b.2.id < n) :
    SemBWP mem sponge CallOk V g true n es (wideLt a b) (fun o n' _ =>
      n ≤ n' ∧ o.id < n' ∧ ((V o.id).getLsbD 0 = true ↔ readWide V a < readWide V b)) := by
  unfold wideLt
  bstep hi hhi
  bstep eq he
  bstep lo hlo
  bstep low hl
  refine (SemBWP.of_semWP (wp_orW (by wlt) (by wlt))).weaken ?_
  intro r _ _ _ ⟨_,hr,_,e⟩
  refine ⟨by omega,hr,?_⟩
  rw [e,hhi,hl,he,hlo]
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,maskOf_getLsbD_zero,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,readWide,join,← BitVec.toNat_inj]
  omega

#assert_std_axioms wideAdd_bwp wideMux_bwp wideLt_bwp


def funding (H : Comp) (m : Heap) (terms : Dg) (r : Word) : Prop :=
  let a := recAt m (w64 8)
  Paid m r (H terms ⟨a.c,1#64,0#64,0#64⟩) a.a a.c 0#64

/-- Column-wise Farkas check. A positive coefficient contributes only
to the left accumulator and a negative coefficient only to the right.
Each column uses the same multiplier for row i, read from cell i+10. -/
inductive Columns (H : Comp) (m : Heap) (terms : Dg) (r : Word) :
    Bool → Word → Word → Dg → Nat → Nat → Prop
  | facet {i j : Word} {d : Dg} {p q : Nat} (x : Word)
      (later : let neg := (x >>> (63 : Nat)).getLsbD 0
               let mag := if neg then 0#64 - x else x
               let t := mag.toNat * (m (i + 10#64)).1.toNat
               Columns H m terms r (decide ((i+1#64).toNat < (recAt m (w64 8)).a.toNat))
                 (i+1#64) j (H d ⟨j,i,x,0#64⟩) (p + if neg then 0 else t) (q + if neg then t else 0)) :
      Columns H m terms r true i j d p q
  | cancelled {i j : Word} {d : Dg} {p q : Nat} (lhs : j ≠ (recAt m (w64 8)).b) (same : p = q)
      (more : Columns H m terms r true 0#64 (j+1#64) d 0 0) : Columns H m terms r false i j d p q
  | contradiction {i j : Word} {d : Dg} {p q : Nat} (rhs : j = (recAt m (w64 8)).b)
      (strict : p < q) (pin : terms = d) (paid : funding H m terms r) : Columns H m terms r false i j d p q

def Accepted (H : Comp) (m : Heap) (pre terms : Dg) (r : Word) : Prop :=
  let a := recAt m (w64 8)
  pre = H terms Dg.zero ∧ 0 < a.a.toNat ∧ a.a.toNat < 2^30 ∧ a.b.toNat < 2^30 ∧ a.c.toNat < 2^62 ∧
  0 < a.d.toNat ∧ Columns H m terms r true 0#64 0#64 (H ⟨w64 0x4641524b415331,0#64,0#64,0#64⟩ a) 0 0

def rest (H : Comp) (m : Heap) (row : Bool) (i : Word) (cs : List Word) (r : Word) :=
  Columns H m (dgAt cs 0) r row i (cs.getD 8 0#64) (dgAt cs 4)
    (join (cs.getD 9 0#64) (cs.getD 10 0#64)) (join (cs.getD 11 0#64) (cs.getD 12 0#64))

def contracts (H : Comp) : BookContracts book
  | 0, m, _, _, cs, r => Accepted H m (dgAt cs 0) (dgAt cs 4) r
  | 1, m, i, _, cs, r => rest H m true i cs r
  | 2, m, i, _, cs, r => rest H m false i cs r
  | 3, m, _, _, cs, r => dgAt cs 0 = dgAt cs 4 ∧ funding H m (dgAt cs 0) r
  | _, _, _, _, _, _ => True

theorem inputs {cs : List Word} (hv : ∀ i < 13, V (2+i) = cs.getD i 0#64) :
    (dwAt 2).v V = dgAt cs 0 ∧ (dwAt 6).v V = dgAt cs 4 ∧ V 10 = cs.getD 8 0#64 ∧ V 11 = cs.getD 9 0#64 ∧
    V 12 = cs.getD 10 0#64 ∧ V 13 = cs.getD 11 0#64 ∧ V 14 = cs.getD 12 0#64 :=
  ⟨Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide)),
   Dg.ext (hv 4 (by decide)) (hv 5 (by decide)) (hv 6 (by decide)) (hv 7 (by decide)),
   hv 8 (by decide),hv 9 (by decide),hv 10 (by decide),hv 11 (by decide), hv 12 (by decide)⟩

theorem close_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 3 13 "close" close) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m a b cs _ v e _ _ hv
  obtain ⟨x,y,_⟩ := inputs hv
  simp only [contracts, ← x, ← y]
  exact close_bwp hs (by decide)

theorem entry_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 0 8 "entry" entry) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v e _ _ hv
  obtain ⟨x,y⟩ := Bands.inputs hv
  show SemBWP m sponge _ v _ true _ e entry (fun r _ _ => Accepted H m (dgAt cs 0) (dgAt cs 4) (v r.id))
  rw [← x,← y]
  unfold entry next lit
  bstep z hz
  refine (atD_bwp 8).step ?_
  intro a _ _ _ ⟨_,⟨_,_,_,_⟩,ha⟩
  bstep _count hc
  bstep capRows hr
  bstep _rows er
  bstep capCols hf
  bstep _cols ef
  bstep capPosted hp
  bstep _posted ep
  bstep _unit eu
  bstep tag ht
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro d _ _ _ ⟨_,⟨_,_,_,_⟩,hd⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with pre hpre
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,he⟩
  bstep ptr hptr
  bstep one h1
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro w hw
    simp only [DW.wires,dwAt,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro r _ _ _ ⟨_,_,call,_⟩
  have c := call rfl rfl
  dsimp only at c
  rw [h1,hz] at c
  change Columns H m ((dwAt 6).v v) (v r.id) true (w64 0) (v z.id) (d.v v) (join (v z.id) (v z.id)) (join (v z.id) (v z.id)) at c
  rw [hz] at c
  rw [(hd rfl).1] at c
  have start := he rfl
  rw [hpre.1] at start
  simp only [DW.v,hz,ht] at c start
  rw [hz] at hc eu
  rw [hr] at er
  rw [hf] at ef
  rw [hp] at ep
  unfold Accepted
  rw [← ha]
  exact ⟨start,hc,er,ef,ep,eu,c⟩

theorem column_region (H : Comp) :
    RegionSatisfiesContract book sponge (contracts H) (region 2 13 "column" column) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v e _ _ hv
  obtain ⟨x,y,j,a,b,d,f⟩ := inputs hv
  show SemBWP m sponge _ v _ true _ e column (fun r _ _ => rest H m false i cs (v r.id))
  unfold rest
  rw [← x,← y,← j,← a,← b,← d,← f]
  unfold column lit
  dsimp only
  refine (atD_bwp 8).step ?_
  intro header _ _ _ ⟨_,⟨_,_,_,_⟩,ha⟩
  bstep rhs hr
  bstep eq1 he1
  bstep eq2 he2
  bstep cancel hc
  bfrag wideLt_bwp (by wlt) (by wlt) (by wlt) (by wlt) with strict hs
  bstep check hcheck
  bstep _ok ok
  bstep z hz
  bstep three h3
  bstep one h1
  bstep go hg
  bstep col hj
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro w hw
    simp only [DW.wires,dwAt,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro r _ _ _ ⟨_,_,call,_⟩
  have c := call rfl rfl
  dsimp only at c
  rw [hg,hr,maskOf_getLsbD_zero,h3,h1,hz] at c
  rw [hcheck,hr,maskOf_getLsbD_zero] at ok
  by_cases eq : v 10 = v header.b.id
  · simp only [eq,decide_true,ite_true] at c ok
    change (dwAt 2).v v = (dwAt 6).v v ∧ funding H m ((dwAt 2).v v) (v r.id) at c
    exact .contradiction (by rw [← ha]; exact eq) (hs.mp ok) c.1 c.2
  · simp only [decide_eq_true_eq,eq,ite_false] at c ok
    rw [hc,he1,he2,BitVec.getLsbD_and,maskOf_getLsbD_zero,maskOf_getLsbD_zero] at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    change Columns H m ((dwAt 2).v v) (v r.id) true (w64 0) (v col.id) ((dwAt 6).v v)
      (join (v z.id) (v z.id)) (join (v z.id) (v z.id)) at c
    rw [hz,hj] at c
    exact .cancelled (by rw [← ha]; exact eq) (by rw [ok.1,ok.2]) c

theorem facet_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 1 13 "facet" facet) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v e hi _ hv
  obtain ⟨xt,yd,j,a,b,d,f⟩ := inputs hv
  show SemBWP m sponge _ v _ true _ e facet (fun r _ _ => rest H m true i cs (v r.id))
  unfold rest
  rw [← xt,← yd,← j,← a,← b,← d,← f,← hi]
  unfold facet lit
  dsimp only
  bstep z hz
  refine (atD_bwp 8).step ?_
  intro header _ _ _ ⟨_,⟨_,_,_,_⟩,ha⟩
  bstep ptrW hpw
  bstep w hw
  bstep x hx
  bstep top htop
  bstep neg hn
  bstep abs_ habs
  bstep mag hm
  refine (SemBWP.of_semWP (wp_mulW (by wlt) (by wlt))).step ?_
  intro term _ _ _ ⟨_,⟨_,_⟩,lo,high_⟩
  try dsimp only
  refine (wideMux_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro px _ _ _ ⟨_,⟨_,_⟩,hpx⟩
  refine (wideAdd_bwp (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro pos _ _ _ ⟨_,⟨_,_⟩,pos_⟩
  refine (wideMux_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro nx _ _ _ ⟨_,⟨_,_⟩,hnx⟩
  refine (wideAdd_bwp (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro negsum _ _ _ ⟨_,⟨_,_⟩,neg_⟩
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro dig _ _ _ ⟨_,⟨_,_,_,_⟩,hd⟩
  bstep k hk
  bstep below hlt
  bstep one h1
  bstep two h2
  bstep go hg
  bstep ptr hptr
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro wire h
    simp only [DW.wires,dwAt,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro r _ _ _ ⟨_,_,call,_⟩
  have c := call rfl rfl
  dsimp only at c
  rw [hg,hlt,maskOf_getLsbD_zero,h1,h2] at c
  have tail : Columns H m ((dwAt 2).v v) (v r.id) (decide ((v k.id).toNat < (v header.a.id).toNat))
      (v k.id) (v 10) (dig.v v) (readWide v pos) (readWide v negsum) := by
    cases hb : decide ((v k.id).toNat < (v header.a.id).toNat) <;> rw [hb] at c <;> exact c
  have fact : readWide v term = (v mag.id).toNat * (v w.1.id).toNat := by
    unfold readWide
    rw [lo, high_, product]
  have zero : readWide v (z,z) = 0 := by simp only [readWide,hz]; rfl
  have hash : dig.v v = H ((dwAt 6).v v) ⟨v 10,v 0,v x.1.id,0#64⟩ := by
    rw [(hd rfl).1]
    simp only [DW.v,hz]
    try rfl
  have weight := hw.1
  dsimp only [W.toConsPtr] at weight
  rw [hpw] at weight
  rw [hk,hash,pos_,neg_,hpx,hnx,zero,fact,weight,hm,habs,hz,hn,maskOf_getLsbD_zero,htop] at tail
  apply Columns.facet (v x.1.id)
  rw [← ha]
  exact tail

theorem sound (hs : IsComp H Q sponge) {r : SRec} (run : BookSem book mem sponge r)
    (entry : r.region = 0#64) (ok : r.status = 0#64) :
    Accepted H mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  have anch : checkBookAnchors book 0 = true := by
    apply SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel
  have all : ∀ s ∈ book.srcs, RegionSatisfiesContract book sponge (contracts H) s := by
    intro s h
    simp only [book,program,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact entry_region hs
    · exact facet_region hs
    · exact column_region H
    · exact close_region hs
  exact prove_sembook_sound book 0 anch sponge (contracts H) all mem r run entry ok

#assert_std_axioms entry_region facet_region column_region close_region sound

end Margin


open Margin (join readWide product wideAdd_bwp wideLt_bwp)

theorem wideSub_bwp {a b : Wide} (ha : a.1.id < n) (ha' : a.2.id < n) (hb : b.1.id < n) (hb' : b.2.id < n) :
    SemBWP mem sponge CallOk V g true n es (wideSub a b) (fun o n' _ =>
      n ≤ n' ∧ (o.1.id < n' ∧ o.2.id < n') ∧ readWide V o + readWide V b = readWide V a) := by
  unfold wideSub lit
  bfrag wideLt_bwp ha ha' hb hb' with bad hbad
  bstep ok hok
  bstep _ok h
  bstep lt hlt
  bstep one h1
  bstep zero h0
  bstep c hc
  bstep lo hlo
  bstep d hd
  bstep hi hhi
  refine .pure fun _ _ _ => ⟨by omega,⟨by dsimp only; omega,by dsimp only; omega⟩,?_⟩
  have le : readWide V b ≤ readWide V a := by
    apply Nat.le_of_not_lt
    intro lt
    rw [hok,BitVec.getLsbD_not,hbad.mpr lt] at h
    exact absurd h (by decide)
  rw [hlt,maskOf_getLsbD_zero,h1,h0] at hc
  simp only [readWide,join] at le
  simp only [readWide,join,hhi,hd,hlo,hc,BitVec.toNat_sub,decide_eq_true_eq]
  split
  · rw [show (w64 1).toNat = 1 from rfl]; omega
  · rw [show (w64 0).toNat = 0 from rfl]; omega

theorem checkDiv_bwp {num : Wide} {den q : U} (ha : num.1.id < n) (hb : num.2.id < n)
    (hd : den.id < n) (hq : q.id < n) :
    SemBWP mem sponge CallOk V g true n es (checkDiv num den q) (fun _ n' _ =>
      n ≤ n' ∧ 0 < (V den.id).toNat ∧ readWide V num / (V den.id).toNat = (V q.id).toNat) := by
  unfold checkDiv lit
  refine (SemBWP.of_semWP (wp_mulW hq hd)).step ?_
  intro p _ _ _ ⟨_,⟨_,_⟩,l,h⟩
  refine (wideSub_bwp (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro r _ _ _ ⟨_,⟨_,_⟩,sub⟩
  bstep z hz
  bstep _high he
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_,_,hr⟩
  have hr := hr rfl
  refine ⟨by omega, by omega, ?_⟩
  have rem : readWide V r = (V r.1.id).toNat := by simp [readWide,join,he,hz,w64]
  have prod : readWide V p = (V q.id).toNat * (V den.id).toNat := by
    unfold readWide
    rw [l,h,product]
  rw [← sub,rem,prod,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hr,Nat.zero_add]

namespace Gauge

theorem satSub_bwp {a b : U} (ha : a.id < n) (hb : b.id < n) :
    SemBWP mem sponge CallOk V g true n es (satSub a b) (fun o n' _ =>
      n ≤ n' ∧ o.id < n' ∧ (V o.id).toNat = (V a.id).toNat - (V b.id).toNat) := by
  unfold satSub lit
  bstep lt hlt
  bstep z hz
  bstep d hd
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro r _ _ _ ⟨_,hr,_,e⟩
  refine ⟨by omega,hr,?_⟩
  rw [e,hlt,maskOf_getLsbD_zero,hz,hd]
  simp only [decide_eq_true_eq]
  split
  · rw [show (w64 0).toNat = 0 from rfl]; omega
  · exact ProofFission.Book.sub_word (by omega)

theorem capped_bwp {a b cap : U} (ha : a.id < n) (hb : b.id < n) (hc : cap.id < n) :
    SemBWP mem sponge CallOk V g true n es (capped a b cap) (fun o n' _ =>
      n ≤ n' ∧ o.id < n' ∧ (V o.id).toNat = min ((V a.id).toNat * (V b.id).toNat) (V cap.id).toNat) := by
  unfold capped
  refine (SemBWP.of_semWP (wp_mulW ha hb)).step ?_
  intro p _ _ _ ⟨_,⟨_,_⟩,l,h⟩
  bstep nonzero hn
  bfrag ProofFission.Book.minM_bwp (by wlt) (by wlt) with lesser hl
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro r _ _ _ ⟨_,hr,_,e⟩
  refine ⟨by omega,hr,?_⟩
  rw [e,hn,maskOf_getLsbD_zero,h,← product]
  rw [l] at hl
  simp only [decide_eq_true_eq,ne_eq,← BitVec.toNat_inj,join]
  rw [show (0#64).toNat = 0 from rfl]
  split
  · apply (Nat.min_eq_right _).symm
    omega
  · rw [hl]
    congr 1
    omega

#assert_std_axioms wideSub_bwp checkDiv_bwp satSub_bwp capped_bwp

theorem quote_bwp {curve : DW} {age : U} (h : curve.Lt n) (hAge : age.id < n) :
    SemBWP mem sponge CallOk V g true n es (quote curve age) (fun o n' _ =>
      n ≤ n' ∧ o.id < n' ∧ (V o.id).toNat =
      min (((V age.id).toNat - (V curve.a.id).toNat) * (V curve.b.id).toNat) (V curve.c.id).toNat) := by
  unfold quote
  obtain ⟨_,_,_,_⟩ := h
  bfrag satSub_bwp (by wlt) (by wlt) with dt hd
  refine (capped_bwp (by wlt) (by wlt) (by wlt)).weaken ?_
  intro r _ _ _ ⟨_,hr,e⟩
  exact ⟨by omega,hr,by rw [e,hd]⟩

theorem accrue_bwp {cum q : Wide} {amount depth : U}
    (l₁ : cum.1.id < n) (l₂ : cum.2.id < n) (la : amount.id < n)
    (ld : depth.id < n) (q₁ : q.1.id < n) (q₂ : q.2.id < n) :
    SemBWP mem sponge CallOk V g true n es (accrue cum amount depth q) (fun r n' _ =>
      n ≤ n' ∧ (r.1.id < n' ∧ r.2.id < n') ∧ readWide V r =
      readWide V cum + (V amount.id).toNat * 2^62 / (V depth.id).toNat) := by
  unfold accrue lit
  bstep scale hscale
  refine (SemBWP.of_semWP (wp_mulW (by wlt) (by wlt))).step ?_
  intro num _ _ _ ⟨_,⟨_,_⟩,nl,nh⟩
  refine (SemBWP.of_semWP (wp_mulW (by wlt) (by wlt))).step ?_
  intro upper _ _ _ ⟨_,⟨_,_⟩,ul,uh⟩
  bstep z hz
  bstep _zero eq
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_,_,le⟩
  bstep left hl
  refine (checkDiv_bwp (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro _ _ _ _ ⟨_,pos,div⟩
  refine (wideAdd_bwp (by wlt) (by wlt) (by wlt) (by wlt)).weaken ?_
  intro r _ _ _ ⟨_,lt,added⟩
  refine ⟨by omega,lt,?_⟩
  have numval : readWide V num = (V amount.id).toNat * 2^62 := by
    unfold readWide
    rw [nl,nh,product,hscale]; rfl
  have upval : (V upper.1.id).toNat = (V q.2.id).toNat * (V depth.id).toNat := by
    have v := product (V q.2.id) (V depth.id)
    rw [← ul,← uh,eq,hz] at v
    simpa [join,w64] using v
  have split_ : readWide V num = readWide V (num.1,left) +
      (18446744073709551616 * (V q.2.id).toNat) * (V depth.id).toNat := by
    rw [Nat.mul_assoc,← upval]
    simp only [readWide,join,hl,ProofFission.Book.sub_word (le rfl)]
    have := le rfl
    omega
  rw [added,← numval,split_,Nat.add_mul_div_right _ _ pos,div]
  rfl

#assert_std_axioms quote_bwp accrue_bwp

open ProofFission.Book (minM_bwp sub_word)
set_option maxHeartbeats 14000000

structure Snapshot where
  epoch : Dg
  pots : Dg
  cum : Dg
  clocks : Dg
  gain : Word

def snapshot (cs : List Word) : Snapshot :=
  ⟨dgAt cs 4, dgAt cs 8, dgAt cs 12, dgAt cs 16, cs.getD 20 0#64⟩

def snapshotV (v : Nat → Word) : Snapshot :=
  ⟨(dwAt 6).v v,(dwAt 10).v v,(dwAt 14).v v,(dwAt 18).v v,v 22⟩

theorem inputs {cs : List Word} (hv : ∀ i < 21, V (2+i) = cs.getD i 0#64) :
    (dwAt 2).v V = dgAt cs 0 ∧ snapshotV V = snapshot cs := by
  refine ⟨Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide)), ?_⟩
  unfold snapshotV snapshot
  congr 1
  · exact Dg.ext (hv 4 (by decide)) (hv 5 (by decide)) (hv 6 (by decide)) (hv 7 (by decide))
  · exact Dg.ext (hv 8 (by decide)) (hv 9 (by decide)) (hv 10 (by decide)) (hv 11 (by decide))
  · exact Dg.ext (hv 12 (by decide)) (hv 13 (by decide)) (hv 14 (by decide)) (hv 15 (by decide))
  · exact Dg.ext (hv 16 (by decide)) (hv 17 (by decide)) (hv 18 (by decide)) (hv 19 (by decide))
  · exact hv 20 (by decide)

def initial (m : Heap) : Snapshot :=
  ⟨recAt m (w64 16),recAt m (w64 18),recAt m (w64 20),recAt m (w64 22),0#64⟩

def pinned (H : Comp) (m : Heap) : Dg :=
  chainFrom H ⟨w64 0x474155474531,0#64,0#64,0#64⟩ [recAt m (w64 8),recAt m (w64 10),recAt m (w64 12),recAt m (w64 14)]

def commit (H : Comp) (terms : Dg) (s : Snapshot) : Dg := chainFrom H terms [s.epoch,s.pots,s.cum,s.clocks]

def result (H : Comp) (m : Heap) (terms : Dg) (i : Word) (s : Snapshot) (r : Word) : Prop :=
  s.epoch.d = (recAt m (w64 2)).b ∧ s.gain.toNat < 2^62 ∧ Paid m r (commit H terms s) i s.gain 0#64

/-- What each event does. The quote and fee fields have the scale of the
venue. Both cumulative indices are whole double-width Q62 values. -/
structure Event (m : Heap) (s u : Snapshot) (a rate : Dg) (spent room lp cut shares pot back : Word) : Prop where
  time : s.epoch.d.toNat ≤ a.a.toNat
  current : a.a = (recAt m (w64 2)).b
  period : a.a.toNat / (recAt m (w64 8)).b.toNat = a.b.toNat
  used : spent = if a.b = s.epoch.a then s.epoch.b else 0#64
  budget : room.toNat = min ((recAt m (w64 10)).b - spent).toNat (s.epoch.c.toNat - (recAt m (w64 10)).a.toNat)
  liquidity : let t := recAt m (w64 8)
              t.d.toNat * (t.c.toNat - t.a.toNat) / t.c.toNat = a.c.toNat
  patronage : lp.toNat = min (a.c.toNat * (a.a.toNat - s.epoch.d.toNat)) room.toNat
  epoch : u.epoch.a = a.b ∧ u.epoch.b.toNat = spent.toNat + lp.toNat ∧ u.epoch.c = s.epoch.c - lp ∧ u.epoch.d = a.a
  income : join u.cum.c u.cum.d = join s.cum.c s.cum.d + lp.toNat * 2^62 / (recAt m (w64 8)).a.toNat
  compile : a.d.toNat * (recAt m (w64 10)).c.toNat / 10000 = rate.a.toNat
  keeper : a.d.toNat * (recAt m (w64 10)).d.toNat / 10000 = rate.b.toNat
  split : cut.toNat = rate.a.toNat + rate.b.toNat ∧ cut.toNat ≤ a.d.toNat ∧ shares.toNat = a.d.toNat - cut.toNat
  fees : join u.cum.a u.cum.b = join s.cum.a s.cum.b + shares.toNat * 2^62 / (recAt m (w64 8)).a.toNat
  keeperPot : pot.toNat = s.pots.c.toNat + rate.b.toNat
  rebate : let k := recAt m (w64 12)
           back.toNat = min (min (((a.a - s.clocks.a).toNat - k.a.toNat) * k.b.toNat) k.c.toNat) (min pot.toNat cut.toNat)
  pots : u.pots.a.toNat = s.pots.a.toNat + shares.toNat ∧ u.pots.b.toNat = s.pots.b.toNat + lp.toNat ∧
         u.pots.c = pot - back ∧ u.pots.d.toNat = s.pots.d.toNat + rate.a.toNat
  news : let c := recAt m (w64 14)
         rate.c.toNat = min (min (((a.a - s.clocks.b).toNat - c.a.toNat) * c.b.toNat) c.c.toNat) (room - lp).toNat
  bounty : rate.d.toNat = min (recAt m (w64 12)).d.toNat u.pots.d.toNat
  clocks : u.clocks = ⟨if a.d ≠ 0#64 then a.a else s.clocks.a, s.clocks.b, rate.c, rate.d⟩
  cash : u.gain.toNat = s.gain.toNat + (a.d.toNat - back.toNat)

inductive Epoch (H : Comp) (m : Heap) (terms : Dg) (r : Word) : Bool → Word → Snapshot → Prop
  | done {i s} (fin : result H m terms i s r) : Epoch H m terms r false i s
  | step {i s u a rate spent room lp cut shares pot back} (ev : Event m s u a rate spent room lp cut shares pot back)
      (rest : Epoch H m terms r (decide ((i + 1#64).toNat < (recAt m (w64 24)).a.toNat)) (i + 1#64) u) :
      Epoch H m terms r true i s

def Accepted (H : Comp) (m : Heap) (pre terms : Dg) (r : Word) : Prop :=
  terms = pinned H m ∧ pre = commit H terms (initial m) ∧
  0 < (recAt m (w64 24)).a.toNat ∧ (recAt m (w64 24)).a.toNat < 2^58 ∧
  0 < (recAt m (w64 8)).a.toNat ∧
  (initial m).epoch.b.toNat ≤ (recAt m (w64 10)).b.toNat ∧
  (initial m).clocks.a.toNat ≤ (initial m).epoch.d.toNat ∧
  (initial m).clocks.b.toNat ≤ (initial m).epoch.d.toNat ∧
  Epoch H m terms r true 0#64 (initial m)

def contracts (H : Comp) : BookContracts book
  | 0, m, _, _, cs, r => Accepted H m (dgAt cs 0) (dgAt cs 4) r
  | 1, m, i, _, cs, r => Epoch H m (dgAt cs 0) r true i (snapshot cs)
  | 2, m, i, _, cs, r => result H m (dgAt cs 0) i (snapshot cs) r
  | _, _, _, _, _, _ => True

theorem close_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 2 21 "close" close) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v e hi _ hv
  obtain ⟨x,y⟩ := inputs hv
  simp only [contracts, ← x, ← y, ← hi]
  exact close_bwp hs (by decide)

/- Derive a wire bound by following the SSA sizes in the WP context.
Only a closed input index needs computation. -/
open Lean Meta Elab Tactic in
elab "venue_lt" : tactic => withMainContext do
  let goal ← getMainGoal
  let t ← instantiateMVars (← goal.getType)
  let xs := t.getAppArgs
  let x := xs[xs.size-2]!
  let mut stop := xs[xs.size-1]!
  let mut path : Array Expr := #[]
  let mut start_ : Option Expr := none
  let ctx := (← getLCtx).getFVarIds
  for id in ctx.reverse do
    let d ← id.getDecl
    let tp := d.type.consumeMData
    let args := tp.getAppArgs
    if args.size < 2 || args[args.size-1]! != stop then continue
    let left := args[args.size-2]!
    if tp.isAppOf ``LT.lt && (← isDefEq left x) then
      start_ := some d.toExpr
      break
    if tp.isAppOf ``LE.le then
      path := path.push d.toExpr
      stop := left
  let mut proof ← match start_ with
    | some pf => pure pf
    | none => do
      let base ← mkAppM ``LT.lt #[x,stop]
      if base.hasFVar then throwError "no SSA bound for {base}"
      mkDecideProof base
  for h in path.reverse do
    proof ← mkAppM ``Nat.lt_of_lt_of_le #[proof,h]
  goal.assign proof
  replaceMainGoal []

macro "vlt" : tactic => `(tactic| first | venue_lt | wlt)

macro "gread" k:num w:ident h:ident : tactic => `(tactic| (
  refine (atD_bwp $k).step ?_
  intro $w _ _ _ ⟨_,⟨_,_,_,_⟩,$h⟩
  try dsimp only))

macro "gle" h:ident : tactic => `(tactic| (
  refine (SemBWP.of_semWP (wp_requireLeW (by vlt) (by vlt))).step ?_
  intro _ _ _ _ ⟨_,_,$h⟩
  replace $h := guard_true $h
  try dsimp only))

theorem entry_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 0 8 "entry" entry) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v e _ _ hv
  obtain ⟨x,y⟩ := Bands.inputs hv
  show SemBWP m sponge _ v _ true _ e entry (fun r _ _ => Accepted H m (dgAt cs 0) (dgAt cs 4) (v r.id))
  rw [← x,← y]
  unfold entry next lit
  bstep z hz
  gread 8 t ht
  gread 10 budget hb
  gread 12 keeper hk
  gread 14 relay hr
  gread 16 epoch he
  gread 18 pots hp
  gread 20 cum hc
  gread 22 clocks hl
  bstep tag htag
  refine (chainM_bwp hs _ (by dlt) (by dall)).step ?_
  intro terms _ _ _ ⟨_,⟨_,_,_,_⟩,hterms⟩
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,pin⟩
  bfrag chainM_bwp hs _ (by dlt) (by dall) with pre opening
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,eq⟩
  bstep _depth depth
  bstep _period period
  bstep _goal target
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with sum add
  bstep den hden
  gle parts
  gle limit
  gle clock1
  gle clock2
  gread 24 n hn
  bstep _count nonempty
  bstep max_ hm
  bstep _bound small
  bstep ptr hptr
  bstep one h1
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro w hw
    simp only [DW.wires,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> vlt
  intro r _ _ _ ⟨_,_,call,_⟩
  have c := call rfl rfl
  dsimp only at c
  rw [h1] at c
  change Epoch H m (terms.v v) (v r.id) true (v z.id)
    ⟨epoch.v v,pots.v v,cum.v v,clocks.v v,v z.id⟩ at c
  have first := eq rfl
  rw [opening.1] at first
  have pin_ := pin rfl
  have entered := (hterms rfl).1
  rw [hz] at depth nonempty c
  rw [hm] at small
  unfold Accepted pinned initial commit
  rw [← pin_,← ht,← hb,← hk,← hr,← he,← hp,← hc,← hl,← hn]
  refine ⟨?_,first,nonempty,small,depth,limit,clock1,clock2,c⟩
  rw [entered]
  simp only [DW.v,hz,htag,List.map_cons,List.map_nil]
  try rfl

/-- Checked division of a product gives the mathematical quotient, including
when multiplying the two words would overflow a machine word. -/
theorem product_div {x y den q : U} {p : Wide} (a : V p.1.id = low (V x.id) (V y.id))
    (b : V p.2.id = high (V x.id) (V y.id)) (e : readWide V p / (V den.id).toNat = (V q.id).toNat) :
    (V x.id).toNat * (V y.id).toNat / (V den.id).toNat = (V q.id).toNat := by
  unfold readWide at e
  rw [a,b,product] at e
  exact e

theorem widen_bwp {x : U} (hx : x.id < n) :
    SemBWP mem sponge CallOk V g true n es (widen x) (fun y n' _ =>
      n ≤ n' ∧ (y.1.id < n' ∧ y.2.id < n') ∧ readWide V y = (V x.id).toNat) := by
  unfold widen lit
  bstep z hz
  refine .pure fun _ _ _ => ⟨by omega,⟨by dsimp only; omega,by dsimp only; omega⟩,?_⟩
  simp [readWide,join,hz,w64]


#assert_std_axioms entry_region close_region
end Gauge

end PanZk.Zkvm.GeneralVenueBook
