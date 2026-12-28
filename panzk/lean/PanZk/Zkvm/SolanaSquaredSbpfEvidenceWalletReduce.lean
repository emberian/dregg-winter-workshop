-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceWalletArithmetic
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInduction

/-! Region 40 of the emitted sBPF evidence book. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}

namespace Wallet

theorem four {α : Type} {l : List α} (h : l.length = 4) :
    ∃ a b c d, l = [a,b,c,d] := by
  match l, h with
  | [a,b,c,d], _ => exact ⟨a,b,c,d,rfl⟩

private theorem carries {V : Nat → Word} {cs : List Word} (len : cs.length = 8)
    (hc : ∀ i < 8, V (2 + i) = cs.getD i 0#64) :
    vs V (dwAt 2).wires = cs.take 4 ∧ vs V (dwAt 6).wires = cs.drop 4 := by
  match cs, len with
  | [a,b,c,d,e,f,g,h], _ =>
    change [V 2,V 3,V 4,V 5] = [a,b,c,d] ∧ [V 6,V 7,V 8,V 9] = [e,f,g,h]
    rw [hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide),
        hc 4 (by decide), hc 5 (by decide), hc 6 (by decide), hc 7 (by decide)]
    exact ⟨rfl,rfl⟩

theorem cells_second (mem : Heap) (ptr : Word) :
    (heapWords mem ptr 4).drop 4 = heapWords mem (ptr + 2#64) 2 := by
  change heapWords mem (ptr + 1#64 + 1#64) 2 = _
  rw [BitVec.add_assoc]
  rfl

set_option maxHeartbeats 650000 in
private theorem compare_bwp {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {z : Wire} {q r left : Words} (hz : z.id < n) (vz : V z.id = 0#64)
    (bq : Below q n) (br : Below r n) (bl : Below left n)
    (lq : q.length = 4) (lr : r.length = 4) (ll : left.length = 9) :
    SemBWP mem sponge CallOk V g true n es (do
      requireEqW (← shrW (idx r 3) 63) z
      let up ← [0,1,2,3].mapM fun i => do shlW (idx q i) 63
      let down ← [0,1,2,3].mapM fun i => do shrW (idx q i) 1
      sameL left [idx r 0, idx r 1, idx r 2, ← idx r 3 ^w idx up 0,
        ← idx down 0 ^w idx up 1, ← idx down 1 ^w idx up 2, ← idx down 2 ^w idx up 3, idx down 3, z]
      pure z)
      (fun ret _ _ => V ret.id = 0#64 ∧
        val V left = val V r + 2 ^ 255 * val V q ∧ val V r < 2 ^ 255) := by
  obtain ⟨a,b,c,t,rfl⟩ := four lr
  obtain ⟨u,v,w,x,rfl⟩ := four lq
  have ha := br.head
  have hb := br.tail.head
  have hc := br.tail.tail.head
  have ht := br.tail.tail.tail.head
  have hu := bq.head
  have hv := bq.tail.head
  have hw := bq.tail.tail.head
  have hx := bq.tail.tail.tail.head
  simp only [List.mapM_cons, List.mapM_nil, sem_bind_assoc, sem_pure_bind]
  refine (SemBWP.of_semWP (wp_shrW ht)).step ?_
  intro top n₁ _ l₁ ⟨_, bt, _, vt⟩
  refine (SemBWP.of_semWP (wp_requireEqW bt (by omega))).step ?_
  intro _ n₂ _ l₂ ⟨_, _, check⟩
  have high : V t.id >>> 63 = 0#64 := vt.symm.trans ((check rfl).trans vz)
  refine (SemBWP.of_semWP (wp_shlW (a := u) (by omega))).step ?_
  intro upu n3 _ le3 ⟨_, hupu, _, vupu⟩
  refine (SemBWP.of_semWP (wp_shlW (a := v) (by omega))).step ?_
  intro upv n4 _ le4 ⟨_, hupv, _, vupv⟩
  refine (SemBWP.of_semWP (wp_shlW (a := w) (by omega))).step ?_
  intro upw n5 _ le5 ⟨_, hupw, _, vupw⟩
  refine (SemBWP.of_semWP (wp_shlW (a := x) (by omega))).step ?_
  intro upx n6 _ le6 ⟨_, hupx, _, vupx⟩
  refine (SemBWP.of_semWP (wp_shrW (a := u) (by omega))).step ?_
  intro dnu n7 _ le7 ⟨_, hdnu, _, vdnu⟩
  refine (SemBWP.of_semWP (wp_shrW (a := v) (by omega))).step ?_
  intro dnv n8 _ le8 ⟨_, hdnv, _, vdnv⟩
  refine (SemBWP.of_semWP (wp_shrW (a := w) (by omega))).step ?_
  intro dnw n9 _ le9 ⟨_, hdnw, _, vdnw⟩
  refine (SemBWP.of_semWP (wp_shrW (a := x) (by omega))).step ?_
  intro dnx n10 _ le10 ⟨_, hdnx, _, vdnx⟩
  refine (SemBWP.of_semWP (wp_xorW (a := t) (b := upu) (by omega) (by omega))).step ?_
  intro mid0 n11 _ le11 ⟨_, hm0, _, vm0⟩
  refine (SemBWP.of_semWP (wp_xorW (a := dnu) (b := upv) (by omega) (by omega))).step ?_
  intro mid1 n12 _ le12 ⟨_, hm1, _, vm1⟩
  refine (SemBWP.of_semWP (wp_xorW (a := dnv) (b := upw) (by omega) (by omega))).step ?_
  intro mid2 n13 _ le13 ⟨_, hm2, _, vm2⟩
  refine (SemBWP.of_semWP (wp_xorW (a := dnw) (b := upx) (by omega) (by omega))).step ?_
  intro mid3 n14 _ le14 ⟨_, hm3, _, vm3⟩
  have rhs : Below [a,b,c,mid0,mid1,mid2,mid3,dnx,z] n14 := by
    repeat refine Below.cons (by omega) ?_
    exact Below.nil
  refine (bwp_sameL_eq rfl (bl.mono (by omega)) rhs ll).step ?_
  intro _ _ _ _ ⟨_, eq⟩
  refine .pure fun _ _ _ => ⟨vz, ?_⟩
  change valN (vs V left) = _ ∧ _
  rw [eq]
  change valN [V a.id,V b.id,V c.id,V mid0.id,V mid1.id,V mid2.id,V mid3.id,V dnx.id,V z.id] = _ ∧ _
  rw [vm0,vm1,vm2,vm3,vupu,vupv,vupw,vupx,vdnu,vdnv,vdnw,vdnx,vz]
  exact packed_rhs (V a.id) (V b.id) (V c.id) (V t.id) (V u.id) (V v.id) (V w.id) (V x.id) high

private theorem on_bit {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {m : SemM Wire} {e : Word} {P : Wire → Nat → ESt → Prop}
    (proof : e.toNat ≤ 1 → SemBWP mem sponge CallOk V g true n es m P) :
    SemBWP mem sponge CallOk V g true n es m (fun w k st => e.toNat ≤ 1 → P w k st) :=
  ⟨fun len lt active agree status log bit => (proof bit).hold len lt active agree status log⟩

end Wallet

open Wallet

set_option maxHeartbeats 650000 in
theorem reduces_bwp : RegionBWP mem sponge CallOk 8 reduces (ReducesOk mem) := by
  intro V es ptr e cs len h0 h1 hc
  unfold ReducesOk
  refine on_bit (e := e) ?_
  intro bit
  obtain ⟨va,vb⟩ := carries len hc
  have ha : Below (dwAt 2).wires 11 := wires_lt (dwAt_lt (by decide))
  have hb : Below (dwAt 6).wires 11 := wires_lt (dwAt_lt (by decide))
  unfold reduces k
  refine (SemBWP.of_semWP (wp_arg0W _ (by decide))).step ?_
  intro at_ _ _ _ ⟨_, _, _, hat, vat⟩
  refine (SemBWP.of_semWP (wp_arg1W _ (by omega))).step ?_
  intro add _ _ _ ⟨_, _, _, he, ve⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n₁ _ le₁ ⟨_, hz, _, vz⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro one n₂ _ le₂ ⟨_, ho, _, vo⟩
  refine (bwp_cellsM_val rfl 4 (p := at_) (by omega)).step ?_
  intro l n₃ _ le₃ ⟨_, bl, ll, vl⟩
  rw [vat,h0] at vl
  let q := l.take 4
  let r := l.drop 4
  have bq : Below q n₃ := take_lt bl 4
  have br : Below r n₃ := drop_lt bl 4
  have lq : q.length = 4 := by simp [q,ll]
  have lr : r.length = 4 := by simp [r,ll]
  have vq : vs V q = heapWords mem ptr 2 := by
    change (l.take 4).map (fun w => V w.id) = _
    rw [List.map_take, show l.map (fun w => V w.id) = _ from vl]
    rfl
  have vr : vs V r = heapWords mem (ptr + 2#64) 2 := by
    change (l.drop 4).map (fun w => V w.id) = _
    rw [List.map_drop, show l.map (fun w => V w.id) = _ from vl, cells_second]
  have zval : (V z.id).toNat = 0 := by rw [vz]; rfl
  have start : val V (List.replicate 5 z) = 0 := val_pad vz [] 5
  refine (timesL_bwp vz vo (dwAt 6).wires (dwAt 2).wires (List.replicate 5 z) (by omega) (by omega) (hb.mono (by omega))
    (ha.mono (by omega)) (below_zeros (by omega) 5) rfl (by rw [start]; decide)).step ?_
  intro prod n₄ _ le₄ ⟨_, bp, lp, vp⟩
  rw [start, Nat.zero_add] at vp
  change prod.length = 9 at lp
  refine (movedUp_bwp (k := 4) (by decide) q (s := z) (by omega)
    (by rw [zval]; decide) (bq.mono (by omega))).step ?_
  intro up n₅ _ le₅ ⟨_, bu, lu, vu⟩
  refine (movedUp_bwp (k := 1) (by decide) q (s := z) (by omega)
    (by rw [zval]; decide) (bq.mono (by omega))).step ?_
  intro dbl n₆ _ le₆ ⟨_, bd, ld, vd⟩
  refine (addL_bwp vz vo up dbl (by omega) (by omega) (bu.mono le₆) bd
    (c := z) (by omega) (by omega) (lu.trans ld.symm)).step ?_
  intro ⟨s,sc⟩ n₇ _ le₇ ⟨_, ⟨bs,_⟩, ls, _, eqs⟩
  dsimp only at bs ls eqs ⊢
  refine (addL_bwp vz vo s (q ++ [z]) (by omega) (by omega) bs
    (below_append (bq.mono (by omega)) (.cons (by omega) .nil))
    (c := add) (by omega) (by rw [ve,h1]; exact bit) (by simp [ls,lu])).step ?_
  intro ⟨more,mc⟩ n₈ _ le₈ ⟨_, ⟨bm,_⟩, lm, _, eqm⟩
  dsimp only at bm lm eqm ⊢
  refine (addL_bwp vz vo prod (more ++ List.replicate 4 z) (by omega) (by omega)
    (bp.mono (by omega)) (below_append bm (below_zeros (by omega) 4))
    (c := z) (by omega) (by omega) (by simp [lm,ls,lu,lq,lp])).step ?_
  intro ⟨left,lc⟩ n₉ _ le₉ ⟨_, ⟨bleft,_⟩, lleft, _, eql⟩
  dsimp only at bleft lleft eql ⊢
  refine (compare_bwp (by omega) vz (bq.mono (by omega)) (br.mono (by omega))
    bleft lq lr (lleft.trans lp)).weaken ?_
  intro ret _ _ _ ⟨hret,packed,small⟩
  refine ⟨hret, ?_⟩
  simp only [lu,lq,vu,vd,zval,Nat.zero_add] at eqs
  rw [ls,lu,lq,show q ++ [z] = q ++ List.replicate 1 z from rfl,val_pad vz,ve,h1] at eqm
  rw [lp,vp,val_pad vz,zval] at eql
  have qsmall := val_lt (V := V) q
  rw [lq] at qsmall
  have sum := reduction_sum (val_lt (V := V) (dwAt 2).wires)
    (val_lt (V := V) (dwAt 6).wires) qsmall bit eqs eqm eql
  change valN (cs.take 4) * valN (cs.drop 4) + e.toNat = _ ∧ _
  rw [← va, ← vb, ← vq, ← vr]
  exact ⟨reduction_eq (sum.symm.trans packed),small⟩

theorem reduces_provides :
    Provides (BookSem sbpfEvidenceBook mem sponge) 40 8 (ReducesOk mem) :=
  provides_of_bwp (prog := reduces) (name := "reduces")
    (show reducesSrc ∈ outerSrcs by simp [outerSrcs]) (fun _ _ => reduces_bwp)

#assert_std_axioms reduces_bwp reduces_provides

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
