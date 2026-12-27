-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.GeneralVenueBook
import PanZk.Zkvm.SolanaSquaredBook.Rules
import PanZk.Zkvm.ProofFission.Lane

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
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, Dg.words, DW.v, List.append]
  simp only [W.toConsPtr, hs, w64] at hl
  simp only [hl.1,hl.2]
  try rfl

#assert_std_axioms finish_bwp

end PanZk.Zkvm.GeneralVenueBook
