-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.ClmmParts

/-! # The ends of the pool's book: the opening, the ticks and the commitment after -/

namespace PanZk.Zkvm.ProofFission.Clmm

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

theorem clmm_end_region (hs : IsComp H Q sponge) : RegionSatisfiesContract clmmFissionBook sponge (clmmContracts H Q) endSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have c0 : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have c1 : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have c2 : DW.v V (dwAt 10) = dgAt cs 8 := Dg.ext (hvc 8 (by decide)) (hvc 9 (by decide)) (hvc 10 (by decide)) (hvc 11 (by decide))
  have c3 : DW.v V (dwAt 14) = dgAt cs 12 := Dg.ext (hvc 12 (by decide)) (hvc 13 (by decide)) (hvc 14 (by decide)) (hvc 15 (by decide))
  have h16 : V 18 = cs.getD 16 0#64 := hvc 16 (by decide)
  have h17 : V 19 = cs.getD 17 0#64 := hvc 17 (by decide)
  have h18 : V 20 = cs.getD 18 0#64 := hvc 18 (by decide)
  clear hvc hcs
  show SemBWP mem sponge _ V _ true _ es₁ endProg (fun r _ _ => End H Q mem (dgAt cs 0) (dgAt cs 4) (dgAt cs 12) (dgAt cs 8)
    (cs.getD 16 0#64) (cs.getD 17 0#64) (cs.getD 18 0#64) (V r.id))
  rw [← c0, ← c1, ← c2, ← c3, ← h16, ← h17, ← h18]
  unfold endProg
  dsimp only [W.fromConsPtr, W.fromHashPtr]
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro s0 _ _ _ ⟨_, _, _, _, v0⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro s1 _ _ _ ⟨_, _, _, _, v1⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro cnt _ _ _ ⟨_, _, _, _, v2⟩
  bstep zero h0
  bstep tag h1
  bfrag hashD_bwp hs (by dlt) (by dlt) with a₁ e1
  bfrag hashD_bwp hs (by dlt) (by dlt) with a₂ e2
  bfrag hashD_bwp hs (by dlt) (by dlt) with r e3
  bfrag allocD_bwp (by dlt) with post h3
  bstep x h4
  bstep y h5
  bstep d0 h6
  bstep d1 h7
  bstep c6 e6
  bstep c5 e5
  bstep c4 e4
  bstep c3 e3'
  bstep c2 e2'
  bstep c1 e1'
  bstep c0 e0'
  bstep ret er
  refine .pure fun _ _ _ => ?_
  simp only [dwv (a := tag), h0, h1] at e3
  rw [e2.1, e1.1] at e3
  rw [e1.1] at e2
  refine ⟨⟨e1.2, e2.2, e3.2⟩, ?_, ?_⟩
  · rw [er]; exact h3.trans e3.1
  · rw [er]
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, e0', e1', e2', e3', e4, e5, e6, h7, h6, h5, h4]
    rw [show V s0.id = V 18 from v0, show V s1.id = V 19 from v1, show V cnt.id = V 20 from v2]
    rfl

set_option maxHeartbeats 800000 in
theorem clmm_tick_region (hs : IsComp H Q sponge) : RegionSatisfiesContract clmmFissionBook sponge (clmmContracts H Q) tickSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ ha0 ha1 hvc
  have h0 : V 2 = cs.getD 0 0#64 := hvc 0 (by decide)
  have h1 : V 3 = cs.getD 1 0#64 := hvc 1 (by decide)
  have c1 : DW.v V (dwAt 4) = dgAt cs 2 := Dg.ext (hvc 2 (by decide)) (hvc 3 (by decide)) (hvc 4 (by decide)) (hvc 5 (by decide))
  clear hvc hcs
  show SemBWP mem sponge _ V _ true _ es₁ tickProg (fun r _ _ => Ticks H Q mem a0 a1 (two (cs.getD 0 0#64) (cs.getD 1 0#64)) (dgAt cs 2) (V r.id))
  rw [← h0, ← h1, ← c1, ← ha0, ← ha1]
  unfold tickProg
  dsimp only
  refine (SemBWP.of_semWP (wp_arg0W _ (by wlt))).step ?_
  intro p _ _ _ ⟨_, _, _, _, v0⟩
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, v1⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro p0 _ _ _ ⟨_, _, _, _, v2⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro p1 _ _ _ ⟨_, _, _, _, v3⟩
  have v0 : V p.id = V 0 := v0
  have v1 : V n.id = V 1 := v1
  have v2 : V p0.id = V 2 := v2
  have v3 : V p1.id = V 3 := v3
  bstep zero k0
  bstep one k1
  bstep high_ k2
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro t _ _ _ ⟨_, ht, et⟩
  have ⟨_, _, _, _⟩ := ht
  have et := et rfl
  bstep nz e1
  bstep u₀ e2
  bstep u₁ thigh
  refine (ltL_bwp k0 k1 (by omega) (by omega) (.cons (by omega) (.cons (by omega) .nil)) (.cons (by omega) (.cons (by omega) .nil))
    (by simp only [List.length_cons])).step ?_
  intro up _ _ _ ⟨_, _, e3⟩
  bstep u₂ rises
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro h _ _ _ ⟨_, hh, eh⟩
  have eh := eh rfl
  have ⟨_, _, _, _⟩ := hh
  bstep n' e4
  bstep more e5
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bstep p' e6
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro z hz
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro r _ _ _ ⟨_, _, e7, _⟩
  bstep ends e8
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine (allocD_bwp (by dlt)).weaken ?_
  intro e _ _ _ ⟨_, _, e9⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro ret _ _ _ ⟨_, _, _, e10⟩
  rw [e1, maskOf_getLsbD_zero, decide_eq_true_eq, v1] at e2
  rw [e3, maskOf_getLsbD_zero, decide_eq_true_eq, val_two, val_two, v2, v3] at rises
  rw [k2] at thigh
  have thigh : (V t.b.id).toNat < 4294967296 := thigh
  have price : (tickOf (t.v V)).price < high := by
    have := (V t.a.id).isLt
    show two (V t.a.id) (V t.b.id) < 2 ^ 96
    unfold two; omega
  rw [v0] at et
  have n0 : (V 1).toNat ≠ 0 := word_ne_zero.1 e2
  have n_ : (V n'.id).toNat = (V 1).toNat - 1 := by rw [e4, k1, v1]; exact sub_word (by rw [toNat1]; omega)
  rw [e5, maskOf_getLsbD_zero] at e10
  rw [Bool.true_and, e5, maskOf_getLsbD_zero] at e7
  rw [Bool.true_and, e8, e5, mask_not, maskOf_getLsbD_zero] at e9
  dsimp only [W.fromHashPtr] at e10
  rw [e10]
  by_cases z : V n'.id = 0#64
  · have one_ : (V 1).toNat = 1 := by rw [z, toNat0] at n_; omega
    have c := e9 (by simp [z])
    simp only [z, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨[t.v V], one_.symm, ⟨et.symm, trivial⟩, ⟨rises, price, trivial⟩, ⟨eh.2, trivial⟩, by rw [c, eh.1]; rfl⟩
  · have c := e7 (by simp [z]) rfl
    dsimp only at c
    rw [k1] at c
    change Ticks H Q mem (V p'.id) (V n'.id) (two (V t.a.id) (V t.b.id)) (h.v V) (V r.id) at c
    obtain ⟨ks, len, rd, rise, ch, ro⟩ := c
    rw [eh.1] at ch ro
    simp only [z, ne_eq, not_false_eq_true, decide_true, ite_true]
    refine ⟨t.v V :: ks, by rw [List.length_cons, len, n_]; omega, ⟨et.symm, ?_⟩, ⟨rises, price, rise⟩, ⟨eh.2, ch⟩, ro⟩
    rw [← v0, ← e6]; exact rd

#assert_std_axioms clmm_end_region clmm_tick_region

end PanZk.Zkvm.ProofFission.Clmm
