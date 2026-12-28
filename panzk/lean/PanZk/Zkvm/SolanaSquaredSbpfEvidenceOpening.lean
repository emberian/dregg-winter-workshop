-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCommon

/-! Bind the instance to the precise words consumed by the chain-name check.
Retain both pairs of permutation queries for a later manifest comparison. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false
section Helpers
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem bwp_bookPermW_logged (hp : MlDsaBook.IsPerm sponge) {l : List (W .u64)}
    (len : l.length = 25) (hl : Below l n) :
    SemBWP mem sponge CallOk V g gVal n es (Book.permW l)
      (fun o n' _ => n ≤ n' ∧ (o.length = 25 ∧ Below o n') ∧
        vs V o = p12List (vs V l) ∧ sponge (vs V l ++ p12List (vs V l))) := by
  exact (bwp_permW_logged hp hl len).weaken fun o n' _ _ ⟨hlt, bo, lo, vo, hsp⟩ =>
    ⟨Nat.le_of_lt hlt, ⟨lo, bo⟩, vo, hsp⟩

theorem bwp_twoBlocksM_logged (hp : MlDsaBook.IsPerm sponge) {l : List (W .u64)} {zero : W .u64}
    (len : l.length = 34) (hl : Below l n) (hz : zero.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g gVal n es (twoBlocksM l zero)
      (fun o n' _ => n ≤ n' ∧ (o.length = 25 ∧ Below o n') ∧
        vs V o = twoBlocks p12List (vs V l) ∧
        ∀ s ∈ twoBlocksStates (vs V l), s.length = 25 ∧ sponge (s ++ p12List s)) := by
  unfold twoBlocksM twoBlocks twoBlocksStates
  have hb0 : Below (l.take 17 ++ List.replicate 8 zero) n := fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · exact hl w (List.mem_of_mem_take hw)
    · rw [(List.mem_replicate.1 hw).2]; exact hz
  refine (bwp_bookPermW_logged hp (by simp [len]) hb0).step fun st n1 _ _ ⟨l1, ⟨lst, bst⟩, vst, hsp1⟩ => ?_
  refine (xorsW_bwp (take_lt bst 17) (drop_lt (below_mono hl l1) 17)).step fun x n2 _ _ ⟨l2, ⟨lx, bx⟩, vx⟩ => ?_
  have hlx : x.length = 17 := by simp [lx, lst, len]
  have hb1 : Below (x ++ st.drop 17) n2 := fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · exact bx w hw
    · exact Nat.lt_of_lt_of_le (bst w (List.mem_of_mem_drop hw)) l2
  refine (bwp_bookPermW_logged hp (by simp [hlx, lst]) hb1).weaken fun o n3 _ _ ⟨l3, ⟨lo, bo⟩, vo, hsp2⟩ => ?_
  have hvs0 : vs V (l.take 17 ++ List.replicate 8 zero) = (vs V l).take 17 ++ List.replicate 8 0#64 := by
    simp [vs, List.map_take, z]
  have hvs1 : vs V (x ++ st.drop 17) = absorbed (p12List ((vs V l).take 17 ++ List.replicate 8 0#64)) ((vs V l).drop 17) := by
    rw [vs, List.map_append]
    change x.map (fun w => V w.id) ++ (st.drop 17).map (fun w => V w.id) = _
    rw [vx, List.map_take, List.map_drop, List.map_drop]
    change List.zipWith (· ^^^ ·) ((vs V st).take 17) ((vs V l).drop 17) ++ (vs V st).drop 17 = _
    rw [vst, hvs0]; rfl
  refine ⟨by omega, ⟨lo, bo⟩, by rw [vo, hvs1], fun s hs => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · rw [← hvs0]; exact ⟨by simp [vs, len], hsp1⟩
  · rw [← hvs1]; exact ⟨by simp [vs, hlx, lst], hsp2⟩

set_option maxHeartbeats 2000000 in
theorem hereM_exact_bwp (hp : MlDsaBook.IsPerm sponge) {p : W .u64} {inst : DW} {zero : W .u64}
    (h1 : p.id < n) (h2 : inst.Lt n) (hz : zero.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (hereM p inst zero)
      (fun o n' _ => n ≤ n' ∧ (o.1.id < n' ∧ o.2.1.id < n' ∧ o.2.2.id < n') ∧
        RunsHere p12List (inst.v V) (V o.1.id, V o.2.1.id, V o.2.2.id) ∧
        ((heapWords mem (V p.id) 7).getD 6 0#64).toNat < 2 ^ 16 ∧
        ((heapWords mem (V p.id) 7).getD 13 0#64).toNat < 2 ^ 16 ∧
        inst.v V = instanceOfOpening ((heapWords mem (V p.id) 7).take 7) ((heapWords mem (V p.id) 7).drop 7)
          (heapWords mem (V p.id + 7#64) 3) ∧
        (∀ s ∈ twoBlocksStates (solanaBlocks (d50OfList ((heapWords mem (V p.id) 7).take 7))
              (d50OfList ((heapWords mem (V p.id) 7).drop 7))) ++
            twoBlocksStates (instanceBlocks
              (headD50 (twoBlocks p12List (solanaBlocks (d50OfList ((heapWords mem (V p.id) 7).take 7))
                (d50OfList ((heapWords mem (V p.id) 7).drop 7)))))
              (heapWords mem (V p.id + 7#64) 3)),
          s.length = 25 ∧ sponge (s ++ p12List s))) := by
  unfold hereM
  refine (bwp_cellsM_val rfl 10 h1).step fun l n0 _ _ ⟨_, hl, len, vmem⟩ => ?_
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := twenty len
  have hl' : ∀ w ∈ [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19], w.id < n0 := hl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl'
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19⟩ := hl'
  have r : ∀ z : W .u64, List.getD [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] 6 z = a6 ∧
      List.getD [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] 7 z = a7 ∧
      List.getD [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] 8 z = a8 ∧
      List.getD [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] 9 z = a9 ∧
      List.getD [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] 13 z = a13 ∧
      List.getD [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] 19 z = a19 :=
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have t : List.take 7 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] = [a0, a1, a2, a3, a4, a5, a6] ∧
      List.take 7 (List.drop 7 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]) = [a7, a8, a9, a10, a11, a12, a13] ∧
      List.drop 14 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] = [a14, a15, a16, a17, a18, a19] :=
    ⟨rfl, rfl, rfl⟩
  dsimp only
  rw [(r zero).1, (r zero).2.1, (r zero).2.2.1, (r zero).2.2.2.1, (r zero).2.2.2.2.1, (r zero).2.2.2.2.2, t.1, t.2.1, t.2.2]
  refine (SemBWP.of_semWP (wp_constW 0x10000#64)).step fun small _ _ _ ⟨_, _, _, e0⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step fun _ _ _ _ ⟨_, _, q1⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step fun _ _ _ _ ⟨_, _, q2⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x8000000000000000#64)).step fun top _ _ _ ⟨_, _, _, e1⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x1f00#64)).step fun pad _ _ _ ⟨_, _, _, e2⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x1d#64)).step fun s0 _ _ _ ⟨_, _, _, e3⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x732d616e616c6f73#64)).step fun l1 _ _ _ ⟨_, _, _, e4⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x732e646572617571#64)).step fun l2 _ _ _ ⟨_, _, _, e5⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x616c6f732d706574#64)).step fun s3 _ _ _ ⟨_, _, _, e6⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x00003231762f616e#64)).step fun s4 _ _ _ ⟨_, _, _, e7⟩ => ?_
  refine (spillM_bwp 40 24 (by omega) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)).step
    fun a _ _ _ ⟨_, ⟨la, ha⟩, va⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x3200000000000000#64)).step fun len_ _ _ _ ⟨_, _, _, e8⟩ => ?_
  refine (SemBWP.of_semWP (wp_xorW (Nat.lt_of_lt_of_le (getD_lt ha (by omega) 6) (by omega)) (by omega))).step fun a6' _ _ _ ⟨_, _, _, e9⟩ => ?_
  refine (spillM_bwp 56 8 (by omega) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)).step
    fun b _ _ _ ⟨_, ⟨lb, hb⟩, vb⟩ => ?_
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step fun u _ _ _ ⟨_, _, _, e10⟩ => ?_
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step fun b7 _ _ _ ⟨_, _, _, e11⟩ => ?_
  refine (bwp_twoBlocksM_logged hp (by simp [la, lb]) (by
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hw
    rcases hw with (((((((rfl | rfl | rfl | rfl | rfl) | hw) | rfl) | hw) | rfl) | ⟨_, rfl⟩) | rfl)
    all_goals first
      | omega
      | exact Nat.lt_of_lt_of_le (ha _ (List.mem_of_mem_take hw)) (by omega)
      | exact Nat.lt_of_lt_of_le (hb _ hw) (by omega)) (by omega) z).step
    fun d _ _ _ ⟨_, ⟨ld, hd⟩, vd, hspSol⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0xffff#64)).step fun low _ _ _ ⟨_, _, _, e12⟩ => ?_
  refine (SemBWP.of_semWP (wp_andW (Nat.lt_of_lt_of_le (getD_lt hd (by omega) 6) (by omega)) (by omega))).step fun g6 _ _ _ ⟨_, _, _, e13⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x1f#64)).step fun i0 _ _ _ ⟨_, _, _, e14⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x74736e692d706574#64)).step fun i3 _ _ _ ⟨_, _, _, e15⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x3231762f65636e61#64)).step fun i4 _ _ _ ⟨_, _, _, e16⟩ => ?_
  refine (spillM_bwp 56 8 (by omega) (by
    intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact Nat.lt_of_lt_of_le (hd _ (List.mem_of_mem_take hw)) (by omega)
    · rw [List.mem_singleton.1 hw]; omega)).step
    fun e _ _ _ ⟨_, ⟨le_, he⟩, ve⟩ => ?_
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step fun v _ _ _ ⟨_, _, _, e17⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW 0x3000#64)).step fun len' _ _ _ ⟨_, _, _, e18⟩ => ?_
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step fun e7' _ _ _ ⟨_, _, _, e19⟩ => ?_
  refine (spillM_bwp 8 56 (by omega) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)).step
    fun f _ _ _ ⟨_, ⟨lf, hf⟩, vf⟩ => ?_
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step fun w _ _ _ ⟨_, _, _, e20⟩ => ?_
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step fun f6 _ _ _ ⟨_, _, _, e21⟩ => ?_
  refine (bwp_twoBlocksM_logged hp (by simp [le_, lf, ld]) (by
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hw
    rcases hw with (((((((rfl | rfl | rfl | rfl | rfl) | hw) | rfl) | hw) | rfl) | ⟨_, rfl⟩) | rfl)
    all_goals first
      | omega
      | exact Nat.lt_of_lt_of_le (he _ hw) (by omega)
      | exact Nat.lt_of_lt_of_le (hf _ hw) (by omega)) (by omega) z).step
    fun o _ _ _ ⟨_, ⟨lo, ho⟩, vo, hspInst⟩ => ?_
  refine (sameD_bwp (headD_lt lo ho) (h2.mono (by omega))).step fun _ _ _ _ ⟨_, same⟩ => ?_
  refine .pure fun _ _ _ => ?_
  rw [e0] at q1 q2
  have h10 : heapWords mem (V p.id) 10 = heapWords mem (V p.id) 7 ++ heapWords mem (V p.id + 7#64) 3 := by
    have hsplit : ∀ (q : Word), heapWords mem q 10 = heapWords mem q 7 ++ heapWords mem (q + 7#64) 3 := fun q => by
      simp only [heapWords, List.cons_append, List.nil_append]
      have hadd : q + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = q + 7#64 := by bv_omega
      rw [hadd]
    exact hsplit (V p.id)
  have hlen7 : (heapWords mem (V p.id) 7).length = 14 := heapWords_length mem (V p.id) 7
  have hopen : heapWords mem (V p.id) 7 =
      [V a0.id, V a1.id, V a2.id, V a3.id, V a4.id, V a5.id, V a6.id,
       V a7.id, V a8.id, V a9.id, V a10.id, V a11.id, V a12.id, V a13.id] := by
    have ht := congrArg (List.take 14) vmem.symm
    rw [h10, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at ht
    exact ht
  have hbook : heapWords mem (V p.id + 7#64) 3 = [V a14.id, V a15.id, V a16.id, V a17.id, V a18.id, V a19.id] := by
    have hd := congrArg (List.drop 14) vmem.symm
    rw [h10, List.drop_append, List.drop_eq_nil_of_le (by omega), hlen7, Nat.sub_self, List.drop_zero, List.nil_append] at hd
    exact hd
  let id : D50 := ⟨V a0.id, V a1.id, V a2.id, V a3.id, V a4.id, V a5.id, V a6.id⟩
  let ch : D50 := ⟨V a7.id, V a8.id, V a9.id, V a10.id, V a11.id, V a12.id, V a13.id⟩
  have hidD : d50OfList ((heapWords mem (V p.id) 7).take 7) = id := by rw [hopen]; rfl
  have hchD : d50OfList ((heapWords mem (V p.id) 7).drop 7) = ch := by rw [hopen]; rfl
  have hsolMap : vs V ([s0, l1, l2, s3, s4] ++ a.take 6 ++ [a6'] ++ b ++ [b7] ++ List.replicate 13 zero ++ [top]) =
      solanaBlocks id ch := by
    simp only [vs, solanaBlocks, List.map_append, List.map_cons, List.map_nil, List.map_replicate, List.map_take,
      va, vb, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, z, getD_v V z]
    rfl
  have hd' : vs V d = twoBlocks p12List (solanaBlocks id ch) := by rw [vd, hsolMap]
  have hdg : (d.take 6 ++ [g6]).map (fun w => V w.id) = (headD50 (twoBlocks p12List (solanaBlocks id ch))).words := by
    rw [List.map_append, List.map_take, List.map_cons, List.map_nil, e13, getD_v V z, e12]
    change (vs V d).take 6 ++ [(vs V d).getD 6 0#64 &&& 0xffff#64] = _
    rw [hd']
    have : (twoBlocks p12List (solanaBlocks id ch)).length = 25 := by rw [← hd', vs, List.length_map, ld]
    generalize twoBlocks p12List (solanaBlocks id ch) = tv at this ⊢
    match tv, this with
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl
  have hg : V g6.id = (headD50 (twoBlocks p12List (solanaBlocks id ch))).g := by
    rw [e13, getD_v V z, e12]; change (vs V d).getD 6 0#64 &&& 0xffff#64 = _; rw [hd']; rfl
  have hinstMap : vs V ([i0, l1, l2, i3, i4] ++ e ++ [e7'] ++ f ++ [f6] ++ List.replicate 13 zero ++ [top]) =
      instanceBlocks (headD50 (twoBlocks p12List (solanaBlocks id ch))) [V a14.id, V a15.id, V a16.id, V a17.id, V a18.id, V a19.id] := by
    simp only [vs, instanceBlocks, List.map_append, List.map_cons, List.map_nil, List.map_replicate, ve, vf, ← hdg,
      e1, e2, e4, e5, e14, e15, e16, e17, e18, e19, e20, e21, z, hg]
    rfl
  have hinstEq : inst.v V = headDg (twoBlocks p12List (instanceBlocks (headD50 (twoBlocks p12List (solanaBlocks id ch)))
      [V a14.id, V a15.id, V a16.id, V a17.id, V a18.id, V a19.id])) := by
    rw [← same rfl, headD_v lo, show o.map (fun w => V w.id) = vs V o from rfl, vo, hinstMap]
  dsimp only
  refine ⟨by omega, ⟨by omega, by omega, by omega⟩,
    ⟨id, ch, [V a14.id, V a15.id, V a16.id, V a17.id, V a18.id, V a19.id], rfl, q1 rfl, q2 rfl, rfl, hinstEq⟩,
    by rw [hopen]; exact q1 rfl, by rw [hopen]; exact q2 rfl,
    by rw [instanceOfOpening, hidD, hchD, hbook]; exact hinstEq, ?_⟩
  rw [hidD, hchD, hbook]
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · rw [← hsolMap] at hs; exact hspSol s hs
  · rw [← hinstMap] at hs; exact hspInst s hs

end Helpers

#assert_std_axioms bwp_bookPermW_logged bwp_twoBlocksM_logged hereM_exact_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
