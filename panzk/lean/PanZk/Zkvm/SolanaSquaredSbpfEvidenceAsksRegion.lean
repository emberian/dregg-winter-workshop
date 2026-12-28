-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAsksTape
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputKeys
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputNext

/-! The `asks` walk of the emitted evidence book. The two guarded
comparisons cover different numbers of words. The step uses exactly the
corresponding number of cells, and the last lane checks both words of
the terminator. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)
open PanZk.Zkvm.SbpfChipletSound (heapCells heapCells_succ)
open PanZk.Zkvm.SbpfWordSem (Cell)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {fuel : Nat}
  {p stop ret : Word} {c : List Word}

/-- Recover cells without making any assumptions about the rest of the heap. -/
private theorem cells_of_words : ∀ (cs : List Cell) (p : Word),
    heapWords mem p cs.length = cs.flatMap (fun x => [x.1,x.2]) →
    heapCells mem p cs.length = cs
  | [], _, _ => rfl
  | (a,b) :: cs, p, h => by
    simp only [List.length_cons, heapWords, List.flatMap_cons, List.cons_append,
      List.nil_append, List.cons.injEq] at h
    have atP : mem p = (a,b) := Prod.ext h.1 h.2.1
    rw [List.length_cons, heapCells_succ, atP, cells_of_words cs _ h.2.2]

private theorem unpack_cells {k : Nat} {cs : List Cell} (size : cs.length = k)
    (words : heapWords mem p k = cs.flatMap fun x => [x.1, x.2]) :
    heapCells mem p k = cs := by
  subst k
  exact cells_of_words cs p words

private theorem head_words (hc : c = heapWords mem p 11) :
    c.take 8 = [c.getD 0 0#64, c.getD 1 0#64, c.getD 2 0#64, c.getD 3 0#64,
      c.getD 4 0#64, c.getD 5 0#64, c.getD 6 0#64, c.getD 7 0#64] := by
  subst c
  rfl

private theorem step_typed (hc : c = heapWords mem p 11)
    (hash : c.getD 0 0#64 = 0xbf7188f6#64) (cost : c.getD 2 0#64 = 124#64)
    (align : c.getD 3 0#64 &&& 7#64 = 0#64)
    (payload : (c.drop 8).take 8 = [c.getD 3 0#64, 0x8000000000000018#64,
      0xa0f#64, 0x3ff0000000000000#64, 50#64, 0#64, 0#64, 0#64])
    (next : AsksOk mem fuel (p + 8#64) stop [] ret) :
    AsksOk mem (fuel + 1) p stop [] ret := by
  refine AsksOk.cons (k := 8) (.typed (c.getD 1 0#64) _ (c.getD 4 0#64)
    (c.getD 5 0#64) (c.getD 6 0#64) (c.getD 7 0#64) align) (by rw [typedRent_cells]; rfl) (by decide) ?_ next
  have split : heapWords mem p 8 = c.take 8 ++ (c.drop 8).take 8 := by subst c; rfl
  rw [typedRent_cells]
  refine unpack_cells rfl ?_
  rw [split, head_words hc, payload, hash, cost]
  try rfl

private theorem step_get (hc : c = heapWords mem p 11)
    (hash : c.getD 0 0#64 = 0x13c1b505#64) (cost : c.getD 2 0#64 = 110#64)
    (offset : c.getD 5 0#64 = 0#64) (len : c.getD 6 0#64 = 17#64)
    (payload : c.drop 8 = [c.getD 3 0#64, 0x4000000000000020#64,
      0x515c2c1917d5a706#64, 0x7ff14a3d4cc98c21#64, 0x44fda19b08eeda58#64, 0x8ad9dbe3#64,
      c.getD 4 0#64, 0x8000000000000011#64, 0xa0f#64, 0x3ff0000000000000#64,
      50#64, 0#64, 0#64, 0#64])
    (next : AsksOk mem fuel (p + 11#64) stop [] ret) :
    AsksOk mem (fuel + 1) p stop [] ret := by
  refine AsksOk.cons (k := 11) (.get (c.getD 1 0#64) (c.getD 3 0#64)
    (c.getD 4 0#64) (c.getD 7 0#64)) (by rw [getRent_cells]; rfl) (by decide) ?_ next
  rw [getRent_cells]
  refine unpack_cells rfl ?_
  have split : heapWords mem p 11 = c.take 8 ++ c.drop 8 := by rw [List.take_append_drop, hc]
  rw [split, head_words hc, payload, hash, cost, offset, len]
  try rfl

private theorem guarded_sameL {V : Nat → Word} {g : W .mask} {gv : Bool}
    {n : Nat} {es : ESt} {xs ys : Words} (hx : Below xs n) (hy : Below ys n)
    (len : xs.length = ys.length) :
    SemBWP mem sponge CallOk V g gv n es (sameL xs ys)
      (fun _ _ _ => gv = true → vs V xs = vs V ys) :=
  ⟨fun l lt v ag st log on =>
    ((bwp_sameL_eq (mem := mem) (sponge := sponge) (CallOk := CallOk) (V := V) (g := g)
      (es := es) on hx hy len).hold l lt v ag st log).2⟩

section
variable {V : Nat → Word} {g : W .mask} {gv : Bool} {n : Nat} {es : ESt}
  {ws : Words} {z rate threshold burn : Wire}

set_option maxHeartbeats 600000 in
private theorem typed_bwp (bws : Below ws n) (lws : ws.length = 2 * 11)
    (hz : z.id < n) (hr : rate.id < n) (ht : threshold.id < n) (hb : burn.id < n)
    (vz : V z.id = 0#64) (vr : V rate.id = 0xa0f#64)
    (vth : V threshold.id = 0x3ff0000000000000#64) (vb : V burn.id = 50#64) :
    SemBWP mem sponge CallOk V g gv n es (do
      requireEqW (idx ws 2) (← k 124)
      requireEqW (← andW (idx ws 3) (← k 7)) z
      sameL ((ws.drop 8).take 8) [idx ws 3, ← constW 0x8000000000000018#64,
        rate, threshold, burn, z, z, z]
      pure z) (fun _ _ _ => gv = true →
        (vs V ws).getD 2 0#64 = 124#64 ∧ (vs V ws).getD 3 0#64 &&& 7#64 = 0#64 ∧
        ((vs V ws).drop 8).take 8 = [(vs V ws).getD 3 0#64, 0x8000000000000018#64,
          0xa0f#64, 0x3ff0000000000000#64, 50#64, 0#64, 0#64, 0#64]) := by
  have i2 := idx_lt bws (by omega) 2
  have i3 := idx_lt bws (by omega) 3
  unfold k
  bstep costT vct
  bstep _t costTyped
  bstep seven v7
  bstep low vlo
  bstep _a aligned
  bstep tagT vtt
  refine (guarded_sameL (take_lt (drop_lt (below_mono bws (by omega)) 8) 8) ?_ ?_).step ?_
  · simp only [Below, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · simp [lws]
  intro _ _ _ _ payloadT
  refine .pure fun _ _ _ on => ?_
  have cost := costTyped on
  have align := aligned on
  have pay := payloadT on
  have v2 := idx_v (V := V) ws (i := 2) (by omega)
  have v3 := idx_v (V := V) ws (i := 3) (by omega)
  rw [v2, vct] at cost
  rw [vlo, v3, v7, vz] at align
  simp only [vs, List.map_take, List.map_drop, List.map_cons, List.map_nil] at pay
  rw [v3, vtt, vr, vth, vb, vz] at pay
  exact ⟨cost, align, pay⟩

set_option maxHeartbeats 800000 in
private theorem get_bwp (bws : Below ws n) (lws : ws.length = 2 * 11)
    (hz : z.id < n) (hr : rate.id < n) (ht : threshold.id < n) (hb : burn.id < n)
    (vz : V z.id = 0#64) (vr : V rate.id = 0xa0f#64)
    (vth : V threshold.id = 0x3ff0000000000000#64) (vb : V burn.id = 50#64) :
    SemBWP mem sponge CallOk V g gv n es (do
      requireEqW (idx ws 2) (← k 110)
      requireEqW (idx ws 5) z
      requireEqW (idx ws 6) (← k 17)
      sameL (ws.drop 8) [idx ws 3, ← constW 0x4000000000000020#64,
        ← k 0x515c2c1917d5a706, ← k 0x7ff14a3d4cc98c21, ← k 0x44fda19b08eeda58, ← k 0x8ad9dbe3,
        idx ws 4, ← constW 0x8000000000000011#64, rate, threshold, burn, z, z, z]
      pure z) (fun _ _ _ => gv = true →
        (vs V ws).getD 2 0#64 = 110#64 ∧ (vs V ws).getD 5 0#64 = 0#64 ∧
        (vs V ws).getD 6 0#64 = 17#64 ∧
        (vs V ws).drop 8 = [(vs V ws).getD 3 0#64, 0x4000000000000020#64,
          0x515c2c1917d5a706#64, 0x7ff14a3d4cc98c21#64, 0x44fda19b08eeda58#64, 0x8ad9dbe3#64,
          (vs V ws).getD 4 0#64, 0x8000000000000011#64, 0xa0f#64, 0x3ff0000000000000#64,
          50#64, 0#64, 0#64, 0#64]) := by
  have idxBound := idx_lt bws (by omega)
  have i2 := idxBound 2
  have i3 := idxBound 3
  have i4 := idxBound 4
  have i5 := idxBound 5
  have i6 := idxBound 6
  unfold k
  bstep costG vcg
  bstep _c costGet
  bstep _o offset
  bstep len vl
  bstep _l size
  bstep readTag vrt
  bstep key0 vk0
  bstep key1 vk1
  bstep key2 vk2
  bstep key3 vk3
  bstep tagG vtg
  refine (guarded_sameL (drop_lt (below_mono bws (by omega)) 8) ?_ ?_).step ?_
  · simp only [Below, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · simp [lws]
  intro _ _ _ _ payloadG
  refine .pure fun _ _ _ on => ?_
  have vi : ∀ i, i < 7 → V (idx ws i).id = (vs V ws).getD i 0#64 :=
    fun _ hi => idx_v _ (by omega)
  have cost := costGet on
  have off := offset on
  have lenEq := size on
  have pay := payloadG on
  rw [vi 2 (by decide), vcg] at cost
  rw [vi 5 (by decide), vz] at off
  rw [vi 6 (by decide), vl] at lenEq
  simp only [vs, List.map_drop, List.map_cons, List.map_nil] at pay
  rw [vi 3 (by decide), vi 4 (by decide), vrt, vk0, vk1, vk2, vk3, vtg, vr, vth, vb, vz] at pay
  exact ⟨cost, off, lenEq, pay⟩

end

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4096 in
theorem asks_bwp (ih : Provides CallOk 38 0 (AsksOk mem fuel)) :
    RegionBWP mem sponge CallOk 0 asks (AsksOk mem (fuel + 1)) := by
  intro V es p stop cs arity hp hs _
  obtain rfl := List.length_eq_zero_iff.mp arity
  unfold asks arg0W arg1W k
  simp only [sem_pure_bind]
  bstep z vz
  bstep done vd
  bstep more vm
  dsimp only at vd
  rw [hp, hs] at vd
  rw [vd, maskOf_not_eq] at vm
  refine (bwp_cellsM_val rfl 11 (by wlt)).step ?_
  intro ws n _ _ ⟨_, bws, lws, vws⟩
  dsimp only at vws
  rw [hp] at vws
  have idxBound := idx_lt bws (by omega)
  have i0 := idxBound 0
  have i1 := idxBound 1
  have vi : ∀ i, i < 7 → V (idx ws i).id = (vs V ws).getD i 0#64 :=
    fun _ hi => idx_v _ (by omega)
  bstep getId vgId
  bstep get vg
  bstep typedId vtId
  bstep typed vt
  rw [vi 0 (by decide), vgId] at vg
  rw [vi 0 (by decide), vtId] at vt
  bstep pair vpair
  refine (SemBWP.of_semWP (wp_isZeroW (by wlt))).step ?_
  intro valid _ _ _ ⟨_, _, _, vv⟩
  refine (bwp_impliesM rfl (by wlt) (by wlt)).step ?_
  intro _ _ _ _ ⟨_, finish⟩
  bstep known vk
  refine (bwp_impliesM rfl (by wlt) (by wlt)).step ?_
  intro _ _ _ _ ⟨_, choose⟩
  simp only [vm, vk, vg, vt, BitVec.getLsbD_or, maskOf_getLsbD_zero,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at choose
  bstep rate vr
  bstep threshold vth
  bstep burn vb
  refine bwp_withGuard_bind (cond := typed) (by wlt) ?_
  intro _ _ _ _ _
  refine (typed_bwp (below_mono bws (by omega)) lws (by wlt) (by wlt) (by wlt) (by wlt)
    vz vr vth vb).weaken ?_
  intro _ _ _ _ checkedT
  refine bwp_withGuard_bind (cond := get) (by wlt) ?_
  intro _ _ _ _ _
  refine (get_bwp (below_mono bws (by omega)) lws (by wlt) (by wlt) (by wlt) (by wlt)
    vz vr vth vb).weaken ?_
  intro _ _ _ _ checkedG
  -- The do notation computes the call arguments before applying ifW.
  bstep self vself
  bstep eleven v11
  bstep eight v8
  bstep step vstep
  bstep next vn
  refine (bwp_inputNext (stop := fun v => v = 0#64) ih (by wlt) (by wlt)
    (by wlt) (by wlt) (by simp [Below]) vself rfl ?_).weaken ?_
  · intro _ _ _ _
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, by wlt, fun _ => vz⟩
  intro w _ _ _ child
  simp only [vm, maskOf_getLsbD_zero, Bool.not_eq_true', decide_eq_false_iff_not] at child
  by_cases eq : p = stop
  · have last := finish (by rw [vd, maskOf_getLsbD_zero]; exact decide_eq_true eq)
    rw [vv, maskOf_getLsbD_zero, decide_eq_true_eq, vpair,
      vi 0 (by decide), vi 1 (by decide), vws, or_eq_zero_iff_and] at last
    rw [ite_eq_right (not_not_intro eq)] at child
    rw [child, ← eq]
    apply AsksOk.done
    exact Prod.ext last.1 last.2
  · rw [ite_eq_left eq] at child
    simp only [vn, hp, hs, vstep, vg, maskOf_getLsbD_zero, v11, v8] at child
    rcases choose eq with getHash | typedHash
    · have on : (true && (V get.id).getLsbD 0) = true := by
        rw [vg, maskOf_getLsbD_zero, decide_eq_true getHash]; rfl
      obtain ⟨cost, off, lenEq, pay⟩ := checkedG on
      rw [decide_eq_true getHash, ite_eq_left rfl] at child
      exact step_get vws getHash cost off lenEq pay child
    · have on : (true && (V typed.id).getLsbD 0) = true := by
        rw [vt, maskOf_getLsbD_zero, decide_eq_true typedHash]; rfl
      obtain ⟨cost, align, pay⟩ := checkedT on
      rw [typedHash, ite_eq_right (by decide)] at child
      exact step_typed vws typedHash cost align pay child

#assert_std_axioms asks_bwp

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
