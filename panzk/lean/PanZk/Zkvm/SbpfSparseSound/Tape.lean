-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfSparseSound.Statement
import PanZk.Zkvm.SbpfSparseSound.Nodes

/-!
# `PanZk.Zkvm.SbpfSparseSound.Tape`: `sbpf_tape_hash` hashes the call records' cells, two to a block

`tapeHash_chain`: an execution of the region from cell `0` of `n > 0` returns the record of `cellChain` over
the `n` cells, every block of it hashed in the trace.
-/

namespace PanZk.Zkvm.SbpfSparseSound

open PanZk.Zkvm.SbpfSparse
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfWordSem
open PanZk.Zkvm.SbpfChipletSound

set_option autoImplicit false

variable {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {H : Dig → Dig → Dig} {self : Nat}

/-- The second cell of the block at cell `idx` of `n`. -/
def secondCell (mem : Heap) (idx n base : Word) : Cell :=
  if (idx + 1#64).toNat < n.toNat then mem (base + idx + 1#64) else (0#64, 0#64)

/-- What one lane has hashed, and where it goes. -/
def TapeLane (self : Nat) (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (H : Dig → Dig → Dig) (idx n base : Word) (d : Dig)
    (ret : Word) : Prop :=
  let c := mem (base + idx)
  let c' := secondCell mem idx n base
  let nd := H d (c.1, c.2, c'.1, c'.2)
  Queried H sponge (d, (c.1, c.2, c'.1, c'.2)) ∧
    if (idx + 2#64).toNat < n.toNat then RunsTo b mem sponge K (BitVec.ofNat 64 self) (idx + 2#64) n ([base] ++ words nd) ret
    else rec4 mem ret = nd

theorem tapeHash_wp (hH : IsHash H sponge) {V : Nat → Word} {es : ESt} {idx n base : Word} {d : Dig} (h0 : V 0 = idx)
    (h1 : V 1 = n) (c0 : V 2 = base) (c1 : V 3 = d.1) (c2 : V 4 = d.2.1) (c3 : V 5 = d.2.2.1) (c4 : V 6 = d.2.2.2) :
    SemBWP mem sponge (Enters b mem sponge K) V ⟨7⟩ true 8 es (tapeHashProg self) (fun w _ _ =>
      TapeLane self b mem sponge K H idx n base d (V w.id)) := by
  unfold tapeHashProg arg0W arg1W carryInW
  simp only [sem_pure_bind]
  refine (SemBWP.of_semWP (wp_addW (a := ⟨2⟩) (b := ⟨0⟩) (by dsimp only; omega) (by dsimp only; omega))).step ?_
  intro p n3 _ _ ⟨a3, b3, _, v3⟩
  refine (bwp_consReadW (p := p.toConsPtr) b3).step ?_
  intro ⟨w0, w1⟩ n4 _ _ ⟨a4, b4, b4', v4, _⟩
  obtain ⟨x0, x1⟩ := v4 rfl
  dsimp only at b4 b4' x0 x1 ⊢
  refine (SemBWP.of_semWP (wp_addKW (a := ⟨0⟩) (by dsimp only; omega))).step ?_; intro i1 n5 _ _ ⟨a5, b5, _, v5⟩
  refine (SemBWP.of_semWP (wp_ltW (a := i1) (b := ⟨1⟩) b5 (by dsimp only; omega))).step ?_; intro both n6 _ _ ⟨a6, b6, _, v6⟩
  refine (SemBWP.of_semWP (wp_addKW (a := p) (by omega))).step ?_; intro p1 n7 _ _ ⟨a7, b7, _, v7⟩
  refine bwp_withGuard_bind (cond := both) (by omega) (fun g' n0 _ a0 _ => ?_)
  refine (bwp_consReadW (p := p1.toConsPtr) (Nat.lt_trans b7 a0)).weaken ?_
  intro ⟨w2, w3⟩ n8 _ _ ⟨a8, b8, b8', v8, v8'⟩
  dsimp only at b8 b8' v8 v8' ⊢
  refine (bwp_hash8W (w0 := ⟨3⟩) (w1 := ⟨4⟩) (w2 := ⟨5⟩) (w3 := ⟨6⟩) (w4 := w0) (w5 := w1) (w6 := w2) (w7 := w3)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by omega) (by omega) b8 b8').step ?_
  intro ⟨o0, o1, o2, o3⟩ n9 _ _ ⟨a9, b9, c9, d9, e9, hs⟩
  dsimp only at b9 c9 d9 e9 hs ⊢
  refine (SemBWP.of_semWP (wp_addKW (a := ⟨0⟩) (by dsimp only; omega))).step ?_; intro i2 n10 _ _ ⟨a10, b10, _, v10⟩
  refine (SemBWP.of_semWP (wp_ltW (a := i2) (b := ⟨1⟩) b10 (by dsimp only; omega))).step ?_; intro more n11 _ _ ⟨a11, b11, _, v11⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro self' n12 _ _ ⟨a12, b12, _, v12⟩
  have hp : V p.toConsPtr.id = base + idx := v3.trans (by show V 2 + V 0 = _; rw [c0, h0])
  rw [hp] at x0 x1
  have h5 : V i1.id = idx + 1#64 := v5.trans (by rw [h0])
  have h10 : V i2.id = idx + 2#64 := v10.trans (by rw [h0])
  rw [h5, show V (⟨1⟩ : W .u64).id = n from h1] at v6
  rw [h10, show V (⟨1⟩ : W .u64).id = n from h1] at v11
  have hsec : (V w2.id, V w3.id) = secondCell mem idx n base := by
    unfold secondCell
    have hp1 : V p1.toConsPtr.id = base + idx + 1#64 := v7.trans (by rw [show V p.id = _ from hp])
    by_cases hb : (idx + 1#64).toNat < n.toNat
    · obtain ⟨y2, y3⟩ := v8 (by rw [v6, maskOf_getLsbD_zero]; exact decide_eq_true hb)
      rw [ite_eq_left hb, y2, y3, hp1]
    · obtain ⟨y2, y3⟩ := v8' (by rw [v6, maskOf_getLsbD_zero]; exact decide_eq_false hb)
      rw [ite_eq_right hb, y2, y3]
  obtain ⟨s1, s2⟩ := Prod.ext_iff.1 hsec
  dsimp only at s1 s2
  have hq : sponge (words d ++ words ((mem (base + idx)).1, (mem (base + idx)).2, (secondCell mem idx n base).1, (secondCell mem idx n base).2) ++
      words (V o0.id, V o1.id, V o2.id, V o3.id)) := by
    have := hs rfl
    rw [show V 3 = _ from c1, show V 4 = _ from c2, show V 5 = _ from c3, show V 6 = _ from c4, x0, x1, s1, s2] at this
    exact this
  have hd := hH.out _ _ _ hq
  have hQ : Queried H sponge (d, ((mem (base + idx)).1, (mem (base + idx)).2, (secondCell mem idx n base).1, (secondCell mem idx n base).2)) := by
    unfold Queried; rw [← hd]; exact hq
  refine bwp_ifW (b := decide ((idx + 2#64).toNat < n.toNat)) (P := fun w n' _ => w.id < n' ∧
      ((idx + 2#64).toNat < n.toNat → TapeLane self b mem sponge K H idx n base d (V w.id)))
    (Q := fun w n' _ => w.id < n' ∧ (¬ (idx + 2#64).toNat < n.toNat → TapeLane self b mem sponge K H idx n base d (V w.id)))
    (by omega) v11 ?_ ?_ ?_
  · intro g' m0 es0 hm
    refine (bwp_callNextW (callee := self') (a0 := i2) (a1 := ⟨1⟩) (by omega) (by omega) (by dsimp only; omega) ?_).step ?_
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with e | e | e | e | e <;> subst e <;> (try dsimp only) <;> omega
    intro r m1 _ _ ⟨q1, q2, q3, _⟩
    refine SemBWP.pure fun _ _ _ => ⟨q2, fun hlt => ⟨hQ, ?_⟩⟩
    rw [ite_eq_left hlt]
    have := RunsTo.of_call (q3 (by rw [decide_eq_true hlt]; rfl))
    simp only [List.map_cons, List.map_nil] at this
    rw [v12, h10, show V 1 = _ from h1, show V 2 = _ from c0] at this
    rw [← hd]
    exact this
  · intro g' m0 es0 hm
    refine (bwp_hashAllocW (by omega) (by omega) (by omega) (by omega)).weaken ?_
    intro r m1 _ _ ⟨q1, q2, q3, _⟩
    refine ⟨q2, fun hlt => ⟨hQ, ?_⟩⟩
    rw [ite_eq_right hlt, ← hd]
    obtain ⟨g1, g2⟩ := q3 (by rw [decide_eq_false hlt]; rfl)
    unfold rec4
    rw [g1, g2]
  · intro tv fv m1 _ m2 _ r1 r2 ⟨s1, hT⟩ ⟨s2, hF⟩
    refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
    intro w _ _ _ ⟨_, _, _, vw⟩
    rw [v11, maskOf_getLsbD_zero] at vw
    rw [vw]
    by_cases hlt : (idx + 2#64).toNat < n.toNat
    · rw [decide_eq_true hlt]; exact hT hlt
    · rw [decide_eq_false hlt]; exact hF hlt

theorem tapeHash_lane (hH : IsHash H sponge) (hb : IsRegion b (tapeHashAt self)) {idx n base : Word} {d : Dig} {ret : Word}
    (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 self) idx n ([base] ++ words d) ret) :
    TapeLane self b mem sponge K H idx n base d ret := by
  have hid : (tapeHashAt self).regionId = self := by
    unfold tapeHashAt; rw [(semRegionC_no_slots self "sbpf_tape_hash" 1 5 (tapeHashProg self)).1]
  rw [show BitVec.ofNat 64 self = BitVec.ofNat 64 (tapeHashAt self).regionId by rw [hid]] at h
  obtain ⟨_, fi, rs, _, e1, e3, hq⟩ := h.inv hb
  have key := (SemM.evalSrcC_wp self "sbpf_tape_hash" 1 5 (tapeHashProg self) idx n fi ([base] ++ words d) rfl rs
    (fun ret log => (∀ q ∈ log, EnvLogOk mem sponge (Enters b mem sponge K) q) → TapeLane self b mem sponge K H idx n base d ret)
    (fun V es h0 h1 hc _ => ⟨fun hl hg hgv hAg hSt hL =>
      (tapeHash_wp hH h0 h1 (hc 0 (by decide)) (hc 1 (by decide)) (hc 2 (by decide)) (hc 3 (by decide))
        (hc 4 (by decide))).hold hl hg hgv hAg hSt hL⟩) e3).2
  replace e1 : _ = ret := e1
  rw [← e1]
  exact key fun q h => (hq q h).1

/-- The chain from cell `idx` on. -/
theorem tapeHash_from (hH : IsHash H sponge) (hb : IsRegion b (tapeHashAt self)) {n base : Word} (hn : n.toNat < 2 ^ 63) :
    ∀ {K : Nat} {idx : Word} {d : Dig} {ret : Word}, idx.toNat < n.toNat → RunsTo b mem sponge K (BitVec.ofNat 64 self) idx n ([base] ++ words d) ret →
    let cs := heapCells mem (base + idx) (n.toNat - idx.toNat)
    rec4 mem ret = cellChain H d cs ∧ ∀ x ∈ cellBlocks H d cs, Queried H sponge x
  | 0, _, _, _, _, h => by obtain ⟨_, _, _, h, _⟩ := h; exact absurd h (Nat.not_lt_zero _)
  | K + 1, idx, d, ret, hi, h => by
    obtain ⟨hQ, hl⟩ := tapeHash_lane hH hb h
    have e1 : (idx + 1#64).toNat = idx.toNat + 1 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    dsimp only at hl ⊢
    unfold secondCell at hQ hl
    rw [e1] at hQ hl
    by_cases h1 : idx.toNat + 1 < n.toNat
    · rw [ite_eq_left h1] at hQ hl
      by_cases h2 : idx.toNat + 2 = n.toNat
      · -- The last block, full.
        have e2 : (idx + 2#64).toNat = (idx.toNat + 2) % 2 ^ 64 := by rw [BitVec.toNat_add]; rfl
        rw [ite_eq_right (by rw [e2]; omega)] at hl
        rw [show n.toNat - idx.toNat = 0 + 1 + 1 by omega, heapCells_succ, heapCells_succ]
        exact ⟨hl, fun x hx => by rw [List.mem_singleton.1 hx]; exact hQ⟩
      · have e2 : (idx + 2#64).toNat = idx.toNat + 2 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        rw [ite_eq_left (by rw [e2]; omega)] at hl
        obtain ⟨g1, g2⟩ := tapeHash_from hH hb hn (by rw [e2]; omega) hl
        rw [e2] at g1 g2
        rw [show n.toNat - idx.toNat = (n.toNat - (idx.toNat + 2)) + 1 + 1 by omega, heapCells_succ, heapCells_succ,
          show base + idx + 1#64 + 1#64 = base + (idx + 2#64) by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
        exact ⟨g1, fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ hQ) (g2 x)⟩
    · rw [ite_eq_right h1] at hQ hl
      have e2 : (idx + 2#64).toNat = idx.toNat + 2 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      rw [show n.toNat - idx.toNat = 0 + 1 by omega, heapCells_succ]
      rw [ite_eq_right (by rw [e2]; omega)] at hl
      exact ⟨hl, fun x hx => by rw [List.mem_singleton.1 hx]; exact hQ⟩

/-- **The region is the chain.** -/
theorem tapeHash_chain (hH : IsHash H sponge) (hb : IsRegion b (tapeHashAt self)) {K : Nat} {n base : Word} {d : Dig} {ret : Word}
    (hn : 0 < n.toNat) (hn63 : n.toNat < 2 ^ 63) (h : RunsTo b mem sponge K (BitVec.ofNat 64 self) 0#64 n ([base] ++ words d) ret) :
    rec4 mem ret = cellChain H d (heapCells mem base n.toNat) ∧ ∀ x ∈ cellBlocks H d (heapCells mem base n.toNat), Queried H sponge x := by
  have := tapeHash_from hH hb hn63 (idx := 0#64) hn h
  dsimp only at this
  rwa [BitVec.add_zero, show (0#64 : Word).toNat = 0 from rfl, Nat.sub_zero] at this

end PanZk.Zkvm.SbpfSparseSound

#assert_std_axioms PanZk.Zkvm.SbpfSparseSound.tapeHash_chain
