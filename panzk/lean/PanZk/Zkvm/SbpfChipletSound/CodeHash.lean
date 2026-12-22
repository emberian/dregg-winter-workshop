-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Statement

/-!
# `PanZk.Zkvm.SbpfChipletSound.CodeHash`: `R_7` hashes a chain of cells

`codeHash_chain`: an execution of `sbpf_code_hash` from cell `idx` of `n`, with the digest `d`, returns the
record of the chain over the cells that are left, every block of it hashed in the trace. At least one cell
is hashed, whatever `n` is.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets (rCodeHash)
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec
open PanZk.Zkvm.SbpfWordSem

set_option autoImplicit false

variable {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {H : Dig → Dig → Dig}

/-- What one lane has hashed, and where it goes: the next cell, or the record of the digest. -/
def HashLane (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (H : Dig → Dig → Dig) (idx n base : Word) (d : Dig)
    (ret : Word) : Prop :=
  let c := mem (base + idx)
  let nd := H d (c.1, c.2, idx, 1#64)
  Queried H sponge (d, (c.1, c.2, idx, 1#64)) ∧
    if (idx + 1#64).toNat < n.toNat then
      RunsTo b mem sponge K (BitVec.ofNat 64 rCodeHash) (idx + 1#64) n [base, nd.1, nd.2.1, nd.2.2.1, nd.2.2.2] ret
    else rec4 mem ret = nd

theorem codeHash_wp (hH : IsHash H sponge) {V : Nat → Word} {es : ESt} {idx n base : Word} {d : Dig} (h0 : V 0 = idx)
    (h1 : V 1 = n) (c0 : V 2 = base) (c1 : V 3 = d.1) (c2 : V 4 = d.2.1) (c3 : V 5 = d.2.2.1) (c4 : V 6 = d.2.2.2) :
    SemBWP mem sponge (Enters b mem sponge K) V ⟨7⟩ true 8 es sbpfCodeHashProg (fun w _ _ =>
      HashLane b mem sponge K H idx n base d (V w.id)) := by
  unfold sbpfCodeHashProg arg0W arg1W carryInW
  simp only [sem_pure_bind]
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro one n1 _ _ ⟨a1, b1, _, v1⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_; intro self n2 _ _ ⟨a2, b2, _, v2⟩
  refine (SemBWP.of_semWP (wp_addW (a := ⟨2⟩) (b := ⟨0⟩) (by dsimp only; omega) (by dsimp only; omega))).step ?_
  intro p n3 _ _ ⟨a3, b3, _, v3⟩
  refine (bwp_consReadW (p := p.toConsPtr) b3).step ?_
  intro ⟨w0, w1⟩ n4 _ _ ⟨a4, b4, b4', v4, _⟩
  obtain ⟨x0, x1⟩ := v4 rfl
  dsimp only at b4 b4' x0 x1 ⊢
  refine (bwp_hash8W (w0 := ⟨3⟩) (w1 := ⟨4⟩) (w2 := ⟨5⟩) (w3 := ⟨6⟩) (w4 := w0) (w5 := w1) (w6 := ⟨0⟩) (w7 := one)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) b4 b4'
    (by dsimp only; omega) (by omega)).step ?_
  intro ⟨o0, o1, o2, o3⟩ n5 _ _ ⟨a5, b5, c5, d5, e5, hs⟩
  dsimp only at b5 c5 d5 e5 hs ⊢
  refine (SemBWP.of_semWP (wp_addKW (a := ⟨0⟩) (by dsimp only; omega))).step ?_
  intro i1 n6 _ _ ⟨a6, b6, _, v6⟩
  refine (SemBWP.of_semWP (wp_ltW (a := i1) (b := ⟨1⟩) b6 (by dsimp only; omega))).step ?_
  intro more n7 _ _ ⟨a7, b7, _, v7⟩
  dsimp only at v3 v6 v7
  have hp : V p.toConsPtr.id = base + idx := v3.trans (by rw [c0, h0])
  rw [hp] at x0 x1
  have hq : sponge (words d ++ words ((mem (base + idx)).1, (mem (base + idx)).2, idx, 1#64) ++
      words (V o0.id, V o1.id, V o2.id, V o3.id)) := by
    have := hs rfl
    rw [show V 3 = _ from c1, show V 4 = _ from c2, show V 5 = _ from c3, show V 6 = _ from c4, x0, x1,
      show V 0 = _ from h0, v1] at this
    exact this
  have hd := hH.out _ _ _ hq
  have hQ : Queried H sponge (d, ((mem (base + idx)).1, (mem (base + idx)).2, idx, 1#64)) := by
    unfold Queried; rw [← hd]; exact hq
  rw [v6, h0, h1] at v7
  refine bwp_ifW (b := decide ((idx + 1#64).toNat < n.toNat)) (P := fun w n' _ => w.id < n' ∧
      ((idx + 1#64).toNat < n.toNat → HashLane b mem sponge K H idx n base d (V w.id)))
    (Q := fun w n' _ => w.id < n' ∧ (¬ (idx + 1#64).toNat < n.toNat → HashLane b mem sponge K H idx n base d (V w.id)))
    b7 v7 ?_ ?_ ?_
  · intro g' m0 es0 hm
    refine (bwp_callNextW (callee := self) (a0 := i1) (a1 := ⟨1⟩) (by omega) (by omega) (by dsimp only; omega) ?_).step ?_
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with e | e | e | e | e <;> subst e <;> (try dsimp only) <;> omega
    intro r m1 _ _ ⟨q1, q2, q3, _⟩
    refine SemBWP.pure fun _ _ _ => ⟨q2, fun hlt => ⟨hQ, ?_⟩⟩
    rw [ite_eq_left hlt]
    have := RunsTo.of_call (q3 (by rw [decide_eq_true hlt]; rfl))
    simp only [List.map_cons, List.map_nil] at this
    rw [v2, v6, show V 0 = _ from h0, show V 1 = _ from h1, show V 2 = _ from c0] at this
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
    rw [v7, maskOf_getLsbD_zero] at vw
    rw [vw]
    by_cases hlt : (idx + 1#64).toNat < n.toNat
    · rw [decide_eq_true hlt]; exact hT hlt
    · rw [decide_eq_false hlt]; exact hF hlt

theorem codeHash_lane (hH : IsHash H sponge) (hb : IsRegion b sbpfCodeHashSrc) {idx n base : Word} {d : Dig} {ret : Word}
    (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 rCodeHash) idx n [base, d.1, d.2.1, d.2.2.1, d.2.2.2] ret) :
    HashLane b mem sponge K H idx n base d ret := by
  have hid : sbpfCodeHashSrc.regionId = rCodeHash := by
    unfold sbpfCodeHashSrc; rw [(semRegionC_no_slots 7 "sbpf_code_hash" 1 5 sbpfCodeHashProg).1]; rfl
  rw [← hid] at h
  obtain ⟨_, fi, rs, _, e1, e3, hq⟩ := h.inv hb
  have key := (SemM.evalSrcC_wp 7 "sbpf_code_hash" 1 5 sbpfCodeHashProg idx n fi
    [base, d.1, d.2.1, d.2.2.1, d.2.2.2] rfl rs
    (fun ret log => (∀ q ∈ log, EnvLogOk mem sponge (Enters b mem sponge K) q) → HashLane b mem sponge K H idx n base d ret)
    (fun V es h0 h1 hc _ => ⟨fun hl hg hgv hAg hSt hL =>
      (codeHash_wp hH h0 h1 (hc 0 (by decide)) (hc 1 (by decide)) (hc 2 (by decide)) (hc 3 (by decide))
        (hc 4 (by decide))).hold hl hg hgv hAg hSt hL⟩) e3).2
  replace e1 : _ = ret := e1
  rw [← e1]
  exact key fun q h => (hq q h).1

/-- **`R_7` is the chain**, from cell `0` or from any cell below `n`. -/
theorem codeHash_chain (hH : IsHash H sponge) (hb : IsRegion b sbpfCodeHashSrc) : ∀ {K : Nat} {idx n base : Word} {d : Dig}
    {ret : Word}, idx.toNat < n.toNat ∨ idx = 0#64 → RunsTo b mem sponge K (BitVec.ofNat 64 rCodeHash) idx n [base, d.1, d.2.1, d.2.2.1, d.2.2.2] ret →
    let cs := heapCells mem (base + idx) (max 1 (n.toNat - idx.toNat))
    rec4 mem ret = chainT H 1#64 idx.toNat d cs ∧ ∀ x ∈ chainBlocks H 1#64 idx.toNat d cs, Queried H sponge x
  | 0, _, _, _, _, _, _, h => by obtain ⟨_, _, _, h, _⟩ := h; exact absurd h (Nat.not_lt_zero _)
  | K + 1, idx, n, base, d, ret, hi, h => by
    obtain ⟨hQ, hl⟩ := codeHash_lane hH hb h
    have hidx : BitVec.ofNat 64 idx.toNat = idx := by simp
    dsimp only at hl ⊢
    by_cases hlt : (idx + 1#64).toNat < n.toNat
    · rw [ite_eq_left hlt] at hl
      obtain ⟨h1, h2⟩ := codeHash_chain hH hb (.inl hlt) hl
      have hn := n.isLt
      have e : (idx + 1#64).toNat = idx.toNat + 1 := by
        rcases hi with hi | hi
        · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        · subst hi; rfl
      rw [e] at h1 h2 hlt
      rw [show max 1 (n.toNat - idx.toNat) = max 1 (n.toNat - (idx.toNat + 1)) + 1 by omega, heapCells_succ,
        BitVec.add_assoc]
      simp only [chainT, chainBlocks, hidx, List.mem_cons, forall_eq_or_imp]
      exact ⟨h1, hQ, h2⟩
    · rw [ite_eq_right hlt] at hl
      have : max 1 (n.toNat - idx.toNat) = 0 + 1 := by
        rcases hi with hi | hi
        · have hn := n.isLt
          rw [BitVec.toNat_add] at hlt
          simp only [BitVec.toNat_ofNat] at hlt
          omega
        · subst hi
          have : (0#64 + 1#64 : Word).toNat = 1 := rfl
          simp only [BitVec.toNat_ofNat] at *
          omega
      rw [this, heapCells_succ]
      simp only [heapCells, List.range_zero, List.map_nil, chainT, chainBlocks, hidx, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq]
      exact ⟨hl, hQ⟩

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.codeHash_chain
