-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.CallCommon

/-!
# `PanZk.Zkvm.SbpfChipletSound.CallBytes`: a lane of `sbpf_rec_bytes`

`bytes_lane`: a lane that does not trap has compared the record's bytes with the word of memory they lie
in, or written them there, and goes on with the rest or with the next chunk.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SbpfSyscalls
open PanZk.Zkvm.SbpfCallRegions
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec
open PanZk.Zkvm.SbpfWordSem (bitOff alignW turn spanMask splice laneRoom laneT1)
open SysM

set_option autoImplicit false
set_option maxRecDepth 4000

/-- What a lane over a chunk's bytes has checked, and where it goes. `cur` is what the word of memory held. -/
def BytesLane (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (save units a done len1 mode cell op cfg roBase recBase fin ret :
    BitVec 64) : Prop :=
  let ram := mode.getLsbD 0
  let t1 := laneT1 false a len1
  let y := turn (done - a) (splice (cellWord mem cell done) (cellWord mem cell (done + t1)) done)
  ∃ cur : BitVec 64,
    let want := cur ^^^ ((cur ^^^ y) &&& spanMask a (a + t1))
    (ram = true → ∃ key, Access mem recBase op key cur want ∧ key >>> 1 = alignW a >>> 1 ∧
      (key.getLsbD 0 = true → (a + t1).toNat < fin.toNat)) ∧
    (ram = false → cur = cellWord mem roBase a) ∧
    (mode.getLsbD 1 = false → want = cur) ∧
    if decide ((laneRoom false a len1).toNat < len1.toNat) then
      RunsTo b mem sponge K (BitVec.ofNat 64 rRecBytes) save units
        [a + t1 + 1#64, done + t1 + 1#64, len1 + ~~~t1, mode, cell, op + bitN ram 1, cfg, roBase, recBase, fin] ret
    else
      RunsTo b mem sponge K (BitVec.ofNat 64 rRecChunk) save units
        [cell + ((done + t1) >>> 4 + 1#64), 0#64, 0#64, 0#64, 0#64, op + bitN ram 1, cfg, 0#64, recBase, fin] ret

/-- The arm that goes on in the chunk. -/
theorem bytesMore_wp {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {V : Nat → BitVec 64} {g : W .mask} {m : Bool} {n : Nat}
    {es : ESt} {save units len1 mode cell op1 cfg roBase recBase fin t1 last klast : W .u64}
    (hl : last.id < n) (hk : klast.id < n) (ht : t1.id < n) (h1 : len1.id < n) (hs : save.id < n) (hu : units.id < n)
    (hc : ∀ w ∈ [mode, cell, op1, cfg, roBase, recBase, fin], w.id < n) :
    SemBWP mem sponge (Enters b mem sponge K) V g m n es
      (do callNextW (← regionW rRecBytes) save units [← addKW last 1#64, ← addKW klast 1#64, ← (len1 +w (← ~w t1)), mode, cell, op1, cfg, roBase, recBase, fin])
      (fun w n' _ => w.id < n' ∧ (m = true → RunsTo b mem sponge K (BitVec.ofNat 64 rRecBytes) (V save.id) (V units.id)
        [V last.id + 1#64, V klast.id + 1#64, V len1.id + ~~~V t1.id, V mode.id, V cell.id, V op1.id, V cfg.id,
          V roBase.id, V recBase.id, V fin.id] (V w.id))) := by
  unfold regionW
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k m1 _ _ ⟨r1, q1, _, u1⟩
  refine (SemBWP.of_semWP (wp_addKW (a := last) (by omega))).step ?_
  intro l' m2 _ _ ⟨r2, q2, _, u2⟩
  refine (SemBWP.of_semWP (wp_addKW (a := klast) (by omega))).step ?_
  intro k' m3 _ _ ⟨r3, q3, _, u3⟩
  refine (SemBWP.of_semWP (wp_notW (a := t1) (by omega))).step ?_
  intro nt m4 _ _ ⟨r4, q4, _, u4⟩
  refine (SemBWP.of_semWP (wp_addW (a := len1) (by omega) q4)).step ?_
  intro r' m5 _ _ ⟨r5, q5, _, u5⟩
  refine (bwp_callNextW (by omega) (by omega) (by omega) ?_).weaken ?_
  · intro w hw
    rcases List.mem_append.1 (show w ∈ [l', k', r'] ++ [mode, cell, op1, cfg, roBase, recBase, fin] from hw) with e | e
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with e | e | e <;> subst e <;> omega
    · exact Nat.lt_trans (hc w e) (by omega)
  intro w m6 _ _ ⟨_, q6, u6, _⟩
  refine ⟨q6, fun h => ?_⟩
  have := RunsTo.of_call (u6 h)
  simp only [List.map_cons, List.map_nil] at this
  rw [u1, u2, u3, u5, u4] at this
  exact this

/-- The arm that goes back to the record. -/
theorem bytesDone_wp {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {V : Nat → BitVec 64} {g : W .mask} {m : Bool} {n : Nat}
    {es : ESt} {save units cell op1 cfg recBase fin klast z : W .u64}
    (hk : klast.id < n) (h1 : cell.id < n) (hs : save.id < n) (hu : units.id < n)
    (hc : ∀ w ∈ [z, z, z, z, op1, cfg, z, recBase, fin], w.id < n) :
    SemBWP mem sponge (Enters b mem sponge K) V g m n es
      (do callW (← regionW rRecChunk) save units [← (cell +w (← addKW (← shrW klast 4) 1#64)), z, z, z, z, op1, cfg, z, recBase, fin])
      (fun w n' _ => w.id < n' ∧ (m = true → RunsTo b mem sponge K (BitVec.ofNat 64 rRecChunk) (V save.id) (V units.id)
        [V cell.id + (V klast.id >>> 4 + 1#64), V z.id, V z.id, V z.id, V z.id, V op1.id, V cfg.id, V z.id, V recBase.id,
          V fin.id] (V w.id))) := by
  unfold regionW
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k m1 _ _ ⟨r1, q1, _, u1⟩
  refine (SemBWP.of_semWP (wp_shrW (a := klast) (by omega))).step ?_
  intro s' m2 _ _ ⟨r2, q2, _, u2⟩
  refine (SemBWP.of_semWP (wp_addKW (a := s') (by omega))).step ?_
  intro s'' m3 _ _ ⟨r3, q3, _, u3⟩
  refine (SemBWP.of_semWP (wp_addW (a := cell) (by omega) q3)).step ?_
  intro c' m4 _ _ ⟨r4, q4, _, u4⟩
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).weaken ?_
  · intro w hw
    rcases List.mem_cons.1 hw with e | e
    · subst e; exact q4
    · exact Nat.lt_trans (hc w e) (by omega)
  intro w m5 _ _ ⟨_, q5, u5, _⟩
  refine ⟨q5, fun h => ?_⟩
  have := RunsTo.of_call (u5 h)
  simp only [List.map_cons, List.map_nil] at this
  rw [u1, u4, u3, u2] at this
  exact this

theorem bytesNext_wp {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt}
    {save units len1 mode cell op cfg roBase recBase fin t1 last klast : W .u64} {ram more : W .mask} {r m : Bool}
    (hin : ∀ w ∈ [save, units, len1, mode, cell, op, cfg, roBase, recBase, fin], w.id < 12)
    (h0 : 12 < n) (h1 : ram.id < n) (h2 : more.id < n) (h3 : t1.id < n) (h4 : last.id < n) (h5 : klast.id < n)
    (v1 : V ram.id = maskOf r) (v6 : V more.id = maskOf m) :
    SemBWP mem sponge (Enters b mem sponge K) V g true n es
      (bytesNextW save units len1 mode cell op cfg roBase recBase fin ram more t1 last klast) (fun w _ _ =>
      if m then RunsTo b mem sponge K (BitVec.ofNat 64 rRecBytes) (V save.id) (V units.id)
        [V last.id + 1#64, V klast.id + 1#64, V len1.id + ~~~V t1.id, V mode.id, V cell.id, V op.id + bitN r 1, V cfg.id,
          V roBase.id, V recBase.id, V fin.id] (V w.id)
      else RunsTo b mem sponge K (BitVec.ofNat 64 rRecChunk) (V save.id) (V units.id)
        [V cell.id + (V klast.id >>> 4 + 1#64), 0#64, 0#64, 0#64, 0#64, V op.id + bitN r 1, V cfg.id, 0#64, V recBase.id,
          V fin.id] (V w.id)) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hin
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hin
  unfold bytesNextW
  refine (SemBWP.of_semWP (wp_bitW (k := 1) (by decide) h1 v1)).step ?_
  intro x3 n51 e51 _ ⟨a51, b51, _, v51⟩
  refine (SemBWP.of_semWP (wp_addW (a := op) (by omega) b51)).step ?_
  intro op1 n52 e52 _ ⟨a52, b52, _, v52⟩
  have v52 : V op1.id = V op.id + bitN r 1 := by rw [v52, v51]; rfl
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n53 e53 _ ⟨a53, b53, _, v53⟩
  refine (bwp_branch (b := m) (T := RunsTo b mem sponge K (BitVec.ofNat 64 rRecBytes) (V save.id) (V units.id)
      [V last.id + 1#64, V klast.id + 1#64, V len1.id + ~~~V t1.id, V mode.id, V cell.id, V op1.id, V cfg.id, V roBase.id,
        V recBase.id, V fin.id])
    (F := RunsTo b mem sponge K (BitVec.ofNat 64 rRecChunk) (V save.id) (V units.id)
      [V cell.id + (V klast.id >>> 4 + 1#64), V z.id, V z.id, V z.id, V z.id, V op1.id, V cfg.id, V z.id, V recBase.id, V fin.id])
    (by omega) v6 ?_ ?_).weaken ?_
  · intro g' m0 _ h0
    refine bytesMore_wp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · intro g' m0 _ h0
    refine (bytesDone_wp (z := z) (by omega) (by omega) (by omega) (by omega) ?_).weaken ?_
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · intro w n' _ _ ⟨k1, k2⟩
      exact ⟨k1, fun h => k2 (by rw [h]; rfl)⟩
  · intro w _ _ _ ⟨hT, hF⟩
    rw [v52, v53] at hF
    rw [v52] at hT
    cases m
    · exact hF rfl
    · exact hT rfl

theorem bytes_wp {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {V : Nat → BitVec 64} {es : ESt} :
    SemBWP mem sponge (Enters b mem sponge K) V ⟨12⟩ true 13 es recBytesProg (fun w _ _ =>
      BytesLane b mem sponge K (V 0) (V 1) (V 2) (V 3) (V 4) (V 5) (V 6) (V 7) (V 8) (V 9) (V 10) (V 11) (V w.id)) := by
  unfold recBytesProg arg0W arg1W carryInW
  simp only [sem_pure_bind, Nat.reduceAdd]
  refine (SemBWP.of_semWP (wp_flagW (k := 0) (by decide) (by dsimp only; omega))).step ?_
  intro ram n1 e1 _ ⟨a1, b1, _, v1⟩
  refine (SemBWP.of_semWP (wp_flagW (k := 1) (by decide) (by dsimp only; omega))).step ?_
  intro wr n2 e2 _ ⟨a2, b2, _, v2⟩
  dsimp only at v1 v2
  refine (SemBWP.of_semWP (wp_notW (by dsimp only; omega))).step ?_
  intro na n3 e3 _ ⟨a3, b3, _, v3⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k7 n4 e4 _ ⟨a4, b4, _, v4⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro room n5 e5 _ ⟨a5, b5, _, v5⟩
  dsimp only at v3
  have hroom : V room.id = laneRoom false (V 2) (V 4) := by rw [v5, v4, v3]; rfl
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by dsimp only; omega))).step ?_
  intro more n6 e6 _ ⟨a6, b6, _, v6⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by dsimp only; omega))).step ?_
  intro t1 n7 e7 _ ⟨a7, b7, _, v7⟩
  dsimp only at v6 v7
  have ht1 : V t1.id = laneT1 false (V 2) (V 4) := by
    rw [v7, v6, maskOf_getLsbD_zero, hroom]
    unfold laneT1
    simp only [decide_eq_true_eq, BitVec.lt_def]
  rw [hroom] at v6
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by omega))).step ?_
  intro last n8 e8 _ ⟨a8, b8, _, v8⟩
  dsimp only at v8
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro m7 n9 e9 _ ⟨a9, b9, _, v9⟩
  refine (SemBWP.of_semWP (wp_andW (by dsimp only; omega) (by omega))).step ?_
  intro addr n10 e10 _ ⟨a10, b10, _, v10⟩
  have v10 : V addr.id = alignW (V 2) := by rw [v10, v9]; rfl
  refine (SemBWP.of_semWP (wp_shrW (by dsimp only; omega))).step ?_
  intro a4' n11 e11 _ ⟨a11, b11, _, v11⟩
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by omega))).step ?_
  intro rc n12 e12 _ ⟨a12, b12, _, v12⟩
  refine (SemBWP.of_semWP (wp_flagW (d := (⟨2⟩ : W .u64)) (k := 3) (by decide) (by dsimp only; omega))).step ?_
  intro od n13 e13 _ ⟨a13, b13, _, v13⟩
  dsimp only at v11 v12 v13
  refine (bwp_heldW (recBase := ⟨10⟩) (own := ⟨7⟩) (by omega) (by dsimp only; omega) (by dsimp only; omega) (by omega)
    (by omega) (by omega) v1 v13).step ?_
  intro ⟨cur, s, tag, bad0, bad⟩ n28 e28 _ ⟨a28, b27, c14, b30, b28, c28, tg, v30, hram, hro⟩
  dsimp only at b27 c14 b30 b28 c28 v30 hram hro ⊢
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by omega))).step ?_
  intro klast n31 e31 _ ⟨a31, b31, _, v31⟩
  dsimp only at v31
  refine (bwp_packedW (cell := ⟨6⟩) (done := ⟨3⟩) (by dsimp only; omega) (by dsimp only; omega) b31).step ?_
  intro win n37 e37 _ ⟨a37, b37, v37⟩
  dsimp only at v37
  rw [v31, ht1] at v37
  refine (SemBWP.of_semWP (wp_subW (by dsimp only; omega) (by dsimp only; omega))).step ?_
  intro gap n38 e38 _ ⟨a38, b38, _, v38⟩
  refine (SemBWP.of_semWP (wp_turnW (by omega) (by omega))).step ?_
  intro y n39 e39 _ ⟨a39, b39, _, v39⟩
  dsimp only at v38
  rw [v38, v37] at v39
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro x1 n40 e40 _ ⟨a40, b40, _, v40⟩
  refine (SemBWP.of_semWP (wp_spanW (lo := ⟨2⟩) (by dsimp only; omega) (by omega))).step ?_
  intro span n41 e41 _ ⟨a41, b41, _, v41⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro x2 n42 e42 _ ⟨a42, b42, _, v42⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro want n43 e43 _ ⟨a43, b43, _, v43⟩
  dsimp only at v41
  rw [v42, v41, v40, v39, v8, ht1] at v43
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro changed n44 e44 _ ⟨a44, b44, _, v44⟩
  refine (SemBWP.of_semWP (wp_xorW (a := s) (by omega) (by omega))).step ?_
  intro miss n45 e45 _ ⟨a45, b45, _, v45⟩
  refine (SemBWP.of_semWP (wp_anyW (on := ram) (x := bad0) (xs := bad ++ [miss]) (by omega) (by omega) ?_ v1)).step ?_
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact Nat.lt_trans (c28 x h) (by omega)
    · rw [List.mem_singleton.1 h]; exact b45
  intro z0 n46 e46 _ ⟨a46, b46, _, v46⟩
  refine (SemBWP.of_semWP (wp_notW (a := wr) (by omega))).step ?_
  intro nw n47 e47 _ ⟨a47, b47, _, v47⟩
  rw [v2, notM] at v47
  refine (SemBWP.of_semWP (wp_andW (b := ⟨nw.id⟩) (by omega) (by dsimp only; omega))).step ?_
  intro z1 n48 e48 _ ⟨a48, b48, _, v48⟩
  dsimp only at v48
  refine (SemBWP.of_semWP (wp_pastW (tag := tag) (last := last) (fin := ⟨11⟩) (by omega) (by omega) (by dsimp only; omega) v30)).step ?_
  intro z2 n49 e49 _ ⟨a49, b49, _, v49⟩
  refine (SemBWP.of_semWP (wp_requireZerosW ?_)).step ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e <;> subst e <;> omega
  intro _ n50 e50 _ ⟨a50, _, hz⟩
  have hz := hz rfl
  have hz0 := hz z0 (by simp)
  have hz1 := hz z1 (by simp)
  have hz2 := hz z2 (by simp)
  refine (bytesNext_wp (len1 := ⟨4⟩) (mode := ⟨5⟩) (cell := ⟨6⟩) (op := ⟨7⟩) (cfg := ⟨8⟩) (roBase := ⟨9⟩) (recBase := ⟨10⟩)
    (fin := ⟨11⟩) (save := ⟨0⟩) (units := ⟨1⟩) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) v1 v6).weaken ?_
  intro w _ _ _ hrun
  dsimp only at hrun
  rw [v8, v31, ht1] at hrun
  refine ⟨V cur.id, fun hr => ?_, fun hr => ?_, fun hw => ?_, hrun⟩
  · obtain ⟨k0, k1⟩ := v46 hz0 hr
    have ks := k1 miss (List.mem_append_right _ (List.mem_singleton.2 rfl))
    rw [v45, BitVec.xor_eq_zero_iff] at ks
    obtain ⟨key, i1, i2, i3⟩ := hram hr k0 fun x hx => k1 x (List.mem_append_left _ hx)
    rw [ks, v43] at i1
    refine ⟨key, i1, by rw [i2, v10], fun hk => ?_⟩
    have := v49 hz2 (i3.trans hk)
    rw [v8, ht1] at this
    exact this
  · rw [hro hr, v12, v11]; rfl
  · rw [v48, v47, hw, v44, v43] at hz1
    rw [show maskOf (!false) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes, BitVec.xor_eq_zero_iff] at hz1
    exact hz1

/-- **`R_21`.** -/
theorem bytes_lane {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat}
    (hb : IsRegion b (SemM.regionC rRecBytes "sbpf_rec_bytes" 1 sysCarry recBytesProg))
    {save units a done len1 mode cell op cfg roBase recBase fin ret : BitVec 64}
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rRecBytes) save units
      [a, done, len1, mode, cell, op, cfg, roBase, recBase, fin] ret) :
    BytesLane b mem sponge K save units a done len1 mode cell op cfg roBase recBase fin ret := by
  refine RunsTo.lane (Q := BytesLane b mem sponge K save units a done len1 mode cell op cfg roBase recBase fin) hb h ?_
  intro _ V es h0 h1 hc
  have key := bytes_wp (b := b) (mem := mem) (sponge := sponge) (K := K) (V := V) (es := es)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := carry_at hc
  rw [h0, h1, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9] at key
  exact key

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms PanZk.Zkvm.SbpfChipletSound.bytes_lane
