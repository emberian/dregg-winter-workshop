-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.CallCommon

/-!
# `PanZk.Zkvm.SbpfChipletSound.CallChunk`: a lane of `sbpf_rec_chunk`

`chunk_lane`: a lane that does not trap has read a chunk's header, placed the chunk and gone to its bytes,
or found the record's last cell and gone to `sbpf_rec_end`.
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

variable {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {V : Nat → BitVec 64} {es : ESt}

private theorem wp_sar63 {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {a : W .u64} (ha : a.id < n) :
    SemWP V g gVal n es (sarW a 63) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = maskOf ((V a.id).getLsbD 63)) := by
  refine (wp_sarW ha).weaken ?_
  intro w n1 e1 _ ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, ?_⟩
  rw [h4]
  show (V a.id).sshiftRight 63 = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [maskOf_bit _ _ hi, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  by_cases h0 : i = 0
  · subst h0; simp
  · simp [show ¬ 64 ≤ i by omega, show ¬ (63 + i < 64) by omega]

private theorem xorM (p q : Bool) : maskOf p ^^^ maskOf q = maskOf (p ^^ q) := by cases p <;> cases q <;> decide

/-- What a lane at the cell `at_` has checked, and where it goes. -/
def ChunkLane (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (save units at_ op cfg recBase fin ret : BitVec 64) : Prop :=
  let va := (mem at_).1
  let tag := (mem at_).2
  let len := tag &&& 0x3FFFFFFFFFFFFFFF#64
  let roVaddr := (mem (cfg + 4#64)).1
  (tag ≠ 0#64 → (tag.getLsbD 62 ^^ tag.getLsbD 63) = true ∧ len ≠ 0#64 ∧
    (isRam va = false → tag.getLsbD 63 = false ∧ PlaceOk roVaddr (mem (cfg + 3#64)).2 va (len - 1#64)) ∧
    RunsTo b mem sponge K (BitVec.ofNat 64 rRecBytes) save units
      [placeAt roVaddr va, 0#64, len - 1#64, bitN (isRam va) 0 ^^^ bitN (tag.getLsbD 63) 1, at_ + 1#64, op, cfg,
        (mem (cfg + 3#64)).1, recBase, fin] ret) ∧
  (tag = 0#64 → RunsTo b mem sponge K (BitVec.ofNat 64 rRecEnd) save units
    [at_ + 1#64, 0#64, 0#64, 0#64, 0#64, op, cfg, va, 0#64, 0#64] ret)

theorem chunk_wp : SemBWP mem sponge (Enters b mem sponge K) V ⟨12⟩ true 13 es recChunkProg (fun w _ _ =>
    ChunkLane b mem sponge K (V 0) (V 1) (V 2) (V 7) (V 8) (V 10) (V 11) (V w.id)) := by
  unfold recChunkProg arg0W arg1W carryInW badBit
  simp only [sem_pure_bind, Nat.reduceAdd]
  refine (bwp_consReadW (by dsimp only [W.toConsPtr]; omega)).step ?_
  intro ⟨va, tag⟩ n1 e1 _ ⟨a1, b1, c1, w1, _⟩
  obtain ⟨u1, t1⟩ := w1 rfl
  dsimp only [W.toConsPtr] at b1 c1 u1 t1 ⊢
  refine (SemBWP.of_semWP (wp_addKW (a := (⟨8⟩ : W .u64)) (by dsimp only; omega))).step ?_
  intro p3 n2 e2 _ ⟨a2, b2, _, v2⟩
  refine (bwp_consReadW (p := p3.toConsPtr) b2).step ?_
  intro ⟨roBase, roLen⟩ n3 e3 _ ⟨a3, b3, c3, w3, _⟩
  obtain ⟨u3, t3⟩ := w3 rfl
  dsimp only [W.toConsPtr] at b3 c3 u3 t3 v2 ⊢
  refine (SemBWP.of_semWP (wp_addKW (a := (⟨8⟩ : W .u64)) (by dsimp only; omega))).step ?_
  intro p4 n4 e4 _ ⟨a4, b4, _, v4⟩
  refine (bwp_consReadW (p := p4.toConsPtr) b4).step ?_
  intro ⟨roV, x4⟩ n5 e5 _ ⟨a5, b5, c5, w5, _⟩
  obtain ⟨u5, _⟩ := w5 rfl
  dsimp only [W.toConsPtr] at b5 c5 u5 v4 ⊢
  rw [v2] at u3 t3
  rw [v4] at u5
  refine (SemBWP.of_semWP (wp_neZeroW (a := tag) (by omega))).step ?_
  intro more n6 e6 _ ⟨a6, b6, _, v6⟩
  refine (SemBWP.of_semWP (wp_flagW (d := tag) (k := 62) (by decide) (by omega))).step ?_
  intro rd n7 e7 _ ⟨a7, b7, _, v7⟩
  refine (SemBWP.of_semWP (wp_sar63 (a := tag) (by omega))).step ?_
  intro wr n8 e8 _ ⟨a8, b8, _, v8⟩
  refine (SemBWP.of_semWP (wp_xorW (a := rd) (b := ⟨wr.id⟩) (by omega) (by dsimp only; omega))).step ?_
  intro role n9 e9 _ ⟨a9, b9, _, v9⟩
  rw [v7, v8, xorM] at v9
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k n10 e10 _ ⟨a10, b10, _, v10⟩
  refine (SemBWP.of_semWP (wp_andW (a := tag) (by omega) (by omega))).step ?_
  intro len n11 e11 _ ⟨a11, b11, _, v11⟩
  rw [v10] at v11
  refine (SemBWP.of_semWP (wp_subKW (a := len) (by omega))).step ?_
  intro len1 n12 e12 _ ⟨a12, b12, _, v12⟩
  refine (SemBWP.of_semWP (wp_placeW (roVaddr := roV) (roLen := roLen) (va := va) (len1 := len1) (by omega) (by omega) (by omega)
    (by omega))).step ?_
  intro ⟨ram, a, out⟩ n13 e13 _ ⟨a13, b13, c13, d13, v13, hat, t, ht, hpl⟩
  dsimp only at b13 c13 d13 v13 hat ht hpl ⊢
  refine (SemBWP.of_semWP (wp_orW (a := ⟨wr.id⟩) (b := out) (by dsimp only; omega) (by omega))).step ?_
  intro o1 n14 e14 _ ⟨a14, b14, _, v14⟩
  refine (SemBWP.of_semWP (wp_notW (a := ram) (by omega))).step ?_
  intro nr n15 e15 _ ⟨a15, b15, _, v15⟩
  refine (SemBWP.of_semWP (wp_andW (a := o1) (b := nr) (by omega) (by omega))).step ?_
  intro o2 n16 e16 _ ⟨a16, b16, _, v16⟩
  refine (SemBWP.of_semWP (wp_notW (a := role) (by omega))).step ?_
  intro nl n17 e17 _ ⟨a17, b17, _, v17⟩
  refine (SemBWP.of_semWP (wp_isZeroW (a := len) (by omega))).step ?_
  intro lz n18 e18 _ ⟨a18, b18, _, v18⟩
  refine (SemBWP.of_semWP (wp_orW (a := nl) (b := lz) (by omega) (by omega))).step ?_
  intro o3 n19 e19 _ ⟨a19, b19, _, v19⟩
  refine (SemBWP.of_semWP (wp_orW (a := o2) (b := o3) (by omega) (by omega))).step ?_
  intro bad n20 e20 _ ⟨a20, b20, _, v20⟩
  refine (SemBWP.of_semWP (wp_andW (a := bad) (b := more) (by omega) (by omega))).step ?_
  intro bm n21 e21 _ ⟨a21, b21, _, v21⟩
  rw [v8, ht, SysM.orM] at v14
  rw [v13, notM] at v15
  rw [v14, v15, andM] at v16
  rw [v9, notM] at v17
  rw [v17, v18, SysM.orM] at v19
  rw [v16, v19, SysM.orM] at v20
  rw [v20, v6, andM] at v21
  refine (SemBWP.of_semWP (wp_requireZerosW ?_)).step ?_
  · intro x hx
    rw [List.mem_singleton.1 hx]; dsimp only; omega
  intro _ n22 e22 _ ⟨a22, _, hz⟩
  have hz := hz rfl _ (List.mem_singleton.2 rfl)
  dsimp only at hz
  rw [v21] at hz
  have hz := zeroM hz
  refine (SemBWP.of_semWP (wp_bitW (k := 0) (by decide) (by omega) v13)).step ?_
  intro m0 n23 e23 _ ⟨a23, b23, _, v23⟩
  refine (SemBWP.of_semWP (wp_bitW (m := ⟨wr.id⟩) (k := 1) (by decide) (by dsimp only; omega) v8)).step ?_
  intro m1 n24 e24 _ ⟨a24, b24, _, v24⟩
  refine (SemBWP.of_semWP (wp_xorW (a := m0) (b := m1) (by omega) (by omega))).step ?_
  intro mode n25 e25 _ ⟨a25, b25, _, v25⟩
  have v25 : V mode.id = bitN (isRam (V va.id)) 0 ^^^ bitN ((V tag.id).getLsbD 63) 1 := by rw [v25, v24, v23]; rfl
  refine (SemBWP.of_semWP (wp_addKW (a := (⟨2⟩ : W .u64)) (by dsimp only; omega))).step ?_
  intro nx n26 e26 _ ⟨a26, b26, _, v26⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n27 e27 _ ⟨a27, b27, _, v27⟩
  dsimp only at v26
  refine (bwp_branch (T := RunsTo b mem sponge K (BitVec.ofNat 64 rRecBytes) (V 0) (V 1)
      ([a, z, len1, mode, nx, ⟨7⟩, ⟨8⟩, roBase, ⟨10⟩, ⟨11⟩].map fun w => V w.id))
    (F := RunsTo b mem sponge K (BitVec.ofNat 64 rRecEnd) (V 0) (V 1)
      ([nx, z, z, z, z, ⟨7⟩, ⟨8⟩, va, z, z].map fun w => V w.id)) (by omega) v6 ?_ ?_).weaken ?_
  · intro g' m0 _ h0
    refine (bwp_goTo false (save := ⟨0⟩) (units := ⟨1⟩) (by dsimp only; omega) (by dsimp only; omega) ?_).weaken ?_
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact fun w n' _ _ ⟨_, k1, k2⟩ => ⟨k1, k2⟩
  · intro g' m0 _ h0
    refine (bwp_goTo false (save := ⟨0⟩) (units := ⟨1⟩) (by dsimp only; omega) (by dsimp only; omega) ?_).weaken ?_
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact fun w n' _ _ ⟨_, k1, k2⟩ => ⟨k1, fun h => k2 (by rw [h]; rfl)⟩
  · intro w _ _ _ ⟨hT, hF⟩
    simp only [List.map_cons, List.map_nil] at hT hF
    rw [hat, v27, v12, v11, v25, v26, u3, u5, u1, t1] at hT
    rw [v26, v27, u1] at hF
    rw [t1] at hF hz
    rw [u1, v11, t1] at hz
    rw [v12, v11, u1, t1, u5, t3] at hpl
    unfold ChunkLane
    dsimp only
    refine ⟨fun h => ?_, fun h => hF (by simp [h])⟩
    simp only [ne_eq, h, not_false_eq_true, decide_true, Bool.and_true, Bool.or_eq_false_iff, Bool.not_eq_false',
      decide_eq_false_iff_not] at hz
    refine ⟨hz.2.1, hz.2.2, fun hr => ?_, hT (by simp [h])⟩
    rw [hr] at hz
    simp only [Bool.not_false, Bool.and_true, Bool.or_eq_false_iff] at hz
    exact ⟨hz.1.1, hpl hz.1.2⟩

/-- **`R_20`.** -/
theorem chunk_lane (hb : IsRegion b (SemM.regionC rRecChunk "sbpf_rec_chunk" 1 sysCarry recChunkProg))
    {save units at_ x1 x2 x3 x4 op cfg x7 recBase fin ret : BitVec 64}
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rRecChunk) save units [at_, x1, x2, x3, x4, op, cfg, x7, recBase, fin] ret) :
    ChunkLane b mem sponge K save units at_ op cfg recBase fin ret := by
  refine RunsTo.lane (Q := ChunkLane b mem sponge K save units at_ op cfg recBase fin) hb h ?_
  intro _ V es h0 h1 hc
  have key := chunk_wp (b := b) (mem := mem) (sponge := sponge) (K := K) (V := V) (es := es)
  obtain ⟨c0, _, _, _, _, c5, c6, _, c8, c9⟩ := carry_at hc
  rw [h0, h1, c0, c5, c6, c8, c9] at key
  exact key

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms PanZk.Zkvm.SbpfChipletSound.chunk_lane
