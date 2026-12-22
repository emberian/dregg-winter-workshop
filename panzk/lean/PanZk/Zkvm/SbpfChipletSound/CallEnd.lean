-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.CallCommon

/-!
# `PanZk.Zkvm.SbpfChipletSound.CallEnd`: a lane of `sbpf_rec_end`

`end_lane`: a lane that does not trap goes to `sbpf_sys_ret` with a configuration that is the old one but
for the cell of the next record.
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

theorem even_xor {x : BitVec 64} (h : x &&& 1#64 = 0#64) : x ^^^ 1#64 = x + 1#64 := by
  rw [BitVec.add_eq_or_of_and_eq_zero x 1#64 h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun z => z.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_or]
  revert this
  cases x.getLsbD i <;> cases (1#64 : BitVec 64).getLsbD i <;> decide

theorem even_two {x : BitVec 64} (h : x &&& 1#64 = 0#64) : (x + 2#64) &&& 1#64 = 0#64 := by
  have h := congrArg BitVec.toNat h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and] at h ⊢
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod] at h ⊢
  rw [BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat] at h ⊢
  omega

/-- The configuration at `c'` is that at `c`, with `next` the cell of the next record. -/
structure CfgCopy (mem : Heap) (c c' next : BitVec 64) : Prop where
  c0 : mem c' = mem c
  c1 : mem (c' + 1#64) = mem (c + 1#64)
  c2 : mem (c' + 2#64) = mem (c + 2#64)
  c3 : mem (c' + 3#64) = mem (c + 3#64)
  ro : (mem (c' + 4#64)).1 = (mem (c + 4#64)).1
  next : (mem (c' + 4#64)).2 = next

/-- Where a lane goes. -/
def EndLane (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (save units next op cfg r0 ret : BitVec 64) : Prop :=
  ∃ c' : BitVec 64, CfgCopy mem cfg c' next ∧
    RunsTo b mem sponge K (BitVec.ofNat 64 rSysRet) save units [0#64, 0#64, 0#64, 0#64, 0#64, op, c', r0, 0#64, 0#64] ret

theorem end_wp : SemBWP mem sponge (Enters b mem sponge K) V ⟨12⟩ true 13 es recEndProg (fun w _ _ =>
    EndLane b mem sponge K (V 0) (V 1) (V 2) (V 7) (V 8) (V 9) (V w.id)) := by
  unfold recEndProg arg0W arg1W carryInW
  simp only [sem_pure_bind, Nat.reduceAdd]
  refine (bwp_consReadW (p := (⟨8⟩ : W .u64).toConsPtr) (by dsimp only [W.toConsPtr]; omega)).step ?_
  intro ⟨c0, c1⟩ n1 e1 _ ⟨a1, b1, c1, w1, _⟩
  obtain ⟨u1, t1⟩ := w1 rfl
  dsimp only [W.toConsPtr] at b1 c1 u1 t1 ⊢
  refine (SemBWP.of_semWP (wp_addKW (a := (⟨8⟩ : W .u64)) (by dsimp only; omega))).step ?_
  intro p1 n2 e2 _ ⟨a2, b2, _, v2⟩
  dsimp only at v2
  refine (bwp_consReadW (p := p1.toConsPtr) (by dsimp only [W.toConsPtr]; omega)).step ?_
  intro ⟨c2, c3⟩ n3 e3 _ ⟨a3, b3, c3, w3, _⟩
  obtain ⟨u3, t3⟩ := w3 rfl
  dsimp only [W.toConsPtr] at b3 c3 u3 t3 ⊢
  refine (SemBWP.of_semWP (wp_addKW (a := (⟨8⟩ : W .u64)) (by dsimp only; omega))).step ?_
  intro p2 n4 e4 _ ⟨a4, b4, _, v4⟩
  dsimp only at v4
  refine (bwp_consReadW (p := p2.toConsPtr) (by dsimp only [W.toConsPtr]; omega)).step ?_
  intro ⟨c4, c5⟩ n5 e5 _ ⟨a5, b5, c5, w5, _⟩
  obtain ⟨u5, t5⟩ := w5 rfl
  dsimp only [W.toConsPtr] at b5 c5 u5 t5 ⊢
  refine (SemBWP.of_semWP (wp_addKW (a := (⟨8⟩ : W .u64)) (by dsimp only; omega))).step ?_
  intro p3 n6 e6 _ ⟨a6, b6, _, v6⟩
  dsimp only at v6
  refine (bwp_consReadW (p := p3.toConsPtr) (by dsimp only [W.toConsPtr]; omega)).step ?_
  intro ⟨c6, c7⟩ n7 e7 _ ⟨a7, b7, c7, w7, _⟩
  obtain ⟨u7, t7⟩ := w7 rfl
  dsimp only [W.toConsPtr] at b7 c7 u7 t7 ⊢
  refine (SemBWP.of_semWP (wp_addKW (a := (⟨8⟩ : W .u64)) (by dsimp only; omega))).step ?_
  intro p4 n8 e8 _ ⟨a8, b8, _, v8⟩
  dsimp only at v8
  refine (bwp_consReadW (p := p4.toConsPtr) (by dsimp only [W.toConsPtr]; omega)).step ?_
  intro ⟨c8, x9⟩ n9 e9 _ ⟨a9, b9, c9, w9, _⟩
  obtain ⟨u9, t9⟩ := w9 rfl
  dsimp only [W.toConsPtr] at b9 c9 u9 t9 ⊢
  rw [v2] at u3 t3
  rw [v4] at u5 t5
  rw [v6] at u7 t7
  rw [v8] at u9
  refine (bwp_hashAllocW (by omega) (by omega) (by omega) (by omega)).step ?_
  intro q0 n10 e10 _ ⟨a10, b10, v10, _⟩
  obtain ⟨h0, h1⟩ := v10 rfl
  refine (bwp_hashAllocW (by omega) (by omega) (by omega) (by omega)).step ?_
  intro q1 n11 e11 _ ⟨a11, b11, v11, _⟩
  obtain ⟨h2, h3⟩ := v11 rfl
  refine (bwp_consAllocW (s := ⟨2⟩) (by omega) (by dsimp only; omega)).step ?_
  intro q2 n12 e12 _ ⟨a12, b12, v12, _⟩
  have h4 := v12 rfl
  refine (SemBWP.of_semWP (wp_addKW (a := (⟨q0.id⟩ : W .u64)) (by dsimp only; omega))).step ?_
  intro s2 n13 e13 _ ⟨a13, b13, _, v13⟩
  refine (SemBWP.of_semWP (wp_xorW (a := (⟨q1.id⟩ : W .u64)) (by dsimp only; omega) (by omega))).step ?_
  intro d1 n14 e14 _ ⟨a14, b14, _, v14⟩
  refine (SemBWP.of_semWP (wp_addKW (a := (⟨q0.id⟩ : W .u64)) (by dsimp only; omega))).step ?_
  intro s4 n15 e15 _ ⟨a15, b15, _, v15⟩
  refine (SemBWP.of_semWP (wp_xorW (a := (⟨q2.id⟩ : W .u64)) (by dsimp only; omega) (by omega))).step ?_
  intro d2 n16 e16 _ ⟨a16, b16, _, v16⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro one n17 e17 _ ⟨a17, b17, _, v17⟩
  refine (SemBWP.of_semWP (wp_andW (a := (⟨q0.id⟩ : W .u64)) (by dsimp only; omega) (by omega))).step ?_
  intro ev n18 e18 _ ⟨a18, b18, _, v18⟩
  refine (SemBWP.of_semWP (wp_requireZerosW ?_)).step ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e <;> subst e <;> omega
  intro _ n19 e19 _ ⟨a19, _, hz⟩
  have hz := hz rfl
  have z1 := hz d1 (by simp)
  have z2 := hz d2 (by simp)
  have z3 := hz ev (by simp)
  dsimp only at v13 v14 v15 v16 v18
  rw [v14, BitVec.xor_eq_zero_iff, v13] at z1
  rw [v16, BitVec.xor_eq_zero_iff, v15] at z2
  rw [v18, v17] at z3
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n20 e20 _ ⟨a20, b20, _, v20⟩
  refine (bwp_goTo false (r := rSysRet) (save := ⟨0⟩) (units := ⟨1⟩) (carry := [z, z, z, z, z, ⟨7⟩, ⟨q0.id⟩, ⟨9⟩, z, z])
    (by dsimp only; omega) (by dsimp only; omega) ?_).weaken ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  intro w _ _ _ ⟨_, _, hrun⟩
  have hrun := hrun rfl
  simp only [List.map_cons, List.map_nil] at hrun
  rw [v20] at hrun
  rw [even_xor z3] at h1
  rw [z1] at h2 h3
  rw [even_xor (even_two z3), BitVec.add_assoc] at h3
  rw [z2] at h4
  refine ⟨V q0.id, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hrun⟩
  · rw [h0, u1, t1]
  · rw [h1, u3, t3]
  · rw [h2, u5, t5]
  · rw [show V q0.id + 3#64 = V q0.id + (2#64 + 1#64) from rfl, h3, u7, t7]
  · rw [h4]; exact u9
  · rw [h4]

/-- **`R_22`.** -/
theorem end_lane (hb : IsRegion b (SemM.regionC rRecEnd "sbpf_rec_end" 1 sysCarry recEndProg))
    {save units next x1 x2 x3 x4 op cfg r0 x8 x9 ret : BitVec 64}
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rRecEnd) save units [next, x1, x2, x3, x4, op, cfg, r0, x8, x9] ret) :
    EndLane b mem sponge K save units next op cfg r0 ret := by
  refine RunsTo.lane (Q := EndLane b mem sponge K save units next op cfg r0) hb h ?_
  intro _ V es h0 h1 hc
  have key := end_wp (b := b) (mem := mem) (sponge := sponge) (K := K) (V := V) (es := es)
  obtain ⟨c0, _, _, _, _, c5, c6, c7, _, _⟩ := carry_at hc
  rw [h0, h1, c0, c5, c6, c7] at key
  exact key

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms PanZk.Zkvm.SbpfChipletSound.end_lane
