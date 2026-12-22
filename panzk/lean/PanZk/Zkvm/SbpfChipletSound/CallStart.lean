-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.CallCommon

/-!
# `PanZk.Zkvm.SbpfChipletSound.CallStart`: a lane of `sbpf_rec`

`rec_lane`: a lane that does not trap has compared the record's number, position and arguments with the
call's and its units with the budget.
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

/-- What a lane has checked, and where it goes. -/
def RecLane (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (save units op cfg number recBase fin ret : BitVec 64) : Prop :=
  let at_ := (mem (cfg + 4#64)).2
  let charge := (mem (at_ + 1#64)).1
  let now := units &&& 0xFFFFFFFF#64
  let r := rec4 mem save
  mem at_ = (number, now) ∧ charge >>> 31 = 0#64 ∧ (now + charge).toNat ≤ (mem budgetCell).1.toNat ∧
    (mem (at_ + 1#64)).2 = r.1 ∧ mem (at_ + 2#64) = (r.2.1, r.2.2.1) ∧
    mem (at_ + 3#64) = (r.2.2.2, (rec4 mem (save + 2#64)).1) ∧
    RunsTo b mem sponge K (BitVec.ofNat 64 rRecChunk) save (units + charge)
      [at_ + 4#64, 0#64, 0#64, 0#64, 0#64, op, cfg, 0#64, recBase, fin] ret

theorem bwp_argsW {CallOk : SRec → Prop} {g : W .mask} {n : Nat} {save at_ a1 : W .u64} (h1 : save.id < n) (h2 : at_.id < n)
    (h3 : a1.id < n) :
    SemBWP mem sponge CallOk V g true n es (argsW save at_ a1) (fun xs n' _ => n < n' ∧ (∀ x ∈ xs, x.id < n') ∧
      ((∀ x ∈ xs, V x.id = 0#64) → V a1.id = (rec4 mem (V save.id)).1 ∧
        mem (V at_.id + 2#64) = ((rec4 mem (V save.id)).2.1, (rec4 mem (V save.id)).2.2.1) ∧
        mem (V at_.id + 3#64) = ((rec4 mem (V save.id)).2.2.2, (rec4 mem (V save.id + 2#64)).1))) := by
  unfold argsW
  refine (SemBWP.of_semWP (wp_addKW (a := at_) (by omega))).step ?_
  intro p2 n6 e6 _ ⟨a6, b6, _, v6⟩
  refine (bwp_consReadW (p := p2.toConsPtr) (by dsimp only [W.toConsPtr]; omega)).step ?_
  intro ⟨a2, a3⟩ n7 e7 _ ⟨a7, b7, c7, w7, _⟩
  obtain ⟨u7, t7⟩ := w7 rfl
  dsimp only [W.toConsPtr] at b7 c7 u7 t7 ⊢
  refine (SemBWP.of_semWP (wp_addKW (a := at_) (by omega))).step ?_
  intro p3 n8 e8 _ ⟨a8, b8, _, v8⟩
  refine (bwp_consReadW (p := p3.toConsPtr) (by dsimp only [W.toConsPtr]; omega)).step ?_
  intro ⟨a4, a5⟩ n9 e9 _ ⟨a9, b9, c9, w9, _⟩
  obtain ⟨u9, t9⟩ := w9 rfl
  dsimp only [W.toConsPtr] at b9 c9 u9 t9 ⊢
  rw [v6] at u7 t7
  rw [v8] at u9 t9
  refine (bwp_hashReadW (p := save.toHashPtr) (by dsimp only [W.toHashPtr]; omega)).step ?_
  intro ⟨r1, r2, r3, r4⟩ n10 e10 _ ⟨a10, o1, o2, o3, o4, w10, _⟩
  obtain ⟨g1, g2, g3, g4⟩ := w10 rfl
  dsimp only [W.toHashPtr] at o1 o2 o3 o4 g1 g2 g3 g4 ⊢
  refine (SemBWP.of_semWP (wp_addKW (a := save) (by omega))).step ?_
  intro s2 n11 e11 _ ⟨a11, b11, _, v11⟩
  refine (bwp_hashReadW (p := s2.toHashPtr) b11).step ?_
  intro ⟨r5, y1, y2, y3⟩ n12 e12 _ ⟨a12, o5, _, _, _, w12, _⟩
  obtain ⟨g5, _, _, _⟩ := w12 rfl
  dsimp only [W.toHashPtr] at o5 g5 ⊢
  rw [v11] at g5
  refine (SemBWP.of_semWP (wp_xorW (a := a1) (b := r1) (by omega) (by omega))).step ?_
  intro z4 n22 e22 _ ⟨a22, b22, _, v22⟩
  refine (SemBWP.of_semWP (wp_xorW (a := a2) (b := r2) (by omega) (by omega))).step ?_
  intro z5 n23 e23 _ ⟨a23, b23, _, v23⟩
  refine (SemBWP.of_semWP (wp_xorW (a := a3) (b := r3) (by omega) (by omega))).step ?_
  intro z6 n24 e24 _ ⟨a24, b24, _, v24⟩
  refine (SemBWP.of_semWP (wp_xorW (a := a4) (b := r4) (by omega) (by omega))).step ?_
  intro z7 n25 e25 _ ⟨a25, b25, _, v25⟩
  refine (SemBWP.of_semWP (wp_xorW (a := a5) (b := r5) (by omega) (by omega))).step ?_
  intro z8 n26 e26 _ ⟨a26, b26, _, v26⟩
  refine SemBWP.pure fun _ _ _ => ⟨by omega, ?_, fun hz => ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by omega, by omega, by omega, by omega, b26⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hz
  obtain ⟨k4, k5, k6, k7, k8⟩ := hz
  rw [v22, BitVec.xor_eq_zero_iff] at k4
  rw [v23, BitVec.xor_eq_zero_iff] at k5
  rw [v24, BitVec.xor_eq_zero_iff] at k6
  rw [v25, BitVec.xor_eq_zero_iff] at k7
  rw [v26, BitVec.xor_eq_zero_iff] at k8
  unfold rec4
  dsimp only
  rw [← g1, ← g2, ← g3, ← g4, ← g5, ← k4, ← k5, ← k6, ← k7, ← k8, u7, t7, u9, t9]
  exact ⟨rfl, rfl, rfl⟩

theorem rec_wp : SemBWP mem sponge (Enters b mem sponge K) V ⟨12⟩ true 13 es recProg (fun w _ _ =>
    RecLane b mem sponge K (V 0) (V 1) (V 7) (V 8) (V 9) (V 10) (V 11) (V w.id)) := by
  unfold recProg arg0W arg1W carryInW badBit
  -- Not `simp only [sem_pure_bind]`: it takes 40 s on this program.
  iterate 7 rw [sem_pure_bind]
  refine (SemBWP.of_semWP (wp_addKW (a := (⟨8⟩ : W .u64)) (by dsimp only; omega))).step ?_
  intro p4 n1 e1 _ ⟨a1, b1, _, v1⟩
  dsimp only at v1
  refine (bwp_consReadW (p := p4.toConsPtr) (by dsimp only [W.toConsPtr]; omega)).step ?_
  intro ⟨x2, at_⟩ n2 e2 _ ⟨a2, b2, c2, w2, _⟩
  obtain ⟨u2, t2⟩ := w2 rfl
  dsimp only [W.toConsPtr] at b2 c2 u2 t2 ⊢
  refine (bwp_consReadW (p := at_.toConsPtr) (by dsimp only [W.toConsPtr]; omega)).step ?_
  intro ⟨h, spent⟩ n3 e3 _ ⟨a3, b3, c3, w3, _⟩
  obtain ⟨u3, t3⟩ := w3 rfl
  dsimp only [W.toConsPtr] at b3 c3 u3 t3 ⊢
  refine (SemBWP.of_semWP (wp_addKW (a := at_) (by omega))).step ?_
  intro p1 n4 e4 _ ⟨a4, b4, _, v4⟩
  refine (bwp_consReadW (p := p1.toConsPtr) (by dsimp only [W.toConsPtr]; omega)).step ?_
  intro ⟨charge, a1'⟩ n5 e5 _ ⟨a5, b5, c5, w5, _⟩
  obtain ⟨u5, t5⟩ := w5 rfl
  dsimp only [W.toConsPtr] at b5 c5 u5 t5 ⊢
  rw [v1] at t2
  rw [v4] at u5 t5
  refine (bwp_argsW (save := ⟨0⟩) (at_ := at_) (a1 := a1') (by dsimp only; omega) (by omega) (by omega)).step ?_
  intro args n12 e12 _ ⟨a12, b12, hargs⟩
  dsimp only at hargs
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro kb n13 e13 _ ⟨a13, b13, _, v13⟩
  refine (bwp_consReadW (p := kb.toConsPtr) (by dsimp only [W.toConsPtr]; omega)).step ?_
  intro ⟨budget, x14⟩ n14 e14 _ ⟨a14, b14, c14, w14, _⟩
  obtain ⟨u14, t14⟩ := w14 rfl
  dsimp only [W.toConsPtr] at b14 c14 u14 t14 ⊢
  rw [v13] at u14
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro m32 n15 e15 _ ⟨a15, b15, _, v15⟩
  refine (SemBWP.of_semWP (wp_andW (a := (⟨1⟩ : W .u64)) (by dsimp only; omega) (by omega))).step ?_
  intro now n16 e16 _ ⟨a16, b16, _, v16⟩
  refine (SemBWP.of_semWP (wp_addW (a := now) (b := charge) (by omega) (by omega))).step ?_
  intro used n17 e17 _ ⟨a17, b17, _, v17⟩
  dsimp only at v16
  rw [v15] at v16
  refine (SemBWP.of_semWP (wp_xorW (a := h) (b := ⟨9⟩) (by omega) (by dsimp only; omega))).step ?_
  intro z0 n18 e18 _ ⟨a18, b18, _, v18⟩
  refine (SemBWP.of_semWP (wp_xorW (a := spent) (b := now) (by omega) (by omega))).step ?_
  intro z1 n19 e19 _ ⟨a19, b19, _, v19⟩
  refine (SemBWP.of_semWP (wp_shrW (a := charge) (by omega))).step ?_
  intro z2 n20 e20 _ ⟨a20, b20, _, v20⟩
  refine (SemBWP.of_semWP (wp_ltW (a := budget) (b := used) (by omega) (by omega))).step ?_
  intro z3 n21 e21 _ ⟨a21, b21, _, v21⟩
  rw [sem_pure_bind]
  refine (SemBWP.of_semWP (wp_requireZerosW ?_)).step ?_
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with e | e | e | e <;> subst e <;> (try dsimp only) <;> omega
    · exact Nat.lt_trans (b12 x h) (by omega)
  intro _ n27 e27 _ ⟨a27, _, hz⟩
  have hz := hz rfl
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n28 e28 _ ⟨a28, b28, _, v28⟩
  refine (SemBWP.of_semWP (wp_addW (a := (⟨1⟩ : W .u64)) (b := charge) (by dsimp only; omega) (by omega))).step ?_
  intro un n29 e29 _ ⟨a29, b29, _, v29⟩
  refine (SemBWP.of_semWP (wp_addKW (a := at_) (by omega))).step ?_
  intro p n30 e30 _ ⟨a30, b30, _, v30⟩
  dsimp only at v29
  refine (bwp_goTo false (r := rRecChunk) (save := ⟨0⟩) (units := un) (carry := [p, z, z, z, z, ⟨7⟩, ⟨8⟩, z, ⟨10⟩, ⟨11⟩])
    (by dsimp only; omega) (by omega) ?_).weaken ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  intro w _ _ _ ⟨_, _, hrun⟩
  have hrun := hrun rfl
  simp only [List.map_cons, List.map_nil] at hrun
  rw [v28, v29, v30, u5, t2] at hrun
  have hargs := hargs fun x hx => hz x (List.mem_append_right _ hx)
  have hz := fun x hx => hz x (List.mem_append_left _ hx)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hz
  obtain ⟨k0, k1, k2, k3⟩ := hz
  dsimp only at v18
  rw [v18, BitVec.xor_eq_zero_iff] at k0
  rw [v19, BitVec.xor_eq_zero_iff] at k1
  rw [v20] at k2
  rw [v21] at k3
  have k3 := of_decide_eq_false (zeroM k3)
  rw [v17, v16, u5, u14] at k3
  rw [u5] at k2
  rw [t2] at u3 t3 u5 t5 k2 k3 hargs
  unfold RecLane
  dsimp only
  exact ⟨Prod.ext (u3.symm.trans k0) (t3.symm.trans (k1.trans v16)), k2, Nat.le_of_not_lt k3, t5.symm.trans hargs.1, hargs.2.1, hargs.2.2,
    hrun⟩

/-- **`R_19`.** -/
theorem rec_lane (hb : IsRegion b (SemM.regionC rRec "sbpf_rec" 1 sysCarry recProg))
    {save units x0 x1 x2 x3 x4 op cfg number recBase fin ret : BitVec 64}
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rRec) save units [x0, x1, x2, x3, x4, op, cfg, number, recBase, fin] ret) :
    RecLane b mem sponge K save units op cfg number recBase fin ret := by
  refine RunsTo.lane (Q := RecLane b mem sponge K save units op cfg number recBase fin) hb h ?_
  intro _ V es h0 h1 hc
  have key := rec_wp (b := b) (mem := mem) (sponge := sponge) (K := K) (V := V) (es := es)
  obtain ⟨_, _, _, _, _, c5, c6, c7, c8, c9⟩ := carry_at hc
  rw [h0, h1, c5, c6, c7, c8, c9] at key
  exact key

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms PanZk.Zkvm.SbpfChipletSound.rec_lane
