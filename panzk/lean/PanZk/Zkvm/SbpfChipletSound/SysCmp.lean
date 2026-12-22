-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.SysLoop

/-!
# `PanZk.Zkvm.SbpfChipletSound.SysCmp`: the compare loop

`cmp_lane`: what a lane of `sbpf_sys_cmp` that does not trap has read and where it goes. `cmp_loop`:
a run of the loop had its RAM operands in writable memory, and hands `R_16` the difference of the
first bytes that differ, to be written.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SbpfSyscalls
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec
open PanZk.Zkvm.SbpfWordSem (Bytes Cfg Word bitOff bitOff_eq alignW turn window spanMask splice laneRoom laneT1 halve firstDiff
  lane_diff winDiff winDiff_congr byteOf byteOf_shift windowAt windowAt_eq readLE readBytes cmpDiff cmp_step Cur chunkTake
  alignW_toNat next_fits)
open SysM

set_option autoImplicit false

/-- What a compare lane has checked, and where it goes. -/
def CmpLane (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (save units a y len1 mode roBase op cfg out recBase fin ret :
    BitVec 64) : Prop :=
  let ramA := mode.getLsbD 1
  let ramB := mode.getLsbD 3
  let t1 := laneT1 false a len1
  let op1 := op + (if ramA then 2#64 else 0#64)
  let op2 := op1 + windowRecs ramB y t1
  ∃ va z : BitVec 64,
    (if ramA then OneRead mem recBase op (alignW a) fin (a + t1) va else va = cellWord mem roBase a) ∧
    WindowIs mem ramB recBase op1 roBase fin y t1 z ∧
    let d := firstDiff (va &&& spanMask a (a + t1)) (turn (y - a) z &&& spanMask a (a + t1))
    let mode1 := mode ^^^ (if mode >>> 32 = 0#64 then d <<< 32 else 0#64)
    if laneRoom false a len1 < len1 then
      RunsTo b mem sponge K (BitVec.ofNat 64 rSysCmp) save units
        [a + t1 + 1#64, y + t1 + 1#64, len1 + ~~~t1, mode1, roBase, op2, cfg, out, recBase, fin] ret
    else
      RunsTo b mem sponge K (BitVec.ofNat 64 rSysCopy) save units
        [out, 0#64, 3#64, 0#64, mode1 >>> 32 ^^^ (mode1 >>> 32) <<< 32, op2, cfg, 0#64, recBase, fin] ret

private theorem wp_halve {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {β : Type} {k : Nat}
    (hk : k = 32 ∨ k = 16) {p q : W .u64} {cont : W .u64 → W .u64 → SemM β} {mem : Heap} {sponge : SpongeRel}
    {CallOk : SRec → Prop} {Goal : β → Nat → ESt → Prop} (hp : p.id < n) (hq : q.id < n)
    (hc : ∀ (p' q' : W .u64) (n' : Nat) (es' : ESt), n < n' → p'.id < n' → q'.id < n' →
      (V p'.id, V q'.id) = halve k (V p.id, V q.id) → SemBWP mem sponge CallOk V g gVal n' es' (cont p' q') Goal) :
    SemBWP mem sponge CallOk V g gVal n es (do
      let x ← xorW p q
      let s ← shlW x (UInt8.ofNat (64 - k))
      let same ← isZeroW s
      let p1 ← shrW p (UInt8.ofNat k)
      let p' ← muxW same p1 p
      let q1 ← shrW q (UInt8.ofNat k)
      let q' ← muxW same q1 q
      cont p' q') Goal := by
  refine (SemBWP.of_semWP (wp_xorW hp hq)).step ?_
  intro x n1 e1 _ ⟨a1, b1, _, v1⟩
  refine (SemBWP.of_semWP (wp_shlW b1)).step ?_
  intro s n2 e2 _ ⟨a2, b2, _, v2⟩
  refine (SemBWP.of_semWP (wp_isZeroW b2)).step ?_
  intro same n3 e3 _ ⟨a3, b3, _, v3⟩
  refine (SemBWP.of_semWP (wp_shrW (a := p) (by omega))).step ?_
  intro p1 n4 e4 _ ⟨a4, b4, _, v4⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro p' n5 e5 _ ⟨a5, b5, _, v5⟩
  refine (SemBWP.of_semWP (wp_shrW (a := q) (by omega))).step ?_
  intro q1 n6 e6 _ ⟨a6, b6, _, v6⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro q' n7 e7 _ ⟨a7, b7, _, v7⟩
  refine hc p' q' n7 e7 (by omega) (by omega) b7 ?_
  have s1 : (UInt8.ofNat (64 - k)).toNat = 64 - k := by rcases hk with e | e <;> subst e <;> rfl
  have s2 : (UInt8.ofNat k).toNat = k := by rcases hk with e | e <;> subst e <;> rfl
  rw [v7, v6, v5, v4, v3, v2, v1, maskOf_getLsbD_zero, s1, s2]
  unfold halve
  dsimp only
  by_cases h : (V p.id ^^^ V q.id) <<< (64 - k) = 0#64
  · simp only [h, decide_true, ↓reduceIte]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem cmp_wp {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {V : Nat → BitVec 64} {es : ESt} :
    SemBWP mem sponge (Enters b mem sponge K) V ⟨12⟩ true 13 es sysCmpProg (fun w _ _ =>
      CmpLane b mem sponge K (V 0) (V 1) (V 2) (V 3) (V 4) (V 5) (V 6) (V 7) (V 8) (V 9) (V 10) (V 11) (V w.id)) := by
  unfold sysCmpProg arg0W arg1W carryInW
  simp only [sem_pure_bind, Nat.reduceAdd]
  refine (SemBWP.of_semWP (wp_flagW (k := 1) (by decide) (by dsimp only; omega))).step ?_
  intro ramA n1 e1 _ ⟨a1, b1, _, v1⟩
  refine (SemBWP.of_semWP (wp_flagW (k := 3) (by decide) (by dsimp only; omega))).step ?_
  intro ramB n2 e2 _ ⟨a2, b2, _, v2⟩
  refine (SemBWP.of_semWP wp_trueW).step ?_
  intro one n3 e3 _ ⟨a3, b3, _, v3⟩
  replace v3 : V one.id = maskOf true := v3
  refine (SemBWP.of_semWP (wp_notW (by dsimp only; omega))).step ?_
  intro na n4 e4 _ ⟨a4, b4, _, v4⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k7 n5 e5 _ ⟨a5, b5, _, v5⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro room n6 e6 _ ⟨a6, b6, _, v6⟩
  dsimp only at v1 v2 v4
  have hroom : V room.id = laneRoom false (V 2) (V 4) := by rw [v6, v5, v4]; rfl
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by dsimp only; omega))).step ?_
  intro more n7 e7 _ ⟨a7, b7, _, v7⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by dsimp only; omega))).step ?_
  intro t1 n8 e8 _ ⟨a8, b8, _, v8⟩
  dsimp only at v7 v8
  have ht1 : V t1.id = laneT1 false (V 2) (V 4) := by
    rw [v8, v7, maskOf_getLsbD_zero, hroom]
    unfold laneT1
    simp only [decide_eq_true_eq, BitVec.lt_def]
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by omega))).step ?_
  intro last n9 e9 _ ⟨a9, b9, _, v9⟩
  dsimp only at v9
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro m7 n10 e10 _ ⟨a10, b10, _, v10⟩
  refine (SemBWP.of_semWP (wp_andW (by dsimp only; omega) (by omega))).step ?_
  intro aw n11 e11 _ ⟨a11, b11, _, v11⟩
  have v11 : V aw.id = alignW (V 2) := by rw [v11, v10]; rfl
  refine (SemBWP.of_semWP (wp_shrW (by dsimp only; omega))).step ?_
  intro s4 n12 e12 _ ⟨a12, b12, _, v12⟩
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by omega))).step ?_
  intro cl n13 e13 _ ⟨a13, b13, _, v13⟩
  refine (SemBWP.of_semWP (wp_flagW (k := 3) (by decide) (by dsimp only; omega))).step ?_
  intro od n14 e14 _ ⟨a14, b14, _, v14⟩
  dsimp only at v12 v13 v14
  refine (bwp_operandW (r := (V 5).getLsbD 1) (o := true) (by omega) (by omega) (by dsimp only; omega) (by dsimp only; omega)
    (by omega) (by omega) (by omega) v1 v3 v14 (fun _ => rfl)).step ?_
  intro ⟨va, ta, bz, bad⟩ n15 e15 _ ⟨a15, p1, p2, p3, p4, tb, pt, p5, p6⟩
  dsimp only at p1 p2 p3 p4 pt p5 p6 ⊢
  refine (SemBWP.of_semWP (wp_bitW (k := 1) (by decide) (by omega) v1)).step ?_
  intro x2 n16 e16 _ ⟨a16, b16, _, v16⟩
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by omega))).step ?_
  intro op1 n17 e17 _ ⟨a17, b17, _, v17⟩
  dsimp only at v17
  have v17 : V op1.id = V 7 + (if (V 5).getLsbD 1 then 2#64 else 0#64) := by rw [v17, v16]
  refine (bwp_windowW (r := (V 5).getLsbD 3) (o := true) (by omega) (by omega) (by dsimp only; omega) (by omega)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by omega) v2 v3 (fun _ => rfl)).step ?_
  intro ⟨wz, wl, wb, wn⟩ n18 e18 _ ⟨a18, q1, q2, q3, q4, q5, q6, q7⟩
  dsimp only at q1 q2 q3 q4 q5 q6 q7 ⊢
  refine (SemBWP.of_semWP (wp_subW (by dsimp only; omega) (by dsimp only; omega))).step ?_
  intro ds n19 e19 _ ⟨a19, b19, _, v19⟩
  dsimp only at v19
  refine (SemBWP.of_semWP (wp_turnW (by omega) (by omega))).step ?_
  intro tz n20 e20 _ ⟨a20, b20, _, v20⟩
  refine (SemBWP.of_semWP (wp_anyW (by omega) (by omega) (fun y hy => Nat.lt_trans (p4 y hy) (by omega)) v1)).step ?_
  intro y0 n21 e21 _ ⟨a21, b21, _, v21⟩
  refine (SemBWP.of_semWP (wp_pastW (by omega) (by omega) (by dsimp only; omega) pt)).step ?_
  intro past n22 e22 _ ⟨a22, b22, _, v22⟩
  refine (SemBWP.of_semWP (wp_requireZerosW ?_)).step ?_
  · intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h
    · exact Nat.lt_trans (q4 x h) (by omega)
    · rw [h]; omega
    · rw [h]; omega
  intro _ n23 e23 _ ⟨a23, _, hz⟩
  have hz := hz rfl
  have hwin := q7 (fun x hx => hz x (by simp [hx])) rfl
  have hz0 := v21 (hz y0 (by simp))
  have hpast := v22 (hz past (by simp))
  refine (SemBWP.of_semWP (wp_spanW (by dsimp only; omega) (by omega))).step ?_
  intro span n24 e24 _ ⟨a24, b24, _, v24⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro p n25 e25 _ ⟨a25, b25, _, v25⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro q n26 e26 _ ⟨a26, b26, _, v26⟩
  simp only [List.forIn_cons, List.forIn_nil, sem_bind_assoc, sem_pure_bind]
  refine wp_halve (.inl rfl) (by omega) (by omega) ?_
  intro p1' q1' n27 e27 a27 b27 c27 v27
  refine wp_halve (.inr rfl) (by omega) (by omega) ?_
  intro p2' q2' n28 e28 a28 b28 c28 v28
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro x n29 e29 _ ⟨a29, b29, _, v29⟩
  refine (SemBWP.of_semWP (wp_shlW (by omega))).step ?_
  intro s n30 e30 _ ⟨a30, b30, _, v30⟩
  refine (SemBWP.of_semWP (wp_isZeroW (by omega))).step ?_
  intro same n31 e31 _ ⟨a31, b31, _, v31⟩
  refine (SemBWP.of_semWP (wp_shlW (a := p2') (by omega))).step ?_
  intro r1 n32 e32 _ ⟨a32, b32, _, v32⟩
  refine (SemBWP.of_semWP (wp_shlW (a := p2') (by omega))).step ?_
  intro r2 n33 e33 _ ⟨a33, b33, _, v33⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro r3 n34 e34 _ ⟨a34, b34, _, v34⟩
  refine (SemBWP.of_semWP (wp_shlW (a := q2') (by omega))).step ?_
  intro r4 n35 e35 _ ⟨a35, b35, _, v35⟩
  refine (SemBWP.of_semWP (wp_shlW (a := q2') (by omega))).step ?_
  intro r5 n36 e36 _ ⟨a36, b36, _, v36⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro r6 n37 e37 _ ⟨a37, b37, _, v37⟩
  refine (SemBWP.of_semWP (wp_shrW (a := r3) (by omega))).step ?_
  intro r7 n38 e38 _ ⟨a38, b38, _, v38⟩
  refine (SemBWP.of_semWP (wp_shrW (a := r6) (by omega))).step ?_
  intro r8 n39 e39 _ ⟨a39, b39, _, v39⟩
  refine (SemBWP.of_semWP (wp_subW (by omega) (by omega))).step ?_
  intro d n40 e40 _ ⟨a40, b40, _, v40⟩
  have hd : V d.id = firstDiff (V va.id &&& spanMask (V 2) (V 2 + laneT1 false (V 2) (V 4)))
      (turn (V 3 - V 2) (V wz.id) &&& spanMask (V 2) (V 2 + laneT1 false (V 2) (V 4))) := by
    have hpq : (V p2'.id, V q2'.id) = halve 16 (halve 32 (V va.id &&& spanMask (V 2) (V 2 + laneT1 false (V 2) (V 4)),
        turn (V 3 - V 2) (V wz.id) &&& spanMask (V 2) (V 2 + laneT1 false (V 2) (V 4)))) := by
      rw [v28, v27, v25, v26, v24, v20, v19, v9, ht1]
    unfold firstDiff
    rw [← hpq]
    dsimp only
    rw [v40, v39, v38, v37, v36, v35, v34, v33, v32, v31, v30, v29, maskOf_getLsbD_zero]
    by_cases h : (V p2'.id ^^^ V q2'.id) <<< 56 = 0#64
    · have h' : (V p2'.id ^^^ V q2'.id) <<< (56 : UInt8).toNat = 0#64 := h
      simp only [h, h', decide_true, ↓reduceIte]; rfl
    · have h' : ¬ (V p2'.id ^^^ V q2'.id) <<< (56 : UInt8).toNat = 0#64 := h
      simp only [h, h', decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  refine (SemBWP.of_semWP (wp_shrW (by dsimp only; omega))).step ?_
  intro hi n41 e41 _ ⟨a41, b41, _, v41⟩
  refine (SemBWP.of_semWP (wp_isZeroW (by omega))).step ?_
  intro fresh n42 e42 _ ⟨a42, b42, _, v42⟩
  refine (SemBWP.of_semWP (wp_shlW (a := d) (by omega))).step ?_
  intro d2 n43 e43 _ ⟨a43, b43, _, v43⟩
  refine (SemBWP.of_semWP (wp_andW (b := ⟨fresh.id⟩) (by omega) (by dsimp only; omega))).step ?_
  intro d3 n44 e44 _ ⟨a44, b44, _, v44⟩
  refine (SemBWP.of_semWP (wp_xorW (by dsimp only; omega) (by omega))).step ?_
  intro mode1 n45 e45 _ ⟨a45, b45, _, v45⟩
  dsimp only at v41 v44 v45
  have hmode : V mode1.id = V 5 ^^^ (if V 5 >>> 32 = 0#64 then V d.id <<< 32 else 0#64) := by
    rw [v45, v44, v43, v42, v41, maskAnd, show (32 : UInt8).toNat = 32 from rfl]
    simp only [decide_eq_true_eq]
  rw [hd] at hmode
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n46 e46 _ ⟨a46, b46, _, v46⟩
  -- What the reads give.
  have hA : if (V 5).getLsbD 1 = true then
      OneRead mem (V 10) (V 7) (alignW (V 2)) (V 11) (V 2 + laneT1 false (V 2) (V 4)) (V va.id)
      else V va.id = cellWord mem (V 6) (V 2) := by
    cases hr : (V 5).getLsbD 1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [(p6 hr).2 rfl, v13, v12]; rfl
    · simp only [↓reduceIte]
      obtain ⟨k0, k1⟩ := hz0 hr
      obtain ⟨key, j1, j2, j3⟩ := p5 hr k0 k1
      rw [v11] at j2
      rw [v9, ht1] at hpast
      exact ⟨key, j1, j2, fun hk => hpast (j3.trans hk)⟩
  rw [v17, ht1] at hwin
  rw [v17, ht1] at q6
  rw [ht1] at q5
  refine (bwp_ifW (b := decide ((V room.id).toNat < (V 4).toNat))
    (P := fun w n' _ => w.id < n' ∧ (decide ((V room.id).toNat < (V 4).toNat) = true →
      RunsTo b mem sponge K (BitVec.ofNat 64 rSysCmp) (V 0) (V 1)
        [V 2 + laneT1 false (V 2) (V 4) + 1#64, V 3 + laneT1 false (V 2) (V 4) + 1#64,
          V 4 + ~~~laneT1 false (V 2) (V 4), V mode1.id, V 6, V wn.id, V 8, V 9, V 10, V 11] (V w.id)))
    (Q := fun w n' _ => w.id < n' ∧ (decide ((V room.id).toNat < (V 4).toNat) = false →
      RunsTo b mem sponge K (BitVec.ofNat 64 rSysCopy) (V 0) (V 1)
        [V 9, 0#64, 3#64, 0#64, V mode1.id >>> 32 ^^^ (V mode1.id >>> 32) <<< 32, V wn.id, V 8, 0#64, V 10, V 11] (V w.id)))
    (by omega) v7 ?_ ?_ ?_)
  · intro g' n0 e0 h0
    unfold regionW
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro rg k1 _ _ ⟨i1, j1, _, u1⟩
    refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
    intro c1 k2 _ _ ⟨i2, j2, _, u2⟩
    refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
    intro c2 k3 _ _ ⟨i3, j3, _, u3⟩
    refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
    intro c3 k4 _ _ ⟨i4, j4, _, u4⟩
    refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by omega))).step ?_
    intro c4 k5 _ _ ⟨i5, j5, _, u5⟩
    dsimp only at u5 ⊢
    refine (bwp_callNextW (by omega) (by dsimp only; omega) (by dsimp only; omega) ?_).weaken ?_
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with e | e | e | e | e | e | e | e | e | e <;> subst e <;> (try dsimp only) <;> omega
    · intro w n' _ _ ⟨_, k1', k2', _⟩
      refine ⟨k1', fun h => ?_⟩
      have := RunsTo.of_call (k2' (by rw [h]; rfl))
      simp only [List.map_cons, List.map_nil] at this
      rw [u1, u2, u3, u5, u4, v9, q5, ht1] at this
      exact this
  · intro g' n0 e0 h0
    unfold regionW
    refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
    intro dd k1 _ _ ⟨i1, j1, _, u1⟩
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro rg k2 _ _ ⟨i2, j2, _, u2⟩
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro th k3 _ _ ⟨i3, j3, _, u3⟩
    refine (SemBWP.of_semWP (wp_shlW (a := dd) (by omega))).step ?_
    intro c3 k4 _ _ ⟨i4, j4, _, u4⟩
    refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
    intro c4 k5 _ _ ⟨i5, j5, _, u5⟩
    refine (bwp_callW (by omega) (by dsimp only; omega) (by dsimp only; omega) ?_).weaken ?_
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with e | e | e | e | e | e | e | e | e | e <;> subst e <;> (try dsimp only) <;> omega
    · intro w n' _ _ ⟨_, k1', k2', _⟩
      refine ⟨k1', fun h => ?_⟩
      have := RunsTo.of_call (k2' (by rw [h]; rfl))
      simp only [List.map_cons, List.map_nil] at this
      rw [u2, u3, u5, u4, u1, v46] at this
      exact this
  · intro tv fv m1 _ m2 _ r1 r2 ⟨s1, hT⟩ ⟨s2, hF⟩
    refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
    intro w m3 _ _ ⟨_, _, _, vw⟩
    rw [v7, maskOf_getLsbD_zero] at vw
    refine ⟨V va.id, V wz.id, hA, hwin, ?_⟩
    dsimp only
    rw [← hmode, ← q6, ← hroom, vw]
    by_cases h : (V room.id).toNat < (V 4).toNat
    · have h' : V room.id < V 4 := h
      simp only [h, h', decide_true, ↓reduceIte]
      exact hT (by simp [h])
    · have h' : ¬ V room.id < V 4 := h
      simp only [h, h', decide_false, ↓reduceIte, Bool.false_eq_true]
      exact hF (by simp [h])

/-- **`R_17`.** -/
theorem cmp_lane {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} (hb : IsRegion b sysCmpSrc)
    {save units a y len1 mode roBase op cfg out recBase fin ret : BitVec 64}
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rSysCmp) save units
      [a, y, len1, mode, roBase, op, cfg, out, recBase, fin] ret) :
    CmpLane b mem sponge K save units a y len1 mode roBase op cfg out recBase fin ret := by
  refine RunsTo.lane (Q := CmpLane b mem sponge K save units a y len1 mode roBase op cfg out recBase fin) hb h ?_
  intro _ V es h0 h1 hc
  have key := cmp_wp (b := b) (mem := mem) (sponge := sponge) (K := K) (V := V) (es := es)
  rw [h0, h1, show V 2 = a from hc 0 (by decide), show V 3 = y from hc 1 (by decide),
    show V 4 = len1 from hc 2 (by decide), show V 5 = mode from hc 3 (by decide), show V 6 = roBase from hc 4 (by decide),
    show V 7 = op from hc 5 (by decide), show V 8 = cfg from hc 6 (by decide), show V 9 = out from hc 7 (by decide),
    show V 10 = recBase from hc 8 (by decide), show V 11 = fin from hc 9 (by decide)] at key
  exact key

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms PanZk.Zkvm.SbpfChipletSound.cmp_lane
