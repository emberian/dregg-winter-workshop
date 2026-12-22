-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.SysCommon

/-!
# `PanZk.Zkvm.SbpfChipletSound.SysCopy`: a lane of `R_16`

`copy_lane`: a lane of `sbpf_sys_copy` that does not trap has written the chunk's bytes of one word
of the destination and goes on with the rest, or with `R_18` when there is none.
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
open PanZk.Zkvm.SbpfWordSem (bitOff alignW turn spanMask splice laneRoom laneT1)
open SysM

set_option autoImplicit false

theorem bwp_goTo {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {V : Nat → BitVec 64} {g : W .mask} {gv : Bool} {n : Nat}
    {es : ESt} (adj : Bool) {r : Nat} {save units : W .u64} {carry : List (W .u64)} (h0 : save.id < n) (h1 : units.id < n)
    (hc : ∀ w ∈ carry, w.id < n) :
    SemBWP mem sponge (Enters b mem sponge K) V g gv n es
      (do let k ← regionW r; if adj then callNextW k save units carry else callW k save units carry) (fun w n' _ =>
        n < n' ∧ w.id < n' ∧ (gv = true → RunsTo b mem sponge K (BitVec.ofNat 64 r) (V save.id) (V units.id)
          (carry.map fun w => V w.id) (V w.id))) := by
  unfold regionW
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k n1 e1 _ ⟨a1, b1, _, v1⟩
  cases adj
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine (bwp_callW b1 (by omega) (by omega) (fun w hw => Nat.lt_trans (hc w hw) a1)).weaken ?_
    intro w n2 e2 _ ⟨a2, b2, v2, _⟩
    exact ⟨by omega, b2, fun h => .of_call (v1 ▸ v2 h)⟩
  · simp only [↓reduceIte]
    refine (bwp_callNextW b1 (by omega) (by omega) (fun w hw => Nat.lt_trans (hc w hw) a1)).weaken ?_
    intro w n2 e2 _ ⟨a2, b2, v2, _⟩
    exact ⟨by omega, b2, fun h => .of_call (v1 ▸ v2 h)⟩

/-- What a copy lane has checked, and where it goes. -/
def CopyLane (b : SemBook) (mem : Heap) (sponge : SpongeRel) (K : Nat) (save units dst src len1 mode aux op cfg r0 recBase fin ret :
    BitVec 64) : Prop :=
  let down := mode.getLsbD 0
  let ram := mode.getLsbD 1
  let on := ram || mode.getLsbD 2
  let t1 := laneT1 down dst len1
  let at_ := if down then len1 - t1 else 0#64
  let cd := dst + at_
  let cs := src + at_
  let own := op + windowRecs ram cs t1
  let step := if down then 0#64 else t1 + 1#64
  ∃ y old key : BitVec 64,
    (on = true → ∃ z, WindowIs mem ram recBase op aux fin cs t1 z ∧ y = turn (cs - cd) z) ∧
    (on = false → y = aux) ∧
    Access mem recBase own key old (old ^^^ ((old ^^^ y) &&& spanMask cd (cd + t1))) ∧
    key >>> 1 = alignW cd >>> 1 ∧ (key.getLsbD 0 = true → (cd + t1).toNat < fin.toNat) ∧
    RunsTo b mem sponge K (BitVec.ofNat 64 (if laneRoom down dst len1 < len1 then rSysCopy else rSysRet)) save units
      [dst + step, src + step, len1 - t1 - 1#64, mode, aux, own + 2#64, cfg, r0, recBase, fin] ret

theorem maskAnd (x : BitVec 64) (b : Bool) : x &&& maskOf b = if b then x else 0#64 := by
  rw [BitVec.and_comm]; exact mask_and b x

theorem copy_wp {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {V : Nat → BitVec 64} {es : ESt} :
    SemBWP mem sponge (Enters b mem sponge K) V ⟨12⟩ true 13 es sysCopyProg (fun w _ _ =>
      CopyLane b mem sponge K (V 0) (V 1) (V 2) (V 3) (V 4) (V 5) (V 6) (V 7) (V 8) (V 9) (V 10) (V 11) (V w.id)) := by
  unfold sysCopyProg arg0W arg1W carryInW
  simp only [sem_pure_bind, Nat.reduceAdd]
  refine (SemBWP.of_semWP (wp_flagW (k := 0) (by decide) (by dsimp only; omega))).step ?_
  intro down n1 e1 _ ⟨a1, b1, _, v1⟩
  refine (SemBWP.of_semWP (wp_flagW (k := 1) (by decide) (by dsimp only; omega))).step ?_
  intro ram n2 e2 _ ⟨a2, b2, _, v2⟩
  refine (SemBWP.of_semWP (wp_flagW (k := 2) (by decide) (by dsimp only; omega))).step ?_
  intro ro n3 e3 _ ⟨a3, b3, _, v3⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro on n4 e4 _ ⟨a4, b4, _, v4⟩
  rw [v2, v3, orM] at v4
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by dsimp only; omega))).step ?_
  intro dl n5 e5 _ ⟨a5, b5, _, v5⟩
  refine (SemBWP.of_semWP (wp_notW (by dsimp only; omega))).step ?_
  intro nd n6 e6 _ ⟨a6, b6, _, v6⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro edge n7 e7 _ ⟨a7, b7, _, v7⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k7 n8 e8 _ ⟨a8, b8, _, v8⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro room n9 e9 _ ⟨a9, b9, _, v9⟩
  dsimp only at v1 v2 v3 v5 v6
  have hroom : V room.id = laneRoom ((V 5).getLsbD 0) (V 2) (V 4) := by
    rw [v9, v8, v7, v6, v5, v1, maskOf_getLsbD_zero]; rfl
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by dsimp only; omega))).step ?_
  intro more n10 e10 _ ⟨a10, b10, _, v10⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by dsimp only; omega))).step ?_
  intro t1 n11 e11 _ ⟨a11, b11, _, v11⟩
  dsimp only at v10 v11
  have ht1 : V t1.id = laneT1 ((V 5).getLsbD 0) (V 2) (V 4) := by
    rw [v11, v10, maskOf_getLsbD_zero, hroom]
    unfold laneT1
    simp only [decide_eq_true_eq, BitVec.lt_def]
  refine (SemBWP.of_semWP (wp_subW (by dsimp only; omega) (by omega))).step ?_
  intro off n12 e12 _ ⟨a12, b12, _, v12⟩
  refine (SemBWP.of_semWP (wp_andW (b := ⟨down.id⟩) (by omega) (by dsimp only; omega))).step ?_
  intro at_ n13 e13 _ ⟨a13, b13, _, v13⟩
  dsimp only at v12 v13
  have hat : V at_.id = if (V 5).getLsbD 0 then V 4 - laneT1 ((V 5).getLsbD 0) (V 2) (V 4) else 0#64 := by
    rw [v13, v12, ht1, v1, maskAnd]
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by omega))).step ?_
  intro cd n14 e14 _ ⟨a14, b14, _, v14⟩
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by omega))).step ?_
  intro cs n15 e15 _ ⟨a15, b15, _, v15⟩
  dsimp only at v14 v15
  rw [hat] at v14 v15
  refine (bwp_windowW (r := (V 5).getLsbD 1) (o := (V 5).getLsbD 1 || (V 5).getLsbD 2) (by omega) (by omega)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by omega) (by omega)
    v2 v4 (fun h => by rw [h]; rfl)).step ?_
  intro ⟨wz, wl, wb, wn⟩ n16 e16 _ ⟨a16, p1, p2, p3, p4, _, p6, p7⟩
  dsimp only at p1 p2 p3 p4 p6 p7 ⊢
  refine (SemBWP.of_semWP (wp_subW (by omega) (by omega))).step ?_
  intro ds n17 e17 _ ⟨a17, b17, _, v17⟩
  refine (SemBWP.of_semWP (wp_turnW (by omega) (by omega))).step ?_
  intro tz n18 e18 _ ⟨a18, b18, _, v18⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by dsimp only; omega))).step ?_
  intro y n19 e19 _ ⟨a19, b19, _, v19⟩
  rw [v4, maskOf_getLsbD_zero] at v19
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro last n20 e20 _ ⟨a20, b20, _, v20⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro m7 n21 e21 _ ⟨a21, b21, _, v21⟩
  refine (SemBWP.of_semWP (wp_andW (a := cd) (by omega) (by omega))).step ?_
  intro aw n22 e22 _ ⟨a22, b22, _, v22⟩
  have v22 : V aw.id = alignW (V cd.id) := by rw [v22, v21]; rfl
  refine (bwp_storeW (by dsimp only; omega) (by omega) (by omega)).step ?_
  intro ⟨old, after, tag, sb⟩ n23 e23 _ ⟨a23, q1, q2, q3, q4, key, q5, q6⟩
  dsimp only at q1 q2 q3 q4 q5 q6 ⊢
  refine (SemBWP.of_semWP (wp_spanW (by omega) (by omega))).step ?_
  intro span n24 e24 _ ⟨a24, b24, _, v24⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro x1 n25 e25 _ ⟨a25, b25, _, v25⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro x2 n26 e26 _ ⟨a26, b26, _, v26⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro want n27 e27 _ ⟨a27, b27, _, v27⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro miss n28 e28 _ ⟨a28, b28, _, v28⟩
  refine (SemBWP.of_semWP (wp_pastW (by omega) (by omega) (by dsimp only; omega) q5)).step ?_
  intro past n29 e29 _ ⟨a29, b29, _, v29⟩
  refine (SemBWP.of_semWP (wp_requireZerosW ?_)).step ?_
  · intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (h | h) | h | h
    · exact Nat.lt_trans (p4 x h) (by omega)
    · exact Nat.lt_trans (q4 x h) (by omega)
    · rw [h]; omega
    · rw [h]; omega
  intro _ n30 e30 _ ⟨a30, _, hz⟩
  have hz := hz rfl
  have hwin := p7 fun x hx => hz x (by simp [hx])
  obtain ⟨hacc, hkey⟩ := q6 fun x hx => hz x (by simp [hx])
  have hmiss := hz miss (by simp)
  have hpast := v29 (hz past (by simp))
  rw [v28, BitVec.xor_eq_zero_iff] at hmiss
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro t2 n31 e31 _ ⟨a31, b31, _, v31⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro up n32 e32 _ ⟨a32, b32, _, v32⟩
  rw [v1, notM] at v32
  refine (SemBWP.of_semWP (wp_andW (b := ⟨up.id⟩) (by omega) (by dsimp only; omega))).step ?_
  intro step n33 e33 _ ⟨a33, b33, _, v33⟩
  dsimp only at v33
  have hstep : V step.id = if (V 5).getLsbD 0 then 0#64 else laneT1 ((V 5).getLsbD 0) (V 2) (V 4) + 1#64 := by
    rw [v33, v32, v31, ht1, maskAnd]
    cases (V 5).getLsbD 0 <;> rfl
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by omega))).step ?_
  intro d' n34 e34 _ ⟨a34, b34, _, v34⟩
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by omega))).step ?_
  intro s' n35 e35 _ ⟨a35, b35, _, v35⟩
  refine (SemBWP.of_semWP (wp_subKW (by omega))).step ?_
  intro l' n36 e36 _ ⟨a36, b36, _, v36⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro o' n37 e37 _ ⟨a37, b37, _, v37⟩
  dsimp only at v34 v35 ⊢
  let carry : List (W .u64) := [d', s', l', ⟨5⟩, ⟨6⟩, o', ⟨8⟩, ⟨9⟩, ⟨10⟩, ⟨11⟩]
  have hcb : ∀ {m : Nat}, n37 < m → ∀ w ∈ carry, w.id < m := by
    intro m hm w hw
    simp only [carry, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with e | e | e | e | e | e | e | e | e | e <;> subst e <;> (try dsimp only) <;> omega
  refine (bwp_ifW (b := decide ((V room.id).toNat < (V 4).toNat))
    (P := fun w n' _ => w.id < n' ∧ (decide ((V room.id).toNat < (V 4).toNat) = true →
      RunsTo b mem sponge K (BitVec.ofNat 64 rSysCopy) (V 0) (V 1) (carry.map fun w => V w.id) (V w.id)))
    (Q := fun w n' _ => w.id < n' ∧ (decide ((V room.id).toNat < (V 4).toNat) = false →
      RunsTo b mem sponge K (BitVec.ofNat 64 rSysRet) (V 0) (V 1) (carry.map fun w => V w.id) (V w.id)))
    (by omega) v10 ?_ ?_ ?_)
  · intro g' n0 e0 h0
    refine (bwp_goTo true (save := ⟨0⟩) (units := ⟨1⟩) (carry := carry) (by dsimp only; omega) (by dsimp only; omega) (hcb h0)).weaken ?_
    exact fun w n' _ _ ⟨_, k1, k2⟩ => ⟨k1, fun h => k2 (by rw [h]; rfl)⟩
  · intro g' n0 e0 h0
    refine (bwp_goTo false (save := ⟨0⟩) (units := ⟨1⟩) (carry := carry) (by dsimp only; omega) (by dsimp only; omega) (hcb h0)).weaken ?_
    exact fun w n' _ _ ⟨_, k1, k2⟩ => ⟨k1, fun h => k2 (by rw [h]; rfl)⟩
  · intro tv fv m1 _ m2 _ r1 r2 ⟨s1, hT⟩ ⟨s2, hF⟩
    refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
    intro w m3 _ _ ⟨_, _, _, vw⟩
    rw [v10, maskOf_getLsbD_zero] at vw
    have hrun : RunsTo b mem sponge K
        (BitVec.ofNat 64 (if laneRoom ((V 5).getLsbD 0) (V 2) (V 4) < V 4 then rSysCopy else rSysRet)) (V 0) (V 1)
        (carry.map fun w => V w.id) (V w.id) := by
      rw [← hroom, vw]
      by_cases h : (V room.id).toNat < (V 4).toNat
      · have h' : V room.id < V 4 := h
        simp only [h, h', decide_true, ↓reduceIte]
        exact hT (by simp [h])
      · have h' : ¬ V room.id < V 4 := h
        simp only [h, h', decide_false, ↓reduceIte, Bool.false_eq_true]
        exact hF (by simp [h])
    simp only [carry, List.map_cons, List.map_nil] at hrun
    rw [v34, v35, v36, v37, v12, hstep, p6, v15, ht1] at hrun
    rw [p6] at hacc
    rw [hmiss, v27, v26, v25, v24, v20, v14, v15, ht1] at hacc
    rw [v22, v14] at hkey
    rw [v20, v14, ht1] at hpast
    refine ⟨V y.id, V old.id, key, fun ho => ?_, fun ho => ?_, hacc, hkey, hpast, hrun⟩
    · refine ⟨V wz.id, ?_, ?_⟩
      · have := hwin ho
        rw [v15, ht1] at this
        exact this
      · rw [v19, ho, v18, v17, v14, v15]; rfl
    · rw [v19, ho]; rfl

/-- **`R_16`.** -/
theorem copy_lane {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} (hb : IsRegion b sysCopySrc)
    {save units dst src len1 mode aux op cfg r0 recBase fin ret : BitVec 64}
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rSysCopy) save units
      [dst, src, len1, mode, aux, op, cfg, r0, recBase, fin] ret) :
    CopyLane b mem sponge K save units dst src len1 mode aux op cfg r0 recBase fin ret := by
  refine RunsTo.lane (Q := CopyLane b mem sponge K save units dst src len1 mode aux op cfg r0 recBase fin) hb h ?_
  intro _ V es h0 h1 hc
  have key := copy_wp (b := b) (mem := mem) (sponge := sponge) (K := K) (V := V) (es := es)
  rw [h0, h1, show V 2 = dst from hc 0 (by decide), show V 3 = src from hc 1 (by decide),
    show V 4 = len1 from hc 2 (by decide), show V 5 = mode from hc 3 (by decide), show V 6 = aux from hc 4 (by decide),
    show V 7 = op from hc 5 (by decide), show V 8 = cfg from hc 6 (by decide), show V 9 = r0 from hc 7 (by decide),
    show V 10 = recBase from hc 8 (by decide), show V 11 = fin from hc 9 (by decide)] at key
  exact key

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms PanZk.Zkvm.SbpfChipletSound.copy_lane
