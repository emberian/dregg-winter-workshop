-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfCallRegions
import PanZk.Zkvm.SbpfChipletSound.SysDispatch

/-!
# `PanZk.Zkvm.SbpfChipletSound.CallCommon`: rules the recorded-call regions share

A branch whose arms both end the lane, the bytes of a record (`packedW`) and the word of memory a lane
compares with them (`heldW`).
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

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt}

/-- A branch on a word that both arms return. -/
theorem bwp_branch {c : W .mask} {t f : SemM (W .u64)} {b : Bool} {T F : BitVec 64 → Prop} (hc : c.id < n)
    (hv : V c.id = maskOf b)
    (ht : ∀ g' n0 es0, n < n0 → SemBWP mem sponge CallOk V g' b n0 es0 t (fun w n' _ => w.id < n' ∧ (b = true → T (V w.id))))
    (hf : ∀ g' n0 es0, n < n0 → SemBWP mem sponge CallOk V g' (!b) n0 es0 f (fun w n' _ => w.id < n' ∧ (b = false → F (V w.id)))) :
    SemBWP mem sponge CallOk V g true n es (ifW c t f) (fun w _ _ => (b = true → T (V w.id)) ∧ (b = false → F (V w.id))) := by
  refine bwp_ifW (gVal := true) (b := b) (P := fun w n' _ => w.id < n' ∧ (b = true → T (V w.id)))
    (Q := fun w n' _ => w.id < n' ∧ (b = false → F (V w.id))) hc hv (by simpa only [Bool.true_and] using ht)
    (by simpa only [Bool.true_and] using hf) ?_
  intro tv fv m1 _ m2 _ r1 r2 ⟨s1, hT⟩ ⟨s2, hF⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
  intro w m3 _ _ ⟨_, _, _, vw⟩
  rw [hv, maskOf_getLsbD_zero] at vw
  rw [vw]
  cases b
  · exact ⟨fun h => absurd h (by decide), hF⟩
  · exact ⟨hT, fun h => absurd h (by decide)⟩

/-- Half `k >>> 3` of the cells from `base`. -/
theorem bwp_halfW {base o : W .u64} (hr : base.id < n) (ho : o.id < n) :
    SemBWP mem sponge CallOk V g true n es (halfW base o) (fun w n' _ =>
      n < n' ∧ w.id < n' ∧ V w.id = cellWord mem (V base.id) (V o.id)) := by
  unfold halfW
  refine (SemBWP.of_semWP (wp_shrW ho)).step ?_
  intro i n1 _ _ ⟨a1, c1, _, v1⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) c1)).step ?_
  intro p n2 _ _ ⟨a2, c2, _, v2⟩
  refine (bwp_consReadW (p := p.toConsPtr) (show p.id < n2 from c2)).step ?_
  intro ⟨w0, w1⟩ n3 _ _ ⟨a3, c3, c3', v3, _⟩
  obtain ⟨v3, v3'⟩ := v3 rfl
  have hp : V p.toConsPtr.id = V base.id + V o.id >>> 4 := v2.trans (by rw [v1]; rfl)
  rw [hp] at v3 v3'
  dsimp only at c3 c3' v3 v3' ⊢
  refine (SemBWP.of_semWP (wp_flagW (by decide) (by omega))).step ?_
  intro f n4 _ _ ⟨a4, c4, _, v4⟩
  refine (SemBWP.of_semWP (wp_muxW c4 (by omega) (by omega))).weaken ?_
  intro w n5 _ _ ⟨a5, c5, _, v5⟩
  refine ⟨by omega, c5, ?_⟩
  rw [v5, v4, maskOf_getLsbD_zero, v3, v3']
  rfl

theorem bwp_packedW {cell done klast : W .u64} (h1 : cell.id < n) (h2 : done.id < n) (h3 : klast.id < n) :
    SemBWP mem sponge CallOk V g true n es (packedW cell done klast) (fun w n' _ => n < n' ∧ w.id < n' ∧
      V w.id = splice (cellWord mem (V cell.id) (V done.id)) (cellWord mem (V cell.id) (V klast.id)) (V done.id)) := by
  unfold packedW
  refine (bwp_halfW h1 h2).step ?_
  intro w0 n1 _ _ ⟨a1, b1, v1⟩
  refine (bwp_halfW (o := klast) (by omega) (by omega)).step ?_
  intro w1 n2 _ _ ⟨a2, b2, v2⟩
  refine (SemBWP.of_semWP (wp_fromW (x := done) (by omega))).step ?_
  intro hi n3 _ _ ⟨a3, b3, _, v3⟩
  refine (SemBWP.of_semWP (wp_xorW (a := w0) (by omega) (by omega))).step ?_
  intro d0 n4 _ _ ⟨a4, b4, _, v4⟩
  refine (SemBWP.of_semWP (wp_andW (a := hi) (by omega) (by omega))).step ?_
  intro d1 n5 _ _ ⟨a5, b5, _, v5⟩
  refine (SemBWP.of_semWP (wp_xorW (a := w1) (by omega) (by omega))).weaken ?_
  intro z n6 _ _ ⟨a6, b6, _, v6⟩
  exact ⟨by omega, b6, by rw [v6, v5, v4, v3, v2, v1]; rfl⟩

theorem bwp_heldW {ram odd : W .mask} {recBase own addr cell : W .u64} {r d : Bool}
    (h1 : ram.id < n) (h3 : recBase.id < n) (h4 : own.id < n) (h5 : addr.id < n) (h6 : cell.id < n)
    (h7 : odd.id < n) (v1 : V ram.id = maskOf r) (v3 : V odd.id = maskOf d) :
    SemBWP mem sponge CallOk V g true n es (heldW ram recBase own addr cell odd) (fun p n' _ =>
      n < n' ∧ p.1.id < n' ∧ p.2.1.id < n' ∧ p.2.2.1.id < n' ∧ p.2.2.2.1.id < n' ∧ (∀ x ∈ p.2.2.2.2, x.id < n') ∧
      ∃ t : Bool, V p.2.2.1.id = maskOf t ∧
      (r = true → V p.2.2.2.1.id = 0#64 → (∀ x ∈ p.2.2.2.2, V x.id = 0#64) → ∃ key : BitVec 64,
        Access mem (V recBase.id) (V own.id) key (V p.1.id) (V p.2.1.id) ∧ key >>> 1 = V addr.id >>> 1 ∧
          t = key.getLsbD 0) ∧
      (r = false → V p.1.id = if d then (mem (V cell.id)).2 else (mem (V cell.id)).1)) := by
  unfold heldW
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro c n1 e1 _ ⟨a1, b1, _, w1⟩
  refine (bwp_consReadW (p := c.toConsPtr) b1).step ?_
  intro ⟨f, s⟩ n2 e2 _ ⟨a2, b2, c2, w2, _⟩
  obtain ⟨j1, j2⟩ := w2 rfl
  dsimp only at b2 c2 j1 j2 ⊢
  refine bwp_withGuard_bind (by omega) ?_
  intro g1 n3 e3 a3 _
  rw [v1, maskOf_getLsbD_zero]
  refine (SemBWP.of_semWP (wp_addKW (a := own) (by omega))).step ?_
  intro o1 n4 e4 _ ⟨a4, b4, _, w4⟩
  refine (bwp_consReadW (p := o1.toConsPtr) b4).weaken ?_
  intro ⟨prev, u⟩ n5 e5 _ ⟨a5, b5, c5, w5, _⟩
  dsimp only at b5 c5 w5 ⊢
  refine (SemBWP.of_semWP (wp_shlW b5)).step ?_
  intro ps n6 e6 _ ⟨a6, b6, _, w6⟩
  refine (SemBWP.of_semWP (wp_addW (a := recBase) (b := ps) (by omega) b6)).step ?_
  intro p n7 e7 _ ⟨a7, b7, _, w7⟩
  refine bwp_withGuard_bind (by omega) ?_
  intro g2 n8 e8 a8 _
  rw [v1, maskOf_getLsbD_zero]
  refine (bwp_consReadW (p := p.toConsPtr) (show p.id < n8 by omega)).weaken ?_
  intro ⟨pAddr, old⟩ n9 e9 _ ⟨a9, b9, c9, w9, _⟩
  dsimp only at b9 c9 w9 ⊢
  refine bwp_withGuard_bind (by omega) ?_
  intro g3 n10 e10 a10 _
  rw [v1, maskOf_getLsbD_zero]
  refine (SemBWP.of_semWP (wp_addKW (a := p) (by omega))).step ?_
  intro p1 n11 e11 _ ⟨a11, b11, _, w11⟩
  refine (bwp_consReadW (p := p1.toConsPtr) b11).weaken ?_
  intro ⟨u', pNext⟩ n12 e12 _ ⟨a12, b12, c12, w12, _⟩
  dsimp only at b12 c12 w12 ⊢
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro ro n13 e13 _ ⟨a13, b13, _, w13⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro val n14 e14 _ ⟨a14, b14, _, w14⟩
  refine (SemBWP.of_semWP (wp_linkW (recBase := recBase) (own := own) (addr := addr) (addr1 := f) (at_ := p)
    (pAddr := pAddr) (pNext := pNext) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))).step ?_
  intro ⟨bad0, bad⟩ n15 e15 _ ⟨a15, _, b15, c15, w15⟩
  dsimp only at b15 c15 w15 ⊢
  refine (SemBWP.of_semWP (wp_flagW (k := 0) (by decide) (by omega))).step ?_
  intro tg n16 e16 _ ⟨a16, b16, _, w16⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro tag n17 e17 _ ⟨a17, b17, _, w17⟩
  rw [v1, maskOf_getLsbD_zero] at w1 w14
  rw [v3, maskOf_getLsbD_zero] at w13
  rw [w16, v1, andM] at w17
  refine SemBWP.pure fun _ _ _ => ⟨by omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, fun x hx => Nat.lt_trans (c15 x hx) (by omega), _, w17, ?_, ?_⟩
  · intro hr hz0 hz
    dsimp only at hz0 hz ⊢
    subst hr
    obtain ⟨k1, k2, k3, k4, k5⟩ := w15 hz0 hz
    obtain ⟨j3, _⟩ := w5 rfl
    obtain ⟨j5, j6⟩ := w9 rfl
    obtain ⟨_, j8⟩ := w12 rfl
    simp only [↓reduceIte] at w1 w14
    have jc : V c.toConsPtr.id = V own.id := w1
    rw [jc] at j1 j2
    refine ⟨V f.id, ?_, k1, Bool.and_true _⟩
    rw [w14]
    refine access_of_link (p := V p.id) (Prod.ext j1.symm j2.symm) ?_ (Prod.ext (j5.symm.trans k2) j6.symm) ?_ k4 k5
    · rw [w7, w6, j3, show V o1.toConsPtr.id = V own.id + 1#64 from w4]; rfl
    · rw [show V p.id + 1#64 = V p1.toConsPtr.id from w11.symm]; exact j8.symm.trans k3
  · intro hr
    subst hr
    simp only [Bool.false_eq_true, ↓reduceIte] at w1 w14
    have jc : V c.toConsPtr.id = V cell.id := w1
    rw [jc] at j1 j2
    dsimp only
    rw [w14, w13, j1, j2]

end

/-- The carried words of a lane, by position. -/
theorem carry_at {V : Nat → BitVec 64} {cs : List (BitVec 64)} (h : ∀ i < 10, V (2 + i) = cs.getD i 0#64) :
    V 2 = cs.getD 0 0#64 ∧ V 3 = cs.getD 1 0#64 ∧ V 4 = cs.getD 2 0#64 ∧ V 5 = cs.getD 3 0#64 ∧ V 6 = cs.getD 4 0#64 ∧
      V 7 = cs.getD 5 0#64 ∧ V 8 = cs.getD 6 0#64 ∧ V 9 = cs.getD 7 0#64 ∧ V 10 = cs.getD 8 0#64 ∧ V 11 = cs.getD 9 0#64 :=
  ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide),
    h 7 (by decide), h 8 (by decide), h 9 (by decide)⟩


end PanZk.Zkvm.SbpfChipletSound
