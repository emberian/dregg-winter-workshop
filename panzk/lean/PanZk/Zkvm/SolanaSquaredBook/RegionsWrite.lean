-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Rules

/-! # The region of a write meets its contract -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

/-- Two amounts differ by less than an amount can, and their words by the difference. -/
theorem sub_amounts {x y : Word} (hx : x.toNat < lim) (hy : y.toNat < lim) : (x - y).toInt = (x.toNat : Int) - y.toNat := by
  have := lt_lim hx; have := lt_lim hy
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub]
  split <;> omega

theorem kind_of {x : Word} (h : (decide (x = 1#64) || decide (x = 2#64) || decide (x = 3#64) || !true) = true) :
    x = 1#64 ∨ x = 2#64 ∨ x = 3#64 := by
  simpa [or_assoc] using h

theorem left_of {x c d : Word} (h : ((decide (x = 1#64) && decide (c = 0#64) && decide (d = 0#64)) ||
      ((decide (x = 2#64) || decide (x = 3#64)) && decide (c ≠ 0#64))) = true) :
    (x = 1#64 ∧ c = 0#64 ∧ d = 0#64) ∨ ((x = 2#64 ∨ x = 3#64) ∧ c ≠ 0#64) := by
  simpa [and_assoc] using h

set_option maxHeartbeats 1000000 in
theorem write_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) writeSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold writeProg
  dsimp only
  bstep p hp
  bstep zero h0
  bstep one h1
  bstep two h2
  bstep three h3
  bstep u h4
  bfrag readD_bwp (by wlt) with k h5
  bstep p1 h6
  bfrag readD_bwp (by wlt) with x h7
  bstep p2 h8
  bfrag readD_bwp (by wlt) with m₀ h9
  bstep p3 h10
  bfrag readD_bwp (by wlt) with x' h11
  bstep p4 h12
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro m' _ _ _ ⟨_, hm', h13⟩
  have ⟨_, _, _, _⟩ := hm'
  bstep p5 h14
  bstep s h15
  bstep there h16
  refine SemBWP.step (muxD_bwp (by wlt) (by dlt) (by dlt)) ?_
  intro m _ _ _ ⟨_, hm, h17⟩
  have ⟨_, _, _, _⟩ := hm
  bstep t1 h18
  bstep t2 h19
  bstep t3 h20
  bstep gone h21
  bstep k1 h22
  bstep k2 h23
  bstep k3 h24
  bstep u h25
  bstep u1 h26
  bstep u2 h27
  bstep u3 h28
  bstep c0 h29
  bstep d0 h30
  bstep pl1 h31
  bstep plain h32
  bstep tk1 h33
  bstep cn h34
  bstep tok h35
  bstep ok h36
  bstep u h37
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h38⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h39⟩
  bstep dl h40
  refine SemBWP.step (smallM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h41⟩
  bstep fn h42
  refine SemBWP.step (smallM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h43⟩
  bstep neg h44
  bstep held h45
  bstep out h46
  bstep neg' h47
  bstep held' h48
  refine SemBWP.step (flowM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0) ?_
  intro f₁ _ _ _ ⟨_, ⟨_, _⟩, h49⟩
  (try dsimp only)
  refine SemBWP.step (flowM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0) ?_
  intro f₂ _ _ _ ⟨_, ⟨_, _⟩, h50⟩
  (try dsimp only)
  bfrag chainM_bwp hs _ (by dlt) (by dall) with r₀ h51
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with old h52
  bfrag chainM_bwp hs _ (by dlt) (by dall) with new h53
  bfrag putM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with acc h54
  bfrag chainM_bwp hs _ (by dlt) (by dall) with w h55
  bstep six h56
  bfrag chainM_bwp hs _ (by dlt) (by dall) with ev h57
  bfrag hashD_bwp hs (by dlt) (by dlt) with nm h58
  bfrag chainM_bwp hs _ (by dlt) (by dall) with ca h59
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro cl _ _ _ ⟨_, _, h60⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with claims h61
  bstep q h62
  bjump next_ next
  have h41 := h41 rfl
  have h43 := h43 rfl
  rw [h1] at h4
  simp only [List.map_cons, List.map_nil, dw0 h0, dwv, h0, h2, h56] at h51 h53 h55 h57 h59
  rw [dw0 h0] at h17 h52
  rw [h16, maskOf_getLsbD_zero] at h17 h52
  rw [h51.1] at h52
  rw [h52, h53.1] at h54 h55
  rw [h55.1] at h57
  rw [h28, h3, maskOf_getLsbD_zero] at h60 h61 h48
  rw [h59.1] at h60
  rw [h40] at h41 h42
  rw [h42] at h43
  have kind : (V s.2.id).getLsbD 0 = true → (m.v V).a = 1#64 ∨ (m.v V).a = 2#64 ∨ (m.v V).a = 3#64 := by
    intro t
    rw [h24, h23, h22, h21, h20, h19, h18, h16, h1, h2, h3, t, maskOf_not_eq, maskOf_or_maskOf, maskOf_or_maskOf, maskOf_or_maskOf,
      maskOf_getLsbD_zero] at h25
    exact kind_of h25
  have ok_ : WriteOk (m'.v V) := by
    refine ⟨h38 rfl, h39 rfl, ?_⟩
    rw [h36, h35, h34, h33, h32, h31, h30, h29, h28, h27, h26, h0, h1, h2, h3, SemBookWP.maskOf_or_maskOf, SemVmRefine.maskOf_and,
      SemVmRefine.maskOf_and, SemVmRefine.maskOf_and, maskOf_or_maskOf, maskOf_getLsbD_zero] at h37
    exact left_of h37
  have out_ : V out.id = 0#64 - tokenOf (m.v V) := by
    rw [h46, h0, h45, h44, h0, h20, h3, maskOf_getLsbD_zero]
    by_cases w : V m.a.id = 3#64 <;> simp [tokenOf, DW.v, w]
  have in_ : V held'.id = tokenOf (m'.v V) := by
    rw [h48, h47, h0]; by_cases w : V m'.a.id = 3#64 <;> simp [tokenOf, DW.v, w]
  rw [out_] at h49
  rw [in_] at h50
  refine next.next' (.write (cw.cx V) (k.v V) (x.v V) (m.v V) (x'.v V) (m'.v V) (acc.v V) ((V s.2.id).getLsbD 0) (V fn.id)
    (V f₁.1.id) (V f₁.2.id) (V f₂.1.id) (V f₂.2.id) h4 kind (fun t => by rw [h17, t]; rfl) ok_ ⟨h41, h42, by rw [h42]; exact h43⟩ h49 h50
    h51.2 h53.2 h54 h55.2 h59.2 h58.2 h57.2) ?_ ?_ ⟨?_, trivial, trivial⟩
  · simp only [CW.cx, h1, h58.1, h57.1]; rfl
  · simp only [CW.ac, Ac.after, h61, w64_zero]
    by_cases w : V m'.a.id = 3#64
    · simp only [w, decide_true, ite_true, (h60 (by simp [w])).1, show (m'.v V).a = 3#64 from w]; rfl
    · simp only [w, decide_false, Bool.false_eq_true, ite_false, show ¬ (m'.v V).a = 3#64 from w]; rfl
  · by_cases w : V m'.a.id = 3#64
    · rw [ite_eq_left (show (m'.v V).a = 3#64 from w)]; exact ⟨(h60 (by simp [w])).2, trivial⟩
    · rw [ite_eq_right (show ¬ (m'.v V).a = 3#64 from w)]; trivial

#assert_std_axioms sub_amounts write_region

end PanZk.Zkvm.SolanaSquared.Book
