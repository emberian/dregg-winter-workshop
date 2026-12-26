-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.RulesAccount

/-! # The region of a write meets its contract -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

set_option maxHeartbeats 1000000 in
theorem write_paid (hs : IsComp H Q sponge) (budget : Option Nat) :
    PaysRow H Q sponge budget writeSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold writeProg
  (try dsimp only)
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
  bstep p6 h15'
  bstep rs h15''
  bstep there h16
  refine SemBWP.step (muxD_bwp (by wlt) (by dlt) (by dlt)) ?_
  intro m _ _ _ ⟨_, hm, h17⟩
  have ⟨_, _, _, _⟩ := hm
  bstep gone h18
  refine SemBWP.step (solM_bwp (b := !(V s.2.id).getLsbD 0) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h1 h2 h3
    (by rw [h18, h16, maskOf_not_eq])) ?_
  intro _ _ _ _ ⟨_, h19⟩
  refine SemBWP.step (leaveM_bwp (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 h1 h2 h3) ?_
  intro mint _ _ _ ⟨_, _, h20, h21⟩
  (try dsimp only)
  bstep dl h40
  refine SemBWP.step (smallM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h41⟩
  bstep fn h42
  refine SemBWP.step (smallM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, h43⟩
  refine SemBWP.step (tokenM_bwp (by dlt) (by wlt) (by wlt) h0 h3) ?_
  intro held _ _ _ ⟨_, _, h45⟩
  (try dsimp only)
  bstep out h46
  refine SemBWP.step (tokenM_bwp (by dlt) (by wlt) (by wlt) h0 h3) ?_
  intro held' _ _ _ ⟨_, _, h48⟩
  (try dsimp only)
  refine SemBWP.step (flowM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0) ?_
  intro f₁ _ _ _ ⟨_, ⟨_, _⟩, h49⟩
  (try dsimp only)
  refine SemBWP.step (flowM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0) ?_
  intro f₂ _ _ _ ⟨_, ⟨_, _⟩, h50⟩
  (try dsimp only)
  bfrag chainM_bwp hs _ (by dlt) (by dall) with r₀ h51
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with old h52
  bfrag chainM_bwp hs _ (by dlt) (by dall) with new h53
  bfrag putM_bwp hs (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with acc h54
  bfrag chainM_bwp hs _ (by dlt) (by dall) with w h55
  bstep six h56
  bfrag chainM_bwp hs _ (by dlt) (by dall) with ev h57
  bfrag hashD_bwp hs (by dlt) (by dlt) with nm h58
  bfrag chainM_bwp hs _ (by dlt) (by dall) with e h59
  refine SemBWP.step (mintedM_bwp hs (by wlt) (by wlt) (by wlt) (by wlt) (by dlt) (by dlt) h21 h0) ?_
  intro _ _ _ _ ⟨_, h60⟩
  (try dsimp only)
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
  rw [h59.1] at h60
  rw [h40] at h41 h42
  rw [h42] at h43
  rw [h46, h0, h45] at h49
  rw [h48] at h50
  have kind : (V s.2.id).getLsbD 0 = true → (m.v V).a = 1#64 ∨ (m.v V).a = 2#64 ∨ (m.v V).a = 3#64 := fun t =>
    h19.resolve_left (by rw [t]; decide)
  refine next.next' (.write (cw.cx V) (k.v V) (x.v V) (m.v V) (x'.v V) (m'.v V) (acc.v V) ((V s.2.id).getLsbD 0) (V fn.id)
    (V f₁.1.id) (V f₁.2.id) (V f₂.1.id) (V f₂.2.id) h4 kind (fun t => by rw [h17, t]; rfl) h20 ⟨h41, h42, by rw [h42]; exact h43⟩ h49 h50
    h51.2 h53.2 h54 h55.2 h59.2 h58.2 (fun t => h60 (by simp [t])) h57.2) ?_ ?_ ⟨trivial, trivial, trivial⟩
  · simp only [CW.cx, h1, h58.1, h57.1]; rfl
  · simp only [CW.ac, Ac.after, w64_zero]; rfl

theorem write_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) writeSrc := write_paid hs none

#assert_std_axioms write_region

end PanZk.Zkvm.SolanaSquared.Book
