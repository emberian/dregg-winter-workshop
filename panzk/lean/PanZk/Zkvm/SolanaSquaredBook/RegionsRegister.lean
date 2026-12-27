-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.RulesAccount

/-! # The region of a registration meets its contract -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

-- As in `upgrade_paid`.
attribute [local irreducible] registerProg in
set_option maxHeartbeats 1000000 in
theorem register_paid (hs : IsComp H Q sponge) (budget : Option Nat) :
    PaysRow H Q sponge budget registerSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold registerProg
  dsimp only
  bstep p hp
  bstep zero h0
  bstep one h1
  bstep u h2
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro x _ _ _ ⟨_, hx, h3⟩
  have ⟨_, _, _, _⟩ := hx
  bstep p1 h4
  bstep s h5
  bstep mint h6
  bstep how1 h6'
  bstep above h7'
  bstep kind h8'
  refine SemBWP.step (tokenKindM_guard (by wlt) (by wlt)) ?_
  intro _ _ _ _ ⟨_, kinds⟩
  bstep two h7
  refine SemBWP.step (chainM_bwp hs _ (by dlt) (by dall)) ?_
  intro m _ _ _ ⟨_, hm, h8⟩
  have ⟨_, _, _, _⟩ := hm
  have h8 := h8 rfl
  refine SemBWP.step (bridgeM_bwp hs (by dlt) (by wlt) (by wlt) h0) ?_
  intro ⟨e, a⟩ _ _ _ ⟨_, ⟨_, _⟩, b1, b2, b3⟩
  dsimp only at *
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with key₀ h9'
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with y₀ h10'
  bstep first₀ h11'
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with key h9
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with y h10
  bstep first h11
  bstep ok h12
  bstep u h13
  bfrag enterM_bwp hs (by wlt) (by dlt) (by dlt) (by dlt) with reg h14
  bstep acts h15
  bstep q h16
  bjump next_ next
  rw [h0] at h2
  have some_ := ne_of_mask h12 h13
  simp only [List.map_cons, List.map_nil, dw0 h0, dwv, h0, h1, h7] at h8 h9 h10 h9' h10'
  rw [h6, maskOf_getLsbD_zero] at h9 h10 h11
  rw [h7', maskOf_getLsbD_zero] at h9' h10' h11' kinds
  have em : m.v V = mintOf H (x.v V) := h8.1
  by_cases b : (V s.2.id).getLsbD 0 = true
  · rw [b, ite_eq_left rfl] at h9 h10 h11
    rw [h11, show V m.a.id = (m.v V).a from rfl, em] at some_
    rw [h9, h10, show V m.a.id = (m.v V).a from rfl, em] at h14
    refine next.next' (.mint (cw.cx V) (x.v V) (reg.v V) h2 some_ h8.2 h14) ?_ ?_ ⟨trivial, trivial, trivial⟩
    · simp only [CW.cx]
    · simp only [CW.ac, h15, h1]; rfl
  · have b : (V s.2.id).getLsbD 0 = false := by simpa using b
    rw [b, ite_eq_right (by decide)] at h9 h10 h11
    by_cases b' : (V how1.id).getLsbD 0 = true
    · rw [b', ite_eq_left rfl] at h9' h10' h11'
      obtain ⟨token, low⟩ := kinds b'
      rw [h9, h10, h9', h10', b1, b2] at h14
      refine next.next' (.bridge (cw.cx V) (x.v V) (reg.v V) (V kind.id) h2 token low b3 h14) ?_ ?_ ⟨trivial, trivial, trivial⟩
      · simp only [CW.cx]
      · simp only [CW.ac, h15, h1]; rfl
    · have b' : (V how1.id).getLsbD 0 = false := by simpa using b'
      rw [b', ite_eq_right (by decide)] at h9' h10' h11'
      rw [h11, h11'] at some_
      rw [h9, h10, h9', h10'] at h14
      refine next.next' (.register (cw.cx V) (x.v V) (reg.v V) h2 some_ h14) ?_ ?_ ⟨trivial, trivial, trivial⟩
      · simp only [CW.cx]
      · simp only [CW.ac, h15, h1]; rfl

attribute [local irreducible] registerProg in
theorem register_region (hs : IsComp H Q sponge) : RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) registerSrc := register_paid hs none

#assert_std_axioms register_region

end PanZk.Zkvm.SolanaSquared.Book
