-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Rules

/-! # The region of a registration meets its contract -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

theorem register_paid (budget : Option Nat) :
    PaysRow H Q sponge budget registerSrc := by
  refine item_region _ _ (by decide) fun mem V es => ?_
  unfold registerProg
  dsimp only
  bstep p hp
  bstep zero h0
  bstep one h1
  bstep u h2
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro vk _ _ _ ⟨_, hv, h3⟩
  have ⟨_, _, _, _⟩ := hv
  bstep p1 h4
  bstep s h5
  bstep ok h6
  bstep u h7
  bfrag putM_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with reg h8
  bstep acts h9
  bstep q h10
  bjump next_ next
  rw [h0] at h2
  rw [dw0 h0] at h8
  refine next.next' (.register (cw.cx V) (vk.v V) (reg.v V) h2 (ne_of_mask h6 h7) h8) ?_ ?_ ⟨trivial, trivial, trivial⟩
  · simp only [CW.cx]
  · simp only [CW.ac, h9, h1]; rfl

theorem register_region : RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) registerSrc := register_paid none

#assert_std_axioms register_region

end PanZk.Zkvm.SolanaSquared.Book
