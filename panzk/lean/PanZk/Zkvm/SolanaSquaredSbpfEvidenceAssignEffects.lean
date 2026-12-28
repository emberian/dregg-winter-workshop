-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAssignClaim
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputEffects
import PanZk.Zkvm.SolanaSquaredSbpfClosing

/-! Projection of the System assignment to the same ordered evidence
receiver as program invocations. Only the receiver's ordered backend
judgment for this particular statement remains to be supplied. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}
  {salt payer owner tx claim : Dg} {lam slot : Word}

/-- Lift the checked effects of either kind of posted message into the
ordered batch, preserving the actual backend evidence. -/
theorem Effects.held {E : Type} {be : Backend E} {inst : Dg} {ev : E} {l : List EvItem}
    (c : Effects H Q tx slot claim l)
    (ordered : be.ordered (stOf tx slot feeW l) ev = true) :
    Closing.EvidenceHeld H Q be inst claim :=
  ⟨tx, slot, feeW, l, .ordered ev, c.ok be ev ordered, c.hashed E inst (.ordered ev), c.eq.symm⟩

namespace Assignment

theorem Effects.checked (e : Effects H Q sponge salt payer owner lam slot tx claim) :
    SbpfEvidence.Effects H Q tx slot claim (items payer owner lam) := by
  let w := EvItem.write payer (some (wallet (lam + feeW))) (given owner lam)
  obtain ⟨qtx, qpost, qtag, qpair, qend, _⟩ := e.blocks
  refine SbpfEvidence.Effects.of_writes (writes := [w])
    ⟨qtx, qpost, trivial⟩ ⟨qtag, qpair, trivial⟩ rfl qend e.digest ?_ ?_
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    obtain ⟨pair, _, after, before⟩ := e.items_in w (by simp [items, w])
    refine ⟨⟨pair, after, fun a ha => (before a ha).2⟩, ?_⟩
    have bound := e.bounded
    have paid := e.fee
    simp only [w, EvItem.good, given, wallet, Option.map_some, Option.getD_some,
      goodSol, Bool.and_eq_true, decide_eq_true_eq, nar_wide]
    exact ⟨⟨by unfold lim; omega, trivial⟩, by unfold lim; omega, trivial⟩
  · change [payer].Nodup
    simp

theorem Effects.discharge {E : Type} {be : Backend E} {inst : Dg} {ev : E}
    (e : Effects H Q sponge salt payer owner lam slot tx claim)
    (ordered : be.ordered (stOf tx slot feeW (items payer owner lam)) ev = true) :
    Closing.EvidenceHeld H Q be inst claim :=
  e.checked.held ordered

end Assignment

#assert_std_axioms Effects.held Assignment.Effects.checked Assignment.Effects.discharge

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
