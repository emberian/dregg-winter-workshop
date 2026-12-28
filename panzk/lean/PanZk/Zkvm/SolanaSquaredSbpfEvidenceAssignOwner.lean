-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAssign
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceEntry

/-! The recipient of an assignment has a deployed program account in
the state whose root entry checked. The image is the one returned by
the program lookup on the exact owner bytes of the posted message. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.Assignment

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
  {s : L2State} {p next : Word} {claim : Dg}

/-- The bounded calls used in the message induction. -/
theorem Witness.owner_named (w : Witness H Q mem sponge (Called mem sponge 34) p claim next)
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (opened : Deployment H Q mem (rootOf H s))
    (nb : ¬ Book.Broken H Q) (good : Good s) (within : StateIn H Q s) (asked : RootIn H Q s) :
    DeployedPrograms.Named s.accounts (wide w.owner) (wide deployedKey)
      (wide (laterName mem w.image)) := by
  obtain ⟨t, root, low, high, found⟩ := opened
  exact InAccounts.named nb good within asked low high root (w.called_deployed hs hp found)

/-- The same conclusion for the witness extracted directly by `assign_provides`. -/
theorem Witness.owner_named_book (w : Witness H Q mem sponge (Child mem sponge [34#64]) p claim next)
    (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (opened : Deployment H Q mem (rootOf H s))
    (nb : ¬ Book.Broken H Q) (good : Good s) (within : StateIn H Q s) (asked : RootIn H Q s) :
    DeployedPrograms.Named s.accounts (wide w.owner) (wide deployedKey)
      (wide (laterName mem w.image)) := by
  obtain ⟨t, root, low, high, found⟩ := opened
  exact InAccounts.named nb good within asked low high root (w.owner_record hs hp found)

#assert_std_axioms Witness.owner_named Witness.owner_named_book

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.Assignment
