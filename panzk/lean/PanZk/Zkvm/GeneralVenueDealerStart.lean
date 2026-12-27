-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.GeneralVenueDealerSound

namespace PanZk.Zkvm.GeneralVenueBook.Dealer
open SemVmState SemVmRefine SemBookWP SolanaSquared.Book

set_option autoImplicit false

/-- The entry guard supplies the height bound. Before the first cell
both accumulators are empty, independently of the matrix commitment. -/
theorem initial_range {H : Comp} {Q : Asked} {sponge : SpongeRel} {mem : Heap}
    (hs : IsComp H Q sponge) {r : SRec} (run : BookSem book mem sponge r)
    (entry : r.region = 0#64) (ok : r.status = 0#64) (matrix : Dg) :
    InRange mem (initial matrix) ∧ (initial matrix).row.toNat < (state mem).a.toNat := by
  obtain ⟨_, _, _, _, positive, bound, _⟩ := sound hs run entry ok
  exact ⟨⟨bound, by change 0 ≤ 512; decide, Nat.zero_le _, Nat.zero_le _⟩, positive⟩

#assert_std_axioms initial_range
end PanZk.Zkvm.GeneralVenueBook.Dealer
