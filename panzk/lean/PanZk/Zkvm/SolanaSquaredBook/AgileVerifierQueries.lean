-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgramMeaning

/-!
# Recording both wallet openings

An opening of the direct wallet under the same commitment cannot substitute
a different balance or guard unless the book asked both distinct blocks. A singleton
query cannot justify that substitution.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.ZkLean
open PanZk.ZkLean.AgileVerifier (chainCom chainView ClashAt RecordedAt QueriedClash)
set_option autoImplicit false

theorem different_wallet_port_requires_both_queries (H : Comp) (Q : Asked) (s t : Nat → Nat) (port : Nat) :
    let I := bookInterp H Q
    AgileVerifier.root I.H I.alu I.sg I.ex chainCom t = AgileVerifier.root I.H I.alu I.sg I.ex chainCom s →
    AgileVerifier.look I.H I.alu I.sg I.ex chainView t port ≠ AgileVerifier.look I.H I.alu I.sg I.ex chainView s port →
    ClashAt I.H I.alu I.sg I.ex chainCom s t ∧
    RecordedAt I (queriedWords Q) s chainCom ∧ QueriedClash I (queriedWords Q) ∧ Clash H Q := by
  intro I opened changed
  have hit : ClashAt I.H I.alu I.sg I.ex chainCom s t :=
    (AgileVerifier.either_iff.1 (AgileVerifier.Proofs.binding_a_b I.H I.alu I.sg I.ex s t opened)).resolve_left
      (fun agrees => changed (agrees.2 port))
  have recorded := AgileVerifier.recorded_of_clash I (book_query_cover H Q) (ClashAt.clash hit)
  exact ⟨hit, recorded, recorded.queried, book_queried_clash recorded.queried⟩

#tooth missing_query_blocks_balance_change :
    ∀ (H : Comp) (a b : Dg) (s t : Nat → Nat),
    let Q : Asked := fun x y => x = a ∧ y = b
    let I := bookInterp H Q
    t 0 ≠ s 0 ∨ t 1 ≠ s 1 →
    AgileVerifier.root I.H I.alu I.sg I.ex chainCom t ≠ AgileVerifier.root I.H I.alu I.sg I.ex chainCom s := by
  intro H a b s t Q I changed same
  have bad : Clash H Q := by
    rcases changed with left | right
    · exact (different_wallet_port_requires_both_queries H Q s t 0 same left).2.2.2
    · exact (different_wallet_port_requires_both_queries H Q s t 1 same right).2.2.2
  obtain ⟨x, y, u, v, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ne, _⟩ := bad
  exact ne rfl

#assert_std_axioms different_wallet_port_requires_both_queries missing_query_blocks_balance_change
end PanZk.Zkvm.SolanaSquared.Book
