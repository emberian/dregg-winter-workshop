-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.WitnessedCall.Quorum
import PanZk.Zkvm.SemBookFactsCache

namespace PanZk.WitnessedCall.Quorum
open PanZk.Zkvm.SemBookWP

book_facts quorumFacts := Quorum.book

theorem quorumBook_anchors_ok : checkBookAnchors Quorum.book 0 = true := by
  rw [PanZk.Zkvm.SemBookFacts.checkBookAnchors_eq_facts, quorumFacts_eq]
  decide +kernel

#assert_std_axioms quorumFacts_eq quorumBook_anchors_ok
end PanZk.WitnessedCall.Quorum
