-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBook.Program
import PanZk.Zkvm.SemBookFactsCache

/-! # The agent book's region facts and its anchor gate

`agentFacts`: the facts of `agentBook`'s regions, each checked by the kernel over its own region (`book_facts`).
`agentBook_anchors_ok` decides the anchor gate over them and compiles no region. -/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.Book

open PanZk.Zkvm.SemBookWP

set_option autoImplicit false

book_facts agentFacts := agentBook

theorem agentBook_anchors_ok : checkBookAnchors agentBook 0 = true := by
  rw [PanZk.Zkvm.SemBookFacts.checkBookAnchors_eq_facts, agentFacts_eq]
  decide +kernel

/-- The digest that names the state book in a statement. -/
def agentBookDigest : List UInt8 :=
  Dsig.Emit.turboShake256List agentStateBook.data.toList SemVmBookDigest.bookDomain SemVmBookDigest.digestBytes

#assert_std_axioms agentFacts_eq agentBook_anchors_ok

end PanZk.Zkvm.SolanaSquared.Sovereign.Book
