-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Program
import PanZk.Zkvm.SemBookFactsCache

/-! # The custody book's region facts and its anchor gate

`custodyFacts`: the facts of the custody book's regions, each checked by the kernel over its own region (`book_facts`).
`custodyBook_anchors_ok` decides the anchor gate over them and compiles no region. `custodyStateBook` is the book's bytes. -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemBookWP

book_facts custodyFacts := custodyBook

/-- **The custody book passes the anchor gate at region `0`.** -/
theorem custodyBook_anchors_ok : checkBookAnchors custodyBook 0 = true := by
  rw [PanZk.Zkvm.SemBookFacts.checkBookAnchors_eq_facts, custodyFacts_eq]
  decide +kernel

/-- `solana_squared_custody.semstate`: the book with its state entries, and the digest that names it in a statement. -/
def custodyStateBook : ByteArray := PanZk.Zkvm.SemVmState.encodeStateBook custodyBook custodyAbi
def custodyBookDigest : List UInt8 :=
  Dsig.Emit.turboShake256List custodyStateBook.data.toList PanZk.Zkvm.SemVmBookDigest.bookDomain PanZk.Zkvm.SemVmBookDigest.digestBytes

end PanZk.Zkvm.SolanaSquared.Book

#assert_std_axioms PanZk.Zkvm.SolanaSquared.Book.custodyFacts_eq PanZk.Zkvm.SolanaSquared.Book.custodyBook_anchors_ok
