import PanZk.ZkLean.SemVmBook
import PanZk.ZkLean.ReflectiveTacticRegions

/-!
# `PanZk.ZkLean.SemVmBookPins`: the digests of the `.zolean` books and the tactic book, pinned in source

`zklean_semvm.sembook`, `zkhol_semvm.sembook` and `reflective_tactics.sembook` are bytes the Rust
verifier embeds. What ties those bytes to the `SemSrc` definitions in `PanZk.ZkLean.SemVmBook` and
`PanZk.ZkLean.ReflectiveTacticRegions` is the three literals below:

* this file fails to build unless each literal is the digest of the book as it is defined now
  (`#guard` evaluates `bookDigest` of the compiled book);
* the Rust test `zolean_book_digests_match_lean_emitter` reads the same literals out of this
  file and fails unless they are the digests of the bytes it embeds.

So editing a region without re-emitting the artifact breaks one of the two, and an artifact from
some other source breaks the other. After a deliberate change to a book: re-emit
(`panzk-zkvm-emit zolean-artifacts <dir>`, or `reflective-tactics-artifacts <dir>` for the tactic
book), then replace the literal with the digest the emitter printed into `zolean_book_digests.txt` or
`reflective_tactics_digest.txt`.

The evaluation is `#guard`'s, so what is trusted is the Lean evaluator that also runs the
emitter. That the digest determines the bytes is collision resistance of TurboSHAKE256 at 48 bytes.
-/

namespace PanZk.ZkLean.SemVmBookPins

open PanZk.ZkLean.SemVmBook
open PanZk.Zkvm.SemVmBookDigest

/-- The 48-byte digest of a book, in lowercase hex (the format of `zolean_book_digests.txt`). -/
def bookDigestHex (book : PanZk.Zkvm.SemVmRegionsEmit.SemBook) : String :=
  String.join ((bookDigest book).map hexByte)

def zkLeanSemBookDigestHex : String := "dbd49ddfc2e2aba82188a50f82fdb4b511bb3eba24cd8b704ff7b033c4478a7352ba47e2b3edf79f6428e1a9d4e20a38"

def zkHolSemBookDigestHex : String := "7fe98fef8bc339abea9b6a717cc907d63d8dda2bcbd672ddacd2d2c29b6aef268cec80d695db44e11a71ba44b04111ef"

def reflectiveTacticsSemBookDigestHex : String := "21b1d6514c4c0d669d81287d229897bb296bc862c31134fc4dc2af6ace8b1921c848a5c4575e6ddaf56ac9626b9c9a00"

#guard bookDigestHex zkLeanSemBook == zkLeanSemBookDigestHex
#guard bookDigestHex zkHolSemBook == zkHolSemBookDigestHex
#guard bookDigestHex PanZk.ZkLean.ReflectiveTacticBooks.reflectiveTacticsSemBook ==
  reflectiveTacticsSemBookDigestHex

end PanZk.ZkLean.SemVmBookPins
