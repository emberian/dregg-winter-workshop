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

def zkLeanSemBookDigestHex : String := "824ed5a68d215347a4f9b4293e3adcd49f5a1058d274cd25ed912af2f94af2395c80a4cffb9d3923a79f721e9dee852a"

def zkHolSemBookDigestHex : String := "62e5ea9e880710c3d186954dca40e98b103beb7d8a1ff46b41210fca96489543bc14fa16e999931033f55020ab90f8ee"

def reflectiveTacticsSemBookDigestHex : String := "ff2640d532e5c6a50b3fc5cf6c546ff8dd5ee946860ef96cc4a909356c8392755e9d47f39cbd42a4a12864c85274a5f4"

#guard bookDigestHex zkLeanSemBook == zkLeanSemBookDigestHex
#guard bookDigestHex zkHolSemBook == zkHolSemBookDigestHex
#guard bookDigestHex PanZk.ZkLean.ReflectiveTacticBooks.reflectiveTacticsSemBook ==
  reflectiveTacticsSemBookDigestHex

end PanZk.ZkLean.SemVmBookPins
