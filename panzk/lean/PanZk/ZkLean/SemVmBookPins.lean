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

def zkLeanSemBookDigestHex : String := "e0368fb781952d77ac394a785a281d29bda33ca04a6b83d2f4e158c1506b3814f8dc3b121e82ca64cf706141840c61b5"

def zkHolSemBookDigestHex : String := "12795cfaca990de8a5227c4a86f0af13a80f81e51dd6afe22e50c42839822760027aa32162ad42f1cdde2191d0755b76"

def reflectiveTacticsSemBookDigestHex : String := "db70587e9d257a0403a2bdb0e74634711a9bb1b897de16b2a7e243fd55a46ef5eae26d867f9df396749e9d00257373b8"

#guard bookDigestHex zkLeanSemBook == zkLeanSemBookDigestHex
#guard bookDigestHex zkHolSemBook == zkHolSemBookDigestHex
#guard bookDigestHex PanZk.ZkLean.ReflectiveTacticBooks.reflectiveTacticsSemBook ==
  reflectiveTacticsSemBookDigestHex

end PanZk.ZkLean.SemVmBookPins
