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

def zkLeanSemBookDigestHex : String := "da1c11927d3f932030d0464bbabe222f37f045ce957503dd1a82c6224bf986f94fb51eb7d1e6945d16ac51f3089a9111"

def zkHolSemBookDigestHex : String := "b090741cbc3a9350e5294ea874e7b09d1f431a72a079b02e4daa49f71fad95a996d9920d1ba7488c6acb2ad08bf62d11"

def reflectiveTacticsSemBookDigestHex : String := "635721a705a2af5bc0f515653711740093b61445b30d19ccb5e09f6febd925c6315bb0b6acc40c4b8f1e190362235d67"

#guard bookDigestHex zkLeanSemBook == zkLeanSemBookDigestHex
#guard bookDigestHex zkHolSemBook == zkHolSemBookDigestHex
#guard bookDigestHex PanZk.ZkLean.ReflectiveTacticBooks.reflectiveTacticsSemBook ==
  reflectiveTacticsSemBookDigestHex

end PanZk.ZkLean.SemVmBookPins
