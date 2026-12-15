import PanZk.ZkLean.SemVmBook

/-!
# `PanZk.ZkLean.SemVmBookPins`: the digests of the two `.zolean` books, pinned in source

`zklean_semvm.sembook` and `zkhol_semvm.sembook` are bytes the Rust verifier embeds. What ties
those bytes to the `SemSrc` definitions in `PanZk.ZkLean.SemVmBook` is the two literals below:

* this file fails to build unless each literal is the digest of the book as it is defined now
  (`#guard` evaluates `bookDigest` of the compiled book);
* the Rust test `zolean_book_digests_match_lean_emitter` reads the same two literals out of this
  file and fails unless they are the digests of the bytes it embeds.

So editing a region without re-emitting the artifact breaks one of the two, and an artifact from
some other source breaks the other. After a deliberate change to a book: re-emit
(`panzk-zkvm-emit zolean-artifacts <dir>`), then replace the literal with the digest the emitter
printed into `zolean_book_digests.txt`.

The evaluation is `#guard`'s, so what is trusted is the Lean evaluator that also runs the
emitter. That the digest determines the bytes is collision resistance of TurboSHAKE256 at 48 bytes.
-/

namespace PanZk.ZkLean.SemVmBookPins

open PanZk.ZkLean.SemVmBook
open PanZk.Zkvm.SemVmBookDigest

/-- The 48-byte digest of a book, in lowercase hex (the format of `zolean_book_digests.txt`). -/
def bookDigestHex (book : PanZk.Zkvm.SemVmRegionsEmit.SemBook) : String :=
  String.join ((bookDigest book).map hexByte)

def zkLeanSemBookDigestHex : String := "a8c28e83698e7a3bf5e91d96d9f39d093333760277e89491995b94e7d571966aec2f1d4aa1530a5883852ab6eb88d59a"

def zkHolSemBookDigestHex : String := "d828bf2458d02b2216ac2c5cba8a8857f79b826952c74301e8cea194ebf2f20d09398e7c2a7fd253d5eb0b499ab0a273"

#guard bookDigestHex zkLeanSemBook == zkLeanSemBookDigestHex
#guard bookDigestHex zkHolSemBook == zkHolSemBookDigestHex

end PanZk.ZkLean.SemVmBookPins
