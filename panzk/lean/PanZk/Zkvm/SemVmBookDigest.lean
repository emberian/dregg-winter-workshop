import PanZk.Zkvm.SemVmRegionsEmit
import Dsig.Emit.TurboShake

/-! # `PanZk.Zkvm.SemVmBookDigest` — the name a statement gives a program

A `sem_vm` proof's transcript absorbs, as the program's part of its statement, `programBytes`: the
48 bytes `bookDigest book` and the hash kind in force (Rust `SemVmProgram::statement_bytes`). It
used to absorb every region's circuit and field system, which a verifier hashed again for each
proof, and each link a description of its ports; now the description is hashed once, when a book
is loaded, a verifier holds the digest, and no coprocessor absorbs a description of its own.

`bookDigest` is TurboSHAKE256 of the book's `SVB7` bytes (`encodeSemBook`: the file Lean emits and
Rust decodes), under its own domain byte and at the width of the commitment's digest
(`dsig_field::keccak::Digest`, `digestBytes`), so the name, the root mode and every region's cost,
circuit, record, effects, ports, public tables and field system are under it. Two books with the
same digest have, up to a collision of TurboSHAKE256 at that width, the same bytes; that equal bytes are equal compiled
books is the injectivity of `encodeSemBook`, which has no Lean decoder yet and is not proved
(`panzk/docs/ZKVM_CONVERGENCE.md`, `decodeSemBook_encode`).

A program that verifies a `sem_vm` proof takes the digest as an input and absorbs it; it never
sees the description. What it needs beside the digest is what the checks read from the book: each
region's sizes and port lists (the layout and the links), and the value of each region's and field
system's constraint rows at the points the sum-checks end on.

`emitBookDigests` writes the digests of the embedded books; the Rust test
`sem_vm::tests::book_digests_are_the_lean_ones` checks its own against them. -/

namespace PanZk.Zkvm.SemVmBookDigest

open PanZk.Zkvm.SemVmRegionsEmit

set_option autoImplicit false

/-- The TurboSHAKE domain byte of a book's digest (`dsig_field::keccak::DOMAIN_SEM_BOOK`). -/
def bookDomain : UInt8 := 0x2F

/-- The width of the binary system's commitment digest (`dsig_binfield::BIN_DIGEST_BYTES`); the
book's digest has it, so that both move together. -/
def digestBytes : Nat := 48

/-- **The digest that names a book**: TurboSHAKE256 of its `SVB7` bytes, `digestBytes` bytes. -/
def bookDigest (book : SemBook) : List UInt8 :=
  Dsig.Emit.turboShake256List (encodeSemBook book).data.toList bookDomain digestBytes

/-- A hash kind in a statement: the sponge's domain byte and its rounds
(`HashSpongeKind::{domain_byte, rounds}`). -/
def hashKindBytes : SemHashKind → List UInt8
  | .keccak256 => [0x01, 24]
  | .turboShake12 => [0x1F, 12]

/-- The program's part of a statement: the book's digest, then the hash kind in force (a loaded
book's can be overridden, `SemVmProgram::with_hash_kind`, so the statement carries it beside the
digest). The public statement and the trace's shape follow. -/
def programBytes (book : SemBook) (kind : SemHashKind) : List UInt8 :=
  bookDigest book ++ hashKindBytes kind

def hexByte (b : UInt8) : String :=
  let d (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  String.mk [d (b.toNat / 16), d (b.toNat % 16)]

/-- Write `book_digests.txt` into `outDir`: one line `<file name> <digest in hex>` per book. -/
def emitBookDigests (outDir : String) (books : List (String × SemBook)) : IO Unit := do
  let lines := books.map fun (fname, book) => s!"{fname} {String.join ((bookDigest book).map hexByte)}\n"
  IO.FS.writeFile s!"{outDir}/book_digests.txt" (String.join lines)
  IO.println s!"BOOKDIGESTS {outDir}/book_digests.txt ({books.length} books)"

end PanZk.Zkvm.SemVmBookDigest
