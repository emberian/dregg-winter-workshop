import Dsig.Emit.Keccak256

/-! # `Dsig.Emit.KeccakChain` — the word transcript as a native Keccak-256 hash chain

The Fiat–Shamir transcript of a binary proof bound for a chain: the same word schedule as the
duplex (`Dsig.Emit.Duplex`, `BinTranscript`: absorb a word, draw a word, align), computed by the
`KECCAK256` opcode instead of `Keccak-p[1600, 12]` (`dsig-binfield` `transcript/evm.rs` `Chain`,
`BinTranscript::new_evm`). A verifier on the EVM pays about `2 (30 + 6 ⌈len / 32⌉)` gas a block
instead of a 24-round-sized software permutation.

The state is a frame `limb | op | consumed | "DRGF1" | chain (64 bytes) | pending words` (the
pending words little-endian) and the read position in the last output block:

* `absorb w` appends `w`'s eight bytes and forgets the read position (the unread output words of
  the last block are dropped; the next block still binds all 64 bytes of it through the chain).
* `close op` hashes the frame twice with the instance's Keccak-256 (`Permutation.hash`,
  `keccak256` when deployed), as limb `4` and limb `5` with op byte `op` (`0` a draw, `1`
  an alignment), and the 64 output bytes `lo | hi` become the chain of the next frame, with no
  pending words and `consumed = 0`.
* `draw` reads word `i` of the chain (closing first when nothing was drawn since the last absorb
  or all 8 words were read), and records `consumed = i + 1` in byte 2.
* `align` closes with op `1` when anything is pending or drawn.

The initial frame is `4 | 0 | 0 | "DRGF1"` and 64 zero bytes; `new context` absorbs the format word
and the context as a header byte string, as `BinTranscript::new`.
-/

namespace Dsig.Emit.KeccakChain

open Dsig.Emit
open Dsig.Emit.Duplex (wordBytes wordAt Permutation)

set_option autoImplicit false

/-- `"DRGF1"`. -/
def tag : List UInt8 := [0x44, 0x52, 0x47, 0x46, 0x31]

/-- Bytes before the chain: limb, op, consumed, the tag. -/
def headerBytes : Nat := 8

/-- Words a block exposes. -/
def blockWords : Nat := 8

structure Chain where
  frame : List UInt8
  pos : Option Nat
  deriving Repr, DecidableEq

def init : Chain := ⟨[4, 0, 0] ++ tag ++ List.replicate 64 0, none⟩

/-- Pending absorbed words. -/
def Chain.pendingLen (c : Chain) : Nat := (c.frame.length - (headerBytes + 64)) / 8

/-- `Chain::absorb`. -/
def absorb (c : Chain) (w : UInt64) : Chain := ⟨c.frame ++ wordBytes w, none⟩

/-- `Chain::close(op)`: `lo = keccak256(4 | op | rest)`, `hi = keccak256(5 | op | rest)`, the next
frame `4 | 0 | 0 | tag | lo | hi`. -/
def close [Permutation] (c : Chain) (op : UInt8) : Chain :=
  let rest := c.frame.drop 2
  ⟨[4, 0, 0] ++ tag ++ Permutation.hash ([4, op] ++ rest) ++ Permutation.hash ([5, op] ++ rest), none⟩

/-- `Chain::draw`. -/
def draw [Permutation] (c : Chain) : UInt64 × Chain :=
  let c := if c.pos = none ∨ c.pos = some blockWords then close c 0 else c
  let i := c.pos.getD 0
  (wordAt (c.frame.drop headerBytes) i, ⟨c.frame.set 2 (UInt8.ofNat (i + 1)), some (i + 1)⟩)

/-- `Chain::align`. -/
def align [Permutation] (c : Chain) : Chain :=
  if c.pos.isSome || c.pendingLen != 0 then close c 1 else c

/-- Words as the transcript absorbs them, little-endian and zero-padded (`words_of`). -/
def wordsOf (bs : List UInt8) : List UInt64 :=
  (List.range ((bs.length + 7) / 8)).map fun i => wordAt bs i

/-- `BinTranscript::absorb_header`: the length, then the bytes as words. -/
def absorbHeader (c : Chain) (bs : List UInt8) : Chain :=
  (wordsOf bs).foldl absorb (absorb c (UInt64.ofNat bs.length))

/-- `"dsig/w1\0"` as a little-endian word (`FORMAT_WORD`). -/
def formatWord : UInt64 := wordAt [0x64, 0x73, 0x69, 0x67, 0x2f, 0x77, 0x31, 0x00] 0

/-- `BinTranscript::new_evm(context)`. -/
def new (context : List UInt8) : Chain := absorbHeader (absorb init formatWord) context

/-! ## Checks against `transcript/evm.rs` -/

/-- `evm_pair_frames_and_cursor`: the pending frame after `new_evm(b"row")`. -/
example : (new [0x72, 0x6f, 0x77]).frame =
    [4, 0, 0] ++ tag ++ List.replicate 64 0 ++ [0x64, 0x73, 0x69, 0x67, 0x2f, 0x77, 0x31, 0x00] ++
      [3, 0, 0, 0, 0, 0, 0, 0] ++ [0x72, 0x6f, 0x77, 0, 0, 0, 0, 0] := by decide

/-- The run of `evm_public_calls_match_osaka_fixture` on `new_evm(b"row")`: 9 draws, 18 absorbed
words, a five-word challenge, two aligns, eight words (two `challenge_bytes32`), an align, eight
absorbed words. -/
def osakaRun : Chain :=
  let seq (c : Chain) (stop : Nat) : Chain :=
    ((List.range (stop / 8)).map fun k => wordAt ((List.range 8).map fun i => UInt8.ofNat (8 * k + i)) 0).foldl
      absorb c
  let draws (c : Chain) (n : Nat) : Chain := (List.range n).foldl (fun c _ => (draw c).2) c
  let c := draws (new [0x72, 0x6f, 0x77]) 9
  let c := seq c 144
  let c := draws c 5
  let c := align (align c)
  let c := draws c 8
  let c := align c
  seq c 64

-- The Rust test's digest of that run's pending frame (`keccak256` of it).
#guard keccak256 osakaRun.frame ==
  [0x80, 0xf2, 0x0f, 0xbb, 0x33, 0x13, 0x36, 0xcd, 0x72, 0x69, 0xfd, 0x7e, 0x09, 0x8d,
   0xf7, 0x73, 0x52, 0xaf, 0x32, 0x8e, 0x2c, 0xa8, 0xf8, 0x1a, 0x4f, 0xa8, 0x22, 0x8d,
   0x23, 0x9a, 0xdc, 0x88]

end Dsig.Emit.KeccakChain
