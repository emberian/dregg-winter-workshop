/-! # `Dsig.Verifier.SlabStatement` — the slab circuit's statement as whole words

The statement a slab-circuit proof binds (Rust `dsig-slab` `LoadedSlabCircuit::statement_bytes`)
is a whole number of little-endian words:

* words `0 .. 5`: the tag `dsig-slab/slab-circuit/statement/v2` (35 bytes), zero-padded (`tagWords`);
* words `5 .. 12`: the circuit's 50-byte digest as seven words, the last zero-padded;
* word `12`: the number of public words; then the public words, one per word;
* the context's length in bytes; then the context, zero-padded to whole words.

`statementWords digest pub ctx = tagWords ++ stmtWords (bytesWords digest) pub ctx`, and the bytes
are `wordsBytes` of it. Both transcripts absorb those bytes as a header byte string (Rust
`BinTranscript::absorb_header`: a length word, then the words), which for a whole number of words is
`headerWords`. So public word `i` is one absorbed word at a fixed place (`stmtWords_pub`), which is
what `Dsig.Verifier.FlatCModel.bindLog_pub` reads.

The context's count word is its byte length, so contexts that differ only by trailing zero bytes
bind different words. The hiding Lean verifier (`Dsig.Spine.UniformZkByteVerify.statementBytesOf`)
builds its statement from `statementWords`.

This module imports nothing beyond the prelude. -/

namespace Dsig.Verifier.SlabStatement

set_option autoImplicit false

/-- Up to eight bytes as one little-endian word. -/
def leWord (bs : List UInt8) : UInt64 :=
  bs.foldr (fun b acc => b.toUInt64 ||| (acc <<< 8)) 0

/-- Bytes as little-endian words, the last zero-padded (Rust `words_of` in dsig-binfield
`transcript.rs`). -/
def bytesWords : List UInt8 → List UInt64
  | [] => []
  | b :: bs => leWord ((b :: bs).take 8) :: bytesWords ((b :: bs).drop 8)
termination_by bs => bs.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- The number of words is the number of bytes rounded up to a word. -/
theorem bytesWords_length : ∀ bs : List UInt8, (bytesWords bs).length = (bs.length + 7) / 8
  | [] => by rw [bytesWords]; rfl
  | b :: bs => by
    rw [bytesWords, List.length_cons, bytesWords_length ((b :: bs).drop 8), List.length_drop,
      List.length_cons]
    omega
termination_by bs => bs.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- One word as its eight little-endian bytes. -/
def wordBytes (w : UInt64) : List UInt8 :=
  (List.range 8).map fun i => (w >>> (8 * i).toUInt64).toUInt8

/-- Words as little-endian bytes (the statement's byte view). -/
def wordsBytes (ws : List UInt64) : List UInt8 :=
  ws.flatMap wordBytes

/-- The statement's tag, the ASCII bytes of `dsig-slab/slab-circuit/statement/v2` (Rust
`slab_circuit.rs` `STATEMENT_TAG`). -/
def tag : List UInt8 :=
  [0x64, 0x73, 0x69, 0x67, 0x2d, 0x73, 0x6c, 0x61, 0x62, 0x2f, 0x73, 0x6c, 0x61, 0x62, 0x2d, 0x63,
   0x69, 0x72, 0x63, 0x75, 0x69, 0x74, 0x2f, 0x73, 0x74, 0x61, 0x74, 0x65, 0x6d, 0x65, 0x6e, 0x74,
   0x2f, 0x76, 0x32]

#guard tag = "dsig-slab/slab-circuit/statement/v2".toUTF8.toList

/-- The tag as words: 35 bytes, five words. -/
def tagWords : List UInt64 := bytesWords tag

theorem tag_length : tag.length = 35 := rfl

theorem tagWords_length : tagWords.length = 5 := by
  rw [tagWords, bytesWords_length, tag_length]

/-- **The statement after its tag**: the digest's words, the number of public words, the public
words, the context's length in bytes, the context's words. -/
def stmtWords (digest pub : List UInt64) (ctx : List UInt8) : List UInt64 :=
  digest ++ [UInt64.ofNat pub.length] ++ pub ++ [UInt64.ofNat ctx.length] ++ bytesWords ctx

/-- **The statement as words**, from the circuit's digest bytes, the public words and the context
bytes: Rust `LoadedSlabCircuit::statement_bytes` read as words. -/
def statementWords (digest : List UInt8) (pub : List UInt64) (ctx : List UInt8) : List UInt64 :=
  tagWords ++ stmtWords (bytesWords digest) pub ctx

/-- A byte string as a transcript header absorbs it (Rust `BinTranscript::absorb_header`): its
length in bytes, then its words. -/
def header (bs : List UInt8) : List UInt64 :=
  UInt64.ofNat bs.length :: bytesWords bs

/-- The header of a byte string that is the words `ws`: the byte count `8 * |ws|`, then `ws`. -/
def headerWords (ws : List UInt64) : List UInt64 :=
  UInt64.ofNat (8 * ws.length) :: ws

theorem stmtWords_length (digest pub : List UInt64) (ctx : List UInt8) :
    (stmtWords digest pub ctx).length = digest.length + 1 + pub.length + 1 + (bytesWords ctx).length := by
  simp [stmtWords]; omega

/-- The digest is the statement's first words after the tag. -/
theorem stmtWords_digest (digest pub : List UInt64) (ctx : List UInt8) :
    (stmtWords digest pub ctx).take digest.length = digest := by
  simp [stmtWords, List.append_assoc]

/-- Public word `i` is word `digest.length + 1 + i` after the tag. -/
theorem stmtWords_pub (digest pub : List UInt64) (ctx : List UInt8) (i : Nat) (hi : i < pub.length) :
    (stmtWords digest pub ctx)[digest.length + 1 + i]? = some pub[i] := by
  simp only [stmtWords, List.append_assoc]
  rw [List.getElem?_append_right (by omega)]
  rw [show digest.length + 1 + i - digest.length = i + 1 by omega]
  simp [List.getElem?_append_left, hi]

/-- The 50-byte digest is seven words. -/
theorem digestWords_length (digest : List UInt8) (h : digest.length = 50) :
    (bytesWords digest).length = 7 := by
  rw [bytesWords_length, h]

/-- In the statement's words, public word `i` is word `13 + i` (five tag words, seven digest words,
the count). -/
theorem statementWords_pub (digest : List UInt8) (hd : digest.length = 50) (pub : List UInt64)
    (ctx : List UInt8) (i : Nat) (hi : i < pub.length) :
    (statementWords digest pub ctx)[13 + i]? = some pub[i] := by
  rw [statementWords, List.getElem?_append_right (by rw [tagWords_length]; omega), tagWords_length]
  have h7 := digestWords_length digest hd
  rw [show 13 + i - 5 = (bytesWords digest).length + 1 + i by omega]
  exact stmtWords_pub _ pub ctx i hi

end Dsig.Verifier.SlabStatement
