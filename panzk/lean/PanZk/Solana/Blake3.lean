import Dsig.Emit.RealCryptoDescriptors
import PanZk.Solana.Account

/-!
# BLAKE3, its extendable output, and the Solana Accounts Lattice Hash

The specification the lattice circuits are proved against. It follows the BLAKE3 paper's
reference implementation: the compression function on a 16-word state (`compress`), chunks of up
to 1024 bytes hashed block by block with `CHUNK_START` / `CHUNK_END` (`chunkOut`), the binary tree
whose left subtree holds the largest power of two of chunks smaller than the whole (`node`), and
the extendable output: the root node compressed again with `ROOT` and output counters
`0, 1, 2, ...` (`xofBlock`).

`lattice image i` is coordinate `i < 1024` of SIMD-0215's account lattice hash: the
`i`-th little-endian `u16` of the first 2048 XOF bytes of the account's `image`
(`PanZk.Solana.image`). This is the function `SignedDifference.Lattice` is instantiated at.

The `#guard`s check the empty input's digest and the XOF test in `consensus/src/delta.rs`
(`agave_xof_checksum_and_deadline`: BLAKE3 of the 2048-byte XOF of `world!`), which exercises
two chunks, a parent and the root counter.
-/

namespace PanZk.Solana.Blake3

open Dsig.Emit.RealCrypto (rotr)

set_option autoImplicit false

abbrev W16 := Vector UInt32 16
abbrev W8 := Vector UInt32 8

def iv : W8 :=
  #v[0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]

def permList : List (Fin 16) := [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

/-- The message permutation applied between rounds. -/
def perm (i : Fin 16) : Fin 16 := permList.getD i.val 0

def chunkStart : UInt32 := 1
def chunkEnd : UInt32 := 2
def parentFlag : UInt32 := 4
def rootFlag : UInt32 := 8

/-- The quarter-round `G` on state words `a b c d` with message words `mx my`. -/
def g (s : W16) (a b c d : Fin 16) (mx my : UInt32) : W16 :=
  let a1 := s[a] + s[b] + mx
  let d1 := rotr (s[d] ^^^ a1) 16
  let c1 := s[c] + d1
  let b1 := rotr (s[b] ^^^ c1) 12
  let a2 := a1 + b1 + my
  let d2 := rotr (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := rotr (b1 ^^^ c2) 7
  (((s.set a a2).set b b2).set c c2).set d d2

/-- One `G`: the four state positions and the two message positions it reads. -/
structure GOp where
  a : Fin 16
  b : Fin 16
  c : Fin 16
  d : Fin 16
  x : Fin 16
  y : Fin 16
  deriving DecidableEq, Repr

/-- Columns, then diagonals. -/
def gOps : List GOp :=
  [⟨0, 4, 8, 12, 0, 1⟩, ⟨1, 5, 9, 13, 2, 3⟩, ⟨2, 6, 10, 14, 4, 5⟩, ⟨3, 7, 11, 15, 6, 7⟩,
   ⟨0, 5, 10, 15, 8, 9⟩, ⟨1, 6, 11, 12, 10, 11⟩, ⟨2, 7, 8, 13, 12, 13⟩, ⟨3, 4, 9, 14, 14, 15⟩]

def round (s m : W16) : W16 := gOps.foldl (fun s o => g s o.a o.b o.c o.d m[o.x] m[o.y]) s

def permute (m : W16) : W16 := Vector.ofFn fun i => m[perm i]

/-- `n` rounds, permuting the message after each. -/
def rounds : Nat → W16 → W16 → W16
  | 0, s, _ => s
  | n + 1, s, m => rounds n (round s m) (permute m)

/-- The initial state: chaining value, four IV words, counter low and high, block length, flags. -/
def start (cv : W8) (t : Nat) (len flags : UInt32) : W16 :=
  cv ++ #v[iv[0], iv[1], iv[2], iv[3], UInt32.ofNat t, UInt32.ofNat (t / 2 ^ 32), len, flags]

/-- The compression function, all 16 output words (the extended output). -/
def compress (cv : W8) (m : W16) (t : Nat) (len flags : UInt32) : W16 :=
  let s := rounds 7 (start cv t len flags) m
  Vector.ofFn fun i => if h : i.val < 8 then s[i] ^^^ s[i.val + 8] else s[i] ^^^ cv[i.val - 8]

def first8 (x : W16) : W8 := Vector.ofFn fun i => x[i.val]

/-- Little-endian 32-bit word of four bytes. -/
def le32 (bs : List UInt8) : UInt32 :=
  UInt32.ofNat (bs.foldr (fun b acc => b.toNat + 256 * acc) 0)

/-- The 16 message words of a block of at most 64 bytes, zero padded. -/
def blockWords (bs : List UInt8) : W16 := Vector.ofFn fun i => le32 ((bs.drop (4 * i.val)).take 4)

/-- What a node hands to its parent, or to the root: everything but the counter's role. -/
structure Output where
  cv : W8
  block : W16
  counter : Nat
  len : UInt32
  flags : UInt32

def Output.chain (o : Output) : W8 := first8 (compress o.cv o.block o.counter o.len o.flags)

/-- Output block `t` of the extendable output. -/
def Output.root (o : Output) (t : Nat) : W16 := compress o.cv o.block t o.len (o.flags ||| rootFlag)

/-- Split into pieces of `k + 1` bytes; the empty input is one empty piece. -/
def pieces (k : Nat) (bs : List UInt8) : List (List UInt8) :=
  if bs.length ≤ k + 1 then [bs] else bs.take (k + 1) :: pieces k (bs.drop (k + 1))
termination_by bs.length
decreasing_by simp only [List.length_drop]; omega

/-- The blocks of one chunk, chained from `cv`. -/
def chunkOut (cv : W8) (first : Bool) (counter : Nat) : List (List UInt8) → Output
  | [] => ⟨cv, blockWords [], counter, 0, (if first then chunkStart else 0) ||| chunkEnd⟩
  | [b] => ⟨cv, blockWords b, counter, UInt32.ofNat b.length,
      (if first then chunkStart else 0) ||| chunkEnd⟩
  | b :: b' :: bs =>
    chunkOut (first8 (compress cv (blockWords b) counter 64 (if first then chunkStart else 0)))
      false counter (b' :: bs)

def chunkOutput (chunk : List UInt8) (counter : Nat) : Output :=
  chunkOut iv true counter (pieces 63 chunk)

def parentOutput (l r : W8) : Output :=
  ⟨iv, l ++ r, 0, 64, parentFlag⟩

/-- The largest power of two strictly below `n` (for `n ≥ 2`): the left subtree's chunk count. -/
def splitAt (n : Nat) : Nat := 2 ^ (n - 1).log2

theorem splitAt_pos (n : Nat) : 0 < splitAt n := Nat.two_pow_pos _

theorem splitAt_lt {n : Nat} (h : 2 ≤ n) : splitAt n < n := by
  have := Nat.log2_self_le (n := n - 1) (by omega)
  unfold splitAt; omega

/-- A subtree of `cs` chunks whose first chunk has counter `first`. -/
def node (cs : List (List UInt8)) (first : Nat) : Output :=
  if h : cs.length ≤ 1 then chunkOutput (cs.headD []) first
  else
    let k := splitAt cs.length
    have pos : 0 < k := splitAt_pos _
    have lt : k < cs.length := splitAt_lt (by omega)
    parentOutput (node (cs.take k) first).chain (node (cs.drop k) (first + k)).chain
termination_by cs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

def rootOutput (input : List UInt8) : Output := node (pieces 1023 input) 0

/-- XOF block `t` of `input`: bytes `64 t .. 64 t + 63` of the extended output. -/
def xofBlock (input : List UInt8) (t : Nat) : W16 := (rootOutput input).root t

def wordBytes (x : UInt32) : List UInt8 :=
  [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8]

/-- The first `16 * 4 * blocks` bytes of the extended output. -/
def xof (input : List UInt8) (blocks : Nat) : List UInt8 :=
  (List.range blocks).flatMap fun t => (List.finRange 16).flatMap fun i => wordBytes (xofBlock input t)[i]

def hash (input : List UInt8) : List UInt8 := (xof input 1).take 32

/-- Coordinate `i` of the lattice hash of one account image: the `i`-th little-endian `u16` of
the 2048-byte XOF, which is the low or high half of 32-bit output word `i / 2`. -/
def lattice (img : List UInt8) (i : Fin 1024) : Fin 65536 :=
  let x := (xofBlock img (i.val / 32))[(i.val % 32) / 2]
  ⟨(x.toNat >>> (16 * (i.val % 2))) % 65536, Nat.mod_lt _ (by decide)⟩

def hex (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    let d := fun (n : Nat) => if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.ofList [d (b.toNat / 16), d (b.toNat % 16)])

#guard hex (hash []) == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"

#guard hash (xof "world!".toUTF8.toList 32) ==
  [171, 53, 185, 10, 179, 49, 48, 151, 87, 43, 141, 13, 43, 152, 121, 1, 144, 7, 120, 188, 115,
   248, 214, 220, 229, 210, 175, 134, 215, 231, 18, 245]

end PanZk.Solana.Blake3
