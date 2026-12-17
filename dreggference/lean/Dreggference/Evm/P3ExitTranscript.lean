-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.CompileSound
import Dsig.Tactics.StdAxioms

/-!
Exit2 Plonky3 binary WHIR transcript. Input is a 3,696-byte opening header
and the exact 168-byte Exit2 or 352-byte ExitP public request. The ring expands six
low coordinates into 64 weights. The other 15 coordinates enter the
transcript directly with the 192-word tensor.

Returns 30 little-endian Poly192 draws and 67 big-endian query indices
in transcript order, including repetitions.
-/
namespace Dreggference.Evm.P3ExitTranscript
set_option autoImplicit false
open Dreggference.Evm EvmDsl

-- Exit2 profile, Keccak round constants and lane rotations as absorbed
-- by p3_exit.rs. This prefix precedes the public withdrawal request.
def contextTag : List Nat := [
  0x4457572f45786974322f31397832342f7175616431362f506f6c7936342d3139,
  0x322f32312f3433332f3130342f382f73616c7438010000000000000082800000,
  0x000000008a8000000000008000800080000000808b8000000000000001000080,
  0x00000000818000800000008009800000000000808a0000000000000088000000,
  0x0000000009800080000000000a000080000000008b800080000000008b000000,
  0x0000008089800000000000800380000000000080028000000000008080000000,
  0x000000800a800000000000000a00008000000080818000800000008080800000,
  0x000000800100008000000000088000800000008000013e1c1b242c063714030a,
  0x2b1927292d0f150812023d380e00000000000000000000000000000000000000]

-- The private dummy profile binds the entire 352-byte S03 request to
-- the same 21-coordinate three-tree schedule.
def privateContextTag : List Nat := [
  0x4457572f45786974502f3532382f7175616431362f506f6c7936342d3139322f,
  0x32312f3433332f3130342f382f73616c74380100000000000000828000000000,
  0x00008a8000000000008000800080000000808b80000000000000010000800000,
  0x0000818000800000008009800000000000808a00000000000000880000000000,
  0x000009800080000000000a000080000000008b800080000000008b0000000000,
  0x0080898000000000008003800000000000800280000000000080800000000000,
  0x00800a800000000000000a000080000000808180008000000080808000000000,
  0x00800100008000000000088000800000008000013e1c1b242c063714030a2b19,
  0x27292d0f150812023d380e000000000000000000000000000000000000000000]

-- Public protocol labels extracted from the pinned Plonky3 transcript.
private def commitTag : List Nat := [
  0x65000000000000000170332d73756d636865636b2d6c61796f75742d636f6d6d,
  0x69746d656e740000000000000000000000000000000000000000000000000000,
  0x000000000000001dde2644dafc9d326c94bcd3346ad8cdb2ce615d4d185a524f,
  0xd7d11e4be51e8256000000008000000000000000000000000000000000000000]

private def claimsTag : List Nat := [
  0x81000000000000000170332d73756d636865636b2d6269742d72696e672d7377,
  0x697463682d636c61696d73000000000000000000000000000000000000000000,
  0x00000000000000229f797eef2eab3248c0e21345dff8e271a8031130e65ad0e5,
  0x47997e469e2fee8a0000001c0000000800000000000000010000000864656665,
  0x7272656400000000800000000000000000000000000000000000000000000000]

private def oodTag : List Nat := [
  0x9f000000000000000170332d73756d636865636b2d6c61796f75742d6f6f6400,
  0x0000000000000000000000000000000000000000000000000000000000000000,
  0x0000000000000016569d6ec81944896727d06922bf1fa0e10072e5bc5129a668,
  0x90329b5c95eea3440000003a00000008000000000000000f0000000100000000,
  0x010100000008000000000000000100000008000000000000000f000000080000,
  0x0000000000018000000000000000000000000000000000000000000000000000]

private def whirTag : List Nat := [
  0x9a010000000000000370332d7768697200000000000000000000000000000000,
  0x0000000000000000000000000000000000000000000000000000000000000000,
  0x0000000000000007ab62c649b64a8e32c330da23ff27ef5d0ea9555acd9a1e56,
  0xb61ab67d4b3d0e4b0000013500000008000000000000000f0000000800000000,
  0x0000000100000008000000000000000000000008000000000000001000000008,
  0x0000000000000068000000080000000000000000000000080000000000000008,
  0x0000000800000000000000010000002470332d776869722d646f6d61696e3a63,
  0x616e746f722d6e6f76656c2d62617369732d7631000000010100000008000000,
  0x0000000001000000080000000000000004000000080000000000000003000000,
  0x0800000000000000040000000800000000000000000000000800000000000000,
  0x0500000008000000000000000000000008000000000000000200000008000000,
  0x000000000a000000080000000000000003000000080000000000000000000000,
  0x08000000000000000c0000000800000000000000030000000800000000000000,
  0x0080000000000000b7000000000000000170332d73756d636865636b2d6c6179,
  0x6f75742d6261746368696e670000000000000000000000000000000000000000,
  0x0000000000000000000000000000001bc5b08fb9601db47b9b2985bcaf2bc029,
  0x5c2b6bdadc132df1ddf83f88cdbaad9c0000005200000008000000000000000f,
  0x0000000100000000010100000008000000000000000100000008000000000000,
  0x000f000000080000000000000001000000080000000000000000000000080000,
  0x0000000000018000000000000000000000000000000000000000000000000000]

private def quad4Tag : List Nat := [
  0x6a000000000000000170332d73756d636865636b2d7175616472617469630000,
  0x0000000000000000000000000000000000000000000000000000000000000000,
  0x0000000000000015735109baf6f0236f2b7586f9a8c82f51162c83e4a6217b1d,
  0x156e33767e3e8818000000050000000100800000000000000000000000000000]

private def quad3Tag : List Nat := [
  0x6a000000000000000170332d73756d636865636b2d7175616472617469630000,
  0x0000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000152c871c051a1e3924ce10277dfb951993c12fc33fee5b04aa,
  0x8fee6498d6fbc610000000050000000100800000000000000000000000000000]

private def lastTag : List Nat := [
  0x6a000000000000000170332d73756d636865636b2d7175616472617469630000,
  0x0000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000159bfa85350d2308fb2b38ff3ffde7e76da281be85ade9e5cd,
  0x42fc63f081142158000000050000000100800000000000000000000000000000]

private def c := pushNat
private def get (p : Nat) := eMload (c p)
private def put (p : Nat) := mstore (c p)
private def read (dst src len : Nat) := calldataCopy (c dst) (c src) (c len)
private def need (ok : EvmStmt) := require ok "InvalidP3ExitTranscript()"
private def op (n : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat n))

-- The largest preimage occupies 4,339 bytes before its domain tag. Subsequent absorptions
-- reuse its first 32 bytes as state. The longest squeeze is 240 bytes.
private def ok := 0x80
private def low := 0x100
private def reversed := 0x200
private def raw := 0x400
private def result := 0x800
private def buf := 0x1000

private def tag (pos : Nat) (words : List Nat) : EvmStmt :=
  seqList (words.zipIdx.map fun (v,i) => put (buf+pos+32*i) (c v))

-- Keep the unreversed digest for the next Keccak. The challenger draws
-- low bytes first, so apply five swaps to a copy of the stack word.
private def reverseDigest : EvmFn := {
  name := "_p3Reverse"
  body := seqList ([get buf] ++ ([8,16,32,64,128].flatMap fun d =>
    let mask := c ((2^256-1)/(2^d+1))
    [op 0x80, mask, op 0x16, c d, op 0x1b, op 0x90,
     c d, op 0x1c, mask, op 0x16, op 0x17]) ++ [c reversed, op 0x52])
}

-- The low bits of each u64 draw select a position in the indicated
-- subtree. Enumerate strata from the largest summand of count down.
-- Each store overlaps the next, with the trailing bytes outside the
-- result or overwritten by later stores in strictly increasing order.
private def positions (count height offset : Nat) : EvmStmt :=
  let strata := (List.range 6).reverse.flatMap fun d =>
    if count.testBit d then (List.range (2^d)).map fun j => (height-d,j)
    else []
  seqList (strata.zipIdx.map fun ((width,j),k) =>
    let word := get (raw+32*(k/4))
    let random := if k%4 = 0 then word else eShr word (c (64*(k%4)))
    let within := eAnd random (c (2^width-1))
    let index := if j = 0 then within else eOr (c (j*2^width)) within
    put (result+720+4*(offset+k)) (eShl index (c 224)))

-- Consecutive draws share a digest. A new absorption discards any
-- unused bytes. At a query boundary, position draws precede a field
-- draw, which can straddle the last two digests.
private def squeeze (len start draws : Nat) (count : Nat := 0) (height : Nat := 0) (offset : Nat := 0) : EvmStmt :=
  let skip := 8*count
  let hashes := (skip+24*draws+31)/32
  let rounds := (List.range hashes).map fun i =>
    let pos := 32*i
    let dropped := skip-pos
    let copied := pos-skip
    let n := min (32-dropped) (24*draws-copied)
    seqList [
      put (buf-32) (c 0x445757503353303302),
      put buf (eKeccakMem (c (buf-9)) (c (9 + if i=0 then len else 32))),
      if pos < skip then put (raw+pos) (get buf) else .skip,
      if n > 0 then seqList [
        .callFn 0, mcopy (c (result+24*start+copied)) (c (reversed+dropped)) (c n)]
      else .skip]
  seqList (rounds ++ [positions count height offset])

-- Bind the whole request before the initial batch of nine field draws.
private def initial (ring : Nat) (wallet : Bool) : EvmStmt :=
  let extra := if wallet then 182 else 0
  seqList [
  tag 0 (if wallet then privateContextTag else contextTag),
  read (buf + if wallet then 267 else 269) 3696 (if wallet then 352 else 168),
  tag (437+extra) commitTag, read (buf+549+extra) 0 32,
  tag (581+extra) claimsTag, read (buf+725+extra) 32 360,
  read low 392 144,
  c 1536, c (buf+1085+extra), c 144, c low, c ring, eGas, op 0xfa,
  c ok, op 0x52, need (eAnd (get ok) (eEq eReturndataSize (c 1536))),
  read (buf+2621+extra) 536 1536, squeeze (4157+extra) 0 9]

-- The first pair in each group absorbs a protocol label, including
-- the distinct label for the final five quadratic rounds.
private def quadratic (src start n : Nat) (label : List Nat) : EvmStmt :=
  seqList ((List.range n).map fun i =>
    let pos := if i=0 then 152 else 32
    seqList [
      if i=0 then tag 32 label else .skip,
      read (buf+pos) (src+48*i) 48, squeeze (pos+48) (start+i) 1])

private def commitRound (src start count height offset : Nat) : EvmStmt :=
  seqList [
    read (buf+32) src 32, squeeze 64 start 1,
    read (buf+32) (src+32) 24, squeeze 56 (start+1) 1 count height offset]

def profile (ring : Nat) (wallet : Bool) : EvmProg :=
  { fns := #[reverseDigest]
    main := if 0 < ring ∧ ring < 2^160 then seqList [
      need (eIsZero eCallvalue), need (eEq eCalldataSize (c (if wallet then 4048 else 3864))),
      initial ring wallet,
      tag 32 oodTag, squeeze 200 9 1,
      read (buf+32) 2072 24, tag 56 whirTag, squeeze 672 10 1,
      quadratic 2096 11 4 quad4Tag,
      commitRound 2288 15 27 19 0,
      quadratic 2344 17 3 quad3Tag,
      commitRound 2488 20 22 18 27,
      quadratic 2544 22 3 quad3Tag,
      read (buf+32) 2688 768, squeeze 800 25 0 18 17 49,
      quadratic 3456 25 5 lastTag,
      c 988, c result, .halt .returnOp]
    else revertErr "InvalidP3ExitConfig()" }

def prog (ring : Nat) := profile ring false

theorem profile_refines (ring : Nat) (wallet : Bool) (code : ByteArray)
    (hc : (profile ring wallet).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((profile ring wallet).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms profile_refines

theorem prog_refines (ring : Nat) (code : ByteArray)
    (hc : (prog ring).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((prog ring).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines
end Dreggference.Evm.P3ExitTranscript
