-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CompileSound
import Dsig.Tactics.StdAxioms

/-!
Exit2 Plonky3 binary WHIR transcript. Input is a 4,480-byte opening header
and the exact 168-byte Exit2 or 352-byte ExitP public request. The ring expands six
low coordinates into 64 weights. The other 16 coordinates enter the
transcript directly with the 192-word tensor.

Returns 29 little-endian Poly192 draws and 45 big-endian query indices
in transcript order, including repetitions.
-/
namespace Dreggference.Evm.P3ExitTranscript
set_option autoImplicit false
open Dreggference.Evm EvmDsl

-- Exit2 profile, Keccak round constants and lane rotations as absorbed
-- by p3_exit.rs. This prefix precedes the public withdrawal request.
def contextTag : List Nat := [
  0x4457572f45786974322f31397832342f7175616431362f506f6c7936342d3139,
  0x322f32322f36342f3130342f382f73616c743801000000000000008280000000,
  0x0000008a8000000000008000800080000000808b800000000000000100008000,
  0x000000818000800000008009800000000000808a000000000000008800000000,
  0x00000009800080000000000a000080000000008b800080000000008b00000000,
  0x0000808980000000000080038000000000008002800000000000808000000000,
  0x0000800a800000000000000a0000800000008081800080000000808080000000,
  0x0000800100008000000000088000800000008000013e1c1b242c063714030a2b,
  0x1927292d0f150812023d380e0000000000000000000000000000000000000000]

-- The private dummy profile binds the entire 352-byte S03 request to
-- the same 22-coordinate two-tree schedule (folds 6, 4, then 6 sent).
def privateContextTag : List Nat := [
  0x4457572f45786974502f3532382f7175616431362f506f6c7936342d3139322f,
  0x32322f36342f3130342f382f73616c7438010000000000000082800000000000,
  0x008a8000000000008000800080000000808b8000000000000001000080000000,
  0x00818000800000008009800000000000808a0000000000000088000000000000,
  0x0009800080000000000a000080000000008b800080000000008b000000000000,
  0x8089800000000000800380000000000080028000000000008080000000000000,
  0x800a800000000000000a00008000000080818000800000008080800000000000,
  0x800100008000000000088000800000008000013e1c1b242c063714030a2b1927,
  0x292d0f150812023d380e00000000000000000000000000000000000000000000]

-- Public protocol labels extracted from the pinned Plonky3 transcript.
private def commitTag : List Nat := [
  0x65000000000000000170332d73756d636865636b2d6c61796f75742d636f6d6d,
  0x69746d656e740000000000000000000000000000000000000000000000000000,
  0x000000000000001dde2644dafc9d326c94bcd3346ad8cdb2ce615d4d185a524f,
  0xd7d11e4be51e8256000000008000000000000000000000000000000000000000]

private def claimsTag : List Nat := [
  0x81000000000000000170332d73756d636865636b2d6269742d72696e672d7377,
  0x697463682d636c61696d73000000000000000000000000000000000000000000,
  0x0000000000000022ed6933e5c8f173752a9b5d000b8a51774bbc1ad23adf6204,
  0x1c22d9f479b21b2d0000001c0000000800000000000000010000000864656665,
  0x7272656400000000800000000000000000000000000000000000000000000000]

private def oodTag : List Nat := [
  0x9f000000000000000170332d73756d636865636b2d6c61796f75742d6f6f6400,
  0x0000000000000000000000000000000000000000000000000000000000000000,
  0x0000000000000016569d6ec81944896727d06922bf1fa0e10072e5bc5129a668,
  0x90329b5c95eea3440000003a0000000800000000000000100000000100000000,
  0x0101000000080000000000000001000000080000000000000010000000080000,
  0x0000000000018000000000000000000000000000000000000000000000000000]

private def whirTag : List Nat := [
  0x76010000000000000370332d7768697200000000000000000000000000000000,
  0x0000000000000000000000000000000000000000000000000000000000000000,
  0x0000000000000007684a41ece50a7d1758aec5bef2ac615da76ccd317d332e8b,
  0x049113b1ec5590a6000001110000000800000000000000100000000800000000,
  0x0000000100000008000000000000000000000008000000000000004000000008,
  0x0000000000000068000000080000000000000000000000080000000000000008,
  0x0000000800000000000000010000002470332d776869722d646f6d61696e3a63,
  0x616e746f722d6e6f76656c2d62617369732d7631000000010100000008000000,
  0x0000000001000000080000000000000006000000080000000000000004000000,
  0x0800000000000000060000000800000000000000000000000800000000000000,
  0x0600000008000000000000000000000008000000000000000100000008000000,
  0x000000000c000000080000000000000004000000080000000000000000800000,
  0xb7000000000000000170332d73756d636865636b2d6c61796f75742d62617463,
  0x68696e6700000000000000000000000000000000000000000000000000000000,
  0x000000000000001bc5b08fb9601db47b9b2985bcaf2bc0295c2b6bdadc132df1,
  0xddf83f88cdbaad9c000000520000000800000000000000100000000100000000,
  0x0101000000080000000000000001000000080000000000000010000000080000,
  0x0000000000010000000800000000000000000000000800000000000000018000]

private def quad6Tag : List Nat := [
  0x6a000000000000000170332d73756d636865636b2d7175616472617469630000,
  0x0000000000000000000000000000000000000000000000000000000000000000,
  0x0000000000000015e4ec18912a35d7fd585496a5ccc853bba0d8bd5afbe3746e,
  0x278dc500e7b4443d000000050000000100800000000000000000000000000000]

private def quad4Tag : List Nat := [
  0x6a000000000000000170332d73756d636865636b2d7175616472617469630000,
  0x0000000000000000000000000000000000000000000000000000000000000000,
  0x0000000000000015735109baf6f0236f2b7586f9a8c82f51162c83e4a6217b1d,
  0x156e33767e3e8818000000050000000100800000000000000000000000000000]

private def lastTag : List Nat := [
  0x6a000000000000000170332d73756d636865636b2d7175616472617469630000,
  0x0000000000000000000000000000000000000000000000000000000000000000,
  0x0000000000000015e4ec18912a35d7fd585496a5ccc853bba0d8bd5afbe3746e,
  0x278dc500e7b4443d000000050000000100800000000000000000000000000000]

private def c := pushNat
private def get (p : Nat) := eMload (c p)
private def put (p : Nat) := mstore (c p)
private def read (dst src len : Nat) := calldataCopy (c dst) (c src) (c len)
private def need (ok : EvmStmt) := require ok "InvalidP3ExitTranscript()"
private def op (n : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat n))

-- The largest preimage occupies 4,362 bytes before its domain tag. Subsequent absorptions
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
    put (result+696+4*(offset+k)) (eShl index (c 224)))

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
  read (buf + if wallet then 266 else 268) 4480 (if wallet then 352 else 168),
  tag (436+extra) commitTag, read (buf+548+extra) 0 32,
  tag (580+extra) claimsTag, read (buf+724+extra) 32 384,
  read low 416 144,
  c 1536, c (buf+1108+extra), c 144, c low, c ring, eGas, op 0xfa,
  c ok, op 0x52, need (eAnd (get ok) (eEq eReturndataSize (c 1536))),
  read (buf+2644+extra) 560 1536, squeeze (4180+extra) 0 9]

-- The first pair in each group absorbs a protocol label: one per round
-- count, so the first group and the final six rounds share theirs.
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
      need (eIsZero eCallvalue), need (eEq eCalldataSize (c (if wallet then 4832 else 4648))),
      initial ring wallet,
      tag 32 oodTag, squeeze 200 9 1,
      read (buf+32) 2096 24, tag 56 whirTag, squeeze 632 10 1,
      quadratic 2120 11 6 quad6Tag,
      commitRound 2408 17 27 18 0,
      quadratic 2464 19 4 quad4Tag,
      read (buf+32) 2656 1536, squeeze 1568 23 0 18 18 27,
      quadratic 4192 23 6 lastTag,
      c 876, c result, .halt .returnOp]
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
