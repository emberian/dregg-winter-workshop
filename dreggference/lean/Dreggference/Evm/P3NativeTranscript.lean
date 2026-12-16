-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.CompileSound
import Dsig.Tactics.StdAxioms

/-!
Plonky3 binary WHIR transcript for a 23-variable bit claim.
The log inverse rate (5 or 8) and the low-weight evaluator are fixed
at emission. There is no selector. Input is exactly 3840 bytes in the
native PCS wire order, omitting the field evaluation. The ring supplies
64 little-endian weights for the six low coordinates. The other
17 coordinates and all 192 tensor rows enter the transcript directly.

The result starts with 32 little-endian Poly192 draws. Query positions
follow as big-endian u32 values in draw order, including repetitions.
This program supplies challenges only. The parent verifier binds the
application claim and checks the tensor, sumchecks and authenticated rows.
-/
namespace Dreggference.Evm.P3NativeTranscript
set_option autoImplicit false
open Dreggference.Evm EvmDsl

-- These are fixed public message tags, lengths and protocol fingerprints
-- from the Keccak recording of Plonky3 0d803737. Words are stored big
-- endian and only the specified byte length of the final word is hashed.
private def commitTag : List Nat := [
  0x65000000000000000170332d73756d636865636b2d6c61796f75742d636f6d6d,
  0x69746d656e740000000000000000000000000000000000000000000000000000,
  0x000000000000001dde2644dafc9d326c94bcd3346ad8cdb2ce615d4d185a524f,
  0xd7d11e4be51e8256000000008000000000000000000000000000000000000000]

private def claimsTag : List Nat := [
  0x81000000000000000170332d73756d636865636b2d6269742d72696e672d7377,
  0x697463682d636c61696d73000000000000000000000000000000000000000000,
  0x00000000000000224b94f67acfecff83de19e472b83b6342b3bb50742cae9129,
  0x4f46b5915b3fe2790000001c0000000800000000000000010000000864656665,
  0x7272656400000000800000000000000000000000000000000000000000000000]

private def oodTag : List Nat := [
  0x9f000000000000000170332d73756d636865636b2d6c61796f75742d6f6f6400,
  0x0000000000000000000000000000000000000000000000000000000000000000,
  0x0000000000000016569d6ec81944896727d06922bf1fa0e10072e5bc5129a668,
  0x90329b5c95eea3440000003a0000000800000000000000110000000100000000,
  0x0101000000080000000000000001000000080000000000000011000000080000,
  0x0000000000018000000000000000000000000000000000000000000000000000]

private def whirTag (rate : Nat) : List Nat := [
  0x9a010000000000000370332d7768697200000000000000000000000000000000,
  0x0000000000000000000000000000000000000000000000000000000000000000,
  if rate = 8 then 0x0000000000000007103f840832f78ea998b8ad4b9743340c1165865f72e8e227
  else 0x0000000000000007ea95c31e1b6019791d1c1d14943509ea387290c5e58cb9ac,
  if rate = 8 then 0xf81241090910e7fa000001350000000800000000000000110000000800000000
  else 0x496bb9d504b21531000001350000000800000000000000110000000800000000,
  0x0000000100000008000000000000000000000008000000000000001000000008,
  if rate = 8 then 0x0000000000000068000000080000000000000000000000080000000000000008
  else 0x0000000000000068000000080000000000000000000000080000000000000005,
  0x0000000800000000000000010000002470332d776869722d646f6d61696e3a63,
  0x616e746f722d6e6f76656c2d62617369732d7631000000010100000008000000,
  0x0000000001000000080000000000000004000000080000000000000004000000,
  0x0800000000000000040000000800000000000000000000000800000000000000,
  0x0500000008000000000000000000000008000000000000000200000008000000,
  if rate = 8 then 0x000000000a000000080000000000000004000000080000000000000000000000
  else 0x0000000007000000080000000000000004000000080000000000000000000000,
  if rate = 8 then 0x08000000000000000d0000000800000000000000040000000800000000000000
  else 0x08000000000000000a0000000800000000000000040000000800000000000000,
  0x0080000000000000b7000000000000000170332d73756d636865636b2d6c6179,
  0x6f75742d6261746368696e670000000000000000000000000000000000000000,
  0x0000000000000000000000000000001bc5b08fb9601db47b9b2985bcaf2bc029,
  0x5c2b6bdadc132df1ddf83f88cdbaad9c00000052000000080000000000000011,
  0x0000000100000000010100000008000000000000000100000008000000000000,
  0x0011000000080000000000000001000000080000000000000000000000080000,
  0x0000000000018000000000000000000000000000000000000000000000000000]

private def quadTag : List Nat := [
  0x6a000000000000000170332d73756d636865636b2d7175616472617469630000,
  0x0000000000000000000000000000000000000000000000000000000000000000,
  0x0000000000000015735109baf6f0236f2b7586f9a8c82f51162c83e4a6217b1d,
  0x156e33767e3e8818000000050000000100800000000000000000000000000000]

private def lastTag : List Nat := [
  0x6a000000000000000170332d73756d636865636b2d7175616472617469630000,
  0x0000000000000000000000000000000000000000000000000000000000000000,
  0x00000000000000159bfa85350d2308fb2b38ff3ffde7e76da281be85ade9e5cd,
  0x42fc63f081142158000000050000000100800000000000000000000000000000]

private def c := pushNat
private def get (p : Nat) := eMload (c p)
private def put (p : Nat) := mstore (c p)
private def read (dst src len : Nat) := calldataCopy (c dst) (c src) (c len)
private def need (ok : EvmStmt) := require ok "InvalidP3NativeTranscript()"
private def op (n : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat n))

-- The largest preimage occupies 3768 bytes. Subsequent absorptions
-- reuse its first 32 bytes as state. The longest squeeze is 368 bytes.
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
    put (result+768+4*(offset+k)) (eShl index (c 224)))

-- Consecutive draws share a digest. A new absorption discards any
-- unused bytes. At a query boundary, position draws precede a field
-- draw, which can straddle the last two digests.
private def squeeze (salted : Bool) (len start draws : Nat) (count : Nat := 0) (height : Nat := 0) (offset : Nat := 0) : EvmStmt :=
  let skip := 8*count
  let hashes := (skip+24*draws+31)/32
  let rounds := (List.range hashes).map fun i =>
    let pos := 32*i
    let dropped := skip-pos
    let copied := pos-skip
    let n := min (32-dropped) (24*draws-copied)
    seqList [
      if salted then seqList [
        put (buf-32) (c 0x445757503353303302),
        put buf (eKeccakMem (c (buf-9)) (c (9 + if i=0 then len else 32)))]
      else put buf (eKeccakMem (c buf) (c (if i=0 then len else 32))),
      if pos < skip then put (raw+pos) (get buf) else .skip,
      if n > 0 then seqList [
        .callFn 0, mcopy (c (result+24*start+copied)) (c (reversed+dropped)) (c n)]
      else .skip]
  seqList (rounds ++ [positions count height offset])

-- Ring input is exactly the six low coordinates. An empty address,
-- a failed call or a different return size cannot provide the weights.
private def initial (ring vk : Nat) : EvmStmt := seqList [
  tag 0 commitTag, read (buf+112) 0 32,
  tag 144 claimsTag, read (buf+288) 32 408,
  read low 440 144,
  c 1536, c (buf+696), c 144, c low, c ring, eGas, op 0xfa,
  c ok, op 0x52, need (eAnd (get ok) (eEq eReturndataSize (c 1536))),
  read (buf+2232) 584 1536,
  if vk == 0 then squeeze false 3768 0 9 else seqList [
    -- S03 challenger starts with the program and 352-byte statement.
    mcopy (c (buf+384)) (c buf) (c 3768),
    put buf (c vk), read (buf+32) 3840 352, squeeze true 4152 0 9]]

-- The first pair in each group absorbs a protocol label, including
-- the distinct label for the final five quadratic rounds.
private def quadratic (salted : Bool) (src start n : Nat) (label : List Nat) : EvmStmt :=
  seqList ((List.range n).map fun i =>
    let pos := if i=0 then 152 else 32
    seqList [
      if i=0 then tag 32 label else .skip,
      read (buf+pos) (src+48*i) 48, squeeze salted (pos+48) (start+i) 1])

private def commitRound (salted : Bool) (src start count height offset : Nat) : EvmStmt :=
  seqList [
    read (buf+32) src 32, squeeze salted 64 start 1,
    read (buf+32) (src+32) 24, squeeze salted 56 (start+1) 1 count height offset]

def profile (rate ring vk : Nat) : EvmProg :=
  let salted := vk != 0
  let (n₀,n₁,n₂) := if rate=8 then (27,22,17) else (43,31,22)
  { fns := #[reverseDigest]
    main := if (rate=5 ∨ rate=8) ∧ 0 < ring ∧ ring < 2^160 then seqList [
      need (eIsZero eCallvalue), need (eEq eCalldataSize (c (if salted then 4192 else 3840))),
      initial ring vk,
      tag 32 oodTag, squeeze salted 200 9 1,
      read (buf+32) 2120 24, tag 56 (whirTag rate), squeeze salted 672 10 1,
      quadratic salted 2144 11 4 quadTag,
      commitRound salted 2336 15 n₀ (rate+13) 0,
      quadratic salted 2392 17 4 quadTag,
      commitRound salted 2584 21 n₁ (rate+11) n₀,
      quadratic salted 2640 23 4 quadTag,
      read (buf+32) 2832 768, squeeze salted 800 27 0 n₂ (rate+10) (n₀+n₁),
      quadratic salted 3600 27 5 lastTag,
      c (768+4*(n₀+n₁+n₂)), c result, .halt .returnOp]
    else revertErr "InvalidP3NativeConfig()" }

def prog (rate ring : Nat) := profile rate ring 0

theorem prog_refines (rate ring : Nat) (code : ByteArray)
    (hc : (prog rate ring).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((prog rate ring).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines


theorem profile_refines (r a vk : Nat) (code : ByteArray)
    (hc : (profile r a vk).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (frame : Jaune.Frame.State)
    (hEmpty : frame.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,frame⟩) ((profile r a vk).eval ctx frame) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode frame hEmpty
#assert_std_axioms profile_refines
end Dreggference.Evm.P3NativeTranscript
