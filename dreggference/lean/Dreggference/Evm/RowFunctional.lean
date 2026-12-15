-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.RowScalar

/-!
Quarter row functional. The public inputs are derived by RowPrefix, RowBind
and RowScalar plus the reduced bank coefficients. Split at the map seeds,
linear map basis and final dot so intermediate stages can be hash-linked.
Internal field vectors have five ABI words per element. Wire inputs use
the original five LE u64s. All stages are arithmetic only.
-/
namespace Dreggference.Evm.RowFunctional
set_option autoImplicit false
open Dreggference.Evm EvmDsl Zku1

private def c := pushNat
private def g (a : Nat) := eMload (c a)
private def put (a : Nat) := mstore (c a)
private def add (a : EvmStmt) (i : Nat) := eAdd a (c i)
private def atP (a i : Nat) := add (g a) i
private def inc (a i : Nat) := put a (atP a i)
private def dec (a i : Nat) := put a (eSub (g a) (c i))
private def limbs (f : Nat → EvmStmt) := seqList ((List.range 5).map fun i => f (32*i))
private def cp (to src : EvmStmt) := mcopy to src (c 160)
private def clear (a : Nat) := limbs fun j => put (a+j) (c 0)
private def need (b : EvmStmt) := require b "InvalidRowFunctional()"
private def load (off dst : Nat) := seqList [put vLDOFF (c off), RowScalar.loadExt dst]
private def beginAt (len : Nat) := seqList [
  need (eIsZero eCallvalue), need (eEq eCalldataSize (c (4+len))), .callFn fnInit]
private def ret (addr len : Nat) := seqList [c len, c addr, .halt .returnOp]
private def idx (base : Nat) (i : EvmStmt) := add (eMul i (c 160)) base
private def i0 := 0x3000
private def i1 := 0x3020
private def i2 := 0x3040
private def i3 := 0x3060
private def i4 := 0x3080
private def i5 := 0x30a0
private def i6 := 0x30c0
private def i7 := 0x30e0
private def i8 := 0x3100
private def i9 := 0x3120
private def acc := 0x3200
private def scratch := 0x3400
private def zero := 0x3600
private def base := 0x4000
-- Keep the 320 basis elements and 512 column entries below the LUT.
private def table := base + (320+512)*160

-- Append high halves x*a and replace low halves by a+x*a.
private def eqTable (input dst count : Nat) := seqList [
  put vLDOFF (c input), put dst (c 1), put i0 (c 160),
  whileDo (eLt (g vLDOFF) (c (input+40*count))) (seqList [
    RowScalar.loadExt mEA, put i1 (c dst),
    whileDo (eLt (g i1) (atP i0 dst)) (seqList [
      cp (c mEB) (g i1), .callFn fnExtMul,
      cp (eAdd (g i0) (g i1)) (c mER),
      limbs (fun j => mstore (atP i1 j) (eXor (g (mEB+j)) (g (mER+j)))),
      inc i1 160]),
    put i0 (eShl (g i0) (c 1))])]

private def physicalRow (i : EvmStmt) :=
  eXor i (eShl (eAnd i (c 3)) (c 3))

private def timesY (a : Nat) := seqList [
  put i9 (g (a+128)), put (a+128) (g (a+96)), put (a+96) (g (a+64)),
  put (a+64) (eXor (g (a+32)) (g i9)), put (a+32) (g a), put a (g i9)]

-- Reverse Horner over consecutive terms in one physical row. Encountering
-- a row boundary mid-slot resets Horner and shifts the slot coefficient.
private def bank : EvmStmt :=
  let y := 4+40+200+578*40
  let lambda := base
  let rows := base+5120
  let cache := rows+8*160
  seqList [
    beginAt (y-4+456*40), eqTable 44 lambda 5,
    -- All eight physical rows reuse the same 384 active columns.
    put vLDOFF (c (y+72*40)), put i0 (c cache),
    whileDo (eLt (g vLDOFF) eCalldataSize) (seqList [
      RowScalar.loadExt mMSG, cp (g i0) (c mMSG), inc i0 160]),
    put i0 (c 2890),
    whileDo (g i0) (seqList [
      dec i0 1, put i1 (eMod (g i0) (c 5)),
      put i2 (eDiv (g i0) (c 384)),
      -- Each 192-word page starts at logical index 64. The omitted
      -- interval of 56 columns precedes every occupied bank column.
      put i3 (eAdd (eMul (eMod (g i0) (c 192)) (c 2))
        (eAnd (eDiv (g i0) (c 192)) (c 1))),
      cp (c mMSG) (idx cache (g i3)), timesY acc,
      limbs (fun j => put (acc+j) (eXor (g (acc+j)) (g (mMSG+j)))),
      whenDo (eOr (eIsZero (g i1)) (eIsZero (eMod (g i0) (c 384)))) (seqList [
        put vLDOFF (add (eMul (eDiv (g i0) (c 5)) (c 40)) 244),
        RowScalar.loadExt mEA, whileDo (g i1) (seqList [timesY mEA, dec i1 1]),
        cp (c mEB) (c acc), .callFn fnExtMul, clear acc,
        put i4 (idx rows (g i2)),
        limbs (fun j => mstore (atP i4 j) (eXor (eMload (atP i4 j)) (g (mER+j))))])]),
    whileDo (eLt (g i0) (c 8)) (seqList [
      cp (c mEA) (idx rows (g i0)), cp (c mEB) (idx lambda (physicalRow (g i0))),
      .callFn fnExtMul, limbs (fun j => put (acc+j) (eXor (g (acc+j)) (g (mER+j)))),
      inc i0 1]),
    load 4 mEA, cp (c mEB) (c acc), .callFn fnExtMul, ret mER 160]

-- Compact two-word format for subset sums. Four low limbs in the first
-- word, fifth limb in the second. The least significant bit comes first.
private def pack4 (src : EvmStmt) :=
  (List.range 4).foldl (fun a j =>
    eOr a (eShl (eMload (add src (32*j))) (c (64*j)))) (c 0)
private def unpack (lo hi dst : Nat) := seqList [
  seqList ((List.range 4).map fun j =>
    put (dst+32*j) (eAnd (eShr (g lo) (c (64*j))) (c m64))),
  put (dst+128) (g hi)]

-- Input pointer i5, output pointer i6. Build all subsets for 4 or 5
-- consecutive vectors by doubling a table whose entry zero is zero.
private def subsets (bits : Nat) := seqList [
  put i7 (c 64),
  whileDo (eLt (g i7) (c (64*2^bits))) (seqList [
    put i8 (pack4 (g i5)), put i9 (eMload (atP i5 128)),
    put vT0 (g i6), put vT1 (eAdd (g i6) (g i7)),
    whileDo (eLt (g vT0) (g vT1)) (seqList [
      mstore (eAdd (g vT0) (g i7)) (eXor (g i8) (eMload (g vT0))),
      mstore (eAdd (atP vT0 32) (g i7)) (eXor (g i9) (eMload (atP vT0 32))),
      inc vT0 64]),
    inc i5 160, put i7 (eShl (g i7) (c 1))]),
  inc i6 (64*2^bits)]

private def lut (src : Nat) := seqList [
  put i5 (c src), put i6 (c table),
  whileDo (eLt (g i6) (c (table+80*1024))) (subsets 4)]

private def op (n : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat n))

-- Keep both XOR accumulators on the stack across the limb. Each pair
-- of table loads flips their order. Restore it before the next pair.
private def nibble (j : Nat) := seqList [
  eAdd (atP i6 (1024*j)) (eShl (eAnd (eShr (g i7) (c (4*j))) (c 15)) (c 6)),
  op 0x80, op 0x51, op 0x91, op 0x90, c 32, op 0x01, op 0x51, op 0x18, op 0x91, op 0x18, op 0x90]

-- Evaluate a binary map using 80 nibble tables. Each 64-bit limb is
-- consumed low nibble first. No extension multiplication is involved.
private def applyMap (src : EvmStmt) (dst : Nat) := seqList [
  put i5 src, put i6 (c table), put vT0 (c 0), put vT1 (c 0),
  whileDo (eLt (g i6) (c (table+80*1024))) (seqList [
    put i7 (eMload (g i5)), inc i5 32,
    g vT0, g vT1, seqList ((List.range 16).map nibble),
    c vT1, op 0x52, c vT0, op 0x52,
    inc i6 (1024*16)]),
  unpack vT0 vT1 dst]

-- Continuations transmit just the 40 meaningful bytes of a five-word
-- register. Keep the four low limbs in subset-table order, then limb 4.
private def sendVector (start count : Nat) := seqList [
  put i0 (c start), put i1 (c start),
  whileDo (eLt (g i0) (c (start+count*160))) (seqList [
    mstore (g i1) (pack4 (g i0)),
    mstore (atP i1 32) (eShl (eMload (atP i0 128)) (c 192)),
    inc i0 160, inc i1 40]),
  ret start (count*40)]

private def readVector (start count : Nat) := seqList [
  put i0 (c start), put i1 (c base),
  whileDo (eLt (g i0) (c (start+count*40))) (seqList [
    put i2 (eCalldataLoad (g i0)),
    seqList ((List.range 4).map fun j =>
      mstore (atP i1 (32*j)) (eAnd (eShr (g i2) (c (64*j))) (c m64))),
    mstore (atP i1 128) (eShr (eCalldataLoad (atP i0 32)) (c 192)),
    inc i0 40, inc i1 160])]

private def correction := base+32*160
private def seeds := correction+32*5*160
private def seedLen := seeds+5*160-base

-- alpha, five row challenges, five high word coordinates.
private def seed : EvmStmt :=
  let lambda := base+seedLen
  let powers := lambda+32*160
  seqList [
    beginAt 440, eqTable 44 lambda 5, eqTable 244 base 5,
    load 4 mEA, put powers (c 1), put i0 (c powers),
    whileDo (eLt (g i0) (c (powers+319*160))) (seqList [
      cp (c mEB) (g i0), .callFn fnExtMul, inc i0 160, cp (g i0) (c mER)]),
    lut powers,
    limbs (fun j => put (mEA+j) (eXor (g (powers+64*160+j))
      (eXor (g (powers+4*160+j)) (eXor (g (powers+3*160+j))
        (eXor (g (powers+160+j)) (g (powers+j))))))),
    -- D * alpha^(64l)
    seqList ((List.range 5).map fun l => seqList [
      cp (c mEB) (c (powers+l*64*160)), .callFn fnExtMul, cp (c (powers+l*160)) (c mER)]),
    put i0 (c 0), put i1 (c correction),
    whileDo (eLt (g i0) (c 32)) (seqList [
      cp (c scratch) (idx base (physicalRow (g i0))),
      cp (c mEA) (idx lambda (g i0)), put i2 (c powers), put i3 (c seeds),
      whileDo (eLt (g i3) (c (seeds+800))) (seqList [
        cp (c mEB) (g i2), .callFn fnExtMul, cp (g i1) (c mER),
        inc i1 160, inc i2 160,
        applyMap (c scratch) mEB, .callFn fnExtMul,
        limbs (fun j => mstore (atP i3 j) (eXor (eMload (atP i3 j)) (g (mER+j)))),
        timesY scratch, inc i3 160]),
      inc i0 1]),
    sendVector base (seedLen/160)]

-- Apply one X-shift to all five limbs. The overflow mask for Y^l times
-- this row is obtained by the same Y rotation on its five carry bits.
private def shiftRow := seqList [
  put i2 (c 0),
  limbs fun j => seqList [
    put vT0 (eShr (g (scratch+j)) (c 63)),
    put i2 (eOr (g i2) (eShl (g vT0) (c (j/32)))),
    put (scratch+j) (eXor (eAnd (eShl (g (scratch+j)) (c 1)) (c m64))
      (eMul (g vT0) (c 27)))]]

private def basis : EvmStmt :=
  let out := base+seedLen
  let sums := out+320*160
  seqList [
    beginAt (40+seedLen/4), load 4 mEA, readVector 44 (seedLen/160),
    put i0 (c 0), put i5 (c correction), put i6 (c table),
    whileDo (eLt (g i0) (c 32)) (seqList [
      cp (c scratch) (idx base (physicalRow (g i0))), put i4 (g i6), subsets 5,
      put i1 (c (sums+64)),
      whileDo (eLt (g i1) (c (sums+4096))) (seqList [
        shiftRow,
        seqList ((List.range 5).map fun l => seqList [
          put i3 (eAdd (g i4) (eShl (g i2) (c 6))),
          mstore (atP i1 (4096*l)) (eXor (eMload (atP i1 (4096*l))) (eMload (g i3))),
          mstore (atP i1 (4096*l+32)) (eXor (eMload (atP i1 (4096*l+32))) (eMload (atP i3 32))),
          put i2 (eXor (eAnd (eShl (g i2) (c 1)) (c 31)) (eMul (eShr (g i2) (c 4)) (c 5)))]),
        inc i1 64]),
      inc i0 1]),
    put i0 (c out), put i1 (c sums), put i2 (c seeds),
    whileDo (eLt (g i0) (c (out+320*160))) (seqList [
      cp (c mEB) (g i2), cp (g i0) (c mEB), inc i2 160, inc i0 160, inc i1 64,
      put i3 (c 63),
      whileDo (g i3) (seqList [
        .callFn fnExtMul, put vT0 (eMload (g i1)), put vT1 (eMload (atP i1 32)),
        unpack vT0 vT1 mEB,
        limbs (fun j => put (mEB+j) (eXor (g (mEB+j)) (g (mER+j)))),
        cp (g i0) (c mEB), inc i1 64, inc i0 160, dec i3 1])]),
    sendVector out 320]

-- Apply T to each active column once and immediately accumulate its
-- projection product. No h buffer. Split the domain for Osaka if needed.
private def project : EvmStmt :=
  let cols := base+320*160
  seqList [
    beginAt (360+320*40+456*40),
    readVector 364 320, lut base, eqTable 4 cols 9,
    RowProduct.dotInit,
    put vLDOFF (c (364+320*40)), put i0 (c 0),
    whileDo (eLt (g i0) (c 512)) (seqList [
      put i1 (eOr (eShr (g i0) (c 1)) (eShl (eAnd (g i0) (c 1)) (c 8))),
      applyMap (idx cols (g i1)) mEA, RowScalar.loadExt mEB,
      RowProduct.dotTerm,
      inc i0 1, whenDo (eEq (g i0) (c 72)) (inc i0 56)]),
    RowProduct.dotFinish, ret mER 160]

-- All 44 public words use the same six bit coordinates. Tabulate
-- the sixteen four-bit subsets once and consume one u64 per word.
private def wiring : EvmStmt := seqList [
  beginAt (240+352), eqTable 4 base 6,
  put i5 (c base), put i6 (c table),
  whileDo (eLt (g i6) (c (table+16*1024))) (subsets 4),
  put i6 (c table), put i0 (c 244), put i1 (c base),
  whileDo (eLt (g i0) eCalldataSize) (seqList [
    put vBX (eShr (eCalldataLoad (g i0)) (c 192)), .callFn fnBswap,
    put i7 (g vBY), c 0, c 0, seqList ((List.range 16).map nibble),
    c vT1, op 0x52, c vT0, op 0x52, unpack vT0 vT1 mMSG,
    limbs (fun j => seqList [
      put vBX (g (mMSG+j)), .callFn fnBswap,
      mstore (atP i1 (j/4)) (eShl (g vBY) (c 192))]),
    inc i0 8, inc i1 40]),
  ret base (44*40)]

def prog : EvmProg := {
  fns := RowProduct.fns
  main := selectorDispatch [("rowWiring()", wiring), ("rowBank()", bank), ("rowSeed()", seed),
    ("rowBasis()", basis), ("rowProject()", project)] (revertErr "InvalidRowFunctional()")
}
#guard match prog.compile with | .ok code => code.size ≤ maxCodeSize | .error _ => false

theorem prog_refines (code : ByteArray) (hComp : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit prog code hComp ctx hCode s hEmpty

#assert_std_axioms prog_refines

end Dreggference.Evm.RowFunctional
