-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.RowScalar

/-!
Quarter row reduction, starting with the pending EVM transcript through
the 64 lane answers, compressed to one coefficient per populated bank
slot. The caller must derive the prefix, evaluation point, claimed values
and 578 nonzero slot coefficients. No payment authority. Output is the
72-byte row frame, sigma, eta and alpha (40 bytes each, little endian).
-/
namespace Dreggference.Evm.RowBind
set_option autoImplicit false
open Dreggference.Evm EvmDsl Zku1

private def c := pushNat
private def g (a : Nat) := eMload (c a)
private def put (a : Nat) := mstore (c a)
private def need (b : EvmStmt) := require b "InvalidRowBind()"
private def limbs (f : Nat → EvmStmt) := seqList ((List.range 5).map f)
private def result := 0x6000
private def frame := 0x7000
private def packed := 0x7000
private def lanes := packed + 320*32
private def slot (base offset : Nat) := eAdd (g base) (c offset)
private def claimBytes := 22*40 + 8 + 578*40 + 64*40
private def coords := eSub eCalldataSize (c claimBytes)
private def laneStart := eSub eCalldataSize (c (64*40))
private def readLE (src : Nat) (dst : Nat) := seqList [
  put vBX (eShr (g src) (c 192)), .callFn fnBswap, put dst (g vBY)]

-- eta takes five words. alpha straddles the next permutation (3 + 2).
private def closeFrame (len : EvmStmt) := seqList [
  put vT4 (eKeccakMem (c frame) len), mstore8 (c frame) (c 5),
  put (frame+40) (eKeccakMem (c frame) len),
  put (frame+8) (g vT4), mstore8 (c frame) (c 4)]

-- Slot j contributes five consecutive weights times 1,Y,...,Y^4.
-- Stay in wire byte order. Y*(a,b,c,d,e)=(e,a,b+e,c,d). Emit
-- 8-byte LE indices, skipping the first 64 words in every 256.
private def bankTerm (l : Nat) :=
  let a := g mEA
  let b := g (mEA+32)
  let d := g (mEA+96)
  let e := g (mEA+128)
  let f := g (mEA+64)
  let words := match l with
    | 0 => [a,b,f,d,e]
    | 1 => [e,a,eXor b e,f,d]
    | 2 => [d,e,eXor a d,eXor b e,f]
    | 3 => [f,d,eXor e f,eXor a d,eXor b e]
    | _ => [eXor b e,f,eXor d (eXor b e),eXor e f,eXor a d]
  seqList [
    mstore (slot vT0 (48*l))
      (eOr (eShl (eAnd (g vT1) (c 255)) (c 248))
           (eShl (eShr (g vT1) (c 8)) (c 240))),
    seqList (words.zipIdx.map fun (w,j) => mstore (slot vT0 (48*l+8+8*j)) (eShl w (c 192))),
    put vT1 (slot vT1 1),
    whenDo (eIsZero (eAnd (g vT1) (c 255))) (put vT1 (slot vT1 64))]

private def expandBank := seqList [
  calldataCopy (c frame) (c 4) (c 1032),
  put vT0 (c (frame+1032)), put vT1 (c 64), put vT2 (c 1036),
  whileDo (eLt (g vT2) laneStart) (seqList [
    limbs (fun j => put (mEA+32*j) (eShr (eCalldataLoad (slot vT2 (8*j))) (c 192))),
    need (eNe ((List.range 5).foldl (fun acc j => eOr acc (g (mEA+32*j))) (c 0)) (c 0)),
    limbs bankTerm,
    put vT2 (slot vT2 40), put vT0 (slot vT0 240)]),
  calldataCopy (g vT0) laneStart (c 2560)]

private def coins := seqList [
  expandBank, closeFrame (c 142312),
  put (result+112) (g (frame+8)), put (result+144) (g (frame+40)),
  mstore8 (c (frame+2)) (c 8), closeFrame (c 72),
  put (result+176) (g (frame+8)), mstore8 (c (frame+2)) (c 2),
  put result (g frame), put (result+32) (g (frame+32)),
  put (result+64) (g (frame+64))]

-- Keep a lane-major copy for folding and five bit matrices for pack_lanes.
private def unpack := seqList [
  put vLDOFF laneStart, put vT0 (c lanes), put vT1 (c packed),
  whileDo (eLt (g vLDOFF) eCalldataSize) (seqList [
    RowScalar.loadExt mMSG,
    limbs (fun j => seqList [
      mstore (slot vT0 (32*j)) (g (mMSG+32*j)),
      mstore (slot vT1 (2048*j)) (g (mMSG+32*j))]),
    put vT0 (slot vT0 160), put vT1 (slot vT1 32)])]

-- Swap row and column address bit log2(d) in all five 64x64 matrices.
private def transpose (d : Nat) :=
  let mask := (2^64-1)/(2^d+1)
  seqList [
    put vT0 (c packed),
    whileDo (eLt (g vT0) (c lanes)) (seqList [
      put vT1 (slot vT0 (32*d)),
      whileDo (eLt (g vT0) (g vT1)) (seqList [
        put vT2 (eMload (g vT0)), put vT3 (eMload (slot vT0 (32*d))),
        put vT4 (eAnd (c mask) (eXor (eShr (g vT2) (c d)) (g vT3))),
        mstore (g vT0) (eXor (g vT2) (eShl (g vT4) (c d))),
        mstore (slot vT0 (32*d)) (eXor (g vT3) (g vT4)),
        put vT0 (slot vT0 32)]),
      put vT0 (slot vT0 (32*d))])]

-- Fold adjacent pairs by the first six coordinates. Compare to eval.1.
private def checkLanes := seqList [
  put vLDOFF coords, put vT4 (c (64*160)),
  whileDo (eGt (g vT4) (c 160)) (seqList [
    RowScalar.loadExt mEA, put vT0 (c lanes), put vT1 (c lanes),
    whileDo (eLt (g vT0) (slot vT4 lanes)) (seqList [
      limbs (fun j => put (mEB+32*j)
        (eXor (eMload (slot vT0 (32*j))) (eMload (slot vT0 (160+32*j))))),
      .callFn fnExtMul,
      limbs (fun j => mstore (slot vT1 (32*j))
        (eXor (eMload (slot vT0 (32*j))) (g (mER+32*j)))),
      put vT0 (slot vT0 320), put vT1 (slot vT1 160)]),
    put vT4 (eShr (g vT4) (c 1))]),
  put vLDOFF (eAdd coords (c 800)), RowScalar.loadExt mMSG,
  limbs fun j => need (eEq (g (mMSG+32*j)) (g (lanes+32*j)))]

private def initialScalar := seqList [
  limbs (fun j => readLE (result+152+8*j) (mEA+32*j)),
  limbs (fun j => put (mEB+32*j) (c 0)), put mEB (g (lanes-32)),
  put vT0 (c (lanes-32)),
  whileDo (eGt (g vT0) (c packed)) (seqList [
    .callFn fnExtMul, put vT0 (eSub (g vT0) (c 32)),
    limbs (fun j => put (mEB+32*j) (g (mER+32*j))),
    put mEB (eXor (g mEB) (eMload (g vT0)))]),
  limbs (fun j => seqList [
    put (mCLAIM+32*j) (g (mEB+32*j)), readLE (result+112+8*j) (mEA+32*j)]),
  put vLDOFF (eAdd coords (c 840)), RowScalar.loadExt mEB, .callFn fnExtMul,
  limbs fun j => seqList [
    put vBX (eXor (g (mCLAIM+32*j)) (g (mER+32*j))), .callFn fnBswap,
    put (result+72+8*j) (eOr (eShl (g vBY) (c 192))
      (eAnd (g (result+72+8*j)) (c (2^192-1))))]]

private def runBind := seqList [
  need (eIsZero eCallvalue), need (eEq eCalldataSize (c (4+144+claimBytes))),
  need (eEq (eShr (eCalldataLoad (c 4)) (c 192)) (c 0x0400054452474631)),
  need (eEq (eShr (eCalldataLoad (eAdd coords (c 880))) (c 192)) (c 0x4a0b000000000000)),
  .callFn fnInit, coins, unpack, checkLanes,
  seqList ([1,2,4,8,16,32].map transpose), initialScalar,
  c 192, c result, .halt .returnOp]

def prog : EvmProg := {
  fns := RowProduct.fns
  main := selectorDispatch [("rowBind()", runBind)] (revertErr "InvalidRowBind()")
}
#guard match prog.compile with | .ok code => code.size ≤ maxCodeSize | .error _ => false

theorem prog_refines (code : ByteArray) (hComp : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit prog code hComp ctx hCode s hEmpty

#assert_std_axioms prog_refines

end Dreggference.Evm.RowBind
