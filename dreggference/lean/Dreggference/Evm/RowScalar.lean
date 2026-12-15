-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.BinPcsTerminal

/-!
The row sumcheck consumes a prefix state and initial claim from the previous
claim reduction. Derive the five challenges here from the same wire bytes as
the query sampler. Enforce the final equation against the 456 active columns.

Raw calldata after rowScalar() is the pending frame (72 bytes), five pairs
(c0,c2), Y, initial sigma, and shortened h (all elements 40-byte LE).
The enclosing verifier must derive the frame, sigma and h. The grind nonce,
query positions, tree and opening are checked separately. Success returns
one ABI true word, failure reverts. No payment entrypoint.
-/
namespace Dreggference.Evm.RowScalar
set_option autoImplicit false
open Dreggference.Evm EvmDsl Zku1

private def c := pushNat
private def getW (a : Nat) := eMload (c a)
private def putW (a : Nat) := mstore (c a)
private def need (b : EvmStmt) := require b "InvalidRowScalar()"
private def yStart := 4 + 72 + 5 * 80
private def sigmaStart := yStart + 456 * 40
private def hStart := sigmaStart + 40
private def endPos := hStart + 456 * 40

private def limbs (f : Nat → EvmStmt) := seqList ((List.range 5).map fun i => f (32*i))

private def op (n : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat n))
-- Reverse the bytes of four u64 lanes at once. The fifth lane uses a
-- second overlapping word ending at that lane, so both loads are in bounds.
private def swapLanes : EvmStmt := seqList ([8, 16, 32].map fun d =>
  let mask := (2^256 - 1) / (2^d + 1)
  seqList [op 0x80, c mask, op 0x16, c d, op 0x1b, op 0x90,
    c d, op 0x1c, c mask, op 0x16, op 0x17])

def loadExt (dst : Nat) : EvmStmt :=
  seqList [
    eCalldataLoad (getW vLDOFF), swapLanes,
    seqList ((List.range 3).map fun i => seqList [
      op 0x80, c (192 - i*64), op 0x1c, c m64, op 0x16, c (dst+32*i), op 0x52]),
    c m64, op 0x16, c (dst+96), op 0x52,
    eCalldataLoad (eAdd (getW vLDOFF) (c 8)), swapLanes,
    c m64, op 0x16, c (dst+128), op 0x52,
    putW vLDOFF (eAdd (getW vLDOFF) (c 40))]

-- The first word of the pair must not overwrite the old digest before
-- computing the second word. Preserve the eight-byte frame header.
private def draw : EvmStmt := seqList [
  calldataCopy (c (mOUT + 72)) (getW vLDOFF) (c 80),
  mstore8 (c mOUT) (c 4),
  putW (mOUT + 160) (eKeccakMem (c mOUT) (c 152)),
  mstore8 (c mOUT) (c 5),
  putW (mOUT + 40) (eKeccakMem (c mOUT) (c 152)),
  putW (mOUT + 8) (getW (mOUT + 160)),
  mstore8 (c (mOUT + 2)) (c 5),
  limbs fun j => seqList [
    putW vBX (eShr (getW (mOUT + 8 + j/4)) (c 192)), .callFn fnBswap,
    putW (mEA + j) (getW vBY)]]

-- sigma' = c0 + r (sigma + c2 + r c2). The packed kernel preserves mEA, mEB.
private def step : EvmStmt := seqList [
  draw, loadExt mMSG, loadExt mEB, .callFn fnExtMul,
  limbs (fun j => putW (mEB+j)
    (eXor (getW (mCLAIM+j)) (eXor (getW (mEB+j)) (getW (mER+j))))),
  .callFn fnExtMul,
  limbs fun j => putW (mCLAIM+j) (eXor (getW (mMSG+j)) (getW (mER+j)))]

private def runScalar : EvmStmt := seqList [
  need (eIsZero eCallvalue), need (eEq eCalldataSize (c endPos)),
  need (eEq (eShr (eCalldataLoad (c 4)) (c 192)) (c 0x0400024452474631)),
  .callFn fnInit, calldataCopy (c mOUT) (c 4) (c 72),
  putW vLDOFF (c sigmaStart), loadExt mCLAIM,
  putW vLDOFF (c (4 + 72)),
  whileDo (eLt (getW vLDOFF) (c yStart)) step,
  -- The preceding scalar updates left their own diagonals in mED.
  seqList ((List.range 9).map fun i => putW (mED + i*32) (c 0)),
  whileDo (eLt (getW vLDOFF) (c sigmaStart)) (seqList [
    loadExt mEA,
    putW vT0 (getW vLDOFF),
    putW vLDOFF (eAdd (getW vT0) (c (hStart - yStart - 40))),
    loadExt mEB, seqList (BinPcsTerminal.packedConvolution true), putW vLDOFF (getW vT0)]),
  seqList BinPcsTerminal.packedReduction,
  limbs (fun j => need (eEq (getW (mCLAIM+j)) (getW (mER+j)))),
  putW 0 (c 1), c 32, c 0, .halt .returnOp]

-- Produce the five challenges and terminal claim without any externally
-- supplied functional. Check against the two independently contracted terms.
private def finish : EvmStmt := seqList [
  need (eIsZero eCallvalue), need (eEq eCalldataSize (c (yStart+40))),
  need (eEq (eShr (eCalldataLoad (c 4)) (c 192)) (c 0x0400024452474631)),
  .callFn fnInit, calldataCopy (c mOUT) (c 4) (c 72),
  putW vLDOFF (c yStart), loadExt mCLAIM,
  putW vLDOFF (c (4+72)), putW vT0 (c 0x7000),
  whileDo (eLt (getW vLDOFF) (c yStart)) (seqList [
    step, mcopy (getW vT0) (c (mOUT+8)) (c 40),
    putW vT0 (eAdd (getW vT0) (c 40))]),
  mcopy (c (0x7000+200)) (c mCLAIM) (c 160),
  c 360, c 0x7000, .halt .returnOp]

def prog : EvmProg := {
  fns := BinPcsTerminal.prog.fns
  main := selectorDispatch [("rowScalar()", runScalar), ("rowFinish()", finish)] (revertErr "InvalidRowScalar()")
}

theorem prog_refines (code : ByteArray) (hComp : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit prog code hComp ctx hCode s hEmpty

#assert_std_axioms prog_refines

end Dreggference.Evm.RowScalar
