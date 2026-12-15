-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.RowScalar

/-!
One page of the Quarter verifier arithmetic. The enclosing contract fixes
the page hash and authenticates its live input vector. Header counts are
big-endian u16. Each five-byte instruction packs one operation bit and three 13-bit word offsets.
The gather list chooses the live outputs in the next page's input order.
-/
namespace Dreggference.Evm.RowPage
set_option autoImplicit false
open Dreggference.Evm EvmDsl Zku1

private def c := pushNat
private def g (a : Nat) := eMload (c a)
private def put (a : Nat) := mstore (c a)
private def inc (a i : Nat) := put a (eAdd (g a) (c i))
private def cursor := 0x3000
private def stop := 0x3020
private def next := 0x3040
private def instruction := 0x3060
private def output := 0x4000
private def regs := 0x20000
private def gather := 0x3080
private def inputStart := 0x30a0
private def u16 (atByte : EvmStmt) := eShr (eCalldataLoad atByte) (c 240)
private def op (n : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat n))
private def addr (x : EvmStmt) := eAdd (c regs) (eMul (c 160) x)
private def operand (off : Nat) :=
  eAdd (c regs) (eAnd (eShr (g instruction) (c (211+off))) (c 0x3ffe0))

-- Pack four little-endian u64 limbs in one swap, then the fifth.
private def encode : EvmStmt := seqList [
  put stop (addr (g instruction)),
  (List.range 4).foldl (fun acc j =>
    eOr acc (eShl (eMload (eAdd (g stop) (c (32*j)))) (c (192-64*j)))) (c 0),
  RowScalar.swapLanes, g next, op 0x52,
  eMload (eAdd (g stop) (c 128)), RowScalar.swapLanes, c 192, op 0x1b,
  eAdd (g next) (c 32), op 0x52]

-- Keep the register schedule and calldata ABI common to wire-native
-- and internally converted arithmetic. Both boundaries use wire limbs.
def runPageWith (setup load beforeGather store : EvmStmt) (product : Nat) := seqList [
  require (eIsZero eCallvalue) "InvalidPage()",
  put gather (eAdd (c 12) (eMul (u16 (c 6)) (c 5))),
  put inputStart (eAdd (g gather) (eMul (u16 (c 8)) (c 2))),
  require (eLe (u16 (c 8)) (c 2800)) "InvalidPage()",
  require (eLe (u16 (c 10)) (u16 (c 4))) "InvalidPage()",
  require (eEq eCalldataSize (eAdd (g inputStart) (eMul (u16 (c 4)) (c 40)))) "InvalidPage()",
  setup, put next (c regs), put vLDOFF (g inputStart),
  put stop (eAdd (g inputStart) (eMul (u16 (c 10)) (c 40))),
  whileDo (eLt (g vLDOFF) (g stop)) (seqList [
    load, mcopy (g next) (c mEA) (c 160), inc next 160]),
  put cursor (c 12),
  whileDo (eLt (g cursor) (g gather)) (seqList [
    put instruction (eCalldataLoad (g cursor)), inc cursor 5,
    mcopy (c mEA) (operand 26) (c 160),
    mcopy (c mEB) (operand 13) (c 160),
    ifThenElse (eShr (g instruction) (c 255)) (.callFn product)
      (seqList ((List.range 5).map fun j =>
        put (mER+32*j) (eXor (g (mEA+32*j)) (g (mEB+32*j))))),
    mcopy (operand 0) (c mER) (c 160)]),
  beforeGather, put next (c output),
  whileDo (eLt (g cursor) (g inputStart)) (seqList [
    put instruction (u16 (g cursor)), inc cursor 2,
    ifThenElse (eShr (g instruction) (c 15))
      (calldataCopy (g next) (eAdd (g inputStart)
        (eMul (eAnd (g instruction) (c 32767)) (c 40))) (c 40)) store,
    inc next 40]),
  eSub (g next) (c output), c output, .halt .returnOp]

private def runPage :=
  runPageWith (.callFn fnInit) (RowScalar.loadExt mEA) (seqList []) encode fnExtMul

-- The 571 padded sends occur only in the final residual. Read them
-- directly from the authenticated proof prefix and accumulate the products.
private def sends : List (Nat × Nat × Nat) :=
  [(0,32,57), (57,2320,39), (96,3888,1), (98,3928,1),
   (99,4032,40), (139,5672,342), (481,19384,39)] ++
  (List.range 6).flatMap (fun i =>
    [(520+3*i,20952+40*i,1), (522+3*i,21192+40*i,1)]) ++
  [(538,21744,40)]

private def dotSpan : EvmFn := {
  name := "_dotSpan"
  body := whileDo (eLt (g cursor) (g stop)) (seqList [
    put vLDOFF (g cursor), RowScalar.loadExt mEA, inc cursor 40,
    put vLDOFF (g next), RowScalar.loadExt mEB, inc next 40,
    RowProduct.dotTerm])
}

private def residual := seqList [
  require (eIsZero eCallvalue) "InvalidResidual()",
  require (eEq eCalldataSize (c (4+23160+23344))) "InvalidResidual()",
  .callFn fnInit, RowProduct.dotInit,
  seqList (sends.map fun (slot,off,count) => seqList [
    put cursor (c (44+40*slot)), put stop (c (44+40*(slot+count))),
    put next (c (4+23160+off)), .callFn RowProduct.fns.size]),
  RowProduct.dotFinish,
  put vLDOFF (c 4), RowScalar.loadExt mEA,
  seqList ((List.range 5).map fun j => seqList [
    put vBX (eXor (g (mEA+32*j)) (g (mER+32*j))), .callFn fnBswap,
    put (output+8*j) (eShl (g vBY) (c 192))]),
  c 40, c output, .halt .returnOp]

def prog : EvmProg := {
  fns := RowProduct.fns.push dotSpan
  main := selectorDispatch [("rowPage()",runPage), ("rowResidual()",residual)] (revertErr "InvalidPage()")
}
#guard match prog.compile with | .ok code => code.size ≤ maxCodeSize | .error _ => false

theorem prog_refines (code : ByteArray) (hComp : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit prog code hComp ctx hCode s hEmpty

#assert_std_axioms prog_refines

end Dreggference.Evm.RowPage
