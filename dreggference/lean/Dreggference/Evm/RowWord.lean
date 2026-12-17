-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.RowScalar

/-!
Contract the fixed JSP2 word matrices. The serialized program is generated
from the Lean circuit descriptor by `PanZk.Pool.Jsp2Plan` (panzk `jsp2-plan-emit`).
Its hash is fixed here. No witness selects an instruction or register.
Input is the 264 transcript pairs followed by the 23078-byte program.
Output is const_sum and w_rho, each five ABI words. Arithmetic only.
-/
namespace Dreggference.Evm.RowWord
set_option autoImplicit false
open Dreggference.Evm EvmDsl Zku1
private def c := pushNat
private def g (a : Nat) := eMload (c a)
private def put (a : Nat) := mstore (c a)
private def plus (a : EvmStmt) (n : Nat) := eAdd a (c n)
private def inc (a n : Nat) := put a (plus (g a) n)
private def cp (to src : EvmStmt) := mcopy to src (c 160)
private def limbs (f : Nat → EvmStmt) := seqList ((List.range 5).map fun j => f (32*j))
private def base := 0x4000
private def reg (i : Nat) := base+160*i
private def cursor := 0x3000
private def destination := 0x3020
private def instruction := 0x3040
private def half := 0x3060
private def left := 0x3080
private def endAt := 0x30a0
private def source := 0x30c0
private def done := 0x30e0
private def planStart := 4+264*64
private def planLen := 23078
private def codeHash := 0x37657c485fff709e5168585ff3f133c5cf9fefe52d046ed36a10e515d6e4b41e
private def fieldAddr (word : EvmStmt) := plus (eMul (eAnd word (c 32767)) (c 160)) base

private def expand (frame first count dst : Nat) := seqList [
  put vLDOFF (c (4+64*frame+64*first)), put endAt (c (4+64*frame+64*(first+count))),
  put (reg dst) (c 1), put half (c 160),
  whileDo (eLt (g vLDOFF) (g endAt)) (seqList [
    RowScalar.loadExt mEA, inc vLDOFF 24, put left (c (reg dst)),
    whileDo (eLt (g left) (plus (g half) (reg dst))) (seqList [
      cp (c mEB) (g left), .callFn fnExtMul,
      cp (eAdd (g left) (g half)) (c mER),
      limbs (fun j => mstore (plus (g left) j) (eXor (g (mEB+j)) (g (mER+j)))), inc left 160]),
    put half (eShl (g half) (c 1))])]

private def readIndex : EvmStmt := seqList [
  put instruction (eShr (eCalldataLoad (g cursor)) (c 240)), inc cursor 2,
  put instruction (eOr (eShl (eAnd (g instruction) (c 255)) (c 8))
    (eShr (g instruction) (c 8)))]

private def sum : EvmFn := {
  name := "_word_sum"
  body := seqList [
    limbs (fun j => put (mMSG+j) (c 0)), put done (c 0),
    whileDo (eIsZero (g done)) (seqList [
      readIndex, put done (eShr (g instruction) (c 15)),
      put source (fieldAddr (g instruction)),
      limbs fun j => put (mMSG+j) (eXor (g (mMSG+j)) (eMload (plus (g source) j)))])]
}

private def runWord := seqList [
  require (eIsZero eCallvalue) "InvalidRowWord()",
  require (eEq eCalldataSize (c (planStart+planLen))) "InvalidRowWord()",
  calldataCopy (c base) (c planStart) (c planLen),
  require (eEq (eKeccakMem (c base) (c planLen)) (c codeHash)) "InvalidRowWord()",
  -- Clear the temporary program copy before using the register file.
  put cursor (c base),
  whileDo (eLt (g cursor) (c (base+planLen))) (seqList [mstore (g cursor) (c 0),inc cursor 32]),
  .callFn fnInit, put vLDOFF (c (4+30*64)), RowScalar.loadExt mEA,
  cp (c (reg 6)) (c mEA), put (reg 7) (c 1),
  expand 12 0 6 8, expand 31 0 6 72, expand 12 6 6 136,
  expand 12 12 6 200, expand 31 12 7 264,
  expand 12 6 3 392, expand 31 6 3 400,
  expand 12 9 3 408, expand 31 9 3 416,
  expand 12 0 3 424, expand 31 0 3 432,
  expand 12 3 3 440, expand 31 3 3 448,
  put cursor (c planStart),
  whileDo (eLt (g cursor) eCalldataSize) (seqList [
    readIndex, put destination (g instruction),
    .callFn RowProduct.fns.size, cp (c mEA) (c mMSG),
    .callFn RowProduct.fns.size, cp (c mEB) (c mMSG), .callFn fnExtMul,
    put source (fieldAddr (g destination)),
    ifThenElse (eShr (g destination) (c 15)) (cp (g source) (c mER))
      (limbs fun j => mstore (plus (g source) j)
        (eXor (g (mER+j)) (eMload (plus (g source) j))))]),
  c 320, c (reg 1), .halt .returnOp]

def prog : EvmProg := {
  fns := RowProduct.fns.push sum
  main := selectorDispatch [("rowWord()",runWord)] (revertErr "InvalidRowWord()")
}

#guard match prog.compile with | .ok code => code.size ≤ maxCodeSize | .error _ => false

theorem prog_refines (code : ByteArray) (hComp : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit prog code hComp ctx hCode s hEmpty
#assert_std_axioms prog_refines
end Dreggference.Evm.RowWord
