-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.RowScalar
import Dreggference.Evm.RowSlotData

/-!
Fixed Quarter reverse sumchecks. Calldata after rowSlots() consists of
264 transcript pairs, seven opened product values and eleven external
terminal coefficients. All operands and output addresses are part of the
compiled verifier. The public matrix evaluations still require verification.
-/
namespace Dreggference.Evm.RowSlots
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
private def codeStart := 0x4000
private def gather := codeStart+opBytes
private def output := 0x6000
private def regs := 0xC000

private def addr (x : EvmStmt) :=
  eAdd (c regs) (eMul (c 160) (eAnd x (c 4095)))
private def literal (base : Nat) (data : List Nat) :=
  seqList (data.zipIdx.map fun (w,i) => put (base+32*i) (c w))

private def read (start count stride : Nat) := seqList [
  put vLDOFF (c start), put stop (c (start+count*stride)),
  whileDo (eLt (g vLDOFF) (g stop)) (seqList [
    RowScalar.loadExt mEA, mcopy (g next) (c mEA) (c 160), inc next 160,
    inc vLDOFF (stride-40)])]

private def runSlots : EvmStmt := seqList [
  require (eIsZero eCallvalue) "InvalidSlots()",
  require (eEq eCalldataSize (c (4+264*64+18*40))) "InvalidSlots()",
  .callFn fnInit,
  -- Constants 1,2,3,1/3,1/6 in the low GF64 limb.
  put regs (c 1), put (regs+160) (c 2), put (regs+320) (c 3),
  put (regs+480) (c 0xfffffffffffffff6), put (regs+640) (c 0x7ffffffffffffffb),
  put next (c (regs+800)),
  read 4 264 64, read (4+78*64+11*40) 8 40, read (4+264*64) 18 40,
  require (eEq (g next) (c (regs+inputCount*160))) "InvalidSlots()",
  literal codeStart ops, literal gather indices, put cursor (c codeStart),
  whileDo (eLt (g cursor) (c gather)) (seqList [
    put instruction (eShr (eMload (g cursor)) (c 224)), inc cursor 4,
    mcopy (c mEA) (addr (eShr (g instruction) (c 12))) (c 160),
    mcopy (c mEB) (addr (g instruction)) (c 160),
    ifThenElse (eShr (g instruction) (c 24)) (.callFn fnExtMul)
      (seqList ((List.range 5).map fun j =>
        put (mER+32*j) (eXor (g (mEA+32*j)) (g (mEB+32*j))))),
    mcopy (g next) (c mER) (c 160), inc next 160]),
  put next (c output),
  whileDo (eLt (g cursor) (c (gather+578*2))) (seqList [
    put instruction (addr (eShr (eMload (g cursor)) (c 240))), inc cursor 2,
    seqList ((List.range 5).map fun j => seqList [
      put vBX (eMload (eAdd (g instruction) (c (32*j)))), .callFn fnBswap,
      mstore (g next) (eShl (g vBY) (c 192)), inc next 8])]),
  c (578*40), c output, .halt .returnOp]

def prog : EvmProg := {
  fns := RowProduct.fns
  main := selectorDispatch [("rowSlots()",runSlots)] (revertErr "InvalidSlots()")
}
#guard match prog.compile with | .ok code => code.size ≤ maxCodeSize | .error _ => false

theorem prog_refines (code : ByteArray) (hComp : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit prog code hComp ctx hCode s hEmpty

#assert_std_axioms prog_refines

end Dreggference.Evm.RowSlots
