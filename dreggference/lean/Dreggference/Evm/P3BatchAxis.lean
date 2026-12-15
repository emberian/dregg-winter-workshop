-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3Wide

/-!
Batch only the ordinary public wiring polynomial of independent DirectP3Lab
packets. The caller still owes authenticated inputs and use of the answers
in the full child equations. No child or vault decision is made here.

Each row contains a raw 1456-byte input, then the claimed packed constant
and matrix answers. Bind all rows before scalarization or row weighting.
Each round supplies coefficients 0..46. The prefix of the random weight
is divided out symbolically, hence g(0) + rho_i*g(1) = previous and the
next claim is g(r). No division and no extra degree for a selector.
-/
namespace Dreggference.Evm.P3BatchAxis
open Dreggference.Evm EvmDsl
set_option autoImplicit false
private def c := pushNat
private def g (i : Nat) := eMload (c i)
private def put (i : Nat) := mstore (c i)
private def op (n : UInt8) := EvmStmt.prim (.coreOp n)
private def need (x : EvmStmt) := unlessDo x (seqList [c 0,c 0,.halt .revertOp])
private def times := P3Wide.times
private def state := 0x1000
private def data := 0x2000
private def tab := 0x10000
private def beta := 0x400
private def rho := 0x500
private def claim := 0x600
private def coin := 0x620
private def src := 0x640
private def dst := 0x660
private def stop := 0x680
private def acc := 0x6a0
private def linear := 0x6c0
private def buf := 0x800
private def stride := 91*32
private def step (base n : Nat) := put base (eAdd (g base) (c n))
private def canonical (x : EvmStmt) :=
  need (eIsZero (eAnd x (c (192*P3Wide.mask))))
private def invoke (addr off len out size : EvmStmt) := seqList [
  size,out,len,off,addr,eGas,op 0xfa,need .skip,need (eEq eReturndataSize size)]
private def project (addr n : Nat) :=
  let first := eCalldataLoad (eAdd (g src) (c 1456))
  let second := eCalldataLoad (eAdd (g src) (c 1488))
  seqList [
    put src (c 0),put dst (c data),
    whileDo (eLt (g src) (c (n*1520))) (seqList [
      calldataCopy (c buf) (g src) (c 1456),
      invoke (c addr) (c buf) (c 1456) (g dst) (c 2880),
      canonical first,canonical second,
      mstore (eAdd (g dst) (c 2880)) (eXor second (times (g beta) first)),
      step src 1520,step dst stride])]

private def round (i n : Nat) :=
  let value := eMload (g src)
  let low := eMload (g src)
  let high := eMload (eAdd (g src) (c stride))
  seqList [
    calldataCopy (c (state+32)) (c (1520*n+i*47*32)) (c (47*32)),
    put state (eKeccakMem (c state) (c (48*32))),
    put coin (P3Wide.readMem tab (c state)),
    put src (c (state+47*32)),put acc (c 0),put linear (c 0),
    whileDo (eGt (g src) (c state)) (seqList [
      canonical value,put linear (eXor (g linear) value),
      put acc (eXor value (times (g coin) (g acc))),
      put src (eSub (g src) (c 32))]),
    need (eEq (g claim) (eXor (g (state+32)) (times (g (rho+32*i)) (g linear)))),
    put claim (g acc),put src (c data),put dst (c data),
    whileDo (eLt (g src) (c (data+stride*(n >>> i)))) (seqList [
      put stop (eAdd (g src) (c stride)),
      whileDo (eLt (g src) (g stop)) (seqList [
        mstore (g dst) (eXor low (times (g coin) (eXor low high))),
        step dst 32,step src 32]),
      step src stride])]

def prog (layers digest prep terminal : Nat) : EvmProg :=
  let n := 2^layers
  {fns := P3Wide.fns
   main := if layers < 1 || layers > 4 then revertErr "UnsupportedCount()" else seqList [
     need (eIsZero eCallvalue),need (eEq eCalldataSize (c (n*1520+layers*47*32))),
     P3Wide.init tab,
     put data (c (bytesToNatBE (asciiBytes "DWW/P3/axis/v1"))),
     put (data+32) (c digest),put (data+64) (c n),
     calldataCopy (c (data+96)) (c 0) (c (n*1520)),
     put state (eKeccakMem (c data) (c (96+n*1520))),
     put beta (P3Wide.readMem tab (c state)),
     seqList ((List.range layers).map fun i => seqList [
       put state (eKeccakMem (c state) (c 32)),
       put (rho+32*i) (P3Wide.readMem tab (c state))]),
     project prep n, put claim (c 0),
     seqList ((List.range layers).map fun i => round i n),
     invoke (c terminal) (c data) (c 2880) (c buf) (c 64),
     need (eEq (g claim) (eXor (g (data+2880))
       (eXor (g (buf+32)) (times (g beta) (g buf))))),
     returnWords [c 1]]}

-- Same ordered raw inputs and claimed answers, checked by repeat
-- evaluation inside one transaction. This control shares warm accesses.
def repeated (n direct : Nat) : EvmProg := {
  fns := #[]
  main := seqList [
    need (eIsZero eCallvalue),need (eEq eCalldataSize (c (n*1520))),
    put src (c 0),
    whileDo (eLt (g src) eCalldataSize) (seqList [
      calldataCopy (c buf) (g src) (c 1456),
      invoke (c direct) (c buf) (c 1456) (c buf) (c 64),
      need (eEq (g buf) (eCalldataLoad (eAdd (g src) (c 1456)))),
      need (eEq (g (buf+32)) (eCalldataLoad (eAdd (g src) (c 1488)))),
      step src 1520]),
    returnWords [c 1]] }

theorem prog_refines (l d p t : Nat) (code : ByteArray)
    (hc : (prog l d p t).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,s⟩) ((prog l d p t).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty
#assert_std_axioms prog_refines
end Dreggference.Evm.P3BatchAxis
