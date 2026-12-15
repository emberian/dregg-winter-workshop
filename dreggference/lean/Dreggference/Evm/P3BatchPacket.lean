-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.CompileSound
import Dsig.Tactics.StdAxioms

/-!
Public-data preprocessing for a future batched arithmetic certificate.
Derives both transcripts and authenticates all three query trees.
The returned obligation is NOT a proof decision or a vault receipt.
It leaves gate/wiring equations, tensor closure, STIR folds and terminal
polynomial checks outstanding. No method can authorize a payment.
-/
namespace Dreggference.Evm.P3BatchPacket
set_option autoImplicit false
open Dreggference.Evm EvmDsl

private def c := pushNat
private def g (p : Nat) := eMload (c p)
private def put (p : Nat) := mstore (c p)
private def need (p : EvmStmt) := require p "InvalidBatchPacket()"
private def copy (d s n : Nat) := calldataCopy (c d) (c s) (c n)
private def move (d s n : Nat) := mcopy (c d) (c s) (c n)
private def state := 0x1000
private def j := 0x200
private def pos := 0x220
private def len := 0x240
private def work := 0x4000
private def tape := 0x1800
private def point := 0x2200
private def coins := 0x2800
private def packet := 0x2e00
private def loop (n : Nat) (body : List EvmStmt) := seqList [
  put j (c 0),whileDo (eLt (g j) (c n)) (seqList (body++[put j (eAdd (g j) (c 1))]))]
private def absorb := seqList [
  calldataCopy (c (state+32)) (g pos) (g len),
  put state (eKeccakMem (c state) (eAdd (c 32) (g len))),
  put pos (eAdd (g pos) (g len))]
private def save (base stride : Nat) :=
  mcopy (eAdd (c base) (eMul (g j) (c stride))) (c state) (c 24)
private def call (addr : Nat) (bytes : EvmStmt) (out size : Nat) := seqList [
  c size,c out,bytes,c work,c addr,eGas,.prim (.coreOp 0xfa),
  need .skip,need (eEq eReturndataSize (c size))]

def prog (vk rate transcript merkle : Nat) : EvmProg :=
  let n0 := if rate==5 then 43 else 27
  let n1 := if rate==5 then 31 else 22
  let n2 := if rate==5 then 22 else 17
  let indices := 4*(n0+n1+n2)
  let row0 := 352+2840+3256+3624
  let rows := 128*n0+384*(n1+n2)
  let paths := row0+rows
  let tree1 := work+32+128*n0+4*n0
  let tree2 := tree1+32+384*n1+4*n1
  let endRows := tree2+32+384*n2+4*n2
  let trailing := eSub eCalldataSize (c paths)
  {fns := #[]
   main := seqList [
    need (eIsZero eCallvalue),
    need (c (if rate==5 || rate==8 then 1 else 0)),
    need (eGe eCalldataSize (c paths)),
    need (eLe eCalldataSize (c (paths+32*(n0*(rate+13)+n1*(rate+11)+n2*(rate+10))))),
    -- Domain binds format, verification key and exact packet bytes.
    put work (c vk),calldataCopy (c (work+32)) (c 0) eCalldataSize,
    put packet (eKeccakMem (c work) (eAdd (c 32) eCalldataSize)),
    put state (c vk),copy (state+32) 0 384,put state (eKeccakMem (c state) (c 416)),
    loop 22 [put state (eKeccakMem (c state) (c 32)),save tape 24],
    put pos (c 384),
    loop 22 [
      put len (eAdd (c 72) (eMul (eIsZero (g j)) (c 48))),absorb,save (tape+528) 24],
    put len (c 72),absorb,move (tape+1056) state 24,
    put state (eKeccakMem (c state) (c 32)),move (tape+1080) state 24,
    put len (c 24),absorb,move point state 24,
    put len (c 48),
    loop 22 [absorb,mcopy (eSub (c (point+528)) (eMul (g j) (c 24))) (c state) (c 24)],
    need (eEq (g pos) (c 3168)),
    copy work 352 32,move (work+32) point 552,copy (work+584) 3192 3256,
    call transcript (c 3840) coins (768+indices),
    copy work 352 32,copy (work+32) row0 (128*n0),
    move (work+32+128*n0) (coins+768) (4*n0),
    copy tree1 (3192+1752) 32,copy (tree1+32) (row0+128*n0) (384*n1),
    move (tree1+32+384*n1) (coins+768+4*n0) (4*n1),
    copy tree2 (3192+2000) 32,copy (tree2+32) (row0+128*n0+384*n1) (384*n2),
    move (tree2+32+384*n2) (coins+768+4*(n0+n1)) (4*n2),
    calldataCopy (c endRows) (c paths) trailing,
    call merkle (eAdd (c (endRows-work)) trailing) 0x260 32,
    need (eEq (g 0x260) (c 1)),
    -- Explicit typed boundary, no acceptance boolean.
    put work (c vk),put (work+32) (g packet),
    move (work+64) tape 1104,move (work+1168) point 552,
    move (work+1720) coins (768+indices),
    c (2488+indices),c work,.halt .returnOp]}

theorem prog_refines (vk rate transcript merkle : Nat) (code : ByteArray)
    (hc : (prog vk rate transcript merkle).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,s⟩) ((prog vk rate transcript merkle).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines
end Dreggference.Evm.P3BatchPacket
