-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.CompileSound
import Dsig.Tactics.StdAxioms

/-!
Each immutable root binds eight verified wiring evaluations. A width-16
certificate publishes two roots, keeping each opening identical in size. A read
authenticates a 1456-byte raw input with its two answers, an index and
three sibling hashes. No coins, vault permissions or reservations are
stored here. Read-only results can be used after any other row goes stale.
-/
namespace Dreggference.Evm.P3WiringBook
open Dreggference.Evm EvmDsl
set_option autoImplicit false
private def c := pushNat
private def g (a : Nat) := eMload (c a)
private def put (a : Nat) := mstore (c a)
private def cd (a : Nat) := eCalldataLoad (c a)
private def need (p : EvmStmt) := require p "InvalidWiringBook()"
private def mem := 0x1000
private def tree := 0x600
private def publish (axis : Nat) (wide : Bool) :=
  let layer := fun (n : Nat) => seqList ((List.range n).map fun i =>
    put (tree+32*i) (eKeccakMem (c (tree+64*i)) (c 64)))
  let n := if wide then 16 else 8
  let levels := if wide then 4 else 3
  let store := fun i => seqList [
    sstoreMap (g (tree+32*i)) 0 (c 1),
    emitEvent "WiringPublished(bytes32)" [g (tree+32*i)] []]
  seqList [
    need (eEq eCalldataSize (c (1520*n+47*32*levels))),
    calldataCopy (c mem) (c 0) eCalldataSize,
    c 32,c 0x400,eCalldataSize,c mem,c axis,eGas,.prim (.coreOp 0xfa),need .skip,
    need (eEq eReturndataSize (c 32)),need (eEq (g 0x400) (c 1)),
    seqList ((List.range n).map fun i =>
      put (tree+i*32) (eKeccakMem (c (mem+i*1520)) (c 1520))),
    layer (n/2),layer (n/4),layer (n/8), store 0,
    if wide then seqList [store 1,returnWords [g tree,g (tree+32)]]
    else returnWords [g tree]]

-- Leaf (1520 B) and branch (64 B) hash domains are disjoint by length.
private def lookup :=
  let step (i : Nat) :=
    let sibling := cd (1552+32*i)
    seqList [
      ifThenElse (eAnd (cd 1520) (c (2^i)))
        (seqList [put (tree+32) (g tree),put tree sibling])
        (put (tree+32) sibling),
      put tree (eKeccakMem (c tree) (c 64))]
  seqList [
    need (eLt (cd 1520) (c 8)),
    calldataCopy (c mem) (c 0) (c 1520),
    put tree (eKeccakMem (c mem) (c 1520)),
    step 0,step 1,step 2,need (eSloadMap (g tree) 0),
    returnWords [cd 1456,cd 1488]]

def prog (axis : Nat) (wide : Bool) : EvmProg := {
  fns := #[]
  main := seqList [
    need (eIsZero eCallvalue), need (eEq eChainId (c 31337)),
    ifThenElse (eEq eCalldataSize (c 1648)) lookup (publish axis wide)] }

theorem prog_refines (a : Nat) (w : Bool) (code : ByteArray) (hc : (prog a w).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,s⟩) ((prog a w).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty
#assert_std_axioms prog_refines
end Dreggference.Evm.P3WiringBook
