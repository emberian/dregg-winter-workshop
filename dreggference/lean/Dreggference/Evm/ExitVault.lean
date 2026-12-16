-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.DreggFiVaultHelpers
import Dreggference.Evm.CompileSound
import Dsig.Tactics.StdAxioms

/-! Local ETH-only Exit1 pool. Raw inputs: 64 bytes owner||salt to fund,
32 bytes for a nullifier query, no bytes for status, or request||proof.
The only spend operation consumes one note in full. -/
namespace Dreggference.Evm.ExitVault
set_option autoImplicit false
open Dreggference.Evm EvmDsl
private def c := pushNat
private def op (n : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat n))
private def m (i : Nat) := eMload (c i)
private def put (i : Nat) := mstore (c i)
private def cd (i : Nat) := eCalldataLoad (c i)
private def slot (i : Nat) := eSload (c i)
private def need (p : EvmStmt) := require p "InvalidExit()"
private def reverseWord (x : EvmStmt) := seqList ([x] ++ ([8,16,32,64,128].flatMap fun d =>
  let mask := c ((2^256-1)/(2^d+1))
  [op 0x80, mask, op 0x16, c d, op 0x1b, op 0x90,
   c d, op 0x1c, mask, op 0x16, op 0x17]))

-- Storage: 0 count, 1 liability, 2 latest root, 3 known roots, 4 spent,
-- 16..79 the unfinished four-child node at each height.
private def insert : EvmStmt :=
  let cur := 0x200
  let idx := 0x220
  let empty := 0x240
  let level := 0x260
  let pos := 0x280
  let children := 0x300
  let key := fun i => eAdd (m level) i
  let child := fun i =>
    let dst := children+32*i
    ifThenElse (eLt (c i) (m pos))
      (put dst (eSload (key (c i))))
      (ifThenElse (eEq (c i) (m pos)) (put dst (m cur)) (put dst (m empty)))
  seqList [
    need eCallvalue, need (eLt eCallvalue (c (2^128))), need (eLt (slot 0) (c (2^32))),
    put cur (eKeccakPacked [.ascii "EXIT/CMT", .b32 (c 0),
      .u128 (eShr (reverseWord eCallvalue) (c 128)), .b32 (cd 0), .b32 (cd 32)]),
    put idx (slot 0), put empty (c 0), put level (c 16),
    emitEvent "Funded(uint256,bytes32)" [m idx,m cur] [],
    whileDo (eLt (m level) (c 80)) (seqList [
      put pos (eAnd (m idx) (c 3)),
      seqList ((List.range 4).map child),
      whenDo (eLt (m pos) (c 3)) (sstore (key (m pos)) (m cur)),
      put cur (eKeccakMem (c children) (c 128)),
      seqList ((List.range 4).map fun i => put (children+32*i) (m empty)),
      put empty (eKeccakMem (c children) (c 128)),
      put idx (eShr (m idx) (c 2)), put level (eAdd (m level) (c 4))]),
    sstore (c 0) (eAdd (slot 0) (c 1)), sstore (c 1) (eAdd (slot 1) eCallvalue),
    sstore (c 2) (m cur), sstoreMap (m cur) 3 (c 1), returnWords [m cur]]

private def withdraw (air pcs : Nat) : EvmStmt :=
  let amount := 0x200
  let recipient := 0x220
  let work := 0x800
  let proofStart := 168+2600
  let tail := eSub eCalldataSize (c proofStart)
  seqList [
    need (eGe eCalldataSize (c proofStart)), need (eLe eCalldataSize (c 131072)),
    need (eEq (cd 0) (eKeccakPacked [.ascii "EXIT/EVM",.u64 (c (0x697a <<< 48)),.addr eAddress])),
    need (eSloadMap (cd 32) 3), need (cd 64), need (eIsZero (eSloadMap (cd 64) 4)),
    need (eIsZero (cd 96)), put amount (reverseWord (eShr (cd 128) (c 128))),
    put amount (eShr (m amount) (c 128)), need (m amount), need (eLe (m amount) (slot 1)),
    put recipient (eShr (cd 144) (c 96)), need (m recipient),
    need (eIsZero (eShr (cd 164) (c 224))),
    calldataCopy (c work) (c 0) (c proofStart),
    need (eStaticCall eGas (c air) (c work) (c proofStart) (c work) (c 560)),
    need (eEq eReturndataSize (c 560)),
    calldataCopy (c (work+560)) (c proofStart) tail,
    calldataCopy (eAdd (c (work+560)) tail) (c 0) (c 168),
    need (eStaticCall eGas (c pcs) (c work) (eAdd (c 728) tail) (c work) (c 32)),
    need (eEq eReturndataSize (c 32)), need (eEq (m work) (c 1)),
    sstoreMap (cd 64) 4 (c 1), sstore (c 1) (eSub (slot 1) (m amount)),
    need (eCall eGas (m recipient) (m amount) (c 0) (c 0) (c 0) (c 0)),
    emitEvent "Paid(bytes32,address,uint128)" [cd 64,m recipient] [m amount], stopOk]

def prog (air pcs : Nat) : EvmProg := {
  fns := #[]
  main := seqList [
    need (eEq eChainId (c 31337)),
    whenDo (eEq eCalldataSize (c 64)) insert,
    need (eIsZero eCallvalue),
    whenDo (eIsZero eCalldataSize) (returnWords [slot 0,slot 1,slot 2]),
    whenDo (eEq eCalldataSize (c 32)) (returnWords [eSloadMap (cd 0) 4]),
    withdraw air pcs] }

theorem prog_refines (air pcs : Nat) (code : ByteArray)
    (hc : (prog air pcs).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((prog air pcs).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty
#assert_std_axioms prog_refines
end Dreggference.Evm.ExitVault
