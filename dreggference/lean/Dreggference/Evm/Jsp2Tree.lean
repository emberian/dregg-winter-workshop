-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Zku1SemVmVerifier

/-!
# Merged opening of the depth-16 JSP2 small/quarter binary tree

`binVerifyJsp2Tree(bytes)` checks the addressed TurboSHAKE256 Merkle opening for tree 0,
height 17, with 1..58 distinct queries. Its argument is the 48-byte root, a big-endian
uint256 count, sorted records (big-endian uint256 index, 512 wire bytes), then the 48-byte
siblings in `dsig_binfield::merkle::bin_root_from_opening` order. A malformed opening
reverts. A well-framed opening returns the equality of all six root lanes.

This measures just the tree check. The caller supplies both root and query indices. There
is no receipt entry point, transcript, sampling, polynomial check or statement binding.
-/

namespace Dreggference.Evm.Jsp2Tree

set_option autoImplicit false
open Dreggference.Evm EvmDsl Zku1

private def height := 17
private def maxQueries := 58
private def recordSize := 32 + 512
private def dataStart := 68 -- selector, offset, length
private def firstRecord := dataStart + 48 + 32

-- Above Zku1's hash scratch, each row holds an index followed by six unpacked u64 lanes.
private def rows := 0x6200
private def stride := 7 * 32
private def stopPtr := 0x6000
private def readPtr := 0x6020
private def writePtr := 0x6040
private def cdPtr := 0x6060
private def cdEnd := 0x6080
private def level := 0x60a0

private def loadAt (a : Nat) := eMload (pushNat a)
private def put (a : Nat) (x : EvmStmt) := mstore (pushNat a) x
private def plus (x : EvmStmt) (n : Nat) := eAdd x (pushNat n)
private def advance (a n : Nat) := put a (plus (loadAt a) n)
private def check (cond : EvmStmt) := require cond "InvalidOpening()"
private def copyDigest (dst src : EvmStmt) := mcopy dst src (pushNat 192)

private def appendRow : EvmStmt := seqList [
  mstore (loadAt writePtr) (loadAt vCIDX),
  copyDigest (plus (loadAt writePtr) 32) (pushNat mDIG),
  advance writePtr stride]

private def leaves : EvmStmt := seqList [
  put vCT (pushNat 0), put vL0 (pushNat 512),
  put writePtr (pushNat rows), put cdPtr (pushNat firstRecord),
  whileDo (eLt (loadAt writePtr) (loadAt stopPtr)) (seqList [
    whenDo (eGt (loadAt writePtr) (pushNat rows))
      (check (eGt (eCalldataLoad (loadAt cdPtr)) (loadAt vCIDX))),
    put vCIDX (eCalldataLoad (loadAt cdPtr)),
    check (eLt (loadAt vCIDX) (pushNat (2 ^ height))),
    put vP0 (plus (loadAt cdPtr) 32), leafHash, appendRow, advance cdPtr recordSize])]

/-- Consume one or two rows per parent. Strict order implies a paired row is always
the right child. Otherwise the low bit selects the side of the missing sibling. -/
private def children : EvmStmt := seqList [
  put vCIDX (eMload (loadAt readPtr)),
  copyDigest (pushNat mCUR) (plus (loadAt readPtr) 32),
  advance readPtr stride,
  ifThenElse (eAnd (eLt (loadAt readPtr) (loadAt stopPtr))
    (eEq (eMload (loadAt readPtr)) (eXor (loadAt vCIDX) (pushNat 1))))
    (seqList [
      copyDigest (pushNat mHW) (pushNat mCUR),
      copyDigest (pushNat (mHW + 192)) (plus (loadAt readPtr) 32),
      advance readPtr stride])
    (seqList [
      check (eLe (plus (loadAt cdPtr) 48) (loadAt cdEnd)),
      ldDigest (loadAt cdPtr) mDIG, advance cdPtr 48,
      ifThenElse (eAnd (loadAt vCIDX) (pushNat 1))
        (seqList [copyDigest (pushNat mHW) (pushNat mDIG),
          copyDigest (pushNat (mHW + 192)) (pushNat mCUR)])
        (seqList [copyDigest (pushNat mHW) (pushNat mCUR),
          copyDigest (pushNat (mHW + 192)) (pushNat mDIG)])])]

/-- Compact each level in place. Each write follows at least one read, so the next
unread child remains intact even when every node needs an external sibling. -/
private def climb : EvmStmt := seqList [
  put level (pushNat 1), put vHN (pushNat 15), put vHDOM (pushNat 0x1B),
  put (mHW + 32 * 12) (pushNat 0),
  whileDo (eLe (loadAt level) (pushNat height)) (seqList [
    put (mHW + 32 * 13) (loadAt level),
    put readPtr (pushNat rows), put writePtr (pushNat rows),
    whileDo (eLt (loadAt readPtr) (loadAt stopPtr)) (seqList [
      children,
      put vCIDX (eShr (loadAt vCIDX) (pushNat 1)),
      put (mHW + 32 * 14) (loadAt vCIDX),
      .callFn fnSponge, appendRow]),
    put stopPtr (loadAt writePtr), advance level 1])]

private def verify : EvmStmt :=
  let count := eCalldataLoad (pushNat (dataStart + 48))
  let len := eCalldataLoad (pushNat 36)
  let recordsEnd := eAdd (pushNat firstRecord) (eMul count (pushNat recordSize))
  seqList [
    check (eIsZero eCallvalue),
    check (eEq (eCalldataLoad (pushNat 4)) (pushNat 32)),
    check (eLe len (pushNat (80 + maxQueries * (recordSize + height * 48)))),
    put cdEnd (plus len dataStart),
    check (eLe (loadAt cdEnd) eCalldataSize),
    check (eAnd (eGt count (pushNat 0)) (eLe count (pushNat maxQueries))),
    check (eLe recordsEnd (loadAt cdEnd)),
    check (eIsZero (eMod (eSub (loadAt cdEnd) recordsEnd) (pushNat 48))),
    put stopPtr (eAdd (pushNat rows) (eMul count (pushNat stride))),
    .callFn fnInit, leaves, climb,
    check (eEq (loadAt cdPtr) (loadAt cdEnd)),
    check (eEq (loadAt stopPtr) (pushNat (rows + stride))),
    ldDigest (pushNat dataStart) mHW,
    put mOUT ((List.range 6).foldl (fun acc i =>
      eAnd acc (eEq (loadAt (mHW + 32 * i)) (loadAt (rows + 32 + 32 * i)))) (pushNat 1)),
    pushNat 32, pushNat mOUT, .halt .returnOp]

/-- Retain Zku1's function indices through the little-endian loader. Only the new
merged opening selector is exported. -/
def prog : EvmProg := {
  fns := zku1Prog.fns.extract 0 (fnLdLe + 1)
  main := selectorDispatch [("binVerifyJsp2Tree(bytes)", verify)] (revertErr "InvalidOpening()")
}

theorem prog_refines (code : ByteArray) (hComp : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit prog code hComp ctx hCode s hEmpty

#assert_std_axioms prog_refines

end Dreggference.Evm.Jsp2Tree
