-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Zku1SemVmVerifier

/-!
# Merged opening of the depth-16 JSP2 small/quarter binary tree

`binVerifyJsp2Tree(bytes)` checks a merged Merkle opening of tree 0, height 17, with 1..58
distinct queries, in the Keccak suite at 32-byte digests (`BinMerkleHash::keccak(W32)`,
`BinPcsVerify.MerkleSuite.keccak 32`): a leaf is one `KECCAK256` of its 26-byte header and its 512
wire bytes (`hashLeaf (.keccak 32) 0 index`), a node one `KECCAK256` of its header and the two
children (`hashNode (.keccak 32) 0 level index`). Its argument is the 32-byte root, a big-endian
uint256 count, sorted records (big-endian uint256 index, 512 wire bytes), then the 32-byte
siblings in `BinMerkleTree::open` / `rootFromOpening` order. A malformed opening reverts. A
well-framed opening returns whether the climb reaches the root.

The climb compacts each level in place over rows of `(index, digest)`: a row and the next one
form a pair when the next one's index is its own with the low bit flipped (in a sorted level that
is the right child), otherwise the next calldata sibling joins it on the side the low bit names.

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
private def firstRecord := dataStart + 32 + 32

-- The pointers above Zku1's Keccak words; each row is an index and a digest.
private def stopPtr := 0x400
private def readPtr := 0x420
private def writePtr := 0x440
private def cdPtr := 0x460
private def cdEnd := 0x480
private def level := 0x4a0
private def rows := 0x500
private def stride := 64

private def loadAt (a : Nat) := eMload (pushNat a)
private def put (a : Nat) (x : EvmStmt) := mstore (pushNat a) x
private def plus (x : EvmStmt) (n : Nat) := eAdd x (pushNat n)
private def advance (a n : Nat) := put a (plus (loadAt a) n)
private def check (cond : EvmStmt) := require cond "InvalidOpening()"

private def appendRow (idx : EvmStmt) : EvmStmt := seqList [
  mstore (loadAt writePtr) idx,
  mstore (plus (loadAt writePtr) 32) (loadAt kCUR),
  advance writePtr stride]

/-- Hash the records' leaves into rows, checking the indices strictly increase below `2^17`. -/
private def leaves : EvmStmt := seqList [
  put kTREE (pushNat 0), put kLL (pushNat 512),
  put writePtr (pushNat rows), put cdPtr (pushNat firstRecord),
  whileDo (eLt (loadAt writePtr) (loadAt stopPtr)) (seqList [
    whenDo (eGt (loadAt writePtr) (pushNat rows))
      (check (eGt (eCalldataLoad (loadAt cdPtr)) (loadAt kIDX))),
    put kIDX (eCalldataLoad (loadAt cdPtr)),
    check (eLt (loadAt kIDX) (pushNat (2 ^ height))),
    put kLP (plus (loadAt cdPtr) 32), kLeaf, appendRow (loadAt kIDX), advance cdPtr recordSize])]

/-- One parent: the row at `readPtr` and its partner row, or the next calldata sibling on the side
the low bit names (`a = bit (cur ^ sib)`, `(kL, kR) = (cur ^ a, sib ^ a)`). -/
private def parent : EvmStmt := seqList [
  put kIDX (eMload (loadAt readPtr)),
  put kL (eMload (plus (loadAt readPtr) 32)),
  advance readPtr stride,
  ifThenElse (eAnd (eLt (loadAt readPtr) (loadAt stopPtr))
    (eEq (eMload (loadAt readPtr)) (eXor (loadAt kIDX) (pushNat 1))))
    (seqList [put kR (eMload (plus (loadAt readPtr) 32)), advance readPtr stride])
    (seqList [
      check (eLe (plus (loadAt cdPtr) 32) (loadAt cdEnd)),
      put kR (eCalldataLoad (loadAt cdPtr)), advance cdPtr 32,
      put kA (eMul (eAnd (loadAt kIDX) (pushNat 1)) (eXor (loadAt kL) (loadAt kR))),
      put kL (eXor (loadAt kL) (loadAt kA)),
      put kR (eXor (loadAt kR) (loadAt kA))]),
  put kPIDX (eShr (loadAt kIDX) (pushNat 1)),
  .callFn fnKNode,
  appendRow (loadAt kPIDX)]

/-- Compact each level in place. Each write follows at least one read, so the next
unread child remains intact even when every node needs an external sibling. -/
private def climb : EvmStmt := seqList [
  put level (pushNat 1),
  whileDo (eLe (loadAt level) (pushNat height)) (seqList [
    put kLVL (loadAt level),
    put readPtr (pushNat rows), put writePtr (pushNat rows),
    whileDo (eLt (loadAt readPtr) (loadAt stopPtr)) parent,
    put stopPtr (loadAt writePtr), advance level 1])]

private def verify : EvmStmt :=
  let count := eCalldataLoad (pushNat (dataStart + 32))
  let len := eCalldataLoad (pushNat 36)
  let recordsEnd := eAdd (pushNat firstRecord) (eMul count (pushNat recordSize))
  seqList [
    check (eIsZero eCallvalue),
    check (eEq (eCalldataLoad (pushNat 4)) (pushNat 32)),
    check (eLe len (pushNat (64 + maxQueries * (recordSize + height * 32)))),
    put cdEnd (plus len dataStart),
    check (eLe (loadAt cdEnd) eCalldataSize),
    check (eAnd (eGt count (pushNat 0)) (eLe count (pushNat maxQueries))),
    check (eLe recordsEnd (loadAt cdEnd)),
    check (eIsZero (eAnd (eSub (loadAt cdEnd) recordsEnd) (pushNat 31))),
    put stopPtr (eAdd (pushNat rows) (eMul count (pushNat stride))),
    leaves, climb,
    check (eEq (loadAt cdPtr) (loadAt cdEnd)),
    check (eEq (loadAt stopPtr) (pushNat (rows + stride))),
    put kA (eEq (loadAt (rows + 32)) (eCalldataLoad (pushNat dataStart))),
    pushNat 32, pushNat kA, .halt .returnOp]

/-- Zku1's functions through the Keccak node (`fnKNode`). Only the merged opening selector is
exported. -/
def prog : EvmProg := {
  fns := zku1Prog.fns.extract 0 (fnKNode + 1)
  main := selectorDispatch [("binVerifyJsp2Tree(bytes)", verify)] (revertErr "InvalidOpening()")
}

theorem prog_refines (code : ByteArray) (hComp : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit prog code hComp ctx hCode s hEmpty

/-! ## Known answers

`Zku1.Kat.jsp2Q16` (written by `dreggference-wire` `zku1_sub::tests` from `BinMerkleTree::open` in
the Keccak suite at 32 bytes) run through the program under Jaune, compiled by the executable
`zku1-roundchain-kat`. -/

def call (opening : List UInt8) : Option (List UInt8) :=
  let data := sel "binVerifyJsp2Tree(bytes)" ++ w32 0x20 ++ w32 opening.length ++ pad32 opening
  match prog.eval (katCtx data) katState with
  | .ok e => if e.failed then none else some e.output
  | .error _ => none

/-- The known-answer checks, by name; `Unit` keeps them out of module initialization. -/
def katChecks (_ : Unit) : List (String × Bool) :=
  let o := unhex Kat.jsp2Q16
  let recEnd := 64 + 16 * recordSize
  [("code fits EIP-170", match prog.compile with | .ok c => c.size ≤ maxCodeSize | .error _ => false),
   ("jsp2 q16 reaches its root", call o == some (w32 1)),
   -- A changed leaf byte, sibling byte or root byte gives another root.
   ("jsp2 q16: changed leaf", call (flipByte o (64 + 32 + 7) 1) == some (w32 0)),
   ("jsp2 q16: changed sibling", call (flipByte o (recEnd + 40) 1) == some (w32 0)),
   ("jsp2 q16: changed root", call (flipByte o 3 1) == some (w32 0)),
   -- An extra or a missing sibling, and a count of 0, revert.
   ("jsp2 q16: extra sibling", call (o ++ List.replicate 32 0) == none),
   ("jsp2 q16: missing sibling", call (o.take (o.length - 32)) == none),
   ("jsp2 q16: zero count", call (o.take 32 ++ w32 0 ++ o.drop 64) == none)]

#assert_std_axioms prog_refines

end Dreggference.Evm.Jsp2Tree
