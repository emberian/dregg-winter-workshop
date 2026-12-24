-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CompileSound
import Dsig.Tactics.StdAxioms

/-! Merged openings of Merkle trees with 48-byte Keccak digests: the 32 bytes of one
KECCAK256 and the first 16 of a second, which differ in the last byte of the header.

`quarterProg` checks tree 0 of a Quarter wire: Rust `BinMerkleHash::keccak(W48)`, whose header is
domain || be64(tree) || be64(level) || be64(index) || branch. `rowProg` checks the row code's tree,
whose header is level || be64(index) || branch.
The argument is the root, a big-endian count, sorted records (big-endian index, leaf bytes) and the
siblings in `BinMerkleTree::open` order. The caller supplies root and indices. No receipt or PCS acceptance.
-/
namespace Dreggference.Evm.KeccakTree48

set_option autoImplicit false
open Dreggference.Evm EvmDsl

private def rows := 0x1000
private def stopPtr := 0x400
private def readPtr := 0x420
private def writePtr := 0x440
private def cdPtr := 0x460
private def level := 0x480
private def idx := 0x4a0
private def buf := 0x600
private def data := buf + 32
private structure Shape where
  digest : Nat
  height : Nat
  queries : Nat
  leaf : Nat
  skip : Nat
  leafTag : Nat := 0
  nodeTag : Nat := 0
private def stride := 96

private def loadAt (a : Nat) := eMload (pushNat a)
private def put (a : Nat) (x : EvmStmt) := mstore (pushNat a) x
private def plus (x : EvmStmt) (n : Nat) := eAdd x (pushNat n)
private def advance (a n : Nat) := put a (plus (loadAt a) n)
private def check (cond : EvmStmt) := require cond "InvalidOpening()"

private def emitRow (cfg : Shape) (tag size : Nat) : EvmStmt :=
  let dst := loadAt writePtr
  let addr := eOr (eShl (loadAt level) (pushNat 72)) (eShl (loadAt idx) (pushNat 8))
  let hash := eKeccakMem (pushNat (buf + cfg.skip)) (pushNat (32 + size - cfg.skip))
  seqList [
    put buf (if tag = 0 then addr else eOr addr (pushNat (tag * 2 ^ 200))),
    mstore dst (loadAt idx),
    mstore (plus dst 32) hash,
    advance buf 1,
    mstore (plus dst 64) hash,
    advance writePtr stride]

private def leaves (cfg : Shape) : EvmStmt := seqList [
  put level (pushNat 0), put cdPtr (pushNat (100 + cfg.digest)), put writePtr (pushNat rows),
  whileDo (eLt (loadAt writePtr) (loadAt stopPtr)) (seqList [
    whenDo (eGt (loadAt writePtr) (pushNat rows))
      (check (eGt (eCalldataLoad (loadAt cdPtr)) (loadAt idx))),
    put idx (eCalldataLoad (loadAt cdPtr)),
    check (eLt (loadAt idx) (pushNat (2^cfg.height))),
    calldataCopy (pushNat data) (plus (loadAt cdPtr) 32) (pushNat cfg.leaf),
    emitRow cfg cfg.leafTag cfg.leaf, advance cdPtr (32 + cfg.leaf)])]

private def parent (cfg : Shape) : EvmStmt :=
  let side := eMul (eAnd (loadAt idx) (pushNat 1)) (pushNat cfg.digest)
  let other := eSub (pushNat (data + cfg.digest)) side
  let child := plus (loadAt readPtr) 32
  seqList [
    put idx (eMload (loadAt readPtr)),
    mcopy (plus side data) child (pushNat cfg.digest), advance readPtr stride,
    ifThenElse (eAnd (eLt (loadAt readPtr) (loadAt stopPtr))
      (eEq (eMload (loadAt readPtr)) (eXor (loadAt idx) (pushNat 1))))
      (seqList [mcopy other child (pushNat cfg.digest), advance readPtr stride])
      (seqList [calldataCopy other (loadAt cdPtr) (pushNat cfg.digest), advance cdPtr cfg.digest]),
    put idx (eShr (loadAt idx) (pushNat 1)), emitRow cfg cfg.nodeTag (2 * cfg.digest)]

private def verify (cfg : Shape) : EvmStmt :=
  let count := eCalldataLoad (pushNat (68 + cfg.digest))
  let len := eCalldataLoad (pushNat 36)
  let hi := fun (x : EvmStmt) => eShr x (pushNat (8 * (64 - cfg.digest)))
  seqList [
    check (eIsZero eCallvalue), check (eEq (eCalldataLoad (pushNat 4)) (pushNat 32)),
    check (eLe len (pushNat (cfg.digest + 32 + cfg.queries * (32 + cfg.leaf + cfg.height * cfg.digest)))),
    check (eLe (plus len 68) eCalldataSize),
    check (eAnd (eGt count (pushNat 0)) (eLe count (pushNat cfg.queries))),
    put stopPtr (plus (eMul count (pushNat stride)) rows),
    leaves cfg, put level (pushNat 1),
    whileDo (eLe (loadAt level) (pushNat cfg.height)) (seqList [
      put readPtr (pushNat rows), put writePtr (pushNat rows),
      whileDo (eLt (loadAt readPtr) (loadAt stopPtr)) (parent cfg),
      put stopPtr (loadAt writePtr), advance level 1]),
    -- The cursor only advances and is bounded by the fixed loop sizes.
    check (eEq (loadAt cdPtr) (plus len 68)),
    check (eEq (loadAt stopPtr) (pushNat (rows + stride))),
    put buf (eAnd (eEq (loadAt (rows + 32)) (eCalldataLoad (pushNat 68)))
      (eEq (hi (loadAt (rows + 64))) (hi (eCalldataLoad (pushNat 100))))),
    pushNat 32, pushNat buf, .halt .returnOp]

/-- Tree 0 of a Quarter wire: 2^17 leaves of 64 words, at most 58 queries; `DOMAIN_LEAF` and `DOMAIN_NODE`. -/
def quarterProg : EvmProg := {
  fns := #[]
  main := selectorDispatch [("verifyQuarterTree(bytes)", verify ⟨48, 17, 58, 512, 6, 0x1a, 0x1b⟩)] (revertErr "InvalidOpening()")
}

/-- The actual row code uses a 384-bit root, 256-byte leaves and 18 levels. -/
def rowProg : EvmProg := {
  fns := #[]
  main := selectorDispatch [("verifyRowTree(bytes)", verify ⟨48, 18, 56, 256, 22, 0, 0⟩)] (revertErr "InvalidOpening()")
}

theorem rowProg_refines (code : ByteArray) (hComp : rowProg.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (rowProg.eval ctx s) :=
  evmCompile_sound_jaune_exit rowProg code hComp ctx hCode s hEmpty

#assert_std_axioms rowProg_refines

theorem quarterProg_refines (code : ByteArray) (hComp : quarterProg.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (quarterProg.eval ctx s) :=
  evmCompile_sound_jaune_exit quarterProg code hComp ctx hCode s hEmpty

#assert_std_axioms quarterProg_refines

end Dreggference.Evm.KeccakTree48
