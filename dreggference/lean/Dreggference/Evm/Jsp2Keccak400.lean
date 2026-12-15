-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CompileSound
import Dsig.Tactics.StdAxioms

/-! Addressed 50-byte native hash control for a height-17 multiproof.
The siblings and root use both Keccak-256 outputs (32 + 18 bytes).
The caller supplies root and sorted indices. No receipt or PCS acceptance.
The control prepends 22 zero bytes to the row format, level || be64(index) || branch || payload.
-/
namespace Dreggference.Evm.Jsp2Keccak400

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
private def stride := 96

private def loadAt (a : Nat) := eMload (pushNat a)
private def put (a : Nat) (x : EvmStmt) := mstore (pushNat a) x
private def plus (x : EvmStmt) (n : Nat) := eAdd x (pushNat n)
private def advance (a n : Nat) := put a (plus (loadAt a) n)
private def check (cond : EvmStmt) := require cond "InvalidOpening()"

private def emitRow (cfg : Shape) (size : Nat) : EvmStmt :=
  let dst := loadAt writePtr
  let hash := eKeccakMem (pushNat (buf + cfg.skip)) (pushNat (32 + size - cfg.skip))
  seqList [
    put buf (eOr (eShl (loadAt level) (pushNat 72)) (eShl (loadAt idx) (pushNat 8))),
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
    emitRow cfg cfg.leaf, advance cdPtr (32 + cfg.leaf)])]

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
    put idx (eShr (loadAt idx) (pushNat 1)), emitRow cfg (2 * cfg.digest)]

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

def prog : EvmProg := {
  fns := #[]
  main := selectorDispatch [("verifyKeccak400Tree(bytes)", verify ⟨50, 17, 58, 512, 0⟩)] (revertErr "InvalidOpening()")
}

/-- The actual row code uses a 384-bit root, 256-byte leaves and 18 levels. -/
def rowProg : EvmProg := {
  fns := #[]
  main := selectorDispatch [("verifyRowTree(bytes)", verify ⟨48, 18, 56, 256, 22⟩)] (revertErr "InvalidOpening()")
}

theorem rowProg_refines (code : ByteArray) (hComp : rowProg.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (rowProg.eval ctx s) :=
  evmCompile_sound_jaune_exit rowProg code hComp ctx hCode s hEmpty

#assert_std_axioms rowProg_refines

theorem prog_refines (code : ByteArray) (hComp : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit prog code hComp ctx hCode s hEmpty

#assert_std_axioms prog_refines

end Dreggference.Evm.Jsp2Keccak400
