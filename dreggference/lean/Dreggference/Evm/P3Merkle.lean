-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.CompileSound
import Dsig.Tactics.StdAxioms

/-!
Keccak MMCS component for a single P3 binary WHIR profile on Osaka.

Fixed frames (three trees for S03, two for ExitP), each root || rows || salts
|| indices, then all sibling tapes.
Indices are big-endian u32 in transcript order, including repetitions.
Rows contain the little-endian Poly64 coordinates in hash order.
Siblings have P3 PrunedMerklePaths order, with no count or index tags.

This kernel authenticates the supplied rows at the supplied indices.
The caller still owes the transcript, the position check, all arithmetic
and the binding to the intended commitment. No payment authority.
-/
namespace Dreggference.Evm.P3Merkle
set_option autoImplicit false
open Dreggference.Evm EvmDsl

private def c := pushNat
private def g (a : Nat) := eMload (c a)
private def put (a : Nat) := mstore (c a)
private def plus (v : EvmStmt) (k : Nat) := eAdd v (c k)
private def inc (a k : Nat) := put a (plus (g a) k)
private def check (p : EvmStmt) := require p "InvalidP3Merkle()"

private def cur := 0x200
private def indexAt := 0x220
private def endRows := 0x240
private def depth := 0x260
private def stop := 0x280
private def readPtr := 0x2a0
private def writePtr := 0x2c0
private def idx := 0x2e0
private def root := 0x300
private def sibling := 0x320
private def buf := 0x400
private def rows := 0x600

-- The sorted frontier stores one (index,digest) per distinct position.
-- P3 retains repeated draws in the fold. Check identical leaf hashes here.
-- The S03 frame is rows, LE64 salts (eight per row), then indices.
-- Copy the role label immediately before the preimage, without clobbering it.
private def saltedHash (salted : Bool) (role len : Nat) :=
  if salted then seqList [put (buf-32) (c (0x445757503353303300+role)),
    eKeccakMem (c (buf-9)) (c (9+len))] else eKeccakMem (c buf) (c len)
private def salts := 0x340
private def insertLeaf (frontier width : Nat) (salted : Bool) : EvmStmt :=
  let prev := eSub (g writePtr) (c 64)
  let hasPrev := eGt (g writePtr) (c frontier)
  let leaf := saltedHash salted 0 (width + if salted then 64 else 0)
  seqList [
    put idx (eShr (eCalldataLoad (g indexAt)) (c 224)), inc indexAt 4,
    check (eLt (g idx) (eShl (c 1) (g depth))),
    calldataCopy (c buf) (g cur) (c width), inc cur width,
    if salted then seqList [
      calldataCopy (c (buf+width)) (g salts) (c 64), inc salts 64] else .skip,
    put writePtr (g stop),
    whileDo (eAnd hasPrev (eGt (eMload prev) (g idx))) (put writePtr prev),
    ifThenElse (eAnd hasPrev (eEq (eMload prev) (g idx)))
      (check (eEq leaf (eMload (plus prev 32))))
      (seqList [
        mcopy (plus (g writePtr) 64) (g writePtr) (eSub (g stop) (g writePtr)),
        mstore (g writePtr) (g idx),
        mstore (plus (g writePtr) 32) leaf,
        inc stop 64])]

-- At each depth one parent consumes either an adjacent pair or one
-- frontier node plus one boundary digest. Only S03 prefixes the parent hash.
private def parent (salted : Bool) : EvmStmt :=
  let side := eShl (eAnd (g idx) (c 1)) (c 5)
  let other := eSub (c (buf+32)) side
  let value := eMload (plus (g readPtr) 32)
  seqList [
    put idx (eMload (g readPtr)),
    mstore (plus side buf) value, inc readPtr 64,
    ifThenElse (eAnd (eLt (g readPtr) (g stop))
      (eEq (eMload (g readPtr)) (eXor (g idx) (c 1))))
      (seqList [mstore other value, inc readPtr 64])
      (seqList [mstore other (eCalldataLoad (g sibling)), inc sibling 32]),
    mstore (g writePtr) (eShr (g idx) (c 1)),
    mstore (plus (g writePtr) 32) (saltedHash salted 1 64),
    inc writePtr 64]

private def tree (frontier : Nat) (salted : Bool) (height count width : Nat) : EvmStmt := seqList [
  put root (eCalldataLoad (g cur)), inc cur 32,
  put depth (c height), put stop (c frontier),
  put endRows (plus (g cur) (count*width)), put indexAt (if salted then plus (g endRows) (count*64) else g endRows),
  if salted then put salts (g endRows) else .skip,
  whileDo (eLt (g cur) (g endRows)) (insertLeaf frontier width salted),
  put cur (g indexAt),
  whileDo (g depth) (seqList [
    put readPtr (c frontier), put writePtr (c frontier),
    whileDo (eLt (g readPtr) (g stop)) (parent salted),
    put stop (g writePtr), put depth (eSub (g depth) (c 1))]),
  check (eEq (g stop) (c (frontier+64))),
  check (eEq (g (frontier+32)) (g root))]

-- The proof profile is fixed at emission, never taken from the packet.
-- Each tree is (height, queries, row bytes). The leaf preimage (row and
-- salt) sits at `buf`, below the frontier.
def framed (salted : Bool) (frontier : Nat) (trees : List (Nat × Nat × Nat)) : EvmProg :=
  let counts := (trees.map fun t => t.2.1).sum
  let siblingOffset := (if salted then 64*counts else 0) + trees.length*32 +
    (trees.map fun t => t.2.1*(t.2.2+4)).sum
  { fns := #[]
    main := seqList ([
      check (eIsZero eCallvalue), put cur (c 0), put sibling (c siblingOffset)] ++
      trees.map (fun t => tree frontier salted t.1 t.2.1 t.2.2) ++ [
      check (eEq (g cur) (c siblingOffset)), check (eEq (g sibling) eCalldataSize),
      put 0 (c 1), c 32, c 0, .halt .returnOp]) }

private def checked (salted : Bool) (d0 d1 d2 n0 n1 n2 extensionRow : Nat) : EvmProg :=
  framed salted rows [(d0, n0, 128), (d1, n1, extensionRow), (d2, n2, extensionRow)]

def profile (salted : Bool) (height n0 n1 n2 : Nat) : EvmProg :=
  checked salted height (height-2) (height-3) n0 n1 n2 384

-- ExitP folds 5 then 4: 23 rows of 32 Poly64 words in a tree of height 18,
-- then 17 rows of 16 Poly192 in a tree of height 17. A 320-byte salted leaf
-- stays below 0x600; the frontier starts at 0x800.
-- `exitAt n0 n1` authenticates `n0` and `n1` rows; the deployed `exit1` 23 and 17.
def exitAt (n0 n1 : Nat) : EvmProg :=
  framed true 0x800 [(18, n0, 256), (17, n1, 384)]

def exit1 : EvmProg := exitAt 23 17

def scheduled := profile false

def prog := scheduled 18 43 31 22

theorem scheduled_refines (h a b d : Nat) (code : ByteArray)
    (hc : (scheduled h a b d).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((scheduled h a b d).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms scheduled_refines

theorem prog_refines (code : ByteArray) (hc : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit prog code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines

theorem profile_refines (s : Bool) (h a b d : Nat) (code : ByteArray)
    (hc : (profile s h a b d).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (frame : Jaune.Frame.State)
    (hEmpty : frame.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,frame⟩) ((profile s h a b d).eval ctx frame) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode frame hEmpty
#assert_std_axioms profile_refines

theorem exit1_refines (code : ByteArray)
    (hc : exit1.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (exit1.eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms exit1_refines
end Dreggference.Evm.P3Merkle
