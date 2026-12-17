-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CompileSound
import Dsig.Tactics.StdAxioms

-- The caller supplies the derived opening claim and the final 168-byte Exit2 or 352-byte ExitP request.
namespace Dreggference.Evm.P3ExitPCS
set_option autoImplicit false
open Dreggference.Evm EvmDsl

private def c := pushNat
private def atM (i : Nat) := eMload (c i)
private def put (i : Nat) := mstore (c i)
private def move (to src size : Nat) := mcopy (c to) (c src) (c size)
private def read (to src size : Nat) := calldataCopy (c to) (c src) (c size)
private def need (p : EvmStmt) := require p "InvalidP3ExitOpening()"
private def ok := 0x200
private def close := 0x400
private def coins := 0x800
private def work := 0x1000

private def invoke (addr : Nat) (len : EvmStmt) (out size : Nat) := seqList [
  c size, c out, len, c work, c addr, eGas, .prim (.coreOp 0xfa),
  c ok, .prim (.coreOp 0x52),
  need (eAnd (atM ok) (eEq eReturndataSize (c size)))]

private def check (addr : Nat) (len : EvmStmt) := seqList [
  invoke addr len 0x220 32, need (eEq (atM 0x220) (c 1))]

private def rootBytes := 32
private def pointBytes := 21 * 24
private def valueAt := rootBytes + pointBytes
private def tensorAt := valueAt + 24
private def tensorBytes := 192 * 8
private def ood0 := tensorAt + tensorBytes
private def root1 := ood0 + 24 + 4 * 48
private def ood1 := root1 + rootBytes
private def root2 := ood1 + 24 + 3 * 48
private def ood2 := root2 + rootBytes
private def polyAt := ood2 + 24 + 3 * 48
private def polyBytes := 32 * 24
private def finalAt := polyAt + polyBytes
private def adviceAt := finalAt + 5 * 48
private def adviceBytes := 3624

private def n0 := 27
private def n1 := 22
private def n2 := 18
private def row0 := n0 * 16 * 8
private def row1 := n1 * 8 * 24
private def row2 := n2 * 8 * 24
private def rowsAt := adviceAt + adviceBytes
private def saltsAt := rowsAt + row0 + row1 + row2
private def siblingsAt := saltsAt + 64 * (n0 + n1 + n2)
private def drawsBytes := 30 * 24
private def indicesBytes := 4 * (n0 + n1 + n2)
private def foldBytes := 32 * (12 * n0 + 9 * n1 + 6 * n2)
private def constraintsPrefix := drawsBytes + 48 + 3 * 24 + (4 + 3 + 3 + 5) * 48 + polyBytes

-- The value enters the ring-switch check. WHIR's transcript receives the
-- same point and tensor, without that extra field element.
private def transcript (addr requestBytes : Nat) := seqList [
  read work 0 valueAt, read (work + valueAt) tensorAt (adviceAt - tensorAt),
  calldataCopy (c (work + adviceAt - 24)) (eSub eCalldataSize (c requestBytes)) (c requestBytes),
  invoke addr (c (adviceAt - 24 + requestBytes)) coins (drawsBytes + indicesBytes)]

private def switchRing (addr : Nat) := seqList [
  read work valueAt 24,
  read (work + 24) rootBytes pointBytes,
  read (work + 24 + pointBytes) tensorAt tensorBytes,
  move (work + 24 + pointBytes + tensorBytes) coins drawsBytes,
  read (work + 24 + pointBytes + tensorBytes + drawsBytes) adviceAt adviceBytes,
  invoke addr (c (24 + pointBytes + tensorBytes + drawsBytes + adviceBytes)) close 48]

-- Merkle receives each root, its rows, salts and derived indices. All
-- sibling digests follow those three groups, in proof order.
private def treeBytes (rows count : Nat) := rootBytes + rows + count * (64 + 4)

private def readTree (dst root rowSrc rowSize firstQuery count : Nat) := seqList [
  read dst root rootBytes,
  read (dst + rootBytes) rowSrc rowSize,
  read (dst + rootBytes + rowSize) (saltsAt + 64 * firstQuery) (64 * count),
  move (dst + rootBytes + rowSize + 64 * count)
    (coins + drawsBytes + 4 * firstQuery) (4 * count)]

private def authenticate (addr requestBytes : Nat) :=
  let t0 := treeBytes row0 n0
  let t1 := treeBytes row1 n1
  let frameSize := t0 + t1 + treeBytes row2 n2
  let trailing := eSub eCalldataSize (c (siblingsAt + requestBytes))
  seqList [
    readTree work 0 rowsAt row0 0 n0,
    readTree (work + t0) root1 (rowsAt + row0) row1 n0 n1,
    readTree (work + t0 + t1) root2 (rowsAt + row0 + row1) row2 (n0 + n1) n2,
    calldataCopy (c (work + frameSize)) (c siblingsAt) trailing,
    check addr (eAdd (c frameSize) trailing)]

-- The fold reads the same draw order and the same row bytes. The folded
-- values and selectors directly follow the constraints kernel's frameSize.
private def foldRows (addr : Nat) := seqList [
  move work coins (drawsBytes + indicesBytes),
  read (work + drawsBytes + indicesBytes) rowsAt (row0 + row1 + row2),
  invoke addr (c (drawsBytes + indicesBytes + row0 + row1 + row2))
    (work + constraintsPrefix) foldBytes]

private def decide (addr : Nat) :=
  let oodDst := work + drawsBytes + 48
  let pairsDst := oodDst + 3 * 24
  let finalDst := pairsDst + (4 + 3 + 3) * 48
  seqList [
    move work coins drawsBytes,
    move (work + drawsBytes) close 48,
    read oodDst ood0 24, read (oodDst + 24) ood1 24, read (oodDst + 48) ood2 24,
    read pairsDst (ood0 + 24) (4 * 48),
    read (pairsDst + 4 * 48) (ood1 + 24) (3 * 48),
    read (pairsDst + (4 + 3) * 48) (ood2 + 24) (3 * 48),
    read finalDst finalAt (5 * 48),
    read (finalDst + 5 * 48) polyAt polyBytes,
    check addr (c (constraintsPrefix + foldBytes))]

def profile (ring transcriptKernel merkle fold constraints : Nat) (meter wallet : Bool) : EvmProg :=
  let requestBytes := if wallet then 352 else 168
  let start := siblingsAt + requestBytes
  let maxPaths := 32 * (19 * n0 + 18 * n1 + 17 * n2)
  let calls := [transcript transcriptKernel requestBytes, switchRing ring, authenticate merkle requestBytes,
    foldRows fold, decide constraints]
  let mark := fun i => if meter then put (32 * i) eGas else .skip
  { fns := #[]
    main := seqList [
      need (eIsZero eCallvalue),
      need (eGe eCalldataSize (c start)), need (eLe eCalldataSize (c (start + maxPaths))),
      need (eIsZero (eMod (eSub eCalldataSize (c start)) (c 32))),
      mark 0, seqList (calls.zipIdx.flatMap fun (action, i) => [action, mark (i + 1)]),
      if meter then returnWords ((List.range 6).map fun i => atM (32 * i))
      else returnWords [c 1]] }

def prog (ring transcriptKernel merkle fold constraints : Nat) (meter : Bool) :=
  profile ring transcriptKernel merkle fold constraints meter false

theorem profile_refines (ring transcriptKernel merkle fold constraints : Nat) (meter : Bool)
    (wallet : Bool) (code : ByteArray) (hc : (profile ring transcriptKernel merkle fold constraints meter wallet).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (frame : Jaune.Frame.State)
    (hEmpty : frame.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,frame⟩)
      ((profile ring transcriptKernel merkle fold constraints meter wallet).eval ctx frame) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode frame hEmpty

#assert_std_axioms profile_refines

theorem prog_refines (ring transcriptKernel merkle fold constraints : Nat) (meter : Bool)
    (code : ByteArray) (hc : (prog ring transcriptKernel merkle fold constraints meter).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (frame : Jaune.Frame.State)
    (hEmpty : frame.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,frame⟩)
      ((prog ring transcriptKernel merkle fold constraints meter).eval ctx frame) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode frame hEmpty

#assert_std_axioms prog_refines
end Dreggference.Evm.P3ExitPCS
