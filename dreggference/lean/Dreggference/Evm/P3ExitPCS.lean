-- SPDX-License-Identifier: Apache-2.0 OR MIT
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
-- WHIR folds 5, then 4, then sends 6 variables: two trees over 15 packed
-- variables. The claim point has 21 coordinates. Each query phase's 8-byte
-- grinding witness follows what the transcript absorbs it with: the second
-- out-of-domain answer, and the final polynomial.
private def ood0 := tensorAt + tensorBytes
private def root1 := ood0 + 24 + 5 * 48
private def ood1 := root1 + rootBytes
private def pairs1 := ood1 + 24 + 8
private def polyAt := pairs1 + 4 * 48
private def polyBytes := 64 * 24
private def finalAt := polyAt + polyBytes + 8
private def adviceAt := finalAt + 6 * 48
private def adviceBytes := 3624

-- `n0` first-tree and `n1` final-tree queries; the deployed profile has 23 and 17.
private def row0 (n0 : Nat) := n0 * 32 * 8
private def row1 (n1 : Nat) := n1 * 16 * 24
private def rowsAt := adviceAt + adviceBytes
private def saltsAt (n0 n1 : Nat) := rowsAt + row0 n0 + row1 n1
private def siblingsAt (n0 n1 : Nat) := saltsAt n0 n1 + 64 * (n0 + n1)
private def drawsBytes := 28 * 24
private def indicesBytes (n0 n1 : Nat) := 4 * (n0 + n1)
private def foldBytes (n0 n1 : Nat) := 32 * (11 * n0 + 7 * n1)
private def constraintsPrefix := drawsBytes + 48 + 2 * 24 + (5 + 4 + 6) * 48 + polyBytes

-- The value enters the ring-switch check. WHIR's transcript receives the
-- same point and tensor, without that extra field element.
private def transcript (n0 n1 addr requestBytes : Nat) := seqList [
  read work 0 valueAt, read (work + valueAt) tensorAt (adviceAt - tensorAt),
  calldataCopy (c (work + adviceAt - 24)) (eSub eCalldataSize (c requestBytes)) (c requestBytes),
  invoke addr (c (adviceAt - 24 + requestBytes)) coins (drawsBytes + indicesBytes n0 n1)]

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

private def readTree (saltsAt dst root rowSrc rowSize firstQuery count : Nat) := seqList [
  read dst root rootBytes,
  read (dst + rootBytes) rowSrc rowSize,
  read (dst + rootBytes + rowSize) (saltsAt + 64 * firstQuery) (64 * count),
  move (dst + rootBytes + rowSize + 64 * count)
    (coins + drawsBytes + 4 * firstQuery) (4 * count)]

private def authenticate (n0 n1 addr requestBytes : Nat) :=
  let t0 := treeBytes (row0 n0) n0
  let frameSize := t0 + treeBytes (row1 n1) n1
  let trailing := eSub eCalldataSize (c (siblingsAt n0 n1 + requestBytes))
  seqList [
    readTree (saltsAt n0 n1) work 0 rowsAt (row0 n0) 0 n0,
    readTree (saltsAt n0 n1) (work + t0) root1 (rowsAt + row0 n0) (row1 n1) n0 n1,
    calldataCopy (c (work + frameSize)) (c (siblingsAt n0 n1)) trailing,
    check addr (eAdd (c frameSize) trailing)]

-- The fold reads the same draw order and the same row bytes. The folded
-- values and selectors directly follow the constraints kernel's frameSize.
private def foldRows (n0 n1 addr : Nat) := seqList [
  move work coins (drawsBytes + indicesBytes n0 n1),
  read (work + drawsBytes + indicesBytes n0 n1) rowsAt (row0 n0 + row1 n1),
  invoke addr (c (drawsBytes + indicesBytes n0 n1 + row0 n0 + row1 n1))
    (work + constraintsPrefix) (foldBytes n0 n1)]

private def decide (n0 n1 addr : Nat) :=
  let oodDst := work + drawsBytes + 48
  let pairsDst := oodDst + 2 * 24
  let finalDst := pairsDst + (5 + 4) * 48
  seqList [
    move work coins drawsBytes,
    move (work + drawsBytes) close 48,
    read oodDst ood0 24, read (oodDst + 24) ood1 24,
    read pairsDst (ood0 + 24) (5 * 48),
    read (pairsDst + 5 * 48) pairs1 (4 * 48),
    read finalDst finalAt (6 * 48),
    read (finalDst + 6 * 48) polyAt polyBytes,
    check addr (c (constraintsPrefix + foldBytes n0 n1))]

/-- The PCS for `n0` first-tree and `n1` final-tree queries. -/
def profileAt (n0 n1 : Nat) (ring transcriptKernel merkle fold constraints : Nat) (meter wallet : Bool) :
    EvmProg :=
  let requestBytes := if wallet then 352 else 168
  let start := siblingsAt n0 n1 + requestBytes
  let maxPaths := 32 * (18 * n0 + 17 * n1)
  let calls := [transcript n0 n1 transcriptKernel requestBytes, switchRing ring,
    authenticate n0 n1 merkle requestBytes, foldRows n0 n1 fold, decide n0 n1 constraints]
  let mark := fun i => if meter then put (32 * i) eGas else .skip
  { fns := #[]
    main := seqList [
      need (eIsZero eCallvalue),
      need (eGe eCalldataSize (c start)), need (eLe eCalldataSize (c (start + maxPaths))),
      need (eIsZero (eMod (eSub eCalldataSize (c start)) (c 32))),
      mark 0, seqList (calls.zipIdx.flatMap fun (action, i) => [action, mark (i + 1)]),
      if meter then returnWords ((List.range 6).map fun i => atM (32 * i))
      else returnWords [c 1]] }

/-- The deployed PCS: 23 and 17 queries. -/
def profile := profileAt 23 17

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

theorem profileAt_refines (n0 n1 ring transcriptKernel merkle fold constraints : Nat) (meter : Bool)
    (wallet : Bool) (code : ByteArray)
    (hc : (profileAt n0 n1 ring transcriptKernel merkle fold constraints meter wallet).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (frame : Jaune.Frame.State)
    (hEmpty : frame.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,frame⟩)
      ((profileAt n0 n1 ring transcriptKernel merkle fold constraints meter wallet).eval ctx frame) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode frame hEmpty

#assert_std_axioms profileAt_refines
end Dreggference.Evm.P3ExitPCS
