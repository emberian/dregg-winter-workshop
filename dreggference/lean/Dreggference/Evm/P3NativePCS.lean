-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.CompileSound
import Dsig.Tactics.StdAxioms

/-!
Open the multilinear extension of a 23-variable bit table at a full
Poly192 point. The caller chooses the statement (root, point, value).
A payment verifier must independently derive and bind that statement.
The BitCommitment used here has no hiding guarantee.

Unframed input: cap digest (32), point (23 × 24), value (24), bit tensor
(1536), WHIR transcript material (1720), optional ring advice (3624),
queried rows, then three complete pruned sibling streams. All numeric
field words are LE. The transcript alone supplies the draw order.
-/
namespace Dreggference.Evm.P3NativePCS
set_option autoImplicit false
open Dreggference.Evm EvmDsl

structure Modules where
  folded : Bool
  height : Nat
  n0 : Nat
  n1 : Nat
  n2 : Nat
  ring : Nat
  transcript : Nat
  merkle : Nat
  fold : Nat
  constraints : Nat

private def c := pushNat
private def atM (i : Nat) := eMload (c i)
private def put (i : Nat) := mstore (c i)
private def move (to src size : Nat) := mcopy (c to) (c src) (c size)
private def read (to src size : Nat) := calldataCopy (c to) (c src) (c size)
private def need (p : EvmStmt) := require p "InvalidP3BitOpening()"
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

private def body := 3864
private def advice (m : Modules) := if m.folded then 3624 else 0
private def rows (m : Modules) := body + advice m
private def bytesRows (m : Modules) := m.n0*128 + (m.n1+m.n2)*384
private def bytesDraws (m : Modules) := 768 + 4*(m.n0+m.n1+m.n2)
private def bytesFold (m : Modules) := 32*(14*m.n0+10*m.n1+6*m.n2)
private def paths (m : Modules) := rows m + bytesRows m

-- P3 absorbs the full point via high coordinates and 64 low weights.
-- The tensor supplied to this transcript must open to the claimed value.
private def extra (salted : Bool) (n : Nat) := if salted then n*64 else 0
private def suffix (salted : Bool) := if salted then 352 else 0
private def transcript (salted : Bool) (m : Modules) := seqList [
  read work 0 584, read (work+584) 608 3256,
  if salted then calldataCopy (c (work+3840)) (eSub eCalldataSize (c 352)) (c 352) else .skip,
  invoke m.transcript (c (3840+suffix salted)) coins (bytesDraws m)]

private def switchRing (m : Modules) := seqList [
  read work 584 24, read (work+24) 32 552, read (work+576) 608 1536,
  move (work+2112) coins 768,
  if m.folded then read (work+2880) body (advice m) else seqList [],
  invoke m.ring (c (2880+advice m)) close 48]

-- Rows remain contiguous for the fold kernel. Salt columns are only
-- transmitted to the authentication kernel. The public statement suffix
-- is supplied by the router and never consumed as a Merkle path.
private def authenticate (salted : Bool) (m : Modules) :=
  let a := 128*m.n0
  let b := 384*m.n1
  let d := 384*m.n2
  let x := extra salted m.n0
  let y := extra salted m.n1
  let z := extra salted m.n2
  let j := work+32+a+x+4*m.n0
  let k := j+32+b+y+4*m.n1
  let endRows := k+32+d+z+4*m.n2
  let trailing := eSub eCalldataSize (c (paths m+x+y+z+suffix salted))
  seqList [
    read work 0 32, read (work+32) (rows m) a,
    if salted then read (work+32+a) (paths m) x else .skip,
    move (work+32+a+x) (coins+768) (4*m.n0),
    read j 2360 32, read (j+32) (rows m+a) b,
    if salted then read (j+32+b) (paths m+x) y else .skip,
    move (j+32+b+y) (coins+768+4*m.n0) (4*m.n1),
    read k 2608 32, read (k+32) (rows m+a+b) d,
    if salted then read (k+32+d) (paths m+x+y) z else .skip,
    move (k+32+d+z) (coins+768+4*(m.n0+m.n1)) (4*m.n2),
    calldataCopy (c endRows) (c (paths m+x+y+z)) trailing,
    check m.merkle (eAdd (c (endRows-work)) trailing)]

-- STATICCALL consumes all input before the output overwrites it.
private def foldRows (m : Modules) := seqList [
  move work coins (bytesDraws m), read (work+bytesDraws m) (rows m) (bytesRows m),
  invoke m.fold (c (bytesDraws m + bytesRows m)) (work+2472) (bytesFold m)]

private def decide (m : Modules) := seqList [
  move work coins 768, move (work+768) close 48,
  read (work+816) 2144 24, read (work+840) 2392 24, read (work+864) 2640 24,
  read (work+888) 2168 192, read (work+1080) 2416 192, read (work+1272) 2664 192,
  read (work+1464) 3624 240, read (work+1704) 2856 768,
  check m.constraints (c (2472 + bytesFold m))]

def profile (salted : Bool) (m : Modules) (meter : Bool) : EvmProg :=
  let start := paths m + extra salted (m.n0+m.n1+m.n2) + suffix salted
  let calls := [transcript salted m, switchRing m, authenticate salted m, foldRows m, decide m]
  let mark := fun i => if meter then put (32*i) eGas else seqList []
  let maxPaths := 32*(m.n0*m.height+m.n1*(m.height-2)+m.n2*(m.height-3))
  { fns := #[]
    main := seqList [
      need (eIsZero eCallvalue), need (eGe eCalldataSize (c start)),
      need (eLe eCalldataSize (c (start+maxPaths))),
      if salted then need (eIsZero (eMod (eSub eCalldataSize (c start)) (c 32))) else .skip,
      mark 0, seqList (calls.zipIdx.flatMap fun (action,i) => [action,mark (i+1)]),
      if meter then returnWords ((List.range 6).map fun i => atM (32*i))
      else returnWords [c 1]] }

def prog := profile false

theorem prog_refines (m : Modules) (meter : Bool) (code : ByteArray)
    (hc : (prog m meter).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((prog m meter).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines

theorem profile_refines (s : Bool) (m : Modules) (meter : Bool) (code : ByteArray)
    (hc : (profile s m meter).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (frame : Jaune.Frame.State)
    (hEmpty : frame.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,frame⟩) ((profile s m meter).eval ctx frame) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode frame hEmpty
#assert_std_axioms profile_refines
end Dreggference.Evm.P3NativePCS
