-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.CompileSound
import Dsig.Tactics.StdAxioms

/-!
EVM decision for a single public product-table certificate. Fixed addresses
are generated when compiling the program. Widths are fixed by P3's keccak64
WHIR profile (17 packing variables, log inverse rate 5 or 8, folds 4,4,4,5). The final
Merkle boundary is variable length and is consumed exactly by P3Merkle.

A successful result covers multiplication at the committed rows. The
application still owes the origin of each operand, wiring and public effects.
In the dot variant the caller must bind the sum and operands into the
subject, then verify the two operand vectors at the returned row point.
This entry point cannot release a note or admit a theorem.
-/
namespace Dreggference.Evm.P3Decision
set_option autoImplicit false
open Dreggference.Evm EvmDsl

inductive Mode where
  | bits
  | folded
  | words
  deriving DecidableEq

structure Modules where
  mode : Mode
  dot : Bool
  height : Nat
  n0 : Nat
  n1 : Nat
  n2 : Nat
  products : Nat
  transcript : Nat
  merkle : Nat
  ring : Nat
  fold : Nat
  constraints : Nat

private def c := pushNat
private def atM (i : Nat) := eMload (c i)
private def put (i : Nat) := mstore (c i)
private def move (to src size : Nat) := mcopy (c to) (c src) (c size)
private def read (to src size : Nat) := calldataCopy (c to) (c src) (c size)
private def need (p : EvmStmt) := require p "InvalidProductProof()"

private def invoke (addr : Nat) (len : EvmStmt) (out size : Nat) := seqList [
  c size, c out, len, c work, c addr, eGas, .prim (.coreOp 0xfa),
  c ok, .prim (.coreOp 0x52),
  need (eAnd (atM ok) (eEq eReturndataSize (c size)))]
where
  work := 0x3000
  ok := 0x200

private def check (addr : Nat) (len : EvmStmt) := seqList [
  invoke addr len 0x220 32, need (eEq (atM 0x220) (c 1))]

-- Public ABI: selector, subject digest, root without its constant one-byte
-- cap length, product messages and endpoints, transcript material, query
-- rows, then the self-delimiting sequence of authentication siblings.
private def root := 36
private def body (m : Modules) := 68 + 1296 + if m.dot then 40 else 0
private def rows (m : Modules) := body m + match m.mode with
  | .bits => 3256
  | .folded => 3256+3624
  | .words => 3256-1536
private def bytesRows (m : Modules) := m.n0*128 + (m.n1 + m.n2)*384
private def bytesDraws (m : Modules) := 768 + 4*(m.n0 + m.n1 + m.n2)
private def bytesFold (m : Modules) := 32*(14*m.n0 + 10*m.n1 + 6*m.n2)
private def paths (m : Modules) := rows m + bytesRows m
private def term := 0x400
private def close := 0x800
private def tr := 0x1000
private def coins := 0x2000
private def work := 0x3000

private def productClaim (m : Modules) := seqList [
  put work (pushWord (abiSelectorLeftWord (if m.dot then "reduceDot()" else "reduceProducts()"))),
  read (work+4) 4 32, mstore8 (c (work+36)) (c 1), read (work+37) root (body m-root),
  invoke m.products (c (body m+1)) term 497,
  -- Output starts with subject + 33-byte cap. The actual point and
  -- opening value are never accepted from the caller.
  need (eEq (atM term) (eCalldataLoad (c 4))),
  need (eEq (atM (term+33)) (eCalldataLoad (c root)))]

-- Keep a common internal layout for all three modes. The word proof
-- absorbs the actual product claim, without a bit-switch tensor.
private def transcript (m : Modules) :=
  let body := body m
  let direct := m.mode == .words
  seqList [
    move tr (term+33) 440,
    if direct then seqList [
      read (tr+1976) body 1720, move work tr 440, move (work+440) (term+473) 24,
      move (work+464) (tr+1976) 1720]
    else seqList [read (tr+440) body 3256, move work tr 3696],
    invoke m.transcript (c (if direct then 2184 else 3696)) coins (bytesDraws m)]

-- The query positions are produced by the transcript. The authenticated
-- row data in this frame also supplies the fold in the original draw order.
private def authenticate (m : Modules) :=
  let rows := rows m
  let paths := paths m
  let a := 128*m.n0
  let b := 384*m.n1
  let d := 384*m.n2
  let j := work+32+a+4*m.n0
  let k := j+32+b+4*m.n1
  let endRows := k+32+d+4*m.n2
  seqList [
    move work tr 32, read (work+32) rows a,
    move (work+32+a) (coins+768) (4*m.n0),
    move j (tr+2192) 32, read (j+32) (rows+a) b,
    move (j+32+b) (coins+768+4*m.n0) (4*m.n1),
    move k (tr+2440) 32, read (k+32) (rows+a+b) d,
    move (k+32+d) (coins+768+4*(m.n0+m.n1)) (4*m.n2),
    calldataCopy (c endRows) (c paths) (eSub eCalldataSize (c paths)),
    check m.merkle (eAdd (c (endRows-work)) (eSub eCalldataSize (c paths)))]

private def switchRing (m : Modules) :=
  if m.mode == .words then seqList [
    move close (term+473) 24, put (close+24) (c 0)]
  else seqList [
    move work (term+473) 24, move (work+24) (tr+32) (408+1536),
    move (work+1968) coins 768,
    if m.mode == .folded then read (work+2736) (body m+3256) 3624 else seqList [],
    invoke m.ring (c (if m.mode == .folded then 6360 else 2736)) close 48]

private def foldRows (m : Modules) := seqList [
  move work coins (bytesDraws m), read (work+bytesDraws m) (rows m) (bytesRows m),
  -- STATICCALL reads the whole input before writing the result.
  invoke m.fold (c (bytesDraws m + bytesRows m)) (work+2472) (bytesFold m)]

private def decideRows (m : Modules) :=
  let size := 2472 + bytesFold m
  seqList [
  move work coins 768, move (work+768) close 48,
  move (work+816) (tr+1976) 24, move (work+840) (tr+2224) 24,
  move (work+864) (tr+2472) 24,
  move (work+888) (tr+2000) 192, move (work+1080) (tr+2248) 192,
  move (work+1272) (tr+2496) 192, move (work+1464) (tr+3456) 240,
  move (work+1704) (tr+2688) 768,
  if m.mode == .words then seqList [
    move (work+size) (tr+32) 408, check m.constraints (c (size+408))]
  else check m.constraints (c size)]

def prog (m : Modules) (profile : Bool) : EvmProg :=
  let paths := paths m
  let calls := [productClaim m, transcript m, authenticate m, switchRing m, foldRows m, decideRows m]
  let samples := (List.range 7).map fun i => atM (32*i)
  let mark := fun i => if profile then put (32*i) eGas else seqList []
  { fns := #[]
    main := selectorDispatch [((if m.dot then "checkedDotPoint()" else "verifyProductTable()"),seqList [
      need (eIsZero eCallvalue), need (eGe eCalldataSize (c paths)),
      need (eLe eCalldataSize (c (paths+32*(m.n0*m.height+m.n1*(m.height-2)+m.n2*(m.height-3))))),
      mark 0, seqList (calls.zipIdx.flatMap fun (action,i) => [action,mark (i+1)]),
      if profile then returnWords samples
      else if m.dot then seqList [c 312, c (term+65), .halt .returnOp]
      else returnWords [c 1]])]
      (revertErr "InvalidProductProof()") }

theorem prog_refines (m : Modules) (profile : Bool) (code : ByteArray)
    (hc : (prog m profile).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((prog m profile).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines
end Dreggference.Evm.P3Decision
