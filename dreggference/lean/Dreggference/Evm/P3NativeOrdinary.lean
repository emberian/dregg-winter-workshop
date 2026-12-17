-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3Wide

/-!
Ordinary Pool5 affine wiring. The caller supplies the transcript's u[22],
v[23], gamma in low-coordinate order as three little-endian u64 limbs
each, then the 44 public u64s. Return two packed P3Wide words: the
constant term and the matrix evaluation. This is a subcalculation only.

The compiler supplies the exact ordered tape, its digest and register
assignment. A second EvmDsl program stores the immutable words, fitting
both programs separately under the runtime code limit. An address, length
or digest mismatch fails before the first tape instruction is evaluated.
-/
namespace Dreggference.Evm.P3NativeOrdinary
set_option autoImplicit false
open Dreggference.Evm EvmDsl

private def c := pushNat
private def ld (a : Nat) := eMload (c a)
private def put (a : Nat) := mstore (c a)
private def add (a : EvmStmt) (k : Nat) := if k = 0 then a else eAdd a (c k)
private def inc (a k : Nat) := put a (add (ld a) k)
private def need (x : EvmStmt) := require x "InvalidOrdinary()"
private def pos := 0x400
private def dst := 0x420
private def endRun := 0x440
private def input := 0x460
private def tabPos := 0x480
private def wordSlot := 0x4a0
private def bound := 0x4c0
private def regs := 261 * 32
private def reg (i : Nat) := regs + i*32
private def tape := 0x30000
-- The initial conversion table is dead before reading the nibble table.
-- Later instructions may overwrite both. Registers 0 through 216 are
-- below the table, so retain their input values through public projection.
private def table := 0x5000

def book (size : Nat) (words : List Nat) : EvmProg := {
  fns := #[]
  main := seqList [
    need (eIsZero eCallvalue), need (eIsZero eCalldataSize),
    seqList (words.zipIdx.map fun (value,i) => put (32*i) (c value)),
    c size, c 0, .halt .returnOp]
}

private def fetch (addr size digest : Nat) := seqList [
  c size, c tape, c 0, c 0, c addr, eGas, .prim (.coreOp 0xfa),
  c pos, .prim (.coreOp 0x52),
  need (eAnd (ld pos) (eEq eReturndataSize (c size))),
  need (eEq (eKeccakMem (c tape) (c size)) (c digest))]

private def decode (scalarBytes : Nat) :=
  seqList [
    P3Wide.init table, put regs (c 0), put (reg 1) (c 1),
    put pos (c 0), put dst (c (reg 2)),
    whileDo (eLt (ld pos) (c scalarBytes)) (seqList [
      mstore (ld dst) (P3Wide.readF table (ld pos)),
      inc pos 24, inc dst 32])]

-- The prefix computes the 64 bit weights needed for public inputs.
-- Each instruction encodes a one-bit operation and 15-bit sources.
private def readAt (i : Nat) := eMload (add (ld pos) (4*i))
private def operand (i off : Nat) :=
  eAnd (eShr (readAt i) (c off)) (c 0xfffe0)
private def bitWeights (n first : Nat) :=
  let x := eMload (eAdd (c regs) (operand 0 235))
  let y := eMload (eAdd (c regs) (operand 0 219))
  seqList [
    put pos (c tape), put dst (c (reg n)),
    whileDo (eLt (ld pos) (c (tape+first))) (seqList [
      ifThenElse (eShr (readAt 0) (c 255))
        (mstore (ld dst) (P3Wide.times x y))
        (mstore (ld dst) (eXor x y)),
      inc pos 4, inc dst 32])]

-- Each of the sixteen tables maps a nibble to the XOR of its selected
-- bit weights. The two 32-word halves of the weights are discontiguous.
private def buildPart (start half : Nat) :=
  seqList [
    put input (c (reg start)), put tabPos (c (table+half*4096)),
    whileDo (eLt (ld tabPos) (c (table+(half+1)*4096))) (seqList [
      mstore (ld tabPos) (c 0),
      seqList ([32,64,128,256].map fun step => seqList [
        put wordSlot (eMload (ld input)), inc input 32,
        put bound (add (ld tabPos) step), put pos (ld tabPos),
        whileDo (eLt (ld pos) (ld bound)) (seqList [
          mstore (add (ld pos) step) (eXor (ld wordSlot) (eMload (ld pos))),
          inc pos 32])]),
      inc tabPos 512])]

private def publicWords (scalarBytes frameBytes : Nat) :=
  let nibble (j : Nat) :=
    let shift := 248 - 8*(j/2) + 4*(j%2)
    let atByte := eAnd (eShr (ld wordSlot) (c (shift-5))) (c 480)
    eMload (eAdd (c (table+512*j)) atByte)
  let bind := (List.range 15).foldl (fun acc i => eXor acc (nibble (i+1))) (nibble 0)
  seqList [
    put pos (c scalarBytes), put dst (c (reg (2+scalarBytes/24))),
    whileDo (eLt (ld pos) (c frameBytes)) (seqList [
      put wordSlot (eCalldataLoad (ld pos)), mstore (ld dst) bind,
      inc pos 8, inc dst 32])]

-- Each two-byte header gives the run length in bytes. The compiler
-- alternates XOR and multiplication and pre-adds the register base.
private def run (product : Bool) :=
  let step (i : Nat) :=
    let x := eMload (operand i 235)
    let y := eMload (operand i 219)
    mstore (add (ld dst) (32*i)) (if product then P3Wide.times x y else eXor x y)
  let width := 16
  seqList [
    put endRun (eShr (readAt 0) (c 240)), inc pos 2,
    put endRun (eAdd (ld endRun) (ld pos)),
    whileDo (eLe (add (ld pos) (4*width)) (ld endRun)) (seqList [
      seqList ((List.range width).map step), inc pos (4*width), inc dst (32*width)]),
    whileDo (eLt (ld pos) (ld endRun)) (seqList [step 0, inc pos 4, inc dst 32])]

structure Plan where
  size : Nat
  digest : Nat
  n : Nat
  first : Nat
  slots : Nat
  bits0 : Nat
  bits1 : Nat
  constantAt : Nat
  matrixAt : Nat

def progLayout (addr : Nat) (p : Plan) (scalarBytes frameBytes : Nat) : EvmProg :=
  let more := eLt (ld pos) (c (tape+p.size))
  { fns := P3Wide.fns
    main := seqList [
      need (eIsZero eCallvalue), need (eEq eCalldataSize (c frameBytes)),
      fetch addr p.size p.digest, decode scalarBytes, bitWeights p.n p.first,
      buildPart p.bits0 0, buildPart p.bits1 1, publicWords scalarBytes frameBytes,
      put pos (c (tape+p.first)), put dst (c (reg (p.n+p.first/4))),
      whileDo more (seqList [run false, whenDo more (run true)]),
      need (eEq (ld pos) (c (tape+p.size))), need (eEq (ld dst) (c (reg p.slots))),
      returnWords [ld (reg p.constantAt), ld (reg p.matrixAt)]] }

def prog (addr : Nat) (p : Plan) : EvmProg := progLayout addr p 1104 1456

-- Component entry points for the independent-child batch experiment.
-- Neither entry has payment authority. The projection must happen before
-- folding. The 44 bit projections are nonlinear in the original inputs.
def project (addr : Nat) (p : Plan) : EvmProg :=
  { fns := P3Wide.fns
    main := seqList [
      need (eIsZero eCallvalue), need (eEq eCalldataSize (c 1456)),
      fetch addr p.size p.digest, decode 1104, bitWeights p.n p.first,
      buildPart p.bits0 0, buildPart p.bits1 1, publicWords 1104 1456,
      c (90*32), c (reg 2), .halt .returnOp] }

-- The projected words now live in the extension field. The prefix only
-- depends on u, so running it again recreates all intermediate registers
-- for this single combined point without altering the folded inputs.
def combined (addr : Nat) (p : Plan) : EvmProg :=
  let more := eLt (ld pos) (c (tape+p.size))
  { fns := P3Wide.fns
    main := seqList [
      need (eIsZero eCallvalue), need (eEq eCalldataSize (c (90*32))),
      fetch addr p.size p.digest, put regs (c 0), put (reg 1) (c 1),
      calldataCopy (c (reg 2)) (c 0) (c (90*32)), bitWeights p.n p.first,
      whileDo more (seqList [run false, whenDo more (run true)]),
      need (eEq (ld pos) (c (tape+p.size))), need (eEq (ld dst) (c (reg p.slots))),
      returnWords [ld (reg p.constantAt), ld (reg p.matrixAt)]] }

theorem book_refines (size : Nat) (words : List Nat) (code : ByteArray)
    (hc : (book size words).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((book size words).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

theorem progLayout_refines (addr : Nat) (p : Plan) (scalarBytes frameBytes : Nat) (code : ByteArray)
    (hc : (progLayout addr p scalarBytes frameBytes).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((progLayout addr p scalarBytes frameBytes).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms progLayout_refines

theorem prog_refines (addr : Nat) (p : Plan) (code : ByteArray)
    (hc : (prog addr p).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((prog addr p).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms book_refines
#assert_std_axioms prog_refines

theorem combined_refines (addr : Nat) (p : Plan) (code : ByteArray)
    (hc : (combined addr p).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,s⟩) ((combined addr p).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty
#assert_std_axioms combined_refines


theorem project_refines (addr : Nat) (p : Plan) (code : ByteArray)
    (hc : (project addr p).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,s⟩) ((project addr p).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty
#assert_std_axioms project_refines

end Dreggference.Evm.P3NativeOrdinary
