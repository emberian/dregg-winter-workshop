-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3Wide

/-!
Terminal WHIR constraints for the native 23-variable binary opening.

The caller fixes the rate and supplies the transcript draws, bit-ring
switch outputs, out-of-domain answers, sumcheck terms, final polynomial
and authenticated P3Fold outputs in the order of P3NativePCS.decide.
The last component consists of packed query values then packed Cantor
coordinates, most significant variable first. All other inputs are
little-endian Poly192 values. The point and the root are checked by
the enclosing verifier. This component alone has no receipt authority.
-/
namespace Dreggference.Evm.P3NativeConstraints
set_option autoImplicit false
open Dreggference.Evm EvmDsl

private def c := pushNat
private def op (n : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat n))
private def dup (n : Nat) := op (0x7f+n)
private def g (a : Nat) := eMload (c a)
private def put (a : Nat) := mstore (c a)
private def inc (a n : Nat) := put a (eAdd (g a) (c n))
private def dec (a n : Nat) := put a (eSub (g a) (c n))
private def need (x : EvmStmt) := require x "InvalidP3Constraints()"
private def times := P3Wide.times
private def plus := eXor

-- Memory below 0x400 belongs to P3Wide. The 103-slot array includes
-- the nine draws used only by the ring switch, which are skipped.
private def sigma := 0x400
private def weight := 0x420
private def src := 0x440
private def dst := 0x460
private def z := 0x480
private def eqVal := 0x4a0
private def lastVal := 0x4c0
private def lastPoint := 0x4e0
private def sumY := 0x500
private def sumW := 0x520
private def part := 0x540
private def ptr := 0x560
private def x := 0x580
private def y := 0x5a0
private def xy := 0x5c0
private def term := 0x5e0
private def data := 0x800
private def raw (i : Nat) := data + 32*i
private def poly := raw 71
private def coins := 0x1600
private def r (i : Nat) := coins + 32*i
private def buf := 0x1900
private def pairs := 0x2000
private def table := 0x3000
private def values := 2472
private def coinIds := [11,12,13,14,17,18,19,20,23,24,25,26,27,28,29,30,31]

private def decode := seqList [
  P3Wide.init table,
  put src (c (9*24)), put dst (c (raw 9)),
  whileDo (eLt (g src) (c values)) (seqList [
    mstore (g dst) (P3Wide.readF table (g src)), inc src 24, inc dst 32]),
  seqList (coinIds.zipIdx.map fun (j,i) => put (r i) (g (raw j)))]

-- The previous claim is h(0) + h(1). In characteristic two
-- h(t) = h(0) + t (claim + h(infinity) + t h(infinity)).
private def rounds (start count : Nat) := seqList (
  (List.range count).map fun j =>
    let i := start + j
    let t := g (r i)
    let top := g (raw (38+2*i))
    let linear := plus (plus (g sigma) top) (times t top)
    put sigma (plus (g (raw (37+2*i))) (times t linear)))

-- Suffix binding pairs the ascending powers z,z^2,... with the
-- remaining challenges in draw order. Eq(a,b) = 1+a+b.
private def ood (start draw : Nat) := seqList [
  put z (g (raw draw)), put eqVal (plus (c 1) (plus (g z) (g (r start)))),
  put src (c (r (start+1))),
  whileDo (eLt (g src) (c (r 17))) (seqList [
    put z (P3Wide.square (g z)),
    put eqVal (times (g eqVal) (plus (c 1) (plus (g z) (eMload (g src))))),
    inc src 32])]

-- The two batches use the last 13 and 9 coordinates of the same
-- vector. Cache six pairs of adjacent challenges once. Each pair
-- contributes the three operands a,b,ab in each of six GF32 planes.
private def mask := (2^256-1)/255
private def modulus := 2^256-2^56-2^24-2^16-1
private def cache := seqList [
  put src (c (r 4)), put dst (c pairs),
  whileDo (eLt (g src) (c (r 16))) (seqList [
    put x (eMload (g src)), inc src 32, put y (eMload (g src)), inc src 32,
    put xy (times (g x) (g y)),
    seqList ((List.range 6).flatMap fun i => [x,y,xy].zipIdx.map fun (p,j) =>
      mstore (eAdd (g dst) (c (32*(3*i+j)))) (eAnd (eShr (g p) (c i)) (c mask))),
    inc dst 576])]

-- Adjacent factors give (1+a*x)(1+b*y) = 1+a*x+b*y+ab*xy.
-- The caller derives x,y from the first 21 Cantor generators, all
-- in GF32, so every plane uses the same two scalar multipliers.
private abbrev Expr := Nat → EvmStmt
private def reg (i : Nat) : Expr := fun h => dup (h-i)
private def xorE (a b : Expr) : Expr := fun h => plus (a (h+1)) (b h)
private def parity (a : Expr) (i : Nat) : Expr := fun h =>
  let v := eAnd (a (h+1)) (reg 0 h)
  if i == 0 then v else eShl v (c i)

private def pairedProduct (constant : EvmStmt) :=
  -- Stack registers hold mask, modulus, x, y, xy and the cache pointer.
  -- All eighteen scalar products reuse those operands.
  let rawMul (i j : Nat) : Expr := fun h =>
    eMulMod (eMload (eAdd (reg 5 (h+3)) (c (32*(3*i+j)))))
      (reg (2+j) (h+1)) (reg 1 h)
  let lane (i : Nat) := parity (xorE (rawMul i 0)
    (xorE (rawMul i 1) (rawMul i 2))) i
  let result := (List.range 6).foldl (fun v i => xorE v (lane i))
    (fun _ => constant)
  seqList ([c mask, c modulus, g x, g y, g xy, g ptr,
    put term (result 6)] ++ List.replicate 6 (op 0x50))

private def pairFn : EvmFn :=
  { name := "_pairedSelector"
    body := seqList [
      dec lastPoint 32, put x (plus (c 1) (eCalldataLoad (g lastPoint))),
      dec lastPoint 32, put y (plus (c 1) (eCalldataLoad (g lastPoint))),
      put xy (eAnd (eMulMod (g x) (g y) (c modulus)) (c mask)),
      pairedProduct (c 1), inc ptr 576] }

-- Scalar multiplication by a GF32 coordinate. Preserve the shared wide
-- ABI, but hold the operands and reduction constants on the stack across
-- the six independent coefficient planes.
private def scaleFn : EvmFn :=
  let rawMul (i : Nat) : Expr := fun h =>
    let plane := eAnd (eShr (reg 2 (h+3)) (c i)) (reg 0 (h+2))
    eMulMod plane (reg 3 (h+1)) (reg 1 h)
  let result := (List.range 5).foldl (fun v i => xorE v (parity (rawMul (i+1)) (i+1)))
    (parity (rawMul 0) 0)
  { name := "_constraintScale"
    body := seqList ([c mask, c modulus, g 0, g 32, put 64 (result 4)] ++
      List.replicate 4 (op 0x50)) }

private def scale (a b : EvmStmt) := seqList [
  a, b, c 32, op 0x52, c 0, op 0x52,
  .callFn (P3Wide.fns.size+1), g 64]

-- The carried claim takes exponent zero. The new OOD claim takes
-- exponent one and the sampled query claims begin at exponent two.
private def batch (stage count valEnd pointEnd : Nat) :=
  let first := 4*stage
  let draw := 9+6*stage
  let alpha := g (raw (draw+1))
  let nextPair := EvmStmt.callFn P3Wide.fns.size
  seqList [
    put lastVal (c valEnd), put lastPoint (c pointEnd),
    put sumY (c 0), put sumW (c 0),
    whileDo (eGt (g lastVal) (c (valEnd-count*32))) (seqList [
      dec lastVal 32,
      put ptr (c (pairs+1152*(stage-1))), nextPair, put part (g term),
      whileDo (eLt (g ptr) (c (pairs+6*576))) (seqList [
        nextPair, put part (times (g part) (g term))]),
      dec lastPoint 32,
      put term (scale (g (r 16)) (plus (c 1) (eCalldataLoad (g lastPoint)))),
      put part (times (g part) (plus (c 1) (g term))),
      put sumY (times alpha (plus (g sumY) (eCalldataLoad (g lastVal)))),
      put sumW (times alpha (plus (g sumW) (g part)))]),
    ood first draw,
    put sigma (plus (g sigma) (times alpha (plus (g (raw (34+stage))) (g sumY)))),
    put weight (plus (g weight) (times alpha (plus (g eqVal) (g sumW)))),
    rounds first 4]

-- Check every remaining STIR claim on the 32 coefficients. The
-- direct evaluation uses a + x*b. The final multilinear evaluation
-- uses a + x*(a+b) on exactly the same vector.
private def stirCache := seqList ((List.range 8).map fun k => seqList (
  (List.range 6).flatMap fun i => (List.range 3).map fun j =>
    put (table+608*k+32*(3*i+j))
      (eAnd (eShr (g (poly+128*k+32*(j+1))) (c i)) (c mask))))

private def stirPairFn : EvmFn := { name := "_stirPair", body := seqList [
  pairedProduct (c 0),
  mstore (g dst) (plus (eMload (g src)) (g term)),
  inc src 128, inc dst 32, inc ptr 608] }

private def finalSTIR (valEnd pointEnd count : Nat) := seqList [
  stirCache,
  put lastVal (c valEnd), put lastPoint (c pointEnd),
  whileDo (eGt (g lastVal) (c (valEnd-count*32))) (seqList [
    -- Fuse the first two direct folds:
    -- a + x*b + y*c + (x*y)*d. Their coefficients are fixed across
    -- every query, so split them into GF32 planes only once.
    dec lastPoint 32, put x (eCalldataLoad (g lastPoint)),
    dec lastPoint 32, put y (eCalldataLoad (g lastPoint)),
    put xy (P3Wide.f (g x) (g y)),
    put src (c poly), put dst (c buf), put ptr (c table),
    seqList (List.replicate 8 (.callFn (P3Wide.fns.size+2))),
    seqList ((List.range 3).map fun k =>
      let j := k+2
      seqList [
        dec lastPoint 32, put x (eCalldataLoad (g lastPoint)),
        seqList ((List.range (16 / 2^j)).map fun i =>
          put (buf+32*i) (plus (g (buf+64*i)) (scale (g (buf+64*i+32)) (g x))))]),
    dec lastVal 32, need (eEq (g buf) (eCalldataLoad (g lastVal)))])]

private def finalMLE := seqList ((List.range 5).map fun j =>
  seqList ((List.range (16 / 2^j)).map fun i =>
    let a := g (poly+64*i)
    let b := g (poly+64*i+32)
    put (poly+32*i) (plus a (times (g (r (12+j))) (plus a b)))))

def prog (rate : Nat) : EvmProg :=
  let (n0,n1,n2) := if rate == 5 then (43,31,22) else (27,22,17)
  let positions := values+32*(n0+n1+n2)
  let second := positions+32*13*n0
  let third := second+32*9*n1
  let size := third+32*5*n2
  let alpha := g (raw 10)
  { fns := P3Wide.fns ++ #[pairFn, scaleFn, stirPairFn]
    main := seqList [
      need (c (if rate == 5 || rate == 8 then 1 else 0)),
      need (eIsZero eCallvalue), need (eEq eCalldataSize (c size)),
      decode, ood 0 9,
      put sigma (plus (g (raw 34)) (times alpha (g (raw 32)))),
      put weight (plus (g eqVal) (times alpha (g (raw 33)))),
      cache, rounds 0 4,
      batch 1 n0 (values+32*n0) second,
      batch 2 n1 (values+32*(n0+n1)) third,
      rounds 12 5, finalSTIR positions size n2, finalMLE,
      need (eEq (g sigma) (times (g weight) (g poly))),
      returnWords [c 1]] }

theorem prog_refines (rate : Nat) (code : ByteArray)
    (hc : (prog rate).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((prog rate).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines
end Dreggference.Evm.P3NativeConstraints
