-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.RowBinary
import Dreggference.Evm.RowTower

/-!
One arithmetic interface for the JSP2 and PanZK GF320 product tables.
The caller fixes a 32-byte public packet hash and a single-leaf postcard
Merkle cap. Reconstruct all challenges, check the projected quintic
product sumcheck and return a *pending* Plonky3 keccak64 weighted claim.
The separate PCS verifier must authenticate it at that root, with the
64 low weights 1,X,...,X^63. Wiring and packet validity are also due.
For residuals also project the public claimed sum after commitment,
and include eta times each result in the summand. The enclosing router
hashes the exact sum and operands into the externally fixed subject.
No Boolean result, storage, payment or theorem authority.
-/
namespace Dreggference.Evm.P3Products
set_option autoImplicit false
open Dreggference.Evm EvmDsl

private def c := pushNat
private def g (a : Nat) := eMload (c a)
private def put (a : Nat) := mstore (c a)
private def inc (a n : Nat) := put a (eAdd (g a) (c n))
private def need (p : EvmStmt) := require p "InvalidProductClaim()"
private def plus := eXor
private def times (dst : Nat) (x y : EvmStmt) :=
  seqList [put 0 x, put 32 y, .callFn 0, put dst (g 64)]

-- Conversion table and multiply scratch are shared with the two page emitters.
-- The wire carries three little-endian words. Two planes per word fit one slot.
private def frame := 0x400
private def src := 0x600
private def pos := 0x620
private def slot := 0x640
private def beta := 0x660
private def sigma := 0x680
private def weight := 0x6a0
private def draw := 0x6c0
private def buf := 0x700
private def a := 0x800
private def b := a+160
private def d := b+160
private def poly := 0xa00
private def random := 0xc00
private def out := 0x1000
private def point := out+65
private def encoded := point+17*24
private def width := 13*72+15*24
private def eta := 0x6e0
private def input := 4+65

private def fromWire : EvmFn :=
  {name := "_unpack192", body := seqList [
    put buf (c 0),
    seqList ((List.range 3).flatMap fun i => [
      put RowTower.word (eMload (eAdd (g src) (c (8*i)))),
      put buf (eOr (g buf) (eShl (RowTower.lookup 192 8) (c (2*i))))]),
    inc src 24]}

private def sample (len : Nat) :=
  seqList [put frame (eKeccakMem (c frame) (c (32+len))), put src (c frame),
           .callFn 1, put draw (g buf)]

private def readVector (dst count : Nat) :=
  seqList [put src (c (frame+32)), put slot (c dst),
    whileDo (eLt (g slot) (c (dst+count*32))) (seqList [
      .callFn 1, mstore (g slot) (g buf), inc slot 32])]

-- At the dot boundary the subject digest covers the exact raw operands
-- and the claimed five-limb sum. Neither may be chosen after beta.
private def startDot := seqList [
  sample 0, put eta (g draw),
  seqList ([4,3,2,1,0].map fun i => seqList [
    times sigma (g sigma) (g beta),
    put RowTower.word (eCalldataLoad (c (input+width+8*i))),
    put sigma (plus (g sigma) (RowTower.lookup 192 8))]),
  times sigma (g sigma) (g eta)]

private def replay (dot : Bool) :=
  let domain := (if dot then "JSP2/residual-dot/v1" else "JSP2/public-products/control/v1").toUTF8
  let offset := eSub (g pos) (c (input+72))
  let tag := domain.data.foldl (fun n byte => n*256+byte.toNat) 0
  seqList [
    put frame (c (tag*256^(32-domain.size))),
    calldataCopy (c (frame+domain.size)) (c 4) (c 65),
    put frame (eKeccakMem (c frame) (c (domain.size+65))),
    sample 0, put beta (g draw), if dot then startDot else seqList [], put slot (c random),
    whileDo (eLt (g slot) (c (random+13*32))) (seqList [
      sample 0, mstore (g slot) (g draw), inc slot 32]),
    put weight (c 1), put pos (c input),
    whileDo (eLt (g pos) (c (input+13*72))) (seqList [
      calldataCopy (c (frame+32)) (g pos) (c 72), inc pos 72,
      readVector a 3, sample 72,
      -- P3 takes the row coordinates in reverse order, then the four
      -- column coordinates in reverse order. Copy exactly 24 bytes.
      mcopy (eSub (c (point+12*24)) (eDiv offset (c 3)))
        (c frame) (c 24),
      times weight (g weight) (plus (c 1) (plus (g draw)
        (eMload (eAdd (c random) (eMul (eDiv offset (c 72)) (c 32)))))),
      times buf (g draw) (g (a+64)),
      times buf (g draw) (plus (g (a+32)) (g buf)),
      times buf (g draw) (plus (plus (g sigma) (g (a+32))) (plus (g (a+64)) (g buf))),
      put sigma (plus (g a) (g buf))]),
    calldataCopy (c (frame+32)) (c (input+13*72)) (c 360), readVector a 15]

-- A and B have five coefficients in Poly192 at the random point.
-- Compute the full convolution, reduce Y^5 = Y^2 + 1 and project
-- the five residual coefficients on powers of beta.
private def terminal (dot : Bool) :=
  let atDegree := fun i => poly+32*i
  seqList [
    seqList ((List.range 5).flatMap fun i => (List.range 5).map fun j =>
      let k := atDegree (i+j)
      seqList [times buf (g (a+32*i)) (g (b+32*j)),put k (plus (g k) (g buf))]),
    seqList ([8,7,6,5].flatMap fun i => [5,3].map fun n =>
      let k := atDegree (i-n)
      put k (plus (g k) (g (atDegree i)))),
    put buf (c 0),
    seqList ([4,3,2,1,0].map fun i =>
      seqList [times buf (g beta) (g buf),
        put buf (plus (g buf) (plus (g (atDegree i)) (g (d+32*i))))]),
    times buf (g buf) (g weight),
    if dot then seqList [
      put slot (c 0),
      seqList ([4,3,2,1,0].map fun i => seqList [
        times slot (g beta) (g slot), put slot (plus (g slot) (g (d+32*i)))]),
      times slot (g slot) (g eta), put buf (plus (g buf) (g slot))]
    else seqList [],
    need (eEq (g buf) (g sigma))]

private def collapse := seqList (
  (List.range 4).map fun j => seqList [
    sample (if j == 0 then 360 else 0),
    mcopy (c (point+(16-j)*24)) (c frame) (c 24),
    put pos (c a), put slot (c a),
    whileDo (eLt (g pos) (c (a+32*(16/2^j)))) (seqList [
      times buf (g draw) (plus (eMload (g pos)) (eMload (eAdd (g pos) (c 32)))),
      mstore (g slot) (plus (eMload (g pos)) (g buf)),inc pos 64,inc slot 32])])

-- The output is only three words. Apply the inverse linear map once
-- per word. Building a table of all 2,048 byte images would cost more.
private def unpack (back : List Nat) : EvmFn :=
  let bit := fun i => eAnd (eShr (g buf) (c (8*(i/2)+i%2))) (c 1)
  let value := back.zipIdx.foldl (fun v (x,i) => plus v (eMul (bit i) (c x))) (c 0)
  { name := "_unpack64", body := put buf (eShl value (c 192)) }

private def encode :=
  seqList ((List.range 3).flatMap fun i => [
    put buf (eShr (g a) (c (2*i))), .callFn 2, put (encoded+i*8) (g buf)])

def prog (forward back : List Nat) (dot : Bool) : EvmProg := {
  fns := #[RowBinary.times192, fromWire, unpack back]
  main := selectorDispatch [((if dot then "reduceDot()" else "reduceProducts()"),seqList [
    need (eIsZero eCallvalue), need (eEq eCalldataSize (c (input+width+(if dot then 40 else 0)))),
    need (eEq (eShr (eCalldataLoad (c 36)) (c 248)) (c 1)),
    RowTower.populate forward, calldataCopy (c out) (c 4) (c 65),
    replay dot, terminal dot, collapse, encode,
    c (65+18*24),c out,.halt .returnOp])] (revertErr "InvalidProductClaim()")
}

theorem prog_refines (forward back : List Nat) (dot : Bool) (code : ByteArray)
    (hc : (prog forward back dot).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((prog forward back dot).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines
end Dreggference.Evm.P3Products
