-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.BinPcsTerminal

/-!
Carryless products of a 64-bit word and two packed 64-bit words.
Both inputs and outputs retain the original polynomial basis.
-/
namespace Dreggference.Evm.RowProduct
set_option autoImplicit false
open Dreggference.Evm EvmDsl Zku1

private def op (n : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat n))
private def dup (n : Nat) := op (0x7f+n)
private def c := pushNat
private def ld (a : Nat) := eMload (c a)
private def put (a : Nat) := mstore (c a)
private def mask (i : Nat) := (m64 / 15) <<< i

-- X^64 = 1 + X + X^3 + X^4 = (1 + X)(1 + X^3).
private def foldHi := [dup 1, c 1, op 0x1b, op 0x18,
  dup 1, c 3, op 0x1b, op 0x18]

private def reduceTo (dst : Nat) :=
  [dup 1, c 64, op 0x1c] ++ foldHi ++
  [dup 1, c 64, op 0x1c] ++ foldHi ++
  [op 0x18, op 0x18, c m64, op 0x16, c dst, op 0x52]

private def red : EvmFn := { name := "_row_red", body := seqList (ld vRX :: reduceTo vRY) }

private def blocks := [[0], [2], [0,2], [0,4], [2,4], [4]]

private def term (base : Nat) (offsets : List Nat) :=
  match offsets with
  | [] => c 0
  | i::is => is.foldl (fun x j => eXor x (ld (base+32*j))) (ld (base+32*i))

private def pop5 := List.replicate 5 (op 0x50)

private def masks := (List.range 4).map fun i => c ((2^256-1)/15*2^i)
private def splitY := (List.range 4).flatMap fun j => [dup (1+j), dup 6, op 0x16]
private def popMasks := List.replicate 4 (op 0x50)

-- Remove the first nibble from x. The remaining four residue classes
-- each contain exactly 15 bits. In each integer MUL the coefficient of
-- any power of 16 is bounded by 15, so no carry can hit the next nibble.
-- Its parity survives XOR before masking, including in the high lane.
-- Four single-bit products account for the removed nibble.
-- Stack, low to high: 4 masks, y, 4 classes of y, x, 4 classes of x.
-- The masks and y remain live for the next x. Only a partial XOR and
-- one residue group intervene when the output mask is selected.
private def product (x : EvmStmt) (dst : Nat) :=
  [x] ++
  ((List.range 4).flatMap fun i =>
    [dup (1+i), c (mask i - 2^i), op 0x16]) ++
  ((List.range 4).flatMap fun i =>
    let above := if i = 0 then 0 else 1
    [dup (5+above), c (2^i), op 0x16, dup (11+above), op 0x02] ++
    (if i = 0 then [] else [op 0x18])) ++
  ((List.range 4).flatMap fun e =>
    ((List.range 4).flatMap fun i =>
      let j := (e+4-i)%4
      let above := if i = 0 then 1 else 2
      [dup (4-i+above), dup (10-j+above), op 0x02] ++
      (if i = 0 then [] else [op 0x18])) ++
    [dup (16-e), op 0x16, op 0x18]) ++
  [c dst, op 0x52] ++ pop5

-- A standalone instance also serves the accumulated-convolution callers.
private def clmul : EvmFn := {
  name := "_row_clmul"
  body := seqList (masks ++ [ld vCB] ++ splitY ++ product (ld vCA) vCR ++ pop5 ++ popMasks)
}

-- A = A0 + A1 Y² + A2 Y⁴, each block is linear and A2 is constant.
-- Store each block product as P + Q Y, with P = a0 * (b0 + b1 Y)
-- and Q = a1 * (b0 + b1 Y). The 128-bit lanes cannot overlap.
-- The 11 intermediates start at mED, ending in the first output word.
-- Recombine all 11 into mXC before writing any output.
private def partials := seqList (
  masks ++
  (blocks.zipIdx.flatMap fun (indices,i) =>
    let high := (indices.map (·+1)).filter (· < 5)
    [if i = 5 then ld (mEB+128) else
      eOr (term mEB indices) (eShl (term mEB high) (c 128))] ++
    splitY ++
    product (term mEA indices) (mED+64*i) ++
    (if i = 5 then [] else product (term mEA high) (mED+64*i+32)) ++ pop5) ++
  popMasks)

-- Recombine D0,D1,M01,M02,M12,D2 using Cij=Mij+Di+Dj, then Y⁵=Y²+1.
-- Perform this reduction on both packed lanes at once, before the shift
-- by Y of the high lane. The shifted coefficient 4 wraps into 0 and 2.
private def combine : EvmStmt :=
  let sets := [[0,1,3,7,10], [1,2,8,10], [0,1,2,4,7,9,10], [1,2,3,5,8], [0,2,3,6,9,10]]
  let addr (i : Nat) := mXC+32*i
  let hi (i : Nat) := eShr (ld (addr i)) (c 128)
  seqList ((sets.zipIdx.map fun (s,i) => put (mXC+32*i) (term mED s)) ++
    ((List.range 5).flatMap fun i =>
      let low := eAnd (ld (addr i)) (c m128)
      let x := eXor low (hi ((i+4)%5))
      (if i = 2 then eXor x (hi 4) else x) :: reduceTo (mER+32*i)))

private def ext : EvmFn := { name := "_row_ext", body := seqList [partials, combine] }
def fns :=
  ((BinPcsTerminal.prog.fns.set! fnClmul2 clmul).set! fnRed red).set! fnExtMul ext

-- Run the ZKU1 wire vectors with all three replacement functions installed.
-- The original dispatcher shares the same memory slots and helper indices.
private def checkKernel (data : List UInt8) (want : List Nat) : Bool :=
  let testProg := { zku1Prog with fns := fns }
  match testProg.eval (katCtx data) katState with
  | .ok e => !e.failed && outWords e.output == want
  | .error _ => false

#guard (Kat.gf64A.zip (Kat.gf64B.zip Kat.gf64C)).all fun (a, b, want) =>
  checkKernel (sel "gf64Mul(uint256,uint256)" ++ w32 a ++ w32 b) [want]
#guard ((chunk 5 Kat.extA).zip ((chunk 5 Kat.extB).zip (chunk 5 Kat.extC))).all fun (a, b, want) =>
  checkKernel (sel "extMul(uint256[5],uint256[5])" ++ a.flatMap w32 ++ b.flatMap w32) want

-- The inlined product is cheaper than a call per packed pair, even
-- with per-term reduction. Keep the five reduced sums in mMSG. The
-- caller owns the operands mEA and mEB and may retain mCLAIM throughout.
def dotInit : EvmStmt := seqList ((List.range 5).map fun i => put (mMSG+32*i) (c 0))

def dotTerm : EvmStmt := seqList [
  .callFn fnExtMul,
  seqList ((List.range 5).map fun i =>
    put (mMSG+32*i) (eXor (ld (mMSG+32*i)) (ld (mER+32*i))))]

def dotFinish : EvmStmt := mcopy (c mER) (c mMSG) (c 160)

theorem mask4_class_sizes : ∀ i, i < 4 →
    ((List.range 64).filter (fun j => 4 ≤ j && j % 4 == i)).length = 15 := by
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with h | h | h | h <;> subst i <;> decide

#assert_std_axioms mask4_class_sizes

end Dreggference.Evm.RowProduct
