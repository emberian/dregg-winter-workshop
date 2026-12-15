-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.CompileSound
import Dsig.Tactics.StdAxioms

/-!
Packed GF192 field expressions for the binary Plonky3 verifier.
Include `fns` as the prefix of the program's internal functions. Reserve
scratch below 0x400. Call `init table` once at a constant base with 64 KiB
of free space. Wire words are little-endian polynomial-basis u64s. Each
packed byte has three pairs of bit planes in ascending coefficient order.
-/
namespace Dreggference.Evm.P3Wide
set_option autoImplicit false
open Dreggference.Evm EvmDsl

private def c := pushNat
private def op (n : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat n))
private def dup (n : Nat) := op (0x7f+n)
private def ld (i : Nat) := eMload (c i)
private def put (i : Nat) := mstore (c i)
def mask : Nat := (2^256-1)/255
def modulus : Nat := 2^256-2^56-2^24-2^16-1
def coeff : Nat := 2^200

-- Map X in the wire polynomial to ad3bdf55 + 3bfecd82 T in the
-- quadratic extension of GF32 with T²=T+x²⁵.
private def spread (x : Nat) :=
  (List.range 32).foldl (fun v i => v ||| (((x >>> i) &&& 1) <<< (8*i))) 0
private def nextPower (x : Nat) :=
  let a := x &&& mask
  let b := (x >>> 1) &&& mask
  let u := spread 0xad3bdf55
  let v := spread 0x3bfecd82
  let f := fun (k j : Nat) => (k*j % modulus) &&& mask
  let p := f a u
  (p ^^^ f coeff (f b v)) ||| ((p ^^^ f (a ^^^ b) (u ^^^ v)) <<< 1)
private def columns : Array Nat :=
  (List.range 63).foldl (fun xs _ => xs.push (nextPower xs.back!)) #[1]

def pack64 (x : Nat) : Nat :=
  (List.range 64).foldl (fun a i =>
    if x.testBit i then a ^^^ columns[i]! else a) 0

-- Grow one byte table by a factor of two. Keep the row base and
-- generator on the stack. Cover short prefixes exactly, then tile by 32.
private def extend (bit : Nat) : EvmStmt :=
  let n := 2^bit
  let loop := n > 32
  let tile := seqList ((List.range (min 32 n)).flatMap fun j =>
    [dup (if loop then 1 else 2), c (32*j), op 1, op 0x51,
     dup (if loop then 4 else 2), op 0x18,
     dup (if loop then 2 else 3), c (32*(n+j)), op 1, op 0x52])
  seqList [dup 1,c (4096+32*bit),op 1,op 0x51,
    if loop then seqList [
      dup 2,c (32*n),op 1,dup 3,
      whileDo (seqList [dup 2,dup 2,op 0x10]) (seqList [tile,c 1024,op 1]),
      op 0x50,op 0x50] else tile,
    op 0x50]

def init (table : Nat) : EvmStmt := seqList [
  seqList ((List.range 64).map fun j =>
    put (table + 8192*(j/8) + 4096 + 32*(j%8)) (c columns[j ^^^ 56]!)),
  c table,
  whileDo (eLt (dup 2) (c (table+65536))) (seqList [
    c 0,dup 2,op 0x52,seqList ((List.range 8).map extend),c 8192,op 1]),
  op 0x50]

private def readPacked (table n : Nat) (x : EvmStmt) : EvmStmt :=
  -- Shift after XORing all eight bytes of a limb. Keep one running
  -- sum below it, reducing both code size and work on Poly192 loads.
  let byteAt (k j depth : Nat) := [dup depth,c (187+8*j-64*k),op 0x1c,
    c 8160,op 0x16,c (table+8192*j),op 1,op 0x51]
  let chunk (k : Nat) :=
    let depth := if k == 0 then 1 else 2
    byteAt k 0 depth ++ ((List.range 7).flatMap fun j =>
      byteAt k (j+1) (depth+1) ++ [op 0x18]) ++
      (if k == 0 then [] else [c (2*k),op 0x1b,op 0x18])
  seqList ([x] ++ (List.range n).flatMap chunk ++ [op 0x90,op 0x50])

def readK (table : Nat) (src : EvmStmt) := readPacked table 1 (eCalldataLoad src)
def readF (table : Nat) (src : EvmStmt) := readPacked table 3 (eCalldataLoad src)
def readMem (table : Nat) (src : EvmStmt) := readPacked table 3 (eMload src)
def readMemK (table : Nat) (src : EvmStmt) := readPacked table 1 (eMload src)
def unpackK (table : Nat) (x : EvmStmt) := readPacked table 1 x
def unpackF (table : Nat) (x : EvmStmt) := readPacked table 3 x

def limb (x : EvmStmt) (j : Nat) :=
  eAnd (if j == 0 then x else eShr x (c j)) (c mask)
def f (x y : EvmStmt) := eAnd (eMulMod x y (c modulus)) (c mask)

-- Operands are held above a fixed mask and modulus. The raw MULMODs
-- are XORed before extracting the parity of each byte. See RowRadix.
private abbrev Expr := Nat → EvmStmt
private def slot (i : Nat) : Expr := fun h => dup (h-i)
private def add (a b : Expr) : Expr := fun h => eXor (a (h+1)) (b h)
private def prod (a b : Expr) : Expr := fun h =>
  eMulMod (a (h+2)) (b (h+1)) (slot 1 h)
private def parity (a : Expr) (i : Nat) : Expr := fun h =>
  let t := eAnd (a (h+1)) (slot 0 h)
  if i == 0 then t else eShl t (c i)

private def cubic (side : Nat) : EvmStmt :=
  let planes := [0,32].flatMap fun p =>
    let x := if side == 2 then seqList [ld p,dup 1,c 1,op 0x1c,op 0x18] else ld p
    -- Retain the source for the next two planes. The order on the stack
    -- after the swaps is low, middle, high.
    let split (i : Nat) := seqList [c (i+side%2),op 0x1c,dup (4+p/32*3+i/2),op 0x16]
    [x,dup 1,split 0,op 0x90,dup 1,split 2,op 0x90,c (4+side%2),op 0x1c,
      dup (5+p/32*3),op 0x16]
  let r (i : Nat) := slot (i+2)
  let cross (i j : Nat) := prod (add (r i) (r j)) (add (r (i+3)) (r (j+3)))
  let v := add (r 6) (r 11)
  let lo := parity (add v (add (r 7) (r 8))) 0
  let mid := parity (add v (r 9)) 2
  let hi := parity (add (r 6) (add (r 7) (r 10))) 4
  seqList ([c mask,c modulus] ++ planes ++ [
    prod (r 0) (r 3) 8, prod (r 1) (r 4) 9, prod (r 2) (r 5) 10,
    cross 0 1 11, cross 0 2 12, cross 1 2 13,
    lo 14,mid 15,op 0x18,hi 15,op 0x18,op 0x9d] ++ List.replicate 14 (op 0x50))

private def productFn : EvmFn :=
  let high (i : Nat) : Expr := fun h => eShl (f (limb (slot 1 (h+4)) i) (c coeff)) (c i)
  let lo := add (slot 0) (add (high 0) (add (high 2) (high 4)))
  let hi : Expr := fun h => eShl (add (slot 0) (slot 2) h) (c 1)
  {name := "_wideProduct",body := seqList [
    cubic 0,cubic 1,cubic 2,put 64 (add lo hi 3),op 0x50,op 0x50,op 0x50]}

private def pairSquare (j : Nat) : EvmStmt :=
  let lo := limb (ld 0) j
  let hi := limb (ld 0) (j+1)
  seqList [put 32 (f hi hi),
    put (96+16*j) (eXor (f lo lo) (eXor (f (ld 32) (c coeff)) (eShl (ld 32) (c 1))))]

private def squareFn : EvmFn := {name := "_wideSquare",body := seqList [
  pairSquare 0,pairSquare 2,pairSquare 4,
  put 64 (eOr (ld 96) (eOr (eShl (ld 160) (c 2))
    (eShl (eXor (ld 128) (ld 160)) (c 4))))]}

private def scaleFn : EvmFn :=
  let lane (i : Nat) := eShl (f (limb (ld 0) i) (ld 32)) (c i)
  {name := "_wideScale",body := put 64
    ((List.range 5).foldl (fun v i => eOr v (lane (i+1))) (lane 0))}

def fns : Array EvmFn := #[productFn,scaleFn,squareFn]

-- Evaluate both arguments before touching scratch, including nested calls.
private def binary (fn : Nat) (a b : EvmStmt) :=
  seqList [a,b,c 32,op 0x52,c 0,op 0x52,.callFn fn,ld 64]
def times (a b : EvmStmt) := binary 0 a b
def scale (x y : EvmStmt) := binary 1 x y
def square (x : EvmStmt) := seqList [put 0 x,.callFn 2,ld 64]

end Dreggference.Evm.P3Wide
