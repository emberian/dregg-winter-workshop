-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.RowPage

/-!
Static binary arithmetic price control. A page carries no authority. Each cell is
a GF(2^128), GF(2^192) or GF(2^256) value stored in 32 bytes, 4, 6 or 8 bit
planes in each byte. This is a new tower and the inputs are synthetic. The page compiler
specializes every live register and instruction at deployment.
-/
namespace Dreggference.Evm.RowBinary
set_option autoImplicit false
open Dreggference.Evm EvmDsl

private def op (n : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat n))
private def c := pushNat
private def ld (addr : Nat) := eMload (c addr)
private def put (addr : Nat) := mstore (c addr)
private def mask := (2^256-1)/255
-- Integer radix 256 reduction for x^32 + x^7 + x^3 + x^2 + 1.
private def modulus := 2^256 - 2^56 - 2^24 - 2^16 - 1
private def coeff := 2^200
-- x^25 squared, reduced under the same GF32 polynomial.
private def square := 2^(8*25) + 2^(8*21) + 2^(8*20) + 2^(8*18)

-- A stack expression has a local height at entry and produces one word.
private abbrev Expr := Nat → EvmStmt
private def atSlot (i : Nat) : Expr := fun h =>
  if i < h ∧ h ≤ i+16 then op (0x7f + h-i) else op 0xfe
private def lit (x : Nat) : Expr := fun _ => c x
private def plus (x y : Expr) : Expr := fun h => eXor (x (h+1)) (y h)
-- Keep integer coefficients through XORs. Only their parity matters.
-- Mask before a new multiplication or before packing the result.
private def raw (x y : Expr) : Expr := fun h =>
  eMulMod (x (h+2)) (y (h+1)) (c modulus)
private def parity (x : Expr) : Expr := fun h => eAnd (x (h+1)) (c mask)
private def lane (x : Expr) (i : Nat) : Expr := fun h =>
  if i = 0 then parity x h else eShl (parity x h) (c i)

-- Each pair leaves its low diagonal product and both coordinates before masking.
-- t² = t + x^25. The high coordinate is (a+b)(c+d) + ac.
private def pair (i : Nat) (a b u v : Expr) : List EvmStmt :=
  [raw a u i,
   plus (atSlot i) (raw (lit coeff) (parity (raw v b))) (i+1),
   plus (atSlot i) (raw (plus v u) (plus b a)) (i+2)]

private def expand (addr : Nat) : List EvmStmt :=
  (List.range 4).map fun i => eAnd
    (if i = 0 then ld addr else eShr (ld addr) (c i)) (c mask)

-- v² = v + x^25 t. Three quadratic products, two more constant products.
-- The ABI scratch slots are [A, B, result] followed by all live registers.
private def times : EvmFn :=
  let r := atSlot
  let e := plus (r 12) (raw (parity (r 16)) (lit square))
  let f := plus (r 13) (raw (parity (plus (r 15) (r 16))) (lit coeff))
  let g := plus (r 9) (r 12)
  let h := plus (r 10) (r 13)
  let z := plus (plus (lane h 3) (lane g 2)) (plus (lane f 1) (lane e 0))
  { name := "_times128"
    body := seqList (expand 0 ++ expand 32 ++
      pair 8 (plus (r 0) (r 2)) (plus (r 1) (r 3))
        (plus (r 4) (r 6)) (plus (r 5) (r 7)) ++
      pair 11 (r 0) (r 1) (r 4) (r 5) ++
      pair 14 (r 2) (r 3) (r 6) (r 7) ++
      [put 64 (z 17)] ++ List.replicate 17 (op 0x50)) }

-- The 192-bit comparison is K[z]/(z^3+z+1), K = GF(2^64).
-- Because 3 and 64 are coprime, the irreducible binary cubic stays
-- irreducible over K. First form three GF32 cubic products using the
-- two GF32 components of K. Output planes are 0,2,4 in each product.
private def planes (a : Nat) (side : Nat) :=
  (List.range 3).map fun i =>
    let x := if side = 2 then eXor (ld a) (eShr (ld a) (c 1)) else ld a
    let k := 2*i + side%2
    eAnd (if k = 0 then x else eShr x (c k)) (c mask)

private def cubic (side : Nat) : List EvmStmt :=
  let r := atSlot
  let cross := fun (i j : Nat) =>
    raw (plus (r i) (r j)) (plus (r (i+3)) (r (j+3)))
  -- diagonals in 6..8, pair products 01,02,12 in 9..11.
  let p := plus (r 6) (r 11)
  let q := plus (r 6) (r 7)
  let a := plus p (plus (r 7) (r 8))
  let b := plus p (r 9)
  let d := plus q (r 10)
  let value := plus (lane a 0) (plus (lane b 2) (lane d 4))
  planes 0 side ++ planes 32 side ++
    [raw (r 0) (r 3) 6, raw (r 1) (r 4) 7, raw (r 2) (r 5) 8,
     cross 0 1 9, cross 0 2 10, cross 1 2 11, value 12,
     op 0x9b] ++ List.replicate 12 (op 0x50)

private def times192 : EvmFn :=
  let r := atSlot
  let high := fun (i : Nat) => lane (raw (lit coeff)
    (parity (fun h => if i = 0 then r 1 h else eShr (r 1 h) (c i)))) i
  let lo := plus (r 0) (plus (high 0) (plus (high 2) (high 4)))
  let hi := fun h => eShl (plus (r 0) (r 2) h) (c 1)
  { name := "_times192"
    body := seqList (cubic 0 ++ cubic 1 ++ cubic 2 ++
      [put 64 (plus lo hi 3)] ++ List.replicate 3 (op 0x50)) }

-- w² = w + C t v with C = x^25. Product P, mixed product M and
-- high product H are computed by reusing the original 128-bit kernel.
-- [a,b,P,M] stay on the caller stack. H occupies memory slot 64.
private def times256 : EvmFn :=
  let cube := 2^(8*25) + 2^(8*17) + 2^(8*15) + 2^(8*11)
  let part (i : Nat) : Expr := fun _ =>
    eAnd (if i = 0 then ld 64 else eShr (ld 64) (c i)) (c mask)
  let a := part 0
  let b := part 1
  let d := part 2
  let e := part 3
  let lo := plus (lane (raw (lit cube) (plus d e)) 0)
    (lane (plus (raw (lit square) (plus d e)) (raw (lit cube) e)) 1)
  let hi := plus (lane (raw (lit square) (plus b e)) 2)
    (lane (raw (lit coeff) (plus (plus a b) (plus d e))) 3)
  let high (i : Nat) := eShr (ld i) (c 4)
  let output := plus (atSlot 2) (plus lo hi)
  let both := fun h => eShl (plus (atSlot 2) (atSlot 3) h) (c 4)
  { name := "_times256"
    body := seqList [ld 0, ld 32, .callFn 0, ld 64,
      put 0 (eXor (ld 0) (high 0)), put 32 (eXor (ld 32) (high 32)),
      .callFn 0, ld 64,
      put 0 (eShr (atSlot 0 4) (c 4)), put 32 (eShr (atSlot 1 4) (c 4)),
      .callFn 0, put 64 (plus output both 4),
      op 0x50, op 0x50, op 0x50, op 0x50] }

private def u16 (b : ByteArray) (i : Nat) : Nat :=
  256*b[i]!.toNat + b[i+1]!.toNat

private def cell (i : Nat) := 96 + 32*i

private def step (b : ByteArray) (i kernel : Nat) : EvmStmt :=
  let a := ld (cell (u16 b (i+1)))
  let d := ld (cell (u16 b (i+3)))
  let out := cell (u16 b (i+5))
  if b[i]! = 0 then put out (eXor a d)
  else seqList [put 0 a, put 32 d, .callFn kernel, put out (ld 64)]

def page (b : ByteArray) (start n regs : Nat) (bits : Nat) : EvmProg :=
  let size := c (32*regs)
  { fns := if bits = 256 then #[times, times256] else #[if bits = 192 then times192 else times]
    main := seqList ([calldataCopy (c 96) (c 0) size] ++
      ((List.range n).map fun j => step b (start+7*j) (if bits = 256 then 1 else 0)) ++
      [size, c 96, .halt .returnOp]) }

theorem page_refines (b : ByteArray) (start n regs : Nat) (bits : Nat) (code : ByteArray)
    (hc : (page b start n regs bits).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((page b start n regs bits).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms page_refines

def emit (bits : Nat) (path : String) : IO Unit := do
  let b ← IO.FS.readBinFile path
  let regs := u16 b 0
  let mut i := 4
  for j in [:u16 b 2] do
    let n := u16 b i
    i := i+2
    let prog := page b i n regs bits
    let code ← match prog.compile with
      | .ok bytes => pure bytes
      | .error e => throw (IO.userError s!"page {j} rejected: {e}")
    let .ok init := wrapCreationBytecode code | throw (IO.userError "init failed")
    IO.FS.writeBinFile s!"{path}.{j}" init
    i := i+7*n
  unless i == b.size do throw (IO.userError "trailing bytes")

end Dreggference.Evm.RowBinary

def main (args : List String) : IO Unit :=
  match args with
  | "--wide" :: files => files.forM (Dreggference.Evm.RowBinary.emit 192)
  | "--256" :: files => files.forM (Dreggference.Evm.RowBinary.emit 256)
  | files => files.forM (Dreggference.Evm.RowBinary.emit 128)
