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

def times192 : EvmFn :=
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

-- Validate the entire tape before expanding any page. Offsets are measured
-- in bytes, and indices relative to the returned (non-scratch) register area.
private def layout (b : ByteArray) : Except String (Array (Nat × Nat)) := do
  if b.size < 4 then throw "truncated header"
  let regs := u16 b 0
  let count := u16 b 2
  if regs == 0 || count == 0 then throw "empty register bank or page set"
  let mut pages := #[]
  let mut i := 4
  for j in [:count] do
    if i+2 > b.size then throw s!"page {j} missing length"
    let n := u16 b i
    i := i+2
    if i+7*n > b.size then throw s!"page {j} truncated"
    for k in [:n] do
      let pos := i+7*k
      if b[pos]! > 1 then throw s!"page {j} instruction {k} unknown operation"
      if u16 b (pos+1) ≥ regs || u16 b (pos+3) ≥ regs || u16 b (pos+5) ≥ regs then
        throw s!"page {j} instruction {k} register outside bank"
    pages := pages.push (i, n)
    i := i+7*n
  if i != b.size then throw "trailing bytes"
  return pages

private def sampleTape : ByteArray := ⟨#[0,3,0,2, 0,1,1,0,0,0,1,0,2, 0,1,0,0,1,0,2,0,0]⟩
#guard (layout sampleTape).isOk
#guard (List.range sampleTape.size).all fun n => !(layout (sampleTape.extract 0 n)).isOk
#guard !(layout (sampleTape.push 0)).isOk
#guard [17, 19, 21].all fun i => !(layout (sampleTape.set! i 3)).isOk
#guard !(layout (sampleTape.set! 15 2)).isOk

-- Differential vectors generated with row_binary.py's schoolbook field oracles
-- using Random(20261215). Run emitted bytes through Jaune, with aliased inputs,
-- repeated squaring and live registers across calls. Check the entire output.
private def checkPage (bits : Nat) (input expected : List Nat) : Bool :=
  let tape : ByteArray := ⟨#[
    1,0,0,0,1,0,4, 1,0,2,0,2,0,5, 1,0,4,0,4,0,0,
    1,0,0,0,1,0,1, 0,0,0,0,5,0,2, 1,0,2,0,3,0,3, 1,0,1,0,6,0,6]⟩
  match (page tape 0 7 7 bits).compile with
  | .error _ => false
  | .ok code =>
    let ctx := { Zku1.katCtx (input.flatMap Zku1.w32) with code := code }
    match Jaune.Frame.run ⟨0, ctx, Zku1.katState⟩ with
    | .ok e => !e.failed && e.output == expected.flatMap Zku1.w32
    | .error _ => false

#guard checkPage 128
  [
    0xd0407070e03010a0205050b01080e0a0700000b020001080e010c0a070c00,
    0x7080408000a0701040f000d0a050f0d000e0a0d010b0c04010c080c000e0b09,
    0x800000000000000000000000000000000000000000000000000000000000000,
    1]
  [
    0xb06000908000a090e0c020c06000e030c010a09000d0f06010f0c0002040309,
    0x60d03020d0d0a0d020e09000e0a0a0605070b00090509000b0f0906030a0d03,
    0xb0d05090d00090a080c020f05030e000c010a04000d0f00070f010b020f0802,
    0xb0d05090d00090a080c020f05030e000c010a04000d0f00070f010b020f0802,
    0x1080101010b08020a05030e0e0a020d0807040f050d0c0b0d0f0d01000e0e05,
    0xb05000500030306000003030300030000000d0000000606000d0b000b0b0b,
    0]

#guard checkPage 192
  [
    0x300d0407072e33110a3205152b11381e0a2720101b320001180e010c0a273c10,
    0x1d12390214122900092704170a010b2f14271e231c0e1b1d0c1f321334170e26,
    0x2000000000000000000000000000000000000000000000000000000000000000,
    1]
  [
    0x193f3319301b32302c200d280c3710042b39113529343b0a1736101d06391811,
    0x3b0a3d001a33110400171c090f24060c023c0c2f0227160036261e3a151b3f26,
    0x19172719241b323038200d280c3710042b39110929343b1e03362c3506113039,
    0x19172719241b323038200d280c3710042b39110929343b1e03362c3506113039,
    0x2263b1a25163a33171a0728170d311b06250a322b1906243d16142e32281d1d,
    0x2814001400000014000000000000000000003c0000001414003c2800282828,
    0]

#guard checkPage 256
  [
    0x708d448707ae73114af205d5ab51f8de0ae7a0d01bb2c04118ce81cc0ae7bc90,
    0x57542ee025446a70d299c175e2f0b22b25898798779336f7b337fc54ade5c3b9,
    0x8000000000000000000000000000000000000000000000000000000000000000,
    1]
  [
    0x231e61d61464cf4fc310b80a5ccbe3dda6bce72dea7a55bb16dcb09280aa99f,
    0x992e21fc51fc633e3a3bd2f4134374f22d80f708533482cfd9e54b9222628705,
    0x282b81d3f467ac294310bb693fabb0eda6ecba9dea2a536dc6d10bf28bc1a2c,
    0x282b81d3f467ac294310bb693fabb0eda6ecba9dea2a536dc6d10bf28bc1a2c,
    0x197592523e027382667be5e42e6c8bf40af8ce985cd011f174d4a011356e721b,
    0xb35e005e0036366800003636360533000505db0005006d6d00dbb600b6b3b3,
    0]

def emit (bits : Nat) (path : String) : IO Unit := do
  let b ← IO.FS.readBinFile path
  let pages ← IO.ofExcept (layout b)
  let mut artifacts := #[]
  for j in [:pages.size] do
    let (start, n) := pages[j]!
    let prog := page b start n (u16 b 0) bits
    let code ← match prog.compile with
      | .ok bytes => pure bytes
      | .error e => throw (IO.userError s!"page {j} rejected: {e}")
    let .ok init := wrapCreationBytecode code | throw (IO.userError "init failed")
    artifacts := artifacts.push init
  -- A fresh sibling directory gives one publish point per tape. A stale
  -- staging directory from an interrupted writer is never reused.
  let dest : System.FilePath := path ++ ".pages"
  let staging : System.FilePath := path ++ ".pages.pending"
  if ← dest.pathExists then throw (IO.userError s!"already published {dest}")
  IO.FS.createDir staging
  try
    for j in [:artifacts.size] do
      IO.FS.writeBinFile (staging / toString j) artifacts[j]!
    IO.FS.rename staging dest
  catch e =>
    IO.FS.removeDirAll staging
    throw e

end Dreggference.Evm.RowBinary

def main (args : List String) : IO Unit :=
  match args with
  | "--wide" :: files => files.forM (Dreggference.Evm.RowBinary.emit 192)
  | "--256" :: files => files.forM (Dreggference.Evm.RowBinary.emit 256)
  | files => files.forM (Dreggference.Evm.RowBinary.emit 128)
