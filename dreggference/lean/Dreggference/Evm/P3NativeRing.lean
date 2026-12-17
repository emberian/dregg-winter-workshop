-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3Wide

/-!
Native Plonky3 bit-ring switch. The short entry expands six coordinates
to 64 interpolation weights. The full entry checks the tensor evaluation
and returns the claimed sum and the closing weight as two LE192 values.
The caller binds the high point, value and transcript draws.
-/
namespace Dreggference.Evm.P3NativeRing
set_option autoImplicit false
open Dreggference.Evm EvmDsl
open Dreggference.Evm.P3Wide (times square mask pack64)

private def c := pushNat
private def op (n : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat n))
private def ld (i : Nat) := eMload (c i)
private def put (i : Nat) := mstore (c i)
private def t (i : Nat) := ld (0x800 + 32*i)
private def set (i : Nat) := put (0x800 + 32*i)
private def add (x : EvmStmt) (n : Nat) := eAdd x (c n)
private def mul (x : EvmStmt) (n : Nat) := eMul x (c n)
private def shl (x : EvmStmt) (n : Nat) := eShl x (c n)
private def shr (x : EvmStmt) (n : Nat) := eShr x (c n)
private def plus := eXor
private def flip (x : EvmStmt) := plus x (c 1)
private def check (x : EvmStmt) := unlessDo x (seqList [c 0,c 0,.halt .revertOp])
private def loop (i start : Nat) (stop : EvmStmt) (step : Nat) (body : List EvmStmt) :=
  seqList [set i (c start), whileDo (eLt (t i) stop) (seqList (body ++ [set i (add (t i) step)]))]
private def call (i : Nat) : EvmStmt := .callFn (P3Wide.fns.size + i)
private def unary (i p : Nat) (x : EvmStmt) := seqList [put p x, call i,ld p]

-- Generate inverse columns by eliminating the forward map in the order
-- (byte 0 bit 0, byte 0 bit 1, ..., byte 31 bit 1).
private def bitPos (i : Nat) := 8*(i/2)+i%2
private def inverse : Array Nat := Id.run do
  let mut a := ((List.range 64).map fun i => pack64 (2^i) ||| (2^(256+i))).toArray
  for i in [:64] do
    let pos := bitPos i
    let mut j := i
    while j < 64 && !a[j]!.testBit pos do j := j+1
    a := a.swapIfInBounds i j
    for k in [:64] do
      if k != i && a[k]!.testBit pos then a := a.set! k (a[k]! ^^^ a[i]!)
  return a.map (· >>> 256)

private def reverse64 (x : Nat) :=
  (List.range 8).foldl (fun v i => 256*v + ((x >>> (8*i)) &&& 255)) 0

-- Polynomial arithmetic at code generation time only, modulo X^64+X^4+X^3+X+1.
private def prod64 (x y : Nat) : Nat := Id.run do
  let mut a := x
  let mut b := 0
  for i in [:64] do
    if y.testBit i then b := b ^^^ a
    a := (a <<< 1) ^^^ (if a.testBit 63 then 2^64+27 else 0)
  return b

private def sq64 (x : Nat) := prod64 x x
private def frob (x n : Nat) := (List.range n).foldl (fun a _ => sq64 a) x
private def inv5 := sq64 ((List.range 62).foldl (fun a _ => prod64 5 (sq64 a)) 5)

-- The first eight draws are the dual selector. The listed entries
-- are folding draws in most-significant coordinate order.
private structure Layout where
  highDraws : List Nat
  drawCount : Nat
  domain : String

private def Layout.high (l : Layout) := l.highDraws.length
private def Layout.pointEnd (l : Layout) := 24 + 24 * (l.high + 6)
private def Layout.drawStart (l : Layout) := l.pointEnd + 1536
private def Layout.adviceStart (l : Layout) := l.drawStart + 24 * l.drawCount

private def paymentLayout : Layout :=
  ⟨[31,30,29,28,27,26,25,24,23,20,19,18,17,14,13,12,11], 32, "P3Ring/native/v1"⟩

-- ExitP folds 7 (draws 11..17), then 3 (20..22), then the last 6 (23..28),
-- over 16 packed variables.
private def exitLayout : Layout :=
  ⟨[28,27,26,25,24,23,22,21,20,17,16,15,14,13,12,11], 29, "P3Ring/exit7/v04"⟩

private def eqs := 0x1000
private def table := 0x2000
private def cols := 0x4000
private def maps := 0x5000
private def powers := 0x7000
private def xs := 0x8000
private def ys := 0x8400
private def low (l : Layout) := ys+l.high*32
private def vars := 0x8800
private def nodes := 0x8a00
private def ctxBuf := 0x9000
private def shifts := 0xa000
private def bytesBase := 0xb000

-- Expand four seeds to sixteen XOR sums. The same lookup shape serves
-- incoming wire limbs, their inverse, and the Frobenius maps.
private def dup (i : Nat) := op (0x7f+i)
private def pop := op 0x50
private def expand : EvmFn :=
  let stage (b : Nat) :=
    let writes := (List.range (2^b)).flatMap fun i =>
      (if i == 0 then [dup 1] else [dup 2,c (32*i),op 1,op 0x51,dup 2,op 0x18]) ++
      [dup 3,c (32*(i+2^b)),op 1,op 0x52]
    seqList ([dup 2,c (32*b),op 1,op 0x51] ++ writes ++ [pop])
  {name := "_ringExpand", body := seqList [
    ld 0x420,ld 0x400,c 0,dup 2,op 0x52,
    seqList ((List.range 4).map stage),pop,pop]}

private def build (base : Nat) := seqList [
  put 0x400 (c base),put 0x420 (c cols),
  whileDo (eLt (ld 0x420) (c (cols+2048))) (seqList [
    call 0,put 0x420 (add (ld 0x420) 128),put 0x400 (add (ld 0x400) 512)])]

private def init := seqList [
  seqList ((List.range 64).map fun i => put (cols+32*i) (c (pack64 (2^(i ^^^ 56))))),
  build table]

-- The short entry only reads eighteen limbs. For the full entry
-- combine adjacent nibble tables, halving lookups on every subsequent
-- decode. Keep the low table, destination and high summand on the stack.
private def byteTables :=
  let tile := seqList ((List.range 16).flatMap fun i =>
    [op 0x82,c (32*i),op 1,op 0x51,op 0x81,op 0x18,op 0x82,c (32*i),op 1,op 0x52])
  seqList [
    set 1 (c bytesBase),loop 0 table (c (table+8192)) 1024 [
      loop 2 512 (c 1024) 32 [
        t 0,t 1,eMload (eAdd (t 0) (t 2)),tile,op 0x50,op 0x50,op 0x50,set 1 (add (t 1) 512)]]]

private def inverseTable : EvmFn :=
  {name := "_ringInverse", body := seqList [
    seqList ((List.range 64).map fun i => put (cols+32*i) (c (reverse64 inverse[i]!))),
    build maps]}

private def lookup (base start stride : Nat) (x : EvmStmt) :=
  seqList ([x,c 0] ++ ((List.range 16).flatMap fun i =>
    [op 0x81,c (start+stride*i),op 0x1c,c 480,op 0x16,c (base+512*i),
      op 1,op 0x51,op 0x18]) ++ [op 0x90,op 0x50])

private def decodeK := P3Wide.unpackK bytesBase
private def shortK := unary 1 0x440
private def decodeF := unary 2 0x460
private def readF (src : EvmStmt) := decodeF (eCalldataLoad src)
-- Multiplication by 65 combines each two consecutive bit pairs.
private def mapK (x : EvmStmt) := lookup maps 1 16 (mul (eAnd x (c (3*mask))) 65)
private def encode := unary 3 0x4a0
private def byV := unary 5 0x4c0

-- Multiplication by a single K limb. Across the three cubic slots
-- reuse both scalar planes and their sum. For T²=T+C, the product
-- (a+bT)(u+vT) has coefficients au+C·bv and au+(a+b)(u+v).
private def scaleKFn : EvmFn :=
  -- Stack prefix: mask, modulus, C, x, u, v, u+v, running sum.
  -- Each part appends a, b, au, high, low before merging the pair.
  let part (j : Nat) := seqList [
    dup 5,c j,op 0x1c,dup 9,op 0x16,
    dup 6,c (j+1),op 0x1c,dup 10,op 0x16,
    dup 9,dup 7,dup 4,op 9,
    dup 10,dup 6,dup 5,dup 5,op 0x18,op 9,dup 2,op 0x18,dup 12,op 0x16,c 1,op 0x1b,
    dup 11,dup 11,dup 13,dup 10,dup 7,op 9,dup 15,op 0x16,op 9,dup 3,op 0x18,dup 13,op 0x16,
    op 0x17,op 0x92,pop,pop,pop,c j,op 0x1b,op 0x17]
  {name := "_ringScaleK",body := seqList ([
    c mask,c P3Wide.modulus,c P3Wide.coeff,ld 0x500,
    P3Wide.limb (ld 0x520) 0,P3Wide.limb (ld 0x520) 1,dup 2,dup 2,op 0x18,c 0,
    part 0,part 2,part 4,c 0x500,op 0x52] ++ List.replicate 7 pop)}

private def scaleK (x y : EvmStmt) := seqList [x,put 0x520 y,c 0x500,op 0x52,call 6,ld 0x500]

private def commonFns : Array EvmFn := #[
  expand,
  {name := "_ringDecodeK",body := put 0x440 (lookup table 187 4 (ld 0x440))},
  {name := "_ringDecodeF",body := put 0x460 (P3Wide.unpackF bytesBase (ld 0x460))},
  {name := "_ringEncode",body :=
    let x := ld 0x4a0
    put 0x4a0 (eOr (shl (mapK x) 192) (eOr (shl (mapK (shr x 2)) 128) (shl (mapK (shr x 4)) 64)))},
  inverseTable,
  {name := "_ringByV",body :=
    let x := ld 0x4c0
    let hi := eAnd (shr x 4) (c (3*mask))
    put 0x4c0 (plus (shl (eAnd x (c (15*mask))) 2) (eOr hi (shl hi 2)))},
  scaleKFn]

-- Highest coordinate varies fastest. t 2 holds the current byte width.
private def extend (x : EvmStmt) := seqList [
  set 3 x,loop 1 eqs (add (t 2) eqs) 32 [
    set 4 (times (t 3) (eMload (t 1))),
    mstore (eAdd (t 1) (t 2)) (t 4),mstore (t 1) (plus (t 4) (eMload (t 1)))],
  set 2 (shl (t 2) 1)]

private def weights (endPos : Nat) :=
  let src := eSub (c (endPos-24)) (t 0)
  let x := if endPos == 144 then
    eOr (shortK (eCalldataLoad src)) (eOr
      (shl (shortK (eCalldataLoad (add src 8))) 2)
      (shl (shortK (eCalldataLoad (add src 16))) 4))
    else readF src
  seqList [
  put eqs (c 1),set 2 (c 32),
  loop 0 0 (c 144) 24 [extend x]]

private def shortEntry := seqList [
  weights 144,call 4,
  loop 0 0 (c 64) 1 [
    mstore (add (mul (t 0) 24) eqs) (encode (eMload (add (shl (t 0) 5) eqs)))],
  c 1536,c eqs,.halt .returnOp]

-- Each of the three 64x64 bit matrices is transposed in parallel.
private def swapBytes := seqList ([8,16,32].map fun d =>
  let m := c ((2^192-1)/(2^d+1))
  set 5 (eOr (shl (eAnd (t 5) m) d) (eAnd (shr (t 5) d) m)))

private def butterfly (d : Nat) :=
  let p := t 1
  let q := add p (32*d)
  seqList [set 0 (c eqs),whileDo (eLt (t 0) (c (eqs+2048))) (seqList [
    set 1 (t 0),whileDo (eLt p (add (t 0) (32*d))) (seqList [
      set 2 (eAnd (c ((2^192-1)/(1+2^d))) (plus (shr (eMload p) d) (eMload q))),
      mstore p (plus (eMload p) (shl (t 2) d)),mstore q (plus (eMload q) (t 2)),
      set 1 (add p 32)]),set 0 (add (t 0) (64*d))])]

private def validate (l : Layout) :=
  let limb := fun i => shr (eCalldataLoad (add (t 0) (l.pointEnd+512*i))) 192
  let src := add (t 1) eqs
  seqList [
    loop 0 0 (c 512) 8 [
      set 5 (eOr (limb 0) (eOr (shl (limb 1) 64) (shl (limb 2) 128))),swapBytes,
      mstore (add (shl (t 0) 2) eqs) (t 5)],
    seqList ([1,2,4,8,16,32].map butterfly),
    loop 0 eqs (c (eqs+2048)) 32 [
      set 5 (eMload (t 0)),swapBytes,
      mstore (t 0) (eOr (decodeK (shl (t 5) 192)) (eOr
        (shl (decodeK (shl (t 5) 128)) 2) (shl (decodeK (shl (t 5) 64)) 4)))],
    set 2 (c 2048),
    loop 0 0 (c 144) 24 [
      set 3 (readF (eSub (c (l.pointEnd-24)) (t 0))),
      loop 1 0 (t 2) 64 [
        set 4 (eMload src),
        mstore (add (shr (t 1) 1) eqs)
          (plus (t 4) (times (t 3) (plus (t 4) (eMload (add src 32)))))],
      set 2 (shr (t 2) 1)],
    check (eEq (ld eqs) (readF (c 0)))]

-- Three cubic dual coefficients. Slots 6..8 remain live across sumRows.
private def dualZ (a b : EvmStmt) := seqList [
  set 6 a,set 7 b,set 8 (times (t 6) (t 7)),
  set 7 (plus (t 7) (t 8)),set 8 (plus (t 6) (t 8)),
  set 6 (flip (plus (t 6) (t 7)))]

private def sumTensor (l : Layout) := seqList [
  weights (l.drawStart+192),dualZ (readF (c l.drawStart)) (readF (c (l.drawStart+24))),
  set 10 (c 0),
  loop 0 0 (c 3) 1 [
    set 3 (add (shl (t 0) 9) l.pointEnd),set 2 (c 0),
    loop 1 0 (c 512) 8 [
      set 2 (plus (t 2) (scaleK (eMload (add (shl (t 1) 2) eqs))
        (decodeK (eCalldataLoad (eAdd (t 3) (t 1))))))],
    set 10 (plus (t 10) (times (t 2) (eMload (add (shl (t 0) 5) (0x800+32*6)))))]]

-- The embedded generator d and its dual denominator have period 64.
-- Five consecutive extra entries let the six-coordinate scan wrap.
private def initPowers (folded : Bool) :=
  let start := if folded then 61 else 0
  seqList ((List.range (69-start)).map fun k =>
    let i := start+k
    put (powers+32*i) (c (pack64 (frob 2 i) ||| (pack64 (frob inv5 i) <<< 2))))

private def prep (l : Layout) :=
  let packed := c (l.highDraws.foldl (fun a b => 256*a+b) 0 <<< (8*(32-l.high)))
  let k := seqList [packed,t 0,op 0x1a]
  seqList [
    loop 0 0 (c l.high) 1 [
      mstore (add (shl (t 0) 5) xs) (readF (add (mul (t 0) 24) 24)),
      mstore (add (shl (t 0) 5) ys) (flip (readF (add (mul k 24) l.drawStart)))],
    loop 0 0 (c 8) 1 [
      mstore (add (shl (t 0) 5) (low l)) (readF (add (mul (t 0) 24) l.drawStart))]]

-- Six intervals reduce the sum to embeddings 189..191. All shifts
-- fix the cubic generator. 96 is quadratic conjugation, requiring no
-- table. On a GF32 basis element x, F(Tx) = F(x)·T + b, so storing
-- just the odd columns gives both images. Compress each byte to 2 bits.
private def compactImage (j n : Nat) :=
  let x := pack64 (frob inverse[2*j+1]! n)
  (List.range 32).foldl (fun v i => v ||| (((x >>> (8*i)) &&& 3) <<< (2*i))) 0

private def shiftMaps := seqList ([61,48,24,12,6,3].zipIdx.flatMap fun (n,i) =>
  (List.range 8).map fun j =>
    let x := (List.range 4).foldl (fun v k =>
      (v <<< 64) ||| compactImage (4*j+k) n) 0
    put (shifts + 256*i + 32*j) (c x))

-- Insert six zero bits between pairs, starting at the midpoint.
private def spreadImage (x : EvmStmt) :=
  let layer (k : Nat) :=
    let m := (List.range (32/k)).foldl (fun v i => v ||| ((2^(2*k)-1) <<< (8*i*k))) 0
    [dup 1,c (6*k),op 0x1b,op 0x17,c m,op 0x16]
  seqList ([x,c 192,op 0x1c] ++ [16,8,4,2,1].flatMap layer)

private def prepareShift (i : EvmStmt) := seqList [
  set 3 (add (shl i 8) shifts),
  loop 2 0 (c 32) 1 [
    spreadImage (eMload (eAdd (t 3) (shl (t 2) 3))),
    dup 1,add (shl (t 2) 6) (cols+32),op 0x52,c 1,op 0x1c,c mask,op 0x16,
    add (shl (t 2) 6) cols,op 0x52],
  build maps]

private def shiftFn : EvmFn :=
  let x := ld 0x4e0
  {name := "_ringShift",body := put 0x4e0
    (ifThenElse (t 15)
      (eOr (mapK x) (eOr (shl (mapK (shr x 2)) 2) (shl (mapK (shr x 4)) 4)))
      (plus x (eAnd (shr x 1) (c (21*mask)))))}

private def shift := unary 7 0x4e0

-- Interpolate each degree-25 line in Newton form at its new Keccak
-- challenge, then move the high coordinates and eight selectors.
private def foldLine (l : Layout) :=
  let pos := t 16
  let challenge := t 14
  let node := eMload (eSub (c (nodes+22*32)) (shl (t 0) 5))
  let x := eMload (t 0)
  seqList [
    set 1 (readF pos),set 2 (shift (plus (t 13) (t 1))),set 3 (readF (add pos 576)),
    loop 0 0 (c 23) 1 [
      set 3 (plus (readF (eSub (add pos 552) (mul (t 0) 24)))
        (times (t 3) (plus challenge node)))],
    set 13 (plus (t 1) (times challenge
      (plus (plus (t 2) (t 1)) (times (flip challenge) (t 3))))),
    loop 0 ys (c (ys+(l.high+8)*32)) 32 [mstore (t 0) (plus x (times challenge (plus x (shift x))))]]

private def foldAdvice (l : Layout) := seqList [
  shiftMaps,prepareShift (c 0),set 15 (c 1),
  loop 0 xs (c (xs+l.high*32)) 32 [mstore (t 0) (shift (eMload (t 0)))],
  seqList ((List.range 23).map fun i => put (nodes+32*i) (c (pack64 (i+2)))),
  set 11 (readF (c l.adviceStart)), set 13 (t 11),
  put ctxBuf (c (bytesToNatBE (asciiBytes l.domain) <<< 128)),
  calldataCopy (c (ctxBuf+16)) (c 0) (c (l.adviceStart+24)),
  put ctxBuf (eKeccakMem (c ctxBuf) (c (l.adviceStart+40))),
  loop 15 0 (c 6) 1 [
    set 16 (add (mul (t 15) 600) (l.adviceStart+24)),
    calldataCopy (c (ctxBuf+32)) (t 16) (c 600),
    put ctxBuf (eKeccakMem (c ctxBuf) (c 632)),set 14 (decodeF (ld ctxBuf)),
    whenDo (t 15) (prepareShift (t 15)),foldLine l]]

-- Dual polynomial evaluation. The full Horner part factors into six
-- terms. Only the first four weights contribute to the correction.
private def dualX :=
  let d := eMload (t 9)
  let byD := fun x => scaleK x d
  let z := eMload (add (t 0) vars)
  let a := ld eqs
  let b := ld (eqs+32)
  let g := ld (eqs+64)
  let h := ld (eqs+96)
  let q := plus (plus a (plus g h)) (byD (plus (plus b g) (byD (plus (plus a b) (byD a)))))
  seqList [
    set 1 (c 1),
    loop 0 0 (c 192) 32 [
      set 1 (times (t 1) (plus z (scaleK (flip z) (eMload (eAdd (t 9) (t 0))))))],
    scaleK (plus (t 1) q) (shr d 2)]

-- At embeddings i, i+64, i+128 the base field and the six-variable
-- dual weight coincide. Only the cubic generator changes. Advance the
-- high coordinates once per triple and multiply by the common weight once.
-- For x = a + bV + cV² the 64th Frobenius maps (a,b,c) to (a,c,b+c).
private def triple (l : Layout) :=
  let x := eMload (t 0)
  let y := eMload (add (t 0) (ys-xs))
  let twist := eOr (eAnd x (c (3*mask))) (eOr (eAnd (shr x 2) (c (12*mask)))
    (eAnd (plus x (shl x 2)) (c (48*mask))))
  let dual := plus (t 6) (byV (plus (byV (t 7)) (t 8)))
  let update := seqList [set 4 (t 7),set 7 (plus (t 7) (t 8)),set 8 (t 4)]
  seqList [
    set 16 dual,update,set 17 dual,update,set 18 dual,
    loop 15 0 (c 64) 1 [
      set 9 (add (shl (t 15) 5) powers),
      set 2 (t 16),set 3 (t 17),set 4 (t 18),
      set 16 (t 3),set 17 (t 4),set 18 (t 2),
      loop 0 xs (c (xs+l.high*32)) 32 [
        set 5 twist,
        set 2 (times (t 2) (plus x y)),
        set 3 (times (t 3) (plus (t 5) y)),
        set 4 (times (t 4) (plus (plus x (t 5)) (plus (eAnd x (c (3*mask))) y))),
        mstore (t 0) (square x)],
      set 12 (plus (t 12) (times (plus (t 2) (plus (t 3) (t 4))) dualX))],
    set 11 (t 12)]

private def closing (l : Layout) (folded : Bool) :=
  let x := eMload (t 0)
  let v := eMload (add (t 0) vars)
  seqList [
    dualZ (ld (low l)) (ld (low l+32)),
    loop 0 0 (c 192) 32 [mstore (add (t 0) vars) (eMload (eSub (c (low l+224)) (t 0)))],
    put eqs (c 1),set 2 (c 32),loop 0 0 (c 64) 32 [extend v],
    set 3 (c 1),loop 0 64 (c 192) 32 [set 3 (times (t 3) (flip v))],
    loop 0 eqs (c (eqs+128)) 32 [mstore (t 0) (times (t 3) x)],
    set 12 (c 0),
    if folded then seqList [loop 15 189 (c 192) 1 [
      set 9 (add (shl (eAnd (t 15) (c 63)) 5) powers),
      set 5 (plus (t 6) (byV (plus (byV (t 7)) (t 8)))),
      set 4 (t 7),set 7 (plus (t 7) (t 8)),set 8 (t 4),
      loop 0 xs (c (xs+l.high*32)) 32 [
        set 5 (times (t 5) (plus x (eMload (add (t 0) (ys-xs))))),
        mstore (t 0) (square x)],
      set 12 (plus (t 12) (times (t 5) dualX))],
    check (eEq (t 12) (t 13))] else triple l]

private def program (l : Layout) (folded : Bool) : EvmProg := {
  fns := P3Wide.fns ++ commonFns ++ if folded then #[shiftFn] else #[]
  main := seqList [
    check (eIsZero eCallvalue),
    check (eOr (eEq eCalldataSize (c 144)) (eEq eCalldataSize (c (l.adviceStart + if folded then 3624 else 0)))),
    init,whenDo (eEq eCalldataSize (c 144)) shortEntry,
    byteTables,validate l,sumTensor l,initPowers folded,prep l,
    if folded then foldAdvice l else seqList [],
    closing l folded,call 4,
    put 0 (encode (t 10)),put 24 (encode (t 11)),c 48,c 0,.halt .returnOp]
}

def prog (folded : Bool) := program paymentLayout folded

def exit := program exitLayout true

theorem prog_refines (folded : Bool) (code : ByteArray) (hc : (prog folded).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((prog folded).eval ctx s) :=
  evmCompile_sound_jaune_exit (prog folded) code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines
end Dreggference.Evm.P3NativeRing
