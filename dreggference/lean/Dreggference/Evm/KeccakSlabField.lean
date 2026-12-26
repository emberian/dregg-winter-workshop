-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CompileSound
import Dreggference.Evm.KeccakSlabKatData
import Dsig.Tactics.StdAxioms

/-!
# `Dreggference.Evm.KeccakSlabField` — `Ext3 = GF(2^192)` arithmetic for the EVM slab verifier

The `SolanaKeccakSlab` argument (`dsig-solana-wire`) computes over the binary tower
`T_6 = GF(2^64)` (`T_{k+1} = T_k[X_k] / (X_k^2 + X_{k-1} X_k + 1)`) and
`Ext3 = T_6[Y] / (Y^3 + Y + 1)`. Tower multiplication has no cheap EVM form, but `T_6` is
isomorphic to the polynomial-basis field `P = GF(2)[X] / (f)`, `f = X^64 + X^4 + X^3 + X + 1`,
whose product is a carry-less multiplication and a two-step fold, and carry-less multiplication
has a fast form on the 256-bit `MUL`.

`alpha` is a root of `f` in `T_6`. The `GF(2)`-linear map `X^i ↦ alpha^i` is then a ring
homomorphism `P → T_6`, and it is bijective (`phi` below is its inverse on the 64 tower unit
vectors), so `phi : T_6 → P` is a field isomorphism. It fixes `GF(2)`, so it extends limb-wise to
`Ext3` (the modulus `Y^3 + Y + 1` has coefficients in `GF(2)`).

The verifier therefore converts each tower element once, where it enters (a proof element read
from calldata, a challenge squeezed from the transcript), and computes in `P` from then on. The
transcript and the Merkle hashes see the proof's own bytes where the hashed value is read from the
proof. Where the verifier computed the value itself, `KeccakSlabPcs.fToWire` converts it back
(`phiInv`).

## Representation

One `Ext3` element is one word, `c0 | c1 << 64 | c2 << 128` in the polynomial basis: addition is
one `XOR`, a load or store is one `MLOAD` / `MSTORE`.

## Multiplication (`fExtMul`)

Write `S = 2^128`. With the three slot pairings `(a0 + a2 S)(b0 + b2 S)`, `(a1 + a0 S)(b1 + b0 S)`,
`(a2 + a1 S)(b2 + b1 S)` taken modulo `2^256`, the low and high slots of the three carry-less
products hold `a0 b0`, `a0 b2 + a2 b0`, `a1 b1`, `a0 b1 + a1 b0`, `a2 b2` and `a1 b2 + a2 b1`: the five
coefficients of `a(Y) b(Y)`. The first pairing is the packed word as it is, the others are two shifts of it: a product
reads only the low 64 bits of each slot. Each carry-less product is computed with integer `MUL`s on the five
residue classes of bit positions mod 5 (`clmulClasses`): a class pair meets at most 13 times at a
position in one product, 26 times in a high slot that adds two, and `26 < 32`, so carries never
reach the next position of the class and one `AND` with the class mask removes them. That is 75
`MUL`s per `Ext3` product, and the whole product runs on the stack. The `Y^3 = Y + 1` fold is a few `XOR`s, and the
two-step `X` fold runs on two 128-bit lanes of one word at once.
-/

namespace Dreggference.Evm.KeccakSlab

set_option autoImplicit false

open Dreggference.Evm EvmDsl

/-! ## 1. Pure models -/

def m64 : Nat := 2 ^ 64 - 1
def m128 : Nat := 2 ^ 128 - 1
def m192 : Nat := 2 ^ 192 - 1

/-- Multiplication in the Binius tower level `T_k` (`2^k`-bit elements), as `dsig-solana-wire`
`gf16_mul` / `gf32_mul` / `gf64_mul` compute it (Karatsuba over `T_{k-1}`). -/
def tmul : Nat → Nat → Nat → Nat
  | 0, a, b => a &&& b &&& 1
  | k + 1, a, b =>
    let n := 2 ^ k
    let a0 := a % 2 ^ n
    let a1 := a / 2 ^ n
    let b0 := b % 2 ^ n
    let b1 := b / 2 ^ n
    let p0 := tmul k a0 b0
    let p1 := tmul k a1 b1
    let pm := tmul k (a0 ^^^ a1) (b0 ^^^ b1)
    let x := if k = 0 then 1 else 2 ^ (2 ^ (k - 1))
    let lo := p0 ^^^ p1
    let hi := pm ^^^ lo ^^^ tmul k p1 x
    lo ||| (hi <<< n)

/-- `T_6 = GF(2^64)` tower product. -/
def tmul64 (a b : Nat) : Nat := tmul 6 a b

/-- Carry-less product of two naturals below `2^64`. -/
def clmul (a b : Nat) : Nat :=
  (List.range 64).foldl (fun acc i => if b.testBit i then acc ^^^ (a <<< i) else acc) 0

/-- Two-step fold of a 128-bit carry-less product modulo `X^64 + X^4 + X^3 + X + 1`. -/
def red128 (x : Nat) : Nat :=
  let hi := x >>> 64
  let t := hi ^^^ (hi <<< 1) ^^^ (hi <<< 3) ^^^ (hi <<< 4)
  let th := t >>> 64
  (x &&& m64) ^^^ (t &&& m64) ^^^ th ^^^ (th <<< 1) ^^^ (th <<< 3) ^^^ (th <<< 4)

/-- Polynomial-basis `GF(2^64)` product. -/
def pmul (a b : Nat) : Nat := red128 (clmul a b)

/-- The root of `X^64 + X^4 + X^3 + X + 1` in `T_6` (found by trace splitting). -/
def alpha : Nat := 0x9b3d015ea4f228d4

/-- `phi(e_j)`: the polynomial-basis image of the tower unit vector `2^j`. -/
def phiCols : List Nat :=
  [0x0000000000000001, 0x19c9369f278adc02, 0x447175c8e9f2810b, 0xe5f0921e86ad769f,
   0xff6c97771e353011, 0xfc507fc9c3fd9647, 0x0152de67dfc6c786, 0x48ef16a879587d0a,
   0xf513d4e179e832f1, 0x05a332ffb8733023, 0xfc1c4594213211f3, 0xa6223c4c7f993d3e,
   0x13ea4f306fb3495a, 0x4ecec0dd3a52915b, 0xb815e197eeb93777, 0xf26bc45b59b2b030,
   0xe33be838b98e03a4, 0xe3c3f8e805124cab, 0x4759b8c877e900bd, 0xb55b7a3f17d6da77,
   0x4326bea068f20fac, 0xfe2918aa229b5216, 0xbeb6edc0a3e417b1, 0xac653eb28dc1318c,
   0x593631e41ac53590, 0x5c9e760f2cd8b757, 0xefaff81e688dba87, 0x18155a662daf7084,
   0x5ef2ef45514c7fe5, 0x49e4374edf9cb871, 0xfc53d75d754c1a5c, 0xad974578ce8755ed,
   0x33ddd371543390bb, 0x7c967b58c60301b2, 0x959a55ef6c7dce64, 0x5318036607f5c68d,
   0x23acbd9700bbc338, 0xa3b40d53e17116f5, 0xc80f970abe696b90, 0x40587183d28f6df0,
   0x6f7218859d19b1b1, 0xf2789fe20426a99b, 0x7f84a1efcc97e584, 0xa1cae12450fa4f14,
   0xf092299cf8914eea, 0x9e94e6375d6bdc3d, 0x5a17c8716d8c7055, 0x9d26f129ee2db55a,
   0x666069692a76825f, 0xefcb852ecc4bb683, 0x7f71e7c17827f442, 0x4d6d338b5623fb8c,
   0xbf1ab56857056532, 0x633a5a46fa5095dd, 0x0b43593d15d89a5f, 0x2aece89b748f3630,
   0xc93694ef590838f2, 0x13d97d389cd5ce6a, 0x60b0d6d1cb9714af, 0x8ed4b67eda14f149,
   0xefdde0741d024fb5, 0x25e6709311152203, 0x397495a3eb6373ac, 0x50f0234029f6e29e]

/-- `phi : T_6 → P` (`GF(2)`-linear, column `j` for tower bit `j`). -/
def phi (a : Nat) : Nat :=
  (List.range 64).foldl (fun acc j => if a.testBit j then acc ^^^ phiCols.getD j 0 else acc) 0

/-- `alpha^i` in `T_6`. -/
def alphaPow : Nat → Nat
  | 0 => 1
  | i + 1 => tmul64 (alphaPow i) alpha

/-- `f(alpha)` evaluated in the tower. -/
def fAtAlpha : Nat :=
  alphaPow 64 ^^^ alphaPow 4 ^^^ alphaPow 3 ^^^ alpha ^^^ 1

/-- `alpha` is a root of `f`. -/
theorem fAtAlpha_eq_zero : fAtAlpha = 0 := by decide +kernel

def pack3 (c0 c1 c2 : Nat) : Nat := c0 ||| (c1 <<< 64) ||| (c2 <<< 128)
def limb (w i : Nat) : Nat := (w >>> (64 * i)) &&& m64

/-- `Ext3` product in the tower, as `Ext3::mul_t` computes it (6-product Karatsuba). -/
def extMulT (a b : Nat) : Nat :=
  let (a0, a1, a2) := (limb a 0, limb a 1, limb a 2)
  let (b0, b1, b2) := (limb b 0, limb b 1, limb b 2)
  let d0 := tmul64 a0 b0
  let d1 := tmul64 a1 b1
  let d2 := tmul64 a2 b2
  let c1 := tmul64 (a0 ^^^ a1) (b0 ^^^ b1) ^^^ d0 ^^^ d1
  let c2 := tmul64 (a0 ^^^ a2) (b0 ^^^ b2) ^^^ d0 ^^^ d2 ^^^ d1
  let c3 := tmul64 (a1 ^^^ a2) (b1 ^^^ b2) ^^^ d1 ^^^ d2
  pack3 (d0 ^^^ c3) (c1 ^^^ c3 ^^^ d2) (c2 ^^^ d2)

/-- `Ext3` product in the polynomial basis (schoolbook, then `Y^3 = Y + 1`). -/
def extMulP (a b : Nat) : Nat :=
  let (a0, a1, a2) := (limb a 0, limb a 1, limb a 2)
  let (b0, b1, b2) := (limb b 0, limb b 1, limb b 2)
  let c0 := clmul a0 b0
  let c1 := clmul a0 b1 ^^^ clmul a1 b0
  let c2 := clmul a0 b2 ^^^ clmul a1 b1 ^^^ clmul a2 b0
  let c3 := clmul a1 b2 ^^^ clmul a2 b1
  let c4 := clmul a2 b2
  pack3 (red128 (c0 ^^^ c3)) (red128 (c1 ^^^ c3 ^^^ c4)) (red128 (c2 ^^^ c4))

/-- Limb-wise `phi` on a packed `Ext3`. -/
def phi3 (w : Nat) : Nat := pack3 (phi (limb w 0)) (phi (limb w 1)) (phi (limb w 2))

/-- The packed tower `Ext3` held in the first 24 bytes (little-endian limbs) of a 32-byte
big-endian word, as `CALLDATALOAD` or `KECCAK256` return it. -/
def wireExt3 (w : Nat) : Nat :=
  let byteAt (k : Nat) : Nat := (w >>> (8 * (31 - k))) &&& 0xff
  let limbAt (l : Nat) : Nat := (List.range 8).foldl (fun acc j => acc ||| (byteAt (8 * l + j) <<< (8 * j))) 0
  pack3 (limbAt 0) (limbAt 1) (limbAt 2)

/-- The 32-byte big-endian word whose first 24 bytes are the wire form of packed `Ext3` `e`
(`Ext3::to_bytes`), followed by `tail` (8 bytes). -/
def ext3Word (e tail : Nat) : Nat :=
  let limbBE (l : Nat) : Nat := (List.range 8).foldl (fun acc j => acc ||| (((limb e l >>> (8 * j)) &&& 0xff) <<< (8 * (7 - j)))) 0
  (limbBE 0 <<< 192) ||| (limbBE 1 <<< 128) ||| (limbBE 2 <<< 64) ||| (tail &&& m64)

/-! ## 2. Memory map and raw stack helpers -/

/-- Scalar register `i` (`0x1000 + 32 i`). -/
def reg (i : Nat) : Nat := 0x1000 + 32 * i

/-- Field-kernel registers. -/
def rEA : Nat := reg 0
def rEB : Nat := reg 1
def rER : Nat := reg 2
def rX : Nat := reg 3
def rY : Nat := reg 4
def rS1 : Nat := reg 5
def rS2 : Nat := reg 6
def rS3 : Nat := reg 7
def rT : Nat := reg 8
def rW : Nat := reg 9

/-- The eight `phi` byte tables: table `j` maps byte `b` to `phi(b << 8 j)`, 256 words each. -/
def tblPhi : Nat := 0x10000
def tblPhiEnd : Nat := tblPhi + 8 * 0x2000

def rawOp (b : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat b))
def dupN (i : Nat) : EvmStmt := rawOp (0x7f + i)
def swapN (i : Nat) : EvmStmt := rawOp (0x8f + i)
def popS : EvmStmt := rawOp 0x50
def opMul : EvmStmt := rawOp 0x02
def opAnd : EvmStmt := rawOp 0x16
def opOr : EvmStmt := rawOp 0x17
def opXor : EvmStmt := rawOp 0x18
def opShl : EvmStmt := rawOp 0x1b
def opShr : EvmStmt := rawOp 0x1c
def opAdd : EvmStmt := rawOp 0x01
def opMload : EvmStmt := rawOp 0x51
def opMstore : EvmStmt := rawOp 0x52

def ld (a : Nat) : EvmStmt := eMload (pushNat a)
def sw (a : Nat) (v : EvmStmt) : EvmStmt := mstore (pushNat a) v

def xorList : List EvmStmt → EvmStmt
  | [] => pushNat 0
  | [x] => x
  | x :: xs => eXor x (xorList xs)

/-- Bit positions `< width` congruent to `c` mod `m`. -/
def classMask (m width c : Nat) : Nat :=
  (List.range width).foldl (fun acc k => if k % m == c then acc ||| (1 <<< k) else acc) 0

/-- Class `c` of both 128-bit slots, operand side (positions `< 64` of each slot). -/
def maskW (c : Nat) : Nat := classMask 5 64 c ||| (classMask 5 64 c <<< 128)
/-- Class `e` of both 128-bit slots, product side. -/
def prodW (e : Nat) : Nat := classMask 5 128 e ||| (classMask 5 128 e <<< 128)

/-- The class-split carry-less product, as the bytecode computes it on one slot pairing:
`xor_{c,d} ((x & W_c) * (y & W_d) mod 2^256) & P_{c+d}`. -/
def slotProduct (x y : Nat) : Nat :=
  (List.range 5).foldl (fun acc c => (List.range 5).foldl (fun acc d =>
    acc ^^^ ((((x &&& maskW c) * (y &&& maskW d)) % 2 ^ 256) &&& prodW ((c + d) % 5))) acc) 0

/-- The grouped form the bytecode computes: per output class `e`, the XOR of the five unmasked
products, masked once. -/
def slotProductGrouped (x y : Nat) : Nat :=
  (List.range 5).foldl (fun acc e =>
    acc ^^^ (((List.range 5).foldl (fun g c =>
      g ^^^ (((x &&& maskW c) * (y &&& maskW ((e + 5 - c) % 5))) % 2 ^ 256)) 0) &&& prodW e)) 0

/-! ## 3. Field kernels -/

/-- The low 64 bits of both 128-bit lanes. -/
def lanesM64 : Nat := m64 ||| (m64 <<< 128)
/-- The low 4 bits of both 128-bit lanes. -/
def lanesM4 : Nat := 0xf ||| (0xf <<< 128)

/-- Function indices. -/
def fnInitPhi : Nat := 0
def fnExtMul : Nat := 1

/-- Columns `phi(2^(8 j + 4 h + q))`, `q < 4`, as one word (big-endian 64-bit slots). -/
def phiColWord (j h : Nat) : Nat :=
  (List.range 4).foldl (fun acc q => acc ||| (phiCols.getD (8 * j + 4 * h + q) 0 <<< (192 - 64 * q))) 0

/-- `fn 0`: build the eight `phi` byte tables (`T_j[b + 2^k] = T_j[b] ^ phi(2^(8 j + k))`). Table
`j`'s eight columns wait in its last two words, which only its last doubling (`k = 7`) overwrites,
after it has read its column. -/
def fInitPhi : EvmFn := {
  name := "_init_phi"
  body := seqList (
    ((List.range 8).map fun j =>
      let base := tblPhi + 0x2000 * j
      seqList [sw (base + 32 * 254) (pushNat (phiColWord j 0)), sw (base + 32 * 255) (pushNat (phiColWord j 1))]) ++ [
    sw rT (pushNat tblPhi),
    whileDo (eLt (ld rT) (pushNat tblPhiEnd)) (seqList [
      mstore (ld rT) (pushNat 0),
      sw rY (pushNat 0),
      whileDo (eLt (ld rY) (pushNat 8)) (seqList [
        -- column `k = rY`, the doubling's half `32 · 2^k` bytes, then `T[b + 2^k] = T[b] ^ col`
        sw rS1 (eAnd (eShr (eMload (eAdd (ld rT) (eAdd (pushNat (32 * 254)) (eShl (eShr (ld rY) (pushNat 2)) (pushNat 5)))))
          (eSub (pushNat 192) (eShl (eAnd (ld rY) (pushNat 3)) (pushNat 6)))) (pushNat m64)),
        sw rS2 (eShl (pushNat 32) (ld rY)),
        sw rX (ld rT),
        sw rS3 (eAdd (ld rT) (ld rS2)),
        whileDo (eLt (ld rX) (ld rS3)) (seqList [
          mstore (eAdd (ld rX) (ld rS2)) (eXor (eMload (ld rX)) (ld rS1)),
          sw rX (eAdd (ld rX) (pushNat 32))]),
        sw rY (eAdd (ld rY) (pushNat 1))]),
      sw rT (eAdd (ld rT) (pushNat 0x2000))])])
}

/-! ### The product, on the stack

A set of 25 products takes two words `X`, `Y` from the stack and leaves `slotProduct` of them: only the positions of the
class masks are read, the low 64 bits of each 128-bit lane, so a word may carry anything else. The three sets of a product
are `(a0, a2) (b0, b2)`, `(a1, a0) (b1, b0)` and `(a2, a1) (b2, b1)`: the first is the two packed words as they are,
the others are a shift each way. -/

/-- Stack positions (from 1 at the top) of the class words `x_c` and `y_d` that `splitCode` leaves. -/
def posX : List Nat := [8, 7, 6, 9, 5]
def posY : List Nat := [4, 3, 2, 10, 1]

/-- `[X, Y, ..] → [y_4, y_2, y_1, y_0, x_4, x_2, x_1, x_0, x_3, y_3, ..]`: the five classes of both words. The last class of a
word takes the word's own place. -/
def splitCode : List EvmStmt :=
  [dupN 1, pushNat (maskW 0), opAnd, dupN 2, pushNat (maskW 1), opAnd, dupN 3, pushNat (maskW 2), opAnd,
   dupN 4, pushNat (maskW 3), opAnd, swapN 4, pushNat (maskW 4), opAnd,
   dupN 6, pushNat (maskW 0), opAnd, dupN 7, pushNat (maskW 1), opAnd, dupN 8, pushNat (maskW 2), opAnd,
   dupN 9, pushNat (maskW 3), opAnd, swapN 9, pushNat (maskW 4), opAnd]

/-- Above the ten class words: per output class `e`, the XOR of the five products `(c, e - c)` unmasked, masked once
and added to the sum. A product's carries only land on positions of other classes, and `XOR` carries nothing between
products, so the class-`e` positions of the XOR are exact. -/
def classSumCode : List EvmStmt :=
  (List.range 5).flatMap fun e =>
    ((List.range 5).flatMap fun c =>
      let d := (e + 5 - c) % 5
      -- words above the ten classes: the sum so far (`e > 0`) and this class's products so far (`c > 0`)
      let k := (if e = 0 then 0 else 1) + (if c = 0 then 0 else 1)
      [dupN (posX.getD c 0 + k), dupN (posY.getD d 0 + k + 1), opMul] ++ (if c = 0 then [] else [opXor])) ++
    [pushNat (prodW e), opAnd] ++ (if e = 0 then [] else [opXor])

/-- `[X, Y, ..] → [slotProduct(X, Y), ..]`. -/
def setCode : List EvmStmt := splitCode ++ classSumCode ++ [swapN 10] ++ List.replicate 10 popS

/-- Push `(v >> down) | (v << up)` for the word `v` at stack position `k`. -/
def turnCode (k down up : Nat) : List EvmStmt :=
  [dupN k, pushNat down, opShr, dupN (k + 1), pushNat up, opShl, opOr]

/-- `red128` of each 128-bit lane of the word on top of the stack, in its place. -/
def red2Code : List EvmStmt :=
  let fold : List EvmStmt :=
    [dupN 1, pushNat 4, opShl, dupN 2, pushNat 3, opShl, opXor, dupN 2, pushNat 1, opShl, opXor, opXor]
  [dupN 1, pushNat 64, opShr, pushNat lanesM64, opAnd] ++ fold ++
  [dupN 1, pushNat 64, opShr, pushNat lanesM4, opAnd] ++ fold ++
  [swapN 1, pushNat lanesM64, opAnd, opXor, swapN 1, pushNat lanesM64, opAnd, opXor]

/-- `[a, b, ..] → [a b, a, b, ..]` for two packed `Ext3`. The sets leave `S_C = (a0 b0, a0 b2 + a2 b0)`,
`S_A = (a1 b1, a0 b1 + a1 b0)` and `S_B = (a2 b2, a1 b2 + a2 b1)`; with `Y^3 = Y + 1` the product's coefficients are
`lo S_C + hi S_B`, `hi S_A + hi S_B + lo S_B` and `hi S_C + lo S_A + lo S_B`, folded two lanes at a time. -/
def mulCode : List EvmStmt :=
  [dupN 2, dupN 2] ++ setCode ++
  turnCode 3 64 128 ++ turnCode 3 64 128 ++ setCode ++
  turnCode 4 128 64 ++ turnCode 4 128 64 ++ setCode ++
  -- [S_B, S_A, S_C]: the lanes (r0, r1), then r2
  [dupN 1, pushNat 128, opShl, dupN 2, opXor, dupN 3, opXor, pushNat (m128 <<< 128), opAnd,
   dupN 2, pushNat 128, opShr, opXor, dupN 4, pushNat m128, opAnd, opXor,
   swapN 3, pushNat 128, opShr, swapN 2, opXor, pushNat m128, opAnd, opXor] ++
  red2Code ++ [swapN 1] ++ red2Code ++
  [dupN 1, pushNat 64, opShr, swapN 1, pushNat m64, opAnd, opOr, swapN 1, pushNat 128, opShl, opOr]

/-- `fn 1`: `mem[rER] := mem[rEA] * mem[rEB]` in `Ext3` (polynomial basis, packed). -/
def fExtMul : EvmFn := {
  name := "_ext_mul"
  body := seqList ([ld rEB, ld rEA] ++ mulCode ++ [pushNat rER, opMstore, popS, popS])
}

/-- `phi3` of the wire `Ext3` in the top 24 bytes of the word on top of the stack, replacing it.
Each lookup is `MLOAD(T_j + ((w >> (243 - 64 l - 8 j)) & 0x1fe0))`. -/
def toPoly3Code : EvmStmt :=
  let lane (l : Nat) : List EvmStmt :=
    [pushNat 0] ++ ((List.range 8).flatMap fun j =>
      [dupN 3, pushNat (243 - 64 * l - 8 * j), opShr, pushNat 0x1fe0, opAnd,
       pushNat (tblPhi + 0x2000 * j), opAdd, opMload, opXor]) ++
    (if l = 0 then [opXor] else [pushNat (64 * l), opShl, opXor])
  seqList ([pushNat 0] ++ (List.range 3).flatMap lane ++ [swapN 1, popS])

/-- `phi` of the wire `GF(2^64)` in the top 8 bytes of the word on top of the stack. -/
def toPoly1Code : EvmStmt :=
  seqList ([pushNat 0] ++ ((List.range 8).flatMap fun j =>
      [dupN 2, pushNat (243 - 8 * j), opShr, pushNat 0x1fe0, opAnd,
       pushNat (tblPhi + 0x2000 * j), opAdd, opMload, opXor]) ++
    [swapN 1, popS])

/-! ## 4. Kernel test program and known answers (`EvmProg.eval`, Jaune semantics) -/

def fieldTestProg : EvmProg := {
  fns := #[fInitPhi, fExtMul]
  main := selectorDispatch [
    ("extMul(uint256,uint256)", seqList [
      sw rEA (eCalldataLoad (pushNat 4)), sw rEB (eCalldataLoad (pushNat 36)),
      .callFn fnExtMul, returnWords [ld rER]]),
    ("toPoly3(uint256)", seqList [
      .callFn fnInitPhi, eCalldataLoad (pushNat 4), toPoly3Code, pushNat rW, opMstore,
      returnWords [ld rW]]),
    ("toPoly1(uint256)", seqList [
      .callFn fnInitPhi, eCalldataLoad (pushNat 4), toPoly1Code, pushNat rW, opMstore,
      returnWords [ld rW]])
  ] (revertErr "InvalidTerms()")
}

def katCtx (calldata : List UInt8) : Jaune.CallContext :=
  { (default : Jaune.CallContext) with
    caller := 0x1111111111111111111111111111111111111111
    recipient := 0x2222222222222222222222222222222222222222
    calldata := calldata
    block := { (default : Jaune.BlockContext) with
      fork := .osaka, number := 1, timestamp := 1700000000, gasLimit := 30000000, chainId := 1 } }

def katState (gas : Nat) : Jaune.Frame.State :=
  { machine := { stack := [], memory := .empty, gasLeft := gas,
                 stateGas := { left := 0, baseline := 0, spilled := 0, committedSpill := 0 }, returnData := [] }
    world := { state := .empty, transientStorage := .empty }
    substate := { logs := [], refund := 0, selfDestructs := .emptyWithCapacity,
                  accessedAddresses := .emptyWithCapacity, accessedStorageKeys := .emptyWithCapacity,
                  touchedAccounts := .emptyWithCapacity }
    trail := { createdAccounts := .emptyWithCapacity } }

def sel (sig : String) : List UInt8 := natToBytesBE 4 (abiSelector32 sig).toNat
def w32 (n : Nat) : List UInt8 := natToBytesBE 32 n
def outWords (bs : List UInt8) : List Nat :=
  (List.range (bs.length / 32)).map fun i => bytesToNatBE ((bs.drop (32 * i)).take 32)

/-- Output of a successful run of `prog` on `calldata`, `none` when it reverts or halts. -/
def runProg (prog : EvmProg) (calldata : List UInt8) : Option (List UInt8) :=
  match prog.eval (katCtx calldata) (katState 1000000000) with
  | .ok e => if e.failed then none else some e.output
  | .error _ => none

def callExtMul (a b : Nat) : Option Nat :=
  (runProg fieldTestProg (sel "extMul(uint256,uint256)" ++ w32 a ++ w32 b)).bind fun o => (outWords o).head?

def chunk3 (xs : List Nat) : List Nat :=
  (List.range (xs.length / 3)).map fun i => pack3 (xs.getD (3 * i) 0) (xs.getD (3 * i + 1) 0) (xs.getD (3 * i + 2) 0)

-- The tower model is the Rust tower on the known answers.
#guard (Kat.gf64A.zip (Kat.gf64B.zip Kat.gf64C)).all fun (a, b, c) => tmul64 a b == c
#guard ((chunk3 Kat.extA).zip ((chunk3 Kat.extB).zip (chunk3 Kat.extC))).all fun (a, b, c) => extMulT a b == c
-- `phi` carries tower products to polynomial-basis products.
#guard (Kat.gf64A.zip (Kat.gf64B.zip Kat.gf64C)).all fun (a, b, c) => pmul (phi a) (phi b) == phi c
#guard ((chunk3 Kat.extA).zip ((chunk3 Kat.extB).zip (chunk3 Kat.extC))).all fun (a, b, c) =>
  extMulP (phi3 a) (phi3 b) == phi3 c
-- The slot-pairing product is the carry-less product on each slot pairing.
#guard ((chunk3 Kat.extA).zip (chunk3 Kat.extB)).all fun (a, b) =>
  let (a0, a1, b0, b1) := (limb a 0, limb a 1, limb b 0, limb b 1)
  slotProduct (a0 ||| (a1 <<< 128)) (b0 ||| (b1 <<< 128)) ==
    ((clmul a0 b0 ||| ((clmul a0 b1 ^^^ clmul a1 b0) <<< 128)) % 2 ^ 256)
-- The grouped masking equals the per-product masking.
#guard ((chunk3 Kat.extA).zip (chunk3 Kat.extB)).all fun (a, b) =>
  let (x, y) := (limb a 0 ||| (limb a 1 <<< 128), limb b 0 ||| (limb b 1 <<< 128))
  slotProductGrouped x y == slotProduct x y
#guard slotProductGrouped (m64 ||| (m64 <<< 128)) (m64 ||| (m64 <<< 128)) ==
  slotProduct (m64 ||| (m64 <<< 128)) (m64 ||| (m64 <<< 128))
-- The bytecode: `extMul` on polynomial-basis images, the conversions on wire words.
#guard ((chunk3 Kat.extA).zip ((chunk3 Kat.extB).zip (chunk3 Kat.extC))).all fun (a, b, c) =>
  callExtMul (phi3 a) (phi3 b) == some (phi3 c)
#guard (chunk3 Kat.extA).all fun a => wireExt3 (ext3Word a 7) == a
-- The conversions build 64 KiB of tables, which the Jaune interpreter runs too slowly for a
-- `#guard`; `evm/test/KeccakSlabKernels.t.sol` runs them on known answers.

#assert_std_axioms fAtAlpha_eq_zero

end Dreggference.Evm.KeccakSlab
