-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3WideLine

/-!
# What the two AIR verifier contracts share

`P3NativeAir` (S03) and `P3ExitAir` (ExitP) replay the same gate and wiring reductions over the
same memory map; they differ in the number of coordinates, the call-data offsets and the
transcript's salting. This module holds what they have in common, once, parametric in the
relation:

* the memory map (`P3Wide` owns scratch below `0x400`; coordinate arrays are packed field values in
  32-byte slots) and the statement helpers;
* `advance stride load`: one sumcheck round from an ascending packet `c0, c2, …, cd`;
* `basisLn m`, `maskBasis m`: the mask basis word at the table point `v` (`m` high word
  coordinates), a straight-line block with constant words (`P3WideLine.Fx.k`);
* `expandMasks fields`: the field coordinates' equality table, entries `0 … fields - 1`;
* `maskWeight n fields`: the masks' weight at the point `u` (`n` coordinates); `closeLn` is its
  last five stores;
* `invoke`, `direct`, `finish`: the calls to the linked evaluators and the final check.

S03 has `n = 22`, 71 fields; ExitP `n = 20`, 65 fields.
-/

namespace Dreggference.Evm.P3AirCommon
set_option autoImplicit false
open Dreggference.Evm EvmDsl
open Dreggference.Evm.P3WideLine (Fx Ln)

def c := pushNat
def g (p : Nat) := eMload (c p)
def put (p : Nat) := mstore (c p)
def inc (p n : Nat) := put p (eAdd (g p) (c n))
def dec (p n : Nat) := put p (eSub (g p) (c n))
def slot (p : Nat) (j : EvmStmt) := eAdd (c p) (eShl j (c 5))
def entry (p : Nat) (j : EvmStmt) := eMload (slot p j)
def times := P3Wide.times
def must (p : EvmStmt) (n : Nat) :=
  unlessDo p (seqList [put 0 (c n), c 32, c 0, .halt .revertOp])

-- P3Wide owns scratch below 0x400. Coordinate arrays are packed field
-- values in 32-byte slots. The linked evaluators take 24-byte LE fields.
def j := 0x400
def pos := 0x420
def bytes := 0x440
def t := 0x460
def sigma := 0x480
def wt := 0x4a0
def gamma := 0x4c0
def eta := 0x4e0
def ptr := 0x500
def poly := 0x520
def linear := 0x540
def coef := 0x560
def a := 0x580
def b := 0x5a0
def d := 0x5c0
def tmp := 0x5e0
def k := 0x600
def mask := 0x620
def state := 0x800
def r := 0xa00
def u := 0xd00
def v := 0x1000
def raw := 0x1300
def aux := 0x1900
def table := 0x2400
def readF := P3Wide.readF table

def loop (n : Nat) (body : List EvmStmt) := seqList [
  put j (c 0), whileDo (eLt (g j) (c n)) (seqList (body ++ [inc j 1]))]

def pre (tag : Nat) := put (state-32) (c (0x445757503353303300+tag))
def squeeze (dst : Nat) := put dst (P3Wide.readMem table (c state))
def save (offset : Nat) :=
  mcopy (eAdd (c (raw+offset)) (eMul (g j) (c 24))) (c state) (c 24)

-- The ascending packet stores c0,c2,...,cd. Recover the linear term
-- from the running claim and start Horner at cd. The mask recurrence
-- uses the same circuit, with the previous mask as its incoming claim.
def advance (stride : Nat) (load : EvmStmt → EvmStmt) :=
  let first := eAdd (g pos) (c stride)
  seqList [
    put ptr (eSub (eAdd (g pos) (g bytes)) (c stride)),
    put poly (load (g ptr)), put linear (eXor (g sigma) (g poly)),
    whileDo (eGt (g ptr) first) (seqList [
      dec ptr stride, put coef (load (g ptr)),
      put linear (eXor (g linear) (g coef)),
      put poly (eXor (g coef) (times (g poly) (g t)))]),
    put poly (eXor (g linear) (times (g poly) (g t))),
    put sigma (eXor (load (g pos)) (times (g t) (g poly))),
    put pos (eAdd (g pos) (g bytes))]

-- Mask j occupies the first three words of a logical slot 4j past the
-- masks' base word. The low six bit coordinates select monomials
-- 1,X,...,X^63. The two limb coordinates select 1,Y,Y² in the packed
-- extension. The m high word coordinates are all one on the masks.
/-- Bit factor `i` of the mask basis word: `1 + v_i (X^(2^i) + 1)`. -/
def factor (i : Nat) : Fx :=
  .xor .one (.mul (.ld (v+32*i)) (.k (P3Wide.pack64 (1 <<< (1 <<< i)) ^^^ 1)))

/-- The mask basis word at `k`: six bit factors, the limb coordinates' word, then `m` high word
coordinates. -/
def basisLn (m : Nat) : Ln :=
  let lo := Fx.ld (v+6*32)
  let hi := Fx.ld (v+7*32)
  .seq [
    .put k (factor 0),
    .seq ((List.range 5).map fun i => .put k (.mul (.ld k) (factor (i+1)))),
    .put tmp (.mul lo hi),
    .put a (.xor .one (.xor lo (.xor hi (.ld tmp)))),
    .put a (.xor (.ld a) (.xor (.mul (.k 4) (.xor lo (.ld tmp)))
                             (.mul (.k 16) (.xor hi (.ld tmp))))),
    .put k (.mul (.ld k) (.ld a)),
    .seq ((List.range m).map fun i => .put k (.mul (.ld k) (.ld (v+32*(15+i)))))]

def maskBasis (m : Nat) : EvmStmt := (basisLn m).stmt

-- Expand only prefixes with a descendant in [0, fields-1]. The final
-- split also writes an unused sibling at slot fields when fields is odd.
-- A descending pass keeps each unread parent intact as the next level
-- replaces this one.
def expandMasks (fields : Nat) := seqList [
  put aux (c 1),
  seqList ((List.range 7).reverse.map fun i => seqList [
    put j (c (1 + ((fields - 1) >>> (i+1)))),
    whileDo (g j) (seqList [
      dec j 1, put a (entry aux (g j)),
      put b (times (g (v + 32*(i+8))) (g a)),
      put ptr (eAdd (c aux) (eShl (g j) (c 6))),
      mstore (g ptr) (eXor (g a) (g b)), mstore (eAdd (g ptr) (c 32)) (g b)])])]

/-- The masks' last five stores: the endpoint masks' combination of the first three table entries,
`u₀ (u₀ + 1)`, the mask word, and the claim restored. -/
def closeLn : Ln := .seq [
  .put a (.xor (.ld (aux+32)) (.mul (.ld gamma) (.ld (aux+64)))),
  .put a (.xor (.ld aux) (.mul (.ld gamma) (.ld a))),
  .put b (.mul (.ld u) (.xor (.ld u) .one)),
  .put mask (.mul (.ld k) (.xor (.mul (.ld eta) (.ld sigma)) (.mul (.ld a) (.ld b)))),
  .put sigma (.ld d)]

def maskWeight (n fields : Nat) := seqList [
  maskBasis (n - 15), expandMasks fields,
  put d (g sigma), put sigma (c 0), put pos (c (aux+96)),
  loop n [
    put t (entry u (g j)),
    put bytes (eAdd (c 96) (eMul (c 64) (eIsZero (g j)))),
    advance 32 eMload],
  closeLn.stmt]

def invoke (addr out err size : Nat) := seqList [
  c 64, c out, c size, c raw, c addr, eGas, .prim (.coreOp 0xfa),
  c tmp, .prim (.coreOp 0x52),
  must (g tmp) err, must (eEq eReturndataSize (c 64)) (err+1)]

def direct (regular ordinary sizeR sizeO : Nat) := seqList [
  invoke regular aux 2 sizeR, invoke ordinary (aux+64) 4 sizeO,
  put a (eXor (g aux) (g (aux+64))),
  put b (eXor (g mask) (eXor (g (aux+32)) (g (aux+96))))]

def finish (final : Nat) := seqList [
  put tmp (readF (c final)),
  must (eEq (eXor (g sigma) (times (g wt) (g a))) (times (g b) (g tmp))) 6]

end Dreggference.Evm.P3AirCommon
