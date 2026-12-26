-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabRun
import Dreggference.Evm.KeccakSlabMul

/-!
# The constraint evaluation of `KeccakSlabFront`, as register programs

Each `…S` is a function of the contract written in `KeccakSlabRun.S`, and each `…_eq` says by `rfl` that its statement is
that function's body.
-/

namespace Dreggference.Evm.KeccakSlab.Run
open Dreggference.Evm Dreggference.Evm.EvmDsl Dreggference.Evm.KeccakSlab
set_option autoImplicit false

/-! ## Words -/

/-- Register `i`, front slot `i`. -/
abbrev R (i : Nat) : Nat := 128 + i
abbrev Fr (i : Nat) : Nat := 656 + i

namespace X
def inc (i : Nat) : X := .add (.r i) (.k 1)
/-- Byte address of word `i` of the array at `b`, and the word. -/
def adr (b i : X) : X := .add b (.shl i (.k 5))
def idx (b i : X) : X := .m (adr b i)
def ge (a b : X) : X := .isz (.lt a b)
def le (a b : X) : X := .isz (.gt a b)
def ne (a b : X) : X := .isz (.eq a b)
def xors : List X → X
  | [] => .k 0
  | [x] => x
  | x :: l => .xor x (xors l)
end X

namespace S
def when' (c : X) (b : S) : S := .ite c b .skip
def unless' (c : X) (b : S) : S := .ite c .skip b
/-- `dst := a * b`. -/
def mulTo (dst : Nat) (a b : X) : S := .block [.set (R 0) a, .set (R 1) b, .call 1, .set dst (.r (R 2))]
def up (i : Nat) : S := .set i (X.inc i)
/-- The table `eq(z, ·)` at `dst`, of the `n` coordinates at `z`. -/
def eqFillTo (dst z n : X) : S := .block [.set (R 24) (.k 1), .set (R 19) dst, .set (R 20) z, .set (R 21) n, .call fnEqFill]
end S

open X S

/-! ## Kernels -/

/-- The product, straight-line code on the stack: it writes `rER` and nothing else. -/
def mulS : S := .raw fExtMul.body fun μ => put μ (R 2) (Mul.mulWord (μ (R 0)) (μ (R 1)))
theorem mul_eq : fExtMul.body = mulS.stmt := rfl

def nibbleX (n : Nat) : X := .and (if 4 * n < 5 then .shl (.r (R 25)) (.k (5 - 4 * n)) else .shr (.r (R 25)) (.k (4 * n - 5))) (.k 0x1e0)
def mleS : S := .set (R 27) (xors ((List.range 16).map fun n => .m (.add (.k (mNib + 512 * n)) (nibbleX n))))
theorem mle_eq : fMleU64.body = mleS.stmt := rfl

def nibblesS : S := .block [
  .set (R 30) (.k mNib), .set (R 31) (.r (R 26)),
  .loop (.lt (.r (R 30)) (.k (mNib + 16 * 512))) (.block (
    [.store (.r (R 30)) (.k 0)] ++
    ((List.range 15).map fun i =>
      let k := (i + 1).log2
      .store (.add (.r (R 30)) (.k (32 * (i + 1)))) (.xor (.m (.add (.r (R 30)) (.k (32 * (i + 1 - 2 ^ k))))) (.m (.add (.r (R 31)) (.k (32 * k)))))) ++
    [.set (R 30) (.add (.r (R 30)) (.k 512)), .set (R 31) (.add (.r (R 31)) (.k 128))]))]
theorem nibbles_eq : fNibbles.body = nibblesS.stmt := rfl

def eqFillS : S := .block [
  .store (.r (R 19)) (.r (R 24)),
  .set (R 28) (.k 0),
  .loop (.lt (.r (R 28)) (.r (R 21))) (.block [
    .set (R 1) (idx (.r (R 20)) (.r (R 28))),
    .set (R 30) (.shl (.k 1) (.r (R 28))),
    .set (R 29) (.k 0),
    .loop (.lt (.r (R 29)) (.r (R 30))) (.block [
      .set (R 0) (idx (.r (R 19)) (.r (R 29))),
      .call 1,
      .store (adr (.r (R 19)) (.add (.r (R 29)) (.r (R 30)))) (.r (R 2)),
      .store (adr (.r (R 19)) (.r (R 29))) (.xor (.r (R 0)) (.r (R 2))),
      S.up (R 29)]),
    S.up (R 28)])]
theorem eqFill_eq : fEqFill.body = eqFillS.stmt := rfl

def eqEvalS : S := .block [
  .set (R 24) (.k 1),
  .set (R 28) (.k 0),
  .loop (.lt (.r (R 28)) (.r (R 21))) (.block [
    .set (R 0) (.r (R 24)),
    .set (R 1) (xors [.k 1, idx (.r (R 22)) (.r (R 28)), idx (.r (R 23)) (.r (R 28))]),
    .call 1,
    .set (R 24) (.r (R 2)),
    S.up (R 28)])]
theorem eqEval_eq : fEqEval.body = eqEvalS.stmt := rfl

/-! ## Shifts -/

def dpS' : S :=
  let ak := idx (.r (Fr 53)) (.r (Fr 58))
  let bk := idx (.r (Fr 54)) (.r (Fr 58))
  let p10 := X.xor ak (.r (Fr 59))
  let p01 := X.xor bk (.r (Fr 59))
  .block [
    .set (Fr 58) (.k 0),
    .loop (.lt (.r (Fr 58)) (.k 6)) (.block [
      mulTo (Fr 59) ak bk,
      .set (Fr 60) (xors [.k 1, ak, bk]),
      .ite (.isz (.and (.shr (.r (Fr 55)) (.r (Fr 58))) (.k 1)))
        (.ite (.isz (.r (Fr 58)))
          (.block [.set (Fr 56) (.r (Fr 60)), .set (Fr 57) (.k 0)])
          (.block [mulTo (Fr 61) (.r (Fr 56)) (.r (Fr 60)), mulTo (Fr 56) (.r (Fr 57)) p10, .set (Fr 56) (.xor (.r (Fr 56)) (.r (Fr 61))), mulTo (Fr 57) (.r (Fr 57)) p01]))
        (.ite (.isz (.r (Fr 58)))
          (.block [.set (Fr 56) p10, .set (Fr 57) p01])
          (.block [mulTo (Fr 61) (.r (Fr 57)) (.r (Fr 60)), mulTo (Fr 57) (.r (Fr 56)) p01, .set (Fr 57) (.xor (.r (Fr 57)) (.r (Fr 61))), mulTo (Fr 56) (.r (Fr 56)) p10])),
      S.up (Fr 58)])]
theorem dp_eq : fDp.body = dpS'.stmt := rfl

/-- `dp` of the points at `a` and `b`, for the amount `s`. -/
def callDp (a b : Nat) (s : X) : List S := [.set (Fr 53) (.k a), .set (Fr 54) (.k b), .set (Fr 55) s, .call fnDp]

def srcS : S :=
  let dst := X.r (Fr 19)
  let a := X.r (Fr 14)
  let b := X.and dst (.k 31)
  let h := X.and dst (.k 32)
  .ite (.eq (.r (Fr 13)) (.k 4)) (.block [.set (Fr 21) (.k 1), .set (Fr 20) (.add h (.and (.add b a) (.k 31)))])
    (.ite (.eq (.r (Fr 13)) (.k 6)) (.block [.set (Fr 21) (ge b a), .set (Fr 20) (.sub (.add h b) a)])
      (.ite (.eq (.r (Fr 13)) (.k 7)) (.block [.set (Fr 21) (.lt (.add b a) (.k 32)), .set (Fr 20) (.add (.add h b) a)])
        (.block [.set (Fr 63) (.k errProofFormat), .call fnReject])))

def idS : S := .block [.set (R 22) (.k mROut), .set (R 23) (.k mRho), .set (R 21) (.k 6), .call fnEqEval, .set (Fr 18) (.r (R 24))]

/-- `dp` of two points, and what is read off it. -/
def viaDp (a b : Nat) (v : X) : S := .block (callDp a b (.r (Fr 14)) ++ [.set (Fr 18) v])

/-- An arithmetic right shift: the logical one, and bit 63 at the top positions. -/
def sarS : S := .block (callDp mRho mROut (.r (Fr 14)) ++ [.set (Fr 49) (.k 0), .set (Fr 19) (.sub (.k 64) (.r (Fr 14))),
  .loop (.lt (.r (Fr 19)) (.k 64)) (.block [.set (Fr 49) (.xor (.r (Fr 49)) (X.idx (.k mEqRJ) (.r (Fr 19)))), S.up (Fr 19)]),
  mulTo (Fr 49) (.r (Fr 49)) (.m (.k (mEqRhoJ + 63 * 32))),
  .set (Fr 18) (.xor (.r (Fr 56)) (.r (Fr 49)))])

/-- The sum over the bits that have a source. -/
def bitsS : S := .block [.set (Fr 18) (.k 0), .set (Fr 19) (.k 0),
  .loop (.lt (.r (Fr 19)) (.k 64)) (.block [
    srcS,
    when' (.r (Fr 21)) (.block [
      mulTo (Fr 49) (X.idx (.k mEqRJ) (.r (Fr 19))) (X.idx (.k mEqRhoJ) (.r (Fr 20))),
      .set (Fr 18) (.xor (.r (Fr 18)) (.r (Fr 49)))]),
    S.up (Fr 19)])]

def shiftS : S :=
  let tag := X.r (Fr 13)
  let arg := X.r (Fr 14)
  .block [
    .ite (.or (.isz tag) (.and (.isz arg) (.or (.lt tag (.k 4)) (.eq tag (.k 5))))) idS
      (.ite (.eq tag (.k 1)) (viaDp mROut mRho (.r (Fr 56)))
        (.ite (.eq tag (.k 2)) (viaDp mRho mROut (.r (Fr 56)))
          (.ite (.eq tag (.k 5)) (viaDp mRho mROut (.xor (.r (Fr 56)) (.r (Fr 57))))
            (.ite (.eq tag (.k 3)) sarS bitsS))))]
theorem shift_eq : fShiftBil.body = shiftS.stmt := rfl

/-! ## The key's rows -/

/-- The number whose `n` bytes, lowest first, are the top ones of a word. -/
def leX (n : Nat) (w : X) : X := (List.range n).foldl (fun acc k => .or acc (.shl (.and (.shr w (.k (248 - 8 * k))) (.k 0xff)) (.k (8 * k)))) (.k 0)

/-- The constant of side `σ` of row `i`, times the row's weight, goes to the side's sum. -/
def constSideS (σ : Nat) : S := .block [
  .set (Fr 12) (leX 8 (.cd (.add (.r (R 58)) (.add (.mul (.r (R 53)) (.k 24)) (.k (8 * σ)))))),
  when' (.r (Fr 12)) (.block [
    .set (R 25) (.r (Fr 12)), .call fnMleU64,
    mulTo (Fr 49) (.r (Fr 2)) (.r (R 27)),
    .set (660 + σ) (.xor (.r (660 + σ)) (.r (Fr 49)))])]

/-- One row, passed over when its 24 bytes of constants are zero. -/
def constRowS : S := .block [
  when' (.shr (.cd (.add (.r (R 58)) (.mul (.r (R 53)) (.k 24)))) (.k 64)) (.block [
    mulTo (Fr 2) (idx (.r (R 61)) (.shr (.r (R 53)) (.r (Fr 69)))) (idx (.r (Fr 71)) (.and (.r (R 53)) (.sub (.shl (.k 1) (.r (Fr 69))) (.k 1)))),
    constSideS 0, constSideS 1, constSideS 2]),
  S.up (R 53)]

def constS : S :=
  .block [
    eqFillTo (.r (R 61)) (adr (.k (mROut + 6 * 32)) (.r (Fr 69))) (.sub (.sub (.r 391) (.r (Fr 64))) (.r (Fr 69))),
    eqFillTo (.r (Fr 71)) (.k (mROut + 6 * 32)) (.r (Fr 69)),
    .set (R 26) (.k mEqRJ), .call fnNibbles,
    .set (Fr 4) (.k 0), .set (Fr 5) (.k 0), .set (Fr 6) (.k 0),
    .set (R 53) (.k 0),
    .loop (.lt (.r (R 53)) (.r (R 56))) constRowS,
    mulTo (Fr 49) (.r 389) (.r (Fr 5)),
    mulTo (Fr 50) (.r (Fr 1)) (.r (Fr 6)),
    mulTo (Fr 49) (.r (R 48)) (xors [.r (Fr 4), .r (Fr 49), .r (Fr 50)]),
    .set (R 49) (.xor (.r (R 49)) (.r (Fr 49)))]
theorem const_eq : fConst.body = constS.stmt := rfl

def csrX (lin : X) : X := leX 4 (.cd (.add (.r (R 59)) (.shl lin (.k 2))))

/-! ## The decoder of a term -/

/-- The word index of the term at the top of `s`. -/
def decW (s : Nat) : Nat := (s >>> 248) ||| (0xff00 &&& (s >>> 232))
/-- The four bytes after its low two: the index's upper two, the tag, the amount. -/
def decV (s : Nat) : Nat := 0xffffffff &&& (s >>> 208)
def decOk (W s : Nat) : Nat :=
  (if decW s < W then 1 else 0) &&& ((if (2 ^ 256 + decV s - 0x100) % 2 ^ 256 < 0x700 then 1 else 0) ||| (if decV s = 0 then 1 else 0))
/-- A tag's entry of `opParams`. -/
def decQ (v : Nat) : Nat := opParams >>> ((24 * (v >>> 8)) % 2 ^ 256)
def decLive (v : Nat) : Nat := if (if (0xff &&& (decQ v >>> 8)) < (0xff &&& v) then 1 else 0) = 0 then 1 else 0
def decMasked (v : Nat) : Nat := (0xff &&& decQ v) &&& (0xff &&& v)
def decCap (v : Nat) : Nat := 0xff &&& (decQ v >>> 16)
/-- The canonical amount: the masked one, capped. -/
def decAmt (v : Nat) : Nat := (((if decMasked v < decCap v then 1 else 0) * (decCap v ^^^ decMasked v)) % 2 ^ 256) ^^^ decCap v
def decArg (src v : Nat) : Nat := src ^^^ ((((v >>> 8) <<< 6) % 2 ^ 256) ^^^ decAmt v)

/-- What `decodeCode` does to the memory. -/
def decodeMem (μ : Mem) : Mem :=
  put (put (put (put (put μ (Fr 84) (((decW (μ (Fr 15)) >>> μ (Fr 70)) <<< 5) % 2 ^ 256)) (Fr 85) (((μ (Fr 86) &&& decW (μ (Fr 15))) <<< 5) % 2 ^ 256))
    (Fr 83) (decOk (μ (Fr 0)) (μ (Fr 15)))) (Fr 82) (decLive (decV (μ (Fr 15))))) (Fr 14) (decArg (μ (Fr 20)) (decV (μ (Fr 15))))

def decodeS : S := .raw (seqList decodeCode) decodeMem

/-- Byte address of entry `t` of the block's list. -/
def listX (t : X) : X := .add (.add (.r (Fr 7)) (.k 2048)) (.add (.shl t (.k 5)) (.shl (.shr t (.k 6)) (.k 11)))

/-- The slot's sums, placed and cleared at its first term. -/
def placeS : S := when' (.isz (.r (Fr 79))) (.block [
  .set (Fr 79) (.add (.r (Fr 7)) (.shl (.r (Fr 75)) (.k 12))),
  S.up (Fr 75), .store (.r (Fr 49)) (.r (Fr 79)), .zero (Fr 79) 64])

/-- A sum that the block has not touched starts at zero and is listed. -/
def listS : S := when' (ne (.shr (.r (Fr 80)) (.k 192)) (.r (Fr 76))) (.block [
  .set (Fr 80) (.shl (.r (Fr 76)) (.k 192)),
  .store (listX (.r (Fr 10))) (xors [.r (Fr 79), .shl (.r (Fr 14)) (.k 32), .shl (.r (Fr 84)) (.k 43)]),
  S.up (Fr 10)])

/-- A term's entry of the joint table goes to the sum of its slot and word block. -/
def addS : S := .block [
  .set (Fr 49) (adr (.r (Fr 8)) (.r (Fr 14))),
  .set (Fr 79) (.m (.r (Fr 49))),
  placeS,
  .set (Fr 79) (.add (.r (Fr 79)) (.r (Fr 84))),
  .set (Fr 80) (.m (.r (Fr 79))),
  listS,
  .store (.r (Fr 79)) (.xor (.r (Fr 80)) (.m (.add (.r (Fr 77)) (.r (Fr 85)))))]

/-- One term: decoded, checked and, when its op is not the zero map, added. -/
def termS : S := .block [
  .set (Fr 15) (.cd (.r (R 55))),
  decodeS,
  .need (.r (Fr 83)) errVk,
  when' (.r (Fr 82)) addS,
  .set (R 55) (.add (.r (R 55)) (.k 6))]

def sideS : S := .block [
  .set (Fr 16) (.r (Fr 11)),
  .set (Fr 17) (csrX (X.inc (R 54))),
  .need (le (.r (Fr 16)) (.r (Fr 17))) errVk,
  .need (le (.r (Fr 17)) (.r (R 57))) errVk,
  .set (R 55) (.add (.r (R 60)) (.mul (.r (Fr 16)) (.k 6))),
  .set (Fr 19) (.add (.r (R 60)) (.mul (.r (Fr 17)) (.k 6))),
  .set (Fr 20) (.mul (.r (Fr 51)) (.k 512)),
  .loop (.lt (.r (R 55)) (.r (Fr 19))) termS,
  .set (Fr 11) (.r (Fr 17)),
  S.up (R 54), S.up (Fr 51)]

def rowS : S := .block [
  .set (Fr 77) (.add (.r (Fr 73)) (.shl (.and (.r (R 53)) (.sub (.shl (.k 1) (.r (Fr 69))) (.k 1))) (.add (.r (Fr 70)) (.k 5)))),
  .set (Fr 51) (.k 0),
  .loop (.lt (.r (Fr 51)) (.k 3)) sideS,
  S.up (R 53)]

/-- The product of the high tables at a word block, made at its first entry of the block. -/
def highS : S := when' (ne (.shr (.r (Fr 80)) (.k 192)) (.r (Fr 76))) (.block [
  mulTo (Fr 80) (.r (Fr 2)) (.m (.add (.r (R 62)) (.r (Fr 50)))),
  .set (Fr 80) (.or (.r (Fr 80)) (.shl (.r (Fr 76)) (.k 192))),
  .store (.add (.r (Fr 74)) (.r (Fr 50))) (.r (Fr 80))])

/-- One listed sum: its product with the high tables goes to its slot's bucket. -/
def entryS : S := .block [
  .set (Fr 15) (.m (listX (.r (R 55)))),
  .set (Fr 50) (.shl (.shr (.r (Fr 15)) (.k 48)) (.k 5)),
  .set (Fr 80) (.m (.add (.r (Fr 74)) (.r (Fr 50)))),
  highS,
  mulTo (Fr 49) (.and (.m (.and (.r (Fr 15)) (.k 0xffffffff))) (.k m192)) (.and (.r (Fr 80)) (.k m192)),
  .set (Fr 50) (adr (.r (R 63)) (.and (.shr (.r (Fr 15)) (.k 32)) (.k 0xffff))),
  .store (.r (Fr 50)) (.xor (.m (.r (Fr 50))) (.r (Fr 49))),
  S.up (R 55)]

/-- The rows that agree above their low `fLa` bits. -/
def blockS : S := .block [
  S.up (Fr 76),
  .set (Fr 10) (.k 0),
  .set (Fr 78) (.add (.r (R 53)) (.shl (.k 1) (.r (Fr 69)))),
  when' (.gt (.r (Fr 78)) (.r (R 56))) (.set (Fr 78) (.r (R 56))),
  .loop (.lt (.r (R 53)) (.r (Fr 78))) rowS,
  .set (Fr 2) (idx (.r (R 61)) (.sub (.r (Fr 76)) (.k 1))),
  .set (R 55) (.k 0),
  .loop (.lt (.r (R 55)) (.r (Fr 10))) entryS]

def weightsS : S := .block [
  .zero (R 63) 1536, .zero (Fr 8) 1536, .zero (Fr 74) 64,
  .need (.isz (csrX (.k 0))) errVk,
  .set (Fr 11) (.k 0),
  .set (R 54) (.k 0),
  .set (Fr 75) (.k 0), .set (Fr 76) (.k 0),
  .set (R 53) (.k 0),
  .loop (.lt (.r (R 53)) (.r (R 56))) blockS,
  .need (.eq (.r (Fr 11)) (.r (R 57))) errVk]
theorem weights_eq : fWeights.body = weightsS.stmt := rfl

def foldOpS : S := .block [
  .set (R 45) (idx (.r (R 63)) (.r (R 53))),
  .set (R 46) (idx (.r (R 63)) (.add (.r (R 53)) (.k 512))),
  .set (R 47) (idx (.r (R 63)) (.add (.r (R 53)) (.k 1024))),
  when' (.or (.r (R 45)) (.or (.r (R 46)) (.r (R 47)))) (.block [
    mulTo (Fr 49) (.r 389) (.r (R 46)),
    mulTo (Fr 50) (.r (Fr 1)) (.r (R 47)),
    .set (Fr 51) (xors [.r (R 45), .r (Fr 49), .r (Fr 50)]),
    .set (Fr 13) (.shr (.r (R 53)) (.k 6)), .set (Fr 14) (.and (.r (R 53)) (.k 63)),
    .call fnShiftBil,
    mulTo (Fr 49) (.r (Fr 51)) (.r (Fr 18)),
    .set (Fr 3) (.xor (.r (Fr 3)) (.r (Fr 49)))]),
  S.up (R 53)]

def foldAllS : S := .block [
  .set (Fr 3) (.k 0), .set (R 53) (.k 0),
  .loop (.lt (.r (R 53)) (.k 512)) foldOpS,
  .set (R 22) (adr (.k (mROut + 6 * 32)) (.sub (.r 391) (.r (Fr 64)))), .set (R 23) (adr (.k (mRho + 6 * 32)) (.r (Fr 65))), .set (R 21) (.r (Fr 64)), .call fnEqEval,
  mulTo (Fr 28) (.r (R 48)) (.r (R 24)),
  mulTo (Fr 28) (.r (Fr 28)) (.r (Fr 3))]
theorem fold_eq : fFold.body = foldAllS.stmt := rfl

end Dreggference.Evm.KeccakSlab.Run
