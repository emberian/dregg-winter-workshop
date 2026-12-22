-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabRun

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
end S

open X S

/-! ## Kernels -/

def pairX1 (v : X) : X := .or (.and v (.k m64)) (.and (.shl v (.k 64)) (.k (m64 <<< 128)))
def pairX2 (v : X) : X := .or (.and (.shr v (.k 64)) (.k m64)) (.and v (.k (m64 <<< 128)))
def pairX3 (v : X) : X := .or (.shr v (.k 128)) (.shl (.and v (.k m64)) (.k 128))

def foldS : List S := [
  .set (R 3) (.and (.shr (.r (R 8)) (.k 64)) (.k lanesM64)),
  .set (R 4) (xors [.r (R 3), .shl (.r (R 3)) (.k 1), .shl (.r (R 3)) (.k 3), .shl (.r (R 3)) (.k 4)]),
  .set (R 3) (.and (.shr (.r (R 4)) (.k 64)) (.k lanesM4)),
  .set (R 8) (xors [.and (.r (R 8)) (.k lanesM64), .and (.r (R 4)) (.k lanesM64), .r (R 3), .shl (.r (R 3)) (.k 1), .shl (.r (R 3)) (.k 3), .shl (.r (R 3)) (.k 4)])]

/-- The slot product of the words at `rX` and `rY`. -/
def slotS (dst : Nat) (g : Nat → Nat → Nat) : S := .raw (slotProductCode (32 * dst)) fun μ => put μ dst (g (μ (R 3)) (μ (R 4)))

def mulS (g : Nat → Nat → Nat) : S := .block [
  .set (R 3) (pairX1 (.r (R 0))), .set (R 4) (pairX1 (.r (R 1))), slotS (R 5) g,
  .set (R 3) (pairX2 (.r (R 0))), .set (R 4) (pairX2 (.r (R 1))), slotS (R 6) g,
  .set (R 3) (pairX3 (.r (R 0))), .set (R 4) (pairX3 (.r (R 1))), slotS (R 7) g,
  .set (R 9) (.shr (.r (R 6)) (.k 128)),
  .set (R 2) (.and (.r (R 7)) (.k m128)),
  .set (R 8) (xors [.r (R 5), .r (R 9), .shl (.xor (.r (R 9)) (.r (R 2))) (.k 128)]),
  .block foldS,
  .set (R 5) (.or (.and (.r (R 8)) (.k m64)) (.shr (.r (R 8)) (.k 64))),
  .set (R 8) (xors [.and (.r (R 6)) (.k m128), .shr (.r (R 7)) (.k 128), .r (R 2)]),
  .block foldS,
  .set (R 2) (.or (.r (R 5)) (.shl (.r (R 8)) (.k 128)))]

theorem mul_eq (g : Nat → Nat → Nat) : fExtMul.body = (mulS g).stmt := rfl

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

def constS : S :=
  .block ([
    .block [.set (R 24) (.k 1), .set (R 19) (.r (R 61)), .set (R 20) (.k (mROut + 6 * 32)), .set (R 21) (.sub (.r 391) (.r (Fr 64))), .call fnEqFill],
    .set (R 26) (.k mEqRJ), .call fnNibbles,
    .set (Fr 4) (.k 0), .set (Fr 5) (.k 0), .set (Fr 6) (.k 0),
    .set (R 53) (.k 0),
    .loop (.lt (.r (R 53)) (.r (R 56))) (.block ([
      .set (Fr 2) (idx (.r (R 61)) (.r (R 53)))] ++
      ([Fr 4, Fr 5, Fr 6].zipIdx.map fun (acc, side) => S.block [
        .set (Fr 12) (leX 8 (.cd (.add (.r (R 58)) (.add (.mul (.r (R 53)) (.k 24)) (.k (8 * side)))))),
        when' (.r (Fr 12)) (.block [
          .set (R 25) (.r (Fr 12)), .call fnMleU64,
          mulTo (Fr 49) (.r (Fr 2)) (.r (R 27)),
          .set acc (.xor (.r acc) (.r (Fr 49)))])]) ++
      [S.up (R 53)])),
    mulTo (Fr 49) (.r 389) (.r (Fr 5)),
    mulTo (Fr 50) (.r (Fr 1)) (.r (Fr 6)),
    mulTo (Fr 49) (.r (R 48)) (xors [.r (Fr 4), .r (Fr 49), .r (Fr 50)]),
    .set (R 49) (.xor (.r (R 49)) (.r (Fr 49)))])
theorem const_eq : fConst.body = constS.stmt := rfl

def csrX (lin : X) : X := leX 4 (.cd (.add (.r (R 59)) (.shl lin (.k 2))))

/-- One term: its word and op checked, its `eq` weight added to the row's slot for the op. -/
def termS : S := .block [
  .set (Fr 15) (.cd (.r (R 55))),
  .need (.isz (.and (.shr (.r (Fr 15)) (.k 224)) (.k 0xffff))) errVk,
  .set (Fr 12) (.or (.shr (.r (Fr 15)) (.k 248)) (.and (.shr (.r (Fr 15)) (.k 232)) (.k 0xff00))),
  .need (.lt (.r (Fr 12)) (.r (Fr 0))) errVk,
  .set (Fr 14) (.and (.shr (.r (Fr 15)) (.k 208)) (.k 0xffff)),
  .set (Fr 13) (.shr (.r (Fr 14)) (.k 8)),
  .set (Fr 14) (.and (.r (Fr 14)) (.k 0xff)),
  .need (le (.r (Fr 13)) (.k 7)) errVk,
  .set (Fr 21) (.k 1),
  unless' (.and (.lt (.r (Fr 14)) (.k 64)) (.and (.shr (.k 0b101110) (.r (Fr 13))) (.k 1))) (.block [
    .need (.or (.r (Fr 13)) (.isz (.r (Fr 14)))) errVk,
    when' (.or (.eq (.r (Fr 13)) (.k 1)) (.eq (.r (Fr 13)) (.k 2))) (when' (.gt (.r (Fr 14)) (.k 63)) (.set (Fr 21) (.k 0))),
    when' (.eq (.r (Fr 13)) (.k 3)) (when' (.gt (.r (Fr 14)) (.k 63)) (.set (Fr 14) (.k 63))),
    when' (.eq (.r (Fr 13)) (.k 4)) (.set (Fr 14) (.and (.r (Fr 14)) (.k 31))),
    when' (.eq (.r (Fr 13)) (.k 5)) (.set (Fr 14) (.and (.r (Fr 14)) (.k 63))),
    when' (.gt (.r (Fr 13)) (.k 5)) (when' (.gt (.r (Fr 14)) (.k 31)) (.set (Fr 21) (.k 0)))]),
  when' (.r (Fr 21)) (.block [
    .set (Fr 15) (xors [.r (Fr 20), .shl (.r (Fr 13)) (.k 6), .r (Fr 14)]),
    .set (Fr 49) (adr (.r (Fr 7)) (.r (Fr 15))),
    .store (.r (Fr 49)) (.xor (.m (.r (Fr 49))) (idx (.r (R 62)) (.r (Fr 12)))),
    .set (Fr 50) (adr (.r (Fr 8)) (.r (Fr 15))),
    when' (ne (.m (.r (Fr 50))) (X.inc (R 53))) (.block [
      .store (.r (Fr 50)) (X.inc (R 53)),
      .store (adr (.r (Fr 9)) (.r (Fr 10))) (.r (Fr 15)),
      S.up (Fr 10)])]),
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

/-- One slot the row touched: its sum times `eq(r_i, i)` goes to the bucket. -/
def touchedS : S := .block [
  .set (Fr 15) (idx (.r (Fr 9)) (.r (R 55))),
  .set (Fr 49) (adr (.r (Fr 7)) (.r (Fr 15))),
  mulTo (Fr 50) (.r (Fr 2)) (.m (.r (Fr 49))),
  .store (.r (Fr 49)) (.k 0),
  .set (Fr 49) (adr (.r (R 63)) (.r (Fr 15))),
  .store (.r (Fr 49)) (.xor (.m (.r (Fr 49))) (.r (Fr 50))),
  S.up (R 55)]

def rowS : S := .block [
  .set (Fr 2) (idx (.r (R 61)) (.r (R 53))),
  .set (Fr 10) (.k 0),
  .set (Fr 51) (.k 0),
  .loop (.lt (.r (Fr 51)) (.k 3)) sideS,
  .set (R 55) (.k 0),
  .loop (.lt (.r (R 55)) (.r (Fr 10))) touchedS,
  S.up (R 53)]

def weightsS : S := .block [
  .zero (R 63) 1536, .zero (Fr 7) 1536, .zero (Fr 8) 1536,
  .need (.isz (csrX (.k 0))) errVk,
  .set (Fr 11) (.k 0),
  .set (R 54) (.k 0),
  .set (R 53) (.k 0),
  .loop (.lt (.r (R 53)) (.r (R 56))) rowS,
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
