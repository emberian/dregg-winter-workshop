-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Crank.Ops

/-!
# The operations that may take several calls

`tPiece` of the check is where in the operation it is, by its own use, and zero before and after. An operation looks at its units and its registers first, does as many pieces as the units suffice for, and
leaves the next operation at `mNext` when it is done.
-/

namespace SolanaLift.Crank
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

/-- The pieces of an operation of `n` done are `i`: it is over, or here it goes on. -/
def settle (i : E) (n : E) (len : E) : Stm := .unless (ne i n) (setPl tPiece 0 ++ next len) ++ .unless (eq i n) (setPl tPiece i)

/-! ## Loops over registers in a row -/

def lN := V 2 0
def lT := V 2 1
def lX := V 2 2
def lY := V 2 3
def lI := V 2 4
def lHalf := V 2 5
def lG := V 2 6
def lLen := V 2 7
def lEnd := V 2 8
def lZ := V 2 9

/-- `(op, n) dst len x`: `eq(x, i)` for `i < len`, of the `n` coordinates in the registers from `x` on. `tPiece` is the next of the values to be made from the one its highest bit clears. -/
def tableH : Stm := .all [
  units 4, put lLen (o 2), row lT (o 1) (at_ lLen), row lX (o 3) count, put lN count, must 800 (ne (at_ lN) 0), must 800 (le (at_ lN) 16), must 800 (ne (at_ lLen) 0),
  must 800 (le (at_ lLen) (shl 1 (at_ lN))), put lI (pl tPiece), put lG 1, put lEnd (shl 1 (at_ lN)),
  when (eq (at_ lI) 0) <| .all [
    put lG 0,
    take (lit (pOp + 2 * pAdd)) <| .all [
      cp (lit v1) (at_ lX), cp (at_ lT) (lit v1), flip3 (at_ lT), when (gt (at_ lLen) 1) (cp (nth (at_ lT) 1) (lit v1)), put lI 2, put lG 1]],
  when (ne (at_ lG) 0) <| .all [
    .loop (.all [
      put lG 0,
      when (lt (at_ lI) (at_ lEnd)) <| .all [
        -- `lI` is `half` and a number below it, so `half` is its highest bit.
        bitsS (at_ lI), put lHalf (shl 1 (at_ bN - 1)), minTo lZ (at_ lHalf) (at_ lLen), put lZ (at_ lZ + at_ lHalf),
        take (lit pOp) <| .all [
          put eN 0,
          when (lt (at_ lI) (at_ lZ)) <| .all [
            put pA (nth (at_ lX) (at_ bN - 1)), .call fCookM, put eP (nth (at_ lT) (at_ lI - at_ lHalf)), put eQ (nth (at_ lT) (at_ lI)), put eX (nth (at_ lT) (at_ lLen)),
            put eN (at_ lZ - at_ lI), .call fTableRun, put lI (at_ lZ - at_ eN)],
          when (eq (at_ eN) 0) (put lI (shl (at_ lHalf) 1) ++ put lG 1)]]]) (ne (at_ lG) 0),
    .unless (lt (at_ lI) (at_ lEnd)) (setPl tPiece 0 ++ next 4), .unless (ge (at_ lI) (at_ lEnd)) (setPl tPiece (at_ lI))]]

/-- `dst n x`: each of the `n` values from `x` on, added to the one `n` after it. -/
def halveH : Stm := .all [
  units 4, put lN (o 2), row lT (o 1) (at_ lN), row lX (o 3) (shl (at_ lN) 1), put lI (pl tPiece),
  take (lit pOp) <| .all [
    put eP (nth (at_ lX) (at_ lI)), put eQ (nth (at_ lT) (at_ lI)), put eX (nth 0 (at_ lN)), put eN (at_ lN - at_ lI), .call fHalveRun,
    settle (at_ lN - at_ eN) (at_ lN) 4]]

/-- `dst n x beta`: the sum of the `n` values from `x` on, each by a power of `beta`, from the zeroth on. -/
def hornerH : Stm := .all [
  units 4, put lN (o 2), row lT (o 1) 1, row lX (o 3) (at_ lN), put lI (pl tPiece),
  take (lit (pOp + pAdd)) <| .all [
    units 5, operandS (o 4), put pA (at_ oP), .call fCookM,
    put eP (nth (at_ lX) (at_ lN - 1 - at_ lI)), put eQ (at_ lT), put eY (at_ lI), put eN (at_ lN - at_ lI), .call fHornerRun,
    settle (at_ lN - at_ eN) (at_ lN) 5]]

/-- `dst n x k`: `k` times each of the `n` values from `x` on. -/
def scaleH : Stm := .all [
  units 4, put lN (o 2), row lT (o 1) (at_ lN), row lX (o 3) (at_ lN), put lI (pl tPiece),
  take (lit pOp) <| .all [
    units 5, operandS (o 4), put pA (at_ oP), .call fCookM,
    put eP (nth (at_ lX) (at_ lI)), put eQ (nth (at_ lT) (at_ lI)), put eN (at_ lN - at_ lI), .call fScaleRun,
    settle (at_ lN - at_ eN) (at_ lN) 5]]

/-- `dst n x y`: the products of the `n` values from `x` on, each with one from `y` on, added up. -/
def innerH : Stm := .all [
  units 5, put lN (o 2), row lT (o 1) 1, row lX (o 3) (at_ lN), row lY (o 4) (at_ lN), put lI (pl tPiece),
  take (lit (pOp + pAdd)) <| .all [
    put eP (nth (at_ lX) (at_ lI)), put eQ (nth (at_ lY) (at_ lI)), put eX (at_ lT), put eY (at_ lI), put eN (at_ lN - at_ lI), .call fInnerRun,
    settle (at_ lN - at_ eN) (at_ lN) 5]]

/-- `(op, low) dst n list a b`: `a[i mod 2^low] b[i / 2^low]` for the `n` units `i` of the list. -/
def indexH : Stm := .all [
  units 6, put lN (o 2), row lT (o 1) (at_ lN), row lX (o 4) 0, row lY (o 5) 0, listAt lZ (o 3) (at_ lN), must 801 (le count 16), put lI (pl tPiece),
  put eP (at_ lZ + shl (at_ lI) 1), put eQ (nth (at_ lT) (at_ lI)), put eX (at_ lX), put eY (at_ lY), put eZ (shl 1 count - 1), put saN count, put eN (at_ lN - at_ lI), .call fIndexRun,
  settle (at_ lN - at_ eN) (at_ lN) 6]

/-! ## Rounds of a sum-check -/

def gN := V 3 0
def gT := V 3 1
def gA := V 3 2
def gR := V 3 3
def gW := V 3 4
def gD := V 3 5
def gI := V 3 6
def gG := V 3 7
def gAt := V 3 8
def gC := V 3 9
def gJ := V 3 10
def gK := V 3 11
def gQ := V 3 12
def gLast := V 3 13

/-- The claim, before the first round, goes after the challenges. -/
def claimed : Stm := .all [put gLast (nth (at_ gT) (at_ gN)), put gI (pl tPiece), when (eq (at_ gI) 0) (operandS (o 3) ++ cp (at_ gLast) (at_ oP))]
/-- Where the values of a round of `d` begin, and that they are taken and the challenge drawn. -/
def aRound (d : E) (price : E) (body : Stm) : Stm := .loop (.all [
    put gG 0,
    when (lt (at_ gI) (at_ gN)) <| .all [
      reachS (at_ gA + (at_ gI + 1) * d * 3) (at_ gR + (at_ gI + 1) * 3),
      when (ne (at_ mOk) 0) <| take price <| .all [
        put gAt (at_ mProof + shl (at_ gA + at_ gI * d * 3) 3), body, put gI (at_ gI + 1), put gG 1]]]) (ne (at_ gG) 0)

/-- `(op, d) dst n claim absorbed drawn w`: `n` rounds of a sum-check of degree `d`: the challenges, then the claim they leave. The polynomial of each round is in Newton's form at the nodes `0, 1, ..` of
the base field, whose first two coefficients are its value at 0 and the claim; the constants of the degree are those of the base field from `w` on. -/
def roundsH : Stm := .all [
  units 7, put gN (o 2), put gW (o 6), put gA (at_ mAbs + o 4), put gR (at_ mDrw + o 5), row gT (o 1) (at_ gN + 1), put gD count, must 802 (ne (at_ gD) 0), must 802 (le (at_ gD) 16),
  put gC (lit (pOp + pLoad + pScaled + pAdd) + at_ gD * lit (pLoad + pMul + 60)), put gC (at_ gC + shr (at_ gD * (at_ gD + 1)) 1 * lit (pScaled + pAdd) - lit (2 * (pScaled + pAdd))), claimed,
  aRound (at_ gD) (at_ gC) (.all [
    -- `pth` has the coefficients, `pfx` the values at 1, 2, .. less that at 0.
    valueS (lit pth) (at_ gAt), cp (lit (pth + 24)) (at_ gLast), cp (lit (pfx + 24)) (at_ gLast),
    forTo gJ 2 (at_ gD + 1) (.all [
      valueS (nth (lit pfx) (at_ gJ)) (nth (at_ gAt) (at_ gJ - 1)), add3 (nth (lit pfx) (at_ gJ)) (nth (lit pfx) (at_ gJ)) (lit pth), zero3 (nth (lit pth) (at_ gJ))]),
    put gK (at_ gW),
    forTo gJ 2 (at_ gD + 1) (forTo gQ 1 (at_ gJ + 1) (.all [
      must 803 (lt (at_ gK) (at_ mNscalars)), scaleAccS (nth (lit pth) (at_ gJ)) (nth (lit pfx) (at_ gQ)) (w8 (at_ mScalars + shl (at_ gK) 3)), put gK (at_ gK + 1)])),
    valueS (lit v1) (at_ mDraws + shl (at_ gR + at_ gI * 3) 3), cp (lit v2) (nth (lit pth) (at_ gD)),
    forDown gJ (at_ gD) (.all [
      cp (lit v3) (lit v1), .st .b8 (lit v3) 0 (bxor (w8 (lit v3)) (w8 (lit toTower + shl (at_ gJ) 3))), mulS (lit v2) (lit v3) (lit v2), add3 (lit v2) (lit v2) (nth (lit pth) (at_ gJ))]),
    cp (nth (at_ gT) (at_ gI)) (lit v1), cp (at_ gLast) (lit v2)]),
  settle (at_ gI) (at_ gN) 7]

/-- `dst n claim absorbed drawn`: `n` rounds `(c0, c2)`. -/
def quadsH : Stm := .all [
  units 6, put gN (o 2), put gA (at_ mAbs + o 4), put gR (at_ mDrw + o 5), row gT (o 1) (at_ gN + 1), claimed,
  aRound 2 (lit (pOp + 3 * pLoad + 2 * pMul)) (.all [
    -- `c0 + r (claim + c2 + r c2)`.
    valueS (lit pth) (at_ gAt), valueS (lit (pth + 24)) (at_ gAt + 24), valueS (lit v1) (at_ mDraws + shl (at_ gR + at_ gI * 3) 3),
    mulS (lit v2) (lit v1) (lit (pth + 24)), add3 (lit v2) (lit v2) (lit (pth + 24)), add3 (lit v2) (lit v2) (at_ gLast), mulS (lit v2) (lit v1) (lit v2), add3 (at_ gLast) (lit v2) (lit pth),
    cp (nth (at_ gT) (at_ gI)) (lit v1)]),
  settle (at_ gI) (at_ gN) 6]

/-! ## The rows of a circuit -/

def nI := V 4 0
def nU := V 4 1
def nS := V 4 2
def nE := V 4 3
def nN := V 4 4
def nAt := V 4 5
def nEnd := V 4 6
def nSide := V 4 7
def nD := V 4 8
def nX := V 4 9
def nY := V 4 10
def nZ := V 4 11
def nG := V 4 12
def nHead := V 4 13
def nP := V 4 14
def nQ := V 4 15

/-- Entry `nI` of the book: its units are from `nS` up to `nE`. -/
def entryF : Stm :=
  let b (i : Nat) : E := w8 (at_ mBook) (8 * i)
  let e (i : E) : E := w8 (at_ mBook + 16 + shl i 3)
  .all [
    must 810 (ge (at_ mBookN) 2), must 810 (eq (b 0) (.lit bookMagic)), put nN (b 1), must 810 (le (at_ nN) (at_ mBookN)), must 810 (le (at_ nN + 3) (at_ mBookN)), must 810 (lt (at_ nI) (at_ nN)),
    put nE (e (at_ nN)), must 811 (le (shr (at_ nE) 2) (at_ mBookN)), must 811 (le (shr (at_ nE + 3) 2) (at_ mBookN - 3 - at_ nN)),
    put nS (e (at_ nI)), put nU (e (at_ nI + 1)), must 812 (le (at_ nS) (at_ nU)), must 812 (le (at_ nU) (at_ nE)),
    put nN (at_ mBook + 24 + shl (at_ nN) 3), put nS (at_ nN + shl (at_ nS) 1), put nE (at_ nN + shl (at_ nU) 1)]

/-- The records of an entry from where the operation is, `nAt` the next: each while the units suffice for what `price` says of it. `short` units are before a record's list, `len` is that of the list. -/
def records (short : Nat) (len : E) (price : E) (body : Stm) : Stm := .loop (.all [
    put nG 0,
    when (lt (at_ nAt) (at_ nE)) <| .all [
      -- What is before the list is the entry's.
      must 813 (le (at_ nAt + lit (2 * short)) (at_ nE)), put nHead (w2 (at_ nAt)), put nN len,
      take price <| .all [must 814 (le (at_ nAt + lit (2 * short) + shl (at_ nN) 1) (at_ nE)), body, put nAt (at_ nAt + lit (2 * short) + shl (at_ nN) 1), put nG 1]]]) (ne (at_ nG) 0)
/-- The entry is over, or here it goes on. -/
def recorded (len : E) : Stm := .unless (lt (at_ nAt) (at_ nE)) (setPl tPiece 0 ++ next len) ++ .unless (ge (at_ nAt) (at_ nE)) (setPl tPiece (shr (at_ nAt - at_ nS) 1))
def headBit (i : Nat) : E := band (shr (at_ nHead) (lit i)) 1

/-- `d := ` it, times the weight of the side: one for the first, the operands `u` and `v` for the second and third. -/
def sided (d : E) (u v : E) : Stm := .all [
  put nSide (band (shr (at_ nHead) 8) 3), when (eq (at_ nSide) 1) (operandS u ++ mulS d d (at_ oP)), when (gt (at_ nSide) 1) (operandS v ++ mulS d d (at_ oP))]

-- Of the two operations over a region's rows, the sums under way are at `pth` while a call works on them, and in registers between calls.

/-- `dst entry rows bits gamma g2`: the constants of a region's rows, by side. A record is `(side, ends its side) c c c c n row..`: the constant `c` in the `n` rows. The register after the sum's has what
is added up of the side under way. -/
def constantsH : Stm :=
  let side : E := lit (pth + 24)
  .all [
    units 5, put nI (o 2), .call fEntry, row nD (o 1) 2, row nX (o 3) 0, row nY (o 4) 64, put nAt (at_ nS + shl (pl tPiece) 1),
    when (eq (at_ nAt) (at_ nS)) (zero 48 (at_ nD)), copy 48 (lit pth) (at_ nD),
    records 6 (w2 (at_ nAt) 10) (lit (pOp + pProduct + 64 * pTerm) + headBit 11 * lit pMul + at_ nN * lit pTerm) (.all [
      put saL (w8 (at_ nAt) 2), put saX (at_ nY), put saD (lit v1), .call fBitSum,
      put saL (at_ nAt + 12), put saN (at_ nN), put saX (at_ nX), put saD (lit v2), .call fSumAt, mulAccS side (lit v1) (lit v2),
      when (ne (headBit 11) 0) (units 7 ++ sided side (o 5) (o 6) ++ add3 (lit pth) (lit pth) side ++ zero3 side)]),
    copy 48 (at_ nD) (lit pth), recorded 7]

/-- `dst entry rows words shifts gamma g2`: the terms of a region's rows, by shift and side: `sum_shift shifts[shift] sum_side gamma^side sum_record x[key] sum_item y[item]`, `x` the rows and `y` the words
when the record's keys are rows, and the other way when they are words. A record is `(shift, side, keys are rows, ends its side, ends its shift) key n item..`. The two registers after the sum's have what is
added up of the shift and of the side under way. -/
def rowsH : Stm :=
  let shift : E := lit (pth + 24)
  let side : E := lit (pth + 48)
  .all [
    units 6, put nI (o 2), .call fEntry, row nD (o 1) 3, row nX (o 3) 0, row nY (o 4) 0, row nZ (o 5) 0, put nAt (at_ nS + shl (pl tPiece) 1),
    when (eq (at_ nAt) (at_ nS)) (zero 72 (at_ nD)), copy 72 (lit pth) (at_ nD),
    records 3 (w2 (at_ nAt) 4) (lit (pOp + pProduct) + at_ nN * lit pTerm + (headBit 11 + headBit 12) * lit pMul) (.all [
      put nP (at_ nX), put nQ (at_ nY), when (eq (headBit 10) 0) (put nP (at_ nY) ++ put nQ (at_ nX)),
      put saL (at_ nAt + 6), put saN (at_ nN), put saX (at_ nQ), put saD (lit v2), .call fSumAt, nthReg nP (at_ nP) (w2 (at_ nAt) 2), mulAccS side (lit v2) (at_ nP),
      when (ne (headBit 11) 0) (units 8 ++ sided side (o 6) (o 7) ++ add3 shift shift side ++ zero3 side),
      when (ne (headBit 12) 0) (nthReg nP (at_ nZ) (band (at_ nHead) 255) ++ mulAccS (lit pth) shift (at_ nP) ++ zero3 shift)]),
    copy 72 (at_ nD) (lit pth), recorded 8]

/-! ## Selectors -/

/-- `d := eq` of the coordinate at `a` and the bit `b`. -/
def eqBit (d a b : E) : Stm := cp d a ++ .st .b8 d 0 (bxor (w8 d) (bxor b 1))

def hN := V 5 0
def hList := V 5 1
def hT := V 5 2
def hR := V 5 3
def hPath := V 5 4
def hI := V 5 5
def hG := V 5 6
def hDepth := V 5 7
def hSel := V 5 8
def hSame := V 5 9
def hD := V 5 10
def hS := V 5 11
def hM := V 5 12
def hJ := V 5 13
def hU := V 5 14

/-- `s := ` how many of the highest coordinates two places choose alike, one of `d` coordinates and one of `d'`; `m` the smaller number. -/
def alike (s m : Nat) (d b d' b' : E) : Stm := .all [
  minTo m d d', bitsS (bxor (shr b (d - at_ m)) (shr b' (d' - at_ m))), put s 0, .unless (le (at_ m) (at_ bN)) (put s (at_ m - at_ bN))]

/-- `(op, vars) dst n list r`: `eq` at the point `r` of the blocks of the list: `(depth, high) low`, the index `high low` of a block that the highest `depth` coordinates, five bits of the first unit, choose.
After them it keeps `eq` of each of the last block's first coordinates. -/
def selectorsH : Stm :=
  let block (i : E) (d s : Nat) : Stm := .all [put hU (at_ hList + shl i 2), put d (band (w2 (at_ hU)) 31), put s (bor (shl (shr (w2 (at_ hU)) 5) 16) (w2 (at_ hU) 2))]
  .all [
    units 4, put hN (o 2), listAt hList (o 3) (shl (at_ hN) 1), units 5, row hT (o 1) (at_ hN + 1), row hR (o 4) count, put hPath (nth (at_ hT) (at_ hN)), put hI (pl tPiece),
    .loop (.all [
      put hG 0,
      when (lt (at_ hI) (at_ hN)) <| .all [
        block (at_ hI) hDepth hSel, must 820 (le (at_ hDepth) count), row hU (o 1) (at_ hN + 1 + at_ hDepth),
        put hSame 0, when (ne (at_ hI) 0) (block (at_ hI - 1) hD hS ++ alike hSame hM (at_ hD) (at_ hS) (at_ hDepth) (at_ hSel)),
        take (lit pOp + (at_ hDepth - at_ hSame) * lit pMul) <| .all [
          one3 (lit v1), when (ne (at_ hSame) 0) (cp (lit v1) (nth (at_ hPath) (at_ hSame))),
          forTo hJ (at_ hSame) (at_ hDepth) (.all [
            eqBit (lit v2) (nth (at_ hR) (count - 1 - at_ hJ)) (band (shr (at_ hSel) (at_ hDepth - 1 - at_ hJ)) 1),
            .unless (ne (at_ hJ) 0) (cp (lit v1) (lit v2)), .unless (eq (at_ hJ) 0) (mulS (lit v1) (lit v1) (lit v2)), cp (nth (at_ hPath) (at_ hJ + 1)) (lit v1)]),
          cp (nth (at_ hT) (at_ hI)) (lit v1), put hI (at_ hI + 1), put hG 1]]]) (ne (at_ hG) 0),
    settle (at_ hI) (at_ hN) 5]

/-! ## The tiling of a claim -/

def cList := V 6 0
def cN := V 6 1
def cZ := V 6 2
def cA := V 6 3
def cTo := V 6 4
def cI := V 6 5
def cHead := V 6 6
def cIndex := V 6 7
def cD := V 6 8
def cB := V 6 9
def cDepth := V 6 10
def cM := V 6 11
def cS := V 6 12
def cJ := V 6 13

/-- The coefficients of an axis's covers, the `cN` at `cList`, at its `cA` coordinates from `cZ` on: `eq` of the bits that place a block, and of a cover that is the last one what the others leave. They go to
the values from `cTo` on. `pth` has `eq` of the coordinates from the highest on, along the last block's place. -/
def coversF : Stm := .all [
  one3 (lit v3), one3 (lit pth), put cD 0, put cB 0,
  forTo cI 0 (at_ cN) (.all [
    put cHead (w2 (at_ cList + shl (at_ cI) 2)), put cIndex (w2 (at_ cList + shl (at_ cI) 2) 2),
    .unless (ne (shr (at_ cHead) 8) 1) (cp (nth (at_ cTo) (at_ cI)) (lit v3)),
    .unless (eq (shr (at_ cHead) 8) 1) <| .all [
      minTo cDepth (at_ cHead) (at_ cA), put cDepth (at_ cA - at_ cDepth), alike cS cM (at_ cD) (at_ cB) (at_ cDepth) (at_ cIndex),
      forTo cJ (at_ cS) (at_ cDepth) (.all [
        eqBit (lit v2) (nth (at_ cZ) (at_ cA - 1 - at_ cJ)) (band (shr (at_ cIndex) (at_ cDepth - 1 - at_ cJ)) 1),
        .unless (ne (at_ cJ) 0) (cp (lit (pth + 24)) (lit v2)), .unless (eq (at_ cJ) 0) (mulS (nth (lit (pth + 24)) (at_ cJ)) (nth (lit pth) (at_ cJ)) (lit v2))]),
      cp (nth (at_ cTo) (at_ cI)) (nth (lit pth) (at_ cDepth)), add3 (lit v3) (lit v3) (nth (lit pth) (at_ cDepth)), put cD (at_ cDepth), put cB (at_ cIndex)]])]

def dZ := V 7 0
def dR := V 7 1
def dN := V 7 2
def dK := V 7 3

/-- At `pfx`, `eq` of the first `k` coordinates from `dZ` on and as many of the point from `dR` on, for `k` up to `dN`. -/
def prefixesF : Stm := .all [
  one3 (lit pfx),
  forTo dK 0 (at_ dN) (.all [
    add3 (lit v2) (nth (at_ dZ) (at_ dK)) (nth (at_ dR) (at_ dK)), flip3 (lit v2),
    .unless (ne (at_ dK) 0) (cp (lit (pfx + 24)) (lit v2)), .unless (eq (at_ dK) 0) (mulS (nth (lit (pfx + 24)) (at_ dK)) (nth (lit pfx) (at_ dK)) (lit v2))])]

def tL := V 8 0
def tA := V 8 1
def tM := V 8 2
def tB := V 8 3
def tN := V 8 4
def tDst := V 8 5
def tZ := V 8 6
def tR := V 8 7
def tS := V 8 8
def tCa := V 8 9
def tCb := V 8 10
def tPa := V 8 11
def tPlaces := V 8 12
def tI := V 8 13
def tG := V 8 14
def tF := V 8 15
def tMost := V 8 16
def tJ := V 8 17
def tU := V 8 18
def tW := V 8 19

/-- `(op, vars) dst list z r s`: the weight at the point `r` of the tiling of a claim at `z`. The list: `a m b n`, the variables of two axes, after six of a word, and how many covers of each; `m` and then
`n` covers `(free, last) index`; then by cover of the first axis and of the second which of `s` is the selector of the piece. After the weight it keeps the coefficient of each cover and `eq` of the first
coordinates of the first axis. `tPiece` is one more than the covers of the first axis done. -/
def tilingH : Stm :=
  let second (j : E) (d : Nat) : Stm := minTo d (w1 (at_ tL + 8 + shl (at_ tM + j) 2)) (at_ tB)
  .all [
    units 3, listAt tL (o 2) 4, put tA (w2 (at_ tL)), put tM (w2 (at_ tL) 2), put tB (w2 (at_ tL) 4), put tN (w2 (at_ tL) 6),
    must 830 (le (at_ tA) 16), must 830 (le (at_ tB) 16), must 830 (eq count (at_ tA + at_ tB + 6)), units 6,
    row tDst (o 1) (at_ tM + at_ tN + at_ tA + 2), row tZ (o 3) count, row tR (o 4) (at_ tA + 6), row tS (o 5) 0,
    listAt tPlaces (o 2) (shl (at_ tM + at_ tN) 1 + at_ tM * at_ tN + 4), put tPlaces (at_ tL + 8 + shl (at_ tM + at_ tN) 2),
    put tCa (at_ tDst + 24), put tCb (nth (at_ tCa) (at_ tM)), put tPa (nth (at_ tCb) (at_ tN)), put tI (pl tPiece), put tG 1,
    when (eq (at_ tI) 0) <| .all [
      put tG 0,
      -- At most two products a cover and one a coordinate.
      take (lit pOp + (shl (at_ tM + at_ tN + at_ tA) 1 + at_ tB) * lit (pMul + pTerm)) <| .all [
        put cList (at_ tL + 8), put cN (at_ tM), put cZ (at_ tZ + 144), put cA (at_ tA), put cTo (at_ tCa), .call fCovers,
        put cList (at_ tL + 8 + shl (at_ tM) 2), put cN (at_ tN), put cZ (nth (at_ tZ + 144) (at_ tA)), put cA (at_ tB), put cTo (at_ tCb), .call fCovers,
        put dZ (at_ tZ + 144), put dR (at_ tR + 144), put dN (at_ tA), .call fPrefixes, forTo tJ 0 (at_ tA + 1) (cp (nth (at_ tPa) (at_ tJ)) (nth (lit pfx) (at_ tJ))),
        zero3 (at_ tDst), put tI 1, put tG 1]],
    when (ne (at_ tG) 0) <| .all [
      put tMost 0, forTo tJ 0 (at_ tN) (second (at_ tJ) tU ++ .unless (le (at_ tU) (at_ tMost)) (put tMost (at_ tU))),
      .loop (.all [
        put tG 0,
        when (le (at_ tI) (at_ tM)) <| .all [
          minTo tF (w1 (at_ tL + 4 + shl (at_ tI) 2)) (at_ tA),
          -- The point has the coordinates of the largest piece.
          row tU (o 4) (at_ tF + at_ tMost + 6),
          take (lit pOp + (at_ tMost + at_ tN + 3) * lit (pMul + pTerm)) <| .all [
            -- `sum_j c_j s_j e(k_j)`, `e(k)` the `eq` of the second axis's first `k` coordinates: each `c_j s_j` among those of its `k`, at `pth`, and one product a coordinate from the last on, so a cover
            -- costs one product and not two.
            forTo tJ 0 (at_ tMost + 1) (zero3 (nth (lit pth) (at_ tJ))),
            put tW (at_ tPlaces + shl ((at_ tI - 1) * at_ tN) 1),
            forTo tJ 0 (at_ tN) (.all [
              nthReg tU (at_ tS) (w2 (at_ tW + shl (at_ tJ) 1)), put pA (nth (at_ tCb) (at_ tJ)), put pB (at_ tU), second (at_ tJ) tU, put pD (nth (lit pth) (at_ tU)), .call fMulAccM]),
            cp (lit v1) (nth (lit pth) (at_ tMost)),
            forDown tJ (at_ tMost) (.all [
              add3 (lit v2) (nth (at_ tZ + 144) (at_ tA + at_ tJ)) (nth (at_ tR + 144) (at_ tF + at_ tJ)), flip3 (lit v2), mulS (lit v1) (lit v1) (lit v2), add3 (lit v1) (lit v1) (nth (lit pth) (at_ tJ))]),
            mulS (lit v2) (nth (at_ tCa) (at_ tI - 1)) (nth (at_ tPa) (at_ tF)), mulAccS (at_ tDst) (lit v1) (lit v2), put tI (at_ tI + 1), put tG 1]]]) (ne (at_ tG) 0),
      setPl tPiece (at_ tI),
      when (gt (at_ tI) (at_ tM)) <| take (lit (7 * pMul)) <| .all [
        put dZ (at_ tZ), put dR (at_ tR), put dN 6, .call fPrefixes, mulS (at_ tDst) (at_ tDst) (lit (pfx + 144)), setPl tPiece 0, next 6]]]

/-! ## Sums over runs of words -/

def rL := V 9 0
def rVars := V 9 1
def rMost := V 9 2
def rSquares := V 9 3
def rMore := V 9 4
def rPlaces := V 9 5
def rSteps := V 9 6
def rOuts := V 9 7
def rBefore := V 9 8
def rDst := V 9 9
def rX := V 9 10
def rPath := V 9 11
def rAll := V 9 12
def rMade := V 9 13
def rPowers := V 9 14
def rBlocks := V 9 15
def rRecipe := V 9 16
def rSums := V 9 17
def rI := V 9 18
def rG := V 9 19
def rJ := V 9 20
def rU := V 9 21
def rV := V 9 22
def rC := V 9 23
def rFree := V 9 24
def rTop := V 9 25
def rW := V 9 26
def rDepth := V 9 27
def rSame := V 9 28
def rOther := V 9 29
def rM := V 9 30
def rS := V 9 31

/-- `d := ` where the value that the unit `u` numbers is: zeros for `NONE`. -/
def numbered (d : Nat) (u : E) : Stm := .all [
  put d u, put rS (at_ d), .unless (ne (at_ rS) (lit none_)) (zero3 (lit nil_) ++ put d (lit nil_)), .unless (eq (at_ rS) (lit none_)) (nthReg d (at_ rAll) (at_ rS))]

/-- `dst list x beta r`: sums of `eq(x, w)` by powers of `beta` over runs of words, `r` the coordinates of the ports or `NONE`. The list: `n k s e b m o`, the coordinates of `x`, those free in the longest block,
and how many squares, products of powers, places, steps and sums there are. It makes values, and numbers them in this order: `beta^(2^t)` for `t < s`; of each `i j` that comes next in the list the product
of two powers; `prod_(t < f) (1 + x_t + x_t beta^(2^t))` for `f` from 1 to `k`; of each `(free, top) place`, in their order, `eq` of the place at the coordinates from `free` to `top`; of each `u v c` the
value `u + v c`, or when `c` has its highest bit `u + r_c (u + v)`, where `NONE` is zero. Last are the numbers of the sums. `tPiece` is one more than the places and steps done. After the sums it keeps `eq`
of the last place's highest coordinates, and the values it makes. -/
def runsH : Stm := .all [
  units 3, listAt rL (o 2) 7, put rVars (w2 (at_ rL)), put rMost (w2 (at_ rL) 2), put rSquares (w2 (at_ rL) 4), put rMore (w2 (at_ rL) 6), put rPlaces (w2 (at_ rL) 8), put rSteps (w2 (at_ rL) 10),
  put rOuts (w2 (at_ rL) 12), must 840 (le (at_ rVars) 16), must 840 (le (at_ rMost) (at_ rVars)), must 840 (le (at_ rMost) (at_ rSquares)), must 840 (ne (at_ rSquares) 0), units 4,
  put rBefore (at_ rSquares + at_ rMore + at_ rMost), row rDst (o 1) (at_ rOuts + at_ rVars + at_ rBefore + at_ rPlaces + at_ rSteps), row rX (o 3) (at_ rVars),
  put rPath (nth (at_ rDst) (at_ rOuts)), put rAll (nth (at_ rPath) (at_ rVars)), put rMade (nth (at_ rAll) (at_ rBefore)),
  put rPowers (at_ rL + 14), put rBlocks (at_ rPowers + shl (at_ rMore) 2), put rRecipe (at_ rBlocks + shl (at_ rPlaces) 2), put rSums (at_ rRecipe + at_ rSteps * 6),
  must 841 (le (at_ rSums + shl (at_ rOuts) 1) (at_ mOpsEnd)), put rI (pl tPiece), put rG 1,
  when (eq (at_ rI) 0) <| .all [
    put rG 0,
    take (lit pOp + at_ rSquares * lit (pSquare + pAdd) + (shl (at_ rMost) 1 + at_ rMore) * lit (pMul + pAdd)) <| .all [
      units 5, operandS (o 4), cp (at_ rAll) (at_ oP), forTo rJ 1 (at_ rSquares) (squareS (nth (at_ rAll) (at_ rJ)) (nth (at_ rAll) (at_ rJ - 1))),
      forTo rJ 0 (at_ rMore) (.all [
        nthReg rU (at_ rAll) (w2 (at_ rPowers + shl (at_ rJ) 2)), nthReg rV (at_ rAll) (w2 (at_ rPowers + shl (at_ rJ) 2) 2), mulS (nth (at_ rAll) (at_ rSquares + at_ rJ)) (at_ rU) (at_ rV)]),
      forTo rJ 0 (at_ rMost) (.all [
        cp (lit v1) (nth (at_ rAll) (at_ rJ)), flip3 (lit v1), mulS (lit v1) (nth (at_ rX) (at_ rJ)) (lit v1), flip3 (lit v1), put rU (nth (at_ rAll) (at_ rSquares + at_ rMore + at_ rJ)),
        .unless (ne (at_ rJ) 0) (cp (at_ rU) (lit v1)), .unless (eq (at_ rJ) 0) (mulS (at_ rU) (at_ rU - 24) (lit v1))]),
      put rI 1, put rG 1]],
  when (ne (at_ rG) 0) <| .all [
    -- The places.
    .loop (.all [
      put rG 0,
      when (le (at_ rI) (at_ rPlaces)) <| .all [
        put rU (at_ rBlocks + shl (at_ rI - 1) 2), put rFree (w1 (at_ rU)), put rTop (w1 (at_ rU) 1), put rW (w2 (at_ rU) 2), must 842 (le (at_ rTop) (at_ rVars)), must 842 (lt (at_ rFree) (at_ rTop)),
        put rDepth (at_ rTop - at_ rFree), put rSame 0, put rOther 0,
        -- How many of the highest coordinates it chooses as the place before does, and whether that went the other way at the next: the two ways add up to what is before them.
        .unless (eq (at_ rI) 1) <| .unless (ne (w1 (at_ rU - 4) 1) (at_ rTop)) <| .all [
          alike rSame rM (at_ rTop - w1 (at_ rU - 4)) (w2 (at_ rU - 4) 2) (at_ rDepth) (at_ rW), .unless (ge (at_ rSame) (at_ rM)) (put rOther 1)],
        -- The first coordinate is a value as it is, and so is what the other way leaves.
        put rC (at_ rDepth - at_ rSame - 1), .unless (eq (at_ rSame) 0) (.unless (ne (at_ rOther) 0) (put rC (at_ rC + 1))),
        take (lit pOp + at_ rC * lit pMul) <| .all [
          one3 (lit v1), .unless (eq (at_ rSame) 0) (cp (lit v1) (nth (at_ rPath) (at_ rSame - 1))),
          forTo rJ (at_ rSame) (at_ rDepth) (.all [
            put rC 0, .unless (ne (at_ rJ) (at_ rSame)) (put rC (at_ rOther)),
            .unless (eq (at_ rC) 0) (add3 (lit v1) (lit v1) (nth (at_ rPath) (at_ rJ))),
            .unless (ne (at_ rC) 0) (.all [
              eqBit (lit v2) (nth (at_ rX) (at_ rTop - 1 - at_ rJ)) (band (shr (at_ rW) (at_ rDepth - 1 - at_ rJ)) 1),
              .unless (ne (at_ rJ) 0) (cp (lit v1) (lit v2)), .unless (eq (at_ rJ) 0) (mulS (lit v1) (lit v1) (lit v2))]),
            cp (nth (at_ rPath) (at_ rJ)) (lit v1)]),
          cp (nth (at_ rMade) (at_ rI - 1)) (lit v1), put rI (at_ rI + 1), put rG 1]]]) (ne (at_ rG) 0),
    -- The steps.
    when (gt (at_ rI) (at_ rPlaces)) <| .all [
      eachWhile rG (le (at_ rI) (at_ rPlaces + at_ rSteps)) (lit (pMul + 2 * pAdd)) (.all [
        put rJ (at_ rRecipe + (at_ rI - 1 - at_ rPlaces) * 6), numbered rU (w2 (at_ rJ)), numbered rV (w2 (at_ rJ) 2), put rC (w2 (at_ rJ) 4),
        .unless (eq (shr (at_ rC) 15) 1) (cp (lit v3) (at_ rV) ++ numbered rC (at_ rC) ++ mulS (lit v1) (lit v3) (at_ rC) ++ put rC 0),
        .unless (ne (shr (at_ rC) 15) 1) (.all [
          units 6, put rC (o 5 + band (at_ rC) 0x7fff), must 843 (lt (at_ rC) 65536), operandS (at_ rC), add3 (lit v2) (at_ rU) (at_ rV), mulS (lit v1) (at_ oP) (lit v2)]),
        add3 (nth (at_ rMade) (at_ rI - 1)) (at_ rU) (lit v1), put rI (at_ rI + 1)]),
      setPl tPiece (at_ rI),
      when (gt (at_ rI) (at_ rPlaces + at_ rSteps)) <| take (lit pOp + at_ rOuts * lit pAdd) <| .all [
        units 6, forTo rJ 0 (at_ rOuts) (nthReg rU (at_ rAll) (w2 (at_ rSums + shl (at_ rJ) 1)) ++ cp (nth (at_ rDst) (at_ rJ)) (at_ rU)), setPl tPiece 0, next 6]],
    when (le (at_ rI) (at_ rPlaces)) (setPl tPiece (at_ rI))]]

end SolanaLift.Crank
