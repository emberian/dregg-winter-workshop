-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Crank.Loops

/-!
# The transcript, and the program that a key holds

`turnF` is one more block of the transcript, if the words that it absorbs are written and the units suffice. An operation that reads what the transcript took or drew has it go on first (`reachF`). The
header's words are the key's, but for the statement's that vary and the root's. `programF` runs the key's program from where it stopped.
-/

namespace SolanaLift.Crank
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

/-! ## A turn -/

def uTurns := V 10 0
def uTurn := V 10 1
def uAbsorb := V 10 2
def uDraw := V 10 3
def uTimes := V 10 4
def uBlocks := V 10 5
def uN := V 10 6
def uPending := V 10 7
def uLays := V 10 8
def uWord := V 10 9
def uTaken := V 10 10
def uHeader := V 10 11
def uFrom := V 10 12
def uHead := V 10 13
def uTook := V 10 14
def uSlices := V 10 15
def uAt := V 10 16

/-- To `uFrom` go the `uHeader` words of the key's header from `uTaken` on: not where the statement varies, nor at the root. -/
def headerF : Code :=
  let u (d : Reg) (x : Nat) : Insn := ldm d x
  .seq (.seq [ldm r8 mKey, u r0 uTaken, ld64 r1 r8 (i16 (8 * kHeaderAt)), add r1 r0, lsh r1 3, add r1 r8, u r2 uFrom, u r6 uHeader,
    -- `r3` and `r5` are the word's place counted from the statement's fifth and the root, `r4` how many of the statement vary.
    mov r3 r0, ld64 r4 r8 (i16 (8 * kStatement)), sub r3 r4, addi r3 (-4), mov r5 r0, ld64 r4 r8 (i16 (8 * kRoot)), sub r5 r4, ld64 r4 r8 (i16 (8 * kStatementLen)), addi r4 (-4)] <|
  .loop (.all [
    .ops [movi r0 1],
    .unless ⟨.ge, r3, .reg r4⟩ (.unless ⟨.eq, r3, .imm 6⟩ [movi r0 0]), .unless ⟨.ge, r5, .imm 4⟩ [movi r0 0],
    .unless ⟨.eq, r0, .imm 0⟩ [ld64 r0 r1 0, st64 r2 0 r0], .ops [addi r1 8, addi r2 8, addi r3 1, addi r5 1, addi r6 (-1)]]) ⟨.ne, r6, .imm 0⟩) fine

/-- The two hashes of a block, whose last slice is before `uSlices`: they differ in the first byte. -/
def turnF : Stm :=
  let slot (a n : E) : Stm := .st .b8 (at_ uSlices) 0 a ++ .st .b8 (at_ uSlices) 8 n ++ put uSlices (at_ uSlices + 16)
  let digest (first : E) (to : Nat) : Stm := .st .b1 (lit uHead) 0 first ++ .sys sysKeccak [lit slices, shr (at_ uSlices - lit slices) 4, lit to]
  .all [
    put mOk 0, put uTurns (at_ mKey + shl (k kTurns + pl tTurn) 3), must 850 (lt (pl tTurn) (k (kTurns + 1))), put uTurn (w8 (at_ uTurns)),
    put uAbsorb (band (at_ uTurn) 0xffff), put uDraw (band (shr (at_ uTurn) 16) 0xffff), put uTimes (shr (shl (at_ uTurn) 1) 33),
    -- A turn that draws nothing closes one block, for the frame after it.
    put uBlocks (shr (at_ uDraw + 7) 3), .unless (ne (at_ uBlocks) 0) (put uBlocks 1), put uN (pl tBlock), put uPending 0, put uLays 0,
    .unless (ne (at_ uN) 0) <| .all [
      put uPending (at_ uAbsorb),
      -- The words the check lays are absorbed after the proof's: the key's, and then those the program has ready. A turn that has them is run by the operation that makes them, and by no other.
      .unless (eq (shr (at_ uTurn) 63) 0) <| .all [
        must 851 (ne (at_ mLaying) 0), must 852 (lt (pl tTurn + 1) (k (kTurns + 1))), put uWord (w8 (at_ uTurns) 8), put uLays (shr (at_ mLayN) 3 + 1)]],
    put uTaken (pl tTaken), subTo uHeader (k kHeader) (at_ uTaken), .unless (le (at_ uHeader) (at_ uPending)) (put uHeader (at_ uPending)),
    when (le (at_ uTaken + at_ uPending) (at_ mThere)) <| take (lit pBlock + (at_ uPending + at_ uLays) * lit pBlockWord + at_ uHeader * lit pHeaderWord) <| .all [
      put uFrom (at_ mProof + shl (at_ uTaken) 3), must 853 (le (at_ uFrom + shl (at_ uPending) 3) (at_ mEnd)),
      .unless (eq (at_ uHeader) 0) (must 854 (le (k kHeaderAt + at_ uTaken + at_ uHeader) (at_ mKeyN)) ++ .call fHeader),
      put uHead (bor (.lit 0x3146475244000004) (shl (band (ck cConsumed) 255) 16)), .unless (ne (at_ uDraw) 0) (.st .b1 (lit uHead) 1 1),
      put uSlices (lit slices), slot (lit uHead) 8, slot (at_ mC + lit (8 * cChain)) 64, .unless (eq (at_ uPending) 0) (slot (at_ uFrom) (shl (at_ uPending) 3)),
      .unless (eq (at_ uLays) 0) (slot (lit uWord) 8 ++ slot (at_ mLayAt) (at_ mLayN)),
      digest 4 dig, digest 5 (dig + 32),
      minTo uTook (at_ uN) (shr (at_ uDraw) 3), put uTook (at_ uDraw - shl (at_ uTook) 3), .unless (le (at_ uTook) 8) (put uTook 8),
      must 855 (le (pl tDrawn + at_ uTook) (k kDraws)), copyN (at_ mDraws + shl (pl tDrawn) 3) (lit dig) (shl (at_ uTook) 3), copy 64 (at_ mC) (lit dig) (8 * cChain),
      setCk cConsumed (at_ uTook), setPl tTaken (at_ uTaken + at_ uPending), setPl tDrawn (pl tDrawn + at_ uTook), setPl tBlock (at_ uN + 1),
      .unless (ne (at_ uN + 1) (at_ uBlocks)) <| .all [
        setPl tBlock 0, put uN (pl tTimes + 1), .unless (eq (at_ uN) (at_ uTimes)) (setPl tTimes (at_ uN)),
        .unless (ne (at_ uN) (at_ uTimes)) (setPl tTimes 0 ++ setPl tTurn (pl tTurn + 1 + shr (at_ uTurn) 63))],
      put mOk 1]]

/-! ## The operations that go on with it -/

/-- The end: the transcript is done to its last turn, and then the openings are next. -/
def endH : Stm := .all [
  reachS (k kAbsorbed) 0,
  .unless (eq (at_ mOk) 0) <| .all [
    put V11 (pl tTurn),
    .unless (eq (at_ V11) (k (kTurns + 1))) (.call fTurn ++ .unless (eq (at_ mOk) 0) (put mNext (at_ mO))),
    .unless (ne (at_ V11) (k (kTurns + 1))) (setCk cPhase (lit phFactors) ++ zero 72 (at_ mC) (8 * cAt) ++ put mGo 1)]]
where V11 := V 11 0

def wN := V 11 1
def wTo := V 11 2
def wI := V 11 3
def wG := V 11 4
def wDone := V 11 5

/-- `dst n`, then `n` operands: those values as a proof has them, in the registers from `dst` on, and the transcript's next turn, which is the one that absorbs them after its word of the key. The turns
before it are run first. It is done at once or not at all: a call that cannot pay for the turn, or has not the words of the proof the turn absorbs before them, leaves the transcript where it is, and the next
one makes the values again. -/
def laidH : Stm :=
  let turn : E := w8 (at_ mKey + shl (k kTurns + pl tTurn) 3)
  .all [
    units 3, put wN (o 2), units (at_ wN + 3), put mOk 1, put wDone 0, .unless (ne (pl tTurn) (k (kTurns + 1))) (put wDone 1),
    .unless (ne (at_ wDone) 0) <| .loop (.all [
      put wG 0, must 856 (lt (pl tTurn) (k (kTurns + 1))),
      -- Until it is the turn that has laid words, at its first block.
      put wI (bor (bxor (shr turn 63) 1) (pl tBlock)), .unless (eq (at_ wI) 0) (.call fTurn ++ put wG (at_ mOk))]) (ne (at_ wG) 0),
    .unless (eq (at_ mOk) 0) <| take (lit pOp + at_ wN * lit (pRead + pLoad)) <| .all [
      row wTo (o 1) (at_ wN),
      forTo wI 0 (at_ wN) (operandS (w2 (at_ mO + shl (at_ wI) 1) 6) ++ wordsS (nth (at_ wTo) (at_ wI)) (at_ oP)),
      put mOk 1, .unless (ne (at_ wDone) 0) (put mLaying 1 ++ put mLayAt (at_ wTo) ++ put mLayN (at_ wN * 24) ++ .call fTurn ++ put mLaying 0),
      .unless (eq (at_ mOk) 0) (next (at_ wN + 3))]]

/-- `dst alpha at`: the ring switch's sum of the 64 absorbed values from `at`: `sum_(k < 192) c_k alpha^k`, the bits of `c_k` those at `k` of the 64 values. -/
def ringH : Stm := .all [
  units 4, reachS (o 3 + 192) 0,
  .unless (eq (at_ mOk) 0) <| take (lit (3 * 64 * pMul + 3 * 4000)) <| .all [
    operandS (o 2), put pA (at_ oP), .call fCookM, zero3 (lit v1),
    forDown wN 3 (.all [
      put wTo (at_ mProof + shl (o 3 + at_ wN) 3), forTo wI 0 64 (.st .b8 (lit lanes64 + shl (at_ wI) 3) 0 (w8 (nth (at_ wTo) (at_ wI)))), .call fTranspose,
      forDown wI 64 (toTowerS (w8 (lit lanes64 + shl (at_ wI) 3)) ++ .call fRingStep)]),
    put wI (o 1), .unless (eq (at_ wI) (lit none_)) (row wTo (at_ wI) 1 ++ cp (at_ wTo) (lit v1)), .unless (ne (at_ wI) (lit none_)) (allZero 857 24 (lit v1)), next 4]]
/-- `v1 := v1 alpha + twO`, `alpha` at `cooked`. -/
def ringStepF : Code := .all [.ops [const r1 (.ofNat cooked), const r2 (.ofNat v1), mov r3 r2], .call fMul, .ops [const r1 (.ofNat v1), const r2 (.ofNat twO), ld64 r0 r1 0, ld64 r2 r2 0, xor r0 r2, st64 r1 0 r0], fine]

/-! ## The ring switch's weight -/

def zP := V 12 0
def zN := V 12 1
def zI := V 12 2
def zJ := V 12 3
def zK := V 12 4
def zS := V 12 5
def zT := V 12 6
def zZ := V 12 7
def zR := V 12 8
def zAcc := V 12 9
def zA := V 12 10
def zMask := V 12 11
def zX := V 12 12
def zD := V 12 13

/-- One piece of `frobH`, if it fits: `mOk` says so. `tPiece` is one more than the powers done.

The weight is `sum_(i < 192) c_i prod_t (1 + r_t + z_t^(2^i))`, where `c_i = s_(i mod 64) t_(i mod 3)`, `s_a = sum_u alpha^u dual_X(u)^(2^a)` and `t_b = sum_v alpha^(64 v) dual_Y(v)^(2^b)`. The dual of a
polynomial basis is `dual_X(u) = b_u / m'(X)` for `m(T) = (T + X) sum_u b_u T^u`, so `s_a = m(alpha) / ((alpha + X_a) m'(X_a))` with `X_a = X^(2^a)`, and `m(alpha)` is the product of all `alpha + X_a`:
`s_a` is the product of the others over `m'(X_a)`. The conjugate `i = a + 64 j` of a value is the `j`-th over `GF(2^64)` of its `2^a`-th power, which costs no product. -/
def frobPieceF : Stm :=
  let xs (a : E) : E := w8 (at_ mKey + shl (k kFrobX + a) 3)
  let factor (a : E) : Stm := cp (lit v2) (at_ zP) ++ .st .b8 (lit v2) 0 (bxor (w8 (lit v2)) (xs a))
  let point (i : E) : E := w2 (at_ mO + shl i 1) 6
  .all [
    put zN count, must 860 (le (at_ zN) 32), put zS (at_ mFrob), put zT (at_ mFrob + lit (24 * 64)), put zZ (at_ zT + 72), put zR (at_ zZ + lit (24 * 32)), put zAcc (at_ zR + lit (24 * 32)),
    put zI (pl tPiece), put mOk 0,
    .unless (ne (at_ zI) 0) <| take (lit (pProduct * (3 * 64 + 3 + 8) + (pScaled + 300) * 64 + 4000) + at_ zN * 300) <| .all [
      units 3, operandS (o 2), put zP (at_ oP), units (3 + shl (at_ zN) 1), one3 (lit v1),
      forTo zJ 0 64 (.all [cp (nth (at_ zS) (at_ zJ)) (lit v1), factor (at_ zJ), mulS (lit v1) (lit v1) (lit v2)]),
      one3 (lit v1),
      forDown zJ 64 (.all [
        put zX (nth (at_ zS) (at_ zJ)), mulS (lit v3) (at_ zX) (lit v1), scaleS (at_ zX) (lit v3) (xs (at_ zJ + 64)), factor (at_ zJ), mulS (lit v1) (lit v1) (lit v2)]),
      -- `alpha^(64 v) Y^d`.
      cp (lit v3) (at_ zP), forTo zJ 0 6 (squareS (lit v3) (lit v3)), one3 (lit v1), zero 72 (at_ zT),
      forTo zJ 0 3 (.all [
        cp (lit v2) (lit v1),
        forTo zD 0 3 (.all [
          forTo zK 0 3 (.unless (eq (band (shr (w8 (at_ mKey + shl (k kFrobY + at_ zK * 3 + at_ zJ) 3)) (at_ zD)) 1) 0) (put zX (nth (at_ zT) (at_ zK)) ++ add3 (at_ zX) (at_ zX) (lit v2))),
          -- `(a, b, c) Y = (c, a + c, b)`.
          put zX (w8 (lit v2) 16), .st .b8 (lit v2) 16 (w8 (lit v2) 8), .st .b8 (lit v2) 8 (bxor (w8 (lit v2)) (at_ zX)), .st .b8 (lit v2) 0 (at_ zX)]),
        mulS (lit v1) (lit v1) (lit v3)]),
      zero3 (at_ zAcc),
      forTo zJ 0 (at_ zN) (.all [
        operandS (point (at_ zJ)), cp (nth (at_ zZ) (at_ zJ)) (at_ oP), operandS (point (at_ zN + at_ zJ)), put zX (nth (at_ zR) (at_ zJ)), cp (at_ zX) (at_ oP), flip3 (at_ zX)]),
      setPl tPiece 1, put mOk 1],
    .unless (eq (at_ zI) 0) <| take ((at_ zN * 3 + 4) * lit pProduct + at_ zN * lit pSquare + at_ zN * 180 + 1000) <| .all [
      put zA (at_ zI - 1), zero3 (lit v3),
      -- `64 j + a` is `j + a` modulo 3, which `zMask` is for the first.
      put zMask (at_ zA), .loop (put zMask (band (at_ zMask) 3 + shr (at_ zMask) 2)) (gt (at_ zMask) 3), .unless (ne (at_ zMask) 3) (put zMask 0),
      forTo zJ 0 3 (.all [
        cp (lit v1) (nth (at_ zT) (at_ zMask)), put zMask (at_ zMask + 1), .unless (ne (at_ zMask) 3) (put zMask 0),
        forTo zK 0 (at_ zN) (.all [
          put zX (nth (at_ zZ) (at_ zK)), put zD (nth (at_ zR) (at_ zK)), .st .b8 (lit v2) 0 (bxor (w8 (at_ zX)) (w8 (at_ zD))),
          -- The conjugates of `(a, b, c)` over the base field are `(a, c, b + c)` and `(a, b + c, b)`.
          .unless (ne (at_ zJ) 0) (.st .b8 (lit v2) 8 (bxor (w8 (at_ zX) 8) (w8 (at_ zD) 8)) ++ .st .b8 (lit v2) 16 (bxor (w8 (at_ zX) 16) (w8 (at_ zD) 16))),
          .unless (ne (at_ zJ) 1) (.st .b8 (lit v2) 8 (bxor (w8 (at_ zX) 16) (w8 (at_ zD) 8)) ++ .st .b8 (lit v2) 16 (bxor (bxor (w8 (at_ zX) 8) (w8 (at_ zX) 16)) (w8 (at_ zD) 16))),
          .unless (ne (at_ zJ) 2) (.st .b8 (lit v2) 8 (bxor (bxor (w8 (at_ zX) 8) (w8 (at_ zX) 16)) (w8 (at_ zD) 8)) ++ .st .b8 (lit v2) 16 (bxor (w8 (at_ zX) 8) (w8 (at_ zD) 16))),
          mulS (lit v1) (lit v1) (lit v2)]),
        add3 (lit v3) (lit v3) (lit v1)]),
      mulAccS (at_ zAcc) (nth (at_ zS) (at_ zA)) (lit v3), put mOk 1,
      .unless (ne (at_ zA) 63) <| .all [
        setPl tPiece 0, put zX (o 1),
        .unless (eq (at_ zX) (lit none_)) (row zP (at_ zX) 1 ++ cp (at_ zP) (at_ zAcc)), .unless (ne (at_ zX) (lit none_)) (allZero 861 24 (at_ zAcc))],
      .unless (eq (at_ zA) 63) (forTo zK 0 (at_ zN) (put zX (nth (at_ zZ) (at_ zK)) ++ squareS (at_ zX) (at_ zX)) ++ setPl tPiece (at_ zI + 1))]]

/-- `(op, n) dst alpha`, `n` operands `z`, `n` operands `r`: the ring switch's weight at `r` of `eq(z, .)`. -/
def frobH : Stm := .all [
  .loop (.call fFrobPiece ++ put zK 0 ++ .unless (eq (at_ mOk) 0) (put zK (pl tPiece))) (ne (at_ zK) 0),
  .unless (eq (at_ mOk) 0) (next (shl count 1 + 3))]

/-! ## The program -/

def programF : Stm := .all [
  put wI (pl tPc), .unless (ne (at_ wI) 0) (put wI (k kStart)), must 865 (lt (at_ wI) (k (kOps + 1))), put mO (at_ mOps + shl (at_ wI) 1),
  put mAbs (band (shr (pl tCalled) 32) 0xffff), put mDrw (shr (pl tCalled) 48), .call fLoop,
  .unless (ne (at_ mGo) 0) (setPl tPc (shr (at_ mO - at_ mOps) 1))]

end SolanaLift.Crank
