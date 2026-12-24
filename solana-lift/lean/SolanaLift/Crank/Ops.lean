-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Crank.Value

/-!
# The operations that keep their work in registers

An operation is a function without arguments: `r7` is where its units are, `r8` the end of the program. It returns in `r1` where the program goes on, or zero when the units
left, or the words of the proof that are there, do not suffice; then it has done nothing. The numbers of the operations are `dsig_solana_wire::semvm::machine::op`.

The loops over values (`run`) are called by statements (`SolanaLift.Crank.Loops`), which look at the operation and keep where in it the check is.
-/

namespace SolanaLift.Crank
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

def atw (i : Nat) : Int16 := i16 (8 * (cAt + i))
/-- `d := ` the number beside the operation, or its low `n` bits. -/
def countC (d : Reg) : List Insn := [unit d 0, rsh d 8]

/-- An operation, and that nothing failed. -/
def ended (c : Code) : Code := .seq c fine

/-! ## Reading -/

/-- `reach`: `r1` says whether the transcript has taken `r1` words and drawn `r2`, once it has gone on as far as it may. -/
def reachF : Code := .all [
  .ops [mov r6 r1, mov r7 r2],
  .loop (.all [
    .ops [ldm r3 mC, ld64 r0 r3 (atw tTaken), ld64 r2 r3 (atw tDrawn), movi r8 0, movi r1 1, movi r4 0],
    .unless ⟨.le, r6, .reg r0⟩ [movi r4 1], .unless ⟨.le, r7, .reg r2⟩ [movi r4 1],
    .unless ⟨.eq, r4, .imm 0⟩ (.all [.ops [ldm r1 mKey, ld64 r1 r1 (i16 (8 * kAbsorbed))], sure 780 ⟨.le, r6, .reg r1⟩, callC fTurn, .ops [ldm r1 mOk, mov r8 r1]])]) ⟨.ne, r8, .imm 0⟩, fine]
def reachMF : Code := .all [.ops [ldm r1 rcT, ldm r2 rcD], callC fReach, .ops [stm mOk r1], fine]

/-- `body` if `r1` is not zero, which it is after it if the work did not fit. -/
def ifSo (body : Code) : Code := .unless ⟨.eq, r1, .imm 0⟩ body

/-- `(op, n) dst at`: the `n` values from word `at` on, of those absorbed or of those drawn. -/
def absorbedH : Code := .all [
  unitsC 3, .ops (countC r1 ++ [muli r1 3, unit r2 2, add r1 r2, ldm r2 mAbs, add r1 r2, movi r2 0]), callC fReach,
  ifSo (.all [.ops ([unit r1 2, ldm r2 mAbs, add r1 r2, lsh r1 3, ldm r2 mProof, add r1 r2, unit r2 1] ++ countC r3), callC fRead, ifSo (nextC 3)])]
def drawnH : Code := .all [
  unitsC 3, .ops (countC r2 ++ [muli r2 3, unit r1 2, add r2 r1, ldm r1 mDrw, add r2 r1, movi r1 0]), callC fReach,
  ifSo (.all [.ops ([unit r1 2, ldm r2 mDrw, add r1 r2, lsh r1 3, ldm r2 mDraws, add r1 r2, unit r2 1] ++ countC r3), callC fRead, ifSo (nextC 3)])]
/-- The same of words that are written and that the transcript has not taken. A word of the header is the key's once the transcript has taken it, and not before. -/
def writtenH : Code := .all [
  unitsC 3, .ops ([unit r1 2, ldm r2 mAbs, add r1 r2, ldm r3 mKey, ld64 r2 r3 (i16 (8 * kHeader))]), sure 781 ⟨.ge, r1, .reg r2⟩,
  .ops (countC r2 ++ [muli r2 3, add r2 r1, ld64 r4 r3 (i16 (8 * kAbsorbed))]), sure 781 ⟨.le, r2, .reg r4⟩,
  .ops [ldm r4 mThere, mov r5 r1, movi r1 0],
  .unless ⟨.gt, r2, .reg r4⟩ (.all [.ops ([mov r1 r5, lsh r1 3, ldm r2 mProof, add r1 r2, unit r2 1] ++ countC r3), callC fRead, ifSo (nextC 3)])]

/-! ## Words -/

/-- `r6 := ` the word of the proof that unit `i` says, and `body`, if the transcript has taken it. -/
def wordC (i : Nat) (body : Code) : Code := .all [
  .ops [unit r1 i, addi r1 1, movi r2 0], callC fReach, ifSo (.seq [unit r6 i, lsh r6 3, ldm r1 mProof, add r6 r1, ld64 r6 r6 0] body)]

/-- `at w w w w`: the absorbed word is this one. -/
def wordH : Code := .seq (unitsC 2) <| wordC 1 <| takeC (.imm (i32 pOp)) <| .all [.ops [ld64 r1 r7 4], sure 782 ⟨.eq, r1, .reg r6⟩, nextC 6]
/-- `at at`: two absorbed words are one. -/
def sameH : Code := .all [
  unitsC 3, .ops [unit r1 1, unit r2 2], .unless ⟨.ge, r1, .reg r2⟩ [mov r1 r2], .ops [addi r1 1, movi r2 0], callC fReach,
  ifSo <| takeC (.imm (i32 pOp)) <| .all [
    .ops [ldm r3 mProof, unit r1 1, lsh r1 3, add r1 r3, ld64 r1 r1 0, unit r2 2, lsh r2 3, add r2 r3, ld64 r2 r2 0], sure 783 ⟨.eq, r1, .reg r2⟩, nextC 3]]
/-- `at bits`: the low bits of the drawn word are zero. -/
def grindH : Code := .all [
  unitsC 2, .ops [movi r1 0, unit r2 1, addi r2 1], callC fReach,
  ifSo <| takeC (.imm (i32 pOp)) <| .all [
    nextC 3, .ops [unit r2 2, unit r3 1, lsh r3 3, ldm r4 mDraws, add r3 r4, ld64 r3 r3 0], sure 784 ⟨.le, r2, .imm 64⟩,
    .unless ⟨.eq, r2, .imm 0⟩ (.seq [movi r4 64, sub r4 r2, .alu64Reg .lsh r3 r4] (sure 784 ⟨.eq, r3, .imm 0⟩))]]

/-- The sum in `r3`, `r4` and `r5` goes to the register that unit `i` says, and the next operation is `n` units on. -/
def putC (i n : Nat) : Code := .all [.ops [unit r6 i], target r6 r0, .ops (st3 r6 0), zeroed r6, nextC n]

/-- `(op, n) dst at`, then `n` times `bit x`: the sum of the `x` whose bit of the absorbed word is set. -/
def selectH : Code := .seq (unitsC 3) <| wordC 2 <|
  .seq (.ops (countC r2 ++ [mov r3 r2, muli r3 (i32 pTerm), addi r3 (i32 pOp)])) <| takeC (.reg r3) <| .all [
    -- `r1` a pair, `r2` the end of the pairs.
    .ops [mov r1 r7, addi r1 6, lsh r2 2, add r2 r1], sure 785 ⟨.le, r2, .reg r8⟩, .ops [st64 fp (-8) r2, movi r3 0, movi r4 0, movi r5 0],
    .unless ⟨.eq, r1, .reg r2⟩ <| .loop (.all [
      .ops [ld16 r0 r1 0, andi r0 63, mov r2 r6, .alu64Reg .rsh r2 r0, andi r2 1],
      .unless ⟨.eq, r2, .imm 0⟩ (.all [.ops [ld16 r0 r1 2], operand r0 r2, .ops [ld64 r2 r0 0, xor r3 r2, ld64 r2 r0 8, xor r4 r2, ld64 r2 r0 16, xor r5 r2]]),
      .ops [addi r1 4, ld64 r2 fp (-8)]]) ⟨.ne, r1, .reg r2⟩,
    .ops [st64 fp (-8) r1, unit r6 1], target r6 r0, .ops (st3 r6 0), zeroed r6, .ops [ld64 r1 fp (-8)]]

/-- `(op, n) dst at x`: the sum of those of the `n` registers from `x` on whose bit of the absorbed word at `at` is set. -/
def bitsH : Code := .seq (unitsC 3) <| wordC 2 <|
  .seq (.ops (countC r2 ++ [mov r3 r2, muli r3 (i32 pTerm), addi r3 (i32 pOp)])) <| takeC (.reg r3) <| .all [
    unitsC 4, .ops [unit r1 3], rowC r1 r2 r3,
    .unless ⟨.ge, r2, .imm 64⟩ [movi r3 64, sub r3 r2, .alu64Reg .lsh r6 r3, .alu64Reg .rsh r6 r3],
    -- Of no registers there is nothing: a word is not moved by 64.
    .unless ⟨.ne, r2, .imm 0⟩ [movi r6 0],
    .ops [movi r3 0, movi r4 0, movi r5 0],
    .unless ⟨.eq, r6, .imm 0⟩ <| .loop (.all [.ops [mov r0 r6, andi r0 1],
      .unless ⟨.eq, r0, .imm 0⟩ [ld64 r2 r1 0, xor r3 r2, ld64 r2 r1 8, xor r4 r2, ld64 r2 r1 16, xor r5 r2], .ops [rsh r6 1, addi r1 24]]) ⟨.ne, r6, .imm 0⟩,
    putC 1 4]

/-! ## Sums and products -/

/-- `dst a b`: `a b`. -/
def mulH : Code := takeC (.imm (i32 pMul)) <| .all [
  opnd r1 r4 2, opnd r2 r4 3, .ops [unit r6 1], target r6 r4, .ops [mov r3 r6], .call fProd, zeroed r6, nextC 4]
/-- `dst t a b`: `t + a b`. -/
def mulAddH : Code := takeC (.imm (i32 (pMul + pTerm))) <| .all [
  opnd r1 r4 3, opnd r2 r4 4, .ops (frame r3 24), .call fProd,
  opnd r2 r4 2, .ops [unit r6 1], target r6 r4, .ops (frame r3 24 ++ xor3 r6 r2 r3 r0 r1), zeroed r6, nextC 5]
/-- `dst a b`: `a + b`. -/
def addH : Code := takeC (.imm (i32 pAdd)) <| .all [
  opnd r1 r4 2, opnd r2 r4 3, .ops [unit r6 1], target r6 r4, .ops (xor3 r6 r1 r2 r0 r3), zeroed r6, nextC 4]

-- Of a frame: the sum, two factors, counts.
def aSum := 24
def aLeft := 48
def aRight := 72
def aN : Int16 := -80
def aM : Int16 := -88
def fr (n : Nat) : Int16 := -(i16 n)

/-- `(op, terms) (products, scaled) dst`, terms, then each product `(left, right)` with its operands, then each scaled `(scalar) x`: the sum of all. An operand list is a sum; none on the right is the
left's square. -/
def sumH : Code :=
  .seq (unitsC 2) <| .seq (.ops (countC r5 ++ [unit r3 1, mov r4 r3, andi r3 255, rsh r4 8, st64 fp aN r3, st64 fp aM r4,
    mov r2 r5, muli r2 (i32 pTerm), muli r3 (i32 pProduct), add r2 r3, muli r4 (i32 pScaled), add r2 r4, addi r2 (i32 pOp)])) <|
  takeC (.reg r2) <| .all [
    .ops [mov r1 r7, addi r1 6, mov r6 r5, lsh r6 1, add r6 r1], sure 786 ⟨.le, r6, .reg r8⟩, .ops [mov r2 r6], callC fTotal, .ops (st3 fp (fr aSum)),
    -- `r6` is the next unit.
    .ops [ld64 r0 fp aN], .unless ⟨.eq, r0, .imm 0⟩ <| .loop (.all [
      .ops [mov r1 r6, addi r1 2], sure 786 ⟨.le, r1, .reg r8⟩,
      .ops [ld16 r0 r6 0, mov r2 r0, andi r2 255, rsh r0 8, lsh r2 1, add r2 r1, lsh r0 1, mov r6 r2, add r6 r0], sure 786 ⟨.le, r6, .reg r8⟩,
      callC fTotal, .ops (st3 fp (fr aLeft) ++ frame r2 aLeft),
      .unless ⟨.eq, r1, .reg r6⟩ (.seq (.ops [mov r2 r6]) (.seq (callC fTotal) (.ops (st3 fp (fr aRight) ++ frame r2 aRight)))),
      .ops (frame r1 aLeft ++ frame r3 aSum), .call fProdAcc, .ops [ld64 r0 fp aN, addi r0 (-1), st64 fp aN r0]]) ⟨.ne, r0, .imm 0⟩,
    .ops [ld64 r0 fp aM], .unless ⟨.eq, r0, .imm 0⟩ <| .loop (.all [
      .ops [mov r0 r6, addi r0 4], sure 786 ⟨.le, r0, .reg r8⟩,
      .ops [ld16 r2 r6 0, ldm r0 mNscalars], sure 787 ⟨.lt, r2, .reg r0⟩,
      .ops ([lsh r2 3, ldm r0 mScalars, add r2 r0, ld64 r0 r2 0, st64 fp (fr aRight) r0, movi r0 0, st64 fp (fr aRight + 8) r0, st64 fp (fr aRight + 16) r0, ld16 r1 r6 2]), operand r1 r2,
      .ops (frame r2 aRight ++ frame r3 aSum), .call fProdAcc, .ops [addi r6 4, ld64 r0 fp aM, addi r0 (-1), st64 fp aM r0]]) ⟨.ne, r0, .imm 0⟩,
    .ops [st64 fp aN r6, unit r6 2], target r6 r4, .ops (frame r1 aSum ++ mov3 r6 r1 r0), zeroed r6, .ops [ld64 r1 fp aN], sure 786 ⟨.le, r1, .reg r8⟩]

/-- `(op, products) terms dst`, terms, then each product's two operands. -/
def dotH : Code :=
  .seq (unitsC 2) <| .seq (.ops (countC r3 ++ [st64 fp aN r3, unit r5 1, mov r2 r5, muli r2 (i32 pTerm), muli r3 (i32 pProduct), add r2 r3, addi r2 (i32 pOp)])) <|
  takeC (.reg r2) <| .all [
    .ops [mov r1 r7, addi r1 6, mov r6 r5, lsh r6 1, add r6 r1, mov r2 r6, ld64 r0 fp aN, lsh r0 2, add r2 r0, st64 fp aM r2], sure 786 ⟨.le, r2, .reg r8⟩,
    .ops [mov r2 r6], callC fTotal, .ops (st3 fp (fr aSum)),
    .ops [ld64 r0 fp aM], .unless ⟨.eq, r6, .reg r0⟩ <| .loop (.all [
      .ops [ld16 r1 r6 0], operand r1 r4, .ops [ld16 r2 r6 2], operand r2 r4, .ops (frame r3 aSum), .call fProdAcc, .ops [addi r6 4, ld64 r0 fp aM]]) ⟨.ne, r6, .reg r0⟩,
    .ops [unit r6 2], target r6 r4, .ops (frame r1 aSum ++ mov3 r6 r1 r0), zeroed r6, .ops [ld64 r1 fp aM]]

/-- `(op, n) dst x t`, then `n` operands: `t`, or nothing, and the products of the registers from `x` on, each with its operand. -/
def gatherH : Code :=
  .seq (.ops (countC r2 ++ [muli r2 (i32 pProduct), addi r2 (i32 (pOp + pTerm))])) <| takeC (.reg r2) <| .all [
    unitsC 4, .ops ([unit r1 2] ++ countC r2), rowC r1 r2 r3, .ops ([st64 fp aM r1, mov r6 r7, addi r6 8, lsh r2 1, add r2 r6, st64 fp aN r2]), sure 786 ⟨.le, r2, .reg r8⟩,
    .ops (frame r1 aSum ++ nil3 r1 r0), .ops [unit r1 3],
    .unless ⟨.eq, r1, .imm (i32 none_)⟩ (.all [operand r1 r2, .ops (frame r2 aSum ++ mov3 r2 r1 r0)]),
    .ops [ld64 r0 fp aN], .unless ⟨.eq, r6, .reg r0⟩ <| .loop (.all [
      .ops [ld16 r2 r6 0], operand r2 r4, .ops ([ld64 r1 fp aM] ++ frame r3 aSum), .call fProdAcc,
      .ops [ld64 r1 fp aM, addi r1 24, st64 fp aM r1, addi r6 2, ld64 r0 fp aN]]) ⟨.ne, r6, .reg r0⟩,
    .ops [unit r6 1], target r6 r4, .ops (frame r1 aSum ++ mov3 r6 r1 r0), zeroed r6, .ops [ld64 r1 fp aN]]

/-- `(op, n) dst`, then `n` times `a b`: the product of all `1 + x + y`, `x` the registers in a row from `a` on, one more than its high three bits say, and `y` those from `b` on, or each time the
constant `b`. -/
def prodH : Code :=
  .seq (.ops (countC r2 ++ [mov r1 r7, addi r1 4, lsh r2 2, add r2 r1])) <| .seq (sure 786 ⟨.le, r2, .reg r8⟩) <| .seq [st64 fp aN r2, movi r3 0] <|
  .seq (.unless ⟨.eq, r1, .reg r2⟩ <| .loop [ld16 r0 r1 0, rsh r0 13, addi r0 1, add r3 r0, addi r1 4] ⟨.ne, r1, .reg r2⟩) <|
  .seq [muli r3 (i32 (pMul + 2 * pTerm)), addi r3 (i32 pOp)] <| takeC (.reg r3) <| .all [
    -- `aM` is how many of the run are left, and one more; `r6` the pair; at `-96` and `-104` the units of `x` and `y`; at `-112` whether there was a factor before.
    .ops [mov r6 r7, addi r6 4, movi r0 0, st64 fp (-112) r0] , .ops (frame r1 aSum ++ nil3 r1 r0 ++ [movi r0 1, st64 fp (fr aSum) r0, ld64 r0 fp aN]),
    .unless ⟨.eq, r6, .reg r0⟩ <| .loop (.all [
      .ops [ld16 r0 r6 0, mov r1 r0, rsh r1 13, addi r1 1, st64 fp aM r1, andi r0 0x1fff, st64 fp (-96) r0, ld16 r0 r6 2, st64 fp (-104) r0],
      .loop (.all [
        .ops [ld64 r1 fp (-96)], operand r1 r3, .ops [ld64 r2 fp (-104)], operand r2 r3, .ops (frame r3 aLeft ++ xor3 r3 r1 r2 r0 r4 ++ [ld64 r0 r3 0, .alu64Imm .xor r0 1, st64 r3 0 r0]),
        .ops [ld64 r0 fp (-112)],
        .unless ⟨.eq, r0, .imm 0⟩ (.seq (.ops (frame r1 aSum ++ frame r2 aLeft ++ [mov r3 r1])) (.call fProd)),
        .ops [ld64 r0 fp (-112)],
        .unless ⟨.ne, r0, .imm 0⟩ (.ops (frame r1 aSum ++ frame r2 aLeft ++ mov3 r1 r2 r0 ++ [movi r0 1, st64 fp (-112) r0])),
        -- The next register of each run; a constant stays.
        .ops [ld64 r0 fp (-96), addi r0 1, st64 fp (-96) r0, ld16 r0 r6 2],
        .unless ⟨.ge, r0, .imm (i32 constFrom)⟩ [ld64 r0 fp (-104), addi r0 1, st64 fp (-104) r0],
        .ops [ld64 r0 fp aM, addi r0 (-1), st64 fp aM r0]]) ⟨.ne, r0, .imm 0⟩,
      .ops [addi r6 4, ld64 r0 fp aN]]) ⟨.ne, r6, .reg r0⟩,
    .ops [unit r6 1], target r6 r4, .ops (frame r1 aSum ++ mov3 r6 r1 r0), zeroed r6, .ops [ld64 r1 fp aN]]

/-! ## Registers in a row -/

/-- The runs `x count` from unit `at'` on, as many as the operation says, go to the registers from `r3` on; `after` is next, with `r1` the unit after them. -/
def runsC (at' : Nat) (dst : List Insn) (after : Code) : Code :=
  .seq (.ops (countC r2 ++ [mov r1 r7, addi r1 (i32 (2 * at')), mov r5 r2, lsh r5 2, add r5 r1])) <| .seq (sure 786 ⟨.le, r5, .reg r8⟩) <| .seq [st64 fp (-8) r5, movi r4 0] <|
  .seq (.unless ⟨.eq, r1, .reg r5⟩ <| .loop [ld16 r0 r1 2, add r4 r0, addi r1 4] ⟨.ne, r1, .reg r5⟩) <|
  .seq [mov r5 r4, muli r5 (i32 pAdd), mov r3 r2, muli r3 (i32 pRead), add r5 r3, addi r5 (i32 pOp)] <| takeC (.reg r5) <|
    .seq (.ops ([mov r1 r7, addi r1 (i32 (2 * at'))] ++ dst)) <| .seq (callC fLay) <| .seq [ld64 r1 fp (-8)] after

/-- `(op, n) dst`, then `n` times `x count`: the `count` registers from `x` on, or the constant `x`, all of them in a row. -/
def layH : Code := runsC 2 [unit r3 1] (.ops [])
/-- `(op, n) _ pc absorbed drawn`, then `n` times `x count`: the values go to the first registers, and the program goes on at `pc`, whose places are counted from `absorbed` and `drawn`. A body calls none. -/
def callH : Code := .seq (.seq [ldm r1 mC, ld64 r1 r1 (atw tCalled)] (sure 788 ⟨.eq, r1, .imm 0⟩)) <| runsC 5 [movi r3 0] <|
  .ops [ldm r2 mOps, sub r1 r2, rsh r1 1, unit r3 3, stm mAbs r3, unit r4 4, stm mDrw r4, lsh r3 32, or r1 r3, lsh r4 48, or r1 r4, ldm r0 mC, st64 r0 (atw tCalled) r1,
    unit r1 2, lsh r1 1, add r1 r2]
def retH : Code := .all [
  .ops [ldm r0 mC, ld64 r1 r0 (atw tCalled), lsh r1 32, rsh r1 32, movi r2 0, st64 r0 (atw tCalled) r2, stm mAbs r2, stm mDrw r2], sure 789 ⟨.ne, r1, .imm 0⟩,
  .ops [ldm r0 mOps, lsh r1 1, add r1 r0]]

/-- `dst n x`: the `n` registers from `x` on. -/
def moveH : Code := .seq (unitsC 3) <| .seq [unit r2 2, muli r2 (i32 pAdd), addi r2 (i32 pOp)] <| takeC (.reg r2) <| .all [
  unitsC 4, .ops [unit r1 1, unit r3 2], rowC r1 r3 r4, .ops [unit r2 3], rowC r2 r3 r4, .ops [muli r3 24, .callSyscall sysMemmove], nextC 4]

/-- `dst n`, then `n` operands: those, in a row. -/
def copyH : Code := .seq (unitsC 3) <| .seq [unit r2 2, unit r3 1] <| .seq (rowC r3 r2 r4) <| .seq [mov r6 r3, mov r3 r2, muli r2 (i32 pAdd), addi r2 (i32 pOp)] <| takeC (.reg r2) <| .all [
  .ops [mov r1 r7, addi r1 6, lsh r3 1, add r3 r1], sure 786 ⟨.le, r3, .reg r8⟩,
  .unless ⟨.eq, r1, .reg r3⟩ <| .loop (.all [.ops [ld16 r2 r1 0], operand r2 r4, .ops (mov3 r6 r2 r0 ++ [addi r6 24, addi r1 2])]) ⟨.ne, r1, .reg r3⟩]

/-! ## Loops over values: `r6` and `r7` go forward from `eP` and `eQ`, `eN` counts what is left -/

/-- `body` for each of the `eN` values, as long as the units suffice for `price`. It keeps `r8`, the units left, and `r9`, the values left. `start` and `finish` find the heap in `r9`. -/
def each (price : Nat) (start body finish : Code) : Code := .all [
  .ops [ldm r6 eP, ldm r7 eQ], start, .ops [ldm r8 mLeft, ldm r9 eN, mov r0 r9], .unless ⟨.ge, r8, .imm (i32 price)⟩ [movi r0 0],
  .unless ⟨.eq, r0, .imm 0⟩ <| .loop (.all [.ops [addi r8 (-(i32 price))], body, .ops [addi r9 (-1), mov r0 r9], .unless ⟨.ge, r8, .imm (i32 price)⟩ [movi r0 0]]) ⟨.ne, r0, .imm 0⟩,
  .ops [mov r0 r9, const r9 heapStart, stm eN r0, stm mLeft r8, stm eP r6, stm eQ r7], finish, fine]

/-- `eP` the values made, `eQ` those that are made from them, up to `eX`: the coordinate at `cooked` splits each. -/
def tableRun : Code := each pPre (.ops [ldm r0 eX, st64 fp (-32) r0])
  (.all [.ops ([const r1 (.ofNat cooked), mov r2 r6] ++ frame r3 24), .call fMul, .ops (frame r3 24 ++ acc3 r6 r3 r0 r1 ++ [ld64 r0 fp (-32)]),
    .unless ⟨.ge, r7, .reg r0⟩ (.ops (mov3 r7 r3 r0)), .ops [addi r6 24, addi r7 24]]) (.ops [])
/-- To `eQ` the values from `eP` on, each added to the one `eX` bytes after it. -/
def halveRun : Code := each pAdd (.ops [ldm r5 eX, add r5 r6]) (.ops (xor3 r7 r6 r5 r0 r1 ++ [addi r5 24, addi r6 24, addi r7 24])) (.ops [])
/-- The value at `eQ`, or zero where `eY` is, times that at `cooked`, and the one at `eP` added, which goes down. -/
def hornerRun : Code := each pPre (.all [.ops (frame r1 24 ++ nil3 r1 r0 ++ [ldm r0 eY]), .unless ⟨.eq, r0, .imm 0⟩ (.ops (mov3 r1 r7 r0))])
  (.all [.ops ([const r1 (.ofNat cooked)] ++ frame r2 24 ++ [mov r3 r2]), .call fMul, .ops (frame r3 24 ++ acc3 r3 r6 r0 r1 ++ [addi r6 (-24)])])
  (.ops (frame r1 24 ++ mov3 r7 r1 r0))
def scaleRun : Code := each pPre (.ops []) (.all [.ops [const r1 (.ofNat cooked), mov r2 r6, mov r3 r7], .call fMul, .ops [addi r6 24, addi r7 24]]) (.ops [])
/-- At `eX`, to the value there or to zero where `eY` is, are added the products of those from `eP` on with those from `eQ` on. -/
def innerRun : Code := each pProduct (.ops (frame r1 24 ++ nil3 r1 r0)) (.all [.ops ([mov r1 r6, mov r2 r7] ++ frame r3 24), .call fProdAcc, .ops [addi r6 24, addi r7 24]])
  (.all [.ops (frame r2 24 ++ [ldm r1 eX, ldm r0 eY]), .unless ⟨.eq, r0, .imm 0⟩ (.ops (acc3 r2 r1 r0 r3)), .ops (mov3 r1 r2 r0)])
/-- `eP` indices, `eQ` where their values go: of each the low bits, of which `eZ` is the mask, number a value from `eX` on, and the others, `saN` bits up, one from `eY` on. -/
def indexRun : Code := each pMul (.ops [ldm r0 eX, st64 fp (-8) r0, ldm r0 eY, st64 fp (-16) r0, ldm r0 eZ, st64 fp (-24) r0, ldm r0 saN, st64 fp (-32) r0, ldm r0 mFrob, addi r0 (-24), st64 fp (-40) r0])
  (.all [.ops [ld16 r1 r6 0, mov r2 r1, ld64 r0 fp (-24), and r1 r0, muli r1 24, ld64 r0 fp (-8), add r1 r0, ld64 r0 fp (-32), .alu64Reg .rsh r2 r0, muli r2 24, ld64 r0 fp (-16), add r2 r0,
      ld64 r0 fp (-40)], sure 790 ⟨.le, r1, .reg r0⟩, sure 790 ⟨.le, r2, .reg r0⟩, .ops [mov r3 r7], .call fProd, .ops [addi r6 2, addi r7 24]]) (.ops [])

/-! ## The program -/

/-- The operations that are statements, which leave the next at `mNext`. The others return it. -/
def stmOps : List Nat := [0, 7, 8, 13, 14, 15, 16, 17, 18, 28, 29, 30, 31, 32, 33, 34, 35]

/-- By halves, the function of the operation `r6`, one of the `n` from `lo` on. A function keeps `r6`, and after it no other test changes what it returned. -/
def pick : Nat → Nat → Nat → Code
  | 0, _, _ => .ops []
  | d + 1, lo, n =>
    if n ≤ 1 then
      if stmOps.contains lo then .seq (.seq [movi r0 0, stm mNext r0] (.call (fOps + lo))) [ldm r1 mNext] else .call (fOps + lo)
    else
      let m := lo + n / 2
      .seq (.unless ⟨.ge, r6, .imm (i32 m)⟩ (pick d lo (n / 2))) (.unless ⟨.lt, r6, .imm (i32 m)⟩ (pick d m (n - n / 2)))

/-- The operations one after another from `mO`, until one does not fit. -/
def loopF : Code := .seq (.seq [ldm r7 mO, ldm r8 mOpsEnd] <| .loop (.all [
  sure 791 ⟨.lt, r7, .reg r8⟩, .ops [stm mO r7, ld16 r6 r7 0, andi r6 255], sure 792 ⟨.lt, r6, .imm (i32 ops_)⟩, pick 7 0 ops_, .guard ⟨.ne, r0, .imm 0⟩ none,
  .unless ⟨.eq, r1, .imm 0⟩ [mov r7 r1]]) ⟨.ne, r1, .imm 0⟩) fine

end SolanaLift.Crank
