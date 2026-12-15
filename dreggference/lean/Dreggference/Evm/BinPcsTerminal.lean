-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Zku1SemVmVerifier

/-!
# Binary JoinSplit sumcheck and terminal polynomial

`binPcsTerminal(bytes)` implements the segment of `dsig_binfield::pcs::verify_inner`
from `let mut claim = sigma` through `let final_mle = ...` for the depth-16 small
and quarter schedules (20 bit variables, one six-fold stage and eight tail rounds).

Input is 25 little-endian u64 duplex words after the batch challenges, then the
40-byte initial claim, then the contiguous `BinPcsProof::to_bytes` segment from
the sumcheck count through the last final coefficient, inclusive. The first
operation is an absorb, so any unused squeeze words are discarded. The segment
retains all four u64 counts and the native order of the arrays.

Output is 135 ABI words (u64 values) in order: 25 duplex words after the last
draw, five limbs each of the final claim and P_low(r_tail), six (alpha,beta)
pairs and eight tail challenges. The next transcript operation absorbs the
nonce. A verifier continuing by drawing instead would also need the squeeze
position. All extension elements have five limbs, c0 first.

This is a pure arithmetic and transcript subroutine. The enclosing verifier
must derive the starting state and claim, compute W(r'), check claim =
P_low(r_tail) W(r'), and verify the opening, PoW and surrounding relation.
There is no receipt selector or boolean acceptance result.
-/

namespace Dreggference.Evm.BinPcsTerminal

set_option autoImplicit false
open Dreggference.Evm EvmDsl Zku1

private def c := pushNat
private def ld (a : Nat) := eMload (c a)
private def st (a : Nat) := mstore (c a)
private def advance (a n : Nat) := st a (eAdd (ld a) (c n))
private def need (b : EvmStmt) := require b "InvalidTerms()"
private def op (b : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat b))
private def dup (n : Nat) := op (0x7f + n)

/-- Same two carryless products as `Zku1.fnClmul2`. Keep the ten split
operands on the stack. For residue e, all five products with i+j = e mod 5
share the same output mask, so XOR first and mask once. Each MUL is still
separate, preserving the carry bound of `Zku1.mask5_class_sizes`. -/
private def packedClmul : EvmFn := {
  name := "_packed_clmul2"
  body := seqList (
    ((List.range 5).map fun i => eAnd (ld vCA) (ld (mMASK5 + 32 * i))) ++
    ((List.range 5).map fun j => eAnd (ld vCB) (ld (mMASK5W + 32 * j))) ++
    ((List.range 5).flatMap fun e =>
      -- Bottom to top: x[0..5), y[0..5), optional total, optional partial.
      ((List.range 5).flatMap fun i =>
        let j := (e + 5 - i) % 5
        let above := (if e = 0 then 0 else 1) + (if i = 0 then 0 else 1)
        [dup (10 - i + above), dup (6 - j + above), op 0x02] ++
          (if i = 0 then [] else [op 0x18])) ++
      [ld (mP5W + 32 * e), op 0x16] ++ (if e = 0 then [] else [op 0x18])) ++
    [c vCR, op 0x52] ++ List.replicate 10 (op 0x50))
}

/-- For the five-by-five convolution, put two adjacent diagonals in each
256-bit accumulator. Cover columns 0..3 with ten packed products, then column
4 with three more, transposing the operands. The high lane of accumulator i
belongs to diagonal i+1. No integer addition of partial products occurs. -/
def packedConvolution (accumulate : Bool) : List EvmStmt :=
  let acc (i : Nat) := mED + 32 * i
  let pair (addr : Nat) := eOr (ld addr) (eShl (ld (addr + 32)) (c 128))
  ([0, 2].flatMap fun j =>
        st vCB (pair (mEB + 32 * j)) ::
        ((List.range 5).flatMap fun i => [
          st vCA (ld (mEA + 32 * i)), .callFn fnClmul2,
          st (acc (i + j)) (if accumulate || (j = 2 && i < 3) then eXor (ld (acc (i + j))) (ld vCR) else ld vCR)])) ++
      [st vCA (ld (mEB + 128))] ++
      ([0, 2, 4].flatMap fun i => [
        st vCB (if i = 4 then ld (mEA + 128) else pair (mEA + 32 * i)), .callFn fnClmul2,
        st (acc (i + 4)) (if i = 4 && !accumulate then ld vCR else eXor (ld (acc (i + 4))) (ld vCR))])

/-- Both reductions are linear over XOR. A dot product may run this once
after accumulating all convolution diagonals in mED. -/
def packedReduction : List EvmStmt :=
  let acc (i : Nat) := mED + 32 * i
  -- Accumulator 7 is unused. Its low diagonal is entirely in the high
  -- half of accumulator 6, and diagonal 8 is just A[4] B[4].
  let diag (i : Nat) :=
    let lo := if i = 7 then c 0 else eAnd (ld (acc i)) (c m128)
    if i = 0 || i = 8 then lo else eXor lo (eShr (ld (acc (i - 1))) (c 128))
  -- Y^5 = Y^2 + 1, Y^8 = Y^3 + Y^2 + 1.
  let reduce := [[0, 5, 8], [1, 6], [2, 7, 5, 8], [3, 8, 6], [4, 7]]
  (reduce.zipIdx.flatMap fun (ds, i) => [
        st vRX (ds.foldl (fun x k => eXor x (diag k)) (c 0)),
        .callFn fnRed, st (mER + 32 * i) (ld vRY)])

private def packedExt : EvmFn :=
  { name := "_packed_ext_mul"
    body := seqList (packedConvolution false ++ packedReduction) }

private def dataStart := 68
private def rounds := dataStart + 30 * 8 + 8
private def folds := rounds + 14 * 80 + 8
private def coeffs := folds + 6 * 80 + 16
private def dataEnd := coeffs + 257 * 40
private def challenges := mOUT + 35 * 32
private def tail := challenges + 12 * 160
private def poly := mOUT + 135 * 32

#guard dataEnd - dataStart == 12152
#guard tail + 8 * 160 == poly

private def countAt (addr expected : Nat) : EvmStmt :=
  need (eEq (eShr (eCalldataLoad (c addr)) (c 192))
    (c (bytesToNatBE (natToBytesBE 8 expected).reverse)))

private def loadExt (dst : Nat) : EvmStmt :=
  seqList [st vEI (c dst), .callFn fnLdExt]

private def fnClaim : Nat := 14

/-- Native storage separates the 14 (c0,c2) pairs from the six (e0,e1)
pairs. Read them together only for the transcript. Preserve the challenges
needed by the opening and the evaluation of W. -/
private def runRounds (fold : Bool) : EvmStmt :=
  seqList [
    st vT1 (c (if fold then 1 else 0)),
    st vT0 (c 0),
    whileDo (eLt (ld vT0) (c (if fold then 6 else 8))) (seqList [
      st vLDOFF (eAdd (c (if fold then rounds else rounds + 6 * 80)) (eMul (ld vT0) (c 80))),
      loadExt mMSG, loadExt (mMSG + 160),
      if fold then seqList [
        st vLDOFF (eAdd (c folds) (eMul (ld vT0) (c 80))),
        loadExt (mMSG + 320), loadExt (mMSG + 480)] else .skip,
      .callFn fnClaim,
      mcopy (ld vT2) (c mALPHA) (c (if fold then 320 else 160)),
      advance vT2 (if fold then 320 else 160), advance vT0 1])]

#guard mBETA == mALPHA + 160

/-- The 256 low coefficients are exactly 80 full 16-word duplex blocks.
They follow a squeeze and precede five more words, so every full block
permutes immediately. The 17th lane carries both padding bytes. The high
coefficient goes through the ordinary absorb path, clearing squeeze mode
before the first tail message. -/
private def absorbFinal : EvmStmt :=
  seqList [
    st vLDOFF (c coeffs), st vEI (c poly),
    whileDo (eLt (ld vLDOFF) (c (dataEnd - 40))) (seqList [
      .callFn fnLdExt, advance vEI 160]),
    st vT3 (c poly),
    whileDo (eLt (ld vT3) (c (poly + 256 * 160))) (seqList [
      seqList ((List.range 16).map fun i =>
        st (mST + 32 * i) (eXor (ld (mST + 32 * i)) (eMload (eAdd (ld vT3) (c (32 * i)))))),
      st (mST + 512) (eXor (ld (mST + 512)) (c 0x8000000000000030)),
      .callFn fnPermute, advance vT3 512]),
    loadExt mMSG, absorb5 mMSG]

/-- Evaluate the monomial coefficients directly, low variable first.
Each pair (a,b) represents a + X b. This fuses the binary zeta transform
and interpolation since a + r ((a + b) + a) = a + r b in characteristic two.
The destination never advances past an unread pair. -/
private def evaluateLow : EvmStmt :=
  seqList [
    st vT0 (c tail), st vT2 (c (128 * 160)),
    whileDo (eLt (ld vT0) (c poly)) (seqList [
      mcopy (c mEA) (ld vT0) (c 160),
      st vT3 (c poly), st vT4 (c poly),
      whileDo (eLt (ld vT4) (eAdd (c poly) (ld vT2))) (seqList [
        mcopy (c mEB) (eAdd (ld vT3) (c 160)) (c 160),
        .callFn fnExtMul,
        seqList ((List.range 5).map fun i =>
          mstore (eAdd (ld vT4) (c (32 * i)))
            (eXor (ld (mER + 32 * i)) (eMload (eAdd (ld vT3) (c (32 * i)))))),
        advance vT3 320, advance vT4 160]),
      st vT2 (eShr (ld vT2) (c 1)), advance vT0 160])]

private def runSegment : EvmStmt :=
  seqList [
    need (eIsZero eCallvalue),
    need (eEq eCalldataSize (c (dataEnd + 8))),
    need (eEq (eCalldataLoad (c 4)) (c 32)),
    need (eEq (eCalldataLoad (c 36)) (c (dataEnd - dataStart))),
    need (eIsZero (eCalldataLoad (c dataEnd))),
    countAt (rounds - 8) 14, countAt (folds - 8) 6,
    countAt (coeffs - 16) 0, countAt (coeffs - 8) 257,
    .callFn fnInit,
    st vLDOFF (c dataStart),
    seqList ((List.range 5).map fun i => loadExt (mST + 160 * i)),
    loadExt mCLAIM, st vT2 (c challenges),
    runRounds true, absorbFinal, runRounds false, evaluateLow,
    mcopy (c mOUT) (c mST) (c 800),
    mcopy (c (mOUT + 800)) (c mCLAIM) (c 160),
    mcopy (c (mOUT + 960)) (c poly) (c 160),
    c (135 * 32), c mOUT, .halt .returnOp]

#guard fnClaim == fnRoundChain

/-- Retain the ZKU1 helper indices, replacing only the packed arithmetic
kernels and the generic caller-supplied round plan. -/
def prog : EvmProg := {
  fns := ((zku1Prog.fns.set! fnClmul2 packedClmul).set! fnExtMul packedExt).set! fnClaim
    {name := "_claim_step", body := seqList claimStep}
  main := selectorDispatch [("binPcsTerminal(bytes)", runSegment)] (revertErr "InvalidTerms()")
}

#guard match prog.compile with | .ok code => code.size ≤ maxCodeSize | .error _ => false

-- Exercise the packed arithmetic through the existing test dispatcher.
-- The terminal contract itself exposes only the fixed schedule.
private def checkProduct (a b want : List Nat) : Bool :=
  let testProg := { zku1Prog with fns := prog.fns }
  let data := sel "extMul(uint256[5],uint256[5])" ++ a.flatMap w32 ++ b.flatMap w32
  match testProg.eval (katCtx data) katState with
  | .ok e => !e.failed && outWords e.output == want
  | .error _ => false

#guard ((chunk 5 Kat.extA).zip ((chunk 5 Kat.extB).zip (chunk 5 Kat.extC))).all
  fun (a, b, want) => checkProduct a b want
#guard let full := List.replicate 5 m64; checkProduct full full (extModel full full)

open Dsig.Spine.BinPcsVerify Dsig.Piop CommRingOps in
/-- One zeta butterfly followed by multilinear interpolation is exactly
the monomial pair step used in `evaluateLow`. -/
theorem terminal_pair (a b r : E) :
    finalEvalOf 1 [a, b] [r] = add a (mul r b) := by
  have h : hcTransform [a, b] = [a, add b a] := by
    unfold hcTransform
    rw [show [a, b].length = 2 by rfl, show Nat.log2 2 = 1 by decide]
    rfl
  rw [finalEvalOf, show [a, b].take (2 ^ 1) = [a, b] by rfl, h]
  change add a (mul r (sub (add b a) a)) = _
  rw [LawfulCommRing.sub_eq_add_neg, LawfulCommRing.add_assoc,
    LawfulCommRing.add_right_neg, LawfulCommRing.add_zero]

/-- Compiler refinement for this subroutine. It does not assert the soundness
of the enclosing proof system or the correctness of the supplied initial claim. -/
theorem prog_refines (code : ByteArray) (hComp : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit prog code hComp ctx hCode s hEmpty

#assert_std_axioms prog_refines terminal_pair

end Dreggference.Evm.BinPcsTerminal
