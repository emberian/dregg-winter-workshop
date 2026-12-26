-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabKernels

/-!
# `Dreggference.Evm.KeccakSlabFront` — the constraint phases of the EVM `SolanaKeccakSlab` verifier

Straight-line port of the `dsig-solana-wire/src/slab.rs` crank steps that check the AND-row
constraint system of a `WPRG` verification key, for the `Everyday80` layout shared by the tiers
`EvmUnique80` (3), `EvmJohnson128` (4) and `EvmJohnson106` (5), proof format 3:
`validate_proof_prefix`, `STEP_OUTER` (with
`STEP_OUTER_EQ` / `STEP_OUTER_CONST`), `STEP_PUB_AND_INNER`, `STEP_INNER_EQ`, `STEP_WPRG_WEIGHTS`
with `STEP_WEIGHT_FOLD`, and `STEP_INNER_FINAL`. The cranked Rust splits these steps across
Solana transactions; the sums they accumulate are the same here in one pass.

A key may stand for `2^k` copies of its circuit: its last word is then `"RPT" ‖ k` instead of zero. Copy `c` has the
words `c 2^w ..` and the rows `c 2^r ..`, where `2^w` and `2^r` are the least powers of two that hold one copy; the rows
between copies are empty. The verifier reads one copy whatever `k` is: over the copies the row and word weights factor,
`sum_c eq(r_hi, c) eq(rho_hi, c) = prod_j (1 + r_hi_j + rho_hi_j)`. The public words are then the same words of every
copy, copy after copy, and their weights factor too.

Refused (`SlabReject(16)`): `SLBC` payloads (`SLIR` blocks) and `ShoutRead` specifications, which
this contract does not evaluate. Refused (`SlabReject(5)`): batched proofs (`log_b > 0`).

The VK payload travels in calldata (`envelope = vkLen ‖ vkPayload ‖ slabProof`) and is bound by
`keccak256(vkPayload) = vkDigest`; every CSR offset and term it supplies is range-checked while it
is read, as `WprgView::parse` checks them when the Solana program freezes a VK.
-/

namespace Dreggference.Evm.KeccakSlab

set_option autoImplicit false

open Dreggference.Evm EvmDsl

/-! ## 1. Front registers (`reg 40 .. reg 63`) and scratch slots (`fr k`) -/

def rClaim : Nat := reg 40
def rG0 : Nat := reg 41
def rG2 : Nat := reg 42
def rG3 : Nat := reg 43
def rR : Nat := reg 44
def rVa : Nat := reg 45
def rVb : Nat := reg 46
def rVc : Nat := reg 47
def rScale : Nat := reg 48
def rWordT : Nat := reg 49
def rA1 : Nat := reg 50
def rA2 : Nat := reg 51
def rA3 : Nat := reg 52
def rI : Nat := reg 53
def rS : Nat := reg 54
def rTi : Nat := reg 55
def rRows : Nat := reg 56
def rTerms : Nat := reg 57
def rConsts : Nat := reg 58   -- calldata offset of the WPRG constants
def rOffs : Nat := reg 59     -- calldata offset of the CSR offsets
def rTermsB : Nat := reg 60   -- calldata offset of the terms
def rEqRI : Nat := reg 61     -- memory address of eq(r_i, ·)
def rEqRW : Nat := reg 62     -- memory address of eq(rho_w, ·)
def rBK : Nat := reg 63       -- memory address of the (side, op) buckets

/-- Front scratch slots. -/
def fr (k : Nat) : Nat := 0x5200 + 32 * k
def fNumWords : Nat := fr 0
def fGamma2 : Nat := fr 1
def fEi : Nat := fr 2
def fAcc : Nat := fr 3
def fS0 : Nat := fr 4
def fS1 : Nat := fr 5
def fS2 : Nat := fr 6
def fRT : Nat := fr 7          -- memory address of the block's sums: per slot that has terms, 64 sums and 64 list entries
def fSeen : Nat := fr 8        -- memory address of the slots' entries: where a slot's sums are, zero before its first term
def fNT : Nat := fr 10         -- sums the block has touched
def fPrev : Nat := fr 11       -- previous CSR offset
def fW : Nat := fr 12
def fTag : Nat := fr 13
def fArg : Nat := fr 14
def fSlot : Nat := fr 15
def fLo : Nat := fr 16
def fHi : Nat := fr 17
def fSB : Nat := fr 18
def fDst : Nat := fr 19
def fSrc : Nat := fr 20
def fOk : Nat := fr 21
def fPubTarget : Nat := fr 22
def fEtaPub : Nat := fr 23
def fBetaPub : Nat := fr 25
def fMaskSum : Nat := fr 26
def fRRb : Nat := fr 27
def fWData : Nat := fr 28
def fTp : Nat := fr 29         -- total public bytes
def fNPub : Nat := fr 30
def fInnerVars : Nat := fr 31
def fFull : Nat := fr 32       -- 16 words: prefix products of prefix_eq_dot
def fHiPref : Nat := fr 48
def fT0 : Nat := fr 49
def fT1 : Nat := fr 50
def fT2 : Nat := fr 51
def fPayloadEnd : Nat := fr 52
def dpA : Nat := fr 53
def dpB : Nat := fr 54
def dpS : Nat := fr 55
def dpNC : Nat := fr 56
def dpC : Nat := fr 57
def dpK : Nat := fr 58
def dpP11 : Nat := fr 59
def dpPeq : Nat := fr 60
def dpT : Nat := fr 61
def fOutLam : Nat := fr 62     -- the outer mask's scalar

def fRep : Nat := fr 64        -- log2 of the number of copies
def fCv : Nat := fr 65         -- variables of one copy's word index
def fRowsAll : Nat := fr 66    -- rows of the whole circuit
def fN0 : Nat := fr 67         -- public words of one copy
def fEtaN : Nat := fr 68       -- eta_pub ^ fN0
def fLa : Nat := fr 69         -- low row variables in the joint table
def fLb : Nat := fr 70         -- low word variables in the joint table
def fElo : Nat := fr 71        -- memory address of eq over the low row variables
def fFlo : Nat := fr 72        -- memory address of eq over the low word variables
def fG : Nat := fr 73          -- memory address of the joint table
def fHv : Nat := fr 74         -- memory address of the block's products of the two high tables
def fNId : Nat := fr 75        -- slots that have sums
def fStamp : Nat := fr 76      -- the block's number plus one
def fGRow : Nat := fr 77       -- memory address of the row's line of the joint table
def fRowEnd : Nat := fr 78     -- first row after the block
def fKey : Nat := fr 79        -- memory address of a term's sum
def fWd : Nat := fr 80
def fLive : Nat := fr 82       -- the term's op does not map every word to zero
def fOkT : Nat := fr 83        -- the term is well formed
def fKo : Nat := fr 84         -- byte offset of the term's word block among its slot's sums
def fGo : Nat := fr 85         -- byte offset of the term's low word part in a line of the joint table
def fBm : Nat := fr 86         -- 2^fLb - 1

/-- Word arrays. -/
def mTauJ : Nat := 0x4800
def mTauI : Nat := 0x4900
def mROut : Nat := 0x4b00      -- r_outer: r_j (6), r_i (rv), r_rb
def mRho : Nat := 0x4e00       -- rho: rho_j (6), rho_w (wv), rho_b
def mTauJPub : Nat := 0x5100
def mDesc : Nat := 0x51e0      -- 16-byte parameter descriptor (bytes)

/-! ## 2. Function indices (after the kernels) -/

def fnReject : Nat := kernelCount + 0
def fnPExt : Nat := kernelCount + 1
def fnDeg3 : Nat := kernelCount + 2
def fnQuad : Nat := kernelCount + 3
def fnPrefixDot : Nat := kernelCount + 4
def fnDp : Nat := kernelCount + 5
def fnShiftBil : Nat := kernelCount + 6
def fnPrefix : Nat := kernelCount + 7
def fnOuter : Nat := kernelCount + 8
def fnConst : Nat := kernelCount + 9
def fnPubInner : Nat := kernelCount + 10
def fnWeights : Nat := kernelCount + 11
def fnFold : Nat := kernelCount + 12
def fnInnerFinal : Nat := kernelCount + 13
def frontCount : Nat := 14

/-- Revert `SlabReject(mem[fRej])` (one shared copy of the revert sequence). -/
def fRej : Nat := 0x5200 + 32 * 63
def fReject : EvmFn := {
  name := "_reject"
  body := seqList [
    mstore (pushNat 0x0e00) (pushWord (abiSelectorLeftWord "SlabReject(uint256)")),
    mstore (pushNat 0x0e04) (ld fRej),
    pushNat 36, pushNat 0x0e00, .halt .revertOp]
}

/-- `need` through the shared revert. -/
def needF (c : EvmStmt) (code : Nat) : EvmStmt :=
  unlessDo c (seqList [sw fRej (pushNat code), .callFn fnReject])

/-- `rCh := phi(proof Ext3 at the cursor)`; the cursor advances by 24. -/
def fPExt : EvmFn := {
  name := "_p_ext"
  body := seqList [pExt (ld rCUR), pushNat rCh, opMstore, advance 24]
}

/-- Read the next proof `Ext3` into `dst`. -/
def readExt (dst : Nat) : EvmStmt := seqList [.callFn fnPExt, sw dst (ld rCh)]

/-- `rClaim := deg3_next_claim(rClaim, rG0, rG2, rG3, rR)` on nodes `{0, 1, X0, X0 + 1}`. -/
def fDeg3 : EvmFn := {
  name := "_deg3_next"
  body := seqList [
    -- p01 = r (r + 1) -> fT0 ; p23 = (r + X0)(r + X0 + 1) = p01 + X0 (X0 + 1) -> fT1
    emul fT0 (ld rR) (eXor (ld rR) (pushNat 1)),
    sw fT1 (eXor (ld fT0) (pushNat pX0X0p1)),
    -- a = g0 (r + 1) + (claim + g0) r = g0 + claim r -> fT2
    emul fT2 (ld rClaim) (ld rR),
    sw fT2 (eXor (ld fT2) (ld rG0)),
    -- b = g2 (r + X0 + 1) + g3 (r + X0) = (g2 + g3) (r + X0) + g2 -> fAcc
    emul fAcc (eXor (ld rG2) (ld rG3)) (eXor (ld rR) (pushNat pX0)),
    sw fAcc (eXor (ld fAcc) (ld rG2)),
    -- a p23 + b p01
    emul fT2 (ld fT2) (ld fT1),
    emul fAcc (ld fAcc) (ld fT0),
    sw rClaim (eXor (ld fT2) (ld fAcc))]
}

/-- `rClaim := quad_next_claim(rClaim, rG0 = c0, rG2 = c2, rR) = c0 + r ((claim + c2) + r c2)`. -/
def fQuad : EvmFn := {
  name := "_quad_next"
  body := seqList [
    emul fT0 (ld rR) (ld rG2),
    emul fT0 (ld rR) (xorList [ld rClaim, ld rG2, ld fT0]),
    sw rClaim (eXor (ld rG0) (ld fT0))]
}

/-- `fT2 := prefix_eq_dot(tau = mTauI, r = mROut + 6, vars = hoRv, count = fRowsAll)`. -/
def fPrefixDot : EvmFn := {
  name := "_prefix_eq_dot"
  body :=
    let tauAt (k : EvmStmt) := ldI mTauI k
    let rAt (k : EvmStmt) := ldI (mROut + 6 * 32) k
    seqList [
      -- full[0] = 1, full[j + 1] = full[j] (1 + tau_j + r_j)
      sw fFull (pushNat 1),
      sw rI (pushNat 0),
      whileDo (eLt (ld rI) (ld hoRv)) (seqList [
        emul fT0 (ldI fFull (ld rI)) (xorList [pushNat 1, tauAt (ld rI), rAt (ld rI)]),
        swI fFull (eAdd (ld rI) (pushNat 1)) (ld fT0),
        inc rI]),
      ifThenElse (eGe (ld fRowsAll) (eShl (pushNat 1) (ld hoRv)))
        (sw fT2 (ldI fFull (ld hoRv)))
        (seqList [
          sw fT2 (pushNat 0), sw fHiPref (pushNat 1),
          sw rI (ld hoRv),
          whileDo (ld rI) (seqList [
            sw rI (eSub (ld rI) (pushNat 1)),
            -- f0 = (1 + t)(1 + r), f1 = t r
            emul fT0 (eXor (pushNat 1) (tauAt (ld rI))) (eXor (pushNat 1) (rAt (ld rI))),
            ifThenElse (eAnd (eShr (ld fRowsAll) (ld rI)) (pushNat 1))
              (seqList [
                emul fT1 (ld fHiPref) (ld fT0),
                emul fT1 (ld fT1) (ldI fFull (ld rI)),
                sw fT2 (eXor (ld fT2) (ld fT1)),
                emul fT1 (tauAt (ld rI)) (rAt (ld rI)),
                emul fHiPref (ld fHiPref) (ld fT1)])
              (emul fHiPref (ld fHiPref) (ld fT0))])])]
}

/-- Source bit of destination bit `dst` (`fDst`) under the canonical op `(fTag, fArg)`:
`fSrc`, with `fOk = 1` when it exists (`LeanShiftOp::src_bit`). -/
def srcBitCode : EvmStmt :=
  let dst := ld fDst
  let a := ld fArg
  let b := eAnd dst (pushNat 31)
  let h := eAnd dst (pushNat 32)
  let set (ok src : EvmStmt) := seqList [sw fOk ok, sw fSrc src]
  -- tags 0, 1, 2, 3 and 5 take the closed forms in `fShiftBil`
  let byTag : List (Nat × EvmStmt) := [
    (4, set (pushNat 1) (eAdd h (eAnd (eAdd b a) (pushNat 31)))),
    (6, set (eGe b a) (eSub (eAdd h b) a)),
    (7, set (eLt (eAdd b a) (pushNat 32)) (eAdd (eAdd h b) a))]
  byTag.foldr (fun (t, s) rest => ifThenElse (eEq (ld fTag) (pushNat t)) s rest) (seqList [sw fRej (pushNat errProofFormat), .callFn fnReject])

/-- `(dpNC, dpC) := dp_shift_add_6(a = words at dpA, b = words at dpB, s = dpS)`: the
carry automaton of `x + s` over the 6 index bits (`slab.rs` `dp_shift_add_6`). -/
def fDp : EvmFn := {
  name := "_dp_shift_add_6"
  body :=
    let ak := eMload (eAdd (ld dpA) (eShl (ld dpK) (pushNat 5)))
    let bk := eMload (eAdd (ld dpB) (eShl (ld dpK) (pushNat 5)))
    -- p10 = a + p11, p01 = b + p11, peq = 1 + a + b
    let p10 := eXor ak (ld dpP11)
    let p01 := eXor bk (ld dpP11)
    seqList [
      sw dpK (pushNat 0),
      whileDo (eLt (ld dpK) (pushNat 6)) (seqList [
        emul dpP11 ak bk,
        sw dpPeq (xorList [pushNat 1, ak, bk]),
        ifThenElse (eIsZero (eAnd (eShr (ld dpS) (ld dpK)) (pushNat 1)))
          (ifThenElse (eIsZero (ld dpK))
            (seqList [sw dpNC (ld dpPeq), sw dpC (pushNat 0)])
            (seqList [
              emul dpT (ld dpNC) (ld dpPeq),
              emul dpNC (ld dpC) p10,
              sw dpNC (eXor (ld dpNC) (ld dpT)),
              emul dpC (ld dpC) p01]))
          (ifThenElse (eIsZero (ld dpK))
            (seqList [sw dpNC p10, sw dpC p01])
            (seqList [
              emul dpT (ld dpC) (ld dpPeq),
              emul dpC (ld dpNC) p01,
              sw dpC (eXor (ld dpC) (ld dpT)),
              emul dpNC (ld dpNC) p10])),
        inc dpK])]
}

/-- `fSB := sum_{dst, src = op.src_bit(dst)} eq(r_j, dst) eq(rho_j, src)` for the op `(fTag, fArg)`:
closed forms for the identity, logical shifts, 64-bit rotations (`shift_bilinear_scratch`) and arithmetic shifts,
the 64-term sum otherwise. An arithmetic right shift by `a` is the logical one, and bit 63 at the `a` top positions. -/
def fShiftBil : EvmFn := {
  name := "_shift_bilinear"
  body :=
    let isId := eOr (eIsZero (ld fTag))
      (eAnd (eIsZero (ld fArg)) (eOr (eLt (ld fTag) (pushNat 4)) (eEq (ld fTag) (pushNat 5))))
    seqList [
      ifThenElse isId
        (seqList [sw rEqA (pushNat mROut), sw rEqB (pushNat mRho), sw rEqN (pushNat 6), .callFn fnEqEval,
          sw fSB (ld rEqOut)])
        (ifThenElse (eEq (ld fTag) (pushNat 1))
          (seqList [sw dpA (pushNat mROut), sw dpB (pushNat mRho), sw dpS (ld fArg), .callFn fnDp,
            sw fSB (ld dpNC)])
          (ifThenElse (eEq (ld fTag) (pushNat 2))
            (seqList [sw dpA (pushNat mRho), sw dpB (pushNat mROut), sw dpS (ld fArg), .callFn fnDp,
              sw fSB (ld dpNC)])
            (ifThenElse (eEq (ld fTag) (pushNat 5))
              (seqList [sw dpA (pushNat mRho), sw dpB (pushNat mROut), sw dpS (ld fArg), .callFn fnDp,
                sw fSB (eXor (ld dpNC) (ld dpC))])
              (ifThenElse (eEq (ld fTag) (pushNat 3))
                (seqList [sw dpA (pushNat mRho), sw dpB (pushNat mROut), sw dpS (ld fArg), .callFn fnDp,
                  sw fT0 (pushNat 0), sw fDst (eSub (pushNat 64) (ld fArg)),
                  whileDo (eLt (ld fDst) (pushNat 64)) (seqList [
                    sw fT0 (eXor (ld fT0) (ldI mEqRJ (ld fDst))), inc fDst]),
                  emul fT0 (ld fT0) (eMload (pushNat (mEqRhoJ + 63 * 32))),
                  sw fSB (eXor (ld dpNC) (ld fT0))])
              (seqList [
                sw fSB (pushNat 0), sw fDst (pushNat 0),
                whileDo (eLt (ld fDst) (pushNat 64)) (seqList [
                  srcBitCode,
                  whenDo (ld fOk) (seqList [
                    emul fT0 (ldI mEqRJ (ld fDst)) (ldI mEqRhoJ (ld fSrc)),
                    sw fSB (eXor (ld fSB) (ld fT0))]),
                  inc fDst])])))))]
}

/-- Proof byte `i` (`0 ≤ i < 32`, absolute). -/
def pByte (i : Nat) : EvmStmt := eShr (cd (pAt (pushNat i))) (pushNat 248)

/-- The envelope is of this key and this statement: `keccak256(vkPayload) = vkDigest` and `keccak256(u16_le(1) ||
keccak256(block)) = statementsRoot`, for the proof's public block of `fTp` bytes. Each is copied above every other
region, hashed, and then dead. Straight-line, and before any function runs: `KeccakSlabBinding` reads it off the bytes. -/
def bindEnvelope : EvmStmt := seqList [
  calldataCopy (pushNat mFrontBig) (ld rVK) (ld rVKLEN),
  needF (eEq (eKeccakMem (pushNat mFrontBig) (ld rVKLEN)) (ld rVKD)) errVk,
  needF (eGe (ld rPLEN) (pushNat 46)) errProofFormat,
  sw fTp (pLe 2 (pushNat 10)),
  needF (eLe (eAdd (pushNat 44) (ld fTp)) (ld rPLEN)) errProofFormat,
  calldataCopy (pushNat mFrontBig) (pAt (pushNat 44)) (ld fTp),
  mstore (pushNat mFrontBig) (eKeccakMem (pushNat mFrontBig) (ld fTp)),
  -- the 34 bytes `01 00 ‖ hash`, as two words
  mstore (pushNat (mFrontBig + 32)) (eShl (eMload (pushNat mFrontBig)) (pushNat 240)),
  mstore (pushNat mFrontBig) (eOr (pushNat (0x0100 <<< 240)) (eShr (eMload (pushNat mFrontBig)) (pushNat 16))),
  needF (eEq (eKeccakMem (pushNat mFrontBig) (pushNat 34)) (ld rSTR)) errPublicIo]

/-- Validate the envelope's VK and the proof prefix, once `bindEnvelope` bound both; fill the hand-off parameters, `rRows`,
`rTerms`, the WPRG section offsets and `fNumWords`; the proof cursor `rCUR` ends after the
public I/O. `tier`, `queriesEven` and `queriesOdd` (at an even and an odd `code_word_vars`, below
`256`) and `pow` are the contract's fixed tier. -/
def fPrefix (tier queriesEven queriesOdd pow : Nat) : EvmFn := {
  name := "_prefix"
  body := seqList [
    needF (eGe (ld rVKLEN) (pushNat (4 + 36 + 4))) errVk,
    -- `[wprg_len u32 le][WPRG][shout spec]`; an `SLBC` payload has `SLBC` at bytes 4..8
    sw fT0 (vLe 4 (pushNat 0)),
    needF (eEq (eShr (cd (vAt (pushNat 4))) (pushNat 224)) (pushNat 0x57505247)) errVk,  -- "WPRG"
    needF (eEq (vLe 4 (pushNat 8)) (pushNat 1)) errVk,
    -- the 4 bytes after the WPRG end the payload: zero (ShoutRead disabled), or `RPT ‖ k`
    needF (eEq (ld rVKLEN) (eAdd (ld fT0) (pushNat 8))) errVk,
    sw fRep (eShr (cd (vAt (eAdd (ld fT0) (pushNat 4)))) (pushNat 224)),
    whenDo (ld fRep) (seqList [
      sw fRep (eXor (ld fRep) (pushNat 0x52505400)),
      needF (eAnd (eGt (ld fRep) (pushNat 0)) (eLt (ld fRep) (pushNat 6))) errVk]),
    sw fNumWords (vLe 4 (pushNat 12)),
    sw rRows (vLe 4 (pushNat 28)),
    sw rTerms (vLe 4 (pushNat 36)),
    needF (isZ (vLe 4 (pushNat 32))) errVk,                       -- num_mul_rows = 0
    needF (eAnd (eGt (ld fNumWords) (pushNat 0)) (eLe (ld fNumWords) (pushNat (2 ^ 14)))) errVk,
    needF (eAnd (eGt (ld rRows) (pushNat 0)) (eLe (ld rRows) (pushNat (2 ^ 14)))) errVk,
    needF (eLe (vLe 4 (pushNat 16)) (ld fNumWords)) errVk,          -- input_words
    needF (eLe (eAdd (vLe 4 (pushNat 20)) (vLe 4 (pushNat 24))) (ld fNumWords)) errVk,
    needF (eLt (ld rTerms) (pushNat (2 ^ 32))) errVk,
    sw rConsts (vAt (pushNat (4 + 36))),
    sw rOffs (eAdd (ld rConsts) (eMul (ld rRows) (pushNat 24))),
    sw rTermsB (eAdd (ld rOffs) (eMul (eAdd (eMul (ld rRows) (pushNat 3)) (pushNat 1)) (pushNat 4))),
    needF (eEq (ld fT0) (eSub (eAdd (ld rTermsB) (eMul (ld rTerms) (pushNat 6))) (vAt (pushNat 4)))) errVk,
    -- word_vars = max(8, ceil log2 num_words + k)
    sw fCv (pushNat 0),
    whileDo (eLt (eShl (pushNat 1) (ld fCv)) (ld fNumWords)) (inc fCv),
    sw hoWv (eAdd (ld fCv) (ld fRep)),
    needF (eLt (ld hoWv) (pushNat 15)) errVk,
    whenDo (eLt (ld hoWv) (pushNat 8)) (sw hoWv (pushNat 8)),
    -- row_vars = ceil log2 max(rows, 16) for one copy, else ceil log2 rows + k, at least 4
    sw hoRv (pushNat 0),
    whileDo (eLt (eShl (pushNat 1) (ld hoRv)) (ld rRows)) (inc hoRv),
    sw fRowsAll (ld rRows),
    ifThenElse (ld fRep)
      (seqList [
        sw hoRv (eAdd (ld hoRv) (ld fRep)),
        needF (eAnd (eGt (ld hoRv) (pushNat 3)) (eLt (ld hoRv) (pushNat 15))) errVk,
        sw fRowsAll (eShl (pushNat 1) (ld hoRv))])
      (whenDo (eLt (ld hoRv) (pushNat 4)) (sw hoRv (pushNat 4))),
    -- proof header: "SLAB", format 3, tier, wv, rv, log_b = 0, reserved 0
    needF (eEq (eShr (cd (ld rP0)) (pushNat 224)) (pushNat 0x534c4142)) errProofFormat,
    needF (eEq (pByte 4) (pushNat 3)) errProofFormat,
    needF (eEq (pByte 5) (pushNat tier)) errTier,
    needF (eEq (pByte 6) (ld hoWv)) errProofFormat,
    needF (eEq (pByte 7) (ld hoRv)) errProofFormat,
    needF (isZ (pByte 8)) errProofFormat,
    needF (isZ (pByte 9)) errProofFormat,
    sw hoRoot0 (cd (pAt (pushNat 12))),
    -- the single public block: u16 n (<= 64), n x (u16 word < num_words, u64 value); the words of a copy are those of the
    -- copy before it, `2^fCv` further
    sw fNPub (pLe 2 (pushNat 44)),
    needF (eLe (ld fNPub) (pushNat 64)) errProofFormat,
    needF (eEq (ld fTp) (eAdd (pushNat 2) (eMul (pushNat 10) (ld fNPub)))) errProofFormat,
    sw rI (pushNat 0),
    sw fN0 (eShr (ld fNPub) (ld fRep)),
    needF (eEq (eShl (ld fN0) (ld fRep)) (ld fNPub)) errProofFormat,
    whileDo (eLt (ld rI) (ld fNPub)) (seqList [
      sw fW (pLe 2 (eAdd (pushNat 46) (eMul (pushNat 10) (ld rI)))),
      ifThenElse (eLt (ld rI) (ld fN0))
        (needF (eLt (ld fW) (ld fNumWords)) errProofFormat)
        (needF (eEq (ld fW) (eAdd (eShl (pushNat 1) (ld fCv)) (pLe 2 (eAdd (pushNat 46) (eMul (pushNat 10) (eSub (ld rI) (ld fN0))))))) errProofFormat),
      inc rI]),
    sw rCUR (eAdd (pushNat 44) (ld fTp)),
    -- BaseFoldParams::evm(wv)
    sw hoTier (pushNat tier), sw hoPow (pushNat pow),
    sw hoLir (pushNat 4), sw hoPad (pushNat 9),
    seqList (baseFoldShapes.map fun (wv, cwv, fin, trees) =>
      whenDo (eEq (ld hoWv) (pushNat wv)) (seqList [
        sw hoCwv (pushNat cwv), sw hoQueries (pushNat (if cwv % 2 = 0 then queriesEven else queriesOdd)),
        sw hoFinalVars (pushNat fin), sw hoTrees (pushNat trees)])),
    -- descriptor = [tier, wv, cwv, pad, lir, final, trees, fs0..fs5, q_lo, q_hi, pow]
    mstore (pushNat mDesc) (xorList [
      pushNat (tier <<< 248), eShl (ld hoWv) (pushNat 240), eShl (ld hoCwv) (pushNat 232),
      pushNat ((9 <<< 224) ||| (4 <<< 216)), eShl (ld hoFinalVars) (pushNat 208),
      eShl (ld hoTrees) (pushNat 200),
      -- fs0 = 1, fs1..fs5 = 2 while the tree exists
      pushNat (1 <<< 192),
      eShl (eMul (pushNat 2) (eGt (ld hoTrees) (pushNat 1))) (pushNat 184),
      eShl (eMul (pushNat 2) (eGt (ld hoTrees) (pushNat 2))) (pushNat 176),
      eShl (eMul (pushNat 2) (eGt (ld hoTrees) (pushNat 3))) (pushNat 168),
      eShl (eMul (pushNat 2) (eGt (ld hoTrees) (pushNat 4))) (pushNat 160),
      eShl (eMul (pushNat 2) (eGt (ld hoTrees) (pushNat 5))) (pushNat 152),
      eShl (ld hoQueries) (pushNat 144), pushNat (pow <<< 128)])]
}

/-- Absorb the `n` proof `Ext3`s starting at proof byte `rSrc` (already absolute) under `tag`. -/
def absorbFrom (tag n : Nat) : EvmStmt :=
  seqList [sw rTag (pushNat tag), sw rCnt (pushNat n), .callFn fnTrAbsorbExtCd]

/-- `STEP_OUTER`: transcript binding, the masked degree-3 outer zerocheck and its final evaluation.
The zerocheck runs on `eq (a b + c) + lambda g` for the committed outer mask `g`: the proof sends
`g`'s hypercube sum before the rounds (the claim starts at `lambda` times it) and `g(r)` after the
finals (the claim ends at `e (va vb + vc) + lambda g(r)`). `g(r)` and the outer point `r` go to
the commitment phases, whose opening checks `g(r)` against the committed coefficients. -/
def fOuter : EvmFn := {
  name := "_outer"
  body := seqList [
    sw rTRS (pushNat (trInitState "solana-keccak-slab")), sw rTRC (pushNat 0),
    absorbWord 0x01 rVKD,
    absorbWord 0x02 rSTR,
    sw rTag (pushNat 0x05), sw rU64 (pushNat 1), .callFn fnTrAbsorbU64,
    sw rTag (pushNat 0x03), sw rSrc (pushNat mDesc), sw rLen (pushNat 16), .callFn fnTrAbsorbMem,
    sw rTag (pushNat 0x04), sw rSrc (pAt (pushNat 12)), sw rLen (pushNat 32), .callFn fnTrAbsorbCd,
    sw rSrc (pAt (ld rCUR)), readExt rClaim, absorbFrom 0x12 1,
    .callFn fnTrChalNZ, sw fOutLam (ld rCh),
    emul rClaim (ld fOutLam) (ld rClaim),
    fillChallenges mTauJ (pushNat 6),
    fillChallenges mTauI (ld hoRv),
    sw rI (pushNat 0),
    whileDo (eLt (ld rI) (eAdd (ld hoRv) (pushNat 7))) (seqList [
      sw rSrc (pAt (ld rCUR)),
      readExt rG0, readExt rG2, readExt rG3,
      absorbFrom 0x10 3,
      .callFn fnTrChal, sw rR (ld rCh), swI mROut (ld rI) (ld rR),
      .callFn fnDeg3,
      inc rI]),
    sw rSrc (pAt (ld rCUR)),
    readExt rVa, readExt rVb, readExt rVc,
    absorbFrom 0x11 3,
    sw rSrc (pAt (ld rCUR)), readExt hoZkGOut, absorbFrom 0x13 1,
    .callFn fnTrChalNZ, sw hoGamma (ld rCh),
    mcopy (pushNat hoROut) (pushNat mROut) (eShl (eAdd (ld hoRv) (pushNat 7)) (pushNat 5)),
    sw fRRb (ldI mROut (eAdd (ld hoRv) (pushNat 6))),
    needF (eGt (ld fRRb) (pushNat 1)) errOuter,
    sw rScale (eXor (ld fRRb) (pushNat 1)),
    .callFn fnPrefixDot,
    sw rEqA (pushNat mTauJ), sw rEqB (pushNat mROut), sw rEqN (pushNat 6), .callFn fnEqEval,
    emul fT0 (ld rScale) (ld rEqOut),
    emul fT0 (ld fT0) (ld fT2),
    emul fT1 (ld rVa) (ld rVb),
    emul fT0 (ld fT0) (eXor (ld fT1) (ld rVc)),
    emul fT1 (ld fOutLam) (ld hoZkGOut),
    needF (eEq (ld rClaim) (eXor (ld fT0) (ld fT1))) errOuter,
    eqFill (pushNat mEqRJ) (pushNat mROut) (pushNat 6),
    emul fGamma2 (ld hoGamma) (ld hoGamma),
    emul fT0 (ld hoGamma) (ld rVb),
    emul fT1 (ld fGamma2) (ld rVc),
    sw rWordT (xorList [ld rVa, ld fT0, ld fT1]),
    -- the joint table takes the low `fLa` row variables and the low `fLb` word variables of one copy: at most 5 and 4, and
    -- at most 6 word variables are left above it
    sw fLa (eSub (ld hoRv) (ld fRep)),
    whenDo (eGt (ld fLa) (pushNat 5)) (sw fLa (pushNat 5)),
    sw fLb (ld fCv),
    whenDo (eGt (ld fLb) (pushNat 4)) (sw fLb (pushNat 4)),
    whenDo (eGt (ld fCv) (pushNat 10)) (sw fLb (eSub (ld fCv) (pushNat 6))),
    sw fBm (eSub (eShl (pushNat 1) (ld fLb)) (pushNat 1)),
    -- big-table layout: eq(r_i) high | low | eq(rho_w) high | low | block products | joint | buckets | slot numbers | sums
    sw rEqRI (pushNat mFrontBig),
    sw fElo (eAdd (ld rEqRI) (eShl (pushNat 32) (eSub (eSub (ld hoRv) (ld fRep)) (ld fLa)))),
    sw rEqRW (eAdd (ld fElo) (eShl (pushNat 32) (ld fLa))),
    sw fFlo (eAdd (ld rEqRW) (pushNat (64 * 32))),
    sw fHv (eAdd (ld fFlo) (eShl (pushNat 32) (ld fLb))),
    sw fG (eAdd (ld fHv) (pushNat (64 * 32))),
    sw rBK (eAdd (ld fG) (eShl (pushNat 32) (eAdd (ld fLa) (ld fLb)))),
    sw fSeen (eAdd (ld rBK) (pushNat (1536 * 32))),
    sw fRT (eAdd (ld fSeen) (pushNat (1536 * 32)))]
}

/-- `STEP_OUTER_EQ` + `STEP_OUTER_CONST`: `word_target += scale_data * sum_i eq(r_i, i) *
(mle(A_i) + gamma mle(B_i) + gamma^2 mle(C_i))` over the row constants. Copies have the same constants, and their `eq`
sums to one. `eq(r_i, i)` is the product of the tables over the high and the low row variables, taken for the rows that have
a constant. -/
def fConst : EvmFn := {
  name := "_outer_const"
  body := seqList ([
    eqFill (ld rEqRI) (wordAt (mROut + 6 * 32) (ld fLa)) (eSub (eSub (ld hoRv) (ld fRep)) (ld fLa)),
    eqFill (ld fElo) (pushNat (mROut + 6 * 32)) (ld fLa),
    sw rMleTbl (pushNat mEqRJ), .callFn fnNibbles,
    sw fS0 (pushNat 0), sw fS1 (pushNat 0), sw fS2 (pushNat 0),
    sw rI (pushNat 0),
    whileDo (eLt (ld rI) (ld rRows)) (seqList [
      -- the row's three constants are the first 24 bytes
      whenDo (eShr (cd (eAdd (ld rConsts) (eMul (ld rI) (pushNat 24)))) (pushNat 64)) (seqList ([
        emul fEi (eMload (eAdd (ld rEqRI) (eShl (eShr (ld rI) (ld fLa)) (pushNat 5))))
          (eMload (eAdd (ld fElo) (eShl (eAnd (ld rI) (eSub (eShl (pushNat 1) (ld fLa)) (pushNat 1))) (pushNat 5))))] ++
        ([fS0, fS1, fS2].zipIdx.map fun (acc, side) => seqList [
          sw fW (leOfTop 8 (cd (eAdd (ld rConsts) (eAdd (eMul (ld rI) (pushNat 24)) (pushNat (8 * side)))))),
          whenDo (ld fW) (seqList [
            sw rMleW (ld fW), .callFn fnMleU64,
            emul fT0 (ld fEi) (ld rMle),
            sw acc (eXor (ld acc) (ld fT0))])]))),
      inc rI]),
    emul fT0 (ld hoGamma) (ld fS1),
    emul fT1 (ld fGamma2) (ld fS2),
    emul fT0 (ld rScale) (xorList [ld fS0, ld fT0, ld fT1]),
    sw rWordT (eXor (ld rWordT) (ld fT0))])
}

/-- `prod_{k in [lo, hi)} (1 + v_k)` over the word array `arr` into `dst` (registers `rTi`). -/
def prodOneMinus (dst arr : Nat) (lo hi : EvmStmt) : EvmStmt := seqList [
  sw dst (pushNat 1), sw rTi lo,
  whileDo (eLt (ld rTi) hi) (seqList [
    emul dst (ld dst) (eXor (pushNat 1) (ldI arr (ld rTi))), inc rTi])]

/-- `STEP_PUB_AND_INNER` + `STEP_INNER_EQ`: public-I/O target, the masked inner sumcheck, and the
`eq(rho_j)`, `eq(rho_w)` tables. -/
def fPubInner : EvmFn := {
  name := "_pub_and_inner"
  body := seqList [
    fillChallenges mTauJPub (pushNat 6),
    .callFn fnTrChalNZ, sw fEtaPub (ld rCh),
    .callFn fnTrChalNZ,                                   -- eta_batch (one instance)
    eqFill (pushNat mEqRhoJ) (pushNat mTauJPub) (pushNat 6),
    sw rMleTbl (pushNat mEqRhoJ), .callFn fnNibbles,
    -- sum_p eta^p mle(value p), the last word first
    sw fPubTarget (pushNat 0), sw rI (ld fNPub),
    whileDo (ld rI) (seqList [
      sw rI (eSub (ld rI) (pushNat 1)),
      emul fPubTarget (ld fPubTarget) (ld fEtaPub),
      sw rMleW (pLe 8 (eAdd (pushNat 48) (eMul (pushNat 10) (ld rI)))),
      .callFn fnMleU64,
      sw fPubTarget (eXor (ld fPubTarget) (ld rMle))]),
    .callFn fnTrChalNZ, .callFn fnTrChalNZ, .callFn fnTrChalNZ,   -- beta_sv, beta_sa, beta_shi
    .callFn fnTrChalNZ, sw fBetaPub (ld rCh),
    emul fT0 (ld fBetaPub) (ld fPubTarget),
    sw rClaim (eXor (ld rWordT) (ld fT0)),
    sw rSrc (pAt (ld rCUR)), readExt fMaskSum, absorbFrom 0x32 1,
    .callFn fnTrChalNZ, sw hoZkLambda (ld rCh),
    emul fT0 (ld hoZkLambda) (ld fMaskSum),
    sw rClaim (eXor (ld rClaim) (ld fT0)),
    sw rI (pushNat 0),
    whileDo (eLt (ld rI) (eAdd (ld hoWv) (pushNat 7))) (seqList [
      sw rSrc (pAt (ld rCUR)),
      readExt rG0, readExt rG2,
      absorbFrom 0x30 2,
      .callFn fnTrChal, sw rR (ld rCh), swI mRho (ld rI) (ld rR),
      .callFn fnQuad,
      inc rI]),
    sw rSrc (pAt (ld rCUR)), readExt hoSegVal, absorbFrom 0x31 1,
    sw rSrc (pAt (ld rCUR)), readExt hoZkGEval, absorbFrom 0x33 1,
    sw hoRhoB (ldI mRho (eAdd (ld hoWv) (pushNat 6))),
    needF (eGt (ld hoRhoB) (pushNat 1)) errInner,
    sw hoInnerClaim (ld rClaim),
    mcopy (pushNat hoRhoJ) (pushNat mRho) (pushNat (6 * 32)),
    mcopy (pushNat hoRhoW) (pushNat (mRho + 6 * 32)) (eShl (ld hoWv) (pushNat 5)),
    eqFill (pushNat mEqRhoJ) (pushNat mRho) (pushNat 6),
    -- one copy's words, as the tables over their high and their low variables; the variables above every copy's are bound
    -- to zero in the first entry of the high one
    prodOneMinus rA2 (mRho + 6 * 32) (eAdd (ld fCv) (ld fRep)) (ld hoWv),
    eqFill (ld rEqRW) (wordAt (mRho + 6 * 32) (ld fLb)) (eSub (ld fCv) (ld fLb)) (ld rA2),
    eqFill (ld fFlo) (pushNat (mRho + 6 * 32)) (ld fLb),
    -- the joint table eq(rho_w low, .) eq(r_i low, .), the word's bits below the row's
    mcopy (pushNat mTauI) (pushNat (mRho + 6 * 32)) (eShl (ld fLb) (pushNat 5)),
    mcopy (wordAt mTauI (ld fLb)) (pushNat (mROut + 6 * 32)) (eShl (ld fLa) (pushNat 5)),
    eqFill (ld fG) (pushNat mTauI) (eAdd (ld fLa) (ld fLb))]
}

/-- Clear `n` words at the address held in register `base`. -/
def zeroWords (base : Nat) (n : Nat) : EvmStmt :=
  calldataCopy (ld base) eCalldataSize (pushNat (32 * n))

/-- CSR offset `lin` (absolute calldata of the VK). -/
def csrAt (lin : EvmStmt) : EvmStmt := leOfTop 4 (cd (eAdd (ld rOffs) (eShl lin (pushNat 2))))

def opLt : EvmStmt := rawOp 0x10
def opGt : EvmStmt := rawOp 0x11
def opIsZero : EvmStmt := rawOp 0x15
def opSub : EvmStmt := rawOp 0x03

/-- Per tag, 24 bits: the mask of the amount, the largest amount whose op is not the zero map, and the cap of the amount
(`bucket_amount`: left and right shifts die above 63, an arithmetic shift stops at 63, a 32-bit rotation takes the amount
mod 32, a 64-bit one mod 64, the 32-bit shifts die above 31). -/
def opParams : Nat :=
  [(0xff, 0xff, 0xff), (0xff, 63, 0xff), (0xff, 63, 0xff), (0xff, 0xff, 63), (31, 0xff, 0xff), (63, 0xff, 0xff),
   (0xff, 31, 0xff), (0xff, 31, 0xff)].zipIdx.foldl
    (fun acc ((m, l, c), t) => acc ||| ((m ||| (l <<< 8) ||| (c <<< 16)) <<< (24 * t))) 0

/-- One term, the six bytes at the top of `fSlot`: `fKo` and `fGo` the byte offsets of its word's block and low part,
`fArg` its slot `side | tag << 6 | amount` with the canonical amount, `fLive` whether its op is not the zero map, and `fOkT`
whether it is well formed: the word below `fNumWords`, and the four bytes after its low two (the word's upper two, the tag
and the amount) either zero, the identity, or from `0x100` to below `0x800`, a tag from 1 to 7. -/
def decodeCode : List EvmStmt :=
  [ld fSlot,
   dupN 1, pushNat 232, opShr, pushNat 0xff00, opAnd, dupN 2, pushNat 248, opShr, opOr,
   dupN 1, ld fLb, opShr, pushNat 5, opShl, pushNat fKo, opMstore,
   dupN 1, ld fBm, opAnd, pushNat 5, opShl, pushNat fGo, opMstore,
   ld fNumWords, swapN 1, opLt,
   -- [v, word below fNumWords]
   swapN 1, pushNat 208, opShr, pushNat 0xffffffff, opAnd,
   dupN 1, opIsZero, pushNat 0x700, pushNat 0x100, dupN 4, opSub, opLt, opOr,
   dupN 3, opAnd, pushNat fOkT, opMstore,
   -- [amount, tag, _] then [params, amount, tag, _]
   dupN 1, pushNat 8, opShr, swapN 1, pushNat 0xff, opAnd,
   pushNat opParams, dupN 3, pushNat 24, opMul, opShr,
   dupN 1, pushNat 8, opShr, pushNat 0xff, opAnd, dupN 3, opGt, opIsZero, pushNat fLive, opMstore,
   swapN 1, dupN 2, pushNat 0xff, opAnd, opAnd,
   swapN 1, pushNat 16, opShr, pushNat 0xff, opAnd,
   -- [cap, masked amount, tag, _]: the smaller of the two
   dupN 1, dupN 3, opLt, swapN 2, dupN 2, opXor, swapN 1, swapN 2, opMul, opXor,
   swapN 1, pushNat 6, opShl, opXor, ld fSrc, opXor, pushNat fArg, opMstore, popS]

/-- Memory address of entry `t` of the block's list: 64 entries after the 64 sums of each numbered slot. -/
def listAt (t : EvmStmt) : EvmStmt :=
  eAdd (eAdd (ld fRT) (pushNat 2048)) (eAdd (eShl t (pushNat 5)) (eShl (eShr t (pushNat 6)) (pushNat 11)))

/-- `STEP_WPRG_WEIGHTS`: `bucket[side, op] += sum_{terms (w, op) of row i, side} eq(r_i, i) eq(rho_w, w)`; every CSR offset
and term is range-checked (`WprgView::offsets_valid`, `terms_valid`).

A row is `i = (block, low)` and a word `w = (word block, low)`, and `eq(r_i, i) eq(rho_w, w)` is the joint table at the
two low parts times the two high tables at the two blocks. Over the rows of a block a term adds its entry of the joint
table to the sum of its slot and word block; at the block's end each sum is multiplied once, by the product of the high
tables, which is made once for a word block. A slot gets its 64 sums at its first term, after those of the slots before
it; a sum's upper 64 bits hold the number of the block that last wrote it, so nothing is cleared between blocks. A list
entry is the sum's address, the slot from bit 32 and the word block from bit 48. -/
def fWeights : EvmFn := {
  name := "_wprg_weights"
  body := seqList [
    zeroWords rBK 1536, zeroWords fSeen 1536, zeroWords fHv 64,
    needF (isZ (csrAt (pushNat 0))) errVk,
    sw fPrev (pushNat 0),
    sw rS (pushNat 0),                 -- linear form index 3 i + side
    sw fNId (pushNat 0), sw fStamp (pushNat 0),
    sw rI (pushNat 0),
    whileDo (eLt (ld rI) (ld rRows)) (seqList [
      inc fStamp,
      sw fNT (pushNat 0),
      sw fRowEnd (eAdd (ld rI) (eShl (pushNat 1) (ld fLa))),
      whenDo (eGt (ld fRowEnd) (ld rRows)) (sw fRowEnd (ld rRows)),
      whileDo (eLt (ld rI) (ld fRowEnd)) (seqList [
        sw fGRow (eAdd (ld fG)
          (eShl (eAnd (ld rI) (eSub (eShl (pushNat 1) (ld fLa)) (pushNat 1))) (eAdd (ld fLb) (pushNat 5)))),
        sw fT2 (pushNat 0),              -- side
        whileDo (eLt (ld fT2) (pushNat 3)) (seqList [
          sw fLo (ld fPrev),
          sw fHi (csrAt (eAdd (ld rS) (pushNat 1))),
          needF (eLe (ld fLo) (ld fHi)) errVk,
          needF (eLe (ld fHi) (ld rTerms)) errVk,
          sw rTi (eAdd (ld rTermsB) (eMul (ld fLo) (pushNat 6))),
          sw fDst (eAdd (ld rTermsB) (eMul (ld fHi) (pushNat 6))),
          sw fSrc (eMul (ld fT2) (pushNat 512)),
          whileDo (eLt (ld rTi) (ld fDst)) (seqList [
            sw fSlot (cd (ld rTi)),
            seqList decodeCode,
            needF (ld fOkT) errVk,
            whenDo (ld fLive) (seqList [
              -- the slot's sums, placed and cleared at its first term
              sw fT0 (eAdd (ld fSeen) (eShl (ld fArg) (pushNat 5))),
              sw fKey (eMload (ld fT0)),
              whenDo (isZ (ld fKey)) (seqList [
                sw fKey (eAdd (ld fRT) (eShl (ld fNId) (pushNat 12))),
                inc fNId, mstore (ld fT0) (ld fKey), zeroWords fKey 64]),
              -- the sum of the slot and the word's block, listed at its first term of the block
              sw fKey (eAdd (ld fKey) (ld fKo)),
              sw fWd (eMload (ld fKey)),
              whenDo (eNe (eShr (ld fWd) (pushNat 192)) (ld fStamp)) (seqList [
                sw fWd (eShl (ld fStamp) (pushNat 192)),
                mstore (listAt (ld fNT)) (xorList [ld fKey, eShl (ld fArg) (pushNat 32), eShl (ld fKo) (pushNat 43)]),
                inc fNT]),
              mstore (ld fKey) (eXor (ld fWd) (eMload (eAdd (ld fGRow) (ld fGo))))]),
            sw rTi (eAdd (ld rTi) (pushNat 6))]),
          sw fPrev (ld fHi),
          inc rS, inc fT2]),
        inc rI]),
      -- bucket[slot] += eq(r_i, block) eq(rho_w, word block) * sum
      sw fEi (eMload (eAdd (ld rEqRI) (eShl (eSub (ld fStamp) (pushNat 1)) (pushNat 5)))),
      sw rTi (pushNat 0),
      whileDo (eLt (ld rTi) (ld fNT)) (seqList [
        sw fSlot (eMload (listAt (ld rTi))),
        sw fT1 (eShl (eShr (ld fSlot) (pushNat 48)) (pushNat 5)),
        sw fWd (eMload (eAdd (ld fHv) (ld fT1))),
        whenDo (eNe (eShr (ld fWd) (pushNat 192)) (ld fStamp)) (seqList [
          emul fWd (ld fEi) (eMload (eAdd (ld rEqRW) (ld fT1))),
          sw fWd (eOr (ld fWd) (eShl (ld fStamp) (pushNat 192))),
          mstore (eAdd (ld fHv) (ld fT1)) (ld fWd)]),
        emul fT0 (eAnd (eMload (eAnd (ld fSlot) (pushNat 0xffffffff))) (pushNat m192)) (eAnd (ld fWd) (pushNat m192)),
        sw fT1 (eAdd (ld rBK) (eShl (eAnd (eShr (ld fSlot) (pushNat 32)) (pushNat 0xffff)) (pushNat 5))),
        mstore (ld fT1) (eXor (eMload (ld fT1)) (ld fT0)),
        inc rTi])]),
    needF (eEq (ld fPrev) (ld rTerms)) errVk]
}

/-- `STEP_WEIGHT_FOLD`: `w_data = scale_data * sum_op (A_op + gamma B_op + gamma^2 C_op) *
shift_bilinear(op)`, times the copies' factor `prod_j (1 + r_i[r + j] + rho_w[w + j])`. -/
def fFold : EvmFn := {
  name := "_weight_fold"
  body := seqList [
    sw fAcc (pushNat 0), sw rI (pushNat 0),
    whileDo (eLt (ld rI) (pushNat 512)) (seqList [
      sw rVa (eMload (eAdd (ld rBK) (eShl (ld rI) (pushNat 5)))),
      sw rVb (eMload (eAdd (ld rBK) (eShl (eAdd (ld rI) (pushNat 512)) (pushNat 5)))),
      sw rVc (eMload (eAdd (ld rBK) (eShl (eAdd (ld rI) (pushNat 1024)) (pushNat 5)))),
      whenDo (eOr (ld rVa) (eOr (ld rVb) (ld rVc))) (seqList [
        emul fT0 (ld hoGamma) (ld rVb),
        emul fT1 (ld fGamma2) (ld rVc),
        sw fT2 (xorList [ld rVa, ld fT0, ld fT1]),
        sw fTag (eShr (ld rI) (pushNat 6)), sw fArg (eAnd (ld rI) (pushNat 63)),
        .callFn fnShiftBil,
        emul fT0 (ld fT2) (ld fSB),
        sw fAcc (eXor (ld fAcc) (ld fT0))]),
      inc rI]),
    sw rEqA (wordAt (mROut + 6 * 32) (eSub (ld hoRv) (ld fRep))), sw rEqB (wordAt (mRho + 6 * 32) (ld fCv)), sw rEqN (ld fRep), .callFn fnEqEval,
    emul fWData (ld rScale) (ld rEqOut),
    emul fWData (ld fWData) (ld fAcc)]
}

/-- `STEP_INNER_FINAL`: the inner sumcheck's last claim against the data, public and blinding
weights and the ZK mask term. -/
def fInnerFinal : EvmFn := {
  name := "_inner_final"
  body := seqList [
    -- mv = min(rv, wv - 2)
    sw fT2 (ld hoRv),
    whenDo (eGt (ld fT2) (eSub (ld hoWv) (pushNat 2))) (sw fT2 (eSub (ld hoWv) (pushNat 2))),
    -- j_inner = eq(r_j, rho_j), i_inner = eq(r_i[..mv], rho_w[..mv])
    sw rEqA (pushNat mROut), sw rEqB (pushNat mRho), sw rEqN (pushNat 6), .callFn fnEqEval,
    sw rA1 (ld rEqOut),
    sw rEqA (pushNat (mROut + 6 * 32)), sw rEqB (pushNat (mRho + 6 * 32)), sw rEqN (ld fT2), .callFn fnEqEval,
    emul rA1 (ld rA1) (ld rEqOut),
    -- pad_i over r_i[mv..rv], pad_w over rho_w[mv..wv-2]
    prodOneMinus rA2 (mROut + 6 * 32) (ld fT2) (ld hoRv),
    emul rA1 (ld rA1) (ld rA2),
    prodOneMinus rA2 (mRho + 6 * 32) (ld fT2) (eSub (ld hoWv) (pushNat 2)),
    emul rA1 (ld rA1) (ld rA2),
    -- quad factor over (a, b) = rho_w[wv-2], rho_w[wv-1]:
    -- (1+a)(1+b) + gamma a (1+b) + gamma^2 (1+a) b
    sw fT0 (ldI (mRho + 6 * 32) (eSub (ld hoWv) (pushNat 2))),
    sw fT1 (ldI (mRho + 6 * 32) (eSub (ld hoWv) (pushNat 1))),
    emul rA2 (eXor (pushNat 1) (ld fT0)) (eXor (pushNat 1) (ld fT1)),
    emul rA3 (ld fT0) (eXor (pushNat 1) (ld fT1)),
    emul rA3 (ld hoGamma) (ld rA3),
    sw rA2 (eXor (ld rA2) (ld rA3)),
    emul rA3 (eXor (pushNat 1) (ld fT0)) (ld fT1),
    emul rA3 (ld fGamma2) (ld rA3),
    sw rA2 (eXor (ld rA2) (ld rA3)),
    emul rA1 (ld rA1) (ld rA2),
    emul rA1 (ld rA1) (ld fRRb),                          -- w_blind
    -- w_pub = beta_pub eq(tau_j_pub, rho_j) sum_p eta_pub^p eq(rho_w, w_p), over one copy's words, the last first
    sw rA3 (pushNat 0), sw fEtaN (pushNat 1), sw rI (ld fN0),
    whileDo (ld rI) (seqList [
      sw rI (eSub (ld rI) (pushNat 1)),
      emul rA3 (ld rA3) (ld fEtaPub),
      sw fW (pLe 2 (eAdd (pushNat 46) (eMul (pushNat 10) (ld rI)))),
      emul fT0 (eMload (eAdd (ld rEqRW) (eShl (eShr (ld fW) (ld fLb)) (pushNat 5))))
        (eMload (eAdd (ld fFlo) (eShl (eAnd (ld fW) (eSub (eShl (pushNat 1) (ld fLb)) (pushNat 1))) (pushNat 5)))),
      sw rA3 (eXor (ld rA3) (ld fT0)),
      whenDo (ld fRep) (emul fEtaN (ld fEtaN) (ld fEtaPub))]),
    -- and over the copies: prod_j ((1 + rho_w[w + j]) + rho_w[w + j] eta_pub^(n 2^j))
    whileDo (eLt (ld rI) (ld fRep)) (seqList [
      sw fT0 (ldI (mRho + 6 * 32) (eAdd (ld fCv) (ld rI))),
      emul fT1 (ld fT0) (eXor (ld fEtaN) (pushNat 1)),
      emul rA3 (ld rA3) (eXor (pushNat 1) (ld fT1)),
      emul fEtaN (ld fEtaN) (ld fEtaN),
      inc rI]),
    sw rEqA (pushNat mTauJPub), sw rEqB (pushNat mRho), sw rEqN (pushNat 6), .callFn fnEqEval,
    emul rA3 (ld rA3) (ld rEqOut),
    emul rA3 (ld rA3) (ld fBetaPub),
    -- w_total = (1 + rho_b)(w_data + w_pub) + rho_b w_blind
    emul rA2 (eXor (pushNat 1) (ld hoRhoB)) (eXor (ld fWData) (ld rA3)),
    emul rA3 (ld hoRhoB) (ld rA1),
    sw rA2 (eXor (ld rA2) (ld rA3)),
    -- claim = w_total seg_val + lambda g_eval
    emul rA2 (ld rA2) (ld hoSegVal),
    emul rA3 (ld hoZkLambda) (ld hoZkGEval),
    needF (eEq (ld hoInnerClaim) (eXor (ld rA2) (ld rA3))) errInner]
}

/-- The constraint-phase functions in index order. -/
def frontFns (tier queriesEven queriesOdd pow : Nat) : Array EvmFn :=
  #[fReject, fPExt, fDeg3, fQuad, fPrefixDot, fDp, fShiftBil, fPrefix tier queriesEven queriesOdd pow, fOuter, fConst, fPubInner,
    fWeights, fFold, fInnerFinal]

/-- Run every constraint phase (the envelope registers are set). -/
def frontRun : EvmStmt := seqList [
  .callFn fnInitPhi,
  .callFn fnPrefix, .callFn fnOuter, .callFn fnConst, .callFn fnPubInner,
  .callFn fnWeights, .callFn fnFold, .callFn fnInnerFinal]

end Dreggference.Evm.KeccakSlab
