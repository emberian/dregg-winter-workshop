-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.CompileSound
import Dsig.Emit.Duplex
import Dsig.Emit.DuplexKatData
import Dsig.BinField.BinExt
import Dsig.Spine.BinPcsVerify
import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import Dsig.Spine.BinPcsVerifyKat
import Dreggference.Evm.Zku1SemVmVerifierKatData

/-!
# `Dreggference.Evm.Zku1SemVmVerifier` — on-chain sub-verifiers of the hiding `ZKU1` opening

Emits `Zku1SemVmVerifier.bin`: Lean-authored Cancun EVM bytecode for the pieces of the real
hiding `sem_vm` verifier (`SemVmProgram::verify_zk`, `ZkSlabVerifier::finish_slab`,
`BinPcsProof` verification in `dsig-binfield`) that are self-contained and fit one contract,
byte-compatible with the Rust that writes `ZKU1` (`dsig-slab/src/zk.rs`).

## What this contract checks (each entry point is a pure `STATICCALL`-safe function)

* `keccakP12(uint256[25])`: `Keccak-p[1600, 12]` (`dsig_field::keccak::keccak_p12`,
  `Dsig.Emit.keccakP12`), the permutation of the transcript and of every Merkle hash.
* `duplexRun(uint256[])`: the word duplex Fiat–Shamir transcript (`dsig_field::Duplex`,
  `BinTranscript`, `Dsig.Emit.Duplex`): op `w < 2^64` absorbs `w`, `2^64` draws a word, `2^64 + 1`
  aligns; returns the drawn words.
* `gf64Mul(uint256,uint256)`: `GF(2^64) = GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)`
  (`GF2_64::mul`, `Dsig.BinField.GF64.rmul`). The carryless product is five residue classes of
  bit positions mod 5 multiplied with `MUL` (at most 13 terms meet at a position, so carries stay
  inside the four bits above it) and one two-step fold of the high half.
* `extMul(uint256[5],uint256[5])`: `GF(2^320) = GF(2^64)[Y] / (Y^5 + Y^2 + 1)` (`BinExt::mul`,
  `Dsig.BinField.BinExt320`).
* `binHashLeaf(uint256,uint256,bytes)`, `binHashNode(uint256,uint256,uint256,bytes)`: the
  48-byte addressed `TurboSHAKE256` leaf (`0x1A`) and node (`0x1B`) hashes of the binary system's
  Merkle trees (`dsig_binfield::merkle`, `Dsig.Spine.BinPcsVerify.hashLeafExt` / `hashNode`).
* `binPathRoot(uint256,uint256,bytes,bytes)`, `binVerifyPath(uint256,uint256,bytes,bytes,bytes)`:
  a single-leaf `bin_root_from_opening` (leaf data as wire bytes, siblings as 48-byte wire
  digests), and its comparison against a commitment root.
* `binPcsRoundChain(uint256[25],uint256[5],uint256[],bytes)`: the `BinPcs` sum-check rounds
  (`fold_challenge`, `sumcheck_challenge`) from the 25 duplex state words after `alpha` and the
  initial claim `sigma`, driven by a plan over the wire bytes in transcript order: `1` a fold round
  (absorb `(c0, c2, e0, e1)`, draw `(alpha, beta)`), `2` a tail round (absorb `(c0, c2)`, draw `r`),
  `3` an inner root, `4 + 256 n` the `n` coefficients of the final polynomial. The claim becomes
  `c0 + a (claim + c2 + a c2)` (plus `beta (e0 + a e1)` in a fold round); returns the final claim,
  the left side of the verifier's `P_low~(r_tail) W~(r') ` check. The round messages carry no
  separate consistency check (`q(0) + q(1) = claim` holds by the encoding, `BinPcsVerify.qOf_sum`):
  a changed message is caught only through that final value.

Measured on the KATs below (Foundry, `forge test --match-contract Zku1SemVmVerifierTest`): a
one-permutation entry point (`binHashNode`) costs about 48k gas, `gf64Mul` about 10k and `extMul`
about 26k per call, a height-5 `binVerifyPath` about 224k, and the round chain of a real
`2^17`-bit opening (five fold rounds, an inner root, 65 final coefficients, six tail rounds) about
2.0M.

## What it does not check

It has no `verifyReceipt`: a `ZKU1` receipt is not verified by any entry point here. The
full verifier also needs the program-specific layout and every coprocessor's hidden linear forms
(`build_zk_systems_and_layout`, `run_hidden` over entry, regions, field, keccak, intmul, links,
wiring, channels), the claim batch's mask-bank query, the ring-switching column checks, the final
`P_low~(r) W~(r')` evaluation, PoW, query sampling, every stage's fiber folding and multi-opening.
Their cost (calldata of a real `ZKU1` receipt, thousands of `Keccak-p[1600, 12]` permutations and
hundreds of thousands of `GF(2^320)` products per verification) is far above one block.

KATs: `Zku1SemVmVerifierKatData` (written by the Rust test
`dreggference-wire` `zku1_sub::tests::write_kats` from `dsig_binfield` / `dsig_field`) and
`Dsig.Emit.DuplexKatData` (written by `dsig_field::duplex`), run below through `EvmProg.eval`.
-/

namespace Dreggference.Evm.Zku1

set_option autoImplicit false

open Dreggference.Evm EvmDsl

/-! ## 1. Memory map and raw stack helpers -/

/-- Scalar variables (one 32-byte word each). -/
def vLEN : Nat := 0x1000
def vSQ : Nat := 0x1020
def vPOS : Nat := 0x1040
def vK : Nat := 0x1060
def vW : Nat := 0x1080
def vROUND : Nat := 0x10a0
def vI : Nat := 0x10c0
def vBX : Nat := 0x10e0
def vBY : Nat := 0x1100
def vCA : Nat := 0x1120
def vCB : Nat := 0x1140
def vCR : Nat := 0x1160
def vRX : Nat := 0x1180
def vRY : Nat := 0x11a0
def vHN : Nat := 0x11c0
def vHDOM : Nat := 0x11e0
def vHPOS : Nat := 0x1200
def vHI : Nat := 0x1220
def vRT0 : Nat := 0x1240
def vRT1 : Nat := 0x1260
def vRT2 : Nat := 0x1280
def vCT : Nat := 0x12a0
def vCIDX : Nat := 0x12c0
def vCPTR : Nat := 0x12e0
def vCH : Nat := 0x1300
def vCS : Nat := 0x1320
def vLDOFF : Nat := 0x1340
def vT0 : Nat := 0x1360
def vT1 : Nat := 0x1380
def vT2 : Nat := 0x13a0
def vT3 : Nat := 0x13c0
def vT4 : Nat := 0x13e0
def vP0 : Nat := 0x1400
def vL0 : Nat := 0x1420
def vP1 : Nat := 0x1440
def vL1 : Nat := 0x1460
def vP2 : Nat := 0x1480
def vL2 : Nat := 0x14a0
def vND : Nat := 0x14c0
def vNF : Nat := 0x14e0
def vNR : Nat := 0x1500
def vEI : Nat := 0x1520

/-- Carryless-product tables: `x` and `y` split by residue class, the masks. -/
def mXC : Nat := 0x1600
def mYD : Nat := 0x16a0
def mMASK5 : Nat := 0x1740
def mMASK5W : Nat := 0x17e0
def mP5W : Nat := 0x1880

/-- `GF(2^320)` operands, the nine-plus-one unreduced coefficients, the result. -/
def mEA : Nat := 0x1a00
def mEB : Nat := 0x1aa0
def mED : Nat := 0x1b40
def mER : Nat := 0x1c80

/-- Round-chain values: claim, `(c0, c2, e0, e1)`, the challenges. -/
def mCLAIM : Nat := 0x1d40
def mMSG : Nat := 0x1de0
def mALPHA : Nat := 0x2100
def mBETA : Nat := 0x21a0

/-- `Keccak-p` state, theta and pi scratch, round constants. -/
def mST : Nat := 0x2400
def mC : Nat := 0x2800
def mD : Nat := 0x28a0
def mB : Nat := 0x2a00
def mRC : Nat := 0x2e00

/-- Duplex pending words, the transcript state saved across a sponge hash. -/
def mPEND : Nat := 0x3000
def mSAVE : Nat := 0x3200

/-- Sponge input words (at most `hwCap`), the digest, the climbing node. -/
def mHW : Nat := 0x3600
def hwCap : Nat := 256
def mDIG : Nat := 0x5600
def mCUR : Nat := 0x5700

/-- Return buffer. -/
def mOUT : Nat := 0x6000

/-- Most ops a `duplexRun` call takes. -/
def maxOps : Nat := 4096

def m64 : Nat := 2 ^ 64 - 1
def m128 : Nat := 2 ^ 128 - 1

private def ld (a : Nat) : EvmStmt := eMload (pushNat a)
private def sw (a : Nat) (v : EvmStmt) : EvmStmt := mstore (pushNat a) v
private def wordAt (base : Nat) (i : EvmStmt) : EvmStmt := eAdd (pushNat base) (eShl i (pushNat 5))
private def ldI (base : Nat) (i : EvmStmt) : EvmStmt := eMload (wordAt base i)
private def swI (base : Nat) (i v : EvmStmt) : EvmStmt := mstore (wordAt base i) v
private def inc (a : Nat) : EvmStmt := sw a (eAdd (ld a) (pushNat 1))
private def xorInto (a : Nat) (v : EvmStmt) : EvmStmt := sw a (eXor (ld a) v)
private def cd (off : EvmStmt) : EvmStmt := eCalldataLoad off
private def rawOp (b : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat b))
private def lt64 (v : EvmStmt) : EvmStmt := eIsZero (eShr v (pushNat 64))
private def bad : EvmStmt := revertErr "InvalidTerms()"
private def need (c : EvmStmt) : EvmStmt := require c "InvalidTerms()"

/-- For a u64, multiplication by 1 + 2^64 forms two disjoint copies.
Shift the desired 64-bit window into the low lane. -/
private def rotlS (r : Nat) (x : EvmStmt) : EvmStmt :=
  if r == 0 then x
  -- Emit x first since its DUP indices refer to the caller's stack.
  else seqList [x, pushNat (1 + 2^64), rawOp 0x02, pushNat (64 - r), rawOp 0x1c,
    pushNat m64, rawOp 0x16]

private def xorList : List EvmStmt → EvmStmt
  | [] => pushNat 0
  | [x] => x
  | x :: xs => eXor x (xorList xs)

/-! ## 2. Function indices -/

def fnInit : Nat := 0
def fnBswap : Nat := 1
def fnPermute : Nat := 2
def fnDxCall : Nat := 3
def fnDxAbsorb : Nat := 4
def fnDxDraw : Nat := 5
def fnDxAlign : Nat := 6
def fnClmul2 : Nat := 7
def fnRed : Nat := 8
def fnExtMul : Nat := 9
def fnSponge : Nat := 10
def fnLdLe : Nat := 11
def fnClimb : Nat := 12
def fnLdExt : Nat := 13
def fnRoundChain : Nat := 14

/-! ## 3. Tables -/

/-- The last 12 round constants of `Keccak-f[1600]` (`Keccak-p[1600, 12]`). -/
def rcList : List Nat :=
  [0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- `b[dst] = rotl(t[src], rot)` (rho and pi), as `Dsig.Emit.keccakRound` lists them. -/
def piTable : List (Nat × Nat × Nat) :=
  [(0, 0, 0), (1, 6, 44), (2, 12, 43), (3, 18, 21), (4, 24, 14),
   (5, 3, 28), (6, 9, 20), (7, 10, 3), (8, 16, 45), (9, 22, 61),
   (10, 1, 1), (11, 7, 6), (12, 13, 25), (13, 19, 8), (14, 20, 18),
   (15, 4, 27), (16, 5, 36), (17, 11, 10), (18, 17, 15), (19, 23, 56),
   (20, 2, 62), (21, 8, 55), (22, 14, 39), (23, 15, 41), (24, 21, 2)]

/-- Bit positions `< width` congruent to `c` mod `m`. -/
def classMask (m width c : Nat) : Nat :=
  (List.range width).foldl (fun acc k => if k % m == c then acc ||| (1 <<< k) else acc) 0

def mask5 (c : Nat) : Nat := classMask 5 64 c
def mask5w (c : Nat) : Nat := mask5 c ||| (mask5 c <<< 128)
def p5w (e : Nat) : Nat := classMask 5 128 e ||| (classMask 5 128 e <<< 128)

/-! ## 4. Pure models of the arithmetic the bytecode computes -/

/-- The carryless product by `m` residue classes: `xor_{c,d} ((x & M_c) * (y & M_d)) & P_{c+d}`. -/
def clmulClasses (m x y : Nat) : Nat :=
  (List.range m).foldl (fun acc c => (List.range m).foldl (fun acc d =>
    acc ^^^ (((x &&& classMask m 64 c) * (y &&& classMask m 64 d)) &&& classMask m 128 ((c + d) % m)))
    acc) 0

/-- The two-step fold of a 128-bit carryless product. -/
def redModel (x : Nat) : Nat :=
  let hi := x >>> 64
  let t := hi ^^^ (hi <<< 1) ^^^ (hi <<< 3) ^^^ (hi <<< 4)
  let th := t >>> 64
  (x &&& m64) ^^^ (t &&& m64) ^^^ th ^^^ (th <<< 1) ^^^ (th <<< 3) ^^^ (th <<< 4)

/-- A single fold, without the second step for the bits of `hi` pushed past bit 63. -/
def redOneFold (x : Nat) : Nat :=
  let hi := x >>> 64
  ((x &&& m64) ^^^ hi ^^^ (hi <<< 1) ^^^ (hi <<< 3) ^^^ (hi <<< 4)) &&& m64

/-! ## 5. Internal functions -/

/-- `fn 0`: round constants and carryless-product masks. -/
private def fInit : EvmFn := {
  name := "_init"
  body := seqList (
    (rcList.zipIdx.map fun (rc, i) => sw (mRC + 32 * i) (pushNat rc)) ++
    ((List.range 5).map fun c => sw (mMASK5 + 32 * c) (pushNat (mask5 c))) ++
    ((List.range 5).map fun c => sw (mMASK5W + 32 * c) (pushNat (mask5w c))) ++
    ((List.range 5).map fun e => sw (mP5W + 32 * e) (pushNat (p5w e))))
}

/-- `fn 1`: byte-reverse the low 64 bits of `vBX` into `vBY`. -/
private def fBswap : EvmFn := {
  name := "_bswap64"
  body := seqList [
    sw vBY (eAnd (ld vBX) (pushNat m64)),
    sw vBY (eOr (eShl (eAnd (ld vBY) (pushNat 0x00ff00ff00ff00ff)) (pushNat 8))
                (eAnd (eShr (ld vBY) (pushNat 8)) (pushNat 0x00ff00ff00ff00ff))),
    sw vBY (eOr (eShl (eAnd (ld vBY) (pushNat 0x0000ffff0000ffff)) (pushNat 16))
                (eAnd (eShr (ld vBY) (pushNat 16)) (pushNat 0x0000ffff0000ffff))),
    sw vBY (eOr (eShl (eAnd (ld vBY) (pushNat 0xffffffff)) (pushNat 32)) (eShr (ld vBY) (pushNat 32)))
  ]
}

private def lane (i : Nat) : Nat := mST + 32 * i

/-- As in the JoinSplit vault's two-buffer permutation, keep the five
theta corrections on stack. For each chi row push its five rotated lanes
above the corrections and consume the row before moving to the next one.
The buffers alternate between rounds so a write never clobbers a source.
All lanes here stay canonical u64s throughout the duplex. -/
private def keccakRoundBody (src dst : Nat) : EvmStmt :=
  let a (i : Nat) := ld (src + 32 * i)
  let dup (n : Nat) := rawOp (0x7f + n)
  let pop := rawOp 0x50
  seqList (
    ((List.range 5).map fun x =>
      sw (mC + 32 * x) (xorList ((List.range 5).map fun y => a (5 * y + x)))) ++
    ((List.range 5).map fun x =>
      eXor (ld (mC + 32 * ((x + 4) % 5))) (rotlS 1 (ld (mC + 32 * ((x + 1) % 5))))) ++
    ((List.range 5).flatMap fun y =>
      ((List.range 5).map fun x =>
        let (_, i, r) := piTable.getD (5 * y + x) (0, 0, 0)
        rotlS r (seqList [a i, dup (6 + x - i % 5), rawOp 0x18])) ++
      ((List.range 5).flatMap fun x =>
        [dup (5 - (x + 2) % 5), dup (6 - (x + 1) % 5), rawOp 0x19, rawOp 0x16,
         dup (6 - x), rawOp 0x18] ++
        (if y == 0 && x == 0 then [ldI mRC (ld vROUND), rawOp 0x18] else []) ++
        [pushNat (dst + 32 * (5 * y + x)), rawOp 0x52]) ++
      List.replicate 5 pop) ++
    List.replicate 5 pop)

/-- `fn 2`: six pairs of rounds return the state to `mST`. -/
private def fPermute : EvmFn := {
  name := "_keccak_p12"
  body := seqList [
    sw vROUND (pushNat 0),
    whileDo (eLt (ld vROUND) (pushNat 12)) (seqList [
      keccakRoundBody mST mB, inc vROUND, keccakRoundBody mB mST, inc vROUND])
  ]
}

/-- `fn 3`: a duplex call with the first `vK` pending words: xor them in, the pad byte `0x30`
into word `vK`, `0x80` into the top byte of word 16, permute. -/
private def fDxCall : EvmFn := {
  name := "_duplex_call"
  body := seqList [
    sw vI (pushNat 0),
    whileDo (eLt (ld vI) (ld vK)) (seqList [
      swI mST (ld vI) (eXor (ldI mST (ld vI)) (ldI mPEND (ld vI))),
      inc vI]),
    swI mST (ld vK) (eXor (ldI mST (ld vK)) (pushNat 0x30)),
    xorInto (lane 16) (pushNat (0x80 <<< 56)),
    .callFn fnPermute
  ]
}

/-- `fn 4`: `Duplex::absorb(vW)`. -/
private def fDxAbsorb : EvmFn := {
  name := "_duplex_absorb"
  body := seqList [
    whenDo (ld vSQ) (seqList [sw vSQ (pushNat 0), sw vLEN (pushNat 0)]),
    whenDo (eEq (ld vLEN) (pushNat 16)) (seqList [sw vK (pushNat 16), .callFn fnDxCall, sw vLEN (pushNat 0)]),
    swI mPEND (ld vLEN) (ld vW),
    inc vLEN
  ]
}

/-- `fn 5`: `Duplex::draw() -> vW`. -/
private def fDxDraw : EvmFn := {
  name := "_duplex_draw"
  body := seqList [
    ifThenElse (eIsZero (ld vSQ))
      (seqList [sw vK (ld vLEN), .callFn fnDxCall, sw vLEN (pushNat 0), sw vSQ (pushNat 1),
        sw vPOS (pushNat 0)])
      (whenDo (eEq (ld vPOS) (pushNat 17))
        (seqList [sw vK (pushNat 0), .callFn fnDxCall, sw vPOS (pushNat 0)])),
    sw vW (ldI mST (ld vPOS)),
    inc vPOS
  ]
}

/-- `fn 6`: `Duplex::align()`. -/
private def fDxAlign : EvmFn := {
  name := "_duplex_align"
  body := seqList [
    whenDo (eAnd (eIsZero (ld vSQ)) (eGt (ld vLEN) (pushNat 0)))
      (seqList [sw vK (ld vLEN), .callFn fnDxCall]),
    sw vSQ (pushNat 0), sw vLEN (pushNat 0), sw vPOS (pushNat 0)
  ]
}

/-- `fn 7`: `vCR = clmul(vCA, lo) | clmul(vCA, hi) << 128` for `vCB = lo | hi << 128`
(`vCA, lo, hi < 2^64`). -/
private def fClmul2 : EvmFn := {
  name := "_clmul2"
  body := seqList (
    ((List.range 5).map fun c => sw (mXC + 32 * c) (eAnd (ld vCA) (ld (mMASK5 + 32 * c)))) ++
    ((List.range 5).map fun d => sw (mYD + 32 * d) (eAnd (ld vCB) (ld (mMASK5W + 32 * d)))) ++
    [sw vCR (xorList ((List.range 5).flatMap fun c => (List.range 5).map fun d =>
      eAnd (eMul (ld (mXC + 32 * c)) (ld (mYD + 32 * d))) (ld (mP5W + 32 * ((c + d) % 5)))))])
}

/-- `fn 8`: `vRY = reduce128(vRX)` for `vRX < 2^128`. -/
private def fRed : EvmFn := {
  name := "_reduce128"
  body := seqList [
    sw vRT0 (eShr (ld vRX) (pushNat 64)),
    sw vRT1 (xorList [ld vRT0, eShl (ld vRT0) (pushNat 1), eShl (ld vRT0) (pushNat 3), eShl (ld vRT0) (pushNat 4)]),
    sw vRT2 (eShr (ld vRT1) (pushNat 64)),
    sw vRY (xorList [eAnd (ld vRX) (pushNat m64), eAnd (ld vRT1) (pushNat m64), ld vRT2,
      eShl (ld vRT2) (pushNat 1), eShl (ld vRT2) (pushNat 3), eShl (ld vRT2) (pushNat 4)])
  ]
}

/-- `fn 9`: `mER = mEA * mEB` in `GF(2^320)`. -/
private def fExtMul : EvmFn := {
  name := "_ext_mul"
  body := seqList (
    ((List.range 10).map fun k => sw (mED + 32 * k) (pushNat 0)) ++
    ([0, 2, 4].flatMap fun j =>
      let hiB := if j + 1 < 5 then eShl (ld (mEB + 32 * (j + 1))) (pushNat 128) else pushNat 0
      sw vCB (eOr (ld (mEB + 32 * j)) hiB) ::
      ((List.range 5).flatMap fun i => [
        sw vCA (ld (mEA + 32 * i)),
        .callFn fnClmul2,
        xorInto (mED + 32 * (i + j)) (eAnd (ld vCR) (pushNat m128)),
        xorInto (mED + 32 * (i + j + 1)) (eShr (ld vCR) (pushNat 128))])) ++
    ([8, 7, 6, 5].flatMap fun k => [
      xorInto (mED + 32 * (k - 5)) (ld (mED + 32 * k)),
      xorInto (mED + 32 * (k - 3)) (ld (mED + 32 * k))]) ++
    ((List.range 5).flatMap fun i => [
      sw vRX (ld (mED + 32 * i)), .callFn fnRed, sw (mER + 32 * i) (ld vRY)]))
}

/-- `fn 10`: `TurboSHAKE256(words(mHW[0..vHN]), vHDOM, 48)` into `mDIG` (six words), keeping the
duplex state. -/
private def fSponge : EvmFn := {
  name := "_turboshake48"
  body := seqList (
    [mcopy (pushNat mSAVE) (pushNat mST) (pushNat 800)] ++
    ((List.range 25).map fun i => sw (lane i) (pushNat 0)) ++
    [sw vHPOS (pushNat 0), sw vHI (pushNat 0),
     whileDo (eLt (ld vHI) (ld vHN)) (seqList [
       swI mST (ld vHPOS) (eXor (ldI mST (ld vHPOS)) (ldI mHW (ld vHI))),
       inc vHPOS, inc vHI,
       whenDo (eEq (ld vHPOS) (pushNat 17)) (seqList [.callFn fnPermute, sw vHPOS (pushNat 0)])]),
     swI mST (ld vHPOS) (eXor (ldI mST (ld vHPOS)) (ld vHDOM)),
     xorInto (lane 16) (pushNat (0x80 <<< 56)),
     .callFn fnPermute,
     mcopy (pushNat mDIG) (pushNat mST) (pushNat 192),
     mcopy (pushNat mST) (pushNat mSAVE) (pushNat 800)])
}

/-- `fn 11`: the little-endian `u64` at calldata offset `vLDOFF` into `vBY`. -/
private def fLdLe : EvmFn := {
  name := "_ld_le64"
  body := seqList [sw vBX (eShr (cd (ld vLDOFF)) (pushNat 192)), .callFn fnBswap]
}

/-- Six little-endian words of a 48-byte wire digest at calldata `off` into `base` (`off` must not
read `vLDOFF`, which the loads overwrite). -/
def ldDigest (off : EvmStmt) (base : Nat) : EvmStmt :=
  seqList ((List.range 6).flatMap fun i =>
    [sw vLDOFF (eAdd off (pushNat (8 * i))), .callFn fnLdLe, sw (base + 32 * i) (ld vBY)])

/-- `fn 12`: climb `mCUR` from leaf `vCIDX` of tree `vCT` with the `vCH` 48-byte siblings at
calldata `vCPTR` (`bin_climb_path`). -/
private def fClimb : EvmFn := {
  name := "_climb"
  body := seqList [
    sw vCS (pushNat 0),
    whileDo (eLt (ld vCS) (ld vCH)) (seqList [
      ifThenElse (eAnd (eShr (ld vCIDX) (ld vCS)) (pushNat 1))
        (seqList [ldDigest (eAdd (ld vCPTR) (eMul (ld vCS) (pushNat 48))) mHW,
          mcopy (pushNat (mHW + 192)) (pushNat mCUR) (pushNat 192)])
        (seqList [mcopy (pushNat mHW) (pushNat mCUR) (pushNat 192),
          ldDigest (eAdd (ld vCPTR) (eMul (ld vCS) (pushNat 48))) (mHW + 192)]),
      sw (mHW + 32 * 12) (ld vCT),
      sw (mHW + 32 * 13) (eAdd (ld vCS) (pushNat 1)),
      sw (mHW + 32 * 14) (eShr (ld vCIDX) (eAdd (ld vCS) (pushNat 1))),
      sw vHN (pushNat 15), sw vHDOM (pushNat 0x1B),
      .callFn fnSponge,
      mcopy (pushNat mCUR) (pushNat mDIG) (pushNat 192),
      inc vCS])
  ]
}

/-- `fn 13`: the `GF(2^320)` element (five little-endian words) at calldata `vLDOFF` into the five
words at memory `vEI`; advances `vLDOFF` by 40. -/
private def fLdExt : EvmFn := {
  name := "_ld_ext"
  body := seqList ((List.range 5).flatMap fun i =>
    [.callFn fnLdLe, mstore (eAdd (ld vEI) (pushNat (32 * i))) (ld vBY),
     sw vLDOFF (eAdd (ld vLDOFF) (pushNat 8))])
}

private def copy5 (dst src : Nat) : EvmStmt := mcopy (pushNat dst) (pushNat src) (pushNat 160)
def absorb5 (base : Nat) : EvmStmt :=
  seqList ((List.range 5).flatMap fun i => [sw vW (ld (base + 32 * i)), .callFn fnDxAbsorb])
private def draw5 (base : Nat) : EvmStmt :=
  seqList ((List.range 5).flatMap fun i => [.callFn fnDxDraw, sw (base + 32 * i) (ld vW)])
private def xor5Into (dst src : Nat) : EvmStmt :=
  seqList ((List.range 5).map fun i => xorInto (dst + 32 * i) (ld (src + 32 * i)))
private def mulInto (dst a b : Nat) : EvmStmt :=
  seqList [copy5 mEA a, copy5 mEB b, .callFn fnExtMul, copy5 dst mER]

/-- One `BinPcs` sum-check round on the messages at `mMSG` (fold round when `vT1 = 1`): absorb
`(c0, c2)` (and `(e0, e1)`), draw `alpha` (and `beta`), and set
`claim <- c0 + alpha (claim + c2 + alpha c2) (+ beta (e0 + alpha e1))` (`fold_challenge`,
`sumcheck_challenge`). -/
def claimStep : List EvmStmt := [
  absorb5 mMSG, absorb5 (mMSG + 160),
  whenDo (ld vT1) (seqList [absorb5 (mMSG + 320), absorb5 (mMSG + 480)]),
  draw5 mALPHA,
  whenDo (ld vT1) (draw5 mBETA),
  mulInto (mMSG + 640) mALPHA (mMSG + 160),
  xor5Into mCLAIM (mMSG + 160),
  xor5Into mCLAIM (mMSG + 640),
  mulInto mCLAIM mALPHA mCLAIM,
  xor5Into mCLAIM mMSG,
  whenDo (ld vT1) (seqList [
    mulInto (mMSG + 640) mALPHA (mMSG + 480),
    xor5Into (mMSG + 640) (mMSG + 320),
    mulInto (mMSG + 640) mBETA (mMSG + 640),
    xor5Into mCLAIM (mMSG + 640)])]

private def roundStep : EvmStmt := seqList ([
  sw vEI (pushNat mMSG), .callFn fnLdExt,
  sw vEI (pushNat (mMSG + 160)), .callFn fnLdExt,
  whenDo (ld vT1) (seqList [
    sw vEI (pushNat (mMSG + 320)), .callFn fnLdExt,
    sw vEI (pushNat (mMSG + 480)), .callFn fnLdExt])] ++ claimStep)

/-- `fn 14`: run the `vNR` plan words at calldata `vP1` on the duplex state at `mST` and the claim
at `mCLAIM`, reading wire bytes from calldata `vLDOFF`: `1` a fold round, `2` a tail round, `3`
absorb a 48-byte digest (an inner root), `4 + 256 n` absorb `n` `GF(2^320)` elements (the final
polynomial). -/
private def fRoundChain : EvmFn := {
  name := "_round_chain"
  body := seqList [
    sw vT0 (pushNat 0),
    whileDo (eLt (ld vT0) (ld vNR)) (seqList [
      sw vT2 (cd (eAdd (ld vP1) (eShl (ld vT0) (pushNat 5)))),
      sw vT3 (eAnd (ld vT2) (pushNat 0xff)),
      ifThenElse (eLt (ld vT3) (pushNat 3))
        (seqList [sw vT1 (eEq (ld vT3) (pushNat 1)), roundStep])
        (ifThenElse (eEq (ld vT3) (pushNat 3))
          (seqList [sw vT4 (ld vLDOFF), ldDigest (ld vT4) mHW, sw vLDOFF (eAdd (ld vT4) (pushNat 48)),
            seqList ((List.range 6).flatMap fun i => [sw vW (ld (mHW + 32 * i)), .callFn fnDxAbsorb])])
          (seqList [
            sw vT4 (eShr (ld vT2) (pushNat 8)),
            whileDo (ld vT4) (seqList [
              sw vEI (pushNat mMSG), .callFn fnLdExt, absorb5 mMSG,
              sw vT4 (eSub (ld vT4) (pushNat 1))])])),
      inc vT0])
  ]
}

/-! ## 6. Entry points -/

/-- A `bytes` argument whose offset is head word `k`: data pointer into `pv`, length into `lv`. -/
private def bytesArg (k : Nat) (pv lv : Nat) (maxLen : Nat) : EvmStmt := seqList [
  sw vT4 (cd (pushNat (4 + 32 * k))),
  need (eLt (ld vT4) (pushNat (2 ^ 32))),
  need (eLe (eAdd (ld vT4) (pushNat 36)) eCalldataSize),
  sw lv (cd (eAdd (ld vT4) (pushNat 4))),
  need (eLe (ld lv) (pushNat maxLen)),
  sw pv (eAdd (ld vT4) (pushNat 36)),
  need (eLe (eAdd (ld pv) (ld lv)) eCalldataSize)]

/-- Return `n` words from `base`. -/
private def retWords (base n : Nat) : EvmStmt :=
  seqList [pushNat (32 * n), pushNat base, .halt .returnOp]

/-- Return the six digest words at `base` as ABI `bytes` of length 48 (the wire digest). -/
private def retDigest (base : Nat) : EvmStmt :=
  let packWord (lanes : List Nat) : EvmStmt := seqList (
    [sw vT0 (pushNat 0)] ++
    (lanes.zipIdx.flatMap fun (l, j) =>
      [sw vBX (ld (base + 32 * l)), .callFn fnBswap,
       sw vT0 (eOr (ld vT0) (eShl (ld vBY) (pushNat (192 - 64 * j))))]))
  seqList [
    sw mOUT (pushNat 0x20), sw (mOUT + 32) (pushNat 48),
    packWord [0, 1, 2, 3], sw (mOUT + 64) (ld vT0),
    packWord [4, 5], sw (mOUT + 96) (ld vT0),
    retWords mOUT 4]

/-- Hash the leaf whose wire bytes are `vL0` bytes at calldata `vP0`, at `(vCT, vCIDX)`, into
`mDIG` (`bin_hash_field_leaf`). -/
def leafHash : EvmStmt := seqList [
  need (eIsZero (eAnd (ld vL0) (pushNat 7))),
  sw vHN (eShr (ld vL0) (pushNat 3)),
  sw vT1 (pushNat 0),
  whileDo (eLt (ld vT1) (ld vHN)) (seqList [
    sw vLDOFF (eAdd (ld vP0) (eShl (ld vT1) (pushNat 3))), .callFn fnLdLe,
    swI mHW (ld vT1) (ld vBY), inc vT1]),
  swI mHW (ld vHN) (eOr (eShl (ld vCT) (pushNat 56)) (ld vCIDX)),
  inc vHN, sw vHDOM (pushNat 0x1A),
  .callFn fnSponge]

private def treeIndexArgs : EvmStmt := seqList [
  sw vCT (cd (pushNat 4)), sw vCIDX (cd (pushNat 36)),
  need (eLt (ld vCT) (pushNat 256)), need (eLt (ld vCIDX) (pushNat (2 ^ 56)))]

/-- The single-leaf opening root (`bin_root_from_opening` with one leaf) into `mCUR`. -/
private def pathRoot : EvmStmt := seqList [
  treeIndexArgs,
  bytesArg 2 vP0 vL0 (8 * (hwCap - 1)),
  bytesArg 3 vP1 vL1 (48 * 56),
  need (eIsZero (eMod (ld vL1) (pushNat 48))),
  sw vCH (eDiv (ld vL1) (pushNat 48)),
  need (eIsZero (eShr (ld vCIDX) (ld vCH))),
  .callFn fnInit,
  leafHash,
  mcopy (pushNat mCUR) (pushNat mDIG) (pushNat 192),
  sw vCPTR (ld vP1),
  .callFn fnClimb]

private def hKeccakP12 : EvmStmt := seqList [
  need (eGe eCalldataSize (pushNat (4 + 32 * 25))),
  .callFn fnInit,
  sw vT1 (pushNat 0),
  whileDo (eLt (ld vT1) (pushNat 25)) (seqList [
    sw vT0 (cd (eAdd (pushNat 4) (eShl (ld vT1) (pushNat 5)))),
    need (lt64 (ld vT0)), swI mST (ld vT1) (ld vT0), inc vT1]),
  .callFn fnPermute,
  mcopy (pushNat mOUT) (pushNat mST) (pushNat 800),
  retWords mOUT 25]

private def hDuplexRun : EvmStmt := seqList [
  need (eGe eCalldataSize (pushNat 68)),
  need (eEq (cd (pushNat 4)) (pushNat 0x20)),
  sw vT0 (cd (pushNat 36)),
  need (eLe (ld vT0) (pushNat maxOps)),
  need (eLe (eAdd (pushNat 68) (eShl (ld vT0) (pushNat 5))) eCalldataSize),
  .callFn fnInit,
  sw vND (pushNat 0), sw vT1 (pushNat 0),
  whileDo (eLt (ld vT1) (ld vT0)) (seqList [
    sw vT2 (cd (eAdd (pushNat 68) (eShl (ld vT1) (pushNat 5)))),
    ifThenElse (lt64 (ld vT2))
      (seqList [sw vW (ld vT2), .callFn fnDxAbsorb])
      (ifThenElse (eEq (ld vT2) (pushNat (2 ^ 64)))
        (seqList [.callFn fnDxDraw, swI (mOUT + 64) (ld vND) (ld vW), inc vND])
        (ifThenElse (eEq (ld vT2) (pushNat (2 ^ 64 + 1))) (.callFn fnDxAlign) bad)),
    inc vT1]),
  sw mOUT (pushNat 0x20), sw (mOUT + 32) (ld vND),
  pushNat 64, eShl (ld vND) (pushNat 5), rawOp 0x01, pushNat mOUT, .halt .returnOp]

private def hGf64Mul : EvmStmt := seqList [
  need (eGe eCalldataSize (pushNat 68)),
  sw vCA (cd (pushNat 4)), sw vCB (cd (pushNat 36)),
  need (lt64 (ld vCA)), need (lt64 (ld vCB)),
  .callFn fnInit, .callFn fnClmul2,
  sw vRX (eAnd (ld vCR) (pushNat m128)), .callFn fnRed,
  sw mOUT (ld vRY), retWords mOUT 1]

private def hExtMul : EvmStmt := seqList (
  [need (eGe eCalldataSize (pushNat (4 + 320)))] ++
  ((List.range 5).flatMap fun i => [
    sw (mEA + 32 * i) (cd (pushNat (4 + 32 * i))), need (lt64 (ld (mEA + 32 * i))),
    sw (mEB + 32 * i) (cd (pushNat (164 + 32 * i))), need (lt64 (ld (mEB + 32 * i)))]) ++
  [.callFn fnInit, .callFn fnExtMul, mcopy (pushNat mOUT) (pushNat mER) (pushNat 160), retWords mOUT 5])

private def hBinHashLeaf : EvmStmt := seqList [
  need (eGe eCalldataSize (pushNat 100)),
  treeIndexArgs,
  bytesArg 2 vP0 vL0 (8 * (hwCap - 1)),
  .callFn fnInit, leafHash, retDigest mDIG]

private def hBinHashNode : EvmStmt := seqList [
  need (eGe eCalldataSize (pushNat 132)),
  sw vCT (cd (pushNat 4)), sw vT3 (cd (pushNat 36)), sw vCIDX (cd (pushNat 68)),
  need (lt64 (ld vCT)), need (lt64 (ld vCIDX)),
  need (eAnd (eGe (ld vT3) (pushNat 1)) (eLt (ld vT3) (pushNat (2 ^ 32)))),
  bytesArg 3 vP0 vL0 96,
  need (eEq (ld vL0) (pushNat 96)),
  .callFn fnInit,
  ldDigest (ld vP0) mHW, ldDigest (eAdd (ld vP0) (pushNat 48)) (mHW + 192),
  sw (mHW + 32 * 12) (ld vCT), sw (mHW + 32 * 13) (ld vT3), sw (mHW + 32 * 14) (ld vCIDX),
  sw vHN (pushNat 15), sw vHDOM (pushNat 0x1B),
  .callFn fnSponge, retDigest mDIG]

private def hBinPathRoot : EvmStmt := seqList [
  need (eGe eCalldataSize (pushNat 132)), pathRoot, retDigest mCUR]

private def hBinVerifyPath : EvmStmt := seqList [
  need (eGe eCalldataSize (pushNat 164)),
  pathRoot,
  bytesArg 4 vP2 vL2 48,
  need (eEq (ld vL2) (pushNat 48)),
  ldDigest (ld vP2) mHW,
  sw mOUT (List.foldl (fun acc i => eAnd acc (eEq (ld (mHW + 32 * i)) (ld (mCUR + 32 * i))))
    (eEq (ld mHW) (ld mCUR)) [1, 2, 3, 4, 5]),
  retWords mOUT 1]

/-- Wire bytes a plan word reads: `160` a fold round, `80` a tail round, `48` a digest, `40 n`
`n` elements; `2^20` for a word that is not a plan op. -/
private def planBytes (w : EvmStmt) : EvmStmt :=
  -- (op = 1) * 160 + (op = 2) * 80 + (op = 3) * 48 + (op = 4) * 40 * (w >> 8) + (op > 4) * 2^20
  let op := eAnd w (pushNat 0xff)
  List.foldl eAdd (pushNat 0) [eMul (eEq op (pushNat 1)) (pushNat 160), eMul (eEq op (pushNat 2)) (pushNat 80),
    eMul (eEq op (pushNat 3)) (pushNat 48),
    eMul (eEq op (pushNat 4)) (eMul (pushNat 40) (eShr w (pushNat 8))),
    eMul (eOr (eIsZero op) (eGt op (pushNat 4))) (pushNat (2 ^ 20))]

private def hRoundChain : EvmStmt := seqList [
  need (eGe eCalldataSize (pushNat (4 + 32 * 32))),
  sw vT1 (pushNat 0),
  whileDo (eLt (ld vT1) (pushNat 30)) (seqList [
    sw vT0 (cd (eAdd (pushNat 4) (eShl (ld vT1) (pushNat 5)))),
    need (lt64 (ld vT0)), swI mST (ld vT1) (ld vT0), inc vT1]),
  -- words 25..29 (the claim) landed just past the state
  mcopy (pushNat mCLAIM) (pushNat (mST + 800)) (pushNat 160),
  -- the plan: `uint256[]` at head word 30
  sw vT4 (cd (pushNat (4 + 32 * 30))),
  need (eLt (ld vT4) (pushNat (2 ^ 32))),
  need (eLe (eAdd (ld vT4) (pushNat 36)) eCalldataSize),
  sw vNR (cd (eAdd (ld vT4) (pushNat 4))),
  need (eLe (ld vNR) (pushNat 256)),
  sw vP1 (eAdd (ld vT4) (pushNat 36)),
  need (eLe (eAdd (ld vP1) (eShl (ld vNR) (pushNat 5))) eCalldataSize),
  bytesArg 31 vP0 vL0 (2 ^ 16),
  -- the plan reads exactly the wire bytes, each count word below 2^16
  sw vT2 (pushNat 0), sw vT1 (pushNat 0),
  whileDo (eLt (ld vT1) (ld vNR)) (seqList [
    sw vT3 (cd (eAdd (ld vP1) (eShl (ld vT1) (pushNat 5)))),
    need (eLt (ld vT3) (pushNat (2 ^ 24))),
    sw vT2 (eAdd (ld vT2) (planBytes (ld vT3))),
    inc vT1]),
  need (eEq (ld vT2) (ld vL0)),
  .callFn fnInit,
  sw vLDOFF (ld vP0),
  .callFn fnRoundChain,
  mcopy (pushNat mOUT) (pushNat mCLAIM) (pushNat 160),
  retWords mOUT 5]

private def nonPayable (h : EvmStmt) : EvmStmt :=
  seqList [need (eIsZero eCallvalue), h]

/-- The structured program of `Zku1SemVmVerifier`. -/
def zku1Prog : EvmProg := {
  fns := #[fInit, fBswap, fPermute, fDxCall, fDxAbsorb, fDxDraw, fDxAlign, fClmul2, fRed,
    fExtMul, fSponge, fLdLe, fClimb, fLdExt, fRoundChain]
  main := selectorDispatch [
    ("keccakP12(uint256[25])", nonPayable hKeccakP12),
    ("duplexRun(uint256[])", nonPayable hDuplexRun),
    ("gf64Mul(uint256,uint256)", nonPayable hGf64Mul),
    ("extMul(uint256[5],uint256[5])", nonPayable hExtMul),
    ("binHashLeaf(uint256,uint256,bytes)", nonPayable hBinHashLeaf),
    ("binHashNode(uint256,uint256,uint256,bytes)", nonPayable hBinHashNode),
    ("binPathRoot(uint256,uint256,bytes,bytes)", nonPayable hBinPathRoot),
    ("binVerifyPath(uint256,uint256,bytes,bytes,bytes)", nonPayable hBinVerifyPath),
    ("binPcsRoundChain(uint256[25],uint256[5],uint256[],bytes)", nonPayable hRoundChain)
  ] bad
}

/-! ## 7. Running the bytecode's program on calldata (`EvmProg.eval`, Jaune semantics) -/

def katCtx (calldata : List UInt8) : Jaune.CallContext :=
  { (default : Jaune.CallContext) with
    caller := 0x1111111111111111111111111111111111111111
    recipient := 0x2222222222222222222222222222222222222222
    calldata := calldata
    block := { (default : Jaune.BlockContext) with
      fork := .osaka, number := 1, timestamp := 1700000000, gasLimit := 30000000, chainId := 1 } }

def katState : Jaune.Frame.State :=
  { machine := { stack := [], memory := .empty, gasLeft := 1000000000,
                 stateGas := { left := 0, baseline := 0, spilled := 0, committedSpill := 0 }, returnData := [] }
    world := { state := .empty, transientStorage := .empty }
    substate := { logs := [], refund := 0, selfDestructs := .emptyWithCapacity,
                  accessedAddresses := .emptyWithCapacity, accessedStorageKeys := .emptyWithCapacity,
                  touchedAccounts := .emptyWithCapacity }
    trail := { createdAccounts := .emptyWithCapacity } }

/-- The output of a successful call, `none` when it reverts or halts. -/
def runOut (calldata : List UInt8) : Option (List UInt8) :=
  match zku1Prog.eval (katCtx calldata) katState with
  | .ok e => if e.failed then none else some e.output
  | .error _ => none

def sel (sig : String) : List UInt8 := natToBytesBE 4 (abiSelector32 sig).toNat
def w32 (n : Nat) : List UInt8 := natToBytesBE 32 n
def outWords (bs : List UInt8) : List Nat :=
  (List.range (bs.length / 32)).map fun i => bytesToNatBE ((bs.drop (32 * i)).take 32)
def pad32 (bs : List UInt8) : List UInt8 := bs ++ List.replicate ((32 - bs.length % 32) % 32) 0

/-- ABI encoding of static words followed by dynamic arguments (`bytes`, `uint256[]` as bytes). -/
def abiEnc (statics : List Nat) (dyns : List (List UInt8 × Nat)) : List UInt8 :=
  let headN := statics.length + dyns.length
  let (offs, _) := dyns.foldl (fun (acc, off) (d, _) => (acc ++ [off], off + 32 + (pad32 d).length))
    ([], 32 * headN)
  statics.flatMap w32 ++ offs.flatMap w32 ++ dyns.flatMap fun (d, len) => w32 len ++ pad32 d

def bytesArgOf (d : List UInt8) : List UInt8 × Nat := (d, d.length)
def wordsArgOf (ws : List Nat) : List UInt8 × Nat := (ws.flatMap w32, ws.length)

/-- The `bytes` an entry point returns. -/
def outBytes (o : List UInt8) : List UInt8 := (o.drop 64).take (bytesToNatBE ((o.drop 32).take 32))

def hexVal (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
def unhex (s : String) : List UInt8 :=
  let rec go : List Char → List UInt8 → List UInt8
    | a :: b :: rest, acc => go rest ((16 * hexVal a + hexVal b).toUInt8 :: acc)
    | _, acc => acc.reverse
  go s.toList []

def flipByte (bs : List UInt8) (i : Nat) (m : UInt8) : List UInt8 :=
  bs.zipIdx.map fun (b, j) => if j = i then b ^^^ m else b

def callKeccak (ws : List Nat) : Option (List Nat) :=
  (runOut (sel "keccakP12(uint256[25])" ++ ws.flatMap w32)).map outWords
def callDuplex (ops : List Nat) : Option (List Nat) :=
  (runOut (sel "duplexRun(uint256[])" ++ w32 0x20 ++ w32 ops.length ++ ops.flatMap w32)).map
    fun o => (outWords o).drop 2
def callGf64 (a b : Nat) : Option Nat :=
  (runOut (sel "gf64Mul(uint256,uint256)" ++ w32 a ++ w32 b)).bind fun o => (outWords o).head?
def callExt (a b : List Nat) : Option (List Nat) :=
  (runOut (sel "extMul(uint256[5],uint256[5])" ++ a.flatMap w32 ++ b.flatMap w32)).map outWords
def callNode (tree lvl idx : Nat) (children : List UInt8) : Option (List UInt8) :=
  (runOut (sel "binHashNode(uint256,uint256,uint256,bytes)" ++ abiEnc [tree, lvl, idx] [bytesArgOf children])).map outBytes
def callLeaf (tree idx : Nat) (leaf : List UInt8) : Option (List UInt8) :=
  (runOut (sel "binHashLeaf(uint256,uint256,bytes)" ++ abiEnc [tree, idx] [bytesArgOf leaf])).map outBytes
def callPathRoot (tree idx : Nat) (leaf path : List UInt8) : Option (List UInt8) :=
  (runOut (sel "binPathRoot(uint256,uint256,bytes,bytes)" ++
    abiEnc [tree, idx] [bytesArgOf leaf, bytesArgOf path])).map outBytes
def callVerifyPath (tree idx : Nat) (leaf path root : List UInt8) : Option Nat :=
  (runOut (sel "binVerifyPath(uint256,uint256,bytes,bytes,bytes)" ++
    abiEnc [tree, idx] [bytesArgOf leaf, bytesArgOf path, bytesArgOf root])).bind fun o => (outWords o).head?
def callRoundChain (st claim plan : List Nat) (wire : List UInt8) : Option (List Nat) :=
  (runOut (sel "binPcsRoundChain(uint256[25],uint256[5],uint256[],bytes)" ++
    abiEnc (st ++ claim) [wordsArgOf plan, bytesArgOf wire])).map outWords

/-! ## 8. Known answers -/

open Dsig.Emit in
def ksOf (ws : List Nat) : KeccakState :=
  ws.zipIdx.foldl (fun s (w, i) => xorLaneKs s i (UInt64.ofNat w)) {}
open Dsig.Emit in
def ksWords (s : KeccakState) : List Nat := (List.range 25).map fun i => (getLaneKs s i).toNat

open Dsig.Piop CommRingOps Dsig.BinField in
def extModel (a b : List Nat) : List Nat :=
  let e (v : List Nat) := BinExt320.ofWords (v.getD 0 0) (v.getD 1 0) (v.getD 2 0) (v.getD 3 0) (v.getD 4 0)
  (mul (e a) (e b)).1.map (·.val)

def chunk (n : Nat) (xs : List Nat) : List (List Nat) :=
  (List.range (xs.length / n)).map fun i => (xs.drop (n * i)).take n

def duplexKatParse (line : String) : List Nat × List Nat :=
  (line.splitOn " ").foldr (fun tok (ops, ws) =>
    match tok.splitOn ":" with
    | ["a", w] => (w.toList.foldl (fun acc c => 16 * acc + hexVal c) 0 :: ops, ws)
    | ["d", w] => (2 ^ 64 :: ops, w.toList.foldl (fun acc c => 16 * acc + hexVal c) 0 :: ws)
    | _ => (ops, ws)) ([], [])

/-! ### The `BinPcs` sum-check rounds on real openings

`Dsig.Spine.BinPcsVerifyKatData` holds real `BinPcsProof` bytes written by
`dsig-binfield/src/pcs_verify_kat.rs`. From each honest opening the replay below takes the
transcript state after `alpha` (`BinPcsVerify.coins`: statement, lanes, `eta`, `alpha`), the
initial claim `sigma`, and lays the fold stages, inner roots, final polynomial and tail rounds out
as a plan; the bytecode's final claim must be `BinPcsVerify.claimGo` at the verifier's coins, which
`sumcheckOk` compares with `P_low~(r) W~(r')`. -/

open Dsig.Spine.BinPcsVerify Dsig.BinField in
def extWords (e : E) : List Nat := e.1.map (·.val)

open Dsig.Spine.BinPcsVerify Dsig.Spine.BinPcsVerifyKat Dsig.BinField Dsig.Piop CommRingOps in
/-- `(state, sigma, plan, wire, final claim, sumcheckOk)` of a `BinPcsVerifyKatData` case. -/
@[never_extract] def roundChainCase (name : String) : Option (List Nat × List Nat × List Nat × List UInt8 × List Nat × Bool) := do
  let c ← find name
  let r ← rowOf c.desc
  let ms ← suiteOf c.desc
  let pf ← decodeProof ms.db c.proof
  let t := bindStatement ms r c.root c.claims (Transcript.new c.proto)
  let t := pf.lanes.foldl (fun t s => t.absorbExts s) t
  let (eta, t) := t.challengeExt
  let (alpha, t) := t.challengeExt
  let sig := sigmaOf pf c.claims.length eta alpha
  let tf := totalFolds r
  let nStages := r.folds.length
  let stageStarts := (r.folds.foldl (fun (acc, i) k => (acc ++ [(i, k)], i + k)) ([], 0)).1
  let foldPart := stageStarts.zipIdx.flatMap fun ((i0, k), s) =>
    ((List.range k).map fun j =>
      let (c0, c2) := pf.sumcheck.getD (i0 + j) (zero, zero)
      let (e0, e1) := pf.terms.getD (i0 + j) (zero, zero)
      (1, extsBytes [c0, c2, e0, e1])) ++
    (if s + 1 < nStages then [(3, pf.roots.getD s [])] else [])
  let finPart := [(4 + 256 * pf.final.length, extsBytes pf.final)]
  let tailPart := (List.range r.finalVars).map fun j =>
    let (c0, c2) := pf.sumcheck.getD (tf + j) (zero, zero)
    (2, extsBytes [c0, c2])
  let parts := foldPart ++ finPart ++ tailPart
  let cn := coins ms r c.root c.claims pf (Transcript.new c.proto)
  pure (ksWords t.d.st, extWords sig, parts.map (·.1), parts.flatMap (·.2),
    extWords (claimGo pf tf 0 sig cn.rs), sumcheckOk r c.claims pf cn)

/-- The bytecode's final claim on a case, and the model's. -/
def roundChainAgrees (name : String) : Bool :=
  match roundChainCase name with
  | some (st, sig, plan, wire, fin, ok) => ok && callRoundChain st sig plan wire == some fin
  | none => false

/-! ### The known answers, run compiled

Each check runs the emitted bytecode under Jaune (`runOut`) on a known answer, and most also
compare it with the Lean model. Interpreted inside this module they took over five minutes, so
`katChecks` lists them by name and the executable `zku1-roundchain-kat` runs them compiled:
it exits nonzero, naming each check that fails, before writing the round-chain cases, so every
`scripts/emit-all` run (the verdict's `emit` step included) checks them. `zku1Prog_refines`
below is what makes a run of the bytecode a run of `zku1Prog.eval`. -/

/-- The known-answer checks of the bytecode, by name. They take `Unit` so compiled code does not
run them at module initialization. -/
def katChecks (_ : Unit) : List (String × Bool) := [
  -- The bytecode fits EIP-170.
  ("code fits EIP-170", match zku1Prog.compile with | .ok c => c.size ≤ maxCodeSize | .error _ => false),
  -- `Keccak-p[1600, 12]`: the Rust permutation's output, which is also the Lean model's.
  ("keccak: Rust output", callKeccak Kat.keccakIn == some Kat.keccakOut),
  ("keccak: Lean model", callKeccak Kat.keccakIn == some (ksWords (Dsig.Emit.keccakP12 (ksOf Kat.keccakIn)))),
  -- The duplex: every schedule `dsig_field::duplex` recorded, and a `BinTranscript` schedule with
  -- `align` (contexts, ext absorbs and draws, digests, partial blocks).
  ("duplex: recorded schedules", Dsig.Emit.DuplexKat.katLines.all fun line =>
    let (ops, want) := duplexKatParse line
    callDuplex ops == some want),
  ("duplex: transcript schedule", callDuplex Kat.transcriptOps == some Kat.transcriptDrawn),
  -- A changed absorbed word changes the draws.
  ("duplex: changed word", callDuplex (Kat.transcriptOps.set 3 (Kat.transcriptOps.getD 3 0 ^^^ 1)) != some Kat.transcriptDrawn),
  -- `GF(2^64)` and `GF(2^320)` products: the Rust products, which are also the Lean models'.
  ("gf64 products", (Kat.gf64A.zip (Kat.gf64B.zip Kat.gf64C)).all fun (a, b, c) =>
    callGf64 a b == some c && Dsig.BinField.GF64.rmul a b == c),
  ("ext products", ((chunk 5 Kat.extA).zip ((chunk 5 Kat.extB).zip (chunk 5 Kat.extC))).all fun (a, b, c) =>
    callExt a b == some c && extModel a b == c),
  -- Addressed Merkle node and one-leaf openings: the Rust digests and roots, which are also
  -- `BinPcsVerify.hashNode` / `rootFromOpening`'s.
  ("merkle node: Rust digest", callNode 3 7 21 (unhex Kat.nodeChildren) == some (unhex Kat.nodeDigest)),
  ("merkle node: Lean model", callNode 3 7 21 (unhex Kat.nodeChildren) ==
    some (Dsig.Spine.BinPcsVerify.hashNode (.turboShake 48) 3 7 21 ((unhex Kat.nodeChildren).take 48) ((unhex Kat.nodeChildren).drop 48))),
  ("merkle paths", Kat.pathKats.all fun (tree, idx, leaf, path, root) =>
    let (l, p, r) := (unhex leaf, unhex path, unhex root)
    let model := Dsig.Spine.BinPcsVerify.rootFromOpening (.turboShake 48) tree (p.length / 48)
      [(idx, Dsig.Emit.turboShake256List (l ++ Dsig.Spine.BinPcsVerify.leafAddr tree idx) 0x1A 48)]
      ((List.range (p.length / 48)).map fun i => (p.drop (48 * i)).take 48)
    callPathRoot tree idx l p == some r && model == some r && callVerifyPath tree idx l p r == some 1),
  -- Teeth: a mutated sibling, a mutated root, a mutated leaf limb, a neighbouring index and another
  -- stage are refused; an index outside the tree reverts.
  ("merkle paths: changed inputs", Kat.pathKats.all fun (tree, idx, leaf, path, root) =>
    let (l, p, r) := (unhex leaf, unhex path, unhex root)
    callVerifyPath tree idx l (flipByte p 17 1) r == some 0 &&
    callVerifyPath tree idx l p (flipByte r 0 0x80) == some 0 &&
    callVerifyPath tree idx (flipByte l 3 4) p r == some 0 &&
    callVerifyPath tree (idx ^^^ 1) l p r == some 0 &&
    callVerifyPath (tree + 1) idx l p r == some 0 &&
    callVerifyPath tree (idx + 2 ^ (p.length / 48)) l p r == none),
  -- One stage (`c13`) and four stages with inner roots (`c17`).
  ("round chain c13", roundChainAgrees "c13/honest"),
  ("round chain c17", roundChainAgrees "c17/honest"),
  -- Teeth: a flipped bit of the first round's `c0`, of a fold term, and of an inner root each move
  -- the final claim off the one the final check accepts; a plan that misreads the wire reverts.
  ("round chain c17: changed inputs", match roundChainCase "c17/honest" with
    | some (st, sig, plan, wire, fin, _) =>
      callRoundChain st sig plan (flipByte wire 0 1) != some fin &&
      callRoundChain st sig plan (flipByte wire 100 2) != some fin &&
      callRoundChain st sig plan (flipByte wire (160 * 4 + 5) 1) != some fin &&
      callRoundChain st (sig.set 0 (sig.getD 0 0 ^^^ 1)) plan wire != some fin &&
      callRoundChain st sig (plan.set 0 2) wire == none
    | none => false)]


def hexOfBytes (bs : List UInt8) : String :=
  let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  bs.foldl (fun acc b => (acc.push (digit (b.toNat / 16))).push (digit (b.toNat % 16))) ""

def jsonWords (ws : List Nat) : String :=
  "[" ++ ",".intercalate (ws.map fun w => "\"0x" ++ hexOfBytes (natToBytesBE 32 w) ++ "\"") ++ "]"

/-- `dreggference/evm/artifacts/kats/zku1_roundchain.json`, the Foundry copy of the round-chain
cases above, written by the executable `zku1-roundchain-kat`. It takes `Unit` so
compiled code does not evaluate both round-chain cases at module initialization: every executable
importing this module (`emit-dreggfi-evm`) would otherwise run them before `main`. -/
def roundChainKatJson (_ : Unit) : String :=
  let one (name : String) : String :=
    match roundChainCase name with
    | some (st, sig, plan, wire, fin, _) =>
      "{\"st\":" ++ jsonWords st ++ ",\"claim\":" ++ jsonWords sig ++ ",\"plan\":" ++ jsonWords plan ++
        ",\"wire\":\"0x" ++ hexOfBytes wire ++ "\",\"final\":" ++ jsonWords fin ++ "}"
    | none => "null"
  "{\"c13\":" ++ one "c13/honest" ++ ",\n\"c17\":" ++ one "c17/honest" ++ "}"

/-! ## 9. Theorems -/

/-- **The emitted bytecode runs the program.** For the code `EvmProg.compile` returns, Jaune's
`Frame.run` of that code and `zku1Prog.eval` exit observationally equal from every state with an
empty stack (`evmCompile_sound_jaune_exit`): the `katChecks` runs above are runs of the bytecode. -/
theorem zku1Prog_refines (code : ByteArray) (hComp : zku1Prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (zku1Prog.eval ctx s) :=
  evmCompile_sound_jaune_exit zku1Prog code hComp ctx hCode s hEmpty

/-- At most 13 bit positions below 64 share a residue mod 5, so at most 13 partial products meet
at a position of `(x & M_c) * (y & M_d)` and their count stays below `2^4`: carries never reach the
next position of the class. -/
theorem mask5_class_sizes : ∀ c, c < 5 → ((List.range 64).filter (fun k => k % 5 == c)).length ≤ 13 := by
  decide +kernel

/-- The class-split carryless product is `clmul_portable` on the Rust `GF2_64` known answers. -/
theorem clmulClasses5_kat :
    (Kat.gf64A.zip Kat.gf64B).all (fun (a, b) => clmulClasses 5 a b == Dsig.BinField.GF64.clmul a b) = true := by
  decide +kernel

/-- The two-step fold of the class-split product is `GF2_64::mul` on the Rust known answers. -/
theorem redModel_kat :
    (Kat.gf64A.zip (Kat.gf64B.zip Kat.gf64C)).all (fun (a, b, c) => redModel (clmulClasses 5 a b) == c) = true := by
  decide +kernel

/-- With four classes, 16 partial products meet at a position and the carry reaches the next
position of the class: the product of `2^64 - 1` with itself comes out wrong. -/
#tooth tooth_clmul_four_classes :
    clmulClasses 4 (2 ^ 64 - 1) (2 ^ 64 - 1) ≠ Dsig.BinField.GF64.clmul (2 ^ 64 - 1) (2 ^ 64 - 1) := by
  decide +kernel

/-- Without the second fold, the bits of `hi` pushed past bit 63 are lost. -/
#tooth tooth_reduce_one_fold :
    redOneFold (2 ^ 127) ≠ Dsig.BinField.GF64.reduce128 (2 ^ 127) := by
  decide +kernel

#assert_std_axioms zku1Prog_refines mask5_class_sizes clmulClasses5_kat redModel_kat
  tooth_clmul_four_classes tooth_reduce_one_fold

end Dreggference.Evm.Zku1
