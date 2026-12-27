-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Decider.Spec
import SolanaLift.Asm.Tower
import SolanaLift.Asm.TableCheck

/-!
# SSQBDEC1 sBPF verifier

Call 1 takes proof, state and signer. It checks batch 0 and stores the key,
proof address, header digest, signer, frame and next query digest.
Call 3 takes proof and state. For status 3, 4 or 5 it verifies batch
status - 2 using that digest and the pinned header. Only the last batch
clears the 56 scratch bytes and writes 2. Call 2 closes to a writable
recipient on the original signer's authorization.
-/

namespace SolanaLift.Decider

set_option autoImplicit false

open Trjitt Trjitt.Sbpf SolanaLift.Asm

/-! ## Function Table Indices -/

def fMain            : Nat := 0
def fCook            : Nat := 1
def fMul             : Nat := 2
def fProd            : Nat := 3
def fXor3            : Nat := 4
def fCopy3           : Nat := 5
def fEq3             : Nat := 6
def fTake            : Nat := 7
def fStep            : Nat := 8
def fPath            : Nat := 9
def fEq32            : Nat := 10
def fTwiddle         : Nat := 11
def fFold1           : Nat := 12
def fFold2           : Nat := 13
def fEvalFramePub    : Nat := 14
def fReplayAlgebra   : Nat := 15
def fVerifyOneQuery  : Nat := 16

/-! ## Fixed sBPF v3 Heap & Input Addresses (`heap = 0x300000000`, `input = 0x400000000`) -/

def heapBase      : Nat := 0x300000000
def hDigest       : Nat := heapBase            -- 32B running Fiat-Shamir SHA-256 digest
def hSlices       : Nat := heapBase + 64       -- 32B (2 x 16B) sol_sha256 slice descriptors
def hHeaderSha    : Nat := heapBase + 96       -- 32B SHA-256(payload[0..1432))
def hKeyId        : Nat := heapBase + 128      -- 32B derived decider_key_id
def hBatchSha     : Nat := heapBase + 160      -- 32B SHA-256(current 33-query crank slice)
def hNodeBuf      : Nat := heapBase + 192      -- 32B Merkle climb digest buffer

-- K192 elements on heap (24B each)
def hStructChals  : Nat := heapBase + 256      -- 10 * 24 = 240B: [rx0, rx1, ry0, ry1..ry5, rs0, rs1]
def hWitChals     : Nat := hStructChals + 72   -- 5 * 24 = 120B:  [ry1, ry2, ry3, ry4, ry5]
def hTau0         : Nat := heapBase + 496      -- 24B
def hTau1         : Nat := heapBase + 520      -- 24B
def hGamma        : Nat := heapBase + 544      -- 24B
def hClaim        : Nat := heapBase + 568      -- 24B running sumcheck claim
def hFinalWit     : Nat := heapBase + 592      -- 24B
def hFinalStruct  : Nat := heapBase + 616      -- 24B
def hOne          : Nat := heapBase + 640      -- 24B constant (1, 0, 0)
def hTmpA         : Nat := heapBase + 664      -- 24B scratch
def hTmpB         : Nat := heapBase + 688      -- 24B scratch
def hTmpC         : Nat := heapBase + 712      -- 24B scratch
def hTmpD         : Nat := heapBase + 736      -- 24B scratch
def hFold1Out     : Nat := heapBase + 760      -- 24B output of fFold1
def hFold2U0      : Nat := heapBase + 784      -- 24B intermediate u0 of fFold2
def hFold2U1      : Nat := heapBase + 808      -- 24B intermediate u1 of fFold2
def hFold2Out     : Nat := heapBase + 832      -- 24B output of fFold2
def hWitPrev      : Nat := heapBase + 856      -- 24B previous witness stage fold
def hStructPrev   : Nat := heapBase + 880      -- 24B previous structure stage fold
def hTwOut        : Nat := heapBase + 904      -- 24B twiddle output (w, 0, 0)

-- 32-element K192 scratch array for direct evaluation of x̃_pub(ry1..ry5) (32 * 24 = 768B)
def hPubTable     : Nat := heapBase + 1024     -- [1024 .. 1792)

-- 10-level x 16-word (128B/level) Wiedemann normalized twiddle table (1,280B)
def hTwiddles     : Nat := heapBase + 2048     -- [2048 .. 3328)

def inputBase     : Nat := 0x400000000
def acct0Base     : Nat := inputBase + 8
def acct0Data     : Nat := inputBase + 96
def payloadStart  : Nat := acct0Data + proofHeaderSkip  -- 0x4000000A0

/-! ## Instruction Helpers -/

def i16 (n : Nat) : Int16 := Int16.ofNat n
def ld8 (d s : Reg) (o : Int16) : Insn := .ldx .b1 d s o
def st8_zero_check : UInt64 := 0xdead00000000

/-- Fault immediately if `c` does NOT hold. -/
def require (c : Cond) : Code :=
  .unless c (.ops [const r0 st8_zero_check, ld64 r0 r0 0])

def callSha256 : Code := .ops [.callSyscall sysSha256]
def callMemcpy : Code := .ops [.callSyscall sysMemcpy]
def callMemset : Code := .ops [.callSyscall sysMemset]

def callAddr3 (fn a1 a2 a3 : Nat) : Code :=
  .seq (.ops [const r1 (.ofNat a1), const r2 (.ofNat a2), const r3 (.ofNat a3)]) (.call fn)

def callAddr2 (fn a1 a2 : Nat) : Code :=
  .seq (.ops [const r1 (.ofNat a1), const r2 (.ofNat a2)]) (.call fn)

/-! ## Core Field, Digest & Merkle Helper Functions -/

/-- `fXor3`: `*r3 = *r1 ^ *r2` for 24-byte `K192` elements (`add` / `sub` in char 2). -/
def xor3F : Code := .ops <|
  (List.range 3).flatMap fun i =>
    let o := i16 (8 * i)
    [ld64 r0 r1 o, ld64 r4 r2 o, xor r0 r4, st64 r3 o r0]

/-- `fCopy3`: `*r1 = *r2` for 24-byte `K192` elements. -/
def copy3F : Code := .ops <|
  (List.range 3).flatMap fun i =>
    let o := i16 (8 * i)
    [ld64 r0 r2 o, st64 r1 o r0]

/-- `fEq3`: fault unless the 24-byte `K192` elements at `r1` and `r2` are word-for-word equal. -/
def eq3F : Code := .all <|
  (List.range 3).map fun i =>
    let o := i16 (8 * i)
    .seq (.ops [ld64 r0 r1 o, ld64 r4 r2 o]) (require ⟨.eq, r0, .reg r4⟩)

/-- `fEq32`: fault unless the 32-byte digests at `r1` and `r2` are word-for-word equal. -/
def eq32F : Code := .all <|
  (List.range 4).map fun i =>
    let o := i16 (8 * i)
    .seq (.ops [ld64 r0 r1 o, ld64 r4 r2 o]) (require ⟨.eq, r0, .reg r4⟩)

/-- `fTake`: `hDigest := SHA-256(hDigest || mem[r1 .. r1 + r2))`. -/
def takeF : Code :=
  .seq (.ops [
    const r4 (.ofNat hSlices), const r3 (.ofNat hDigest),
    st64 r4 0 r3, movi r5 32, st64 r4 8 r5,
    st64 r4 16 r1, st64 r4 24 r2,
    mov r1 r4, movi r2 2]) callSha256

/-- `fStep`: `hDigest := SHA-256(hDigest)`. -/
def stepF : Code :=
  .seq (.ops [
    const r1 (.ofNat hSlices), const r3 (.ofNat hDigest),
    st64 r1 0 r3, movi r5 32, st64 r1 8 r5, movi r2 1]) callSha256

/-- `fPath`: climbs `r3` binary SHA-256 Merkle levels from `mem[r4..r4+32)` at index `r1`
using `r3` 32-byte siblings starting at `r2`, writing the computed root back to `mem[r4..r4+32)`. -/
def pathF : Code :=
  .seq (.ops [
    mov r6 r1, mov r7 r2, mov r8 r3, mov r9 r4,
    const r1 (.ofNat hSlices), movi r0 32, st64 r1 8 r0, st64 r1 24 r0]) <|
  .unless ⟨.eq, r8, .imm 0⟩ <| .loop
    (.seq (.ops [const r1 (.ofNat hSlices), mov r4 r9, mov r5 r7, mov r0 r6, andi r0 1]) <|
     .seq (.unless ⟨.eq, r0, .imm 0⟩ (.ops [mov r4 r7, mov r5 r9])) <|
     .seq (.ops [st64 r1 0 r4, st64 r1 16 r5, movi r2 2, mov r3 r9]) <|
     .seq callSha256 (.ops [rsh r6 1, addi r7 32, addi r8 (-1)]))
    ⟨.ne, r8, .imm 0⟩

/-! ## Wiedemann Subspace Twiddle & Novel-Basis BaseFold Functions (`fTwiddle`, `fFold1`, `fFold2`) -/

/-- `fTwiddle`: given `r1 = level s` (`0..9`) and `r2 = pairIdx j`, computes
`hTwOut = (evenTwiddleWord s j, 0, 0)` using the preloaded table at `hTwiddles + 128 * s`. -/
def twiddleF : Code :=
  let stepBit (b : Nat) : Code :=
    .seq (.ops [mov r0 r2, andi r0 1]) <|
    .seq (.unless ⟨.eq, r0, .imm 0⟩ (.ops [ld64 r4 r1 (i16 (8 * b)), xor r3 r4]))
      (.ops [rsh r2 1])
  .seq (.ops [
    lsh r1 7, const r0 (.ofNat hTwiddles), add r1 r0,
    movi r3 0]) <|
  .seq (.all ((List.range 13).map stepBit))
    (.ops [const r1 (.ofNat hTwOut), st64 r1 0 r3, movi r0 0, st64 r1 8 r0, st64 r1 16 r0])

/-- `fFold1`: given `r1 = level s`, `r2 = pairIdx j`, `r3 = alphaPtr`, `r4 = fiberPtr` (`lo` at `0`, `hi` at `24`),
computes `hFold1Out = lo + (evenDomainPoint s j + alpha) * (lo + hi)`. -/
def fold1F : Code :=
  .all [
    .ops [mov r6 r3, mov r7 r4],
    .call fTwiddle,
    -- hTmpA = hTwOut ^ *alphaPtr
    .seq (.ops [const r1 (.ofNat hTwOut), mov r2 r6, const r3 (.ofNat hTmpA)]) (.call fXor3),
    -- hTmpB = lo ^ hi
    .seq (.ops [mov r1 r7, mov r2 r7, addi r2 24, const r3 (.ofNat hTmpB)]) (.call fXor3),
    -- hTmpC = hTmpA * hTmpB
    callAddr3 fProd hTmpA hTmpB hTmpC,
    -- hFold1Out = lo ^ hTmpC
    .seq (.ops [mov r1 r7, const r2 (.ofNat hTmpC), const r3 (.ofNat hFold1Out)]) (.call fXor3)]

/-- `fFold2`: given `r1 = stage t` (`0..4`), `r2 = quadIdx q`, `r3 = chalsPairPtr` (`a0` at `0`, `a1` at `24`),
`r4 = fiber96Ptr` (`e0..e3`), computes `hFold2Out = fold2Var t q a0 a1 e0 e1 e2 e3`. -/
def fold2F : Code :=
  .all [
    .ops [mov r6 r1, mov r7 r2, mov r8 r3, mov r9 r4],
    -- u0 = fold1(2*t, 2*q, a0, e0, e1) -> hFold2U0
    .seq (.ops [mov r1 r6, lsh r1 1, mov r2 r7, lsh r2 1, mov r3 r8, mov r4 r9]) (.call fFold1),
    callAddr2 fCopy3 hFold2U0 hFold1Out,
    -- u1 = fold1(2*t, 2*q + 1, a0, e2, e3) -> hFold2U1
    .seq (.ops [mov r1 r6, lsh r1 1, mov r2 r7, lsh r2 1, addi r2 1, mov r3 r8, mov r4 r9, addi r4 48]) (.call fFold1),
    callAddr2 fCopy3 hFold2U1 hFold1Out,
    -- out = fold1(2*t + 1, q, a1, hFold2U0, hFold2U1) -> hFold2Out
    .seq (.ops [mov r1 r6, lsh r1 1, addi r1 1, mov r2 r7, mov r3 r8, addi r3 24, const r4 (.ofNat hFold2U0)]) (.call fFold1),
    callAddr2 fCopy3 hFold2Out hFold1Out]

/-! ## Direct `RootPublicFrame` Multilinear Evaluation (`fEvalFramePub`) -/

/-- `fEvalFramePub`: loads all 32 `u64` words of `RootPublicFrame` (`payloadStart[0..256)`) as
`(w_i, 0, 0)` into `hPubTable[0..32]` and folds across `[ry1, ry2, ry3, ry4, ry5]` (`hWitChals`),
leaving $\tilde{x}_{\mathrm{pub}}(r'_y)$ at `hPubTable` (`24` bytes). -/
def evalFramePubF : Code :=
  let loadWords : Code :=
    .seq (.ops [const r6 (.ofNat payloadStart), const r7 (.ofNat hPubTable), movi r8 32, movi r4 0]) <|
    .loop (.ops [
      ld64 r0 r6 0, st64 r7 0 r0, st64 r7 8 r4, st64 r7 16 r4,
      addi r6 8, addi r7 24, addi r8 (-1)])
      ⟨.ne, r8, .imm 0⟩
  let foldLayer (pairsCount : Nat) (chalOff : Nat) : Code :=
    .seq (.ops [
      const r6 (.ofNat hPubTable),
      const r7 (.ofNat hPubTable),
      movi r8 (Int32.ofNat pairsCount),
      const r9 (.ofNat (hWitChals + chalOff))]) <|
    .loop (.all [
      -- hTmpA = pair.lo ^ pair.hi
      .seq (.ops [mov r1 r6, mov r2 r6, addi r2 24, const r3 (.ofNat hTmpA)]) (.call fXor3),
      -- hTmpB = ry * hTmpA
      .seq (.ops [mov r1 r9, const r2 (.ofNat hTmpA), const r3 (.ofNat hTmpB)]) (.call fProd),
      -- *dst = pair.lo ^ hTmpB
      .seq (.ops [mov r1 r6, const r2 (.ofNat hTmpB), mov r3 r7]) (.call fXor3),
      .ops [addi r6 48, addi r7 24, addi r8 (-1)]])
      ⟨.ne, r8, .imm 0⟩
  .all [
    loadWords,
    foldLayer 16 0,
    foldLayer 8 24,
    foldLayer 4 48,
    foldLayer 2 72,
    foldLayer 1 96]

/-! ## Full Fiat–Shamir Transcript & Algebraic Verification (`fReplayAlgebra`) -/

/-- Initialize `hOne = (1, 0, 0)` and populate all 10 levels of `hTwiddles` explicitly. -/
def initHeapTablesCode : Code :=
  let writeLevel (s : Nat) (row : List UInt64) : List Insn :=
    const r1 (.ofNat (hTwiddles + 128 * s)) ::
      ((List.range 13).flatMap fun b =>
        let w := row.getD b 0
        [movi r0 (Int32.ofNat w.toNat), st64 r1 (i16 (8 * b)) r0])
  .ops (
    [const r1 (.ofNat hOne), movi r0 1, st64 r1 0 r0, movi r0 0, st64 r1 8 r0, st64 r1 16 r0] ++
    (twWordsTable.zipIdx.flatMap fun (row, s) => writeLevel s row))

/-- One characteristic-2 degree-3 sumcheck update on `hClaim` using `(c0, c2, c3)` at `msgAddr`
and challenge at `rAddr`:
`hClaim := c0 + r * ((hClaim + c2 + c3) + r * (c2 + r * c3))`. -/
def deg3StepCode (msgAddr rAddr : Nat) : Code :=
  .all [
    -- hTmpA = r * c3
    callAddr3 fProd rAddr (msgAddr + 48) hTmpA,
    -- hTmpA = c2 + r * c3
    callAddr3 fXor3 (msgAddr + 24) hTmpA hTmpA,
    -- hTmpB = r * (c2 + r * c3)
    callAddr3 fProd rAddr hTmpA hTmpB,
    -- hTmpC = c2 + c3
    callAddr3 fXor3 (msgAddr + 24) (msgAddr + 48) hTmpC,
    -- hTmpC = hClaim + c2 + c3
    callAddr3 fXor3 hClaim hTmpC hTmpC,
    -- hTmpC = (hClaim + c2 + c3) + r * (c2 + r * c3)
    callAddr3 fXor3 hTmpC hTmpB hTmpC,
    -- hTmpB = r * hTmpC
    callAddr3 fProd rAddr hTmpC hTmpB,
    -- hClaim = c0 + hTmpB
    callAddr3 fXor3 msgAddr hTmpB hClaim]

/-- One characteristic-2 degree-2 sumcheck update on `hClaim` using `(c0, c2)` at `msgAddr`
and challenge at `rAddr`:
`hClaim := c0 + r * ((hClaim + c2) + r * c2)`. -/
def deg2StepCode (msgAddr rAddr : Nat) : Code :=
  .all [
    callAddr3 fXor3 hClaim (msgAddr + 24) hTmpA,
    callAddr3 fProd rAddr (msgAddr + 24) hTmpB,
    callAddr3 fXor3 hTmpA hTmpB hTmpA,
    callAddr3 fProd rAddr hTmpA hTmpB,
    callAddr3 fXor3 msgAddr hTmpB hClaim]

/-- Compute `dst = a * b + (1 + a) * (1 + b)` in `K192` (`eq1K192`). -/
def eq1Code (aAddr bAddr dstAddr : Nat) : Code :=
  .all [
    callAddr3 fProd aAddr bAddr hTmpA,
    callAddr3 fXor3 hOne aAddr hTmpB,
    callAddr3 fXor3 hOne bAddr hTmpC,
    callAddr3 fProd hTmpB hTmpC hTmpD,
    callAddr3 fXor3 hTmpA hTmpD dstAddr]

/-- `fReplayAlgebra`: validates `MOSDESC1`, derives `hKeyId = decider_key_id`, runs the full
lockstep Fiat–Shamir transcript, checks Phase 1 outer gate sumcheck (`eq(τ, r_x)`) and Phase 2
inner sumcheck (`Eq. (1)` on `RootPublicFrame`), populates `hStructChals[0..10]`, `hFinalWit`,
and `hFinalStruct`, and leaves `hDigest = d_q0`! -/
def replayAlgebraF : Code :=
  let rx0Addr := hStructChals
  let rx1Addr := hStructChals + 24
  let ry0Addr := hStructChals + 48
  let ry1Addr := hStructChals + 72
  let ry2Addr := hStructChals + 96
  let ry3Addr := hStructChals + 120
  let ry4Addr := hStructChals + 144
  let ry5Addr := hStructChals + 168
  let rs0Addr := hStructChals + 192
  let rs1Addr := hStructChals + 216

  -- 1. Validate canonical 80-byte MOSDESC1 header at payloadStart + 256
  let checkMosvkDesc : Code := .all <|
    expectedMosvkDescWords.zipIdx.map fun (w, i) =>
      .seq (.ops [
        const r1 (.ofNat (payloadStart + offMosvkDesc)),
        ld64 r0 r1 (i16 (8 * i)),
        const r2 w])
        (require ⟨.eq, r0, .reg r2⟩)

  -- 2. Derive hKeyId = SHA-256(deciderKeyDomainBytes || payload[256..368))
  let deriveKeyId : Code := .all [
    .ops (const r1 (.ofNat hDigest) ::
      (deciderKeyDomainWords.zipIdx.flatMap fun (w, i) => [const r0 w, st64 r1 (i16 (8 * i)) r0])),
    callAddr2 fTake (payloadStart + offMosvkDesc) (mosvkDescBytesLen + 32),
    .seq (.ops [const r1 (.ofNat hKeyId), const r2 (.ofNat hDigest), movi r3 32]) callMemcpy]

  -- 3. dInit = SHA-256(hKeyId || payload[0..400)), draw tau0, tau1
  let initAndTau : Code := .all [
    callAddr2 fTake payloadStart 400,
    .call fStep, callAddr2 fCopy3 hTau0 hDigest,
    .call fStep, callAddr2 fCopy3 hTau1 hDigest,
    .ops [const r1 (.ofNat hClaim), movi r0 0, st64 r1 0 r0, st64 r1 8 r0, st64 r1 16 r0]]

  -- 4. Phase 1 outer degree-3 sumcheck (2 rounds) + structRoot1 + eq(tau, r_x) gate check
  let outerPhase : Code := .all [
    callAddr2 fTake (payloadStart + 400) 72,
    callAddr2 fCopy3 rx0Addr hDigest,
    deg3StepCode (payloadStart + 400) rx0Addr,

    callAddr2 fTake (payloadStart + 472) 72,
    callAddr2 fCopy3 rx1Addr hDigest,
    deg3StepCode (payloadStart + 472) rx1Addr,

    callAddr2 fTake (payloadStart + offStructRoot1) 32,

    -- eqVal = eq1(tau0, rx0) * eq1(tau1, rx1) -> hFold2U0
    eq1Code hTau0 rx0Addr hFold1Out,
    eq1Code hTau1 rx1Addr hFold2U1,
    callAddr3 fProd hFold1Out hFold2U1 hFold2U0,

    -- gateVal = vA * vB + vC + vK -> hTmpA
    callAddr3 fProd (payloadStart + 576) (payloadStart + 600) hTmpA,
    callAddr3 fXor3 hTmpA (payloadStart + 624) hTmpA,
    callAddr3 fXor3 hTmpA (payloadStart + 648) hTmpA,
    -- lhs = eqVal * gateVal -> hTmpB; require hTmpB == hClaim
    callAddr3 fProd hFold2U0 hTmpA hTmpB,
    callAddr2 fEq3 hTmpB hClaim,

    -- Absorb gateClaims (96B), draw gamma, set hClaim = vA + gamma*(vB + gamma*(vC + gamma*vK))
    callAddr2 fTake (payloadStart + offGateClaims) 96,
    callAddr2 fCopy3 hGamma hDigest,
    callAddr3 fProd hGamma (payloadStart + 648) hTmpA,
    callAddr3 fXor3 (payloadStart + 624) hTmpA hTmpA,
    callAddr3 fProd hGamma hTmpA hTmpB,
    callAddr3 fXor3 (payloadStart + 600) hTmpB hTmpA,
    callAddr3 fProd hGamma hTmpA hTmpB,
    callAddr3 fXor3 (payloadStart + 576) hTmpB hClaim]

  -- 5. Phase 2 inner degree-2 sumcheck (6 rounds) interleaved in lockstep with BaseFold roots
  let innerPhase : Code := .all [
    callAddr2 fTake (payloadStart + offInnerR0) 48,
    callAddr2 fCopy3 ry0Addr hDigest,
    deg2StepCode (payloadStart + offInnerR0) ry0Addr,

    callAddr2 fTake (payloadStart + offInnerR1) 48,
    callAddr2 fCopy3 ry1Addr hDigest,
    deg2StepCode (payloadStart + offInnerR1) ry1Addr,
    callAddr2 fTake (payloadStart + offWitRoot1) 64,

    callAddr2 fTake (payloadStart + offInnerR2) 48,
    callAddr2 fCopy3 ry2Addr hDigest,
    deg2StepCode (payloadStart + offInnerR2) ry2Addr,
    callAddr2 fTake (payloadStart + offWitRoot2) 32,

    callAddr2 fTake (payloadStart + offInnerR3) 48,
    callAddr2 fCopy3 ry3Addr hDigest,
    deg2StepCode (payloadStart + offInnerR3) ry3Addr,
    callAddr2 fTake (payloadStart + offWitRoot3) 64,

    callAddr2 fTake (payloadStart + offInnerR4) 48,
    callAddr2 fCopy3 ry4Addr hDigest,
    deg2StepCode (payloadStart + offInnerR4) ry4Addr,
    callAddr2 fTake (payloadStart + offWitRoot4) 32,

    callAddr2 fTake (payloadStart + offInnerR5) 48,
    callAddr2 fCopy3 ry5Addr hDigest,
    deg2StepCode (payloadStart + offInnerR5) ry5Addr,
    callAddr2 fTake (payloadStart + offStructRoot4) 32]

  -- 6. Direct RootPublicFrame evaluation + Eq. (1) + inner check + suffix fold to hFinalStruct
  let fWitAddr := payloadStart + 1184
  let fMAAddr  := payloadStart + 1208
  let fMBAddr  := payloadStart + 1232
  let fMCAddr  := payloadStart + 1256
  let fMDAddr  := payloadStart + 1280
  let finalPhase : Code := .all [
    callAddr2 fCopy3 hFinalWit fWitAddr,
    .call fEvalFramePub, -- xPubEval now at hPubTable
    -- Eq. (1): zEval = (1 + ry0) * finalWit + ry0 * xPubEval -> hFold2U0
    callAddr3 fXor3 hOne ry0Addr hTmpA,
    callAddr3 fProd hTmpA hFinalWit hTmpB,
    callAddr3 fProd ry0Addr hPubTable hTmpC,
    callAddr3 fXor3 hTmpB hTmpC hFold2U0,
    -- mComb = mA + gamma * (mB + gamma * mC) -> hFold2U1
    callAddr3 fProd hGamma fMCAddr hTmpA,
    callAddr3 fXor3 fMBAddr hTmpA hTmpA,
    callAddr3 fProd hGamma hTmpA hTmpB,
    callAddr3 fXor3 fMAAddr hTmpB hFold2U1,
    -- gamma^3 * mD -> hTmpD
    callAddr3 fProd hGamma hGamma hTmpA,
    callAddr3 fProd hTmpA hGamma hTmpB,
    callAddr3 fProd hTmpB fMDAddr hTmpD,
    -- innerLhs = mComb * zEval + gamma^3 * mD -> hTmpC; require hTmpC == hClaim
    callAddr3 fProd hFold2U1 hFold2U0 hTmpC,
    callAddr3 fXor3 hTmpC hTmpD hTmpC,
    callAddr2 fEq3 hTmpC hClaim,
    -- Absorb finals (120B), squeeze rs0 and rs1
    callAddr2 fTake fWitAddr 120,
    callAddr2 fCopy3 rs0Addr hDigest,
    .call fStep,
    callAddr2 fCopy3 rs1Addr hDigest,
    -- finalStruct = mleEvalPoly [mA, mB, mC, mD] [rs0, rs1] -> hFinalStruct
    callAddr3 fXor3 fMAAddr fMBAddr hTmpA,
    callAddr3 fProd rs0Addr hTmpA hTmpB,
    callAddr3 fXor3 fMAAddr hTmpB hFold2U0,
    callAddr3 fXor3 fMCAddr fMDAddr hTmpA,
    callAddr3 fProd rs0Addr hTmpA hTmpB,
    callAddr3 fXor3 fMCAddr hTmpB hFold2U1,
    callAddr3 fXor3 hFold2U0 hFold2U1 hTmpA,
    callAddr3 fProd rs1Addr hTmpA hTmpB,
    callAddr3 fXor3 hFold2U0 hTmpB hFinalStruct]

  .all [initHeapTablesCode, checkMosvkDesc, deriveKeyId, initAndTau, outerPhase, innerPhase, finalPhase]

/-! ## Single-Query Multi-Stage BaseFold Cascade Verifier (`fVerifyOneQuery`) -/

/-- Code for one Witness stage `s` (`relOff`, `height`, `rootOff`):
`r6 = qBasePtr`, `r7 = current pairIdx`, `r8 = prevBit` (when `s > 0`).
Updates `hWitPrev := folded`, `r8 := r7 & 1`, `r7 := r7 >> 1`. -/
def witStageCode (s relOff height rootOff : Nat) : Code :=
  let checkLink : Code :=
    if s == 0 then .ops []
    else
      -- selected = (r8 == 0 ? qBase + relOff : qBase + relOff + 24); require *selected == hWitPrev
      .seq (.ops [mov r1 r6, addi r1 (Int32.ofNat relOff)]) <|
      .seq (.unless ⟨.eq, r8, .imm 0⟩ (.ops [addi r1 24]))
        (.seq (.ops [const r2 (.ofNat hWitPrev)]) (.call fEq3))
  .all [
    checkLink,
    -- Leaf hash: hNodeBuf = SHA-256(qBase + relOff, 48)
    .seq (.ops [
      mov r0 r6, addi r0 (Int32.ofNat relOff),
      const r1 (.ofNat hSlices), st64 r1 0 r0, movi r2 48, st64 r1 8 r2,
      movi r2 1, const r3 (.ofNat hNodeBuf)]) callSha256,
    -- Climb `height` levels from `r7` using siblings at `qBase + relOff + 48`
    .seq (.ops [
      mov r1 r7, mov r2 r6, addi r2 (Int32.ofNat (relOff + 48)),
      movi r3 (Int32.ofNat height), const r4 (.ofNat hNodeBuf)]) (.call fPath),
    -- Require hNodeBuf == payloadStart + rootOff
    callAddr2 fEq32 hNodeBuf (payloadStart + rootOff),
    -- Fold 1 var: fFold1(s, r7, hWitChals + 24*s, qBase + relOff) -> hFold1Out -> hWitPrev
    .seq (.ops [
      movi r1 (Int32.ofNat s), mov r2 r7,
      const r3 (.ofNat (hWitChals + 24 * s)),
      mov r4 r6, addi r4 (Int32.ofNat relOff)]) (.call fFold1),
    callAddr2 fCopy3 hWitPrev hFold1Out,
    .ops [mov r8 r7, andi r8 1, rsh r7 1]]

/-- Code for one Structure stage `t` (`relOff`, `height`, `rootOff`):
`r6 = qBasePtr`, `r7 = current quadIdx`, `r8 = prevSub` (`0..3`, when `t > 0`).
Updates `hStructPrev := folded`, `r8 := r7 & 3`, `r7 := r7 >> 2`. -/
def structStageCode (t relOff height rootOff : Nat) : Code :=
  let checkLink : Code :=
    if t == 0 then .ops []
    else
      -- offset = 24 * r8 = (r8 << 4) + (r8 << 3)
      .seq (.ops [
        mov r0 r8, lsh r0 4, mov r4 r8, lsh r4 3, add r0 r4,
        mov r1 r6, addi r1 (Int32.ofNat relOff), add r1 r0,
        const r2 (.ofNat hStructPrev)]) (.call fEq3)
  .all [
    checkLink,
    -- Leaf hash: hNodeBuf = SHA-256(qBase + relOff, 96)
    .seq (.ops [
      mov r0 r6, addi r0 (Int32.ofNat relOff),
      const r1 (.ofNat hSlices), st64 r1 0 r0, movi r2 96, st64 r1 8 r2,
      movi r2 1, const r3 (.ofNat hNodeBuf)]) callSha256,
    -- Climb `height` levels from `r7` using siblings at `qBase + relOff + 96`
    .seq (.ops [
      mov r1 r7, mov r2 r6, addi r2 (Int32.ofNat (relOff + 96)),
      movi r3 (Int32.ofNat height), const r4 (.ofNat hNodeBuf)]) (.call fPath),
    -- Require hNodeBuf == payloadStart + rootOff
    callAddr2 fEq32 hNodeBuf (payloadStart + rootOff),
    -- Fold 2 vars: fFold2(t, r7, hStructChals + 48*t, qBase + relOff) -> hFold2Out -> hStructPrev
    .seq (.ops [
      movi r1 (Int32.ofNat t), mov r2 r7,
      const r3 (.ofNat (hStructChals + 48 * t)),
      mov r4 r6, addi r4 (Int32.ofNat relOff)]) (.call fFold2),
    callAddr2 fCopy3 hStructPrev hFold2Out,
    .ops [mov r8 r7, andi r8 3, rsh r7 2]]

/-- `fVerifyOneQuery`: given `r1 = qBasePtr` (`payloadStart + headerPrefixBytes + q * 2960`),
steps `hDigest := SHA-256(hDigest)`, extracts `idxW0` (`lo8`) and `idxS0` (`bits 32..43`),
verifies all 5 Witness BaseFold stages ending at `hFinalWit`, and verifies all 5 Structure
BaseFold stages ending at `hFinalStruct`! -/
def verifyOneQueryF : Code :=
  .all (
    [ .ops [mov r6 r1],
      .call fStep,
      .ops [const r1 (.ofNat hDigest), ld64 r9 r1 0, mov r7 r9, andi r7 255, movi r8 0] ] ++
    (witStageSpecs.zipIdx.map fun ((relOff, h, rOff), s) => witStageCode s relOff h rOff) ++
    [ callAddr2 fEq3 hWitPrev hFinalWit,
      .ops [mov r7 r9, rsh r7 32, andi r7 4095, movi r8 0] ] ++
    (structStageSpecs.zipIdx.map fun ((relOff, h, rOff), t) => structStageCode t relOff h rOff) ++
    [ callAddr2 fEq3 hStructPrev hFinalStruct ])

/-- Verify `crankQueries = 33` queries for `batchIdx` (`r1 = batchIdx ∈ {0, 1, 2, 3}`):
first checks `SHA-256(batchSlice) == payload[offBatchHashes + 32 * batchIdx]`, then loops 33 times
calling `fVerifyOneQuery`. -/
def verifyCrankBatchCode (batchReg : Reg) : Code :=
  .all [
    -- r6 = batchPtr = payloadStart + headerPrefixBytes + batchIdx * crankBatchBytes
    -- r7 = wantHashPtr = payloadStart + offBatchHashes + batchIdx * 32
    .ops [
      mov r6 batchReg, .alu64Imm .mul r6 (Int32.ofNat crankBatchBytes),
      const r0 (.ofNat (payloadStart + headerPrefixBytes)), add r6 r0,
      mov r7 batchReg, lsh r7 5,
      const r0 (.ofNat (payloadStart + offBatchHashes)), add r7 r0],
    -- hBatchSha = SHA-256(r6, crankBatchBytes); require hBatchSha == *r7
    .seq (.ops [
      const r1 (.ofNat hSlices), st64 r1 0 r6,
      movi r0 (Int32.ofNat crankBatchBytes), st64 r1 8 r0,
      movi r2 1, const r3 (.ofNat hBatchSha)]) callSha256,
    .seq (.ops [const r1 (.ofNat hBatchSha), mov r2 r7]) (.call fEq32),
    -- Loop 33 queries starting at r6
    .ops [movi r8 (Int32.ofNat crankQueries)],
    .loop (.all [
      .seq (.ops [mov r1 r6]) (.call fVerifyOneQuery),
      .ops [addi r6 (Int32.ofNat queryEntryBytes), addi r8 (-1)]])
      ⟨.ne, r8, .imm 0⟩]

/-! ## Direct Proof Staging (`STAGE_OPEN = 250`, `STAGE_WRITE = 251`, `STAGE_CLOSE = 252`) -/

/-- Tag at word 0 of a verifier-owned proof staging buffer (`"STAGEBUF"` LE).
Outside `0..255`, so a staging buffer is never a fresh state (`0`), an in-flight crank (`3, 4, 5`),
or a checked receipt (`2`). -/
def stageMagic : UInt64 := 0x5354414745425546
def opStageOpen : Nat := 250
def opStageWrite : Nat := 251
def opStageClose : Nat := 252

def ld32 (d s : Reg) (o : Int16) : Insn := .ldx .b4 d s o

/-- `STAGE_OPEN` (`250`): 2 accounts `[opener (signer), buffer (writable, decider-owned)]`, 1-byte ix data. -/
def stageOpenCode : Code :=
  let four (f : Nat → Code) : Code := .all ((List.range 4).map f)
  .all [
    require ⟨.eq, r6, .imm 2⟩,
    require ⟨.eq, r3, .imm 1⟩,
    .ops [ld64 r0 r9 (-8)], require ⟨.gt, r0, .imm 64⟩,
    .ops [ld64 r0 r9 0], require ⟨.eq, r0, .imm 0⟩,
    .ops [const r0 stageMagic, st64 r9 0 r0],
    four fun i => .ops [ld64 r0 r2 (i16 (8 + 8 * i)), st64 r9 (i16 (8 + 8 * i)) r0],
    .ops [movi r0 0, st64 r9 40 r0, st64 r9 48 r0, st64 r9 56 r0] ]

/-- `STAGE_WRITE` (`251`): 2 accounts `[opener (signer), buffer (writable, decider-owned)]`,
ix data `[251, off_u32_le (4B), chunk...]` (`5 < ix_len < 65536`).
Requires `buffer[0..8) == stageMagic`, `buffer[8..40) == opener`, and `64 + off + len ≤ buffer.data_len`;
writes only `[64 + off .. 64 + off + len)` without touching `[0..64)`. -/
def stageWriteCode : Code :=
  let four (f : Nat → Code) : Code := .all ((List.range 4).map f)
  let is (at_ i : Nat) : Code := .seq (.ops [ld64 r1 r9 (i16 (at_ + 8 * i))]) (require ⟨.eq, r0, .reg r1⟩)
  .all [
    require ⟨.eq, r6, .imm 2⟩,
    require ⟨.gt, r3, .imm 5⟩,
    .ops [ld64 r0 r9 0, const r1 stageMagic], require ⟨.eq, r0, .reg r1⟩,
    four fun i => .seq (.ops [ld64 r0 r2 (i16 (8 + 8 * i))]) (is 8 i),
    .ops [ld32 r4 r8 9, mov r5 r3, addi r5 (-5), mov r1 r4, addi r1 64, add r1 r5, ld64 r0 r9 (-8)],
    require ⟨.le, r1, .reg r0⟩,
    .ops [mov r1 r9, addi r1 64, add r1 r4, mov r2 r8, addi r2 13, mov r3 r5],
    callMemcpy ]

/-- `STAGE_CLOSE` (`252`): 3 accounts `[opener (signer), buffer (writable, decider-owned), recipient (writable)]`,
1-byte ix data. Requires `buffer[0..8) == stageMagic` and `buffer[8..40) == opener`; drains lamports and zeroes data. -/
def stageCloseCode (acct2Off : Int16) : Code :=
  let four (f : Nat → Code) : Code := .all ((List.range 4).map f)
  let is (at_ i : Nat) : Code := .seq (.ops [ld64 r1 r9 (i16 (at_ + 8 * i))]) (require ⟨.eq, r0, .reg r1⟩)
  let writable (a : Reg) : Code := .seq (.ops [ld8 r0 a 2]) (require ⟨.eq, r0, .imm 1⟩)
  .all [
    require ⟨.eq, r6, .imm 3⟩,
    require ⟨.eq, r3, .imm 1⟩,
    .ops [ld64 r0 r9 0, const r1 stageMagic], require ⟨.eq, r0, .reg r1⟩,
    four fun i => .seq (.ops [ld64 r0 r2 (i16 (8 + 8 * i))]) (is 8 i),
    .ops [ld64 r3 fp acct2Off, mov r0 r9, addi r0 (-88)],
    require ⟨.ne, r3, .reg r0⟩, writable r3,
    .ops [ld64 r0 r3 72, ld64 r1 r9 (-16), add r0 r1, st64 r3 72 r0,
          movi r0 0, st64 r9 (-16) r0,
          mov r1 r9, movi r2 0, ld64 r3 r9 (-8)],
    callMemset ]

/-- Staging dispatcher for `r7 ∈ {250, 251, 252}`. Finishes with `r7 := 2` so verification is skipped. -/
def stageDispatch (acct0Off acct2Off : Int16) : Code :=
  let signer (a : Reg) : Code := .seq (.ops [ld8 r0 a 1]) (require ⟨.eq, r0, .imm 1⟩)
  .unless ⟨.lt, r7, .imm (Int32.ofNat opStageOpen)⟩ (.all [
    .ops [ld64 r2 fp acct0Off], signer r2,
    .ops [ld64 r0 r9 (-8)], require ⟨.ge, r0, .imm 64⟩,
    .unless ⟨.ne, r7, .imm (Int32.ofNat opStageOpen)⟩ stageOpenCode,
    .unless ⟨.ne, r7, .imm (Int32.ofNat opStageWrite)⟩ stageWriteCode,
    .unless ⟨.ne, r7, .imm (Int32.ofNat opStageClose)⟩ (stageCloseCode acct2Off),
    .ops [movi r7 2] ])

/-! ## Entrypoint: Account Parsing, 4-Crank State Machine (`1 -> 3 -> 3 -> 3`), Close (`2`) & Staging (`250..252`) -/

def mainCode : Code :=
  let four (f : Nat → Code) : Code := .all ((List.range 4).map f)
  let calledOff : Int16 := -8
  let stateDataOff : Int16 := -16
  let curStatusOff : Int16 := -24
  let acctOff (i : Nat) : Int16 := -56 + 8 * i16 i
  let signer (a : Reg) : Code := .seq (.ops [ld8 r0 a 1]) (require ⟨.eq, r0, .imm 1⟩)
  let writable (a : Reg) : Code := .seq (.ops [ld8 r0 a 2]) (require ⟨.eq, r0, .imm 1⟩)

  -- 1. Parse 2 or 3 serialized Solana accounts + ix data (`callByte ∈ {1, 2, 3}` or staging `250..252`),
  --    validate `acct 1` writable, distinct from `acct 0`, `owner == program_id`.
  let parseInput : Code := .all [
    .ops [const r9 (.ofNat inputBase), ld64 r6 r9 0],
    require ⟨.gt, r6, .imm 1⟩,
    require ⟨.lt, r6, .imm 4⟩,
    .ops [mov r7 r6, addi r9 8, mov r8 fp, addi r8 (-56)],
    .loop (.all [
      .ops [ld8 r0 r9 0, mov r1 r9],
      .unless ⟨.ne, r0, .imm 255⟩ (.ops [
        ld64 r2 r9 80, addi r2 7, andi r2 (-8), add r9 r2, addi r9 (88 + 10240 + 8)]),
      .unless ⟨.eq, r0, .imm 255⟩ (.ops [
        addi r9 8, lsh r0 3, mov r1 fp, add r1 r0, ld64 r1 r1 (acctOff 0)]),
      .ops [st64 r8 0 r1, addi r8 8, addi r7 (-1)]])
      ⟨.ne, r7, .imm 0⟩,
    .ops [mov r8 r9, ld64 r3 r8 0],
    require ⟨.gt, r3, .imm 0⟩,
    require ⟨.lt, r3, .imm 65536⟩,
    .ops [ld8 r7 r8 8],
    .ops [ld64 r9 fp (acctOff 1), ld64 r1 fp (acctOff 0)],
    require ⟨.ne, r9, .reg r1⟩,
    writable r9,
    .ops [mov r4 r8, addi r4 8, add r4 r3, addi r9 88],
    four (fun i => .seq (.ops [ld64 r0 r9 (i16 (8 * i) - 48), ld64 r1 r4 (i16 (8 * i))])
      (require ⟨.eq, r0, .reg r1⟩)),
    .unless ⟨.ge, r7, .imm (Int32.ofNat opStageOpen)⟩ (.all [
      require ⟨.eq, r3, .imm 1⟩,
      require ⟨.gt, r7, .imm 0⟩,
      require ⟨.lt, r7, .imm 4⟩,
      .ops [ld64 r0 r9 (-8)],
      require ⟨.eq, r0, .imm (Int32.ofNat stateAccountBytes)⟩]),
    .unless ⟨.lt, r7, .imm (Int32.ofNat opStageOpen)⟩ (require ⟨.lt, r7, .imm (Int32.ofNat (opStageClose + 1))⟩),
    .ops [st64 fp calledOff r7, st64 fp stateDataOff r9]]

  -- 2. Call 2: Close state account (3 accounts: opener signer, state writable, recipient writable).
  --    `status < 256` rejects any staging buffer (`stageMagic ≥ 256`).
  let closeBranch : Code := .unless ⟨.ne, r7, .imm 2⟩ (.all [
    require ⟨.eq, r6, .imm 3⟩,
    .ops [ld64 r0 r9 0], require ⟨.ne, r0, .imm 0⟩, require ⟨.lt, r0, .imm 256⟩,
    .ops [ld64 r2 fp (acctOff 0)], signer r2,
    four (fun i => .seq (.ops [ld64 r0 r2 (i16 (8 + 8 * i)), ld64 r1 r9 (i16 (104 + 8 * i))])
      (require ⟨.eq, r0, .reg r1⟩)),
    .ops [ld64 r3 fp (acctOff 2), mov r0 r9, addi r0 (-88)],
    require ⟨.ne, r3, .reg r0⟩, writable r3,
    .ops [ld64 r0 r3 72, ld64 r1 r9 (-16), add r0 r1, st64 r3 72 r0,
          movi r0 0, st64 r9 (-16) r0,
          mov r1 r9, movi r2 0, movi r3 (Int32.ofNat stateAccountBytes)],
    callMemset])

  -- 3. Verification calls (`callByte ∈ {1, 3}`):
  --    Require non-duplicate `acct 0` at `acct0Base` with exact length `64 + payloadBytes`,
  --    and compute `hHeaderSha = SHA-256(payloadStart, headerPrefixBytes)`.
  let checkProofAndHash : Code := .all [
    .ops [ld64 r1 fp (acctOff 0), const r2 (.ofNat acct0Base)],
    require ⟨.eq, r1, .reg r2⟩,
    .ops [ld64 r0 r1 80],
    require ⟨.eq, r0, .imm (Int32.ofNat (proofHeaderSkip + payloadBytes))⟩,
    .seq (.ops [
      const r1 (.ofNat hSlices), const r0 (.ofNat payloadStart), st64 r1 0 r0,
      movi r0 (Int32.ofNat headerPrefixBytes), st64 r1 8 r0,
      movi r2 1, const r3 (.ofNat hHeaderSha)]) callSha256]

  -- Crank 0 (`callByte == 1`): 3 accounts, `status == 0 -> status = 3`, verifies transcript + batch 0 (`0..33`)
  let crank0Branch : Code := .unless ⟨.ne, r7, .imm 1⟩ (.all [
    require ⟨.eq, r6, .imm 3⟩,
    .ops [ld64 r2 fp (acctOff 2)], signer r2,
    .ops [ld64 r9 fp stateDataOff, ld64 r0 r9 0], require ⟨.eq, r0, .imm 0⟩,
    .call fReplayAlgebra,
    .seq (.ops [movi r1 0]) (verifyCrankBatchCode r1),
    -- Write metadata [8..136): hKeyId, proof_acct, hHeaderSha, opener
    .ops [ld64 r9 fp stateDataOff, ld64 r1 fp (acctOff 0), ld64 r2 fp (acctOff 2)],
    four (fun i => .ops [
      const r3 (.ofNat hKeyId), ld64 r0 r3 (i16 (8 * i)), st64 r9 (i16 (8 + 8 * i)) r0,
      ld64 r0 r1 (i16 (8 + 8 * i)), st64 r9 (i16 (40 + 8 * i)) r0,
      const r3 (.ofNat hHeaderSha), ld64 r0 r3 (i16 (8 * i)), st64 r9 (i16 (72 + 8 * i)) r0,
      ld64 r0 r2 (i16 (8 + 8 * i)), st64 r9 (i16 (104 + 8 * i)) r0]),
    -- Copy RootPublicFrame to [136..392), stash running hDigest (32B) to [392..424), zero [424..448), set status = 3
    .seq (.ops [ld64 r1 fp stateDataOff, addi r1 136, const r2 (.ofNat payloadStart), movi r3 (Int32.ofNat frameBytes)]) callMemcpy,
    .seq (.ops [ld64 r1 fp stateDataOff, addi r1 392, const r2 (.ofNat hDigest), movi r3 32]) callMemcpy,
    .seq (.ops [ld64 r1 fp stateDataOff, addi r1 424, movi r2 0, movi r3 24]) callMemset,
    .ops [ld64 r9 fp stateDataOff, movi r0 3, st64 r9 0 r0]])

  -- Cranks 1..3 (`callByte == 3`): 2 accounts, `status ∈ {3, 4, 5}`, `batchIdx = status - 2 ∈ {1, 2, 3}`
  let crankNextBranch : Code := .unless ⟨.ne, r7, .imm 3⟩ (.all [
    require ⟨.eq, r6, .imm 2⟩,
    .ops [ld64 r9 fp stateDataOff, ld64 r0 r9 0],
    require ⟨.gt, r0, .imm 2⟩,
    require ⟨.lt, r0, .imm 6⟩,
    .ops [st64 fp curStatusOff r0],
    -- Verify pinned proof_account and hHeaderSha BEFORE replaying header
    .ops [ld64 r2 fp (acctOff 0)],
    four (fun i => .seq (.ops [ld64 r0 r2 (i16 (8 + 8 * i)), ld64 r1 r9 (i16 (40 + 8 * i))])
      (require ⟨.eq, r0, .reg r1⟩)),
    four (fun i => .seq (.ops [const r3 (.ofNat hHeaderSha), ld64 r0 r3 (i16 (8 * i)), ld64 r1 r9 (i16 (72 + 8 * i))])
      (require ⟨.eq, r0, .reg r1⟩)),
    -- Replay header algebra to populate hKeyId, hStructChals, hFinalWit, hFinalStruct
    .call fReplayAlgebra,
    -- Verify derived hKeyId matches pinned state[8..40)
    .ops [ld64 r9 fp stateDataOff],
    four (fun i => .seq (.ops [const r3 (.ofNat hKeyId), ld64 r0 r3 (i16 (8 * i)), ld64 r1 r9 (i16 (8 + 8 * i))])
      (require ⟨.eq, r0, .reg r1⟩)),
    -- Restore running query digest from state[392..424) into hDigest
    .seq (.ops [const r1 (.ofNat hDigest), ld64 r2 fp stateDataOff, addi r2 392, movi r3 32]) callMemcpy,
    -- Run batchIdx = curStatus - 2 (`3 -> 1`, `4 -> 2`, `5 -> 3`)
    .seq (.ops [ld64 r1 fp curStatusOff, addi r1 (-2)]) (verifyCrankBatchCode r1),
    -- Transition status: `3 -> 4`, `4 -> 5`, `5 -> 2` (wiping [392..448) to 56 zero guard bytes on completion!)
    .ops [ld64 r7 fp curStatusOff],
    .unless ⟨.eq, r7, .imm 5⟩ (.all [
      .seq (.ops [ld64 r1 fp stateDataOff, addi r1 392, const r2 (.ofNat hDigest), movi r3 32]) callMemcpy,
      .ops [mov r0 r7, addi r0 1, ld64 r9 fp stateDataOff, st64 r9 0 r0]]),
    .unless ⟨.ne, r7, .imm 5⟩ (.all [
      .seq (.ops [ld64 r1 fp stateDataOff, addi r1 136, const r2 (.ofNat payloadStart), movi r3 (Int32.ofNat frameBytes)]) callMemcpy,
      .seq (.ops [ld64 r1 fp stateDataOff, addi r1 392, movi r2 0, movi r3 56]) callMemset,
      .ops [ld64 r9 fp stateDataOff, movi r0 2, st64 r9 0 r0]])])

  .seq parseInput <|
  .seq closeBranch <|
  .seq (stageDispatch (acctOff 0) (acctOff 2)) <|
  .unless ⟨.eq, r7, .imm 2⟩ <|
  .seq checkProofAndHash <|
  .all [
    .seq (.ops [ld64 r7 fp calledOff]) crank0Branch,
    .seq (.ops [ld64 r7 fp calledOff]) crankNextBranch]

/-- Complete function table of the Direct Lean sBPF v3 Circuit-Bound Root Binary Decider (`decider.so`). -/
def functions : List Code :=
  [ .seq mainCode (.ops [movi r0 0]),
    Tower.cook,
    Tower.mul,
    Tower.prod fCook fMul,
    xor3F,
    copy3F,
    eq3F,
    takeF,
    stepF,
    pathF,
    eq32F,
    twiddleF,
    fold1F,
    fold2F,
    evalFramePubF,
    replayAlgebraF,
    verifyOneQueryF ]

/-- Assemble `decider.so` with `Tower.tables` (`401,376` bytes) once `Tower.tablesCheck` passes and
trjitt's sBPF v3 loader and verifier read back the exact program. -/
def build : Except String Assembled :=
  if Tower.tablesCheck Tower.tables then
    assemble functions Tower.tables
  else
    .error "Tower.tables failed tablesCheck"

end SolanaLift.Decider
