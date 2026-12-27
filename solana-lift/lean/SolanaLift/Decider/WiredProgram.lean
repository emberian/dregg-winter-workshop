-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Decider.WiredSound
import SolanaLift.Asm.Tower
import SolanaLift.Asm.TableCheck
import SolanaLift.Asm.Back
import SolanaLift.Asm.Machine
import SolanaLift.LastProof.Machine
import SolanaLift.LastProof.Verifier

/-!
# `SolanaLift.Decider.WiredProgram` — Direct Lean sBPF v3 Sparse-Wired `GF(2^192)` `MosaicPCS` Verifier

Compiles the parameterized `SSQBWIR1` sparse-wired `2^k`-gate (`10 ≤ k ≤ 18`) `GF(2^192)` `MosaicPCS`
verifier to a verified sBPF v3 ELF (`wired_decider.so`) carrying:
- `Tower.tables` (`401,376` bytes) + 20-level Wiedemann subspace twiddle table (`2,560` bytes) in `.rodata`
- Exact 448-byte `VerifiedReceipt` (`status = 2`, 56 zero guard bytes) drop-in compatible with
  `SolanaLift.Vault.Clean` (`OP_SETTLE (3)` and `OP_ESCAPE_FROZEN (7)`):
  - Call `1` (Crank `0`, 3 accounts): validates `WiredConfig` (`10 ≤ k ≤ 18`, `totalQueries ≥ 132`,
    `logInvRate = 4`), canonical 8-slot `MOSDESC1`, derives `SSQBWIR1` `decider_key_id`, checks all
    four algebraic sumcheck phases (including direct `RootPublicFrame` binding and unconditional
    quotient-tree wiring consistency), pins `hKeyId`, `proof_acct`, `hHeaderSha`, `opener`, `frame`,
    and `querySeed`, and sets `status = 3`.
  - Call `3` (Query Cranks `1 .. numQueryCranks`, 2 accounts): verifies pinned account/header/key,
    recovers `(rhoPcs, rBf, bfRootOffs, finalH)` via zero-mul SHA-256-only `fReplayTranscriptOnly`,
    checks the batch SHA-256 slice commitment and all `crankQueries` rate-`1/16` combined BaseFold
    trajectories using pre-cooked `Tower.mul` + `Tower.prod`, advancing `status` until the final crank
    wipes `[392..448)` to 56 zero guard bytes and writes `status = 2`.
  - Call `2` (Close, 3 accounts): closes the state account to a writable recipient on the original
    opener's signature.
-/

namespace SolanaLift.Decider.Wired

set_option autoImplicit false

open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Decider

/-! ## Read-Only Data: `Tower.tables` + 20-Level Wiedemann Twiddle Table -/

def twTableRodataOff : Nat := 401376

/-- 20 levels × 32 LE `u32` words (`2,560` bytes; level `s`, bit `b` at `128 * s + 4 * b`). -/
def twTableBytes : ByteArray := Id.run do
  let mut out := ByteArray.mk (Array.replicate (20 * 128) 0)
  for s in [0:20] do
    for b in [0:23] do
      let w := (twWord20 s b).toNat
      let off := 128 * s + 4 * b
      out := out
        |>.set! off (UInt8.ofNat (w % 256))
        |>.set! (off + 1) (UInt8.ofNat ((w / 256) % 256))
        |>.set! (off + 2) (UInt8.ofNat ((w / 65536) % 256))
        |>.set! (off + 3) (UInt8.ofNat ((w / 16777216) % 256))
  return out

def wiredRodata : ByteArray := ByteArray.mk (Tower.tables.data ++ twTableBytes.data)

/-! ## Function Table Indices -/

def wfMain                : Nat := 0
def wfCook                : Nat := 1
def wfMul                 : Nat := 2
def wfProd                : Nat := 3
def wfXor3                : Nat := 4
def wfCopy3               : Nat := 5
def wfEq3                 : Nat := 6
def wfEq32                : Nat := 7
def wfTake                : Nat := 8
def wfStep                : Nat := 9
def wfPath                : Nat := 10
def wfTwiddle20           : Nat := 11
def wfFold1               : Nat := 12
def wfFold2               : Nat := 13
def wfDeg2Step            : Nat := 14
def wfDeg3Step            : Nat := 15
def wfDeg4Step            : Nat := 16
def wfEqPoly              : Nat := 17
def wfEvalFramePub        : Nat := 18
def wfParseCfg            : Nat := 19
def wfReplayAlgebra       : Nat := 20
def wfReplayTranscript    : Nat := 21
def wfVerifyOneQuery      : Nat := 22

/-! ## Fixed sBPF v3 Heap & Input Addresses (`< 6 KB` of `32 KB` Heap) -/

def wHeapBase      : Nat := 0x300000000
def whDigest       : Nat := wHeapBase            -- 32B running Fiat-Shamir SHA-256 digest
def whSlices       : Nat := wHeapBase + 64       -- 32B (2 x 16B) sol_sha256 slice descriptors
def whHeaderSha    : Nat := wHeapBase + 96       -- 32B SHA-256(payload[0..headerBytes))
def whKeyId        : Nat := wHeapBase + 128      -- 32B derived SSQBWIR1 decider_key_id
def whBatchSha     : Nat := wHeapBase + 160      -- 32B SHA-256(current crank batch slice)
def whNodeBuf      : Nat := wHeapBase + 192      -- 32B Merkle climb buffer

-- Parsed WiredConfig & dynamic offsets (u64 words)
def whCfgK         : Nat := wHeapBase + 256
def whCfgM         : Nat := wHeapBase + 264
def whCfgCranks    : Nat := wHeapBase + 272
def whCfgQPerCrank : Nat := wHeapBase + 280
def whCfgNumFold2  : Nat := wHeapBase + 288
def whCfgHasTail1  : Nat := wHeapBase + 296
def whOffP1Evals   : Nat := wHeapBase + 304
def whOffP2Rounds  : Nat := wHeapBase + 312
def whOffP2Evals   : Nat := wHeapBase + 320
def whOffP3Rounds  : Nat := wHeapBase + 328
def whOffP3Evals   : Nat := wHeapBase + 336
def whOffP4Rounds  : Nat := wHeapBase + 344
def whOffFinalH    : Nat := wHeapBase + 352
def whOffBatches   : Nat := wHeapBase + 360
def whHeaderBytes  : Nat := wHeapBase + 368
def whQueryBytes   : Nat := wHeapBase + 376
def whBatchBytes   : Nat := wHeapBase + 384
def whPayloadBytes : Nat := wHeapBase + 392

-- Scalar K192 elements (24B each)
def whOne          : Nat := wHeapBase + 512
def whBeta         : Nat := wHeapBase + 536
def whGamma        : Nat := wHeapBase + 560
def whAlphaPub     : Nat := wHeapBase + 584
def whAlphaInt     : Nat := wHeapBase + 608
def whBp           : Nat := wHeapBase + 632
def whMu           : Nat := wHeapBase + 656
def whLam          : Nat := wHeapBase + 680
def whRhoPcs       : Nat := wHeapBase + 704
def whClaim        : Nat := wHeapBase + 728
def whFinalH       : Nat := wHeapBase + 752
def whTmpA         : Nat := wHeapBase + 776
def whTmpB         : Nat := wHeapBase + 800
def whTmpC         : Nat := wHeapBase + 824
def whTmpD         : Nat := wHeapBase + 848
def whTmpE         : Nat := wHeapBase + 872
def whTmpF         : Nat := wHeapBase + 896
def whFold1Out     : Nat := wHeapBase + 920
def whFold2U0      : Nat := wHeapBase + 944
def whFold2U1      : Nat := wHeapBase + 968
def whFold2Out     : Nat := wHeapBase + 992
def whPrevFold     : Nat := wHeapBase + 1016
def whTwOut        : Nat := wHeapBase + 1040
def whCV0          : Nat := wHeapBase + 1064
def whCSg0         : Nat := wHeapBase + 1088
def whCQ1          : Nat := wHeapBase + 1112
def whCV1          : Nat := wHeapBase + 1136
def whCSp1         : Nat := wHeapBase + 1160
def whCQ2          : Nat := wHeapBase + 1184
def whEq0          : Nat := wHeapBase + 1208
def whEq1          : Nat := wHeapBase + 1232
def whEq2          : Nat := wHeapBase + 1256
def whEq3          : Nat := wHeapBase + 1280
def whId0          : Nat := wHeapBase + 1304
def whId1          : Nat := wHeapBase + 1328
def whCombQuad     : Nat := wHeapBase + 1352     -- 4 * 24 = 96B [1352..1448)
def whCookedRho    : Nat := wHeapBase + 1472     -- 160B [1472..1632)

-- Challenge arrays (24B per coord)
def whTauGate      : Nat := wHeapBase + 1792     -- 18 * 24 = 432B [1792..2224)
def whRg           : Nat := wHeapBase + 2240     -- 20 * 24 = 480B [2240..2720) (rg ++ yg = u0)
def whTauTree      : Nat := wHeapBase + 2720     -- 20 * 24 = 480B [2720..3200)
def whU1           : Nat := wHeapBase + 3200     -- 24B bp + 19*24B xp + 24B bp [3200..3704)
def whXp           : Nat := wHeapBase + 3224     -- xp ++ [bp] = u2
def whZStar        : Nat := wHeapBase + 3712     -- 20 * 24 = 480B [3712..4192)
def whRBf          : Nat := wHeapBase + 4224     -- 20 * 24 = 480B [4224..4704)
def whBfRootAddrs  : Nat := wHeapBase + 4736     -- 12 * 8  = 96B  [4736..4832)
def whPubTable     : Nat := wHeapBase + 4864     -- 32 * 24 = 768B [4864..5632)

def wInputBase     : Nat := 0x400000000
def wAcct0Base     : Nat := wInputBase + 8
def wAcct0Data     : Nat := wInputBase + 96
def wPayloadStart  : Nat := wAcct0Data + proofHeaderSkip  -- 0x4000000A0

/-! ## Instruction Helpers -/

private def wi16 (n : Nat) : Int16 := Int16.ofNat n
private def wld8 (d s : Reg) (o : Int16) : Insn := .ldx .b1 d s o
private def wld32 (d s : Reg) (o : Int16) : Insn := .ldx .b4 d s o
private def wFaultAddr : UInt64 := 0xdead00000000

private def wRequire (c : Cond) : Code :=
  .unless c (.ops [const r0 wFaultAddr, ld64 r0 r0 0])

private def wSha256 : Code := .ops [.callSyscall sysSha256]
private def wMemcpy : Code := .ops [.callSyscall sysMemcpy]
private def wMemset : Code := .ops [.callSyscall sysMemset]

private def wCall3 (fn a1 a2 a3 : Nat) : Code :=
  .seq (.ops [const r1 (.ofNat a1), const r2 (.ofNat a2), const r3 (.ofNat a3)]) (.call fn)

private def wCall2 (fn a1 a2 : Nat) : Code :=
  .seq (.ops [const r1 (.ofNat a1), const r2 (.ofNat a2)]) (.call fn)

private def ldHeap (dst : Reg) (addr : Nat) : List Insn :=
  [const dst (.ofNat addr), ld64 dst dst 0]

private def stHeap (addr : Nat) (src tmp : Reg) : List Insn :=
  [const tmp (.ofNat addr), st64 tmp 0 src]

/-! ## Core Field, Digest, Merkle & 20-Level BaseFold Functions -/

def wXor3F : Code := .ops <|
  (List.range 3).flatMap fun i =>
    let o := wi16 (8 * i)
    [ld64 r0 r1 o, ld64 r4 r2 o, xor r0 r4, st64 r3 o r0]

def wCopy3F : Code := .ops <|
  (List.range 3).flatMap fun i =>
    let o := wi16 (8 * i)
    [ld64 r0 r2 o, st64 r1 o r0]

def wEq3F : Code := .all <|
  (List.range 3).map fun i =>
    let o := wi16 (8 * i)
    .seq (.ops [ld64 r0 r1 o, ld64 r4 r2 o]) (wRequire ⟨.eq, r0, .reg r4⟩)

def wEq32F : Code := .all <|
  (List.range 4).map fun i =>
    let o := wi16 (8 * i)
    .seq (.ops [ld64 r0 r1 o, ld64 r4 r2 o]) (wRequire ⟨.eq, r0, .reg r4⟩)

def wTakeF : Code :=
  .seq (.ops [
    const r4 (.ofNat whSlices), const r3 (.ofNat whDigest),
    st64 r4 0 r3, movi r5 32, st64 r4 8 r5,
    st64 r4 16 r1, st64 r4 24 r2,
    mov r1 r4, movi r2 2]) wSha256

def wStepF : Code :=
  .seq (.ops [
    const r1 (.ofNat whSlices), const r3 (.ofNat whDigest),
    st64 r1 0 r3, movi r5 32, st64 r1 8 r5, movi r2 1]) wSha256

def wPathF : Code :=
  .seq (.ops [
    mov r6 r1, mov r7 r2, mov r8 r3, mov r9 r4,
    const r1 (.ofNat whSlices), movi r0 32, st64 r1 8 r0, st64 r1 24 r0]) <|
  .unless ⟨.eq, r8, .imm 0⟩ <| .loop
    (.seq (.ops [const r1 (.ofNat whSlices), mov r4 r9, mov r5 r7, mov r0 r6, andi r0 1]) <|
     .seq (.unless ⟨.eq, r0, .imm 0⟩ (.ops [mov r4 r7, mov r5 r9])) <|
     .seq (.ops [st64 r1 0 r4, st64 r1 16 r5, movi r2 2, mov r3 r9]) <|
     .seq wSha256 (.ops [rsh r6 1, addi r7 32, addi r8 (-1)]))
    ⟨.ne, r8, .imm 0⟩

/-- `wfTwiddle20`: `r1 = level s (0..19)`, `r2 = pairIdx j` -> writes `(evenTwiddleWord20 s j, 0, 0)`
to `whTwOut`, reading `ld32` from `.rodata` at `twTableRodataOff + 128*s + 4*b` (`b = 0..22`). -/
def wTwiddle20F : Code :=
  .seq (.ops [
    lsh r1 7, const r0 (.ofNat twTableRodataOff), add r1 r0,
    movi r3 0, movi r5 23]) <|
  .seq (.loop
    (.seq (.ops [mov r0 r2, andi r0 1]) <|
     .seq (.unless ⟨.eq, r0, .imm 0⟩ (.ops [wld32 r4 r1 0, xor r3 r4]))
       (.ops [rsh r2 1, addi r1 4, addi r5 (-1)]))
    ⟨.ne, r5, .imm 0⟩)
    (.ops [const r1 (.ofNat whTwOut), st64 r1 0 r3, movi r0 0, st64 r1 8 r0, st64 r1 16 r0])

/-- `wfFold1`: `r1 = level s`, `r2 = pairIdx j`, `r3 = alphaPtr`, `r4 = fiber48Ptr` -> `whFold1Out`. -/
def wFold1F : Code :=
  .all [
    .ops [mov r6 r3, mov r7 r4],
    .call wfTwiddle20,
    .seq (.ops [const r1 (.ofNat whTwOut), mov r2 r6, const r3 (.ofNat whTmpA)]) (.call wfXor3),
    .seq (.ops [mov r1 r7, mov r2 r7, addi r2 24, const r3 (.ofNat whTmpB)]) (.call wfXor3),
    wCall3 wfProd whTmpA whTmpB whTmpC,
    .seq (.ops [mov r1 r7, const r2 (.ofNat whTmpC), const r3 (.ofNat whFold1Out)]) (.call wfXor3)]

/-- `wfFold2`: `r1 = stage t`, `r2 = quadIdx q`, `r3 = chalsPairPtr`, `r4 = fiber96Ptr` -> `whFold2Out`. -/
def wFold2F : Code :=
  .all [
    .ops [mov r6 r1, mov r7 r2, mov r8 r3, mov r9 r4],
    .seq (.ops [mov r1 r6, lsh r1 1, mov r2 r7, lsh r2 1, mov r3 r8, mov r4 r9]) (.call wfFold1),
    wCall2 wfCopy3 whFold2U0 whFold1Out,
    .seq (.ops [mov r1 r6, lsh r1 1, mov r2 r7, lsh r2 1, addi r2 1, mov r3 r8, mov r4 r9, addi r4 48]) (.call wfFold1),
    wCall2 wfCopy3 whFold2U1 whFold1Out,
    .seq (.ops [mov r1 r6, lsh r1 1, addi r1 1, mov r2 r7, mov r3 r8, addi r3 24, const r4 (.ofNat whFold2U0)]) (.call wfFold1),
    wCall2 wfCopy3 whFold2Out whFold1Out]

/-! ## Sumcheck Step & Equality-Polynomial Helpers -/

/-- `wfDeg2Step`: `r1 = msg48Ptr`, `r2 = rPtr` -> `whClaim := c0 + r*((whClaim + c2) + r*c2)`. -/
def wDeg2StepF : Code :=
  .all [
    .ops [mov r6 r1, mov r7 r2],
    .seq (.ops [const r1 (.ofNat whClaim), mov r2 r6, addi r2 24, const r3 (.ofNat whTmpA)]) (.call wfXor3),
    .seq (.ops [mov r1 r7, mov r2 r6, addi r2 24, const r3 (.ofNat whTmpB)]) (.call wfProd),
    wCall3 wfXor3 whTmpA whTmpB whTmpA,
    .seq (.ops [mov r1 r7, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpB)]) (.call wfProd),
    .seq (.ops [mov r1 r6, const r2 (.ofNat whTmpB), const r3 (.ofNat whClaim)]) (.call wfXor3)]

/-- `wfDeg3Step`: `r1 = msg72Ptr`, `r2 = rPtr` -> `whClaim := deg3SumcheckStep`. -/
def wDeg3StepF : Code :=
  .all [
    .ops [mov r6 r1, mov r7 r2],
    -- whTmpA = r * c3
    .seq (.ops [mov r1 r7, mov r2 r6, addi r2 48, const r3 (.ofNat whTmpA)]) (.call wfProd),
    -- whTmpA = c2 + r * c3
    .seq (.ops [mov r1 r6, addi r1 24, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpA)]) (.call wfXor3),
    -- whTmpB = r * (c2 + r * c3)
    .seq (.ops [mov r1 r7, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpB)]) (.call wfProd),
    -- whTmpC = c2 + c3
    .seq (.ops [mov r1 r6, addi r1 24, mov r2 r6, addi r2 48, const r3 (.ofNat whTmpC)]) (.call wfXor3),
    -- whTmpC = whClaim + c2 + c3 + r*(c2 + r*c3)
    wCall3 wfXor3 whClaim whTmpC whTmpC,
    wCall3 wfXor3 whTmpC whTmpB whTmpC,
    -- whTmpB = r * whTmpC; whClaim = c0 + whTmpB
    .seq (.ops [mov r1 r7, const r2 (.ofNat whTmpC), const r3 (.ofNat whTmpB)]) (.call wfProd),
    .seq (.ops [mov r1 r6, const r2 (.ofNat whTmpB), const r3 (.ofNat whClaim)]) (.call wfXor3)]

/-- `wfDeg4Step`: `r1 = msg96Ptr`, `r2 = rPtr` -> `whClaim := deg4SumcheckStep`. -/
def wDeg4StepF : Code :=
  .all [
    .ops [mov r6 r1, mov r7 r2],
    -- whTmpA = c3 + r * c4
    .seq (.ops [mov r1 r7, mov r2 r6, addi r2 72, const r3 (.ofNat whTmpA)]) (.call wfProd),
    .seq (.ops [mov r1 r6, addi r1 48, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpA)]) (.call wfXor3),
    -- whTmpB = c2 + r * (c3 + r * c4)
    .seq (.ops [mov r1 r7, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpB)]) (.call wfProd),
    .seq (.ops [mov r1 r6, addi r1 24, const r2 (.ofNat whTmpB), const r3 (.ofNat whTmpB)]) (.call wfXor3),
    -- whTmpA = r * whTmpB
    .seq (.ops [mov r1 r7, const r2 (.ofNat whTmpB), const r3 (.ofNat whTmpA)]) (.call wfProd),
    -- whTmpC = c2 + c3 + c4 + whClaim
    .seq (.ops [mov r1 r6, addi r1 24, mov r2 r6, addi r2 48, const r3 (.ofNat whTmpC)]) (.call wfXor3),
    .seq (.ops [const r1 (.ofNat whTmpC), mov r2 r6, addi r2 72, const r3 (.ofNat whTmpC)]) (.call wfXor3),
    wCall3 wfXor3 whClaim whTmpC whTmpC,
    -- whTmpC = c1 + r * (c2 + r * (c3 + r * c4))
    wCall3 wfXor3 whTmpC whTmpA whTmpC,
    -- whTmpB = r * whTmpC; whClaim = c0 + whTmpB
    .seq (.ops [mov r1 r7, const r2 (.ofNat whTmpC), const r3 (.ofNat whTmpB)]) (.call wfProd),
    .seq (.ops [mov r1 r6, const r2 (.ofNat whTmpB), const r3 (.ofNat whClaim)]) (.call wfXor3)]

/-- `wfEqPoly`: `r1 = aPtr`, `r2 = bPtr`, `r3 = count`, `r4 = dstPtr` -> computes
`∏_{i < count} (1 + a[i] + b[i])` (`eq1K192_eq_one_add_add`, 1 mul per coord) into `*dstPtr`. -/
def wEqPolyF : Code :=
  .seq (.ops [mov r6 r1, mov r7 r2, mov r8 r3, mov r9 r4]) <|
  .seq (.seq (.ops [mov r1 r9, const r2 (.ofNat whOne)]) (.call wfCopy3)) <|
  .unless ⟨.eq, r8, .imm 0⟩ <| .loop (.all [
    .seq (.ops [mov r1 r6, mov r2 r7, const r3 (.ofNat whTmpA)]) (.call wfXor3),
    wCall3 wfXor3 whOne whTmpA whTmpA,
    .seq (.ops [mov r1 r9, const r2 (.ofNat whTmpA), mov r3 r9]) (.call wfProd),
    .ops [addi r6 24, addi r7 24, addi r8 (-1)]])
    ⟨.ne, r8, .imm 0⟩

/-- `wfEvalFramePub`: loads 32 `u64` words of `RootPublicFrame` (`wPayloadStart[0..256)`) into
`whPubTable[0..32]` and folds across `whTauGate[0..5]`, leaving `evalFramePubAt` at `whPubTable`. -/
def wEvalFramePubF : Code :=
  let loadWords : Code :=
    .seq (.ops [const r6 (.ofNat wPayloadStart), const r7 (.ofNat whPubTable), movi r8 32, movi r4 0]) <|
    .loop (.ops [
      ld64 r0 r6 0, st64 r7 0 r0, st64 r7 8 r4, st64 r7 16 r4,
      addi r6 8, addi r7 24, addi r8 (-1)])
      ⟨.ne, r8, .imm 0⟩
  let foldLayer (pairsCount : Nat) (chalOff : Nat) : Code :=
    .seq (.ops [
      const r6 (.ofNat whPubTable),
      const r7 (.ofNat whPubTable),
      movi r8 (Int32.ofNat pairsCount),
      const r9 (.ofNat (whTauGate + chalOff))]) <|
    .loop (.all [
      .seq (.ops [mov r1 r6, mov r2 r6, addi r2 24, const r3 (.ofNat whTmpA)]) (.call wfXor3),
      .seq (.ops [mov r1 r9, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpB)]) (.call wfProd),
      .seq (.ops [mov r1 r6, const r2 (.ofNat whTmpB), mov r3 r7]) (.call wfXor3),
      .ops [addi r6 48, addi r7 24, addi r8 (-1)]])
      ⟨.ne, r8, .imm 0⟩
  .all [loadWords, foldLayer 16 0, foldLayer 8 24, foldLayer 4 48, foldLayer 2 72, foldLayer 1 96]

/-! ## Configuration Parsing, `MOSDESC1` Validation, `hKeyId` & `hHeaderSha` (`wfParseCfg`) -/

def wParseCfgF : Code :=
  .all [
    -- Initialize whOne = (1, 0, 0)
    .ops [const r1 (.ofNat whOne), movi r0 1, st64 r1 0 r0, movi r0 0, st64 r1 8 r0, st64 r1 16 r0],
    -- Require acct0.data_len >= 64 + 512 = 576
    .ops [const r1 (.ofNat wAcct0Base), ld64 r9 r1 80],
    wRequire ⟨.ge, r9, .imm (Int32.ofNat (proofHeaderSkip + offWP1Rounds))⟩,
    -- Parse WiredConfig [k, numQueryCranks, crankQueries, logInvRate] at wPayloadStart + 256
    .ops [
      const r1 (.ofNat (wPayloadStart + offWCfg)),
      wld32 r6 r1 0,    -- k
      wld32 r7 r1 4,    -- numQueryCranks
      wld32 r8 r1 8,    -- crankQueries
      wld32 r0 r1 12],  -- logInvRate
    wRequire ⟨.ge, r6, .imm (Int32.ofNat minGateVars)⟩,
    wRequire ⟨.le, r6, .imm (Int32.ofNat maxGateVars)⟩,
    wRequire ⟨.ge, r7, .imm 1⟩,
    wRequire ⟨.le, r7, .imm (Int32.ofNat maxQueryCranks)⟩,
    wRequire ⟨.ge, r8, .imm 1⟩,
    wRequire ⟨.le, r8, .imm (Int32.ofNat maxCrankQueries)⟩,
    wRequire ⟨.eq, r0, .imm (Int32.ofNat wiredLogInvRate)⟩,
    -- Enforce numQueryCranks * crankQueries >= 132
    .ops [mov r0 r7, .alu64Reg .mul r0 r8],
    wRequire ⟨.ge, r0, .imm (Int32.ofNat minTotalQueries)⟩,
    -- Store basic config words in heap
    .ops (
      stHeap whCfgK r6 r1 ++
      stHeap whCfgCranks r7 r1 ++
      stHeap whCfgQPerCrank r8 r1 ++
      [mov r0 r6, addi r0 2] ++ stHeap whCfgM r0 r1 ++
      [mov r2 r0, rsh r2 1] ++ stHeap whCfgNumFold2 r2 r1 ++
      [mov r3 r0, andi r3 1] ++ stHeap whCfgHasTail1 r3 r1),
    -- Validate canonical 144-byte 8-slot MOSDESC1 at wPayloadStart + 272
    .ops [const r1 (.ofNat (wPayloadStart + offWMosvkDesc)), ld64 r0 r1 0, const r2 0x3143534544534F4D],
    wRequire ⟨.eq, r0, .reg r2⟩,
    .ops [wld32 r0 r1 8, mov r2 r6, addi r2 3],
    wRequire ⟨.eq, r0, .reg r2⟩,
    .ops [wld32 r0 r1 12],
    wRequire ⟨.eq, r0, .imm 8⟩,
    -- Check all 8 slots: tableId == i, logSize == k, baseOffset == i << k
    .ops [const r1 (.ofNat (wPayloadStart + offWMosvkDesc + 16)), movi r2 0, movi r3 1, .alu64Reg .lsh r3 r6, movi r4 0],
    .loop (.all [
      .ops [wld32 r0 r1 0], wRequire ⟨.eq, r0, .reg r2⟩,
      .ops [wld32 r0 r1 4], wRequire ⟨.eq, r0, .reg r6⟩,
      .ops [ld64 r0 r1 8], wRequire ⟨.eq, r0, .reg r4⟩,
      .ops [addi r1 16, addi r2 1, add r4 r3]])
      ⟨.lt, r2, .imm 8⟩,
    -- Compute dynamic header offsets (r6 = k, r0 = m)
    .ops (
      -- offP1Evals = 512 + 72*k
      [mov r1 r6, .alu64Imm .mul r1 72, addi r1 (Int32.ofNat offWP1Rounds)] ++ stHeap whOffP1Evals r1 r5 ++
      -- offP2Rounds = offP1Evals + 192
      [addi r1 192] ++ stHeap whOffP2Rounds r1 r5 ++
      -- offP2Evals = offP2Rounds + 96*(m - 1) = offP2Rounds + 96*(k + 1)
      [mov r2 r6, addi r2 1, .alu64Imm .mul r2 96, add r1 r2] ++ stHeap whOffP2Evals r1 r5 ++
      -- offP3Rounds = offP2Evals + 192
      [addi r1 192] ++ stHeap whOffP3Rounds r1 r5 ++
      -- offP3Evals = offP3Rounds + 48*m
      [mov r2 r6, addi r2 2, .alu64Imm .mul r2 48, add r1 r2] ++ stHeap whOffP3Evals r1 r5 ++
      -- offP4Rounds = offP3Evals + 96
      [addi r1 96] ++ stHeap whOffP4Rounds r1 r5 ++
      -- offFinalH = offP4Rounds + 48*m + 32*(((m + 1) >> 1) - 1)
      [mov r2 r6, addi r2 2, .alu64Imm .mul r2 48, add r1 r2,
       mov r3 r6, addi r3 3, rsh r3 1, addi r3 (-1), lsh r3 5, add r1 r3] ++ stHeap whOffFinalH r1 r5 ++
      -- offBatches = offFinalH + 24
      [addi r1 24] ++ stHeap whOffBatches r1 r5 ++
      -- headerBytes = offBatches + 32*numQueryCranks
      [mov r2 r7, lsh r2 5, add r1 r2] ++ stHeap whHeaderBytes r1 r5),
    -- Compute queryEntryBytes = 384 + 96*(m+2) + sum_{t=1..numFold2-1}(96 + 32*(m+2-2t)) + (hasTail1 ? 176 : 0)
    .ops [
      mov r0 r6, addi r0 4,                  -- h0 = m + 2 = k + 4
      mov r1 r0, .alu64Imm .mul r1 96, addi r1 384,  -- acc = stage0QueryBytes
      mov r2 r6, addi r2 2, rsh r2 1,        -- numFold2 = m / 2
      movi r3 1],                            -- t = 1
    .unless ⟨.ge, r3, .reg r2⟩ <| .loop (.ops [
      mov r4 r3, lsh r4 1, mov r5 r0, .alu64Reg .sub r5 r4, -- h = h0 - 2*t
      lsh r5 5, addi r5 96, add r1 r5,
      addi r3 1])
      ⟨.lt, r3, .reg r2⟩,
    .ops [mov r4 r6, andi r4 1],             -- hasTail1 == (k + 2) & 1 == k & 1
    .unless ⟨.eq, r4, .imm 0⟩ (.ops [addi r1 176]),
    .ops (
      stHeap whQueryBytes r1 r5 ++
      [mov r2 r1, .alu64Reg .mul r2 r8] ++ stHeap whBatchBytes r2 r5 ++
      [mov r3 r2, .alu64Reg .mul r3 r7] ++
      ldHeap r4 whHeaderBytes ++ [add r3 r4] ++ stHeap whPayloadBytes r3 r5 ++
      [addi r3 (Int32.ofNat proofHeaderSkip)]),
    -- Require exact acct0.data_len == 64 + payloadBytes
    wRequire ⟨.eq, r9, .reg r3⟩,
    -- Derive whKeyId = SHA-256(wiredDomainBytes || payload[256..448))
    .ops [
      const r1 (.ofNat whDigest),
      const r0 0x3152495742515353, st64 r1 0 r0,
      movi r0 0, st64 r1 8 r0, st64 r1 16 r0, st64 r1 24 r0],
    wCall2 wfTake (wPayloadStart + offWCfg) (wiredCfgBytesLen + wiredMosvkDescBytesLen + 32),
    .seq (.ops [const r1 (.ofNat whKeyId), const r2 (.ofNat whDigest), movi r3 32]) wMemcpy,
    -- Compute whHeaderSha = SHA-256(payloadStart, headerBytes)
    .seq (.ops (
      [const r1 (.ofNat whSlices), const r0 (.ofNat wPayloadStart), st64 r1 0 r0] ++
      ldHeap r0 whHeaderBytes ++
      [st64 r1 8 r0, movi r2 1, const r3 (.ofNat whHeaderSha)])) wSha256]

/-! ## Full 4-Phase Algebraic Replay (`wfReplayAlgebra`) -/

/-- Helper: absorb `count` challenges into array at `arrAddr` via `wfStep`. -/
private def squeezeToHeapCode (countHeapAddr arrAddr : Nat) : Code :=
  .seq (.ops (ldHeap r8 countHeapAddr ++ [const r9 (.ofNat arrAddr)])) <|
  .unless ⟨.eq, r8, .imm 0⟩ <| .loop (.all [
    .call wfStep,
    .seq (.ops [mov r1 r9, const r2 (.ofNat whDigest)]) (.call wfCopy3),
    .ops [addi r9 24, addi r8 (-1)]])
    ⟨.ne, r8, .imm 0⟩

def wReplayAlgebraF : Code :=
  -- Phase 0a & 0b
  let phase0 : Code := .all [
    .seq (.ops [const r1 (.ofNat whDigest), const r2 (.ofNat whKeyId), movi r3 32]) wMemcpy,
    wCall2 wfTake wPayloadStart offWQuotRoot,
    .call wfStep, wCall2 wfCopy3 whBeta whDigest,
    .call wfStep, wCall2 wfCopy3 whGamma whDigest,
    wCall2 wfTake (wPayloadStart + offWQuotRoot) 32,
    squeezeToHeapCode whCfgK whTauGate,
    .call wfStep, wCall2 wfCopy3 whAlphaPub whDigest]

  -- Phase 1: k deg-3 rounds + gate/public-frame algebraic check + yg[0..1] + cV0, cSg0
  let phase1 : Code := .all [
    .call wfEvalFramePub,
    wCall3 wfProd whAlphaPub whPubTable whClaim,
    -- Loop k deg-3 rounds
    .ops (ldHeap r8 whCfgK ++ [const r6 (.ofNat (wPayloadStart + offWP1Rounds)), const r7 (.ofNat whRg)]),
    .loop (.all [
      .seq (.ops [mov r1 r6, movi r2 72]) (.call wfTake),
      .seq (.ops [mov r1 r7, const r2 (.ofNat whDigest)]) (.call wfCopy3),
      .seq (.ops [mov r1 r6, mov r2 r7]) (.call wfDeg3Step),
      .ops [addi r6 72, addi r7 24, addi r8 (-1)]])
      ⟨.ne, r8, .imm 0⟩,
    -- r6 now points to payloadStart + offP1Evals: [vW, vA, vB, vC, gK, gS, gQA, gQC]
    -- r7 now points to whRg + 24*k (where yg[0], yg[1] will be stored!)
    -- Compute eqGate = eqPolyEval(whTauGate, whRg, k) -> whEq0
    .seq (.ops ([const r1 (.ofNat whTauGate), const r2 (.ofNat whRg)] ++ ldHeap r3 whCfgK ++ [const r4 (.ofNat whEq0)])) (.call wfEqPoly),
    -- Compute eqPub = eqPolyEval(whTauGate, whRg, 5) * prod_{j=5..k-1}(1 + rg[j]) -> whEq1
    .seq (.ops [const r1 (.ofNat whTauGate), const r2 (.ofNat whRg), movi r3 5, const r4 (.ofNat whEq1)]) (.call wfEqPoly),
    .ops (ldHeap r8 whCfgK ++ [addi r8 (-5), const r9 (.ofNat (whRg + 120))]),
    .loop (.all [
      .seq (.ops [const r1 (.ofNat whOne), mov r2 r9, const r3 (.ofNat whTmpA)]) (.call wfXor3),
      wCall3 wfProd whEq1 whTmpA whEq1,
      .ops [addi r9 24, addi r8 (-1)]])
      ⟨.ne, r8, .imm 0⟩,
    -- gateVal = vA*vB + gQA*vA + gQC*vC + gS*vW + gK -> whTmpE
    .seq (.ops [mov r1 r6, addi r1 24, mov r2 r6, addi r2 48, const r3 (.ofNat whTmpE)]) (.call wfProd),
    .seq (.ops [mov r1 r6, addi r1 144, mov r2 r6, addi r2 24, const r3 (.ofNat whTmpA)]) (.call wfProd),
    wCall3 wfXor3 whTmpE whTmpA whTmpE,
    .seq (.ops [mov r1 r6, addi r1 168, mov r2 r6, addi r2 72, const r3 (.ofNat whTmpA)]) (.call wfProd),
    wCall3 wfXor3 whTmpE whTmpA whTmpE,
    .seq (.ops [mov r1 r6, addi r1 120, mov r2 r6, const r3 (.ofNat whTmpA)]) (.call wfProd),
    wCall3 wfXor3 whTmpE whTmpA whTmpE,
    .seq (.ops [const r1 (.ofNat whTmpE), mov r2 r6, addi r2 96, const r3 (.ofNat whTmpE)]) (.call wfXor3),
    -- lhs1 = eqGate * gateVal + alphaPub * eqPub * vW -> whTmpE; require == whClaim
    wCall3 wfProd whEq0 whTmpE whTmpE,
    wCall3 wfProd whAlphaPub whEq1 whTmpA,
    .seq (.ops [const r1 (.ofNat whTmpA), mov r2 r6, const r3 (.ofNat whTmpB)]) (.call wfProd),
    wCall3 wfXor3 whTmpE whTmpB whTmpE,
    wCall2 wfEq3 whTmpE whClaim,
    -- Absorb phase1Evals (192B), store yg0 at r7, yg1 at r7 + 24 (appended right after rg -> whRg == u0!)
    .seq (.ops [mov r1 r6, movi r2 192]) (.call wfTake),
    .seq (.ops [mov r1 r7, const r2 (.ofNat whDigest)]) (.call wfCopy3),
    .call wfStep,
    .seq (.ops [mov r1 r7, addi r1 24, const r2 (.ofNat whDigest)]) (.call wfCopy3),
    -- Compute cV0 = mleEvalPoly [vW, vA, vB, vC] [yg0, yg1] -> whCV0
    .seq (.ops [mov r1 r6, mov r2 r6, addi r2 24, const r3 (.ofNat whTmpA)]) (.call wfXor3),
    .seq (.ops [mov r1 r7, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpB)]) (.call wfProd),
    .seq (.ops [mov r1 r6, const r2 (.ofNat whTmpB), const r3 (.ofNat whTmpE)]) (.call wfXor3),
    .seq (.ops [mov r1 r6, addi r1 48, mov r2 r6, addi r2 72, const r3 (.ofNat whTmpA)]) (.call wfXor3),
    .seq (.ops [mov r1 r7, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpB)]) (.call wfProd),
    .seq (.ops [mov r1 r6, addi r1 48, const r2 (.ofNat whTmpB), const r3 (.ofNat whTmpF)]) (.call wfXor3),
    wCall3 wfXor3 whTmpE whTmpF whTmpA,
    .seq (.ops [mov r1 r7, addi r1 24, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpB)]) (.call wfProd),
    wCall3 wfXor3 whTmpE whTmpB whCV0,
    -- Compute cSg0 = mleEvalPoly [gK, gS, gQA, gQC] [yg0, yg1] -> whCSg0
    .seq (.ops [mov r1 r6, addi r1 96, mov r2 r6, addi r2 120, const r3 (.ofNat whTmpA)]) (.call wfXor3),
    .seq (.ops [mov r1 r7, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpB)]) (.call wfProd),
    .seq (.ops [mov r1 r6, addi r1 96, const r2 (.ofNat whTmpB), const r3 (.ofNat whTmpE)]) (.call wfXor3),
    .seq (.ops [mov r1 r6, addi r1 144, mov r2 r6, addi r2 168, const r3 (.ofNat whTmpA)]) (.call wfXor3),
    .seq (.ops [mov r1 r7, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpB)]) (.call wfProd),
    .seq (.ops [mov r1 r6, addi r1 144, const r2 (.ofNat whTmpB), const r3 (.ofNat whTmpF)]) (.call wfXor3),
    wCall3 wfXor3 whTmpE whTmpF whTmpA,
    .seq (.ops [mov r1 r7, addi r1 24, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpB)]) (.call wfProd),
    wCall3 wfXor3 whTmpE whTmpB whCSg0]

  -- Phase 2: (m - 1) deg-4 rounds + quotient-tree check + bp + cQ1, cV1, cSp1, cQ2
  let phase2 : Code := .all [
    -- Squeeze (m - 1) tauTree coords into whTauTree
    .ops (ldHeap r8 whCfgM ++ [addi r8 (-1), const r9 (.ofNat whTauTree)]),
    .loop (.all [
      .call wfStep,
      .seq (.ops [mov r1 r9, const r2 (.ofNat whDigest)]) (.call wfCopy3),
      .ops [addi r9 24, addi r8 (-1)]])
      ⟨.ne, r8, .imm 0⟩,
    .call wfStep, wCall2 wfCopy3 whAlphaInt whDigest,
    -- Set whClaim := 0
    .ops [const r1 (.ofNat whClaim), movi r0 0, st64 r1 0 r0, st64 r1 8 r0, st64 r1 16 r0],
    -- Loop (m - 1) deg-4 rounds, storing xp into whXp
    .ops (ldHeap r8 whCfgM ++ [addi r8 (-1)] ++ ldHeap r6 whOffP2Rounds ++
      [const r0 (.ofNat wPayloadStart), add r6 r0, const r7 (.ofNat whXp)]),
    .loop (.all [
      .seq (.ops [mov r1 r6, movi r2 96]) (.call wfTake),
      .seq (.ops [mov r1 r7, const r2 (.ofNat whDigest)]) (.call wfCopy3),
      .seq (.ops [mov r1 r6, mov r2 r7]) (.call wfDeg4Step),
      .ops [addi r6 96, addi r7 24, addi r8 (-1)]])
      ⟨.ne, r8, .imm 0⟩,
    -- r6 now points to payloadStart + offP2Evals: [qHi, qLo, q0, q1, v0, v1, sp0, sp1]
    -- r7 now points to whXp + 24*(m - 1) (where bp will ALSO be copied so whXp == u2!)
    -- Compute id0 = sum_{j=0..m-2} xp[j] * (1 << (j + 1)) -> whId0; id1 = id0 ^ 1 -> whId1
    .ops [const r1 (.ofNat whId0), movi r0 0, st64 r1 0 r0, st64 r1 8 r0, st64 r1 16 r0],
    .ops (ldHeap r8 whCfgM ++ [addi r8 (-1), const r9 (.ofNat whXp), movi r0 2, st64 fp (-8) r0]),
    .loop (.all [
      .ops [const r1 (.ofNat whTmpA), ld64 r0 fp (-8), st64 r1 0 r0, movi r2 0, st64 r1 8 r2, st64 r1 16 r2, lsh r0 1, st64 fp (-8) r0],
      .seq (.ops [mov r1 r9, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpB)]) (.call wfProd),
      wCall3 wfXor3 whId0 whTmpB whId0,
      .ops [addi r9 24, addi r8 (-1)]])
      ⟨.ne, r8, .imm 0⟩,
    wCall3 wfXor3 whId0 whOne whId1,
    -- l0 = v0 + beta*id0 + gamma -> whTmpE; l1 = v1 + beta*id1 + gamma -> whTmpF
    wCall3 wfProd whBeta whId0 whTmpA,
    wCall3 wfXor3 whTmpA whGamma whTmpA,
    .seq (.ops [mov r1 r6, addi r1 96, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpE)]) (.call wfXor3),
    wCall3 wfProd whBeta whId1 whTmpA,
    wCall3 wfXor3 whTmpA whGamma whTmpA,
    .seq (.ops [mov r1 r6, addi r1 120, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpF)]) (.call wfXor3),
    -- l0 * l1 -> whEq0 (scratch)
    wCall3 wfProd whTmpE whTmpF whEq0,
    -- r0 = v0 + beta*sp0 + gamma -> whTmpE; r1 = v1 + beta*sp1 + gamma -> whTmpF
    .seq (.ops [const r1 (.ofNat whBeta), mov r2 r6, addi r2 144, const r3 (.ofNat whTmpA)]) (.call wfProd),
    wCall3 wfXor3 whTmpA whGamma whTmpA,
    .seq (.ops [mov r1 r6, addi r1 96, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpE)]) (.call wfXor3),
    .seq (.ops [const r1 (.ofNat whBeta), mov r2 r6, addi r2 168, const r3 (.ofNat whTmpA)]) (.call wfProd),
    wCall3 wfXor3 whTmpA whGamma whTmpA,
    .seq (.ops [mov r1 r6, addi r1 120, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpF)]) (.call wfXor3),
    -- qHi * r0 * r1 + l0 * l1 -> whTmpE
    wCall3 wfProd whTmpE whTmpF whTmpA,
    .seq (.ops [mov r1 r6, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpB)]) (.call wfProd),
    wCall3 wfXor3 whTmpB whEq0 whTmpE,
    -- intDef = qLo + q0 * q1 -> whTmpF
    .seq (.ops [mov r1 r6, addi r1 48, mov r2 r6, addi r2 72, const r3 (.ofNat whTmpA)]) (.call wfProd),
    .seq (.ops [mov r1 r6, addi r1 24, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpF)]) (.call wfXor3),
    -- leafDef + alphaInt * intDef -> whTmpE
    wCall3 wfProd whAlphaInt whTmpF whTmpA,
    wCall3 wfXor3 whTmpE whTmpA whTmpE,
    -- eqTree = eqPolyEval(whTauTree, whXp, m - 1) -> whEq0; require eqTree * whTmpE == whClaim
    .seq (.ops ([const r1 (.ofNat whTauTree), const r2 (.ofNat whXp)] ++ ldHeap r3 whCfgM ++ [addi r3 (-1), const r4 (.ofNat whEq0)])) (.call wfEqPoly),
    wCall3 wfProd whEq0 whTmpE whTmpF,
    wCall2 wfEq3 whTmpF whClaim,
    -- Absorb phase2Evals (192B), copy bp to whBp, whU1 (prefix of u1), AND r7 (suffix of u2!)
    .seq (.ops [mov r1 r6, movi r2 192]) (.call wfTake),
    wCall2 wfCopy3 whBp whDigest,
    wCall2 wfCopy3 whU1 whDigest,
    .seq (.ops [mov r1 r7, const r2 (.ofNat whDigest)]) (.call wfCopy3),
    -- cQ1 = q0 + bp*(q0 + q1), cV1 = v0 + bp*(v0 + v1), cSp1 = sp0 + bp*(sp0 + sp1), cQ2 = qLo + bp*(qLo + qHi)
    .seq (.ops [mov r1 r6, addi r1 48, mov r2 r6, addi r2 72, const r3 (.ofNat whTmpA)]) (.call wfXor3),
    wCall3 wfProd whBp whTmpA whTmpB,
    .seq (.ops [mov r1 r6, addi r1 48, const r2 (.ofNat whTmpB), const r3 (.ofNat whCQ1)]) (.call wfXor3),
    .seq (.ops [mov r1 r6, addi r1 96, mov r2 r6, addi r2 120, const r3 (.ofNat whTmpA)]) (.call wfXor3),
    wCall3 wfProd whBp whTmpA whTmpB,
    .seq (.ops [mov r1 r6, addi r1 96, const r2 (.ofNat whTmpB), const r3 (.ofNat whCV1)]) (.call wfXor3),
    .seq (.ops [mov r1 r6, addi r1 144, mov r2 r6, addi r2 168, const r3 (.ofNat whTmpA)]) (.call wfXor3),
    wCall3 wfProd whBp whTmpA whTmpB,
    .seq (.ops [mov r1 r6, addi r1 144, const r2 (.ofNat whTmpB), const r3 (.ofNat whCSp1)]) (.call wfXor3),
    .seq (.ops [mov r1 r6, addi r1 24, mov r2 r6, const r3 (.ofNat whTmpA)]) (.call wfXor3),
    wCall3 wfProd whBp whTmpA whTmpB,
    .seq (.ops [mov r1 r6, addi r1 24, const r2 (.ofNat whTmpB), const r3 (.ofNat whCQ2)]) (.call wfXor3)]

  -- Phase 3: m deg-2 rounds + 7-claim opening batch check + rhoPcs
  let phase3 : Code := .all [
    .call wfStep, wCall2 wfCopy3 whMu whDigest,
    .call wfStep, wCall2 wfCopy3 whLam whDigest,
    -- initClaim3 = cSp1 + lam*(cSg0 + lam*((cV0 + mu*cV1) + lam*(cQ1 + mu*(cQ2 + mu*1))))
    wCall3 wfXor3 whCQ2 whMu whTmpA,
    wCall3 wfProd whMu whTmpA whTmpB,
    wCall3 wfXor3 whCQ1 whTmpB whTmpE,       -- qClaim
    wCall3 wfProd whMu whCV1 whTmpA,
    wCall3 wfXor3 whCV0 whTmpA whTmpF,       -- vClaim
    wCall3 wfProd whLam whTmpE whTmpA,
    wCall3 wfXor3 whTmpF whTmpA whTmpE,
    wCall3 wfProd whLam whTmpE whTmpA,
    wCall3 wfXor3 whCSg0 whTmpA whTmpE,
    wCall3 wfProd whLam whTmpE whTmpA,
    wCall3 wfXor3 whCSp1 whTmpA whClaim,
    -- Loop m deg-2 rounds into whZStar
    .ops (ldHeap r8 whCfgM ++ ldHeap r6 whOffP3Rounds ++
      [const r0 (.ofNat wPayloadStart), add r6 r0, const r7 (.ofNat whZStar)]),
    .loop (.all [
      .seq (.ops [mov r1 r6, movi r2 48]) (.call wfTake),
      .seq (.ops [mov r1 r7, const r2 (.ofNat whDigest)]) (.call wfCopy3),
      .seq (.ops [mov r1 r6, mov r2 r7]) (.call wfDeg2Step),
      .ops [addi r6 48, addi r7 24, addi r8 (-1)]])
      ⟨.ne, r8, .imm 0⟩,
    -- r6 now points to payloadStart + offP3Evals: [eSp, eSg, eV, eQ]
    .seq (.ops ([const r1 (.ofNat whRg), const r2 (.ofNat whZStar)] ++ ldHeap r3 whCfgM ++ [const r4 (.ofNat whEq0)])) (.call wfEqPoly),
    .seq (.ops ([const r1 (.ofNat whU1), const r2 (.ofNat whZStar)] ++ ldHeap r3 whCfgM ++ [const r4 (.ofNat whEq1)])) (.call wfEqPoly),
    .seq (.ops ([const r1 (.ofNat whXp), const r2 (.ofNat whZStar)] ++ ldHeap r3 whCfgM ++ [const r4 (.ofNat whEq2)])) (.call wfEqPoly),
    -- eq3 = zStar[0] * prod_{j=1..m-1}(1 + zStar[j]) -> whEq3
    wCall2 wfCopy3 whEq3 whZStar,
    .ops (ldHeap r8 whCfgM ++ [addi r8 (-1), const r9 (.ofNat (whZStar + 24))]),
    .loop (.all [
      .seq (.ops [const r1 (.ofNat whOne), mov r2 r9, const r3 (.ofNat whTmpA)]) (.call wfXor3),
      wCall3 wfProd whEq3 whTmpA whEq3,
      .ops [addi r9 24, addi r8 (-1)]])
      ⟨.ne, r8, .imm 0⟩,
    -- wQ * eQ -> whTmpE
    wCall3 wfProd whMu whEq3 whTmpA,
    wCall3 wfXor3 whEq2 whTmpA whTmpA,
    wCall3 wfProd whMu whTmpA whTmpB,
    wCall3 wfXor3 whEq1 whTmpB whTmpA,
    .seq (.ops [const r1 (.ofNat whTmpA), mov r2 r6, addi r2 72, const r3 (.ofNat whTmpE)]) (.call wfProd),
    -- wV * eV -> whTmpF; combine lam * whTmpE + whTmpF -> whTmpE
    wCall3 wfProd whMu whEq1 whTmpA,
    wCall3 wfXor3 whEq0 whTmpA whTmpA,
    .seq (.ops [const r1 (.ofNat whTmpA), mov r2 r6, addi r2 48, const r3 (.ofNat whTmpF)]) (.call wfProd),
    wCall3 wfProd whLam whTmpE whTmpA,
    wCall3 wfXor3 whTmpF whTmpA whTmpE,
    -- wSg * eSg -> whTmpF; combine lam * whTmpE + whTmpF -> whTmpE
    .seq (.ops [const r1 (.ofNat whEq0), mov r2 r6, addi r2 24, const r3 (.ofNat whTmpF)]) (.call wfProd),
    wCall3 wfProd whLam whTmpE whTmpA,
    wCall3 wfXor3 whTmpF whTmpA whTmpE,
    -- wSp * eSp -> whTmpF; combine lam * whTmpE + whTmpF -> whTmpE; require == whClaim
    .seq (.ops [const r1 (.ofNat whEq1), mov r2 r6, const r3 (.ofNat whTmpF)]) (.call wfProd),
    wCall3 wfProd whLam whTmpE whTmpA,
    wCall3 wfXor3 whTmpF whTmpA whTmpE,
    wCall2 wfEq3 whTmpE whClaim,
    -- Absorb phase3Evals (96B) -> rhoPcs
    .seq (.ops [mov r1 r6, movi r2 96]) (.call wfTake),
    wCall2 wfCopy3 whRhoPcs whDigest,
    -- initClaim4 = eSp + rho*(eSg + rho*(eV + rho*eQ)) -> whClaim
    .seq (.ops [const r1 (.ofNat whRhoPcs), mov r2 r6, addi r2 72, const r3 (.ofNat whTmpA)]) (.call wfProd),
    .seq (.ops [mov r1 r6, addi r1 48, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpE)]) (.call wfXor3),
    wCall3 wfProd whRhoPcs whTmpE whTmpA,
    .seq (.ops [mov r1 r6, addi r1 24, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpE)]) (.call wfXor3),
    wCall3 wfProd whRhoPcs whTmpE whTmpA,
    .seq (.ops [mov r1 r6, const r2 (.ofNat whTmpA), const r3 (.ofNat whClaim)]) (.call wfXor3)]

  -- Phase 4: m lockstep BaseFold deg-2 rounds + finalH check + querySeed
  let phase4 : Code := .all [
    .ops (ldHeap r6 whOffP4Rounds ++
      [const r0 (.ofNat wPayloadStart), add r6 r0,
       const r7 (.ofNat whRBf), movi r8 0] ++ ldHeap r9 whCfgM),
    .loop (.all [
      .seq (.ops [mov r1 r6, movi r2 48]) (.call wfTake),
      .seq (.ops [mov r1 r7, const r2 (.ofNat whDigest)]) (.call wfCopy3),
      .seq (.ops [mov r1 r6, mov r2 r7]) (.call wfDeg2Step),
      .ops [addi r6 48, addi r7 24],
      -- If j & 1 == 1 && j + 1 < m: absorb 32B bfRoot
      .ops [mov r0 r8, andi r0 1],
      .unless ⟨.eq, r0, .imm 0⟩ <|
        .seq (.ops [mov r0 r8, addi r0 1]) <|
        .unless ⟨.ge, r0, .reg r9⟩ (.all [
          .seq (.ops [mov r1 r6, movi r2 32]) (.call wfTake),
          .ops [addi r6 32]]),
      .ops [addi r8 1]])
      ⟨.lt, r8, .reg r9⟩,
    -- r6 now points to payloadStart + offFinalH (24B)
    .seq (.ops [const r1 (.ofNat whFinalH), mov r2 r6]) (.call wfCopy3),
    .seq (.ops ([const r1 (.ofNat whZStar), const r2 (.ofNat whRBf)] ++ ldHeap r3 whCfgM ++ [const r4 (.ofNat whEq0)])) (.call wfEqPoly),
    wCall3 wfProd whEq0 whFinalH whTmpA,
    wCall2 wfEq3 whTmpA whClaim,
    -- Absorb finalH (24B) -> whDigest == querySeed
    .seq (.ops [mov r1 r6, movi r2 24]) (.call wfTake)]

  .all [phase0, phase1, phase2, phase3, phase4]

/-! ## Zero-Mul SHA-256-Only Continuation Replay (`wfReplayTranscript`) -/

def wReplayTranscriptF : Code :=
  let stepLoop (countExpr : List Insn) : Code :=
    .seq (.ops countExpr) <|
    .unless ⟨.eq, r8, .imm 0⟩ <| .loop (.all [.call wfStep, .ops [addi r8 (-1)]]) ⟨.ne, r8, .imm 0⟩
  let takeLoop (countExpr : List Insn) (stride : Int32) : Code :=
    .seq (.ops countExpr) <|
    .unless ⟨.eq, r8, .imm 0⟩ <| .loop (.all [
      .seq (.ops [mov r1 r6, movi r2 stride]) (.call wfTake),
      .ops [addi r6 stride, addi r8 (-1)]])
      ⟨.ne, r8, .imm 0⟩
  .all [
    .seq (.ops [const r1 (.ofNat whDigest), const r2 (.ofNat whKeyId), movi r3 32]) wMemcpy,
    wCall2 wfTake wPayloadStart offWQuotRoot,
    .call wfStep, .call wfStep,
    wCall2 wfTake (wPayloadStart + offWQuotRoot) 32,
    stepLoop (ldHeap r8 whCfgK ++ [addi r8 1]),
    .ops [const r6 (.ofNat (wPayloadStart + offWP1Rounds))],
    takeLoop (ldHeap r8 whCfgK) 72,
    .seq (.ops [mov r1 r6, movi r2 192]) (.call wfTake),
    .ops [addi r6 192],
    .call wfStep,
    stepLoop (ldHeap r8 whCfgM),
    takeLoop (ldHeap r8 whCfgM ++ [addi r8 (-1)]) 96,
    .seq (.ops [mov r1 r6, movi r2 192]) (.call wfTake),
    .ops [addi r6 192],
    .call wfStep, .call wfStep,
    takeLoop (ldHeap r8 whCfgM) 48,
    .seq (.ops [mov r1 r6, movi r2 96]) (.call wfTake),
    .ops [addi r6 96],
    -- Save rhoPcs and pre-cook into whCookedRho (160B) ONCE for the entire crank!
    wCall2 wfCopy3 whRhoPcs whDigest,
    wCall2 wfCook whRhoPcs whCookedRho,
    -- Phase 4 rounds: populate whRBf and whBfRootAddrs
    .ops ([const r7 (.ofNat whRBf), movi r8 0] ++ ldHeap r9 whCfgM ++
      [const r0 (.ofNat whBfRootAddrs), st64 fp (-8) r0]),
    .loop (.all [
      .seq (.ops [mov r1 r6, movi r2 48]) (.call wfTake),
      .seq (.ops [mov r1 r7, const r2 (.ofNat whDigest)]) (.call wfCopy3),
      .ops [addi r6 48, addi r7 24, mov r0 r8, andi r0 1],
      .unless ⟨.eq, r0, .imm 0⟩ <|
        .seq (.ops [mov r0 r8, addi r0 1]) <|
        .unless ⟨.ge, r0, .reg r9⟩ (.all [
          .ops [ld64 r1 fp (-8), st64 r1 0 r6, addi r1 8, st64 fp (-8) r1],
          .seq (.ops [mov r1 r6, movi r2 32]) (.call wfTake),
          .ops [addi r6 32]]),
      .ops [addi r8 1]])
      ⟨.lt, r8, .reg r9⟩,
    -- Copy finalH from r6 (payloadStart + offFinalH)
    .seq (.ops [const r1 (.ofNat whFinalH), mov r2 r6]) (.call wfCopy3)]

/-! ## Single-Query Combined BaseFold Cascade Verifier (`wfVerifyOneQuery`) -/

/-- `wfVerifyOneQuery`: `r1 = qPtr` -> steps `whDigest`, extracts `idx0 = w0 & ((1 << (m + 2)) - 1)`,
verifies Stage-0 `(structRoot0, witRoot0, quotRoot0)`, linearly combines with pre-cooked `whCookedRho`,
folds all `numFold2` 2-var stages + optional odd-`m` 1-var tail stage, and requires `whPrevFold == whFinalH`. -/
def wVerifyOneQueryF : Code :=
  -- Stack layout:
  --   fp - 8 : sPtr (structLeaf)
  --   fp - 16: wPtr (witLeaf)
  --   fp - 24: qPtr (quotLeaf)
  --   fp - 32: h0 = m + 2
  --   fp - 40: t (current stage index)
  --   fp - 48: numFold2
  --   fp - 56: curSub (0..3 or 0..1)
  let stage0Check : Code := .all [
    .ops [st64 fp (-8) r1],
    .call wfStep,
    -- Compute h0 = m + 2, idx0 = w0 & ((1 << h0) - 1) -> r7
    .ops (ldHeap r0 whCfgM ++ [addi r0 2, st64 fp (-32) r0,
      movi r2 1, .alu64Reg .lsh r2 r0, addi r2 (-1),
      const r3 (.ofNat whDigest), ld64 r7 r3 0, and r7 r2]),
    -- 1. Structure leaf (192B) + h0 siblings -> verify against offWStructRoot
    .ops [ld64 r6 fp (-8)],
    .seq (.ops [
      const r1 (.ofNat whSlices), st64 r1 0 r6, movi r2 192, st64 r1 8 r2,
      movi r2 1, const r3 (.ofNat whNodeBuf)]) wSha256,
    .seq (.ops [mov r1 r7, mov r2 r6, addi r2 192, ld64 r3 fp (-32), const r4 (.ofNat whNodeBuf)]) (.call wfPath),
    wCall2 wfEq32 whNodeBuf (wPayloadStart + offWStructRoot),
    -- 2. Witness leaf (96B) + h0 siblings -> verify against offWWitRoot
    .ops [ld64 r0 fp (-32), lsh r0 5, addi r6 192, add r6 r0, st64 fp (-16) r6],
    .seq (.ops [
      const r1 (.ofNat whSlices), st64 r1 0 r6, movi r2 96, st64 r1 8 r2,
      movi r2 1, const r3 (.ofNat whNodeBuf)]) wSha256,
    .seq (.ops [mov r1 r7, mov r2 r6, addi r2 96, ld64 r3 fp (-32), const r4 (.ofNat whNodeBuf)]) (.call wfPath),
    wCall2 wfEq32 whNodeBuf (wPayloadStart + offWWitRoot),
    -- 3. Quotient leaf (96B) + h0 siblings -> verify against offWQuotRoot
    .ops [ld64 r0 fp (-32), lsh r0 5, addi r6 96, add r6 r0, st64 fp (-24) r6],
    .seq (.ops [
      const r1 (.ofNat whSlices), st64 r1 0 r6, movi r2 96, st64 r1 8 r2,
      movi r2 1, const r3 (.ofNat whNodeBuf)]) wSha256,
    .seq (.ops [mov r1 r7, mov r2 r6, addi r2 96, ld64 r3 fp (-32), const r4 (.ofNat whNodeBuf)]) (.call wfPath),
    wCall2 wfEq32 whNodeBuf (wPayloadStart + offWQuotRoot),
    -- Advance r6 past quot siblings -> restOff
    .ops [ld64 r0 fp (-32), lsh r0 5, addi r6 96, add r6 r0],
    -- 4. Linear combine 4 elements using pre-cooked whCookedRho:
    --    e_i = sp_i + rho*(sg_i + rho*(v_i + rho*q_i)) -> whCombQuad + 24*i
    .all ((List.range 4).map fun i =>
      let o := Int32.ofNat (24 * i)
      let osg := Int32.ofNat (96 + 24 * i)
      .all [
        .seq (.ops [const r1 (.ofNat whCookedRho), ld64 r2 fp (-24), addi r2 o, const r3 (.ofNat whTmpA)]) (.call wfMul),
        .seq (.ops [ld64 r1 fp (-16), addi r1 o, const r2 (.ofNat whTmpA), const r3 (.ofNat whTmpA)]) (.call wfXor3),
        wCall3 wfMul whCookedRho whTmpA whTmpB,
        .seq (.ops [ld64 r1 fp (-8), addi r1 osg, const r2 (.ofNat whTmpB), const r3 (.ofNat whTmpB)]) (.call wfXor3),
        wCall3 wfMul whCookedRho whTmpB whTmpA,
        .seq (.ops [ld64 r1 fp (-8), addi r1 o, const r2 (.ofNat whTmpA), const r3 (.ofNat (whCombQuad + 24 * i))]) (.call wfXor3)]),
    -- 5. Fold Stage 0 (t = 0) -> whPrevFold; next sub = idx0 & 3, idx = idx0 >> 2
    .seq (.ops [movi r1 0, mov r2 r7, const r3 (.ofNat whRBf), const r4 (.ofNat whCombQuad)]) (.call wfFold2),
    wCall2 wfCopy3 whPrevFold whFold2Out,
    .ops [mov r0 r7, andi r0 3, st64 fp (-56) r0, rsh r7 2]]

  -- Loop combined stages t = 1 .. numFold2 - 1 (r6 = curPtr, r7 = curIdx, r8 = bfRootPtr, r9 = rBfPtr)
  let restFold2Loop : Code := .all [
    .ops (ldHeap r0 whCfgNumFold2 ++ [st64 fp (-48) r0, movi r0 1, st64 fp (-40) r0,
      const r8 (.ofNat whBfRootAddrs), const r9 (.ofNat (whRBf + 48))]),
    .loop (.all [
      -- Check link: *(curPtr + 24*curSub) == whPrevFold
      .ops [ld64 r0 fp (-56), mov r1 r0, lsh r1 4, lsh r0 3, add r1 r0, add r1 r6, const r2 (.ofNat whPrevFold)],
      .call wfEq3,
      -- Leaf hash (96B) -> whNodeBuf
      .seq (.ops [
        const r1 (.ofNat whSlices), st64 r1 0 r6, movi r2 96, st64 r1 8 r2,
        movi r2 1, const r3 (.ofNat whNodeBuf)]) wSha256,
      -- Climb h = h0 - 2*t levels
      .seq (.ops [
        ld64 r3 fp (-32), ld64 r0 fp (-40), lsh r0 1, .alu64Reg .sub r3 r0,
        mov r1 r7, mov r2 r6, addi r2 96, const r4 (.ofNat whNodeBuf)]) (.call wfPath),
      .seq (.ops [const r1 (.ofNat whNodeBuf), ld64 r2 r8 0]) (.call wfEq32),
      -- Fold 2 vars at stage t
      .seq (.ops [ld64 r1 fp (-40), mov r2 r7, mov r3 r9, mov r4 r6]) (.call wfFold2),
      wCall2 wfCopy3 whPrevFold whFold2Out,
      -- Advance curPtr += 96 + 32*(h0 - 2*t), r8 += 8, r9 += 48, t += 1
      .ops [
        ld64 r3 fp (-32), ld64 r0 fp (-40), lsh r0 1, .alu64Reg .sub r3 r0,
        lsh r3 5, addi r3 96, add r6 r3,
        addi r8 8, addi r9 48,
        ld64 r0 fp (-40), addi r0 1, st64 fp (-40) r0,
        ld64 r1 fp (-48)],
      -- Transition idx/sub: if next t < numFold2 then div4/mod4 else div2/mod2!
      .ite ⟨.lt, r0, .reg r1⟩
        (.ops [mov r2 r7, andi r2 3, st64 fp (-56) r2, rsh r7 2])
        (.ops [mov r2 r7, andi r2 1, st64 fp (-56) r2, rsh r7 1])])
      ⟨.lt, r0, .reg r1⟩]

  -- Optional odd-m 1-var tail stage (height = 4, 48B leaf)
  let tailStageCheck : Code :=
    .seq (.ops (ldHeap r0 whCfgHasTail1)) <|
    .unless ⟨.eq, r0, .imm 0⟩ (.all [
      .ops [ld64 r0 fp (-56), mov r1 r6],
      .unless ⟨.eq, r0, .imm 0⟩ (.ops [addi r1 24]),
      .seq (.ops [const r2 (.ofNat whPrevFold)]) (.call wfEq3),
      .seq (.ops [
        const r1 (.ofNat whSlices), st64 r1 0 r6, movi r2 48, st64 r1 8 r2,
        movi r2 1, const r3 (.ofNat whNodeBuf)]) wSha256,
      .seq (.ops [mov r1 r7, mov r2 r6, addi r2 48, movi r3 4, const r4 (.ofNat whNodeBuf)]) (.call wfPath),
      .seq (.ops [const r1 (.ofNat whNodeBuf), ld64 r2 r8 0]) (.call wfEq32),
      .seq (.ops (ldHeap r1 whCfgM ++ [addi r1 (-1), mov r2 r7, mov r3 r9, mov r4 r6])) (.call wfFold1),
      wCall2 wfCopy3 whPrevFold whFold1Out])

  .all [stage0Check, restFold2Loop, tailStageCheck, wCall2 wfEq3 whPrevFold whFinalH]

/-! ## Entrypoint: Account Parsing, Parameterized Multi-Crank State Machine & Close (`2`) -/

def wMainCode : Code :=
  let four (f : Nat → Code) : Code := .all ((List.range 4).map f)
  let calledOff : Int16 := -8
  let stateDataOff : Int16 := -16
  let curBatchOff : Int16 := -24
  let acctOff (i : Nat) : Int16 := -56 + 8 * wi16 i
  let signer (a : Reg) : Code := .seq (.ops [wld8 r0 a 1]) (wRequire ⟨.eq, r0, .imm 1⟩)
  let writable (a : Reg) : Code := .seq (.ops [wld8 r0 a 2]) (wRequire ⟨.eq, r0, .imm 1⟩)

  let parseInput : Code := .all [
    .ops [const r9 (.ofNat wInputBase), ld64 r6 r9 0],
    wRequire ⟨.gt, r6, .imm 1⟩,
    wRequire ⟨.lt, r6, .imm 4⟩,
    .ops [mov r7 r6, addi r9 8, mov r8 fp, addi r8 (-56)],
    .loop (.all [
      .ops [wld8 r0 r9 0, mov r1 r9],
      .unless ⟨.ne, r0, .imm 255⟩ (.ops [
        ld64 r2 r9 80, addi r2 7, andi r2 (-8), add r9 r2, addi r9 (88 + 10240 + 8)]),
      .unless ⟨.eq, r0, .imm 255⟩ (.ops [
        addi r9 8, lsh r0 3, mov r1 fp, add r1 r0, ld64 r1 r1 (acctOff 0)]),
      .ops [st64 r8 0 r1, addi r8 8, addi r7 (-1)]])
      ⟨.ne, r7, .imm 0⟩,
    .ops [mov r8 r9, ld64 r3 r8 0],
    wRequire ⟨.gt, r3, .imm 0⟩,
    wRequire ⟨.lt, r3, .imm 65536⟩,
    .ops [wld8 r7 r8 8],
    .ops [ld64 r9 fp (acctOff 1), ld64 r1 fp (acctOff 0)],
    wRequire ⟨.ne, r9, .reg r1⟩,
    writable r9,
    .ops [mov r4 r8, addi r4 8, add r4 r3, addi r9 88],
    four (fun i => .seq (.ops [ld64 r0 r9 (wi16 (8 * i) - 48), ld64 r1 r4 (wi16 (8 * i))])
      (wRequire ⟨.eq, r0, .reg r1⟩)),
    .unless ⟨.ge, r7, .imm (Int32.ofNat SolanaLift.LastProof.opStageOpen)⟩ (.all [
      wRequire ⟨.eq, r3, .imm 1⟩,
      wRequire ⟨.gt, r7, .imm 0⟩,
      wRequire ⟨.lt, r7, .imm 4⟩,
      .ops [ld64 r0 r9 (-8)],
      wRequire ⟨.eq, r0, .imm (Int32.ofNat stateAccountBytes)⟩]),
    .unless ⟨.lt, r7, .imm (Int32.ofNat SolanaLift.LastProof.opStageOpen)⟩
      (wRequire ⟨.lt, r7, .imm (Int32.ofNat (SolanaLift.LastProof.opStageClose + 1))⟩),
    .ops [st64 fp calledOff r7, st64 fp stateDataOff r9]]

  let closeBranch : Code := .unless ⟨.ne, r7, .imm 2⟩ (.all [
    wRequire ⟨.eq, r6, .imm 3⟩,
    .ops [ld64 r0 r9 0], wRequire ⟨.ne, r0, .imm 0⟩, wRequire ⟨.lt, r0, .imm 256⟩,
    .ops [ld64 r2 fp (acctOff 0)], signer r2,
    four (fun i => .seq (.ops [ld64 r0 r2 (wi16 (8 + 8 * i)), ld64 r1 r9 (wi16 (104 + 8 * i))])
      (wRequire ⟨.eq, r0, .reg r1⟩)),
    .ops [ld64 r3 fp (acctOff 2), mov r0 r9, addi r0 (-88)],
    wRequire ⟨.ne, r3, .reg r0⟩, writable r3,
    .ops [ld64 r0 r3 72, ld64 r1 r9 (-16), add r0 r1, st64 r3 72 r0,
          movi r0 0, st64 r9 (-16) r0,
          mov r1 r9, movi r2 0, movi r3 (Int32.ofNat stateAccountBytes)],
    wMemset])

  -- Verify non-duplicate acct 0 at wAcct0Base and parse/validate WiredConfig + MOSDESC1 + hKeyId + hHeaderSha
  let checkProofCfg : Code := .all [
    .ops [ld64 r1 fp (acctOff 0), const r2 (.ofNat wAcct0Base)],
    wRequire ⟨.eq, r1, .reg r2⟩,
    .call wfParseCfg]

  -- Crank 0 (`callByte == 1`): 3 accounts, status == 0 -> status = 3, verifies ALL 4 algebraic phases
  let crank0Branch : Code := .unless ⟨.ne, r7, .imm 1⟩ (.all [
    wRequire ⟨.eq, r6, .imm 3⟩,
    .ops [ld64 r2 fp (acctOff 2)], signer r2,
    .ops [ld64 r9 fp stateDataOff, ld64 r0 r9 0], wRequire ⟨.eq, r0, .imm 0⟩,
    .call wfReplayAlgebra,
    .ops [ld64 r9 fp stateDataOff, ld64 r1 fp (acctOff 0), ld64 r2 fp (acctOff 2)],
    four (fun i => .ops [
      const r3 (.ofNat whKeyId), ld64 r0 r3 (wi16 (8 * i)), st64 r9 (wi16 (8 + 8 * i)) r0,
      ld64 r0 r1 (wi16 (8 + 8 * i)), st64 r9 (wi16 (40 + 8 * i)) r0,
      const r3 (.ofNat whHeaderSha), ld64 r0 r3 (wi16 (8 * i)), st64 r9 (wi16 (72 + 8 * i)) r0,
      ld64 r0 r2 (wi16 (8 + 8 * i)), st64 r9 (wi16 (104 + 8 * i)) r0]),
    .seq (.ops [ld64 r1 fp stateDataOff, addi r1 136, const r2 (.ofNat wPayloadStart), movi r3 (Int32.ofNat frameBytes)]) wMemcpy,
    .seq (.ops [ld64 r1 fp stateDataOff, addi r1 392, const r2 (.ofNat whDigest), movi r3 32]) wMemcpy,
    .seq (.ops [ld64 r1 fp stateDataOff, addi r1 424, movi r2 0, movi r3 24]) wMemset,
    .ops [ld64 r9 fp stateDataOff, movi r0 3, st64 r9 0 r0]])

  -- Query Cranks (`callByte == 3`): 2 accounts, status ∈ [3 .. 2 + numQueryCranks], batchIdx = status - 3
  let crankQueryBranch : Code := .unless ⟨.ne, r7, .imm 3⟩ (.all [
    wRequire ⟨.eq, r6, .imm 2⟩,
    .ops ([ld64 r9 fp stateDataOff, ld64 r0 r9 0] ++ ldHeap r1 whCfgCranks ++ [addi r1 3]),
    wRequire ⟨.ge, r0, .imm 3⟩,
    wRequire ⟨.lt, r0, .reg r1⟩,
    .ops [addi r0 (-3), st64 fp curBatchOff r0],
    -- Verify pinned proof_acct, hHeaderSha, and hKeyId
    .ops [ld64 r2 fp (acctOff 0)],
    four (fun i => .seq (.ops [ld64 r0 r2 (wi16 (8 + 8 * i)), ld64 r1 r9 (wi16 (40 + 8 * i))])
      (wRequire ⟨.eq, r0, .reg r1⟩)),
    four (fun i => .seq (.ops [const r3 (.ofNat whHeaderSha), ld64 r0 r3 (wi16 (8 * i)), ld64 r1 r9 (wi16 (72 + 8 * i))])
      (wRequire ⟨.eq, r0, .reg r1⟩)),
    four (fun i => .seq (.ops [const r3 (.ofNat whKeyId), ld64 r0 r3 (wi16 (8 * i)), ld64 r1 r9 (wi16 (8 + 8 * i))])
      (wRequire ⟨.eq, r0, .reg r1⟩)),
    -- Zero-mul SHA-256-only transcript replay to populate whCookedRho, whRBf, whBfRootAddrs, whFinalH
    .call wfReplayTranscript,
    -- Restore running query digest from state[392..424) into whDigest
    .seq (.ops [const r1 (.ofNat whDigest), ld64 r2 fp stateDataOff, addi r2 392, movi r3 32]) wMemcpy,
    -- Check SHA-256(batchSlice) == payloadStart + offBatches + 32 * batchIdx
    .ops (
      [ld64 r6 fp curBatchOff] ++ ldHeap r0 whBatchBytes ++ [.alu64Reg .mul r6 r0] ++
      ldHeap r1 whHeaderBytes ++ [add r6 r1, const r2 (.ofNat wPayloadStart), add r6 r2,
      ld64 r7 fp curBatchOff, lsh r7 5] ++ ldHeap r1 whOffBatches ++ [add r7 r1, add r7 r2]),
    .seq (.ops ([const r1 (.ofNat whSlices), st64 r1 0 r6] ++ ldHeap r0 whBatchBytes ++
      [st64 r1 8 r0, movi r2 1, const r3 (.ofNat whBatchSha)])) wSha256,
    .seq (.ops [const r1 (.ofNat whBatchSha), mov r2 r7]) (.call wfEq32),
    -- Loop crankQueries queries starting at r6
    .ops (ldHeap r8 whCfgQPerCrank ++ ldHeap r9 whQueryBytes),
    .loop (.all [
      .seq (.ops [mov r1 r6]) (.call wfVerifyOneQuery),
      .ops [add r6 r9, addi r8 (-1)]])
      ⟨.ne, r8, .imm 0⟩,
    -- Advance status: if batchIdx + 1 < numQueryCranks, stash whDigest & status := batchIdx + 4;
    -- otherwise FINAL CRANK: copy frame, zero 56 guard bytes [392..448), write status := 2!
    .ops ([ld64 r6 fp curBatchOff, addi r6 1] ++ ldHeap r7 whCfgCranks),
    .ite ⟨.lt, r6, .reg r7⟩
      (.all [
        .seq (.ops [ld64 r1 fp stateDataOff, addi r1 392, const r2 (.ofNat whDigest), movi r3 32]) wMemcpy,
        .ops [mov r0 r6, addi r0 3, ld64 r9 fp stateDataOff, st64 r9 0 r0]])
      (.all [
        .seq (.ops [ld64 r1 fp stateDataOff, addi r1 136, const r2 (.ofNat wPayloadStart), movi r3 (Int32.ofNat frameBytes)]) wMemcpy,
        .seq (.ops [ld64 r1 fp stateDataOff, addi r1 392, movi r2 0, movi r3 56]) wMemset,
        .ops [ld64 r9 fp stateDataOff, movi r0 2, st64 r9 0 r0]])])

  .seq parseInput <|
  .seq closeBranch <|
  .seq (SolanaLift.LastProof.stageDispatch (acctOff 0) (acctOff 2)) <|
  .unless ⟨.eq, r7, .imm 2⟩ <|
  .seq checkProofCfg <|
  .all [
    .seq (.ops [ld64 r7 fp calledOff]) crank0Branch,
    .seq (.ops [ld64 r7 fp calledOff]) crankQueryBranch]

/-- Complete 23-function table of the Direct Lean sBPF v3 Sparse-Wired `GF(2^192)` `MosaicPCS` Verifier. -/
def wiredFunctions : List Code :=
  [ .seq wMainCode (.ops [movi r0 0]),
    Tower.cook,
    Tower.mul,
    Tower.prod wfCook wfMul,
    wXor3F,
    wCopy3F,
    wEq3F,
    wEq32F,
    wTakeF,
    wStepF,
    wPathF,
    wTwiddle20F,
    wFold1F,
    wFold2F,
    wDeg2StepF,
    wDeg3StepF,
    wDeg4StepF,
    wEqPolyF,
    wEvalFramePubF,
    wParseCfgF,
    wReplayAlgebraF,
    wReplayTranscriptF,
    wVerifyOneQueryF ]

/-- Assemble `wired_decider.so` with `wiredRodata` (`401,376 + 2,560 = 403,936` bytes) once
`Tower.tablesCheck Tower.tables` passes and trjitt's sBPF v3 loader and verifier read back the exact program. -/
def wiredBuild : Except String Assembled :=
  if Tower.tablesCheck Tower.tables then
    assemble wiredFunctions wiredRodata
  else
    .error "Tower.tables failed tablesCheck"

/-! ## Machine & Assembly Verification Theorems -/

/-- Every function of `wiredFunctions` (`23` functions) has valid registers, short jumps, and
described instructions (`Code.ok && Code.short && Code.described`). -/
theorem wired_functions_checked :
    wiredFunctions.all SolanaLift.LastProof.codeChecked = true := by
  decide +kernel

/-- The entry function of `wiredFunctions` has no early `.ret` / `.guard`. -/
theorem wired_entry_straight :
    (Code.seq wMainCode (.ops [movi r0 0])).straight = true := by
  decide +kernel

theorem wired_functions_ok : wiredFunctions.all Code.ok = true :=
  List.all_eq_true.mpr fun c hc => by
    have h := List.all_eq_true.mp wired_functions_checked c hc
    simp only [SolanaLift.LastProof.codeChecked, Bool.and_eq_true] at h
    exact h.1.1

theorem wired_functions_short : wiredFunctions.all Code.short = true :=
  List.all_eq_true.mpr fun c hc => by
    have h := List.all_eq_true.mp wired_functions_checked c hc
    simp only [SolanaLift.LastProof.codeChecked, Bool.and_eq_true] at h
    exact h.1.2

theorem wired_functions_described : wiredFunctions.all Code.described = true :=
  List.all_eq_true.mpr fun c hc => by
    have h := List.all_eq_true.mp wired_functions_checked c hc
    simp only [SolanaLift.LastProof.codeChecked, Bool.and_eq_true] at h
    exact h.2

private theorem tablesOk_append_prefix (t tail : ByteArray)
    (hc : Tower.tablesCheck t = true) {g : GuestMem} (F : Flat g)
    (e : g.rodata.data = ByteArray.mk (t.data ++ tail.data)) :
    Tower.TablesOk (memOf g).byte := by
  have hSz : t.size = 401376 := by
    simp only [Tower.tablesCheck, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1.1.1.1.1.1
  exact Tower.tablesCheck_sound hc fun a ha => by
    have hLtData : a.toNat < t.data.size := by rwa [← ByteArray.size, hSz]
    have hRoLt : a.toNat < g.rodata.data.size := by
      rw [e]; change a.toNat < (t.data ++ tail.data).size
      rw [Array.size_append]; omega
    rw [Tower.memOf_ro F a hRoLt, e]
    simp only [ByteArray.get!]
    rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD,
        Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
        Array.getElem?_append_left hLtData]

/-- **Assembly Soundness (`wired_build_is`)**: whenever `wiredBuild = .ok out`, trjitt's loader and
verifier checked `out.prog` as `wiredFunctions` with `wiredRodata` in `.rodata`, establishing
`Tower.TablesOk (memOf g).byte` on any `Flat` guest memory. -/
theorem wired_build_is {out : Assembled} (h : wiredBuild = .ok out) :
    Is out.prog wiredFunctions ∧ out.image.rodata.data = wiredRodata.data ∧
    ∀ g : GuestMem, Flat g → g.rodata.data = wiredRodata → Tower.TablesOk (memOf g).byte := by
  unfold wiredBuild at h
  split at h
  · rename_i hc
    obtain ⟨hi, hr⟩ := assemble_is h wired_functions_ok wired_functions_short
    exact ⟨hi, hr, fun g F e => tablesOk_append_prefix Tower.tables twTableBytes hc F e⟩
  · cases h

/-- **Machine Back-Translation (`wired_accepts_exec`)**: any successful execution of the assembled
`wired_decider.so` ELF under `Refine.asmHandler` from `pc = 0, frames = #[]` induces an `Exec` of
`wMainCode` consuming within `vm.cu` compute units and ending with `memOf v.mem = t.mem`. -/
theorem wired_accepts_exec {out : Assembled} (hb : wiredBuild = .ok out)
    {s : St} {vm v : VmState} (R : VRel vm s) (hpc : vm.pc = 0) (hfr : vm.frames = #[])
    {k : Nat} (h : runFuel out.prog (Refine.asmHandler (.ofProgram out.prog)) k vm = .halt .ok v) :
    ∃ d n t, Exec wiredFunctions d wMainCode s n t ∧
      ((n + 1 : Nat) : Int) ≤ vm.cu.toInt ∧ VRel v (t.set r0 0) ∧ memOf v.mem = t.mem := by
  obtain ⟨P, -, -⟩ := wired_build_is hb
  have hf : wiredFunctions[0]? = some (.seq wMainCode (.ops [movi r0 0])) := rfl
  obtain ⟨d, n', t', X, hcu, Rv, -⟩ :=
    Is.accepts_exec P wired_functions_described hf wired_entry_straight R hpc hfr h
  obtain ⟨t, n1, n2, X1, X2, rfl⟩ := SolanaLift.LastProof.exec_seq X
  obtain ⟨-, ht'⟩ := SolanaLift.LastProof.exec_ops X2 (fun _ e => by cases e)
  have hrun : run [movi r0 0] t = t.set r0 0 := rfl
  rw [hrun] at ht'
  subst ht'
  refine ⟨d, n1, t, X1, by omega, Rv, Rv.mem⟩

/-- Direct instantiation of `Tower.prod_exec` on `wiredFunctions`. -/
theorem wired_prod_exec (d : Nat) (s : St) (P : Tower.ProdPre s) :
    ∃ n t, Exec wiredFunctions (d + 1) (Tower.prod wfCook wfMul) s n t ∧ n ≤ 787 ∧
      val3At t.mem.byte (s.reg r3) =
        Dsig.Piop.CommRingOps.mul (val3At s.mem.byte (s.reg r1)) (val3At s.mem.byte (s.reg r2)) ∧
      t.mem.rd = s.mem.rd ∧ t.mem.wr = s.mem.wr ∧
      (∀ x, ¬ (x - (s.reg fp - 160) < 160) → ¬ (x - (s.reg fp + 4040) < 56) → ¬ (x - s.reg r3 < 24) →
        t.mem.byte x = s.mem.byte x) ∧
      t.reg fp = s.reg fp :=
  Tower.prod_exec wiredFunctions d wfCook wfMul rfl rfl s P

#assert_std_axioms
  wired_functions_checked
  wired_entry_straight
  wired_functions_ok
  wired_functions_short
  wired_functions_described
  wired_build_is
  wired_accepts_exec
  wired_prod_exec

end SolanaLift.Decider.Wired
