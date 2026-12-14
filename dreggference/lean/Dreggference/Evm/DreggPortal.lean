-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Elab
import Dreggference.Evm.DreggFiVaultHelpers

/-!
# Single-Source Universal `Anchorcall` & `Powercall` Membrane Portal (`Dreggference.Evm.DreggPortal`)

Authors `DreggPortal.bin` (`IDreggPortal`) single-source in Lean 4 structured `EvmDsl` (zero `.sol`,
zero `solc`), refined directly against `emberian/jaune` via `evmCompile_sound_jaune`:

1. **Downcall (`executeAnchorcall`):** Lair -> EVM canonical 4-verb frame (`read_roots`,
   `burn_nullifiers` under one portal-wide global namespace, `emit_commits` + `da_payload_root`,
   `host_io` token outflow + public PTLC signal digest) verified against pinned `vkKernel` via
   `proofVerifier.verifyReceipt` (`0x8000` proof cap supporting full `PikkuFoldVerifier` envelopes!).
   The frame's `read_roots` must be the roots the portal has pinned (`stateRoot`,
   `eternalGapRoot`, `mortalWheelRoot`, at the current era), and an anchorcall never writes them.
1b. **Spine rotation (`rotateSpineTip`):** the only way the pinned roots move. The portal reads
   the roots it holds, packs them with the next ones under `DRG/SPINE/ROTATE/v1`, and stores the
   next roots only after the kernel proof of that statement verifies, so a rotation proved from
   any other roots does not verify here.
2. **Synchronous Upcall (`powercallConsumePort`):** External Solidity contract -> DreggOS atomic
   single-use consumption of a verified `.zolean`, `pqtlsn`, `UniformBlindVC`, or `IssuerHook` port,
   returning its canonical `48 B` (`bytes32`, `bytes16`) `DRGLINK/BUS/v1` digest!
3. **Asynchronous Upcall (`powercallSendAsync` -> `SoonId`, `fulfillPowercall`, `refundExpiredPowercall`):**
   Escrows attached ETH, mints an outbound `48 B` `DRGLINK/BUS/v1` request port + mortal wheel era
   binding, enforces Zoe-offer-safe `minReturnFloor` on `fulfillPowercall`, and refunds expired
   unfulfilled requests cleanly via `refundExpiredPowercall`!
-/

namespace Dreggference.Evm

set_option autoImplicit false

open EvmDsl Elab

/-! ## 1. Persistent (`SSTORE`) & EIP-1153 Transient (`TSTORE`) Layout -/

def pSlotInit            : Nat := 0
def pSlotPortalId        : Nat := 1
def pSlotPortalScope     : Nat := 2
def pSlotProofVerifier   : Nat := 3
def pSlotVkKernel        : Nat := 4
def pSlotCurrentEra      : Nat := 5
def pSlotStateRoot       : Nat := 6
def pSlotEternalGapRoot  : Nat := 7
def pSlotMortalWheelRoot : Nat := 8
def pSlotNextSoonId      : Nat := 9
def pSlotEthReserve      : Nat := 10

def pMapNullifiers       : Nat := 100
def pMapConsumedPorts    : Nat := 101
def pMapPtlcSignals      : Nat := 102
def pMapEmittedCommits   : Nat := 103

-- `asyncPowercalls[soonId]` fields (`200..209`)
def pMapPcCaller         : Nat := 200
def pMapPcTarget         : Nat := 201
def pMapPcAttached       : Nat := 202
def pMapPcMinReturn      : Nat := 203
def pMapPcExpiryEra      : Nat := 204
def pMapPcCallback       : Nat := 205
def pMapPcReqPortLo      : Nat := 206
def pMapPcReqPortHi      : Nat := 207
def pMapPcStatus         : Nat := 208 -- 0=NONE, 1=PENDING, 2=FULFILLED, 3=REFUNDED
def pMapPcWheelSlotCount : Nat := 209 -- 64-slot clock-wheel bucket occupancy counter (`expiryEra & 63`)

def pTSlotMutex          : Nat := 1

def pRequireInit : EvmStmt :=
  require (eEq (eSload (pushNat pSlotInit)) (pushNat 1)) "InvalidConfig()"

def pRequireNonPayable : EvmStmt :=
  require (eIsZero eCallvalue) "TransferFailed()"

/-! ## 2. Internal `0 -> 0` Subroutines (`_portalVerifyProof`, `_portalSendEth`) -/

def pFnIdxVerifyProof : Nat := 0
def pFnIdxSendEth     : Nat := 1

/-- `fn[0] = _portalVerifyProof`: `var 32 = vkDigest, var 33 = statementsRoot, var 34 = proofCdLenOff`
    -> `var 47 = 1` iff `proofVerifier.verifyReceipt(vk, stmts, proof)` returned `true`.
    Supports full `0x8000` (`32,768 B`) proof envelopes (`PikkuFoldVerifier` & `KeccakReceiptVerifier`)
    with return buffer at `0x0f00` strictly disjoint from `0x1000..0x9084`! -/
def pFnVerifyProof : EvmFn := {
  name := "_portalVerifyProof"
  body := seqList [
    require (eLe (eAdd (getVar 34) (pushNat 32)) eCalldataSize) "InvalidProof()",
    setVar 37 (eCalldataLoad (getVar 34)),
    require
      (eAnd (eLe (getVar 37) (pushNat vaultMaxProofBytes))
        (eLe (eAdd (eAdd (getVar 34) (pushNat 32)) (getVar 37)) eCalldataSize))
      "InvalidProof()",
    mstore (pushNat 0x1000) (pushWord (abiSelectorLeftWord "verifyReceipt(bytes32,bytes32,bytes)")),
    mstore (pushNat 0x1004) (getVar 32),
    mstore (pushNat 0x1024) (getVar 33),
    mstore (pushNat 0x1044) (pushNat 96),
    mstore (pushNat 0x1064) (getVar 37),
    mstore (eAdd (pushNat 0x1084) (getVar 37)) (pushNat 0),
    calldataCopy (pushNat 0x1084) (eAdd (getVar 34) (pushNat 32)) (getVar 37),
    setVar 38 (eAdd (pushNat 132) (eMul (pushNat 32) (eDiv (eAdd (getVar 37) (pushNat 31)) (pushNat 32)))),
    mstore (pushNat vaultProofRetBuf) (pushNat 0),
    setVar 39 (eStaticCall eGas (eSload (pushNat pSlotProofVerifier)) (pushNat 0x1000) (getVar 38) (pushNat vaultProofRetBuf) (pushNat 32)),
    setVar 47
      (eAnd (getVar 39)
        (eAnd (eGe eReturndataSize (pushNat 32)) (eEq (eMload (pushNat vaultProofRetBuf)) (pushNat 1))))
  ]
}

/-- `fn[1] = _portalSendEth`: `var 32 = to, var 33 = amount`. -/
def pFnSendEth : EvmFn := {
  name := "_portalSendEth"
  body := seqList [
    setVar 37 (eCall eGas (getVar 32) (getVar 33) (pushNat 0x1000) (pushNat 0) (pushNat vaultProofRetBuf) (pushNat 0)),
    require (getVar 37) "TransferFailed()"
  ]
}

/-! ## 3. Contract Entrypoints (`initialize`, `depositPortalEth`, `rotateSpineTip`, `executeAnchorcall`, `powercall*`) -/

/-- `initialize(bytes32 portalId, address proofVerifier, bytes32 vkKernel, uint64 startEra)` -/
evm_fn portalInitialize := {
  raw! pRequireNonPayable;
  require_calldata_min! 132;
  require! eIsZero (eSload (pushNat pSlotInit)) else revert "InvalidConfig()";
  let_var portalId := cd[pushNat 4];
  let_abi_u160 verifier @ 36;
  let_var vkKernel := cd[pushNat 68];
  let_abi_u64 startEra @ 100;
  when!
    (eOr (eIsZero portalId)
      (eOr (eIsZero verifier)
        (eOr (eIsZero vkKernel)
          (eOr (eIsZero startEra)
            (eNe (eShr eChainId (pushNat 64)) (pushNat 0)))))) => {
    revert! "InvalidConfig()";
  }
  let_var scope := keccak_pack[
    ascii: "DRGPORTAL/EVM/SCOPE/v1",
    u64:   eChainId,
    addr:  eAddress,
    b32:   portalId
  ];
  sstore[pushNat pSlotInit]          := pushNat 1;
  sstore[pushNat pSlotPortalId]      := portalId;
  sstore[pushNat pSlotPortalScope]   := scope;
  sstore[pushNat pSlotProofVerifier] := verifier;
  sstore[pushNat pSlotVkKernel]      := vkKernel;
  sstore[pushNat pSlotCurrentEra]    := startEra;
  stop!;
}

/-- `depositPortalEth()` — fund anchor ETH reserve for `Anchorcall` `HOST_IO` outflows. -/
evm_fn portalDepositEth := {
  raw! pRequireInit;
  with_tmutex! pTSlotMutex, "FlashLockAlreadyOpen()" => {
    require! eAnd (eNe eCallvalue (pushNat 0)) (eIsZero (eShr eCallvalue (pushNat 128))) else revert "ZeroAmount()";
    let_var nextRes := eAdd (eSload (pushNat pSlotEthReserve)) eCallvalue;
    require! eIsZero (eShr nextRes (pushNat 128)) else revert "ZeroAmount()";
    sstore[pushNat pSlotEthReserve] := nextRes;
    emit_event! "PortalReserveDeposited(address,uint128)" [eCaller] [eCallvalue];
  }
  stop!;
}

/-- `rotateSpineTip(uint64,bytes32,bytes32,bytes32,bytes32,bytes32,uint128,bytes)` — move the
    pinned roots by one kernel-proved spine step. Static head (`7` words at calldata `4..227`),
    then the offset of `bytes proof`:
    - `+0`: `nextEra` (`uint64`), `+32`: `nextStateRoot`, `+64`: `nextGapRoot`,
      `+96`: `nextWheelRoot`, `+128`: `batchDaRoot`, `+160`: `outboxRoot`,
      `+192`: `reserveDelta` (`uint128`), `+224`: relative offset to `bytes proof`.

    The previous roots are never taken from the caller: they are `SLOAD`ed and packed into the
    statement with the next ones, so a proof is good for one starting point. `nextEra` may not go
    back and `nextStateRoot` may not be zero. `batchDaRoot`, `outboxRoot` and `reserveDelta` are
    attested by the proof and published in the event; this contract applies none of them. The
    statement's domain tag keeps a rotation proof and an anchorcall proof under `vkKernel` apart. -/
evm_fn portalRotateSpineTip := {
  raw! pRequireInit;
  raw! pRequireNonPayable;
  with_tmutex! pTSlotMutex, "FlashLockAlreadyOpen()" => {
    require_calldata_min! 292;
    let_abi_u64 nextEra    @ 4;
    let_var nextStateRoot  := cd[pushNat 36];
    let_var nextGapRoot    := cd[pushNat 68];
    let_var nextWheelRoot  := cd[pushNat 100];
    let_var batchDaRoot    := cd[pushNat 132];
    let_var outboxRoot     := cd[pushNat 164];
    let_abi_u128 reserveDelta @ 196;
    let_var proofRelOff    := cd[pushNat 228];
    require!
      (eAnd (eGe proofRelOff (pushNat 256))
        (eAnd (eLe proofRelOff (pushNat 0x100000))
          (eLe (eAdd (pushNat 36) proofRelOff) eCalldataSize)))
      else revert "InvalidTerms()";
    require! eNe nextStateRoot (pushNat 0) else revert "InvalidTerms()";
    let_var prevEra       := sload[pushNat pSlotCurrentEra];
    let_var prevStateRoot := sload[pushNat pSlotStateRoot];
    let_var prevGapRoot   := sload[pushNat pSlotEternalGapRoot];
    let_var prevWheelRoot := sload[pushNat pSlotMortalWheelRoot];
    require! eGe nextEra prevEra else revert "OrderExpired()";
    let_var vkKernel := sload[pushNat pSlotVkKernel];
    let_var rotateStmt := keccak_pack[
      ascii: "DRG/SPINE/ROTATE/v1",
      b32:   sload[pushNat pSlotPortalScope],
      b32:   vkKernel,
      u64:   prevEra,
      b32:   prevStateRoot,
      b32:   prevGapRoot,
      b32:   prevWheelRoot,
      u64:   nextEra,
      b32:   nextStateRoot,
      b32:   nextGapRoot,
      b32:   nextWheelRoot,
      b32:   batchDaRoot,
      b32:   outboxRoot,
      u128:  reserveDelta
    ];
    let_sub! ok := pFnIdxVerifyProof (vkKernel, rotateStmt, eAdd (pushNat 4) proofRelOff);
    require! ok else revert "InvalidProof()";

    sstore[pushNat pSlotCurrentEra]      := nextEra;
    sstore[pushNat pSlotStateRoot]       := nextStateRoot;
    sstore[pushNat pSlotEternalGapRoot]  := nextGapRoot;
    sstore[pushNat pSlotMortalWheelRoot] := nextWheelRoot;
    emit_event! "SpineTipRotated(uint64,bytes32,bytes32,uint64,bytes32,bytes32,uint128)"
      [nextEra, prevStateRoot, nextStateRoot]
      [prevEra, batchDaRoot, outboxRoot, reserveDelta];
  }
  stop!;
}

/-- `executeAnchorcall(AnchorcallFrameEvm,bytes)` — Canonical 4-verb Lair -> EVM downcall!
    The frame's `stateRoot`, `era`, `eternalGapRoot` and `mortalWheelRoot` must equal the roots
    and era the portal has pinned (`rotateSpineTip` is what moves them); the statement packs the
    pinned values, and the call writes none of them.
    Static tuple `AnchorcallFrameEvm` (`11` words = `352 B` at calldata `4..355`):
    - `+0`:   `stateRoot` (`bytes32`)
    - `+32`:  `era` (`uint64`)
    - `+64`:  `eternalGapRoot` (`bytes32`)
    - `+96`:  `mortalWheelRoot` (`bytes32`)
    - `+128`: `nullifier` (`bytes32`)
    - `+160`: `nullifierExpiryEra` (`uint64`, `0` = Eternal, `>0` = Mortal)
    - `+192`: `emitCommit` (`bytes32`)
    - `+224`: `daPayloadRoot` (`bytes32`)
    - `+256`: `ptlcSignalDigest` (`bytes32`)
    - `+288`: `recipient` (`address`)
    - `+320`: `ethOutAmount` (`uint128`)
    - `+352`: relative offset to `bytes proof`. -/
evm_fn portalExecuteAnchorcall := {
  raw! pRequireInit;
  raw! pRequireNonPayable;
  with_tmutex! pTSlotMutex, "FlashLockAlreadyOpen()" => {
    require_calldata_min! 420;
    let_var stateRoot    := cd[pushNat 4];
    let_abi_u64 era      @ 36;
    let_var gapRoot      := cd[pushNat 68];
    let_var wheelRoot    := cd[pushNat 100];
    let_var nullifier    := cd[pushNat 132];
    let_abi_u64 nfExpiry @ 164;
    let_var emitCommit   := cd[pushNat 196];
    let_var daRoot       := cd[pushNat 228];
    let_var ptlcSignal   := cd[pushNat 260];
    let_abi_u160 recip   @ 292;
    let_abi_u128 ethOut  @ 324;
    let_var proofRelOff  := cd[pushNat 356];
    require!
      (eAnd (eGe proofRelOff (pushNat 384))
        (eAnd (eLe proofRelOff (pushNat 0x100000))
          (eLe (eAdd (pushNat 36) proofRelOff) eCalldataSize)))
      else revert "InvalidTerms()";
    require! eAnd (eNe stateRoot (pushNat 0)) (eNe nullifier (pushNat 0)) else revert "ZeroNullifier()";
    let_var curEra       := sload[pushNat pSlotCurrentEra];
    let_var curStateRoot := sload[pushNat pSlotStateRoot];
    let_var curGapRoot   := sload[pushNat pSlotEternalGapRoot];
    let_var curWheelRoot := sload[pushNat pSlotMortalWheelRoot];
    require!
      (eAnd (eEq era curEra)
        (eAnd (eEq stateRoot curStateRoot)
          (eAnd (eEq gapRoot curGapRoot) (eEq wheelRoot curWheelRoot))))
      else revert "SpineRootMismatch()";
    when! eNe nfExpiry (pushNat 0) => {
      require! eGe nfExpiry era else revert "OrderExpired()";
    }
    -- Global cross-namespace nullifier uniqueness (`W5_04 #02`)!
    require! eIsZero (eSloadMap nullifier pMapNullifiers) else revert "NullifierAlreadySpent()";
    let_var vkKernel := sload[pushNat pSlotVkKernel];
    let_var stmtRoot := keccak_pack[
      ascii: "DRG/ANCHORCALL/EVM/v1",
      b32:   sload[pushNat pSlotPortalScope],
      b32:   vkKernel,
      b32:   curStateRoot,
      u64:   curEra,
      b32:   curGapRoot,
      b32:   curWheelRoot,
      b32:   nullifier,
      u64:   nfExpiry,
      b32:   emitCommit,
      b32:   daRoot,
      b32:   ptlcSignal,
      addr:  recip,
      u128:  ethOut
    ];
    let_sub! ok := pFnIdxVerifyProof (vkKernel, stmtRoot, eAdd (pushNat 4) proofRelOff);
    require! ok else revert "InvalidProof()";

    sstore_map[pMapNullifiers, nullifier] := pushNat 1;
    when! eNe emitCommit (pushNat 0) => {
      sstore_map[pMapEmittedCommits, emitCommit] := pushNat 1;
    }
    when! eNe ptlcSignal (pushNat 0) => {
      sstore_map[pMapPtlcSignals, ptlcSignal] := pushNat 1;
    }
    when! eNe ethOut (pushNat 0) => {
      require! eNe recip (pushNat 0) else revert "InvalidTerms()";
      let_var curRes := sload[pushNat pSlotEthReserve];
      require! eGe curRes ethOut else revert "InsufficientVaultLiability()";
      sstore[pushNat pSlotEthReserve] := eSub curRes ethOut;
      call_sub! pFnIdxSendEth (recip, ethOut);
    }
    emit_event! "AnchorcallExecuted(bytes32,bytes32,bytes32,bytes32,uint128)"
      [stateRoot, nullifier, emitCommit]
      [ptlcSignal, ethOut];
  }
  stop!;
}

/-- **Synchronous Upcall (`powercallConsumePort`):**
    `powercallConsumePort(bytes32 classOrBookId, bytes32 expectedPublicCtxHash, bytes32 portDigestLo, bytes16 portDigestHi, bytes proof) returns (bytes32, bytes16)`
    Atomically verifies and consumes a single-use verified `.zolean`, `pqtlsn`, `UniformBlindVC`,
    or `IssuerHook` port in the same transaction, returning its `48 B` `DRGLINK/BUS/v1` digest! -/
evm_fn portalPowercallConsumePort := {
  raw! pRequireInit;
  raw! pRequireNonPayable;
  let_var outLo := pushNat 0;
  let_var outHi := pushNat 0;
  with_tmutex! pTSlotMutex, "FlashLockAlreadyOpen()" => {
    require_calldata_min! 196;
    let_var classId := cd[pushNat 4];
    let_var ctxHash := cd[pushNat 36];
    let_var digLo   := cd[pushNat 68];
    let_abi_b16 digHi @ 100;
    let_var proofRelOff := cd[pushNat 132];
    require!
      (eAnd (eGe proofRelOff (pushNat 160))
        (eAnd (eLe proofRelOff (pushNat 0x100000))
          (eLe (eAdd (pushNat 36) proofRelOff) eCalldataSize)))
      else revert "InvalidTerms()";
    require!
      (eAnd (eNe classId (pushNat 0))
        (eAnd (eNe ctxHash (pushNat 0))
          (eOr (eNe digLo (pushNat 0)) (eNe digHi (pushNat 0)))))
      else revert "InvalidTerms()";
    let_var portKey := keccak_pack[
      ascii: "DRG/POWERCALL/PORT/v1",
      b32:   sload[pushNat pSlotPortalScope],
      b32:   classId,
      b32:   ctxHash,
      b32:   digLo,
      b16:   digHi
    ];
    require! eIsZero (eSloadMap portKey pMapConsumedPorts) else revert "NullifierAlreadySpent()";
    let_sub! ok := pFnIdxVerifyProof (classId, portKey, eAdd (pushNat 4) proofRelOff);
    require! ok else revert "InvalidProof()";
    sstore_map[pMapConsumedPorts, portKey] := pushNat 1;
    outLo := digLo;
    outHi := digHi;
    emit_event! "PowercallPortConsumed(bytes32,bytes32,bytes32,bytes16)"
      [classId, ctxHash]
      [digLo, digHi];
  }
  return_words! [outLo, outHi];
}

/-- **Asynchronous Upcall (`powercallSendAsync` -> `(SoonId, reqPortLo, reqPortHi)`):**
    `powercallSendAsync(bytes32 targetCellOrClass, bytes32 methodTag, bytes32 payloadHash, uint128 minReturnFloor, uint64 expiryEra, address callbackTarget) payable returns (uint64, bytes32, bytes16)`
    Escrows `msg.value`, mints a `48 B` `DRGLINK/BUS/v1` request port, schedules a mortal
    `ClockWheel` bucket entry at `expiryEra & 63`, and returns `(soonId, reqPortLo, reqPortHi)`. -/
evm_fn portalPowercallSendAsync := {
  raw! pRequireInit;
  let_var outSoon := pushNat 0;
  let_var outLo   := pushNat 0;
  let_var outHi   := pushNat 0;
  with_tmutex! pTSlotMutex, "FlashLockAlreadyOpen()" => {
    require_calldata_min! 196;
    let_var targetId   := cd[pushNat 4];
    let_var methodTag  := cd[pushNat 36];
    let_var payloadH   := cd[pushNat 68];
    let_abi_u128 floor @ 100;
    let_abi_u64 expEra @ 132;
    let_abi_u160 cb    @ 164;
    require!
      (eAnd (eNe targetId (pushNat 0))
        (eAnd (eNe methodTag (pushNat 0))
          (eAnd (eNe cb (pushNat 0))
            (eIsZero (eShr eCallvalue (pushNat 128))))))
      else revert "InvalidTerms()";
    let_var curEra := sload[pushNat pSlotCurrentEra];
    require! eGt expEra curEra else revert "OrderExpired()";
    let_var soonId := eAdd (eSload (pushNat pSlotNextSoonId)) (pushNat 1);
    require! eIsZero (eShr soonId (pushNat 64)) else revert "InvalidTerms()";
    let_var reqLo := keccak_pack[
      ascii: "DRG/POWERCALL/REQ/LO/v1",
      b32:   sload[pushNat pSlotPortalScope],
      u64:   soonId,
      addr:  eCaller,
      b32:   targetId,
      b32:   methodTag,
      b32:   payloadH,
      u128:  eCallvalue,
      u128:  floor,
      u64:   expEra,
      addr:  cb
    ];
    let_var reqHiRaw := keccak_pack[
      ascii: "DRG/POWERCALL/REQ/HI/v1",
      b32:   reqLo,
      u64:   soonId
    ];
    let_var reqHi := eShl (eShr reqHiRaw (pushNat 128)) (pushNat 128);
    sstore[pushNat pSlotNextSoonId]         := soonId;
    sstore_map[pMapPcCaller, soonId]        := eCaller;
    sstore_map[pMapPcTarget, soonId]        := targetId;
    sstore_map[pMapPcAttached, soonId]      := eCallvalue;
    sstore_map[pMapPcMinReturn, soonId]     := floor;
    sstore_map[pMapPcExpiryEra, soonId]     := expEra;
    sstore_map[pMapPcCallback, soonId]      := cb;
    sstore_map[pMapPcReqPortLo, soonId]     := reqLo;
    sstore_map[pMapPcReqPortHi, soonId]     := reqHi;
    sstore_map[pMapPcStatus, soonId]        := pushNat 1; -- PENDING
    let_var wheelSlot := eAnd expEra (pushNat 63);
    sstore_map[pMapPcWheelSlotCount, wheelSlot] := eAdd (eSloadMap wheelSlot pMapPcWheelSlotCount) (pushNat 1);
    outSoon := soonId;
    outLo   := reqLo;
    outHi   := reqHi;
    emit_event! "PowercallAsyncSent(uint64,address,bytes32,bytes32,uint128,uint128,uint64)"
      [soonId, eCaller, targetId]
      [methodTag, eCallvalue, floor, expEra];
  }
  return_words! [outSoon, outLo, outHi];
}

/-- **Zoe-Offer-Safe Callback Fulfillment (`fulfillPowercall`):**
    `fulfillPowercall(uint64 soonId, bytes32 respPortLo, bytes16 respPortHi, bytes proof) payable`
    Delivers `msg.value >= minReturnFloor` to `callbackTarget`, verifies the `vkKernel` proof over
    the `SoonId` + request/response port commitments + delivered amount, and releases the escrowed
    `attachedAmount` to the fulfilling Lair relayer (`msg.sender`)! -/
evm_fn portalFulfillPowercall := {
  raw! pRequireInit;
  with_tmutex! pTSlotMutex, "FlashLockAlreadyOpen()" => {
    require_calldata_min! 164;
    let_abi_u64 soonId @ 4;
    let_var respLo     := cd[pushNat 36];
    let_abi_b16 respHi @ 68;
    let_var proofRelOff := cd[pushNat 100];
    require!
      (eAnd (eGe proofRelOff (pushNat 128))
        (eAnd (eLe proofRelOff (pushNat 0x100000))
          (eLe (eAdd (pushNat 36) proofRelOff) eCalldataSize)))
      else revert "InvalidTerms()";
    require! eOr (eNe respLo (pushNat 0)) (eNe respHi (pushNat 0)) else revert "InvalidTerms()";
    require! eEq (eSloadMap soonId pMapPcStatus) (pushNat 1) else revert "IntentNotOpen()";
    let_var expEra := sload_map[pMapPcExpiryEra, soonId];
    require! eLt (eSload (pushNat pSlotCurrentEra)) expEra else revert "OrderExpired()";
    let_var floor := sload_map[pMapPcMinReturn, soonId];
    require! eAnd (eGe eCallvalue floor) (eIsZero (eShr eCallvalue (pushNat 128)))
      else revert "OfferSafetyFloorViolated()";
    let_var vkKernel := sload[pushNat pSlotVkKernel];
    let_var fulfillStmt := keccak_pack[
      ascii: "DRG/POWERCALL/FULFILL/v1",
      b32:   sload[pushNat pSlotPortalScope],
      u64:   soonId,
      b32:   sload_map[pMapPcReqPortLo, soonId],
      b16:   sload_map[pMapPcReqPortHi, soonId],
      b32:   respLo,
      b16:   respHi,
      u128:  eCallvalue
    ];
    let_sub! ok := pFnIdxVerifyProof (vkKernel, fulfillStmt, eAdd (pushNat 4) proofRelOff);
    require! ok else revert "InvalidProof()";

    let_var cb       := sload_map[pMapPcCallback, soonId];
    let_var attached := sload_map[pMapPcAttached, soonId];
    sstore_map[pMapPcStatus, soonId] := pushNat 2; -- FULFILLED
    let_var wheelSlot := eAnd expEra (pushNat 63);
    let_var cnt := sload_map[pMapPcWheelSlotCount, wheelSlot];
    when! eNe cnt (pushNat 0) => {
      sstore_map[pMapPcWheelSlotCount, wheelSlot] := eSub cnt (pushNat 1);
    }
    when! eNe eCallvalue (pushNat 0) => {
      call_sub! pFnIdxSendEth (cb, eCallvalue);
    }
    when! eNe attached (pushNat 0) => {
      call_sub! pFnIdxSendEth (eCaller, attached);
    }
    emit_event! "PowercallFulfilled(uint64,address,uint128,bytes32,bytes16)"
      [soonId, cb]
      [eCallvalue, respLo, respHi];
  }
  stop!;
}

/-- **ClockWheel Timeout Refund (`refundExpiredPowercall`):**
    `refundExpiredPowercall(uint64 soonId)` — permissionless once `currentEra >= expiryEra`,
    refunding `attachedAmount` strictly back to `caller` and marking status `REFUNDED (3)`! -/
evm_fn portalRefundExpiredPowercall := {
  raw! pRequireInit;
  raw! pRequireNonPayable;
  with_tmutex! pTSlotMutex, "FlashLockAlreadyOpen()" => {
    require_calldata_min! 36;
    let_abi_u64 soonId @ 4;
    require! eEq (eSloadMap soonId pMapPcStatus) (pushNat 1) else revert "IntentNotOpen()";
    let_var expEra := sload_map[pMapPcExpiryEra, soonId];
    require! eGe (eSload (pushNat pSlotCurrentEra)) expEra else revert "IntentNotYetExpired()";
    let_var caller   := sload_map[pMapPcCaller, soonId];
    let_var attached := sload_map[pMapPcAttached, soonId];
    sstore_map[pMapPcStatus, soonId] := pushNat 3; -- REFUNDED
    let_var wheelSlot := eAnd expEra (pushNat 63);
    let_var cnt := sload_map[pMapPcWheelSlotCount, wheelSlot];
    when! eNe cnt (pushNat 0) => {
      sstore_map[pMapPcWheelSlotCount, wheelSlot] := eSub cnt (pushNat 1);
    }
    when! eNe attached (pushNat 0) => {
      call_sub! pFnIdxSendEth (caller, attached);
    }
    emit_event! "PowercallTimedOutRefunded(uint64,address,uint128)"
      [soonId, caller]
      [attached];
  }
  stop!;
}

/-- View routes for `DreggPortal` (`IDreggPortal`). -/
def portalViewRoutes : List (String × EvmStmt) := [
  ("portalScope()", seqList [pRequireNonPayable, returnWords [eSload (pushNat pSlotPortalScope)]]),
  ("vkKernel()", seqList [pRequireNonPayable, returnWords [eSload (pushNat pSlotVkKernel)]]),
  ("currentEra()", seqList [pRequireNonPayable, returnWords [eSload (pushNat pSlotCurrentEra)]]),
  ("stateRoot()", seqList [pRequireNonPayable, returnWords [eSload (pushNat pSlotStateRoot)]]),
  ("eternalGapRoot()", seqList [pRequireNonPayable, returnWords [eSload (pushNat pSlotEternalGapRoot)]]),
  ("mortalWheelRoot()", seqList [pRequireNonPayable, returnWords [eSload (pushNat pSlotMortalWheelRoot)]]),
  ("ethReserve()", seqList [pRequireNonPayable, returnWords [eSload (pushNat pSlotEthReserve)]]),
  ("nextSoonId()", seqList [pRequireNonPayable, returnWords [eSload (pushNat pSlotNextSoonId)]]),
  ("nullifiers(bytes32)", evm_block {
    raw! pRequireNonPayable;
    require_calldata_min! 36;
    return_words! [sload_map[pMapNullifiers, cd[pushNat 4]]];
  }),
  ("ptlcSignals(bytes32)", evm_block {
    raw! pRequireNonPayable;
    require_calldata_min! 36;
    return_words! [sload_map[pMapPtlcSignals, cd[pushNat 4]]];
  }),
  ("powercallStatus(uint64)", evm_block {
    raw! pRequireNonPayable;
    require_calldata_min! 36;
    let_abi_u64 soonId @ 4;
    return_words! [sload_map[pMapPcStatus, soonId]];
  })
]

/-- Single-source structured EVM program for `DreggPortal` (`IDreggPortal`). -/
def dreggPortalProg : EvmProg := {
  fns := #[pFnVerifyProof, pFnSendEth]
  main := selectorDispatch ([
    ("executeAnchorcall((bytes32,uint64,bytes32,bytes32,bytes32,uint64,bytes32,bytes32,bytes32,address,uint128),bytes)",
      portalExecuteAnchorcall),
    ("rotateSpineTip(uint64,bytes32,bytes32,bytes32,bytes32,bytes32,uint128,bytes)",
      portalRotateSpineTip),
    ("powercallConsumePort(bytes32,bytes32,bytes32,bytes16,bytes)",
      portalPowercallConsumePort),
    ("powercallSendAsync(bytes32,bytes32,bytes32,uint128,uint64,address)",
      portalPowercallSendAsync),
    ("fulfillPowercall(uint64,bytes32,bytes16,bytes)",
      portalFulfillPowercall),
    ("refundExpiredPowercall(uint64)",
      portalRefundExpiredPowercall),
    ("depositPortalEth()", portalDepositEth),
    ("initialize(bytes32,address,bytes32,uint64)", portalInitialize)
  ] ++ portalViewRoutes) (revertErr "InvalidConfig()")
}

end Dreggference.Evm
