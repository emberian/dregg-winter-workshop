-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.DreggFiSpineBridgeFaults

/-!
# Single-Source `REVIEW_08`-Hardened `DreggFiSpineBridge` (`Dreggference.Evm.DreggFiSpineBridge`)

Optimistic pure-Keccak spine bridge authored in Lean `EvmDsl` (zero `.sol`, zero `solc`):
- **C-1** chained adjacent-lane fault court (`DreggFiSpineBridgeFaults`): lane leaves carry
  `prev/post` state, fault 3's statements root is derived from the lane leaf, fault 4 appends a
  disclosed leaf from the chained (finalized for lane 0) outbox state.
- **C-2** backing: `assertSpineTip` requires
  `outboxLiability + payoutsTotal + heldChallengeBonds ≤ selfBalance − pendingBond`
  (`pendingBond = msg.value`); payouts are native ETH only.
- **H-2** no permissionless consumption: `verifyCrossChainFillProof` is a non-consuming view; the
  origin vault's escrow status is the only replay guard for cross-chain fills, and
  `finalizeOutboxPayout` pays direct (`intentId = 0`) ETH leaves only.
- **H-3** challenges and answered faults are keyed by `(tipSeq, tipRoot, faultKind, laneIdx)`;
  a cancelled tip's open challenges become stale and refundable, never reusable.
-/

namespace Dreggference.Evm

set_option autoImplicit false

open EvmDsl

/-- `initialize(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,address,uint64,uint128,uint128)`. -/
def bridgeInitialize : EvmStmt :=
  seqList [
    bRequireNonPayable,
    requireCalldataMin 324,
    require (eIsZero (bSl bSlotInit)) "InvalidRules()",
    decodeAbiUintToVar 160 (pushNat 196) 7,
    decodeAbiUintToVar 64  (pushNat 228) 8,
    decodeAbiUintToVar 128 (pushNat 260) 9,
    decodeAbiUintToVar 128 (pushNat 292) 10,
    whenDo (eAny [eIsZero (tipF 0), eIsZero (tipF 1), eIsZero (tipF 5), eIsZero (getVar 7),
                  eIsZero (getVar 8), eIsZero (getVar 9), eIsZero (getVar 10)])
      (revertErr "InvalidRules()"),
    bSs bSlotInit (pushNat 1),
    bSs bSlotSpineId (tipF 0),
    bSs bSlotSpineScope (eKeccakPacked [.ascii "DRGPOOL5/SPINE/SCOPE/v1", .b32 (tipF 0), .b32 (tipF 1)]),
    bSs bSlotProofVerifier (getVar 7),
    bSs bSlotAdmittedVkRoot (tipF 5),
    bSs bSlotChallengeWindow (getVar 8),
    bSs bSlotMinAsserterBond (getVar 9),
    bSs bSlotChallengerBond (getVar 10),
    bSs bSlotFinalizedTipRoot (tipF 1),
    bSs bSlotFinalizedOutboxRoot (tipF 2),
    bSs bSlotFinalizedNftRoot (tipF 3),
    bSs bSlotFinalizedAgentRoot (tipF 4),
    bSs bSlotPendingStatus (pushNat 1),
    whenDo (eNz (tipF 2)) (sstoreMap (tipF 2) bMapFinalizedOutboxRoots (pushNat 1)),
    stopOk
  ]

/-- `assertSpineTip(SpineTipFields)` (payable bond). -/
def bridgeAssertSpineTip : EvmStmt :=
  seqList [
    bRequireInitialized,
    require (eEq (bSl bSlotPendingStatus) (pushNat 1)) "TipAlreadyPending()",
    requireCalldataMin 388,
    .callFn bFnIdxTipRoot,
    setVar 1 (getVar 47),
    require (eEq (tipF 0) (eAdd (bSl bSlotFinalizedHeight) (pushNat 1))) "InvalidTipHeight()",
    require (eAnd (eEq (tipF 1) (bSl bSlotFinalizedTipRoot))
      (eEq (tipF 7) (bSl bSlotFinalizedAgentRoot))) "InvalidPrevTipRoot()",
    require (eAnd (eNz (tipF 11)) (eLe (tipF 11) (pushNat bMaxBatchCount))) "InvalidBatchCount()",
    require (eGe (tipF 10) (bSl bSlotFinalizedOutboxCount)) "InvalidTipRoot()",
    setVar 2 (bSl bSlotMinAsserterBond),
    whenDo (eGt (tipF 9) (getVar 2)) (setVar 2 (tipF 9)),
    require (eGe eCallvalue (getVar 2)) "InsufficientBond()",
    require (eEq (getVar 1) (tipF 2)) "InvalidTipRoot()",
    -- C-2: the tip's payouts must already be backed by free treasury ETH (bond and challenger
    -- bonds excluded): outboxLiability + payoutsTotal + heldChallengeBonds <= selfBalance - bond.
    require
      (eLe (eAdd (eAdd (bSl bSlotOutboxLiability) (tipF 9)) (bSl bSlotHeldChallengeBonds))
        (eSub eSelfBalance eCallvalue))
      "InsufficientLiability()",
    setVar 3 (eAdd eTimestamp (bSl bSlotChallengeWindow)),
    bSs bSlotPendingTipRoot (getVar 1),
    bSs bSlotPendingStatus (pushNat 2),
    bSs bSlotPendingAsserter eCaller,
    bSs bSlotPendingDeadline (getVar 3),
    bSs bSlotPendingAssertedAt eTimestamp,
    bSs bSlotPendingOpen (pushNat 0),
    bSs bSlotPendingBond eCallvalue,
    bSs bSlotTipSeq (eAdd (bSl bSlotTipSeq) (pushNat 1)),
    emitEvent "SpineTipAsserted(uint64,bytes32,bytes32,uint32,uint128,address)"
      [tipF 0, getVar 1, eCaller] [tipF 3, tipF 11, tipF 9],
    stopOk
  ]

/-- `challengeSpineTip(SpineTipFields,uint8,uint16)` (payable challenger bond). -/
def bridgeChallengeSpineTip : EvmStmt :=
  seqList [
    bRequireInitialized,
    requireCalldataMin 452,
    bRequirePendingFields,
    decodeAbiUintToVar 8  (pushNat 388) 2,
    decodeAbiUintToVar 16 (pushNat 420) 3,
    require (eLe eTimestamp (bSl bSlotPendingDeadline)) "ChallengeWindowClosed()",
    require (eGe eCallvalue (bSl bSlotChallengerBond)) "InsufficientBond()",
    require (eAll [eGe (getVar 2) (pushNat 1), eLe (getVar 2) (pushNat 4), eLt (getVar 3) (tipF 11)])
      "InvalidFaultKind()",
    setVar 4 (eChallengeKey (bSl bSlotTipSeq) (tipF 2) (getVar 2) (getVar 3)),
    require (eIsZero (eSloadMap (getVar 4) bMapFaultAnswered)) "FaultAlreadyAnswered()",
    require (eIsZero (eSloadMap (getVar 4) bMapChOpen)) "ChallengeAlreadyOpen()",
    setVar 5 (eAdd eTimestamp (bSl bSlotChallengeWindow)),
    sstoreMap (getVar 4) bMapChChallenger eCaller,
    sstoreMap (getVar 4) bMapChDeadline (getVar 5),
    sstoreMap (getVar 4) bMapChBond eCallvalue,
    sstoreMap (getVar 4) bMapChOpen (pushNat 1),
    bSs bSlotHeldChallengeBonds (eAdd (bSl bSlotHeldChallengeBonds) eCallvalue),
    bSs bSlotPendingOpen (eAdd (bSl bSlotPendingOpen) (pushNat 1)),
    emitEvent "SpineTipChallenged(uint64,uint8,uint16,address,uint48)"
      [tipF 0, eCaller] [getVar 2, getVar 3, getVar 5],
    stopOk
  ]

/-- `answerChallengeWithProof(SpineTipFields,uint8,uint16,bytes)`. -/
def bridgeAnswerChallenge : EvmStmt :=
  seqList [
    bRequireInitialized,
    bRequireNonPayable,
    requireCalldataMin 516,
    bRequirePendingFields,
    decodeAbiUintToVar 8  (pushNat 388) 2,
    decodeAbiUintToVar 16 (pushNat 420) 3,
    setVar 4 (eChallengeKey (bSl bSlotTipSeq) (tipF 2) (getVar 2) (getVar 3)),
    require (eNz (eSloadMap (getVar 4) bMapChOpen)) "NoOpenChallenge()",
    require (eLe eTimestamp (eSloadMap (getVar 4) bMapChDeadline)) "RespondDeadlineExpired()",
    setVar 5 (eCalldataLoad (pushNat 452)),
    require (eAll [eGe (getVar 5) (pushNat 480), eLe (getVar 5) (pushNat 0x100000),
                   eLe (eAdd (pushNat 36) (getVar 5)) eCalldataSize]) "InvalidFaultEvidence()",
    setVar 20 (eAdd (pushNat 36) (getVar 5)),
    setVar 21 (eCalldataLoad (eAdd (pushNat 4) (getVar 5))),
    require (eAnd (eLe (getVar 21) (pushNat 0x100000)) (eLe (eAdd (getVar 20) (getVar 21)) eCalldataSize))
      "InvalidFaultEvidence()",
    setVar 24 (pushNat 0),
    ifThenElse (eEq (getVar 2) (pushNat 1)) bFault1HeaderFold
      (ifThenElse (eEq (getVar 2) (pushNat 2)) bFault2NftGap
        (ifThenElse (eEq (getVar 2) (pushNat 3)) bFault3ObjectLane bFault4OutboxAppend)),
    require (getVar 24) "InvalidFaultEvidence()",
    setVar 6 (eSloadMap (getVar 4) bMapChBond),
    sstoreMap (getVar 4) bMapChOpen (pushNat 0),
    sstoreMap (getVar 4) bMapChBond (pushNat 0),
    sstoreMap (getVar 4) bMapFaultAnswered (pushNat 1),
    bSs bSlotHeldChallengeBonds (eSub (bSl bSlotHeldChallengeBonds) (getVar 6)),
    bSs bSlotPendingOpen (eSub (bSl bSlotPendingOpen) (pushNat 1)),
    -- Re-open the challenge window by one window, capped at `assertedAt + 4 * window`, never shrinking.
    setVar 7 (eAdd (bSl bSlotPendingAssertedAt) (eMul (pushNat bMaxDeadlineWindows) (bSl bSlotChallengeWindow))),
    setVar 8 (eAdd eTimestamp (bSl bSlotChallengeWindow)),
    whenDo (eGt (getVar 8) (getVar 7)) (setVar 8 (getVar 7)),
    whenDo (eLt (getVar 8) (bSl bSlotPendingDeadline)) (setVar 8 (bSl bSlotPendingDeadline)),
    bSs bSlotPendingDeadline (getVar 8),
    setVar 9 (bSl bSlotPendingAsserter),
    setVar 32 (getVar 9),
    setVar 33 (getVar 6),
    .callFn bFnIdxSendEth,
    emitEvent "ChallengeAnswered(uint64,uint8,uint16,address,uint48)"
      [tipF 0, getVar 9] [getVar 2, getVar 3, getVar 8],
    stopOk
  ]

/-- Reset the pending-tip registers to idle. -/
def bClearPending : EvmStmt :=
  seqList [
    bSs bSlotPendingStatus (pushNat 1),
    bSs bSlotPendingTipRoot (pushNat 0),
    bSs bSlotPendingAsserter (pushNat 0),
    bSs bSlotPendingDeadline (pushNat 0),
    bSs bSlotPendingAssertedAt (pushNat 0),
    bSs bSlotPendingOpen (pushNat 0),
    bSs bSlotPendingBond (pushNat 0)
  ]

/-- `slashUnansweredChallenge(uint64,uint8,uint16)`: cancels the pending tip; challenger gets its
    bond plus `10%` of the asserter bond, the treasury keeps `90%`. -/
def bridgeSlashUnanswered : EvmStmt :=
  seqList [
    bRequireInitialized,
    bRequireNonPayable,
    require (eEq (bSl bSlotPendingStatus) (pushNat 2)) "NoPendingTip()",
    requireCalldataMin 100,
    decodeAbiUintToVar 64 (pushNat 4)  1,
    decodeAbiUintToVar 8  (pushNat 36) 2,
    decodeAbiUintToVar 16 (pushNat 68) 3,
    require (eEq (getVar 1) (eAdd (bSl bSlotFinalizedHeight) (pushNat 1))) "InvalidTipHeight()",
    setVar 4 (eChallengeKey (bSl bSlotTipSeq) (bSl bSlotPendingTipRoot) (getVar 2) (getVar 3)),
    require (eNz (eSloadMap (getVar 4) bMapChOpen)) "NoOpenChallenge()",
    require (eGt eTimestamp (eSloadMap (getVar 4) bMapChDeadline)) "RespondDeadlineNotExpired()",
    setVar 5 (eSloadMap (getVar 4) bMapChChallenger),
    setVar 6 (eSloadMap (getVar 4) bMapChBond),
    setVar 7 (bSl bSlotPendingBond),
    sstoreMap (getVar 4) bMapChOpen (pushNat 0),
    sstoreMap (getVar 4) bMapChBond (pushNat 0),
    bSs bSlotHeldChallengeBonds (eSub (bSl bSlotHeldChallengeBonds) (getVar 6)),
    bClearPending,
    setVar 8 (eDiv (eMul (getVar 7) (pushNat bSpineFinderBps)) (pushNat bBpsDenom)),
    setVar 9 (eSub (getVar 7) (getVar 8)),
    bSs bSlotTotalSlashedIn (eAdd (bSl bSlotTotalSlashedIn) (getVar 9)),
    setVar 32 (getVar 5),
    setVar 33 (eAdd (getVar 6) (getVar 8)),
    .callFn bFnIdxSendEth,
    emitEvent "SpineTipSlashed(uint64,uint8,uint16,address,uint128,uint128)"
      [getVar 1, getVar 5] [getVar 2, getVar 3, getVar 8, getVar 9],
    stopOk
  ]

/-- `reclaimStaleChallengeBond(uint64,bytes32,uint8,uint16)`: refunds an open challenge whose tip
    epoch was cancelled (H-3: it can never be replayed against a later tip). -/
def bridgeReclaimStaleChallenge : EvmStmt :=
  seqList [
    bRequireInitialized,
    bRequireNonPayable,
    requireCalldataMin 132,
    decodeAbiUintToVar 64 (pushNat 4)   1,
    decodeAbiUintToVar 8  (pushNat 68)  2,
    decodeAbiUintToVar 16 (pushNat 100) 3,
    setVar 4 (eChallengeKey (getVar 1) (eCalldataLoad (pushNat 36)) (getVar 2) (getVar 3)),
    require (eNz (eSloadMap (getVar 4) bMapChOpen)) "NoOpenChallenge()",
    require (eOr (eNe (bSl bSlotPendingStatus) (pushNat 2)) (eNe (getVar 1) (bSl bSlotTipSeq)))
      "ChallengeNotStale()",
    setVar 5 (eSloadMap (getVar 4) bMapChChallenger),
    setVar 6 (eSloadMap (getVar 4) bMapChBond),
    sstoreMap (getVar 4) bMapChOpen (pushNat 0),
    sstoreMap (getVar 4) bMapChBond (pushNat 0),
    bSs bSlotHeldChallengeBonds (eSub (bSl bSlotHeldChallengeBonds) (getVar 6)),
    setVar 32 (getVar 5),
    setVar 33 (getVar 6),
    .callFn bFnIdxSendEth,
    emitEvent "StaleChallengeBondReclaimed(bytes32,address,uint128)" [getVar 4, getVar 5] [getVar 6],
    stopOk
  ]

/-- `finalizeSpineTip(SpineTipFields)`. -/
def bridgeFinalizeSpineTip : EvmStmt :=
  seqList [
    bRequireInitialized,
    bRequireNonPayable,
    requireCalldataMin 388,
    bRequirePendingFields,
    require (eIsZero (bSl bSlotPendingOpen)) "OpenChallengesRemain()",
    require (eGt eTimestamp (bSl bSlotPendingDeadline)) "ChallengeWindowOpen()",
    setVar 5 (bSl bSlotPendingAsserter),
    setVar 6 (bSl bSlotPendingBond),
    bSs bSlotFinalizedTipRoot (tipF 2),
    bSs bSlotFinalizedOutboxRoot (tipF 3),
    bSs bSlotFinalizedNftRoot (tipF 4),
    bSs bSlotFinalizedAgentRoot (tipF 8),
    sstoreMap (tipF 3) bMapFinalizedOutboxRoots (pushNat 1),
    bSs bSlotOutboxLiability (eAdd (bSl bSlotOutboxLiability) (tipF 9)),
    bSs bSlotFinalizedHeight (tipF 0),
    bSs bSlotFinalizedOutboxCount (tipF 10),
    bClearPending,
    setVar 32 (getVar 5),
    setVar 33 (getVar 6),
    .callFn bFnIdxSendEth,
    emitEvent "SpineTipFinalized(uint64,bytes32,bytes32,uint128)" [tipF 0, tipF 2, tipF 3] [tipF 9],
    stopOk
  ]

/-- Word `k` of an `OutboxPayoutClaim` passed as the first (static) argument. -/
def claimW (k : Nat) : EvmStmt := tipF k

/-- Shared `(claim, leafIndex, bytes32[] proof)` checks: canonical claim, registered finalized
    root, spine scope; leaves `var 1 = leaf`, `var 2 = [Merkle inclusion]`. -/
def bClaimInclusion : EvmStmt :=
  seqList [
    requireCalldataMin 484,
    require (eClaimCanonical claimW) "InvalidMerkleProof()",
    setVar 1 (eOutboxLeafAt claimW),
    setVar 20 (pushNat 4),
    setVar 21 (eSub eCalldataSize (pushNat 4)),
    setVar 2 (pushNat 1),
    bMerkleInto 2 (getVar 1) (eCalldataLoad (pushNat 388)) (eCalldataLoad (pushNat 420)) 0 (claimW 0)
  ]

/-- `finalizeOutboxPayout(OutboxPayoutClaim,uint256,bytes32[])`: direct native-ETH payouts only. -/
def bridgeFinalizeOutboxPayout : EvmStmt :=
  seqList [
    bRequireInitialized,
    bRequireNonPayable,
    bClaimInclusion,
    require (eAnd (eIsZero (claimW 3)) (eIsZero (claimW 5))) "NotDirectPayout()",
    require (eNz (eSloadMap (claimW 0) bMapFinalizedOutboxRoots)) "UnknownOutboxRoot()",
    require (eEq (claimW 1) (bSl bSlotSpineScope)) "SpineScopeMismatch()",
    require (eIsZero (eSloadMap (claimW 8) bMapOutboxNullifiers)) "OutboxNonceAlreadySpent()",
    require (getVar 2) "InvalidMerkleProof()",
    sstoreMap (claimW 8) bMapOutboxNullifiers (pushNat 1),
    whenDo (eNz (claimW 7)) (seqList [
      require (eGe (bSl bSlotOutboxLiability) (claimW 7)) "InsufficientLiability()",
      bSs bSlotOutboxLiability (eSub (bSl bSlotOutboxLiability) (claimW 7)),
      bSs bSlotTotalPaidOut (eAdd (bSl bSlotTotalPaidOut) (claimW 7)),
      setVar 32 (claimW 6),
      setVar 33 (claimW 7),
      .callFn bFnIdxSendEth
    ]),
    emitEvent "OutboxPayoutFinalized(bytes32,bytes32,bytes32,address,uint128)"
      [claimW 8, claimW 3, claimW 5] [claimW 6, claimW 7],
    stopOk
  ]

/-- `verifyCrossChainFillProof(OutboxPayoutClaim,uint256,bytes32[]) view returns (bool)` (H-2). -/
def bridgeVerifyCrossChainFill : EvmStmt :=
  seqList [
    bRequireNonPayable,
    bClaimInclusion,
    returnWords [eAll [
      getVar 2,
      eNz (claimW 3),
      eIsZero (claimW 7),
      eNz (eSloadMap (claimW 0) bMapFinalizedOutboxRoots),
      eEq (claimW 1) (bSl bSlotSpineScope)]]
  ]

def bView (sig : String) (v : EvmStmt) : String × EvmStmt :=
  (sig, seqList [bRequireNonPayable, returnWords [v]])

def bViewMap (sig : String) (mapId : Nat) : String × EvmStmt :=
  (sig, seqList [bRequireNonPayable, requireCalldataMin 36,
    returnWords [eSloadMap (eCalldataLoad (pushNat 4)) mapId]])

def bridgeViewRoutes : List (String × EvmStmt) := [
  bView "spineId()" (bSl bSlotSpineId),
  bView "spineScope()" (bSl bSlotSpineScope),
  bView "proofVerifier()" (bSl bSlotProofVerifier),
  bView "admittedLaneVkRoot()" (bSl bSlotAdmittedVkRoot),
  bView "challengeWindow()" (bSl bSlotChallengeWindow),
  bView "minAsserterBond()" (bSl bSlotMinAsserterBond),
  bView "challengerBond()" (bSl bSlotChallengerBond),
  bView "finalizedTipRoot()" (bSl bSlotFinalizedTipRoot),
  bView "pendingTipRoot()" (bSl bSlotPendingTipRoot),
  bView "pendingStatus()" (bSl bSlotPendingStatus),
  bView "pendingAsserter()" (bSl bSlotPendingAsserter),
  bView "pendingChallengeDeadline()" (bSl bSlotPendingDeadline),
  bView "pendingOpenChallenges()" (bSl bSlotPendingOpen),
  bView "pendingBond()" (bSl bSlotPendingBond),
  bView "tipSeq()" (bSl bSlotTipSeq),
  bView "finalizedHeight()" (bSl bSlotFinalizedHeight),
  bView "finalizedOutboxCount()" (bSl bSlotFinalizedOutboxCount),
  bView "finalizedOutboxRoot()" (bSl bSlotFinalizedOutboxRoot),
  bView "finalizedNftRoot()" (bSl bSlotFinalizedNftRoot),
  bView "finalizedAgentStateRoot()" (bSl bSlotFinalizedAgentRoot),
  bView "outboxLiability()" (bSl bSlotOutboxLiability),
  bView "totalPaidOut()" (bSl bSlotTotalPaidOut),
  bView "totalSlashedIn()" (bSl bSlotTotalSlashedIn),
  bView "heldChallengeBonds()" (bSl bSlotHeldChallengeBonds),
  bViewMap "finalizedOutboxRoots(bytes32)" bMapFinalizedOutboxRoots,
  bViewMap "outboxNullifiers(bytes32)" bMapOutboxNullifiers,
  bViewMap "faultAnswered(bytes32)" bMapFaultAnswered,
  ("requiredTipBond(uint128)", seqList [
    bRequireNonPayable, requireCalldataMin 36,
    decodeAbiUintToVar 128 (pushNat 4) 1,
    setVar 2 (bSl bSlotMinAsserterBond),
    whenDo (eGt (getVar 1) (getVar 2)) (setVar 2 (getVar 1)),
    returnWords [getVar 2]]),
  ("challengeKey(uint64,bytes32,uint8,uint16)", seqList [
    bRequireNonPayable, requireCalldataMin 132,
    decodeAbiUintToVar 64 (pushNat 4) 1,
    decodeAbiUintToVar 8 (pushNat 68) 2,
    decodeAbiUintToVar 16 (pushNat 100) 3,
    returnWords [eChallengeKey (getVar 1) (eCalldataLoad (pushNat 36)) (getVar 2) (getVar 3)]]),
  ("challenges(bytes32)", seqList [
    bRequireNonPayable, requireCalldataMin 36,
    setVar 1 (eCalldataLoad (pushNat 4)),
    returnWords [eSloadMap (getVar 1) bMapChChallenger, eSloadMap (getVar 1) bMapChDeadline,
                 eSloadMap (getVar 1) bMapChBond, eSloadMap (getVar 1) bMapChOpen]])
]

/-- Single-source structured EVM program for `DreggFiSpineBridge` (empty calldata = ETH donation). -/
def dreggFiSpineBridgeProg : EvmProg := {
  fns := #[bFnMerkle, bFnSendEth, bFnLaneLeaf, bFnTipRoot]
  main := selectorDispatch ([
    ("assertSpineTip((uint64,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,uint128,uint64,uint32))",
      bridgeAssertSpineTip),
    ("challengeSpineTip((uint64,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,uint128,uint64,uint32),uint8,uint16)",
      bridgeChallengeSpineTip),
    ("answerChallengeWithProof((uint64,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,uint128,uint64,uint32),uint8,uint16,bytes)",
      bridgeAnswerChallenge),
    ("finalizeSpineTip((uint64,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,uint128,uint64,uint32))",
      bridgeFinalizeSpineTip),
    ("slashUnansweredChallenge(uint64,uint8,uint16)", bridgeSlashUnanswered),
    ("reclaimStaleChallengeBond(uint64,bytes32,uint8,uint16)", bridgeReclaimStaleChallenge),
    ("finalizeOutboxPayout((bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,address,uint128,bytes32,uint64,bytes32,bytes16),uint256,bytes32[])",
      bridgeFinalizeOutboxPayout),
    ("verifyCrossChainFillProof((bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,address,uint128,bytes32,uint64,bytes32,bytes16),uint256,bytes32[])",
      bridgeVerifyCrossChainFill),
    ("initialize(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,address,uint64,uint128,uint128)",
      bridgeInitialize)
  ] ++ bridgeViewRoutes) (ifThenElse (eIsZero eCalldataSize) stopOk (revertErr "InvalidRules()"))
}

end Dreggference.Evm
