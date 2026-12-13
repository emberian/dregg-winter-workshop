-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.DreggFiSpineBridgeHelpers

/-!
# `DreggFiSpineBridge` Fault Court: Chained 4-Fault Refutation (`REVIEW_08` C-1)

Every answer opens the challenged lane `i = var 3` of `laneVkCommitment` (word layout in
`DreggFiSpineBridgeHelpers`). Faults are *local*: fault 1 proves the lane's `prev*` words are the
previous lane's `post*` (or the finalized state for lane 0) and that the last lane seals the tip;
faults 2–4 prove the lane's own transition. Together a tip survives every challenge only if each
lane chains, each lane transition is valid, and the block's `post*` equal the tip fields.

Handler registers: `var 2 faultKind`, `var 3 laneIdx`, `var 20/21` evidence base/length,
`var 22 curLeaf`, `var 23 prevLeaf`, `var 24 verdict`, `var 25 .. 31` fault scratch.

Evidence encodings (`abi.encode`, lane records inline as 13 static words):
1. `(LaneRecord cur, bytes32[] curProof, LaneRecord prev, bytes32[] prevProof)`
2. `(LaneRecord cur, bytes32[] curProof, bytes32 lo, bytes32 hi, uint64 gapIdx, uint64 prevNextFree,
    bytes32 prevNftTree, bytes32 postNftTree, bytes32[] gapProof, bytes32[] appendProof)`
3. `(LaneRecord cur, bytes32[] curProof, uint8 vkIdx, bytes32[] admittedVkProof, bytes zkProof)`
4. `(LaneRecord cur, bytes32[] curProof, OutboxPayoutClaim leaf, bytes32[] slotProof)`
-/

namespace Dreggference.Evm

set_option autoImplicit false

open EvmDsl

private def cW (k : Nat) : EvmStmt := evW k

/-- Fault 1 (`HEADER_FOLD`, chained adjacent lane): `prev*(i) = post*(i-1)` (finalized state at
    `i = 0`) for fold, NFT, agent, outbox root, outbox count and paid total, and the last lane's
    `post*` equal the tip's `receiptsCommitment / nftRoot / agentStateRoot / outboxRoot /
    outboxCount / payoutsTotal`. -/
def bFault1HeaderFold : EvmStmt :=
  let p (k : Nat) : EvmStmt := evW (14 + k)
  seqList [
    require (eGe (getVar 21) (pushNat (28 * 32))) "InvalidFaultEvidence()",
    bOpenLane 0 13 (getVar 3) 22 25,
    ifThenElse (eIsZero (getVar 3))
      (setVar 26 (eAll [
        eEq (cW 2) (tipF 1),
        eEq (cW 3) (bSl bSlotFinalizedNftRoot),
        eEq (cW 5) (tipF 7),
        eEq (cW 7) (bSl bSlotFinalizedOutboxRoot),
        eEq (cW 8) (bSl bSlotFinalizedOutboxCount),
        eIsZero (cW 12)]))
      (seqList [
        bOpenLane 14 27 (eSub (getVar 3) (pushNat 1)) 23 26,
        setVar 27 (eFoldStep (p 2) (getVar 23)),
        setVar 26 (eAll [
          getVar 26,
          eEq (cW 2) (getVar 27),
          eEq (cW 3) (p 4),
          eEq (cW 5) (p 6),
          eEq (cW 7) (p 9),
          eEq (cW 8) (eAdd (p 8) (eNz (p 10))),
          eEq (cW 12) (eAdd (p 12) (p 11))])
      ]),
    setVar 28 (pushNat 1),
    whenDo (eEq (eAdd (getVar 3) (pushNat 1)) (tipF 11)) (seqList [
      setVar 29 (eFoldStep (cW 2) (getVar 22)),
      setVar 28 (eAll [
        eEq (getVar 29) (tipF 5),
        eEq (cW 4) (tipF 4),
        eEq (cW 6) (tipF 8),
        eEq (cW 9) (tipF 3),
        eEq (eAdd (cW 8) (eNz (cW 10))) (tipF 10),
        eEq (eAdd (cW 12) (cW 11)) (tipF 9)])
    ]),
    setVar 24 (eAll [getVar 25, getVar 26, getVar 28])
  ]

/-- Fault 2 (`NFT_GAP`): a lane with `nullifier ≠ 0` inserts it into the sorted-gap NFT tree,
    `prevNftState = H(prevTree, n)` → `postNftState = H(postTree, n + 1)`; a lane with
    `nullifier = 0` leaves the NFT state unchanged. -/
def bFault2NftGap : EvmStmt :=
  seqList [
    require (eGe (getVar 21) (pushNat (22 * 32))) "InvalidFaultEvidence()",
    bOpenLane 0 13 (getVar 3) 22 25,
    ifThenElse (eIsZero (cW 1))
      (setVar 26 (eEq (cW 3) (cW 4)))
      (seqList [
        setVar 26 (eAll [
          eLt (cW 14) (cW 1),
          eLt (cW 1) (cW 15),
          eFits 64 (cW 16),
          eFits 64 (eAdd (cW 17) (pushNat 1)),
          eEq (cW 3) (eNftStateDigest (cW 18) (cW 17)),
          eEq (cW 4) (eNftStateDigest (cW 19) (eAdd (cW 17) (pushNat 1)))]),
        -- gap leaf `(lo, hi)` sits at `gapIdx` of `prevTree`
        bMerkleInto 26 (eNftLeaf (cW 14) (cW 15)) (cW 16) (cW 20) 1 (cW 18),
        -- replacing it by `(lo, nf)` yields `midRoot` (var 27)
        setVar 32 (eNftLeaf (cW 14) (cW 1)),
        setVar 33 (cW 16), setVar 34 (cW 20), setVar 35 (pushNat 1),
        .callFn bFnIdxMerkle,
        setVar 27 (getVar 47),
        setVar 26 (eAnd (getVar 26) (getVar 46)),
        -- slot `prevNextFree` of `midRoot` is empty, and filling it with `(nf, hi)` gives `postTree`
        bMerkleInto 26 (eNftLeaf (pushNat 0) (pushNat 0)) (cW 17) (cW 21) 1 (getVar 27),
        bMerkleInto 26 (eNftLeaf (cW 1) (cW 15)) (cW 17) (cW 21) 1 (cW 19)
      ]),
    setVar 24 (eAnd (getVar 25) (getVar 26))
  ]

/-- Fault 3 (`OBJECT_LANE`): a lane with `vkDigest ≠ 0` carries a receipt for an admitted VK over
    the statements root **derived from its own leaf**; a `vkDigest = 0` lane is an identity lane
    (no nullifier, no payout, agent state unchanged). -/
def bFault3ObjectLane : EvmStmt :=
  seqList [
    require (eGe (getVar 21) (pushNat (17 * 32))) "InvalidFaultEvidence()",
    bOpenLane 0 13 (getVar 3) 22 25,
    ifThenElse (eIsZero (cW 0))
      (setVar 26 (eAll [eIsZero (cW 1), eIsZero (cW 10), eIsZero (cW 11), eEq (cW 5) (cW 6)]))
      (seqList [
        setVar 26 (eFits 8 (cW 14)),
        bMerkleInto 26 (eAdmittedVkLeaf (cW 0)) (cW 14) (cW 15) 2 (bSl bSlotAdmittedVkRoot),
        -- zkProof bytes at evidence-relative offset `cW 16`
        setVar 27 (cW 16),
        setVar 26 (eAll [getVar 26, eLe (getVar 27) (getVar 21),
                         eLe (eAdd (getVar 27) (pushNat 32)) (getVar 21)]),
        whenDo (getVar 26) (seqList [
          setVar 28 (eCalldataLoad (eAdd (getVar 20) (getVar 27))),
          setVar 26 (eAnd (eLe (getVar 28) (pushNat 0x1800))
            (eLe (eAdd (eAdd (getVar 27) (pushNat 32)) (getVar 28)) (getVar 21)))
        ]),
        whenDo (getVar 26) (seqList [
          setVar 29 (eLaneStatementsRoot (bSl bSlotSpineScope) (getVar 22)),
          mstore (pushNat 0x1000) (pushWord (abiSelectorLeftWord "verifyReceipt(bytes32,bytes32,bytes)")),
          mstore (pushNat 0x1004) (cW 0),
          mstore (pushNat 0x1024) (getVar 29),
          mstore (pushNat 0x1044) (pushNat 96),
          mstore (pushNat 0x1064) (getVar 28),
          mstore (eAdd (pushNat 0x1084) (getVar 28)) (pushNat 0),
          calldataCopy (pushNat 0x1084) (eAdd (eAdd (getVar 20) (getVar 27)) (pushNat 32)) (getVar 28),
          setVar 30 (eAdd (pushNat 132) (eMul (pushNat 32) (eDiv (eAdd (getVar 28) (pushNat 31)) (pushNat 32)))),
          mstore (pushNat 0x3000) (pushNat 0),
          setVar 31 (eStaticCall eGas (bSl bSlotProofVerifier) (pushNat 0x1000) (getVar 30) (pushNat 0x3000) (pushNat 32)),
          setVar 26 (eAll [getVar 31, eGe eReturndataSize (pushNat 32), eEq (eMload (pushNat 0x3000)) (pushNat 1)])
        ])
      ]),
    setVar 24 (eAnd (getVar 25) (getVar 26))
  ]

/-- Fault 4 (`OUTBOX_APPEND`): a paying lane discloses its outbox leaf preimage, whose hash is the
    lane's ZK-attested `payoutCommit` and whose `amount` is the lane's `payoutAmount`; the leaf is
    appended into the empty slot `prevOutboxCount` of `prevOutboxRoot`, giving `postOutboxRoot`.
    Non-zero payouts are native ETH and never carry an `intentId` (cross-chain fill leaves are
    zero-amount, so no leaf is payable both by the bridge and by an origin escrow). -/
def bFault4OutboxAppend : EvmStmt :=
  let leafW (k : Nat) : EvmStmt := evW (14 + k)
  seqList [
    require (eGe (getVar 21) (pushNat (27 * 32))) "InvalidFaultEvidence()",
    bOpenLane 0 13 (getVar 3) 22 25,
    ifThenElse (eIsZero (cW 10))
      (setVar 26 (eAnd (eIsZero (cW 11)) (eEq (cW 9) (cW 7))))
      (seqList [
        setVar 26 (eClaimCanonical leafW),
        whenDo (getVar 26) (setVar 26 (eAll [
          eEq (leafW 1) (bSl bSlotSpineScope),
          eEq (eOutboxLeafAt leafW) (cW 10),
          eEq (leafW 7) (cW 11),
          eOr (eIsZero (leafW 7)) (eAnd (eIsZero (leafW 5)) (eIsZero (leafW 3)))])),
        bMerkleInto 26 (pushNat 0) (cW 8) (evW 26) 0 (cW 7),
        bMerkleInto 26 (cW 10) (cW 8) (evW 26) 0 (cW 9)
      ]),
    setVar 24 (eAnd (getVar 25) (getVar 26))
  ]

end Dreggference.Evm
