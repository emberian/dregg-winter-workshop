-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.DreggFiVaultHelpers

/-!
# `DreggFiSpineBridge` Storage Map, Pure-Keccak Codecs \& Verified Subroutines

Single-source Lean `EvmDsl` building blocks for the `REVIEW_08`-hardened optimistic spine bridge.

## Lane record (`DRGSPT05/EVM/LANE/v1`, 13 ABI words, closes `REVIEW_08` C-1)
Every lane leaf commits to the lane's **prev** and **post** state, so a fault answer opens the
challenged lane together with its adjacent predecessor (or the finalized state for lane 0) and the
whole block is a checkable chain:

| word | field              | word | field                       |
|-----:|--------------------|-----:|-----------------------------|
| 0    | `vkDigest`         | 7    | `prevOutboxRoot`            |
| 1    | `nullifier`        | 8    | `prevOutboxCount` (`uint64`)|
| 2    | `prevFold`         | 9    | `postOutboxRoot`            |
| 3    | `prevNftState`     | 10   | `payoutCommit` (= appended outbox leaf, `0` = none) |
| 4    | `postNftState`     | 11   | `payoutAmount` (`uint128`)  |
| 5    | `prevAgentState`   | 12   | `prevPaidTotal` (`uint128`) |
| 6    | `postAgentState`   |      |                             |

Derived post state: `postFold = H_fold(prevFold, laneLeaf)`,
`postOutboxCount = prevOutboxCount + [payoutCommit ≠ 0]`, `postPaid = prevPaidTotal + payoutAmount`.

## Subroutine register convention
`var 0` selector; `var 1 .. 31` handler locals (never written by subroutines; `var 20` = ABI base of
the byte region Merkle proofs are read from, `var 21` = its length); `var 32 .. 35` inputs;
`var 36 .. 45` subroutine scratch; `var 46` well-formedness flag; `var 47` result.
-/

namespace Dreggference.Evm

set_option autoImplicit false

open EvmDsl

/-! ## 1. Storage slots -/

def bSlotInit                 : Nat := 0
def bSlotSpineId              : Nat := 1
def bSlotSpineScope           : Nat := 2
def bSlotProofVerifier        : Nat := 3
def bSlotAdmittedVkRoot       : Nat := 4
def bSlotChallengeWindow      : Nat := 5
def bSlotMinAsserterBond      : Nat := 6
def bSlotChallengerBond       : Nat := 7
def bSlotFinalizedTipRoot     : Nat := 8
def bSlotPendingTipRoot       : Nat := 9
def bSlotPendingStatus        : Nat := 10  -- `1` idle, `2` pending
def bSlotPendingAsserter      : Nat := 11
def bSlotPendingDeadline      : Nat := 12
def bSlotPendingAssertedAt    : Nat := 13
def bSlotPendingOpen          : Nat := 14
def bSlotPendingBond          : Nat := 15
def bSlotTipSeq               : Nat := 16  -- bumped on every assert (H-3 epoch)
def bSlotFinalizedHeight      : Nat := 17
def bSlotFinalizedOutboxCount : Nat := 18
def bSlotFinalizedOutboxRoot  : Nat := 19
def bSlotFinalizedNftRoot     : Nat := 20
def bSlotFinalizedAgentRoot   : Nat := 21
def bSlotOutboxLiability      : Nat := 22
def bSlotTotalPaidOut         : Nat := 23
def bSlotTotalSlashedIn       : Nat := 24
def bSlotHeldChallengeBonds   : Nat := 25  -- C-2: escrowed challenger bonds are not backing

def bMapFinalizedOutboxRoots  : Nat := 100
def bMapOutboxNullifiers      : Nat := 101
def bMapFaultAnswered         : Nat := 102
def bMapChChallenger          : Nat := 103
def bMapChDeadline            : Nat := 104
def bMapChBond                : Nat := 105
def bMapChOpen                : Nat := 106
/-- Pessimistic per-domain balance sheets keyed by `(domainId, asset)` via `eMapSlot2`. -/
def bMapDomainNetDeposited    : Nat := 107
def bMapDomainTotalInflows    : Nat := 108
def bMapDomainTotalOutflows   : Nat := 109

/-- `SPINE_FINDER_BPS = 1_000` of `BPS_DENOM = 10_000` (exact `10/90` finder / treasury split). -/
def bSpineFinderBps : Nat := 1000
def bBpsDenom       : Nat := 10000
def bMaxDeadlineWindows : Nat := 4
/-- Lanes are challenged by a `uint16` index, so a tip may carry at most `2^16` lanes. -/
def bMaxBatchCount  : Nat := 65536

def bSl (slot : Nat) : EvmStmt := eSload (pushNat slot)
def bSs (slot : Nat) (v : EvmStmt) : EvmStmt := sstore (pushNat slot) v

/-- Conjunction of `0/1` flags (`eAll [] = 1`). -/
def eAll : List EvmStmt → EvmStmt
  | [] => pushNat 1
  | [x] => x
  | x :: xs => eAnd x (eAll xs)

/-- Disjunction of `0/1` flags (`eAny [] = 0`). -/
def eAny : List EvmStmt → EvmStmt
  | [] => pushNat 0
  | [x] => x
  | x :: xs => eOr x (eAny xs)

/-- `[x ≠ 0]` as a `0/1` word. -/
def eNz (x : EvmStmt) : EvmStmt := eIsZero (eIsZero x)

/-- `x` fits in `bits` bits. -/
def eFits (bits : Nat) (x : EvmStmt) : EvmStmt := eIsZero (eShr x (pushNat bits))

def bRequireInitialized : EvmStmt :=
  require (eEq (bSl bSlotInit) (pushNat 1)) "InvalidRules()"

def bRequireNonPayable : EvmStmt :=
  require (eIsZero eCallvalue) "TransferFailed()"

/-! ## 2. Calldata views -/

/-- Word `k` of the `SpineTipFields` static tuple at calldata byte `4`. -/
def tipF (k : Nat) : EvmStmt := eCalldataLoad (pushNat (4 + 32 * k))

/-- Word `k` of the evidence region based at `var 20`. -/
def evW (k : Nat) : EvmStmt := eCalldataLoad (eAdd (getVar 20) (pushNat (32 * k)))

/-! ## 3. Domain-separated hash combinators (bit-identical to `DreggFiTypes.sol`) -/

def eFoldStep (prevFold leaf : EvmStmt) : EvmStmt :=
  eKeccakPacked [.ascii "DRGSPT01/FOLD/v1", .b32 prevFold, .b32 leaf]

def eNftLeaf (lo hi : EvmStmt) : EvmStmt :=
  eKeccakPacked [.ascii "DRGSPNFT/LEAF/v1", .b32 lo, .b32 hi]

def eNftStateDigest (root nextFree : EvmStmt) : EvmStmt :=
  eKeccakPacked [.ascii "DRGSPNFT/STATE/v1", .b32 root, .u64 nextFree]

def eAdmittedVkLeaf (vk : EvmStmt) : EvmStmt :=
  eKeccakPacked [.ascii "DRGSPV02/ADMIT/LEAF/v1", .b32 vk]

/-- Fault-3 statements root, **derived on-chain from the lane's own leaf** (closes C-1(c)). -/
def eLaneStatementsRoot (spineScope laneLeaf : EvmStmt) : EvmStmt :=
  eKeccakPacked [.ascii "DRGSPT05/EVM/LSTMT/v1", .b32 spineScope, .b32 laneLeaf]

/-- Upfront tip validity statements root, derived deterministically on-chain from
    `(spineScope, SpineTipFields, sourceDomainId)` for `settleSpineTipVerified`. -/
def eTipValidityStatementsRoot (spineScope sourceDomainId : EvmStmt) : EvmStmt :=
  eKeccakPacked [
    .ascii "DRGSPT05/EVM/VALIDITY/v1",
    .b32 spineScope,
    .u64 (tipF 0), .b32 (tipF 1), .b32 (tipF 2), .b32 (tipF 3), .b32 (tipF 4),
    .b32 (tipF 5), .b32 (tipF 6), .b32 (tipF 7), .b32 (tipF 8),
    .u128 (tipF 9), .u64 (tipF 10), .u32 (tipF 11),
    .u64 sourceDomainId
  ]

/-- Tip-epoch-scoped challenge key `(tipSeq, tipRoot, faultKind, laneIdx)` (closes H-3). -/
def eChallengeKey (seq tipRoot faultKind laneIdx : EvmStmt) : EvmStmt :=
  eKeccakPacked [.ascii "DRGSPC05/EVM/KEY/v1", .b32 seq, .b32 tipRoot, .b32 faultKind, .b32 laneIdx]

/-- `outboxLeafHash` over the 11 non-root `OutboxPayoutClaim` words at calldata `base + 32·(1..11)`. -/
def eOutboxLeafAt (w : Nat → EvmStmt) : EvmStmt :=
  eKeccakPacked [
    .ascii "DRGSPV02/EVM/OUTBOX/v1",
    .b32 (w 1), .b32 (w 2), .b32 (w 3), .b32 (w 4), .b32 (w 5),
    .addr (w 6), .u128 (w 7), .b32 (w 8), .u64 (w 9), .b32 (w 10), .b16 (w 11)
  ]

/-- Canonical-padding check for an `OutboxPayoutClaim` (`recipient`, `amount`, `fillTimestamp`,
    left-aligned `bytes16 drglinkBusCommitHi`). -/
def eClaimCanonical (w : Nat → EvmStmt) : EvmStmt :=
  eAll [eFits 160 (w 6), eFits 128 (w 7), eFits 64 (w 9),
        eIsZero (eShl (w 11) (pushNat 128))]

/-! ## 4. Internal `0 -> 0` subroutines -/

def bFnIdxMerkle   : Nat := 0
def bFnIdxSendEth  : Nat := 1
def bFnIdxLaneLeaf : Nat := 2
def bFnIdxTipRoot  : Nat := 3
def bFnIdxVerifyProof : Nat := 4

/-- Binary Merkle node hash selected by `mode` (`0` spine/outbox/lane, `1` NFT, `2` admitted-VK). -/
def eNodeByMode (mode l r : EvmStmt) : EvmStmt :=
  ifThenElse (eIsZero mode)
    (eKeccakPacked [.ascii "DRGSPV02/EVM/NODE/v1", .b32 l, .b32 r])
    (ifThenElse (eEq mode (pushNat 1))
      (eKeccakPacked [.ascii "DRGSPNFT/NODE/v1", .b32 l, .b32 r])
      (eKeccakPacked [.ascii "DRGSPV02/ADMIT/NODE/v1", .b32 l, .b32 r]))

/-- `fn[0] = _merkleRoot`: `var 32 = leaf, var 33 = index, var 34 = proof offset relative to
    `var 20` (bounded by `var 21`), var 35 = mode` → `var 47 = root`, `var 46 = 1` iff the proof is
    in bounds, at most 64 deep, and `index >> depth = 0` (no index aliasing across depths). -/
def bFnMerkle : EvmFn := {
  name := "_merkleRoot"
  body := seqList [
    setVar 46 (pushNat 0),
    setVar 47 (pushNat 0),
    whenDo (eAnd (eLe (getVar 34) (getVar 21)) (eLe (eAdd (getVar 34) (pushNat 32)) (getVar 21)))
      (seqList [
        setVar 36 (eCalldataLoad (eAdd (getVar 20) (getVar 34))),
        whenDo
          (eAll [
            eLe (getVar 36) (pushNat 64),
            eLe (eAdd (eAdd (getVar 34) (pushNat 32)) (eMul (pushNat 32) (getVar 36))) (getVar 21),
            eIsZero (eShr (getVar 33) (getVar 36))])
          (seqList [
            setVar 37 (eAdd (eAdd (getVar 20) (getVar 34)) (pushNat 32)),
            setVar 38 (pushNat 0),
            setVar 39 (getVar 33),
            setVar 47 (getVar 32),
            whileDo (eLt (getVar 38) (getVar 36)) (seqList [
              setVar 40 (eCalldataLoad (getVar 37)),
              ifThenElse (eIsZero (eAnd (getVar 39) (pushNat 1)))
                (seqList [setVar 41 (getVar 47), setVar 42 (getVar 40)])
                (seqList [setVar 41 (getVar 40), setVar 42 (getVar 47)]),
              setVar 47 (eNodeByMode (getVar 35) (getVar 41) (getVar 42)),
              setVar 39 (eShr (getVar 39) (pushNat 1)),
              setVar 37 (eAdd (getVar 37) (pushNat 32)),
              setVar 38 (eAdd (getVar 38) (pushNat 1))
            ]),
            setVar 46 (pushNat 1)
          ])
      ])
  ]
}

/-- `fn[1] = _sendEth`: `var 32 = to, var 33 = amount`. -/
def bFnSendEth : EvmFn := {
  name := "_sendEth"
  body := seqList [
    setVar 36 (eCall eGas (getVar 32) (getVar 33) (pushNat 0x1000) (pushNat 0) (pushNat 0x3000) (pushNat 0)),
    require (getVar 36) "TransferFailed()"
  ]
}

/-- `fn[2] = _laneLeaf`: `var 32 = absolute calldata offset of a 13-word lane record` →
    `var 47 = DRGSPT05/EVM/LANE/v1` leaf; reverts on non-canonical `uint64`/`uint128` words. -/
def bFnLaneLeaf : EvmFn :=
  let w (k : Nat) : EvmStmt := eCalldataLoad (eAdd (getVar 32) (pushNat (32 * k)))
  { name := "_laneLeaf"
    body := seqList [
      require (eAll [eFits 64 (w 8), eFits 128 (w 11), eFits 128 (w 12)]) "InvalidFaultEvidence()",
      setVar 47 (eKeccakPacked [
        .ascii "DRGSPT05/EVM/LANE/v1",
        .b32 (w 0), .b32 (w 1), .b32 (w 2), .b32 (w 3), .b32 (w 4), .b32 (w 5), .b32 (w 6),
        .b32 (w 7), .u64 (w 8), .b32 (w 9), .b32 (w 10), .u128 (w 11), .u128 (w 12)])
    ] }

/-- `fn[3] = _tipRoot`: `SpineTipFields` at calldata `4` → `var 47 = DRGSPT04/EVM/TIP/v1` root;
    reverts `InvalidTipRoot()` on non-canonical `height`/`payoutsTotal`/`outboxCount`/`batchCount`. -/
def bFnTipRoot : EvmFn := {
  name := "_tipRoot"
  body := seqList [
    require (eAll [eFits 64 (tipF 0), eFits 128 (tipF 9), eFits 64 (tipF 10), eFits 32 (tipF 11)])
      "InvalidTipRoot()",
    setVar 47 (eKeccakPacked [
      .ascii "DRGSPT04/EVM/TIP/v1",
      .u64 (tipF 0), .b32 (tipF 1), .b32 (tipF 3), .b32 (tipF 4), .b32 (tipF 5), .b32 (tipF 6),
      .b32 (tipF 7), .b32 (tipF 8), .u128 (tipF 9), .u64 (tipF 10), .u32 (tipF 11)])
  ]
}

/-- `fn[4] = _verifyProof`: `var 32 = vkDigest, var 33 = statementsRoot, var 34 =` calldata offset of
    the proof's length word, `var 35 =` end of the calldata region that holds it → `var 47 = 1` iff the
    proof lies in the region, has at most `vaultMaxProofBytes` bytes, and
    `proofVerifier.verifyReceipt(vkDigest, statementsRoot, proof)` returned `true`. -/
def bFnVerifyProof : EvmFn := {
  name := "_verifyProof"
  body := seqList [
    setVar 47 (pushNat 0),
    whenDo (eLe (eAdd (getVar 34) (pushNat 32)) (getVar 35)) (seqList [
      setVar 37 (eCalldataLoad (getVar 34)),
      whenDo
        (eAnd (eLe (getVar 37) (pushNat vaultMaxProofBytes))
          (eLe (eAdd (eAdd (getVar 34) (pushNat 32)) (getVar 37)) (getVar 35)))
        (verifyReceiptCall bSlotProofVerifier)
    ])
  ]
}

/-! ## 5. Shared handler fragments -/

/-- Require a pending tip whose calldata fields hash to `tipRoot == pendingTipRoot`. -/
def bRequirePendingFields : EvmStmt :=
  seqList [
    require (eEq (bSl bSlotPendingStatus) (pushNat 2)) "NoPendingTip()",
    .callFn bFnIdxTipRoot,
    require (eAnd (eEq (getVar 47) (tipF 2)) (eEq (tipF 2) (bSl bSlotPendingTipRoot))) "InvalidTipRoot()"
  ]

/-- Open the lane record at evidence word `recWord` as lane `idx` of `laneVkCommitment`
    (proof offset at evidence word `proofWord`): `leafVar := leaf`, `okVar := [opening valid]`. -/
def bOpenLane (recWord proofWord : Nat) (idx : EvmStmt) (leafVar okVar : Nat) : EvmStmt :=
  seqList [
    setVar 32 (eAdd (getVar 20) (pushNat (32 * recWord))),
    .callFn bFnIdxLaneLeaf,
    setVar leafVar (getVar 47),
    setVar 33 idx,
    setVar 32 (getVar leafVar),
    setVar 34 (evW proofWord),
    setVar 35 (pushNat 0),
    .callFn bFnIdxMerkle,
    setVar okVar (eAnd (getVar 46) (eEq (getVar 47) (tipF 6)))
  ]

/-- Run `_merkleRoot(leaf, idx, evidence-relative proofWord, mode)` and fold
    `[well-formed ∧ root = expected]` into the flag `accVar`. -/
def bMerkleInto (accVar : Nat) (leaf idx : EvmStmt) (proofOff : EvmStmt) (mode : Nat)
    (expected : EvmStmt) : EvmStmt :=
  seqList [
    setVar 32 leaf,
    setVar 33 idx,
    setVar 34 proofOff,
    setVar 35 (pushNat mode),
    .callFn bFnIdxMerkle,
    setVar accVar (eAll [getVar accVar, getVar 46, eEq (getVar 47) expected])
  ]

end Dreggference.Evm
