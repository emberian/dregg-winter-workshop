-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551

/-!
# A bridge-withdrawal gate with the ERC-8551 `IInferenceActionGate` interface

`gate p` is the contract, written in the statement language of `Evm.Wp`; `(gate p).prog.compile`
returns its bytes. The bridge queues withdrawals; a withdrawal is paid at once when the verifier of
its configuration epoch establishes the claim "this model, on this snapshot, under this policy, said
CLEAN" in an accepted assurance class; it goes to a review lock when the claim says SUSPICIOUS or when
nobody settled it by its deadline; after the lock anyone can have it paid.

## Storage

No slot is a hash, so distinct records never share one, without an assumption on Keccak:

* `0` the configuration epoch, `1` the withdrawal counter, `2` the wei owed to open withdrawals;
* `2^128 + 4 e + f`, epoch `e`: `verifier | cap << 160`, model, policy, `mask | grace << 8 | activatesAt << 72`;
* `2^192 + 4 id + f`, withdrawal `id < 2^64`: `recipient | amount << 160`,
  `queuedAt | deadline << 64 | unlockAt << 128 | epoch << 192 | status << 224 | released << 232`, the input commitment;
* `2^224 + a`, whether address `a` was ever a recipient.

A proposed configuration is written at `epoch + 1`, which no queued withdrawal names, and applying it
increments the epoch and writes nothing else.

## Beyond the draft's reference gate

* `cap`: a claim of class `Optimistic` releases at most `cap` wei, the amount its bond answers for
  (`PanZk.Zkvm.InferenceActionGate` has the law).
* The council can cancel until a withdrawal's review ends, not after.
* There is no constructor and no first configuration outside the timelock: the first one is proposed
  and waits `delay` like any other, and nothing queues before it.
-/

namespace Dreggference.Evm.Erc8551.Gate
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551
set_option autoImplicit false

/-- What a deployment fixes in the code. A zero `configDelay` has no such value. -/
structure Params where
  bridge : Nat
  council : Nat
  /-- Seconds a flagged or unanswered withdrawal waits, from its queueing (fallback) or its verdict. -/
  lock : Nat
  /-- Seconds of review that a late fallback still leaves. -/
  review : Nat
  delay : Nat
  bridge_lt : bridge < 2 ^ 160
  council_lt : council < 2 ^ 160
  lock_lt : lock < 2 ^ 32
  lock_pos : 0 < lock
  review_lt : review < 2 ^ 32
  delay_lt : delay < 2 ^ 32
  delay_pos : 0 < delay

/-! ## Layout -/

def sEpoch : Nat := 0
def sNonce : Nat := 1
def sReserved : Nat := 2
def cfgBase : Nat := 2 ^ 128
def actBase : Nat := 2 ^ 192
def knownBase : Nat := 2 ^ 224

def cfgSlot (e : Exp) (f : Nat) : Exp := .lit (cfgBase + f) + shl e 2
def actSlot (id : Exp) (f : Nat) : Exp := .lit (actBase + f) + shl id 2

def reqId : List Cmd := [
  .require (.isz (.env .value)) Err.InvalidInput,
  .require (le 36 (.env .cdsize)) Err.InvalidInput,
  .set 1 (.cd 4),
  .require (lt (v 1) (.lit (2 ^ 64))) Err.ActionNotFound (.ofList [v 1]),
  .set 2 (.sload (actSlot (v 1) 1)),
  .set 3 (field (v 2) 224 8)]

/-- The action `v 1` is pending: its packed word is in `v 2`, its status in `v 3`. -/
def reqPending : List Cmd := reqId ++ [
  .require (v 3) Err.ActionNotFound (.ofList [v 1]),
  .require (eq (v 3) 1) Err.ActionNotPending (.ofList [v 1, v 3]),
  .set 4 (field (v 2) 64 64)]

/-- A `bytes` argument whose offset is at call-data position `o`: its data offset and length go to
`v i` and `v j`; the range lies inside the call data. -/
def bytesArg (o : Nat) (i j : Fin 48) : List Cmd := [
  .set i (.cd (.lit o)),
  .require (lt (v i) (.lit (2 ^ 32))) Err.InvalidInput,
  .set j (.cd (.lit 4 + v i)),
  .require (lt (v j) (.lit (2 ^ 32))) Err.InvalidInput,
  .set i (.lit 36 + v i),
  .require (le (v i + v j) (.env .cdsize)) Err.InvalidInput]

/-- `claimDigest` of the action `v 1` with packed word `v 2`, for the output bytes `v 5, v 6`; the
output commitment goes to `v 8`, the epoch to `v 7`, the digest to `v 9`. -/
def digestCmds : List Cmd := [
  .set 7 (field (v 2) 192 32),
  .set 8 (.hashCd (v 5) (v 6)),
  .set 9 (.hash 192 (.ofList [.lit claimTypehash, .sload (cfgSlot (v 7) 1), .sload (actSlot (v 1) 2), v 8,
    .sload (cfgSlot (v 7) 2), .hash 128 (.ofList [.lit contextTypehash, .env .chain, .env .self, v 1])]))]

/-! ## Entry points -/

section
variable (p : Params)

/-- `queueWithdrawal(address recipient, uint96 amount) returns (bytes32 actionId)`. -/
def queueC : Cmd := .block [
  .require (.isz (.env .value)) Err.InvalidInput,
  .require (le 68 (.env .cdsize)) Err.InvalidInput,
  .require (eq (.env .caller) (.lit p.bridge)) Err.OnlyBridge,
  .set 1 (.cd 4),
  .set 2 (.cd 36),
  .require (v 1) Err.InvalidInput,
  .require (lt (v 1) (.lit (2 ^ 160))) Err.InvalidInput,
  .require (lt (v 2) (.lit (2 ^ 96))) Err.InvalidInput,
  .set 3 (.sload (.lit sReserved)),
  .require (le (v 3) (.env .balance)) Err.InsufficientVaultBalance (.ofList [v 2, 0]),
  .set 4 (.env .balance - v 3),
  .require (le (v 2) (v 4)) Err.InsufficientVaultBalance (.ofList [v 2, v 4]),
  .set 5 (.sload (.lit sEpoch)),
  .require (v 5) Err.NoPendingConfig,
  .set 6 (field (.sload (cfgSlot (v 5) 3)) 8 64),
  .set 7 (.sload (.lit sNonce) + 1),
  .require (lt (v 7) (.lit (2 ^ 64))) Err.InvalidInput,
  .require (lt now (.lit (2 ^ 63))) Err.InvalidInput,
  .set 8 (now + v 6),
  .require (lt (v 8) (.lit (2 ^ 64))) Err.InvalidInput,
  .set 9 (.isz (.sload (.lit knownBase + v 1))),
  .set 10 (.hash 128 (.ofList [v 1, v 2, v 4, v 9])),
  .sstore (.lit sReserved) (v 3 + v 2),
  .sstore (.lit sNonce) (v 7),
  .ite (v 9) (.sstore (.lit knownBase + v 1) 1) .skip,
  .sstore (actSlot (v 7) 0) (v 1 + shl (v 2) 160),
  .sstore (actSlot (v 7) 1) (now + shl (v 8) 64 + shl (v 5) 192 + .lit (2 ^ 224)),
  .sstore (actSlot (v 7) 2) (v 10),
  .log (.ofList [.lit Ev.ActionQueued, v 7, v 5]) (.ofList [v 10, v 8]),
  .ret (.ofList [v 7])]

/-- Pay the action `v 1` with packed word `v 2`: `v 12` is `recipient | amount << 160`, `v 13` the wei
owed before. `flag` is added to the packed word. -/
def payCmds (flag : Nat) : List Cmd := [
  .sstore (actSlot (v 1) 1) (v 2 + .lit flag),
  .sstore (.lit sReserved) (v 13 - shr (v 12) 160),
  .log (.ofList [.lit Ev.WithdrawalReleased, v 1, field (v 12) 0 160]) (.ofList [shr (v 12) 160]),
  .pay (field (v 12) 0 160) (shr (v 12) 160) Err.TransferFailed,
  .stop]

/-- What follows a verified claim: `v 14` is the verdict byte. -/
def verdictC : Cmd := .ite (eq (v 14) 1)
  (.block (payCmds (2 ^ 224 + 2 ^ 232)))
  (.block [
    .set 19 (now + .lit p.lock),
    .sstore (actSlot (v 1) 1) (v 2 + .lit (2 ^ 224) + shl (v 19) 128),
    .log (.ofList [.lit Ev.WithdrawalLocked, v 1]) (.ofList [v 19, 1]),
    .stop])

/-- The verifier of the action's epoch is asked about the digest `v 9` with the evidence at
`v 10, v 11`; `v 15, v 16` are the epoch's verifier word and mask, `v 12` the action's first word. -/
def askC : Cmd := .block [
  .call true (field (v 15) 0 160) Sel.verifyInference (.ofList [v 9, 64, v 11]) (some (v 10, v 11)) [17, 18]
    Err.InvalidInferenceVerification (.ofList [v 9]),
  .require (eq (v 17) 1) Err.InvalidInferenceVerification (.ofList [v 9]),
  .require (v 18) Err.DisallowedAssuranceClass (.ofList [v 18, v 16]),
  .require (band (.bin .shr (v 16) (v 18)) 1) Err.DisallowedAssuranceClass (.ofList [v 18, v 16]),
  .require (.isz (band (eq (v 18) 3) (gt (shr (v 12) 160) (shr (v 15) 160)))) Err.OptimisticCapExceeded,
  .log (.ofList [.lit Ev.ActionSettled, v 1, v 9]) (.ofList [v 8, v 18]),
  verdictC p]

/-- The checks before the verifier is asked: pending, in time, a one-byte verdict, the claim's digest,
the evidence's range, the epoch's configuration. -/
def settleFront : List Cmd := reqPending ++ [
  .require (le now (v 4)) Err.ProofWindowExpired (.ofList [v 1, v 4, now])] ++
  bytesArg 36 5 6 ++ [
  .require (eq (v 6) 1) Err.UnsupportedVerdict,
  .set 14 (shr (.cd (v 5)) 248),
  .require (bor (eq (v 14) 1) (eq (v 14) 2)) Err.UnsupportedVerdict] ++
  digestCmds ++ bytesArg 68 10 11 ++ [
  .set 12 (.sload (actSlot (v 1) 0)),
  .set 13 (.sload (.lit sReserved)),
  .set 15 (.sload (cfgSlot (v 7) 0)),
  .set 16 (field (.sload (cfgSlot (v 7) 3)) 0 8)]

/-- `settleAction(bytes32 actionId, bytes output, bytes evidence)`. -/
def settleC : Cmd := settleFront.foldr .seq (askC p)

/-- `triggerFallback(bytes32 actionId)`. -/
def fallbackC : Cmd := .block (reqPending ++ [
  .require (gt now (v 4)) Err.ProofWindowNotExpired (.ofList [v 1, v 4, now]),
  .set 5 (field (v 2) 0 64 + .lit p.lock),
  .set 6 (now + .lit p.review),
  .ite (gt (v 5) (v 6)) .skip (.set 5 (v 6)),
  .sstore (actSlot (v 1) 1) (v 2 + .lit (2 * 2 ^ 224) + shl (v 5) 128),
  .log (.ofList [.lit Ev.ActionFallback, v 1]) (.ofList [now]),
  .log (.ofList [.lit Ev.WithdrawalLocked, v 1]) (.ofList [v 5, 0]),
  .stop])

/-- `releaseUnlocked(bytes32 actionId)`: anyone, once the review is over. -/
def releaseC : Cmd := .block (reqId ++ [
  .require (v 3) Err.ActionNotFound (.ofList [v 1]),
  .set 4 (field (v 2) 128 64),
  .require (v 4) Err.WithdrawalNotLocked (.ofList [v 1]),
  .require (.isz (shr (v 2) 232)) Err.WithdrawalNotLocked (.ofList [v 1]),
  .require (.isz (eq (v 3) 4)) Err.WithdrawalNotLocked (.ofList [v 1]),
  .require (le (v 4) now) Err.WithdrawalNotUnlockable (.ofList [v 1, v 4, now]),
  .set 12 (.sload (actSlot (v 1) 0)),
  .set 13 (.sload (.lit sReserved))] ++ payCmds (2 ^ 232))

/-- `cancelWithdrawal(bytes32 actionId)`: the council, until the review is over. The amount returns to
the vault's free balance. -/
def cancelC : Cmd := .block (reqId ++ [
  .require (eq (.env .caller) (.lit p.council)) Err.OnlyCouncil,
  .require (v 3) Err.WithdrawalNotLocked (.ofList [v 1]),
  .require (.isz (shr (v 2) 232)) Err.WithdrawalNotLocked (.ofList [v 1]),
  .require (lt (v 3) 4) Err.WithdrawalNotLocked (.ofList [v 1]),
  .set 4 (field (v 2) 128 64),
  .require (bor (.isz (v 4)) (lt now (v 4))) Err.WithdrawalNotLocked (.ofList [v 1]),
  .sstore (actSlot (v 1) 1) (v 2 + shl (4 - v 3) 224),
  .sstore (.lit sReserved) (.sload (.lit sReserved) - shr (.sload (actSlot (v 1) 0)) 160),
  .log (.ofList [.lit Ev.WithdrawalCancelled, v 1]) .nil,
  .stop])

/-- `proposeConfig((address verifier, bytes32 model, bytes32 policy, uint8 mask, uint64 grace, uint96 cap))`. -/
def proposeC : Cmd := .block [
  .require (.isz (.env .value)) Err.InvalidInput,
  .require (le 196 (.env .cdsize)) Err.InvalidInput,
  .require (eq (.env .caller) (.lit p.council)) Err.OnlyCouncil,
  .set 1 (.cd 4),
  .set 2 (.cd 100),
  .set 3 (.cd 132),
  .set 4 (.cd 164),
  .require (lt (v 1) (.lit (2 ^ 160))) Err.InvalidInput,
  .require (lt (v 4) (.lit (2 ^ 96))) Err.InvalidInput,
  .require (v 3) Err.InvalidGracePeriod,
  .require (lt (v 3) (.lit (2 ^ 32))) Err.InvalidGracePeriod,
  .require (v 2) Err.InvalidAssuranceMask (.ofList [v 2]),
  .require (lt (v 2) 64) Err.InvalidAssuranceMask (.ofList [v 2]),
  .require (.isz (band (v 2) 1)) Err.InvalidAssuranceMask (.ofList [v 2]),
  .set 5 (.sload (.lit sEpoch) + 1),
  .require (lt (v 5) (.lit (2 ^ 32))) Err.InvalidInput,
  .require (lt now (.lit (2 ^ 63))) Err.InvalidInput,
  .set 6 (now + .lit p.delay),
  .call true (v 1) Sel.supportedAssuranceClasses .nil none [7] Err.InvalidVerifierContract (.ofList [v 1]),
  .require (.isz (band (v 7) 1)) Err.InvalidVerifierContract (.ofList [v 1]),
  .require (band (v 7) (v 2)) Err.InvalidVerifierContract (.ofList [v 1]),
  .sstore (cfgSlot (v 5) 0) (v 1 + shl (v 4) 160),
  .sstore (cfgSlot (v 5) 1) (.cd 36),
  .sstore (cfgSlot (v 5) 2) (.cd 68),
  .sstore (cfgSlot (v 5) 3) (v 2 + shl (v 3) 8 + shl (v 6) 72),
  .log (.ofList [.lit Ev.ConfigProposed, v 5, v 1]) (.ofList [.cd 36, .cd 68, v 2, v 3, v 6]),
  .stop]

/-- `applyConfig()`: anyone, once the proposal's delay is over. -/
def applyC : Cmd := .block [
  .require (.isz (.env .value)) Err.InvalidInput,
  .set 1 (.sload (.lit sEpoch) + 1),
  .require (lt (v 1) (.lit (2 ^ 32))) Err.NoPendingConfig,
  .set 2 (.sload (cfgSlot (v 1) 3)),
  .set 3 (field (v 2) 72 64),
  .require (v 3) Err.NoPendingConfig,
  .require (le (v 3) now) Err.ConfigTimelockNotElapsed (.ofList [v 3, now]),
  .sstore (.lit sEpoch) (v 1),
  .log (.ofList [.lit Ev.ConfigApplied, v 1, field (.sload (cfgSlot (v 1) 0)) 0 160])
    (.ofList [.sload (cfgSlot (v 1) 1), .sload (cfgSlot (v 1) 2), field (v 2) 0 8, field (v 2) 8 64]),
  .stop]

/-- `claimDigestOf(bytes32 actionId, bytes output) view returns (bytes32)`. -/
def claimDigestOfC : Cmd := .block (reqId ++ [
  .require (v 3) Err.ActionNotFound (.ofList [v 1])] ++ bytesArg 36 5 6 ++ digestCmds ++ [.ret (.ofList [v 9])])

/-- `getActionState(bytes32 actionId) view returns (uint8, uint32, bytes32, uint64)`; all zero for an
unknown action. -/
def stateC : Cmd := .block [
  .require (le 36 (.env .cdsize)) Err.InvalidInput,
  .set 1 (.cd 4),
  .ite (lt (v 1) (.lit (2 ^ 64))) .skip (.ret (.ofList [0, 0, 0, 0])),
  .set 2 (.sload (actSlot (v 1) 1)),
  .ret (.ofList [field (v 2) 224 8, field (v 2) 192 32, .sload (actSlot (v 1) 2), field (v 2) 64 64])]

/-- The entry points, by selector. -/
def routes : List (Nat × Cmd) := [
  (Sel.settleAction, settleC p), (Sel.queueWithdrawal, queueC p), (Sel.triggerFallback, fallbackC p),
  (Sel.releaseUnlocked, releaseC), (Sel.cancelWithdrawal, cancelC p), (Sel.proposeConfig, proposeC p),
  (Sel.applyConfig, applyC), (Sel.claimDigestOf, claimDigestOfC), (Sel.getActionState, stateC),
  (Sel.supportsInterface, supports [iERC165, iInferenceActionGate]),
  (Sel.currentEpoch, .ret (.ofList [.sload (.lit sEpoch)])),
  (Sel.reservedBalance, .ret (.ofList [.sload (.lit sReserved)]))]

/-- **The contract.** Empty call data accepts ETH into the vault. -/
def gate : Cmd := .ite (lt (.env .cdsize) 4)
  (.ite (.env .cdsize) (.revert Err.InvalidInput .nil) .stop)
  (.seq (.set 0 (shr (.cd 0) 224)) (dispatch (routes p)))

end

end Dreggference.Evm.Erc8551.Gate
