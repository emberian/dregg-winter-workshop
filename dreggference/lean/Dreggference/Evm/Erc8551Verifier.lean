-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551GateSound

/-!
# An ERC-8551 verifier over the workshop's proof verifier: proofs, settled proofs, and refutable bonds

`verifier p` implements `IInferenceVerifier` and `IAsyncInferenceVerifier`. It has no owner and no
setting: the proof verifier, the three verifying keys, the model, the policy, the bond and the periods
are constants of its code, so nothing an action was queued under can change (the gap the draft's
discussion raises about mutable signer sets). A claim is established in one of three ways:

* **`ValidityProof` (1)**: a proof of the withdrawal screen `claimVk` (`PanZk.Zkvm.WithdrawalScreen`), a circuit with
  the pinned model's weights as constants. The evidence opens the claim: the contract hashes the withdrawal, the
  verdict and the context itself and compares with the digest, then asks for a proof whose public words are the
  digest, that withdrawal and that verdict (`screenRoot`). It is checked in the same call, or once by `settleProof`
  and then read from storage;
* **`WrappedValidityProof` (2)**: membership in a batch of 1,024 claims whose root was settled by one proof of the
  circuit `batchVk` (a recursion, so the draft's class 2 and not 1);
* **`Optimistic` (3)**: an assertion bonded in `$DREGG` that nobody refuted in `period` seconds.

## What the pinned proof verifier must be

`verifyReceipt(vk, root, envelope)` must check a complete proof of the circuit `vk` on public words whose
encoding hashes to `root`; `KeccakSlabVerifier` does (constraint system and commitment). The bare
`WhirKeccakVerifier` has the same signature and is **not** one: it checks that a committed polynomial opens
at claims carried in the proof, with the transcript started from `root`, and says nothing about a
circuit. Anyone could answer it for any digest (`tooth_bare_opening_proves_nothing`).

## Refuting an assertion

An assertion publishes, in the call that makes it, the input bytes and the commitment to the state after every
layer. The first of those commitments that is wrong follows one that is right, and whoever has the
public weights and the input can compute the right state there. So no response round and no data
request is needed: one call gives the layer, the true next commitment and a proof of the circuit
`stepVk` that the model takes the one to the other. The proof is bound to the caller, so it is of no use to
whoever copies it from the mempool. The bond is split: a tenth to the caller, the rest to an
address nobody holds. A refuted digest can be asserted again, so a false assertion cannot block a claim.
-/

namespace Dreggference.Evm.Erc8551.Verifier
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Gate
set_option autoImplicit false

structure Params where
  proofVerifier : Nat
  claimVk : Nat
  batchVk : Nat
  stepVk : Nat
  model : Nat
  policy : Nat
  /-- The word of the circuit `claimVk` that holds the verdict. -/
  verdictWord : Nat
  /-- Layers of the model: an assertion carries `layers + 1` commitments. -/
  layers : Nat
  token : Nat
  bond : Nat
  /-- Seconds in which an assertion can be refuted. -/
  period : Nat
  proofVerifier_lt : proofVerifier < 2 ^ 160
  token_lt : token < 2 ^ 160
  keys_lt : claimVk < 2 ^ 256 ∧ batchVk < 2 ^ 256 ∧ stepVk < 2 ^ 256 ∧ model < 2 ^ 256 ∧ policy < 2 ^ 256
  verdictWord_lt : verdictWord < 2 ^ 16
  layers_lt : layers < 2 ^ 16
  layers_pos : 0 < layers
  bond_lt : bond < 2 ^ 128
  period_lt : period < 2 ^ 32
  period_pos : 0 < period

/-! ## Statements -/

/-- The digest of the public words of a proof: words `0 .. 3` of the circuit hold `d`, eight bytes each. In
bytes, `keccak (01 00 ‖ keccak (04 00 ‖ (i ‖ d[8 i .. 8 i + 8]) for i < 4))`, the encoding of `KeccakSlabFront`. -/
def statement (d : Exp) : Exp :=
  let inner : Exp := .hash 42 (.ofList [
    .lit (0x0400 * 2 ^ 240) + shl (shr d 192) 160 + .lit (0x0100 * 2 ^ 144) + shl (band (shr d 128) (.lit (2 ^ 64 - 1))) 80 +
      .lit (0x0200 * 2 ^ 64) + band (shr d 64) (.lit (2 ^ 64 - 1)),
    .lit (0x0300 * 2 ^ 240) + shl (band d (.lit (2 ^ 64 - 1))) 176])
  .hash 34 (.ofList [.lit (0x0100 * 2 ^ 240) + shr inner 16, shl inner 240])

/-! ## The statement of the screen

Its public words are eleven pairs of a word index and eight bytes, lowest first: the digest (words `0 .. 3`), the
last 24 bytes of the recipient's word (`4 .. 6`), the amount and the balance in units of `2^40` wei, the flag of a new
recipient as all ones, and the verdict. The four words below are those 112 bytes. -/

/-- A word index as the two bytes the statement has. -/
def le16 (i : Nat) : Nat := i % 256 * 256 + i / 256

/-- Bits `[40, 96)` of `x`, the lowest byte first, in eight bytes. -/
def swapE (x : Exp) : Exp :=
  ((List.range 7).map fun t => shl (field x (40 + 8 * t) 8) (8 * (7 - t))).foldl (· + ·) (.lit 0)

def limbE (x : Exp) (k : Nat) : Exp := field x (64 * k) 64

/-- The four words, for the digest `d` and the opened withdrawal. -/
def screenWords (last : Nat) (d recipient amount balance isNew verdict : Exp) : List Exp := [
  .lit (le16 11 * 2 ^ 240 + le16 0 * 2 ^ 224 + le16 1 * 2 ^ 144 + le16 2 * 2 ^ 64) + shl (limbE d 3) 160 + shl (limbE d 2) 80 + limbE d 1,
  .lit (le16 3 * 2 ^ 240 + le16 4 * 2 ^ 160 + le16 5 * 2 ^ 80 + le16 6) + shl (limbE d 0) 176 + shl (limbE recipient 2) 96 +
    shl (limbE recipient 1) 16,
  .lit (le16 7 * 2 ^ 176 + le16 8 * 2 ^ 96 + le16 9 * 2 ^ 16) + shl (limbE recipient 0) 192 + shl (swapE amount) 112 +
    shl (swapE balance) 32 + isNew * .lit (2 ^ 16 - 1),
  .lit (le16 last * 2 ^ 192) + shl (isNew * .lit (2 ^ 48 - 1)) 208 + shl verdict 184]

/-- The statement digest of `KeccakSlabFront` for one block of public words with the given hash. -/
def rootE (inner : Exp) : Exp := .hash 34 (.ofList [.lit (0x0100 * 2 ^ 240) + shr inner 16, shl inner 240])

def batchTag : Nat := 0x01
def stepTag : Nat := 0x02
def leafTag : Nat := 0x03
def nodeTag : Nat := 0x04

/-! ## Storage: one word per settled digest, two per assertion

Keyed by `keccak (key ‖ map)`: `1` the class a digest was settled in, `2` the class a batch root was settled in,
`3` an assertion's `asserter | resolvesAt << 160 | status << 224`, `4` the hash of its trace. -/

def mapSlot (k : Exp) (m : Nat) : Exp := .hash 64 (.ofList [k, .lit m])

/-- `verifyReceipt(vk, root, envelope)` on the pinned verifier returned `true`. -/
def checkRoot (p : Params) (vk : Nat) (root : Exp) (off len ok : Fin 48) : List Cmd := [
  .call true (.lit p.proofVerifier) Sel.verifyReceipt (.ofList [.lit vk, root, 96, v len]) (some (v off, v len)) [ok] Err.ProofRejected,
  .require (eq (v ok) 1) Err.ProofRejected]

/-- The same for a circuit whose public words are one digest. -/
def checkProof (p : Params) (vk : Nat) (d : Exp) (off len ok : Fin 48) : List Cmd := checkRoot p vk (statement d) off len ok

/-- A proof of the screen for the digest `v 1`. The evidence at `v 2`, `v 3` bytes long, is `abi (recipient, amount,
balance, isNew, verdict, context)` and then the envelope: the words open the digest, as the gate computed it, and
the envelope is a proof on them. -/
def checkScreen (p : Params) : List Cmd := [
  .require (le 192 (v 3)) Err.InvalidInput,
  .set 20 (.cd (v 2)),
  .set 21 (.cd (v 2 + 32)),
  .set 22 (.cd (v 2 + 64)),
  .set 23 (.cd (v 2 + 96)),
  .set 24 (.cd (v 2 + 128)),
  .require (lt (v 20) (.lit (2 ^ 160))) Err.InvalidInput,
  .require (lt (v 21) (.lit (2 ^ 96))) Err.InvalidInput,
  .require (lt (v 22) (.lit (2 ^ 96))) Err.InvalidInput,
  .require (lt (v 23) 2) Err.InvalidInput,
  .require (lt (v 24) 256) Err.InvalidInput,
  .require (eq (v 1) (.hash 192 (.ofList [.lit claimTypehash, .lit p.model, .hash 128 (.ofList [v 20, v 21, v 22, v 23]),
    .hash 1 (.ofList [shl (v 24) 248]), .lit p.policy, .cd (v 2 + 160)]))) Err.InvalidInput,
  .set 25 (.hash 112 (.ofList (screenWords p.verdictWord (v 1) (v 20) (v 21) (v 22) (v 23) (v 24)))),
  .set 26 (v 2 + 192),
  .set 27 (v 3 - 192)] ++ checkRoot p p.claimVk (rootE (v 25)) 26 27 8

/-- `v 1` the digest, `v 2, v 3` the evidence. -/
def digestAndBytes (min : Nat) : List Cmd := [
  .require (.isz (.env .value)) Err.InvalidInput,
  .require (le (.lit min) (.env .cdsize)) Err.InvalidInput,
  .set 1 (.cd 4)] ++ bytesArg 36 2 3

/-- One level of the path: `v 5` the running hash, `v 6` the remaining index. -/
def climb (k : Nat) : List Cmd := [
  .set 7 (.cd (v 2 + .lit (64 + 32 * k))),
  .ite (band (v 6) 1)
    (.set 5 (.hash 96 (.ofList [.lit nodeTag, v 7, v 5])))
    (.set 5 (.hash 96 (.ofList [.lit nodeTag, v 5, v 7]))),
  .set 6 (shr (v 6) 1)]

section
variable (p : Params)

/-- The class of the digest `v 1` on the evidence `v 2, v 3`, in `v 4`; `0` when it is not established. With
no evidence, what is settled; with 384 bytes, a batch root, an index and ten siblings; else an opened claim and its proof. -/
def classCmds : List Cmd := [
  .ite (v 3)
    (.ite (eq (v 3) 384)
      (.block ([.set 5 (.hash 64 (.ofList [.lit leafTag, v 1])), .set 6 (.cd (v 2 + 32))] ++
        (List.range 10).flatMap climb ++ [
        .ite (eq (v 5) (.cd (v 2))) (.set 4 (.sload (mapSlot (v 5) 2))) (.set 4 0)]))
      (.block (checkScreen p ++ [.set 4 1])))
    (.block [
      .set 4 (.sload (mapSlot (v 1) 1)),
      .ite (v 4) .skip (.block [
        .set 9 (.sload (mapSlot (v 1) 3)),
        .ite (band (eq (shr (v 9) 224) 1) (le (field (v 9) 160 64) now)) (.set 4 3) .skip])])]

/-- `verifyInference(bytes32, bytes) view returns (bool, uint8)`. -/
def verifyC : Cmd := .block (digestAndBytes 100 ++ classCmds p ++ [.ret (.ofList [.isz (.isz (v 4)), v 4])])

/-- `getSettlementStatus(bytes32, bytes) view returns (uint8 status, uint8 assurance, uint64 finalizedAt)`. -/
def statusC : Cmd := .block (digestAndBytes 100 ++ classCmds p ++ [
  .set 9 (.sload (mapSlot (v 1) 3)),
  .ite (v 4) (.ret (.ofList [3, v 4, .bin .mul (eq (v 4) 3) (field (v 9) 160 64)]))
    (.ite (v 3) (.ret (.ofList [0, 0, 0])) (.ret (.ofList [shr (v 9) 224, 0, field (v 9) 160 64])))])

/-- `settleProof(bytes32 claimDigest, bytes evidence)`: anyone; the claim can then be read with no evidence. -/
def settleProofC : Cmd := .block (digestAndBytes 100 ++ checkScreen p ++ [
  .sstore (mapSlot (v 1) 1) 1,
  .log (.ofList [.lit Ev.ClaimSettled, v 1, 1, v 1]) .nil,
  .stop])

/-- `settleBatch(bytes32 root, bytes envelope)`: anyone, with a proof that every leaf is an established claim. -/
def settleBatchC : Cmd := .block (digestAndBytes 100 ++ [
  .set 10 (.hash 64 (.ofList [.lit batchTag, v 1]))] ++ checkProof p p.batchVk (v 10) 2 3 8 ++ [
  .sstore (mapSlot (v 1) 2) 2,
  .log (.ofList [.lit Ev.ClaimSettled, 0, 2, v 1]) .nil,
  .stop])

/-- Bytes of a trace: the context and the `layers + 1` commitments. -/
def traceLen : Nat := 32 * (p.layers + 2)

/-- `initiateSettlement(bytes32 claimDigest, bytes payload)`. The payload is the trace (context, commitments
`s_0 .. s_layers`) and then the input bytes. The claim is of the pinned model and policy, `s_0` is the hash of the
input bytes, `s_layers` the output commitment. Takes the bond from the caller. -/
def initiateC : Cmd := .block (digestAndBytes 100 ++ [
  .require (le (.lit (traceLen p)) (v 3)) Err.BadTrace,
  .set 4 (.cd (v 2 + 32)),
  .require (eq (v 4) (.hashCd (v 2 + .lit (traceLen p)) (v 3 - .lit (traceLen p)))) Err.BadTrace,
  .require (eq (v 1) (.hash 192 (.ofList [.lit claimTypehash, .lit p.model, v 4, .cd (v 2 + .lit (traceLen p - 32)), .lit p.policy, .cd (v 2)])))
    Err.InvalidInput,
  .require (.isz (.sload (mapSlot (v 1) 1))) Err.SettlementAlreadyExists (.ofList [v 1]),
  .set 5 (shr (.sload (mapSlot (v 1) 3)) 224),
  .require (bor (.isz (v 5)) (eq (v 5) 2)) Err.SettlementAlreadyExists (.ofList [v 1]),
  .require (lt now (.lit (2 ^ 63))) Err.InvalidInput,
  .set 6 (now + .lit p.period),
  .set 7 (.hashCd (v 2) (.lit (traceLen p))),
  .sstore (mapSlot (v 1) 3) (.env .caller + shl (v 6) 160 + .lit (2 ^ 224)),
  .sstore (mapSlot (v 1) 4) (v 7),
  .log (.ofList [.lit Ev.SettlementInitiated, v 1, 3]) (.ofList [v 6, v 7]),
  .call false (.lit p.token) Sel.transferFrom (.ofList [.env .caller, .env .self, .lit p.bond]) none [8] Err.BondTransferFailed,
  .require (eq (v 8) 1) Err.BondTransferFailed,
  .ret (.ofList [v 7, v 6])])

/-- `finalizeOptimistic(bytes32 claimDigest)`: anyone, after the window; the bond goes back to the asserter. A
claim that a proof settled meanwhile keeps the proof's class. -/
def finalizeC : Cmd := .block [
  .require (.isz (.env .value)) Err.InvalidInput,
  .require (le 36 (.env .cdsize)) Err.InvalidInput,
  .set 1 (.cd 4),
  .set 9 (.sload (mapSlot (v 1) 3)),
  .require (eq (shr (v 9) 224) 1) Err.SettlementNotFinalized (.ofList [v 1]),
  .require (le (field (v 9) 160 64) now) Err.SettlementNotFinalized (.ofList [v 1]),
  .ite (.sload (mapSlot (v 1) 1)) .skip (.sstore (mapSlot (v 1) 1) 3),
  .sstore (mapSlot (v 1) 3) (v 9 + .lit (2 * 2 ^ 224)),
  .log (.ofList [.lit Ev.ClaimSettled, v 1, 3, v 1]) .nil,
  .call false (.lit p.token) Sel.transfer (.ofList [field (v 9) 0 160, .lit p.bond]) none [8] Err.BondTransferFailed,
  .require (eq (v 8) 1) Err.BondTransferFailed,
  .stop]

/-- Where nine tenths of a refuted bond go. -/
def burnAddress : Nat := 0xdead

/-- `refuteStep(bytes32 claimDigest, uint256 layer, bytes32 next, bytes trace, bytes envelope)`: anyone, inside the
window, with a proof that the model's layer `layer` takes the asserted `s_layer` to `next`, when the assertion
said something else. -/
def refuteC : Cmd := .block ([
  .require (.isz (.env .value)) Err.InvalidInput,
  .require (le 228 (.env .cdsize)) Err.InvalidInput,
  .set 1 (.cd 4),
  .set 12 (.cd 36),
  .set 13 (.cd 68),
  .set 9 (.sload (mapSlot (v 1) 3)),
  .require (eq (shr (v 9) 224) 1) Err.SettlementNotFinalized (.ofList [v 1]),
  .require (lt now (field (v 9) 160 64)) Err.DisputeWindowClosed (.ofList [v 1, field (v 9) 160 64]),
  .require (lt (v 12) (.lit p.layers)) Err.BadTrace] ++ bytesArg 100 2 3 ++ [
  .require (eq (v 3) (.lit (traceLen p))) Err.BadTrace,
  .require (eq (.hashCd (v 2) (v 3)) (.sload (mapSlot (v 1) 4))) Err.BadTrace,
  .set 14 (.cd (v 2 + 32 + shl (v 12) 5)),
  .require (.isz (eq (v 13) (.cd (v 2 + 64 + shl (v 12) 5)))) Err.StepNotFalse] ++ bytesArg 132 10 11 ++ [
  .set 15 (.hash 224 (.ofList [.lit stepTag, .lit p.model, .lit p.policy, v 12, v 14, v 13, .env .caller]))] ++
  checkProof p p.stepVk (v 15) 10 11 8 ++ [
  .sstore (mapSlot (v 1) 3) (v 9 + .lit (2 ^ 224)),
  .log (.ofList [.lit Ev.ClaimDisputed, v 1, .env .caller]) (.ofList [v 15]),
  .call false (.lit p.token) Sel.transfer (.ofList [.env .caller, .lit (p.bond / 10)]) none [8] Err.BondTransferFailed,
  .require (eq (v 8) 1) Err.BondTransferFailed,
  .call false (.lit p.token) Sel.transfer (.ofList [.lit burnAddress, .lit (p.bond - p.bond / 10)]) none [8] Err.BondTransferFailed,
  .require (eq (v 8) 1) Err.BondTransferFailed,
  .stop])

def routes : List (Nat × Cmd) := [
  (Sel.verifyInference, verifyC p), (Sel.settleProof, settleProofC p), (Sel.settleBatch, settleBatchC p),
  (Sel.initiateSettlement, initiateC p), (Sel.refuteStep, refuteC p), (Sel.finalizeOptimistic, finalizeC p),
  (Sel.getSettlementStatus, statusC p), (Sel.supportedAssuranceClasses, .ret (.ofList [0b1110])),
  (Sel.supportsInterface, supports [iERC165, iInferenceVerifier, iAsyncInferenceVerifier])]

/-- **The contract.** -/
def verifier : Cmd := .seq (.set 0 (shr (.cd 0) 224)) (dispatch (routes p))

end

end Dreggference.Evm.Erc8551.Verifier
