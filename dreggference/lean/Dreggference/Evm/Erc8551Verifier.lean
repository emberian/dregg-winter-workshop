-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551Pack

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
* **`WrappedValidityProof` (2)**: membership in a tree of claims whose root one proof settled. The proof is of `batchVk`
  (`PanZk.Zkvm.WithdrawalScreenBatch`), eight copies of the screen: `settleBatch` opens the eight claims, computes the
  tree's root and the public words from the same openings, and asks for one proof on them all. A claim is then read by
  its path, ten siblings;
* **`Optimistic` (3)**: an assertion bonded in `$DREGG` that nobody refuted in `period` seconds.

## What the pinned proof verifier must be

`verifyReceipt(vk, root, envelope)` must check a complete proof of the circuit `vk` on public words whose
encoding hashes to `root`; `KeccakSlabVerifier` does (constraint system and commitment). The bare
`WhirKeccakVerifier` has the same signature and is **not** one: it checks that a committed polynomial opens
at claims carried in the proof, with the transcript started from `root`, and says nothing about a
circuit. Anyone could answer it for any digest (`tooth_bare_opening_proves_nothing`).

## Refuting an assertion

The model has two layers (`PanZk.Zkvm.InferenceRefuteStep`), so three states: the withdrawal, the units, the verdict. An
assertion publishes, in the call that makes it, the input bytes and the commitment to each state, the hash of its words
(of its one byte for the verdict). The first of those commitments that is wrong follows one that is right, and whoever has
the public weights and the input can compute the right state there. So no response round and no data request is needed: one
call names the layer, opens the asserted state before it and the true one after it, and carries a proof of the circuit
`stepVk` that the layer takes the one to the other. The proof is bound to the caller, so it is of no use to whoever copies
it from the mempool. The bond is split: a tenth to the caller, the rest to an address nobody holds. A refuted digest can be
asserted again, so a false assertion cannot block a claim.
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
  /-- The word of the circuit `claimVk`, and of each copy in `batchVk`, that holds the verdict. -/
  verdictWord : Nat
  /-- Words from one copy to the next in `batchVk`. -/
  stride : Nat
  /-- The words of the circuit `stepVk` that hold the units it computes, and its verdict. -/
  stepUnit : Fin 3 → Nat
  stepVerdict : Nat
  token : Nat
  bond : Nat
  /-- Seconds in which an assertion can be refuted. -/
  period : Nat
  proofVerifier_lt : proofVerifier < 2 ^ 160
  token_lt : token < 2 ^ 160
  keys_lt : claimVk < 2 ^ 256 ∧ batchVk < 2 ^ 256 ∧ stepVk < 2 ^ 256 ∧ model < 2 ^ 256 ∧ policy < 2 ^ 256
  words_lt : verdictWord < 2 ^ 12 ∧ stride ≤ 2 ^ 12 ∧ (∀ i, stepUnit i < 2 ^ 16) ∧ stepVerdict < 2 ^ 16
  bond_lt : bond < 2 ^ 128
  period_lt : period < 2 ^ 32
  period_pos : 0 < period

/-- Layers of the model: an assertion carries `layers + 1` commitments. -/
def layers : Nat := 2

/-! ## Openings and statements

An opening is `abi (recipient, amount, balance, isNew, verdict, context)` in the call data. The words of a withdrawal in a
circuit are the last 24 bytes of the recipient's word, the amount and the balance in units of `2^40` wei, and the flag of a
new recipient as all ones; then its verdict. -/

/-- The word `j` of the call data at `v b + o`. -/
def at' (b : Fin 48) (o j : Nat) : Exp := .cd (v b + .lit (o + 32 * j))

/-- Not zero when none of these is. -/
def allE : List Exp → Exp
  | [] => 1
  | e :: es => band e (allE es)

def withdrawalConds (b : Fin 48) (o : Nat) : List Exp :=
  [lt (at' b o 0) (.lit (2 ^ 160)), lt (at' b o 1) (.lit (2 ^ 96)), lt (at' b o 2) (.lit (2 ^ 96)), lt (at' b o 3) 2]

/-- The fields of an opening are in range. -/
def openingConds (b : Fin 48) (o : Nat) : List Exp := withdrawalConds b o ++ [lt (at' b o 4) 256]

/-- The hash of a withdrawal: `s_0` of an assertion, and a claim's input commitment. -/
def inputE (b : Fin 48) (o : Nat) : Exp := .hash 128 (.ofList [at' b o 0, at' b o 1, at' b o 2, at' b o 3])
def verdictE (x : Exp) : Exp := .hash 1 (.ofList [shl x 248])

/-- The digest of the claim that an opening is of. -/
def digestE (p : Params) (b : Fin 48) (o : Nat) : Exp :=
  .hash 192 (.ofList [.lit claimTypehash, .lit p.model, inputE b o, verdictE (at' b o 4), .lit p.policy, at' b o 5])

/-- Words `0 .. 3`: the bytes of a digest. -/
def digestEntries (d : Exp) : List (Nat × Exp) := [(0, limbE d 3), (1, limbE d 2), (2, limbE d 1), (3, limbE d 0)]

def withdrawalEntries (w : Nat) (b : Fin 48) (o : Nat) : List (Nat × Exp) := [
  (w + 4, limbE (at' b o 0) 2), (w + 5, limbE (at' b o 0) 1), (w + 6, limbE (at' b o 0) 0),
  (w + 7, swapE (at' b o 1) 40 7), (w + 8, swapE (at' b o 2) 40 7), (w + 9, at' b o 3 * .lit (2 ^ 64 - 1))]

/-- A copy of the screen whose words start at `w`. -/
def screenEntries (p : Params) (w : Nat) (b : Fin 48) (o : Nat) : List (Nat × Exp) :=
  withdrawalEntries w b o ++ [(w + p.verdictWord, shl (at' b o 4) 56)]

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

/-- A proof of the screen for the digest `v 1`. The evidence at `v 2`, `v 3` bytes long, is an opening of the digest, as the
gate computed it, and then the envelope of a proof on the digest, the withdrawal and the verdict. -/
def checkScreen (p : Params) : List Cmd := [
  .require (le 192 (v 3)) Err.InvalidInput,
  .require (allE (openingConds 2 0)) Err.InvalidInput,
  .require (eq (v 1) (digestE p 2 0)) Err.InvalidInput,
  .set 25 (blockHash (digestEntries (v 1) ++ screenEntries p 0 2 0)),
  .set 26 (v 2 + 192),
  .set 27 (v 3 - 192)] ++ checkRoot p p.claimVk (rootE (v 25)) 26 27 8

/-! ## The tree of a batch -/

/-- Claims of a batch (`2^3`), and the levels above their subtree: the tree has 1,024 leaves, the others empty. -/
def batchLog : Nat := 3
def spareLevels : Nat := 7

def leafE (d : Exp) : Exp := .hash 64 (.ofList [.lit leafTag, d])
def nodeE (a b : Exp) : Exp := .hash 96 (.ofList [.lit nodeTag, a, b])

/-- The root over the leaves `i .. i + 2^k - 1`. -/
def treeE (leaves : Nat → Exp) : Nat → Nat → Exp
  | 0, i => leaves i
  | k + 1, i => nodeE (treeE leaves k i) (treeE leaves k (i + 2 ^ k))

def spareE (e : Exp) : Nat → Exp
  | 0 => e
  | n + 1 => nodeE (spareE e n) 0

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

/-- `settleBatch(bytes32 root, bytes evidence)`: anyone, with the openings of the batch's claims, whose tree has this root,
and then the envelope of one proof of `batchVk` on every withdrawal and verdict. -/
def settleBatchC : Cmd := .block (digestAndBytes 100 ++ [
  .require (le (.lit (192 * 2 ^ batchLog)) (v 3)) Err.InvalidInput,
  .require (allE ((List.range (2 ^ batchLog)).flatMap fun k => openingConds 2 (192 * k))) Err.InvalidInput,
  .require (eq (v 1) (spareE (treeE (fun k => leafE (digestE p 2 (192 * k))) batchLog 0) spareLevels)) Err.InvalidInput,
  .set 25 (blockHash ((List.range (2 ^ batchLog)).flatMap fun k => screenEntries p (k * p.stride) 2 (192 * k))),
  .set 26 (v 2 + .lit (192 * 2 ^ batchLog)),
  .set 27 (v 3 - .lit (192 * 2 ^ batchLog))] ++ checkRoot p p.batchVk (rootE (v 25)) 26 27 8 ++ [
  .sstore (mapSlot (v 1) 2) 2,
  .log (.ofList [.lit Ev.ClaimSettled, 0, 2, v 1]) .nil,
  .stop])

/-- Bytes of a trace: the context and the `layers + 1` commitments. -/
def traceLen : Nat := 32 * (layers + 2)

/-- `initiateSettlement(bytes32 claimDigest, bytes payload)`. The payload is the trace (context, commitments
`s_0 .. s_layers`) and then the input bytes. The claim is of the pinned model and policy, `s_0` is the hash of the
input bytes, `s_layers` the output commitment. Takes the bond from the caller. -/
def initiateC : Cmd := .block (digestAndBytes 100 ++ [
  .require (le (.lit traceLen) (v 3)) Err.BadTrace,
  .set 4 (.cd (v 2 + 32)),
  .require (eq (v 4) (.hashCd (v 2 + .lit traceLen) (v 3 - .lit traceLen))) Err.BadTrace,
  .require (eq (v 1) (.hash 192 (.ofList [.lit claimTypehash, .lit p.model, v 4, .cd (v 2 + .lit (traceLen - 32)), .lit p.policy, .cd (v 2)])))
    Err.InvalidInput,
  .require (.isz (.sload (mapSlot (v 1) 1))) Err.SettlementAlreadyExists (.ofList [v 1]),
  .set 5 (shr (.sload (mapSlot (v 1) 3)) 224),
  .require (bor (.isz (v 5)) (eq (v 5) 2)) Err.SettlementAlreadyExists (.ofList [v 1]),
  .require (lt now (.lit (2 ^ 63))) Err.InvalidInput,
  .set 6 (now + .lit p.period),
  .set 7 (.hashCd (v 2) (.lit traceLen)),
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

/-- The states of an opened step at `v 10`: `abi (withdrawal, a, b, verdict)` with `a` and `b` three units each. The circuit
proves that `b` is the hidden layer of the withdrawal and the verdict the output layer of `a`. -/
def unitsE (k : Nat) : Exp := .hash 96 (.ofList [at' 10 0 (4 + 3 * k), at' 10 0 (5 + 3 * k), at' 10 0 (6 + 3 * k)])

def stepEntries (d : Exp) : List (Nat × Exp) := digestEntries d ++ withdrawalEntries 0 10 0 ++
  [(10, swapE (at' 10 0 4) 0 4), (11, swapE (at' 10 0 5) 0 4), (12, swapE (at' 10 0 6) 0 4),
    (p.stepUnit 0, swapE (at' 10 0 7) 0 4), (p.stepUnit 1, swapE (at' 10 0 8) 0 4), (p.stepUnit 2, swapE (at' 10 0 9) 0 4),
    (p.stepVerdict, shl (at' 10 0 10) 56)]

def stepOpeningLen : Nat := 352

def stepConds : List Exp := withdrawalConds 10 0 ++ (List.range 6).map (fun k => le (at' 10 0 (4 + k)) (.lit (2 ^ 30))) ++ [lt (at' 10 0 10) 256]

/-- `refuteStep(bytes32 claimDigest, uint256 layer, bytes32 next, bytes trace, bytes evidence)`: anyone, inside the
window, with the opening of a step whose input is the asserted state `layer` and whose output has the commitment `next`,
when the assertion said something else, and the envelope of a proof of that step. -/
def refuteC : Cmd := .block ([
  .require (.isz (.env .value)) Err.InvalidInput,
  .require (le 228 (.env .cdsize)) Err.InvalidInput,
  .set 1 (.cd 4),
  .set 12 (.cd 36),
  .set 13 (.cd 68),
  .set 9 (.sload (mapSlot (v 1) 3)),
  .require (eq (shr (v 9) 224) 1) Err.SettlementNotFinalized (.ofList [v 1]),
  .require (lt now (field (v 9) 160 64)) Err.DisputeWindowClosed (.ofList [v 1, field (v 9) 160 64]),
  .require (lt (v 12) (.lit layers)) Err.BadTrace] ++ bytesArg 100 2 3 ++ [
  .require (eq (v 3) (.lit traceLen)) Err.BadTrace,
  .require (eq (.hashCd (v 2) (v 3)) (.sload (mapSlot (v 1) 4))) Err.BadTrace,
  .set 14 (.cd (v 2 + 32 + shl (v 12) 5)),
  .require (.isz (eq (v 13) (.cd (v 2 + 64 + shl (v 12) 5)))) Err.StepNotFalse] ++ bytesArg 132 10 11 ++ [
  .require (le (.lit stepOpeningLen) (v 11)) Err.InvalidInput,
  .require (allE stepConds) Err.InvalidInput,
  .set 16 (inputE 10 0),
  .set 17 (unitsE 1),
  .ite (v 12) (.block [.set 16 (unitsE 0), .set 17 (verdictE (at' 10 0 10))]) .skip,
  .require (eq (v 14) (v 16)) Err.BadTrace,
  .require (eq (v 13) (v 17)) Err.BadTrace,
  .set 15 (.hash 224 (.ofList [.lit stepTag, .lit p.model, .lit p.policy, v 12, v 14, v 13, .env .caller])),
  .set 25 (blockHash (stepEntries p (v 15))),
  .set 26 (v 10 + .lit stepOpeningLen),
  .set 27 (v 11 - .lit stepOpeningLen)] ++ checkRoot p p.stepVk (rootE (v 25)) 26 27 8 ++ [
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
