-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.WpCmd
import Dsig.Tooth

/-!
# ERC-8551 (draft): claims, classes and identifiers

The constants and hashes of the draft "Verifiable Inference and Action Gating" (ethereum/ERCs pull
request 2340, `erc-8551.md`) for the contracts of `Erc8551ActionGate` and `Erc8551Verifier`: the
EIP-712 `claimDigest`, the single-use `actionContext`, assurance classes, selectors, errors and event
topics. The `#guard`s recompute every number from its signature, the three interface identifiers
from their selectors, and the draft's test vector.
-/

namespace Dreggference.Evm.Erc8551
open Jaune Dreggference.Evm Dreggference.Evm.Wp
set_option autoImplicit false

/-! ## Claims -/

/-- `keccak256("InferenceClaim(bytes32 modelCommitment,...,bytes32 context)")`. -/
def claimTypehash : Nat := 0x73d1bbebd7da8c2dd4802331c51ea06695dadc30ba44a5e548f80e4c6e8082de
/-- `keccak256("InferenceActionContext(uint256 chainId,address consumer,bytes32 actionId)")`. -/
def contextTypehash : Nat := 0x015b102bd856f6d3a94667ac45a2c60699ccf5663753c43a4cd05e57395bfb31

structure Claim where
  model : Nat
  input : Nat
  output : Nat
  policy : Nat
  context : Nat
  deriving DecidableEq, Repr

/-- `claimDigest`: the EIP-712 `hashStruct` of the claim. -/
def Claim.digest (c : Claim) : Nat := keccakNat (abi [claimTypehash, c.model, c.input, c.output, c.policy, c.context])

/-- `actionContext(consumer, actionId)`. -/
def actionContext (chain consumer id : Nat) : Nat := keccakNat (abi [contextTypehash, chain, consumer, id])

#guard keccak256Word (asciiBytes "InferenceClaim(bytes32 modelCommitment,bytes32 inputCommitment,bytes32 outputCommitment,bytes32 policyCommitment,bytes32 context)") == claimTypehash
#guard keccak256Word (asciiBytes "InferenceActionContext(uint256 chainId,address consumer,bytes32 actionId)") == contextTypehash
-- The draft's test vector.
#guard (Claim.mk 1 2 3 4 0).digest == 0x17a7b7af8c89505f5ab74c6233a7fc4d862ac9df4fa5e6986bb7d7caf56b6852

/-- `AssuranceClass`. -/
inductive Assurance where
  | unverified | validityProof | wrappedValidityProof | optimistic | teeAttested | signerAttested
  deriving DecidableEq, Repr

def Assurance.code : Assurance → Nat
  | .unverified => 0 | .validityProof => 1 | .wrappedValidityProof => 2
  | .optimistic => 3 | .teeAttested => 4 | .signerAttested => 5

/-! ## Selectors -/

namespace Sel
def verifyInference := 0x4d54a695
def supportedAssuranceClasses := 0x792d6a96
def initiateSettlement := 0x30c5b926
def getSettlementStatus := 0x6f8ccea3
def settleAction := 0xcfee2985
def triggerFallback := 0xf12084cd
def claimDigestOf := 0x47213676
def getActionState := 0x434bcf95
def supportsInterface := 0x01ffc9a7
def queueWithdrawal := 0x143c74a7
def releaseUnlocked := 0x4ef25c49
def cancelWithdrawal := 0x7213c5a0
def proposeConfig := 0xdfc281c6
def applyConfig := 0x5045f6ed
def currentEpoch := 0x76671808
def reservedBalance := 0xa1aabda6
def settleProof := 0x6a49c5cb
def settleBatch := 0xef97c7f5
def refuteStep := 0xf67c3210
def finalizeOptimistic := 0xea06180f
def verifyReceipt := 0x1cde29ca
def transfer := 0xa9059cbb
def transferFrom := 0x23b872dd

def table : List (String × Nat) := [
  ("verifyInference(bytes32,bytes)", verifyInference), ("supportedAssuranceClasses()", supportedAssuranceClasses),
  ("initiateSettlement(bytes32,bytes)", initiateSettlement), ("getSettlementStatus(bytes32,bytes)", getSettlementStatus),
  ("settleAction(bytes32,bytes,bytes)", settleAction), ("triggerFallback(bytes32)", triggerFallback),
  ("claimDigestOf(bytes32,bytes)", claimDigestOf), ("getActionState(bytes32)", getActionState),
  ("supportsInterface(bytes4)", supportsInterface), ("queueWithdrawal(address,uint96)", queueWithdrawal),
  ("releaseUnlocked(bytes32)", releaseUnlocked), ("cancelWithdrawal(bytes32)", cancelWithdrawal),
  ("proposeConfig((address,bytes32,bytes32,uint8,uint64,uint96))", proposeConfig), ("applyConfig()", applyConfig),
  ("currentEpoch()", currentEpoch), ("reservedBalance()", reservedBalance), ("settleProof(bytes32,bytes)", settleProof),
  ("settleBatch(bytes32,bytes)", settleBatch), ("refuteStep(bytes32,uint256,bytes32,bytes,bytes)", refuteStep),
  ("finalizeOptimistic(bytes32)", finalizeOptimistic), ("verifyReceipt(bytes32,bytes32,bytes)", verifyReceipt),
  ("transfer(address,uint256)", transfer), ("transferFrom(address,address,uint256)", transferFrom)]
#guard table.all fun (s, n) => (abiSelector32 s).toNat == n
end Sel

/-! ## Interface identifiers (ERC-165) -/

def iERC165 : Nat := 0x01ffc9a7
def iInferenceVerifier : Nat := 0x3479cc03
def iAsyncInferenceVerifier : Nat := 0x5f497785
def iInferenceActionGate : Nat := 0x3aa454ab

#guard Sel.verifyInference ^^^ Sel.supportedAssuranceClasses == iInferenceVerifier
#guard Sel.initiateSettlement ^^^ Sel.getSettlementStatus == iAsyncInferenceVerifier
#guard Sel.settleAction ^^^ Sel.triggerFallback ^^^ Sel.claimDigestOf ^^^ Sel.getActionState == iInferenceActionGate

/-! ## Errors -/

namespace Err
def ActionNotFound := 0xa947a72f
def ActionNotPending := 0xa30acb69
def ProofWindowExpired := 0x651654e9
def ProofWindowNotExpired := 0xb689235b
def InvalidInferenceVerification := 0x94d18f9b
def DisallowedAssuranceClass := 0xb33bc401
def InvalidAssuranceMask := 0x09104056
def InvalidVerifierContract := 0x4522e7fe
def ConfigTimelockNotElapsed := 0xdb060d0d
def OnlyBridge := 0x38da3b15
def OnlyCouncil := 0x97ffbac9
def NoPendingConfig := 0x818e62bc
def InvalidGracePeriod := 0xd7c43e0f
def InsufficientVaultBalance := 0xbce50671
def TransferFailed := 0x90b8ec18
def WithdrawalNotLocked := 0x86b13dc4
def WithdrawalNotUnlockable := 0xbf3b6f89
def UnsupportedVerdict := 0xe4315770
def OptimisticCapExceeded := 0x89218fcb
def InvalidInput := 0xb4fa3fb3
def SettlementAlreadyExists := 0x608e904a
def SettlementNotFinalized := 0x15052ea1
def DisputeWindowClosed := 0xde470441
def StepNotFalse := 0x6216b32b
def BadTrace := 0x1d3ddba3
def ProofRejected := 0xc3b0d8cd
def BondTransferFailed := 0x83e6cc6b

def table : List (String × Nat) := [
  ("ActionNotFound(bytes32)", ActionNotFound), ("ActionNotPending(bytes32,uint8)", ActionNotPending),
  ("ProofWindowExpired(bytes32,uint64,uint64)", ProofWindowExpired),
  ("ProofWindowNotExpired(bytes32,uint64,uint64)", ProofWindowNotExpired),
  ("InvalidInferenceVerification(bytes32)", InvalidInferenceVerification),
  ("DisallowedAssuranceClass(uint8,uint8)", DisallowedAssuranceClass), ("InvalidAssuranceMask(uint8)", InvalidAssuranceMask),
  ("InvalidVerifierContract(address)", InvalidVerifierContract),
  ("ConfigTimelockNotElapsed(uint64,uint64)", ConfigTimelockNotElapsed), ("OnlyBridge()", OnlyBridge),
  ("OnlyCouncil()", OnlyCouncil), ("NoPendingConfig()", NoPendingConfig), ("InvalidGracePeriod()", InvalidGracePeriod),
  ("InsufficientVaultBalance(uint256,uint256)", InsufficientVaultBalance), ("TransferFailed()", TransferFailed),
  ("WithdrawalNotLocked(bytes32)", WithdrawalNotLocked),
  ("WithdrawalNotUnlockable(bytes32,uint64,uint64)", WithdrawalNotUnlockable), ("UnsupportedVerdict()", UnsupportedVerdict),
  ("OptimisticCapExceeded()", OptimisticCapExceeded), ("InvalidInput()", InvalidInput),
  ("SettlementAlreadyExists(bytes32)", SettlementAlreadyExists), ("SettlementNotFinalized(bytes32)", SettlementNotFinalized),
  ("DisputeWindowClosed(bytes32,uint64)", DisputeWindowClosed), ("StepNotFalse()", StepNotFalse), ("BadTrace()", BadTrace),
  ("ProofRejected()", ProofRejected), ("BondTransferFailed()", BondTransferFailed)]
#guard table.all fun (s, n) => (abiSelector32 s).toNat == n
end Err

/-! ## Event topics -/

namespace Ev
def ActionQueued := 0xc2bb66d4cda0f73d6d052e34991aac761a9b22671ee2ae7fa525a848fb17dfd0
def ActionSettled := 0x37378a98c06e16edebaf9b12cdda26baef5294fc79c87c0204264824b75aecd6
def ActionFallback := 0x9da72abef237f354aa45648f036d14525e98804c86ffe335ce57a0338d352583
def ConfigProposed := 0x1d9c3cc49f36dbe4a12017a7dd34c46e929058552c36324e388555b435fdc906
def ConfigApplied := 0x34b8ff6b98c06295bedc9ae2f37dd89f744d5d49781f1da30fbdec5b21bf1239
def WithdrawalLocked := 0x49e54c8c52f5947c8454585eb0325f71290b1b1350060f0362dca715229cbdfc
def WithdrawalReleased := 0x8c3f285b1be1d6d18ded59bfe946eab5a2841204b154f960ca3e3f8423c25d70
def WithdrawalCancelled := 0x2c3f6464ee7dbe9f7d807f41160b09edb0dfc340865796a3b9d03c9fe1b1b028
def SettlementInitiated := 0x9f2b0713037185964aafac6cf5627ac6f1384160650b88016ed90ce8128297f4
def ClaimSettled := 0xba70fd1d75defc5722dcab6a9026c9e1f419a1f993fc033814bb6fefddfc30e2
def ClaimDisputed := 0x95a819a6af2d083dfdf80da63c046f714f9cf9da8c6aede2fb220eb0e4149533

def table : List (String × Nat) := [
  ("InferenceActionQueued(bytes32,uint32,bytes32,uint64)", ActionQueued),
  ("InferenceActionSettled(bytes32,bytes32,bytes32,uint8)", ActionSettled),
  ("InferenceActionFallback(bytes32,uint64)", ActionFallback),
  ("InferenceGateConfigProposed(uint32,address,bytes32,bytes32,uint8,uint64,uint64)", ConfigProposed),
  ("InferenceGateConfigApplied(uint32,address,bytes32,bytes32,uint8,uint64)", ConfigApplied),
  ("WithdrawalLocked(bytes32,uint64,bool)", WithdrawalLocked), ("WithdrawalReleased(bytes32,address,uint256)", WithdrawalReleased),
  ("WithdrawalCancelled(bytes32)", WithdrawalCancelled),
  ("InferenceSettlementInitiated(bytes32,uint8,uint64,bytes32)", SettlementInitiated),
  ("InferenceClaimSettled(bytes32,uint8,bytes32)", ClaimSettled), ("InferenceClaimDisputed(bytes32,address,bytes32)", ClaimDisputed)]
#guard table.all fun (s, n) => keccak256Word (asciiBytes s) == n
end Ev

/-! ## Writing contracts -/

instance : Add Exp := ⟨.bin .add⟩
instance : Sub Exp := ⟨.bin .sub⟩
instance : Mul Exp := ⟨.bin .mul⟩
def shl (a : Exp) (k : Nat) : Exp := .bin .shl a (.lit k)
def shr (a : Exp) (k : Nat) : Exp := .bin .shr a (.lit k)
def lt (a b : Exp) : Exp := .bin .lt a b
def gt (a b : Exp) : Exp := .bin .gt a b
/-- `a ≤ b`. -/
def le (a b : Exp) : Exp := .isz (.bin .gt a b)
def eq (a b : Exp) : Exp := .bin .eq a b
def band (a b : Exp) : Exp := .bin .and a b
def bor (a b : Exp) : Exp := .bin .or a b
/-- Bits `[lo, lo + n)` of a word. -/
def field (a : Exp) (lo n : Nat) : Exp := band (shr a lo) (.lit (2 ^ n - 1))
def v (i : Fin 48) : Exp := .var i
def now : Exp := .env .time

/-- Run the statement whose selector is the call's; `v 0` holds the selector. -/
def dispatch : List (Nat × Cmd) → Cmd
  | [] => .revert Err.InvalidInput .nil
  | (s, c) :: r => .ite (eq (v 0) (.lit s)) c (dispatch r)

/-- `supportsInterface` for a list of identifiers. -/
def supports (ids : List Nat) : Cmd :=
  .ret (.ofList [ids.foldr (fun i e => bor (eq (.cd 4) (.lit (i * 2 ^ 224))) e) (.lit 0)])

end Dreggference.Evm.Erc8551
