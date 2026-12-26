-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakSlabFront
import Dreggference.Evm.KeccakSlabTiers

/-!
# `Dreggference.Evm.KeccakSlabVerifier` — `IDreggFiProofVerifier` for `SolanaKeccakSlab` proofs

`verifyReceipt(bytes32 vkDigest, bytes32 statementsRoot, bytes envelope) returns (bool)` verifies
one unbatched `SolanaKeccakSlab` proof (format 3) of a `WPRG` circuit at a fixed tier
(`KeccakSlabVerifierJ128`: `EvmJohnson128`, tier 4; `KeccakSlabVerifierU80`: `EvmUnique80`, tier 3;
`KeccakSlabVerifierJ106`: `EvmJohnson106`, tier 5; their queries and grinding are `tierParams`),
with `envelope = vkLen (4 B big-endian) ‖ vkPayload ‖ proof`.

The work is split at the coarse phase boundary between the constraint system and the
polynomial commitment: this contract runs `KeccakSlabFront` (prefix, statement and VK binding,
outer zerocheck, row constants, public I/O, inner sumcheck, `WPRG` weights, inner final check) and
then `STATICCALL`s `KeccakSlabPcs` (`pcsVerify(uint256[64],bytes)`, configured once with
`initialize(address)`) with the hand-off block (`mHO`), the transcript state and the proof cursor.
Every failure reverts with `SlabReject(code)` (the `dsig-solana-wire` error numbers), the
commitment contract's revert data passed through unchanged.
-/

namespace Dreggference.Evm.KeccakSlab

set_option autoImplicit false

open Dreggference.Evm EvmDsl

/-- The envelope's ABI offset is 96 for an ordinary receipt and 128 with a digest in the head. -/
def parseEnvelopeAt (head : Nat) : EvmStmt := seqList [
  needF (eIsZero eCallvalue) errProofFormat,
  needF (eGe eCalldataSize (pushNat (head + 40))) errProofFormat,
  needF (eEq (cd (pushNat 68)) (pushNat head)) errProofFormat,
  sw rKt (cd (pushNat (head + 4))),                                     -- envelope length
  needF (eLt (ld rKt) (pushNat (2 ^ 32))) errProofFormat,
  needF (eLe (eAdd (pushNat (head + 36)) (ld rKt)) eCalldataSize) errProofFormat,
  sw rVKLEN (eShr (cd (pushNat (head + 36))) (pushNat 224)),
  needF (eLe (eAdd (ld rVKLEN) (pushNat 4)) (ld rKt)) errProofFormat,
  sw rVK (pushNat (head + 40)),
  sw rP0 (eAdd (pushNat (head + 40)) (ld rVKLEN)),
  sw rPLEN (eSub (eSub (ld rKt) (pushNat 4)) (ld rVKLEN)),
  sw rVKD (cd (pushNat 4)),
  sw rSTR (cd (pushNat 36)),
  needF (eAnd (eGt (ld rVKD) (pushNat 0)) (eGt (ld rSTR) (pushNat 0))) errVk]

def parseEnvelope : EvmStmt := parseEnvelopeAt 96

/-- Storage slot of the `KeccakSlabPcs` address. -/
def slotPcs : Nat := 0

/-- The commitment contract's `state` at `dst`: the hand-off block, the transcript state, the
squeeze counter and the proof cursor (`stateWords` words). -/
def stateAt (dst : Nat) : EvmStmt := seqList [
  mcopy (pushNat dst) (pushNat mHO) (pushNat (32 * hoWords)),
  mstore (pushNat (dst + 32 * hoWords)) (ld rTRS),
  mstore (pushNat (dst + 32 * (hoWords + 1))) (ld rTRC),
  mstore (pushNat (dst + 32 * (hoWords + 2))) (ld rCUR)]

/-- Lay out `pcsVerify(state, proof)` at `mFrontBig`: selector, the state, the `bytes` head and
the proof. Leaves the size in `rKt`. -/
def pcsCallData : EvmStmt :=
  let head := mFrontBig + 4 + 32 * stateWords
  seqList [
    mstore (pushNat mFrontBig) (pushWord (abiSelectorLeftWord "pcsVerify(uint256[64],bytes)")),
    stateAt (mFrontBig + 4),
    mstore (pushNat head) (pushNat (32 * (stateWords + 1))),
    mstore (pushNat (head + 32)) (ld rPLEN),
    mstore (eAdd (pushNat (head + 64)) (ld rPLEN)) (pushNat 0),
    calldataCopy (pushNat (head + 64)) (ld rP0) (ld rPLEN),
    sw rKt (eAdd (pushNat (4 + 32 * (stateWords + 2)))
      (eShl (eShr (eAdd (ld rPLEN) (pushNat 31)) (pushNat 5)) (pushNat 5)))]

/-- `STATICCALL` the commitment contract; bubble its revert data; require it returned `1`. -/
def invokePcs : EvmStmt := seqList [
  mstore (pushNat 0x0c00) (pushNat 0),
  -- STATICCALL(gas, addr, argsOff, argsSize, retOff, retSize): push in reverse
  pushNat 32, pushNat 0x0c00, ld rKt, pushNat mFrontBig, eSload (pushNat slotPcs), eGas,
  rawOp 0xfa,
  pushNat rKu, opMstore,
  unlessDo (ld rKu) (seqList [
    returndataCopy (pushNat 0) (pushNat 0) eReturndataSize,
    eReturndataSize, pushNat 0, .halt .revertOp]),
  needF (eAnd (eGe eReturndataSize (pushNat 32)) (eEq (ld 0x0c00) (pushNat 1))) errProofFormat]

/-- The one-call verifier builds the opening call immediately before executing it. -/
def callPcs : EvmStmt := seqList [
  needF (eSload (pushNat slotPcs)) errProofFormat, pcsCallData, invokePcs]

/-- The structured program of `KeccakSlabVerifier` at `tier`, with `queriesEven` or `queriesOdd`
queries by the parity of `code_word_vars` and `pow` grinding bits. -/
def keccakSlabVerifierProg (tier queriesEven queriesOdd pow : Nat) : EvmProg := {
  fns := kernelFns ++ frontFns tier queriesEven queriesOdd pow
  main := selectorDispatch [
    ("verifyReceipt(bytes32,bytes32,bytes)", seqList [
      parseEnvelope, bindEnvelope, frontRun, callPcs, returnWords [pushNat 1]]),
    -- the commitment contract's state after the constraint phases (laid out above every register)
    ("frontState(bytes32,bytes32,bytes)", seqList [
      parseEnvelope, bindEnvelope, frontRun,
      stateAt mFrontBig,
      pushNat (32 * stateWords), pushNat mFrontBig, .halt .returnOp]),
    ("initialize(address)", seqList [
      needF (eIsZero eCallvalue) errProofFormat,
      needF (eIsZero (eSload (pushNat slotPcs))) errProofFormat,
      sw rKt (cd (pushNat 4)),
      needF (eAnd (eGt (ld rKt) (pushNat 0)) (eIsZero (eShr (ld rKt) (pushNat 160)))) errProofFormat,
      sstore (pushNat slotPcs) (ld rKt),
      stopOk]),
    ("pcs()", returnWords [eSload (pushNat slotPcs)])
  ] (revertErr "InvalidTerms()")
}

/-- `KeccakSlabVerifier` at a tier of `tierParams`. -/
def keccakSlabVerifierAt (tier : Nat) : EvmProg :=
  let (_, _, qe, qo, pow) := (tierParams.find? fun p => p.1 == tier).getD (tier, 0, 0, 0, 0)
  keccakSlabVerifierProg tier qe qo pow

/-- `EvmJohnson128` (tier 4), `EvmUnique80` (tier 3) and `EvmJohnson106` (tier 5). -/
def keccakSlabVerifierJ128 : EvmProg := keccakSlabVerifierAt 4
def keccakSlabVerifierU80 : EvmProg := keccakSlabVerifierAt 3
def keccakSlabVerifierJ106 : EvmProg := keccakSlabVerifierAt 5

/-! ## Two transactions

The front consumes exactly the prefix through the sumchecks. The PCS reads the stage-zero
root at proof offset 12 and all other opening bytes at the cursor. Keep the 44-byte SLAB
header and move the cursor to 44. The gate still forwards a complete `pcsVerify` call. -/

def stageSig := "stageFront(bytes32,bytes32,bytes,bytes32)"
def openingSig := "pcsVerify(uint256[64],bytes)"
def slabHeaderBytes : Nat := 44
def packetHeadBytes : Nat := 4 + 32 * (stateWords + 1)

/-- The selector, the computed state with the rebased cursor, and the ABI proof offset.
No part of this header is chosen by the sender of the digest. -/
def stageHeader : EvmStmt := seqList [
  mstore (pushNat mFrontBig) (pushWord (abiSelectorLeftWord openingSig)),
  stateAt (mFrontBig + 4),
  sw (mFrontBig + 4 + 32 * (stateWords - 1)) (pushNat slabHeaderBytes),
  sw (mFrontBig + 4 + 32 * stateWords) (pushNat (32 * (stateWords + 1)))]

/-- Three words (key digest, statements root, complete call digest) followed by the
fixed PCS header. Zero is reserved for the commitment contract's address. -/
def stageKey : EvmStmt :=
  eKeccakMem (pushNat (mFrontBig - 96)) (pushNat (96 + packetHeadBytes))

def bindPacket (digest : EvmStmt) : EvmStmt := seqList [
  sw (mFrontBig - 96) (cd (pushNat 4)), sw (mFrontBig - 64) (cd (pushNat 36)),
  sw (mFrontBig - 32) digest, needF stageKey errProofFormat]

/-- Simulate with a placeholder digest to read the state, then stage the same prefix
with the digest of the finished PCS call. Anyone may complete the admission. -/
def stageFront : EvmStmt := seqList [
  needF (eSload (pushNat slotPcs)) errProofFormat,
  seqList [parseEnvelopeAt 128, bindEnvelope, frontRun],
  needF (eEq (ld rCUR) (ld rPLEN)) errProofFormat,
  stageHeader, bindPacket (cd (pushNat 100)),
  sstore stageKey (pushNat 1),
  pushNat (32 * stateWords), pushNat (mFrontBig + 4), .halt .returnOp]

def loadPacket : EvmStmt := seqList [
  needF (eIsZero eCallvalue) errProofFormat,
  needF (eEq (cd (pushNat 68)) (pushNat 96)) errProofFormat,
  sw rKt (cd (pushNat 100)),
  needF (eLt (ld rKt) (pushNat (2 ^ 32))) errProofFormat,
  needF (eLe (eAdd (pushNat 132) (ld rKt)) eCalldataSize) errProofFormat,
  calldataCopy (pushNat mFrontBig) (pushNat 132) (ld rKt)]

def finalizePcs : EvmStmt := seqList [
  needF (eSload (pushNat slotPcs)) errProofFormat,
  loadPacket, needF (eGe (ld rKt) (pushNat packetHeadBytes)) errProofFormat,
  bindPacket (eKeccakMem (pushNat mFrontBig) (ld rKt)),
  needF (eSload stageKey) errProofFormat,
  invokePcs, returnWords [pushNat 1]]

def hasSelector (off : Nat) (sig : String) : EvmStmt :=
  eEq (eShr (cd (pushNat off)) (pushNat 224)) (pushU32 (abiSelector32 sig))

/-- J128 deployment with a creation-time PCS address. Ordinary receipts still run both
phases in one call. The original initializable verifier and the other tiers are unchanged. -/
def stagedJ128 : EvmProg := {
  fns := keccakSlabVerifierJ128.fns
  main := ifThenElse (hasSelector 0 stageSig) stageFront
    (ifThenElse (hasSelector 0 "verifyReceipt(bytes32,bytes32,bytes)")
      (ifThenElse (hasSelector 132 openingSig) finalizePcs
        (seqList [seqList [parseEnvelope, bindEnvelope, frontRun], callPcs, returnWords [pushNat 1]]))
      (ifThenElse (hasSelector 0 "pcs()") (returnWords [eSload (pushNat slotPcs)])
        (revertErr "InvalidTerms()")))
}

#guard (abiSelector32 openingSig).toNat == 0xb6c76503
#guard match stagedJ128.compile with | .ok c => c.size ≤ maxCodeSize | .error _ => false

/-- Format 3 sends one public block, then 24-byte field elements. The outer
sumcheck sends three per round and five others, the inner two per round and three
others. The contract checks this split independently against its final cursor. -/
def splitEnvelope (env : List UInt8) : Except String (List UInt8 × List UInt8) := do
  let start := 4 + Jaune.Bytes.toNat (env.take 4)
  let proof := env.drop start
  let u8 := fun i => (proof.getD i 0).toNat
  let blockSize := u8 10 + 256 * u8 11
  let outer := 5 + 3 * (7 + u8 7)
  let inner := 3 + 2 * (7 + u8 6)
  let cursor := slabHeaderBytes + blockSize + 24 * (outer + inner)
  unless u8 4 == 3 && cursor < proof.length do throw "missing format-3 opening"
  return (env.take (start + cursor), proof.take slabHeaderBytes ++ proof.drop cursor)

def stageData (vk root : Nat) (front : List UInt8) (digest : Nat) : List UInt8 :=
  sel stageSig ++ w32 vk ++ w32 root ++ w32 128 ++ w32 digest ++ w32 front.length ++ front ++
    List.replicate ((32 - front.length % 32) % 32) 0

/-- The gate's proof argument in the second transaction. -/
def stagedReceipt (opening state : List UInt8) : List UInt8 :=
  sel openingSig ++ state ++ w32 (32 * (stateWords + 1)) ++ w32 opening.length ++
    opening ++ List.replicate ((32 - opening.length % 32) % 32) 0

-- The selector's array length is the state's.
#guard stateWords == 64
#guard match keccakSlabVerifierJ128.compile with | .ok c => c.size ≤ maxCodeSize | .error _ => false
#guard match keccakSlabVerifierU80.compile with | .ok c => c.size ≤ maxCodeSize | .error _ => false
#guard match keccakSlabVerifierJ106.compile with | .ok c => c.size ≤ maxCodeSize | .error _ => false

/-- **The emitted bytecode runs the program** (`EvmJohnson128`): for the code `EvmProg.compile`
returns, Jaune's `Frame.run` and `keccakSlabVerifierJ128.eval` exit observationally equal from
every state with an empty stack. -/
theorem keccakSlabVerifierJ128_refines (code : ByteArray)
    (hComp : keccakSlabVerifierJ128.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (keccakSlabVerifierJ128.eval ctx s) :=
  evmCompile_sound_jaune_exit keccakSlabVerifierJ128 code hComp ctx hCode s hEmpty

/-- The same for `EvmUnique80`. -/
theorem keccakSlabVerifierU80_refines (code : ByteArray)
    (hComp : keccakSlabVerifierU80.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (keccakSlabVerifierU80.eval ctx s) :=
  evmCompile_sound_jaune_exit keccakSlabVerifierU80 code hComp ctx hCode s hEmpty

/-- The same for `EvmJohnson106`. -/
theorem keccakSlabVerifierJ106_refines (code : ByteArray)
    (hComp : keccakSlabVerifierJ106.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (keccakSlabVerifierJ106.eval ctx s) :=
  evmCompile_sound_jaune_exit keccakSlabVerifierJ106 code hComp ctx hCode s hEmpty

#assert_std_axioms keccakSlabVerifierJ128_refines keccakSlabVerifierU80_refines keccakSlabVerifierJ106_refines

end Dreggference.Evm.KeccakSlab
