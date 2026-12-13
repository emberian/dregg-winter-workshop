-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Dsl

/-!
# Single-Source Pure-Keccak Post-Quantum Receipt Verifier (`Dreggference.Evm.KeccakReceiptVerifier`)

Authors `KeccakReceiptVerifier` single-source in Lean 4 structured `EvmDsl` (zero `.sol`, zero `solc`),
verifying domain-separated Keccak-256 Merkle inclusion of `(vkDigest, statementsRoot)` into a
registrar-admitted batch root (`DRGFI/PQVERF02/{LEAF,NODE}/v1`).

## Storage Layout
- Slot `0`: `initialized` (`0` = uninitialized, `1` = initialized once via `initialize(address)`)
- Slot `1`: `registrar` (`160`-bit authorized registrar address)
- Mapping `2`: `registeredBatchRoots[batchRoot]` (`keccak256(batchRoot || 2)` -> `0` or `1`)
-/

namespace Dreggference.Evm

set_option autoImplicit false

open EvmDsl

def receiptLeafDomainWord : Word :=
  keccak256Word (asciiBytes "DRGFI/PQVERF02/LEAF/v1")

def receiptNodeDomainWord : Word :=
  keccak256Word (asciiBytes "DRGFI/PQVERF02/NODE/v1")

private def krvSlotInit : Nat := 0
private def krvSlotRegistrar : Nat := 1
private def krvMapBatchRoots : Nat := 2

private def krvRequireNonPayable : EvmStmt :=
  require (eIsZero eCallvalue) "TransferFailed()"

private def krvInitialize : EvmStmt :=
  seqList [
    krvRequireNonPayable,
    requireCalldataMin 36,
    require (eIsZero (eSload (pushNat krvSlotInit))) "InvalidConfig()",
    decodeAbiUintToVar 160 (pushNat 4) 1,
    require (eNe (getVar 1) (pushNat 0)) "InvalidConfig()",
    sstore (pushNat krvSlotInit) (pushNat 1),
    sstore (pushNat krvSlotRegistrar) (getVar 1),
    stopOk
  ]

private def krvRegisterBatchRoot : EvmStmt :=
  seqList [
    krvRequireNonPayable,
    requireCalldataMin 36,
    require (eEq (eSload (pushNat krvSlotInit)) (pushNat 1)) "InvalidConfig()",
    require (eEq eCaller (eSload (pushNat krvSlotRegistrar))) "UnauthorizedRegistrar()",
    setVar 1 (eCalldataLoad (pushNat 4)),
    require (eNe (getVar 1) (pushNat 0)) "ZeroBatchRoot()",
    sstoreMap (getVar 1) krvMapBatchRoots (pushNat 1),
    emitEvent "BatchRootRegistered(bytes32)" [getVar 1] [],
    stopOk
  ]

private def krvReceiptLeafExpr (vk stmts : EvmStmt) : EvmStmt :=
  eKeccakPacked [
    .b32 (pushWord receiptLeafDomainWord),
    .b32 vk,
    .b32 stmts
  ]

private def krvReceiptNodeExpr (left right : EvmStmt) : EvmStmt :=
  eKeccakPacked [
    .b32 (pushWord receiptNodeDomainWord),
    .b32 left,
    .b32 right
  ]

private def krvVerifyReceipt : EvmStmt :=
  seqList [
    krvRequireNonPayable,
    requireCalldataMin 132,
    setVar 1 (eCalldataLoad (pushNat 4)),   -- vkDigest
    setVar 2 (eCalldataLoad (pushNat 36)),  -- statementsRoot
    setVar 3 (eCalldataLoad (pushNat 68)),  -- proofRelOff (from byte 4)
    require
      (eAnd (eGe (getVar 3) (pushNat 96))
        (eAnd (eLe (getVar 3) (pushNat 0x100000))
          (eLe (eAdd (pushNat 36) (getVar 3)) eCalldataSize)))
      "InvalidTerms()",
    setVar 4 (eAdd (pushNat 4) (getVar 3)),   -- proofLenOff
    setVar 5 (eCalldataLoad (getVar 4)),       -- proofLen
    setVar 6 (eAdd (getVar 4) (pushNat 32)),  -- proofBase
    require
      (eAnd (eLe (getVar 5) (pushNat 0x100000))
        (eLe (eAdd (getVar 6) (getVar 5)) eCalldataSize))
      "InvalidTerms()",
    ifThenElse
      (eOr (eIsZero (getVar 1))
        (eOr (eIsZero (getVar 2))
          (eLt (getVar 5) (pushNat 96))))
      (returnWords [pushNat 0])
      (seqList [
        setVar 7 (eCalldataLoad (getVar 6)),                       -- batchRoot
        setVar 8 (eCalldataLoad (eAdd (getVar 6) (pushNat 32))),   -- leafIndex
        setVar 9 (eCalldataLoad (eAdd (getVar 6) (pushNat 64))),   -- sibRelOff
        require
          (eAnd (eGe (getVar 9) (pushNat 96))
            (eLe (eAdd (getVar 9) (pushNat 32)) (getVar 5)))
          "InvalidTerms()",
        setVar 10 (eCalldataLoad (eAdd (getVar 6) (getVar 9))),    -- sibLen
        require
          (eAnd (eLe (getVar 10) (pushNat 256))
            (eLe (eAdd (eAdd (getVar 9) (pushNat 32)) (eMul (pushNat 32) (getVar 10))) (getVar 5)))
          "InvalidTerms()",
        ifThenElse
          (eIsZero (eSloadMap (getVar 7) krvMapBatchRoots))
          (returnWords [pushNat 0])
          (seqList [
            setVar 11 (krvReceiptLeafExpr (getVar 1) (getVar 2)),
            setVar 12 (eAdd (eAdd (getVar 6) (getVar 9)) (pushNat 32)),
            setVar 13 (pushNat 0),
            whileDo (eLt (getVar 13) (getVar 10)) (seqList [
              setVar 14 (eCalldataLoad (getVar 12)),
              ifThenElse (eIsZero (eAnd (getVar 8) (pushNat 1)))
                (setVar 11 (krvReceiptNodeExpr (getVar 11) (getVar 14)))
                (setVar 11 (krvReceiptNodeExpr (getVar 14) (getVar 11))),
              setVar 8 (eShr (getVar 8) (pushNat 1)),
              setVar 12 (eAdd (getVar 12) (pushNat 32)),
              setVar 13 (eAdd (getVar 13) (pushNat 1))
            ]),
            returnWords [eEq (getVar 11) (getVar 7)]
          ])
      ])
  ]

/-- Single-source structured EVM program for `KeccakReceiptVerifier`. -/
def keccakReceiptVerifierProg : EvmProg := {
  fns := #[]
  main := selectorDispatch [
    ("verifyReceipt(bytes32,bytes32,bytes)", krvVerifyReceipt),
    ("registerBatchRoot(bytes32)", krvRegisterBatchRoot),
    ("registeredBatchRoots(bytes32)", seqList [
      krvRequireNonPayable,
      requireCalldataMin 36,
      returnWords [eSloadMap (eCalldataLoad (pushNat 4)) krvMapBatchRoots]
    ]),
    ("receiptLeaf(bytes32,bytes32)", seqList [
      krvRequireNonPayable,
      requireCalldataMin 68,
      returnWords [krvReceiptLeafExpr (eCalldataLoad (pushNat 4)) (eCalldataLoad (pushNat 36))]
    ]),
    ("receiptNode(bytes32,bytes32)", seqList [
      krvRequireNonPayable,
      requireCalldataMin 68,
      returnWords [krvReceiptNodeExpr (eCalldataLoad (pushNat 4)) (eCalldataLoad (pushNat 36))]
    ]),
    ("registrar()", seqList [
      krvRequireNonPayable,
      returnWords [eSload (pushNat krvSlotRegistrar)]
    ]),
    ("RECEIPT_LEAF_DOMAIN()", seqList [
      krvRequireNonPayable,
      returnWords [pushWord receiptLeafDomainWord]
    ]),
    ("RECEIPT_NODE_DOMAIN()", seqList [
      krvRequireNonPayable,
      returnWords [pushWord receiptNodeDomainWord]
    ]),
    ("initialize(address)", krvInitialize)
  ] (revertErr "InvalidConfig()")
}

end Dreggference.Evm
