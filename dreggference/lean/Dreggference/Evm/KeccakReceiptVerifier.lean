-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Elab

/-!
# Single-Source Pure-Keccak Post-Quantum Receipt Verifier (`Dreggference.Evm.KeccakReceiptVerifier`)

Authors `KeccakReceiptVerifier` single-source in the Lean 4 structured `Elab` / `EvmDsl` frontend
(zero `.sol`, zero `solc`, zero raw scratch-slot numbering), verifying domain-separated Keccak-256
Merkle inclusion of `(vkDigest, statementsRoot)` into a registrar-admitted batch root
(`DRGFI/PQVERF02/{LEAF,NODE}/v1`).

## Storage Layout
- Slot `0`: `initialized` (`0` = uninitialized, `1` = initialized once via `initialize(address)`)
- Slot `1`: `registrar` (`160`-bit authorized registrar address)
- Mapping `2`: `registeredBatchRoots[batchRoot]` (`keccak256(batchRoot || 2)` -> `0` or `1`)
-/

namespace Dreggference.Evm

set_option autoImplicit false

open EvmDsl Elab

def receiptLeafDomainWord : Word :=
  keccak256Word (asciiBytes "DRGFI/PQVERF02/LEAF/v1")

def receiptNodeDomainWord : Word :=
  keccak256Word (asciiBytes "DRGFI/PQVERF02/NODE/v1")

private def krvSlotInit : Nat := 0
private def krvSlotRegistrar : Nat := 1
private def krvMapBatchRoots : Nat := 2

def krvReceiptLeafM (vk stmts : EvmExprM) : EvmExprM :=
  keccak_pack[
    b32: (pushWord receiptLeafDomainWord),
    b32: vk,
    b32: stmts
  ]

def krvReceiptNodeM (left right : EvmExprM) : EvmExprM :=
  keccak_pack[
    b32: (pushWord receiptNodeDomainWord),
    b32: left,
    b32: right
  ]

def krvReceiptLeafExpr (vk stmts : EvmStmt) : EvmStmt :=
  evm_expr { krvReceiptLeafM vk stmts }

def krvReceiptNodeExpr (left right : EvmStmt) : EvmStmt :=
  evm_expr { krvReceiptNodeM left right }

evm_fn krvInitialize := {
  require_non_payable! "TransferFailed()";
  require_calldata_min! 36;
  require! eIsZero (eSload (pushNat krvSlotInit)) else revert "InvalidConfig()";
  let_abi_u160 registrar @ 4;
  require! eNe registrar (pushNat 0) else revert "InvalidConfig()";
  sstore[pushNat krvSlotInit] := pushNat 1;
  sstore[pushNat krvSlotRegistrar] := registrar;
  stop!;
}

evm_fn krvRegisterBatchRoot := {
  require_non_payable! "TransferFailed()";
  require_calldata_min! 36;
  require! eEq (eSload (pushNat krvSlotInit)) (pushNat 1) else revert "InvalidConfig()";
  require! eEq eCaller (eSload (pushNat krvSlotRegistrar)) else revert "UnauthorizedRegistrar()";
  let_var batchRoot := cd[pushNat 4];
  require! eNe batchRoot (pushNat 0) else revert "ZeroBatchRoot()";
  sstore_map[krvMapBatchRoots, batchRoot] := pushNat 1;
  emit_event! "BatchRootRegistered(bytes32)" [batchRoot] [];
  stop!;
}

evm_fn krvVerifyReceipt := {
  require_non_payable! "TransferFailed()";
  require_calldata_min! 132;
  let_var vkDigest       := cd[pushNat 4];
  let_var statementsRoot := cd[pushNat 36];
  let_var proofRelOff    := cd[pushNat 68];
  require!
    (eAnd (eGe proofRelOff (pushNat 96))
      (eAnd (eLe proofRelOff (pushNat 0x100000))
        (eLe (eAdd (pushNat 36) proofRelOff) eCalldataSize)))
    else revert "InvalidTerms()";
  let_var proofLenOff := eAdd (pushNat 4) proofRelOff;
  let_var proofLen    := cd[proofLenOff];
  let_var proofBase   := eAdd proofLenOff (pushNat 32);
  require!
    (eAnd (eLe proofLen (pushNat 0x100000))
      (eLe (eAdd proofBase proofLen) eCalldataSize))
    else revert "InvalidTerms()";
  if! (eOr (eIsZero vkDigest) (eOr (eIsZero statementsRoot) (eLt proofLen (pushNat 96)))) => {
    return_words! [pushNat 0];
  } else {
    let_var batchRoot := cd[proofBase];
    let_var leafIndex := cd[eAdd proofBase (pushNat 32)];
    let_var sibRelOff := cd[eAdd proofBase (pushNat 64)];
    require!
      (eAnd (eGe sibRelOff (pushNat 96))
        (eLe (eAdd sibRelOff (pushNat 32)) proofLen))
      else revert "InvalidTerms()";
    let_var sibLen := cd[eAdd proofBase sibRelOff];
    require!
      (eAnd (eLe sibLen (pushNat 256))
        (eLe (eAdd (eAdd sibRelOff (pushNat 32)) (eMul (pushNat 32) sibLen)) proofLen))
      else revert "InvalidTerms()";
    if! eIsZero (eSloadMap batchRoot krvMapBatchRoots) => {
      return_words! [pushNat 0];
    } else {
      let_var curHash := krvReceiptLeafM vkDigest statementsRoot;
      let_var cursor  := eAdd (eAdd proofBase sibRelOff) (pushNat 32);
      let_var idx     := pushNat 0;
      while! eLt idx sibLen => {
        let_var sib := cd[cursor];
        if! eIsZero (eAnd leafIndex (pushNat 1)) => {
          curHash := krvReceiptNodeM curHash sib;
        } else {
          curHash := krvReceiptNodeM sib curHash;
        }
        leafIndex := eShr leafIndex (pushNat 1);
        cursor    := eAdd cursor (pushNat 32);
        idx       := eAdd idx (pushNat 1);
      }
      return_words! [eEq curHash batchRoot];
    }
  }
}

/-- Single-source structured EVM program for `KeccakReceiptVerifier`. -/
def keccakReceiptVerifierProg : EvmProg := {
  fns := #[]
  main := selectorDispatch [
    ("verifyReceipt(bytes32,bytes32,bytes)", krvVerifyReceipt),
    ("registerBatchRoot(bytes32)", krvRegisterBatchRoot),
    ("registeredBatchRoots(bytes32)", evm_block {
      require_non_payable! "TransferFailed()";
      require_calldata_min! 36;
      return_words! [sload_map[krvMapBatchRoots, cd[pushNat 4]]];
    }),
    ("receiptLeaf(bytes32,bytes32)", evm_block {
      require_non_payable! "TransferFailed()";
      require_calldata_min! 68;
      return_words! [krvReceiptLeafM cd[pushNat 4] cd[pushNat 36]];
    }),
    ("receiptNode(bytes32,bytes32)", evm_block {
      require_non_payable! "TransferFailed()";
      require_calldata_min! 68;
      return_words! [krvReceiptNodeM cd[pushNat 4] cd[pushNat 36]];
    }),
    ("registrar()", evm_block {
      require_non_payable! "TransferFailed()";
      return_words! [sload[pushNat krvSlotRegistrar]];
    }),
    ("RECEIPT_LEAF_DOMAIN()", evm_block {
      require_non_payable! "TransferFailed()";
      return_words! [pushWord receiptLeafDomainWord];
    }),
    ("RECEIPT_NODE_DOMAIN()", evm_block {
      require_non_payable! "TransferFailed()";
      return_words! [pushWord receiptNodeDomainWord];
    }),
    ("initialize(address)", krvInitialize)
  ] (revertErr "InvalidConfig()")
}

end Dreggference.Evm
