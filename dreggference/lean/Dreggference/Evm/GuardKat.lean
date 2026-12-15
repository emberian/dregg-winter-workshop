-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.DreggFiVault
import Dreggference.Evm.Zku1SemVmVerifier

/-!
Concrete selector checks complement the universal IsRevertOrHalt lemmas.
Run compiled code on the Osaka frame with gas to complete the revert. The
four-byte constants come from independent `cast sig` calls.
-/
namespace Dreggference.Evm.GuardKat
open EvmDsl

private def check (main : EvmStmt) (value : Nat) (expected : List UInt8) : Bool :=
  let prog : EvmProg := { fns := #[], main }
  match prog.compile with
  | .error _ => false
  | .ok code =>
    let ctx := { Zku1.katCtx [] with code := code, value := Jaune.Nat.toU256 value }
    match Jaune.Frame.run ⟨0, ctx, Zku1.katState⟩ with
    | .ok (.reverted out _) => out == expected
    | _ => false

-- TransferFailed() precedes the calldata length check even with empty input.
#guard check vaultInitialize 1 [0x90, 0xb8, 0xec, 0x18]

-- The second acquisition must return FlashLockAlreadyOpen().
#guard check (seqList [vAcquireOuterMutex, vAcquireOuterMutex, stopOk]) 0
  [0x09, 0x24, 0xbc, 0x17]

end Dreggference.Evm.GuardKat
