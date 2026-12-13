-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CompileSound
import Dreggference.Evm.DreggFiVault
import Dreggference.Evm.KeccakReceiptVerifier
import Dreggference.Evm.DreggFiSpineBridge

/-!
# DreggFi EVM Artifacts: Emitted Bytecode Refines the Structured Source

`dreggFiArtifacts` lists every single-source DreggFi EVM contract. `emit-dreggfi-evm`
(`Dreggference.Evm.EmitMain`) writes `<name>.bin` only when `EvmProg.compile prog` returns
`.ok code`, and writes exactly that `code`. `dreggFiArtifacts_refine` is `evmCompile_sound` at each
listed program: for those bytes, raw Cancun execution `evmExecFrame` equals the structured
evaluator `EvmProg.eval` on every call environment, world state and gas budget.

The theorems are conditional on `EvmProg.compile prog = .ok code`. That hypothesis is discharged at
emission time by the compiled emitter (it throws on `.error`), not inside the kernel: reducing
`compile` on the 20 KB programs in the kernel is out of reach without `native_decide`.
-/

namespace Dreggference.Evm

/-- Every single-source DreggFi EVM contract, in emission order. -/
def dreggFiArtifacts : List (String × EvmProg) := [
  ("KeccakReceiptVerifier", keccakReceiptVerifierProg),
  ("DreggFiVault", dreggFiVaultProg),
  ("DreggFiSpineBridge", dreggFiSpineBridgeProg)
]

/-- Any bytecode the compiler emits for a listed artifact executes exactly as its structured
    program evaluates (returndata, remaining gas, storage, transient storage, balances, logs). -/
theorem dreggFiArtifacts_refine (name : String) (prog : EvmProg)
    (_hMem : (name, prog) ∈ dreggFiArtifacts) (code : ByteArray)
    (hComp : EvmProg.compile prog = .ok code)
    (env : CallEnv) (w : WorldState) (gas : Nat) :
    evmExecFrame code env w gas = EvmProg.eval prog env w gas :=
  evmCompile_sound prog code hComp env w gas

/-- The emitted `DreggFiVault.bin` refines `dreggFiVaultProg`. -/
theorem dreggFiVault_refine (code : ByteArray)
    (hComp : EvmProg.compile dreggFiVaultProg = .ok code)
    (env : CallEnv) (w : WorldState) (gas : Nat) :
    evmExecFrame code env w gas = EvmProg.eval dreggFiVaultProg env w gas :=
  evmCompile_sound dreggFiVaultProg code hComp env w gas

/-- The emitted `DreggFiSpineBridge.bin` refines `dreggFiSpineBridgeProg`. -/
theorem dreggFiSpineBridge_refine (code : ByteArray)
    (hComp : EvmProg.compile dreggFiSpineBridgeProg = .ok code)
    (env : CallEnv) (w : WorldState) (gas : Nat) :
    evmExecFrame code env w gas = EvmProg.eval dreggFiSpineBridgeProg env w gas :=
  evmCompile_sound dreggFiSpineBridgeProg code hComp env w gas

/-- The emitted `KeccakReceiptVerifier.bin` refines `keccakReceiptVerifierProg`. -/
theorem keccakReceiptVerifier_refine (code : ByteArray)
    (hComp : EvmProg.compile keccakReceiptVerifierProg = .ok code)
    (env : CallEnv) (w : WorldState) (gas : Nat) :
    evmExecFrame code env w gas = EvmProg.eval keccakReceiptVerifierProg env w gas :=
  evmCompile_sound keccakReceiptVerifierProg code hComp env w gas

end Dreggference.Evm

#assert_std_axioms
  Dreggference.Evm.dreggFiArtifacts_refine
  Dreggference.Evm.dreggFiVault_refine
  Dreggference.Evm.dreggFiSpineBridge_refine
  Dreggference.Evm.keccakReceiptVerifier_refine
  Dreggference.Evm.evmStep_at_stop
  Dreggference.Evm.evmStep_at_jumpdest
  Dreggference.Evm.evmStep_at_iszero
  Dreggference.Evm.evmStep_at_push2
  Dreggference.Evm.evmStep_at_jump
  Dreggference.Evm.evmStep_at_jumpi
  Dreggference.Evm.FnsAt.mono
  Dreggference.Evm.if_entry_trap_equiv
  Dreggference.Evm.jump_to_jd_step
  Dreggference.Evm.back_jump_step
  Dreggference.Evm.call_entry_step
  Dreggference.Evm.checkFnsAux_get
  Dreggference.Evm.computeFnOffsets_toList
  Dreggference.Evm.fnsAt_from_list
