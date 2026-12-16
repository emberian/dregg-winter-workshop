-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Lift

/-!
From dreggference/lean, run
    lake env lean --run ../research/evm-read/ReadDiff.lean [DreggFiVault.bin]

Compare Jaune execution of the raw runtime with the recovered expression.
Each call starts with cold storage, so the Osaka EIP-2929 set also tells us
which distinct keys the bytecode accessed, even when the answer is zero.
-/

namespace Dreggference.Evm.ReadDiff
open Lift

private structure View where
  name : String
  selector : UInt32
  base : Word
  membership : Bool := false

-- Independent expectations from cast sig and the vault's storage layout.
private def views : List View := [
  ⟨"knownRoots",        0x4e73da7d, 100, true⟩,
  ⟨"rootTimestamp",     0xf63f7d8b, 100, false⟩,
  ⟨"targetChainFilled", 0xed5944f2, 103, false⟩,
  ⟨"nullifiers",        0x2997e86b, 101, false⟩,
  ⟨"vaultLiability",    0x84bbf259, 102, false⟩]

private def keys : List Word := [
  0, 0x0123456789abcdef1020304050607080f0e0d0c0b0a09080fedcba9876543210, -1]

private def values : List Word := [
  0, 1, 0x0102030405060708, 0xffffffffffffffff, 0x10000000000000000, -1]

private def slot (key base : Word) : Jaune.U256 :=
  Jaune.Bytes.keccak ((wordToU256 key).toBytes ++ (wordToU256 base).toBytes)

private def check (code : ByteArray) (view : View) (expr : Expr)
    (key value : Word) : IO Unit := do
  let ctx : Jaune.CallContext :=
    { (default : Jaune.CallContext) with
      code, recipient := 0x2222, isStatic := true
      calldata := natToBytesBE 4 view.selector.toNat ++ (wordToU256 key).toBytes
      block := { (default : Jaune.BlockContext) with fork := .osaka } }
  let loc := slot key view.base
  -- Poison other mappings, the next key in this one, and swapped hash inputs.
  let mut storage := Jaune.Storage.empty
  for base in [100, 101, 102, 103] do
    storage := storage.set (slot key base) (wordToU256 (base + 1000))
  storage := storage.set (slot (key + 1) view.base) 0xdead
  storage := storage.set (slot view.base key) 0xbeef
  storage := storage.set loc (wordToU256 value)
  let state := (Jaune.State.setCode .empty ctx.recipient code).setStorage ctx.recipient storage
  let msg : Jaune.Message := {
    context := ctx, kind := .call, codeAddress := some ctx.recipient, target := some ctx.recipient
    gas := 30000000, stateGasGrant := 0, transfersValue := false, disablePrecompiles := false }
  let initial := msg.initialCheckpoint { state, transientStorage := .empty }
    .emptyWithCapacity .emptyWithCapacity .emptyWithCapacity .emptyWithCapacity
  let label := s!"{view.name} key={key} value={value}"
  let .ok (.finished out final) := Jaune.Frame.run ⟨0, ctx, initial⟩
    | throw (IO.userError s!"{label} did not finish successfully")
  let accessed := final.substate.accessedStorageKeys
  unless accessed.size == 1 && accessed.contains (ctx.recipient, loc) do
    throw (IO.userError s!"{label} unexpected storage access")
  let store := fun w => u256ToWord (storage.get (wordToU256 w))
  let lifted := expr.eval store key
  let expected := if view.membership then (if value = 0 then 0 else 1) else value
  unless lifted == expected && out == wordToBytesBE lifted do
    throw (IO.userError s!"{label} expected={expected} lifted={lifted} Jaune={out}")

def run (code : ByteArray) : IO Unit := do
  for view in views do
    let .ok result := lift code view.selector
      | throw (IO.userError s!"{view.name} failed to lift")
    let shape := if view.membership then presentAt view.base else readAt view.base
    unless result.value = shape do
      throw (IO.userError s!"{view.name} unexpected expression {repr result.value}")
    for key in keys do
      for value in values do
        check code view result.value key value
  IO.println s!"{code.size} bytes, {views.length} views, {views.length * keys.length * values.length} Jaune calls matched lifted outputs and storage keys"

end Dreggference.Evm.ReadDiff

def main (args : List String) : IO Unit := do
  let path := args.head?.getD "../evm/artifacts/DreggFiVault.bin"
  Dreggference.Evm.ReadDiff.run (← IO.FS.readBinFile path)
