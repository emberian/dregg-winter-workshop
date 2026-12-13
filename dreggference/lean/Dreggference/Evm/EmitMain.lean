-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.VaultRefine

/-!
# `emit-dreggfi-evm`: Lean-Emitted Cancun EVM Runtime Bytecode Artifacts

Writes the raw runtime bytecode produced by the verified structured compiler `EvmProg.compile`
for every single-source DreggFi EVM contract (`dreggFiArtifacts`, enumerated in `VaultRefine`) to
`<outDir>/<name>.bin` (default `../evm/artifacts`). Foundry loads exactly these bytes via
`vm.readFileBinary` + `vm.etch`; no Solidity compiler produces any deployed DreggFi byte.

Each `.bin` is the `code` for which `VaultRefine` proves `emberian/jaune` refinement:
`(Jaune.Frame.run ⟨0, f.message.context, s⟩ >>= Jaune.settle f) = (EvmProg.eval prog f.message.context s >>= Jaune.settle f)`.
-/

open Dreggference.Evm

/-- Lower-case hex rendering of a byte string (for the `.hex` sidecars and the manifest). -/
def emitHexOf (bs : ByteArray) : String :=
  let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  bs.foldl (fun acc b => (acc.push (digit (b.toNat / 16))).push (digit (b.toNat % 16))) ""

def emitOne (outDir : System.FilePath) (name : String) (prog : EvmProg) : IO String := do
  match prog.compile with
  | .error e => throw (IO.userError s!"{name}: EvmProg.compile rejected the program: {e}")
  | .ok code =>
    IO.FS.writeBinFile (outDir / s!"{name}.bin") code
    IO.FS.writeFile (outDir / s!"{name}.hex") (emitHexOf code ++ "\n")
    match wrapCreationBytecode code with
    | .error e => throw (IO.userError s!"{name}: wrapCreationBytecode failed: {e}")
    | .ok initCode =>
      IO.FS.writeBinFile (outDir / s!"{name}.init.bin") initCode
    let digest := emitHexOf (ByteArray.mk (keccak256Bytes code.data.toList).toArray)
    IO.println s!"{name}: {code.size} B runtime (EIP-170 cap {maxCodeSize}, peakStack={progMaxStackDepth prog}) keccak256=0x{digest}"
    return s!"{name}.bin {code.size} 0x{digest}"

def main (args : List String) : IO UInt32 := do
  let outDir : System.FilePath := (args.head?.getD "../evm/artifacts")
  IO.FS.createDirAll outDir
  let mut lines : Array String := #[]
  for (name, prog) in dreggFiArtifacts do
    lines := lines.push (← emitOne outDir name prog)
  IO.FS.writeFile (outDir / "MANIFEST.txt")
    ("# Lean-emitted runtime bytecode (Dreggference.Evm.EmitMain); name size keccak256\n" ++
      String.intercalate "\n" lines.toList ++ "\n")
  return 0
