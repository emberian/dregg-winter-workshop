-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.VaultRefine
import Dreggference.Evm.Zku1SemVmVerifier
import Dreggference.Evm.BinPcsTerminal
import Dreggference.Evm.Jsp2Expand
import Dreggference.Evm.Jsp2Tree
import Dreggference.Evm.KeccakTree48
import Dreggference.Evm.RowFold
import Dreggference.Evm.RowScalar
import Dreggference.Evm.RowBind
import Dreggference.Evm.RowPrefix
import Dreggference.Evm.RowFunctional
import Dreggference.Evm.RowSlots
import Dreggference.Evm.RowWord
import Dreggference.Evm.RowPage
import Dreggference.Evm.Jsp2Statement
import Dreggference.Evm.Jsp2WhirPublic
import Dreggference.Evm.DreggFiYieldAdapter
import Dreggference.Evm.WhirKeccakVerifier
import Dreggference.Evm.KeccakSlabVerifier
import Dreggference.Evm.KeccakSlabPcs
import Dreggference.Evm.DreggFiDepositFactory

/-!
# `emit-dreggfi-evm`: Lean-Emitted Cancun EVM Runtime Bytecode Artifacts

Writes the raw runtime bytecode produced by the verified structured compiler `EvmProg.compile`
for every single-source DreggFi EVM contract (`dreggFiArtifacts`, enumerated in `VaultRefine`) to
`<outDir>/<name>.bin` (default `../evm/artifacts`). Foundry loads exactly these bytes via
`vm.readFileBinary` + `vm.etch`; no Solidity compiler produces any deployed DreggFi byte.

Each `.bin` is the `code` for which `VaultRefine` proves `emberian/jaune` refinement:
`(Jaune.Frame.run ⟨0, f.message.context, s⟩ >>= Jaune.settle f) = (EvmProg.eval prog f.message.context s >>= Jaune.settle f)`.
`extraArtifacts` carry their own refinement theorem (`Zku1.zku1Prog_refines`,
`BinPcsTerminal.prog_refines`, `Jsp2Expand.prog_refines`, `Jsp2Tree.prog_refines`, `KeccakTree48.quarterProg_refines`, `Jsp2Statement.prog_refines`, `Jsp2Statement.everydayProg_refines`,
`Jsp2WhirPublic.prog_refines`, `dreggFiYieldAdapter_refine`,
`WhirKeccak.whirKeccakProg_refines` for both WHIR verifiers).

`lake exe emit-dreggfi-evm [outDir] --only <Name>` emits one contract and rewrites only its
`MANIFEST.txt` line.
-/

open Dreggference.Evm

/-- Lower-case hex rendering of a byte string (for the `.hex` sidecars and the manifest). -/
def emitHexOf (bs : ByteArray) : String :=
  let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  bs.foldl (fun acc b => (acc.push (digit (b.toNat / 16))).push (digit (b.toNat % 16))) ""

/-- Creation code written to `<name>.init.bin`: the deposit sweeper's own (`CALLER PUSH0 SSTORE`
then the copy, `sweeperInitCode`, whose hash every deposit address commits to); otherwise
`wrapCreationBytecode`. -/
def creationCodeOf (name : String) (code : ByteArray) : Except String ByteArray :=
  if name == "DreggFiDepositSweeper" then .ok (ByteArray.mk sweeperInitCode.toArray)
  else wrapCreationBytecode code

def emitOne (outDir : System.FilePath) (name : String) (prog : EvmProg) : IO String := do
  match prog.compile with
  | .error e => throw (IO.userError s!"{name}: EvmProg.compile rejected the program: {e}")
  | .ok code =>
    IO.FS.writeBinFile (outDir / s!"{name}.bin") code
    IO.FS.writeFile (outDir / s!"{name}.hex") (emitHexOf code ++ "\n")
    match creationCodeOf name code with
    | .error e => throw (IO.userError s!"{name}: wrapCreationBytecode failed: {e}")
    | .ok initCode =>
      IO.FS.writeBinFile (outDir / s!"{name}.init.bin") initCode
    let digest := emitHexOf (ByteArray.mk (keccak256Bytes code.data.toList).toArray)
    IO.println s!"{name}: {code.size} B runtime (EIP-170 cap {maxCodeSize}, peakStack={progMaxStackDepth prog}) keccak256=0x{digest}"
    return s!"{name}.bin {code.size} 0x{digest}"

/-- Contracts emitted with `dreggFiArtifacts` that are not in `VaultRefine`'s list. Those of JSP2 take the key of the
circuit the prover loads. -/
def extraArtifacts (jsp2 : Jsp2Statement.Key) : List (String × EvmProg) :=
  [("Zku1SemVmVerifier", Zku1.zku1Prog), ("DreggFiYieldAdapter", dreggFiYieldAdapterProg),
   ("WhirKeccakVerifier", WhirKeccak.whirKeccakProg),
   ("WhirKeccakVerifierWide", WhirKeccak.whirKeccakWideProg),
   ("KeccakSlabVerifierJ128", KeccakSlab.keccakSlabVerifierJ128),
   ("KeccakSlabVerifierU80", KeccakSlab.keccakSlabVerifierU80),
   ("KeccakSlabVerifierJ106", KeccakSlab.keccakSlabVerifierJ106),
   ("KeccakSlabPcs", KeccakSlab.Pcs.keccakSlabPcsProg),
   ("KeccakSlabKernelTest", KeccakSlab.kernelTestProg),
   ("KeccakSlabPcsKernelTest", KeccakSlab.Pcs.pcsKernelProg),
   ("DreggFiDepositFactory", dreggFiDepositFactoryProg),
   ("DreggFiDepositSweeper", dreggFiDepositSweeperProg),
   ("BinPcsTerminal", BinPcsTerminal.prog),
   ("Jsp2Expand", Jsp2Expand.prog),
   ("RowTree", KeccakTree48.rowProg),
   ("RowFold", RowFold.prog),
   ("RowScalar", RowScalar.prog),
   ("RowBind", RowBind.prog),
   ("RowFunctional", RowFunctional.prog),
   ("RowSlots", RowSlots.prog),
   ("RowWord", RowWord.prog),
   ("RowPage", RowPage.prog),
   ("RowPrefix", RowPrefix.prog false),
   ("RowPrefixEveryday", RowPrefix.prog true),
   ("QuarterTree", KeccakTree48.quarterProg),
   ("Jsp2Tree", Jsp2Tree.prog),
   ("Jsp2Statement", Jsp2Statement.prog jsp2),
   ("Jsp2StatementEveryday", Jsp2Statement.everydayProg jsp2),
   ("RowStatement", Jsp2Statement.rowProg jsp2 false),
   ("RowStatementEveryday", Jsp2Statement.rowProg jsp2 true),
   ("Jsp2WhirPublic", Jsp2WhirPublic.prog jsp2)]

def manifestHeader : String :=
  "# Lean-emitted runtime bytecode (Dreggference.Evm.EmitMain); name size keccak256"

/-- `--only <Name>` and the remaining arguments. -/
def splitOnly : List String → Option String × List String
  | "--only" :: n :: rest => let (_, r) := splitOnly rest; (some n, r)
  | a :: rest => let (o, r) := splitOnly rest; (o, a :: r)
  | [] => (none, [])

def main (args : List String) : IO UInt32 := do
  let (only, rest) := splitOnly args
  let outDir : System.FilePath := (rest.head?.getD "../evm/artifacts")
  IO.FS.createDirAll outDir
  let all := dreggFiArtifacts ++ extraArtifacts (← Jsp2Statement.emitKey)
  match only with
  | none =>
    let mut lines : Array String := #[]
    for (name, prog) in all do
      lines := lines.push (← emitOne outDir name prog)
    IO.FS.writeFile (outDir / "MANIFEST.txt")
      (manifestHeader ++ "\n" ++ String.intercalate "\n" lines.toList ++ "\n")
  | some n =>
    match all.find? (·.1 == n) with
    | none => throw (IO.userError s!"--only {n}: no such artifact")
    | some (name, prog) =>
      let line ← emitOne outDir name prog
      let path := outDir / "MANIFEST.txt"
      let old ← if ← path.pathExists then IO.FS.readFile path else pure (manifestHeader ++ "\n")
      let ls := (old.splitOn "\n").filter (· ≠ "")
      let key := s!"{name}.bin "
      let ls := if ls.any (·.startsWith key) then ls.map (fun l => if l.startsWith key then line else l)
        else ls ++ [line]
      IO.FS.writeFile path (String.intercalate "\n" ls ++ "\n")
  return 0
