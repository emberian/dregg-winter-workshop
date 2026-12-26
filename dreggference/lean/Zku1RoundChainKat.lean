-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Jsp2Tree
import Dreggference.Evm.Cost.GasRun

open Dreggference.Evm.Zku1
open Dreggference.Evm.Cost.GasRun (run deploy gasAt)

/-- Execute representative successful calls on the runtime bytes, with all checks
enabled. Compare every output byte before reporting the frame's execution gas. -/
private def gasChecks (code : ByteArray) : IO Unit := do
  let to : Jaune.Address := 0x2222222222222222222222222222222222222222
  let world := deploy [(to, code)]
  let measure := fun (name : String) (input : List UInt8) (want : List Nat) => do
    let out := run world to (ByteArray.mk input.toArray) false
    unless out.finished && out.output == want.flatMap w32 do
      throw (IO.userError s!"{name} did not return its known answer")
    IO.println s!"ZKU1 {name} runtime_bytes={code.size} frame_gas={gasAt out to}"
  measure "keccakP12" (sel "keccakP12(uint256[25])" ++ Kat.keccakIn.flatMap w32) Kat.keccakOut
  measure "gf64Mul" (sel "gf64Mul(uint256,uint256)" ++
    w32 (Kat.gf64A.headD 0) ++ w32 (Kat.gf64B.headD 0)) [Kat.gf64C.headD 0]
  measure "extMul" (sel "extMul(uint256[5],uint256[5])" ++
    ((Kat.extA.take 5) ++ (Kat.extB.take 5)).flatMap w32) (Kat.extC.take 5)
  let chain := fun st claim plan wire =>
    sel "binPcsRoundChain(uint256[25],uint256[5],uint256[],bytes)" ++
      abiEnc (st ++ claim) [wordsArgOf plan, bytesArgOf wire]
  let seed := [1, 3, 5, 7, 9]
  measure "empty" (chain Kat.keccakIn seed [] []) seed
  for name in ["c13/honest", "c17/honest"] do
    let some (st, claim, plan, wire, fin, true) := roundChainCase name
      | throw (IO.userError s!"missing valid round-chain fixture {name}")
    measure name (chain st claim plan wire) fin


/-- `zku1-roundchain-kat OUT`: run `Dreggference.Evm.Zku1.katChecks` and
`Dreggference.Evm.Jsp2Tree.katChecks`, the known answers of the emitted ZKU1 and Jsp2Tree bytecode
under Jaune, compiled; on any failure name it and exit 1 without writing.
Then write `roundChainKatJson`, the round-chain cases the Foundry test `Zku1SemVmVerifier.t.sol`
reads as `evm/artifacts/kats/zku1_roundchain.json`. -/
def main (args : List String) : IO UInt32 := do
  if args == ["--gas"] then
    let .ok code := zku1Prog.compile | throw (IO.userError "ZKU1 compilation failed")
    gasChecks code
    return 0
  if let ["--gas", path] := args then
    gasChecks (← IO.FS.readBinFile path)
    return 0
  let [out] := args | throw (IO.userError "usage: zku1-roundchain-kat OUT.json | --gas [runtime.bin]")
  let failed := (Dreggference.Evm.Zku1.katChecks () ++ Dreggference.Evm.Jsp2Tree.katChecks ()).filter (!·.2)
  for (name, _) in failed do
    IO.eprintln s!"zku1-roundchain-kat: known answer fails: {name}"
  if !failed.isEmpty then return 1
  IO.FS.writeFile out (Dreggference.Evm.Zku1.roundChainKatJson () ++ "\n")
  return 0
