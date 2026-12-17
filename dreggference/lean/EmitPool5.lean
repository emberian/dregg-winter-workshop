-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.ExitP

/-! `emit-pool5`: write the programs of one S03 deployment and its `schedule.json` for
`pool5-plan`, using the linkers Lake compiled and checked.

* `s03 CHAIN DEPLOYER NONCE DIR`: atomic S03 on `CHAIN`.
* `exitp CHAIN DEPLOYER NONCE DIR [GRAPH]`: atomic S03 with the ExitP router and modules.
* `s03-sepolia DIR`: the published Sepolia deployment (deferred root publication).

The S03 tape and the default ExitP graph are read from this Lake project, found from the
executable's own path (`.lake/build/bin/emit-pool5`). -/
open Dreggference.Evm

private def project : IO System.FilePath := do
  let some root := (← IO.appPath).parent >>= (·.parent) >>= (·.parent) >>= (·.parent)
    | throw (IO.userError "cannot locate the Lake project from the executable path")
  return root

private def tape : IO ByteArray := do
  IO.FS.readBinFile ((← project) / "Dreggference" / "Evm" / "P3LocalLink.tape")

private def digit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def address (raw : String) : Except String Nat := do
  let some body := raw.dropPrefix? "0x" | throw "expected a 0x-prefixed deployer address"
  let chars := body.toString.toList
  if chars.length != 40 then throw "expected a 20-byte deployer address"
  let n ← chars.foldlM (fun acc ch => match digit ch with
    | some d => pure (acc * 16 + d)
    | none => throw "expected hex in the deployer address") 0
  if n = 0 then throw "expected a nonzero deployer address"
  return n

private def number (what raw : String) : Except String Nat :=
  match raw.toNat? with
  | some n => pure n
  | none => throw s!"expected a decimal {what}"

private def emit (dir : String) (linked : Except String (List (String × EvmProg)))
    (schedule : Lean.Json) : IO Unit := do
  P3LocalLink.write dir (← IO.ofExcept linked) schedule

def main : List String → IO Unit
  | ["s03", chain, deployer, nonce, dir] => do
    let (c, d, n) ← IO.ofExcept do
      pure (← number "chain id" chain, ← address deployer, ← number "nonce" nonce)
    emit dir (P3LocalLink.linkAtomic c d n (← tape))
      (P3LocalLink.schedule c d n true false)
  | "exitp" :: chain :: deployer :: nonce :: dir :: graph => do
    let (c, d, n) ← IO.ofExcept do
      pure (← number "chain id" chain, ← address deployer, ← number "nonce" nonce)
    let graph ← match graph with
      | [] => pure ((← project) / "Dreggference" / "Evm" / "ExitP.json")
      | [g] => pure (System.FilePath.mk g)
      | _ => throw (IO.userError "expected at most one ExitP graph")
    emit dir (ExitP.linkAt c d n (← tape) (← IO.FS.readBinFile graph))
      (P3LocalLink.schedule c d n true true)
  | ["s03-sepolia", dir] => do
    emit dir (P3LocalLink.linkSepolia (← tape))
      P3LocalLink.sepoliaSchedule
  | _ => throw (IO.userError
      "expected s03 CHAIN DEPLOYER NONCE DIR, exitp CHAIN DEPLOYER NONCE DIR [GRAPH] or s03-sepolia DIR")
