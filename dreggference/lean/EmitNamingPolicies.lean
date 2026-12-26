-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.ObliviousNamingCircuits

open Dreggference.ObliviousNaming
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl Dsig.Compiler.SlabCall

private def emit (dir : System.FilePath) (name : String) (c : SlabCircuit)
    (advice : Option (List Nat) := none) : IO Unit := do
  let bytes := encodeSlabCircuitSlbc c
  IO.FS.writeBinFile (dir / (name ++ ".slbc")) bytes
  IO.println s!"{name} words={c.numWords} public={c.pubIoWords.length} andRows={c.andRows.length} bytes={bytes.size}"
  if let some priv := advice then
    let circuit : Circuit := ⟨c, []⟩
    let inputs := c.pubIoWords ++ priv
    let order := circuit.schedule inputs
    unless circuit.runOkFast (fun _ => none) inputs order do
      throw (IO.userError s!"{name}: incomplete witness schedule")
    let run := encodeRun circuit (inputs.zip (List.range inputs.length)) order
    IO.FS.writeBinFile (dir / (name ++ ".slrn")) run
    IO.println s!"{name} inputs={inputs.length} runBytes={run.size}"

/-- Emit the three distinct keys and the two witness schedules used by Rust.
Each schedule takes public words first, then the following private inputs in order. -/
def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "usage: emit-naming-policies DIR")
  IO.FS.createDirAll out
  let (h, c) := SlabM.buildWith preonboardClaimBody
  -- The syntax gadget starts with eight byte-lane masks (see NamingExamples.claimExample).
  let act := h.senderSalt.indices.getLast?.getD 0 + 1
  emit out "preonboard_claim_v2" c (some (h.originHostDigest.indices ++ [h.len.idx] ++
    h.canonHandleWords.indices ++ h.senderSalt.indices ++
    (List.range 8).map (act + ·)))
  emit out "anon_guardian_recovery_v1" anonGuardianRecoveryCircuit
  let (g, pqtr) := SlabM.buildWith pqtr16GuardianRecoveryBody
  let seats := (List.range 8).flatMap fun i =>
    let s := g.slots i
    let r := s.opening.witness
    s.leafSalt.indices ++ s.guardianRoot.indices ++ [r.member.idx] ++
      r.seed.indices ++ r.keyHash.indices ++ [r.index.idx] ++
      (List.range 4).flatMap fun j => (r.siblings j).indices
  emit out "pqtr16_guardian_recovery_v1" pqtr (some ([g.secret.gateSpec.idx, g.secret.activeMask.idx] ++
    g.home.indices ++ g.address.indices ++ g.charterSalt.indices ++ seats))
