-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Spine.FlowAdmissionCodec
import Dsig.Spine.UniformZkByteVerifyKat

/-!
# Replay the public Flow admission recorded by panzk-notes

Set FLOW_RECORD_DIR to the same absolute directory for the Rust test
flow_admission_proof_verifies_and_rejects_tampering and for
`lake lean Dsig/Spine/FlowAdmissionReplay.lean` in dsig-v2/lean.
Only public proof bytes and the flat receiver's input values are used.
-/

namespace Dsig.Spine.FlowAdmissionReplay

open Dsig.Spine.FlowAdmissionCodec
open Dsig.Spine.BinPcsVerify hiding Proof
open Dsig.Spine.UniformZkByteCodec
open Dsig.Spine.UniformZkByteVerifyKat

set_option autoImplicit false

/-- Offset after one already decoded frame. Its inner size is word aligned. -/
private def nextHidden (b : Bytes) (start : Nat) :=
  let size := leNat ((b.drop start).take 8)
  let off := start + 8 + size
  off + 8 + 120 * leNat ((b.drop off).take 8)

/-- Check both serializations independently. The second file is the
concatenation of flat input arrays captured at the Rust receiver. -/
def check (b fields : ByteArray) : IO Unit := do
  let bs := b.data.toList
  let some p := decode bs | throw (IO.userError "Rust fixture refused")
  unless encode p == bs do throw (IO.userError "Rust encoding mismatch")
  for i in List.finRange mulCount do
    let m := p.mulProofs[i.val]?.map (·.inner)
    unless m.any (fun x => x.fits (mulShapes.get i)) do
      throw (IO.userError s!"multiplier {i.val} fails the typed round-trip shape")
  unless (decodeSlabProofWire bs).isNone do throw (IO.userError "word-only decoder accepted multipliers")
  let counts := p.runs.map fun r => (r.kind, r.sent.length, r.products.length)
  unless counts == [(0,119,1), (1,365,20), (1,2007,728), (3,48,0)] && p.batchSent.length == 49 do
    throw (IO.userError s!"unexpected run boundaries {counts}, batch {p.batchSent.length}")
  let flat := p.runs.flatMap (fun r => r.sent ++ r.products ++ r.cross ++ r.opened) ++ p.batchSent
  unless extsBytes flat == fields.data.toList do throw (IO.userError "flat values disagree")
  IO.println s!"Rust SLP1 {bs.length} bytes round trip, {fields.size} FlatC input bytes agree"
  IO.println s!"(kind, sent, products) = {counts}, batch {p.batchSent.length}"
  let count := nextHidden bs 8
  let first := count + 8
  let second := nextHidden bs first
  let shout := nextHidden bs second
  let wiring := shout + 16
  let opening := nextHidden bs wiring + 8
  let pcs := opening + 56 + 80 * p.opening.batch.rounds.length + 40
  let flips : List (String × Nat) :=
    [("tag padding", 5), ("word size", 8), ("outer width", 24),
     ("word seal", count - 128), ("run count", count), ("count high", count + 7),
     ("mul size", first), ("mul roots", first + 8), ("mul layers", first + 56),
     ("mul round", first + 64), ("sum groups", second + 8), ("sum size", second),
     ("shout", shout), ("arx", shout + 8), ("wiring size", wiring),
     ("wiring parts", wiring + 8), ("wiring seal", opening - 16),
     ("opening size", opening - 8), ("ZKU1", opening), ("profile", opening + 8),
     ("batch rounds", opening + 48), ("PCS lanes", pcs), ("canopies", b.size - 8)]
  for (name, i) in flips do
    if (decode (b.set! i (b.get! i ^^^ 1)).data.toList).isSome then
      throw (IO.userError s!"accepted {name} at {i}")
  let other := [("empty", []), ("SLPC", tagWord "SLPC" ++ bs.drop 8),
    ("truncated", bs.take (bs.length - 1)), ("trailing", bs ++ [0]),
    ("removed runs", encode {p with mulProofs := []}),
    ("swapped runs", encode {p with mulProofs := p.mulProofs.reverse})]
  for (name, bad) in other do
    if (decode bad).isSome then throw (IO.userError s!"accepted {name}")
  for v in [katCase_e80, katCase_s128] do
    let wordOnly := (unhexByteArray v.proofHex).data.toList
    unless (decodeSlabProofWire wordOnly).isSome && (decode wordOnly).isNone do
      throw (IO.userError s!"word-only regression on {v.name}")
  IO.println s!"{flips.length + other.length} malformed cases refused, both word-only vectors preserved"

#eval show IO Unit from do
  if let some path ← IO.getEnv "FLOW_RECORD_DIR" then
    let dir : System.FilePath := path
    check (← IO.FS.readBinFile (dir / "admission.slp1")) (← IO.FS.readBinFile (dir / "fields.bin"))

end Dsig.Spine.FlowAdmissionReplay
