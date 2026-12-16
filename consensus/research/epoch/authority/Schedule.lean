import CertifiedLib

/-! Single-leader capture. The manifest comes from the receiver-pinned
snapshot. The next schedule must come from the same fresh replay directory.
The host checks all bank hashes before releasing observations. -/
namespace Schedule

def initial (m : Snapshot.Manifest) (epoch : UInt64) : Snapshot.EpochStakes := Id.run do
  for e in m.epochStakes do
    if e.epoch == epoch then return e
  return ⟨epoch, 0, Array.emptyWithCapacity 0⟩

def voter (e : Snapshot.EpochStakes) (leader : ByteArray) : Option Snapshot.Voter := Id.run do
  if e.voters.size != 1 then return none
  for v in e.voters do
    if v.node == leader && v.stake == e.total && v.stake != 0 && v.bls.size == 48 then
      return some v
  return none

def run : IO Unit := do
  let (ok, raw) ← Sys.readFileStrict "state/manifest.bin" 1000000
  let m := Snapshot.parse raw
  if !ok || m.error != "" || m.slot != 30 || m.epoch != 0 || m.slotsPerEpoch != 32 ||
      m.leaderScheduleOffset != 32 || m.warmup || m.firstNormalEpoch != 0 ||
      m.firstNormalSlot != 0 || m.epochStakes.size != 2 || m.blockId.size != 32 then
    IO.println s!"invalid manifest {m.error} {m.slot} {m.epochStakes.size} {m.blockId.size}"
    return
  let (fresh, encoded) ← Sys.readFileStrict "state/replay/stakes-2.bin" 176
  if !fresh || encoded.size != 176 || Wire.u64 encoded 0 != 2 then
    IO.println "missing scheduled table"
    return
  let (pinned, prior) ← Sys.readFileStrict "prior" 130
  if !pinned || prior.size != 130 || prior.extract 34 66 != m.blockId ||
      prior.extract 66 98 != m.hash || prior.extract 98 130 != m.blockhash then
    IO.println "different prior"
    return
  let version := Wire.u16 prior 0
  let epoch2 := Snapshot.EpochStakes.ofBytes encoded
  let mut tip : CertifiedBank.Tip := ⟨30, m.blockId, m.blockhash, prior.extract 2 34, m.hash⟩
  let mut output := ""
  for i in [31:66] do
    let epoch := tip.slot / m.slotsPerEpoch
    let table := if epoch == 2 then epoch2 else initial m epoch
    match voter table m.leader with
    | none =>
      IO.println "invalid authority"
      return
    | some v =>
      output := output ++ s!"{tip.slot} {Hex.encode tip.id} {Hex.encode tip.bank} {epoch} {Hex.encode v.bls} {v.stake} {Hex.encode v.vote} {Hex.encode v.node}"
    let (whole, block) ← Sys.readFileStrict s!"blocks/{i}.block" 200000
    if !whole || block.extract 0 8 != "LSBLOCK1".toUTF8 ||
        block.extract 8 40 != m.leader || block.extract 40 72 != tip.tick ||
        block.extract 72 104 != tip.root then
      IO.println s!"bad envelope {i}"
      return
    let signers := Alpenglow.signers epoch table.voters
    let raw := block.extract 104 block.size
    match CertifiedBank.advance tip m.leader version signers raw true with
    | none =>
      IO.println s!"bad ancestry or certificate {i}"
      return
    | some next =>
      -- Export the same fast aggregate to the independent native verifier.
      let n := raw.size / Shred.dataPayload
      let mut shreds : Array ByteArray := Array.emptyWithCapacity n
      for k in [0:n] do
        shreds := shreds.push (raw.extract (k * Shred.dataPayload) ((k + 1) * Shred.dataPayload))
      let cert := Alpenglow.parse (Block.contents shreds).certificates
      if h : cert.finalSignatures.size = 1 ∧ cert.finalBits.size = 1 then
        let sig := cert.finalSignatures[0]'(by omega)
        let bits := cert.finalBits[0]'(by omega)
        output := output ++ s!" {Hex.encode sig} {Hex.encode bits}\n"
      else
        IO.println s!"expected one fast certificate {i}"
        return
      tip := next
  IO.print output

end Schedule

def main : IO Unit := Schedule.run
