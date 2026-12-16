import RunReplay

/-! One local, three-voter, two-epoch differential. The fixture adapter supplies
two separate epoch files and the certificate bytes, never any expected answer.
The two tables are inputs to this exercise, not certified by the votes. -/
namespace Quorum

def bit (ok : Bool) : String := if ok then "1" else "0"

-- These two tables change stake, keeping all three registrations.
def registered (a b : Snapshot.EpochStakes) (proofs : ByteArray) : Bool := Id.run do
  if a.voters.size != 3 || b.voters.size != 3 || proofs.size != 288 then return false
  for i in [0:3] do
    if h : i < a.voters.size ∧ i < b.voters.size then
      let first := a.voters[i]'h.left
      let next := b.voters[i]'h.right
      if first.vote != next.vote || first.bls != next.bls || first.node != next.node ||
          !Alpenglow.possessed first.vote first.bls (proofs.extract (96*i) (96*(i+1))) then
        return false
    else
      return false
  return true

def power (c : Alpenglow.Certs) (s : Alpenglow.Signers) (version : UInt64) : UInt64 :=
  let message := Alpenglow.vote 1 c.finalSlot c.finalBlock version
  if h : 0 < c.finalBits.size ∧ 0 < c.finalSignatures.size then
    Alpenglow.signedStake s (c.finalBits[0]'h.left) (c.finalSignatures[0]'h.right) message
  else 0

def run : IO Unit := do
  let (ok1, a) ← Sys.readFileStrict "first.stakes" 496
  let (ok2, b) ← Sys.readFileStrict "second.stakes" 496
  let (ok3, row) ← Sys.readFileStrict "case.bin" 1024
  if !ok1 || !ok2 || !ok3 || a.size != 496 || b.size != 496 || row.size < 160 then
    IO.println "bad fixture"
    return
  let first := Snapshot.EpochStakes.ofBytes a
  let second := Snapshot.EpochStakes.ofBytes b
  let (whole, proofs) ← Sys.readFileStrict "proofs.bin" 288
  if !whole || !registered first second proofs then
    IO.println "registration refused"
    return
  let trial := Wire.u64 row 0
  let carrier := Wire.u64 row 8
  let version := Wire.u16 row 16
  let c := Alpenglow.parse (row.extract 18 row.size)
  if c.error != "" || c.finalBits.size != 1 || c.finalSignatures.size != 1 ||
      first.epoch != 1 || second.epoch != 2 || (trial != 1 && trial != 2) then
    IO.println "bad certificate or table"
    return
  let (known, expected) ← Sys.readFileStrict "request.bin" 40
  if !known || expected.size != 40 || Wire.u64 expected 0 != c.finalSlot ||
      expected.extract 8 40 != c.finalBlock then
    IO.println "wrong target"
    return
  -- The no-warmup cluster has 32 slots per epoch. Start cold, select
  -- the carrier's voters, then make replay look up the actual target.
  let m := { Snapshot.Manifest.failed "" with
    slotsPerEpoch := 32, epochStakes := #[first, second] }
  let empty := Alpenglow.signers 0 (Array.emptyWithCapacity 0)
  let via := RunReplay.signersFor m empty carrier
  let chosen := RunReplay.signersFor m via c.finalSlot
  let absent := RunReplay.signersFor {m with epochStakes := Array.emptyWithCapacity 0} empty c.finalSlot
  -- Counterfactual branch: same epoch numbers, keys and total but opposite
  -- schedules. The cache lifetime belongs to the caller of signersFor.
  let other := { m with epochStakes := #[
    { first with voters := second.voters }, { second with voters := first.voters }] }
  let borrowed := RunReplay.signersFor other empty c.finalSlot
  let crossed := RunReplay.signersFor m borrowed c.finalSlot
  let cold := RunReplay.signersFor m empty c.finalSlot
  let forced := Alpenglow.signers trial (RunReplay.stakesOf m trial).voters
  let stake := power c forced version
  let raw := bit (Alpenglow.finalProven c forced version)
  let target := bit (Alpenglow.finalProven c chosen version)
  let carried := bit (Alpenglow.finalProven c via version)
  let missing := bit (Alpenglow.finalProven c absent version)
  let reused := bit (Alpenglow.finalProven c crossed version)
  let reset := bit (Alpenglow.finalProven c cold version)
  IO.println s!"{c.finalSlot} {chosen.epoch} {via.epoch} {stake} {forced.total} {raw} {target} {carried} {missing} {reused} {reset}"

end Quorum

def main : IO Unit := Quorum.run
