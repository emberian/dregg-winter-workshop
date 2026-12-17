-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.Votor
import Lean.Data.Json

/-! Read the actual public inputs consumed by check-epoch. These checks
recompute rank, bitmap and threshold decisions. Cryptographic evidence
continues to be checked by Agave and the separate lean-Solana-client
implementation. No IO verdict from this fixture is a trust anchor. -/
namespace Dreggference.Finality.Votor
open Lean (Json)
set_option autoImplicit false
namespace Replay

private abbrev Result := Except String

private def check (p : Bool) (msg : String) : Result Unit :=
  if p then pure () else throw msg

private def hex (j : Json) (width : Nat) : Result (List UInt8) := do
  let text ← j.getStr?
  check (text.length == 2 * width) "hex width"
  let mut acc := 0
  let mut out := []
  for c in text.toList, i in [0:text.length] do
    let digit := "0123456789abcdef".toList.idxOf c
    check (digit < 16) "hex alphabet"
    if i % 2 == 0 then acc := 16 * digit
    else out := UInt8.ofNat (acc + digit) :: out
  return out.reverse

private def be (xs : List UInt8) : Nat := xs.foldl (fun n b => 256 * n + b.toNat) 0

private def key58 (j : Json) (width : Nat) : Result Nat := do
  let text ← j.getStr?
  let mut key := 0
  for c in text.toList do
    let digit := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList.idxOf c
    check (digit < 58) "base58 alphabet"
    key := 58 * key + digit
  let zeroes := (text.toList.takeWhile (· == '1')).length
  let n := if key == 0 then 0 else key.log2 / 8 + 1
  check (zeroes + n == width) "base58 width"
  return key

private def number (j : Json) (field : String) : Result Nat := j.getObjValAs? Nat field

private def trial (j : Json) (slot version count : Nat) : Result Certificate := do
  let block := be (← hex (← j.getObjVal? "block") 32)
  let sig := be (← hex (← j.getObjVal? "signature") 96)
  let bitmap ← hex (← j.getObjVal? "bitmap") 4
  let some bits := decodeBitmap count bitmap | throw "unsupported bitmap"
  let some bytes := (Vote.notarize slot block version).payload | throw "vote overflow"
  check (bytes.length == 43) "notarization payload"
  return ⟨slot,block,⟨bits,sig⟩,none⟩

private def multi (doc : Json) (epoch : Nat) : Result Schedule := do
  let keys ← doc.getObjVal? "keys"
  let votes ← doc.getObjVal? "vote_accounts"
  let pops ← doc.getObjVal? "account_bound_pops"
  let tables ← doc.getObjVal? "tables"
  let row ← tables.getArrVal? (epoch - 1)
  for column in [keys,votes,pops,row] do
    check ((← column.getArr?).size == 3) "voter width"
  let mut voters := []
  -- The generator supplies distinct test identities. Node labels match the
  -- client's harness and intentionally arrive in non-rank order.
  for i in [1,2,0] do
    let key := be (← hex (← keys.getArrVal? i) 48)
    let vote := be (← hex (← votes.getArrVal? i) 32)
    let _ ← hex (← pops.getArrVal? i) 96
    let stake ← (← row.getArrVal? i).getNat?
    voters := voters ++ [Voter.mk vote (be (List.replicate 32 (i+4).toUInt8)) key stake]
  let s : Schedule := ⟨0, ← number doc "version", ← number doc "slots_per_epoch", epoch, 0, voters⟩
  check (wellFormed s && s.width == 32 && s.version == 50093) "bad generated schedule"
  return s


def generated (doc : Json) : Result Unit := do
  check ((← number doc "first_epoch") == 1) "wrong start epoch"
  let a ← multi doc 1
  let b ← multi doc 2
  check ((ranks a).map Voter.stake == [50,30,20] &&
    (ranks b).map Voter.stake == [49,30,21] &&
    (ranks a).map Voter.key == (ranks b).map Voter.key) "unexpected rank or weight"
  let mut seen : List (Nat × Nat × Nat) := []
  let mut signed : List Certificate := []
  for row in ← (← doc.getObjVal? "cases").getArr? do
    let slot ← number row "slot"
    let epoch ← number row "epoch"
    let carrier ← number row "carrier"
    let c ← trial row slot a.version 3
    let n := c.notar.bits.length
    check (slot ∈ [63,64] && epoch ∈ [1,2] && carrier == slot + 1 &&
      n ∈ [2,3] && c.notar.bits.all id && !seen.contains (slot,epoch,n)) "case matrix"
    seen := (slot,epoch,n) :: seen
    let chosen := if slot / a.width == 1 then a else b
    let forced := if epoch == 1 then a else b
    let bits := c.notar.bits
    let wt := weight (select (ranks forced) bits)
    let expected := if n == 3 then 100 else if epoch == 1 then 80 else 79
    check (wt == expected && weight (ranks forced) == 100 &&
      5 * weight (ranks forced) < 2^64) "signed weight"
    let accepted ← row.getObjValAs? Bool "accepted"
    let target ← row.getObjValAs? Bool "target_accepted"
    check (threshold (ranks forced) bits 4 == accepted &&
      threshold (ranks chosen) bits 4 == target) "quorum mismatch"
    if slot == 63 && n == 2 then
      check (carrier / a.width == 2 && target && !threshold (ranks b) bits 4) "carrier contrast"
    signed := c :: signed
  check (seen.length == 8 && signed.eraseDups.length == 4) "changed aggregate between tables"

private def single (samples : Json) (epoch version : Nat) : Result Schedule := do
  let entry ← (← samples.getArrVal? epoch).getArrVal? epoch
  let context ← entry.getObjVal? "context"
  check ((← number context "slot") / 32 == epoch) "context epoch"
  let value ← entry.getObjVal? "value"
  let [row] := (← (← value.getObjVal? "validators").getArr?).toList | throw "single rank"
  let voter : Voter := ⟨← key58 (← row.getObjVal? "votePubkey") 32,
    ← key58 (← row.getObjVal? "nodePubkey") 32,
    ← key58 (← row.getObjVal? "blsPubkeyCompressed") 48, ← number row "stake"⟩
  let s : Schedule := ⟨0, version, 32, epoch, 0, [voter]⟩
  check (wellFormed s && (← number row "rank") == 0 &&
    (← number value "epoch") == epoch &&
    weight (ranks s) == (← number value "totalStake")) "bad captured rank"
  return s

def captured (doc : Json) : Result (List Nat) := do
  let schedule ← doc.getObjVal? "schedule"
  let version ← number doc "version"
  check (version == 19904 && (← number schedule "slotsPerEpoch") == 32 &&
    !(← schedule.getObjValAs? Bool "warmup") &&
    (← number schedule "firstNormalSlot") == 0 &&
    (← number schedule "firstNormalEpoch") == 0) "unsupported capture schedule"
  let samples ← doc.getObjVal? "samples"
  let proofs ← doc.getObjVal? "proofs"
  let mut weights := []
  for slot in [31,32,63,64] do
    let s ← single samples (slot / 32) version
    let edge ← proofs.getObjVal? (toString slot)
    let c ← trial edge slot version 1
    let bits := c.notar.bits
    let rows := ranks s
    check (5 * weight rows < 2^64 && threshold rows bits 4 &&
      threshold (rows.map fun v => {v with stake := 1}) bits 4)
      "sole voter did not control denominator"
    weights := weights ++ [weight (select rows bits)]
  let [a,b,c,d] := weights | throw "missing capture"
  check (a == b && b == c && d == c + 100000000000 - 2282880) "unexpected stake change"
  return weights

end Replay

def fixture (dir : System.FilePath) : IO Unit := do
  let generated ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "quorum" / "fixture.json")))
  let captured ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "boundary.json")))
  IO.ofExcept (Replay.generated generated)
  let stakes ← IO.ofExcept (Replay.captured captured)
  IO.println "Votor: 8 target/table trials, 80/100 vs 79/100. Slot 63 uses epoch 1 despite carrier 64."
  IO.println s!"Captured weights at 31,32,63,64: {stakes}. Each sole voter also passes at weight one."
  IO.println "Scope: rank, bitmap and quorum only. BLS, registration, footer and schedule provenance external."

end Dreggference.Finality.Votor
