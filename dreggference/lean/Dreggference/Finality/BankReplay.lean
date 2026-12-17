-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.Bank
import Dreggference.Finality.Address
import Dreggference.Finality.Streaming
import Dreggference.Finality.DeltaReplay
import Dreggference.Finality.HeadBytes
import Dreggference.Finality.Osaka
import Lean.Data.Json

/-! Differential replay of the actual Run10 changes exported by
`bank-replay trace DIR`. The native receiver verifies both target blocks,
their full XOF updates, SHA-256 digests, and consistency with retained
EVM inputs before export. Lean consumes that trusted test trace. It
recomputes the deployment digest, canonical program-derived addresses, Keccak
commitments, time and exact record from the account images. Authority still
comes from the receiver. Never enroll the producer's own policy.
-/
namespace Dreggference.Finality.BankReplay
open Solana
open Solana.Bank
open Lean (Json)
set_option autoImplicit false

private def req (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def readJson (path : System.FilePath) : IO Json := do
  IO.ofExcept <| Json.parse (← IO.FS.readFile path)

private def field (v : Json) (name : String) := IO.ofExcept (v.getObjVal? name)

private def hex (v : Json) : IO Bytes := do
  let s ← IO.ofExcept v.getStr?
  req (s.length % 2 == 0) "hex length"
  let mut hi := 0
  let mut acc := []
  for c in s.toList, i in [0:s.length] do
    let digit := "0123456789abcdef".toList.idxOf c
    req (digit < 16) "hex digit"
    if i % 2 == 0 then hi := 16 * digit
    else acc := (hi + digit).toUInt8 :: acc
  return acc.reverse

private def bytes (v : Json) (name : String) (n : Nat := 32) : IO Bytes := do
  let b ← hex (← field v name)
  req (b.length == n) name
  return b

private def nat (v : Json) (name : String) := IO.ofExcept (v.getObjValAs? Nat name)

private def rows (dir : System.FilePath) (j : Json) : IO (List Bytes) := do
  let mut xs := []
  for file in (← IO.ofExcept j.getArr?) do
    let name ← IO.ofExcept file.getStr?
    req (name.endsWith ".bin" && !name.contains '/' && !name.contains '\\') "row name"
    xs := (← IO.FS.readBinFile (dir / name)).data.toList :: xs
  return xs.reverse

private def k (x : Bytes) : Bytes :=
  let value := Osaka.keccak x
  (List.range 32).map fun i => (value >>> ((31-i)*8)).toUInt8

/-- Cache just one deployment. A different body is always hashed in full. -/
def sha (elf : ByteArray) (digest : Nat) (body : Bytes) : Nat :=
  if body.toArray == elf.data then digest else be (Streaming.sha256 body)

theorem sha_exact (elf : ByteArray) (body : Bytes) :
    sha elf (be (Streaming.sha256 elf.data.toList)) body = be (PanZk.Passkey.sha256 body) := by
  unfold sha
  simp only [Streaming.sha256_eq, beq_iff_eq]
  split
  · next eq =>
    have same := congrArg Array.toList eq
    change body.toArray.toList = elf.data.toList at same
    rw [List.toList_toArray] at same
    rw [same]
  · rfl

private def request (j : Json) : IO Request := do
  let outcome ← IO.ofExcept (← field j "outcome").getStr?
  req (outcome == "fill" || outcome == "expiry") "outcome"
  let tier ← nat j "tier"
  req (tier ≤ 255) "tier"
  return ⟨← nat j "slot", ← bytes j "genesis", tier.toUInt8, ← bytes j "terms" 376,
    ← bytes j "pin", ← bytes j "payer", ← bytes j "payee" 20,
    if outcome == "fill" then 1 else 2, .credit⟩

def fixture (dir trusted binary : System.FilePath) : IO Unit := do
  let pins ← readJson trusted
  let anchor ← field pins "anchor"
  let policy ← field pins "policy"
  let expected ← readJson (dir / "expected.json")
  -- Fixed upgradeable loader, Clock and system-variable owner.
  let p : Policy := ⟨← bytes anchor "genesis", ← bytes anchor "program",
    HeadBytes.be 32 0x02a8f6914e88a1b0e210153ef763ae2b00c2b93d16c124d2c0537a1004800000,
    HeadBytes.be 32 0x06a7d51718c774c928566398691d5eb68b5eb8a39b4b6d5c73555b2100000000,
    HeadBytes.be 32 0x06a7d5171875f729c73d93408f216120067ed88c76e08c287fc1946000000000,
    be (← bytes anchor "elf")⟩
  let elf ← IO.FS.readBinFile (dir / "approved.so")
  let digest := be (Streaming.sha256 elf.data.toList)
  req (digest == p.elf) "approved deployment digest"
  let o : ProjectionHashes := ⟨sha elf digest,k,Address.pda⟩
  IO.println s!"Lean SHA256 matched {elf.size} ELF bytes"
  for (group,names) in [("credit",["credit"]),("expire",["expire","second"])] do
    let j ← readJson (dir / (group ++ ".json"))
    let t : Header := ⟨be p.genesis, ← nat anchor "version", ← nat j "slot",
      be (← bytes j "block"), be (← bytes j "bank"), be (← bytes j "last"), ← nat j "nanos"⟩
    let d : SignedDifference.Delta := ⟨← rows dir (← field j "post"), ← rows dir (← field j "pre")⟩
    req (shape d) "noncanonical account images"
    DeltaReplay.verify binary t j d
    for name in names do
      let r ← request (← field policy name)
      let some record := project o p r t d | throw (IO.userError s!"projection failed: {name}")
      req (record == (← bytes expected name 197)) s!"EVM mismatch: {name}"
      IO.println s!"Run10 slot {t.slot} {name} matched {record.length} EVM bytes"

end Dreggference.Finality.BankReplay
