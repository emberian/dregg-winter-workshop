-- SPDX-License-Identifier: AGPL-3.0-or-later
import Lean
import Dreggference.Finality.Ssz
import Dreggference.Finality.Quorum

/-! Decoders of the beacon API's light-client JSON (Fulu) into the SSZ containers of
`Dreggference.Finality.Ssz`: integers as decimal strings, bytes as `0x` hex of their exact width,
the execution payload header with `logs_bloom` and `extra_data` reduced to their SSZ field roots.
Decoding checks only widths and ranges; every opening is checked by the caller. -/
namespace Dreggference.Finality.LightJson
open Lean
set_option autoImplicit false

abbrev Check := Except String

def ensure (b : Bool) (why : String) : Check Unit := if b then pure () else throw why

def field (j : Json) (name : String) : Check Json := j.getObjVal? name

def text (j : Json) : Check String := j.getStr?

def nat (j : Json) : Check Nat := do
  let s ← text j
  match s.toNat? with
  | some n => pure n
  | none => throw "decimal integer"

def u64 (j : Json) : Check UInt64 := do
  let n ← nat j
  ensure (n < 2^64) "uint64 overflow"
  pure (UInt64.ofNat n)

def nibble (c : Char) : Check Nat :=
  if '0' ≤ c && c ≤ '9' then pure (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then pure (c.toNat - 'A'.toNat + 10)
  else throw "hex digit"

def hexPairs : List Char → Check (List UInt8)
  | [] => pure []
  | a :: b :: rest => do
    let x ← nibble a
    let y ← nibble b
    pure (UInt8.ofNat (16*x+y) :: (← hexPairs rest))
  | _ => throw "odd hex length"

def raw (j : Json) : Check (List UInt8) := do
  let s ← text j
  match s.toList with
  | '0' :: 'x' :: cs => hexPairs cs
  | _ => throw "hex prefix"

def vector (n : Nat) (j : Json) : Check (Vector UInt8 n) := do
  let a := (← raw j).toArray
  if h : a.size = n then pure ⟨a,h⟩ else throw "byte width"

def word (j : Json) : Check Ssz.Word := vector 32 j

def pad (xs : List UInt8) : Ssz.Word := Vector.ofFn fun i => xs[i.val]?.getD 0

def words (j : Json) : Check (List Ssz.Word) := do
  (← j.getArr?).toList.mapM word

/-- The `beacon` field of a light-client header. -/
def header (j : Json) : Check Ssz.Header := do
  let b ← field j "beacon"
  pure {
    slot := ← u64 (← field b "slot")
    proposer := ← u64 (← field b "proposer_index")
    parent := ← word (← field b "parent_root")
    state := ← word (← field b "state_root")
    body := ← word (← field b "body_root") }

def payload (e : Json) : Check Ssz.Payload := do
  let bloom ← vector 256 (← field e "logs_bloom")
  let extra ← raw (← field e "extra_data")
  ensure (extra.length ≤ 32) "extra_data length"
  let fee ← nat (← field e "base_fee_per_gas")
  ensure (fee < 2^256) "base fee overflow"
  let bloomFields : Nat → Ssz.Word := fun n =>
    Vector.ofFn fun i => bloom.toArray[32*n+i.val]!
  pure {
    parentHash := ← word (← field e "parent_hash")
    feeRecipientPadded := pad (← vector 20 (← field e "fee_recipient")).toList
    stateRoot := ← word (← field e "state_root")
    receiptsRoot := ← word (← field e "receipts_root")
    logsBloomRoot := Ssz.tree Ssz.sha bloomFields 3
    prevRandao := ← word (← field e "prev_randao")
    blockNumber := ← u64 (← field e "block_number")
    gasLimit := ← u64 (← field e "gas_limit")
    gasUsed := ← u64 (← field e "gas_used")
    timestamp := ← u64 (← field e "timestamp")
    extraDataRoot := Ssz.sha (pad extra) (Ssz.chunk (UInt64.ofNat extra.length))
    baseFeeLE := Vector.ofFn fun i => UInt8.ofNat (fee / 256^i.val)
    blockHash := ← word (← field e "block_hash")
    transactionsRoot := ← word (← field e "transactions_root")
    withdrawalsRoot := ← word (← field e "withdrawals_root")
    blobGasUsed := ← u64 (← field e "blob_gas_used")
    excessBlobGas := ← u64 (← field e "excess_blob_gas") }

/-- A Capella-and-later light-client header: beacon header, execution payload header and its
branch in the block body. -/
def lightHeader (j : Json) : Check Ssz.LightHeader := do
  pure ⟨← header j, ← payload (← field j "execution"), ← words (← field j "execution_branch")⟩

/-- A `SyncCommittee`: exactly 512 keys and the aggregate key, 48 bytes each. -/
def committee (c : Json) : Check Ssz.Committee := do
  let keys ← (← (← field c "pubkeys").getArr?).mapM (vector 48)
  let aggregate ← vector 48 (← field c "aggregate_pubkey")
  if h : keys.size = 512 then pure ⟨fun i => keys[i.val]'(by omega), aggregate⟩
  else throw "committee size"

/-- `sync_committee_bits`: the 64-byte SSZ bitvector. -/
def bitmap (j : Json) : Check Quorum.Bitmap := do
  let v ← vector 64 j
  pure (Quorum.unpack (ByteArray.mk v.toArray) v.size_toArray)

/-- The `data` of a `{version, data}` response of the Fulu fork. -/
def fulu (j : Json) : Check Json := do
  ensure ((← text (← field j "version")) == "fulu") "fork"
  field j "data"

end Dreggference.Finality.LightJson
