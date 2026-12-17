import Lean
import Dreggference.Finality.Ssz
import Dreggference.Finality.Quorum
import Dreggference.Finality.Program
import Dreggference.Finality.Authority
import PanZk.Passkey.Sha256

/-! Executable decoding and SHA-256 SSZ checks over captured Fulu updates.
Pure checks retain a pending BLS obligation. `authenticate` discharges it by
sending the exact Lean-selected keys, signing root and signature to the same
native blst primitive used by the receiver. No BLS implementation or signature
soundness theorem is asserted in Lean; that primitive remains a trusted backend. -/
namespace Dreggference.Finality.Mainnet
open Lean
set_option autoImplicit false
abbrev Check := Except String

/-- The clock and signing fork version of the captured mainnet Fulu updates.
The private test committee signs under the same version. -/
def clock : Clock := ⟨16384, 411392 * 32⟩
def version : UInt64 := 6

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

def hash (a b : Ssz.Word) : Ssz.Word :=
  let digest := (PanZk.Passkey.sha256 (a.toList ++ b.toList)).toArray
  Vector.ofFn fun i => digest[i.val]!

def pad (xs : List UInt8) : Ssz.Word := Vector.ofFn fun i => xs[i.val]?.getD 0

def words (j : Json) : Check (List Ssz.Word) := do
  (← j.getArr?).toList.mapM word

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
    logsBloomRoot := Ssz.tree hash bloomFields 3
    prevRandao := ← word (← field e "prev_randao")
    blockNumber := ← u64 (← field e "block_number")
    gasLimit := ← u64 (← field e "gas_limit")
    gasUsed := ← u64 (← field e "gas_used")
    timestamp := ← u64 (← field e "timestamp")
    extraDataRoot := hash (pad extra) (Ssz.chunk (UInt64.ofNat extra.length))
    baseFeeLE := Vector.ofFn fun i => UInt8.ofNat (fee / 256^i.val)
    blockHash := ← word (← field e "block_hash")
    transactionsRoot := ← word (← field e "transactions_root")
    withdrawalsRoot := ← word (← field e "withdrawals_root")
    blobGasUsed := ← u64 (← field e "blob_gas_used")
    excessBlobGas := ← u64 (← field e "excess_blob_gas") }

def checkedHeader (j : Json) : Check (Ssz.Header × Ssz.Payload) := do
  let h ← header j
  let e ← payload (← field j "execution")
  let p ← words (← field j "execution_branch")
  ensure (Ssz.branch hash (e.root hash) p 25 h.body) "execution SSZ branch"
  pure (h,e)

def committee (d : Json) (name : String) (index : Nat) (state : Ssz.Word) : Check Ssz.Committee := do
  let c ← field d name
  let keys ← (← (← field c "pubkeys").getArr?).mapM (vector 48)
  let aggregate ← vector 48 (← field c "aggregate_pubkey")
  if h : keys.size = 512 then
    let roster : Ssz.Committee := ⟨fun i => keys[i.val]'(by omega), aggregate⟩
    let p ← words (← field d (name ++ "_branch"))
    ensure (Ssz.branch hash (roster.root hash) p index state) "committee SSZ branch"
    pure roster
  else throw "committee size"

def data (j : Json) : Check Json := do
  ensure ((← text (← field j "version")) == "fulu") "fork"
  field j "data"

structure Update where
  report : Program.Report
  signing : Ssz.Word
  keys : List Ssz.Key
  signature : Vector UInt8 96
  next : Option Ssz.Committee

/-- Compute the exact obligations, retaining the outstanding aggregate.
A rotation is an opening under this same attested state. -/
def project (wrapper : Json) (rotate : Bool) (keys : Ssz.Committee)
    (genesis : Ssz.Word) : Check Update := do
  let fork := (← text (← field wrapper "version")) == "fulu"
  let d ← field wrapper "data"
  let aj ← field d "attested_header"
  let a ← header aj
  let ae ← payload (← field aj "execution")
  let attested := Ssz.branch hash (ae.root hash) (← words (← field aj "execution_branch")) 25 a.body
  let fj ← field d "finalized_header"
  let f ← header fj
  let e ← payload (← field fj "execution")
  let p ← words (← field d "finality_branch")
  let paths := Ssz.fromHeaders hash a f e p (← words (← field fj "execution_branch"))
  let root := a.root hash
  let finality := Ssz.checkExecution hash root e.blockHash paths
  let next ← if rotate then
      some <$> committee d "next_sync_committee" 87 a.state
    else pure none
  let shape := if rotate then next.isSome else
    !(d.getObjVal? "next_sync_committee").isOk && !(d.getObjVal? "next_sync_committee_branch").isOk
  let aggregate ← field d "sync_aggregate"
  let bits := ByteArray.mk (← vector 64 (← field aggregate "sync_committee_bits")).toArray
  let some selected := Quorum.select? (Array.ofFn keys.keys) bits | throw "sync committee"
  let sig ← u64 (← field d "signature_slot")
  let signature ← vector 96 (← field aggregate "sync_committee_signature")
  let vote : Vote := ⟨sig.toNat,a.slot.toNat,Fulu.number root,f.slot.toNat,
    Fulu.number (f.root hash),Fulu.number e.blockHash,selected.length⟩
  return ⟨⟨vote,⟨fork,finality,attested,false,shape⟩⟩,
    Fulu.message hash version genesis root,selected,signature,next⟩

/-- The subprocess accepts only these exact bytes. It implements the same blst
aggregate primitive used by the native receiver; no decision bit is supplied.
The executable path is trusted configuration, like the native verifier itself. -/
def verifyBls (binary : System.FilePath) (u : Update) : IO Bool := do
  unless 0 < u.keys.length && u.keys.length ≤ 512 do
    throw (IO.userError "BLS key count")
  let count := u.keys.length
  let countBytes := [UInt8.ofNat count, UInt8.ofNat (count / 256)]
  let bytes := countBytes ++ u.signing.toList ++ u.signature.toList ++
    u.keys.flatMap (·.toList)
  let result ← IO.Process.binOutput { cmd := binary.toString, args := #["--bls"] }
    (some (ByteArray.mk bytes.toArray))
  return result.exitCode == 0 && result.stdout == "bls-ok\n".toUTF8

private def check (binary : System.FilePath) (a : Head) (prev stage : Nat)
    (u : Update) : IO Program.Report := do
  let complete := {u.report with facts := {u.report.facts with bls := ← verifyBls binary u}}
  unless Program.pass clock a prev stage complete do throw (IO.userError "Fulu admission")
  return complete

/-- All public checks for both routes precede construction of Program.Input.
There is no caller boolean for BLS and no caller-supplied next committee. -/
def authenticate (a : Head) (j : Json) (binary : System.FilePath) : IO Program.Input := do
  let b ← IO.ofExcept (data (← IO.ofExcept (field j "bootstrap")))
  let (h,_) ← IO.ofExcept (checkedHeader (← IO.ofExcept (field b "header")))
  unless Fulu.number (h.root hash) == a.beacon && h.slot.toNat == a.slot do
    throw (IO.userError "receiver bootstrap")
  let current ← IO.ofExcept (committee b "current_sync_committee" 86 h.state)
  let id := Fulu.number (current.root hash)
  let genesis := pad (HeadBytes.be 32 (HeadBytes.genesisRoot a))
  let last ← IO.ofExcept (field j "finality")
  match j.getObjVal? "update" with
  | .error _ =>
    let u ← IO.ofExcept (project last false current genesis)
    return ⟨id,.same (← check binary a a.slot 0 u)⟩
  | .ok update =>
    let u ← IO.ofExcept (project update true current genesis)
    let first ← check binary a a.slot 1 u
    let some next := u.next | throw (IO.userError "expected next roster")
    let v ← IO.ofExcept (project last false next genesis)
    let second ← check binary a first.vote.finalized 2 v
    return ⟨id,.cross first (Fulu.number (next.root hash)) second⟩

end Dreggference.Finality.Mainnet
