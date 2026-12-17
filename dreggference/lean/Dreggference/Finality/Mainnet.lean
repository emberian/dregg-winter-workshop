import Lean
import Dreggference.Finality.Ssz
import Dreggference.Finality.Quorum
import Dreggference.Finality.LightJson
import Dreggference.Finality.Program
import Dreggference.Finality.Authority
import PanZk.Passkey.Sha256

/-! Executable decoding and SHA-256 SSZ checks over captured Fulu updates.
Pure checks retain a pending BLS obligation. `authenticate` discharges it by
sending the exact Lean-selected keys, signing root and signature to the same
native blst primitive used by the receiver. No BLS implementation or signature
soundness theorem is asserted in Lean; that primitive remains a trusted backend. -/
namespace Dreggference.Finality.Mainnet
open Lean LightJson
set_option autoImplicit false

/-- The clock and signing fork version of the captured mainnet Fulu updates.
The private test committee signs under the same version. -/
def clock : Clock := ⟨16384, 411392 * 32⟩
def version : UInt64 := 6

def checkedHeader (j : Json) : Check (Ssz.Header × Ssz.Payload) := do
  let h ← header j
  let e ← payload (← field j "execution")
  let p ← words (← field j "execution_branch")
  ensure (Ssz.branch Ssz.sha (e.root Ssz.sha) p 25 h.body) "execution SSZ branch"
  pure (h,e)

def committee (d : Json) (name : String) (index : Nat) (state : Ssz.Word) : Check Ssz.Committee := do
  let roster ← LightJson.committee (← field d name)
  let p ← words (← field d (name ++ "_branch"))
  ensure (Ssz.branch Ssz.sha (roster.root Ssz.sha) p index state) "committee SSZ branch"
  pure roster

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
  let attested := Ssz.branch Ssz.sha (ae.root Ssz.sha) (← words (← field aj "execution_branch")) 25 a.body
  let fj ← field d "finalized_header"
  let f ← header fj
  let e ← payload (← field fj "execution")
  let p ← words (← field d "finality_branch")
  let paths := Ssz.fromHeaders Ssz.sha a f e p (← words (← field fj "execution_branch"))
  let root := a.root Ssz.sha
  let finality := Ssz.checkExecution Ssz.sha root e.blockHash paths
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
    Fulu.number (f.root Ssz.sha),Fulu.number e.blockHash,selected.length⟩
  return ⟨⟨vote,⟨fork,finality,attested,false,shape⟩⟩,
    Ssz.message Ssz.sha version genesis root,selected,signature,next⟩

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
  let b ← IO.ofExcept (fulu (← IO.ofExcept (field j "bootstrap")))
  let (h,_) ← IO.ofExcept (checkedHeader (← IO.ofExcept (field b "header")))
  unless Fulu.number (h.root Ssz.sha) == a.beacon && h.slot.toNat == a.slot do
    throw (IO.userError "receiver bootstrap")
  let current ← IO.ofExcept (committee b "current_sync_committee" 86 h.state)
  let id := Fulu.number (current.root Ssz.sha)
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
    return ⟨id,.cross first (Fulu.number (next.root Ssz.sha)) second⟩

end Dreggference.Finality.Mainnet
