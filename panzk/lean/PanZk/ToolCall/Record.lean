import PanZk.Bushel.Authmesh
import PanZk.WitnessedCall.Run

/-! # `PanZk.ToolCall.Record` — a capability over a web2 service, and the record of one call

An agent calls a web service (a model API, a git host, a mail API) under a capability it was
granted. The account's credential is held by a broker (keygate), which releases it into one
request and never to the agent; the exchange is witnessed by the pqtlsn notary; and what is left
is a record anyone can check. This file fixes the objects; `PanZk.ToolCall.Statement` says what a
record establishes.

* A `Capability` is one call shape of one server: the server name, the call template of
  `PanZk.WitnessedCall` (method, request target, headers with the credential header's value a
  `credential` hole, the body's JSON skeleton), the holes the capability pins itself (a system
  prompt committed, a literal shown), the named slots the caller fills, how the response is read,
  and the price of a call in units of a grant's budget slice.
* A capability is an Authmesh object (`Capability.objectOf`): its **host** is the bushel (the
  index of the digest of its server name) and its **call shape** the instance, named by the
  digest of the whole capability. So a grant scoped to a bushel covers every capability of one host, a
  grant scoped to an object covers one call shape, and an operation bit is an HTTP method
  (`methodBit`, keygate's order). Scope, operations, budget slice and expiry of a tool grant are
  Authmesh's own.
* `CallAuth` is what authorizes one call: the agent, the root it acts for, the presented grant's
  public statement, the discharge tokens it presents for the grant's third-party caveats, the
  capability's digest, the arguments as the verifier sees them, the meter before the call and the
  era. `CallAuth.digest` (32 bytes) is the `auth` input of the witnessed
  call's context (`PanZk.WitnessedCall.Run`), so the notary's signed statement commits to the
  authorization before the session's keys exist.
* `CallRecord` is a `CallAuth` and its outcome: a witnessed call (the `CallInstance` a
  `WitnessedCall` certificate is about, with the opening of its context), or a refusal that names
  its `Clause`. A witnessed record is, with its authorization hashed, the entry of a sealed run
  (`CallRecord.witnessedCall`, `PanZk.WitnessedCall.Run.CallRecord`): the transcript holds the
  commitment, the journal its opening. The agent's journal holds one record per call, refused
  calls included, as the four words of `CallRecord.digest` an entry of its cell publishes.

Bytes are `PanZk.WitnessedCall.Bytes` (`List Nat`), digests Keccak-256 (`keccak256Sponge` of
pqtlsn's specification) under a domain label. The encodings of `AuthGrant`, of a scope and of a
discharge token are `dregg-authmesh`'s (`AuthGrant::bytes`, `GrantScope::bytes`,
`DischargeToken::bytes`). -/

namespace PanZk.ToolCall

open PanZk.Bushel PanZk.WitnessedCall

set_option autoImplicit false

/-! ## Encodings -/

/-- `n` as eight little-endian bytes. -/
def le8 (n : Nat) : Bytes := leBytes 8 n

/-- A length-prefixed run of bytes. -/
def framed (s : Bytes) : Bytes := le8 s.length ++ s

/-- Keccak-256 of `label ++ msg` (`Run.keccak`, pqtlsn's `keccak256Sponge`). -/
def keccak (label : String) (msg : Bytes) : Bytes := Run.keccak (ascii label ++ msg)

theorem keccak_length (label : String) (msg : Bytes) : (keccak label msg).length = 32 := by
  simp [keccak, Run.keccak, ofU8, PqTlsn.Spec.Keccak.keccak256Sponge_length]

theorem keccak_byteRange (label : String) (msg : Bytes) : ByteRange (keccak label msg) :=
  Run.byteRange_ofU8 _

/-- The 64-bit index of a digest: its first eight bytes, little-endian. -/
def index (d : Bytes) : BitVec 64 := BitVec.ofNat 64 (leNat (d.take 8))

/-- `GrantScope::bytes`: the tag, the bushel word, then the object's 50-byte name (zeros unless the
scope names one object). -/
def scopeBytes : GrantScope → Bytes
  | .any => [0] ++ le8 0 ++ List.replicate 50 0
  | .bushel b => [1] ++ le8 b.toNat ++ List.replicate 50 0
  | .object b i => [2] ++ le8 b.toNat ++ leBytes 50 i.toNat

/-- `AuthGrant::bytes`: root, holder, mask, offset, cap, expiry, the scope, then the caveats. -/
def grantBytes (g : AuthGrant) : Bytes :=
  le8 g.root.toNat ++ le8 g.holder.toNat ++ le8 g.opsMask.toNat ++ le8 g.offset.toNat ++
    le8 g.cap.toNat ++ le8 g.expiryEra.toNat ++ scopeBytes g.scope ++ le8 g.caveats.length ++
    g.caveats.flatMap fun c => le8 c.verifier.toNat ++ le8 c.caveatId.toNat

/-- `DischargeToken::bytes`: verifier, caveat, subject, nonce and expiry, the target scope, then
`1` and the 50 bytes of the call binding, or `0`. -/
def dischargeBytes (d : DischargeToken) : Bytes :=
  le8 d.verifier.toNat ++ le8 d.caveatId.toNat ++ le8 d.subject.toNat ++ le8 d.dischargeNonce.toNat ++
    le8 d.expiryEra.toNat ++ scopeBytes d.targetScope ++
    match d.callBind with
    | some b => [1] ++ leBytes 50 b.toNat
    | none => [0]

/-- A hole view as bytes: `0` and the shown value, `1` hidden, `2` and the commitment. -/
def viewBytes : HoleView → Bytes
  | .shown v => [0] ++ framed v
  | .hidden => [1]
  | .committed c => [2] ++ framed c

/-! ## Capabilities -/

/-- The HTTP methods in operation-bit order (keygate's `METHODS`): bit `i` of a grant's mask
permits method `i`. -/
def methods : List String := ["GET", "HEAD", "POST", "PUT", "PATCH", "DELETE"]

/-- The operation bit of a method. -/
def methodBit (m : Bytes) : Option Nat := methods.findIdx? fun s => ascii s == m

/-- A capability over one call shape of one web2 server. -/
structure Capability where
  /-- The server name: the SNI, the `Host` header and the certificate's name. -/
  server : Bytes
  method : Bytes
  /-- The request target (path and query), fixed. -/
  target : Bytes
  /-- Headers after `Host`, in order; the credential header's value is a `credential` hole. -/
  headers : List (Bytes × HeaderValue)
  /-- The body's JSON skeleton. -/
  body : TVal
  /-- What a verifier is told about the holes the capability fixes itself. -/
  pinned : List (Nat × HoleView)
  /-- The holes the caller fills, by name. -/
  slots : List (Bytes × Nat)
  form : ResponseForm
  /-- Units of a grant's budget slice one call costs. -/
  price : UInt64

namespace Capability

/-- The operation bit of the capability's method. -/
def op (cap : Capability) : Option Nat := methodBit cap.method

/-- The hole a slot name fills. -/
def slotHole (cap : Capability) (name : Bytes) : Option Nat := cap.slots.lookup name

def headerBytes : Bytes × HeaderValue → Bytes
  | (n, .shown v) => framed n ++ [0] ++ framed v
  | (n, .credential i) => framed n ++ [1] ++ le8 i

def pieceBytes : Piece → Bytes
  | .lit s => [0] ++ framed s
  | .hole i => [1] ++ le8 i

def formByte : ResponseForm → Nat
  | .json => 0
  | .eventStream => 1

/-- Everything a capability fixes, as bytes. The body enters as its skeleton (`TVal.skel`), the
literal bytes and holes the request body is rendered from. -/
def bytes (cap : Capability) : Bytes :=
  framed cap.server ++ framed cap.method ++ framed cap.target ++
    le8 cap.headers.length ++ cap.headers.flatMap headerBytes ++
    le8 cap.body.skel.length ++ cap.body.skel.flatMap pieceBytes ++
    le8 cap.pinned.length ++ cap.pinned.flatMap (fun (i, v) => le8 i ++ viewBytes v) ++
    le8 cap.slots.length ++ cap.slots.flatMap (fun (n, i) => framed n ++ le8 i) ++
    [formByte cap.form] ++ le8 cap.price.toNat

/-- The capability's 32-byte digest. -/
def digest (cap : Capability) : Bytes := keccak "toolcall/capability/v1" cap.bytes

/-- The bushel of a host: the index of the digest of its server name. -/
def hostBushel (server : Bytes) : BushelId := index (keccak "toolcall/host/v1" server)

/-- The capability's name as an Authmesh object name: its 32-byte digest, zero-extended to 50
bytes (`ObjectName::from_bytes`). -/
def name (cap : Capability) : ObjectName := BitVec.ofNat 400 (leNat cap.digest)

/-- The Authmesh object of a capability: its host's bushel, and its name. -/
def objectOf (cap : Capability) : Target := ⟨hostBushel cap.server, cap.name⟩

/-- What a verifier is told about hole `i` of a call whose caller's slot fills are `args`: the
caller's view for a hole one of its slots names, the capability's own for a pinned hole, and
`hidden` otherwise. -/
def view (cap : Capability) (args : List (Bytes × HoleView)) (i : Nat) : HoleView :=
  match (cap.slots.find? fun s => s.2 = i).bind fun s => args.lookup s.1 with
  | some v => v
  | none => (cap.pinned.lookup i).getD .hidden

/-- The call template of a call with slot fills `args`. -/
def template (cap : Capability) (args : List (Bytes × HoleView)) : CallTemplate where
  method := cap.method
  target := cap.target
  headers := cap.headers
  body := cap.body
  holes := cap.view args

/-- The witnessed-call instance of a call with slot fills `args`, the notary's signed statement
`statement` and the response parts `reveals` the call shows. -/
def callInstance (cap : Capability) (args : List (Bytes × HoleView)) (statement : Bytes)
    (reveals : List Reveal) : CallInstance where
  serverName := cap.server
  statement := statement
  template := cap.template args
  form := cap.form
  reveals := reveals

end Capability

/-! ## The record of a call -/

/-- What authorizes one call. -/
structure CallAuth where
  /-- The caller: the holder of the presented grant. -/
  agent : PrincipalId
  /-- The authority the call acts for: the root of the grant (the account's owner). -/
  root : PrincipalId
  /-- The public statement of the presented grant. -/
  grant : AuthGrant
  /-- The discharge tokens presented for the grant's third-party caveats. Their issuers' tags are
  checked natively (Authmesh's verifier); the broker consumes each one-shot key once. -/
  discharges : List DischargeToken
  /-- `Capability.digest` of the capability called. -/
  capability : Bytes
  /-- The caller's slot fills, as the verifier sees them, in the order the caller gave them. -/
  args : List (Bytes × HoleView)
  /-- The grant's meter before the call: units of its slice already used. -/
  spent : UInt64
  /-- The era the call was decided at. -/
  era : BitVec 64

namespace CallAuth

def bytes (a : CallAuth) : Bytes :=
  le8 a.agent.toNat ++ le8 a.root.toNat ++ framed (grantBytes a.grant) ++
    le8 a.discharges.length ++ a.discharges.flatMap (fun d => framed (dischargeBytes d)) ++ framed a.capability ++
    le8 a.args.length ++ a.args.flatMap (fun (n, v) => framed n ++ viewBytes v) ++
    le8 a.spent.toNat ++ le8 a.era.toNat

/-- The 32-byte `auth` the witnessed call's context commits to. -/
def digest (a : CallAuth) : Bytes := keccak "toolcall/auth/v1" a.bytes

theorem digest_length (a : CallAuth) : a.digest.length = 32 := keccak_length _ _

theorem digest_byteRange (a : CallAuth) : ByteRange a.digest := keccak_byteRange _ _

end CallAuth

/-- Why a call was refused: the first clause of the admission that does not hold
(`PanZk.ToolCall.Statement.callClause`). -/
inductive Clause where
  /-- The presentation did not verify: a link's or the call's tag, or an attenuation
  (`dregg-authmesh`'s `AuthFailure`, checked natively). -/
  | presentation
  /-- The broker holds no capability with this digest. -/
  | capability
  /-- The grant had expired at the call's era. -/
  | expired
  /-- The grant's scope does not cover the capability: another host, or another call shape. -/
  | scope
  /-- The grant does not permit the capability's method. -/
  | operation
  /-- The price does not fit what is left of the grant's slice. -/
  | budget
  /-- The grant waits on a third party. -/
  | caveat
  /-- The caller filled a slot the capability does not have. -/
  | unknownSlot (name : Bytes)
  /-- The caller filled a slot twice. -/
  | duplicateSlot (name : Bytes)
  /-- The caller left a slot of the capability empty. -/
  | missingSlot (name : Bytes)
  deriving DecidableEq, Repr

/-- What became of a call. -/
inductive Outcome where
  /-- The call was made and witnessed: the instance its certificate is about, and the opening of
  its statement's context (the run, the call's position among the run's witnessed calls, the
  digest of the previous witnessed call's statement). -/
  | witnessed (inst : CallInstance) (run : Bytes) (index : Nat) (prev : Bytes)
  /-- The call was refused before any credential was released. -/
  | refused (clause : Clause)

/-- The record of one call in the agent's journal. -/
structure CallRecord where
  auth : CallAuth
  outcome : Outcome

/-- A clause's code. The first four are the codes of `spendClause64`. -/
def Clause.code : Clause → Nat
  | .expired => 1
  | .scope => 2
  | .operation => 3
  | .budget => 4
  | .caveat => 5
  | .unknownSlot _ => 6
  | .duplicateSlot _ => 7
  | .missingSlot _ => 8
  | .presentation => 9
  | .capability => 10

/-- A clause as bytes: its code, and the slot name of a slot clause. -/
def Clause.bytes : Clause → Bytes
  | .unknownSlot n => [6] ++ framed n
  | .duplicateSlot n => [7] ++ framed n
  | .missingSlot n => [8] ++ framed n
  | c => [c.code]

/-- An outcome as bytes: `0`, the witnessed call's name (`Run.callDigest` of its statement) and
its context's opening; or `1` and the clause. -/
def Outcome.bytes : Outcome → Bytes
  | .witnessed inst run index prev =>
    [0] ++ framed (Run.callDigest inst.statement) ++ framed run ++ le8 index ++ framed prev
  | .refused c => [1] ++ c.bytes

namespace CallRecord

/-- The record's 32-byte digest: what the agent's journal publishes for the call. -/
def digest (r : CallRecord) : Bytes :=
  keccak "toolcall/record/v1" (framed r.auth.bytes ++ r.outcome.bytes)

/-- The digest as the four little-endian 64-bit words an entry of the agent's cell publishes. -/
def words (r : CallRecord) : List (BitVec 64) :=
  (List.range 4).map fun k => BitVec.ofNat 64 (leNat (slice r.digest (8 * k) 8))

/-- The entry of a sealed run a witnessed record is: its instance and its authorization's
digest. -/
def witnessedCall (r : CallRecord) : Option Run.CallRecord :=
  match r.outcome with
  | .witnessed inst _ _ _ => some ⟨inst, r.auth.digest⟩
  | .refused _ => none

/-- A witnessed record sits where its context's opening says: the run's entry at `index` after
the statement whose digest is `prev`, with the record's authorization as its `auth`
(`Run.Linked`). A refused record is linked to nothing. -/
def Linked (r : CallRecord) : Prop :=
  match r.outcome with
  | .witnessed inst run index prev => Run.Linked run index prev ⟨inst, r.auth.digest⟩
  | .refused _ => True

end CallRecord

end PanZk.ToolCall
