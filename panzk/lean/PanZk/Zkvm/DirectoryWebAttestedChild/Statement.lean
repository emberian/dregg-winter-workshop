-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttested
import PanZk.WitnessedCall.QuorumContracts
import PanZk.Zkvm.DirectoryEditChild.Preimage

/-!
# The public-request policy for a `WebAttested` directory child

`DirectoryWebAttested.lean` states the relation for a call whose request is opened from its records
(`ProfileCall`). The child book is built on the public-request regions (`publicHttpsSrcs`): the request's
records never enter the arena, and the request is bound through the statement's `template`. This file
states the relation for that book, in the same vocabulary.

* `PublicProfileCall R P host statement request path raw`: the statement names `host` (under some
  certificate key), its `template` is the digest of `request` as the one request of the session with no
  private range, its response records open under the committed server secret to a stream that `R.head`
  reads as a response whose body starts at some byte, and `R.value` finds the bytes `raw` as the value at
  `path` in that body.
* `Reading`: the two relations `head` and `value`. The two reader contracts must establish these relations on the
  decrypted bytes. `strictReading` is the reading of `Statement.readResponse` and
  `JsonRead.readJson`.
* `Signed87`: a quorum of the policy's seats signed the statement, each with an ML-DSA-87 key whose
  SHA3-256 is the seat's pin (`Quorum.mldsa87Decoded`, `Quorum.sha3_256`).
* `challengeRaw stmt`: the 66 bytes `"` ‖ 64 lowercase hexadecimal digits ‖ `"` of the first 32 bytes of
  `digest50_framed("solana-squared.web-challenge/v1", [stmt])`.
* `webNameKey origin handle tag`: `oblivious_naming::toprf::web_name_key`.
* `WebChildOk R pol origin handle stmt statement`: the target policy.
  A successful parser call alone does not establish `strictReading`.

-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebAttested

open PanZk.WitnessedCall
open PanZk.Zkvm.SolanaSquared.Book (Dg D50 Word)
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (keccakP12Perm ts12Perm50 ts12Perm32 framedBytes strBytes
  d50Bytes dgBytes leBytesN clampOpenDomain)

set_option autoImplicit false

/-! ## Reading the response -/

/-- How an opened response stream is read: `head plain k` says `plain` is a `200` whose body is
`plain.drop k`; `value body path raw` says `raw` is the value at `path` in the document `body`. -/
structure Reading where
  head : Bytes → Nat → Prop
  value : Bytes → List PathSeg → Bytes → Prop

/-- The reading of `Statement.readResponse` and `JsonRead.readJson`: one whole HTTP/1.1 response with
status 200, and a body that is one JSON document whose value at the path is the value `raw` reads as. -/
def strictReading : Reading where
  head plain k := ∃ resp, readResponse plain = some resp ∧ resp.status = 200 ∧ resp.body = plain.drop k
  value body path raw := ∃ doc v, responseView .json body = some doc ∧ doc.at? path = some v ∧
    readJson raw = some v

/-! ## The public request -/

/-- The statement's `template` for a session of one request without private ranges. -/
def requestTemplate (request : Bytes) : List UInt8 :=
  PqTlsn.Spec.Wire.templateDigest (PqTlsn.Spec.Wire.templateEncode (toU8 request) [])

/-- **One HTTPS call with a public request, as the statement commits to it.** The server is `serverName`
under some certificate key; the statement's `template` is `request`'s; the response records the statement
commits to open under the committed server secret, ending with `close_notify`, to a stream that `R` reads
as a `200` in whose body the value at `path` is `raw`. -/
def PublicProfileCall (R : Reading) (P : Primitives) (serverName : Bytes) (statement : List UInt8)
    (request : Bytes) (path : List PathSeg) (raw : Bytes) : Prop :=
  ∃ (sh : PqTlsn.Spec.Wire.Shared) (respCommit spki : List UInt8) (sats : Bytes)
      (responseRecords : List Bytes) (plain : Bytes) (k : Nat),
    spki.length = 32 ∧ sats.length = 32 ∧ ByteRange sats ∧ (∀ r ∈ responseRecords, ByteRange r) ∧
    PqTlsn.Spec.Wire.parse statement = some (.shared sh) ∧
    sh.release = .relayed respCommit ∧
    PqTlsn.Spec.Wire.serverId (toU8 serverName) spki = some sh.core.serverId ∧
    sh.core.template = requestTemplate request ∧
    PqTlsn.Spec.Records.commitment PqTlsn.Spec.Records.responseDomain sh.core.sid
      (responseRecords.map toU8) = some respCommit ∧
    sh.core.satsCommit = PqTlsn.Spec.Wire.satsCommitment (toU8 sats) ∧
    appStream P true sats 0 responseRecords = some plain ∧
    R.head plain k ∧ R.value (plain.drop k) path raw

/-! ## The quorum -/

/-- The 408 bytes a seat signs: FIPS 204's `M'` for the context `pqtlsn/statement/v2`. -/
def signedMessage (statement : List UInt8) : List UInt8 :=
  [0, 19] ++ PanZk.WitnessedCall.Quorum.asciiBytes "pqtlsn/statement/v2" ++ statement

/-- At least `pol.threshold` distinct seats of the policy signed `statement`: each with a 2,592-byte
ML-DSA-87 key whose SHA3-256 is the seat's pin and a decoded signature FIPS 204 verification accepts. -/
def Signed87 (pol : WebPolicy) (statement : List UInt8) : Prop :=
  ∃ signers : List Nat, signers.Nodup ∧ pol.threshold ≤ signers.length ∧
    ∀ i ∈ signers, ∃ (pin : Bytes) (pk : List UInt8) (σ : PanZk.WitnessedCall.Quorum.DecSig87),
      pol.pins[i]? = some pin ∧ pk.length = 2592 ∧
      PanZk.WitnessedCall.Quorum.sha3_256 pk = toU8 pin ∧
      PanZk.WitnessedCall.Quorum.mldsa87Decoded pk (signedMessage statement) σ

/-! ## The challenge and the name key -/

/-- A lowercase hexadecimal digit. -/
def hexDigit (x : Nat) : Nat := if x < 10 then 48 + x else 87 + x

/-- Two lowercase hexadecimal digits a byte. -/
def hexBytes (b : List UInt8) : Bytes := b.flatMap fun x => [hexDigit (x.toNat / 16), hexDigit (x.toNat % 16)]

/-- The first 32 bytes of `digest50_framed("solana-squared.web-challenge/v1", [stmt])`, as four words. -/
def challengeDigest (stmt : D50) : Dg :=
  let d := ts12Perm50 keccakP12Perm 0x1F (framedBytes (strBytes "solana-squared.web-challenge/v1") [d50Bytes stmt])
  ⟨d.a, d.b, d.c, d.d⟩

/-- `web_challenge` of the registration statement, between quotes: the JSON text of the string the
endpoint's field has to hold. -/
def challengeRaw (stmt : D50) : Bytes := 34 :: hexBytes (dgBytes (challengeDigest stmt)) ++ [34]

/-- `web_identity("WEB:" + origin, handle)`. -/
def webIdentity (origin handle : List UInt8) : Dg :=
  ts12Perm32 keccakP12Perm 0x1F (strBytes "DRGNAME/WEB/IDENTITY/v1" ++
    leBytesN 8 (BitVec.ofNat 64 (4 + origin.length)) ++ strBytes "WEB:" ++ origin ++ handle)

/-- `web_name_key(origin, handle, tag)`. -/
def webNameKey (origin handle : List UInt8) (tag : D50) : D50 :=
  clampOpenDomain (ts12Perm50 keccakP12Perm 0x1F (strBytes "DRGNAME/WEB/LOCATOR/v1" ++
    dgBytes (webIdentity origin handle) ++ d50Bytes tag))

#guard hexBytes [0x6c, 0xdd, 0x09] == ascii "6cdd09"
#guard (challengeRaw ⟨1#64, 2#64, 3#64, 4#64, 5#64, 6#64, 7#64⟩).length == 66
-- The challenge of fifty `0x4d` bytes, as `DirectoryWebAttested.webChallenge` and the Rust `web_challenge` give it.
#guard challengeRaw ⟨0x4d4d4d4d4d4d4d4d#64, 0x4d4d4d4d4d4d4d4d#64, 0x4d4d4d4d4d4d4d4d#64, 0x4d4d4d4d4d4d4d4d#64,
    0x4d4d4d4d4d4d4d4d#64, 0x4d4d4d4d4d4d4d4d#64, 0x4d4d#64⟩ ==
  34 :: webChallenge (List.replicate 50 0x4d) ++ [34]
#guard ofU8 (strBytes "DRGNAME/WEB/IDENTITY/v1") == ascii "DRGNAME/WEB/IDENTITY/v1"

/-! ## The relation -/

/-- **Public-request registration policy for `stmt`.** The policy
passes; `origin` is 1 to 253 bytes and `handle` a valid web handle; the 387 signed bytes `statement` parse
as a relayed statement under the policy; a quorum of the pinned seats signed them; and the call they commit
to is the profile request of `(origin, handle)`, answered by a document whose endpoint field has the text
`challengeRaw stmt`. -/
structure WebChildOk (R : Reading) (pol : WebPolicy) (origin handle : Bytes) (stmt : D50)
    (statement : List UInt8) : Prop where
  policyOk : pol.Ok
  originOk : 1 ≤ origin.length ∧ origin.length ≤ 253 ∧ ByteRange origin
  handleOk : validHandle handle = true
  fields : ∃ sh, PqTlsn.Spec.Wire.parse statement = some (.shared sh) ∧ StatementUnder pol sh
  quorum : Signed87 pol statement
  call : PublicProfileCall R realPrimitives (endpoint origin handle).host statement
    (profileGet (endpoint origin handle).host (endpoint origin handle).path)
    [.key (endpoint origin handle).field] (challengeRaw stmt)

end PanZk.Zkvm.SolanaSquared.DirectoryWebAttested
