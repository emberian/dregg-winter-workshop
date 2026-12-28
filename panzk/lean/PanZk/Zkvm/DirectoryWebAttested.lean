-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.WitnessedCall.Primitives
import Dsig.Tooth
import Dsig.Tactics.StdAxioms

/-!
# What a `WebAttested` registration takes from a profile call

A `WebAttested` name (`mode = 3`) is `(origin, handle)`. Its registration is authorized by one
HTTPS call to the endpoint that `(origin, handle)` determines, whose response shows the challenge
of the registration message. This file is the pure relation: no book, no region.

* `endpoint`, `profileGet`, `webChallenge`: the node's `WebProof::endpoint`, `profile_get` and
  `web_challenge` (`solana-squared-runtime/src/names/v2.rs`, `panzk-vm/src/zktls_oracle.rs`).
  `profileGet` has the header `Connection: close` that the node's `profile_get` has yet to gain.
* `WebPolicy`: what the directory pins of the quorum, with the window of statement times.
* `WebAttestedOk S P pol origin handle message statement`: the 387 signed bytes `statement` parse
  as a relayed statement under the policy, at least `pol.threshold` distinct seats signed them,
  and the records they commit to are the fixed GET of the endpoint and a `200` whose body is one
  JSON document with the challenge of `message` as the string at the endpoint's field.
* `request_handle_inj`: under one origin the request determines the handle.

`ProfileCall` is `PanZk.WitnessedCall.Holds` for a request given as bytes. `Holds` takes the
request from a `CallTemplate`, whose body is a JSON value and so never empty; the profile GET has
no body.

`SeatCrypto` parameterizes the relation by the signature and digest functions. This file
does not derive the relation from an execution. In particular the public-request receiver
checks the signed request template, while `ProfileCall` also opens the request records.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebAttested

open PanZk.WitnessedCall

set_option autoImplicit false

/-! ## The endpoint and its request -/

/-- Where a profile is read: the server, the request target, the JSON field. -/
structure Endpoint where
  host : Bytes
  path : Bytes
  field : Bytes

/-- `WebProof::endpoint`. -/
def endpoint (origin handle : Bytes) : Endpoint :=
  if origin = ascii "github.com" then
    { host := ascii "api.github.com", path := ascii "/users/" ++ handle, field := ascii "bio" }
  else if origin = ascii "bsky.network" then
    { host := ascii "public.api.bsky.app"
      path := ascii "/xrpc/app.bsky.actor.getProfile?actor=" ++ handle
      field := ascii "description" }
  else
    { host := origin
      path := ascii "/.well-known/dregg/" ++ handle ++ ascii ".json"
      field := ascii "challenge" }

/-- A byte of a web handle: `[a-z0-9._-]`. -/
def handleByte (c : Nat) : Bool :=
  (decide (97 ≤ c) && decide (c ≤ 122)) || (decide (48 ≤ c) && decide (c ≤ 57)) || c == 45 || c == 46 || c == 95

/-- `-`, `.` or `_`. -/
def handlePunct (c : Nat) : Bool := c == 45 || c == 46 || c == 95

/-- `oblivious_naming::living::validate_web_handle`: 1 to 127 bytes of `[a-z0-9._-]`, neither end
a punctuation mark. -/
def validHandle (h : Bytes) : Bool :=
  decide (1 ≤ h.length) && decide (h.length ≤ 127) && h.all handleByte &&
    !handlePunct (h.headD 45) && !handlePunct (h.getLastD 45)

/-- `profile_get`: the one request a profile is read with. It is the last request of its session, so it
carries `Connection: close`, which pqtlsn's seats require of the last request
(`pqtlsn-tls/src/request.rs`, `check_request`). -/
def profileGet (host path : Bytes) : Bytes :=
  ascii "GET " ++ path ++ ascii " HTTP/1.1\r\nHost: " ++ host ++
    ascii "\r\nUser-Agent: SolanaSquared\r\nConnection: close\r\nContent-Length: 0\r\n\r\n"

#guard profileGet (ascii "api.github.com") (ascii "/users/octocat") ==
  requestBytes (ascii "GET") (ascii "/users/octocat") (ascii "api.github.com")
    [(ascii "User-Agent", HeaderValue.shown (ascii "SolanaSquared")),
     (ascii "Connection", HeaderValue.shown (ascii "close"))] (fun _ => []) []
#guard (profileGet (ascii "api.github.com") (ascii "/users/octocat")).length == 118
#guard (endpoint (ascii "github.com") (ascii "octocat")).path == ascii "/users/octocat"
#guard (endpoint (ascii "bsky.network") (ascii "ada.example")).host == ascii "public.api.bsky.app"
#guard (endpoint (ascii "example.org") (ascii "ada")).path == ascii "/.well-known/dregg/ada.json"
#guard validHandle (ascii "octocat") && validHandle (ascii "a.b-c_9")
#guard !validHandle (ascii "octo cat") && !validHandle (ascii "-x") && !validHandle (ascii "x.") && !validHandle []

/-- The request determines its target. -/
theorem profileGet_path_inj {host path path' : Bytes}
    (h : profileGet host path = profileGet host path') : path = path' := by
  unfold profileGet at h
  simp only [List.append_assoc] at h
  exact List.append_cancel_right (List.append_cancel_left h)

/-- The server does not depend on the handle. -/
theorem endpoint_host (origin handle handle' : Bytes) :
    (endpoint origin handle).host = (endpoint origin handle').host := by
  unfold endpoint
  by_cases h1 : origin = ascii "github.com"
  · simp only [ite_eq_left h1] <;> rfl
  · simp only [ite_eq_right h1]
    by_cases h2 : origin = ascii "bsky.network"
    · simp only [ite_eq_left h2] <;> rfl
    · simp only [ite_eq_right h2] <;> rfl

/-- Under one origin the target determines the handle. -/
theorem endpoint_path_inj {origin handle handle' : Bytes}
    (h : (endpoint origin handle).path = (endpoint origin handle').path) : handle = handle' := by
  unfold endpoint at h
  by_cases h1 : origin = ascii "github.com"
  · simp only [ite_eq_left h1] at h
    have h' : ascii "/users/" ++ handle = ascii "/users/" ++ handle' := h
    exact List.append_cancel_left h'
  · simp only [ite_eq_right h1] at h
    by_cases h2 : origin = ascii "bsky.network"
    · simp only [ite_eq_left h2] at h
      have h' : ascii "/xrpc/app.bsky.actor.getProfile?actor=" ++ handle =
          ascii "/xrpc/app.bsky.actor.getProfile?actor=" ++ handle' := h
      exact List.append_cancel_left h'
    · simp only [ite_eq_right h2] at h
      have h' : ascii "/.well-known/dregg/" ++ handle ++ ascii ".json" =
          ascii "/.well-known/dregg/" ++ handle' ++ ascii ".json" := h
      exact List.append_cancel_left (List.append_cancel_right h')

/-- **Under one origin the request determines the handle**: a transcript of the profile request
of one handle is not a transcript of the profile request of another. -/
theorem request_handle_inj {origin handle handle' : Bytes}
    (h : profileGet (endpoint origin handle).host (endpoint origin handle).path =
      profileGet (endpoint origin handle').host (endpoint origin handle').path) : handle = handle' := by
  rw [endpoint_host origin handle' handle] at h
  exact endpoint_path_inj (profileGet_path_inj h)

/-! ## The challenge -/

/-- `dsig_field::keccak::digest50_framed`'s input: the label and each part behind its length as
eight little-endian bytes. -/
def framed (label : Bytes) (parts : List Bytes) : Bytes :=
  leBytes 8 label.length ++ label ++ parts.flatMap fun p => leBytes 8 p.length ++ p

/-- `digest50_framed`: fifty bytes of `TurboSHAKE256` under the domain byte `0x1F`. -/
def digest50Framed (label : Bytes) (parts : List Bytes) : Bytes :=
  ofU8 (Dsig.Emit.turboShake256List (toU8 (framed label parts)) 0x1F 50)

/-- `web_challenge`: the lowercase hexadecimal of the first 32 bytes of the message's digest. -/
def webChallenge (message : Bytes) : Bytes :=
  ascii (hexOf ((digest50Framed (ascii "solana-squared.web-challenge/v1") [message]).take 32))

#guard (framed (ascii "solana-squared.web-challenge/v1") [List.replicate 50 0x4d]).length == 97
-- The answer `web_attested_witness.rs` (`web_challenge_known_answer`) requires of the Rust function.
#guard webChallenge (List.replicate 50 0x4d) ==
  ascii "6cdde1759288cd9ebafc10912928c1a2dac7d995f33b74473191e40ff86b66ad"

/-! ## The policy the directory pins -/

/-- The seats' key digests (SHA3-256 of each ML-DSA-87 key, in seat order), the threshold, and
the window of statement times, in seconds since the epoch. -/
structure WebPolicy where
  pins : List Bytes
  threshold : Nat
  earliest : Nat
  latest : Nat

/-- No two of the keys are equal. -/
def distinct : List Bytes → Bool
  | [] => true
  | k :: ks => !ks.contains k && distinct ks

/-- `PublicProfilePolicy::check` with the statement's own bounds: at least two signers, a
majority of at most four seats, distinct 32-byte pins, a window. -/
def WebPolicy.check (p : WebPolicy) : Bool :=
  decide (2 ≤ p.threshold) && decide (p.threshold ≤ p.pins.length) &&
    decide (p.pins.length < 2 * p.threshold) && decide (p.pins.length ≤ 4) && distinct p.pins &&
    p.pins.all (fun k => k.length == 32 && k.all fun b => decide (b < 256)) &&
    decide (p.earliest ≤ p.latest)

def WebPolicy.Ok (p : WebPolicy) : Prop := p.check = true

#guard (WebPolicy.mk [List.replicate 32 1, List.replicate 32 2, List.replicate 32 3] 2 0 1).check
#guard !(WebPolicy.mk [List.replicate 32 1, List.replicate 32 2, List.replicate 32 1] 2 0 1).check
#guard !(WebPolicy.mk [List.replicate 32 1, List.replicate 32 2, List.replicate 32 3, List.replicate 32 4] 2 0 1).check

/-- Three seats of which two sign, any window: a policy that passes. -/
theorem webPolicy_two_of_three :
    (WebPolicy.mk [List.replicate 32 1, List.replicate 32 2, List.replicate 32 3] 2 0 1).Ok := by
  unfold WebPolicy.Ok
  decide

/-- A policy that passes has at least two signers among its seats. -/
theorem WebPolicy.Ok.quorum {p : WebPolicy} (h : p.Ok) : 2 ≤ p.threshold ∧ p.threshold ≤ p.pins.length := by
  unfold WebPolicy.Ok WebPolicy.check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1

/-- One signer is not a web policy. -/
#tooth tooth_one_signer_is_no_web_policy :
    ¬ (WebPolicy.mk [List.replicate 32 1, List.replicate 32 2, List.replicate 32 3] 1 0 1).Ok :=
  fun h => absurd (WebPolicy.Ok.quorum h).1 (by decide)

/-- The fields of a relayed statement that the policy fixes: the authenticated engine, the group
`X25519MLKEM768`, `TLS_CHACHA20_POLY1305_SHA256`, the seat count and threshold, the digest of the
seat list, and a time inside the window. -/
def StatementUnder (pol : WebPolicy) (sh : PqTlsn.Spec.Wire.Shared) : Prop :=
  (∃ respCommit, sh.release = .relayed respCommit) ∧ sh.engine = 1 ∧ sh.core.group = 0x11EC ∧
    sh.core.suite = 0x1303 ∧ sh.seats = pol.pins.length ∧ sh.threshold = pol.threshold ∧
    sh.core.seatKeys = PqTlsn.Spec.Wire.seatKeys (pol.pins.map toU8) ∧
    pol.earliest ≤ sh.core.timeUnix ∧ sh.core.timeUnix ≤ pol.latest

/-! ## The quorum -/

/-- ML-DSA-87 verification `Verify(pk, M, ctx, σ)` (FIPS 204, Algorithm 3) and SHA3-256, as
functions on bytes. -/
structure SeatCrypto where
  verify : (pk msg ctx sig : Bytes) → Prop
  keyDigest : Bytes → Bytes

/-- A seat's signature as the prover holds it. -/
structure Signer where
  seat : Nat
  key : Bytes
  signature : Bytes

/-- At least `pol.threshold` distinct seats of the policy signed `statement` under the context
`pqtlsn/statement/v2`, each with the key its pin is the digest of. -/
def QuorumSigned (S : SeatCrypto) (pol : WebPolicy) (statement : Bytes) : Prop :=
  ∃ signers : List Signer, pol.threshold ≤ signers.length ∧ (signers.map (·.seat)).Nodup ∧
    ∀ s ∈ signers, pol.pins[s.seat]? = some (S.keyDigest s.key) ∧
      S.verify s.key statement (ofU8 PqTlsn.Spec.Wire.mldsaContext) s.signature

/-! ## The call -/

/-- **One HTTPS call as the statement commits to it**: the server is `serverName` under some
certificate key; the request records the statement commits to open under the committed client
secret to exactly `request`; the response records open under the committed server secret to one
whole HTTP/1.1 response with status 200, ended by `close_notify`, whose body reads as one JSON
document with `v` at `path`. -/
def ProfileCall (P : Primitives) (serverName statement request : Bytes) (path : List PathSeg)
    (v : JVal) : Prop :=
  ∃ (sh : PqTlsn.Spec.Wire.Shared) (respCommit : List UInt8) (spki cats sats : Bytes)
      (requestRecords responseRecords : List Bytes),
    ByteRange serverName ∧ ByteRange spki ∧ ByteRange cats ∧ ByteRange sats ∧
    (∀ r ∈ requestRecords, ByteRange r) ∧ (∀ r ∈ responseRecords, ByteRange r) ∧
    PqTlsn.Spec.Wire.parse (toU8 statement) = some (.shared sh) ∧
    sh.release = .relayed respCommit ∧
    PqTlsn.Spec.Wire.serverId (toU8 serverName) (toU8 spki) = some sh.core.serverId ∧
    PqTlsn.Spec.Records.commitment PqTlsn.Spec.Records.requestDomain sh.core.sid
      (requestRecords.map toU8) = some sh.core.reqCommit ∧
    sh.core.catsCommit = PqTlsn.Spec.Wire.catsCommitment (toU8 cats) ∧
    appStream P false cats 0 requestRecords = some request ∧
    PqTlsn.Spec.Records.commitment PqTlsn.Spec.Records.responseDomain sh.core.sid
      (responseRecords.map toU8) = some respCommit ∧
    sh.core.satsCommit = PqTlsn.Spec.Wire.satsCommitment (toU8 sats) ∧
    ∃ plain resp doc, appStream P true sats 0 responseRecords = some plain ∧
      readResponse plain = some resp ∧ resp.status = 200 ∧
      responseView .json resp.body = some doc ∧ doc.at? path = some v

/-! ## The relation -/

/-- **What authorizes a `WebAttested` registration with message `message`.** The 387 signed bytes
`statement` are a relayed statement under the pinned policy, a quorum of the pinned seats signed
them, and the call they commit to is the profile request of `(origin, handle)` answered by a
document whose endpoint field is the string `webChallenge message`. -/
structure WebAttestedOk (S : SeatCrypto) (P : Primitives) (pol : WebPolicy)
    (origin handle message statement : Bytes) : Prop where
  policyOk : pol.Ok
  handleOk : validHandle handle = true
  inRange : ByteRange statement
  fields : ∃ sh, PqTlsn.Spec.Wire.parse (toU8 statement) = some (.shared sh) ∧ StatementUnder pol sh
  quorum : QuorumSigned S pol statement
  call : ProfileCall P (endpoint origin handle).host statement
    (profileGet (endpoint origin handle).host (endpoint origin handle).path)
    [.key (endpoint origin handle).field] (.str (webChallenge message))

#assert_std_axioms profileGet_path_inj endpoint_host endpoint_path_inj request_handle_inj
  webPolicy_two_of_three WebPolicy.Ok.quorum tooth_one_signer_is_no_web_policy

end PanZk.Zkvm.SolanaSquared.DirectoryWebAttested
