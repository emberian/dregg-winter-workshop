import PanZk.WitnessedCall.Json

/-! # `PanZk.WitnessedCall.Statement` — what a witnessed call establishes

A *witnessed call* is one HTTPS exchange with a hosted model API, notarized by pqtlsn and
then proved about in zero knowledge, so that someone who sees neither the prompt nor the
credential can check three things:

1. **The request was assembled from a committed template, and nothing else.** The body is the
   canonical serialization (`Json.lean`) of a public JSON skeleton (model, parameters, the
   shape of the messages) whose holes are filled by strings: some shown to the verifier, some
   hidden, some hidden and bound to a commitment the verifier already holds (the system
   prompt). The head is the template's request line and headers, the credential header's value
   hidden and printable, `Content-Length` the body's length, and nothing follows the body.
   `parse_render` is why a filled value cannot add a field.
2. **It went to the named provider in an authentic session.** The request and response
   records are the ones the notary's signed statement commits to, for the named server.
3. **The response is the provider's, parsed, partly revealed.** The response records open
   under the server traffic secret the statement commits to, form one whole HTTP/1.1 response
   that ends with the server's `close_notify`, the body reads as a JSON document (or a stream
   of server-sent events, each a JSON document), and each `Reveal` holds of it: a value shown,
   or a value hidden and committed.

`Holds P inst w` is that relation: public instance `inst`, private witness `w`, primitives `P`.

## What authenticity rests on

Nothing in the relation makes a server say anything. It rests on the notary's signed statement,
checked natively and outside the proof: at least `threshold` of the pinned seat keys signed
`inst.statement` (ML-DSA-87 under the context `pqtlsn/statement/v1`), and the verifier
re-validates the certificate chain for `inst.serverName` under roots it chooses. Then, **if
fewer than `threshold` seats deviate and the WebPKI key for the name is the provider's**,
pqtlsn's receipt attests that a server holding that name's certificate key completed the
handshake, that the request records are the only ones that exist under the client key, and that
the response records were fixed before anyone on the prover's side held
`server_application_traffic_secret_0` (`pqtlsn_mpc::receipt`). The relation adds that those
records say what the certificate claims.

Two parts of this rest on things pqtlsn does not sign today, and the relation names them as
public inputs it needs the notary to sign:

* `inst.catsCommit`, a commitment to the client application traffic secret under which the
  request records were sealed (`CATS_0`, or `CATS_1` after a key-update split). pqtlsn commits
  to `SATS_0` in the statement and to `CATS_1` only inside each seat
  (`pqtlsn_mpc::keyupdate::client_update_commitment`, not in the 355 signed bytes). Until a
  statement signs it, part 1 rests on the prover: anyone holding the client key can seal
  other request records.
* What the server *received*: with the prover holding the connection, a prefix of the request
  records (no proper prefix of a request in pqtlsn's grammar is a complete HTTP request); with a
  seat holding it, exactly those records on that seat's word (the statement's binding byte).

What no certificate can say: that the provider ran the model it names (the response's `model`
field is the provider's word); that the prover made no other call (the statement's `context`,
fixed before key generation, chains calls into a transcript, and a seat that keeps a run's
head is what makes a chain unforkable); that the agent did nothing outside the notarized
exchanges.

## What a verifier learns

The instance: the server name, the signed statement (session id, context, time, group, suite,
and digests that are commitments), the call template's public skeleton (method, target, header
names and public values, the body's keys, literals, model and parameters), the values of the
shown holes, the commitments of the committed holes, and the revealed response parts with the
commitments of the hidden ones. Not the hidden hole values, the credential, the traffic
secrets, the records' plaintext. The length of each hidden value is not hidden by this relation
(a verifier holding the receipt's request template, which pqtlsn's statement digests, can read
it); a certificate that should hide lengths keeps the receipt private and the records a witness,
as here.

## Primitives

`Primitives` names the standard functions the relation reads (Keccak-256, HKDF-Expand-Label over
SHA-256, the ChaCha20-Poly1305 open, the value commitment). They are parameters of this
definition; the Lean specifications they are to be instantiated with are
`PanZk.Keccak.Keccak256Slab`, `Dsig.Emit.RealCrypto.sha256Compress` and the RFC 8439 functions
behind `PanZk.ZkTls.ChaChaPolyEmit`. No theorem below depends on them.
-/

namespace PanZk.WitnessedCall

set_option autoImplicit false

/-- ASCII bytes of a string literal. -/
def ascii (s : String) : Bytes := s.toUTF8.toList.map (·.toNat)

/-- `n` as `k` little-endian bytes. -/
def leBytes : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => n % 256 :: leBytes k (n / 256)

/-- `n` as `k` big-endian bytes. -/
def beBytes (k n : Nat) : Bytes := (leBytes k n).reverse

/-- Little-endian value of bytes. -/
def leNat (b : Bytes) : Nat := b.foldr (fun x acc => x + 256 * acc) 0

/-- Bytes `off .. off + len`. -/
def slice (b : Bytes) (off len : Nat) : Bytes := (b.drop off).take len

/-! ## 1. Primitives -/

/-- The standard functions the relation reads. -/
structure Primitives where
  /-- Keccak-256 (the original padding, as `pqtlsn_wire::Keccak`). -/
  keccak256 : Bytes → Bytes
  /-- RFC 8446 §7.1 `HKDF-Expand-Label(secret, label, context, length)` over SHA-256. -/
  hkdfExpandLabel : Bytes → Bytes → Bytes → Nat → Bytes
  /-- RFC 8439 §2.8 `AEAD_CHACHA20_POLY1305` decryption: key, nonce, additional data,
  ciphertext with its tag; `none` when the tag does not verify. -/
  chachaPolyOpen : Bytes → Bytes → Bytes → Bytes → Option Bytes
  /-- The commitment to a hidden value under a 32-byte salt
  (`TurboSHAKE256(salt ‖ value, 0x2A)[0..32]`, as `Dsig.CallTree.CallTree.zkSegmentCommit`). -/
  valueCommit : Bytes → Bytes → Bytes

/-! ## 2. The notary's signed statement (`pqtlsn/statement` v1) -/

/-- The fields of a 355-byte shared statement (kinds 1, 2, 4), `pqtlsn_wire::statement`. -/
structure PqStatement where
  kind : Nat
  sid : Bytes
  context : Bytes
  timeUnix : Nat
  group : Nat
  suite : Nat
  serverId : Bytes
  template : Bytes
  reqCommit : Bytes
  satsCommit : Bytes
  seatKeys : Bytes
  shareRoot : Bytes
  engine : Nat
  binding : Nat
  split : Nat
  seats : Nat
  threshold : Nat
  transcriptId : Bytes
  /-- `resp_commit` for kind 1, `pad_commit` for kind 2, `masked_commit` for kind 4. -/
  release : Bytes

/-- Read a statement: tag `pqtlsn/statement`, version 1, a shared kind, 355 bytes. -/
def PqStatement.parse (b : Bytes) : Option PqStatement :=
  let u16 (off : Nat) := leNat (slice b off 2)
  if b.length = 355 ∧ slice b 0 16 = ascii "pqtlsn/statement" ∧ slice b 16 1 = [1] ∧
      (slice b 17 1 = [1] ∨ slice b 17 1 = [2] ∨ slice b 17 1 = [4]) then
    some {
      kind := leNat (slice b 17 1), sid := slice b 18 32, context := slice b 50 32,
      timeUnix := leNat (slice b 82 8), group := u16 90, suite := u16 92,
      serverId := slice b 94 32, template := slice b 126 32, reqCommit := slice b 158 32,
      satsCommit := slice b 190 32, seatKeys := slice b 222 32, shareRoot := slice b 254 32,
      engine := leNat (slice b 286 1), binding := leNat (slice b 287 1),
      split := leNat (slice b 288 1), seats := leNat (slice b 289 1),
      threshold := leNat (slice b 290 1), transcriptId := slice b 291 32,
      release := slice b 323 32 }
  else none

/-- `Keccak-256("pqtlsn/server" ‖ len ‖ name ‖ SHA-256(SPKI))`. -/
def serverId (P : Primitives) (name spkiSha256 : Bytes) : Bytes :=
  P.keccak256 (ascii "pqtlsn/server" ++ [name.length] ++ name ++ spkiSha256)

/-- `Keccak-256("pqtlsn/sats" ‖ SATS_0)`. -/
def satsCommitment (P : Primitives) (sats : Bytes) : Bytes :=
  P.keccak256 (ascii "pqtlsn/sats" ++ sats)

/-- The commitment to a client traffic secret a statement would sign (the counterpart of
`satsCommitment`; not in pqtlsn's statement today). -/
def catsCommitment (P : Primitives) (cats : Bytes) : Bytes :=
  P.keccak256 (ascii "pqtlsn/cats" ++ cats)

/-! ## 3. The records' commitment (`pqtlsn_wire::records`, `pqtlsn_wire::merkle`) -/

/-- RFC 6962 `MTH` over 32-byte leaves with inner node `Keccak-256("pqtlsn/node" ‖ l ‖ r)`;
the empty tree's root is zero. -/
def mth (P : Primitives) : List Bytes → Bytes
  | [] => List.replicate 32 0
  | [x] => x
  | x :: y :: rest =>
    let k := 2 ^ Nat.log2 (rest.length + 1)
    have hk1 : 1 ≤ k := Nat.one_le_two_pow
    have hk2 : k ≤ rest.length + 1 := Nat.log2_self_le (by omega)
    P.keccak256 (ascii "pqtlsn/node" ++ mth P ((x :: y :: rest).take k) ++
      mth P ((x :: y :: rest).drop k))
termination_by xs => xs.length
decreasing_by
  all_goals (simp only [List.length_take, List.length_drop, List.length_cons]; omega)

/-- A protected record's header-and-tag leaf and 64-byte ciphertext chunk leaves, under its tree. -/
def recordRoot (P : Primitives) (i : Nat) (rec : Bytes) : Bytes :=
  let header := rec.take 5
  let ct := (rec.drop 5).take (rec.length - 5 - 16)
  let tag := rec.drop (rec.length - 16)
  let chunks := (List.range ((ct.length + 63) / 64)).map fun j => slice ct (64 * j) 64
  let leaves := P.keccak256 (ascii "pqtlsn/rhdr" ++ leBytes 4 i ++ header ++ tag) ::
    (List.range chunks.length).zipWith
      (fun j c => P.keccak256 (ascii "pqtlsn/chunk" ++ leBytes 4 i ++ leBytes 4 j ++ c)) chunks
  mth P leaves

/-- `Keccak-256(domain ‖ sid ‖ n (4, LE) ‖ MTH(record roots))`. -/
def recordsCommitment (P : Primitives) (domain sid : Bytes) (recs : List Bytes) : Bytes :=
  let roots := (List.range recs.length).zipWith (fun i r => recordRoot P i r) recs
  P.keccak256 (domain ++ sid ++ leBytes 4 recs.length ++ mth P roots)

/-! ## 4. Opening a direction's records (`TLS_CHACHA20_POLY1305_SHA256`, RFC 8446 §5) -/

/-- Key and IV of a traffic secret (RFC 8446 §7.3). -/
def trafficKeyIv (P : Primitives) (secret : Bytes) : Bytes × Bytes :=
  (P.hkdfExpandLabel secret (ascii "key") [] 32, P.hkdfExpandLabel secret (ascii "iv") [] 12)

/-- The next generation's traffic secret (RFC 8446 §7.2). -/
def nextSecret (P : Primitives) (secret : Bytes) : Bytes :=
  P.hkdfExpandLabel secret (ascii "traffic upd") [] 32

/-- RFC 8446 §5.3: the IV xor the sequence number, left-padded to 12 bytes. -/
def recordNonce (iv : Bytes) (seq : Nat) : Bytes :=
  (iv.zip (beBytes 12 seq)).map fun p => p.1 ^^^ p.2

/-- `TLSInnerPlaintext` without its zero padding: the content and its type. -/
def innerSplit (inner : Bytes) : Option (Bytes × Nat) :=
  match (inner.reverse.dropWhile (· == 0)) with
  | [] => none
  | t :: revContent => some (revContent.reverse, t)

/-- One direction's application data from its first application traffic secret: every record
opens under the current key at its sequence number; a record holding one `KeyUpdate` handshake
message (RFC 8446 §4.6.3, `request_update` 0 or 1) moves to the next secret and restarts the
count; a record holding one `NewSessionTicket` (§4.6.1, which servers send after the handshake)
is passed over; the stream must end with the peer's `close_notify` alert and nothing after it. -/
def appStream (P : Primitives) : Bytes → Nat → List Bytes → Option Bytes
  | _, _, [] => none
  | secret, seq, rec :: rest =>
    let (key, iv) := trafficKeyIv P secret
    if rec.take 3 = [23, 3, 3] ∧ 5 + 16 ≤ rec.length then
      match P.chachaPolyOpen key (recordNonce iv seq) (rec.take 5) (rec.drop 5) >>= innerSplit with
      | some (content, 23) => (appStream P secret (seq + 1) rest).map (content ++ ·)
      | some ([24, 0, 0, 1, x], 22) => if x ≤ 1 then appStream P (nextSecret P secret) 0 rest else none
      | some (4 :: l2 :: l1 :: l0 :: body, 22) =>
        if 65536 * l2 + 256 * l1 + l0 = body.length then appStream P secret (seq + 1) rest else none
      | some ([1, 0], 21) => if rest = [] then some [] else none
      | _ => none
    else none

/-! ## 5. HTTP/1.1 -/

/-- Decimal digits of `n`. -/
def decimal (n : Nat) : Bytes := (Nat.toDigits 10 n).map (·.toNat)

/-- A header's value in a call template: public, or a credential the prover keeps (hole `i`). -/
inductive HeaderValue where
  | shown (v : Bytes)
  | credential (i : Nat)

/-- A value that cannot end its header line: printable ASCII and space. -/
def HeaderSafe (v : Bytes) : Prop := ∀ b ∈ v, 32 ≤ b ∧ b ≤ 126

/-- A request in the form a call template fixes: request line, `Host`, the template's headers
in order, `Content-Length`, a blank line, the body, nothing after. -/
def requestBytes (method target host : Bytes) (headers : List (Bytes × HeaderValue))
    (cred : Nat → Bytes) (body : Bytes) : Bytes :=
  let crlf : Bytes := [13, 10]
  let line (name value : Bytes) : Bytes := name ++ ascii ": " ++ value ++ crlf
  method ++ [32] ++ target ++ ascii " HTTP/1.1" ++ crlf ++ line (ascii "Host") host ++
    (headers.flatMap fun (n, v) => match v with
      | .shown s => line n s
      | .credential i => line n (cred i)) ++
    line (ascii "Content-Length") (decimal body.length) ++ crlf ++ body

/-- A response as read: its status, headers (names as sent) and body. -/
structure HttpResponse where
  status : Nat
  headers : List (Bytes × Bytes)
  body : Bytes

/-- Split at the first occurrence of `sep`. -/
def splitOn (sep : Bytes) : Bytes → Option (Bytes × Bytes)
  | [] => if sep = [] then some ([], []) else none
  | b :: r =>
    if sep.isPrefixOf (b :: r) then some ([], (b :: r).drop sep.length)
    else (splitOn sep r).map fun p => (b :: p.1, p.2)

/-- ASCII lowercase. -/
def lower (b : Bytes) : Bytes := b.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c

/-- Lines separated by CRLF. -/
def crlfLines (b : Bytes) (fuel : Nat) : List Bytes :=
  match fuel with
  | 0 => [b]
  | f + 1 => match splitOn [13, 10] b with
    | some (l, rest) => l :: crlfLines rest f
    | none => [b]

/-- Hex value of a chunk size. -/
def hexNat (b : Bytes) : Option Nat :=
  if b = [] then none else
  b.foldlM (fun acc c =>
    if 48 ≤ c ∧ c ≤ 57 then some (acc * 16 + (c - 48))
    else if 97 ≤ c ∧ c ≤ 102 then some (acc * 16 + (c - 87))
    else if 65 ≤ c ∧ c ≤ 70 then some (acc * 16 + (c - 55))
    else none) 0

/-- RFC 9112 §7.1 chunked body without extensions or trailers: the data and nothing after. -/
def dechunk : Nat → Bytes → Option Bytes
  | 0, _ => none
  | fuel + 1, b => do
    let (sizeLine, rest) ← splitOn [13, 10] b
    let n ← hexNat sizeLine
    if n = 0 then (if rest = [13, 10] then some [] else none)
    else if rest.length < n + 2 ∨ slice rest n 2 ≠ [13, 10] then none
    else (dechunk fuel (rest.drop (n + 2))).map (rest.take n ++ ·)

/-- A whole HTTP/1.1 response and nothing after it: status line, header lines, a blank line,
the body framed by `Transfer-Encoding: chunked` or by `Content-Length`. -/
def readResponse (b : Bytes) : Option HttpResponse := do
  let (head, rest) ← splitOn [13, 10, 13, 10] b
  match crlfLines head head.length with
  | [] => none
  | statusLine :: headerLines =>
    if slice statusLine 0 9 ≠ ascii "HTTP/1.1 " ∨ slice statusLine 12 1 ≠ [32] then none else
    let status := (slice statusLine 9 3).foldl (fun acc c => acc * 10 + (c - 48)) 0
    let headers ← headerLines.mapM fun l => do
      let (n, v) ← splitOn (ascii ": ") l
      some (n, v)
    let find (name : String) := (headers.find? fun h => lower h.1 = ascii name).map (·.2)
    let body ← match find "transfer-encoding", find "content-length" with
      | some te, none => if lower te = ascii "chunked" then dechunk (rest.length + 1) rest else none
      | none, some cl =>
        if decimal rest.length = cl then some rest else none
      | _, _ => none
    some { status, headers, body }

/-- Server-sent events (the WHATWG `text/event-stream` format, LF line ends): the `data`
payload of every event, in order. -/
def sseData (b : Bytes) : List Bytes :=
  let lines := (b.splitOn 10)
  lines.filterMap fun l => if slice l 0 6 = ascii "data: " then some (l.drop 6) else none

/-! ## 6. Reading the response and revealing parts of it -/

/-- How the body is read. -/
inductive ResponseForm where
  /-- One JSON document. -/
  | json
  /-- A stream of server-sent events whose payloads are JSON documents; the view is the array
  of them, in order. -/
  | eventStream

/-- The document the reveals are about. -/
def responseView : ResponseForm → Bytes → Option JVal
  | .json, body => parse body
  | .eventStream, body =>
    ((sseData body).mapM parse).map fun vs => .arr (vs.foldr .cons .nil)

/-- One step of a path into a document. -/
inductive PathSeg where
  | key (k : Bytes)
  | idx (i : Nat)

/-- The member `k` of an object. -/
def JObj.get? (k : Bytes) : JObj → Option JVal
  | .nil => none
  | .cons k' v rest => if k = k' then some v else rest.get? k

/-- Element `i` of an array. -/
def JList.get? : JList → Nat → Option JVal
  | .nil, _ => none
  | .cons v _, 0 => some v
  | .cons _ rest, i + 1 => rest.get? i

/-- The value at a path. -/
def JVal.at? : JVal → List PathSeg → Option JVal
  | v, [] => some v
  | .obj ms, .key k :: p => (ms.get? k).bind (·.at? p)
  | .arr xs, .idx i :: p => (xs.get? i).bind (·.at? p)
  | _, _ => none

/-- What the certificate says about one part of the response. -/
inductive Reveal where
  /-- The value at `path` is `v`, shown. -/
  | shown (path : List PathSeg) (v : JVal)
  /-- The value at `path` is hidden; its serialization is committed to `c`. A later call's
  template can carry the same commitment for the hole it fills with this value. -/
  | committed (path : List PathSeg) (c : Bytes)

/-! ## 7. The relation -/

/-- What the verifier is told about hole `i` of the body template. -/
inductive HoleView where
  /-- The value, shown. -/
  | shown (v : Bytes)
  /-- Hidden: any UTF-8 text. -/
  | hidden
  /-- Hidden and bound: `valueCommit(salt, value) = c`. A system prompt, or an earlier
  response carried forward. -/
  | committed (c : Bytes)

/-- The call template: everything public about the request. -/
structure CallTemplate where
  method : Bytes
  target : Bytes
  /-- Header names and values after `Host`, in order (`Content-Length` is added). -/
  headers : List (Bytes × HeaderValue)
  /-- The body's JSON skeleton: model, parameters and the messages' shape are its literals. -/
  body : TVal
  /-- What the verifier is told about each hole of `body`. -/
  holes : Nat → HoleView

/-- The public instance of one witnessed call. -/
structure CallInstance where
  /-- The server name the statement and the certificate chain are for. -/
  serverName : Bytes
  /-- The 355 bytes the notary signed (its signatures are checked outside the relation). -/
  statement : Bytes
  /-- The commitment to the client traffic secret that the notary must sign (see the module
  documentation: not in pqtlsn's statement today). -/
  catsCommit : Bytes
  template : CallTemplate
  form : ResponseForm
  reveals : List Reveal

/-- What the prover holds. -/
structure CallWitness where
  /-- SHA-256 of the server certificate's public key, as the statement's `server_id` hashes it. -/
  spkiSha256 : Bytes
  requestRecords : List Bytes
  responseRecords : List Bytes
  /-- The client application traffic secret the request records were sealed under. -/
  cats : Bytes
  /-- `server_application_traffic_secret_0`, released by the notary after the response was
  committed. -/
  sats : Bytes
  holeValues : Nat → Bytes
  holeSalts : Nat → Bytes
  credentials : Nat → Bytes
  /-- Salt of the commitment of the `k`-th reveal, when it is `committed`. -/
  revealSalts : Nat → Bytes

/-- The body's hole `i` agrees with what the verifier is told about it. -/
def HoleAgrees (P : Primitives) (view : HoleView) (value salt : Bytes) : Prop :=
  Utf8 value ∧ ByteRange value ∧
  match view with
  | .shown v => value = v
  | .hidden => True
  | .committed c => P.valueCommit salt (esc value) = c

/-- A reveal holds of the response document. -/
def RevealHolds (P : Primitives) (doc : JVal) (salt : Bytes) : Reveal → Prop
  | .shown path v => doc.at? path = some v
  | .committed path c => ∃ v, doc.at? path = some v ∧ P.valueCommit salt (ser v) = c

/-- **The witnessed-call relation.** -/
def Holds (P : Primitives) (inst : CallInstance) (w : CallWitness) : Prop :=
  ∃ st : PqStatement, PqStatement.parse inst.statement = some st ∧
    -- the session: a relayed release (the statement signs the response commitment) over
    -- `TLS_CHACHA20_POLY1305_SHA256`, with the named server
    st.kind = 1 ∧ st.suite = 0x1303 ∧
    st.serverId = serverId P inst.serverName w.spkiSha256 ∧
    -- the request: the records the statement commits to, opened under the committed client
    -- secret, are the template's head and the template's body with its holes filled
    st.reqCommit = recordsCommitment P (ascii "pqtlsn/req/v1") st.sid w.requestRecords ∧
    inst.catsCommit = catsCommitment P w.cats ∧
    (∀ i, HoleAgrees P (inst.template.holes i) (w.holeValues i) (w.holeSalts i)) ∧
    (∀ i, HeaderSafe (w.credentials i)) ∧
    inst.template.body.NumsOk ∧ inst.template.body.KeysDistinct ∧
    (∃ closing, appStream P w.cats 0 w.requestRecords = some closing ∧
      closing = requestBytes inst.template.method inst.template.target inst.serverName
        inst.template.headers w.credentials (render w.holeValues inst.template.body.skel)) ∧
    -- the response: the records the statement commits to, opened under the committed server
    -- secret, are one whole HTTP/1.1 response ended by `close_notify`; its body reads as the
    -- document every reveal is about
    st.release = recordsCommitment P (ascii "pqtlsn/resp/v1") st.sid w.responseRecords ∧
    st.satsCommit = satsCommitment P w.sats ∧
    ∃ plain resp doc, appStream P w.sats 0 w.responseRecords = some plain ∧
      readResponse plain = some resp ∧ resp.status = 200 ∧
      responseView inst.form resp.body = some doc ∧
      ∀ k (h : k < inst.reveals.length),
        RevealHolds P doc (w.revealSalts k) (inst.reveals.get ⟨k, h⟩)

/-- A witnessed call `inst` has a witness when some witness satisfies the relation. -/
def Witnessed (P : Primitives) (inst : CallInstance) : Prop := ∃ w, Holds P inst w

/-! ## 8. What the relation pins about the request -/

/-- **The body a witnessed call attests is the template's document, filled.** Whatever the hidden
values are, any witness's request body parses to the template with those strings in its holes:
no extra member, no changed key, no changed number or literal (`parse_render`). -/
theorem witnessed_body_reads_as_template (P : Primitives) (inst : CallInstance) (w : CallWitness)
    (h : Holds P inst w) :
    parse (render w.holeValues inst.template.body.skel) = some (inst.template.body.fill w.holeValues) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hnums, _⟩ := h
  exact parse_render _ _ hnums

/-- Shown holes hold the shown values, and committed holes hold values whose escaped form opens
the commitment: the verifier's view of the body pins every shown string exactly. -/
theorem witnessed_shown_hole (P : Primitives) (inst : CallInstance) (w : CallWitness)
    (h : Holds P inst w) (i : Nat) (v : Bytes) (hv : inst.template.holes i = .shown v) :
    w.holeValues i = v := by
  obtain ⟨_, _, _, _, _, _, _, hholes, _⟩ := h
  have := hholes i
  rw [hv] at this
  exact this.2.2

/-- Every filled value is valid UTF-8, so the body is (escaping keeps the UTF-8 automaton's
state, `utf8Run_esc`). -/
theorem witnessed_hole_utf8 (P : Primitives) (inst : CallInstance) (w : CallWitness)
    (h : Holds P inst w) (i : Nat) : Utf8 (esc (w.holeValues i)) := by
  obtain ⟨_, _, _, _, _, _, _, hholes, _⟩ := h
  exact (utf8_esc_iff _).mpr (hholes i).1

end PanZk.WitnessedCall
