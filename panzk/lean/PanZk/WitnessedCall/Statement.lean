import PanZk.WitnessedCall.JsonRead
import PqTlsn.Spec.Records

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
   of server-sent events, each a JSON document), in any form RFC 8259 allows the provider
   (`readJson`), and each `Reveal` holds of it: a value shown,
   or a value hidden and committed.

`Holds P inst w` is that relation: public instance `inst`, private witness `w`, primitives `P`.

## What authenticity rests on

Nothing in the relation makes a server say anything. It rests on the notary's signed statement,
checked natively and outside the proof: at least `threshold` of the pinned seat keys signed
`inst.statement` (ML-DSA-87 under the context `pqtlsn/statement/v2`), and the verifier
re-validates the certificate chain for `inst.serverName` under roots it chooses. Then, **if
fewer than `threshold` seats deviate and the WebPKI key for the name is the provider's**,
pqtlsn's receipt attests that a server holding that name's certificate key completed the
handshake, that the request records are the only ones that exist under the client key, and that
the response records were fixed before anyone on the prover's side held
`server_application_traffic_secret_0` (`pqtlsn_mpc::receipt`). The relation adds that those
records say what the certificate claims.

The statement (version 2) signs `cats_commit`, the commitment to the client application traffic
secret `CATS_0` the request records were sealed under, beside `sats_commit`; the notary computes
both inside its joint computation and releases the secrets to the prover only after the response
is committed. So the request records are the ones that exist under the committed client secret.

One part rests on something no statement signs:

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

## Formats and primitives

The statement's bytes and fields, the digests it carries and the commitment to a direction's
records are pqtlsn's own Lean definitions (`PqTlsn.Spec.Wire`, `PqTlsn.Spec.Records`, on
`List UInt8`, Keccak-256 as `PqTlsn.Spec.Keccak.keccak256Sponge`), which pqtlsn ties to its Rust
crate `pqtlsn-wire` by known answers; the relation reads them through `toU8`.

`Primitives` names the other standard functions the relation reads (HKDF-Expand-Label over
SHA-256, the ChaCha20-Poly1305 open, the value commitment). They are parameters of this
definition; `Primitives.lean` gives their standard definitions (`realPrimitives`). No theorem
below depends on them.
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

/-- Bytes as `UInt8`s (the form of pqtlsn's specifications). -/
def toU8 (b : Bytes) : List UInt8 := b.map UInt8.ofNat

/-- `UInt8`s as bytes. -/
def ofU8 (b : List UInt8) : Bytes := b.map (·.toNat)

/-! ## 1. Primitives -/

/-- The standard functions the relation reads. -/
structure Primitives where
  /-- RFC 8446 §7.1 `HKDF-Expand-Label(secret, label, context, length)` over SHA-256. -/
  hkdfExpandLabel : Bytes → Bytes → Bytes → Nat → Bytes
  /-- RFC 8439 §2.8 `AEAD_CHACHA20_POLY1305` decryption: key, nonce, additional data,
  ciphertext with its tag; `none` when the tag does not verify. -/
  chachaPolyOpen : Bytes → Bytes → Bytes → Bytes → Option Bytes
  /-- The commitment to a hidden value under a 32-byte salt
  (`TurboSHAKE256(salt ‖ value, 0x2A)[0..32]`, as `Dsig.CallTree.CallTree.zkSegmentCommit`). -/
  valueCommit : Bytes → Bytes → Bytes

/-! ## 2. The notary's signed statement and the records' commitment

Not defined here: `PqTlsn.Spec.Wire.parse` reads the 387 signed bytes of a `pqtlsn/statement`
version 2 into its fields (`Shared`, with `Core`'s `sid`, `suite`, `serverId`, `reqCommit`,
`satsCommit`, `catsCommit` and the `Release` it names), `PqTlsn.Spec.Wire.serverId`,
`satsCommitment` and `catsCommitment` are the digests those fields hold, and
`PqTlsn.Spec.Records.commitment domain sid records` is the commitment to a direction's records. -/

/-! ## 3. Opening a direction's records (`TLS_CHACHA20_POLY1305_SHA256`, RFC 8446 §5) -/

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
is passed over; a `close_notify` alert ends the stream with nothing after it. With `closed` the
stream must end so (the response: a whole response is the server's word only up to its
`close_notify`); without, it may also end where the records end (the request: the client's
records are those the statement commits to, and pqtlsn's client sends no `close_notify` after
its request). -/
def appStream (P : Primitives) (closed : Bool) : Bytes → Nat → List Bytes → Option Bytes
  | _, _, [] => if closed then none else some []
  | secret, seq, rec :: rest =>
    let (key, iv) := trafficKeyIv P secret
    if rec.take 3 = [23, 3, 3] ∧ 5 + 16 ≤ rec.length then
      match P.chachaPolyOpen key (recordNonce iv seq) (rec.take 5) (rec.drop 5) >>= innerSplit with
      | some (content, 23) => (appStream P closed secret (seq + 1) rest).map (content ++ ·)
      | some ([24, 0, 0, 1, x], 22) =>
        if x ≤ 1 then appStream P closed (nextSecret P secret) 0 rest else none
      | some (4 :: l2 :: l1 :: l0 :: body, 22) =>
        if 65536 * l2 + 256 * l1 + l0 = body.length then appStream P closed secret (seq + 1) rest
        else none
      | some ([1, 0], 21) => if rest = [] then some [] else none
      | _ => none
    else none

/-! ## 4. HTTP/1.1 -/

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

/-- RFC 9110 §5.6.2 `tchar`: a byte of a field name. -/
def isTchar (c : Nat) : Bool :=
  (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) || (94 ≤ c && c ≤ 122) || c == 33 ||
    (35 ≤ c && c ≤ 39) || c == 42 || c == 43 || c == 45 || c == 46 || c == 124 || c == 126

/-- Printable ASCII or space: a byte of a field value or of a reason phrase. -/
def isPrint (c : Nat) : Bool := 32 ≤ c && c ≤ 126

/-- RFC 9112 §4 status line `HTTP/1.1 SP 3DIGIT SP reason-phrase`: its status code. -/
def readStatus (l : Bytes) : Option Nat :=
  if l.take 9 = ascii "HTTP/1.1 " then
    match l.drop 9 with
    | a :: b :: c :: 32 :: reason =>
      if (48 ≤ a ∧ a ≤ 57) ∧ (48 ≤ b ∧ b ≤ 57) ∧ (48 ≤ c ∧ c ≤ 57) ∧ reason.all isPrint = true then
        some ((a - 48) * 100 + (b - 48) * 10 + (c - 48))
      else none
    | _ => none
  else none

/-- RFC 9112 §5 field line in the one form read here, `field-name ":" SP field-value`: the name
a token (so the first colon of the line ends it), the value printable ASCII and spaces. A line
with a bare CR or LF, whitespace before the colon, or a folded value is not a field line. -/
def readHeader (l : Bytes) : Option (Bytes × Bytes) := do
  let (n, v) ← splitOn (ascii ": ") l
  if n ≠ [] ∧ n.all isTchar = true ∧ v.all isPrint = true then some (n, v) else none

/-- The field lines up to the empty line that ends the head (RFC 9112 §2.1), and what follows
that line. -/
def readHeaders : Nat → Bytes → Option (List (Bytes × Bytes) × Bytes)
  | 0, _ => none
  | fuel + 1, b => do
    let (l, rest) ← splitOn [13, 10] b
    if l = [] then some ([], rest)
    else
      let h ← readHeader l
      let (hs, body) ← readHeaders fuel rest
      some (h :: hs, body)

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

/-- A whole HTTP/1.1 response and nothing after it, read line by line as RFC 9112 §2.2 says: the
status line, the field lines, the empty line, then the body framed by `Transfer-Encoding: chunked`
or by `Content-Length` (one of them; the first field of that name decides).

The reading is strict where RFC 9112 lets recipients differ: lines end in CRLF only, a field name
is a token followed by `": "`, values and the reason phrase are printable ASCII, the status code is
three digits, and the framing is exactly `chunked` or a canonical decimal length. A response this
function accepts is read the same way by every recipient that follows the RFC; one it refuses has
no witnessed call. -/
def readResponse (b : Bytes) : Option HttpResponse := do
  let (statusLine, rest) ← splitOn [13, 10] b
  let status ← readStatus statusLine
  let (headers, rest) ← readHeaders (rest.length + 1) rest
  let find (name : String) := (headers.find? fun h => lower h.1 = ascii name).map (·.2)
  let body ← match find "transfer-encoding", find "content-length" with
    | some te, none => if lower te = ascii "chunked" then dechunk (rest.length + 1) rest else none
    | none, some cl =>
      if decimal rest.length = cl then some rest else none
    | _, _ => none
  some { status, headers, body }

/-- The lines of a text every line of which is ended by LF. -/
def lfLines : Nat → Bytes → Option (List Bytes)
  | 0, _ => none
  | _ + 1, [] => some []
  | fuel + 1, b :: r => do
    let (l, rest) ← splitOn [10] (b :: r)
    (lfLines fuel rest).map (l :: ·)

/-- A line whose field name is `data` in the WHATWG event-stream format: `data` alone, or
`data:` and a value. -/
def isDataField (l : Bytes) : Bool := l == ascii "data" || l.take 5 == ascii "data:"

/-- The data of the events in a list of lines, in order. `pend` says the event being read has
its data line. An empty line ends an event; a `data` line must be `data: ` and a value, and be
the event's only one; other lines (`event:`, `id:`, `retry:`, comments) carry no data; the last
event with data must be ended by its empty line. -/
def sseGo : Bool → List Bytes → Option (List Bytes)
  | pend, [] => if pend then none else some []
  | pend, l :: ls =>
    if l = [] then sseGo false ls
    else if isDataField l then
      if l.take 6 = ascii "data: " ∧ pend = false then (sseGo true ls).map (l.drop 6 :: ·) else none
    else sseGo pend ls

/-- Server-sent events (the WHATWG `text/event-stream` format): the data of every event, in
order, for a stream in the form where that format has one reading and each event's data is one
line: LF line ends and no CR, no leading byte-order mark, one `data: ` line an event, every event
with data ended by an empty line. On such a stream the WHATWG interpretation dispatches exactly
these data strings; a stream outside the form is refused. -/
def sseData (b : Bytes) : Option (List Bytes) :=
  if 13 ∈ b ∨ b.take 3 = [239, 187, 191] then none
  else (lfLines (b.length + 1) b).bind (sseGo false)

/-! ## 5. Reading the response and revealing parts of it -/

/-- How the body is read. -/
inductive ResponseForm where
  /-- One JSON document. -/
  | json
  /-- A stream of server-sent events whose payloads are JSON documents; the view is the array
  of them, in order. -/
  | eventStream

/-- The document the reveals are about. Each JSON text is read by `readJson`: any RFC 8259 text
a provider sends (insignificant whitespace, every escape form), read as the document its
canonical form `parse`s to (`JsonRead.lean`; on canonical text the same as `parse`,
`readJson_ser`). -/
def responseView : ResponseForm → Bytes → Option JVal
  | .json, body => readJson body
  | .eventStream, body =>
    ((sseData body).bind fun ds => ds.mapM readJson).map fun vs => .arr (vs.foldr .cons .nil)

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

/-- The value `p` leads to in the first element of an array where it leads to one. -/
def JList.firstAt (p : List PathSeg) : JList → Option JVal
  | .nil => none
  | .cons v rest => match v.at? p with
    | some x => some x
    | none => rest.firstAt p

/-- The strings `p` leads to in the elements of an array, in order, concatenated; an element
where `p` leads to no string adds nothing. -/
def JList.textAt (p : List PathSeg) : JList → Bytes
  | .nil => []
  | .cons v rest => (match v.at? p with
    | some (.str s) => s
    | _ => []) ++ rest.textAt p

/-- What the certificate says about one part of the response. -/
inductive Reveal where
  /-- The value at `path` is `v`, shown. -/
  | shown (path : List PathSeg) (v : JVal)
  /-- The value at `path` is hidden; its serialization is committed to `c`. -/
  | committed (path : List PathSeg) (c : Bytes)
  /-- `arr` leads to an array (the event stream itself when `arr` is empty), and the first of
  its elements where `each` leads to a value has `v` there, shown: a field one event of a
  stream carries (`model`, `stop_reason`), without saying which event. -/
  | shownFirst (arr each : List PathSeg) (v : JVal)
  /-- `arr` leads to an array, and the strings `each` leads to in its elements, concatenated in
  order, are a text that is hidden and committed to `c` exactly as a request hole commits its
  value: the answer of a streamed call (the `text` of its deltas). A later call's template can
  carry `c` for the hole it fills with that text. -/
  | committedText (arr each : List PathSeg) (c : Bytes)

/-! ## 6. The relation -/

/-- What the verifier is told about hole `i` of the body template. -/
inductive HoleView where
  /-- The value, shown. -/
  | shown (v : Bytes)
  /-- Hidden: any UTF-8 text. -/
  | hidden
  /-- Hidden and bound: `valueCommit(salt, value) = c` under a 32-byte salt. A system prompt,
  or an earlier response carried forward. -/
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
  /-- The 387 bytes the notary signed (its signatures are checked outside the relation). -/
  statement : Bytes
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

/-- Every value of the witness's records and secrets is a byte, so `toU8` loses nothing. -/
def CallWitness.InRange (w : CallWitness) : Prop :=
  ByteRange w.spkiSha256 ∧ ByteRange w.cats ∧ ByteRange w.sats ∧
    (∀ r ∈ w.requestRecords, ByteRange r) ∧ (∀ r ∈ w.responseRecords, ByteRange r)

/-- The body's hole `i` agrees with what the verifier is told about it. A committed value is
committed under a 32-byte salt: with salts of one length, two openings of one commitment with
different values are two different committed messages (`Run.carried_text`). -/
def HoleAgrees (P : Primitives) (view : HoleView) (value salt : Bytes) : Prop :=
  Utf8 value ∧ ByteRange value ∧
  match view with
  | .shown v => value = v
  | .hidden => True
  | .committed c => salt.length = 32 ∧ P.valueCommit salt (esc value) = c

/-- A reveal holds of the response document. -/
def RevealHolds (P : Primitives) (doc : JVal) (salt : Bytes) : Reveal → Prop
  | .shown path v => doc.at? path = some v
  | .committed path c => ∃ v, doc.at? path = some v ∧ salt.length = 32 ∧ P.valueCommit salt (ser v) = c
  | .shownFirst arr each v => ∃ xs, doc.at? arr = some (.arr xs) ∧ xs.firstAt each = some v
  | .committedText arr each c => ∃ xs, doc.at? arr = some (.arr xs) ∧
      HoleAgrees P (.committed c) (xs.textAt each) salt

/-- **A committed answer fills a later hole.** The text a `committedText` reveal commits, with the
reveal's salt, is a value a request hole committed to the same `c` accepts (`HoleAgrees`): the
commitment of an answer in one call is the commitment of a hole in the next. -/
theorem committedText_fills_hole (P : Primitives) (doc : JVal) (salt : Bytes)
    (arr each : List PathSeg) (c : Bytes) (h : RevealHolds P doc salt (.committedText arr each c)) :
    ∃ text, HoleAgrees P (.committed c) text salt ∧
      ∃ xs, doc.at? arr = some (.arr xs) ∧ text = xs.textAt each := by
  obtain ⟨xs, hx, hh⟩ := h
  exact ⟨_, hh, xs, hx, rfl⟩

/-- **The witnessed-call relation.** -/
def Holds (P : Primitives) (inst : CallInstance) (w : CallWitness) : Prop :=
  ∃ (sh : PqTlsn.Spec.Wire.Shared) (respCommit : List UInt8),
    ByteRange inst.statement ∧ ByteRange inst.serverName ∧ w.InRange ∧
    PqTlsn.Spec.Wire.parse (toU8 inst.statement) = some (.shared sh) ∧
    -- the session: a relayed release (the statement signs the response commitment) over
    -- `TLS_CHACHA20_POLY1305_SHA256`, with the named server
    sh.release = .relayed respCommit ∧ sh.core.suite = 0x1303 ∧
    PqTlsn.Spec.Wire.serverId (toU8 inst.serverName) (toU8 w.spkiSha256) = some sh.core.serverId ∧
    -- the request: the records the statement commits to, opened under the client secret the
    -- statement commits to, are the template's head and the template's body with its holes filled
    PqTlsn.Spec.Records.commitment PqTlsn.Spec.Records.requestDomain sh.core.sid
      (w.requestRecords.map toU8) = some sh.core.reqCommit ∧
    sh.core.catsCommit = PqTlsn.Spec.Wire.catsCommitment (toU8 w.cats) ∧
    -- every hole of the body's skeleton (the values the body is rendered from) agrees with its view
    (∀ i, .hole i ∈ inst.template.body.skel →
      HoleAgrees P (inst.template.holes i) (w.holeValues i) (w.holeSalts i)) ∧
    (∀ i, HeaderSafe (w.credentials i)) ∧
    inst.template.body.NumsOk ∧ inst.template.body.KeysDistinct ∧
    (∃ closing, appStream P false w.cats 0 w.requestRecords = some closing ∧
      closing = requestBytes inst.template.method inst.template.target inst.serverName
        inst.template.headers w.credentials (render w.holeValues inst.template.body.skel)) ∧
    -- the response: the records the statement commits to, opened under the committed server
    -- secret, are one whole HTTP/1.1 response ended by `close_notify`; its body reads as the
    -- document every reveal is about
    PqTlsn.Spec.Records.commitment PqTlsn.Spec.Records.responseDomain sh.core.sid
      (w.responseRecords.map toU8) = some respCommit ∧
    sh.core.satsCommit = PqTlsn.Spec.Wire.satsCommitment (toU8 w.sats) ∧
    ∃ plain resp doc, appStream P true w.sats 0 w.responseRecords = some plain ∧
      readResponse plain = some resp ∧ resp.status = 200 ∧
      responseView inst.form resp.body = some doc ∧
      ∀ k (h : k < inst.reveals.length),
        RevealHolds P doc (w.revealSalts k) (inst.reveals.get ⟨k, h⟩)

/-- A witnessed call `inst` has a witness when some witness satisfies the relation. -/
def Witnessed (P : Primitives) (inst : CallInstance) : Prop := ∃ w, Holds P inst w

/-! ## 7. What the relation pins about the request -/

/-- **The body a witnessed call attests is the template's document, filled.** Whatever the hidden
values are, any witness's request body parses to the template with those strings in its holes:
no extra member, no changed key, no changed number or literal (`parse_render`). -/
theorem witnessed_body_reads_as_template (P : Primitives) (inst : CallInstance) (w : CallWitness)
    (h : Holds P inst w) :
    parse (render w.holeValues inst.template.body.skel) = some (inst.template.body.fill w.holeValues) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hnums, _⟩ := h
  exact parse_render _ _ hnums

/-- Shown holes hold the shown values, and committed holes hold values whose escaped form opens
the commitment: the verifier's view of the body pins every shown string exactly. -/
theorem witnessed_shown_hole (P : Primitives) (inst : CallInstance) (w : CallWitness)
    (h : Holds P inst w) (i : Nat) (hi : .hole i ∈ inst.template.body.skel) (v : Bytes)
    (hv : inst.template.holes i = .shown v) :
    w.holeValues i = v := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hholes, _⟩ := h
  have := hholes i hi
  rw [hv] at this
  exact this.2.2

/-- Every value the body is rendered from is valid UTF-8, so the body is (escaping keeps the UTF-8 automaton's
state, `utf8Run_esc`). -/
theorem witnessed_hole_utf8 (P : Primitives) (inst : CallInstance) (w : CallWitness)
    (h : Holds P inst w) (i : Nat) (hi : .hole i ∈ inst.template.body.skel) :
    Utf8 (esc (w.holeValues i)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hholes, _⟩ := h
  exact (utf8_esc_iff _).mpr (hholes i hi).1

/-- Executable printable-ASCII check establishes `HeaderSafe`. -/
theorem headerSafe_of_all_isPrint {v : Bytes} (h : v.all isPrint = true) : HeaderSafe v := by
  intro b hb
  have hp := List.all_eq_true.mp h b hb
  simp only [isPrint, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact hp

/-- Structural boolean equality on lists given an element equality test. -/
def listEqb {α : Type} (eqb : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => eqb a b && listEqb eqb as bs
  | _, _ => false

theorem listEqb_eq {α : Type} {eqb : α → α → Bool} (heq : ∀ {x y}, eqb x y = true → x = y) :
    ∀ {xs ys : List α}, listEqb eqb xs ys = true → xs = ys
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [listEqb, Bool.and_eq_true] at h
    rw [heq h.1, listEqb_eq heq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [listEqb] at h

/-- Structural boolean equality on `ResponseForm`. -/
def responseFormEqb : ResponseForm → ResponseForm → Bool
  | .json, .json => true
  | .eventStream, .eventStream => true
  | _, _ => false

theorem responseFormEqb_eq : ∀ {a b : ResponseForm}, responseFormEqb a b = true → a = b
  | .json, .json, _ => rfl
  | .eventStream, .eventStream, _ => rfl
  | .json, .eventStream, h | .eventStream, .json, h => by simp [responseFormEqb] at h

/-- Structural boolean equality on `PathSeg`. -/
def pathSegEqb : PathSeg → PathSeg → Bool
  | .key a, .key b => decide (a = b)
  | .idx a, .idx b => decide (a = b)
  | _, _ => false

theorem pathSegEqb_eq : ∀ {a b : PathSeg}, pathSegEqb a b = true → a = b
  | .key a, .key b, h => by simp only [pathSegEqb, decide_eq_true_eq] at h; rw [h]
  | .idx a, .idx b, h => by simp only [pathSegEqb, decide_eq_true_eq] at h; rw [h]
  | .key _, .idx _, h | .idx _, .key _, h => by simp [pathSegEqb] at h

/-- Structural boolean equality on `Reveal`. -/
def revealEqb : Reveal → Reveal → Bool
  | .shown p1 v1, .shown p2 v2 => listEqb pathSegEqb p1 p2 && jvalEqb v1 v2
  | .committed p1 c1, .committed p2 c2 => listEqb pathSegEqb p1 p2 && decide (c1 = c2)
  | .shownFirst a1 e1 v1, .shownFirst a2 e2 v2 =>
    listEqb pathSegEqb a1 a2 && listEqb pathSegEqb e1 e2 && jvalEqb v1 v2
  | .committedText a1 e1 c1, .committedText a2 e2 c2 =>
    listEqb pathSegEqb a1 a2 && listEqb pathSegEqb e1 e2 && decide (c1 = c2)
  | _, _ => false

theorem revealEqb_eq : ∀ {a b : Reveal}, revealEqb a b = true → a = b
  | .shown p1 v1, .shown p2 v2, h => by
    simp only [revealEqb, Bool.and_eq_true] at h
    rw [listEqb_eq pathSegEqb_eq h.1, jvalEqb_eq h.2]
  | .committed p1 c1, .committed p2 c2, h => by
    simp only [revealEqb, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [listEqb_eq pathSegEqb_eq h.1, h.2]
  | .shownFirst a1 e1 v1, .shownFirst a2 e2 v2, h => by
    simp only [revealEqb, Bool.and_eq_true] at h
    rw [listEqb_eq pathSegEqb_eq h.1.1, listEqb_eq pathSegEqb_eq h.1.2, jvalEqb_eq h.2]
  | .committedText a1 e1 c1, .committedText a2 e2 c2, h => by
    simp only [revealEqb, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [listEqb_eq pathSegEqb_eq h.1.1, listEqb_eq pathSegEqb_eq h.1.2, h.2]
  | .shown _ _, .committed _ _, h | .shown _ _, .shownFirst _ _ _, h | .shown _ _, .committedText _ _ _, h
  | .committed _ _, .shown _ _, h | .committed _ _, .shownFirst _ _ _, h | .committed _ _, .committedText _ _ _, h
  | .shownFirst _ _ _, .shown _ _, h | .shownFirst _ _ _, .committed _ _, h | .shownFirst _ _ _, .committedText _ _ _, h
  | .committedText _ _ _, .shown _ _, h | .committedText _ _ _, .committed _ _, h | .committedText _ _ _, .shownFirst _ _ _, h => by
    simp [revealEqb] at h

end PanZk.WitnessedCall
