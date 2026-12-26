import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import Dsig.Prelude.CollisionIn
import PanZk.ZkTls.HkdfSha256Emit
import PanZk.ZkTls.ByteClassEmit

/-! # `PanZk.Bushel.ZkTlsProvenance` — what an accepted zkTLS oracle discharge proves

A zero-knowledge proof about a `ChaCha20-Poly1305` record says "some key opens this ciphertext
to this plaintext". TLS 1.3 record keys are symmetric and the client holds them, so that
sentence is true of any response the client cares to encrypt. Knowing a satisfying pair is not
evidence that a protocol execution occurred (the point of the proof-of-protocol-execution
functionality `F_zkpope`, ePrint 2026/2187). An oracle caveat therefore asks for two things at
once, and this file states what the host's check of them buys.

The original response-only model below remains the specification of
`panzk_zktls::verify_notarized_oracle_response`. The Bushel host now uses the bidirectional
`Exchange` model at the end of this file: one pinned proxy signs
`(sni, ts, reqSeq, H(requestRecord), respSeq, H(responseRecord))`; the request proof opens an
exact `GET` or `POST` request line with `Host = sni`, an exact `Content-Length`, and any pinned
request-body bytes; the response proof opens the framed `200 OK` response and its pinned bytes.
Redacted request-header positions are modelled explicitly: public template bytes must match,
while every hidden byte is printable ASCII, so a hidden credential cannot contain CR or LF and
cannot change the request's parse. The request commitment is computed from the opened request
line, not accepted as an unverified proxy-observed label.

The response-only `accepts` is a check over abstract primitives (`Prims`). Nothing is assumed of
them. What can go wrong is named instead, each as an event of the transcript at hand, so that
none of them holds merely because some signature, proof or key exists somewhere:

* `SigForgery`: the transcript's signature verifies under the pinned proxy's key on a message
  the proxy never signed;
* `KeyHashCollision`, `RecordCollision`: the transcript's key collides with the pinned proxy's key,
  or a server-sent record at that server and timestamp collides with the transcript's record;
* `ProofForgery`: the transcript's proof verifies, and the key and plaintext the argument's
  knowledge extractor finds in it (`Prims.extract`) do not open the record to what it states;
* `AeadForgery`: that extracted key opens the record the named server sent to a plaintext other
  than the one the server encrypted (the cipher does not commit to its key, so this is the event
  a holder searching for a second key is after).

`discharge_sound` is the conjunction asked of the host: acceptance implies that the pinned proxy
signed exactly this record's commitment with this server name and a timestamp in the window,
and that a key opens the record to a framed response carrying the attested slice, unless a
signature was forged, key hashes collide, or the proof system was broken.

`discharge_provenance` adds the proxy's honesty (it signs only for records it relayed from the
named server) and concludes about the server: the attested slice is in the plaintext *the
server sent*, unless one of the five events happened. That is execution, not satisfiability.

`tooth_without_the_notary_a_fabricated_record_is_accepted` is the reason for clause 1: the same
check without it accepts a record no server sent, in a world where none of the events occur.

Both models above keep `AeadForgery`: the key is the prover's to choose. `Threshold` at the end of
this file is the model of `panzk_zktls::session::verify_session_exchange`: each record proof
derives its key and nonce from a hidden handshake secret bound to the signed `SHTS`
(`ScheduleOpens`), and `t` distinct members of a pinned `(t, n)` deferred-decryption committee
sign the transcript (`threshold_discharge_provenance`). With fewer than `t` members corrupt, an
honest member signed, and the server alone held the key while the response was in flight; the
AEAD event left is ciphertext integrity, not key commitment. `Concrete` instantiates the schedule
with `HMAC-SHA256` over the emitted `sha256_compress.wprog` (`ScheduleRun.sound`, from
`sha256Compress_sound`), ties hidden header bytes to `printable_sat_iff`, and reduces
`ProofForgery` at a proof to the knowledge soundness of the record argument at that proof
(`CircuitExtraction`).

Bytes are modelled as natural numbers; `23` is the content type `0x17`. -/

namespace PanZk.Bushel.ZkTlsProvenance

set_option autoImplicit false

abbrev Bytes := List Nat

/-- A TLS record as it crosses the wire. -/
structure Record where
  nonce : Bytes
  aad : Bytes
  ct : Bytes
  tag : Bytes
deriving DecidableEq

/-- What the proxy signs: the server name of `ClientHello`, when it relayed the record, the
record's sequence number, the observed request commitment, and the record's digest. -/
structure SignedMsg (Digest : Type) where
  sni : Bytes
  ts : Nat
  seq : Nat
  request : Digest
  record : Digest

/-- The public statement of the proof. `sliceAt` is an offset into the plaintext. -/
structure Statement (Digest : Type) where
  record : Record
  header : Bytes
  sliceAt : Nat
  slice : Bytes
  keyHash : Digest
  msg : SignedMsg Digest

/-- The primitives the host's check runs on. -/
structure Prims where
  PK : Type
  Sig : Type
  Key : Type
  Proof : Type
  Digest : Type
  decDigest : DecidableEq Digest
  hashKey : PK → Digest
  hashRecord : Record → Digest
  sigVerify : PK → SignedMsg Digest → Sig → Bool
  /-- AEAD decryption of a record under a key: the plaintext if the tag verifies. -/
  aeadOpen : Key → Record → Option Bytes
  /-- The framing check of a header window for a record of the given plaintext length. -/
  framed : Bytes → Nat → Bool
  proofVerify : Statement Digest → Proof → Bool
  /-- What the argument's knowledge extractor finds in a proof of a statement: a key and the
  plaintext it opens the record to. -/
  extract : Statement Digest → Proof → Key × Bytes

attribute [instance] Prims.decDigest

/-- The terms of an oracle caveat. `sliceOffset` is an offset into the response body. -/
structure Caveat (P : Prims) where
  keyHash : P.Digest
  sni : Bytes
  minTs : Nat
  maxTs : Nat
  expectedRequest : Option P.Digest
  expectedSeq : Option Nat
  sliceOffset : Nat
  slice : Bytes

/-- What a discharge carries. -/
structure Transcript (P : Prims) where
  record : Record
  pk : P.PK
  sni : Bytes
  ts : Nat
  seq : Nat
  request : P.Digest
  sig : P.Sig
  header : Bytes
  proof : P.Proof

/-- The message the transcript's signature must be over. -/
def Transcript.msg {P : Prims} (t : Transcript P) : SignedMsg P.Digest :=
  { sni := t.sni, ts := t.ts, seq := t.seq, request := t.request, record := P.hashRecord t.record }

/-- Optional exact request and record-sequence terms of a caveat. `none` imposes no constraint. -/
def requestPinOk {P : Prims} (c : Caveat P) (t : Transcript P) : Bool :=
  match c.expectedRequest with
  | none => true
  | some expected => decide (t.request = expected)

def recordSeqPinOk {P : Prims} (c : Caveat P) (t : Transcript P) : Bool :=
  match c.expectedSeq with
  | none => true
  | some expected => decide (t.seq = expected)

/-- The statement the transcript's proof must verify for: the body starts where the header
window ends. -/
def statement {P : Prims} (c : Caveat P) (t : Transcript P) : Statement P.Digest :=
  { record := t.record, header := t.header, sliceAt := t.header.length + c.sliceOffset,
    slice := c.slice, keyHash := P.hashKey t.pk, msg := t.msg }

/-- The host's check of a discharge. -/
def accepts {P : Prims} (c : Caveat P) (t : Transcript P) : Bool :=
  decide (P.hashKey t.pk = c.keyHash) && decide (t.sni = c.sni) && decide (c.minTs ≤ t.ts)
    && decide (t.ts ≤ c.maxTs) && P.sigVerify t.pk t.msg t.sig
    && P.framed t.header t.record.ct.length && P.proofVerify (statement c t) t.proof
    && requestPinOk c t && recordSeqPinOk c t

/-- The plaintext `pt` is what the statement says: it begins with the header window, carries the
slice at its offset, and ends in the `ApplicationData` content type. -/
abbrev Carries {D : Type} (st : Statement D) (pt : Bytes) : Prop :=
  pt.take st.header.length = st.header ∧ (pt.drop st.sliceAt).take st.slice.length = st.slice ∧
    pt.getLast? = some 23

/-- The key and plaintext `w` open the statement's record, to a plaintext that is what the
statement says. -/
abbrev Opens (P : Prims) (st : Statement P.Digest) (w : P.Key × Bytes) : Prop :=
  P.aeadOpen w.1 st.record = some w.2 ∧ Carries st w.2

/-- The honest parties: the pinned proxy's key, the messages it signed, and the records servers
sent (`sent sni ts r pt`: the server named `sni` sent record `r`, the encryption of `pt`, and
the proxy relayed it at `ts`). -/
structure World (P : Prims) where
  proxyKey : P.PK
  signed : SignedMsg P.Digest → Prop
  sent : Bytes → Nat → Record → Bytes → Prop

/-- The transcript's signature verifies under the pinned proxy's key on a message the proxy never
signed. -/
abbrev SigForgery {P : Prims} (W : World P) (t : Transcript P) : Prop :=
  P.sigVerify W.proxyKey t.msg t.sig = true ∧ ¬W.signed t.msg

abbrev KeyHashCollision {P : Prims} (W : World P) (t : Transcript P) : Prop :=
  Dsig.CollisionIn P.hashKey [t.pk, W.proxyKey]

abbrev RecordCollision {P : Prims} (W : World P) (t : Transcript P) : Prop :=
  ∃ r pt, W.sent t.sni t.ts r pt ∧ Dsig.CollisionIn P.hashRecord [r, t.record]

/-- The proof `π` verifies for `st`, and what the extractor finds in it does not open the record
to what the statement says. -/
abbrev ProofForgery (P : Prims) (st : Statement P.Digest) (π : P.Proof) : Prop :=
  P.proofVerify st π = true ∧ ¬Opens P st (P.extract st π)

/-- The key and plaintext `w` open the transcript's record, which the named server sent at the
transcript's time as a different plaintext. -/
abbrev AeadForgery {P : Prims} (W : World P) (t : Transcript P) (w : P.Key × Bytes) : Prop :=
  ∃ pt, W.sent t.sni t.ts t.record pt ∧ P.aeadOpen w.1 t.record = some w.2 ∧ w.2 ≠ pt

theorem accepts_iff {P : Prims} (c : Caveat P) (t : Transcript P) :
    accepts c t = true ↔
      (P.hashKey t.pk = c.keyHash ∧ t.sni = c.sni ∧ c.minTs ≤ t.ts ∧ t.ts ≤ c.maxTs ∧
        P.sigVerify t.pk t.msg t.sig = true ∧ P.framed t.header t.record.ct.length = true ∧
        P.proofVerify (statement c t) t.proof = true ∧ requestPinOk c t = true ∧
        recordSeqPinOk c t = true) := by
  simp only [accepts, requestPinOk, recordSeqPinOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- An accepted discharge of a caveat that pins the proxy's key: the proxy signed this record's
commitment for the caveat's server name with a timestamp in the caveat's window, and the key
the extractor finds in the transcript's proof opens the record to a framed response carrying the
attested slice; or the transcript's signature was forged, its key hash collides, or its proof
verifies without opening. -/
theorem discharge_sound {P : Prims} (W : World P) (c : Caveat P) (t : Transcript P)
    (hpin : c.keyHash = P.hashKey W.proxyKey) (hacc : accepts c t = true) :
    SigForgery W t ∨ KeyHashCollision W t ∨ ProofForgery P (statement c t) t.proof ∨
      (W.signed t.msg ∧ t.sni = c.sni ∧ c.minTs ≤ t.ts ∧ t.ts ≤ c.maxTs ∧
        P.framed t.header t.record.ct.length = true ∧
        Opens P (statement c t) (P.extract (statement c t) t.proof) ∧
        requestPinOk c t = true ∧ recordSeqPinOk c t = true) := by
  obtain ⟨hkey, hsni, hmin, hmax, hsig, hframed, hproof, hrequest, hseq⟩ := (accepts_iff c t).mp hacc
  rcases Classical.em (t.pk = W.proxyKey) with hpk | hpk
  · rcases Classical.em (W.signed t.msg) with hsigned | hsigned
    · rcases Classical.em (Opens P (statement c t) (P.extract (statement c t) t.proof)) with hopens | hopens
      · exact Or.inr (Or.inr (Or.inr ⟨hsigned, hsni, hmin, hmax, hframed, hopens, hrequest, hseq⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hproof, hopens⟩))
    · refine Or.inl ⟨?_, hsigned⟩
      rw [← hpk]
      exact hsig
  · exact Or.inr (Or.inl ⟨t.pk, List.mem_cons_self, W.proxyKey,
      List.mem_cons_of_mem _ List.mem_cons_self, hpk, hkey.trans hpin⟩)

/-- Provenance. If the proxy signs only for records it relayed from the server it names, an
accepted discharge means the named server sent this record inside the caveat's window, and the
plaintext the server encrypted is a framed response carrying the attested slice at the attested
body offset; or one of the five events happened. -/
theorem discharge_provenance {P : Prims} (W : World P) (c : Caveat P) (t : Transcript P)
    (hpin : c.keyHash = P.hashKey W.proxyKey)
    (hproxy : ∀ m, W.signed m → ∃ r pt, P.hashRecord r = m.record ∧ W.sent m.sni m.ts r pt)
    (hacc : accepts c t = true) :
    SigForgery W t ∨ KeyHashCollision W t ∨ RecordCollision W t ∨
      ProofForgery P (statement c t) t.proof ∨ AeadForgery W t (P.extract (statement c t) t.proof) ∨
      ∃ pt, W.sent c.sni t.ts t.record pt ∧ c.minTs ≤ t.ts ∧ t.ts ≤ c.maxTs ∧
        P.framed t.header t.record.ct.length = true ∧ Carries (statement c t) pt ∧
        requestPinOk c t = true ∧ recordSeqPinOk c t = true := by
  rcases discharge_sound W c t hpin hacc with h | h | h | ⟨hsigned, hsni, hmin, hmax, hframed, ⟨hopen, hcarries⟩, hrequest, hseq⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · obtain ⟨r, pt, hr, hsent⟩ := hproxy t.msg hsigned
    rcases Classical.em (r = t.record) with hrec | hrec
    · subst hrec
      rcases Classical.em ((P.extract (statement c t) t.proof).2 = pt) with hpt | hpt
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pt, ?_, hmin, hmax, hframed, hpt ▸ hcarries, hrequest, hseq⟩))))
        rw [← hsni]
        exact hsent
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pt, hsent, hopen, hpt⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨r, pt, hsent, r, List.mem_cons_self, t.record,
        List.mem_cons_of_mem _ List.mem_cons_self, hrec, hr⟩))

/-! ## Each clause of the check refuses on its own -/

theorem tooth_unsigned_refused {P : Prims} (c : Caveat P) (t : Transcript P)
    (h : P.sigVerify t.pk t.msg t.sig = false) : accepts c t = false :=
  Bool.eq_false_iff.mpr fun hacc => by
    have h' := ((accepts_iff c t).mp hacc).2.2.2.2.1
    rw [h] at h'
    exact Bool.false_ne_true h'

theorem tooth_unpinned_key_refused {P : Prims} (c : Caveat P) (t : Transcript P)
    (h : P.hashKey t.pk ≠ c.keyHash) : accepts c t = false :=
  Bool.eq_false_iff.mpr fun hacc => h ((accepts_iff c t).mp hacc).1

theorem tooth_other_server_refused {P : Prims} (c : Caveat P) (t : Transcript P)
    (h : t.sni ≠ c.sni) : accepts c t = false :=
  Bool.eq_false_iff.mpr fun hacc => h ((accepts_iff c t).mp hacc).2.1

theorem tooth_stale_refused {P : Prims} (c : Caveat P) (t : Transcript P)
    (h : c.maxTs < t.ts) : accepts c t = false :=
  Bool.eq_false_iff.mpr fun hacc => Nat.not_le.mpr h ((accepts_iff c t).mp hacc).2.2.2.1

theorem tooth_early_refused {P : Prims} (c : Caveat P) (t : Transcript P)
    (h : t.ts < c.minTs) : accepts c t = false :=
  Bool.eq_false_iff.mpr fun hacc => Nat.not_le.mpr h ((accepts_iff c t).mp hacc).2.2.1

theorem tooth_unframed_refused {P : Prims} (c : Caveat P) (t : Transcript P)
    (h : P.framed t.header t.record.ct.length = false) : accepts c t = false :=
  Bool.eq_false_iff.mpr fun hacc => by
    have h' := ((accepts_iff c t).mp hacc).2.2.2.2.2.1
    rw [h] at h'
    exact Bool.false_ne_true h'

theorem tooth_request_pin_refused {P : Prims} (c : Caveat P) (t : Transcript P)
    (h : requestPinOk c t = false) : accepts c t = false :=
  Bool.eq_false_iff.mpr fun hacc => by
    have h' := ((accepts_iff c t).mp hacc).2.2.2.2.2.2.2.1
    rw [h] at h'
    exact Bool.false_ne_true h'

theorem tooth_record_sequence_pin_refused {P : Prims} (c : Caveat P) (t : Transcript P)
    (h : recordSeqPinOk c t = false) : accepts c t = false :=
  Bool.eq_false_iff.mpr fun hacc => by
    have h' := ((accepts_iff c t).mp hacc).2.2.2.2.2.2.2.2
    rw [h] at h'
    exact Bool.false_ne_true h'

/-! ## Without the notary, a fabricated record is accepted

The check with clause 1 removed, run on primitives with no weakness to blame: signatures never
verify, digests are injective, a proof verifies only for a plaintext that is what the statement
says, and decryption opens any record to the key itself (a cipher that commits to nothing,
which is what a client-held symmetric key amounts to). No server sent anything and the proxy
signed nothing. The check accepts. -/

/-- `accepts` without the proxy's key pin and signature. -/
def acceptsWithoutNotary {P : Prims} (c : Caveat P) (t : Transcript P) : Bool :=
  decide (t.sni = c.sni) && decide (c.minTs ≤ t.ts) && decide (t.ts ≤ c.maxTs)
    && P.framed t.header t.record.ct.length && P.proofVerify (statement c t) t.proof
    && requestPinOk c t && recordSeqPinOk c t

def emptyRecord : Record := { nonce := [], aad := [], ct := [], tag := [] }

def fabricationPrims : Prims where
  PK := Unit
  Sig := Unit
  Key := Bytes
  Proof := Bytes
  Digest := Record
  decDigest := inferInstance
  hashKey _ := emptyRecord
  hashRecord r := r
  sigVerify _ _ _ := false
  aeadOpen k _ := some k
  framed _ _ := true
  proofVerify st π := decide (Carries st π)
  extract _ π := (π, π)

def fabricationWorld : World fabricationPrims where
  proxyKey := ()
  signed _ := False
  sent _ _ _ _ := False

/-- A one-byte header window `[72]`, then the body byte the caveat asks for, then `0x17`. -/
def fabricatedPlaintext : Bytes := [72, 57, 23]

def fabricatedCaveat : Caveat fabricationPrims where
  keyHash := emptyRecord
  sni := []
  minTs := 0
  maxTs := 0
  expectedRequest := none
  expectedSeq := none
  sliceOffset := 0
  slice := [57]

def fabricatedTranscript : Transcript fabricationPrims where
  record := emptyRecord
  pk := ()
  sni := []
  ts := 0
  seq := 0
  request := emptyRecord
  sig := ()
  header := [72]
  proof := fabricatedPlaintext

theorem tooth_without_the_notary_a_fabricated_record_is_accepted :
    acceptsWithoutNotary fabricatedCaveat fabricatedTranscript = true ∧
      ¬SigForgery fabricationWorld fabricatedTranscript ∧
      ¬KeyHashCollision fabricationWorld fabricatedTranscript ∧
      ¬RecordCollision fabricationWorld fabricatedTranscript ∧
      (∀ st π, ¬ProofForgery fabricationPrims st π) ∧
      (∀ w, ¬AeadForgery fabricationWorld fabricatedTranscript w) ∧
      ¬∃ pt, fabricationWorld.sent fabricatedCaveat.sni fabricatedTranscript.ts
        fabricatedTranscript.record pt := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h, _⟩
    exact Bool.false_ne_true h
  · rintro ⟨a, _, b, _, hne, _⟩
    exact hne rfl
  · rintro ⟨_, _, h, _⟩
    exact h
  · rintro st π ⟨hv, hno⟩
    exact hno ⟨rfl, of_decide_eq_true hv⟩
  · rintro w ⟨_, h, _⟩
    exact h
  · rintro ⟨_, h⟩
    exact h

/-- With the notary, the same transcript is refused: nothing verifies under a key that never
signed. -/
theorem tooth_with_the_notary_the_fabricated_record_is_refused :
    accepts fabricatedCaveat fabricatedTranscript = false :=
  tooth_unsigned_refused _ _ rfl

end PanZk.Bushel.ZkTlsProvenance

/-! ## Bidirectional request/response exchange used by Bushel -/

namespace PanZk.Bushel.ZkTlsProvenance.Exchange

set_option autoImplicit false

/-- The one proxy's signature binds both raw records of a single TLS connection. -/
structure SignedMsg (Digest : Type) where
  sni : Bytes
  ts : Nat
  requestSeq : Nat
  requestRecord : Digest
  responseSeq : Nat
  responseRecord : Digest

/-- A request or response opening statement. Redactions are `(offset, length)` header spans. -/
structure Statement (Digest : Type) where
  record : Record
  header : Bytes
  redactions : List (Nat × Nat)
  sliceAt : Nat
  slice : Bytes
  keyHash : Digest
  msg : SignedMsg Digest

structure Prims where
  PK : Type
  Sig : Type
  Key : Type
  Proof : Type
  Digest : Type
  decDigest : DecidableEq Digest
  hashKey : PK → Digest
  hashRecord : Record → Digest
  requestDigest : Bytes → Digest
  sigVerify : PK → SignedMsg Digest → Sig → Bool
  aeadOpen : Key → Record → Option Bytes
  /-- Strict GET/POST framing, exact body length, and ASCII-case-insensitive Host = SNI. -/
  requestFramed : Bytes → Nat → Bytes → Bytes → Bool
  responseFramed : Bytes → Nat → Bool
  proofVerify : Statement Digest → Proof → Bool
  /-- What the argument's knowledge extractor finds in a proof of a statement: a key and the
  plaintext it opens the record to. -/
  extract : Statement Digest → Proof → Key × Bytes

attribute [instance] Prims.decDigest

structure Caveat (P : Prims) where
  keyHash : P.Digest
  sni : Bytes
  minTs : Nat
  maxTs : Nat
  expectedRequest : Option P.Digest
  expectedResponseSeq : Option Nat
  requestBody : Option (Nat × Bytes)
  responseOffset : Nat
  responseSlice : Bytes

structure Transcript (P : Prims) where
  requestRecord : Record
  responseRecord : Record
  pk : P.PK
  sni : Bytes
  ts : Nat
  requestSeq : Nat
  responseSeq : Nat
  methodTarget : Bytes
  requestHeader : Bytes
  requestRedactions : List (Nat × Nat)
  responseHeader : Bytes
  requestProof : P.Proof
  responseProof : P.Proof
  sig : P.Sig

def Transcript.msg {P : Prims} (t : Transcript P) : SignedMsg P.Digest :=
  { sni := t.sni, ts := t.ts, requestSeq := t.requestSeq,
    requestRecord := P.hashRecord t.requestRecord, responseSeq := t.responseSeq,
    responseRecord := P.hashRecord t.responseRecord }

def requestPinOk {P : Prims} (c : Caveat P) (t : Transcript P) : Bool :=
  match c.expectedRequest with
  | none => true
  | some expected => decide (P.requestDigest t.methodTarget = expected)

def responseSeqPinOk {P : Prims} (c : Caveat P) (t : Transcript P) : Bool :=
  match c.expectedResponseSeq with
  | none => true
  | some expected => decide (t.responseSeq = expected)

def requestStatement {P : Prims} (c : Caveat P) (t : Transcript P) : Statement P.Digest :=
  { record := t.requestRecord, header := t.requestHeader, redactions := t.requestRedactions,
    sliceAt := t.requestHeader.length + (c.requestBody.map Prod.fst).getD 0,
    slice := (c.requestBody.map Prod.snd).getD [], keyHash := P.hashKey t.pk, msg := t.msg }

def responseStatement {P : Prims} (c : Caveat P) (t : Transcript P) : Statement P.Digest :=
  { record := t.responseRecord, header := t.responseHeader, redactions := [],
    sliceAt := t.responseHeader.length + c.responseOffset,
    slice := c.responseSlice, keyHash := P.hashKey t.pk, msg := t.msg }

def accepts {P : Prims} (c : Caveat P) (t : Transcript P) : Bool :=
  decide (P.hashKey t.pk = c.keyHash) && decide (t.sni = c.sni) && decide (c.minTs ≤ t.ts)
    && decide (t.ts ≤ c.maxTs) && P.sigVerify t.pk t.msg t.sig
    && P.requestFramed t.requestHeader t.requestRecord.ct.length t.sni t.methodTarget
    && P.responseFramed t.responseHeader t.responseRecord.ct.length
    && P.proofVerify (requestStatement c t) t.requestProof
    && P.proofVerify (responseStatement c t) t.responseProof
    && requestPinOk c t && responseSeqPinOk c t

def hiddenAt (redactions : List (Nat × Nat)) (i : Nat) : Bool :=
  redactions.any fun (offset, len) => decide (offset ≤ i ∧ i < offset + len)

/-- The public template matches exactly outside redactions; every hidden position carries one
printable ASCII byte. Thus no hidden CR (`13`), LF (`10`), or second header boundary exists. -/
def HeaderCarries (header : Bytes) (redactions : List (Nat × Nat)) (pt : Bytes) : Prop :=
  ∀ i, i < header.length →
    if hiddenAt redactions i = true then
      ∃ b, (pt.drop i).head? = some b ∧ 32 ≤ b ∧ b ≤ 126
    else
      (pt.drop i).head? = (header.drop i).head?

abbrev Carries {D : Type} (st : Statement D) (pt : Bytes) : Prop :=
  HeaderCarries st.header st.redactions pt ∧
    (pt.drop st.sliceAt).take st.slice.length = st.slice ∧ pt.getLast? = some 23

abbrev Opens (P : Prims) (st : Statement P.Digest) (w : P.Key × Bytes) : Prop :=
  P.aeadOpen w.1 st.record = some w.2 ∧ Carries st w.2

structure World (P : Prims) where
  proxyKey : P.PK
  signed : SignedMsg P.Digest → Prop

/-- The transcript's signature verifies under the pinned proxy's key on a message the proxy never
signed. -/
abbrev SigForgery {P : Prims} (W : World P) (t : Transcript P) : Prop :=
  P.sigVerify W.proxyKey t.msg t.sig = true ∧ ¬W.signed t.msg

abbrev KeyHashCollision {P : Prims} (W : World P) (t : Transcript P) : Prop :=
  Dsig.CollisionIn P.hashKey [t.pk, W.proxyKey]

/-- The proof `π` verifies for `st`, and what the extractor finds in it does not open the record
to what the statement says. -/
abbrev ProofForgery (P : Prims) (st : Statement P.Digest) (π : P.Proof) : Prop :=
  P.proofVerify st π = true ∧ ¬Opens P st (P.extract st π)

theorem accepts_iff {P : Prims} (c : Caveat P) (t : Transcript P) :
    accepts c t = true ↔
      (P.hashKey t.pk = c.keyHash ∧ t.sni = c.sni ∧ c.minTs ≤ t.ts ∧ t.ts ≤ c.maxTs ∧
        P.sigVerify t.pk t.msg t.sig = true ∧
        P.requestFramed t.requestHeader t.requestRecord.ct.length t.sni t.methodTarget = true ∧
        P.responseFramed t.responseHeader t.responseRecord.ct.length = true ∧
        P.proofVerify (requestStatement c t) t.requestProof = true ∧
        P.proofVerify (responseStatement c t) t.responseProof = true ∧
        requestPinOk c t = true ∧ responseSeqPinOk c t = true) := by
  simp only [accepts, requestPinOk, responseSeqPinOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Acceptance implies that the pinned proxy signed this exact request/response wire pair and
that both records open, under the keys the extractor finds in the transcript's two proofs, to
their claimed HTTP statements, unless the transcript's signature was forged, its key hash
collides, or one of its proofs verifies without opening. In particular, the request pin is over
the opened request line, not an external label. -/
theorem discharge_sound {P : Prims} (W : World P) (c : Caveat P) (t : Transcript P)
    (hpin : c.keyHash = P.hashKey W.proxyKey) (hacc : accepts c t = true) :
    SigForgery W t ∨ KeyHashCollision W t ∨
      (ProofForgery P (requestStatement c t) t.requestProof ∨
        ProofForgery P (responseStatement c t) t.responseProof) ∨
      (W.signed t.msg ∧ t.sni = c.sni ∧ c.minTs ≤ t.ts ∧ t.ts ≤ c.maxTs ∧
        P.requestFramed t.requestHeader t.requestRecord.ct.length t.sni t.methodTarget = true ∧
        P.responseFramed t.responseHeader t.responseRecord.ct.length = true ∧
        Opens P (requestStatement c t) (P.extract (requestStatement c t) t.requestProof) ∧
        Opens P (responseStatement c t) (P.extract (responseStatement c t) t.responseProof) ∧
        requestPinOk c t = true ∧ responseSeqPinOk c t = true) := by
  obtain ⟨hkey, hsni, hmin, hmax, hsig, hreqframe, hrespframe,
    hreqproof, hrespproof, hrequest, hseq⟩ := (accepts_iff c t).mp hacc
  rcases Classical.em (t.pk = W.proxyKey) with hpk | hpk
  · have hsig' : P.sigVerify W.proxyKey t.msg t.sig = true := by
      rw [← hpk]
      exact hsig
    rcases Classical.em (W.signed t.msg) with hsigned | hsigned
    · rcases Classical.em (Opens P (requestStatement c t)
          (P.extract (requestStatement c t) t.requestProof)) with hopenReq | hno
      case inr => exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hreqproof, hno⟩)))
      rcases Classical.em (Opens P (responseStatement c t)
          (P.extract (responseStatement c t) t.responseProof)) with hopenResp | hno
      case inr => exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hrespproof, hno⟩)))
      exact Or.inr (Or.inr (Or.inr
        ⟨hsigned, hsni, hmin, hmax, hreqframe, hrespframe, hopenReq, hopenResp, hrequest, hseq⟩))
    · exact Or.inl ⟨hsig', hsigned⟩
  · exact Or.inr (Or.inl ⟨t.pk, List.mem_cons_self, W.proxyKey,
      List.mem_cons_of_mem _ List.mem_cons_self, hpk, hkey.trans hpin⟩)

theorem tooth_request_proof_refused {P : Prims} (c : Caveat P) (t : Transcript P)
    (h : P.proofVerify (requestStatement c t) t.requestProof = false) : accepts c t = false :=
  Bool.eq_false_iff.mpr fun hacc => by
    have h' := ((accepts_iff c t).mp hacc).2.2.2.2.2.2.2.1
    rw [h] at h'
    exact Bool.false_ne_true h'

theorem tooth_response_proof_refused {P : Prims} (c : Caveat P) (t : Transcript P)
    (h : P.proofVerify (responseStatement c t) t.responseProof = false) : accepts c t = false :=
  Bool.eq_false_iff.mpr fun hacc => by
    have h' := ((accepts_iff c t).mp hacc).2.2.2.2.2.2.2.2.1
    rw [h] at h'
    exact Bool.false_ne_true h'

theorem tooth_host_framing_refused {P : Prims} (c : Caveat P) (t : Transcript P)
    (h : P.requestFramed t.requestHeader t.requestRecord.ct.length t.sni t.methodTarget = false) :
    accepts c t = false :=
  Bool.eq_false_iff.mpr fun hacc => by
    have h' := ((accepts_iff c t).mp hacc).2.2.2.2.2.1
    rw [h] at h'
    exact Bool.false_ne_true h'

end PanZk.Bushel.ZkTlsProvenance.Exchange

/-! ## Key-committed records and a `(t, n)` deferred-decryption quorum -/

namespace PanZk.Bushel.ZkTlsProvenance.Threshold

open PanZk.Bushel.ZkTlsProvenance (Bytes Record)
open PanZk.Bushel.ZkTlsProvenance.Exchange (HeaderCarries)

set_option autoImplicit false

/-- Whose application records: the request (`client_application_traffic_secret_0`) or the
response (`server_application_traffic_secret_0`). -/
inductive Dir
  | client
  | server
deriving DecidableEq

/-- RFC 8446's key schedule as functions of the hidden handshake secret: the opened `SHTS` of a
hello transcript hash, and the write key and per-record nonce of a direction, a handshake
transcript hash and a sequence number. `Key` stands for the key-and-nonce pair. -/
structure Schedule where
  Secret : Type
  Hash : Type
  Key : Type
  shts : Secret → Hash → Secret
  recordKey : Secret → Dir → Hash → Nat → Key

/-- What `t` of the `n` committee members sign about one exchange. -/
structure SignedMsg (Secret Hash Digest : Type) where
  threshold : Nat
  size : Nat
  committee : Digest
  sni : Bytes
  ts : Nat
  helloHash : Hash
  handshakeHash : Hash
  shts : Secret
  requestSeq : Nat
  requestRecord : Digest
  responseSeq : Nat
  responseRecord : Digest

/-- A record proof's public statement: the facts that fix its key and nonce, the record, and the
template its plaintext must carry (public bytes, printable hidden header bytes, an attested
slice, the `ApplicationData` content type). -/
structure RecordStatement (Secret Hash : Type) where
  dir : Dir
  helloHash : Hash
  handshakeHash : Hash
  shts : Secret
  seq : Nat
  record : Record
  header : Bytes
  redactions : List (Nat × Nat)
  sliceAt : Nat
  slice : Bytes

/-- The plaintext is what the statement says. -/
abbrev Carries {Secret Hash : Type} (st : RecordStatement Secret Hash) (pt : Bytes) : Prop :=
  HeaderCarries st.header st.redactions pt ∧ (pt.drop st.sliceAt).take st.slice.length = st.slice ∧
    pt.getLast? = some 23

structure Prims where
  S : Schedule
  PK : Type
  Sig : Type
  Proof : Type
  Digest : Type
  decDigest : DecidableEq Digest
  hashKey : PK → Digest
  hashRecord : Record → Digest
  sigVerify : PK → SignedMsg S.Secret S.Hash Digest → Sig → Bool
  /-- AEAD decryption: a function of the key and the record. Nothing else is asked of it. -/
  aeadOpen : S.Key → Record → Option Bytes
  proofVerify : RecordStatement S.Secret S.Hash → Proof → Bool
  /-- What the argument's knowledge extractor finds in a record proof: the hidden handshake secret
  and the plaintext. -/
  extract : RecordStatement S.Secret S.Hash → Proof → S.Secret × Bytes

attribute [instance] Prims.decDigest

/-- What a key-committed record proof establishes of the secret and plaintext `w` found in it:
the handshake secret derives the statement's `SHTS` and the key under which the record opens to
the plaintext, which the statement describes. The opening key is derived, never chosen. -/
abbrev ScheduleOpens (P : Prims) (st : RecordStatement P.S.Secret P.S.Hash) (w : P.S.Secret × Bytes) :
    Prop :=
  P.S.shts w.1 st.helloHash = st.shts ∧
    P.aeadOpen (P.S.recordKey w.1 st.dir st.handshakeHash st.seq) st.record = some w.2 ∧ Carries st w.2

/-- The terms a relying party pins: the committee's keys (by hash, in share order) and threshold,
the server name and the freshness window. -/
structure Caveat (P : Prims) (n : Nat) where
  threshold : Nat
  keyHash : Fin n → P.Digest
  committee : P.Digest
  sni : Bytes
  minTs : Nat
  maxTs : Nat
  sliceAt : Nat
  slice : Bytes

/-- One member's signature. -/
structure Signature (P : Prims) (n : Nat) where
  member : Fin n
  pk : P.PK
  sig : P.Sig

/-- A discharge: the signed message, the signatures, both records and their templates and proofs. -/
structure Transcript (P : Prims) (n : Nat) where
  msg : SignedMsg P.S.Secret P.S.Hash P.Digest
  signatures : List (Signature P n)
  request : Record
  response : Record
  requestHeader : Bytes
  requestRedactions : List (Nat × Nat)
  responseHeader : Bytes
  responseRedactions : List (Nat × Nat)
  requestProof : P.Proof
  responseProof : P.Proof

def requestStatement {P : Prims} {n : Nat} (t : Transcript P n) : RecordStatement P.S.Secret P.S.Hash :=
  { dir := .client, helloHash := t.msg.helloHash, handshakeHash := t.msg.handshakeHash, shts := t.msg.shts,
    seq := t.msg.requestSeq, record := t.request, header := t.requestHeader,
    redactions := t.requestRedactions, sliceAt := 0, slice := [] }

def responseStatement {P : Prims} {n : Nat} (c : Caveat P n) (t : Transcript P n) :
    RecordStatement P.S.Secret P.S.Hash :=
  { dir := .server, helloHash := t.msg.helloHash, handshakeHash := t.msg.handshakeHash, shts := t.msg.shts,
    seq := t.msg.responseSeq, record := t.response, header := t.responseHeader,
    redactions := t.responseRedactions, sliceAt := t.responseHeader.length + c.sliceAt, slice := c.slice }

/-- The signers, in the order given. -/
def Transcript.signers {P : Prims} {n : Nat} (t : Transcript P n) : List (Fin n) :=
  t.signatures.map Signature.member

/-- Every signature is by the pinned key of its member and verifies on the message. -/
def signaturesOk {P : Prims} {n : Nat} (c : Caveat P n) (t : Transcript P n) : Bool :=
  t.signatures.all fun s => decide (P.hashKey s.pk = c.keyHash s.member) && P.sigVerify s.pk t.msg s.sig

/-- The host's check: the message is about the pinned committee, server and window and exactly
these two records; at least `t` distinct members signed it; both proofs verify. -/
def accepts {P : Prims} {n : Nat} (c : Caveat P n) (t : Transcript P n) : Bool :=
  decide (t.msg.threshold = c.threshold) && decide (t.msg.size = n) && decide (t.msg.committee = c.committee)
    && decide (t.msg.sni = c.sni) && decide (c.minTs ≤ t.msg.ts) && decide (t.msg.ts ≤ c.maxTs)
    && decide (t.msg.requestRecord = P.hashRecord t.request)
    && decide (t.msg.responseRecord = P.hashRecord t.response)
    && decide t.signers.Nodup && decide (c.threshold ≤ t.signers.length) && signaturesOk c t
    && P.proofVerify (requestStatement t) t.requestProof
    && P.proofVerify (responseStatement c t) t.responseProof

/-- The session and the honest parties.

* `keys` are the committee's keys; the members in `corrupt` are the adversary's, and fewer than
  `threshold` of them are.
* `signed i m`: honest member `i` signed `m`.
* `relayed seq r`: record `r` arrived on the relayed connection as the server's record `seq`.
* `serverSent seq r pt`: the server sealed `pt` as its record `seq`, under the session's key.
* `earlyShares seq r`: the members whose shares the adversary (the client and the corrupt members)
  held when `r` was relayed. -/
structure World (P : Prims) (n : Nat) where
  threshold : Nat
  keys : Fin n → P.PK
  corrupt : List (Fin n)
  hs : P.S.Secret
  helloHash : P.S.Hash
  handshakeHash : P.S.Hash
  signed : Fin n → SignedMsg P.S.Secret P.S.Hash P.Digest → Prop
  relayed : Nat → Record → Prop
  serverSent : Nat → Record → Bytes → Prop
  earlyShares : Nat → Record → List (Fin n)

/-- The protocol, as the honest parties run it.

* `server_seals`: what the server sends opens under the session's key to what it sealed
  (correctness of the cipher, not a security property).
* `honest_relays`: an honest member signs only the session's handshake facts and a response
  record it relayed.
* `deferred`: an honest member releases its share only after signing, so at relay time the
  adversary holds only corrupt members' shares. The implementation discharges it per session of
  one exchange: members sign only the first request and response records, sign nothing once a
  share of the session is out, and each relays from its own unmediated connection to the server.
* `needs_key`: a relayed server record the server did not send was made by someone holding the
  key, which takes `threshold` distinct shares (Shamir), or it is a ciphertext forgery. -/
structure Protocol {P : Prims} {n : Nat} (W : World P n) : Prop where
  corrupt_lt : W.corrupt.length < W.threshold
  server_seals : ∀ seq r pt, W.serverSent seq r pt →
    P.aeadOpen (P.S.recordKey W.hs .server W.handshakeHash seq) r = some pt
  honest_relays : ∀ i m, i ∉ W.corrupt → W.signed i m →
    m.helloHash = W.helloHash ∧ m.handshakeHash = W.handshakeHash ∧ m.shts = P.S.shts W.hs W.helloHash ∧
      ∃ r, P.hashRecord r = m.responseRecord ∧ W.relayed m.responseSeq r
  deferred : ∀ seq r, ∀ i ∈ W.earlyShares seq r, i ∈ W.corrupt
  early_nodup : ∀ seq r, (W.earlyShares seq r).Nodup

/-- The transcript's response record was relayed and opens under the session's key to `pt`,
although the server never sent it, made without `threshold` shares: an `INT-CTXT` forgery
against the AEAD, at this record. -/
abbrev CtxtForgery {P : Prims} {n : Nat} (W : World P n) (t : Transcript P n) (pt : Bytes) : Prop :=
  W.relayed t.msg.responseSeq t.response ∧
    (W.earlyShares t.msg.responseSeq t.response).length < W.threshold ∧
    P.aeadOpen (P.S.recordKey W.hs .server W.handshakeHash t.msg.responseSeq) t.response = some pt ∧
    ¬W.serverSent t.msg.responseSeq t.response pt

/-- One of the transcript's signatures is by an honest member's key and verifies on the
transcript's message, which that member never signed. -/
abbrev SigForgery {P : Prims} {n : Nat} (W : World P n) (t : Transcript P n) : Prop :=
  ∃ s ∈ t.signatures, s.member ∉ W.corrupt ∧ P.sigVerify (W.keys s.member) t.msg s.sig = true ∧
    ¬W.signed s.member t.msg

abbrev KeyHashCollision {P : Prims} {n : Nat} (W : World P n) (t : Transcript P n) : Prop :=
  ∃ s ∈ t.signatures, Dsig.CollisionIn P.hashKey [s.pk, W.keys s.member]

abbrev RecordCollision {P : Prims} {n : Nat} (W : World P n) (t : Transcript P n) : Prop :=
  ∃ r, W.relayed t.msg.responseSeq r ∧ Dsig.CollisionIn P.hashRecord [r, t.response]

/-- The proof `π` verifies for `st`, and the secret and plaintext the extractor finds in it do
not open the record as the statement says. -/
abbrev ProofForgery (P : Prims) (st : RecordStatement P.S.Secret P.S.Hash) (π : P.Proof) : Prop :=
  P.proofVerify st π = true ∧ ¬ScheduleOpens P st (P.extract st π)

/-- The secret `hs'` is a second handshake secret behind the session's `SHTS`: a second preimage of
`HMAC-SHA256`, at the secret a proof carried. -/
abbrev ShtsSecondPreimage {P : Prims} {n : Nat} (W : World P n) (hs' : P.S.Secret) : Prop :=
  hs' ≠ W.hs ∧ P.S.shts hs' W.helloHash = P.S.shts W.hs W.helloHash

/-! ### Pigeonhole: `t` distinct members are not all among fewer than `t` -/

theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ {l c : List α}, l.Nodup → (∀ x ∈ l, x ∈ c) → l.length ≤ c.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, c, hnd, hsub => by
    have ha : a ∈ c := hsub a (List.mem_cons_self ..)
    have hnd' : l.Nodup := (List.nodup_cons.mp hnd).2
    have hnot : a ∉ l := (List.nodup_cons.mp hnd).1
    have hsub' : ∀ x ∈ l, x ∈ c.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun h => hnot (by rw [← h]; exact hx))).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have ih := length_le_of_nodup_subset hnd' hsub'
    rw [List.length_erase_of_mem ha] at ih
    have hpos : 0 < c.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem exists_honest {n : Nat} (signers corrupt : List (Fin n)) (t : Nat) (hnd : signers.Nodup)
    (hlen : t ≤ signers.length) (hcorrupt : corrupt.length < t) : ∃ i ∈ signers, i ∉ corrupt :=
  Classical.byContradiction fun h => by
    have hsub : ∀ x ∈ signers, x ∈ corrupt := fun x hx =>
      Classical.byContradiction fun hn => h ⟨x, hx, hn⟩
    have := length_le_of_nodup_subset hnd hsub
    omega

theorem accepts_iff {P : Prims} {n : Nat} (c : Caveat P n) (t : Transcript P n) :
    accepts c t = true ↔
      (t.msg.threshold = c.threshold ∧ t.msg.size = n ∧ t.msg.committee = c.committee ∧
        t.msg.sni = c.sni ∧ c.minTs ≤ t.msg.ts ∧ t.msg.ts ≤ c.maxTs ∧
        t.msg.requestRecord = P.hashRecord t.request ∧ t.msg.responseRecord = P.hashRecord t.response ∧
        t.signers.Nodup ∧ c.threshold ≤ t.signers.length ∧ signaturesOk c t = true ∧
        P.proofVerify (requestStatement t) t.requestProof = true ∧
        P.proofVerify (responseStatement c t) t.responseProof = true) := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- **Provenance under a `(t, n)` deferred-decryption quorum.** If the caveat pins the world's
committee and threshold and fewer than `t` members are corrupt, an accepted discharge means the
server sent this response record, sealing a plaintext that carries the statement (attested slice
at the attested body offset, every hidden header byte printable), and the request opens under the
session's client key to its statement; or one of the transcript's signatures was forged, its
key hashes or record digest collide, one of its proofs verifies without opening, the secret
extracted from one of them is a second preimage of `HMAC-SHA256` behind `SHTS`, or the AEAD's
ciphertext integrity was broken without the key at its response record. There is no event about the AEAD failing to
commit to its key: the opening key is derived. -/
theorem threshold_discharge_provenance {P : Prims} {n : Nat} (W : World P n) (c : Caveat P n)
    (t : Transcript P n) (hproto : Protocol W) (hthr : c.threshold = W.threshold)
    (hpin : ∀ i, c.keyHash i = P.hashKey (W.keys i)) (hacc : accepts c t = true) :
    SigForgery W t ∨ KeyHashCollision W t ∨ RecordCollision W t ∨
      (ProofForgery P (responseStatement c t) t.responseProof ∨
        ProofForgery P (requestStatement t) t.requestProof) ∨
      (ShtsSecondPreimage W (P.extract (responseStatement c t) t.responseProof).1 ∨
        ShtsSecondPreimage W (P.extract (requestStatement t) t.requestProof).1) ∨
      CtxtForgery W t (P.extract (responseStatement c t) t.responseProof).2 ∨
      ((∃ pt, W.serverSent t.msg.responseSeq t.response pt ∧ Carries (responseStatement c t) pt) ∧
        (∃ pt, P.aeadOpen (P.S.recordKey W.hs .client W.handshakeHash t.msg.requestSeq) t.request = some pt ∧
          Carries (requestStatement t) pt) ∧
        t.msg.sni = c.sni ∧ c.minTs ≤ t.msg.ts ∧ t.msg.ts ≤ c.maxTs) := by
  obtain ⟨_, _, _, hsni, hmin, hmax, _, hresp, hnd, hlen, hsigs, hreqπ, hrespπ⟩ :=
    (accepts_iff c t).mp hacc
  -- An honest member signed.
  obtain ⟨i, hi, hhonest⟩ := exists_honest t.signers W.corrupt W.threshold hnd (hthr ▸ hlen) hproto.corrupt_lt
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hi
  have hsig : decide (P.hashKey s.pk = c.keyHash s.member) && P.sigVerify s.pk t.msg s.sig = true :=
    List.all_eq_true.mp hsigs s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsig
  obtain ⟨hkey, hver⟩ := hsig
  rcases Classical.em (s.pk = W.keys s.member) with hpk | hpk
  case inr =>
    exact Or.inr (Or.inl ⟨s, hs, s.pk, List.mem_cons_self, W.keys s.member,
      List.mem_cons_of_mem _ List.mem_cons_self, hpk, hkey.trans (hpin _)⟩)
  rw [hpk] at hver
  rcases Classical.em (W.signed s.member t.msg) with hsigned | hsigned
  case inr => exact Or.inl ⟨s, hs, hhonest, hver, hsigned⟩
  obtain ⟨hhello, hhs, hshts, r, hr, hrelay⟩ := hproto.honest_relays _ _ hhonest hsigned
  -- Both proofs open under some handshake secret deriving the signed `SHTS`.
  rcases Classical.em (ScheduleOpens P (responseStatement c t)
      (P.extract (responseStatement c t) t.responseProof)) with hopen | hopen
  case inr => exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hrespπ, hopen⟩))))
  rcases Classical.em (ScheduleOpens P (requestStatement t)
      (P.extract (requestStatement t) t.requestProof)) with hopenq | hopenq
  case inr => exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨hreqπ, hopenq⟩))))
  generalize P.extract (responseStatement c t) t.responseProof = w at hopen ⊢
  generalize P.extract (requestStatement t) t.requestProof = wq at hopenq ⊢
  obtain ⟨hs', pt⟩ := w
  obtain ⟨hsq, ptq⟩ := wq
  obtain ⟨hshts', hdec, hcarries⟩ := hopen
  obtain ⟨hshtsq, hdecq, hcarriesq⟩ := hopenq
  simp only [responseStatement, requestStatement] at hshts' hdec hshtsq hdecq
  rw [hhello, hshts] at hshts' hshtsq
  -- The prover's secrets are the session's, or `SHTS` has a second preimage.
  rcases Classical.em (hs' = W.hs) with hsame | hsame
  case inr => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hsame, hshts'⟩)))))
  rcases Classical.em (hsq = W.hs) with hsameq | hsameq
  case inr => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨hsameq, hshtsq⟩)))))
  subst hsame hsameq
  rw [hhs] at hdec hdecq
  -- The relayed record is this response, or digests collide.
  rcases Classical.em (r = t.response) with hrr | hrr
  case inr =>
    exact Or.inr (Or.inr (Or.inl ⟨r, hrelay, r, List.mem_cons_self, t.response,
      List.mem_cons_of_mem _ List.mem_cons_self, hrr, hr.trans hresp⟩))
  subst hrr
  -- It was sent by the server, or forged without the key.
  rcases Classical.em (W.serverSent t.msg.responseSeq t.response pt) with hsent | hsent
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨⟨pt, hsent, hcarries⟩, ⟨ptq, hdecq, hcarriesq⟩, hsni, hmin, hmax⟩)))))
  · have hearly : (W.earlyShares t.msg.responseSeq t.response).length < W.threshold := by
      have := length_le_of_nodup_subset (hproto.early_nodup t.msg.responseSeq t.response)
        (hproto.deferred t.msg.responseSeq t.response)
      have := hproto.corrupt_lt
      omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hrelay, hearly, hdec, hsent⟩)))))

theorem tooth_below_threshold_refused {P : Prims} {n : Nat} (c : Caveat P n) (t : Transcript P n)
    (h : t.signers.length < c.threshold) : accepts c t = false :=
  Bool.eq_false_iff.mpr fun hacc => by
    have := ((accepts_iff c t).mp hacc).2.2.2.2.2.2.2.2.2.1
    omega

theorem tooth_repeated_signer_refused {P : Prims} {n : Nat} (c : Caveat P n) (t : Transcript P n)
    (h : ¬t.signers.Nodup) : accepts c t = false :=
  Bool.eq_false_iff.mpr fun hacc => h ((accepts_iff c t).mp hacc).2.2.2.2.2.2.2.2.1

theorem tooth_other_response_record_refused {P : Prims} {n : Nat} (c : Caveat P n) (t : Transcript P n)
    (h : t.msg.responseRecord ≠ P.hashRecord t.response) : accepts c t = false :=
  Bool.eq_false_iff.mpr fun hacc => h ((accepts_iff c t).mp hacc).2.2.2.2.2.2.2.1

/-! ### Without deferred release, a fabricated response is accepted

The sole relay is honest and signs the relayed message. It hands out its share too early.
Withholding just that share restores every protocol condition and makes the same unsent
record count as a ciphertext forgery. With early release the transcript passes without any
of the six exceptional events. -/

def fabRecord (ct : Bytes) : Record := { nonce := [7], aad := [], ct := ct, tag := [] }

abbrev fabSchedule : Schedule where
  Secret := Nat
  Hash := Unit
  Key := Nat
  shts hs _ := hs
  recordKey hs _ _ _ := hs

abbrev fabPrims : Prims where
  S := fabSchedule
  PK := Unit
  Sig := Unit
  Proof := Nat × Bytes
  Digest := Record
  decDigest := inferInstance
  hashKey _ := fabRecord []
  hashRecord r := r
  sigVerify _ _ _ := true
  aeadOpen k r := if r.nonce = [k] then some r.ct else none
  proofVerify st π :=
    decide (st.header = []) && decide (π.1 = st.shts) && decide (st.record.nonce = [π.1])
      && decide (st.record.ct = π.2) && decide ((π.2.drop st.sliceAt).take st.slice.length = st.slice)
      && decide (π.2.getLast? = some 23)
  extract _ π := π

def fabCaveat : Caveat fabPrims 1 where
  threshold := 1
  keyHash _ := fabRecord []
  committee := fabRecord []
  sni := []
  minTs := 0
  maxTs := 0
  sliceAt := 0
  slice := [57]

def fabTranscript : Transcript fabPrims 1 where
  msg := { threshold := 1, size := 1, committee := fabRecord [], sni := [], ts := 0, helloHash := (),
           handshakeHash := (), shts := (7 : Nat), requestSeq := 0, requestRecord := fabRecord [23],
           responseSeq := 0, responseRecord := fabRecord [57, 23] }
  signatures := [{ member := 0, pk := (), sig := () }]
  request := fabRecord [23]
  response := fabRecord [57, 23]
  requestHeader := []
  requestRedactions := []
  responseHeader := []
  responseRedactions := []
  requestProof := ((7 : Nat), [23])
  responseProof := ((7 : Nat), [57, 23])

def fabWorld : World fabPrims 1 where
  threshold := 1
  keys _ := ()
  corrupt := []
  hs := (7 : Nat)
  helloHash := ()
  handshakeHash := ()
  signed _ m := m = fabTranscript.msg
  relayed _ _ := True
  serverSent _ _ _ := False
  earlyShares _ _ := [0]

/-- The control differs only in the timing of the relay's share. -/
def deferredWorld : World fabPrims 1 := { fabWorld with earlyShares := fun _ _ => [] }

#tooth tooth_without_deferred_release_a_fabricated_response_is_accepted :
    fabCaveat.threshold = fabWorld.threshold ∧
      (∀ i, fabCaveat.keyHash i = fabPrims.hashKey (fabWorld.keys i)) ∧
      accepts fabCaveat fabTranscript = true ∧ fabWorld.corrupt.length < fabWorld.threshold ∧
      Protocol deferredWorld ∧ CtxtForgery deferredWorld fabTranscript [57, 23] ∧
      (∀ seq r, (fabWorld.earlyShares seq r).Nodup) ∧
      ¬(∀ seq r, ∀ i ∈ fabWorld.earlyShares seq r, i ∈ fabWorld.corrupt) ∧
      ¬SigForgery fabWorld fabTranscript ∧ ¬KeyHashCollision fabWorld fabTranscript ∧
      ¬RecordCollision fabWorld fabTranscript ∧
      (∀ st π, ¬ProofForgery fabPrims st π) ∧ (∀ hs', ¬ShtsSecondPreimage fabWorld hs') ∧
      (∀ pt, ¬CtxtForgery fabWorld fabTranscript pt) ∧
      ¬∃ pt, fabWorld.serverSent fabTranscript.msg.responseSeq fabTranscript.response pt := by
  refine ⟨rfl, fun _ => rfl, rfl, by decide, ?_, ⟨trivial, by decide, rfl, id⟩,
    fun _ _ => by simp [fabWorld],
    fun h => List.not_mem_nil (h 0 fabTranscript.response 0 (List.mem_singleton.mpr rfl)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, fun _ _ _ h => False.elim h, ?_, fun _ _ _ h => False.elim (List.not_mem_nil h),
      fun _ _ => List.nodup_nil⟩
    intro i m _ signed
    change m = fabTranscript.msg at signed
    subst m
    exact ⟨rfl, rfl, rfl, fabTranscript.response, rfl, trivial⟩
  · rintro ⟨s, _, _, _, notSigned⟩
    exact notSigned rfl
  · rintro ⟨_, _, a, _, b, _, hne, _⟩
    exact hne rfl
  · rintro ⟨_, _, r, _, r', _, hne, h⟩
    exact hne h
  · rintro st π ⟨hv, hno⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨⟨hhead, hshts⟩, hnonce⟩, hct⟩, hslice⟩, hlast⟩ := hv
    refine hno ⟨hshts, ?_, ?_, hslice, hlast⟩
    · show (if st.record.nonce = [π.1] then some st.record.ct else none) = some π.2
      simp [hnonce, hct]
    · intro i hi
      rw [hhead] at hi
      exact absurd hi (Nat.not_lt_zero _)
  · rintro hs' ⟨hne, h⟩
    exact hne h
  · rintro pt ⟨_, hlt, _, _⟩
    exact Nat.lt_irrefl _ hlt
  · rintro ⟨_, h⟩
    exact h

#assert_std_axioms threshold_discharge_provenance
  tooth_without_deferred_release_a_fabricated_response_is_accepted

end PanZk.Bushel.ZkTlsProvenance.Threshold

/-! ## The schedule, concretely: `HMAC-SHA256` over the emitted compression gadget

`panzk-zktls`'s `schedule_circuit` embeds `sha256_compress.wprog` twenty times. Here each
embedding is a satisfying assignment (`CompressRun`), its value is `sha256Compress` of its input
by `sha256Compress_sound`, four of them chained as the Rust wiring chains them compute
`HMAC-SHA256` (`HmacRun.sound`), and six such `HMAC`s compute RFC 8446's schedule
(`ScheduleRun.sound`). The schedule `Threshold` reasons about is then `tls13Schedule`, and its
`ShtsSecondPreimage` is a second preimage of this concrete `hmac`.

Not stated here, and named instead (`CircuitExtraction`): that a verifying record proof yields
such a run and a ChaCha20-Poly1305 opening under its key. That is the knowledge soundness of the
`ZkSlab` argument over the composed word system, which the Rust wiring assembles from the gadgets
whose row-level soundness is proved in `PanZk.ZkTls`. -/

namespace PanZk.Bushel.ZkTlsProvenance.Concrete

open PanZk.ZkTls.HkdfSha256Emit (sha256CompressProg sha256Compress_sound)
open PanZk.ZkTls.ByteClassEmit (printableProg printable byteAt printable_sat_iff)
open PanZk.Passkey.Sha256Slab (u sIdx wIdx oIdx)
open Dsig.Emit.RealCrypto (sha256Compress shaH0)
open PanZk.Bushel.ZkTlsProvenance (Bytes Record)
open PanZk.Bushel.ZkTlsProvenance.Threshold (Dir Schedule)

set_option autoImplicit false

abbrev Word8 := Vector UInt32 8
abbrev Block := Vector UInt32 16

/-- One embedding of `sha256_compress.wprog`. -/
structure CompressRun where
  w : Nat → BitVec 64
  sat : sha256CompressProg.Sat w

/-- The chaining value, block and output of an embedding, at the words the gadget names. -/
def CompressRun.cv (r : CompressRun) : Word8 := Vector.ofFn fun i => u (r.w (sIdx 0 0 i.val))
def CompressRun.block (r : CompressRun) : Block := Vector.ofFn fun j => u (r.w (wIdx 0 j.val))
def CompressRun.out (r : CompressRun) : Word8 := Vector.ofFn fun i => u (r.w (oIdx 0 i.val))

theorem CompressRun.out_eq (r : CompressRun) : r.out = sha256Compress r.cv r.block := by
  apply Vector.ext
  intro i hi
  simp only [CompressRun.out, Vector.getElem_ofFn]
  exact sha256Compress_sound r.w r.cv r.block r.sat
    (fun k hk => by simp only [CompressRun.cv, Vector.getElem_ofFn])
    (fun k hk => by simp only [CompressRun.block, Vector.getElem_ofFn]) i hi

/-- A 32-byte `HMAC` key's `ipad` or `opad` block. -/
def keyBlock (key : Word8) (pad : UInt32) : Block :=
  Vector.ofFn fun j => if h : j.val < 8 then key[j.val] ^^^ pad else pad

/-- A digest and its padding after the `opad` block: `0x80`, zeros, `(64 + 32) * 8` bits. -/
def digestBlock (d : Word8) : Block :=
  Vector.ofFn fun j =>
    if h : j.val < 8 then d[j.val] else if j.val = 8 then 0x80000000 else if j.val = 15 then 768 else 0

/-- `HMAC-SHA256(key, m)` for a 32-byte key and a message whose padded block is `msg`. -/
def hmac (key : Word8) (msg : Block) : Word8 :=
  sha256Compress (sha256Compress shaH0 (keyBlock key 0x5c5c5c5c))
    (digestBlock (sha256Compress (sha256Compress shaH0 (keyBlock key 0x36363636)) msg))

/-- The four embeddings of one `HMAC` as `schedule_circuit` wires them (`xor3.wprog` forms the
key blocks; its soundness is `xor3_sound`). -/
structure HmacRun (key : Word8) (msg : Block) where
  ipad : CompressRun
  opad : CompressRun
  inner : CompressRun
  outer : CompressRun
  ipad_cv : ipad.cv = shaH0
  ipad_block : ipad.block = keyBlock key 0x36363636
  opad_cv : opad.cv = shaH0
  opad_block : opad.block = keyBlock key 0x5c5c5c5c
  inner_cv : inner.cv = ipad.out
  inner_block : inner.block = msg
  outer_cv : outer.cv = opad.out
  outer_block : outer.block = digestBlock inner.out

theorem HmacRun.sound {key : Word8} {msg : Block} (h : HmacRun key msg) : h.outer.out = hmac key msg := by
  rw [h.outer.out_eq, h.outer_cv, h.outer_block, h.opad.out_eq, h.opad_cv, h.opad_block, h.inner.out_eq,
    h.inner_cv, h.inner_block, h.ipad.out_eq, h.ipad_cv, h.ipad_block]
  rfl

/-! ### RFC 8446's labels as public blocks -/

/-- Big-endian words of up to 64 bytes, zero-filled. -/
def wordsOf (bytes : List UInt8) : Block :=
  Vector.ofFn fun j =>
    let b (k : Nat) : UInt32 := (bytes.getD (4 * j.val + k) 0).toUInt32
    (b 0 <<< 24) ||| (b 1 <<< 16) ||| (b 2 <<< 8) ||| b 3

/-- The big-endian bytes of a digest. -/
def bytesOf (h : Word8) : List UInt8 :=
  h.toList.flatMap fun (x : UInt32) => [(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

/-- The block after a 64-byte key block: the message (at most 55 bytes), `0x80`, zeros, and the
bit length of key block and message. -/
def paddedBlock (m : List UInt8) : Block :=
  let bits := (64 + m.length) * 8
  wordsOf (m ++ [(0x80 : UInt8)] ++ List.replicate (55 - m.length) (0 : UInt8) ++
    (List.range 8).reverse.map fun (k : Nat) => UInt8.ofNat (bits >>> (8 * k)))

/-- RFC 8446 §7.1 `HkdfLabel` followed by the `0x01` counter of a one-block `HKDF-Expand`. -/
def hkdfLabel (len : Nat) (label : String) (ctx : List UInt8) : List UInt8 :=
  [UInt8.ofNat (len / 256), UInt8.ofNat len, UInt8.ofNat (6 + label.utf8ByteSize)] ++ "tls13 ".toUTF8.toList ++
    label.toUTF8.toList ++ [UInt8.ofNat ctx.length] ++ ctx ++ [1]

def labelBlock (len : Nat) (label : String) (ctx : List UInt8) : Block := paddedBlock (hkdfLabel len label ctx)

/-- `SHA-256("")`. -/
def emptyHash : Word8 :=
  #v[0xe3b0c442, 0x98fc1c14, 0x9afbf4c8, 0x996fb924, 0x27ae41e4, 0x649b934c, 0xa495991b, 0x7852b855]

-- The constant is the compression of the empty message's padded block.
#guard sha256Compress shaH0 (wordsOf [(0x80 : UInt8)]) == emptyHash

def apLabel : Dir → String
  | .client => "c ap traffic"
  | .server => "s ap traffic"

def shtsOf (hs helloHash : Word8) : Word8 := hmac hs (labelBlock 32 "s hs traffic" (bytesOf helloHash))

def trafficSecret (hs : Word8) (dir : Dir) (handshakeHash : Word8) : Word8 :=
  let derived := hmac hs (labelBlock 32 "derived" (bytesOf emptyHash))
  let master := hmac derived (paddedBlock (List.replicate 32 (0 : UInt8)))
  hmac master (labelBlock 32 (apLabel dir) (bytesOf handshakeHash))

/-! RFC 8448 §3 (simple 1-RTT handshake): the concrete schedule reproduces the RFC's secrets. -/

def rfc8448HandshakeSecret : Word8 := #v[0x1dc826e9, 0x3606aa6f, 0xdc0aadc1, 0x2f741b01, 0x046aa6b9, 0x9f691ed2, 0x21a9f0ca, 0x043fbeac]
def rfc8448HelloHash : Word8 := #v[0x860c06ed, 0xc07858ee, 0x8e78f0e7, 0x428c58ed, 0xd6b43f2c, 0xa3e6e95f, 0x02ed063c, 0xf0e1cad8]
def rfc8448HandshakeHash : Word8 := #v[0x9608102a, 0x0f1ccc6d, 0xb6250b7b, 0x7e417b1a, 0x000eaada, 0x3daae477, 0x7a7686c9, 0xff83df13]

#guard shtsOf rfc8448HandshakeSecret rfc8448HelloHash == #v[0xb67b7d69, 0x0cc16c4e, 0x75e54213, 0xcb2d37b4, 0xe9c912bc, 0xded9105d, 0x42befd59, 0xd391ad38]
#guard trafficSecret rfc8448HandshakeSecret .client rfc8448HandshakeHash == #v[0x9e40646c, 0xe79a7f9d, 0xc05af888, 0x9bce6552, 0x875afa0b, 0x06df0087, 0xf792ebb7, 0xc17504a5]
#guard trafficSecret rfc8448HandshakeSecret .server rfc8448HandshakeHash == #v[0xa11af9f0, 0x5531f856, 0xad47116b, 0x45a95032, 0x8204b4f4, 0x4bfb6b3a, 0x4b4f1f3f, 0xcb631643]

def writeKey (traffic : Word8) : Word8 := hmac traffic (labelBlock 32 "key" [])

/-- The write IV's block; the IV is its first twelve bytes. -/
def writeIv (traffic : Word8) : Word8 := hmac traffic (labelBlock 12 "iv" [])

/-- RFC 8446's schedule for `TLS_CHACHA20_POLY1305_SHA256`: the record key is the write key, the
IV block and the sequence number, which fix the nonce. -/
abbrev tls13Schedule : Schedule where
  Secret := Word8
  Hash := Word8
  Key := Word8 × Word8 × Nat
  shts := shtsOf
  recordKey hs dir hh seq := (writeKey (trafficSecret hs dir hh), writeIv (trafficSecret hs dir hh), seq)

/-- The twenty embeddings of one record's schedule (six `HMAC`s; the Rust wiring shares the key
blocks of `HMAC`s under one key, a special case of the runs here). -/
structure ScheduleRun (hs helloHash handshakeHash : Word8) (dir : Dir) where
  shtsRun : HmacRun hs (labelBlock 32 "s hs traffic" (bytesOf helloHash))
  derivedRun : HmacRun hs (labelBlock 32 "derived" (bytesOf emptyHash))
  masterRun : HmacRun derivedRun.outer.out (paddedBlock (List.replicate 32 (0 : UInt8)))
  trafficRun : HmacRun masterRun.outer.out (labelBlock 32 (apLabel dir) (bytesOf handshakeHash))
  keyRun : HmacRun trafficRun.outer.out (labelBlock 32 "key" [])
  ivRun : HmacRun trafficRun.outer.out (labelBlock 12 "iv" [])

/-- **A satisfying schedule computes RFC 8446's schedule.** Its `SHTS` output is `shtsOf` of the
hidden secret and the hello hash, and its key and IV outputs are the write key and IV of the
direction's application traffic secret. -/
theorem ScheduleRun.sound {hs helloHash handshakeHash : Word8} {dir : Dir}
    (r : ScheduleRun hs helloHash handshakeHash dir) :
    r.shtsRun.outer.out = shtsOf hs helloHash ∧
      r.keyRun.outer.out = writeKey (trafficSecret hs dir handshakeHash) ∧
      r.ivRun.outer.out = writeIv (trafficSecret hs dir handshakeHash) := by
  have hd := r.derivedRun.sound
  have hm := r.masterRun.sound
  have ht := r.trafficRun.sound
  refine ⟨r.shtsRun.sound, ?_, ?_⟩
  · rw [r.keyRun.sound, ht, hm, hd]
    rfl
  · rw [r.ivRun.sound, ht, hm, hd]
    rfl

/-- The hidden header bytes of a word the gadget accepts are in the class `HeaderCarries` asks of
them. -/
theorem hidden_header_bytes_in_class (w : Nat → BitVec 64) (hsat : printableProg.Sat w) (k : Nat)
    (hk : k < 8) : 32 ≤ (byteAt (w 0) k).toNat ∧ (byteAt (w 0) k).toNat ≤ 126 := by
  have h := (printable_sat_iff (w 0)).mp ⟨w, rfl, hsat⟩ k hk
  simp only [printable, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨BitVec.le_def.mp h.1, BitVec.le_def.mp h.2⟩

/-- `Threshold.Prims` over the concrete schedule. -/
abbrev tls13Prims {PK Sig Proof Digest : Type} [DecidableEq Digest] (hashKey : PK → Digest)
    (hashRecord : Record → Digest) (sigVerify : PK → Threshold.SignedMsg Word8 Word8 Digest → Sig → Bool)
    (aeadOpen : Word8 × Word8 × Nat → Record → Option Bytes)
    (proofVerify : Threshold.RecordStatement Word8 Word8 → Proof → Bool)
    (extract : Threshold.RecordStatement Word8 Word8 → Proof → Word8 × Bytes) : Threshold.Prims :=
  { S := tls13Schedule, PK, Sig, Proof, Digest, decDigest := inferInstance, hashKey, hashRecord, sigVerify,
    aeadOpen, proofVerify, extract }

/-- What the knowledge soundness of the argument over the composed word system says of one proof
`π` of `st`: if it verifies, the extractor finds in it a hidden handshake secret with a satisfying
schedule whose `SHTS` output is the statement's, and a plaintext the record opens to under the
schedule's key and nonce that carries the statement.

It is said of a proof shown. Of every proof the verifier accepts it would be false: accepted
proofs of statements with no witness exist whether or not anyone finds one. -/
def CircuitExtraction {Proof : Type} (aeadOpen : Word8 × Word8 × Nat → Record → Option Bytes)
    (proofVerify : Threshold.RecordStatement Word8 Word8 → Proof → Bool)
    (extract : Threshold.RecordStatement Word8 Word8 → Proof → Word8 × Bytes)
    (st : Threshold.RecordStatement Word8 Word8) (π : Proof) : Prop :=
  proofVerify st π = true →
    ∃ run : ScheduleRun (extract st π).1 st.helloHash st.handshakeHash st.dir,
      run.shtsRun.outer.out = st.shts ∧
      aeadOpen (run.keyRun.outer.out, run.ivRun.outer.out, st.seq) st.record = some (extract st π).2 ∧
      Threshold.Carries st (extract st π).2

/-- **`Threshold.ProofForgery` at a proof reduces to extraction at that proof.** With the concrete
schedule, an extracted run computes RFC 8446's schedule (`ScheduleRun.sound`), so the record opens
under the key the extracted secret derives: `ScheduleOpens`. -/
theorem no_proof_forgery_of_extraction {PK Sig Proof Digest : Type} [DecidableEq Digest]
    (hashKey : PK → Digest) (hashRecord : Record → Digest)
    (sigVerify : PK → Threshold.SignedMsg Word8 Word8 Digest → Sig → Bool)
    (aeadOpen : Word8 × Word8 × Nat → Record → Option Bytes)
    (proofVerify : Threshold.RecordStatement Word8 Word8 → Proof → Bool)
    (extract : Threshold.RecordStatement Word8 Word8 → Proof → Word8 × Bytes)
    (st : Threshold.RecordStatement Word8 Word8) (π : Proof)
    (hext : CircuitExtraction aeadOpen proofVerify extract st π) :
    ¬Threshold.ProofForgery (tls13Prims hashKey hashRecord sigVerify aeadOpen proofVerify extract) st π := by
  rintro ⟨hv, hno⟩
  obtain ⟨run, hshts, hopen, hcarries⟩ := hext hv
  obtain ⟨hsh, hkey, hiv⟩ := run.sound
  refine hno ⟨hsh.symm.trans hshts, ?_, hcarries⟩
  show aeadOpen (writeKey (trafficSecret (extract st π).1 st.dir st.handshakeHash),
    writeIv (trafficSecret (extract st π).1 st.dir st.handshakeHash), st.seq) st.record = some (extract st π).2
  rw [← hkey, ← hiv]
  exact hopen

end PanZk.Bushel.ZkTlsProvenance.Concrete
