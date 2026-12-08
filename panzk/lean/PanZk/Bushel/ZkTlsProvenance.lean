/-! # `PanZk.Bushel.ZkTlsProvenance` — what an accepted zkTLS oracle discharge proves

A zero-knowledge proof about a `ChaCha20-Poly1305` record says "some key opens this ciphertext
to this plaintext". TLS 1.3 record keys are symmetric and the client holds them, so that
sentence is true of any response the client cares to encrypt. Knowing a satisfying pair is not
evidence that a protocol execution occurred (the point of the proof-of-protocol-execution
functionality `F_zkpope`, ePrint 2026/2187). An oracle caveat therefore asks for two things at
once, and this file states what the host's check of them buys.

The host (`panzk-zkvm`, `zktls_oracle::verify_zktls_discharge`, over
`panzk_zktls::verify_notarized_oracle_response`) accepts a transcript for a caveat when

1. the transcript's proxy key hashes to the caveat's pinned key hash, its server name is the
   caveat's, its timestamp is inside the caveat's window, and the key's signature verifies over
   `(sni, ts, seq, H(record))`;
2. the transcript's public header window passes the HTTP/1.1 framing check for the record's
   length; and
3. the proof verifies for the statement "the record opens to a plaintext that begins with this
   header window, carries the caveat's slice at the caveat's offset into the body, and ends in
   the `ApplicationData` content type", bound to the key hash and the signed message.

`accepts` is that check over abstract primitives (`Prims`). Nothing is assumed of them. What
can go wrong is named instead, each as the winning condition of a standard game:

* `SigForgery`: a signature that verifies under the pinned proxy's key on a message the proxy
  never signed;
* `KeyHashCollision`, `RecordCollision`: two keys, or two records, with one digest;
* `ProofForgery`: a verifying proof of a statement no key opens;
* `AeadForgery`: a key that opens a record some server sent to a plaintext other than the one
  the server encrypted (the cipher does not commit to its key, so this is the event a holder
  searching for a second key is after).

`discharge_sound` is the conjunction asked of the host: acceptance implies that the pinned proxy
signed exactly this record's commitment with this server name and a timestamp in the window,
and that a key opens the record to a framed response carrying the attested slice, unless a
signature was forged, key hashes collide, or the proof system was broken.

`discharge_provenance` adds the proxy's honesty (it signs only for records it relayed from the
named server) and concludes about the server: the attested slice is in the plaintext *the
server sent*, unless one of the five events happened. That is execution, not satisfiability.

`tooth_without_the_notary_a_fabricated_record_is_accepted` is the reason for clause 1: the same
check without it accepts a record no server sent, in a world where none of the events occur.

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
record's sequence number, and the record's digest. -/
structure SignedMsg (Digest : Type) where
  sni : Bytes
  ts : Nat
  seq : Nat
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

attribute [instance] Prims.decDigest

/-- The terms of an oracle caveat. `sliceOffset` is an offset into the response body. -/
structure Caveat (P : Prims) where
  keyHash : P.Digest
  sni : Bytes
  minTs : Nat
  maxTs : Nat
  sliceOffset : Nat
  slice : Bytes

/-- What a discharge carries. -/
structure Transcript (P : Prims) where
  record : Record
  pk : P.PK
  sni : Bytes
  ts : Nat
  seq : Nat
  sig : P.Sig
  header : Bytes
  proof : P.Proof

/-- The message the transcript's signature must be over. -/
def Transcript.msg {P : Prims} (t : Transcript P) : SignedMsg P.Digest :=
  { sni := t.sni, ts := t.ts, seq := t.seq, record := P.hashRecord t.record }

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

/-- The plaintext `pt` is what the statement says: it begins with the header window, carries the
slice at its offset, and ends in the `ApplicationData` content type. -/
abbrev Carries {D : Type} (st : Statement D) (pt : Bytes) : Prop :=
  pt.take st.header.length = st.header ∧ (pt.drop st.sliceAt).take st.slice.length = st.slice ∧
    pt.getLast? = some 23

/-- Some key opens the statement's record to a plaintext that is what the statement says. -/
abbrev Opens (P : Prims) (st : Statement P.Digest) : Prop :=
  ∃ k pt, P.aeadOpen k st.record = some pt ∧ Carries st pt

/-- The honest parties: the pinned proxy's key, the messages it signed, and the records servers
sent (`sent sni ts r pt`: the server named `sni` sent record `r`, the encryption of `pt`, and
the proxy relayed it at `ts`). -/
structure World (P : Prims) where
  proxyKey : P.PK
  signed : SignedMsg P.Digest → Prop
  sent : Bytes → Nat → Record → Bytes → Prop

abbrev SigForgery {P : Prims} (W : World P) : Prop :=
  ∃ m σ, P.sigVerify W.proxyKey m σ = true ∧ ¬W.signed m

abbrev KeyHashCollision {P : Prims} (W : World P) : Prop :=
  ∃ pk, pk ≠ W.proxyKey ∧ P.hashKey pk = P.hashKey W.proxyKey

abbrev RecordCollision (P : Prims) : Prop :=
  ∃ r r' : Record, r ≠ r' ∧ P.hashRecord r = P.hashRecord r'

abbrev ProofForgery (P : Prims) : Prop :=
  ∃ st π, P.proofVerify st π = true ∧ ¬Opens P st

abbrev AeadForgery {P : Prims} (W : World P) : Prop :=
  ∃ sni ts r pt k pt', W.sent sni ts r pt ∧ P.aeadOpen k r = some pt' ∧ pt' ≠ pt

theorem accepts_iff {P : Prims} (c : Caveat P) (t : Transcript P) :
    accepts c t = true ↔
      (P.hashKey t.pk = c.keyHash ∧ t.sni = c.sni ∧ c.minTs ≤ t.ts ∧ t.ts ≤ c.maxTs ∧
        P.sigVerify t.pk t.msg t.sig = true ∧ P.framed t.header t.record.ct.length = true ∧
        P.proofVerify (statement c t) t.proof = true) := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- An accepted discharge of a caveat that pins the proxy's key: the proxy signed this record's
commitment for the caveat's server name with a timestamp in the caveat's window, and a key
opens the record to a framed response carrying the attested slice; or a signature was forged,
key hashes collide, or the proof system was broken. -/
theorem discharge_sound {P : Prims} (W : World P) (c : Caveat P) (t : Transcript P)
    (hpin : c.keyHash = P.hashKey W.proxyKey) (hacc : accepts c t = true) :
    SigForgery W ∨ KeyHashCollision W ∨ ProofForgery P ∨
      (W.signed t.msg ∧ t.sni = c.sni ∧ c.minTs ≤ t.ts ∧ t.ts ≤ c.maxTs ∧
        P.framed t.header t.record.ct.length = true ∧ Opens P (statement c t)) := by
  obtain ⟨hkey, hsni, hmin, hmax, hsig, hframed, hproof⟩ := (accepts_iff c t).mp hacc
  rcases Classical.em (t.pk = W.proxyKey) with hpk | hpk
  · rcases Classical.em (W.signed t.msg) with hsigned | hsigned
    · rcases Classical.em (Opens P (statement c t)) with hopens | hopens
      · exact Or.inr (Or.inr (Or.inr ⟨hsigned, hsni, hmin, hmax, hframed, hopens⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨statement c t, t.proof, hproof, hopens⟩))
    · refine Or.inl ⟨t.msg, t.sig, ?_, hsigned⟩
      rw [← hpk]
      exact hsig
  · exact Or.inr (Or.inl ⟨t.pk, hpk, hkey.trans hpin⟩)

/-- Provenance. If the proxy signs only for records it relayed from the server it names, an
accepted discharge means the named server sent this record inside the caveat's window, and the
plaintext the server encrypted is a framed response carrying the attested slice at the attested
body offset; or one of the five events happened. -/
theorem discharge_provenance {P : Prims} (W : World P) (c : Caveat P) (t : Transcript P)
    (hpin : c.keyHash = P.hashKey W.proxyKey)
    (hproxy : ∀ m, W.signed m → ∃ r pt, P.hashRecord r = m.record ∧ W.sent m.sni m.ts r pt)
    (hacc : accepts c t = true) :
    SigForgery W ∨ KeyHashCollision W ∨ RecordCollision P ∨ ProofForgery P ∨ AeadForgery W ∨
      ∃ pt, W.sent c.sni t.ts t.record pt ∧ c.minTs ≤ t.ts ∧ t.ts ≤ c.maxTs ∧
        P.framed t.header t.record.ct.length = true ∧ Carries (statement c t) pt := by
  rcases discharge_sound W c t hpin hacc with h | h | h | ⟨hsigned, hsni, hmin, hmax, hframed, k, pt', hopen, hcarries⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · obtain ⟨r, pt, hr, hsent⟩ := hproxy t.msg hsigned
    rcases Classical.em (r = t.record) with hrec | hrec
    · subst hrec
      rcases Classical.em (pt' = pt) with hpt | hpt
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pt, ?_, hmin, hmax, hframed, hpt ▸ hcarries⟩))))
        rw [← hsni]
        exact hsent
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t.sni, t.ts, t.record, pt, k, pt', hsent, hopen, hpt⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨r, t.record, hrec, hr⟩))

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
  sliceOffset := 0
  slice := [57]

def fabricatedTranscript : Transcript fabricationPrims where
  record := emptyRecord
  pk := ()
  sni := []
  ts := 0
  seq := 0
  sig := ()
  header := [72]
  proof := fabricatedPlaintext

theorem tooth_without_the_notary_a_fabricated_record_is_accepted :
    acceptsWithoutNotary fabricatedCaveat fabricatedTranscript = true ∧
      ¬SigForgery fabricationWorld ∧ ¬KeyHashCollision fabricationWorld ∧
      ¬RecordCollision fabricationPrims ∧ ¬ProofForgery fabricationPrims ∧
      ¬AeadForgery fabricationWorld ∧
      ¬∃ pt, fabricationWorld.sent fabricatedCaveat.sni fabricatedTranscript.ts
        fabricatedTranscript.record pt := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, _, h, _⟩
    exact Bool.false_ne_true h
  · rintro ⟨pk, hne, _⟩
    exact hne rfl
  · rintro ⟨r, r', hne, h⟩
    exact hne h
  · rintro ⟨st, π, hv, hno⟩
    exact hno ⟨π, π, rfl, of_decide_eq_true hv⟩
  · rintro ⟨_, _, _, _, _, _, h, _⟩
    exact h
  · rintro ⟨_, h⟩
    exact h

/-- With the notary, the same transcript is refused: nothing verifies under a key that never
signed. -/
theorem tooth_with_the_notary_the_fabricated_record_is_refused :
    accepts fabricatedCaveat fabricatedTranscript = false :=
  tooth_unsigned_refused _ _ rfl

end PanZk.Bushel.ZkTlsProvenance
