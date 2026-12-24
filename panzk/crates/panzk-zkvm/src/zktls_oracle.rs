//! zkTLS oracle caveats discharged by a single-proxy, bidirectional HTTP exchange proof.
//!
//! The notary registers the trusted proxy key, SNI hostname, freshness window, optional exact
//! request method/target commitment and response-record sequence, an optional request-body opening,
//! and a required response-body opening. A discharge carries both encrypted TLS records, the
//! proxy's `ML-DSA-44` signature over their raw wire digests, public header templates, and two
//! word-spine proofs. The request proof opens the exact `GET` or `POST` request line, enforces
//! `Host == SNI` ASCII-case-insensitively and an exact `Content-Length`, and can hide credential
//! values only behind printable-ASCII constraints. The response proof opens one framed `200 OK`
//! response and the attested body bytes.
//!
//! The host checks the notary tag over the complete two-record wire commitment before verifying
//! signatures or proofs. A legacy response-only receipt cannot discharge this caveat: the request
//! method/target is now computed from the encrypted request record's opening, not supplied as an
//! unverified proxy-observed label. The proxy still sees only ciphertext and one trusted proxy is
//! the provenance assumption; there is no multi-proxy quorum.
//! The formal statement is `PanZk.Bushel.ZkTlsProvenance`.
//!
//! The key-committed caveat ([`ZkTlsSessionOracleCaveat`]) removes both limits above. Its
//! discharge is a [`SessionHttpExchangeReceipt`]: the request and response records each open under
//! the key and nonce RFC 8446's key schedule derives, inside the proof, from one hidden handshake
//! secret bound to the opened `SHTS`, so there is no second key to search for in a
//! non-key-committing `ChaCha20-Poly1305` opening; and the wire is the word of `t` distinct members
//! of a pinned `(t, n)` deferred-decryption committee ([`panzk_zktls::threshold_notary`]), so the
//! client could not hold the server's key while the response was in flight unless `t` members
//! colluded. Its formal statement is `PanZk.Bushel.ZkTlsProvenance.Threshold`.
//!
//! The pqtlsn caveat ([`PqTlsnOracleCaveat`]) is discharged by pqtlsn's own receipt
//! (`pqtlsn-receipt/6`), checked by [`panzk_zktls::pqtlsn_receipt::verify_receipt`] under the
//! caveat's seat pins: the seats' ML-DSA-87 signatures on the statement, the server's key, the
//! request templates every seat checked and the record commitments. The caveat's terms are read
//! from the verified receipt: the request from its attested template, the response from the
//! plaintext opened under the `SATS_0` the receipt discloses (and a template's private slots from
//! the request opened under a disclosed `CATS_0`). That disclosure is temporary: the
//! witnessed-call proof (`PanZk.WitnessedCall.Statement`) replaces it.

use core::ops::Range;
use std::collections::BTreeMap;

use panzk_zktls::pqtlsn_receipt::pqtlsn_wire::statement::ENGINE_AUTHENTICATED;
use panzk_zktls::pqtlsn_receipt::pqtlsn_wire::template::Template;
use panzk_zktls::pqtlsn_https::NotarizedJsonCall;
use panzk_zktls::pqtlsn_receipt::{VerifiedReceipt, seat_pins_digest};
use panzk_zktls::{
    BinZkProfile, ExchangeWire, JsonPathSegment, NotarizedHttpExchangeReceipt, NotaryCommittee,
    ProxyProvenancePolicy, SessionHttpExchangeReceipt, ThresholdSessionPolicy, ZkTlsError,
    extract_json_path, request_commitment, tls13_record_aad, verify_notarized_http_exchange,
    verify_session_exchange,
};

use crate::bushel_host::{DischargeToken, Digest50, PrincipalId, digest50, discharge_message};

/// The public terms of an oracle caveat `(notary, caveat_id)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkTlsOracleCaveat {
    pub notary: PrincipalId,
    pub caveat_id: u64,
    /// The one trusted proxy's `ML-DSA-44` key hash.
    pub proxy_key_hash: Digest50,
    pub sni_hostname: Vec<u8>,
    pub min_timestamp: u64,
    pub max_timestamp: u64,
    /// Exact commitment of the request method/target opened from the encrypted request record.
    pub expected_request_commitment: Option<[u8; 32]>,
    pub expected_record_seq: Option<u64>,
    /// Optional offset and bytes opened from the request body. Both must be present or absent.
    pub request_slice_offset: Option<u64>,
    pub request_attested_slice: Option<Vec<u8>>,
    /// Required offset and bytes opened from the response body.
    pub slice_offset: u64,
    pub attested_slice: Vec<u8>,
    pub profile: BinZkProfile,
}

impl ZkTlsOracleCaveat {
    pub fn digest(&self) -> Digest50 {
        let profile: u8 = self.profile.id();
        let request_flag = [u8::from(self.expected_request_commitment.is_some())];
        let request = self.expected_request_commitment.unwrap_or([0u8; 32]);
        let seq_flag = [u8::from(self.expected_record_seq.is_some())];
        let seq = self.expected_record_seq.unwrap_or(0).to_le_bytes();
        let request_slice_flags = [
            u8::from(self.request_slice_offset.is_some()),
            u8::from(self.request_attested_slice.is_some()),
        ];
        let request_slice_offset = self.request_slice_offset.unwrap_or(0).to_le_bytes();
        let request_slice = self.request_attested_slice.as_deref().unwrap_or_default();
        digest50(
            b"bushel.authmesh.zktls_caveat.v4",
            &[
                &self.notary.to_le_bytes(),
                &self.caveat_id.to_le_bytes(),
                &self.proxy_key_hash,
                &self.sni_hostname,
                &self.min_timestamp.to_le_bytes(),
                &self.max_timestamp.to_le_bytes(),
                &request_flag,
                &request,
                &seq_flag,
                &seq,
                &request_slice_flags,
                &request_slice_offset,
                request_slice,
                &self.slice_offset.to_le_bytes(),
                &self.attested_slice,
                &[profile],
            ],
        )
    }

    pub fn provenance_policy(&self) -> ProxyProvenancePolicy {
        ProxyProvenancePolicy {
            proxy_key_hash: self.proxy_key_hash,
            sni_hostname: self.sni_hostname.clone(),
            min_timestamp: self.min_timestamp,
            max_timestamp: self.max_timestamp,
            expected_request_commitment: self.expected_request_commitment,
            expected_record_seq: self.expected_record_seq,
        }
    }

    /// Accept iff `transcript` is a notarized exchange under this caveat's terms whose response
    /// body holds [`Self::attested_slice`] at [`Self::slice_offset`] (and whose request body
    /// holds the request slice, when the caveat pins one). The notary's discharge tag is not
    /// part of this check ([`verify_zktls_discharge`]).
    pub fn verify_transcript(&self, transcript: &ZkTlsTranscript) -> Result<(), ZkTlsOracleError> {
        let response_offset = usize::try_from(self.slice_offset)
            .map_err(|_| ZkTlsOracleError::Proof(ZkTlsError::InvalidStatement("slice offset exceeds usize".into())))?;
        let request_opening = match (self.request_slice_offset, self.request_attested_slice.as_deref()) {
            (None, None) => None,
            (Some(offset), Some(bytes)) => {
                let offset = usize::try_from(offset).map_err(|_| {
                    ZkTlsOracleError::Proof(ZkTlsError::InvalidStatement("request slice offset exceeds usize".into()))
                })?;
                Some((offset, bytes))
            }
            _ => {
                return Err(ZkTlsOracleError::Proof(ZkTlsError::InvalidStatement(
                    "request body opening offset and bytes must be present together".into(),
                )));
            }
        };
        verify_notarized_http_exchange(
            &self.provenance_policy(),
            &transcript.request_nonce,
            &transcript.request_ciphertext,
            &transcript.request_tag,
            request_opening,
            &transcript.response_nonce,
            &transcript.response_ciphertext,
            &transcript.response_tag,
            response_offset,
            &self.attested_slice,
            self.profile,
            &transcript.notarized,
        )
        .map(|_| ())
        .map_err(ZkTlsOracleError::Proof)
    }
}

/// Both wire records and their bidirectional opening proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkTlsTranscript {
    pub request_nonce: [u8; 12],
    pub request_ciphertext: Vec<u8>,
    pub request_tag: [u8; 16],
    pub response_nonce: [u8; 12],
    pub response_ciphertext: Vec<u8>,
    pub response_tag: [u8; 16],
    pub notarized: NotarizedHttpExchangeReceipt,
}

impl ZkTlsTranscript {
    pub fn wire_commitment(&self) -> Result<Digest50, ZkTlsError> {
        let request_aad = tls13_record_aad(self.request_ciphertext.len())?;
        let response_aad = tls13_record_aad(self.response_ciphertext.len())?;
        Ok(self.notarized.attestation.transcript_digest(
            &self.request_nonce,
            &request_aad,
            &self.request_ciphertext,
            &self.request_tag,
            &self.response_nonce,
            &response_aad,
            &self.response_ciphertext,
            &self.response_tag,
        ))
    }
}

pub fn zktls_discharge_message(token: &DischargeToken, wire_commitment: &Digest50) -> Digest50 {
    digest50(b"bushel.authmesh.discharge.zktls.v3", &[&discharge_message(token), wire_commitment])
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkTlsOracleError {
    CaveatMismatch,
    BadNotaryTag,
    Proof(ZkTlsError),
}

pub fn verify_zktls_discharge(
    caveat: &ZkTlsOracleCaveat,
    token: &DischargeToken,
    tag: &[u8],
    transcript: &ZkTlsTranscript,
    verify_tag: impl FnOnce(PrincipalId, &[u8], &[u8]) -> bool,
) -> Result<(), ZkTlsOracleError> {
    if token.verifier != caveat.notary || token.caveat_id != caveat.caveat_id {
        return Err(ZkTlsOracleError::CaveatMismatch);
    }
    let commitment = transcript.wire_commitment().map_err(ZkTlsOracleError::Proof)?;
    if !verify_tag(caveat.notary, &zktls_discharge_message(token, &commitment), tag) {
        return Err(ZkTlsOracleError::BadNotaryTag);
    }
    caveat.verify_transcript(transcript)
}

/// One owned step of a caveat's JSON path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CaveatJsonSegment {
    Key(Vec<u8>),
    Index(u64),
}

/// A key-committed zkTLS oracle caveat: the response's JSON value at `json_path` must be exactly
/// `expected_value`, in an exchange a `(t, n)` committee attested and both of whose records open
/// under the session's handshake-derived keys. The exchange is always the session's first request
/// and response records: a threshold session is one exchange, so there is no sequence term to pin.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkTlsSessionOracleCaveat {
    pub notary: PrincipalId,
    pub caveat_id: u64,
    /// The pinned committee: its threshold and its members' key hashes in share order.
    pub committee: NotaryCommittee,
    pub sni_hostname: Vec<u8>,
    pub min_timestamp: u64,
    pub max_timestamp: u64,
    /// [`panzk_zktls::request_commitment`] of the opened request method and target, if pinned.
    pub expected_request_commitment: Option<[u8; 32]>,
    /// The request body range that must be shown, from the body's start, if pinned.
    pub request_body_reveal: Option<(u64, Vec<u8>)>,
    pub json_path: Vec<CaveatJsonSegment>,
    /// The exact bytes of the JSON value at the path: a string's body as written, or a number,
    /// literal, object or array.
    pub expected_value: Vec<u8>,
    pub profile: BinZkProfile,
}

/// Validate the local disclosure offset before quorum or record verification.
/// The two policies only borrow the requested bytes for comparison.
fn pinned_request_body(pin: Option<&(u64, Vec<u8>)>) -> Result<Option<(usize, &[u8])>, ZkTlsOracleError> {
    pin.map(|(offset, bytes)| {
        let at = usize::try_from(*offset).map_err(|_| {
            ZkTlsOracleError::Proof(ZkTlsError::InvalidStatement("a request body offset exceeds usize".into()))
        })?;
        Ok((at, bytes.as_slice()))
    }).transpose()
}

/// A caveat's JSON path as the parser takes it.
fn caveat_path(path: &[CaveatJsonSegment]) -> Result<Vec<JsonPathSegment<'_>>, ZkTlsError> {
    path.iter()
        .map(|segment| match segment {
            CaveatJsonSegment::Key(key) => Ok(JsonPathSegment::Key(key)),
            CaveatJsonSegment::Index(index) => usize::try_from(*index)
                .map(JsonPathSegment::Index)
                .map_err(|_| ZkTlsError::InvalidStatement("a JSON path index exceeds usize".into())),
        })
        .collect()
}

/// The canonical bytes of a list of DER trust anchors: each length-prefixed, in order.
pub(crate) fn anchors_bytes(anchors: &[Vec<u8>]) -> Vec<u8> {
    let mut out = (anchors.len() as u64).to_le_bytes().to_vec();
    for a in anchors {
        out.extend_from_slice(&(a.len() as u64).to_le_bytes());
        out.extend_from_slice(a);
    }
    out
}

/// The canonical bytes of a caveat's JSON path, as its digest commits to them.
fn caveat_path_bytes(path: &[CaveatJsonSegment]) -> Vec<u8> {
    let mut out = Vec::new();
    for segment in path {
        match segment {
            CaveatJsonSegment::Key(key) => {
                out.push(0u8);
                out.extend_from_slice(&(key.len() as u64).to_le_bytes());
                out.extend_from_slice(key);
            }
            CaveatJsonSegment::Index(index) => {
                out.push(1u8);
                out.extend_from_slice(&index.to_le_bytes());
            }
        }
    }
    out
}

fn flagged_u64(value: Option<u64>) -> [u8; 9] {
    let mut out = [0u8; 9];
    if let Some(v) = value {
        out[0] = 1;
        out[1..].copy_from_slice(&v.to_le_bytes());
    }
    out
}

impl ZkTlsSessionOracleCaveat {
    pub fn digest(&self) -> Digest50 {
        let profile: u8 = self.profile.id();
        let mut request = [0u8; 33];
        if let Some(commitment) = self.expected_request_commitment {
            request[0] = 1;
            request[1..].copy_from_slice(&commitment);
        }
        let body_offset = flagged_u64(self.request_body_reveal.as_ref().map(|(offset, _)| *offset));
        let body = self.request_body_reveal.as_ref().map(|(_, bytes)| bytes.as_slice()).unwrap_or_default();
        let path = caveat_path_bytes(&self.json_path);
        digest50(
            b"bushel.authmesh.zktls_session_caveat.v2",
            &[
                &self.notary.to_le_bytes(),
                &self.caveat_id.to_le_bytes(),
                &self.committee.digest(),
                &self.sni_hostname,
                &self.min_timestamp.to_le_bytes(),
                &self.max_timestamp.to_le_bytes(),
                &request,
                &body_offset,
                body,
                &path,
                &self.expected_value,
                &[profile],
            ],
        )
    }

    pub fn session_policy(&self) -> ThresholdSessionPolicy {
        ThresholdSessionPolicy {
            committee: self.committee.clone(),
            sni_hostname: self.sni_hostname.clone(),
            min_timestamp: self.min_timestamp,
            max_timestamp: self.max_timestamp,
            expected_request_commitment: self.expected_request_commitment,
        }
    }

    /// Accept iff `transcript` is an exchange under this caveat's terms whose response carries
    /// exactly [`Self::expected_value`] at [`Self::json_path`] and, when pinned, whose request
    /// shows exactly the pinned body range. The discharge tag is [`verify_zktls_session_discharge`]'s.
    pub fn verify_transcript(&self, transcript: &ZkTlsSessionTranscript) -> Result<(), ZkTlsOracleError> {
        let bad = |why: &str| ZkTlsOracleError::Proof(ZkTlsError::InvalidStatement(why.into()));
        let path = caveat_path(&self.json_path).map_err(ZkTlsOracleError::Proof)?;
        let pinned_body = pinned_request_body(self.request_body_reveal.as_ref())?;
        let claim = verify_session_exchange(&self.session_policy(), &transcript.wire, Some(&path), self.profile, &transcript.receipt)
            .map_err(ZkTlsOracleError::Proof)?;
        if claim.value.as_ref().map(|(value, _)| value) != Some(&self.expected_value) {
            return Err(bad("the JSON value at the path is not the caveat's"));
        }
        if let Some((offset, bytes)) = pinned_body
            && claim.request_body_reveal.as_ref().map(|(at, b)| (*at, b.as_slice())) != Some((offset, bytes))
        {
            return Err(bad("the request does not show the caveat's body range"));
        }
        Ok(())
    }
}

/// Both wire records and the key-committed, quorum-attested exchange proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkTlsSessionTranscript {
    pub wire: ExchangeWire,
    pub receipt: SessionHttpExchangeReceipt,
}

impl ZkTlsSessionTranscript {
    /// The quorum-signed transcript's digest; it fixes both records' wire digests.
    pub fn wire_commitment(&self) -> Digest50 {
        self.receipt.attestation.transcript.digest()
    }
}

/// A transcript carried by a [`crate::bushel_host::SignedDischarge`].
///
/// `Legacy` remains decodable for wire compatibility and for agent-tool evidence. `BushelHost`
/// accepts `Session` (for [`ZkTlsSessionOracleCaveat`]) and `PqTlsn` (for [`PqTlsnOracleCaveat`]):
/// the legacy free-key exchange cannot discharge a host grant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkTlsDischargeTranscript {
    Legacy(ZkTlsTranscript),
    Session(ZkTlsSessionTranscript),
    PqTlsn(PqTlsnOracleTranscript),
}

impl From<ZkTlsTranscript> for ZkTlsDischargeTranscript {
    fn from(transcript: ZkTlsTranscript) -> Self {
        Self::Legacy(transcript)
    }
}

impl From<ZkTlsSessionTranscript> for ZkTlsDischargeTranscript {
    fn from(transcript: ZkTlsSessionTranscript) -> Self {
        Self::Session(transcript)
    }
}

impl From<PqTlsnOracleTranscript> for ZkTlsDischargeTranscript {
    fn from(transcript: PqTlsnOracleTranscript) -> Self {
        Self::PqTlsn(transcript)
    }
}

pub fn zktls_session_discharge_message(token: &DischargeToken, wire_commitment: &Digest50) -> Digest50 {
    digest50(b"bushel.authmesh.discharge.zktls_session.v1", &[&discharge_message(token), wire_commitment])
}

/// [`verify_zktls_discharge`] for a key-committed caveat.
pub fn verify_zktls_session_discharge(
    caveat: &ZkTlsSessionOracleCaveat,
    token: &DischargeToken,
    tag: &[u8],
    transcript: &ZkTlsSessionTranscript,
    verify_tag: impl FnOnce(PrincipalId, &[u8], &[u8]) -> bool,
) -> Result<(), ZkTlsOracleError> {
    if token.verifier != caveat.notary || token.caveat_id != caveat.caveat_id {
        return Err(ZkTlsOracleError::CaveatMismatch);
    }
    if !verify_tag(caveat.notary, &zktls_session_discharge_message(token, &transcript.wire_commitment()), tag) {
        return Err(ZkTlsOracleError::BadNotaryTag);
    }
    caveat.verify_transcript(transcript)
}

/// A JSON request body a caveat pins whole: its literal bytes, and runs of NUL bytes that stand
/// for private string content of exactly that width. `slots` names the NUL runs in reading order;
/// runs that share an id hold the same bytes. Each slot byte is printable ASCII other than `"` and
/// `\`, so no slot can end its string or change the document's structure. Literal bytes, slot
/// widths, offsets and the equality pattern are public. Only placeholders, public literals and
/// slot ids belong in a suspended form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqTlsnJsonTemplate {
    pub body: Vec<u8>,
    pub slots: Vec<u16>,
}

impl PqTlsnJsonTemplate {
    pub(crate) fn bytes(&self) -> Vec<u8> {
        let mut w = crate::wire::WireWriter::new();
        w.usize(self.body.len());
        w.raw(&self.body);
        w.usize(self.slots.len());
        for &id in &self.slots {
            w.u16(id);
        }
        w.finish()
    }

    /// The NUL runs of the body, in reading order.
    fn runs(&self) -> Vec<Range<usize>> {
        let mut runs = Vec::new();
        let mut at = 0;
        for span in self.body.chunk_by(|a, b| (*a == 0) == (*b == 0)) {
            if span[0] == 0 {
                runs.push(at..at + span.len());
            }
            at += span.len();
        }
        runs
    }

    /// Accept iff the attested request is a `POST` whose body is exactly this template: every
    /// literal byte public and equal, every NUL a private byte of the attested template, the
    /// skeleton a JSON document whose private bytes lie inside string values, and, read from the
    /// request opened under the disclosed `CATS_0`, every slot's bytes of the admitted class and
    /// equal across a shared id.
    fn check(&self, request: &AttestedRequest<'_>, opened_body: Option<&[u8]>) -> Result<(), ZkTlsError> {
        let refuse = |why: &str| Err(ZkTlsError::Provenance(why.into()));
        if !request.method_and_target.starts_with(b"POST ") {
            return refuse("a JSON request template pins a POST");
        }
        let (body, private) = (request.body(), request.body_private());
        if body != self.body.as_slice() || private.iter().zip(&self.body).any(|(p, b)| *p != (*b == 0)) {
            return refuse("the request body is not the template, private exactly at its slots");
        }
        let hidden: Vec<bool> = self.body.iter().map(|b| *b == 0).collect();
        panzk_zktls::json::validate_template(&self.body, &hidden)?;
        let runs = self.runs();
        if runs.len() != self.slots.len() {
            return refuse("the template's slot ids do not name its NUL runs one for one");
        }
        let mut first: BTreeMap<u16, Range<usize>> = BTreeMap::new();
        for (run, id) in runs.iter().zip(&self.slots) {
            match first.get(id) {
                Some(earlier) if earlier.len() != run.len() => return refuse("a repeated slot changes width"),
                Some(_) => {}
                None => {
                    first.insert(*id, run.clone());
                }
            }
        }
        if runs.is_empty() {
            return Ok(());
        }
        let Some(opened) = opened_body.filter(|o| o.len() == self.body.len()) else {
            return refuse("the template's slots are read from the request opened under CATS_0, which the receipt does not disclose");
        };
        for (run, id) in runs.iter().zip(&self.slots) {
            let bytes = &opened[run.clone()];
            if !bytes.iter().all(|b| (0x20..=0x7E).contains(b) && *b != b'"' && *b != b'\\') {
                return refuse("a slot holds a byte outside printable ASCII without quote and backslash");
            }
            if bytes != &opened[first[id].clone()] {
                return refuse("slots that share an id hold different bytes");
            }
        }
        Ok(())
    }
}

/// The one request a receipt attests, split where its public structure puts it. pqtlsn's seats
/// checked the grammar (a public request line, public header structure, holes only inside header
/// values and the body, `Host` equal to the server name, an exact `Content-Length`); this is only
/// where the parts are.
struct AttestedRequest<'a> {
    method_and_target: &'a [u8],
    text: &'a [u8],
    private: Vec<bool>,
    body_offset: usize,
}

impl<'a> AttestedRequest<'a> {
    fn read(template: &'a Template) -> Result<Self, ZkTlsError> {
        let refuse = |why: &str| Err(ZkTlsError::Provenance(why.into()));
        let text = template.text.as_slice();
        let private: Vec<bool> = (0..text.len()).map(|i| template.private.iter().any(|r| r.contains(&i))).collect();
        let Some(line_end) = text.windows(2).position(|w| w == b"\r\n") else {
            return refuse("the attested request has no request line");
        };
        if private[..line_end].iter().any(|p| *p) {
            return refuse("the attested request line has a private byte");
        }
        let Some(method_and_target) = text[..line_end].strip_suffix(b" HTTP/1.1") else {
            return refuse("the attested request line is not HTTP/1.1");
        };
        let Some(head_end) = text.windows(4).position(|w| w == b"\r\n\r\n") else {
            return refuse("the attested request has no end of headers");
        };
        Ok(Self { method_and_target, text, private, body_offset: head_end + 4 })
    }

    fn body(&self) -> &'a [u8] {
        &self.text[self.body_offset..]
    }

    fn body_private(&self) -> &[bool] {
        &self.private[self.body_offset..]
    }
}

/// A Bushel oracle caveat discharged by a pqtlsn notarization of one HTTPS call.
///
/// The discharge carries a `pqtlsn-receipt/6` ([`PqTlsnOracleTranscript`]). It counts iff the
/// receipt verifies under [`Self::seat_pins`] (at least the statement's signed threshold of those
/// seats signed it), its certificate chain validates for the server at the statement's time to one
/// of [`Self::trust_anchors`], the session's key exchange is one of [`Self::allowed_groups`], its time is in
/// the window, the server is [`Self::sni_hostname`], the one attested request has the pinned
/// method and target (and shows the pinned body range, or is the pinned JSON body template, or,
/// when the caveat pins neither, has no body), and
/// the response is one framed `HTTP/1.1 200 OK` whose JSON body holds exactly
/// [`Self::expected_value`] at [`Self::json_path`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqTlsnOracleCaveat {
    pub notary: PrincipalId,
    pub caveat_id: u64,
    /// The notary seats: SHA3-256 of each seat's ML-DSA-87 key, in seat order
    /// ([`panzk_zktls::pqtlsn_receipt::seat_key_digest`]).
    pub seat_pins: Vec<[u8; 32]>,
    /// The TLS `NamedGroup` code points the session's key exchange may have used.
    pub allowed_groups: Vec<u16>,
    pub sni_hostname: Vec<u8>,
    /// The DER trust anchors the server's certificate chain must validate to
    /// ([`panzk_zktls::pqtlsn_receipt::verify_chain`]); the seats' own roots are not in the statement.
    pub trust_anchors: Vec<Vec<u8>>,
    pub min_timestamp: u64,
    pub max_timestamp: u64,
    /// [`panzk_zktls::request_commitment`] of the request's method and target, if pinned.
    pub expected_request_commitment: Option<[u8; 32]>,
    /// The request body range that must be public and equal, from the body's start, if pinned.
    pub request_body_reveal: Option<(u64, Vec<u8>)>,
    /// The whole request body, if pinned (excludes [`Self::request_body_reveal`]).
    pub request_template: Option<PqTlsnJsonTemplate>,
    /// Structural JSON path into the response body.
    pub json_path: Vec<CaveatJsonSegment>,
    /// Exact bytes of the JSON value at `json_path` (a string's body as written).
    pub expected_value: Vec<u8>,
    /// Whether the session must have run pqtlsn's authenticated engine.
    pub require_peek_resistant: bool,
}

impl PqTlsnOracleCaveat {
    /// Canonical 50-byte commitment to every term of this caveat.
    pub fn digest(&self) -> Digest50 {
        let mut request = [0u8; 33];
        if let Some(commitment) = self.expected_request_commitment {
            request[0] = 1;
            request[1..].copy_from_slice(&commitment);
        }
        let body_offset = flagged_u64(self.request_body_reveal.as_ref().map(|(offset, _)| *offset));
        let body = self.request_body_reveal.as_ref().map(|(_, bytes)| bytes.as_slice()).unwrap_or_default();
        let groups: Vec<u8> = self.allowed_groups.iter().flat_map(|g| g.to_le_bytes()).collect();
        let terms = digest50(
            b"bushel.authmesh.pqtlsn_caveat.v3",
            &[
                &self.notary.to_le_bytes(),
                &self.caveat_id.to_le_bytes(),
                &seat_pins_digest(&self.seat_pins),
                &groups,
                &self.sni_hostname,
                &anchors_bytes(&self.trust_anchors),
                &self.min_timestamp.to_le_bytes(),
                &self.max_timestamp.to_le_bytes(),
                &request,
                &body_offset,
                body,
                &caveat_path_bytes(&self.json_path),
                &self.expected_value,
                &[u8::from(self.require_peek_resistant)],
            ],
        );
        match &self.request_template {
            None => terms,
            Some(t) => digest50(b"bushel.authmesh.pqtlsn_caveat.json.v3", &[&terms, &t.bytes()]),
        }
    }

    /// Read `transcript`'s receipt with [`NotarizedJsonCall::read`] (verified under
    /// [`Self::seat_pins`], its chain validated to [`Self::trust_anchors`], its response one
    /// `200 OK` with a JSON body) and check every term against it; returns the verified receipt.
    pub fn verify_transcript_receipt(&self, transcript: &PqTlsnOracleTranscript) -> Result<VerifiedReceipt, ZkTlsOracleError> {
        let (verified, value) = self.answer(transcript)?;
        if value != self.expected_value {
            return Err(ZkTlsOracleError::Proof(ZkTlsError::InvalidStatement("the JSON value at the path is not the caveat's".into())));
        }
        Ok(verified)
    }

    /// Check every term but [`Self::expected_value`], and return the receipt with the value that it has at [`Self::json_path`].
    pub fn answer(&self, transcript: &PqTlsnOracleTranscript) -> Result<(VerifiedReceipt, Vec<u8>), ZkTlsOracleError> {
        let refuse = |e: ZkTlsError| Err(ZkTlsOracleError::Proof(e));
        if self.request_template.is_some() && self.request_body_reveal.is_some() {
            return refuse(ZkTlsError::InvalidStatement("a JSON request template excludes a separate body disclosure".into()));
        }
        let call = NotarizedJsonCall::read(&transcript.receipt, &self.seat_pins, &self.trust_anchors, b"")
            .map_err(ZkTlsOracleError::Proof)?;
        let v = &call.verified;
        let core = &v.statement.core;
        if !v.server_name.eq_ignore_ascii_case(&self.sni_hostname) {
            return refuse(ZkTlsError::Provenance("the notarized server is not the caveat's".into()));
        }
        if core.time_unix < self.min_timestamp || core.time_unix > self.max_timestamp {
            return refuse(ZkTlsError::Provenance("the session's time is outside the caveat's window".into()));
        }
        if !self.allowed_groups.contains(&core.group) {
            return refuse(ZkTlsError::Handshake("the session's key-exchange group is not one the caveat allows".into()));
        }
        if self.require_peek_resistant && v.statement.engine != ENGINE_AUTHENTICATED {
            return refuse(ZkTlsError::Provenance("the session did not run pqtlsn's authenticated engine".into()));
        }
        self.check_request(v).map_err(ZkTlsOracleError::Proof)?;
        let found = caveat_path(&self.json_path)
            .and_then(|path| extract_json_path(&call.body, &vec![false; call.body.len()], &path))
            .map_err(ZkTlsOracleError::Proof)?;
        let value = call.body[found.span].to_vec();
        Ok((call.verified, value))
    }

    /// Accept iff `transcript` satisfies [`Self::verify_transcript_receipt`].
    pub fn verify_transcript(&self, transcript: &PqTlsnOracleTranscript) -> Result<(), ZkTlsOracleError> {
        self.verify_transcript_receipt(transcript).map(|_| ())
    }

    /// The request terms, read from the one template every seat checked.
    fn check_request(&self, v: &VerifiedReceipt) -> Result<(), ZkTlsError> {
        let refuse = |why: &str| Err(ZkTlsError::Provenance(why.into()));
        let [template] = v.requests.as_slice() else {
            return refuse("the receipt does not attest exactly one request");
        };
        let request = AttestedRequest::read(template)?;
        if let Some(commitment) = self.expected_request_commitment
            && request_commitment(request.method_and_target) != commitment
        {
            return refuse("the request's method and target are not the caveat's");
        }
        if let Some((offset, bytes)) = &self.request_body_reveal {
            let shown = usize::try_from(*offset).ok().and_then(|at| Some(at..at.checked_add(bytes.len())?));
            let (body, private) = (request.body(), request.body_private());
            match shown {
                Some(r) if r.end <= body.len() && body[r.clone()] == bytes[..] && !private[r.clone()].contains(&true) => {}
                _ => return refuse("the request does not show the caveat's body range"),
            }
        }
        if let Some(t) = &self.request_template {
            let opened = v.request.as_ref().and_then(|o| o.plaintext.get(request.body_offset..));
            t.check(&request, opened)?;
        } else if self.request_body_reveal.is_none() && !request.body().is_empty() {
            return refuse("the request has a body and the caveat pins none of it");
        }
        Ok(())
    }

}

/// A pqtlsn notarization as a discharge carries it: the `pqtlsn-receipt/6` bytes as pqtlsn
/// serializes them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqTlsnOracleTranscript {
    pub receipt: Vec<u8>,
}

impl PqTlsnOracleTranscript {
    /// The 50-byte commitment the notary's discharge tag binds: the receipt's bytes, whole.
    pub fn wire_commitment(&self) -> Digest50 {
        digest50(b"bushel.authmesh.pqtlsn_receipt.v1", &[&self.receipt])
    }
}

/// Message signed by the caveat notary to discharge a [`PqTlsnOracleCaveat`] bound to `wire_commitment`.
pub fn pqtlsn_discharge_message(token: &DischargeToken, wire_commitment: &Digest50) -> Digest50 {
    digest50(b"bushel.authmesh.discharge.pqtlsn.v2", &[&discharge_message(token), wire_commitment])
}

/// Verify a Bushel discharge of a [`PqTlsnOracleCaveat`]: `(verifier, caveat_id)` match, the
/// notary's tag over [`pqtlsn_discharge_message`] verifies before the receipt is read, and the
/// receipt satisfies every term ([`PqTlsnOracleCaveat::verify_transcript`]).
pub fn verify_pqtlsn_discharge(
    caveat: &PqTlsnOracleCaveat,
    token: &DischargeToken,
    tag: &[u8],
    transcript: &PqTlsnOracleTranscript,
    verify_tag: impl FnOnce(PrincipalId, &[u8], &[u8]) -> bool,
) -> Result<(), ZkTlsOracleError> {
    if token.verifier != caveat.notary || token.caveat_id != caveat.caveat_id {
        return Err(ZkTlsOracleError::CaveatMismatch);
    }
    if !verify_tag(caveat.notary, &pqtlsn_discharge_message(token, &transcript.wire_commitment()), tag) {
        return Err(ZkTlsOracleError::BadNotaryTag);
    }
    caveat.verify_transcript(transcript)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::bushel_host::GrantScope;
    use dsig_field::rng::XofRng;
    use panzk_zktls::aead::chacha20_poly1305_encrypt;
    use panzk_zktls::{
        ProxyExchangeAttestation, prove_notarized_http_exchange, proxy_key_hash, request_commitment,
    };
    use dsig_mldsa::{MlDsaLevel, MlDsaSigningKey, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};

    pub(crate) const ATTESTED: &[u8] = b"\"price\":\"187.42\"";
    pub(crate) const FABRICATED: &[u8] = b"\"price\":\"987.42\"";
    pub(crate) const SNI: &[u8] = b"api.oracle.example";
    pub(crate) const REQUEST_PRICE: &[u8] = b"GET /v1/price";
    pub(crate) const REQUEST_ECHO: &[u8] = b"GET /echo";
    pub(crate) const NOW: u64 = 1_765_152_000;
    const RESPONSE_NONCE: [u8; 12] = *b"oracle_rec01";
    const REQUEST_NONCE: [u8; 12] = *b"oracle_req01";

    pub(crate) struct Proxy {
        pub(crate) public_key: Vec<u8>,
        signing_key: MlDsaSigningKey,
    }

    impl Proxy {
        pub(crate) fn new(seed: u8) -> Self {
            let (public_key, signing_key) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[seed; 32]);
            Self { public_key, signing_key }
        }

        pub(crate) fn caveat(
            &self,
            notary: PrincipalId,
            caveat_id: u64,
            slice_offset: usize,
            attested_slice: &[u8],
        ) -> ZkTlsOracleCaveat {
            ZkTlsOracleCaveat {
                notary,
                caveat_id,
                proxy_key_hash: proxy_key_hash(&self.public_key),
                sni_hostname: SNI.to_vec(),
                min_timestamp: NOW - 300,
                max_timestamp: NOW + 300,
                expected_request_commitment: Some(request_commitment(REQUEST_PRICE)),
                expected_record_seq: Some(2),
                request_slice_offset: None,
                request_attested_slice: None,
                slice_offset: slice_offset as u64,
                attested_slice: attested_slice.to_vec(),
                profile: BinZkProfile::Standard128,
            }
        }
    }

    #[derive(Clone)]
    struct WireRecord {
        nonce: [u8; 12],
        ciphertext: Vec<u8>,
        tag: [u8; 16],
    }

    fn encrypt_record(key: [u8; 32], nonce: [u8; 12], pt: &[u8]) -> WireRecord {
        let aad = tls13_record_aad(pt.len()).unwrap();
        let (ciphertext, tag) = chacha20_poly1305_encrypt(&key, &nonce, &aad, pt);
        WireRecord { nonce, ciphertext, tag }
    }

    fn attest_exchange(proxy: &Proxy, request: &WireRecord, response: &WireRecord) -> ProxyExchangeAttestation {
        let request_aad = tls13_record_aad(request.ciphertext.len()).unwrap();
        let response_aad = tls13_record_aad(response.ciphertext.len()).unwrap();
        ProxyExchangeAttestation::issue(
            &proxy.public_key,
            SNI,
            NOW,
            1,
            &request.nonce,
            &request_aad,
            &request.ciphertext,
            &request.tag,
            2,
            &response.nonce,
            &response_aad,
            &response.ciphertext,
            &response.tag,
            |m, c| ml_dsa_sign_deterministic(&proxy.signing_key, m, c),
        )
        .unwrap()
    }

    pub(crate) fn oracle_record(
        price: &str,
        extra_headers: &str,
        declared_length: Option<usize>,
        content_type: u8,
    ) -> (Vec<u8>, usize) {
        let lead = "{\"mint\":\"SOL\",";
        let body = format!("{lead}\"price\":\"{price}\",\"ts\":{NOW}}}");
        let length = declared_length.unwrap_or(body.len());
        let mut pt = format!(
            "HTTP/1.1 200 OK\r\nSet-Cookie: sid=sk_live_7f3a\r\n{extra_headers}Content-Length: {length}\r\n\r\n{body}"
        )
        .into_bytes();
        pt.push(content_type);
        (pt, lead.len())
    }

    fn transcript_for_request(
        proxy: &Proxy,
        key: [u8; 32],
        pt: &[u8],
        slice_at: usize,
        request: &[u8],
    ) -> ZkTlsTranscript {
        let request_pt = format!(
            "{} HTTP/1.1\r\nHost: {}\r\nContent-Length: 0\r\n\r\n",
            String::from_utf8_lossy(request),
            String::from_utf8_lossy(SNI)
        )
        .into_bytes();
        let mut request_pt = request_pt;
        request_pt.push(0x17);
        let request_wire = encrypt_record([0x34; 32], REQUEST_NONCE, &request_pt);
        let response_wire = encrypt_record(key, RESPONSE_NONCE, pt);
        let notarized = prove_notarized_http_exchange(
            &[0x34; 32],
            &request_wire.nonce,
            &request_wire.ciphertext,
            &request_wire.tag,
            &request_pt,
            &[],
            None,
            &key,
            &response_wire.nonce,
            &response_wire.ciphertext,
            &response_wire.tag,
            pt,
            slice_at..slice_at + ATTESTED.len(),
            &attest_exchange(proxy, &request_wire, &response_wire),
            BinZkProfile::Standard128,
            &mut XofRng::from_seed([0x71; 32]),
        )
        .unwrap();
        ZkTlsTranscript {
            request_nonce: request_wire.nonce,
            request_ciphertext: request_wire.ciphertext,
            request_tag: request_wire.tag,
            response_nonce: response_wire.nonce,
            response_ciphertext: response_wire.ciphertext,
            response_tag: response_wire.tag,
            notarized,
        }
    }

    pub(crate) fn transcript(proxy: &Proxy, key: [u8; 32], pt: &[u8], slice_at: usize) -> ZkTlsTranscript {
        transcript_for_request(proxy, key, pt, slice_at, REQUEST_PRICE)
    }

    pub(crate) fn attested_with_borrowed_proof(
        proxy: &Proxy,
        key: [u8; 32],
        pt: &[u8],
        proof_of: &ZkTlsTranscript,
    ) -> ZkTlsTranscript {
        let response_wire = encrypt_record(key, RESPONSE_NONCE, pt);
        let request_wire = WireRecord {
            nonce: proof_of.request_nonce,
            ciphertext: proof_of.request_ciphertext.clone(),
            tag: proof_of.request_tag,
        };
        let body_offset = pt.windows(4).position(|w| w == b"\r\n\r\n").unwrap() + 4;
        let notarized = NotarizedHttpExchangeReceipt {
            attestation: attest_exchange(proxy, &request_wire, &response_wire),
            request_header_window: proof_of.notarized.request_header_window.clone(),
            request_redacted_values: proof_of.notarized.request_redacted_values.clone(),
            response_header_window: pt[..body_offset].to_vec(),
            request_receipt: proof_of.notarized.request_receipt.clone(),
            response_receipt: proof_of.notarized.response_receipt.clone(),
        };
        ZkTlsTranscript {
            request_nonce: proof_of.request_nonce,
            request_ciphertext: proof_of.request_ciphertext.clone(),
            request_tag: proof_of.request_tag,
            response_nonce: response_wire.nonce,
            response_ciphertext: response_wire.ciphertext,
            response_tag: response_wire.tag,
            notarized,
        }
    }

    #[test]
    fn a_discharge_counts_only_for_a_notarized_bidirectional_exchange() {
        const NOTARY: PrincipalId = 9;
        let proxy = Proxy::new(0x11);
        let (pt, at) = oracle_record("187.42", "", None, 0x17);
        let caveat = proxy.caveat(NOTARY, 77, at, ATTESTED);
        let token = DischargeToken {
            verifier: NOTARY,
            caveat_id: 77,
            subject: 2,
            target_scope: GrantScope::Object(5, dregg_authmesh::ObjectName::index(1)),
            discharge_nonce: 1,
            call_bind: None,
            expiry_era: 9,
        };
        let vouched = |who: PrincipalId, message: &[u8], tag: &[u8]| who == NOTARY && message == tag;
        let tag_for = |t: &ZkTlsTranscript| zktls_discharge_message(&token, &t.wire_commitment().unwrap()).to_vec();
        let check = |caveat: &ZkTlsOracleCaveat, t: &ZkTlsTranscript| {
            verify_zktls_discharge(caveat, &token, &tag_for(t), t, vouched)
        };
        let no_provenance = |r: Result<(), ZkTlsOracleError>| {
            matches!(r, Err(ZkTlsOracleError::Proof(ZkTlsError::Provenance(_))))
        };
        let bad_framing = |r: Result<(), ZkTlsOracleError>| {
            matches!(r, Err(ZkTlsOracleError::Proof(ZkTlsError::Framing(_))))
        };
        let bad_proof = |r: Result<(), ZkTlsOracleError>| {
            matches!(r, Err(ZkTlsOracleError::Proof(ZkTlsError::Spine(_))))
        };

        let t = transcript(&proxy, [0x44; 32], &pt, at);
        assert_eq!(check(&caveat, &t), Ok(()));
        assert!(no_provenance(check(
            &ZkTlsOracleCaveat { expected_record_seq: Some(3), ..caveat.clone() },
            &t
        )));

        let echo = transcript_for_request(&proxy, [0x44; 32], &pt, at, REQUEST_ECHO);
        assert!(no_provenance(check(&caveat, &echo)));
        let echo_caveat = ZkTlsOracleCaveat {
            expected_request_commitment: Some(request_commitment(REQUEST_ECHO)),
            ..caveat.clone()
        };
        assert_eq!(check(&echo_caveat, &echo), Ok(()));

        let plain = discharge_message(&token).to_vec();
        assert_eq!(
            verify_zktls_discharge(&caveat, &token, &plain, &t, vouched),
            Err(ZkTlsOracleError::BadNotaryTag)
        );
        let mut other_ct = t.clone();
        other_ct.response_ciphertext[at] ^= 1;
        assert_eq!(
            verify_zktls_discharge(&caveat, &token, &tag_for(&t), &other_ct, vouched),
            Err(ZkTlsOracleError::BadNotaryTag)
        );

        let own_proxy = Proxy::new(0x99);
        let (forged_pt, forged_at) = oracle_record("987.42", "", None, 0x17);
        let forged = transcript(&own_proxy, [0x66; 32], &forged_pt, forged_at);
        let dearer = proxy.caveat(NOTARY, 77, forged_at, FABRICATED);
        assert_eq!(check(&own_proxy.caveat(NOTARY, 77, forged_at, FABRICATED), &forged), Ok(()));
        assert!(no_provenance(check(&dearer, &forged)));
        let mut transplanted = forged.clone();
        transplanted.notarized.attestation = t.notarized.attestation.clone();
        assert!(no_provenance(check(&dearer, &transplanted)));
        assert!(no_provenance(check(
            &ZkTlsOracleCaveat { max_timestamp: NOW - 1, ..caveat.clone() },
            &t
        )));
        assert!(no_provenance(check(
            &ZkTlsOracleCaveat { min_timestamp: NOW + 1, ..caveat.clone() },
            &t
        )));
        assert!(no_provenance(check(
            &ZkTlsOracleCaveat { sni_hostname: b"evil.example".to_vec(), ..caveat.clone() },
            &t
        )));

        let (chunked, _) = oracle_record("187.42", "Transfer-Encoding: chunked\r\n", None, 0x17);
        assert!(bad_framing(check(
            &caveat,
            &attested_with_borrowed_proof(&proxy, [0x44; 32], &chunked, &t)
        )));
        let (short, _) = oracle_record("187.42", "", Some(20), 0x17);
        assert!(bad_framing(check(
            &caveat,
            &attested_with_borrowed_proof(&proxy, [0x44; 32], &short, &t)
        )));
        let (handshake, _) = oracle_record("187.42", "", None, 0x16);
        assert!(bad_proof(check(
            &caveat,
            &attested_with_borrowed_proof(&proxy, [0x44; 32], &handshake, &t)
        )));

        assert!(bad_proof(check(&proxy.caveat(NOTARY, 77, at, FABRICATED), &t)));
        assert!(bad_proof(check(&proxy.caveat(NOTARY, 77, at + 1, ATTESTED), &t)));
        assert!(bad_proof(check(
            &ZkTlsOracleCaveat { profile: BinZkProfile::Everyday80, ..caveat.clone() },
            &t
        )));
        let other_token = DischargeToken { caveat_id: 78, ..token };
        assert_eq!(
            verify_zktls_discharge(&caveat, &other_token, &tag_for(&t), &t, vouched),
            Err(ZkTlsOracleError::CaveatMismatch)
        );
    }

    #[test]
    fn request_body_terms_must_be_present_together_and_change_the_caveat_digest() {
        let proxy = Proxy::new(0x11);
        let caveat = proxy.caveat(9, 77, 0, ATTESTED);
        let with_body = ZkTlsOracleCaveat {
            request_slice_offset: Some(0),
            request_attested_slice: Some(b"{}".to_vec()),
            ..caveat.clone()
        };
        assert_ne!(with_body.digest(), caveat.digest());
        let mismatched = ZkTlsOracleCaveat { request_attested_slice: None, ..with_body };
        let token = DischargeToken {
            verifier: 9,
            caveat_id: 77,
            subject: 2,
            target_scope: GrantScope::Object(5, dregg_authmesh::ObjectName::index(1)),
            discharge_nonce: 1,
            call_bind: None,
            expiry_era: 9,
        };
        let (pt, at) = oracle_record("187.42", "", None, 0x17);
        let transcript = transcript(&proxy, [0x44; 32], &pt, at);
        let tag = zktls_discharge_message(&token, &transcript.wire_commitment().unwrap()).to_vec();
        let result = verify_zktls_discharge(
            &mismatched,
            &token,
            &tag,
            &transcript,
            |who, message, tag| who == 9 && message == tag,
        );
        assert!(matches!(result, Err(ZkTlsOracleError::Proof(ZkTlsError::InvalidStatement(_)))));
    }

    pub(crate) mod session {
        use super::*;
        use dsig_realcrypto::sha256::{hmac_sha256, sha256};
        use panzk_zktls::key_schedule::{
            application_traffic_secret, hkdf_expand_label, record_nonce, server_handshake_traffic_secret,
            traffic_key_and_iv,
        };
        use panzk_zktls::{
            NotaryObservation, SessionRequestOpening, SessionResponseOpening, ThresholdNotary,
            ThresholdSessionAttestation, Tls13Direction, WireRecord, prove_session_exchange, reconstruct_handshake_secret,
            reshare_handshake_secret,
        };

        const HANDSHAKE_SECRET: [u8; 32] = [0x42; 32];
        pub(crate) const REQUEST_METHOD_TARGET: &[u8] = b"POST /v1/quote";
        pub(crate) const POST_BODY: &[u8] = b"{\"mint\":\"SOL\",\"side\":\"bid\"}";
        pub(crate) const BEARER: &[u8] = b"Bearer sk_live_9c1d";
        const RESPONSE: &[u8] = b"HTTP/1.1 200 OK\r\nContent-Length: 35\r\n\r\n{\"mint\":\"SOL\",\"price_e6\":187420000}";

        fn request() -> Vec<u8> {
            let mut out = format!(
                "{} HTTP/1.1\r\nHost: {}\r\nAuthorization: {}\r\nContent-Length: {}\r\n\r\n",
                String::from_utf8_lossy(REQUEST_METHOD_TARGET),
                String::from_utf8_lossy(SNI),
                String::from_utf8_lossy(BEARER),
                POST_BODY.len(),
            )
            .into_bytes();
            out.extend_from_slice(POST_BODY);
            out
        }

        fn msg(ty: u8, body: &[u8]) -> Vec<u8> {
            let mut m = vec![ty, (body.len() >> 16) as u8, (body.len() >> 8) as u8, body.len() as u8];
            m.extend_from_slice(body);
            m
        }

        fn seal(secret: &[u8; 32], seq: u64, inner: &[u8]) -> WireRecord {
            let (key, iv) = traffic_key_and_iv(secret);
            let aad = tls13_record_aad(inner.len()).unwrap();
            let (ciphertext, tag) = chacha20_poly1305_encrypt(&key, &record_nonce(&iv, seq), &aad, inner);
            WireRecord { ciphertext, tag }
        }

        fn with_content_type(bytes: &[u8]) -> Vec<u8> {
            let mut out = bytes.to_vec();
            out.push(0x17);
            out
        }

        /// The wire of one session (`ClientHello`, `ServerHello`, the server flight under `SHTS`,
        /// one request and one response record) and its `SHTS`.
        fn session() -> (NotaryObservation, [u8; 32]) {
            let mut name = vec![0u8, 0, SNI.len() as u8];
            name.extend_from_slice(SNI);
            let mut ext = vec![0, 0, 0, (name.len() + 2) as u8, 0, name.len() as u8];
            ext.extend_from_slice(&name);
            let mut ch = vec![3, 3];
            ch.extend_from_slice(&[0x11; 32]);
            ch.extend_from_slice(&[0, 0, 2, 0x13, 0x03, 1, 0, 0, ext.len() as u8]);
            ch.extend_from_slice(&ext);
            let client_hello = msg(1, &ch);
            let mut sh = vec![3, 3];
            sh.extend_from_slice(&[0x22; 32]);
            sh.extend_from_slice(&[0, 0x13, 0x03, 0, 0, 6, 0, 43, 0, 2, 3, 4]);
            let server_hello = msg(2, &sh);
            let shts = server_handshake_traffic_secret(&HANDSHAKE_SECRET, &sha256(&[client_hello.clone(), server_hello.clone()].concat()));
            let mut plain = msg(8, &[0, 0]);
            plain.extend_from_slice(&panzk_zktls::key_schedule::test_server::certificate_messages(
                &[client_hello.as_slice(), server_hello.as_slice(), plain.as_slice()].concat(),
            ));
            let mut transcript = [client_hello.clone(), server_hello.clone()].concat();
            transcript.extend_from_slice(&plain);
            let finished_key = hkdf_expand_label(&shts, b"finished", b"", 32);
            plain.extend_from_slice(&msg(20, &hmac_sha256(&finished_key, &sha256(&transcript))));
            transcript.extend_from_slice(&plain[plain.len() - 36..]);
            let handshake_hash = sha256(&transcript);
            plain.push(0x16);
            let cats = application_traffic_secret(&HANDSHAKE_SECRET, Tls13Direction::Client, &handshake_hash);
            let sats = application_traffic_secret(&HANDSHAKE_SECRET, Tls13Direction::Server, &handshake_hash);
            let request = request();
            let wire = ExchangeWire {
                request_seq: 0,
                request: seal(&cats, 0, &with_content_type(&request)),
                response_seq: 0,
                response: seal(&sats, 0, &with_content_type(RESPONSE)),
            };
            (NotaryObservation { client_hello, server_hello, flight: vec![seal(&shts, 0, &plain)], wire }, shts)
        }

        /// A `(t, n)` committee relays one redacted-Authorization POST, `t` members sign and
        /// release, and the client proves the exchange under the reconstructed handshake secret.
        pub(crate) fn discharge(
            notary: PrincipalId,
            caveat_id: u64,
            t: usize,
            n: usize,
        ) -> (ZkTlsSessionOracleCaveat, ZkTlsSessionTranscript) {
            let (observation, shts) = session();
            let keys: Vec<_> = (0..n).map(|i| ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[0x60 + i as u8; 32])).collect();
            let committee = NotaryCommittee::new(t, keys.iter().map(|(pk, _)| proxy_key_hash(pk)).collect()).unwrap();
            // The seats' XOR shares of this fixture's handshake secret, as the dealerless handshake
            // leaves them, reshared to the committee with no dealer.
            let mut seat_rngs: Vec<XofRng> = (0..n).map(|i| XofRng::from_seed([0x5E ^ i as u8; 32])).collect();
            let mut xor_shares = vec![HANDSHAKE_SECRET];
            for rng in &mut seat_rngs[1..] {
                let mut share = [0u8; 32];
                rng.fill(&mut share);
                for (first, s) in xor_shares[0].iter_mut().zip(share) {
                    *first ^= s;
                }
                xor_shares.push(share);
            }
            let dealing = reshare_handshake_secret(&xor_shares, &committee, &mut seat_rngs).unwrap();
            let mut members: Vec<ThresholdNotary> =
                keys.iter().zip(&dealing.shares).map(|((pk, _), share)| ThresholdNotary::new(pk.clone(), share.clone())).collect();
            let certificates = panzk_zktls::key_schedule::test_server::pin_policy();
            let signatures: Vec<_> = (0..t)
                .map(|i| {
                    members[i]
                        .sign_exchange(&committee, &dealing.commitments, &observation, &shts, NOW, NOW, 30, &certificates, |m, c| {
                            ml_dsa_sign_deterministic(&keys[i].1, m, c)
                        })
                        .unwrap()
                })
                .collect();
            let transcript = members[0].signed_transcript().unwrap().clone();
            let attestation = ThresholdSessionAttestation::assemble(transcript, signatures);
            let releases: Vec<_> = (0..t)
                .map(|i| members[i].release_share(&committee, &attestation, |m, c| ml_dsa_sign_deterministic(&keys[i].1, m, c)).unwrap())
                .collect();
            let secret = reconstruct_handshake_secret(&committee, &attestation.transcript, &releases).unwrap().handshake_secret;
            let request_pt = with_content_type(&request());
            let response_pt = with_content_type(RESPONSE);
            let bearer_at = request_pt.windows(BEARER.len()).position(|w| w == BEARER).unwrap();
            let hidden_request = [bearer_at..bearer_at + BEARER.len()];
            let receipt = prove_session_exchange(
                &secret,
                &committee,
                &observation.wire,
                &attestation,
                &SessionRequestOpening {
                    inner_plaintext: &request_pt,
                    hidden_header_values: &hidden_request,
                    body_reveal: Some(0..POST_BODY.len()),
                },
                &SessionResponseOpening { inner_plaintext: &response_pt, hidden_header_values: &[], hidden_json_strings: &[] },
                Some(&[JsonPathSegment::Key(b"price_e6")][..]),
                BinZkProfile::Standard128,
                &mut XofRng::from_seed([0x72; 32]),
            )
            .unwrap();
            assert!(!receipt.request_header_template.windows(BEARER.len()).any(|w| w == BEARER));
            let caveat = ZkTlsSessionOracleCaveat {
                notary,
                caveat_id,
                committee,
                sni_hostname: SNI.to_vec(),
                min_timestamp: NOW - 300,
                max_timestamp: NOW + 300,
                expected_request_commitment: Some(request_commitment(REQUEST_METHOD_TARGET)),
                request_body_reveal: Some((0, POST_BODY.to_vec())),
                json_path: vec![CaveatJsonSegment::Key(b"price_e6".to_vec())],
                expected_value: b"187420000".to_vec(),
                profile: BinZkProfile::Standard128,
            };
            (caveat, ZkTlsSessionTranscript { wire: observation.wire, receipt })
        }

        #[test]
        fn a_session_discharge_counts_only_for_a_quorum_attested_key_committed_exchange() {
            const NOTARY: PrincipalId = 9;
            let (caveat, transcript) = discharge(NOTARY, 78, 2, 3);
            let committee = caveat.committee.clone();
            let token = DischargeToken {
                verifier: NOTARY,
                caveat_id: 78,
                subject: 2,
                target_scope: GrantScope::Object(5, dregg_authmesh::ObjectName::index(1)),
                discharge_nonce: 1,
                call_bind: None,
                expiry_era: 9,
            };
            let vouched = |who: PrincipalId, message: &[u8], tag: &[u8]| who == NOTARY && message == tag;
            let tag = zktls_session_discharge_message(&token, &transcript.wire_commitment()).to_vec();
            let check = |caveat: &ZkTlsSessionOracleCaveat, t: &ZkTlsSessionTranscript| {
                verify_zktls_session_discharge(caveat, &token, &tag, t, vouched)
            };
            assert_eq!(check(&caveat, &transcript), Ok(()));

            // Another value, another request, a stricter committee, another caveat, a bare tag.
            let dearer = ZkTlsSessionOracleCaveat { expected_value: b"987420000".to_vec(), ..caveat.clone() };
            assert!(matches!(check(&dearer, &transcript), Err(ZkTlsOracleError::Proof(ZkTlsError::InvalidStatement(_)))));
            let echo = ZkTlsSessionOracleCaveat { expected_request_commitment: Some(request_commitment(REQUEST_ECHO)), ..caveat.clone() };
            assert!(matches!(check(&echo, &transcript), Err(ZkTlsOracleError::Proof(ZkTlsError::Provenance(_)))));
            let strict = ZkTlsSessionOracleCaveat {
                committee: NotaryCommittee::new(3, committee.member_key_hashes().to_vec()).unwrap(),
                ..caveat.clone()
            };
            assert!(matches!(check(&strict, &transcript), Err(ZkTlsOracleError::Proof(ZkTlsError::Provenance(_)))));
            assert_ne!(strict.digest(), caveat.digest());
            let other = ZkTlsSessionOracleCaveat { caveat_id: 79, ..caveat.clone() };
            assert_eq!(check(&other, &transcript), Err(ZkTlsOracleError::CaveatMismatch));
            assert_eq!(
                verify_zktls_session_discharge(&caveat, &token, &discharge_message(&token), &transcript, vouched),
                Err(ZkTlsOracleError::BadNotaryTag)
            );
            // A response record that is not the one the quorum signed.
            let mut bent = transcript.clone();
            bent.wire.response.ciphertext[0] ^= 1;
            assert!(matches!(check(&caveat, &bent), Err(ZkTlsOracleError::Proof(ZkTlsError::Provenance(_)))));
            // One signature short of the threshold.
            let mut short = transcript.clone();
            short.receipt.attestation.signatures.pop();
            assert!(matches!(check(&caveat, &short), Err(ZkTlsOracleError::Proof(ZkTlsError::Provenance(_)))));
        }
    }

    pub(crate) mod pqtlsn {
        use super::*;
        use panzk_zktls::pqtlsn_receipt::pqtlsn_wire::receipt::Receipt;
        use panzk_zktls::pqtlsn_receipt::{seat_key_digest, seat_key_pair, verify_receipt};

        /// `GET /v1/price` to `api.oracle.example` with the `Authorization` value private, answered
        /// `200 OK` with `{"mint":"SOL","price":"187.42","ts":1765152000}`; `SATS_0` disclosed.
        const PRICE: &[u8] = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../panzk-zktls/tests/fixtures/pqtlsn/zktls-oracle-price.pqtlsn"
        ));
        /// `POST /v1/quote` to `api.oracle.example` with the `Authorization` value and the body's
        /// `side` value private, answered `200 OK` with
        /// `{"account":"private-user@oracle.example","quote":{"mint":"SOL","price_e6":187420000}}`;
        /// `SATS_0` and `CATS_0` disclosed.
        const QUOTE: &[u8] = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../panzk-zktls/tests/fixtures/pqtlsn/zktls-oracle-quote.pqtlsn"
        ));
        /// The pins a verifier holds for each fixture's seats (a `Mode::Quorum { seats: 3,
        /// threshold: 2 }` session's own keys): SHA3-256 of each ML-DSA-87 key, one per line.
        const PRICE_PINS: &str = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../panzk-zktls/tests/fixtures/pqtlsn/zktls-oracle-price.pins.hex"
        ));
        const QUOTE_PINS: &str = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../panzk-zktls/tests/fixtures/pqtlsn/zktls-oracle-quote.pins.hex"
        ));
        /// The test server's root, the one trust anchor each fixture's chain validates to.
        const PRICE_ROOT: &[u8] = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../panzk-zktls/tests/fixtures/pqtlsn/zktls-oracle-price.root.der"
        ));
        const QUOTE_ROOT: &[u8] = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../panzk-zktls/tests/fixtures/pqtlsn/zktls-oracle-quote.root.der"
        ));
        const QUOTE_TARGET: &[u8] = b"POST /v1/quote";
        const QUOTE_BODY_LEAD: &[u8] = b"{\"mint\":\"SOL\",";
        const QUOTE_BODY: &[u8] = b"{\"mint\":\"SOL\",\"side\":\"bid\"}";

        /// Seat pins from a fixture's `pins.hex`, one per line.
        pub(crate) fn pins(hex: &str) -> Vec<[u8; 32]> {
            hex.lines()
                .filter(|l| !l.trim().is_empty())
                .map(|l| {
                    let l = l.trim().as_bytes();
                    assert_eq!(l.len(), 64, "a seat pin is 32 hex bytes");
                    core::array::from_fn(|i| u8::from_str_radix(core::str::from_utf8(&l[2 * i..2 * i + 2]).unwrap(), 16).unwrap())
                })
                .collect()
        }

        fn fixture_pins(receipt: &[u8]) -> Vec<[u8; 32]> {
            pins(if receipt == PRICE { PRICE_PINS } else { QUOTE_PINS })
        }

        fn fixture(receipt: &[u8]) -> VerifiedReceipt {
            verify_receipt(receipt, &fixture_pins(receipt)).unwrap()
        }

        /// `t` with its receipt changed by `f` and serialized again.
        pub(crate) fn changed(t: &PqTlsnOracleTranscript, f: impl FnOnce(&mut Receipt)) -> PqTlsnOracleTranscript {
            let mut receipt = Receipt::from_bytes(&t.receipt).unwrap();
            f(&mut receipt);
            PqTlsnOracleTranscript { receipt: receipt.to_bytes() }
        }

        pub(crate) fn quote_pins() -> Vec<[u8; 32]> {
            fixture_pins(QUOTE)
        }

        /// The quote request's body with its private `side` value as one slot.
        pub(crate) fn quote_template() -> PqTlsnJsonTemplate {
            PqTlsnJsonTemplate { body: b"{\"mint\":\"SOL\",\"side\":\"\0\0\0\"}".to_vec(), slots: vec![0] }
        }

        /// The terms the quote fixture satisfies under `seat_pins`, with the body pinned by
        /// `request_template` or, without one, its public lead shown.
        pub(crate) fn quote_terms(
            notary: PrincipalId,
            caveat_id: u64,
            seat_pins: Vec<[u8; 32]>,
            request_template: Option<PqTlsnJsonTemplate>,
        ) -> PqTlsnOracleCaveat {
            let v = fixture(QUOTE);
            PqTlsnOracleCaveat {
                notary,
                caveat_id,
                seat_pins,
                allowed_groups: vec![v.statement.core.group],
                sni_hostname: SNI.to_vec(),
                trust_anchors: vec![QUOTE_ROOT.to_vec()],
                min_timestamp: v.statement.core.time_unix - 300,
                max_timestamp: v.statement.core.time_unix + 300,
                expected_request_commitment: Some(request_commitment(QUOTE_TARGET)),
                request_body_reveal: request_template.is_none().then(|| (0, QUOTE_BODY_LEAD.to_vec())),
                request_template,
                json_path: vec![CaveatJsonSegment::Key(b"quote".to_vec()), CaveatJsonSegment::Key(b"price_e6".to_vec())],
                expected_value: b"187420000".to_vec(),
                require_peek_resistant: true,
            }
        }

        /// The quote fixture as a discharge, and the templated caveat it satisfies.
        pub(crate) fn discharge_pqtlsn(notary: PrincipalId, caveat_id: u64) -> (PqTlsnOracleCaveat, PqTlsnOracleTranscript) {
            (quote_terms(notary, caveat_id, quote_pins(), Some(quote_template())), PqTlsnOracleTranscript { receipt: QUOTE.to_vec() })
        }

        fn price_terms(notary: PrincipalId, caveat_id: u64) -> PqTlsnOracleCaveat {
            let v = fixture(PRICE);
            PqTlsnOracleCaveat {
                notary,
                caveat_id,
                seat_pins: fixture_pins(PRICE),
                allowed_groups: vec![v.statement.core.group],
                sni_hostname: SNI.to_vec(),
                trust_anchors: vec![PRICE_ROOT.to_vec()],
                min_timestamp: v.statement.core.time_unix - 300,
                max_timestamp: v.statement.core.time_unix + 300,
                expected_request_commitment: Some(request_commitment(REQUEST_PRICE)),
                request_body_reveal: None,
                request_template: None,
                json_path: vec![CaveatJsonSegment::Key(b"price".to_vec())],
                expected_value: b"187.42".to_vec(),
                require_peek_resistant: true,
            }
        }

        /// The price fixture as a call that an agent of SolanaSquared asks for, and the receipt of a session with the context that `made_for` gives for the call's digest: the
        /// recorded session's statement with that context, signed by three seats of the test's own.
        pub(crate) fn price_call(made_for: impl FnOnce(&Digest50) -> [u8; 32]) -> (crate::solana_squared::agent::call::Call, Vec<u8>) {
            use panzk_zktls::pqtlsn_receipt::pqtlsn_wire::{receipt::SeatSignature, statement::{Statement, head_of}};
            use panzk_zktls::pqtlsn_receipt::{seat_pins_digest, seat_sign};
            let seats = [1, 2, 3].map(|n| seat_key_pair(&[n; 32]));
            let seat_pins: Vec<_> = seats.iter().map(|(public, _)| seat_key_digest(public)).collect();
            let call = crate::solana_squared::agent::call::Call(PqTlsnOracleCaveat { expected_value: vec![], seat_pins, ..price_terms(9, 1) });
            let made = changed(&PqTlsnOracleTranscript { receipt: PRICE.to_vec() }, |r| {
                let end = head_of(&r.signed_message).unwrap().len();
                let Ok(Statement::Shared(mut st)) = Statement::from_bytes(&r.signed_message[..end]) else { panic!("the fixture's statement") };
                (st.core.context, st.core.seat_keys) = (made_for(&call.digest()), seat_pins_digest(&call.0.seat_pins));
                let signed = Statement::Shared(st).to_bytes().to_vec();
                r.signatures = seats.iter().enumerate().map(|(seat, (public, secret))| SeatSignature { seat, signature: seat_sign(seat, public, secret, &signed).unwrap().signature }).collect();
                r.seat_keys = seats.iter().map(|(public, _)| public.clone()).collect();
                r.signed_message.splice(..end, signed);
            });
            (call, made.receipt)
        }

        fn token(caveat_id: u64) -> DischargeToken {
            DischargeToken {
                verifier: 9,
                caveat_id,
                subject: 2,
                target_scope: GrantScope::Object(5, dregg_authmesh::ObjectName::index(1)),
                discharge_nonce: 1,
                call_bind: None,
                expiry_era: 9,
            }
        }

        fn vouched(who: PrincipalId, message: &[u8], tag: &[u8]) -> bool {
            who == 9 && message == tag
        }

        /// The notary's discharge of `caveat` by `t`, tagged over `t` itself.
        fn discharge(caveat: &PqTlsnOracleCaveat, t: &PqTlsnOracleTranscript) -> Result<(), ZkTlsOracleError> {
            let token = token(caveat.caveat_id);
            let tag = pqtlsn_discharge_message(&token, &t.wire_commitment()).to_vec();
            verify_pqtlsn_discharge(caveat, &token, &tag, t, vouched)
        }

        fn provenance(r: Result<(), ZkTlsOracleError>) -> bool {
            matches!(r, Err(ZkTlsOracleError::Proof(ZkTlsError::Provenance(_))))
        }

        #[test]
        fn a_pqtlsn_receipt_discharges_the_caveat_whose_terms_it_meets() {
            let caveat = price_terms(9, 101);
            let honest = PqTlsnOracleTranscript { receipt: PRICE.to_vec() };
            assert_eq!(discharge(&caveat, &honest), Ok(()));

            // The settlement wire carries the receipt's own bytes.
            let wrapped: ZkTlsDischargeTranscript = honest.clone().into();
            let wire_bytes = wrapped.to_wire_bytes();
            assert!(wire_bytes.starts_with(b"ZTP2"));
            assert_eq!(ZkTlsDischargeTranscript::from_wire_bytes(&wire_bytes).unwrap(), wrapped);
            assert!(ZkTlsDischargeTranscript::from_wire_bytes(&wire_bytes[..wire_bytes.len() - 1]).is_err());

            // Each term is checked against the receipt.
            let with = |f: &dyn Fn(&mut PqTlsnOracleCaveat)| {
                let mut c = caveat.clone();
                f(&mut c);
                assert_ne!(c.digest(), caveat.digest());
                discharge(&c, &honest)
            };
            assert!(matches!(
                with(&|c| c.expected_value = b"987.42".to_vec()),
                Err(ZkTlsOracleError::Proof(ZkTlsError::InvalidStatement(_)))
            ));
            assert!(matches!(
                with(&|c| c.json_path = vec![CaveatJsonSegment::Key(b"nonexistent".to_vec())]),
                Err(ZkTlsOracleError::Proof(ZkTlsError::Json(_)))
            ));
            assert!(provenance(with(&|c| c.expected_request_commitment = Some(request_commitment(REQUEST_ECHO)))));
            assert!(provenance(with(&|c| c.sni_hostname = b"evil.example".to_vec())));
            // No anchor, or only a root (another fixture's) that the chain does not lead to.
            let handshake = |r: Result<(), ZkTlsOracleError>| matches!(r, Err(ZkTlsOracleError::Proof(ZkTlsError::Handshake(_))));
            assert!(handshake(with(&|c| c.trust_anchors.clear())));
            assert!(handshake(with(&|c| c.trust_anchors = vec![QUOTE_ROOT.to_vec()])));
            assert!(provenance(with(&|c| c.max_timestamp = c.min_timestamp + 1)));
            assert!(provenance(with(&|c| c.min_timestamp = c.max_timestamp - 1)));
            assert!(matches!(
                with(&|c| c.allowed_groups.retain(|g| *g != fixture(PRICE).statement.core.group)),
                Err(ZkTlsOracleError::Proof(ZkTlsError::Handshake(_)))
            ));
            assert!(provenance(with(&|c| c.request_body_reveal = Some((0, b"x".to_vec())))));
            // Other seats, and the right seats without the last.
            let others: Vec<[u8; 32]> =
                (0..caveat.seat_pins.len()).map(|i| seat_key_digest(&seat_key_pair(&[0xA0 + i as u8; 32]).0)).collect();
            assert!(provenance(with(&|c| c.seat_pins = others.clone())));
            assert!(provenance(with(&|c| {
                c.seat_pins.pop();
            })));

            // The receipt itself: fewer than the signed threshold of signatures, one seat's
            // signature twice, a response record that is not the committed one, no disclosed
            // response secret, request templates that are not the signed ones.
            let threshold = usize::from(fixture(PRICE).statement.threshold);
            assert!(provenance(discharge(&caveat, &changed(&honest, |r| r.signatures.truncate(threshold - 1)))));
            if threshold >= 2 {
                assert!(provenance(discharge(&caveat, &changed(&honest, |r| {
                    let first = r.signatures[0].clone();
                    r.signatures.iter_mut().for_each(|s| *s = first.clone());
                }))));
            }
            assert!(provenance(discharge(&caveat, &changed(&honest, |r| r.response_records[0][8] ^= 1))));
            assert!(provenance(discharge(&caveat, &changed(&honest, |r| r.disclosed_sats = None))));
            assert!(provenance(discharge(&caveat, &changed(&honest, |r| r.request_template.push(0)))));

            // The tag binds the receipt: a tag for another receipt, a bare tag, another caveat.
            let token = token(101);
            let quote = PqTlsnOracleTranscript { receipt: QUOTE.to_vec() };
            let other_tag = pqtlsn_discharge_message(&token, &quote.wire_commitment()).to_vec();
            assert_eq!(verify_pqtlsn_discharge(&caveat, &token, &other_tag, &honest, vouched), Err(ZkTlsOracleError::BadNotaryTag));
            assert_eq!(
                verify_pqtlsn_discharge(&caveat, &token, &discharge_message(&token), &honest, vouched),
                Err(ZkTlsOracleError::BadNotaryTag)
            );
            let other = PqTlsnOracleCaveat { caveat_id: 999, ..caveat.clone() };
            let tag = pqtlsn_discharge_message(&token, &honest.wire_commitment()).to_vec();
            assert_eq!(verify_pqtlsn_discharge(&other, &token, &tag, &honest, vouched), Err(ZkTlsOracleError::CaveatMismatch));
        }

        #[test]
        fn a_json_body_template_is_checked_against_the_attested_and_opened_request() {
            let (caveat, honest) = discharge_pqtlsn(9, 102);
            assert_eq!(discharge(&caveat, &honest), Ok(()));

            // The public lead of the body may be shown instead; its private bytes may not.
            let shown = quote_terms(9, 102, quote_pins(), None);
            assert_eq!(discharge(&shown, &honest), Ok(()));
            let private = PqTlsnOracleCaveat { request_body_reveal: Some((0, QUOTE_BODY.to_vec())), ..shown.clone() };
            assert!(provenance(discharge(&private, &honest)));
            let both = PqTlsnOracleCaveat { request_template: Some(quote_template()), ..shown };
            assert!(matches!(discharge(&both, &honest), Err(ZkTlsOracleError::Proof(ZkTlsError::InvalidStatement(_)))));

            // Another literal, a slot id list that does not name the runs, a slot where the
            // request is public, and a receipt that does not open the request.
            let with_template = |f: &dyn Fn(&mut PqTlsnJsonTemplate)| {
                let mut t = quote_template();
                f(&mut t);
                PqTlsnOracleCaveat { request_template: Some(t), ..caveat.clone() }
            };
            assert!(provenance(discharge(&with_template(&|t| t.body[9] = b'X'), &honest)));
            assert!(provenance(discharge(&with_template(&|t| t.slots = vec![0, 1]), &honest)));
            assert!(provenance(discharge(&with_template(&|t| t.body[3] = 0), &honest)));
            assert!(provenance(discharge(&caveat, &changed(&honest, |r| r.disclosed_cats = None))));

            // A caveat that pins none of the body admits only a request without one.
            let bare = PqTlsnOracleCaveat { request_template: None, ..caveat };
            assert!(provenance(discharge(&bare, &honest)));
        }
    }
}
