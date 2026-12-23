//! A response record bound to its TLS 1.3 handshake, with private headers and a structural
//! JSON claim.
//!
//! [`crate::provenance`] signs a nonce the client names and proves a record under a key the
//! client names. Here neither is the client's to name.
//!
//! 1. The notary relays the connection. After the server's handshake flight the client opens
//!    `SHTS` to it. The notary decrypts that flight ([`open_server_handshake_flight`]), has the
//!    certificate chain and `CertificateVerify` checked for the server name, checks the server's
//!    `Finished`, and so learns both transcript hashes. `SHTS` protects only that flight.
//! 2. For a server record it relayed, the notary signs with `ML-DSA-44`
//!
//!    ```text
//!    "PZKTLS/SESSION/v1" || len16(sni) || sni || timestamp || direction || hello_hash
//!        || handshake_hash || SHTS || record_seq || H(aad, ciphertext, tag)
//!    ```
//!
//!    ([`session_signing_message`]). It counts `record_seq` on the wire. No nonce appears.
//! 3. [`prove_session_response`] proves, in one word-spine proof, that a handshake secret
//!    deriving the signed `SHTS` also derives, through RFC 8446's key schedule and the signed
//!    handshake hash, the key and nonce under which the record opens
//!    ([`crate::schedule_circuit`]).
//!
//! The statement. Up to a forged notary signature, a 50-byte digest collision, a second preimage
//! of `HMAC-SHA256` (the handshake secret behind `SHTS`) or an unsound proof: the notary relayed
//! this record on a connection whose server flight a certificate verifier accepted for the server
//! name, and the record opens, under the one key and nonce that connection's key schedule assigns
//! to that sequence number, to the plaintext the receipt describes. No property of the AEAD is
//! assumed: the opening key is derived, never searched for.
//!
//! What the receipt describes ([`verify_session_response`]): the record's plaintext with every
//! byte either public or hidden under a byte class the proof enforces.
//!
//! * Response header values may be hidden as printable ASCII, so a `Set-Cookie` value is never
//!   shown while header names, line structure, the body's delimiting headers and therefore the
//!   body's offset and length stay public ([`crate::http::check_http11_response_head`]).
//! * The body may be `Content-Length` or chunked, and the record may carry zero padding.
//! * JSON string contents may be hidden as string bytes; the verifier parses the document and
//!   returns the value at a path ([`crate::json::extract_json_path`]).
//!
//! Limits of [`prove_session_response`]. One record carries the whole response. The client holds
//! the application keys, so a notary colluding with the client can attest a record the client
//! made: the notary is trusted for what was on the wire.
//!
//! The exchange. [`prove_session_exchange`] proves the request record and the response record of
//! one HTTP/1.1 exchange, each under the key and nonce the same handshake secret derives for its
//! direction and sequence number, bound to one transcript that `t` of a `(t, n)` committee signed
//! ([`crate::threshold_notary`]). Under the deferred-decryption protocol there the client cannot
//! hold the server's application key while the response is in flight, which removes the collusion
//! above for any coalition of fewer than `t` members. The request is a strict `GET` or `POST` with
//! `Host` equal to the attested server name and an exact `Content-Length`; its credential header
//! values may be hidden as printable ASCII (no CR or LF can hide in them) and one body range may
//! be shown. The response is read exactly as above, with the JSON path optional.

use core::ops::Range;

use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN, mldsa44_verify};
use dsig_field::keccak::digest50_framed as digest50;
use dsig_field::rng::XofRng;

use crate::http::{
    HttpRequestFraming, HttpResponseHead, REDACTED_VALUE_BYTE, check_http11_request_framing, check_http11_response_head,
    redact_tls13_http_request, response_body_pieces, split_tls13_padding,
};
use crate::json::{JsonKind, JsonPathSegment, extract_json_path};
use crate::key_schedule::{CertPinPolicy, Tls13Direction, Tls13KeyBinding, WireRecord, open_server_handshake_flight};
use crate::provenance::{Digest50, check_body_opening, proxy_key_hash, request_commitment, request_reveals, sni_is_canonical};
use crate::threshold_notary::{ExchangeWire, NotaryCommittee, SessionExchangeTranscript, ThresholdSessionAttestation};
use crate::{
    BinZkProfile, RecordKeying, RecordKeyingStatement, SpineOptions, WordChaChaPolyReceipt, ZkTlsError,
    check_printable_ranges, prove_word_spine_with, tls13_record_aad, verify_word_spine_with,
};

/// Domain of the notary's signed message, and the `ML-DSA` context string it signs under.
pub const SESSION_ATTESTATION_DOMAIN: &[u8] = b"PZKTLS/SESSION/v1";

fn provenance<T>(why: &str) -> Result<T, ZkTlsError> {
    Err(ZkTlsError::Provenance(why.into()))
}

/// The digest of a record as it crossed the wire. A TLS 1.3 nonce is never on the wire and is
/// not part of it.
pub fn session_record_digest(aad: &[u8], ciphertext: &[u8], tag: &[u8; 16]) -> Digest50 {
    digest50(b"PZKTLS/SESSION/v1/record", &[aad, ciphertext, tag])
}

/// The message a notary signs for one relayed record of a session whose handshake it opened.
pub fn session_signing_message(
    sni_hostname: &[u8],
    timestamp_unix_s: u64,
    binding: &Tls13KeyBinding,
    record_digest: &Digest50,
) -> Vec<u8> {
    let mut m = Vec::with_capacity(SESSION_ATTESTATION_DOMAIN.len() + 2 + sni_hostname.len() + 8 + 105 + 50);
    m.extend_from_slice(SESSION_ATTESTATION_DOMAIN);
    m.extend_from_slice(&(sni_hostname.len() as u16).to_le_bytes());
    m.extend_from_slice(sni_hostname);
    m.extend_from_slice(&timestamp_unix_s.to_le_bytes());
    m.extend_from_slice(&binding.statement_bytes());
    m.extend_from_slice(record_digest);
    m
}

/// A notary's word that it relayed one record of a TLS 1.3 session whose server handshake
/// flight it opened under `SHTS` and found authentic for the server name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SessionAttestation {
    /// The notary's `ML-DSA-44` public key.
    pub proxy_public_key: Vec<u8>,
    /// The server name of the `ClientHello`, which the certificate was verified for.
    pub sni_hostname: Vec<u8>,
    pub timestamp_unix_s: u64,
    /// The transcript hashes, the opened `SHTS`, and the record's direction and sequence number.
    pub binding: Tls13KeyBinding,
    /// `ML-DSA-44` signature over [`session_signing_message`].
    pub signature: Vec<u8>,
}

impl SessionAttestation {
    /// Attest a relayed record. The notary supplies the handshake as it saw it on the wire
    /// (`client_hello` and `server_hello` as whole handshake messages, `flight` as the server's
    /// encrypted handshake records in order), the `SHTS` the client opened, and the record with
    /// its sequence number under the application traffic key.
    ///
    /// `certificates` is the notary's pinned certificate policy ([`CertPinPolicy`]); the chain and
    /// `CertificateVerify` are checked under it for `evidence.sni_hostname` at `timestamp_unix_s`,
    /// the time the notary attests. `sign(message, context)` is the notary's `ML-DSA-44` signer
    /// for `proxy_public_key`.
    #[allow(clippy::too_many_arguments)]
    pub fn issue(
        proxy_public_key: &[u8],
        timestamp_unix_s: u64,
        client_hello: &[u8],
        server_hello: &[u8],
        flight: &[WireRecord],
        server_handshake_traffic_secret: &[u8; 32],
        direction: Tls13Direction,
        record_seq: u64,
        aad: &[u8],
        ciphertext: &[u8],
        tag: &[u8; 16],
        certificates: &CertPinPolicy,
        sign: impl FnOnce(&[u8], &[u8]) -> Option<Vec<u8>>,
    ) -> Result<Self, ZkTlsError> {
        let opening = open_server_handshake_flight(client_hello, server_hello, flight, server_handshake_traffic_secret)?;
        if !sni_is_canonical(&opening.certificate.sni_hostname) {
            return provenance("the server name is not a canonical lowercase hostname");
        }
        let Ok(now_unix_s) = i64::try_from(timestamp_unix_s) else {
            return provenance("the attested timestamp is out of range");
        };
        certificates.verify(&opening.certificate, now_unix_s).map_err(|e| {
            ZkTlsError::Provenance(format!("the certificate policy refused the server's chain or its CertificateVerify: {e:?}"))
        })?;
        let binding = Tls13KeyBinding {
            direction,
            hello_hash: opening.hello_hash,
            handshake_hash: opening.handshake_hash,
            server_handshake_traffic_secret: *server_handshake_traffic_secret,
            record_seq,
        };
        let sni_hostname = opening.certificate.sni_hostname;
        let message =
            session_signing_message(&sni_hostname, timestamp_unix_s, &binding, &session_record_digest(aad, ciphertext, tag));
        let Some(signature) = sign(&message, SESSION_ATTESTATION_DOMAIN) else {
            return provenance("the notary's signer refused the message");
        };
        let attestation =
            Self { proxy_public_key: proxy_public_key.to_vec(), sni_hostname, timestamp_unix_s, binding, signature };
        attestation.verify(aad, ciphertext, tag)?;
        Ok(attestation)
    }

    /// The hash of this attestation's notary key.
    pub fn proxy_key_hash(&self) -> Digest50 {
        proxy_key_hash(&self.proxy_public_key)
    }

    /// Check that the attestation's key signed for exactly this record, and return the digest of
    /// the signed message. Whether the key is one to trust is [`SessionPolicy`]'s question.
    pub fn verify(&self, aad: &[u8], ciphertext: &[u8], tag: &[u8; 16]) -> Result<Digest50, ZkTlsError> {
        if self.proxy_public_key.len() != MLDSA44_PK_LEN || self.signature.len() != MLDSA44_SIG_LEN {
            return provenance("the notary key or signature is not ML-DSA-44 sized");
        }
        if !sni_is_canonical(&self.sni_hostname) {
            return provenance("the server name is not a canonical lowercase hostname");
        }
        let message = session_signing_message(
            &self.sni_hostname,
            self.timestamp_unix_s,
            &self.binding,
            &session_record_digest(aad, ciphertext, tag),
        );
        if !mldsa44_verify(&self.proxy_public_key, &message, SESSION_ATTESTATION_DOMAIN, &self.signature) {
            return provenance("the notary did not sign this record of this session");
        }
        Ok(digest50(b"PZKTLS/SESSION/v1/transcript", &[&message]))
    }

    /// The provenance part of a proof's statement.
    fn statement_bytes(&self, transcript_digest: &Digest50) -> Vec<u8> {
        let mut out = Vec::with_capacity(100);
        out.extend_from_slice(&self.proxy_key_hash());
        out.extend_from_slice(transcript_digest);
        out
    }
}

/// Whose session attestation a relying party accepts, for which server, and how fresh.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SessionPolicy {
    /// [`proxy_key_hash`] of the one notary key trusted.
    pub proxy_key_hash: Digest50,
    /// The server name the certificate must have been verified for.
    pub sni_hostname: Vec<u8>,
    /// The attested timestamp must lie in `min_timestamp..=max_timestamp`.
    pub min_timestamp: u64,
    pub max_timestamp: u64,
    /// The exact server-record sequence number required, if any.
    pub expected_record_seq: Option<u64>,
}

impl SessionPolicy {
    /// Check a response attestation's claims. The signature is [`SessionAttestation::verify`]'s.
    pub fn admits(&self, attestation: &SessionAttestation) -> Result<(), ZkTlsError> {
        if attestation.proxy_key_hash() != self.proxy_key_hash {
            return provenance("the attestation is not by the pinned notary key");
        }
        if attestation.sni_hostname != self.sni_hostname {
            return provenance("the attestation is for another server name");
        }
        if !(self.min_timestamp..=self.max_timestamp).contains(&attestation.timestamp_unix_s) {
            return provenance("the attested timestamp is outside the freshness window");
        }
        if attestation.binding.direction != Tls13Direction::Server {
            return provenance("the attested record is not a server record");
        }
        if self.expected_record_seq.is_some_and(|expected| attestation.binding.record_seq != expected) {
            return provenance("the attested record sequence is not the pinned sequence");
        }
        Ok(())
    }
}

/// A proof that a notarized, handshake-bound record is one framing-valid HTTP `200 OK` response
/// whose JSON body carries a value at a path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SessionResponseReceipt {
    pub attestation: SessionAttestation,
    /// The record's inner plaintext (response, content type, padding) with every hidden byte
    /// replaced by [`REDACTED_VALUE_BYTE`].
    pub template: Vec<u8>,
    /// Hidden header-value bytes, proved printable ASCII.
    pub hidden_header_values: Vec<Range<usize>>,
    /// Hidden JSON string bytes, proved to be no control byte, `"` or `\`.
    pub hidden_json_strings: Vec<Range<usize>>,
    pub receipt: WordChaChaPolyReceipt,
}

/// What a verified [`SessionResponseReceipt`] establishes about the response.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SessionResponseClaim {
    /// The bytes of the value at the path: a string's body as written, or a number, literal,
    /// object or array.
    pub value: Vec<u8>,
    pub kind: JsonKind,
    pub head: HttpResponseHead,
}

/// The reading of a template that prover and verifier share.
pub(crate) struct TemplateReading {
    /// The public byte runs of the record.
    pub(crate) public: Vec<Range<usize>>,
    pub(crate) head: HttpResponseHead,
    /// The JSON value at the path, when a path is asked for.
    pub(crate) value: Option<(Vec<u8>, JsonKind)>,
}

impl TemplateReading {
    fn claim(self) -> Result<SessionResponseClaim, ZkTlsError> {
        let Some((value, kind)) = self.value else {
            return Err(ZkTlsError::InvalidStatement("the claim names no JSON path".into()));
        };
        Ok(SessionResponseClaim { value, kind, head: self.head })
    }
}

/// Read a response template. Without a `path` the body is only checked for its framing, and no
/// JSON string may be hidden: nothing would say where the strings are.
pub(crate) fn read_template(
    template: &[u8],
    hidden_header_values: &[Range<usize>],
    hidden_json_strings: &[Range<usize>],
    path: Option<&[JsonPathSegment<'_>]>,
) -> Result<TemplateReading, ZkTlsError> {
    if path.is_none() && !hidden_json_strings.is_empty() {
        return Err(ZkTlsError::InvalidStatement("hidden JSON strings need a JSON path to place them".into()));
    }
    check_printable_ranges(hidden_header_values, template.len())?;
    check_printable_ranges(hidden_json_strings, template.len())?;
    let mut hidden = vec![false; template.len()];
    for range in hidden_header_values.iter().chain(hidden_json_strings) {
        if template[range.clone()].iter().any(|&b| b != REDACTED_VALUE_BYTE) {
            return Err(ZkTlsError::InvalidStatement("a hidden byte of the template is not the placeholder".into()));
        }
        hidden[range.clone()].fill(true);
    }
    let content_len = split_tls13_padding(template, &hidden)?;
    let (content, content_hidden) = (&template[..content_len], &hidden[..content_len]);
    let head = check_http11_response_head(content, content_hidden)?;
    if hidden_header_values.iter().any(|r| r.end > head.body_offset)
        || hidden_json_strings.iter().any(|r| r.start < head.body_offset)
    {
        return Err(ZkTlsError::InvalidStatement(
            "a hidden header value lies in the body or a hidden JSON string in the head".into(),
        ));
    }
    let mut body = Vec::with_capacity(content_len - head.body_offset);
    let mut body_hidden = Vec::with_capacity(content_len - head.body_offset);
    for piece in response_body_pieces(content, content_hidden, &head)? {
        body.extend_from_slice(&content[piece.clone()]);
        body_hidden.extend_from_slice(&content_hidden[piece]);
    }
    let value = match path {
        Some(path) => {
            let value = extract_json_path(&body, &body_hidden, path)?;
            Some((body[value.span].to_vec(), value.kind))
        }
        None => None,
    };

    let mut public = Vec::new();
    let mut at = 0;
    while at < template.len() {
        let run = hidden[at..].iter().position(|&h| h != hidden[at]).unwrap_or(template.len() - at);
        if !hidden[at] {
            public.push(at..at + run);
        }
        at += run;
    }
    Ok(TemplateReading { public, head, value })
}

/// The value ranges of every response header that may be hidden: all but `Content-Length`,
/// `Transfer-Encoding` and `Content-Encoding`, each without the optional space after its colon.
/// A prover that hides all of these shows a verifier header names and value lengths only.
pub fn hideable_response_header_values(inner_plaintext: &[u8]) -> Result<Vec<Range<usize>>, ZkTlsError> {
    let visible = vec![false; inner_plaintext.len()];
    let content_len = split_tls13_padding(inner_plaintext, &visible)?;
    let content = &inner_plaintext[..content_len];
    let head = check_http11_response_head(content, &visible[..content_len])?;
    let mut ranges = Vec::new();
    let mut line_start = crate::http::HTTP11_OK_STATUS_LINE.len();
    while line_start + 2 < head.body_offset {
        let line_end = line_start + content[line_start..].windows(2).position(|w| w == b"\r\n").expect("a checked head");
        let colon = line_start + content[line_start..line_end].iter().position(|&b| b == b':').expect("a checked head");
        let name = &content[line_start..colon];
        let mut value = colon + 1..line_end;
        if content.get(value.start) == Some(&b' ') {
            value.start += 1;
        }
        let delimits = [&b"content-length"[..], b"transfer-encoding", b"content-encoding"]
            .iter()
            .any(|n| name.eq_ignore_ascii_case(n));
        if !delimits && !value.is_empty() {
            ranges.push(value);
        }
        line_start = line_end + 2;
    }
    Ok(ranges)
}

/// Prove that the record `(ciphertext, tag)` the notary attested opens, under the key and nonce
/// its session's key schedule fixes, to `inner_plaintext`: one HTTP `200 OK` response, its
/// content type and any padding. `hidden_header_values` and `hidden_json_strings` are the byte
/// ranges of `inner_plaintext` to keep from the verifier; everything else becomes public. The
/// JSON value at `path` must be public.
///
/// `handshake_secret` is the session's RFC 8446 handshake secret, the one hidden input.
#[allow(clippy::too_many_arguments)]
pub fn prove_session_response(
    handshake_secret: &[u8; 32],
    ciphertext: &[u8],
    tag: &[u8; 16],
    inner_plaintext: &[u8],
    hidden_header_values: &[Range<usize>],
    hidden_json_strings: &[Range<usize>],
    path: &[JsonPathSegment<'_>],
    attestation: &SessionAttestation,
    profile: BinZkProfile,
    rng: &mut XofRng,
) -> Result<SessionResponseReceipt, ZkTlsError> {
    if attestation.binding.direction != Tls13Direction::Server {
        return provenance("the attested record is not a server record");
    }
    check_printable_ranges(hidden_header_values, inner_plaintext.len())?;
    check_printable_ranges(hidden_json_strings, inner_plaintext.len())?;
    if hidden_header_values.iter().flat_map(|r| &inner_plaintext[r.clone()]).any(|b| !(0x20..=0x7E).contains(b)) {
        return Err(ZkTlsError::Witness("a hidden header value contains a non-printable byte".into()));
    }
    let mut template = inner_plaintext.to_vec();
    for range in hidden_header_values.iter().chain(hidden_json_strings) {
        template[range.clone()].fill(REDACTED_VALUE_BYTE);
    }
    let reading = read_template(&template, hidden_header_values, hidden_json_strings, Some(path))?;
    let aad = tls13_record_aad(inner_plaintext.len())?;
    let transcript_digest = attestation.verify(&aad, ciphertext, tag)?;
    let reveals: Vec<(usize, &[u8])> = reading.public.iter().map(|r| (r.start, &inner_plaintext[r.clone()])).collect();
    let statement = attestation.statement_bytes(&transcript_digest);
    let options = SpineOptions {
        reveals: &reveals,
        printable: hidden_header_values,
        json_hidden: hidden_json_strings,
        equal_bytes: &[],
        provenance: Some(&statement),
    };
    let receipt = prove_word_spine_with(
        RecordKeying::Tls13 { handshake_secret, binding: &attestation.binding },
        &aad,
        ciphertext,
        tag,
        inner_plaintext,
        &options,
        profile,
        rng,
    )?;
    Ok(SessionResponseReceipt {
        attestation: attestation.clone(),
        template,
        hidden_header_values: hidden_header_values.to_vec(),
        hidden_json_strings: hidden_json_strings.to_vec(),
        receipt,
    })
}

/// Verify a [`SessionResponseReceipt`] for the record `(ciphertext, tag)` and return the JSON
/// value at `path` with the response's framing.
///
/// Checked, cheapest first: `policy` admits the attestation; the notary key signed for exactly
/// this record of the attested session; the template is one HTTP `200 OK` response whose hidden
/// bytes lie only in header values and JSON string bodies, whose body is a JSON document with a
/// public value at `path`; and the proof that the record opens to that template, with every
/// hidden byte in its class, under the key and nonce the attested handshake fixes.
pub fn verify_session_response(
    policy: &SessionPolicy,
    ciphertext: &[u8],
    tag: &[u8; 16],
    path: &[JsonPathSegment<'_>],
    profile: BinZkProfile,
    receipt: &SessionResponseReceipt,
) -> Result<SessionResponseClaim, ZkTlsError> {
    policy.admits(&receipt.attestation)?;
    let aad = tls13_record_aad(ciphertext.len())?;
    let transcript_digest = receipt.attestation.verify(&aad, ciphertext, tag)?;
    if receipt.template.len() != ciphertext.len() {
        return Err(ZkTlsError::InvalidStatement("the template is not as long as the record".into()));
    }
    let reading =
        read_template(&receipt.template, &receipt.hidden_header_values, &receipt.hidden_json_strings, Some(path))?;
    let reveals: Vec<(usize, &[u8])> = reading.public.iter().map(|r| (r.start, &receipt.template[r.clone()])).collect();
    let statement = receipt.attestation.statement_bytes(&transcript_digest);
    let options = SpineOptions {
        reveals: &reveals,
        printable: &receipt.hidden_header_values,
        json_hidden: &receipt.hidden_json_strings,
        equal_bytes: &[],
        provenance: Some(&statement),
    };
    verify_word_spine_with(
        RecordKeyingStatement::Tls13 { binding: &receipt.attestation.binding },
        &aad,
        ciphertext,
        tag,
        ciphertext.len(),
        &options,
        profile,
        &receipt.receipt,
    )?;
    reading.claim()
}

/// Which committee, server and request a relying party accepts an exchange from. The records
/// are always the session's first two: a threshold session is one exchange
/// ([`SessionExchangeTranscript::check_single_exchange`]), whatever the policy.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThresholdSessionPolicy {
    /// The pinned `(t, n)` committee; `t` of its members must have signed.
    pub committee: NotaryCommittee,
    /// The server name the certificate must have been verified for.
    pub sni_hostname: Vec<u8>,
    /// The attested timestamp must lie in `min_timestamp..=max_timestamp`.
    pub min_timestamp: u64,
    pub max_timestamp: u64,
    /// [`request_commitment`] of the exact request method and target opened from the request
    /// record, if pinned.
    pub expected_request_commitment: Option<[u8; 32]>,
}

impl ThresholdSessionPolicy {
    /// Check a transcript's claims. Its signatures are [`ThresholdSessionAttestation::verify`]'s.
    pub fn admits(&self, transcript: &SessionExchangeTranscript) -> Result<(), ZkTlsError> {
        if transcript.sni_hostname != self.sni_hostname {
            return provenance("the transcript is for another server name");
        }
        if !(self.min_timestamp..=self.max_timestamp).contains(&transcript.timestamp_unix_s) {
            return provenance("the attested timestamp is outside the freshness window");
        }
        transcript.check_single_exchange()
    }
}

/// The request record's opening: its inner plaintext, the header-value ranges to hide, and the
/// body range (from the body's start) to show, if any.
#[derive(Clone, Debug)]
pub struct SessionRequestOpening<'a> {
    pub inner_plaintext: &'a [u8],
    /// Hidden header values, proved printable ASCII: an `Authorization` credential, say.
    pub hidden_header_values: &'a [Range<usize>],
    pub body_reveal: Option<Range<usize>>,
}

/// The response record's opening: its inner plaintext and the ranges to hide.
#[derive(Clone, Copy, Debug)]
pub struct SessionResponseOpening<'a> {
    pub inner_plaintext: &'a [u8],
    /// Hidden header values, proved printable ASCII ([`hideable_response_header_values`]).
    pub hidden_header_values: &'a [Range<usize>],
    /// Hidden JSON string bytes, proved to be no control byte, `"` or `\`.
    pub hidden_json_strings: &'a [Range<usize>],
}

/// Proofs that the request and response records a `(t, n)` quorum attested open, each under the
/// key and nonce the session's key schedule fixes, to one strict HTTP/1.1 exchange.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SessionHttpExchangeReceipt {
    pub attestation: ThresholdSessionAttestation,
    /// The request's header window, hidden bytes replaced by [`REDACTED_VALUE_BYTE`].
    pub request_header_template: Vec<u8>,
    pub request_hidden_values: Vec<Range<usize>>,
    /// The shown body range: its offset from the body's start and its bytes.
    pub request_body_reveal: Option<(usize, Vec<u8>)>,
    /// The response's inner plaintext, hidden bytes replaced by [`REDACTED_VALUE_BYTE`].
    pub response_template: Vec<u8>,
    pub response_hidden_header_values: Vec<Range<usize>>,
    pub response_hidden_json_strings: Vec<Range<usize>>,
    pub request_receipt: WordChaChaPolyReceipt,
    pub response_receipt: WordChaChaPolyReceipt,
}

/// What a verified [`SessionHttpExchangeReceipt`] establishes about the exchange.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SessionExchangeClaim {
    /// The request line, its exact `Content-Length` and its header window's length.
    pub request: HttpRequestFraming,
    pub request_body_reveal: Option<(usize, Vec<u8>)>,
    pub response_head: HttpResponseHead,
    /// The JSON value at the path, if one was asked for.
    pub value: Option<(Vec<u8>, JsonKind)>,
}

const EXCHANGE_REQUEST_ROLE: u8 = 0;
const EXCHANGE_RESPONSE_ROLE: u8 = 1;

/// The provenance part of an exchange record proof's statement.
fn exchange_statement(role: u8, transcript_digest: &Digest50) -> Vec<u8> {
    let mut out = Vec::with_capacity(1 + 50);
    out.push(role);
    out.extend_from_slice(transcript_digest);
    out
}

/// Prove an attested exchange. `handshake_secret` is the session's RFC 8446 handshake secret, the
/// one hidden input of both proofs: under [`crate::threshold_notary`] the client reconstructs it
/// from `t` released shares only after the quorum signed. `path`, if given, names the JSON value
/// the verifier is shown, which must be public.
#[allow(clippy::too_many_arguments)]
pub fn prove_session_exchange(
    handshake_secret: &[u8; 32],
    committee: &NotaryCommittee,
    wire: &ExchangeWire,
    attestation: &ThresholdSessionAttestation,
    request: &SessionRequestOpening<'_>,
    response: &SessionResponseOpening<'_>,
    path: Option<&[JsonPathSegment<'_>]>,
    profile: BinZkProfile,
    rng: &mut XofRng,
) -> Result<SessionHttpExchangeReceipt, ZkTlsError> {
    let transcript_digest = attestation.verify(committee, wire)?;
    prove_attested_exchange(handshake_secret, &transcript_digest, wire, attestation, request, response, path, profile, rng)
}

/// The two record proofs of [`prove_session_exchange`], for an attestation whose digest is
/// `transcript_digest`, without checking the attestation. Anyone holding the handshake secret can
/// run it, so a verifier's checks on the attestation are what stand between its output and
/// acceptance.
#[allow(clippy::too_many_arguments)]
fn prove_attested_exchange(
    handshake_secret: &[u8; 32],
    transcript_digest: &Digest50,
    wire: &ExchangeWire,
    attestation: &ThresholdSessionAttestation,
    request: &SessionRequestOpening<'_>,
    response: &SessionResponseOpening<'_>,
    path: Option<&[JsonPathSegment<'_>]>,
    profile: BinZkProfile,
    rng: &mut XofRng,
) -> Result<SessionHttpExchangeReceipt, ZkTlsError> {
    let transcript = &attestation.transcript;
    if request.inner_plaintext.len() != wire.request.ciphertext.len()
        || response.inner_plaintext.len() != wire.response.ciphertext.len()
    {
        return Err(ZkTlsError::Witness("a plaintext is not as long as its record".into()));
    }

    let request_pt = request.inner_plaintext;
    let (request_header_template, framing) =
        redact_tls13_http_request(request_pt, request.hidden_header_values, &transcript.sni_hostname)?;
    let request_body_reveal = match &request.body_reveal {
        Some(range) => {
            check_body_opening(range.start, range.len(), framing.content_length, "request")?;
            let at = framing.body_offset + range.start;
            Some((range.start, request_pt[at..at + range.len()].to_vec()))
        }
        None => None,
    };
    let opening = request_body_reveal
        .as_ref()
        .map(|(offset, bytes)| (framing.body_offset + offset, &request_pt[framing.body_offset + offset..][..bytes.len()]));
    let reveals = request_reveals(&request_header_template, request.hidden_header_values, opening, request_pt.len());
    let request_binding = transcript.binding(Tls13Direction::Client);
    let statement = exchange_statement(EXCHANGE_REQUEST_ROLE, &transcript_digest);
    let request_receipt = prove_word_spine_with(
        RecordKeying::Tls13 { handshake_secret, binding: &request_binding },
        &tls13_record_aad(request_pt.len())?,
        &wire.request.ciphertext,
        &wire.request.tag,
        request_pt,
        &SpineOptions {
            reveals: &reveals,
            printable: request.hidden_header_values,
            json_hidden: &[],
            equal_bytes: &[],
            provenance: Some(&statement),
        },
        profile,
        rng,
    )?;

    let response_pt = response.inner_plaintext;
    if response.hidden_header_values.iter().flat_map(|r| &response_pt[r.clone()]).any(|b| !(0x20..=0x7E).contains(b)) {
        return Err(ZkTlsError::Witness("a hidden header value contains a non-printable byte".into()));
    }
    let mut response_template = response_pt.to_vec();
    for range in response.hidden_header_values.iter().chain(response.hidden_json_strings) {
        response_template[range.clone()].fill(REDACTED_VALUE_BYTE);
    }
    let reading = read_template(&response_template, response.hidden_header_values, response.hidden_json_strings, path)?;
    let reveals: Vec<(usize, &[u8])> = reading.public.iter().map(|r| (r.start, &response_pt[r.clone()])).collect();
    let response_binding = transcript.binding(Tls13Direction::Server);
    let statement = exchange_statement(EXCHANGE_RESPONSE_ROLE, &transcript_digest);
    let response_receipt = prove_word_spine_with(
        RecordKeying::Tls13 { handshake_secret, binding: &response_binding },
        &tls13_record_aad(response_pt.len())?,
        &wire.response.ciphertext,
        &wire.response.tag,
        response_pt,
        &SpineOptions {
            reveals: &reveals,
            printable: response.hidden_header_values,
            json_hidden: response.hidden_json_strings,
            equal_bytes: &[],
            provenance: Some(&statement),
        },
        profile,
        rng,
    )?;
    Ok(SessionHttpExchangeReceipt {
        attestation: attestation.clone(),
        request_header_template,
        request_hidden_values: request.hidden_header_values.to_vec(),
        request_body_reveal,
        response_template,
        response_hidden_header_values: response.hidden_header_values.to_vec(),
        response_hidden_json_strings: response.hidden_json_strings.to_vec(),
        request_receipt,
        response_receipt,
    })
}

/// Verify a [`SessionHttpExchangeReceipt`] for the records of `wire`.
///
/// Checked, cheapest first: the transcript is about the session's first request and response
/// records, `t` distinct members of the pinned committee signed it about exactly these two
/// records, and `policy` admits its server name and time; the request template is a strict `GET` or `POST` with `Host` equal to the server name,
/// an exact `Content-Length` and hidden bytes only in credential header values, whose method and
/// target match the pinned commitment; the response template reads as in
/// [`verify_session_response`]; and both proofs, each binding the transcript, under the key and
/// nonce the signed handshake fixes for its direction and sequence number.
pub fn verify_session_exchange(
    policy: &ThresholdSessionPolicy,
    wire: &ExchangeWire,
    path: Option<&[JsonPathSegment<'_>]>,
    profile: BinZkProfile,
    receipt: &SessionHttpExchangeReceipt,
) -> Result<SessionExchangeClaim, ZkTlsError> {
    let transcript_digest = receipt.attestation.verify(&policy.committee, wire)?;
    let transcript = &receipt.attestation.transcript;
    policy.admits(transcript)?;

    let request_len = wire.request.ciphertext.len();
    let framing = check_http11_request_framing(
        &receipt.request_header_template,
        &receipt.request_hidden_values,
        request_len,
        &transcript.sni_hostname,
    )?;
    if policy.expected_request_commitment.is_some_and(|pinned| request_commitment(&framing.method_and_target) != pinned) {
        return provenance("the request's method and target are not the pinned ones");
    }
    if let Some((offset, bytes)) = &receipt.request_body_reveal {
        check_body_opening(*offset, bytes.len(), framing.content_length, "request")?;
    }
    let opening = receipt.request_body_reveal.as_ref().map(|(offset, bytes)| (framing.body_offset + offset, bytes.as_slice()));
    let reveals = request_reveals(&receipt.request_header_template, &receipt.request_hidden_values, opening, request_len);
    verify_word_spine_with(
        RecordKeyingStatement::Tls13 { binding: &transcript.binding(Tls13Direction::Client) },
        &tls13_record_aad(request_len)?,
        &wire.request.ciphertext,
        &wire.request.tag,
        request_len,
        &SpineOptions {
            reveals: &reveals,
            printable: &receipt.request_hidden_values,
            json_hidden: &[],
            equal_bytes: &[],
            provenance: Some(&exchange_statement(EXCHANGE_REQUEST_ROLE, &transcript_digest)),
        },
        profile,
        &receipt.request_receipt,
    )?;

    let response_len = wire.response.ciphertext.len();
    if receipt.response_template.len() != response_len {
        return Err(ZkTlsError::InvalidStatement("the response template is not as long as the record".into()));
    }
    let reading = read_template(
        &receipt.response_template,
        &receipt.response_hidden_header_values,
        &receipt.response_hidden_json_strings,
        path,
    )?;
    let reveals: Vec<(usize, &[u8])> =
        reading.public.iter().map(|r| (r.start, &receipt.response_template[r.clone()])).collect();
    verify_word_spine_with(
        RecordKeyingStatement::Tls13 { binding: &transcript.binding(Tls13Direction::Server) },
        &tls13_record_aad(response_len)?,
        &wire.response.ciphertext,
        &wire.response.tag,
        response_len,
        &SpineOptions {
            reveals: &reveals,
            printable: &receipt.response_hidden_header_values,
            json_hidden: &receipt.response_hidden_json_strings,
            equal_bytes: &[],
            provenance: Some(&exchange_statement(EXCHANGE_RESPONSE_ROLE, &transcript_digest)),
        },
        profile,
        &receipt.response_receipt,
    )?;
    Ok(SessionExchangeClaim {
        request: framing,
        request_body_reveal: receipt.request_body_reveal.clone(),
        response_head: reading.head,
        value: reading.value,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aead::chacha20_poly1305_encrypt;
    use crate::json::JsonPathSegment::Key;
    use crate::key_schedule::{
        application_traffic_secret, hkdf_expand_label, record_nonce, server_handshake_traffic_secret, traffic_key_and_iv,
    };
    use dsig_realcrypto::sha256::{hmac_sha256, sha256};
    use dsig_mldsa::{MlDsaLevel, MlDsaSigningKey, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};

    const SNI: &[u8] = b"api.oracle.example";
    const NOW: u64 = 1_765_152_000;
    const PROFILE: BinZkProfile = BinZkProfile::Standard128;
    const COOKIE: &[u8] = b"sid=sk_live_7f3a";
    const EMAIL: &[u8] = b"ada@example.org";

    fn msg(ty: u8, body: &[u8]) -> Vec<u8> {
        let mut m = vec![ty, (body.len() >> 16) as u8, (body.len() >> 8) as u8, body.len() as u8];
        m.extend_from_slice(body);
        m
    }

    /// A session as its three parties see it: the handshake on the wire, the secret only the
    /// endpoints hold, and one response record.
    struct Session {
        handshake_secret: [u8; 32],
        shts: [u8; 32],
        client_hello: Vec<u8>,
        server_hello: Vec<u8>,
        flight: Vec<WireRecord>,
        seq: u64,
        plaintext: Vec<u8>,
        ciphertext: Vec<u8>,
        tag: [u8; 16],
    }

    fn seal(key: &[u8; 32], iv: &[u8; 12], seq: u64, inner: &[u8]) -> (Vec<u8>, [u8; 16]) {
        let aad = tls13_record_aad(inner.len()).unwrap();
        chacha20_poly1305_encrypt(key, &record_nonce(iv, seq), &aad, inner)
    }

    fn session(handshake_secret: [u8; 32], response: &[u8], padding: usize, seq: u64) -> Session {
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

        let hello_hash = sha256(&[client_hello.clone(), server_hello.clone()].concat());
        let shts = server_handshake_traffic_secret(&handshake_secret, &hello_hash);
        let mut plain = msg(8, &[0, 0]);
        plain.extend_from_slice(&crate::key_schedule::test_server::certificate_messages(
            &[client_hello.as_slice(), server_hello.as_slice(), plain.as_slice()].concat(),
        ));
        let mut transcript = [client_hello.clone(), server_hello.clone()].concat();
        transcript.extend_from_slice(&plain);
        let finished_key = hkdf_expand_label(&shts, b"finished", b"", 32);
        plain.extend_from_slice(&msg(20, &hmac_sha256(&finished_key, &sha256(&transcript))));
        transcript.extend_from_slice(&plain[plain.len() - 36..]);
        let handshake_hash = sha256(&transcript);
        let (hs_key, hs_iv) = traffic_key_and_iv(&shts);
        plain.push(0x16);
        let (ciphertext, tag) = seal(&hs_key, &hs_iv, 0, &plain);
        let flight = vec![WireRecord { ciphertext, tag }];

        let secret = application_traffic_secret(&handshake_secret, Tls13Direction::Server, &handshake_hash);
        let (key, iv) = traffic_key_and_iv(&secret);
        let mut plaintext = response.to_vec();
        plaintext.push(crate::TLS13_APP_DATA_CONTENT_TYPE);
        plaintext.extend(core::iter::repeat_n(0u8, padding));
        let (ciphertext, tag) = seal(&key, &iv, seq, &plaintext);
        Session { handshake_secret, shts, client_hello, server_hello, flight, seq, plaintext, ciphertext, tag }
    }

    struct Notary {
        public_key: Vec<u8>,
        signing_key: MlDsaSigningKey,
    }

    impl Notary {
        fn new(seed: u8) -> Self {
            let (public_key, signing_key) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[seed; 32]);
            Self { public_key, signing_key }
        }

        fn attest_with(&self, s: &Session, shts: &[u8; 32], accept_certificate: bool) -> Result<SessionAttestation, ZkTlsError> {
            let aad = tls13_record_aad(s.ciphertext.len()).unwrap();
            let stranger_policy = CertPinPolicy::pinned_webpki_roots(vec![
                crate::key_schedule::tests::test_pki(&["api.oracle.example"], false).root_der,
            ])
            .unwrap();
            let pinned_policy = crate::key_schedule::test_server::pin_policy();
            SessionAttestation::issue(
                &self.public_key,
                NOW,
                &s.client_hello,
                &s.server_hello,
                &s.flight,
                shts,
                Tls13Direction::Server,
                s.seq,
                &aad,
                &s.ciphertext,
                &s.tag,
                if accept_certificate {
                    &pinned_policy
                } else {
                    // A policy pinning another root refuses the real flight.
                    &stranger_policy
                },
                |message, context| ml_dsa_sign_deterministic(&self.signing_key, message, context),
            )
        }

        fn attest(&self, s: &Session) -> SessionAttestation {
            self.attest_with(s, &s.shts, true).unwrap()
        }

        fn policy(&self) -> SessionPolicy {
            SessionPolicy {
                proxy_key_hash: proxy_key_hash(&self.public_key),
                sni_hostname: SNI.to_vec(),
                min_timestamp: NOW - 60,
                max_timestamp: NOW + 60,
                expected_record_seq: None,
            }
        }
    }

    fn find(haystack: &[u8], needle: &[u8]) -> Range<usize> {
        let at = haystack.windows(needle.len()).position(|w| w == needle).unwrap();
        at..at + needle.len()
    }

    fn response(chunked: bool) -> Vec<u8> {
        let body = format!(
            "{{\"note\":\"x\\\",\\\"price_e6\\\":999999,\\\"y\\\":\\\"\",\"email\":\"{}\",\"price_e6\":187420000}}",
            String::from_utf8_lossy(EMAIL)
        );
        let cookie = String::from_utf8_lossy(COOKIE);
        if chunked {
            let (a, b) = body.split_at(20);
            format!(
                "HTTP/1.1 200 OK\r\nSet-Cookie: {cookie}\r\nTransfer-Encoding: chunked\r\n\r\n{:x}\r\n{a}\r\n{:x}\r\n{b}\r\n0\r\n\r\n",
                a.len(),
                b.len()
            )
            .into_bytes()
        } else {
            format!("HTTP/1.1 200 OK\r\nSet-Cookie: {cookie}\r\nContent-Length: {}\r\n\r\n{body}", body.len()).into_bytes()
        }
    }

    fn prove(s: &Session, attestation: &SessionAttestation, rng_seed: u8) -> Result<SessionResponseReceipt, ZkTlsError> {
        let headers = hideable_response_header_values(&s.plaintext).unwrap();
        assert_eq!(headers, vec![find(&s.plaintext, COOKIE)]);
        prove_session_response(
            &s.handshake_secret,
            &s.ciphertext,
            &s.tag,
            &s.plaintext,
            &headers,
            &[find(&s.plaintext, EMAIL)],
            &[Key(b"price_e6")],
            attestation,
            PROFILE,
            &mut XofRng::from_seed([rng_seed; 32]),
        )
    }

    /// The complete serialized proofs, not merely their commitments or verification verdicts, are
    /// independent of automatic Vulkan dispatch. A real device must report GPU work; without one,
    /// Auto still exercises its explicit no-device path against the same Off reference bytes.
    #[cfg(feature = "vulkan")]
    #[test]
    fn vulkan_auto_word_and_session_proofs_are_byte_identical_to_cpu() {
        use dsig_slab::gpu::{GpuPolicy, auto_gpu_available, auto_gpu_stats, gpu_policy, set_gpu_policy};

        struct RestorePolicy(GpuPolicy);
        impl Drop for RestorePolicy {
            fn drop(&mut self) {
                set_gpu_policy(self.0);
            }
        }
        let _restore = RestorePolicy(gpu_policy());

        let key = [0x6Bu8; 32];
        let nonce = *b"vk_parity001";
        let pt: Vec<u8> = (0..176).map(|i| (i as u8).wrapping_mul(37).wrapping_add(11)).collect();
        let aad = tls13_record_aad(pt.len()).unwrap();
        let (ct, tag) = chacha20_poly1305_encrypt(&key, &nonce, &aad, &pt);
        let word_proof = || {
            crate::prove_word_spine(
                &key,
                &nonce,
                &aad,
                &ct,
                &tag,
                &pt,
                &[],
                &[],
                None,
                BinZkProfile::Everyday80,
                &mut XofRng::from_seed([0xA7; 32]),
            )
            .unwrap()
            .to_bytes()
        };
        let notary = Notary::new(0xA6);
        let s = session([0x42; 32], &response(false), 0, 2);
        let attestation = notary.attest(&s);
        let session_proof = || prove(&s, &attestation, 9).unwrap().receipt.to_bytes();

        set_gpu_policy(GpuPolicy::Off);
        let word_cpu = word_proof();
        let session_cpu = session_proof();

        set_gpu_policy(GpuPolicy::Auto);
        let before = auto_gpu_stats();
        let word_auto = word_proof();
        let session_auto = session_proof();
        assert_eq!(word_auto, word_cpu, "Auto word-spine proof bytes differ from GpuPolicy::Off");
        assert_eq!(session_auto, session_cpu, "Auto session-response proof bytes differ from GpuPolicy::Off");
        if auto_gpu_available() {
            let after = auto_gpu_stats();
            assert!(
                after.dense_sessions_started > before.dense_sessions_started,
                "a Vulkan device is present, but neither proof dispatched a GPU sumcheck: {after:?}"
            );
            assert_eq!(
                after.cpu_fallbacks, before.cpu_fallbacks,
                "automatic CPU fallback hid the GPU path this parity test must exercise: {after:?}"
            );
        } else {
            eprintln!("no suitable Vulkan device: compared Auto's no-device path with Off");
        }
    }

    #[test]
    fn a_bound_response_verifies_and_shows_neither_cookie_nor_email() {
        let notary = Notary::new(1);
        for (chunked, padding) in [(false, 0), (true, 5)] {
            let s = session([0x42; 32], &response(chunked), padding, 2);
            let receipt = prove(&s, &notary.attest(&s), 9).unwrap();
            let claim =
                verify_session_response(&notary.policy(), &s.ciphertext, &s.tag, &[Key(b"price_e6")], PROFILE, &receipt)
                    .unwrap();
            assert_eq!(claim.value, b"187420000");
            assert_eq!(claim.kind, JsonKind::Number);
            for secret in [COOKIE, EMAIL] {
                assert!(!receipt.template.windows(secret.len()).any(|w| w == secret));
            }
            // The escaped look-alike inside `note` is not the member.
            assert!(String::from_utf8_lossy(&receipt.template).contains("999999"));
            // Another path, another record and another sequence number are other statements.
            let policy = notary.policy();
            assert!(verify_session_response(&policy, &s.ciphertext, &s.tag, &[Key(b"missing")], PROFILE, &receipt).is_err());
            let mut bent = s.ciphertext.clone();
            bent[40] ^= 1;
            assert!(verify_session_response(&policy, &bent, &s.tag, &[Key(b"price_e6")], PROFILE, &receipt).is_err());
            let pinned = SessionPolicy { expected_record_seq: Some(3), ..policy.clone() };
            assert!(verify_session_response(&pinned, &s.ciphertext, &s.tag, &[Key(b"price_e6")], PROFILE, &receipt).is_err());
            // A template that shows other bytes than the record carries.
            let mut forged = receipt.clone();
            let price = find(&forged.template, b"187420000");
            forged.template[price.start] = b'9';
            assert!(verify_session_response(&policy, &s.ciphertext, &s.tag, &[Key(b"price_e6")], PROFILE, &forged).is_err());
            // A hidden range the proof was not made for.
            let mut widened = receipt.clone();
            widened.hidden_json_strings[0].end -= 1;
            assert!(verify_session_response(&policy, &s.ciphertext, &s.tag, &[Key(b"price_e6")], PROFILE, &widened).is_err());
        }
    }

    /// The forgery a free key allows: the client encrypts a response of its own under a key of
    /// its own choosing. Bound to the handshake there is no such key to choose.
    #[test]
    fn a_record_under_a_key_outside_the_schedule_cannot_be_proved() {
        let notary = Notary::new(1);
        let honest = session([0x42; 32], &response(false), 0, 2);
        // The same wire handshake, a record sealed under another secret's keys.
        let mut forged = session([0x43; 32], &response(false), 0, 2);
        forged.client_hello = honest.client_hello.clone();
        forged.server_hello = honest.server_hello.clone();
        forged.flight = honest.flight.clone();
        forged.shts = honest.shts;
        let attestation = notary.attest(&forged);
        // With the session's real secret the record does not open; with the forger's, `SHTS` is
        // not what the notary signed.
        forged.handshake_secret = honest.handshake_secret;
        assert!(prove(&forged, &attestation, 9).is_err());
        forged.handshake_secret = [0x43; 32];
        assert!(prove(&forged, &attestation, 9).is_err());
    }

    #[test]
    fn the_notary_refuses_a_flight_it_cannot_authenticate() {
        let notary = Notary::new(1);
        let s = session([0x42; 32], &response(false), 0, 0);
        assert!(notary.attest_with(&s, &s.shts, false).is_err());
        assert!(notary.attest_with(&s, &[0x99; 32], true).is_err());
        let attestation = notary.attest(&s);
        let other = Notary::new(2);
        assert!(other.policy().admits(&attestation).is_err());
        let mut renamed = attestation.clone();
        renamed.sni_hostname = b"evil.oracle.example".to_vec();
        let aad = tls13_record_aad(s.ciphertext.len()).unwrap();
        assert!(renamed.verify(&aad, &s.ciphertext, &s.tag).is_err());
        let mut reseq = attestation;
        reseq.binding.record_seq += 1;
        assert!(reseq.verify(&aad, &s.ciphertext, &s.tag).is_err());
    }

    #[test]
    fn hidden_bytes_outside_their_class_or_place_are_refused() {
        let notary = Notary::new(1);
        let s = session([0x42; 32], &response(false), 0, 2);
        let attestation = notary.attest(&s);
        let mut rng = XofRng::from_seed([3; 32]);
        let mut try_hide = |headers: &[Range<usize>], strings: &[Range<usize>]| {
            prove_session_response(
                &s.handshake_secret,
                &s.ciphertext,
                &s.tag,
                &s.plaintext,
                headers,
                strings,
                &[Key(b"price_e6")],
                &attestation,
                PROFILE,
                &mut rng,
            )
        };
        // The price itself, a key, the escaped quote inside `note`, a `Content-Length` value.
        assert!(try_hide(&[], &[find(&s.plaintext, b"187420000")]).is_err());
        assert!(try_hide(&[], &[find(&s.plaintext, b"email")]).is_err());
        assert!(try_hide(&[], &[find(&s.plaintext, b"x\\\"")]).is_err());
        let length = find(&s.plaintext, b"Content-Length: ");
        assert!(try_hide(&[length.end..length.end + 1], &[]).is_err());
        // A header value named as a JSON string, and the reverse.
        assert!(try_hide(&[], &[find(&s.plaintext, COOKIE)]).is_err());
        assert!(try_hide(&[find(&s.plaintext, EMAIL)], &[]).is_err());
    }

    mod exchange {
        use super::*;
        use crate::key_schedule::application_traffic_secret;
        use crate::threshold_notary::tests::{Committee, Session as ExchangeSession, committee, seal};
        use crate::threshold_notary::{NotarySignature, THRESHOLD_SESSION_DOMAIN, reconstruct_handshake_secret};

        const BEARER: &[u8] = b"Bearer sk_live_9c1d";
        const POST_BODY: &[u8] = b"{\"mint\":\"SOL\",\"side\":\"bid\"}";

        fn get_request() -> Vec<u8> {
            format!(
                "GET /v1/price HTTP/1.1\r\nHost: api.oracle.example\r\nAuthorization: {}\r\nContent-Length: 0\r\n\r\n",
                String::from_utf8_lossy(BEARER)
            )
            .into_bytes()
        }

        fn post_request() -> Vec<u8> {
            let mut r = format!(
                "POST /v1/quote HTTP/1.1\r\nHost: api.oracle.example\r\nContent-Length: {}\r\n\r\n",
                POST_BODY.len()
            )
            .into_bytes();
            r.extend_from_slice(POST_BODY);
            r
        }

        fn policy(c: &Committee) -> ThresholdSessionPolicy {
            ThresholdSessionPolicy {
                committee: c.committee.clone(),
                sni_hostname: SNI.to_vec(),
                min_timestamp: NOW - 60,
                max_timestamp: NOW + 60,
                expected_request_commitment: Some(request_commitment(b"GET /v1/price")),
            }
        }

        /// The deferred-release flow: `signers` attest the wire, release their shares, and the
        /// client reconstructs the handshake secret it never held.
        fn quorum_and_secret(c: &mut Committee, s: &ExchangeSession, signers: &[usize]) -> (ThresholdSessionAttestation, [u8; 32]) {
            let attestation = c.attest(s, signers);
            let releases: Vec<_> = signers.iter().map(|&i| c.release(i, &attestation).unwrap()).collect();
            let reconstruction = reconstruct_handshake_secret(&c.committee, &attestation.transcript, &releases).unwrap();
            (attestation, reconstruction.handshake_secret)
        }

        fn prove_get(
            c: &Committee,
            s: &ExchangeSession,
            attestation: &ThresholdSessionAttestation,
            handshake_secret: &[u8; 32],
        ) -> Result<SessionHttpExchangeReceipt, ZkTlsError> {
            let request_hidden = [find(&s.request_plaintext, BEARER)];
            let response_headers = hideable_response_header_values(&s.response_plaintext).unwrap();
            let response_strings = [find(&s.response_plaintext, EMAIL)];
            prove_session_exchange(
                handshake_secret,
                &c.committee,
                &s.wire,
                attestation,
                &SessionRequestOpening { inner_plaintext: &s.request_plaintext, hidden_header_values: &request_hidden, body_reveal: None },
                &SessionResponseOpening {
                    inner_plaintext: &s.response_plaintext,
                    hidden_header_values: &response_headers,
                    hidden_json_strings: &response_strings,
                },
                Some(&[Key(b"price_e6")][..]),
                PROFILE,
                &mut XofRng::from_seed([0x2E; 32]),
            )
        }

        #[test]
        fn a_threshold_notarized_get_exchange_verifies_under_one_handshake_secret() {
            let s = ExchangeSession::new([0x42; 32], &get_request(), &response(false));
            let mut c = committee(3, 5, &s.handshake_secret);
            let (attestation, handshake_secret) = quorum_and_secret(&mut c, &s, &[0, 2, 3]);
            let receipt = prove_get(&c, &s, &attestation, &handshake_secret).unwrap();
            let policy = policy(&c);
            let path: &[JsonPathSegment<'_>] = &[Key(b"price_e6")];
            let claim = verify_session_exchange(&policy, &s.wire, Some(path), PROFILE, &receipt).unwrap();
            assert_eq!(claim.request.method_and_target, b"GET /v1/price");
            assert_eq!(claim.value, Some((b"187420000".to_vec(), JsonKind::Number)));
            for secret in [BEARER, COOKIE, EMAIL] {
                assert!(!receipt.request_header_template.windows(secret.len()).any(|w| w == secret));
                assert!(!receipt.response_template.windows(secret.len()).any(|w| w == secret));
            }

            // Another pinned request, another server name.
            let other_request = ThresholdSessionPolicy { expected_request_commitment: Some(request_commitment(b"GET /echo")), ..policy.clone() };
            assert!(verify_session_exchange(&other_request, &s.wire, Some(path), PROFILE, &receipt).is_err());
            let other_host = ThresholdSessionPolicy { sni_hostname: b"evil.oracle.example".to_vec(), ..policy.clone() };
            assert!(verify_session_exchange(&other_host, &s.wire, Some(path), PROFILE, &receipt).is_err());
            // Fewer than t signatures.
            let mut short = receipt.clone();
            short.attestation.signatures.pop();
            assert!(verify_session_exchange(&policy, &s.wire, Some(path), PROFILE, &short).is_err());
            // A tampered request or response record.
            for flip in [0, 1] {
                let mut wire = s.wire.clone();
                let record = if flip == 0 { &mut wire.request } else { &mut wire.response };
                record.ciphertext[7] ^= 1;
                assert!(verify_session_exchange(&policy, &wire, Some(path), PROFILE, &receipt).is_err());
            }
            // The two proofs swapped: each is bound to its direction's key and its role.
            let mut swapped = receipt.clone();
            core::mem::swap(&mut swapped.request_receipt, &mut swapped.response_receipt);
            assert!(verify_session_exchange(&policy, &s.wire, Some(path), PROFILE, &swapped).is_err());
            // A request template that shows another target.
            let mut retargeted = receipt.clone();
            let at = find(&retargeted.request_header_template, b"/v1/price").start;
            retargeted.request_header_template[at + 4] = b'x';
            assert!(verify_session_exchange(&policy, &s.wire, Some(path), PROFILE, &retargeted).is_err());
            // A response template showing another price.
            let mut forged = receipt.clone();
            let price = find(&forged.response_template, b"187420000");
            forged.response_template[price.start] = b'9';
            assert!(verify_session_exchange(&policy, &s.wire, Some(path), PROFILE, &forged).is_err());
        }

        #[test]
        fn a_post_exchange_with_a_shown_body_and_no_json_path_verifies_for_one_of_one() {
            let s = ExchangeSession::new([0x24; 32], &post_request(), &response(true));
            let mut c = committee(1, 1, &s.handshake_secret);
            let (attestation, handshake_secret) = quorum_and_secret(&mut c, &s, &[0]);
            let receipt = prove_session_exchange(
                &handshake_secret,
                &c.committee,
                &s.wire,
                &attestation,
                &SessionRequestOpening {
                    inner_plaintext: &s.request_plaintext,
                    hidden_header_values: &[],
                    body_reveal: Some(0..POST_BODY.len()),
                },
                &SessionResponseOpening { inner_plaintext: &s.response_plaintext, hidden_header_values: &[], hidden_json_strings: &[] },
                None,
                PROFILE,
                &mut XofRng::from_seed([0x2F; 32]),
            )
            .unwrap();
            let policy = ThresholdSessionPolicy {
                expected_request_commitment: Some(request_commitment(b"POST /v1/quote")),
                ..policy(&c)
            };
            let claim = verify_session_exchange(&policy, &s.wire, None, PROFILE, &receipt).unwrap();
            assert_eq!(claim.request_body_reveal, Some((0, POST_BODY.to_vec())));
            assert_eq!(claim.value, None);
            // Another body shown than the record carries.
            let mut bent = receipt.clone();
            bent.request_body_reveal.as_mut().unwrap().1[2] ^= 1;
            assert!(verify_session_exchange(&policy, &s.wire, None, PROFILE, &bent).is_err());
        }

        /// After exchange 0's shares are out the client holds the server's application key and can
        /// seal "server" records at any later sequence number. A second exchange on the session is
        /// refused by a member that never signed, by a member that released, and by the verifier,
        /// even with `t` signatures over it and real record proofs under the derived keys.
        #[test]
        fn threshold_second_exchange_after_release_is_refused_by_members_and_verifier() {
            let s = ExchangeSession::new([0x42; 32], &get_request(), &response(false));
            let mut c = committee(3, 5, &s.handshake_secret);
            let (first, handshake_secret) = quorum_and_secret(&mut c, &s, &[0, 1, 2]);
            assert_eq!(handshake_secret, s.handshake_secret);

            // The client seals a second exchange itself: its request at client record 1 and a
            // forged response at server record 1, under the keys the reconstructed secret derives.
            let cats = application_traffic_secret(&handshake_secret, Tls13Direction::Client, &s.handshake_hash);
            let sats = application_traffic_secret(&handshake_secret, Tls13Direction::Server, &s.handshake_hash);
            let mut forged_plaintext = s.response_plaintext.clone();
            let price = find(&forged_plaintext, b"187420000");
            forged_plaintext[price.start] = b'9';
            let wire = ExchangeWire {
                request_seq: 1,
                request: seal(&cats, 1, &s.request_plaintext),
                response_seq: 1,
                response: seal(&sats, 1, &forged_plaintext),
            };
            let mut observation = s.observation();
            observation.wire = wire.clone();

            // Member 3 has signed nothing and seen no release: it refuses the later records, and a
            // forged first response record paired with a later request alike.
            assert!(c.sign(3, &s, &observation).is_err());
            let mut half = s.observation();
            half.wire.response_seq = 1;
            half.wire.response = wire.response.clone();
            assert!(c.sign(3, &s, &half).is_err());
            // Member 0 released: it signs nothing more, not even the first exchange again.
            assert!(c.sign(0, &s, &s.observation()).is_err());

            // `t` signatures over the second exchange, as corrupt members (or members running a
            // signer without the rule) would give them, and proofs of both records under the
            // derived keys at record 1.
            let (request_digest, response_digest) = wire.record_digests().unwrap();
            let transcript = SessionExchangeTranscript {
                request_seq: 1,
                request_digest,
                response_seq: 1,
                response_digest,
                ..first.transcript.clone()
            };
            let message = transcript.signing_message();
            let signatures = first
                .signatures
                .iter()
                .map(|s| NotarySignature {
                    member: s.member,
                    public_key: s.public_key.clone(),
                    signature: ml_dsa_sign_deterministic(&c.members[s.member].signing_key, &message, THRESHOLD_SESSION_DOMAIN)
                        .unwrap(),
                })
                .collect();
            let second = ThresholdSessionAttestation::assemble(transcript, signatures);
            let request_hidden = [find(&s.request_plaintext, BEARER)];
            let response_headers = hideable_response_header_values(&forged_plaintext).unwrap();
            let response_strings = [find(&forged_plaintext, EMAIL)];
            let request = SessionRequestOpening { inner_plaintext: &s.request_plaintext, hidden_header_values: &request_hidden, body_reveal: None };
            let response = SessionResponseOpening {
                inner_plaintext: &forged_plaintext,
                hidden_header_values: &response_headers,
                hidden_json_strings: &response_strings,
            };
            let path: &[JsonPathSegment<'_>] = &[Key(b"price_e6")];
            let receipt = prove_attested_exchange(
                &handshake_secret,
                &second.transcript.digest(),
                &wire,
                &second,
                &request,
                &response,
                Some(path),
                PROFILE,
                &mut XofRng::from_seed([0x30; 32]),
            )
            .unwrap();
            let err = verify_session_exchange(&policy(&c), &wire, Some(path), PROFILE, &receipt).unwrap_err();
            assert!(matches!(err, ZkTlsError::Provenance(ref why) if why.contains("one exchange")), "{err:?}");
            let err = prove_session_exchange(
                &handshake_secret,
                &c.committee,
                &wire,
                &second,
                &request,
                &response,
                Some(path),
                PROFILE,
                &mut XofRng::from_seed([0x30; 32]),
            )
            .unwrap_err();
            assert!(matches!(err, ZkTlsError::Provenance(ref why) if why.contains("one exchange")), "{err:?}");
        }

        /// Before release the client holds no server key: a response it seals under a key of its
        /// own and has injected on the path is signed by the quorum as relayed, and then cannot be
        /// proved, under the reconstructed secret or any other.
        #[test]
        fn a_client_forged_response_before_release_cannot_be_proved() {
            let mut s = ExchangeSession::new([0x42; 32], &get_request(), &response(false));
            let mut forged_plaintext = s.response_plaintext.clone();
            let price = find(&forged_plaintext, b"187420000");
            forged_plaintext[price.start] = b'9';
            let client_guess = application_traffic_secret(&[0x43; 32], Tls13Direction::Server, &s.handshake_hash);
            s.wire.response = seal(&client_guess, 0, &forged_plaintext);
            s.response_plaintext = forged_plaintext;
            let mut c = committee(2, 3, &s.handshake_secret);
            let (attestation, handshake_secret) = quorum_and_secret(&mut c, &s, &[0, 1]);
            // Under the session's secret the record does not open; the client's own secret does
            // not derive the signed `SHTS`. Both fail at the witness, past every framing check.
            for secret in [handshake_secret, [0x43; 32]] {
                let err = prove_get(&c, &s, &attestation, &secret).unwrap_err();
                assert!(matches!(err, ZkTlsError::Witness(_)), "{err:?}");
            }
        }
    }
}
