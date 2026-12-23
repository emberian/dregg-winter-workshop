//! Provenance for an oracle record: a co-signing TLS proxy's post-quantum attestation that the
//! record was on the wire, bound into the proof of what the record says.
//!
//! A proof about a `ChaCha20-Poly1305` record alone proves "I know a key under which this
//! ciphertext opens to this plaintext". TLS 1.3 record keys are symmetric and the client holds
//! them, so a client can encrypt any response it likes under a key of its own and prove that.
//! What makes a record the server's is a party that saw it arrive.
//!
//! The proxy relays the TLS connection and never holds a session key. It reads the server name
//! from `ClientHello`, and for a server record it relays it signs, with `ML-DSA-44`,
//!
//! ```text
//! "PZKTLS/PROXY/v2" || len16(sni) || sni || timestamp_unix_s || record_seq || request_commitment || H(nonce, aad, ciphertext, tag)
//! ```
//!
//! ([`proxy_signing_message`]) before the client proves anything about the record. The nonce is
//! the client's word (it comes from a secret IV); signing it fixes it before the proof exists.
//!
//! [`prove_notarized_oracle_response`] then proves, on the word spine, that the attested record
//! opens under a hidden key to a plaintext whose header window, one slice of the body and
//! trailing content-type byte are public, and binds the proxy's key hash, the server name, the
//! timestamp, the record sequence number and the signed transcript digest into the proof's
//! statement. [`verify_notarized_oracle_response`] accepts only an attestation by the pinned
//! proxy key, for the pinned server name, inside the freshness window, over exactly this record;
//! a header window that passes [`crate::http::check_http11_response_framing`]; and the proof.
//!
//! Limits. The key and the nonce are the client's word. The proxy sees ciphertext only: it
//! cannot check the nonce (a TLS 1.3 nonce comes from a secret IV and is never on the wire), and
//! the `request_commitment` of [`ProxyTranscriptAttestation`] is what the client told it, not
//! something it read. A caveat that pins no request accepts the all-zero wildcard; a pinned
//! request never does. The response's headers are public to the verifier. The body outside the
//! attested slice, and the key, stay hidden.
//!
//! What a receipt of this module proves about the key is only that *some* key and the signed
//! nonce open the attested `(ciphertext, tag)` to a plaintext with the public parts. That is not
//! a statement about the session's key, and it does not reduce to forging a 128-bit tag:
//! `ChaCha20-Poly1305` is not key-committing. A client that can influence a block of the
//! response finds a second opening in about `2^32` work (Dodis et al., CRYPTO 2018; Albertini et
//! al., USENIX Security 2022); for a response fixed in advance a second key costs about `2^128`
//! classical and `2^64` quantum search, less than [`BinZkProfile::Standard128`] claims elsewhere.
//! What limits the search here is the public header window and slice the other opening must
//! also carry, which is a property of the response's shape and not a proved bound.
//! [`crate::session`] removes the search instead: there the key and nonce are derived in the
//! proof from the handshake by RFC 8446's `HKDF-SHA256` key schedule.

use core::ops::Range;

use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN, mldsa44_verify};
use dsig_field::keccak::digest50_framed as digest50;
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::sha256;

use crate::http::{
    HttpRequestFraming, HttpResponseFraming, check_http11_request_framing, check_http11_response_framing,
    check_tls13_http_response, redact_tls13_http_request,
};
use crate::{
    BinZkProfile, TLS13_APP_DATA_CONTENT_TYPE, WordChaChaPolyReceipt, ZkTlsError, prove_word_spine, tls13_record_aad,
    verify_word_spine,
};

/// Domain of the proxy's signed message, and the `ML-DSA` context string it signs under.
pub const PROXY_ATTESTATION_DOMAIN: &[u8] = b"PZKTLS/PROXY/v2";
/// Domain of one proxy attestation binding the client request and server response records of a
/// single TLS connection; also used as its `ML-DSA` context string.
pub const PROXY_EXCHANGE_ATTESTATION_DOMAIN: &[u8] = b"PZKTLS/EXCH/v1";
pub const REQUEST_COMMITMENT_DOMAIN: &[u8] = b"PZKTLS/REQ/v1";

/// Longest server name a proxy attests (RFC 1035 §2.3.4 without the trailing dot).
pub const MAX_SNI_LEN: usize = 253;

/// A 50-byte `TurboSHAKE256` digest: collision resistance above 128 bits against quantum search.
pub type Digest50 = [u8; 50];

fn provenance<T>(why: &str) -> Result<T, ZkTlsError> {
    Err(ZkTlsError::Provenance(why.into()))
}

/// The digest of a TLS record as it crossed the wire: `H(nonce, aad, ciphertext, tag)`.
pub fn record_digest(nonce: &[u8; 12], aad: &[u8], ciphertext: &[u8], tag: &[u8; 16]) -> Digest50 {
    digest50(b"PZKTLS/PROXY/v2/record", &[nonce, aad, ciphertext, tag])
}

/// Commit to the exact request method and target the proxy observed, for example `GET /v1/price`.
/// No normalization is performed: `/echo` and `/v1/price` are distinct even on one SNI host.
pub fn request_commitment(method_and_target: &[u8]) -> [u8; 32] {
    let mut data = Vec::with_capacity(REQUEST_COMMITMENT_DOMAIN.len() + method_and_target.len());
    data.extend_from_slice(REQUEST_COMMITMENT_DOMAIN);
    data.extend_from_slice(method_and_target);
    sha256(&data)
}

/// The hash of a proxy's `ML-DSA-44` public key, as a caveat or policy pins it.
pub fn proxy_key_hash(proxy_public_key: &[u8]) -> Digest50 {
    digest50(b"PZKTLS/PROXY/v2/key", &[proxy_public_key])
}

/// A server name in the one form a proxy attests: lowercase letters, digits, `-` and `.`, with
/// non-empty labels.
pub(crate) fn sni_is_canonical(sni: &[u8]) -> bool {
    !sni.is_empty()
        && sni.len() <= MAX_SNI_LEN
        && sni.split(|&b| b == b'.').all(|label| {
            !label.is_empty() && label.iter().all(|&b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
        })
}

/// The message a proxy signs for one relayed server record.
pub fn proxy_signing_message(
    sni_hostname: &[u8],
    timestamp_unix_s: u64,
    record_seq: u64,
    request_commitment: &[u8; 32],
    record_digest: &Digest50,
) -> Vec<u8> {
    let mut m = Vec::with_capacity(PROXY_ATTESTATION_DOMAIN.len() + 2 + sni_hostname.len() + 16 + 32 + 50);
    m.extend_from_slice(PROXY_ATTESTATION_DOMAIN);
    m.extend_from_slice(&(sni_hostname.len() as u16).to_le_bytes());
    m.extend_from_slice(sni_hostname);
    m.extend_from_slice(&timestamp_unix_s.to_le_bytes());
    m.extend_from_slice(&record_seq.to_le_bytes());
    m.extend_from_slice(request_commitment);
    m.extend_from_slice(record_digest);
    m
}

/// A co-signing proxy's word that it relayed one server record of a TLS 1.3 connection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProxyTranscriptAttestation {
    /// The proxy's `ML-DSA-44` public key.
    pub proxy_public_key: Vec<u8>,
    /// The server name of the connection's `ClientHello`.
    pub sni_hostname: Vec<u8>,
    /// When the proxy relayed the record.
    pub timestamp_unix_s: u64,
    /// The record's position among the server's records of the connection.
    pub record_seq: u64,
    /// SHA-256 commitment to the observed request method and target. Zero is a wildcard that can
    /// satisfy only a policy whose `expected_request_commitment` is `None`.
    pub request_commitment: [u8; 32],
    /// `ML-DSA-44` signature over [`proxy_signing_message`].
    pub signature: Vec<u8>,
}

impl ProxyTranscriptAttestation {
    /// Attest a relayed record. `sign(message, context)` is the proxy's `ML-DSA-44` signer for
    /// `proxy_public_key`; the result is checked before it is returned.
    #[allow(clippy::too_many_arguments)]
    pub fn issue(
        proxy_public_key: &[u8],
        sni_hostname: &[u8],
        timestamp_unix_s: u64,
        record_seq: u64,
        request_commitment: [u8; 32],
        nonce: &[u8; 12],
        aad: &[u8],
        ciphertext: &[u8],
        tag: &[u8; 16],
        sign: impl FnOnce(&[u8], &[u8]) -> Option<Vec<u8>>,
    ) -> Result<Self, ZkTlsError> {
        if !sni_is_canonical(sni_hostname) {
            return provenance("the server name is not a canonical lowercase hostname");
        }
        let message = proxy_signing_message(
            sni_hostname,
            timestamp_unix_s,
            record_seq,
            &request_commitment,
            &record_digest(nonce, aad, ciphertext, tag),
        );
        let Some(signature) = sign(&message, PROXY_ATTESTATION_DOMAIN) else {
            return provenance("the proxy's signer refused the message");
        };
        let attestation = Self {
            proxy_public_key: proxy_public_key.to_vec(),
            sni_hostname: sni_hostname.to_vec(),
            timestamp_unix_s,
            record_seq,
            request_commitment,
            signature,
        };
        attestation.verify(nonce, aad, ciphertext, tag)?;
        Ok(attestation)
    }

    /// The hash of this attestation's proxy key.
    pub fn proxy_key_hash(&self) -> Digest50 {
        proxy_key_hash(&self.proxy_public_key)
    }

    /// The digest of the message this attestation signs for the record `(nonce, aad, ciphertext,
    /// tag)`: the commitment to the wire transcript that proofs and discharges bind.
    pub fn transcript_digest(&self, nonce: &[u8; 12], aad: &[u8], ciphertext: &[u8], tag: &[u8; 16]) -> Digest50 {
        let message = proxy_signing_message(
            &self.sni_hostname,
            self.timestamp_unix_s,
            self.record_seq,
            &self.request_commitment,
            &record_digest(nonce, aad, ciphertext, tag),
        );
        digest50(b"PZKTLS/PROXY/v2/transcript", &[&message])
    }

    /// Check that the proxy key of this attestation signed for exactly this record, and return
    /// the transcript digest. Whether that key is one to trust is [`ProxyProvenancePolicy`]'s
    /// question.
    pub fn verify(&self, nonce: &[u8; 12], aad: &[u8], ciphertext: &[u8], tag: &[u8; 16]) -> Result<Digest50, ZkTlsError> {
        if self.proxy_public_key.len() != MLDSA44_PK_LEN || self.signature.len() != MLDSA44_SIG_LEN {
            return provenance("the proxy key or signature is not ML-DSA-44 sized");
        }
        if !sni_is_canonical(&self.sni_hostname) {
            return provenance("the server name is not a canonical lowercase hostname");
        }
        let message = proxy_signing_message(
            &self.sni_hostname,
            self.timestamp_unix_s,
            self.record_seq,
            &self.request_commitment,
            &record_digest(nonce, aad, ciphertext, tag),
        );
        if !mldsa44_verify(&self.proxy_public_key, &message, PROXY_ATTESTATION_DOMAIN, &self.signature) {
            return provenance("the proxy did not sign this record");
        }
        Ok(digest50(b"PZKTLS/PROXY/v2/transcript", &[&message]))
    }

    /// The provenance part of a proof's statement: everything the attestation says, and the key
    /// that says it.
    fn statement_bytes(&self, transcript_digest: &Digest50) -> Vec<u8> {
        let mut out = Vec::with_capacity(150 + self.sni_hostname.len());
        out.extend_from_slice(&self.proxy_key_hash());
        out.extend_from_slice(&(self.sni_hostname.len() as u16).to_le_bytes());
        out.extend_from_slice(&self.sni_hostname);
        out.extend_from_slice(&self.timestamp_unix_s.to_le_bytes());
        out.extend_from_slice(&self.record_seq.to_le_bytes());
        out.extend_from_slice(&self.request_commitment);
        out.extend_from_slice(transcript_digest);
        out
    }
}

/// Whose attestation a relying party accepts, for which server, and how fresh.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProxyProvenancePolicy {
    /// [`proxy_key_hash`] of the one proxy key trusted.
    pub proxy_key_hash: Digest50,
    /// The server name the connection must have been opened to.
    pub sni_hostname: Vec<u8>,
    /// The attested timestamp must lie in `min_timestamp..=max_timestamp`.
    pub min_timestamp: u64,
    pub max_timestamp: u64,
    /// Exact request commitment required. `Some([0; 32])` is invalid: a wildcard is not a pin.
    pub expected_request_commitment: Option<[u8; 32]>,
    /// Exact server-record sequence required, preventing trailing/out-of-order record substitution.
    pub expected_record_seq: Option<u64>,
}

impl ProxyProvenancePolicy {
    fn admits_claims(
        &self,
        proxy_key_hash: &Digest50,
        sni_hostname: &[u8],
        timestamp_unix_s: u64,
        observed_request_commitment: [u8; 32],
        response_record_seq: u64,
    ) -> Result<(), ZkTlsError> {
        if proxy_key_hash != &self.proxy_key_hash {
            return provenance("the attestation is not by the pinned proxy key");
        }
        if sni_hostname != self.sni_hostname {
            return provenance("the attestation is for another server name");
        }
        if !(self.min_timestamp..=self.max_timestamp).contains(&timestamp_unix_s) {
            return provenance("the attested timestamp is outside the freshness window");
        }
        if let Some(expected) = self.expected_request_commitment {
            if expected == [0u8; 32] {
                return provenance("a pinned request commitment cannot be the wildcard");
            }
            if observed_request_commitment == [0u8; 32] {
                return provenance("a wildcard request cannot satisfy a pinned request commitment");
            }
            if observed_request_commitment != expected {
                return provenance("the attestation is for another request method or target");
            }
        }
        if self.expected_record_seq.is_some_and(|expected| response_record_seq != expected) {
            return provenance("the attested record sequence is not the pinned sequence");
        }
        Ok(())
    }

    /// Check the attestation's claims against this policy. The signature is
    /// [`ProxyTranscriptAttestation::verify`]'s to check.
    pub fn admits(&self, attestation: &ProxyTranscriptAttestation) -> Result<(), ZkTlsError> {
        self.admits_claims(
            &attestation.proxy_key_hash(),
            &attestation.sni_hostname,
            attestation.timestamp_unix_s,
            attestation.request_commitment,
            attestation.record_seq,
        )
    }

    /// Check an exchange against the same single-proxy terms. Unlike the legacy response-only
    /// path, the request commitment is computed from the method and target opened inside the proof.
    pub fn admits_exchange(
        &self,
        attestation: &ProxyExchangeAttestation,
        method_and_target: &[u8],
    ) -> Result<(), ZkTlsError> {
        self.admits_claims(
            &attestation.proxy_key_hash(),
            &attestation.sni_hostname,
            attestation.timestamp_unix_s,
            request_commitment(method_and_target),
            attestation.response_record_seq,
        )
    }
}

/// A proof that a proxy-attested TLS 1.3 record is one framing-valid HTTP `200 OK` response
/// carrying given bytes in its body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NotarizedOracleReceipt {
    pub attestation: ProxyTranscriptAttestation,
    /// The response's status line and headers, through the `\r\n\r\n` that ends them.
    pub header_window: Vec<u8>,
    pub receipt: WordChaChaPolyReceipt,
}

/// Prove the public parts of a record at the given offsets, bound to `attestation`. No check of
/// the plaintext's framing is made here.
#[allow(clippy::too_many_arguments)]
fn prove_bound(
    key: &[u8; 32],
    nonce: &[u8; 12],
    ciphertext: &[u8],
    tag: &[u8; 16],
    inner_plaintext: &[u8],
    body_offset: usize,
    slice: Range<usize>,
    attestation: &ProxyTranscriptAttestation,
    profile: BinZkProfile,
    rng: &mut XofRng,
) -> Result<NotarizedOracleReceipt, ZkTlsError> {
    let aad = tls13_record_aad(inner_plaintext.len())?;
    let transcript_digest = attestation.verify(nonce, &aad, ciphertext, tag)?;
    let last = inner_plaintext.len() - 1;
    let reveals: [(usize, &[u8]); 3] = [
        (0, &inner_plaintext[..body_offset]),
        (slice.start, &inner_plaintext[slice]),
        (last, &inner_plaintext[last..]),
    ];
    let receipt = prove_word_spine(
        key,
        nonce,
        &aad,
        ciphertext,
        tag,
        inner_plaintext,
        &reveals,
        &[],
        Some(&attestation.statement_bytes(&transcript_digest)),
        profile,
        rng,
    )?;
    Ok(NotarizedOracleReceipt {
        attestation: attestation.clone(),
        header_window: inner_plaintext[..body_offset].to_vec(),
        receipt,
    })
}

/// Prove that the record `(nonce, ciphertext, tag)` the proxy attested opens, under `key`, to
/// `inner_plaintext`: one framing-valid HTTP `200 OK` response (see [`crate::http`]) followed by
/// the `ApplicationData` content-type byte. The receipt makes public the header window and the
/// body bytes `body_slice` (offsets into the body); the key and the rest of the body stay hidden.
#[allow(clippy::too_many_arguments)]
pub fn prove_notarized_oracle_response(
    key: &[u8; 32],
    nonce: &[u8; 12],
    ciphertext: &[u8],
    tag: &[u8; 16],
    inner_plaintext: &[u8],
    body_slice: Range<usize>,
    attestation: &ProxyTranscriptAttestation,
    profile: BinZkProfile,
    rng: &mut XofRng,
) -> Result<NotarizedOracleReceipt, ZkTlsError> {
    let framing = check_tls13_http_response(inner_plaintext)?;
    if body_slice.is_empty() || body_slice.end > framing.content_length {
        return Err(ZkTlsError::InvalidStatement(format!(
            "body slice {body_slice:?} is empty or outside the {}-byte body",
            framing.content_length
        )));
    }
    let slice = framing.body_offset + body_slice.start..framing.body_offset + body_slice.end;
    prove_bound(key, nonce, ciphertext, tag, inner_plaintext, framing.body_offset, slice, attestation, profile, rng)
}

/// Verify a [`NotarizedOracleReceipt`] for the record `(nonce, ciphertext, tag)`: `policy` admits
/// its attestation, the attested proxy key signed for exactly this record, its header window is
/// a framing-valid HTTP `200 OK` response head whose body fills the rest of the record, and the
/// record opens, under a key its prover knows, to a plaintext with that header window, with
/// `attested_slice` at `body_slice_offset` of the body, and with the `ApplicationData`
/// content-type byte last. The cheap checks come first; the proof is verified last.
#[allow(clippy::too_many_arguments)]
pub fn verify_notarized_oracle_response(
    policy: &ProxyProvenancePolicy,
    nonce: &[u8; 12],
    ciphertext: &[u8],
    tag: &[u8; 16],
    body_slice_offset: usize,
    attested_slice: &[u8],
    profile: BinZkProfile,
    receipt: &NotarizedOracleReceipt,
) -> Result<HttpResponseFraming, ZkTlsError> {
    policy.admits(&receipt.attestation)?;
    let aad = tls13_record_aad(ciphertext.len())?;
    let transcript_digest = receipt.attestation.verify(nonce, &aad, ciphertext, tag)?;
    let framing = check_http11_response_framing(&receipt.header_window, ciphertext.len())?;
    match body_slice_offset.checked_add(attested_slice.len()) {
        Some(end) if !attested_slice.is_empty() && end <= framing.content_length => {}
        _ => {
            return Err(ZkTlsError::InvalidStatement(format!(
                "attested slice {body_slice_offset}+{} is empty or outside the {}-byte body",
                attested_slice.len(),
                framing.content_length
            )));
        }
    }
    let reveals: [(usize, &[u8]); 3] = [
        (0, &receipt.header_window),
        (framing.body_offset + body_slice_offset, attested_slice),
        (ciphertext.len() - 1, &[TLS13_APP_DATA_CONTENT_TYPE]),
    ];
    verify_word_spine(
        nonce,
        &aad,
        ciphertext,
        tag,
        ciphertext.len(),
        &reveals,
        &[],
        Some(&receipt.attestation.statement_bytes(&transcript_digest)),
        profile,
        &receipt.receipt,
    )?;
    Ok(framing)
}

/// The message a single proxy signs after relaying both directions of one HTTP exchange on one
/// TLS connection. It commits to ciphertexts only; the proxy needs no session key or plaintext.
pub fn proxy_exchange_signing_message(
    sni_hostname: &[u8],
    timestamp_unix_s: u64,
    request_record_seq: u64,
    request_record_digest: &Digest50,
    response_record_seq: u64,
    response_record_digest: &Digest50,
) -> Vec<u8> {
    let mut m = Vec::with_capacity(PROXY_EXCHANGE_ATTESTATION_DOMAIN.len() + 2 + sni_hostname.len() + 124);
    m.extend_from_slice(PROXY_EXCHANGE_ATTESTATION_DOMAIN);
    m.extend_from_slice(&(sni_hostname.len() as u16).to_le_bytes());
    m.extend_from_slice(sni_hostname);
    m.extend_from_slice(&timestamp_unix_s.to_le_bytes());
    m.extend_from_slice(&request_record_seq.to_le_bytes());
    m.extend_from_slice(request_record_digest);
    m.extend_from_slice(&response_record_seq.to_le_bytes());
    m.extend_from_slice(response_record_digest);
    m
}

/// A single proxy's `ML-DSA-44` attestation of the raw request and response wire records of one
/// TLS connection. There is deliberately no quorum or multi-attestation structure here.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProxyExchangeAttestation {
    pub proxy_public_key: Vec<u8>,
    pub sni_hostname: Vec<u8>,
    pub timestamp_unix_s: u64,
    pub request_record_seq: u64,
    pub response_record_seq: u64,
    pub signature: Vec<u8>,
}

#[derive(Clone, Copy)]
enum ExchangeRecordRole {
    Request,
    Response,
}

impl ProxyExchangeAttestation {
    /// Issue and self-check an exchange attestation over the two raw TLS records.
    #[allow(clippy::too_many_arguments)]
    pub fn issue(
        proxy_public_key: &[u8],
        sni_hostname: &[u8],
        timestamp_unix_s: u64,
        request_record_seq: u64,
        request_nonce: &[u8; 12],
        request_aad: &[u8],
        request_ciphertext: &[u8],
        request_tag: &[u8; 16],
        response_record_seq: u64,
        response_nonce: &[u8; 12],
        response_aad: &[u8],
        response_ciphertext: &[u8],
        response_tag: &[u8; 16],
        sign: impl FnOnce(&[u8], &[u8]) -> Option<Vec<u8>>,
    ) -> Result<Self, ZkTlsError> {
        if !sni_is_canonical(sni_hostname) {
            return provenance("the server name is not a canonical lowercase hostname");
        }
        let message = proxy_exchange_signing_message(
            sni_hostname,
            timestamp_unix_s,
            request_record_seq,
            &record_digest(request_nonce, request_aad, request_ciphertext, request_tag),
            response_record_seq,
            &record_digest(response_nonce, response_aad, response_ciphertext, response_tag),
        );
        let Some(signature) = sign(&message, PROXY_EXCHANGE_ATTESTATION_DOMAIN) else {
            return provenance("the proxy's signer refused the exchange message");
        };
        let attestation = Self {
            proxy_public_key: proxy_public_key.to_vec(),
            sni_hostname: sni_hostname.to_vec(),
            timestamp_unix_s,
            request_record_seq,
            response_record_seq,
            signature,
        };
        attestation.verify(
            request_nonce,
            request_aad,
            request_ciphertext,
            request_tag,
            response_nonce,
            response_aad,
            response_ciphertext,
            response_tag,
        )?;
        Ok(attestation)
    }

    pub fn proxy_key_hash(&self) -> Digest50 {
        proxy_key_hash(&self.proxy_public_key)
    }

    #[allow(clippy::too_many_arguments)]
    fn message_for_records(
        &self,
        request_nonce: &[u8; 12],
        request_aad: &[u8],
        request_ciphertext: &[u8],
        request_tag: &[u8; 16],
        response_nonce: &[u8; 12],
        response_aad: &[u8],
        response_ciphertext: &[u8],
        response_tag: &[u8; 16],
    ) -> Vec<u8> {
        proxy_exchange_signing_message(
            &self.sni_hostname,
            self.timestamp_unix_s,
            self.request_record_seq,
            &record_digest(request_nonce, request_aad, request_ciphertext, request_tag),
            self.response_record_seq,
            &record_digest(response_nonce, response_aad, response_ciphertext, response_tag),
        )
    }

    /// Commitment to the complete signed two-record wire exchange, used by Bushel discharge tags.
    #[allow(clippy::too_many_arguments)]
    pub fn transcript_digest(
        &self,
        request_nonce: &[u8; 12],
        request_aad: &[u8],
        request_ciphertext: &[u8],
        request_tag: &[u8; 16],
        response_nonce: &[u8; 12],
        response_aad: &[u8],
        response_ciphertext: &[u8],
        response_tag: &[u8; 16],
    ) -> Digest50 {
        let message = self.message_for_records(
            request_nonce,
            request_aad,
            request_ciphertext,
            request_tag,
            response_nonce,
            response_aad,
            response_ciphertext,
            response_tag,
        );
        digest50(b"PZKTLS/EXCH/v1/transcript", &[&message])
    }

    /// Verify the single proxy signature over exactly these request and response wire records.
    #[allow(clippy::too_many_arguments)]
    pub fn verify(
        &self,
        request_nonce: &[u8; 12],
        request_aad: &[u8],
        request_ciphertext: &[u8],
        request_tag: &[u8; 16],
        response_nonce: &[u8; 12],
        response_aad: &[u8],
        response_ciphertext: &[u8],
        response_tag: &[u8; 16],
    ) -> Result<Digest50, ZkTlsError> {
        if self.proxy_public_key.len() != MLDSA44_PK_LEN || self.signature.len() != MLDSA44_SIG_LEN {
            return provenance("the exchange proxy key or signature is not ML-DSA-44 sized");
        }
        if !sni_is_canonical(&self.sni_hostname) {
            return provenance("the server name is not a canonical lowercase hostname");
        }
        let message = self.message_for_records(
            request_nonce,
            request_aad,
            request_ciphertext,
            request_tag,
            response_nonce,
            response_aad,
            response_ciphertext,
            response_tag,
        );
        if !mldsa44_verify(&self.proxy_public_key, &message, PROXY_EXCHANGE_ATTESTATION_DOMAIN, &self.signature) {
            return provenance("the proxy did not sign this request/response record pair");
        }
        Ok(digest50(b"PZKTLS/EXCH/v1/transcript", &[&message]))
    }

    fn statement_bytes(
        &self,
        role: ExchangeRecordRole,
        request_record_digest: &Digest50,
        response_record_digest: &Digest50,
        transcript_digest: &Digest50,
    ) -> Vec<u8> {
        let role = match role {
            ExchangeRecordRole::Request => 0u8,
            ExchangeRecordRole::Response => 1u8,
        };
        let message = proxy_exchange_signing_message(
            &self.sni_hostname,
            self.timestamp_unix_s,
            self.request_record_seq,
            request_record_digest,
            self.response_record_seq,
            response_record_digest,
        );
        let mut out = Vec::with_capacity(1 + 50 + message.len() + 50);
        out.push(role);
        out.extend_from_slice(&self.proxy_key_hash());
        out.extend_from_slice(&message);
        out.extend_from_slice(transcript_digest);
        out
    }
}

/// Two word-spine openings bound to one single-proxy, two-record exchange attestation. Request
/// header placeholders reveal no credential bytes; `request_redacted_values` names the exact
/// printable-but-hidden ranges. Optional request-body bytes and the response body opening are
/// public verifier inputs and are bound into their respective proof statements.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NotarizedHttpExchangeReceipt {
    pub attestation: ProxyExchangeAttestation,
    pub request_header_window: Vec<u8>,
    pub request_redacted_values: Vec<Range<usize>>,
    pub response_header_window: Vec<u8>,
    pub request_receipt: WordChaChaPolyReceipt,
    pub response_receipt: WordChaChaPolyReceipt,
}

pub(crate) fn check_body_opening(offset: usize, len: usize, content_length: usize, label: &str) -> Result<(), ZkTlsError> {
    match offset.checked_add(len) {
        Some(end) if len != 0 && end <= content_length => Ok(()),
        _ => Err(ZkTlsError::InvalidStatement(format!(
            "{label} body opening {offset}+{len} is empty or outside the {content_length}-byte body"
        ))),
    }
}

pub(crate) fn request_reveals<'a>(
    header_window: &'a [u8],
    redacted_values: &[Range<usize>],
    body_opening: Option<(usize, &'a [u8])>,
    inner_pt_len: usize,
) -> Vec<(usize, &'a [u8])> {
    let mut reveals = Vec::with_capacity(redacted_values.len() + 4);
    let mut cursor = 0usize;
    for redacted in redacted_values {
        if cursor < redacted.start {
            reveals.push((cursor, &header_window[cursor..redacted.start]));
        }
        cursor = redacted.end;
    }
    if cursor < header_window.len() {
        reveals.push((cursor, &header_window[cursor..]));
    }
    if let Some(opening) = body_opening {
        reveals.push(opening);
    }
    reveals.push((inner_pt_len - 1, &[TLS13_APP_DATA_CONTENT_TYPE]));
    reveals
}

/// Prove both encrypted records of one HTTP/1.1 exchange. GET and POST use the same strict request
/// framing; POST bodies may optionally have one public opening while all other body bytes stay hidden.
#[allow(clippy::too_many_arguments)]
pub fn prove_notarized_http_exchange(
    request_key: &[u8; 32],
    request_nonce: &[u8; 12],
    request_ciphertext: &[u8],
    request_tag: &[u8; 16],
    request_inner_plaintext: &[u8],
    request_redacted_values: &[Range<usize>],
    request_body_slice: Option<Range<usize>>,
    response_key: &[u8; 32],
    response_nonce: &[u8; 12],
    response_ciphertext: &[u8],
    response_tag: &[u8; 16],
    response_inner_plaintext: &[u8],
    response_body_slice: Range<usize>,
    attestation: &ProxyExchangeAttestation,
    profile: BinZkProfile,
    rng: &mut XofRng,
) -> Result<NotarizedHttpExchangeReceipt, ZkTlsError> {
    let (request_header_window, request_framing) =
        redact_tls13_http_request(request_inner_plaintext, request_redacted_values, &attestation.sni_hostname)?;
    let response_framing = check_tls13_http_response(response_inner_plaintext)?;
    if let Some(slice) = &request_body_slice {
        check_body_opening(slice.start, slice.len(), request_framing.content_length, "request")?;
    }
    check_body_opening(
        response_body_slice.start,
        response_body_slice.len(),
        response_framing.content_length,
        "response",
    )?;
    let request_aad = tls13_record_aad(request_inner_plaintext.len())?;
    let response_aad = tls13_record_aad(response_inner_plaintext.len())?;
    let transcript_digest = attestation.verify(
        request_nonce,
        &request_aad,
        request_ciphertext,
        request_tag,
        response_nonce,
        &response_aad,
        response_ciphertext,
        response_tag,
    )?;
    let request_record_digest = record_digest(request_nonce, &request_aad, request_ciphertext, request_tag);
    let response_record_digest = record_digest(response_nonce, &response_aad, response_ciphertext, response_tag);

    let request_body_opening = request_body_slice.map(|slice| {
        let start = request_framing.body_offset + slice.start;
        let end = request_framing.body_offset + slice.end;
        (start, &request_inner_plaintext[start..end])
    });
    let request_reveal_list = request_reveals(
        &request_header_window,
        request_redacted_values,
        request_body_opening,
        request_inner_plaintext.len(),
    );
    let request_receipt = prove_word_spine(
        request_key,
        request_nonce,
        &request_aad,
        request_ciphertext,
        request_tag,
        request_inner_plaintext,
        &request_reveal_list,
        request_redacted_values,
        Some(&attestation.statement_bytes(
            ExchangeRecordRole::Request,
            &request_record_digest,
            &response_record_digest,
            &transcript_digest,
        )),
        profile,
        rng,
    )?;

    let response_start = response_framing.body_offset + response_body_slice.start;
    let response_end = response_framing.body_offset + response_body_slice.end;
    let response_reveals = [
        (0, &response_inner_plaintext[..response_framing.body_offset]),
        (response_start, &response_inner_plaintext[response_start..response_end]),
        (
            response_inner_plaintext.len() - 1,
            &[TLS13_APP_DATA_CONTENT_TYPE],
        ),
    ];
    let response_receipt = prove_word_spine(
        response_key,
        response_nonce,
        &response_aad,
        response_ciphertext,
        response_tag,
        response_inner_plaintext,
        &response_reveals,
        &[],
        Some(&attestation.statement_bytes(
            ExchangeRecordRole::Response,
            &request_record_digest,
            &response_record_digest,
            &transcript_digest,
        )),
        profile,
        rng,
    )?;
    Ok(NotarizedHttpExchangeReceipt {
        attestation: attestation.clone(),
        request_header_window,
        request_redacted_values: request_redacted_values.to_vec(),
        response_header_window: response_inner_plaintext[..response_framing.body_offset].to_vec(),
        request_receipt,
        response_receipt,
    })
}

/// Verify both openings, the exact request method/target and `Host == SNI`, the optional request
/// body opening, the response body opening, and the single proxy signature over both ciphertexts.
#[allow(clippy::too_many_arguments)]
pub fn verify_notarized_http_exchange(
    policy: &ProxyProvenancePolicy,
    request_nonce: &[u8; 12],
    request_ciphertext: &[u8],
    request_tag: &[u8; 16],
    request_body_opening: Option<(usize, &[u8])>,
    response_nonce: &[u8; 12],
    response_ciphertext: &[u8],
    response_tag: &[u8; 16],
    response_body_offset: usize,
    response_attested_slice: &[u8],
    profile: BinZkProfile,
    receipt: &NotarizedHttpExchangeReceipt,
) -> Result<(HttpRequestFraming, HttpResponseFraming), ZkTlsError> {
    let request_framing = check_http11_request_framing(
        &receipt.request_header_window,
        &receipt.request_redacted_values,
        request_ciphertext.len(),
        &receipt.attestation.sni_hostname,
    )?;
    policy.admits_exchange(&receipt.attestation, &request_framing.method_and_target)?;
    let response_framing = check_http11_response_framing(&receipt.response_header_window, response_ciphertext.len())?;
    if let Some((offset, bytes)) = request_body_opening {
        check_body_opening(offset, bytes.len(), request_framing.content_length, "request")?;
    }
    check_body_opening(
        response_body_offset,
        response_attested_slice.len(),
        response_framing.content_length,
        "response",
    )?;
    let request_aad = tls13_record_aad(request_ciphertext.len())?;
    let response_aad = tls13_record_aad(response_ciphertext.len())?;
    let transcript_digest = receipt.attestation.verify(
        request_nonce,
        &request_aad,
        request_ciphertext,
        request_tag,
        response_nonce,
        &response_aad,
        response_ciphertext,
        response_tag,
    )?;
    let request_record_digest = record_digest(request_nonce, &request_aad, request_ciphertext, request_tag);
    let response_record_digest = record_digest(response_nonce, &response_aad, response_ciphertext, response_tag);
    let absolute_request_opening = request_body_opening.map(|(offset, bytes)| (request_framing.body_offset + offset, bytes));
    let request_reveal_list = request_reveals(
        &receipt.request_header_window,
        &receipt.request_redacted_values,
        absolute_request_opening,
        request_ciphertext.len(),
    );
    verify_word_spine(
        request_nonce,
        &request_aad,
        request_ciphertext,
        request_tag,
        request_ciphertext.len(),
        &request_reveal_list,
        &receipt.request_redacted_values,
        Some(&receipt.attestation.statement_bytes(
            ExchangeRecordRole::Request,
            &request_record_digest,
            &response_record_digest,
            &transcript_digest,
        )),
        profile,
        &receipt.request_receipt,
    )?;
    let response_reveals = [
        (0, receipt.response_header_window.as_slice()),
        (response_framing.body_offset + response_body_offset, response_attested_slice),
        (response_ciphertext.len() - 1, &[TLS13_APP_DATA_CONTENT_TYPE]),
    ];
    verify_word_spine(
        response_nonce,
        &response_aad,
        response_ciphertext,
        response_tag,
        response_ciphertext.len(),
        &response_reveals,
        &[],
        Some(&receipt.attestation.statement_bytes(
            ExchangeRecordRole::Response,
            &request_record_digest,
            &response_record_digest,
            &transcript_digest,
        )),
        profile,
        &receipt.response_receipt,
    )?;
    Ok((request_framing, response_framing))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aead::chacha20_poly1305_encrypt;
    use dsig_mldsa::{MlDsaLevel, MlDsaSigningKey, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};

    const SNI: &[u8] = b"api.oracle.example";
    const REQUEST: &[u8] = b"GET /v1/price";
    const NOW: u64 = 1_765_152_000;
    const ATTESTED: &[u8] = b"\"price\":\"187.42\"";
    const PROFILE: BinZkProfile = BinZkProfile::Standard128;

    struct Proxy {
        public_key: Vec<u8>,
        signing_key: MlDsaSigningKey,
    }

    impl Proxy {
        fn new(seed: u8) -> Self {
            let (public_key, signing_key) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[seed; 32]);
            Self { public_key, signing_key }
        }

        fn attest(&self, record: &Record) -> ProxyTranscriptAttestation {
            let aad = tls13_record_aad(record.ciphertext.len()).unwrap();
            ProxyTranscriptAttestation::issue(
                &self.public_key,
                SNI,
                NOW,
                3,
                request_commitment(REQUEST),
                &record.nonce,
                &aad,
                &record.ciphertext,
                &record.tag,
                |message, context| ml_dsa_sign_deterministic(&self.signing_key, message, context),
            )
            .unwrap()
        }

        fn policy(&self) -> ProxyProvenancePolicy {
            ProxyProvenancePolicy {
                proxy_key_hash: proxy_key_hash(&self.public_key),
                sni_hostname: SNI.to_vec(),
                min_timestamp: NOW - 60,
                max_timestamp: NOW + 60,
                expected_request_commitment: Some(request_commitment(REQUEST)),
                expected_record_seq: None,
            }
        }
    }

    struct Record {
        key: [u8; 32],
        nonce: [u8; 12],
        plaintext: Vec<u8>,
        ciphertext: Vec<u8>,
        tag: [u8; 16],
        /// Offset of [`ATTESTED`] in the body.
        slice_at: usize,
    }

    /// A TLS 1.3 record under `key` whose response has the given extra headers, a `Content-Length`
    /// of `declared_length` (the true length when `None`), and inner content type `content_type`.
    fn record(key: [u8; 32], price: &str, extra_headers: &str, declared_length: Option<usize>, content_type: u8) -> Record {
        let lead = "{\"mint\":\"SOL\",";
        let body = format!("{lead}\"price\":\"{price}\",\"ts\":{NOW}}}");
        let length = declared_length.unwrap_or(body.len());
        let mut plaintext =
            format!("HTTP/1.1 200 OK\r\nSet-Cookie: sid=1\r\n{extra_headers}Content-Length: {length}\r\n\r\n{body}").into_bytes();
        plaintext.push(content_type);
        let nonce = *b"oracle_rec01";
        let aad = tls13_record_aad(plaintext.len()).unwrap();
        let (ciphertext, tag) = chacha20_poly1305_encrypt(&key, &nonce, &aad, &plaintext);
        Record { key, nonce, plaintext, ciphertext, tag, slice_at: lead.len() }
    }

    fn honest_record() -> Record {
        record([0x44; 32], "187.42", "", None, TLS13_APP_DATA_CONTENT_TYPE)
    }

    fn prove(r: &Record, attestation: &ProxyTranscriptAttestation, seed: u8) -> Result<NotarizedOracleReceipt, ZkTlsError> {
        prove_notarized_oracle_response(
            &r.key,
            &r.nonce,
            &r.ciphertext,
            &r.tag,
            &r.plaintext,
            r.slice_at..r.slice_at + ATTESTED.len(),
            attestation,
            PROFILE,
            &mut XofRng::from_seed([seed; 32]),
        )
    }

    /// A valid proof of the record's public parts, bound to `attestation`, whatever its framing.
    fn prove_unframed(r: &Record, attestation: &ProxyTranscriptAttestation, seed: u8) -> NotarizedOracleReceipt {
        let body_offset = r.plaintext.windows(4).position(|w| w == b"\r\n\r\n").unwrap() + 4;
        let slice = body_offset + r.slice_at..body_offset + r.slice_at + ATTESTED.len();
        assert_eq!(&r.plaintext[slice.clone()], ATTESTED);
        prove_bound(
            &r.key,
            &r.nonce,
            &r.ciphertext,
            &r.tag,
            &r.plaintext,
            body_offset,
            slice,
            attestation,
            PROFILE,
            &mut XofRng::from_seed([seed; 32]),
        )
        .unwrap()
    }

    fn verify(policy: &ProxyProvenancePolicy, r: &Record, receipt: &NotarizedOracleReceipt) -> Result<HttpResponseFraming, ZkTlsError> {
        verify_notarized_oracle_response(policy, &r.nonce, &r.ciphertext, &r.tag, r.slice_at, ATTESTED, PROFILE, receipt)
    }

    #[test]
    fn a_notarized_response_verifies_and_every_bound_term_is_checked() {
        let proxy = Proxy::new(0x11);
        let policy = proxy.policy();
        let r = honest_record();
        let receipt = prove(&r, &proxy.attest(&r), 0x71).unwrap();
        assert_eq!(receipt.receipt.profile(), PROFILE);
        let framing = verify(&policy, &r, &receipt).unwrap();
        assert_eq!(&r.plaintext[framing.body_offset + r.slice_at..][..ATTESTED.len()], ATTESTED);

        let refused_as_provenance = |policy: &ProxyProvenancePolicy, receipt: &NotarizedOracleReceipt| {
            matches!(verify(policy, &r, receipt), Err(ZkTlsError::Provenance(_)))
        };
        // Another server name, a stale or early timestamp, another pinned key.
        assert!(refused_as_provenance(&ProxyProvenancePolicy { sni_hostname: b"evil.example".to_vec(), ..policy.clone() }, &receipt));
        assert!(refused_as_provenance(&ProxyProvenancePolicy { min_timestamp: NOW + 1, ..policy.clone() }, &receipt));
        assert!(refused_as_provenance(&ProxyProvenancePolicy { max_timestamp: NOW - 1, ..policy.clone() }, &receipt));
        assert!(refused_as_provenance(&Proxy::new(0x12).policy(), &receipt));
        assert!(refused_as_provenance(
            &ProxyProvenancePolicy { expected_record_seq: Some(4), ..policy.clone() },
            &receipt
        ));
        // A valid notarized /echo response on the same host cannot satisfy a /v1/price policy.
        let echo_commitment = request_commitment(b"GET /echo");
        let echo_attestation = ProxyTranscriptAttestation::issue(
            &proxy.public_key,
            SNI,
            NOW,
            3,
            echo_commitment,
            &r.nonce,
            &tls13_record_aad(r.ciphertext.len()).unwrap(),
            &r.ciphertext,
            &r.tag,
            |m, c| ml_dsa_sign_deterministic(&proxy.signing_key, m, c),
        )
        .unwrap();
        let echo_receipt = prove(&r, &echo_attestation, 0x77).unwrap();
        assert!(refused_as_provenance(&policy, &echo_receipt));
        let echo_policy = ProxyProvenancePolicy {
            expected_request_commitment: Some(echo_commitment),
            ..policy.clone()
        };
        assert!(verify(&echo_policy, &r, &echo_receipt).is_ok());
        // The request is signed, not merely a policy-side label: editing it invalidates ML-DSA.
        let mut edited_request = echo_receipt.clone();
        edited_request.attestation.request_commitment = request_commitment(REQUEST);
        assert!(refused_as_provenance(&policy, &edited_request));
        // An attestation edited after signing: the signature no longer covers it.
        let edits: [fn(&mut ProxyTranscriptAttestation); 3] =
            [|a| a.timestamp_unix_s += 1, |a| a.record_seq += 1, |a| a.signature[7] ^= 1];
        for edit in edits {
            let mut edited = receipt.clone();
            edit(&mut edited.attestation);
            assert!(refused_as_provenance(&policy, &edited));
        }
        // The same record re-attested at another sequence number: a genuine attestation, but not
        // the one the proof is bound to.
        let aad = tls13_record_aad(r.ciphertext.len()).unwrap();
        let reattested = ProxyTranscriptAttestation::issue(&proxy.public_key, SNI, NOW, 4, request_commitment(REQUEST), &r.nonce, &aad, &r.ciphertext, &r.tag, |m, c| {
            ml_dsa_sign_deterministic(&proxy.signing_key, m, c)
        })
        .unwrap();
        let rebound = NotarizedOracleReceipt { attestation: reattested, ..receipt.clone() };
        assert!(matches!(verify(&policy, &r, &rebound), Err(ZkTlsError::Spine(_))));
        // Other attested bytes, another offset, another header window.
        let other = |offset: usize, slice: &[u8], receipt: &NotarizedOracleReceipt| {
            verify_notarized_oracle_response(&policy, &r.nonce, &r.ciphertext, &r.tag, offset, slice, PROFILE, receipt)
        };
        assert!(matches!(other(r.slice_at, b"\"price\":\"987.42\"", &receipt), Err(ZkTlsError::Spine(_))));
        assert!(matches!(other(r.slice_at + 1, ATTESTED, &receipt), Err(ZkTlsError::Spine(_))));
        let mut other_headers = receipt.clone();
        other_headers.header_window[30] ^= 1;
        assert!(matches!(verify(&policy, &r, &other_headers), Err(ZkTlsError::Spine(_))));
        // A weaker proof where the stronger profile is asked.
        let weak = prove_notarized_oracle_response(
            &r.key,
            &r.nonce,
            &r.ciphertext,
            &r.tag,
            &r.plaintext,
            r.slice_at..r.slice_at + ATTESTED.len(),
            &receipt.attestation,
            BinZkProfile::Everyday80,
            &mut XofRng::from_seed([0x72; 32]),
        )
        .unwrap();
        assert!(matches!(verify(&policy, &r, &weak), Err(ZkTlsError::Spine(_))));
    }

    #[test]
    fn zero_request_commitment_is_a_wildcard_only_for_an_unpinned_policy() {
        let proxy = Proxy::new(0x11);
        let r = honest_record();
        let wildcard = ProxyTranscriptAttestation::issue(
            &proxy.public_key,
            SNI,
            NOW,
            3,
            [0u8; 32],
            &r.nonce,
            &tls13_record_aad(r.ciphertext.len()).unwrap(),
            &r.ciphertext,
            &r.tag,
            |m, c| ml_dsa_sign_deterministic(&proxy.signing_key, m, c),
        )
        .unwrap();
        assert!(proxy.policy().admits(&wildcard).is_err());
        assert!(ProxyProvenancePolicy {
            expected_request_commitment: None,
            ..proxy.policy()
        }
        .admits(&wildcard)
        .is_ok());
        assert!(ProxyProvenancePolicy {
            expected_request_commitment: Some([0u8; 32]),
            ..proxy.policy()
        }
        .admits(&wildcard)
        .is_err());
    }

    #[test]
    fn a_record_fabricated_under_a_self_chosen_key_is_refused_without_the_notary() {
        let proxy = Proxy::new(0x11);
        let policy = proxy.policy();
        let served = honest_record();
        let served_attestation = proxy.attest(&served);

        // The client never talks to the server: it writes the response it wants, encrypts it
        // under a key of its own, attests it with an ML-DSA key of its own and proves it.
        let fabricated = record([0x66; 32], "987.42", "", None, TLS13_APP_DATA_CONTENT_TYPE);
        assert_eq!(fabricated.plaintext.len(), served.plaintext.len());
        let own_proxy = Proxy::new(0x99);
        let receipt = prove(&fabricated, &own_proxy.attest(&fabricated), 0x73).unwrap();
        let claim = |policy: &ProxyProvenancePolicy, receipt: &NotarizedOracleReceipt| {
            verify_notarized_oracle_response(
                policy,
                &fabricated.nonce,
                &fabricated.ciphertext,
                &fabricated.tag,
                fabricated.slice_at,
                b"\"price\":\"987.42\"",
                PROFILE,
                receipt,
            )
        };
        // The proof is a valid proof: whoever trusts the client's own key accepts it.
        assert!(claim(&own_proxy.policy(), &receipt).is_ok());
        // The notary's key did not sign it.
        assert!(matches!(claim(&policy, &receipt), Err(ZkTlsError::Provenance(_))));
        // Nor does the notary's attestation of the record the server did send carry over.
        let transplanted = NotarizedOracleReceipt { attestation: served_attestation.clone(), ..receipt.clone() };
        assert!(matches!(claim(&policy, &transplanted), Err(ZkTlsError::Provenance(_))));
        // And the fabricated proof says nothing about the record the notary attested.
        let onto_served = NotarizedOracleReceipt { attestation: served_attestation, ..receipt };
        assert!(matches!(
            verify_notarized_oracle_response(
                &policy,
                &served.nonce,
                &served.ciphertext,
                &served.tag,
                served.slice_at,
                b"\"price\":\"987.42\"",
                PROFILE,
                &onto_served,
            ),
            Err(ZkTlsError::Spine(_))
        ));
    }

    #[test]
    fn a_notarized_record_with_smuggling_framing_is_refused() {
        let proxy = Proxy::new(0x11);
        let policy = proxy.policy();
        let is_framing = |r: &Result<HttpResponseFraming, ZkTlsError>| matches!(r, Err(ZkTlsError::Framing(_)));

        // The server did send these records and the proxy did attest them; each proof below is
        // a valid proof of the record's header window, slice and last byte.
        let chunked = record([0x44; 32], "187.42", "Transfer-Encoding: chunked\r\n", None, TLS13_APP_DATA_CONTENT_TYPE);
        let chunked_attestation = proxy.attest(&chunked);
        assert!(matches!(prove(&chunked, &chunked_attestation, 0x74), Err(ZkTlsError::Framing(_))));
        assert!(is_framing(&verify(&policy, &chunked, &prove_unframed(&chunked, &chunked_attestation, 0x74))));

        let short = record([0x44; 32], "187.42", "", Some(20), TLS13_APP_DATA_CONTENT_TYPE);
        let short_attestation = proxy.attest(&short);
        assert!(matches!(prove(&short, &short_attestation, 0x75), Err(ZkTlsError::Framing(_))));
        assert!(is_framing(&verify(&policy, &short, &prove_unframed(&short, &short_attestation, 0x75))));

        // A record whose inner content type is handshake: the verifier pins `0x17` as the last
        // plaintext byte, so a proof of the true byte does not verify.
        let handshake = record([0x44; 32], "187.42", "", None, 0x16);
        let handshake_attestation = proxy.attest(&handshake);
        assert!(matches!(prove(&handshake, &handshake_attestation, 0x76), Err(ZkTlsError::Framing(_))));
        assert!(matches!(
            verify(&policy, &handshake, &prove_unframed(&handshake, &handshake_attestation, 0x76)),
            Err(ZkTlsError::Spine(_))
        ));
    }

    fn exchange_request(host: &str, secret: &[u8], body: &[u8]) -> Record {
        let mut plaintext = format!(
            "POST /v1/messages HTTP/1.1\r\nHost: {host}\r\nx-api-key: {}\r\nContent-Length: {}\r\n\r\n",
            String::from_utf8_lossy(secret),
            body.len()
        )
        .into_bytes();
        plaintext.extend_from_slice(body);
        plaintext.push(TLS13_APP_DATA_CONTENT_TYPE);
        let key = [0x34; 32];
        let nonce = *b"oracle_req01";
        let aad = tls13_record_aad(plaintext.len()).unwrap();
        let (ciphertext, tag) = chacha20_poly1305_encrypt(&key, &nonce, &aad, &plaintext);
        Record { key, nonce, plaintext, ciphertext, tag, slice_at: 0 }
    }

    fn exchange_attestation(proxy: &Proxy, sni: &[u8], request: &Record, response: &Record) -> ProxyExchangeAttestation {
        let request_aad = tls13_record_aad(request.ciphertext.len()).unwrap();
        let response_aad = tls13_record_aad(response.ciphertext.len()).unwrap();
        ProxyExchangeAttestation::issue(
            &proxy.public_key,
            sni,
            NOW,
            4,
            &request.nonce,
            &request_aad,
            &request.ciphertext,
            &request.tag,
            3,
            &response.nonce,
            &response_aad,
            &response.ciphertext,
            &response.tag,
            |message, context| ml_dsa_sign_deterministic(&proxy.signing_key, message, context),
        )
        .unwrap()
    }

    fn exchange_policy(proxy: &Proxy, sni: &[u8], method_and_target: &[u8]) -> ProxyProvenancePolicy {
        ProxyProvenancePolicy {
            proxy_key_hash: proxy_key_hash(&proxy.public_key),
            sni_hostname: sni.to_vec(),
            min_timestamp: NOW - 60,
            max_timestamp: NOW + 60,
            expected_request_commitment: Some(request_commitment(method_and_target)),
            expected_record_seq: Some(3),
        }
    }

    fn exchange_public_bytes(receipt: &NotarizedHttpExchangeReceipt) -> Vec<u8> {
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&receipt.attestation.proxy_public_key);
        bytes.extend_from_slice(&receipt.attestation.sni_hostname);
        bytes.extend_from_slice(&receipt.attestation.signature);
        bytes.extend_from_slice(&receipt.request_header_window);
        for range in &receipt.request_redacted_values {
            bytes.extend_from_slice(&range.start.to_le_bytes());
            bytes.extend_from_slice(&range.end.to_le_bytes());
        }
        bytes.extend_from_slice(&receipt.response_header_window);
        bytes.extend_from_slice(&receipt.request_receipt.to_bytes());
        bytes.extend_from_slice(&receipt.response_receipt.to_bytes());
        bytes
    }

    #[test]
    fn encrypted_post_request_and_response_open_without_exposing_the_api_key() {
        const EXCHANGE_SNI: &[u8] = b"api.anthropic.com";
        const SECRET: &[u8] = b"sk-ant-secret-never-in-receipt";
        const BODY: &[u8] = b"{\"model\":\"test\",\"messages\":[]}";
        let proxy = Proxy::new(0x31);
        let request = exchange_request("API.ANTHROPIC.COM", SECRET, BODY);
        let response = honest_record();
        let attestation = exchange_attestation(&proxy, EXCHANGE_SNI, &request, &response);
        let secret_at = request.plaintext.windows(SECRET.len()).position(|w| w == SECRET).unwrap();
        let redactions = [secret_at..secret_at + SECRET.len()];
        let receipt = prove_notarized_http_exchange(
            &request.key,
            &request.nonce,
            &request.ciphertext,
            &request.tag,
            &request.plaintext,
            &redactions,
            Some(0..BODY.len()),
            &response.key,
            &response.nonce,
            &response.ciphertext,
            &response.tag,
            &response.plaintext,
            response.slice_at..response.slice_at + ATTESTED.len(),
            &attestation,
            PROFILE,
            &mut XofRng::from_seed([0x91; 32]),
        )
        .unwrap();
        assert_eq!(receipt.request_receipt.profile(), PROFILE);
        assert_eq!(receipt.response_receipt.profile(), PROFILE);
        let policy = exchange_policy(&proxy, EXCHANGE_SNI, b"POST /v1/messages");
        let (request_framing, _) = verify_notarized_http_exchange(
            &policy,
            &request.nonce,
            &request.ciphertext,
            &request.tag,
            Some((0, BODY)),
            &response.nonce,
            &response.ciphertext,
            &response.tag,
            response.slice_at,
            ATTESTED,
            PROFILE,
            &receipt,
        )
        .unwrap();
        assert_eq!(request_framing.method_and_target, b"POST /v1/messages");
        assert_eq!(request_framing.content_length, BODY.len());
        let public = exchange_public_bytes(&receipt);
        assert!(!public.windows(SECRET.len()).any(|w| w == SECRET));
        assert!(!receipt.request_header_window.windows(SECRET.len()).any(|w| w == SECRET));
        assert!(receipt.request_header_window.windows(b"x-api-key: ".len()).any(|w| w == b"x-api-key: "));
    }

    #[test]
    fn host_sni_mismatch_and_hidden_header_boundaries_are_refused() {
        const EXCHANGE_SNI: &[u8] = b"api.stripe.com";
        const SECRET: &[u8] = b"sk-live-secret";
        const BODY: &[u8] = b"{}";
        let proxy = Proxy::new(0x32);
        let request = exchange_request("evil.example.com", SECRET, BODY);
        let response = honest_record();
        let attestation = exchange_attestation(&proxy, EXCHANGE_SNI, &request, &response);
        let secret_at = request.plaintext.windows(SECRET.len()).position(|w| w == SECRET).unwrap();
        let redactions = [secret_at..secret_at + SECRET.len()];
        let result = prove_notarized_http_exchange(
            &request.key,
            &request.nonce,
            &request.ciphertext,
            &request.tag,
            &request.plaintext,
            &redactions,
            Some(0..BODY.len()),
            &response.key,
            &response.nonce,
            &response.ciphertext,
            &response.tag,
            &response.plaintext,
            response.slice_at..response.slice_at + ATTESTED.len(),
            &attestation,
            PROFILE,
            &mut XofRng::from_seed([0x92; 32]),
        );
        assert!(matches!(result, Err(ZkTlsError::Framing(_))));

        let smuggled_secret = b"a\r\n\r\nGET /admin HTTP/1.1";
        let smuggled = exchange_request("api.stripe.com", smuggled_secret, BODY);
        let smuggled_at = smuggled.plaintext.windows(smuggled_secret.len()).position(|w| w == smuggled_secret).unwrap();
        let smuggled_attestation = exchange_attestation(&proxy, EXCHANGE_SNI, &smuggled, &response);
        let result = prove_notarized_http_exchange(
            &smuggled.key,
            &smuggled.nonce,
            &smuggled.ciphertext,
            &smuggled.tag,
            &smuggled.plaintext,
            &[smuggled_at..smuggled_at + smuggled_secret.len()],
            Some(0..BODY.len()),
            &response.key,
            &response.nonce,
            &response.ciphertext,
            &response.tag,
            &response.plaintext,
            response.slice_at..response.slice_at + ATTESTED.len(),
            &smuggled_attestation,
            PROFILE,
            &mut XofRng::from_seed([0x93; 32]),
        );
        assert!(matches!(result, Err(ZkTlsError::Framing(_))));
    }
}
