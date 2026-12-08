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
//! "PZKTLS/PROXY/v1" || len16(sni) || sni || timestamp_unix_s || record_seq || H(nonce, aad, ciphertext, tag)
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
//! Limits. The proxy vouches for what the server sent, not for which request it answered: the
//! request record is not part of this statement, so a relying party should pin a server name
//! whose responses mean the same whatever the path. The response's headers are public to the
//! verifier. The body outside the attested slice, and the key, stay hidden. A second key under
//! which the attested `(ciphertext, tag)` authenticates *and* opens to a framing-valid response
//! carrying the slice is a forgery against the AEAD's 128-bit tag.

use core::ops::Range;

use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN, mldsa44_verify};
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;

use crate::http::{HttpResponseFraming, check_http11_response_framing, check_tls13_http_response};
use crate::{
    BinZkProfile, TLS13_APP_DATA_CONTENT_TYPE, WordChaChaPolyReceipt, ZkTlsError, prove_word_spine, tls13_record_aad,
    verify_word_spine,
};

/// Domain of the proxy's signed message, and the `ML-DSA` context string it signs under.
pub const PROXY_ATTESTATION_DOMAIN: &[u8] = b"PZKTLS/PROXY/v1";

/// Longest server name a proxy attests (RFC 1035 §2.3.4 without the trailing dot).
pub const MAX_SNI_LEN: usize = 253;

/// A 50-byte `TurboSHAKE256` digest: collision resistance above 128 bits against quantum search.
pub type Digest50 = [u8; 50];

/// `TurboSHAKE256` over a label and length-prefixed parts.
fn digest50(label: &[u8], parts: &[&[u8]]) -> Digest50 {
    let mut data = Vec::with_capacity(8 + label.len() + parts.iter().map(|p| p.len() + 8).sum::<usize>());
    data.extend_from_slice(&(label.len() as u64).to_le_bytes());
    data.extend_from_slice(label);
    for p in parts {
        data.extend_from_slice(&(p.len() as u64).to_le_bytes());
        data.extend_from_slice(p);
    }
    let mut out = [0u8; 50];
    turboshake256(&data, 0x1F, &mut out);
    out
}

fn provenance<T>(why: &str) -> Result<T, ZkTlsError> {
    Err(ZkTlsError::Provenance(why.into()))
}

/// The digest of a TLS record as it crossed the wire: `H(nonce, aad, ciphertext, tag)`.
pub fn record_digest(nonce: &[u8; 12], aad: &[u8], ciphertext: &[u8], tag: &[u8; 16]) -> Digest50 {
    digest50(b"PZKTLS/PROXY/v1/record", &[nonce, aad, ciphertext, tag])
}

/// The hash of a proxy's `ML-DSA-44` public key, as a caveat or policy pins it.
pub fn proxy_key_hash(proxy_public_key: &[u8]) -> Digest50 {
    digest50(b"PZKTLS/PROXY/v1/key", &[proxy_public_key])
}

/// A server name in the one form a proxy attests: lowercase letters, digits, `-` and `.`, with
/// non-empty labels.
fn sni_is_canonical(sni: &[u8]) -> bool {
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
    record_digest: &Digest50,
) -> Vec<u8> {
    let mut m = Vec::with_capacity(PROXY_ATTESTATION_DOMAIN.len() + 2 + sni_hostname.len() + 16 + 50);
    m.extend_from_slice(PROXY_ATTESTATION_DOMAIN);
    m.extend_from_slice(&(sni_hostname.len() as u16).to_le_bytes());
    m.extend_from_slice(sni_hostname);
    m.extend_from_slice(&timestamp_unix_s.to_le_bytes());
    m.extend_from_slice(&record_seq.to_le_bytes());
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
        nonce: &[u8; 12],
        aad: &[u8],
        ciphertext: &[u8],
        tag: &[u8; 16],
        sign: impl FnOnce(&[u8], &[u8]) -> Option<Vec<u8>>,
    ) -> Result<Self, ZkTlsError> {
        if !sni_is_canonical(sni_hostname) {
            return provenance("the server name is not a canonical lowercase hostname");
        }
        let message =
            proxy_signing_message(sni_hostname, timestamp_unix_s, record_seq, &record_digest(nonce, aad, ciphertext, tag));
        let Some(signature) = sign(&message, PROXY_ATTESTATION_DOMAIN) else {
            return provenance("the proxy's signer refused the message");
        };
        let attestation = Self {
            proxy_public_key: proxy_public_key.to_vec(),
            sni_hostname: sni_hostname.to_vec(),
            timestamp_unix_s,
            record_seq,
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
            &record_digest(nonce, aad, ciphertext, tag),
        );
        digest50(b"PZKTLS/PROXY/v1/transcript", &[&message])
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
            &record_digest(nonce, aad, ciphertext, tag),
        );
        if !mldsa44_verify(&self.proxy_public_key, &message, PROXY_ATTESTATION_DOMAIN, &self.signature) {
            return provenance("the proxy did not sign this record");
        }
        Ok(digest50(b"PZKTLS/PROXY/v1/transcript", &[&message]))
    }

    /// The provenance part of a proof's statement: everything the attestation says, and the key
    /// that says it.
    fn statement_bytes(&self, transcript_digest: &Digest50) -> Vec<u8> {
        let mut out = Vec::with_capacity(118 + self.sni_hostname.len());
        out.extend_from_slice(&self.proxy_key_hash());
        out.extend_from_slice(&(self.sni_hostname.len() as u16).to_le_bytes());
        out.extend_from_slice(&self.sni_hostname);
        out.extend_from_slice(&self.timestamp_unix_s.to_le_bytes());
        out.extend_from_slice(&self.record_seq.to_le_bytes());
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
}

impl ProxyProvenancePolicy {
    /// Check the attestation's claims against this policy. The signature is
    /// [`ProxyTranscriptAttestation::verify`]'s to check.
    pub fn admits(&self, attestation: &ProxyTranscriptAttestation) -> Result<(), ZkTlsError> {
        if attestation.proxy_key_hash() != self.proxy_key_hash {
            return provenance("the attestation is not by the pinned proxy key");
        }
        if attestation.sni_hostname != self.sni_hostname {
            return provenance("the attestation is for another server name");
        }
        if !(self.min_timestamp..=self.max_timestamp).contains(&attestation.timestamp_unix_s) {
            return provenance("the attested timestamp is outside the freshness window");
        }
        Ok(())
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
        Some(&receipt.attestation.statement_bytes(&transcript_digest)),
        profile,
        &receipt.receipt,
    )?;
    Ok(framing)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aead::chacha20_poly1305_encrypt;
    use qsag_cred::{MlDsaLevel, MlDsaSigningKey, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};

    const SNI: &[u8] = b"api.oracle.example";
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
        let reattested = ProxyTranscriptAttestation::issue(&proxy.public_key, SNI, NOW, 4, &r.nonce, &aad, &r.ciphertext, &r.tag, |m, c| {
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
}
