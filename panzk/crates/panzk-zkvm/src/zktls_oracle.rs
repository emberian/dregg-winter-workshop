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

use panzk_zktls::{
    BinZkProfile, NotarizedHttpExchangeReceipt, ProxyProvenancePolicy, ZkTlsError, tls13_record_aad,
    verify_notarized_http_exchange,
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
        let profile: u8 = match self.profile {
            BinZkProfile::Everyday80 => 0,
            BinZkProfile::Standard128 => 1,
        };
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

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::bushel_host::GrantScope;
    use dsig_field::rng::XofRng;
    use panzk_zktls::aead::chacha20_poly1305_encrypt;
    use panzk_zktls::{
        ProxyExchangeAttestation, prove_notarized_http_exchange, proxy_key_hash, request_commitment,
    };
    use qsag_cred::{MlDsaLevel, MlDsaSigningKey, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};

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
            target_scope: GrantScope::Object(5, 1),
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
            target_scope: GrantScope::Object(5, 1),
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
}
