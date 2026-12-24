//! A pqtlsn notarization read and checked on pqtlsn's own bytes, and the witness of a witnessed
//! call taken from it.
//!
//! Every format is pqtlsn's, from its dependency-free `pqtlsn-wire`: the receipt bytes
//! ([`pqtlsn_wire::receipt::Receipt`], `pqtlsn-receipt/6`), the signed message and its preimage
//! ([`pqtlsn_wire::signed::Signed`]), the statement ([`pqtlsn_wire::statement`], v2, which signs a
//! commitment to `CATS_0` as well as to `SATS_0`), the request templates
//! ([`pqtlsn_wire::template`]), the record commitments ([`pqtlsn_wire::records`]) and the digests
//! ([`pqtlsn_wire::digest`]). This module supplies what pqtlsn leaves to its caller: the Keccak-256
//! ([`PqtlsnKeccak`]), the FIPS 204 ML-DSA-87 verifier (`dsig_mldsa::ml_dsa_verify`), SHA-256 and
//! the RFC 8446 record layer of `TLS_CHACHA20_POLY1305_SHA256` (this crate's `key_schedule` and
//! `aead`), and it runs, natively, the check a verifier runs outside any proof
//! ([`verify_receipt`]):
//!
//! * the signed message parses and its preimage hashes to the statement's digests
//!   (`server_id`, `share_root`, `transcript_id`);
//! * the seat keys hash, seat by seat, to the verifier's pins (SHA3-256 of each ML-DSA-87 key), the
//!   pins to the statement's `seat_keys`, and at least the statement's `threshold` distinct seats
//!   signed the statement under [`pqtlsn_wire::statement::MLDSA_CONTEXT`];
//! * the carried leaf certificate's SubjectPublicKeyInfo hashes to the signed `server_key`, the
//!   hellos to the signed `hello_hash`, the request templates to the statement's `template`;
//! * the request records recompute `req_commit` and the response records the relayed
//!   `resp_commit`;
//! * a disclosed `SATS_0` recomputes `sats_commit` and opens every response record (server
//!   `KeyUpdate`s followed, `NewSessionTicket`s passed over, the server's `close_notify` last); a
//!   disclosed `CATS_0` recomputes `cats_commit` and opens the request records to the attested
//!   templates (every public byte as the seats checked it).
//!
//! The WebPKI chain is checked separately ([`verify_chain`], this crate's path validation), under
//! roots the verifier chooses: the seats' roots are not in the statement.
//!
//! A [`NotarizedFact`] is a receipt without its records: the signed message, the chain and the
//! seats' signatures. [`NotarizedFact::verify`] runs the same checks on it (seats, the preimage
//! naming the server and its key, the leaf carrying that key, the chain to the verifier's roots),
//! so a consumer of a fact names a server and pins roots, never a leaf key.
//!
//! Every consumer of a response reads it from the disclosed `SATS_0` ([`VerifiedReceipt::response`]),
//! so whoever checks the receipt sees all of it. The witnessed-call proof
//! (`PanZk.WitnessedCall.Statement`, whose witness [`witness`] produces) is about a plaintext that stays
//! hidden. It has no consumer: `tests/witnessed_run.rs` of `panzk-zkvm` makes and checks one.
//!
//! # Fixtures
//!
//! `tests/fixtures/pqtlsn/<name>.pqtlsn` are real receipts, `Receipt::to_bytes` as pqtlsn's
//! notary wrote them, made with pqtlsn's own code at rev 29670910 (branch `witnessed-call`). Each
//! session runs pqtlsn's authenticated engine (peek resistant, relayed release, statement kind 1)
//! with group `X25519MLKEM768` (0x11EC) and suite `TLS_CHACHA20_POLY1305_SHA256` (0x1303). It runs
//! against pqtlsn-test-support's offline TLS 1.3 server (`serve_shaped`), which holds an Ed25519
//! certificate for the fixture's name from a fresh test root (`<name>.root.der`). Every receipt
//! discloses `SATS_0`, and all but `zktls-oracle-price` also disclose `CATS_0`. Both secrets are
//! the ones the signed statement commits to, so no secret comes from outside the receipt.
//! `<name>.pins.hex` is the SHA3-256 of each seat key, seat by seat. `time_unix` is the
//! generating session's clock.
//!
//! The fixtures:
//! * `witnessed-call`: two parties, a messages-API `POST /v1/messages` to `api.anthropic.com`.
//!   - The headers are `Host`, `x-api-key` (a printable placeholder, private),
//!     `content-type`, `anthropic-version`, `Connection: close` and `Content-Length`.
//!   - The body is byte for byte `render σ chatTemplate.skel` of
//!     `PanZk.WitnessedCall.Example`, with the system prompt and the user message private
//!     (class Any).
//!   - The answer is a chunked `text/event-stream`: message_start, content_block_start, nine
//!     text deltas with newlines and non-ASCII, content_block_stop, message_delta and
//!     message_stop.
//!   - On the wire it is a `NewSessionTicket`, seven data records whose six boundaries all fall
//!     inside events, and the `close_notify`.
//! * `zktls-oracle-price` and `zktls-oracle-quote` (`api.oracle.example`), `fiat-payment`
//!   (`bank.test`) and `otc-quote` (`otc.test`): three seats, threshold two.
//! * `web-owner` (`alice.test`): two parties.

pub use pqtlsn_wire;
use pqtlsn_wire::Keccak;
use pqtlsn_wire::receipt::Receipt;
use pqtlsn_wire::signed::Signed;
use pqtlsn_wire::statement::{Release, Shared, Statement};
use pqtlsn_wire::template::Template;
use sha2::Digest as _;

use crate::ZkTlsError;
use crate::aead::{chacha20_poly1305_encrypt, chacha20_xor};
use crate::key_schedule::{hkdf_expand_label, record_nonce, traffic_key_and_iv};

/// The workshop's Keccak-256 (legacy `0x01` padding) as the hash pqtlsn's encoders take.
#[derive(Clone, Copy, Debug, Default)]
pub struct PqtlsnKeccak;

impl Keccak for PqtlsnKeccak {
    fn hashv(&self, parts: &[&[u8]]) -> [u8; 32] {
        let mut h = dsig_field::keccak::Keccak256::new();
        for p in parts {
            h.update(p);
        }
        h.finalize()
    }
}

/// `TLS_CHACHA20_POLY1305_SHA256`, the one suite this module opens records of.
pub const SUITE_CHACHA20_POLY1305_SHA256: u16 = 0x1303;

fn refused<T>(why: impl Into<String>) -> Result<T, ZkTlsError> {
    Err(ZkTlsError::Provenance(why.into()))
}

/// SHA3-256 of a seat's ML-DSA-87 verification key: what a verifier pins.
#[must_use]
pub fn seat_key_digest(public_key: &[u8]) -> [u8; 32] {
    dsig_field::keccak::sha3_256(public_key)
}

/// The digest of a pinned seat list as the statement's `seat_keys` names it
/// ([`pqtlsn_wire::digest::seat_keys`]).
#[must_use]
pub fn seat_pins_digest(pins: &[[u8; 32]]) -> [u8; 32] {
    pqtlsn_wire::digest::seat_keys(&PqtlsnKeccak, pins)
}

/// `Keccak-256` of a statement's bytes: what an application names a statement by.
#[must_use]
pub fn statement_digest(statement_bytes: &[u8]) -> [u8; 32] {
    PqtlsnKeccak.hash(statement_bytes)
}

/// Read a shared-handshake statement (kinds 1, 2 and 4) with pqtlsn's decoder.
pub fn read_shared_statement(bytes: &[u8]) -> Result<Shared, ZkTlsError> {
    match Statement::from_bytes(bytes) {
        Ok(Statement::Shared(s)) => Ok(s),
        Ok(Statement::Resumed(_)) => refused("a resumed statement has no shared handshake"),
        Err(e) => refused(format!("not a pqtlsn statement: {e:?}")),
    }
}

/// One seat's signature on a statement as a verifier holds it: the seat's index in the pinned
/// list, its ML-DSA-87 verification key (which must hash to that seat's pin) and the signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeatSignature {
    pub seat: usize,
    pub public_key: Vec<u8>,
    pub signature: Vec<u8>,
}

/// The check of a signed statement under a pinned seat list: `pins` is the seat set, index to
/// SHA3-256 key digest, in order; the pins hash to the statement's `seat_keys`; at least the
/// statement's `threshold` distinct seats, each under its pinned key, signed the statement bytes.
/// Returns the statement and the seats that signed.
pub fn verify_signed_statement(
    statement_bytes: &[u8],
    pins: &[[u8; 32]],
    signatures: &[SeatSignature],
) -> Result<(Shared, Vec<usize>), ZkTlsError> {
    let st = read_shared_statement(statement_bytes)?;
    if pins.len() != usize::from(st.seats) {
        return refused("the pinned seat list is not the statement's seat count");
    }
    if seat_pins_digest(pins) != st.core.seat_keys {
        return refused("the pinned seat keys are not the ones the seats signed for");
    }
    let mut signers: Vec<usize> = Vec::new();
    for s in signatures {
        let Some(pin) = pins.get(s.seat) else { return refused("a signature names a seat outside the list") };
        if seat_key_digest(&s.public_key) != *pin {
            return refused("a signature's key is not its seat's pinned key");
        }
        if !signers.contains(&s.seat)
            && dsig_mldsa::ml_dsa_verify(
                dsig_mldsa::MlDsaLevel::MlDsa87,
                &s.public_key,
                statement_bytes,
                pqtlsn_wire::statement::MLDSA_CONTEXT,
                &s.signature,
            )
        {
            signers.push(s.seat);
        }
    }
    if signers.len() < usize::from(st.threshold) {
        return refused("fewer than threshold seats signed the statement");
    }
    Ok((st, signers))
}

/// An ML-DSA-87 seat key pair from a 32-byte seed (FIPS 204 `KeyGen_internal`): a seat held in
/// this process, as devnet seats and tests run them. Returns the verification and signing keys.
#[must_use]
pub fn seat_key_pair(seed: &[u8; 32]) -> (Vec<u8>, dsig_mldsa::MlDsaSigningKey) {
    dsig_mldsa::ml_dsa_keygen_from_seed(dsig_mldsa::MlDsaLevel::MlDsa87, seed)
}

/// Seat `seat`'s signature on `statement_bytes`, as a pqtlsn seat signs: ML-DSA-87 under
/// [`pqtlsn_wire::statement::MLDSA_CONTEXT`] (deterministic signing).
#[must_use]
pub fn seat_sign(seat: usize, public_key: &[u8], signing_key: &dsig_mldsa::MlDsaSigningKey, statement_bytes: &[u8]) -> Option<SeatSignature> {
    let signature = dsig_mldsa::ml_dsa_sign_deterministic(signing_key, statement_bytes, pqtlsn_wire::statement::MLDSA_CONTEXT)?;
    Some(SeatSignature { seat, public_key: public_key.to_vec(), signature })
}

/// The request-record commitment of `records` under session `sid`.
pub fn request_commitment(sid: &[u8; 32], records: &[Vec<u8>]) -> Result<[u8; 32], ZkTlsError> {
    pqtlsn_wire::records::commitment(&PqtlsnKeccak, pqtlsn_wire::records::REQUEST_DOMAIN, sid, records.iter().map(Vec::as_slice))
        .or_else(|e| refused(format!("a request record is not a protected record: {e:?}")))
}

/// The response-record commitment of `records` under session `sid`.
pub fn response_commitment(sid: &[u8; 32], records: &[Vec<u8>]) -> Result<[u8; 32], ZkTlsError> {
    pqtlsn_wire::records::commitment(&PqtlsnKeccak, pqtlsn_wire::records::RESPONSE_DOMAIN, sid, records.iter().map(Vec::as_slice))
        .or_else(|e| refused(format!("a response record is not a protected record: {e:?}")))
}

/// One direction's application data, opened.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenedStream {
    /// The application data of every record, in order.
    pub plaintext: Vec<u8>,
    /// Whether the last record is the peer's `close_notify` (nothing follows it).
    pub close_notify: bool,
}

/// Open one direction's records under its first application traffic secret
/// (`TLS_CHACHA20_POLY1305_SHA256`, RFC 8446 §5): every record opens under the current key at its
/// sequence number; a `KeyUpdate` moves to the next secret and restarts the count; a
/// `NewSessionTicket` is passed over; a `close_notify` alert must be the last record; any other
/// content type, alert or handshake message is refused.
pub fn open_stream(secret: &[u8; 32], records: &[Vec<u8>]) -> Result<OpenedStream, ZkTlsError> {
    let mut secret = *secret;
    let (mut key, mut iv) = traffic_key_and_iv(&secret);
    let mut seq = 0u64;
    let mut out = OpenedStream { plaintext: Vec::new(), close_notify: false };
    for (i, rec) in records.iter().enumerate() {
        if out.close_notify {
            return refused("a record follows the close_notify");
        }
        if rec.len() < 5 + 16 + 1 || rec[..3] != [0x17, 0x03, 0x03] || usize::from(u16::from_be_bytes([rec[3], rec[4]])) != rec.len() - 5 {
            return refused(format!("record {i} is not a protected TLS 1.3 record"));
        }
        let (aad, body) = rec.split_at(5);
        let (ct, tag) = body.split_at(body.len() - 16);
        let nonce = record_nonce(&iv, seq);
        let pt = chacha20_xor(&key, 1, &nonce, ct);
        let (_, want) = chacha20_poly1305_encrypt(&key, &nonce, aad, &pt);
        if !pqtlsn_wire::ct_eq(&want, tag) {
            return refused(format!("record {i} does not open under its key"));
        }
        seq += 1;
        let Some(end) = pt.iter().rposition(|b| *b != 0) else { return refused(format!("record {i} has no content type")) };
        let (content, ty) = (&pt[..end], pt[end]);
        match (ty, content) {
            (23, c) => out.plaintext.extend_from_slice(c),
            (22, [24, 0, 0, 1, 0 | 1]) => {
                secret = hkdf_expand_label(&secret, b"traffic upd", b"", 32);
                (key, iv) = traffic_key_and_iv(&secret);
                seq = 0;
            }
            (22, [4, rest @ ..]) if rest.len() >= 3 && (usize::from(rest[0]) << 16 | usize::from(rest[1]) << 8 | usize::from(rest[2])) == rest.len() - 3 => {}
            (21, [1, 0]) => out.close_notify = true,
            _ => return refused(format!("record {i} holds content this stream does not admit")),
        }
    }
    Ok(out)
}

/// A receipt that verified (see the module documentation for what was checked).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedReceipt {
    /// The receipt as pqtlsn parsed it.
    pub receipt: Receipt,
    /// The statement the seats signed.
    pub statement: Shared,
    /// Its bytes, as signed.
    pub statement_bytes: Vec<u8>,
    /// The DNS name the seats checked the certificate and the SNI against.
    pub server_name: Vec<u8>,
    /// SHA-256 of the leaf certificate's SubjectPublicKeyInfo.
    pub server_key: [u8; 32],
    /// The seats whose signature verified.
    pub signers: Vec<usize>,
    /// The requests as every seat checked them: the plaintext with every private byte zero, and
    /// the private ranges.
    pub requests: Vec<Template>,
    /// The response, opened under the disclosed `SATS_0`.
    pub response: Option<OpenedStream>,
    /// The request, opened under the disclosed `CATS_0`, private bytes included.
    pub request: Option<OpenedStream>,
}

/// Read `bytes` as a `pqtlsn-receipt/6` and check it under `pins` (SHA3-256 of each seat's
/// ML-DSA-87 key, seat by seat). The statement must be a shared handshake with a relayed release
/// (kind 1: the seats signed the response commitment) over `TLS_CHACHA20_POLY1305_SHA256`.
pub fn verify_receipt(bytes: &[u8], pins: &[[u8; 32]]) -> Result<VerifiedReceipt, ZkTlsError> {
    let h = PqtlsnKeccak;
    let receipt = Receipt::from_bytes(bytes).or_else(|e| refused(format!("not a pqtlsn receipt: {e}")))?;
    let signed = Signed::parse(&h, &receipt.signed_message).or_else(|e| refused(format!("the signed message does not parse: {e:?}")))?;
    let Statement::Shared(st) = signed.statement else { return refused("a resumed statement has no shared handshake") };
    if st.core.suite != SUITE_CHACHA20_POLY1305_SHA256 {
        return refused("the session's suite is not TLS_CHACHA20_POLY1305_SHA256");
    }
    // Seats: the carried keys are the pinned ones, seat by seat, and at least t signed.
    if receipt.seat_keys.len() != pins.len() || receipt.seat_keys.iter().zip(pins).any(|(k, p)| seat_key_digest(k) != *p) {
        return refused("the receipt's seat keys are not the pinned ones, seat by seat");
    }
    let signatures: Vec<SeatSignature> = receipt
        .signatures
        .iter()
        .filter_map(|s| receipt.seat_keys.get(s.seat).map(|k| SeatSignature { seat: s.seat, public_key: k.clone(), signature: s.signature.clone() }))
        .collect();
    let (_, signers) = verify_signed_statement(signed.signed, pins, &signatures)?;
    check_leaf_key(&receipt.certificate_chain, &signed.server_key)?;
    // The hellos the seats hashed.
    let (Some(hellos), Some(t)) = (&receipt.hellos, &signed.transcript) else { return refused("a shared-handshake receipt carries its hellos") };
    let hello_hash: [u8; 32] = sha2::Sha256::new().chain_update(&hellos.client_hello).chain_update(&hellos.server_hello).finalize().into();
    if t.hello_hash != hello_hash {
        return refused("the hellos are not the ones the seats hashed");
    }
    // What was asked.
    if pqtlsn_wire::template::list_digest(&h, &receipt.request_template) != Some(st.core.template) {
        return refused("the request templates are not the ones the seats signed");
    }
    let requests = pqtlsn_wire::template::decode_list(&receipt.request_template).or_else(|e| refused(format!("the request templates do not decode: {e:?}")))?;
    // The records.
    if request_commitment(&st.core.sid, &receipt.request_records)? != st.core.req_commit {
        return refused("the request records are not the ones the seats committed to");
    }
    let Release::Relayed { resp_commit } = st.release else { return refused("the statement does not sign the response commitment (not a relayed release)") };
    if response_commitment(&st.core.sid, &receipt.response_records)? != resp_commit {
        return refused("the response records are not the ones the seats committed to");
    }
    // The disclosed secrets, each against its commitment before it opens anything.
    let response = match &receipt.disclosed_sats {
        Some(sats) => {
            if pqtlsn_wire::digest::sats_commitment(&h, sats) != st.core.sats_commit {
                return refused("the disclosed SATS_0 is not the one the seats committed to");
            }
            let sats: [u8; 32] = sats.as_slice().try_into().or_else(|_| refused("SATS_0 is not 32 bytes"))?;
            Some(open_stream(&sats, &receipt.response_records)?)
        }
        None => None,
    };
    let request = match &receipt.disclosed_cats {
        Some(cats) => {
            if pqtlsn_wire::digest::cats_commitment(&h, cats) != st.core.cats_commit {
                return refused("the disclosed CATS_0 is not the one the seats committed to");
            }
            let cats: [u8; 32] = cats.as_slice().try_into().or_else(|_| refused("CATS_0 is not 32 bytes"))?;
            let opened = open_stream(&cats, &receipt.request_records)?;
            let attested: Vec<u8> = requests.iter().flat_map(|r| r.text.iter().copied()).collect();
            let private: Vec<bool> =
                requests.iter().flat_map(|r| (0..r.text.len()).map(move |j| r.private.iter().any(|p| p.contains(&j)))).collect();
            if opened.plaintext.len() != attested.len()
                || opened.plaintext.iter().zip(&attested).zip(&private).any(|((got, want), hidden)| !hidden && got != want)
            {
                return refused("the request records do not open to the attested templates");
            }
            Some(opened)
        }
        None => None,
    };
    Ok(VerifiedReceipt {
        statement_bytes: signed.signed.to_vec(),
        server_name: signed.server_name.to_vec(),
        server_key: signed.server_key,
        statement: st,
        signers,
        requests,
        response,
        request,
        receipt,
    })
}

/// The chain's leaf certificate carries the key the seats verified: SHA-256 of its
/// SubjectPublicKeyInfo is the signed `server_key`.
fn check_leaf_key(certificate_chain: &[Vec<u8>], server_key: &[u8; 32]) -> Result<(), ZkTlsError> {
    let Some(leaf) = certificate_chain.first() else { return refused("no certificate is carried") };
    let (_, cert) = x509_parser::parse_x509_certificate(leaf).or_else(|_| refused("the leaf certificate does not parse"))?;
    if crate::key_schedule::spki_sha256(cert.public_key().raw) != *server_key {
        return refused("the leaf certificate's key is not the one the seats verified");
    }
    Ok(())
}

/// Validate `certificate_chain` for `server_name` at `time_unix` under `anchors`, the verifier's
/// own DER trust anchors (the seats' roots are not in the statement): a WebPKI
/// server-authentication path to an anchor (`tee_verify_core::x509_chain::verify_server_auth_chain`)
/// and a leaf naming the server.
fn verify_server_chain(certificate_chain: &[Vec<u8>], server_name: &[u8], time_unix: u64, anchors: &[Vec<u8>]) -> Result<(), ZkTlsError> {
    let chain: Vec<&[u8]> = certificate_chain.iter().map(Vec::as_slice).collect();
    let Some(leaf) = chain.first() else { return refused("no certificate is carried") };
    let at = i64::try_from(time_unix).or_else(|_| refused("the statement's time is out of range"))?;
    tee_verify_core::x509_chain::verify_server_auth_chain(&chain, anchors, at)
        .map_err(|e| ZkTlsError::Handshake(format!("the chain does not verify to an anchor at the statement's time: {e}")))?;
    let leaf = tee_verify_core::x509_chain::parse_cert(leaf).map_err(ZkTlsError::Handshake)?;
    crate::key_schedule::check_leaf_for_server_name(&leaf, server_name)
}

/// Re-validate the receipt's certificate chain for its server name at the statement's time under
/// `anchors`, the verifier's own DER trust anchors (see [`verify_server_chain`]).
pub fn verify_chain(v: &VerifiedReceipt, anchors: &[Vec<u8>]) -> Result<(), ZkTlsError> {
    verify_server_chain(&v.receipt.certificate_chain, &v.server_name, v.statement.core.time_unix, anchors)
}

/// A notarized fact without its records: the signed message (the statement and its preimage,
/// which names the server and its key), the server's certificate chain and the seats'
/// signatures on the statement. It is what an application carries to show what a pqtlsn
/// session's statement says about a server under roots the reader chooses, revealing neither the
/// records nor a traffic secret.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NotarizedFact {
    pub signed_message: Vec<u8>,
    pub certificate_chain: Vec<Vec<u8>>,
    pub signatures: Vec<SeatSignature>,
}

/// A [`NotarizedFact`] that verified ([`NotarizedFact::verify`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedFact {
    /// The statement the seats signed, and its bytes as signed.
    pub statement: Shared,
    pub statement_bytes: Vec<u8>,
    /// The DNS name the chain was validated for, as the signed preimage states it.
    pub server_name: Vec<u8>,
    /// SHA-256 of the leaf certificate's SubjectPublicKeyInfo.
    pub server_key: [u8; 32],
    /// The seats whose signature verified.
    pub signers: Vec<usize>,
}

impl NotarizedFact {
    /// The fact a verified receipt carries.
    #[must_use]
    pub fn of(v: &VerifiedReceipt) -> Self {
        let r = &v.receipt;
        Self {
            signed_message: r.signed_message.clone(),
            certificate_chain: r.certificate_chain.clone(),
            signatures: r
                .signatures
                .iter()
                .filter_map(|s| r.seat_keys.get(s.seat).map(|k| SeatSignature { seat: s.seat, public_key: k.clone(), signature: s.signature.clone() }))
                .collect(),
        }
    }

    /// The statement at the head of the signed message, as the seats signed it.
    pub fn statement_bytes(&self) -> Result<&[u8], ZkTlsError> {
        Signed::parse(&PqtlsnKeccak, &self.signed_message)
            .map(|s| s.signed)
            .or_else(|e| refused(format!("the signed message does not parse: {e:?}")))
    }

    /// Check the fact under `pins` and the verifier's `anchors`: the signed message parses and its
    /// preimage hashes to the statement's `server_id` (the server's name and key), at least the
    /// statement's threshold of the pinned seats signed the statement
    /// ([`verify_signed_statement`]), the chain's leaf carries that key, and the chain validates
    /// for that name at the statement's time to one of `anchors` ([`verify_server_chain`]).
    pub fn verify(&self, pins: &[[u8; 32]], anchors: &[Vec<u8>]) -> Result<VerifiedFact, ZkTlsError> {
        let signed = Signed::parse(&PqtlsnKeccak, &self.signed_message)
            .or_else(|e| refused(format!("the signed message does not parse: {e:?}")))?;
        let (statement, signers) = verify_signed_statement(signed.signed, pins, &self.signatures)?;
        check_leaf_key(&self.certificate_chain, &signed.server_key)?;
        verify_server_chain(&self.certificate_chain, signed.server_name, statement.core.time_unix, anchors)?;
        Ok(VerifiedFact {
            statement,
            statement_bytes: signed.signed.to_vec(),
            server_name: signed.server_name.to_vec(),
            server_key: signed.server_key,
            signers,
        })
    }
}

/// The public instance of a witnessed call that the receipt fixes
/// (`PanZk.WitnessedCall.Statement.CallInstance`'s `serverName` and `statement`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessedCallInstance {
    pub server_name: Vec<u8>,
    /// The signed statement's bytes; its `sid`, `context`, `cats_commit`, `sats_commit`,
    /// `req_commit` and `resp_commit` are what the proof binds to.
    pub statement: Vec<u8>,
}

/// The part of a witnessed call's witness that comes from the notarization
/// (`PanZk.WitnessedCall.Statement.CallWitness`'s `spkiSha256`, `requestRecords`,
/// `responseRecords`, `cats`, `sats`). Hole values, salts and credentials come from the call's
/// template side.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessedCallRecords {
    pub spki_sha256: [u8; 32],
    pub request_records: Vec<Vec<u8>>,
    pub response_records: Vec<Vec<u8>>,
    /// `CATS_0`, which the statement commits to (`cats_commit`).
    pub cats: [u8; 32],
    /// `SATS_0`, which the statement commits to (`sats_commit`).
    pub sats: [u8; 32],
}

/// The instance and the notarization's part of the witness, from a receipt that verified with
/// both secrets disclosed.
pub fn witness(v: &VerifiedReceipt) -> Result<(WitnessedCallInstance, WitnessedCallRecords), ZkTlsError> {
    let secret = |s: &Option<Vec<u8>>, name: &str| -> Result<[u8; 32], ZkTlsError> {
        s.as_deref().and_then(|b| b.try_into().ok()).ok_or_else(|| ZkTlsError::Witness(format!("the receipt does not disclose {name}")))
    };
    Ok((
        WitnessedCallInstance { server_name: v.server_name.clone(), statement: v.statement_bytes.clone() },
        WitnessedCallRecords {
            spki_sha256: v.server_key,
            request_records: v.receipt.request_records.clone(),
            response_records: v.receipt.response_records.clone(),
            cats: secret(&v.receipt.disclosed_cats, "CATS_0")?,
            sats: secret(&v.receipt.disclosed_sats, "SATS_0")?,
        },
    ))
}
