//! A pqtlsn notarization read and checked on pqtlsn's own bytes, and the witness of a witnessed
//! call taken from it.
//!
//! Every format is pqtlsn's, from its dependency-free `pqtlsn-wire`: the receipt bytes
//! ([`pqtlsn_wire::receipt::Receipt`], `pqtlsn-receipt/6`), the signed message and its preimage
//! ([`pqtlsn_wire::signed::Signed`]), the statement ([`pqtlsn_wire::statement`], v2, which signs a
//! commitment to `CATS_0` as well as to `SATS_0`), the request templates
//! ([`pqtlsn_wire::template`]), the record commitments ([`pqtlsn_wire::records`]) and the digests
//! ([`pqtlsn_wire::digest`]). This module supplies what pqtlsn leaves to its caller: the Keccak-256
//! ([`PqtlsnKeccak`]), the FIPS 204 ML-DSA-87 verifier (`qsag_cred::ml_dsa_verify`), SHA-256 and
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
//! The WebPKI chain is checked separately ([`verify_chain`]), under roots the verifier chooses;
//! the seats' roots are not in the statement.
//!
//! Consumers that read a response today read it from the disclosed `SATS_0`
//! ([`VerifiedReceipt::response`]); the witnessed-call proof (`PanZk.WitnessedCall.Statement`,
//! whose witness [`witness`] produces) replaces that disclosure with a proof about the hidden
//! plaintext.

pub use pqtlsn_wire;
use pqtlsn_wire::Keccak;
use pqtlsn_wire::statement::{Shared, Statement};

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
            && qsag_cred::ml_dsa_verify(
                qsag_cred::MlDsaLevel::MlDsa87,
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
pub fn seat_key_pair(seed: &[u8; 32]) -> (Vec<u8>, qsag_cred::MlDsaSigningKey) {
    qsag_cred::ml_dsa_keygen_from_seed(qsag_cred::MlDsaLevel::MlDsa87, seed)
}

/// Seat `seat`'s signature on `statement_bytes`, as a pqtlsn seat signs: ML-DSA-87 under
/// [`pqtlsn_wire::statement::MLDSA_CONTEXT`] (deterministic signing).
#[must_use]
pub fn seat_sign(seat: usize, public_key: &[u8], signing_key: &qsag_cred::MlDsaSigningKey, statement_bytes: &[u8]) -> Option<SeatSignature> {
    let signature = qsag_cred::ml_dsa_sign_deterministic(signing_key, statement_bytes, pqtlsn_wire::statement::MLDSA_CONTEXT)?;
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
