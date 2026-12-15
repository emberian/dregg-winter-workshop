//! Bridge from `pqtlsn` post-quantum TLS 1.3 deferred-release notarizations
//! (`MLKEM1024 = 0x0202`, `X25519MLKEM768 = 0x11EC`, `MLKEM768 = 0x0201`) into `panzk-zktls`'s
//! zero-knowledge word-spine key-schedule + ChaCha20-Poly1305 HTTP/1.1 & JSON prover.
//!
//! # How the two halves compose
//!
//! 1. **`pqtlsn` side (live PQ TLS 1.3 MPC handshake & deferred release):**
//!    The prover and a `(t, N)` quorum of notary seats run a shared post-quantum TLS 1.3 handshake
//!    (`MLKEM1024`, `X25519MLKEM768`, or `MLKEM768`), open only `CHTS`/`SHTS` so each seat verifies
//!    the server's certificate chain and `Finished` natively, fix the encrypted request and response
//!    records on the wire, and sign a deferred-release transcript with post-quantum seat keys
//!    (`ML-DSA-87`, `ML-DSA-44`, or `JortsKeccak256` Everyday80 `WOTS+C` Merkle-tree keys).
//!    Only after `t` distinct seats have endorsed the committed records is `SATS_0` released (via
//!    a release token opening `release_lock`, a pad opening `pad_commit`, and `masked ^ pad`
//!    opening `sats_commit`, or via `(t, N)` Shamir share reconstruction).
//! 2. **`panzk-zktls` side (zero-knowledge word-spine record & JSON discharge):**
//!    Without revealing `handshake_secret`, `SATS_0`, credential headers, response cookies, or
//!    unrelated JSON strings, [`prove_pqtlsn_session_exchange`] proves on the Lean-emitted 64-bit
//!    word spine that a hidden `handshake_secret` derives *both* the quorum-endorsed `opened_shts`
//!    *and* the RFC 8446 `CATS_0`/`SATS_0` write keys & per-record nonces that open both committed
//!    records to strict HTTP/1.1 framing + structural JSON path claims.
//! 3. **Downgrade refusal (`PqGroupPolicy`):**
//!    Classical TLS 1.3 groups (`secp256r1 = 0x0017`, `secp384r1 = 0x0018`, `x25519 = 0x001D`) are
//!    unconditionally refused under [`PqGroupPolicy::RequirePostQuantum`], both when a seat opens
//!    `ServerHello` ([`check_pqtlsn_server_hello_group`]) and when a verifier checks a transcript
//!    or exchange receipt.
//!
//! Wire-format decoders for `pqtlsn`'s 355-byte `pqtlsn/statement` v1 ([`PqTlsnWireStatement`]) and
//! 212-byte `sol-pqtlsn/endorse/v3` ([`PqTlsnSolEndorsement`]) plus its exact `Jorts Everyday80`
//! verifier ([`jorts_ev80_verify`]) are self-contained over `dsig_field::keccak` and `qsag_cred`,
//! keeping zero external path dependencies.

use core::ops::Range;

use dreggference_wire::mldsa44::mldsa44_verify;
use dsig_field::keccak::{Keccak256, digest50_framed as digest50, sha3_256};
use dsig_field::rng::XofRng;
use qsag_cred::{MlDsaLevel, ml_dsa_verify};

use crate::http::{
    REDACTED_VALUE_BYTE, check_http11_request_framing, redact_tls13_http_request,
};
use crate::json::JsonPathSegment;
use crate::key_schedule::{
    CertPinPolicy, TLS13_CHACHA20_POLY1305_SHA256, Tls13Direction, Tls13KeyBinding, WireRecord,
    application_traffic_secret, open_server_handshake_flight, server_handshake_traffic_secret,
    server_hello_key_share,
};
use crate::provenance::{
    Digest50, check_body_opening, request_commitment, request_reveals, sni_is_canonical,
};
use crate::session::{
    SessionExchangeClaim, SessionRequestOpening, SessionResponseOpening, read_template,
};
use crate::threshold_notary::{ExchangeWire, NotaryObservation};
use crate::{
    BinZkProfile, RecordKeying, RecordKeyingStatement, SpineOptions, WordChaChaPolyReceipt,
    ZkTlsError, check_printable_ranges, prove_word_spine_with, tls13_record_aad,
    verify_word_spine_with,
};

// ---------------------------------------------------------------------------------------------
// Protocol constants matching `pqtlsn-wire` and `pqtlsn-sol-wire` byte-for-byte.
// ---------------------------------------------------------------------------------------------

/// Domain separator and `ML-DSA` context string for [`PqTlsnDeferredTranscript`] endorsements.
pub const PQTLSN_BRIDGE_DOMAIN: &[u8] = b"PZKTLS/PQTLSN-BRIDGE/v1";
const PQTLSN_BRIDGE_ENDORSE_DOMAIN: &[u8] = b"PZKTLS/PQTLSN-BRIDGE/v1/endorse";
const PQTLSN_BRIDGE_TRANSCRIPT_DOMAIN: &[u8] = b"PZKTLS/PQTLSN-BRIDGE/v1/transcript";
const PQTLSN_BRIDGE_COMMITTEE_DOMAIN: &[u8] = b"PZKTLS/PQTLSN-BRIDGE/v1/committee";
const PQTLSN_BRIDGE_COMMITMENTS_DOMAIN: &[u8] = b"PZKTLS/PQTLSN-BRIDGE/v1/commitments";
const PQTLSN_BRIDGE_KEY_DOMAIN: &[u8] = b"PZKTLS/PQTLSN-BRIDGE/v1/key";
const PQTLSN_BRIDGE_EXCHANGE_DOMAIN: &[u8] = b"PZKTLS/PQTLSN-EXCH/v1";

/// `pqtlsn/statement` v1 fixed 16-byte magic header.
pub const PQTLSN_STATEMENT_TAG: [u8; 16] = *b"pqtlsn/statement";
/// `pqtlsn/statement` v1 version byte.
pub const PQTLSN_STATEMENT_VERSION: u8 = 1;
/// `pqtlsn/statement` v1 ML-DSA-87 signing context string.
pub const PQTLSN_STATEMENT_MLDSA_CONTEXT: &[u8] = b"pqtlsn/statement/v1";
/// Fixed encoded byte length of a shared `pqtlsn/statement` v1 (kinds 1, 2, 4).
pub const PQTLSN_STATEMENT_SHARED_LEN: usize = 355;
/// Authenticated MPC engine byte (`pqtlsn_wire::statement::ENGINE_AUTHENTICATED`): peek-resistant.
pub const PQTLSN_ENGINE_AUTHENTICATED: u8 = 1;
/// Asymmetric garble-then-prove engine byte (`pqtlsn_wire::statement::ENGINE_ASYMMETRIC`).
pub const PQTLSN_ENGINE_ASYMMETRIC: u8 = 2;

/// Domain separator for `sol-pqtlsn/endorse/v3` Jorts Everyday80 endorsements.
pub const PQTLSN_SOL_ENDORSE_DOMAIN: &[u8] = b"sol-pqtlsn/endorse/v3";
/// Domain separator for `sol-pqtlsn/release-lock/v1` release token locks.
pub const PQTLSN_SOL_LOCK_DOMAIN: &[u8] = b"sol-pqtlsn/release-lock/v1";
/// Fixed encoded byte length of [`PqTlsnSolEndorsement::to_bytes`].
pub const PQTLSN_SOL_ENDORSEMENT_BYTES: usize = 32 * 6 + 8 + 4 + 8;

/// `pqtlsn` Keccak-256 commitment domain strings (`pqtlsn_wire::digest` / `pqtlsn_wire::records`).
pub const PQTLSN_SATS_DOMAIN: &[u8] = b"pqtlsn/sats";
pub const PQTLSN_PAD_DOMAIN: &[u8] = b"pqtlsn/pad";
pub const PQTLSN_MASKED_DOMAIN: &[u8] = b"pqtlsn/masked";
pub const PQTLSN_SEAT_KEYS_DOMAIN: &[u8] = b"pqtlsn/seat-keys";
pub const PQTLSN_SERVER_DOMAIN: &[u8] = b"pqtlsn/server";
pub const PQTLSN_TRANSCRIPT_DOMAIN: &[u8] = b"pqtlsn/transcript";
pub const PQTLSN_SHARES_DOMAIN: &[u8] = b"pqtlsn/shares";
pub const PQTLSN_REQUEST_RECORDS_DOMAIN: &[u8] = b"pqtlsn/req/v1";
pub const PQTLSN_RESPONSE_RECORDS_DOMAIN: &[u8] = b"pqtlsn/resp/v1";
const PQTLSN_RECORD_HEADER_DOMAIN: &[u8] = b"pqtlsn/rhdr";
const PQTLSN_RECORD_CHUNK_DOMAIN: &[u8] = b"pqtlsn/chunk";
const PQTLSN_MERKLE_NODE_DOMAIN: &[u8] = b"pqtlsn/node";
const PQTLSN_RECORD_CHUNK_BYTES: usize = 64;

/// TLS 1.3 IANA `NamedGroup` code points.
pub const GROUP_SECP256R1: u16 = 0x0017;
pub const GROUP_SECP384R1: u16 = 0x0018;
pub const GROUP_X25519: u16 = 0x001D;
pub const GROUP_MLKEM768: u16 = 0x0201;
pub const GROUP_MLKEM1024: u16 = 0x0202;
pub const GROUP_X25519_MLKEM768: u16 = 0x11EC;

/// Largest `(t, N)` committee size supported by this bridge.
pub const MAX_PQTLSN_COMMITTEE_SIZE: usize = 255;

/// FIPS 204 `ML-DSA-87` verification key length in bytes.
pub const MLDSA87_PK_LEN: usize = 2592;
/// FIPS 204 `ML-DSA-87` signature length in bytes.
pub const MLDSA87_SIG_LEN: usize = 4627;
/// FIPS 204 `ML-DSA-44` verification key length in bytes.
pub const MLDSA44_PK_LEN: usize = dreggference_wire::mldsa44::MLDSA44_PK_LEN;
/// FIPS 204 `ML-DSA-44` signature length in bytes.
pub const MLDSA44_SIG_LEN: usize = dreggference_wire::mldsa44::MLDSA44_SIG_LEN;

/// `JortsKeccak256` Everyday80 constants matching `pqtlsn/sol/wire/src/jorts.rs` and `qsag-core`.
const JORTS_PROFILE_EV80: u8 = 1;
const JORTS_N: usize = 20;
const JORTS_W: usize = 32;
const JORTS_W_STEPS: usize = JORTS_W - 1;
const JORTS_V: usize = 32;
const JORTS_TARGET_SUM: usize = 640;
const JORTS_MAX_GRIND: u32 = 1 << 24;
/// `JortsKeccak256` Everyday80 public key length: `pk_seed (20) || pk_root (20)`.
pub const JORTS_EV80_PK_LEN: usize = 2 * JORTS_N;
/// Tallest Merkle tree height accepted for `Jorts Everyday80` (`2^16 = 65,536` leaves).
pub const JORTS_EV80_MAX_HEIGHT: usize = 16;
/// Standard `pqtlsn` seat daemon tree height (`988 B` signature).
pub const JORTS_EV80_SEAT_HEIGHT: usize = 16;
/// Maximum `Jorts Everyday80` signature length (`height = 16`).
pub const JORTS_EV80_MAX_SIG_LEN: usize = jorts_ev80_sig_len(JORTS_EV80_MAX_HEIGHT);

fn provenance<T>(why: impl Into<String>) -> Result<T, ZkTlsError> {
    Err(ZkTlsError::Provenance(why.into()))
}

fn handshake<T>(why: impl Into<String>) -> Result<T, ZkTlsError> {
    Err(ZkTlsError::Handshake(why.into()))
}

fn keccak256v(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Keccak256::new();
    for part in parts {
        h.update(part);
    }
    h.finalize()
}

fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

// ---------------------------------------------------------------------------------------------
// TLS 1.3 Post-Quantum NamedGroup & Downgrade Refusal Policy
// ---------------------------------------------------------------------------------------------

/// Post-quantum TLS 1.3 `NamedGroup` code points supported by `pqtlsn`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u16)]
pub enum PqNamedGroup {
    /// Pure post-quantum `MLKEM768` (`0x0201`).
    MlKem768 = GROUP_MLKEM768,
    /// Pure post-quantum `MLKEM1024` (`0x0202`, NIST Cat-5 / CNSA 2.0).
    MlKem1024 = GROUP_MLKEM1024,
    /// Hybrid post-quantum `X25519MLKEM768` (`0x11EC`).
    X25519MlKem768 = GROUP_X25519_MLKEM768,
}

impl PqNamedGroup {
    /// Decode a TLS 1.3 `NamedGroup` wire ID; returns `None` for classical or unknown groups.
    #[must_use]
    pub const fn from_id(id: u16) -> Option<Self> {
        match id {
            GROUP_MLKEM768 => Some(Self::MlKem768),
            GROUP_MLKEM1024 => Some(Self::MlKem1024),
            GROUP_X25519_MLKEM768 => Some(Self::X25519MlKem768),
            _ => None,
        }
    }

    /// TLS 1.3 `NamedGroup` code point (`0x0201`, `0x0202`, or `0x11EC`).
    #[must_use]
    pub const fn id(self) -> u16 {
        self as u16
    }

    /// Whether this group has no classical Diffie-Hellman component.
    #[must_use]
    pub const fn is_pure_post_quantum(self) -> bool {
        matches!(self, Self::MlKem768 | Self::MlKem1024)
    }

    /// Human-readable IANA group name.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::MlKem768 => "MLKEM768",
            Self::MlKem1024 => "MLKEM1024",
            Self::X25519MlKem768 => "X25519MLKEM768",
        }
    }
}

/// Which TLS 1.3 key-exchange groups a relying party or notary seat accepts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PqGroupPolicy {
    /// Accept any `pqtlsn` post-quantum group (`MLKEM1024`, `X25519MLKEM768`, `MLKEM768`),
    /// unconditionally refusing classical downgrades such as `secp256r1` (`0x0017`), `secp384r1`
    /// (`0x0018`), or `x25519` (`0x001D`).
    RequirePostQuantum,
    /// Accept only pure post-quantum ML-KEM groups (`MLKEM1024` or `MLKEM768`), refusing hybrid
    /// and classical groups.
    RequirePurePostQuantum,
    /// Require one exact post-quantum group (e.g., `PqNamedGroup::MlKem1024`).
    Exact(PqNamedGroup),
}

impl PqGroupPolicy {
    /// Check whether `named_group` satisfies this policy, returning the parsed [`PqNamedGroup`]
    /// or a fail-closed [`ZkTlsError::Handshake`] error on classical downgrade or mismatch.
    pub fn admits(&self, named_group: u16) -> Result<PqNamedGroup, ZkTlsError> {
        let Some(group) = PqNamedGroup::from_id(named_group) else {
            let label = match named_group {
                GROUP_SECP256R1 => "classical secp256r1 (0x0017)",
                GROUP_SECP384R1 => "classical secp384r1 (0x0018)",
                GROUP_X25519 => "classical x25519 (0x001D)",
                _ => "non-post-quantum or unknown group",
            };
            return handshake(format!(
                "refusing TLS 1.3 key-exchange downgrade to {label} (0x{named_group:04X})"
            ));
        };
        match self {
            Self::RequirePostQuantum => Ok(group),
            Self::RequirePurePostQuantum => {
                if group.is_pure_post_quantum() {
                    Ok(group)
                } else {
                    handshake(format!(
                        "policy requires pure post-quantum ML-KEM, refusing hybrid {} (0x{:04X})",
                        group.name(),
                        group.id()
                    ))
                }
            }
            Self::Exact(expected) => {
                if group == *expected {
                    Ok(group)
                } else {
                    handshake(format!(
                        "policy pins {} (0x{:04X}), refusing {} (0x{:04X})",
                        expected.name(),
                        expected.id(),
                        group.name(),
                        group.id()
                    ))
                }
            }
        }
    }

    /// Canonical 3-byte policy encoding for caveat digests and wire framing.
    #[must_use]
    pub const fn tag_bytes(self) -> [u8; 3] {
        match self {
            Self::RequirePostQuantum => [0, 0, 0],
            Self::RequirePurePostQuantum => [1, 0, 0],
            Self::Exact(g) => {
                let id = g.id().to_le_bytes();
                [2, id[0], id[1]]
            }
        }
    }

    /// Decode a policy from [`Self::tag_bytes`].
    #[must_use]
    pub const fn from_tag_bytes(bytes: [u8; 3]) -> Option<Self> {
        match bytes[0] {
            0 if bytes[1] == 0 && bytes[2] == 0 => Some(Self::RequirePostQuantum),
            1 if bytes[1] == 0 && bytes[2] == 0 => Some(Self::RequirePurePostQuantum),
            2 => match PqNamedGroup::from_id(u16::from_le_bytes([bytes[1], bytes[2]])) {
                Some(g) => Some(Self::Exact(g)),
                None => None,
            },
            _ => None,
        }
    }
}

/// Inspect a `ServerHello`'s `key_share` extension (RFC 8446 §4.2.8) and verify that its selected
/// `NamedGroup` satisfies `policy`, refusing classical `secp256r1` (`0x0017`) downgrades.
pub fn check_pqtlsn_server_hello_group(
    server_hello: &[u8],
    policy: &PqGroupPolicy,
) -> Result<PqNamedGroup, ZkTlsError> {
    let (group, _key_exchange) = server_hello_key_share(server_hello)?;
    policy.admits(group)
}

// ---------------------------------------------------------------------------------------------
// Exact `pqtlsn` Keccak-256 Digest & Record Commitment Helpers
// ---------------------------------------------------------------------------------------------

/// `Keccak-256("pqtlsn/sats" || SATS_0)` (`pqtlsn_wire::digest::sats_commitment`).
#[must_use]
pub fn pqtlsn_sats_commitment(sats: &[u8]) -> [u8; 32] {
    keccak256v(&[PQTLSN_SATS_DOMAIN, sats])
}

/// `Keccak-256("pqtlsn/pad" || pad || salt)` (`pqtlsn_wire::digest::pad_commitment`).
#[must_use]
pub fn pqtlsn_pad_commitment(pad: &[u8], salt: &[u8; 32]) -> [u8; 32] {
    keccak256v(&[PQTLSN_PAD_DOMAIN, pad, salt])
}

/// `Keccak-256("pqtlsn/masked" || masked)` (`pqtlsn_wire::digest::masked_commitment`).
#[must_use]
pub fn pqtlsn_masked_commitment(masked: &[u8]) -> [u8; 32] {
    keccak256v(&[PQTLSN_MASKED_DOMAIN, masked])
}

/// `Keccak-256("sol-pqtlsn/release-lock/v1" || token)` (`pqtlsn_sol_wire::release::lock`).
#[must_use]
pub fn pqtlsn_release_lock(token: &[u8; 32]) -> [u8; 32] {
    keccak256v(&[PQTLSN_SOL_LOCK_DOMAIN, token])
}

/// `Keccak-256("pqtlsn/transcript" || hello_hash || handshake_hash || shts)`.
#[must_use]
pub fn pqtlsn_transcript_id(
    hello_hash: &[u8; 32],
    handshake_hash: &[u8; 32],
    opened_shts: &[u8; 32],
) -> [u8; 32] {
    keccak256v(&[PQTLSN_TRANSCRIPT_DOMAIN, hello_hash, handshake_hash, opened_shts])
}

/// `Keccak-256("pqtlsn/server" || len(1) || server_name || spki_sha256)`.
#[must_use]
pub fn pqtlsn_server_id(server_name: &[u8], spki_sha256: &[u8; 32]) -> Option<[u8; 32]> {
    let len = u8::try_from(server_name.len()).ok()?;
    Some(keccak256v(&[PQTLSN_SERVER_DOMAIN, &[len], server_name, spki_sha256]))
}

/// `Keccak-256("pqtlsn/seat-keys" || SHA3-256(pk_0) || ... || SHA3-256(pk_{N-1}))`.
#[must_use]
pub fn pqtlsn_seat_keys_digest(seat_public_keys: &[&[u8]]) -> [u8; 32] {
    let mut h = Keccak256::new();
    h.update(PQTLSN_SEAT_KEYS_DOMAIN);
    for pk in seat_public_keys {
        h.update(&sha3_256(pk));
    }
    h.finalize()
}

/// `Keccak-256("pqtlsn/shares" || c_0 || ... || c_{N-1})`.
#[must_use]
pub fn pqtlsn_share_root(commitments: &[[u8; 32]]) -> [u8; 32] {
    let mut h = Keccak256::new();
    h.update(PQTLSN_SHARES_DOMAIN);
    for c in commitments {
        h.update(c);
    }
    h.finalize()
}

/// Serialize a [`WireRecord`] into `pqtlsn`'s wire record format:
/// `5-byte TLS 1.3 header || ciphertext || 16-byte tag`.
pub fn pqtlsn_wire_record_bytes(record: &WireRecord) -> Result<Vec<u8>, ZkTlsError> {
    let aad = tls13_record_aad(record.ciphertext.len())?;
    let mut out = Vec::with_capacity(5 + record.ciphertext.len() + 16);
    out.extend_from_slice(&aad);
    out.extend_from_slice(&record.ciphertext);
    out.extend_from_slice(&record.tag);
    Ok(out)
}

fn split_pqtlsn_wire_record(record: &[u8]) -> Result<([u8; 5], &[u8], [u8; 16]), ZkTlsError> {
    if record.len() < 5 + 17 {
        return provenance("pqtlsn wire record is truncated");
    }
    let header: [u8; 5] = record[..5].try_into().unwrap();
    if header[..3] != [0x17, 0x03, 0x03] {
        return provenance("pqtlsn wire record header is not TLS 1.3 ApplicationData (17 03 03)");
    }
    let len = usize::from(u16::from_be_bytes([header[3], header[4]]));
    if len != record.len() - 5 || len > crate::TLS13_MAX_RECORD_PAYLOAD || len <= 16 {
        return provenance("pqtlsn wire record length header does not match payload");
    }
    let tag: [u8; 16] = record[record.len() - 16..].try_into().unwrap();
    Ok((header, &record[5..record.len() - 16], tag))
}

fn rfc6962_mth(leaves: &[[u8; 32]]) -> [u8; 32] {
    match leaves.len() {
        0 => [0u8; 32],
        1 => leaves[0],
        n => {
            let k = 1usize << (usize::BITS - 1 - (n - 1).leading_zeros());
            let left = rfc6962_mth(&leaves[..k]);
            let right = rfc6962_mth(&leaves[k..]);
            keccak256v(&[PQTLSN_MERKLE_NODE_DOMAIN, &left, &right])
        }
    }
}

/// Exact `pqtlsn_wire::records::commitment` over a sequence of wire records
/// (`header(5) || ciphertext || tag(16)`).
pub fn pqtlsn_merkle_records_commitment(
    domain: &[u8],
    sid: &[u8; 32],
    records: &[&[u8]],
) -> Result<[u8; 32], ZkTlsError> {
    let mut rec_roots = Vec::with_capacity(records.len());
    for (i, rec) in records.iter().enumerate() {
        let (header, ct, tag) = split_pqtlsn_wire_record(rec)?;
        let rec_idx = u32::try_from(i)
            .map_err(|_| ZkTlsError::InvalidShape("too many pqtlsn wire records".into()))?;
        let mut leaves = Vec::with_capacity(1 + ct.len().div_ceil(PQTLSN_RECORD_CHUNK_BYTES));
        leaves.push(keccak256v(&[
            PQTLSN_RECORD_HEADER_DOMAIN,
            &rec_idx.to_le_bytes(),
            &header,
            &tag,
        ]));
        for (j, chunk) in ct.chunks(PQTLSN_RECORD_CHUNK_BYTES).enumerate() {
            leaves.push(keccak256v(&[
                PQTLSN_RECORD_CHUNK_DOMAIN,
                &rec_idx.to_le_bytes(),
                &(j as u32).to_le_bytes(),
                chunk,
            ]));
        }
        rec_roots.push(rfc6962_mth(&leaves));
    }
    let root = rfc6962_mth(&rec_roots);
    let n = u32::try_from(records.len())
        .map_err(|_| ZkTlsError::InvalidShape("too many pqtlsn wire records".into()))?;
    Ok(keccak256v(&[domain, sid, &n.to_le_bytes(), &root]))
}

/// Exact `pqtlsn` deferred response buffer commitment (`Keccak-256` of tiled `0x17 0x03 0x03`
/// records concatenated).
pub fn pqtlsn_deferred_response_commitment(records: &[&[u8]]) -> Result<[u8; 32], ZkTlsError> {
    if records.is_empty() {
        return provenance("deferred response commitment requires at least one TLS 1.3 record");
    }
    let mut h = Keccak256::new();
    for rec in records {
        split_pqtlsn_wire_record(rec)?;
        h.update(rec);
    }
    Ok(h.finalize())
}

// ---------------------------------------------------------------------------------------------
// Self-contained `JortsKeccak256` Everyday80 verifier & signer (matches `pqtlsn/sol/wire` & `qsag`)
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Copy)]
#[repr(u8)]
enum JortsRole {
    WotsPrf = 0,
    WotsChainF = 1,
    WotsLeafPk = 2,
    MerkleTree = 3,
    DigestGrind = 4,
    MsgBind = 5,
}

const fn jorts_adrs(role: JortsRole, key_pair: u32, idx1: u32, idx2: u32) -> [u8; 16] {
    let kp = key_pair.to_le_bytes();
    let a = idx1.to_le_bytes();
    let b = idx2.to_le_bytes();
    [
        JORTS_PROFILE_EV80,
        role as u8,
        0,
        0,
        kp[0],
        kp[1],
        kp[2],
        kp[3],
        a[0],
        a[1],
        a[2],
        a[3],
        b[0],
        b[1],
        b[2],
        b[3],
    ]
}

const fn jorts_valid_height(height: usize) -> bool {
    height >= 1 && height <= JORTS_EV80_MAX_HEIGHT
}

/// Exact signature byte length of a `JortsKeccak256` Everyday80 key of `height`
/// (`868 B` for `h = 10`, `988 B` for `h = 16`).
#[must_use]
pub const fn jorts_ev80_sig_len(height: usize) -> usize {
    4 + 4 + JORTS_N + JORTS_V * JORTS_N + height * JORTS_N
}

fn jorts_trunc(digest: &[u8; 32]) -> [u8; JORTS_N] {
    let mut out = [0u8; JORTS_N];
    out.copy_from_slice(&digest[..JORTS_N]);
    out
}

fn jorts_digits(codeword: &[u8; JORTS_N], out: &mut [u8; JORTS_V]) -> bool {
    let mut sum = 0usize;
    for g in 0..4 {
        let mut b = [0u8; 8];
        b[..5].copy_from_slice(&codeword[5 * g..5 * g + 5]);
        let bits = u64::from_le_bytes(b);
        for k in 0..8 {
            let d = ((bits >> (5 * k)) & 0x1F) as u8;
            out[8 * g + k] = d;
            sum += usize::from(d);
        }
    }
    sum == JORTS_TARGET_SUM
}

fn jorts_msg_binding(
    pk: &[u8; JORTS_EV80_PK_LEN],
    leaf: u32,
    salt: &[u8; JORTS_N],
    digest: &[u8; 32],
) -> [u8; 32] {
    keccak256v(&[&jorts_adrs(JortsRole::MsgBind, leaf, 0, 0), pk, salt, digest])
}

fn jorts_codeword(
    pk_seed: &[u8; JORTS_N],
    leaf: u32,
    ctr: u32,
    binding: &[u8; 32],
) -> [u8; JORTS_N] {
    jorts_trunc(&keccak256v(&[
        &jorts_adrs(JortsRole::DigestGrind, leaf, 0, ctr),
        pk_seed,
        binding,
    ]))
}

fn jorts_chain(
    pk_seed: &[u8; JORTS_N],
    leaf: u32,
    chain_idx: u32,
    from: usize,
    to: usize,
    node: &[u8; JORTS_N],
) -> [u8; JORTS_N] {
    let mut buf = [0u8; 16 + 2 * JORTS_N];
    buf[..16].copy_from_slice(&jorts_adrs(JortsRole::WotsChainF, leaf, chain_idx, 0));
    buf[16..16 + JORTS_N].copy_from_slice(pk_seed);
    buf[16 + JORTS_N..].copy_from_slice(node);
    for step in from..to {
        buf[12..16].copy_from_slice(&(step as u32).to_le_bytes());
        let o = keccak256v(&[&buf]);
        buf[16 + JORTS_N..].copy_from_slice(&o[..JORTS_N]);
    }
    let mut out = [0u8; JORTS_N];
    out.copy_from_slice(&buf[16 + JORTS_N..]);
    out
}

fn jorts_leaf_digest(
    pk_seed: &[u8; JORTS_N],
    leaf: u32,
    endpoints: &[u8; JORTS_V * JORTS_N],
) -> [u8; JORTS_N] {
    jorts_trunc(&keccak256v(&[
        &jorts_adrs(JortsRole::WotsLeafPk, leaf, 0, 0),
        pk_seed,
        endpoints,
    ]))
}

fn jorts_tree_node(
    pk_seed: &[u8; JORTS_N],
    level: u32,
    parent: u32,
    left: &[u8; JORTS_N],
    right: &[u8; JORTS_N],
) -> [u8; JORTS_N] {
    jorts_trunc(&keccak256v(&[
        &jorts_adrs(JortsRole::MerkleTree, 0, level, parent),
        pk_seed,
        left,
        right,
    ]))
}

/// Verify a `JortsKeccak256` Everyday80 `WOTS+C` Merkle-tree signature on a 32-byte `digest`
/// under `pk = pk_seed (20) || pk_root (20)` at tree `height` (`1..=16`).
///
/// Returns `Some(leaf_index)` on success, matching `pqtlsn/sol/wire/src/jorts.rs` and
/// `qsag-core/src/jorts_keccak.rs` byte-for-byte.
#[must_use]
pub fn jorts_ev80_verify(
    pk: &[u8; JORTS_EV80_PK_LEN],
    height: usize,
    digest: &[u8; 32],
    sig: &[u8],
) -> Option<u32> {
    if !jorts_valid_height(height) || sig.len() != jorts_ev80_sig_len(height) {
        return None;
    }
    let pk_seed: &[u8; JORTS_N] = pk[..JORTS_N].try_into().ok()?;
    let leaf = u32::from_le_bytes(sig[0..4].try_into().ok()?);
    let ctr = u32::from_le_bytes(sig[4..8].try_into().ok()?);
    if (leaf as usize) >= (1usize << height) || ctr >= JORTS_MAX_GRIND {
        return None;
    }
    let salt: &[u8; JORTS_N] = sig[8..8 + JORTS_N].try_into().ok()?;
    let binding = jorts_msg_binding(pk, leaf, salt, digest);
    let cw = jorts_codeword(pk_seed, leaf, ctr, &binding);
    let mut digits = [0u8; JORTS_V];
    if !jorts_digits(&cw, &mut digits) {
        return None;
    }
    let mut endpoints = [0u8; JORTS_V * JORTS_N];
    let nodes = &sig[8 + JORTS_N..8 + JORTS_N + JORTS_V * JORTS_N];
    for c in 0..JORTS_V {
        let node: &[u8; JORTS_N] = nodes[c * JORTS_N..(c + 1) * JORTS_N].try_into().ok()?;
        let ep = jorts_chain(pk_seed, leaf, c as u32, usize::from(digits[c]), JORTS_W_STEPS, node);
        endpoints[c * JORTS_N..(c + 1) * JORTS_N].copy_from_slice(&ep);
    }
    let mut cur = jorts_leaf_digest(pk_seed, leaf, &endpoints);
    let auth = &sig[8 + JORTS_N + JORTS_V * JORTS_N..];
    for level in 0..height {
        let sib: &[u8; JORTS_N] = auth[level * JORTS_N..(level + 1) * JORTS_N].try_into().ok()?;
        let parent = leaf >> (level + 1);
        cur = if ((leaf >> level) & 1) == 0 {
            jorts_tree_node(pk_seed, level as u32, parent, &cur, sib)
        } else {
            jorts_tree_node(pk_seed, level as u32, parent, sib, &cur)
        };
    }
    ct_eq(&cur, &pk[JORTS_N..]).then_some(leaf)
}

/// Reference `JortsKeccak256` Everyday80 stateful one-time Merkle-tree signing key, matching
/// `pqtlsn/sol/seat-lib/src/jorts.rs` and `qsag-core` byte-for-byte.
pub struct JortsEv80SigningKey {
    sk_seed: [u8; 32],
    pk_seed: [u8; JORTS_N],
    height: usize,
    tree: Vec<Vec<[u8; JORTS_N]>>,
}

impl Drop for JortsEv80SigningKey {
    fn drop(&mut self) {
        self.sk_seed.fill(0);
    }
}

impl JortsEv80SigningKey {
    /// Generate a `Jorts Everyday80` signing key with `2^height` one-time leaves (`1 <= height <= 16`).
    #[must_use]
    pub fn generate(sk_seed: [u8; 32], pk_seed: [u8; JORTS_N], height: usize) -> Self {
        assert!(
            jorts_valid_height(height),
            "Jorts Everyday80 height must be in 1..={JORTS_EV80_MAX_HEIGHT}"
        );
        let n_leaves = 1usize << height;
        let mut leaves = Vec::with_capacity(n_leaves);
        for leaf in 0..n_leaves as u32 {
            let mut endpoints = [0u8; JORTS_V * JORTS_N];
            for c in 0..JORTS_V {
                let mut base = Self::chain_base(&sk_seed, &pk_seed, leaf, c as u32);
                let ep = jorts_chain(&pk_seed, leaf, c as u32, 0, JORTS_W_STEPS, &base);
                base.fill(0);
                endpoints[c * JORTS_N..(c + 1) * JORTS_N].copy_from_slice(&ep);
            }
            leaves.push(jorts_leaf_digest(&pk_seed, leaf, &endpoints));
        }
        let mut tree = vec![leaves];
        for level in 0..height {
            let prev = &tree[level];
            let next: Vec<[u8; JORTS_N]> = (0..prev.len() / 2)
                .map(|p| {
                    jorts_tree_node(&pk_seed, level as u32, p as u32, &prev[2 * p], &prev[2 * p + 1])
                })
                .collect();
            tree.push(next);
        }
        Self { sk_seed, pk_seed, height, tree }
    }

    fn chain_base(sk_seed: &[u8; 32], pk_seed: &[u8; JORTS_N], leaf: u32, chain_idx: u32) -> [u8; JORTS_N] {
        let mut out = keccak256v(&[
            &jorts_adrs(JortsRole::WotsPrf, leaf, chain_idx, 0),
            pk_seed,
            sk_seed,
        ]);
        let res = jorts_trunc(&out);
        out.fill(0);
        res
    }

    /// Tree height (`1..=16`).
    #[must_use]
    pub const fn height(&self) -> usize {
        self.height
    }

    /// Public key `pk_seed (20) || pk_root (20)`.
    #[must_use]
    pub fn public_key(&self) -> [u8; JORTS_EV80_PK_LEN] {
        let mut pk = [0u8; JORTS_EV80_PK_LEN];
        pk[..JORTS_N].copy_from_slice(&self.pk_seed);
        pk[JORTS_N..].copy_from_slice(&self.tree[self.height][0]);
        pk
    }

    /// Sign a 32-byte `digest` using one-time `leaf` and per-signature `salt`.
    /// Callers must never reuse a leaf index across two distinct digests.
    #[must_use]
    pub fn sign(&self, leaf: u32, digest: &[u8; 32], salt: &[u8; JORTS_N]) -> Option<Vec<u8>> {
        if (leaf as usize) >= (1usize << self.height) {
            return None;
        }
        let pk = self.public_key();
        let binding = jorts_msg_binding(&pk, leaf, salt, digest);
        let mut digits = [0u8; JORTS_V];
        let ctr = (0..JORTS_MAX_GRIND)
            .find(|&c| jorts_digits(&jorts_codeword(&self.pk_seed, leaf, c, &binding), &mut digits))?;
        let mut sig = vec![0u8; jorts_ev80_sig_len(self.height)];
        sig[0..4].copy_from_slice(&leaf.to_le_bytes());
        sig[4..8].copy_from_slice(&ctr.to_le_bytes());
        sig[8..8 + JORTS_N].copy_from_slice(salt);
        for c in 0..JORTS_V {
            let mut base = Self::chain_base(&self.sk_seed, &self.pk_seed, leaf, c as u32);
            let node = jorts_chain(&self.pk_seed, leaf, c as u32, 0, usize::from(digits[c]), &base);
            base.fill(0);
            sig[8 + JORTS_N + c * JORTS_N..8 + JORTS_N + (c + 1) * JORTS_N].copy_from_slice(&node);
        }
        let auth = 8 + JORTS_N + JORTS_V * JORTS_N;
        for level in 0..self.height {
            let sib = self.tree[level][((leaf as usize) >> level) ^ 1];
            sig[auth + level * JORTS_N..auth + (level + 1) * JORTS_N].copy_from_slice(&sib);
        }
        (jorts_ev80_verify(&pk, self.height, digest, &sig) == Some(leaf)).then_some(sig)
    }
}

// ---------------------------------------------------------------------------------------------
// Exact `pqtlsn/statement` v1 (355 B) & `sol-pqtlsn/endorse/v3` (212 B) Wire Decoders
// ---------------------------------------------------------------------------------------------

/// Release commitment carried by a shared `pqtlsn/statement` v1 (kinds 1, 2, or 4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PqTlsnWireRelease {
    /// Kind 1: relayed release naming the response records' Merkle commitment.
    Relayed { resp_commit: [u8; 32] },
    /// Kind 2: deferred release naming the prover's pad commitment.
    Deferred { pad_commit: [u8; 32] },
    /// Kind 4: sealed release naming the seat's masked-secret commitment.
    Sealed { masked_commit: [u8; 32] },
}

/// Exact fixed-width 355-byte `pqtlsn/statement` v1 shared-handshake statement
/// (`pqtlsn_wire::statement::Shared`), decoded without a local dependency on `pqtlsn`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PqTlsnWireStatement {
    pub sid: [u8; 32],
    pub context: [u8; 32],
    pub time_unix: u64,
    pub group: u16,
    pub suite: u16,
    pub server_id: [u8; 32],
    pub template: [u8; 32],
    pub req_commit: [u8; 32],
    pub sats_commit: [u8; 32],
    pub seat_keys: [u8; 32],
    pub share_root: [u8; 32],
    pub engine: u8,
    pub binding: u8,
    pub split: u8,
    pub seats: u8,
    pub threshold: u8,
    pub transcript_id: [u8; 32],
    pub release: PqTlsnWireRelease,
}

impl PqTlsnWireStatement {
    /// Encode to the exact 355-byte `pqtlsn/statement` v1 wire format.
    #[must_use]
    pub fn to_bytes(&self) -> [u8; PQTLSN_STATEMENT_SHARED_LEN] {
        let mut b = [0u8; PQTLSN_STATEMENT_SHARED_LEN];
        b[0..16].copy_from_slice(&PQTLSN_STATEMENT_TAG);
        b[16] = PQTLSN_STATEMENT_VERSION;
        b[17] = match self.release {
            PqTlsnWireRelease::Relayed { .. } => 1,
            PqTlsnWireRelease::Deferred { .. } => 2,
            PqTlsnWireRelease::Sealed { .. } => 4,
        };
        b[18..50].copy_from_slice(&self.sid);
        b[50..82].copy_from_slice(&self.context);
        b[82..90].copy_from_slice(&self.time_unix.to_le_bytes());
        b[90..92].copy_from_slice(&self.group.to_le_bytes());
        b[92..94].copy_from_slice(&self.suite.to_le_bytes());
        b[94..126].copy_from_slice(&self.server_id);
        b[126..158].copy_from_slice(&self.template);
        b[158..190].copy_from_slice(&self.req_commit);
        b[190..222].copy_from_slice(&self.sats_commit);
        b[222..254].copy_from_slice(&self.seat_keys);
        b[254..286].copy_from_slice(&self.share_root);
        b[286] = self.engine;
        b[287] = self.binding;
        b[288] = self.split;
        b[289] = self.seats;
        b[290] = self.threshold;
        b[291..323].copy_from_slice(&self.transcript_id);
        let tail = match self.release {
            PqTlsnWireRelease::Relayed { resp_commit } => resp_commit,
            PqTlsnWireRelease::Deferred { pad_commit } => pad_commit,
            PqTlsnWireRelease::Sealed { masked_commit } => masked_commit,
        };
        b[323..355].copy_from_slice(&tail);
        b
    }

    /// Decode a 355-byte shared `pqtlsn/statement` v1 (kinds 1, 2, or 4), enforcing `pqtlsn`'s
    /// tag, version, engine, split, and quorum invariants.
    pub fn from_bytes(b: &[u8]) -> Result<Self, ZkTlsError> {
        if b.len() != PQTLSN_STATEMENT_SHARED_LEN {
            return Err(ZkTlsError::Serialization("pqtlsn/statement v1 shared length must be 355 bytes"));
        }
        if b[0..16] != PQTLSN_STATEMENT_TAG {
            return Err(ZkTlsError::Serialization("invalid pqtlsn/statement tag"));
        }
        if b[16] != PQTLSN_STATEMENT_VERSION {
            return Err(ZkTlsError::Serialization("unsupported pqtlsn/statement version"));
        }
        let kind = b[17];
        if !matches!(kind, 1 | 2 | 4) {
            return Err(ZkTlsError::Serialization("unsupported pqtlsn/statement kind"));
        }
        let engine = b[286];
        if !matches!(engine, PQTLSN_ENGINE_AUTHENTICATED | PQTLSN_ENGINE_ASYMMETRIC) {
            return Err(ZkTlsError::Serialization("unknown pqtlsn engine byte"));
        }
        let binding = b[287];
        let split = b[288];
        if !matches!(split, 0 | 1 | 2 | 5 | 6) {
            return Err(ZkTlsError::Serialization("unknown pqtlsn request split byte"));
        }
        let seats = b[289];
        let threshold = b[290];
        let (n, t) = (u32::from(seats), u32::from(threshold));
        if t == 0 || t > n || 2 * t <= n || seats > 4 || binding > seats {
            return Err(ZkTlsError::Serialization("invalid pqtlsn statement quorum shape"));
        }
        let arr = |at: usize| -> [u8; 32] { b[at..at + 32].try_into().unwrap() };
        let tail = arr(323);
        let release = match kind {
            1 => PqTlsnWireRelease::Relayed { resp_commit: tail },
            2 => {
                if seats != 1 {
                    return Err(ZkTlsError::Serialization("pqtlsn kind-2 deferred statement requires seats == 1"));
                }
                PqTlsnWireRelease::Deferred { pad_commit: tail }
            }
            4 => {
                if seats != 1 {
                    return Err(ZkTlsError::Serialization("pqtlsn kind-4 sealed statement requires seats == 1"));
                }
                PqTlsnWireRelease::Sealed { masked_commit: tail }
            }
            _ => unreachable!(),
        };
        Ok(Self {
            sid: arr(18),
            context: arr(50),
            time_unix: u64::from_le_bytes(b[82..90].try_into().unwrap()),
            group: u16::from_le_bytes(b[90..92].try_into().unwrap()),
            suite: u16::from_le_bytes(b[92..94].try_into().unwrap()),
            server_id: arr(94),
            template: arr(126),
            req_commit: arr(158),
            sats_commit: arr(190),
            seat_keys: arr(222),
            share_root: arr(254),
            engine,
            binding,
            split,
            seats,
            threshold,
            transcript_id: arr(291),
            release,
        })
    }

    /// `Keccak-256` digest of the 355-byte encoded statement (`pqtlsn_wire::statement::Statement::digest`).
    #[must_use]
    pub fn digest(&self) -> [u8; 32] {
        keccak256v(&[&self.to_bytes()])
    }

    /// Verify a seat's FIPS 204 `ML-DSA-87` signature over the 355-byte statement under
    /// [`PQTLSN_STATEMENT_MLDSA_CONTEXT`].
    #[must_use]
    pub fn verify_mldsa87(&self, public_key: &[u8], signature: &[u8]) -> bool {
        if public_key.len() != MLDSA87_PK_LEN || signature.len() != MLDSA87_SIG_LEN {
            return false;
        }
        let encoded = self.to_bytes();
        ml_dsa_verify(
            MlDsaLevel::MlDsa87,
            public_key,
            &encoded,
            PQTLSN_STATEMENT_MLDSA_CONTEXT,
            signature,
        )
    }
}

/// Exact `sol-pqtlsn/endorse/v3` seat endorsement payload (`pqtlsn_sol_wire::release::Endorsement`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PqTlsnSolEndorsement {
    pub program_id: [u8; 32],
    pub request: [u8; 32],
    pub instance: u64,
    pub attempt: u32,
    pub seat: [u8; 32],
    pub statement_digest: [u8; 32],
    pub resp_commit: [u8; 32],
    pub lock: [u8; 32],
    pub commit_by: u64,
}

impl PqTlsnSolEndorsement {
    /// Encode to the exact 212-byte `pqtlsn_sol_wire::release::Endorsement::to_bytes` layout.
    #[must_use]
    pub fn to_bytes(&self) -> [u8; PQTLSN_SOL_ENDORSEMENT_BYTES] {
        let mut b = [0u8; PQTLSN_SOL_ENDORSEMENT_BYTES];
        for (i, f) in [
            &self.program_id,
            &self.request,
            &self.seat,
            &self.statement_digest,
            &self.resp_commit,
            &self.lock,
        ]
        .into_iter()
        .enumerate()
        {
            b[32 * i..32 * (i + 1)].copy_from_slice(f);
        }
        b[192..200].copy_from_slice(&self.instance.to_le_bytes());
        b[200..204].copy_from_slice(&self.attempt.to_le_bytes());
        b[204..212].copy_from_slice(&self.commit_by.to_le_bytes());
        b
    }

    /// Decode from the exact 212-byte layout.
    #[must_use]
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != PQTLSN_SOL_ENDORSEMENT_BYTES {
            return None;
        }
        let a = |i: usize| -> [u8; 32] { b[32 * i..32 * (i + 1)].try_into().unwrap() };
        Some(Self {
            program_id: a(0),
            request: a(1),
            seat: a(2),
            statement_digest: a(3),
            resp_commit: a(4),
            lock: a(5),
            instance: u64::from_le_bytes(b[192..200].try_into().unwrap()),
            attempt: u32::from_le_bytes(b[200..204].try_into().unwrap()),
            commit_by: u64::from_le_bytes(b[204..212].try_into().unwrap()),
        })
    }

    /// Exact 32-byte digest signed by `Jorts Everyday80`:
    /// `Keccak-256("sol-pqtlsn/endorse/v3" || program_id || request || instance || attempt || seat || statement_digest || resp_commit || lock || commit_by)`.
    #[must_use]
    pub fn digest(&self) -> [u8; 32] {
        keccak256v(&[
            PQTLSN_SOL_ENDORSE_DOMAIN,
            &self.program_id,
            &self.request,
            &self.instance.to_le_bytes(),
            &self.attempt.to_le_bytes(),
            &self.seat,
            &self.statement_digest,
            &self.resp_commit,
            &self.lock,
            &self.commit_by.to_le_bytes(),
        ])
    }

    /// Verify a `Jorts Everyday80` signature on [`Self::digest`], returning the spent leaf index.
    #[must_use]
    pub fn verify_jorts(&self, pk: &[u8; JORTS_EV80_PK_LEN], height: usize, sig: &[u8]) -> Option<u32> {
        jorts_ev80_verify(pk, height, &self.digest(), sig)
    }
}

// ---------------------------------------------------------------------------------------------
// General `(t, N)` Post-Quantum Notary Committee & Deferred-Release Transcript
// ---------------------------------------------------------------------------------------------

/// Post-quantum signature scheme pinned for a notary seat in a [`PqTlsnCommittee`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PqSeatScheme {
    /// NIST FIPS 204 `ML-DSA-87` (Cat-5 / CNSA 2.0, `pqtlsn` native receipt scheme).
    MlDsa87,
    /// NIST FIPS 204 `ML-DSA-44` (`panzk-zktls` / `dreggference` native scheme).
    MlDsa44,
    /// `JortsKeccak256` Everyday80 `WOTS+C` under a Merkle tree of height `height` (`1..=16`).
    JortsEv80 { height: u8 },
}

impl PqSeatScheme {
    /// Validate that the scheme's parameters are well-formed.
    pub fn validate(self) -> Result<(), ZkTlsError> {
        match self {
            Self::MlDsa87 | Self::MlDsa44 => Ok(()),
            Self::JortsEv80 { height } => {
                if jorts_valid_height(usize::from(height)) {
                    Ok(())
                } else {
                    provenance(format!(
                        "Jorts Everyday80 tree height {height} must be in 1..={JORTS_EV80_MAX_HEIGHT}"
                    ))
                }
            }
        }
    }

    /// Exact verification key byte length for this scheme.
    #[must_use]
    pub const fn public_key_len(self) -> usize {
        match self {
            Self::MlDsa87 => MLDSA87_PK_LEN,
            Self::MlDsa44 => MLDSA44_PK_LEN,
            Self::JortsEv80 { .. } => JORTS_EV80_PK_LEN,
        }
    }

    /// Exact signature byte length for this scheme.
    #[must_use]
    pub const fn signature_len(self) -> usize {
        match self {
            Self::MlDsa87 => MLDSA87_SIG_LEN,
            Self::MlDsa44 => MLDSA44_SIG_LEN,
            Self::JortsEv80 { height } => jorts_ev80_sig_len(height as usize),
        }
    }

    /// Canonical 2-byte scheme descriptor `[tag, param]`.
    #[must_use]
    pub const fn tag_bytes(self) -> [u8; 2] {
        match self {
            Self::MlDsa87 => [1, 0],
            Self::MlDsa44 => [2, 0],
            Self::JortsEv80 { height } => [3, height],
        }
    }

    /// Decode from [`Self::tag_bytes`].
    #[must_use]
    pub const fn from_tag_bytes(bytes: [u8; 2]) -> Option<Self> {
        match bytes[0] {
            1 if bytes[1] == 0 => Some(Self::MlDsa87),
            2 if bytes[1] == 0 => Some(Self::MlDsa44),
            3 if jorts_valid_height(bytes[1] as usize) => Some(Self::JortsEv80 { height: bytes[1] }),
            _ => None,
        }
    }
}

/// Domain-separated 50-byte `TurboSHAKE256` hash of a seat's `(scheme, public_key)`.
#[must_use]
pub fn pq_seat_key_hash(scheme: PqSeatScheme, public_key: &[u8]) -> Digest50 {
    digest50(PQTLSN_BRIDGE_KEY_DOMAIN, &[&scheme.tag_bytes(), public_key])
}

/// One pinned seat in a [`PqTlsnCommittee`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PqSeatPin {
    pub scheme: PqSeatScheme,
    pub key_hash: Digest50,
}

impl PqSeatPin {
    /// Pin a seat directly from its `(scheme, public_key)`, checking key length & scheme bounds.
    pub fn from_public_key(scheme: PqSeatScheme, public_key: &[u8]) -> Result<Self, ZkTlsError> {
        scheme.validate()?;
        if public_key.len() != scheme.public_key_len() {
            return provenance(format!(
                "seat public key length {} does not match {:?} ({})",
                public_key.len(),
                scheme,
                scheme.public_key_len()
            ));
        }
        Ok(Self { scheme, key_hash: pq_seat_key_hash(scheme, public_key) })
    }
}

/// A general `(t, N)` post-quantum notary committee (`1 <= t <= N <= 255`) of distinct pinned
/// seat keys (`ML-DSA-87`, `ML-DSA-44`, and/or `Jorts Everyday80`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqTlsnCommittee {
    threshold: usize,
    seats: Vec<PqSeatPin>,
}

impl PqTlsnCommittee {
    /// Construct a `(threshold, seats.len())` committee, enforcing `1 <= t <= N <= 255` and
    /// strictly distinct seat keys.
    pub fn new(threshold: usize, seats: Vec<PqSeatPin>) -> Result<Self, ZkTlsError> {
        let n = seats.len();
        if threshold == 0 || threshold > n || n > MAX_PQTLSN_COMMITTEE_SIZE {
            return provenance(format!(
                "a ({threshold}, {n}) PQ notary committee must satisfy 1 <= t <= n <= {MAX_PQTLSN_COMMITTEE_SIZE}"
            ));
        }
        for (i, pin) in seats.iter().enumerate() {
            pin.scheme.validate()?;
            if seats[..i].iter().any(|prev| prev.key_hash == pin.key_hash) {
                return provenance("a PQ notary committee names one seat key more than once");
            }
        }
        Ok(Self { threshold, seats })
    }

    #[must_use]
    pub fn threshold(&self) -> usize {
        self.threshold
    }

    #[must_use]
    pub fn size(&self) -> usize {
        self.seats.len()
    }

    #[must_use]
    pub fn seats(&self) -> &[PqSeatPin] {
        &self.seats
    }

    /// Domain-separated 50-byte commitment to `(t, N)` and every seat's `(scheme, key_hash)` in order.
    #[must_use]
    pub fn digest(&self) -> Digest50 {
        let t = (self.threshold as u16).to_le_bytes();
        let n = (self.size() as u16).to_le_bytes();
        let mut flat = Vec::with_capacity(self.seats.len() * 52);
        for s in &self.seats {
            flat.extend_from_slice(&s.scheme.tag_bytes());
            flat.extend_from_slice(&s.key_hash);
        }
        digest50(PQTLSN_BRIDGE_COMMITTEE_DOMAIN, &[&t, &n, &flat])
    }

    fn check_seat(&self, seat: usize, scheme: PqSeatScheme, public_key: &[u8]) -> Result<(), ZkTlsError> {
        let Some(pin) = self.seats.get(seat) else {
            return provenance(format!("seat index {seat} is outside the committee of {}", self.size()));
        };
        if pin.scheme != scheme {
            return provenance(format!(
                "seat {seat} endorsed with {:?}, expected {:?}",
                scheme, pin.scheme
            ));
        }
        scheme.validate()?;
        if public_key.len() != scheme.public_key_len() {
            return provenance(format!("seat {seat} public key has wrong length for {:?}", scheme));
        }
        if pq_seat_key_hash(scheme, public_key) != pin.key_hash {
            return provenance(format!("seat {seat} public key does not match committee pin"));
        }
        Ok(())
    }
}

/// Deferred-release / statement-kind commitments carried from `pqtlsn`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PqTlsnReleaseBinding {
    /// Deferred release (`pqtlsn` kind 2 + `sol-pqtlsn` release lock):
    /// `SATS_0` is committed inside MPC (`sats_commit`), masked by `pad` (`pad_commit`), and
    /// released only when the seat discloses `token` opening `release_lock`.
    Deferred {
        sats_commit: [u8; 32],
        pad_commit: [u8; 32],
        release_lock: [u8; 32],
    },
    /// Relayed quorum release (`pqtlsn` kind 1): `SATS_0` committed inside MPC + response record
    /// Merkle root committed by the quorum.
    Relayed {
        sats_commit: [u8; 32],
        resp_merkle_commit: [u8; 32],
    },
    /// Sealed release (`pqtlsn` kind 4): `SATS_0` committed + masked secret `SATS_0 ^ pad`
    /// committed + release lock.
    Sealed {
        sats_commit: [u8; 32],
        masked_commit: [u8; 32],
        release_lock: [u8; 32],
    },
}

impl PqTlsnReleaseBinding {
    /// `Keccak-256("pqtlsn/sats" || SATS_0)` committed by the MPC application stage.
    #[must_use]
    pub const fn sats_commit(&self) -> [u8; 32] {
        match *self {
            Self::Deferred { sats_commit, .. }
            | Self::Relayed { sats_commit, .. }
            | Self::Sealed { sats_commit, .. } => sats_commit,
        }
    }

    fn append_to(&self, out: &mut Vec<u8>) {
        match self {
            Self::Deferred { sats_commit, pad_commit, release_lock } => {
                out.push(2);
                out.extend_from_slice(sats_commit);
                out.extend_from_slice(pad_commit);
                out.extend_from_slice(release_lock);
            }
            Self::Relayed { sats_commit, resp_merkle_commit } => {
                out.push(1);
                out.extend_from_slice(sats_commit);
                out.extend_from_slice(resp_merkle_commit);
            }
            Self::Sealed { sats_commit, masked_commit, release_lock } => {
                out.push(4);
                out.extend_from_slice(sats_commit);
                out.extend_from_slice(masked_commit);
                out.extend_from_slice(release_lock);
            }
        }
    }
}

/// Released secret material opening a `pqtlsn` deferred/sealed release commitment to `SATS_0`.
#[derive(Clone, PartialEq, Eq)]
pub struct PqTlsnReleaseToken {
    /// `SATS_0 ^ pad` released by the notary seat(s).
    pub masked_sats: [u8; 32],
    /// Prover's 32-byte one-time pad on `SATS_0`.
    pub pad: [u8; 32],
    /// Prover's 32-byte salt opening `pad_commit` (ignored for `Sealed`).
    pub pad_salt: [u8; 32],
    /// 32-byte release token opening `release_lock`.
    pub token: [u8; 32],
}

impl core::fmt::Debug for PqTlsnReleaseToken {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("PqTlsnReleaseToken").finish_non_exhaustive()
    }
}

impl PqTlsnReleaseToken {
    /// Verify the release token against `binding` and recover `SATS_0 = masked_sats ^ pad`.
    pub fn open(&self, binding: &PqTlsnReleaseBinding) -> Result<[u8; 32], ZkTlsError> {
        let mut sats = self.masked_sats;
        for (s, p) in sats.iter_mut().zip(self.pad.iter()) {
            *s ^= *p;
        }
        match binding {
            PqTlsnReleaseBinding::Deferred { sats_commit, pad_commit, release_lock } => {
                if !ct_eq(&pqtlsn_release_lock(&self.token), release_lock) {
                    return provenance("release token does not open pqtlsn release_lock");
                }
                if !ct_eq(&pqtlsn_pad_commitment(&self.pad, &self.pad_salt), pad_commit) {
                    return provenance("prover pad and salt do not open pqtlsn pad_commit");
                }
                if !ct_eq(&pqtlsn_sats_commitment(&sats), sats_commit) {
                    return provenance("unmasked SATS_0 does not open pqtlsn sats_commit");
                }
                Ok(sats)
            }
            PqTlsnReleaseBinding::Sealed { sats_commit, masked_commit, release_lock } => {
                if !ct_eq(&pqtlsn_release_lock(&self.token), release_lock) {
                    return provenance("release token does not open pqtlsn release_lock");
                }
                if !ct_eq(&pqtlsn_masked_commitment(&self.masked_sats), masked_commit) {
                    return provenance("masked_sats does not open pqtlsn masked_commit");
                }
                if !ct_eq(&pqtlsn_sats_commitment(&sats), sats_commit) {
                    return provenance("unmasked SATS_0 does not open pqtlsn sats_commit");
                }
                Ok(sats)
            }
            PqTlsnReleaseBinding::Relayed { sats_commit, .. } => {
                if !ct_eq(&pqtlsn_sats_commitment(&sats), sats_commit) {
                    return provenance("released SATS_0 does not open pqtlsn sats_commit");
                }
                Ok(sats)
            }
        }
    }
}

fn share_commitments_digest(commitments: &[Digest50]) -> Digest50 {
    let parts: Vec<&[u8]> = commitments.iter().map(|c| c.as_slice()).collect();
    digest50(PQTLSN_BRIDGE_COMMITMENTS_DOMAIN, &parts)
}

/// Complete `(t, N)` post-quantum `pqtlsn` deferred-release session transcript endorsed by notary
/// seats and bound into `panzk-zktls`'s word-spine key-schedule proofs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqTlsnDeferredTranscript {
    pub threshold: usize,
    pub committee_size: usize,
    pub committee_digest: Digest50,
    /// Per-seat commitments to each seat's share of the deferred release secret (length `N`).
    pub share_commitments: Vec<Digest50>,
    /// `pqtlsn` 32-byte session identifier (`sid`).
    pub session_id: [u8; 32],
    /// `pqtlsn` 32-byte application context fixed before key generation.
    pub context: [u8; 32],
    /// `pqtlsn` MPC evaluation engine (`PQTLSN_ENGINE_AUTHENTICATED` or `PQTLSN_ENGINE_ASYMMETRIC`).
    pub engine: u8,
    /// Canonical lowercase SNI server name verified against the server's certificate chain.
    pub sni_hostname: Vec<u8>,
    /// Unix timestamp checked against each endorsing seat's clock.
    pub timestamp_unix_s: u64,
    /// Negotiated TLS 1.3 `NamedGroup` (`0x0202` `MLKEM1024`, `0x11EC` `X25519MLKEM768`, `0x0201` `MLKEM768`).
    pub named_group: u16,
    /// Negotiated TLS 1.3 `CipherSuite` (`0x1303` `TLS_CHACHA20_POLY1305_SHA256`).
    pub cipher_suite: u16,
    /// `SHA-256(ClientHello || ServerHello)`.
    pub hello_hash: [u8; 32],
    /// `SHA-256(ClientHello .. server Finished)`.
    pub handshake_hash: [u8; 32],
    /// Opened `server_handshake_traffic_secret` (`SHTS`).
    pub opened_shts: [u8; 32],
    /// Client request record sequence number (must be `0` under single-exchange deferred release).
    pub request_seq: u64,
    /// `session_record_digest` of the committed client request record.
    pub req_record_digest: Digest50,
    /// Server response record sequence number (must be `0` under single-exchange deferred release).
    pub response_seq: u64,
    /// `session_record_digest` of the committed server response record.
    pub resp_record_digest: Digest50,
    /// `pqtlsn` MPC release commitments (`sats_commit`, plus `pad_commit`/`release_lock` etc.).
    pub release_binding: PqTlsnReleaseBinding,
}

impl PqTlsnDeferredTranscript {
    /// Canonical bytes signed by `ML-DSA-87` / `ML-DSA-44` seats under [`PQTLSN_BRIDGE_DOMAIN`].
    #[must_use]
    pub fn signing_message(&self) -> Vec<u8> {
        let mut m = Vec::with_capacity(
            PQTLSN_BRIDGE_DOMAIN.len() + 4 + 100 + 65 + 2 + self.sni_hostname.len() + 12 + 96 + 116 + 97,
        );
        m.extend_from_slice(PQTLSN_BRIDGE_DOMAIN);
        m.extend_from_slice(&(self.threshold as u16).to_le_bytes());
        m.extend_from_slice(&(self.committee_size as u16).to_le_bytes());
        m.extend_from_slice(&self.committee_digest);
        m.extend_from_slice(&share_commitments_digest(&self.share_commitments));
        m.extend_from_slice(&self.session_id);
        m.extend_from_slice(&self.context);
        m.push(self.engine);
        m.extend_from_slice(&(self.sni_hostname.len() as u16).to_le_bytes());
        m.extend_from_slice(&self.sni_hostname);
        m.extend_from_slice(&self.timestamp_unix_s.to_le_bytes());
        m.extend_from_slice(&self.named_group.to_le_bytes());
        m.extend_from_slice(&self.cipher_suite.to_le_bytes());
        m.extend_from_slice(&self.hello_hash);
        m.extend_from_slice(&self.handshake_hash);
        m.extend_from_slice(&self.opened_shts);
        m.extend_from_slice(&self.request_seq.to_le_bytes());
        m.extend_from_slice(&self.req_record_digest);
        m.extend_from_slice(&self.response_seq.to_le_bytes());
        m.extend_from_slice(&self.resp_record_digest);
        self.release_binding.append_to(&mut m);
        m
    }

    /// 32-byte `Keccak-256` digest signed by `Jorts Everyday80` seats.
    #[must_use]
    pub fn endorsement_digest(&self) -> [u8; 32] {
        keccak256v(&[PQTLSN_BRIDGE_ENDORSE_DOMAIN, &self.signing_message()])
    }

    /// 50-byte `TurboSHAKE256` transcript digest bound into the word-spine ZK proofs and Bushel discharges.
    #[must_use]
    pub fn digest(&self) -> Digest50 {
        digest50(PQTLSN_BRIDGE_TRANSCRIPT_DOMAIN, &[&self.signing_message()])
    }

    /// `pqtlsn` `transcript_id = Keccak-256("pqtlsn/transcript" || hello_hash || handshake_hash || SHTS)`.
    #[must_use]
    pub fn transcript_id(&self) -> [u8; 32] {
        pqtlsn_transcript_id(&self.hello_hash, &self.handshake_hash, &self.opened_shts)
    }

    /// Whether this transcript attests a peek-resistant authenticated MPC engine.
    #[must_use]
    pub const fn is_peek_resistant(&self) -> bool {
        self.engine == PQTLSN_ENGINE_AUTHENTICATED
    }

    /// RFC 8446 key-schedule binding fixing the record key & nonce for `direction`.
    #[must_use]
    pub fn binding(&self, direction: Tls13Direction) -> Tls13KeyBinding {
        Tls13KeyBinding {
            direction,
            hello_hash: self.hello_hash,
            handshake_hash: self.handshake_hash,
            server_handshake_traffic_secret: self.opened_shts,
            record_seq: match direction {
                Tls13Direction::Client => self.request_seq,
                Tls13Direction::Server => self.response_seq,
            },
        }
    }

    /// Single-exchange deferred-release check: only `(request_seq == 0, response_seq == 0)` is valid.
    pub fn check_single_exchange(&self) -> Result<(), ZkTlsError> {
        if self.request_seq != 0 || self.response_seq != 0 {
            return provenance(format!(
                "deferred pqtlsn session is single-exchange: ({}, {}) must be (0, 0)",
                self.request_seq, self.response_seq
            ));
        }
        Ok(())
    }

    /// Check all structural, PQ group-policy, committee, and wire-record bindings of this transcript.
    pub fn check(
        &self,
        committee: &PqTlsnCommittee,
        group_policy: &PqGroupPolicy,
        wire: &ExchangeWire,
    ) -> Result<PqNamedGroup, ZkTlsError> {
        let group = group_policy.admits(self.named_group)?;
        if self.cipher_suite != TLS13_CHACHA20_POLY1305_SHA256 {
            return handshake(format!(
                "word-spine zkTLS requires TLS_CHACHA20_POLY1305_SHA256 (0x1303), got 0x{:04X}",
                self.cipher_suite
            ));
        }
        if !matches!(self.engine, PQTLSN_ENGINE_AUTHENTICATED | PQTLSN_ENGINE_ASYMMETRIC) {
            return provenance(format!("unknown pqtlsn engine byte {}", self.engine));
        }
        self.check_single_exchange()?;
        if self.threshold != committee.threshold()
            || self.committee_size != committee.size()
            || self.committee_digest != committee.digest()
            || self.share_commitments.len() != committee.size()
        {
            return provenance("the pqtlsn transcript does not match the pinned PQ committee");
        }
        if !sni_is_canonical(&self.sni_hostname) {
            return provenance("the server name is not a canonical lowercase hostname");
        }
        let (req_digest, resp_digest) = wire.record_digests()?;
        if self.request_seq != wire.request_seq
            || self.response_seq != wire.response_seq
            || self.req_record_digest != req_digest
            || self.resp_record_digest != resp_digest
        {
            return provenance("the pqtlsn transcript does not match these wire records");
        }
        if let PqTlsnReleaseBinding::Relayed { resp_merkle_commit, .. } = self.release_binding {
            let resp_wire = pqtlsn_wire_record_bytes(&wire.response)?;
            let computed = pqtlsn_merkle_records_commitment(
                PQTLSN_RESPONSE_RECORDS_DOMAIN,
                &self.session_id,
                &[resp_wire.as_slice()],
            )?;
            if computed != resp_merkle_commit {
                return provenance("relayed response Merkle commitment does not match wire response record");
            }
        }
        Ok(group)
    }

    /// Compare the fields shared by the deferred transcript and native statement.
    /// The native seat keys, 32-byte share commitments, template, binding and split
    /// require independent application pins. The bridge's 50-byte share digests
    /// cannot reconstruct the native share root. Verify the attestation separately.
    pub fn check_against_wire_statement(
        &self,
        wire_stmt: &PqTlsnWireStatement,
        server_spki_sha256: &[u8; 32],
        wire: &ExchangeWire,
    ) -> Result<(), ZkTlsError> {
        let Some(expected_server_id) = pqtlsn_server_id(&self.sni_hostname, server_spki_sha256) else {
            return provenance("server name exceeds DNS length limit");
        };
        if usize::from(wire_stmt.seats) != self.committee_size
            || usize::from(wire_stmt.threshold) != self.threshold
            || self.share_commitments.len() != self.committee_size
            || wire_stmt.sid != self.session_id
            || wire_stmt.context != self.context
            || wire_stmt.time_unix != self.timestamp_unix_s
            || wire_stmt.group != self.named_group
            || wire_stmt.suite != self.cipher_suite
            || wire_stmt.server_id != expected_server_id
            || wire_stmt.engine != self.engine
            || wire_stmt.transcript_id != self.transcript_id()
            || wire_stmt.sats_commit != self.release_binding.sats_commit()
        {
            return provenance("pqtlsn/statement v1 fields diverge from PqTlsnDeferredTranscript");
        }
        let req_wire = pqtlsn_wire_record_bytes(&wire.request)?;
        let req_merkle = pqtlsn_merkle_records_commitment(
            PQTLSN_REQUEST_RECORDS_DOMAIN,
            &self.session_id,
            &[req_wire.as_slice()],
        )?;
        if wire_stmt.req_commit != req_merkle {
            return provenance("pqtlsn/statement v1 req_commit does not match wire request record");
        }
        match (wire_stmt.release, self.release_binding) {
            (
                PqTlsnWireRelease::Relayed { resp_commit },
                PqTlsnReleaseBinding::Relayed { resp_merkle_commit, .. },
            ) if resp_commit == resp_merkle_commit => Ok(()),
            (
                PqTlsnWireRelease::Deferred { pad_commit: a },
                PqTlsnReleaseBinding::Deferred { pad_commit: b, .. },
            ) if a == b => Ok(()),
            (
                PqTlsnWireRelease::Sealed { masked_commit: a },
                PqTlsnReleaseBinding::Sealed { masked_commit: b, .. },
            ) if a == b => Ok(()),
            _ => provenance("pqtlsn/statement v1 release mode/commitment does not match transcript"),
        }
    }
}

/// One seat's post-quantum endorsement (`ML-DSA-87`, `ML-DSA-44`, or `Jorts Everyday80`) of a
/// [`PqTlsnDeferredTranscript`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqTlsnSeatEndorsement {
    pub seat: usize,
    pub scheme: PqSeatScheme,
    pub public_key: Vec<u8>,
    pub signature: Vec<u8>,
}

/// A [`PqTlsnDeferredTranscript`] together with `>= t` distinct post-quantum seat endorsements in
/// strictly increasing seat order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqTlsnQuorumAttestation {
    pub transcript: PqTlsnDeferredTranscript,
    pub endorsements: Vec<PqTlsnSeatEndorsement>,
}

impl PqTlsnQuorumAttestation {
    /// Gather seat endorsements into an attestation sorted by seat index (not yet verified).
    #[must_use]
    pub fn assemble(
        transcript: PqTlsnDeferredTranscript,
        mut endorsements: Vec<PqTlsnSeatEndorsement>,
    ) -> Self {
        endorsements.sort_by_key(|e| e.seat);
        Self { transcript, endorsements }
    }

    /// Verify the transcript against `committee`, `group_policy`, and `wire`, and verify at least
    /// `t` distinct strictly-increasing seat endorsements under each seat's pinned PQ scheme.
    pub fn verify(
        &self,
        committee: &PqTlsnCommittee,
        group_policy: &PqGroupPolicy,
        wire: &ExchangeWire,
    ) -> Result<Digest50, ZkTlsError> {
        let _group = self.transcript.check(committee, group_policy, wire)?;
        if self.endorsements.len() < committee.threshold() {
            return provenance(format!(
                "{} seat endorsements are fewer than threshold {}",
                self.endorsements.len(),
                committee.threshold()
            ));
        }
        let message = self.transcript.signing_message();
        let mut jorts_digest = None;
        let mut previous = None;
        for e in &self.endorsements {
            if previous.is_some_and(|p| e.seat <= p) {
                return provenance("seat endorsements are not from distinct seats in increasing order");
            }
            previous = Some(e.seat);
            committee.check_seat(e.seat, e.scheme, &e.public_key)?;
            if e.signature.len() != e.scheme.signature_len() {
                return provenance(format!(
                    "seat {} signature length {} does not match {:?}",
                    e.seat,
                    e.signature.len(),
                    e.scheme
                ));
            }
            let ok = match e.scheme {
                PqSeatScheme::MlDsa87 => ml_dsa_verify(
                    MlDsaLevel::MlDsa87,
                    &e.public_key,
                    &message,
                    PQTLSN_BRIDGE_DOMAIN,
                    &e.signature,
                ),
                PqSeatScheme::MlDsa44 => {
                    mldsa44_verify(&e.public_key, &message, PQTLSN_BRIDGE_DOMAIN, &e.signature)
                }
                PqSeatScheme::JortsEv80 { height } => {
                    let digest = *jorts_digest.get_or_insert_with(|| self.transcript.endorsement_digest());
                    let pk: &[u8; JORTS_EV80_PK_LEN] = e.public_key.as_slice().try_into().unwrap();
                    jorts_ev80_verify(pk, usize::from(height), &digest, &e.signature).is_some()
                }
            };
            if !ok {
                return provenance(format!(
                    "seat {} {:?} endorsement failed verification",
                    e.seat, e.scheme
                ));
            }
        }
        Ok(self.transcript.digest())
    }
}

/// Stateful notary seat issuing one [`PqTlsnSeatEndorsement`] per single-exchange session after
/// natively opening the server handshake flight under `opened_shts`, checking the PQ `NamedGroup`,
/// and verifying the server's X.509 chain & `CertificateVerify` under [`CertPinPolicy`].
pub struct PqTlsnNotarySeat {
    seat: usize,
    scheme: PqSeatScheme,
    public_key: Vec<u8>,
    endorsed: Option<PqTlsnDeferredTranscript>,
    released: bool,
}

impl PqTlsnNotarySeat {
    pub fn new(seat: usize, scheme: PqSeatScheme, public_key: Vec<u8>) -> Result<Self, ZkTlsError> {
        let _ = PqSeatPin::from_public_key(scheme, &public_key)?;
        Ok(Self { seat, scheme, public_key, endorsed: None, released: false })
    }

    #[must_use]
    pub fn seat(&self) -> usize {
        self.seat
    }

    #[must_use]
    pub fn endorsed_transcript(&self) -> Option<&PqTlsnDeferredTranscript> {
        self.endorsed.as_ref()
    }

    /// Mark that this seat (or another seat of the session) has released deferred secret material,
    /// after which this seat refuses to endorse any further transcripts for the session.
    pub fn mark_released(&mut self) {
        self.released = true;
    }

    /// Open the server's encrypted handshake flight under `opened_shts`, verify the negotiated
    /// TLS 1.3 `NamedGroup` satisfies `group_policy` (refusing classical `0x0017` downgrades!),
    /// verify the server's X.509 certificate chain & `CertificateVerify` under `certificates`,
    /// check single-exchange `(0, 0)` records and clock skew, and endorse the resulting
    /// [`PqTlsnDeferredTranscript`].
    ///
    /// For `ML-DSA-87` and `ML-DSA-44`, `sign` receives `(signing_message, PQTLSN_BRIDGE_DOMAIN)`.
    /// For `JortsEv80`, `sign` receives `(endorsement_digest_32_bytes, PQTLSN_BRIDGE_DOMAIN)`.
    #[allow(clippy::too_many_arguments)]
    pub fn endorse_exchange(
        &mut self,
        committee: &PqTlsnCommittee,
        group_policy: &PqGroupPolicy,
        share_commitments: &[Digest50],
        session_id: [u8; 32],
        context: [u8; 32],
        engine: u8,
        release_binding: PqTlsnReleaseBinding,
        observation: &NotaryObservation,
        opened_shts: &[u8; 32],
        timestamp_unix_s: u64,
        now_unix_s: u64,
        max_skew_s: u64,
        certificates: &CertPinPolicy,
        sign: impl FnOnce(&[u8], &[u8]) -> Option<Vec<u8>>,
    ) -> Result<PqTlsnSeatEndorsement, ZkTlsError> {
        if self.released {
            return provenance("deferred secret already released for this session; refusing to endorse");
        }
        committee.check_seat(self.seat, self.scheme, &self.public_key)?;
        if share_commitments.len() != committee.size() {
            return provenance("share commitment count does not match committee size");
        }
        if timestamp_unix_s.abs_diff(now_unix_s) > max_skew_s {
            return provenance("proposed timestamp is outside this seat's clock-skew window");
        }
        let group = check_pqtlsn_server_hello_group(&observation.server_hello, group_policy)?;
        let opening = open_server_handshake_flight(
            &observation.client_hello,
            &observation.server_hello,
            &observation.flight,
            opened_shts,
        )?;
        if !sni_is_canonical(&opening.certificate.sni_hostname) {
            return provenance("the server name is not a canonical lowercase hostname");
        }
        let Ok(seat_clock) = i64::try_from(now_unix_s) else {
            return provenance("seat clock timestamp out of range");
        };
        certificates.verify(&opening.certificate, seat_clock).map_err(|e| {
            ZkTlsError::Provenance(format!(
                "certificate policy refused the server's chain or CertificateVerify: {e:?}"
            ))
        })?;
        let (req_record_digest, resp_record_digest) = observation.wire.record_digests()?;
        let transcript = PqTlsnDeferredTranscript {
            threshold: committee.threshold(),
            committee_size: committee.size(),
            committee_digest: committee.digest(),
            share_commitments: share_commitments.to_vec(),
            session_id,
            context,
            engine,
            sni_hostname: opening.certificate.sni_hostname,
            timestamp_unix_s,
            named_group: group.id(),
            cipher_suite: TLS13_CHACHA20_POLY1305_SHA256,
            hello_hash: opening.hello_hash,
            handshake_hash: opening.handshake_hash,
            opened_shts: *opened_shts,
            request_seq: observation.wire.request_seq,
            req_record_digest,
            response_seq: observation.wire.response_seq,
            resp_record_digest,
            release_binding,
        };
        transcript.check(committee, group_policy, &observation.wire)?;
        if let Some(prev) = &self.endorsed {
            if prev != &transcript {
                return provenance("seat already endorsed a different transcript for this session");
            }
        }
        let payload = match self.scheme {
            PqSeatScheme::MlDsa87 | PqSeatScheme::MlDsa44 => transcript.signing_message(),
            PqSeatScheme::JortsEv80 { .. } => transcript.endorsement_digest().to_vec(),
        };
        let Some(signature) = sign(&payload, PQTLSN_BRIDGE_DOMAIN) else {
            return provenance("seat signer refused the transcript");
        };
        let endorsement = PqTlsnSeatEndorsement {
            seat: self.seat,
            scheme: self.scheme,
            public_key: self.public_key.clone(),
            signature,
        };
        // Self-check before releasing the endorsement.
        let ok = match self.scheme {
            PqSeatScheme::MlDsa87 => {
                endorsement.signature.len() == MLDSA87_SIG_LEN
                    && ml_dsa_verify(
                        MlDsaLevel::MlDsa87,
                        &endorsement.public_key,
                        &payload,
                        PQTLSN_BRIDGE_DOMAIN,
                        &endorsement.signature,
                    )
            }
            PqSeatScheme::MlDsa44 => {
                endorsement.signature.len() == MLDSA44_SIG_LEN
                    && mldsa44_verify(
                        &endorsement.public_key,
                        &payload,
                        PQTLSN_BRIDGE_DOMAIN,
                        &endorsement.signature,
                    )
            }
            PqSeatScheme::JortsEv80 { height } => {
                let pk: &[u8; JORTS_EV80_PK_LEN] = endorsement.public_key.as_slice().try_into().unwrap();
                let digest: &[u8; 32] = payload.as_slice().try_into().unwrap();
                jorts_ev80_verify(pk, usize::from(height), digest, &endorsement.signature).is_some()
            }
        };
        if !ok {
            return provenance("seat's own produced endorsement failed verification");
        }
        self.endorsed = Some(transcript);
        Ok(endorsement)
    }
}

// ---------------------------------------------------------------------------------------------
// Word-Spine ZK Exchange Prover & Verifier over `PqTlsnQuorumAttestation`
// ---------------------------------------------------------------------------------------------

/// Relying-party verification policy for a `pqtlsn` post-quantum word-spine exchange receipt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqTlsnSessionPolicy {
    /// Pinned `(t, N)` PQ notary committee (`ML-DSA-87`, `ML-DSA-44`, or `Jorts Everyday80`).
    pub committee: PqTlsnCommittee,
    /// Post-quantum TLS 1.3 `NamedGroup` policy (defaulting to refusing classical downgrades).
    pub group_policy: PqGroupPolicy,
    /// Pinned canonical lowercase SNI hostname.
    pub sni_hostname: Vec<u8>,
    /// Inclusive timestamp freshness window.
    pub min_timestamp: u64,
    pub max_timestamp: u64,
    /// Optional [`request_commitment`] pinning the opened HTTP/1.1 request method and target.
    pub expected_request_commitment: Option<[u8; 32]>,
    /// When `true`, refuses asymmetric garble-then-prove sessions and requires authenticated MPC.
    pub require_peek_resistant: bool,
}

impl PqTlsnSessionPolicy {
    /// Check the transcript's policy claims (PQ group, SNI, timestamp freshness, peek-resistance,
    /// single-exchange rule). Seat signatures and wire digests are checked by
    /// [`PqTlsnQuorumAttestation::verify`].
    pub fn admits(&self, transcript: &PqTlsnDeferredTranscript) -> Result<PqNamedGroup, ZkTlsError> {
        let group = self.group_policy.admits(transcript.named_group)?;
        if transcript.cipher_suite != TLS13_CHACHA20_POLY1305_SHA256 {
            return handshake(format!(
                "policy requires TLS_CHACHA20_POLY1305_SHA256 (0x1303), got 0x{:04X}",
                transcript.cipher_suite
            ));
        }
        if self.require_peek_resistant && !transcript.is_peek_resistant() {
            return provenance("policy requires a peek-resistant authenticated pqtlsn session");
        }
        if transcript.sni_hostname != self.sni_hostname {
            return provenance("the pqtlsn transcript is for another server name");
        }
        if !(self.min_timestamp..=self.max_timestamp).contains(&transcript.timestamp_unix_s) {
            return provenance("the pqtlsn transcript timestamp is outside the freshness window");
        }
        transcript.check_single_exchange()?;
        Ok(group)
    }
}

/// Complete zero-knowledge word-spine proof of a `pqtlsn` post-quantum TLS 1.3 HTTP/1.1 & JSON
/// exchange backed by a `(t, N)` post-quantum notary quorum attestation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqTlsnSessionExchangeReceipt {
    pub attestation: PqTlsnQuorumAttestation,
    /// Request header window with hidden credential bytes replaced by [`REDACTED_VALUE_BYTE`].
    pub request_header_template: Vec<u8>,
    pub request_hidden_values: Vec<Range<usize>>,
    /// Shown request body slice `(offset_from_body_start, bytes)`, if any.
    pub request_body_reveal: Option<(usize, Vec<u8>)>,
    /// Response inner plaintext with hidden header values & JSON strings replaced by [`REDACTED_VALUE_BYTE`].
    pub response_template: Vec<u8>,
    pub response_hidden_header_values: Vec<Range<usize>>,
    pub response_hidden_json_strings: Vec<Range<usize>>,
    pub request_receipt: WordChaChaPolyReceipt,
    pub response_receipt: WordChaChaPolyReceipt,
}

const PQTLSN_EXCHANGE_REQUEST_ROLE: u8 = 0;
const PQTLSN_EXCHANGE_RESPONSE_ROLE: u8 = 1;
const PQTLSN_EXCHANGE_JSON_REQUEST_ROLE: u8 = 2;

/// The verifier supplies this independently of the receipt.
#[derive(Clone, Copy, Debug)]
pub enum PqTlsnRequestPolicy<'a> {
    /// The existing optional, publicly disclosed body interval.
    Disclosure,
    /// Exact JSON POST body, with one NUL placeholder per private byte. Slots can
    /// only occur in string values. Each accepts printable ASCII except quote and
    /// backslash. Give each maximal NUL run a slot ID in reading order. Repeated
    /// IDs require the same bytes, including length. Only the equality pattern
    /// matters. Literal bytes, slot lengths, offsets and equality are public.
    /// Requires a pinned method and target, and excludes a separate body disclosure.
    JsonTemplate { body: &'a [u8], slots: &'a [u16] },
}

struct RequestChecks<'a> {
    role: u8,
    reveals: Vec<(usize, &'a [u8])>,
    printable: Vec<Range<usize>>,
    json_hidden: Vec<Range<usize>>,
    equal_bytes: Vec<(usize, usize)>,
}

/// Compile both sides of the exchange from the same framing-checked header and
/// policy. In template mode every byte is a literal, a constrained slot byte
/// (printable ASCII and ordinary JSON content), or a copy of a constrained byte.
fn request_checks<'a>(
    policy: PqTlsnRequestPolicy<'a>,
    header: &'a [u8],
    hidden_headers: &[Range<usize>],
    framing: &crate::http::HttpRequestFraming,
    opening: Option<(usize, &'a [u8])>,
    record_len: usize,
) -> Result<RequestChecks<'a>, ZkTlsError> {
    let mut checks = RequestChecks {
        role: PQTLSN_EXCHANGE_REQUEST_ROLE,
        reveals: request_reveals(header, hidden_headers, opening, record_len),
        printable: hidden_headers.to_vec(),
        json_hidden: Vec::new(),
        equal_bytes: Vec::new(),
    };
    let PqTlsnRequestPolicy::JsonTemplate { body, slots } = policy else {
        return Ok(checks);
    };
    if !framing.method_and_target.starts_with(b"POST ") || opening.is_some() {
        return provenance("a JSON template requires POST with no separate body disclosure");
    }
    if body.len() != framing.content_length || core::str::from_utf8(body).is_err() {
        return provenance("the request template must be UTF-8 of the exact Content-Length");
    }
    let hidden: Vec<_> = body.iter().map(|&b| b == 0).collect();
    crate::json::validate_template(body, &hidden)?;
    checks.role = PQTLSN_EXCHANGE_JSON_REQUEST_ROLE;
    // Preserve the final TLSInnerPlaintext content type after all body spans.
    let trailer = checks.reveals.pop().expect("request_reveals always includes the TLS content type");
    let mut at = framing.body_offset;
    let mut ids = slots.iter();
    let mut first = std::collections::BTreeMap::<u16, Range<usize>>::new();
    for span in body.chunk_by(|a, b| (*a == 0) == (*b == 0)) {
        if span[0] == 0 {
            let Some(&id) = ids.next() else {
                return provenance("missing request template slot ID");
            };
            let range = at..at + span.len();
            if let Some(previous) = first.get(&id) {
                if previous.len() != range.len() {
                    return provenance("a repeated request slot changed length");
                }
                checks.equal_bytes.extend(previous.clone().zip(range));
            } else {
                first.insert(id, range.clone());
                checks.printable.push(range.clone());
                checks.json_hidden.push(range);
            }
        } else {
            checks.reveals.push((at, span));
        }
        at += span.len();
    }
    if ids.next().is_some() {
        return provenance("unused request template slot ID");
    }
    checks.reveals.push(trailer);
    Ok(checks)
}

fn pqtlsn_exchange_statement(role: u8, transcript_digest: &Digest50) -> Vec<u8> {
    let mut out = Vec::with_capacity(PQTLSN_BRIDGE_EXCHANGE_DOMAIN.len() + 1 + 50);
    out.extend_from_slice(PQTLSN_BRIDGE_EXCHANGE_DOMAIN);
    out.push(role);
    out.extend_from_slice(transcript_digest);
    out
}

/// Prove a `pqtlsn`-notarized post-quantum TLS 1.3 HTTP/1.1 exchange on `panzk-zktls`'s word spine.
///
/// The hidden `handshake_secret` is proven in zero knowledge to derive:
/// * the quorum-endorsed `opened_shts` (binding the proof to the verified TLS 1.3 server handshake),
/// * the RFC 8446 `CATS_0` key & nonce opening `wire.request` to a strict HTTP/1.1 `GET`/`POST`
///   with `Host == SNI` and printable-ASCII hidden credential headers (blocking `CR`/`LF` injection),
/// * the RFC 8446 `SATS_0` key & nonce opening `wire.response` to a strict HTTP/1.1 `200 OK`
///   response carrying the structural JSON claim at `path` while hiding selected response headers
///   and JSON strings.
///
/// Also checks that `pqtlsn_sats_commitment(SATS_0)` matches `attestation.transcript.release_binding.sats_commit()`.
#[allow(clippy::too_many_arguments)]
pub fn prove_pqtlsn_session_exchange(
    handshake_secret: &[u8; 32],
    committee: &PqTlsnCommittee,
    group_policy: &PqGroupPolicy,
    wire: &ExchangeWire,
    attestation: &PqTlsnQuorumAttestation,
    request: &SessionRequestOpening<'_>,
    response: &SessionResponseOpening<'_>,
    path: Option<&[JsonPathSegment<'_>]>,
    profile: BinZkProfile,
    rng: &mut XofRng,
) -> Result<PqTlsnSessionExchangeReceipt, ZkTlsError> {
    prove_pqtlsn_session_exchange_with_policy(
        handshake_secret, committee, group_policy, wire, attestation, request,
        PqTlsnRequestPolicy::Disclosure, response, path, profile, rng,
    )
}

/// Like [`prove_pqtlsn_session_exchange`], with a request policy compiled into
/// the existing client record proof. No separate commitment to the body is needed.
#[allow(clippy::too_many_arguments)]
pub fn prove_pqtlsn_session_exchange_with_policy(
    handshake_secret: &[u8; 32],
    committee: &PqTlsnCommittee,
    group_policy: &PqGroupPolicy,
    wire: &ExchangeWire,
    attestation: &PqTlsnQuorumAttestation,
    request: &SessionRequestOpening<'_>,
    request_policy: PqTlsnRequestPolicy<'_>,
    response: &SessionResponseOpening<'_>,
    path: Option<&[JsonPathSegment<'_>]>,
    profile: BinZkProfile,
    rng: &mut XofRng,
) -> Result<PqTlsnSessionExchangeReceipt, ZkTlsError> {
    let transcript_digest = attestation.verify(committee, group_policy, wire)?;
    let transcript = &attestation.transcript;

    // Verify `handshake_secret` derives both `opened_shts` and the MPC-committed `sats_commit`.
    if server_handshake_traffic_secret(handshake_secret, &transcript.hello_hash) != transcript.opened_shts {
        return Err(ZkTlsError::Witness(
            "handshake_secret does not derive the pqtlsn-endorsed opened_shts".into(),
        ));
    }
    let sats_0 = application_traffic_secret(
        handshake_secret,
        Tls13Direction::Server,
        &transcript.handshake_hash,
    );
    if !ct_eq(&pqtlsn_sats_commitment(&sats_0), &transcript.release_binding.sats_commit()) {
        return Err(ZkTlsError::Witness(
            "derived SATS_0 does not open the pqtlsn-endorsed sats_commit".into(),
        ));
    }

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
    let checks = request_checks(
        request_policy, &request_header_template, request.hidden_header_values, &framing, opening, request_pt.len(),
    )?;
    // Both templates must be admissible before either proof consumes randomness.
    let response_pt = response.inner_plaintext;
    check_printable_ranges(response.hidden_header_values, response_pt.len())?;
    check_printable_ranges(response.hidden_json_strings, response_pt.len())?;
    if response
        .hidden_header_values
        .iter()
        .flat_map(|r| &response_pt[r.clone()])
        .any(|b| !(0x20..=0x7E).contains(b))
    {
        return Err(ZkTlsError::Witness("a hidden response header value contains a non-printable byte".into()));
    }
    let mut response_template = response_pt.to_vec();
    for range in response.hidden_header_values.iter().chain(response.hidden_json_strings) {
        response_template[range.clone()].fill(REDACTED_VALUE_BYTE);
    }
    let reading = read_template(
        &response_template,
        response.hidden_header_values,
        response.hidden_json_strings,
        path,
    )?;
    let resp_reveals: Vec<(usize, &[u8])> =
        reading.public.iter().map(|r| (r.start, &response_pt[r.clone()])).collect();

    let req_binding = transcript.binding(Tls13Direction::Client);
    let req_stmt = pqtlsn_exchange_statement(checks.role, &transcript_digest);
    let request_receipt = prove_word_spine_with(
        RecordKeying::Tls13 { handshake_secret, binding: &req_binding },
        &tls13_record_aad(request_pt.len())?,
        &wire.request.ciphertext,
        &wire.request.tag,
        request_pt,
        &SpineOptions {
            reveals: &checks.reveals,
            printable: &checks.printable,
            json_hidden: &checks.json_hidden,
            equal_bytes: &checks.equal_bytes,
            provenance: Some(&req_stmt),
        },
        profile,
        rng,
    )?;

    let resp_binding = transcript.binding(Tls13Direction::Server);
    let resp_stmt = pqtlsn_exchange_statement(PQTLSN_EXCHANGE_RESPONSE_ROLE, &transcript_digest);
    let response_receipt = prove_word_spine_with(
        RecordKeying::Tls13 { handshake_secret, binding: &resp_binding },
        &tls13_record_aad(response_pt.len())?,
        &wire.response.ciphertext,
        &wire.response.tag,
        response_pt,
        &SpineOptions {
            reveals: &resp_reveals,
            printable: response.hidden_header_values,
            json_hidden: response.hidden_json_strings,
            equal_bytes: &[],
            provenance: Some(&resp_stmt),
        },
        profile,
        rng,
    )?;

    Ok(PqTlsnSessionExchangeReceipt {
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

/// Verify a [`PqTlsnSessionExchangeReceipt`] against `policy` and `wire`, returning the verified
/// [`SessionExchangeClaim`] (opened HTTP/1.1 framing + structural JSON value at `path`).
///
/// Refuses classical TLS 1.3 group downgrades (`0x0017` etc.), `< t` or duplicate-seat
/// endorsements, invalid `ML-DSA-87` / `ML-DSA-44` / `Jorts Everyday80` signatures, wrong wire
/// record digests, invalid HTTP/1.1 framing, `CR`/`LF` injection, wrong JSON paths, or unsound
/// word-spine key-schedule/AEAD proofs.
pub fn verify_pqtlsn_session_exchange(
    policy: &PqTlsnSessionPolicy,
    wire: &ExchangeWire,
    path: Option<&[JsonPathSegment<'_>]>,
    profile: BinZkProfile,
    receipt: &PqTlsnSessionExchangeReceipt,
) -> Result<SessionExchangeClaim, ZkTlsError> {
    verify_pqtlsn_session_exchange_with_policy(
        policy, wire, PqTlsnRequestPolicy::Disclosure, path, profile, receipt,
    )
}

/// Verify both records, including the verifier's expected request body policy.
/// The policy is external to the receipt. Pin model, roles and any run-specific
/// literals in the template. The proof says nothing about model execution.
pub fn verify_pqtlsn_session_exchange_with_policy(
    policy: &PqTlsnSessionPolicy,
    wire: &ExchangeWire,
    request_policy: PqTlsnRequestPolicy<'_>,
    path: Option<&[JsonPathSegment<'_>]>,
    profile: BinZkProfile,
    receipt: &PqTlsnSessionExchangeReceipt,
) -> Result<SessionExchangeClaim, ZkTlsError> {
    if matches!(request_policy, PqTlsnRequestPolicy::JsonTemplate { .. }) && policy.expected_request_commitment.is_none() {
        return provenance("a JSON template needs a pinned request method and target");
    }
    let transcript = &receipt.attestation.transcript;
    let _group = policy.admits(transcript)?;
    let transcript_digest = receipt
        .attestation
        .verify(&policy.committee, &policy.group_policy, wire)?;

    let request_len = wire.request.ciphertext.len();
    let framing = check_http11_request_framing(
        &receipt.request_header_template,
        &receipt.request_hidden_values,
        request_len,
        &transcript.sni_hostname,
    )?;
    if policy
        .expected_request_commitment
        .is_some_and(|pinned| request_commitment(&framing.method_and_target) != pinned)
    {
        return provenance("the request's method and target are not the pinned ones");
    }
    if let Some((offset, bytes)) = &receipt.request_body_reveal {
        check_body_opening(*offset, bytes.len(), framing.content_length, "request")?;
    }
    let opening = receipt
        .request_body_reveal
        .as_ref()
        .map(|(offset, bytes)| (framing.body_offset + offset, bytes.as_slice()));
    let checks = request_checks(
        request_policy,
        &receipt.request_header_template,
        &receipt.request_hidden_values,
        &framing,
        opening,
        request_len,
    )?;
    verify_word_spine_with(
        RecordKeyingStatement::Tls13 { binding: &transcript.binding(Tls13Direction::Client) },
        &tls13_record_aad(request_len)?,
        &wire.request.ciphertext,
        &wire.request.tag,
        request_len,
        &SpineOptions {
            reveals: &checks.reveals,
            printable: &checks.printable,
            json_hidden: &checks.json_hidden,
            equal_bytes: &checks.equal_bytes,
            provenance: Some(&pqtlsn_exchange_statement(
                checks.role,
                &transcript_digest,
            )),
        },
        profile,
        &receipt.request_receipt,
    )?;

    let response_len = wire.response.ciphertext.len();
    if receipt.response_template.len() != response_len {
        return Err(ZkTlsError::InvalidStatement(
            "the response template is not as long as the record".into(),
        ));
    }
    let reading = read_template(
        &receipt.response_template,
        &receipt.response_hidden_header_values,
        &receipt.response_hidden_json_strings,
        path,
    )?;
    let resp_reveals: Vec<(usize, &[u8])> = reading
        .public
        .iter()
        .map(|r| (r.start, &receipt.response_template[r.clone()]))
        .collect();
    verify_word_spine_with(
        RecordKeyingStatement::Tls13 { binding: &transcript.binding(Tls13Direction::Server) },
        &tls13_record_aad(response_len)?,
        &wire.response.ciphertext,
        &wire.response.tag,
        response_len,
        &SpineOptions {
            reveals: &resp_reveals,
            printable: &receipt.response_hidden_header_values,
            json_hidden: &receipt.response_hidden_json_strings,
            equal_bytes: &[],
            provenance: Some(&pqtlsn_exchange_statement(
                PQTLSN_EXCHANGE_RESPONSE_ROLE,
                &transcript_digest,
            )),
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
    use crate::json::{JsonKind, JsonPathSegment::Key};
    use crate::key_schedule::{
        hkdf_expand_label, record_nonce, test_server, traffic_key_and_iv,
    };
    use crate::session::hideable_response_header_values;
    use dsig_realcrypto::sha256::{hmac_sha256, sha256};
    use qsag_cred::{ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};

    const SNI: &[u8] = b"api.oracle.example";
    const NOW: u64 = 1_765_152_000;
    const PROFILE: BinZkProfile = BinZkProfile::Standard128;
    const BEARER: &[u8] = b"Bearer sk_pqtlsn_secret_9a2f";
    const COOKIE: &[u8] = b"sid=pqtlsn_cookie_77c1";
    const ACCOUNT_EMAIL: &[u8] = b"hidden-acct@oracle.example";
    const POST_BODY: &[u8] = b"{\"mint\":\"SOL\",\"side\":\"bid\"}";

    fn hs_msg(ty: u8, body: &[u8]) -> Vec<u8> {
        let mut m = vec![
            ty,
            (body.len() >> 16) as u8,
            (body.len() >> 8) as u8,
            body.len() as u8,
        ];
        m.extend_from_slice(body);
        m
    }

    fn build_client_hello(sni: &[u8], named_group: u16) -> Vec<u8> {
        let mut name = vec![0u8];
        name.extend_from_slice(&(sni.len() as u16).to_be_bytes());
        name.extend_from_slice(sni);
        let mut sni_body = (name.len() as u16).to_be_bytes().to_vec();
        sni_body.extend_from_slice(&name);

        let mut ext = Vec::new();
        let push_ext = |out: &mut Vec<u8>, ty: u16, body: &[u8]| {
            out.extend_from_slice(&ty.to_be_bytes());
            out.extend_from_slice(&(body.len() as u16).to_be_bytes());
            out.extend_from_slice(body);
        };
        push_ext(&mut ext, 0, &sni_body);
        push_ext(&mut ext, 43, &[2, 3, 4]);
        push_ext(&mut ext, 10, &[0, 2, (named_group >> 8) as u8, named_group as u8]);

        let mut ch = vec![3, 3];
        ch.extend_from_slice(&[0x11; 32]);
        ch.extend_from_slice(&[0, 0, 2, 0x13, 0x03, 1, 0]);
        ch.extend_from_slice(&(ext.len() as u16).to_be_bytes());
        ch.extend_from_slice(&ext);
        hs_msg(1, &ch)
    }

    fn build_server_hello(named_group: u16) -> Vec<u8> {
        let mut ext = Vec::new();
        // supported_versions (43) = TLS 1.3 (0x0304)
        ext.extend_from_slice(&43u16.to_be_bytes());
        ext.extend_from_slice(&2u16.to_be_bytes());
        ext.extend_from_slice(&[0x03, 0x04]);
        // key_share (51) = named_group || 32-byte key_exchange placeholder
        let mut ks = Vec::new();
        ks.extend_from_slice(&named_group.to_be_bytes());
        ks.extend_from_slice(&32u16.to_be_bytes());
        ks.extend_from_slice(&[0xAB; 32]);
        ext.extend_from_slice(&51u16.to_be_bytes());
        ext.extend_from_slice(&(ks.len() as u16).to_be_bytes());
        ext.extend_from_slice(&ks);

        let mut sh = vec![3, 3];
        sh.extend_from_slice(&[0x22; 32]);
        sh.push(0); // legacy_session_id_echo
        sh.extend_from_slice(&TLS13_CHACHA20_POLY1305_SHA256.to_be_bytes());
        sh.push(0); // compression
        sh.extend_from_slice(&(ext.len() as u16).to_be_bytes());
        sh.extend_from_slice(&ext);
        hs_msg(2, &sh)
    }

    fn seal(secret: &[u8; 32], seq: u64, inner: &[u8]) -> WireRecord {
        let (key, iv) = traffic_key_and_iv(secret);
        let aad = tls13_record_aad(inner.len()).unwrap();
        let (ciphertext, tag) = chacha20_poly1305_encrypt(&key, &record_nonce(&iv, seq), &aad, inner);
        WireRecord { ciphertext, tag }
    }

    struct TestSessionFixture {
        handshake_secret: [u8; 32],
        opened_shts: [u8; 32],
        sats_0: [u8; 32],
        release_binding: PqTlsnReleaseBinding,
        release_token: PqTlsnReleaseToken,
        observation: NotaryObservation,
        request_pt: Vec<u8>,
        response_pt: Vec<u8>,
        request_hidden: Vec<Range<usize>>,
        response_hidden_headers: Vec<Range<usize>>,
        response_hidden_json: Vec<Range<usize>>,
    }

    fn build_session_fixture(named_group: u16, handshake_secret: [u8; 32], auth_value: &[u8]) -> TestSessionFixture {
        let json_body = format!(
            "{{\"account\":\"{}\",\"quote\":{{\"mint\":\"SOL\",\"price_e6\":187420000}}}}",
            String::from_utf8_lossy(ACCOUNT_EMAIL)
        );
        build_post_fixture(named_group, handshake_secret, auth_value, "/v1/quote", POST_BODY, &json_body, ACCOUNT_EMAIL)
    }

    fn build_post_fixture(
        named_group: u16,
        handshake_secret: [u8; 32],
        auth_value: &[u8],
        target: &str,
        body: &[u8],
        json_body: &str,
        private_answer: &[u8],
    ) -> TestSessionFixture {
        let client_hello = build_client_hello(SNI, named_group);
        let server_hello = build_server_hello(named_group);
        let hello_hash = sha256(&[client_hello.as_slice(), server_hello.as_slice()].concat());
        let opened_shts = server_handshake_traffic_secret(&handshake_secret, &hello_hash);

        let mut flight_plain = hs_msg(8, &[0, 0]);
        let before_cert = [client_hello.as_slice(), server_hello.as_slice(), flight_plain.as_slice()].concat();
        flight_plain.extend_from_slice(&test_server::certificate_messages(&before_cert));
        let mut transcript = [client_hello.as_slice(), server_hello.as_slice()].concat();
        transcript.extend_from_slice(&flight_plain);
        let finished_key = hkdf_expand_label(&opened_shts, b"finished", b"", 32);
        let finished = hs_msg(20, &hmac_sha256(&finished_key, &sha256(&transcript)));
        flight_plain.extend_from_slice(&finished);
        transcript.extend_from_slice(&finished);
        let handshake_hash = sha256(&transcript);
        flight_plain.push(0x16);

        let cats_0 = application_traffic_secret(&handshake_secret, Tls13Direction::Client, &handshake_hash);
        let sats_0 = application_traffic_secret(&handshake_secret, Tls13Direction::Server, &handshake_hash);

        let mut request_pt = Vec::new();
        request_pt.extend_from_slice(format!("POST {target} HTTP/1.1\r\nHost: ").as_bytes());
        request_pt.extend_from_slice(SNI);
        request_pt.extend_from_slice(b"\r\nAuthorization: ");
        let auth_start = request_pt.len();
        request_pt.extend_from_slice(auth_value);
        let auth_end = request_pt.len();
        request_pt.extend_from_slice(format!("\r\nContent-Length: {}\r\n\r\n", body.len()).as_bytes());
        request_pt.extend_from_slice(body);
        request_pt.push(0x17);

        let mut response_pt = format!(
            "HTTP/1.1 200 OK\r\nSet-Cookie: {}\r\nContent-Length: {}\r\n\r\n{}",
            String::from_utf8_lossy(COOKIE),
            json_body.len(),
            json_body
        )
        .into_bytes();
        response_pt.push(0x17);

        let answer_pos = response_pt
            .windows(private_answer.len())
            .position(|w| w == private_answer)
            .unwrap();
        let response_hidden_headers = hideable_response_header_values(&response_pt).unwrap();
        let response_hidden_json = vec![answer_pos..answer_pos + private_answer.len()];

        let pad = [0x3C; 32];
        let pad_salt = [0x91; 32];
        let token = [0xD4; 32];
        let mut masked_sats = sats_0;
        for (m, p) in masked_sats.iter_mut().zip(pad.iter()) {
            *m ^= *p;
        }
        let release_binding = PqTlsnReleaseBinding::Deferred {
            sats_commit: pqtlsn_sats_commitment(&sats_0),
            pad_commit: pqtlsn_pad_commitment(&pad, &pad_salt),
            release_lock: pqtlsn_release_lock(&token),
        };
        let release_token = PqTlsnReleaseToken { masked_sats, pad, pad_salt, token };

        let wire = ExchangeWire {
            request_seq: 0,
            request: seal(&cats_0, 0, &request_pt),
            response_seq: 0,
            response: seal(&sats_0, 0, &response_pt),
        };
        let observation = NotaryObservation {
            client_hello,
            server_hello,
            flight: vec![seal(&opened_shts, 0, &flight_plain)],
            wire,
        };
        TestSessionFixture {
            handshake_secret,
            opened_shts,
            sats_0,
            release_binding,
            release_token,
            observation,
            request_pt,
            response_pt,
            request_hidden: vec![auth_start..auth_end],
            response_hidden_headers,
            response_hidden_json,
        }
    }

    #[test]
    fn jorts_ev80_matches_pqtlsn_and_qsag_known_answer_vector() {
        let key = JortsEv80SigningKey::generate([0x11; 32], [0x22; JORTS_N], 10);
        let pk = key.public_key();
        let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
        assert_eq!(
            hex(&pk),
            "222222222222222222222222222222222222222249906a82f430c653f65e01ab80f180a66090479e"
        );
        let sig = key.sign(7, &[0x33; 32], &[0x44; JORTS_N]).unwrap();
        assert_eq!(sig.len(), 868);
        assert_eq!(
            hex(&sha3_256(&sig)),
            "69838cebaf09b0eb355a8ccb7ecd7c773ce2fcb720e4f86bda5ddcf65d70c976"
        );
        assert_eq!(jorts_ev80_verify(&pk, 10, &[0x33; 32], &sig), Some(7));
        assert_eq!(jorts_ev80_verify(&pk, 10, &[0x34; 32], &sig), None);
        let mut flipped = sig.clone();
        flipped[100] ^= 1;
        assert_eq!(jorts_ev80_verify(&pk, 10, &[0x33; 32], &flipped), None);
    }

    #[test]
    fn pqtlsn_wire_statement_and_sol_endorsement_verify_with_mldsa87_and_jorts() {
        let (pk87, sk87) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa87, &[0x21; 32]);
        let jorts = JortsEv80SigningKey::generate([0x31; 32], [0x32; JORTS_N], 6);
        let fix = build_session_fixture(GROUP_MLKEM1024, [0x42; 32], BEARER);

        let sid = [0xAA; 32];
        let ctx = [0xBB; 32];
        let leaf_spki_hash = sha256(&test_server::leaf_der());
        let req_wire = pqtlsn_wire_record_bytes(&fix.observation.wire.request).unwrap();
        let resp_wire = pqtlsn_wire_record_bytes(&fix.observation.wire.response).unwrap();
        let req_commit =
            pqtlsn_merkle_records_commitment(PQTLSN_REQUEST_RECORDS_DOMAIN, &sid, &[&req_wire]).unwrap();
        let resp_deferred = pqtlsn_deferred_response_commitment(&[&resp_wire]).unwrap();

        let opening = open_server_handshake_flight(
            &fix.observation.client_hello,
            &fix.observation.server_hello,
            &fix.observation.flight,
            &fix.opened_shts,
        )
        .unwrap();
        let PqTlsnReleaseBinding::Deferred { sats_commit, pad_commit, release_lock } = fix.release_binding else {
            unreachable!();
        };

        let wire_stmt = PqTlsnWireStatement {
            sid,
            context: ctx,
            time_unix: NOW,
            group: GROUP_MLKEM1024,
            suite: TLS13_CHACHA20_POLY1305_SHA256,
            server_id: pqtlsn_server_id(SNI, &leaf_spki_hash).unwrap(),
            template: [0x55; 32],
            req_commit,
            sats_commit,
            seat_keys: pqtlsn_seat_keys_digest(&[&pk87]),
            share_root: pqtlsn_share_root(&[[0x66; 32]]),
            engine: PQTLSN_ENGINE_AUTHENTICATED,
            binding: 0,
            split: 0,
            seats: 1,
            threshold: 1,
            transcript_id: pqtlsn_transcript_id(&opening.hello_hash, &opening.handshake_hash, &fix.opened_shts),
            release: PqTlsnWireRelease::Deferred { pad_commit },
        };
        // Compare the native statement to a separate 2-of-4 bridge fixture.
        let (_, attestation) = attest_fixture(&fix);
        let transcript = &attestation.transcript;
        let mut aligned = wire_stmt;
        aligned.sid = transcript.session_id;
        aligned.context = transcript.context;
        aligned.seats = 4;
        aligned.threshold = 2;
        aligned.req_commit = pqtlsn_merkle_records_commitment(
            PQTLSN_REQUEST_RECORDS_DOMAIN, &aligned.sid, &[&req_wire],
        ).unwrap();
        let compare = |stmt: &PqTlsnWireStatement| {
            transcript.check_against_wire_statement(stmt, &leaf_spki_hash, &fix.observation.wire)
        };
        compare(&aligned).unwrap();
        for (seats, threshold) in [(1, 1), (4, 1), (3, 2)] {
            assert!(compare(&PqTlsnWireStatement { seats, threshold, ..aligned }).is_err());
        }
        let encoded = wire_stmt.to_bytes();
        assert_eq!(encoded.len(), PQTLSN_STATEMENT_SHARED_LEN);
        assert_eq!(PqTlsnWireStatement::from_bytes(&encoded), Ok(wire_stmt));
        let sig87 = ml_dsa_sign_deterministic(&sk87, &encoded, PQTLSN_STATEMENT_MLDSA_CONTEXT).unwrap();
        assert!(wire_stmt.verify_mldsa87(&pk87, &sig87));
        let mut tampered_stmt = wire_stmt;
        tampered_stmt.group = GROUP_SECP256R1;
        assert!(!tampered_stmt.verify_mldsa87(&pk87, &sig87));

        let sol_endorse = PqTlsnSolEndorsement {
            program_id: [1; 32],
            request: [2; 32],
            instance: 42,
            attempt: 0,
            seat: [3; 32],
            statement_digest: wire_stmt.digest(),
            resp_commit: resp_deferred,
            lock: release_lock,
            commit_by: 999,
        };
        assert_eq!(PqTlsnSolEndorsement::from_bytes(&sol_endorse.to_bytes()), Some(sol_endorse));
        let jorts_sig = jorts.sign(5, &sol_endorse.digest(), &[0x77; JORTS_N]).unwrap();
        assert_eq!(sol_endorse.verify_jorts(&jorts.public_key(), 6, &jorts_sig), Some(5));
        let mut tampered_endorse = sol_endorse;
        tampered_endorse.resp_commit[0] ^= 1;
        assert_eq!(tampered_endorse.verify_jorts(&jorts.public_key(), 6, &jorts_sig), None);

        // Deferred release token opens to the exact SATS_0.
        assert_eq!(fix.release_token.open(&fix.release_binding), Ok(fix.sats_0));
        let mut bad_token = fix.release_token.clone();
        bad_token.token[0] ^= 1;
        assert!(matches!(bad_token.open(&fix.release_binding), Err(ZkTlsError::Provenance(_))));
    }

    fn attest_fixture(fix: &TestSessionFixture) -> (PqTlsnCommittee, PqTlsnQuorumAttestation) {
        let keys: Vec<_> = (0..4u8)
            .map(|i| ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa87, &[0x50 + i; 32]))
            .collect();
        let pins: Vec<_> = keys
            .iter()
            .map(|(pk, _)| PqSeatPin::from_public_key(PqSeatScheme::MlDsa87, pk).unwrap())
            .collect();
        let committee = PqTlsnCommittee::new(2, pins).unwrap();
        let share_commits: Vec<Digest50> = (0..4u8).map(|i| [0x80 + i; 50]).collect();
        let certs = test_server::pin_policy();
        let group_policy = PqGroupPolicy::RequirePostQuantum;

        // Seats 1 and 3 (a general 2-of-4 subset) endorse the MLKEM1024 session.
        let mut seat1 = PqTlsnNotarySeat::new(1, PqSeatScheme::MlDsa87, keys[1].0.clone()).unwrap();
        let mut seat3 = PqTlsnNotarySeat::new(3, PqSeatScheme::MlDsa87, keys[3].0.clone()).unwrap();
        let e1 = seat1
            .endorse_exchange(
                &committee,
                &group_policy,
                &share_commits,
                [0x10; 32],
                [0x20; 32],
                PQTLSN_ENGINE_AUTHENTICATED,
                fix.release_binding,
                &fix.observation,
                &fix.opened_shts,
                NOW,
                NOW,
                30,
                &certs,
                |m, c| ml_dsa_sign_deterministic(&keys[1].1, m, c),
            )
            .unwrap();
        let e3 = seat3
            .endorse_exchange(
                &committee,
                &group_policy,
                &share_commits,
                [0x10; 32],
                [0x20; 32],
                PQTLSN_ENGINE_AUTHENTICATED,
                fix.release_binding,
                &fix.observation,
                &fix.opened_shts,
                NOW,
                NOW,
                30,
                &certs,
                |m, c| ml_dsa_sign_deterministic(&keys[3].1, m, c),
            )
            .unwrap();

        let transcript = seat1.endorsed_transcript().unwrap().clone();
        assert_eq!(transcript.named_group, GROUP_MLKEM1024);
        assert_eq!(fix.release_token.open(&transcript.release_binding), Ok(fix.sats_0));
        let attestation = PqTlsnQuorumAttestation::assemble(transcript, vec![e3, e1]);

        (committee, attestation)
    }

    #[test]
    fn request_template_checks_entire_structure_and_slot_map() {
        let valid = |body: &[u8], slots: &[u16]| {
            let framing = crate::http::HttpRequestFraming {
                method_and_target: b"POST /test".to_vec(),
                body_offset: 1,
                content_length: body.len(),
            };
            request_checks(
                PqTlsnRequestPolicy::JsonTemplate { body, slots },
                b"H", &[], &framing, None, body.len() + 2,
            ).is_ok()
        };
        assert!(valid(b"[\"\0\",\"\0\"]", &[0, 0]));
        assert!(valid(b"[\"\0\",\"\0\0\"]", &[1, 2]));
        assert!(!valid(b"[\"\0\",\"\0\0\"]", &[1, 1]));
        assert!(!valid(b"[\"\0\"]", &[]));
        assert!(!valid(b"[\"\0\"]", &[0, 1]));
        assert!(!valid(b"{\"\0\":1}", &[0]));
        assert!(!valid(b"{\"a\":\0}", &[0]));
        assert!(!valid(b"[\"\\\0\"]", &[0]));
        assert!(!valid(b"{\"a\":1,\"a\":\"\0\"}", &[0]));
        assert!(!valid(b"[\"\0\"]{}", &[0]));
        assert!(!valid(b"[\"\xff\"]", &[]));
    }

    #[test]
    fn private_messages_template_and_response_in_one_exchange() {
        // A fixture server, no third-party credentials or model execution. The
        // verifier supplies its own literals and equality pattern, never the prompt.
        let body = br#"{"model":"test-1","system":"Game AB12. Return one legal move.","messages":[{"role":"user","content":"AB12: Go north"}],"max_tokens":16}"#;
        let template = b"{\"model\":\"test-1\",\"system\":\"Game \0\0\0\0. Return one legal move.\",\"messages\":[{\"role\":\"user\",\"content\":\"\0\0\0\0: \0\0\0\0\0\0\0\0\"}],\"max_tokens\":16}";
        let answer = r#"{"content":[{"type":"text","text":"press_on"}],"usage":{"output_tokens":3}}"#;
        let fix = build_post_fixture(
            GROUP_MLKEM1024, [0x41; 32], BEARER, "/v1/messages", body, answer, b"press_on",
        );
        let (committee, attestation) = attest_fixture(&fix);
        let policy = PqTlsnSessionPolicy {
            committee,
            group_policy: PqGroupPolicy::RequirePurePostQuantum,
            sni_hostname: SNI.to_vec(),
            min_timestamp: NOW - 60,
            max_timestamp: NOW + 60,
            expected_request_commitment: Some(request_commitment(b"POST /v1/messages")),
            require_peek_resistant: true,
        };
        let wire = &fix.observation.wire;
        let path = [Key(b"usage"), Key(b"output_tokens")];
        let profile = BinZkProfile::Everyday80;
        let spec = PqTlsnRequestPolicy::JsonTemplate { body: template, slots: &[0, 0, 1] };
        let receipt = prove_pqtlsn_session_exchange_with_policy(
            &fix.handshake_secret, &policy.committee, &policy.group_policy, wire, &attestation,
            &SessionRequestOpening {
                inner_plaintext: &fix.request_pt,
                hidden_header_values: &fix.request_hidden,
                body_reveal: None,
            },
            spec,
            &SessionResponseOpening {
                inner_plaintext: &fix.response_pt,
                hidden_header_values: &fix.response_hidden_headers,
                hidden_json_strings: &fix.response_hidden_json,
            },
            Some(&path), profile, &mut XofRng::from_seed([0x18; 32]),
        ).unwrap();
        let verify = |p: &PqTlsnSessionPolicy, spec| {
            verify_pqtlsn_session_exchange_with_policy(p, wire, spec, Some(&path), profile, &receipt)
        };
        let claim = verify(&policy, spec).unwrap();
        assert_eq!(claim.value, Some((b"3".to_vec(), JsonKind::Number)));
        assert_eq!(claim.request_body_reveal, None);
        assert!(!receipt.response_template.windows(8).any(|s| s == b"press_on"));
        assert!(!receipt.request_header_template.windows(BEARER.len()).any(|s| s == BEARER));
        eprintln!("Everyday80 serialized record proofs: request={} response={}",
            receipt.request_receipt.to_bytes().len(), receipt.response_receipt.to_bytes().len());

        let mut other = *template;
        other[other.iter().position(|&b| b == b'1').unwrap()] = b'2';
        assert!(verify(&policy, PqTlsnRequestPolicy::JsonTemplate { body: &other, slots: &[0, 0, 1] }).is_err());
        assert!(verify(&policy, PqTlsnRequestPolicy::JsonTemplate { body: template, slots: &[0, 1, 2] }).is_err());
        assert!(verify(&policy, PqTlsnRequestPolicy::Disclosure).is_err());
        let mut other_policy = policy.clone();
        other_policy.expected_request_commitment = Some(request_commitment(b"POST /v2/messages"));
        assert!(verify(&other_policy, spec).is_err());
        other_policy.expected_request_commitment = None;
        assert!(verify(&other_policy, spec).is_err());
        let wrong = [Key(b"usage"), Key(b"input_tokens")];
        assert!(verify_pqtlsn_session_exchange_with_policy(
            &policy, wire, spec, Some(&wrong), profile, &receipt,
        ).is_err());
    }

    #[test]
    fn response_template_is_checked_before_request_proving() {
        let fix = build_session_fixture(GROUP_MLKEM1024, [0x42; 32], BEARER);
        let (committee, attestation) = attest_fixture(&fix);
        let mut rng = XofRng::from_seed([0x7A; 32]);
        let result = prove_pqtlsn_session_exchange(
            &fix.handshake_secret,
            &committee,
            &PqGroupPolicy::RequirePostQuantum,
            &fix.observation.wire,
            &attestation,
            &SessionRequestOpening {
                inner_plaintext: &fix.request_pt,
                hidden_header_values: &fix.request_hidden,
                body_reveal: Some(0..POST_BODY.len()),
            },
            &SessionResponseOpening {
                inner_plaintext: &fix.response_pt,
                hidden_header_values: &fix.response_hidden_headers,
                hidden_json_strings: &fix.response_hidden_json,
            },
            Some(&[Key(b"quote"), Key(b"absent_field")]),
            PROFILE,
            &mut rng,
        );
        assert!(result.is_err());
        let mut actual = [0; 32];
        let mut expected = [0; 32];
        rng.fill(&mut actual);
        XofRng::from_seed([0x7A; 32]).fill(&mut expected);
        assert_eq!(actual, expected, "preflight consumed proof randomness");
    }

    #[test]
    fn mlkem1024_2_of_4_mldsa87_deferred_session_proves_and_verifies_json_on_word_spine() {
        let fix = build_session_fixture(GROUP_MLKEM1024, [0x42; 32], BEARER);
        let (committee, attestation) = attest_fixture(&fix);
        let group_policy = PqGroupPolicy::RequirePostQuantum;
        let path = [Key(b"quote"), Key(b"price_e6")];
        let receipt = prove_pqtlsn_session_exchange(
            &fix.handshake_secret,
            &committee,
            &group_policy,
            &fix.observation.wire,
            &attestation,
            &SessionRequestOpening {
                inner_plaintext: &fix.request_pt,
                hidden_header_values: &fix.request_hidden,
                body_reveal: Some(0..POST_BODY.len()),
            },
            &SessionResponseOpening {
                inner_plaintext: &fix.response_pt,
                hidden_header_values: &fix.response_hidden_headers,
                hidden_json_strings: &fix.response_hidden_json,
            },
            Some(&path),
            PROFILE,
            &mut XofRng::from_seed([0x7A; 32]),
        )
        .unwrap();

        // Zero-knowledge redaction: bearer token, cookie, and account email never appear in templates.
        assert!(!receipt.request_header_template.windows(BEARER.len()).any(|w| w == BEARER));
        assert!(!receipt.response_template.windows(COOKIE.len()).any(|w| w == COOKIE));
        assert!(!receipt.response_template.windows(ACCOUNT_EMAIL.len()).any(|w| w == ACCOUNT_EMAIL));

        let policy = PqTlsnSessionPolicy {
            committee: committee.clone(),
            group_policy: PqGroupPolicy::RequirePurePostQuantum,
            sni_hostname: SNI.to_vec(),
            min_timestamp: NOW - 60,
            max_timestamp: NOW + 60,
            expected_request_commitment: Some(request_commitment(b"POST /v1/quote")),
            require_peek_resistant: true,
        };
        let claim = verify_pqtlsn_session_exchange(
            &policy,
            &fix.observation.wire,
            Some(&path),
            PROFILE,
            &receipt,
        )
        .unwrap();
        assert_eq!(claim.value, Some((b"187420000".to_vec(), JsonKind::Number)));
        assert_eq!(claim.request_body_reveal, Some((0, POST_BODY.to_vec())));

        // Negative: tampered JSON path is refused.
        let wrong_path = [Key(b"quote"), Key(b"missing")];
        assert!(matches!(
            verify_pqtlsn_session_exchange(&policy, &fix.observation.wire, Some(&wrong_path), PROFILE, &receipt),
            Err(ZkTlsError::Json(_))
        ));

        // Negative: tampered JSON value in response template is refused by word-spine proof.
        let mut tampered_val = receipt.clone();
        let pos = tampered_val
            .response_template
            .windows(9)
            .position(|w| w == b"187420000")
            .unwrap();
        tampered_val.response_template[pos] = b'9';
        assert!(matches!(
            verify_pqtlsn_session_exchange(&policy, &fix.observation.wire, Some(&path), PROFILE, &tampered_val),
            Err(ZkTlsError::Spine(_))
        ));

        // Negative: < t endorsements (1 of 2-of-4) is refused.
        let mut short = receipt.clone();
        short.attestation.endorsements.pop();
        assert!(matches!(
            verify_pqtlsn_session_exchange(&policy, &fix.observation.wire, Some(&path), PROFILE, &short),
            Err(ZkTlsError::Provenance(_))
        ));

        // Negative: duplicate-seat endorsement (seat 1 duplicated) is refused.
        let mut dup = receipt.clone();
        dup.attestation.endorsements[1] = dup.attestation.endorsements[0].clone();
        assert!(matches!(
            verify_pqtlsn_session_exchange(&policy, &fix.observation.wire, Some(&path), PROFILE, &dup),
            Err(ZkTlsError::Provenance(_))
        ));

        // Negative: duplicate seat key in committee construction is refused.
        assert!(matches!(
            PqTlsnCommittee::new(2, vec![committee.seats()[0], committee.seats()[0]]),
            Err(ZkTlsError::Provenance(_))
        ));
    }

    #[test]
    fn x25519mlkem768_2_of_4_jorts_and_mldsa44_quorum_proves_and_verifies() {
        let fix = build_session_fixture(GROUP_X25519_MLKEM768, [0x63; 32], BEARER);
        let jorts0 = JortsEv80SigningKey::generate([0x11; 32], [0x12; JORTS_N], 5);
        let (pk44, sk44) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[0x22; 32]);
        let (pk87, _sk87) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa87, &[0x33; 32]);
        let jorts3 = JortsEv80SigningKey::generate([0x41; 32], [0x42; JORTS_N], 5);

        let committee = PqTlsnCommittee::new(
            2,
            vec![
                PqSeatPin::from_public_key(PqSeatScheme::JortsEv80 { height: 5 }, &jorts0.public_key()).unwrap(),
                PqSeatPin::from_public_key(PqSeatScheme::MlDsa44, &pk44).unwrap(),
                PqSeatPin::from_public_key(PqSeatScheme::MlDsa87, &pk87).unwrap(),
                PqSeatPin::from_public_key(PqSeatScheme::JortsEv80 { height: 5 }, &jorts3.public_key()).unwrap(),
            ],
        )
        .unwrap();
        let share_commits: Vec<Digest50> = (0..4u8).map(|i| [0x90 + i; 50]).collect();
        let certs = test_server::pin_policy();
        let group_policy = PqGroupPolicy::RequirePostQuantum;

        let mut seat0 = PqTlsnNotarySeat::new(
            0,
            PqSeatScheme::JortsEv80 { height: 5 },
            jorts0.public_key().to_vec(),
        )
        .unwrap();
        let mut seat1 = PqTlsnNotarySeat::new(1, PqSeatScheme::MlDsa44, pk44.clone()).unwrap();

        let e0 = seat0
            .endorse_exchange(
                &committee,
                &group_policy,
                &share_commits,
                [0x15; 32],
                [0x25; 32],
                PQTLSN_ENGINE_AUTHENTICATED,
                fix.release_binding,
                &fix.observation,
                &fix.opened_shts,
                NOW,
                NOW,
                30,
                &certs,
                |digest, _| jorts0.sign(3, digest.try_into().unwrap(), &[0x5A; JORTS_N]),
            )
            .unwrap();
        let e1 = seat1
            .endorse_exchange(
                &committee,
                &group_policy,
                &share_commits,
                [0x15; 32],
                [0x25; 32],
                PQTLSN_ENGINE_AUTHENTICATED,
                fix.release_binding,
                &fix.observation,
                &fix.opened_shts,
                NOW,
                NOW,
                30,
                &certs,
                |m, c| ml_dsa_sign_deterministic(&sk44, m, c),
            )
            .unwrap();

        let transcript = seat0.endorsed_transcript().unwrap().clone();
        let attestation = PqTlsnQuorumAttestation::assemble(transcript, vec![e0, e1]);
        let path = [Key(b"quote"), Key(b"mint")];

        let receipt = prove_pqtlsn_session_exchange(
            &fix.handshake_secret,
            &committee,
            &group_policy,
            &fix.observation.wire,
            &attestation,
            &SessionRequestOpening {
                inner_plaintext: &fix.request_pt,
                hidden_header_values: &fix.request_hidden,
                body_reveal: None,
            },
            &SessionResponseOpening {
                inner_plaintext: &fix.response_pt,
                hidden_header_values: &fix.response_hidden_headers,
                hidden_json_strings: &fix.response_hidden_json,
            },
            Some(&path),
            PROFILE,
            &mut XofRng::from_seed([0x7B; 32]),
        )
        .unwrap();

        let policy = PqTlsnSessionPolicy {
            committee,
            group_policy: PqGroupPolicy::Exact(PqNamedGroup::X25519MlKem768),
            sni_hostname: SNI.to_vec(),
            min_timestamp: NOW - 60,
            max_timestamp: NOW + 60,
            expected_request_commitment: Some(request_commitment(b"POST /v1/quote")),
            require_peek_resistant: true,
        };
        let claim = verify_pqtlsn_session_exchange(
            &policy,
            &fix.observation.wire,
            Some(&path),
            PROFILE,
            &receipt,
        )
        .unwrap();
        assert_eq!(claim.value, Some((b"SOL".to_vec(), JsonKind::String)));

        // Pure PQ policy refuses hybrid X25519MLKEM768.
        let pure_only = PqTlsnSessionPolicy {
            group_policy: PqGroupPolicy::RequirePurePostQuantum,
            ..policy
        };
        assert!(matches!(
            verify_pqtlsn_session_exchange(&pure_only, &fix.observation.wire, Some(&path), PROFILE, &receipt),
            Err(ZkTlsError::Handshake(_))
        ));
    }

    #[test]
    fn refuses_classical_secp256r1_downgrade_wrong_shts_and_crlf_header_injection() {
        // 1. Classical secp256r1 (0x0017) downgrade refused at ServerHello AND transcript check.
        let classical_fix = build_session_fixture(GROUP_SECP256R1, [0x42; 32], BEARER);
        assert!(matches!(
            check_pqtlsn_server_hello_group(
                &classical_fix.observation.server_hello,
                &PqGroupPolicy::RequirePostQuantum
            ),
            Err(ZkTlsError::Handshake(_))
        ));
        assert!(matches!(
            PqGroupPolicy::RequirePostQuantum.admits(GROUP_SECP256R1),
            Err(ZkTlsError::Handshake(_))
        ));
        assert!(matches!(
            PqGroupPolicy::RequirePostQuantum.admits(GROUP_X25519),
            Err(ZkTlsError::Handshake(_))
        ));

        let (pk87, sk87) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa87, &[0x99; 32]);
        let committee = PqTlsnCommittee::new(
            1,
            vec![PqSeatPin::from_public_key(PqSeatScheme::MlDsa87, &pk87).unwrap()],
        )
        .unwrap();
        let share_commits = vec![[0xAA; 50]];
        let certs = test_server::pin_policy();
        let mut seat = PqTlsnNotarySeat::new(0, PqSeatScheme::MlDsa87, pk87.clone()).unwrap();
        assert!(matches!(
            seat.endorse_exchange(
                &committee,
                &PqGroupPolicy::RequirePostQuantum,
                &share_commits,
                [1; 32],
                [2; 32],
                PQTLSN_ENGINE_AUTHENTICATED,
                classical_fix.release_binding,
                &classical_fix.observation,
                &classical_fix.opened_shts,
                NOW,
                NOW,
                30,
                &certs,
                |m, c| ml_dsa_sign_deterministic(&sk87, m, c),
            ),
            Err(ZkTlsError::Handshake(_))
        ));

        // Even if a rogue seat manually signed a transcript claiming named_group = 0x0017,
        // `PqTlsnQuorumAttestation::verify` unconditionally refuses it under `RequirePostQuantum`.
        let (req_d, resp_d) = classical_fix.observation.wire.record_digests().unwrap();
        let rogue_transcript = PqTlsnDeferredTranscript {
            threshold: 1,
            committee_size: 1,
            committee_digest: committee.digest(),
            share_commitments: share_commits.clone(),
            session_id: [1; 32],
            context: [2; 32],
            engine: PQTLSN_ENGINE_AUTHENTICATED,
            sni_hostname: SNI.to_vec(),
            timestamp_unix_s: NOW,
            named_group: GROUP_SECP256R1,
            cipher_suite: TLS13_CHACHA20_POLY1305_SHA256,
            hello_hash: [3; 32],
            handshake_hash: [4; 32],
            opened_shts: classical_fix.opened_shts,
            request_seq: 0,
            req_record_digest: req_d,
            response_seq: 0,
            resp_record_digest: resp_d,
            release_binding: classical_fix.release_binding,
        };
        let rogue_sig = ml_dsa_sign_deterministic(&sk87, &rogue_transcript.signing_message(), PQTLSN_BRIDGE_DOMAIN).unwrap();
        let rogue_att = PqTlsnQuorumAttestation::assemble(
            rogue_transcript,
            vec![PqTlsnSeatEndorsement {
                seat: 0,
                scheme: PqSeatScheme::MlDsa87,
                public_key: pk87.clone(),
                signature: rogue_sig,
            }],
        );
        assert!(matches!(
            rogue_att.verify(&committee, &PqGroupPolicy::RequirePostQuantum, &classical_fix.observation.wire),
            Err(ZkTlsError::Handshake(_))
        ));

        // 2. Wrong SHTS key-schedule derivation (wrong handshake_secret) is refused.
        let pq_fix = build_session_fixture(GROUP_MLKEM1024, [0x42; 32], BEARER);
        let mut seat = PqTlsnNotarySeat::new(0, PqSeatScheme::MlDsa87, pk87.clone()).unwrap();
        let e = seat
            .endorse_exchange(
                &committee,
                &PqGroupPolicy::RequirePostQuantum,
                &share_commits,
                [1; 32],
                [2; 32],
                PQTLSN_ENGINE_AUTHENTICATED,
                pq_fix.release_binding,
                &pq_fix.observation,
                &pq_fix.opened_shts,
                NOW,
                NOW,
                30,
                &certs,
                |m, c| ml_dsa_sign_deterministic(&sk87, m, c),
            )
            .unwrap();
        let att = PqTlsnQuorumAttestation::assemble(seat.endorsed_transcript().unwrap().clone(), vec![e]);
        let mut wrong_hs = pq_fix.handshake_secret;
        wrong_hs[0] ^= 1;
        assert!(matches!(
            prove_pqtlsn_session_exchange(
                &wrong_hs,
                &committee,
                &PqGroupPolicy::RequirePostQuantum,
                &pq_fix.observation.wire,
                &att,
                &SessionRequestOpening {
                    inner_plaintext: &pq_fix.request_pt,
                    hidden_header_values: &pq_fix.request_hidden,
                    body_reveal: None,
                },
                &SessionResponseOpening {
                    inner_plaintext: &pq_fix.response_pt,
                    hidden_header_values: &pq_fix.response_hidden_headers,
                    hidden_json_strings: &pq_fix.response_hidden_json,
                },
                Some(&[Key(b"quote"), Key(b"price_e6")]),
                PROFILE,
                &mut XofRng::from_seed([0x7C; 32]),
            ),
            Err(ZkTlsError::Witness(_))
        ));

        // 3. CR/LF header-injection attempt inside a hidden Authorization header value is refused.
        let crlf_fix = build_session_fixture(
            GROUP_MLKEM1024,
            [0x42; 32],
            b"Bearer ok\r\nX-Smuggled: evil",
        );
        let mut seat_crlf = PqTlsnNotarySeat::new(0, PqSeatScheme::MlDsa87, pk87.clone()).unwrap();
        let e_crlf = seat_crlf
            .endorse_exchange(
                &committee,
                &PqGroupPolicy::RequirePostQuantum,
                &share_commits,
                [1; 32],
                [2; 32],
                PQTLSN_ENGINE_AUTHENTICATED,
                crlf_fix.release_binding,
                &crlf_fix.observation,
                &crlf_fix.opened_shts,
                NOW,
                NOW,
                30,
                &certs,
                |m, c| ml_dsa_sign_deterministic(&sk87, m, c),
            )
            .unwrap();
        let att_crlf =
            PqTlsnQuorumAttestation::assemble(seat_crlf.endorsed_transcript().unwrap().clone(), vec![e_crlf]);
        assert!(matches!(
            prove_pqtlsn_session_exchange(
                &crlf_fix.handshake_secret,
                &committee,
                &PqGroupPolicy::RequirePostQuantum,
                &crlf_fix.observation.wire,
                &att_crlf,
                &SessionRequestOpening {
                    inner_plaintext: &crlf_fix.request_pt,
                    hidden_header_values: &crlf_fix.request_hidden,
                    body_reveal: None,
                },
                &SessionResponseOpening {
                    inner_plaintext: &crlf_fix.response_pt,
                    hidden_header_values: &crlf_fix.response_hidden_headers,
                    hidden_json_strings: &crlf_fix.response_hidden_json,
                },
                Some(&[Key(b"quote"), Key(b"price_e6")]),
                PROFILE,
                &mut XofRng::from_seed([0x7D; 32]),
            ),
            Err(ZkTlsError::Framing(_) | ZkTlsError::Witness(_))
        ));
    }
}
