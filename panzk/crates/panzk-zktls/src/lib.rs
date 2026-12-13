//! Post-quantum zero-knowledge proofs about TLS 1.3 `ChaCha20-Poly1305` records, for
//! authenticated HTTPS oracle receipts.
//!
//! One prover: the word spine. A record's ChaCha20 blocks, Poly1305 reduction steps and tag
//! addition run on Lean-emitted 64-bit word gadgets (`PanZk.ZkTls.ChaChaPolyEmit`, pinned by
//! SHA-256 under `artifacts/`) inside one committed table, at [`BinZkProfile::Standard128`] or
//! the opt-in [`BinZkProfile::Everyday80`].
//!
//! * [`prove_tls_record_word_spine`] proves that a record opens under a hidden key;
//!   [`prove_tls_record_word_spine_revealing`] also makes one plaintext slice public.
//! * [`provenance`] is what an oracle uses: the same proof bound to a co-signing proxy's
//!   `ML-DSA-44` attestation that the record was on the wire, with the response's header window
//!   public so that the HTTP/1.1 framing rules of [`http`] are checked by the verifier.
//! * [`session`] binds a record to its handshake instead of to a key the prover names: the key
//!   and nonce are derived inside the proof by RFC 8446's `HKDF-SHA256` key schedule
//!   ([`key_schedule`]) from a hidden handshake secret whose `server_handshake_traffic_secret` a
//!   notary opened and checked the server's certificate flight under. Its receipts keep response
//!   header values hidden, accept chunked bodies and record padding, and return a JSON value by
//!   path ([`json`]) rather than by offset.
//! * [`aead`] is the reference cipher.
//!
//! A proof about a record alone does not say who produced the record: the holder of a session
//! key can encrypt anything. Only a [`provenance::NotarizedOracleReceipt`] is evidence of what a
//! server sent.

#![deny(warnings)]

use core::ops::Range;
use std::sync::OnceLock;

pub use dsig_binfield::BinZkProfile;
use dsig_binfield::zk_sumcheck::{Char2Mask, ZkSumcheckProof};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::sha256;
use dsig_slab::Layout;
use dsig_slab::intmul::{
    IntMulInstance, IntMulMode, IntMulZkCo, IntMulZkProof, clamp_poly1305_r, poly1305_steps,
};
use dsig_slab::wiring::{Wiring, WiringZk, WiringZkProof};
use dsig_slab::word_ops::{
    ShiftOp, WordAndZkCo, WordAndZkProof, WordSystem, WordSystemComposer, add32_pair_witness,
};
use dsig_slab::zk::{ZkBits, ZkCoProver, ZkOpening, ZkSlabProver, ZkSlabVerifier};

pub mod aead;
pub mod distributed_handshake;
pub mod fe25519;
pub mod http;
pub mod json;
pub mod key_schedule;
pub mod mpc_circuit;
pub mod mpc_ot;
pub mod pqtlsn_bridge;
pub mod provenance;
mod schedule_circuit;
pub mod session;
pub mod threshold_notary;

use aead::{aead_poly1305_data, chacha20_poly1305_encrypt, is_poly1305_r_bit_kept};
use key_schedule::{application_traffic_secret, derive_record_key_and_nonce, traffic_key_and_iv};
use schedule_circuit::{ScheduleLayout, embed_key_schedule, fill_key_schedule, schedule_outputs_match, wire_key_schedule};
pub use http::{
    HTTP11_OK_STATUS_LINE, HttpRequestFraming, HttpResponseFraming, REDACTED_VALUE_BYTE,
    check_http11_request_framing, check_http11_response_framing, check_tls13_http_response,
    redact_tls13_http_request,
};
pub use pqtlsn_bridge::{
    GROUP_MLKEM768, GROUP_MLKEM1024, GROUP_SECP256R1, GROUP_SECP384R1, GROUP_X25519,
    GROUP_X25519_MLKEM768, JORTS_EV80_MAX_HEIGHT, JORTS_EV80_MAX_SIG_LEN, JORTS_EV80_PK_LEN,
    JORTS_EV80_SEAT_HEIGHT, JortsEv80SigningKey, MLDSA44_PK_LEN, MLDSA44_SIG_LEN, MLDSA87_PK_LEN,
    MLDSA87_SIG_LEN, PQTLSN_BRIDGE_DOMAIN, PQTLSN_ENGINE_ASYMMETRIC, PQTLSN_ENGINE_AUTHENTICATED,
    PQTLSN_SOL_ENDORSE_DOMAIN, PQTLSN_SOL_LOCK_DOMAIN, PQTLSN_STATEMENT_MLDSA_CONTEXT,
    PQTLSN_STATEMENT_SHARED_LEN, PqGroupPolicy, PqNamedGroup, PqSeatPin, PqSeatScheme,
    PqTlsnCommittee, PqTlsnDeferredTranscript, PqTlsnNotarySeat, PqTlsnQuorumAttestation,
    PqTlsnReleaseBinding, PqTlsnReleaseToken, PqTlsnSeatEndorsement, PqTlsnSessionExchangeReceipt,
    PqTlsnSessionPolicy, PqTlsnSolEndorsement, PqTlsnWireRelease, PqTlsnWireStatement,
    check_pqtlsn_server_hello_group, jorts_ev80_sig_len, jorts_ev80_verify, pq_seat_key_hash,
    pqtlsn_deferred_response_commitment, pqtlsn_masked_commitment, pqtlsn_merkle_records_commitment,
    pqtlsn_pad_commitment, pqtlsn_release_lock, pqtlsn_sats_commitment, pqtlsn_seat_keys_digest,
    pqtlsn_server_id, pqtlsn_share_root, pqtlsn_transcript_id, pqtlsn_wire_record_bytes,
    prove_pqtlsn_session_exchange, verify_pqtlsn_session_exchange,
};
pub use provenance::{
    Digest50, NotarizedHttpExchangeReceipt, NotarizedOracleReceipt, PROXY_ATTESTATION_DOMAIN,
    PROXY_EXCHANGE_ATTESTATION_DOMAIN, ProxyExchangeAttestation, ProxyProvenancePolicy,
    ProxyTranscriptAttestation, prove_notarized_http_exchange, prove_notarized_oracle_response,
    proxy_exchange_signing_message, proxy_key_hash, proxy_signing_message, record_digest, request_commitment,
    verify_notarized_http_exchange, verify_notarized_oracle_response,
};
pub use json::{JsonKind, JsonPathSegment, JsonValue, extract_json_path};
pub use key_schedule::{
    CertPinPolicy, ServerCertificateEvidence, ServerHandshakeOpening, ServerTrust, Tls13Direction, Tls13KeyBinding,
    WireRecord, open_server_handshake_flight, spki_sha256, verify_server_certificate,
};
pub use session::{
    SESSION_ATTESTATION_DOMAIN, SessionAttestation, SessionExchangeClaim, SessionHttpExchangeReceipt, SessionPolicy,
    SessionRequestOpening, SessionResponseClaim, SessionResponseOpening, SessionResponseReceipt, ThresholdSessionPolicy,
    prove_session_exchange, prove_session_response, verify_session_exchange, verify_session_response,
};
pub use distributed_handshake::{DealerlessHandshake, HandshakeCost, HandshakeTrafficSecrets};
pub use threshold_notary::{
    ExchangeWire, HandshakeSecretDealing, NotaryCommittee, NotaryObservation, NotarySignature, NotaryShare, Reconstruction, ShareRelease,
    SessionExchangeTranscript, THRESHOLD_SESSION_DOMAIN, THRESHOLD_SHARE_DOMAIN, ThresholdNotary,
    ThresholdSessionAttestation, reconstruct_handshake_secret, reshare_handshake_secret, share_commitment,
};

/// Fixed-point 6-decimal USD price scale (`1_000_000 = $1.000000`) aligned with `dreggference` vaults.
pub const PRICE_SCALE: u128 = 1_000_000;

/// RFC 8446 §5.2 TLS 1.3 `ApplicationData` content-type byte (`0x17`).
pub const TLS13_APP_DATA_CONTENT_TYPE: u8 = 0x17;

/// RFC 8446 §5.2 TLS 1.3 legacy record version (`0x0303`).
pub const TLS13_LEGACY_VERSION: [u8; 2] = [0x03, 0x03];

/// Maximum canonical `price_e6` (`10^16 - 1`).
pub const MAX_PRICE_E6: u64 = 9_999_999_999_999_999;

/// Maximum canonical `timestamp` (`10^12 - 1`).
pub const MAX_TIMESTAMP: i64 = 999_999_999_999;

/// Domain tag for native word-spine `ChaCha20-Poly1305` transcripts (`WordAndZkCo` + `IntMulZkCo`).
pub const ZKTLS_WORD_DOMAIN: &[u8] = b"panzk-zktls/word-chacha-poly/v1";

const WORD_STATEMENT_MAGIC: &[u8] = b"panzk-zktls/word-record/v1";
const WORD_RECEIPT_MAGIC: &[u8; 8] = b"PWCP0001";
const WORD_REVEAL_MAGIC: &[u8] = b"panzk-zktls/word-record/reveal/v1";
const WORD_PRINTABLE_MAGIC: &[u8] = b"panzk-zktls/word-record/printable/v1";
const WORD_PROVENANCE_MAGIC: &[u8] = b"panzk-zktls/word-record/provenance/v1";
const WORD_JSON_STRING_MAGIC: &[u8] = b"panzk-zktls/word-record/json-string/v1";
const WORD_KEY_SCHEDULE_MAGIC: &[u8] = b"panzk-zktls/word-record/tls13-key-schedule/v1";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkTlsError {
    InvalidShape(String),
    InvalidQuote(String),
    InvalidStatement(String),
    Witness(String),
    /// The proxy attestation is missing something, is not by the pinned key, or does not cover
    /// the record.
    Provenance(String),
    /// The record is not one whole, unambiguous HTTP/1.1 `200 OK` response.
    Framing(String),
    /// The handshake is not one a record can be bound to, or its server flight does not open.
    Handshake(String),
    /// The response body is not a JSON document carrying the claimed value at the claimed path.
    Json(String),
    Spine(String),
    Serialization(&'static str),
}

/// Construct the canonical 5-byte RFC 8446 §5.2 TLS 1.3 `TLSCiphertext` AAD header
/// `[0x17, 0x03, 0x03, len_hi, len_lo]` where `len = inner_pt_bytes + 16`.
pub fn tls13_record_aad(inner_pt_bytes: usize) -> Result<[u8; 5], ZkTlsError> {
    let record_len = inner_pt_bytes
        .checked_add(16)
        .filter(|&n| n <= u16::MAX as usize)
        .ok_or_else(|| ZkTlsError::InvalidShape("TLS 1.3 record length exceeds u16::MAX".into()))?;
    Ok([
        TLS13_APP_DATA_CONTENT_TYPE,
        TLS13_LEGACY_VERSION[0],
        TLS13_LEGACY_VERSION[1],
        (record_len >> 8) as u8,
        (record_len & 0xFF) as u8,
    ])
}

/// Canonical authenticated oracle price quote `(mint, price_e6, timestamp)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OracleQuote {
    pub mint: [u8; 32],
    pub price_e6: u64,
    pub timestamp: i64,
}

impl OracleQuote {
    pub fn new(mint: [u8; 32], price_e6: u64, timestamp: i64) -> Result<Self, ZkTlsError> {
        let q = Self { mint, price_e6, timestamp };
        q.validate()?;
        Ok(q)
    }

    pub fn validate(&self) -> Result<(), ZkTlsError> {
        if self.price_e6 == 0 || self.price_e6 > MAX_PRICE_E6 {
            return Err(ZkTlsError::InvalidQuote(format!(
                "price_e6 {} must be in 1..={MAX_PRICE_E6}",
                self.price_e6
            )));
        }
        if self.timestamp < 0 || self.timestamp > MAX_TIMESTAMP {
            return Err(ZkTlsError::InvalidQuote(format!(
                "timestamp {} must be in 0..={MAX_TIMESTAMP}",
                self.timestamp
            )));
        }
        Ok(())
    }

    /// Validated `price_e6` feed value (`1_000_000 == $1.000000`, `PRICE_SCALE`).
    pub fn to_vault_price_e6(&self) -> u64 {
        assert!(
            self.price_e6 > 0 && self.price_e6 <= MAX_PRICE_E6 && self.timestamp >= 0,
            "OracleQuote must satisfy price_e6 > 0 and timestamp >= 0"
        );
        self.price_e6
    }

    /// Checked USD valuation of `base_units` using [`PRICE_SCALE`]:
    /// `(base_units * price_e6) / PRICE_SCALE`.
    pub fn checked_quote_value(&self, base_units: u128) -> Option<u128> {
        if self.validate().is_err() {
            return None;
        }
        base_units
            .checked_mul(self.price_e6 as u128)?
            .checked_div(PRICE_SCALE)
    }

    /// Render the canonical JSON payload `{"mint":"<64 lowercase hex>","price_e6":<dec>,"timestamp":<dec>}`.
    pub fn canonical_json(&self) -> Result<Vec<u8>, ZkTlsError> {
        self.validate()?;
        let mut hex_mint = String::with_capacity(64);
        for &b in &self.mint {
            use std::fmt::Write as _;
            let _ = write!(hex_mint, "{b:02x}");
        }
        Ok(format!(
            "{{\"mint\":\"{hex_mint}\",\"price_e6\":{},\"timestamp\":{}}}",
            self.price_e6, self.timestamp
        )
        .into_bytes())
    }
}

// ---------------------------------------------------------------------------
// Exact binary serialization helpers for `WordChaChaPolyReceipt`
// ---------------------------------------------------------------------------

fn write_u32(buf: &mut Vec<u8>, v: usize) {
    let v32 = u32::try_from(v).expect("proof vector length fits in u32");
    buf.extend_from_slice(&v32.to_le_bytes());
}

fn write_ext(buf: &mut Vec<u8>, e: BinExt) {
    buf.extend_from_slice(&e.to_bytes());
}

fn write_ext_slice(buf: &mut Vec<u8>, xs: &[BinExt]) {
    write_u32(buf, xs.len());
    for &x in xs {
        write_ext(buf, x);
    }
}

fn write_zk_sumcheck(buf: &mut Vec<u8>, p: &ZkSumcheckProof) {
    write_ext(buf, p.mask_sum);
    write_u32(buf, p.rounds.len());
    for r in &p.rounds {
        write_ext_slice(buf, r);
    }
    write_ext_slice(buf, &p.mask_evals);
}

fn write_wiring_zk_proof(buf: &mut Vec<u8>, p: &WiringZkProof) {
    write_zk_sumcheck(buf, &p.sumcheck);
    write_ext(buf, p.value);
}

fn write_zk_opening(buf: &mut Vec<u8>, o: &ZkOpening) {
    let bytes = o.to_bytes();
    write_u32(buf, bytes.len());
    buf.extend_from_slice(&bytes);
}

struct ByteReader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> ByteReader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.bytes.len() - self.pos
    }

    fn read_exact<const N: usize>(&mut self) -> Result<[u8; N], ZkTlsError> {
        if self.remaining() < N {
            return Err(ZkTlsError::Serialization("unexpected EOF in receipt"));
        }
        let out: [u8; N] = self.bytes[self.pos..self.pos + N].try_into().unwrap();
        self.pos += N;
        Ok(out)
    }

    fn read_slice(&mut self, n: usize) -> Result<&'a [u8], ZkTlsError> {
        if self.remaining() < n {
            return Err(ZkTlsError::Serialization("unexpected EOF in receipt"));
        }
        let out = &self.bytes[self.pos..self.pos + n];
        self.pos += n;
        Ok(out)
    }

    fn read_len(&mut self, min_elem_bytes: usize) -> Result<usize, ZkTlsError> {
        let n = u32::from_le_bytes(self.read_exact::<4>()?) as usize;
        let needed = n
            .checked_mul(min_elem_bytes)
            .ok_or(ZkTlsError::Serialization("length overflow in receipt"))?;
        if needed > self.remaining() {
            return Err(ZkTlsError::Serialization("length exceeds remaining receipt bytes"));
        }
        Ok(n)
    }

    fn read_ext(&mut self) -> Result<BinExt, ZkTlsError> {
        Ok(BinExt::from_bytes(&self.read_exact::<BIN_EXT_BYTES>()?))
    }

    fn read_ext_vec(&mut self) -> Result<Vec<BinExt>, ZkTlsError> {
        let n = self.read_len(BIN_EXT_BYTES)?;
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            out.push(self.read_ext()?);
        }
        Ok(out)
    }
}

fn read_zk_sumcheck(r: &mut ByteReader<'_>) -> Result<ZkSumcheckProof, ZkTlsError> {
    let mask_sum = r.read_ext()?;
    let n_rounds = r.read_len(4)?;
    let mut rounds = Vec::with_capacity(n_rounds);
    for _ in 0..n_rounds {
        rounds.push(r.read_ext_vec()?);
    }
    let mask_evals = r.read_ext_vec()?;
    Ok(ZkSumcheckProof { mask_sum, rounds, mask_evals })
}

fn read_wiring_zk_proof(r: &mut ByteReader<'_>) -> Result<WiringZkProof, ZkTlsError> {
    let sumcheck = read_zk_sumcheck(r)?;
    let value = r.read_ext()?;
    Ok(WiringZkProof { sumcheck, value })
}

fn read_zk_opening(r: &mut ByteReader<'_>) -> Result<ZkOpening, ZkTlsError> {
    let len = r.read_len(1)?;
    let slice = r.read_slice(len)?;
    ZkOpening::from_bytes(slice)
        .ok_or(ZkTlsError::Serialization("invalid ZkOpening bytes in receipt"))
}

// ---------------------------------------------------------------------------
// Native Word-Spine ChaCha20-Poly1305 (`WordAndZkCo` + `IntMulZkCo` + `WiringZk`)
// ---------------------------------------------------------------------------

const CHACHA_CONST_0: u64 = 0x6170_7865u64 | (0x3320_646eu64 << 32);
const CHACHA_CONST_1: u64 = 0x7962_2d32u64 | (0x6b20_6574u64 << 32);
const INTMUL_OFF_A: usize = 0;
const INTMUL_OFF_B: usize = 130;
const INTMUL_OFF_C: usize = 260;
const INTMUL_BASE_PROD_VARS: usize = 8;
const INTMUL_MUL_PROD_VARS: usize = 9;

/// Lean-emitted RFC 8439 ChaCha20 block-0 OTK CSR `WPRG` v1 (`PanZk.ZkTls.ChaChaPolyEmit.chacha20OtkProg`).
pub const CHACHA20_OTK_WPROG: &[u8] = include_bytes!("../artifacts/chacha20_otk.wprog");
pub const CHACHA20_OTK_SHA256: &str = "563612df0366692a9f2520486711429d58c99a246a75227b99b70e05e756a557";

/// Lean-emitted RFC 8439 ChaCha20 encryption block CSR `WPRG` v1 (`PanZk.ZkTls.ChaChaPolyEmit.chacha20EncBlockProg`).
pub const CHACHA20_ENC_BLOCK_WPROG: &[u8] = include_bytes!("../artifacts/chacha20_enc_block.wprog");
pub const CHACHA20_ENC_BLOCK_SHA256: &str = "06b20958f5a67748c6aeac727fd251bdea270e2ffe63a659321668ee732f3db6";

/// Lean-emitted Poly1305 step-0 reduction CSR `WPRG` v1 (`PanZk.ZkTls.ChaChaPolyEmit.poly1305Step0Prog`).
pub const POLY1305_STEP0_WPROG: &[u8] = include_bytes!("../artifacts/poly1305_step0.wprog");
pub const POLY1305_STEP0_SHA256: &str = "3f35200daf846e1afa02955c5b8c11dcf2edf2d69434e038a583da4c7d061e2b";

/// Lean-emitted Poly1305 data-independent step CSR `WPRG` v1 (`PanZk.ZkTls.ChaChaPolyEmit.poly1305StepProg`).
pub const POLY1305_STEP_WPROG: &[u8] = include_bytes!("../artifacts/poly1305_step.wprog");
pub const POLY1305_STEP_SHA256: &str = "6b5b80efc8578f8ad7265dedec17988cca5578ad77450289e8019e2986310557";

/// Lean-emitted Poly1305 canonical finalization + tag CSR `WPRG` v1 (`PanZk.ZkTls.ChaChaPolyEmit.poly1305FinalizeProg`).
pub const POLY1305_FINALIZE_WPROG: &[u8] = include_bytes!("../artifacts/poly1305_finalize.wprog");
pub const POLY1305_FINALIZE_SHA256: &str = "1f8077e5c61b94e549ec88b241fa0bfe4b78a0b43cbd721dfaa9fec65db68e31";

/// Lean-emitted printable-ASCII hidden request-header value byte (`0x20..=0x7e`).
pub const HTTP11_HEADER_VALUE_BYTE_WPROG: &[u8] = include_bytes!("../artifacts/http11_header_value_byte.wprog");
pub const HTTP11_HEADER_VALUE_BYTE_SHA256: &str = "20e56cfecc4aa2a9cef7bc222c52b011dd5b61f61f79cd2eb108b6309514c08e";

/// Lean-emitted SHA-256 compression (`PanZk.ZkTls.HkdfSha256Emit.sha256CompressProg`).
pub const SHA256_COMPRESS_WPROG: &[u8] = include_bytes!("../artifacts/sha256_compress.wprog");
pub const SHA256_COMPRESS_SHA256: &str = "d3b849958ce3d75ab61b3032d3240234a3963d6f2776899d60e1645fa95bab23";

/// Lean-emitted three-word XOR (`PanZk.ZkTls.HkdfSha256Emit.xor3Prog`).
pub const XOR3_WPROG: &[u8] = include_bytes!("../artifacts/xor3.wprog");
pub const XOR3_SHA256: &str = "2e795036813a7a94242b193d80ea0a381915284cf012587008a40d1c401a8b60";

/// Lean-emitted hidden JSON string byte, not a control byte, `"` or `\`
/// (`PanZk.ZkTls.JsonStringByteEmit.jsonStringByteProg`).
pub const JSON_STRING_BYTE_WPROG: &[u8] = include_bytes!("../artifacts/json_string_byte.wprog");
pub const JSON_STRING_BYTE_SHA256: &str = "617fcbbd8f877dec1d9c8d8686cd0f40e22c8eebf2f2aa0e9c4a7ab6610737bb";

fn sha256_hex(bytes: &[u8]) -> String {
    sha256(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

fn load_pinned_wprg(bytes: &[u8], expected_sha256: &str, expected_words: usize, expected_rows: usize, label: &str) -> WordSystem {
    assert_eq!(
        sha256_hex(bytes),
        expected_sha256,
        "pinned Lean WPRG artifact '{label}' SHA-256 mismatch"
    );
    let sys = WordSystem::from_bytes(bytes)
        .unwrap_or_else(|e| panic!("pinned Lean WPRG artifact '{label}' failed decode: {e:?}"));
    assert_eq!(sys.word_count, expected_words, "pinned Lean WPRG '{label}' word_count mismatch");
    assert_eq!(sys.num_rows(), expected_rows, "pinned Lean WPRG '{label}' row count mismatch");
    sys
}

struct PinnedChaChaPolyGadgets {
    chacha20_otk: WordSystem,
    chacha20_enc_block: WordSystem,
    poly1305_step0: WordSystem,
    poly1305_step: WordSystem,
    poly1305_finalize: WordSystem,
    http11_header_value_byte: WordSystem,
    sha256_compress: WordSystem,
    xor3: WordSystem,
    json_string_byte: WordSystem,
}

fn pinned_chacha_poly_gadgets() -> &'static PinnedChaChaPolyGadgets {
    static GADGETS: OnceLock<PinnedChaChaPolyGadgets> = OnceLock::new();
    GADGETS.get_or_init(|| PinnedChaChaPolyGadgets {
        chacha20_otk: load_pinned_wprg(CHACHA20_OTK_WPROG, CHACHA20_OTK_SHA256, 170, 164, "chacha20_otk"),
        chacha20_enc_block: load_pinned_wprg(
            CHACHA20_ENC_BLOCK_WPROG,
            CHACHA20_ENC_BLOCK_SHA256,
            182,
            168,
            "chacha20_enc_block",
        ),
        poly1305_step0: load_pinned_wprg(POLY1305_STEP0_WPROG, POLY1305_STEP0_SHA256, 15, 14, "poly1305_step0"),
        poly1305_step: load_pinned_wprg(POLY1305_STEP_WPROG, POLY1305_STEP_SHA256, 29, 25, "poly1305_step"),
        poly1305_finalize: load_pinned_wprg(
            POLY1305_FINALIZE_WPROG,
            POLY1305_FINALIZE_SHA256,
            13,
            10,
            "poly1305_finalize",
        ),
        http11_header_value_byte: load_pinned_wprg(
            HTTP11_HEADER_VALUE_BYTE_WPROG,
            HTTP11_HEADER_VALUE_BYTE_SHA256,
            16,
            18,
            "http11_header_value_byte",
        ),
        sha256_compress: load_pinned_wprg(
            SHA256_COMPRESS_WPROG,
            SHA256_COMPRESS_SHA256,
            schedule_circuit::COMPRESS_WORDS,
            schedule_circuit::COMPRESS_ROWS,
            "sha256_compress",
        ),
        xor3: load_pinned_wprg(XOR3_WPROG, XOR3_SHA256, 3, 1, "xor3"),
        json_string_byte: load_pinned_wprg(JSON_STRING_BYTE_WPROG, JSON_STRING_BYTE_SHA256, 24, 27, "json_string_byte"),
    })
}

/// Post-quantum zero-knowledge native word-spine receipt for an RFC 8439 / TLS 1.3
/// `ChaCha20-Poly1305` record, composing:
/// * [`WordAndZkCo`]: 64-bit word-level ChaCha20 (176 rows/block) + Poly1305 `mod (2^130 - 5)`
///   additions, quotient reduction, canonical `< 2^130 - 5` check, and final `(acc + s) mod 2^128`
///   tag addition;
/// * [`IntMulZkCo`] (`IntMulMode::FixedBase`): `GF(2^320)^*` 130×130-bit unsigned integer
///   multiplication (1 `IntMul130` per 16-byte Poly1305 block, sharing one clamped `r`);
/// * [`WiringZk`]: pinning public `nonce`, `aad`, `ct`, `tag` and wiring ChaCha20 block-0 OTK
///   `(r, s)` into Poly1305 — ALL inside ONE unified `ZkSpine` ([`BinZkProfile::Everyday80`] or
///   [`BinZkProfile::Standard128`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordChaChaPolyReceipt {
    pub word_proof: WordAndZkProof,
    pub intmul_proof: IntMulZkProof,
    pub wiring_proof: WiringZkProof,
    pub opening: ZkOpening,
}

impl WordChaChaPolyReceipt {
    /// Security profile embedded in this receipt's [`ZkOpening`].
    pub fn profile(&self) -> BinZkProfile {
        self.opening.profile()
    }

    pub fn byte_len(&self) -> usize {
        self.word_proof.byte_len()
            + self.intmul_proof.byte_len()
            + self.wiring_proof.byte_len()
            + self.opening.byte_len()
    }

    /// Serialize this word-spine receipt into canonical length-prefixed binary bytes.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut buf = Vec::with_capacity(self.byte_len() + 256);
        buf.extend_from_slice(WORD_RECEIPT_MAGIC);
        write_word_and_zk_proof(&mut buf, &self.word_proof);
        write_intmul_zk_proof(&mut buf, &self.intmul_proof);
        write_wiring_zk_proof(&mut buf, &self.wiring_proof);
        write_zk_opening(&mut buf, &self.opening);
        buf
    }

    /// Deserialize a [`WordChaChaPolyReceipt`] from canonical bytes, rejecting invalid magic,
    /// truncation, OOM length prefixes, corrupted [`ZkOpening`] / profile metadata, or trailing
    /// bytes.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, ZkTlsError> {
        let mut r = ByteReader::new(bytes);
        let magic = r.read_exact::<8>()?;
        if &magic != WORD_RECEIPT_MAGIC {
            return Err(ZkTlsError::Serialization("invalid WordChaChaPolyReceipt magic"));
        }
        let word_proof = read_word_and_zk_proof(&mut r)?;
        let intmul_proof = read_intmul_zk_proof(&mut r)?;
        let wiring_proof = read_wiring_zk_proof(&mut r)?;
        let opening = read_zk_opening(&mut r)?;
        if r.remaining() != 0 {
            return Err(ZkTlsError::Serialization("trailing bytes after WordChaChaPolyReceipt"));
        }
        Ok(Self { word_proof, intmul_proof, wiring_proof, opening })
    }
}

fn write_word_and_zk_proof(buf: &mut Vec<u8>, p: &WordAndZkProof) {
    write_zk_sumcheck(buf, &p.outer);
    for &f in &p.finals {
        write_ext(buf, f);
    }
    write_zk_sumcheck(buf, &p.inner);
    write_ext(buf, p.seg_val);
}

fn read_word_and_zk_proof(r: &mut ByteReader<'_>) -> Result<WordAndZkProof, ZkTlsError> {
    let outer = read_zk_sumcheck(r)?;
    let finals = [r.read_ext()?, r.read_ext()?, r.read_ext()?];
    let inner = read_zk_sumcheck(r)?;
    let seg_val = r.read_ext()?;
    Ok(WordAndZkProof { outer, finals, inner, seg_val })
}

fn intmul_proof_template() -> &'static IntMulZkProof {
    static TEMPLATE: OnceLock<IntMulZkProof> = OnceLock::new();
    TEMPLATE.get_or_init(|| {
        let mode = IntMulMode::FixedBase { log_n: 2 };
        let layout = Layout::new(&[("t", mode.segment_vars())]).expect("template layout");
        let co = IntMulZkCo::new(&layout, "t", mode).expect("template IntMulZkCo");
        let insts = vec![IntMulInstance::from_ab([0, 0, 0], [0, 0, 0]); 4];
        let mut rng = XofRng::from_seed([0x5A; 32]);
        let mut data = vec![0u64; layout.words()];
        co.fill(&layout, &insts, &mut data, &mut rng);
        let degrees = ZkCoProver::mask_degrees(&co, &layout);
        let masks: Vec<Char2Mask> = degrees
            .iter()
            .map(|d| Char2Mask::random(d, || BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))))
            .collect();
        let bits = ZkBits::new(&layout, &data, &[]);
        let mut t = BinTranscript::new(b"panzk-zktls/intmul-codec-template/v1");
        let (proof, _, _) = co
            .prove_zk(&bits, &masks, &mut rng, &mut t)
            .expect("deterministic IntMulZkProof template");
        proof
    })
}

fn write_intmul_zk_proof(buf: &mut Vec<u8>, p: &IntMulZkProof) {
    let write_gkr = |buf: &mut Vec<u8>, layers_len: usize, mut write_layers: Box<dyn FnMut(&mut Vec<u8>) + '_>| {
        write_u32(buf, layers_len);
        write_layers(buf);
    };
    write_gkr(
        buf,
        p.base_gkr.layers.len(),
        Box::new(|buf| {
            for layer in &p.base_gkr.layers {
                write_zk_sumcheck(buf, &layer.sumcheck);
                write_ext(buf, layer.children[0]);
                write_ext(buf, layer.children[1]);
                match layer.prev_lde {
                    None => buf.push(0),
                    Some(v) => {
                        buf.push(1);
                        write_ext(buf, v);
                    }
                }
            }
        }),
    );
    for &e in &p.base_lde_splits {
        write_ext(buf, e);
    }
    write_gkr(
        buf,
        p.mul_gkr.layers.len(),
        Box::new(|buf| {
            for layer in &p.mul_gkr.layers {
                write_zk_sumcheck(buf, &layer.sumcheck);
                write_ext(buf, layer.children[0]);
                write_ext(buf, layer.children[1]);
                match layer.prev_lde {
                    None => buf.push(0),
                    Some(v) => {
                        buf.push(1);
                        write_ext(buf, v);
                    }
                }
            }
        }),
    );
    for &e in &p.mul_lde_splits {
        write_ext(buf, e);
    }
    write_ext(buf, p.q_hat);
    write_zk_sumcheck(buf, &p.bilin);
    write_ext(buf, p.bilin_finals[0]);
    write_ext(buf, p.bilin_finals[1]);
    write_zk_sumcheck(buf, &p.linear);
    write_ext(buf, p.seg_val);
    write_ext(buf, p.last_ldes[0]);
    write_ext(buf, p.last_ldes[1]);
}

fn read_intmul_zk_proof(r: &mut ByteReader<'_>) -> Result<IntMulZkProof, ZkTlsError> {
    let tmpl = intmul_proof_template();
    let mut base_gkr = tmpl.base_gkr.clone();
    base_gkr.layers.clear();
    let n_base = r.read_len(4)?;
    if n_base > 32 {
        return Err(ZkTlsError::Serialization("base_gkr layer count out of range"));
    }
    for _ in 0..n_base {
        let mut layer = tmpl.base_gkr.layers[0].clone();
        layer.sumcheck = read_zk_sumcheck(r)?;
        layer.children = [r.read_ext()?, r.read_ext()?];
        layer.prev_lde = match r.read_exact::<1>()?[0] {
            0 => None,
            1 => Some(r.read_ext()?),
            _ => return Err(ZkTlsError::Serialization("invalid prev_lde tag in base_gkr")),
        };
        base_gkr.layers.push(layer);
    }
    let mut base_lde_splits = [BinExt::ZERO; INTMUL_BASE_PROD_VARS];
    for slot in &mut base_lde_splits {
        *slot = r.read_ext()?;
    }

    let mut mul_gkr = tmpl.mul_gkr.clone();
    mul_gkr.layers.clear();
    let n_mul = r.read_len(4)?;
    if n_mul > 32 {
        return Err(ZkTlsError::Serialization("mul_gkr layer count out of range"));
    }
    for _ in 0..n_mul {
        let mut layer = tmpl.mul_gkr.layers[0].clone();
        layer.sumcheck = read_zk_sumcheck(r)?;
        layer.children = [r.read_ext()?, r.read_ext()?];
        layer.prev_lde = match r.read_exact::<1>()?[0] {
            0 => None,
            1 => Some(r.read_ext()?),
            _ => return Err(ZkTlsError::Serialization("invalid prev_lde tag in mul_gkr")),
        };
        mul_gkr.layers.push(layer);
    }
    let mut mul_lde_splits = [BinExt::ZERO; INTMUL_MUL_PROD_VARS];
    for slot in &mut mul_lde_splits {
        *slot = r.read_ext()?;
    }

    let q_hat = r.read_ext()?;
    let bilin = read_zk_sumcheck(r)?;
    let bilin_finals = [r.read_ext()?, r.read_ext()?];
    let linear = read_zk_sumcheck(r)?;
    let seg_val = r.read_ext()?;
    let last_ldes = [r.read_ext()?, r.read_ext()?];

    Ok(IntMulZkProof {
        base_gkr,
        base_lde_splits,
        mul_gkr,
        mul_lde_splits,
        q_hat,
        bilin,
        bilin_finals,
        linear,
        seg_val,
        last_ldes,
    })
}

fn add64_witness(a: u64, b: u64, cin_bit: bool) -> (u64, u64) {
    let sum = a.wrapping_add(b).wrapping_add(cin_bit as u64);
    let cin = a ^ b ^ sum;
    let carry = ((a ^ cin) & (b ^ cin)) ^ cin;
    (sum, carry)
}

struct EncBlockLayout {
    ctr_nonce0: usize,
    pt_words: [usize; 8],
    ct_words: [usize; 8],
    intermediates: Vec<usize>,
}

struct PolyStepPreAdd {
    blk_words: [usize; 2],
    blk_pinned: bool,
    blk: [u64; 2],
    sc: usize,
    pc0: usize,
    ac0: usize,
    pc1: usize,
    ac1: usize,
    ac1_bit: usize,
    sum: [usize; 3],
}

struct PolyStepLayout {
    pre: Option<PolyStepPreAdd>,
    p: [usize; 4],
    q: [usize; 2],
    fq: [usize; 2],
    fqc0: usize,
    an: [usize; 3],
    pc: [usize; 3],
}

struct PrintableByteLayout {
    byte_idx: usize,
    words: [usize; 16],
}

/// One hidden JSON string byte: its plaintext index and the gadget's words, bits first.
struct JsonStringByteLayout {
    byte_idx: usize,
    words: [usize; 24],
}

struct WordChaChaPolyLayout {
    key: [usize; 4],
    nonce_w: [usize; 2],
    otk_intermediates: Vec<usize>,
    otk: [usize; 4],
    enc_blocks: Vec<EncBlockLayout>,
    printable_bytes: Vec<PrintableByteLayout>,
    json_bytes: Vec<JsonStringByteLayout>,
    schedule: Option<ScheduleLayout>,
    mac_data: Vec<u8>,
    poly_steps: Vec<PolyStepLayout>,
    canon_u: [usize; 3],
    canon_uc: [usize; 2],
    tag_words: [usize; 2],
    tag_tc0: usize,
}

fn eval_chacha20_rounds(init: [u64; 8]) -> ([u64; 8], Vec<u64>) {
    let mut intermediates = Vec::with_capacity(160);
    let mut st = init;
    let qr_eval = |a: &mut u64, b: &mut u64, c: &mut u64, d: &mut u64, out: &mut Vec<u64>| {
        *a = add32_pair_witness(*a, *b).0;
        out.push(*a);
        *d = ShiftOp::Rotr32(16).apply(*d ^ *a);

        *c = add32_pair_witness(*c, *d).0;
        out.push(*c);
        *b = ShiftOp::Rotr32(20).apply(*b ^ *c);

        *a = add32_pair_witness(*a, *b).0;
        out.push(*a);
        *d = ShiftOp::Rotr32(24).apply(*d ^ *a);

        *c = add32_pair_witness(*c, *d).0;
        out.push(*c);
        *b = ShiftOp::Rotr32(25).apply(*b ^ *c);
    };
    let rot_left1 = |x0: u64, x1: u64| -> (u64, u64) { ((x0 >> 32) | (x1 << 32), (x1 >> 32) | (x0 << 32)) };
    let rot_right1 = |x0: u64, x1: u64| -> (u64, u64) { ((x1 >> 32) | (x0 << 32), (x0 >> 32) | (x1 << 32)) };

    for _ in 0..10 {
        let [mut r00, mut r01, mut r10, mut r11, mut r20, mut r21, mut r30, mut r31] = st;
        qr_eval(&mut r00, &mut r10, &mut r20, &mut r30, &mut intermediates);
        qr_eval(&mut r01, &mut r11, &mut r21, &mut r31, &mut intermediates);

        let (mut d10, mut d11) = rot_left1(r10, r11);
        let (mut d20, mut d21) = (r21, r20);
        let (mut d30, mut d31) = rot_right1(r30, r31);

        qr_eval(&mut r00, &mut d10, &mut d20, &mut d30, &mut intermediates);
        qr_eval(&mut r01, &mut d11, &mut d21, &mut d31, &mut intermediates);

        let (u10, u11) = rot_right1(d10, d11);
        let (u20, u21) = (d21, d20);
        let (u30, u31) = rot_left1(d30, d31);
        st = [r00, r01, u10, u11, u20, u21, u30, u31];
    }
    (st, intermediates)
}

fn build_word_chacha_poly_system(
    aad: &[u8],
    ct: &[u8],
    printable: &[Range<usize>],
    json_hidden: &[Range<usize>],
    binding: Option<&Tls13KeyBinding>,
) -> (WordSystem, WordChaChaPolyLayout) {
    let g = pinned_chacha_poly_gadgets();
    let mut comp = WordSystemComposer::empty();

    let key = comp.alloc_words::<4>();
    let nonce_w = comp.alloc_words::<2>();

    // Block 0 (`counter = 0`): Lean-emitted `chacha20_otk.wprog` generates `r_raw || s` in `otk[0..4]`.
    let otk_intermediates = comp.alloc_vec(160);
    let otk = comp.alloc_words::<4>();
    let mut otk_map = Vec::with_capacity(170);
    otk_map.extend_from_slice(&key);
    otk_map.extend_from_slice(&nonce_w);
    otk_map.extend_from_slice(&otk_intermediates);
    otk_map.extend_from_slice(&otk);
    comp.embed(&g.chacha20_otk, &otk_map).expect("embed chacha20_otk");

    // Encryption blocks `1..=n_enc`: Lean-emitted `chacha20_enc_block.wprog` per 64-byte chunk.
    let n_enc = ct.len().div_ceil(64);
    let mut enc_blocks = Vec::with_capacity(n_enc);
    for _ in 0..n_enc {
        let ctr_nonce0 = comp.alloc_word();
        let intermediates = comp.alloc_vec(160);
        let pt_words = comp.alloc_words::<8>();
        let ct_words = comp.alloc_words::<8>();
        let mut enc_map = Vec::with_capacity(182);
        enc_map.extend_from_slice(&key);
        enc_map.push(ctr_nonce0);
        enc_map.push(nonce_w[1]);
        enc_map.extend_from_slice(&intermediates);
        enc_map.extend_from_slice(&pt_words);
        enc_map.extend_from_slice(&ct_words);
        comp.embed(&g.chacha20_enc_block, &enc_map).expect("embed chacha20_enc_block");
        enc_blocks.push(EncBlockLayout { ctr_nonce0, pt_words, ct_words, intermediates });
    }

    // Hidden request-header value bytes are still constrained: the Lean-emitted Boolean gadget
    // proves 0x20..=0x7e for every byte without revealing it.
    let printable_count = printable.iter().map(|r| r.len()).sum();
    let mut printable_bytes = Vec::with_capacity(printable_count);
    for range in printable {
        for byte_idx in range.clone() {
            let words = comp.alloc_words::<16>();
            comp.embed(&g.http11_header_value_byte, &words).expect("embed printable header byte");
            printable_bytes.push(PrintableByteLayout { byte_idx, words });
        }
    }

    // Hidden JSON string bytes: the Lean-emitted gadget excludes control bytes, `"` and `\`.
    let mut json_bytes = Vec::with_capacity(json_hidden.iter().map(|r| r.len()).sum());
    for range in json_hidden {
        for byte_idx in range.clone() {
            let words = comp.alloc_words::<24>();
            comp.embed(&g.json_string_byte, &words).expect("embed hidden JSON string byte");
            json_bytes.push(JsonStringByteLayout { byte_idx, words });
        }
    }

    // A record bound to its handshake derives the key, the nonce and every block counter from
    // the hidden handshake secret instead of taking them from the prover.
    let schedule = binding.map(|binding| {
        let block_counters: Vec<usize> = enc_blocks.iter().map(|blk| blk.ctr_nonce0).collect();
        embed_key_schedule(&mut comp, &g.sha256_compress, &g.xor3, binding, &nonce_w, &block_counters)
    });

    // Poly1305 steps over `mac_data = pad16(aad) || pad16(ct) || len(aad) || len(ct)`.
    let (mac_data, ct_offset) = aead_poly1305_data(aad, ct);
    let n_poly = mac_data.len() / 16;
    let mut poly_steps = Vec::with_capacity(n_poly);
    let mut prev_an: Option<[usize; 3]> = None;

    for step_idx in 0..n_poly {
        let step_byte = 16 * step_idx;
        let chunk = &mac_data[step_byte..step_byte + 16];
        let blk = [
            u64::from_le_bytes(chunk[0..8].try_into().unwrap()),
            u64::from_le_bytes(chunk[8..16].try_into().unwrap()),
        ];

        let (pre, p, q, fq, fqc0, an, pc) = if let Some(acc) = prev_an {
            // Reuse `ct_words` directly for full 16-byte aligned ciphertext blocks; otherwise allocate
            // and pin the public `mac_data` chunk words via `Wiring::fix_word`.
            let (blk_words, blk_pinned) =
                if step_byte >= ct_offset && step_byte + 16 <= ct_offset + ct.len() {
                    let ct_rel = step_byte - ct_offset;
                    let enc_blk = ct_rel / 64;
                    let w_in_blk = (ct_rel % 64) / 8;
                    (
                        [enc_blocks[enc_blk].ct_words[w_in_blk], enc_blocks[enc_blk].ct_words[w_in_blk + 1]],
                        false,
                    )
                } else {
                    (comp.alloc_words::<2>(), true)
                };
            let sc = comp.alloc_word();
            let pc0 = comp.alloc_word();
            let ac0 = comp.alloc_word();
            let pc1 = comp.alloc_word();
            let ac1 = comp.alloc_word();
            let ac1_bit = comp.alloc_word();
            let sum = comp.alloc_words::<3>();
            let p = comp.alloc_words::<4>();
            let q = comp.alloc_words::<2>();
            let fq = comp.alloc_words::<2>();
            let fqc0 = comp.alloc_word();
            let an = comp.alloc_words::<3>();
            let pc = comp.alloc_words::<3>();
            let step_map: [usize; 29] = [
                acc[0], acc[1], acc[2],
                blk_words[0], blk_words[1],
                sc, pc0, ac0, pc1, ac1, ac1_bit,
                sum[0], sum[1], sum[2],
                p[0], p[1], p[2], p[3],
                q[0], q[1],
                fq[0], fq[1], fqc0,
                an[0], an[1], an[2],
                pc[0], pc[1], pc[2],
            ];
            comp.embed(&g.poly1305_step, &step_map).expect("embed poly1305_step");
            (
                Some(PolyStepPreAdd { blk_words, blk_pinned, blk, sc, pc0, ac0, pc1, ac1, ac1_bit, sum }),
                p,
                q,
                fq,
                fqc0,
                an,
                pc,
            )
        } else {
            // Step 0 (`acc_0 = 0`): Lean-emitted `poly1305_step0.wprog`.
            let p = comp.alloc_words::<4>();
            let q = comp.alloc_words::<2>();
            let fq = comp.alloc_words::<2>();
            let fqc0 = comp.alloc_word();
            let an = comp.alloc_words::<3>();
            let pc = comp.alloc_words::<3>();
            let step0_map: [usize; 15] = [
                p[0], p[1], p[2], p[3],
                q[0], q[1],
                fq[0], fq[1], fqc0,
                an[0], an[1], an[2],
                pc[0], pc[1], pc[2],
            ];
            comp.embed(&g.poly1305_step0, &step0_map).expect("embed poly1305_step0");
            (None, p, q, fq, fqc0, an, pc)
        };

        prev_an = Some(an);
        poly_steps.push(PolyStepLayout { pre, p, q, fq, fqc0, an, pc });
    }

    // Final canonical check (`af < 2^130 - 5`) and tag addition (`tag = (af + s) mod 2^128`):
    // Lean-emitted `poly1305_finalize.wprog`.
    let af = prev_an.expect("at least one Poly1305 step");
    let canon_u = comp.alloc_words::<3>();
    let canon_uc = comp.alloc_words::<2>();
    let tag_words = comp.alloc_words::<2>();
    let tag_tc0 = comp.alloc_word();
    let fin_map: [usize; 13] = [
        af[0], af[1], af[2],
        otk[2], otk[3],
        canon_u[0], canon_u[1], canon_u[2],
        canon_uc[0], canon_uc[1],
        tag_words[0], tag_words[1],
        tag_tc0,
    ];
    comp.embed(&g.poly1305_finalize, &fin_map).expect("embed poly1305_finalize");

    let sys = comp.finish().expect("composed word ChaCha20-Poly1305 system valid");
    let layout = WordChaChaPolyLayout {
        key,
        nonce_w,
        otk_intermediates,
        otk,
        enc_blocks,
        printable_bytes,
        json_bytes,
        schedule,
        mac_data,
        poly_steps,
        canon_u,
        canon_uc,
        tag_words,
        tag_tc0,
    };
    (sys, layout)
}

fn build_word_chacha_poly_wiring(
    spine_layout: &Layout,
    word_co: &WordAndZkCo<'_>,
    intmul_co: &IntMulZkCo,
    wlayout: &WordChaChaPolyLayout,
    nonce: Option<&[u8; 12]>,
    ct: &[u8],
    tag: &[u8; 16],
    reveals: &[(usize, &[u8])],
) -> Wiring {
    let mut w = Wiring::default();

    // 1. Public nonce (`nonce_w[0] = (0u32, nonce[0])`, `nonce_w[1] = (nonce[1], nonce[2])`)
    //    and per-encryption-block counter words `ctr_nonce0 = (counter, nonce[0])`.
    //    A record bound to its handshake has no public nonce: the key schedule's wiring derives
    //    the same words from the hidden write IV and the public sequence number.
    match (nonce, &wlayout.schedule) {
        (Some(nonce), None) => {
            let n0 = u32::from_le_bytes(nonce[0..4].try_into().unwrap()) as u64;
            let n1 = u32::from_le_bytes(nonce[4..8].try_into().unwrap()) as u64;
            let n2 = u32::from_le_bytes(nonce[8..12].try_into().unwrap()) as u64;
            w.fix_word(word_co.bit_position(spine_layout, wlayout.nonce_w[0], 0), n0 << 32, 64);
            w.fix_word(word_co.bit_position(spine_layout, wlayout.nonce_w[1], 0), n1 | (n2 << 32), 64);
            for (blk_idx, enc_blk) in wlayout.enc_blocks.iter().enumerate() {
                let counter = (blk_idx + 1) as u32 as u64;
                w.fix_word(word_co.bit_position(spine_layout, enc_blk.ctr_nonce0, 0), counter | (n0 << 32), 64);
            }
        }
        (None, Some(schedule)) => {
            wire_key_schedule(&mut w, spine_layout, word_co, schedule, &wlayout.key, &wlayout.nonce_w);
        }
        _ => unreachable!("a record has a public nonce exactly when it has no key schedule"),
    }

    // 2. Public ciphertext bytes on ChaCha20 encryption blocks `1..=n_enc`.
    for (byte_idx, &cb) in ct.iter().enumerate() {
        let blk_idx = byte_idx / 64;
        let in_blk = byte_idx % 64;
        let word_idx = wlayout.enc_blocks[blk_idx].ct_words[in_blk / 8];
        w.fix_word(word_co.bit_position(spine_layout, word_idx, 8 * (in_blk % 8)), cb as u64, 8);
    }

    // 2b. Publicly revealed plaintext bytes `pt[offset..offset + slice.len()]`, pinned on the
    //     same encryption blocks' plaintext words. The caller has checked the ranges.
    for &(offset, slice) in reveals {
        for (i, &pb) in slice.iter().enumerate() {
            let byte_idx = offset + i;
            let in_blk = byte_idx % 64;
            let word_idx = wlayout.enc_blocks[byte_idx / 64].pt_words[in_blk / 8];
            w.fix_word(word_co.bit_position(spine_layout, word_idx, 8 * (in_blk % 8)), pb as u64, 8);
        }
    }

    // 2c. Wire each hidden printable byte's eight Boolean witnesses to the corresponding secret
    //     plaintext bits. The gadget constrains those witnesses to 0/1; no value bit is fixed public.
    for printable in &wlayout.printable_bytes {
        let in_blk = printable.byte_idx % 64;
        let pt_word = wlayout.enc_blocks[printable.byte_idx / 64].pt_words[in_blk / 8];
        for bit in 0..8 {
            let src = word_co.bit_position(spine_layout, pt_word, 8 * (in_blk % 8) + bit);
            let dst = word_co.bit_position(spine_layout, printable.words[bit], 0);
            w.equal(src, dst);
        }
    }

    // 2d. The same for each hidden JSON string byte and its gadget.
    for class in &wlayout.json_bytes {
        let in_blk = class.byte_idx % 64;
        let pt_word = wlayout.enc_blocks[class.byte_idx / 64].pt_words[in_blk / 8];
        for bit in 0..8 {
            let src = word_co.bit_position(spine_layout, pt_word, 8 * (in_blk % 8) + bit);
            let dst = word_co.bit_position(spine_layout, class.words[bit], 0);
            w.equal(src, dst);
        }
    }

    // 3. Wire ChaCha20 block-0 OTK `r_raw` (`otk[0..2]`) into clamped `IntMulZkCo` fixed base `a[0]`.
    for j in 0..128 {
        let dst = intmul_co.bit_position(spine_layout, 0, INTMUL_OFF_A, j);
        if is_poly1305_r_bit_kept(j) {
            let src = word_co.bit_position(spine_layout, wlayout.otk[j / 64], j % 64);
            w.equal(src, dst);
        } else {
            w.fix(dst, false);
        }
    }
    w.fix(intmul_co.bit_position(spine_layout, 0, INTMUL_OFF_A, 128), false);
    w.fix(intmul_co.bit_position(spine_layout, 0, INTMUL_OFF_A, 129), false);

    // 4. Wire every Poly1305 step's public block words (when not aliased to `ct_words`),
    //    `sum` (`b[k]`), and `prod` (`c[k]`) between `WordAndZkCo` and `IntMulZkCo`.
    for (step_idx, step) in wlayout.poly_steps.iter().enumerate() {
        if let Some(pre) = &step.pre {
            if pre.blk_pinned {
                w.fix_word(word_co.bit_position(spine_layout, pre.blk_words[0], 0), pre.blk[0], 64);
                w.fix_word(word_co.bit_position(spine_layout, pre.blk_words[1], 0), pre.blk[1], 64);
            }
            for j in 0..64 {
                w.equal(
                    word_co.bit_position(spine_layout, pre.sum[0], j),
                    intmul_co.bit_position(spine_layout, step_idx, INTMUL_OFF_B, j),
                );
                w.equal(
                    word_co.bit_position(spine_layout, pre.sum[1], j),
                    intmul_co.bit_position(spine_layout, step_idx, INTMUL_OFF_B, 64 + j),
                );
            }
            for j in 0..2 {
                w.equal(
                    word_co.bit_position(spine_layout, pre.sum[2], j),
                    intmul_co.bit_position(spine_layout, step_idx, INTMUL_OFF_B, 128 + j),
                );
            }
        } else {
            // Step 0 (`acc_0 = 0`): `b[0]` is directly the public first 16-byte `mac_data` block + `2^128`!
            let b0 = u64::from_le_bytes(wlayout.mac_data[0..8].try_into().unwrap());
            let b1 = u64::from_le_bytes(wlayout.mac_data[8..16].try_into().unwrap());
            for j in 0..64 {
                w.fix(intmul_co.bit_position(spine_layout, 0, INTMUL_OFF_B, j), ((b0 >> j) & 1) == 1);
                w.fix(intmul_co.bit_position(spine_layout, 0, INTMUL_OFF_B, 64 + j), ((b1 >> j) & 1) == 1);
            }
            w.fix(intmul_co.bit_position(spine_layout, 0, INTMUL_OFF_B, 128), true);
            w.fix(intmul_co.bit_position(spine_layout, 0, INTMUL_OFF_B, 129), false);
        }
        for limb in 0..4 {
            for j in 0..64 {
                w.equal(
                    word_co.bit_position(spine_layout, step.p[limb], j),
                    intmul_co.bit_position(spine_layout, step_idx, INTMUL_OFF_C, 64 * limb + j),
                );
            }
        }
        for j in 256..260 {
            w.fix(intmul_co.bit_position(spine_layout, step_idx, INTMUL_OFF_C, j), false);
        }
    }

    // 5. Public 16-byte Poly1305 tag (`tag_words[0..2]`).
    let t0 = u64::from_le_bytes(tag[0..8].try_into().unwrap());
    let t1 = u64::from_le_bytes(tag[8..16].try_into().unwrap());
    w.fix_word(word_co.bit_position(spine_layout, wlayout.tag_words[0], 0), t0, 64);
    w.fix_word(word_co.bit_position(spine_layout, wlayout.tag_words[1], 0), t1, 64);

    w
}

fn word_aead_statement_bytes(
    nonce: &[u8; 12],
    aad: &[u8],
    ct: &[u8],
    tag: &[u8; 16],
    pt_len: usize,
    reveals: &[(usize, &[u8])],
    printable: &[Range<usize>],
    json_hidden: &[Range<usize>],
    binding: Option<&Tls13KeyBinding>,
    provenance: Option<&[u8]>,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(WORD_STATEMENT_MAGIC.len() + 52 + aad.len() + ct.len());
    out.extend_from_slice(WORD_STATEMENT_MAGIC);
    out.extend_from_slice(nonce);
    out.extend_from_slice(&(aad.len() as u64).to_le_bytes());
    out.extend_from_slice(aad);
    out.extend_from_slice(&(ct.len() as u64).to_le_bytes());
    out.extend_from_slice(ct);
    out.extend_from_slice(tag);
    out.extend_from_slice(&(pt_len as u64).to_le_bytes());
    // A receipt that reveals plaintext proves a different statement: each revealed slice adds a
    // length-framed suffix, so receipts for different sets of slices never verify as each other.
    for &(offset, slice) in reveals {
        out.extend_from_slice(WORD_REVEAL_MAGIC);
        out.extend_from_slice(&(offset as u64).to_le_bytes());
        out.extend_from_slice(&(slice.len() as u64).to_le_bytes());
        out.extend_from_slice(slice);
    }
    // Printable-but-unrevealed ranges are part of the statement too. Their contents stay hidden,
    // while their positions and the byte-class guarantee cannot be changed after proving.
    for range in printable {
        out.extend_from_slice(WORD_PRINTABLE_MAGIC);
        out.extend_from_slice(&(range.start as u64).to_le_bytes());
        out.extend_from_slice(&(range.len() as u64).to_le_bytes());
    }
    // Hidden JSON string ranges likewise, under the stricter byte class of their own gadget.
    for range in json_hidden {
        out.extend_from_slice(WORD_JSON_STRING_MAGIC);
        out.extend_from_slice(&(range.start as u64).to_le_bytes());
        out.extend_from_slice(&(range.len() as u64).to_le_bytes());
    }
    // A record bound to its handshake states the facts that fix its key and nonce. Its nonce
    // field above is zero: the nonce is derived, not stated.
    if let Some(binding) = binding {
        out.extend_from_slice(WORD_KEY_SCHEDULE_MAGIC);
        out.extend_from_slice(&binding.statement_bytes());
    }
    // So does a receipt bound to a proxy attestation (`provenance`): its suffix has a magic of
    // its own, which no reveal suffix starts with, and closes the statement.
    if let Some(provenance) = provenance {
        out.extend_from_slice(WORD_PROVENANCE_MAGIC);
        out.extend_from_slice(&(provenance.len() as u64).to_le_bytes());
        out.extend_from_slice(provenance);
    }
    out
}

/// Revealed slices must be non-empty, lie inside the record's plaintext, and come in increasing
/// order without overlap.
fn check_reveal_ranges(reveals: &[(usize, &[u8])], pt_len: usize) -> Result<(), ZkTlsError> {
    let mut floor = 0usize;
    for &(offset, slice) in reveals {
        match offset.checked_add(slice.len()) {
            Some(end) if !slice.is_empty() && offset >= floor && end <= pt_len => floor = end,
            _ => {
                return Err(ZkTlsError::InvalidStatement(format!(
                    "revealed slice {offset}+{} is empty, out of order or outside the {pt_len}-byte plaintext",
                    slice.len()
                )));
            }
        }
    }
    Ok(())
}

/// How a record's key and nonce are fixed, with what the prover knows.
pub(crate) enum RecordKeying<'a> {
    /// The prover names both. The nonce is public; nothing ties the key to a handshake.
    Free { key: &'a [u8; 32], nonce: &'a [u8; 12] },
    /// Both follow, inside the proof, from the handshake secret by the TLS 1.3 key schedule.
    Tls13 { handshake_secret: &'a [u8; 32], binding: &'a Tls13KeyBinding },
}

/// How a record's key and nonce are fixed, as the verifier states it.
pub(crate) enum RecordKeyingStatement<'a> {
    Free { nonce: &'a [u8; 12] },
    Tls13 { binding: &'a Tls13KeyBinding },
}

/// What a record proof says about its plaintext beyond "it opens".
#[derive(Clone, Copy, Default)]
pub(crate) struct SpineOptions<'a> {
    /// `pt[offset..]` starts with `slice`, publicly.
    pub reveals: &'a [(usize, &'a [u8])],
    /// Hidden bytes that are printable ASCII.
    pub printable: &'a [Range<usize>],
    /// Hidden bytes that are JSON string content: not a control byte, `"` or `\`.
    pub json_hidden: &'a [Range<usize>],
    /// Bytes of a notary's attestation bound into the statement.
    pub provenance: Option<&'a [u8]>,
}

/// Fill the `unknown` words of a composed system from its rows. Rows are taken in order, and a
/// row naming exactly one unknown word determines that word bit by bit from bit 0: this is how
/// the Lean gadgets' rows define their carry, product and output words. Nothing here is trusted;
/// the caller's `eval_check` decides whether the witness holds.
fn solve_unknown_words(sys: &WordSystem, words: &mut [u64], unknown: &[usize]) -> Result<(), ZkTlsError> {
    let mut open = vec![false; sys.word_count];
    for &word in unknown {
        open[word] = true;
    }
    let mut remaining = open.iter().filter(|&&o| o).count();
    for row in 0..sys.flat_num_rows() {
        let mut target = None;
        for side in 0..3 {
            for term in sys.row_terms(row, side) {
                let word = term.word_index();
                if open[word] && target.is_some_and(|t| t != word) {
                    return Err(ZkTlsError::Witness("a gadget row leaves two words undetermined".into()));
                }
                if open[word] {
                    target = Some(word);
                }
            }
        }
        let Some(target) = target else { continue };
        words[target] = 0;
        for bit in 0..64 {
            let [a, b, c] = sys.eval_flat_row(row, words);
            if (((a & b) ^ c) >> bit) & 1 == 1 {
                words[target] ^= 1 << bit;
            }
        }
        let [a, b, c] = sys.eval_flat_row(row, words);
        if (a & b) ^ c != 0 {
            return Err(ZkTlsError::Witness("a gadget row does not determine its word".into()));
        }
        open[target] = false;
        remaining -= 1;
    }
    if remaining != 0 {
        return Err(ZkTlsError::Witness("no gadget row determines some witness word".into()));
    }
    Ok(())
}

fn check_printable_ranges(ranges: &[Range<usize>], pt_len: usize) -> Result<(), ZkTlsError> {
    let mut floor = 0usize;
    for range in ranges {
        if range.is_empty() || range.start < floor || range.end > pt_len {
            return Err(ZkTlsError::InvalidStatement(format!(
                "printable range {range:?} is empty, out of order or outside the {pt_len}-byte plaintext"
            )));
        }
        floor = range.end;
    }
    Ok(())
}

/// Prove an RFC 8439 / TLS 1.3 `ChaCha20-Poly1305` record natively on the unified word-spine
/// (`WordAndZkCo` 64-bit ChaCha20 + Poly1305 reduction + `IntMulZkCo` `FixedBase` `IntMul130`
/// + `WiringZk`), hiding `(key, otk, pt)` under `profile` ([`BinZkProfile::Everyday80`] or
/// [`BinZkProfile::Standard128`]).
#[allow(clippy::too_many_arguments)]
pub fn prove_tls_record_word_spine(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    ct: &[u8],
    tag: &[u8; 16],
    pt: &[u8],
    profile: BinZkProfile,
    rng: &mut XofRng,
) -> Result<WordChaChaPolyReceipt, ZkTlsError> {
    prove_word_spine(key, nonce, aad, ct, tag, pt, &[], &[], None, profile, rng)
}

/// [`prove_tls_record_word_spine`] that also makes the plaintext bytes `pt[reveal]` public: the
/// receipt proves that the record under `(nonce, aad, ct, tag)` decrypts, under the hidden key,
/// to a plaintext carrying exactly those bytes at that offset. The key and every other
/// plaintext byte stay hidden. Verify with [`verify_tls_record_word_spine_revealing`].
#[allow(clippy::too_many_arguments)]
pub fn prove_tls_record_word_spine_revealing(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    ct: &[u8],
    tag: &[u8; 16],
    pt: &[u8],
    reveal: Range<usize>,
    profile: BinZkProfile,
    rng: &mut XofRng,
) -> Result<WordChaChaPolyReceipt, ZkTlsError> {
    if reveal.start >= reveal.end || reveal.end > pt.len() {
        return Err(ZkTlsError::InvalidStatement(format!(
            "revealed slice {reveal:?} is empty or outside the {}-byte plaintext",
            pt.len()
        )));
    }
    prove_word_spine(key, nonce, aad, ct, tag, pt, &[(reveal.start, &pt[reveal])], &[], None, profile, rng)
}

/// The one prover: `pt[offset..]` starts with `slice` for every `(offset, slice)` of `reveals`,
/// and `provenance`, when given, is bound into the statement.
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_word_spine(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    ct: &[u8],
    tag: &[u8; 16],
    pt: &[u8],
    reveals: &[(usize, &[u8])],
    printable: &[Range<usize>],
    provenance: Option<&[u8]>,
    profile: BinZkProfile,
    rng: &mut XofRng,
) -> Result<WordChaChaPolyReceipt, ZkTlsError> {
    let options = SpineOptions { reveals, printable, json_hidden: &[], provenance };
    prove_word_spine_with(RecordKeying::Free { key, nonce }, aad, ct, tag, pt, &options, profile, rng)
}

/// [`prove_word_spine`] with the record's keying and every plaintext claim spelled out.
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_word_spine_with(
    keying: RecordKeying<'_>,
    aad: &[u8],
    ct: &[u8],
    tag: &[u8; 16],
    pt: &[u8],
    options: &SpineOptions<'_>,
    profile: BinZkProfile,
    rng: &mut XofRng,
) -> Result<WordChaChaPolyReceipt, ZkTlsError> {
    let SpineOptions { reveals, printable, json_hidden, provenance } = *options;
    let (key, nonce, bound) = match keying {
        RecordKeying::Free { key, nonce } => (*key, *nonce, None),
        RecordKeying::Tls13 { handshake_secret, binding } => {
            let (key, nonce) = derive_record_key_and_nonce(handshake_secret, binding)?;
            (key, nonce, Some((handshake_secret, binding)))
        }
    };
    let (key, nonce) = (&key, &nonce);
    let binding = bound.map(|(_, binding)| binding);
    check_reveal_ranges(reveals, pt.len())?;
    check_printable_ranges(printable, pt.len())?;
    check_printable_ranges(json_hidden, pt.len())?;
    if json_hidden.iter().flat_map(|r| &pt[r.clone()]).any(|&b| !json::is_hideable_json_string_byte(b)) {
        return Err(ZkTlsError::Witness("a hidden JSON string byte is a control byte, a quote or a backslash".into()));
    }
    if reveals.iter().any(|&(offset, slice)| &pt[offset..offset + slice.len()] != slice) {
        return Err(ZkTlsError::Witness("a revealed slice is not what the plaintext carries".into()));
    }
    if pt.len() != ct.len() {
        return Err(ZkTlsError::InvalidStatement(format!(
            "plaintext length {} != ciphertext length {}",
            pt.len(),
            ct.len()
        )));
    }
    let (expected_ct, expected_tag) = chacha20_poly1305_encrypt(key, nonce, aad, pt);
    if expected_ct.as_slice() != ct || &expected_tag != tag {
        return Err(ZkTlsError::Witness(
            "witness (key, pt) does not match public (nonce, aad, ct, tag)".into(),
        ));
    }

    let (word_sys, wlayout) = build_word_chacha_poly_system(aad, ct, printable, json_hidden, binding);
    let n_poly = wlayout.poly_steps.len();
    let log_n = n_poly.max(4).next_power_of_two().trailing_zeros() as usize;
    let intmul_mode = IntMulMode::FixedBase { log_n };

    let spine_layout = Layout::new(&[
        ("word_aead", word_sys.segment_vars()),
        ("poly_intmul", intmul_mode.segment_vars()),
    ])
    .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;

    let word_co = WordAndZkCo::new(&spine_layout, "word_aead", &word_sys)
        .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
    let intmul_co = IntMulZkCo::new(&spine_layout, "poly_intmul", intmul_mode)
        .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;

    // Populate the committed 64-bit witness vector for `word_sys`.
    let read_u32 = |b: &[u8], i: usize| u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap());
    let pack2 = |lo: u32, hi: u32| (lo as u64) | ((hi as u64) << 32);
    let key_w: [u64; 4] = core::array::from_fn(|i| pack2(read_u32(key, 2 * i), read_u32(key, 2 * i + 1)));
    let nonce_w0 = (read_u32(nonce, 0) as u64) << 32;
    let nonce_w1 = pack2(read_u32(nonce, 1), read_u32(nonce, 2));

    let mut words = vec![0u64; word_sys.word_count];
    for i in 0..4 {
        words[wlayout.key[i]] = key_w[i];
    }
    words[wlayout.nonce_w[0]] = nonce_w0;
    words[wlayout.nonce_w[1]] = nonce_w1;

    // Block 0 (OTK):
    let init0 = [CHACHA_CONST_0, CHACHA_CONST_1, key_w[0], key_w[1], key_w[2], key_w[3], nonce_w0, nonce_w1];
    let (st0, inter0) = eval_chacha20_rounds(init0);
    for (&idx, &val) in wlayout.otk_intermediates.iter().zip(&inter0) {
        words[idx] = val;
    }
    let mut otk_bytes = [0u8; 32];
    for i in 0..4 {
        let w = add32_pair_witness(st0[i], init0[i]).0;
        words[wlayout.otk[i]] = w;
        otk_bytes[8 * i..8 * i + 8].copy_from_slice(&w.to_le_bytes());
    }

    // Encryption blocks `1..=n_enc`:
    for (blk_idx, blk_lay) in wlayout.enc_blocks.iter().enumerate() {
        let counter = (blk_idx + 1) as u32;
        let ctr_nonce0 = nonce_w0 ^ (counter as u64);
        words[blk_lay.ctr_nonce0] = ctr_nonce0;
        let init_b = [
            CHACHA_CONST_0,
            CHACHA_CONST_1,
            key_w[0],
            key_w[1],
            key_w[2],
            key_w[3],
            ctr_nonce0,
            nonce_w1,
        ];
        let (st_b, inter_b) = eval_chacha20_rounds(init_b);
        for (&idx, &val) in blk_lay.intermediates.iter().zip(&inter_b) {
            words[idx] = val;
        }
        let start = 64 * blk_idx;
        let chunk_bytes = (pt.len() - start).min(64);
        let mut pt_buf = [0u8; 64];
        pt_buf[..chunk_bytes].copy_from_slice(&pt[start..start + chunk_bytes]);
        for i in 0..8 {
            let pt_w = u64::from_le_bytes(pt_buf[8 * i..8 * i + 8].try_into().unwrap());
            let ks_w = add32_pair_witness(st_b[i], init_b[i]).0;
            words[blk_lay.pt_words[i]] = pt_w;
            words[blk_lay.ct_words[i]] = ks_w ^ pt_w;
        }
    }

    for printable in &wlayout.printable_bytes {
        let byte = pt[printable.byte_idx];
        let bits: [u64; 8] = core::array::from_fn(|bit| ((byte >> bit) & 1) as u64);
        for (dst, bit) in printable.words[..8].iter().zip(bits) {
            words[*dst] = bit;
        }
        words[printable.words[8]] = bits[5] & bits[6];
        words[printable.words[9]] = bits[5] ^ bits[6] ^ bits[5] & bits[6];
        words[printable.words[10]] = bits[0] & bits[1];
        let mut previous = words[printable.words[10]];
        for (word, next_bit) in [(11, 2), (12, 3), (13, 4), (14, 5), (15, 6)] {
            previous &= bits[next_bit];
            words[printable.words[word]] = previous;
        }
    }

    // Poly1305 steps & `IntMul130` instances:
    let (r_clamped, steps, poly_tag) = poly1305_steps(&otk_bytes, &wlayout.mac_data);
    debug_assert_eq!(r_clamped, clamp_poly1305_r(otk_bytes[..16].try_into().unwrap()));
    debug_assert_eq!(&poly_tag, tag);
    debug_assert_eq!(steps.len(), n_poly);

    let mut intmul_insts: Vec<IntMulInstance> = Vec::with_capacity(1 << log_n);
    for (step_lay, step) in wlayout.poly_steps.iter().zip(&steps) {
        intmul_insts.push(step.to_intmul_instance(r_clamped));
        if let Some(pre) = &step_lay.pre {
            if pre.blk_pinned {
                words[pre.blk_words[0]] = pre.blk[0];
                words[pre.blk_words[1]] = pre.blk[1];
            } else {
                debug_assert_eq!(words[pre.blk_words[0]], pre.blk[0]);
                debug_assert_eq!(words[pre.blk_words[1]], pre.blk[1]);
            }
            let sc = step.sum_carry as u64;
            let m5 = sc | (sc << 2);
            let pc0 = ((step.acc[0] ^ m5) & (pre.blk[0] ^ m5)) ^ m5;
            let ps0 = step.acc[0] ^ pre.blk[0] ^ m5;
            let (s0, ac0) = add64_witness(ps0, pc0 << 1, false);
            let u1 = pc0 >> 63;
            let pc1 = ((step.acc[1] ^ u1) & (pre.blk[1] ^ u1)) ^ u1;
            let ps1 = step.acc[1] ^ pre.blk[1] ^ u1;
            let (s1, ac1) = add64_witness(ps1, pc1 << 1, (ac0 >> 63) == 1);
            let ac1_bit = ac1 >> 63;
            debug_assert_eq!(s0, step.sum_mod_p[0]);
            debug_assert_eq!(s1, step.sum_mod_p[1]);
            words[pre.sc] = sc;
            words[pre.pc0] = pc0;
            words[pre.ac0] = ac0;
            words[pre.pc1] = pc1;
            words[pre.ac1] = ac1;
            words[pre.ac1_bit] = ac1_bit;
            words[pre.sum[0]] = step.sum_mod_p[0];
            words[pre.sum[1]] = step.sum_mod_p[1];
            words[pre.sum[2]] = step.sum_mod_p[2];
        }
        debug_assert_eq!(step.product[4], 0);
        debug_assert_eq!(step.quotient[2], 0);
        for i in 0..4 {
            words[step_lay.p[i]] = step.product[i];
        }
        let (q0, q1) = (step.quotient[0], step.quotient[1]);
        words[step_lay.q[0]] = q0;
        words[step_lay.q[1]] = q1;
        let (fq0, fqc0) = add64_witness(q0, q0 << 2, false);
        let (fq1, _) = add64_witness(q1, (q0 >> 62) ^ (q1 << 2), (fqc0 >> 63) == 1);
        words[step_lay.fq[0]] = fq0;
        words[step_lay.fq[1]] = fq1;
        words[step_lay.fqc0] = fqc0;
        for i in 0..3 {
            words[step_lay.an[i]] = step.acc_next[i];
        }
        let (_, pc0) = add64_witness(step.product[0], fq0, false);
        let (_, pc1) = add64_witness(step.product[1], fq1, (pc0 >> 63) == 1);
        let (_, pc2) = add64_witness(step.product[2], 0, (pc1 >> 63) == 1);
        words[step_lay.pc[0]] = pc0;
        words[step_lay.pc[1]] = pc1;
        words[step_lay.pc[2]] = pc2;
    }
    while intmul_insts.len() < (1 << log_n) {
        intmul_insts.push(IntMulInstance::from_ab(r_clamped, [0, 0, 0]));
    }

    // Final canonical check & tag addition witnesses:
    let af = steps.last().expect("poly steps").acc_next;
    let (u0, uc0) = add64_witness(af[0], 5, false);
    let (u1, uc1) = add64_witness(af[1], 0, (uc0 >> 63) == 1);
    let (u2, _) = add64_witness(af[2], 0, (uc1 >> 63) == 1);
    words[wlayout.canon_u[0]] = u0;
    words[wlayout.canon_u[1]] = u1;
    words[wlayout.canon_u[2]] = u2;
    words[wlayout.canon_uc[0]] = uc0;
    words[wlayout.canon_uc[1]] = uc1;

    let s0 = words[wlayout.otk[2]];
    let s1 = words[wlayout.otk[3]];
    let (t0, tc0) = add64_witness(af[0], s0, false);
    let (t1, _) = add64_witness(af[1], s1, (tc0 >> 63) == 1);
    words[wlayout.tag_words[0]] = t0;
    words[wlayout.tag_words[1]] = t1;
    words[wlayout.tag_tc0] = tc0;

    // Gadget words nobody computes by hand: each hidden JSON byte's chains and the whole key
    // schedule below the handshake secret.
    let mut unknown = Vec::new();
    for class in &wlayout.json_bytes {
        let byte = pt[class.byte_idx];
        for (bit, &word) in class.words[..8].iter().enumerate() {
            words[word] = ((byte >> bit) & 1) as u64;
        }
        unknown.extend_from_slice(&class.words[8..]);
    }
    let derived_iv = match (&wlayout.schedule, bound) {
        (Some(schedule), Some((handshake_secret, binding))) => {
            let secret = application_traffic_secret(handshake_secret, binding.direction, &binding.handshake_hash);
            let (_, write_iv) = traffic_key_and_iv(&secret);
            fill_key_schedule(&mut words, schedule, handshake_secret, &write_iv);
            unknown.extend_from_slice(&schedule.unknown);
            Some((schedule, write_iv))
        }
        _ => None,
    };
    if !unknown.is_empty() {
        solve_unknown_words(&word_sys, &mut words, &unknown)?;
    }
    if derived_iv.is_some_and(|(schedule, write_iv)| !schedule_outputs_match(&words, schedule, key, &write_iv)) {
        return Err(ZkTlsError::Witness("the in-circuit key schedule does not reach the record's key and IV".into()));
    }

    if !word_sys.eval_check(&words) {
        return Err(ZkTlsError::Witness("word-spine ChaCha20-Poly1305 constraints failed".into()));
    }

    let wiring = build_word_chacha_poly_wiring(
        &spine_layout,
        &word_co,
        &intmul_co,
        &wlayout,
        binding.is_none().then_some(nonce),
        ct,
        tag,
        reveals,
    );
    let wz = WiringZk(&wiring);

    let mut data = vec![0u64; spine_layout.words()];
    word_co.fill(&spine_layout, &words, &mut data, rng);
    intmul_co.fill(&spine_layout, &intmul_insts, &mut data, rng);
    debug_assert!(
        wiring.holds(&dsig_slab::Bits { layout: &spine_layout, words: &data }),
        "word-spine ChaCha20-Poly1305 wiring must hold on honest witness"
    );

    let shapes = vec![
        ZkCoProver::mask_degrees(&word_co, &spine_layout),
        ZkCoProver::mask_degrees(&intmul_co, &spine_layout),
        ZkCoProver::mask_degrees(&wz, &spine_layout),
    ];
    let stated_nonce = if binding.is_some() { [0u8; 12] } else { *nonce };
    let stmt_bytes =
        word_aead_statement_bytes(&stated_nonce, aad, ct, tag, pt.len(), reveals, printable, json_hidden, binding, provenance);
    let mut t = BinTranscript::new(ZKTLS_WORD_DOMAIN);
    let mut prover = ZkSlabProver::commit_with_profile(
        spine_layout,
        &data,
        &shapes,
        &stmt_bytes,
        profile,
        rng,
        &mut t,
    )
    .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
    let word_proof = prover
        .run(&word_co, rng, &mut t)
        .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
    let intmul_proof = prover
        .run(&intmul_co, rng, &mut t)
        .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
    let wiring_proof = prover
        .run(&wz, rng, &mut t)
        .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
    let opening = prover
        .open(&mut t)
        .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;

    Ok(WordChaChaPolyReceipt { word_proof, intmul_proof, wiring_proof, opening })
}

/// Verify a [`WordChaChaPolyReceipt`] against public `(nonce, aad, ct, tag, pt_len)` under the
/// strictly enforced `profile` (rejecting any profile downgrade or mismatch).
pub fn verify_tls_record_word_spine(
    nonce: &[u8; 12],
    aad: &[u8],
    ct: &[u8],
    tag: &[u8; 16],
    pt_len: usize,
    profile: BinZkProfile,
    receipt: &WordChaChaPolyReceipt,
) -> Result<(), ZkTlsError> {
    verify_word_spine(nonce, aad, ct, tag, pt_len, &[], &[], None, profile, receipt)
}

/// Verify a receipt of [`prove_tls_record_word_spine_revealing`]: the record under public
/// `(nonce, aad, ct, tag)` decrypts, under a key the prover knows, to a plaintext whose bytes
/// `slice_offset..slice_offset + slice.len()` are `slice`.
///
/// This binds the slice to the ciphertext, not the ciphertext to a server: whoever holds the
/// session key can produce records. Evidence of what a server sent is a
/// [`provenance::NotarizedOracleReceipt`].
#[allow(clippy::too_many_arguments)]
pub fn verify_tls_record_word_spine_revealing(
    nonce: &[u8; 12],
    aad: &[u8],
    ct: &[u8],
    tag: &[u8; 16],
    pt_len: usize,
    slice_offset: usize,
    slice: &[u8],
    profile: BinZkProfile,
    receipt: &WordChaChaPolyReceipt,
) -> Result<(), ZkTlsError> {
    verify_word_spine(nonce, aad, ct, tag, pt_len, &[(slice_offset, slice)], &[], None, profile, receipt)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_word_spine(
    nonce: &[u8; 12],
    aad: &[u8],
    ct: &[u8],
    tag: &[u8; 16],
    pt_len: usize,
    reveals: &[(usize, &[u8])],
    printable: &[Range<usize>],
    provenance: Option<&[u8]>,
    profile: BinZkProfile,
    receipt: &WordChaChaPolyReceipt,
) -> Result<(), ZkTlsError> {
    let options = SpineOptions { reveals, printable, json_hidden: &[], provenance };
    verify_word_spine_with(RecordKeyingStatement::Free { nonce }, aad, ct, tag, pt_len, &options, profile, receipt)
}

/// [`verify_word_spine`] with the record's keying and every plaintext claim spelled out.
#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_word_spine_with(
    keying: RecordKeyingStatement<'_>,
    aad: &[u8],
    ct: &[u8],
    tag: &[u8; 16],
    pt_len: usize,
    options: &SpineOptions<'_>,
    profile: BinZkProfile,
    receipt: &WordChaChaPolyReceipt,
) -> Result<(), ZkTlsError> {
    let SpineOptions { reveals, printable, json_hidden, provenance } = *options;
    let (stated_nonce, binding) = match keying {
        RecordKeyingStatement::Free { nonce } => (*nonce, None),
        RecordKeyingStatement::Tls13 { binding } => ([0u8; 12], Some(binding)),
    };
    if pt_len != ct.len() {
        return Err(ZkTlsError::InvalidStatement(format!(
            "pt_len {pt_len} != ct.len() {}",
            ct.len()
        )));
    }
    check_reveal_ranges(reveals, pt_len)?;
    check_printable_ranges(printable, pt_len)?;
    check_printable_ranges(json_hidden, pt_len)?;
    let (word_sys, wlayout) = build_word_chacha_poly_system(aad, ct, printable, json_hidden, binding);
    let n_poly = wlayout.poly_steps.len();
    let log_n = n_poly.max(4).next_power_of_two().trailing_zeros() as usize;
    let intmul_mode = IntMulMode::FixedBase { log_n };

    let spine_layout = Layout::new(&[
        ("word_aead", word_sys.segment_vars()),
        ("poly_intmul", intmul_mode.segment_vars()),
    ])
    .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;

    let word_co = WordAndZkCo::new(&spine_layout, "word_aead", &word_sys)
        .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
    let intmul_co = IntMulZkCo::new(&spine_layout, "poly_intmul", intmul_mode)
        .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
    let wiring = build_word_chacha_poly_wiring(
        &spine_layout,
        &word_co,
        &intmul_co,
        &wlayout,
        binding.is_none().then_some(&stated_nonce),
        ct,
        tag,
        reveals,
    );
    let wz = WiringZk(&wiring);

    let shapes = vec![
        ZkCoProver::mask_degrees(&word_co, &spine_layout),
        ZkCoProver::mask_degrees(&intmul_co, &spine_layout),
        ZkCoProver::mask_degrees(&wz, &spine_layout),
    ];
    let stmt_bytes =
        word_aead_statement_bytes(&stated_nonce, aad, ct, tag, pt_len, reveals, printable, json_hidden, binding, provenance);
    let mut t = BinTranscript::new(ZKTLS_WORD_DOMAIN);
    let mut verifier = ZkSlabVerifier::new_with_profile(
        spine_layout,
        &shapes,
        &receipt.opening,
        &stmt_bytes,
        profile,
        &mut t,
    )
    .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
    verifier
        .run(&word_co, &receipt.word_proof, &mut t)
        .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
    verifier
        .run(&intmul_co, &receipt.intmul_proof, &mut t)
        .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
    verifier
        .run(&wz, &receipt.wiring_proof, &mut t)
        .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
    verifier
        .finish(&receipt.opening, &mut t)
        .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))
}

/// Summary geometry of the native word-spine ChaCha20-Poly1305 circuit for `(aad, ct)`:
/// `(word_count, word_entries, poly_steps, spine_bit_vars)`.
pub fn word_chacha_poly_stats(aad: &[u8], ct: &[u8]) -> Result<(usize, usize, usize, usize), ZkTlsError> {
    let (word_sys, wlayout) = build_word_chacha_poly_system(aad, ct, &[], &[], None);
    let n_poly = wlayout.poly_steps.len();
    let log_n = n_poly.max(4).next_power_of_two().trailing_zeros() as usize;
    let intmul_mode = IntMulMode::FixedBase { log_n };
    let spine_layout = Layout::new(&[
        ("word_aead", word_sys.segment_vars()),
        ("poly_intmul", intmul_mode.segment_vars()),
    ])
    .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
    Ok((word_sys.word_count, word_sys.num_rows(), n_poly, spine_layout.bit_vars()))
}
