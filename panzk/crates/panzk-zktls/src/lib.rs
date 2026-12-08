//! Post-quantum zero-knowledge `zkTLS` authenticated HTTP/JSON oracle price receipt prover.
//!
//! Composes [`panzk_xorand`] (`ChaCha20-Poly1305` RFC 8439 + `BLAKE3` on [`ZkSlabProver`]
//! `XorAndZkCo` + `WiringZk` at 128-bit QROM) and [`panzk_zkvm::app_glue`] (`GlueBuilder`
//! zero-copy Pancake HTTP/1.1 & JSON slice decoder) to prove:
//!
//! > *"This TLS 1.3 `ChaCha20-Poly1305` (`RFC 8446 §5.2` + `RFC 8439`) session decrypted under
//! > committed session keys (`session_commitment = BLAKE3(K_server || K_client || req_tag || blind)`)
//! > sent an authenticated HTTPS oracle request matching `endpoint_prefix` (while keeping private
//! > `Authorization: Bearer ...`, `Cookie: ...`, and `X-Api-Key: ...` headers strictly hidden) and
//! > received a valid server TLS 1.3 `ApplicationData` (`0x17`) record whose HTTP `200 OK` JSON
//! > body after `\r\n\r\n` encodes the canonical oracle quote `(mint, price_e6, timestamp)`."*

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
use panzk_voleith::{Params, Proof as VoleProof, VoleError};
use panzk_xorand::blake3::blake3_hash;
use panzk_xorand::chacha20::{
    aead_poly1305_data, chacha20_poly1305_encrypt, is_poly1305_r_bit_kept,
};
use panzk_xorand::zk::{XorAndZkCo, XorAndZkProof};
use panzk_xorand::{Circuit, Lin, Row};
use panzk_zkvm::app_glue::{
    AppGlueError, CompiledGlue, CoprocKind, GlueBuilder, GlueExp, GluePublicInputs, GlueStats,
    GlueWitness, SliceId, VarId,
};

/// Fixed-point 6-decimal USD price scale (`1_000_000 = $1.000000`) aligned with `dreggference` vaults.
pub const PRICE_SCALE: u128 = 1_000_000;

/// RFC 8446 §5.2 TLS 1.3 `ApplicationData` content-type byte (`0x17`).
pub const TLS13_APP_DATA_CONTENT_TYPE: u8 = 0x17;

/// RFC 8446 §5.2 TLS 1.3 legacy record version (`0x0303`).
pub const TLS13_LEGACY_VERSION: [u8; 2] = [0x03, 0x03];

/// Maximum supported decimal digits for `price_e6` (`1..=16`, `< 10^16 < 2^64`).
pub const MAX_PRICE_DIGITS: usize = 16;

/// Maximum supported decimal digits for `timestamp` (`1..=12`, `< 10^12 < 2^40`).
pub const MAX_TIMESTAMP_DIGITS: usize = 12;

/// Maximum canonical `price_e6` (`10^16 - 1`).
pub const MAX_PRICE_E6: u64 = 9_999_999_999_999_999;

/// Maximum canonical `timestamp` (`10^12 - 1`).
pub const MAX_TIMESTAMP: i64 = 999_999_999_999;

/// Domain tag for `ZkSlabProver` / `ZkSlabVerifier` transcripts in `panzk-zktls`.
pub const ZKTLS_ZK_DOMAIN: &[u8] = b"panzk-zktls/zk-spine/v1";

/// Domain tag for native word-spine `ChaCha20-Poly1305` transcripts (`WordAndZkCo` + `IntMulZkCo`).
pub const ZKTLS_WORD_DOMAIN: &[u8] = b"panzk-zktls/word-chacha-poly/v1";

const STATEMENT_MAGIC: &[u8] = b"panzk-zktls/statement/v1";
const RECEIPT_MAGIC: &[u8; 8] = b"PZKTLS01";
const WORD_STATEMENT_MAGIC: &[u8] = b"panzk-zktls/word-record/v1";
const WORD_RECEIPT_MAGIC: &[u8; 8] = b"PWCP0001";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkTlsError {
    InvalidShape(String),
    InvalidQuote(String),
    InvalidStatement(String),
    Witness(String),
    Glue(AppGlueError),
    Spine(String),
    Vole(VoleError),
    Serialization(&'static str),
}

impl From<AppGlueError> for ZkTlsError {
    fn from(e: AppGlueError) -> Self {
        ZkTlsError::Glue(e)
    }
}

impl From<VoleError> for ZkTlsError {
    fn from(e: VoleError) -> Self {
        ZkTlsError::Vole(e)
    }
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

/// Compute `session_commitment = BLAKE3(server_key || client_key || req_tag || blind)` (`112` bytes)
/// for a bidirectional client-request + server-response TLS 1.3 session.
pub fn compute_session_commitment(
    server_key: &[u8; 32],
    client_key: &[u8; 32],
    req_tag: &[u8; 16],
    blind: &[u8; 32],
) -> [u8; 32] {
    let mut preimage = [0u8; 112];
    preimage[0..32].copy_from_slice(server_key);
    preimage[32..64].copy_from_slice(client_key);
    preimage[64..80].copy_from_slice(req_tag);
    preimage[80..112].copy_from_slice(blind);
    blake3_hash(&preimage)
}

/// Compute `key_commitment = BLAKE3(server_key || blind)` (`64` bytes, 1 BLAKE3 compression block)
/// for a single-record TLS 1.3 oracle receipt (`req_pt_bytes == 0`).
pub fn compute_single_key_commitment(server_key: &[u8; 32], blind: &[u8; 32]) -> [u8; 32] {
    let mut preimage = [0u8; 64];
    preimage[0..32].copy_from_slice(server_key);
    preimage[32..64].copy_from_slice(blind);
    blake3_hash(&preimage)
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

/// Circuit shape parameters for a `zkTLS` HTTPS oracle session.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkTlsShape {
    /// Byte length of the client TLS 1.3 inner plaintext (including trailing `0x17`).
    pub req_pt_bytes: usize,
    /// Byte length of the server TLS 1.3 inner plaintext (including trailing `0x17`).
    pub resp_pt_bytes: usize,
    /// Byte length of the public pinned request prefix (`GET /... HTTP/1.1\r\nHost: ...\r\n`).
    pub endpoint_prefix_len: usize,
}

impl ZkTlsShape {
    /// Bidirectional HTTPS oracle feed (`128`B client TLS 1.3 request with pinned `endpoint_prefix`
    /// + private `Authorization`/`Cookie`/`X-Api-Key` headers, `192`B server HTTP `200 OK` JSON response).
    pub const fn default_oracle_feed(endpoint_prefix_len: usize) -> Self {
        Self {
            req_pt_bytes: 128,
            resp_pt_bytes: 192,
            endpoint_prefix_len,
        }
    }

    /// Single-record TLS 1.3 HTTP `200 OK` oracle receipt (`req_pt_bytes = 0`, `key_commitment = BLAKE3(K || blind)`
    /// in 1 BLAKE3 block, keeping private HTTP headers/cookies/tokens before `\r\n\r\n` hidden).
    pub const fn single_record_oracle(resp_pt_bytes: usize) -> Self {
        Self {
            req_pt_bytes: 0,
            resp_pt_bytes,
            endpoint_prefix_len: 0,
        }
    }

    pub fn validate(&self) -> Result<(), ZkTlsError> {
        if self.req_pt_bytes == 0 {
            if self.endpoint_prefix_len != 0 {
                return Err(ZkTlsError::InvalidShape(
                    "endpoint_prefix_len must be 0 when req_pt_bytes == 0".into(),
                ));
            }
        } else {
            if self.endpoint_prefix_len == 0 {
                return Err(ZkTlsError::InvalidShape("endpoint_prefix_len must be >= 1".into()));
            }
            if self.req_pt_bytes < self.endpoint_prefix_len + 5 || self.req_pt_bytes > 1024 {
                return Err(ZkTlsError::InvalidShape(format!(
                    "req_pt_bytes ({}) must be in {}..=1024",
                    self.req_pt_bytes,
                    self.endpoint_prefix_len + 5
                )));
            }
        }
        // Minimum response: `HTTP/1.1 200 OK\r\n\r\n` (19B) + minimal JSON (102B) + `0x17` (1B) = 122B.
        if self.resp_pt_bytes < 122 || self.resp_pt_bytes > 1024 {
            return Err(ZkTlsError::InvalidShape(format!(
                "resp_pt_bytes ({}) must be in 122..=1024",
                self.resp_pt_bytes
            )));
        }
        Ok(())
    }
}

/// Public statement proved by a [`ZkTlsReceipt`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkTlsStatement {
    pub session_commitment: [u8; 32],
    pub endpoint_prefix: Vec<u8>,
    pub resp_nonce: [u8; 12],
    pub resp_aad: [u8; 5],
    pub resp_ciphertext: Vec<u8>,
    pub resp_tag: [u8; 16],
    pub quote: OracleQuote,
}

impl ZkTlsStatement {
    pub fn validate(&self, shape: &ZkTlsShape) -> Result<(), ZkTlsError> {
        shape.validate()?;
        if self.endpoint_prefix.len() != shape.endpoint_prefix_len {
            return Err(ZkTlsError::InvalidStatement(format!(
                "endpoint_prefix length {} != shape {}",
                self.endpoint_prefix.len(),
                shape.endpoint_prefix_len
            )));
        }
        if self.resp_ciphertext.len() != shape.resp_pt_bytes {
            return Err(ZkTlsError::InvalidStatement(format!(
                "resp_ciphertext length {} != shape {}",
                self.resp_ciphertext.len(),
                shape.resp_pt_bytes
            )));
        }
        let expected_aad = tls13_record_aad(shape.resp_pt_bytes)?;
        if self.resp_aad != expected_aad {
            return Err(ZkTlsError::InvalidStatement(
                "resp_aad is not canonical TLS 1.3 ApplicationData header for resp_pt_bytes".into(),
            ));
        }
        self.quote.validate()
    }

    /// Canonical collision-free length-framed Round-0 Fiat-Shamir serialization of the full
    /// public `zkTLS` statement and circuit shape.
    pub fn statement_bytes(&self, shape: &ZkTlsShape) -> Vec<u8> {
        let mut out = Vec::with_capacity(
            STATEMENT_MAGIC.len() + 149 + self.endpoint_prefix.len() + self.resp_ciphertext.len(),
        );
        out.extend_from_slice(STATEMENT_MAGIC);
        out.extend_from_slice(&(shape.req_pt_bytes as u64).to_le_bytes());
        out.extend_from_slice(&(shape.resp_pt_bytes as u64).to_le_bytes());
        out.extend_from_slice(&(shape.endpoint_prefix_len as u64).to_le_bytes());
        out.extend_from_slice(&self.session_commitment);
        out.extend_from_slice(&(self.endpoint_prefix.len() as u64).to_le_bytes());
        out.extend_from_slice(&self.endpoint_prefix);
        out.extend_from_slice(&self.resp_nonce);
        out.extend_from_slice(&self.resp_aad);
        out.extend_from_slice(&(self.resp_ciphertext.len() as u64).to_le_bytes());
        out.extend_from_slice(&self.resp_ciphertext);
        out.extend_from_slice(&self.resp_tag);
        out.extend_from_slice(&self.quote.mint);
        out.extend_from_slice(&self.quote.price_e6.to_le_bytes());
        out.extend_from_slice(&self.quote.timestamp.to_le_bytes());
        out
    }
}

/// Private witness for a [`ZkTlsStatement`].
#[derive(Clone, Debug)]
pub struct ZkTlsWitness {
    pub server_key: [u8; 32],
    pub client_key: [u8; 32],
    pub blind: [u8; 32],
    pub req_nonce: [u8; 12],
    pub req_aad: [u8; 5],
    pub req_inner_plaintext: Vec<u8>,
    pub resp_inner_plaintext: Vec<u8>,
}

/// Angelic `@witness` byte offsets and decimal field lengths inside the HTTP/JSON records.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkTlsOffsets {
    pub req_hdr_end_byte: u64,
    pub hdr_end_byte: u64,
    pub json_byte_offset: u64,
    pub price_len: u64,
    pub ts_len: u64,
}

/// Post-quantum zero-knowledge `zkTLS` receipt on `ZkSlabProver`
/// (`XorAndZkCo` + `WiringZk` + `ZkOpening`), supporting [`BinZkProfile::Everyday80`] (default)
/// and [`BinZkProfile::Standard128`] (`QROM-128`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkTlsReceipt {
    pub co_proof: XorAndZkProof,
    pub wiring_proof: WiringZkProof,
    pub opening: ZkOpening,
}

impl ZkTlsReceipt {
    /// Security profile embedded in this receipt's [`ZkOpening`].
    pub fn profile(&self) -> BinZkProfile {
        self.opening.profile()
    }

    pub fn byte_len(&self) -> usize {
        self.co_proof.byte_len() + self.wiring_proof.byte_len() + self.opening.byte_len()
    }

    /// Serialize this receipt into canonical length-prefixed binary bytes.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut buf = Vec::with_capacity(self.byte_len() + 128);
        buf.extend_from_slice(RECEIPT_MAGIC);
        write_xorand_zk_proof(&mut buf, &self.co_proof);
        write_wiring_zk_proof(&mut buf, &self.wiring_proof);
        write_zk_opening(&mut buf, &self.opening);
        buf
    }

    /// Deserialize a [`ZkTlsReceipt`] from canonical bytes, rejecting truncation, trailing bytes,
    /// or impossible length prefixes before allocating.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, ZkTlsError> {
        let mut r = ByteReader::new(bytes);
        let magic = r.read_exact::<8>()?;
        if &magic != RECEIPT_MAGIC {
            return Err(ZkTlsError::Serialization("invalid ZkTlsReceipt magic"));
        }
        let co_proof = read_xorand_zk_proof(&mut r)?;
        let wiring_proof = read_wiring_zk_proof(&mut r)?;
        let opening = read_zk_opening(&mut r)?;
        if r.remaining() != 0 {
            return Err(ZkTlsError::Serialization("trailing bytes after ZkTlsReceipt"));
        }
        Ok(Self { co_proof, wiring_proof, opening })
    }
}

// ---------------------------------------------------------------------------
// Exact binary serialization helpers for `ZkTlsReceipt`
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

fn write_xorand_zk_proof(buf: &mut Vec<u8>, p: &XorAndZkProof) {
    write_zk_sumcheck(buf, &p.outer);
    for &f in &p.finals {
        write_ext(buf, f);
    }
    write_zk_sumcheck(buf, &p.inner);
    write_ext(buf, p.value);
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
            return Err(ZkTlsError::Serialization("unexpected EOF in ZkTlsReceipt"));
        }
        let out: [u8; N] = self.bytes[self.pos..self.pos + N].try_into().unwrap();
        self.pos += N;
        Ok(out)
    }

    fn read_slice(&mut self, n: usize) -> Result<&'a [u8], ZkTlsError> {
        if self.remaining() < n {
            return Err(ZkTlsError::Serialization("unexpected EOF in ZkTlsReceipt"));
        }
        let out = &self.bytes[self.pos..self.pos + n];
        self.pos += n;
        Ok(out)
    }

    fn read_len(&mut self, min_elem_bytes: usize) -> Result<usize, ZkTlsError> {
        let n = u32::from_le_bytes(self.read_exact::<4>()?) as usize;
        let needed = n
            .checked_mul(min_elem_bytes)
            .ok_or(ZkTlsError::Serialization("length overflow in ZkTlsReceipt"))?;
        if needed > self.remaining() {
            return Err(ZkTlsError::Serialization("length exceeds remaining ZkTlsReceipt bytes"));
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

fn read_xorand_zk_proof(r: &mut ByteReader<'_>) -> Result<XorAndZkProof, ZkTlsError> {
    let outer = read_zk_sumcheck(r)?;
    let finals = [r.read_ext()?, r.read_ext()?, r.read_ext()?];
    let inner = read_zk_sumcheck(r)?;
    let value = r.read_ext()?;
    Ok(XorAndZkProof { outer, finals, inner, value })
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
        .ok_or(ZkTlsError::Serialization("invalid ZkOpening bytes in ZkTlsReceipt"))
}

// ---------------------------------------------------------------------------
// Circuit Construction (`GlueBuilder` -> `CompiledGlue` + `ZkSpine` lowering)
// ---------------------------------------------------------------------------

fn bytes_to_words_le(bytes: &[u8], n_words: usize) -> Vec<u64> {
    let mut padded = bytes.to_vec();
    padded.resize(n_words * 8, 0);
    padded
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().unwrap()))
        .collect()
}

fn aad_word_u64(aad: &[u8; 5]) -> u64 {
    let mut buf = [0u8; 8];
    buf[..5].copy_from_slice(aad);
    u64::from_le_bytes(buf)
}

/// Convert a 4-bit nibble register (`0 <= nib < 16`) into its lowercase ASCII hex byte
/// (`'0'..'9'` = `0x30..=0x39`, `'a'..'f'` = `0x61..=0x66`).
fn nibble_to_lower_hex_exp(nib: VarId) -> GlueExp {
    // `is_alpha = b3 & (b2 | b1)` is `1` iff `nib in 10..=15`, `0` iff `nib in 0..=9`.
    let b3 = GlueExp::shr(GlueExp::var(nib), 3);
    let b2 = GlueExp::and(GlueExp::shr(GlueExp::var(nib), 2), GlueExp::konst(1));
    let b1 = GlueExp::and(GlueExp::shr(GlueExp::var(nib), 1), GlueExp::konst(1));
    let is_alpha = GlueExp::and(b3, GlueExp::or(b2, b1));
    // `0x27 = 39 = 1 + 2 + 4 + 32 = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 5)`.
    let off_01 = GlueExp::xor(is_alpha.clone(), GlueExp::shl(is_alpha.clone(), 1));
    let off_25 = GlueExp::xor(GlueExp::shl(is_alpha.clone(), 2), GlueExp::shl(is_alpha, 5));
    let alpha_off = GlueExp::xor(off_01, off_25);
    GlueExp::add(GlueExp::konst(0x30), GlueExp::add(GlueExp::var(nib), alpha_off))
}

/// Replicate bit 0 of a `{0, 1}` boolean register across all 64 bit lanes (`0` rows: pure `GF(2)`
/// disjoint shift-XOR tree!).
fn broadcast_bit64_exp(bit_var: VarId) -> GlueExp {
    let m0 = GlueExp::var(bit_var);
    let m1 = GlueExp::xor(m0.clone(), GlueExp::shl(m0, 1));
    let m2 = GlueExp::xor(m1.clone(), GlueExp::shl(m1, 2));
    let m4 = GlueExp::xor(m2.clone(), GlueExp::shl(m2, 4));
    let m8 = GlueExp::xor(m4.clone(), GlueExp::shl(m4, 8));
    let m16 = GlueExp::xor(m8.clone(), GlueExp::shl(m8, 16));
    GlueExp::xor(m16.clone(), GlueExp::shl(m16, 32))
}

/// Branchless 2-way word select `when_false ^ (broadcast(cond_bit) & (when_false ^ when_true))`
/// in `64` AND rows (`cond_bit` must be a `{0, 1}` boolean register).
fn select_word_bool(
    b: &mut GlueBuilder,
    cond_bit: VarId,
    when_false: VarId,
    when_true: VarId,
    name: impl Into<String>,
) -> VarId {
    let diff = GlueExp::xor(GlueExp::var(when_false), GlueExp::var(when_true));
    let masked = GlueExp::and(broadcast_bit64_exp(cond_bit), diff);
    let dst = b.sec_var(name);
    b.assign(dst, GlueExp::xor(GlueExp::var(when_false), masked));
    dst
}

/// Precompute `count` reusable 64-bit one-hot selector masks for `idx_var` (enforcing
/// `idx_var < count` once) so multi-word barrel shifters amortize `eq_bit` across all words.
fn build_selector_masks(
    b: &mut GlueBuilder,
    idx_var: VarId,
    count: usize,
    tag: &str,
) -> Vec<VarId> {
    assert!(count >= 1);
    b.assert_lt(GlueExp::var(idx_var), GlueExp::konst(count as u64));
    (0..count)
        .map(|i| {
            let hit = b.sec_var(format!("{tag}_hit_{i}"));
            b.assign(hit, GlueExp::eq(GlueExp::var(idx_var), GlueExp::konst(i as u64)));
            let mask = b.sec_var(format!("{tag}_mask_{i}"));
            b.assign(mask, broadcast_bit64_exp(hit));
            mask
        })
        .collect()
}

/// Select `candidates[idx_var]` using precomputed one-hot 64-bit `masks` (`64 * count` rows).
fn mux_with_masks(
    b: &mut GlueBuilder,
    masks: &[VarId],
    candidates: &[VarId],
    name: impl Into<String>,
) -> VarId {
    assert_eq!(masks.len(), candidates.len());
    let mut acc = GlueExp::konst(0);
    for (i, (&m, &c)) in masks.iter().zip(candidates).enumerate() {
        let term = GlueExp::and(GlueExp::var(m), GlueExp::var(c));
        acc = if i == 0 { term } else { GlueExp::xor(acc, term) };
    }
    let dst = b.sec_var(name);
    b.assign(dst, acc);
    dst
}

/// Read one unaligned 8-byte word at byte offset `byte_off` from `words` (which has at least one
/// trailing zero word past `max_word_idx`).
fn read_unaligned_word(
    b: &mut GlueBuilder,
    words: &[VarId],
    max_words: usize,
    byte_off: VarId,
    tag: &str,
) -> VarId {
    let w_idx = b.sec_var(format!("{tag}_widx"));
    b.assign(w_idx, GlueExp::shr(GlueExp::var(byte_off), 3));
    let b_shift = b.sec_var(format!("{tag}_bshift"));
    b.assign(b_shift, GlueExp::and(GlueExp::var(byte_off), GlueExp::konst(7)));

    let w_masks = build_selector_masks(b, w_idx, max_words, &format!("{tag}_wm"));
    let w0 = mux_with_masks(b, &w_masks, &words[0..max_words], format!("{tag}_w0"));
    let w1 = mux_with_masks(b, &w_masks, &words[1..max_words + 1], format!("{tag}_w1"));

    let mut cands = Vec::with_capacity(8);
    cands.push(w0);
    for s in 1..8 {
        let shifted = b.sec_var(format!("{tag}_sh_{s}"));
        b.assign(
            shifted,
            GlueExp::xor(
                GlueExp::shr(GlueExp::var(w0), 8 * s),
                GlueExp::shl(GlueExp::var(w1), 64 - 8 * s),
            ),
        );
        cands.push(shifted);
    }
    b.mux_select(b_shift, cands, format!("{tag}_unaligned"))
}

/// Pack up to 8 low-byte `VarId`s (`each <= 0xFF`) into a single little-endian 64-bit word.
fn pack_bytes_var(b: &mut GlueBuilder, byte_vars: &[VarId], name: impl Into<String>) -> VarId {
    assert!(byte_vars.len() <= 8);
    let mut expr = GlueExp::konst(0);
    for (k, &bv) in byte_vars.iter().enumerate() {
        let term = if k == 0 {
            GlueExp::var(bv)
        } else {
            GlueExp::shl(GlueExp::var(bv), 8 * k)
        };
        expr = if k == 0 { term } else { GlueExp::xor(expr, term) };
    }
    let dst = b.sec_var(name);
    b.assign(dst, expr);
    dst
}

/// Compiled reusable prover & verifier for a [`ZkTlsShape`].
pub struct ZkTlsProver {
    pub shape: ZkTlsShape,
    compiled: CompiledGlue,
    spine_circuit: Circuit,
    spine_layout: Layout,
    pinned_claim_forms: Vec<Lin>,
    static_wiring_fixed: Vec<(usize, bool)>,
    static_wiring_equal: Vec<(usize, usize)>,
    // Public variable handles:
    commit_vars: [VarId; 4],
    prefix_vars: Vec<VarId>,
    resp_nonce_vars: [VarId; 2],
    resp_aad_var: VarId,
    resp_ct_vars: Vec<VarId>,
    resp_tag_vars: [VarId; 2],
    mint_vars: [VarId; 4],
    price_var: VarId,
    timestamp_var: VarId,
    // Angelic `@witness` & secret slice handles:
    req_hdr_end_var: Option<VarId>,
    hdr_end_var: VarId,
    json_off_var: VarId,
    price_len_var: VarId,
    ts_len_var: VarId,
    req_aead_in: Option<SliceId>,
    resp_aead_in: SliceId,
    blind_slice: SliceId,
}

impl ZkTlsProver {
    /// Compile the `zkTLS` circuit (`@chacha20_poly1305` + `@blake3` + HTTP/1.1 & JSON quote parser)
    /// for `shape` (supporting both bidirectional client+server sessions and single-record receipts).
    pub fn build(shape: ZkTlsShape) -> Result<Self, ZkTlsError> {
        shape.validate()?;
        let has_req = shape.req_pt_bytes > 0;
        let req_pt_words = shape.req_pt_bytes.div_ceil(8);
        let resp_pt_words = shape.resp_pt_bytes.div_ceil(8);
        let prefix_words = shape.endpoint_prefix_len.div_ceil(8);
        let expected_resp_aad = aad_word_u64(&tls13_record_aad(shape.resp_pt_bytes)?);

        let mut b = GlueBuilder::new();

        // 1. Public statement variables.
        let commit_vars: [VarId; 4] = core::array::from_fn(|i| b.pub_var(format!("session_commit_{i}")));
        let prefix_vars: Vec<VarId> =
            (0..prefix_words).map(|i| b.pub_var(format!("endpoint_prefix_{i}"))).collect();
        let resp_nonce_vars: [VarId; 2] = [b.pub_var("resp_nonce_0"), b.pub_var("resp_nonce_1")];
        let resp_aad_var = b.pub_var("resp_aad");
        let resp_ct_vars: Vec<VarId> =
            (0..resp_pt_words).map(|i| b.pub_var(format!("resp_ct_{i}"))).collect();
        let resp_tag_vars: [VarId; 2] = [b.pub_var("resp_tag_0"), b.pub_var("resp_tag_1")];
        let mint_vars: [VarId; 4] = core::array::from_fn(|i| b.pub_var(format!("quote_mint_{i}")));
        let price_var = b.pub_var("quote_price_e6");
        let timestamp_var = b.pub_var("quote_timestamp");

        // 2. Secret zero-copy slices (`client_key`, `server_key`, `blind`, and private HTTP headers
        //    stay exclusively in `Qual::Sec` slices!).
        let resp_aead_in = b.sec_slice("resp_aead_in", 4 + 2 + 1 + resp_pt_words);
        let resp_aead_out = b.sec_slice("resp_aead_out", resp_pt_words + 2);
        let blind_slice = b.sec_slice("blind", 4);
        let commit_out = b.sec_slice("commit_out", 4);

        let zero_var = b.sec_var("const_zero");
        b.assign(zero_var, GlueExp::konst(0));

        // 3 & 4. Optional Client TLS 1.3 Request + `@blake3` Session Commitment:
        let (req_aead_in, req_hdr_end_var) = if has_req {
            let expected_req_aad = aad_word_u64(&tls13_record_aad(shape.req_pt_bytes)?);
            let req_in = b.sec_slice("req_aead_in", 4 + 2 + 1 + req_pt_words);
            let req_out = b.sec_slice("req_aead_out", req_pt_words + 2);
            let commit_in = b.sec_slice("commit_in", 14); // 112 bytes = 2 BLAKE3 blocks

            let req_n1 = b.load_word(req_in, 5, "req_nonce_1");
            b.assert_masked_eq(req_n1, 32, 0xFFFF_FFFF, 0);
            let req_aad_w = b.load_word(req_in, 6, "req_aad_w");
            b.assert_eq(GlueExp::var(req_aad_w), GlueExp::konst(expected_req_aad));

            let mut req_pt_vars: Vec<VarId> = (0..req_pt_words)
                .map(|i| b.load_word(req_in, 7 + i, format!("req_pt_{i}")))
                .collect();
            let req_rem = shape.req_pt_bytes % 8;
            if req_rem != 0 {
                let pad_mask = (1u64 << (64 - 8 * req_rem)) - 1;
                b.assert_masked_eq(req_pt_vars[req_pt_words - 1], 8 * req_rem, pad_mask, 0);
            }
            let req_last = shape.req_pt_bytes - 1;
            b.assert_masked_eq(
                req_pt_vars[req_last / 8],
                8 * (req_last % 8),
                0xFF,
                TLS13_APP_DATA_CONTENT_TYPE as u64,
            );

            let full_prefix_words = shape.endpoint_prefix_len / 8;
            let prefix_rem = shape.endpoint_prefix_len % 8;
            for w in 0..full_prefix_words {
                b.assert_eq(GlueExp::var(req_pt_vars[w]), GlueExp::var(prefix_vars[w]));
            }
            if prefix_rem != 0 {
                let last = prefix_words - 1;
                let hi_mask = (1u64 << (64 - 8 * prefix_rem)) - 1;
                let lo_mask = (1u64 << (8 * prefix_rem)) - 1;
                b.assert_masked_eq(prefix_vars[last], 8 * prefix_rem, hi_mask, 0);
                b.assert_eq(
                    GlueExp::and(GlueExp::var(req_pt_vars[last]), GlueExp::konst(lo_mask)),
                    GlueExp::var(prefix_vars[last]),
                );
            }

            let min_req_crlf = shape.endpoint_prefix_len.saturating_sub(2) as u64;
            let max_req_crlf_excl = (shape.req_pt_bytes - 4) as u64;
            let req_hdr_end = b.witness_var("req_hdr_end", |w| {
                let ge_min = if min_req_crlf == 0 {
                    GlueExp::konst(1)
                } else {
                    GlueExp::lt(GlueExp::konst(min_req_crlf - 1), GlueExp::var(w))
                };
                let lt_max = GlueExp::lt(GlueExp::var(w), GlueExp::konst(max_req_crlf_excl));
                GlueExp::xor(GlueExp::and(ge_min, lt_max), GlueExp::konst(1))
            });
            req_pt_vars.push(zero_var);
            let req_crlf_w = read_unaligned_word(&mut b, &req_pt_vars, req_pt_words, req_hdr_end, "req_crlf");
            b.assert_masked_eq(req_crlf_w, 0, 0xFFFF_FFFF, u32::from_le_bytes(*b"\r\n\r\n") as u64);

            b.ffi(
                CoprocKind::ChaCha20Poly1305 {
                    aad_bytes: 5,
                    pt_bytes: shape.req_pt_bytes,
                },
                req_in,
                req_out,
            );

            for i in 0..4 {
                let sk_w = b.load_word(resp_aead_in, i, format!("sk_{i}"));
                b.store_word(commit_in, i, GlueExp::var(sk_w));
            }
            for i in 0..4 {
                let ck_w = b.load_word(req_in, i, format!("ck_{i}"));
                b.store_word(commit_in, 4 + i, GlueExp::var(ck_w));
            }
            for i in 0..2 {
                let rt_w = b.load_word(req_out, req_pt_words + i, format!("req_tag_{i}"));
                b.store_word(commit_in, 8 + i, GlueExp::var(rt_w));
            }
            for i in 0..4 {
                let bl_w = b.load_word(blind_slice, i, format!("blind_{i}"));
                b.store_word(commit_in, 10 + i, GlueExp::var(bl_w));
            }
            b.ffi(CoprocKind::Blake3 { in_bytes: 112 }, commit_in, commit_out);
            (Some(req_in), Some(req_hdr_end))
        } else {
            // Single-record key commitment: `BLAKE3(server_key || blind)` (`64`B = 1 BLAKE3 block).
            let commit_in = b.sec_slice("commit_in_64", 8);
            for i in 0..4 {
                let sk_w = b.load_word(resp_aead_in, i, format!("sk_{i}"));
                b.store_word(commit_in, i, GlueExp::var(sk_w));
            }
            for i in 0..4 {
                let bl_w = b.load_word(blind_slice, i, format!("blind_{i}"));
                b.store_word(commit_in, 4 + i, GlueExp::var(bl_w));
            }
            b.ffi(CoprocKind::Blake3 { in_bytes: 64 }, commit_in, commit_out);
            (None, None)
        };
        for (i, &cv) in commit_vars.iter().enumerate() {
            let dw = b.load_word(commit_out, i, format!("commit_dig_{i}"));
            b.assert_eq(GlueExp::var(dw), GlueExp::var(cv));
        }

        // 5. Server TLS 1.3 `ApplicationData` response (`@chacha20_poly1305`):
        let resp_n0 = b.load_word(resp_aead_in, 4, "resp_n0");
        let resp_n1 = b.load_word(resp_aead_in, 5, "resp_n1");
        b.assert_eq(GlueExp::var(resp_n0), GlueExp::var(resp_nonce_vars[0]));
        b.assert_masked_eq(resp_nonce_vars[1], 32, 0xFFFF_FFFF, 0);
        b.assert_masked_eq(resp_n1, 32, 0xFFFF_FFFF, 0);
        b.assert_eq(GlueExp::var(resp_n1), GlueExp::var(resp_nonce_vars[1]));

        let resp_in_aad = b.load_word(resp_aead_in, 6, "resp_in_aad");
        b.assert_eq(GlueExp::var(resp_aad_var), GlueExp::konst(expected_resp_aad));
        b.assert_eq(GlueExp::var(resp_in_aad), GlueExp::var(resp_aad_var));

        let mut resp_pt_vars: Vec<VarId> = (0..resp_pt_words)
            .map(|i| b.load_word(resp_aead_in, 7 + i, format!("resp_pt_{i}")))
            .collect();
        let resp_rem = shape.resp_pt_bytes % 8;
        if resp_rem != 0 {
            let pad_mask = (1u64 << (64 - 8 * resp_rem)) - 1;
            b.assert_masked_eq(resp_pt_vars[resp_pt_words - 1], 8 * resp_rem, pad_mask, 0);
            b.assert_masked_eq(resp_ct_vars[resp_pt_words - 1], 8 * resp_rem, pad_mask, 0);
        }
        let resp_last = shape.resp_pt_bytes - 1;
        b.assert_masked_eq(
            resp_pt_vars[resp_last / 8],
            8 * (resp_last % 8),
            0xFF,
            TLS13_APP_DATA_CONTENT_TYPE as u64,
        );

        b.ffi(
            CoprocKind::ChaCha20Poly1305 {
                aad_bytes: 5,
                pt_bytes: shape.resp_pt_bytes,
            },
            resp_aead_in,
            resp_aead_out,
        );
        for (i, &cv) in resp_ct_vars.iter().enumerate() {
            let cw = b.load_word(resp_aead_out, i, format!("out_resp_ct_{i}"));
            b.assert_eq(GlueExp::var(cw), GlueExp::var(cv));
        }
        for (i, &tv) in resp_tag_vars.iter().enumerate() {
            let tw = b.load_word(resp_aead_out, resp_pt_words + i, format!("out_resp_tag_{i}"));
            b.assert_eq(GlueExp::var(tw), GlueExp::var(tv));
        }

        // 6. HTTP/1.1 `200 OK` status + `\r\n\r\n` body boundary + canonical JSON oracle quote:
        //    `HTTP/1.1 200 OK\r\n` at bytes `0..17`.
        b.assert_eq(GlueExp::var(resp_pt_vars[0]), GlueExp::konst(u64::from_le_bytes(*b"HTTP/1.1")));
        b.assert_eq(GlueExp::var(resp_pt_vars[1]), GlueExp::konst(u64::from_le_bytes(*b" 200 OK\r")));
        b.assert_masked_eq(resp_pt_vars[2], 0, 0xFF, b'\n' as u64);

        //    Angelic `@witness` `hdr_end_byte`: `15 <= hdr_end_byte < resp_pt_bytes - 4` and
        //    `resp_pt[hdr_end_byte .. hdr_end_byte + 4] == "\r\n\r\n"`.
        let hdr_end_var = b.witness_var("hdr_end_byte", |w| {
            let ge_15 = GlueExp::lt(GlueExp::konst(14), GlueExp::var(w));
            let lt_end = GlueExp::lt(GlueExp::var(w), GlueExp::konst((shape.resp_pt_bytes - 4) as u64));
            GlueExp::xor(GlueExp::and(ge_15, lt_end), GlueExp::konst(1))
        });

        //    Pad `resp_pt_vars` with 17 zero words so both `hdr_end_byte` and the 16-word JSON
        //    window starting at `json_byte_offset` stay safely in bounds.
        let base_resp_words = resp_pt_words;
        for _ in 0..17 {
            resp_pt_vars.push(zero_var);
        }
        let resp_crlf_w = read_unaligned_word(&mut b, &resp_pt_vars, base_resp_words, hdr_end_var, "resp_crlf");
        b.assert_masked_eq(resp_crlf_w, 0, 0xFFFF_FFFF, u32::from_le_bytes(*b"\r\n\r\n") as u64);

        //    Angelic `@witness` `json_byte_offset`: `hdr_end_byte + 4 <= json_byte_offset < resp_pt_bytes`
        //    (blocks HTTP header smuggling before `\r\n\r\n`!).
        let json_off_var = b.witness_var("json_byte_offset", |w| {
            let after_crlf = GlueExp::lt(
                GlueExp::add(GlueExp::var(hdr_end_var), GlueExp::konst(3)),
                GlueExp::var(w),
            );
            let in_resp = GlueExp::lt(GlueExp::var(w), GlueExp::konst(shape.resp_pt_bytes as u64));
            GlueExp::xor(GlueExp::and(after_crlf, in_resp), GlueExp::konst(1))
        });

        let price_len_var = b.witness_var("price_len", |w| {
            let ge_1 = GlueExp::lt(GlueExp::konst(0), GlueExp::var(w));
            let le_16 = GlueExp::lt(GlueExp::var(w), GlueExp::konst((MAX_PRICE_DIGITS + 1) as u64));
            GlueExp::xor(GlueExp::and(ge_1, le_16), GlueExp::konst(1))
        });
        let ts_len_var = b.witness_var("ts_len", |w| {
            let ge_1 = GlueExp::lt(GlueExp::konst(0), GlueExp::var(w));
            let le_12 = GlueExp::lt(GlueExp::var(w), GlueExp::konst((MAX_TIMESTAMP_DIGITS + 1) as u64));
            GlueExp::xor(GlueExp::and(ge_1, le_12), GlueExp::konst(1))
        });

        //    Closing `}` is at `json_byte_offset + 99 + price_len + ts_len`, which must be strictly
        //    before `resp_pt_bytes - 1` (`0x17`): `json_byte_offset + 100 + price_len + ts_len < resp_pt_bytes`.
        let json_end_excl = GlueExp::add(
            GlueExp::var(json_off_var),
            GlueExp::add(
                GlueExp::konst(100),
                GlueExp::add(GlueExp::var(price_len_var), GlueExp::var(ts_len_var)),
            ),
        );
        b.assert_lt(json_end_excl, GlueExp::konst(shape.resp_pt_bytes as u64));

        //    Extract the 16-word (128-byte) unaligned JSON window starting at `json_byte_offset`,
        //    sharing the precomputed `json_w_idx` and `json_b_shift` one-hot masks across all words!
        let json_w_idx = b.sec_var("json_w_idx");
        b.assign(json_w_idx, GlueExp::shr(GlueExp::var(json_off_var), 3));
        let json_b_shift = b.sec_var("json_b_shift");
        b.assign(json_b_shift, GlueExp::and(GlueExp::var(json_off_var), GlueExp::konst(7)));

        let json_w_masks = build_selector_masks(&mut b, json_w_idx, base_resp_words, "json_wm");
        let json_b_masks = build_selector_masks(&mut b, json_b_shift, 8, "json_bm");

        let aligned: Vec<VarId> = (0..17)
            .map(|k| {
                mux_with_masks(
                    &mut b,
                    &json_w_masks,
                    &resp_pt_vars[k..k + base_resp_words],
                    format!("json_aligned_{k}"),
                )
            })
            .collect();
        let json_win: Vec<VarId> = (0..16)
            .map(|k| {
                let mut cands = Vec::with_capacity(8);
                cands.push(aligned[k]);
                for s in 1..8 {
                    let sh = b.sec_var(format!("json_sh_{k}_{s}"));
                    b.assign(
                        sh,
                        GlueExp::xor(
                            GlueExp::shr(GlueExp::var(aligned[k]), 8 * s),
                            GlueExp::shl(GlueExp::var(aligned[k + 1]), 64 - 8 * s),
                        ),
                    );
                    cands.push(sh);
                }
                mux_with_masks(&mut b, &json_b_masks, &cands, format!("json_win_{k}"))
            })
            .collect();

        //    6a. Exact opening key `{"mint":"` (bytes `0..9` of `json_win`).
        b.assert_eq(GlueExp::var(json_win[0]), GlueExp::konst(u64::from_le_bytes(*b"{\"mint\":")));
        b.assert_masked_eq(json_win[1], 0, 0xFF, b'"' as u64);

        //    6b. Bijective 64-char lowercase hex check of `quote.mint` against bytes `9..73`.
        for m in 0..4 {
            for half in 0..2 {
                let mut hex_bytes = Vec::with_capacity(8);
                for byte_in_half in 0..4 {
                    let byte_idx = 4 * half + byte_in_half;
                    let hi_nib = b.sec_var(format!("mint_{m}_{byte_idx}_hi"));
                    b.assign(
                        hi_nib,
                        GlueExp::and(
                            GlueExp::shr(GlueExp::var(mint_vars[m]), 8 * byte_idx + 4),
                            GlueExp::konst(0x0F),
                        ),
                    );
                    let lo_nib = b.sec_var(format!("mint_{m}_{byte_idx}_lo"));
                    b.assign(
                        lo_nib,
                        GlueExp::and(
                            GlueExp::shr(GlueExp::var(mint_vars[m]), 8 * byte_idx),
                            GlueExp::konst(0x0F),
                        ),
                    );
                    let hi_ascii = b.sec_var(format!("mint_hex_{m}_{byte_idx}_hi"));
                    b.assign(hi_ascii, nibble_to_lower_hex_exp(hi_nib));
                    let lo_ascii = b.sec_var(format!("mint_hex_{m}_{byte_idx}_lo"));
                    b.assign(lo_ascii, nibble_to_lower_hex_exp(lo_nib));
                    hex_bytes.push(hi_ascii);
                    hex_bytes.push(lo_ascii);
                }
                let expected_hex_w = pack_bytes_var(&mut b, &hex_bytes, format!("expected_mint_hex_{m}_{half}"));
                let j = 2 * m + half;
                let got_hex_w = GlueExp::xor(
                    GlueExp::shr(GlueExp::var(json_win[1 + j]), 8),
                    GlueExp::shl(GlueExp::var(json_win[2 + j]), 56),
                );
                b.assert_eq(got_hex_w, GlueExp::var(expected_hex_w));
            }
        }

        //    6c. Exact key `","price_e6":` (bytes `73..86` of `json_win`).
        let w_73_81 = GlueExp::xor(
            GlueExp::shr(GlueExp::var(json_win[9]), 8),
            GlueExp::shl(GlueExp::var(json_win[10]), 56),
        );
        b.assert_eq(w_73_81, GlueExp::konst(u64::from_le_bytes(*b"\",\"price")));
        let w_81_89 = GlueExp::xor(
            GlueExp::shr(GlueExp::var(json_win[10]), 8),
            GlueExp::shl(GlueExp::var(json_win[11]), 56),
        );
        b.assert_eq(
            GlueExp::and(w_81_89, GlueExp::konst(0xFF_FFFF_FFFF)),
            GlueExp::konst(u64::from_le_bytes(*b"_e6\":\0\0\0")),
        );

        //    6d. Extract tail bytes `86..128` (`42` bytes) for `price_e6`, `,"timestamp":`, `timestamp`, `}`.
        let tb: Vec<VarId> = (0..42)
            .map(|i| {
                let pos = 86 + i;
                let v = b.sec_var(format!("json_tb_{i}"));
                b.assign(
                    v,
                    GlueExp::and(
                        GlueExp::shr(GlueExp::var(json_win[pos / 8]), 8 * (pos % 8)),
                        GlueExp::konst(0xFF),
                    ),
                );
                v
            })
            .collect();

        //    `price_e6`: first digit in `'1'..'9'` (positive, canonical no leading `'0'`), remaining
        //    active digits in `'0'..'9'`, accumulating `10 * acc + d == pub price_e6`.
        b.assert_lt(GlueExp::konst(0x30), GlueExp::var(tb[0]));
        b.assert_lt(GlueExp::var(tb[0]), GlueExp::konst(0x3A));
        let mut price_acc = b.sec_var("price_acc_0");
        b.assign(price_acc, GlueExp::and(GlueExp::var(tb[0]), GlueExp::konst(0x0F)));
        for i in 1..MAX_PRICE_DIGITS {
            let active = b.sec_var(format!("price_act_{i}"));
            b.assign(active, GlueExp::lt(GlueExp::konst(i as u64), GlueExp::var(price_len_var)));
            let is_dig = GlueExp::and(
                GlueExp::lt(GlueExp::konst(0x2F), GlueExp::var(tb[i])),
                GlueExp::lt(GlueExp::var(tb[i]), GlueExp::konst(0x3A)),
            );
            b.assert_zero(GlueExp::and(GlueExp::var(active), GlueExp::xor(is_dig, GlueExp::konst(1))));
            let next_acc = b.sec_var(format!("price_next_{i}"));
            let ten_acc = GlueExp::add(
                GlueExp::shl(GlueExp::var(price_acc), 3),
                GlueExp::shl(GlueExp::var(price_acc), 1),
            );
            b.assign(
                next_acc,
                GlueExp::add(ten_acc, GlueExp::and(GlueExp::var(tb[i]), GlueExp::konst(0x0F))),
            );
            price_acc = select_word_bool(&mut b, active, price_acc, next_acc, format!("price_acc_{i}"));
        }
        b.assert_eq(GlueExp::var(price_acc), GlueExp::var(price_var));

        //    6e. Immediate `,"timestamp":` delimiter at `tb[price_len .. price_len + 13]`,
        //        preventing any digit truncation on `price_e6`!
        let plen_m1 = b.sec_var("price_len_m1");
        b.assign(plen_m1, GlueExp::add(GlueExp::var(price_len_var), GlueExp::konst(u64::MAX)));
        let plen_masks = build_selector_masks(&mut b, plen_m1, MAX_PRICE_DIGITS, "plen_m");

        let mut delim_lo_cands = Vec::with_capacity(MAX_PRICE_DIGITS);
        let mut delim_hi_cands = Vec::with_capacity(MAX_PRICE_DIGITS);
        let mut ts_lo_cands = Vec::with_capacity(MAX_PRICE_DIGITS);
        let mut ts_hi_cands = Vec::with_capacity(MAX_PRICE_DIGITS);
        for len in 1..=MAX_PRICE_DIGITS {
            delim_lo_cands.push(pack_bytes_var(&mut b, &tb[len..len + 8], format!("delim_lo_{len}")));
            delim_hi_cands.push(pack_bytes_var(&mut b, &tb[len + 8..len + 13], format!("delim_hi_{len}")));
            ts_lo_cands.push(pack_bytes_var(&mut b, &tb[len + 13..len + 21], format!("ts_lo_{len}")));
            ts_hi_cands.push(pack_bytes_var(&mut b, &tb[len + 21..len + 26], format!("ts_hi_{len}")));
        }
        let got_delim_lo = mux_with_masks(&mut b, &plen_masks, &delim_lo_cands, "got_delim_lo");
        let got_delim_hi = mux_with_masks(&mut b, &plen_masks, &delim_hi_cands, "got_delim_hi");
        b.assert_eq(GlueExp::var(got_delim_lo), GlueExp::konst(u64::from_le_bytes(*b",\"timest")));
        b.assert_eq(GlueExp::var(got_delim_hi), GlueExp::konst(u64::from_le_bytes(*b"amp\":\0\0\0")));

        //    6f. `timestamp` (`1..=12` canonical ASCII digits) + immediate closing `}`!
        let ts_w0 = mux_with_masks(&mut b, &plen_masks, &ts_lo_cands, "ts_w0");
        let ts_w1 = mux_with_masks(&mut b, &plen_masks, &ts_hi_cands, "ts_w1");
        let tsb: Vec<VarId> = (0..MAX_TIMESTAMP_DIGITS + 1)
            .map(|i| {
                let src = if i < 8 { ts_w0 } else { ts_w1 };
                let sh = 8 * (i % 8);
                let v = b.sec_var(format!("ts_b_{i}"));
                b.assign(v, GlueExp::and(GlueExp::shr(GlueExp::var(src), sh), GlueExp::konst(0xFF)));
                v
            })
            .collect();

        b.assert_lt(GlueExp::konst(0x2F), GlueExp::var(tsb[0]));
        b.assert_lt(GlueExp::var(tsb[0]), GlueExp::konst(0x3A));
        // Forbid leading `'0'` when `ts_len > 1`.
        b.assert_zero(GlueExp::and(
            GlueExp::lt(GlueExp::konst(1), GlueExp::var(ts_len_var)),
            GlueExp::eq(GlueExp::var(tsb[0]), GlueExp::konst(b'0' as u64)),
        ));
        let mut ts_acc = b.sec_var("ts_acc_0");
        b.assign(ts_acc, GlueExp::and(GlueExp::var(tsb[0]), GlueExp::konst(0x0F)));
        for i in 1..MAX_TIMESTAMP_DIGITS {
            let active = b.sec_var(format!("ts_act_{i}"));
            b.assign(active, GlueExp::lt(GlueExp::konst(i as u64), GlueExp::var(ts_len_var)));
            let is_dig = GlueExp::and(
                GlueExp::lt(GlueExp::konst(0x2F), GlueExp::var(tsb[i])),
                GlueExp::lt(GlueExp::var(tsb[i]), GlueExp::konst(0x3A)),
            );
            b.assert_zero(GlueExp::and(GlueExp::var(active), GlueExp::xor(is_dig, GlueExp::konst(1))));
            let next_ts = b.sec_var(format!("ts_next_{i}"));
            let ten_ts = GlueExp::add(
                GlueExp::shl(GlueExp::var(ts_acc), 3),
                GlueExp::shl(GlueExp::var(ts_acc), 1),
            );
            b.assign(
                next_ts,
                GlueExp::add(ten_ts, GlueExp::and(GlueExp::var(tsb[i]), GlueExp::konst(0x0F))),
            );
            ts_acc = select_word_bool(&mut b, active, ts_acc, next_ts, format!("ts_acc_{i}"));
        }
        b.assert_eq(GlueExp::var(ts_acc), GlueExp::var(timestamp_var));

        let tslen_m1 = b.sec_var("ts_len_m1");
        b.assign(tslen_m1, GlueExp::add(GlueExp::var(ts_len_var), GlueExp::konst(u64::MAX)));
        let close_b = b.mux_select(tslen_m1, tsb[1..MAX_TIMESTAMP_DIGITS + 1].to_vec(), "close_brace");
        b.assert_eq(GlueExp::var(close_b), GlueExp::konst(b'}' as u64));

        // 7. Compile `GlueProgram` -> `CompiledGlue` and lower static claims into `(spine_circuit, Wiring)`.
        let compiled = b.build().compile()?;
        let base_circ = compiled.circuit();
        let base_inputs = base_circ.inputs();
        let base_wires = base_circ.wires();
        let mut spine_rows: Vec<Row> = base_circ.rows().to_vec();
        let mut pinned_claim_forms: Vec<Lin> = Vec::new();
        let mut static_wiring_fixed: Vec<(usize, bool)> = Vec::new();
        let mut static_wiring_equal: Vec<(usize, usize)> = Vec::new();

        for (lin, expected) in compiled.static_claims() {
            if lin.ws.is_empty() {
                if lin.c != *expected {
                    return Err(ZkTlsError::InvalidShape("unsatisfiable constant claim".into()));
                }
            } else if lin.ws.len() == 1 {
                static_wiring_fixed.push((lin.ws[0] as usize, *expected ^ lin.c));
            } else if lin.ws.len() == 2 && lin.c == *expected {
                static_wiring_equal.push((lin.ws[0] as usize, lin.ws[1] as usize));
            } else {
                let out_wire = base_wires + pinned_claim_forms.len();
                spine_rows.push(Row {
                    out: out_wire as u32,
                    a: Lin::zero(),
                    b: Lin::zero(),
                    c: lin.clone(),
                });
                pinned_claim_forms.push(lin.clone());
                static_wiring_fixed.push((out_wire, *expected));
            }
        }

        let spine_circuit = Circuit::from_rows(base_inputs, spine_rows, Vec::new())
            .map_err(|e| ZkTlsError::InvalidShape(format!("spine circuit error: {e:?}")))?;
        let seg_vars = XorAndZkCo::segment_vars(&spine_circuit);
        let spine_layout =
            Layout::new(&[("zktls", seg_vars)]).map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
        // Pre-warm `DOMAIN_GATE_TABLE` circuit digest once so `prove` / `verify` pay 0 ms for it.
        let _ = XorAndZkCo::new(&spine_layout, "zktls", &spine_circuit);

        Ok(Self {
            shape,
            compiled,
            spine_circuit,
            spine_layout,
            pinned_claim_forms,
            static_wiring_fixed,
            static_wiring_equal,
            commit_vars,
            prefix_vars,
            resp_nonce_vars,
            resp_aad_var,
            resp_ct_vars,
            resp_tag_vars,
            mint_vars,
            price_var,
            timestamp_var,
            req_hdr_end_var,
            hdr_end_var,
            json_off_var,
            price_len_var,
            ts_len_var,
            req_aead_in,
            resp_aead_in,
            blind_slice,
        })
    }

    pub fn stats(&self) -> GlueStats {
        self.compiled.stats()
    }

    pub fn compiled(&self) -> &CompiledGlue {
        &self.compiled
    }

    pub fn spine_circuit(&self) -> &Circuit {
        &self.spine_circuit
    }

    pub fn spine_layout(&self) -> &Layout {
        &self.spine_layout
    }

    /// Exact input-wire ranges of secret material (`client_key`, private request HTTP headers after
    /// `endpoint_prefix`, `server_key`, private response HTTP headers after `HTTP/1.1 200 OK\r\n`,
    /// and `blind`) for static zero-leakage circuit/wiring audits.
    pub fn private_wire_ranges(&self) -> Vec<(&'static str, Range<usize>)> {
        let resp_base = self.compiled.slice_input_base(self.resp_aead_in).expect("resp_aead_in base");
        let blind_base = self.compiled.slice_input_base(self.blind_slice).expect("blind base");
        let resp_pt_bit_base = resp_base + 7 * 64;
        let mut ranges = Vec::new();
        if let Some(req_slice) = self.req_aead_in {
            let req_base = self.compiled.slice_input_base(req_slice).expect("req_aead_in base");
            let req_pt_bit_base = req_base + 7 * 64;
            ranges.push(("client_key", req_base..req_base + 256));
            ranges.push(("req_nonce", req_base + 256..req_base + 352));
            ranges.push((
                "private_req_headers",
                req_pt_bit_base + 8 * self.shape.endpoint_prefix_len
                    ..req_pt_bit_base + 8 * (self.shape.req_pt_bytes - 1),
            ));
        }
        ranges.push(("server_key", resp_base..resp_base + 256));
        ranges.push((
            "private_resp_headers_and_body",
            resp_pt_bit_base + 8 * 17..resp_pt_bit_base + 8 * (self.shape.resp_pt_bytes - 1),
        ));
        ranges.push(("session_blind", blind_base..blind_base + 256));
        ranges
    }

    /// Build public inputs for `statement` (validating statement fields and canonical lengths).
    pub fn public_inputs(&self, statement: &ZkTlsStatement) -> Result<GluePublicInputs, ZkTlsError> {
        statement.validate(&self.shape)?;
        let prefix_words = self.shape.endpoint_prefix_len.div_ceil(8);
        let resp_pt_words = self.shape.resp_pt_bytes.div_ceil(8);
        let commit_w = bytes_to_words_le(&statement.session_commitment, 4);
        let prefix_w = bytes_to_words_le(&statement.endpoint_prefix, prefix_words);
        let resp_nonce_w = bytes_to_words_le(&statement.resp_nonce, 2);
        let resp_ct_w = bytes_to_words_le(&statement.resp_ciphertext, resp_pt_words);
        let resp_tag_w = bytes_to_words_le(&statement.resp_tag, 2);
        let mint_w = bytes_to_words_le(&statement.quote.mint, 4);

        let mut pub_in = GluePublicInputs::default();
        for (i, &v) in self.commit_vars.iter().enumerate() {
            pub_in.vars.insert(v, commit_w[i]);
        }
        for (i, &v) in self.prefix_vars.iter().enumerate() {
            pub_in.vars.insert(v, prefix_w[i]);
        }
        pub_in.vars.insert(self.resp_nonce_vars[0], resp_nonce_w[0]);
        pub_in.vars.insert(self.resp_nonce_vars[1], resp_nonce_w[1]);
        pub_in.vars.insert(self.resp_aad_var, aad_word_u64(&statement.resp_aad));
        for (i, &v) in self.resp_ct_vars.iter().enumerate() {
            pub_in.vars.insert(v, resp_ct_w[i]);
        }
        pub_in.vars.insert(self.resp_tag_vars[0], resp_tag_w[0]);
        pub_in.vars.insert(self.resp_tag_vars[1], resp_tag_w[1]);
        for (i, &v) in self.mint_vars.iter().enumerate() {
            pub_in.vars.insert(v, mint_w[i]);
        }
        pub_in.vars.insert(self.price_var, statement.quote.price_e6);
        pub_in.vars.insert(self.timestamp_var, statement.quote.timestamp as u64);
        Ok(pub_in)
    }

    /// Scan `witness` to locate the canonical angelic `@witness` HTTP/JSON offsets.
    pub fn scan_offsets(&self, witness: &ZkTlsWitness) -> Result<ZkTlsOffsets, ZkTlsError> {
        if witness.req_inner_plaintext.len() != self.shape.req_pt_bytes {
            return Err(ZkTlsError::Witness("req_inner_plaintext length mismatch".into()));
        }
        if witness.resp_inner_plaintext.len() != self.shape.resp_pt_bytes {
            return Err(ZkTlsError::Witness("resp_inner_plaintext length mismatch".into()));
        }
        let req_hdr_end = if self.shape.req_pt_bytes > 0 {
            let req_body = &witness.req_inner_plaintext[..self.shape.req_pt_bytes - 1];
            let min_req_crlf = self.shape.endpoint_prefix_len.saturating_sub(2);
            req_body
                .get(min_req_crlf..)
                .and_then(|s| s.windows(4).position(|w| w == b"\r\n\r\n"))
                .map(|p| (min_req_crlf + p) as u64)
                .ok_or_else(|| ZkTlsError::Witness("missing \\r\\n\\r\\n in req_inner_plaintext".into()))?
        } else {
            0
        };

        let resp_body = &witness.resp_inner_plaintext[..self.shape.resp_pt_bytes - 1];
        let hdr_end = resp_body
            .get(15..)
            .and_then(|s| s.windows(4).position(|w| w == b"\r\n\r\n"))
            .map(|p| 15 + p)
            .ok_or_else(|| ZkTlsError::Witness("missing \\r\\n\\r\\n after HTTP status line".into()))?;

        let after_hdr = hdr_end + 4;
        let json_off = resp_body
            .get(after_hdr..)
            .and_then(|s| s.windows(9).position(|w| w == b"{\"mint\":\""))
            .map(|p| after_hdr + p)
            .ok_or_else(|| ZkTlsError::Witness("missing canonical {\"mint\":\" after \\r\\n\\r\\n".into()))?;

        let price_start = json_off + 86;
        let price_slice = resp_body
            .get(price_start..)
            .ok_or_else(|| ZkTlsError::Witness("truncated JSON before price_e6".into()))?;
        let price_len = price_slice
            .iter()
            .position(|&c| c == b',')
            .filter(|&n| (1..=MAX_PRICE_DIGITS).contains(&n))
            .ok_or_else(|| ZkTlsError::Witness("invalid price_e6 decimal length".into()))?;

        let ts_start = price_start + price_len + 13;
        let ts_slice = resp_body
            .get(ts_start..)
            .ok_or_else(|| ZkTlsError::Witness("truncated JSON before timestamp".into()))?;
        let ts_len = ts_slice
            .iter()
            .position(|&c| c == b'}')
            .filter(|&n| (1..=MAX_TIMESTAMP_DIGITS).contains(&n))
            .ok_or_else(|| ZkTlsError::Witness("invalid timestamp decimal length".into()))?;

        Ok(ZkTlsOffsets {
            req_hdr_end_byte: req_hdr_end,
            hdr_end_byte: hdr_end as u64,
            json_byte_offset: json_off as u64,
            price_len: price_len as u64,
            ts_len: ts_len as u64,
        })
    }

    /// Build `(GluePublicInputs, GlueWitness)` with explicit angelic `offsets` (used both by
    /// honest proving and by adversarial header-smuggling / truncation falsifier tests).
    pub fn inputs_and_witness_with_offsets(
        &self,
        statement: &ZkTlsStatement,
        witness: &ZkTlsWitness,
        offsets: ZkTlsOffsets,
    ) -> Result<(GluePublicInputs, GlueWitness), ZkTlsError> {
        if witness.req_inner_plaintext.len() != self.shape.req_pt_bytes
            || witness.resp_inner_plaintext.len() != self.shape.resp_pt_bytes
        {
            return Err(ZkTlsError::Witness("inner plaintext length mismatch".into()));
        }
        let pub_in = self.public_inputs(statement)?;
        let req_pt_words = self.shape.req_pt_bytes.div_ceil(8);
        let resp_pt_words = self.shape.resp_pt_bytes.div_ceil(8);

        let mut resp_in = bytes_to_words_le(&witness.server_key, 4);
        resp_in.extend(bytes_to_words_le(&statement.resp_nonce, 2));
        resp_in.push(aad_word_u64(&statement.resp_aad));
        resp_in.extend(bytes_to_words_le(&witness.resp_inner_plaintext, resp_pt_words));

        let mut wit = GlueWitness::default();
        if let Some(req_slice) = self.req_aead_in {
            let mut req_in = bytes_to_words_le(&witness.client_key, 4);
            req_in.extend(bytes_to_words_le(&witness.req_nonce, 2));
            req_in.push(aad_word_u64(&witness.req_aad));
            req_in.extend(bytes_to_words_le(&witness.req_inner_plaintext, req_pt_words));
            wit.slices.insert(req_slice, req_in);
        }
        if let Some(req_hdr_var) = self.req_hdr_end_var {
            wit.vars.insert(req_hdr_var, offsets.req_hdr_end_byte);
        }
        wit.slices.insert(self.resp_aead_in, resp_in);
        wit.slices.insert(self.blind_slice, bytes_to_words_le(&witness.blind, 4));
        wit.vars.insert(self.hdr_end_var, offsets.hdr_end_byte);
        wit.vars.insert(self.json_off_var, offsets.json_byte_offset);
        wit.vars.insert(self.price_len_var, offsets.price_len);
        wit.vars.insert(self.ts_len_var, offsets.ts_len);
        Ok((pub_in, wit))
    }

    /// Build `(GluePublicInputs, GlueWitness)` by scanning canonical HTTP/JSON offsets from `witness`.
    pub fn inputs_and_witness(
        &self,
        statement: &ZkTlsStatement,
        witness: &ZkTlsWitness,
    ) -> Result<(GluePublicInputs, GlueWitness), ZkTlsError> {
        let offsets = self.scan_offsets(witness)?;
        self.inputs_and_witness_with_offsets(statement, witness, offsets)
    }

    /// Fast local witness satisfaction check across all circuit rows, fixed bits, and assertions.
    pub fn check_witness(&self, statement: &ZkTlsStatement, witness: &ZkTlsWitness) -> Result<bool, ZkTlsError> {
        let Ok(offsets) = self.scan_offsets(witness) else {
            return Ok(false);
        };
        let (pub_in, wit) = self.inputs_and_witness_with_offsets(statement, witness, offsets)?;
        Ok(self.compiled.check_witness(&pub_in, &wit)?)
    }

    /// Construct the exact `dsig_slab::wiring::Wiring` for `statement` on [`Self::spine_layout`].
    pub fn spine_wiring_for(&self, statement: &ZkTlsStatement) -> Result<Wiring, ZkTlsError> {
        let pub_in = self.public_inputs(statement)?;
        let inst = self.compiled.instance(&pub_in)?;
        let co = XorAndZkCo::new(&self.spine_layout, "zktls", &self.spine_circuit)
            .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
        let mut wiring = Wiring::default();
        for &(w_idx, bit) in &inst.fixed {
            wiring.fix(co.position(&self.spine_layout, w_idx as usize), bit);
        }
        for &(w_idx, bit) in &self.static_wiring_fixed {
            wiring.fix(co.position(&self.spine_layout, w_idx), bit);
        }
        for &(w0, w1) in &self.static_wiring_equal {
            wiring.equal(
                co.position(&self.spine_layout, w0),
                co.position(&self.spine_layout, w1),
            );
        }
        Ok(wiring)
    }

    /// Evaluate the full wire vector of [`Self::spine_circuit`] on `(statement, witness)`.
    pub fn spine_witness_wires(
        &self,
        statement: &ZkTlsStatement,
        witness: &ZkTlsWitness,
    ) -> Result<Vec<bool>, ZkTlsError> {
        let (pub_in, wit) = self.inputs_and_witness(statement, witness)?;
        if !self.compiled.check_witness(&pub_in, &wit)? {
            return Err(ZkTlsError::Witness(
                "witness does not satisfy TLS 1.3 / HTTP / JSON constraints".into(),
            ));
        }
        let mut w_spine = self.compiled.witness_wires(&pub_in, &wit)?;
        w_spine.reserve(self.pinned_claim_forms.len());
        for lin in &self.pinned_claim_forms {
            let bit = lin.eval(&w_spine);
            w_spine.push(bit);
        }
        debug_assert!(self.spine_circuit.sat(&w_spine));
        Ok(w_spine)
    }

    /// Prove `(statement, witness)` in zero-knowledge on `ZkSlabProver` (`XorAndZkCo` +
    /// `WiringZk`) under the default [`BinZkProfile::Everyday80`] profile, absorbing the
    /// canonical length-framed `statement` in Round 0.
    pub fn prove(
        &self,
        statement: &ZkTlsStatement,
        witness: &ZkTlsWitness,
        rng: &mut XofRng,
    ) -> Result<ZkTlsReceipt, ZkTlsError> {
        self.prove_with_profile(statement, witness, BinZkProfile::Everyday80, rng)
    }

    /// Prove `(statement, witness)` in zero-knowledge on `ZkSlabProver` (`XorAndZkCo` +
    /// `WiringZk`) under `profile` ([`BinZkProfile::Everyday80`] or [`BinZkProfile::Standard128`]).
    pub fn prove_with_profile(
        &self,
        statement: &ZkTlsStatement,
        witness: &ZkTlsWitness,
        profile: BinZkProfile,
        rng: &mut XofRng,
    ) -> Result<ZkTlsReceipt, ZkTlsError> {
        let w_spine = self.spine_witness_wires(statement, witness)?;
        let wiring = self.spine_wiring_for(statement)?;
        let co = XorAndZkCo::new(&self.spine_layout, "zktls", &self.spine_circuit)
            .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
        let wz = WiringZk(&wiring);
        let shapes = vec![
            ZkCoProver::mask_degrees(&co, &self.spine_layout),
            ZkCoProver::mask_degrees(&wz, &self.spine_layout),
        ];

        let mut data = vec![0u64; self.spine_layout.words()];
        co.fill(&self.spine_layout, &w_spine, &mut data, rng);

        let stmt_bytes = statement.statement_bytes(&self.shape);
        let mut t = BinTranscript::new(ZKTLS_ZK_DOMAIN);
        let mut prover = ZkSlabProver::commit_with_profile(
            self.spine_layout.clone(),
            &data,
            &shapes,
            &stmt_bytes,
            profile,
            rng,
            &mut t,
        )
        .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
        let co_proof = prover
            .run(&co, rng, &mut t)
            .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
        let wiring_proof = prover
            .run(&wz, rng, &mut t)
            .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
        let opening = prover
            .open(&mut t)
            .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;

        Ok(ZkTlsReceipt { co_proof, wiring_proof, opening })
    }

    /// Verify a [`ZkTlsReceipt`] against `statement` under the default
    /// [`BinZkProfile::Everyday80`] profile.
    pub fn verify(&self, statement: &ZkTlsStatement, receipt: &ZkTlsReceipt) -> Result<(), ZkTlsError> {
        self.verify_with_profile(statement, BinZkProfile::Everyday80, receipt)
    }

    /// Verify a [`ZkTlsReceipt`] against `statement`, strictly enforcing `profile` (rejecting
    /// any profile downgrade or mismatch before absorbing the commitment).
    pub fn verify_with_profile(
        &self,
        statement: &ZkTlsStatement,
        profile: BinZkProfile,
        receipt: &ZkTlsReceipt,
    ) -> Result<(), ZkTlsError> {
        let wiring = self.spine_wiring_for(statement)?;
        let co = XorAndZkCo::new(&self.spine_layout, "zktls", &self.spine_circuit)
            .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
        let wz = WiringZk(&wiring);
        let shapes = vec![
            ZkCoProver::mask_degrees(&co, &self.spine_layout),
            ZkCoProver::mask_degrees(&wz, &self.spine_layout),
        ];

        let stmt_bytes = statement.statement_bytes(&self.shape);
        let mut t = BinTranscript::new(ZKTLS_ZK_DOMAIN);
        let mut verifier = ZkSlabVerifier::new_with_profile(
            self.spine_layout.clone(),
            &shapes,
            &receipt.opening,
            &stmt_bytes,
            profile,
            &mut t,
        )
        .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
        verifier
            .run(&co, &receipt.co_proof, &mut t)
            .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
        verifier
            .run(&wz, &receipt.wiring_proof, &mut t)
            .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))?;
        verifier
            .finish(&receipt.opening, &mut t)
            .map_err(|e| ZkTlsError::Spine(format!("{e:?}")))
    }

    /// Prove `(statement, witness)` on the same compiled circuit via [`panzk_voleith::prove`]
    /// (e.g. `Params::qrom_s()` or `Params::faest_128s()`).
    pub fn prove_vole(
        &self,
        params: &Params,
        statement: &ZkTlsStatement,
        witness: &ZkTlsWitness,
        seed: [u8; 32],
    ) -> Result<VoleProof, ZkTlsError> {
        let (pub_in, wit) = self.inputs_and_witness(statement, witness)?;
        Ok(self.compiled.prove(params, &pub_in, &wit, seed)?)
    }

    /// Verify a VOLE-in-the-head proof against `statement`.
    pub fn verify_vole(
        &self,
        params: &Params,
        statement: &ZkTlsStatement,
        proof: &VoleProof,
    ) -> Result<(), ZkTlsError> {
        let pub_in = self.public_inputs(statement)?;
        Ok(self.compiled.verify(params, &pub_in, proof)?)
    }

    /// Encoded proof byte count for a VOLE-in-the-head proof.
    pub fn vole_proof_bytes(
        &self,
        params: &Params,
        statement: &ZkTlsStatement,
        proof: &VoleProof,
    ) -> Result<usize, ZkTlsError> {
        let pub_in = self.public_inputs(statement)?;
        Ok(self.compiled.proof_bytes(params, &pub_in, proof)?)
    }
}

/// Helper to construct a canonical TLS 1.3 `(ZkTlsStatement, ZkTlsWitness)` session pair from
/// endpoint prefix, secret HTTP request headers, response HTTP headers, and an [`OracleQuote`].
#[allow(clippy::too_many_arguments)]
pub fn build_tls13_oracle_session(
    shape: &ZkTlsShape,
    endpoint_prefix: &[u8],
    secret_req_headers: &[u8],
    resp_headers: &[u8],
    quote: OracleQuote,
    server_key: [u8; 32],
    client_key: [u8; 32],
    blind: [u8; 32],
    req_nonce: [u8; 12],
    resp_nonce: [u8; 12],
) -> Result<(ZkTlsStatement, ZkTlsWitness), ZkTlsError> {
    shape.validate()?;
    if endpoint_prefix.len() != shape.endpoint_prefix_len {
        return Err(ZkTlsError::InvalidStatement("endpoint_prefix length mismatch".into()));
    }
    let json = quote.canonical_json()?;

    let (req_pt, req_aad, session_commitment_fn_req_tag) = if shape.req_pt_bytes > 0 {
        let mut req_pt = Vec::with_capacity(shape.req_pt_bytes);
        req_pt.extend_from_slice(endpoint_prefix);
        req_pt.extend_from_slice(secret_req_headers);
        if !req_pt.ends_with(b"\r\n") {
            req_pt.extend_from_slice(b"\r\n");
        }
        req_pt.extend_from_slice(b"\r\n");
        if req_pt.len() + 1 > shape.req_pt_bytes {
            return Err(ZkTlsError::InvalidShape("secret_req_headers exceed req_pt_bytes".into()));
        }
        req_pt.resize(shape.req_pt_bytes - 1, b' ');
        req_pt.push(TLS13_APP_DATA_CONTENT_TYPE);
        let req_aad = tls13_record_aad(shape.req_pt_bytes)?;
        let (_, req_tag) = chacha20_poly1305_encrypt(&client_key, &req_nonce, &req_aad, &req_pt);
        (req_pt, req_aad, Some(req_tag))
    } else {
        (Vec::new(), [0u8; 5], None)
    };

    // Build `resp_inner_plaintext`: `HTTP/1.1 200 OK\r\n || resp_headers || \r\n || json || spaces || 0x17`.
    let mut resp_pt = Vec::with_capacity(shape.resp_pt_bytes);
    resp_pt.extend_from_slice(b"HTTP/1.1 200 OK\r\n");
    resp_pt.extend_from_slice(resp_headers);
    if !resp_headers.is_empty() && !resp_pt.ends_with(b"\r\n") {
        resp_pt.extend_from_slice(b"\r\n");
    }
    resp_pt.extend_from_slice(b"\r\n");
    resp_pt.extend_from_slice(&json);
    if resp_pt.len() + 1 > shape.resp_pt_bytes {
        return Err(ZkTlsError::InvalidShape("HTTP response + JSON exceed resp_pt_bytes".into()));
    }
    resp_pt.resize(shape.resp_pt_bytes - 1, b' ');
    resp_pt.push(TLS13_APP_DATA_CONTENT_TYPE);

    let resp_aad = tls13_record_aad(shape.resp_pt_bytes)?;
    let (resp_ciphertext, resp_tag) =
        chacha20_poly1305_encrypt(&server_key, &resp_nonce, &resp_aad, &resp_pt);
    let session_commitment = match session_commitment_fn_req_tag {
        Some(req_tag) => compute_session_commitment(&server_key, &client_key, &req_tag, &blind),
        None => compute_single_key_commitment(&server_key, &blind),
    };

    let statement = ZkTlsStatement {
        session_commitment,
        endpoint_prefix: endpoint_prefix.to_vec(),
        resp_nonce,
        resp_aad,
        resp_ciphertext,
        resp_tag,
        quote,
    };
    let witness = ZkTlsWitness {
        server_key,
        client_key,
        blind,
        req_nonce,
        req_aad,
        req_inner_plaintext: req_pt,
        resp_inner_plaintext: resp_pt,
    };
    Ok((statement, witness))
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

struct WordChaChaPolyLayout {
    key: [usize; 4],
    nonce_w: [usize; 2],
    otk_intermediates: Vec<usize>,
    otk: [usize; 4],
    enc_blocks: Vec<EncBlockLayout>,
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

fn build_word_chacha_poly_system(aad: &[u8], ct: &[u8]) -> (WordSystem, WordChaChaPolyLayout) {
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
    nonce: &[u8; 12],
    ct: &[u8],
    tag: &[u8; 16],
) -> Wiring {
    let mut w = Wiring::default();

    // 1. Public nonce (`nonce_w[0] = (0u32, nonce[0])`, `nonce_w[1] = (nonce[1], nonce[2])`)
    //    and per-encryption-block counter words `ctr_nonce0 = (counter, nonce[0])`.
    let n0 = u32::from_le_bytes(nonce[0..4].try_into().unwrap()) as u64;
    let n1 = u32::from_le_bytes(nonce[4..8].try_into().unwrap()) as u64;
    let n2 = u32::from_le_bytes(nonce[8..12].try_into().unwrap()) as u64;
    w.fix_word(word_co.bit_position(spine_layout, wlayout.nonce_w[0], 0), n0 << 32, 64);
    w.fix_word(word_co.bit_position(spine_layout, wlayout.nonce_w[1], 0), n1 | (n2 << 32), 64);
    for (blk_idx, enc_blk) in wlayout.enc_blocks.iter().enumerate() {
        let counter = (blk_idx + 1) as u32 as u64;
        w.fix_word(word_co.bit_position(spine_layout, enc_blk.ctr_nonce0, 0), counter | (n0 << 32), 64);
    }

    // 2. Public ciphertext bytes on ChaCha20 encryption blocks `1..=n_enc`.
    for (byte_idx, &cb) in ct.iter().enumerate() {
        let blk_idx = byte_idx / 64;
        let in_blk = byte_idx % 64;
        let word_idx = wlayout.enc_blocks[blk_idx].ct_words[in_blk / 8];
        w.fix_word(word_co.bit_position(spine_layout, word_idx, 8 * (in_blk % 8)), cb as u64, 8);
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
    out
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

    let (word_sys, wlayout) = build_word_chacha_poly_system(aad, ct);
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

    if !word_sys.eval_check(&words) {
        return Err(ZkTlsError::Witness("word-spine ChaCha20-Poly1305 constraints failed".into()));
    }

    let wiring = build_word_chacha_poly_wiring(
        &spine_layout,
        &word_co,
        &intmul_co,
        &wlayout,
        nonce,
        ct,
        tag,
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
    let stmt_bytes = word_aead_statement_bytes(nonce, aad, ct, tag, pt.len());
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
    if pt_len != ct.len() {
        return Err(ZkTlsError::InvalidStatement(format!(
            "pt_len {pt_len} != ct.len() {}",
            ct.len()
        )));
    }
    let (word_sys, wlayout) = build_word_chacha_poly_system(aad, ct);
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
        nonce,
        ct,
        tag,
    );
    let wz = WiringZk(&wiring);

    let shapes = vec![
        ZkCoProver::mask_degrees(&word_co, &spine_layout),
        ZkCoProver::mask_degrees(&intmul_co, &spine_layout),
        ZkCoProver::mask_degrees(&wz, &spine_layout),
    ];
    let stmt_bytes = word_aead_statement_bytes(nonce, aad, ct, tag, pt_len);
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
    let (word_sys, wlayout) = build_word_chacha_poly_system(aad, ct);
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
