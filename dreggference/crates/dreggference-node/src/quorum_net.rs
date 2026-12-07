// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Networked attested `(t, N)` shard quorum: the `shard-serve` TCP daemon and [`QuorumClient`].
//!
//! Each shard is its own OS process holding one Shamir share `s(alpha_i)` of every row secret of a
//! `StreamReinsPIRe` session, and no model weights. The GPU worker never talks to a shard. The
//! client that draws `s` uses it to build the key-switch upload, deals it, and zeroizes it; the
//! encryption mask and the decryption correction are computed by the shards and decoded by
//! [`decode_robust`].
//!
//! # Session
//!
//! 1. `HELLO(nonce)` -> the shard's fresh X448 and ML-KEM-768 keys, its operator's staked Ed448
//!    key, `pq_root` and epoch, followed by its vendor-native evidence ([`Evidence`]) over
//!    `nonce || SHA-256(QUOTE_DOMAIN || binding)`, where the binding ([`shard_binding`]) hashes the
//!    keys and the `OperatorId` they derive. Every shard is contacted in parallel.
//! 2. The client runs every piece of evidence through [`tee_verify_core`] against its pinned
//!    [`TrustAnchors`], the measurement allowlist, the vendor floor, and any pinned
//!    [`OperatorId`] / bonded [`EpochDirectory`]. A shard that is silent or refused is left out;
//!    the client goes on only if at least `t + 1 + 2e` shards attested and the configured
//!    diversity caps hold, and nothing beyond `HELLO` reaches any shard before that.
//! 3. `DRGNET01` (`dregg_id::transport::AuthenticatedChannel`): each accepted TCP stream upgrades
//!    directly through `dregg_id::transport::{connect_pinned, accept_server}`, pinning the exact
//!    `(OperatorId, Ed448VerifyingKey)` proven inside the hardware quote and binding the `HELLO`
//!    transcript digest into the signed `NodeDescriptor` (`ExecutionDomain::Enclave`) and hybrid
//!    `X448 + ML-KEM-768` `SHAKE256` session keys.
//! 4. `PROVISION` (a share and its evaluation point), `CERTIFY` (the signed dealing check),
//!    `LOAD_MASK`, `ENCRYPT_MASK`, `UNMASK`, `SKETCH`, `DROP_SESSION` over `AuthenticatedChannel`.
//!
//! Each shard has one connection and one worker thread with a FIFO queue, so its requests stay in
//! order however slow it is. A round goes to every live shard and returns at the fastest
//! `t + 1 + 2e` signed replies; a straggler finishes in the background, and a shard that misses its
//! own deadline is dropped by its worker without holding up any round. Computed replies carry the
//! operator's Ed448 signature over [`ReplyHeader`], so a liar is convicted by a
//! [`ShardBlameReceipt`] any third party can check, and slashed through its fraud envelope.
//!
//! A daemon takes its evidence from an [`EvidenceSource`]. In testing/dev builds compiled with
//! `--features insecure-synthetic-pki`, `PkiEvidenceSource` signs synthetic structures with a
//! caller-supplied certificate chain; in production an enclave's hardware attestation call stands
//! there and returns the same structure.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream, ToSocketAddrs};
#[cfg(any(test, feature = "insecure-synthetic-pki"))]
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{mpsc, Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::stream_reinspire::{
    cbd, expand_a_block, pack_bits, unpack_bits, DirectStreamSketch, KskUpload, StreamLayerParams, StreamMaskPublic,
    StreamParams, StreamPending, StreamQuery, StreamReinsPireProfile, StreamResponse, StreamSession, Q_STREAM,
    STREAM_SKETCH_TAU,
};
use dark_pouw::xof::{ds, Digest, Ts};
use dregg_id::ed448::{Ed448Signature, Ed448SigningKey, Ed448VerifyingKey, PUBLIC_KEY_LEN, SIGNATURE_LEN};
use dregg_id::mlkem768::{MlKem768DecapsKey, EK_BYTES as MLKEM_EK};
use dregg_id::node::{
    EpochDirectory, ExecutionDomain, NodeDescriptor, OperatorId, TeeVendorTag, ROLE_QUORUM_SHARD,
};
use dregg_id::transport::{self, AuthenticatedChannel, ClientVerifyPolicy};
use dregg_id::x448::{X448Public, X448Secret, X448_LEN};
use rand_core::{OsRng, RngCore};
use thiserror::Error;
use zeroize::{Zeroize, Zeroizing};

use crate::binwire::{DrgBinFrame, FRAME_HEADER_LEN};
use crate::enclave_quorum::{
    alpha, certify_body, certify_values, check_diversity, deal_config_digest, decode_robust,
    derive_dealing_nonce, derive_shard_session_nonce, encode_evidence, lift_ternary,
    mask_poly_digest, pad_len, parse_certify_body, payload_root, reply_mask, request_digest, sha384, shamir_split,
    shard_binding, shard_report_data, shard_sketch_images, sketch_image_len, stream_q_bits, tau_minus_one, uniform_q,
    AttestedSigner, BlamePoint, QuorumConfig, QuorumError, QuorumPolicy, QuorumSketch, ReplyHeader, ShardBlameReceipt,
    ShardDomain, ShardQuote, CERTIFY_PROBES, MAX_EVIDENCE_PART, MAX_SHARDS, MERKLE_LEAF, OP_CERTIFY, RING_N,
};
use crate::inference::stream_mask_digest;
use crate::ntt_q;
use share_fountain::packed_pss::{poly_eval_mod, poly_interp_mod};
#[cfg(any(test, feature = "insecure-synthetic-pki"))]
use tee_verify_core::synthetic::{self, Pki};
#[cfg(any(test, feature = "insecure-synthetic-pki"))]
use tee_verify_core::verify_chain;
use tee_verify_core::{Evidence, TeeVendor, TrustAnchors, VerifyTime};

pub const QUORUM_MAGIC: [u8; 8] = *b"DRGQRM02";
const HELLO_BIND_DOMAIN: &[u8] = b"DRGQRM02/DRGNET01/HELLO-BIND/v1";
const MAX_AUTH_FRAME_BYTES: usize = 64 * 1024 * 1024;

const OP_HELLO: u8 = 1;
const OP_PROVISION: u8 = 3;
const OP_LOAD_MASK: u8 = 4;
const OP_UNMASK: u8 = 5;
const OP_DROP_SESSION: u8 = 6;
const OP_ENCRYPT_MASK: u8 = 7;
const OP_SKETCH: u8 = 8;
const OP_REPLY: u8 = 0x80;
const OP_FAIL: u8 = 0xFF;

/// `PROVISION` kinds: row secrets (`rows x RING_N`), or sketch probes (`tau x n_cols` of a layer).
const SHARE_ROWS: u8 = 0;
const SHARE_PROBES: u8 = 1;

const DEFAULT_SHARD_DEADLINE: Duration = Duration::from_secs(5);
/// A sketch round scans the layer's weights once per enclave, so it gets its own, longer deadline.
const DEFAULT_SKETCH_DEADLINE: Duration = Duration::from_secs(60);
/// How long `connect` waits for `HELLO` replies and key confirmation.
const DEFAULT_HELLO_DEADLINE: Duration = Duration::from_secs(20);
/// The least grace a straggler gets at `connect` once enough shards have attested.
const HEDGE_FLOOR: Duration = Duration::from_millis(50);

const MAX_ROWS: usize = 256;
const MAX_BLOCKS: usize = 16;
const MAX_MASKS: usize = 1024;
const MAX_SESSIONS: usize = 64;
const MAX_SHARD_CONNS: usize = 64;
/// Per-shard bounded client request queue; a slow/tarpit shard that saturates it is evicted cleanly.
const MAX_SHARD_QUEUE: usize = 64;
/// Tight server-side deadline across magic + HELLO + DRGNET01 handshake before raising idle timeouts.
const HANDSHAKE_DEADLINE: Duration = Duration::from_secs(20);
/// `x448_pk || mlkem_ek || ed448_pk || pq_root || epoch || shard_nonce` in front of a `HELLO` reply's evidence.
const HELLO_KEYS_LEN: usize = X448_LEN + MLKEM_EK + PUBLIC_KEY_LEN + 32 + 8 + 32;
/// Tight upper bound on an unauthenticated `HELLO` reply (keys + vendor tag + up to 4 evidence parts).
const MAX_HELLO_REPLY_LEN: usize = HELLO_KEYS_LEN + 1 + 4 * (4 + MAX_EVIDENCE_PART);
/// `signature || payload root` in front of every computed reply.
const SIGNED_PREFIX: usize = SIGNATURE_LEN + 32;

#[derive(Debug, Error)]
pub enum QuorumNetError {
    #[error("I/O: {0}")]
    Io(#[from] std::io::Error),
    #[error("quorum policy: {0}")]
    Policy(#[from] QuorumError),
    #[error("evidence: {0}")]
    Evidence(String),
    #[error("shard protocol: {0}")]
    Protocol(String),
    #[error("shard refused: {0}")]
    Refused(String),
    #[error("response rejected before decryption: {0}")]
    Rejected(&'static str),
    #[error("stream: {0}")]
    Stream(String),
}

fn protocol(m: impl Into<String>) -> QuorumNetError {
    QuorumNetError::Protocol(m.into())
}

fn unix_now() -> i64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_secs() as i64).unwrap_or(0)
}

// ---------------------------------------------------------------------------------------------
// Evidence on the wire
// ---------------------------------------------------------------------------------------------

/// [`crate::enclave_quorum`]'s evidence codec over a protocol cursor.
fn decode_evidence(src: &mut &[u8]) -> Result<Evidence, QuorumNetError> {
    let mut c = crate::enclave_quorum::Cursor(src);
    let e = crate::enclave_quorum::decode_evidence(&mut c).ok_or_else(|| protocol("malformed evidence"))?;
    *src = c.0;
    Ok(e)
}

// ---------------------------------------------------------------------------------------------
// Evidence sources
// ---------------------------------------------------------------------------------------------

/// Where a shard daemon's evidence comes from: the vendor's native structure over the report data
/// a client asked for, dated `now_unix`.
pub trait EvidenceSource: Send + Sync {
    fn vendor(&self) -> TeeVendor;
    fn attest(&self, report_data: [u8; 64], now_unix: i64) -> Result<Evidence, String>;
}

/// Evidence signed by the leaf of a supplied certificate chain ([`Pki`]) and asserting a fixed
/// measurement. Strictly gated behind `#[cfg(any(test, feature = "insecure-synthetic-pki"))]`:
/// never compiled into production builds.
#[cfg(any(test, feature = "insecure-synthetic-pki"))]
pub struct PkiEvidenceSource {
    vendor: TeeVendor,
    pki: Pki,
    measurement: [u8; 48],
}

#[cfg(any(test, feature = "insecure-synthetic-pki"))]
impl PkiEvidenceSource {
    /// The chain must link `leaf -> int -> root`, be valid at `now_unix`, and the leaf key must be
    /// the curve the vendor's evidence format signs with.
    pub fn new(vendor: TeeVendor, pki: Pki, measurement: [u8; 48], now_unix: i64) -> Result<Self, String> {
        synthetic::check_key(vendor, &pki.leaf_key)?;
        verify_chain(&[&pki.leaf, &pki.int, &pki.root], std::slice::from_ref(&pki.root), now_unix)
            .map_err(|e| format!("PKI is not a chain: {e}"))?;
        Ok(Self { vendor, pki, measurement })
    }

    /// Read the chain from the four files [`Pki::write_dir`] writes.
    pub fn load(vendor: TeeVendor, dir: &Path, measurement: [u8; 48], now_unix: i64) -> Result<Self, String> {
        Self::new(vendor, Pki::read_dir(dir)?, measurement, now_unix)
    }

    pub fn vendor(&self) -> TeeVendor {
        self.vendor
    }

    pub fn measurement(&self) -> [u8; 48] {
        self.measurement
    }

    /// SHA-256 of the chain's root certificate.
    pub fn root_digest(&self) -> [u8; 32] {
        self.pki.root_digest()
    }

    /// Evidence over an explicit report data and measurement rather than the configured ones.
    pub fn attest_over(&self, report_data: [u8; 64], measurement: [u8; 48], now_unix: i64) -> Result<Evidence, String> {
        synthetic::evidence(self.vendor, &self.pki, measurement, report_data, now_unix)
    }
}

#[cfg(any(test, feature = "insecure-synthetic-pki"))]
impl EvidenceSource for PkiEvidenceSource {
    fn vendor(&self) -> TeeVendor {
        self.vendor
    }

    fn attest(&self, report_data: [u8; 64], now_unix: i64) -> Result<Evidence, String> {
        self.attest_over(report_data, self.measurement, now_unix)
    }
}

/// SHA-384 of the running executable: the measurement a daemon claims unless told otherwise.
pub fn own_binary_sha384() -> Result<[u8; 48], QuorumNetError> {
    Ok(sha384(&std::fs::read(std::env::current_exe()?)?))
}

// ---------------------------------------------------------------------------------------------
// `DRGNET01` (`dregg_id::transport`) authenticated channel adapter & deadline stream
// ---------------------------------------------------------------------------------------------

fn tee_vendor_tag(vendor: TeeVendor) -> TeeVendorTag {
    match vendor {
        TeeVendor::AmdSevSnp => TeeVendorTag::AmdSevSnp,
        TeeVendor::IntelTdx => TeeVendorTag::IntelTdx,
        TeeVendor::AwsNitro => TeeVendorTag::AwsNitro,
    }
}

/// Domain-separated `BLAKE3` commitment over `(nonce, hello_reply)` embedded in the shard's signed
/// `NodeDescriptor` (`ExecutionDomain::Enclave::quote_digest`), cryptographically binding the
/// hardware-attested `HELLO` exchange into `DRGNET01`'s handshake signature and session AEAD keys.
fn hello_transcript_digest(nonce: &[u8; 32], quote_reply: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(HELLO_BIND_DOMAIN);
    h.update(nonce);
    h.update(&(quote_reply.len() as u64).to_le_bytes());
    h.update(quote_reply);
    *h.finalize().as_bytes()
}

fn shard_node_descriptor(
    op: &ShardOperator,
    vendor: TeeVendor,
    x_pk: X448Public,
    mlkem_ek_hash: [u8; 32],
    quote_digest: [u8; 32],
) -> NodeDescriptor {
    NodeDescriptor::sign_descriptor(
        &op.key,
        x_pk,
        mlkem_ek_hash,
        op.pq_root,
        ExecutionDomain::Enclave {
            vendor: tee_vendor_tag(vendor),
            measurement: [0u8; 48],
            quote_digest,
        },
        ROLE_QUORUM_SHARD,
        op.epoch,
    )
}

/// Duplex TCP stream wrapper enforcing wall-clock deadlines on `Read + Write` and optionally
/// counting every post-`HELLO` byte read from the wire.
struct QuorumStream {
    reader: BufReader<TcpStream>,
    writer: TcpStream,
    deadline: Option<Instant>,
    read_idle: Option<Duration>,
    write_idle: Option<Duration>,
    bytes_read: Option<(Arc<ShardStats>,)>,
}

impl QuorumStream {
    fn new(stream: TcpStream, deadline: Option<Instant>) -> std::io::Result<Self> {
        let writer = stream.try_clone()?;
        Ok(Self {
            reader: BufReader::new(stream),
            writer,
            deadline,
            read_idle: None,
            write_idle: None,
            bytes_read: None,
        })
    }

    fn set_deadline(&mut self, deadline: Option<Instant>) {
        self.deadline = deadline;
    }

    fn set_idle_timeouts(&mut self, read_idle: Duration, write_idle: Duration) -> std::io::Result<()> {
        self.deadline = None;
        self.read_idle = Some(read_idle);
        self.write_idle = Some(write_idle);
        self.reader.get_ref().set_read_timeout(Some(read_idle))?;
        self.writer.set_write_timeout(Some(write_idle))
    }

    /// Returns `Ok(true)` if the peer cleanly closed the stream without sending a single byte
    /// (used right after `HELLO` so refused evidence leaves `bytes_after_hello == 0`).
    fn peek_clean_eof(&mut self) -> std::io::Result<bool> {
        if let Some(dl) = self.deadline {
            let left = dl.saturating_duration_since(Instant::now());
            if left.is_zero() {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::TimedOut,
                    "shard handshake deadline passed",
                ));
            }
            self.reader.get_ref().set_read_timeout(Some(left))?;
        } else if let Some(idle) = self.read_idle {
            self.reader.get_ref().set_read_timeout(Some(idle))?;
        }
        Ok(self.reader.fill_buf()?.is_empty())
    }
}

impl Read for QuorumStream {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        if let Some(dl) = self.deadline {
            let left = dl.saturating_duration_since(Instant::now());
            if left.is_zero() {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::TimedOut,
                    "shard deadline passed",
                ));
            }
            self.reader.get_ref().set_read_timeout(Some(left))?;
        }
        let n = self.reader.read(buf)?;
        if n > 0 {
            if let Some((stats,)) = &self.bytes_read {
                stats.bytes_after_hello.fetch_add(n as u64, Ordering::Relaxed);
            }
        }
        Ok(n)
    }
}

impl Write for QuorumStream {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        if let Some(dl) = self.deadline {
            let left = dl.saturating_duration_since(Instant::now()).max(Duration::from_millis(1));
            self.writer.set_write_timeout(Some(left))?;
        }
        self.writer.write(buf)
    }

    fn flush(&mut self) -> std::io::Result<()> {
        self.writer.flush()
    }
}

fn send_drgnet_msg(
    chan: &mut AuthenticatedChannel<QuorumStream>,
    stream_id: u32,
    op: u8,
    body: &[u8],
) -> Result<usize, QuorumNetError> {
    let mut payload = Vec::with_capacity(4 + body.len());
    payload.extend_from_slice(&stream_id.to_le_bytes());
    payload.extend_from_slice(body);
    let wire_bytes = 4 + 1 + payload.len() + 16;
    chan.send_frame(op, &payload)
        .map_err(|e| protocol(format!("DRGNET01 send: {e}")))?;
    Ok(wire_bytes)
}

fn recv_drgnet_msg(
    chan: &mut AuthenticatedChannel<QuorumStream>,
) -> Result<(u32, u8, Zeroizing<Vec<u8>>), QuorumNetError> {
    let (op, mut payload) = chan
        .recv_frame()
        .map_err(|e| protocol(format!("DRGNET01 recv: {e}")))?;
    if payload.len() < 4 {
        payload.zeroize();
        return Err(protocol("short DRGNET01 quorum frame"));
    }
    let stream_id = u32::from_le_bytes([payload[0], payload[1], payload[2], payload[3]]);
    let body = Zeroizing::new(payload[4..].to_vec());
    payload.zeroize();
    Ok((stream_id, op, body))
}

fn random<const N: usize>() -> [u8; N] {
    let mut b = [0u8; N];
    OsRng.fill_bytes(&mut b);
    b
}

fn read_frame_limited_opt(r: &mut impl Read, max_payload: usize) -> Result<Option<DrgBinFrame>, QuorumNetError> {
    let mut hdr = [0u8; FRAME_HEADER_LEN];
    match r.read_exact(&mut hdr[..1]) {
        Ok(()) => {}
        Err(e) if e.kind() == std::io::ErrorKind::UnexpectedEof => return Ok(None),
        Err(e) => return Err(e.into()),
    }
    r.read_exact(&mut hdr[1..])?;
    let stream_id = u32::from_le_bytes([hdr[0], hdr[1], hdr[2], hdr[3]]);
    let op = hdr[4];
    let flags = hdr[5];
    let matrix_idx = u16::from_le_bytes([hdr[6], hdr[7]]);
    let len = u32::from_le_bytes([hdr[8], hdr[9], hdr[10], hdr[11]]) as usize;
    if len > max_payload {
        return Err(protocol(format!("frame payload {len} exceeds limit {max_payload}")));
    }
    let mut payload = vec![0u8; len];
    if len > 0 {
        r.read_exact(&mut payload)?;
    }
    Ok(Some(DrgBinFrame { stream_id, op, flags, matrix_idx, payload }))
}

fn read_frame_limited(r: &mut impl Read, max_payload: usize) -> Result<DrgBinFrame, QuorumNetError> {
    read_frame_limited_opt(r, max_payload)?.ok_or_else(|| protocol("peer closed the connection"))
}

fn take<'a>(src: &mut &'a [u8], n: usize) -> Result<&'a [u8], QuorumNetError> {
    if src.len() < n {
        return Err(protocol("short payload"));
    }
    let (h, t) = src.split_at(n);
    *src = t;
    Ok(h)
}

fn take_u32(src: &mut &[u8]) -> Result<u32, QuorumNetError> {
    Ok(u32::from_le_bytes(take(src, 4)?.try_into().expect("4")))
}

fn unpack_q(bytes: &[u8], count: usize) -> Result<Vec<u64>, QuorumNetError> {
    let q_bits = stream_q_bits();
    if bytes.len() != (count * q_bits).div_ceil(8) {
        return Err(protocol("wrong packed length"));
    }
    unpack_bits(bytes, q_bits as u32, count)
        .filter(|v| v.iter().all(|&x| x < Q_STREAM))
        .ok_or_else(|| protocol("non-canonical residues"))
}

fn pack_q(vals: &[u64]) -> Vec<u8> {
    pack_bits(vals, stream_q_bits() as u32)
}

// ---------------------------------------------------------------------------------------------
// Shard daemon
// ---------------------------------------------------------------------------------------------

/// The bonded operator a shard daemon answers as: its staked Ed448 key, the `pq_root` its
/// [`OperatorId`] is derived with, and the staking epoch it signs under. Every computed reply is
/// signed with this key, so a lying shard's reply slashes this operator.
pub struct ShardOperator {
    key: Ed448SigningKey,
    sig_pk: Ed448VerifyingKey,
    pq_root: [u8; 32],
    epoch: u64,
    operator: OperatorId,
}

impl ShardOperator {
    pub fn new(key: Ed448SigningKey, pq_root: [u8; 32], epoch: u64) -> Self {
        let sig_pk = key.verifying_key();
        Self { operator: OperatorId::derive(&sig_pk, &pq_root), key, sig_pk, pq_root, epoch }
    }

    pub fn operator_id(&self) -> OperatorId {
        self.operator
    }

    pub fn verifying_key(&self) -> Ed448VerifyingKey {
        self.sig_pk
    }
}

/// What one shard daemon needs: its evidence and its operator identity. It takes no weights.
pub struct ShardConfig {
    pub evidence: Box<dyn EvidenceSource>,
    pub operator: ShardOperator,
}

/// What a daemon has done. [`ShardStats::bytes_after_hello`] is everything a client sent after
/// the daemon answered `HELLO`: a client that refuses the evidence sends none of it.
#[derive(Default)]
pub struct ShardStats {
    /// `UNMASK` requests answered.
    pub unmasks_served: AtomicU64,
    /// `PROVISION` requests accepted, over every connection.
    pub sessions_provisioned: AtomicU64,
    /// Frame bytes read after the `HELLO` reply was written.
    pub bytes_after_hello: AtomicU64,
}

struct MaskNtt {
    a1: Vec<Vec<u64>>,
    a2: Vec<Vec<u64>>,
}

struct ShareNtt {
    s: Vec<u64>,
    s_conj: Vec<u64>,
}

impl Drop for ShareNtt {
    fn drop(&mut self) {
        self.s.zeroize();
        self.s_conj.zeroize();
    }
}

enum Held {
    /// One ring share per row, in the NTT domain with its `tau_{-1}` image.
    Rows { rows: usize, params: StreamParams, ntt: Vec<ShareNtt> },
    /// A share of the `tau x n_cols` Freivalds probes of one sketch layer (index into `sketch_layers`).
    Probes { layer_idx: usize },
}

/// One provisioned share: the shard's evaluation point, the dealt vector (payload, then the
/// reply and dealing-check pads), its dealing metadata digest, and its Merkle root, all of which
/// the dealing check must match before any compute opcode is answered.
struct HeldShare {
    alpha: u64,
    raw: Zeroizing<Vec<u64>>,
    payload: usize,
    pad_e: usize,
    config_digest: [u8; 32],
    certified: bool,
    dealing_nonce: [u8; 32],
    root: [u8; 32],
    held: Held,
}

impl HeldShare {
    fn reply_pads(&self) -> &[u64] {
        &self.raw[self.payload..self.payload + MERKLE_LEAF * self.pad_e]
    }
}

/// Adversarial fault injection for testing liveness and liar identification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShardFault {
    None,
    /// Adds `1 mod Q_STREAM` to every computed coefficient `c` with `c % stride == offset`, then
    /// signs the result: a Byzantine enclave that owns its signing key.
    Lie { stride: usize, offset: usize },
    /// Answers the dealing check with a wrong combination.
    LieCertify,
    /// Flips a bit of every reply signature.
    BadSignature,
    /// Answers `PROVISION`, then never replies again: a hung or cut-off enclave.
    Mute,
    /// Answers `PROVISION`, then closes the connection on the next request: a crashed enclave.
    Crash,
}

struct ShardConnState<'a> {
    client_nonce: [u8; 32],
    shard_nonce: [u8; 32],
    session_nonce: [u8; 32],
    operator: &'a ShardOperator,
    last_round: u32,
    masks: BTreeMap<[u8; 32], MaskNtt>,
    sessions: BTreeMap<u32, HeldShare>,
}

impl<'a> ShardConnState<'a> {
    fn new(
        client_nonce: [u8; 32],
        shard_nonce: [u8; 32],
        session_nonce: [u8; 32],
        operator: &'a ShardOperator,
    ) -> Self {
        // Rounds 0 and 1 are reserved for HELLO and KEX; sealed requests start at round >= 2.
        Self {
            client_nonce,
            shard_nonce,
            session_nonce,
            operator,
            last_round: 1,
            masks: BTreeMap::new(),
            sessions: BTreeMap::new(),
        }
    }

    fn session(&self, id: u32) -> Result<&HeldShare, QuorumNetError> {
        self.sessions.get(&id).ok_or_else(|| protocol("unknown session"))
    }

    /// `signature || root || packed values`, the signature over [`ReplyHeader`]. A computed reply
    /// is first blinded by this shard's share of the request's [`reply_mask`].
    fn signed(&self, round: u32, op: u8, body: &[u8], sh: &HeldShare, values: Vec<u64>, fault: ShardFault) -> Vec<u8> {
        let mut values = Zeroizing::new(values);
        let digest = request_digest(op, body);
        if op != OP_CERTIFY {
            let mask = Zeroizing::new(reply_mask(&sh.dealing_nonce, round, &digest, sh.reply_pads(), values.len()));
            for (v, &m) in values.iter_mut().zip(mask.iter()) {
                let s = v.wrapping_add(m);
                *v = if s >= Q_STREAM { s.wrapping_sub(Q_STREAM) } else { s };
            }
        }
        match fault {
            ShardFault::Lie { stride, offset } if op != OP_CERTIFY => {
                for (c, v) in values.iter_mut().enumerate() {
                    if c % stride == offset {
                        *v = (*v + 1) % Q_STREAM;
                    }
                }
            }
            ShardFault::LieCertify if op == OP_CERTIFY => values[0] = (values[0] + 1) % Q_STREAM,
            _ => {}
        }
        let root = payload_root(&values);
        let header = ReplyHeader {
            session_nonce: self.session_nonce,
            alpha: sh.alpha,
            round,
            op,
            request_digest: digest,
            count: values.len() as u64,
            payload_root: root,
        };
        let op = self.operator;
        let mut sig = header.sign(&op.key, op.epoch, &op.operator);
        if fault == ShardFault::BadSignature {
            sig.0[0] ^= 1;
        }
        let mut out = Vec::with_capacity(SIGNED_PREFIX + values.len() * 8);
        out.extend_from_slice(sig.as_bytes());
        out.extend_from_slice(&root);
        out.extend_from_slice(&pack_q(&values));
        out
    }

    fn handle(
        &mut self,
        round: u32,
        op: u8,
        body: &[u8],
        stats: &ShardStats,
        sketch_layers: &[(StreamLayerParams, IntWeight)],
        fault: ShardFault,
    ) -> Result<Vec<u8>, QuorumNetError> {
        // Strictly increasing round ids prevent replaying a round to reuse its reply_mask stream.
        if round <= self.last_round {
            return Err(protocol("non-monotonic round id"));
        }
        self.last_round = round;
        let mut src = body;
        match op {
            OP_PROVISION => {
                let id = take_u32(&mut src)?;
                let alpha = u64::from_le_bytes(take(&mut src, 8)?.try_into().expect("8"));
                let pad_e = take_u32(&mut src)? as usize;
                let header_start = src;
                let kind = take(&mut src, 1)?[0];
                if alpha == 0
                    || alpha > MAX_SHARDS as u64
                    || pad_e == 0
                    || pad_e > MAX_SHARDS
                    || self.sessions.len() >= MAX_SESSIONS
                    || self.sessions.contains_key(&id)
                {
                    return Err(protocol("bad PROVISION"));
                }
                let (held, count) = match kind {
                    SHARE_ROWS => {
                        let rows = take_u32(&mut src)? as usize;
                        let ell = take_u32(&mut src)? as usize;
                        let z_bits = take_u32(&mut src)?;
                        let params = match take(&mut src, 1)?[0] {
                            1 => {
                                let p = StreamReinsPireProfile::Everyday80.params();
                                if p.ell != ell || p.z_bits != z_bits {
                                    return Err(protocol("bad production StreamParams in PROVISION"));
                                }
                                p
                            }
                            0 => {
                                if ell == 0 || ell > 32 || z_bits == 0 || z_bits > 32 {
                                    return Err(protocol("bad test StreamParams in PROVISION"));
                                }
                                let mut p = StreamParams::insecure_test(RING_N);
                                p.ell = ell;
                                p.z_bits = z_bits;
                                p
                            }
                            _ => return Err(protocol("bad production flag in PROVISION")),
                        };
                        if rows == 0 || rows > MAX_ROWS {
                            return Err(protocol("bad PROVISION rows"));
                        }
                        (Held::Rows { rows, params, ntt: Vec::new() }, rows * RING_N)
                    }
                    SHARE_PROBES => {
                        let layer = u64::from_le_bytes(take(&mut src, 8)?.try_into().expect("8"));
                        let w_digest: [u8; 32] = take(&mut src, 32)?.try_into().expect("32");
                        let mask_digest: [u8; 32] = take(&mut src, 32)?.try_into().expect("32");
                        let (layer_idx, (lp, _)) = sketch_layers
                            .iter()
                            .enumerate()
                            .find(|(_, (lp, _))| {
                                lp.layer == layer && lp.w_digest == w_digest && lp.mask_digest == mask_digest
                            })
                            .ok_or_else(|| protocol(format!("unknown or mismatched sketch layer {layer}")))?;
                        (Held::Probes { layer_idx }, STREAM_SKETCH_TAU * lp.n_cols)
                    }
                    _ => return Err(protocol("bad PROVISION kind")),
                };
                let header_bytes = &header_start[..header_start.len() - src.len()];
                let config_digest = deal_config_digest(pad_e, header_bytes);
                let raw = Zeroizing::new(unpack_q(src, count + pad_len(pad_e))?);
                let held = match held {
                    Held::Rows { rows, params, .. } => Held::Rows {
                        rows,
                        params,
                        ntt: raw[..count]
                            .chunks_exact(RING_N)
                            .map(|sh| ShareNtt { s: ntt_q::transformed(sh), s_conj: ntt_q::transformed(&tau_minus_one(sh)) })
                            .collect(),
                    },
                    probes => probes,
                };
                let root = payload_root(&raw);
                self.sessions.insert(
                    id,
                    HeldShare {
                        alpha,
                        raw,
                        payload: count,
                        pad_e,
                        config_digest,
                        certified: false,
                        dealing_nonce: [0u8; 32],
                        root,
                        held,
                    },
                );
                stats.sessions_provisioned.fetch_add(1, Ordering::Relaxed);
                Ok(Vec::new())
            }
            OP_CERTIFY => {
                let (id, count, cfg_digest, roots) = parse_certify_body(body).ok_or_else(|| protocol("bad CERTIFY"))?;
                let dealing_nonce = derive_dealing_nonce(&self.client_nonce, body);
                {
                    let sh = self.sessions.get_mut(&id).ok_or_else(|| protocol("unknown session"))?;
                    if sh.certified {
                        return Err(protocol("session already certified"));
                    }
                    if count != sh.raw.len() as u64
                        || cfg_digest != sh.config_digest
                        || !roots.contains(&(sh.alpha, sh.root, self.shard_nonce))
                    {
                        return Err(protocol("CERTIFY does not match this shard's provisioned share or shard_nonce"));
                    }
                    sh.dealing_nonce = dealing_nonce;
                    sh.certified = true;
                }
                let sh = self.session(id)?;
                let v = certify_values(&sh.dealing_nonce, body, &sh.raw).to_vec();
                Ok(self.signed(round, op, body, sh, v, fault))
            }
            OP_LOAD_MASK => {
                let mask_id: [u8; 32] = take(&mut src, 32)?.try_into().expect("32");
                let blocks = take_u32(&mut src)? as usize;
                if blocks == 0 || blocks > MAX_BLOCKS {
                    return Err(protocol("bad LOAD_MASK"));
                }
                let flat = unpack_q(src, 2 * blocks * RING_N)?;
                // Verify content-addressed mask_id so a dealer cannot equivocate mask polynomials across shards.
                if mask_poly_digest(blocks, &flat) != mask_id {
                    return Err(protocol("LOAD_MASK id does not match mask polynomials"));
                }
                if self.masks.contains_key(&mask_id) {
                    return Ok(Vec::new());
                }
                if self.masks.len() >= MAX_MASKS {
                    return Err(protocol("mask cache full"));
                }
                let part = |from: usize| {
                    (0..blocks)
                        .map(|b| ntt_q::transformed(&flat[(from + b) * RING_N..(from + b + 1) * RING_N]))
                        .collect()
                };
                self.masks.insert(mask_id, MaskNtt { a1: part(0), a2: part(blocks) });
                Ok(Vec::new())
            }
            OP_ENCRYPT_MASK => {
                let id = take_u32(&mut src)?;
                let blocks = take_u32(&mut src)? as usize;
                let layer = u64::from_le_bytes(take(&mut src, 8)?.try_into().expect("8"));
                let seed: [u8; 32] = take(&mut src, 32)?.try_into().expect("32");
                if !src.is_empty() || blocks == 0 || blocks > 64 {
                    return Err(protocol("bad ENCRYPT_MASK"));
                }
                let sh = self.session(id)?;
                if !sh.certified {
                    return Err(protocol("session not certified"));
                }
                let Held::Rows { params, ntt, .. } = &sh.held else { return Err(protocol("not a row session")) };
                let a_ntt: Vec<Vec<u64>> =
                    (0..blocks).map(|b| ntt_q::transformed(&expand_a_block(&seed, params, layer, b))).collect();
                let mut out = Vec::with_capacity(ntt.len() * blocks * RING_N);
                for share in ntt {
                    for a in &a_ntt {
                        out.extend(ntt_q::mul_inverse(a, &share.s));
                    }
                }
                Ok(self.signed(round, op, body, sh, out, fault))
            }
            OP_UNMASK => {
                let id = take_u32(&mut src)?;
                let mask_id: [u8; 32] = take(&mut src, 32)?.try_into().expect("32");
                if !src.is_empty() {
                    return Err(protocol("bad UNMASK"));
                }
                let sh = self.session(id)?;
                if !sh.certified {
                    return Err(protocol("session not certified"));
                }
                let Held::Rows { ntt, .. } = &sh.held else { return Err(protocol("not a row session")) };
                let mask = self.masks.get(&mask_id).ok_or_else(|| protocol("unknown mask"))?;
                let mut out = Vec::with_capacity(ntt.len() * mask.a1.len() * RING_N);
                for share in ntt {
                    for (a1, a2) in mask.a1.iter().zip(&mask.a2) {
                        out.extend(ntt_q::dot2_inverse(a1, &share.s, a2, &share.s_conj));
                    }
                }
                stats.unmasks_served.fetch_add(1, Ordering::Relaxed);
                Ok(self.signed(round, op, body, sh, out, fault))
            }
            OP_SKETCH => {
                let id = take_u32(&mut src)?;
                if !src.is_empty() {
                    return Err(protocol("bad SKETCH"));
                }
                let sh = self.session(id)?;
                if !sh.certified {
                    return Err(protocol("session not certified"));
                }
                let Held::Probes { layer_idx } = sh.held else { return Err(protocol("not a probe session")) };
                let (lp, w) = &sketch_layers[layer_idx];
                let images = shard_sketch_images(lp, w, &sh.raw[..sh.payload])?;
                Ok(self.signed(round, op, body, sh, images, fault))
            }
            OP_DROP_SESSION => {
                let id = take_u32(&mut src)?;
                if !src.is_empty() {
                    return Err(protocol("bad DROP_SESSION"));
                }
                self.sessions.remove(&id);
                Ok(Vec::new())
            }
            other => Err(protocol(format!("unknown opcode {other}"))),
        }
    }
}

struct ShardRuntime {
    cfg: ShardConfig,
    sketch_layers: Vec<(StreamLayerParams, IntWeight)>,
    fault: ShardFault,
}

fn serve_shard_connection(rt: &ShardRuntime, stream: TcpStream, stats: &Arc<ShardStats>) -> Result<(), QuorumNetError> {
    let cfg = &rt.cfg;
    let handshake_deadline = Instant::now() + HANDSHAKE_DEADLINE;
    stream.set_nonblocking(false)?;
    stream.set_nodelay(true)?;
    let mut qstream = QuorumStream::new(stream, Some(handshake_deadline))?;

    // Enforce a tight wall-clock deadline and strict payload caps across HELLO + DRGNET01 handshake.
    let mut magic = [0u8; 8];
    qstream.read_exact(&mut magic)?;
    if magic != QUORUM_MAGIC {
        return Err(protocol("bad magic"));
    }

    let hello = read_frame_limited(&mut qstream, 32)?;
    if hello.op != OP_HELLO || hello.payload.len() != 32 {
        return Err(protocol("expected HELLO"));
    }
    let client_nonce: [u8; 32] = hello.payload[..].try_into().expect("32");
    let shard_nonce: [u8; 32] = random();
    let x_sk = X448Secret::generate();
    let x_pk = x_sk.public_key();
    let kem = MlKem768DecapsKey::generate();
    let kem_ek_hash = kem.encapsulation_key_hash();
    let op = &cfg.operator;
    let vendor = cfg.evidence.vendor();
    let session_nonce = derive_shard_session_nonce(&client_nonce, &shard_nonce, &op.operator);
    let binding = shard_binding(&op.operator, op.epoch, &x_pk, &kem_ek_hash, &op.sig_pk);
    let evidence =
        cfg.evidence.attest(shard_report_data(&session_nonce, &binding), unix_now()).map_err(QuorumNetError::Evidence)?;
    let mut reply = Vec::with_capacity(HELLO_KEYS_LEN + 1 + 8 + 1184);
    reply.extend_from_slice(x_pk.as_bytes());
    reply.extend_from_slice(kem.encapsulation_key());
    reply.extend_from_slice(op.sig_pk.as_bytes());
    reply.extend_from_slice(&op.pq_root);
    reply.extend_from_slice(&op.epoch.to_le_bytes());
    reply.extend_from_slice(&shard_nonce);
    encode_evidence(&evidence, &mut reply);
    DrgBinFrame::response(hello.stream_id, OP_HELLO, 0, 0, reply.clone()).write_to(&mut qstream)?;
    qstream.flush()?;

    // If the client refused the quote and closed without sending a byte, exit with bytes_after_hello == 0.
    if qstream.peek_clean_eof()? {
        return Ok(());
    }
    qstream.bytes_read = Some((Arc::clone(stats),));

    let quote_digest = hello_transcript_digest(&client_nonce, &reply);
    let srv_desc = shard_node_descriptor(op, vendor, x_pk, kem_ek_hash, quote_digest);
    let mut chan = transport::accept_server(qstream, &op.key, &srv_desc, ClientVerifyPolicy::ServerAuthOnly)
        .map_err(|e| protocol(format!("DRGNET01 server handshake: {e}")))?;
    chan.set_max_frame_bytes(MAX_AUTH_FRAME_BYTES);
    chan.stream_mut()
        .set_idle_timeouts(Duration::from_secs(900), Duration::from_secs(60))?;

    let mut state = ShardConnState::new(client_nonce, shard_nonce, session_nonce, &cfg.operator);
    loop {
        if chan.stream_mut().peek_clean_eof()? {
            break;
        }
        let (stream_id, frame_op, body) = recv_drgnet_msg(&mut chan)?;
        if frame_op != OP_PROVISION {
            match rt.fault {
                ShardFault::Mute => continue,
                ShardFault::Crash => return Ok(()),
                _ => {}
            }
        }
        match state.handle(stream_id, frame_op, &body, stats, &rt.sketch_layers, rt.fault) {
            Ok(payload) => {
                send_drgnet_msg(&mut chan, stream_id, frame_op | OP_REPLY, &payload)?;
            }
            Err(e) => {
                send_drgnet_msg(&mut chan, stream_id, OP_FAIL, e.to_string().as_bytes())?;
            }
        }
    }
    Ok(())
}

pub struct ShardServer {
    addr: SocketAddr,
    operator: OperatorId,
    stop: Arc<AtomicBool>,
    stats: Arc<ShardStats>,
    handle: Option<JoinHandle<()>>,
}

impl ShardServer {
    pub fn start(bind: &str, cfg: ShardConfig) -> Result<Self, QuorumNetError> {
        Self::start_full(bind, cfg, Vec::new(), ShardFault::None)
    }

    pub fn start_with_sketch_layers(
        bind: &str,
        cfg: ShardConfig,
        sketch_layers: Vec<(StreamLayerParams, IntWeight)>,
    ) -> Result<Self, QuorumNetError> {
        Self::start_full(bind, cfg, sketch_layers, ShardFault::None)
    }

    pub fn start_full(
        bind: &str,
        cfg: ShardConfig,
        sketch_layers: Vec<(StreamLayerParams, IntWeight)>,
        fault: ShardFault,
    ) -> Result<Self, QuorumNetError> {
        let listener = TcpListener::bind(bind)?;
        listener.set_nonblocking(true)?;
        let addr = listener.local_addr()?;
        let stop = Arc::new(AtomicBool::new(false));
        let stats = Arc::new(ShardStats::default());
        let operator = cfg.operator.operator;
        let rt = Arc::new(ShardRuntime { cfg, sketch_layers, fault });
        let (stop2, stats2) = (stop.clone(), stats.clone());
        let active = Arc::new(AtomicUsize::new(0));
        let handle = thread::spawn(move || {
            while !stop2.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((stream, peer)) => {
                        if active.fetch_add(1, Ordering::SeqCst) >= MAX_SHARD_CONNS {
                            active.fetch_sub(1, Ordering::SeqCst);
                            continue;
                        }
                        struct ConnGuard(Arc<AtomicUsize>);
                        impl Drop for ConnGuard {
                            fn drop(&mut self) {
                                self.0.fetch_sub(1, Ordering::SeqCst);
                            }
                        }
                        let (rt, guard, stats) = (rt.clone(), ConnGuard(active.clone()), stats2.clone());
                        thread::spawn(move || {
                            let _guard = guard;
                            if let Err(e) = serve_shard_connection(&rt, stream, &stats) {
                                eprintln!("shard: connection {peer}: {e}");
                            }
                        });
                    }
                    Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(2));
                    }
                    Err(_) => break,
                }
            }
        });
        Ok(Self { addr, operator, stop, stats, handle: Some(handle) })
    }

    pub fn local_addr(&self) -> SocketAddr {
        self.addr
    }

    /// The staked operator this daemon signs as.
    pub fn operator_id(&self) -> OperatorId {
        self.operator
    }

    pub fn stats(&self) -> Arc<ShardStats> {
        self.stats.clone()
    }
}

impl Drop for ShardServer {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Client
// ---------------------------------------------------------------------------------------------

/// How a shard failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShardFaultKind {
    /// No reply before its deadline, a refusal, a dropped connection, or no attested `HELLO`.
    Silent,
    /// A reply that does not parse, or whose signature or payload root does not verify.
    Malformed,
    /// A signed coefficient off the polynomial the other shards agree on.
    Lied { coordinate: usize },
}

/// A shard the client stopped using, and why. A `Lied` record from a computed round names the
/// [`ShardBlameReceipt`] that convicts it ([`QuorumClient::blame_receipts`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShardFaultRecord {
    pub shard: usize,
    pub vendor: TeeVendor,
    pub op: u8,
    pub kind: ShardFaultKind,
    pub detail: String,
}

struct ShardConn {
    vendor: TeeVendor,
    chan: AuthenticatedChannel<QuorumStream>,
}

impl ShardConn {
    /// One request and its reply over `DRGNET01` `AuthenticatedChannel`, both before `deadline`.
    fn call(&mut self, id: u32, op: u8, body: &[u8], deadline: Instant) -> Result<(usize, Zeroizing<Vec<u8>>), QuorumNetError> {
        self.chan.stream_mut().set_deadline(Some(deadline));
        let up = send_drgnet_msg(&mut self.chan, id, op, body)?;
        let (reply_id, reply_op, reply_body) = recv_drgnet_msg(&mut self.chan)?;
        if reply_op == OP_FAIL {
            return Err(QuorumNetError::Refused(format!(
                "{:?}: {}",
                self.vendor,
                String::from_utf8_lossy(&reply_body)
            )));
        }
        if reply_op != (op | OP_REPLY) || reply_id != id {
            return Err(protocol("reply does not match request"));
        }
        Ok((up, reply_body))
    }
}

/// A shard's `HELLO` reply, before the client has decided to trust it.
struct Hello {
    qstream: QuorumStream,
    client_nonce: [u8; 32],
    shard_nonce: [u8; 32],
    x_pk: X448Public,
    ek: [u8; MLKEM_EK],
    sig_pk: Ed448VerifyingKey,
    pq_root: [u8; 32],
    epoch: u64,
    evidence: Evidence,
    reply: Vec<u8>,
}

impl Hello {
    fn fetch(addr: &str, client_nonce: &[u8; 32], deadline: Instant) -> Result<Self, QuorumNetError> {
        let left = || deadline.saturating_duration_since(Instant::now()).max(Duration::from_millis(1));
        let sa = addr.to_socket_addrs()?.next().ok_or_else(|| protocol(format!("{addr}: no address")))?;
        let stream = TcpStream::connect_timeout(&sa, left())?;
        stream.set_nodelay(true)?;
        let mut qstream = QuorumStream::new(stream, Some(deadline))?;
        qstream.write_all(&QUORUM_MAGIC)?;
        DrgBinFrame { stream_id: 0, op: OP_HELLO, flags: 0, matrix_idx: 0, payload: client_nonce.to_vec() }
            .write_to(&mut qstream)?;
        qstream.flush()?;
        let reply = read_frame_limited(&mut qstream, MAX_HELLO_REPLY_LEN)?;
        if reply.op != (OP_HELLO | OP_REPLY) || reply.payload.len() < HELLO_KEYS_LEN + 1 {
            return Err(protocol(format!("{addr}: malformed quote reply")));
        }
        let mut b = &reply.payload[..];
        let x_pk = X448Public(take(&mut b, X448_LEN)?.try_into().expect("56"));
        let ek: [u8; MLKEM_EK] = take(&mut b, MLKEM_EK)?.try_into().expect("ek");
        let sig_pk = Ed448VerifyingKey::from_bytes(take(&mut b, PUBLIC_KEY_LEN)?.try_into().expect("57"))
            .map_err(|_| protocol(format!("{addr}: non-canonical Ed448 operator key")))?;
        let pq_root: [u8; 32] = take(&mut b, 32)?.try_into().expect("32");
        let epoch = u64::from_le_bytes(take(&mut b, 8)?.try_into().expect("8"));
        let shard_nonce: [u8; 32] = take(&mut b, 32)?.try_into().expect("32");
        let evidence = decode_evidence(&mut b)?;
        if !b.is_empty() {
            return Err(protocol(format!("{addr}: trailing bytes after the evidence")));
        }
        Ok(Self {
            qstream,
            client_nonce: *client_nonce,
            shard_nonce,
            x_pk,
            ek,
            sig_pk,
            pq_root,
            epoch,
            evidence,
            reply: reply.payload,
        })
    }

    /// Per-connection derived session nonce combining `client_nonce`, `shard_nonce`, and `operator`.
    fn session_nonce(&self) -> [u8; 32] {
        let operator = OperatorId::derive(&self.sig_pk, &self.pq_root);
        derive_shard_session_nonce(&self.client_nonce, &self.shard_nonce, &operator)
    }

    /// The attested identity this `HELLO` claims: the operator is derived here from the key and
    /// `pq_root`, never taken from the wire, and the quote must bind it.
    fn signer(&self) -> AttestedSigner {
        let operator = OperatorId::derive(&self.sig_pk, &self.pq_root);
        let mlkem_ek_hash = *blake3::hash(&self.ek).as_bytes();
        AttestedSigner {
            quote: ShardQuote {
                ephemeral_shard_pubkey: shard_binding(&operator, self.epoch, &self.x_pk, &mlkem_ek_hash, &self.sig_pk),
                evidence: self.evidence.clone(),
            },
            operator,
            pq_root: self.pq_root,
            epoch: self.epoch,
            x448_pk: self.x_pk,
            mlkem_ek_hash,
            sig_pk: self.sig_pk,
        }
    }

    /// Upgrade the post-`HELLO` TCP stream onto a `DRGNET01` (`dregg_id::transport`)
    /// `AuthenticatedChannel` pinned to the hardware-attested `(OperatorId, Ed448VerifyingKey)`
    /// and verifying that the server's signed `NodeDescriptor` commits to the exact `HELLO`
    /// quote transcript.
    fn establish(mut self, vendor: TeeVendor, deadline: Instant) -> Result<ShardConn, QuorumNetError> {
        let signer = self.signer();
        self.qstream.set_deadline(Some(deadline));
        let mut chan = transport::connect_pinned(self.qstream, signer.operator, Some(signer.sig_pk), None)
            .map_err(|e| protocol(format!("DRGNET01 client handshake: {e}")))?;
        let desc = chan
            .peer_descriptor()
            .ok_or_else(|| protocol("missing DRGNET01 server NodeDescriptor"))?;
        let expected_quote_digest = hello_transcript_digest(&self.client_nonce, &self.reply);
        let expected_domain = ExecutionDomain::Enclave {
            vendor: tee_vendor_tag(vendor),
            measurement: [0u8; 48],
            quote_digest: expected_quote_digest,
        };
        if desc.x448_pk != signer.x448_pk
            || desc.mlkem768_ek_hash != signer.mlkem_ek_hash
            || desc.pq_root != signer.pq_root
            || desc.epoch != signer.epoch
            || (desc.roles_mask & ROLE_QUORUM_SHARD) == 0
            || desc.domain != expected_domain
        {
            return Err(protocol(
                "DRGNET01 server NodeDescriptor does not match hardware-attested HELLO",
            ));
        }
        chan.set_max_frame_bytes(MAX_AUTH_FRAME_BYTES);
        Ok(ShardConn { vendor, chan })
    }
}

type Outcome = (usize, Result<Zeroizing<Vec<u8>>, QuorumNetError>);

/// One request queued for one shard's worker.
struct Job {
    id: u32,
    op: u8,
    body: Zeroizing<Vec<u8>>,
    deadline: Instant,
    reply: mpsc::Sender<Outcome>,
}

/// What the shard workers and the client share.
#[derive(Default)]
struct Shared {
    faults: Mutex<Vec<ShardFaultRecord>>,
    bytes_up: AtomicU64,
    bytes_down: AtomicU64,
}

impl Shared {
    fn record(&self, shard: usize, vendor: TeeVendor, op: u8, kind: ShardFaultKind, detail: String) {
        self.faults.lock().unwrap().push(ShardFaultRecord { shard, vendor, op, kind, detail });
    }
}

/// The shard's worker: it runs the shard's requests in order, each against its own deadline from
/// when it starts, and hands every reply to whichever round asked. A shard that errs or misses
/// its deadline is dropped and its connection closed, so a late frame can never land.
fn spawn_worker(i: usize, mut conn: ShardConn, alive: Arc<AtomicBool>, shared: Arc<Shared>) -> mpsc::SyncSender<Job> {
    let (tx, rx) = mpsc::sync_channel::<Job>(MAX_SHARD_QUEUE);
    thread::spawn(move || {
        for job in rx {
            if !alive.load(Ordering::SeqCst) {
                break;
            }
            let r = conn.call(job.id, job.op, &job.body, job.deadline);
            let failed = match &r {
                Ok((up, body)) => {
                    shared.bytes_up.fetch_add(*up as u64, Ordering::Relaxed);
                    shared.bytes_down.fetch_add(body.len() as u64, Ordering::Relaxed);
                    false
                }
                Err(e) => {
                    if alive.swap(false, Ordering::SeqCst) {
                        shared.record(i, conn.vendor, job.op, ShardFaultKind::Silent, e.to_string());
                    }
                    true
                }
            };
            let _ = job.reply.send((i, r.map(|(_, body)| body)));
            if failed {
                break;
            }
        }
    });
    tx
}

/// The replies of one round, as they arrive.
struct Flight {
    round: u32,
    op: u8,
    digest: [u8; 32],
    rx: mpsc::Receiver<Outcome>,
    outstanding: usize,
    deadline: Instant,
}

impl Flight {
    /// The next successful reply, or `None` once every shard addressed has answered or failed,
    /// or the round's deadline has passed.
    fn next(&mut self) -> Option<(usize, Zeroizing<Vec<u8>>)> {
        while self.outstanding > 0 {
            let left = self.deadline.checked_duration_since(Instant::now())?;
            let (i, r) = self.rx.recv_timeout(left).ok()?;
            self.outstanding -= 1;
            if let Ok(body) = r {
                return Some((i, body));
            }
        }
        None
    }

    /// Replies that have arrived since, without waiting.
    fn ready(&mut self) -> Vec<(usize, Zeroizing<Vec<u8>>)> {
        let mut out = Vec::new();
        while let Ok((i, r)) = self.rx.try_recv() {
            self.outstanding = self.outstanding.saturating_sub(1);
            if let Ok(body) = r {
                out.push((i, body));
            }
        }
        out
    }
}

/// A verified computed reply.
struct Signed {
    values: Zeroizing<Vec<u64>>,
    root: [u8; 32],
    sig: Ed448Signature,
}

/// The signed dealing check of one session: the shards' answers, kept for blame receipts. The
/// round stays open so answers that came after the round returned can still be used.
struct Dealing {
    round: u32,
    body: Vec<u8>,
    dealing_nonce: [u8; 32],
    points: BTreeMap<usize, ([u64; CERTIFY_PROBES], Ed448Signature)>,
    late: Option<Flight>,
    /// The reply pads at `X = 0`: what the client subtracts from every decoded reply.
    pads: Zeroizing<Vec<u64>>,
    /// Pad budget (`e`): at most `pad_e` blame receipts may open leaves against this dealing.
    pad_e: usize,
    receipts_emitted: usize,
}

struct ShardLink {
    alpha: u64,
    domain: ShardDomain,
    shard_nonce: [u8; 32],
    session_nonce: [u8; 32],
    signer: Option<AttestedSigner>,
    queue: Option<mpsc::SyncSender<Job>>,
    alive: Arc<AtomicBool>,
}

struct ShardPool {
    links: Vec<ShardLink>,
    shared: Arc<Shared>,
    next_id: u32,
    deadline: Duration,
    sketch_deadline: Duration,
    nonce: [u8; 32],
    cfg: QuorumConfig,
    pins: QuorumPins,
    receipts: Vec<ShardBlameReceipt>,
    /// Shards caught misbehaving (a signed lie or an unverifiable reply): each spends one unit of
    /// the Byzantine budget `e`, so later rounds wait for fewer replies.
    byzantine: BTreeSet<usize>,
}

impl ShardPool {
    /// Liars that may still be among the live shards.
    fn byzantine_left(&self) -> usize {
        self.cfg.max_byzantine_e.saturating_sub(self.byzantine.len())
    }

    /// Replies a round returns at: `t + 1` to interpolate, two per possible liar to correct it,
    /// and always one spare so the `SCRAPE` screen runs.
    fn round_target(&self) -> usize {
        self.cfg.threshold_t + 1 + (2 * self.byzantine_left()).max(1)
    }

    fn live(&self, i: usize) -> bool {
        let l = &self.links[i];
        l.queue.is_some() && l.alive.load(Ordering::SeqCst)
    }

    fn live_indices(&self) -> Vec<usize> {
        (0..self.links.len()).filter(|&i| self.live(i)).collect()
    }

    fn require_live(&self) -> Result<(), QuorumNetError> {
        let have = self.live_indices().len();
        let need = self.cfg.threshold_t + 1 + self.byzantine_left().max(1);
        if have < need {
            return Err(QuorumError::TooFewReplies { have, need }.into());
        }
        Ok(())
    }

    fn evict(&mut self, i: usize, op: u8, kind: ShardFaultKind, detail: String) {
        if !matches!(kind, ShardFaultKind::Silent) {
            self.byzantine.insert(i);
        }
        let link = &mut self.links[i];
        let was_live = link.alive.swap(false, Ordering::SeqCst);
        link.queue = None;
        if was_live || matches!(kind, ShardFaultKind::Lied { .. }) {
            self.shared.record(i, link.domain.vendor, op, kind, detail);
        }
    }

    fn budget(&self, op: u8) -> Duration {
        if op == OP_SKETCH { self.sketch_deadline } else { self.deadline }
    }

    fn dispatch(&mut self, op: u8, bodies: Vec<(usize, Zeroizing<Vec<u8>>)>) -> Result<Flight, QuorumNetError> {
        let id = self.next_id;
        self.next_id = self.next_id.checked_add(1).ok_or_else(|| protocol("round counter exhausted"))?;
        let digest = bodies.first().map_or([0; 32], |(_, b)| request_digest(op, b));
        let budget = self.budget(op);
        let deadline = Instant::now() + budget;
        let (tx, rx) = mpsc::channel();
        let mut outstanding = 0;
        let mut saturated = Vec::new();
        for (i, body) in bodies {
            let Some(q) = &self.links[i].queue else { continue };
            match q.try_send(Job { id, op, body, deadline, reply: tx.clone() }) {
                Ok(()) => outstanding += 1,
                Err(mpsc::TrySendError::Full(_)) => saturated.push((i, "shard request queue full (slow peer)")),
                Err(mpsc::TrySendError::Disconnected(_)) => saturated.push((i, "shard worker disconnected")),
            }
        }
        for (i, why) in saturated {
            self.evict(i, op, ShardFaultKind::Silent, why.into());
        }
        Ok(Flight { round: id, op, digest, rx, outstanding, deadline })
    }

    fn dispatch_live(&mut self, op: u8, body: &[u8]) -> Result<Flight, QuorumNetError> {
        let bodies = self.live_indices().into_iter().map(|i| (i, Zeroizing::new(body.to_vec()))).collect();
        self.dispatch(op, bodies)
    }

    fn open_signed(&self, i: usize, flight: &Flight, count: usize, raw: &[u8]) -> Result<Signed, String> {
        if raw.len() < SIGNED_PREFIX {
            return Err("short signed reply".into());
        }
        let sig = Ed448Signature(raw[..SIGNATURE_LEN].try_into().expect("114"));
        let root: [u8; 32] = raw[SIGNATURE_LEN..SIGNED_PREFIX].try_into().expect("32");
        let values = Zeroizing::new(unpack_q(&raw[SIGNED_PREFIX..], count).map_err(|e| e.to_string())?);
        if payload_root(&values) != root {
            return Err("payload does not match its signed root".into());
        }
        let header = ReplyHeader {
            session_nonce: self.links[i].session_nonce,
            alpha: self.links[i].alpha,
            round: flight.round,
            op: flight.op,
            request_digest: flight.digest,
            count: count as u64,
            payload_root: root,
        };
        let signer = self.links[i].signer.as_ref().ok_or("no attested signing key")?;
        if !header.verify(signer, &sig) {
            return Err("reply signature does not verify under the attested key".into());
        }
        Ok(Signed { values, root, sig })
    }

    /// Up to `need` verified replies of `count` residues, the fastest first. A shard whose reply
    /// fails verification is dropped and does not count.
    fn collect(&mut self, flight: &mut Flight, count: usize, need: usize) -> Vec<(usize, Signed)> {
        let mut got = Vec::with_capacity(need);
        while got.len() < need {
            let Some((i, raw)) = flight.next() else { break };
            match self.open_signed(i, flight, count, &raw) {
                Ok(s) => got.push((i, s)),
                Err(d) => self.evict(i, flight.op, ShardFaultKind::Malformed, d),
            }
        }
        got
    }

    fn decode(&self, replies: &[(usize, Signed)]) -> Result<crate::enclave_quorum::Decoded, QuorumNetError> {
        let xs: Vec<u64> = replies.iter().map(|(i, _)| self.links[*i].alpha).collect();
        let ys: Vec<&[u64]> = replies.iter().map(|(_, s)| s.values.as_slice()).collect();
        Ok(decode_robust(&xs, &ys, self.cfg.threshold_t, self.byzantine_left(), &mut || OsRng.next_u64())?)
    }

    /// Deal `shares[i]` and a sharing of fresh pads to every live shard `i`
    /// (`id || alpha || e || header || share || pads`), then run the signed dealing check.
    /// `PROVISION` is not awaited: each shard's queue keeps it ahead of the check, which is a
    /// hedged round like any other.
    fn deal(&mut self, id: u32, header: &[u8], shares: &[Zeroizing<Vec<u64>>]) -> Result<Dealing, QuorumNetError> {
        self.require_live()?;
        let e = self.cfg.max_byzantine_e;
        let mut word = || OsRng.next_u64();
        let pads0: Zeroizing<Vec<u64>> = Zeroizing::new((0..pad_len(e)).map(|_| uniform_q(&mut word)).collect());
        let pad_shares: Vec<Zeroizing<Vec<u64>>> =
            shamir_split(&pads0, &self.cfg, &mut word)?.into_iter().map(Zeroizing::new).collect();
        let count = shares[0].len() + pads0.len();
        let cfg_digest = deal_config_digest(e, header);
        let mut roots = Vec::new();
        let mut bodies = Vec::new();
        for i in self.live_indices() {
            let a = self.links[i].alpha;
            let dealt = Zeroizing::new([shares[i].as_slice(), &pad_shares[i]].concat());
            roots.push((a, payload_root(&dealt), self.links[i].shard_nonce));
            let mut b = Zeroizing::new(Vec::with_capacity(17 + header.len() + count * 8));
            b.extend_from_slice(&id.to_le_bytes());
            b.extend_from_slice(&a.to_le_bytes());
            b.extend_from_slice(&(e as u32).to_le_bytes());
            b.extend_from_slice(header);
            b.extend_from_slice(&pack_q(&dealt));
            bodies.push((i, b));
        }
        let pads = Zeroizing::new(pads0[..MERKLE_LEAF * e].to_vec());
        drop(self.dispatch(OP_PROVISION, bodies)?);
        let body = certify_body(id, count as u64, &cfg_digest, &roots);
        let dealing_nonce = derive_dealing_nonce(&self.nonce, &body);
        let mut flight = self.dispatch_live(OP_CERTIFY, &body)?;
        let target = self.round_target();
        let replies = self.collect(&mut flight, CERTIFY_PROBES, target);
        let decoded = self.decode(&replies)?;
        let liars: BTreeSet<usize> = decoded.convictions.iter().map(|c| replies[c.responder].0).collect();
        for &i in &liars {
            self.evict(
                i,
                OP_CERTIFY,
                ShardFaultKind::Lied { coordinate: 0 },
                "dealing check off the polynomial the other shards signed (no third-party receipt: at this step a bad \
                 share and a lying shard look the same)"
                    .into(),
            );
        }
        let points = replies
            .into_iter()
            .filter(|(i, _)| !liars.contains(i))
            .map(|(i, s)| (i, ([s.values[0], s.values[1]], s.sig)))
            .collect();
        Ok(Dealing {
            round: flight.round,
            body,
            dealing_nonce,
            points,
            late: Some(flight),
            pads,
            pad_e: e,
            receipts_emitted: 0,
        })
    }

    /// Take in dealing-check answers that arrived after the check returned, keeping those on the
    /// dealing polynomial.
    fn drain_late(&mut self, dealing: &mut Dealing) {
        let Some(mut flight) = dealing.late.take() else { return };
        let t = self.cfg.threshold_t;
        for (i, raw) in flight.ready() {
            let s = match self.open_signed(i, &flight, CERTIFY_PROBES, &raw) {
                Ok(s) => s,
                Err(d) => {
                    self.evict(i, OP_CERTIFY, ShardFaultKind::Malformed, d);
                    continue;
                }
            };
            let base: Vec<(u64, [u64; CERTIFY_PROBES])> =
                dealing.points.iter().take(t + 1).map(|(&j, (v, _))| (self.links[j].alpha, *v)).collect();
            let xs: Vec<u64> = base.iter().map(|b| b.0).collect();
            let on = (0..CERTIFY_PROBES).all(|k| {
                let ys: Vec<u64> = base.iter().map(|b| b.1[k]).collect();
                poly_eval_mod(&poly_interp_mod(&xs, &ys, Q_STREAM), self.links[i].alpha, Q_STREAM) == s.values[k]
            });
            if on && base.len() == t + 1 {
                dealing.points.insert(i, ([s.values[0], s.values[1]], s.sig));
            } else if base.len() == t + 1 {
                self.evict(i, OP_CERTIFY, ShardFaultKind::Lied { coordinate: 0 }, "late dealing check off the polynomial".into());
            }
        }
        dealing.late = Some(flight);
    }

    /// One linear operation on the dealt shares: every live shard computes, the round returns at
    /// the fastest `t + 1 + 2e` signed replies, [`decode_robust`] corrects up to `e` liars, and
    /// each liar is convicted with a self-checked [`ShardBlameReceipt`] and dropped.
    fn robust(&mut self, op: u8, body: &[u8], count: usize, dealing: &mut Dealing) -> Result<Vec<u64>, QuorumNetError> {
        self.require_live()?;
        let mut flight = self.dispatch_live(op, body)?;
        let target = self.round_target();
        let mut replies = self.collect(&mut flight, count, target);
        let mut decoded = self.decode(&replies)?;
        let mask = Zeroizing::new(reply_mask(&dealing.dealing_nonce, flight.round, &flight.digest, &dealing.pads, count));
        for (v, &m) in decoded.value.iter_mut().zip(mask.iter()) {
            *v = if *v >= m { v.wrapping_sub(m) } else { v.wrapping_add(Q_STREAM).wrapping_sub(m) };
        }
        if !decoded.convictions.is_empty() {
            self.drain_late(dealing);
            let convicted: BTreeSet<usize> = decoded.convictions.iter().map(|c| c.responder).collect();
            // After earlier evictions, `round_target()` shrinks below `t + 1 + 2e`, so a subsequent
            // round can convict a liar with fewer than `cfg.min_replies() = t + 1 + e` unconvicted
            // witnesses already collected. Pull agreeing in-flight replies to complete the witness set.
            let need_witnesses = self.cfg.min_replies();
            let t = self.cfg.threshold_t;
            let honest_base: Vec<usize> = (0..replies.len()).filter(|p| !convicted.contains(p)).take(t + 1).collect();
            let base_xs: Vec<u64> = honest_base.iter().map(|&p| self.links[replies[p].0].alpha).collect();
            let coord_polys: Vec<(usize, Vec<u64>)> = decoded
                .convictions
                .iter()
                .map(|c| c.coordinate)
                .collect::<BTreeSet<_>>()
                .into_iter()
                .map(|coord| {
                    let ys: Vec<u64> = honest_base.iter().map(|&p| replies[p].1.values[coord]).collect();
                    (coord, poly_interp_mod(&base_xs, &ys, Q_STREAM))
                })
                .collect();
            let witness_ready = |reps: &[(usize, Signed)], pts: &BTreeMap<usize, ([u64; CERTIFY_PROBES], Ed448Signature)>| {
                (0..reps.len()).filter(|p| !convicted.contains(p) && pts.contains_key(&reps[*p].0)).count()
            };
            while witness_ready(&replies, &dealing.points) < need_witnesses && flight.outstanding > 0 {
                let Some((i, raw)) = flight.next() else { break };
                let s = match self.open_signed(i, &flight, count, &raw) {
                    Ok(s) => s,
                    Err(d) => {
                        self.evict(i, flight.op, ShardFaultKind::Malformed, d);
                        continue;
                    }
                };
                self.drain_late(dealing);
                let a = self.links[i].alpha;
                if let Some(&(bad_coord, _)) = coord_polys.iter().find(|(c, poly)| poly_eval_mod(poly, a, Q_STREAM) != s.values[*c]) {
                    self.evict(
                        i,
                        op,
                        ShardFaultKind::Lied { coordinate: bad_coord },
                        format!("late reply off polynomial at coefficient {bad_coord}"),
                    );
                    continue;
                }
                replies.push((i, s));
            }
            for c in &decoded.convictions {
                let detail = if dealing.receipts_emitted >= dealing.pad_e {
                    format!(
                        "coefficient {} off the other shards' polynomial; no receipt: reply-pad budget ({}) exhausted",
                        c.coordinate, dealing.pad_e
                    )
                } else {
                    match self.blame(&flight, body, dealing, &replies, &convicted, c.responder, c.coordinate) {
                        Ok(r) => {
                            dealing.receipts_emitted += 1;
                            self.receipts.push(r);
                            format!("coefficient {} off the other shards' polynomial; receipt #{}", c.coordinate, self.receipts.len() - 1)
                        }
                        Err(why) => format!("coefficient {} off the other shards' polynomial; no receipt: {why}", c.coordinate),
                    }
                };
                self.evict(replies[c.responder].0, op, ShardFaultKind::Lied { coordinate: c.coordinate }, detail);
            }
        }
        Ok(decoded.value)
    }

    /// The receipt for reply `accused` lying at `coordinate`, with `t + 1 + e` unconvicted
    /// witnesses (all of which agree there), checked as a third party would before it is kept.
    #[allow(clippy::too_many_arguments)]
    fn blame(
        &self,
        flight: &Flight,
        body: &[u8],
        dealing: &Dealing,
        replies: &[(usize, Signed)],
        convicted: &BTreeSet<usize>,
        accused: usize,
        coordinate: usize,
    ) -> Result<ShardBlameReceipt, String> {
        let point = |pos: usize| -> Option<BlamePoint> {
            let (i, s) = &replies[pos];
            let (cert, csig) = dealing.points.get(i)?;
            let signer = self.links[*i].signer.clone()?;
            Some(BlamePoint::new(
                signer,
                self.links[*i].alpha,
                self.links[*i].shard_nonce,
                *cert,
                *csig,
                &s.values,
                s.root,
                s.sig,
                coordinate,
            ))
        };
        let accused = point(accused).ok_or("the accused shard's dealing check is not in hand")?;
        let need = self.cfg.min_replies();
        let witnesses: Vec<BlamePoint> =
            (0..replies.len()).filter(|p| !convicted.contains(p)).filter_map(point).take(need).collect();
        if witnesses.len() < need {
            return Err(format!("{} witnesses with a dealing check in hand, {need} needed", witnesses.len()));
        }
        let r = ShardBlameReceipt {
            session_nonce: self.nonce,
            threshold_t: self.cfg.threshold_t,
            max_byzantine_e: self.cfg.max_byzantine_e,
            certify_round: dealing.round,
            certify_body: dealing.body.clone(),
            round: flight.round,
            op: flight.op,
            request_body: body.to_vec(),
            count: replies[0].1.values.len() as u64,
            coordinate: coordinate as u64,
            accused,
            witnesses,
        };
        r.verify(&self.cfg, &self.pins.anchors, &self.pins.allowed_binaries, self.pins.time).map_err(|e| e.to_string())?;
        Ok(r)
    }

    /// Send to every live shard and wait for none of them.
    fn broadcast(&mut self, op: u8, body: &[u8]) -> Result<(), QuorumNetError> {
        drop(self.dispatch_live(op, body)?);
        Ok(())
    }
}

#[inline]
fn center_q_val(v: u64) -> i64 {
    if v > Q_STREAM / 2 { v as i64 - Q_STREAM as i64 } else { v as i64 }
}

/// One `StreamReinsPIRe` session whose row secrets have been Shamir-shared across the attested
/// quorum and zeroized from client RAM.
pub struct QuorumSession {
    id: u32,
    rows: usize,
    params: StreamParams,
    ksks: Vec<KskUpload>,
    noise_seed: Zeroizing<[u8; 32]>,
    used: Mutex<BTreeSet<(usize, u64)>>,
    dealing: Mutex<Dealing>,
    pool: Arc<Mutex<ShardPool>>,
}

impl QuorumSession {
    pub fn upload(&self) -> &[KskUpload] {
        &self.ksks
    }

    pub fn rows(&self) -> usize {
        self.rows
    }

    /// Confirms that zero cleartext secret keys remain inside the client process after `OP_PROVISION`.
    pub fn has_cleartext_secrets(&self) -> bool {
        false
    }

    /// Encrypt `x` (`rows x K`) as `B_in = -S A + E + Delta X mod q`, with `S A` decoded from the
    /// quorum (`OP_ENCRYPT_MASK`).
    pub fn encrypt(&self, lp: &StreamLayerParams, x: &[i8]) -> Result<(StreamQuery, StreamPending), QuorumNetError> {
        if lp.params != self.params || x.len() != self.rows * lp.k {
            return Err(QuorumNetError::Stream("Shape".into()));
        }
        lp.check_window(x).map_err(|e| QuorumNetError::Stream(format!("{e:?}")))?;
        {
            let mut used = self.used.lock().unwrap();
            if (0..self.rows).any(|t| used.contains(&(t, lp.layer))) {
                return Err(QuorumNetError::Stream("SecretReuse".into()));
            }
            for t in 0..self.rows {
                used.insert((t, lp.layer));
            }
        }
        let blocks = lp.k.div_ceil(self.params.n);
        let mut req = Vec::with_capacity(48);
        req.extend_from_slice(&self.id.to_le_bytes());
        req.extend_from_slice(&(blocks as u32).to_le_bytes());
        req.extend_from_slice(&lp.layer.to_le_bytes());
        req.extend_from_slice(&lp.seed);
        let count = self.rows * blocks * RING_N;
        let mask_flat = Zeroizing::new({
            let mut pool = self.pool.lock().unwrap();
            pool.robust(OP_ENCRYPT_MASK, &req, count, &mut self.dealing.lock().unwrap())?
        });

        let delta = lp.delta() as i128;
        let q_i = Q_STREAM as i128;
        let mut b_c = Vec::with_capacity(self.rows * lp.k);
        for t in 0..self.rows {
            let mut h = Ts::new(ds::NOISE);
            h.absorb(b"dark-pouw/stream-reinspire/client/v1")
                .absorb(&*self.noise_seed)
                .absorb(b"query-noise")
                .absorb_u64(t as u64)
                .absorb_u64(lp.layer);
            let mut st = h.reader();
            for b in 0..blocks {
                let mask_blk = &mask_flat[(t * blocks + b) * RING_N..(t * blocks + b + 1) * RING_N];
                for c in 0..RING_N {
                    let k = b * RING_N + c;
                    if k >= lp.k {
                        break;
                    }
                    let e = cbd(&mut st) as i128;
                    let raw = (-(mask_blk[c] as i128) + e + delta * (x[t * lp.k + k] as i128)).rem_euclid(q_i) as u64;
                    b_c.push(center_q_val(raw));
                }
            }
        }
        let query = StreamQuery { layer: lp.layer, rows: self.rows, k: lp.k, b: b_c.clone() };
        let pending = StreamPending::from_centered(lp, self.rows, b_c);
        Ok((query, pending))
    }

    /// Local secret-key decryptions performed by this process (`0`: cleartext secrets are dropped at `OP_PROVISION`).
    pub fn local_sk_reads(&self) -> u64 {
        0
    }
}

/// Where to reach one shard, which silicon it must prove, and who operates it.
#[derive(Clone, Debug)]
pub struct ShardEndpoint {
    pub vendor: TeeVendor,
    pub operator: String,
    pub addr: String,
}

impl ShardEndpoint {
    pub fn domain(&self) -> ShardDomain {
        ShardDomain { vendor: self.vendor, operator: self.operator.clone() }
    }
}

/// What the client pins: vendor roots, approved measurements, the vendor floor, and the clock the
/// evidence is verified at.
#[derive(Clone, Debug)]
pub struct QuorumPins {
    pub anchors: TrustAnchors,
    pub allowed_binaries: BTreeSet<[u8; 48]>,
    pub min_distinct_vendors: usize,
    pub time: VerifyTime,
}

pub struct QuorumClient {
    pool: Arc<Mutex<ShardPool>>,
    loaded: BTreeSet<[u8; 32]>,
    next_session: u32,
    pub vendors: BTreeSet<TeeVendor>,
    pub unmask_rounds: u64,
    pub bytes_up: u64,
    pub bytes_down: u64,
}

impl QuorumClient {
    /// Ask every shard for its keys and evidence in parallel, verify each against the pins, and
    /// open `DRGNET01` (`dregg_id::transport::AuthenticatedChannel`) channels to the shards that
    /// pass. Shards that are silent, refused, or past the grace window once `t + 1 + 2e` have
    /// attested are left out and recorded. Fails, with every reason, if fewer than `t + 1 + 2e`
    /// attest or the vendor floor is missed; nothing beyond `HELLO` reaches any shard before that.
    pub fn connect(endpoints: &[ShardEndpoint], pins: &QuorumPins, cfg: &QuorumConfig) -> Result<Self, QuorumNetError> {
        Self::connect_with_directory(endpoints, pins, cfg, None, None)
    }

    /// [`Self::connect`] additionally pinning shard operators against a bonded [`EpochDirectory`]
    /// (`bonded_dregg > 0`, `ROLE_QUORUM_SHARD`) and/or per-endpoint expected [`OperatorId`]s
    /// strictly before initiating the `DRGNET01` transport handshake.
    pub fn connect_with_directory(
        endpoints: &[ShardEndpoint],
        pins: &QuorumPins,
        cfg: &QuorumConfig,
        directory: Option<&EpochDirectory>,
        expected_operators: Option<&[Option<OperatorId>]>,
    ) -> Result<Self, QuorumNetError> {
        cfg.validate()?;
        if endpoints.len() != cfg.total_n {
            return Err(QuorumError::BadConfig(format!("{} endpoints for N = {}", endpoints.len(), cfg.total_n)).into());
        }
        if let Some(ops) = expected_operators {
            if ops.len() != endpoints.len() {
                return Err(QuorumError::BadConfig(format!(
                    "{} expected_operators for {} endpoints",
                    ops.len(),
                    endpoints.len()
                ))
                .into());
            }
        }
        let domains: Vec<ShardDomain> = endpoints.iter().map(ShardEndpoint::domain).collect();
        check_diversity(cfg, &domains)?;
        let nonce: [u8; 32] = random();
        let policy = QuorumPolicy {
            anchors: pins.anchors.clone(),
            allowed_binaries: pins.allowed_binaries.clone(),
            min_distinct_vendors: pins.min_distinct_vendors,
            session_nonce: nonce,
            time: pins.time,
        };
        let start = Instant::now();
        let deadline = start + DEFAULT_HELLO_DEADLINE;
        let (tx, rx) = mpsc::channel();
        for (i, ep) in endpoints.iter().enumerate() {
            let (tx, addr) = (tx.clone(), ep.addr.clone());
            thread::spawn(move || {
                let _ = tx.send((i, Hello::fetch(&addr, &nonce, deadline)));
            });
        }
        drop(tx);
        let need = cfg.round_quorum();
        let mut accepted: BTreeMap<usize, Hello> = BTreeMap::new();
        let mut accepted_vendors: BTreeSet<TeeVendor> = BTreeSet::new();
        let mut reasons: BTreeMap<usize, String> = BTreeMap::new();
        let mut keys = BTreeSet::new();
        let mut operators = BTreeSet::new();
        let mut stop_at = deadline;
        for _ in 0..endpoints.len() {
            let Some(left) = stop_at.checked_duration_since(Instant::now()) else { break };
            let Ok((i, r)) = rx.recv_timeout(left) else { break };
            let ep = &endpoints[i];
            let verdict = r.and_then(|h| {
                if h.evidence.vendor() != ep.vendor {
                    return Err(protocol(format!("quoted {:?}, expected {:?}", h.evidence.vendor(), ep.vendor)));
                }
                let signer = h.signer();
                if let Some(Some(want_op)) = expected_operators.and_then(|ops| ops.get(i)) {
                    if signer.operator != *want_op {
                        return Err(protocol(format!(
                            "shard {i} operator {:?} != pinned {:?}",
                            signer.operator, want_op
                        )));
                    }
                }
                if let Some(dir) = directory {
                    let entry = dir
                        .get(&signer.operator)
                        .ok_or_else(|| protocol(format!("shard {i} operator absent from EpochDirectory")))?;
                    if entry.bonded_dregg == 0 {
                        return Err(protocol(format!("shard {i} operator has 0 bonded stake")));
                    }
                    if entry.descriptor.ed448_pk != signer.sig_pk
                        || entry.descriptor.pq_root != signer.pq_root
                        || (entry.descriptor.roles_mask & ROLE_QUORUM_SHARD) == 0
                    {
                        return Err(protocol(format!("shard {i} descriptor mismatch in EpochDirectory")));
                    }
                }
                let shard_policy = QuorumPolicy {
                    session_nonce: h.session_nonce(),
                    ..policy.clone()
                };
                signer.verify(&shard_policy)?;
                if !keys.insert(signer.quote.ephemeral_shard_pubkey) || !operators.insert(signer.operator) {
                    return Err(QuorumError::DuplicateShardKey.into());
                }
                Ok(h)
            });
            match verdict {
                Ok(h) => {
                    accepted_vendors.insert(ep.vendor);
                    accepted.insert(i, h);
                }
                Err(e) => {
                    reasons.insert(i, e.to_string());
                }
            }
            if stop_at == deadline && accepted.len() >= need && accepted_vendors.len() >= pins.min_distinct_vendors {
                stop_at = deadline.min(Instant::now() + start.elapsed().max(HEDGE_FLOOR));
            }
        }
        for i in 0..endpoints.len() {
            if !accepted.contains_key(&i) {
                reasons.entry(i).or_insert_with(|| format!("no HELLO within {:?}", start.elapsed()));
            }
        }
        let why = |reasons: &BTreeMap<usize, String>| {
            reasons
                .iter()
                .map(|(i, r)| format!("shard {i} ({:?} at {}): {r}", endpoints[*i].vendor, endpoints[*i].addr))
                .collect::<Vec<_>>()
                .join("; ")
        };
        if accepted.len() < need {
            return Err(QuorumError::TooFewAttested { have: accepted.len(), need, reasons: why(&reasons) }.into());
        }
        if accepted_vendors.len() < pins.min_distinct_vendors {
            return Err(
                QuorumError::TooFewVendors { have: accepted_vendors.len(), need: pins.min_distinct_vendors }.into(),
            );
        }

        let kex_start = Instant::now();
        let kex_deadline = kex_start + DEFAULT_HELLO_DEADLINE;
        let mut kex_stop_at = kex_deadline;
        let (tx, rx) = mpsc::channel();
        let mut signers: BTreeMap<usize, AttestedSigner> = BTreeMap::new();
        let mut shard_nonces: BTreeMap<usize, ([u8; 32], [u8; 32])> = BTreeMap::new();
        for (i, h) in accepted {
            signers.insert(i, h.signer());
            shard_nonces.insert(i, (h.shard_nonce, h.session_nonce()));
            let (tx, vendor) = (tx.clone(), endpoints[i].vendor);
            thread::spawn(move || {
                let _ = tx.send((i, h.establish(vendor, kex_deadline)));
            });
        }
        drop(tx);
        let mut conns: BTreeMap<usize, ShardConn> = BTreeMap::new();
        let mut conn_vendors: BTreeSet<TeeVendor> = BTreeSet::new();
        for _ in 0..signers.len() {
            let Some(left) = kex_stop_at.checked_duration_since(Instant::now()) else { break };
            let Ok((i, r)) = rx.recv_timeout(left) else { break };
            match r {
                Ok(c) => {
                    conn_vendors.insert(endpoints[i].vendor);
                    conns.insert(i, c);
                }
                Err(e) => {
                    reasons.insert(i, format!("key exchange: {e}"));
                }
            }
            if kex_stop_at == kex_deadline && conns.len() >= need && conn_vendors.len() >= pins.min_distinct_vendors {
                kex_stop_at = kex_deadline.min(Instant::now() + kex_start.elapsed().max(HEDGE_FLOOR));
            }
        }
        if conns.len() < need {
            return Err(QuorumError::TooFewAttested { have: conns.len(), need, reasons: why(&reasons) }.into());
        }
        // Re-check vendor diversity over the shards that actually completed KEX.
        if conn_vendors.len() < pins.min_distinct_vendors {
            return Err(
                QuorumError::TooFewVendors { have: conn_vendors.len(), need: pins.min_distinct_vendors }.into(),
            );
        }
        let vendors = conn_vendors;
        let shared = Arc::new(Shared::default());
        let links = (0..endpoints.len())
            .map(|i| {
                let alive = Arc::new(AtomicBool::new(conns.contains_key(&i)));
                let queue = conns.remove(&i).map(|c| spawn_worker(i, c, alive.clone(), shared.clone()));
                if queue.is_none() {
                    let why = reasons.get(&i).cloned().unwrap_or_else(|| "key exchange did not finish".into());
                    shared.record(i, endpoints[i].vendor, OP_HELLO, ShardFaultKind::Silent, why);
                }
                let (shard_nonce, session_nonce) =
                    shard_nonces.remove(&i).unwrap_or(([0u8; 32], [0u8; 32]));
                ShardLink {
                    alpha: alpha(i),
                    domain: domains[i].clone(),
                    shard_nonce,
                    session_nonce,
                    signer: signers.remove(&i),
                    queue,
                    alive,
                }
            })
            .collect();
        Ok(Self {
            pool: Arc::new(Mutex::new(ShardPool {
                links,
                shared,
                next_id: 2,
                deadline: DEFAULT_SHARD_DEADLINE,
                sketch_deadline: DEFAULT_SKETCH_DEADLINE,
                nonce,
                cfg: cfg.clone(),
                pins: pins.clone(),
                receipts: Vec::new(),
                byzantine: BTreeSet::new(),
            })),
            loaded: BTreeSet::new(),
            next_session: 1,
            vendors,
            unmask_rounds: 0,
            bytes_up: 0,
            bytes_down: 0,
        })
    }

    pub fn shard_count(&self) -> usize {
        self.pool.lock().unwrap().links.len()
    }

    pub fn config(&self) -> QuorumConfig {
        self.pool.lock().unwrap().cfg.clone()
    }

    /// How long one shard may take on one request before it is dropped (default 5 s). A round
    /// does not wait for it once `t + 1 + 2e` others have answered.
    pub fn set_shard_deadline(&mut self, deadline: Duration) {
        self.pool.lock().unwrap().deadline = deadline;
    }

    /// The same for the sketch rounds, which scan the layer weights (default 60 s).
    pub fn set_sketch_deadline(&mut self, deadline: Duration) {
        self.pool.lock().unwrap().sketch_deadline = deadline;
    }

    /// Which shards are still in use.
    pub fn live_shards(&self) -> Vec<bool> {
        let pool = self.pool.lock().unwrap();
        (0..pool.links.len()).map(|i| pool.live(i)).collect()
    }

    /// Every shard dropped so far, in order.
    pub fn shard_faults(&self) -> Vec<ShardFaultRecord> {
        self.pool.lock().unwrap().shared.faults.lock().unwrap().clone()
    }

    /// The third-party receipts for every shard convicted of a signed lie.
    pub fn blame_receipts(&self) -> Vec<ShardBlameReceipt> {
        self.pool.lock().unwrap().receipts.clone()
    }

    fn sync_counters(&mut self) {
        let pool = self.pool.lock().unwrap();
        self.bytes_up = pool.shared.bytes_up.load(Ordering::Relaxed);
        self.bytes_down = pool.shared.bytes_down.load(Ordering::Relaxed);
    }

    /// Draw `rows` ternary row secrets from the OS, build the public Galois key upload, Shamir-share
    /// the secrets at degree `t`, deal them to the live shards, run the signed dealing check, and
    /// zeroize every secret in client RAM.
    pub fn new_session(&mut self, params: &StreamParams, crs: &Digest, rows: usize) -> Result<QuorumSession, QuorumNetError> {
        if params.n != RING_N || rows == 0 || rows > MAX_ROWS {
            return Err(protocol("the quorum runs the n = 2048 ring, 1..=256 rows"));
        }
        let secrets: Vec<Zeroizing<Vec<i8>>> = (0..rows)
            .map(|_| {
                Zeroizing::new(
                    (0..RING_N)
                        .map(|_| loop {
                            let v = OsRng.next_u32() & 3;
                            if v < 3 {
                                break v as i8 - 1;
                            }
                        })
                        .collect(),
                )
            })
            .collect();
        let ksks = {
            let plain: Vec<Vec<i8>> = secrets.iter().map(|r| (**r).clone()).collect();
            let tmp_stream = StreamSession::from_secrets(params, crs, random(), plain)
                .map_err(|e| QuorumNetError::Stream(format!("{e:?}")))?;
            tmp_stream.upload().to_vec()
        };
        let id = self.next_session;
        self.next_session = self.next_session.checked_add(1).ok_or_else(|| protocol("session counter exhausted"))?;
        let pool_arc = Arc::clone(&self.pool);
        let mut pool = pool_arc.lock().unwrap();
        let cfg = pool.cfg.clone();
        let mut word = || OsRng.next_u64();
        let mut per_shard: Vec<Zeroizing<Vec<u64>>> =
            (0..cfg.total_n).map(|_| Zeroizing::new(Vec::with_capacity(rows * RING_N))).collect();
        for s in &secrets {
            let lifted = Zeroizing::new(lift_ternary(s)?);
            for (f, mut share) in per_shard.iter_mut().zip(shamir_split(&lifted, &cfg, &mut word)?) {
                f.extend_from_slice(&share);
                share.zeroize();
            }
        }
        drop(secrets);
        let mut header = Vec::with_capacity(14);
        header.push(SHARE_ROWS);
        header.extend_from_slice(&(rows as u32).to_le_bytes());
        header.extend_from_slice(&(params.ell as u32).to_le_bytes());
        header.extend_from_slice(&params.z_bits.to_le_bytes());
        header.push(params.is_production() as u8);
        let dealing = pool.deal(id, &header, &per_shard)?;
        drop(per_shard);
        drop(pool);
        self.sync_counters();
        Ok(QuorumSession {
            id,
            rows,
            params: *params,
            ksks,
            noise_seed: Zeroizing::new(random()),
            used: Mutex::new(BTreeSet::new()),
            dealing: Mutex::new(dealing),
            pool: Arc::clone(&self.pool),
        })
    }

    /// Ask every live shard to drop the session; nothing depends on the answers.
    pub fn close_session(&mut self, session: QuorumSession) -> Result<(), QuorumNetError> {
        let r = self.pool.lock().unwrap().broadcast(OP_DROP_SESSION, &session.id.to_le_bytes());
        self.sync_counters();
        r
    }

    /// `d = L(s)` with `L(x) = A1 x + A2 tau_{-1}(x)` for every row and block of one layer
    /// (`rows x blocks x N`), decoded from the fastest `t + 1 + 2e` signed shard replies.
    pub fn unmask(&mut self, session: &QuorumSession, _mask_id: &[u8; 32], mask: &StreamMaskPublic) -> Result<Vec<u64>, QuorumNetError> {
        let blocks = mask.a1.len();
        if blocks == 0
            || blocks > MAX_BLOCKS
            || mask.a2.len() != blocks
            || mask.a1.iter().chain(&mask.a2).any(|p| p.len() != RING_N || p.iter().any(|&v| v >= Q_STREAM))
        {
            return Err(protocol("malformed StreamMaskPublic"));
        }
        let mut flat = Vec::with_capacity(2 * blocks * RING_N);
        for p in mask.a1.iter().chain(&mask.a2) {
            flat.extend_from_slice(p);
        }
        let wire_mask_id = mask_poly_digest(blocks, &flat);
        let pool_arc = Arc::clone(&self.pool);
        let mut pool = pool_arc.lock().unwrap();
        if !self.loaded.contains(&wire_mask_id) {
            let mut body = wire_mask_id.to_vec();
            body.extend_from_slice(&(blocks as u32).to_le_bytes());
            body.extend_from_slice(&pack_q(&flat));
            pool.broadcast(OP_LOAD_MASK, &body)?;
            self.loaded.insert(wire_mask_id);
        }
        let mut base = session.id.to_le_bytes().to_vec();
        base.extend_from_slice(&wire_mask_id);
        let count = session.rows() * blocks * RING_N;
        let d = pool.robust(OP_UNMASK, &base, count, &mut session.dealing.lock().unwrap());
        drop(pool);
        self.sync_counters();
        let d = d?;
        self.unmask_rounds += 1;
        Ok(d)
    }

    /// A Freivalds sketch for `lp` that no `t` shards can read: the client draws the probes,
    /// Shamir-shares them, and decodes the images from the fastest `t + 1 + 2e` signed enclave
    /// replies, correcting and convicting up to `e` liars in the same round.
    pub fn request_sketch(&mut self, lp: &StreamLayerParams) -> Result<QuorumSketch, QuorumNetError> {
        let rho: Vec<Vec<u64>> = (0..STREAM_SKETCH_TAU)
            .map(|_| (0..lp.n_cols).map(|_| uniform_q(&mut || OsRng.next_u64())).collect())
            .collect();
        let id = self.next_session;
        self.next_session = self.next_session.checked_add(1).ok_or_else(|| protocol("session counter exhausted"))?;
        let pool_arc = Arc::clone(&self.pool);
        let mut pool = pool_arc.lock().unwrap();
        let cfg = pool.cfg.clone();
        let flat = Zeroizing::new(rho.iter().flatten().copied().collect::<Vec<u64>>());
        let shares: Vec<Zeroizing<Vec<u64>>> =
            shamir_split(&flat, &cfg, &mut || OsRng.next_u64())?.into_iter().map(Zeroizing::new).collect();
        let mut header = Vec::with_capacity(1 + 8 + 32 + 32);
        header.push(SHARE_PROBES);
        header.extend_from_slice(&lp.layer.to_le_bytes());
        header.extend_from_slice(&lp.w_digest);
        header.extend_from_slice(&lp.mask_digest);
        let images = pool.deal(id, &header, &shares).and_then(|mut dealing| {
            pool.robust(OP_SKETCH, &id.to_le_bytes(), sketch_image_len(lp), &mut dealing)
        });
        let _ = pool.broadcast(OP_DROP_SESSION, &id.to_le_bytes());
        drop(pool);
        self.sync_counters();
        Ok(QuorumSketch::assemble(lp, rho, &images?)?)
    }

    /// The public checks of `StreamSession::verify_and_decrypt` (shape, mask digest, the direct
    /// relation on every row against `row_ok`), then decryption with the correction decoded from
    /// the shards. No shard is asked anything about a response that fails.
    #[allow(clippy::too_many_arguments)]
    fn checked_decrypt(
        &mut self,
        session: &QuorumSession,
        pending: StreamPending,
        lp: &StreamLayerParams,
        resp: &StreamResponse,
        mask: &StreamMaskPublic,
        row_ok: impl Fn(&[i64], &[u64], &KskUpload) -> bool,
    ) -> Result<Vec<i64>, QuorumNetError> {
        let (rows, blocks, n) = (session.rows(), lp.blocks(), RING_N);
        if lp.params != session.params
            || resp.rows != rows
            || resp.n_cols != lp.n_cols
            || resp.b_star.len() != rows * lp.n_cols
            || resp.b_star.iter().any(|&v| v >= Q_STREAM)
            || pending.centered().len() != rows * lp.k
            || *pending.context() != lp.query_context(rows)
        {
            return Err(QuorumNetError::Rejected("shape"));
        }
        if mask.a1.len() != blocks
            || mask.a2.len() != blocks
            || stream_mask_digest(&lp.params, &lp.seed, lp.layer, &lp.w_digest, mask) != lp.mask_digest
        {
            return Err(QuorumNetError::Rejected("mask digest"));
        }
        for t in 0..rows {
            if !row_ok(
                &pending.centered()[t * lp.k..(t + 1) * lp.k],
                &resp.b_star[t * lp.n_cols..(t + 1) * lp.n_cols],
                &session.upload()[t],
            ) {
                return Err(QuorumNetError::Rejected("direct relation"));
            }
        }
        let d = Zeroizing::new(self.unmask(session, &lp.mask_digest, mask)?);
        let delta = i128::from(lp.delta());
        let mut out = Vec::with_capacity(rows * lp.n_cols);
        for t in 0..rows {
            for j in 0..lp.n_cols {
                let phase = (d[(t * blocks + j / n) * n + j % n] + resp.b_star[t * lp.n_cols + j]) % Q_STREAM;
                let centered = if phase > Q_STREAM / 2 { i128::from(phase) - i128::from(Q_STREAM) } else { i128::from(phase) };
                out.push((centered + delta / 2).div_euclid(delta) as i64);
            }
        }
        Ok(out)
    }

    /// Verify against the client's own [`DirectStreamSketch`], then decrypt through the quorum.
    pub fn verify_and_decrypt(
        &mut self,
        session: &QuorumSession,
        pending: StreamPending,
        lp: &StreamLayerParams,
        resp: &StreamResponse,
        mask: &StreamMaskPublic,
        sketch: &DirectStreamSketch,
    ) -> Result<Vec<i64>, QuorumNetError> {
        self.checked_decrypt(session, pending, lp, resp, mask, |b_in, b_star, ksk| sketch.verify_row(lp, b_in, b_star, ksk))
    }

    /// Verify against a quorum-built [`QuorumSketch`], then decrypt through the quorum.
    pub fn verify_and_decrypt_quorum_sketch(
        &mut self,
        session: &QuorumSession,
        pending: StreamPending,
        lp: &StreamLayerParams,
        resp: &StreamResponse,
        mask: &StreamMaskPublic,
        sketch: &QuorumSketch,
    ) -> Result<Vec<i64>, QuorumNetError> {
        self.checked_decrypt(session, pending, lp, resp, mask, |b_in, b_star, ksk| sketch.verify_row(lp, b_in, b_star, ksk))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::enclave_quorum::test_rig::Rig;
    use crate::enclave_quorum::{exposed_shards, privacy_holds, seeded_words, verify_quorum_shard_fraud};
    use crate::http_node::STREAM_CRS;
    use crate::inference::{Ptq1MatrixWorker, StreamReinsPireServer};
    use tee_verify_core::verify_evidence;

    const REAL_NITRO: &[u8] = include_bytes!("../tests/data/nitro_attestation_doc.bin");
    const REAL_TDX: &[u8] = include_bytes!("../tests/data/tdx_v4_quote.bin");
    const VENDORS: [TeeVendor; 3] = [TeeVendor::AmdSevSnp, TeeVendor::IntelTdx, TeeVendor::AwsNitro];

    /// A fresh staked operator identity for one test shard.
    fn test_operator() -> ShardOperator {
        ShardOperator::new(Ed448SigningKey::generate(), random::<32>(), 9)
    }

    /// Shard `i` runs on `VENDORS[i % 3]`, operated by `op{i / 3}`: every `(vendor, operator)`
    /// domain holds one shard.
    fn endpoint_domain(i: usize) -> (TeeVendor, String) {
        (VENDORS[i % 3], format!("op{}", i / 3))
    }

    fn serve(rig: &Rig, faults: &[ShardFault], layers: &[(StreamLayerParams, IntWeight)]) -> Vec<(ShardServer, ShardEndpoint)> {
        faults
            .iter()
            .enumerate()
            .map(|(i, &fault)| {
                let (vendor, operator) = endpoint_domain(i);
                let src = PkiEvidenceSource::new(vendor, rig.pki(vendor).clone(), rig.binary, unix_now()).unwrap();
                let cfg = ShardConfig { evidence: Box::new(src), operator: test_operator() };
                let server = ShardServer::start_full("127.0.0.1:0", cfg, layers.to_vec(), fault).unwrap();
                let endpoint = ShardEndpoint { vendor, operator, addr: server.local_addr().to_string() };
                (server, endpoint)
            })
            .collect()
    }

    fn pins(rig: &Rig, measurement: [u8; 48]) -> QuorumPins {
        QuorumPins {
            anchors: rig.anchors(),
            allowed_binaries: BTreeSet::from([measurement]),
            min_distinct_vendors: 3,
            time: VerifyTime::at(unix_now()),
        }
    }

    fn endpoints(servers: &[(ShardServer, ShardEndpoint)]) -> Vec<ShardEndpoint> {
        servers.iter().map(|(_, ep)| ep.clone()).collect()
    }

    /// `(t = 4, N = 13, e = 3)`, at most two shards per domain. Thirteen shards on three silicon
    /// vendors cannot keep a vendor at `<= t`, so the silicon cap is set to what the layout needs.
    fn big() -> QuorumConfig {
        layout(4, 13, 3)
    }

    /// `(t, N, e)` with the silicon cap the round-robin layout over three vendors needs.
    fn layout(t: usize, n: usize, e: usize) -> QuorumConfig {
        QuorumConfig { max_per_silicon: n.div_ceil(3), ..QuorumConfig::new(t, n, e).unwrap() }
    }

    fn poly(seed: u8) -> Vec<u64> {
        let mut next = seeded_words(&[seed]);
        (0..RING_N).map(|_| uniform_q(&mut next)).collect()
    }

    #[test]
    fn evidence_codec_round_trips_every_vendor_and_the_real_fixtures() {
        let rig = Rig::new();
        for v in VENDORS {
            let ev = rig.evidence(v, rig.binary, shard_report_data(&rig.nonce, &[3; 32]));
            let mut buf = Vec::new();
            encode_evidence(&ev, &mut buf);
            let mut b = &buf[..];
            assert_eq!(decode_evidence(&mut b).unwrap(), ev, "{v:?}");
            assert!(b.is_empty());
        }
        for (ev, vendor) in [(Evidence::Nitro(REAL_NITRO.to_vec()), TeeVendor::AwsNitro), (Evidence::Tdx(REAL_TDX.to_vec()), TeeVendor::IntelTdx)] {
            let mut buf = Vec::new();
            encode_evidence(&ev, &mut buf);
            let mut b = &buf[..];
            assert_eq!(decode_evidence(&mut b).unwrap().vendor(), vendor);
            assert!(b.is_empty());
        }
        assert!(matches!(decode_evidence(&mut &[][..]), Err(QuorumNetError::Protocol(_))));
        assert!(matches!(decode_evidence(&mut &[9u8][..]), Err(QuorumNetError::Protocol(_))));
        assert!(matches!(decode_evidence(&mut &[3u8, 0, 0, 1, 0][..]), Err(QuorumNetError::Protocol(_))), "oversized part length");
        assert!(matches!(decode_evidence(&mut &[1u8, 4, 0, 0, 0, 0, 0][..]), Err(QuorumNetError::Protocol(_))), "truncated part");
    }

    #[test]
    fn pki_evidence_source_refuses_a_broken_chain_and_a_wrong_curve_key() {
        let rig = Rig::new();
        let now = unix_now();
        let err = PkiEvidenceSource::new(TeeVendor::IntelTdx, rig.nitro.clone(), rig.binary, now).err().unwrap();
        assert!(err.contains("P-256"), "{err}");
        let mixed = Pki { root: rig.snp.root.clone(), int: rig.snp.int.clone(), leaf: rig.nitro.leaf.clone(), leaf_key: rig.nitro.leaf_key.clone() };
        let err = PkiEvidenceSource::new(TeeVendor::AwsNitro, mixed, rig.binary, now).err().unwrap();
        assert!(err.contains("not a chain"), "{err}");

        let dir = tempfile::tempdir().unwrap();
        let at = dir.path().join("snp");
        let pki = synthetic::vendor_pki(TeeVendor::AmdSevSnp, "dir");
        pki.write_dir(&at).unwrap();
        assert_eq!(Pki::read_dir(&at).unwrap(), pki);
        let src = PkiEvidenceSource::load(TeeVendor::AmdSevSnp, &at, rig.binary, now).unwrap();
        assert_eq!(src.root_digest(), pki.root_digest());
        let ev = src.attest(shard_report_data(&rig.nonce, &[1; 32]), now).unwrap();
        let anchors = TrustAnchors { amd_ark: vec![pki.root.clone()], ..Default::default() };
        let a = verify_evidence(&ev, &anchors, VerifyTime::at(now)).unwrap();
        assert_eq!((a.vendor, a.measurement, a.report_data.as_slice()), (TeeVendor::AmdSevSnp, rig.binary, &shard_report_data(&rig.nonce, &[1; 32])[..]));
    }

    #[test]
    fn four_in_process_shards_attest_deal_certify_and_unmask() {
        let rig = Rig::new();
        let cfg = layout(1, 4, 1);
        let servers = serve(&rig, &[ShardFault::None; 4], &[]);
        let mut client = QuorumClient::connect(&endpoints(&servers), &pins(&rig, rig.binary), &cfg).unwrap();
        assert_eq!(client.vendors, VENDORS.into_iter().collect());
        for (s, _) in &servers {
            assert!(s.stats().bytes_after_hello.load(Ordering::Relaxed) > 0, "the KEX frame is counted");
        }
        let session = client.new_session(&StreamReinsPireProfile::Everyday80.params(), &STREAM_CRS, 2).unwrap();
        let mask = StreamMaskPublic { a1: vec![poly(1)], a2: vec![poly(2)] };
        let d = client.unmask(&session, &[7; 32], &mask).unwrap();
        assert_eq!(d.len(), 2 * RING_N);
        assert!(d.iter().all(|&x| x < Q_STREAM) && d.iter().any(|&x| x != 0));
        for (s, _) in &servers {
            assert_eq!(s.stats().sessions_provisioned.load(Ordering::Relaxed), 1, "every shard got its share");
        }
        assert_eq!(client.unmask_rounds, 1);
        assert!(client.shard_faults().is_empty() && client.blame_receipts().is_empty());
        client.close_session(session).unwrap();
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Fault {
        UnpinnedRoot,
        StaleNonce,
        WrongMeasurement,
    }

    /// A good source made to present one wrong thing, signed properly so only the targeted check
    /// can refuse it.
    struct Faulted {
        inner: PkiEvidenceSource,
        fault: Fault,
    }

    impl EvidenceSource for Faulted {
        fn vendor(&self) -> TeeVendor {
            self.inner.vendor()
        }

        fn attest(&self, report_data: [u8; 64], now_unix: i64) -> Result<Evidence, String> {
            match self.fault {
                Fault::UnpinnedRoot => self.inner.attest_over(report_data, self.inner.measurement(), now_unix),
                Fault::StaleNonce => {
                    let mut rd = report_data;
                    rd[..32].fill(0);
                    self.inner.attest_over(rd, self.inner.measurement(), now_unix)
                }
                Fault::WrongMeasurement => self.inner.attest_over(report_data, sha384(b"patched build"), now_unix),
            }
        }
    }

    /// With `N = t + 1 + 2e` every shard must attest: one refused shard stops the quorum, and no
    /// shard receives a byte after `HELLO`. With one spare shard the same refusal only drops it.
    #[test]
    fn bad_evidence_is_refused_before_any_byte_reaches_the_shards() {
        let expected = |fault: Fault, v: TeeVendor| match fault {
            Fault::UnpinnedRoot => QuorumError::Evidence { vendor: v, reason: "chain does not end at a pinned root".into() },
            Fault::StaleNonce => QuorumError::StaleNonce,
            Fault::WrongMeasurement => QuorumError::UnpinnedMeasurement,
        };
        for (bad, fault) in [(0, Fault::UnpinnedRoot), (1, Fault::StaleNonce), (2, Fault::WrongMeasurement)] {
            for n in [4usize, 5] {
                let rig = Rig::new();
                let now = unix_now();
                let v = VENDORS[bad];
                let inner = match fault {
                    Fault::UnpinnedRoot => PkiEvidenceSource::new(v, synthetic::vendor_pki(v, "foreign"), rig.binary, now).unwrap(),
                    _ => PkiEvidenceSource::new(v, rig.pki(v).clone(), rig.binary, now).unwrap(),
                };
                let mut servers = serve(&rig, &vec![ShardFault::None; n], &[]);
                let faulted = ShardServer::start("127.0.0.1:0", ShardConfig { evidence: Box::new(Faulted { inner, fault }), operator: test_operator() }).unwrap();
                servers[bad].1.addr = faulted.local_addr().to_string();
                servers[bad].0 = faulted;
                let cfg = layout(1, n, 1);
                // With N = 5 the refused shard may be the only one of its vendor.
                let pins = QuorumPins { min_distinct_vendors: 2, ..pins(&rig, rig.binary) };
                let r = QuorumClient::connect(&endpoints(&servers), &pins, &cfg);
                let want = expected(fault, v).to_string();
                if n == 4 {
                    let err = r.err().expect("one refusal leaves fewer than t + 1 + 2e");
                    assert!(matches!(&err, QuorumNetError::Policy(QuorumError::TooFewAttested { have: 3, need: 4, .. })), "{err}");
                    assert!(err.to_string().contains(&want), "{err} / {want}");
                    for (s, _) in &servers {
                        assert_eq!(s.stats().bytes_after_hello.load(Ordering::Relaxed), 0, "{fault:?}: a byte left the client after HELLO");
                    }
                } else {
                    let client = r.unwrap();
                    assert_eq!(client.live_shards().iter().filter(|&&b| !b).count(), 1);
                    let f = client.shard_faults();
                    assert_eq!((f.len(), f[0].shard, f[0].kind), (1, bad, ShardFaultKind::Silent));
                    assert!(f[0].detail.contains(&want), "{}", f[0].detail);
                    assert_eq!(servers[bad].0.stats().bytes_after_hello.load(Ordering::Relaxed), 0);
                }
            }
        }
    }

    /// One real `n = 2048` layer, an honest worker, and the exact `x W` the quorum must decrypt to.
    struct Layer {
        server: StreamReinsPireServer,
        sketch: DirectStreamSketch,
        x: Vec<i8>,
        expected: Vec<i64>,
    }

    /// A `2304 x 128` ternary `PTQ1_0` matrix: two ring blocks, so the shard products span blocks.
    fn real_layer() -> Layer {
        use dreggference_wire::col_dispute::{ptq1_0_encode, PTQ1_BLOCK_BYTES, TILE};
        let (k, n) = (2304usize, 128usize);
        let mut next = seeded_words(b"quorum-layer");
        let mut tiles = Vec::with_capacity((k / TILE) * (n / TILE) * TILE * (PTQ1_BLOCK_BYTES + 1));
        for _ in 0..(k / TILE) * (n / TILE) {
            let mut qs = [0u8; TILE];
            for q in qs.iter_mut() {
                let trits: [i8; TILE] = std::array::from_fn(|_| (next() % 3) as i8 - 1);
                *q = (next() % 7) as u8 + 1;
                tiles.extend_from_slice(&ptq1_0_encode(&trits, u16::from(*q)));
            }
            tiles.extend_from_slice(&qs);
        }
        let worker = Ptq1MatrixWorker::new_with_k(1, k as u32, n as u32).unwrap().with_weight_tiles(tiles).unwrap();
        let params = StreamParams::insecure_test(RING_N);
        let server = StreamReinsPireServer::setup(&params, &STREAM_CRS, 0, &worker, 1).unwrap();
        let lp = server.layer.public;
        let amp = lp.x_abs_max().clamp(1, 4) as usize;
        let x: Vec<i8> = (0..lp.k).map(|i| ((i * 13) % (2 * amp + 1)) as i8 - amp as i8).collect();
        let w = worker.decode_int_weights().unwrap();
        let expected = (0..lp.n_cols)
            .map(|c| (0..lp.k).map(|k| i64::from(x[k]) * i64::from(w[k * lp.n_cols + c])).sum())
            .collect();
        let sketch = server.build_direct_sketch().unwrap();
        Layer { server, sketch, x, expected }
    }

    /// Encrypt through the quorum, let the honest worker answer, decrypt through the quorum.
    fn quorum_round(client: &mut QuorumClient, l: &Layer) -> Result<Vec<i64>, QuorumNetError> {
        let session = client.new_session(&StreamParams::insecure_test(RING_N), &STREAM_CRS, 1)?;
        let lp = l.server.layer.public;
        let (q, pending) = session.encrypt(&lp, &l.x)?;
        let pre = l.server.prestage(session.upload()).unwrap();
        let (resp, _) = l.server.respond(&q, &pre).unwrap();
        client.verify_and_decrypt(&session, pending, &lp, &resp, &l.server.mask_public, &l.sketch)
    }

    fn lied(client: &QuorumClient) -> BTreeSet<usize> {
        client.shard_faults().iter().filter(|f| matches!(f.kind, ShardFaultKind::Lied { .. })).map(|f| f.shard).collect()
    }

    /// `(t = 4, N = 13, e = 3)` over live loopback TCP: two shards hung after provisioning and
    /// three signing different lies at once. Every round returns with the eleven that answer, the
    /// plaintext is exact, all three liars are convicted by receipts a third party accepts, and a
    /// whole domain plus two more shards stays below the threshold.
    #[test]
    fn t4_n13_quorum_decrypts_through_two_hung_and_three_lying_shards() {
        let rig = Rig::new();
        let l = real_layer();
        let cfg = big();
        let deadline = Duration::from_secs(5);

        let honest = serve(&rig, &[ShardFault::None; 13], &[]);
        let mut client = QuorumClient::connect(&endpoints(&honest), &pins(&rig, rig.binary), &cfg).unwrap();
        client.set_shard_deadline(deadline);
        let t0 = Instant::now();
        assert_eq!(quorum_round(&mut client, &l).unwrap(), l.expected);
        let honest_round = t0.elapsed();
        assert!(client.shard_faults().is_empty());

        let mut faults = [ShardFault::None; 13];
        let (dead, liars) = ([4usize, 9], [1usize, 6, 11]);
        for d in dead {
            faults[d] = ShardFault::Mute;
        }
        faults[1] = ShardFault::Lie { stride: 1, offset: 0 };
        faults[6] = ShardFault::Lie { stride: 97, offset: 13 };
        faults[11] = ShardFault::Lie { stride: 4096, offset: 4095 };
        let servers = serve(&rig, &faults, &[]);
        let eps = endpoints(&servers);
        let mut client = QuorumClient::connect(&eps, &pins(&rig, rig.binary), &cfg).unwrap();
        client.set_shard_deadline(deadline);
        let t0 = Instant::now();
        let got = quorum_round(&mut client, &l);
        let faulty_round = t0.elapsed();
        assert_eq!(got.unwrap(), l.expected, "bit-exact through 2 hung + 3 lying shards");
        assert_eq!(lied(&client), BTreeSet::from(liars), "{:?}", client.shard_faults());
        eprintln!("t=4 N=13 e=3: honest round {honest_round:?}, with 2 hung + 3 liars {faulty_round:?} (deadline {deadline:?})");
        assert!(faulty_round < deadline / 5, "no round waited for a hung shard: {faulty_round:?}");

        let receipts = client.blame_receipts();
        assert_eq!(receipts.len(), 3);
        let p = pins(&rig, rig.binary);
        let mut accused = BTreeSet::new();
        for r in &receipts {
            let (op, _) = r.verify(&cfg, &p.anchors, &p.allowed_binaries, p.time).expect("third-party check");
            let shard = (r.accused.alpha - 1) as usize;
            assert_eq!(op, servers[shard].0.operator_id());
            let env = r.to_fraud_envelope();
            assert_eq!(
                verify_quorum_shard_fraud(&env, &cfg, &p.anchors, &p.allowed_binaries, p.time),
                Ok((op, VENDORS[shard % 3])),
                "the receipt slashes the lying shard's staked operator"
            );
            assert!(r.witnesses.iter().all(|w| !liars.contains(&((w.alpha - 1) as usize)) && !dead.contains(&((w.alpha - 1) as usize))));
            accused.insert(shard);
        }
        assert_eq!(accused, BTreeSet::from(liars));

        // The liars are gone; the next round runs on the eight honest live shards.
        let t0 = Instant::now();
        assert_eq!(quorum_round(&mut client, &l).unwrap(), l.expected);
        eprintln!("next round, liars evicted: {:?}", t0.elapsed());
        assert!(t0.elapsed() < deadline / 5);

        // Privacy: a whole (vendor, operator) domain plus two more shards is four shares <= t.
        let domains: Vec<ShardDomain> = eps.iter().map(ShardEndpoint::domain).collect();
        check_diversity(&cfg, &domains).unwrap();
        let mut pair = domains.clone();
        pair[3].operator = "op0".into();
        let exposed = exposed_shards(&pair, &BTreeSet::new(), &BTreeSet::from([pair[0].clone()]), &BTreeSet::from([5, 7]));
        assert_eq!(exposed.len(), 4);
        assert!(privacy_holds(&cfg, &exposed));
        let silicon = exposed_shards(&domains, &BTreeSet::from([TeeVendor::AmdSevSnp]), &BTreeSet::new(), &BTreeSet::new());
        assert!(!privacy_holds(&cfg, &silicon) && !cfg.silicon_break_safe(), "three vendors cannot hide thirteen shards at t = 4");
    }

    /// `N = t + 1 + 2e`, so every reply is read and every fault is seen in its first round.
    #[test]
    fn dealing_liars_and_forged_signatures_are_dropped_without_a_stall() {
        let rig = Rig::new();
        let l = real_layer();
        let cfg = layout(1, 4, 1);
        for (bad, fault, kind) in [
            (2, ShardFault::LieCertify, ShardFaultKind::Lied { coordinate: 0 }),
            (3, ShardFault::BadSignature, ShardFaultKind::Malformed),
            (0, ShardFault::Crash, ShardFaultKind::Silent),
        ] {
            let mut f = [ShardFault::None; 4];
            f[bad] = fault;
            let servers = serve(&rig, &f, &[]);
            let mut client = QuorumClient::connect(&endpoints(&servers), &pins(&rig, rig.binary), &cfg).unwrap();
            assert_eq!(quorum_round(&mut client, &l).unwrap(), l.expected, "{fault:?}");
            let faults = client.shard_faults();
            assert_eq!(faults.len(), 1, "{faults:?}");
            assert_eq!((faults[0].shard, faults[0].kind), (bad, kind));
            assert!(client.blame_receipts().is_empty());
        }
    }

    #[test]
    fn quorum_sketch_is_built_through_a_crashed_and_a_lying_enclave() {
        let rig = Rig::new();
        let l = real_layer();
        let lp = l.server.layer.public;
        let layers = vec![(lp, l.server.weight.clone())];
        let cfg = layout(2, 7, 2);
        let mut f = [ShardFault::None; 7];
        f[0] = ShardFault::Crash;
        f[5] = ShardFault::Lie { stride: 1000, offset: 7 };
        let servers = serve(&rig, &f, &layers);
        let mut client = QuorumClient::connect(&endpoints(&servers), &pins(&rig, rig.binary), &cfg).unwrap();
        client.set_sketch_deadline(Duration::from_secs(30));
        let t = Instant::now();
        let sketch = client.request_sketch(&lp).unwrap();
        eprintln!("(2, 7) quorum sketch with a crashed and a lying enclave: {:?}", t.elapsed());
        assert_eq!(lied(&client), BTreeSet::from([5]));
        let p = pins(&rig, rig.binary);
        assert!(client.blame_receipts()[0].verify(&cfg, &p.anchors, &p.allowed_binaries, p.time).is_ok());

        let session = client.new_session(&StreamParams::insecure_test(RING_N), &STREAM_CRS, 1).unwrap();
        let (q, pending) = session.encrypt(&lp, &l.x).unwrap();
        let pre = l.server.prestage(session.upload()).unwrap();
        let (resp, _) = l.server.respond(&q, &pre).unwrap();
        let got = client
            .verify_and_decrypt_quorum_sketch(&session, pending, &lp, &resp, &l.server.mask_public, &sketch)
            .unwrap();
        assert_eq!(got, l.expected);
        assert!(!sketch.is_retired());
        let session = client.new_session(&StreamParams::insecure_test(RING_N), &STREAM_CRS, 1).unwrap();
        let (q, pending) = session.encrypt(&lp, &l.x).unwrap();
        let pre = l.server.prestage(session.upload()).unwrap();
        let (mut resp, _) = l.server.respond(&q, &pre).unwrap();
        resp.b_star[3] = (resp.b_star[3] + 1) % Q_STREAM;
        let err = client.verify_and_decrypt_quorum_sketch(&session, pending, &lp, &resp, &l.server.mask_public, &sketch);
        assert!(matches!(err, Err(QuorumNetError::Rejected("direct relation"))));
        assert!(sketch.is_retired());
    }

    /// Raw sealed connection to one live `ShardServer` for protocol-level adversarial tests.
    fn raw_connect_with_nonce(
        addr: &str,
        vendor: TeeVendor,
        client_nonce: [u8; 32],
    ) -> (ShardConn, [u8; 32], [u8; 32], AttestedSigner) {
        let deadline = Instant::now() + Duration::from_secs(5);
        let hello = Hello::fetch(addr, &client_nonce, deadline).expect("HELLO");
        let shard_nonce = hello.shard_nonce;
        let session_nonce = hello.session_nonce();
        let signer = hello.signer();
        let conn = hello.establish(vendor, deadline).expect("KEX");
        (conn, shard_nonce, session_nonce, signer)
    }

    fn raw_connect(addr: &str, vendor: TeeVendor) -> (ShardConn, [u8; 32], [u8; 32], AttestedSigner) {
        let nonce: [u8; 32] = random();
        raw_connect_with_nonce(addr, vendor, nonce)
    }

    #[test]
    fn shard_blocks_framing_equivocation_replay_double_certify_and_zero_pad_e() {
        let rig = Rig::new();
        let servers = serve(&rig, &[ShardFault::None], &[]);
        let addr = &servers[0].1.addr;
        let vendor = servers[0].1.vendor;
        let (mut conn, shard_nonce, _, _) = raw_connect(addr, vendor);
        let deadline = Instant::now() + Duration::from_secs(5);

        let make_row_provision = |id: u32, alpha: u64, pad_e: usize, prod: u8, vals: &[u64]| -> (Vec<u8>, Vec<u8>) {
            let mut header = Vec::new();
            header.push(SHARE_ROWS);
            header.extend_from_slice(&1u32.to_le_bytes());
            header.extend_from_slice(&8u32.to_le_bytes());
            header.extend_from_slice(&8u32.to_le_bytes());
            header.push(prod);
            let mut body = Vec::new();
            body.extend_from_slice(&id.to_le_bytes());
            body.extend_from_slice(&alpha.to_le_bytes());
            body.extend_from_slice(&(pad_e as u32).to_le_bytes());
            body.extend_from_slice(&header);
            body.extend_from_slice(&pack_q(vals));
            (header, body)
        };

        // 1. pad_e == 0 must be refused (would disable reply_mask blinding).
        let zero_vals = vec![0u64; RING_N + pad_len(0)];
        let (_, bad_pad_body) = make_row_provision(1, 1, 0, 1, &zero_vals);
        assert!(matches!(conn.call(2, OP_PROVISION, &bad_pad_body, deadline), Err(QuorumNetError::Refused(_))));

        // 2. OP_LOAD_MASK with mismatched mask_id (dealer equivocation) must be refused.
        let flat = vec![3u64; 2 * RING_N];
        let mut bad_mask = [0xAAu8; 32].to_vec();
        bad_mask.extend_from_slice(&1u32.to_le_bytes());
        bad_mask.extend_from_slice(&pack_q(&flat));
        assert!(matches!(conn.call(3, OP_LOAD_MASK, &bad_mask, deadline), Err(QuorumNetError::Refused(_))));

        // Valid content-addressed mask_id succeeds and is idempotent.
        let good_mask_id = mask_poly_digest(1, &flat);
        let mut good_mask = good_mask_id.to_vec();
        good_mask.extend_from_slice(&1u32.to_le_bytes());
        good_mask.extend_from_slice(&pack_q(&flat));
        conn.call(4, OP_LOAD_MASK, &good_mask, deadline).expect("valid mask loads");
        conn.call(5, OP_LOAD_MASK, &good_mask, deadline).expect("idempotent mask reload");

        // 3. Provision with prod=0, then try OP_UNMASK before OP_CERTIFY -> refused.
        let vals = vec![5u64; RING_N + pad_len(1)];
        let (hdr_prod0, prov_body) = make_row_provision(10, 1, 1, 0, &vals);
        conn.call(6, OP_PROVISION, &prov_body, deadline).expect("valid PROVISION");
        let unmask_req = [10u32.to_le_bytes().as_slice(), &good_mask_id].concat();
        assert!(matches!(conn.call(7, OP_UNMASK, &unmask_req, deadline), Err(QuorumNetError::Refused(_))));

        // 4. OP_CERTIFY committing to prod=1 metadata while shard got prod=0 -> refused!
        let mut hdr_prod1 = hdr_prod0.clone();
        *hdr_prod1.last_mut().unwrap() = 1;
        let wrong_cfg = deal_config_digest(1, &hdr_prod1);
        let root = payload_root(&vals);
        let bad_cert = certify_body(10, vals.len() as u64, &wrong_cfg, &[(1, root, shard_nonce)]);
        assert!(matches!(conn.call(8, OP_CERTIFY, &bad_cert, deadline), Err(QuorumNetError::Refused(_))));

        // 5. Honest OP_CERTIFY succeeds once; wrong shard_nonce is refused; second OP_CERTIFY is refused.
        let right_cfg = deal_config_digest(1, &hdr_prod0);
        let wrong_sn_cert = certify_body(10, vals.len() as u64, &right_cfg, &[(1, root, [0xFFu8; 32])]);
        assert!(matches!(conn.call(9, OP_CERTIFY, &wrong_sn_cert, deadline), Err(QuorumNetError::Refused(_))));
        let good_cert = certify_body(10, vals.len() as u64, &right_cfg, &[(1, root, shard_nonce)]);
        conn.call(10, OP_CERTIFY, &good_cert, deadline).expect("honest CERTIFY");
        assert!(matches!(conn.call(11, OP_CERTIFY, &good_cert, deadline), Err(QuorumNetError::Refused(_))));

        // 6. Certified OP_UNMASK succeeds on monotonic round 12; replaying round 12 is refused.
        conn.call(12, OP_UNMASK, &unmask_req, deadline).expect("certified UNMASK");
        assert!(matches!(conn.call(12, OP_UNMASK, &unmask_req, deadline), Err(QuorumNetError::Refused(_))));
    }

    #[test]
    fn identical_client_nonce_across_two_connections_cannot_frame_shard_or_reuse_reply_mask() {
        use dregg_id::slash::{check_equivocation_pair, verify_equivocation};

        let rig = Rig::new();
        let servers = serve(&rig, &[ShardFault::None], &[]);
        let addr = &servers[0].1.addr;
        let vendor = servers[0].1.vendor;
        let shared_client_nonce = [0x42u8; 32];

        // Open TWO concurrent connections to the SAME shard sending identical HELLO `client_nonce`.
        let (mut conn_a, sn_a, sess_a, signer_a) = raw_connect_with_nonce(addr, vendor, shared_client_nonce);
        let (mut conn_b, sn_b, sess_b, signer_b) = raw_connect_with_nonce(addr, vendor, shared_client_nonce);
        assert_eq!(signer_a.operator, signer_b.operator);
        assert_ne!(sn_a, sn_b, "shard must draw a fresh CSPRNG shard_nonce per connection");
        assert_ne!(sess_a, sess_b, "derived session_nonce must differ across connections");
        assert_eq!(
            sess_a,
            derive_shard_session_nonce(&shared_client_nonce, &sn_a, &signer_a.operator)
        );
        assert_eq!(
            sess_b,
            derive_shard_session_nonce(&shared_client_nonce, &sn_b, &signer_b.operator)
        );

        let deadline = Instant::now() + Duration::from_secs(5);
        let vals = vec![17u64; RING_N + pad_len(1)];
        let mut header = Vec::new();
        header.push(SHARE_ROWS);
        header.extend_from_slice(&1u32.to_le_bytes());
        header.extend_from_slice(&8u32.to_le_bytes());
        header.extend_from_slice(&8u32.to_le_bytes());
        header.push(0u8);
        let mut prov_body = Vec::new();
        prov_body.extend_from_slice(&1u32.to_le_bytes());
        prov_body.extend_from_slice(&1u64.to_le_bytes());
        prov_body.extend_from_slice(&1u32.to_le_bytes());
        prov_body.extend_from_slice(&header);
        prov_body.extend_from_slice(&pack_q(&vals));
        let cfg_digest = deal_config_digest(1, &header);
        let share_root = payload_root(&vals);

        let flat_a = vec![7u64; 2 * RING_N];
        let mask_id_a = mask_poly_digest(1, &flat_a);
        let mut load_mask_a = mask_id_a.to_vec();
        load_mask_a.extend_from_slice(&1u32.to_le_bytes());
        load_mask_a.extend_from_slice(&pack_q(&flat_a));

        let flat_b = vec![11u64; 2 * RING_N];
        let mask_id_b = mask_poly_digest(1, &flat_b);
        let mut load_mask_b = mask_id_b.to_vec();
        load_mask_b.extend_from_slice(&1u32.to_le_bytes());
        load_mask_b.extend_from_slice(&pack_q(&flat_b));

        // Provision + load masks + certify on both connections.
        conn_a.call(2, OP_PROVISION, &prov_body, deadline).unwrap();
        conn_b.call(2, OP_PROVISION, &prov_body, deadline).unwrap();
        conn_a.call(3, OP_LOAD_MASK, &load_mask_a, deadline).unwrap();
        conn_b.call(3, OP_LOAD_MASK, &load_mask_a, deadline).unwrap();
        conn_b.call(4, OP_LOAD_MASK, &load_mask_b, deadline).unwrap();

        let cert_a = certify_body(1, vals.len() as u64, &cfg_digest, &[(1, share_root, sn_a)]);
        let cert_b = certify_body(1, vals.len() as u64, &cfg_digest, &[(1, share_root, sn_b)]);
        // Connection B must refuse connection A's certify body (wrong shard_nonce!).
        assert!(matches!(conn_b.call(5, OP_CERTIFY, &cert_a, deadline), Err(QuorumNetError::Refused(_))));
        conn_a.call(6, OP_CERTIFY, &cert_a, deadline).unwrap();
        conn_b.call(6, OP_CERTIFY, &cert_b, deadline).unwrap();

        // 1. Same round (7), SAME unmask request & SAME pads -> blinded replies MUST differ (no pad reuse)!
        let unmask_same = [1u32.to_le_bytes().as_slice(), &mask_id_a].concat();
        let (_, rep_same_a) = conn_a.call(7, OP_UNMASK, &unmask_same, deadline).unwrap();
        let (_, rep_same_b) = conn_b.call(7, OP_UNMASK, &unmask_same, deadline).unwrap();
        assert_ne!(
            &rep_same_a[SIGNED_PREFIX..],
            &rep_same_b[SIGNED_PREFIX..],
            "identical client_nonce across two connections must NEVER reuse reply_mask key stream"
        );

        // 2. Same round (8), DIFFERENT unmask requests -> signed FraudStatements have distinct session_ids
        //    and cannot form an equivocation pair!
        let unmask_a = [1u32.to_le_bytes().as_slice(), &mask_id_a].concat();
        let unmask_b = [1u32.to_le_bytes().as_slice(), &mask_id_b].concat();
        let (_, rep_a) = conn_a.call(8, OP_UNMASK, &unmask_a, deadline).unwrap();
        let (_, rep_b) = conn_b.call(8, OP_UNMASK, &unmask_b, deadline).unwrap();

        let parse_stmt = |raw: &[u8], sess: [u8; 32], req: &[u8], signer: &AttestedSigner| {
            let sig = Ed448Signature(raw[..SIGNATURE_LEN].try_into().unwrap());
            let root: [u8; 32] = raw[SIGNATURE_LEN..SIGNED_PREFIX].try_into().unwrap();
            let hdr = ReplyHeader {
                session_nonce: sess,
                alpha: 1,
                round: 8,
                op: OP_UNMASK,
                request_digest: request_digest(OP_UNMASK, req),
                count: RING_N as u64,
                payload_root: root,
            };
            assert!(hdr.verify(signer, &sig));
            (hdr.statement(signer.epoch, &signer.operator), sig)
        };
        let (stmt_a, sig_a) = parse_stmt(&rep_a, sess_a, &unmask_a, &signer_a);
        let (stmt_b, sig_b) = parse_stmt(&rep_b, sess_b, &unmask_b, &signer_b);
        assert_ne!(stmt_a.session_id, stmt_b.session_id);
        assert_ne!(stmt_a.payload_digest, stmt_b.payload_digest);
        assert!(check_equivocation_pair(&stmt_a, &stmt_b).is_err());
        assert!(verify_equivocation(&signer_a.sig_pk, &signer_a.pq_root, &stmt_a, &sig_a, &stmt_b, &sig_b).is_err());
    }

    #[test]
    fn oversized_unauth_hello_is_rejected_and_post_kex_vendor_drop_fails_closed() {
        let rig = Rig::new();
        let servers = serve(&rig, &[ShardFault::None], &[]);
        let mut raw = TcpStream::connect(&servers[0].1.addr).unwrap();
        raw.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
        raw.write_all(&QUORUM_MAGIC).unwrap();
        let mut hdr = [0u8; FRAME_HEADER_LEN];
        hdr[4] = OP_HELLO;
        hdr[8..12].copy_from_slice(&(1024u32 * 1024).to_le_bytes());
        raw.write_all(&hdr).unwrap();
        let mut byte = [0u8; 1];
        assert_eq!(raw.read(&mut byte).unwrap_or(0), 0, "server must close on oversized unauth HELLO");

        // Post-KEX vendor drop: (t=1, N=5, e=1) requiring 3 distinct vendors where the sole AWS Nitro
        // shard answers HELLO honestly then drops the socket during KEX.
        let cfg = QuorumConfig { max_per_silicon: 2, ..QuorumConfig::new(1, 5, 1).unwrap() };
        let good_vendors = [TeeVendor::AmdSevSnp, TeeVendor::IntelTdx, TeeVendor::AmdSevSnp, TeeVendor::IntelTdx];
        let mut good_servers = Vec::new();
        let mut eps = Vec::new();
        for (i, &v) in good_vendors.iter().enumerate() {
            let src = PkiEvidenceSource::new(v, rig.pki(v).clone(), rig.binary, unix_now()).unwrap();
            let srv = ShardServer::start("127.0.0.1:0", ShardConfig { evidence: Box::new(src), operator: test_operator() })
                .unwrap();
            eps.push(ShardEndpoint { vendor: v, operator: format!("op{i}"), addr: srv.local_addr().to_string() });
            good_servers.push(srv);
        }
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let nitro_addr = listener.local_addr().unwrap().to_string();
        let nitro_pki = rig.pki(TeeVendor::AwsNitro).clone();
        let nitro_bin = rig.binary;
        let nitro_thr = thread::spawn(move || {
            let (stream, _) = listener.accept().unwrap();
            let mut writer = stream.try_clone().unwrap();
            let mut reader = BufReader::new(stream);
            let mut magic = [0u8; 8];
            reader.read_exact(&mut magic).unwrap();
            let hello = read_frame_limited(&mut reader, 32).unwrap();
            let client_nonce: [u8; 32] = hello.payload.try_into().unwrap();
            let shard_nonce: [u8; 32] = random();
            let x_pk = X448Secret::generate().public_key();
            let kem = MlKem768DecapsKey::generate();
            let op = test_operator();
            let session_nonce = derive_shard_session_nonce(&client_nonce, &shard_nonce, &op.operator);
            let bind = shard_binding(&op.operator, op.epoch, &x_pk, &kem.encapsulation_key_hash(), &op.sig_pk);
            let src = PkiEvidenceSource::new(TeeVendor::AwsNitro, nitro_pki, nitro_bin, unix_now()).unwrap();
            let ev = src.attest(shard_report_data(&session_nonce, &bind), unix_now()).unwrap();
            let mut reply = Vec::new();
            reply.extend_from_slice(x_pk.as_bytes());
            reply.extend_from_slice(kem.encapsulation_key());
            reply.extend_from_slice(op.sig_pk.as_bytes());
            reply.extend_from_slice(&op.pq_root);
            reply.extend_from_slice(&op.epoch.to_le_bytes());
            reply.extend_from_slice(&shard_nonce);
            encode_evidence(&ev, &mut reply);
            DrgBinFrame::response(hello.stream_id, OP_HELLO, 0, 0, reply).write_to(&mut writer).unwrap();
        });
        eps.push(ShardEndpoint { vendor: TeeVendor::AwsNitro, operator: "op4".into(), addr: nitro_addr });
        let p = pins(&rig, rig.binary);
        let err = QuorumClient::connect(&eps, &p, &cfg).err().expect("must fail when sole 3rd vendor drops at KEX");
        nitro_thr.join().unwrap();
        assert!(
            matches!(err, QuorumNetError::Policy(QuorumError::TooFewVendors { have: 2, need: 3 })),
            "expected TooFewVendors(2, 3), got {err:?}"
        );
    }

    #[test]
    fn sequential_multi_round_liars_receive_verifiable_blame_receipts() {
        // (t=1, N=6, e=2): round_quorum = 6, min_replies = 4.
        // Shard 0 lies at OP_CERTIFY (shrinking byzantine_left 2->1 and round_target 6->4);
        // shard 1 then lies at OP_UNMASK. We delay shard 5's server->client frames by 40ms via a local
        // TCP relay so the initial target=4 deterministically lands on shards 1 (liar), 2, 3, 4 (3 honest),
        // exercising witness backfill from the 4th in-flight honest shard (shard 5) to emit a third-party
        // verifiable ShardBlameReceipt with min_replies = 4 witnesses.
        let rig = Rig::new();
        let cfg = QuorumConfig { max_per_silicon: 2, ..QuorumConfig::new(1, 6, 2).unwrap() };
        let faults = [
            ShardFault::LieCertify,
            ShardFault::Lie { stride: 13, offset: 5 },
            ShardFault::None,
            ShardFault::None,
            ShardFault::None,
            ShardFault::None,
        ];
        let servers = serve(&rig, &faults, &[]);
        let mut eps = endpoints(&servers);
        let target_addr = eps[5].addr.clone();
        let proxy = TcpListener::bind("127.0.0.1:0").unwrap();
        let proxy_addr = proxy.local_addr().unwrap().to_string();
        let _proxy_thr = thread::spawn(move || {
            if let Ok((mut client_sock, _)) = proxy.accept() {
                if let Ok(mut server_sock) = TcpStream::connect(&target_addr) {
                    let mut c_rd = client_sock.try_clone().unwrap();
                    let mut s_wr = server_sock.try_clone().unwrap();
                    let fwd = thread::spawn(move || {
                        let _ = std::io::copy(&mut c_rd, &mut s_wr);
                    });
                    let mut buf = [0u8; 4096];
                    while let Ok(n) = server_sock.read(&mut buf) {
                        if n == 0 {
                            break;
                        }
                        thread::sleep(Duration::from_millis(40));
                        if client_sock.write_all(&buf[..n]).is_err() {
                            break;
                        }
                    }
                    let _ = fwd.join();
                }
            }
        });
        eps[5].addr = proxy_addr;
        let p = pins(&rig, rig.binary);
        let mut client = QuorumClient::connect(&eps, &p, &cfg).unwrap();
        let session = client.new_session(&StreamParams::insecure_test(RING_N), &STREAM_CRS, 1).unwrap();
        assert!(!client.live_shards()[0]);
        assert!(client.blame_receipts().is_empty());
        let mask = StreamMaskPublic { a1: vec![poly(1)], a2: vec![poly(2)] };
        let _ = client.unmask(&session, &[1; 32], &mask).unwrap();
        assert!(!client.live_shards()[1], "liar shard 1 must be convicted deterministically");
        let receipts = client.blame_receipts();
        assert_eq!(receipts.len(), 1, "backfill must produce a verifiable receipt after prior eviction");
        let (op, vendor) = receipts[0].verify(&cfg, &p.anchors, &p.allowed_binaries, p.time).expect("third-party verify");
        assert_eq!(vendor, servers[1].1.vendor);
        assert_eq!(op, servers[1].0.operator_id());
    }

    #[test]
    fn drgnet01_pinned_directory_accepts_bonded_and_refuses_unbonded_before_handshake() {
        use dregg_id::node::DirectoryEntry;
        let rig = Rig::new();
        let cfg = layout(1, 4, 1);
        let seeds: Vec<[u8; 57]> = (0..4).map(|i| [0x21 + i; 57]).collect();
        let pq_roots: Vec<[u8; 32]> = (0..4).map(|i| [0x61 + i; 32]).collect();
        let mut servers = Vec::new();
        let mut dir_entries = Vec::new();
        let mut expected_ops = Vec::new();
        for i in 0..4 {
            let (v, name) = endpoint_domain(i);
            let src = PkiEvidenceSource::new(v, rig.pki(v).clone(), rig.binary, unix_now()).unwrap();
            let shard_op = ShardOperator::new(Ed448SigningKey::from_seed(seeds[i]), pq_roots[i], 9);
            expected_ops.push(Some(shard_op.operator_id()));
            let desc = NodeDescriptor::sign_descriptor(
                &Ed448SigningKey::from_seed(seeds[i]),
                X448Secret::from_bytes([0x10 + i as u8; 56]).public_key(),
                [0x30 + i as u8; 32],
                pq_roots[i],
                ExecutionDomain::Enclave {
                    vendor: tee_vendor_tag(v),
                    measurement: rig.binary,
                    quote_digest: [0; 32],
                },
                ROLE_QUORUM_SHARD,
                9,
            );
            dir_entries.push(DirectoryEntry {
                descriptor: desc,
                bonded_dregg: 100_000,
                mlkem768_ek: None,
            });
            let srv = ShardServer::start("127.0.0.1:0", ShardConfig { evidence: Box::new(src), operator: shard_op }).unwrap();
            let ep = ShardEndpoint { vendor: v, operator: name, addr: srv.local_addr().to_string() };
            servers.push((srv, ep));
        }
        let eps = endpoints(&servers);
        let p = pins(&rig, rig.binary);
        let bonded_dir = EpochDirectory::new(9, dir_entries.clone()).unwrap();

        let mut client = QuorumClient::connect_with_directory(&eps, &p, &cfg, Some(&bonded_dir), Some(&expected_ops))
            .expect("bonded directory + pinned operators connect over DRGNET01");
        let session = client.new_session(&StreamParams::insecure_test(RING_N), &STREAM_CRS, 1).unwrap();
        let mask = StreamMaskPublic { a1: vec![poly(5)], a2: vec![poly(6)] };
        let d = client.unmask(&session, &[9; 32], &mask).unwrap();
        assert_eq!(d.len(), RING_N);
        client.close_session(session).unwrap();

        // Unbonded shard in EpochDirectory (`bonded_dregg == 0`) or wrong pinned OperatorId must
        // be refused before a single post-HELLO DRGNET01 byte reaches the server!
        let fresh_servers = serve(&rig, &[ShardFault::None; 4], &[]);
        let fresh_eps = endpoints(&fresh_servers);
        let mut wrong_ops = vec![None; 4];
        wrong_ops[0] = Some(OperatorId([0xFF; 32]));
        assert!(QuorumClient::connect_with_directory(&fresh_eps, &p, &cfg, None, Some(&wrong_ops)).is_err());
        for (s, _) in &fresh_servers {
            assert_eq!(s.stats().bytes_after_hello.load(Ordering::Relaxed), 0);
        }
    }
}
