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
//! 1. `HELLO(nonce)` -> the shard's fresh X25519, ML-KEM-768 and Ed25519 keys followed by its
//!    vendor-native evidence ([`Evidence`]) over `nonce || SHA-256(QUOTE_DOMAIN || binding)`, where
//!    the binding ([`shard_binding`]) hashes all three keys. Every shard is contacted in parallel.
//! 2. The client runs every piece of evidence through [`tee_verify_core`] against its pinned
//!    [`TrustAnchors`], the measurement allowlist and the vendor floor. A shard that is silent or
//!    refused is left out; the client goes on only if at least `t + 1 + 2e` shards attested and
//!    the configured diversity caps hold, and nothing but `HELLO` reaches any shard before that.
//! 3. `KEX(x25519 pk, ML-KEM ciphertext)`. All later frames are ChaCha20-Poly1305 sealed under
//!    keys derived from both shared secrets and the transcript, which covers the evidence.
//! 4. `PROVISION` (a share and its evaluation point), `CERTIFY` (the signed dealing check),
//!    `LOAD_MASK`, `ENCRYPT_MASK`, `UNMASK`, `SKETCH`, `DROP_SESSION`.
//!
//! Each shard has one connection and one worker thread with a FIFO queue, so its requests stay in
//! order however slow it is. A round goes to every live shard and returns at the fastest
//! `t + 1 + 2e` signed replies; a straggler finishes in the background, and a shard that misses its
//! own deadline is dropped by its worker without holding up any round. Computed replies carry an
//! Ed25519 signature over [`ReplyHeader`], so a liar is convicted by a [`ShardBlameReceipt`] any
//! third party can check, not just by this client.
//!
//! A daemon takes its evidence from an [`EvidenceSource`]. In testing/dev builds compiled with
//! `--features insecure-synthetic-pki`, `PkiEvidenceSource` signs synthetic structures with a
//! caller-supplied certificate chain; in production an enclave's hardware attestation call stands
//! there and returns the same structure.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufReader, Read, Write};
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
use ed25519_dalek::{Signer, SigningKey};
use rand_core::{OsRng, RngCore};
use sha2::{Digest as _, Sha256};
use thiserror::Error;
use zeroize::{Zeroize, Zeroizing};

use crate::binwire::{DrgBinFrame, FRAME_HEADER_LEN};
use crate::enclave_quorum::{
    alpha, certify_body, certify_values, check_diversity, decode_robust, lift_ternary, pad_len, parse_certify_body,
    payload_root, reply_mask, request_digest, sha384, shamir_split, shard_binding, shard_report_data, shard_sketch_images,
    sketch_image_len, stream_q_bits, tau_minus_one, uniform_q, AttestedSigner, BlamePoint, QuorumConfig, QuorumError,
    QuorumPolicy, QuorumSketch, ReplyHeader, ShardBlameReceipt, ShardDomain, ShardQuote, CERTIFY_PROBES, MAX_SHARDS,
    MERKLE_LEAF, OP_CERTIFY, RING_N,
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
const TRANSCRIPT_DOMAIN: &[u8] = b"DRGQUORUM/TRANSCRIPT/v1";

const OP_HELLO: u8 = 1;
const OP_KEX: u8 = 2;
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
const MLKEM_EK: usize = 1184;
const MLKEM_CT: usize = 1088;
/// The largest evidence part accepted on the wire. Real documents and quotes are a few KiB.
const MAX_EVIDENCE_PART: usize = 64 * 1024;
/// `signature || payload root` in front of every computed reply.
const SIGNED_PREFIX: usize = 64 + 32;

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

/// The vendor tag, then each part with a little-endian `u32` length.
fn encode_evidence(e: &Evidence, out: &mut Vec<u8>) {
    let part = |out: &mut Vec<u8>, b: &[u8]| {
        out.extend_from_slice(&(b.len() as u32).to_le_bytes());
        out.extend_from_slice(b);
    };
    match e {
        Evidence::Nitro(doc) => {
            out.push(TeeVendor::AwsNitro as u8);
            part(out, doc);
        }
        Evidence::SevSnp { report, vcek, ask, ark } => {
            out.push(TeeVendor::AmdSevSnp as u8);
            for p in [report, vcek, ask, ark] {
                part(out, p);
            }
        }
        Evidence::Tdx(q) => {
            out.push(TeeVendor::IntelTdx as u8);
            part(out, q);
        }
    }
}

fn take_part(src: &mut &[u8]) -> Result<Vec<u8>, QuorumNetError> {
    let n = take_u32(src)? as usize;
    if n > MAX_EVIDENCE_PART {
        return Err(protocol("evidence part too large"));
    }
    Ok(take(src, n)?.to_vec())
}

fn decode_evidence(src: &mut &[u8]) -> Result<Evidence, QuorumNetError> {
    Ok(match take(src, 1)?[0] {
        1 => Evidence::SevSnp { report: take_part(src)?, vcek: take_part(src)?, ask: take_part(src)?, ark: take_part(src)? },
        2 => Evidence::Tdx(take_part(src)?),
        3 => Evidence::Nitro(take_part(src)?),
        _ => return Err(protocol("unknown vendor tag")),
    })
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
// Sealed channel
// ---------------------------------------------------------------------------------------------

fn hmac(key: &[u8; 32], parts: &[&[u8]]) -> [u8; 32] {
    let pad = |b: u8| {
        let mut p = Zeroizing::new([b; 64]);
        for (x, k) in p.iter_mut().zip(key) {
            *x ^= k;
        }
        p
    };
    let mut inner = Sha256::new();
    inner.update(*pad(0x36));
    for p in parts {
        inner.update(p);
    }
    let mut outer = Sha256::new();
    outer.update(*pad(0x5c));
    outer.update(inner.finalize());
    outer.finalize().into()
}

struct Sealer {
    key: Zeroizing<[u8; 32]>,
    counter: u64,
}

impl Sealer {
    fn next_nonce(&mut self) -> [u8; 12] {
        let mut n = [0u8; 12];
        n[..8].copy_from_slice(&self.counter.to_le_bytes());
        self.counter += 1;
        n
    }

    fn aad(stream_id: u32, op: u8) -> [u8; 5] {
        let mut a = [0u8; 5];
        a[..4].copy_from_slice(&stream_id.to_le_bytes());
        a[4] = op;
        a
    }

    fn seal(&mut self, stream_id: u32, op: u8, plain: &[u8]) -> Result<DrgBinFrame, QuorumNetError> {
        let nonce = self.next_nonce();
        let mut out = vec![0u8; plain.len() + libcrux_chacha20poly1305::TAG_LEN];
        libcrux_chacha20poly1305::encrypt(&self.key, plain, &mut out, &Self::aad(stream_id, op), &nonce)
            .map_err(|e| protocol(format!("seal: {e}")))?;
        Ok(DrgBinFrame { stream_id, op, flags: 0, matrix_idx: 0, payload: out })
    }

    fn open(&mut self, f: &DrgBinFrame) -> Result<Zeroizing<Vec<u8>>, QuorumNetError> {
        let nonce = self.next_nonce();
        let len = f
            .payload
            .len()
            .checked_sub(libcrux_chacha20poly1305::TAG_LEN)
            .ok_or_else(|| protocol("sealed frame too short"))?;
        let mut out = Zeroizing::new(vec![0u8; len]);
        libcrux_chacha20poly1305::decrypt(&self.key, &mut out, &f.payload, &Self::aad(f.stream_id, f.op), &nonce)
            .map_err(|_| protocol("frame failed authentication"))?;
        Ok(out)
    }
}

/// `(client-to-shard, shard-to-client)` keys.
fn session_keys(x_ss: &[u8; 32], kem_ss: &[u8], transcript: &[u8; 32]) -> (Sealer, Sealer) {
    let mut ikm = Zeroizing::new(x_ss.to_vec());
    ikm.extend_from_slice(kem_ss);
    let prk = Zeroizing::new(hmac(transcript, &[&ikm]));
    let side = |label: &[u8]| Sealer { key: Zeroizing::new(hmac(&prk, &[label, &[1]])), counter: 0 };
    (side(b"c2s"), side(b"s2c"))
}

fn transcript(quote_reply: &[u8], kex: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(TRANSCRIPT_DOMAIN);
    h.update(quote_reply);
    h.update(kex);
    h.finalize().into()
}

fn random<const N: usize>() -> [u8; N] {
    let mut b = [0u8; N];
    OsRng.fill_bytes(&mut b);
    b
}

fn x25519_keypair() -> (Zeroizing<[u8; 32]>, [u8; 32]) {
    let mut sk = Zeroizing::new(random::<32>());
    libcrux_curve25519::clamp(&mut sk);
    let mut pk = [0u8; 32];
    libcrux_curve25519::secret_to_public(&mut pk, &sk);
    (sk, pk)
}

fn x25519(pk: &[u8; 32], sk: &[u8; 32]) -> Result<Zeroizing<[u8; 32]>, QuorumNetError> {
    let mut out = Zeroizing::new([0u8; 32]);
    libcrux_curve25519::ecdh(&mut out, pk, sk).map_err(|_| protocol("low-order X25519 point"))?;
    Ok(out)
}

fn read_frame(r: &mut impl Read) -> Result<DrgBinFrame, QuorumNetError> {
    DrgBinFrame::read_from(r)?.ok_or_else(|| protocol("peer closed the connection"))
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

/// What one shard daemon needs: its evidence. It takes no weights.
pub struct ShardConfig {
    pub evidence: Box<dyn EvidenceSource>,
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
    /// A share of the `tau x n_cols` Freivalds probes of one sketch layer.
    Probes { layer: u64 },
}

/// One provisioned share: the shard's evaluation point, the dealt vector (payload, then the
/// reply and dealing-check pads) and its Merkle root, which the dealing check must list.
struct HeldShare {
    alpha: u64,
    raw: Zeroizing<Vec<u64>>,
    payload: usize,
    pad_e: usize,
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

struct ShardConnState {
    nonce: [u8; 32],
    key: SigningKey,
    masks: BTreeMap<[u8; 32], MaskNtt>,
    sessions: BTreeMap<u32, HeldShare>,
}

impl ShardConnState {
    fn new(nonce: [u8; 32], key: SigningKey) -> Self {
        Self { nonce, key, masks: BTreeMap::new(), sessions: BTreeMap::new() }
    }

    fn session(&self, id: u32) -> Result<&HeldShare, QuorumNetError> {
        self.sessions.get(&id).ok_or_else(|| protocol("unknown session"))
    }

    /// `signature || root || packed values`, the signature over [`ReplyHeader`]. A computed reply
    /// is first blinded by this shard's share of the request's [`reply_mask`].
    fn signed(&self, round: u32, op: u8, body: &[u8], sh: &HeldShare, mut values: Vec<u64>, fault: ShardFault) -> Vec<u8> {
        let digest = request_digest(op, body);
        if op != OP_CERTIFY {
            let mask = reply_mask(&self.nonce, round, &digest, sh.reply_pads(), values.len());
            for (v, m) in values.iter_mut().zip(mask) {
                *v = (*v + m) % Q_STREAM;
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
            session_nonce: self.nonce,
            alpha: sh.alpha,
            round,
            op,
            request_digest: digest,
            count: values.len() as u64,
            payload_root: root,
        };
        let mut sig = self.key.sign(&header.message()).to_bytes();
        if fault == ShardFault::BadSignature {
            sig[0] ^= 1;
        }
        let mut out = Vec::with_capacity(SIGNED_PREFIX + values.len() * 8);
        out.extend_from_slice(&sig);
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
        let mut src = body;
        match op {
            OP_PROVISION => {
                let id = take_u32(&mut src)?;
                let alpha = u64::from_le_bytes(take(&mut src, 8)?.try_into().expect("8"));
                let pad_e = take_u32(&mut src)? as usize;
                let kind = take(&mut src, 1)?[0];
                if alpha == 0 || pad_e > MAX_SHARDS || self.sessions.len() >= MAX_SESSIONS || self.sessions.contains_key(&id) {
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
                        let (lp, _) = sketch_layers
                            .iter()
                            .find(|(lp, _)| lp.layer == layer)
                            .ok_or_else(|| protocol(format!("unknown sketch layer {layer}")))?;
                        (Held::Probes { layer }, STREAM_SKETCH_TAU * lp.n_cols)
                    }
                    _ => return Err(protocol("bad PROVISION kind")),
                };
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
                self.sessions.insert(id, HeldShare { alpha, raw, payload: count, pad_e, root, held });
                stats.sessions_provisioned.fetch_add(1, Ordering::Relaxed);
                Ok(Vec::new())
            }
            OP_CERTIFY => {
                let (id, count, roots) = parse_certify_body(body).ok_or_else(|| protocol("bad CERTIFY"))?;
                let sh = self.session(id)?;
                if count != sh.raw.len() as u64 || !roots.contains(&(sh.alpha, sh.root)) {
                    return Err(protocol("CERTIFY does not list this shard's share"));
                }
                let v = certify_values(&self.nonce, body, &sh.raw).to_vec();
                Ok(self.signed(round, op, body, sh, v, fault))
            }
            OP_LOAD_MASK => {
                let mask_id: [u8; 32] = take(&mut src, 32)?.try_into().expect("32");
                let blocks = take_u32(&mut src)? as usize;
                if blocks == 0 || blocks > MAX_BLOCKS || self.masks.len() >= MAX_MASKS {
                    return Err(protocol("bad LOAD_MASK"));
                }
                let flat = unpack_q(src, 2 * blocks * RING_N)?;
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
                let Held::Probes { layer } = sh.held else { return Err(protocol("not a probe session")) };
                let (lp, w) = sketch_layers.iter().find(|(lp, _)| lp.layer == layer).expect("checked at PROVISION");
                let images = shard_sketch_images(lp, w, &sh.raw[..sh.payload])?;
                Ok(self.signed(round, op, body, sh, images, fault))
            }
            OP_DROP_SESSION => {
                let id = take_u32(&mut src)?;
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

fn serve_shard_connection(rt: &ShardRuntime, mut stream: TcpStream, stats: &ShardStats) -> Result<(), QuorumNetError> {
    let cfg = &rt.cfg;
    stream.set_nonblocking(false)?;
    stream.set_nodelay(true)?;
    stream.set_read_timeout(Some(Duration::from_secs(900)))?;
    stream.set_write_timeout(Some(Duration::from_secs(60)))?;
    let mut magic = [0u8; 8];
    stream.read_exact(&mut magic)?;
    if magic != QUORUM_MAGIC {
        return Err(protocol("bad magic"));
    }
    let mut writer = stream.try_clone()?;
    let mut reader = BufReader::new(stream);

    let hello = read_frame(&mut reader)?;
    if hello.op != OP_HELLO || hello.payload.len() != 32 {
        return Err(protocol("expected HELLO"));
    }
    let nonce: [u8; 32] = hello.payload[..].try_into().expect("32");
    let (x_sk, x_pk) = x25519_keypair();
    let kem = libcrux_ml_kem::mlkem768::generate_key_pair(random::<64>());
    let key = SigningKey::from_bytes(&Zeroizing::new(random::<32>()));
    let sig_pk = key.verifying_key().to_bytes();
    let ek_digest: [u8; 32] = Sha256::digest(kem.pk()).into();
    let evidence = cfg
        .evidence
        .attest(shard_report_data(&nonce, &shard_binding(&x_pk, &ek_digest, &sig_pk)), unix_now())
        .map_err(QuorumNetError::Evidence)?;
    let mut reply = Vec::with_capacity(32 + MLKEM_EK + 32 + 1 + 8 + 1184);
    reply.extend_from_slice(&x_pk);
    reply.extend_from_slice(kem.pk());
    reply.extend_from_slice(&sig_pk);
    encode_evidence(&evidence, &mut reply);
    DrgBinFrame::response(hello.stream_id, OP_HELLO, 0, 0, reply.clone()).write_to(&mut writer)?;

    let read_after_hello = |reader: &mut BufReader<TcpStream>| -> Result<Option<DrgBinFrame>, QuorumNetError> {
        let f = DrgBinFrame::read_from(reader)?;
        if let Some(f) = &f {
            stats.bytes_after_hello.fetch_add((FRAME_HEADER_LEN + f.payload.len()) as u64, Ordering::Relaxed);
        }
        Ok(f)
    };

    let Some(kex) = read_after_hello(&mut reader)? else {
        return Ok(()); // the client refused the evidence
    };
    if kex.op != OP_KEX || kex.payload.len() != 32 + MLKEM_CT {
        return Err(protocol("expected KEX"));
    }
    let client_pk: [u8; 32] = kex.payload[..32].try_into().expect("32");
    let ct = libcrux_ml_kem::mlkem768::MlKem768Ciphertext::from(
        <[u8; MLKEM_CT]>::try_from(&kex.payload[32..]).expect("ct"),
    );
    let x_ss = x25519(&client_pk, &x_sk)?;
    let kem_ss = Zeroizing::new(libcrux_ml_kem::mlkem768::decapsulate(kem.private_key(), &ct));
    let (mut rx, mut tx) = session_keys(&x_ss, &*kem_ss, &transcript(&reply, &kex.payload));
    tx.seal(kex.stream_id, OP_KEX | OP_REPLY, b"ok")?.write_to(&mut writer)?;

    let mut state = ShardConnState::new(nonce, key);
    while let Some(frame) = read_after_hello(&mut reader)? {
        let body = rx.open(&frame)?;
        if frame.op != OP_PROVISION {
            match rt.fault {
                ShardFault::Mute => continue,
                ShardFault::Crash => return Ok(()),
                _ => {}
            }
        }
        let out = match state.handle(frame.stream_id, frame.op, &body, stats, &rt.sketch_layers, rt.fault) {
            Ok(payload) => tx.seal(frame.stream_id, frame.op | OP_REPLY, &payload)?,
            Err(e) => tx.seal(frame.stream_id, OP_FAIL, e.to_string().as_bytes())?,
        };
        out.write_to(&mut writer)?;
    }
    Ok(())
}

pub struct ShardServer {
    addr: SocketAddr,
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
                        let (rt, active, stats) = (rt.clone(), active.clone(), stats2.clone());
                        thread::spawn(move || {
                            if let Err(e) = serve_shard_connection(&rt, stream, &stats) {
                                eprintln!("shard: connection {peer}: {e}");
                            }
                            active.fetch_sub(1, Ordering::SeqCst);
                        });
                    }
                    Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(2));
                    }
                    Err(_) => break,
                }
            }
        });
        Ok(Self { addr, stop, stats, handle: Some(handle) })
    }

    pub fn local_addr(&self) -> SocketAddr {
        self.addr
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

/// Reads that fail once `deadline` passes, however the peer paces its bytes.
struct DeadlineRead<'a> {
    inner: &'a mut BufReader<TcpStream>,
    deadline: Instant,
}

impl Read for DeadlineRead<'_> {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        let left = self.deadline.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Err(std::io::Error::new(std::io::ErrorKind::TimedOut, "shard deadline passed"));
        }
        self.inner.get_ref().set_read_timeout(Some(left))?;
        self.inner.read(buf)
    }
}

struct ShardConn {
    vendor: TeeVendor,
    reader: BufReader<TcpStream>,
    writer: TcpStream,
    tx: Sealer,
    rx: Sealer,
}

impl ShardConn {
    fn send(&mut self, id: u32, op: u8, body: &[u8]) -> Result<usize, QuorumNetError> {
        let f = self.tx.seal(id, op, body)?;
        Ok(f.write_to(&mut self.writer)?)
    }

    fn receive(&mut self, id: u32, op: u8, deadline: Instant) -> Result<Zeroizing<Vec<u8>>, QuorumNetError> {
        let f = read_frame(&mut DeadlineRead { inner: &mut self.reader, deadline })?;
        let body = self.rx.open(&f)?;
        if f.op == OP_FAIL {
            return Err(QuorumNetError::Refused(format!("{:?}: {}", self.vendor, String::from_utf8_lossy(&body))));
        }
        if f.op != (op | OP_REPLY) || f.stream_id != id {
            return Err(protocol("reply does not match request"));
        }
        Ok(body)
    }

    /// One request and its reply, both before `deadline`.
    fn call(&mut self, id: u32, op: u8, body: &[u8], deadline: Instant) -> Result<(usize, Zeroizing<Vec<u8>>), QuorumNetError> {
        let left = deadline.saturating_duration_since(Instant::now()).max(Duration::from_millis(1));
        self.writer.set_write_timeout(Some(left))?;
        let up = self.send(id, op, body)?;
        Ok((up, self.receive(id, op, deadline)?))
    }
}

/// A shard's `HELLO` reply, before the client has decided to trust it.
struct Hello {
    reader: BufReader<TcpStream>,
    writer: TcpStream,
    x_pk: [u8; 32],
    ek: [u8; MLKEM_EK],
    sig_pk: [u8; 32],
    evidence: Evidence,
    reply: Vec<u8>,
}

impl Hello {
    fn fetch(addr: &str, nonce: &[u8; 32], deadline: Instant) -> Result<Self, QuorumNetError> {
        let left = || deadline.saturating_duration_since(Instant::now()).max(Duration::from_millis(1));
        let sa = addr.to_socket_addrs()?.next().ok_or_else(|| protocol(format!("{addr}: no address")))?;
        let mut stream = TcpStream::connect_timeout(&sa, left())?;
        stream.set_nodelay(true)?;
        stream.set_write_timeout(Some(left()))?;
        stream.write_all(&QUORUM_MAGIC)?;
        let mut writer = stream.try_clone()?;
        let mut reader = BufReader::new(stream);
        DrgBinFrame { stream_id: 0, op: OP_HELLO, flags: 0, matrix_idx: 0, payload: nonce.to_vec() }.write_to(&mut writer)?;
        let reply = read_frame(&mut DeadlineRead { inner: &mut reader, deadline })?;
        if reply.op != (OP_HELLO | OP_REPLY) || reply.payload.len() < 32 + MLKEM_EK + 32 + 1 {
            return Err(protocol(format!("{addr}: malformed quote reply")));
        }
        let mut b = &reply.payload[..];
        let x_pk: [u8; 32] = take(&mut b, 32)?.try_into().expect("32");
        let ek: [u8; MLKEM_EK] = take(&mut b, MLKEM_EK)?.try_into().expect("ek");
        let sig_pk: [u8; 32] = take(&mut b, 32)?.try_into().expect("32");
        let evidence = decode_evidence(&mut b)?;
        if !b.is_empty() {
            return Err(protocol(format!("{addr}: trailing bytes after the evidence")));
        }
        Ok(Self { reader, writer, x_pk, ek, sig_pk, evidence, reply: reply.payload })
    }

    fn signer(&self) -> AttestedSigner {
        let mlkem_ek_digest: [u8; 32] = Sha256::digest(self.ek).into();
        AttestedSigner {
            quote: ShardQuote {
                ephemeral_shard_pubkey: shard_binding(&self.x_pk, &mlkem_ek_digest, &self.sig_pk),
                evidence: self.evidence.clone(),
            },
            x25519_pk: self.x_pk,
            mlkem_ek_digest,
            sig_pk: self.sig_pk,
        }
    }

    /// `KEX` and key confirmation: the sealed channel to an attested shard.
    fn establish(self, vendor: TeeVendor, deadline: Instant) -> Result<ShardConn, QuorumNetError> {
        let Self { reader, mut writer, x_pk, ek, reply, .. } = self;
        let (sk, pk) = x25519_keypair();
        let ek = libcrux_ml_kem::mlkem768::MlKem768PublicKey::from(ek);
        if !libcrux_ml_kem::mlkem768::validate_public_key(&ek) {
            return Err(protocol("invalid ML-KEM key"));
        }
        let (ct, kem_ss) = libcrux_ml_kem::mlkem768::encapsulate(&ek, random::<32>());
        let kem_ss = Zeroizing::new(kem_ss);
        let mut kex = pk.to_vec();
        kex.extend_from_slice(ct.as_slice());
        let x_ss = x25519(&x_pk, &sk)?;
        let (tx, rx) = session_keys(&x_ss, &*kem_ss, &transcript(&reply, &kex));
        writer.set_write_timeout(Some(deadline.saturating_duration_since(Instant::now()).max(Duration::from_millis(1))))?;
        DrgBinFrame { stream_id: 1, op: OP_KEX, flags: 0, matrix_idx: 0, payload: kex }.write_to(&mut writer)?;
        let mut conn = ShardConn { vendor, reader, writer, tx, rx };
        if *conn.receive(1, OP_KEX, deadline)? != b"ok" {
            return Err(protocol("key confirmation failed"));
        }
        Ok(conn)
    }
}

type Outcome = (usize, Result<Zeroizing<Vec<u8>>, QuorumNetError>);

/// One request queued for one shard's worker.
struct Job {
    id: u32,
    op: u8,
    body: Zeroizing<Vec<u8>>,
    budget: Duration,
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
fn spawn_worker(i: usize, mut conn: ShardConn, alive: Arc<AtomicBool>, shared: Arc<Shared>) -> mpsc::Sender<Job> {
    let (tx, rx) = mpsc::channel::<Job>();
    thread::spawn(move || {
        for job in rx {
            if !alive.load(Ordering::SeqCst) {
                break;
            }
            let r = conn.call(job.id, job.op, &job.body, Instant::now() + job.budget);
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
    values: Vec<u64>,
    root: [u8; 32],
    sig: [u8; 64],
}

/// The signed dealing check of one session: the shards' answers, kept for blame receipts. The
/// round stays open so answers that came after the round returned can still be used.
struct Dealing {
    round: u32,
    body: Vec<u8>,
    points: BTreeMap<usize, ([u64; CERTIFY_PROBES], [u8; 64])>,
    late: Option<Flight>,
    /// The reply pads at `X = 0`: what the client subtracts from every decoded reply.
    pads: Zeroizing<Vec<u64>>,
}

struct ShardLink {
    alpha: u64,
    domain: ShardDomain,
    signer: Option<AttestedSigner>,
    queue: Option<mpsc::Sender<Job>>,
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

    fn dispatch(&mut self, op: u8, bodies: Vec<(usize, Zeroizing<Vec<u8>>)>) -> Flight {
        let id = self.next_id;
        self.next_id = self.next_id.wrapping_add(1).max(2);
        let digest = bodies.first().map_or([0; 32], |(_, b)| request_digest(op, b));
        let budget = self.budget(op);
        let (tx, rx) = mpsc::channel();
        let mut outstanding = 0;
        for (i, body) in bodies {
            let Some(q) = &self.links[i].queue else { continue };
            if q.send(Job { id, op, body, budget, reply: tx.clone() }).is_ok() {
                outstanding += 1;
            }
        }
        Flight { round: id, op, digest, rx, outstanding, deadline: Instant::now() + budget }
    }

    fn dispatch_live(&mut self, op: u8, body: &[u8]) -> Flight {
        let bodies = self.live_indices().into_iter().map(|i| (i, Zeroizing::new(body.to_vec()))).collect();
        self.dispatch(op, bodies)
    }

    fn open_signed(&self, i: usize, flight: &Flight, count: usize, raw: &[u8]) -> Result<Signed, String> {
        if raw.len() < SIGNED_PREFIX {
            return Err("short signed reply".into());
        }
        let sig: [u8; 64] = raw[..64].try_into().expect("64");
        let root: [u8; 32] = raw[64..SIGNED_PREFIX].try_into().expect("32");
        let values = unpack_q(&raw[SIGNED_PREFIX..], count).map_err(|e| e.to_string())?;
        if payload_root(&values) != root {
            return Err("payload does not match its signed root".into());
        }
        let header = ReplyHeader {
            session_nonce: self.nonce,
            alpha: self.links[i].alpha,
            round: flight.round,
            op: flight.op,
            request_digest: flight.digest,
            count: count as u64,
            payload_root: root,
        };
        let pk = self.links[i].signer.as_ref().map(|s| s.sig_pk).ok_or("no attested signing key")?;
        if !header.verify(&pk, &sig) {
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
        let pad_shares = shamir_split(&pads0, &self.cfg, &mut word)?;
        let count = shares[0].len() + pads0.len();
        let mut roots = Vec::new();
        let mut bodies = Vec::new();
        for i in self.live_indices() {
            let a = self.links[i].alpha;
            let dealt = Zeroizing::new([shares[i].as_slice(), &pad_shares[i]].concat());
            roots.push((a, payload_root(&dealt)));
            let mut b = Zeroizing::new(Vec::with_capacity(17 + header.len() + count * 8));
            b.extend_from_slice(&id.to_le_bytes());
            b.extend_from_slice(&a.to_le_bytes());
            b.extend_from_slice(&(e as u32).to_le_bytes());
            b.extend_from_slice(header);
            b.extend_from_slice(&pack_q(&dealt));
            bodies.push((i, b));
        }
        let pads = Zeroizing::new(pads0[..MERKLE_LEAF * e].to_vec());
        drop(self.dispatch(OP_PROVISION, bodies));
        let body = certify_body(id, count as u64, &roots);
        let mut flight = self.dispatch_live(OP_CERTIFY, &body);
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
        Ok(Dealing { round: flight.round, body, points, late: Some(flight), pads })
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
        let mut flight = self.dispatch_live(op, body);
        let target = self.round_target();
        let replies = self.collect(&mut flight, count, target);
        let mut decoded = self.decode(&replies)?;
        for (v, m) in decoded.value.iter_mut().zip(reply_mask(&self.nonce, flight.round, &flight.digest, &dealing.pads, count)) {
            *v = (*v + Q_STREAM - m) % Q_STREAM;
        }
        if !decoded.convictions.is_empty() {
            self.drain_late(dealing);
            let convicted: BTreeSet<usize> = decoded.convictions.iter().map(|c| c.responder).collect();
            for c in &decoded.convictions {
                let detail = match self.blame(&flight, body, dealing, &replies, &convicted, c.responder, c.coordinate) {
                    Ok(r) => {
                        self.receipts.push(r);
                        format!("coefficient {} off the other shards' polynomial; receipt #{}", c.coordinate, self.receipts.len() - 1)
                    }
                    Err(why) => format!("coefficient {} off the other shards' polynomial; no receipt: {why}", c.coordinate),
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
            Some(BlamePoint::new(signer, self.links[*i].alpha, *cert, *csig, &s.values, s.root, s.sig, coordinate))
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
    fn broadcast(&mut self, op: u8, body: &[u8]) {
        drop(self.dispatch_live(op, body));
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
        let mask_flat = {
            let mut pool = self.pool.lock().unwrap();
            pool.robust(OP_ENCRYPT_MASK, &req, count, &mut self.dealing.lock().unwrap())?
        };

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
    /// open sealed channels to the shards that pass. Shards that are silent, refused, or past the
    /// grace window once `t + 1 + 2e` have attested are left out and recorded. Fails, with every
    /// reason, if fewer than `t + 1 + 2e` attest or the vendor floor is missed; nothing but
    /// `HELLO` is sent to any shard before that is settled.
    pub fn connect(endpoints: &[ShardEndpoint], pins: &QuorumPins, cfg: &QuorumConfig) -> Result<Self, QuorumNetError> {
        cfg.validate()?;
        if endpoints.len() != cfg.total_n {
            return Err(QuorumError::BadConfig(format!("{} endpoints for N = {}", endpoints.len(), cfg.total_n)).into());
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
        let mut reasons: BTreeMap<usize, String> = BTreeMap::new();
        let mut keys = BTreeSet::new();
        let mut stop_at = deadline;
        for _ in 0..endpoints.len() {
            let Some(left) = stop_at.checked_duration_since(Instant::now()) else { break };
            let Ok((i, r)) = rx.recv_timeout(left) else { break };
            let ep = &endpoints[i];
            let verdict = r.and_then(|h| {
                if h.evidence.vendor() != ep.vendor {
                    return Err(protocol(format!("quoted {:?}, expected {:?}", h.evidence.vendor(), ep.vendor)));
                }
                let quote = h.signer().quote;
                policy.verify_quote(&quote)?;
                if !keys.insert(quote.ephemeral_shard_pubkey) {
                    return Err(QuorumError::DuplicateShardKey.into());
                }
                Ok(h)
            });
            match verdict {
                Ok(h) => {
                    accepted.insert(i, h);
                }
                Err(e) => {
                    reasons.insert(i, e.to_string());
                }
            }
            if stop_at == deadline && accepted.len() >= need {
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
        let vendors: BTreeSet<TeeVendor> = accepted.keys().map(|&i| endpoints[i].vendor).collect();
        if vendors.len() < pins.min_distinct_vendors {
            return Err(QuorumError::TooFewVendors { have: vendors.len(), need: pins.min_distinct_vendors }.into());
        }

        let kex_deadline = Instant::now() + DEFAULT_HELLO_DEADLINE;
        let (tx, rx) = mpsc::channel();
        let mut signers: BTreeMap<usize, AttestedSigner> = BTreeMap::new();
        for (i, h) in accepted {
            signers.insert(i, h.signer());
            let (tx, vendor) = (tx.clone(), endpoints[i].vendor);
            thread::spawn(move || {
                let _ = tx.send((i, h.establish(vendor, kex_deadline)));
            });
        }
        drop(tx);
        let mut conns: BTreeMap<usize, ShardConn> = BTreeMap::new();
        for _ in 0..signers.len() {
            let Some(left) = kex_deadline.checked_duration_since(Instant::now()) else { break };
            let Ok((i, r)) = rx.recv_timeout(left) else { break };
            match r {
                Ok(c) => {
                    conns.insert(i, c);
                }
                Err(e) => {
                    reasons.insert(i, format!("key exchange: {e}"));
                }
            }
        }
        if conns.len() < need {
            return Err(QuorumError::TooFewAttested { have: conns.len(), need, reasons: why(&reasons) }.into());
        }
        let shared = Arc::new(Shared::default());
        let links = (0..endpoints.len())
            .map(|i| {
                let alive = Arc::new(AtomicBool::new(conns.contains_key(&i)));
                let queue = conns.remove(&i).map(|c| spawn_worker(i, c, alive.clone(), shared.clone()));
                if queue.is_none() {
                    let why = reasons.get(&i).cloned().unwrap_or_else(|| "key exchange did not finish".into());
                    shared.record(i, endpoints[i].vendor, OP_HELLO, ShardFaultKind::Silent, why);
                }
                ShardLink { alpha: alpha(i), domain: domains[i].clone(), signer: signers.remove(&i), queue, alive }
            })
            .collect();
        let vendors = (0..endpoints.len()).filter(|i| !reasons.contains_key(i)).map(|i| endpoints[i].vendor).collect();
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
        let secrets: Vec<Vec<i8>> = (0..rows)
            .map(|_| {
                (0..RING_N)
                    .map(|_| loop {
                        let v = OsRng.next_u32() & 3;
                        if v < 3 {
                            break v as i8 - 1;
                        }
                    })
                    .collect()
            })
            .collect();
        let ksks = {
            let tmp_stream = StreamSession::from_secrets(params, crs, random(), secrets.clone())
                .map_err(|e| QuorumNetError::Stream(format!("{e:?}")))?;
            tmp_stream.upload().to_vec()
        };
        let id = self.next_session;
        self.next_session += 1;
        let pool_arc = Arc::clone(&self.pool);
        let mut pool = pool_arc.lock().unwrap();
        let cfg = pool.cfg.clone();
        let mut word = || OsRng.next_u64();
        let mut per_shard: Vec<Zeroizing<Vec<u64>>> =
            (0..cfg.total_n).map(|_| Zeroizing::new(Vec::with_capacity(rows * RING_N))).collect();
        for mut s in secrets {
            let lifted = Zeroizing::new(lift_ternary(&s)?);
            for (f, mut share) in per_shard.iter_mut().zip(shamir_split(&lifted, &cfg, &mut word)?) {
                f.extend_from_slice(&share);
                share.zeroize();
            }
            s.zeroize();
        }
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
        self.pool.lock().unwrap().broadcast(OP_DROP_SESSION, &session.id.to_le_bytes());
        self.sync_counters();
        Ok(())
    }

    /// `d = L(s)` with `L(x) = A1 x + A2 tau_{-1}(x)` for every row and block of one layer
    /// (`rows x blocks x N`), decoded from the fastest `t + 1 + 2e` signed shard replies.
    pub fn unmask(&mut self, session: &QuorumSession, mask_id: &[u8; 32], mask: &StreamMaskPublic) -> Result<Vec<u64>, QuorumNetError> {
        let blocks = mask.a1.len();
        let pool_arc = Arc::clone(&self.pool);
        let mut pool = pool_arc.lock().unwrap();
        if !self.loaded.contains(mask_id) {
            let mut flat = Vec::with_capacity(2 * blocks * RING_N);
            for p in mask.a1.iter().chain(&mask.a2) {
                flat.extend_from_slice(p);
            }
            let mut body = mask_id.to_vec();
            body.extend_from_slice(&(blocks as u32).to_le_bytes());
            body.extend_from_slice(&pack_q(&flat));
            pool.broadcast(OP_LOAD_MASK, &body);
            self.loaded.insert(*mask_id);
        }
        let mut base = session.id.to_le_bytes().to_vec();
        base.extend_from_slice(mask_id);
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
        self.next_session += 1;
        let pool_arc = Arc::clone(&self.pool);
        let mut pool = pool_arc.lock().unwrap();
        let cfg = pool.cfg.clone();
        let flat: Vec<u64> = rho.iter().flatten().copied().collect();
        let shares: Vec<Zeroizing<Vec<u64>>> =
            shamir_split(&flat, &cfg, &mut || OsRng.next_u64())?.into_iter().map(Zeroizing::new).collect();
        let mut header = vec![SHARE_PROBES];
        header.extend_from_slice(&lp.layer.to_le_bytes());
        let images = pool.deal(id, &header, &shares).and_then(|mut dealing| {
            pool.robust(OP_SKETCH, &id.to_le_bytes(), sketch_image_len(lp), &mut dealing)
        });
        pool.broadcast(OP_DROP_SESSION, &id.to_le_bytes());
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
        let d = self.unmask(session, &lp.mask_digest, mask)?;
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
    use crate::enclave_quorum::{exposed_shards, privacy_holds, seeded_words};
    use crate::http_node::STREAM_CRS;
    use crate::inference::{Ptq1MatrixWorker, StreamReinsPireServer};
    use tee_verify_core::verify_evidence;

    const REAL_NITRO: &[u8] = include_bytes!("../tests/data/nitro_attestation_doc.bin");
    const REAL_TDX: &[u8] = include_bytes!("../tests/data/tdx_v4_quote.bin");
    const VENDORS: [TeeVendor; 3] = [TeeVendor::AmdSevSnp, TeeVendor::IntelTdx, TeeVendor::AwsNitro];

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
                let server =
                    ShardServer::start_full("127.0.0.1:0", ShardConfig { evidence: Box::new(src) }, layers.to_vec(), fault)
                        .unwrap();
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
                let faulted = ShardServer::start("127.0.0.1:0", ShardConfig { evidence: Box::new(Faulted { inner, fault }) }).unwrap();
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
            let (pk, _) = r.verify(&cfg, &p.anchors, &p.allowed_binaries, p.time).expect("third-party check");
            let shard = (r.accused.alpha - 1) as usize;
            assert_eq!(pk, r.accused.signer.sig_pk);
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
}
