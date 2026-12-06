// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Networked attested shard quorum: the `shard-serve` TCP daemon and [`QuorumClient`].
//!
//! Each shard is its own OS process holding one additive share `s^(v) mod Q_STREAM` of every row
//! secret of a `StreamReinsPIRe` session, and no model weights. The GPU worker never talks to a
//! shard. The client that draws `s` uses it to encrypt and to build the key-switch upload; the
//! decryption correction `A1 s + A2 tau_{-1}(s)` is computed by the shards, each on its share.
//!
//! # Session
//!
//! 1. `HELLO(nonce)` -> the shard's fresh X25519 and ML-KEM-768 keys followed by its vendor-native
//!    evidence ([`Evidence`]: a Nitro `COSE_Sign1` document, an SEV-SNP report with its
//!    `VCEK`/`ASK`/`ARK` chain, or a TDX v4 quote with its PCK chain) over
//!    `nonce || SHA-256(QUOTE_DOMAIN || hash of both keys)`, so the quoted shard key is the hash of
//!    both keys.
//! 2. The client runs every piece of evidence through [`tee_verify_core`] against its pinned
//!    [`TrustAnchors`], the measurement allowlist and the vendor floor
//!    ([`QuorumPolicy::verify_quorum`]) before it sends anything else to any shard.
//! 3. `KEX(x25519 pk, ML-KEM ciphertext)`. All later frames are ChaCha20-Poly1305 sealed under
//!    keys derived from both shared secrets and the transcript, which covers the evidence. The
//!    curve, KEM and AEAD are the verified `libcrux` implementations. Shares and correction parts
//!    never cross the wire in the clear: the sum of the parts together with `b*` would decrypt.
//! 4. `PROVISION`, `LOAD_MASK`, `UNMASK`, `DROP_SESSION`.
//!
//! A daemon takes its evidence from an [`EvidenceSource`]. In testing/dev builds compiled with
//! `--features insecure-synthetic-pki`, `PkiEvidenceSource` signs synthetic structures with a
//! caller-supplied certificate chain; in production an enclave's hardware attestation call stands
//! there and returns the same structure.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufReader, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
#[cfg(any(test, feature = "insecure-synthetic-pki"))]
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{mpsc, Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::stream_reinspire::{
    cbd, expand_a_block, pack_bits, unpack_bits, DirectStreamSketch, KskUpload, StreamLayerParams,
    StreamMaskPublic, StreamParams, StreamPending, StreamQuery, StreamReinsPireProfile,
    StreamResponse, StreamSession, Q_STREAM,
};
use dark_pouw::xof::{ds, Digest, Ts};
use rand_core::{OsRng, RngCore};
use sha2::{Digest as _, Sha256};
use thiserror::Error;
use zeroize::{Zeroize, Zeroizing};

use crate::binwire::{DrgBinFrame, FRAME_HEADER_LEN};
use crate::enclave_quorum::{
    eval_sketch_seed_on_layer, identify_lying_sketch_enclave, resolve_replicated, ring_covered, ring_holders,
    sha384, shard_report_data, sketch_seed_holders, split_secret, stream_q_bits, tau_minus_one,
    verify_and_combine_pairwise_sketch, PairwiseAdditiveSketch, PairwiseSketchSeeds, QuorumError,
    QuorumPolicy, ShardFaultKind, ShardQuote, ShareMacKey, RING_N,
};
use crate::inference::stream_mask_digest;
use crate::ntt_q;
#[cfg(any(test, feature = "insecure-synthetic-pki"))]
use tee_verify_core::synthetic::{self, Pki};
#[cfg(any(test, feature = "insecure-synthetic-pki"))]
use tee_verify_core::verify_chain;
use tee_verify_core::{Evidence, TeeVendor, TrustAnchors, VerifyTime};

pub const QUORUM_MAGIC: [u8; 8] = *b"DRGQRM01";
const KEM_BIND_DOMAIN: &[u8] = b"DRGQUORUM/KEM/v1";
const TRANSCRIPT_DOMAIN: &[u8] = b"DRGQUORUM/TRANSCRIPT/v1";

const OP_HELLO: u8 = 1;
const OP_KEX: u8 = 2;
const OP_PROVISION: u8 = 3;
const OP_LOAD_MASK: u8 = 4;
const OP_UNMASK: u8 = 5;
const OP_DROP_SESSION: u8 = 6;
const OP_ENCRYPT_MASK: u8 = 7;
const OP_PAIRWISE_SKETCH: u8 = 8;
const OP_ARBITRATE_SKETCH: u8 = 9;
const OP_REPLY: u8 = 0x80;
const OP_FAIL: u8 = 0xFF;

/// The last byte of an `UNMASK` / `ENCRYPT_MASK` request selects the parts of the reply: the
/// values of share slots 0 and 1, and the MAC tags of slots 0 and 1, in that order.
const WANT_VAL0: u8 = 1;
const WANT_VAL1: u8 = 2;
const WANT_TAG0: u8 = 4;
const WANT_TAG1: u8 = 8;
const WANT_VALUES: u8 = WANT_VAL0 | WANT_VAL1;
const WANT_ALL: u8 = WANT_VALUES | WANT_TAG0 | WANT_TAG1;
const DEFAULT_SHARD_DEADLINE: Duration = Duration::from_secs(5);
/// A sketch round scans the layer's weights twice per enclave, so it gets its own, longer deadline.
const DEFAULT_SKETCH_DEADLINE: Duration = Duration::from_secs(60);

const MAX_ROWS: usize = 256;
const MAX_BLOCKS: usize = 16;
const MAX_MASKS: usize = 1024;
const MAX_SESSIONS: usize = 64;
const MAX_SHARD_CONNS: usize = 64;
const MLKEM_EK: usize = 1184;
const MLKEM_CT: usize = 1088;
/// The largest evidence part accepted on the wire. Real documents and quotes are a few KiB.
const MAX_EVIDENCE_PART: usize = 64 * 1024;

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
    #[error("pairwise 2-of-3 sketch caught lying enclave #{enclave_idx} ({vendor:?})")]
    LyingSketchEnclave {
        enclave_idx: usize,
        vendor: TeeVendor,
    },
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

fn kem_binding(x_pk: &[u8; 32], ek: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(KEM_BIND_DOMAIN);
    h.update(x_pk);
    h.update(ek);
    h.finalize().into()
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

struct SessionShares {
    rows: usize,
    shares_per_row: usize,
    params: StreamParams,
    /// Length `rows * shares_per_row`, slot-major.
    entries: Vec<ShareNtt>,
    /// The MAC tag shares, same layout; empty for an unreplicated (`n = 2`) session.
    tags: Vec<ShareNtt>,
}

impl SessionShares {
    /// The parts of one linear operation that `want` selects, in the order (value slot 0, value
    /// slot 1, tag slot 0, tag slot 1). `eval` appends one row's `blocks * RING_N` output.
    fn eval_parts(
        &self,
        want: u8,
        fault: ShardFault,
        mut eval: impl FnMut(&ShareNtt, &mut Vec<u64>),
    ) -> Result<Vec<u64>, QuorumNetError> {
        let valid = if self.shares_per_row == 2 { WANT_ALL } else { WANT_VAL0 };
        if want == 0 || want & !valid != 0 {
            return Err(protocol("bad reply selector"));
        }
        let mut out = Vec::new();
        for (bit, set, slot) in [
            (WANT_VAL0, &self.entries, 0),
            (WANT_VAL1, &self.entries, 1),
            (WANT_TAG0, &self.tags, 0),
            (WANT_TAG1, &self.tags, 1),
        ] {
            if want & bit == 0 {
                continue;
            }
            let start = out.len();
            for r in 0..self.rows {
                eval(&set[slot * self.rows + r], &mut out);
            }
            if bit & WANT_VALUES != 0 && fault.corrupts(slot) && out.len() > start {
                out[start] = (out[start] + 1) % Q_STREAM;
            }
        }
        Ok(out)
    }
}

/// Adversarial fault injection for testing liveness and liar identification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShardFault {
    None,
    /// Adds `1 mod Q_STREAM` to the first coefficient of the chosen share slots' values on
    /// `UNMASK` and `ENCRYPT_MASK`. The tags stay honest: fixing them needs the client's MAC key.
    CorruptShares { own: bool, next: bool },
    /// Flips a byte in the first `SketchBundle` reply on `OP_PAIRWISE_SKETCH`.
    CorruptSketchFirst,
    /// Answers `PROVISION`, then never replies again: a hung or cut-off enclave.
    Mute,
    /// Answers `PROVISION`, then closes the connection on the next request: a crashed enclave.
    Crash,
}

impl ShardFault {
    fn corrupts(self, slot: usize) -> bool {
        matches!(self, Self::CorruptShares { own, next } if (slot == 0 && own) || (slot == 1 && next))
    }
}

#[derive(Default)]
struct ShardConnState {
    masks: BTreeMap<[u8; 32], MaskNtt>,
    sessions: BTreeMap<u32, SessionShares>,
}

impl ShardConnState {
    fn handle(
        &mut self,
        op: u8,
        mut body: &[u8],
        stats: &ShardStats,
        sketch_layers: &[(StreamLayerParams, IntWeight)],
        fault: ShardFault,
    ) -> Result<Vec<u8>, QuorumNetError> {
        match op {
            OP_PROVISION => {
                let id = take_u32(&mut body)?;
                let rows_raw = take_u32(&mut body)?;
                let pairwise = (rows_raw & 0x8000_0000) != 0;
                let rows = (rows_raw & 0x7fff_ffff) as usize;
                let shares_per_row = if pairwise { 2 } else { 1 };
                if rows == 0
                    || rows > MAX_ROWS
                    || self.sessions.len() >= MAX_SESSIONS
                    || self.sessions.contains_key(&id)
                {
                    return Err(protocol("bad PROVISION"));
                }
                let ell = take_u32(&mut body)? as usize;
                let z_bits = take_u32(&mut body)?;
                let is_prod = take(&mut body, 1)?[0];
                let params = match is_prod {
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
                let tag_rows = if pairwise { shares_per_row * rows } else { 0 };
                let mut flat = Zeroizing::new(unpack_q(body, (shares_per_row * rows + tag_rows) * RING_N)?);
                let to_ntt = |sh: &[u64]| ShareNtt {
                    s: ntt_q::transformed(sh),
                    s_conj: ntt_q::transformed(&tau_minus_one(sh)),
                };
                let split = shares_per_row * rows * RING_N;
                let entries = flat[..split].chunks_exact(RING_N).map(to_ntt).collect();
                let tags = flat[split..].chunks_exact(RING_N).map(to_ntt).collect();
                flat.zeroize();
                self.sessions.insert(
                    id,
                    SessionShares {
                        rows,
                        shares_per_row,
                        params,
                        entries,
                        tags,
                    },
                );
                stats.sessions_provisioned.fetch_add(1, Ordering::Relaxed);
                Ok(Vec::new())
            }
            OP_LOAD_MASK => {
                let mask_id: [u8; 32] = take(&mut body, 32)?.try_into().expect("32");
                let blocks = take_u32(&mut body)? as usize;
                if blocks == 0 || blocks > MAX_BLOCKS || self.masks.len() >= MAX_MASKS {
                    return Err(protocol("bad LOAD_MASK"));
                }
                let flat = unpack_q(body, 2 * blocks * RING_N)?;
                let part = |from: usize| {
                    (0..blocks)
                        .map(|b| {
                            ntt_q::transformed(&flat[(from + b) * RING_N..(from + b + 1) * RING_N])
                        })
                        .collect()
                };
                self.masks
                    .insert(mask_id, MaskNtt { a1: part(0), a2: part(blocks) });
                Ok(Vec::new())
            }
            OP_ENCRYPT_MASK => {
                let id = take_u32(&mut body)?;
                let blocks = take_u32(&mut body)? as usize;
                let layer = u64::from_le_bytes(take(&mut body, 8)?.try_into().expect("8"));
                let seed: [u8; 32] = take(&mut body, 32)?.try_into().expect("32");
                let want = take(&mut body, 1)?[0];
                if !body.is_empty() || blocks == 0 || blocks > 64 {
                    return Err(protocol("bad ENCRYPT_MASK"));
                }
                let sess = self
                    .sessions
                    .get(&id)
                    .ok_or_else(|| protocol("unknown session"))?;
                let a_ntt: Vec<Vec<u64>> = (0..blocks)
                    .map(|b| ntt_q::transformed(&expand_a_block(&seed, &sess.params, layer, b)))
                    .collect();
                let m_out = sess.eval_parts(want, fault, |sh, out| {
                    for a in &a_ntt {
                        out.extend(ntt_q::mul_inverse(a, &sh.s));
                    }
                })?;
                Ok(pack_q(&m_out))
            }
            OP_UNMASK => {
                let id = take_u32(&mut body)?;
                let mask_id: [u8; 32] = take(&mut body, 32)?.try_into().expect("32");
                let want = take(&mut body, 1)?[0];
                if !body.is_empty() {
                    return Err(protocol("bad UNMASK"));
                }
                let sess = self
                    .sessions
                    .get(&id)
                    .ok_or_else(|| protocol("unknown session"))?;
                let mask = self
                    .masks
                    .get(&mask_id)
                    .ok_or_else(|| protocol("unknown mask"))?;
                let d = sess.eval_parts(want, fault, |sh, out| {
                    for (a1, a2) in mask.a1.iter().zip(&mask.a2) {
                        out.extend(ntt_q::dot2_inverse(a1, &sh.s, a2, &sh.s_conj));
                    }
                })?;
                stats.unmasks_served.fetch_add(1, Ordering::Relaxed);
                Ok(pack_q(&d))
            }
            OP_PAIRWISE_SKETCH => {
                let layer = u64::from_le_bytes(take(&mut body, 8)?.try_into().expect("8"));
                let s0: [u8; 32] = take(&mut body, 32)?.try_into().expect("32");
                let s1: [u8; 32] = take(&mut body, 32)?.try_into().expect("32");
                if !body.is_empty() {
                    return Err(protocol("bad PAIRWISE_SKETCH"));
                }
                let (lp, w) = sketch_layers
                    .iter()
                    .find(|(lp, _)| lp.layer == layer)
                    .ok_or_else(|| protocol(format!("unknown sketch layer {layer}")))?;
                // The two seeds are independent scans of the same weights: run them side by side.
                let (r0, r1) = thread::scope(|scope| {
                    let first = scope.spawn(|| eval_sketch_seed_on_layer(lp, w, &s0));
                    let second = eval_sketch_seed_on_layer(lp, w, &s1);
                    (first.join().unwrap_or_else(|_| Err(QuorumError::InvalidSketch("sketch worker panicked".into()))), second)
                });
                let mut p0 = r0.map_err(|e| protocol(e.to_string()))?.wire;
                let p1 = r1.map_err(|e| protocol(e.to_string()))?.wire;
                if matches!(fault, ShardFault::CorruptSketchFirst) && p0.len() > 230 {
                    p0[230] ^= 0x01;
                }
                let mut out = Vec::with_capacity(8 + p0.len() + p1.len());
                out.extend_from_slice(&(p0.len() as u32).to_le_bytes());
                out.extend_from_slice(&p0);
                out.extend_from_slice(&(p1.len() as u32).to_le_bytes());
                out.extend_from_slice(&p1);
                Ok(out)
            }
            OP_ARBITRATE_SKETCH => {
                let layer = u64::from_le_bytes(take(&mut body, 8)?.try_into().expect("8"));
                let seed: [u8; 32] = take(&mut body, 32)?.try_into().expect("32");
                if !body.is_empty() {
                    return Err(protocol("bad ARBITRATE_SKETCH"));
                }
                let (lp, w) = sketch_layers
                    .iter()
                    .find(|(lp, _)| lp.layer == layer)
                    .ok_or_else(|| protocol(format!("unknown sketch layer {layer}")))?;
                let p = eval_sketch_seed_on_layer(lp, w, &seed)
                    .map_err(|e| protocol(e.to_string()))?
                    .wire;
                Ok(p)
            }
            OP_DROP_SESSION => {
                let id = take_u32(&mut body)?;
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

fn serve_shard_connection(
    rt: &ShardRuntime,
    mut stream: TcpStream,
    stats: &ShardStats,
) -> Result<(), QuorumNetError> {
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
    let evidence = cfg
        .evidence
        .attest(shard_report_data(&nonce, &kem_binding(&x_pk, kem.pk())), unix_now())
        .map_err(QuorumNetError::Evidence)?;
    let mut reply = Vec::with_capacity(32 + MLKEM_EK + 1 + 8 + 1184);
    reply.extend_from_slice(&x_pk);
    reply.extend_from_slice(kem.pk());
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

    let mut state = ShardConnState::default();
    while let Some(frame) = read_after_hello(&mut reader)? {
        let body = rx.open(&frame)?;
        if frame.op != OP_PROVISION {
            match rt.fault {
                ShardFault::Mute => continue,
                ShardFault::Crash => return Ok(()),
                _ => {}
            }
        }
        let out = match state.handle(frame.op, &body, stats, &rt.sketch_layers, rt.fault) {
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
        let rt = Arc::new(ShardRuntime {
            cfg,
            sketch_layers,
            fault,
        });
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
        Ok(Self {
            addr,
            stop,
            stats,
            handle: Some(handle),
        })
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

/// A shard the client stopped using, and why. `Silent` covers a missed deadline, a refusal and a
/// malformed reply; `Lied` is a contribution caught by the share MAC or by the sketch arbiter.
/// Replies are sealed under symmetric channel keys, so a record convinces this client, not a
/// third party.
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

type Replies = Vec<Option<Zeroizing<Vec<u8>>>>;

/// When a shard round may stop waiting short of its deadline.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Hedge {
    /// Every addressed shard answers or misses the deadline.
    All,
    /// Stop once the replies cover every share of the ring (any two of three), after a grace window.
    Ring,
}

/// The least grace a straggler gets after the other shards have covered every share.
const HEDGE_FLOOR: Duration = Duration::from_millis(50);

const fn tag_bit(slot: usize) -> u8 {
    if slot == 0 {
        WANT_TAG0
    } else {
        WANT_TAG1
    }
}

/// The `count`-long parts of a reply, one per set `want` bit, in bit order.
fn split_parts(reply: &[u8], want: u8, count: usize) -> Result<Vec<Vec<u64>>, QuorumNetError> {
    let flat = unpack_q(reply, want.count_ones() as usize * count)?;
    Ok(flat.chunks_exact(count).map(<[u64]>::to_vec).collect())
}

struct ShardPool {
    /// `None` once a shard is demoted; its connection is closed so a late reply cannot land.
    shards: Vec<Option<ShardConn>>,
    vendors: Vec<TeeVendor>,
    next_id: u32,
    bytes_up: u64,
    bytes_down: u64,
    deadline: Duration,
    sketch_deadline: Duration,
    faults: Vec<ShardFaultRecord>,
}

impl ShardPool {
    fn live(&self, i: usize) -> bool {
        self.shards.get(i).is_some_and(Option::is_some)
    }

    fn live_indices(&self) -> Vec<usize> {
        (0..self.shards.len()).filter(|&i| self.live(i)).collect()
    }

    /// Every share still has a live holder: every shard for a plain additive split, a ring cover
    /// for the replicated one.
    fn require_cover(&self, replicated: bool) -> Result<(), QuorumNetError> {
        let n = self.shards.len();
        let uncovered = |j: usize| {
            if replicated {
                ring_holders(j, n).iter().all(|&(i, _)| !self.live(i))
            } else {
                !self.live(j)
            }
        };
        match (0..n).find(|&j| uncovered(j)) {
            None => Ok(()),
            Some(share) => Err(QuorumNetError::Policy(QuorumError::ShareUnavailable { share })),
        }
    }

    fn demote(&mut self, i: usize, op: u8, kind: ShardFaultKind, detail: String) {
        let was_live = self.shards.get_mut(i).and_then(Option::take).is_some();
        if was_live || matches!(kind, ShardFaultKind::Lied { .. }) {
            self.record(i, op, kind, detail);
        }
    }

    fn record(&mut self, i: usize, op: u8, kind: ShardFaultKind, detail: String) {
        self.faults.push(ShardFaultRecord { shard: i, vendor: self.vendors[i], op, kind, detail });
    }

    /// Send each `(shard, body)` and collect the replies in parallel. A shard that errs or misses
    /// the deadline is demoted and its slot is `None`. With [`Hedge::Ring`] the round also stops
    /// waiting once the replies in hand cover every share of the ring, plus a grace window as long
    /// as the round has taken so far (at least [`HEDGE_FLOOR`]): a hung shard then costs about
    /// twice the honest latency, not the deadline. A shard cut off this way is demoted too; its
    /// connection closes when its call times out.
    fn exchange(&mut self, op: u8, bodies: &[(usize, &[u8])], hedge: Hedge) -> Replies {
        let n = self.shards.len();
        let id = self.next_id;
        self.next_id = self.next_id.wrapping_add(1);
        let budget = match op {
            OP_PAIRWISE_SKETCH | OP_ARBITRATE_SKETCH => self.sketch_deadline,
            _ => self.deadline,
        };
        let start = Instant::now();
        let deadline = start + budget;
        let (tx, rx) = mpsc::channel();
        let mut sent = vec![false; n];
        for &(i, body) in bodies {
            let Some(mut conn) = self.shards.get_mut(i).and_then(Option::take) else { continue };
            let (body, tx) = (body.to_vec(), tx.clone());
            thread::spawn(move || {
                let r = conn.call(id, op, &body, deadline);
                let _ = tx.send((i, conn, r));
            });
            sent[i] = true;
        }
        drop(tx);
        let mut out: Replies = (0..n).map(|_| None).collect();
        let mut answered = vec![false; n];
        let mut pending = sent.iter().filter(|&&b| b).count();
        let mut stop_at = deadline;
        while pending > 0 {
            let Some(left) = stop_at.checked_duration_since(Instant::now()) else { break };
            let Ok((i, conn, r)) = rx.recv_timeout(left) else { break };
            pending -= 1;
            match r {
                Ok((up, body)) => {
                    self.bytes_up += up as u64;
                    self.bytes_down += body.len() as u64;
                    self.shards[i] = Some(conn);
                    answered[i] = true;
                    out[i] = Some(body);
                }
                Err(e) => self.record(i, op, ShardFaultKind::Silent, e.to_string()),
            }
            if stop_at == deadline && hedge == Hedge::Ring && ring_covered(n, |j| answered[j]) {
                let grace = start.elapsed().max(HEDGE_FLOOR);
                stop_at = deadline.min(Instant::now() + grace);
            }
        }
        for i in 0..n {
            if sent[i] && !answered[i] && self.shards[i].is_none() && !self.faults.iter().any(|f| f.shard == i && f.kind == ShardFaultKind::Silent) {
                self.record(
                    i,
                    op,
                    ShardFaultKind::Silent,
                    format!("no reply {:?} into the round, after the other shards covered every share", start.elapsed()),
                );
            }
        }
        out
    }

    fn exchange_live(&mut self, op: u8, body: &[u8], hedge: Hedge) -> Replies {
        let live = self.live_indices();
        let bodies: Vec<(usize, &[u8])> = live.iter().map(|&i| (i, body)).collect();
        self.exchange(op, &bodies, hedge)
    }

    /// One parallel round asking each shard in `need` for the tag slots its bits select.
    fn fetch_tags(
        &mut self,
        op: u8,
        base: &[u8],
        count: usize,
        need: &BTreeMap<usize, u8>,
        into: &mut BTreeMap<(usize, usize), Vec<u64>>,
    ) {
        if need.is_empty() {
            return;
        }
        let bodies: Vec<(usize, Vec<u8>)> = need.iter().map(|(&i, &w)| (i, [base, &[w]].concat())).collect();
        let refs: Vec<(usize, &[u8])> = bodies.iter().map(|(i, b)| (*i, b.as_slice())).collect();
        let replies = self.exchange(op, &refs, Hedge::All);
        for (&i, &w) in need {
            let Some(reply) = replies[i].as_ref() else { continue };
            match split_parts(reply, w, count) {
                Ok(parts) => {
                    let mut parts = parts.into_iter();
                    for slot in 0..2 {
                        if w & tag_bit(slot) != 0 {
                            into.insert((i, slot), parts.next().expect("one part per bit"));
                        }
                    }
                }
                Err(e) => self.demote(i, op, ShardFaultKind::Silent, e.to_string()),
            }
        }
    }

    /// A ring-replicated linear operation (`UNMASK` or `ENCRYPT_MASK`), resolved by
    /// [`resolve_replicated`]. With every shard live only values travel, and a share whose two
    /// copies agree needs nothing more. Once a shard is down the tags travel with the values,
    /// since a share with one live copy must be MAC-checked; any other share that needs a check
    /// costs one parallel tag round. Faulty shards are demoted.
    fn replicated_linear(
        &mut self,
        op: u8,
        base: &[u8],
        count: usize,
        mac: &ShareMacKey,
        beta_image: impl FnMut(usize) -> Vec<u64>,
    ) -> Result<Vec<u64>, QuorumNetError> {
        self.require_cover(true)?;
        let n = self.shards.len();
        let want = if self.live_indices().len() < n { WANT_ALL } else { WANT_VALUES };
        let replies = self.exchange_live(op, &[base, &[want]].concat(), Hedge::Ring);
        let mut vals: Vec<Option<[Vec<u64>; 2]>> = vec![None; n];
        let mut tags: BTreeMap<(usize, usize), Vec<u64>> = BTreeMap::new();
        for (i, reply) in replies.into_iter().enumerate() {
            let Some(reply) = reply else { continue };
            match split_parts(&reply, want, count) {
                Ok(mut parts) => {
                    if want & WANT_TAG0 != 0 {
                        tags.insert((i, 1), parts.pop().expect("tag 1"));
                        tags.insert((i, 0), parts.pop().expect("tag 0"));
                    }
                    let v1 = parts.pop().expect("value 1");
                    let v0 = parts.pop().expect("value 0");
                    vals[i] = Some([v0, v1]);
                }
                Err(e) => self.demote(i, op, ShardFaultKind::Silent, e.to_string()),
            }
        }
        let mut need: BTreeMap<usize, u8> = BTreeMap::new();
        for j in 0..n {
            let copies: Vec<(usize, usize)> =
                ring_holders(j, n).into_iter().filter(|&(i, _)| vals[i].is_some()).collect();
            let value = |(i, slot): (usize, usize)| &vals[i].as_ref().expect("live copy")[slot];
            let agree = matches!(copies.as_slice(), [a, b] if value(*a) == value(*b));
            if !agree {
                for (i, slot) in copies {
                    if !tags.contains_key(&(i, slot)) {
                        *need.entry(i).or_default() |= tag_bit(slot);
                    }
                }
            }
        }
        self.fetch_tags(op, base, count, &need, &mut tags);
        let res = resolve_replicated(&vals, count, mac, beta_image, |i, slot| {
            if let Some(t) = tags.get(&(i, slot)) {
                return Some(t.clone());
            }
            let mut more = BTreeMap::new();
            self.fetch_tags(op, base, count, &BTreeMap::from([(i, tag_bit(slot))]), &mut more);
            more.remove(&(i, slot))
        });
        for (i, kind) in res.faults {
            let detail = match kind {
                ShardFaultKind::Lied { share } => format!("its copy of share {share} failed the share MAC"),
                ShardFaultKind::Silent => "no tag before the deadline".to_string(),
            };
            self.demote(i, op, kind, detail);
        }
        res.combined.map_err(QuorumNetError::Policy)
    }

    /// A plain additive (`n = 2`) linear operation: every shard must answer.
    fn additive_linear(&mut self, op: u8, base: &[u8], count: usize) -> Result<Vec<u64>, QuorumNetError> {
        self.require_cover(false)?;
        let replies = self.exchange_live(op, &[base, &[WANT_VAL0]].concat(), Hedge::All);
        let mut acc = vec![0u64; count];
        for (j, reply) in replies.iter().enumerate() {
            let reply = reply
                .as_ref()
                .ok_or(QuorumNetError::Policy(QuorumError::ShareUnavailable { share: j }))?;
            for (a, x) in acc.iter_mut().zip(unpack_q(reply, count)?) {
                let s = *a + x;
                *a = if s >= Q_STREAM { s - Q_STREAM } else { s };
            }
        }
        Ok(acc)
    }
}

#[inline]
fn center_q_val(v: u64) -> i64 {
    if v > Q_STREAM / 2 {
        v as i64 - Q_STREAM as i64
    } else {
        v as i64
    }
}

/// One `StreamReinsPIRe` session whose row secrets have been split across the attested quorum and
/// zeroized from client RAM.
pub struct QuorumSession {
    id: u32,
    rows: usize,
    params: StreamParams,
    ksks: Vec<KskUpload>,
    noise_seed: Zeroizing<[u8; 32]>,
    used: Mutex<BTreeSet<(usize, u64)>>,
    /// The share MAC key when the shares are ring-replicated (`n >= 3`).
    mac: Option<ShareMacKey>,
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

    /// Encrypt `x` (`rows x K`) as `B_in = -S A + E + Delta X mod q`, with `S A` assembled by the
    /// quorum (`OP_ENCRYPT_MASK`).
    pub fn encrypt(
        &self,
        lp: &StreamLayerParams,
        x: &[i8],
    ) -> Result<(StreamQuery, StreamPending), QuorumNetError> {
        if lp.params != self.params || x.len() != self.rows * lp.k {
            return Err(QuorumNetError::Stream("Shape".into()));
        }
        lp.check_window(x)
            .map_err(|e| QuorumNetError::Stream(format!("{e:?}")))?;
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
            match &self.mac {
                Some(mac) => {
                    let (params, rows) = (self.params, self.rows);
                    let mut a_hat: Option<Vec<Vec<u64>>> = None;
                    let beta_image = |j: usize| {
                        let a_hat = a_hat.get_or_insert_with(|| {
                            (0..blocks)
                                .map(|b| ntt_q::transformed(&expand_a_block(&lp.seed, &params, lp.layer, b)))
                                .collect()
                        });
                        let mut out = Vec::with_capacity(count);
                        for t in 0..rows {
                            let beta_hat = ntt_q::transformed(&mac.beta(j, t));
                            for a in a_hat.iter() {
                                out.extend(ntt_q::mul_inverse(a, &beta_hat));
                            }
                        }
                        out
                    };
                    pool.replicated_linear(OP_ENCRYPT_MASK, &req, count, mac, beta_image)?
                }
                None => pool.additive_linear(OP_ENCRYPT_MASK, &req, count)?,
            }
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
                    let raw = (-(mask_blk[c] as i128) + e + delta * (x[t * lp.k + k] as i128))
                        .rem_euclid(q_i) as u64;
                    b_c.push(center_q_val(raw));
                }
            }
        }
        let query = StreamQuery {
            layer: lp.layer,
            rows: self.rows,
            k: lp.k,
            b: b_c.clone(),
        };
        let pending = StreamPending::from_centered(lp, self.rows, b_c);
        Ok((query, pending))
    }

    /// Local secret-key decryptions performed by this process (`0`: cleartext secrets are dropped at `OP_PROVISION`).
    pub fn local_sk_reads(&self) -> u64 {
        0
    }
}

/// Where to reach one shard and which silicon it must prove.
#[derive(Clone, Debug)]
pub struct ShardEndpoint {
    pub vendor: TeeVendor,
    pub addr: String,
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
    shard_vendors: Vec<TeeVendor>,
    loaded: BTreeSet<[u8; 32]>,
    next_session: u32,
    pub vendors: BTreeSet<TeeVendor>,
    pub unmask_rounds: u64,
    pub bytes_up: u64,
    pub bytes_down: u64,
}

impl QuorumClient {
    /// Collect every shard's keys and evidence, verify all of it against the pins, check the
    /// quorum, and only then open the sealed channels. Nothing but `HELLO` is sent before every
    /// shard has passed.
    pub fn connect(endpoints: &[ShardEndpoint], pins: &QuorumPins) -> Result<Self, QuorumNetError> {
        let policy = QuorumPolicy {
            anchors: pins.anchors.clone(),
            allowed_binaries: pins.allowed_binaries.clone(),
            min_distinct_vendors: pins.min_distinct_vendors,
            session_nonce: random(),
            time: pins.time,
        };
        let mut pending = Vec::with_capacity(endpoints.len());
        let mut quotes = Vec::with_capacity(endpoints.len());
        for ep in endpoints {
            let mut stream = TcpStream::connect(&ep.addr)?;
            stream.set_nodelay(true)?;
            stream.set_read_timeout(Some(Duration::from_secs(60)))?;
            stream.set_write_timeout(Some(Duration::from_secs(60)))?;
            stream.write_all(&QUORUM_MAGIC)?;
            let mut writer = stream.try_clone()?;
            let mut reader = BufReader::new(stream);
            DrgBinFrame {
                stream_id: 0,
                op: OP_HELLO,
                flags: 0,
                matrix_idx: 0,
                payload: policy.session_nonce.to_vec(),
            }
            .write_to(&mut writer)?;
            let reply = read_frame(&mut reader)?;
            if reply.op != (OP_HELLO | OP_REPLY) || reply.payload.len() < 32 + MLKEM_EK + 1 {
                return Err(protocol(format!("{}: malformed quote reply", ep.addr)));
            }
            let mut b = &reply.payload[..];
            let x_pk: [u8; 32] = take(&mut b, 32)?.try_into().expect("32");
            let ek: [u8; MLKEM_EK] = take(&mut b, MLKEM_EK)?.try_into().expect("ek");
            let evidence = decode_evidence(&mut b)?;
            if !b.is_empty() {
                return Err(protocol(format!(
                    "{}: trailing bytes after the evidence",
                    ep.addr
                )));
            }
            let vendor = evidence.vendor();
            if vendor != ep.vendor {
                return Err(protocol(format!(
                    "{}: quoted {vendor:?}, expected {:?}",
                    ep.addr, ep.vendor
                )));
            }
            let quote = ShardQuote {
                ephemeral_shard_pubkey: kem_binding(&x_pk, &ek),
                evidence,
            };
            quotes.push(quote);
            pending.push((vendor, reader, writer, x_pk, ek, reply.payload));
        }
        let vendors = policy.verify_quorum(&quotes)?;

        let mut shards = Vec::with_capacity(pending.len());
        let mut shard_vendors = Vec::with_capacity(pending.len());
        for (vendor, reader, mut writer, x_pk, ek, reply) in pending {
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
            DrgBinFrame {
                stream_id: 1,
                op: OP_KEX,
                flags: 0,
                matrix_idx: 0,
                payload: kex,
            }
            .write_to(&mut writer)?;
            let mut conn = ShardConn {
                vendor,
                reader,
                writer,
                tx,
                rx,
            };
            if *conn.receive(1, OP_KEX, Instant::now() + Duration::from_secs(60))? != b"ok" {
                return Err(protocol("key confirmation failed"));
            }
            shard_vendors.push(vendor);
            shards.push(conn);
        }
        Ok(Self {
            pool: Arc::new(Mutex::new(ShardPool {
                shards: shards.into_iter().map(Some).collect(),
                vendors: shard_vendors.clone(),
                next_id: 2,
                bytes_up: 0,
                bytes_down: 0,
                deadline: DEFAULT_SHARD_DEADLINE,
                sketch_deadline: DEFAULT_SKETCH_DEADLINE,
                faults: Vec::new(),
            })),
            shard_vendors,
            loaded: BTreeSet::new(),
            next_session: 1,
            vendors,
            unmask_rounds: 0,
            bytes_up: 0,
            bytes_down: 0,
        })
    }

    pub fn shard_count(&self) -> usize {
        self.shard_vendors.len()
    }

    /// How long one shard round may take before a silent shard is demoted (default 5 s). A
    /// demoted shard costs at most one deadline: later rounds go to the live shards only.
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
        (0..pool.shards.len()).map(|i| pool.live(i)).collect()
    }

    /// Every shard demoted so far, in order.
    pub fn shard_faults(&self) -> Vec<ShardFaultRecord> {
        self.pool.lock().unwrap().faults.clone()
    }

    fn sync_counters(&mut self) {
        let pool = self.pool.lock().unwrap();
        self.bytes_up = pool.bytes_up;
        self.bytes_down = pool.bytes_down;
    }

    /// Draw `rows` ternary row secrets from the OS, build the public Galois key upload, split the
    /// secrets into uniform shares (ring-replicated, each with its MAC tag share, when `n >= 3`),
    /// provision the live shards, and zeroize every secret in client RAM. Succeeds as long as the
    /// shards that accepted still hold every share.
    pub fn new_session(
        &mut self,
        params: &StreamParams,
        crs: &Digest,
        rows: usize,
    ) -> Result<QuorumSession, QuorumNetError> {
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
        let n = self.shard_count();
        let replicated = n >= 3;
        let mut word = || OsRng.next_u64();
        let mac = replicated.then(|| ShareMacKey::generate(n, &mut word));
        let mut per_share: Vec<Zeroizing<Vec<u64>>> = (0..n)
            .map(|_| Zeroizing::new(Vec::with_capacity(rows * RING_N)))
            .collect();
        for mut s in secrets {
            for (f, mut share) in per_share.iter_mut().zip(split_secret(&s, n, &mut word)?) {
                f.extend_from_slice(&share);
                share.zeroize();
            }
            s.zeroize();
        }
        let per_tag: Vec<Zeroizing<Vec<u64>>> = match &mac {
            Some(mac) => (0..n)
                .map(|j| {
                    let mut t = Zeroizing::new(Vec::with_capacity(rows * RING_N));
                    for r in 0..rows {
                        let mut row = mac.tag_share(j, r, &per_share[j][r * RING_N..(r + 1) * RING_N]);
                        t.extend_from_slice(&row);
                        row.zeroize();
                    }
                    t
                })
                .collect(),
            None => Vec::new(),
        };
        let rows_hdr = if replicated { (rows as u32) | 0x8000_0000 } else { rows as u32 };
        let pool_arc = Arc::clone(&self.pool);
        let mut pool = pool_arc.lock().unwrap();
        let live = pool.live_indices();
        let bodies: Vec<(usize, Zeroizing<Vec<u8>>)> = live
            .iter()
            .map(|&i| {
                let mut payload_q = Zeroizing::new(Vec::with_capacity(
                    if replicated { 4 } else { 1 } * rows * RING_N,
                ));
                payload_q.extend_from_slice(&per_share[i]);
                if replicated {
                    payload_q.extend_from_slice(&per_share[(i + 1) % n]);
                    payload_q.extend_from_slice(&per_tag[i]);
                    payload_q.extend_from_slice(&per_tag[(i + 1) % n]);
                }
                let mut b = Zeroizing::new(Vec::new());
                b.extend_from_slice(&id.to_le_bytes());
                b.extend_from_slice(&rows_hdr.to_le_bytes());
                b.extend_from_slice(&(params.ell as u32).to_le_bytes());
                b.extend_from_slice(&params.z_bits.to_le_bytes());
                b.push(params.is_production() as u8);
                b.extend_from_slice(&pack_q(&payload_q));
                (i, b)
            })
            .collect();
        drop(per_share);
        drop(per_tag);
        let refs: Vec<(usize, &[u8])> = bodies.iter().map(|(i, b)| (*i, b.as_slice())).collect();
        pool.exchange(OP_PROVISION, &refs, if replicated { Hedge::Ring } else { Hedge::All });
        pool.require_cover(replicated)?;
        drop(pool);
        self.sync_counters();
        Ok(QuorumSession {
            id,
            rows,
            params: *params,
            ksks,
            noise_seed: Zeroizing::new(random()),
            used: Mutex::new(BTreeSet::new()),
            mac,
            pool: Arc::clone(&self.pool),
        })
    }

    /// Ask every live shard to drop the session. A shard that fails is demoted; nothing else
    /// depends on its answer.
    pub fn close_session(&mut self, session: QuorumSession) -> Result<(), QuorumNetError> {
        self.pool.lock().unwrap().exchange_live(OP_DROP_SESSION, &session.id.to_le_bytes(), Hedge::All);
        self.sync_counters();
        Ok(())
    }

    /// `d = sum_j L(s_j)` with `L(x) = A1 x + A2 tau_{-1}(x)` for every row and block of one layer
    /// (`rows x blocks x N`). With `n >= 3` ring-replicated shards this completes while any two
    /// adjacent shards (every pair, for `n = 3`) are live, and a lying shard is named and dropped.
    pub fn unmask(
        &mut self,
        session: &QuorumSession,
        mask_id: &[u8; 32],
        mask: &StreamMaskPublic,
    ) -> Result<Vec<u64>, QuorumNetError> {
        let blocks = mask.a1.len();
        let replicated = session.mac.is_some();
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
            pool.exchange_live(OP_LOAD_MASK, &body, if replicated { Hedge::Ring } else { Hedge::All });
            pool.require_cover(replicated)?;
            self.loaded.insert(*mask_id);
        }
        let mut base = session.id.to_le_bytes().to_vec();
        base.extend_from_slice(mask_id);
        let rows = session.rows();
        let count = rows * blocks * RING_N;
        let d = match &session.mac {
            Some(mac) => {
                let mut hats: Option<Vec<(Vec<u64>, Vec<u64>)>> = None;
                let beta_image = |j: usize| {
                    let hats = hats.get_or_insert_with(|| {
                        mask.a1
                            .iter()
                            .zip(&mask.a2)
                            .map(|(a1, a2)| (ntt_q::transformed(a1), ntt_q::transformed(a2)))
                            .collect()
                    });
                    let mut out = Vec::with_capacity(count);
                    for t in 0..rows {
                        let beta = mac.beta(j, t);
                        let (b_hat, b_conj_hat) = (ntt_q::transformed(&beta), ntt_q::transformed(&tau_minus_one(&beta)));
                        for (a1, a2) in hats.iter() {
                            out.extend(ntt_q::dot2_inverse(a1, &b_hat, a2, &b_conj_hat));
                        }
                    }
                    out
                };
                pool.replicated_linear(OP_UNMASK, &base, count, mac, beta_image)
            }
            None => pool.additive_linear(OP_UNMASK, &base, count),
        };
        drop(pool);
        self.sync_counters();
        let d = d?;
        self.unmask_rounds += 1;
        Ok(d)
    }

    /// The pairwise 2-of-3 sketch over three enclaves, with fresh seeds. If one enclave is caught
    /// lying it is demoted and the sketch is redrawn once, with fresh seeds, over the two that
    /// remain: the arbiter saw the disputed seed, so the first draw is never reused.
    pub fn request_pairwise_sketch(
        &mut self,
        lp: &StreamLayerParams,
    ) -> Result<PairwiseAdditiveSketch, QuorumNetError> {
        let fresh = || PairwiseSketchSeeds {
            s_ab: random(),
            s_bc: random(),
            s_ca: random(),
        };
        match self.request_pairwise_sketch_with_seeds(lp, &fresh()) {
            Err(QuorumNetError::LyingSketchEnclave { .. }) => self.request_pairwise_sketch_with_seeds(lp, &fresh()),
            other => other,
        }
    }

    /// One pairwise sketch round in one parallel RTT. Enclave `E_i` evaluates the two seeds of
    /// [`PairwiseSketchSeeds::enclave_pair`]; every seed has two holders, so two live enclaves
    /// cover all three. Two copies that differ are arbitrated by the third enclave
    /// (`OP_ARBITRATE_SKETCH`), which names and demotes the liar. A seed with one live copy is
    /// used as is: a single enclave knows two of the three seeds, so its partial can make the
    /// sketch reject an honest response but cannot make it accept a wrong one.
    pub fn request_pairwise_sketch_with_seeds(
        &mut self,
        lp: &StreamLayerParams,
        seeds: &PairwiseSketchSeeds,
    ) -> Result<PairwiseAdditiveSketch, QuorumNetError> {
        if self.shard_vendors.len() != 3 {
            return Err(QuorumNetError::Policy(QuorumError::NeedThreeEnclaves));
        }
        let vendors3: [TeeVendor; 3] = [self.shard_vendors[0], self.shard_vendors[1], self.shard_vendors[2]];
        let req_vecs: Vec<Zeroizing<Vec<u8>>> = (0..3)
            .map(|idx| {
                let (s0, s1) = seeds.enclave_pair(idx);
                let mut b = Zeroizing::new(Vec::with_capacity(72));
                b.extend_from_slice(&lp.layer.to_le_bytes());
                b.extend_from_slice(&s0);
                b.extend_from_slice(&s1);
                b
            })
            .collect();
        let pool_arc = Arc::clone(&self.pool);
        let mut pool = pool_arc.lock().unwrap();
        let live = pool.live_indices();
        let refs: Vec<(usize, &[u8])> = live.iter().map(|&i| (i, req_vecs[i].as_slice())).collect();
        let replies = pool.exchange(OP_PAIRWISE_SKETCH, &refs, Hedge::Ring);
        let mut parsed: [Option<(Vec<u8>, Vec<u8>)>; 3] = [None, None, None];
        for (i, rep) in replies.iter().enumerate() {
            let Some(rep) = rep else { continue };
            let mut src = &rep[..];
            let parse = |src: &mut &[u8]| -> Result<(Vec<u8>, Vec<u8>), QuorumNetError> {
                let l0 = take_u32(src)? as usize;
                let p0 = take(src, l0)?.to_vec();
                let l1 = take_u32(src)? as usize;
                let p1 = take(src, l1)?.to_vec();
                if !src.is_empty() {
                    return Err(protocol("trailing bytes in OP_PAIRWISE_SKETCH reply"));
                }
                Ok((p0, p1))
            };
            match parse(&mut src) {
                Ok(p) => parsed[i] = Some(p),
                Err(e) => pool.demote(i, OP_PAIRWISE_SKETCH, ShardFaultKind::Silent, e.to_string()),
            }
        }
        let refs: [Option<(&[u8], &[u8])>; 3] =
            std::array::from_fn(|i| parsed[i].as_ref().map(|(a, b)| (a.as_slice(), b.as_slice())));
        let out = match verify_and_combine_pairwise_sketch(lp, seeds, &vendors3, &refs) {
            Ok(sk) => Ok(sk),
            Err(QuorumError::SketchTamperDetected { seed_idx, edge }) => {
                let [(l, ls), (r, rs)] = sketch_seed_holders(seed_idx);
                let copy = |e: usize, slot: usize| {
                    let (a, b) = parsed[e].as_ref().expect("a disputed copy was received");
                    if slot == 0 { a.as_slice() } else { b.as_slice() }
                };
                let arb_idx = (0..3).find(|&e| e != l && e != r).expect("three enclaves");
                let mut arb_req = Zeroizing::new(Vec::with_capacity(40));
                arb_req.extend_from_slice(&lp.layer.to_le_bytes());
                arb_req.extend_from_slice(&seeds.seed_by_index(seed_idx));
                let tie = pool.exchange(OP_ARBITRATE_SKETCH, &[(arb_idx, arb_req.as_slice())], Hedge::All);
                match tie[arb_idx]
                    .as_ref()
                    .and_then(|tie| identify_lying_sketch_enclave(seed_idx, &vendors3, copy(l, ls), copy(r, rs), tie))
                {
                    Some((enclave_idx, vendor)) => {
                        pool.demote(
                            enclave_idx,
                            OP_PAIRWISE_SKETCH,
                            ShardFaultKind::Lied { share: seed_idx },
                            format!("sketch partial for seed {seed_idx} contradicts the arbiter"),
                        );
                        Err(QuorumNetError::LyingSketchEnclave { enclave_idx, vendor })
                    }
                    None => Err(QuorumNetError::Policy(QuorumError::SketchTamperDetected { seed_idx, edge })),
                }
            }
            Err(other) => Err(QuorumNetError::Policy(other)),
        };
        drop(pool);
        self.sync_counters();
        out
    }

    /// Pre-decrypt verification via `PairwiseAdditiveSketch` followed by attested shard unmasking.
    pub fn verify_and_decrypt_pairwise(
        &mut self,
        session: &QuorumSession,
        pending: StreamPending,
        lp: &StreamLayerParams,
        resp: &StreamResponse,
        mask: &StreamMaskPublic,
        sketch: &PairwiseAdditiveSketch,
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
            || stream_mask_digest(&lp.params, &lp.seed, lp.layer, &lp.w_digest, mask)
                != lp.mask_digest
        {
            return Err(QuorumNetError::Rejected("mask digest"));
        }
        for t in 0..rows {
            if !sketch.verify_row(
                lp,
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
                let phase = (d[(t * blocks + j / n) * n + j % n] + resp.b_star[t * lp.n_cols + j])
                    % Q_STREAM;
                let centered = if phase > Q_STREAM / 2 {
                    i128::from(phase) - i128::from(Q_STREAM)
                } else {
                    i128::from(phase)
                };
                out.push((centered + delta / 2).div_euclid(delta) as i64);
            }
        }
        Ok(out)
    }

    /// The same public checks as `StreamSession::verify_and_decrypt` (shape, mask digest, the
    /// direct relation on every row), then decryption with the correction assembled from the
    /// shards. No shard is asked anything about a response that fails.
    pub fn verify_and_decrypt(
        &mut self,
        session: &QuorumSession,
        pending: StreamPending,
        lp: &StreamLayerParams,
        resp: &StreamResponse,
        mask: &StreamMaskPublic,
        sketch: &DirectStreamSketch,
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
            if !sketch.verify_row(
                lp,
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
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::enclave_quorum::seeded_words;
    use crate::enclave_quorum::test_rig::Rig;
    use crate::http_node::STREAM_CRS;
    use crate::inference::{Ptq1MatrixWorker, StreamReinsPireServer};
    use dark_pouw::stream_reinspire::StreamReinsPireProfile;
    use tee_verify_core::verify_evidence;

    const REAL_NITRO: &[u8] = include_bytes!("../tests/data/nitro_attestation_doc.bin");
    const REAL_TDX: &[u8] = include_bytes!("../tests/data/tdx_v4_quote.bin");
    const VENDORS: [TeeVendor; 3] = [TeeVendor::AmdSevSnp, TeeVendor::IntelTdx, TeeVendor::AwsNitro];

    fn sources(rig: &Rig, measurement: [u8; 48]) -> Vec<Box<dyn EvidenceSource>> {
        VENDORS
            .iter()
            .map(|&v| Box::new(PkiEvidenceSource::new(v, rig.pki(v).clone(), measurement, unix_now()).unwrap()) as Box<dyn EvidenceSource>)
            .collect()
    }

    fn serve(sources: Vec<Box<dyn EvidenceSource>>) -> Vec<(ShardServer, ShardEndpoint)> {
        sources
            .into_iter()
            .map(|e| {
                let vendor = e.vendor();
                let server = ShardServer::start("127.0.0.1:0", ShardConfig { evidence: e }).unwrap();
                let endpoint = ShardEndpoint { vendor, addr: server.local_addr().to_string() };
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

    fn poly(seed: u8) -> Vec<u64> {
        let mut next = seeded_words(&[seed]);
        let mask = (1u64 << stream_q_bits()) - 1;
        (0..RING_N)
            .map(|_| loop {
                let v = next() & mask;
                if v < Q_STREAM {
                    break v;
                }
            })
            .collect()
    }

    fn policy(e: QuorumNetError) -> QuorumError {
        match e {
            QuorumNetError::Policy(q) => q,
            other => panic!("expected a policy error, got {other:?}"),
        }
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
        let mixed = Pki {
            root: rig.snp.root.clone(),
            int: rig.snp.int.clone(),
            leaf: rig.nitro.leaf.clone(),
            leaf_key: rig.nitro.leaf_key.clone(),
        };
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
    fn three_in_process_shards_attest_provision_and_unmask() {
        let rig = Rig::new();
        let servers = serve(sources(&rig, rig.binary));
        let endpoints: Vec<ShardEndpoint> = servers.iter().map(|(_, ep)| ep.clone()).collect();
        let mut client = QuorumClient::connect(&endpoints, &pins(&rig, rig.binary)).unwrap();
        assert_eq!(client.vendors, VENDORS.into_iter().collect());
        for (s, _) in &servers {
            let st = s.stats();
            assert!(st.bytes_after_hello.load(Ordering::Relaxed) > 0, "the KEX frame is counted");
            assert_eq!(st.sessions_provisioned.load(Ordering::Relaxed), 0);
        }
        let session = client.new_session(&StreamReinsPireProfile::Everyday80.params(), &STREAM_CRS, 2).unwrap();
        for (s, _) in &servers {
            assert_eq!(s.stats().sessions_provisioned.load(Ordering::Relaxed), 1, "every shard got its share");
        }
        let mask = StreamMaskPublic { a1: vec![poly(1)], a2: vec![poly(2)] };
        let d = client.unmask(&session, &[7; 32], &mask).unwrap();
        assert_eq!(d.len(), 2 * RING_N);
        assert!(d.iter().all(|&x| x < Q_STREAM));
        assert!(d.iter().any(|&x| x != 0));
        for (s, _) in &servers {
            assert_eq!(s.stats().unmasks_served.load(Ordering::Relaxed), 1);
        }
        assert_eq!(client.unmask_rounds, 1);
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

    #[test]
    fn bad_evidence_is_refused_before_any_byte_reaches_the_shards() {
        let expected = |fault: Fault, v: TeeVendor| match fault {
            Fault::UnpinnedRoot => {
                QuorumError::Evidence { vendor: v, reason: "chain does not end at a pinned root".into() }
            }
            Fault::StaleNonce => QuorumError::StaleNonce,
            Fault::WrongMeasurement => QuorumError::UnpinnedMeasurement,
        };
        for bad in VENDORS {
            for fault in [Fault::UnpinnedRoot, Fault::StaleNonce, Fault::WrongMeasurement] {
                let rig = Rig::new();
                let now = unix_now();
                let mut srcs = sources(&rig, rig.binary);
                let inner = match fault {
                    Fault::UnpinnedRoot => {
                        PkiEvidenceSource::new(bad, synthetic::vendor_pki(bad, "foreign"), rig.binary, now).unwrap()
                    }
                    _ => PkiEvidenceSource::new(bad, rig.pki(bad).clone(), rig.binary, now).unwrap(),
                };
                let i = VENDORS.iter().position(|&v| v == bad).unwrap();
                srcs[i] = Box::new(Faulted { inner, fault });
                let servers = serve(srcs);
                let endpoints: Vec<ShardEndpoint> = servers.iter().map(|(_, ep)| ep.clone()).collect();
                let err = QuorumClient::connect(&endpoints, &pins(&rig, rig.binary)).err().expect("the quorum must be refused");
                assert_eq!(policy(err), expected(fault, bad), "{bad:?} {fault:?}");
                for (s, ep) in &servers {
                    let st = s.stats();
                    assert_eq!(st.bytes_after_hello.load(Ordering::Relaxed), 0, "{bad:?} {fault:?}: a byte reached the {:?} shard after HELLO", ep.vendor);
                    assert_eq!(st.sessions_provisioned.load(Ordering::Relaxed), 0, "{bad:?} {fault:?}: a session was established with the {:?} shard", ep.vendor);
                    assert_eq!(st.unmasks_served.load(Ordering::Relaxed), 0);
                }
            }
        }
    }

    fn serve_faulted(
        rig: &Rig,
        faults: [ShardFault; 3],
        sketch_layers: &[(StreamLayerParams, IntWeight)],
    ) -> Vec<(ShardServer, ShardEndpoint)> {
        sources(rig, rig.binary)
            .into_iter()
            .zip(faults)
            .map(|(e, fault)| {
                let vendor = e.vendor();
                let server =
                    ShardServer::start_full("127.0.0.1:0", ShardConfig { evidence: e }, sketch_layers.to_vec(), fault)
                        .unwrap();
                let endpoint = ShardEndpoint { vendor, addr: server.local_addr().to_string() };
                (server, endpoint)
            })
            .collect()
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

    fn connect_faulted(rig: &Rig, servers: &[(ShardServer, ShardEndpoint)], deadline: Duration) -> QuorumClient {
        let endpoints: Vec<ShardEndpoint> = servers.iter().map(|(_, ep)| ep.clone()).collect();
        let mut client = QuorumClient::connect(&endpoints, &pins(rig, rig.binary)).unwrap();
        client.set_shard_deadline(deadline);
        client
    }

    /// Wall time of one quorum unmask of a fresh one-row session (`3` blocks).
    fn unmask_time(client: &mut QuorumClient) -> Duration {
        let session = client.new_session(&StreamParams::insecure_test(RING_N), &STREAM_CRS, 1).unwrap();
        let mask = StreamMaskPublic { a1: (1..4).map(poly).collect(), a2: (4..7).map(poly).collect() };
        let mut id = [0u8; 32];
        OsRng.fill_bytes(&mut id);
        let t = Instant::now();
        client.unmask(&session, &id, &mask).unwrap();
        t.elapsed()
    }

    fn fault_kinds(client: &QuorumClient) -> Vec<(usize, ShardFaultKind)> {
        client.shard_faults().iter().map(|r| (r.shard, r.kind)).collect()
    }

    #[test]
    fn two_of_three_quorum_decrypts_through_a_dead_or_lying_shard() {
        let rig = Rig::new();
        let l = real_layer();
        let deadline = Duration::from_secs(5);
        let none = [ShardFault::None; 3];

        let servers = serve_faulted(&rig, none, &[]);
        let mut client = connect_faulted(&rig, &servers, deadline);
        assert_eq!(quorum_round(&mut client, &l).unwrap(), l.expected);
        assert!(client.shard_faults().is_empty());
        let honest_down = client.bytes_down;
        let honest_unmask = unmask_time(&mut client);

        for dead in 0..3 {
            let mut f = none;
            f[dead] = ShardFault::Mute;
            let servers = serve_faulted(&rig, f, &[]);
            let mut client = connect_faulted(&rig, &servers, deadline);
            // The shard hangs on the first round after provisioning; the round does not wait for it.
            let first_unmask = unmask_time(&mut client);
            assert_eq!(fault_kinds(&client), vec![(dead, ShardFaultKind::Silent)]);
            assert_eq!(quorum_round(&mut client, &l).unwrap(), l.expected, "shard {dead} dead");
            let next_unmask = unmask_time(&mut client);
            eprintln!(
                "2-of-3 dead shard {dead}: unmask with all shards {honest_unmask:?}; first round with the hung shard \
                 {first_unmask:?} (deadline {deadline:?}); later rounds {next_unmask:?}"
            );
            assert!(first_unmask < deadline / 4, "hedging, not the deadline, ends the round: {first_unmask:?}");
            assert!(next_unmask < deadline / 4);
            assert_eq!(client.live_shards().iter().filter(|&&b| b).count(), 2);
        }

        for (liar, own, next) in [(0, true, false), (1, false, true), (2, true, true)] {
            {
                let mut f = none;
                f[liar] = ShardFault::CorruptShares { own, next };
                let servers = serve_faulted(&rig, f, &[]);
                let mut client = connect_faulted(&rig, &servers, deadline);
                let t = Instant::now();
                assert_eq!(quorum_round(&mut client, &l).unwrap(), l.expected, "liar {liar} ({own}, {next})");
                let ms = t.elapsed().as_millis();
                let faults = fault_kinds(&client);
                assert_eq!(faults.len(), 1, "{faults:?}");
                assert!(matches!(faults[0], (i, ShardFaultKind::Lied { .. }) if i == liar), "{faults:?}");
                assert_eq!(client.shard_faults()[0].vendor, VENDORS[liar]);
                assert_eq!(client.shard_faults()[0].op, OP_ENCRYPT_MASK, "caught on the first linear round");
                {
                    eprintln!(
                        "2-of-3 liar {liar}: round {ms} ms, bytes down {} vs honest {honest_down}",
                        client.bytes_down
                    );
                }
            }
        }

        // One shard down and one lying: the round fails, the liar is named, no wrong plaintext.
        for dead in 0..3 {
            let liar = (dead + 1) % 3;
            let mut f = none;
            f[dead] = ShardFault::Mute;
            f[liar] = ShardFault::CorruptShares { own: true, next: true };
            let servers = serve_faulted(&rig, f, &[]);
            let mut client = connect_faulted(&rig, &servers, deadline);
            let err = quorum_round(&mut client, &l).expect_err("two faults exceed 2-of-3");
            assert!(matches!(err, QuorumNetError::Policy(QuorumError::ShareUnavailable { .. })), "{err:?}");
            let faults = fault_kinds(&client);
            assert!(faults.contains(&(dead, ShardFaultKind::Silent)), "{faults:?}");
            assert!(faults.iter().any(|&(i, k)| i == liar && matches!(k, ShardFaultKind::Lied { .. })), "{faults:?}");
            assert!(faults.iter().all(|&(i, _)| i == dead || i == liar), "{faults:?}");
        }
    }

    #[test]
    fn pairwise_sketch_survives_a_dead_enclave_and_redraws_without_a_liar() {
        let rig = Rig::new();
        let l = real_layer();
        let lp = l.server.layer.public;
        let layers = vec![(lp, l.server.weight.clone())];
        let deadline = Duration::from_millis(400);
        for (bad, fault) in [(0, ShardFault::Crash), (1, ShardFault::CorruptSketchFirst)] {
            let mut f = [ShardFault::None; 3];
            f[bad] = fault;
            let servers = serve_faulted(&rig, f, &layers);
            let mut client = connect_faulted(&rig, &servers, deadline);
            let t = Instant::now();
            let sketch = client.request_pairwise_sketch(&lp).unwrap();
            eprintln!("pairwise sketch with {fault:?} at enclave {bad}: {:?}", t.elapsed());
            let faults = fault_kinds(&client);
            assert_eq!(faults.len(), 1, "{faults:?}");
            assert_eq!(faults[0].0, bad);
            let session = client.new_session(&StreamParams::insecure_test(RING_N), &STREAM_CRS, 1).unwrap();
            let (q, pending) = session.encrypt(&lp, &l.x).unwrap();
            let pre = l.server.prestage(session.upload()).unwrap();
            let (resp, _) = l.server.respond(&q, &pre).unwrap();
            let got = client
                .verify_and_decrypt_pairwise(&session, pending, &lp, &resp, &l.server.mask_public, &sketch)
                .unwrap();
            assert_eq!(got, l.expected, "{fault:?} at {bad}");
            assert!(!sketch.is_retired());
        }
    }
}
