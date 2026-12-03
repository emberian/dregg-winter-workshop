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
//! 1. `HELLO(nonce)` -> [`QuoteEnvelope`] plus the shard's fresh X25519 and ML-KEM-768 keys; the
//!    quoted `ephemeral_shard_pubkey` is the hash of both keys.
//! 2. The client verifies every quote against its pinned roots, binary allowlist and vendor floor
//!    ([`QuorumPolicy::verify_quorum`]) before it sends anything else to any shard.
//! 3. `KEX(x25519 pk, ML-KEM ciphertext)`. All later frames are ChaCha20-Poly1305 sealed under
//!    keys derived from both shared secrets and the transcript. The curve, KEM and AEAD are the
//!    verified `libcrux` implementations. Shares and correction parts never cross the wire in the
//!    clear: the sum of the parts together with `b*` would decrypt.
//! 4. `PROVISION`, `LOAD_MASK`, `UNMASK`, `DROP_SESSION`.
//!
//! The quote is signed by a key given to `shard-serve` (`--attestation-key`), which stands where a
//! per-vendor adapter over a native SEV-SNP / TDX / Nitro report would stand.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufReader, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread::{self, JoinHandle};
use std::time::Duration;

use dark_pouw::stream_reinspire::{
    pack_bits, unpack_bits, DirectStreamSketch, KskUpload, StreamLayerParams, StreamMaskPublic,
    StreamParams, StreamPending, StreamQuery, StreamResponse, StreamSession, Q_STREAM,
};
use dark_pouw::xof::Digest;
use ed25519_dalek::{Signer, SigningKey};
use rand_core::{OsRng, RngCore};
use sha2::{Digest as _, Sha256};
use thiserror::Error;
use zeroize::{Zeroize, Zeroizing};

use crate::binwire::DrgBinFrame;
use crate::enclave_quorum::{
    sha384, split_secret, tau_minus_one, QuorumError, QuorumPolicy, QuoteEnvelope, TeeVendor,
    RING_N,
};
use crate::inference::stream_mask_digest;
use crate::ntt_q;

pub const QUORUM_MAGIC: [u8; 8] = *b"DRGQRM01";
const KEM_BIND_DOMAIN: &[u8] = b"DRGQUORUM/KEM/v1";
const TRANSCRIPT_DOMAIN: &[u8] = b"DRGQUORUM/TRANSCRIPT/v1";

const OP_HELLO: u8 = 1;
const OP_KEX: u8 = 2;
const OP_PROVISION: u8 = 3;
const OP_LOAD_MASK: u8 = 4;
const OP_UNMASK: u8 = 5;
const OP_DROP_SESSION: u8 = 6;
const OP_REPLY: u8 = 0x80;
const OP_FAIL: u8 = 0xFF;

const MAX_ROWS: usize = 256;
const MAX_BLOCKS: usize = 16;
const MAX_MASKS: usize = 1024;
const MAX_SESSIONS: usize = 64;
const MAX_SHARD_CONNS: usize = 64;
const MLKEM_EK: usize = 1184;
const MLKEM_CT: usize = 1088;
const QUOTE_REPLY_LEN: usize = 1 + 48 + 32 + 32 + 64 + 32 + MLKEM_EK;

#[derive(Debug, Error)]
pub enum QuorumNetError {
    #[error("I/O: {0}")]
    Io(#[from] std::io::Error),
    #[error("quorum policy: {0}")]
    Policy(#[from] QuorumError),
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
    if bytes.len() != (count * 54).div_ceil(8) {
        return Err(protocol("wrong packed length"));
    }
    unpack_bits(bytes, 54, count)
        .filter(|v| v.iter().all(|&x| x < Q_STREAM))
        .ok_or_else(|| protocol("non-canonical residues"))
}

// ---------------------------------------------------------------------------------------------
// Shard daemon
// ---------------------------------------------------------------------------------------------

/// What one shard daemon needs. It takes no weights.
pub struct ShardConfig {
    pub vendor: TeeVendor,
    /// Signs this shard's quotes in the place of the vendor adapter.
    pub attestation_key: SigningKey,
    pub binary_sha384: [u8; 48],
}

/// SHA-384 of the running executable.
pub fn own_binary_sha384() -> Result<[u8; 48], QuorumNetError> {
    Ok(sha384(&std::fs::read(std::env::current_exe()?)?))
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

#[derive(Default)]
struct ShardConnState {
    masks: BTreeMap<[u8; 32], MaskNtt>,
    sessions: BTreeMap<u32, Vec<ShareNtt>>,
}

impl ShardConnState {
    fn handle(&mut self, op: u8, mut body: &[u8], served: &AtomicU64) -> Result<Vec<u8>, QuorumNetError> {
        match op {
            OP_PROVISION => {
                let id = take_u32(&mut body)?;
                let rows = take_u32(&mut body)? as usize;
                if rows == 0 || rows > MAX_ROWS || self.sessions.len() >= MAX_SESSIONS || self.sessions.contains_key(&id) {
                    return Err(protocol("bad PROVISION"));
                }
                let mut flat = Zeroizing::new(unpack_q(body, rows * RING_N)?);
                let shares = flat
                    .chunks_exact(RING_N)
                    .map(|sh| ShareNtt { s: ntt_q::transformed(sh), s_conj: ntt_q::transformed(&tau_minus_one(sh)) })
                    .collect();
                flat.zeroize();
                self.sessions.insert(id, shares);
                Ok(Vec::new())
            }
            OP_LOAD_MASK => {
                let mask_id: [u8; 32] = take(&mut body, 32)?.try_into().expect("32");
                let blocks = take_u32(&mut body)? as usize;
                if blocks == 0 || blocks > MAX_BLOCKS || self.masks.len() >= MAX_MASKS {
                    return Err(protocol("bad LOAD_MASK"));
                }
                let flat = unpack_q(body, 2 * blocks * RING_N)?;
                let part = |from: usize| (0..blocks).map(|b| ntt_q::transformed(&flat[(from + b) * RING_N..(from + b + 1) * RING_N])).collect();
                self.masks.insert(mask_id, MaskNtt { a1: part(0), a2: part(blocks) });
                Ok(Vec::new())
            }
            OP_UNMASK => {
                let id = take_u32(&mut body)?;
                let mask_id: [u8; 32] = take(&mut body, 32)?.try_into().expect("32");
                let shares = self.sessions.get(&id).ok_or_else(|| protocol("unknown session"))?;
                let mask = self.masks.get(&mask_id).ok_or_else(|| protocol("unknown mask"))?;
                let mut d = Vec::with_capacity(shares.len() * mask.a1.len() * RING_N);
                for sh in shares {
                    for (a1, a2) in mask.a1.iter().zip(&mask.a2) {
                        d.extend(ntt_q::dot2_inverse(a1, &sh.s, a2, &sh.s_conj));
                    }
                }
                served.fetch_add(1, Ordering::Relaxed);
                Ok(pack_bits(&d, 54))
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

fn serve_shard_connection(cfg: &ShardConfig, mut stream: TcpStream, served: &AtomicU64) -> Result<(), QuorumNetError> {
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
    let (x_sk, x_pk) = x25519_keypair();
    let kem = libcrux_ml_kem::mlkem768::generate_key_pair(random::<64>());
    let mut quote = QuoteEnvelope {
        vendor: cfg.vendor,
        verified_binary_sha384: cfg.binary_sha384,
        ephemeral_shard_pubkey: kem_binding(&x_pk, kem.pk()),
        nonce: hello.payload[..].try_into().expect("32"),
        vendor_signature: [0; 64],
    };
    quote.vendor_signature = cfg.attestation_key.sign(&quote.message()).to_bytes();
    let mut reply = Vec::with_capacity(QUOTE_REPLY_LEN);
    reply.push(quote.vendor as u8);
    reply.extend_from_slice(&quote.verified_binary_sha384);
    reply.extend_from_slice(&quote.ephemeral_shard_pubkey);
    reply.extend_from_slice(&quote.nonce);
    reply.extend_from_slice(&quote.vendor_signature);
    reply.extend_from_slice(&x_pk);
    reply.extend_from_slice(kem.pk());
    DrgBinFrame::response(hello.stream_id, OP_HELLO, 0, 0, reply.clone()).write_to(&mut writer)?;

    let Some(kex) = DrgBinFrame::read_from(&mut reader)? else {
        return Ok(()); // the client refused the quorum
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
    while let Some(frame) = DrgBinFrame::read_from(&mut reader)? {
        let body = rx.open(&frame)?;
        let out = match state.handle(frame.op, &body, served) {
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
    served: Arc<AtomicU64>,
    handle: Option<JoinHandle<()>>,
}

impl ShardServer {
    pub fn start(bind: &str, cfg: ShardConfig) -> Result<Self, QuorumNetError> {
        let listener = TcpListener::bind(bind)?;
        listener.set_nonblocking(true)?;
        let addr = listener.local_addr()?;
        let stop = Arc::new(AtomicBool::new(false));
        let served = Arc::new(AtomicU64::new(0));
        let (stop2, served2, cfg) = (stop.clone(), served.clone(), Arc::new(cfg));
        let active = Arc::new(AtomicUsize::new(0));
        let handle = thread::spawn(move || {
            while !stop2.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((stream, peer)) => {
                        if active.fetch_add(1, Ordering::SeqCst) >= MAX_SHARD_CONNS {
                            active.fetch_sub(1, Ordering::SeqCst);
                            continue;
                        }
                        let (cfg, active, served) = (cfg.clone(), active.clone(), served2.clone());
                        thread::spawn(move || {
                            if let Err(e) = serve_shard_connection(&cfg, stream, &served) {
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
        Ok(Self { addr, stop, served, handle: Some(handle) })
    }

    pub fn local_addr(&self) -> SocketAddr {
        self.addr
    }

    pub fn unmasks_served(&self) -> u64 {
        self.served.load(Ordering::Relaxed)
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

    fn receive(&mut self, id: u32, op: u8) -> Result<Zeroizing<Vec<u8>>, QuorumNetError> {
        let f = read_frame(&mut self.reader)?;
        let body = self.rx.open(&f)?;
        if f.op == OP_FAIL {
            return Err(QuorumNetError::Refused(format!("{:?}: {}", self.vendor, String::from_utf8_lossy(&body))));
        }
        if f.op != (op | OP_REPLY) || f.stream_id != id {
            return Err(protocol("reply does not match request"));
        }
        Ok(body)
    }
}

/// One `StreamReinsPIRe` session whose row secrets are shared across the quorum.
pub struct QuorumSession {
    id: u32,
    stream: StreamSession,
    params: StreamParams,
}

impl QuorumSession {
    pub fn upload(&self) -> &[KskUpload] {
        self.stream.upload()
    }

    pub fn rows(&self) -> usize {
        self.stream.rows()
    }

    pub fn encrypt(&self, lp: &StreamLayerParams, x: &[i8]) -> Result<(StreamQuery, StreamPending), QuorumNetError> {
        self.stream.encrypt(lp, x).map_err(|e| QuorumNetError::Stream(format!("{e:?}")))
    }

    /// Local secret-key decryptions performed by this process; the quorum path performs none.
    pub fn local_sk_reads(&self) -> u64 {
        self.stream.sk_reads()
    }
}

/// Where to reach one shard and which silicon it must prove.
#[derive(Clone, Debug)]
pub struct ShardEndpoint {
    pub vendor: TeeVendor,
    pub addr: String,
}

/// What the client pins.
#[derive(Clone, Debug)]
pub struct QuorumPins {
    pub vendor_roots: BTreeMap<TeeVendor, [u8; 32]>,
    pub allowed_binaries: BTreeSet<[u8; 48]>,
    pub min_distinct_vendors: usize,
}

pub struct QuorumClient {
    shards: Vec<ShardConn>,
    loaded: BTreeSet<[u8; 32]>,
    next_session: u32,
    next_id: u32,
    pub vendors: BTreeSet<TeeVendor>,
    pub unmask_rounds: u64,
    pub bytes_up: u64,
    pub bytes_down: u64,
}

impl QuorumClient {
    /// Attest every shard, check the quorum, and only then open the sealed channels.
    pub fn connect(endpoints: &[ShardEndpoint], pins: &QuorumPins) -> Result<Self, QuorumNetError> {
        let policy = QuorumPolicy {
            vendor_roots: pins.vendor_roots.clone(),
            allowed_binaries: pins.allowed_binaries.clone(),
            min_distinct_vendors: pins.min_distinct_vendors,
            session_nonce: random(),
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
            DrgBinFrame { stream_id: 0, op: OP_HELLO, flags: 0, matrix_idx: 0, payload: policy.session_nonce.to_vec() }
                .write_to(&mut writer)?;
            let reply = read_frame(&mut reader)?;
            if reply.op != (OP_HELLO | OP_REPLY) || reply.payload.len() != QUOTE_REPLY_LEN {
                return Err(protocol(format!("{}: malformed quote reply", ep.addr)));
            }
            let mut b = &reply.payload[..];
            let vendor = match take(&mut b, 1)?[0] {
                1 => TeeVendor::AmdSevSnp,
                2 => TeeVendor::IntelTdx,
                3 => TeeVendor::AwsNitro,
                _ => return Err(protocol("unknown vendor tag")),
            };
            let quote = QuoteEnvelope {
                vendor,
                verified_binary_sha384: take(&mut b, 48)?.try_into().expect("48"),
                ephemeral_shard_pubkey: take(&mut b, 32)?.try_into().expect("32"),
                nonce: take(&mut b, 32)?.try_into().expect("32"),
                vendor_signature: take(&mut b, 64)?.try_into().expect("64"),
            };
            let x_pk: [u8; 32] = take(&mut b, 32)?.try_into().expect("32");
            let ek: [u8; MLKEM_EK] = take(&mut b, MLKEM_EK)?.try_into().expect("ek");
            if vendor != ep.vendor {
                return Err(protocol(format!("{}: quoted {vendor:?}, expected {:?}", ep.addr, ep.vendor)));
            }
            if quote.ephemeral_shard_pubkey != kem_binding(&x_pk, &ek) {
                return Err(protocol(format!("{}: keys are not the quoted keys", ep.addr)));
            }
            quotes.push(quote);
            pending.push((vendor, reader, writer, x_pk, ek, reply.payload));
        }
        let vendors = policy.verify_quorum(&quotes)?;

        let mut shards = Vec::with_capacity(pending.len());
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
            DrgBinFrame { stream_id: 1, op: OP_KEX, flags: 0, matrix_idx: 0, payload: kex }.write_to(&mut writer)?;
            let mut conn = ShardConn { vendor, reader, writer, tx, rx };
            if *conn.receive(1, OP_KEX)? != b"ok" {
                return Err(protocol("key confirmation failed"));
            }
            shards.push(conn);
        }
        Ok(Self { shards, loaded: BTreeSet::new(), next_session: 1, next_id: 2, vendors, unmask_rounds: 0, bytes_up: 0, bytes_down: 0 })
    }

    pub fn shard_count(&self) -> usize {
        self.shards.len()
    }

    /// Send one request to every shard, then collect: the shards work concurrently.
    fn broadcast(&mut self, op: u8, bodies: &[&[u8]]) -> Result<Vec<Zeroizing<Vec<u8>>>, QuorumNetError> {
        let id = self.next_id;
        self.next_id += 1;
        for (sh, body) in self.shards.iter_mut().zip(bodies.iter().cycle()) {
            self.bytes_up += sh.send(id, op, body)? as u64;
        }
        let mut out = Vec::with_capacity(self.shards.len());
        let mut first_err = None;
        for sh in &mut self.shards {
            match sh.receive(id, op) {
                Ok(b) => {
                    self.bytes_down += b.len() as u64;
                    out.push(b);
                }
                Err(e) => first_err = first_err.or(Some(e)),
            }
        }
        match first_err {
            Some(e) => Err(e),
            None => Ok(out),
        }
    }

    /// Draw `rows` ternary row secrets from the OS, build the key-switch upload, and hand every
    /// shard its uniform share.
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
        let stream = StreamSession::from_secrets(params, crs, random(), secrets.clone())
            .map_err(|e| QuorumNetError::Stream(format!("{e:?}")))?;
        let id = self.next_session;
        self.next_session += 1;
        let n = self.shards.len();
        let mut flat: Vec<Zeroizing<Vec<u64>>> = (0..n).map(|_| Zeroizing::new(Vec::with_capacity(rows * RING_N))).collect();
        let mut word = || OsRng.next_u64();
        for mut s in secrets {
            for (f, mut share) in flat.iter_mut().zip(split_secret(&s, n, &mut word)?) {
                f.extend_from_slice(&share);
                share.zeroize();
            }
            s.zeroize();
        }
        let bodies: Vec<Zeroizing<Vec<u8>>> = flat
            .iter()
            .map(|f| {
                let mut b = Zeroizing::new(Vec::new());
                b.extend_from_slice(&id.to_le_bytes());
                b.extend_from_slice(&(rows as u32).to_le_bytes());
                b.extend_from_slice(&pack_bits(f, 54));
                b
            })
            .collect();
        let refs: Vec<&[u8]> = bodies.iter().map(|b| b.as_slice()).collect();
        self.broadcast(OP_PROVISION, &refs)?;
        Ok(QuorumSession { id, stream, params: *params })
    }

    pub fn close_session(&mut self, session: QuorumSession) -> Result<(), QuorumNetError> {
        self.broadcast(OP_DROP_SESSION, &[&session.id.to_le_bytes()])?;
        Ok(())
    }

    /// `d = sum_v d^(v)` for every row and block of one layer (`rows x blocks x N`).
    pub fn unmask(&mut self, session: &QuorumSession, mask_id: &[u8; 32], mask: &StreamMaskPublic) -> Result<Vec<u64>, QuorumNetError> {
        let blocks = mask.a1.len();
        if !self.loaded.contains(mask_id) {
            let mut flat = Vec::with_capacity(2 * blocks * RING_N);
            for p in mask.a1.iter().chain(&mask.a2) {
                flat.extend_from_slice(p);
            }
            let mut body = mask_id.to_vec();
            body.extend_from_slice(&(blocks as u32).to_le_bytes());
            body.extend_from_slice(&pack_bits(&flat, 54));
            self.broadcast(OP_LOAD_MASK, &[&body])?;
            self.loaded.insert(*mask_id);
        }
        let mut body = session.id.to_le_bytes().to_vec();
        body.extend_from_slice(mask_id);
        let parts = self.broadcast(OP_UNMASK, &[&body])?;
        let count = session.rows() * blocks * RING_N;
        let mut acc = vec![0u64; count];
        for part in &parts {
            for (a, x) in acc.iter_mut().zip(unpack_q(part, count)?) {
                let s = *a + x;
                *a = if s >= Q_STREAM { s - Q_STREAM } else { s };
            }
        }
        self.unmask_rounds += 1;
        Ok(acc)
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
