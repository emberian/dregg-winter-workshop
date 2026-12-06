//! Authenticated, encrypted strip workers over TCP (`DRGWKR03`) and 3-relay HORNET onion
//! droplet transport (`OnionWorkerPool` / `OnionDropletTransport` over `dregg-onion::conveyor::LiveTcpConveyor`).
//!
//! ## Direct Pinned AEAD Worker Pool (`TcpStripPool` / `WorkerPool`)
//! A `dragon_worker` process holds only its own coded strips, answers `q C_task` for incoming
//! droplet queries and signs every answer with its own static Ed25519 key. [`TcpStripPool`]
//! (aliased as [`WorkerPool`]) is the client side: it implements [`StripDevice`] and
//! [`FleetProvider`], fans each droplet out over persistent `TCP_NODELAY` sockets and stops
//! waiting on stragglers at a per-droplet deadline (or shortly after it already holds enough
//! answers to decode), so a dead or hung process never stalls ignition.
//!
//! **Authentication & Confidentiality (`DRGWKR03`):**
//! - Production callers MUST connect via [`TcpStripPool::connect_pinned`] with a pre-pinned
//!   roster of worker Ed25519 [`VerifyingKey`]s. Unpinned discovery is gated behind the explicit
//!   development-only [`TcpStripPool::connect_unpinned_dev`] helper.
//! - Every TCP connection begins with an **Ed25519-authenticated ephemeral X25519 handshake**:
//!   1. Client sends `CLIENT_HELLO(client_x25519_pk, client_nonce)`.
//!   2. Worker replies with `SERVER_HELLO(task, worker_vk, server_x25519_pk, server_nonce, sig)`,
//!      where `sig` is the worker's Ed25519 signature over the domain-separated handshake transcript.
//!   3. Client verifies `worker_vk == pinned_vk` (failing closed on mismatch), strictly verifies
//!      `sig`, verifies X25519 `was_contributory()`, and derives directional `ChaCha20Poly1305`
//!      keys and base IVs bound to the `BLAKE3` transcript hash.
//! - **ALL** post-handshake frames (`LOAD`, `LOADED`, `QUERY`, `ANSWER`, `ERROR`) travel inside
//!   `AEAD_FRAME` ciphertexts whose 96-bit nonce XORs a strictly monotonic per-direction `u64`
//!   frame counter into the directional base IV, and whose 41-byte AAD binds
//!   `direction || counter || transcript_hash`. Any passive eavesdropper sees only ciphertext;
//!   any active MITM key substitution or frame modification fails closed immediately.
//!
//! ## 3-Relay HORNET Onion Droplet Conveyor (`OnionWorkerPool` / `OnionDropletTransport`)
//! Even with per-worker AEAD, a passive observer on a direct client uplink observes packet
//! destinations and per-cluster counts across `> T` droplets. [`OnionWorkerPool`] encapsulates
//! every droplet `QUERY` together with an embedded `332 B` `SURB-AHDR` return envelope inside
//! fixed-size `dregg-onion` [`CellClass`] frames routed through a live 3-relay
//! [`LiveTcpConveyor`] (`R_1 -> R_2 shuffle+cover -> R_3 -> Worker` and `SURB` return).
//! Every uplink tick sends a strictly constant cohort of `batch_size` identical-size HORNET
//! forward packets (padding unused slots with real 3-hop cover cells) and receives a strictly
//! constant cohort of `batch_size` identical-size `SURB-AHDR` backward packets, eliminating
//! uplink destination and droplet-count leakage.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream, ToSocketAddrs};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc::{sync_channel, Receiver, RecvTimeoutError, SyncSender};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use chacha20poly1305::aead::{Aead, KeyInit, Payload};
use chacha20poly1305::{ChaCha20Poly1305, Nonce};
use dragons_breath_core::column_fountain::{strip_digest, ColumnFountain, SignedResponse};
use dragons_breath_core::field::{fadd, Mat, Xof};
use dragons_breath_core::grid::{FleetProvider, StripDevice};
use dregg_onion::conveyor::{
    pack_cover_cell, pack_data_cell, seal_reply_cell, unpack_cell, unpack_reply_cell, CellClass,
    CohortSize, ConveyorFaults, LiveTcpConveyor, TcpConveyorClient,
};
use dregg_onion::hornet::{
    ClientCircuit, ForwardPacket, RelayNode, SurbEnvelope, SurbState, SURB_ENVELOPE_LEN,
};
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use x25519_dalek::{PublicKey as X25519PublicKey, StaticSecret};

/// Wire protocol magic (`DRGWKR03`: Ed25519-authenticated ephemeral X25519 + ChaCha20Poly1305 AEAD).
pub const MAGIC: &[u8; 8] = b"DRGWKR03";
/// Maximum wire frame payload size (`16 MiB`), bounding per-frame memory allocation.
pub const MAX_FRAME: usize = 16 * 1024 * 1024;
/// Incremental read chunk size so a hostile peer advertising `len <= MAX_FRAME` cannot force an
/// upfront allocation before payload bytes actually arrive.
const READ_CHUNK: usize = 64 * 1024;
/// Handshake timeout on worker connections to prevent slow-loris stalls.
const HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(5);

// Outer handshake & encrypted frame kinds
const CLIENT_HELLO: u8 = 10;
const SERVER_HELLO: u8 = 11;
const AEAD_FRAME: u8 = 12;

// Inner authenticated-plaintext message kinds (carried ONLY inside `AEAD_FRAME`)
const LOAD: u8 = 2;
const LOADED: u8 = 3;
const QUERY: u8 = 4;
const ANSWER: u8 = 5;
const ERROR: u8 = 6;

// Directional AAD / KDF tags
const DIR_C2W: u8 = 0x01;
const DIR_W2C: u8 = 0x02;

// Inner onion droplet cell kinds
const ONION_QUERY: u8 = 1;
const ONION_ANSWER: u8 = 2;

/// Production alias for [`TcpStripPool`].
pub type WorkerPool = TcpStripPool;
/// Alias for [`OnionWorkerPool`].
pub type OnionDropletPool = OnionWorkerPool;
/// Alias for [`OnionWorkerPool`].
pub type OnionDropletTransport = OnionWorkerPool;

fn bad(msg: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, msg.to_string())
}

fn os_random_32() -> io::Result<[u8; 32]> {
    let mut b = [0u8; 32];
    getrandom::getrandom(&mut b).map_err(|e| io::Error::new(io::ErrorKind::Other, e.to_string()))?;
    Ok(b)
}

/// Encode an Ed25519 [`VerifyingKey`] as 64 lowercase hexadecimal characters.
pub fn encode_verifying_key_hex(vk: &VerifyingKey) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in vk.as_bytes() {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// Decode a 64-hex-character Ed25519 [`VerifyingKey`].
pub fn decode_verifying_key_hex(hex_str: &str) -> Result<VerifyingKey, String> {
    let s = hex_str.trim();
    if s.len() != 64 {
        return Err(format!("verifying key hex must be 64 chars, got {}", s.len()));
    }
    let mut bytes = [0u8; 32];
    let raw = s.as_bytes();
    let nibble = |c: u8| -> Result<u8, String> {
        match c {
            b'0'..=b'9' => Ok(c - b'0'),
            b'a'..=b'f' => Ok(c - b'a' + 10),
            b'A'..=b'F' => Ok(c - b'A' + 10),
            _ => Err(format!("invalid hex byte 0x{c:02x}")),
        }
    };
    for i in 0..32 {
        bytes[i] = (nibble(raw[2 * i])? << 4) | nibble(raw[2 * i + 1])?;
    }
    VerifyingKey::from_bytes(&bytes).map_err(|e| format!("invalid Ed25519 verifying key: {e}"))
}

/// Parse a CLI pinned worker endpoint specification `"HOST:PORT@<64-hex-verifying-key>"`.
pub fn parse_pinned_endpoint(spec: &str) -> Result<(String, VerifyingKey), String> {
    let (addr, pk_hex) = spec
        .rsplit_once('@')
        .ok_or_else(|| format!("expected pinned worker spec HOST:PORT@<64-hex-vk>, got {spec:?}"))?;
    if addr.is_empty() {
        return Err("empty worker address before '@'".into());
    }
    let vk = decode_verifying_key_hex(pk_hex)?;
    Ok((addr.to_string(), vk))
}

fn write_frame(w: &mut impl Write, kind: u8, payload: &[u8]) -> io::Result<()> {
    if payload.len() > MAX_FRAME {
        return Err(bad("frame too large"));
    }
    let mut buf = Vec::with_capacity(13 + payload.len());
    buf.extend_from_slice(MAGIC);
    buf.push(kind);
    buf.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    buf.extend_from_slice(payload);
    w.write_all(&buf)
}

fn read_frame(r: &mut impl Read) -> io::Result<(u8, Vec<u8>)> {
    let mut head = [0u8; 13];
    r.read_exact(&mut head)?;
    if &head[..8] != MAGIC {
        return Err(bad("bad magic"));
    }
    let len = u32::from_le_bytes(head[9..13].try_into().unwrap()) as usize;
    if len > MAX_FRAME {
        return Err(bad("frame too large"));
    }
    let mut payload = Vec::with_capacity(len.min(READ_CHUNK));
    let mut remaining = len;
    let mut buf = [0u8; READ_CHUNK];
    while remaining > 0 {
        let want = remaining.min(READ_CHUNK);
        let got = r.read(&mut buf[..want])?;
        if got == 0 {
            return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "truncated frame"));
        }
        payload.extend_from_slice(&buf[..got]);
        remaining -= got;
    }
    Ok((head[8], payload))
}

// ---------------------------------------------------------------------------------------------
// Ed25519-Authenticated Ephemeral X25519 Handshake & Directional ChaCha20Poly1305 Frame AEAD
// ---------------------------------------------------------------------------------------------

fn handshake_sign_msg(
    task: u32,
    worker_vk: &VerifyingKey,
    client_xpk: &[u8; 32],
    client_nonce: &[u8; 32],
    server_xpk: &[u8; 32],
    server_nonce: &[u8; 32],
) -> Vec<u8> {
    let mut msg = Vec::with_capacity(34 + 4 + 32 * 5);
    msg.extend_from_slice(b"dragons-breath/worker-handshake/v3");
    msg.extend_from_slice(&task.to_le_bytes());
    msg.extend_from_slice(worker_vk.as_bytes());
    msg.extend_from_slice(client_xpk);
    msg.extend_from_slice(client_nonce);
    msg.extend_from_slice(server_xpk);
    msg.extend_from_slice(server_nonce);
    msg
}

fn handshake_transcript_hash(
    task: u32,
    worker_vk: &VerifyingKey,
    client_xpk: &[u8; 32],
    client_nonce: &[u8; 32],
    server_xpk: &[u8; 32],
    server_nonce: &[u8; 32],
    sig: &[u8; 64],
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"dragons-breath/worker-transcript/v3");
    h.update(&task.to_le_bytes());
    h.update(worker_vk.as_bytes());
    h.update(client_xpk);
    h.update(client_nonce);
    h.update(server_xpk);
    h.update(server_nonce);
    h.update(sig);
    *h.finalize().as_bytes()
}

fn derive_dir_aead(shared: &[u8; 32], transcript: &[u8; 32], dir: u8) -> (ChaCha20Poly1305, [u8; 12]) {
    let mut hk = blake3::Hasher::new();
    hk.update(b"dragons-breath/worker-aead/key/v3");
    hk.update(&[dir]);
    hk.update(shared);
    hk.update(transcript);
    let key = hk.finalize();

    let mut hiv = blake3::Hasher::new();
    hiv.update(b"dragons-breath/worker-aead/iv/v3");
    hiv.update(&[dir]);
    hiv.update(shared);
    hiv.update(transcript);
    let iv_full = hiv.finalize();
    let mut base_iv = [0u8; 12];
    base_iv.copy_from_slice(&iv_full.as_bytes()[..12]);

    (ChaCha20Poly1305::new(key.as_bytes().into()), base_iv)
}

#[inline]
fn frame_nonce(base_iv: &[u8; 12], counter: u64) -> Nonce {
    let mut n = *base_iv;
    let c = counter.to_le_bytes();
    for i in 0..8 {
        n[4 + i] ^= c[i];
    }
    *Nonce::from_slice(&n)
}

#[inline]
fn frame_aad(dir: u8, counter: u64, transcript: &[u8; 32]) -> [u8; 41] {
    let mut aad = [0u8; 41];
    aad[0] = dir;
    aad[1..9].copy_from_slice(&counter.to_le_bytes());
    aad[9..41].copy_from_slice(transcript);
    aad
}

struct AeadSealer {
    cipher: ChaCha20Poly1305,
    base_iv: [u8; 12],
    transcript: [u8; 32],
    dir: u8,
    counter: u64,
}

impl AeadSealer {
    fn write_encrypted(&mut self, w: &mut impl Write, inner_kind: u8, inner_payload: &[u8]) -> io::Result<()> {
        if self.counter == u64::MAX {
            return Err(bad("AEAD send frame counter exhausted"));
        }
        let plain_len = 1usize
            .checked_add(inner_payload.len())
            .ok_or_else(|| bad("frame length overflow"))?;
        if plain_len + 16 > MAX_FRAME {
            return Err(bad("frame too large"));
        }
        let mut pt = Vec::with_capacity(plain_len);
        pt.push(inner_kind);
        pt.extend_from_slice(inner_payload);

        let nonce = frame_nonce(&self.base_iv, self.counter);
        let aad = frame_aad(self.dir, self.counter, &self.transcript);
        let ct = self
            .cipher
            .encrypt(&nonce, Payload { msg: &pt, aad: &aad })
            .map_err(|_| bad("AEAD encrypt failed"))?;
        self.counter += 1;
        write_frame(w, AEAD_FRAME, &ct)
    }
}

struct AeadOpener {
    cipher: ChaCha20Poly1305,
    base_iv: [u8; 12],
    transcript: [u8; 32],
    dir: u8,
    counter: u64,
}

impl AeadOpener {
    fn read_encrypted(&mut self, r: &mut impl Read) -> io::Result<(u8, Vec<u8>)> {
        if self.counter == u64::MAX {
            return Err(bad("AEAD recv frame counter exhausted"));
        }
        let (outer_kind, ct) = read_frame(r)?;
        if outer_kind != AEAD_FRAME {
            return Err(bad("expected encrypted AEAD_FRAME after handshake"));
        }
        let nonce = frame_nonce(&self.base_iv, self.counter);
        let aad = frame_aad(self.dir, self.counter, &self.transcript);
        let pt = self
            .cipher
            .decrypt(&nonce, Payload { msg: &ct, aad: &aad })
            .map_err(|_| bad("AEAD frame authentication failed"))?;
        self.counter += 1;
        if pt.is_empty() {
            return Err(bad("empty decrypted AEAD frame"));
        }
        Ok((pt[0], pt[1..].to_vec()))
    }
}

fn server_handshake(
    s: &mut TcpStream,
    cfg: &WorkerConfig,
) -> io::Result<(AeadOpener, AeadSealer)> {
    s.set_read_timeout(Some(HANDSHAKE_TIMEOUT))?;
    s.set_write_timeout(Some(HANDSHAKE_TIMEOUT))?;
    let (kind, payload) = read_frame(s)?;
    if kind != CLIENT_HELLO || payload.len() != 64 {
        return Err(bad("expected 64-byte CLIENT_HELLO"));
    }
    let mut r = Rd(&payload);
    let client_xpk = r.arr::<32>()?;
    let client_nonce = r.arr::<32>()?;

    let server_xsk = StaticSecret::from(os_random_32()?);
    let server_xpk = X25519PublicKey::from(&server_xsk).to_bytes();
    let server_nonce = os_random_32()?;

    let shared = server_xsk.diffie_hellman(&X25519PublicKey::from(client_xpk));
    if !shared.was_contributory() {
        return Err(bad("non-contributory client X25519 key"));
    }

    let worker_vk = cfg.key.verifying_key();
    let sign_msg = handshake_sign_msg(
        cfg.task,
        &worker_vk,
        &client_xpk,
        &client_nonce,
        &server_xpk,
        &server_nonce,
    );
    let sig = cfg.key.sign(&sign_msg).to_bytes();

    let mut hello = Vec::with_capacity(4 + 32 * 3 + 64);
    hello.extend_from_slice(&cfg.task.to_le_bytes());
    hello.extend_from_slice(worker_vk.as_bytes());
    hello.extend_from_slice(&server_xpk);
    hello.extend_from_slice(&server_nonce);
    hello.extend_from_slice(&sig);
    write_frame(s, SERVER_HELLO, &hello)?;

    let transcript = handshake_transcript_hash(
        cfg.task,
        &worker_vk,
        &client_xpk,
        &client_nonce,
        &server_xpk,
        &server_nonce,
        &sig,
    );
    let (c2w_cipher, c2w_iv) = derive_dir_aead(shared.as_bytes(), &transcript, DIR_C2W);
    let (w2c_cipher, w2c_iv) = derive_dir_aead(shared.as_bytes(), &transcript, DIR_W2C);

    s.set_read_timeout(None)?;
    s.set_write_timeout(None)?;

    Ok((
        AeadOpener { cipher: c2w_cipher, base_iv: c2w_iv, transcript, dir: DIR_C2W, counter: 0 },
        AeadSealer { cipher: w2c_cipher, base_iv: w2c_iv, transcript, dir: DIR_W2C, counter: 0 },
    ))
}

fn client_handshake(
    s: &mut TcpStream,
    expected_vk: Option<&VerifyingKey>,
) -> io::Result<(u32, VerifyingKey, AeadSealer, AeadOpener)> {
    let client_xsk = StaticSecret::from(os_random_32()?);
    let client_xpk = X25519PublicKey::from(&client_xsk).to_bytes();
    let client_nonce = os_random_32()?;

    let mut chello = Vec::with_capacity(64);
    chello.extend_from_slice(&client_xpk);
    chello.extend_from_slice(&client_nonce);
    write_frame(s, CLIENT_HELLO, &chello)?;

    let (kind, payload) = read_frame(s)?;
    if kind != SERVER_HELLO || payload.len() != 164 {
        return Err(bad("expected 164-byte SERVER_HELLO"));
    }
    let mut r = Rd(&payload);
    let task = r.u32()?;
    let announced_vk =
        VerifyingKey::from_bytes(&r.arr::<32>()?).map_err(|_| bad("bad worker verifying key"))?;
    let server_xpk = r.arr::<32>()?;
    let server_nonce = r.arr::<32>()?;
    let sig_bytes = r.arr::<64>()?;

    if let Some(pinned) = expected_vk {
        if announced_vk != *pinned {
            return Err(io::Error::new(
                io::ErrorKind::PermissionDenied,
                "worker verifying key does not match pinned roster",
            ));
        }
    }

    let sig = Signature::from_slice(&sig_bytes).map_err(|_| bad("malformed handshake signature"))?;
    let sign_msg = handshake_sign_msg(
        task,
        &announced_vk,
        &client_xpk,
        &client_nonce,
        &server_xpk,
        &server_nonce,
    );
    announced_vk
        .verify_strict(&sign_msg, &sig)
        .map_err(|_| io::Error::new(io::ErrorKind::PermissionDenied, "invalid worker handshake signature"))?;

    let shared = client_xsk.diffie_hellman(&X25519PublicKey::from(server_xpk));
    if !shared.was_contributory() {
        return Err(bad("non-contributory server X25519 key"));
    }

    let transcript = handshake_transcript_hash(
        task,
        &announced_vk,
        &client_xpk,
        &client_nonce,
        &server_xpk,
        &server_nonce,
        &sig_bytes,
    );
    let (c2w_cipher, c2w_iv) = derive_dir_aead(shared.as_bytes(), &transcript, DIR_C2W);
    let (w2c_cipher, w2c_iv) = derive_dir_aead(shared.as_bytes(), &transcript, DIR_W2C);

    Ok((
        task,
        announced_vk,
        AeadSealer { cipher: c2w_cipher, base_iv: c2w_iv, transcript, dir: DIR_C2W, counter: 0 },
        AeadOpener { cipher: w2c_cipher, base_iv: w2c_iv, transcript, dir: DIR_W2C, counter: 0 },
    ))
}

/// Cursor over a payload.
struct Rd<'a>(&'a [u8]);

impl<'a> Rd<'a> {
    fn take(&mut self, n: usize) -> io::Result<&'a [u8]> {
        if self.0.len() < n {
            return Err(bad("short payload"));
        }
        let (a, b) = self.0.split_at(n);
        self.0 = b;
        Ok(a)
    }
    fn u8(&mut self) -> io::Result<u8> {
        Ok(self.take(1)?[0])
    }
    fn u32(&mut self) -> io::Result<u32> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }
    fn u64(&mut self) -> io::Result<u64> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    fn arr<const N: usize>(&mut self) -> io::Result<[u8; N]> {
        Ok(self.take(N)?.try_into().unwrap())
    }
    /// `rows u32, cols u32, values`, rejecting entries outside the field.
    fn mat(&mut self) -> io::Result<Mat> {
        let (r, c) = (self.u32()? as usize, self.u32()? as usize);
        let n = r.checked_mul(c).ok_or_else(|| bad("shape overflow"))?;
        let raw = self.take(n.checked_mul(4).ok_or_else(|| bad("shape overflow"))?)?;
        let d: Vec<u32> = raw
            .chunks_exact(4)
            .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
            .collect();
        if d.iter().any(|&v| v >= dragons_breath_core::field::P) {
            return Err(bad("value outside the field"));
        }
        Ok(Mat::from_vec(r, c, d))
    }
}

fn put_mat(out: &mut Vec<u8>, m: &Mat) {
    out.extend_from_slice(&(m.r as u32).to_le_bytes());
    out.extend_from_slice(&(m.c as u32).to_le_bytes());
    for v in &m.d {
        out.extend_from_slice(&v.to_le_bytes());
    }
}

fn encode_answer(a: &SignedResponse) -> Vec<u8> {
    let mut out = Vec::with_capacity(a.bytes());
    out.extend_from_slice(&a.task.to_le_bytes());
    out.extend_from_slice(&a.context);
    out.extend_from_slice(&a.strip_digest);
    out.extend_from_slice(&a.rows.to_le_bytes());
    out.extend_from_slice(&a.cols.to_le_bytes());
    for v in &a.values {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out.extend_from_slice(&a.signature);
    out
}

fn decode_answer(payload: &[u8]) -> io::Result<SignedResponse> {
    let mut r = Rd(payload);
    let task = r.u32()?;
    let context = r.arr::<32>()?;
    let strip_digest = r.arr::<32>()?;
    let (rows, cols) = (r.u32()?, r.u32()?);
    let n = (rows as usize)
        .checked_mul(cols as usize)
        .ok_or_else(|| bad("shape overflow"))?;
    let raw = r.take(n.checked_mul(4).ok_or_else(|| bad("shape overflow"))?)?;
    let values = raw
        .chunks_exact(4)
        .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
        .collect();
    let signature = r.arr::<64>()?;
    Ok(SignedResponse { task, context, strip_digest, rows, cols, values, signature })
}

// ---------------------------------------------------------------------------------------------
// Worker
// ---------------------------------------------------------------------------------------------

/// What one worker process is and how it misbehaves (for adversarial tests).
#[derive(Clone, Debug)]
pub struct WorkerConfig {
    pub task: u32,
    pub key: SigningKey,
    /// Probability of staying silent on a query.
    pub drop_prob: f64,
    /// Probability of signing a corrupted answer.
    pub corrupt_prob: f64,
    /// Sleep before every answer.
    pub delay: Duration,
}

type Strips = Arc<Mutex<BTreeMap<u64, (Arc<Mat>, [u8; 32])>>>;

fn serve_conn(mut s: TcpStream, cfg: WorkerConfig, strips: Strips, conn_id: u64) -> io::Result<()> {
    s.set_nodelay(true)?;
    let (mut opener, mut sealer) = server_handshake(&mut s, &cfg)?;
    let mut rng = Xof::new(&[b"dragon-worker/faults", &cfg.key.to_bytes(), &conn_id.to_le_bytes()]);
    let mut reader = BufReader::new(s.try_clone()?);
    loop {
        let (kind, payload) = opener.read_encrypted(&mut reader)?;
        let mut r = Rd(&payload);
        match kind {
            LOAD => {
                let key = r.u64()?;
                let strip = r.mat()?;
                let digest = strip_digest(&strip);
                let mut map = strips.lock().unwrap();
                match map.get(&key) {
                    Some((_, existing)) if *existing == digest => {
                        drop(map);
                        sealer.write_encrypted(&mut s, LOADED, &key.to_le_bytes())?;
                    }
                    Some(_) => {
                        // Immutable write-once key binding: refuse overwriting an existing strip key!
                        drop(map);
                        let mut err = [0u8; 32].to_vec();
                        err[..8].copy_from_slice(&key.to_le_bytes());
                        err.extend_from_slice(b"strip key already bound to a different digest");
                        sealer.write_encrypted(&mut s, ERROR, &err)?;
                    }
                    None => {
                        map.insert(key, (Arc::new(strip), digest));
                        drop(map);
                        sealer.write_encrypted(&mut s, LOADED, &key.to_le_bytes())?;
                    }
                }
            }
            QUERY => {
                let key = r.u64()?;
                let context = r.arr::<32>()?;
                let q = r.mat()?;
                let entry = strips.lock().unwrap().get(&key).cloned();
                let reply_err = |sealer: &mut AeadSealer, s: &mut TcpStream, msg: &str| {
                    let mut p = context.to_vec();
                    p.extend_from_slice(msg.as_bytes());
                    sealer.write_encrypted(s, ERROR, &p)
                };
                let Some((strip, digest)) = entry else {
                    reply_err(&mut sealer, &mut s, "unknown strip key")?;
                    continue;
                };
                if q.c != strip.r {
                    reply_err(&mut sealer, &mut s, "query width does not match the strip")?;
                    continue;
                }
                if rng.unit_f64() < cfg.drop_prob {
                    continue;
                }
                if !cfg.delay.is_zero() {
                    std::thread::sleep(cfg.delay);
                }
                let mut answer = ColumnFountain::respond(&strip, &q);
                if rng.unit_f64() < cfg.corrupt_prob {
                    for v in answer.d.iter_mut() {
                        *v = fadd(*v, rng.m31_nonzero());
                    }
                }
                let signed = SignedResponse::sign(cfg.task, context, digest, &answer, &cfg.key);
                sealer.write_encrypted(&mut s, ANSWER, &encode_answer(&signed))?;
            }
            _ => return Err(bad("unexpected frame kind")),
        }
    }
}

/// Accept connections forever, one thread each. All connections share the worker's strips.
pub fn serve(listener: TcpListener, cfg: WorkerConfig) -> io::Result<()> {
    let strips: Strips = Arc::new(Mutex::new(BTreeMap::new()));
    for (conn_id, conn) in listener.incoming().enumerate() {
        let s = conn?;
        let (cfg, strips) = (cfg.clone(), strips.clone());
        std::thread::spawn(move || {
            let _ = serve_conn(s, cfg, strips, conn_id as u64);
        });
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Client pool (Pinned Ed25519 + Ephemeral X25519 + ChaCha20Poly1305 AEAD)
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct PoolOptions {
    /// Longest a droplet waits for answers.
    pub deadline: Duration,
    /// Once a droplet has `quorum` answers, how much longer to wait for the rest.
    pub grace: Duration,
    /// Longest to wait for strip-load acknowledgements.
    pub load_timeout: Duration,
    pub connect_timeout: Duration,
}

impl Default for PoolOptions {
    fn default() -> Self {
        PoolOptions {
            deadline: Duration::from_secs(10),
            grace: Duration::from_millis(40),
            load_timeout: Duration::from_secs(60),
            connect_timeout: Duration::from_secs(5),
        }
    }
}

enum Event {
    Frame { task: u32, kind: u8, payload: Vec<u8> },
    Closed { task: u32 },
}

struct EncryptedWriter {
    stream: TcpStream,
    sealer: AeadSealer,
}

struct Conn {
    writer: Mutex<EncryptedWriter>,
    ctl: TcpStream,
    alive: AtomicBool,
    key: VerifyingKey,
}

struct Inner {
    conns: Vec<Conn>,
    rx: Mutex<Receiver<Event>>,
    loaded: Mutex<BTreeSet<u64>>,
    faulty: Mutex<BTreeSet<u32>>,
    /// Workers that had not answered when the previous droplet was released. Once a quorum is in, the
    /// pool does not wait out the grace period for them again.
    suspects: Mutex<BTreeSet<u32>>,
    aead_auth_failures: Arc<AtomicU64>,
    opts: PoolOptions,
}

impl Drop for Inner {
    fn drop(&mut self) {
        for c in &self.conns {
            let _ = c.ctl.shutdown(std::net::Shutdown::Both);
        }
    }
}

/// Counters for one pool, summed over all droplets.
#[derive(Clone, Debug, Default)]
pub struct PoolStats {
    pub droplets: usize,
    pub answers: usize,
    /// Droplets that ended at the deadline rather than with all answers or a quorum plus grace.
    pub deadline_hits: usize,
}

/// A fleet of `dragon_worker` processes as one [`StripDevice`]. Every TCP link uses an
/// Ed25519-authenticated ephemeral X25519 handshake and directional `ChaCha20Poly1305` frame AEAD.
/// Cloning shares the connections; a clone made by [`FleetProvider::open`] addresses one weight key.
#[derive(Clone)]
pub struct TcpStripPool {
    inner: Arc<Inner>,
    key: u64,
    stats: Arc<Mutex<PoolStats>>,
}

impl TcpStripPool {
    /// Production entry point: connect to every worker endpoint and enforce its pre-pinned Ed25519
    /// [`VerifyingKey`], performing an Ed25519-authenticated ephemeral X25519 handshake and
    /// upgrading every socket to directional `ChaCha20Poly1305` frame AEAD.
    ///
    /// Fails closed if any worker presents a mismatched verifying key, an invalid handshake
    /// signature, a non-contributory X25519 key, duplicate tasks, or tasks other than `0..len`.
    pub fn connect_pinned<A: ToSocketAddrs>(
        endpoints: &[(A, VerifyingKey)],
        opts: PoolOptions,
    ) -> io::Result<Self> {
        let mut specs = Vec::with_capacity(endpoints.len());
        for (addr, vk) in endpoints {
            specs.push((addr, Some(*vk)));
        }
        Self::connect_impl(&specs, opts)
    }

    /// Development / test-only helper that connects without a pre-pinned verifying key roster
    /// (TOFU key acceptance during the ephemeral X25519 + Ed25519 handshake).
    ///
    /// **WARNING:** Vulnerable to active MITM key substitution on first connect! Production
    /// deployments MUST use [`TcpStripPool::connect_pinned`].
    pub fn connect_unpinned_dev<A: ToSocketAddrs>(
        endpoints: &[A],
        opts: PoolOptions,
    ) -> io::Result<Self> {
        let mut specs = Vec::with_capacity(endpoints.len());
        for addr in endpoints {
            specs.push((addr, None));
        }
        Self::connect_impl(&specs, opts)
    }

    fn connect_impl<A: ToSocketAddrs>(
        endpoints: &[(&A, Option<VerifyingKey>)],
        opts: PoolOptions,
    ) -> io::Result<Self> {
        let event_cap = endpoints.len().saturating_mul(4).clamp(64, 4096);
        let (tx, rx) = sync_channel::<Event>(event_cap);
        let mut found: BTreeMap<u32, (TcpStream, VerifyingKey, AeadSealer, AeadOpener)> =
            BTreeMap::new();
        for (ep, pinned_vk) in endpoints {
            let addr = ep
                .to_socket_addrs()?
                .next()
                .ok_or_else(|| bad("endpoint resolves to nothing"))?;
            let mut s = TcpStream::connect_timeout(&addr, opts.connect_timeout)?;
            s.set_nodelay(true)?;
            s.set_read_timeout(Some(opts.connect_timeout))?;
            s.set_write_timeout(Some(opts.connect_timeout))?;
            let (task, key, sealer, opener) = client_handshake(&mut s, pinned_vk.as_ref())?;
            s.set_read_timeout(None)?;
            if found.insert(task, (s, key, sealer, opener)).is_some() {
                return Err(bad("two endpoints claim the same task"));
            }
        }
        if found.keys().copied().ne(0..found.len() as u32) {
            return Err(bad("endpoint tasks are not exactly 0..N"));
        }
        let aead_auth_failures = Arc::new(AtomicU64::new(0));
        let mut conns = Vec::new();
        for (task, (s, key, sealer, mut opener)) in found {
            let mut rd = BufReader::new(s.try_clone()?);
            let ctl = s.try_clone()?;
            s.set_write_timeout(Some(opts.deadline))?;
            let alive = AtomicBool::new(true);
            conns.push(Conn {
                writer: Mutex::new(EncryptedWriter { stream: s, sealer }),
                ctl,
                alive,
                key,
            });
            let tx: SyncSender<Event> = tx.clone();
            let auth_ctr = aead_auth_failures.clone();
            std::thread::spawn(move || loop {
                match opener.read_encrypted(&mut rd) {
                    Ok((kind, payload)) => {
                        if tx.send(Event::Frame { task, kind, payload }).is_err() {
                            return;
                        }
                    }
                    Err(e) => {
                        if e.kind() == io::ErrorKind::InvalidData
                            && e.to_string().contains("AEAD")
                        {
                            auth_ctr.fetch_add(1, Ordering::Relaxed);
                        }
                        let _ = tx.send(Event::Closed { task });
                        return;
                    }
                }
            });
        }
        let inner = Inner {
            conns,
            rx: Mutex::new(rx),
            loaded: Mutex::new(BTreeSet::new()),
            faulty: Mutex::new(BTreeSet::new()),
            suspects: Mutex::new(BTreeSet::new()),
            aead_auth_failures,
            opts,
        };
        Ok(TcpStripPool {
            inner: Arc::new(inner),
            key: 0,
            stats: Arc::new(Mutex::new(PoolStats::default())),
        })
    }

    pub fn len(&self) -> usize {
        self.inner.conns.len()
    }

    pub fn is_empty(&self) -> bool {
        self.inner.conns.is_empty()
    }

    /// Tasks whose authenticated AEAD connection is still open.
    pub fn alive(&self) -> BTreeSet<u32> {
        (0..self.len() as u32)
            .filter(|&t| self.inner.conns[t as usize].alive.load(Ordering::Relaxed))
            .collect()
    }

    /// Count of post-handshake `ChaCha20Poly1305` frame authentication failures observed on worker links.
    pub fn aead_auth_failures(&self) -> u64 {
        self.inner.aead_auth_failures.load(Ordering::Relaxed)
    }

    pub fn stats(&self) -> PoolStats {
        self.stats.lock().unwrap().clone()
    }

    /// Declare the tasks a test or benchmark made faulty, so the engine can tell honest blames from earned ones.
    pub fn set_known_faulty(&self, faulty: BTreeSet<u32>) {
        *self.inner.faulty.lock().unwrap() = faulty;
    }

    fn send(&self, task: u32, kind: u8, payload: &[u8]) -> bool {
        let c = &self.inner.conns[task as usize];
        if !c.alive.load(Ordering::Relaxed) {
            return false;
        }
        let ok = {
            let mut w = c.writer.lock().unwrap();
            let EncryptedWriter { stream, sealer } = &mut *w;
            sealer.write_encrypted(stream, kind, payload).is_ok()
        };
        if !ok {
            // A failed or timed-out write may have left half a frame on the wire or desynced the counter.
            c.alive.store(false, Ordering::Relaxed);
            let _ = c.ctl.shutdown(std::net::Shutdown::Both);
        }
        ok
    }

    /// Hand every live worker its strip for weight `key` over encrypted AEAD channels and wait for acks.
    fn load(&self, key: u64, strips: &[Mat]) -> Result<(), String> {
        if strips.len() != self.len() {
            return Err(format!("{} strips for {} workers", strips.len(), self.len()));
        }
        let suspects = self.inner.suspects.lock().unwrap().clone();
        let mut waiting = BTreeSet::new();
        for (task, strip) in strips.iter().enumerate() {
            let mut p = key.to_le_bytes().to_vec();
            put_mat(&mut p, strip);
            // A suspect is sent its strip too (it may recover) but is not waited for.
            if self.send(task as u32, LOAD, &p) && !suspects.contains(&(task as u32)) {
                waiting.insert(task as u32);
            }
        }
        let end = Instant::now() + self.inner.opts.load_timeout;
        let rx = self.inner.rx.lock().unwrap();
        while !waiting.is_empty() {
            let left = end.saturating_duration_since(Instant::now());
            match rx.recv_timeout(left) {
                Ok(Event::Frame { task, kind: LOADED, payload }) if payload == key.to_le_bytes() => {
                    waiting.remove(&task);
                }
                Ok(Event::Frame { task, kind: ERROR, payload })
                    if payload.len() >= 32 && payload[..8] == key.to_le_bytes() =>
                {
                    let msg = String::from_utf8_lossy(&payload[32..]);
                    return Err(format!("worker {task} refused LOAD for key {key}: {msg}"));
                }
                Ok(Event::Closed { task }) => {
                    self.inner.conns[task as usize].alive.store(false, Ordering::Relaxed);
                    waiting.remove(&task);
                }
                Ok(_) => {}
                Err(_) => break,
            }
        }
        // Workers that never acknowledged are stragglers like any other.
        Ok(())
    }

    /// Dispatch a heterogeneous batch of `(task, weight_key, context, query)` requests concurrently
    /// over pinned AEAD worker connections (used by [`OnionWorkerPool::over_tcp_pool`] behind `R_3`).
    fn query_requests(
        &self,
        reqs: &[(u32, u64, [u8; 32], Mat)],
        quorum: usize,
    ) -> BTreeMap<(u32, [u8; 32]), SignedResponse> {
        let mut pending: BTreeSet<(u32, [u8; 32])> = BTreeSet::new();
        let mut queried_tasks: Vec<u32> = Vec::with_capacity(reqs.len());
        for (task, wkey, context, query) in reqs {
            if (*task as usize) >= self.len() {
                continue;
            }
            let mut payload = wkey.to_le_bytes().to_vec();
            payload.extend_from_slice(context);
            put_mat(&mut payload, query);
            if self.send(*task, QUERY, &payload) {
                pending.insert((*task, *context));
                queried_tasks.push(*task);
            }
        }
        let opts = &self.inner.opts;
        let end = Instant::now() + opts.deadline;
        let mut quorum_at: Option<Instant> = None;
        let mut answers: BTreeMap<(u32, [u8; 32]), SignedResponse> = BTreeMap::new();
        let rx = self.inner.rx.lock().unwrap();
        let mut hit_deadline = false;
        let suspects = self.inner.suspects.lock().unwrap().clone();
        while !pending.is_empty() {
            if quorum_at.is_some() && pending.iter().all(|(t, _)| suspects.contains(t)) {
                break;
            }
            let now = Instant::now();
            let stop = match quorum_at {
                Some(t) => end.min(t + opts.grace),
                None => end,
            };
            if now >= stop {
                hit_deadline = quorum_at.is_none();
                break;
            }
            match rx.recv_timeout(stop - now) {
                Ok(Event::Frame { task, kind: ANSWER, payload }) => {
                    let Ok(a) = decode_answer(&payload) else { continue };
                    if a.task != task || !pending.remove(&(task, a.context)) {
                        continue;
                    }
                    answers.insert((task, a.context), a);
                    if quorum_at.is_none() && quorum > 0 && answers.len() >= quorum {
                        quorum_at = Some(Instant::now());
                    }
                }
                Ok(Event::Frame { task, kind: ERROR, payload }) => {
                    if let Some(ctx_slice) = payload.get(..32) {
                        let ctx: [u8; 32] = ctx_slice.try_into().unwrap();
                        pending.remove(&(task, ctx));
                    }
                }
                Ok(Event::Closed { task }) => {
                    self.inner.conns[task as usize].alive.store(false, Ordering::Relaxed);
                    pending.retain(|(t, _)| *t != task);
                }
                Ok(_) => {}
                Err(RecvTimeoutError::Timeout) => {}
                Err(RecvTimeoutError::Disconnected) => break,
            }
        }
        drop(rx);
        {
            let pending_tasks: BTreeSet<u32> = pending.iter().map(|(t, _)| *t).collect();
            let mut susp = self.inner.suspects.lock().unwrap();
            for &t in &queried_tasks {
                if pending_tasks.contains(&t) {
                    susp.insert(t);
                } else {
                    susp.remove(&t);
                }
            }
        }
        let mut st = self.stats.lock().unwrap();
        st.droplets += 1;
        st.answers += answers.len();
        st.deadline_hits += hit_deadline as usize;
        answers
    }

    /// Send one query to `tasks` at once and collect answers until all have replied or died, the
    /// deadline passes, or `quorum` answers are in and the grace period has run out.
    fn fan_out(&self, tasks: &[u32], context: [u8; 32], query: &Mat, quorum: usize) -> Vec<SignedResponse> {
        let mut payload = self.key.to_le_bytes().to_vec();
        payload.extend_from_slice(&context);
        put_mat(&mut payload, query);
        let mut pending: BTreeSet<u32> = tasks.iter().copied().filter(|&t| self.send(t, QUERY, &payload)).collect();
        let opts = &self.inner.opts;
        let end = Instant::now() + opts.deadline;
        let mut quorum_at: Option<Instant> = None;
        let mut answers: BTreeMap<u32, SignedResponse> = BTreeMap::new();
        let rx = self.inner.rx.lock().unwrap();
        let mut hit_deadline = false;
        let suspects = self.inner.suspects.lock().unwrap().clone();
        while !pending.is_empty() {
            if quorum_at.is_some() && pending.is_subset(&suspects) {
                break;
            }
            let now = Instant::now();
            let stop = match quorum_at {
                Some(t) => end.min(t + opts.grace),
                None => end,
            };
            if now >= stop {
                hit_deadline = quorum_at.is_none();
                break;
            }
            match rx.recv_timeout(stop - now) {
                Ok(Event::Frame { task, kind: ANSWER, payload }) => {
                    let Ok(a) = decode_answer(&payload) else { continue };
                    if a.context != context || a.task != task || !pending.remove(&task) {
                        continue;
                    }
                    answers.insert(task, a);
                    if quorum_at.is_none() && answers.len() >= quorum {
                        quorum_at = Some(Instant::now());
                    }
                }
                Ok(Event::Frame { task, kind: ERROR, payload }) => {
                    if payload.get(..32) == Some(&context[..]) {
                        pending.remove(&task);
                    }
                }
                Ok(Event::Closed { task }) => {
                    self.inner.conns[task as usize].alive.store(false, Ordering::Relaxed);
                    pending.remove(&task);
                }
                Ok(_) => {}
                Err(RecvTimeoutError::Timeout) => {}
                Err(RecvTimeoutError::Disconnected) => break,
            }
        }
        drop(rx);
        {
            let mut susp = self.inner.suspects.lock().unwrap();
            for &t in tasks {
                if pending.contains(&t) {
                    susp.insert(t);
                } else {
                    susp.remove(&t);
                }
            }
        }
        let mut st = self.stats.lock().unwrap();
        st.droplets += 1;
        st.answers += answers.len();
        st.deadline_hits += hit_deadline as usize;
        answers.into_values().collect()
    }
}

impl StripDevice for TcpStripPool {
    fn answer(&mut self, task: u32, context: [u8; 32], query: &Mat) -> Option<SignedResponse> {
        if task as usize >= self.len() {
            return None;
        }
        self.fan_out(&[task], context, query, 1).pop()
    }

    fn answer_subset(
        &mut self,
        tasks: &[u32],
        context: [u8; 32],
        query: &Mat,
        quorum: usize,
    ) -> Vec<SignedResponse> {
        let valid: Vec<u32> = tasks.iter().copied().filter(|&t| (t as usize) < self.len()).collect();
        self.fan_out(&valid, context, query, quorum)
    }

    fn answer_all(&mut self, n: u32, context: [u8; 32], query: &Mat, quorum: usize) -> Vec<SignedResponse> {
        let tasks: Vec<u32> = (0..n.min(self.len() as u32)).collect();
        self.fan_out(&tasks, context, query, quorum)
    }
}

impl FleetProvider for TcpStripPool {
    fn size(&self) -> usize {
        self.len()
    }

    fn keys(&self) -> BTreeMap<u32, VerifyingKey> {
        self.inner.conns.iter().enumerate().map(|(t, c)| (t as u32, c.key)).collect()
    }

    fn open(&mut self, key: u64, strips: &dyn Fn() -> Vec<Mat>) -> Result<Box<dyn StripDevice>, String> {
        if !self.inner.loaded.lock().unwrap().contains(&key) {
            self.load(key, &strips())?;
            self.inner.loaded.lock().unwrap().insert(key);
        }
        Ok(Box::new(TcpStripPool { inner: self.inner.clone(), key, stats: self.stats.clone() }))
    }

    fn known_faulty(&self) -> BTreeSet<u32> {
        self.inner.faulty.lock().unwrap().clone()
    }
}

// ---------------------------------------------------------------------------------------------
// OnionWorkerPool / OnionDropletTransport over dregg-onion::conveyor::LiveTcpConveyor
// ---------------------------------------------------------------------------------------------

/// Configuration for [`OnionWorkerPool`] / [`OnionDropletTransport`].
#[derive(Clone, Debug)]
pub struct OnionPoolConfig {
    /// Fixed conveyor cell class (`Small4KiB`, `Stream40KiB`, or `Large64KiB`).
    pub class: CellClass,
    /// Constant cohort size per tick (`>= CohortSize::B32` recommended). Every uplink tick pads
    /// unused slots with real 3-hop HORNET cover frames so uplink packet count and wire volume
    /// remain strictly constant across all clusters.
    pub batch_size: usize,
    /// Cohort identifier bound into every HORNET header and `SURB-AHDR`.
    pub cohort_id: u32,
    /// Conveyor epoch start tick (inclusive).
    pub t_start: u32,
    /// Conveyor epoch end tick (exclusive).
    pub t_end: u32,
    /// Adversarial relay fault-injection hooks for active-tagging / cover-injection testing.
    pub faults: ConveyorFaults,
}

impl Default for OnionPoolConfig {
    fn default() -> Self {
        OnionPoolConfig {
            class: CellClass::Stream40KiB,
            batch_size: CohortSize::B32.as_usize(),
            cohort_id: 1,
            t_start: 0,
            t_end: 1_000_000,
            faults: ConveyorFaults::default(),
        }
    }
}

/// Wire-level privacy and throughput telemetry for [`OnionWorkerPool`].
#[derive(Clone, Debug, Default)]
pub struct OnionPoolStats {
    pub droplets: usize,
    pub ticks: u64,
    pub real_cells_sent: u64,
    pub cover_cells_sent: u64,
    /// Exact forward wire bytes transmitted to `R_1` on every tick (strictly constant!).
    pub forward_wire_bytes_per_tick: Vec<usize>,
    /// Exact backward `SURB-AHDR` wire bytes received from `R_1` on every tick (strictly constant!).
    pub backward_wire_bytes_per_tick: Vec<usize>,
    pub answers_recovered: usize,
    pub r2_tamper_rejected: u64,
    pub r2_cover_injected: u64,
}

type MultiWorkerStrips = Arc<Mutex<BTreeMap<(u32, u64), (Arc<Mat>, [u8; 32])>>>;

enum OnionBackend {
    PinnedTcp(TcpStripPool),
    InProcess { strips: MultiWorkerStrips, loaded: Mutex<BTreeSet<u64>> },
}

struct OnionInner {
    conveyor: Mutex<Option<LiveTcpConveyor>>,
    entry_addr: SocketAddr,
    client: Mutex<Option<TcpConveyorClient>>,
    circuits: Vec<ClientCircuit>,
    next_tick: AtomicU64,
    cfg: OnionPoolConfig,
    fleet_size: usize,
    pinned_keys: BTreeMap<u32, VerifyingKey>,
    faulty: Mutex<BTreeSet<u32>>,
    backend: OnionBackend,
    r2_tamper_count: Arc<AtomicU64>,
    r2_cover_injected_count: Arc<AtomicU64>,
    stats: Mutex<OnionPoolStats>,
}

impl Drop for OnionInner {
    fn drop(&mut self) {
        // Close client TCP connection to `R_1` first so `R_1`'s read loop breaks cleanly before join.
        if let Ok(mut c) = self.client.lock() {
            *c = None;
        }
        if let Ok(mut conv) = self.conveyor.lock() {
            if let Some(live) = conv.take() {
                live.shutdown();
            }
        }
    }
}

/// First-class 3-relay `HORNET` onion droplet transport wrapping [`LiveTcpConveyor`] as a
/// [`StripDevice`] + [`FleetProvider`] for [`dragons_breath_core::engine::SprayEngine`] and
/// [`dragons_breath_core::grid::Grid2D`].
///
/// Every droplet query is packed with a fresh `332 B` `SURB-AHDR` return envelope into a
/// fixed-size `CellClass` frame, padded to a constant-volume `batch_size` cohort of 3-hop HORNET
/// forward packets (`R_1 -> R_2 Fisher-Yates shuffle + cover-fill -> R_3 -> Worker`), and answered
/// anonymously via `SURB-AHDR` (`Worker -> R_3 -> R_2 shuffle -> R_1 -> Client`).
#[derive(Clone)]
pub struct OnionWorkerPool {
    inner: Arc<OnionInner>,
    key: u64,
}

fn encode_onion_query_body(
    surb: &SurbEnvelope,
    task: u32,
    weight_key: u64,
    quorum: u32,
    context: &[u8; 32],
    query: &Mat,
) -> Vec<u8> {
    let mut body = Vec::with_capacity(SURB_ENVELOPE_LEN + 1 + 4 + 8 + 4 + 32 + 8 + 4 * query.d.len());
    body.extend_from_slice(&surb.to_bytes());
    body.push(ONION_QUERY);
    body.extend_from_slice(&task.to_le_bytes());
    body.extend_from_slice(&weight_key.to_le_bytes());
    body.extend_from_slice(&quorum.to_le_bytes());
    body.extend_from_slice(context);
    put_mat(&mut body, query);
    body
}

struct DecodedOnionQuery {
    surb: SurbEnvelope,
    task: u32,
    weight_key: u64,
    quorum: u32,
    context: [u8; 32],
    query: Mat,
}

fn decode_onion_query_body(msg: &[u8]) -> io::Result<DecodedOnionQuery> {
    if msg.len() < SURB_ENVELOPE_LEN + 1 + 4 + 8 + 4 + 32 {
        return Err(bad("short onion query cell"));
    }
    let surb = SurbEnvelope::from_bytes(&msg[..SURB_ENVELOPE_LEN])
        .map_err(|e| bad(&format!("bad SURB envelope: {e}")))?;
    let mut r = Rd(&msg[SURB_ENVELOPE_LEN..]);
    let kind = r.u8()?;
    if kind != ONION_QUERY {
        return Err(bad("unexpected onion message kind"));
    }
    let task = r.u32()?;
    let weight_key = r.u64()?;
    let quorum = r.u32()?;
    let context = r.arr::<32>()?;
    let query = r.mat()?;
    Ok(DecodedOnionQuery { surb, task, weight_key, quorum, context, query })
}

impl OnionWorkerPool {
    /// Start a live 3-relay [`LiveTcpConveyor`] in front of an existing pinned Ed25519+X25519 AEAD
    /// [`TcpStripPool`] (e.g. real `dragon_worker` child processes).
    ///
    /// Public weight strips are loaded onto the pinned worker fleet during [`FleetProvider::open`];
    /// 100% of private droplet queries and signed responses traverse the 3-relay `HORNET` conveyor
    /// inside fixed-size constant-volume `CellClass` frames + `SURB-AHDR` return onions.
    pub fn over_tcp_pool(backend: TcpStripPool, cfg: OnionPoolConfig) -> Result<Self, String> {
        if backend.is_empty() {
            return Err("cannot start OnionWorkerPool over an empty TcpStripPool".into());
        }
        if cfg.batch_size == 0 {
            return Err("OnionPoolConfig::batch_size must be >= 1".into());
        }
        let relays = [RelayNode::new(101), RelayNode::new(102), RelayNode::new(103)];
        let worker_router_id = 9001u32;
        let circuits: Vec<ClientCircuit> = (0..cfg.batch_size)
            .map(|_| {
                ClientCircuit::setup(&relays, worker_router_id, cfg.cohort_id, cfg.t_start, cfg.t_end)
                    .map_err(|e| format!("HORNET 3-hop setup failed: {e}"))
            })
            .collect::<Result<Vec<_>, _>>()?;

        let fleet_size = backend.len();
        let pinned_keys = backend.keys();
        let known_faulty = backend.known_faulty();
        let exit_pool = backend.clone();
        let class = cfg.class;
        let cohort_id = cfg.cohort_id;

        let conveyor = LiveTcpConveyor::start(
            relays,
            cohort_id,
            cfg.t_start,
            cfg.t_end,
            worker_router_id,
            cfg.batch_size,
            class,
            cfg.faults,
            move |tick_id, cells| {
                let mut parsed = Vec::new();
                let mut dispatch = Vec::new();
                let mut min_quorum = usize::MAX;
                for cell in cells {
                    let Ok(Some(msg)) = unpack_cell(class, &cell) else { continue };
                    let Ok(req) = decode_onion_query_body(&msg) else { continue };
                    min_quorum = min_quorum.min(req.quorum as usize);
                    dispatch.push((req.task, req.weight_key, req.context, req.query));
                    parsed.push((req.task, req.context, req.surb));
                }
                if dispatch.is_empty() {
                    return Vec::new();
                }
                let effective_quorum = if min_quorum == usize::MAX { 1 } else { min_quorum };
                let answered = exit_pool.query_requests(&dispatch, effective_quorum);
                let mut replies = Vec::with_capacity(answered.len());
                for (task, context, surb) in parsed {
                    if let Some(signed) = answered.get(&(task, context)) {
                        let mut body = Vec::with_capacity(1 + signed.bytes());
                        body.push(ONION_ANSWER);
                        body.extend_from_slice(&encode_answer(signed));
                        if let Ok(bpkt) = seal_reply_cell(&surb, tick_id, cohort_id, class, &body) {
                            replies.push(bpkt);
                        }
                    }
                }
                replies
            },
        )
        .map_err(|e| format!("starting LiveTcpConveyor: {e}"))?;

        let entry_addr = conveyor.entry_addr;
        let r2_tamper_count = conveyor.r2_tamper_count.clone();
        let r2_cover_injected_count = conveyor.r2_cover_injected_count.clone();
        let client = conveyor
            .connect()
            .map_err(|e| format!("connecting to R_1 entry relay: {e}"))?;

        let inner = OnionInner {
            conveyor: Mutex::new(Some(conveyor)),
            entry_addr,
            client: Mutex::new(Some(client)),
            circuits,
            next_tick: AtomicU64::new(cfg.t_start as u64),
            cfg,
            fleet_size,
            pinned_keys,
            faulty: Mutex::new(known_faulty),
            backend: OnionBackend::PinnedTcp(backend),
            r2_tamper_count,
            r2_cover_injected_count,
            stats: Mutex::new(OnionPoolStats::default()),
        };
        Ok(OnionWorkerPool { inner: Arc::new(inner), key: 0 })
    }

    /// Start a live 3-relay [`LiveTcpConveyor`] backed directly by in-process [`WorkerConfig`]
    /// strip workers behind exit relay `R_3` (each holding its own pinned Ed25519 key and fault profile).
    pub fn with_workers(workers: Vec<WorkerConfig>, cfg: OnionPoolConfig) -> Result<Self, String> {
        if workers.is_empty() {
            return Err("cannot start OnionWorkerPool with zero workers".into());
        }
        if cfg.batch_size == 0 {
            return Err("OnionPoolConfig::batch_size must be >= 1".into());
        }
        let mut by_task: BTreeMap<u32, WorkerConfig> = BTreeMap::new();
        for w in workers {
            if by_task.insert(w.task, w).is_some() {
                return Err("duplicate worker task in OnionWorkerPool::with_workers".into());
            }
        }
        if by_task.keys().copied().ne(0..by_task.len() as u32) {
            return Err("worker tasks must be exactly 0..N".into());
        }
        let ordered: Vec<WorkerConfig> = by_task.into_values().collect();
        let fleet_size = ordered.len();
        let pinned_keys: BTreeMap<u32, VerifyingKey> = ordered
            .iter()
            .map(|w| (w.task, w.key.verifying_key()))
            .collect();
        let known_faulty: BTreeSet<u32> = ordered
            .iter()
            .filter(|w| w.corrupt_prob > 0.0 || w.drop_prob > 0.0 || !w.delay.is_zero())
            .map(|w| w.task)
            .collect();

        let relays = [RelayNode::new(201), RelayNode::new(202), RelayNode::new(203)];
        let worker_router_id = 9002u32;
        let circuits: Vec<ClientCircuit> = (0..cfg.batch_size)
            .map(|_| {
                ClientCircuit::setup(&relays, worker_router_id, cfg.cohort_id, cfg.t_start, cfg.t_end)
                    .map_err(|e| format!("HORNET 3-hop setup failed: {e}"))
            })
            .collect::<Result<Vec<_>, _>>()?;

        let strips: MultiWorkerStrips = Arc::new(Mutex::new(BTreeMap::new()));
        let exit_strips = strips.clone();
        let rngs: Mutex<Vec<Xof>> = Mutex::new(
            ordered
                .iter()
                .map(|w| Xof::new(&[b"onion-worker/faults", &w.key.to_bytes()]))
                .collect(),
        );
        let class = cfg.class;
        let cohort_id = cfg.cohort_id;

        let conveyor = LiveTcpConveyor::start(
            relays,
            cohort_id,
            cfg.t_start,
            cfg.t_end,
            worker_router_id,
            cfg.batch_size,
            class,
            cfg.faults,
            move |tick_id, cells| {
                let mut replies = Vec::new();
                for cell in cells {
                    let Ok(Some(msg)) = unpack_cell(class, &cell) else { continue };
                    let Ok(req) = decode_onion_query_body(&msg) else { continue };
                    let Some(wcfg) = ordered.get(req.task as usize) else { continue };
                    let entry = exit_strips.lock().unwrap().get(&(req.task, req.weight_key)).cloned();
                    let Some((strip, digest)) = entry else { continue };
                    if req.query.c != strip.r {
                        continue;
                    }
                    let (drop_it, corrupt_it, delta_seed) = {
                        let mut guard = rngs.lock().unwrap();
                        let rng = &mut guard[req.task as usize];
                        let d = rng.unit_f64() < wcfg.drop_prob;
                        let c = rng.unit_f64() < wcfg.corrupt_prob;
                        let s = rng.m31_nonzero();
                        (d, c, s)
                    };
                    if drop_it {
                        continue;
                    }
                    if !wcfg.delay.is_zero() {
                        std::thread::sleep(wcfg.delay);
                    }
                    let mut answer = ColumnFountain::respond(&strip, &req.query);
                    if corrupt_it {
                        let mut crng = Xof::new(&[
                            b"onion-worker/corrupt",
                            &req.context,
                            &delta_seed.to_le_bytes(),
                        ]);
                        for v in answer.d.iter_mut() {
                            *v = fadd(*v, crng.m31_nonzero());
                        }
                    }
                    let signed = SignedResponse::sign(wcfg.task, req.context, digest, &answer, &wcfg.key);
                    let mut body = Vec::with_capacity(1 + signed.bytes());
                    body.push(ONION_ANSWER);
                    body.extend_from_slice(&encode_answer(&signed));
                    if let Ok(bpkt) = seal_reply_cell(&req.surb, tick_id, cohort_id, class, &body) {
                        replies.push(bpkt);
                    }
                }
                replies
            },
        )
        .map_err(|e| format!("starting LiveTcpConveyor: {e}"))?;

        let entry_addr = conveyor.entry_addr;
        let r2_tamper_count = conveyor.r2_tamper_count.clone();
        let r2_cover_injected_count = conveyor.r2_cover_injected_count.clone();
        let client = conveyor
            .connect()
            .map_err(|e| format!("connecting to R_1 entry relay: {e}"))?;

        let inner = OnionInner {
            conveyor: Mutex::new(Some(conveyor)),
            entry_addr,
            client: Mutex::new(Some(client)),
            circuits,
            next_tick: AtomicU64::new(cfg.t_start as u64),
            cfg,
            fleet_size,
            pinned_keys,
            faulty: Mutex::new(known_faulty),
            backend: OnionBackend::InProcess { strips, loaded: Mutex::new(BTreeSet::new()) },
            r2_tamper_count,
            r2_cover_injected_count,
            stats: Mutex::new(OnionPoolStats::default()),
        };
        Ok(OnionWorkerPool { inner: Arc::new(inner), key: 0 })
    }

    pub fn len(&self) -> usize {
        self.inner.fleet_size
    }

    pub fn is_empty(&self) -> bool {
        self.inner.fleet_size == 0
    }

    /// Loopback TCP address of entry relay `R_1` (the ONLY destination visible on the client uplink).
    pub fn conveyor_entry_addr(&self) -> SocketAddr {
        self.inner.entry_addr
    }

    pub fn set_known_faulty(&self, faulty: BTreeSet<u32>) {
        *self.inner.faulty.lock().unwrap() = faulty;
    }

    pub fn r2_tamper_count(&self) -> u64 {
        self.inner.r2_tamper_count.load(Ordering::Relaxed)
    }

    pub fn r2_cover_injected_count(&self) -> u64 {
        self.inner.r2_cover_injected_count.load(Ordering::Relaxed)
    }

    pub fn stats(&self) -> OnionPoolStats {
        let mut st = self.inner.stats.lock().unwrap().clone();
        st.r2_tamper_rejected = self.r2_tamper_count();
        st.r2_cover_injected = self.r2_cover_injected_count();
        st
    }

    fn fan_out_onion(
        &self,
        tasks: &[u32],
        context: [u8; 32],
        query: &Mat,
        quorum: usize,
    ) -> Vec<SignedResponse> {
        let class = self.inner.cfg.class;
        let batch_size = self.inner.cfg.batch_size;
        let valid: Vec<u32> = tasks
            .iter()
            .copied()
            .filter(|&t| (t as usize) < self.inner.fleet_size)
            .collect();
        if valid.is_empty() {
            return Vec::new();
        }

        let mut answers: BTreeMap<u32, SignedResponse> = BTreeMap::new();
        let mut client_guard = self.inner.client.lock().unwrap();
        let Some(client) = client_guard.as_mut() else {
            return Vec::new();
        };

        let mut perm_rng = Xof::new(&[
            b"onion-uplink-shuffle",
            &context,
            &os_random_32().unwrap_or([0u8; 32]),
        ]);

        for chunk in valid.chunks(batch_size) {
            let tick_id = self.inner.next_tick.fetch_add(1, Ordering::Relaxed);
            if tick_id >= self.inner.cfg.t_end as u64 {
                break;
            }
            let mut frames: Vec<ForwardPacket> = Vec::with_capacity(batch_size);
            let mut pending_surbs: Vec<(usize, u32, SurbState)> = Vec::with_capacity(chunk.len());

            for (slot, &task) in chunk.iter().enumerate() {
                let circuit = &self.inner.circuits[slot];
                let (surb, state) = circuit.build_surb_envelope(tick_id);
                let body = encode_onion_query_body(
                    &surb,
                    task,
                    self.key,
                    quorum as u32,
                    &context,
                    query,
                );
                let Ok(cell) = pack_data_cell(class, &body) else {
                    // Fail closed if query exceeds configured `CellClass`.
                    return Vec::new();
                };
                frames.push(circuit.build_forward(tick_id, &cell));
                pending_surbs.push((slot, task, state));
            }

            // Pad every remaining cohort slot on the client uplink with real 3-hop HORNET cover
            // cells so every tick has identical packet count (`batch_size`) and wire byte size.
            let cover_slots = batch_size.saturating_sub(chunk.len());
            for slot in chunk.len()..batch_size {
                let circuit = &self.inner.circuits[slot];
                let cover = pack_cover_cell(class);
                frames.push(circuit.build_forward(tick_id, &cover));
            }

            // Permute real + cover frames within the tick before transmitting to `R_1`.
            for i in (1..frames.len()).rev() {
                let j = perm_rng.below(i as u64 + 1) as usize;
                frames.swap(i, j);
            }

            let fwd_wire_bytes = frames.len() * class.forward_wire_bytes();
            let Ok((bwd_replies, bwd_wire_bytes)) = client.send_tick_measured(tick_id, &frames)
            else {
                break;
            };

            let mut used = vec![false; bwd_replies.len()];
            for (slot, task, state) in &pending_surbs {
                let circuit = &self.inner.circuits[*slot];
                for (bi, bwd) in bwd_replies.iter().enumerate() {
                    if used[bi] {
                        continue;
                    }
                    let Ok(raw_reply) = circuit.open_surb_reply(state, bwd) else {
                        continue;
                    };
                    let Ok(Some(msg)) = unpack_reply_cell(class, &raw_reply) else {
                        used[bi] = true;
                        break;
                    };
                    if msg.first() != Some(&ONION_ANSWER) {
                        used[bi] = true;
                        break;
                    }
                    if let Ok(ans) = decode_answer(&msg[1..]) {
                        if ans.task == *task && ans.context == context {
                            answers.insert(*task, ans);
                        }
                    }
                    used[bi] = true;
                    break;
                }
            }

            let mut st = self.inner.stats.lock().unwrap();
            st.ticks += 1;
            st.real_cells_sent += chunk.len() as u64;
            st.cover_cells_sent += cover_slots as u64;
            st.forward_wire_bytes_per_tick.push(fwd_wire_bytes);
            st.backward_wire_bytes_per_tick.push(bwd_wire_bytes);
        }

        let out: Vec<SignedResponse> = answers.into_values().collect();
        let mut st = self.inner.stats.lock().unwrap();
        st.droplets += 1;
        st.answers_recovered += out.len();
        out
    }
}

impl StripDevice for OnionWorkerPool {
    fn answer(&mut self, task: u32, context: [u8; 32], query: &Mat) -> Option<SignedResponse> {
        if (task as usize) >= self.len() {
            return None;
        }
        self.fan_out_onion(&[task], context, query, 1).pop()
    }

    fn answer_subset(
        &mut self,
        tasks: &[u32],
        context: [u8; 32],
        query: &Mat,
        quorum: usize,
    ) -> Vec<SignedResponse> {
        self.fan_out_onion(tasks, context, query, quorum)
    }

    fn answer_all(&mut self, n: u32, context: [u8; 32], query: &Mat, quorum: usize) -> Vec<SignedResponse> {
        let tasks: Vec<u32> = (0..n.min(self.len() as u32)).collect();
        self.fan_out_onion(&tasks, context, query, quorum)
    }
}

impl FleetProvider for OnionWorkerPool {
    fn size(&self) -> usize {
        self.len()
    }

    fn keys(&self) -> BTreeMap<u32, VerifyingKey> {
        self.inner.pinned_keys.clone()
    }

    fn open(&mut self, key: u64, strips: &dyn Fn() -> Vec<Mat>) -> Result<Box<dyn StripDevice>, String> {
        match &self.inner.backend {
            OnionBackend::PinnedTcp(tcp) => {
                let mut pool_clone = tcp.clone();
                let _ = pool_clone.open(key, strips)?;
            }
            OnionBackend::InProcess { strips: store, loaded } => {
                let mut lguard = loaded.lock().unwrap();
                if !lguard.contains(&key) {
                    let s_vec = strips();
                    if s_vec.len() != self.len() {
                        return Err(format!("{} strips for {} workers", s_vec.len(), self.len()));
                    }
                    let mut map = store.lock().unwrap();
                    for (task, mat) in s_vec.into_iter().enumerate() {
                        let digest = strip_digest(&mat);
                        match map.get(&(task as u32, key)) {
                            Some((_, existing)) if *existing == digest => {}
                            Some(_) => {
                                return Err(format!(
                                    "worker {task} strip key {key} already bound to a different digest"
                                ));
                            }
                            None => {
                                map.insert((task as u32, key), (Arc::new(mat), digest));
                            }
                        }
                    }
                    lguard.insert(key);
                }
            }
        }
        Ok(Box::new(OnionWorkerPool { inner: self.inner.clone(), key }))
    }

    fn known_faulty(&self) -> BTreeSet<u32> {
        self.inner.faulty.lock().unwrap().clone()
    }
}

// ---------------------------------------------------------------------------------------------
// Local worker processes
// ---------------------------------------------------------------------------------------------

/// Fault injection for one spawned worker.
#[derive(Clone, Copy, Debug, Default)]
pub struct WorkerFaults {
    pub drop_prob: f64,
    pub corrupt_prob: f64,
    pub delay_ms: u64,
}

impl WorkerFaults {
    pub fn is_faulty(&self) -> bool {
        self.drop_prob > 0.0 || self.corrupt_prob > 0.0 || self.delay_ms > 0
    }
}

/// Child `dragon_worker` processes on loopback with their OS-pipe-delivered pinned Ed25519
/// [`VerifyingKey`]s. Dropping kills and reaps every child.
pub struct LocalWorkers {
    children: Vec<Child>,
    pub addrs: Vec<String>,
    pub keys: Vec<VerifyingKey>,
}

/// The `dragon_worker` binary next to the running executable.
pub fn sibling_worker_exe() -> io::Result<PathBuf> {
    let exe = std::env::current_exe()?;
    let p = exe
        .parent()
        .ok_or_else(|| bad("executable has no directory"))?
        .join("dragon_worker");
    if p.exists() {
        Ok(p)
    } else {
        Err(io::Error::new(
            io::ErrorKind::NotFound,
            format!("{} not found; build the dragon_worker binary", p.display()),
        ))
    }
}

impl LocalWorkers {
    /// Start one worker per entry of `faults`, task `i` for entry `i`, each on an ephemeral loopback
    /// port, capturing both its bound socket address and its pinned Ed25519 verifying key over stdout.
    pub fn spawn(exe: &Path, faults: &[WorkerFaults]) -> io::Result<Self> {
        let mut me = LocalWorkers { children: Vec::new(), addrs: Vec::new(), keys: Vec::new() };
        for (task, f) in faults.iter().enumerate() {
            let mut child = Command::new(exe)
                .args(["--listen", "127.0.0.1:0", "--task", &task.to_string(), "--exit-on-stdin-eof"])
                .args(["--drop-prob", &f.drop_prob.to_string()])
                .args(["--corrupt-prob", &f.corrupt_prob.to_string()])
                .args(["--delay-ms", &f.delay_ms.to_string()])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::inherit())
                .spawn()?;
            let stdout = child.stdout.take().ok_or_else(|| bad("no worker stdout"))?;
            me.children.push(child);
            let mut line = String::new();
            BufReader::new(stdout).read_line(&mut line)?;
            let rest = line
                .trim()
                .strip_prefix("LISTENING ")
                .ok_or_else(|| bad("worker did not report its address"))?;
            let mut parts = rest.split_whitespace();
            let addr = parts.next().ok_or_else(|| bad("worker missing listen address"))?;
            let vk_hex = parts.next().ok_or_else(|| bad("worker missing verifying key hex"))?;
            let vk = decode_verifying_key_hex(vk_hex).map_err(|e| bad(&e))?;
            me.addrs.push(addr.to_string());
            me.keys.push(vk);
        }
        Ok(me)
    }

    /// Return the pinned `(addr, VerifyingKey)` roster for [`TcpStripPool::connect_pinned`].
    pub fn pinned(&self) -> Vec<(String, VerifyingKey)> {
        self.addrs
            .iter()
            .cloned()
            .zip(self.keys.iter().copied())
            .collect()
    }

    pub fn len(&self) -> usize {
        self.children.len()
    }

    pub fn is_empty(&self) -> bool {
        self.children.is_empty()
    }

    /// Kill worker `task` and reap it.
    pub fn kill(&mut self, task: usize) {
        let _ = self.children[task].kill();
        let _ = self.children[task].wait();
    }

    pub fn pids(&self) -> Vec<u32> {
        self.children.iter().map(Child::id).collect()
    }
}

impl Drop for LocalWorkers {
    fn drop(&mut self) {
        for c in &mut self.children {
            let _ = c.kill();
            let _ = c.wait();
        }
    }
}

/// Spawn `faults.len()` local workers and connect a **pinned AEAD** [`TcpStripPool`] to them.
pub fn spawn_local_pool(
    faults: &[WorkerFaults],
    opts: PoolOptions,
) -> Result<(LocalWorkers, TcpStripPool), String> {
    let exe = sibling_worker_exe().map_err(|e| e.to_string())?;
    let workers = LocalWorkers::spawn(&exe, faults).map_err(|e| format!("spawning workers: {e}"))?;
    let pool = TcpStripPool::connect_pinned(&workers.pinned(), opts)
        .map_err(|e| format!("connecting to pinned workers: {e}"))?;
    pool.set_known_faulty(
        faults
            .iter()
            .enumerate()
            .filter(|(_, f)| f.is_faulty())
            .map(|(t, _)| t as u32)
            .collect(),
    );
    Ok((workers, pool))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dragons_breath_core::column_fountain::query_context;

    fn spawn_single_worker(task: u32, sk: SigningKey) -> SocketAddr {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let cfg = WorkerConfig {
            task,
            key: sk,
            drop_prob: 0.0,
            corrupt_prob: 0.0,
            delay: Duration::ZERO,
        };
        std::thread::spawn(move || {
            let _ = serve(listener, cfg);
        });
        addr
    }

    #[test]
    fn write_once_load_refuses_overwrite_and_binds_strip_digest_over_pinned_aead() {
        let sk = SigningKey::from_bytes(&[0x55u8; 32]);
        let vk = sk.verifying_key();
        let addr = spawn_single_worker(0, sk);

        let mut xof = Xof::new(&[b"net-pool-write-once"]);
        let s1 = Mat::rand(4, 4, &mut xof);
        let s2 = Mat::rand(4, 4, &mut xof);
        assert_ne!(s1, s2);
        let q = Mat::rand(2, 4, &mut xof);
        let key = 42u64;

        // Client 1 completes pinned Ed25519+X25519 handshake and loads `s1` under `key = 42`.
        let mut c1 = TcpStream::connect(addr).unwrap();
        let (task, got_vk, mut sealer1, mut opener1) = client_handshake(&mut c1, Some(&vk)).unwrap();
        assert_eq!((task, got_vk), (0, vk));
        let mut load1 = key.to_le_bytes().to_vec();
        put_mat(&mut load1, &s1);
        sealer1.write_encrypted(&mut c1, LOAD, &load1).unwrap();
        let (k1, p1) = opener1.read_encrypted(&mut c1).unwrap();
        assert_eq!(k1, LOADED);
        assert_eq!(p1, key.to_le_bytes());

        // Idempotent reload of identical `s1` succeeds.
        sealer1.write_encrypted(&mut c1, LOAD, &load1).unwrap();
        let (k1b, _) = opener1.read_encrypted(&mut c1).unwrap();
        assert_eq!(k1b, LOADED);

        // Attacker on Client 2 tries to overwrite `key = 42` with garbage `s2`: MUST be refused!
        let mut c2 = TcpStream::connect(addr).unwrap();
        let (_, _, mut sealer2, mut opener2) = client_handshake(&mut c2, Some(&vk)).unwrap();
        let mut load2 = key.to_le_bytes().to_vec();
        put_mat(&mut load2, &s2);
        sealer2.write_encrypted(&mut c2, LOAD, &load2).unwrap();
        let (k2, p2) = opener2.read_encrypted(&mut c2).unwrap();
        assert_eq!(k2, ERROR, "overwrite of existing key with different strip must return ERROR");
        assert!(String::from_utf8_lossy(&p2[32..]).contains("already bound"));

        // Client 1 queries `key = 42`: worker still evaluates `s1` and signs `strip_digest(&s1)`.
        let ctx = query_context(7, &q);
        let mut qpay = key.to_le_bytes().to_vec();
        qpay.extend_from_slice(&ctx);
        put_mat(&mut qpay, &q);
        sealer1.write_encrypted(&mut c1, QUERY, &qpay).unwrap();
        let (ka, pa) = opener1.read_encrypted(&mut c1).unwrap();
        assert_eq!(ka, ANSWER);
        let ans = decode_answer(&pa).unwrap();
        ans.verify(&vk).unwrap();
        assert_eq!(ans.strip_digest, strip_digest(&s1));
        assert_eq!(ans.to_mat(), ColumnFountain::respond(&s1, &q));
    }

    #[test]
    fn pinned_handshake_rejects_wrong_key_bad_signature_and_mitm_tamper() {
        let sk_honest = SigningKey::from_bytes(&[0x11u8; 32]);
        let vk_honest = sk_honest.verifying_key();
        let vk_other = SigningKey::from_bytes(&[0x22u8; 32]).verifying_key();
        let addr = spawn_single_worker(0, sk_honest);

        // 1. Wrong pinned verifying key MUST fail closed with PermissionDenied!
        let err = TcpStripPool::connect_pinned(&[(addr, vk_other)], PoolOptions::default())
            .err()
            .expect("mismatched pinned key must fail");
        assert_eq!(err.kind(), io::ErrorKind::PermissionDenied);

        // 2. MITM proxy that flips 1 bit in SERVER_HELLO signature MUST fail closed!
        let bad_sig_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let bad_sig_addr = bad_sig_listener.local_addr().unwrap();
        std::thread::spawn(move || {
            let (mut cli, _) = bad_sig_listener.accept().unwrap();
            let mut srv = TcpStream::connect(addr).unwrap();
            let (k, p) = read_frame(&mut cli).unwrap();
            write_frame(&mut srv, k, &p).unwrap();
            let (sk, mut sp) = read_frame(&mut srv).unwrap();
            let last = sp.len() - 1;
            sp[last] ^= 0x01; // flip 1 bit in worker's Ed25519 signature
            write_frame(&mut cli, sk, &sp).unwrap();
        });
        let err = TcpStripPool::connect_pinned(&[(bad_sig_addr, vk_honest)], PoolOptions::default())
            .err()
            .expect("corrupted handshake signature must fail");
        assert_eq!(err.kind(), io::ErrorKind::PermissionDenied);

        // 3. Post-handshake MITM bit-flip on an encrypted AEAD_FRAME MUST fail authentication!
        let mitm_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let mitm_addr = mitm_listener.local_addr().unwrap();
        std::thread::spawn(move || {
            let (mut cli, _) = mitm_listener.accept().unwrap();
            let mut srv = TcpStream::connect(addr).unwrap();
            // Forward CLIENT_HELLO and SERVER_HELLO unmodified.
            let (k1, p1) = read_frame(&mut cli).unwrap();
            write_frame(&mut srv, k1, &p1).unwrap();
            let (k2, p2) = read_frame(&mut srv).unwrap();
            write_frame(&mut cli, k2, &p2).unwrap();
            // Forward first AEAD_FRAME (LOAD) to worker, then flip 1 bit in worker's encrypted reply!
            let (k3, p3) = read_frame(&mut cli).unwrap();
            assert_eq!(k3, AEAD_FRAME);
            write_frame(&mut srv, k3, &p3).unwrap();
            let (k4, mut p4) = read_frame(&mut srv).unwrap();
            assert_eq!(k4, AEAD_FRAME);
            p4[0] ^= 0x80;
            let _ = write_frame(&mut cli, k4, &p4);
        });
        let mut s = TcpStream::connect(mitm_addr).unwrap();
        let (_, _, mut sealer, mut opener) = client_handshake(&mut s, Some(&vk_honest)).unwrap();
        let mut load = 1u64.to_le_bytes().to_vec();
        put_mat(&mut load, &Mat::zeros(2, 2));
        sealer.write_encrypted(&mut s, LOAD, &load).unwrap();
        let err = opener.read_encrypted(&mut s).unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::InvalidData);
        assert!(err.to_string().contains("AEAD"));
    }

    #[test]
    fn wiretap_sees_only_ciphertext_and_no_raw_query_matrix_words() {
        let sk = SigningKey::from_bytes(&[0x33u8; 32]);
        let vk = sk.verifying_key();
        let real_addr = spawn_single_worker(0, sk);

        // Passive wiretap proxy recording every byte sent client -> worker after handshake.
        let tap_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let tap_addr = tap_listener.local_addr().unwrap();
        let captured = Arc::new(Mutex::new(Vec::<Vec<u8>>::new()));
        let cap_clone = captured.clone();
        std::thread::spawn(move || {
            let (mut cli, _) = tap_listener.accept().unwrap();
            let mut srv = TcpStream::connect(real_addr).unwrap();
            // Relay handshake
            let (k1, p1) = read_frame(&mut cli).unwrap();
            write_frame(&mut srv, k1, &p1).unwrap();
            let (k2, p2) = read_frame(&mut srv).unwrap();
            write_frame(&mut cli, k2, &p2).unwrap();
            // Relay LOAD + QUERY, recording ciphertext payloads
            for _ in 0..2 {
                let (k, p) = read_frame(&mut cli).unwrap();
                assert_eq!(k, AEAD_FRAME, "no plaintext frames may traverse wire post-handshake");
                cap_clone.lock().unwrap().push(p.clone());
                write_frame(&mut srv, k, &p).unwrap();
                let (rk, rp) = read_frame(&mut srv).unwrap();
                assert_eq!(rk, AEAD_FRAME);
                write_frame(&mut cli, rk, &rp).unwrap();
            }
        });

        let mut s = TcpStream::connect(tap_addr).unwrap();
        let (_, _, mut sealer, mut opener) = client_handshake(&mut s, Some(&vk)).unwrap();

        let strip = Mat::from_vec(8, 2, vec![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]);
        let mut load = 99u64.to_le_bytes().to_vec();
        put_mat(&mut load, &strip);
        sealer.write_encrypted(&mut s, LOAD, &load).unwrap();
        let (lk, _) = opener.read_encrypted(&mut s).unwrap();
        assert_eq!(lk, LOADED);

        // Construct a highly distinctive 16-word marker query matrix.
        let q = Mat::from_vec(2, 8, vec![
            0x11223344, 0x22334455, 0x33445566, 0x44556677,
            0x55667788, 0x66778899, 0x0708090A, 0x0B0C0D0E,
            0x12345678, 0x23456789, 0x3456789A, 0x456789AB,
            0x56789ABC, 0x6789ABCD, 0x01020304, 0x05060708,
        ]);
        let ctx = query_context(123, &q);
        let mut qpay = 99u64.to_le_bytes().to_vec();
        qpay.extend_from_slice(&ctx);
        put_mat(&mut qpay, &q);
        sealer.write_encrypted(&mut s, QUERY, &qpay).unwrap();
        let (ak, ap) = opener.read_encrypted(&mut s).unwrap();
        assert_eq!(ak, ANSWER);
        let ans = decode_answer(&ap).unwrap();
        assert_eq!(ans.to_mat(), ColumnFountain::respond(&strip, &q));

        // Verify the captured wiretap bytes contain neither the raw query matrix nor the raw context!
        let frames = captured.lock().unwrap();
        assert_eq!(frames.len(), 2);
        let mut raw_q_bytes = Vec::new();
        for &w in &q.d {
            raw_q_bytes.extend_from_slice(&w.to_le_bytes());
        }
        assert!(
            !frames[1].windows(raw_q_bytes.len()).any(|w| w == raw_q_bytes.as_slice()),
            "raw query matrix bytes must NEVER appear on the wire"
        );
        assert!(
            !frames[1].windows(ctx.len()).any(|w| w == ctx.as_slice()),
            "raw query context must NEVER appear in cleartext on the wire"
        );
    }

    #[test]
    fn frame_reader_caps_at_16mib_and_rejects_truncated_headers() {
        let mut oversized = Vec::new();
        oversized.extend_from_slice(MAGIC);
        oversized.push(AEAD_FRAME);
        oversized.extend_from_slice(&((MAX_FRAME as u32) + 1).to_le_bytes());
        let mut cursor = io::Cursor::new(oversized);
        let err = read_frame(&mut cursor).unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::InvalidData);
        assert!(err.to_string().contains("frame too large"));

        // Header claims exact 16 MiB but sends 0 payload bytes -> EOF without 16 MiB allocation.
        let mut trunc = Vec::new();
        trunc.extend_from_slice(MAGIC);
        trunc.push(AEAD_FRAME);
        trunc.extend_from_slice(&(MAX_FRAME as u32).to_le_bytes());
        let mut cursor = io::Cursor::new(trunc);
        let err = read_frame(&mut cursor).unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::UnexpectedEof);
    }

    #[test]
    fn hex_verifying_key_roundtrip_and_pinned_endpoint_parser() {
        let sk = SigningKey::from_bytes(&[0x77u8; 32]);
        let vk = sk.verifying_key();
        let hex = encode_verifying_key_hex(&vk);
        assert_eq!(hex.len(), 64);
        assert_eq!(decode_verifying_key_hex(&hex).unwrap(), vk);
        let spec = format!("127.0.0.1:9000@{hex}");
        let (addr, parsed) = parse_pinned_endpoint(&spec).unwrap();
        assert_eq!(addr, "127.0.0.1:9000");
        assert_eq!(parsed, vk);
        assert!(parse_pinned_endpoint("127.0.0.1:9000").is_err());
    }
}
