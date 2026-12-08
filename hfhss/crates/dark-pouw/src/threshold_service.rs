// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Settled terminal Q5 decryption as a three-custodian network service.
//!
//! # Roles
//!
//! - **Custodian daemon** (`--threshold-q5 --config C`), one per host. It is provisioned with its own
//!   Ed448 identity, its two pair keys, the registered `PTQ1_0` weight and a durable state directory.
//!   From these it derives only its own hints `U_{id, peer} = S_{id, peer} W`, its own `Ext2` MAC key
//!   shares and its own session journal and row ledger. It never holds the third pair key.
//! - **Owner client** (`--threshold-client --config C --job J --product P`). It holds the owner
//!   identity, the ciphertext `(A, B_c)` and the miner's product `(Y, Z)`. It holds no key share and
//!   receives the plaintext only after three matching replies.
//! - **Miner.** It sees `B_c` and `W` and returns `(Y, Z)`. Its bytes are untrusted: every custodian
//!   runs [`settle_q5_lift`] on them before any secret is used.
//!
//! # Channels
//!
//! Every connection, Unix or TCP, starts with one handshake: an ephemeral X448 exchange, Ed448
//! signatures of both pinned identities over the transcript, and directional AES-256-GCM-SIV frame
//! keys derived from the shared secret and the transcript. A custodian pair also mixes its pair key
//! into the derivation. The transcript binds the two roles and, between custodians, the session
//! identifier. A frame read before authentication is capped at [`MAX_HANDSHAKE_FRAME_BYTES`].
//!
//! # Session
//!
//! 1. The client sends the 124-byte job header to each custodian. A custodian checks the key
//!    identifier, the registered shape and the entry cap, then acknowledges.
//! 2. The client streams `A` and `B_c` as signed 40-bit residues and `(Y, Z)` as 12-byte entries, in
//!    frames of at most [`STREAM_FRAME_BYTES`]. Every frame length is fixed by the header.
//! 3. Each custodian settles the lift locally and reads its remaining row budget.
//! 4. The custodians connect pairwise for this session, exchange their verdicts and compare the
//!    settled statement. Any disagreement ends the session with no nonce reserved and no row charged.
//! 5. They reserve the nonce, charge the rows and run the `Ext2(p61) x Ext2(m61)` rounding of
//!    [`NetworkedExt2Custodian`]. Each returns the plaintext or an abort code to the client.

use crate::bonsai_ternary_pouw::{settle_q5_lift, IntWeight, D_LWE5, SAMPLE_CAP5};
use crate::pouw_receipt::{decode_signed_i40, encode_bc_row_i40};
use crate::proof_freivalds::{signed_operand_digest, Settled};
use crate::threshold_decrypt::{
    client_collect_threshold_decrypt, q5_rows_remaining, recover_q5_pre_hint_lease, BonsaiHintCustodianKey,
    NetworkedExt2Custodian, Q5DecryptionContext, ThresholdDecryptError, ThresholdDecryptParams,
    ThresholdLink, ThresholdMesh, ThresholdStream, MAX_HANDSHAKE_FRAME_BYTES,
};
use crate::vulkan_miner::{Ptq1Weight, PTQ1_BLOCK_BYTES, TILE};
use crate::xof::{ds, Digest, Ts};
use dregg_id::ed448::{self, Ed448Signature, Ed448SigningKey, Ed448VerifyingKey};
use dregg_id::x448::{X448Public, X448Secret, X448_LEN};
use rand_core::{OsRng, RngCore};
use serde::Deserialize;
use std::io::Write;
use std::net::{TcpListener, TcpStream, ToSocketAddrs};
use std::os::unix::fs::{FileTypeExt, OpenOptionsExt, PermissionsExt};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

type Error = ThresholdDecryptError;

/// Handshake role of the owner client; custodians are `0..3`.
const ROLE_OWNER: u8 = 3;
const HELLO_MAGIC: &[u8; 8] = b"HTQ5HS\x01\x00";
const HELLO_BYTES: usize = 8 + 2 + 32 + X448_LEN;
const JOB_MAGIC: &[u8; 4] = b"Q5J1";
const PRODUCT_MAGIC: &[u8; 4] = b"Q5P1";
const WEIGHT_MAGIC: &[u8; 4] = b"Q5W1";
const OUTPUT_MAGIC: &[u8; 4] = b"Q5M1";
/// Size of the job header, on the wire and at the start of a job file.
pub const JOB_HEADER_BYTES: usize = 4 + 3 * 32 + 4 * 4 + 8;
/// Largest plaintext frame of a streamed section.
pub const STREAM_FRAME_BYTES: usize = 1 << 20;
/// Cap on `rows * (D_LWE5 + k + 2 n)`. A custodian allocates nothing for a header above it. At the
/// widest Bonsai shape (`5120 x 34816`) it admits 108 rows per session.
pub const MAX_SESSION_ENTRIES: usize = 1 << 23;
const PRODUCT_ENTRY_BYTES: usize = 12;
const MAX_CONNECTIONS: usize = 32;
const MAX_PARKED: usize = 8;
const HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(10);
const LINK_TIMEOUT: Duration = Duration::from_secs(60);
const RENDEZVOUS_TIMEOUT: Duration = Duration::from_secs(30);
const CLIENT_REPLY_TIMEOUT: Duration = Duration::from_secs(900);

/// RFC 8032 Ed448 seed of a custodian or owner identity.
pub type IdentitySeed = [u8; ed448::SECRET_KEY_LEN];
/// Canonical RFC 8032 Ed448 verifying key of a custodian or owner identity.
pub type IdentityKey = [u8; ed448::PUBLIC_KEY_LEN];

fn transport(what: impl std::fmt::Display) -> Error {
    Error::Transport(what.to_string())
}

// ---------------------------------------------------------------------------------------------------------
// Endpoints
// ---------------------------------------------------------------------------------------------------------

/// `tcp://host:port` or `unix:/path/to/socket`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Endpoint {
    Tcp(String),
    Unix(PathBuf),
}

impl Endpoint {
    pub fn parse(text: &str) -> Result<Self, String> {
        if let Some(addr) = text.strip_prefix("tcp://").filter(|a| !a.is_empty()) {
            Ok(Self::Tcp(addr.into()))
        } else if let Some(path) = text.strip_prefix("unix:").filter(|p| !p.is_empty()) {
            Ok(Self::Unix(path.into()))
        } else {
            Err(format!("endpoint {text:?} is neither tcp://host:port nor unix:/path"))
        }
    }

    fn connect(&self) -> Result<ThresholdStream, Error> {
        match self {
            Self::Unix(path) => UnixStream::connect(path).map(Into::into)
                .map_err(|e| transport(format!("connect {}: {e}", path.display()))),
            Self::Tcp(addr) => {
                let mut last = transport(format!("{addr} resolves to no address"));
                for sock in addr.to_socket_addrs().map_err(|e| transport(format!("resolve {addr}: {e}")))? {
                    match TcpStream::connect_timeout(&sock, HANDSHAKE_TIMEOUT) {
                        Ok(stream) => return Ok(stream.into()),
                        Err(e) => last = transport(format!("connect {addr}: {e}")),
                    }
                }
                Err(last)
            }
        }
    }
}

enum Listener {
    Tcp(TcpListener),
    Unix(UnixListener),
}

impl Listener {
    fn bind(endpoint: &Endpoint) -> Result<Self, String> {
        match endpoint {
            Endpoint::Tcp(addr) => TcpListener::bind(addr).map(Self::Tcp).map_err(|e| format!("bind {addr}: {e}")),
            Endpoint::Unix(path) => {
                let dir = path.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
                if dir.metadata().map_err(|e| e.to_string())?.permissions().mode() & 0o077 != 0 {
                    return Err("a Unix endpoint requires an owner-private directory".into());
                }
                // A socket left by an earlier run of this daemon is not a live listener.
                if path.symlink_metadata().is_ok_and(|m| m.file_type().is_socket()) {
                    std::fs::remove_file(path).map_err(|e| e.to_string())?;
                }
                UnixListener::bind(path).map(Self::Unix).map_err(|e| format!("bind {}: {e}", path.display()))
            }
        }
    }

    fn accept(&self) -> std::io::Result<ThresholdStream> {
        Ok(match self {
            Self::Tcp(l) => l.accept()?.0.into(),
            Self::Unix(l) => l.accept()?.0.into(),
        })
    }
}

// ---------------------------------------------------------------------------------------------------------
// Authenticated key exchange
// ---------------------------------------------------------------------------------------------------------

struct Hello {
    from: u8,
    to: u8,
    session: Digest,
    ephemeral: [u8; X448_LEN],
    bytes: Vec<u8>,
}

fn role_key(keys: &[Ed448VerifyingKey; 4], role: u8) -> Result<&Ed448VerifyingKey, Error> {
    keys.get(role as usize).ok_or(Error::InvalidParams("unknown handshake role"))
}

fn handshake_signature_input(th: &Digest, responder: bool) -> Vec<u8> {
    let mut msg = b"hfhss/threshold-q5/handshake/v1/".to_vec();
    msg.extend_from_slice(if responder { b"responder" } else { b"initiator" });
    msg.extend_from_slice(th);
    msg
}

/// Transcript hash and the two frame keys `(initiator to responder, responder to initiator)`.
fn channel_keys(
    hello: &[u8], responder_ephemeral: &[u8; X448_LEN], secret: &X448Secret, peer_ephemeral: &[u8; X448_LEN],
    pair_key: &Digest,
) -> Result<(Digest, Digest, Digest), Error> {
    let shared = secret.diffie_hellman(&X448Public(*peer_ephemeral))
        .map_err(|_| transport("handshake: low-order ephemeral key"))?;
    let mut th = Ts::new(ds::KEYGEN);
    th.absorb(b"hfhss/threshold-q5/transcript/v1").absorb(hello).absorb(responder_ephemeral);
    let th = th.digest();
    let key = |direction: u8| {
        let mut kdf = Ts::new(ds::KEYGEN);
        kdf.absorb(b"hfhss/threshold-q5/channel/v1").absorb(&shared).absorb(pair_key).absorb(&th).absorb(&[direction]);
        kdf.digest()
    };
    Ok((th, key(0), key(1)))
}

/// Fresh ephemeral X448 secret from OS entropy.
fn ephemeral_secret() -> Result<X448Secret, Error> {
    let mut bytes = [0u8; X448_LEN];
    OsRng.try_fill_bytes(&mut bytes).map_err(|_| Error::EntropyUnavailable)?;
    Ok(X448Secret::from_bytes(bytes))
}

fn check_signature(key: &Ed448VerifyingKey, th: &Digest, responder: bool, frame: &[u8]) -> Result<(), Error> {
    let signature = Ed448Signature::from_slice(frame).map_err(|_| transport("handshake: malformed signature"))?;
    key.verify_strict(&handshake_signature_input(th, responder), &signature)
        .map_err(|_| transport("handshake: peer identity rejected"))
}

/// Dial `endpoint` as role `from` and return a link keyed to role `to`'s pinned identity.
fn initiate(
    endpoint: &Endpoint, from: u8, to: u8, session: &Digest, identity: &Ed448SigningKey, peer: &Ed448VerifyingKey,
    pair_key: &Digest,
) -> Result<ThresholdLink, Error> {
    let mut link = ThresholdLink::new(endpoint.connect()?);
    link.set_timeouts(HANDSHAKE_TIMEOUT)?;
    let deadline = Instant::now() + HANDSHAKE_TIMEOUT;
    let secret = ephemeral_secret()?;
    let mut hello = HELLO_MAGIC.to_vec();
    hello.extend_from_slice(&[from, to]);
    hello.extend_from_slice(session);
    hello.extend_from_slice(&secret.public_key().0);
    link.send(&hello)?;
    let theirs: [u8; X448_LEN] =
        link.recv_bounded_until(X448_LEN, deadline)?.try_into().map_err(|_| transport("handshake: malformed reply"))?;
    let (th, tx, rx) = channel_keys(&hello, &theirs, &secret, &theirs, pair_key)?;
    link.set_keys(tx, rx);
    check_signature(peer, &th, true, &link.recv_bounded_until(ed448::SIGNATURE_LEN, deadline)?)?;
    link.send(&identity.sign(&handshake_signature_input(&th, false)).0)?;
    Ok(link)
}

fn read_hello(link: &mut ThresholdLink, deadline: Instant) -> Result<Hello, Error> {
    let bytes = link.recv_bounded_until(MAX_HANDSHAKE_FRAME_BYTES, deadline)?;
    if bytes.len() != HELLO_BYTES || &bytes[..8] != HELLO_MAGIC {
        return Err(transport("handshake: malformed hello"));
    }
    Ok(Hello {
        from: bytes[8],
        to: bytes[9],
        session: bytes[10..42].try_into().unwrap(),
        ephemeral: bytes[42..HELLO_BYTES].try_into().unwrap(),
        bytes,
    })
}

fn respond(
    link: &mut ThresholdLink, hello: &Hello, identity: &Ed448SigningKey, peer: &Ed448VerifyingKey, pair_key: &Digest,
    deadline: Instant,
) -> Result<(), Error> {
    let secret = ephemeral_secret()?;
    let mine = secret.public_key().0;
    let (th, rx, tx) = channel_keys(&hello.bytes, &mine, &secret, &hello.ephemeral, pair_key)?;
    link.send(&mine)?;
    link.set_keys(tx, rx);
    link.send(&identity.sign(&handshake_signature_input(&th, true)).0)?;
    check_signature(peer, &th, false, &link.recv_bounded_until(ed448::SIGNATURE_LEN, deadline)?)
}

// ---------------------------------------------------------------------------------------------------------
// Job, product and weight encodings
// ---------------------------------------------------------------------------------------------------------

/// The owner's statement: job and key identifiers, a fresh nonce, the scale, and the ciphertext
/// `(A, B_c)` as centered residues, row-major.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Q5Job {
    pub job: Digest,
    pub key_id: Digest,
    pub nonce: Digest,
    pub rows: usize,
    pub k: usize,
    pub n: usize,
    pub delta_bits: u32,
    pub m_bias: u64,
    /// `rows x D_LWE5`.
    pub a_pub: Vec<i64>,
    /// `rows x k`.
    pub bc: Vec<i64>,
}

/// A parsed job header with every size derived from it.
struct Header {
    job: Digest,
    nonce: Digest,
    rows: usize,
    params: ThresholdDecryptParams,
    a_bytes: usize,
    bc_bytes: usize,
    product_bytes: usize,
}

impl Q5Job {
    pub fn header(&self) -> Result<[u8; JOB_HEADER_BYTES], String> {
        let dim = |v: usize| u32::try_from(v).map_err(|_| "job dimension exceeds 32 bits".to_string());
        let mut out = Vec::with_capacity(JOB_HEADER_BYTES);
        out.extend_from_slice(JOB_MAGIC);
        for digest in [&self.job, &self.key_id, &self.nonce] {
            out.extend_from_slice(digest);
        }
        for v in [dim(self.rows)?, dim(self.k)?, dim(self.n)?, self.delta_bits] {
            out.extend_from_slice(&v.to_le_bytes());
        }
        out.extend_from_slice(&self.m_bias.to_le_bytes());
        Ok(out.try_into().unwrap())
    }

    fn sections(&self) -> Result<(Vec<u8>, Vec<u8>), String> {
        if self.rows.checked_mul(D_LWE5) != Some(self.a_pub.len()) || self.rows.checked_mul(self.k) != Some(self.bc.len()) {
            return Err("job matrices do not match the header".into());
        }
        let pack = |v: &[i64]| encode_bc_row_i40(v).ok_or("ciphertext entry outside 40 bits".to_string());
        Ok((pack(&self.a_pub)?, pack(&self.bc)?))
    }

    /// Job file: the header, then `A` and `B_c` as little-endian signed 40-bit entries.
    pub fn encode(&self) -> Result<Vec<u8>, String> {
        let (a, bc) = self.sections()?;
        Ok([self.header()?.as_slice(), &a, &bc].concat())
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, String> {
        let head = bytes.get(..JOB_HEADER_BYTES).ok_or("job file shorter than its header")?;
        if &head[..4] != JOB_MAGIC {
            return Err("job file magic is not Q5J1".into());
        }
        let digest = |i: usize| -> Digest { head[4 + 32 * i..36 + 32 * i].try_into().unwrap() };
        let word = |i: usize| u32::from_le_bytes(head[100 + 4 * i..104 + 4 * i].try_into().unwrap());
        let (rows, k, n) = (word(0) as usize, word(1) as usize, word(2) as usize);
        let a_len = rows.checked_mul(D_LWE5).ok_or("job too large")?;
        let bc_len = rows.checked_mul(k).ok_or("job too large")?;
        let body = &bytes[JOB_HEADER_BYTES..];
        if a_len.checked_add(bc_len).and_then(|e| e.checked_mul(5)) != Some(body.len()) {
            return Err("job file length does not match its header".into());
        }
        let unpack = |b: &[u8]| b.chunks_exact(5).map(decode_signed_i40).collect::<Vec<i64>>();
        Ok(Self {
            job: digest(0), key_id: digest(1), nonce: digest(2), rows, k, n,
            delta_bits: word(3), m_bias: u64::from_le_bytes(head[116..124].try_into().unwrap()),
            a_pub: unpack(&body[..5 * a_len]), bc: unpack(&body[5 * a_len..]),
        })
    }
}

/// The miner's product `Y = B_c W mod Q5` (centered) and lift `Z` with `B_c W = Y + Q5 Z`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Q5Product {
    pub y: Vec<i64>,
    pub z: Vec<i32>,
}

impl Q5Product {
    fn entries(&self) -> Result<Vec<u8>, String> {
        if self.y.len() != self.z.len() {
            return Err("product and lift lengths differ".into());
        }
        let mut out = Vec::with_capacity(PRODUCT_ENTRY_BYTES * self.y.len());
        for (y, z) in self.y.iter().zip(&self.z) {
            out.extend_from_slice(&y.to_le_bytes());
            out.extend_from_slice(&z.to_le_bytes());
        }
        Ok(out)
    }

    fn from_entries(bytes: &[u8]) -> Self {
        let (y, z) = bytes.chunks_exact(PRODUCT_ENTRY_BYTES).map(|e| (
            i64::from_le_bytes(e[..8].try_into().unwrap()),
            i32::from_le_bytes(e[8..].try_into().unwrap()),
        )).unzip();
        Self { y, z }
    }

    /// Product file: `Q5P1`, then one `(i64 Y, i32 Z)` little-endian entry per output, row-major.
    pub fn encode(&self) -> Result<Vec<u8>, String> {
        Ok([PRODUCT_MAGIC.as_slice(), &self.entries()?].concat())
    }

    /// Decode a product file that must hold exactly `len` entries.
    pub fn decode(bytes: &[u8], len: usize) -> Result<Self, String> {
        let body = bytes.strip_prefix(PRODUCT_MAGIC).ok_or("product file magic is not Q5P1")?;
        if len.checked_mul(PRODUCT_ENTRY_BYTES) != Some(body.len()) {
            return Err("product file length does not match the job".into());
        }
        Ok(Self::from_entries(body))
    }
}

/// Weight file: `Q5W1`, `k` and `n` as `u32`, the `PTQ1_0` blocks column-major by output channel, then
/// one scale byte per block.
pub fn encode_weight_file(w: &Ptq1Weight) -> Vec<u8> {
    let mut out = WEIGHT_MAGIC.to_vec();
    out.extend_from_slice(&(w.k as u32).to_le_bytes());
    out.extend_from_slice(&(w.n as u32).to_le_bytes());
    out.extend_from_slice(&w.blocks);
    out.extend(w.q.iter().map(|&q| q as u8));
    out
}

/// Decode a weight file into the input-major integer matrix `W_int[k, n] = trit * scale`.
pub fn decode_weight_file(bytes: &[u8]) -> Result<IntWeight, String> {
    let head = bytes.get(..12).filter(|h| &h[..4] == WEIGHT_MAGIC).ok_or("weight file magic is not Q5W1")?;
    let k = u32::from_le_bytes(head[4..8].try_into().unwrap()) as usize;
    let n = u32::from_le_bytes(head[8..12].try_into().unwrap()) as usize;
    if k == 0 || n == 0 || k % TILE != 0 {
        return Err(format!("weight shape {k} x {n} is not a positive multiple of {TILE} rows"));
    }
    let blocks = (k / TILE).checked_mul(n).ok_or("weight too large")?;
    let block_bytes = blocks.checked_mul(PTQ1_BLOCK_BYTES).ok_or("weight too large")?;
    if block_bytes.checked_add(blocks) != Some(bytes.len() - 12) {
        return Err("weight file length does not match its header".into());
    }
    let q: Vec<i8> = bytes[12 + block_bytes..].iter().map(|&b| b as i8).collect();
    if q.iter().any(|&s| s < 1) {
        return Err("weight scale outside 1..=127".into());
    }
    let packed = Ptq1Weight { k, n, blocks: bytes[12..12 + block_bytes].to_vec(), q };
    let rows = crate::par::par_map(k, |kk| (0..n).map(|col| packed.int_at(kk, col)).collect::<Vec<i8>>());
    IntWeight::from_integers(k, n, rows.concat()).ok_or("invalid weight shape".into())
}

fn session_id(header: &[u8]) -> Digest {
    let mut h = Ts::new(ds::KEYGEN);
    h.absorb(b"hfhss/threshold-q5/session/v1").absorb(header);
    h.digest()
}

fn send_section(link: &mut ThresholdLink, bytes: &[u8]) -> Result<(), Error> {
    bytes.chunks(STREAM_FRAME_BYTES).try_for_each(|frame| link.send(frame))
}

/// Receive a section of exactly `total` bytes. Each frame must have the one length the header implies.
fn recv_section(link: &mut ThresholdLink, total: usize) -> Result<Vec<u8>, Error> {
    let mut out = Vec::with_capacity(total);
    while out.len() < total {
        let want = (total - out.len()).min(STREAM_FRAME_BYTES);
        let frame = link.recv_bounded(want)?;
        if frame.len() != want {
            return Err(Error::DimensionMismatch);
        }
        out.extend_from_slice(&frame);
    }
    Ok(out)
}

// ---------------------------------------------------------------------------------------------------------
// Provisioning
// ---------------------------------------------------------------------------------------------------------

fn read_private(path: &Path) -> Result<Vec<u8>, String> {
    let meta = path.metadata().map_err(|e| format!("{}: {e}", path.display()))?;
    if meta.permissions().mode() & 0o077 != 0 {
        return Err(format!("{} holds secrets and must not be readable by group or others", path.display()));
    }
    std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))
}

fn private_json<T: serde::de::DeserializeOwned>(path: &Path) -> Result<T, String> {
    serde_json::from_slice(&read_private(path)?).map_err(|e| format!("{}: {e}", path.display()))
}

/// A 57-byte Ed448 seed or verifying key, carried in JSON as an array of byte values.
fn bytes57(what: &str, bytes: &[u8]) -> Result<[u8; 57], String> {
    bytes.try_into().map_err(|_| format!("{what} is {} bytes, not 57", bytes.len()))
}

fn verifying_key(bytes: &[u8]) -> Result<Ed448VerifyingKey, String> {
    Ed448VerifyingKey::from_bytes(bytes57("verifying key", bytes)?)
        .map_err(|_| "invalid Ed448 verifying key".to_string())
}

/// Load the Ed448 seed at `path`, creating it from OS entropy with mode 0600 if it does not exist.
fn identity_at(path: &Path) -> Result<Ed448SigningKey, String> {
    if !path.exists() {
        let mut seed = [0u8; ed448::SECRET_KEY_LEN];
        OsRng.try_fill_bytes(&mut seed).map_err(|_| format!("{:?}", Error::EntropyUnavailable))?;
        // The array is moved into a key that zeroizes it on drop once it is written out.
        let seed = Ed448SigningKey::from_seed(seed);
        let mut file = std::fs::OpenOptions::new().write(true).create_new(true).mode(0o600).open(path)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        file.write_all(serde_json::to_string(seed.as_seed().as_slice()).unwrap().as_bytes())
            .and_then(|()| file.sync_all()).map_err(|e| e.to_string())?;
    }
    Ok(Ed448SigningKey::from_seed(bytes57("identity seed", &private_json::<Vec<u8>>(path)?)?))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CustodianConfig {
    custodian: usize,
    listen: String,
    /// Endpoints of the three custodians by id; the entry of this custodian is ignored.
    peers: [String; 3],
    /// Path of this custodian's Ed448 seed.
    identity: String,
    custodian_keys: [Vec<u8>; 3],
    owner_key: Vec<u8>,
    /// Pair keys by peer id; the entry of this custodian is zero.
    pair_keys: [Digest; 3],
    key_id: Digest,
    /// Path of the registered `Q5W1` weight file.
    weights: String,
    state_dir: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ClientConfig {
    custodians: [String; 3],
    /// Path of the owner's Ed448 seed.
    identity: String,
    custodian_keys: [Vec<u8>; 3],
}

// ---------------------------------------------------------------------------------------------------------
// Custodian
// ---------------------------------------------------------------------------------------------------------

/// Authenticated links from higher-numbered custodians waiting for the local session they belong to.
#[derive(Default)]
struct Rendezvous {
    parked: Mutex<Vec<(Digest, usize, ThresholdLink, Instant)>>,
    arrived: Condvar,
}

impl Rendezvous {
    fn park(&self, session: Digest, from: usize, link: ThresholdLink) {
        let mut parked = self.parked.lock().unwrap_or_else(|e| e.into_inner());
        parked.retain(|entry| entry.3.elapsed() < RENDEZVOUS_TIMEOUT);
        if parked.len() >= MAX_PARKED {
            parked.remove(0);
        }
        parked.push((session, from, link, Instant::now()));
        self.arrived.notify_all();
    }

    fn take(&self, session: &Digest, from: usize, deadline: Instant) -> Result<ThresholdLink, Error> {
        let mut parked = self.parked.lock().unwrap_or_else(|e| e.into_inner());
        loop {
            if let Some(at) = parked.iter().position(|entry| entry.0 == *session && entry.1 == from) {
                return Ok(parked.remove(at).2);
            }
            let left = deadline.checked_duration_since(Instant::now())
                .ok_or_else(|| transport(format!("custodian {from} did not join the session")))?;
            parked = self.arrived.wait_timeout(parked, left).unwrap_or_else(|e| e.into_inner()).0;
        }
    }
}

/// What a custodian holds after settling a job locally and before it uses any secret.
struct Preflight {
    a_pub: Vec<i64>,
    a_digest: Digest,
    context: Q5DecryptionContext,
    settled: Settled<Vec<i64>>,
}

/// One custodian: its own identity, its two pair keys, its own hints and its own durable state.
pub struct Custodian {
    id: usize,
    identity: Ed448SigningKey,
    /// Pinned identities of custodians `0..3` and, at index [`ROLE_OWNER`], the owner.
    roles: [Ed448VerifyingKey; 4],
    peers: [Option<Endpoint>; 3],
    pair_keys: [Digest; 3],
    weight: IntWeight,
    key: BonsaiHintCustodianKey,
    state: PathBuf,
    rendezvous: Rendezvous,
    /// The journal admits one in-flight session per key, so sessions run one at a time.
    turn: Mutex<()>,
    live: AtomicUsize,
    #[cfg(feature = "fault-injection")]
    tamper: Option<crate::threshold_decrypt::NetworkedTamper>,
}

struct LiveConnection<'a>(&'a AtomicUsize);

impl Drop for LiveConnection<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::SeqCst);
    }
}

impl Custodian {
    fn from_config(path: &Path) -> Result<(Self, Endpoint), String> {
        let cfg: CustodianConfig = private_json(path)?;
        let id = cfg.custodian;
        if id >= 3
            || cfg.pair_keys[id] != [0; 32]
            || cfg.pair_keys[(id + 1) % 3] == [0; 32]
            || cfg.pair_keys[(id + 2) % 3] == [0; 32]
            || cfg.pair_keys[(id + 1) % 3] == cfg.pair_keys[(id + 2) % 3]
        {
            return Err("invalid pair key configuration".into());
        }
        let identity = identity_at(Path::new(&cfg.identity))?;
        if identity.verifying_key().0.as_slice() != cfg.custodian_keys[id].as_slice() {
            return Err("the identity file does not match this custodian's pinned key".into());
        }
        let roles = [
            verifying_key(&cfg.custodian_keys[0])?, verifying_key(&cfg.custodian_keys[1])?,
            verifying_key(&cfg.custodian_keys[2])?, verifying_key(&cfg.owner_key)?,
        ];
        let mut peers = [None, None, None];
        for peer in (0..3).filter(|&peer| peer != id) {
            peers[peer] = Some(Endpoint::parse(&cfg.peers[peer])?);
        }
        let state = PathBuf::from(&cfg.state_dir);
        std::fs::create_dir_all(&state).map_err(|e| format!("{}: {e}", state.display()))?;
        recover_q5_pre_hint_lease(&state, id, &cfg.pair_keys).map_err(|e| format!("lease recovery: {e:?}"))?;
        let weight = decode_weight_file(&std::fs::read(&cfg.weights).map_err(|e| format!("{}: {e}", cfg.weights))?)?;
        let key = BonsaiHintCustodianKey::from_coheld_weight(id, cfg.key_id, &weight, cfg.pair_keys)
            .map_err(|e| format!("{e:?}"))?;
        Ok((Self {
            id, identity, roles, peers, pair_keys: cfg.pair_keys, weight, key, state,
            rendezvous: Rendezvous::default(), turn: Mutex::new(()), live: AtomicUsize::new(0),
            #[cfg(feature = "fault-injection")]
            tamper: None,
        }, Endpoint::parse(&cfg.listen)?))
    }

    fn serve(self: Arc<Self>, listener: Listener) -> Result<(), String> {
        loop {
            let stream = listener.accept().map_err(|e| format!("accept: {e}"))?;
            if self.live.fetch_add(1, Ordering::SeqCst) >= MAX_CONNECTIONS {
                self.live.fetch_sub(1, Ordering::SeqCst);
                continue;
            }
            let custodian = Arc::clone(&self);
            std::thread::spawn(move || {
                let _live = LiveConnection(&custodian.live);
                if let Err(why) = custodian.connection(stream) {
                    eprintln!("custodian {}: {why:?}", custodian.id);
                }
            });
        }
    }

    fn connection(&self, stream: ThresholdStream) -> Result<(), Error> {
        let mut link = ThresholdLink::new(stream);
        link.set_timeouts(HANDSHAKE_TIMEOUT)?;
        let deadline = Instant::now() + HANDSHAKE_TIMEOUT;
        let hello = read_hello(&mut link, deadline)?;
        if hello.to as usize != self.id {
            return Err(transport("handshake: addressed to another custodian"));
        }
        let from = hello.from as usize;
        if hello.from == ROLE_OWNER {
            respond(&mut link, &hello, &self.identity, role_key(&self.roles, ROLE_OWNER)?, &[0; 32], deadline)?;
            link.set_timeouts(LINK_TIMEOUT)?;
            self.session(link)
        } else if from < 3 && from > self.id {
            respond(&mut link, &hello, &self.identity, &self.roles[from], &self.pair_keys[from], deadline)?;
            link.set_timeouts(LINK_TIMEOUT)?;
            self.rendezvous.park(hello.session, from, link);
            Ok(())
        } else {
            Err(transport("handshake: unexpected initiator role"))
        }
    }

    /// Check a job header against the provisioned key before anything is allocated for its body.
    fn accept_header(&self, bytes: &[u8]) -> Result<Header, Error> {
        if bytes.len() != JOB_HEADER_BYTES || &bytes[..4] != JOB_MAGIC {
            return Err(Error::DimensionMismatch);
        }
        let digest = |i: usize| -> Digest { bytes[4 + 32 * i..36 + 32 * i].try_into().unwrap() };
        let word = |i: usize| u32::from_le_bytes(bytes[100 + 4 * i..104 + 4 * i].try_into().unwrap());
        let (rows, k, n) = (word(0) as usize, word(1) as usize, word(2) as usize);
        if digest(1) != self.key.key_id {
            return Err(Error::InvalidParams("job names another key"));
        }
        let entries = D_LWE5.checked_add(k).and_then(|e| e.checked_add(n.checked_mul(2)?))
            .and_then(|per_row| per_row.checked_mul(rows));
        if rows == 0 || k != self.weight.k || n != self.weight.n || rows as u64 > SAMPLE_CAP5
            || entries.is_none_or(|e| e > MAX_SESSION_ENTRIES)
        {
            return Err(Error::DimensionMismatch);
        }
        let params = ThresholdDecryptParams::q5(word(3), u64::from_le_bytes(bytes[116..124].try_into().unwrap()))?;
        Ok(Header {
            job: digest(0), nonce: digest(2), rows, params,
            a_bytes: rows * D_LWE5 * 5, bc_bytes: rows * k * 5, product_bytes: rows * n * PRODUCT_ENTRY_BYTES,
        })
    }

    /// Read the streamed body, settle the miner's product and check the row budget. No secret is read.
    fn preflight(&self, client: &mut ThresholdLink, header: &Header) -> Result<Preflight, Error> {
        let unpack = |bytes: Vec<u8>| bytes.chunks_exact(5).map(decode_signed_i40).collect::<Vec<i64>>();
        let a_pub = unpack(recv_section(client, header.a_bytes)?);
        let bc = unpack(recv_section(client, header.bc_bytes)?);
        let product = Q5Product::from_entries(&recv_section(client, header.product_bytes)?);
        let context = self.key.q5_settlement_context(&header.params, &header.job, header.rows, &a_pub)?;
        let settled = settle_q5_lift(&bc, &self.weight, &product.y, &product.z, header.rows, context.digest())
            .ok_or(Error::SettledStatementMismatch)?;
        if q5_rows_remaining(&self.state, self.id, self.pair_keys) < header.rows as u64 {
            return Err(Error::RowBudgetExhausted);
        }
        let a_digest = signed_operand_digest(&bc, header.rows, self.weight.k, crate::bonsai_ternary_pouw::H5);
        Ok(Preflight { a_pub, a_digest, context, settled })
    }

    /// Dial the lower-numbered custodians and collect the links the higher-numbered ones dialed in.
    fn connect_peers(&self, session: &Digest) -> Result<[Option<ThresholdLink>; 3], Error> {
        let deadline = Instant::now() + RENDEZVOUS_TIMEOUT;
        let mut links = [None, None, None];
        for peer in 0..self.id {
            let endpoint = self.peers[peer].as_ref().expect("peer endpoints are configured");
            let link = initiate(endpoint, self.id as u8, peer as u8, session, &self.identity,
                &self.roles[peer], &self.pair_keys[peer])?;
            link.set_timeouts(LINK_TIMEOUT)?;
            links[peer] = Some(link);
        }
        for peer in self.id + 1..3 {
            links[peer] = Some(self.rendezvous.take(session, peer, deadline)?);
        }
        Ok(links)
    }

    fn session(&self, mut client: ThresholdLink) -> Result<(), Error> {
        let header_bytes = client.recv_bounded(JOB_HEADER_BYTES)?;
        let header = match self.accept_header(&header_bytes) {
            Ok(header) => header,
            Err(why) => {
                client.send_abort(&why)?;
                return Err(why);
            }
        };
        client.send(&[1])?;
        let checked = self.preflight(&mut client, &header);
        let _turn = self.turn.lock().unwrap_or_else(|e| e.into_inner());
        let peers = match self.connect_peers(&session_id(&header_bytes)) {
            Ok(peers) => peers,
            Err(why) => {
                client.send_abort(&why)?;
                return Err(why);
            }
        };
        let mut mesh = ThresholdMesh::from_links(self.id, peers, client)?;
        // Every custodian reports its verdict before any of them reserves the nonce.
        if !mesh.broadcast_ok(checked.is_ok())? {
            let why = checked.err().unwrap_or(Error::PeerAborted { stage: "peer" });
            mesh.client.send_abort(&why)?;
            return Err(why);
        }
        let pre = checked?;
        if !mesh.agree_settled(&pre.settled, crate::bonsai_ternary_pouw::H5)? {
            let why = Error::SettledStatementMismatch;
            mesh.client.send_abort(&why)?;
            return Err(why);
        }
        #[cfg_attr(not(feature = "fault-injection"), allow(unused_mut))]
        let mut party = NetworkedExt2Custodian::new(self.id, mesh, self.pair_keys, &header.nonce, &self.state)?;
        #[cfg(feature = "fault-injection")]
        { party.tamper = self.tamper; }
        let result = party.decrypt_settled_q5_hints(
            &header.params, &self.key, &pre.settled, &pre.a_digest, &self.key.w_digest, &pre.context, &pre.a_pub,
        );
        party.send_client_result(&result)?;
        result.map(|_| ())
    }
}

// ---------------------------------------------------------------------------------------------------------
// Owner client
// ---------------------------------------------------------------------------------------------------------

/// The owner's side of the service. It holds no key share.
pub struct ThresholdClient {
    identity: Ed448SigningKey,
    custodians: [(Endpoint, Ed448VerifyingKey); 3],
}

impl ThresholdClient {
    pub fn new(
        identity_seed: &IdentitySeed, endpoints: [Endpoint; 3], custodian_keys: &[IdentityKey; 3],
    ) -> Result<Self, String> {
        let mut keys = custodian_keys.iter().map(|key| verifying_key(key));
        let mut endpoints = endpoints.into_iter();
        let mut next = || -> Result<(Endpoint, Ed448VerifyingKey), String> {
            Ok((endpoints.next().unwrap(), keys.next().unwrap()?))
        };
        Ok(Self { identity: Ed448SigningKey::from_seed(*identity_seed), custodians: [next()?, next()?, next()?] })
    }

    fn from_config(path: &Path) -> Result<Self, String> {
        let cfg: ClientConfig = private_json(path)?;
        let endpoint = |i: usize| Endpoint::parse(&cfg.custodians[i]);
        let key = |i: usize| bytes57("custodian key", &cfg.custodian_keys[i]);
        let seed = Ed448SigningKey::from_seed(bytes57("identity seed", &private_json::<Vec<u8>>(Path::new(&cfg.identity))?)?);
        Self::new(seed.as_seed(), [endpoint(0)?, endpoint(1)?, endpoint(2)?], &[key(0)?, key(1)?, key(2)?])
    }

    /// Submit one job and product to all three custodians and return the plaintext `rows x n`.
    pub fn decrypt(&self, job: &Q5Job, product: &Q5Product) -> Result<Vec<i64>, Error> {
        self.decrypt_each([(job, product); 3])
    }

    /// Submit a separate job and product to each custodian. Honest owners send three identical
    /// submissions; the custodians reject any other combination before reserving the nonce.
    pub fn decrypt_each(&self, submissions: [(&Q5Job, &Q5Product); 3]) -> Result<Vec<i64>, Error> {
        let len = submissions[0].1.y.len();
        let uploads: Vec<Result<ThresholdLink, Error>> = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..3).map(|id| {
                let (job, product) = submissions[id];
                scope.spawn(move || self.upload(id, job, product))
            }).collect();
            handles.into_iter().map(|h| h.join().unwrap_or_else(|_| Err(transport("upload thread panicked")))).collect()
        });
        let mut links = Vec::with_capacity(3);
        let mut refused = Vec::new();
        for upload in uploads {
            match upload {
                Ok(link) => links.push(link),
                Err(why) => refused.push(why),
            }
        }
        if !refused.is_empty() {
            let at = refused.iter().position(|e| !matches!(e, Error::Transport(_))).unwrap_or(0);
            return Err(refused.swap_remove(at));
        }
        let mut links: [ThresholdLink; 3] = links.try_into().map_err(|_| transport("missing custodian link"))?;
        client_collect_threshold_decrypt(&mut links, len).map(|(plaintext, _, _)| plaintext)
    }

    fn upload(&self, id: usize, job: &Q5Job, product: &Q5Product) -> Result<ThresholdLink, Error> {
        let malformed = |_| Error::DimensionMismatch;
        let header = job.header().map_err(malformed)?;
        let (a, bc) = job.sections().map_err(malformed)?;
        let entries = product.entries().map_err(malformed)?;
        let (endpoint, key) = &self.custodians[id];
        let mut link = initiate(endpoint, ROLE_OWNER, id as u8, &[0; 32], &self.identity, key, &[0; 32])?;
        link.set_timeouts(CLIENT_REPLY_TIMEOUT)?;
        link.send(&header)?;
        let reply = link.recv_bounded(8)?;
        if reply != [1] {
            // An abort frame is the custodian's process id, a zero tag and a three-byte code.
            return Err(match reply.get(4..).filter(|_| reply.len() == 8 && reply[4] == 0) {
                Some(code) => Error::from_wire(&code[1..]).unwrap_or_else(|e| e),
                None => transport("malformed header reply"),
            });
        }
        for section in [&a, &bc, &entries] {
            send_section(&mut link, section)?;
        }
        Ok(link)
    }
}

// ---------------------------------------------------------------------------------------------------------
// Command line
// ---------------------------------------------------------------------------------------------------------

/// Whether `args` select one of this module's entry points.
pub fn handles(args: &[String]) -> bool {
    args.iter().any(|a| matches!(a.as_str(), "--threshold-q5" | "--threshold-client" | "--threshold-identity"))
}

/// Run a custodian daemon, the owner client, or the identity helper.
///
/// - `--threshold-identity PATH` prints the Ed448 verifying key of the seed at `PATH` as a JSON
///   array, creating the seed with mode 0600 if the file does not exist.
/// - `--threshold-q5 --config PATH [--threads N]` serves one custodian until it is stopped. It prints
///   `READY` once it listens.
/// - `--threshold-client --config PATH --job PATH --product PATH [--out PATH]` submits one job and
///   prints the plaintext as a JSON array, or writes `Q5M1`, the row and column counts as `u32`, and
///   the little-endian `i64` plaintext to `--out`.
pub fn run(args: &[String]) -> Result<(), String> {
    let arg = |flag: &str| {
        args.windows(2).find(|a| a[0] == flag).map(|a| a[1].as_str()).ok_or_else(|| format!("missing {flag}"))
    };
    if let Ok(path) = arg("--threshold-identity") {
        let key = identity_at(Path::new(path))?.verifying_key().0;
        println!("{}", serde_json::to_string(key.as_slice()).map_err(|e| e.to_string())?);
        return Ok(());
    }
    if let Ok(threads) = arg("--threads") {
        crate::par::set_num_threads(threads.parse().map_err(|_| "invalid --threads")?);
    }
    let config = Path::new(arg("--config")?);
    if args.iter().any(|a| a == "--threshold-client") {
        let client = ThresholdClient::from_config(config)?;
        let job = Q5Job::decode(&std::fs::read(arg("--job")?).map_err(|e| e.to_string())?)?;
        let len = job.rows.checked_mul(job.n).ok_or("job too large")?;
        let product = Q5Product::decode(&std::fs::read(arg("--product")?).map_err(|e| e.to_string())?, len)?;
        let plaintext = client.decrypt(&job, &product).map_err(|e| format!("{e:?}"))?;
        return match arg("--out") {
            Ok(path) => {
                let mut out = OUTPUT_MAGIC.to_vec();
                out.extend_from_slice(&(job.rows as u32).to_le_bytes());
                out.extend_from_slice(&(job.n as u32).to_le_bytes());
                out.extend(plaintext.iter().flat_map(|v| v.to_le_bytes()));
                std::fs::write(path, out).map_err(|e| e.to_string())
            }
            Err(_) => {
                println!("{}", serde_json::to_string(&plaintext).map_err(|e| e.to_string())?);
                Ok(())
            }
        };
    }
    #[cfg_attr(not(feature = "fault-injection"), allow(unused_mut))]
    let (mut custodian, endpoint) = Custodian::from_config(config)?;
    #[cfg(feature = "fault-injection")]
    if let Ok(spec) = arg("--tamper") {
        custodian.tamper = Some(crate::threshold_decrypt::parse_networked_tamper(spec).ok_or("invalid --tamper")?);
    }
    let listener = Listener::bind(&endpoint)?;
    println!("READY");
    std::io::stdout().flush().map_err(|e| e.to_string())?;
    Arc::new(custodian).serve(listener)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn linked() -> (ThresholdLink, ThresholdLink) {
        let (a, b) = UnixStream::pair().unwrap();
        (ThresholdLink::new(a), ThresholdLink::new(b))
    }

    /// Run a handshake over a socket pair; `expect` is what the responder pins for the initiator.
    fn handshake(initiator: &Ed448SigningKey, expect: &Ed448VerifyingKey, pair: (&Digest, &Digest)) -> (Result<(), Error>, Result<ThresholdLink, Error>) {
        let responder = Ed448SigningKey::from_seed([2; ed448::SECRET_KEY_LEN]);
        let responder_key = responder.verifying_key();
        let dir = std::env::temp_dir().join(format!("q5hs-{}-{:?}", std::process::id(), std::thread::current().id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir(&dir).unwrap();
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).unwrap();
        let endpoint = Endpoint::Unix(dir.join("s"));
        let Listener::Unix(listener) = Listener::bind(&endpoint).unwrap() else { unreachable!() };
        let out = std::thread::scope(|scope| {
            let server = scope.spawn(|| {
                let mut link = ThresholdLink::new(listener.accept().unwrap().0);
                link.set_timeouts(HANDSHAKE_TIMEOUT)?;
                let deadline = Instant::now() + HANDSHAKE_TIMEOUT;
                let hello = read_hello(&mut link, deadline)?;
                respond(&mut link, &hello, &responder, expect, pair.1, deadline)
            });
            let client = initiate(&endpoint, 1, 0, &[9; 32], initiator, &responder_key, pair.0);
            (server.join().unwrap(), client)
        });
        std::fs::remove_dir_all(&dir).unwrap();
        out
    }

    #[test]
    fn handshake_requires_the_pinned_identity_and_the_pair_key() {
        let initiator = Ed448SigningKey::from_seed([1; ed448::SECRET_KEY_LEN]);
        let pinned = initiator.verifying_key();
        let (server, client) = handshake(&initiator, &pinned, (&[7; 32], &[7; 32]));
        assert!(server.is_ok() && client.is_ok_and(|link| link.is_encrypted()));
        // An initiator signing with another identity is refused by the responder.
        let (server, _) = handshake(&Ed448SigningKey::from_seed([3; ed448::SECRET_KEY_LEN]), &pinned, (&[7; 32], &[7; 32]));
        assert!(matches!(server, Err(Error::Transport(m)) if m.contains("identity rejected")));
        // The two ends derive different frame keys from different pair keys.
        let (server, client) = handshake(&initiator, &pinned, (&[7; 32], &[8; 32]));
        assert!(server.is_err() && client.is_err());
    }

    #[test]
    fn handshake_deadline_is_absolute_across_dribbled_partial_reads() {
        let (mut raw, rx) = UnixStream::pair().unwrap();
        let mut link = ThresholdLink::new(rx);
        link.set_timeouts(Duration::from_millis(50)).unwrap();
        let mut frame = (HELLO_BYTES as u64).to_le_bytes().to_vec();
        frame.resize(8 + HELLO_BYTES, 0);
        let outcome = std::thread::scope(|scope| {
            scope.spawn(move || {
                for byte in frame {
                    if raw.write_all(&[byte]).is_err() {
                        break;
                    }
                    std::thread::sleep(Duration::from_millis(5));
                }
            });
            let out = read_hello(&mut link, Instant::now() + Duration::from_millis(60));
            drop(link);
            out
        });
        assert!(matches!(outcome, Err(Error::Transport(m)) if m.contains("deadline expired")));
    }

    #[test]
    fn stream_sections_reject_oversized_and_short_frames() {
        let (mut tx, mut rx) = linked();
        // A hello longer than the handshake cap is refused from its length prefix.
        tx.send(&vec![0; MAX_HANDSHAKE_FRAME_BYTES + 1]).unwrap();
        assert!(matches!(read_hello(&mut rx, Instant::now() + HANDSHAKE_TIMEOUT), Err(Error::Transport(m)) if m.contains("exceeds cap")));
        let (mut tx, mut rx) = linked();
        tx.send(&[0; HELLO_BYTES - 1]).unwrap();
        assert!(matches!(read_hello(&mut rx, Instant::now() + HANDSHAKE_TIMEOUT), Err(Error::Transport(m)) if m.contains("malformed hello")));
        // A section frame must have exactly the length the header fixes.
        let (mut tx, mut rx) = linked();
        tx.send(&[0; 9]).unwrap();
        assert_eq!(recv_section(&mut rx, 10), Err(Error::DimensionMismatch));
        let (mut tx, mut rx) = linked();
        tx.send(&[0; 11]).unwrap();
        assert!(matches!(recv_section(&mut rx, 10), Err(Error::Transport(m)) if m.contains("exceeds cap")));
        let (mut tx, mut rx) = linked();
        let body: Vec<u8> = (0..STREAM_FRAME_BYTES + 5).map(|i| i as u8).collect();
        std::thread::scope(|scope| {
            scope.spawn(|| send_section(&mut tx, &body).unwrap());
            assert_eq!(recv_section(&mut rx, body.len()).unwrap(), body);
        });
    }

    #[test]
    fn job_product_and_weight_files_round_trip_and_reject_wrong_lengths() {
        let job = Q5Job {
            job: [1; 32], key_id: [2; 32], nonce: [3; 32], rows: 2, k: 128, n: 3, delta_bits: 18, m_bias: 500_000,
            a_pub: (0..2 * D_LWE5 as i64).map(|v| v * 150_000_001 - (1 << 38)).collect(),
            bc: (0..256).map(|v| (1 << 38) - v * 1_000_003).collect(),
        };
        let bytes = job.encode().unwrap();
        assert_eq!(bytes.len(), JOB_HEADER_BYTES + 5 * (2 * D_LWE5 + 256));
        assert_eq!(Q5Job::decode(&bytes).unwrap(), job);
        assert!(Q5Job::decode(&bytes[..bytes.len() - 1]).is_err());
        assert!(Q5Job { bc: vec![1 << 39; 256], ..job.clone() }.encode().is_err());
        let product = Q5Product { y: vec![-5, 6, i64::MIN, 7, 8, 9], z: vec![1, -2, 3, i32::MIN, 5, 6] };
        let bytes = product.encode().unwrap();
        assert_eq!(Q5Product::decode(&bytes, 6).unwrap(), product);
        assert!(Q5Product::decode(&bytes, 5).is_err());

        let (k, n) = (256, 5);
        let w: Vec<i8> = (0..k * n).map(|i| {
            let (kk, col) = (i / n, i % n);
            ((kk * 7 + col * 3) % 3) as i8 - 1
        }).zip(0..).map(|(trit, i): (i8, usize)| trit * (1 + ((i / n) / TILE + i % n) as i8)).collect();
        let packed = Ptq1Weight::from_int_weight(&w, k, n).unwrap();
        let file = encode_weight_file(&packed);
        let decoded = decode_weight_file(&file).unwrap();
        assert_eq!((decoded.k, decoded.n, &decoded.w), (k, n, &w));
        assert!(decode_weight_file(&file[..file.len() - 1]).is_err());
        let mut zero_scale = file.clone();
        *zero_scale.last_mut().unwrap() = 0;
        assert!(decode_weight_file(&zero_scale).is_err());
    }
}
