// SPDX-License-Identifier: AGPL-3.0-or-later
//! `DRGBLND1`: a two-hop post-quantum tunnel for long byte streams.
//!
//! ```text
//! client ──TCP──▶ ingress ──TCP──▶ egress ──TCP──▶ worker
//!                  sees the         sees the
//!                  client address   ingress and
//!                  and the egress   the worker
//! ```
//!
//! Neither relay alone can connect a client address to a worker. The egress relay decrypts the
//! stream, so what the client sends the worker should itself be encrypted to the worker when the
//! egress must not read it.
//!
//! **Handshake.** One fixed-size client message. The client encapsulates one hybrid
//! `ML-KEM-768 + Decaf448` key to each relay. Under the ingress key it seals the egress address and
//! the egress hello; under the egress key, the worker address. Addresses are padded to
//! [`BLIND_ADDR_FIELD_LEN`]. The ingress answers with a status byte and a MAC under its key, the
//! egress with a first frame under the stream keys. Client data may follow the hello at once
//! ([`BlindStreamClient::connect_with_early_data`]). The relay keys are long-term: whoever later
//! obtains both the ML-KEM and the Decaf448 secret of a relay can open the recorded hellos sent
//! to it.
//!
//! **Freshness.** Each sealed layer carries a fresh `32 B` nonce and the client's clock, and every
//! key of the stream depends on them. A relay remembers the nonces it accepted for as long as their
//! stamps are acceptable ([`BLIND_MAX_CLOCK_SKEW`] plus its handshake timeout) and refuses repeats.
//! That memory does not survive a restart, so a relay also refuses stamps from before it started; a
//! hello stamped by a client whose clock runs ahead can be replayed to a relay restarted within
//! that lead.
//!
//! **Ingress authentication.** The egress relay serves only the ingress relays it pins
//! ([`BlindEgressRelay::with_ingress`]): it encapsulates a fresh hybrid challenge to the pinned key
//! and expects a MAC under the decapsulated secret over the challenge and the inner hello. Peers
//! that have proven nothing hold slots of a separate, smaller budget
//! ([`BlindRelayPolicy::max_pending_handshakes`]). Relays connect only to listed next hops.
//!
//! **Data.** Client and egress exchange frames under one `ChaCha20-Poly1305` key per direction:
//! `4 B` length, `8 B` sequence number and flags, ciphertext, `16 B` tag. Every frame of a stream is
//! padded to the same `pad_to` and its header is masked, so between the relays cover frames, the
//! final frame and data look alike. A dropped, repeated, reordered or altered frame ends the stream
//! with [`BlindStreamError::FrameAuth`]; a stream that ends without its `FIN` frame is an error.
//! Keys are replaced by a one-way function of themselves every `rekey_frames` frames. On the
//! client-ingress link each frame is wrapped in a second AEAD frame that the ingress removes and
//! adds, so the two links share no bytes.
//!
//! **What an observer still sees.** When frames move, and how many. Each relay forwards what it has
//! as soon as it arrives, so someone watching both sides of a relay can match streams by volume and
//! timing unless the client paces its own [`BlindSendHalf::send_cover`] frames. Use
//! [`crate::conveyor`] when a network observer of more than one link matters.
//!
//! **Payment.** The hello carries a `32 B` pay session id for the ingress. A relay built with
//! [`BlindIngressRelay::with_meter`] forwards a frame only when the session's meter admits it;
//! [`pay_table_meter`] meters against a [`crate::relay_pay::RelayPayTable`].

use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};
use std::fmt;
use std::future::Future;
use std::io::{self, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream, ToSocketAddrs};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{mpsc, Arc, Mutex, MutexGuard};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use chacha20::cipher::{KeyIvInit, StreamCipher};
use chacha20::ChaCha20;
use chacha20poly1305::{AeadInPlace, ChaCha20Poly1305, KeyInit, Nonce, Tag};
use dregg_id::decaf448::{CompressedDecaf448, DECAF448_LEN};
use dregg_id::mlkem768;
use rand::rngs::OsRng;
use rand::RngCore;
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::tcp::{OwnedReadHalf, OwnedWriteHalf};
use tokio::net::{TcpListener as TokioTcpListener, TcpStream as TokioTcpStream};
use tokio::sync::{oneshot, OwnedSemaphorePermit, Semaphore};
use tokio::time::timeout;
use zeroize::{Zeroize, Zeroizing};

use crate::descriptor::{RelayDescriptorError, RelayRole, SignedRelayDescriptor};
use crate::hornet::{
    Decaf448Point, Decaf448Scalar, MLKEM_CT_LEN, MLKEM_EK_LEN, WorkerKeypair, WorkerPublicKey,
};
use crate::relay_pay::{PaySessionId, RelayPayTable};

/// First bytes of a client hello.
pub const BLIND_STREAM_MAGIC: [u8; 8] = *b"DRGBLND1";
/// First bytes of the hello an ingress relay passes to an egress relay.
pub const BLIND_EGRESS_MAGIC: [u8; 8] = *b"DRGBLNE1";
/// One hybrid encapsulation: `1,088 B` `ML-KEM-768` ciphertext + `56 B` `Decaf448` point.
pub const BLIND_CAPSULE_LEN: usize = MLKEM_CT_LEN + DECAF448_LEN;
/// A next-hop address on the wire: `2 B` length, the address, zero padding.
pub const BLIND_ADDR_FIELD_LEN: usize = 256;
/// Longest next-hop address (`host:port`).
pub const BLIND_MAX_ADDR_LEN: usize = BLIND_ADDR_FIELD_LEN - 2;
/// `Poly1305` tag.
pub const BLIND_TAG_LEN: usize = 16;
/// Frame header: `4 B` plaintext length, `8 B` sequence number and flags.
pub const BLIND_FRAME_HEADER_LEN: usize = 12;
/// Bytes a frame adds to its payload.
pub const BLIND_FRAME_OVERHEAD: usize = BLIND_FRAME_HEADER_LEN + BLIND_TAG_LEN;
/// Client-ingress outer header: `4 B` inner-frame length and `8 B` link sequence number.
pub const BLIND_LINK_HEADER_LEN: usize = 12;
/// Bytes the outer client-ingress AEAD adds to each complete inner frame.
pub const BLIND_LINK_OVERHEAD: usize = BLIND_LINK_HEADER_LEN + BLIND_TAG_LEN;
/// Largest frame plaintext accepted.
pub const BLIND_MAX_FRAME_PLAINTEXT: usize = 1 << 20;
/// Most bytes a relay or client moves with one read or write (one frame, when a frame is larger).
pub const BLIND_DATA_CHUNK: usize = 64 * 1024;
/// Plaintext size every frame is padded to unless the client chooses another (mandatory, `>= 8`).
pub const BLIND_DEFAULT_PAD_TO: u32 = 4096;
/// Clock difference between a client and a relay that a hello may carry.
pub const BLIND_MAX_CLOCK_SKEW: Duration = Duration::from_secs(30);
/// Nonces a relay's replay cache holds at most; a full cache of unexpired entries refuses hellos.
pub const BLIND_REPLAY_CACHE_CAP: usize = 1 << 16;
/// What an ingress relay sends an egress relay first: [`BLIND_EGRESS_MAGIC`] and its [`blind_relay_id`].
pub const BLIND_EGRESS_AUTH_REQUEST_LEN: usize = 8 + 32;
/// The egress relay's challenge: one hybrid capsule to the pinned ingress key.
pub const BLIND_EGRESS_CHALLENGE_LEN: usize = BLIND_CAPSULE_LEN;
/// The ingress relay's answer to the challenge, followed by the inner hello.
pub const BLIND_EGRESS_AUTH_MAC_LEN: usize = 32;
/// Frames per key by default.
pub const BLIND_DEFAULT_REKEY_FRAMES: u64 = 1 << 16;
/// Serialized hybrid public key: `1,184 B` `ML-KEM-768` key + `56 B` `Decaf448` point.
pub const BLIND_PUBLIC_KEY_LEN: usize = MLKEM_EK_LEN + DECAF448_LEN;

/// Encode a relay public key for configuration files and CLI flags.
pub fn encode_public_key(pk: &WorkerPublicKey) -> [u8; BLIND_PUBLIC_KEY_LEN] {
    let mut out = [0u8; BLIND_PUBLIC_KEY_LEN];
    out[..MLKEM_EK_LEN].copy_from_slice(&pk.mlkem768_ek);
    out[MLKEM_EK_LEN..].copy_from_slice(&pk.decaf448_pk.compress().0);
    out
}

/// Decode a relay public key, rejecting a non-canonical or identity `Decaf448` point.
pub fn decode_public_key(src: &[u8]) -> Result<WorkerPublicKey, BlindStreamError> {
    if src.len() != BLIND_PUBLIC_KEY_LEN {
        return Err(BlindStreamError::InvalidKey);
    }
    let mut mlkem768_ek = [0u8; MLKEM_EK_LEN];
    mlkem768_ek.copy_from_slice(&src[..MLKEM_EK_LEN]);
    let mut compressed = [0u8; DECAF448_LEN];
    compressed.copy_from_slice(&src[MLKEM_EK_LEN..]);
    let decaf448_pk = CompressedDecaf448(compressed)
        .decompress()
        .filter(|p| !p.is_identity())
        .ok_or(BlindStreamError::InvalidKey)?;
    Ok(WorkerPublicKey { mlkem768_ek, decaf448_pk })
}

/// Fresh client nonce and client clock (`u64` Unix seconds) sealed in each hello layer.
const FRESHNESS_LEN: usize = 32 + 8;
const INNER_PLAINTEXT_LEN: usize = BLIND_ADDR_FIELD_LEN + 8 + 4 + FRESHNESS_LEN;
/// The egress hello without its magic: capsule, sealed worker address and stream parameters.
pub const BLIND_INNER_HELLO_LEN: usize = BLIND_CAPSULE_LEN + INNER_PLAINTEXT_LEN + BLIND_TAG_LEN;
const OUTER_PLAINTEXT_LEN: usize = BLIND_ADDR_FIELD_LEN + 32 + 8 + 4 + FRESHNESS_LEN + BLIND_INNER_HELLO_LEN;
/// The client hello: magic, capsule, sealed egress address, pay session, link ratchet and egress hello.
pub const BLIND_CLIENT_HELLO_LEN: usize = 8 + BLIND_CAPSULE_LEN + OUTER_PLAINTEXT_LEN + BLIND_TAG_LEN;
/// The ingress relay's answer: status byte and MAC.
pub const BLIND_INGRESS_REPLY_LEN: usize = 1 + 32;

/// The next hop was reached.
pub const BLIND_STATUS_OK: u8 = 0;
/// The relay's policy does not allow that next hop.
pub const BLIND_STATUS_REFUSED: u8 = 1;
/// The next hop did not accept the connection.
pub const BLIND_STATUS_UNREACHABLE: u8 = 2;
/// The ingress relay meters and knows no such pay session.
pub const BLIND_STATUS_UNPAID: u8 = 3;
/// The relay is full: every authenticated slot is taken.
pub const BLIND_STATUS_BUSY: u8 = 4;

const FLAG_COVER: u8 = 1;
const FLAG_FIN: u8 = 2;
const FLAG_OPEN: u8 = 4;
const FLAGS_KNOWN: u8 = FLAG_COVER | FLAG_FIN | FLAG_OPEN;
const MAX_SEQ: u64 = (1 << 56) - 1;

const ROLE_INGRESS: u8 = 1;
const ROLE_EGRESS: u8 = 2;
const ROLE_INGRESS_AUTH: u8 = 3;
const CTX_HYBRID: &str = "DRGBLND1 hybrid ML-KEM-768 + Decaf448 shared secret v1";
const CTX_SESSION: &str = "DRGBLND1 fresh session secret v2";
const CTX_RATCHET: &str = "DRGBLND1 frame key ratchet v1";
const CTX_LINK_RATCHET: &str = "DRGBLND1 ingress link key ratchet v1";
const CTX_RELAY_ID: &str = "DRGBLND1 relay id v1";
const LABEL_SETUP: &[u8] = b"setup";
const LABEL_HEADER_MASK: &[u8] = b"frame header mask";
const LABEL_INGRESS_AUTH: &[u8] = b"ingress link auth";
const LABEL_CONFIRM: &[u8] = b"ingress confirm";
const LABEL_TO_WORKER: &[u8] = b"client to worker";
const LABEL_TO_CLIENT: &[u8] = b"worker to client";
const LABEL_LINK_TO_INGRESS: &[u8] = b"client to ingress link";
const LABEL_LINK_TO_CLIENT: &[u8] = b"ingress to client link";

#[derive(Debug)]
pub enum BlindStreamError {
    Io(io::Error),
    /// A relay public key with an identity point, or an `ML-KEM-768` key that does not validate.
    InvalidKey,
    /// A `DRGRDSC1` descriptor failed role, freshness, or conjunctive signature verification.
    Descriptor(RelayDescriptorError),
    /// Empty, longer than [`BLIND_MAX_ADDR_LEN`], or not an address field.
    InvalidAddress,
    /// `rekey_frames == 0`, or a `pad_to` that leaves no room for data.
    InvalidConfig,
    /// A hello that is not for this relay, or was altered.
    HandshakeAuth,
    /// The ingress relay's answer does not carry the MAC of the key encapsulated to it.
    IngressAuth,
    /// The ingress relay could not or would not reach the egress relay (`BLIND_STATUS_*`).
    IngressRefused(u8),
    /// The egress relay could not or would not reach the worker (`BLIND_STATUS_*`).
    EgressRefused(u8),
    /// A frame whose tag does not verify under the next sequence number of its direction: tampered,
    /// dropped, repeated and reordered frames are deliberately one error.
    FrameAuth,
    /// A hello whose client nonce this relay already accepted.
    Replay,
    /// A hello whose client clock lies outside the relay's freshness window, or a relay whose
    /// replay cache is full of unexpired nonces.
    Stale,
    /// An ingress relay this egress relay does not pin, or one that did not answer its challenge.
    IngressUnpinned,
    FrameTooLarge(usize),
    /// A frame kind that cannot occur at this point of the stream.
    UnexpectedFrame(u8),
    /// `2^56 - 1` frames were sent under one handshake.
    SequenceExhausted,
}

impl fmt::Display for BlindStreamError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(e) => write!(f, "blind stream I/O: {e}"),
            Self::InvalidKey => f.write_str("invalid relay public key"),
            Self::Descriptor(e) => write!(f, "relay descriptor rejected: {e}"),
            Self::InvalidAddress => f.write_str("invalid next-hop address"),
            Self::InvalidConfig => f.write_str("invalid blind stream parameters"),
            Self::HandshakeAuth => f.write_str("hello does not authenticate under this relay's key"),
            Self::IngressAuth => f.write_str("ingress relay did not prove the encapsulated key"),
            Self::IngressRefused(s) => write!(f, "ingress relay did not reach the egress relay (status {s})"),
            Self::EgressRefused(s) => write!(f, "egress relay did not reach the worker (status {s})"),
            Self::FrameAuth => f.write_str("frame does not authenticate"),
            Self::Replay => f.write_str("hello replayed"),
            Self::Stale => f.write_str("hello outside the freshness window"),
            Self::IngressUnpinned => f.write_str("ingress relay not pinned or failed its challenge"),
            Self::FrameTooLarge(n) => write!(f, "frame of {n} B exceeds the limit"),
            Self::UnexpectedFrame(flags) => write!(f, "unexpected frame (flags {flags:#04x})"),
            Self::SequenceExhausted => f.write_str("frame sequence numbers exhausted"),
        }
    }
}

impl std::error::Error for BlindStreamError {}

impl From<io::Error> for BlindStreamError {
    fn from(e: io::Error) -> Self {
        Self::Io(e)
    }
}

impl From<RelayDescriptorError> for BlindStreamError {
    fn from(e: RelayDescriptorError) -> Self {
        Self::Descriptor(e)
    }
}

impl From<BlindStreamError> for io::Error {
    fn from(e: BlindStreamError) -> Self {
        match e {
            BlindStreamError::Io(e) => e,
            other => io::Error::new(io::ErrorKind::InvalidData, other),
        }
    }
}

// ============================================================================
// Hybrid encapsulation and the sealed hello layers
// ============================================================================

fn hybrid_secret(
    role: u8,
    ss_kem: &[u8; 32],
    ss_dh: &[u8; DECAF448_LEN],
    capsule: &[u8; BLIND_CAPSULE_LEN],
    pk: &WorkerPublicKey,
) -> Zeroizing<[u8; 32]> {
    let mut h = blake3::Hasher::new_derive_key(CTX_HYBRID);
    h.update(&[role]);
    h.update(ss_kem);
    h.update(ss_dh);
    h.update(capsule);
    h.update(&pk.ek_hash());
    h.update(&pk.decaf448_pk.compress().0);
    Zeroizing::new(*h.finalize().as_bytes())
}

fn encapsulate(
    pk: &WorkerPublicKey,
    role: u8,
) -> Result<([u8; BLIND_CAPSULE_LEN], Zeroizing<[u8; 32]>), BlindStreamError> {
    if pk.decaf448_pk.is_identity() {
        return Err(BlindStreamError::InvalidKey);
    }
    let mut rng = OsRng;
    let (mlkem_ct, mut ss_kem) =
        mlkem768::encapsulate_with_rng(&pk.mlkem768_ek, &mut rng).map_err(|_| BlindStreamError::InvalidKey)?;
    let mut e = Decaf448Scalar::random(&mut rng);
    let ephem = Decaf448Point::mul_base(&e).compress().0;
    let mut ss_dh = pk.decaf448_pk.scalar_mul(&e).compress().0;
    e.zeroize();
    let mut capsule = [0u8; BLIND_CAPSULE_LEN];
    capsule[..MLKEM_CT_LEN].copy_from_slice(&mlkem_ct);
    capsule[MLKEM_CT_LEN..].copy_from_slice(&ephem);
    let secret = hybrid_secret(role, &ss_kem, &ss_dh, &capsule, pk);
    ss_kem.zeroize();
    ss_dh.zeroize();
    Ok((capsule, secret))
}

fn decapsulate(
    kp: &WorkerKeypair,
    capsule: &[u8; BLIND_CAPSULE_LEN],
    role: u8,
) -> Result<Zeroizing<[u8; 32]>, BlindStreamError> {
    let mut mlkem_ct = [0u8; MLKEM_CT_LEN];
    mlkem_ct.copy_from_slice(&capsule[..MLKEM_CT_LEN]);
    let mut ephem = [0u8; DECAF448_LEN];
    ephem.copy_from_slice(&capsule[MLKEM_CT_LEN..]);
    let point = CompressedDecaf448(ephem)
        .decompress()
        .filter(|p| !p.is_identity())
        .ok_or(BlindStreamError::HandshakeAuth)?;
    let mut ss_kem = kp
        .kem_dk
        .decapsulate(&mlkem_ct)
        .map_err(|_| BlindStreamError::HandshakeAuth)?;
    let mut ss_dh = point.scalar_mul(&kp.dh_sk).compress().0;
    let secret = hybrid_secret(role, &ss_kem, &ss_dh, capsule, &kp.public);
    ss_kem.zeroize();
    ss_dh.zeroize();
    Ok(secret)
}

fn subkey(secret: &[u8; 32], label: &[u8]) -> Zeroizing<[u8; 32]> {
    Zeroizing::new(*blake3::keyed_hash(secret, label).as_bytes())
}

/// `plaintext` under the one-time setup key of `secret`, bound to the magic and the capsule.
fn seal_setup(
    secret: &[u8; 32],
    magic: &[u8; 8],
    capsule: &[u8; BLIND_CAPSULE_LEN],
    plaintext: &[u8],
) -> Result<Vec<u8>, BlindStreamError> {
    let key = subkey(secret, LABEL_SETUP);
    let cipher = ChaCha20Poly1305::new((&*key).into());
    let mut aad = Vec::with_capacity(8 + BLIND_CAPSULE_LEN);
    aad.extend_from_slice(magic);
    aad.extend_from_slice(capsule);
    let mut out = plaintext.to_vec();
    let tag = cipher
        .encrypt_in_place_detached(Nonce::from_slice(&[0u8; 12]), &aad, &mut out)
        .map_err(|_| BlindStreamError::HandshakeAuth)?;
    out.extend_from_slice(tag.as_slice());
    Ok(out)
}

fn open_setup(
    secret: &[u8; 32],
    magic: &[u8; 8],
    capsule: &[u8; BLIND_CAPSULE_LEN],
    sealed: &[u8],
) -> Result<Zeroizing<Vec<u8>>, BlindStreamError> {
    if sealed.len() < BLIND_TAG_LEN {
        return Err(BlindStreamError::HandshakeAuth);
    }
    let key = subkey(secret, LABEL_SETUP);
    let cipher = ChaCha20Poly1305::new((&*key).into());
    let mut aad = Vec::with_capacity(8 + BLIND_CAPSULE_LEN);
    aad.extend_from_slice(magic);
    aad.extend_from_slice(capsule);
    let ct_len = sealed.len() - BLIND_TAG_LEN;
    let tag = *Tag::from_slice(&sealed[ct_len..]);
    let mut pt = Zeroizing::new(sealed[..ct_len].to_vec());
    cipher
        .decrypt_in_place_detached(Nonce::from_slice(&[0u8; 12]), &aad, pt.as_mut_slice(), &tag)
        .map_err(|_| BlindStreamError::HandshakeAuth)?;
    Ok(pt)
}

fn addr_field(addr: &str) -> Result<[u8; BLIND_ADDR_FIELD_LEN], BlindStreamError> {
    let bytes = addr.as_bytes();
    if bytes.is_empty() || bytes.len() > BLIND_MAX_ADDR_LEN {
        return Err(BlindStreamError::InvalidAddress);
    }
    let mut out = [0u8; BLIND_ADDR_FIELD_LEN];
    out[..2].copy_from_slice(&(bytes.len() as u16).to_le_bytes());
    out[2..2 + bytes.len()].copy_from_slice(bytes);
    Ok(out)
}

fn parse_addr_field(field: &[u8]) -> Result<String, BlindStreamError> {
    if field.len() != BLIND_ADDR_FIELD_LEN {
        return Err(BlindStreamError::InvalidAddress);
    }
    let len = usize::from(u16::from_le_bytes([field[0], field[1]]));
    if len == 0 || len > BLIND_MAX_ADDR_LEN || field[2 + len..].iter().any(|&b| b != 0) {
        return Err(BlindStreamError::InvalidAddress);
    }
    String::from_utf8(field[2..2 + len].to_vec()).map_err(|_| BlindStreamError::InvalidAddress)
}

fn ingress_confirm(secret: &[u8; 32], status: u8, hello: &[u8]) -> [u8; 32] {
    let key = subkey(secret, LABEL_CONFIRM);
    let mut h = blake3::Hasher::new_keyed(&key);
    h.update(&[status]);
    h.update(blake3::hash(hello).as_bytes());
    *h.finalize().as_bytes()
}

/// The stream secret of one layer: the hybrid secret bound to the fresh client nonce and clock, so
/// that no two handshakes share a link, frame or confirmation key.
fn session_secret(hybrid: &[u8; 32], nonce: &[u8; 32], unix_s: u64) -> Zeroizing<[u8; 32]> {
    let mut h = blake3::Hasher::new_derive_key(CTX_SESSION);
    h.update(hybrid);
    h.update(nonce);
    h.update(&unix_s.to_le_bytes());
    Zeroizing::new(*h.finalize().as_bytes())
}

/// The public name of a relay key: what an egress relay pins and an ingress relay announces.
pub fn blind_relay_id(pk: &WorkerPublicKey) -> [u8; 32] {
    blake3::derive_key(CTX_RELAY_ID, &encode_public_key(pk))
}

fn now_unix_s() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs())
}

/// Client nonces a relay accepted within its freshness window. Bounded: when every slot holds an
/// unexpired nonce, new hellos are refused rather than admitted unremembered. Because a full cache
/// refuses everyone, a relay only [`Self::admit`]s a nonce for a stream it is about to carry; a
/// hello it refuses is only [`Self::check`]ed, so refused hellos cannot fill it.
struct ReplayCache {
    /// Hellos stamped before this second are refused: an earlier run of the relay may have
    /// accepted them.
    not_before: u64,
    seen: HashMap<[u8; 32], u64>,
    /// Every remembered nonce keyed by its expiry, earliest first.
    expiries: BinaryHeap<Reverse<(u64, [u8; 32])>>,
    cap: usize,
}

impl ReplayCache {
    fn new(cap: usize, not_before: u64) -> Self {
        Self { not_before, seen: HashMap::new(), expiries: BinaryHeap::new(), cap }
    }

    /// Refuse `nonce` stamped `client_unix_s` at relay time `now` as stale or replayed, without
    /// remembering it.
    fn check(&mut self, nonce: &[u8; 32], client_unix_s: u64, now: u64, window: u64) -> Result<(), BlindStreamError> {
        let skew = BLIND_MAX_CLOCK_SKEW.as_secs();
        if client_unix_s < self.not_before
            || client_unix_s > now.saturating_add(skew)
            || client_unix_s.saturating_add(window) < now
        {
            return Err(BlindStreamError::Stale);
        }
        self.sweep(now);
        if self.seen.contains_key(nonce) {
            return Err(BlindStreamError::Replay);
        }
        Ok(())
    }

    /// [`Self::check`], then remember `nonce` until `client_unix_s + window`, past which the stamp
    /// check refuses it anyway. One call under the cache lock, so of two racing copies of a hello
    /// exactly one is admitted. Full of unexpired nonces: `Stale`.
    fn admit(&mut self, nonce: &[u8; 32], client_unix_s: u64, now: u64, window: u64) -> Result<(), BlindStreamError> {
        self.check(nonce, client_unix_s, now, window)?;
        if self.seen.len() >= self.cap {
            return Err(BlindStreamError::Stale);
        }
        let expiry = client_unix_s.saturating_add(window);
        self.seen.insert(*nonce, expiry);
        self.expiries.push(Reverse((expiry, *nonce)));
        Ok(())
    }

    /// Forget every nonce whose expiry is before `now`. Ordered by expiry rather than arrival, so
    /// a future-stamped entry (up to `window + skew` later than its neighbours) never holds an
    /// earlier-expiring one past its expiry.
    fn sweep(&mut self, now: u64) {
        while let Some(&Reverse((expiry, old))) = self.expiries.peek() {
            if expiry >= now {
                break;
            }
            self.expiries.pop();
            if self.seen.get(&old) == Some(&expiry) {
                self.seen.remove(&old);
            }
        }
    }
}

/// Seconds a relay with `handshake_timeout` accepts a hello stamp after it was made.
fn freshness_window(handshake_timeout: Duration) -> u64 {
    handshake_timeout.as_secs().saturating_add(1) + 2 * BLIND_MAX_CLOCK_SKEW.as_secs()
}

/// Parameters of one stream, chosen by the client and sealed to the egress relay.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlindStreamConfig {
    /// Frames sent under one key before it is ratcheted (`>= 1`).
    pub rekey_frames: u64,
    /// Plaintext size every frame is padded to (mandatory, `8..=`[`BLIND_MAX_FRAME_PLAINTEXT`]). A
    /// frame carries at most `pad_to - 4` bytes of data; every frame of the stream, cover, `FIN` and
    /// status frames included, is exactly `pad_to + `[`BLIND_FRAME_OVERHEAD`] bytes on the wire.
    pub pad_to: u32,
    /// How long connecting and the handshake replies may take.
    pub handshake_timeout: Duration,
    /// Pay session shown to the ingress relay (all zero: none).
    pub pay_session: PaySessionId,
}

impl Default for BlindStreamConfig {
    fn default() -> Self {
        Self {
            rekey_frames: BLIND_DEFAULT_REKEY_FRAMES,
            pad_to: BLIND_DEFAULT_PAD_TO,
            handshake_timeout: Duration::from_secs(10),
            pay_session: [0u8; 32],
        }
    }
}

fn check_stream_params(rekey_frames: u64, pad_to: u32) -> Result<(), BlindStreamError> {
    if rekey_frames == 0 || !(8..=BLIND_MAX_FRAME_PLAINTEXT).contains(&(pad_to as usize)) {
        return Err(BlindStreamError::InvalidConfig);
    }
    Ok(())
}

/// Bytes one frame of a stream padded to `pad_to` occupies between client and egress.
fn frame_wire_len(pad_to: u32) -> usize {
    pad_to as usize + BLIND_FRAME_OVERHEAD
}

/// The two relays and the worker of one stream.
#[derive(Clone, Copy, Debug)]
pub struct BlindRoute<'a> {
    pub ingress_addr: &'a str,
    pub ingress_pk: &'a WorkerPublicKey,
    /// As the ingress relay resolves it.
    pub egress_addr: &'a str,
    pub egress_pk: &'a WorkerPublicKey,
    /// As the egress relay resolves it.
    pub worker_addr: &'a str,
}

struct ClientHello {
    wire: Vec<u8>,
    /// Session secrets: hybrid secrets bound to each layer's fresh nonce.
    ingress_secret: Zeroizing<[u8; 32]>,
    egress_secret: Zeroizing<[u8; 32]>,
}

fn fresh_nonce() -> [u8; 32] {
    let mut nonce = [0u8; 32];
    OsRng.fill_bytes(&mut nonce);
    nonce
}

fn build_client_hello(route: &BlindRoute<'_>, cfg: &BlindStreamConfig) -> Result<ClientHello, BlindStreamError> {
    build_client_hello_at(route, cfg, now_unix_s())
}

fn build_client_hello_at(
    route: &BlindRoute<'_>,
    cfg: &BlindStreamConfig,
    unix_s: u64,
) -> Result<ClientHello, BlindStreamError> {
    check_stream_params(cfg.rekey_frames, cfg.pad_to)?;
    let worker_addr = addr_field(route.worker_addr)?;
    let egress_addr = addr_field(route.egress_addr)?;
    let (egress_capsule, egress_hybrid) = encapsulate(route.egress_pk, ROLE_EGRESS)?;
    let egress_nonce = fresh_nonce();
    let mut inner_pt = Zeroizing::new(Vec::with_capacity(INNER_PLAINTEXT_LEN));
    inner_pt.extend_from_slice(&worker_addr);
    inner_pt.extend_from_slice(&cfg.rekey_frames.to_le_bytes());
    inner_pt.extend_from_slice(&cfg.pad_to.to_le_bytes());
    inner_pt.extend_from_slice(&egress_nonce);
    inner_pt.extend_from_slice(&unix_s.to_le_bytes());
    let inner_sealed = seal_setup(&egress_hybrid, &BLIND_EGRESS_MAGIC, &egress_capsule, &inner_pt)?;

    let (ingress_capsule, ingress_hybrid) = encapsulate(route.ingress_pk, ROLE_INGRESS)?;
    let ingress_nonce = fresh_nonce();
    let mut outer_pt = Zeroizing::new(Vec::with_capacity(OUTER_PLAINTEXT_LEN));
    outer_pt.extend_from_slice(&egress_addr);
    outer_pt.extend_from_slice(&cfg.pay_session);
    outer_pt.extend_from_slice(&cfg.rekey_frames.to_le_bytes());
    outer_pt.extend_from_slice(&cfg.pad_to.to_le_bytes());
    outer_pt.extend_from_slice(&ingress_nonce);
    outer_pt.extend_from_slice(&unix_s.to_le_bytes());
    outer_pt.extend_from_slice(&egress_capsule);
    outer_pt.extend_from_slice(&inner_sealed);
    let outer_sealed = seal_setup(&ingress_hybrid, &BLIND_STREAM_MAGIC, &ingress_capsule, &outer_pt)?;

    let mut wire = Vec::with_capacity(BLIND_CLIENT_HELLO_LEN);
    wire.extend_from_slice(&BLIND_STREAM_MAGIC);
    wire.extend_from_slice(&ingress_capsule);
    wire.extend_from_slice(&outer_sealed);
    debug_assert_eq!(wire.len(), BLIND_CLIENT_HELLO_LEN);
    Ok(ClientHello {
        wire,
        ingress_secret: session_secret(&ingress_hybrid, &ingress_nonce, unix_s),
        egress_secret: session_secret(&egress_hybrid, &egress_nonce, unix_s),
    })
}

/// What the ingress relay learns from a client hello.
struct IngressView {
    /// Session secret (hybrid secret bound to the client nonce).
    secret: Zeroizing<[u8; 32]>,
    egress_addr: String,
    pay_session: PaySessionId,
    rekey_frames: u64,
    pad_to: u32,
    nonce: [u8; 32],
    client_unix_s: u64,
    /// The egress hello, opaque to the ingress.
    inner_hello: Vec<u8>,
}

fn read_u64(src: &[u8]) -> u64 {
    let mut b = [0u8; 8];
    b.copy_from_slice(&src[..8]);
    u64::from_le_bytes(b)
}

fn read_u32(src: &[u8]) -> u32 {
    let mut b = [0u8; 4];
    b.copy_from_slice(&src[..4]);
    u32::from_le_bytes(b)
}

fn open_client_hello(kp: &WorkerKeypair, hello: &[u8]) -> Result<IngressView, BlindStreamError> {
    if hello.len() != BLIND_CLIENT_HELLO_LEN || hello[..8] != BLIND_STREAM_MAGIC {
        return Err(BlindStreamError::HandshakeAuth);
    }
    let mut capsule = [0u8; BLIND_CAPSULE_LEN];
    capsule.copy_from_slice(&hello[8..8 + BLIND_CAPSULE_LEN]);
    let hybrid = decapsulate(kp, &capsule, ROLE_INGRESS)?;
    let pt = open_setup(&hybrid, &BLIND_STREAM_MAGIC, &capsule, &hello[8 + BLIND_CAPSULE_LEN..])?;
    if pt.len() != OUTER_PLAINTEXT_LEN {
        return Err(BlindStreamError::HandshakeAuth);
    }
    let egress_addr = parse_addr_field(&pt[..BLIND_ADDR_FIELD_LEN])?;
    let mut at = BLIND_ADDR_FIELD_LEN;
    let mut pay_session = [0u8; 32];
    pay_session.copy_from_slice(&pt[at..at + 32]);
    at += 32;
    let rekey_frames = read_u64(&pt[at..]);
    at += 8;
    let pad_to = read_u32(&pt[at..]);
    at += 4;
    let mut nonce = [0u8; 32];
    nonce.copy_from_slice(&pt[at..at + 32]);
    at += 32;
    let client_unix_s = read_u64(&pt[at..]);
    at += 8;
    check_stream_params(rekey_frames, pad_to)?;
    let inner_hello = pt[at..].to_vec();
    Ok(IngressView {
        secret: session_secret(&hybrid, &nonce, client_unix_s),
        egress_addr,
        pay_session,
        rekey_frames,
        pad_to,
        nonce,
        client_unix_s,
        inner_hello,
    })
}

/// What the egress relay learns from the hello the ingress passes on.
struct EgressView {
    /// Session secret (hybrid secret bound to the client nonce).
    secret: Zeroizing<[u8; 32]>,
    worker_addr: String,
    rekey_frames: u64,
    pad_to: u32,
    nonce: [u8; 32],
    client_unix_s: u64,
}

fn open_inner_hello(kp: &WorkerKeypair, inner_hello: &[u8]) -> Result<EgressView, BlindStreamError> {
    if inner_hello.len() != BLIND_INNER_HELLO_LEN {
        return Err(BlindStreamError::HandshakeAuth);
    }
    let mut capsule = [0u8; BLIND_CAPSULE_LEN];
    capsule.copy_from_slice(&inner_hello[..BLIND_CAPSULE_LEN]);
    let hybrid = decapsulate(kp, &capsule, ROLE_EGRESS)?;
    let pt = open_setup(&hybrid, &BLIND_EGRESS_MAGIC, &capsule, &inner_hello[BLIND_CAPSULE_LEN..])?;
    if pt.len() != INNER_PLAINTEXT_LEN {
        return Err(BlindStreamError::HandshakeAuth);
    }
    let worker_addr = parse_addr_field(&pt[..BLIND_ADDR_FIELD_LEN])?;
    let mut at = BLIND_ADDR_FIELD_LEN;
    let rekey_frames = read_u64(&pt[at..]);
    at += 8;
    let pad_to = read_u32(&pt[at..]);
    at += 4;
    let mut nonce = [0u8; 32];
    nonce.copy_from_slice(&pt[at..at + 32]);
    at += 32;
    let client_unix_s = read_u64(&pt[at..]);
    check_stream_params(rekey_frames, pad_to)?;
    Ok(EgressView {
        secret: session_secret(&hybrid, &nonce, client_unix_s),
        worker_addr,
        rekey_frames,
        pad_to,
        nonce,
        client_unix_s,
    })
}

/// The ingress relay's answer to an egress challenge, bound to its identity, the challenge capsule
/// and the inner hello it is about to pass on.
fn ingress_auth_mac(
    secret: &[u8; 32],
    ingress_id: &[u8; 32],
    challenge: &[u8; BLIND_CAPSULE_LEN],
    inner_hello: &[u8],
) -> [u8; 32] {
    let key = subkey(secret, LABEL_INGRESS_AUTH);
    let mut h = blake3::Hasher::new_keyed(&key);
    h.update(&BLIND_EGRESS_MAGIC);
    h.update(ingress_id);
    h.update(challenge);
    h.update(blake3::hash(inner_hello).as_bytes());
    *h.finalize().as_bytes()
}

// ============================================================================
// Frames
// ============================================================================

/// One direction's end-to-end key, its position, and its ratchet. The `12 B` frame header is
/// masked by a `ChaCha20` keystream under a header key separate from the payload AEAD key; the
/// nonce of both is the sequence number the receiver expects, so a frame out of place unmasks to
/// garbage and fails the AEAD like any other alteration.
struct FrameKey {
    key: Zeroizing<[u8; 32]>,
    cipher: ChaCha20Poly1305,
    mask: Zeroizing<[u8; 32]>,
    seq: u64,
    rekey_frames: u64,
}

fn seq_nonce(seq: u64) -> [u8; 12] {
    let mut n = [0u8; 12];
    n[4..].copy_from_slice(&seq.to_le_bytes());
    n
}

impl FrameKey {
    fn new(key: Zeroizing<[u8; 32]>, rekey_frames: u64) -> Self {
        let cipher = ChaCha20Poly1305::new((&*key).into());
        let mask = subkey(&key, LABEL_HEADER_MASK);
        Self { key, cipher, mask, seq: 0, rekey_frames }
    }

    fn advance(&mut self) {
        self.seq += 1;
        if self.seq % self.rekey_frames == 0 {
            self.key = Zeroizing::new(blake3::derive_key(CTX_RATCHET, &*self.key));
            self.cipher = ChaCha20Poly1305::new((&*self.key).into());
            self.mask = subkey(&self.key, LABEL_HEADER_MASK);
        }
    }

    fn xor_header_mask(&self, header: &mut [u8; BLIND_FRAME_HEADER_LEN]) {
        ChaCha20::new((&*self.mask).into(), (&seq_nonce(self.seq)).into()).apply_keystream(header);
    }

    /// Append the frame of `payload`, padded to `pad_to` plaintext bytes, to `out`.
    fn seal(&mut self, flags: u8, payload: &[u8], pad_to: usize, out: &mut Vec<u8>) -> Result<(), BlindStreamError> {
        if self.seq >= MAX_SEQ {
            return Err(BlindStreamError::SequenceExhausted);
        }
        if !(8..=BLIND_MAX_FRAME_PLAINTEXT).contains(&pad_to) {
            return Err(BlindStreamError::InvalidConfig);
        }
        if payload.len() + 4 > pad_to {
            return Err(BlindStreamError::FrameTooLarge(payload.len()));
        }
        let mut header = [0u8; BLIND_FRAME_HEADER_LEN];
        header[..4].copy_from_slice(&(pad_to as u32).to_le_bytes());
        header[4..].copy_from_slice(&((self.seq << 8) | u64::from(flags)).to_le_bytes());
        let mut masked = header;
        self.xor_header_mask(&mut masked);
        out.extend_from_slice(&masked);
        let body = out.len();
        out.extend_from_slice(payload);
        out.resize(body + pad_to - 4, 0);
        out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        let tag = self
            .cipher
            .encrypt_in_place_detached(Nonce::from_slice(&seq_nonce(self.seq)), &header, &mut out[body..])
            .map_err(|_| BlindStreamError::FrameAuth)?;
        out.extend_from_slice(tag.as_slice());
        self.advance();
        Ok(())
    }

    /// Open one whole frame (masked header, ciphertext, tag) in place; returns its flags and its
    /// payload. Every failure, including a frame that is not the next one, is
    /// [`BlindStreamError::FrameAuth`] and leaves the receiver where it was.
    fn open<'a>(&mut self, frame: &'a mut [u8]) -> Result<(u8, &'a mut [u8]), BlindStreamError> {
        if frame.len() < BLIND_FRAME_OVERHEAD + 4 {
            return Err(BlindStreamError::FrameAuth);
        }
        let (header, rest) = frame.split_at_mut(BLIND_FRAME_HEADER_LEN);
        let (body, tag) = rest.split_at_mut(rest.len() - BLIND_TAG_LEN);
        let mut plain = [0u8; BLIND_FRAME_HEADER_LEN];
        plain.copy_from_slice(header);
        self.xor_header_mask(&mut plain);
        self.cipher
            .decrypt_in_place_detached(Nonce::from_slice(&seq_nonce(self.seq)), &plain, body, Tag::from_slice(tag))
            .map_err(|_| BlindStreamError::FrameAuth)?;
        let word = read_u64(&plain[4..]);
        let (seq, flags) = (word >> 8, word as u8);
        let data_max = body.len() - 4;
        let real = read_u32(&body[data_max..]) as usize;
        if seq != self.seq || flags & !FLAGS_KNOWN != 0 || read_u32(&plain) as usize != body.len() || real > data_max {
            return Err(BlindStreamError::FrameAuth);
        }
        self.advance();
        Ok((flags, &mut body[..real]))
    }
}

/// One client-ingress direction's outer AEAD key, sequence, and independent ratchet. Its header
/// stays in the clear: the length is the stream's one frame size and the sequence number a
/// counter, so it says nothing the frame count does not.
struct LinkKey {
    key: Zeroizing<[u8; 32]>,
    cipher: ChaCha20Poly1305,
    seq: u64,
    rekey_frames: u64,
}

impl LinkKey {
    fn new(key: Zeroizing<[u8; 32]>, rekey_frames: u64) -> Self {
        let cipher = ChaCha20Poly1305::new((&*key).into());
        Self { key, cipher, seq: 0, rekey_frames }
    }

    fn advance(&mut self) {
        self.seq += 1;
        if self.seq % self.rekey_frames == 0 {
            self.key = Zeroizing::new(blake3::derive_key(CTX_LINK_RATCHET, &self.key[..]));
            self.cipher = ChaCha20Poly1305::new((&*self.key).into());
        }
    }

    /// Append to `out` the link frame of the inner frame that `write_inner` appends.
    fn seal(
        &mut self,
        out: &mut Vec<u8>,
        write_inner: impl FnOnce(&mut Vec<u8>) -> Result<(), BlindStreamError>,
    ) -> Result<(), BlindStreamError> {
        if self.seq >= MAX_SEQ {
            return Err(BlindStreamError::SequenceExhausted);
        }
        let header_at = out.len();
        out.extend_from_slice(&[0u8; BLIND_LINK_HEADER_LEN]);
        let body = out.len();
        write_inner(out)?;
        let inner_len = out.len() - body;
        if !(BLIND_FRAME_OVERHEAD..=BLIND_MAX_FRAME_PLAINTEXT + BLIND_FRAME_OVERHEAD).contains(&inner_len) {
            return Err(BlindStreamError::FrameTooLarge(inner_len));
        }
        let mut header = [0u8; BLIND_LINK_HEADER_LEN];
        header[..4].copy_from_slice(&(inner_len as u32).to_le_bytes());
        header[4..].copy_from_slice(&self.seq.to_le_bytes());
        out[header_at..body].copy_from_slice(&header);
        let tag = self
            .cipher
            .encrypt_in_place_detached(Nonce::from_slice(&seq_nonce(self.seq)), &header, &mut out[body..])
            .map_err(|_| BlindStreamError::FrameAuth)?;
        out.extend_from_slice(tag.as_slice());
        self.advance();
        Ok(())
    }

    /// Open one whole link frame in place and return the inner frame. An out-of-place frame is the
    /// same [`BlindStreamError::FrameAuth`] as an altered one.
    fn open<'a>(&mut self, frame: &'a mut [u8]) -> Result<&'a mut [u8], BlindStreamError> {
        if frame.len() < BLIND_LINK_OVERHEAD {
            return Err(BlindStreamError::FrameAuth);
        }
        let (header, rest) = frame.split_at_mut(BLIND_LINK_HEADER_LEN);
        let (inner, tag) = rest.split_at_mut(rest.len() - BLIND_TAG_LEN);
        if read_u32(header) as usize != inner.len() || read_u64(&header[4..]) != self.seq {
            return Err(BlindStreamError::FrameAuth);
        }
        self.cipher
            .decrypt_in_place_detached(Nonce::from_slice(&seq_nonce(self.seq)), header, inner, Tag::from_slice(tag))
            .map_err(|_| BlindStreamError::FrameAuth)?;
        self.advance();
        Ok(inner)
    }
}

/// Receive buffer of a connection that carries units of one fixed size. One read takes as many
/// units as have arrived; a unit cut off by the end of a read stays buffered, so a read that times
/// out loses nothing.
struct UnitBuf {
    buf: Vec<u8>,
    at: usize,
    end: usize,
    unit: usize,
}

impl UnitBuf {
    fn new(unit: usize) -> Self {
        Self { buf: vec![0u8; (BLIND_DATA_CHUNK / unit).max(1) * unit], at: 0, end: 0, unit }
    }

    /// The next complete unit, if one is buffered.
    fn next_unit(&mut self) -> Option<&mut [u8]> {
        if self.end - self.at < self.unit {
            return None;
        }
        let from = self.at;
        self.at += self.unit;
        Some(&mut self.buf[from..self.at])
    }

    /// Room for the next read. Call only when [`Self::next_unit`] has returned `None`: units
    /// already handed out are overwritten.
    fn spare(&mut self) -> &mut [u8] {
        self.buf.copy_within(self.at..self.end, 0);
        self.end -= self.at;
        self.at = 0;
        &mut self.buf[self.end..]
    }

    /// Record a read of `n` bytes into [`Self::spare`]. `false` is an end of stream between units;
    /// one inside a unit is an error.
    fn filled(&mut self, n: usize) -> io::Result<bool> {
        self.end += n;
        if n > 0 {
            return Ok(true);
        }
        if self.end > self.at {
            return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "stream ended inside a frame"));
        }
        Ok(false)
    }
}

/// End of a stream direction whose sender never sent its `FIN` frame.
fn missing_fin() -> BlindStreamError {
    BlindStreamError::Io(io::Error::new(io::ErrorKind::UnexpectedEof, "stream ended without a FIN frame"))
}

/// The sending direction of a client stream.
pub struct BlindSendHalf {
    stream: TcpStream,
    key: FrameKey,
    link: LinkKey,
    pad_to: usize,
    /// Sealed frames not yet written; empty between calls.
    buf: Vec<u8>,
    finished: bool,
}

impl BlindSendHalf {
    fn seal_frame(&mut self, flags: u8, payload: &[u8]) -> Result<(), BlindStreamError> {
        if self.finished {
            return Err(BlindStreamError::UnexpectedFrame(flags));
        }
        let (key, pad_to) = (&mut self.key, self.pad_to);
        self.link.seal(&mut self.buf, |out| key.seal(flags, payload, pad_to, out))
    }

    fn write_sealed(&mut self) -> Result<(), BlindStreamError> {
        let written = self.stream.write_all(&self.buf);
        self.buf.clear();
        Ok(written?)
    }

    fn send_frame(&mut self, flags: u8, payload: &[u8]) -> Result<(), BlindStreamError> {
        self.seal_frame(flags, payload)?;
        self.write_sealed()
    }

    fn chunk_len(&self) -> usize {
        self.pad_to - 4
    }

    /// Send `data`, in as many frames as it takes.
    pub fn send(&mut self, data: &[u8]) -> Result<(), BlindStreamError> {
        for chunk in data.chunks(self.chunk_len()) {
            self.seal_frame(0, chunk)?;
            if self.buf.len() >= BLIND_DATA_CHUNK {
                self.write_sealed()?;
            }
        }
        self.write_sealed()
    }

    /// Send one frame the receiver drops. It has the size of every other frame and a masked header.
    pub fn send_cover(&mut self) -> Result<(), BlindStreamError> {
        self.send_frame(FLAG_COVER, &[])
    }

    /// End this direction: the receiver reads end of stream, and anything less is an error there.
    pub fn finish(&mut self) -> Result<(), BlindStreamError> {
        if self.finished {
            return Ok(());
        }
        self.send_frame(FLAG_FIN, &[])?;
        self.finished = true;
        let _ = self.stream.shutdown(Shutdown::Write);
        Ok(())
    }

    /// Frames sent so far.
    pub fn frames_sent(&self) -> u64 {
        self.key.seq
    }
}

impl Write for BlindSendHalf {
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        let n = data.len().min(self.chunk_len().max(BLIND_DATA_CHUNK));
        self.send(&data[..n])?;
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.stream.flush()
    }
}

/// The receiving direction of a client stream.
pub struct BlindRecvHalf {
    stream: TcpStream,
    key: FrameKey,
    link: LinkKey,
    units: UnitBuf,
    /// Data of the last opened frame not yet returned.
    pending: Vec<u8>,
    pending_at: usize,
    finished: bool,
}

impl BlindRecvHalf {
    /// Open the next frame, leaving its data in `pending`. Waits until `deadline` when there is
    /// one, else as long as the socket's read timeout allows; after a timeout the call can be
    /// repeated.
    fn recv_frame(&mut self, deadline: Option<HandshakeDeadline>) -> Result<u8, BlindStreamError> {
        loop {
            if let Some(unit) = self.units.next_unit() {
                let (flags, data) = self.key.open(self.link.open(unit)?)?;
                self.pending.clear();
                self.pending.extend_from_slice(data);
                self.pending_at = 0;
                return Ok(flags);
            }
            let spare = self.units.spare();
            let n = match deadline {
                Some(deadline) => deadline.read(&mut self.stream, spare)?,
                None => loop {
                    match self.stream.read(spare) {
                        Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
                        other => break other?,
                    }
                },
            };
            if !self.units.filled(n)? {
                return Err(missing_fin());
            }
        }
    }

    /// Make `pending` hold unread data; `false` once the sender finished. Cover frames are skipped.
    fn fill_pending(&mut self) -> Result<bool, BlindStreamError> {
        while self.pending_at == self.pending.len() {
            if self.finished {
                return Ok(false);
            }
            let flags = self.recv_frame(None)?;
            if flags & FLAG_OPEN != 0 {
                return Err(BlindStreamError::UnexpectedFrame(flags));
            }
            if flags & (FLAG_FIN | FLAG_COVER) != 0 {
                self.pending.clear();
                self.finished = flags & FLAG_FIN != 0;
            }
        }
        Ok(true)
    }

    /// The unread data of the current frame, else of the next frame that carries any, or `None`
    /// once the sender finished.
    pub fn recv(&mut self) -> Result<Option<Vec<u8>>, BlindStreamError> {
        if !self.fill_pending()? {
            return Ok(None);
        }
        let mut data = std::mem::take(&mut self.pending);
        data.drain(..std::mem::take(&mut self.pending_at));
        Ok(Some(data))
    }

    /// Frames received so far, cover frames included.
    pub fn frames_received(&self) -> u64 {
        self.key.seq
    }
}

impl Read for BlindRecvHalf {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        if out.is_empty() || !self.fill_pending()? {
            return Ok(0);
        }
        let n = out.len().min(self.pending.len() - self.pending_at);
        out[..n].copy_from_slice(&self.pending[self.pending_at..self.pending_at + n]);
        self.pending_at += n;
        Ok(n)
    }
}

// ============================================================================
// Client
// ============================================================================

/// One absolute deadline for a blocking handshake. Every read, write and connect is armed with the
/// time left rather than a fresh per-call timeout, so a peer dribbling one byte per timeout cannot
/// stretch the exchange past the deadline.
#[derive(Clone, Copy, Debug)]
struct HandshakeDeadline(Instant);

impl HandshakeDeadline {
    fn after(limit: Duration) -> Self {
        Self(Instant::now() + limit)
    }

    fn remaining(self) -> io::Result<Duration> {
        let left = self.0.saturating_duration_since(Instant::now());
        if left.is_zero() {
            Err(blind_timeout())
        } else {
            Ok(left)
        }
    }

    fn arm(self, stream: &TcpStream) -> io::Result<()> {
        let left = self.remaining()?;
        stream.set_read_timeout(Some(left))?;
        stream.set_write_timeout(Some(left))
    }

    fn read(self, stream: &mut TcpStream, buf: &mut [u8]) -> io::Result<usize> {
        loop {
            self.arm(stream)?;
            match stream.read(buf) {
                Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
                Err(e) if matches!(e.kind(), io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut) => {
                    return Err(blind_timeout())
                }
                other => return other,
            }
        }
    }

    fn read_exact(self, stream: &mut TcpStream, buf: &mut [u8]) -> io::Result<()> {
        let mut filled = 0;
        while filled < buf.len() {
            match self.read(stream, &mut buf[filled..])? {
                0 => return Err(io::ErrorKind::UnexpectedEof.into()),
                n => filled += n,
            }
        }
        Ok(())
    }

    fn write_all(self, stream: &mut TcpStream, mut buf: &[u8]) -> io::Result<()> {
        while !buf.is_empty() {
            self.arm(stream)?;
            match stream.write(buf) {
                Ok(0) => return Err(io::ErrorKind::WriteZero.into()),
                Ok(n) => buf = &buf[n..],
                Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
                Err(e) if matches!(e.kind(), io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut) => {
                    return Err(blind_timeout())
                }
                Err(e) => return Err(e),
            }
        }
        Ok(())
    }

    fn connect(self, addr: &str) -> io::Result<TcpStream> {
        connect_timeout(addr, self.remaining()?)
    }
}

fn connect_timeout(addr: &str, timeout: Duration) -> io::Result<TcpStream> {
    let mut last = io::Error::new(io::ErrorKind::InvalidInput, "address resolves to nothing");
    for sock in addr.to_socket_addrs()? {
        match TcpStream::connect_timeout(&sock, timeout) {
            Ok(stream) => {
                let _ = stream.set_nodelay(true);
                return Ok(stream);
            }
            Err(e) => last = e,
        }
    }
    Err(last)
}

/// The client end of a blind stream: a byte stream to the worker ([`Read`] + [`Write`]) that the
/// ingress relay cannot read or attribute to a worker and the egress relay cannot attribute to a
/// client address.
pub struct BlindStreamClient {
    send: BlindSendHalf,
    recv: BlindRecvHalf,
}

impl BlindStreamClient {
    /// Verify both `DRGRDSC1` descriptors and their inclusive freshness intervals before building
    /// any capsule, then open a stream using exactly the authenticated addresses and hybrid keys.
    pub fn connect_verified(
        ingress_desc: &SignedRelayDescriptor,
        egress_desc: &SignedRelayDescriptor,
        now_unix_s: u64,
        worker_addr: &str,
        cfg: &BlindStreamConfig,
    ) -> Result<Self, BlindStreamError> {
        ingress_desc.verify_at(now_unix_s, RelayRole::Ingress)?;
        egress_desc.verify_at(now_unix_s, RelayRole::Egress)?;
        let ingress = &ingress_desc.descriptor;
        let egress = &egress_desc.descriptor;
        let route = BlindRoute {
            ingress_addr: &ingress.listen_addr,
            ingress_pk: &ingress.kem_public,
            egress_addr: &egress.listen_addr,
            egress_pk: &egress.kem_public,
            worker_addr,
        };
        Self::connect(&route, cfg)
    }

    /// Open a stream over `route` and wait until both relays have answered.
    pub fn connect(route: &BlindRoute<'_>, cfg: &BlindStreamConfig) -> Result<Self, BlindStreamError> {
        Self::connect_with_early_data(route, cfg, &[])
    }

    /// As [`Self::connect`], with `early_data` sent right behind the hello, before any answer:
    /// it reaches the worker one round trip sooner. It is encrypted like all other data under keys
    /// bound to this hello's fresh nonce, is delivered at most once (both relays refuse a replayed
    /// hello before anything behind it is forwarded), and is lost if the handshake fails. No stream
    /// is returned until the ingress confirmation and the egress status frame both verify.
    pub fn connect_with_early_data(
        route: &BlindRoute<'_>,
        cfg: &BlindStreamConfig,
        early_data: &[u8],
    ) -> Result<Self, BlindStreamError> {
        let hello = build_client_hello(route, cfg)?;
        let deadline = HandshakeDeadline::after(cfg.handshake_timeout);
        let mut stream = deadline.connect(route.ingress_addr)?;
        deadline.write_all(&mut stream, &hello.wire)?;

        let link = |label| LinkKey::new(subkey(&hello.ingress_secret, label), cfg.rekey_frames);
        let key = |label| FrameKey::new(subkey(&hello.egress_secret, label), cfg.rekey_frames);
        let mut send = BlindSendHalf {
            stream: stream.try_clone()?,
            key: key(LABEL_TO_WORKER),
            link: link(LABEL_LINK_TO_INGRESS),
            pad_to: cfg.pad_to as usize,
            buf: Vec::new(),
            finished: false,
        };
        deadline.arm(&stream)?;
        send.send(early_data)?;

        let mut reply = [0u8; BLIND_INGRESS_REPLY_LEN];
        deadline.read_exact(&mut stream, &mut reply)?;
        let want = ingress_confirm(&hello.ingress_secret, reply[0], &hello.wire);
        let mut got = [0u8; 32];
        got.copy_from_slice(&reply[1..]);
        // `blake3::Hash` compares in constant time.
        if blake3::Hash::from(want) != blake3::Hash::from(got) {
            return Err(BlindStreamError::IngressAuth);
        }
        if reply[0] != BLIND_STATUS_OK {
            return Err(BlindStreamError::IngressRefused(reply[0]));
        }

        let mut recv = BlindRecvHalf {
            stream,
            key: key(LABEL_TO_CLIENT),
            link: link(LABEL_LINK_TO_CLIENT),
            units: UnitBuf::new(frame_wire_len(cfg.pad_to) + BLIND_LINK_OVERHEAD),
            pending: Vec::new(),
            pending_at: 0,
            finished: false,
        };
        let flags = recv.recv_frame(Some(deadline))?;
        if flags & FLAG_OPEN == 0 || recv.pending.len() != 1 {
            return Err(BlindStreamError::UnexpectedFrame(flags));
        }
        let status = recv.pending[0];
        recv.pending.clear();
        if status != BLIND_STATUS_OK {
            return Err(BlindStreamError::EgressRefused(status));
        }
        recv.stream.set_read_timeout(None)?;
        recv.stream.set_write_timeout(None)?;
        Ok(Self { send, recv })
    }

    /// See [`BlindSendHalf::send`].
    pub fn send(&mut self, data: &[u8]) -> Result<(), BlindStreamError> {
        self.send.send(data)
    }

    /// See [`BlindSendHalf::send_cover`].
    pub fn send_cover(&mut self) -> Result<(), BlindStreamError> {
        self.send.send_cover()
    }

    /// See [`BlindSendHalf::finish`].
    pub fn finish(&mut self) -> Result<(), BlindStreamError> {
        self.send.finish()
    }

    /// See [`BlindRecvHalf::recv`].
    pub fn recv(&mut self) -> Result<Option<Vec<u8>>, BlindStreamError> {
        self.recv.recv()
    }

    /// Set the read timeout of the underlying TCP connection.
    pub fn set_read_timeout(&self, timeout: Option<Duration>) -> io::Result<()> {
        self.recv.stream.set_read_timeout(timeout)
    }

    /// Set the write timeout of the underlying TCP connection.
    pub fn set_write_timeout(&self, timeout: Option<Duration>) -> io::Result<()> {
        self.send.stream.set_write_timeout(timeout)
    }

    /// Shut down one or both directions. Closing the write direction sends an authenticated FIN.
    pub fn shutdown(&mut self, how: Shutdown) -> io::Result<()> {
        match how {
            Shutdown::Write => self.finish().map_err(Into::into),
            Shutdown::Read => self.recv.stream.shutdown(Shutdown::Read),
            Shutdown::Both => {
                self.send.stream.shutdown(Shutdown::Both)?;
                self.recv.stream.shutdown(Shutdown::Both)
            }
        }
    }

    /// The two directions, to use from two threads.
    pub fn into_split(self) -> (BlindSendHalf, BlindRecvHalf) {
        (self.send, self.recv)
    }
}

impl Read for BlindStreamClient {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        self.recv.read(out)
    }
}

impl Write for BlindStreamClient {
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        self.send.write(data)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.send.flush()
    }
}

// ============================================================================
// Relays
// ============================================================================

/// What a relay accepts and for how long it waits.
#[derive(Clone, Debug)]
pub struct BlindRelayPolicy {
    /// Next hops this relay connects to. An ingress relay lists its egress relays, an egress relay
    /// its workers. Empty (the default) refuses every next hop: a relay is never an open proxy
    /// unless built with [`Self::unsafe_open_proxy_for_testing`].
    pub allowed_next_hops: Vec<String>,
    /// Authenticated connections served at once; more are refused once authenticated.
    pub max_connections: usize,
    /// Connections still in their handshake served at once; more are closed on accept. These hold
    /// none of the `max_connections` slots, so unauthenticated peers cannot starve paying streams.
    pub max_pending_handshakes: usize,
    /// How long the whole handshake may take, from accept to the first forwarded byte: one
    /// absolute deadline across every handshake read, write and connect.
    pub handshake_timeout: Duration,
    /// How long the unauthenticated first message may take to arrive (the client hello at an
    /// ingress relay, the challenge exchange at an egress relay), within `handshake_timeout`. This
    /// bounds how long one peer holds a pending-handshake slot without having proven anything.
    pub preauth_timeout: Duration,
    /// Close a stream on which no byte moved in either direction for this long (`None`: never).
    pub idle_timeout: Option<Duration>,
    open_proxy: bool,
}

impl Default for BlindRelayPolicy {
    fn default() -> Self {
        Self {
            allowed_next_hops: Vec::new(),
            max_connections: 1024,
            max_pending_handshakes: 64,
            handshake_timeout: Duration::from_secs(10),
            preauth_timeout: Duration::from_secs(3),
            idle_timeout: Some(Duration::from_secs(600)),
            open_proxy: false,
        }
    }
}

impl BlindRelayPolicy {
    /// A policy that connects to `next_hops` only.
    pub fn only(next_hops: impl IntoIterator<Item = impl Into<String>>) -> Self {
        Self {
            allowed_next_hops: next_hops.into_iter().map(Into::into).collect(),
            ..Self::default()
        }
    }

    /// A relay that connects to any `host:port` a client names: a TCP pivot into whatever network
    /// the relay can reach. For loopback tests only.
    pub fn unsafe_open_proxy_for_testing() -> Self {
        Self { open_proxy: true, ..Self::default() }
    }

    fn allows(&self, addr: &str) -> bool {
        self.open_proxy || self.allowed_next_hops.iter().any(|h| h == addr)
    }
}

/// Decides, per chunk of bytes about to be forwarded, whether a pay session may go on.
pub trait BlindByteMeter: Send {
    /// `false` ends the stream.
    fn admit(&mut self, wire_bytes: usize) -> bool;
}

/// The meter of a pay session (at an ingress relay) or of a pinned ingress relay's
/// [`blind_relay_id`] (at an egress relay), or `None` when the relay does not know it.
pub type BlindMeterFactory = Arc<dyn Fn(&PaySessionId) -> Option<Box<dyn BlindByteMeter>> + Send + Sync>;

struct PayTableMeter {
    table: Arc<Mutex<RelayPayTable>>,
    session: PaySessionId,
    carried: usize,
}

impl BlindByteMeter for PayTableMeter {
    fn admit(&mut self, wire_bytes: usize) -> bool {
        self.carried += wire_bytes;
        let mut table = lock(&self.table);
        let class = table.terms().class;
        let cell = class.payload_bytes();
        while self.carried >= cell {
            if table.admit_cell(&self.session, class).is_err() {
                return false;
            }
            self.carried -= cell;
        }
        true
    }
}

/// Meter streams against `table`: every `payload_bytes` of the table's cell class forwarded in
/// either direction is one cell of the session, refused once the session's unpaid cells reach
/// the table's bound. The ticks that pay for them reach the table by the relay's own channel.
pub fn pay_table_meter(table: Arc<Mutex<RelayPayTable>>) -> BlindMeterFactory {
    Arc::new(move |session: &PaySessionId| {
        let known = lock(&table).gate(session).is_some();
        known.then(|| {
            Box::new(PayTableMeter { table: Arc::clone(&table), session: *session, carried: 0 })
                as Box<dyn BlindByteMeter>
        })
    })
}

/// The meter of one stream, shared by its two directions.
type SharedMeter = Option<Mutex<Box<dyn BlindByteMeter>>>;

fn lock<T: ?Sized>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// The meter of `session`: `Some(None)` at a relay that meters nothing, `None` for a session a
/// metering relay does not know.
fn open_meter(factory: Option<&BlindMeterFactory>, session: &PaySessionId) -> Option<SharedMeter> {
    match factory {
        None => Some(None),
        Some(factory) => factory(session).map(|meter| Some(Mutex::new(meter))),
    }
}

fn meter_admits(meter: &SharedMeter, wire_bytes: usize) -> bool {
    meter.as_ref().is_none_or(|m| lock(m).admit(wire_bytes))
}

// ============================================================================
// Relay I/O
// ============================================================================

fn blind_timeout() -> io::Error {
    io::Error::new(io::ErrorKind::TimedOut, "blind stream deadline elapsed")
}

/// When bytes last moved on a stream, in either direction. Both directions share it: a client that
/// is silent while a long reply streams to it is not idle.
struct Activity {
    limit: Option<Duration>,
    start: Instant,
    /// Milliseconds from `start` to the last byte moved.
    last_ms: AtomicU64,
}

impl Activity {
    fn new(limit: Option<Duration>) -> Self {
        Self { limit, start: Instant::now(), last_ms: AtomicU64::new(0) }
    }

    fn touch(&self) {
        self.last_ms.store(self.start.elapsed().as_millis() as u64, Ordering::Relaxed);
    }

    /// Run one read or write, failing it once nothing has moved on the stream for `limit`.
    async fn guard(&self, op: impl Future<Output = io::Result<usize>>) -> io::Result<usize> {
        tokio::pin!(op);
        let n = match self.limit {
            None => op.await?,
            Some(limit) => loop {
                let idle_at = self.start + Duration::from_millis(self.last_ms.load(Ordering::Relaxed)) + limit;
                match timeout(idle_at.saturating_duration_since(Instant::now()), op.as_mut()).await {
                    Ok(done) => break done?,
                    Err(_) => {
                        // The other direction may have moved bytes while this one waited.
                        let last = self.start + Duration::from_millis(self.last_ms.load(Ordering::Relaxed));
                        if last.elapsed() >= limit {
                            return Err(blind_timeout());
                        }
                    }
                }
            },
        };
        self.touch();
        Ok(n)
    }

    async fn write_all(&self, to: &mut OwnedWriteHalf, mut bytes: &[u8]) -> io::Result<()> {
        while !bytes.is_empty() {
            match self.guard(to.write(bytes)).await? {
                0 => return Err(io::ErrorKind::WriteZero.into()),
                n => bytes = &bytes[n..],
            }
        }
        Ok(())
    }

    /// Read into `units`; `false` at an end of stream between units.
    async fn fill(&self, from: &mut OwnedReadHalf, units: &mut UnitBuf) -> io::Result<bool> {
        let n = self.guard(from.read(units.spare())).await?;
        units.filled(n)
    }
}

async fn connect_nodelay(addr: &str) -> io::Result<TokioTcpStream> {
    let stream = TokioTcpStream::connect(addr).await?;
    stream.set_nodelay(true)?;
    Ok(stream)
}

// The four pumps below take every frame one read delivered, transform them in memory, and write
// the result with one call. Frames that were authenticated and admitted before a bad or unpaid one
// are still delivered; the error then ends the stream.

/// Client to egress at an ingress relay: open the link AEAD, meter the inner frame, pass it on.
async fn ingress_up(
    mut client: OwnedReadHalf,
    mut egress: OwnedWriteHalf,
    meter: &SharedMeter,
    frame_len: usize,
    mut link: LinkKey,
    activity: &Activity,
) -> Result<(), BlindStreamError> {
    let mut units = UnitBuf::new(frame_len + BLIND_LINK_OVERHEAD);
    let mut out = Vec::new();
    while activity.fill(&mut client, &mut units).await? {
        out.clear();
        let mut end = Ok(());
        while let Some(unit) = units.next_unit() {
            match link.open(unit) {
                Ok(_) if !meter_admits(meter, frame_len) => {
                    end = Err(BlindStreamError::IngressRefused(BLIND_STATUS_UNPAID));
                }
                Ok(inner) => {
                    out.extend_from_slice(inner);
                    continue;
                }
                Err(e) => end = Err(e),
            }
            break;
        }
        activity.write_all(&mut egress, &out).await?;
        end?;
    }
    Ok(egress.shutdown().await?)
}

/// Egress to client at an ingress relay: wrap every inner frame in the link AEAD.
async fn ingress_down(
    mut egress: OwnedReadHalf,
    mut client: OwnedWriteHalf,
    meter: &SharedMeter,
    frame_len: usize,
    mut link: LinkKey,
    activity: &Activity,
) -> Result<(), BlindStreamError> {
    let mut units = UnitBuf::new(frame_len);
    let mut out = Vec::new();
    while activity.fill(&mut egress, &mut units).await? {
        out.clear();
        let mut end = Ok(());
        while let Some(inner) = units.next_unit() {
            if !meter_admits(meter, frame_len) {
                end = Err(BlindStreamError::IngressRefused(BLIND_STATUS_UNPAID));
                break;
            }
            link.seal(&mut out, |out| {
                out.extend_from_slice(inner);
                Ok(())
            })?;
        }
        activity.write_all(&mut client, &out).await?;
        end?;
    }
    Ok(client.shutdown().await?)
}

/// Client to worker at an egress relay. An end of stream without an authenticated `FIN` is a cut
/// stream, never a clean end.
async fn egress_up(
    mut ingress: OwnedReadHalf,
    mut worker: OwnedWriteHalf,
    meter: &SharedMeter,
    frame_len: usize,
    mut key: FrameKey,
    activity: &Activity,
) -> Result<(), BlindStreamError> {
    let mut units = UnitBuf::new(frame_len);
    let mut out = Vec::new();
    while activity.fill(&mut ingress, &mut units).await? {
        out.clear();
        let mut end = Ok(());
        let mut finished = false;
        while let Some(unit) = units.next_unit() {
            match key.open(unit) {
                Ok(_) if !meter_admits(meter, frame_len) => {
                    end = Err(BlindStreamError::EgressRefused(BLIND_STATUS_UNPAID));
                }
                Ok((flags, _)) if flags & FLAG_OPEN != 0 => end = Err(BlindStreamError::UnexpectedFrame(flags)),
                Ok((flags, _)) if flags & FLAG_FIN != 0 => finished = true,
                Ok((flags, data)) => {
                    if flags & FLAG_COVER == 0 {
                        out.extend_from_slice(data);
                    }
                    continue;
                }
                Err(e) => end = Err(e),
            }
            break;
        }
        activity.write_all(&mut worker, &out).await?;
        end?;
        if finished {
            return Ok(worker.shutdown().await?);
        }
    }
    Err(missing_fin())
}

/// Worker to client at an egress relay: cut the worker's bytes into padded frames, and end with a
/// `FIN` only when the worker closed its side cleanly.
async fn egress_down(
    mut worker: OwnedReadHalf,
    mut ingress: OwnedWriteHalf,
    meter: &SharedMeter,
    pad_to: usize,
    mut key: FrameKey,
    activity: &Activity,
) -> Result<(), BlindStreamError> {
    let chunk_len = pad_to - 4;
    let mut buf = vec![0u8; (BLIND_DATA_CHUNK / chunk_len).max(1) * chunk_len];
    let mut out = Vec::new();
    loop {
        let n = activity.guard(worker.read(&mut buf)).await?;
        out.clear();
        if n == 0 {
            key.seal(FLAG_FIN, &[], pad_to, &mut out)?;
            activity.write_all(&mut ingress, &out).await?;
            return Ok(ingress.shutdown().await?);
        }
        let mut end = Ok(());
        for chunk in buf[..n].chunks(chunk_len) {
            if !meter_admits(meter, frame_wire_len(pad_to as u32)) {
                end = Err(BlindStreamError::EgressRefused(BLIND_STATUS_UNPAID));
                break;
            }
            key.seal(0, chunk, pad_to, &mut out)?;
        }
        activity.write_all(&mut ingress, &out).await?;
        end?;
    }
}

// ============================================================================
// Accepting
// ============================================================================

/// A relay's two connection budgets: handshakes in flight, and authenticated streams. A peer that
/// has proven nothing holds only a pending slot.
#[derive(Clone)]
struct Slots {
    pending: Arc<Semaphore>,
    active: Arc<Semaphore>,
    max_pending: usize,
    max_active: usize,
}

impl Slots {
    fn new(policy: &BlindRelayPolicy) -> Self {
        let max_pending = policy.max_pending_handshakes.min(Semaphore::MAX_PERMITS);
        let max_active = policy.max_connections.min(Semaphore::MAX_PERMITS);
        Self {
            pending: Arc::new(Semaphore::new(max_pending)),
            active: Arc::new(Semaphore::new(max_active)),
            max_pending,
            max_active,
        }
    }

    fn try_pending(&self) -> Option<Slot> {
        let permit = Arc::clone(&self.pending).try_acquire_owned().ok()?;
        Some(Slot { active: Arc::clone(&self.active), permit })
    }
}

/// One connection's hold on [`Slots`]: pending until [`Self::promote`] moves it to active.
struct Slot {
    active: Arc<Semaphore>,
    permit: OwnedSemaphorePermit,
}

impl Slot {
    /// Trade the pending slot for an active one; `false` when every active slot is taken.
    fn promote(&mut self) -> bool {
        match Arc::clone(&self.active).try_acquire_owned() {
            Ok(permit) => {
                self.permit = permit;
                true
            }
            Err(_) => false,
        }
    }
}

/// The part of a relay that differs between the two hops: serve one accepted connection.
trait BlindRelay: Send + Sync + 'static {
    fn serve_conn(&self, conn: TokioTcpStream, slot: Slot) -> impl Future<Output = Result<(), BlindStreamError>> + Send;
}

/// Held by every connection task; the receiving end learns when the last one is gone.
type OpenConns = Option<tokio::sync::mpsc::Sender<()>>;

/// Accept connections as tasks of the current runtime, dropping those beyond the pending budget.
async fn accept_loop<R: BlindRelay>(relay: Arc<R>, listener: TokioTcpListener, slots: Slots, open: OpenConns) {
    loop {
        let conn = match listener.accept().await {
            Ok((conn, _)) => conn,
            Err(_) => {
                // Out of descriptors, or a peer that left before it was accepted: neither closes
                // the relay.
                tokio::time::sleep(Duration::from_millis(20)).await;
                continue;
            }
        };
        let Some(slot) = slots.try_pending() else { continue };
        let relay = Arc::clone(&relay);
        let open = open.clone();
        tokio::spawn(async move {
            let _open = open;
            let _ = conn.set_nodelay(true);
            let _ = relay.serve_conn(conn, slot).await;
        });
    }
}

/// Worker threads of a relay started with `spawn`, at most. A host that wants more gives the relay
/// its own runtime through `serve_async`.
const RELAY_THREADS: usize = 4;

/// A relay on its own runtime. Dropping the handle stops accepting; streams already open run on
/// until they end.
pub struct BlindRelayHandle {
    addr: SocketAddr,
    slots: Slots,
    stop: Option<oneshot::Sender<()>>,
    stopped: mpsc::Receiver<()>,
}

impl BlindRelayHandle {
    fn spawn<R: BlindRelay>(relay: R, policy: &BlindRelayPolicy, listener: TcpListener) -> io::Result<Self> {
        let addr = listener.local_addr()?;
        listener.set_nonblocking(true)?;
        let slots = Slots::new(policy);
        let runtime = tokio::runtime::Builder::new_multi_thread()
            .worker_threads(thread::available_parallelism().map_or(1, |n| n.get()).min(RELAY_THREADS))
            .thread_name("blind-relay")
            .enable_all()
            .build()?;
        let (stop, stop_rx) = oneshot::channel::<()>();
        let (stopped_tx, stopped) = mpsc::channel();
        let relay_slots = slots.clone();
        // The runtime lives on a thread of its own, because dropping one inside another panics.
        thread::Builder::new().name("blind-relay".into()).spawn(move || {
            runtime.block_on(async move {
                let (open, mut all_closed) = tokio::sync::mpsc::channel(1);
                if let Ok(listener) = TokioTcpListener::from_std(listener) {
                    tokio::select! {
                        _ = stop_rx => {}
                        () = accept_loop(Arc::new(relay), listener, relay_slots, Some(open)) => {}
                    }
                }
                // The listener is closed here.
                let _ = stopped_tx.send(());
                // Every sender is gone once the last connection has ended; nothing is ever sent.
                let _ = all_closed.recv().await;
            });
        })?;
        Ok(Self { addr, slots, stop: Some(stop), stopped })
    }

    pub fn local_addr(&self) -> SocketAddr {
        self.addr
    }

    /// Authenticated streams being served now.
    pub fn active_connections(&self) -> usize {
        self.slots.max_active - self.slots.active.available_permits()
    }

    /// Connections still in their handshake.
    pub fn pending_handshakes(&self) -> usize {
        self.slots.max_pending - self.slots.pending.available_permits()
    }

    /// Stop accepting and wait until the listening socket is closed.
    pub fn stop(&mut self) {
        if let Some(stop) = self.stop.take() {
            let _ = stop.send(());
            let _ = self.stopped.recv();
        }
    }
}

impl Drop for BlindRelayHandle {
    fn drop(&mut self) {
        self.stop();
    }
}

/// The first hop: sees the client's address and the egress relay, and re-encrypts link frames
/// without holding the client-egress stream keys.
pub struct BlindIngressRelay {
    keypair: WorkerKeypair,
    id: [u8; 32],
    policy: BlindRelayPolicy,
    meter: Option<BlindMeterFactory>,
    replay: Mutex<ReplayCache>,
}

impl BlindIngressRelay {
    pub fn new(keypair: WorkerKeypair, policy: BlindRelayPolicy) -> Self {
        let id = blind_relay_id(&keypair.public);
        let replay = Mutex::new(ReplayCache::new(BLIND_REPLAY_CACHE_CAP, now_unix_s()));
        Self { keypair, id, policy, meter: None, replay }
    }

    /// Serve only clients whose hello names a pay session `meter` knows, while it admits them.
    pub fn with_meter(mut self, meter: BlindMeterFactory) -> Self {
        self.meter = Some(meter);
        self
    }

    pub fn public_key(&self) -> &WorkerPublicKey {
        &self.keypair.public
    }

    /// Accept clients on `listener`, on a runtime of the relay's own, until the handle is stopped
    /// or dropped.
    pub fn spawn(self, listener: TcpListener) -> io::Result<BlindRelayHandle> {
        let policy = self.policy.clone();
        BlindRelayHandle::spawn(self, &policy, listener)
    }

    /// Accept clients on `listener` as tasks of the caller's runtime until this future is dropped.
    pub async fn serve_async(self, listener: TokioTcpListener) {
        let slots = Slots::new(&self.policy);
        accept_loop(Arc::new(self), listener, slots, None).await;
    }

    /// Dial the egress relay, answer its challenge for this relay's pinned key, and pass the inner
    /// hello on.
    async fn open_egress(&self, view: &IngressView) -> Result<TokioTcpStream, BlindStreamError> {
        let mut egress = connect_nodelay(&view.egress_addr).await?;
        let mut request = [0u8; BLIND_EGRESS_AUTH_REQUEST_LEN];
        request[..8].copy_from_slice(&BLIND_EGRESS_MAGIC);
        request[8..].copy_from_slice(&self.id);
        egress.write_all(&request).await?;
        let mut challenge = [0u8; BLIND_EGRESS_CHALLENGE_LEN];
        egress.read_exact(&mut challenge).await?;
        let secret = decapsulate(&self.keypair, &challenge, ROLE_INGRESS_AUTH)?;
        let mut answer = Vec::with_capacity(BLIND_EGRESS_AUTH_MAC_LEN + BLIND_INNER_HELLO_LEN);
        answer.extend_from_slice(&ingress_auth_mac(&secret, &self.id, &challenge, &view.inner_hello));
        answer.extend_from_slice(&view.inner_hello);
        egress.write_all(&answer).await?;
        Ok(egress)
    }

    /// Admit the client, or name the status it is refused with.
    fn admit(&self, view: &IngressView, slot: &mut Slot) -> Result<SharedMeter, u8> {
        if !slot.promote() {
            return Err(BLIND_STATUS_BUSY);
        }
        let meter = open_meter(self.meter.as_ref(), &view.pay_session).ok_or(BLIND_STATUS_UNPAID)?;
        if !self.policy.allows(&view.egress_addr) {
            return Err(BLIND_STATUS_REFUSED);
        }
        Ok(meter)
    }

    async fn handshake(
        &self,
        client: &mut TokioTcpStream,
        slot: &mut Slot,
    ) -> Result<(IngressView, TokioTcpStream, SharedMeter), BlindStreamError> {
        let mut hello = vec![0u8; BLIND_CLIENT_HELLO_LEN];
        timeout(self.policy.preauth_timeout, client.read_exact(&mut hello)).await.map_err(|_| blind_timeout())??;
        let view = open_client_hello(&self.keypair, &hello)?;
        let window = freshness_window(self.policy.handshake_timeout);
        // A replayed or stale hello is dropped without an answer, before anything behind it moves.
        // Anyone holding this relay's public key can mint fresh hellos, so nothing is remembered
        // until the stream has an active slot, a known pay session and an allowed egress.
        lock(&self.replay).check(&view.nonce, view.client_unix_s, now_unix_s(), window)?;
        let next = match self.admit(&view, slot) {
            Ok(meter) => {
                // The nonce is taken only now, just before the inner hello moves on. A racing copy
                // that took it first makes this one a replay, dropped unanswered.
                lock(&self.replay).admit(&view.nonce, view.client_unix_s, now_unix_s(), window)?;
                self.open_egress(&view).await.map(|egress| (egress, meter)).map_err(|_| BLIND_STATUS_UNREACHABLE)
            }
            Err(status) => Err(status),
        };
        let status = next.as_ref().err().copied().unwrap_or(BLIND_STATUS_OK);
        let mut reply = [0u8; BLIND_INGRESS_REPLY_LEN];
        reply[0] = status;
        reply[1..].copy_from_slice(&ingress_confirm(&view.secret, status, &hello));
        client.write_all(&reply).await?;
        let (egress, meter) = next.map_err(BlindStreamError::IngressRefused)?;
        Ok((view, egress, meter))
    }
}

impl BlindRelay for BlindIngressRelay {
    async fn serve_conn(&self, mut client: TokioTcpStream, mut slot: Slot) -> Result<(), BlindStreamError> {
        let (view, egress, meter) =
            timeout(self.policy.handshake_timeout, self.handshake(&mut client, &mut slot))
                .await
                .map_err(|_| blind_timeout())??;
        let frame_len = frame_wire_len(view.pad_to);
        let (client_rd, client_wr) = client.into_split();
        let (egress_rd, egress_wr) = egress.into_split();
        let up_link = LinkKey::new(subkey(&view.secret, LABEL_LINK_TO_INGRESS), view.rekey_frames);
        let down_link = LinkKey::new(subkey(&view.secret, LABEL_LINK_TO_CLIENT), view.rekey_frames);
        let activity = Activity::new(self.policy.idle_timeout);
        // The first error drops the other direction, and with it both sockets.
        tokio::try_join!(
            ingress_up(client_rd, egress_wr, &meter, frame_len, up_link, &activity),
            ingress_down(egress_rd, client_wr, &meter, frame_len, down_link, &activity),
        )?;
        Ok(())
    }
}

/// The second hop: sees the ingress relay and the worker, holds the stream keys, and turns the
/// client's frames into the plain byte stream the worker speaks. It serves only ingress relays it
/// pins, each proven by a fresh hybrid challenge.
pub struct BlindEgressRelay {
    keypair: WorkerKeypair,
    policy: BlindRelayPolicy,
    pinned_ingress: HashMap<[u8; 32], WorkerPublicKey>,
    meter: Option<BlindMeterFactory>,
    replay: Mutex<ReplayCache>,
}

impl BlindEgressRelay {
    /// An egress relay pinning no ingress relay yet: it refuses every connection until
    /// [`Self::with_ingress`] pins one.
    pub fn new(keypair: WorkerKeypair, policy: BlindRelayPolicy) -> Self {
        let replay = Mutex::new(ReplayCache::new(BLIND_REPLAY_CACHE_CAP, now_unix_s()));
        Self { keypair, policy, pinned_ingress: HashMap::new(), meter: None, replay }
    }

    /// Serve the ingress relay holding the secret key of `ingress_pk`.
    pub fn with_ingress(mut self, ingress_pk: WorkerPublicKey) -> Self {
        self.pinned_ingress.insert(blind_relay_id(&ingress_pk), ingress_pk);
        self
    }

    /// Meter every authenticated stream against the [`blind_relay_id`] of the ingress relay that
    /// carries it; an ingress `meter` does not know is refused after its challenge.
    pub fn with_meter(mut self, meter: BlindMeterFactory) -> Self {
        self.meter = Some(meter);
        self
    }

    pub fn public_key(&self) -> &WorkerPublicKey {
        &self.keypair.public
    }

    /// Accept ingress relays on `listener`, on a runtime of the relay's own, until the handle is
    /// stopped or dropped.
    pub fn spawn(self, listener: TcpListener) -> io::Result<BlindRelayHandle> {
        let policy = self.policy.clone();
        BlindRelayHandle::spawn(self, &policy, listener)
    }

    /// Accept ingress relays on `listener` as tasks of the caller's runtime until this future is
    /// dropped.
    pub async fn serve_async(self, listener: TokioTcpListener) {
        let slots = Slots::new(&self.policy);
        accept_loop(Arc::new(self), listener, slots, None).await;
    }

    /// Challenge the connecting peer for a pinned ingress key and return the inner hello it passes.
    async fn authenticate_ingress(
        &self,
        ingress: &mut TokioTcpStream,
    ) -> Result<([u8; 32], Vec<u8>), BlindStreamError> {
        let mut request = [0u8; BLIND_EGRESS_AUTH_REQUEST_LEN];
        ingress.read_exact(&mut request).await?;
        if request[..8] != BLIND_EGRESS_MAGIC {
            return Err(BlindStreamError::HandshakeAuth);
        }
        let mut ingress_id = [0u8; 32];
        ingress_id.copy_from_slice(&request[8..]);
        let ingress_pk = self.pinned_ingress.get(&ingress_id).ok_or(BlindStreamError::IngressUnpinned)?;
        let (challenge, secret) = encapsulate(ingress_pk, ROLE_INGRESS_AUTH)?;
        ingress.write_all(&challenge).await?;
        let mut got = [0u8; BLIND_EGRESS_AUTH_MAC_LEN];
        ingress.read_exact(&mut got).await?;
        let mut inner_hello = vec![0u8; BLIND_INNER_HELLO_LEN];
        ingress.read_exact(&mut inner_hello).await?;
        let want = ingress_auth_mac(&secret, &ingress_id, &challenge, &inner_hello);
        // `blake3::Hash` compares in constant time.
        if blake3::Hash::from(want) != blake3::Hash::from(got) {
            return Err(BlindStreamError::IngressUnpinned);
        }
        Ok((ingress_id, inner_hello))
    }

    async fn handshake(
        &self,
        ingress: &mut TokioTcpStream,
        slot: &mut Slot,
    ) -> Result<(EgressView, TokioTcpStream, SharedMeter, FrameKey), BlindStreamError> {
        let (ingress_id, inner_hello) = timeout(self.policy.preauth_timeout, self.authenticate_ingress(ingress))
            .await
            .map_err(|_| blind_timeout())??;
        if !slot.promote() {
            return Err(BlindStreamError::EgressRefused(BLIND_STATUS_BUSY));
        }
        let meter = open_meter(self.meter.as_ref(), &ingress_id)
            .ok_or(BlindStreamError::EgressRefused(BLIND_STATUS_UNPAID))?;
        let view = open_inner_hello(&self.keypair, &inner_hello)?;
        lock(&self.replay).admit(
            &view.nonce,
            view.client_unix_s,
            now_unix_s(),
            freshness_window(self.policy.handshake_timeout),
        )?;
        let worker = if self.policy.allows(&view.worker_addr) {
            connect_nodelay(&view.worker_addr).await.map_err(|_| BLIND_STATUS_UNREACHABLE)
        } else {
            Err(BLIND_STATUS_REFUSED)
        };
        let status = worker.as_ref().err().copied().unwrap_or(BLIND_STATUS_OK);
        let mut key = FrameKey::new(subkey(&view.secret, LABEL_TO_CLIENT), view.rekey_frames);
        let pad_to = view.pad_to as usize;
        let mut opening = Vec::with_capacity(2 * frame_wire_len(view.pad_to));
        key.seal(FLAG_OPEN, &[status], pad_to, &mut opening)?;
        if status != BLIND_STATUS_OK {
            key.seal(FLAG_FIN, &[], pad_to, &mut opening)?;
        }
        ingress.write_all(&opening).await?;
        let worker = worker.map_err(BlindStreamError::EgressRefused)?;
        Ok((view, worker, meter, key))
    }
}

impl BlindRelay for BlindEgressRelay {
    async fn serve_conn(&self, mut ingress: TokioTcpStream, mut slot: Slot) -> Result<(), BlindStreamError> {
        let (view, worker, meter, down_key) =
            timeout(self.policy.handshake_timeout, self.handshake(&mut ingress, &mut slot))
                .await
                .map_err(|_| blind_timeout())??;
        let up_key = FrameKey::new(subkey(&view.secret, LABEL_TO_WORKER), view.rekey_frames);
        let (ingress_rd, ingress_wr) = ingress.into_split();
        let (worker_rd, worker_wr) = worker.into_split();
        let activity = Activity::new(self.policy.idle_timeout);
        // The first error drops the other direction, and with it both sockets.
        tokio::try_join!(
            egress_up(ingress_rd, worker_wr, &meter, frame_wire_len(view.pad_to), up_key, &activity),
            egress_down(worker_rd, ingress_wr, &meter, view.pad_to as usize, down_key, &activity),
        )?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hornet::generate_worker_keypair;
    use std::sync::atomic::{AtomicBool, AtomicUsize};

    /// A worker that answers every byte with itself until the peer finishes.
    fn spawn_echo_worker() -> (SocketAddr, thread::JoinHandle<Vec<SocketAddr>>) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let join = thread::spawn(move || {
            let (mut conn, peer) = listener.accept().unwrap();
            let mut buf = vec![0u8; 16 * 1024];
            loop {
                match conn.read(&mut buf) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => {
                        if conn.write_all(&buf[..n]).is_err() {
                            break;
                        }
                    }
                }
            }
            vec![peer]
        });
        (addr, join)
    }

    struct Net {
        ingress: BlindRelayHandle,
        egress: BlindRelayHandle,
        ingress_pk: WorkerPublicKey,
        egress_pk: WorkerPublicKey,
    }

    /// An egress relay pinning a fresh ingress relay, and that ingress relay listing only it.
    fn spawn_relays(egress_policy: BlindRelayPolicy, meter: Option<BlindMeterFactory>) -> Net {
        let ingress_keypair = generate_worker_keypair();
        let ingress_pk = ingress_keypair.public.clone();
        let egress = BlindEgressRelay::new(generate_worker_keypair(), egress_policy).with_ingress(ingress_pk.clone());
        let egress_pk = egress.public_key().clone();
        let egress = egress.spawn(TcpListener::bind("127.0.0.1:0").unwrap()).unwrap();
        let mut ingress =
            BlindIngressRelay::new(ingress_keypair, BlindRelayPolicy::only([egress.local_addr().to_string()]));
        if let Some(meter) = meter {
            ingress = ingress.with_meter(meter);
        }
        let ingress = ingress.spawn(TcpListener::bind("127.0.0.1:0").unwrap()).unwrap();
        Net { ingress, egress, ingress_pk, egress_pk }
    }

    fn pattern(len: usize, salt: u8) -> Vec<u8> {
        (0..len).map(|i| (i as u8).wrapping_mul(31).wrapping_add(salt)).collect()
    }

    #[test]
    fn blind_stream_echoes_through_two_relays_over_loopback_tcp_across_rekeys() {
        let (worker_addr, worker) = spawn_echo_worker();
        let net = spawn_relays(BlindRelayPolicy::only([worker_addr.to_string()]), None);
        let (ingress_addr, egress_addr, worker_addr) =
            (net.ingress.local_addr().to_string(), net.egress.local_addr().to_string(), worker_addr.to_string());
        let route = BlindRoute {
            ingress_addr: &ingress_addr,
            ingress_pk: &net.ingress_pk,
            egress_addr: &egress_addr,
            egress_pk: &net.egress_pk,
            worker_addr: &worker_addr,
        };
        // Four frames a key: the 300 KiB below cross many ratchets in both directions.
        let cfg = BlindStreamConfig { rekey_frames: 4, pad_to: 16 * 1024, ..BlindStreamConfig::default() };
        let early = pattern(1000, 7);
        let client = BlindStreamClient::connect_with_early_data(&route, &cfg, &early).unwrap();
        let (mut tx, mut rx) = client.into_split();

        let bulk = pattern(300 * 1024, 3);
        let sent = bulk.clone();
        let writer = thread::spawn(move || {
            tx.send(&sent).unwrap();
            tx.send_cover().unwrap();
            tx.send(b"tail").unwrap();
            tx.finish().unwrap();
            tx.frames_sent()
        });
        let mut echoed = Vec::new();
        rx.read_to_end(&mut echoed).unwrap();
        let frames_sent = writer.join().unwrap();

        let mut want = early;
        want.extend_from_slice(&bulk);
        want.extend_from_slice(b"tail");
        assert_eq!(echoed.len(), want.len());
        assert!(echoed == want);
        assert!(frames_sent > 4 && rx.frames_received() > 4, "both directions ratcheted");
        // The worker was reached from the egress relay's host, on a connection of its own.
        let peers = worker.join().unwrap();
        assert_ne!(peers[0], net.ingress.local_addr());
    }

    #[test]
    fn blind_stream_padded_frames_have_one_size_and_cover_frames_are_dropped() {
        let (worker_addr, worker) = spawn_echo_worker();
        let net = spawn_relays(BlindRelayPolicy::only([worker_addr.to_string()]), None);
        let (ingress_addr, egress_addr, worker_addr) =
            (net.ingress.local_addr().to_string(), net.egress.local_addr().to_string(), worker_addr.to_string());
        let route = BlindRoute {
            ingress_addr: &ingress_addr,
            ingress_pk: &net.ingress_pk,
            egress_addr: &egress_addr,
            egress_pk: &net.egress_pk,
            worker_addr: &worker_addr,
        };
        let cfg = BlindStreamConfig { pad_to: 512, ..BlindStreamConfig::default() };
        let mut client = BlindStreamClient::connect(&route, &cfg).unwrap();
        client.send_cover().unwrap();
        client.send(b"one").unwrap();
        client.send_cover().unwrap();
        let long = pattern(2000, 9);
        client.send(&long).unwrap();
        client.finish().unwrap();
        let mut echoed = Vec::new();
        client.read_to_end(&mut echoed).unwrap();
        let mut want = b"one".to_vec();
        want.extend_from_slice(&long);
        assert!(echoed == want);
        worker.join().unwrap();

        // Every padded frame is the same size on the wire, whatever it carries.
        let mut key = FrameKey::new(Zeroizing::new([5u8; 32]), 8);
        let mut sizes = Vec::new();
        for payload in [&b""[..], &b"x"[..], &[0u8; 508][..]] {
            let mut out = Vec::new();
            key.seal(0, payload, 512, &mut out).unwrap();
            sizes.push(out.len());
        }
        assert_eq!(sizes, vec![512 + BLIND_FRAME_OVERHEAD; 3]);
        assert!(matches!(
            key.seal(0, &[0u8; 509], 512, &mut Vec::new()),
            Err(BlindStreamError::FrameTooLarge(509))
        ));
    }

    #[test]
    fn blind_frame_costs_28_bytes_and_refuses_tamper_replay_and_reorder() {
        assert_eq!(BLIND_FRAME_OVERHEAD, 28);
        let secret = Zeroizing::new([9u8; 32]);
        let mut tx = FrameKey::new(secret.clone(), 2);
        let mut rx = FrameKey::new(secret, 2);
        let mut frames = Vec::new();
        for i in 0..5u8 {
            let mut out = Vec::new();
            tx.seal(0, &[i; 100], 104, &mut out).unwrap();
            assert_eq!(out.len(), 104 + BLIND_FRAME_OVERHEAD);
            frames.push(out);
        }
        assert!(matches!(tx.seal(0, &[], 0, &mut Vec::new()), Err(BlindStreamError::InvalidConfig)));
        let open = |rx: &mut FrameKey, frame: &[u8]| {
            rx.open(&mut frame.to_vec()).map(|(_, data)| data.to_vec())
        };
        assert!(open(&mut rx, &frames[0]).unwrap() == [0u8; 100]);
        // Replay of frame 0 and a skip to frame 2 fail exactly like tampering: no sequence oracle.
        assert!(matches!(open(&mut rx, &frames[0]), Err(BlindStreamError::FrameAuth)));
        assert!(matches!(open(&mut rx, &frames[2]), Err(BlindStreamError::FrameAuth)));
        // A flipped ciphertext bit, a flipped masked flag, sequence or length bit do not authenticate.
        for at in [BLIND_FRAME_HEADER_LEN + 3, 4, 5, 0] {
            let mut bad = frames[1].clone();
            bad[at] ^= 1;
            assert!(matches!(open(&mut rx, &bad), Err(BlindStreamError::FrameAuth)));
        }
        // None of that moved the receiver: the stream goes on across the ratchet at frame 2.
        for (i, frame) in frames.iter().enumerate().skip(1) {
            assert!(open(&mut rx, frame).unwrap() == [i as u8; 100]);
        }
    }

    #[test]
    fn blind_hello_shows_each_relay_its_next_hop_only() {
        let (ingress, egress) = (generate_worker_keypair(), generate_worker_keypair());
        let route = BlindRoute {
            ingress_addr: "198.51.100.1:4000",
            ingress_pk: &ingress.public,
            egress_addr: "egress.example:4001",
            egress_pk: &egress.public,
            worker_addr: "worker.example:9000",
        };
        let cfg = BlindStreamConfig { rekey_frames: 77, pad_to: 1024, pay_session: [0xA5; 32], ..Default::default() };
        let hello = build_client_hello(&route, &cfg).unwrap();
        // Two hellos of the same route share neither nonce nor any session key.
        let again = build_client_hello(&route, &cfg).unwrap();
        assert_ne!(*again.ingress_secret, *hello.ingress_secret);
        assert_ne!(*again.egress_secret, *hello.egress_secret);
        assert_eq!(hello.wire.len(), BLIND_CLIENT_HELLO_LEN);
        let contains = |hay: &[u8], needle: &[u8]| hay.windows(needle.len()).any(|w| w == needle);
        assert!(!contains(&hello.wire, b"egress.example"));
        assert!(!contains(&hello.wire, b"worker.example"));

        // The ingress relay reads the egress address and the pay session, and holds an inner hello
        // it can neither open nor find the worker in.
        let at_ingress = open_client_hello(&ingress, &hello.wire).unwrap();
        assert_eq!(at_ingress.egress_addr, "egress.example:4001");
        assert_eq!(at_ingress.pay_session, [0xA5; 32]);
        assert_eq!((at_ingress.rekey_frames, at_ingress.pad_to), (77, 1024));
        assert_eq!(*at_ingress.secret, *hello.ingress_secret);
        assert!(!contains(&at_ingress.inner_hello, b"worker.example"));
        assert!(matches!(
            open_inner_hello(&ingress, &at_ingress.inner_hello),
            Err(BlindStreamError::HandshakeAuth)
        ));

        // The egress relay reads the worker address and the stream parameters; the hello it gets
        // has nothing of the client in it but two ciphertexts.
        let at_egress = open_inner_hello(&egress, &at_ingress.inner_hello).unwrap();
        assert_eq!(at_egress.worker_addr, "worker.example:9000");
        assert_eq!((at_egress.rekey_frames, at_egress.pad_to), (77, 1024));
        assert_eq!(*at_egress.secret, *hello.egress_secret);
        assert_ne!(*at_egress.secret, *at_ingress.secret);

        // A hello for another ingress relay, or one altered on the way, is refused.
        assert!(matches!(open_client_hello(&egress, &hello.wire), Err(BlindStreamError::HandshakeAuth)));
        let mut bad = hello.wire.clone();
        bad[BLIND_CLIENT_HELLO_LEN - 40] ^= 1;
        assert!(matches!(open_client_hello(&ingress, &bad), Err(BlindStreamError::HandshakeAuth)));
        // An ingress relay that never held the key cannot produce the confirmation.
        let honest = ingress_confirm(&hello.ingress_secret, BLIND_STATUS_OK, &hello.wire);
        assert_ne!(honest, ingress_confirm(&[0u8; 32], BLIND_STATUS_OK, &hello.wire));
        assert_ne!(honest, ingress_confirm(&hello.ingress_secret, BLIND_STATUS_REFUSED, &hello.wire));
    }

    struct Budget(usize);

    impl BlindByteMeter for Budget {
        fn admit(&mut self, wire_bytes: usize) -> bool {
            if wire_bytes > self.0 {
                return false;
            }
            self.0 -= wire_bytes;
            true
        }
    }

    #[test]
    fn blind_relays_refuse_unlisted_next_hops_unknown_pay_sessions_and_unpaid_bytes() {
        let (worker_addr, _worker) = spawn_echo_worker();
        let paid: PaySessionId = [0x11; 32];
        let meter: BlindMeterFactory = Arc::new(move |session: &PaySessionId| {
            (*session == paid).then(|| Box::new(Budget(64 * 1024)) as Box<dyn BlindByteMeter>)
        });
        let net = spawn_relays(BlindRelayPolicy::only([worker_addr.to_string()]), Some(meter));
        let (ingress_addr, egress_addr, worker_addr) =
            (net.ingress.local_addr().to_string(), net.egress.local_addr().to_string(), worker_addr.to_string());
        let route = BlindRoute {
            ingress_addr: &ingress_addr,
            ingress_pk: &net.ingress_pk,
            egress_addr: &egress_addr,
            egress_pk: &net.egress_pk,
            worker_addr: &worker_addr,
        };
        let cfg = BlindStreamConfig { pay_session: paid, ..BlindStreamConfig::default() };

        // No pay session the ingress relay knows: refused there, under its authenticated status.
        assert!(matches!(
            BlindStreamClient::connect(&route, &BlindStreamConfig::default()),
            Err(BlindStreamError::IngressRefused(BLIND_STATUS_UNPAID))
        ));
        // A worker the egress relay does not list: refused there, in its first frame.
        let elsewhere = BlindRoute { worker_addr: "127.0.0.1:9", ..route };
        assert!(matches!(
            BlindStreamClient::connect(&elsewhere, &cfg),
            Err(BlindStreamError::EgressRefused(BLIND_STATUS_REFUSED))
        ));
        // A relay key the client has wrong: the ingress relay cannot open the hello and hangs up.
        let stranger = generate_worker_keypair();
        let misaddressed = BlindRoute { ingress_pk: &stranger.public, ..route };
        assert!(matches!(BlindStreamClient::connect(&misaddressed, &cfg), Err(BlindStreamError::Io(_))));

        // A paid session runs until its budget is spent, then the ingress relay cuts it.
        let mut client = BlindStreamClient::connect(&route, &cfg).unwrap();
        client.send(b"within budget").unwrap();
        let mut back = [0u8; 13];
        client.read_exact(&mut back).unwrap();
        assert_eq!(&back, b"within budget");
        let _ = client.send(&pattern(256 * 1024, 1));
        let mut rest = Vec::new();
        assert!(client.read_to_end(&mut rest).is_err(), "a cut stream is not a clean end");
    }

    type Capture = Arc<Mutex<Vec<u8>>>;

    fn capture_copy(mut from: TcpStream, mut to: TcpStream, capture: Capture) {
        let mut buf = [0u8; 16 * 1024];
        loop {
            match from.read(&mut buf) {
                Ok(0) | Err(_) => break,
                Ok(n) => {
                    capture.lock().unwrap().extend_from_slice(&buf[..n]);
                    if to.write_all(&buf[..n]).is_err() {
                        break;
                    }
                }
            }
        }
        let _ = to.shutdown(Shutdown::Write);
    }

    /// One transparent TCP proxy, capturing each direction independently.
    fn spawn_capture(target: SocketAddr) -> (SocketAddr, Capture, Capture, thread::JoinHandle<()>) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let up = Capture::default();
        let down = Capture::default();
        let (up_thread, down_thread) = (Arc::clone(&up), Arc::clone(&down));
        let join = thread::spawn(move || {
            let (incoming, _) = listener.accept().unwrap();
            let outgoing = TcpStream::connect(target).unwrap();
            let from_client = incoming.try_clone().unwrap();
            let to_target = outgoing.try_clone().unwrap();
            let copy_up = thread::spawn(move || capture_copy(from_client, to_target, up_thread));
            capture_copy(outgoing, incoming, down_thread);
            copy_up.join().unwrap();
        });
        (addr, up, down, join)
    }

    fn capture_descriptor(role: RelayRole, addr: SocketAddr, public: WorkerPublicKey, seed: u8) -> SignedRelayDescriptor {
        let ed448 = dregg_id::ed448::Ed448SigningKey::from_seed([seed; 57]);
        let (mldsa_pk, mldsa_sk) = dsig_mldsa::ml_dsa_keygen_from_seed(
            dsig_mldsa::MlDsaLevel::MlDsa44,
            &[seed.wrapping_add(1); 32],
        );
        let descriptor = crate::descriptor::RelayDescriptor {
            role,
            listen_addr: addr.to_string(),
            not_before_unix_s: 10,
            not_after_unix_s: 100,
            kem_public: public,
            ed448_pk: ed448.verifying_key().0,
            mldsa44_pk: mldsa_pk.try_into().unwrap(),
        };
        SignedRelayDescriptor::sign(descriptor, &ed448, &mldsa_sk).unwrap()
    }

    fn assert_no_shared_frame_substrings(left: &[u8], right: &[u8]) {
        use std::collections::HashSet;
        let left_windows: HashSet<[u8; BLIND_TAG_LEN]> = left
            .windows(BLIND_TAG_LEN)
            .map(|window| window.try_into().unwrap())
            .collect();
        for window in right.windows(BLIND_TAG_LEN) {
            let window: [u8; BLIND_TAG_LEN] = window.try_into().unwrap();
            assert!(!left_windows.contains(&window), "a 16-byte frame substring crossed the ingress unchanged");
        }
    }

    /// Every frame between the relays has one size: the capture is a whole number of them.
    fn inner_frames(wire: &[u8], frame_len: usize) -> Vec<&[u8]> {
        assert_eq!(wire.len() % frame_len, 0, "a frame of another size crossed the relays");
        wire.chunks(frame_len).collect()
    }

    #[test]
    fn verified_tunnel_reencrypts_both_links_across_ratchets_and_echoes() {
        let (worker_addr, worker) = spawn_echo_worker();
        let ingress_keypair = generate_worker_keypair();
        let ingress_public = ingress_keypair.public.clone();
        let egress_keypair = generate_worker_keypair();
        let egress_public = egress_keypair.public.clone();
        let egress = BlindEgressRelay::new(egress_keypair, BlindRelayPolicy::only([worker_addr.to_string()]))
            .with_ingress(ingress_public.clone())
            .spawn(TcpListener::bind("127.0.0.1:0").unwrap())
            .unwrap();
        let (ie_addr, ie_up, ie_down, ie_join) = spawn_capture(egress.local_addr());

        let ingress = BlindIngressRelay::new(ingress_keypair, BlindRelayPolicy::only([ie_addr.to_string()]))
            .spawn(TcpListener::bind("127.0.0.1:0").unwrap())
            .unwrap();
        let (ci_addr, ci_up, ci_down, ci_join) = spawn_capture(ingress.local_addr());

        let ingress_desc = capture_descriptor(RelayRole::Ingress, ci_addr, ingress_public, 11);
        let egress_desc = capture_descriptor(RelayRole::Egress, ie_addr, egress_public, 22);
        assert!(matches!(
            BlindStreamClient::connect_verified(
                &ingress_desc,
                &egress_desc,
                101,
                &worker_addr.to_string(),
                &BlindStreamConfig::default(),
            ),
            Err(BlindStreamError::Descriptor(crate::descriptor::RelayDescriptorError::Expired))
        ));

        let cfg = BlindStreamConfig { rekey_frames: 4, ..BlindStreamConfig::default() };
        let mut client = BlindStreamClient::connect_verified(
            &ingress_desc,
            &egress_desc,
            50,
            &worker_addr.to_string(),
            &cfg,
        )
        .unwrap();
        let bulk = pattern(200 * 1024, 41);
        client.send(&bulk).unwrap();
        client.send_cover().unwrap();
        client.send(b"tail").unwrap();
        client.finish().unwrap();
        let mut echoed = Vec::new();
        client.read_to_end(&mut echoed).unwrap();
        let mut want = bulk;
        want.extend_from_slice(b"tail");
        assert_eq!(echoed, want);
        assert!(client.send.frames_sent() > 4 && client.recv.frames_received() > 4);
        assert!(client.send.link.seq > 4);
        assert!(client.recv.link.seq > 4);
        drop(client);
        worker.join().unwrap();
        ci_join.join().unwrap();
        ie_join.join().unwrap();

        let ci_up = ci_up.lock().unwrap();
        let ci_down = ci_down.lock().unwrap();
        let ie_up = ie_up.lock().unwrap();
        let ie_down = ie_down.lock().unwrap();
        // Skip only the handshake substrate. Every compared byte below is a post-handshake frame.
        let client_to_ingress = &ci_up[BLIND_CLIENT_HELLO_LEN..];
        let ingress_to_egress =
            &ie_up[BLIND_EGRESS_AUTH_REQUEST_LEN + BLIND_EGRESS_AUTH_MAC_LEN + BLIND_INNER_HELLO_LEN..];
        let ingress_to_client = &ci_down[BLIND_INGRESS_REPLY_LEN..];
        let egress_to_ingress = &ie_down[BLIND_EGRESS_CHALLENGE_LEN..];
        assert!(!client_to_ingress.is_empty() && !ingress_to_egress.is_empty());
        assert!(!ingress_to_client.is_empty() && !egress_to_ingress.is_empty());
        assert_no_shared_frame_substrings(client_to_ingress, ingress_to_egress);
        assert_no_shared_frame_substrings(ingress_to_client, egress_to_ingress);
        let frame_len = frame_wire_len(cfg.pad_to);
        for frame in inner_frames(ingress_to_egress, frame_len) {
            assert!(!client_to_ingress.windows(frame.len()).any(|window| window == frame));
        }
        for frame in inner_frames(egress_to_ingress, frame_len) {
            assert!(!ingress_to_client.windows(frame.len()).any(|window| window == frame));
        }
    }

    /// A worker that echoes on every connection it accepts and counts them.
    fn spawn_counting_echo_worker() -> (SocketAddr, Arc<AtomicUsize>) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let count = Arc::new(AtomicUsize::new(0));
        let counter = Arc::clone(&count);
        thread::spawn(move || {
            for conn in listener.incoming() {
                let Ok(mut conn) = conn else { continue };
                counter.fetch_add(1, Ordering::AcqRel);
                thread::spawn(move || {
                    let mut buf = vec![0u8; 16 * 1024];
                    while let Ok(n @ 1..) = conn.read(&mut buf) {
                        if conn.write_all(&buf[..n]).is_err() {
                            break;
                        }
                    }
                });
            }
        });
        (addr, count)
    }

    #[test]
    fn blind_replayed_hello_and_frames_never_reach_the_worker_twice() {
        let (worker_addr, worker_conns) = spawn_counting_echo_worker();
        let net = spawn_relays(BlindRelayPolicy::only([worker_addr.to_string()]), None);
        let (ci_addr, ci_up, _ci_down, ci_join) = spawn_capture(net.ingress.local_addr());
        let (ingress_addr, egress_addr, worker_addr) =
            (ci_addr.to_string(), net.egress.local_addr().to_string(), worker_addr.to_string());
        let route = BlindRoute {
            ingress_addr: &ingress_addr,
            ingress_pk: &net.ingress_pk,
            egress_addr: &egress_addr,
            egress_pk: &net.egress_pk,
            worker_addr: &worker_addr,
        };
        let mut client =
            BlindStreamClient::connect_with_early_data(&route, &BlindStreamConfig::default(), b"pay me once").unwrap();
        client.finish().unwrap();
        let mut echoed = Vec::new();
        client.read_to_end(&mut echoed).unwrap();
        assert_eq!(echoed, b"pay me once");
        drop(client);
        ci_join.join().unwrap();
        assert_eq!(worker_conns.load(Ordering::Acquire), 1);

        // The recorder replays the whole client-to-ingress transcript, `hello ‖ frames`.
        let transcript = ci_up.lock().unwrap().clone();
        assert!(transcript.len() > BLIND_CLIENT_HELLO_LEN);
        let mut replay = TcpStream::connect(net.ingress.local_addr()).unwrap();
        replay.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        replay.write_all(&transcript).unwrap();
        let mut answer = Vec::new();
        let _ = replay.read_to_end(&mut answer);
        assert!(answer.is_empty(), "a replayed hello gets no answer at all");
        thread::sleep(Duration::from_millis(200));
        assert_eq!(worker_conns.load(Ordering::Acquire), 1, "the replay reached the worker");
    }

    #[test]
    fn blind_replay_cache_refuses_repeats_and_stamps_outside_the_window() {
        let mut cache = ReplayCache::new(2, 0);
        let window = freshness_window(Duration::from_secs(10));
        let now = 1_000_000;
        cache.admit(&[1; 32], now, now, window).unwrap();
        assert!(matches!(cache.admit(&[1; 32], now, now + 1, window), Err(BlindStreamError::Replay)));
        assert!(matches!(cache.admit(&[2; 32], now - window - 1, now, window), Err(BlindStreamError::Stale)));
        let future = now + BLIND_MAX_CLOCK_SKEW.as_secs() + 1;
        assert!(matches!(cache.admit(&[3; 32], future, now, window), Err(BlindStreamError::Stale)));
        cache.admit(&[4; 32], now, now, window).unwrap();
        // Full of unexpired nonces: refuse rather than forget one.
        assert!(matches!(cache.admit(&[5; 32], now, now, window), Err(BlindStreamError::Stale)));
        // Once the first nonces expire their slots free up, and their stamps are refused anyway.
        cache.admit(&[5; 32], now + window + 1, now + window + 1, window).unwrap();
        assert!(matches!(cache.admit(&[1; 32], now, now + window + 1, window), Err(BlindStreamError::Stale)));
    }

    #[test]
    fn blind_egress_serves_only_pinned_ingress_and_policies_fail_closed() {
        assert!(!BlindRelayPolicy::default().allows("127.0.0.1:1"));
        assert!(BlindRelayPolicy::only(["127.0.0.1:1"]).allows("127.0.0.1:1"));
        assert!(!BlindRelayPolicy::only(["127.0.0.1:1"]).allows("10.0.0.1:22"));
        assert!(BlindRelayPolicy::unsafe_open_proxy_for_testing().allows("10.0.0.1:22"));

        let (worker_addr, worker_conns) = spawn_counting_echo_worker();
        let egress = BlindEgressRelay::new(generate_worker_keypair(), BlindRelayPolicy::only([worker_addr.to_string()]))
            .with_ingress(generate_worker_keypair().public.clone());
        let egress_pk = egress.public_key().clone();
        let egress = egress.spawn(TcpListener::bind("127.0.0.1:0").unwrap()).unwrap();

        // A raw peer naming an unpinned id gets no challenge: the egress hangs up.
        let mut raw = TcpStream::connect(egress.local_addr()).unwrap();
        raw.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        let mut request = [0u8; BLIND_EGRESS_AUTH_REQUEST_LEN];
        request[..8].copy_from_slice(&BLIND_EGRESS_MAGIC);
        request[8..].copy_from_slice(&[0x42; 32]);
        raw.write_all(&request).unwrap();
        let mut answer = Vec::new();
        let _ = raw.read_to_end(&mut answer);
        assert!(answer.is_empty());

        // A real ingress relay the egress does not pin cannot carry a client to the worker.
        let stranger = BlindIngressRelay::new(
            generate_worker_keypair(),
            BlindRelayPolicy::only([egress.local_addr().to_string()]),
        );
        let stranger_pk = stranger.public_key().clone();
        let stranger = stranger.spawn(TcpListener::bind("127.0.0.1:0").unwrap()).unwrap();
        let (ingress_addr, egress_addr, worker_addr) =
            (stranger.local_addr().to_string(), egress.local_addr().to_string(), worker_addr.to_string());
        let route = BlindRoute {
            ingress_addr: &ingress_addr,
            ingress_pk: &stranger_pk,
            egress_addr: &egress_addr,
            egress_pk: &egress_pk,
            worker_addr: &worker_addr,
        };
        assert!(matches!(
            BlindStreamClient::connect(&route, &BlindStreamConfig::default()),
            Err(BlindStreamError::IngressRefused(BLIND_STATUS_UNREACHABLE))
        ));
        // An ingress relay with the default policy refuses every egress relay.
        let closed = BlindIngressRelay::new(generate_worker_keypair(), BlindRelayPolicy::default());
        let closed_pk = closed.public_key().clone();
        let closed = closed.spawn(TcpListener::bind("127.0.0.1:0").unwrap()).unwrap();
        let closed_addr = closed.local_addr().to_string();
        let route = BlindRoute { ingress_addr: &closed_addr, ingress_pk: &closed_pk, ..route };
        assert!(matches!(
            BlindStreamClient::connect(&route, &BlindStreamConfig::default()),
            Err(BlindStreamError::IngressRefused(BLIND_STATUS_REFUSED))
        ));
        assert_eq!(worker_conns.load(Ordering::Acquire), 0);
        assert_eq!(egress.active_connections(), 0);
    }

    #[tokio::test(flavor = "current_thread")]
    async fn async_blind_relays_pump_32_concurrent_streams_on_one_runtime() {
        const STREAMS: usize = 32;
        let worker_listener = TokioTcpListener::bind("127.0.0.1:0").await.unwrap();
        let worker_addr = worker_listener.local_addr().unwrap();
        let worker = tokio::spawn(async move {
            let mut echo_tasks = Vec::new();
            for _ in 0..STREAMS {
                let (mut conn, _) = worker_listener.accept().await.unwrap();
                echo_tasks.push(tokio::spawn(async move {
                    let mut buf = vec![0u8; 16 * 1024];
                    loop {
                        let n = match conn.read(&mut buf).await {
                            Ok(0) | Err(_) => break,
                            Ok(n) => n,
                        };
                        if conn.write_all(&buf[..n]).await.is_err() {
                            break;
                        }
                    }
                }));
            }
            let count = echo_tasks.len();
            for task in echo_tasks {
                task.await.unwrap();
            }
            count
        });

        let ingress_keypair = generate_worker_keypair();
        let ingress_pk = ingress_keypair.public.clone();
        let egress_relay = BlindEgressRelay::new(generate_worker_keypair(), BlindRelayPolicy::only([worker_addr.to_string()]))
            .with_ingress(ingress_pk.clone());
        let egress_pk = egress_relay.public_key().clone();
        let egress_listener = TokioTcpListener::bind("127.0.0.1:0").await.unwrap();
        let egress_addr = egress_listener.local_addr().unwrap();
        let egress_task = tokio::spawn(egress_relay.serve_async(egress_listener));

        let ingress_relay = BlindIngressRelay::new(ingress_keypair, BlindRelayPolicy::only([egress_addr.to_string()]));
        let ingress_listener = TokioTcpListener::bind("127.0.0.1:0").await.unwrap();
        let ingress_addr = ingress_listener.local_addr().unwrap();
        let ingress_task = tokio::spawn(ingress_relay.serve_async(ingress_listener));

        let mut clients = Vec::new();
        for i in 0..STREAMS {
            let (ingress_addr, egress_addr, worker_addr) =
                (ingress_addr.to_string(), egress_addr.to_string(), worker_addr.to_string());
            let (ingress_pk, egress_pk) = (ingress_pk.clone(), egress_pk.clone());
            clients.push(tokio::task::spawn_blocking(move || {
                let route = BlindRoute {
                    ingress_addr: &ingress_addr,
                    ingress_pk: &ingress_pk,
                    egress_addr: &egress_addr,
                    egress_pk: &egress_pk,
                    worker_addr: &worker_addr,
                };
                let cfg = BlindStreamConfig { rekey_frames: 3, pad_to: 1024, ..BlindStreamConfig::default() };
                let mut client = BlindStreamClient::connect(&route, &cfg).unwrap();
                let mut want = pattern(4096 + 17 * i, (i as u8).wrapping_add(1));
                client.send(&want).unwrap();
                client.send_cover().unwrap();
                client.send(b"tail").unwrap();
                client.finish().unwrap();
                want.extend_from_slice(b"tail");
                let mut echoed = Vec::new();
                while let Some(chunk) = client.recv().unwrap() {
                    echoed.extend_from_slice(&chunk);
                }
                assert_eq!(echoed, want, "stream {i} corrupted");
            }));
        }
        for client in clients {
            client.await.unwrap();
        }
        assert_eq!(worker.await.unwrap(), STREAMS, "every stream reached the worker exactly once");
        ingress_task.abort();
        egress_task.abort();
    }

    #[test]
    fn blind_frame_headers_hide_cover_fin_sequence_and_length() {
        let pad = 256usize;
        let mut tx = FrameKey::new(Zeroizing::new([3u8; 32]), 1 << 20);
        let mut rx = FrameKey::new(Zeroizing::new([3u8; 32]), 1 << 20);
        let kinds = [0, FLAG_COVER, 0, FLAG_FIN, FLAG_COVER, FLAG_OPEN];
        for (seq, &flags) in kinds.iter().enumerate() {
            let mut out = Vec::new();
            let payload: &[u8] = if flags == 0 { b"data" } else { &[] };
            tx.seal(flags, payload, pad, &mut out).unwrap();
            assert_eq!(out.len(), frame_wire_len(pad as u32), "cover, FIN and data frames share one size");
            let clear_word = ((seq as u64) << 8) | u64::from(flags);
            assert_ne!(read_u64(&out[4..]), clear_word, "sequence and flags travel masked");
            assert_ne!(read_u32(&out) as usize, pad, "length travels masked");
            let (got_flags, data) = rx.open(&mut out).unwrap();
            assert_eq!(got_flags, flags);
            assert_eq!(data, payload);
        }
    }

    #[test]
    fn blind_pending_handshakes_never_hold_authenticated_slots() {
        let slots = Slots::new(&BlindRelayPolicy {
            max_pending_handshakes: 2,
            max_connections: 1,
            ..BlindRelayPolicy::default()
        });
        let free = |slots: &Slots| (slots.pending.available_permits(), slots.active.available_permits());
        let mut a = slots.try_pending().unwrap();
        let mut b = slots.try_pending().unwrap();
        assert!(slots.try_pending().is_none());
        assert!(a.promote());
        assert_eq!(free(&slots), (1, 0));
        assert!(!b.promote(), "the active budget is full");
        drop(b);
        let c = slots.try_pending().unwrap();
        drop((a, c));
        assert_eq!(free(&slots), (2, 1));
    }

    /// Send `wire` as a hello on a fresh raw connection and return the ingress status byte, or
    /// `None` when the relay hangs up without answering.
    fn raw_hello_status(ingress: SocketAddr, wire: &[u8]) -> Option<u8> {
        let mut conn = TcpStream::connect(ingress).unwrap();
        conn.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        conn.write_all(wire).unwrap();
        let mut reply = [0u8; BLIND_INGRESS_REPLY_LEN];
        conn.read_exact(&mut reply).ok().map(|()| reply[0])
    }

    struct AdmitAll;

    impl BlindByteMeter for AdmitAll {
        fn admit(&mut self, _wire_bytes: usize) -> bool {
            true
        }
    }

    const PAID_SESSION: PaySessionId = [7u8; 32];

    fn paid_session_meter() -> BlindMeterFactory {
        Arc::new(|session: &PaySessionId| {
            (*session == PAID_SESSION).then(|| Box::new(AdmitAll) as Box<dyn BlindByteMeter>)
        })
    }

    #[test]
    fn blind_refused_hellos_never_fill_the_ingress_replay_cache() {
        const CAP: usize = 8;
        let (worker_addr, _worker_conns) = spawn_counting_echo_worker();
        let ingress_keypair = generate_worker_keypair();
        let ingress_pk = ingress_keypair.public.clone();
        let egress = BlindEgressRelay::new(generate_worker_keypair(), BlindRelayPolicy::only([worker_addr.to_string()]))
            .with_ingress(ingress_pk.clone());
        let egress_pk = egress.public_key().clone();
        let egress = egress.spawn(TcpListener::bind("127.0.0.1:0").unwrap()).unwrap();
        let mut ingress =
            BlindIngressRelay::new(ingress_keypair, BlindRelayPolicy::only([egress.local_addr().to_string()]))
                .with_meter(paid_session_meter());
        ingress.replay = Mutex::new(ReplayCache::new(CAP, 0));
        let ingress = ingress.spawn(TcpListener::bind("127.0.0.1:0").unwrap()).unwrap();
        let (ingress_addr, egress_addr, worker_addr) =
            (ingress.local_addr().to_string(), egress.local_addr().to_string(), worker_addr.to_string());
        let route = BlindRoute {
            ingress_addr: &ingress_addr,
            ingress_pk: &ingress_pk,
            egress_addr: &egress_addr,
            egress_pk: &egress_pk,
            worker_addr: &worker_addr,
        };
        let paid = BlindStreamConfig { pay_session: PAID_SESSION, ..BlindStreamConfig::default() };

        // Fresh, validly sealed hellos that the relay refuses: an egress it does not list, and an
        // allowed egress under a pay session its meter does not know. Four times the cache cap.
        let refused_egress = BlindRoute { egress_addr: "127.0.0.1:1", ..route };
        for _ in 0..2 * CAP {
            let hello = build_client_hello(&refused_egress, &paid).unwrap();
            assert_eq!(raw_hello_status(ingress.local_addr(), &hello.wire), Some(BLIND_STATUS_REFUSED));
            let hello = build_client_hello(&route, &BlindStreamConfig::default()).unwrap();
            assert_eq!(raw_hello_status(ingress.local_addr(), &hello.wire), Some(BLIND_STATUS_UNPAID));
        }

        // An honest paying client still gets through.
        let mut client = BlindStreamClient::connect_with_early_data(&route, &paid, b"still open").unwrap();
        client.finish().unwrap();
        let mut echoed = Vec::new();
        client.read_to_end(&mut echoed).unwrap();
        assert_eq!(echoed, b"still open");
        drop(client);

        // A copy of an admitted hello is still dropped without an answer.
        let hello = build_client_hello(&route, &paid).unwrap();
        assert_eq!(raw_hello_status(ingress.local_addr(), &hello.wire), Some(BLIND_STATUS_OK));
        assert_eq!(raw_hello_status(ingress.local_addr(), &hello.wire), None);
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn async_blind_refused_hellos_never_fill_the_ingress_replay_cache() {
        const CAP: usize = 4;
        let mut ingress = BlindIngressRelay::new(generate_worker_keypair(), BlindRelayPolicy::only(["127.0.0.1:1"]))
            .with_meter(paid_session_meter());
        ingress.replay = Mutex::new(ReplayCache::new(CAP, 0));
        let ingress_pk = ingress.public_key().clone();
        let listener = TokioTcpListener::bind("127.0.0.1:0").await.unwrap();
        let ingress_addr = listener.local_addr().unwrap();
        let relay = tokio::spawn(ingress.serve_async(listener));

        tokio::task::spawn_blocking(move || {
            let egress_pk = generate_worker_keypair().public.clone();
            let ingress_addr_s = ingress_addr.to_string();
            let route = BlindRoute {
                ingress_addr: &ingress_addr_s,
                ingress_pk: &ingress_pk,
                egress_addr: "127.0.0.1:2",
                egress_pk: &egress_pk,
                worker_addr: "127.0.0.1:3",
            };
            let paid = BlindStreamConfig { pay_session: PAID_SESSION, ..BlindStreamConfig::default() };
            for _ in 0..4 * CAP {
                let hello = build_client_hello(&route, &paid).unwrap();
                assert_eq!(raw_hello_status(ingress_addr, &hello.wire), Some(BLIND_STATUS_REFUSED));
            }
            // A hello passing every gate takes a nonce (nothing listens on the allowed egress, so
            // the answer is UNREACHABLE rather than Stale), and its copy is a replay.
            let allowed = BlindRoute { egress_addr: "127.0.0.1:1", ..route };
            let hello = build_client_hello(&allowed, &paid).unwrap();
            assert_eq!(raw_hello_status(ingress_addr, &hello.wire), Some(BLIND_STATUS_UNREACHABLE));
            assert_eq!(raw_hello_status(ingress_addr, &hello.wire), None);
        })
        .await
        .unwrap();
        relay.abort();
    }

    #[test]
    fn blind_replay_cache_check_remembers_nothing_and_sweeps_by_expiry() {
        let window = freshness_window(Duration::from_secs(10));
        let skew = BLIND_MAX_CLOCK_SKEW.as_secs();
        let now = 1_000_000;
        let mut cache = ReplayCache::new(2, 0);
        for i in 0..16u8 {
            cache.check(&[i; 32], now, now, window).unwrap();
        }
        assert!(cache.seen.is_empty(), "check never inserts");
        cache.check(&[1; 32], now, now, window).unwrap();
        cache.admit(&[1; 32], now, now, window).unwrap();
        assert!(matches!(cache.check(&[1; 32], now, now, window), Err(BlindStreamError::Replay)));
        assert!(matches!(cache.admit(&[1; 32], now, now, window), Err(BlindStreamError::Replay)));

        // A future-stamped nonce admitted first does not hold back one that expires earlier.
        let mut cache = ReplayCache::new(2, 0);
        cache.admit(&[0xf0; 32], now + skew, now, window).unwrap();
        cache.admit(&[0x0e; 32], now + 1 - window, now, window).unwrap();
        cache.sweep(now + 2);
        assert_eq!(cache.seen.len(), 1);
        assert!(cache.seen.contains_key(&[0xf0; 32]));
        cache.admit(&[0x55; 32], now + 2, now + 2, window).unwrap();
        assert_eq!(cache.seen.len(), cache.expiries.len());
    }

    /// Feed one byte of `0xAA` every `every` into `conn` until `stop` is set or a write fails.
    fn spawn_dribbler(mut conn: TcpStream, every: Duration, stop: Arc<AtomicBool>) -> thread::JoinHandle<()> {
        thread::spawn(move || {
            while !stop.load(Ordering::Acquire) {
                if conn.write_all(&[0xaa]).is_err() {
                    return;
                }
                thread::sleep(every);
            }
        })
    }

    fn accepted_pair() -> (TcpStream, TcpStream) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let (server, _) = listener.accept().unwrap();
        (client, server)
    }

    /// Serve one accepted connection to its end.
    fn serve_one<R: BlindRelay>(relay: &R, conn: TcpStream) -> Result<(), BlindStreamError> {
        conn.set_nonblocking(true).unwrap();
        let slot = Slots::new(&BlindRelayPolicy::default()).try_pending().unwrap();
        tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap()
            .block_on(async { relay.serve_conn(TokioTcpStream::from_std(conn).unwrap(), slot).await })
    }

    fn assert_cut_by_deadline(result: Result<(), BlindStreamError>, took: Duration, by: Duration) {
        assert!(
            matches!(&result, Err(BlindStreamError::Io(e)) if e.kind() == io::ErrorKind::TimedOut),
            "{result:?}"
        );
        assert!(took >= by.saturating_sub(Duration::from_millis(50)), "cut early: {took:?}");
        assert!(took < by + Duration::from_millis(700), "a dribbling peer outlived the deadline: {took:?}");
    }

    #[test]
    fn blind_handshake_deadline_cuts_a_dribbling_peer() {
        // Ingress: the hello must arrive within the pre-auth deadline, however steadily it trickles.
        let policy = BlindRelayPolicy {
            handshake_timeout: Duration::from_secs(5),
            preauth_timeout: Duration::from_millis(600),
            ..BlindRelayPolicy::unsafe_open_proxy_for_testing()
        };
        let ingress = BlindIngressRelay::new(generate_worker_keypair(), policy.clone());
        let (client, server) = accepted_pair();
        let stop = Arc::new(AtomicBool::new(false));
        let dribble = spawn_dribbler(client, policy.preauth_timeout / 2, Arc::clone(&stop));
        let started = Instant::now();
        let result = serve_one(&ingress, server);
        assert_cut_by_deadline(result, started.elapsed(), policy.preauth_timeout);
        stop.store(true, Ordering::Release);
        dribble.join().unwrap();

        // Egress: the pre-auth deadline never extends the whole-handshake deadline.
        let policy = BlindRelayPolicy {
            handshake_timeout: Duration::from_millis(600),
            preauth_timeout: Duration::from_secs(5),
            ..BlindRelayPolicy::unsafe_open_proxy_for_testing()
        };
        let ingress_pk = generate_worker_keypair().public.clone();
        let egress = BlindEgressRelay::new(generate_worker_keypair(), policy.clone()).with_ingress(ingress_pk.clone());
        let (mut client, server) = accepted_pair();
        // A well-formed request naming the pinned ingress, then the answer one byte at a time.
        let mut request = [0u8; BLIND_EGRESS_AUTH_REQUEST_LEN];
        request[..8].copy_from_slice(&BLIND_EGRESS_MAGIC);
        request[8..].copy_from_slice(&blind_relay_id(&ingress_pk));
        client.write_all(&request).unwrap();
        let stop = Arc::new(AtomicBool::new(false));
        let dribble = spawn_dribbler(client, policy.handshake_timeout / 2, Arc::clone(&stop));
        let started = Instant::now();
        let result = serve_one(&egress, server);
        assert_cut_by_deadline(result, started.elapsed(), policy.handshake_timeout);
        stop.store(true, Ordering::Release);
        dribble.join().unwrap();
    }

    /// Relays in front of a worker that runs `serve` on its one connection, and a client stream.
    fn stream_to(
        serve: impl FnOnce(TcpStream) + Send + 'static,
        idle_timeout: Option<Duration>,
        cfg: &BlindStreamConfig,
    ) -> (Net, BlindStreamClient) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let worker_addr = listener.local_addr().unwrap().to_string();
        thread::spawn(move || serve(listener.accept().unwrap().0));
        let ingress_keypair = generate_worker_keypair();
        let ingress_pk = ingress_keypair.public.clone();
        let policy = |hop: &str| BlindRelayPolicy { idle_timeout, ..BlindRelayPolicy::only([hop]) };
        let egress = BlindEgressRelay::new(generate_worker_keypair(), policy(&worker_addr)).with_ingress(ingress_pk.clone());
        let egress_pk = egress.public_key().clone();
        let egress = egress.spawn(TcpListener::bind("127.0.0.1:0").unwrap()).unwrap();
        let egress_addr = egress.local_addr().to_string();
        let ingress = BlindIngressRelay::new(ingress_keypair, policy(&egress_addr))
            .spawn(TcpListener::bind("127.0.0.1:0").unwrap())
            .unwrap();
        let ingress_addr = ingress.local_addr().to_string();
        let route = BlindRoute {
            ingress_addr: &ingress_addr,
            ingress_pk: &ingress_pk,
            egress_addr: &egress_addr,
            egress_pk: &egress_pk,
            worker_addr: &worker_addr,
        };
        let client = BlindStreamClient::connect(&route, cfg).unwrap();
        (Net { ingress, egress, ingress_pk, egress_pk }, client)
    }

    #[test]
    fn a_reply_longer_than_the_idle_timeout_is_not_cut_while_the_client_is_silent() {
        let idle = Duration::from_millis(400);
        let reply = |mut conn: TcpStream| {
            for i in 0..12u8 {
                conn.write_all(&[i; 100]).unwrap();
                thread::sleep(Duration::from_millis(100));
            }
        };
        let (_net, mut client) = stream_to(reply, Some(idle), &BlindStreamConfig::default());
        let mut got = Vec::new();
        client.read_to_end(&mut got).unwrap();
        assert_eq!(got.len(), 1200);

        // With nothing moving either way the stream does end, as an error.
        let (_net, mut client) =
            stream_to(|conn| { thread::sleep(Duration::from_secs(5)); drop(conn) }, Some(idle), &BlindStreamConfig::default());
        let started = Instant::now();
        assert!(client.recv().is_err());
        assert!(started.elapsed() < Duration::from_secs(4));
    }

    #[test]
    fn a_worker_that_resets_its_connection_is_not_a_clean_end() {
        let (_net, mut client) = stream_to(
            |mut conn| {
                conn.write_all(b"half a rep").unwrap();
                // Closing with unread bytes in the receive buffer resets the connection.
                thread::sleep(Duration::from_millis(300));
            },
            None,
            &BlindStreamConfig::default(),
        );
        client.send(b"a request the worker never reads").unwrap();
        let mut got = Vec::new();
        assert!(client.read_to_end(&mut got).is_err(), "a cut reply read as a complete one");
    }

    #[test]
    fn a_timed_out_receive_can_be_repeated() {
        let cfg = BlindStreamConfig { pad_to: 64 * 1024, ..BlindStreamConfig::default() };
        let late = |mut conn: TcpStream| {
            thread::sleep(Duration::from_millis(300));
            conn.write_all(b"late").unwrap();
        };
        let (_net, mut client) = stream_to(late, None, &cfg);
        client.set_read_timeout(Some(Duration::from_millis(20))).unwrap();
        let mut timeouts = 0;
        let got = loop {
            match client.recv() {
                Ok(data) => break data,
                Err(BlindStreamError::Io(e)) if matches!(e.kind(), io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut) => {
                    timeouts += 1;
                }
                Err(e) => panic!("{e}"),
            }
        };
        assert_eq!(got.as_deref(), Some(&b"late"[..]));
        assert!(timeouts > 0);
    }

    #[test]
    fn units_survive_reads_cut_at_every_byte() {
        let wire = pattern(35, 1);
        for step in 1..=35 {
            let mut units = UnitBuf::new(7);
            let mut got = Vec::new();
            for piece in wire.chunks(step) {
                units.spare()[..piece.len()].copy_from_slice(piece);
                assert!(units.filled(piece.len()).unwrap());
                while let Some(unit) = units.next_unit() {
                    got.extend_from_slice(unit);
                }
            }
            assert_eq!(got, wire);
            assert!(!units.filled(0).unwrap());
            units.spare()[0] = 1;
            assert!(units.filled(1).unwrap());
            assert!(units.next_unit().is_none());
            assert!(units.filled(0).is_err(), "an end inside a unit");
        }
    }

    #[test]
    fn a_restarted_relay_refuses_hellos_from_before_its_start() {
        let window = freshness_window(Duration::from_secs(10));
        let now = 1_000_000;
        let mut restarted = ReplayCache::new(2, now);
        assert!(matches!(restarted.admit(&[1; 32], now - 1, now, window), Err(BlindStreamError::Stale)));
        restarted.admit(&[1; 32], now, now, window).unwrap();
    }

    #[test]
    fn stopping_a_relay_closes_its_listener_and_lets_open_streams_finish() {
        let echo = |mut conn: TcpStream| {
            let mut buf = [0u8; 64];
            while let Ok(n @ 1..) = conn.read(&mut buf) {
                conn.write_all(&buf[..n]).unwrap();
            }
        };
        let (mut net, mut client) = stream_to(echo, None, &BlindStreamConfig::default());
        net.ingress.stop();
        net.egress.stop();
        assert!(TcpStream::connect(net.ingress.local_addr()).is_err());
        assert_eq!(net.ingress.active_connections(), 1);
        client.send(b"still here").unwrap();
        client.finish().unwrap();
        let mut got = Vec::new();
        client.read_to_end(&mut got).unwrap();
        assert_eq!(got, b"still here");
    }
}
