// SPDX-License-Identifier: AGPL-3.0-or-later
//! `DRGBLND1`: a two-hop stateful post-quantum blind stream tunnel.
//!
//! [`crate::hornet`] carries its whole route in every cell (`3,648 B` `AHDR` + `3,692 B` `SURB`),
//! which buys relays that keep no per-flow state. A long inference session does not need that: its
//! content is already encrypted to the worker and its payment is already unlinkable, so what is
//! left to hide is who talks to which worker. Two relays that each keep one small per-connection
//! state do that at `28 B` a frame:
//!
//! ```text
//! client ──TCP──▶ ingress ──TCP──▶ egress ──TCP──▶ worker
//!   knows all      sees client IP    sees ingress     sees egress
//!                  and egress        and worker
//!                  never the worker  never the client
//! ```
//!
//! **Handshake (one message, fixed size).** The client encapsulates one hybrid
//! `ML-KEM-768 + Decaf448` key to the ingress relay and one to the egress relay. Under the ingress
//! key it seals the egress address and the egress hello; under the egress key it seals the worker
//! address. The ingress opens its layer, connects to the egress and passes the inner hello on; the
//! egress opens that and connects to the worker. Both address fields are padded to
//! [`BLIND_ADDR_FIELD_LEN`], so every hello is [`BLIND_CLIENT_HELLO_LEN`] bytes. The ingress answers
//! with a status byte and a MAC under its key, the egress with a first frame under the stream
//! keys, so the client knows both relays hold the keys it encapsulated. Client data may follow the
//! hello at once ([`BlindStreamClient::connect_with_early_data`]).
//!
//! **Freshness.** Each sealed layer carries a fresh `32 B` client nonce and the client's clock.
//! Every key of the stream is derived from the hybrid secret *and* that nonce, and each relay keeps
//! a bounded replay cache of the nonces it accepted within [`BLIND_MAX_CLOCK_SKEW`] plus its
//! handshake timeout, refusing any hello outside that window. A recorded `hello ‖ frames`
//! transcript therefore never reaches the egress relay or the worker a second time.
//!
//! **Ingress authentication.** The egress relay serves only ingress relays it pins
//! ([`BlindEgressRelay::with_ingress`]). The ingress names itself by [`blind_relay_id`], the egress
//! encapsulates a fresh hybrid challenge to that pinned key, and the ingress must answer with a MAC
//! under the decapsulated secret over the challenge and the inner hello before the egress opens
//! anything. An arbitrary TCP peer cannot use the egress as a pivot or hold its authenticated slots;
//! unauthenticated handshakes live in a separate, smaller pending budget
//! ([`BlindRelayPolicy::max_pending_handshakes`]). Next hops are refused unless listed: the
//! default policy allows none, and an open proxy needs [`BlindRelayPolicy::unsafe_open_proxy_for_testing`].
//!
//! **Data.** End-to-end frames run between client and egress, one `ChaCha20-Poly1305` key per
//! direction: `4 B` length, `8 B` sequence number and flags, ciphertext, `16 B` tag
//! ([`BLIND_FRAME_OVERHEAD`]). Every frame is padded to the stream's mandatory `pad_to`
//! ([`BLIND_DEFAULT_PAD_TO`]), so every frame of a stream has one size on every link, and the
//! `12 B` header is masked by a `ChaCha20` keystream under a header key separate from the payload
//! AEAD (nonce: the expected sequence number), so neither the cover flag, the `FIN` flag, the
//! length nor the sequence number is visible between the relays. The sequence number is checked
//! only as part of the AEAD: a dropped, repeated, reordered or altered frame is one indistinguishable
//! [`BlindStreamError::FrameAuth`] and ends the stream; a stream that ends without a `FIN` frame is
//! an error. Every `rekey_frames` frames each key is replaced by a one-way function of itself.
//! The client-ingress link wraps each complete inner frame in a second independently sequenced and
//! ratcheted AEAD frame ([`BLIND_LINK_OVERHEAD`]). The ingress authenticates and re-transforms only
//! this outer layer; it holds no end-to-end stream key. [`BlindSendHalf::send_cover`] sends frames
//! the other end drops, indistinguishable on the wire from data frames.
//!
//! **Observer model: a point-to-point tunnel, not a mix.** The outer re-encryption, the masked
//! headers and the fixed frame size prevent byte-substrate and header correlation between the
//! client-ingress and ingress-egress links. They do not hide *when* and *how many* frames move:
//! each relay forwards a frame as it arrives, so an observer who sees both sides of a relay can
//! match the streams by volume and timing unless the client paces cover frames itself. This is the
//! relay model of a MASQUE proxy pair. Use [`crate::conveyor`] whenever a network-level observer
//! of more than one link is in scope.
//!
//! **Paying the ingress.** The hello carries a `32 B` pay session id only the ingress reads. A
//! relay built with [`BlindIngressRelay::with_meter`] asks its [`BlindMeterFactory`] for a meter
//! of that session and forwards bytes only while the meter admits them; [`pay_table_meter`] meters
//! against a [`crate::relay_pay::RelayPayTable`], whose ticks arrive on the relay's own channel.

use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};
use std::fmt;
use std::future::Future;
use std::io::{self, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream, ToSocketAddrs};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use chacha20::cipher::{KeyIvInit, StreamCipher};
use chacha20::ChaCha20;
use chacha20poly1305::{AeadInPlace, ChaCha20Poly1305, KeyInit, Nonce, Tag};
use rand::RngCore;
use dregg_id::decaf448::{CompressedDecaf448, DECAF448_LEN};
use dregg_id::mlkem768;
use rand::rngs::OsRng;
use tokio::io::{AsyncRead, AsyncReadExt, AsyncWrite, AsyncWriteExt};
use tokio::net::tcp::{OwnedReadHalf, OwnedWriteHalf};
use tokio::net::{TcpListener as TokioTcpListener, TcpStream as TokioTcpStream};
use tokio::sync::{OwnedSemaphorePermit, Semaphore};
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
/// Read buffer of the egress relay's worker side.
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
    seen: HashMap<[u8; 32], u64>,
    /// Every remembered nonce keyed by its expiry, earliest first.
    expiries: BinaryHeap<Reverse<(u64, [u8; 32])>>,
    cap: usize,
}

impl ReplayCache {
    fn new(cap: usize) -> Self {
        Self { seen: HashMap::new(), expiries: BinaryHeap::new(), cap }
    }

    /// Refuse `nonce` stamped `client_unix_s` at relay time `now` as stale or replayed, without
    /// remembering it.
    fn check(&mut self, nonce: &[u8; 32], client_unix_s: u64, now: u64, window: u64) -> Result<(), BlindStreamError> {
        let skew = BLIND_MAX_CLOCK_SKEW.as_secs();
        if client_unix_s > now.saturating_add(skew) || client_unix_s.saturating_add(window) < now {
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

/// One direction's key, its position, and its ratchet. The `12 B` frame header is masked by a
/// `ChaCha20` keystream under a header key separate from the payload AEAD key; the nonce of both
/// is the sequence number the receiver expects, so a frame out of place unmasks to garbage and
/// fails the AEAD like any other alteration.
struct FrameKey {
    key: Zeroizing<[u8; 32]>,
    cipher: ChaCha20Poly1305,
    mask: Zeroizing<[u8; 32]>,
    seq: u64,
    rekey_frames: u64,
}

impl FrameKey {
    fn new(key: Zeroizing<[u8; 32]>, rekey_frames: u64) -> Self {
        let cipher = ChaCha20Poly1305::new((&*key).into());
        let mask = subkey(&key, LABEL_HEADER_MASK);
        Self { key, cipher, mask, seq: 0, rekey_frames }
    }

    fn nonce(&self) -> [u8; 12] {
        let mut n = [0u8; 12];
        n[4..].copy_from_slice(&self.seq.to_le_bytes());
        n
    }

    fn advance(&mut self) {
        self.seq += 1;
        if self.seq % self.rekey_frames == 0 {
            let next = blake3::derive_key(CTX_RATCHET, &*self.key);
            self.key = Zeroizing::new(next);
            self.cipher = ChaCha20Poly1305::new((&*self.key).into());
            self.mask = subkey(&self.key, LABEL_HEADER_MASK);
        }
    }

    fn xor_header_mask(&self, header: &mut [u8; BLIND_FRAME_HEADER_LEN]) {
        let nonce = self.nonce();
        ChaCha20::new((&*self.mask).into(), (&nonce).into()).apply_keystream(header);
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
        let header_at = out.len();
        out.extend_from_slice(&header);
        let body = out.len();
        out.extend_from_slice(payload);
        out.resize(body + pad_to - 4, 0);
        out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        let tag = self
            .cipher
            .encrypt_in_place_detached(Nonce::from_slice(&self.nonce()), &header, &mut out[body..])
            .map_err(|_| BlindStreamError::FrameAuth)?;
        out.extend_from_slice(tag.as_slice());
        self.xor_header_mask(&mut header);
        out[header_at..body].copy_from_slice(&header);
        self.advance();
        Ok(())
    }

    /// Open `body` (ciphertext and tag) behind the masked `header` in place, leaving the payload.
    /// Returns the flags. Every failure, including a frame that is not the next one, is
    /// [`BlindStreamError::FrameAuth`] and leaves the receiver where it was.
    fn open(&mut self, header: &[u8; BLIND_FRAME_HEADER_LEN], body: &mut Vec<u8>) -> Result<u8, BlindStreamError> {
        if body.len() < BLIND_TAG_LEN + 4 {
            return Err(BlindStreamError::FrameAuth);
        }
        let mut plain = *header;
        self.xor_header_mask(&mut plain);
        let ct_len = body.len() - BLIND_TAG_LEN;
        let tag = *Tag::from_slice(&body[ct_len..]);
        body.truncate(ct_len);
        self.cipher
            .decrypt_in_place_detached(Nonce::from_slice(&self.nonce()), &plain, body.as_mut_slice(), &tag)
            .map_err(|_| BlindStreamError::FrameAuth)?;
        let word = read_u64(&plain[4..]);
        let (seq, flags) = (word >> 8, word as u8);
        let len = read_u32(&plain) as usize;
        if seq != self.seq || flags & !FLAGS_KNOWN != 0 || len != body.len() {
            return Err(BlindStreamError::FrameAuth);
        }
        let at = body.len() - 4;
        let real = read_u32(&body[at..]) as usize;
        if real > at {
            return Err(BlindStreamError::FrameAuth);
        }
        body.truncate(real);
        self.advance();
        Ok(flags)
    }
}

/// One client-ingress direction's outer AEAD key, strict sequence, and independent ratchet. Its
/// header stays in the clear: the length is the stream's one frame size and the sequence number a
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

    fn nonce(&self) -> [u8; 12] {
        let mut nonce = [0u8; 12];
        nonce[4..].copy_from_slice(&self.seq.to_le_bytes());
        nonce
    }

    fn advance(&mut self) {
        self.seq += 1;
        if self.seq % self.rekey_frames == 0 {
            self.key = Zeroizing::new(blake3::derive_key(CTX_LINK_RATCHET, &self.key[..]));
            self.cipher = ChaCha20Poly1305::new((&*self.key).into());
        }
    }

    fn seal(&mut self, inner: &[u8], out: &mut Vec<u8>) -> Result<(), BlindStreamError> {
        if self.seq >= MAX_SEQ {
            return Err(BlindStreamError::SequenceExhausted);
        }
        if !(BLIND_FRAME_OVERHEAD..=BLIND_MAX_FRAME_PLAINTEXT + BLIND_FRAME_OVERHEAD).contains(&inner.len()) {
            return Err(BlindStreamError::FrameTooLarge(inner.len()));
        }
        let mut header = [0u8; BLIND_LINK_HEADER_LEN];
        header[..4].copy_from_slice(&(inner.len() as u32).to_le_bytes());
        header[4..].copy_from_slice(&self.seq.to_le_bytes());
        out.extend_from_slice(&header);
        let body = out.len();
        out.extend_from_slice(inner);
        let tag = self
            .cipher
            .encrypt_in_place_detached(Nonce::from_slice(&self.nonce()), &header, &mut out[body..])
            .map_err(|_| BlindStreamError::FrameAuth)?;
        out.extend_from_slice(tag.as_slice());
        self.advance();
        Ok(())
    }

    /// The sequence number is checked after the tag, under the expected nonce: an out-of-place
    /// frame is the same [`BlindStreamError::FrameAuth`] as an altered one.
    fn open(&mut self, header: &[u8; BLIND_LINK_HEADER_LEN], body: &mut Vec<u8>) -> Result<(), BlindStreamError> {
        if body.len() < BLIND_TAG_LEN {
            return Err(BlindStreamError::FrameAuth);
        }
        let ct_len = body.len() - BLIND_TAG_LEN;
        let tag = *Tag::from_slice(&body[ct_len..]);
        body.truncate(ct_len);
        self.cipher
            .decrypt_in_place_detached(Nonce::from_slice(&self.nonce()), header, body.as_mut_slice(), &tag)
            .map_err(|_| BlindStreamError::FrameAuth)?;
        if read_u64(&header[4..]) != self.seq {
            return Err(BlindStreamError::FrameAuth);
        }
        self.advance();
        Ok(())
    }
}

/// Read one inner frame of `frame_len` bytes, removing the outer link AEAD first when `link` is
/// present. `None` is a clean EOF exactly at a frame boundary; a truncated frame is an error.
fn read_frame_bytes(
    stream: &mut TcpStream,
    link: Option<&mut LinkKey>,
    frame_len: usize,
) -> Result<Option<Vec<u8>>, BlindStreamError> {
    let mut first = [0u8; 1];
    match stream.read(&mut first) {
        Ok(0) => return Ok(None),
        Ok(_) => {}
        Err(e) => return Err(e.into()),
    }
    if let Some(link) = link {
        let mut header = [0u8; BLIND_LINK_HEADER_LEN];
        header[0] = first[0];
        stream.read_exact(&mut header[1..])?;
        if read_u32(&header) as usize != frame_len {
            return Err(BlindStreamError::FrameAuth);
        }
        let mut inner = vec![0u8; frame_len + BLIND_TAG_LEN];
        stream.read_exact(&mut inner)?;
        link.open(&header, &mut inner)?;
        Ok(Some(inner))
    } else {
        let mut inner = vec![0u8; frame_len];
        inner[0] = first[0];
        stream.read_exact(&mut inner[1..])?;
        Ok(Some(inner))
    }
}

/// The sending direction of a stream.
pub struct BlindSendHalf {
    stream: TcpStream,
    key: FrameKey,
    link: Option<LinkKey>,
    pad_to: usize,
    buf: Vec<u8>,
    link_buf: Vec<u8>,
    finished: bool,
}

impl BlindSendHalf {
    fn new(
        stream: TcpStream,
        key: Zeroizing<[u8; 32]>,
        rekey_frames: u64,
        pad_to: u32,
        link_key: Option<Zeroizing<[u8; 32]>>,
    ) -> Self {
        Self {
            stream,
            key: FrameKey::new(key, rekey_frames),
            link: link_key.map(|key| LinkKey::new(key, rekey_frames)),
            pad_to: pad_to as usize,
            buf: Vec::new(),
            link_buf: Vec::new(),
            finished: false,
        }
    }

    fn send_frame(&mut self, flags: u8, payload: &[u8]) -> Result<(), BlindStreamError> {
        if self.finished {
            return Err(BlindStreamError::UnexpectedFrame(flags));
        }
        self.buf.clear();
        self.key.seal(flags, payload, self.pad_to, &mut self.buf)?;
        if let Some(link) = &mut self.link {
            self.link_buf.clear();
            link.seal(&self.buf, &mut self.link_buf)?;
            self.stream.write_all(&self.link_buf)?;
        } else {
            self.stream.write_all(&self.buf)?;
        }
        Ok(())
    }

    fn chunk_len(&self) -> usize {
        self.pad_to - 4
    }

    /// Send `data`, in as many frames as it takes.
    pub fn send(&mut self, data: &[u8]) -> Result<(), BlindStreamError> {
        for chunk in data.chunks(self.chunk_len()) {
            self.send_frame(0, chunk)?;
        }
        Ok(())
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
        let n = data.len().min(self.chunk_len());
        if n > 0 {
            self.send_frame(0, &data[..n])?;
        }
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.stream.flush()
    }
}

/// The receiving direction of a stream.
pub struct BlindRecvHalf {
    stream: TcpStream,
    key: FrameKey,
    link: Option<LinkKey>,
    frame_len: usize,
    pending: Vec<u8>,
    pending_at: usize,
    finished: bool,
}

impl BlindRecvHalf {
    fn new(
        stream: TcpStream,
        key: Zeroizing<[u8; 32]>,
        rekey_frames: u64,
        pad_to: u32,
        link_key: Option<Zeroizing<[u8; 32]>>,
    ) -> Self {
        Self {
            stream,
            key: FrameKey::new(key, rekey_frames),
            link: link_key.map(|key| LinkKey::new(key, rekey_frames)),
            frame_len: frame_wire_len(pad_to),
            pending: Vec::new(),
            pending_at: 0,
            finished: false,
        }
    }

    fn recv_frame(&mut self) -> Result<(u8, Vec<u8>), BlindStreamError> {
        let mut frame = read_frame_bytes(&mut self.stream, self.link.as_mut(), self.frame_len)?.ok_or_else(|| {
            BlindStreamError::Io(io::Error::new(io::ErrorKind::UnexpectedEof, "stream ended between frames"))
        })?;
        let mut header = [0u8; BLIND_FRAME_HEADER_LEN];
        header.copy_from_slice(&frame[..BLIND_FRAME_HEADER_LEN]);
        let mut body = frame.split_off(BLIND_FRAME_HEADER_LEN);
        let flags = self.key.open(&header, &mut body)?;
        Ok((flags, body))
    }

    /// The data of the next frame, or `None` once the sender finished. Cover frames are skipped.
    pub fn recv(&mut self) -> Result<Option<Vec<u8>>, BlindStreamError> {
        loop {
            if self.finished {
                return Ok(None);
            }
            let (flags, data) = self.recv_frame()?;
            if flags & FLAG_OPEN != 0 {
                return Err(BlindStreamError::UnexpectedFrame(flags));
            }
            if flags & FLAG_FIN != 0 {
                self.finished = true;
                return Ok(None);
            }
            if flags & FLAG_COVER == 0 {
                return Ok(Some(data));
            }
        }
    }

    /// Frames received so far, cover frames included.
    pub fn frames_received(&self) -> u64 {
        self.key.seq
    }
}

impl Read for BlindRecvHalf {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        while self.pending_at == self.pending.len() {
            match self.recv()? {
                Some(data) => {
                    self.pending = data;
                    self.pending_at = 0;
                }
                None => return Ok(0),
            }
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

    /// The earlier of this deadline and `limit` from now.
    fn within(self, limit: Duration) -> Self {
        Self(self.0.min(Instant::now() + limit))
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

    fn read_exact(self, stream: &mut TcpStream, buf: &mut [u8]) -> io::Result<()> {
        let mut filled = 0;
        while filled < buf.len() {
            self.arm(stream)?;
            match stream.read(&mut buf[filled..]) {
                Ok(0) => return Err(io::ErrorKind::UnexpectedEof.into()),
                Ok(n) => filled += n,
                Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
                Err(e) if matches!(e.kind(), io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut) => {
                    return Err(blind_timeout())
                }
                Err(e) => return Err(e),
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

/// Leave handshake timeouts behind: reads wait at most `idle`, writes block.
fn set_stream_timeouts(stream: &TcpStream, idle: Option<Duration>) -> io::Result<()> {
    stream.set_read_timeout(idle)?;
    stream.set_write_timeout(None)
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
        let mut stream = connect_timeout(route.ingress_addr, cfg.handshake_timeout)?;
        stream.set_read_timeout(Some(cfg.handshake_timeout))?;
        stream.write_all(&hello.wire)?;

        let mut send = BlindSendHalf::new(
            stream.try_clone()?,
            subkey(&hello.egress_secret, LABEL_TO_WORKER),
            cfg.rekey_frames,
            cfg.pad_to,
            Some(subkey(&hello.ingress_secret, LABEL_LINK_TO_INGRESS)),
        );
        send.send(early_data)?;

        let mut reply = [0u8; BLIND_INGRESS_REPLY_LEN];
        stream.read_exact(&mut reply)?;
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

        let mut recv = BlindRecvHalf::new(
            stream,
            subkey(&hello.egress_secret, LABEL_TO_CLIENT),
            cfg.rekey_frames,
            cfg.pad_to,
            Some(subkey(&hello.ingress_secret, LABEL_LINK_TO_CLIENT)),
        );
        let (flags, status) = recv.recv_frame()?;
        if flags & FLAG_OPEN == 0 || status.len() != 1 {
            return Err(BlindStreamError::UnexpectedFrame(flags));
        }
        if status[0] != BLIND_STATUS_OK {
            return Err(BlindStreamError::EgressRefused(status[0]));
        }
        recv.stream.set_read_timeout(None)?;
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
    /// Close a stream on which nothing arrived for this long (`None`: never).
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
        let mut table = self.table.lock().unwrap_or_else(|e| e.into_inner());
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
        let known = table.lock().unwrap_or_else(|e| e.into_inner()).gate(session).is_some();
        known.then(|| {
            Box::new(PayTableMeter { table: Arc::clone(&table), session: *session, carried: 0 })
                as Box<dyn BlindByteMeter>
        })
    })
}

type SharedMeter = Option<Arc<Mutex<Box<dyn BlindByteMeter>>>>;

fn meter_admits(meter: &SharedMeter, wire_bytes: usize) -> bool {
    meter
        .as_ref()
        .is_none_or(|m| wire_bytes == 0 || m.lock().unwrap_or_else(|e| e.into_inner()).admit(wire_bytes))
}


// ============================================================================
// Evented tokio relay engine
// ============================================================================

fn blind_timeout() -> io::Error {
    io::Error::new(io::ErrorKind::TimedOut, "blind stream deadline elapsed")
}

async fn read_deadline<R: AsyncRead + Unpin>(
    stream: &mut R,
    buf: &mut [u8],
    deadline: Option<Duration>,
) -> io::Result<usize> {
    match deadline {
        Some(limit) => match timeout(limit, stream.read(buf)).await {
            Ok(result) => result,
            Err(_) => Err(blind_timeout()),
        },
        None => stream.read(buf).await,
    }
}

async fn read_exact_deadline<R: AsyncRead + Unpin>(
    stream: &mut R,
    buf: &mut [u8],
    deadline: Option<Duration>,
) -> io::Result<()> {
    match deadline {
        Some(limit) => match timeout(limit, stream.read_exact(buf)).await {
            Ok(Ok(_)) => Ok(()),
            Ok(Err(e)) => Err(e),
            Err(_) => Err(blind_timeout()),
        },
        None => stream.read_exact(buf).await.map(|_| ()),
    }
}

async fn write_all_deadline<W: AsyncWrite + Unpin>(
    stream: &mut W,
    buf: &[u8],
    deadline: Option<Duration>,
) -> io::Result<()> {
    match deadline {
        Some(limit) => match timeout(limit, stream.write_all(buf)).await {
            Ok(result) => result,
            Err(_) => Err(blind_timeout()),
        },
        None => stream.write_all(buf).await,
    }
}

async fn shutdown_write_deadline<W: AsyncWrite + Unpin>(stream: &mut W, deadline: Option<Duration>) -> io::Result<()> {
    match deadline {
        Some(limit) => match timeout(limit, stream.shutdown()).await {
            Ok(result) => result,
            Err(_) => Err(blind_timeout()),
        },
        None => stream.shutdown().await,
    }
}

/// Async equivalent of [`read_frame_bytes`]: one exact fixed-size inner frame, with the outer
/// client-link AEAD removed first when `link` is present. `None` is a clean EOF exactly at a frame
/// boundary; a truncated frame or a bad outer tag is an error and ends the stream.
async fn read_frame_bytes_async<R: AsyncRead + Unpin>(
    stream: &mut R,
    link: Option<&mut LinkKey>,
    frame_len: usize,
    deadline: Option<Duration>,
) -> Result<Option<Vec<u8>>, BlindStreamError> {
    let mut first = [0u8; 1];
    if read_deadline(stream, &mut first, deadline).await? == 0 {
        return Ok(None);
    }
    if let Some(link) = link {
        let mut header = [0u8; BLIND_LINK_HEADER_LEN];
        header[0] = first[0];
        read_exact_deadline(stream, &mut header[1..], deadline).await?;
        if read_u32(&header) as usize != frame_len {
            return Err(BlindStreamError::FrameAuth);
        }
        let mut inner = vec![0u8; frame_len + BLIND_TAG_LEN];
        read_exact_deadline(stream, &mut inner, deadline).await?;
        link.open(&header, &mut inner)?;
        Ok(Some(inner))
    } else {
        let mut inner = vec![0u8; frame_len];
        inner[0] = first[0];
        read_exact_deadline(stream, &mut inner[1..], deadline).await?;
        Ok(Some(inner))
    }
}

/// Drive two independent directions of one stream on the same task. A clean end in one direction
/// half-closes only that direction; the first error drops the other future and with it both socket
/// halves it owns, so tampering or an exhausted meter cuts the whole stream without spawning a
/// thread or a task per direction.
async fn drive_bidirectional<U, D>(up: U, down: D) -> Result<(), BlindStreamError>
where
    U: Future<Output = Result<(), BlindStreamError>>,
    D: Future<Output = Result<(), BlindStreamError>>,
{
    tokio::pin!(up);
    tokio::pin!(down);
    let (mut up_done, mut down_done) = (false, false);
    loop {
        if up_done && down_done {
            return Ok(());
        }
        let result = tokio::select! {
            r = up.as_mut(), if !up_done => {
                up_done = true;
                r
            }
            r = down.as_mut(), if !down_done => {
                down_done = true;
                r
            }
        };
        result?;
    }
}

async fn connect_timeout_async(addr: &str, handshake_timeout: Duration) -> io::Result<TokioTcpStream> {
    let stream = match timeout(handshake_timeout, TokioTcpStream::connect(addr)).await {
        Ok(Ok(stream)) => stream,
        Ok(Err(e)) => return Err(e),
        Err(_) => return Err(blind_timeout()),
    };
    stream.set_nodelay(true)?;
    Ok(stream)
}

async fn write_stream_frame_async<W: AsyncWrite + Unpin>(
    stream: &mut W,
    key: &mut FrameKey,
    flags: u8,
    payload: &[u8],
    pad_to: usize,
    deadline: Option<Duration>,
) -> Result<(), BlindStreamError> {
    let mut frame = Vec::new();
    key.seal(flags, payload, pad_to, &mut frame)?;
    write_all_deadline(stream, &frame, deadline).await?;
    Ok(())
}

/// Client-to-egress direction of an async ingress relay: unlink the outer client-link AEAD, meter
/// the fixed-size inner frame, and forward it byte-for-byte without ever holding a stream key.
async fn ingress_client_to_egress_async(
    mut client_rd: OwnedReadHalf,
    mut egress_wr: OwnedWriteHalf,
    meter: SharedMeter,
    frame_len: usize,
    mut read_link: LinkKey,
    idle_timeout: Option<Duration>,
) -> Result<(), BlindStreamError> {
    loop {
        let Some(frame) =
            read_frame_bytes_async(&mut client_rd, Some(&mut read_link), frame_len, idle_timeout).await?
        else {
            shutdown_write_deadline(&mut egress_wr, idle_timeout).await?;
            return Ok(());
        };
        if !meter_admits(&meter, frame.len()) {
            return Err(BlindStreamError::IngressRefused(BLIND_STATUS_UNPAID));
        }
        write_all_deadline(&mut egress_wr, &frame, idle_timeout).await?;
    }
}

/// Egress-to-client direction of an async ingress relay: every authenticated fixed-size inner frame
/// is wrapped in a fresh outer link AEAD frame before it can appear on the client link.
async fn ingress_egress_to_client_async(
    mut egress_rd: OwnedReadHalf,
    mut client_wr: OwnedWriteHalf,
    meter: SharedMeter,
    frame_len: usize,
    mut write_link: LinkKey,
    idle_timeout: Option<Duration>,
) -> Result<(), BlindStreamError> {
    let mut outer = Vec::new();
    loop {
        let Some(frame) = read_frame_bytes_async(&mut egress_rd, None, frame_len, idle_timeout).await? else {
            shutdown_write_deadline(&mut client_wr, idle_timeout).await?;
            return Ok(());
        };
        if !meter_admits(&meter, frame.len()) {
            return Err(BlindStreamError::IngressRefused(BLIND_STATUS_UNPAID));
        }
        outer.clear();
        write_link.seal(&frame, &mut outer)?;
        write_all_deadline(&mut client_wr, &outer, idle_timeout).await?;
    }
}

/// Client-to-worker direction of an async egress relay. The post-MAC sequence check is exactly the
/// synchronous `FrameKey::open`: drops, replays, reordering and bit flips are one indistinguishable
/// `FrameAuth` failure. EOF without an authenticated `FIN` is a cut stream, never a clean end.
async fn egress_client_to_worker_async(
    mut ingress_rd: OwnedReadHalf,
    mut worker_wr: OwnedWriteHalf,
    mut key: FrameKey,
    meter: SharedMeter,
    frame_len: usize,
    idle_timeout: Option<Duration>,
) -> Result<(), BlindStreamError> {
    loop {
        let Some(mut frame) = read_frame_bytes_async(&mut ingress_rd, None, frame_len, idle_timeout).await? else {
            return Err(BlindStreamError::Io(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "stream ended between frames",
            )));
        };
        let mut header = [0u8; BLIND_FRAME_HEADER_LEN];
        header.copy_from_slice(&frame[..BLIND_FRAME_HEADER_LEN]);
        let mut body = frame.split_off(BLIND_FRAME_HEADER_LEN);
        let flags = key.open(&header, &mut body)?;
        if !meter_admits(&meter, frame_len) {
            return Err(BlindStreamError::EgressRefused(BLIND_STATUS_UNPAID));
        }
        if flags & FLAG_OPEN != 0 {
            return Err(BlindStreamError::UnexpectedFrame(flags));
        }
        if flags & FLAG_FIN != 0 {
            shutdown_write_deadline(&mut worker_wr, idle_timeout).await?;
            return Ok(());
        }
        if flags & FLAG_COVER == 0 {
            write_all_deadline(&mut worker_wr, &body, idle_timeout).await?;
        }
    }
}

/// Worker-to-client direction of an async egress relay. Cover-free worker bytes are chopped into
/// the stream's mandatory fixed-size padded frames; the final authenticated `FIN` is generated by
/// the egress when the worker half-closes.
async fn egress_worker_to_client_async(
    mut worker_rd: OwnedReadHalf,
    mut ingress_wr: OwnedWriteHalf,
    mut key: FrameKey,
    meter: SharedMeter,
    frame_len: usize,
    pad_to: usize,
    idle_timeout: Option<Duration>,
) -> Result<(), BlindStreamError> {
    let mut buf = vec![0u8; BLIND_DATA_CHUNK];
    loop {
        let n = read_deadline(&mut worker_rd, &mut buf, idle_timeout).await?;
        if n == 0 {
            write_stream_frame_async(&mut ingress_wr, &mut key, FLAG_FIN, &[], pad_to, idle_timeout).await?;
            shutdown_write_deadline(&mut ingress_wr, idle_timeout).await?;
            return Ok(());
        }
        let chunk_len = pad_to - 4;
        let frames = n.div_ceil(chunk_len);
        if !meter_admits(&meter, frames * frame_len) {
            return Err(BlindStreamError::EgressRefused(BLIND_STATUS_UNPAID));
        }
        for chunk in buf[..n].chunks(chunk_len) {
            write_stream_frame_async(&mut ingress_wr, &mut key, 0, chunk, pad_to, idle_timeout).await?;
        }
    }
}

/// Forward whole fixed-size inner frames, removing and/or adding the outer client-link AEAD. No
/// byte from an authenticated inner frame is exposed on the client link without an outer
/// re-encryption.
fn splice_frames(
    mut from: TcpStream,
    mut to: TcpStream,
    meter: SharedMeter,
    frame_len: usize,
    mut read_link: Option<LinkKey>,
    mut write_link: Option<LinkKey>,
) {
    let mut outer = Vec::new();
    loop {
        let frame = match read_frame_bytes(&mut from, read_link.as_mut(), frame_len) {
            Ok(Some(frame)) => frame,
            Ok(None) => break,
            Err(_) => {
                let _ = from.shutdown(Shutdown::Both);
                let _ = to.shutdown(Shutdown::Both);
                return;
            }
        };
        if !meter_admits(&meter, frame.len()) {
            let _ = from.shutdown(Shutdown::Both);
            let _ = to.shutdown(Shutdown::Both);
            return;
        }
        let written = if let Some(link) = &mut write_link {
            outer.clear();
            link.seal(&frame, &mut outer)
                .and_then(|()| to.write_all(&outer).map_err(Into::into))
        } else {
            to.write_all(&frame).map_err(Into::into)
        };
        if written.is_err() {
            let _ = from.shutdown(Shutdown::Both);
            let _ = to.shutdown(Shutdown::Both);
            return;
        }
    }
    let _ = to.shutdown(Shutdown::Write);
}

/// A relay's two connection budgets: handshakes in flight, and authenticated streams.
struct Slots {
    pending: AtomicUsize,
    active: AtomicUsize,
    max_pending: usize,
    max_active: usize,
}

/// One connection's hold on [`Slots`]: pending until [`Self::promote`] moves it to active.
struct SlotGuard {
    slots: Arc<Slots>,
    active: bool,
}

impl SlotGuard {
    fn try_pending(slots: &Arc<Slots>) -> Option<Self> {
        if slots.pending.fetch_add(1, Ordering::AcqRel) >= slots.max_pending {
            slots.pending.fetch_sub(1, Ordering::AcqRel);
            return None;
        }
        Some(Self { slots: Arc::clone(slots), active: false })
    }

    /// Trade the pending slot for an active one; `false` when every active slot is taken.
    fn promote(&mut self) -> bool {
        if self.active {
            return true;
        }
        if self.slots.active.fetch_add(1, Ordering::AcqRel) >= self.slots.max_active {
            self.slots.active.fetch_sub(1, Ordering::AcqRel);
            return false;
        }
        self.slots.pending.fetch_sub(1, Ordering::AcqRel);
        self.active = true;
        true
    }
}

impl Drop for SlotGuard {
    fn drop(&mut self) {
        let counter = if self.active { &self.slots.active } else { &self.slots.pending };
        counter.fetch_sub(1, Ordering::AcqRel);
    }
}

/// A relay accepting on its own thread. Dropping the handle stops accepting; streams already
/// open run on until they end.
pub struct BlindRelayHandle {
    addr: SocketAddr,
    stop: Arc<AtomicBool>,
    slots: Arc<Slots>,
    accept: Option<thread::JoinHandle<()>>,
}

impl BlindRelayHandle {
    pub fn local_addr(&self) -> SocketAddr {
        self.addr
    }

    /// Authenticated streams being served now.
    pub fn active_connections(&self) -> usize {
        self.slots.active.load(Ordering::Acquire)
    }

    /// Connections still in their handshake.
    pub fn pending_handshakes(&self) -> usize {
        self.slots.pending.load(Ordering::Acquire)
    }

    /// Stop accepting and wait for the accept thread.
    pub fn stop(&mut self) {
        self.stop.store(true, Ordering::Release);
        // The accept thread is blocked in `accept`: a connection wakes it.
        let _ = TcpStream::connect_timeout(&self.addr, Duration::from_secs(1));
        if let Some(accept) = self.accept.take() {
            let _ = accept.join();
        }
    }
}

impl Drop for BlindRelayHandle {
    fn drop(&mut self) {
        self.stop();
    }
}

type ServeFn = Arc<dyn Fn(TcpStream, &mut SlotGuard) + Send + Sync>;

fn spawn_relay(listener: TcpListener, policy: &BlindRelayPolicy, serve: ServeFn) -> io::Result<BlindRelayHandle> {
    let addr = listener.local_addr()?;
    let stop = Arc::new(AtomicBool::new(false));
    let slots = Arc::new(Slots {
        pending: AtomicUsize::new(0),
        active: AtomicUsize::new(0),
        max_pending: policy.max_pending_handshakes,
        max_active: policy.max_connections,
    });
    let (stop_flag, accept_slots) = (Arc::clone(&stop), Arc::clone(&slots));
    let accept = thread::spawn(move || {
        for conn in listener.incoming() {
            if stop_flag.load(Ordering::Acquire) {
                break;
            }
            let Ok(stream) = conn else {
                thread::sleep(Duration::from_millis(20));
                continue;
            };
            let Some(mut slot) = SlotGuard::try_pending(&accept_slots) else {
                continue;
            };
            let serve = Arc::clone(&serve);
            thread::spawn(move || serve(stream, &mut slot));
        }
    });
    Ok(BlindRelayHandle { addr, stop, slots, accept: Some(accept) })
}

/// A slot budget for a connection served outside [`spawn_relay`].
fn unbounded_slot() -> SlotGuard {
    let slots = Arc::new(Slots {
        pending: AtomicUsize::new(1),
        active: AtomicUsize::new(0),
        max_pending: usize::MAX,
        max_active: usize::MAX,
    });
    SlotGuard { slots, active: false }
}

/// The first hop: sees the client's address and the egress relay, and re-encrypts outer link frames
/// without learning the end-to-end client-egress stream keys.
pub struct BlindIngressRelay {
    keypair: Arc<WorkerKeypair>,
    id: [u8; 32],
    policy: BlindRelayPolicy,
    meter: Option<BlindMeterFactory>,
    replay: Mutex<ReplayCache>,
}

/// The relay is full: every authenticated slot is taken.
pub const BLIND_STATUS_BUSY: u8 = 4;

impl BlindIngressRelay {
    pub fn new(keypair: WorkerKeypair, policy: BlindRelayPolicy) -> Self {
        let id = blind_relay_id(&keypair.public);
        Self {
            keypair: Arc::new(keypair),
            id,
            policy,
            meter: None,
            replay: Mutex::new(ReplayCache::new(BLIND_REPLAY_CACHE_CAP)),
        }
    }

    /// Serve only clients whose hello names a pay session `meter` knows, while it admits them.
    pub fn with_meter(mut self, meter: BlindMeterFactory) -> Self {
        self.meter = Some(meter);
        self
    }

    pub fn public_key(&self) -> &WorkerPublicKey {
        &self.keypair.public
    }

    /// Accept clients on `listener` until the handle is stopped or dropped.
    pub fn spawn(self, listener: TcpListener) -> io::Result<BlindRelayHandle> {
        let policy = self.policy.clone();
        let relay = Arc::new(self);
        spawn_relay(
            listener,
            &policy,
            Arc::new(move |client: TcpStream, slot: &mut SlotGuard| {
                let _ = relay.serve_in(client, slot);
            }),
        )
    }

    /// Serve one accepted client to the end of its stream.
    pub fn serve(&self, client: TcpStream) -> Result<(), BlindStreamError> {
        self.serve_in(client, &mut unbounded_slot())
    }


    /// Serve one already accepted tokio client connection. This direct form mirrors [`Self::serve`]
    /// and is unbounded; use [`Self::serve_async`] for the semaphore-bounded accept loop.
    pub async fn serve_connection_async(&self, client: TokioTcpStream) -> Result<(), BlindStreamError> {
        let pending = Arc::new(Semaphore::new(1));
        let active = Arc::new(Semaphore::new(1));
        let permit = pending.try_acquire_owned().expect("a single pending permit");
        self.serve_conn_async(client, permit, active).await
    }

    /// Accept clients on `listener` as tokio tasks until the listener errors or this future is
    /// cancelled. Pending handshakes and authenticated streams have separate [`tokio::Semaphore`]
    /// budgets, exactly like the threaded relay: unauthenticated peers cannot occupy paid stream
    /// slots. Every connection and both of its directions are evented futures; this spawns no OS
    /// thread per accepted connection or per stream direction.
    pub async fn serve_async(self, listener: TokioTcpListener) -> io::Result<()> {
        let pending = Arc::new(Semaphore::new(self.policy.max_pending_handshakes));
        let active = Arc::new(Semaphore::new(self.policy.max_connections));
        let relay = Arc::new(self);
        loop {
            let (stream, _) = listener.accept().await?;
            let Ok(permit) = Arc::clone(&pending).try_acquire_owned() else {
                continue;
            };
            let relay = Arc::clone(&relay);
            let active = Arc::clone(&active);
            tokio::spawn(async move {
                let _ = relay.serve_conn_async(stream, permit, active).await;
            });
        }
    }

    /// Dial the egress relay asynchronously, answer its pinned-ingress hybrid challenge, and pass
    /// the opaque inner hello on. The caller wraps the whole handshake in `handshake_timeout`.
    async fn open_egress_async(&self, view: &IngressView) -> Result<TokioTcpStream, u8> {
        let deadline = Some(self.policy.handshake_timeout);
        let mut egress = connect_timeout_async(&view.egress_addr, self.policy.handshake_timeout)
            .await
            .map_err(|_| BLIND_STATUS_UNREACHABLE)?;
        let mut request = [0u8; BLIND_EGRESS_AUTH_REQUEST_LEN];
        request[..8].copy_from_slice(&BLIND_EGRESS_MAGIC);
        request[8..].copy_from_slice(&self.id);
        write_all_deadline(&mut egress, &request, deadline).await.map_err(|_| BLIND_STATUS_UNREACHABLE)?;
        let mut challenge = [0u8; BLIND_EGRESS_CHALLENGE_LEN];
        read_exact_deadline(&mut egress, &mut challenge, deadline)
            .await
            .map_err(|_| BLIND_STATUS_UNREACHABLE)?;
        let secret =
            decapsulate(&self.keypair, &challenge, ROLE_INGRESS_AUTH).map_err(|_| BLIND_STATUS_UNREACHABLE)?;
        let mac = ingress_auth_mac(&secret, &self.id, &challenge, &view.inner_hello);
        let mut answer = Vec::with_capacity(BLIND_EGRESS_AUTH_MAC_LEN + BLIND_INNER_HELLO_LEN);
        answer.extend_from_slice(&mac);
        answer.extend_from_slice(&view.inner_hello);
        write_all_deadline(&mut egress, &answer, deadline).await.map_err(|_| BLIND_STATUS_UNREACHABLE)?;
        Ok(egress)
    }

    async fn serve_conn_async(
        &self,
        mut client: TokioTcpStream,
        pending: OwnedSemaphorePermit,
        active: Arc<Semaphore>,
    ) -> Result<(), BlindStreamError> {
        let handshake = timeout(self.policy.handshake_timeout, async {
            let mut hello = vec![0u8; BLIND_CLIENT_HELLO_LEN];
            read_exact_deadline(&mut client, &mut hello, Some(self.policy.preauth_timeout)).await?;
            let view = open_client_hello(&self.keypair, &hello)?;
            let window = freshness_window(self.policy.handshake_timeout);
            // A replayed or stale hello is dropped without an answer, before anything behind it moves.
            // Anyone holding this relay's public key can mint fresh hellos, so nothing is remembered
            // until the stream has an active permit, a known pay session and an allowed egress.
            self.replay.lock().unwrap_or_else(|e| e.into_inner()).check(
                &view.nonce,
                view.client_unix_s,
                now_unix_s(),
                window,
            )?;

            let admitted = (|| {
                let active_permit = active.try_acquire_owned().map_err(|_| BLIND_STATUS_BUSY)?;
                // The active permit is held before the pending permit is released, mirroring
                // `SlotGuard::promote`: a full active budget never becomes a pending-slot leak.
                drop(pending);
                let meter: SharedMeter = match &self.meter {
                    None => None,
                    Some(factory) => {
                        Some(Arc::new(Mutex::new(factory(&view.pay_session).ok_or(BLIND_STATUS_UNPAID)?)))
                    }
                };
                if !self.policy.allows(&view.egress_addr) {
                    return Err(BLIND_STATUS_REFUSED);
                }
                Ok((meter, active_permit))
            })();
            let next = match admitted {
                Ok((meter, active_permit)) => {
                    // The nonce is taken only now, just before the inner hello moves on. A racing
                    // copy that took it first makes this one a replay, dropped unanswered.
                    self.replay.lock().unwrap_or_else(|e| e.into_inner()).admit(
                        &view.nonce,
                        view.client_unix_s,
                        now_unix_s(),
                        window,
                    )?;
                    self.open_egress_async(&view).await.map(|egress| (egress, meter, active_permit))
                }
                Err(status) => Err(status),
            };
            let status = match &next {
                Ok(_) => BLIND_STATUS_OK,
                Err(status) => *status,
            };
            let mut reply = [0u8; BLIND_INGRESS_REPLY_LEN];
            reply[0] = status;
            reply[1..].copy_from_slice(&ingress_confirm(&view.secret, status, &hello));
            write_all_deadline(&mut client, &reply, None).await?;
            match next {
                Ok((egress, meter, active_permit)) => Ok::<
                    (IngressView, TokioTcpStream, SharedMeter, OwnedSemaphorePermit),
                    BlindStreamError,
                >((view, egress, meter, active_permit)),
                Err(status) => Err(BlindStreamError::IngressRefused(status)),
            }
        })
        .await;
        let (view, egress, meter, _active_permit) = match handshake {
            Ok(Ok(parts)) => parts,
            Ok(Err(e)) => return Err(e),
            Err(_) => return Err(blind_timeout().into()),
        };

        let frame_len = frame_wire_len(view.pad_to);
        let (client_rd, client_wr) = client.into_split();
        let (egress_rd, egress_wr) = egress.into_split();
        let up_link = LinkKey::new(subkey(&view.secret, LABEL_LINK_TO_INGRESS), view.rekey_frames);
        let down_link = LinkKey::new(subkey(&view.secret, LABEL_LINK_TO_CLIENT), view.rekey_frames);
        let up = ingress_client_to_egress_async(
            client_rd,
            egress_wr,
            meter.clone(),
            frame_len,
            up_link,
            self.policy.idle_timeout,
        );
        let down = ingress_egress_to_client_async(
            egress_rd,
            client_wr,
            meter,
            frame_len,
            down_link,
            self.policy.idle_timeout,
        );
        drive_bidirectional(up, down).await
    }

    /// Dial the egress relay, answer its challenge for this relay's pinned key, and pass the
    /// inner hello on, all before `deadline`.
    fn open_egress(&self, view: &IngressView, deadline: HandshakeDeadline) -> Result<TcpStream, u8> {
        let mut egress = deadline.connect(&view.egress_addr).map_err(|_| BLIND_STATUS_UNREACHABLE)?;
        let mut request = [0u8; BLIND_EGRESS_AUTH_REQUEST_LEN];
        request[..8].copy_from_slice(&BLIND_EGRESS_MAGIC);
        request[8..].copy_from_slice(&self.id);
        deadline.write_all(&mut egress, &request).map_err(|_| BLIND_STATUS_UNREACHABLE)?;
        let mut challenge = [0u8; BLIND_EGRESS_CHALLENGE_LEN];
        deadline.read_exact(&mut egress, &mut challenge).map_err(|_| BLIND_STATUS_UNREACHABLE)?;
        let secret =
            decapsulate(&self.keypair, &challenge, ROLE_INGRESS_AUTH).map_err(|_| BLIND_STATUS_UNREACHABLE)?;
        let mac = ingress_auth_mac(&secret, &self.id, &challenge, &view.inner_hello);
        let mut answer = Vec::with_capacity(BLIND_EGRESS_AUTH_MAC_LEN + BLIND_INNER_HELLO_LEN);
        answer.extend_from_slice(&mac);
        answer.extend_from_slice(&view.inner_hello);
        deadline.write_all(&mut egress, &answer).map_err(|_| BLIND_STATUS_UNREACHABLE)?;
        Ok(egress)
    }

    fn serve_in(&self, mut client: TcpStream, slot: &mut SlotGuard) -> Result<(), BlindStreamError> {
        let _ = client.set_nodelay(true);
        let deadline = HandshakeDeadline::after(self.policy.handshake_timeout);
        let mut hello = vec![0u8; BLIND_CLIENT_HELLO_LEN];
        deadline.within(self.policy.preauth_timeout).read_exact(&mut client, &mut hello)?;
        let view = open_client_hello(&self.keypair, &hello)?;
        let window = freshness_window(self.policy.handshake_timeout);
        // A replayed or stale hello is dropped without an answer, before anything behind it moves.
        // Anyone holding this relay's public key can mint fresh hellos, so nothing is remembered
        // until the stream has an active slot, a known pay session and an allowed egress.
        self.replay.lock().unwrap_or_else(|e| e.into_inner()).check(
            &view.nonce,
            view.client_unix_s,
            now_unix_s(),
            window,
        )?;

        let admitted = (|| {
            if !slot.promote() {
                return Err(BLIND_STATUS_BUSY);
            }
            let meter: SharedMeter = match &self.meter {
                None => None,
                Some(factory) => Some(Arc::new(Mutex::new(factory(&view.pay_session).ok_or(BLIND_STATUS_UNPAID)?))),
            };
            if !self.policy.allows(&view.egress_addr) {
                return Err(BLIND_STATUS_REFUSED);
            }
            Ok(meter)
        })();
        let next = match admitted {
            Ok(meter) => {
                // The nonce is taken only now, just before the inner hello moves on. A racing copy
                // that took it first makes this one a replay, dropped unanswered.
                self.replay.lock().unwrap_or_else(|e| e.into_inner()).admit(
                    &view.nonce,
                    view.client_unix_s,
                    now_unix_s(),
                    window,
                )?;
                self.open_egress(&view, deadline).map(|egress| (egress, meter))
            }
            Err(status) => Err(status),
        };
        let status = match &next {
            Ok(_) => BLIND_STATUS_OK,
            Err(status) => *status,
        };
        let mut reply = [0u8; BLIND_INGRESS_REPLY_LEN];
        reply[0] = status;
        reply[1..].copy_from_slice(&ingress_confirm(&view.secret, status, &hello));
        deadline.write_all(&mut client, &reply)?;
        let Ok((egress, meter)) = next else {
            return Err(BlindStreamError::IngressRefused(status));
        };

        set_stream_timeouts(&client, self.policy.idle_timeout)?;
        set_stream_timeouts(&egress, self.policy.idle_timeout)?;
        let frame_len = frame_wire_len(view.pad_to);
        let (client_rd, egress_wr) = (client.try_clone()?, egress.try_clone()?);
        let up_meter = meter.clone();
        let up_link = LinkKey::new(subkey(&view.secret, LABEL_LINK_TO_INGRESS), view.rekey_frames);
        let down_link = LinkKey::new(subkey(&view.secret, LABEL_LINK_TO_CLIENT), view.rekey_frames);
        let up = thread::spawn(move || splice_frames(client_rd, egress_wr, up_meter, frame_len, Some(up_link), None));
        splice_frames(egress, client, meter, frame_len, None, Some(down_link));
        let _ = up.join();
        Ok(())
    }
}

/// The second hop: sees the ingress relay and the worker, holds the stream keys, and turns the
/// client's frames into the plain byte stream the worker speaks. It serves only ingress relays it
/// pins, each proven by a fresh hybrid challenge.
pub struct BlindEgressRelay {
    keypair: Arc<WorkerKeypair>,
    policy: BlindRelayPolicy,
    pinned_ingress: HashMap<[u8; 32], WorkerPublicKey>,
    meter: Option<BlindMeterFactory>,
    replay: Mutex<ReplayCache>,
}

impl BlindEgressRelay {
    /// An egress relay pinning no ingress relay yet: it refuses every connection until
    /// [`Self::with_ingress`] pins one.
    pub fn new(keypair: WorkerKeypair, policy: BlindRelayPolicy) -> Self {
        Self {
            keypair: Arc::new(keypair),
            policy,
            pinned_ingress: HashMap::new(),
            meter: None,
            replay: Mutex::new(ReplayCache::new(BLIND_REPLAY_CACHE_CAP)),
        }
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

    /// Accept ingress relays on `listener` until the handle is stopped or dropped.
    pub fn spawn(self, listener: TcpListener) -> io::Result<BlindRelayHandle> {
        let policy = self.policy.clone();
        let relay = Arc::new(self);
        spawn_relay(
            listener,
            &policy,
            Arc::new(move |ingress: TcpStream, slot: &mut SlotGuard| {
                let _ = relay.serve_in(ingress, slot);
            }),
        )
    }

    /// Serve one accepted ingress connection to the end of its stream.
    pub fn serve(&self, ingress: TcpStream) -> Result<(), BlindStreamError> {
        self.serve_in(ingress, &mut unbounded_slot())
    }


    /// Serve one already accepted tokio ingress connection. This direct form mirrors
    /// [`Self::serve`] and is unbounded; use [`Self::serve_async`] for the semaphore-bounded accept
    /// loop.
    pub async fn serve_connection_async(&self, ingress: TokioTcpStream) -> Result<(), BlindStreamError> {
        let pending = Arc::new(Semaphore::new(1));
        let active = Arc::new(Semaphore::new(1));
        let permit = pending.try_acquire_owned().expect("a single pending permit");
        self.serve_conn_async(ingress, permit, active).await
    }

    /// Accept pinned ingress relays on `listener` as tokio tasks until the listener errors or this
    /// future is cancelled. The pending/active semaphore split is the same fail-closed budget as
    /// the threaded relay, but no OS thread is spawned per connection or per stream direction.
    pub async fn serve_async(self, listener: TokioTcpListener) -> io::Result<()> {
        let pending = Arc::new(Semaphore::new(self.policy.max_pending_handshakes));
        let active = Arc::new(Semaphore::new(self.policy.max_connections));
        let relay = Arc::new(self);
        loop {
            let (stream, _) = listener.accept().await?;
            let Ok(permit) = Arc::clone(&pending).try_acquire_owned() else {
                continue;
            };
            let relay = Arc::clone(&relay);
            let active = Arc::clone(&active);
            tokio::spawn(async move {
                let _ = relay.serve_conn_async(stream, permit, active).await;
            });
        }
    }

    /// Challenge the connecting peer for a pinned ingress key and return the inner hello it passes.
    /// The caller wraps the complete exchange in `handshake_timeout`.
    async fn authenticate_ingress_async(
        &self,
        ingress: &mut TokioTcpStream,
    ) -> Result<([u8; 32], Vec<u8>), BlindStreamError> {
        let mut request = [0u8; BLIND_EGRESS_AUTH_REQUEST_LEN];
        read_exact_deadline(ingress, &mut request, None).await?;
        if request[..8] != BLIND_EGRESS_MAGIC {
            return Err(BlindStreamError::HandshakeAuth);
        }
        let mut ingress_id = [0u8; 32];
        ingress_id.copy_from_slice(&request[8..]);
        let ingress_pk = self.pinned_ingress.get(&ingress_id).ok_or(BlindStreamError::IngressUnpinned)?;
        let (challenge, secret) = encapsulate(ingress_pk, ROLE_INGRESS_AUTH)?;
        write_all_deadline(ingress, &challenge, None).await?;
        let mut answer = vec![0u8; BLIND_EGRESS_AUTH_MAC_LEN + BLIND_INNER_HELLO_LEN];
        read_exact_deadline(ingress, &mut answer, None).await?;
        let inner_hello = answer.split_off(BLIND_EGRESS_AUTH_MAC_LEN);
        let mut got = [0u8; 32];
        got.copy_from_slice(&answer);
        let want = ingress_auth_mac(&secret, &ingress_id, &challenge, &inner_hello);
        // `blake3::Hash` compares in constant time.
        if blake3::Hash::from(want) != blake3::Hash::from(got) {
            return Err(BlindStreamError::IngressUnpinned);
        }
        Ok((ingress_id, inner_hello))
    }

    async fn serve_conn_async(
        &self,
        mut ingress: TokioTcpStream,
        pending: OwnedSemaphorePermit,
        active: Arc<Semaphore>,
    ) -> Result<(), BlindStreamError> {
        let handshake = timeout(self.policy.handshake_timeout, async {
            let (ingress_id, inner_hello) =
                match timeout(self.policy.preauth_timeout, self.authenticate_ingress_async(&mut ingress)).await {
                    Ok(authenticated) => authenticated?,
                    Err(_) => return Err(blind_timeout().into()),
                };
            let active_permit = match active.try_acquire_owned() {
                Ok(permit) => permit,
                Err(_) => return Err(BlindStreamError::EgressRefused(BLIND_STATUS_BUSY)),
            };
            drop(pending);
            let meter: SharedMeter = match &self.meter {
                None => None,
                Some(factory) => Some(Arc::new(Mutex::new(
                    factory(&ingress_id).ok_or(BlindStreamError::EgressRefused(BLIND_STATUS_UNPAID))?,
                ))),
            };
            let view = open_inner_hello(&self.keypair, &inner_hello)?;
            self.replay.lock().unwrap_or_else(|e| e.into_inner()).admit(
                &view.nonce,
                view.client_unix_s,
                now_unix_s(),
                freshness_window(self.policy.handshake_timeout),
            )?;

            let mut down_key = FrameKey::new(subkey(&view.secret, LABEL_TO_CLIENT), view.rekey_frames);
            let worker = if self.policy.allows(&view.worker_addr) {
                connect_timeout_async(&view.worker_addr, self.policy.handshake_timeout)
                    .await
                    .map_err(|_| BLIND_STATUS_UNREACHABLE)
            } else {
                Err(BLIND_STATUS_REFUSED)
            };
            let worker = match worker {
                Ok(worker) => worker,
                Err(status) => {
                    write_stream_frame_async(&mut ingress, &mut down_key, FLAG_OPEN, &[status], view.pad_to as usize, None)
                        .await?;
                    write_stream_frame_async(&mut ingress, &mut down_key, FLAG_FIN, &[], view.pad_to as usize, None).await?;
                    return Err(BlindStreamError::EgressRefused(status));
                }
            };
            write_stream_frame_async(&mut ingress, &mut down_key, FLAG_OPEN, &[BLIND_STATUS_OK], view.pad_to as usize, None)
                .await?;
            Ok::<(EgressView, TokioTcpStream, SharedMeter, OwnedSemaphorePermit, FrameKey), BlindStreamError>(
                (view, worker, meter, active_permit, down_key),
            )
        })
        .await;
        let (view, worker, meter, _active_permit, down_key) = match handshake {
            Ok(Ok(parts)) => parts,
            Ok(Err(e)) => return Err(e),
            Err(_) => return Err(blind_timeout().into()),
        };

        let frame_len = frame_wire_len(view.pad_to);
        let up_key = FrameKey::new(subkey(&view.secret, LABEL_TO_WORKER), view.rekey_frames);
        let (ingress_rd, ingress_wr) = ingress.into_split();
        let (worker_rd, worker_wr) = worker.into_split();
        let up = egress_client_to_worker_async(
            ingress_rd,
            worker_wr,
            up_key,
            meter.clone(),
            frame_len,
            self.policy.idle_timeout,
        );
        let down = egress_worker_to_client_async(
            worker_rd,
            ingress_wr,
            down_key,
            meter,
            frame_len,
            view.pad_to as usize,
            self.policy.idle_timeout,
        );
        drive_bidirectional(up, down).await
    }

    /// Challenge the connecting peer for a pinned ingress key and return the inner hello it passes,
    /// all before `deadline`.
    fn authenticate_ingress(
        &self,
        ingress: &mut TcpStream,
        deadline: HandshakeDeadline,
    ) -> Result<([u8; 32], Vec<u8>), BlindStreamError> {
        let mut request = [0u8; BLIND_EGRESS_AUTH_REQUEST_LEN];
        deadline.read_exact(ingress, &mut request)?;
        if request[..8] != BLIND_EGRESS_MAGIC {
            return Err(BlindStreamError::HandshakeAuth);
        }
        let mut ingress_id = [0u8; 32];
        ingress_id.copy_from_slice(&request[8..]);
        let ingress_pk = self.pinned_ingress.get(&ingress_id).ok_or(BlindStreamError::IngressUnpinned)?;
        let (challenge, secret) = encapsulate(ingress_pk, ROLE_INGRESS_AUTH)?;
        deadline.write_all(ingress, &challenge)?;
        let mut answer = vec![0u8; BLIND_EGRESS_AUTH_MAC_LEN + BLIND_INNER_HELLO_LEN];
        deadline.read_exact(ingress, &mut answer)?;
        let inner_hello = answer.split_off(BLIND_EGRESS_AUTH_MAC_LEN);
        let mut got = [0u8; 32];
        got.copy_from_slice(&answer);
        let want = ingress_auth_mac(&secret, &ingress_id, &challenge, &inner_hello);
        // `blake3::Hash` compares in constant time.
        if blake3::Hash::from(want) != blake3::Hash::from(got) {
            return Err(BlindStreamError::IngressUnpinned);
        }
        Ok((ingress_id, inner_hello))
    }

    fn serve_in(&self, mut ingress: TcpStream, slot: &mut SlotGuard) -> Result<(), BlindStreamError> {
        let _ = ingress.set_nodelay(true);
        let deadline = HandshakeDeadline::after(self.policy.handshake_timeout);
        let (ingress_id, inner_hello) =
            self.authenticate_ingress(&mut ingress, deadline.within(self.policy.preauth_timeout))?;
        if !slot.promote() {
            return Err(BlindStreamError::EgressRefused(BLIND_STATUS_BUSY));
        }
        let meter: SharedMeter = match &self.meter {
            None => None,
            Some(factory) => Some(Arc::new(Mutex::new(
                factory(&ingress_id).ok_or(BlindStreamError::EgressRefused(BLIND_STATUS_UNPAID))?,
            ))),
        };
        let view = open_inner_hello(&self.keypair, &inner_hello)?;
        self.replay.lock().unwrap_or_else(|e| e.into_inner()).admit(
            &view.nonce,
            view.client_unix_s,
            now_unix_s(),
            freshness_window(self.policy.handshake_timeout),
        )?;
        // Nothing more is read from the ingress during the handshake; the opening frame below is
        // still written under the handshake deadline.
        deadline.arm(&ingress)?;
        ingress.set_read_timeout(self.policy.idle_timeout)?;

        let frame_len = frame_wire_len(view.pad_to);
        let mut down = BlindSendHalf::new(
            ingress.try_clone()?,
            subkey(&view.secret, LABEL_TO_CLIENT),
            view.rekey_frames,
            view.pad_to,
            None,
        );
        let mut up = BlindRecvHalf::new(
            ingress,
            subkey(&view.secret, LABEL_TO_WORKER),
            view.rekey_frames,
            view.pad_to,
            None,
        );

        let worker = if self.policy.allows(&view.worker_addr) {
            deadline.connect(&view.worker_addr).map_err(|_| BLIND_STATUS_UNREACHABLE)
        } else {
            Err(BLIND_STATUS_REFUSED)
        };
        let mut worker = match worker {
            Ok(worker) => worker,
            Err(status) => {
                down.send_frame(FLAG_OPEN, &[status])?;
                down.finish()?;
                return Err(BlindStreamError::EgressRefused(status));
            }
        };
        down.send_frame(FLAG_OPEN, &[BLIND_STATUS_OK])?;
        set_stream_timeouts(&down.stream, self.policy.idle_timeout)?;
        set_stream_timeouts(&worker, self.policy.idle_timeout)?;

        let mut worker_rd = worker.try_clone()?;
        let down_meter = meter.clone();
        let chunk_len = view.pad_to as usize - 4;
        let to_client = thread::spawn(move || {
            let mut buf = vec![0u8; BLIND_DATA_CHUNK];
            loop {
                match worker_rd.read(&mut buf) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => {
                        // Metered before sending, frame for frame as `send` will cut them, so a
                        // refused meter delivers nothing unbilled.
                        let frames = n.div_ceil(chunk_len);
                        if !meter_admits(&down_meter, frames * frame_len) || down.send(&buf[..n]).is_err() {
                            let _ = worker_rd.shutdown(Shutdown::Both);
                            let _ = down.stream.shutdown(Shutdown::Both);
                            return;
                        }
                    }
                }
            }
            let _ = down.finish();
        });

        let result = loop {
            let before = up.frames_received();
            let got = up.recv();
            let frames = (up.frames_received() - before) as usize;
            if !meter_admits(&meter, frames * frame_len) {
                break Err(BlindStreamError::EgressRefused(BLIND_STATUS_UNPAID));
            }
            match got {
                Ok(Some(data)) => {
                    if worker.write_all(&data).is_err() {
                        break Ok(());
                    }
                }
                Ok(None) => break Ok(()),
                Err(e) => break Err(e),
            }
        };
        match &result {
            // The client finished its direction; the worker may still be answering.
            Ok(()) => {
                let _ = worker.shutdown(Shutdown::Write);
            }
            // A frame that does not verify, a cut stream, or an exhausted meter: nothing more goes
            // either way.
            Err(_) => {
                let _ = worker.shutdown(Shutdown::Both);
                let _ = up.stream.shutdown(Shutdown::Both);
            }
        }
        let _ = to_client.join();
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hornet::generate_worker_keypair;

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


    /// Minimal evented `DRGBLND1` client used to prove that the relay path itself never needs a
    /// blocking client thread. It speaks exactly the production wire format through the same
    /// `FrameKey`/`LinkKey` implementations.
    struct AsyncTestClient {
        rd: OwnedReadHalf,
        wr: OwnedWriteHalf,
        send_key: FrameKey,
        recv_key: FrameKey,
        send_link: LinkKey,
        recv_link: LinkKey,
        pad_to: usize,
        frame_len: usize,
        finished: bool,
    }

    impl AsyncTestClient {
        async fn connect(route: &BlindRoute<'_>, cfg: &BlindStreamConfig) -> Result<Self, BlindStreamError> {
            let hello = build_client_hello(route, cfg)?;
            let mut stream = connect_timeout_async(route.ingress_addr, cfg.handshake_timeout).await?;
            write_all_deadline(&mut stream, &hello.wire, Some(cfg.handshake_timeout)).await?;
            let mut reply = [0u8; BLIND_INGRESS_REPLY_LEN];
            read_exact_deadline(&mut stream, &mut reply, Some(cfg.handshake_timeout)).await?;
            let want = ingress_confirm(&hello.ingress_secret, reply[0], &hello.wire);
            let mut got = [0u8; 32];
            got.copy_from_slice(&reply[1..]);
            if blake3::Hash::from(want) != blake3::Hash::from(got) {
                return Err(BlindStreamError::IngressAuth);
            }
            if reply[0] != BLIND_STATUS_OK {
                return Err(BlindStreamError::IngressRefused(reply[0]));
            }
            let (rd, wr) = stream.into_split();
            let frame_len = frame_wire_len(cfg.pad_to);
            let mut client = Self {
                rd,
                wr,
                send_key: FrameKey::new(subkey(&hello.egress_secret, LABEL_TO_WORKER), cfg.rekey_frames),
                recv_key: FrameKey::new(subkey(&hello.egress_secret, LABEL_TO_CLIENT), cfg.rekey_frames),
                send_link: LinkKey::new(subkey(&hello.ingress_secret, LABEL_LINK_TO_INGRESS), cfg.rekey_frames),
                recv_link: LinkKey::new(subkey(&hello.ingress_secret, LABEL_LINK_TO_CLIENT), cfg.rekey_frames),
                pad_to: cfg.pad_to as usize,
                frame_len,
                finished: false,
            };
            let (flags, status) = client.recv_frame().await?;
            if flags & FLAG_OPEN == 0 || status.len() != 1 {
                return Err(BlindStreamError::UnexpectedFrame(flags));
            }
            if status[0] != BLIND_STATUS_OK {
                return Err(BlindStreamError::EgressRefused(status[0]));
            }
            Ok(client)
        }

        async fn send_frame(&mut self, flags: u8, payload: &[u8]) -> Result<(), BlindStreamError> {
            if self.finished {
                return Err(BlindStreamError::UnexpectedFrame(flags));
            }
            let mut inner = Vec::new();
            self.send_key.seal(flags, payload, self.pad_to, &mut inner)?;
            let mut outer = Vec::new();
            self.send_link.seal(&inner, &mut outer)?;
            write_all_deadline(&mut self.wr, &outer, Some(Duration::from_secs(10))).await?;
            Ok(())
        }

        async fn send(&mut self, data: &[u8]) -> Result<(), BlindStreamError> {
            for chunk in data.chunks(self.pad_to - 4) {
                self.send_frame(0, chunk).await?;
            }
            Ok(())
        }

        async fn send_cover(&mut self) -> Result<(), BlindStreamError> {
            self.send_frame(FLAG_COVER, &[]).await
        }

        async fn finish(&mut self) -> Result<(), BlindStreamError> {
            if self.finished {
                return Ok(());
            }
            self.send_frame(FLAG_FIN, &[]).await?;
            self.finished = true;
            shutdown_write_deadline(&mut self.wr, Some(Duration::from_secs(10))).await?;
            Ok(())
        }

        async fn recv_frame(&mut self) -> Result<(u8, Vec<u8>), BlindStreamError> {
            let mut frame = read_frame_bytes_async(
                &mut self.rd,
                Some(&mut self.recv_link),
                self.frame_len,
                Some(Duration::from_secs(10)),
            )
            .await?
            .ok_or_else(|| {
                BlindStreamError::Io(io::Error::new(io::ErrorKind::UnexpectedEof, "stream ended between frames"))
            })?;
            let mut header = [0u8; BLIND_FRAME_HEADER_LEN];
            header.copy_from_slice(&frame[..BLIND_FRAME_HEADER_LEN]);
            let mut body = frame.split_off(BLIND_FRAME_HEADER_LEN);
            let flags = self.recv_key.open(&header, &mut body)?;
            Ok((flags, body))
        }

        async fn recv(&mut self) -> Result<Option<Vec<u8>>, BlindStreamError> {
            loop {
                let (flags, data) = self.recv_frame().await?;
                if flags & FLAG_OPEN != 0 {
                    return Err(BlindStreamError::UnexpectedFrame(flags));
                }
                if flags & FLAG_FIN != 0 {
                    return Ok(None);
                }
                if flags & FLAG_COVER == 0 {
                    return Ok(Some(data));
                }
            }
        }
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
            let mut header = [0u8; BLIND_FRAME_HEADER_LEN];
            header.copy_from_slice(&frame[..BLIND_FRAME_HEADER_LEN]);
            let mut body = frame[BLIND_FRAME_HEADER_LEN..].to_vec();
            rx.open(&header, &mut body).map(|_| body)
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
        assert!(client.send.link.as_ref().unwrap().seq > 4);
        assert!(client.recv.link.as_ref().unwrap().seq > 4);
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
        let mut cache = ReplayCache::new(2);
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
            clients.push(tokio::spawn(async move {
                let route = BlindRoute {
                    ingress_addr: &ingress_addr,
                    ingress_pk: &ingress_pk,
                    egress_addr: &egress_addr,
                    egress_pk: &egress_pk,
                    worker_addr: &worker_addr,
                };
                let cfg = BlindStreamConfig {
                    rekey_frames: 3,
                    pad_to: 1024,
                    handshake_timeout: Duration::from_secs(10),
                    pay_session: [0u8; 32],
                };
                let mut client = AsyncTestClient::connect(&route, &cfg).await.unwrap();
                let payload = pattern(4096 + 17 * i, (i as u8).wrapping_add(1));
                client.send(&payload).await.unwrap();
                client.send_cover().await.unwrap();
                client.send(b"tail").await.unwrap();
                client.finish().await.unwrap();
                let mut echoed = Vec::new();
                while let Some(chunk) = client.recv().await.unwrap() {
                    echoed.extend_from_slice(&chunk);
                }
                let mut want = payload;
                want.extend_from_slice(b"tail");
                assert_eq!(echoed, want, "stream {i} corrupted");
                i
            }));
        }
        for client in clients {
            assert!(client.await.unwrap() < STREAMS);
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
            let mut header = [0u8; BLIND_FRAME_HEADER_LEN];
            header.copy_from_slice(&out[..BLIND_FRAME_HEADER_LEN]);
            let mut body = out[BLIND_FRAME_HEADER_LEN..].to_vec();
            assert_eq!(rx.open(&header, &mut body).unwrap(), flags);
            assert_eq!(body, payload);
        }
    }

    #[test]
    fn blind_pending_handshakes_never_hold_authenticated_slots() {
        let slots = Arc::new(Slots {
            pending: AtomicUsize::new(0),
            active: AtomicUsize::new(0),
            max_pending: 2,
            max_active: 1,
        });
        let mut a = SlotGuard::try_pending(&slots).unwrap();
        let mut b = SlotGuard::try_pending(&slots).unwrap();
        assert!(SlotGuard::try_pending(&slots).is_none());
        assert!(a.promote());
        assert_eq!((slots.pending.load(Ordering::Acquire), slots.active.load(Ordering::Acquire)), (1, 1));
        assert!(!b.promote(), "the active budget is full");
        drop(b);
        let c = SlotGuard::try_pending(&slots).unwrap();
        drop((a, c));
        assert_eq!((slots.pending.load(Ordering::Acquire), slots.active.load(Ordering::Acquire)), (0, 0));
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
        ingress.replay = Mutex::new(ReplayCache::new(CAP));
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
        ingress.replay = Mutex::new(ReplayCache::new(CAP));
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
        let mut cache = ReplayCache::new(2);
        for i in 0..16u8 {
            cache.check(&[i; 32], now, now, window).unwrap();
        }
        assert!(cache.seen.is_empty(), "check never inserts");
        cache.check(&[1; 32], now, now, window).unwrap();
        cache.admit(&[1; 32], now, now, window).unwrap();
        assert!(matches!(cache.check(&[1; 32], now, now, window), Err(BlindStreamError::Replay)));
        assert!(matches!(cache.admit(&[1; 32], now, now, window), Err(BlindStreamError::Replay)));

        // A future-stamped nonce admitted first does not hold back one that expires earlier.
        let mut cache = ReplayCache::new(2);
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
        let result = ingress.serve(server);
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
        let result = egress.serve(server);
        assert_cut_by_deadline(result, started.elapsed(), policy.handshake_timeout);
        stop.store(true, Ordering::Release);
        dribble.join().unwrap();
    }
}
