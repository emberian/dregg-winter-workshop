// SPDX-License-Identifier: Apache-2.0 OR MIT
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
//! **Data.** End-to-end frames run between client and egress, one `ChaCha20-Poly1305` key per
//! direction: `4 B` length, `8 B` sequence number and flags, ciphertext, `16 B` tag
//! ([`BLIND_FRAME_OVERHEAD`]). The sequence number is the nonce and must be the next one, so a
//! dropped, repeated or reordered frame ends the stream; a stream that ends without a `FIN` frame
//! is an error. Every `rekey_frames` frames each key is replaced by a one-way function of itself.
//! The client-ingress link wraps each complete inner frame in a second independently sequenced and
//! ratcheted AEAD frame ([`BLIND_LINK_OVERHEAD`]). The ingress authenticates and re-transforms only
//! this outer layer; it holds no end-to-end stream key. With `pad_to` set every inner frame has that
//! plaintext size, and [`BlindSendHalf::send_cover`] sends frames the other end drops.
//!
//! **What it does not hide.** The outer re-encryption prevents byte-substrate correlation between
//! the client-ingress and ingress-egress links, but an observer can still match volume and timing:
//! this is the relay model of a MASQUE proxy pair, not a mix. Use [`crate::conveyor`] when that
//! observer is in scope.
//!
//! **Paying the ingress.** The hello carries a `32 B` pay session id only the ingress reads. A
//! relay built with [`BlindIngressRelay::with_meter`] asks its [`BlindMeterFactory`] for a meter
//! of that session and forwards bytes only while the meter admits them; [`pay_table_meter`] meters
//! against a [`crate::relay_pay::RelayPayTable`], whose ticks arrive on the relay's own channel.

use std::fmt;
use std::io::{self, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream, ToSocketAddrs};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;

use chacha20poly1305::{AeadInPlace, ChaCha20Poly1305, KeyInit, Nonce, Tag};
use dregg_id::decaf448::{CompressedDecaf448, DECAF448_LEN};
use dregg_id::mlkem768;
use rand::rngs::OsRng;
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
/// Payload bytes one unpadded data frame carries at most.
pub const BLIND_DATA_CHUNK: usize = 64 * 1024;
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

const INNER_PLAINTEXT_LEN: usize = BLIND_ADDR_FIELD_LEN + 8 + 4;
/// The egress hello without its magic: capsule, sealed worker address and stream parameters.
pub const BLIND_INNER_HELLO_LEN: usize = BLIND_CAPSULE_LEN + INNER_PLAINTEXT_LEN + BLIND_TAG_LEN;
const OUTER_PLAINTEXT_LEN: usize = BLIND_ADDR_FIELD_LEN + 32 + 8 + BLIND_INNER_HELLO_LEN;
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
const FLAG_PADDED: u8 = 8;
const FLAGS_KNOWN: u8 = FLAG_COVER | FLAG_FIN | FLAG_OPEN | FLAG_PADDED;
const MAX_SEQ: u64 = (1 << 56) - 1;

const ROLE_INGRESS: u8 = 1;
const ROLE_EGRESS: u8 = 2;
const CTX_HYBRID: &str = "DRGBLND1 hybrid ML-KEM-768 + Decaf448 shared secret v1";
const CTX_RATCHET: &str = "DRGBLND1 frame key ratchet v1";
const CTX_LINK_RATCHET: &str = "DRGBLND1 ingress link key ratchet v1";
const LABEL_SETUP: &[u8] = b"setup";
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
    /// A frame whose tag does not verify, or whose padding is malformed.
    FrameAuth,
    /// A frame that is not the next one of its direction.
    OutOfOrder { want: u64, got: u64 },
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
            Self::OutOfOrder { want, got } => write!(f, "frame {got} arrived where frame {want} was due"),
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

/// Parameters of one stream, chosen by the client and sealed to the egress relay.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlindStreamConfig {
    /// Frames sent under one key before it is ratcheted (`>= 1`).
    pub rekey_frames: u64,
    /// Plaintext size every frame is padded to (`0`: frames are as long as their data). A padded
    /// frame carries at most `pad_to - 4` bytes of data.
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
            pad_to: 0,
            handshake_timeout: Duration::from_secs(10),
            pay_session: [0u8; 32],
        }
    }
}

fn check_stream_params(rekey_frames: u64, pad_to: u32) -> Result<(), BlindStreamError> {
    let pad = pad_to as usize;
    if rekey_frames == 0 || (pad != 0 && !(8..=BLIND_MAX_FRAME_PLAINTEXT).contains(&pad)) {
        return Err(BlindStreamError::InvalidConfig);
    }
    Ok(())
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
    ingress_secret: Zeroizing<[u8; 32]>,
    egress_secret: Zeroizing<[u8; 32]>,
}

fn build_client_hello(route: &BlindRoute<'_>, cfg: &BlindStreamConfig) -> Result<ClientHello, BlindStreamError> {
    check_stream_params(cfg.rekey_frames, cfg.pad_to)?;
    let worker_addr = addr_field(route.worker_addr)?;
    let egress_addr = addr_field(route.egress_addr)?;
    let (egress_capsule, egress_secret) = encapsulate(route.egress_pk, ROLE_EGRESS)?;
    let mut inner_pt = Zeroizing::new(Vec::with_capacity(INNER_PLAINTEXT_LEN));
    inner_pt.extend_from_slice(&worker_addr);
    inner_pt.extend_from_slice(&cfg.rekey_frames.to_le_bytes());
    inner_pt.extend_from_slice(&cfg.pad_to.to_le_bytes());
    let inner_sealed = seal_setup(&egress_secret, &BLIND_EGRESS_MAGIC, &egress_capsule, &inner_pt)?;

    let (ingress_capsule, ingress_secret) = encapsulate(route.ingress_pk, ROLE_INGRESS)?;
    let mut outer_pt = Vec::with_capacity(OUTER_PLAINTEXT_LEN);
    outer_pt.extend_from_slice(&egress_addr);
    outer_pt.extend_from_slice(&cfg.pay_session);
    outer_pt.extend_from_slice(&cfg.rekey_frames.to_le_bytes());
    outer_pt.extend_from_slice(&egress_capsule);
    outer_pt.extend_from_slice(&inner_sealed);
    let outer_sealed = seal_setup(&ingress_secret, &BLIND_STREAM_MAGIC, &ingress_capsule, &outer_pt)?;

    let mut wire = Vec::with_capacity(BLIND_CLIENT_HELLO_LEN);
    wire.extend_from_slice(&BLIND_STREAM_MAGIC);
    wire.extend_from_slice(&ingress_capsule);
    wire.extend_from_slice(&outer_sealed);
    debug_assert_eq!(wire.len(), BLIND_CLIENT_HELLO_LEN);
    Ok(ClientHello { wire, ingress_secret, egress_secret })
}

/// What the ingress relay learns from a client hello.
struct IngressView {
    secret: Zeroizing<[u8; 32]>,
    egress_addr: String,
    pay_session: PaySessionId,
    rekey_frames: u64,
    /// The egress hello, opaque to the ingress.
    inner_hello: Vec<u8>,
}

fn open_client_hello(kp: &WorkerKeypair, hello: &[u8]) -> Result<IngressView, BlindStreamError> {
    if hello.len() != BLIND_CLIENT_HELLO_LEN || hello[..8] != BLIND_STREAM_MAGIC {
        return Err(BlindStreamError::HandshakeAuth);
    }
    let mut capsule = [0u8; BLIND_CAPSULE_LEN];
    capsule.copy_from_slice(&hello[8..8 + BLIND_CAPSULE_LEN]);
    let secret = decapsulate(kp, &capsule, ROLE_INGRESS)?;
    let pt = open_setup(&secret, &BLIND_STREAM_MAGIC, &capsule, &hello[8 + BLIND_CAPSULE_LEN..])?;
    if pt.len() != OUTER_PLAINTEXT_LEN {
        return Err(BlindStreamError::HandshakeAuth);
    }
    let egress_addr = parse_addr_field(&pt[..BLIND_ADDR_FIELD_LEN])?;
    let mut pay_session = [0u8; 32];
    pay_session.copy_from_slice(&pt[BLIND_ADDR_FIELD_LEN..BLIND_ADDR_FIELD_LEN + 32]);
    let rekey_at = BLIND_ADDR_FIELD_LEN + 32;
    let mut rekey = [0u8; 8];
    rekey.copy_from_slice(&pt[rekey_at..rekey_at + 8]);
    let rekey_frames = u64::from_le_bytes(rekey);
    check_stream_params(rekey_frames, 0)?;
    let inner_hello = pt[rekey_at + 8..].to_vec();
    Ok(IngressView { secret, egress_addr, pay_session, rekey_frames, inner_hello })
}

/// What the egress relay learns from the hello the ingress passes on.
struct EgressView {
    secret: Zeroizing<[u8; 32]>,
    worker_addr: String,
    rekey_frames: u64,
    pad_to: u32,
}

fn open_inner_hello(kp: &WorkerKeypair, inner_hello: &[u8]) -> Result<EgressView, BlindStreamError> {
    if inner_hello.len() != BLIND_INNER_HELLO_LEN {
        return Err(BlindStreamError::HandshakeAuth);
    }
    let mut capsule = [0u8; BLIND_CAPSULE_LEN];
    capsule.copy_from_slice(&inner_hello[..BLIND_CAPSULE_LEN]);
    let secret = decapsulate(kp, &capsule, ROLE_EGRESS)?;
    let pt = open_setup(&secret, &BLIND_EGRESS_MAGIC, &capsule, &inner_hello[BLIND_CAPSULE_LEN..])?;
    if pt.len() != INNER_PLAINTEXT_LEN {
        return Err(BlindStreamError::HandshakeAuth);
    }
    let worker_addr = parse_addr_field(&pt[..BLIND_ADDR_FIELD_LEN])?;
    let mut rekey = [0u8; 8];
    rekey.copy_from_slice(&pt[BLIND_ADDR_FIELD_LEN..BLIND_ADDR_FIELD_LEN + 8]);
    let mut pad = [0u8; 4];
    pad.copy_from_slice(&pt[BLIND_ADDR_FIELD_LEN + 8..]);
    let (rekey_frames, pad_to) = (u64::from_le_bytes(rekey), u32::from_le_bytes(pad));
    check_stream_params(rekey_frames, pad_to)?;
    Ok(EgressView { secret, worker_addr, rekey_frames, pad_to })
}

// ============================================================================
// Frames
// ============================================================================

/// One direction's key, its position, and its ratchet.
struct FrameKey {
    key: Zeroizing<[u8; 32]>,
    cipher: ChaCha20Poly1305,
    seq: u64,
    rekey_frames: u64,
}

impl FrameKey {
    fn new(key: Zeroizing<[u8; 32]>, rekey_frames: u64) -> Self {
        let cipher = ChaCha20Poly1305::new((&*key).into());
        Self { key, cipher, seq: 0, rekey_frames }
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
        }
    }

    /// Append the frame of `payload` to `out`.
    fn seal(&mut self, flags: u8, payload: &[u8], pad_to: usize, out: &mut Vec<u8>) -> Result<(), BlindStreamError> {
        if self.seq >= MAX_SEQ {
            return Err(BlindStreamError::SequenceExhausted);
        }
        let (flags, pt_len) = if pad_to > 0 {
            if payload.len() + 4 > pad_to {
                return Err(BlindStreamError::FrameTooLarge(payload.len()));
            }
            (flags | FLAG_PADDED, pad_to)
        } else {
            (flags, payload.len())
        };
        if pt_len > BLIND_MAX_FRAME_PLAINTEXT {
            return Err(BlindStreamError::FrameTooLarge(pt_len));
        }
        let mut header = [0u8; BLIND_FRAME_HEADER_LEN];
        header[..4].copy_from_slice(&(pt_len as u32).to_le_bytes());
        header[4..].copy_from_slice(&((self.seq << 8) | u64::from(flags)).to_le_bytes());
        out.extend_from_slice(&header);
        let body = out.len();
        out.extend_from_slice(payload);
        if pad_to > 0 {
            out.resize(body + pad_to - 4, 0);
            out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        }
        let tag = self
            .cipher
            .encrypt_in_place_detached(Nonce::from_slice(&self.nonce()), &header, &mut out[body..])
            .map_err(|_| BlindStreamError::FrameAuth)?;
        out.extend_from_slice(tag.as_slice());
        self.advance();
        Ok(())
    }

    /// Open `body` (ciphertext and tag) in place, leaving the payload. Returns the flags.
    fn open(&mut self, header: &[u8; BLIND_FRAME_HEADER_LEN], body: &mut Vec<u8>) -> Result<u8, BlindStreamError> {
        let mut word = [0u8; 8];
        word.copy_from_slice(&header[4..]);
        let word = u64::from_le_bytes(word);
        let (seq, flags) = (word >> 8, word as u8);
        if seq != self.seq {
            return Err(BlindStreamError::OutOfOrder { want: self.seq, got: seq });
        }
        if body.len() < BLIND_TAG_LEN || flags & !FLAGS_KNOWN != 0 {
            return Err(BlindStreamError::FrameAuth);
        }
        let ct_len = body.len() - BLIND_TAG_LEN;
        let tag = *Tag::from_slice(&body[ct_len..]);
        body.truncate(ct_len);
        self.cipher
            .decrypt_in_place_detached(Nonce::from_slice(&self.nonce()), header, body.as_mut_slice(), &tag)
            .map_err(|_| BlindStreamError::FrameAuth)?;
        if flags & FLAG_PADDED != 0 {
            if body.len() < 4 {
                return Err(BlindStreamError::FrameAuth);
            }
            let at = body.len() - 4;
            let real = u32::from_le_bytes([body[at], body[at + 1], body[at + 2], body[at + 3]]) as usize;
            if real > at {
                return Err(BlindStreamError::FrameAuth);
            }
            body.truncate(real);
        }
        self.advance();
        Ok(flags)
    }
}

/// One client-ingress direction's outer AEAD key, strict sequence, and independent ratchet.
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

    fn open(&mut self, header: &[u8; BLIND_LINK_HEADER_LEN], body: &mut Vec<u8>) -> Result<(), BlindStreamError> {
        let mut word = [0u8; 8];
        word.copy_from_slice(&header[4..]);
        let seq = u64::from_le_bytes(word);
        if seq != self.seq {
            return Err(BlindStreamError::OutOfOrder { want: self.seq, got: seq });
        }
        if body.len() < BLIND_TAG_LEN {
            return Err(BlindStreamError::FrameAuth);
        }
        let ct_len = body.len() - BLIND_TAG_LEN;
        let tag = *Tag::from_slice(&body[ct_len..]);
        body.truncate(ct_len);
        self.cipher
            .decrypt_in_place_detached(Nonce::from_slice(&self.nonce()), header, body.as_mut_slice(), &tag)
            .map_err(|_| BlindStreamError::FrameAuth)?;
        self.advance();
        Ok(())
    }
}

/// Read one inner frame, removing the outer link AEAD first when `link` is present. `None` is a
/// clean EOF exactly at a frame boundary; a truncated header or body remains an error.
fn read_frame_bytes(stream: &mut TcpStream, link: Option<&mut LinkKey>) -> Result<Option<Vec<u8>>, BlindStreamError> {
    let mut header = [0u8; BLIND_LINK_HEADER_LEN];
    match stream.read(&mut header[..1]) {
        Ok(0) => return Ok(None),
        Ok(1) => {}
        Ok(_) => unreachable!(),
        Err(e) => return Err(e.into()),
    }
    stream.read_exact(&mut header[1..])?;
    let len = u32::from_le_bytes([header[0], header[1], header[2], header[3]]) as usize;
    if let Some(link) = link {
        if !(BLIND_FRAME_OVERHEAD..=BLIND_MAX_FRAME_PLAINTEXT + BLIND_FRAME_OVERHEAD).contains(&len) {
            return Err(BlindStreamError::FrameTooLarge(len));
        }
        let mut inner = vec![0u8; len + BLIND_TAG_LEN];
        stream.read_exact(&mut inner)?;
        link.open(&header, &mut inner)?;
        let inner_pt_len = u32::from_le_bytes([inner[0], inner[1], inner[2], inner[3]]) as usize;
        if inner_pt_len > BLIND_MAX_FRAME_PLAINTEXT || inner.len() != inner_pt_len + BLIND_FRAME_OVERHEAD {
            return Err(BlindStreamError::FrameAuth);
        }
        Ok(Some(inner))
    } else {
        if len > BLIND_MAX_FRAME_PLAINTEXT {
            return Err(BlindStreamError::FrameTooLarge(len));
        }
        let mut inner = Vec::with_capacity(BLIND_FRAME_HEADER_LEN + len + BLIND_TAG_LEN);
        inner.extend_from_slice(&header);
        inner.resize(BLIND_FRAME_HEADER_LEN + len + BLIND_TAG_LEN, 0);
        stream.read_exact(&mut inner[BLIND_FRAME_HEADER_LEN..])?;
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
        if self.pad_to > 0 { self.pad_to - 4 } else { BLIND_DATA_CHUNK }
    }

    /// Send `data`, in as many frames as it takes.
    pub fn send(&mut self, data: &[u8]) -> Result<(), BlindStreamError> {
        for chunk in data.chunks(self.chunk_len()) {
            self.send_frame(0, chunk)?;
        }
        Ok(())
    }

    /// Send one frame the receiver drops. With `pad_to` set it is the size of every other frame.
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
    pending: Vec<u8>,
    pending_at: usize,
    finished: bool,
}

impl BlindRecvHalf {
    fn new(
        stream: TcpStream,
        key: Zeroizing<[u8; 32]>,
        rekey_frames: u64,
        link_key: Option<Zeroizing<[u8; 32]>>,
    ) -> Self {
        Self {
            stream,
            key: FrameKey::new(key, rekey_frames),
            link: link_key.map(|key| LinkKey::new(key, rekey_frames)),
            pending: Vec::new(),
            pending_at: 0,
            finished: false,
        }
    }

    fn recv_frame(&mut self) -> Result<(u8, Vec<u8>), BlindStreamError> {
        let mut frame = read_frame_bytes(&mut self.stream, self.link.as_mut())?.ok_or_else(|| {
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
    /// it reaches the worker one round trip sooner. It is encrypted like all other data, and is
    /// lost if the handshake fails.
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
    /// Next hops this relay connects to (`None`: any). An ingress relay lists its egress relays,
    /// an egress relay its workers; a relay with `None` is an open proxy.
    pub allowed_next_hops: Option<Vec<String>>,
    /// Connections served at once; more are closed on accept.
    pub max_connections: usize,
    /// How long a hello and the connection to the next hop may take.
    pub handshake_timeout: Duration,
    /// Close a stream on which nothing arrived for this long (`None`: never).
    pub idle_timeout: Option<Duration>,
}

impl Default for BlindRelayPolicy {
    fn default() -> Self {
        Self {
            allowed_next_hops: None,
            max_connections: 1024,
            handshake_timeout: Duration::from_secs(10),
            idle_timeout: Some(Duration::from_secs(600)),
        }
    }
}

impl BlindRelayPolicy {
    /// A policy that connects to `next_hops` only.
    pub fn only(next_hops: impl IntoIterator<Item = impl Into<String>>) -> Self {
        Self {
            allowed_next_hops: Some(next_hops.into_iter().map(Into::into).collect()),
            ..Self::default()
        }
    }

    fn allows(&self, addr: &str) -> bool {
        self.allowed_next_hops
            .as_ref()
            .is_none_or(|hops| hops.iter().any(|h| h == addr))
    }
}

/// Decides, per chunk of bytes about to be forwarded, whether a pay session may go on.
pub trait BlindByteMeter: Send {
    /// `false` ends the stream.
    fn admit(&mut self, wire_bytes: usize) -> bool;
}

/// The meter of a pay session, or `None` when the relay does not know the session.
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

/// Forward whole inner frames, removing and/or adding the outer client-link AEAD. No byte from an
/// authenticated inner frame is exposed on the client link without an outer re-encryption.
fn splice_frames(
    mut from: TcpStream,
    mut to: TcpStream,
    meter: SharedMeter,
    mut read_link: Option<LinkKey>,
    mut write_link: Option<LinkKey>,
) {
    let mut outer = Vec::new();
    loop {
        let frame = match read_frame_bytes(&mut from, read_link.as_mut()) {
            Ok(Some(frame)) => frame,
            Ok(None) => break,
            Err(_) => {
                let _ = from.shutdown(Shutdown::Both);
                let _ = to.shutdown(Shutdown::Both);
                return;
            }
        };
        if let Some(meter) = &meter {
            if !meter.lock().unwrap_or_else(|e| e.into_inner()).admit(frame.len()) {
                let _ = from.shutdown(Shutdown::Both);
                let _ = to.shutdown(Shutdown::Both);
                return;
            }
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

struct ActiveConn(Arc<AtomicUsize>);

impl Drop for ActiveConn {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::AcqRel);
    }
}

/// A relay accepting on its own thread. Dropping the handle stops accepting; streams already
/// open run on until they end.
pub struct BlindRelayHandle {
    addr: SocketAddr,
    stop: Arc<AtomicBool>,
    active: Arc<AtomicUsize>,
    accept: Option<thread::JoinHandle<()>>,
}

impl BlindRelayHandle {
    pub fn local_addr(&self) -> SocketAddr {
        self.addr
    }

    /// Streams being served now.
    pub fn active_connections(&self) -> usize {
        self.active.load(Ordering::Acquire)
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

fn spawn_relay(
    listener: TcpListener,
    max_connections: usize,
    serve: Arc<dyn Fn(TcpStream) + Send + Sync>,
) -> io::Result<BlindRelayHandle> {
    let addr = listener.local_addr()?;
    let stop = Arc::new(AtomicBool::new(false));
    let active = Arc::new(AtomicUsize::new(0));
    let (stop_flag, active_count) = (Arc::clone(&stop), Arc::clone(&active));
    let accept = thread::spawn(move || {
        for conn in listener.incoming() {
            if stop_flag.load(Ordering::Acquire) {
                break;
            }
            let Ok(stream) = conn else {
                thread::sleep(Duration::from_millis(20));
                continue;
            };
            if active_count.fetch_add(1, Ordering::AcqRel) >= max_connections {
                active_count.fetch_sub(1, Ordering::AcqRel);
                continue;
            }
            let guard = ActiveConn(Arc::clone(&active_count));
            let serve = Arc::clone(&serve);
            thread::spawn(move || {
                let _guard = guard;
                serve(stream);
            });
        }
    });
    Ok(BlindRelayHandle { addr, stop, active, accept: Some(accept) })
}

/// The first hop: sees the client's address and the egress relay, and re-encrypts outer link frames
/// without learning the end-to-end client-egress stream keys.
pub struct BlindIngressRelay {
    keypair: Arc<WorkerKeypair>,
    policy: BlindRelayPolicy,
    meter: Option<BlindMeterFactory>,
}

impl BlindIngressRelay {
    pub fn new(keypair: WorkerKeypair, policy: BlindRelayPolicy) -> Self {
        Self { keypair: Arc::new(keypair), policy, meter: None }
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
        let max = self.policy.max_connections;
        let relay = Arc::new(self);
        spawn_relay(
            listener,
            max,
            Arc::new(move |client: TcpStream| {
                let _ = relay.serve(client);
            }),
        )
    }

    /// Serve one accepted client to the end of its stream.
    pub fn serve(&self, mut client: TcpStream) -> Result<(), BlindStreamError> {
        let _ = client.set_nodelay(true);
        client.set_read_timeout(Some(self.policy.handshake_timeout))?;
        let mut hello = vec![0u8; BLIND_CLIENT_HELLO_LEN];
        client.read_exact(&mut hello)?;
        let view = open_client_hello(&self.keypair, &hello)?;

        let meter: Result<SharedMeter, u8> = match &self.meter {
            None => Ok(None),
            Some(factory) => factory(&view.pay_session)
                .map(|m| Some(Arc::new(Mutex::new(m))))
                .ok_or(BLIND_STATUS_UNPAID),
        };
        let next = meter.and_then(|meter| {
            if !self.policy.allows(&view.egress_addr) {
                return Err(BLIND_STATUS_REFUSED);
            }
            let mut egress = connect_timeout(&view.egress_addr, self.policy.handshake_timeout)
                .map_err(|_| BLIND_STATUS_UNREACHABLE)?;
            egress
                .write_all(&BLIND_EGRESS_MAGIC)
                .and_then(|()| egress.write_all(&view.inner_hello))
                .map_err(|_| BLIND_STATUS_UNREACHABLE)?;
            Ok((egress, meter))
        });
        let status = match &next {
            Ok(_) => BLIND_STATUS_OK,
            Err(status) => *status,
        };
        let mut reply = [0u8; BLIND_INGRESS_REPLY_LEN];
        reply[0] = status;
        reply[1..].copy_from_slice(&ingress_confirm(&view.secret, status, &hello));
        client.write_all(&reply)?;
        let Ok((egress, meter)) = next else {
            return Err(BlindStreamError::IngressRefused(status));
        };

        client.set_read_timeout(self.policy.idle_timeout)?;
        egress.set_read_timeout(self.policy.idle_timeout)?;
        let (client_rd, egress_wr) = (client.try_clone()?, egress.try_clone()?);
        let up_meter = meter.clone();
        let up_link = LinkKey::new(subkey(&view.secret, LABEL_LINK_TO_INGRESS), view.rekey_frames);
        let down_link = LinkKey::new(subkey(&view.secret, LABEL_LINK_TO_CLIENT), view.rekey_frames);
        let up = thread::spawn(move || splice_frames(client_rd, egress_wr, up_meter, Some(up_link), None));
        splice_frames(egress, client, meter, None, Some(down_link));
        let _ = up.join();
        Ok(())
    }
}

/// The second hop: sees the ingress relay and the worker, holds the stream keys, and turns the
/// client's frames into the plain byte stream the worker speaks.
pub struct BlindEgressRelay {
    keypair: Arc<WorkerKeypair>,
    policy: BlindRelayPolicy,
}

impl BlindEgressRelay {
    pub fn new(keypair: WorkerKeypair, policy: BlindRelayPolicy) -> Self {
        Self { keypair: Arc::new(keypair), policy }
    }

    pub fn public_key(&self) -> &WorkerPublicKey {
        &self.keypair.public
    }

    /// Accept ingress relays on `listener` until the handle is stopped or dropped.
    pub fn spawn(self, listener: TcpListener) -> io::Result<BlindRelayHandle> {
        let max = self.policy.max_connections;
        let relay = Arc::new(self);
        spawn_relay(
            listener,
            max,
            Arc::new(move |ingress: TcpStream| {
                let _ = relay.serve(ingress);
            }),
        )
    }

    /// Serve one accepted ingress connection to the end of its stream.
    pub fn serve(&self, mut ingress: TcpStream) -> Result<(), BlindStreamError> {
        let _ = ingress.set_nodelay(true);
        ingress.set_read_timeout(Some(self.policy.handshake_timeout))?;
        let mut hello = vec![0u8; 8 + BLIND_INNER_HELLO_LEN];
        ingress.read_exact(&mut hello)?;
        if hello[..8] != BLIND_EGRESS_MAGIC {
            return Err(BlindStreamError::HandshakeAuth);
        }
        let view = open_inner_hello(&self.keypair, &hello[8..])?;
        ingress.set_read_timeout(self.policy.idle_timeout)?;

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
            None,
        );

        let worker = if self.policy.allows(&view.worker_addr) {
            connect_timeout(&view.worker_addr, self.policy.handshake_timeout).map_err(|_| BLIND_STATUS_UNREACHABLE)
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
        worker.set_read_timeout(self.policy.idle_timeout)?;

        let mut worker_rd = worker.try_clone()?;
        let to_client = thread::spawn(move || {
            let mut buf = vec![0u8; BLIND_DATA_CHUNK];
            loop {
                match worker_rd.read(&mut buf) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => {
                        if down.send(&buf[..n]).is_err() {
                            let _ = worker_rd.shutdown(Shutdown::Both);
                            return;
                        }
                    }
                }
            }
            let _ = down.finish();
        });

        let result = loop {
            match up.recv() {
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
            // A frame that does not verify, or a cut stream: nothing more goes either way.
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

    fn spawn_relays(ingress: BlindIngressRelay, egress: BlindEgressRelay) -> Net {
        let (ingress_pk, egress_pk) = (ingress.public_key().clone(), egress.public_key().clone());
        let egress = egress.spawn(TcpListener::bind("127.0.0.1:0").unwrap()).unwrap();
        let ingress = ingress.spawn(TcpListener::bind("127.0.0.1:0").unwrap()).unwrap();
        Net { ingress, egress, ingress_pk, egress_pk }
    }

    fn pattern(len: usize, salt: u8) -> Vec<u8> {
        (0..len).map(|i| (i as u8).wrapping_mul(31).wrapping_add(salt)).collect()
    }

    #[test]
    fn blind_stream_echoes_through_two_relays_over_loopback_tcp_across_rekeys() {
        let (worker_addr, worker) = spawn_echo_worker();
        let net = spawn_relays(
            BlindIngressRelay::new(generate_worker_keypair(), BlindRelayPolicy::default()),
            BlindEgressRelay::new(generate_worker_keypair(), BlindRelayPolicy::only([worker_addr.to_string()])),
        );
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
        let cfg = BlindStreamConfig { rekey_frames: 4, ..BlindStreamConfig::default() };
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
        let net = spawn_relays(
            BlindIngressRelay::new(generate_worker_keypair(), BlindRelayPolicy::default()),
            BlindEgressRelay::new(generate_worker_keypair(), BlindRelayPolicy::default()),
        );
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
            tx.seal(0, &[i; 100], 0, &mut out).unwrap();
            assert_eq!(out.len(), 100 + BLIND_FRAME_OVERHEAD);
            frames.push(out);
        }
        let open = |rx: &mut FrameKey, frame: &[u8]| {
            let mut header = [0u8; BLIND_FRAME_HEADER_LEN];
            header.copy_from_slice(&frame[..BLIND_FRAME_HEADER_LEN]);
            let mut body = frame[BLIND_FRAME_HEADER_LEN..].to_vec();
            rx.open(&header, &mut body).map(|_| body)
        };
        assert!(open(&mut rx, &frames[0]).unwrap() == [0u8; 100]);
        // Replay of frame 0 and a skip to frame 2 are both out of order.
        assert!(matches!(open(&mut rx, &frames[0]), Err(BlindStreamError::OutOfOrder { want: 1, got: 0 })));
        assert!(matches!(open(&mut rx, &frames[2]), Err(BlindStreamError::OutOfOrder { want: 1, got: 2 })));
        // A flipped ciphertext bit, a flipped flag and a changed length do not authenticate.
        for at in [BLIND_FRAME_HEADER_LEN + 3, 4, 0] {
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
        assert_eq!(hello.wire.len(), BLIND_CLIENT_HELLO_LEN);
        let contains = |hay: &[u8], needle: &[u8]| hay.windows(needle.len()).any(|w| w == needle);
        assert!(!contains(&hello.wire, b"egress.example"));
        assert!(!contains(&hello.wire, b"worker.example"));

        // The ingress relay reads the egress address and the pay session, and holds an inner hello
        // it can neither open nor find the worker in.
        let at_ingress = open_client_hello(&ingress, &hello.wire).unwrap();
        assert_eq!(at_ingress.egress_addr, "egress.example:4001");
        assert_eq!(at_ingress.pay_session, [0xA5; 32]);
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
        let net = spawn_relays(
            BlindIngressRelay::new(generate_worker_keypair(), BlindRelayPolicy::default()).with_meter(meter),
            BlindEgressRelay::new(generate_worker_keypair(), BlindRelayPolicy::only([worker_addr.to_string()])),
        );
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
        let (mldsa_pk, mldsa_sk) = qsag_cred::ml_dsa_keygen_from_seed(
            qsag_cred::MlDsaLevel::MlDsa44,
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

    fn inner_frames(mut wire: &[u8]) -> Vec<&[u8]> {
        let mut frames = Vec::new();
        while !wire.is_empty() {
            assert!(wire.len() >= BLIND_FRAME_OVERHEAD);
            let len = u32::from_le_bytes([wire[0], wire[1], wire[2], wire[3]]) as usize;
            let frame_len = len + BLIND_FRAME_OVERHEAD;
            assert!(wire.len() >= frame_len);
            frames.push(&wire[..frame_len]);
            wire = &wire[frame_len..];
        }
        frames
    }

    #[test]
    fn verified_tunnel_reencrypts_both_links_across_ratchets_and_echoes() {
        let (worker_addr, worker) = spawn_echo_worker();
        let egress_keypair = generate_worker_keypair();
        let egress_public = egress_keypair.public.clone();
        let egress = BlindEgressRelay::new(egress_keypair, BlindRelayPolicy::default())
            .spawn(TcpListener::bind("127.0.0.1:0").unwrap())
            .unwrap();
        let (ie_addr, ie_up, ie_down, ie_join) = spawn_capture(egress.local_addr());

        let ingress_keypair = generate_worker_keypair();
        let ingress_public = ingress_keypair.public.clone();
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
        let ingress_to_egress = &ie_up[8 + BLIND_INNER_HELLO_LEN..];
        let ingress_to_client = &ci_down[BLIND_INGRESS_REPLY_LEN..];
        let egress_to_ingress = &ie_down[..];
        assert!(!client_to_ingress.is_empty() && !ingress_to_egress.is_empty());
        assert!(!ingress_to_client.is_empty() && !egress_to_ingress.is_empty());
        assert_no_shared_frame_substrings(client_to_ingress, ingress_to_egress);
        assert_no_shared_frame_substrings(ingress_to_client, egress_to_ingress);
        for frame in inner_frames(ingress_to_egress) {
            assert!(!client_to_ingress.windows(frame.len()).any(|window| window == frame));
        }
        for frame in inner_frames(egress_to_ingress) {
            assert!(!ingress_to_client.windows(frame.len()).any(|window| window == frame));
        }
    }
}
