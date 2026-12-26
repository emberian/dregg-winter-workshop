// SPDX-License-Identifier: AGPL-3.0-or-later
//! `DRGNET01` unified hybrid post-quantum authenticated streaming transport channel
//! (`X448` + `ML-KEM-768` + `Ed448` + `ChaCha20Poly1305`) over any `Read + Write` stream.

use std::io::{Read, Write};

use chacha20poly1305::aead::{AeadInPlace, KeyInit};
use chacha20poly1305::{ChaCha20Poly1305, Key, Nonce, Tag};
use rand::RngCore;
use dsig_field::keccak::Shake256;
use subtle::ConstantTimeEq;
use zeroize::Zeroize;

use crate::ed448::{Ed448Signature, Ed448SigningKey, Ed448VerifyingKey, SIGNATURE_LEN};
use crate::error::IdError;
use crate::mlkem768::{self, MlKem768DecapsKey, CT_BYTES, EK_BYTES};
use crate::node::{EpochDirectory, NodeDescriptor, OperatorId};
use crate::x448::{X448Public, X448Secret, X448_LEN};

/// Wire protocol version magic (`b"DRGNET01"`).
pub const PROTOCOL_MAGIC: [u8; 8] = *b"DRGNET01";
/// Ed448 RFC 8032 signing context for `DRGNET01` handshake transcripts.
pub const HANDSHAKE_SIGN_CTX: &[u8] = b"DRGNET01";
/// Default maximum frame payload size (`16 MiB`).
pub const DEFAULT_MAX_FRAME_BYTES: usize = 16 * 1024 * 1024;

const AEAD_TAG_LEN: usize = 16;
const NONCE_LEN: usize = 32;
const CONFIRM_TAG_LEN: usize = 32;

const CLIENT_HELLO_BASE_LEN: usize = 8 + X448_LEN + EK_BYTES + NONCE_LEN + 1;
const SERVER_HELLO_LEN: usize =
    NodeDescriptor::WIRE_LEN + X448_LEN + CT_BYTES + NONCE_LEN + SIGNATURE_LEN;

/// Optional client mutual-authentication credentials.
#[derive(Clone, Copy)]
pub struct ClientAuth<'a> {
    pub signing_key: &'a Ed448SigningKey,
    pub descriptor: &'a NodeDescriptor,
}

/// Server verification policy applied by the client during `DRGNET01` handshake.
#[derive(Clone, Copy)]
pub enum ServerPeerPolicy<'a> {
    /// Require the server to present a valid descriptor for `operator_id` (and optional exact `Ed448VerifyingKey`).
    Pinned {
        operator_id: OperatorId,
        ed448_pk: Option<Ed448VerifyingKey>,
    },
    /// Require the server to be registered and bonded (`bonded_dregg > 0`) in `directory`,
    /// optionally pinning a specific `expected_operator`.
    Directory {
        directory: &'a EpochDirectory,
        expected_operator: Option<OperatorId>,
    },
}

/// Client authentication policy enforced by the server in [`accept_server`].
#[derive(Clone, Copy)]
pub enum ClientVerifyPolicy<'a> {
    /// Server-authenticated channel; client identity is optional (if provided, still strictly verified).
    ServerAuthOnly,
    /// Mutual auth: require a specific pinned client `OperatorId` (and optional exact `Ed448VerifyingKey`).
    PinnedClient {
        operator_id: OperatorId,
        ed448_pk: Option<Ed448VerifyingKey>,
    },
    /// Mutual auth: require the client to be registered and bonded (`bonded_dregg > 0`) in `directory`.
    Directory(&'a EpochDirectory),
}

/// Directional traffic keys automatically zeroized on drop.
struct ChannelKeys {
    send_key: [u8; 32],
    recv_key: [u8; 32],
    send_iv: [u8; 12],
    recv_iv: [u8; 12],
}

impl Drop for ChannelKeys {
    fn drop(&mut self) {
        self.send_key.zeroize();
        self.recv_key.zeroize();
        self.send_iv.zeroize();
        self.recv_iv.zeroize();
    }
}

/// Authenticated, encrypted, replay-protected streaming frame channel (`DRGNET01`).
pub struct AuthenticatedChannel<S> {
    stream: S,
    keys: ChannelKeys,
    send_seq: u64,
    recv_seq: u64,
    max_frame_bytes: usize,
    peer_descriptor: Option<NodeDescriptor>,
}

impl<S> AuthenticatedChannel<S> {
    #[inline]
    pub fn set_max_frame_bytes(&mut self, max_bytes: usize) {
        self.max_frame_bytes = max_bytes;
    }

    #[inline]
    pub fn max_frame_bytes(&self) -> usize {
        self.max_frame_bytes
    }

    #[inline]
    pub fn send_seq(&self) -> u64 {
        self.send_seq
    }

    #[inline]
    pub fn recv_seq(&self) -> u64 {
        self.recv_seq
    }

    #[inline]
    pub fn peer_descriptor(&self) -> Option<&NodeDescriptor> {
        self.peer_descriptor.as_ref()
    }

    #[inline]
    pub fn peer_operator_id(&self) -> Option<OperatorId> {
        self.peer_descriptor.as_ref().map(|d| d.operator_id)
    }

    #[inline]
    pub fn stream_ref(&self) -> &S {
        &self.stream
    }

    #[inline]
    pub fn stream_mut(&mut self) -> &mut S {
        &mut self.stream
    }

    /// Consume the channel, zeroizing traffic keys and returning the underlying stream.
    #[inline]
    pub fn into_inner(self) -> S {
        self.stream
    }
}

#[inline]
fn derive_nonce(base_iv: &[u8; 12], seq: u64) -> [u8; 12] {
    let mut nonce = *base_iv;
    let seq_le = seq.to_le_bytes();
    for i in 0..8 {
        nonce[4 + i] ^= seq_le[i];
    }
    nonce
}

#[inline]
fn frame_aad(seq: u64, body_len: u32) -> [u8; 12] {
    let mut aad = [0u8; 12];
    aad[..8].copy_from_slice(&seq.to_le_bytes());
    aad[8..12].copy_from_slice(&body_len.to_le_bytes());
    aad
}

impl<S: Read + Write> AuthenticatedChannel<S> {
    /// Encrypt and transmit a single framed message `(tag, payload)`.
    ///
    /// Enforces `payload.len() <= max_frame_bytes` and strict monotonic sequence counter increment.
    pub fn send_frame(&mut self, tag: u8, payload: &[u8]) -> Result<(), IdError> {
        if payload.len() > self.max_frame_bytes {
            return Err(IdError::FrameTooLarge);
        }
        let body_len_usize = payload.len().checked_add(1).ok_or(IdError::FrameTooLarge)?;
        let body_len = u32::try_from(body_len_usize).map_err(|_| IdError::FrameTooLarge)?;
        let seq = self.send_seq;
        let next_seq = seq.checked_add(1).ok_or(IdError::SequenceOverflow)?;

        // `body_len || ciphertext of (tag || payload) || AEAD tag`, encrypted in place, one write.
        let mut frame = Vec::with_capacity(4 + body_len_usize + AEAD_TAG_LEN);
        frame.extend_from_slice(&body_len.to_le_bytes());
        frame.push(tag);
        frame.extend_from_slice(payload);
        let sealed = ChaCha20Poly1305::new(Key::from_slice(&self.keys.send_key)).encrypt_in_place_detached(
            Nonce::from_slice(&derive_nonce(&self.keys.send_iv, seq)),
            &frame_aad(seq, body_len),
            &mut frame[4..],
        );
        let Ok(aead_tag) = sealed else {
            frame.zeroize();
            return Err(IdError::AuthenticationFailed);
        };
        frame.extend_from_slice(&aead_tag);

        self.send_seq = next_seq;
        self.stream.write_all(&frame)?;
        self.stream.flush()?;
        Ok(())
    }

    /// Receive, authenticate, and decrypt a single framed message `(tag, payload)`.
    ///
    /// Rejects oversized frames before allocation, tampered frames, replayed frames,
    /// and out-of-order frames.
    pub fn recv_frame(&mut self) -> Result<(u8, Vec<u8>), IdError> {
        let mut len_buf = [0u8; 4];
        self.stream.read_exact(&mut len_buf)?;
        let body_len = u32::from_le_bytes(len_buf);
        let body_len_usize = body_len as usize;
        if body_len_usize == 0 || body_len_usize - 1 > self.max_frame_bytes {
            return Err(IdError::FrameTooLarge);
        }

        let seq = self.recv_seq;
        let next_seq = seq.checked_add(1).ok_or(IdError::SequenceOverflow)?;

        let ct_len = body_len_usize
            .checked_add(AEAD_TAG_LEN)
            .ok_or(IdError::FrameTooLarge)?;
        let mut frame = vec![0u8; ct_len];
        self.stream.read_exact(&mut frame)?;
        let (body, aead_tag) = frame.split_at_mut(body_len_usize);
        ChaCha20Poly1305::new(Key::from_slice(&self.keys.recv_key))
            .decrypt_in_place_detached(
                Nonce::from_slice(&derive_nonce(&self.keys.recv_iv, seq)),
                &frame_aad(seq, body_len),
                body,
                Tag::from_slice(aead_tag),
            )
            .map_err(|_| IdError::AuthenticationFailed)?;

        self.recv_seq = next_seq;
        let tag = frame[0];
        frame.truncate(body_len_usize);
        frame.drain(..1);
        Ok((tag, frame))
    }
}

fn client_auth_digest(
    eph_x448_pk: &[u8; X448_LEN],
    mlkem768_ek: &[u8; EK_BYTES],
    client_nonce: &[u8; NONCE_LEN],
    client_desc_bytes: &[u8; NodeDescriptor::WIRE_LEN],
) -> [u8; 64] {
    let mut xof = Shake256::new();
    xof.update(b"DRGNET01/CLI");
    xof.update(&PROTOCOL_MAGIC);
    xof.update(eph_x448_pk);
    xof.update(mlkem768_ek);
    xof.update(client_nonce);
    xof.update(client_desc_bytes);
    let mut out = [0u8; 64];
    xof.finalize_into(&mut out);
    out
}

fn server_handshake_digest(client_hello: &[u8], server_hello_body: &[u8]) -> [u8; 64] {
    let mut xof = Shake256::new();
    xof.update(b"DRGNET01/HS");
    xof.update(client_hello);
    xof.update(server_hello_body);
    let mut out = [0u8; 64];
    xof.finalize_into(&mut out);
    out
}

struct DerivedSchedule {
    c2s_key: [u8; 32],
    s2c_key: [u8; 32],
    c2s_iv: [u8; 12],
    s2c_iv: [u8; 12],
    confirm_tag: [u8; CONFIRM_TAG_LEN],
}

impl Zeroize for DerivedSchedule {
    fn zeroize(&mut self) {
        self.c2s_key.zeroize();
        self.s2c_key.zeroize();
        self.c2s_iv.zeroize();
        self.s2c_iv.zeroize();
        self.confirm_tag.zeroize();
    }
}

impl Drop for DerivedSchedule {
    fn drop(&mut self) {
        self.zeroize();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn temporary_schedule_wipes_both_directions_and_confirmation() {
        assert!(core::mem::needs_drop::<DerivedSchedule>());
        let mut schedule = derive_session_schedule(&[1; X448_LEN], &[2; 32], b"client", b"server");
        schedule.zeroize();
        assert_eq!(schedule.c2s_key, [0; 32]);
        assert_eq!(schedule.s2c_key, [0; 32]);
        assert_eq!(schedule.c2s_iv, [0; 12]);
        assert_eq!(schedule.s2c_iv, [0; 12]);
        assert_eq!(schedule.confirm_tag, [0; CONFIRM_TAG_LEN]);
    }
}

fn derive_session_schedule(
    ss_x448: &[u8; X448_LEN],
    ss_pq: &[u8; 32],
    client_hello: &[u8],
    server_hello_full: &[u8],
) -> DerivedSchedule {
    let mut xof = Shake256::new();
    xof.update(b"DRGNET01/KEYS");
    xof.update(ss_x448);
    xof.update(ss_pq);
    xof.update(client_hello);
    xof.update(server_hello_full);
    let mut material = [0u8; 32 + 32 + 12 + 12 + CONFIRM_TAG_LEN];
    xof.finalize_into(&mut material);

    let mut c2s_key = [0u8; 32];
    let mut s2c_key = [0u8; 32];
    let mut c2s_iv = [0u8; 12];
    let mut s2c_iv = [0u8; 12];
    let mut confirm_tag = [0u8; CONFIRM_TAG_LEN];
    c2s_key.copy_from_slice(&material[0..32]);
    s2c_key.copy_from_slice(&material[32..64]);
    c2s_iv.copy_from_slice(&material[64..76]);
    s2c_iv.copy_from_slice(&material[76..88]);
    confirm_tag.copy_from_slice(&material[88..120]);
    material.zeroize();

    DerivedSchedule {
        c2s_key,
        s2c_key,
        c2s_iv,
        s2c_iv,
        confirm_tag,
    }
}

fn verify_peer_against_directory(
    directory: &EpochDirectory,
    desc: &NodeDescriptor,
    expected_operator: Option<OperatorId>,
) -> Result<(), IdError> {
    if let Some(expected) = expected_operator {
        if desc.operator_id != expected {
            return Err(IdError::PeerMismatch);
        }
    }
    let entry = directory
        .get(&desc.operator_id)
        .ok_or(IdError::PeerMismatch)?;
    if entry.bonded_dregg == 0 {
        return Err(IdError::UnbondedOperator);
    }
    if entry.descriptor != *desc {
        return Err(IdError::PeerMismatch);
    }
    Ok(())
}

/// Core client handshake supporting both pinned and directory-verified server policies
/// and optional mutual client authentication.
pub fn connect_with_policy<S: Read + Write>(
    mut stream: S,
    policy: ServerPeerPolicy<'_>,
    client_auth: Option<ClientAuth<'_>>,
) -> Result<AuthenticatedChannel<S>, IdError> {
    let mut rng = rand::rngs::OsRng;

    let eph_cli_x448_sk = X448Secret::from_rng(&mut rng);
    let eph_cli_x448_pk = eph_cli_x448_sk.public_key();
    let mlkem_dk = MlKem768DecapsKey::from_rng(&mut rng);
    let mut client_nonce = [0u8; NONCE_LEN];
    rng.fill_bytes(&mut client_nonce);

    let mut client_hello = Vec::with_capacity(
        CLIENT_HELLO_BASE_LEN
            + if client_auth.is_some() {
                NodeDescriptor::WIRE_LEN + SIGNATURE_LEN
            } else {
                0
            },
    );
    client_hello.extend_from_slice(&PROTOCOL_MAGIC);
    client_hello.extend_from_slice(eph_cli_x448_pk.as_bytes());
    client_hello.extend_from_slice(mlkem_dk.encapsulation_key());
    client_hello.extend_from_slice(&client_nonce);

    if let Some(auth) = client_auth {
        auth.descriptor.verify_descriptor()?;
        if auth.signing_key.verifying_key() != auth.descriptor.ed448_pk {
            return Err(IdError::HandshakeFailed);
        }
        let desc_bytes = auth.descriptor.to_bytes();
        let digest = client_auth_digest(
            eph_cli_x448_pk.as_bytes(),
            mlkem_dk.encapsulation_key(),
            &client_nonce,
            &desc_bytes,
        );
        let sig = auth.signing_key.sign_ctx(HANDSHAKE_SIGN_CTX, &digest)?;
        client_hello.push(1u8);
        client_hello.extend_from_slice(&desc_bytes);
        client_hello.extend_from_slice(sig.as_bytes());
    } else {
        client_hello.push(0u8);
    }

    stream.write_all(&client_hello)?;
    stream.flush()?;

    // Read SERVER_HELLO.
    let mut srv_hello = vec![0u8; SERVER_HELLO_LEN];
    stream.read_exact(&mut srv_hello)?;

    let mut o = 0usize;
    let mut srv_desc_raw = [0u8; NodeDescriptor::WIRE_LEN];
    srv_desc_raw.copy_from_slice(&srv_hello[o..o + NodeDescriptor::WIRE_LEN]);
    o += NodeDescriptor::WIRE_LEN;

    let mut eph_srv_x448_raw = [0u8; X448_LEN];
    eph_srv_x448_raw.copy_from_slice(&srv_hello[o..o + X448_LEN]);
    o += X448_LEN;

    let mut mlkem_ct = [0u8; CT_BYTES];
    mlkem_ct.copy_from_slice(&srv_hello[o..o + CT_BYTES]);
    o += CT_BYTES;

    let mut _srv_nonce = [0u8; NONCE_LEN];
    _srv_nonce.copy_from_slice(&srv_hello[o..o + NONCE_LEN]);
    o += NONCE_LEN;
    let body_end = o;

    let mut srv_sig_raw = [0u8; SIGNATURE_LEN];
    srv_sig_raw.copy_from_slice(&srv_hello[o..o + SIGNATURE_LEN]);
    let srv_sig = Ed448Signature(srv_sig_raw);

    // 1. Parse and verify server NodeDescriptor.
    let srv_desc = NodeDescriptor::from_bytes(&srv_desc_raw)?;
    srv_desc.verify_descriptor()?;

    // 2. Enforce pinned / directory policy.
    match policy {
        ServerPeerPolicy::Pinned {
            operator_id,
            ed448_pk,
        } => {
            if srv_desc.operator_id != operator_id {
                return Err(IdError::PeerMismatch);
            }
            if let Some(expected_pk) = ed448_pk {
                if srv_desc.ed448_pk != expected_pk {
                    return Err(IdError::PeerMismatch);
                }
            }
        }
        ServerPeerPolicy::Directory {
            directory,
            expected_operator,
        } => {
            verify_peer_against_directory(directory, &srv_desc, expected_operator)?;
        }
    }

    // 3. Verify server Ed448 handshake signature over full transcript.
    let hs_digest = server_handshake_digest(&client_hello, &srv_hello[..body_end]);
    srv_desc
        .ed448_pk
        .verify_ctx_strict(HANDSHAKE_SIGN_CTX, &hs_digest, &srv_sig)?;

    // 4. Compute contributory hybrid shared secrets (X448 + ML-KEM-768).
    let mut ss_x448 = eph_cli_x448_sk.diffie_hellman(&X448Public(eph_srv_x448_raw))?;
    let mut ss_pq = mlkem_dk.decapsulate(&mlkem_ct)?;

    let mut sched = derive_session_schedule(&ss_x448, &ss_pq, &client_hello, &srv_hello);
    ss_x448.zeroize();
    ss_pq.zeroize();

    // 5. Send explicit key confirmation tag to bind client possession of ephemeral secrets.
    stream.write_all(&sched.confirm_tag)?;
    stream.flush()?;
    sched.confirm_tag.zeroize();

    Ok(AuthenticatedChannel {
        stream,
        keys: ChannelKeys {
            send_key: sched.c2s_key,
            recv_key: sched.s2c_key,
            send_iv: sched.c2s_iv,
            recv_iv: sched.s2c_iv,
        },
        send_seq: 0,
        recv_seq: 0,
        max_frame_bytes: DEFAULT_MAX_FRAME_BYTES,
        peer_descriptor: Some(srv_desc),
    })
}

/// Connect to a server pinned by `OperatorId` (and optional exact `Ed448VerifyingKey`).
pub fn connect_pinned<S: Read + Write>(
    stream: S,
    pinned_operator: OperatorId,
    pinned_pk: Option<Ed448VerifyingKey>,
    client_auth: Option<ClientAuth<'_>>,
) -> Result<AuthenticatedChannel<S>, IdError> {
    connect_with_policy(
        stream,
        ServerPeerPolicy::Pinned {
            operator_id: pinned_operator,
            ed448_pk: pinned_pk,
        },
        client_auth,
    )
}

/// Connect to a server authenticated against a verified, bonded [`EpochDirectory`].
pub fn connect_directory<S: Read + Write>(
    stream: S,
    directory: &EpochDirectory,
    expected_operator: Option<OperatorId>,
    client_auth: Option<ClientAuth<'_>>,
) -> Result<AuthenticatedChannel<S>, IdError> {
    connect_with_policy(
        stream,
        ServerPeerPolicy::Directory {
            directory,
            expected_operator,
        },
        client_auth,
    )
}

/// Accept a `DRGNET01` client connection as an authenticated server.
pub fn accept_server<S: Read + Write>(
    mut stream: S,
    server_signing_key: &Ed448SigningKey,
    server_descriptor: &NodeDescriptor,
    client_policy: ClientVerifyPolicy<'_>,
) -> Result<AuthenticatedChannel<S>, IdError> {
    server_descriptor.verify_descriptor()?;
    if server_signing_key.verifying_key() != server_descriptor.ed448_pk {
        return Err(IdError::HandshakeFailed);
    }

    // 1. Read fixed prefix of CLIENT_HELLO.
    let mut base_buf = [0u8; CLIENT_HELLO_BASE_LEN];
    stream.read_exact(&mut base_buf)?;
    if base_buf[..8] != PROTOCOL_MAGIC {
        return Err(IdError::InvalidMagic);
    }

    let mut o = 8usize;
    let mut cli_eph_x448_raw = [0u8; X448_LEN];
    cli_eph_x448_raw.copy_from_slice(&base_buf[o..o + X448_LEN]);
    o += X448_LEN;

    let mut cli_mlkem_ek = [0u8; EK_BYTES];
    cli_mlkem_ek.copy_from_slice(&base_buf[o..o + EK_BYTES]);
    o += EK_BYTES;

    let mut cli_nonce = [0u8; NONCE_LEN];
    cli_nonce.copy_from_slice(&base_buf[o..o + NONCE_LEN]);
    o += NONCE_LEN;

    let has_cli_auth = base_buf[o];
    if has_cli_auth > 1 {
        return Err(IdError::InvalidEncoding);
    }

    mlkem768::validate_ek(&cli_mlkem_ek)?;

    let mut client_hello = Vec::with_capacity(
        CLIENT_HELLO_BASE_LEN
            + if has_cli_auth == 1 {
                NodeDescriptor::WIRE_LEN + SIGNATURE_LEN
            } else {
                0
            },
    );
    client_hello.extend_from_slice(&base_buf);

    let peer_descriptor = if has_cli_auth == 1 {
        let mut auth_tail = [0u8; NodeDescriptor::WIRE_LEN + SIGNATURE_LEN];
        stream.read_exact(&mut auth_tail)?;
        client_hello.extend_from_slice(&auth_tail);

        let mut cli_desc_raw = [0u8; NodeDescriptor::WIRE_LEN];
        cli_desc_raw.copy_from_slice(&auth_tail[..NodeDescriptor::WIRE_LEN]);
        let mut cli_sig_raw = [0u8; SIGNATURE_LEN];
        cli_sig_raw.copy_from_slice(&auth_tail[NodeDescriptor::WIRE_LEN..]);

        let cli_desc = NodeDescriptor::from_bytes(&cli_desc_raw)?;
        cli_desc.verify_descriptor()?;
        let digest = client_auth_digest(&cli_eph_x448_raw, &cli_mlkem_ek, &cli_nonce, &cli_desc_raw);
        cli_desc.ed448_pk.verify_ctx_strict(
            HANDSHAKE_SIGN_CTX,
            &digest,
            &Ed448Signature(cli_sig_raw),
        )?;
        Some(cli_desc)
    } else {
        None
    };

    // Enforce client verification policy.
    match client_policy {
        ClientVerifyPolicy::ServerAuthOnly => {}
        ClientVerifyPolicy::PinnedClient {
            operator_id,
            ed448_pk,
        } => {
            let desc = peer_descriptor.as_ref().ok_or(IdError::PeerMismatch)?;
            if desc.operator_id != operator_id {
                return Err(IdError::PeerMismatch);
            }
            if let Some(expected_pk) = ed448_pk {
                if desc.ed448_pk != expected_pk {
                    return Err(IdError::PeerMismatch);
                }
            }
        }
        ClientVerifyPolicy::Directory(dir) => {
            let desc = peer_descriptor.as_ref().ok_or(IdError::PeerMismatch)?;
            verify_peer_against_directory(dir, desc, None)?;
        }
    }

    // 2. Compute server ephemeral X448 + ML-KEM-768 encapsulation.
    let mut rng = rand::rngs::OsRng;
    let eph_srv_x448_sk = X448Secret::from_rng(&mut rng);
    let eph_srv_x448_pk = eph_srv_x448_sk.public_key();
    let mut ss_x448 = eph_srv_x448_sk.diffie_hellman(&X448Public(cli_eph_x448_raw))?;
    let (mlkem_ct, mut ss_pq) = mlkem768::encapsulate_with_rng(&cli_mlkem_ek, &mut rng)?;

    let mut srv_nonce = [0u8; NONCE_LEN];
    rng.fill_bytes(&mut srv_nonce);

    // 3. Build SERVER_HELLO and sign transcript.
    let srv_desc_bytes = server_descriptor.to_bytes();
    let mut srv_hello = Vec::with_capacity(SERVER_HELLO_LEN);
    srv_hello.extend_from_slice(&srv_desc_bytes);
    srv_hello.extend_from_slice(eph_srv_x448_pk.as_bytes());
    srv_hello.extend_from_slice(&mlkem_ct);
    srv_hello.extend_from_slice(&srv_nonce);

    let hs_digest = server_handshake_digest(&client_hello, &srv_hello);
    let srv_sig = server_signing_key.sign_ctx(HANDSHAKE_SIGN_CTX, &hs_digest)?;
    srv_hello.extend_from_slice(srv_sig.as_bytes());

    stream.write_all(&srv_hello)?;
    stream.flush()?;

    // 4. Derive session keys and verify client confirmation tag.
    let mut sched = derive_session_schedule(&ss_x448, &ss_pq, &client_hello, &srv_hello);
    ss_x448.zeroize();
    ss_pq.zeroize();

    let mut cli_confirm = [0u8; CONFIRM_TAG_LEN];
    stream.read_exact(&mut cli_confirm)?;
    let confirm_ok = bool::from(cli_confirm.ct_eq(&sched.confirm_tag));
    sched.confirm_tag.zeroize();
    cli_confirm.zeroize();
    if !confirm_ok {
        return Err(IdError::AuthenticationFailed);
    }

    Ok(AuthenticatedChannel {
        stream,
        keys: ChannelKeys {
            send_key: sched.s2c_key,
            recv_key: sched.c2s_key,
            send_iv: sched.s2c_iv,
            recv_iv: sched.c2s_iv,
        },
        send_seq: 0,
        recv_seq: 0,
        max_frame_bytes: DEFAULT_MAX_FRAME_BYTES,
        peer_descriptor,
    })
}
