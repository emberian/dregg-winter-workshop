// SPDX-License-Identifier: AGPL-3.0-or-later
//! `DRGCODE1`: zero-retry `k`-of-`n` erasure-coded transport striped across relay-disjoint
//! `DRGHOR03` post-quantum circuits in a single conveyor tick.
//!
//! A payload is split into `k` data shards and extended with `m` parity shards by a systematic
//! Cauchy Reed-Solomon code over `GF(2^8)`. Each of the `n = k + m` shards is sealed with its own
//! `ChaCha20-Poly1305` tag (key derived from `stripe_key = derive_stripe_key(&circuit.worker_key)`
//! and a fresh 128-bit `stripe_id`; AAD binds the shard header, direction and `tick_id`) and rides
//! in one fixed-size [`CellClass`] cell on its own 3-hop circuit. The `3n` relays are pairwise
//! distinct, so one malicious or congested relay touches at most one shard.
//!
//! When a coded reply is needed, [`CodedMultiCircuitConveyor::emit_tick_with_surbs`] packs all `n`
//! return `(SurbEnvelope, cohort_id)` descriptors *in-band* inside the authenticated erasure-coded
//! forward stripe (`DRGSURB1`), so no relay can observe any `reply_key` or link circuits, and the
//! worker reconstructs both the request payload and all `n` return SURBs from any `k` surviving
//! forward shards — surviving independent forward-path and backward-path faults in a single RTT.
//!
//! Every failure a relay can cause becomes an *erasure*: a dropped cell is missing, a cell
//! tampered at `R_1`/`R_2` dies at the next hop's AEAD, and a cell rewritten by the exit `R_3` (or a
//! backward relay) fails the shard tag. Any `k` authentic shards reconstruct the payload, so the
//! receiver completes in the tick the stripe was sent whenever at most `m` circuits fail, with no
//! retry and therefore no retry-timing signal.
//!
//! Payloads larger than one tick's `k * shard_capacity` travel as `DRGSTRM1` streams ([`stream`]):
//! one stripe per consecutive tick, bound together by a keyed whole-stream tag, with the reply's
//! return SURBs for every reply tick carried in-band.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fmt;

use chacha20::cipher::{KeyIvInit, StreamCipher};
use chacha20::ChaCha20;
use chacha20poly1305::{AeadInPlace, ChaCha20Poly1305, KeyInit, Nonce, Tag};
use rand::rngs::OsRng;
use rand::RngCore;

use crate::conveyor::{CellClass, ConveyorError};
use crate::hornet::{
    AffineBackwardPacket, AffineSurbEnvelope, AffineSurbMode, AffineSurbState, BackwardPacket,
    ClientCircuit, CompactForwardPacket, ForwardPacket, SurbEnvelope, SurbState,
    SURB_ENVELOPE_LEN,
};
use dregg_id::node::{EpochDirectory, OperatorId, ROLE_ONION_RELAY};

/// Protocol identifier for coded multi-circuit stripes.
pub const CODED_PROTOCOL_TAG: &[u8] = b"DRGCODE1";
/// Magic prefix for an in-band return-SURB bundle carried inside a [`StripeDirection::ForwardWithSurbs`] stripe.
pub const CODED_SURB_BUNDLE_MAGIC: &[u8; 8] = b"DRGSURB1";
/// Magic prefix for an in-band compact affine-compiled return-SURB bundle carried inside a
/// [`StripeDirection::ForwardWithAffineSurbs`] stripe.
pub const CODED_AFFINE_SURB_BUNDLE_MAGIC: &[u8; 8] = b"DRGAFNS1";
/// Header length of an in-band return-SURB bundle: `magic[8] || reply_tick_id u64 LE || surb_count u8 || reserved[3]`.
pub const CODED_SURB_HEADER_LEN: usize = 20;
/// Header length of an in-band compact affine-SURB bundle:
/// `magic[8] || reply_tick_id u64 LE || surb_count u8 || mode u8 || reserved[2]` (`20 B`).
pub const CODED_AFFINE_SURB_HEADER_LEN: usize = 20;
/// Serialized length of one stateless in-band return-SURB entry: `cohort_id u32 LE || SurbEnvelope[3,892] = 3,896 B`.
pub const CODED_SURB_ENTRY_LEN: usize = 4 + SURB_ENVELOPE_LEN;

/// Serialized length of one compact affine-compiled in-band return-SURB entry (`180 B` 1-MAC /
/// `276 B` 2-MAC; `cohort_id` is encoded inside [`AffineSurbEnvelope`]).
pub const fn coded_affine_surb_entry_len(mode: AffineSurbMode) -> usize {
    mode.envelope_len()
}
/// Shard header: `stripe_id[16] || k u8 || m u8 || index u8 || dir u8 || payload_len u32 LE`.
///
/// On the wire the header is encrypted (QUIC-style header protection) under a key derived from
/// `stripe_key` with the shard's own Poly1305 tag as nonce, so exit relays and the `R_3 -> W` links
/// see no common `stripe_id`, `(k, m)` or `index` across the `n` circuits of one stripe.
pub const SHARD_HEADER_LEN: usize = 24;
/// Poly1305 tag appended to each shard.
pub const SHARD_TAG_LEN: usize = 16;
/// Per-shard framing overhead inside a cell message.
pub const SHARD_OVERHEAD: usize = SHARD_HEADER_LEN + SHARD_TAG_LEN;
/// Largest `n = k + m` (Cauchy evaluation points are distinct bytes).
pub const MAX_SHARDS: usize = 255;

/// Direction byte bound into every shard's AAD so forward, in-band-SURB forward, and reply shards
/// can never be reflected or retyped across roles.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StripeDirection {
    Forward = 0,
    Reply = 1,
    ForwardWithSurbs = 2,
    /// One chunk of a multi-tick `DRGSTRM1` forward stream ([`stream`]).
    StreamForward = 3,
    /// One chunk of a multi-tick `DRGSTRM1` reply stream ([`stream`]).
    StreamReply = 4,
    /// Single-tick forward stripe carrying in-band compact affine-compiled return SURBs (`DRGAFNS1`).
    ForwardWithAffineSurbs = 5,
    /// Single-tick coded reply returned over compact affine-compiled return packets.
    AffineReply = 6,
}

/// Errors produced by `DRGCODE1` coding and coded conveyor construction.
#[derive(Clone, Debug, PartialEq)]
pub enum CodedError {
    InvalidParams { k: usize, m: usize },
    CircuitCountMismatch { have: usize, want: usize },
    NotRelayDisjoint { relay_id: u32 },
    /// A circuit whose relays carry no operator binding: disjointness by relay id alone lets one
    /// operator run every shard's relays under distinct ids.
    UnboundOperator { circuit: usize },
    /// Two relays of the stripe belong to one operator.
    NotOperatorDisjoint { circuit: usize },
    /// The directory refused the stripe's operators: unknown, unbonded, not onion relays, or two
    /// of them in one execution-domain bucket.
    DirectoryDiversity,
    ZeroWorkerKey,
    WorkerKeyMismatch { circuit: usize },
    TickOutsideCircuit { circuit: usize, tick: u64 },
    PayloadTooLarge { have: usize, max: usize },
    InsufficientShards { have: usize, need: usize },
    MalformedSurbBundle,
    /// A `DRGSTRM1` stream request whose shape (chunk count, tick span, reply plan) is unusable.
    StreamShape(&'static str),
    Conveyor(ConveyorError),
}

impl From<ConveyorError> for CodedError {
    fn from(e: ConveyorError) -> Self {
        Self::Conveyor(e)
    }
}

impl fmt::Display for CodedError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for CodedError {}

// ============================================================================
// GF(2^8) Arithmetic (x^8 + x^4 + x^3 + x^2 + 1) & Systematic Cauchy Reed-Solomon
// ============================================================================

const fn build_gf_tables() -> ([u8; 512], [u8; 256]) {
    let mut exp = [0u8; 512];
    let mut log = [0u8; 256];
    let mut x: u16 = 1;
    let mut i = 0;
    while i < 255 {
        exp[i] = x as u8;
        log[x as usize] = i as u8;
        x <<= 1;
        if x & 0x100 != 0 {
            x ^= 0x11d;
        }
        i += 1;
    }
    let mut j = 255;
    while j < 512 {
        exp[j] = exp[j - 255];
        j += 1;
    }
    (exp, log)
}

const GF_TABLES: ([u8; 512], [u8; 256]) = build_gf_tables();
static GF_EXP: [u8; 512] = GF_TABLES.0;
static GF_LOG: [u8; 256] = GF_TABLES.1;

#[inline]
fn gf_mul(a: u8, b: u8) -> u8 {
    if a == 0 || b == 0 {
        0
    } else {
        GF_EXP[GF_LOG[a as usize] as usize + GF_LOG[b as usize] as usize]
    }
}

#[inline]
fn gf_inv(a: u8) -> u8 {
    debug_assert!(a != 0);
    GF_EXP[255 - GF_LOG[a as usize] as usize]
}

#[inline(always)]
fn gf_xtime_32(v: &mut [u8; 32]) {
    for x in v.iter_mut() {
        let mask = ((*x as i8) >> 7) as u8;
        *x = (*x << 1) ^ (mask & 0x1d);
    }
}

/// `dst ^= c * src` over `GF(2^8)` (poly `0x11d`).
///
/// Pure safe Rust, constant-time in plaintext bytes `src` (no secret-indexed table lookups),
/// using Horner's rule over dual 32-byte lanes so LLVM emits AVX2/NEON vector shifts & XORs.
fn gf_mul_acc(dst: &mut [u8], src: &[u8], c: u8) {
    debug_assert_eq!(dst.len(), src.len());
    match c {
        0 => {}
        1 => {
            for (d, &s) in dst.iter_mut().zip(src) {
                *d ^= s;
            }
        }
        _ => {
            let hi_bit = 7 - c.leading_zeros() as usize;
            let mut d_chunks = dst.chunks_exact_mut(64);
            let mut s_chunks = src.chunks_exact(64);
            for (dc, sc) in (&mut d_chunks).zip(&mut s_chunks) {
                let mut s0 = [0u8; 32];
                let mut s1 = [0u8; 32];
                s0.copy_from_slice(&sc[..32]);
                s1.copy_from_slice(&sc[32..64]);
                let mut p0 = s0;
                let mut p1 = s1;
                for bit in (0..hi_bit).rev() {
                    gf_xtime_32(&mut p0);
                    gf_xtime_32(&mut p1);
                    if ((c >> bit) & 1) != 0 {
                        for i in 0..32 {
                            p0[i] ^= s0[i];
                            p1[i] ^= s1[i];
                        }
                    }
                }
                for i in 0..32 {
                    dc[i] ^= p0[i];
                    dc[32 + i] ^= p1[i];
                }
            }
            let d_rem = d_chunks.into_remainder();
            let s_rem = s_chunks.remainder();
            let mut d32 = d_rem.chunks_exact_mut(32);
            let mut s32 = s_rem.chunks_exact(32);
            for (dc, sc) in (&mut d32).zip(&mut s32) {
                let mut s0 = [0u8; 32];
                s0.copy_from_slice(sc);
                let mut p0 = s0;
                for bit in (0..hi_bit).rev() {
                    gf_xtime_32(&mut p0);
                    if ((c >> bit) & 1) != 0 {
                        for i in 0..32 {
                            p0[i] ^= s0[i];
                        }
                    }
                }
                for i in 0..32 {
                    dc[i] ^= p0[i];
                }
            }
            for (d, &s) in d32.into_remainder().iter_mut().zip(s32.remainder()) {
                let mut p = s;
                for bit in (0..hi_bit).rev() {
                    let mask = ((p as i8) >> 7) as u8;
                    p = (p << 1) ^ (mask & 0x1d);
                    if ((c >> bit) & 1) != 0 {
                        p ^= s;
                    }
                }
                *d ^= p;
            }
        }
    }
}

/// `(k, m)` systematic Cauchy Reed-Solomon parameters (`1 <= k`, `k + m <= 255`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CodeParams {
    k: usize,
    m: usize,
}

impl CodeParams {
    pub fn new(k: usize, m: usize) -> Result<Self, CodedError> {
        if k == 0 || k + m > MAX_SHARDS {
            return Err(CodedError::InvalidParams { k, m });
        }
        Ok(Self { k, m })
    }

    pub fn k(self) -> usize {
        self.k
    }

    pub fn m(self) -> usize {
        self.m
    }

    pub fn n(self) -> usize {
        self.k + self.m
    }

    /// Generator row of shard `index`: unit vector for data shards, Cauchy row
    /// `1 / (index XOR j)` for parity shards. Evaluation points `{0..k}` and `{k..n}` are disjoint,
    /// so every `k x k` submatrix of the stacked `[I; C]` generator is invertible.
    fn generator_row(self, index: usize, row: &mut [u8]) {
        if index < self.k {
            row.fill(0);
            row[index] = 1;
        } else {
            for (j, r) in row.iter_mut().enumerate() {
                *r = gf_inv(index as u8 ^ j as u8);
            }
        }
    }
}

/// Split `data` (zero-padded to `k * shard_len`) into `n` shards of `shard_len` bytes.
pub fn rs_encode(
    params: CodeParams,
    data: &[u8],
    shard_len: usize,
) -> Result<Vec<Vec<u8>>, CodedError> {
    let max = params.k * shard_len;
    if data.len() > max {
        return Err(CodedError::PayloadTooLarge {
            have: data.len(),
            max,
        });
    }
    let mut shards = vec![vec![0u8; shard_len]; params.n()];
    for (j, shard) in shards.iter_mut().take(params.k).enumerate() {
        let lo = (j * shard_len).min(data.len());
        let hi = ((j + 1) * shard_len).min(data.len());
        shard[..hi - lo].copy_from_slice(&data[lo..hi]);
    }
    let (data_shards, parity_shards) = shards.split_at_mut(params.k);
    let mut row = vec![0u8; params.k];
    for (i, parity) in parity_shards.iter_mut().enumerate() {
        params.generator_row(params.k + i, &mut row);
        for (j, d) in data_shards.iter().enumerate() {
            gf_mul_acc(parity, d, row[j]);
        }
    }
    Ok(shards)
}

/// Reconstruct the `k * shard_len` data bytes from any `k` shards with distinct indices.
pub fn rs_reconstruct(
    params: CodeParams,
    shards: &[(usize, &[u8])],
    shard_len: usize,
) -> Result<Vec<u8>, CodedError> {
    let k = params.k;
    let mut picked: Vec<(usize, &[u8])> = Vec::with_capacity(k);
    let mut seen = BTreeSet::new();
    for &(idx, s) in shards {
        if idx < params.n() && s.len() == shard_len && seen.insert(idx) {
            picked.push((idx, s));
        }
    }
    if picked.len() < k {
        return Err(CodedError::InsufficientShards {
            have: picked.len(),
            need: k,
        });
    }
    // Prefer data shards: each one present is a straight copy.
    picked.sort_by_key(|&(idx, _)| idx);
    picked.truncate(k);

    let mut out = vec![0u8; k * shard_len];
    if picked.iter().enumerate().all(|(j, &(idx, _))| idx == j) {
        for (j, &(_, s)) in picked.iter().enumerate() {
            out[j * shard_len..(j + 1) * shard_len].copy_from_slice(s);
        }
        return Ok(out);
    }

    // Gauss-Jordan inverse of the k x k submatrix of received generator rows.
    let mut a = vec![0u8; k * k];
    for (r, &(idx, _)) in picked.iter().enumerate() {
        params.generator_row(idx, &mut a[r * k..(r + 1) * k]);
    }
    let inv = dsig_field::field::invert_square_matrix(
        k,
        &mut a,
        0u8,
        1u8,
        gf_mul,
        |x, f, y| x ^ gf_mul(f, y),
        gf_inv,
    )
    .expect("every k x k submatrix of a systematic Cauchy generator is invertible");
    for j in 0..k {
        let dst = &mut out[j * shard_len..(j + 1) * shard_len];
        for (t, &(_, s)) in picked.iter().enumerate() {
            gf_mul_acc(dst, s, inv[j * k + t]);
        }
    }
    Ok(out)
}

// ============================================================================
// Authenticated Shard Framing
// ============================================================================

fn shard_key(stripe_key: &[u8; 32], stripe_id: &[u8; 16]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_keyed(stripe_key);
    h.update(b"DRGCODE1/SHARD_KEY");
    h.update(stripe_id);
    *h.finalize().as_bytes()
}

fn shard_aad(header: &[u8; SHARD_HEADER_LEN], tick_id: u64) -> [u8; SHARD_HEADER_LEN + 8] {
    let mut aad = [0u8; SHARD_HEADER_LEN + 8];
    aad[..SHARD_HEADER_LEN].copy_from_slice(header);
    aad[SHARD_HEADER_LEN..].copy_from_slice(&tick_id.to_le_bytes());
    aad
}

fn header_protection_key(stripe_key: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_keyed(stripe_key);
    h.update(b"DRGCODE1/HEADER_PROTECTION");
    *h.finalize().as_bytes()
}

/// XOR the header-protection keystream for a shard whose Poly1305 tag is `tag` into `header`.
fn xor_header_protection(hp_key: &[u8; 32], tag: &[u8], header: &mut [u8]) {
    let mut nonce = [0u8; 12];
    nonce.copy_from_slice(&tag[..12]);
    ChaCha20::new(hp_key.into(), (&nonce).into()).apply_keystream(header);
}

fn shard_nonce(index: u8) -> [u8; 12] {
    let mut n = [0u8; 12];
    n[0] = index;
    n
}

/// Encode `payload` into `n` fixed-width sealed shard messages (`SHARD_OVERHEAD + max_shard_len`
/// bytes each, padded to full width before AEAD encryption so exit relays learn 0 bits of
/// `payload.len()` and cannot link circuits by shard size) for `tick_id` under a fresh random `stripe_id`.
pub fn seal_stripe(
    stripe_key: &[u8; 32],
    dir: StripeDirection,
    tick_id: u64,
    params: CodeParams,
    max_shard_len: usize,
    payload: &[u8],
) -> Result<Vec<Vec<u8>>, CodedError> {
    let max = params.k * max_shard_len;
    if payload.len() > max || payload.len() > u32::MAX as usize {
        return Err(CodedError::PayloadTooLarge {
            have: payload.len(),
            max,
        });
    }
    // Always pad every shard to the full fixed class width `max_shard_len` so neither payload
    // length nor cross-circuit stripe correlation leaks via plaintext shard sizes at exit relays.
    let shard_len = max_shard_len.max(1);
    let mut stripe_id = [0u8; 16];
    OsRng.fill_bytes(&mut stripe_id);
    let mut s_key = shard_key(stripe_key, &stripe_id);
    let cipher = ChaCha20Poly1305::new((&s_key).into());
    zeroize::Zeroize::zeroize(&mut s_key);

    // Pre-allocate final framed shard messages directly so RS parity and AEAD run in place with
    // zero intermediate shard Vec allocations or copies.
    let mut out: Vec<Vec<u8>> = (0..params.n())
        .map(|_| vec![0u8; SHARD_OVERHEAD + shard_len])
        .collect();
    for (j, msg) in out.iter_mut().take(params.k).enumerate() {
        let lo = (j * shard_len).min(payload.len());
        let hi = ((j + 1) * shard_len).min(payload.len());
        msg[SHARD_HEADER_LEN..SHARD_HEADER_LEN + (hi - lo)].copy_from_slice(&payload[lo..hi]);
    }
    let (data_msgs, parity_msgs) = out.split_at_mut(params.k);
    let mut row = vec![0u8; params.k];
    for (i, parity_msg) in parity_msgs.iter_mut().enumerate() {
        params.generator_row(params.k + i, &mut row);
        let p_body = &mut parity_msg[SHARD_HEADER_LEN..SHARD_HEADER_LEN + shard_len];
        for (j, d_msg) in data_msgs.iter().enumerate() {
            let d_body = &d_msg[SHARD_HEADER_LEN..SHARD_HEADER_LEN + shard_len];
            gf_mul_acc(p_body, d_body, row[j]);
        }
    }

    let payload_len_le = (payload.len() as u32).to_le_bytes();
    let hp_key = zeroize::Zeroizing::new(header_protection_key(stripe_key));
    for (index, msg) in out.iter_mut().enumerate() {
        let mut header = [0u8; SHARD_HEADER_LEN];
        header[..16].copy_from_slice(&stripe_id);
        header[16] = params.k as u8;
        header[17] = params.m as u8;
        header[18] = index as u8;
        header[19] = dir as u8;
        header[20..24].copy_from_slice(&payload_len_le);
        msg[..SHARD_HEADER_LEN].copy_from_slice(&header);
        let body = &mut msg[SHARD_HEADER_LEN..SHARD_HEADER_LEN + shard_len];
        let tag = cipher
            .encrypt_in_place_detached(
                Nonce::from_slice(&shard_nonce(index as u8)),
                &shard_aad(&header, tick_id),
                body,
            )
            .map_err(|_| CodedError::Conveyor(ConveyorError::BadCellFormat("shard seal failed")))?;
        msg[SHARD_HEADER_LEN + shard_len..].copy_from_slice(tag.as_slice());
        xor_header_protection(&hp_key, tag.as_slice(), &mut msg[..SHARD_HEADER_LEN]);
    }
    Ok(out)
}

/// Derive the `DRGCODE1` `stripe_key` from an end-to-end client<->worker shared `worker_key`
/// ([`ClientCircuit::worker_key`]). Both the client (automatically inside
/// [`CodedMultiCircuitConveyor::from_circuits`]) and the receiving worker call this helper; relays
/// never hold `worker_key`, so they can neither read shards nor forge authentic ones.
pub fn derive_stripe_key(worker_key: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_keyed(worker_key);
    h.update(b"DRGCODE1/STRIPE_KEY/v1");
    *h.finalize().as_bytes()
}

fn is_all_zero_key(key: &[u8; 32]) -> bool {
    let mut acc = 0u8;
    for &b in key {
        acc |= b;
    }
    acc == 0
}

fn keys_equal_ct(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

/// A reconstructed stripe plus how many shards authenticated and how many were rejected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenedStripe {
    pub payload: Vec<u8>,
    pub authentic: usize,
    pub rejected: usize,
}

/// A reconstructed forward stripe carrying in-band return `SURB-AHDR` envelopes (not `Clone`: its
/// SURBs are single-use and are consumed by [`Self::seal_reply`]).
#[derive(Debug, PartialEq, Eq)]
pub struct OpenedStripeWithSurbs {
    pub payload: Vec<u8>,
    /// Return `(SurbEnvelope, cohort_id)` pairs unpacked in-band (`len == params.n()`).
    pub surbs: Vec<(SurbEnvelope, u32)>,
    /// Tick identifier for which the embedded return SURBs were constructed.
    pub reply_tick_id: u64,
    /// Coding parameters `(k, m)` of the forward stripe.
    pub params: CodeParams,
    pub authentic: usize,
    pub rejected: usize,
}

impl Drop for OpenedStripeWithSurbs {
    fn drop(&mut self) {
        for (env, _) in &mut self.surbs {
            zeroize::Zeroize::zeroize(&mut env.reply_key);
        }
    }
}

impl OpenedStripeWithSurbs {
    /// Seal a coded reply using the in-band return SURBs and the same `(k, m)` parameters as the
    /// forward stripe. Consumes the opened stripe: its SURBs seal exactly one reply.
    pub fn seal_reply(
        self,
        class: CellClass,
        stripe_key: &[u8; 32],
        payload: &[u8],
    ) -> Result<Vec<BackwardPacket>, CodedError> {
        let params = self.params;
        self.seal_reply_with_params(class, stripe_key, params, payload)
    }

    /// Seal a coded reply using the in-band return SURBs with caller-chosen `reply_params`
    /// (`reply_params.n()` must equal `self.surbs.len()`).
    pub fn seal_reply_with_params(
        mut self,
        class: CellClass,
        stripe_key: &[u8; 32],
        reply_params: CodeParams,
        payload: &[u8],
    ) -> Result<Vec<BackwardPacket>, CodedError> {
        let surbs = std::mem::take(&mut self.surbs);
        seal_coded_reply(class, stripe_key, self.reply_tick_id, reply_params, surbs, payload)
    }
}

struct StripeGroup {
    params: CodeParams,
    shard_len: usize,
    payload_len: usize,
    shards: BTreeMap<usize, Vec<u8>>,
}

fn open_stripe_with_params<'a>(
    stripe_key: &[u8; 32],
    dir: StripeDirection,
    tick_id: u64,
    msgs: impl IntoIterator<Item = &'a [u8]>,
) -> Result<(OpenedStripe, CodeParams), CodedError> {
    let mut groups: BTreeMap<[u8; 16], StripeGroup> = BTreeMap::new();
    let mut authentic = 0usize;
    let mut rejected = 0usize;
    let mut best_have = 0usize;
    let mut best_need = 1usize;
    // Reuse a single scratch buffer and cache the active stripe's ChaCha20Poly1305 cipher so
    // forged shard floods perform zero heap allocations and honest shards hash stripe_id once.
    let mut scratch_body: Vec<u8> = Vec::new();
    let mut cached_cipher: Option<([u8; 16], ChaCha20Poly1305)> = None;
    let hp_key = zeroize::Zeroizing::new(header_protection_key(stripe_key));

    for msg in msgs {
        let Some(shard_len) = msg.len().checked_sub(SHARD_OVERHEAD).filter(|&l| l > 0) else {
            rejected += 1;
            continue;
        };
        let mut header = [0u8; SHARD_HEADER_LEN];
        header.copy_from_slice(&msg[..SHARD_HEADER_LEN]);
        xor_header_protection(&hp_key, &msg[SHARD_HEADER_LEN + shard_len..], &mut header);
        let mut stripe_id = [0u8; 16];
        stripe_id.copy_from_slice(&header[..16]);
        let (k, m, index) = (
            header[16] as usize,
            header[17] as usize,
            header[18] as usize,
        );
        let payload_len =
            u32::from_le_bytes([header[20], header[21], header[22], header[23]]) as usize;
        let Ok(params) = CodeParams::new(k, m) else {
            rejected += 1;
            continue;
        };
        if header[19] != dir as u8 || index >= params.n() || payload_len > k * shard_len {
            rejected += 1;
            continue;
        }
        scratch_body.clear();
        scratch_body.extend_from_slice(&msg[SHARD_HEADER_LEN..SHARD_HEADER_LEN + shard_len]);
        let tag = Tag::from_slice(&msg[SHARD_HEADER_LEN + shard_len..]);
        let cipher = match &cached_cipher {
            Some((cid, c)) if *cid == stripe_id => c,
            _ => {
                let mut sk = shard_key(stripe_key, &stripe_id);
                let c = ChaCha20Poly1305::new((&sk).into());
                zeroize::Zeroize::zeroize(&mut sk);
                cached_cipher = Some((stripe_id, c));
                &cached_cipher.as_ref().unwrap().1
            }
        };
        if cipher
            .decrypt_in_place_detached(
                Nonce::from_slice(&shard_nonce(index as u8)),
                &shard_aad(&header, tick_id),
                &mut scratch_body,
                tag,
            )
            .is_err()
        {
            rejected += 1;
            continue;
        }
        authentic += 1;

        let group = groups.entry(stripe_id).or_insert_with(|| StripeGroup {
            params,
            shard_len,
            payload_len,
            shards: BTreeMap::new(),
        });
        // All shards of one stripe are sealed together; a mismatch can only be a sender defect.
        if group.params != params
            || group.shard_len != shard_len
            || group.payload_len != payload_len
        {
            rejected += 1;
            continue;
        }
        group
            .shards
            .entry(index)
            .or_insert_with(|| scratch_body.clone());
        if group.shards.len() >= group.params.k {
            let shards: Vec<(usize, &[u8])> = group
                .shards
                .iter()
                .map(|(&i, s)| (i, s.as_slice()))
                .collect();
            let mut payload = rs_reconstruct(group.params, &shards, group.shard_len)?;
            payload.truncate(group.payload_len);
            return Ok((
                OpenedStripe {
                    payload,
                    authentic,
                    rejected,
                },
                group.params,
            ));
        }
        if group.shards.len() > best_have {
            best_have = group.shards.len();
            best_need = group.params.k;
        }
    }
    Err(CodedError::InsufficientShards {
        have: best_have,
        need: best_need,
    })
}

/// Authenticate every shard message for `(dir, tick_id)`, treat each failure as an erasure, and
/// reconstruct the first stripe that collects `k` authentic shards.
pub fn open_stripe<'a>(
    stripe_key: &[u8; 32],
    dir: StripeDirection,
    tick_id: u64,
    msgs: impl IntoIterator<Item = &'a [u8]>,
) -> Result<OpenedStripe, CodedError> {
    open_stripe_with_params(stripe_key, dir, tick_id, msgs).map(|(opened, _)| opened)
}

// ============================================================================
// Coded Multi-Circuit Conveyor
// ============================================================================

/// Client-side `k`-of-`n` coded striping over `n = k + m` relay-disjoint 3-hop circuits.
///
/// `stripe_key` is derived from the end-to-end client<->worker shared key stored in
/// [`ClientCircuit::worker_key`] via [`derive_stripe_key`]; relays never hold `worker_key`, so
/// they can neither read shards nor forge authentic ones.
pub struct CodedMultiCircuitConveyor {
    circuits: Vec<ClientCircuit>,
    params: CodeParams,
    class: CellClass,
    stripe_key: [u8; 32],
}

impl Drop for CodedMultiCircuitConveyor {
    fn drop(&mut self) {
        zeroize::Zeroize::zeroize(&mut self.stripe_key);
    }
}

impl CodedMultiCircuitConveyor {
    /// Construct from `params.n()` relay- and operator-disjoint circuits (every relay operator-bound,
    /// no operator twice across the stripe) that already share a non-zero
    /// end-to-end client<->worker [`ClientCircuit::worker_key`]. Derives `stripe_key` directly via
    /// [`derive_stripe_key`].
    pub fn from_circuits(
        circuits: Vec<ClientCircuit>,
        params: CodeParams,
        class: CellClass,
    ) -> Result<Self, CodedError> {
        if circuits.len() != params.n() {
            return Err(CodedError::CircuitCountMismatch {
                have: circuits.len(),
                want: params.n(),
            });
        }
        let mut seen = BTreeSet::new();
        let mut seen_ops = BTreeSet::new();
        for (i, c) in circuits.iter().enumerate() {
            for &id in &c.relay_ids {
                if !seen.insert(id) {
                    return Err(CodedError::NotRelayDisjoint { relay_id: id });
                }
            }
            for op in &c.relay_operators {
                if *op == OperatorId([0u8; 32]) {
                    return Err(CodedError::UnboundOperator { circuit: i });
                }
                if !seen_ops.insert(op.0) {
                    return Err(CodedError::NotOperatorDisjoint { circuit: i });
                }
            }
        }
        let base_worker_key = circuits[0].worker_key;
        if is_all_zero_key(&base_worker_key) {
            return Err(CodedError::ZeroWorkerKey);
        }
        for (i, c) in circuits.iter().enumerate().skip(1) {
            if !keys_equal_ct(&c.worker_key, &base_worker_key) {
                return Err(CodedError::WorkerKeyMismatch { circuit: i });
            }
        }
        let stripe_key = derive_stripe_key(&base_worker_key);
        Ok(Self {
            circuits,
            params,
            class,
            stripe_key,
        })
    }

    /// As [`Self::from_circuits`], and every one of the stripe's `3n` relays must be a bonded onion
    /// relay of `directory` in an execution-domain bucket of its own, so one operator, provider or
    /// enclave domain cannot hold more than one hop of the whole stripe.
    pub fn from_circuits_in_directory(
        circuits: Vec<ClientCircuit>,
        params: CodeParams,
        class: CellClass,
        directory: &EpochDirectory,
    ) -> Result<Self, CodedError> {
        let ops: Vec<OperatorId> = circuits.iter().flat_map(|c| c.relay_operators).collect();
        let conveyor = Self::from_circuits(circuits, params, class)?;
        directory
            .verify_cohort_diversity(&ops, ROLE_ONION_RELAY, ops.len(), 1, 1)
            .map_err(|_| CodedError::DirectoryDiversity)?;
        Ok(conveyor)
    }

    /// Convenience constructor that binds an end-to-end client<->worker `worker_key` onto all
    /// `params.n()` relay-disjoint circuits and delegates to [`Self::from_circuits`].
    pub fn new(
        mut circuits: Vec<ClientCircuit>,
        params: CodeParams,
        class: CellClass,
        worker_key: [u8; 32],
    ) -> Result<Self, CodedError> {
        for c in &mut circuits {
            c.worker_key = worker_key;
        }
        Self::from_circuits(circuits, params, class)
    }

    /// Largest shard body that fits one full fixed-width forward cell of `class`
    /// (`payload_bytes - SHARD_OVERHEAD`; zero plaintext cell framing header).
    pub const fn shard_capacity(class: CellClass) -> usize {
        class.payload_bytes() - SHARD_OVERHEAD
    }

    /// Largest shard body that fits one full fixed-width `SURB-AHDR` reply cell of `class`
    /// (`reply_plaintext_bytes - SHARD_OVERHEAD`).
    pub const fn reply_shard_capacity(class: CellClass) -> usize {
        class.reply_plaintext_bytes() - SHARD_OVERHEAD
    }

    /// Total in-band overhead of packing `n` return `(SurbEnvelope, cohort_id)` descriptors inside
    /// a [`Self::emit_tick_with_surbs`] forward stripe.
    pub const fn surb_bundle_overhead(n: usize) -> usize {
        CODED_SURB_HEADER_LEN + n * CODED_SURB_ENTRY_LEN
    }

    /// Total in-band overhead of packing `n` compact [`AffineSurbEnvelope`] tickets inside a
    /// [`Self::emit_tick_with_affine_surbs`] forward stripe (`20 + n * 180 B` 1-MAC / `20 + n * 276 B` 2-MAC).
    pub const fn affine_surb_bundle_overhead(mode: AffineSurbMode, n: usize) -> usize {
        CODED_AFFINE_SURB_HEADER_LEN + n * coded_affine_surb_entry_len(mode)
    }

    /// Smallest `k` whose stripe carries `payload_bytes` in one tick of `class` forward cells.
    pub const fn data_shards_for(class: CellClass, payload_bytes: usize) -> usize {
        let k = payload_bytes.div_ceil(Self::shard_capacity(class));
        if k == 0 {
            1
        } else {
            k
        }
    }

    /// Smallest `k` whose `(k, m)` stripe carries `payload_bytes` **plus** all `n = k + m` in-band
    /// return `SURB-AHDR` envelopes in one tick of `class` forward cells.
    pub const fn data_shards_for_with_surbs(
        class: CellClass,
        payload_bytes: usize,
        m: usize,
    ) -> usize {
        let net = Self::shard_capacity(class) - CODED_SURB_ENTRY_LEN;
        let needed = payload_bytes + CODED_SURB_HEADER_LEN + m * CODED_SURB_ENTRY_LEN;
        let k = needed.div_ceil(net);
        if k == 0 {
            1
        } else {
            k
        }
    }

    /// Smallest `k` whose `(k, m)` stripe carries `payload_bytes` **plus** all `n = k + m` in-band
    /// compact affine-compiled [`AffineSurbEnvelope`] return tickets in one tick of `class` cells.
    ///
    /// For a `37,120 B` `StreamReinsPIRe` query on [`CellClass::Small4KiB`] with `m = 3`:
    /// - `SingleMac` (`180 B`): `k = 10` (`10 + 3 = 13` shards, vs `306 > 255` impossible for stateless `3,896 B`)
    /// - `DualMac` (`276 B`): `k = 11` (`11 + 3 = 14` shards, full 128-bit integrity)
    pub const fn data_shards_for_with_affine_surbs(
        class: CellClass,
        mode: AffineSurbMode,
        payload_bytes: usize,
        m: usize,
    ) -> usize {
        let entry = coded_affine_surb_entry_len(mode);
        let net = Self::shard_capacity(class) - entry;
        let needed = payload_bytes + CODED_AFFINE_SURB_HEADER_LEN + m * entry;
        let k = needed.div_ceil(net);
        if k == 0 {
            1
        } else {
            k
        }
    }

    pub fn params(&self) -> CodeParams {
        self.params
    }

    pub fn class(&self) -> CellClass {
        self.class
    }

    pub fn circuits(&self) -> &[ClientCircuit] {
        &self.circuits
    }

    /// Derived `DRGCODE1` stripe key (`derive_stripe_key(&circuit.worker_key)`).
    pub fn stripe_key(&self) -> &[u8; 32] {
        &self.stripe_key
    }

    /// Largest forward payload deliverable in one tick without in-band SURBs.
    pub fn max_payload(&self) -> usize {
        self.params.k * Self::shard_capacity(self.class)
    }

    /// Largest forward payload deliverable in one tick together with all `n` in-band return SURBs.
    pub fn max_payload_with_surbs(&self) -> usize {
        self.max_payload()
            .saturating_sub(Self::surb_bundle_overhead(self.params.n()))
    }

    /// Largest forward payload deliverable in one tick together with all `n` in-band compact
    /// affine-compiled return SURBs.
    pub fn max_payload_with_affine_surbs(&self, mode: AffineSurbMode) -> usize {
        self.max_payload()
            .saturating_sub(Self::affine_surb_bundle_overhead(mode, self.params.n()))
    }

    /// Largest reply payload deliverable in one tick.
    pub fn max_reply_payload(&self) -> usize {
        self.params.k * Self::reply_shard_capacity(self.class)
    }

    fn check_tick(&self, tick_id: u64) -> Result<(), CodedError> {
        for (i, c) in self.circuits.iter().enumerate() {
            if tick_id < c.t_start as u64 || tick_id >= c.t_end as u64 {
                return Err(CodedError::TickOutsideCircuit {
                    circuit: i,
                    tick: tick_id,
                });
            }
        }
        Ok(())
    }

    /// Encode `payload` and emit exactly one fixed-size forward cell on every circuit, all for
    /// `tick_id`. Packet `i` belongs to `circuits()[i]`.
    pub fn emit_tick(
        &self,
        tick_id: u64,
        payload: &[u8],
    ) -> Result<Vec<ForwardPacket>, CodedError> {
        self.check_tick(tick_id)?;
        let shard_msgs = seal_stripe(
            &self.stripe_key,
            StripeDirection::Forward,
            tick_id,
            self.params,
            Self::shard_capacity(self.class),
            payload,
        )?;
        shard_msgs
            .iter()
            .zip(&self.circuits)
            .map(|(msg, circuit)| Ok(circuit.build_forward(tick_id, msg)))
            .collect()
    }

    /// Build `n` return `SURB-AHDR` envelopes for `reply_tick_id`, pack them *in-band* with
    /// `payload` inside one erasure-coded [`StripeDirection::ForwardWithSurbs`] stripe, and emit
    /// one fixed-size forward cell on every circuit for `tick_id`.
    ///
    /// Any `k` surviving forward shards reconstruct both `payload` and all `n` return SURBs at the
    /// worker ([`open_coded_cells_with_surbs`]), so callers never pass SURBs out-of-band and the
    /// return path retains full `m`-erasure resilience independent of forward-path faults.
    pub fn emit_tick_with_surbs(
        &self,
        tick_id: u64,
        reply_tick_id: u64,
        payload: &[u8],
    ) -> Result<(Vec<ForwardPacket>, Vec<SurbState>), CodedError> {
        self.check_tick(tick_id)?;
        self.check_tick(reply_tick_id)?;
        let max = self.max_payload_with_surbs();
        if payload.len() > max {
            return Err(CodedError::PayloadTooLarge {
                have: payload.len(),
                max,
            });
        }
        let (mut envelopes, states) = self.build_surbs(reply_tick_id);
        let n = self.params.n();
        let mut bundle = Vec::with_capacity(Self::surb_bundle_overhead(n) + payload.len());
        bundle.extend_from_slice(CODED_SURB_BUNDLE_MAGIC);
        bundle.extend_from_slice(&reply_tick_id.to_le_bytes());
        bundle.push(n as u8);
        bundle.extend_from_slice(&[0u8; 3]);
        for (env, circuit) in envelopes.iter().zip(&self.circuits) {
            bundle.extend_from_slice(&circuit.cohort_id.to_le_bytes());
            bundle.extend_from_slice(&env.to_bytes());
        }
        bundle.extend_from_slice(payload);

        let shard_msgs_res = seal_stripe(
            &self.stripe_key,
            StripeDirection::ForwardWithSurbs,
            tick_id,
            self.params,
            Self::shard_capacity(self.class),
            &bundle,
        );
        zeroize::Zeroize::zeroize(&mut bundle);
        for env in &mut envelopes {
            zeroize::Zeroize::zeroize(&mut env.reply_key);
        }
        let shard_msgs = shard_msgs_res?;
        let pkts = shard_msgs
            .iter()
            .zip(&self.circuits)
            .map(|(msg, circuit)| Ok(circuit.build_forward(tick_id, msg)))
            .collect::<Result<Vec<_>, CodedError>>()?;
        Ok((pkts, states))
    }

    /// Build one `SURB-AHDR` envelope per circuit for `tick_id`; envelope `i` returns over circuit `i`.
    pub fn build_surbs(&self, tick_id: u64) -> (Vec<SurbEnvelope>, Vec<SurbState>) {
        self.circuits
            .iter()
            .map(|c| c.build_surb_envelope(tick_id, self.class.payload_bytes()))
            .unzip()
    }

    /// Build one compact affine-compiled [`AffineSurbEnvelope`] (`180 B` 1-MAC / `276 B` 2-MAC,
    /// zero `ML-KEM-768` ops) per circuit for `tick_id`.
    pub fn build_affine_surbs(
        &self,
        mode: AffineSurbMode,
        tick_id: u64,
    ) -> (Vec<AffineSurbEnvelope>, Vec<AffineSurbState>) {
        self.circuits
            .iter()
            .map(|c| c.build_affine_surb_envelope(mode, tick_id, self.class.payload_bytes()))
            .unzip()
    }

    /// Encode `payload` and emit one fixed-size compact label-switched forward cell (`132 B`
    /// header, zero `ML-KEM-768` ops) per circuit for `tick_id`.
    pub fn emit_tick_compact(
        &self,
        tick_id: u64,
        payload: &[u8],
    ) -> Result<Vec<CompactForwardPacket>, CodedError> {
        self.check_tick(tick_id)?;
        let shard_msgs = seal_stripe(
            &self.stripe_key,
            StripeDirection::Forward,
            tick_id,
            self.params,
            Self::shard_capacity(self.class),
            payload,
        )?;
        Ok(shard_msgs
            .iter()
            .zip(&self.circuits)
            .map(|(msg, circuit)| circuit.build_compact_forward(tick_id, msg))
            .collect())
    }

    /// Build `n` compact affine-compiled return SURBs (`180 B` 1-MAC / `276 B` 2-MAC) for
    /// `reply_tick_id`, pack them in-band with `payload` inside a
    /// [`StripeDirection::ForwardWithAffineSurbs`] RS stripe, and emit one compact forward cell
    /// per circuit (`0` `ML-KEM-768` operations across the entire round trip).
    pub fn emit_tick_with_affine_surbs(
        &self,
        mode: AffineSurbMode,
        tick_id: u64,
        reply_tick_id: u64,
        payload: &[u8],
    ) -> Result<(Vec<CompactForwardPacket>, Vec<AffineSurbState>), CodedError> {
        self.check_tick(tick_id)?;
        self.check_tick(reply_tick_id)?;
        let max = self.max_payload_with_affine_surbs(mode);
        if payload.len() > max {
            return Err(CodedError::PayloadTooLarge {
                have: payload.len(),
                max,
            });
        }
        let (envelopes, states) = self.build_affine_surbs(mode, reply_tick_id);
        let n = self.params.n();
        let mut bundle =
            Vec::with_capacity(Self::affine_surb_bundle_overhead(mode, n) + payload.len());
        bundle.extend_from_slice(CODED_AFFINE_SURB_BUNDLE_MAGIC);
        bundle.extend_from_slice(&reply_tick_id.to_le_bytes());
        bundle.push(n as u8);
        bundle.push(mode as u8);
        bundle.extend_from_slice(&[0u8; 2]);
        for env in &envelopes {
            bundle.extend_from_slice(&env.to_bytes());
        }
        bundle.extend_from_slice(payload);

        let shard_msgs_res = seal_stripe(
            &self.stripe_key,
            StripeDirection::ForwardWithAffineSurbs,
            tick_id,
            self.params,
            Self::shard_capacity(self.class),
            &bundle,
        );
        zeroize::Zeroize::zeroize(&mut bundle);
        drop(envelopes);
        let shard_msgs = shard_msgs_res?;
        let pkts = shard_msgs
            .iter()
            .zip(&self.circuits)
            .map(|(msg, circuit)| circuit.build_compact_forward(tick_id, msg))
            .collect();
        Ok((pkts, states))
    }

    /// Reconstruct a coded reply from compact [`AffineBackwardPacket`] arrivals (`replies[i]`
    /// returned over circuit `i` against `states[i]`). Missing or tampered replies are erasures.
    pub fn open_coded_affine_reply(
        &self,
        tick_id: u64,
        states: &[AffineSurbState],
        replies: &[Option<AffineBackwardPacket>],
    ) -> Result<OpenedStripe, CodedError> {
        if states.len() != self.circuits.len() {
            return Err(CodedError::CircuitCountMismatch {
                have: states.len(),
                want: self.circuits.len(),
            });
        }
        if replies.len() != self.circuits.len() {
            return Err(CodedError::CircuitCountMismatch {
                have: replies.len(),
                want: self.circuits.len(),
            });
        }
        let mut msgs = Vec::with_capacity(replies.len());
        let mut unopened = 0usize;
        let want_plain = self.class.reply_plaintext_bytes();
        for ((circuit, state), reply) in self.circuits.iter().zip(states).zip(replies) {
            let Some(bwd) = reply else { continue };
            match circuit
                .open_affine_surb_reply(state, bwd)
                .ok()
                .filter(|plain| plain.len() == want_plain)
            {
                Some(msg) => msgs.push(msg),
                None => unopened += 1,
            }
        }
        let mut opened = open_stripe(
            &self.stripe_key,
            StripeDirection::AffineReply,
            tick_id,
            msgs.iter().map(Vec::as_slice),
        )?;
        opened.rejected += unopened;
        Ok(opened)
    }

    /// Reconstruct a coded reply from whatever backward packets arrived (`replies[i]` returned over
    /// circuit `i` against `states[i]`). Missing, misrouted, or tampered replies are erasures.
    pub fn open_coded_reply(
        &self,
        tick_id: u64,
        states: &[SurbState],
        replies: &[Option<BackwardPacket>],
    ) -> Result<OpenedStripe, CodedError> {
        if states.len() != self.circuits.len() {
            return Err(CodedError::CircuitCountMismatch {
                have: states.len(),
                want: self.circuits.len(),
            });
        }
        if replies.len() != self.circuits.len() {
            return Err(CodedError::CircuitCountMismatch {
                have: replies.len(),
                want: self.circuits.len(),
            });
        }
        let mut msgs = Vec::with_capacity(replies.len());
        let mut unopened = 0usize;
        let want_plain = self.class.reply_plaintext_bytes();
        for ((circuit, state), reply) in self.circuits.iter().zip(states).zip(replies) {
            let Some(bwd) = reply else { continue };
            match circuit
                .open_surb_reply(state, bwd)
                .ok()
                .filter(|plain| plain.len() == want_plain)
            {
                Some(msg) => msgs.push(msg),
                None => unopened += 1,
            }
        }
        let mut opened = open_stripe(
            &self.stripe_key,
            StripeDirection::Reply,
            tick_id,
            msgs.iter().map(Vec::as_slice),
        )?;
        opened.rejected += unopened;
        Ok(opened)
    }
}

/// Receiver (worker) side: reconstruct a forward stripe from the exit cells delivered in `tick_id`.
/// Cover cells, malformed cells and unauthentic shards are all erasures.
/// `stripe_key` should be derived from the shared client<->worker key via [`derive_stripe_key`].
pub fn open_coded_cells(
    class: CellClass,
    stripe_key: &[u8; 32],
    tick_id: u64,
    cells: &[Vec<u8>],
) -> Result<OpenedStripe, CodedError> {
    let want_len = class.payload_bytes();
    let mut unparsed = 0usize;
    let msgs: Vec<&[u8]> = cells
        .iter()
        .filter_map(|cell| {
            if cell.len() == want_len {
                Some(cell.as_slice())
            } else {
                unparsed += 1;
                None
            }
        })
        .collect();
    let mut opened = open_stripe(stripe_key, StripeDirection::Forward, tick_id, msgs)?;
    opened.rejected += unparsed;
    Ok(opened)
}

/// Receiver (worker) side: reconstruct a forward stripe emitted by
/// [`CodedMultiCircuitConveyor::emit_tick_with_surbs`], returning both the request payload and all
/// `n` in-band return `(SurbEnvelope, cohort_id)` descriptors ready for
/// [`OpenedStripeWithSurbs::seal_reply`].
pub fn open_coded_cells_with_surbs(
    class: CellClass,
    stripe_key: &[u8; 32],
    tick_id: u64,
    cells: &[Vec<u8>],
) -> Result<OpenedStripeWithSurbs, CodedError> {
    let want_len = class.payload_bytes();
    let mut unparsed = 0usize;
    let msgs: Vec<&[u8]> = cells
        .iter()
        .filter_map(|cell| {
            if cell.len() == want_len {
                Some(cell.as_slice())
            } else {
                unparsed += 1;
                None
            }
        })
        .collect();
    let (mut opened, params) =
        open_stripe_with_params(stripe_key, StripeDirection::ForwardWithSurbs, tick_id, msgs)?;
    opened.rejected += unparsed;

    let buf = &mut opened.payload;
    if buf.len() < CODED_SURB_HEADER_LEN || &buf[..8] != CODED_SURB_BUNDLE_MAGIC {
        zeroize::Zeroize::zeroize(buf);
        return Err(CodedError::MalformedSurbBundle);
    }
    if buf[17..20] != [0, 0, 0] {
        zeroize::Zeroize::zeroize(buf);
        return Err(CodedError::MalformedSurbBundle);
    }
    let reply_tick_id = u64::from_le_bytes([
        buf[8], buf[9], buf[10], buf[11], buf[12], buf[13], buf[14], buf[15],
    ]);
    let surb_count = buf[16] as usize;
    let surbs_end = CODED_SURB_HEADER_LEN + surb_count * CODED_SURB_ENTRY_LEN;
    if surb_count != params.n() || buf.len() < surbs_end {
        zeroize::Zeroize::zeroize(buf);
        return Err(CodedError::MalformedSurbBundle);
    }
    let mut surbs = Vec::with_capacity(surb_count);
    for i in 0..surb_count {
        let off = CODED_SURB_HEADER_LEN + i * CODED_SURB_ENTRY_LEN;
        let cohort_id = u32::from_le_bytes([buf[off], buf[off + 1], buf[off + 2], buf[off + 3]]);
        let env = match SurbEnvelope::from_bytes(&buf[off + 4..off + CODED_SURB_ENTRY_LEN]) {
            Ok(e) => e,
            Err(_) => {
                zeroize::Zeroize::zeroize(buf);
                return Err(CodedError::MalformedSurbBundle);
            }
        };
        surbs.push((env, cohort_id));
    }
    let payload = buf[surbs_end..].to_vec();
    zeroize::Zeroize::zeroize(buf);

    Ok(OpenedStripeWithSurbs {
        payload,
        surbs,
        reply_tick_id,
        params,
        authentic: opened.authentic,
        rejected: opened.rejected,
    })
}

/// Receiver (worker) side: encode `payload` into one sealed reply per `SURB` envelope
/// (`surbs[i] = (envelope, cohort_id)` of circuit `i`), all for `tick_id`. Consumes the SURBs.
pub fn seal_coded_reply(
    class: CellClass,
    stripe_key: &[u8; 32],
    tick_id: u64,
    params: CodeParams,
    surbs: Vec<(SurbEnvelope, u32)>,
    payload: &[u8],
) -> Result<Vec<BackwardPacket>, CodedError> {
    if surbs.len() != params.n() {
        return Err(CodedError::CircuitCountMismatch {
            have: surbs.len(),
            want: params.n(),
        });
    }
    let shard_msgs = seal_stripe(
        stripe_key,
        StripeDirection::Reply,
        tick_id,
        params,
        CodedMultiCircuitConveyor::reply_shard_capacity(class),
        payload,
    )?;
    shard_msgs
        .iter()
        .zip(surbs)
        .map(|(msg, (surb, cohort_id))| {
            Ok(surb
                .try_seal_reply(tick_id, cohort_id, msg)
                .map_err(ConveyorError::from)?)
        })
        .collect()
}

/// Reconstructed forward stripe carrying in-band compact affine-compiled return SURBs
/// (`180 B` 1-MAC / `276 B` 2-MAC; single-use, not `Clone`).
#[derive(Debug, PartialEq, Eq)]
pub struct OpenedStripeWithAffineSurbs {
    pub payload: Vec<u8>,
    pub mode: AffineSurbMode,
    /// Return [`AffineSurbEnvelope`] tickets unpacked in-band (`len == params.n()`).
    pub surbs: Vec<AffineSurbEnvelope>,
    pub reply_tick_id: u64,
    pub params: CodeParams,
    pub authentic: usize,
    pub rejected: usize,
}

impl OpenedStripeWithAffineSurbs {
    /// Seal a coded reply using the in-band compact affine SURBs and the same `(k, m)` parameters.
    pub fn seal_reply(
        self,
        class: CellClass,
        stripe_key: &[u8; 32],
        payload: &[u8],
    ) -> Result<Vec<AffineBackwardPacket>, CodedError> {
        let params = self.params;
        self.seal_reply_with_params(class, stripe_key, params, payload)
    }

    /// Seal a coded reply using the in-band compact affine SURBs with caller-chosen `reply_params`.
    pub fn seal_reply_with_params(
        self,
        class: CellClass,
        stripe_key: &[u8; 32],
        reply_params: CodeParams,
        payload: &[u8],
    ) -> Result<Vec<AffineBackwardPacket>, CodedError> {
        seal_coded_affine_reply(
            class,
            stripe_key,
            self.reply_tick_id,
            reply_params,
            self.surbs,
            payload,
        )
    }
}

/// Receiver (worker) side: reconstruct a forward stripe emitted by
/// [`CodedMultiCircuitConveyor::emit_tick_with_affine_surbs`], unpacking both `payload` and all `n`
/// compact [`AffineSurbEnvelope`] tickets (`180 B` 1-MAC / `276 B` 2-MAC).
pub fn open_coded_cells_with_affine_surbs(
    class: CellClass,
    stripe_key: &[u8; 32],
    tick_id: u64,
    cells: &[Vec<u8>],
) -> Result<OpenedStripeWithAffineSurbs, CodedError> {
    let want_len = class.payload_bytes();
    let mut unparsed = 0usize;
    let msgs: Vec<&[u8]> = cells
        .iter()
        .filter_map(|cell| {
            if cell.len() == want_len {
                Some(cell.as_slice())
            } else {
                unparsed += 1;
                None
            }
        })
        .collect();
    let (mut opened, params) = open_stripe_with_params(
        stripe_key,
        StripeDirection::ForwardWithAffineSurbs,
        tick_id,
        msgs,
    )?;
    opened.rejected += unparsed;

    let buf = &mut opened.payload;
    if buf.len() < CODED_AFFINE_SURB_HEADER_LEN || &buf[..8] != CODED_AFFINE_SURB_BUNDLE_MAGIC {
        zeroize::Zeroize::zeroize(buf);
        return Err(CodedError::MalformedSurbBundle);
    }
    if buf[18..20] != [0, 0] {
        zeroize::Zeroize::zeroize(buf);
        return Err(CodedError::MalformedSurbBundle);
    }
    let reply_tick_id = u64::from_le_bytes(buf[8..16].try_into().unwrap());
    let surb_count = buf[16] as usize;
    let Some(mode) = AffineSurbMode::from_u8(buf[17]) else {
        zeroize::Zeroize::zeroize(buf);
        return Err(CodedError::MalformedSurbBundle);
    };
    let entry_len = coded_affine_surb_entry_len(mode);
    let surbs_end = CODED_AFFINE_SURB_HEADER_LEN + surb_count * entry_len;
    if surb_count != params.n() || buf.len() < surbs_end {
        zeroize::Zeroize::zeroize(buf);
        return Err(CodedError::MalformedSurbBundle);
    }
    let mut surbs = Vec::with_capacity(surb_count);
    for i in 0..surb_count {
        let off = CODED_AFFINE_SURB_HEADER_LEN + i * entry_len;
        let env = match AffineSurbEnvelope::from_bytes(mode, &buf[off..off + entry_len]) {
            Ok(e) => e,
            Err(_) => {
                zeroize::Zeroize::zeroize(buf);
                return Err(CodedError::MalformedSurbBundle);
            }
        };
        surbs.push(env);
    }
    let payload = buf[surbs_end..].to_vec();
    zeroize::Zeroize::zeroize(buf);

    Ok(OpenedStripeWithAffineSurbs {
        payload,
        mode,
        surbs,
        reply_tick_id,
        params,
        authentic: opened.authentic,
        rejected: opened.rejected,
    })
}

/// Receiver (worker) side: encode `payload` into one compact [`AffineBackwardPacket`] per
/// [`AffineSurbEnvelope`], consuming the single-use SURBs.
pub fn seal_coded_affine_reply(
    class: CellClass,
    stripe_key: &[u8; 32],
    tick_id: u64,
    params: CodeParams,
    surbs: Vec<AffineSurbEnvelope>,
    payload: &[u8],
) -> Result<Vec<AffineBackwardPacket>, CodedError> {
    if surbs.len() != params.n() {
        return Err(CodedError::CircuitCountMismatch {
            have: surbs.len(),
            want: params.n(),
        });
    }
    let shard_msgs = seal_stripe(
        stripe_key,
        StripeDirection::AffineReply,
        tick_id,
        params,
        CodedMultiCircuitConveyor::reply_shard_capacity(class),
        payload,
    )?;
    let reply_payload_len = class.payload_bytes();
    shard_msgs
        .iter()
        .zip(surbs)
        .map(|(msg, surb)| {
            Ok(surb
                .try_seal_reply(tick_id, reply_payload_len, msg)
                .map_err(ConveyorError::from)?)
        })
        .collect()
}

pub mod stream;

#[cfg(test)]
mod tests;
