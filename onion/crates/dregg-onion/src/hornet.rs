// SPDX-License-Identifier: AGPL-3.0-or-later
//! `DRGHOR03`: three-hop onion packets with post-quantum hybrid keys.
//!
//! **Setup.** The client encapsulates one hybrid `ML-KEM-768 + Decaf448` key to each relay
//! ([`SetupCapsule`]) and sends it the circuit's cohort, tick range and neighbours, optionally with
//! an [`EpochPass`]. The relay answers with two forwarding segments, one per direction: the hop key
//! and routing data sealed under the relay's own symmetric key `SV`. The client keeps the segments
//! and presents them again in each packet.
//!
//! **What a relay keeps.** `SV` and its onion keypair for the current and previous epoch, and a
//! bounded table ([`PREAUTH_TABLE_CAP`]) with one row per live circuit: the pre-screen cookie, both
//! sealed segments, and the ids the circuit's packets carry in the indexed ticks. A row expires with
//! its epoch, after [`PREAUTH_MAX_STRIKES`] bad packets, or when idle in a full table.
//! [`RelayNode::rotate_sv`] replaces `SV` and the keypair and erases those two epochs old, after
//! which recorded setups and packets of that epoch cannot be opened with the relay's keys. A relay
//! on a network must have a tick clock ([`RelayNode::attach_tick_clock`]): without one, each packet
//! claiming a new tick makes the relay recompute the ids of every circuit in the table.
//!
//! **Forward packets** ([`ForwardPacket`]). `tick(8) || cohort(4) || iv(12) || three slots ||
//! payload`. A slot is the hop's segment re-encrypted to the relay's ML-KEM key for this packet
//! (so packets of one circuit share no bytes), behind an 8-byte per-tick circuit id and an 8-byte
//! MAC that gate the KEM work, then a Poly1305 tag and flags. The tag covers all later slots and the
//! payload, so a relay rejects anything altered by the hop before it. A relay admits one packet per
//! circuit, direction and tick; a rejected packet does not use up that admission.
//!
//! **Return packets** ([`SurbEnvelope`]). The client builds the return header in advance and sends
//! it to the worker with a reply key. Each relay checks a header MAC and a POLYVAL tag of the
//! payload before it removes its layer.
//!
//! **Compact packets** ([`CompactForwardPacket`], [`AffineSurbEnvelope`]). The same route with a
//! 16-byte per-tick label in place of the re-encrypted segment; the relay takes the segment from
//! its table and does no KEM work. Hiding of the label across ticks rests on the cookie alone.
//!
//! **Worker payloads** are encrypted end to end, under a session key
//! ([`encapsulate_worker_session_key`]) or as sealed boxes ([`seal_worker_payload_anonymous`]).

use std::collections::{BTreeSet, HashMap};
use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

use chacha20::ChaCha20;
use chacha20::cipher::{KeyIvInit, StreamCipher, StreamCipherSeek};
use chacha20poly1305::{AeadInPlace, ChaCha20Poly1305, KeyInit, Nonce, Tag};
use polyval::universal_hash::{KeyInit as PolyvalKeyInit, UniversalHash};
use polyval::Polyval;
pub use dregg_id::decaf448::{Decaf448Point, Decaf448Scalar};
use dregg_id::decaf448::{CompressedDecaf448, DECAF448_LEN};
use dregg_id::ed448::{Ed448Signature, Ed448SigningKey, SECRET_KEY_LEN};
pub use dregg_id::mlkem768::{
    CT_BYTES as MLKEM_CT_LEN, EK_BYTES as MLKEM_EK_LEN, MlKem768DecapsKey,
};
use dregg_id::mlkem768;
use dregg_id::node::{EpochDirectory, ExecutionDomain, NodeDescriptor, OperatorId, ROLE_ONION_RELAY};
use dregg_id::x448::{X448Public, X448Secret};
use rand::RngCore;
use rand::rngs::OsRng;
use zeroize::{Zeroize, Zeroizing};

use crate::descriptor::{RelayRole, SignedRelayDescriptor};
use crate::stamps::{
    BLIND_STAMP_HEADER_BYTES, EpochPass, MAX_EPOCH_PASS_WIRE_BYTES, RelayStampVerifier,
    STAMP_CONTEXT_BYTES, StampError,
};

/// Protocol identifier for the post-quantum hybrid `ML-KEM-768 + Decaf448` HORNET data plane.
pub const PROTOCOL_TAG: &[u8] = b"DRGHOR03";
/// Length of a compressed `Decaf448` ephemeral point (`56 B`).
pub const ALPHA_LEN: usize = DECAF448_LEN;
/// Length of one hop's hybrid `ML-KEM-768 + Decaf448` setup capsule (`1,088 + 56 = 1,144 B`).
pub const SETUP_CAPSULE_LEN: usize = MLKEM_CT_LEN + DECAF448_LEN;
/// Fixed number of onion relay hops (`R_1 -> R_2 -> R_3`).
pub const HOPS: usize = 3;
/// Plaintext forwarding segment size (`48 B`: `k_dir[32] || cohort_id[4] || t_start[4] || t_end[4] || next_hop_id[4]`).
pub const FS_PT_LEN: usize = 48;
/// Setup-minted `SV_i`-authenticated `FSHeader` size: `12 B` nonce + `48 B` ciphertext + `16 B` Poly1305 tag = `76 B`.
pub const FS_SEALED_LEN: usize = 12 + FS_PT_LEN + 16;
/// Length of the stateless epoch-rotated symmetric pre-screen cookie MAC gating KEM work (`16 B`).
pub const FS_PREAUTH_TAG_LEN: usize = 16;
/// Wire `FS_i` size freshly re-sealed per tick / SURB under ephemeral FIPS 203 `ML-KEM-768`:
/// `16 B` symmetric pre-screen MAC + `1,088 B` `ML-KEM-768` ciphertext +
/// `76 B` `ChaCha20-Poly1305` ciphertext + `16 B` tag = `1,196 B`.
pub const FS_WIRE_LEN: usize = FS_PREAUTH_TAG_LEN + MLKEM_CT_LEN + FS_SEALED_LEN + 16;
/// Forward `AHDR` slot size: `1,196 B` `FS_wire` + `16 B` Poly1305 tag `tau_i` + `4 B` flags = `1,216 B`.
pub const FWD_SLOT_LEN: usize = FS_WIRE_LEN + 16 + 4;
/// Total forward `AHDR_fwd` size: `3 * 1,216 B = 3,648 B`.
pub const FWD_AHDR_LEN: usize = HOPS * FWD_SLOT_LEN;
/// Backward `SURB-AHDR` header MAC length (`16 B`).
pub const BWD_MAC_LEN: usize = 16;
/// Plaintext per-SURB backward authenticator: `H_i(16) || mask_i(16) || delta_i(16)`.
pub const BWD_AUTH_PT_LEN: usize = 48;
/// Sealed per-SURB backward authenticator (`48 B` ciphertext + `16 B` AEAD tag). Its AEAD key is
/// bound to the fresh SURB IV, so the fixed nonce is unique-key safe.
pub const BWD_AUTH_SEALED_LEN: usize = BWD_AUTH_PT_LEN + 16;
/// Byte offset of the sealed backward authenticator within a backward AHDR slot.
pub const BWD_AUTH_AT: usize = FS_WIRE_LEN + BWD_MAC_LEN;
/// Byte offset of flags within a backward AHDR slot.
pub const BWD_FLAGS_AT: usize = BWD_AUTH_AT + BWD_AUTH_SEALED_LEN;
/// One masked POLYVAL tag per hop (`48 B`), ordered from the exit hop to the entry hop.
pub const BWD_PAYLOAD_TAGS_LEN: usize = HOPS * 16;
/// Backward `SURB-AHDR` slot size: `FS_wire || header MAC || auth capsule || flags`.
pub const BWD_SLOT_LEN: usize = BWD_FLAGS_AT + 4;
/// Total backward `SURB-AHDR` size.
pub const BWD_AHDR_LEN: usize = HOPS * BWD_SLOT_LEN;
/// Wire header length of [`ForwardPacket`]: `tick_id(8) + cohort_id(4) + iv(12) + ahdr`.
pub const FWD_WIRE_HDR_LEN: usize = 8 + 4 + 12 + FWD_AHDR_LEN;
/// Wire header length of [`BackwardPacket`], including its three per-hop payload tags.
pub const BWD_WIRE_HDR_LEN: usize = 8 + 4 + 12 + BWD_AHDR_LEN + BWD_PAYLOAD_TAGS_LEN;
/// Wire size of an embedded [`SurbEnvelope`]: AHDR, IV, E2E reply key, and exact reply length.
/// The worker derives each `H_i || mask_i` from `reply_key`; only relays see those values directly.
pub const SURB_ENVELOPE_LEN: usize = BWD_AHDR_LEN + 12 + 32 + 8;
/// Length of an independent per-hop, per-direction, per-tick stateful lookup label (`16 B`).
pub const COMPACT_LABEL_LEN: usize = 16;
/// Compact stateful forward `AHDR` slot size: `16 B` lookup label + `16 B` Poly1305 tag + `4 B` flags = `36 B`.
pub const COMPACT_FWD_SLOT_LEN: usize = COMPACT_LABEL_LEN + 16 + 4;
/// Total compact stateful forward `AHDR` size: `3 * 36 B = 108 B`.
pub const COMPACT_FWD_AHDR_LEN: usize = HOPS * COMPACT_FWD_SLOT_LEN;
/// Wire header length of [`CompactForwardPacket`]: `tick_id(8) + cohort_id(4) + iv(12) + ahdr(108) = 132 B`.
pub const COMPACT_FWD_WIRE_HDR_LEN: usize = 8 + 4 + 12 + COMPACT_FWD_AHDR_LEN;
/// Fixed prefix of an affine-compiled backward packet: `tick_id(8) + cohort_id(4) = 12 B`.
pub const AFFINE_BWD_PREFIX_LEN: usize = 8 + 4;
/// Per-hop slot size of a 1-MAC affine backward packet: `16 B` label + `16 B` POLYVAL tag = `32 B`.
pub const AFFINE_BWD_SLOT_LEN_1MAC: usize = COMPACT_LABEL_LEN + 16;
/// Per-hop slot size of a 2-MAC affine backward packet: `16 B` label + `2 * 16 B` POLYVAL tags = `48 B`.
pub const AFFINE_BWD_SLOT_LEN_2MAC: usize = COMPACT_LABEL_LEN + 32;
/// Wire header length of a 1-MAC [`AffineBackwardPacket`]: `12 + 3 * 32 = 108 B`.
pub const AFFINE_BWD_HDR_LEN_1MAC: usize = AFFINE_BWD_PREFIX_LEN + HOPS * AFFINE_BWD_SLOT_LEN_1MAC;
/// Wire header length of a 2-MAC [`AffineBackwardPacket`]: `12 + 3 * 48 = 156 B`.
pub const AFFINE_BWD_HDR_LEN_2MAC: usize = AFFINE_BWD_PREFIX_LEN + HOPS * AFFINE_BWD_SLOT_LEN_2MAC;
/// Wire size of a 1-MAC [`AffineSurbEnvelope`]: `3 * 16 B` initial labels + `3 * 32 B` `(h_i, v_i)`
/// eval keys + `32 B` `reply_key` + `4 B` `cohort_id` = `180 B` (`21.6x` smaller than `3,892 B`).
pub const AFFINE_SURB_LEN_1MAC: usize = HOPS * COMPACT_LABEL_LEN + HOPS * 32 + 32 + 4;
/// Wire size of a 2-MAC [`AffineSurbEnvelope`] (full >=128-bit classical integrity against degree-`d`
/// multi-attempt bounds): `3 * 16 B` initial labels + `3 * 64 B` `(h_{i,0}, v_{i,0}, h_{i,1}, v_{i,1})`
/// eval keys + `32 B` `reply_key` + `4 B` `cohort_id` = `276 B` (`14.1x` smaller than `3,892 B`).
pub const AFFINE_SURB_LEN_2MAC: usize = HOPS * COMPACT_LABEL_LEN + HOPS * 64 + 32 + 4;
/// End-to-end reply AEAD tag overhead (`16 B` Poly1305 tag; nonce derived from `(tick_id, surb_iv)`).
pub const SURB_E2E_TAG_LEN: usize = 16;
/// End-to-end forward worker payload nonce length (`12 B` fresh OS-random nonce per cell).
pub const WORKER_E2E_NONCE_LEN: usize = 12;
/// End-to-end forward worker payload Poly1305 tag length (`16 B`).
pub const WORKER_E2E_TAG_LEN: usize = 16;
/// Total end-to-end forward worker payload AEAD framing overhead (`12 B` nonce + `16 B` tag = `28 B`).
pub const WORKER_E2E_OVERHEAD: usize = WORKER_E2E_NONCE_LEN + WORKER_E2E_TAG_LEN;
/// Stateless multi-client post-quantum hybrid anonymous sealed-box forward payload overhead:
/// `1,088 B` `ML-KEM-768` ciphertext + `56 B` ephemeral `Decaf448` point + `16 B` Poly1305 tag = `1,160 B`.
pub const WORKER_SEALED_OVERHEAD: usize = MLKEM_CT_LEN + DECAF448_LEN + WORKER_E2E_TAG_LEN;
/// Plaintext length of a 1-RTT setup reply: `fs_fwd(76) + fs_bwd(76) + preauth_key(32) = 184 B`.
const SETUP_REPLY_PT_LEN: usize = 2 * FS_SEALED_LEN + 32;
/// Length of an encrypted `(fs_fwd || fs_bwd || preauth_cookie_key)` 1-RTT setup reply:
/// `12 + 184 + 16 = 212 B`.
pub const SETUP_REPLY_SEALED_LEN: usize = 12 + SETUP_REPLY_PT_LEN + 16;
/// Magic for a nested in-band setup cell (`DRGHSET1`).
pub const NESTED_SETUP_MAGIC: &[u8; 8] = b"DRGHSET1";
/// Fixed nested setup prefix: magic, hop index, reserved bytes, and `enc_meta` length.
pub const NESTED_SETUP_HDR_LEN: usize = 16;
const NESTED_SETUP_SEAL_OVERHEAD: usize = 12 + 16;
/// Default maximum lead ticks a circuit's `t_start` may claim ahead of a relay's `current_tick`
/// during setup (`t_start in [current_tick, current_tick + max_epoch_lead]`).
pub const DEFAULT_MAX_EPOCH_LEAD: u32 = 256;
/// Plaintext [`SetupMeta`] byte length (`20 B`).
const SETUP_META_LEN: usize = 20;
/// Minimum serialized [`EpochPass`] wire length (`4 + 13 + BLIND_STAMP_HEADER_BYTES`).
const MIN_EPOCH_PASS_WIRE_BYTES: usize = 4 + STAMP_CONTEXT_BYTES + BLIND_STAMP_HEADER_BYTES;

/// Errors returned by `DRGHOR03` setup, forward unwrapping, backward wrapping, or E2E sealing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HornetError {
    InvalidAlphaPoint,
    InvalidKemKey,
    InvalidRelayDescriptor,
    RelayDirectoryRejected,
    SetupMetaTruncated,
    SetupMetaAuthFailed,
    SetupReplyAuthFailed,
    NestedSetupFormat,
    NestedSetupAuthFailed,
    InvalidTickRange { t_start: u32, t_end: u32 },
    StartTickOutOfBounds { t_start: u32, current_tick: u64, max_epoch_lead: u32 },
    MissingEpochPass,
    Stamp(StampError),
    FsLengthMismatch,
    FsAuthFailed,
    CohortMismatch { have: u32, want: u32 },
    TickOutOfRange { tick: u64, t_start: u32, t_end: u32 },
    DuplicateSlotInTick,
    ActiveTaggingRejected,
    TruncatedWirePacket { have: usize, min: usize },
    SurbReplyLengthMismatch { have: usize, want: usize },
    SurbReplyAuthFailed,
    WorkerPayloadAuthFailed,
    CryptoError,
    /// The relay's per-circuit pre-screen table is full of live circuits: no setup is admitted
    /// until one expires or is revoked.
    PreauthTableFull,
}

impl From<StampError> for HornetError {
    fn from(e: StampError) -> Self {
        Self::Stamp(e)
    }
}

impl fmt::Display for HornetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for HornetError {}

// ============================================================================
// Post-Quantum Hybrid Public Keys & Capsules
// ============================================================================

/// Relay epoch onion public key combining FIPS 203 `ML-KEM-768` (`1,184 B`) and `Decaf448` (`56 B`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelayOnionPublicKey {
    pub mlkem768_ek: [u8; MLKEM_EK_LEN],
    pub decaf448_pk: Decaf448Point,
}

impl RelayOnionPublicKey {
    /// BLAKE3 digest of `mlkem768_ek`, matching `NodeDescriptor::mlkem768_ek_hash`.
    #[inline]
    pub fn ek_hash(&self) -> [u8; 32] {
        *blake3::hash(&self.mlkem768_ek).as_bytes()
    }

    #[inline]
    pub fn is_valid(&self) -> bool {
        !self.decaf448_pk.is_identity()
    }
}

/// Per-hop hybrid `ML-KEM-768 + Decaf448` 1-RTT setup encapsulation (`1,144 B`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SetupCapsule {
    pub mlkem_ct: [u8; MLKEM_CT_LEN],
    pub ephem_dh: [u8; DECAF448_LEN],
}

impl SetupCapsule {
    pub fn to_bytes(&self) -> [u8; SETUP_CAPSULE_LEN] {
        let mut out = [0u8; SETUP_CAPSULE_LEN];
        out[..MLKEM_CT_LEN].copy_from_slice(&self.mlkem_ct);
        out[MLKEM_CT_LEN..].copy_from_slice(&self.ephem_dh);
        out
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, HornetError> {
        if b.len() != SETUP_CAPSULE_LEN {
            return Err(HornetError::TruncatedWirePacket {
                have: b.len(),
                min: SETUP_CAPSULE_LEN,
            });
        }
        let mut mlkem_ct = [0u8; MLKEM_CT_LEN];
        mlkem_ct.copy_from_slice(&b[..MLKEM_CT_LEN]);
        let mut ephem_dh = [0u8; DECAF448_LEN];
        ephem_dh.copy_from_slice(&b[MLKEM_CT_LEN..]);
        Ok(Self { mlkem_ct, ephem_dh })
    }
}

/// Post-quantum hybrid (`ML-KEM-768 + Decaf448`) worker / gateway public key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkerPublicKey {
    pub mlkem768_ek: [u8; MLKEM_EK_LEN],
    pub decaf448_pk: Decaf448Point,
}

impl WorkerPublicKey {
    #[inline]
    pub fn ek_hash(&self) -> [u8; 32] {
        *blake3::hash(&self.mlkem768_ek).as_bytes()
    }
}

/// Post-quantum hybrid (`ML-KEM-768 + Decaf448`) worker / gateway keypair (secrets zeroized on drop).
#[derive(Clone)]
pub struct WorkerKeypair {
    pub kem_dk: Arc<MlKem768DecapsKey>,
    pub dh_sk: Decaf448Scalar,
    pub public: WorkerPublicKey,
}

impl WorkerKeypair {
    /// The keypair of a 32-byte secret seed.
    pub fn from_seed(seed: &[u8; 32]) -> Self {
        let mut okm = Zeroizing::new([0u8; 64 + 112]);
        blake3::Hasher::new_derive_key("DRGHOR03 hybrid keypair from seed v1").update(seed).finalize_xof().fill(&mut *okm);
        let mut d = Zeroizing::new([0u8; 32]);
        let mut z = Zeroizing::new([0u8; 32]);
        let mut wide = Zeroizing::new([0u8; 112]);
        d.copy_from_slice(&okm[..32]);
        z.copy_from_slice(&okm[32..64]);
        wide.copy_from_slice(&okm[64..]);
        let kem_dk = Arc::new(MlKem768DecapsKey::keygen_from_seed(&d, &z));
        let dh_sk = Decaf448Scalar::from_bytes_mod_order_wide(&wide);
        let public = WorkerPublicKey {
            mlkem768_ek: *kem_dk.encapsulation_key(),
            decaf448_pk: Decaf448Point::mul_base(&dh_sk),
        };
        Self { kem_dk, dh_sk, public }
    }
}

impl Drop for WorkerKeypair {
    fn drop(&mut self) {
        self.dh_sk.zeroize();
    }
}

/// Hybrid `ML-KEM-768 + Decaf448` session-key encapsulation sent from client to worker (`1,144 B`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkerSessionCapsule {
    pub mlkem_ct: [u8; MLKEM_CT_LEN],
    pub ephem_dh: [u8; DECAF448_LEN],
}

// ============================================================================
// Per-Tick O(1)-Reset Exact 128-Bit Slot Deduplication Set
// ============================================================================

/// Exact 128-bit per-tick `slot_token_id` deduplication table with `O(1)` tick rollover
/// (generation-tagged open addressing; zero per-tick allocations or memory zeroing).
#[derive(Clone, Debug)]
pub struct TickDedupSet {
    entries: Vec<(u64, u128)>,
    mask: usize,
    generation: u64,
    len_in_tick: usize,
}

impl TickDedupSet {
    pub fn with_capacity(expected_slots_per_tick: usize) -> Self {
        let cap = expected_slots_per_tick
            .saturating_mul(4)
            .max(64)
            .checked_next_power_of_two()
            .unwrap_or(1 << 20);
        Self {
            entries: vec![(0, 0); cap],
            mask: cap - 1,
            generation: 1,
            len_in_tick: 0,
        }
    }

    #[inline]
    pub fn reset_tick(&mut self) {
        self.len_in_tick = 0;
        if self.generation == u64::MAX {
            self.entries.fill((0, 0));
            self.generation = 1;
        } else {
            self.generation += 1;
        }
    }

    #[inline(always)]
    fn token_key(token: &[u8; 16]) -> u128 {
        // The generation, not a token value, marks an unused bucket.
        u128::from_le_bytes(*token)
    }

    #[inline(always)]
    fn bucket(key: u128, mask: usize) -> usize {
        let mixed = key.wrapping_mul(0x9E37_79B9_7F4A_7C15_D1B5_4A32_D192_ED03u128);
        ((mixed ^ (mixed >> 64)) as usize) & mask
    }

    #[inline]
    pub fn contains(&self, token: &[u8; 16]) -> bool {
        let key = Self::token_key(token);
        let mut idx = Self::bucket(key, self.mask);
        loop {
            let (eg, ek) = self.entries[idx];
            if eg != self.generation {
                return false;
            }
            if ek == key {
                return true;
            }
            idx = (idx + 1) & self.mask;
        }
    }

    fn grow(&mut self) {
        let new_cap = self.entries.len() * 2;
        let new_mask = new_cap - 1;
        let mut new_entries = vec![(0u64, 0u128); new_cap];
        let g = self.generation;
        for &(eg, ek) in &self.entries {
            if eg == g {
                let mut idx = Self::bucket(ek, new_mask);
                while new_entries[idx].0 == g {
                    idx = (idx + 1) & new_mask;
                }
                new_entries[idx] = (g, ek);
            }
        }
        self.entries = new_entries;
        self.mask = new_mask;
    }

    #[inline]
    pub fn insert(&mut self, token: &[u8; 16]) -> bool {
        if (self.len_in_tick + 1) * 2 > self.entries.len() {
            self.grow();
        }
        let key = Self::token_key(token);
        let mut idx = Self::bucket(key, self.mask);
        loop {
            let (eg, ek) = self.entries[idx];
            if eg != self.generation {
                self.entries[idx] = (self.generation, key);
                self.len_in_tick += 1;
                return true;
            }
            if ek == key {
                return false;
            }
            idx = (idx + 1) & self.mask;
        }
    }

    pub fn len_in_tick(&self) -> usize {
        self.len_in_tick
    }
}

// ============================================================================
// Relay state
// ============================================================================

/// One relay: its onion keypairs and symmetric keys for the current and previous epoch, its signed
/// `NodeDescriptor`, and its circuit table. Clones share the table and the counters but not the
/// keys, so rotate a relay before cloning it, never one clone alone.
#[derive(Clone)]
pub struct RelayNode {
    pub id: u32,
    pub operator_id: OperatorId,
    pub descriptor: NodeDescriptor,
    ed448_seed: [u8; SECRET_KEY_LEN],
    kem_dk_current: Arc<MlKem768DecapsKey>,
    kem_dk_prev: Arc<MlKem768DecapsKey>,
    sk_current: Decaf448Scalar,
    sk_prev: Decaf448Scalar,
    pub onion_pk: RelayOnionPublicKey,
    onion_pk_prev: RelayOnionPublicKey,
    /// Current epoch local secret key `SV_e` sealing/opening `FSHeader` segments.
    sv_current: [u8; 32],
    /// Previous epoch local secret key `SV_{e-1}` accepted during epoch rollover grace.
    sv_prev: [u8; 32],
    /// Live monotonic relay-local conveyor tick (shared across clones) bounding `SetupMeta::t_start`.
    current_tick: Arc<AtomicU64>,
    /// Optional authoritative external tick clock attached by a conveyor/scheduler.
    tick_clock: Option<Arc<dyn Fn() -> u64 + Send + Sync>>,
    /// Maximum allowed lead ticks above `current_tick` for `SetupMeta::t_start`.
    max_epoch_lead: u32,
    /// Number of `ML-KEM-768` decapsulations executed inside `open_fs_wire` (shared across clones).
    fs_kem_decaps_ops: Arc<AtomicU64>,
    /// Number of packets rejected by the `O(1)` symmetric pre-screen cookie before KEM work.
    fs_preauth_rejected: Arc<AtomicU64>,
    /// Number of compact/affine packets served directly from `PreauthTable` cached segments (zero KEM ops).
    compact_label_lookups: Arc<AtomicU64>,
    /// Per-circuit pre-screen cookies, cached sealed segments, decap budgets and strikes (shared across clones).
    preauth: Arc<Mutex<PreauthTable>>,
}

/// Live circuits one relay accepts packets for (both SV generations together).
pub const PREAUTH_TABLE_CAP: usize = 1 << 16;
/// `ML-KEM-768` decapsulations one circuit may cause per tick (both directions, SURBs included).
pub const PREAUTH_MAX_DECAPS_PER_TICK: u16 = 8;
/// Packets that pass a circuit's pre-screen and then fail the KEM or `FS` AEAD before the
/// circuit's cookie is revoked.
pub const PREAUTH_MAX_STRIKES: u8 = 4;
/// Length of the per-tick circuit id leading the `16 B` pre-screen field; the remaining bytes are
/// the pre-screen MAC.
pub const PREAUTH_ID_LEN: usize = 8;
/// Ticks either side of the relay clock for which circuit ids are indexed.
const PREAUTH_TICK_WINDOW: u64 = 2;
/// Most ticks indexed at once.
const PREAUTH_MAX_INDEXED_TICKS: usize = 4;
/// Ticks a circuit may go without a packet passing its pre-screen before a full table evicts it to
/// admit a new circuit.
pub const PREAUTH_IDLE_TICKS: u64 = 32;

/// Whether `t` is within [`PREAUTH_TICK_WINDOW`] of the relay tick `now`.
fn preauth_tick_live(t: u64, now: u64) -> bool {
    t.saturating_add(PREAUTH_TICK_WINDOW) >= now && t <= now.saturating_add(PREAUTH_TICK_WINDOW)
}

/// One key of [`PreauthTable::index`]: direction, tick, per-tick circuit id.
type PreauthIndexKey = (u8, u64, [u8; PREAUTH_ID_LEN]);
/// One key of [`PreauthTable::label_index`]: direction, tick, independent 16-byte lookup label.
type CompactLabelKey = (u8, u64, [u8; COMPACT_LABEL_LEN]);

/// Lookup slot for a 16-byte compact routing label; any collision is marked ambiguous and refused
/// (treated as unavailable) while preserving exact unindexing when either circuit is dropped.
enum LabelSlot {
    Unique([u8; 16]),
    Ambiguous(Vec<[u8; 16]>),
}

/// One circuit's revocable pre-screen and cached sealed-segment state at one relay.
struct PreauthCircuit {
    cookie: Zeroizing<[u8; 32]>,
    /// Setup-minted `SV_e`-sealed forward `FSHeader` (`76 B`), zeroized on drop/eviction.
    sealed_fwd: Zeroizing<[u8; FS_SEALED_LEN]>,
    /// Setup-minted `SV_e`-sealed backward `FSHeader` (`76 B`), zeroized on drop/eviction.
    sealed_bwd: Zeroizing<[u8; FS_SEALED_LEN]>,
    /// Transcript hash binding this hop's hybrid setup (`relay_id || capsule || enc_meta`).
    setup_transcript: Zeroizing<[u8; 32]>,
    generation: u64,
    strikes: u8,
    tick: u64,
    decaps: u16,
    /// Latest tick a packet passed this circuit's pre-screen or compact auth (or its start tick),
    /// never more than [`PREAUTH_TICK_WINDOW`] past the relay tick at the time.
    last_use: u64,
    /// This circuit's keys in the 8-byte pre-screen index: one per direction per indexed tick.
    keys: Vec<PreauthIndexKey>,
    /// This circuit's keys in the 16-byte compact label index: one per direction per indexed tick.
    label_keys: Vec<CompactLabelKey>,
}

/// Per-circuit pre-screen cookies and cached `76 B` sealed forwarding segments (`152 B`/row):
/// - For stateless `DRGHOR03`, the `16 B` pre-screen field is `id || mac` where
///   `id = BLAKE3(cookie, dir, tick)[..8]` gates `ML-KEM-768` work with per-tick decap budgets and strikes.
/// - For compact fixed-class circuits (label-switched forward + affine-compiled `POLYVAL` SURB replies),
///   each hop indexes an independent `16 B` label per `(dir, tick)` over the exact same bounded tick
///   window, maps unambiguous hits directly to the cached `SV`-sealed segment (zero ML-KEM ops on the
///   data path), treats ambiguous label collisions as unavailable, and erases/zeroizes cached segments
///   with the row on eviction, revocation, or epoch rotation.
struct PreauthTable {
    circuits: HashMap<[u8; 16], PreauthCircuit>,
    index: HashMap<PreauthIndexKey, [u8; 16]>,
    label_index: HashMap<CompactLabelKey, LabelSlot>,
    indexed_ticks: BTreeSet<u64>,
    /// `(last_use, tag)` of every circuit, least recently used first.
    by_last_use: BTreeSet<(u64, [u8; 16])>,
    generation: u64,
    cap: usize,
    /// Index entries visited while dropping circuits and ticks.
    #[cfg(test)]
    teardown_visits: u64,
}

impl PreauthTable {
    fn new(cap: usize) -> Self {
        Self {
            circuits: HashMap::new(),
            index: HashMap::new(),
            label_index: HashMap::new(),
            indexed_ticks: BTreeSet::new(),
            by_last_use: BTreeSet::new(),
            generation: 0,
            cap,
            #[cfg(test)]
            teardown_visits: 0,
        }
    }

    fn live(&self, c: &PreauthCircuit) -> bool {
        c.generation + 1 >= self.generation
    }

    /// Remove `key` from the index if it still names `tag`; a colliding id registered later by
    /// another circuit keeps its entry.
    fn unindex(index: &mut HashMap<PreauthIndexKey, [u8; 16]>, key: &PreauthIndexKey, tag: &[u8; 16]) {
        if index.get(key) == Some(tag) {
            index.remove(key);
        }
    }

    fn insert_label(
        label_index: &mut HashMap<CompactLabelKey, LabelSlot>,
        key: CompactLabelKey,
        tag: [u8; 16],
    ) {
        match label_index.get_mut(&key) {
            None => {
                label_index.insert(key, LabelSlot::Unique(tag));
            }
            Some(slot) => match slot {
                LabelSlot::Unique(existing) => {
                    if *existing != tag {
                        let prev = *existing;
                        *slot = LabelSlot::Ambiguous(vec![prev, tag]);
                    }
                }
                LabelSlot::Ambiguous(tags) => {
                    if !tags.contains(&tag) {
                        tags.push(tag);
                    }
                }
            },
        }
    }

    fn unindex_label(
        label_index: &mut HashMap<CompactLabelKey, LabelSlot>,
        key: &CompactLabelKey,
        tag: &[u8; 16],
    ) {
        let remove_entry = match label_index.get_mut(key) {
            None => false,
            Some(LabelSlot::Unique(existing)) => existing == tag,
            Some(slot @ LabelSlot::Ambiguous(_)) => {
                if let LabelSlot::Ambiguous(tags) = slot {
                    tags.retain(|t| t != tag);
                    if tags.is_empty() {
                        true
                    } else if tags.len() == 1 {
                        let only = tags[0];
                        *slot = LabelSlot::Unique(only);
                        false
                    } else {
                        false
                    }
                } else {
                    false
                }
            }
        };
        if remove_entry {
            label_index.remove(key);
        }
    }

    fn drop_circuit(&mut self, tag: &[u8; 16]) -> bool {
        let Some(c) = self.circuits.remove(tag) else { return false };
        self.by_last_use.remove(&(c.last_use, *tag));
        #[cfg(test)]
        {
            self.teardown_visits += c.keys.len() as u64;
        }
        for key in &c.keys {
            Self::unindex(&mut self.index, key, tag);
        }
        for lkey in &c.label_keys {
            Self::unindex_label(&mut self.label_index, lkey, tag);
        }
        true
    }

    fn rotate(&mut self) {
        self.generation += 1;
        let expired: Vec<[u8; 16]> =
            self.circuits.iter().filter(|(_, c)| !self.live(c)).map(|(t, _)| *t).collect();
        for tag in expired {
            self.drop_circuit(&tag);
        }
    }

    /// Point `(dir, tick, id)` and `(dir, tick, compact_label)` for both directions at `tag`.
    #[allow(clippy::too_many_arguments)]
    fn index_tick(
        index: &mut HashMap<PreauthIndexKey, [u8; 16]>,
        label_index: &mut HashMap<CompactLabelKey, LabelSlot>,
        keys: &mut Vec<PreauthIndexKey>,
        label_keys: &mut Vec<CompactLabelKey>,
        tag: [u8; 16],
        cookie: &[u8; 32],
        setup_transcript: &[u8; 32],
        tick: u64,
    ) {
        for dir in 0..2u8 {
            let key = (dir, tick, preauth_circuit_id(cookie, dir, tick));
            index.insert(key, tag);
            keys.push(key);
            let lkey = (dir, tick, compact_lookup_label(cookie, setup_transcript, dir, tick));
            Self::insert_label(label_index, lkey, tag);
            label_keys.push(lkey);
        }
    }

    /// At cap, evict the least recently used circuit if it has been idle for more than
    /// [`PREAUTH_IDLE_TICKS`] at relay tick `now`; `false` when the table is still full.
    fn make_room(&mut self, now: u64) -> bool {
        if self.circuits.len() < self.cap {
            return true;
        }
        let Some(&(last_use, tag)) = self.by_last_use.first() else { return false };
        if last_use.saturating_add(PREAUTH_IDLE_TICKS) >= now {
            return false;
        }
        self.drop_circuit(&tag)
    }

    /// Admit circuit `tag` with `cookie`, cached `76 B` sealed segments, and `setup_transcript` at
    /// relay tick `now`, for packets from tick `start` on.
    #[allow(clippy::too_many_arguments)]
    fn register_with_segments(
        &mut self,
        tag: [u8; 16],
        cookie: [u8; 32],
        sealed_fwd: [u8; FS_SEALED_LEN],
        sealed_bwd: [u8; FS_SEALED_LEN],
        setup_transcript: [u8; 32],
        now: u64,
        start: u64,
    ) -> Result<(), HornetError> {
        // Re-registering a tag replaces it; its old keys go first so none is orphaned.
        self.drop_circuit(&tag);
        if !self.make_room(now) {
            return Err(HornetError::PreauthTableFull);
        }
        let mut keys = Vec::with_capacity(2 * PREAUTH_MAX_INDEXED_TICKS);
        let mut label_keys = Vec::with_capacity(2 * PREAUTH_MAX_INDEXED_TICKS);
        for &tick in &self.indexed_ticks {
            Self::index_tick(
                &mut self.index,
                &mut self.label_index,
                &mut keys,
                &mut label_keys,
                tag,
                &cookie,
                &setup_transcript,
                tick,
            );
        }
        let generation = self.generation;
        let last_use = start.clamp(now, now.saturating_add(PREAUTH_IDLE_TICKS));
        self.by_last_use.insert((last_use, tag));
        self.circuits.insert(
            tag,
            PreauthCircuit {
                cookie: Zeroizing::new(cookie),
                sealed_fwd: Zeroizing::new(sealed_fwd),
                sealed_bwd: Zeroizing::new(sealed_bwd),
                setup_transcript: Zeroizing::new(setup_transcript),
                generation,
                strikes: 0,
                tick: 0,
                decaps: 0,
                last_use,
                keys,
                label_keys,
            },
        );
        Ok(())
    }

    #[cfg(test)]
    fn register(&mut self, tag: [u8; 16], cookie: [u8; 32], now: u64, start: u64) -> Result<(), HornetError> {
        self.register_with_segments(
            tag,
            cookie,
            [0u8; FS_SEALED_LEN],
            [0u8; FS_SEALED_LEN],
            [0u8; 32],
            now,
            start,
        )
    }

    /// Index the ids of `tick` at relay tick `now`, making room by dropping indexed ticks.
    ///
    /// With an attached clock (`clocked`) only ticks within [`PREAUTH_TICK_WINDOW`] of `now` reach
    /// here, and every indexed tick outside it is dropped. Without one, `now` is the highest tick an
    /// authenticated packet carried, and `tick` is unauthenticated: a tick away from `now` may only
    /// replace another such tick, and ticks near `now` keep all but one slot, so a stream of
    /// far-off ticks never evicts the ids the relay's live circuits are using.
    fn ensure_indexed(&mut self, tick: u64, now: u64, clocked: bool) {
        if self.indexed_ticks.contains(&tick) {
            return;
        }
        let (mut live, mut away): (Vec<u64>, Vec<u64>) =
            self.indexed_ticks.iter().partition(|&&t| preauth_tick_live(t, now));
        let mut dropped = Vec::new();
        if clocked || !preauth_tick_live(tick, now) {
            dropped.append(&mut away);
        } else {
            while live.len() >= PREAUTH_MAX_INDEXED_TICKS - 1 {
                dropped.push(live.remove(0));
            }
        }
        while live.len() + away.len() >= PREAUTH_MAX_INDEXED_TICKS {
            dropped.push(if away.is_empty() { live.remove(0) } else { away.remove(0) });
        }
        for t in &dropped {
            self.indexed_ticks.remove(t);
        }
        // One pass over the circuits both unindexes the dropped ticks and indexes the new one.
        let index = &mut self.index;
        let label_index = &mut self.label_index;
        #[cfg(test)]
        let mut visits = 0u64;
        for (tag, c) in &mut self.circuits {
            if !dropped.is_empty() {
                c.keys.retain(|key| {
                    if dropped.contains(&key.1) {
                        #[cfg(test)]
                        {
                            visits += 1;
                        }
                        Self::unindex(index, key, tag);
                        false
                    } else {
                        true
                    }
                });
                c.label_keys.retain(|lkey| {
                    if dropped.contains(&lkey.1) {
                        Self::unindex_label(label_index, lkey, tag);
                        false
                    } else {
                        true
                    }
                });
            }
            Self::index_tick(
                index,
                label_index,
                &mut c.keys,
                &mut c.label_keys,
                *tag,
                &c.cookie,
                &c.setup_transcript,
                tick,
            );
        }
        #[cfg(test)]
        {
            self.teardown_visits += visits;
        }
        self.indexed_ticks.insert(tick);
    }

    /// The circuit and cookie behind the per-tick `id`, if it is live and within its decap budget.
    fn lookup(&mut self, dir: u8, tick: u64, id: &[u8; PREAUTH_ID_LEN]) -> Option<([u8; 16], [u8; 32], bool)> {
        let tag = *self.index.get(&(dir, tick, *id))?;
        let generation = self.generation;
        let c = self.circuits.get(&tag)?;
        if c.generation + 1 < generation {
            self.drop_circuit(&tag);
            return None;
        }
        Some((tag, *c.cookie, c.generation == generation))
    }

    /// Look up an unambiguous 16-byte compact label for `(dir, tick)`. Ambiguous collisions are
    /// treated as unavailable (`None`). Returns `(tag, cookie, sealed_dir_fs, setup_transcript, current_gen)`.
    #[allow(clippy::type_complexity)]
    fn lookup_compact_label(
        &mut self,
        dir: u8,
        tick: u64,
        label: &[u8; COMPACT_LABEL_LEN],
    ) -> Option<(
        [u8; 16],
        Zeroizing<[u8; 32]>,
        Zeroizing<[u8; FS_SEALED_LEN]>,
        Zeroizing<[u8; 32]>,
        bool,
    )> {
        let tag = match self.label_index.get(&(dir, tick, *label))? {
            LabelSlot::Unique(t) => *t,
            LabelSlot::Ambiguous(_) => return None,
        };
        let generation = self.generation;
        let c = self.circuits.get(&tag)?;
        if c.generation + 1 < generation {
            self.drop_circuit(&tag);
            return None;
        }
        let sealed = if dir == 0 { *c.sealed_fwd } else { *c.sealed_bwd };
        Some((
            tag,
            Zeroizing::new(*c.cookie),
            Zeroizing::new(sealed),
            Zeroizing::new(*c.setup_transcript),
            c.generation == generation,
        ))
    }

    /// Mark an authenticated compact packet's circuit as recently used so active circuits resist LRU eviction.
    fn touch_used(&mut self, tag: &[u8; 16], tick: u64, now: u64) {
        let Some(c) = self.circuits.get_mut(tag) else { return };
        let used = tick.min(now.saturating_add(PREAUTH_TICK_WINDOW));
        if used > c.last_use {
            self.by_last_use.remove(&(c.last_use, *tag));
            c.last_use = used;
            self.by_last_use.insert((used, *tag));
        }
    }

    /// Charge one decapsulation to `tag` in `tick` at relay tick `now`; `false` once its budget for
    /// the tick is spent. A charged packet proved the cookie, so it also marks the circuit used.
    fn charge(&mut self, tag: &[u8; 16], tick: u64, now: u64) -> bool {
        let Some(c) = self.circuits.get_mut(tag) else { return false };
        let used = tick.min(now.saturating_add(PREAUTH_TICK_WINDOW));
        if used > c.last_use {
            self.by_last_use.remove(&(c.last_use, *tag));
            c.last_use = used;
            self.by_last_use.insert((used, *tag));
        }
        if c.tick != tick {
            c.tick = tick;
            c.decaps = 0;
        }
        if c.decaps >= PREAUTH_MAX_DECAPS_PER_TICK {
            return false;
        }
        c.decaps += 1;
        true
    }

    /// Record a packet that passed `tag`'s pre-screen and failed the KEM or `FS` AEAD.
    fn strike(&mut self, tag: &[u8; 16]) {
        let revoke = match self.circuits.get_mut(tag) {
            Some(c) => {
                c.strikes = c.strikes.saturating_add(1);
                c.strikes >= PREAUTH_MAX_STRIKES
            }
            None => false,
        };
        if revoke {
            self.drop_circuit(tag);
        }
    }
}

impl Drop for RelayNode {
    fn drop(&mut self) {
        self.ed448_seed.zeroize();
        self.sk_current.zeroize();
        self.sk_prev.zeroize();
        self.sv_current.zeroize();
        self.sv_prev.zeroize();
    }
}

impl RelayNode {
    /// Generate a fresh relay with OS-random epoch `ML-KEM-768` + `Decaf448` keypairs, a signed
    /// `ROLE_ONION_RELAY` `NodeDescriptor` binding `mlkem768_ek_hash`, and rotating `SV_e, SV_{e-1}`.
    pub fn new(id: u32) -> Self {
        Self::with_epoch_key(id, &generate_worker_keypair())
    }

    /// Use an operator-pinned hybrid key for this epoch. Each connection has
    /// its own packet clock and preauthentication table.
    pub fn with_epoch_key(id: u32, key: &WorkerKeypair) -> Self {
        let mut rng = OsRng;
        let signing_key = Ed448SigningKey::from_rng(&mut rng);
        let x448_pk = X448Secret::from_rng(&mut rng).public_key();
        let mut operator_tag = [0u8; 16];
        operator_tag[..4].copy_from_slice(&id.to_le_bytes());
        let domain = ExecutionDomain::BareMetal {
            asn: 64512u32.wrapping_add(id),
            operator_tag,
        };
        let kem_dk_current = key.kem_dk.clone();
        let kem_dk_prev = Arc::new(MlKem768DecapsKey::from_rng(&mut rng));
        let sk_current = key.dh_sk.clone();
        let sk_prev = Decaf448Scalar::random(&mut rng);
        let onion_pk = RelayOnionPublicKey {
            mlkem768_ek: *kem_dk_current.encapsulation_key(),
            decaf448_pk: Decaf448Point::mul_base(&sk_current),
        };
        let onion_pk_prev = RelayOnionPublicKey {
            mlkem768_ek: *kem_dk_prev.encapsulation_key(),
            decaf448_pk: Decaf448Point::mul_base(&sk_prev),
        };
        let pq_root = relay_onion_pq_root(id, &onion_pk);
        let descriptor = NodeDescriptor::sign_descriptor(
            &signing_key,
            x448_pk,
            onion_pk.ek_hash(),
            pq_root,
            domain,
            ROLE_ONION_RELAY,
            0,
        );
        let mut sv_current = [0u8; 32];
        let mut sv_prev = [0u8; 32];
        rng.fill_bytes(&mut sv_current);
        rng.fill_bytes(&mut sv_prev);
        Self {
            id,
            operator_id: descriptor.operator_id,
            descriptor,
            ed448_seed: *signing_key.as_seed(),
            kem_dk_current,
            kem_dk_prev,
            sk_current,
            sk_prev,
            onion_pk,
            onion_pk_prev,
            sv_current,
            sv_prev,
            current_tick: Arc::new(AtomicU64::new(0)),
            tick_clock: None,
            max_epoch_lead: DEFAULT_MAX_EPOCH_LEAD,
            fs_kem_decaps_ops: Arc::new(AtomicU64::new(0)),
            fs_preauth_rejected: Arc::new(AtomicU64::new(0)),
            compact_label_lookups: Arc::new(AtomicU64::new(0)),
            preauth: Arc::new(Mutex::new(PreauthTable::new(PREAUTH_TABLE_CAP))),
        }
    }

    /// Construct a relay bound to an explicit `Ed448SigningKey`, `ExecutionDomain`, `pq_root`,
    /// and `epoch`, advertising `ROLE_ONION_RELAY` and its real `mlkem768_ek_hash`.
    pub fn with_identity(
        id: u32,
        signing_key: &Ed448SigningKey,
        x448_pk: X448Public,
        pq_root: [u8; 32],
        domain: ExecutionDomain,
        epoch: u64,
    ) -> Self {
        let mut rng = OsRng;
        let kem_dk_current = Arc::new(MlKem768DecapsKey::from_rng(&mut rng));
        let kem_dk_prev = Arc::new(MlKem768DecapsKey::from_rng(&mut rng));
        let sk_current = Decaf448Scalar::random(&mut rng);
        let sk_prev = Decaf448Scalar::random(&mut rng);
        let onion_pk = RelayOnionPublicKey {
            mlkem768_ek: *kem_dk_current.encapsulation_key(),
            decaf448_pk: Decaf448Point::mul_base(&sk_current),
        };
        let onion_pk_prev = RelayOnionPublicKey {
            mlkem768_ek: *kem_dk_prev.encapsulation_key(),
            decaf448_pk: Decaf448Point::mul_base(&sk_prev),
        };
        let descriptor = NodeDescriptor::sign_descriptor(
            signing_key,
            x448_pk,
            onion_pk.ek_hash(),
            pq_root,
            domain,
            ROLE_ONION_RELAY,
            epoch,
        );
        let mut sv_current = [0u8; 32];
        let mut sv_prev = [0u8; 32];
        rng.fill_bytes(&mut sv_current);
        rng.fill_bytes(&mut sv_prev);
        Self {
            id,
            operator_id: descriptor.operator_id,
            descriptor,
            ed448_seed: *signing_key.as_seed(),
            kem_dk_current,
            kem_dk_prev,
            sk_current,
            sk_prev,
            onion_pk,
            onion_pk_prev,
            sv_current,
            sv_prev,
            current_tick: Arc::new(AtomicU64::new(0)),
            tick_clock: None,
            max_epoch_lead: DEFAULT_MAX_EPOCH_LEAD,
            fs_kem_decaps_ops: Arc::new(AtomicU64::new(0)),
            fs_preauth_rejected: Arc::new(AtomicU64::new(0)),
            compact_label_lookups: Arc::new(AtomicU64::new(0)),
            preauth: Arc::new(Mutex::new(PreauthTable::new(PREAUTH_TABLE_CAP))),
        }
    }

    /// Construct a relay from a pre-signed `NodeDescriptor`, verifying its Ed448 signature,
    /// `OperatorId`, key ownership, `mlkem768_ek_hash` binding, and `ROLE_ONION_RELAY` bitflag.
    pub fn with_descriptor(
        id: u32,
        signing_key: &Ed448SigningKey,
        descriptor: NodeDescriptor,
        kem_dk: MlKem768DecapsKey,
        sk: Decaf448Scalar,
    ) -> Result<Self, HornetError> {
        descriptor
            .verify_descriptor()
            .map_err(|_| HornetError::InvalidRelayDescriptor)?;
        if (descriptor.roles_mask & ROLE_ONION_RELAY) != ROLE_ONION_RELAY {
            return Err(HornetError::InvalidRelayDescriptor);
        }
        if signing_key.verifying_key() != descriptor.ed448_pk {
            return Err(HornetError::InvalidRelayDescriptor);
        }
        if descriptor.mlkem768_ek_hash != kem_dk.encapsulation_key_hash() {
            return Err(HornetError::InvalidRelayDescriptor);
        }
        let decaf448_pk = Decaf448Point::mul_base(&sk);
        if decaf448_pk.is_identity() {
            return Err(HornetError::InvalidAlphaPoint);
        }
        let mut rng = OsRng;
        let kem_dk_prev = Arc::new(MlKem768DecapsKey::from_rng(&mut rng));
        let sk_prev = Decaf448Scalar::random(&mut rng);
        let onion_pk = RelayOnionPublicKey {
            mlkem768_ek: *kem_dk.encapsulation_key(),
            decaf448_pk,
        };
        let onion_pk_prev = RelayOnionPublicKey {
            mlkem768_ek: *kem_dk_prev.encapsulation_key(),
            decaf448_pk: Decaf448Point::mul_base(&sk_prev),
        };
        let mut sv_current = [0u8; 32];
        let mut sv_prev = [0u8; 32];
        rng.fill_bytes(&mut sv_current);
        rng.fill_bytes(&mut sv_prev);
        Ok(Self {
            id,
            operator_id: descriptor.operator_id,
            descriptor,
            ed448_seed: *signing_key.as_seed(),
            kem_dk_current: Arc::new(kem_dk),
            kem_dk_prev,
            sk_current: sk,
            sk_prev,
            onion_pk,
            onion_pk_prev,
            sv_current,
            sv_prev,
            current_tick: Arc::new(AtomicU64::new(0)),
            tick_clock: None,
            max_epoch_lead: DEFAULT_MAX_EPOCH_LEAD,
            fs_kem_decaps_ops: Arc::new(AtomicU64::new(0)),
            fs_preauth_rejected: Arc::new(AtomicU64::new(0)),
            compact_label_lookups: Arc::new(AtomicU64::new(0)),
            preauth: Arc::new(Mutex::new(PreauthTable::new(PREAUTH_TABLE_CAP))),
        })
    }

    /// Current epoch hybrid onion public key (`ML-KEM-768` + `Decaf448`).
    pub fn onion_pk(&self) -> &RelayOnionPublicKey {
        &self.onion_pk
    }

    pub fn with_setup_tick_bounds(mut self, current_tick: u64, max_epoch_lead: u32) -> Self {
        self.current_tick.store(current_tick, Ordering::Release);
        self.max_epoch_lead = max_epoch_lead;
        self
    }

    pub fn with_tick_clock(mut self, clock: impl Fn() -> u64 + Send + Sync + 'static) -> Self {
        self.attach_tick_clock(clock);
        self
    }

    pub fn attach_tick_clock(&mut self, clock: impl Fn() -> u64 + Send + Sync + 'static) {
        self.tick_clock = Some(Arc::new(clock));
        let _ = self.advance_tick_from_clock();
    }

    pub fn set_current_tick(&mut self, current_tick: u64) {
        self.current_tick.store(current_tick, Ordering::Release);
    }

    pub fn advance_tick(&self, tick: u64) -> u64 {
        let prev = self.current_tick.fetch_max(tick, Ordering::AcqRel);
        prev.max(tick)
    }

    pub fn advance_tick_from_clock(&self) -> u64 {
        if let Some(ref clock) = self.tick_clock {
            self.advance_tick((clock)())
        } else {
            self.current_tick.load(Ordering::Acquire)
        }
    }

    pub fn set_max_epoch_lead(&mut self, max_epoch_lead: u32) {
        self.max_epoch_lead = max_epoch_lead;
    }

    pub fn current_tick(&self) -> u64 {
        self.advance_tick_from_clock()
    }

    pub fn max_epoch_lead(&self) -> u32 {
        self.max_epoch_lead
    }

    /// Revoke the pre-screen cookie of `circuit_tag`: its packets are refused before any KEM work.
    pub fn revoke_circuit(&self, circuit_tag: &[u8; 16]) -> bool {
        self.preauth.lock().unwrap_or_else(|e| e.into_inner()).drop_circuit(circuit_tag)
    }

    /// Circuits whose pre-screen cookie this relay currently accepts.
    pub fn preauth_circuits(&self) -> usize {
        self.preauth.lock().unwrap_or_else(|e| e.into_inner()).circuits.len()
    }

    /// Ticks whose circuit ids a packet of `tick` may be looked up under: around the attached
    /// clock, or (without one) any tick, indexed without displacing the ticks around the highest
    /// authenticated one (see `PreauthTable::ensure_indexed`).
    fn preauth_tick_ok(&self, tick: u64) -> bool {
        self.tick_clock.is_none() || preauth_tick_live(tick, self.current_tick())
    }

    /// Total `ML-KEM-768` decapsulations executed inside `open_fs_wire` (shared across clones).
    pub fn fs_kem_decaps_ops(&self) -> u64 {
        self.fs_kem_decaps_ops.load(Ordering::Relaxed)
    }

    /// Total packets rejected by the `O(1)` symmetric pre-screen cookie before any `ML-KEM-768` work.
    pub fn fs_preauth_rejected(&self) -> u64 {
        self.fs_preauth_rejected.load(Ordering::Relaxed)
    }

    /// Total compact forward / affine backward packets served via `PreauthTable` cached segments
    /// (zero `ML-KEM-768` operations on the data path).
    pub fn compact_label_lookups(&self) -> u64 {
        self.compact_label_lookups.load(Ordering::Relaxed)
    }

    /// Sign this relay's epoch hybrid onion public key (`ML-KEM-768` + `Decaf448`) under its
    /// Ed448 identity key so clients bind `onion_pk` directly to `self.descriptor` and `operator_id`.
    pub fn sign_onion_pk(&self) -> Ed448Signature {
        let sk = Ed448SigningKey::from_seed(self.ed448_seed);
        let msg = relay_onion_pk_msg(self.id, &self.operator_id, &self.onion_pk);
        sk.sign_ctx(PROTOCOL_TAG, &msg).expect("DRGHOR03 ctx <= 255 B")
    }

    /// Epoch key rotation with forward secrecy: shifts `(SV_e, kem_dk_e, sk_e, onion_pk_e)` into
    /// `*_prev`, draws fresh epoch symmetric + `ML-KEM-768` + `Decaf448` keypairs, re-signs
    /// `self.descriptor` at `epoch + 1`, and zeroizes the evicted two-epochs-old secrets.
    pub fn rotate_sv(&mut self) {
        let mut rng = OsRng;
        self.preauth.lock().unwrap_or_else(|e| e.into_inner()).rotate();
        self.sv_prev = self.sv_current;
        rng.fill_bytes(&mut self.sv_current);

        let new_kem_dk = Arc::new(MlKem768DecapsKey::from_rng(&mut rng));
        let new_sk = Decaf448Scalar::random(&mut rng);
        let new_onion_pk = RelayOnionPublicKey {
            mlkem768_ek: *new_kem_dk.encapsulation_key(),
            decaf448_pk: Decaf448Point::mul_base(&new_sk),
        };
        let evicted_kem = std::mem::replace(&mut self.kem_dk_prev, Arc::clone(&self.kem_dk_current));
        drop(evicted_kem);
        self.kem_dk_current = new_kem_dk;

        let mut evicted_sk = std::mem::replace(&mut self.sk_prev, self.sk_current);
        evicted_sk.zeroize();
        self.sk_current = new_sk;

        self.onion_pk_prev = std::mem::replace(&mut self.onion_pk, new_onion_pk);

        let signing_key = Ed448SigningKey::from_seed(self.ed448_seed);
        let pq_root = relay_onion_pq_root(self.id, &self.onion_pk);
        self.descriptor = NodeDescriptor::sign_descriptor(
            &signing_key,
            self.descriptor.x448_pk,
            self.onion_pk.ek_hash(),
            pq_root,
            self.descriptor.domain,
            self.descriptor.roles_mask,
            self.descriptor.epoch.saturating_add(1),
        );
    }

    #[inline]
    fn fs_aad(&self, dir: u8) -> [u8; 16] {
        let mut aad = [0u8; 16];
        aad[0..11].copy_from_slice(b"DRGHOR03/FS");
        aad[11] = dir;
        aad[12..16].copy_from_slice(&self.id.to_le_bytes());
        aad
    }

    fn seal_fs(&self, fs_pt: &[u8; FS_PT_LEN], dir: u8) -> Result<[u8; FS_SEALED_LEN], HornetError> {
        let mut nonce_bytes = [0u8; 12];
        OsRng.fill_bytes(&mut nonce_bytes);
        let mut buf = *fs_pt;
        let cipher = ChaCha20Poly1305::new((&self.sv_current).into());
        let aad = self.fs_aad(dir);
        let tag = cipher
            .encrypt_in_place_detached(Nonce::from_slice(&nonce_bytes), &aad, &mut buf)
            .map_err(|_| HornetError::CryptoError)?;
        let mut out = [0u8; FS_SEALED_LEN];
        out[..12].copy_from_slice(&nonce_bytes);
        out[12..12 + FS_PT_LEN].copy_from_slice(&buf);
        out[12 + FS_PT_LEN..].copy_from_slice(tag.as_slice());
        Ok(out)
    }

    fn open_fs_with_key(&self, sealed: &[u8], dir: u8, sv: &[u8; 32]) -> Result<FsPlain, HornetError> {
        if sealed.len() != FS_SEALED_LEN {
            return Err(HornetError::FsLengthMismatch);
        }
        let nonce = Nonce::from_slice(&sealed[..12]);
        let tag = Tag::from_slice(&sealed[12 + FS_PT_LEN..]);
        let aad = self.fs_aad(dir);
        let mut buf = Zeroizing::new([0u8; FS_PT_LEN]);
        buf.copy_from_slice(&sealed[12..12 + FS_PT_LEN]);
        let cipher = ChaCha20Poly1305::new(sv.into());
        cipher
            .decrypt_in_place_detached(nonce, &aad, &mut *buf, tag)
            .map_err(|_| HornetError::FsAuthFailed)?;
        Ok(FsPlain::decode(&buf))
    }

    fn open_fs(&self, sealed: &[u8], dir: u8) -> Result<FsPlain, HornetError> {
        if sealed.len() != FS_SEALED_LEN {
            return Err(HornetError::FsLengthMismatch);
        }
        for key in [&self.sv_current, &self.sv_prev] {
            if let Ok(fs) = self.open_fs_with_key(sealed, dir, key) {
                return Ok(fs);
            }
        }
        Err(HornetError::FsAuthFailed)
    }

    /// Open a cached `76 B` forwarding segment from [`PreauthTable`] using an independent 16-byte
    /// lookup label (zero `ML-KEM-768` ops). Verifies row-to-epoch key binding and direction.
    fn open_compact_label(
        &self,
        label: &[u8; COMPACT_LABEL_LEN],
        dir: u8,
        tick_id: u64,
    ) -> Result<(FsPlain, [u8; 16], Zeroizing<[u8; 32]>), HornetError> {
        let reject = || {
            self.fs_preauth_rejected.fetch_add(1, Ordering::Relaxed);
            HornetError::FsAuthFailed
        };
        if !self.preauth_tick_ok(tick_id) {
            return Err(reject());
        }
        let (circuit_tag, cookie, sealed, setup_transcript, current_generation) = {
            let mut table = self.preauth.lock().unwrap_or_else(|e| e.into_inner());
            let tick_now = self.current_tick();
            let clocked = self.tick_clock.is_some();
            table.ensure_indexed(tick_id, tick_now, clocked);
            let Some(found) = table.lookup_compact_label(dir, tick_id, label) else {
                drop(table);
                return Err(reject());
            };
            found
        };
        let sv = if current_generation { &self.sv_current } else { &self.sv_prev };
        // Bind the cached row's cookie directly to this relay's matched epoch SV and circuit_tag.
        let want_cookie = Zeroizing::new(circuit_cookie(sv, self.id, &circuit_tag));
        if !tags_equal_ct(&*want_cookie, &*cookie) {
            return Err(reject());
        }
        let fs = self.open_fs_with_key(&*sealed, dir, sv)?;
        Ok((fs, circuit_tag, setup_transcript))
    }

    /// Statelessly unwrap an ephemeral FIPS 203 `ML-KEM-768` wire-sealed `FS_wire`
    /// (`preauth_tag || mlkem_ct || AEAD(fs_sealed)`) by first verifying the `O(1)` symmetric
    /// epoch-rotated pre-screen cookie MAC (rejecting unauthenticated floods with zero KEM work),
    /// then decapsulating under the matched epoch's `MlKem768DecapsKey` and opening the inner
    /// `SV_i`-sealed `FSHeader`.
    ///
    /// Also returns the relay-local [`RelayCircuitTag`] the pre-screen matched: both directions
    /// of one circuit resolve to the same tag.
    fn open_fs_wire(
        &self,
        wire_fs: &[u8],
        dir: u8,
        tick_id: u64,
        cohort_id: u32,
        iv: &[u8; 12],
    ) -> Result<(FsPlain, RelayCircuitTag), HornetError> {
        if wire_fs.len() != FS_WIRE_LEN {
            return Err(HornetError::FsLengthMismatch);
        }
        let mut id = [0u8; PREAUTH_ID_LEN];
        id.copy_from_slice(&wire_fs[..PREAUTH_ID_LEN]);
        let mac_in = &wire_fs[PREAUTH_ID_LEN..FS_PREAUTH_TAG_LEN];
        let body = &wire_fs[FS_PREAUTH_TAG_LEN..];
        let reject = || {
            self.fs_preauth_rejected.fetch_add(1, Ordering::Relaxed);
            HornetError::FsAuthFailed
        };
        // Pre-screen: per-tick circuit id -> live circuit -> MAC under its cookie -> decap budget,
        // all before any KEM work.
        if !self.preauth_tick_ok(tick_id) {
            return Err(reject());
        }
        let (circuit_tag, current_generation) = {
            let mut table = self.preauth.lock().unwrap_or_else(|e| e.into_inner());
            let tick_now = self.current_tick();
            let clocked = self.tick_clock.is_some();
            table.ensure_indexed(tick_id, tick_now, clocked);
            let Some((circuit_tag, cookie, current)) = table.lookup(dir, tick_id, &id) else {
                drop(table);
                return Err(reject());
            };
            let cookie = Zeroizing::new(cookie);
            let want = fs_wire_preauth_tag(&cookie, dir, tick_id, cohort_id, iv, body);
            if !tags_equal_ct(&want, mac_in) || !table.charge(&circuit_tag, tick_id, tick_now) {
                drop(table);
                return Err(reject());
            }
            (circuit_tag, current)
        };
        let (kem_dk, relay_ek) = if current_generation {
            (&self.kem_dk_current, &self.onion_pk.mlkem768_ek)
        } else {
            (&self.kem_dk_prev, &self.onion_pk_prev.mlkem768_ek)
        };

        let opened = (|| {
            let ct: &[u8; MLKEM_CT_LEN] = body[..MLKEM_CT_LEN]
                .try_into()
                .map_err(|_| HornetError::FsLengthMismatch)?;
            self.fs_kem_decaps_ops.fetch_add(1, Ordering::Relaxed);
            let mut shared = kem_dk.decapsulate(ct).map_err(|_| HornetError::FsAuthFailed)?;
            let key = fs_wire_key(&shared, ct, relay_ek, dir, tick_id, cohort_id, iv);
            shared.zeroize();
            let aad = fs_wire_aad(dir, tick_id, cohort_id, iv, ct, relay_ek);
            let cipher = ChaCha20Poly1305::new((&*key).into());
            let nonce = [0u8; 12];
            let mut sealed = Zeroizing::new([0u8; FS_SEALED_LEN]);
            sealed.copy_from_slice(&body[MLKEM_CT_LEN..MLKEM_CT_LEN + FS_SEALED_LEN]);
            let tag = Tag::from_slice(&body[MLKEM_CT_LEN + FS_SEALED_LEN..]);
            cipher
                .decrypt_in_place_detached((&nonce).into(), &aad, &mut *sealed, tag)
                .map_err(|_| HornetError::FsAuthFailed)?;
            self.open_fs(&*sealed, dir)
        })();
        if opened.is_err() {
            // The sender held this circuit's cookie and still failed: count it against the circuit.
            self.preauth.lock().unwrap_or_else(|e| e.into_inner()).strike(&circuit_tag);
        }
        opened.map(|fs| (fs, RelayCircuitTag(circuit_tag)))
    }

    /// Process 1 hop of the 3-hop post-quantum hybrid `ML-KEM-768 + Decaf448` setup without a pass.
    pub fn process_pq_setup(
        &self,
        capsule: &SetupCapsule,
        enc_meta: &[u8],
    ) -> Result<PqSetupHopOutput, HornetError> {
        self.process_pq_setup_inner(capsule, enc_meta, None)
            .map(|(out, _)| out)
    }

    /// Process 1 hop of the 3-hop post-quantum hybrid setup, requiring and verifying a relay-bound
    /// Mode A `DRGSTMP2` post-quantum ZK [`EpochPass`] whose `authorized_ticks >= t_end - t_start`.
    pub fn process_pq_setup_with_pass(
        &self,
        capsule: &SetupCapsule,
        enc_meta: &[u8],
        verifier: &mut RelayStampVerifier,
    ) -> Result<PqSetupHopOutput, HornetError> {
        self.process_pq_setup_inner(capsule, enc_meta, Some(verifier))
            .map(|(out, _)| out)
    }

    /// Relay work is ordered cheapest-rejection-first so an unauthenticated flooder pays minimum CPU:
    ///
    /// 1. envelope length bounds and pass-presence check (no crypto);
    /// 2. `ephem_dh` decompression check, then hybrid `ML-KEM-768` decaps + `Decaf448` DH;
    /// 3. `ChaCha20-Poly1305` envelope authentication under hybrid `k_i`;
    /// 4. tick-range, `t_start` epoch-window, and `DRGSTMP2` `EpochPass` verification (`ML-DSA-44` + ZK).
    fn process_pq_setup_inner(
        &self,
        capsule: &SetupCapsule,
        enc_meta: &[u8],
        verifier: Option<&mut RelayStampVerifier>,
    ) -> Result<(PqSetupHopOutput, Zeroizing<[u8; 32]>), HornetError> {
        let pt_len = match enc_meta.len().checked_sub(12 + 16) {
            Some(n)
                if n == SETUP_META_LEN
                    || (n >= SETUP_META_LEN + MIN_EPOCH_PASS_WIRE_BYTES
                        && n <= SETUP_META_LEN + MAX_EPOCH_PASS_WIRE_BYTES) =>
            {
                n
            }
            _ => return Err(HornetError::SetupMetaTruncated),
        };
        if verifier.is_some() && pt_len == SETUP_META_LEN {
            return Err(HornetError::MissingEpochPass);
        }

        let ephem_pt = CompressedDecaf448(capsule.ephem_dh)
            .decompress()
            .ok_or(HornetError::InvalidAlphaPoint)?;
        if ephem_pt.is_identity() {
            return Err(HornetError::InvalidAlphaPoint);
        }

        let ss_kem = Zeroizing::new(
            self.kem_dk_current
                .decapsulate(&capsule.mlkem_ct)
                .map_err(|_| HornetError::SetupMetaAuthFailed)?,
        );
        let ss_dh = Zeroizing::new(ephem_pt.scalar_mul(&self.sk_current).compress().0);
        let ek_hash = self.onion_pk.ek_hash();
        let relay_dh_pk = self.onion_pk.decaf448_pk.compress().0;
        let k_i = Zeroizing::new(derive_pq_setup_key(
            self.id,
            &ss_kem,
            &ss_dh,
            &capsule.mlkem_ct,
            &capsule.ephem_dh,
            &ek_hash,
            &relay_dh_pk,
        ));

        let nonce = Nonce::from_slice(&enc_meta[..12]);
        let mut pt = Zeroizing::new(enc_meta[12..12 + pt_len].to_vec());
        let tag = Tag::from_slice(&enc_meta[12 + pt_len..]);
        let cipher = ChaCha20Poly1305::new((&*k_i).into());
        let aad = setup_aad(b"DRGHOR03/SETUP", self.id);
        cipher
            .decrypt_in_place_detached(nonce, &aad, &mut pt, tag)
            .map_err(|_| HornetError::SetupMetaAuthFailed)?;

        let meta = SetupMeta::decode(&pt[..SETUP_META_LEN])?;
        if meta.t_end <= meta.t_start {
            return Err(HornetError::InvalidTickRange {
                t_start: meta.t_start,
                t_end: meta.t_end,
            });
        }
        let cur_tick = self.advance_tick_from_clock();
        let max_start = cur_tick.saturating_add(self.max_epoch_lead as u64);
        if (meta.t_start as u64) < cur_tick || (meta.t_start as u64) > max_start {
            return Err(HornetError::StartTickOutOfBounds {
                t_start: meta.t_start,
                current_tick: cur_tick,
                max_epoch_lead: self.max_epoch_lead,
            });
        }
        if let Some(v) = verifier {
            // A pass is spent for good, so not on a circuit the table has no room for.
            if !self.preauth.lock().unwrap_or_else(|e| e.into_inner()).make_room(cur_tick) {
                return Err(HornetError::PreauthTableFull);
            }
            let pass = EpochPass::from_bytes(&pt[SETUP_META_LEN..])?;
            v.verify_and_spend_epoch_pass(&pass, meta.t_end - meta.t_start)?;
        }

        let k_fwd = Zeroizing::new(derive_hop_fwd_key(&k_i));
        let k_bwd = Zeroizing::new(derive_hop_bwd_key(&k_i));

        let fs_fwd = FsPlain {
            k_i: *k_fwd,
            cohort_id: meta.cohort_id,
            t_start: meta.t_start,
            t_end: meta.t_end,
            next_hop_id: meta.next_hop_id,
        };
        let fs_bwd = FsPlain {
            k_i: *k_bwd,
            cohort_id: meta.cohort_id,
            t_start: meta.t_start,
            t_end: meta.t_end,
            next_hop_id: meta.prev_hop_id,
        };
        let sealed_fwd = self.seal_fs(&fs_fwd.encode(), 0)?;
        let sealed_bwd = self.seal_fs(&fs_bwd.encode(), 1)?;

        let mut circuit_tag = [0u8; 16];
        OsRng.fill_bytes(&mut circuit_tag);
        let mut preauth_key = circuit_cookie(&self.sv_current, self.id, &circuit_tag);
        let setup_transcript = setup_transcript_hash(self.id, capsule, enc_meta);
        self.preauth
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .register_with_segments(
                circuit_tag,
                preauth_key,
                sealed_fwd,
                sealed_bwd,
                setup_transcript,
                cur_tick,
                meta.t_start as u64,
            )?;
        let mut reply_nonce = [0u8; 12];
        OsRng.fill_bytes(&mut reply_nonce);
        let mut reply_pt = Zeroizing::new([0u8; SETUP_REPLY_PT_LEN]);
        reply_pt[..FS_SEALED_LEN].copy_from_slice(&sealed_fwd);
        reply_pt[FS_SEALED_LEN..2 * FS_SEALED_LEN].copy_from_slice(&sealed_bwd);
        reply_pt[2 * FS_SEALED_LEN..].copy_from_slice(&preauth_key);
        preauth_key.zeroize();
        let reply_aad = setup_aad(b"DRGHOR03/REPLY", self.id);
        let reply_tag = cipher
            .encrypt_in_place_detached(Nonce::from_slice(&reply_nonce), &reply_aad, &mut *reply_pt)
            .map_err(|_| HornetError::CryptoError)?;
        let mut encrypted_reply = [0u8; SETUP_REPLY_SEALED_LEN];
        encrypted_reply[..12].copy_from_slice(&reply_nonce);
        encrypted_reply[12..12 + SETUP_REPLY_PT_LEN].copy_from_slice(&*reply_pt);
        encrypted_reply[12 + SETUP_REPLY_PT_LEN..].copy_from_slice(reply_tag.as_slice());

        Ok((
            PqSetupHopOutput {
                encrypted_reply,
                meta,
            },
            k_i,
        ))
    }

    /// Decapsulate this relay's hop and unwrap the next hop's in-band setup cell. The returned
    /// reply key stays with the relay only until the downstream reply arrives.
    pub(crate) fn process_nested_setup_cell(
        &self,
        hop_index: u8,
        cell: &[u8],
    ) -> Result<NestedSetupHopOutput, HornetError> {
        self.nested_hop(hop_index, cell, None)
    }

    /// Spend this hop's relay-bound pass and open its separate PayWord
    /// envelope. The operator verifies payment before releasing next_cell.
    pub fn paid_hop(&self, hop_index: u8, cell: &[u8], verifier: &mut RelayStampVerifier) -> Result<NestedSetupHopOutput, HornetError> {
        if verifier.relay_id() != self.id || hop_index as usize >= HOPS { return Err(HornetError::NestedSetupFormat); }
        self.nested_hop(hop_index, cell, Some(verifier))
    }

    fn nested_hop(&self, hop_index: u8, cell: &[u8], verifier: Option<&mut RelayStampVerifier>) -> Result<NestedSetupHopOutput, HornetError> {
        if cell.len() < NESTED_SETUP_HDR_LEN + SETUP_CAPSULE_LEN
            || &cell[..8] != NESTED_SETUP_MAGIC
            || cell[8] != hop_index
            || cell[9..12] != [0u8; 3]
        {
            return Err(HornetError::NestedSetupFormat);
        }
        let meta_len = u32::from_le_bytes(cell[12..16].try_into().unwrap()) as usize;
        let base_len = NESTED_SETUP_HDR_LEN
            .checked_add(SETUP_CAPSULE_LEN)
            .and_then(|n| n.checked_add(meta_len))
            .ok_or(HornetError::NestedSetupFormat)?;
        if base_len > cell.len() {
            return Err(HornetError::NestedSetupFormat);
        }
        let capsule = SetupCapsule::from_bytes(
            &cell[NESTED_SETUP_HDR_LEN..NESTED_SETUP_HDR_LEN + SETUP_CAPSULE_LEN],
        )?;
        let enc_meta = &cell[NESTED_SETUP_HDR_LEN + SETUP_CAPSULE_LEN..base_len];
        let paid = verifier.is_some();
        let (own, setup_key) = self.process_pq_setup_inner(&capsule, enc_meta, verifier)?;
        let mut downstream = &cell[base_len..];
        let mut tick = Zeroizing::new(Vec::new());
        if paid {
            let (sealed, tail) = downstream.split_at_checked(crate::relay_pay::HOP_TICK_ENVELOPE_BYTES + NESTED_SETUP_SEAL_OVERHEAD)
                .ok_or(HornetError::NestedSetupFormat)?;
            let key = nested_setup_key(&setup_key, 2, self.id, hop_index, &capsule, enc_meta);
            *tick = nested_setup_open(&key, sealed)?;
            if !tick.starts_with(&derive_relay_pay_session(&derive_hop_fwd_key(&setup_key))) {
                return Err(HornetError::NestedSetupFormat);
            }
            downstream = tail;
        }
        let next_cell = if usize::from(hop_index) + 1 < HOPS {
            if downstream.len() <= NESTED_SETUP_SEAL_OVERHEAD {
                return Err(HornetError::NestedSetupFormat);
            }
            let key = nested_setup_key(&setup_key, 0, self.id, hop_index, &capsule, enc_meta);
            nested_setup_open(&key, downstream)?
        } else {
            if !downstream.is_empty() {
                return Err(HornetError::NestedSetupFormat);
            }
            Vec::new()
        };
        let reply_key = nested_setup_key(&setup_key, 1, self.id, hop_index, &capsule, enc_meta);
        Ok(NestedSetupHopOutput {
            meta: own.meta, tick,
            own_reply: own.encrypted_reply,
            next_cell,
            reply_key,
        })
    }

    #[inline]
    pub fn process_forward_in_place(
        &self,
        pkt: &mut ForwardPacket,
        tick_seen: &mut TickDedupSet,
    ) -> Result<u32, HornetError> {
        let mut work = Vec::new();
        self.process_forward_scratch(pkt, tick_seen, &mut work)
    }

    #[inline]
    pub fn process_forward_scratch(
        &self,
        pkt: &mut ForwardPacket,
        tick_seen: &mut TickDedupSet,
        work: &mut Vec<u8>,
    ) -> Result<u32, HornetError> {
        self.process_forward_scratch_inner(pkt, Some(tick_seen), work, None)
            .map(|(next_hop, _, _)| next_hop)
    }

    /// [`Self::process_forward_scratch`] for a relay that meters what it forwards: also returns
    /// the circuit's pay-session handle at this hop ([`ClientCircuit::relay_pay_sessions`]),
    /// derived from the hop key only after the packet authenticated.
    #[inline]
    pub fn process_forward_scratch_paid(
        &self,
        pkt: &mut ForwardPacket,
        tick_seen: &mut TickDedupSet,
        work: &mut Vec<u8>,
    ) -> Result<(u32, [u8; 32]), HornetError> {
        let mut session = [0u8; 32];
        let (next_hop, _, _) = self.process_forward_scratch_inner(pkt, Some(tick_seen), work, Some(&mut session))?;
        Ok((next_hop, session))
    }

    #[cfg(test)]
    pub(crate) fn process_forward_scratch_untracked(
        &self,
        pkt: &mut ForwardPacket,
        work: &mut Vec<u8>,
    ) -> Result<(u32, [u8; 16]), HornetError> {
        self.process_forward_scratch_inner(pkt, None, work, None)
            .map(|(next_hop, token, _)| (next_hop, token))
    }

    pub(crate) fn process_forward_scratch_inner(
        &self,
        pkt: &mut ForwardPacket,
        tick_seen: Option<&mut TickDedupSet>,
        work: &mut Vec<u8>,
        pay_session: Option<&mut [u8; 32]>,
    ) -> Result<(u32, [u8; 16], RelayCircuitTag), HornetError> {
        pkt.write_wire(work);
        let out = self.forward_hop(work, tick_seen, pay_session)?;
        read_wire_back(work, &mut pkt.iv, &mut pkt.ahdr, &mut pkt.payload);
        Ok(out)
    }

    /// Process one hop of a [`ForwardPacket`] on its wire bytes, in place: nothing is allocated,
    /// and only the header moves. On an error the bytes are unchanged. Returns the next hop.
    pub fn process_forward_wire(&self, wire: &mut [u8], tick_seen: &mut TickDedupSet) -> Result<u32, HornetError> {
        self.forward_hop(wire, Some(tick_seen), None).map(|(next_hop, _, _)| next_hop)
    }

    /// The forward hop: open this relay's segment, authenticate and decrypt everything behind it,
    /// shift the header by one slot and fill the freed one with pseudorandom padding.
    pub(crate) fn forward_hop(
        &self,
        wire: &mut [u8],
        tick_seen: Option<&mut TickDedupSet>,
        pay_session: Option<&mut [u8; 32]>,
    ) -> Result<(u32, [u8; 16], RelayCircuitTag), HornetError> {
        if wire.len() < FWD_WIRE_HDR_LEN {
            return Err(HornetError::TruncatedWirePacket { have: wire.len(), min: FWD_WIRE_HDR_LEN });
        }
        let _ = self.advance_tick_from_clock();
        let (tick_id, cohort_id, iv) = wire_prefix(wire);
        let (head, sealed) = wire.split_at_mut(WIRE_PREFIX_LEN + FWD_SLOT_LEN);
        let slot = &head[WIRE_PREFIX_LEN..];
        let (fs, circuit) = self.open_fs_wire(&slot[..FS_WIRE_LEN], 0, tick_id, cohort_id, &iv)?;
        let tick_token = fs.check(tick_id, cohort_id, 0, tick_seen.as_deref())?;

        let mut flags = [0u8; 4];
        flags.copy_from_slice(&slot[FS_WIRE_LEN + 16..]);
        ChaCha20Poly1305::new((&fs.k_i).into())
            .decrypt_in_place_detached(
                Nonce::from_slice(&fwd_nonce(tick_id, &iv)),
                &packet_aad(0, tick_id, cohort_id, flags),
                sealed,
                Tag::from_slice(&slot[FS_WIRE_LEN..FS_WIRE_LEN + 16]),
            )
            .map_err(|_| HornetError::ActiveTaggingRejected)?;

        if let Some(seen) = tick_seen {
            // Not seen by `check` above, and nothing else holds the set.
            seen.insert(&tick_token);
        }
        if self.tick_clock.is_none() {
            let _ = self.advance_tick(tick_id);
        }
        shift_wire_header::<FWD_SLOT_LEN>(
            wire,
            FWD_AHDR_LEN,
            &prg_pad_fwd(&fs.k_i, tick_id, &iv),
            &derive_next_iv(&fs.k_i, &iv),
        );
        if let Some(out) = pay_session {
            *out = derive_relay_pay_session(&fs.k_i);
        }
        Ok((fs.next_hop_id, tick_token, circuit))
    }

    #[inline]
    pub fn process_backward_in_place(&self, pkt: &mut BackwardPacket) -> Result<u32, HornetError> {
        self.process_backward_inner(pkt, None).map(|(next_hop, _)| next_hop)
    }

    #[inline]
    pub fn process_backward_in_place_dedup(
        &self,
        pkt: &mut BackwardPacket,
        tick_seen: &mut TickDedupSet,
    ) -> Result<u32, HornetError> {
        self.process_backward_inner(pkt, Some(tick_seen))
            .map(|(next_hop, _)| next_hop)
    }

    /// One backward hop; also returns this relay's [`RelayCircuitTag`] for the packet's circuit,
    /// the same tag its forward packets resolve to here.
    #[inline]
    pub(crate) fn process_backward_inner(
        &self,
        pkt: &mut BackwardPacket,
        tick_seen: Option<&mut TickDedupSet>,
    ) -> Result<(u32, RelayCircuitTag), HornetError> {
        let _ = self.advance_tick_from_clock();
        let (fs, circuit) = self.open_fs_wire(
            &pkt.ahdr[..FS_WIRE_LEN],
            1,
            pkt.tick_id,
            pkt.cohort_id,
            &pkt.iv,
        )?;
        let tick_token = fs.check(pkt.tick_id, pkt.cohort_id, 1, tick_seen.as_deref())?;
        let want = bwd_header_mac(&fs.k_i, pkt.tick_id, &pkt.iv, &pkt.ahdr[FS_WIRE_LEN + BWD_MAC_LEN..]);
        if !tags_equal_ct(&want, &pkt.ahdr[FS_WIRE_LEN..FS_WIRE_LEN + BWD_MAC_LEN]) {
            return Err(HornetError::ActiveTaggingRejected);
        }
        let auth = open_bwd_hop_auth(
            &fs.k_i,
            pkt.tick_id,
            pkt.cohort_id,
            &pkt.iv,
            &pkt.ahdr[BWD_AUTH_AT..BWD_FLAGS_AT],
        )?;
        let actual = polyval_tag(&auth.h_key, &pkt.payload);
        let mut expected = pkt.payload_tags[0];
        for ((t, mask), delta) in expected.iter_mut().zip(auth.mask).zip(auth.delta) {
            *t ^= mask ^ delta;
        }
        // This check intentionally precedes both stream-layer removal and forwarding: a single
        // flipped ciphertext bit between R3 and R2 is rejected by R2 itself.
        if !tags_equal_ct(&actual, &expected) {
            return Err(HornetError::ActiveTaggingRejected);
        }
        if let Some(seen) = tick_seen {
            if !seen.insert(&tick_token) {
                return Err(HornetError::DuplicateSlotInTick);
            }
        }
        if self.tick_clock.is_none() {
            let _ = self.advance_tick(pkt.tick_id);
        }
        let nonce = bwd_nonce(pkt.tick_id, &pkt.iv);
        let mut cipher = ChaCha20::new((&fs.k_i).into(), (&nonce).into());
        cipher.apply_keystream(&mut pkt.ahdr[BWD_SLOT_LEN..]);
        cipher.apply_keystream(&mut pkt.payload);
        pkt.payload_tags.copy_within(1.., 0);
        pkt.payload_tags[HOPS - 1].fill(0);

        let rest_len = BWD_AHDR_LEN - BWD_SLOT_LEN;
        pkt.ahdr.copy_within(BWD_SLOT_LEN.., 0);
        let pad = prg_pad_bwd(&fs.k_i, pkt.tick_id, &pkt.iv);
        pkt.ahdr[rest_len..].copy_from_slice(&pad);
        pkt.iv = derive_next_iv(&fs.k_i, &pkt.iv);
        Ok((fs.next_hop_id, circuit))
    }

    /// Process one hop of a compact label-switched [`CompactForwardPacket`] (`132 B` header, zero
    /// `ML-KEM-768` operations on the data path).
    #[inline]
    pub fn process_compact_forward_in_place(
        &self,
        pkt: &mut CompactForwardPacket,
        tick_seen: &mut TickDedupSet,
    ) -> Result<u32, HornetError> {
        let mut work = Vec::new();
        self.process_compact_forward_scratch(pkt, Some(tick_seen), &mut work)
            .map(|(next_hop, _, _)| next_hop)
    }

    pub(crate) fn process_compact_forward_scratch(
        &self,
        pkt: &mut CompactForwardPacket,
        tick_seen: Option<&mut TickDedupSet>,
        work: &mut Vec<u8>,
    ) -> Result<(u32, [u8; 16], RelayCircuitTag), HornetError> {
        pkt.write_wire(work);
        let out = self.compact_forward_hop(work, tick_seen)?;
        read_wire_back(work, &mut pkt.iv, &mut pkt.ahdr, &mut pkt.payload);
        Ok(out)
    }

    /// [`Self::process_forward_wire`] for a [`CompactForwardPacket`].
    pub fn process_compact_forward_wire(
        &self,
        wire: &mut [u8],
        tick_seen: &mut TickDedupSet,
    ) -> Result<u32, HornetError> {
        self.compact_forward_hop(wire, Some(tick_seen)).map(|(next_hop, _, _)| next_hop)
    }

    fn compact_forward_hop(
        &self,
        wire: &mut [u8],
        tick_seen: Option<&mut TickDedupSet>,
    ) -> Result<(u32, [u8; 16], RelayCircuitTag), HornetError> {
        if wire.len() < COMPACT_FWD_WIRE_HDR_LEN {
            return Err(HornetError::TruncatedWirePacket { have: wire.len(), min: COMPACT_FWD_WIRE_HDR_LEN });
        }
        let _ = self.advance_tick_from_clock();
        let (tick_id, cohort_id, iv) = wire_prefix(wire);
        let (head, sealed) = wire.split_at_mut(WIRE_PREFIX_LEN + COMPACT_FWD_SLOT_LEN);
        let slot = &head[WIRE_PREFIX_LEN..];
        let mut label = [0u8; COMPACT_LABEL_LEN];
        label.copy_from_slice(&slot[..COMPACT_LABEL_LEN]);
        let (fs, circuit_tag, setup_transcript) = self.open_compact_label(&label, 0, tick_id)?;
        let tick_token = fs.check(tick_id, cohort_id, 0, tick_seen.as_deref())?;

        let mut flags = [0u8; 4];
        flags.copy_from_slice(&slot[COMPACT_LABEL_LEN + 16..]);
        let k_cf = compact_fwd_hop_key(&fs.k_i, &setup_transcript);
        ChaCha20Poly1305::new((&*k_cf).into())
            .decrypt_in_place_detached(
                Nonce::from_slice(&fwd_nonce(tick_id, &iv)),
                &compact_fwd_aad(tick_id, cohort_id, flags, &label),
                sealed,
                Tag::from_slice(&slot[COMPACT_LABEL_LEN..COMPACT_LABEL_LEN + 16]),
            )
            .map_err(|_| HornetError::ActiveTaggingRejected)?;

        if let Some(seen) = tick_seen {
            seen.insert(&tick_token);
        }
        self.record_compact_use(&circuit_tag, tick_id);
        shift_wire_header::<COMPACT_FWD_SLOT_LEN>(
            wire,
            COMPACT_FWD_AHDR_LEN,
            &prg_pad_compact_fwd(&k_cf, tick_id, &iv),
            &derive_next_iv(&fs.k_i, &iv),
        );
        Ok((fs.next_hop_id, tick_token, RelayCircuitTag(circuit_tag)))
    }

    /// Count an authenticated compact packet and keep its circuit from being evicted as idle.
    fn record_compact_use(&self, circuit_tag: &[u8; 16], tick_id: u64) {
        let now = self.current_tick();
        self.preauth.lock().unwrap_or_else(|e| e.into_inner()).touch_used(circuit_tag, tick_id, now);
        self.compact_label_lookups.fetch_add(1, Ordering::Relaxed);
        if self.tick_clock.is_none() {
            let _ = self.advance_tick(tick_id);
        }
    }

    /// Process one hop of an affine-compiled `POLYVAL` return packet (`108 B` 1-MAC / `156 B` 2-MAC
    /// header, zero `ML-KEM-768` operations on the data path).
    #[inline]
    pub fn process_affine_backward_in_place(
        &self,
        pkt: &mut AffineBackwardPacket,
    ) -> Result<u32, HornetError> {
        self.process_affine_backward_inner(pkt, None)
            .map(|(next_hop, _)| next_hop)
    }

    /// Process one hop of an affine-compiled `POLYVAL` return packet with per-tick replay
    /// deduplication (enforcing at most one admitted packet per circuit row and tick).
    #[inline]
    pub fn process_affine_backward_in_place_dedup(
        &self,
        pkt: &mut AffineBackwardPacket,
        tick_seen: &mut TickDedupSet,
    ) -> Result<u32, HornetError> {
        self.process_affine_backward_inner(pkt, Some(tick_seen))
            .map(|(next_hop, _)| next_hop)
    }

    pub(crate) fn process_affine_backward_inner(
        &self,
        pkt: &mut AffineBackwardPacket,
        tick_seen: Option<&mut TickDedupSet>,
    ) -> Result<(u32, RelayCircuitTag), HornetError> {
        let _ = self.advance_tick_from_clock();
        let slot_len = pkt.mode.slot_len();
        let slots_len = HOPS * slot_len;
        if pkt.header_slots.len() != slots_len {
            return Err(HornetError::TruncatedWirePacket {
                have: AFFINE_BWD_PREFIX_LEN + pkt.header_slots.len(),
                min: pkt.mode.header_len(),
            });
        }
        let mut label = [0u8; COMPACT_LABEL_LEN];
        label.copy_from_slice(&pkt.header_slots[..COMPACT_LABEL_LEN]);
        let (fs, circuit_tag, setup_transcript) = self.open_compact_label(&label, 1, pkt.tick_id)?;
        let tick_token = fs.check(pkt.tick_id, pkt.cohort_id, 1, tick_seen.as_deref())?;

        let hop = derive_affine_bwd_hop(
            &fs.k_i,
            &setup_transcript,
            pkt.mode,
            pkt.payload.len(),
            pkt.cohort_id,
            pkt.tick_id,
        );
        let tail = &pkt.header_slots[slot_len..];
        let mut all_ok = true;
        for j in 0..pkt.mode.macs_per_hop() {
            let mut expected = polyval_affine_c(
                &hop.h_keys[j],
                pkt.tick_id,
                pkt.cohort_id,
                pkt.mode,
                &label,
                tail,
                &pkt.payload,
            );
            for (e, b) in expected.iter_mut().zip(hop.b_masks[j]) {
                *e ^= b;
            }
            let tag_at = COMPACT_LABEL_LEN + j * 16;
            let got = &pkt.header_slots[tag_at..tag_at + 16];
            all_ok &= tags_equal_ct(&expected, got);
        }
        // Reject BEFORE transforming, touching LRU, advancing clock, or marking dedup spent.
        if !all_ok {
            return Err(HornetError::ActiveTaggingRejected);
        }

        if let Some(seen) = tick_seen {
            if !seen.insert(&tick_token) {
                return Err(HornetError::DuplicateSlotInTick);
            }
        }
        self.record_compact_use(&circuit_tag, pkt.tick_id);

        // Shift off hop i's slot, XOR the two remaining slots and payload with the per-hop stream,
        // and append this hop's derived dummy slot before the payload.
        let tail_len = 2 * slot_len;
        pkt.header_slots.copy_within(slot_len.., 0);
        let nonce = [0u8; 12];
        let mut cipher = ChaCha20::new((&*hop.stream_key).into(), (&nonce).into());
        cipher.apply_keystream(&mut pkt.header_slots[..tail_len]);
        cipher.apply_keystream(&mut pkt.payload);
        pkt.header_slots[tail_len..].copy_from_slice(&hop.dummy_slot);
        Ok((fs.next_hop_id, RelayCircuitTag(circuit_tag)))
    }
}

/// Output produced by one relay hop during 1-RTT post-quantum setup.
#[derive(Clone, Debug)]
pub struct PqSetupHopOutput {
    pub encrypted_reply: [u8; SETUP_REPLY_SEALED_LEN],
    pub meta: SetupMeta,
}

/// Relay-local nested setup state. It is consumed as soon as the downstream setup reply is sealed.
pub struct NestedSetupHopOutput {
    pub meta: SetupMeta,
    pub tick: Zeroizing<Vec<u8>>,
    own_reply: [u8; SETUP_REPLY_SEALED_LEN],
    pub next_cell: Vec<u8>,
    reply_key: Zeroizing<[u8; 32]>,
}

impl NestedSetupHopOutput {
    pub fn seal_reply(self, downstream_reply: &[u8]) -> Result<Vec<u8>, HornetError> {
        let mut plain = Zeroizing::new(Vec::with_capacity(
            SETUP_REPLY_SEALED_LEN + downstream_reply.len(),
        ));
        plain.extend_from_slice(&self.own_reply);
        plain.extend_from_slice(downstream_reply);
        nested_setup_seal(&self.reply_key, &plain)
    }
}

/// A relay's own handle for one circuit: the random tag it registered at setup, keyed in its
/// pre-screen table for both directions. Never leaves the relay; it only names what the relay
/// already links (both `FS` directions of a circuit open under that circuit's one cookie).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct RelayCircuitTag([u8; 16]);

struct FsPlain {
    k_i: [u8; 32],
    cohort_id: u32,
    t_start: u32,
    t_end: u32,
    next_hop_id: u32,
}

impl Drop for FsPlain {
    fn drop(&mut self) {
        self.k_i.zeroize();
    }
}

impl FsPlain {
    /// Check a packet's cohort and tick against this segment, and that its circuit has sent no
    /// packet in direction `dir` this tick; returns the token that records it.
    fn check(
        &self,
        tick_id: u64,
        cohort_id: u32,
        dir: u8,
        tick_seen: Option<&TickDedupSet>,
    ) -> Result<[u8; 16], HornetError> {
        if cohort_id != self.cohort_id {
            return Err(HornetError::CohortMismatch { have: cohort_id, want: self.cohort_id });
        }
        if tick_id < u64::from(self.t_start) || tick_id >= u64::from(self.t_end) {
            return Err(HornetError::TickOutOfRange { tick: tick_id, t_start: self.t_start, t_end: self.t_end });
        }
        let token = derive_tick_slot_token(&self.k_i, dir, tick_id);
        if tick_seen.is_some_and(|seen| seen.contains(&token)) {
            return Err(HornetError::DuplicateSlotInTick);
        }
        Ok(token)
    }

    fn encode(&self) -> [u8; FS_PT_LEN] {
        let mut b = [0u8; FS_PT_LEN];
        b[0..32].copy_from_slice(&self.k_i);
        b[32..36].copy_from_slice(&self.cohort_id.to_le_bytes());
        b[36..40].copy_from_slice(&self.t_start.to_le_bytes());
        b[40..44].copy_from_slice(&self.t_end.to_le_bytes());
        b[44..48].copy_from_slice(&self.next_hop_id.to_le_bytes());
        b
    }

    fn decode(b: &[u8; FS_PT_LEN]) -> Self {
        let mut k_i = [0u8; 32];
        k_i.copy_from_slice(&b[0..32]);
        Self {
            k_i,
            cohort_id: u32::from_le_bytes(b[32..36].try_into().unwrap()),
            t_start: u32::from_le_bytes(b[36..40].try_into().unwrap()),
            t_end: u32::from_le_bytes(b[40..44].try_into().unwrap()),
            next_hop_id: u32::from_le_bytes(b[44..48].try_into().unwrap()),
        }
    }
}

/// Routing and epoch metadata sealed inside each hop's post-quantum setup envelope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SetupMeta {
    pub cohort_id: u32,
    pub t_start: u32,
    pub t_end: u32,
    pub next_hop_id: u32,
    pub prev_hop_id: u32,
}

impl SetupMeta {
    fn encode(&self) -> [u8; SETUP_META_LEN] {
        let mut b = [0u8; SETUP_META_LEN];
        b[0..4].copy_from_slice(&self.cohort_id.to_le_bytes());
        b[4..8].copy_from_slice(&self.t_start.to_le_bytes());
        b[8..12].copy_from_slice(&self.t_end.to_le_bytes());
        b[12..16].copy_from_slice(&self.next_hop_id.to_le_bytes());
        b[16..20].copy_from_slice(&self.prev_hop_id.to_le_bytes());
        b
    }

    fn decode(b: &[u8]) -> Result<Self, HornetError> {
        if b.len() != SETUP_META_LEN {
            return Err(HornetError::SetupMetaTruncated);
        }
        Ok(Self {
            cohort_id: u32::from_le_bytes(b[0..4].try_into().unwrap()),
            t_start: u32::from_le_bytes(b[4..8].try_into().unwrap()),
            t_end: u32::from_le_bytes(b[8..12].try_into().unwrap()),
            next_hop_id: u32::from_le_bytes(b[12..16].try_into().unwrap()),
            prev_hop_id: u32::from_le_bytes(b[16..20].try_into().unwrap()),
        })
    }
}

/// Bytes before the header of a forward packet: `tick_id(8) || cohort_id(4) || iv(12)`.
const WIRE_PREFIX_LEN: usize = 8 + 4 + 12;

/// The prefix of a forward packet at least [`WIRE_PREFIX_LEN`] long.
fn wire_prefix(wire: &[u8]) -> (u64, u32, [u8; 12]) {
    let mut tick = [0u8; 8];
    let mut cohort = [0u8; 4];
    let mut iv = [0u8; 12];
    tick.copy_from_slice(&wire[..8]);
    cohort.copy_from_slice(&wire[8..12]);
    iv.copy_from_slice(&wire[12..24]);
    (u64::from_le_bytes(tick), u32::from_le_bytes(cohort), iv)
}

/// Drop the first `S`-byte slot of a forward packet's `ahdr_len`-byte header, put `pad` in the
/// last one, and replace the iv.
fn shift_wire_header<const S: usize>(wire: &mut [u8], ahdr_len: usize, pad: &[u8; S], iv: &[u8; 12]) {
    let end = WIRE_PREFIX_LEN + ahdr_len;
    wire.copy_within(WIRE_PREFIX_LEN + S..end, WIRE_PREFIX_LEN);
    wire[end - S..end].copy_from_slice(pad);
    wire[12..24].copy_from_slice(iv);
}

fn write_forward_wire(out: &mut Vec<u8>, tick_id: u64, cohort_id: u32, iv: &[u8; 12], ahdr: &[u8], payload: &[u8]) {
    out.clear();
    out.reserve(WIRE_PREFIX_LEN + ahdr.len() + payload.len());
    out.extend_from_slice(&tick_id.to_le_bytes());
    out.extend_from_slice(&cohort_id.to_le_bytes());
    out.extend_from_slice(iv);
    out.extend_from_slice(ahdr);
    out.extend_from_slice(payload);
}

/// Copy the fields a hop changes back from the wire form.
fn read_wire_back(wire: &[u8], iv: &mut [u8; 12], ahdr: &mut [u8], payload: &mut [u8]) {
    iv.copy_from_slice(&wire[12..24]);
    let (header, body) = wire[WIRE_PREFIX_LEN..].split_at(ahdr.len());
    ahdr.copy_from_slice(header);
    payload.copy_from_slice(body);
}

/// Forward onion packet (`3,672 B` header + fixed-size cell payload).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ForwardPacket {
    pub tick_id: u64,
    pub cohort_id: u32,
    pub iv: [u8; 12],
    pub ahdr: [u8; FWD_AHDR_LEN],
    pub payload: Vec<u8>,
}

impl ForwardPacket {
    pub fn to_wire(&self) -> Vec<u8> {
        let mut out = Vec::new();
        self.write_wire(&mut out);
        out
    }

    /// Replace the contents of `out` with this packet's wire bytes.
    pub fn write_wire(&self, out: &mut Vec<u8>) {
        write_forward_wire(out, self.tick_id, self.cohort_id, &self.iv, &self.ahdr, &self.payload);
    }

    pub(crate) fn write_header(&self, out: &mut Vec<u8>) {
        write_forward_wire(out, self.tick_id, self.cohort_id, &self.iv, &self.ahdr, &[]);
    }

    pub(crate) fn update_from_hop(&mut self, wire: &[u8]) {
        read_wire_back(wire, &mut self.iv, &mut self.ahdr, &mut self.payload);
    }

    pub fn from_wire(buf: &[u8]) -> Result<Self, HornetError> {
        if buf.len() < FWD_WIRE_HDR_LEN {
            return Err(HornetError::TruncatedWirePacket {
                have: buf.len(),
                min: FWD_WIRE_HDR_LEN,
            });
        }
        let tick_id = u64::from_le_bytes(buf[0..8].try_into().unwrap());
        let cohort_id = u32::from_le_bytes(buf[8..12].try_into().unwrap());
        let mut iv = [0u8; 12];
        iv.copy_from_slice(&buf[12..24]);
        let mut ahdr = [0u8; FWD_AHDR_LEN];
        ahdr.copy_from_slice(&buf[24..24 + FWD_AHDR_LEN]);
        Ok(Self {
            tick_id,
            cohort_id,
            iv,
            ahdr,
            payload: buf[FWD_WIRE_HDR_LEN..].to_vec(),
        })
    }

    /// Build a single-hop cover packet targeted at exit relay `R_3`, freshly re-sealing `fs_cover`
    /// under FIPS 203 `ML-KEM-768` to `r3_pk.mlkem768_ek` with `r3_preauth_key` so cover frames on
    /// `R_2 -> R_3` pass `R_3`'s `O(1)` symmetric pre-screen and remain MLWE-indistinguishable.
    #[allow(clippy::too_many_arguments)]
    pub fn try_build_exit_cover(
        tick_id: u64,
        cohort_id: u32,
        r3_pk: &RelayOnionPublicKey,
        r3_preauth_key: &[u8; 32],
        k_cover: &[u8; 32],
        fs_cover: &[u8; FS_SEALED_LEN],
        cover_payload: &[u8],
    ) -> Result<Self, HornetError> {
        let mut iv = [0u8; 12];
        OsRng.fill_bytes(&mut iv);
        let nonce = fwd_nonce(tick_id, &iv);
        let flags = [0u8; 4];
        let aad = packet_aad(0, tick_id, cohort_id, flags);

        let rest_len = FWD_AHDR_LEN - FWD_SLOT_LEN;
        let mut work = vec![0u8; rest_len + cover_payload.len()];
        OsRng.fill_bytes(&mut work[..rest_len]);
        work[rest_len..].copy_from_slice(cover_payload);

        let cipher = ChaCha20Poly1305::new(k_cover.into());
        let tag = cipher
            .encrypt_in_place_detached(Nonce::from_slice(&nonce), &aad, &mut work)
            .map_err(|_| HornetError::CryptoError)?;

        let wire_fs = seal_fs_wire(
            &r3_pk.mlkem768_ek,
            r3_preauth_key,
            fs_cover,
            0,
            tick_id,
            cohort_id,
            &iv,
        )?;
        let mut ahdr = [0u8; FWD_AHDR_LEN];
        ahdr[..FS_WIRE_LEN].copy_from_slice(&wire_fs);
        ahdr[FS_WIRE_LEN..FS_WIRE_LEN + 16].copy_from_slice(tag.as_slice());
        ahdr[FS_WIRE_LEN + 16..FWD_SLOT_LEN].copy_from_slice(&flags);
        ahdr[FWD_SLOT_LEN..].copy_from_slice(&work[..rest_len]);

        Ok(Self {
            tick_id,
            cohort_id,
            iv,
            ahdr,
            payload: work[rest_len..].to_vec(),
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub fn build_exit_cover(
        tick_id: u64,
        cohort_id: u32,
        r3_pk: &RelayOnionPublicKey,
        r3_preauth_key: &[u8; 32],
        k_cover: &[u8; 32],
        fs_cover: &[u8; FS_SEALED_LEN],
        cover_payload: &[u8],
    ) -> Self {
        Self::try_build_exit_cover(
            tick_id,
            cohort_id,
            r3_pk,
            r3_preauth_key,
            k_cover,
            fs_cover,
            cover_payload,
        )
        .expect("enc exit cover")
    }
}

/// Backward `SURB-AHDR` return packet with fixed-size cell payload and three masked POLYVAL tags.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BackwardPacket {
    pub tick_id: u64,
    pub cohort_id: u32,
    pub iv: [u8; 12],
    pub ahdr: [u8; BWD_AHDR_LEN],
    /// Exit-to-entry order. Each honest relay consumes tag zero and shifts the remainder.
    pub payload_tags: [[u8; 16]; HOPS],
    pub payload: Vec<u8>,
}

impl BackwardPacket {
    pub fn to_wire(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(BWD_WIRE_HDR_LEN + self.payload.len());
        self.write_header(&mut out);
        out.extend_from_slice(&self.payload);
        out
    }

    pub(crate) fn write_header(&self, out: &mut Vec<u8>) {
        out.clear();
        out.reserve(BWD_WIRE_HDR_LEN);
        out.extend_from_slice(&self.tick_id.to_le_bytes());
        out.extend_from_slice(&self.cohort_id.to_le_bytes());
        out.extend_from_slice(&self.iv);
        out.extend_from_slice(&self.ahdr);
        out.extend_from_slice(self.payload_tags.as_flattened());
    }

    pub fn from_wire(buf: &[u8]) -> Result<Self, HornetError> {
        if buf.len() < BWD_WIRE_HDR_LEN {
            return Err(HornetError::TruncatedWirePacket {
                have: buf.len(),
                min: BWD_WIRE_HDR_LEN,
            });
        }
        let tick_id = u64::from_le_bytes(buf[0..8].try_into().unwrap());
        let cohort_id = u32::from_le_bytes(buf[8..12].try_into().unwrap());
        let mut iv = [0u8; 12];
        iv.copy_from_slice(&buf[12..24]);
        let mut ahdr = [0u8; BWD_AHDR_LEN];
        ahdr.copy_from_slice(&buf[24..24 + BWD_AHDR_LEN]);
        let tags_at = 24 + BWD_AHDR_LEN;
        let mut payload_tags = [[0u8; 16]; HOPS];
        for (i, tag) in payload_tags.iter_mut().enumerate() {
            let at = tags_at + i * 16;
            tag.copy_from_slice(&buf[at..at + 16]);
        }
        Ok(Self {
            tick_id,
            cohort_id,
            iv,
            ahdr,
            payload_tags,
            payload: buf[BWD_WIRE_HDR_LEN..].to_vec(),
        })
    }
}

/// Self-contained `SURB-AHDR` return envelope embedded inside a forward request.
/// The worker derives its tag keys from `reply_key`; each relay's `delta_i` remains sealed in its
/// own backward AHDR slot.
///
/// Single use: the end-to-end nonce is fixed by `(tick_id, iv_2)`, so sealing consumes `self`.
#[derive(Clone, PartialEq, Eq)]
pub struct SurbEnvelope {
    pub ahdr_bwd: [u8; BWD_AHDR_LEN],
    pub iv_2: [u8; 12],
    pub reply_key: [u8; 32],
    reply_payload_len: u64,
}

/// Without the keys.
impl fmt::Debug for SurbEnvelope {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SurbEnvelope").finish_non_exhaustive()
    }
}

impl Drop for SurbEnvelope {
    fn drop(&mut self) {
        self.reply_key.zeroize();
    }
}

impl SurbEnvelope {
    pub fn to_bytes(&self) -> [u8; SURB_ENVELOPE_LEN] {
        let mut out = [0u8; SURB_ENVELOPE_LEN];
        out[..BWD_AHDR_LEN].copy_from_slice(&self.ahdr_bwd);
        out[BWD_AHDR_LEN..BWD_AHDR_LEN + 12].copy_from_slice(&self.iv_2);
        let key_at = BWD_AHDR_LEN + 12;
        out[key_at..key_at + 32].copy_from_slice(&self.reply_key);
        out[key_at + 32..].copy_from_slice(&self.reply_payload_len.to_le_bytes());
        out
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, HornetError> {
        if b.len() != SURB_ENVELOPE_LEN {
            return Err(HornetError::TruncatedWirePacket {
                have: b.len(),
                min: SURB_ENVELOPE_LEN,
            });
        }
        let mut ahdr_bwd = [0u8; BWD_AHDR_LEN];
        ahdr_bwd.copy_from_slice(&b[..BWD_AHDR_LEN]);
        let mut iv_2 = [0u8; 12];
        iv_2.copy_from_slice(&b[BWD_AHDR_LEN..BWD_AHDR_LEN + 12]);
        let key_at = BWD_AHDR_LEN + 12;
        let mut reply_key = [0u8; 32];
        reply_key.copy_from_slice(&b[key_at..key_at + 32]);
        let reply_payload_len = u64::from_le_bytes(b[key_at + 32..].try_into().unwrap());
        Ok(Self {
            ahdr_bwd,
            iv_2,
            reply_key,
            reply_payload_len,
        })
    }

    /// Consumes the envelope, so one SURB can seal at most one reply:
    ///
    /// ```
    /// # use dregg_onion::hornet::SurbEnvelope;
    /// fn once(env: SurbEnvelope) {
    ///     let _a = env.try_seal_reply(1, 1, b"first");
    /// }
    /// ```
    ///
    /// ```compile_fail
    /// # use dregg_onion::hornet::SurbEnvelope;
    /// fn twice(env: SurbEnvelope) {
    ///     let _a = env.try_seal_reply(1, 1, b"first");
    ///     let _b = env.try_seal_reply(1, 1, b"second");
    /// }
    /// ```
    pub fn try_seal_reply(
        self,
        tick_id: u64,
        cohort_id: u32,
        plaintext_reply: &[u8],
    ) -> Result<BackwardPacket, HornetError> {
        let want_len = usize::try_from(self.reply_payload_len)
            .map_err(|_| HornetError::SurbReplyLengthMismatch { have: usize::MAX, want: usize::MAX })?;
        let have_len = plaintext_reply.len().saturating_add(SURB_E2E_TAG_LEN);
        if have_len != want_len {
            return Err(HornetError::SurbReplyLengthMismatch { have: have_len, want: want_len });
        }
        let nonce = surb_e2e_nonce(tick_id, &self.iv_2);
        let aad = surb_e2e_aad(tick_id, cohort_id);
        let mut buf = plaintext_reply.to_vec();
        let cipher = ChaCha20Poly1305::new((&self.reply_key).into());
        let tag = cipher
            .encrypt_in_place_detached(Nonce::from_slice(&nonce), &aad, &mut buf)
            .map_err(|_| HornetError::CryptoError)?;
        buf.extend_from_slice(tag.as_slice());
        let mut payload_tags = [[0u8; 16]; HOPS];
        for i in 0..HOPS {
            let (h_key, mask) = bwd_worker_auth(&self.reply_key, i);
            let mut tag = polyval_tag(&h_key, &buf);
            for (t, m) in tag.iter_mut().zip(mask) {
                *t ^= m;
            }
            payload_tags[HOPS - 1 - i] = tag;
        }
        Ok(BackwardPacket {
            tick_id,
            cohort_id,
            iv: self.iv_2,
            ahdr: self.ahdr_bwd,
            payload_tags,
            payload: buf,
        })
    }

    pub fn seal_reply(
        self,
        tick_id: u64,
        cohort_id: u32,
        plaintext_reply: &[u8],
    ) -> BackwardPacket {
        self.try_seal_reply(tick_id, cohort_id, plaintext_reply)
            .expect("seal SURB E2E reply")
    }
}

/// Client-retained state for unwrapping one `SURB-AHDR` reply.
#[derive(Clone)]
pub struct SurbState {
    pub tick_id: u64,
    pub iv_2: [u8; 12],
    reply_key: [u8; 32],
}

impl Drop for SurbState {
    fn drop(&mut self) {
        self.reply_key.zeroize();
    }
}

// ============================================================================
// Compact Label-Switched Forward & Triangular Affine-Compiled POLYVAL Return Onions
// ============================================================================

/// Security profile for triangular affine-compiled `POLYVAL` return onions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum AffineSurbMode {
    /// 1 independent nonzero `POLYVAL` key/tag per hop (`180 B` envelope, `108 B` reply header;
    /// `21.6x` smaller than stateless `3,892 B` `SurbEnvelope`).
    SingleMac = 1,
    /// 2 independent nonzero `POLYVAL` keys/tags per hop (`276 B` envelope, `156 B` reply header;
    /// `14.1x` smaller; full >=128-bit classical integrity against degree-`d` multi-attempt bounds).
    DualMac = 2,
}

impl AffineSurbMode {
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v {
            1 => Some(Self::SingleMac),
            2 => Some(Self::DualMac),
            _ => None,
        }
    }

    pub const fn macs_per_hop(self) -> usize {
        match self {
            Self::SingleMac => 1,
            Self::DualMac => 2,
        }
    }

    /// Bytes per hop slot on the reply wire: `16 B` lookup label + `16 * M B` POLYVAL tags.
    pub const fn slot_len(self) -> usize {
        match self {
            Self::SingleMac => AFFINE_BWD_SLOT_LEN_1MAC,
            Self::DualMac => AFFINE_BWD_SLOT_LEN_2MAC,
        }
    }

    /// Reply packet wire header bytes: `12 B` `(tick_id, cohort_id)` prefix + `3 * slot_len`.
    pub const fn header_len(self) -> usize {
        match self {
            Self::SingleMac => AFFINE_BWD_HDR_LEN_1MAC,
            Self::DualMac => AFFINE_BWD_HDR_LEN_2MAC,
        }
    }

    /// Serialized [`AffineSurbEnvelope`] length (`180 B` 1-MAC / `276 B` 2-MAC, including `cohort_id`).
    pub const fn envelope_len(self) -> usize {
        match self {
            Self::SingleMac => AFFINE_SURB_LEN_1MAC,
            Self::DualMac => AFFINE_SURB_LEN_2MAC,
        }
    }
}

/// Compact stateful label-switched forward packet (`132 B` wire header, zero per-packet ML-KEM ops).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompactForwardPacket {
    pub tick_id: u64,
    pub cohort_id: u32,
    pub iv: [u8; 12],
    pub ahdr: [u8; COMPACT_FWD_AHDR_LEN],
    pub payload: Vec<u8>,
}

impl CompactForwardPacket {
    pub fn to_wire(&self) -> Vec<u8> {
        let mut out = Vec::new();
        self.write_wire(&mut out);
        out
    }

    /// Replace the contents of `out` with this packet's wire bytes.
    pub fn write_wire(&self, out: &mut Vec<u8>) {
        write_forward_wire(out, self.tick_id, self.cohort_id, &self.iv, &self.ahdr, &self.payload);
    }

    pub fn from_wire(buf: &[u8]) -> Result<Self, HornetError> {
        if buf.len() < COMPACT_FWD_WIRE_HDR_LEN {
            return Err(HornetError::TruncatedWirePacket {
                have: buf.len(),
                min: COMPACT_FWD_WIRE_HDR_LEN,
            });
        }
        let tick_id = u64::from_le_bytes(buf[0..8].try_into().unwrap());
        let cohort_id = u32::from_le_bytes(buf[8..12].try_into().unwrap());
        let mut iv = [0u8; 12];
        iv.copy_from_slice(&buf[12..24]);
        let mut ahdr = [0u8; COMPACT_FWD_AHDR_LEN];
        ahdr.copy_from_slice(&buf[24..24 + COMPACT_FWD_AHDR_LEN]);
        Ok(Self {
            tick_id,
            cohort_id,
            iv,
            ahdr,
            payload: buf[COMPACT_FWD_WIRE_HDR_LEN..].to_vec(),
        })
    }
}

/// Compact affine-compiled `POLYVAL` return packet (`108 B` 1-MAC / `156 B` 2-MAC wire header).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AffineBackwardPacket {
    pub mode: AffineSurbMode,
    pub tick_id: u64,
    pub cohort_id: u32,
    /// Three hop slots in travel order (`3 * mode.slot_len()` bytes): each slot is
    /// `label[16] || tag_0[16]` (1-MAC) or `label[16] || tag_0[16] || tag_1[16]` (2-MAC).
    pub header_slots: Vec<u8>,
    pub payload: Vec<u8>,
}

impl AffineBackwardPacket {
    /// Return slice for slot `idx ∈ 0..3`.
    pub fn slot(&self, idx: usize) -> &[u8] {
        let sl = self.mode.slot_len();
        &self.header_slots[idx * sl..(idx + 1) * sl]
    }

    /// Return the 16-byte lookup label slice for slot `idx ∈ 0..3`.
    pub fn slot_label(&self, idx: usize) -> &[u8] {
        let off = idx * self.mode.slot_len();
        &self.header_slots[off..off + COMPACT_LABEL_LEN]
    }

    /// Return the 16-byte POLYVAL tag `mac ∈ 0..mode.macs_per_hop()` for slot `idx ∈ 0..3`.
    pub fn slot_tag(&self, idx: usize, mac: usize) -> &[u8] {
        let off = idx * self.mode.slot_len() + COMPACT_LABEL_LEN + mac * 16;
        &self.header_slots[off..off + 16]
    }

    pub fn to_wire(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.mode.header_len() + self.payload.len());
        out.extend_from_slice(&self.tick_id.to_le_bytes());
        out.extend_from_slice(&self.cohort_id.to_le_bytes());
        out.extend_from_slice(&self.header_slots);
        out.extend_from_slice(&self.payload);
        out
    }

    pub fn from_wire(mode: AffineSurbMode, buf: &[u8]) -> Result<Self, HornetError> {
        let hdr_len = mode.header_len();
        if buf.len() < hdr_len {
            return Err(HornetError::TruncatedWirePacket {
                have: buf.len(),
                min: hdr_len,
            });
        }
        let tick_id = u64::from_le_bytes(buf[0..8].try_into().unwrap());
        let cohort_id = u32::from_le_bytes(buf[8..12].try_into().unwrap());
        let header_slots = buf[AFFINE_BWD_PREFIX_LEN..hdr_len].to_vec();
        let payload = buf[hdr_len..].to_vec();
        Ok(Self {
            mode,
            tick_id,
            cohort_id,
            header_slots,
            payload,
        })
    }
}

/// One compiled `GF(2^128)` affine `POLYVAL` evaluation key `(h_i, v_i)` given to the worker:
/// `T_i = v_i ^ P_{h_i}(E_i(X, T_{i+1}, ..., T_2))`.
#[derive(Clone, PartialEq, Eq)]
pub struct AffineEvalKey {
    pub h_key: [u8; 16],
    pub v_const: [u8; 16],
}

/// Without the keys.
impl fmt::Debug for AffineEvalKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AffineEvalKey").finish_non_exhaustive()
    }
}

impl Drop for AffineEvalKey {
    fn drop(&mut self) {
        self.h_key.zeroize();
        self.v_const.zeroize();
    }
}

/// Compact triangular affine-compiled `POLYVAL` return onion (`180 B` 1-MAC / `276 B` 2-MAC).
///
/// Single use: consuming `self` in [`Self::try_seal_reply`] prevents evaluation-key reuse, and the
/// E2E payload uses a 128-bit synthetic-IV (SIV) AEAD so crash-replay cannot induce a two-time pad.
#[derive(Clone, PartialEq, Eq)]
pub struct AffineSurbEnvelope {
    mode: AffineSurbMode,
    pub cohort_id: u32,
    pub initial_labels: [[u8; COMPACT_LABEL_LEN]; HOPS],
    eval_keys: Vec<AffineEvalKey>,
    pub reply_key: [u8; 32],
}

/// Without the keys.
impl fmt::Debug for AffineSurbEnvelope {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AffineSurbEnvelope").finish_non_exhaustive()
    }
}

impl Drop for AffineSurbEnvelope {
    fn drop(&mut self) {
        for lbl in &mut self.initial_labels {
            lbl.zeroize();
        }
        self.eval_keys.clear();
        self.reply_key.zeroize();
    }
}

impl AffineSurbEnvelope {
    pub fn mode(&self) -> AffineSurbMode {
        self.mode
    }

    pub fn eval_keys(&self) -> &[AffineEvalKey] {
        &self.eval_keys
    }

    /// Serialize to exact compact wire form (`180 B` for `SingleMac`, `276 B` for `DualMac`).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.mode.envelope_len());
        for lbl in &self.initial_labels {
            out.extend_from_slice(lbl);
        }
        for ek in &self.eval_keys {
            out.extend_from_slice(&ek.h_key);
            out.extend_from_slice(&ek.v_const);
        }
        out.extend_from_slice(&self.reply_key);
        out.extend_from_slice(&self.cohort_id.to_le_bytes());
        debug_assert_eq!(out.len(), self.mode.envelope_len());
        out
    }

    /// Deserialize from exact compact wire form (`180 B` for `SingleMac`, `276 B` for `DualMac`).
    /// Refuses degenerate all-zero `POLYVAL` keys.
    pub fn from_bytes(mode: AffineSurbMode, b: &[u8]) -> Result<Self, HornetError> {
        let want = mode.envelope_len();
        if b.len() != want {
            return Err(HornetError::TruncatedWirePacket {
                have: b.len(),
                min: want,
            });
        }
        let mut off = 0usize;
        let mut initial_labels = [[0u8; COMPACT_LABEL_LEN]; HOPS];
        for lbl in &mut initial_labels {
            lbl.copy_from_slice(&b[off..off + COMPACT_LABEL_LEN]);
            off += COMPACT_LABEL_LEN;
        }
        let n_keys = HOPS * mode.macs_per_hop();
        let mut eval_keys = Vec::with_capacity(n_keys);
        for _ in 0..n_keys {
            let mut h_key = [0u8; 16];
            let mut v_const = [0u8; 16];
            h_key.copy_from_slice(&b[off..off + 16]);
            v_const.copy_from_slice(&b[off + 16..off + 32]);
            off += 32;
            if is_all_zero_16(&h_key) {
                return Err(HornetError::ActiveTaggingRejected);
            }
            eval_keys.push(AffineEvalKey { h_key, v_const });
        }
        let mut reply_key = [0u8; 32];
        reply_key.copy_from_slice(&b[off..off + 32]);
        off += 32;
        let cohort_id = u32::from_le_bytes(b[off..off + 4].try_into().unwrap());
        Ok(Self {
            mode,
            cohort_id,
            initial_labels,
            eval_keys,
            reply_key,
        })
    }

    /// Seal `plaintext_reply` into a fixed-width [`AffineBackwardPacket`] by encrypting `X` under
    /// the ticket's misuse-resistant 128-bit SIV-AEAD and compiling the three nested `POLYVAL`
    /// hop tags in strict reverse triangular order `2 -> 1 -> 0`.
    ///
    /// Consumes `self` so one ticket seals at most one reply:
    /// ```compile_fail
    /// # use dregg_onion::hornet::AffineSurbEnvelope;
    /// fn twice(env: AffineSurbEnvelope) {
    ///     let _a = env.try_seal_reply(1, 32, b"0123456789abcdef");
    ///     let _b = env.try_seal_reply(1, 32, b"0123456789abcdef");
    /// }
    /// ```
    pub fn try_seal_reply(
        self,
        tick_id: u64,
        reply_payload_len: usize,
        plaintext_reply: &[u8],
    ) -> Result<AffineBackwardPacket, HornetError> {
        let have_len = plaintext_reply.len().saturating_add(SURB_E2E_TAG_LEN);
        if have_len != reply_payload_len {
            return Err(HornetError::SurbReplyLengthMismatch {
                have: have_len,
                want: reply_payload_len,
            });
        }
        let macs = self.mode.macs_per_hop();
        let slot_len = self.mode.slot_len();
        if self.eval_keys.len() != HOPS * macs {
            return Err(HornetError::ActiveTaggingRejected);
        }
        let x = affine_e2e_seal_siv(
            &self.reply_key,
            tick_id,
            self.cohort_id,
            self.mode,
            reply_payload_len,
            &self.initial_labels,
            plaintext_reply,
        );
        debug_assert_eq!(x.len(), reply_payload_len);

        // Compile T_2, T_1, T_0 in strict reverse travel order (2 -> 1 -> 0).
        // Each T_i[j] = v_{i,j} ^ P_{h_{i,j}}(E_i(X, T_{i+1}, ..., T_2)).
        let mut computed_tags = vec![[0u8; 16]; HOPS * macs];
        let mut e_tail = vec![0u8; 2 * slot_len];
        for i in (0..HOPS).rev() {
            e_tail.fill(0);
            // Place still-live later tags T_{i+1}..T_2 in their shifted tail positions;
            // all labels, context blocks, and dummy slots in E_i are identically zero.
            if i == 1 {
                // At hop 1, tail slot 0 holds T_2 in its tag lanes; tail slot 1 is dummy (zero).
                for j in 0..macs {
                    let at = COMPACT_LABEL_LEN + j * 16;
                    e_tail[at..at + 16].copy_from_slice(&computed_tags[2 * macs + j]);
                }
            } else if i == 0 {
                // At hop 0, tail slot 0 holds T_1 and tail slot 1 holds T_2 in their tag lanes.
                for j in 0..macs {
                    let at1 = COMPACT_LABEL_LEN + j * 16;
                    e_tail[at1..at1 + 16].copy_from_slice(&computed_tags[macs + j]);
                    let at2 = slot_len + COMPACT_LABEL_LEN + j * 16;
                    e_tail[at2..at2 + 16].copy_from_slice(&computed_tags[2 * macs + j]);
                }
            }
            for j in 0..macs {
                let ek = &self.eval_keys[i * macs + j];
                let mut t = polyval_affine_e(&ek.h_key, &e_tail, &x);
                for (dst, &v) in t.iter_mut().zip(&ek.v_const) {
                    *dst ^= v;
                }
                computed_tags[i * macs + j] = t;
            }
        }

        let mut header_slots = vec![0u8; HOPS * slot_len];
        for i in 0..HOPS {
            let base = i * slot_len;
            header_slots[base..base + COMPACT_LABEL_LEN].copy_from_slice(&self.initial_labels[i]);
            for j in 0..macs {
                let at = base + COMPACT_LABEL_LEN + j * 16;
                header_slots[at..at + 16].copy_from_slice(&computed_tags[i * macs + j]);
            }
        }
        Ok(AffineBackwardPacket {
            mode: self.mode,
            tick_id,
            cohort_id: self.cohort_id,
            header_slots,
            payload: x,
        })
    }
}

/// Client-retained state for unwrapping one [`AffineBackwardPacket`] reply.
#[derive(Clone)]
pub struct AffineSurbState {
    pub mode: AffineSurbMode,
    pub tick_id: u64,
    pub reply_payload_len: usize,
    initial_labels: [[u8; COMPACT_LABEL_LEN]; HOPS],
    reply_key: [u8; 32],
}

impl Drop for AffineSurbState {
    fn drop(&mut self) {
        for lbl in &mut self.initial_labels {
            lbl.zeroize();
        }
        self.reply_key.zeroize();
    }
}

/// Pending client post-quantum 3-hop setup state waiting for the 3 relays' encrypted setup replies.
pub struct PendingPqSetup {
    pub cohort_id: u32,
    pub t_start: u32,
    pub t_end: u32,
    pub relay_ids: [u32; HOPS],
    pub relay_operators: [OperatorId; HOPS],
    pub relay_pks: [RelayOnionPublicKey; HOPS],
    pub capsules: [SetupCapsule; HOPS],
    pub enc_metas: [Vec<u8>; HOPS],
    keys: [[u8; 32]; HOPS],
}

impl Drop for PendingPqSetup {
    fn drop(&mut self) {
        for k in &mut self.keys {
            k.zeroize();
        }
    }
}

impl PendingPqSetup {
    /// Build `capsule_1 || meta_1 || Enc_k1(capsule_2 || meta_2 || Enc_k2(capsule_3 || meta_3))`.
    /// Every layer's key binds the relay id, hop index, capsule, and encrypted metadata transcript.
    pub(crate) fn build_nested_setup_cell(&self) -> Result<Vec<u8>, HornetError> {
        self.nested_cell(None)
    }

    pub fn pay_sessions(&self) -> [[u8; 32]; HOPS] {
        std::array::from_fn(|i| derive_relay_pay_session(&derive_hop_fwd_key(&self.keys[i])))
    }

    pub fn paid_cell(&self, ticks: &[[u8; crate::relay_pay::HOP_TICK_ENVELOPE_BYTES]; HOPS]) -> Result<Vec<u8>, HornetError> {
        self.nested_cell(Some(ticks))
    }

    fn nested_cell(&self, ticks: Option<&[[u8; crate::relay_pay::HOP_TICK_ENVELOPE_BYTES]; HOPS]>) -> Result<Vec<u8>, HornetError> {
        let mut downstream = Zeroizing::new(Vec::new());
        for i in (0..HOPS).rev() {
            let meta_len = u32::try_from(self.enc_metas[i].len())
                .map_err(|_| HornetError::NestedSetupFormat)?;
            let mut cell = Vec::with_capacity(
                NESTED_SETUP_HDR_LEN
                    + SETUP_CAPSULE_LEN
                    + self.enc_metas[i].len()
                    + if i + 1 < HOPS { NESTED_SETUP_SEAL_OVERHEAD + downstream.len() } else { 0 },
            );
            cell.extend_from_slice(NESTED_SETUP_MAGIC);
            cell.push(i as u8);
            cell.extend_from_slice(&[0u8; 3]);
            cell.extend_from_slice(&meta_len.to_le_bytes());
            cell.extend_from_slice(&self.capsules[i].to_bytes());
            cell.extend_from_slice(&self.enc_metas[i]);
            if let Some(ticks) = ticks {
                let key = nested_setup_key(&self.keys[i], 2, self.relay_ids[i], i as u8, &self.capsules[i], &self.enc_metas[i]);
                cell.extend_from_slice(&nested_setup_seal(&key, &ticks[i])?);
            }
            if i + 1 < HOPS {
                let key = nested_setup_key(
                    &self.keys[i],
                    0,
                    self.relay_ids[i],
                    i as u8,
                    &self.capsules[i],
                    &self.enc_metas[i],
                );
                cell.extend_from_slice(&nested_setup_seal(&key, &downstream)?);
            }
            let mut old = std::mem::replace(&mut *downstream, cell);
            old.zeroize();
        }
        let mut outer = Vec::new();
        std::mem::swap(&mut outer, &mut *downstream);
        Ok(outer)
    }

    /// Unwrap the nested setup replies and finalize the circuit without ever holding relay secrets.
    pub fn finalize_nested_with_worker_key(
        self,
        nested_reply: &[u8],
        worker_key: [u8; 32],
    ) -> Result<ClientCircuit, HornetError> {
        let mut replies = [[0u8; SETUP_REPLY_SEALED_LEN]; HOPS];
        let mut layer = Zeroizing::new(nested_reply.to_vec());
        for i in 0..HOPS {
            let key = nested_setup_key(
                &self.keys[i],
                1,
                self.relay_ids[i],
                i as u8,
                &self.capsules[i],
                &self.enc_metas[i],
            );
            let plain = Zeroizing::new(nested_setup_open(&key, &layer)?);
            if plain.len() < SETUP_REPLY_SEALED_LEN
                || (i + 1 == HOPS && plain.len() != SETUP_REPLY_SEALED_LEN)
            {
                return Err(HornetError::NestedSetupAuthFailed);
            }
            replies[i].copy_from_slice(&plain[..SETUP_REPLY_SEALED_LEN]);
            let next = if i + 1 < HOPS {
                plain[SETUP_REPLY_SEALED_LEN..].to_vec()
            } else {
                Vec::new()
            };
            layer = Zeroizing::new(next);
        }
        self.finalize_with_worker_key(&replies, worker_key)
    }

    /// Finalize the 1-RTT post-quantum circuit from the 3 relays' encrypted setup replies with an
    /// explicit end-to-end client<->worker shared `worker_key` (e.g. from
    /// [`encapsulate_worker_session_key`]).
    pub fn finalize_with_worker_key(
        self,
        replies: &[[u8; SETUP_REPLY_SEALED_LEN]; HOPS],
        worker_key: [u8; 32],
    ) -> Result<ClientCircuit, HornetError> {
        let mut fs_fwd = [[0u8; FS_SEALED_LEN]; HOPS];
        let mut fs_bwd = [[0u8; FS_SEALED_LEN]; HOPS];
        let mut preauth_keys = [[0u8; 32]; HOPS];
        for i in 0..HOPS {
            let enc = &replies[i];
            let nonce = Nonce::from_slice(&enc[..12]);
            let mut pt = Zeroizing::new([0u8; SETUP_REPLY_PT_LEN]);
            pt.copy_from_slice(&enc[12..12 + SETUP_REPLY_PT_LEN]);
            let tag = Tag::from_slice(&enc[12 + SETUP_REPLY_PT_LEN..]);
            let cipher = ChaCha20Poly1305::new((&self.keys[i]).into());
            let aad = setup_aad(b"DRGHOR03/REPLY", self.relay_ids[i]);
            cipher
                .decrypt_in_place_detached(nonce, &aad, &mut *pt, tag)
                .map_err(|_| HornetError::SetupReplyAuthFailed)?;
            fs_fwd[i].copy_from_slice(&pt[..FS_SEALED_LEN]);
            fs_bwd[i].copy_from_slice(&pt[FS_SEALED_LEN..2 * FS_SEALED_LEN]);
            preauth_keys[i].copy_from_slice(&pt[2 * FS_SEALED_LEN..]);
        }
        let keys_fwd = [
            derive_hop_fwd_key(&self.keys[0]),
            derive_hop_fwd_key(&self.keys[1]),
            derive_hop_fwd_key(&self.keys[2]),
        ];
        let keys_bwd = [
            derive_hop_bwd_key(&self.keys[0]),
            derive_hop_bwd_key(&self.keys[1]),
            derive_hop_bwd_key(&self.keys[2]),
        ];
        let setup_transcripts: [[u8; 32]; HOPS] = std::array::from_fn(|i| {
            setup_transcript_hash(self.relay_ids[i], &self.capsules[i], &self.enc_metas[i])
        });
        Ok(ClientCircuit {
            cohort_id: self.cohort_id,
            t_start: self.t_start,
            t_end: self.t_end,
            relay_ids: self.relay_ids,
            relay_operators: self.relay_operators,
            relay_pks: self.relay_pks.clone(),
            keys_fwd,
            keys_bwd,
            preauth_keys,
            setup_transcripts,
            fs_fwd,
            fs_bwd,
            worker_key,
        })
    }

    pub fn finalize(
        self,
        replies: &[[u8; SETUP_REPLY_SEALED_LEN]; HOPS],
    ) -> Result<ClientCircuit, HornetError> {
        let mut worker_key = [0u8; 32];
        OsRng.fill_bytes(&mut worker_key);
        self.finalize_with_worker_key(replies, worker_key)
    }
}

/// Established 3-hop post-quantum HORNET client circuit for an epoch `[t_start, t_end)`.
#[derive(Clone)]
pub struct ClientCircuit {
    pub cohort_id: u32,
    pub t_start: u32,
    pub t_end: u32,
    pub relay_ids: [u32; HOPS],
    pub relay_operators: [OperatorId; HOPS],
    /// `[R_1, R_2, R_3]` epoch hybrid onion public keys (`mlkem768_ek` used to freshly re-seal
    /// each hop's `FS_wire` per tick).
    pub relay_pks: [RelayOnionPublicKey; HOPS],
    keys_fwd: [[u8; 32]; HOPS],
    keys_bwd: [[u8; 32]; HOPS],
    preauth_keys: [[u8; 32]; HOPS],
    setup_transcripts: [[u8; 32]; HOPS],
    pub fs_fwd: [[u8; FS_SEALED_LEN]; HOPS],
    pub fs_bwd: [[u8; FS_SEALED_LEN]; HOPS],
    pub worker_key: [u8; 32],
}

impl Drop for ClientCircuit {
    fn drop(&mut self) {
        for k in &mut self.keys_fwd {
            k.zeroize();
        }
        for k in &mut self.keys_bwd {
            k.zeroize();
        }
        for k in &mut self.preauth_keys {
            k.zeroize();
        }
        for t in &mut self.setup_transcripts {
            t.zeroize();
        }
        self.worker_key.zeroize();
    }
}

impl ClientCircuit {
    /// The circuit's pay-session handle at each hop ([`crate::relay_pay`]): a keyed hash of that
    /// hop's forward key, so relay `h` can compute handle `h` and no other.
    pub fn relay_pay_sessions(&self) -> [[u8; 32]; HOPS] {
        [
            derive_relay_pay_session(&self.keys_fwd[0]),
            derive_relay_pay_session(&self.keys_fwd[1]),
            derive_relay_pay_session(&self.keys_fwd[2]),
        ]
    }

    /// Construct setup only after every `DRGRDSC1` descriptor has passed role, freshness, strict
    /// Ed448, and ML-DSA-44 verification. The verification loop finishes before the first KEM
    /// encapsulation, so an unauthenticated key is never used even transiently.
    #[allow(clippy::too_many_arguments)]
    pub fn build_pq_setup_verified(
        relay_ids: [u32; HOPS],
        relay_descriptors: &[SignedRelayDescriptor; HOPS],
        now_unix_s: u64,
        worker_id: u32,
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        epoch_passes: Option<&[EpochPass; HOPS]>,
    ) -> Result<PendingPqSetup, HornetError> {
        for signed in relay_descriptors {
            signed
                .verify_at(now_unix_s, RelayRole::Hornet)
                .map_err(|_| HornetError::InvalidRelayDescriptor)?;
        }
        let relay_pks: [RelayOnionPublicKey; HOPS] = std::array::from_fn(|i| {
            let public = &relay_descriptors[i].descriptor.kem_public;
            RelayOnionPublicKey {
                mlkem768_ek: public.mlkem768_ek,
                decaf448_pk: public.decaf448_pk,
            }
        });
        Self::build_pq_setup(
            relay_ids,
            &relay_pks,
            worker_id,
            cohort_id,
            t_start,
            t_end,
            epoch_passes,
        )
    }

    /// Construct a 1-RTT post-quantum hybrid `ML-KEM-768 + Decaf448` setup request for 3 relays,
    /// optionally embedding one relay-bound Mode A `DRGSTMP2` [`EpochPass`] inside each hop.
    pub fn build_pq_setup(
        relay_ids: [u32; HOPS],
        relay_pks: &[RelayOnionPublicKey; HOPS],
        worker_id: u32,
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        epoch_passes: Option<&[EpochPass; HOPS]>,
    ) -> Result<PendingPqSetup, HornetError> {
        Self::build_pq_setup_with_operators(
            relay_ids,
            [OperatorId([0u8; 32]); HOPS],
            relay_pks,
            worker_id,
            cohort_id,
            t_start,
            t_end,
            epoch_passes,
        )
    }

    /// Construct a 1-RTT post-quantum setup request verified against a bonded [`EpochDirectory`]:
    /// verifies each relay's `NodeDescriptor` (`ROLE_ONION_RELAY`, `mlkem768_ek_hash`), its Ed448
    /// signature binding `RelayOnionPublicKey`, optional directory `mlkem768_ek`, and cohort
    /// diversity (3 distinct bonded operators across 3 distinct ASN/TEE domain buckets).
    #[allow(clippy::too_many_arguments)]
    pub fn build_pq_setup_directory(
        directory: &EpochDirectory,
        relay_ids: [u32; HOPS],
        relay_descriptors: &[NodeDescriptor; HOPS],
        relay_pks: &[RelayOnionPublicKey; HOPS],
        relay_pk_sigs: &[Ed448Signature; HOPS],
        worker_id: u32,
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        epoch_passes: Option<&[EpochPass; HOPS]>,
    ) -> Result<PendingPqSetup, HornetError> {
        let mut ops = [OperatorId([0u8; 32]); HOPS];
        for i in 0..HOPS {
            verify_relay_onion_pk(
                &relay_descriptors[i],
                relay_ids[i],
                &relay_pks[i],
                &relay_pk_sigs[i],
            )?;
            let entry = directory
                .get(&relay_descriptors[i].operator_id)
                .ok_or(HornetError::RelayDirectoryRejected)?;
            if entry.descriptor != relay_descriptors[i] {
                return Err(HornetError::RelayDirectoryRejected);
            }
            if let Some(ref dir_ek) = entry.mlkem768_ek {
                if dir_ek.as_slice() != &relay_pks[i].mlkem768_ek[..] {
                    return Err(HornetError::RelayDirectoryRejected);
                }
            }
            ops[i] = relay_descriptors[i].operator_id;
        }
        directory
            .verify_cohort_diversity(&ops, ROLE_ONION_RELAY, HOPS, 1, 1)
            .map_err(|_| HornetError::RelayDirectoryRejected)?;
        Self::build_pq_setup_with_operators(
            relay_ids,
            ops,
            relay_pks,
            worker_id,
            cohort_id,
            t_start,
            t_end,
            epoch_passes,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn build_pq_setup_with_operators(
        relay_ids: [u32; HOPS],
        relay_operators: [OperatorId; HOPS],
        relay_pks: &[RelayOnionPublicKey; HOPS],
        worker_id: u32,
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        epoch_passes: Option<&[EpochPass; HOPS]>,
    ) -> Result<PendingPqSetup, HornetError> {
        if t_end <= t_start {
            return Err(HornetError::InvalidTickRange { t_start, t_end });
        }
        for pk in relay_pks {
            if !pk.is_valid() {
                return Err(HornetError::InvalidAlphaPoint);
            }
        }
        let mut rng = OsRng;
        let mut keys = [[0u8; 32]; HOPS];
        let mut enc_metas: [Vec<u8>; HOPS] = Default::default();
        let mut capsules_vec = Vec::with_capacity(HOPS);

        for i in 0..HOPS {
            let (mlkem_ct, mut ss_kem) =
                mlkem768::encapsulate_with_rng(&relay_pks[i].mlkem768_ek, &mut rng)
                    .map_err(|_| HornetError::InvalidKemKey)?;
            let mut ephem_sk = Decaf448Scalar::random(&mut rng);
            let ephem_dh = Decaf448Point::mul_base(&ephem_sk).compress().0;
            let mut ss_dh = relay_pks[i].decaf448_pk.scalar_mul(&ephem_sk).compress().0;
            ephem_sk.zeroize();

            let ek_hash = relay_pks[i].ek_hash();
            let relay_dh_pk = relay_pks[i].decaf448_pk.compress().0;
            let k_i = derive_pq_setup_key(
                relay_ids[i],
                &ss_kem,
                &ss_dh,
                &mlkem_ct,
                &ephem_dh,
                &ek_hash,
                &relay_dh_pk,
            );
            ss_kem.zeroize();
            ss_dh.zeroize();
            keys[i] = k_i;
            capsules_vec.push(SetupCapsule { mlkem_ct, ephem_dh });

            let next_hop_id = if i + 1 < HOPS {
                relay_ids[i + 1]
            } else {
                worker_id
            };
            let prev_hop_id = if i == 0 { 0 } else { relay_ids[i - 1] };
            let meta = SetupMeta {
                cohort_id,
                t_start,
                t_end,
                next_hop_id,
                prev_hop_id,
            };
            let pass_bytes = epoch_passes.map(|ps| ps[i].to_bytes());
            let mut pt = Vec::with_capacity(
                SETUP_META_LEN + pass_bytes.as_ref().map_or(0, Vec::len),
            );
            pt.extend_from_slice(&meta.encode());
            if let Some(pb) = pass_bytes {
                pt.extend_from_slice(&pb);
            }

            let mut nonce = [0u8; 12];
            rng.fill_bytes(&mut nonce);
            let cipher = ChaCha20Poly1305::new((&k_i).into());
            let aad = setup_aad(b"DRGHOR03/SETUP", relay_ids[i]);
            let tag = cipher
                .encrypt_in_place_detached(Nonce::from_slice(&nonce), &aad, &mut pt)
                .map_err(|_| HornetError::CryptoError)?;
            let mut wire = Vec::with_capacity(12 + pt.len() + 16);
            wire.extend_from_slice(&nonce);
            wire.extend_from_slice(&pt);
            wire.extend_from_slice(tag.as_slice());
            enc_metas[i] = wire;
        }
        let capsules: [SetupCapsule; HOPS] = capsules_vec.try_into().expect("3 setup capsules");

        Ok(PendingPqSetup {
            cohort_id,
            t_start,
            t_end,
            relay_ids,
            relay_operators,
            relay_pks: relay_pks.clone(),
            capsules,
            enc_metas,
            keys,
        })
    }

    pub fn setup_with_worker_key(
        relays: &[RelayNode; HOPS],
        worker_id: u32,
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        worker_key: [u8; 32],
    ) -> Result<Self, HornetError> {
        let ids = [relays[0].id, relays[1].id, relays[2].id];
        let ops = [relays[0].operator_id, relays[1].operator_id, relays[2].operator_id];
        let pks = [
            relays[0].onion_pk.clone(),
            relays[1].onion_pk.clone(),
            relays[2].onion_pk.clone(),
        ];
        let pending = Self::build_pq_setup_with_operators(
            ids, ops, &pks, worker_id, cohort_id, t_start, t_end, None,
        )?;
        let mut replies = [[0u8; SETUP_REPLY_SEALED_LEN]; HOPS];
        for i in 0..HOPS {
            let out = relays[i].process_pq_setup(&pending.capsules[i], &pending.enc_metas[i])?;
            replies[i] = out.encrypted_reply;
        }
        pending.finalize_with_worker_key(&replies, worker_key)
    }

    pub fn setup_with_directory(
        directory: &EpochDirectory,
        relays: &[RelayNode; HOPS],
        worker_id: u32,
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        worker_key: [u8; 32],
    ) -> Result<Self, HornetError> {
        let ids = [relays[0].id, relays[1].id, relays[2].id];
        let descs = [relays[0].descriptor, relays[1].descriptor, relays[2].descriptor];
        let pks = [
            relays[0].onion_pk.clone(),
            relays[1].onion_pk.clone(),
            relays[2].onion_pk.clone(),
        ];
        let sigs = [
            relays[0].sign_onion_pk(),
            relays[1].sign_onion_pk(),
            relays[2].sign_onion_pk(),
        ];
        let pending = Self::build_pq_setup_directory(
            directory, ids, &descs, &pks, &sigs, worker_id, cohort_id, t_start, t_end, None,
        )?;
        let mut replies = [[0u8; SETUP_REPLY_SEALED_LEN]; HOPS];
        for i in 0..HOPS {
            let out = relays[i].process_pq_setup(&pending.capsules[i], &pending.enc_metas[i])?;
            replies[i] = out.encrypted_reply;
        }
        pending.finalize_with_worker_key(&replies, worker_key)
    }

    pub fn setup(
        relays: &[RelayNode; HOPS],
        worker_id: u32,
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
    ) -> Result<Self, HornetError> {
        let mut worker_key = [0u8; 32];
        OsRng.fill_bytes(&mut worker_key);
        Self::setup_with_worker_key(relays, worker_id, cohort_id, t_start, t_end, worker_key)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn setup_with_epoch_passes_and_worker_key(
        relays: &[RelayNode; HOPS],
        verifiers: &mut [&mut RelayStampVerifier; HOPS],
        passes: &[EpochPass; HOPS],
        worker_id: u32,
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        worker_key: [u8; 32],
    ) -> Result<Self, HornetError> {
        let ids = [relays[0].id, relays[1].id, relays[2].id];
        let ops = [relays[0].operator_id, relays[1].operator_id, relays[2].operator_id];
        let pks = [
            relays[0].onion_pk.clone(),
            relays[1].onion_pk.clone(),
            relays[2].onion_pk.clone(),
        ];
        let pending = Self::build_pq_setup_with_operators(
            ids,
            ops,
            &pks,
            worker_id,
            cohort_id,
            t_start,
            t_end,
            Some(passes),
        )?;
        let mut replies = [[0u8; SETUP_REPLY_SEALED_LEN]; HOPS];
        for i in 0..HOPS {
            let out = relays[i].process_pq_setup_with_pass(
                &pending.capsules[i],
                &pending.enc_metas[i],
                verifiers[i],
            )?;
            replies[i] = out.encrypted_reply;
        }
        pending.finalize_with_worker_key(&replies, worker_key)
    }

    pub fn setup_with_epoch_passes(
        relays: &[RelayNode; HOPS],
        verifiers: &mut [&mut RelayStampVerifier; HOPS],
        passes: &[EpochPass; HOPS],
        worker_id: u32,
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
    ) -> Result<Self, HornetError> {
        let mut worker_key = [0u8; 32];
        OsRng.fill_bytes(&mut worker_key);
        Self::setup_with_epoch_passes_and_worker_key(
            relays,
            verifiers,
            passes,
            worker_id,
            cohort_id,
            t_start,
            t_end,
            worker_key,
        )
    }

    pub fn with_worker_key(mut self, worker_key: [u8; 32]) -> Self {
        self.worker_key = worker_key;
        self
    }

    pub fn worker_key(&self) -> &[u8; 32] {
        &self.worker_key
    }

    pub(crate) fn keys_bwd(&self) -> &[[u8; 32]; HOPS] {
        &self.keys_bwd
    }

    pub(crate) fn preauth_keys(&self) -> &[[u8; 32]; HOPS] {
        &self.preauth_keys
    }

    pub fn seal_worker_payload(
        &self,
        tick_id: u64,
        plaintext: &[u8],
    ) -> Result<Vec<u8>, HornetError> {
        seal_worker_payload(&self.worker_key, tick_id, self.cohort_id, plaintext)
    }

    pub fn open_worker_payload(
        &self,
        tick_id: u64,
        sealed: &[u8],
    ) -> Result<Vec<u8>, HornetError> {
        open_worker_payload(&self.worker_key, tick_id, self.cohort_id, sealed)
    }

    pub fn build_forward_e2e(
        &self,
        tick_id: u64,
        plaintext: &[u8],
    ) -> Result<ForwardPacket, HornetError> {
        let sealed = self.seal_worker_payload(tick_id, plaintext)?;
        Ok(self.build_forward(tick_id, &sealed))
    }

    pub fn build_forward(&self, tick_id: u64, payload_final: &[u8]) -> ForwardPacket {
        const S: usize = FWD_SLOT_LEN;
        const REST: usize = FWD_AHDR_LEN - FWD_SLOT_LEN;

        let mut iv_0 = [0u8; 12];
        OsRng.fill_bytes(&mut iv_0);
        let iv_1 = derive_next_iv(&self.keys_fwd[0], &iv_0);
        let iv_2 = derive_next_iv(&self.keys_fwd[1], &iv_1);

        let n0 = fwd_nonce(tick_id, &iv_0);
        let n1 = fwd_nonce(tick_id, &iv_1);
        let n2 = fwd_nonce(tick_id, &iv_2);
        let flags = [0u8; 4];
        let aad = packet_aad(0, tick_id, self.cohort_id, flags);

        let pad_0 = prg_pad_fwd(&self.keys_fwd[0], tick_id, &iv_0);
        let pad_1 = prg_pad_fwd(&self.keys_fwd[1], tick_id, &iv_1);

        let mut pad_0_dec = pad_0;
        chacha_aead_ks(&self.keys_fwd[1], &n1, S as u32, &mut pad_0_dec);

        let mut buf = Vec::with_capacity(REST + payload_final.len());
        let mut p0_pre = pad_0_dec;
        chacha_aead_ks(&self.keys_fwd[2], &n2, 0, &mut p0_pre);
        let mut p1_pre = pad_1;
        chacha_aead_ks(&self.keys_fwd[2], &n2, S as u32, &mut p1_pre);
        buf.extend_from_slice(&p0_pre);
        buf.extend_from_slice(&p1_pre);
        buf.extend_from_slice(payload_final);

        let c2 = ChaCha20Poly1305::new((&self.keys_fwd[2]).into());
        let tau_2 = c2
            .encrypt_in_place_detached(Nonce::from_slice(&n2), &aad, &mut buf)
            .expect("enc L2");

        let wire_fs2 = seal_fs_wire(
            &self.relay_pks[2].mlkem768_ek,
            &self.preauth_keys[2],
            &self.fs_fwd[2],
            0,
            tick_id,
            self.cohort_id,
            &iv_2,
        )
        .expect("seal fwd fs2");
        buf[..FS_WIRE_LEN].copy_from_slice(&wire_fs2);
        buf[FS_WIRE_LEN..FS_WIRE_LEN + 16].copy_from_slice(tau_2.as_slice());
        buf[FS_WIRE_LEN + 16..S].copy_from_slice(&flags);
        buf[S..REST].copy_from_slice(&pad_0_dec);

        let c1 = ChaCha20Poly1305::new((&self.keys_fwd[1]).into());
        let tau_1 = c1
            .encrypt_in_place_detached(Nonce::from_slice(&n1), &aad, &mut buf)
            .expect("enc L1");

        let wire_fs1 = seal_fs_wire(
            &self.relay_pks[1].mlkem768_ek,
            &self.preauth_keys[1],
            &self.fs_fwd[1],
            0,
            tick_id,
            self.cohort_id,
            &iv_1,
        )
        .expect("seal fwd fs1");
        buf.copy_within(0..S, S);
        buf[..FS_WIRE_LEN].copy_from_slice(&wire_fs1);
        buf[FS_WIRE_LEN..FS_WIRE_LEN + 16].copy_from_slice(tau_1.as_slice());
        buf[FS_WIRE_LEN + 16..S].copy_from_slice(&flags);

        let c0 = ChaCha20Poly1305::new((&self.keys_fwd[0]).into());
        let tau_0 = c0
            .encrypt_in_place_detached(Nonce::from_slice(&n0), &aad, &mut buf)
            .expect("enc L0");

        let wire_fs0 = seal_fs_wire(
            &self.relay_pks[0].mlkem768_ek,
            &self.preauth_keys[0],
            &self.fs_fwd[0],
            0,
            tick_id,
            self.cohort_id,
            &iv_0,
        )
        .expect("seal fwd fs0");
        let mut ahdr = [0u8; FWD_AHDR_LEN];
        ahdr[..FS_WIRE_LEN].copy_from_slice(&wire_fs0);
        ahdr[FS_WIRE_LEN..FS_WIRE_LEN + 16].copy_from_slice(tau_0.as_slice());
        ahdr[FS_WIRE_LEN + 16..S].copy_from_slice(&flags);
        ahdr[S..].copy_from_slice(&buf[..REST]);

        buf.copy_within(REST.., 0);
        buf.truncate(payload_final.len());

        ForwardPacket {
            tick_id,
            cohort_id: self.cohort_id,
            iv: iv_0,
            ahdr,
            payload: buf,
        }
    }

    fn build_surb(
        &self,
        tick_id: u64,
        reply_payload_len: usize,
        reply_key: &[u8; 32],
    ) -> ([u8; BWD_AHDR_LEN], [u8; 12]) {
        build_surb_from_bwd_hops(
            &self.relay_pks,
            &self.preauth_keys,
            &self.keys_bwd,
            &self.fs_bwd,
            tick_id,
            self.cohort_id,
            reply_payload_len,
            reply_key,
        )
    }

    /// Build a single-use SURB for a reply whose encrypted payload will be exactly
    /// `reply_payload_len` bytes. The length is bound into every hop's downstream-delta capsule.
    pub fn build_surb_envelope(
        &self,
        tick_id: u64,
        reply_payload_len: usize,
    ) -> (SurbEnvelope, SurbState) {
        let mut reply_key = [0u8; 32];
        OsRng.fill_bytes(&mut reply_key);
        let (ahdr_bwd, iv_2) = self.build_surb(tick_id, reply_payload_len, &reply_key);
        let env = SurbEnvelope {
            ahdr_bwd,
            iv_2,
            reply_key,
            reply_payload_len: reply_payload_len as u64,
        };
        let state = SurbState {
            tick_id,
            iv_2,
            reply_key,
        };
        (env, state)
    }

    pub fn unwrap_backward_raw(&self, tick_id: u64, iv_start: [u8; 12], payload: &mut [u8]) {
        let iv_2 = iv_start;
        let iv_1 = derive_next_iv(&self.keys_bwd[2], &iv_2);
        let iv_0 = derive_next_iv(&self.keys_bwd[1], &iv_1);
        for (k, iv) in [
            (&self.keys_bwd[0], iv_0),
            (&self.keys_bwd[1], iv_1),
            (&self.keys_bwd[2], iv_2),
        ] {
            let n = bwd_nonce(tick_id, &iv);
            let mut c = ChaCha20::new(k.into(), (&n).into());
            c.seek((BWD_AHDR_LEN - BWD_SLOT_LEN) as u32);
            c.apply_keystream(payload);
        }
    }

    pub fn open_surb_reply(
        &self,
        state: &SurbState,
        bwd: &BackwardPacket,
    ) -> Result<Vec<u8>, HornetError> {
        if bwd.tick_id != state.tick_id || bwd.cohort_id != self.cohort_id {
            return Err(HornetError::SurbReplyAuthFailed);
        }
        if bwd.payload.len() < SURB_E2E_TAG_LEN {
            return Err(HornetError::SurbReplyAuthFailed);
        }
        let mut buf = bwd.payload.clone();
        self.unwrap_backward_raw(state.tick_id, state.iv_2, &mut buf);
        let split = buf.len() - SURB_E2E_TAG_LEN;
        let tag = *Tag::from_slice(&buf[split..]);
        buf.truncate(split);
        let nonce = surb_e2e_nonce(state.tick_id, &state.iv_2);
        let aad = surb_e2e_aad(state.tick_id, self.cohort_id);
        let cipher = ChaCha20Poly1305::new((&state.reply_key).into());
        cipher
            .decrypt_in_place_detached(Nonce::from_slice(&nonce), &aad, &mut buf, &tag)
            .map_err(|_| HornetError::SurbReplyAuthFailed)?;
        Ok(buf)
    }

    /// Build a compact label-switched forward packet (`132 B` header, zero `ML-KEM-768` ops).
    pub fn build_compact_forward(&self, tick_id: u64, payload_final: &[u8]) -> CompactForwardPacket {
        const S: usize = COMPACT_FWD_SLOT_LEN;
        const REST: usize = COMPACT_FWD_AHDR_LEN - COMPACT_FWD_SLOT_LEN;

        let mut iv_0 = [0u8; 12];
        OsRng.fill_bytes(&mut iv_0);
        let iv_1 = derive_next_iv(&self.keys_fwd[0], &iv_0);
        let iv_2 = derive_next_iv(&self.keys_fwd[1], &iv_1);

        let k_cf = [
            compact_fwd_hop_key(&self.keys_fwd[0], &self.setup_transcripts[0]),
            compact_fwd_hop_key(&self.keys_fwd[1], &self.setup_transcripts[1]),
            compact_fwd_hop_key(&self.keys_fwd[2], &self.setup_transcripts[2]),
        ];
        let labels = [
            compact_lookup_label(&self.preauth_keys[0], &self.setup_transcripts[0], 0, tick_id),
            compact_lookup_label(&self.preauth_keys[1], &self.setup_transcripts[1], 0, tick_id),
            compact_lookup_label(&self.preauth_keys[2], &self.setup_transcripts[2], 0, tick_id),
        ];

        let n0 = fwd_nonce(tick_id, &iv_0);
        let n1 = fwd_nonce(tick_id, &iv_1);
        let n2 = fwd_nonce(tick_id, &iv_2);
        let flags = [0u8; 4];
        let aad0 = compact_fwd_aad(tick_id, self.cohort_id, flags, &labels[0]);
        let aad1 = compact_fwd_aad(tick_id, self.cohort_id, flags, &labels[1]);
        let aad2 = compact_fwd_aad(tick_id, self.cohort_id, flags, &labels[2]);

        let pad_0 = prg_pad_compact_fwd(&k_cf[0], tick_id, &iv_0);
        let pad_1 = prg_pad_compact_fwd(&k_cf[1], tick_id, &iv_1);

        let mut pad_0_dec = pad_0;
        chacha_aead_ks(&k_cf[1], &n1, S as u32, &mut pad_0_dec);

        let mut buf = Vec::with_capacity(REST + payload_final.len());
        let mut p0_pre = pad_0_dec;
        chacha_aead_ks(&k_cf[2], &n2, 0, &mut p0_pre);
        let mut p1_pre = pad_1;
        chacha_aead_ks(&k_cf[2], &n2, S as u32, &mut p1_pre);
        buf.extend_from_slice(&p0_pre);
        buf.extend_from_slice(&p1_pre);
        buf.extend_from_slice(payload_final);

        let c2 = ChaCha20Poly1305::new((&*k_cf[2]).into());
        let tau_2 = c2
            .encrypt_in_place_detached(Nonce::from_slice(&n2), &aad2, &mut buf)
            .expect("enc compact L2");

        buf[..COMPACT_LABEL_LEN].copy_from_slice(&labels[2]);
        buf[COMPACT_LABEL_LEN..COMPACT_LABEL_LEN + 16].copy_from_slice(tau_2.as_slice());
        buf[COMPACT_LABEL_LEN + 16..S].copy_from_slice(&flags);
        buf[S..REST].copy_from_slice(&pad_0_dec);

        let c1 = ChaCha20Poly1305::new((&*k_cf[1]).into());
        let tau_1 = c1
            .encrypt_in_place_detached(Nonce::from_slice(&n1), &aad1, &mut buf)
            .expect("enc compact L1");

        buf.copy_within(0..S, S);
        buf[..COMPACT_LABEL_LEN].copy_from_slice(&labels[1]);
        buf[COMPACT_LABEL_LEN..COMPACT_LABEL_LEN + 16].copy_from_slice(tau_1.as_slice());
        buf[COMPACT_LABEL_LEN + 16..S].copy_from_slice(&flags);

        let c0 = ChaCha20Poly1305::new((&*k_cf[0]).into());
        let tau_0 = c0
            .encrypt_in_place_detached(Nonce::from_slice(&n0), &aad0, &mut buf)
            .expect("enc compact L0");

        let mut ahdr = [0u8; COMPACT_FWD_AHDR_LEN];
        ahdr[..COMPACT_LABEL_LEN].copy_from_slice(&labels[0]);
        ahdr[COMPACT_LABEL_LEN..COMPACT_LABEL_LEN + 16].copy_from_slice(tau_0.as_slice());
        ahdr[COMPACT_LABEL_LEN + 16..S].copy_from_slice(&flags);
        ahdr[S..].copy_from_slice(&buf[..REST]);

        buf.copy_within(REST.., 0);
        buf.truncate(payload_final.len());

        CompactForwardPacket {
            tick_id,
            cohort_id: self.cohort_id,
            iv: iv_0,
            ahdr,
            payload: buf,
        }
    }

    /// Compile a triangular affine `POLYVAL` single-use reply block (`180 B` 1-MAC / `276 B` 2-MAC,
    /// zero `ML-KEM-768` ops) for `tick_id` and fixed cell width `reply_payload_len`.
    ///
    /// Simulates all three backward shift-and-XOR steps once with zero initial tags and zero
    /// payload to record `C_i^0` and tag-lane masks `q_i`, then emits
    /// `v_{i,j} = q_{i,j} ^ b_{i,j} ^ P_{h_{i,j}}(C_i^0)` so the worker evaluates the three nested
    /// authenticators in reverse order `2 -> 1 -> 0` without learning inner labels, relay streams,
    /// or routing keys.
    pub fn build_affine_surb_envelope(
        &self,
        mode: AffineSurbMode,
        tick_id: u64,
        reply_payload_len: usize,
    ) -> (AffineSurbEnvelope, AffineSurbState) {
        let slot_len = mode.slot_len();
        let tail_len = 2 * slot_len;
        let macs = mode.macs_per_hop();

        // Travel order 0, 1, 2 = R_3, R_2, R_1 (circuit indices 2, 1, 0).
        let real_labels: [[u8; COMPACT_LABEL_LEN]; HOPS] = std::array::from_fn(|t| {
            let c = HOPS - 1 - t;
            compact_lookup_label(&self.preauth_keys[c], &self.setup_transcripts[c], 1, tick_id)
        });
        let hops: [AffineBwdHopKeys; HOPS] = std::array::from_fn(|t| {
            let c = HOPS - 1 - t;
            derive_affine_bwd_hop(
                &self.keys_bwd[c],
                &self.setup_transcripts[c],
                mode,
                reply_payload_len,
                self.cohort_id,
                tick_id,
            )
        });

        // Precompute the 2*slot_len header-tail keystreams for hops 0 and 1 to unmask initial labels.
        let mut tail_ks_0 = Zeroizing::new(vec![0u8; tail_len]);
        ChaCha20::new((&*hops[0].stream_key).into(), (&[0u8; 12]).into()).apply_keystream(&mut tail_ks_0);
        let mut tail_ks_1 = Zeroizing::new(vec![0u8; tail_len]);
        ChaCha20::new((&*hops[1].stream_key).into(), (&[0u8; 12]).into()).apply_keystream(&mut tail_ks_1);

        let mut initial_labels = [[0u8; COMPACT_LABEL_LEN]; HOPS];
        initial_labels[0] = real_labels[0];
        for b in 0..COMPACT_LABEL_LEN {
            initial_labels[1][b] = real_labels[1][b] ^ tail_ks_0[b];
            initial_labels[2][b] = real_labels[2][b] ^ tail_ks_0[slot_len + b] ^ tail_ks_1[b];
        }

        // Single zero-tag, zero-payload simulation across hops 0 -> 1 -> 2.
        let mut sim_slots = Zeroizing::new(vec![0u8; HOPS * slot_len]);
        for t in 0..HOPS {
            sim_slots[t * slot_len..t * slot_len + COMPACT_LABEL_LEN]
                .copy_from_slice(&initial_labels[t]);
        }
        let mut sim_payload = Zeroizing::new(vec![0u8; reply_payload_len]);
        let mut eval_keys = Vec::with_capacity(HOPS * macs);

        for t in 0..HOPS {
            debug_assert_eq!(&sim_slots[..COMPACT_LABEL_LEN], &real_labels[t]);
            let label_slice = &sim_slots[..COMPACT_LABEL_LEN];
            let tail_slice = &sim_slots[slot_len..];
            for j in 0..macs {
                let tag_at = COMPACT_LABEL_LEN + j * 16;
                let q_slice = &sim_slots[tag_at..tag_at + 16];
                let p0 = polyval_affine_c(
                    &hops[t].h_keys[j],
                    tick_id,
                    self.cohort_id,
                    mode,
                    label_slice,
                    tail_slice,
                    &sim_payload,
                );
                let mut v_const = [0u8; 16];
                for b in 0..16 {
                    v_const[b] = q_slice[b] ^ hops[t].b_masks[j][b] ^ p0[b];
                }
                eval_keys.push(AffineEvalKey {
                    h_key: hops[t].h_keys[j],
                    v_const,
                });
            }
            if t + 1 < HOPS {
                sim_slots.copy_within(slot_len.., 0);
                let nonce = [0u8; 12];
                let mut cipher = ChaCha20::new((&*hops[t].stream_key).into(), (&nonce).into());
                cipher.apply_keystream(&mut sim_slots[..tail_len]);
                cipher.apply_keystream(&mut sim_payload);
                sim_slots[tail_len..].copy_from_slice(&hops[t].dummy_slot);
            }
        }

        let mut reply_key = [0u8; 32];
        OsRng.fill_bytes(&mut reply_key);
        let env = AffineSurbEnvelope {
            mode,
            cohort_id: self.cohort_id,
            initial_labels,
            eval_keys,
            reply_key,
        };
        let state = AffineSurbState {
            mode,
            tick_id,
            reply_payload_len,
            initial_labels,
            reply_key,
        };
        (env, state)
    }

    /// Remove the three backward relay stream masks and authenticate/decrypt the worker's
    /// 128-bit SIV-AEAD reply.
    pub fn open_affine_surb_reply(
        &self,
        state: &AffineSurbState,
        bwd: &AffineBackwardPacket,
    ) -> Result<Vec<u8>, HornetError> {
        if bwd.mode != state.mode
            || bwd.tick_id != state.tick_id
            || bwd.cohort_id != self.cohort_id
            || bwd.payload.len() != state.reply_payload_len
            || state.reply_payload_len < SURB_E2E_TAG_LEN
        {
            return Err(HornetError::SurbReplyAuthFailed);
        }
        let tail_len = 2 * state.mode.slot_len();
        let mut buf = Zeroizing::new(bwd.payload.clone());
        for t in 0..HOPS {
            let c = HOPS - 1 - t;
            let stream_key = derive_affine_bwd_stream_key(
                &self.keys_bwd[c],
                &self.setup_transcripts[c],
                state.mode,
                state.reply_payload_len,
                self.cohort_id,
                state.tick_id,
            );
            let mut cipher = ChaCha20::new((&*stream_key).into(), (&[0u8; 12]).into());
            cipher.seek(tail_len as u32);
            cipher.apply_keystream(&mut buf);
        }
        affine_e2e_open_siv(
            &state.reply_key,
            state.tick_id,
            self.cohort_id,
            state.mode,
            state.reply_payload_len,
            &state.initial_labels,
            &buf,
        )
    }
}

// ============================================================================
// KDF, Nonce Derivation, Hybrid Worker KEM & RFC 8439 Helpers
// ============================================================================

/// Canonical `pq_root` digest binding a relay's `id`, `mlkem768_ek`, and `decaf448_pk`.
pub fn relay_onion_pq_root(relay_id: u32, pk: &RelayOnionPublicKey) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"DRGHOR03/RELAY_PQ_ROOT");
    h.update(&relay_id.to_le_bytes());
    h.update(&pk.mlkem768_ek);
    h.update(pk.decaf448_pk.compress().as_bytes());
    *h.finalize().as_bytes()
}

fn relay_onion_pk_msg(relay_id: u32, operator_id: &OperatorId, pk: &RelayOnionPublicKey) -> Vec<u8> {
    let mut out = Vec::with_capacity(17 + 4 + 32 + MLKEM_EK_LEN + ALPHA_LEN);
    out.extend_from_slice(b"DRGHOR03/RELAY_PK");
    out.extend_from_slice(&relay_id.to_le_bytes());
    out.extend_from_slice(operator_id.as_bytes());
    out.extend_from_slice(&pk.mlkem768_ek);
    out.extend_from_slice(pk.decaf448_pk.compress().as_bytes());
    out
}

/// Verify a relay's `NodeDescriptor` (`ROLE_ONION_RELAY`, `mlkem768_ek_hash`) and its Ed448
/// signature binding its epoch [`RelayOnionPublicKey`].
pub fn verify_relay_onion_pk(
    descriptor: &NodeDescriptor,
    relay_id: u32,
    pk: &RelayOnionPublicKey,
    sig: &Ed448Signature,
) -> Result<(), HornetError> {
    descriptor
        .verify_descriptor()
        .map_err(|_| HornetError::InvalidRelayDescriptor)?;
    if (descriptor.roles_mask & ROLE_ONION_RELAY) != ROLE_ONION_RELAY {
        return Err(HornetError::InvalidRelayDescriptor);
    }
    if descriptor.mlkem768_ek_hash != pk.ek_hash() {
        return Err(HornetError::InvalidRelayDescriptor);
    }
    if !pk.is_valid() {
        return Err(HornetError::InvalidAlphaPoint);
    }
    let msg = relay_onion_pk_msg(relay_id, &descriptor.operator_id, pk);
    descriptor
        .ed448_pk
        .verify_ctx_strict(PROTOCOL_TAG, &msg, sig)
        .map_err(|_| HornetError::InvalidRelayDescriptor)
}

/// Generate a fresh OS-random hybrid `ML-KEM-768 + Decaf448` worker / gateway keypair.
pub fn generate_worker_keypair() -> WorkerKeypair {
    let mut rng = OsRng;
    let kem_dk = Arc::new(MlKem768DecapsKey::from_rng(&mut rng));
    let dh_sk = Decaf448Scalar::random(&mut rng);
    let public = WorkerPublicKey {
        mlkem768_ek: *kem_dk.encapsulation_key(),
        decaf448_pk: Decaf448Point::mul_base(&dh_sk),
    };
    WorkerKeypair {
        kem_dk,
        dh_sk,
        public,
    }
}

fn derive_worker_session_key_hybrid(
    worker_id: u32,
    ss_kem: &[u8; 32],
    ss_dh: &[u8; DECAF448_LEN],
    mlkem_ct: &[u8; MLKEM_CT_LEN],
    ephem_dh: &[u8; DECAF448_LEN],
    ek_hash: &[u8; 32],
    worker_dh_pk: &[u8; DECAF448_LEN],
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"DRGHOR03/WORKER_SESSION_KEY/v1");
    h.update(&worker_id.to_le_bytes());
    h.update(ss_kem);
    h.update(ss_dh);
    h.update(mlkem_ct);
    h.update(ephem_dh);
    h.update(ek_hash);
    h.update(worker_dh_pk);
    *h.finalize().as_bytes()
}

/// Client-side hybrid `ML-KEM-768 + Decaf448` session key encapsulation to `worker_pk`.
/// Returns `(capsule, worker_key)` where `worker_key` is invisible to all relays and quantum-safe.
pub fn encapsulate_worker_session_key(
    worker_pk: &WorkerPublicKey,
    worker_id: u32,
) -> Result<(WorkerSessionCapsule, [u8; 32]), HornetError> {
    if worker_pk.decaf448_pk.is_identity() {
        return Err(HornetError::InvalidAlphaPoint);
    }
    let mut rng = OsRng;
    let (mlkem_ct, mut ss_kem) = mlkem768::encapsulate_with_rng(&worker_pk.mlkem768_ek, &mut rng)
        .map_err(|_| HornetError::InvalidKemKey)?;
    let mut e = Decaf448Scalar::random(&mut rng);
    let ephem_dh = Decaf448Point::mul_base(&e).compress().0;
    let mut ss_dh = worker_pk.decaf448_pk.scalar_mul(&e).compress().0;
    e.zeroize();
    let ek_hash = worker_pk.ek_hash();
    let worker_dh_pk = worker_pk.decaf448_pk.compress().0;
    let key = derive_worker_session_key_hybrid(
        worker_id,
        &ss_kem,
        &ss_dh,
        &mlkem_ct,
        &ephem_dh,
        &ek_hash,
        &worker_dh_pk,
    );
    ss_kem.zeroize();
    ss_dh.zeroize();
    Ok((WorkerSessionCapsule { mlkem_ct, ephem_dh }, key))
}

/// Worker-side hybrid `ML-KEM-768 + Decaf448` session key decapsulation matching
/// [`encapsulate_worker_session_key`].
pub fn decapsulate_worker_session_key(
    worker_kp: &WorkerKeypair,
    capsule: &WorkerSessionCapsule,
    worker_id: u32,
) -> Result<[u8; 32], HornetError> {
    let ephem_pt = CompressedDecaf448(capsule.ephem_dh)
        .decompress()
        .ok_or(HornetError::InvalidAlphaPoint)?;
    if ephem_pt.is_identity() {
        return Err(HornetError::InvalidAlphaPoint);
    }
    let mut ss_kem = worker_kp
        .kem_dk
        .decapsulate(&capsule.mlkem_ct)
        .map_err(|_| HornetError::CryptoError)?;
    let mut ss_dh = ephem_pt.scalar_mul(&worker_kp.dh_sk).compress().0;
    let ek_hash = worker_kp.public.ek_hash();
    let worker_dh_pk = worker_kp.public.decaf448_pk.compress().0;
    let key = derive_worker_session_key_hybrid(
        worker_id,
        &ss_kem,
        &ss_dh,
        &capsule.mlkem_ct,
        &capsule.ephem_dh,
        &ek_hash,
        &worker_dh_pk,
    );
    ss_kem.zeroize();
    ss_dh.zeroize();
    Ok(key)
}

/// Establish a single-hop forwarding segment at `relay` using the **standard** `DRGHOR03` hybrid
/// setup RPC (`relay.process_pq_setup` or `relay.process_pq_setup_with_pass` when `pass_ctx` is
/// provided), so `relay` observes zero cover-specific setup RPCs distinguishable from client
/// circuits.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub(crate) fn setup_single_hop_pq(
    relay: &RelayNode,
    cohort_id: u32,
    t_start: u32,
    t_end: u32,
    prev_hop_id: u32,
    next_hop_id: u32,
    pass_ctx: Option<(&EpochPass, &mut RelayStampVerifier)>,
) -> Result<([u8; 32], [u8; 32], [u8; FS_SEALED_LEN], [u8; FS_SEALED_LEN], [u8; 32]), HornetError> {
    if t_end <= t_start {
        return Err(HornetError::InvalidTickRange { t_start, t_end });
    }
    if !relay.onion_pk.is_valid() {
        return Err(HornetError::InvalidAlphaPoint);
    }
    let mut rng = OsRng;
    let (mlkem_ct, mut ss_kem) =
        mlkem768::encapsulate_with_rng(&relay.onion_pk.mlkem768_ek, &mut rng)
            .map_err(|_| HornetError::InvalidKemKey)?;
    let mut ephem_sk = Decaf448Scalar::random(&mut rng);
    let ephem_dh = Decaf448Point::mul_base(&ephem_sk).compress().0;
    let mut ss_dh = relay.onion_pk.decaf448_pk.scalar_mul(&ephem_sk).compress().0;
    ephem_sk.zeroize();

    let ek_hash = relay.onion_pk.ek_hash();
    let relay_dh_pk = relay.onion_pk.decaf448_pk.compress().0;
    let k_setup = Zeroizing::new(derive_pq_setup_key(
        relay.id,
        &ss_kem,
        &ss_dh,
        &mlkem_ct,
        &ephem_dh,
        &ek_hash,
        &relay_dh_pk,
    ));
    ss_kem.zeroize();
    ss_dh.zeroize();
    let capsule = SetupCapsule { mlkem_ct, ephem_dh };

    let meta = SetupMeta {
        cohort_id,
        t_start,
        t_end,
        next_hop_id,
        prev_hop_id,
    };
    let pass_bytes = pass_ctx.as_ref().map(|(p, _)| p.to_bytes());
    let mut pt = Vec::with_capacity(SETUP_META_LEN + pass_bytes.as_ref().map_or(0, Vec::len));
    pt.extend_from_slice(&meta.encode());
    if let Some(pb) = pass_bytes {
        pt.extend_from_slice(&pb);
    }
    let mut nonce = [0u8; 12];
    rng.fill_bytes(&mut nonce);
    let cipher = ChaCha20Poly1305::new((&*k_setup).into());
    let aad = setup_aad(b"DRGHOR03/SETUP", relay.id);
    let tag = cipher
        .encrypt_in_place_detached(Nonce::from_slice(&nonce), &aad, &mut pt)
        .map_err(|_| HornetError::CryptoError)?;
    let mut enc_meta = Vec::with_capacity(12 + pt.len() + 16);
    enc_meta.extend_from_slice(&nonce);
    enc_meta.extend_from_slice(&pt);
    enc_meta.extend_from_slice(tag.as_slice());

    let out = match pass_ctx {
        Some((_, verifier)) => relay.process_pq_setup_with_pass(&capsule, &enc_meta, verifier)?,
        None => relay.process_pq_setup(&capsule, &enc_meta)?,
    };
    let enc = &out.encrypted_reply;
    let r_nonce = Nonce::from_slice(&enc[..12]);
    let mut reply_pt = Zeroizing::new([0u8; SETUP_REPLY_PT_LEN]);
    reply_pt.copy_from_slice(&enc[12..12 + SETUP_REPLY_PT_LEN]);
    let r_tag = Tag::from_slice(&enc[12 + SETUP_REPLY_PT_LEN..]);
    let r_aad = setup_aad(b"DRGHOR03/REPLY", relay.id);
    cipher
        .decrypt_in_place_detached(r_nonce, &r_aad, &mut *reply_pt, r_tag)
        .map_err(|_| HornetError::SetupReplyAuthFailed)?;

    let mut fs_fwd = [0u8; FS_SEALED_LEN];
    let mut fs_bwd = [0u8; FS_SEALED_LEN];
    let mut preauth_key = [0u8; 32];
    fs_fwd.copy_from_slice(&reply_pt[..FS_SEALED_LEN]);
    fs_bwd.copy_from_slice(&reply_pt[FS_SEALED_LEN..2 * FS_SEALED_LEN]);
    preauth_key.copy_from_slice(&reply_pt[2 * FS_SEALED_LEN..]);
    let k_fwd = derive_hop_fwd_key(&k_setup);
    let k_bwd = derive_hop_bwd_key(&k_setup);
    Ok((k_fwd, k_bwd, fs_fwd, fs_bwd, preauth_key))
}

fn is_all_zero_key_ct(key: &[u8; 32]) -> bool {
    let mut acc = 0u8;
    for &b in key {
        acc |= b;
    }
    acc == 0
}

fn worker_e2e_tick_key(worker_key: &[u8; 32], tick_id: u64, cohort_id: u32) -> Zeroizing<[u8; 32]> {
    let mut h = blake3::Hasher::new_keyed(worker_key);
    h.update(b"DRGHOR03/WORKER_E2E_FWD_KEY/v1");
    h.update(&tick_id.to_le_bytes());
    h.update(&cohort_id.to_le_bytes());
    Zeroizing::new(*h.finalize().as_bytes())
}

#[inline]
fn worker_e2e_aad(tick_id: u64, cohort_id: u32) -> [u8; 38] {
    let mut out = [0u8; 38];
    out[..26].copy_from_slice(b"DRGHOR03/WORKER_E2E_FWD/v1");
    out[26..34].copy_from_slice(&tick_id.to_le_bytes());
    out[34..38].copy_from_slice(&cohort_id.to_le_bytes());
    out
}

pub fn seal_worker_payload(
    worker_key: &[u8; 32],
    tick_id: u64,
    cohort_id: u32,
    plaintext: &[u8],
) -> Result<Vec<u8>, HornetError> {
    if is_all_zero_key_ct(worker_key) {
        return Err(HornetError::WorkerPayloadAuthFailed);
    }
    let mut nonce = [0u8; WORKER_E2E_NONCE_LEN];
    OsRng.fill_bytes(&mut nonce);
    let k_tick = worker_e2e_tick_key(worker_key, tick_id, cohort_id);
    let aad = worker_e2e_aad(tick_id, cohort_id);
    let mut out = Vec::with_capacity(WORKER_E2E_OVERHEAD + plaintext.len());
    out.extend_from_slice(&nonce);
    out.extend_from_slice(plaintext);
    let cipher = ChaCha20Poly1305::new((&*k_tick).into());
    let tag = cipher
        .encrypt_in_place_detached(
            Nonce::from_slice(&nonce),
            &aad,
            &mut out[WORKER_E2E_NONCE_LEN..],
        )
        .map_err(|_| HornetError::CryptoError)?;
    out.extend_from_slice(tag.as_slice());
    Ok(out)
}

pub fn open_worker_payload(
    worker_key: &[u8; 32],
    tick_id: u64,
    cohort_id: u32,
    sealed: &[u8],
) -> Result<Vec<u8>, HornetError> {
    if is_all_zero_key_ct(worker_key) || sealed.len() < WORKER_E2E_OVERHEAD {
        return Err(HornetError::WorkerPayloadAuthFailed);
    }
    let nonce = Nonce::from_slice(&sealed[..WORKER_E2E_NONCE_LEN]);
    let ct_end = sealed.len() - WORKER_E2E_TAG_LEN;
    let tag = Tag::from_slice(&sealed[ct_end..]);
    let mut pt = sealed[WORKER_E2E_NONCE_LEN..ct_end].to_vec();
    let k_tick = worker_e2e_tick_key(worker_key, tick_id, cohort_id);
    let aad = worker_e2e_aad(tick_id, cohort_id);
    let cipher = ChaCha20Poly1305::new((&*k_tick).into());
    cipher
        .decrypt_in_place_detached(nonce, &aad, &mut pt, tag)
        .map_err(|_| HornetError::WorkerPayloadAuthFailed)?;
    Ok(pt)
}

fn worker_sealed_key(
    ss_kem: &[u8; 32],
    ss_dh: &[u8; DECAF448_LEN],
    mlkem_ct: &[u8; MLKEM_CT_LEN],
    ephem_dh: &[u8; DECAF448_LEN],
    worker_ek_hash: &[u8; 32],
    worker_dh_pk: &[u8; DECAF448_LEN],
    tick_id: u64,
    cohort_id: u32,
) -> Zeroizing<[u8; 32]> {
    let mut h = blake3::Hasher::new();
    h.update(b"DRGHOR03/WORKER_SEALED_KEY/v1");
    h.update(ss_kem);
    h.update(ss_dh);
    h.update(mlkem_ct);
    h.update(ephem_dh);
    h.update(worker_ek_hash);
    h.update(worker_dh_pk);
    h.update(&tick_id.to_le_bytes());
    h.update(&cohort_id.to_le_bytes());
    Zeroizing::new(*h.finalize().as_bytes())
}

fn worker_sealed_aad(
    tick_id: u64,
    cohort_id: u32,
    mlkem_ct: &[u8; MLKEM_CT_LEN],
    ephem_dh: &[u8; DECAF448_LEN],
    worker_ek_hash: &[u8; 32],
    worker_dh_pk: &[u8; DECAF448_LEN],
) -> [u8; 29 + 8 + 4 + 32 + 32 + 2 * DECAF448_LEN] {
    let ct_hash = *blake3::hash(mlkem_ct).as_bytes();
    let mut aad = [0u8; 29 + 8 + 4 + 32 + 32 + 2 * DECAF448_LEN];
    aad[..29].copy_from_slice(b"DRGHOR03/WORKER_SEALED_AAD/v1");
    aad[29..37].copy_from_slice(&tick_id.to_le_bytes());
    aad[37..41].copy_from_slice(&cohort_id.to_le_bytes());
    aad[41..73].copy_from_slice(&ct_hash);
    aad[73..105].copy_from_slice(worker_ek_hash);
    aad[105..105 + DECAF448_LEN].copy_from_slice(ephem_dh);
    aad[105 + DECAF448_LEN..].copy_from_slice(worker_dh_pk);
    aad
}

/// Stateless multi-client post-quantum hybrid anonymous sealed-box encryption to a worker/gateway
/// [`WorkerPublicKey`] (`1,088 B` `ML-KEM-768` ciphertext + `56 B` ephemeral `Decaf448` point +
/// `ChaCha20-Poly1305` ciphertext + `16 B` tag = [`WORKER_SEALED_OVERHEAD`] = `1,160 B`).
pub fn seal_worker_payload_anonymous(
    worker_pk: &WorkerPublicKey,
    tick_id: u64,
    cohort_id: u32,
    plaintext: &[u8],
) -> Result<Vec<u8>, HornetError> {
    if worker_pk.decaf448_pk.is_identity() {
        return Err(HornetError::InvalidAlphaPoint);
    }
    let mut rng = OsRng;
    let (mlkem_ct, mut ss_kem) = mlkem768::encapsulate_with_rng(&worker_pk.mlkem768_ek, &mut rng)
        .map_err(|_| HornetError::InvalidKemKey)?;
    let mut e = Decaf448Scalar::random(&mut rng);
    let ephem_dh = Decaf448Point::mul_base(&e).compress().0;
    let mut ss_dh = worker_pk.decaf448_pk.scalar_mul(&e).compress().0;
    e.zeroize();
    let worker_ek_hash = worker_pk.ek_hash();
    let worker_dh_pk = worker_pk.decaf448_pk.compress().0;
    let key = worker_sealed_key(
        &ss_kem,
        &ss_dh,
        &mlkem_ct,
        &ephem_dh,
        &worker_ek_hash,
        &worker_dh_pk,
        tick_id,
        cohort_id,
    );
    ss_kem.zeroize();
    ss_dh.zeroize();
    let aad = worker_sealed_aad(
        tick_id,
        cohort_id,
        &mlkem_ct,
        &ephem_dh,
        &worker_ek_hash,
        &worker_dh_pk,
    );
    let cipher = ChaCha20Poly1305::new((&*key).into());
    let nonce = [0u8; 12];
    let mut out = Vec::with_capacity(WORKER_SEALED_OVERHEAD + plaintext.len());
    out.extend_from_slice(&mlkem_ct);
    out.extend_from_slice(&ephem_dh);
    out.extend_from_slice(plaintext);
    let tag = cipher
        .encrypt_in_place_detached(
            (&nonce).into(),
            &aad,
            &mut out[MLKEM_CT_LEN + DECAF448_LEN..],
        )
        .map_err(|_| HornetError::CryptoError)?;
    out.extend_from_slice(tag.as_slice());
    Ok(out)
}

/// Verify and decrypt a post-quantum hybrid anonymous sealed-box forward payload created by
/// [`seal_worker_payload_anonymous`].
pub fn open_worker_payload_anonymous(
    worker_kp: &WorkerKeypair,
    tick_id: u64,
    cohort_id: u32,
    sealed: &[u8],
) -> Result<Vec<u8>, HornetError> {
    if worker_kp.public.decaf448_pk.is_identity() || sealed.len() < WORKER_SEALED_OVERHEAD {
        return Err(HornetError::WorkerPayloadAuthFailed);
    }
    let mlkem_ct: &[u8; MLKEM_CT_LEN] = sealed[..MLKEM_CT_LEN]
        .try_into()
        .map_err(|_| HornetError::WorkerPayloadAuthFailed)?;
    let mut ephem_dh = [0u8; DECAF448_LEN];
    ephem_dh.copy_from_slice(&sealed[MLKEM_CT_LEN..MLKEM_CT_LEN + DECAF448_LEN]);
    let ephem_pt = CompressedDecaf448(ephem_dh)
        .decompress()
        .ok_or(HornetError::WorkerPayloadAuthFailed)?;
    if ephem_pt.is_identity() {
        return Err(HornetError::WorkerPayloadAuthFailed);
    }
    let mut ss_kem = worker_kp
        .kem_dk
        .decapsulate(mlkem_ct)
        .map_err(|_| HornetError::WorkerPayloadAuthFailed)?;
    let mut ss_dh = ephem_pt.scalar_mul(&worker_kp.dh_sk).compress().0;
    let worker_ek_hash = worker_kp.public.ek_hash();
    let worker_dh_pk = worker_kp.public.decaf448_pk.compress().0;
    let key = worker_sealed_key(
        &ss_kem,
        &ss_dh,
        mlkem_ct,
        &ephem_dh,
        &worker_ek_hash,
        &worker_dh_pk,
        tick_id,
        cohort_id,
    );
    ss_kem.zeroize();
    ss_dh.zeroize();
    let aad = worker_sealed_aad(
        tick_id,
        cohort_id,
        mlkem_ct,
        &ephem_dh,
        &worker_ek_hash,
        &worker_dh_pk,
    );
    let cipher = ChaCha20Poly1305::new((&*key).into());
    let nonce = [0u8; 12];
    let ct_end = sealed.len() - WORKER_E2E_TAG_LEN;
    let tag = Tag::from_slice(&sealed[ct_end..]);
    let mut pt = sealed[MLKEM_CT_LEN + DECAF448_LEN..ct_end].to_vec();
    if cipher
        .decrypt_in_place_detached((&nonce).into(), &aad, &mut pt, tag)
        .is_err()
    {
        pt.zeroize();
        return Err(HornetError::WorkerPayloadAuthFailed);
    }
    Ok(pt)
}

fn derive_pq_setup_key(
    relay_id: u32,
    ss_kem: &[u8; 32],
    ss_dh: &[u8; DECAF448_LEN],
    mlkem_ct: &[u8; MLKEM_CT_LEN],
    ephem_dh: &[u8; DECAF448_LEN],
    relay_ek_hash: &[u8; 32],
    relay_dh_pk: &[u8; DECAF448_LEN],
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"DRGHOR03/SETUP_KEY/v1");
    h.update(&relay_id.to_le_bytes());
    h.update(ss_kem);
    h.update(ss_dh);
    h.update(mlkem_ct);
    h.update(ephem_dh);
    h.update(relay_ek_hash);
    h.update(relay_dh_pk);
    *h.finalize().as_bytes()
}

fn derive_hop_fwd_key(k_setup: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_keyed(k_setup);
    h.update(b"DRGHOR03/HOP_FWD_KEY/v1");
    *h.finalize().as_bytes()
}

fn derive_hop_bwd_key(k_setup: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_keyed(k_setup);
    h.update(b"DRGHOR03/HOP_BWD_KEY/v1");
    *h.finalize().as_bytes()
}

fn derive_relay_pay_session(k_fwd: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_keyed(k_fwd);
    h.update(b"DRGHOR03/RELAY_PAY_SESSION/v1");
    *h.finalize().as_bytes()
}

#[inline]
pub(crate) fn derive_tick_slot_token(k_dir: &[u8; 32], dir: u8, tick_id: u64) -> [u8; 16] {
    let mut h = blake3::Hasher::new_keyed(k_dir);
    h.update(b"DRGHOR03/TICK_TOKEN");
    h.update(&[dir]);
    h.update(&tick_id.to_le_bytes());
    let digest = h.finalize();
    let mut out = [0u8; 16];
    out.copy_from_slice(&digest.as_bytes()[..16]);
    out
}

/// The pre-screen cookie of one circuit at one relay: `BLAKE3_keyed(SV, "FS_PREAUTH_KEY" ||
/// relay_id || circuit_tag)`. Handed to the client in that circuit's setup reply only.
#[inline]
fn circuit_cookie(sv: &[u8; 32], relay_id: u32, circuit_tag: &[u8; 16]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_keyed(sv);
    h.update(b"DRGHOR03/FS_PREAUTH_KEY/v2");
    h.update(&relay_id.to_le_bytes());
    h.update(circuit_tag);
    *h.finalize().as_bytes()
}

/// The circuit id leading a pre-screen field in `tick`: fresh every tick, so it links no two
/// ticks of a circuit for anyone without the cookie.
#[inline]
fn preauth_circuit_id(cookie: &[u8; 32], dir: u8, tick_id: u64) -> [u8; PREAUTH_ID_LEN] {
    let mut h = blake3::Hasher::new_keyed(cookie);
    h.update(b"DRGHOR03/FS_PREAUTH_ID/v1");
    h.update(&[dir]);
    h.update(&tick_id.to_le_bytes());
    let mut out = [0u8; PREAUTH_ID_LEN];
    out.copy_from_slice(&h.finalize().as_bytes()[..PREAUTH_ID_LEN]);
    out
}

#[inline]
fn fs_wire_preauth_tag(
    cookie_key: &[u8; 32],
    dir: u8,
    tick_id: u64,
    cohort_id: u32,
    iv: &[u8; 12],
    wire_body: &[u8],
) -> [u8; FS_PREAUTH_TAG_LEN - PREAUTH_ID_LEN] {
    let mut h = blake3::Hasher::new_keyed(cookie_key);
    h.update(b"DRGHOR03/FS_PREAUTH/v2");
    h.update(&[dir]);
    h.update(&tick_id.to_le_bytes());
    h.update(&cohort_id.to_le_bytes());
    h.update(iv);
    h.update(wire_body);
    let digest = h.finalize();
    let mut out = [0u8; FS_PREAUTH_TAG_LEN - PREAUTH_ID_LEN];
    out.copy_from_slice(&digest.as_bytes()[..FS_PREAUTH_TAG_LEN - PREAUTH_ID_LEN]);
    out
}

#[inline]
fn tags_equal_ct(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (x, y) in a.iter().zip(b) {
        diff |= x ^ y;
    }
    diff == 0
}

fn fs_wire_key(
    shared: &[u8; 32],
    ct: &[u8; MLKEM_CT_LEN],
    relay_ek: &[u8; MLKEM_EK_LEN],
    dir: u8,
    tick_id: u64,
    cohort_id: u32,
    iv: &[u8; 12],
) -> Zeroizing<[u8; 32]> {
    let mut h = blake3::Hasher::new();
    h.update(b"DRGHOR03/FS_WIRE_KEY/v1");
    h.update(shared);
    h.update(ct);
    h.update(relay_ek);
    h.update(&[dir]);
    h.update(&tick_id.to_le_bytes());
    h.update(&cohort_id.to_le_bytes());
    h.update(iv);
    Zeroizing::new(*h.finalize().as_bytes())
}

fn fs_wire_aad(
    dir: u8,
    tick_id: u64,
    cohort_id: u32,
    iv: &[u8; 12],
    ct: &[u8; MLKEM_CT_LEN],
    relay_ek: &[u8; MLKEM_EK_LEN],
) -> [u8; 23 + 1 + 8 + 4 + 12 + 64] {
    let ct_hash = *blake3::hash(ct).as_bytes();
    let ek_hash = *blake3::hash(relay_ek).as_bytes();
    let mut aad = [0u8; 23 + 1 + 8 + 4 + 12 + 64];
    aad[..23].copy_from_slice(b"DRGHOR03/FS_WIRE_AAD/v1");
    aad[23] = dir;
    aad[24..32].copy_from_slice(&tick_id.to_le_bytes());
    aad[32..36].copy_from_slice(&cohort_id.to_le_bytes());
    aad[36..48].copy_from_slice(iv);
    aad[48..80].copy_from_slice(&ct_hash);
    aad[80..112].copy_from_slice(&ek_hash);
    aad
}

/// Freshly re-seal an `SV_i`-authenticated `FSHeader` for the wire under FIPS 203 `ML-KEM-768`
/// to `relay_ek`, prefixed with an `O(1)` stateless epoch-rotated symmetric pre-screen MAC under
/// `preauth_key`:
/// `preauth_tag (16 B) || mlkem_ct (1,088 B) || ChaCha20Poly1305_{BLAKE3(ss || hop_aad)}(fs_sealed)`.
#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn seal_fs_wire(
    relay_ek: &[u8; MLKEM_EK_LEN],
    preauth_key: &[u8; 32],
    fs_sealed: &[u8; FS_SEALED_LEN],
    dir: u8,
    tick_id: u64,
    cohort_id: u32,
    iv: &[u8; 12],
) -> Result<[u8; FS_WIRE_LEN], HornetError> {
    let (ct, mut shared) = mlkem768::encapsulate(relay_ek).map_err(|_| HornetError::InvalidKemKey)?;
    let key = fs_wire_key(&shared, &ct, relay_ek, dir, tick_id, cohort_id, iv);
    shared.zeroize();
    let aad = fs_wire_aad(dir, tick_id, cohort_id, iv, &ct, relay_ek);
    let cipher = ChaCha20Poly1305::new((&*key).into());
    let nonce = [0u8; 12];
    let mut out = [0u8; FS_WIRE_LEN];
    {
        let body = &mut out[FS_PREAUTH_TAG_LEN..];
        body[..MLKEM_CT_LEN].copy_from_slice(&ct);
        body[MLKEM_CT_LEN..MLKEM_CT_LEN + FS_SEALED_LEN].copy_from_slice(fs_sealed);
        let tag = cipher
            .encrypt_in_place_detached(
                (&nonce).into(),
                &aad,
                &mut body[MLKEM_CT_LEN..MLKEM_CT_LEN + FS_SEALED_LEN],
            )
            .map_err(|_| HornetError::CryptoError)?;
        body[MLKEM_CT_LEN + FS_SEALED_LEN..].copy_from_slice(tag.as_slice());
    }
    let mac = fs_wire_preauth_tag(
        preauth_key,
        dir,
        tick_id,
        cohort_id,
        iv,
        &out[FS_PREAUTH_TAG_LEN..],
    );
    out[..PREAUTH_ID_LEN].copy_from_slice(&preauth_circuit_id(preauth_key, dir, tick_id));
    out[PREAUTH_ID_LEN..FS_PREAUTH_TAG_LEN].copy_from_slice(&mac);
    Ok(out)
}

#[inline]
fn setup_aad(tag: &[u8; 14], relay_id: u32) -> [u8; 18] {
    let mut out = [0u8; 18];
    out[..14].copy_from_slice(tag);
    out[14..18].copy_from_slice(&relay_id.to_le_bytes());
    out
}

fn nested_setup_key(
    setup_key: &[u8; 32],
    direction: u8,
    relay_id: u32,
    hop_index: u8,
    capsule: &SetupCapsule,
    enc_meta: &[u8],
) -> Zeroizing<[u8; 32]> {
    let mut h = blake3::Hasher::new_keyed(setup_key);
    h.update(b"DRGHOR03/NESTED_SETUP/v1");
    h.update(&[direction, hop_index]);
    h.update(&relay_id.to_le_bytes());
    h.update(&capsule.mlkem_ct);
    h.update(&capsule.ephem_dh);
    h.update(enc_meta);
    Zeroizing::new(*h.finalize().as_bytes())
}

fn nested_setup_seal(key: &[u8; 32], plaintext: &[u8]) -> Result<Vec<u8>, HornetError> {
    let mut nonce = [0u8; 12];
    OsRng.fill_bytes(&mut nonce);
    let cipher = ChaCha20Poly1305::new(key.into());
    let mut buf = Zeroizing::new(plaintext.to_vec());
    let tag = cipher
        .encrypt_in_place_detached(Nonce::from_slice(&nonce), &[], &mut *buf)
        .map_err(|_| HornetError::CryptoError)?;
    let mut out = Vec::with_capacity(NESTED_SETUP_SEAL_OVERHEAD + buf.len());
    out.extend_from_slice(&nonce);
    out.extend_from_slice(&*buf);
    out.extend_from_slice(tag.as_slice());
    Ok(out)
}

fn nested_setup_open(key: &[u8; 32], sealed: &[u8]) -> Result<Vec<u8>, HornetError> {
    if sealed.len() <= NESTED_SETUP_SEAL_OVERHEAD {
        return Err(HornetError::NestedSetupFormat);
    }
    let cipher = ChaCha20Poly1305::new(key.into());
    let pt_len = sealed.len() - NESTED_SETUP_SEAL_OVERHEAD;
    let mut plain = Zeroizing::new(sealed[12..12 + pt_len].to_vec());
    cipher
        .decrypt_in_place_detached(
            Nonce::from_slice(&sealed[..12]),
            &[],
            &mut *plain,
            Tag::from_slice(&sealed[12 + pt_len..]),
        )
        .map_err(|_| HornetError::NestedSetupAuthFailed)?;
    let mut out = Vec::new();
    std::mem::swap(&mut out, &mut *plain);
    Ok(out)
}

#[derive(Clone)]
struct BackwardHopAuth {
    h_key: [u8; 16],
    mask: [u8; 16],
    delta: [u8; 16],
}

impl BackwardHopAuth {
    fn encode(&self) -> [u8; BWD_AUTH_PT_LEN] {
        let mut out = [0u8; BWD_AUTH_PT_LEN];
        out[..16].copy_from_slice(&self.h_key);
        out[16..32].copy_from_slice(&self.mask);
        out[32..].copy_from_slice(&self.delta);
        out
    }

    fn decode(pt: &[u8; BWD_AUTH_PT_LEN]) -> Self {
        let mut h_key = [0u8; 16];
        let mut mask = [0u8; 16];
        let mut delta = [0u8; 16];
        h_key.copy_from_slice(&pt[..16]);
        mask.copy_from_slice(&pt[16..32]);
        delta.copy_from_slice(&pt[32..]);
        Self { h_key, mask, delta }
    }

}

impl Drop for BackwardHopAuth {
    fn drop(&mut self) {
        self.h_key.zeroize();
        self.mask.zeroize();
        self.delta.zeroize();
    }
}

/// Raw POLYVAL over zero-padded 16-byte blocks. For equal-length messages this is XOR-linear.
fn polyval_tag(h_key: &[u8; 16], data: &[u8]) -> [u8; 16] {
    let mut hash = <Polyval as PolyvalKeyInit>::new(polyval::Key::from_slice(h_key));
    hash.update_padded(data);
    let tag = hash.finalize();
    let mut out = [0u8; 16];
    out.copy_from_slice(&tag);
    out
}

fn bwd_payload_keystream(k: &[u8; 32], tick_id: u64, iv: &[u8; 12], len: usize) -> Vec<u8> {
    let mut out = vec![0u8; len];
    let mut cipher = ChaCha20::new(k.into(), (&bwd_nonce(tick_id, iv)).into());
    cipher.seek((BWD_AHDR_LEN - BWD_SLOT_LEN) as u32);
    cipher.apply_keystream(&mut out);
    out
}

fn bwd_worker_auth(reply_key: &[u8; 32], hop: usize) -> ([u8; 16], [u8; 16]) {
    let mut h = blake3::Hasher::new_keyed(reply_key);
    h.update(b"DRGHOR03/BWD_WORKER_AUTH/v1");
    h.update(&(hop as u8).to_le_bytes());
    let digest = h.finalize();
    let mut h_key = [0u8; 16];
    let mut mask = [0u8; 16];
    h_key.copy_from_slice(&digest.as_bytes()[..16]);
    mask.copy_from_slice(&digest.as_bytes()[16..]);
    (h_key, mask)
}

fn bwd_auth_key(
    k: &[u8; 32],
    tick_id: u64,
    cohort_id: u32,
    iv: &[u8; 12],
) -> Zeroizing<[u8; 32]> {
    let mut h = blake3::Hasher::new_keyed(k);
    h.update(b"DRGHOR03/BWD_PAYLOAD_AUTH_KEY/v1");
    h.update(&tick_id.to_le_bytes());
    h.update(&cohort_id.to_le_bytes());
    h.update(iv);
    Zeroizing::new(*h.finalize().as_bytes())
}

fn bwd_auth_aad(tick_id: u64, cohort_id: u32, iv: &[u8; 12]) -> [u8; 40] {
    let mut out = [0u8; 40];
    out[..16].copy_from_slice(b"DRGHOR03/BWDAUTH");
    out[16..24].copy_from_slice(&tick_id.to_le_bytes());
    out[24..28].copy_from_slice(&cohort_id.to_le_bytes());
    out[28..40].copy_from_slice(iv);
    out
}

fn seal_bwd_hop_auth(
    k: &[u8; 32],
    tick_id: u64,
    cohort_id: u32,
    iv: &[u8; 12],
    auth: &BackwardHopAuth,
) -> Result<[u8; BWD_AUTH_SEALED_LEN], HornetError> {
    let nonce = [0u8; 12];
    let key = bwd_auth_key(k, tick_id, cohort_id, iv);
    let cipher = ChaCha20Poly1305::new((&*key).into());
    let aad = bwd_auth_aad(tick_id, cohort_id, iv);
    let mut pt = auth.encode();
    let tag = cipher
        .encrypt_in_place_detached(Nonce::from_slice(&nonce), &aad, &mut pt)
        .map_err(|_| HornetError::CryptoError)?;
    let mut out = [0u8; BWD_AUTH_SEALED_LEN];
    out[..BWD_AUTH_PT_LEN].copy_from_slice(&pt);
    out[BWD_AUTH_PT_LEN..].copy_from_slice(tag.as_slice());
    pt.zeroize();
    Ok(out)
}

fn open_bwd_hop_auth(
    k: &[u8; 32],
    tick_id: u64,
    cohort_id: u32,
    iv: &[u8; 12],
    sealed: &[u8],
) -> Result<BackwardHopAuth, HornetError> {
    if sealed.len() != BWD_AUTH_SEALED_LEN {
        return Err(HornetError::ActiveTaggingRejected);
    }
    let nonce = [0u8; 12];
    let key = bwd_auth_key(k, tick_id, cohort_id, iv);
    let cipher = ChaCha20Poly1305::new((&*key).into());
    let aad = bwd_auth_aad(tick_id, cohort_id, iv);
    let mut pt = Zeroizing::new([0u8; BWD_AUTH_PT_LEN]);
    pt.copy_from_slice(&sealed[..BWD_AUTH_PT_LEN]);
    cipher
        .decrypt_in_place_detached(
            Nonce::from_slice(&nonce),
            &aad,
            &mut *pt,
            Tag::from_slice(&sealed[BWD_AUTH_PT_LEN..]),
        )
        .map_err(|_| HornetError::ActiveTaggingRejected)?;
    Ok(BackwardHopAuth::decode(&pt))
}

/// Add a valid one-hop payload authenticator to an R1-targeted cover packet. R2 holds this cover
/// circuit's backward key solely so its substituted cover is indistinguishable at R1.
pub(crate) fn seal_r1_cover_backward_auth(
    k: &[u8; 32],
    tick_id: u64,
    cohort_id: u32,
    iv: &[u8; 12],
    ahdr: &mut [u8; BWD_AHDR_LEN],
    payload: &[u8],
) -> [u8; 16] {
    let mut h_key = [0u8; 16];
    let mut mask = [0u8; 16];
    OsRng.fill_bytes(&mut h_key);
    OsRng.fill_bytes(&mut mask);
    let auth = BackwardHopAuth { h_key, mask, delta: [0u8; 16] };
    let sealed = seal_bwd_hop_auth(k, tick_id, cohort_id, iv, &auth).expect("seal R1 cover auth");
    ahdr[BWD_AUTH_AT..BWD_FLAGS_AT].copy_from_slice(&sealed);
    ahdr[BWD_FLAGS_AT..BWD_SLOT_LEN].fill(0);
    let mut tag = polyval_tag(&h_key, payload);
    for (t, m) in tag.iter_mut().zip(mask) {
        *t ^= m;
    }
    tag
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn build_surb_from_bwd_hops(
    relay_pks: &[RelayOnionPublicKey; HOPS],
    preauth_keys: &[[u8; 32]; HOPS],
    keys: &[[u8; 32]; HOPS],
    fs_bwd: &[[u8; FS_SEALED_LEN]; HOPS],
    tick_id: u64,
    cohort_id: u32,
    reply_payload_len: usize,
    reply_key: &[u8; 32],
) -> ([u8; BWD_AHDR_LEN], [u8; 12]) {
    const S: usize = BWD_SLOT_LEN;
    const MAC_AT: usize = FS_WIRE_LEN;
    const COVER_AT: usize = FS_WIRE_LEN + BWD_MAC_LEN;

    let mut iv_2 = [0u8; 12];
    OsRng.fill_bytes(&mut iv_2);
    let iv_1 = derive_next_iv(&keys[2], &iv_2);
    let iv_0 = derive_next_iv(&keys[1], &iv_1);
    let ivs = [iv_0, iv_1, iv_2];
    let mut payload_keystreams: [Vec<u8>; HOPS] = std::array::from_fn(|i| {
        bwd_payload_keystream(&keys[i], tick_id, &ivs[i], reply_payload_len)
    });
    let auths: [BackwardHopAuth; HOPS] = std::array::from_fn(|i| {
        let (h_key, mask) = bwd_worker_auth(reply_key, i);
        let mut downstream = vec![0u8; reply_payload_len];
        for ks in payload_keystreams.iter().skip(i + 1) {
            for (d, k) in downstream.iter_mut().zip(ks) {
                *d ^= k;
            }
        }
        let delta = polyval_tag(&h_key, &downstream);
        downstream.zeroize();
        BackwardHopAuth { h_key, mask, delta }
    });
    for ks in &mut payload_keystreams {
        ks.zeroize();
    }

    let mut ks_2 = [0u8; 2 * S];
    ChaCha20::new((&keys[2]).into(), (&bwd_nonce(tick_id, &iv_2)).into()).apply_keystream(&mut ks_2);
    let mut ks_1 = [0u8; 2 * S];
    ChaCha20::new((&keys[1]).into(), (&bwd_nonce(tick_id, &iv_1)).into()).apply_keystream(&mut ks_1);
    let pad_2 = prg_pad_bwd(&keys[2], tick_id, &iv_2);
    let pad_1 = prg_pad_bwd(&keys[1], tick_id, &iv_1);

    let wire_fs0 = seal_fs_wire(
        &relay_pks[0].mlkem768_ek,
        &preauth_keys[0],
        &fs_bwd[0],
        1,
        tick_id,
        cohort_id,
        &iv_0,
    )
    .expect("seal bwd fs0");
    let mut h0 = [0u8; 3 * S];
    h0[..FS_WIRE_LEN].copy_from_slice(&wire_fs0);
    h0[BWD_AUTH_AT..BWD_FLAGS_AT].copy_from_slice(
        &seal_bwd_hop_auth(&keys[0], tick_id, cohort_id, &iv_0, &auths[0])
            .expect("seal bwd auth0"),
    );
    for j in 0..S {
        h0[S + j] = pad_2[j] ^ ks_1[S + j];
    }
    h0[2 * S..].copy_from_slice(&pad_1);
    let beta_0 = bwd_header_mac(&keys[0], tick_id, &iv_0, &h0[COVER_AT..]);
    h0[MAC_AT..COVER_AT].copy_from_slice(&beta_0);

    let wire_fs1 = seal_fs_wire(
        &relay_pks[1].mlkem768_ek,
        &preauth_keys[1],
        &fs_bwd[1],
        1,
        tick_id,
        cohort_id,
        &iv_1,
    )
    .expect("seal bwd fs1");
    let mut h1 = [0u8; 3 * S];
    h1[..FS_WIRE_LEN].copy_from_slice(&wire_fs1);
    h1[BWD_AUTH_AT..BWD_FLAGS_AT].copy_from_slice(
        &seal_bwd_hop_auth(&keys[1], tick_id, cohort_id, &iv_1, &auths[1])
            .expect("seal bwd auth1"),
    );
    for j in 0..S {
        h1[S + j] = h0[j] ^ ks_1[j];
    }
    h1[2 * S..].copy_from_slice(&pad_2);
    let beta_1 = bwd_header_mac(&keys[1], tick_id, &iv_1, &h1[COVER_AT..]);
    h1[MAC_AT..COVER_AT].copy_from_slice(&beta_1);

    let wire_fs2 = seal_fs_wire(
        &relay_pks[2].mlkem768_ek,
        &preauth_keys[2],
        &fs_bwd[2],
        1,
        tick_id,
        cohort_id,
        &iv_2,
    )
    .expect("seal bwd fs2");
    let mut ahdr = [0u8; BWD_AHDR_LEN];
    ahdr[..FS_WIRE_LEN].copy_from_slice(&wire_fs2);
    ahdr[BWD_AUTH_AT..BWD_FLAGS_AT].copy_from_slice(
        &seal_bwd_hop_auth(&keys[2], tick_id, cohort_id, &iv_2, &auths[2])
            .expect("seal bwd auth2"),
    );
    for j in 0..2 * S {
        ahdr[S + j] = h1[j] ^ ks_2[j];
    }
    let beta_2 = bwd_header_mac(&keys[2], tick_id, &iv_2, &ahdr[COVER_AT..]);
    ahdr[MAC_AT..COVER_AT].copy_from_slice(&beta_2);
    (ahdr, iv_2)
}

pub(crate) fn seal_bwd_first_slot_mac(
    k: &[u8; 32],
    tick_id: u64,
    iv: &[u8; 12],
    ahdr: &mut [u8; BWD_AHDR_LEN],
) {
    let beta = bwd_header_mac(k, tick_id, iv, &ahdr[FS_WIRE_LEN + BWD_MAC_LEN..]);
    ahdr[FS_WIRE_LEN..FS_WIRE_LEN + BWD_MAC_LEN].copy_from_slice(&beta);
}

#[inline]
fn bwd_header_mac(k: &[u8; 32], tick_id: u64, iv: &[u8; 12], covered: &[u8]) -> [u8; BWD_MAC_LEN] {
    let mut h = blake3::Hasher::new_keyed(k);
    h.update(b"DRGHOR03/BMAC");
    h.update(&tick_id.to_le_bytes());
    h.update(iv);
    h.update(covered);
    let mut out = [0u8; BWD_MAC_LEN];
    out.copy_from_slice(&h.finalize().as_bytes()[..BWD_MAC_LEN]);
    out
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn build_surb_envelope_from_bwd_hops(
    relay_pks: &[RelayOnionPublicKey; HOPS],
    preauth_keys: &[[u8; 32]; HOPS],
    keys: &[[u8; 32]; HOPS],
    fs_bwd: &[[u8; FS_SEALED_LEN]; HOPS],
    tick_id: u64,
    cohort_id: u32,
    reply_payload_len: usize,
) -> SurbEnvelope {
    let mut reply_key = [0u8; 32];
    OsRng.fill_bytes(&mut reply_key);
    let (ahdr_bwd, iv_2) = build_surb_from_bwd_hops(
        relay_pks,
        preauth_keys,
        keys,
        fs_bwd,
        tick_id,
        cohort_id,
        reply_payload_len,
        &reply_key,
    );
    SurbEnvelope {
        ahdr_bwd,
        iv_2,
        reply_key,
        reply_payload_len: reply_payload_len as u64,
    }
}

#[inline]
fn derive_next_iv(k: &[u8; 32], iv: &[u8; 12]) -> [u8; 12] {
    let mut h = blake3::Hasher::new_keyed(k);
    h.update(b"IV");
    h.update(iv);
    let digest = h.finalize();
    let mut out = [0u8; 12];
    out.copy_from_slice(&digest.as_bytes()[..12]);
    out
}

#[inline]
fn fwd_nonce(tick_id: u64, iv: &[u8; 12]) -> [u8; 12] {
    let mut n = *iv;
    let tb = tick_id.to_le_bytes();
    for i in 0..8 {
        n[i] ^= tb[i];
    }
    n[11] &= 0x7f;
    n
}

#[inline]
fn bwd_nonce(tick_id: u64, iv: &[u8; 12]) -> [u8; 12] {
    let mut n = *iv;
    let tb = tick_id.to_le_bytes();
    for i in 0..8 {
        n[i] ^= tb[i];
    }
    n[11] |= 0x80;
    n
}

#[inline]
fn surb_e2e_nonce(tick_id: u64, iv_2: &[u8; 12]) -> [u8; 12] {
    let mut h = blake3::Hasher::new();
    h.update(b"DRGHOR03/SURB_E2E_NONCE");
    h.update(&tick_id.to_le_bytes());
    h.update(iv_2);
    let digest = h.finalize();
    let mut out = [0u8; 12];
    out.copy_from_slice(&digest.as_bytes()[..12]);
    out
}

#[inline]
fn surb_e2e_aad(tick_id: u64, cohort_id: u32) -> [u8; 28] {
    let mut out = [0u8; 28];
    out[..16].copy_from_slice(b"DRGHOR03/SURBE2E");
    out[16..24].copy_from_slice(&tick_id.to_le_bytes());
    out[24..28].copy_from_slice(&cohort_id.to_le_bytes());
    out
}

#[inline]
fn packet_aad(dir: u8, tick_id: u64, cohort_id: u32, flags: [u8; 4]) -> [u8; 17] {
    let mut a = [0u8; 17];
    a[0] = dir;
    a[1..9].copy_from_slice(&tick_id.to_le_bytes());
    a[9..13].copy_from_slice(&cohort_id.to_le_bytes());
    a[13..17].copy_from_slice(&flags);
    a
}

#[inline]
fn prg_pad_fwd(k: &[u8; 32], tick_id: u64, iv: &[u8; 12]) -> [u8; FWD_SLOT_LEN] {
    let mut h = blake3::Hasher::new_keyed(k);
    h.update(b"PADFWD");
    h.update(&tick_id.to_le_bytes());
    h.update(iv);
    let mut out = [0u8; FWD_SLOT_LEN];
    h.finalize_xof().fill(&mut out);
    out
}

#[inline]
fn prg_pad_bwd(k: &[u8; 32], tick_id: u64, iv: &[u8; 12]) -> [u8; BWD_SLOT_LEN] {
    let mut h = blake3::Hasher::new_keyed(k);
    h.update(b"BPAD");
    h.update(&tick_id.to_le_bytes());
    h.update(iv);
    let mut out = [0u8; BWD_SLOT_LEN];
    h.finalize_xof().fill(&mut out);
    out
}

#[inline]
fn chacha_aead_ks(k: &[u8; 32], nonce: &[u8; 12], byte_offset: u32, buf: &mut [u8]) {
    let mut c = ChaCha20::new(k.into(), nonce.into());
    c.seek(64u32 + byte_offset);
    c.apply_keystream(buf);
}

// ============================================================================
// Compact Label-Switched & Triangular Affine-Compiled POLYVAL Helpers
// ============================================================================

#[inline]
fn is_all_zero_16(x: &[u8; 16]) -> bool {
    let mut acc = 0u8;
    for &b in x {
        acc |= b;
    }
    acc == 0
}

/// Canonical per-hop hybrid setup transcript digest shared by client and relay.
fn setup_transcript_hash(relay_id: u32, capsule: &SetupCapsule, enc_meta: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"DRGHOR03/SETUP_TRANSCRIPT/v1");
    h.update(&relay_id.to_le_bytes());
    h.update(&capsule.mlkem_ct);
    h.update(&capsule.ephem_dh);
    h.update(&(enc_meta.len() as u64).to_le_bytes());
    h.update(enc_meta);
    *h.finalize().as_bytes()
}

/// Independent 16-byte per-hop, per-direction, per-tick lookup label derived from the circuit's
/// preauth cookie and setup transcript.
#[inline]
fn compact_lookup_label(
    cookie: &[u8; 32],
    setup_transcript: &[u8; 32],
    dir: u8,
    tick_id: u64,
) -> [u8; COMPACT_LABEL_LEN] {
    let mut h = blake3::Hasher::new_keyed(cookie);
    h.update(b"DRGHOR03/COMPACT_LABEL/v1");
    h.update(setup_transcript);
    h.update(&[dir]);
    h.update(&tick_id.to_le_bytes());
    let mut out = [0u8; COMPACT_LABEL_LEN];
    out.copy_from_slice(&h.finalize().as_bytes()[..COMPACT_LABEL_LEN]);
    out
}

fn compact_fwd_hop_key(k_fwd: &[u8; 32], setup_transcript: &[u8; 32]) -> Zeroizing<[u8; 32]> {
    let mut h = blake3::Hasher::new_keyed(k_fwd);
    h.update(b"DRGHOR03/COMPACT_FWD_KEY/v1");
    h.update(setup_transcript);
    Zeroizing::new(*h.finalize().as_bytes())
}

#[inline]
fn compact_fwd_aad(
    tick_id: u64,
    cohort_id: u32,
    flags: [u8; 4],
    label: &[u8; COMPACT_LABEL_LEN],
) -> [u8; 27 + 8 + 4 + 4 + COMPACT_LABEL_LEN] {
    let mut out = [0u8; 27 + 8 + 4 + 4 + COMPACT_LABEL_LEN];
    out[..27].copy_from_slice(b"DRGHOR03/COMPACT_FWD_AAD/v1");
    out[27..35].copy_from_slice(&tick_id.to_le_bytes());
    out[35..39].copy_from_slice(&cohort_id.to_le_bytes());
    out[39..43].copy_from_slice(&flags);
    out[43..].copy_from_slice(label);
    out
}

#[inline]
fn prg_pad_compact_fwd(k: &[u8; 32], tick_id: u64, iv: &[u8; 12]) -> [u8; COMPACT_FWD_SLOT_LEN] {
    let mut h = blake3::Hasher::new_keyed(k);
    h.update(b"DRGHOR03/COMPACT_PAD_FWD/v1");
    h.update(&tick_id.to_le_bytes());
    h.update(iv);
    let mut out = [0u8; COMPACT_FWD_SLOT_LEN];
    h.finalize_xof().fill(&mut out);
    out
}

struct AffineBwdHopKeys {
    h_keys: [[u8; 16]; 2],
    b_masks: [[u8; 16]; 2],
    stream_key: Zeroizing<[u8; 32]>,
    dummy_slot: Vec<u8>,
}

impl Drop for AffineBwdHopKeys {
    fn drop(&mut self) {
        for h in &mut self.h_keys {
            h.zeroize();
        }
        for b in &mut self.b_masks {
            b.zeroize();
        }
        self.dummy_slot.zeroize();
    }
}

fn update_affine_ctx(
    h: &mut blake3::Hasher,
    setup_transcript: &[u8; 32],
    mode: AffineSurbMode,
    payload_len: usize,
    cohort_id: u32,
    tick_id: u64,
) {
    h.update(setup_transcript);
    h.update(&[1u8, mode as u8]);
    h.update(&(payload_len as u64).to_le_bytes());
    h.update(&cohort_id.to_le_bytes());
    h.update(&tick_id.to_le_bytes());
}

fn derive_affine_bwd_stream_key(
    k_bwd: &[u8; 32],
    setup_transcript: &[u8; 32],
    mode: AffineSurbMode,
    payload_len: usize,
    cohort_id: u32,
    tick_id: u64,
) -> Zeroizing<[u8; 32]> {
    let mut h = blake3::Hasher::new_keyed(k_bwd);
    h.update(b"DRGHOR03/AFFINE_BWD/STREAM_KEY/v1");
    update_affine_ctx(&mut h, setup_transcript, mode, payload_len, cohort_id, tick_id);
    Zeroizing::new(*h.finalize().as_bytes())
}

fn derive_affine_bwd_hop(
    k_bwd: &[u8; 32],
    setup_transcript: &[u8; 32],
    mode: AffineSurbMode,
    payload_len: usize,
    cohort_id: u32,
    tick_id: u64,
) -> AffineBwdHopKeys {
    let macs = mode.macs_per_hop();
    let mut h_keys = [[0u8; 16]; 2];
    let mut b_masks = [[0u8; 16]; 2];
    for j in 0..macs {
        // Rejection-sample counter so POLYVAL key h_{i,j} is guaranteed nonzero.
        let mut ctr = 0u32;
        loop {
            let mut h = blake3::Hasher::new_keyed(k_bwd);
            h.update(b"DRGHOR03/AFFINE_BWD/POLYVAL_KEY/v1");
            update_affine_ctx(&mut h, setup_transcript, mode, payload_len, cohort_id, tick_id);
            h.update(&[j as u8]);
            h.update(&ctr.to_le_bytes());
            let digest = h.finalize();
            let mut candidate = [0u8; 16];
            candidate.copy_from_slice(&digest.as_bytes()[..16]);
            if !is_all_zero_16(&candidate) {
                h_keys[j] = candidate;
                break;
            }
            ctr = ctr.wrapping_add(1);
        }
        let mut hm = blake3::Hasher::new_keyed(k_bwd);
        hm.update(b"DRGHOR03/AFFINE_BWD/MASK/v1");
        update_affine_ctx(&mut hm, setup_transcript, mode, payload_len, cohort_id, tick_id);
        hm.update(&[j as u8]);
        b_masks[j].copy_from_slice(&hm.finalize().as_bytes()[..16]);
    }
    let stream_key =
        derive_affine_bwd_stream_key(k_bwd, setup_transcript, mode, payload_len, cohort_id, tick_id);
    let mut hd = blake3::Hasher::new_keyed(k_bwd);
    hd.update(b"DRGHOR03/AFFINE_BWD/DUMMY_SLOT/v1");
    update_affine_ctx(&mut hd, setup_transcript, mode, payload_len, cohort_id, tick_id);
    let mut dummy_slot = vec![0u8; mode.slot_len()];
    hd.finalize_xof().fill(&mut dummy_slot);
    AffineBwdHopKeys {
        h_keys,
        b_masks,
        stream_key,
        dummy_slot,
    }
}

/// Canonical 64-byte context + current-label prefix of `C_i` (four 16-byte aligned blocks).
#[inline]
fn affine_c_prefix(
    tick_id: u64,
    cohort_id: u32,
    mode: AffineSurbMode,
    payload_len: usize,
    current_label: &[u8],
) -> [u8; 64] {
    let mut prefix = [0u8; 64];
    // Block 0: explicit domain tag
    prefix[0..16].copy_from_slice(b"DRGHOR03/AFFINE!");
    // Block 1: tick_id || cohort_id || dir(1) || mode || 0u16
    prefix[16..24].copy_from_slice(&tick_id.to_le_bytes());
    prefix[24..28].copy_from_slice(&cohort_id.to_le_bytes());
    prefix[28] = 1;
    prefix[29] = mode as u8;
    // Block 2: explicit payload_len || tail_len
    prefix[32..40].copy_from_slice(&(payload_len as u64).to_le_bytes());
    prefix[40..48].copy_from_slice(&((2 * mode.slot_len()) as u64).to_le_bytes());
    // Block 3: arriving current slot label (omitting current slot's own tags)
    prefix[48..64].copy_from_slice(current_label);
    prefix
}

/// Evaluate raw `POLYVAL(h_key, C_i)` over the canonical 16-byte-aligned layout
/// `prefix[64] || tail_slots[2 * slot_len] || payload[payload_len]`.
fn polyval_affine_c(
    h_key: &[u8; 16],
    tick_id: u64,
    cohort_id: u32,
    mode: AffineSurbMode,
    current_label: &[u8],
    tail_slots: &[u8],
    payload: &[u8],
) -> [u8; 16] {
    debug_assert_eq!(current_label.len(), COMPACT_LABEL_LEN);
    debug_assert_eq!(tail_slots.len(), 2 * mode.slot_len());
    debug_assert_eq!(tail_slots.len() % 16, 0);
    let prefix = affine_c_prefix(tick_id, cohort_id, mode, payload.len(), current_label);
    let mut hash = <Polyval as PolyvalKeyInit>::new(polyval::Key::from_slice(h_key));
    hash.update_padded(&prefix);
    hash.update_padded(tail_slots);
    hash.update_padded(payload);
    let tag = hash.finalize();
    let mut out = [0u8; 16];
    out.copy_from_slice(&tag);
    out
}

/// Evaluate raw `POLYVAL(h_key, E_i)` where `E_i` has the exact same length as `C_i` with
/// all-zero 64-byte context/label prefix, `e_tail` holding only live later tags, and `payload = X`.
fn polyval_affine_e(h_key: &[u8; 16], e_tail: &[u8], payload: &[u8]) -> [u8; 16] {
    debug_assert_eq!(e_tail.len() % 16, 0);
    const ZERO_PREFIX: [u8; 64] = [0u8; 64];
    let mut hash = <Polyval as PolyvalKeyInit>::new(polyval::Key::from_slice(h_key));
    hash.update_padded(&ZERO_PREFIX);
    hash.update_padded(e_tail);
    hash.update_padded(payload);
    let tag = hash.finalize();
    let mut out = [0u8; 16];
    out.copy_from_slice(&tag);
    out
}

fn affine_e2e_subkeys(
    reply_key: &[u8; 32],
    tick_id: u64,
    cohort_id: u32,
    mode: AffineSurbMode,
    reply_payload_len: usize,
    initial_labels: &[[u8; COMPACT_LABEL_LEN]; HOPS],
) -> (Zeroizing<[u8; 32]>, Zeroizing<[u8; 32]>) {
    let mut h_mac = blake3::Hasher::new_keyed(reply_key);
    h_mac.update(b"DRGHOR03/AFFINE_E2E_MAC/v1");
    h_mac.update(&tick_id.to_le_bytes());
    h_mac.update(&cohort_id.to_le_bytes());
    h_mac.update(&[mode as u8]);
    h_mac.update(&(reply_payload_len as u64).to_le_bytes());
    for lbl in initial_labels {
        h_mac.update(lbl);
    }
    let mut h_enc = blake3::Hasher::new_keyed(reply_key);
    h_enc.update(b"DRGHOR03/AFFINE_E2E_ENC/v1");
    h_enc.update(&tick_id.to_le_bytes());
    h_enc.update(&cohort_id.to_le_bytes());
    h_enc.update(&[mode as u8]);
    h_enc.update(&(reply_payload_len as u64).to_le_bytes());
    for lbl in initial_labels {
        h_enc.update(lbl);
    }
    (
        Zeroizing::new(*h_mac.finalize().as_bytes()),
        Zeroizing::new(*h_enc.finalize().as_bytes()),
    )
}

/// Misuse-resistant 128-bit SIV-AEAD (`ct || siv_tag[16]`): derives a fresh per-message ChaCha20
/// key from the full 128-bit PRF `siv_tag = BLAKE3_keyed(k_mac, pt)[..16]` so crash-replayed
/// tickets encrypting distinct replies never reuse a keystream.
fn affine_e2e_seal_siv(
    reply_key: &[u8; 32],
    tick_id: u64,
    cohort_id: u32,
    mode: AffineSurbMode,
    reply_payload_len: usize,
    initial_labels: &[[u8; COMPACT_LABEL_LEN]; HOPS],
    plaintext: &[u8],
) -> Vec<u8> {
    let (k_mac, k_enc) =
        affine_e2e_subkeys(reply_key, tick_id, cohort_id, mode, reply_payload_len, initial_labels);
    let mut h = blake3::Hasher::new_keyed(&k_mac);
    h.update(b"DRGHOR03/AFFINE_E2E_SIV/v1");
    h.update(plaintext);
    let mut siv_tag = [0u8; SURB_E2E_TAG_LEN];
    siv_tag.copy_from_slice(&h.finalize().as_bytes()[..SURB_E2E_TAG_LEN]);

    let mut hk = blake3::Hasher::new_keyed(&k_enc);
    hk.update(b"DRGHOR03/AFFINE_E2E_MSGKEY/v1");
    hk.update(&siv_tag);
    let k_msg = Zeroizing::new(*hk.finalize().as_bytes());

    let mut out = Vec::with_capacity(plaintext.len() + SURB_E2E_TAG_LEN);
    out.extend_from_slice(plaintext);
    ChaCha20::new((&*k_msg).into(), (&[0u8; 12]).into()).apply_keystream(&mut out);
    out.extend_from_slice(&siv_tag);
    out
}

fn affine_e2e_open_siv(
    reply_key: &[u8; 32],
    tick_id: u64,
    cohort_id: u32,
    mode: AffineSurbMode,
    reply_payload_len: usize,
    initial_labels: &[[u8; COMPACT_LABEL_LEN]; HOPS],
    sealed: &[u8],
) -> Result<Vec<u8>, HornetError> {
    if sealed.len() != reply_payload_len || sealed.len() < SURB_E2E_TAG_LEN {
        return Err(HornetError::SurbReplyAuthFailed);
    }
    let (k_mac, k_enc) =
        affine_e2e_subkeys(reply_key, tick_id, cohort_id, mode, reply_payload_len, initial_labels);
    let split = sealed.len() - SURB_E2E_TAG_LEN;
    let siv_tag = &sealed[split..];

    let mut hk = blake3::Hasher::new_keyed(&k_enc);
    hk.update(b"DRGHOR03/AFFINE_E2E_MSGKEY/v1");
    hk.update(siv_tag);
    let k_msg = Zeroizing::new(*hk.finalize().as_bytes());

    let mut pt = Zeroizing::new(sealed[..split].to_vec());
    ChaCha20::new((&*k_msg).into(), (&[0u8; 12]).into()).apply_keystream(&mut pt);

    let mut h = blake3::Hasher::new_keyed(&k_mac);
    h.update(b"DRGHOR03/AFFINE_E2E_SIV/v1");
    h.update(&pt);
    let digest = h.finalize();
    let want_tag = &digest.as_bytes()[..SURB_E2E_TAG_LEN];
    if !tags_equal_ct(want_tag, siv_tag) {
        return Err(HornetError::SurbReplyAuthFailed);
    }
    let mut out = Vec::new();
    std::mem::swap(&mut out, &mut *pt);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zero_and_one_are_distinct_across_growth_and_tick_rollover() {
        let mut set = TickDedupSet::with_capacity(1);
        for order in [[0u128, 1], [1, 0]] {
            for key in order.into_iter().chain(2..100) {
                let token = key.to_le_bytes();
                assert!(!set.contains(&token));
                assert!(set.insert(&token));
            }
            for key in 0u128..100 {
                assert!(set.contains(&key.to_le_bytes()));
                assert!(!set.insert(&key.to_le_bytes()));
            }
            assert_eq!(set.len_in_tick(), 100);
            set.reset_tick();
            assert_eq!(set.len_in_tick(), 0);
        }
    }
    use crate::stamps::{PqStampMint, StampMsg, StampTier, TierMintKeys};

    #[test]
    fn three_hop_pq_forward_backward_surb_and_epoch_forward_secrecy() {
        let mut relays = [RelayNode::new(1), RelayNode::new(2), RelayNode::new(3)];
        let worker_id = 999u32;
        let ids = [relays[0].id, relays[1].id, relays[2].id];
        let pks0 = [
            relays[0].onion_pk.clone(),
            relays[1].onion_pk.clone(),
            relays[2].onion_pk.clone(),
        ];
        let pending0 = ClientCircuit::build_pq_setup(ids, &pks0, worker_id, 42, 0, 1024, None).unwrap();
        let recorded_cap0 = pending0.capsules[0].clone();
        let recorded_meta0 = pending0.enc_metas[0].clone();
        let mut replies = [[0u8; SETUP_REPLY_SEALED_LEN]; HOPS];
        for i in 0..HOPS {
            replies[i] = relays[i]
                .process_pq_setup(&pending0.capsules[i], &pending0.enc_metas[i])
                .unwrap()
                .encrypted_reply;
        }
        let circuit = pending0.finalize(&replies).unwrap();

        let msg: Vec<u8> = (0..4096).map(|i| ((i * 37) % 251) as u8).collect();
        let mut pkt = circuit.build_forward(10, &msg);
        let iv0 = pkt.iv;
        let mut seen = [
            TickDedupSet::with_capacity(64),
            TickDedupSet::with_capacity(64),
            TickDedupSet::with_capacity(64),
        ];

        assert_eq!(relays[0].process_forward_in_place(&mut pkt, &mut seen[0]).unwrap(), 2);
        let iv1 = pkt.iv;
        assert_ne!(iv0, iv1);
        assert_eq!(relays[1].process_forward_in_place(&mut pkt, &mut seen[1]).unwrap(), 3);
        let iv2 = pkt.iv;
        assert_ne!(iv1, iv2);
        assert_eq!(relays[2].process_forward_in_place(&mut pkt, &mut seen[2]).unwrap(), worker_id);
        assert_eq!(pkt.payload, msg);

        // Rotate epoch keys (SV + ML-KEM-768 + Decaf448): existing circuit works during 1-epoch grace,
        // while recorded epoch-0 setup capsule can no longer decrypt against rotated current epoch keys!
        for r in &mut relays {
            r.rotate_sv();
        }
        assert_ne!(relays[0].onion_pk.mlkem768_ek, pks0[0].mlkem768_ek);
        assert_eq!(relays[0].descriptor.mlkem768_ek_hash, relays[0].onion_pk.ek_hash());
        assert_eq!(
            relays[0].process_pq_setup(&recorded_cap0, &recorded_meta0).err(),
            Some(HornetError::SetupMetaAuthFailed)
        );

        let mut pkt_grace = circuit.build_forward(11, &msg);
        for (i, r) in relays.iter().enumerate() {
            seen[i].reset_tick();
            r.process_forward_in_place(&mut pkt_grace, &mut seen[i]).unwrap();
        }
        assert_eq!(pkt_grace.payload, msg);

        // A second rotation evicts & zeroizes epoch-0 SV + ML-KEM-768 + Decaf448 completely.
        relays[0].rotate_sv();
        let mut pkt_old = circuit.build_forward(12, &msg);
        seen[0].reset_tick();
        assert_eq!(
            relays[0].process_forward_in_place(&mut pkt_old, &mut seen[0]),
            Err(HornetError::FsAuthFailed)
        );
    }

    #[test]
    fn active_tagging_tamper_rejected_without_burning_slot_and_flood_rejected() {
        let relays = [RelayNode::new(1), RelayNode::new(2), RelayNode::new(3)];
        let circuit = ClientCircuit::setup(&relays, 999, 7, 10, 50).unwrap();
        let msg = vec![0x55u8; 4096];

        let mut tagged = circuit.build_forward(15, &msg);
        let mut seen = [
            TickDedupSet::with_capacity(32),
            TickDedupSet::with_capacity(32),
            TickDedupSet::with_capacity(32),
        ];
        relays[0].process_forward_in_place(&mut tagged, &mut seen[0]).unwrap();
        tagged.payload[1337] ^= 0x01;
        assert_eq!(
            relays[1].process_forward_in_place(&mut tagged, &mut seen[1]),
            Err(HornetError::ActiveTaggingRejected)
        );
        assert_eq!(seen[1].len_in_tick(), 0);

        let mut flag_flip = circuit.build_forward(15, &msg);
        flag_flip.ahdr[FS_WIRE_LEN + 16] ^= 0x80;
        let mut seen_f = TickDedupSet::with_capacity(32);
        assert_eq!(
            relays[0].process_forward_in_place(&mut flag_flip, &mut seen_f),
            Err(HornetError::ActiveTaggingRejected)
        );

        let mut honest = circuit.build_forward(15, &msg);
        let mut seen_r0_fresh = TickDedupSet::with_capacity(32);
        relays[0].process_forward_in_place(&mut honest, &mut seen_r0_fresh).unwrap();
        relays[1].process_forward_in_place(&mut honest, &mut seen[1]).unwrap();
        relays[2].process_forward_in_place(&mut honest, &mut seen[2]).unwrap();
        assert_eq!(honest.payload, msg);

        let mut flood = circuit.build_forward(15, &msg);
        assert_eq!(
            relays[0].process_forward_in_place(&mut flood, &mut seen_r0_fresh),
            Err(HornetError::DuplicateSlotInTick)
        );

        let mut early = circuit.build_forward(9, &msg);
        let mut s_e = TickDedupSet::with_capacity(16);
        assert!(matches!(
            relays[0].process_forward_in_place(&mut early, &mut s_e),
            Err(HornetError::TickOutOfRange { .. })
        ));
        let mut expired = circuit.build_forward(50, &msg);
        assert!(matches!(
            relays[0].process_forward_in_place(&mut expired, &mut s_e),
            Err(HornetError::TickOutOfRange { .. })
        ));
    }

    #[test]
    fn surb_envelope_end_to_end_reply_and_tamper_rejection() {
        let relays = [RelayNode::new(10), RelayNode::new(20), RelayNode::new(30)];
        let circuit = ClientCircuit::setup(&relays, 999, 3, 0, 100).unwrap();
        let reply_plain = b"private dead-drop slot payload".to_vec();
        let (surb, state) = circuit.build_surb_envelope(
            12,
            reply_plain.len() + SURB_E2E_TAG_LEN,
        );
        let surb_rt = SurbEnvelope::from_bytes(&surb.to_bytes()).unwrap();
        assert_eq!(surb_rt.to_bytes().len(), SURB_ENVELOPE_LEN);

        let mut bwd = surb_rt.seal_reply(12, 3, &reply_plain);
        assert_eq!(relays[2].process_backward_in_place(&mut bwd).unwrap(), 20);
        assert_eq!(relays[1].process_backward_in_place(&mut bwd).unwrap(), 10);
        assert_eq!(relays[0].process_backward_in_place(&mut bwd).unwrap(), 0);

        let got = circuit.open_surb_reply(&state, &bwd).unwrap();
        assert_eq!(got, reply_plain);

        let mut bad_bwd = bwd;
        bad_bwd.payload[0] ^= 0x01;
        assert_eq!(
            circuit.open_surb_reply(&state, &bad_bwd),
            Err(HornetError::SurbReplyAuthFailed)
        );
    }

    #[test]
    fn pq_setup_rejects_malformed_envelopes_before_kem_work() {
        let relay = RelayNode::new(4);
        let mint = PqStampMint::keygen_from_seed([0x31u8; 32]);
        let mut verifier = RelayStampVerifier::new(
            4,
            1,
            TierMintKeys::single(StampTier::ConveyorEpochPass, mint.public_key().clone()),
            64,
            1024,
        );
        let bad_capsule = SetupCapsule {
            mlkem_ct: [0xeeu8; MLKEM_CT_LEN],
            ephem_dh: [0xffu8; DECAF448_LEN],
        };
        for len in [
            0usize,
            27,
            12 + SETUP_META_LEN + 15,
            12 + SETUP_META_LEN + 17,
            12 + SETUP_META_LEN + MAX_EPOCH_PASS_WIRE_BYTES + 17,
        ] {
            assert_eq!(
                relay.process_pq_setup(&bad_capsule, &vec![0u8; len]).err(),
                Some(HornetError::SetupMetaTruncated),
                "len {len}"
            );
        }
        let no_pass = vec![0u8; 12 + SETUP_META_LEN + 16];
        assert_eq!(
            relay
                .process_pq_setup_with_pass(&bad_capsule, &no_pass, &mut verifier)
                .err(),
            Some(HornetError::MissingEpochPass)
        );
        let with_pass = vec![0u8; 12 + SETUP_META_LEN + MIN_EPOCH_PASS_WIRE_BYTES + 16];
        assert_eq!(
            relay
                .process_pq_setup_with_pass(&bad_capsule, &with_pass, &mut verifier)
                .err(),
            Some(HornetError::InvalidAlphaPoint)
        );
    }

    #[test]
    fn pq_setup_enforces_mode_a_epoch_passes() {
        let mint = PqStampMint::keygen_from_seed([0x99u8; 32]);
        let pk = mint.public_key().clone();
        let pass_keys = TierMintKeys::single(StampTier::ConveyorEpochPassMedium, pk);
        let relays = [RelayNode::new(1), RelayNode::new(2), RelayNode::new(3)];
        let mut v0 = RelayStampVerifier::new(1, 50, pass_keys.clone(), 64, 1024);
        let mut v1 = RelayStampVerifier::new(2, 50, pass_keys.clone(), 64, 1024);
        let mut v2 = RelayStampVerifier::new(3, 50, pass_keys, 64, 1024);

        let mk_pass = |rid: u32| {
            mint.issue_epoch_pass(&StampMsg::random(
                50,
                rid,
                StampTier::ConveyorEpochPassMedium,
            ))
            .unwrap()
        };
        let passes = [mk_pass(1), mk_pass(2), mk_pass(3)];

        assert!(matches!(
            ClientCircuit::setup_with_epoch_passes(
                &relays,
                &mut [&mut v0, &mut v1, &mut v2],
                &passes,
                999,
                1,
                0,
                513,
            ),
            Err(HornetError::Stamp(StampError::TickCapExceeded {
                requested: 513,
                authorized: 512
            }))
        ));
        assert_eq!((v0.spent_count(), v1.spent_count(), v2.spent_count()), (0, 0, 0));

        let circuit = ClientCircuit::setup_with_epoch_passes(
            &relays,
            &mut [&mut v0, &mut v1, &mut v2],
            &passes,
            999,
            1,
            0,
            512,
        )
        .unwrap();
        assert_eq!((v0.spent_count(), v1.spent_count(), v2.spent_count()), (1, 1, 1));
        assert_eq!((circuit.t_start, circuit.t_end), (0, 512));

        assert_eq!(
            ClientCircuit::setup_with_epoch_passes(
                &relays,
                &mut [&mut v0, &mut v1, &mut v2],
                &passes,
                999,
                1,
                0,
                512,
            )
            .err(),
            Some(HornetError::Stamp(StampError::DoubleSpend))
        );
    }

    #[test]
    fn pq_setup_bounds_t_start_within_current_tick_lead_window() {
        let mint = PqStampMint::keygen_from_seed([0x9Au8; 32]);
        let pk = mint.public_key().clone();
        let pass_keys = TierMintKeys::single(StampTier::ConveyorEpochPassShort, pk);
        let relays = [
            RelayNode::new(1).with_setup_tick_bounds(100, 16),
            RelayNode::new(2).with_setup_tick_bounds(100, 16),
            RelayNode::new(3).with_setup_tick_bounds(100, 16),
        ];
        let mut v0 = RelayStampVerifier::new(1, 50, pass_keys.clone(), 64, 1024);
        let mut v1 = RelayStampVerifier::new(2, 50, pass_keys.clone(), 64, 1024);
        let mut v2 = RelayStampVerifier::new(3, 50, pass_keys, 64, 1024);
        let passes = [
            mint.issue_epoch_pass(&StampMsg::random(50, 1, StampTier::ConveyorEpochPassShort))
                .unwrap(),
            mint.issue_epoch_pass(&StampMsg::random(50, 2, StampTier::ConveyorEpochPassShort))
                .unwrap(),
            mint.issue_epoch_pass(&StampMsg::random(50, 3, StampTier::ConveyorEpochPassShort))
                .unwrap(),
        ];

        assert_eq!(
            ClientCircuit::setup_with_epoch_passes(
                &relays,
                &mut [&mut v0, &mut v1, &mut v2],
                &passes,
                999,
                1,
                99,
                130,
            )
            .err(),
            Some(HornetError::StartTickOutOfBounds {
                t_start: 99,
                current_tick: 100,
                max_epoch_lead: 16,
            })
        );
        assert_eq!(
            ClientCircuit::setup_with_epoch_passes(
                &relays,
                &mut [&mut v0, &mut v1, &mut v2],
                &passes,
                999,
                1,
                117,
                150,
            )
            .err(),
            Some(HornetError::StartTickOutOfBounds {
                t_start: 117,
                current_tick: 100,
                max_epoch_lead: 16,
            })
        );
        assert_eq!((v0.spent_count(), v1.spent_count(), v2.spent_count()), (0, 0, 0));

        let circuit = ClientCircuit::setup_with_epoch_passes(
            &relays,
            &mut [&mut v0, &mut v1, &mut v2],
            &passes,
            999,
            1,
            116,
            180,
        )
        .unwrap();
        assert_eq!((circuit.t_start, circuit.t_end), (116, 180));
        assert_eq!((v0.spent_count(), v1.spent_count(), v2.spent_count()), (1, 1, 1));
    }

    #[test]
    fn backward_header_tag_is_rejected_at_next_relay() {
        const S: usize = BWD_SLOT_LEN;
        const FLAGS: usize = BWD_FLAGS_AT;
        let relays = [RelayNode::new(51), RelayNode::new(52), RelayNode::new(53)];
        let circuit = ClientCircuit::setup(&relays, 9, 12, 0, 100).unwrap();

        let (surb, state) = circuit.build_surb_envelope(40, b"honest".len() + SURB_E2E_TAG_LEN);
        let mut bwd = surb.seal_reply(40, 12, b"honest");
        relays[2].process_backward_in_place(&mut bwd).unwrap();
        relays[1].process_backward_in_place(&mut bwd).unwrap();
        assert_eq!(bwd.ahdr[FLAGS..S], [0u8; 4]);
        relays[0].process_backward_in_place(&mut bwd).unwrap();
        assert_eq!(circuit.open_surb_reply(&state, &bwd).unwrap(), b"honest".to_vec());

        for pos in [2 * S + FLAGS, 2 * S, S + FLAGS, S + 7, FLAGS] {
            let (surb, _) = circuit.build_surb_envelope(41, b"tagged".len() + SURB_E2E_TAG_LEN);
            let mut p = surb.seal_reply(41, 12, b"tagged");
            p.ahdr[pos] ^= 0x5a;
            assert_eq!(
                relays[2].process_backward_in_place(&mut p),
                Err(HornetError::ActiveTaggingRejected),
                "tag at header byte {pos} must die at R_3"
            );
        }

        let (surb, _) = circuit.build_surb_envelope(42, b"r3-tag".len() + SURB_E2E_TAG_LEN);
        let mut p = surb.seal_reply(42, 12, b"r3-tag");
        relays[2].process_backward_in_place(&mut p).unwrap();
        p.ahdr[S + FLAGS] ^= 0x01;
        assert_eq!(
            relays[1].process_backward_in_place(&mut p),
            Err(HornetError::ActiveTaggingRejected)
        );

        let (surb, _) = circuit.build_surb_envelope(43, b"moved".len() + SURB_E2E_TAG_LEN);
        let mut p = surb.seal_reply(43, 12, b"moved");
        let delta = (43u64 ^ 44u64).to_le_bytes();
        p.tick_id = 44;
        for i in 0..8 {
            p.iv[i] ^= delta[i];
        }
        assert!(matches!(
            relays[2].process_backward_in_place(&mut p),
            Err(HornetError::FsAuthFailed | HornetError::ActiveTaggingRejected)
        ));

        let mut seen = TickDedupSet::with_capacity(8);
        let (surb, state) = circuit.build_surb_envelope(
            45,
            b"after-tag".len() + SURB_E2E_TAG_LEN,
        );
        let honest = surb.seal_reply(45, 12, b"after-tag");
        let mut tagged = honest.clone();
        tagged.ahdr[2 * S + FLAGS] ^= 0x80;
        assert_eq!(
            relays[2].process_backward_in_place_dedup(&mut tagged, &mut seen),
            Err(HornetError::ActiveTaggingRejected)
        );
        let mut ok = honest;
        relays[2].process_backward_in_place_dedup(&mut ok, &mut seen).unwrap();
        relays[1].process_backward_in_place(&mut ok).unwrap();
        relays[0].process_backward_in_place(&mut ok).unwrap();
        assert_eq!(circuit.open_surb_reply(&state, &ok).unwrap(), b"after-tag".to_vec());
    }

    #[test]
    fn backward_payload_bit_flip_is_dropped_at_r2_before_forwarding() {
        let relays = [RelayNode::new(10), RelayNode::new(20), RelayNode::new(30)];
        let circuit = ClientCircuit::setup(&relays, 999, 12, 0, 100).unwrap();
        let plain = b"one-bit backward authentication control";
        let (surb, state) = circuit.build_surb_envelope(
            9,
            plain.len() + SURB_E2E_TAG_LEN,
        );
        let mut honest = surb.seal_reply(9, 12, plain);
        relays[2].process_backward_in_place(&mut honest).unwrap();

        let mut tagged = honest.clone();
        tagged.payload[0] ^= 1;
        let before_r2 = tagged.clone();
        let mut seen_r2 = TickDedupSet::with_capacity(8);
        assert_eq!(
            relays[1].process_backward_in_place_dedup(&mut tagged, &mut seen_r2),
            Err(HornetError::ActiveTaggingRejected)
        );
        assert_eq!(tagged, before_r2, "R2 must reject before mutating the packet");

        // The failed forgery neither burned the circuit's dedup slot nor damaged the honest reply.
        relays[1]
            .process_backward_in_place_dedup(&mut honest, &mut seen_r2)
            .unwrap();
        relays[0].process_backward_in_place(&mut honest).unwrap();
        assert_eq!(circuit.open_surb_reply(&state, &honest).unwrap(), plain);
    }

    #[test]
    fn backward_surb_replay_rejected_within_tick_and_allowed_next_tick() {
        let relays = [RelayNode::new(10), RelayNode::new(20), RelayNode::new(30)];
        let circuit = ClientCircuit::setup(&relays, 777, 12, 100, 200).unwrap();
        let (surb_100, state_100) = circuit.build_surb_envelope(100, b"reply-100".len() + SURB_E2E_TAG_LEN);
        let bwd = surb_100.try_seal_reply(100, 12, b"reply-100").unwrap();

        let mut seen_r3 = TickDedupSet::with_capacity(8);
        let mut seen_r2 = TickDedupSet::with_capacity(8);
        let mut seen_r1 = TickDedupSet::with_capacity(8);

        let mut first = bwd.clone();
        assert_eq!(relays[2].process_backward_in_place_dedup(&mut first, &mut seen_r3).unwrap(), 20);
        assert_eq!(relays[1].process_backward_in_place_dedup(&mut first, &mut seen_r2).unwrap(), 10);
        assert_eq!(relays[0].process_backward_in_place_dedup(&mut first, &mut seen_r1).unwrap(), 0);
        assert_eq!(circuit.open_surb_reply(&state_100, &first).unwrap(), b"reply-100");

        let mut replay = bwd;
        assert_eq!(
            relays[2].process_backward_in_place_dedup(&mut replay, &mut seen_r3),
            Err(HornetError::DuplicateSlotInTick)
        );

        seen_r3.reset_tick();
        let (surb_101, _state_101) = circuit.build_surb_envelope(101, b"reply-101".len() + SURB_E2E_TAG_LEN);
        let mut next = surb_101.try_seal_reply(101, 12, b"reply-101").unwrap();
        assert_eq!(relays[2].process_backward_in_place_dedup(&mut next, &mut seen_r3).unwrap(), 20);
    }

    #[test]
    fn pq_directory_setup_enforces_roles_mlkem_hash_signatures_and_asn_diversity() {
        use dregg_id::node::{DirectoryEntry, ROLE_DROPLET_STRIP};

        let relays = [RelayNode::new(101), RelayNode::new(102), RelayNode::new(103)];
        let entries: Vec<DirectoryEntry> = relays
            .iter()
            .map(|r| DirectoryEntry {
                descriptor: r.descriptor,
                bonded_dregg: 1_000,
                mlkem768_ek: Some(r.onion_pk.mlkem768_ek.to_vec()),
            })
            .collect();
        let dir = EpochDirectory::new(0, entries).unwrap();

        let circuit =
            ClientCircuit::setup_with_directory(&dir, &relays, 777, 9, 0, 128, [0x42u8; 32])
                .unwrap();
        assert_eq!(
            circuit.relay_operators,
            [relays[0].operator_id, relays[1].operator_id, relays[2].operator_id]
        );

        // Identity ephem_dh MUST be rejected.
        let dummy_meta = vec![0u8; 12 + SETUP_META_LEN + 16];
        let zero_cap = SetupCapsule {
            mlkem_ct: [0u8; MLKEM_CT_LEN],
            ephem_dh: [0u8; ALPHA_LEN],
        };
        assert_eq!(
            relays[0].process_pq_setup(&zero_cap, &dummy_meta).err(),
            Some(HornetError::InvalidAlphaPoint)
        );

        // Tampered onion PK signature or tampered mlkem768_ek MUST be rejected.
        let ids = [relays[0].id, relays[1].id, relays[2].id];
        let descs = [relays[0].descriptor, relays[1].descriptor, relays[2].descriptor];
        let pks = [
            relays[0].onion_pk.clone(),
            relays[1].onion_pk.clone(),
            relays[2].onion_pk.clone(),
        ];
        let mut bad_sigs = [
            relays[0].sign_onion_pk(),
            relays[1].sign_onion_pk(),
            relays[2].sign_onion_pk(),
        ];
        bad_sigs[1].0[0] ^= 0x01;
        assert_eq!(
            ClientCircuit::build_pq_setup_directory(
                &dir, ids, &descs, &pks, &bad_sigs, 777, 9, 0, 128, None,
            )
            .err(),
            Some(HornetError::InvalidRelayDescriptor)
        );
        let mut swapped_pks = pks.clone();
        swapped_pks[0].mlkem768_ek[0] ^= 0x01;
        let good_sigs = [
            relays[0].sign_onion_pk(),
            relays[1].sign_onion_pk(),
            relays[2].sign_onion_pk(),
        ];
        assert_eq!(
            ClientCircuit::build_pq_setup_directory(
                &dir, ids, &descs, &swapped_pks, &good_sigs, 777, 9, 0, 128, None,
            )
            .err(),
            Some(HornetError::InvalidRelayDescriptor)
        );

        // Two relays sharing the same ASN violate cohort diversity.
        let sk_dup = Ed448SigningKey::generate();
        let dup_domain = relays[0].descriptor.domain;
        let dup_relay = RelayNode::with_identity(
            104,
            &sk_dup,
            X448Secret::generate().public_key(),
            [0x77u8; 32],
            dup_domain,
            0,
        );
        let dir_dup = EpochDirectory::new(
            0,
            vec![
                DirectoryEntry { descriptor: relays[0].descriptor, bonded_dregg: 1_000, mlkem768_ek: None },
                DirectoryEntry { descriptor: dup_relay.descriptor, bonded_dregg: 1_000, mlkem768_ek: None },
                DirectoryEntry { descriptor: relays[2].descriptor, bonded_dregg: 1_000, mlkem768_ek: None },
            ],
        )
        .unwrap();
        let same_asn = [relays[0].clone(), dup_relay, relays[2].clone()];
        assert_eq!(
            ClientCircuit::setup_with_directory(&dir_dup, &same_asn, 777, 9, 0, 128, [0x42u8; 32])
                .err(),
            Some(HornetError::RelayDirectoryRejected)
        );

        // Missing ROLE_ONION_RELAY or mismatched mlkem768_ek_hash rejected by with_descriptor.
        let sk_wrong = Ed448SigningKey::generate();
        let kem_wrong = MlKem768DecapsKey::generate();
        let wrong_desc = NodeDescriptor::sign_descriptor(
            &sk_wrong,
            X448Secret::generate().public_key(),
            kem_wrong.encapsulation_key_hash(),
            [0x11u8; 32],
            ExecutionDomain::BareMetal { asn: 65000, operator_tag: [0x22u8; 16] },
            ROLE_DROPLET_STRIP,
            0,
        );
        assert_eq!(
            RelayNode::with_descriptor(
                200,
                &sk_wrong,
                wrong_desc,
                kem_wrong,
                Decaf448Scalar::random(&mut OsRng),
            )
            .err(),
            Some(HornetError::InvalidRelayDescriptor)
        );
    }

    #[test]
    fn per_tick_prf_dedup_tokens_and_ephemeral_mlkem768_fs_unlink_across_ticks_and_directions() {
        let relays = [RelayNode::new(11), RelayNode::new(12), RelayNode::new(13)];
        let circuit = ClientCircuit::setup(&relays, 999, 7, 10, 50).unwrap();
        let mut work = Vec::new();

        let mut p_t10 = circuit.build_forward(10, b"tick-10");
        let mut p_t11 = circuit.build_forward(11, b"tick-11");

        for hop in 0..HOPS {
            let fs10 = &p_t10.ahdr[..FS_WIRE_LEN];
            let fs11 = &p_t11.ahdr[..FS_WIRE_LEN];
            assert_ne!(&fs10[..FS_PREAUTH_TAG_LEN], &fs11[..FS_PREAUTH_TAG_LEN]);
            assert_ne!(
                &fs10[FS_PREAUTH_TAG_LEN..FS_PREAUTH_TAG_LEN + MLKEM_CT_LEN],
                &fs11[FS_PREAUTH_TAG_LEN..FS_PREAUTH_TAG_LEN + MLKEM_CT_LEN]
            );
            assert_ne!(
                &fs10[FS_PREAUTH_TAG_LEN + MLKEM_CT_LEN..],
                &fs11[FS_PREAUTH_TAG_LEN + MLKEM_CT_LEN..]
            );
            assert!(!fs10.windows(16).any(|w| w == &circuit.fs_fwd[hop][..16]));
            assert!(!fs11.windows(16).any(|w| w == &circuit.fs_fwd[hop][..16]));

            let (_, tok10) = relays[hop].process_forward_scratch_untracked(&mut p_t10, &mut work).unwrap();
            let (_, tok11) = relays[hop].process_forward_scratch_untracked(&mut p_t11, &mut work).unwrap();
            assert_ne!(tok10, tok11);
        }

        let (surb_a, _) = circuit.build_surb_envelope(10, 0);
        let (surb_b, _) = circuit.build_surb_envelope(11, 0);
        assert_ne!(
            &surb_a.ahdr_bwd[FS_PREAUTH_TAG_LEN..FS_PREAUTH_TAG_LEN + MLKEM_CT_LEN],
            &surb_b.ahdr_bwd[FS_PREAUTH_TAG_LEN..FS_PREAUTH_TAG_LEN + MLKEM_CT_LEN]
        );
        assert_ne!(&surb_a.ahdr_bwd[..FS_WIRE_LEN], &surb_b.ahdr_bwd[..FS_WIRE_LEN]);

        let mut rebound = circuit.build_forward(10, b"rebind");
        rebound.cohort_id = circuit.cohort_id + 1;
        assert_eq!(
            relays[0].process_forward_scratch_untracked(&mut rebound, &mut work),
            Err(HornetError::FsAuthFailed)
        );

        assert_ne!(circuit.keys_fwd, circuit.keys_bwd);
        assert_ne!(
            derive_tick_slot_token(&circuit.keys_fwd[2], 0, 10),
            derive_tick_slot_token(&circuit.keys_bwd[2], 1, 10)
        );
    }

    #[test]
    fn worker_e2e_forward_encryption_and_pq_session_kem() {
        let relays = [RelayNode::new(21), RelayNode::new(22), RelayNode::new(23)];
        let worker_kp = generate_worker_keypair();
        let (cap, client_key) = encapsulate_worker_session_key(&worker_kp.public, 999).unwrap();
        let worker_key = decapsulate_worker_session_key(&worker_kp, &cap, 999).unwrap();
        assert_eq!(client_key, worker_key);
        // Tampering either ML-KEM ciphertext OR Decaf448 point changes the derived session key.
        let mut bad_kem = cap.clone();
        bad_kem.mlkem_ct[0] ^= 0x01;
        assert_ne!(decapsulate_worker_session_key(&worker_kp, &bad_kem, 999).unwrap(), worker_key);
        let mut bad_dh = cap;
        bad_dh.ephem_dh[0] ^= 0x01;
        if let Ok(k2) = decapsulate_worker_session_key(&worker_kp, &bad_dh, 999) {
            assert_ne!(k2, worker_key);
        }

        let circuit = ClientCircuit::setup_with_worker_key(&relays, 999, 5, 0, 100, client_key).unwrap();
        let (surb, state) = circuit.build_surb_envelope(12, 0);
        let mut plaintext = surb.to_bytes().to_vec();
        plaintext.extend_from_slice(b"CONFIDENTIAL_PROMPT_SECRET_42");

        let mut pkt = circuit.build_forward_e2e(12, &plaintext).unwrap();
        let mut seen = [
            TickDedupSet::with_capacity(8),
            TickDedupSet::with_capacity(8),
            TickDedupSet::with_capacity(8),
        ];
        relays[0].process_forward_in_place(&mut pkt, &mut seen[0]).unwrap();
        relays[1].process_forward_in_place(&mut pkt, &mut seen[1]).unwrap();
        relays[2].process_forward_in_place(&mut pkt, &mut seen[2]).unwrap();

        assert_eq!(pkt.payload.len(), plaintext.len() + WORKER_E2E_OVERHEAD);
        assert!(!pkt.payload.windows(12).any(|w| w == b"CONFIDENTIAL"));
        assert!(!pkt.payload.windows(32).any(|w| w == state.reply_key.as_slice()));

        let opened = open_worker_payload(&worker_key, 12, 5, &pkt.payload).unwrap();
        assert_eq!(opened, plaintext);

        assert_eq!(
            open_worker_payload(&[0xB8u8; 32], 12, 5, &pkt.payload),
            Err(HornetError::WorkerPayloadAuthFailed)
        );
        assert_eq!(
            open_worker_payload(&worker_key, 13, 5, &pkt.payload),
            Err(HornetError::WorkerPayloadAuthFailed)
        );
        assert_eq!(
            open_worker_payload(&worker_key, 12, 6, &pkt.payload),
            Err(HornetError::WorkerPayloadAuthFailed)
        );
        assert_eq!(
            open_worker_payload(&[0u8; 32], 12, 5, &pkt.payload),
            Err(HornetError::WorkerPayloadAuthFailed)
        );
        let mut tampered = pkt.payload.clone();
        tampered[WORKER_E2E_NONCE_LEN] ^= 0x01;
        assert_eq!(
            open_worker_payload(&worker_key, 12, 5, &tampered),
            Err(HornetError::WorkerPayloadAuthFailed)
        );
    }

    #[test]
    fn anonymous_sealed_worker_payload_hides_plaintext_and_rejects_tamper_or_wrong_context() {
        let worker_kp = generate_worker_keypair();
        let other_kp = generate_worker_keypair();
        let msg = b"ANONYMOUS_DEAD_DROP_SECRET_AND_SURB_KEY";
        let sealed = seal_worker_payload_anonymous(&worker_kp.public, 7, 19, msg).unwrap();
        assert_eq!(sealed.len(), msg.len() + WORKER_SEALED_OVERHEAD);
        assert!(!sealed.windows(9).any(|w| w == b"ANONYMOUS"));
        assert_eq!(
            open_worker_payload_anonymous(&worker_kp, 7, 19, &sealed).unwrap(),
            msg
        );
        let bad_id_pk = WorkerPublicKey {
            mlkem768_ek: worker_kp.public.mlkem768_ek,
            decaf448_pk: Decaf448Point::IDENTITY,
        };
        assert_eq!(
            seal_worker_payload_anonymous(&bad_id_pk, 7, 19, msg),
            Err(HornetError::InvalidAlphaPoint)
        );
        assert_eq!(
            open_worker_payload_anonymous(&worker_kp, 8, 19, &sealed),
            Err(HornetError::WorkerPayloadAuthFailed)
        );
        assert_eq!(
            open_worker_payload_anonymous(&worker_kp, 7, 20, &sealed),
            Err(HornetError::WorkerPayloadAuthFailed)
        );
        assert_eq!(
            open_worker_payload_anonymous(&other_kp, 7, 19, &sealed),
            Err(HornetError::WorkerPayloadAuthFailed)
        );
        let mut flipped_ct = sealed.clone();
        flipped_ct[MLKEM_CT_LEN + DECAF448_LEN] ^= 0x01;
        assert_eq!(
            open_worker_payload_anonymous(&worker_kp, 7, 19, &flipped_ct),
            Err(HornetError::WorkerPayloadAuthFailed)
        );
        let mut flipped_kem = sealed;
        flipped_kem[0] ^= 0x01;
        assert_eq!(
            open_worker_payload_anonymous(&worker_kp, 7, 19, &flipped_kem),
            Err(HornetError::WorkerPayloadAuthFailed)
        );
    }

    #[test]
    fn fs_wire_preauth_cookie_gates_mlkem768_decaps_and_rotates_with_epoch_keys() {
        let mut relays = [RelayNode::new(71), RelayNode::new(72), RelayNode::new(73)];
        let circuit = ClientCircuit::setup(&relays, 999, 17, 0, 200).unwrap();
        let mut seen = [
            TickDedupSet::with_capacity(16),
            TickDedupSet::with_capacity(16),
            TickDedupSet::with_capacity(16),
        ];

        let valid_ct = mlkem768::encapsulate(&relays[0].onion_pk.mlkem768_ek).unwrap().0;
        let mut fwd_flood = ForwardPacket {
            tick_id: 10,
            cohort_id: 17,
            iv: [0u8; 12],
            ahdr: [0u8; FWD_AHDR_LEN],
            payload: vec![0xAAu8; 64],
        };
        let mut bwd_flood = BackwardPacket {
            tick_id: 10,
            cohort_id: 17,
            iv: [0u8; 12],
            ahdr: [0u8; BWD_AHDR_LEN],
            payload_tags: [[0u8; 16]; HOPS],
            payload: vec![0xBBu8; 64],
        };
        fwd_flood.ahdr[FS_PREAUTH_TAG_LEN..FS_PREAUTH_TAG_LEN + MLKEM_CT_LEN]
            .copy_from_slice(&valid_ct);
        bwd_flood.ahdr[FS_PREAUTH_TAG_LEN..FS_PREAUTH_TAG_LEN + MLKEM_CT_LEN]
            .copy_from_slice(&valid_ct);

        for i in 0..5_000u64 {
            fwd_flood.iv[..8].copy_from_slice(&i.to_le_bytes());
            fwd_flood.ahdr[..8].copy_from_slice(&i.wrapping_mul(0x9E37_79B9_7F4A_7C15).to_le_bytes());
            assert_eq!(
                relays[0].process_forward_in_place(&mut fwd_flood, &mut seen[0]),
                Err(HornetError::FsAuthFailed)
            );

            bwd_flood.iv[..8].copy_from_slice(&(i + 10_000).to_le_bytes());
            bwd_flood.ahdr[..8].copy_from_slice(&i.wrapping_mul(0xBF58_476D_1CE4_E5B9).to_le_bytes());
            assert_eq!(
                relays[0].process_backward_in_place(&mut bwd_flood),
                Err(HornetError::FsAuthFailed)
            );
        }

        assert_eq!(relays[0].fs_kem_decaps_ops(), 0);
        assert_eq!(relays[0].fs_preauth_rejected(), 10_000);

        let mut tampered_ct = circuit.build_forward(10, b"cookie-tamper");
        tampered_ct.ahdr[FS_PREAUTH_TAG_LEN] ^= 0x01;
        assert_eq!(
            relays[0].process_forward_in_place(&mut tampered_ct, &mut seen[0]),
            Err(HornetError::FsAuthFailed)
        );
        let mut tampered_iv = circuit.build_forward(10, b"cookie-tamper-iv");
        tampered_iv.iv[0] ^= 0x01;
        assert_eq!(
            relays[0].process_forward_in_place(&mut tampered_iv, &mut seen[0]),
            Err(HornetError::FsAuthFailed)
        );
        assert_eq!(relays[0].fs_kem_decaps_ops(), 0);
        assert_eq!(relays[0].fs_preauth_rejected(), 10_002);

        let mut valid_fwd = circuit.build_forward(10, b"pre-rot-fwd");
        for i in 0..HOPS {
            relays[i].process_forward_in_place(&mut valid_fwd, &mut seen[i]).unwrap();
        }
        assert_eq!(valid_fwd.payload, b"pre-rot-fwd");
        let (surb10, state10) = circuit.build_surb_envelope(10, b"pre-rot-bwd".len() + SURB_E2E_TAG_LEN);
        let mut valid_bwd = surb10.seal_reply(10, 17, b"pre-rot-bwd");
        for i in (0..HOPS).rev() {
            relays[i].process_backward_in_place(&mut valid_bwd).unwrap();
        }
        assert_eq!(circuit.open_surb_reply(&state10, &valid_bwd).unwrap(), b"pre-rot-bwd");
        assert_eq!(relays[0].fs_kem_decaps_ops(), 2);
        assert_eq!(relays[0].fs_preauth_rejected(), 10_002);

        // 1 rotation: rollover grace keeps existing circuit working with prev epoch ML-KEM-768 key!
        for r in &mut relays {
            r.rotate_sv();
        }
        for s in &mut seen {
            s.reset_tick();
        }
        let mut grace_fwd = circuit.build_forward(11, b"grace-fwd");
        for i in 0..HOPS {
            relays[i].process_forward_in_place(&mut grace_fwd, &mut seen[i]).unwrap();
        }
        assert_eq!(grace_fwd.payload, b"grace-fwd");
        let (surb11, state11) = circuit.build_surb_envelope(11, b"grace-bwd".len() + SURB_E2E_TAG_LEN);
        let mut grace_bwd = surb11.seal_reply(11, 17, b"grace-bwd");
        for i in (0..HOPS).rev() {
            relays[i].process_backward_in_place(&mut grace_bwd).unwrap();
        }
        assert_eq!(circuit.open_surb_reply(&state11, &grace_bwd).unwrap(), b"grace-bwd");
        assert_eq!(relays[0].fs_kem_decaps_ops(), 4);
        assert_eq!(relays[0].fs_preauth_rejected(), 10_002);

        // 2nd rotation: old cookie + ML-KEM-768 key evicted -> rejected before KEM work!
        relays[0].rotate_sv();
        seen[0].reset_tick();
        let mut expired_fwd = circuit.build_forward(12, b"expired-fwd");
        assert_eq!(
            relays[0].process_forward_in_place(&mut expired_fwd, &mut seen[0]),
            Err(HornetError::FsAuthFailed)
        );
        let (surb12, _) = circuit.build_surb_envelope(12, b"expired-bwd".len() + SURB_E2E_TAG_LEN);
        let mut expired_bwd = surb12.seal_reply(12, 17, b"expired-bwd");
        relays[2].process_backward_in_place(&mut expired_bwd).unwrap();
        relays[1].process_backward_in_place(&mut expired_bwd).unwrap();
        assert_eq!(
            relays[0].process_backward_in_place(&mut expired_bwd),
            Err(HornetError::FsAuthFailed)
        );
        assert_eq!(relays[0].fs_kem_decaps_ops(), 4);
        assert_eq!(relays[0].fs_preauth_rejected(), 10_004);

        let fresh_circuit = ClientCircuit::setup(&relays, 999, 17, 12, 200).unwrap();
        let mut fresh_fwd = fresh_circuit.build_forward(12, b"fresh-after-rot");
        for i in 0..HOPS {
            seen[i].reset_tick();
            relays[i].process_forward_in_place(&mut fresh_fwd, &mut seen[i]).unwrap();
        }
        assert_eq!(fresh_fwd.payload, b"fresh-after-rot");
        assert_eq!(relays[0].fs_kem_decaps_ops(), 5);
    }

    #[test]
    fn relay_live_tick_advances_from_clock_and_authenticated_packets_only() {
        let relays = [RelayNode::new(81), RelayNode::new(82), RelayNode::new(83)];
        let r0_clone = relays[0].clone();
        let circuit = ClientCircuit::setup(&relays, 999, 7, 0, 200).unwrap();
        assert_eq!(relays[0].current_tick(), 0);
        assert_eq!(r0_clone.current_tick(), 0);

        let mut seen = [
            TickDedupSet::with_capacity(8),
            TickDedupSet::with_capacity(8),
            TickDedupSet::with_capacity(8),
        ];

        let mut tampered = circuit.build_forward(50, b"tampered");
        tampered.payload[0] ^= 0x01;
        assert_eq!(
            relays[0].process_forward_in_place(&mut tampered, &mut seen[0]),
            Err(HornetError::ActiveTaggingRejected)
        );
        assert_eq!(relays[0].current_tick(), 0);

        let mut fwd40 = circuit.build_forward(40, b"fwd-40");
        for i in 0..HOPS {
            relays[i].process_forward_in_place(&mut fwd40, &mut seen[i]).unwrap();
            assert_eq!(relays[i].current_tick(), 40);
        }
        assert_eq!(r0_clone.current_tick(), 40);

        let (surb45, state45) = circuit.build_surb_envelope(45, b"bwd-45".len() + SURB_E2E_TAG_LEN);
        let mut bwd45 = surb45.seal_reply(45, 7, b"bwd-45");
        for i in (0..HOPS).rev() {
            relays[i].process_backward_in_place(&mut bwd45).unwrap();
            assert_eq!(relays[i].current_tick(), 45);
        }
        assert_eq!(circuit.open_surb_reply(&state45, &bwd45).unwrap(), b"bwd-45");

        assert_eq!(
            ClientCircuit::setup(&relays, 999, 7, 44, 100).err(),
            Some(HornetError::StartTickOutOfBounds {
                t_start: 44,
                current_tick: 45,
                max_epoch_lead: DEFAULT_MAX_EPOCH_LEAD,
            })
        );
        assert!(ClientCircuit::setup(&relays, 999, 7, 45, 100).is_ok());

        let clk = Arc::new(AtomicU64::new(20));
        let clocked: [RelayNode; HOPS] = std::array::from_fn(|i| {
            let c = clk.clone();
            RelayNode::new(91 + i as u32).with_tick_clock(move || c.load(Ordering::Acquire))
        });
        assert_eq!(clocked[0].current_tick(), 20);
        let c_clk = ClientCircuit::setup(&clocked, 999, 9, 20, 200).unwrap();

        let mut early21 = c_clk.build_forward(21, b"early-21");
        let mut s_clk = [
            TickDedupSet::with_capacity(8),
            TickDedupSet::with_capacity(8),
            TickDedupSet::with_capacity(8),
        ];
        for i in 0..HOPS {
            clocked[i].process_forward_in_place(&mut early21, &mut s_clk[i]).unwrap();
            assert_eq!(clocked[i].current_tick(), 20);
        }

        clk.store(30, Ordering::Release);
        assert_eq!(clocked[0].current_tick(), 30);
        assert_eq!(
            ClientCircuit::setup(&clocked, 999, 9, 29, 100).err(),
            Some(HornetError::StartTickOutOfBounds {
                t_start: 29,
                current_tick: 30,
                max_epoch_lead: DEFAULT_MAX_EPOCH_LEAD,
            })
        );
        assert!(ClientCircuit::setup(&clocked, 999, 9, 30, 100).is_ok());
    }

    #[test]
    fn preauth_cookie_is_per_circuit_budgeted_per_tick_and_revoked_after_strikes() {
        let relays = [RelayNode::new(81), RelayNode::new(82), RelayNode::new(83)];
        let victim = ClientCircuit::setup(&relays, 999, 17, 0, 200).unwrap();
        let attacker = ClientCircuit::setup(&relays, 999, 17, 0, 200).unwrap();
        assert_eq!(relays[0].preauth_circuits(), 2);
        let cookie = attacker.preauth_keys()[0];
        assert_ne!(cookie, victim.preauth_keys()[0], "one setup never yields another circuit's cookie");

        // Garbage ML-KEM ciphertext behind a valid pre-screen field for the attacker's own circuit.
        let garbage = |tick: u64, iv: [u8; 12]| {
            let mut pkt = ForwardPacket { tick_id: tick, cohort_id: 17, iv, ahdr: [0u8; FWD_AHDR_LEN], payload: vec![0u8; 64] };
            OsRng.fill_bytes(&mut pkt.ahdr[FS_PREAUTH_TAG_LEN..FS_WIRE_LEN]);
            let mac = fs_wire_preauth_tag(&cookie, 0, tick, 17, &pkt.iv, &pkt.ahdr[FS_PREAUTH_TAG_LEN..FS_WIRE_LEN]);
            pkt.ahdr[..PREAUTH_ID_LEN].copy_from_slice(&preauth_circuit_id(&cookie, 0, tick));
            pkt.ahdr[PREAUTH_ID_LEN..FS_PREAUTH_TAG_LEN].copy_from_slice(&mac);
            pkt
        };
        let mut seen = TickDedupSet::with_capacity(16);
        // The attacker's cookie cannot name the victim's circuit: wrong id, refused before any KEM.
        let mut forged = garbage(10, [1u8; 12]);
        forged.ahdr[..PREAUTH_ID_LEN].copy_from_slice(&preauth_circuit_id(&victim.preauth_keys()[0], 0, 10));
        assert_eq!(relays[0].process_forward_in_place(&mut forged, &mut seen), Err(HornetError::FsAuthFailed));
        assert_eq!(relays[0].fs_kem_decaps_ops(), 0);

        // Each garbage packet costs one decapsulation and one strike; the fourth revokes the cookie.
        for i in 0..PREAUTH_MAX_STRIKES {
            let mut pkt = garbage(10 + u64::from(i), [i + 2; 12]);
            assert_eq!(relays[0].process_forward_in_place(&mut pkt, &mut seen), Err(HornetError::FsAuthFailed));
        }
        assert_eq!(relays[0].fs_kem_decaps_ops(), u64::from(PREAUTH_MAX_STRIKES));
        assert_eq!(relays[0].preauth_circuits(), 1);
        let mut after = garbage(20, [9u8; 12]);
        assert_eq!(relays[0].process_forward_in_place(&mut after, &mut seen), Err(HornetError::FsAuthFailed));
        assert_eq!(relays[0].fs_kem_decaps_ops(), u64::from(PREAUTH_MAX_STRIKES), "revoked: no more KEM work");

        // The victim's circuit is untouched, and its own budget caps decapsulations per tick.
        let mut honest = victim.build_forward(30, b"still-served");
        relays[0].process_forward_in_place(&mut honest, &mut TickDedupSet::with_capacity(16)).unwrap();
        let before = relays[0].fs_kem_decaps_ops();
        let mut seen30 = TickDedupSet::with_capacity(16);
        let mut spent = 1u64;
        for _ in 0..2 * PREAUTH_MAX_DECAPS_PER_TICK {
            let mut again = victim.build_forward(30, b"flood");
            let _ = relays[0].process_forward_in_place(&mut again, &mut seen30);
            spent += 1;
        }
        assert!(spent > u64::from(PREAUTH_MAX_DECAPS_PER_TICK));
        assert_eq!(
            relays[0].fs_kem_decaps_ops() - before,
            u64::from(PREAUTH_MAX_DECAPS_PER_TICK) - 1,
            "decapsulations per circuit per tick are capped"
        );
        // A new tick restores the budget.
        let mut next = victim.build_forward(31, b"next-tick");
        relays[0].process_forward_in_place(&mut next, &mut TickDedupSet::with_capacity(16)).unwrap();
    }

    /// Every index entry is listed by the circuit it names, every listed key is indexed for an
    /// indexed tick (ids do not collide here), and each circuit lists both directions of each tick.
    fn assert_preauth_index_consistent(table: &PreauthTable) {
        for (key, tag) in &table.index {
            let c = table.circuits.get(tag).expect("index names a dropped circuit");
            assert!(c.keys.contains(key), "index entry missing from its circuit's keys");
            assert!(table.indexed_ticks.contains(&key.1), "index entry for an unindexed tick");
        }
        let listed: usize = table.circuits.values().map(|c| c.keys.len()).sum();
        assert_eq!(listed, table.index.len());
        assert_eq!(table.by_last_use.len(), table.circuits.len());
        for (tag, c) in &table.circuits {
            assert!(table.by_last_use.contains(&(c.last_use, *tag)), "circuit missing from the use order");
        }
        for c in table.circuits.values() {
            assert_eq!(c.keys.len(), 2 * table.indexed_ticks.len());
            assert_eq!(c.label_keys.len(), 2 * table.indexed_ticks.len());
        }
        let mut label_refs = 0usize;
        for (lkey, slot) in &table.label_index {
            assert!(table.indexed_ticks.contains(&lkey.1), "label index entry for an unindexed tick");
            match slot {
                LabelSlot::Unique(tag) => {
                    let c = table.circuits.get(tag).expect("label index names a dropped circuit");
                    assert!(c.label_keys.contains(lkey));
                    label_refs += 1;
                }
                LabelSlot::Ambiguous(tags) => {
                    assert!(tags.len() >= 2);
                    for tag in tags {
                        let c = table.circuits.get(tag).expect("ambiguous slot names a dropped circuit");
                        assert!(c.label_keys.contains(lkey));
                        label_refs += 1;
                    }
                }
            }
        }
        let listed_labels: usize = table.circuits.values().map(|c| c.label_keys.len()).sum();
        assert_eq!(listed_labels, label_refs);
    }

    fn preauth_cookie(i: u32) -> ([u8; 16], [u8; 32]) {
        let mut tag = [0u8; 16];
        tag[..4].copy_from_slice(&i.to_le_bytes());
        (tag, *blake3::hash(&tag).as_bytes())
    }

    /// Register `n` circuits with 4 ticks indexed, then rotate twice so every one expires.
    fn preauth_teardown_visits(n: u32) -> u64 {
        let mut table = PreauthTable::new(PREAUTH_TABLE_CAP);
        for tick in 0..PREAUTH_MAX_INDEXED_TICKS as u64 {
            table.ensure_indexed(tick, 1, true);
        }
        for i in 0..n {
            let (tag, cookie) = preauth_cookie(i);
            table.register(tag, cookie, 1, 1).unwrap();
        }
        assert_eq!(table.index.len(), n as usize * 2 * PREAUTH_MAX_INDEXED_TICKS);
        table.teardown_visits = 0;
        table.rotate();
        table.rotate();
        assert!(table.circuits.is_empty() && table.index.is_empty());
        table.teardown_visits
    }

    #[test]
    fn preauth_index_stays_consistent_across_drops_rotations_strikes_and_ticks() {
        let mut table = PreauthTable::new(PREAUTH_TABLE_CAP);
        table.ensure_indexed(10, 12, true);
        for i in 0..64 {
            let (tag, cookie) = preauth_cookie(i);
            table.register(tag, cookie, 12, 12).unwrap();
        }
        assert_preauth_index_consistent(&table);
        // Ticks beyond the cap evict the oldest; with a clock, ticks off its window go first.
        for tick in 11..=14 {
            table.ensure_indexed(tick, 12, true);
            assert_preauth_index_consistent(&table);
        }
        assert_eq!(table.indexed_ticks.iter().copied().collect::<Vec<_>>(), vec![11, 12, 13, 14]);
        table.ensure_indexed(15, 14, true);
        assert_eq!(table.indexed_ticks.iter().copied().collect::<Vec<_>>(), vec![12, 13, 14, 15]);
        assert_preauth_index_consistent(&table);

        // A circuit found through its id, struck out, leaves nothing behind.
        let (victim, victim_cookie) = preauth_cookie(3);
        let id = preauth_circuit_id(&victim_cookie, 1, 15);
        assert_eq!(table.lookup(1, 15, &id).map(|(t, _, _)| t), Some(victim));
        for _ in 0..PREAUTH_MAX_STRIKES {
            table.strike(&victim);
        }
        assert!(table.lookup(1, 15, &id).is_none());
        assert!(!table.circuits.contains_key(&victim));
        assert_preauth_index_consistent(&table);

        // Dropping and re-registering keep the index exact.
        assert!(table.drop_circuit(&preauth_cookie(4).0));
        assert!(!table.drop_circuit(&preauth_cookie(4).0));
        let (tag, _) = preauth_cookie(5);
        table.register(tag, [0x5a; 32], 14, 14).unwrap();
        assert_preauth_index_consistent(&table);

        // Circuits registered after the first rotation survive the second; the rest expire.
        table.rotate();
        for i in 100..110 {
            let (tag, cookie) = preauth_cookie(i);
            table.register(tag, cookie, 14, 14).unwrap();
        }
        table.rotate();
        assert_preauth_index_consistent(&table);
        assert_eq!(table.circuits.len(), 10);
        table.rotate();
        assert!(table.circuits.is_empty() && table.index.is_empty());
    }

    #[test]
    fn preauth_rotation_teardown_is_linear_in_circuits() {
        let small = preauth_teardown_visits(512);
        let large = preauth_teardown_visits(2048);
        // Each expired circuit costs its own `2 * PREAUTH_MAX_INDEXED_TICKS` keys.
        assert_eq!(small, 512 * 2 * PREAUTH_MAX_INDEXED_TICKS as u64);
        assert_eq!(large, 4 * small);
    }

    #[test]
    fn preauth_full_table_evicts_only_idle_circuits_least_recently_used_first() {
        const CAP: usize = 4;
        let mut table = PreauthTable::new(CAP);
        table.ensure_indexed(0, 0, true);
        for i in 0..CAP as u32 {
            let (tag, cookie) = preauth_cookie(i);
            table.register(tag, cookie, 0, 0).unwrap();
        }
        // Full of circuits that have not been idle long enough: refuse.
        let (fresh, fresh_cookie) = preauth_cookie(100);
        assert_eq!(table.register(fresh, fresh_cookie, PREAUTH_IDLE_TICKS, 0), Err(HornetError::PreauthTableFull));

        // Circuit 2 proves its cookie at tick 30; a far-future claim is clamped to the window.
        let (busy, _) = preauth_cookie(2);
        assert!(table.charge(&busy, 30, 30));
        let (other, _) = preauth_cookie(3);
        assert!(table.charge(&other, u64::MAX, 31));
        assert_eq!(table.circuits[&other].last_use, 31 + PREAUTH_TICK_WINDOW);
        assert_preauth_index_consistent(&table);

        // Past the idle bound, each new circuit evicts the least recently used idle one.
        let now = PREAUTH_IDLE_TICKS + 1;
        table.register(fresh, fresh_cookie, now, now).unwrap();
        assert!(!table.circuits.contains_key(&preauth_cookie(0).0));
        let (fresh2, fresh2_cookie) = preauth_cookie(101);
        table.register(fresh2, fresh2_cookie, now, now).unwrap();
        assert!(!table.circuits.contains_key(&preauth_cookie(1).0));
        assert_preauth_index_consistent(&table);
        // What is left was used within the bound: the table is full again.
        let (fresh3, fresh3_cookie) = preauth_cookie(102);
        assert_eq!(table.register(fresh3, fresh3_cookie, now, now), Err(HornetError::PreauthTableFull));
        assert!(table.circuits.contains_key(&busy) && table.circuits.contains_key(&other));
        assert_eq!(table.circuits.len(), CAP);
        assert_preauth_index_consistent(&table);
    }

    #[test]
    fn preauth_unclocked_far_ticks_never_evict_the_live_ticks() {
        let mut table = PreauthTable::new(PREAUTH_TABLE_CAP);
        let now = 100;
        for tick in [99, 100, 101] {
            table.ensure_indexed(tick, now, false);
        }
        for i in 0..16 {
            let (tag, cookie) = preauth_cookie(i);
            table.register(tag, cookie, now, now).unwrap();
        }
        let (victim, victim_cookie) = preauth_cookie(7);
        // Unauthenticated packets name far-off ticks on either side of the relay tick.
        for far in (1_000..1_064).chain(0..8) {
            table.ensure_indexed(far, now, false);
            assert_preauth_index_consistent(&table);
            for live in [99, 100, 101] {
                assert!(table.indexed_ticks.contains(&live), "far tick {far} evicted live tick {live}");
            }
            assert!(table.indexed_ticks.len() <= PREAUTH_MAX_INDEXED_TICKS);
        }
        let id = preauth_circuit_id(&victim_cookie, 0, 100);
        assert_eq!(table.lookup(0, 100, &id).map(|(t, _, _)| t), Some(victim));

        // A live tick still slides the window, keeping one slot for a tick away from it.
        table.ensure_indexed(102, 101, false);
        assert_eq!(table.indexed_ticks.iter().filter(|&&t| preauth_tick_live(t, 101)).count(), 3);
        assert!(table.indexed_ticks.len() <= PREAUTH_MAX_INDEXED_TICKS);
        assert_preauth_index_consistent(&table);
    }

    #[test]
    fn affine_surb_three_hop_reverse_roundtrip_and_zero_kem_ops() {
        assert_eq!(AFFINE_SURB_LEN_1MAC, 180);
        assert_eq!(AFFINE_SURB_LEN_2MAC, 276);
        assert_eq!(AFFINE_BWD_HDR_LEN_1MAC, 108);
        assert_eq!(AFFINE_BWD_HDR_LEN_2MAC, 156);
        assert_eq!(COMPACT_FWD_WIRE_HDR_LEN, 132);
        assert_eq!(SURB_ENVELOPE_LEN, 3_892);
        // 21.6x (1-MAC) and 14.1x (2-MAC) smaller than stateless 3,892 B SURB.
        assert!(SURB_ENVELOPE_LEN * 10 / AFFINE_SURB_LEN_1MAC >= 216);
        assert!(SURB_ENVELOPE_LEN * 10 / AFFINE_SURB_LEN_2MAC >= 141);

        let mut relays = [RelayNode::new(301), RelayNode::new(302), RelayNode::new(303)];
        let worker_id = 7_777u32;
        let cohort_id = 19u32;
        let circuit = ClientCircuit::setup(&relays, worker_id, cohort_id, 10, 200).unwrap();

        for mode in [AffineSurbMode::SingleMac, AffineSurbMode::DualMac] {
            for (idx, pt_len) in [0usize, 1, 15, 16, 17, 31, 33, 4_080].into_iter().enumerate() {
                let tick = 10 + (mode as u64) * 30 + idx as u64;
                let fwd_msg: Vec<u8> = (0..pt_len).map(|i| ((i * 53 + idx) & 0xff) as u8).collect();
                let mut fwd = circuit.build_compact_forward(tick, &fwd_msg);
                let fwd_wire = fwd.to_wire();
                assert_eq!(fwd_wire.len(), COMPACT_FWD_WIRE_HDR_LEN + pt_len);
                fwd = CompactForwardPacket::from_wire(&fwd_wire).unwrap();

                let mut seen_fwd = [
                    TickDedupSet::with_capacity(8),
                    TickDedupSet::with_capacity(8),
                    TickDedupSet::with_capacity(8),
                ];
                assert_eq!(relays[0].process_compact_forward_in_place(&mut fwd, &mut seen_fwd[0]).unwrap(), 302);
                assert_eq!(relays[1].process_compact_forward_in_place(&mut fwd, &mut seen_fwd[1]).unwrap(), 303);
                assert_eq!(relays[2].process_compact_forward_in_place(&mut fwd, &mut seen_fwd[2]).unwrap(), worker_id);
                assert_eq!(fwd.payload, fwd_msg);

                let reply_payload_len = pt_len + SURB_E2E_TAG_LEN;
                let (surb, state) = circuit.build_affine_surb_envelope(mode, tick, reply_payload_len);
                let raw = surb.to_bytes();
                assert_eq!(raw.len(), mode.envelope_len());
                let surb_rt = AffineSurbEnvelope::from_bytes(mode, &raw).unwrap();
                assert_eq!(surb_rt.cohort_id, cohort_id);

                // Wrong reply length is refused before sealing.
                let bad_len_res = surb_rt
                    .clone()
                    .try_seal_reply(tick, reply_payload_len + 1, &fwd_msg);
                assert!(matches!(bad_len_res, Err(HornetError::SurbReplyLengthMismatch { .. })));

                let bwd = surb_rt
                    .try_seal_reply(tick, reply_payload_len, &fwd_msg)
                    .unwrap();
                let bwd_wire = bwd.to_wire();
                assert_eq!(bwd_wire.len(), mode.header_len() + reply_payload_len);
                let mut bwd = AffineBackwardPacket::from_wire(mode, &bwd_wire).unwrap();

                let mut seen_bwd = [
                    TickDedupSet::with_capacity(8),
                    TickDedupSet::with_capacity(8),
                    TickDedupSet::with_capacity(8),
                ];
                // 3-hop reverse order: 2 -> 1 -> 0 (R_3 -> R_2 -> R_1 -> Client).
                assert_eq!(
                    relays[2]
                        .process_affine_backward_in_place_dedup(&mut bwd, &mut seen_bwd[2])
                        .unwrap(),
                    302
                );
                assert_eq!(
                    relays[1]
                        .process_affine_backward_in_place_dedup(&mut bwd, &mut seen_bwd[1])
                        .unwrap(),
                    301
                );
                assert_eq!(
                    relays[0]
                        .process_affine_backward_in_place_dedup(&mut bwd, &mut seen_bwd[0])
                        .unwrap(),
                    0
                );
                let opened = circuit.open_affine_surb_reply(&state, &bwd).unwrap();
                assert_eq!(opened, fwd_msg, "mode={mode:?} pt_len={pt_len}");

                // Per-tick replay is rejected at R_3.
                let (surb_dup, _) = circuit.build_affine_surb_envelope(mode, tick, reply_payload_len);
                let mut bwd_dup = surb_dup
                    .try_seal_reply(tick, reply_payload_len, &fwd_msg)
                    .unwrap();
                assert_eq!(
                    relays[2].process_affine_backward_in_place_dedup(&mut bwd_dup, &mut seen_bwd[2]),
                    Err(HornetError::DuplicateSlotInTick)
                );
            }
        }

        // Zero ML-KEM decapsulations across all 3 relays on the entire compact + affine data path!
        for r in &relays {
            assert_eq!(r.fs_kem_decaps_ops(), 0);
            assert_eq!(r.compact_label_lookups(), 32);
        }

        // Streaming zero-alloc polyval_affine_c matches flat concatenation polyval_tag bit-for-bit.
        let h_key = [0x5Au8; 16];
        let lbl = [0x11u8; 16];
        for mode in [AffineSurbMode::SingleMac, AffineSurbMode::DualMac] {
            let tail = vec![0x33u8; 2 * mode.slot_len()];
            for plen in [0usize, 1, 15, 16, 17, 63, 64, 65] {
                let payload: Vec<u8> = (0..plen).map(|i| (i * 7) as u8).collect();
                let stream_tag = polyval_affine_c(&h_key, 42, 7, mode, &lbl, &tail, &payload);
                let mut flat = Vec::new();
                flat.extend_from_slice(&affine_c_prefix(42, 7, mode, plen, &lbl));
                flat.extend_from_slice(&tail);
                flat.extend_from_slice(&payload);
                assert_eq!(stream_tag, polyval_tag(&h_key, &flat));
            }
        }

        // Reject degenerate all-zero POLYVAL key on envelope decode.
        let (surb_z, _) = circuit.build_affine_surb_envelope(AffineSurbMode::SingleMac, 90, 32);
        let mut bad_bytes = surb_z.to_bytes();
        bad_bytes[HOPS * COMPACT_LABEL_LEN..HOPS * COMPACT_LABEL_LEN + 16].fill(0);
        assert_eq!(
            AffineSurbEnvelope::from_bytes(AffineSurbMode::SingleMac, &bad_bytes),
            Err(HornetError::ActiveTaggingRejected)
        );

        // SIV misuse resistance: two distinct replies sealed with a cloned ticket produce distinct
        // tags and independent keystreams (no XOR-of-plaintexts leak).
        let (surb_siv, _) = circuit.build_affine_surb_envelope(AffineSurbMode::DualMac, 91, 48);
        let a = surb_siv.clone().try_seal_reply(91, 48, &[0xAAu8; 32]).unwrap();
        let b = surb_siv.try_seal_reply(91, 48, &[0xBBu8; 32]).unwrap();
        assert_ne!(a.payload[32..], b.payload[32..]);
        let xor_ct: Vec<u8> = a.payload[..32].iter().zip(&b.payload[..32]).map(|(x, y)| x ^ y).collect();
        assert_ne!(xor_ct, vec![0xAA ^ 0xBB; 32]);

        // Epoch rotation grace: 1 rotate_sv still serves cached segment; 2nd rotate_sv evicts & zeroizes.
        for r in &mut relays {
            r.rotate_sv();
        }
        let (surb_g, state_g) = circuit.build_affine_surb_envelope(AffineSurbMode::DualMac, 92, 48);
        let mut bwd_g = surb_g.try_seal_reply(92, 48, &[0x77u8; 32]).unwrap();
        for i in (0..HOPS).rev() {
            relays[i].process_affine_backward_in_place(&mut bwd_g).unwrap();
        }
        assert_eq!(circuit.open_affine_surb_reply(&state_g, &bwd_g).unwrap(), vec![0x77u8; 32]);

        relays[2].rotate_sv();
        let (surb_e, _) = circuit.build_affine_surb_envelope(AffineSurbMode::DualMac, 93, 48);
        let mut bwd_e = surb_e.try_seal_reply(93, 48, &[0x88u8; 32]).unwrap();
        assert_eq!(
            relays[2].process_affine_backward_in_place(&mut bwd_e),
            Err(HornetError::FsAuthFailed)
        );
        assert_eq!(relays[2].fs_kem_decaps_ops(), 0);
    }

    #[test]
    fn affine_surb_exhaustive_single_byte_mutation_rejection_at_every_hop() {
        let relays = [RelayNode::new(401), RelayNode::new(402), RelayNode::new(403)];
        let cohort_id = 31u32;
        let circuit = ClientCircuit::setup(&relays, 9_001, cohort_id, 0, 200).unwrap();
        let circuit2 = ClientCircuit::setup(&relays, 9_001, cohort_id, 0, 200).unwrap();
        let plain: Vec<u8> = (0..64).map(|i| (i * 19 + 3) as u8).collect();
        let reply_payload_len = plain.len() + SURB_E2E_TAG_LEN;

        for mode in [AffineSurbMode::SingleMac, AffineSurbMode::DualMac] {
            let tick = 50 + mode as u64;
            let (surb, state) = circuit.build_affine_surb_envelope(mode, tick, reply_payload_len);
            let honest0 = surb.try_seal_reply(tick, reply_payload_len, &plain).unwrap();

            // Privacy sanity ("cheapest kill"): verify no tag/tail bytes are copied unchanged across hops
            // and two independent circuits share zero header/tag bytes at R_2.
            let (surb2, _) = circuit2.build_affine_surb_envelope(mode, tick, reply_payload_len);
            let mut other = surb2.try_seal_reply(tick, reply_payload_len, &plain).unwrap();
            relays[2].process_affine_backward_in_place(&mut other).unwrap();

            // Advance honest packet step by step through R_3 (hop 0) -> R_2 (hop 1) -> R_1 (hop 2),
            // testing EVERY single byte mutation of header_slots (current label, current tag(s),
            // inner labels, inner tags, and relay-appended dummy slots) AND payload at each hop.
            let mut cur = honest0.clone();
            for travel_hop in 0..HOPS {
                let relay_idx = HOPS - 1 - travel_hop;
                let mut seen = TickDedupSet::with_capacity(8);

                if travel_hop == 1 {
                    assert_ne!(cur.header_slots, other.header_slots);
                    assert_ne!(cur.slot_tag(0, 0), honest0.slot_tag(1, 0));
                    assert_ne!(cur.slot_label(0), honest0.slot_label(1));
                }

                // 1. Mutate tick_id and cohort_id.
                let mut bad_tick = cur.clone();
                bad_tick.tick_id ^= 1;
                assert!(
                    relays[relay_idx]
                        .process_affine_backward_in_place_dedup(&mut bad_tick, &mut seen)
                        .is_err()
                );
                let mut bad_cohort = cur.clone();
                bad_cohort.cohort_id ^= 1;
                assert!(
                    relays[relay_idx]
                        .process_affine_backward_in_place_dedup(&mut bad_cohort, &mut seen)
                        .is_err()
                );

                // 2. Exhaustively flip EVERY SINGLE BYTE in header_slots (labels, own tags, inner
                //    tags without touching payload, and relay dummy slots).
                for byte_idx in 0..cur.header_slots.len() {
                    let mut mutated = cur.clone();
                    mutated.header_slots[byte_idx] ^= 0x01;
                    let snapshot = mutated.clone();
                    let err = relays[relay_idx]
                        .process_affine_backward_in_place_dedup(&mut mutated, &mut seen)
                        .expect_err("header_slots single-byte mutation must be rejected");
                    if byte_idx < COMPACT_LABEL_LEN {
                        assert!(matches!(
                            err,
                            HornetError::FsAuthFailed | HornetError::ActiveTaggingRejected
                        ));
                    } else {
                        assert_eq!(
                            err,
                            HornetError::ActiveTaggingRejected,
                            "mode={mode:?} travel_hop={travel_hop} hdr_byte={byte_idx}"
                        );
                    }
                    assert_eq!(mutated, snapshot, "relay must reject before mutating packet");
                }

                // 3. Exhaustively flip EVERY SINGLE BYTE in payload.
                for byte_idx in 0..cur.payload.len() {
                    let mut mutated = cur.clone();
                    mutated.payload[byte_idx] ^= 0x80;
                    let snapshot = mutated.clone();
                    let err = relays[relay_idx]
                        .process_affine_backward_in_place_dedup(&mut mutated, &mut seen)
                        .expect_err("payload single-byte mutation must be rejected");
                    assert_eq!(
                        err,
                        HornetError::ActiveTaggingRejected,
                        "mode={mode:?} travel_hop={travel_hop} payload_byte={byte_idx}"
                    );
                    assert_eq!(mutated, snapshot, "relay must reject before mutating packet");
                }

                // 4. Truncating or extending payload by 1 byte must also be rejected.
                let mut truncated = cur.clone();
                truncated.payload.pop();
                assert_eq!(
                    relays[relay_idx].process_affine_backward_in_place_dedup(&mut truncated, &mut seen),
                    Err(HornetError::ActiveTaggingRejected)
                );
                let mut extended = cur.clone();
                extended.payload.push(0);
                assert_eq!(
                    relays[relay_idx].process_affine_backward_in_place_dedup(&mut extended, &mut seen),
                    Err(HornetError::ActiveTaggingRejected)
                );

                // None of the rejected mutations may have burned the circuit's dedup slot.
                assert_eq!(seen.len_in_tick(), 0);

                // Honest packet still advances cleanly!
                relays[relay_idx]
                    .process_affine_backward_in_place_dedup(&mut cur, &mut seen)
                    .unwrap();
                assert_eq!(seen.len_in_tick(), 1);
            }

            // Client opens honest reply, and rejects every single-byte payload mutation.
            assert_eq!(circuit.open_affine_surb_reply(&state, &cur).unwrap(), plain);
            for byte_idx in 0..cur.payload.len() {
                let mut bad = cur.clone();
                bad.payload[byte_idx] ^= 0x01;
                assert_eq!(
                    circuit.open_affine_surb_reply(&state, &bad),
                    Err(HornetError::SurbReplyAuthFailed),
                    "client must reject payload mutation at byte {byte_idx}"
                );
            }
        }

        // Also test CompactForwardPacket single-byte mutation across labels, tags, flags, and payload.
        let mut cfwd = circuit.build_compact_forward(77, &plain);
        for hop in 0..HOPS {
            let mut seen = TickDedupSet::with_capacity(8);
            for b in 0..cfwd.ahdr.len() {
                let mut bad = cfwd.clone();
                bad.ahdr[b] ^= 0x01;
                assert!(
                    relays[hop]
                        .process_compact_forward_in_place(&mut bad, &mut seen)
                        .is_err(),
                    "compact fwd hop={hop} ahdr byte {b} must reject"
                );
            }
            for b in 0..cfwd.payload.len() {
                let mut bad = cfwd.clone();
                bad.payload[b] ^= 0x01;
                assert_eq!(
                    relays[hop].process_compact_forward_in_place(&mut bad, &mut seen),
                    Err(HornetError::ActiveTaggingRejected),
                    "compact fwd hop={hop} payload byte {b} must reject"
                );
            }
            assert_eq!(seen.len_in_tick(), 0);
            relays[hop]
                .process_compact_forward_in_place(&mut cfwd, &mut seen)
                .unwrap();
        }
        assert_eq!(cfwd.payload, plain);
    }

    #[test]
    fn preauth_table_treats_ambiguous_compact_label_collisions_as_unavailable() {
        let mut table = PreauthTable::new(16);
        table.ensure_indexed(10, 10, true);
        let (tag_a, cookie_a) = preauth_cookie(1);
        let (tag_b, _) = preauth_cookie(2);
        // Deliberately register two circuits with identical (cookie, setup_transcript) to induce a
        // deterministic 16-byte compact label collision.
        table
            .register_with_segments(tag_a, cookie_a, [1u8; FS_SEALED_LEN], [2u8; FS_SEALED_LEN], [9u8; 32], 10, 10)
            .unwrap();
        let label = compact_lookup_label(&cookie_a, &[9u8; 32], 1, 10);
        assert_eq!(table.lookup_compact_label(1, 10, &label).map(|v| v.0), Some(tag_a));

        table
            .register_with_segments(tag_b, cookie_a, [3u8; FS_SEALED_LEN], [4u8; FS_SEALED_LEN], [9u8; 32], 10, 10)
            .unwrap();
        // Ambiguous hit MUST be treated as unavailable; both circuits are tracked in LabelSlot::Ambiguous.
        assert!(table.lookup_compact_label(1, 10, &label).is_none());
        assert!(matches!(
            table.label_index.get(&(1, 10, label)),
            Some(LabelSlot::Ambiguous(tags)) if tags.len() == 2 && tags.contains(&tag_a) && tags.contains(&tag_b)
        ));

        // Dropping one colliding circuit cleanly restores unambiguous lookup and full index consistency.
        assert!(table.drop_circuit(&tag_a));
        assert_eq!(table.lookup_compact_label(1, 10, &label).map(|v| v.0), Some(tag_b));
        assert_preauth_index_consistent(&table);
    }
}
