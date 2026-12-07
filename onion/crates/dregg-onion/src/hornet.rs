// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `DRGHOR02`: Active-tagging-immune Decaf448 HORNET onion data plane.
//!
//! ## Protocol Summary
//! - **1-RTT Cofactor-Free `Decaf448` (`dregg-id`) Sphinx 3-Hop Setup:**
//!   Each relay holds a static ~224-bit Goldilocks `Decaf448` keypair `(sk_i, pk_i)` (`56 B`
//!   compressed alpha elements), an Ed448 `NodeDescriptor` (`ROLE_ONION_RELAY`) + `OperatorId`,
//!   and **two rotating local symmetric keys `(SV_e, SV_{e-1})` (`64 B` total RAM, `0 B` per-flow
//!   relay state!)**.
//!   Optional Mode A `DRGSTMP1` [`EpochPass`] credentials are verified once during setup and
//!   bound into the sealed forwarding segment's `[t_start, t_end)` tick cap.
//! - **Active-Tagging-Immune Forward Onion (`AHDR_fwd = 552 B`):**
//!   Three `184 B` slots (`164 B` per-tick ephemeral Decaf448 re-sealed `FS_wire` with a `16 B`
//!   stateless epoch-rotated symmetric pre-screen cookie MAC gating curve work, wrapping a `76 B`
//!   `ChaCha20-Poly1305(SV_i)` `FSHeader` + `16 B` RFC 8439 Poly1305 tag `tau_i` + `4 B`
//!   authenticated flags). Each hop derives independent forward/backward keys `(k_fwd_i, k_bwd_i)`,
//!   chains an unlinkable IV `iv_{i+1} = BLAKE3_keyed(k_fwd_i, "IV" || iv_i)[..12]`, verifies the
//!   `O(1)` symmetric pre-screen cookie before curve arithmetic, unwraps its ephemeral Decaf448
//!   `FS_wire` via `relay_sk_i * E_{i,tick}` (DDH-indistinguishable on every link and every tick
//!   with `0 B` per-flow relay state), deduplicates on per-tick PRF tokens
//!   `BLAKE3_keyed(k_dir_i, "DRGHOR02/TICK_TOKEN" || dir || tick_id)[..16]`, and appends
//!   backward-precomputed deterministic padding `pad_i = BLAKE3_XOF(k_fwd_i, "PADFWD" || tick_id || iv_i)[..184]`.
//!   Any 1-bit tamper in the header, flags, or payload is rejected at the next honest hop with
//!   forgery probability `2^{-128}` *before* burning the slot's per-tick deduplication entry.
//! - **End-to-End Worker Payload Encryption (`WORKER_E2E_OVERHEAD = 28 B`):**
//!   Single-circuit payloads sealed with [`seal_worker_payload`] / [`ClientCircuit::build_forward_e2e`]
//!   encrypt the full cell (`cell[0]` kind tag, length, application message, and embedded
//!   [`SurbEnvelope`] / `reply_key`) under a per-tick `ChaCha20-Poly1305` key derived from `worker_key`,
//!   so exit relay `R_3` observes only uniform fixed-size ciphertext.
//! - **Threat Model Note:**
//!   Because stateless HORNET circuits reuse a single setup's symmetric hop keys across `[t_start, t_end)`,
//!   a colluding active `(R_1, R_3)` adversary performing targeted drops or `n - 1` flooding can still
//!   observe which circuit's decrypted exit key disappears on a dropped tick. Single-tick circuits
//!   (`t_end = t_start + 1`) or multi-circuit erasure coding (`coded`) are required if active `(R_1, R_3)`
//!   drop correlation must be prevented.
//! - **Return Onion (`SURB-AHDR = 552 B`):**
//!   Three `184 B` slots (`164 B` ephemeral Decaf448 re-sealed `FS_wire^{bwd}` with `16 B`
//!   symmetric pre-screen cookie MAC + `16 B` header MAC `beta_i` + `4 B` flags) carrying an
//!   end-to-end `ChaCha20-Poly1305` sealed worker reply back through `R_3 -> R_2 -> R_1 -> Client`.
//!   `beta_i = BLAKE3_keyed(k_i, "DRGHOR02/BMAC" || tick_id || iv_i || flags_i || rest_i)[..16]`
//!   covers the hop's flags and every remaining (still layered) slot, and the client precomputes
//!   it Sphinx-style over the deterministic return padding
//!   `BLAKE3_XOF(k_i, "BPAD" || tick_id || iv_i)[..184]`. A worker or relay that flips any header
//!   bit destined for a later hop is therefore rejected at the next honest hop, before that hop's
//!   per-tick dedup entry is burned; the reply body itself is authenticated end to end.

use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use chacha20::cipher::{KeyIvInit, StreamCipher, StreamCipherSeek};
use chacha20::ChaCha20;
use chacha20poly1305::{AeadInPlace, ChaCha20Poly1305, KeyInit, Nonce, Tag};
pub use dregg_id::decaf448::{Decaf448Point, Decaf448Scalar};
use dregg_id::decaf448::{CompressedDecaf448, DECAF448_LEN};
use dregg_id::ed448::{Ed448Signature, Ed448SigningKey, SECRET_KEY_LEN};
use dregg_id::node::{EpochDirectory, ExecutionDomain, NodeDescriptor, OperatorId, ROLE_ONION_RELAY};
use dregg_id::x448::{X448Public, X448Secret};
use rand::rngs::OsRng;
use rand::RngCore;
use zeroize::{Zeroize, Zeroizing};

use crate::stamps::{EpochPass, RelayStampVerifier, StampError, EPOCH_PASS_WIRE_BYTES};

/// Protocol identifier for the Decaf448 HORNET data plane.
pub const PROTOCOL_TAG: &[u8] = b"DRGHOR02";
/// Length of a compressed Decaf448 Sphinx `alpha` element (`56 B`).
pub const ALPHA_LEN: usize = DECAF448_LEN;
/// Fixed number of onion relay hops (`R_1 -> R_2 -> R_3`).
pub const HOPS: usize = 3;
/// Plaintext forwarding segment size (`48 B`: `k_dir[32] || cohort_id[4] || t_start[4] || t_end[4] || next_hop_id[4]`).
pub const FS_PT_LEN: usize = 48;
/// Setup-minted `SV_i`-authenticated `FSHeader` size: `12 B` nonce + `48 B` ciphertext + `16 B` Poly1305 tag = `76 B`.
pub const FS_SEALED_LEN: usize = 12 + FS_PT_LEN + 16;
/// Length of the stateless epoch-rotated symmetric pre-screen cookie MAC gating Decaf448 work (`16 B`).
pub const FS_PREAUTH_TAG_LEN: usize = 16;
/// Wire `FS_i` size freshly re-sealed per tick / SURB under ephemeral Decaf448 DH to `relay_pk_i`:
/// `16 B` symmetric pre-screen MAC + `56 B` ephemeral point `E_{i,tick}` +
/// `76 B` `ChaCha20-Poly1305` ciphertext + `16 B` tag = `164 B`.
pub const FS_WIRE_LEN: usize = FS_PREAUTH_TAG_LEN + DECAF448_LEN + FS_SEALED_LEN + 16;
/// Forward `AHDR` slot size: `164 B` `FS_wire` + `16 B` Poly1305 tag `tau_i` + `4 B` flags = `184 B`.
pub const FWD_SLOT_LEN: usize = FS_WIRE_LEN + 16 + 4;
/// Total forward `AHDR_fwd` size: `3 * 184 B = 552 B`.
pub const FWD_AHDR_LEN: usize = HOPS * FWD_SLOT_LEN;
/// Backward `SURB-AHDR` header MAC length (`16 B`).
pub const BWD_MAC_LEN: usize = 16;
/// Backward `SURB-AHDR` slot size: `164 B` `FS_wire` + `16 B` header MAC + `4 B` flags = `184 B`.
pub const BWD_SLOT_LEN: usize = FS_WIRE_LEN + BWD_MAC_LEN + 4;
/// Total backward `SURB-AHDR` size: `3 * 184 B = 552 B`.
pub const BWD_AHDR_LEN: usize = HOPS * BWD_SLOT_LEN;
/// Wire header length of [`ForwardPacket`]: `tick_id(8) + cohort_id(4) + iv(12) + ahdr(552) = 576 B`.
pub const FWD_WIRE_HDR_LEN: usize = 8 + 4 + 12 + FWD_AHDR_LEN;
/// Wire header length of [`BackwardPacket`]: `tick_id(8) + cohort_id(4) + iv(12) + ahdr(552) = 576 B`.
pub const BWD_WIRE_HDR_LEN: usize = 8 + 4 + 12 + BWD_AHDR_LEN;
/// Wire size of an embedded [`SurbEnvelope`]: `552 B` `SURB-AHDR` + `12 B` `iv_2` + `32 B` E2E reply key = `596 B`.
pub const SURB_ENVELOPE_LEN: usize = BWD_AHDR_LEN + 12 + 32;
/// End-to-end reply AEAD tag overhead (`16 B` Poly1305 tag; nonce derived from `(tick_id, surb_iv)`).
pub const SURB_E2E_TAG_LEN: usize = 16;
/// End-to-end forward worker payload nonce length (`12 B` fresh OS-random nonce per cell).
pub const WORKER_E2E_NONCE_LEN: usize = 12;
/// End-to-end forward worker payload Poly1305 tag length (`16 B`).
pub const WORKER_E2E_TAG_LEN: usize = 16;
/// Total end-to-end forward worker payload AEAD framing overhead (`12 B` nonce + `16 B` tag = `28 B`).
pub const WORKER_E2E_OVERHEAD: usize = WORKER_E2E_NONCE_LEN + WORKER_E2E_TAG_LEN;
/// Stateless multi-client anonymous sealed-box forward payload overhead:
/// `56 B` ephemeral Decaf448 point + `16 B` Poly1305 tag = `72 B`.
pub const WORKER_SEALED_OVERHEAD: usize = DECAF448_LEN + WORKER_E2E_TAG_LEN;
/// Plaintext length of a 1-RTT Sphinx setup reply: `fs_fwd(76) + fs_bwd(76) + preauth_key(32) = 184 B`.
const SETUP_REPLY_PT_LEN: usize = 2 * FS_SEALED_LEN + 32;
/// Length of an encrypted `(fs_fwd || fs_bwd || preauth_cookie_key)` 1-RTT Sphinx setup reply:
/// `12 + 184 + 16 = 212 B`.
pub const SETUP_REPLY_SEALED_LEN: usize = 12 + SETUP_REPLY_PT_LEN + 16;
/// Default maximum lead ticks a circuit's `t_start` may claim ahead of a relay's `current_tick`
/// during Sphinx setup (`t_start in [current_tick, current_tick + max_epoch_lead]`).
pub const DEFAULT_MAX_EPOCH_LEAD: u32 = 256;
/// Plaintext [`SetupMeta`] byte length (`20 B`).
const SETUP_META_LEN: usize = 20;

/// Errors returned by `DRGHOR02` setup, forward unwrapping, backward wrapping, or E2E sealing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HornetError {
    InvalidAlphaPoint,
    InvalidRelayDescriptor,
    RelayDirectoryRejected,
    SetupMetaTruncated,
    SetupMetaAuthFailed,
    SetupReplyAuthFailed,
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
    SurbReplyAuthFailed,
    WorkerPayloadAuthFailed,
    CryptoError,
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
    /// Allocate a dedup table sized for at least `expected_slots_per_tick` concurrent cohort slots.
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

    /// Advance to the next conveyor tick in `O(1)` time.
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
        let v = u128::from_le_bytes(*token);
        if v == 0 { 1 } else { v }
    }

    #[inline(always)]
    fn bucket(key: u128, mask: usize) -> usize {
        let mixed = key.wrapping_mul(0x9E37_79B9_7F4A_7C15_D1B5_4A32_D192_ED03u128);
        ((mixed ^ (mixed >> 64)) as usize) & mask
    }

    /// Returns `true` if `token` has already been accepted in the current tick.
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

    /// Record `token` in the current tick. Returns `true` if newly inserted, `false` if duplicate.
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
// Relay State (0 B Per-Flow RAM; 64 B Rotating SV_e, SV_{e-1})
// ============================================================================

/// A HORNET relay holding a static Decaf448 Sphinx keypair, an authenticated `dregg-id`
/// `NodeDescriptor` (`ROLE_ONION_RELAY`) + `OperatorId`, and rotating local symmetric keys
/// `(sv_current, sv_prev)` (`64 B` total symmetric state, `0 B` per-flow RAM!).
#[derive(Clone)]
pub struct RelayNode {
    pub id: u32,
    pub operator_id: OperatorId,
    pub descriptor: NodeDescriptor,
    ed448_seed: [u8; SECRET_KEY_LEN],
    sk: Decaf448Scalar,
    pub pk: Decaf448Point,
    /// Current epoch local secret key `SV_e` sealing/opening `FSHeader` segments.
    sv_current: [u8; 32],
    /// Previous epoch local secret key `SV_{e-1}` accepted during epoch rollover grace.
    sv_prev: [u8; 32],
    /// Live monotonic relay-local conveyor tick (shared across clones) used to bound
    /// `SetupMeta::t_start` at Sphinx setup.
    current_tick: Arc<AtomicU64>,
    /// Optional authoritative external tick clock attached by a conveyor/scheduler.
    tick_clock: Option<Arc<dyn Fn() -> u64 + Send + Sync>>,
    /// Maximum allowed lead ticks above `current_tick` for `SetupMeta::t_start`.
    max_epoch_lead: u32,
    /// Number of Decaf448 scalar multiplications executed inside `open_fs_wire` (shared across clones).
    fs_scalar_mul_ops: Arc<AtomicU64>,
    /// Number of packets rejected by the `O(1)` symmetric pre-screen cookie before curve arithmetic.
    fs_preauth_rejected: Arc<AtomicU64>,
}

impl Drop for RelayNode {
    fn drop(&mut self) {
        self.ed448_seed.zeroize();
        self.sk.zeroize();
        self.sv_current.zeroize();
        self.sv_prev.zeroize();
    }
}

impl RelayNode {
    /// Generate a fresh relay with OS-random Decaf448 keypair, signed `ROLE_ONION_RELAY`
    /// `NodeDescriptor`, and rotating `SV_e, SV_{e-1}`.
    pub fn new(id: u32) -> Self {
        let mut rng = OsRng;
        let signing_key = Ed448SigningKey::from_rng(&mut rng);
        let x448_pk = X448Secret::from_rng(&mut rng).public_key();
        let mut operator_tag = [0u8; 16];
        operator_tag[..4].copy_from_slice(&id.to_le_bytes());
        let domain = ExecutionDomain::BareMetal {
            asn: 64512u32.wrapping_add(id),
            operator_tag,
        };
        let sk = Decaf448Scalar::random(&mut rng);
        let pk = Decaf448Point::mul_base(&sk);
        let pq_root = relay_sphinx_pq_root(id, &pk);
        let descriptor = NodeDescriptor::sign_descriptor(
            &signing_key,
            x448_pk,
            [0u8; 32],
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
            sk,
            pk,
            sv_current,
            sv_prev,
            current_tick: Arc::new(AtomicU64::new(0)),
            tick_clock: None,
            max_epoch_lead: DEFAULT_MAX_EPOCH_LEAD,
            fs_scalar_mul_ops: Arc::new(AtomicU64::new(0)),
            fs_preauth_rejected: Arc::new(AtomicU64::new(0)),
        }
    }

    /// Construct a relay bound to an explicit `Ed448SigningKey`, `ExecutionDomain`, `pq_root`,
    /// and `epoch`, advertising `ROLE_ONION_RELAY`.
    pub fn with_identity(
        id: u32,
        signing_key: &Ed448SigningKey,
        x448_pk: X448Public,
        mlkem768_ek_hash: [u8; 32],
        pq_root: [u8; 32],
        domain: ExecutionDomain,
        epoch: u64,
    ) -> Self {
        let mut rng = OsRng;
        let sk = Decaf448Scalar::random(&mut rng);
        let pk = Decaf448Point::mul_base(&sk);
        let descriptor = NodeDescriptor::sign_descriptor(
            signing_key,
            x448_pk,
            mlkem768_ek_hash,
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
            sk,
            pk,
            sv_current,
            sv_prev,
            current_tick: Arc::new(AtomicU64::new(0)),
            tick_clock: None,
            max_epoch_lead: DEFAULT_MAX_EPOCH_LEAD,
            fs_scalar_mul_ops: Arc::new(AtomicU64::new(0)),
            fs_preauth_rejected: Arc::new(AtomicU64::new(0)),
        }
    }

    /// Construct a relay from a pre-signed `NodeDescriptor`, verifying its Ed448 signature,
    /// `OperatorId`, key ownership, and `ROLE_ONION_RELAY` bitflag.
    pub fn with_descriptor(
        id: u32,
        signing_key: &Ed448SigningKey,
        descriptor: NodeDescriptor,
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
        let pk = Decaf448Point::mul_base(&sk);
        if pk.is_identity() {
            return Err(HornetError::InvalidAlphaPoint);
        }
        let mut rng = OsRng;
        let mut sv_current = [0u8; 32];
        let mut sv_prev = [0u8; 32];
        rng.fill_bytes(&mut sv_current);
        rng.fill_bytes(&mut sv_prev);
        Ok(Self {
            id,
            operator_id: descriptor.operator_id,
            descriptor,
            ed448_seed: *signing_key.as_seed(),
            sk,
            pk,
            sv_current,
            sv_prev,
            current_tick: Arc::new(AtomicU64::new(0)),
            tick_clock: None,
            max_epoch_lead: DEFAULT_MAX_EPOCH_LEAD,
            fs_scalar_mul_ops: Arc::new(AtomicU64::new(0)),
            fs_preauth_rejected: Arc::new(AtomicU64::new(0)),
        })
    }

    /// Configure the relay's current tick and maximum `t_start` setup lead window
    /// (`t_start in [current_tick, current_tick + max_epoch_lead]`).
    pub fn with_setup_tick_bounds(mut self, current_tick: u64, max_epoch_lead: u32) -> Self {
        self.current_tick.store(current_tick, Ordering::Release);
        self.max_epoch_lead = max_epoch_lead;
        self
    }

    /// Attach an authoritative external tick clock to this relay and synchronize `current_tick`.
    pub fn with_tick_clock(mut self, clock: impl Fn() -> u64 + Send + Sync + 'static) -> Self {
        self.attach_tick_clock(clock);
        self
    }

    /// Attach an authoritative external tick clock to this relay in place and synchronize `current_tick`.
    pub fn attach_tick_clock(&mut self, clock: impl Fn() -> u64 + Send + Sync + 'static) {
        self.tick_clock = Some(Arc::new(clock));
        let _ = self.advance_tick_from_clock();
    }

    /// Advance or update the relay's local current tick for Sphinx setup `t_start` enforcement.
    pub fn set_current_tick(&mut self, current_tick: u64) {
        self.current_tick.store(current_tick, Ordering::Release);
    }

    /// Monotonically advance `current_tick` to at least `tick`, returning the new maximum.
    pub fn advance_tick(&self, tick: u64) -> u64 {
        let prev = self.current_tick.fetch_max(tick, Ordering::AcqRel);
        prev.max(tick)
    }

    /// Synchronize `current_tick` from the attached external clock (if any) and return the live tick.
    pub fn advance_tick_from_clock(&self) -> u64 {
        if let Some(ref clock) = self.tick_clock {
            self.advance_tick((clock)())
        } else {
            self.current_tick.load(Ordering::Acquire)
        }
    }

    /// Configure the maximum `t_start` lead ticks ahead of `current_tick` accepted at setup.
    pub fn set_max_epoch_lead(&mut self, max_epoch_lead: u32) {
        self.max_epoch_lead = max_epoch_lead;
    }

    /// Current live monotonic tick observed by this relay.
    pub fn current_tick(&self) -> u64 {
        self.advance_tick_from_clock()
    }

    pub fn max_epoch_lead(&self) -> u32 {
        self.max_epoch_lead
    }

    /// Current epoch stateless symmetric pre-screen cookie key derived from `SV_e`.
    pub fn preauth_cookie_key(&self) -> [u8; 32] {
        preauth_cookie_key(&self.sv_current, self.id)
    }

    /// Total Decaf448 scalar multiplications executed inside `open_fs_wire` (shared across clones).
    pub fn fs_scalar_mul_ops(&self) -> u64 {
        self.fs_scalar_mul_ops.load(Ordering::Relaxed)
    }

    /// Total packets rejected by the `O(1)` symmetric pre-screen cookie before any Decaf448 work.
    pub fn fs_preauth_rejected(&self) -> u64 {
        self.fs_preauth_rejected.load(Ordering::Relaxed)
    }

    /// Sign this relay's `Decaf448` Sphinx public key under its Ed448 identity key so clients
    /// can bind `pk` directly to `self.descriptor` and `self.operator_id`.
    pub fn sign_sphinx_pk(&self) -> Ed448Signature {
        let sk = Ed448SigningKey::from_seed(self.ed448_seed);
        let msg = relay_sphinx_pk_msg(self.id, &self.operator_id, &self.pk);
        sk.sign_ctx(PROTOCOL_TAG, &msg).expect("DRGHOR02 ctx <= 255 B")
    }

    /// Rotate `SV`: moves `SV_e -> SV_{e-1}` and draws a fresh `SV_{e+1}` (`64 B` total state).
    pub fn rotate_sv(&mut self) {
        self.sv_prev = self.sv_current;
        OsRng.fill_bytes(&mut self.sv_current);
    }

    /// Total local symmetric key bytes retained across all flows (`64 B`).
    pub const fn symmetric_state_bytes() -> usize {
        64
    }

    #[inline]
    fn fs_aad(&self, dir: u8) -> [u8; 16] {
        let mut aad = [0u8; 16];
        aad[0..11].copy_from_slice(b"DRGHOR02/FS");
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

    fn open_fs(&self, sealed: &[u8], dir: u8) -> Result<FsPlain, HornetError> {
        if sealed.len() != FS_SEALED_LEN {
            return Err(HornetError::FsLengthMismatch);
        }
        let nonce = Nonce::from_slice(&sealed[..12]);
        let tag = Tag::from_slice(&sealed[12 + FS_PT_LEN..]);
        let aad = self.fs_aad(dir);

        // Try current SV_e first; fall back to SV_{e-1} during epoch rollover grace.
        for key in [&self.sv_current, &self.sv_prev] {
            let mut buf = [0u8; FS_PT_LEN];
            buf.copy_from_slice(&sealed[12..12 + FS_PT_LEN]);
            let cipher = ChaCha20Poly1305::new(key.into());
            if cipher
                .decrypt_in_place_detached(nonce, &aad, &mut buf, tag)
                .is_ok()
            {
                return Ok(FsPlain::decode(&buf));
            }
        }
        Err(HornetError::FsAuthFailed)
    }

    /// Statelessly unwrap an ephemeral Decaf448 wire-sealed `FS_wire`
    /// (`preauth_tag || E_{i,tick} || AEAD(fs_sealed)`) by first verifying the `O(1)` symmetric
    /// epoch-rotated pre-screen cookie MAC (rejecting unauthenticated floods with zero Decaf448
    /// arithmetic), then performing `relay_sk_i * E_{i,tick}` and authenticating the inner
    /// `SV_i`-sealed `FSHeader`.
    fn open_fs_wire(
        &self,
        wire_fs: &[u8],
        dir: u8,
        tick_id: u64,
        cohort_id: u32,
        iv: &[u8; 12],
    ) -> Result<FsPlain, HornetError> {
        if wire_fs.len() != FS_WIRE_LEN {
            return Err(HornetError::FsLengthMismatch);
        }
        let tag_in = &wire_fs[..FS_PREAUTH_TAG_LEN];
        let body = &wire_fs[FS_PREAUTH_TAG_LEN..];
        let cur_cookie = Zeroizing::new(preauth_cookie_key(&self.sv_current, self.id));
        let cur_tag = fs_wire_preauth_tag(&cur_cookie, dir, tick_id, cohort_id, iv, body);
        let preauth_ok = if tags_equal_ct(&cur_tag, tag_in) {
            true
        } else {
            let prev_cookie = Zeroizing::new(preauth_cookie_key(&self.sv_prev, self.id));
            let prev_tag = fs_wire_preauth_tag(&prev_cookie, dir, tick_id, cohort_id, iv, body);
            tags_equal_ct(&prev_tag, tag_in)
        };
        if !preauth_ok {
            self.fs_preauth_rejected.fetch_add(1, Ordering::Relaxed);
            return Err(HornetError::FsAuthFailed);
        }

        let mut ephem_pk = [0u8; DECAF448_LEN];
        ephem_pk.copy_from_slice(&body[..DECAF448_LEN]);
        let ephem_pt = CompressedDecaf448(ephem_pk)
            .decompress()
            .ok_or(HornetError::FsAuthFailed)?;
        if ephem_pt.is_identity() {
            return Err(HornetError::FsAuthFailed);
        }
        self.fs_scalar_mul_ops.fetch_add(1, Ordering::Relaxed);
        let mut shared = ephem_pt.scalar_mul(&self.sk).compress().0;
        let relay_pk_bytes = self.pk.compress().0;
        let key = fs_wire_key(&shared, &ephem_pk, &relay_pk_bytes, dir, tick_id, cohort_id, iv);
        shared.zeroize();
        let aad = fs_wire_aad(dir, tick_id, cohort_id, iv, &ephem_pk, &relay_pk_bytes);
        let cipher = ChaCha20Poly1305::new((&*key).into());
        let nonce = [0u8; 12];
        let mut sealed = Zeroizing::new([0u8; FS_SEALED_LEN]);
        sealed.copy_from_slice(&body[DECAF448_LEN..DECAF448_LEN + FS_SEALED_LEN]);
        let tag = Tag::from_slice(&body[DECAF448_LEN + FS_SEALED_LEN..]);
        cipher
            .decrypt_in_place_detached((&nonce).into(), &aad, &mut *sealed, tag)
            .map_err(|_| HornetError::FsAuthFailed)?;
        self.open_fs(&*sealed, dir)
    }

    /// Process 1 hop of the 3-hop Decaf448 Sphinx setup packet without an EpochPass.
    pub fn process_sphinx_setup(
        &self,
        alpha_bytes: &[u8; ALPHA_LEN],
        enc_meta: &[u8],
    ) -> Result<SphinxHopOutput, HornetError> {
        self.process_sphinx_setup_inner(alpha_bytes, enc_meta, None)
    }

    /// Process 1 hop of the 3-hop Decaf448 Sphinx setup packet, requiring and verifying a
    /// relay-bound Mode A `DRGSTMP1` [`EpochPass`] whose `authorized_ticks >= t_end - t_start`.
    pub fn process_sphinx_setup_with_pass(
        &self,
        alpha_bytes: &[u8; ALPHA_LEN],
        enc_meta: &[u8],
        verifier: &mut RelayStampVerifier,
    ) -> Result<SphinxHopOutput, HornetError> {
        self.process_sphinx_setup_inner(alpha_bytes, enc_meta, Some(verifier))
    }

    /// Relay work is ordered cheapest-rejection-first so an unauthenticated flooder pays for as
    /// little curve arithmetic as possible:
    ///
    /// 1. envelope length (no crypto);
    /// 2. `alpha` decompression and the single `sk * alpha` DH needed to derive `k_i`;
    /// 3. `ChaCha20-Poly1305` envelope authentication under `k_i`;
    /// 4. tick-range and `EpochPass` checks (cheap field checks, nullifier lookup, then RSA-2048);
    /// 5. only then the second scalar multiplication `blind * alpha` for the next hop.
    ///
    /// The pass cannot be checked before step 2: it is sealed under `k_i` so that `R_{i-1}` can
    /// neither read nor front-run-spend `R_i`'s pass, and so hops stay bitwise unlinkable.
    fn process_sphinx_setup_inner(
        &self,
        alpha_bytes: &[u8; ALPHA_LEN],
        enc_meta: &[u8],
        verifier: Option<&mut RelayStampVerifier>,
    ) -> Result<SphinxHopOutput, HornetError> {
        let pt_len = match enc_meta.len().checked_sub(12 + 16) {
            Some(n) if n == SETUP_META_LEN || n == SETUP_META_LEN + EPOCH_PASS_WIRE_BYTES => n,
            _ => return Err(HornetError::SetupMetaTruncated),
        };
        if verifier.is_some() && pt_len != SETUP_META_LEN + EPOCH_PASS_WIRE_BYTES {
            return Err(HornetError::MissingEpochPass);
        }

        let alpha = CompressedDecaf448(*alpha_bytes)
            .decompress()
            .ok_or(HornetError::InvalidAlphaPoint)?;
        if alpha.is_identity() {
            return Err(HornetError::InvalidAlphaPoint);
        }
        let shared = Zeroizing::new(alpha.scalar_mul(&self.sk).compress().0);
        let k_i = Zeroizing::new(derive_setup_key(&shared, alpha_bytes));

        let nonce = Nonce::from_slice(&enc_meta[..12]);
        let mut pt_buf = Zeroizing::new([0u8; SETUP_META_LEN + EPOCH_PASS_WIRE_BYTES]);
        let pt = &mut pt_buf[..pt_len];
        pt.copy_from_slice(&enc_meta[12..12 + pt_len]);
        let tag = Tag::from_slice(&enc_meta[12 + pt_len..]);
        let cipher = ChaCha20Poly1305::new((&*k_i).into());
        let aad = setup_aad(b"DRGHOR02/SETUP", self.id);
        cipher
            .decrypt_in_place_detached(nonce, &aad, pt, tag)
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
            let pass = EpochPass::from_bytes(&pt[SETUP_META_LEN..])?;
            v.verify_and_spend_epoch_pass(&pass, meta.t_end - meta.t_start)?;
        }

        let blind = derive_blind_scalar(alpha_bytes, &shared);
        let next_alpha = alpha.scalar_mul(&blind).compress().0;

        // Derive independent forward and backward hop keys so `fs_fwd` and `fs_bwd` share neither
        // keys nor per-tick dedup tokens.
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

        let mut preauth_key = self.preauth_cookie_key();
        // Encrypt (fs_fwd || fs_bwd || preauth_cookie_key) back to Alice under k_i so setup replies stay confidential.
        let mut reply_nonce = [0u8; 12];
        OsRng.fill_bytes(&mut reply_nonce);
        let mut reply_pt = Zeroizing::new([0u8; SETUP_REPLY_PT_LEN]);
        reply_pt[..FS_SEALED_LEN].copy_from_slice(&sealed_fwd);
        reply_pt[FS_SEALED_LEN..2 * FS_SEALED_LEN].copy_from_slice(&sealed_bwd);
        reply_pt[2 * FS_SEALED_LEN..].copy_from_slice(&preauth_key);
        preauth_key.zeroize();
        let reply_aad = setup_aad(b"DRGHOR02/REPLY", self.id);
        let reply_tag = cipher
            .encrypt_in_place_detached(Nonce::from_slice(&reply_nonce), &reply_aad, &mut *reply_pt)
            .map_err(|_| HornetError::CryptoError)?;
        let mut encrypted_reply = [0u8; SETUP_REPLY_SEALED_LEN];
        encrypted_reply[..12].copy_from_slice(&reply_nonce);
        encrypted_reply[12..12 + SETUP_REPLY_PT_LEN].copy_from_slice(&*reply_pt);
        encrypted_reply[12 + SETUP_REPLY_PT_LEN..].copy_from_slice(reply_tag.as_slice());

        Ok(SphinxHopOutput {
            next_alpha,
            encrypted_reply,
            meta,
        })
    }

    /// Process one forward packet in place (allocates a temporary scratch buffer).
    #[inline]
    pub fn process_forward_in_place(
        &self,
        pkt: &mut ForwardPacket,
        tick_seen: &mut TickDedupSet,
    ) -> Result<u32, HornetError> {
        let mut work = Vec::with_capacity((FWD_AHDR_LEN - FWD_SLOT_LEN) + pkt.payload.len());
        self.process_forward_scratch(pkt, tick_seen, &mut work)
    }

    /// Zero-allocation relay hot-loop forward unwrap with RFC 8439 Poly1305 active-tagging check.
    ///
    /// Security invariants enforced in strict order:
    /// 1. Open local `FS_i` (`SV_e` or `SV_{e-1}`) -> `(k_i, slot_token_id, cohort_id, t_start, t_end, next_hop_id)`.
    /// 2. Check `pkt.cohort_id == cohort_id`, `t_start <= tick_id < t_end`, and that `slot_token_id`
    ///    was not already used in this tick.
    /// 3. Verify RFC 8439 Poly1305 tag `tau_i` over `[AHDR[112..336] || payload]` with AAD binding
    ///    `(dir=0, tick_id, cohort_id, flags)`. Any 1-bit tamper rejects BEFORE inserting into `tick_seen`!
    /// 4. Insert `slot_token_id` into `tick_seen`, shift `AHDR` left, append deterministic `pad_i`,
    ///    and chain `iv <- BLAKE3_keyed(k_i, "IV" || iv)[..12]`.
    #[inline]
    pub fn process_forward_scratch(
        &self,
        pkt: &mut ForwardPacket,
        tick_seen: &mut TickDedupSet,
        work: &mut Vec<u8>,
    ) -> Result<u32, HornetError> {
        self.process_forward_scratch_inner(pkt, Some(tick_seen), work)
            .map(|(next_hop, _)| next_hop)
    }

    /// Authenticate and unwrap one forward packet without checking/mutating a caller dedup set,
    /// returning `(next_hop_id, slot_token_id)` only after `FS_i` and Poly1305 AEAD both verify.
    /// Used by entry batchers to authenticate a candidate new-tick packet BEFORE advancing the
    /// monotonic tick clock or resetting `tick_seen`.
    #[inline]
    pub(crate) fn process_forward_scratch_untracked(
        &self,
        pkt: &mut ForwardPacket,
        work: &mut Vec<u8>,
    ) -> Result<(u32, [u8; 16]), HornetError> {
        self.process_forward_scratch_inner(pkt, None, work)
    }

    #[inline]
    fn process_forward_scratch_inner(
        &self,
        pkt: &mut ForwardPacket,
        tick_seen: Option<&mut TickDedupSet>,
        work: &mut Vec<u8>,
    ) -> Result<(u32, [u8; 16]), HornetError> {
        let _ = self.advance_tick_from_clock();
        let fs = self.open_fs_wire(
            &pkt.ahdr[..FS_WIRE_LEN],
            0,
            pkt.tick_id,
            pkt.cohort_id,
            &pkt.iv,
        )?;
        if pkt.cohort_id != fs.cohort_id {
            return Err(HornetError::CohortMismatch {
                have: pkt.cohort_id,
                want: fs.cohort_id,
            });
        }
        if pkt.tick_id < fs.t_start as u64 || pkt.tick_id >= fs.t_end as u64 {
            return Err(HornetError::TickOutOfRange {
                tick: pkt.tick_id,
                t_start: fs.t_start,
                t_end: fs.t_end,
            });
        }
        let tick_token = derive_tick_slot_token(&fs.k_i, 0, pkt.tick_id);
        if let Some(seen) = tick_seen.as_deref() {
            if seen.contains(&tick_token) {
                return Err(HornetError::DuplicateSlotInTick);
            }
        }

        let mut tag_bytes = [0u8; 16];
        tag_bytes.copy_from_slice(&pkt.ahdr[FS_WIRE_LEN..FS_WIRE_LEN + 16]);
        let mut flags = [0u8; 4];
        flags.copy_from_slice(&pkt.ahdr[FS_WIRE_LEN + 16..FWD_SLOT_LEN]);
        let nonce = fwd_nonce(pkt.tick_id, &pkt.iv);
        let aad = packet_aad(0, pkt.tick_id, pkt.cohort_id, flags);

        let rest_len = FWD_AHDR_LEN - FWD_SLOT_LEN;
        work.clear();
        work.extend_from_slice(&pkt.ahdr[FWD_SLOT_LEN..]);
        work.extend_from_slice(&pkt.payload);

        let cipher = ChaCha20Poly1305::new((&fs.k_i).into());
        cipher
            .decrypt_in_place_detached(
                Nonce::from_slice(&nonce),
                &aad,
                work,
                Tag::from_slice(&tag_bytes),
            )
            .map_err(|_| HornetError::ActiveTaggingRejected)?;

        // Only burn the slot's per-tick PRF dedup token AFTER authenticating the hop AEAD tag!
        if let Some(seen) = tick_seen {
            if !seen.insert(&tick_token) {
                return Err(HornetError::DuplicateSlotInTick);
            }
        }

        // Advance the live monotonic tick only after full FS_wire + Poly1305 AEAD verification
        // (when an external clock is attached, `advance_tick_from_clock` is authoritative).
        if self.tick_clock.is_none() {
            let _ = self.advance_tick(pkt.tick_id);
        }

        let pad = prg_pad_fwd(&fs.k_i, pkt.tick_id, &pkt.iv);
        pkt.ahdr[..rest_len].copy_from_slice(&work[..rest_len]);
        pkt.ahdr[rest_len..].copy_from_slice(&pad);
        pkt.payload.copy_from_slice(&work[rest_len..]);
        pkt.iv = derive_next_iv(&fs.k_i, &pkt.iv);

        Ok((fs.next_hop_id, tick_token))
    }

    /// Process one backward `SURB-AHDR` return frame in place (`W -> R_3 -> R_2 -> R_1 -> Client`).
    #[inline]
    pub fn process_backward_in_place(&self, pkt: &mut BackwardPacket) -> Result<u32, HornetError> {
        self.process_backward_inner(pkt, None)
    }

    /// Process one backward `SURB-AHDR` return frame in place with per-tick `slot_token_id`
    /// replay deduplication (`W -> R_3 -> R_2 -> R_1 -> Client`).
    ///
    /// `open_fs` authenticates the relay's sealed backward `FS_i` header before touching
    /// `tick_seen`, so forged headers cannot pollute the dedup set while replayed victim SURBs
    /// within the same tick are rejected with [`HornetError::DuplicateSlotInTick`].
    #[inline]
    pub fn process_backward_in_place_dedup(
        &self,
        pkt: &mut BackwardPacket,
        tick_seen: &mut TickDedupSet,
    ) -> Result<u32, HornetError> {
        self.process_backward_inner(pkt, Some(tick_seen))
    }

    #[inline]
    fn process_backward_inner(
        &self,
        pkt: &mut BackwardPacket,
        tick_seen: Option<&mut TickDedupSet>,
    ) -> Result<u32, HornetError> {
        let _ = self.advance_tick_from_clock();
        let fs = self.open_fs_wire(
            &pkt.ahdr[..FS_WIRE_LEN],
            1,
            pkt.tick_id,
            pkt.cohort_id,
            &pkt.iv,
        )?;
        if pkt.cohort_id != fs.cohort_id {
            return Err(HornetError::CohortMismatch {
                have: pkt.cohort_id,
                want: fs.cohort_id,
            });
        }
        if pkt.tick_id < fs.t_start as u64 || pkt.tick_id >= fs.t_end as u64 {
            return Err(HornetError::TickOutOfRange {
                tick: pkt.tick_id,
                t_start: fs.t_start,
                t_end: fs.t_end,
            });
        }
        let tick_token = derive_tick_slot_token(&fs.k_i, 1, pkt.tick_id);
        if let Some(seen) = tick_seen.as_deref() {
            if seen.contains(&tick_token) {
                return Err(HornetError::DuplicateSlotInTick);
            }
        }
        // Header MAC over this hop's flags and every remaining layered slot: a tag planted by the
        // worker or an earlier relay for a later hop dies here, before the dedup slot is burned.
        let want = bwd_header_mac(&fs.k_i, pkt.tick_id, &pkt.iv, &pkt.ahdr[FS_WIRE_LEN + BWD_MAC_LEN..]);
        let mut diff = 0u8;
        for (a, b) in want.iter().zip(&pkt.ahdr[FS_WIRE_LEN..FS_WIRE_LEN + BWD_MAC_LEN]) {
            diff |= a ^ b;
        }
        if diff != 0 {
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

        let rest_len = BWD_AHDR_LEN - BWD_SLOT_LEN;
        pkt.ahdr.copy_within(BWD_SLOT_LEN.., 0);
        let pad = prg_pad_bwd(&fs.k_i, pkt.tick_id, &pkt.iv);
        pkt.ahdr[rest_len..].copy_from_slice(&pad);
        pkt.iv = derive_next_iv(&fs.k_i, &pkt.iv);
        Ok(fs.next_hop_id)
    }
}

/// Output produced by one relay hop during 1-RTT Sphinx setup.
#[derive(Clone, Debug)]
pub struct SphinxHopOutput {
    pub next_alpha: [u8; ALPHA_LEN],
    pub encrypted_reply: [u8; SETUP_REPLY_SEALED_LEN],
    pub meta: SetupMeta,
}

#[derive(Clone, Debug)]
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
            cohort_id: u32::from_le_bytes([b[32], b[33], b[34], b[35]]),
            t_start: u32::from_le_bytes([b[36], b[37], b[38], b[39]]),
            t_end: u32::from_le_bytes([b[40], b[41], b[42], b[43]]),
            next_hop_id: u32::from_le_bytes([b[44], b[45], b[46], b[47]]),
        }
    }
}

/// Routing and epoch metadata sealed inside each hop's Sphinx setup envelope.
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
            cohort_id: u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
            t_start: u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
            t_end: u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
            next_hop_id: u32::from_le_bytes([b[12], b[13], b[14], b[15]]),
            prev_hop_id: u32::from_le_bytes([b[16], b[17], b[18], b[19]]),
        })
    }
}

/// Forward onion packet (`576 B` header + fixed-size cell payload).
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
        let mut out = Vec::with_capacity(FWD_WIRE_HDR_LEN + self.payload.len());
        out.extend_from_slice(&self.tick_id.to_le_bytes());
        out.extend_from_slice(&self.cohort_id.to_le_bytes());
        out.extend_from_slice(&self.iv);
        out.extend_from_slice(&self.ahdr);
        out.extend_from_slice(&self.payload);
        out
    }

    pub fn from_wire(buf: &[u8]) -> Result<Self, HornetError> {
        if buf.len() < FWD_WIRE_HDR_LEN {
            return Err(HornetError::TruncatedWirePacket {
                have: buf.len(),
                min: FWD_WIRE_HDR_LEN,
            });
        }
        let tick_id = u64::from_le_bytes([
            buf[0], buf[1], buf[2], buf[3], buf[4], buf[5], buf[6], buf[7],
        ]);
        let cohort_id = u32::from_le_bytes([buf[8], buf[9], buf[10], buf[11]]);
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

    /// Fallible version of [`Self::build_exit_cover`] returning `Err(HornetError::CryptoError)`
    /// without panicking if AEAD sealing fails. Freshly re-seals `fs_cover` under a CSPRNG
    /// ephemeral Decaf448 scalar to `r3_pk` with `r3_preauth_key` so cover packets on `R_2 -> R_3`
    /// pass `R_3`'s `O(1)` symmetric pre-screen and remain DDH-unlinkable.
    #[allow(clippy::too_many_arguments)]
    pub fn try_build_exit_cover(
        tick_id: u64,
        cohort_id: u32,
        r3_pk: &Decaf448Point,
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

        let wire_fs = seal_fs_wire(r3_pk, r3_preauth_key, fs_cover, 0, tick_id, cohort_id, &iv)?;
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

    /// Build a single-hop cover packet targeted directly at exit relay `R_3` using a cover
    /// `(k_cover, fs_cover, r3_preauth_key)` tuple minted by `R_3`. Passes `R_3`'s
    /// `process_forward_scratch` identically to real client frames (closing any drop-timing oracle
    /// on `R_1` tamper!).
    #[allow(clippy::too_many_arguments)]
    pub fn build_exit_cover(
        tick_id: u64,
        cohort_id: u32,
        r3_pk: &Decaf448Point,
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

/// Backward `SURB-AHDR` return packet (`576 B` header + fixed-size cell payload).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BackwardPacket {
    pub tick_id: u64,
    pub cohort_id: u32,
    pub iv: [u8; 12],
    pub ahdr: [u8; BWD_AHDR_LEN],
    pub payload: Vec<u8>,
}

impl BackwardPacket {
    pub fn to_wire(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(BWD_WIRE_HDR_LEN + self.payload.len());
        out.extend_from_slice(&self.tick_id.to_le_bytes());
        out.extend_from_slice(&self.cohort_id.to_le_bytes());
        out.extend_from_slice(&self.iv);
        out.extend_from_slice(&self.ahdr);
        out.extend_from_slice(&self.payload);
        out
    }

    pub fn from_wire(buf: &[u8]) -> Result<Self, HornetError> {
        if buf.len() < BWD_WIRE_HDR_LEN {
            return Err(HornetError::TruncatedWirePacket {
                have: buf.len(),
                min: BWD_WIRE_HDR_LEN,
            });
        }
        let tick_id = u64::from_le_bytes([
            buf[0], buf[1], buf[2], buf[3], buf[4], buf[5], buf[6], buf[7],
        ]);
        let cohort_id = u32::from_le_bytes([buf[8], buf[9], buf[10], buf[11]]);
        let mut iv = [0u8; 12];
        iv.copy_from_slice(&buf[12..24]);
        let mut ahdr = [0u8; BWD_AHDR_LEN];
        ahdr.copy_from_slice(&buf[24..24 + BWD_AHDR_LEN]);
        Ok(Self {
            tick_id,
            cohort_id,
            iv,
            ahdr,
            payload: buf[BWD_WIRE_HDR_LEN..].to_vec(),
        })
    }
}

/// Self-contained `SURB-AHDR` return envelope embedded inside a forward request so a worker or
/// dead-drop replica can seal and route its anonymous reply back to the client.
///
/// Single use: the end-to-end nonce is fixed by `(tick_id, iv_2)`, so sealing two different replies
/// under one envelope would reuse a ChaCha20-Poly1305 `(key, nonce)` pair (plaintext XOR leak and
/// Poly1305 key reuse). Sealing therefore consumes the envelope, which is not `Copy` and zeroizes
/// `reply_key` on drop.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SurbEnvelope {
    pub ahdr_bwd: [u8; BWD_AHDR_LEN],
    pub iv_2: [u8; 12],
    pub reply_key: [u8; 32],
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
        out[BWD_AHDR_LEN + 12..].copy_from_slice(&self.reply_key);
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
        let mut reply_key = [0u8; 32];
        reply_key.copy_from_slice(&b[BWD_AHDR_LEN + 12..]);
        Ok(Self {
            ahdr_bwd,
            iv_2,
            reply_key,
        })
    }

    /// Fallible version of [`Self::seal_reply`] returning `Err(HornetError::CryptoError)` on AEAD error.
    ///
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
    /// // A second seal under the same envelope is rejected at compile time.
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
        let nonce = surb_e2e_nonce(tick_id, &self.iv_2);
        let aad = surb_e2e_aad(tick_id, cohort_id);
        let mut buf = plaintext_reply.to_vec();
        let cipher = ChaCha20Poly1305::new((&self.reply_key).into());
        let tag = cipher
            .encrypt_in_place_detached(Nonce::from_slice(&nonce), &aad, &mut buf)
            .map_err(|_| HornetError::CryptoError)?;
        buf.extend_from_slice(tag.as_slice());
        Ok(BackwardPacket {
            tick_id,
            cohort_id,
            iv: self.iv_2,
            ahdr: self.ahdr_bwd,
            payload: buf,
        })
    }

    /// Seal `plaintext_reply` end-to-end under `reply_key` and wrap into a [`BackwardPacket`]
    /// ready to be handed to exit relay `R_3`.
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

/// Pending client Sphinx setup state waiting for the 3 relays' encrypted setup replies.
pub struct PendingSphinxSetup {
    pub cohort_id: u32,
    pub t_start: u32,
    pub t_end: u32,
    pub relay_ids: [u32; HOPS],
    pub relay_operators: [OperatorId; HOPS],
    pub relay_pks: [Decaf448Point; HOPS],
    pub alpha_0: [u8; ALPHA_LEN],
    pub enc_metas: [Vec<u8>; HOPS],
    keys: [[u8; 32]; HOPS],
}

impl Drop for PendingSphinxSetup {
    fn drop(&mut self) {
        for k in &mut self.keys {
            k.zeroize();
        }
    }
}

impl PendingSphinxSetup {
    /// Finalize the 1-RTT Sphinx circuit from the 3 relays' encrypted setup replies with an
    /// explicit end-to-end client<->worker shared `worker_key` (e.g. derived via
    /// [`derive_worker_session_key_dh`] or the application session handshake).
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
            let aad = setup_aad(b"DRGHOR02/REPLY", self.relay_ids[i]);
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
        Ok(ClientCircuit {
            cohort_id: self.cohort_id,
            t_start: self.t_start,
            t_end: self.t_end,
            relay_ids: self.relay_ids,
            relay_operators: self.relay_operators,
            relay_pks: self.relay_pks,
            keys_fwd,
            keys_bwd,
            preauth_keys,
            fs_fwd,
            fs_bwd,
            worker_key,
        })
    }

    /// Finalize the 1-RTT Sphinx circuit from the 3 relays' encrypted setup replies with a fresh
    /// ephemeral `worker_key`. Callers sharing a session key with the worker should prefer
    /// [`Self::finalize_with_worker_key`] or [`ClientCircuit::with_worker_key`].
    pub fn finalize(
        self,
        replies: &[[u8; SETUP_REPLY_SEALED_LEN]; HOPS],
    ) -> Result<ClientCircuit, HornetError> {
        let mut worker_key = [0u8; 32];
        OsRng.fill_bytes(&mut worker_key);
        self.finalize_with_worker_key(replies, worker_key)
    }
}

/// Established 3-hop HORNET client circuit for an epoch `[t_start, t_end)`.
#[derive(Clone)]
pub struct ClientCircuit {
    pub cohort_id: u32,
    pub t_start: u32,
    pub t_end: u32,
    /// `[R_1, R_2, R_3]` relay identifiers this circuit was set up through.
    pub relay_ids: [u32; HOPS],
    /// `[R_1, R_2, R_3]` authenticated `OperatorId`s bound into this circuit.
    pub relay_operators: [OperatorId; HOPS],
    /// `[R_1, R_2, R_3]` static Decaf448 public keys used to freshly re-seal each hop's `FS_wire` per tick.
    pub relay_pks: [Decaf448Point; HOPS],
    keys_fwd: [[u8; 32]; HOPS],
    keys_bwd: [[u8; 32]; HOPS],
    preauth_keys: [[u8; 32]; HOPS],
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
        self.worker_key.zeroize();
    }
}

impl ClientCircuit {
    /// Construct a 1-RTT Decaf448 Sphinx setup request for 3 relays' public keys, optionally
    /// embedding one relay-bound Mode A `DRGSTMP1` [`EpochPass`] inside each hop's encrypted envelope.
    pub fn build_sphinx_setup(
        relay_ids: [u32; HOPS],
        relay_pks: &[Decaf448Point; HOPS],
        worker_id: u32,
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        epoch_passes: Option<&[EpochPass; HOPS]>,
    ) -> Result<PendingSphinxSetup, HornetError> {
        Self::build_sphinx_setup_with_operators(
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

    /// Construct a 1-RTT Decaf448 Sphinx setup request verified against a bonded [`EpochDirectory`]:
    /// verifies each relay's `NodeDescriptor` (`ROLE_ONION_RELAY`), its Ed448 signature binding its
    /// Decaf448 Sphinx public key, and cohort diversity (3 distinct bonded operators across 3 distinct
    /// ASN/TEE domain buckets).
    pub fn build_sphinx_setup_directory(
        directory: &EpochDirectory,
        relay_ids: [u32; HOPS],
        relay_descriptors: &[NodeDescriptor; HOPS],
        relay_pks: &[Decaf448Point; HOPS],
        relay_pk_sigs: &[Ed448Signature; HOPS],
        worker_id: u32,
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        epoch_passes: Option<&[EpochPass; HOPS]>,
    ) -> Result<PendingSphinxSetup, HornetError> {
        let mut ops = [OperatorId([0u8; 32]); HOPS];
        for i in 0..HOPS {
            verify_relay_sphinx_pk(&relay_descriptors[i], relay_ids[i], &relay_pks[i], &relay_pk_sigs[i])?;
            let entry = directory
                .get(&relay_descriptors[i].operator_id)
                .ok_or(HornetError::RelayDirectoryRejected)?;
            if entry.descriptor != relay_descriptors[i] {
                return Err(HornetError::RelayDirectoryRejected);
            }
            ops[i] = relay_descriptors[i].operator_id;
        }
        directory
            .verify_cohort_diversity(&ops, ROLE_ONION_RELAY, HOPS, 1, 1)
            .map_err(|_| HornetError::RelayDirectoryRejected)?;
        Self::build_sphinx_setup_with_operators(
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

    fn build_sphinx_setup_with_operators(
        relay_ids: [u32; HOPS],
        relay_operators: [OperatorId; HOPS],
        relay_pks: &[Decaf448Point; HOPS],
        worker_id: u32,
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        epoch_passes: Option<&[EpochPass; HOPS]>,
    ) -> Result<PendingSphinxSetup, HornetError> {
        if t_end <= t_start {
            return Err(HornetError::InvalidTickRange { t_start, t_end });
        }
        for pk in relay_pks {
            if pk.is_identity() {
                return Err(HornetError::InvalidAlphaPoint);
            }
        }
        let mut rng = OsRng;
        let x = Decaf448Scalar::random(&mut rng);
        let mut x_run = x;
        let mut alpha = Decaf448Point::mul_base(&x).compress().0;
        let alpha_0 = alpha;

        let mut keys = [[0u8; 32]; HOPS];
        let mut enc_metas: [Vec<u8>; HOPS] = Default::default();

        for i in 0..HOPS {
            let shared = Zeroizing::new(relay_pks[i].scalar_mul(&x_run).compress().0);
            let k_i = derive_setup_key(&shared, &alpha);
            keys[i] = k_i;
            let blind = derive_blind_scalar(&alpha, &shared);
            x_run = x_run.mul(&blind);
            alpha = Decaf448Point::mul_base(&x_run).compress().0;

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
            let mut pt = Vec::with_capacity(
                SETUP_META_LEN + if epoch_passes.is_some() { EPOCH_PASS_WIRE_BYTES } else { 0 },
            );
            pt.extend_from_slice(&meta.encode());
            if let Some(passes) = epoch_passes {
                pt.extend_from_slice(&passes[i].to_bytes());
            }

            let mut nonce = [0u8; 12];
            rng.fill_bytes(&mut nonce);
            let cipher = ChaCha20Poly1305::new((&k_i).into());
            let aad = setup_aad(b"DRGHOR02/SETUP", relay_ids[i]);
            let tag = cipher
                .encrypt_in_place_detached(Nonce::from_slice(&nonce), &aad, &mut pt)
                .map_err(|_| HornetError::CryptoError)?;
            let mut wire = Vec::with_capacity(12 + pt.len() + 16);
            wire.extend_from_slice(&nonce);
            wire.extend_from_slice(&pt);
            wire.extend_from_slice(tag.as_slice());
            enc_metas[i] = wire;
        }
        x_run.zeroize();

        Ok(PendingSphinxSetup {
            cohort_id,
            t_start,
            t_end,
            relay_ids,
            relay_operators,
            relay_pks: *relay_pks,
            alpha_0,
            enc_metas,
            keys,
        })
    }

    /// Complete 1-RTT Sphinx setup directly against 3 in-process [`RelayNode`]s (without stamps),
    /// binding an end-to-end client<->worker shared `worker_key`.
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
        let pks = [relays[0].pk, relays[1].pk, relays[2].pk];
        let pending = Self::build_sphinx_setup_with_operators(
            ids, ops, &pks, worker_id, cohort_id, t_start, t_end, None,
        )?;
        let mut cur_alpha = pending.alpha_0;
        let mut replies = [[0u8; SETUP_REPLY_SEALED_LEN]; HOPS];
        for i in 0..HOPS {
            let out = relays[i].process_sphinx_setup(&cur_alpha, &pending.enc_metas[i])?;
            cur_alpha = out.next_alpha;
            replies[i] = out.encrypted_reply;
        }
        pending.finalize_with_worker_key(&replies, worker_key)
    }

    /// Complete 1-RTT Sphinx setup against 3 in-process [`RelayNode`]s authenticated against a
    /// bonded [`EpochDirectory`] (`ROLE_ONION_RELAY`, 3 distinct operators & ASN/TEE buckets).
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
        let pks = [relays[0].pk, relays[1].pk, relays[2].pk];
        let sigs = [
            relays[0].sign_sphinx_pk(),
            relays[1].sign_sphinx_pk(),
            relays[2].sign_sphinx_pk(),
        ];
        let pending = Self::build_sphinx_setup_directory(
            directory, ids, &descs, &pks, &sigs, worker_id, cohort_id, t_start, t_end, None,
        )?;
        let mut cur_alpha = pending.alpha_0;
        let mut replies = [[0u8; SETUP_REPLY_SEALED_LEN]; HOPS];
        for i in 0..HOPS {
            let out = relays[i].process_sphinx_setup(&cur_alpha, &pending.enc_metas[i])?;
            cur_alpha = out.next_alpha;
            replies[i] = out.encrypted_reply;
        }
        pending.finalize_with_worker_key(&replies, worker_key)
    }

    /// Complete 1-RTT Sphinx setup directly against 3 in-process [`RelayNode`]s (without stamps).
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

    /// Complete 1-RTT Sphinx setup with per-hop Mode A `DRGSTMP1` [`EpochPass`] verification and
    /// an end-to-end client<->worker shared `worker_key`.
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
        let pks = [relays[0].pk, relays[1].pk, relays[2].pk];
        let pending = Self::build_sphinx_setup_with_operators(
            ids,
            ops,
            &pks,
            worker_id,
            cohort_id,
            t_start,
            t_end,
            Some(passes),
        )?;
        let mut cur_alpha = pending.alpha_0;
        let mut replies = [[0u8; SETUP_REPLY_SEALED_LEN]; HOPS];
        for i in 0..HOPS {
            let out = relays[i].process_sphinx_setup_with_pass(
                &cur_alpha,
                &pending.enc_metas[i],
                verifiers[i],
            )?;
            cur_alpha = out.next_alpha;
            replies[i] = out.encrypted_reply;
        }
        pending.finalize_with_worker_key(&replies, worker_key)
    }

    /// Complete 1-RTT Sphinx setup with per-hop Mode A `DRGSTMP1` [`EpochPass`] verification.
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

    /// Bind an established end-to-end client<->worker shared session key onto this circuit.
    pub fn with_worker_key(mut self, worker_key: [u8; 32]) -> Self {
        self.worker_key = worker_key;
        self
    }

    /// Access the circuit's end-to-end client<->worker shared key.
    pub fn worker_key(&self) -> &[u8; 32] {
        &self.worker_key
    }

    pub(crate) fn keys_bwd(&self) -> &[[u8; 32]; HOPS] {
        &self.keys_bwd
    }

    pub(crate) fn preauth_keys(&self) -> &[[u8; 32]; HOPS] {
        &self.preauth_keys
    }

    /// Seal `plaintext` end-to-end under `self.worker_key` for `(tick_id, self.cohort_id)` so
    /// exit relay `R_3` sees only uniform `ChaCha20-Poly1305` ciphertext.
    pub fn seal_worker_payload(
        &self,
        tick_id: u64,
        plaintext: &[u8],
    ) -> Result<Vec<u8>, HornetError> {
        seal_worker_payload(&self.worker_key, tick_id, self.cohort_id, plaintext)
    }

    /// Open and authenticate an end-to-end worker payload sealed under `self.worker_key`.
    pub fn open_worker_payload(
        &self,
        tick_id: u64,
        sealed: &[u8],
    ) -> Result<Vec<u8>, HornetError> {
        open_worker_payload(&self.worker_key, tick_id, self.cohort_id, sealed)
    }

    /// Encrypt `plaintext` end-to-end under `self.worker_key` (`ChaCha20-Poly1305` bound to
    /// `(tick_id, cohort_id)`) and wrap it in a 3-hop active-tagging-immune forward onion.
    ///
    /// Exit relay `R_3` unwraps the 3 hop layers to uniform ciphertext (`plaintext.len() + 28 B`)
    /// and cannot inspect application data, cover tags, or embedded `SurbEnvelope` reply keys.
    pub fn build_forward_e2e(
        &self,
        tick_id: u64,
        plaintext: &[u8],
    ) -> Result<ForwardPacket, HornetError> {
        let sealed = self.seal_worker_payload(tick_id, plaintext)?;
        Ok(self.build_forward(tick_id, &sealed))
    }

    /// Build a raw 3-hop active-tagging-immune forward packet for `tick_id`.
    ///
    /// Low-level primitive: exit relay `R_3` receives `payload_final` after stripping hop 2.
    /// Callers transmitting confidential single-circuit payloads or embedded [`SurbEnvelope`]s
    /// MUST encrypt `payload_final` end-to-end under `worker_key` (via [`Self::build_forward_e2e`],
    /// [`crate::conveyor::EpochLockedPacer`], or [`crate::coded::CodedMultiCircuitConveyor`]).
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

        // Single-allocation in-place 3-layer AEAD onion build (eliminates 3 extra heap allocs & copies).
        let mut buf = Vec::with_capacity(REST + payload_final.len());
        let mut p0_pre = pad_0_dec;
        chacha_aead_ks(&self.keys_fwd[2], &n2, 0, &mut p0_pre);
        let mut p1_pre = pad_1;
        chacha_aead_ks(&self.keys_fwd[2], &n2, S as u32, &mut p1_pre);
        buf.extend_from_slice(&p0_pre);
        buf.extend_from_slice(&p1_pre);
        buf.extend_from_slice(payload_final);

        // Layer 2 (R_3): encrypts [p0_pre || p1_pre || payload_final] -> buf[REST..] is now ct_2.
        let c2 = ChaCha20Poly1305::new((&self.keys_fwd[2]).into());
        let tau_2 = c2
            .encrypt_in_place_detached(Nonce::from_slice(&n2), &aad, &mut buf)
            .expect("enc L2");

        // Layer 1 (R_2): overwrite header slots with [seal_fs_wire(fs_2) || tau_2 || flags || pad_0_dec].
        let wire_fs2 = seal_fs_wire(
            &self.relay_pks[2],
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

        // Layer 0 (R_1): shift enc_slot_2 (buf[0..S]) into buf[S..REST] and write freshly sealed slot_1.
        let wire_fs1 = seal_fs_wire(
            &self.relay_pks[1],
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
            &self.relay_pks[0],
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

    /// Build a raw `552 B` `SURB-AHDR` return onion header and its starting IV `iv_2`.
    pub fn build_surb(&self, tick_id: u64) -> ([u8; BWD_AHDR_LEN], [u8; 12]) {
        build_surb_from_bwd_hops(
            &self.relay_pks,
            &self.preauth_keys,
            &self.keys_bwd,
            &self.fs_bwd,
            tick_id,
            self.cohort_id,
        )
    }

    /// Build a self-contained [`SurbEnvelope`] (`596 B`) with a fresh ephemeral end-to-end
    /// `ChaCha20-Poly1305` reply key and return `(envelope_for_worker, local_state)`.
    pub fn build_surb_envelope(&self, tick_id: u64) -> (SurbEnvelope, SurbState) {
        let (ahdr_bwd, iv_2) = self.build_surb(tick_id);
        let mut reply_key = [0u8; 32];
        OsRng.fill_bytes(&mut reply_key);
        let env = SurbEnvelope {
            ahdr_bwd,
            iv_2,
            reply_key,
        };
        let state = SurbState {
            tick_id,
            iv_2,
            reply_key,
        };
        (env, state)
    }

    /// Strip the 3 backward relay ChaCha20 layers from a raw `BackwardPacket` payload in place.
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

    /// Strip the 3 backward relay layers AND verify + decrypt the worker's end-to-end AEAD reply.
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
}

// ============================================================================
// KDF, Nonce Derivation & RFC 8439 Keystream Helpers
// ============================================================================

/// Canonical `pq_root` digest binding a relay's `id` and `Decaf448` Sphinx public key when no
/// external PQ root is supplied.
pub fn relay_sphinx_pq_root(relay_id: u32, pk: &Decaf448Point) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"DRGHOR02/RELAY_PQ_ROOT");
    h.update(&relay_id.to_le_bytes());
    h.update(pk.compress().as_bytes());
    *h.finalize().as_bytes()
}

fn relay_sphinx_pk_msg(relay_id: u32, operator_id: &OperatorId, pk: &Decaf448Point) -> [u8; 17 + 4 + 32 + ALPHA_LEN] {
    let mut out = [0u8; 17 + 4 + 32 + ALPHA_LEN];
    out[..17].copy_from_slice(b"DRGHOR02/RELAY_PK");
    out[17..21].copy_from_slice(&relay_id.to_le_bytes());
    out[21..53].copy_from_slice(operator_id.as_bytes());
    out[53..].copy_from_slice(pk.compress().as_bytes());
    out
}

/// Verify a relay's `NodeDescriptor` (`ROLE_ONION_RELAY`) and its Ed448 signature binding its
/// `Decaf448` Sphinx public key.
pub fn verify_relay_sphinx_pk(
    descriptor: &NodeDescriptor,
    relay_id: u32,
    pk: &Decaf448Point,
    sig: &Ed448Signature,
) -> Result<(), HornetError> {
    descriptor
        .verify_descriptor()
        .map_err(|_| HornetError::InvalidRelayDescriptor)?;
    if (descriptor.roles_mask & ROLE_ONION_RELAY) != ROLE_ONION_RELAY {
        return Err(HornetError::InvalidRelayDescriptor);
    }
    if pk.is_identity() {
        return Err(HornetError::InvalidAlphaPoint);
    }
    let msg = relay_sphinx_pk_msg(relay_id, &descriptor.operator_id, pk);
    descriptor
        .ed448_pk
        .verify_ctx_strict(PROTOCOL_TAG, &msg, sig)
        .map_err(|_| HornetError::InvalidRelayDescriptor)
}

/// Derive a 32-byte end-to-end client<->worker session key ([`ClientCircuit::worker_key`]) via
/// cofactor-free Decaf448 Diffie-Hellman, rejecting identity points. Both sides call this with
/// `(my_sk, peer_pk, worker_id)` to establish a shared key invisible to all relays.
pub fn derive_worker_session_key_dh(
    my_sk: &Decaf448Scalar,
    peer_pk: &Decaf448Point,
    worker_id: u32,
) -> Result<[u8; 32], HornetError> {
    if peer_pk.is_identity() {
        return Err(HornetError::InvalidAlphaPoint);
    }
    let shared = peer_pk.scalar_mul(my_sk);
    if shared.is_identity() {
        return Err(HornetError::InvalidAlphaPoint);
    }
    let mut shared_bytes = shared.compress().0;
    let mut h = blake3::Hasher::new();
    h.update(b"DRGHOR02/WORKER_SESSION_KEY/v1");
    h.update(&worker_id.to_le_bytes());
    h.update(&shared_bytes);
    shared_bytes.zeroize();
    Ok(*h.finalize().as_bytes())
}

/// Establish a single-hop forwarding segment at `relay` using the **standard** Decaf448 Sphinx
/// setup RPC (`relay.process_sphinx_setup` or `relay.process_sphinx_setup_with_pass` when
/// `pass_ctx` is provided) with uniform random `alpha` and standard `SetupMeta`, so `relay`
/// observes zero cover-specific setup RPCs distinguishable from normal client circuits.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub(crate) fn setup_single_hop_sphinx(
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
    if relay.pk.is_identity() {
        return Err(HornetError::InvalidAlphaPoint);
    }
    let mut rng = OsRng;
    let mut x = Decaf448Scalar::random(&mut rng);
    let alpha = Decaf448Point::mul_base(&x).compress().0;
    let shared = Zeroizing::new(relay.pk.scalar_mul(&x).compress().0);
    x.zeroize();
    let k_setup = Zeroizing::new(derive_setup_key(&shared, &alpha));

    let meta = SetupMeta {
        cohort_id,
        t_start,
        t_end,
        next_hop_id,
        prev_hop_id,
    };
    let mut pt = Vec::with_capacity(
        SETUP_META_LEN + if pass_ctx.is_some() { EPOCH_PASS_WIRE_BYTES } else { 0 },
    );
    pt.extend_from_slice(&meta.encode());
    if let Some((pass, _)) = &pass_ctx {
        pt.extend_from_slice(&pass.to_bytes());
    }
    let mut nonce = [0u8; 12];
    rng.fill_bytes(&mut nonce);
    let cipher = ChaCha20Poly1305::new((&*k_setup).into());
    let aad = setup_aad(b"DRGHOR02/SETUP", relay.id);
    let tag = cipher
        .encrypt_in_place_detached(Nonce::from_slice(&nonce), &aad, &mut pt)
        .map_err(|_| HornetError::CryptoError)?;
    let mut enc_meta = Vec::with_capacity(12 + pt.len() + 16);
    enc_meta.extend_from_slice(&nonce);
    enc_meta.extend_from_slice(&pt);
    enc_meta.extend_from_slice(tag.as_slice());

    let out = match pass_ctx {
        Some((_, verifier)) => relay.process_sphinx_setup_with_pass(&alpha, &enc_meta, verifier)?,
        None => relay.process_sphinx_setup(&alpha, &enc_meta)?,
    };
    let enc = &out.encrypted_reply;
    let r_nonce = Nonce::from_slice(&enc[..12]);
    let mut reply_pt = Zeroizing::new([0u8; SETUP_REPLY_PT_LEN]);
    reply_pt.copy_from_slice(&enc[12..12 + SETUP_REPLY_PT_LEN]);
    let r_tag = Tag::from_slice(&enc[12 + SETUP_REPLY_PT_LEN..]);
    let r_aad = setup_aad(b"DRGHOR02/REPLY", relay.id);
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
    h.update(b"DRGHOR02/WORKER_E2E_FWD_KEY/v1");
    h.update(&tick_id.to_le_bytes());
    h.update(&cohort_id.to_le_bytes());
    Zeroizing::new(*h.finalize().as_bytes())
}

#[inline]
fn worker_e2e_aad(tick_id: u64, cohort_id: u32) -> [u8; 38] {
    let mut out = [0u8; 38];
    out[..26].copy_from_slice(b"DRGHOR02/WORKER_E2E_FWD/v1");
    out[26..34].copy_from_slice(&tick_id.to_le_bytes());
    out[34..38].copy_from_slice(&cohort_id.to_le_bytes());
    out
}

/// Seal a forward payload end-to-end under `worker_key` (`ChaCha20-Poly1305` with a per-tick
/// derived key, fresh random 96-bit nonce, and AAD binding `(tick_id, cohort_id)`).
///
/// Output format: `nonce[12] || ciphertext[plaintext.len()] || tag[16]`, uniform pseudorandom bytes
/// of length `plaintext.len() + WORKER_E2E_OVERHEAD`. Exit relay `R_3` learns 0 bits of plaintext.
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

/// Verify and decrypt an end-to-end forward payload sealed by [`seal_worker_payload`].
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

/// Generate a fresh OS-random Decaf448 end-to-end worker/gateway keypair `(sk, pk)`.
pub fn generate_worker_keypair() -> (Decaf448Scalar, Decaf448Point) {
    let sk = Decaf448Scalar::random(&mut OsRng);
    let pk = Decaf448Point::mul_base(&sk);
    (sk, pk)
}

fn worker_sealed_key(
    shared: &[u8; DECAF448_LEN],
    ephem_pk: &[u8; DECAF448_LEN],
    worker_pk: &[u8; DECAF448_LEN],
    tick_id: u64,
    cohort_id: u32,
) -> Zeroizing<[u8; 32]> {
    let mut h = blake3::Hasher::new();
    h.update(b"DRGHOR02/WORKER_SEALED_KEY/v1");
    h.update(shared);
    h.update(ephem_pk);
    h.update(worker_pk);
    h.update(&tick_id.to_le_bytes());
    h.update(&cohort_id.to_le_bytes());
    Zeroizing::new(*h.finalize().as_bytes())
}

fn worker_sealed_aad(
    tick_id: u64,
    cohort_id: u32,
    ephem_pk: &[u8; DECAF448_LEN],
    worker_pk: &[u8; DECAF448_LEN],
) -> [u8; 29 + 8 + 4 + 2 * DECAF448_LEN] {
    let mut aad = [0u8; 29 + 8 + 4 + 2 * DECAF448_LEN];
    aad[..29].copy_from_slice(b"DRGHOR02/WORKER_SEALED_AAD/v1");
    aad[29..37].copy_from_slice(&tick_id.to_le_bytes());
    aad[37..41].copy_from_slice(&cohort_id.to_le_bytes());
    aad[41..41 + DECAF448_LEN].copy_from_slice(ephem_pk);
    aad[41 + DECAF448_LEN..].copy_from_slice(worker_pk);
    aad
}

/// Stateless multi-client anonymous sealed-box encryption to a worker/gateway Decaf448 public key
/// `worker_pk` (`56 B` ephemeral Decaf448 point `e * G` + `ChaCha20-Poly1305` ciphertext + `16 B`
/// tag). Each call samples a fresh ephemeral scalar so exit relay `R_3` can neither read payloads
/// nor link cells across ticks or clients, while the worker decrypts in `O(1)` with zero per-client
/// state. Under DDH on Decaf448, output is computationally indistinguishable from a fresh uniform
/// random Decaf448 point followed by uniform random bytes.
pub fn seal_worker_payload_anonymous(
    worker_pk: &Decaf448Point,
    tick_id: u64,
    cohort_id: u32,
    plaintext: &[u8],
) -> Result<Vec<u8>, HornetError> {
    if worker_pk.is_identity() {
        return Err(HornetError::InvalidAlphaPoint);
    }
    let mut e = Decaf448Scalar::random(&mut OsRng);
    let ephem_pk = Decaf448Point::mul_base(&e).compress().0;
    let mut shared = worker_pk.scalar_mul(&e).compress().0;
    e.zeroize();
    let worker_pk_bytes = worker_pk.compress().0;
    let key = worker_sealed_key(&shared, &ephem_pk, &worker_pk_bytes, tick_id, cohort_id);
    shared.zeroize();
    let aad = worker_sealed_aad(tick_id, cohort_id, &ephem_pk, &worker_pk_bytes);
    let cipher = ChaCha20Poly1305::new((&*key).into());
    let nonce = [0u8; 12];
    let mut out = Vec::with_capacity(WORKER_SEALED_OVERHEAD + plaintext.len());
    out.extend_from_slice(&ephem_pk);
    out.extend_from_slice(plaintext);
    let tag = cipher
        .encrypt_in_place_detached((&nonce).into(), &aad, &mut out[DECAF448_LEN..])
        .map_err(|_| HornetError::CryptoError)?;
    out.extend_from_slice(tag.as_slice());
    Ok(out)
}

/// Verify and decrypt an anonymous sealed-box forward payload created by
/// [`seal_worker_payload_anonymous`].
pub fn open_worker_payload_anonymous(
    worker_sk: &Decaf448Scalar,
    worker_pk: &Decaf448Point,
    tick_id: u64,
    cohort_id: u32,
    sealed: &[u8],
) -> Result<Vec<u8>, HornetError> {
    if worker_pk.is_identity() || sealed.len() < WORKER_SEALED_OVERHEAD {
        return Err(HornetError::WorkerPayloadAuthFailed);
    }
    let mut ephem_pk = [0u8; DECAF448_LEN];
    ephem_pk.copy_from_slice(&sealed[..DECAF448_LEN]);
    let ephem_pt = CompressedDecaf448(ephem_pk)
        .decompress()
        .ok_or(HornetError::WorkerPayloadAuthFailed)?;
    if ephem_pt.is_identity() {
        return Err(HornetError::WorkerPayloadAuthFailed);
    }
    let mut shared = ephem_pt.scalar_mul(worker_sk).compress().0;
    let worker_pk_bytes = worker_pk.compress().0;
    let key = worker_sealed_key(&shared, &ephem_pk, &worker_pk_bytes, tick_id, cohort_id);
    shared.zeroize();
    let aad = worker_sealed_aad(tick_id, cohort_id, &ephem_pk, &worker_pk_bytes);
    let cipher = ChaCha20Poly1305::new((&*key).into());
    let nonce = [0u8; 12];
    let ct_end = sealed.len() - WORKER_E2E_TAG_LEN;
    let tag = Tag::from_slice(&sealed[ct_end..]);
    let mut pt = sealed[DECAF448_LEN..ct_end].to_vec();
    if cipher
        .decrypt_in_place_detached((&nonce).into(), &aad, &mut pt, tag)
        .is_err()
    {
        pt.zeroize();
        return Err(HornetError::WorkerPayloadAuthFailed);
    }
    Ok(pt)
}

fn derive_setup_key(shared: &[u8; ALPHA_LEN], alpha: &[u8; ALPHA_LEN]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"DRGHOR02/SETUP_KEY");
    h.update(shared);
    h.update(alpha);
    *h.finalize().as_bytes()
}

fn derive_hop_fwd_key(k_setup: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_keyed(k_setup);
    h.update(b"DRGHOR02/HOP_FWD_KEY/v1");
    *h.finalize().as_bytes()
}

fn derive_hop_bwd_key(k_setup: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new_keyed(k_setup);
    h.update(b"DRGHOR02/HOP_BWD_KEY/v1");
    *h.finalize().as_bytes()
}

/// Derive a per-tick, per-direction 128-bit PRF deduplication token from the hop's direction key.
#[inline]
pub(crate) fn derive_tick_slot_token(k_dir: &[u8; 32], dir: u8, tick_id: u64) -> [u8; 16] {
    let mut h = blake3::Hasher::new_keyed(k_dir);
    h.update(b"DRGHOR02/TICK_TOKEN");
    h.update(&[dir]);
    h.update(&tick_id.to_le_bytes());
    let digest = h.finalize();
    let mut out = [0u8; 16];
    out.copy_from_slice(&digest.as_bytes()[..16]);
    out
}

#[inline]
fn preauth_cookie_key(sv: &[u8; 32], relay_id: u32) -> [u8; 32] {
    let mut h = blake3::Hasher::new_keyed(sv);
    h.update(b"DRGHOR02/FS_PREAUTH_KEY/v1");
    h.update(&relay_id.to_le_bytes());
    *h.finalize().as_bytes()
}

#[inline]
fn fs_wire_preauth_tag(
    cookie_key: &[u8; 32],
    dir: u8,
    tick_id: u64,
    cohort_id: u32,
    iv: &[u8; 12],
    wire_body: &[u8],
) -> [u8; FS_PREAUTH_TAG_LEN] {
    let mut h = blake3::Hasher::new_keyed(cookie_key);
    h.update(b"DRGHOR02/FS_PREAUTH/v1");
    h.update(&[dir]);
    h.update(&tick_id.to_le_bytes());
    h.update(&cohort_id.to_le_bytes());
    h.update(iv);
    h.update(wire_body);
    let digest = h.finalize();
    let mut out = [0u8; FS_PREAUTH_TAG_LEN];
    out.copy_from_slice(&digest.as_bytes()[..FS_PREAUTH_TAG_LEN]);
    out
}

#[inline]
fn tags_equal_ct(a: &[u8; FS_PREAUTH_TAG_LEN], b: &[u8]) -> bool {
    if b.len() != FS_PREAUTH_TAG_LEN {
        return false;
    }
    let mut diff = 0u8;
    for i in 0..FS_PREAUTH_TAG_LEN {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

fn fs_wire_key(
    shared: &[u8; DECAF448_LEN],
    ephem_pk: &[u8; DECAF448_LEN],
    relay_pk: &[u8; DECAF448_LEN],
    dir: u8,
    tick_id: u64,
    cohort_id: u32,
    iv: &[u8; 12],
) -> Zeroizing<[u8; 32]> {
    let mut h = blake3::Hasher::new();
    h.update(b"DRGHOR02/FS_WIRE_KEY/v1");
    h.update(shared);
    h.update(ephem_pk);
    h.update(relay_pk);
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
    ephem_pk: &[u8; DECAF448_LEN],
    relay_pk: &[u8; DECAF448_LEN],
) -> [u8; 23 + 1 + 8 + 4 + 12 + 2 * DECAF448_LEN] {
    let mut aad = [0u8; 23 + 1 + 8 + 4 + 12 + 2 * DECAF448_LEN];
    aad[..23].copy_from_slice(b"DRGHOR02/FS_WIRE_AAD/v1");
    aad[23] = dir;
    aad[24..32].copy_from_slice(&tick_id.to_le_bytes());
    aad[32..36].copy_from_slice(&cohort_id.to_le_bytes());
    aad[36..48].copy_from_slice(iv);
    aad[48..48 + DECAF448_LEN].copy_from_slice(ephem_pk);
    aad[48 + DECAF448_LEN..].copy_from_slice(relay_pk);
    aad
}

/// Freshly re-seal an `SV_i`-authenticated `FSHeader` for the wire under a CSPRNG ephemeral
/// Decaf448 scalar `r_{i,tick}` to `relay_pk`, prefixed with an `O(1)` stateless epoch-rotated
/// symmetric pre-screen MAC under `preauth_key`:
/// `preauth_tag (16 B) || E_{i,tick} (56 B) || ChaCha20Poly1305_{BLAKE3(r_{i,tick} * relay_pk || hop_aad)}(fs_sealed)`.
///
/// Under Decaf448 DDH and BLAKE3-PRF, every tick, cover frame, and `SurbEnvelope` emits a
/// computationally indistinguishable wire `FS` (zero circuit-linkability bits even to another
/// authenticated client knowing `preauth_key`), while `R_i` rejects unauthenticated floods in
/// `O(1)` symmetric time before touching Decaf448 arithmetic.
#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn seal_fs_wire(
    relay_pk: &Decaf448Point,
    preauth_key: &[u8; 32],
    fs_sealed: &[u8; FS_SEALED_LEN],
    dir: u8,
    tick_id: u64,
    cohort_id: u32,
    iv: &[u8; 12],
) -> Result<[u8; FS_WIRE_LEN], HornetError> {
    if relay_pk.is_identity() {
        return Err(HornetError::InvalidAlphaPoint);
    }
    let mut r = Decaf448Scalar::random(&mut OsRng);
    let ephem_pk = Decaf448Point::mul_base(&r).compress().0;
    let mut shared = relay_pk.scalar_mul(&r).compress().0;
    r.zeroize();
    let relay_pk_bytes = relay_pk.compress().0;
    let key = fs_wire_key(&shared, &ephem_pk, &relay_pk_bytes, dir, tick_id, cohort_id, iv);
    shared.zeroize();
    let aad = fs_wire_aad(dir, tick_id, cohort_id, iv, &ephem_pk, &relay_pk_bytes);
    let cipher = ChaCha20Poly1305::new((&*key).into());
    let nonce = [0u8; 12];
    let mut out = [0u8; FS_WIRE_LEN];
    {
        let body = &mut out[FS_PREAUTH_TAG_LEN..];
        body[..DECAF448_LEN].copy_from_slice(&ephem_pk);
        body[DECAF448_LEN..DECAF448_LEN + FS_SEALED_LEN].copy_from_slice(fs_sealed);
        let tag = cipher
            .encrypt_in_place_detached(
                (&nonce).into(),
                &aad,
                &mut body[DECAF448_LEN..DECAF448_LEN + FS_SEALED_LEN],
            )
            .map_err(|_| HornetError::CryptoError)?;
        body[DECAF448_LEN + FS_SEALED_LEN..].copy_from_slice(tag.as_slice());
    }
    let preauth = fs_wire_preauth_tag(
        preauth_key,
        dir,
        tick_id,
        cohort_id,
        iv,
        &out[FS_PREAUTH_TAG_LEN..],
    );
    out[..FS_PREAUTH_TAG_LEN].copy_from_slice(&preauth);
    Ok(out)
}

fn derive_blind_scalar(alpha: &[u8; ALPHA_LEN], shared: &[u8; ALPHA_LEN]) -> Decaf448Scalar {
    let mut h = blake3::Hasher::new();
    h.update(b"DRGHOR02/BLIND");
    h.update(alpha);
    h.update(shared);
    let mut wide = [0u8; 112];
    h.finalize_xof().fill(&mut wide);
    let scalar = Decaf448Scalar::from_bytes_mod_order_wide(&wide);
    wide.zeroize();
    scalar
}

#[inline]
fn setup_aad(tag: &[u8; 14], relay_id: u32) -> [u8; 18] {
    let mut out = [0u8; 18];
    out[..14].copy_from_slice(tag);
    out[14..18].copy_from_slice(&relay_id.to_le_bytes());
    out
}

/// Construct a raw `552 B` `SURB-AHDR` return header and starting IV from 3 hop relay public keys,
/// pre-screen cookie keys, backward keys, and `SV_i`-sealed `FSHeader^{bwd}` segments (shared by
/// real circuits and cover return pools). Each hop's wire `FS` is freshly re-sealed under a fresh
/// CSPRNG Decaf448 scalar and tagged with its epoch-rotated symmetric pre-screen MAC.
///
/// Built Sphinx-style from the last hop (`R_1`) outwards: each hop's header MAC covers exactly the
/// bytes that hop will receive, including the deterministic `BPAD` padding appended by the hops
/// before it.
pub(crate) fn build_surb_from_bwd_hops(
    relay_pks: &[Decaf448Point; HOPS],
    preauth_keys: &[[u8; 32]; HOPS],
    keys: &[[u8; 32]; HOPS],
    fs_bwd: &[[u8; FS_SEALED_LEN]; HOPS],
    tick_id: u64,
    cohort_id: u32,
) -> ([u8; BWD_AHDR_LEN], [u8; 12]) {
    const S: usize = BWD_SLOT_LEN;
    const MAC_AT: usize = FS_WIRE_LEN;
    const COVER_AT: usize = FS_WIRE_LEN + BWD_MAC_LEN;

    let mut iv_2 = [0u8; 12];
    OsRng.fill_bytes(&mut iv_2);
    let iv_1 = derive_next_iv(&keys[2], &iv_2);
    let iv_0 = derive_next_iv(&keys[1], &iv_1);

    let mut ks_2 = [0u8; 2 * S];
    ChaCha20::new((&keys[2]).into(), (&bwd_nonce(tick_id, &iv_2)).into()).apply_keystream(&mut ks_2);
    let mut ks_1 = [0u8; 2 * S];
    ChaCha20::new((&keys[1]).into(), (&bwd_nonce(tick_id, &iv_1)).into()).apply_keystream(&mut ks_1);
    let pad_2 = prg_pad_bwd(&keys[2], tick_id, &iv_2);
    let pad_1 = prg_pad_bwd(&keys[1], tick_id, &iv_1);

    // Header as received by R_1: [seal_fs_wire(fs_0) | beta_0 | flags | pad_2 ^ ks_1[S..] | pad_1].
    let wire_fs0 = seal_fs_wire(
        &relay_pks[0],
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
    for j in 0..S {
        h0[S + j] = pad_2[j] ^ ks_1[S + j];
    }
    h0[2 * S..].copy_from_slice(&pad_1);
    let beta_0 = bwd_header_mac(&keys[0], tick_id, &iv_0, &h0[COVER_AT..]);
    h0[MAC_AT..COVER_AT].copy_from_slice(&beta_0);

    // Header as received by R_2: [seal_fs_wire(fs_1) | beta_1 | flags | slot_0 ^ ks_1[..S] | pad_2].
    let wire_fs1 = seal_fs_wire(
        &relay_pks[1],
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
    for j in 0..S {
        h1[S + j] = h0[j] ^ ks_1[j];
    }
    h1[2 * S..].copy_from_slice(&pad_2);
    let beta_1 = bwd_header_mac(&keys[1], tick_id, &iv_1, &h1[COVER_AT..]);
    h1[MAC_AT..COVER_AT].copy_from_slice(&beta_1);

    // Header as received by R_3: [seal_fs_wire(fs_2) | beta_2 | flags | (slot_1 || slot_0 ^ ks_1[..S]) ^ ks_2].
    let wire_fs2 = seal_fs_wire(
        &relay_pks[2],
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
    for j in 0..2 * S {
        ahdr[S + j] = h1[j] ^ ks_2[j];
    }
    let beta_2 = bwd_header_mac(&keys[2], tick_id, &iv_2, &ahdr[COVER_AT..]);
    ahdr[MAC_AT..COVER_AT].copy_from_slice(&beta_2);
    (ahdr, iv_2)
}

/// Fill the first slot's header MAC of a backward header whose remaining bytes are already final
/// (used for single-hop cover frames injected toward `R_1`).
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
    h.update(b"DRGHOR02/BMAC");
    h.update(&tick_id.to_le_bytes());
    h.update(iv);
    h.update(covered);
    let mut out = [0u8; BWD_MAC_LEN];
    out.copy_from_slice(&h.finalize().as_bytes()[..BWD_MAC_LEN]);
    out
}

/// Construct a fresh 3-hop cover [`SurbEnvelope`] with OS-random `iv_2` and `reply_key`.
pub(crate) fn build_surb_envelope_from_bwd_hops(
    relay_pks: &[Decaf448Point; HOPS],
    preauth_keys: &[[u8; 32]; HOPS],
    keys: &[[u8; 32]; HOPS],
    fs_bwd: &[[u8; FS_SEALED_LEN]; HOPS],
    tick_id: u64,
    cohort_id: u32,
) -> SurbEnvelope {
    let (ahdr_bwd, iv_2) =
        build_surb_from_bwd_hops(relay_pks, preauth_keys, keys, fs_bwd, tick_id, cohort_id);
    let mut reply_key = [0u8; 32];
    OsRng.fill_bytes(&mut reply_key);
    SurbEnvelope {
        ahdr_bwd,
        iv_2,
        reply_key,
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
    h.update(b"DRGHOR02/SURB_E2E_NONCE");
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
    out[..16].copy_from_slice(b"DRGHOR02/SURBE2E");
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
    // RFC 8439 ChaCha20-Poly1305 reserves block 0 (64 B) for the Poly1305 one-time key.
    c.seek(64u32 + byte_offset);
    c.apply_keystream(buf);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stamps::{BlindRsaMint, StampMsg, StampTier, TierMintKeys};

    #[test]
    fn three_hop_forward_backward_surb_and_sv_rotation() {
        let mut relays = [RelayNode::new(1), RelayNode::new(2), RelayNode::new(3)];
        let worker_id = 999u32;
        let circuit = ClientCircuit::setup(&relays, worker_id, 42, 0, 1024).unwrap();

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
        assert_ne!(iv0, iv1, "IV must unlink across hops");
        assert_eq!(relays[1].process_forward_in_place(&mut pkt, &mut seen[1]).unwrap(), 3);
        let iv2 = pkt.iv;
        assert_ne!(iv1, iv2);
        assert_eq!(relays[2].process_forward_in_place(&mut pkt, &mut seen[2]).unwrap(), worker_id);
        assert_eq!(pkt.payload, msg);

        // Rotate SV_e -> SV_{e-1} on all relays: existing circuit MUST still work during grace window!
        for r in &mut relays {
            r.rotate_sv();
        }
        let mut pkt_grace = circuit.build_forward(11, &msg);
        for (i, r) in relays.iter().enumerate() {
            seen[i].reset_tick();
            r.process_forward_in_place(&mut pkt_grace, &mut seen[i]).unwrap();
        }
        assert_eq!(pkt_grace.payload, msg);

        // A second SV rotation drops SV_{e-1}: old FS must now be rejected.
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

        // 1-bit payload flip by colluding R_1 is caught deterministically at honest R_2
        // AND does NOT burn Alice's slot_token_id for tick 15!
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
        assert_eq!(seen[1].len_in_tick(), 0, "failed AEAD must not burn dedup token");

        // 1-bit flags flip is ALSO caught by authenticated flags AAD.
        let mut flag_flip = circuit.build_forward(15, &msg);
        flag_flip.ahdr[FS_WIRE_LEN + 16] ^= 0x80;
        let mut seen_f = TickDedupSet::with_capacity(32);
        assert_eq!(
            relays[0].process_forward_in_place(&mut flag_flip, &mut seen_f),
            Err(HornetError::ActiveTaggingRejected)
        );

        // Honest packet at tick 15 STILL succeeds at R_2 (since tagged did not burn slot)!
        let mut honest = circuit.build_forward(15, &msg);
        let mut seen_r0_fresh = TickDedupSet::with_capacity(32);
        relays[0].process_forward_in_place(&mut honest, &mut seen_r0_fresh).unwrap();
        relays[1].process_forward_in_place(&mut honest, &mut seen[1]).unwrap();
        relays[2].process_forward_in_place(&mut honest, &mut seen[2]).unwrap();
        assert_eq!(honest.payload, msg);

        // Same-tick duplicate slot flood MUST be rejected.
        let mut flood = circuit.build_forward(15, &msg);
        assert_eq!(
            relays[0].process_forward_in_place(&mut flood, &mut seen_r0_fresh),
            Err(HornetError::DuplicateSlotInTick)
        );

        // Out-of-range ticks (< t_start and >= t_end) rejected.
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
        let (surb, state) = circuit.build_surb_envelope(12);
        let surb_rt = SurbEnvelope::from_bytes(&surb.to_bytes()).unwrap();
        assert_eq!(surb_rt.to_bytes().len(), SURB_ENVELOPE_LEN);

        let reply_plain = b"private dead-drop slot payload".to_vec();
        let mut bwd = surb_rt.seal_reply(12, 3, &reply_plain);
        assert_eq!(relays[2].process_backward_in_place(&mut bwd).unwrap(), 20);
        assert_eq!(relays[1].process_backward_in_place(&mut bwd).unwrap(), 10);
        assert_eq!(relays[0].process_backward_in_place(&mut bwd).unwrap(), 0);

        let got = circuit.open_surb_reply(&state, &bwd).unwrap();
        assert_eq!(got, reply_plain);

        // 1-bit tamper on return path caught by E2E Poly1305 tag!
        let mut bad_bwd = bwd;
        bad_bwd.payload[0] ^= 0x01;
        assert_eq!(
            circuit.open_surb_reply(&state, &bad_bwd),
            Err(HornetError::SurbReplyAuthFailed)
        );
    }

    /// Envelope length is checked before any curve arithmetic: a malformed envelope is refused as
    /// such even when `alpha` is not a valid Decaf448 encoding.
    #[test]
    fn sphinx_setup_rejects_malformed_envelopes_before_curve_work() {
        let relay = RelayNode::new(4);
        let mint = crate::stamps::BlindRsaMint::keygen_from_seed([0x31u8; 32]);
        let mut verifier = RelayStampVerifier::new(
            4,
            1,
            TierMintKeys::single(StampTier::ConveyorEpochPass, mint.public_key().clone()),
            64,
            1024,
        );
        let bad_alpha = [0xffu8; ALPHA_LEN];
        for len in [0usize, 27, 12 + SETUP_META_LEN + 15, 12 + SETUP_META_LEN + 17, 4096] {
            assert_eq!(
                relay.process_sphinx_setup(&bad_alpha, &vec![0u8; len]).err(),
                Some(HornetError::SetupMetaTruncated),
                "len {len}"
            );
        }
        let no_pass = vec![0u8; 12 + SETUP_META_LEN + 16];
        assert_eq!(
            relay.process_sphinx_setup_with_pass(&bad_alpha, &no_pass, &mut verifier).err(),
            Some(HornetError::MissingEpochPass)
        );
        let with_pass = vec![0u8; 12 + SETUP_META_LEN + EPOCH_PASS_WIRE_BYTES + 16];
        assert_eq!(
            relay.process_sphinx_setup_with_pass(&bad_alpha, &with_pass, &mut verifier).err(),
            Some(HornetError::InvalidAlphaPoint)
        );
    }

    #[test]
    fn sphinx_setup_enforces_mode_a_epoch_passes() {
        let mint = BlindRsaMint::keygen_from_seed([0x99u8; 32]);
        let pk = mint.public_key().clone();
        let pass_keys = TierMintKeys::single(StampTier::ConveyorEpochPassMedium, pk.clone());
        let relays = [RelayNode::new(1), RelayNode::new(2), RelayNode::new(3)];
        let mut v0 = RelayStampVerifier::new(1, 50, pass_keys.clone(), 64, 1024);
        let mut v1 = RelayStampVerifier::new(2, 50, pass_keys.clone(), 64, 1024);
        let mut v2 = RelayStampVerifier::new(3, 50, pass_keys.clone(), 64, 1024);

        let mk_pass = |rid: u32| {
            mint.issue_epoch_pass(&StampMsg::random(
                50,
                rid,
                StampTier::ConveyorEpochPassMedium,
            ))
            .unwrap()
        };
        let passes = [mk_pass(1), mk_pass(2), mk_pass(3)];

        // Requesting 513 ticks with a 512-tick Medium pass MUST fail before burning passes!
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

        // Requesting 512 ticks succeeds and spends each relay's pass exactly once.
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

        // Reusing the same passes fails with DoubleSpend at R_1.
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
    fn sphinx_setup_bounds_t_start_within_current_tick_lead_window() {
        let mint = BlindRsaMint::keygen_from_seed([0x9Au8; 32]);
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

        // t_start < current_tick (99 < 100) rejected without spending passes!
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
        // t_start > current_tick + max_epoch_lead (117 > 116) rejected without spending passes!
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

        // t_start == current_tick + max_epoch_lead (116) succeeds cleanly!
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

    /// A worker (or the exit relay) that plants a tag in a later hop's slot of the return header
    /// must be caught by the next honest relay, so a colluding entry relay never sees it.
    #[test]
    fn backward_header_tag_is_rejected_at_next_relay() {
        const S: usize = BWD_SLOT_LEN;
        const FLAGS: usize = FS_WIRE_LEN + BWD_MAC_LEN;
        let relays = [RelayNode::new(51), RelayNode::new(52), RelayNode::new(53)];
        let circuit = ClientCircuit::setup(&relays, 9, 12, 0, 100).unwrap();

        // Honest reply routes and opens; R_1 sees all-zero flags.
        let (surb, state) = circuit.build_surb_envelope(40);
        let mut bwd = surb.seal_reply(40, 12, b"honest");
        relays[2].process_backward_in_place(&mut bwd).unwrap();
        relays[1].process_backward_in_place(&mut bwd).unwrap();
        assert_eq!(bwd.ahdr[FLAGS..S], [0u8; 4]);
        relays[0].process_backward_in_place(&mut bwd).unwrap();
        assert_eq!(circuit.open_surb_reply(&state, &bwd).unwrap(), b"honest".to_vec());

        // Worker-side tags: R_1's flags, R_1's FS, R_2's flags, R_3's own flags, iv.
        for pos in [2 * S + FLAGS, 2 * S, S + FLAGS, S + 7, FLAGS] {
            let (surb, _) = circuit.build_surb_envelope(41);
            let mut p = surb.seal_reply(41, 12, b"tagged");
            p.ahdr[pos] ^= 0x5a;
            assert_eq!(
                relays[2].process_backward_in_place(&mut p),
                Err(HornetError::ActiveTaggingRejected),
                "tag at header byte {pos} must die at R_3"
            );
        }

        // Exit-relay tag on R_1's flags after honest unwrapping: R_2 rejects it.
        let (surb, _) = circuit.build_surb_envelope(42);
        let mut p = surb.seal_reply(42, 12, b"r3-tag");
        relays[2].process_backward_in_place(&mut p).unwrap();
        p.ahdr[S + FLAGS] ^= 0x01;
        assert_eq!(
            relays[1].process_backward_in_place(&mut p),
            Err(HornetError::ActiveTaggingRejected)
        );

        // Re-aiming a SURB at another tick (iv adjusted so R_3's keystream nonce is unchanged).
        // Wire-masked `FS` binds `(tick_id, cohort_id, iv)`, so re-aiming is rejected immediately.
        let (surb, _) = circuit.build_surb_envelope(43);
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

        // A rejected tagged copy does not burn the circuit's per-tick dedup slot.
        let mut seen = TickDedupSet::with_capacity(8);
        let (surb, state) = circuit.build_surb_envelope(45);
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
    fn backward_surb_replay_rejected_within_tick_and_allowed_next_tick() {
        let relays = [RelayNode::new(10), RelayNode::new(20), RelayNode::new(30)];
        let circuit = ClientCircuit::setup(&relays, 777, 12, 100, 200).unwrap();
        let (surb_100, state_100) = circuit.build_surb_envelope(100);
        let bwd = surb_100.try_seal_reply(100, 12, b"reply-100").unwrap();

        let mut seen_r3 = TickDedupSet::with_capacity(8);
        let mut seen_r2 = TickDedupSet::with_capacity(8);
        let mut seen_r1 = TickDedupSet::with_capacity(8);

        let mut first = bwd.clone();
        assert_eq!(relays[2].process_backward_in_place_dedup(&mut first, &mut seen_r3).unwrap(), 20);
        assert_eq!(relays[1].process_backward_in_place_dedup(&mut first, &mut seen_r2).unwrap(), 10);
        assert_eq!(relays[0].process_backward_in_place_dedup(&mut first, &mut seen_r1).unwrap(), 0);
        assert_eq!(circuit.open_surb_reply(&state_100, &first).unwrap(), b"reply-100");

        // Replaying the same backward SURB in tick 100 MUST be rejected at R_3.
        let mut replay = bwd;
        assert_eq!(
            relays[2].process_backward_in_place_dedup(&mut replay, &mut seen_r3),
            Err(HornetError::DuplicateSlotInTick)
        );

        // Next tick resets the dedup set and accepts a fresh SURB on the same circuit.
        seen_r3.reset_tick();
        let (surb_101, _state_101) = circuit.build_surb_envelope(101);
        let mut next = surb_101.try_seal_reply(101, 12, b"reply-101").unwrap();
        assert_eq!(relays[2].process_backward_in_place_dedup(&mut next, &mut seen_r3).unwrap(), 20);
    }

    #[test]
    fn decaf448_directory_setup_enforces_roles_signatures_and_asn_diversity() {
        use dregg_id::node::{DirectoryEntry, ROLE_DROPLET_STRIP};

        let relays = [RelayNode::new(101), RelayNode::new(102), RelayNode::new(103)];
        let entries: Vec<DirectoryEntry> = relays
            .iter()
            .map(|r| DirectoryEntry {
                descriptor: r.descriptor,
                bonded_dregg: 1_000,
                mlkem768_ek: None,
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

        // Identity alpha (all zeros = compressed Decaf448 identity) MUST be rejected.
        let dummy_meta = vec![0u8; 12 + SETUP_META_LEN + 16];
        assert_eq!(
            relays[0].process_sphinx_setup(&[0u8; ALPHA_LEN], &dummy_meta).err(),
            Some(HornetError::InvalidAlphaPoint)
        );

        // Tampered Sphinx PK signature MUST be rejected.
        let ids = [relays[0].id, relays[1].id, relays[2].id];
        let descs = [relays[0].descriptor, relays[1].descriptor, relays[2].descriptor];
        let pks = [relays[0].pk, relays[1].pk, relays[2].pk];
        let mut bad_sigs = [
            relays[0].sign_sphinx_pk(),
            relays[1].sign_sphinx_pk(),
            relays[2].sign_sphinx_pk(),
        ];
        bad_sigs[1].0[0] ^= 0x01;
        assert_eq!(
            ClientCircuit::build_sphinx_setup_directory(
                &dir, ids, &descs, &pks, &bad_sigs, 777, 9, 0, 128, None,
            )
            .err(),
            Some(HornetError::InvalidRelayDescriptor)
        );

        // Two relays sharing the same ASN violate cohort diversity (max_per_domain_bucket = 1).
        let sk_dup = Ed448SigningKey::generate();
        let dup_domain = relays[0].descriptor.domain;
        let dup_relay = RelayNode::with_identity(
            104,
            &sk_dup,
            X448Secret::generate().public_key(),
            [0u8; 32],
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

        // Relay missing ROLE_ONION_RELAY cannot construct a RelayNode via with_descriptor.
        let sk_wrong = Ed448SigningKey::generate();
        let wrong_desc = NodeDescriptor::sign_descriptor(
            &sk_wrong,
            X448Secret::generate().public_key(),
            [0u8; 32],
            [0x11u8; 32],
            ExecutionDomain::BareMetal { asn: 65000, operator_tag: [0x22u8; 16] },
            ROLE_DROPLET_STRIP,
            0,
        );
        assert_eq!(
            RelayNode::with_descriptor(200, &sk_wrong, wrong_desc, Decaf448Scalar::random(&mut OsRng)).err(),
            Some(HornetError::InvalidRelayDescriptor)
        );
    }

    #[test]
    fn per_tick_prf_dedup_tokens_and_ephemeral_decaf448_fs_unlink_across_ticks_and_directions() {
        let relays = [RelayNode::new(11), RelayNode::new(12), RelayNode::new(13)];
        let circuit = ClientCircuit::setup(&relays, 999, 7, 10, 50).unwrap();
        let mut work = Vec::new();

        let mut p_t10 = circuit.build_forward(10, b"tick-10");
        let mut p_t11 = circuit.build_forward(11, b"tick-11");

        // Adversary knowing public wire fields (dir, tick_id, cohort_id, iv) and even the legacy
        // public XOF mask formula can recover ZERO matching prefix between tick 10 and tick 11 at
        // any hop because every hop's wire FS is freshly re-sealed under a fresh CSPRNG Decaf448
        // ephemeral point `E_{i,tick}` + ChaCha20Poly1305(BLAKE3(r_{i,tick} * relay_pk_i || ...)).
        let legacy_public_unmask = |wire: &[u8], dir: u8, tick: u64, cohort: u32, iv: &[u8; 12]| {
            let mut h = blake3::Hasher::new();
            h.update(b"DRGHOR02/FS_WIRE_MASK/v1");
            h.update(&[dir]);
            h.update(&tick.to_le_bytes());
            h.update(&cohort.to_le_bytes());
            h.update(iv);
            let mut mask = vec![0u8; wire.len()];
            h.finalize_xof().fill(&mut mask);
            wire.iter().zip(mask).map(|(&a, b)| a ^ b).collect::<Vec<u8>>()
        };

        for hop in 0..HOPS {
            let fs10 = &p_t10.ahdr[..FS_WIRE_LEN];
            let fs11 = &p_t11.ahdr[..FS_WIRE_LEN];
            // Distinct pre-screen MACs and ephemeral Decaf448 points E_{hop, 10} != E_{hop, 11}.
            assert_ne!(&fs10[..FS_PREAUTH_TAG_LEN], &fs11[..FS_PREAUTH_TAG_LEN]);
            assert_ne!(
                &fs10[FS_PREAUTH_TAG_LEN..FS_PREAUTH_TAG_LEN + DECAF448_LEN],
                &fs11[FS_PREAUTH_TAG_LEN..FS_PREAUTH_TAG_LEN + DECAF448_LEN]
            );
            // Distinct ciphertext/tag bodies.
            assert_ne!(
                &fs10[FS_PREAUTH_TAG_LEN + DECAF448_LEN..],
                &fs11[FS_PREAUTH_TAG_LEN + DECAF448_LEN..]
            );
            // Neither raw wire bytes nor legacy-unmasked bytes match `circuit.fs_fwd[hop]` or each other.
            let unmasked10 = legacy_public_unmask(fs10, 0, p_t10.tick_id, p_t10.cohort_id, &p_t10.iv);
            let unmasked11 = legacy_public_unmask(fs11, 0, p_t11.tick_id, p_t11.cohort_id, &p_t11.iv);
            assert_ne!(unmasked10[..8], unmasked11[..8]);
            assert!(!fs10.windows(16).any(|w| w == &circuit.fs_fwd[hop][..16]));
            assert!(!fs11.windows(16).any(|w| w == &circuit.fs_fwd[hop][..16]));

            let (_, tok10) = relays[hop].process_forward_scratch_untracked(&mut p_t10, &mut work).unwrap();
            let (_, tok11) = relays[hop].process_forward_scratch_untracked(&mut p_t11, &mut work).unwrap();
            assert_ne!(tok10, tok11, "hop {hop} dedup tokens must be distinct per tick");
        }

        // Two SURB envelopes from the exact same circuit also have distinct fresh ephemeral points
        // and share zero common prefix even when public (dir, tick_id, cohort_id, iv_2) are known.
        let (surb_a, _) = circuit.build_surb_envelope(10);
        let (surb_b, _) = circuit.build_surb_envelope(11);
        assert_ne!(
            &surb_a.ahdr_bwd[FS_PREAUTH_TAG_LEN..FS_PREAUTH_TAG_LEN + DECAF448_LEN],
            &surb_b.ahdr_bwd[FS_PREAUTH_TAG_LEN..FS_PREAUTH_TAG_LEN + DECAF448_LEN]
        );
        assert_ne!(&surb_a.ahdr_bwd[..FS_WIRE_LEN], &surb_b.ahdr_bwd[..FS_WIRE_LEN]);
        let s_unm_a = legacy_public_unmask(&surb_a.ahdr_bwd[..FS_WIRE_LEN], 1, 10, circuit.cohort_id, &surb_a.iv_2);
        let s_unm_b = legacy_public_unmask(&surb_b.ahdr_bwd[..FS_WIRE_LEN], 1, 11, circuit.cohort_id, &surb_b.iv_2);
        assert_ne!(s_unm_a[..8], s_unm_b[..8]);

        // Re-binding a valid FS_wire across a different tick, cohort, or IV MUST fail outer AEAD.
        let mut rebound = circuit.build_forward(10, b"rebind");
        rebound.cohort_id = circuit.cohort_id + 1;
        assert_eq!(
            relays[0].process_forward_scratch_untracked(&mut rebound, &mut work),
            Err(HornetError::FsAuthFailed)
        );

        // Forward and backward hop keys and dedup tokens must be completely independent on the same tick.
        assert_ne!(circuit.keys_fwd, circuit.keys_bwd);
        let tok_r3_fwd_t10 = derive_tick_slot_token(&circuit.keys_fwd[2], 0, 10);
        let tok_r3_bwd_t10 = derive_tick_slot_token(&circuit.keys_bwd[2], 1, 10);
        assert_ne!(tok_r3_fwd_t10, tok_r3_bwd_t10);
    }

    #[test]
    fn worker_e2e_forward_encryption_hides_plaintext_from_exit_relay_and_rejects_tamper() {
        let relays = [RelayNode::new(21), RelayNode::new(22), RelayNode::new(23)];
        let worker_key = [0xA7u8; 32];
        let circuit = ClientCircuit::setup_with_worker_key(&relays, 999, 5, 0, 100, worker_key).unwrap();
        let (surb, state) = circuit.build_surb_envelope(12);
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

        // Exit relay R_3 sees only ciphertext of length plaintext.len() + WORKER_E2E_OVERHEAD:
        // neither the prompt bytes nor the SURB reply_key appear in the clear!
        assert_eq!(pkt.payload.len(), plaintext.len() + WORKER_E2E_OVERHEAD);
        assert!(!pkt.payload.windows(12).any(|w| w == b"CONFIDENTIAL"));
        assert!(!pkt.payload.windows(32).any(|w| w == state.reply_key.as_slice()));

        // Worker opens cleanly with the shared worker_key and recovers the SURB + prompt.
        let opened = open_worker_payload(&worker_key, 12, 5, &pkt.payload).unwrap();
        assert_eq!(opened, plaintext);

        // Wrong worker key, wrong tick, wrong cohort, all-zero key, or 1-bit exit tamper MUST fail.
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
        let (worker_sk, worker_pk) = generate_worker_keypair();
        let (_other_sk, other_pk) = generate_worker_keypair();
        let msg = b"ANONYMOUS_DEAD_DROP_SECRET_AND_SURB_KEY";
        let sealed = seal_worker_payload_anonymous(&worker_pk, 7, 19, msg).unwrap();
        assert_eq!(sealed.len(), msg.len() + WORKER_SEALED_OVERHEAD);
        assert!(!sealed.windows(9).any(|w| w == b"ANONYMOUS"));
        assert_eq!(
            open_worker_payload_anonymous(&worker_sk, &worker_pk, 7, 19, &sealed).unwrap(),
            msg
        );
        // Identity public key is rejected.
        assert_eq!(
            seal_worker_payload_anonymous(&Decaf448Point::IDENTITY, 7, 19, msg),
            Err(HornetError::InvalidAlphaPoint)
        );
        // Wrong tick, cohort, key, or 1-bit tamper in ephem_pk / ct MUST fail.
        assert_eq!(
            open_worker_payload_anonymous(&worker_sk, &worker_pk, 8, 19, &sealed),
            Err(HornetError::WorkerPayloadAuthFailed)
        );
        assert_eq!(
            open_worker_payload_anonymous(&worker_sk, &worker_pk, 7, 20, &sealed),
            Err(HornetError::WorkerPayloadAuthFailed)
        );
        assert_eq!(
            open_worker_payload_anonymous(&worker_sk, &other_pk, 7, 19, &sealed),
            Err(HornetError::WorkerPayloadAuthFailed)
        );
        let mut flipped_ct = sealed.clone();
        flipped_ct[DECAF448_LEN] ^= 0x01;
        assert_eq!(
            open_worker_payload_anonymous(&worker_sk, &worker_pk, 7, 19, &flipped_ct),
            Err(HornetError::WorkerPayloadAuthFailed)
        );
        let mut flipped_pk = sealed;
        flipped_pk[0] ^= 0x01;
        assert_eq!(
            open_worker_payload_anonymous(&worker_sk, &worker_pk, 7, 19, &flipped_pk),
            Err(HornetError::WorkerPayloadAuthFailed)
        );
    }

    #[test]
    fn fs_wire_preauth_cookie_gates_decaf448_scalar_mul_and_rotates_with_sv() {
        let mut relays = [RelayNode::new(71), RelayNode::new(72), RelayNode::new(73)];
        let circuit = ClientCircuit::setup(&relays, 999, 17, 0, 200).unwrap();
        let mut seen = [
            TickDedupSet::with_capacity(16),
            TickDedupSet::with_capacity(16),
            TickDedupSet::with_capacity(16),
        ];

        // Precompute valid compressed non-identity Decaf448 points so every flood packet would
        // trigger an expensive variable-base scalar multiplication without the O(1) cookie gate.
        let valid_pts: [[u8; DECAF448_LEN]; 4] = std::array::from_fn(|_| {
            Decaf448Point::mul_base(&Decaf448Scalar::random(&mut OsRng))
                .compress()
                .0
        });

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
            payload: vec![0xBBu8; 64],
        };

        for i in 0..5_000u64 {
            let pt = &valid_pts[(i as usize) % valid_pts.len()];
            fwd_flood.iv[..8].copy_from_slice(&i.to_le_bytes());
            fwd_flood.ahdr[..8].copy_from_slice(&i.wrapping_mul(0x9E37_79B9_7F4A_7C15).to_le_bytes());
            fwd_flood.ahdr[FS_PREAUTH_TAG_LEN..FS_PREAUTH_TAG_LEN + DECAF448_LEN]
                .copy_from_slice(pt);
            assert_eq!(
                relays[0].process_forward_in_place(&mut fwd_flood, &mut seen[0]),
                Err(HornetError::FsAuthFailed)
            );

            bwd_flood.iv[..8].copy_from_slice(&(i + 10_000).to_le_bytes());
            bwd_flood.ahdr[..8].copy_from_slice(&i.wrapping_mul(0xBF58_476D_1CE4_E5B9).to_le_bytes());
            bwd_flood.ahdr[FS_PREAUTH_TAG_LEN..FS_PREAUTH_TAG_LEN + DECAF448_LEN]
                .copy_from_slice(pt);
            assert_eq!(
                relays[0].process_backward_in_place(&mut bwd_flood),
                Err(HornetError::FsAuthFailed)
            );
        }

        // All 10,000 unauthenticated flood packets died at the symmetric cookie with ZERO curve ops!
        assert_eq!(relays[0].fs_scalar_mul_ops(), 0);
        assert_eq!(relays[0].fs_preauth_rejected(), 10_000);

        // 1-bit tamper on an authentic packet's ephemeral point or iv also dies before curve work.
        let mut tampered_ephem = circuit.build_forward(10, b"cookie-tamper");
        tampered_ephem.ahdr[FS_PREAUTH_TAG_LEN] ^= 0x01;
        assert_eq!(
            relays[0].process_forward_in_place(&mut tampered_ephem, &mut seen[0]),
            Err(HornetError::FsAuthFailed)
        );
        let mut tampered_iv = circuit.build_forward(10, b"cookie-tamper-iv");
        tampered_iv.iv[0] ^= 0x01;
        assert_eq!(
            relays[0].process_forward_in_place(&mut tampered_iv, &mut seen[0]),
            Err(HornetError::FsAuthFailed)
        );
        assert_eq!(relays[0].fs_scalar_mul_ops(), 0);
        assert_eq!(relays[0].fs_preauth_rejected(), 10_002);

        // Valid forward and backward SURB packets succeed cleanly before SV rotation.
        let mut valid_fwd = circuit.build_forward(10, b"pre-rot-fwd");
        for i in 0..HOPS {
            relays[i]
                .process_forward_in_place(&mut valid_fwd, &mut seen[i])
                .unwrap();
        }
        assert_eq!(valid_fwd.payload, b"pre-rot-fwd");
        let (surb10, state10) = circuit.build_surb_envelope(10);
        let mut valid_bwd = surb10.seal_reply(10, 17, b"pre-rot-bwd");
        for i in (0..HOPS).rev() {
            relays[i].process_backward_in_place(&mut valid_bwd).unwrap();
        }
        assert_eq!(circuit.open_surb_reply(&state10, &valid_bwd).unwrap(), b"pre-rot-bwd");
        assert_eq!(relays[0].fs_scalar_mul_ops(), 2);
        assert_eq!(relays[0].fs_preauth_rejected(), 10_002);

        // After 1 SV rotation (epoch rollover grace): existing circuit MUST still succeed!
        for r in &mut relays {
            r.rotate_sv();
        }
        for s in &mut seen {
            s.reset_tick();
        }
        let mut grace_fwd = circuit.build_forward(11, b"grace-fwd");
        for i in 0..HOPS {
            relays[i]
                .process_forward_in_place(&mut grace_fwd, &mut seen[i])
                .unwrap();
        }
        assert_eq!(grace_fwd.payload, b"grace-fwd");
        let (surb11, state11) = circuit.build_surb_envelope(11);
        let mut grace_bwd = surb11.seal_reply(11, 17, b"grace-bwd");
        for i in (0..HOPS).rev() {
            relays[i].process_backward_in_place(&mut grace_bwd).unwrap();
        }
        assert_eq!(circuit.open_surb_reply(&state11, &grace_bwd).unwrap(), b"grace-bwd");
        assert_eq!(relays[0].fs_scalar_mul_ops(), 4);
        assert_eq!(relays[0].fs_preauth_rejected(), 10_002);

        // After a 2nd SV rotation: old cookie key is evicted -> rejected BEFORE Decaf448 scalar mul!
        relays[0].rotate_sv();
        seen[0].reset_tick();
        let mut expired_fwd = circuit.build_forward(12, b"expired-fwd");
        assert_eq!(
            relays[0].process_forward_in_place(&mut expired_fwd, &mut seen[0]),
            Err(HornetError::FsAuthFailed)
        );
        let (surb12, _) = circuit.build_surb_envelope(12);
        let mut expired_bwd = surb12.seal_reply(12, 17, b"expired-bwd");
        relays[2].process_backward_in_place(&mut expired_bwd).unwrap();
        relays[1].process_backward_in_place(&mut expired_bwd).unwrap();
        assert_eq!(
            relays[0].process_backward_in_place(&mut expired_bwd),
            Err(HornetError::FsAuthFailed)
        );
        assert_eq!(relays[0].fs_scalar_mul_ops(), 4);
        assert_eq!(relays[0].fs_preauth_rejected(), 10_004);

        // A newly set-up circuit receives the rotated cookie key and succeeds cleanly.
        let fresh_circuit = ClientCircuit::setup(&relays, 999, 17, 12, 200).unwrap();
        let mut fresh_fwd = fresh_circuit.build_forward(12, b"fresh-after-rot");
        for i in 0..HOPS {
            seen[i].reset_tick();
            relays[i]
                .process_forward_in_place(&mut fresh_fwd, &mut seen[i])
                .unwrap();
        }
        assert_eq!(fresh_fwd.payload, b"fresh-after-rot");
        assert_eq!(relays[0].fs_scalar_mul_ops(), 5);
    }

    #[test]
    fn relay_live_tick_advances_from_clock_and_authenticated_packets_only() {
        // 1. Packet-driven monotonic advancement (no external clock attached):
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

        // Tampered packet claiming tick 50 MUST NOT advance current_tick!
        let mut tampered = circuit.build_forward(50, b"tampered");
        tampered.payload[0] ^= 0x01;
        assert_eq!(
            relays[0].process_forward_in_place(&mut tampered, &mut seen[0]),
            Err(HornetError::ActiveTaggingRejected)
        );
        assert_eq!(relays[0].current_tick(), 0);

        // Authentic forward packet at tick 40 advances all 3 relays (and clones!) to 40.
        let mut fwd40 = circuit.build_forward(40, b"fwd-40");
        for i in 0..HOPS {
            relays[i]
                .process_forward_in_place(&mut fwd40, &mut seen[i])
                .unwrap();
            assert_eq!(relays[i].current_tick(), 40);
        }
        assert_eq!(r0_clone.current_tick(), 40);

        // Authentic backward SURB at tick 45 advances all 3 relays to 45.
        let (surb45, state45) = circuit.build_surb_envelope(45);
        let mut bwd45 = surb45.seal_reply(45, 7, b"bwd-45");
        for i in (0..HOPS).rev() {
            relays[i].process_backward_in_place(&mut bwd45).unwrap();
            assert_eq!(relays[i].current_tick(), 45);
        }
        assert_eq!(circuit.open_surb_reply(&state45, &bwd45).unwrap(), b"bwd-45");

        // process_sphinx_setup now enforces t_start >= live current_tick (45)!
        assert_eq!(
            ClientCircuit::setup(&relays, 999, 7, 44, 100).err(),
            Some(HornetError::StartTickOutOfBounds {
                t_start: 44,
                current_tick: 45,
                max_epoch_lead: DEFAULT_MAX_EPOCH_LEAD,
            })
        );
        assert!(ClientCircuit::setup(&relays, 999, 7, 45, 100).is_ok());

        // 2. Authoritative external tick clock attached via with_tick_clock:
        let clk = Arc::new(AtomicU64::new(20));
        let clocked: [RelayNode; HOPS] = std::array::from_fn(|i| {
            let c = clk.clone();
            RelayNode::new(91 + i as u32).with_tick_clock(move || c.load(Ordering::Acquire))
        });
        assert_eq!(clocked[0].current_tick(), 20);
        let c_clk = ClientCircuit::setup(&clocked, 999, 9, 20, 200).unwrap();

        // Early authentic (now + 1) packet at tick 21 MUST NOT push clocked relay ahead of clock!
        let mut early21 = c_clk.build_forward(21, b"early-21");
        let mut s_clk = [
            TickDedupSet::with_capacity(8),
            TickDedupSet::with_capacity(8),
            TickDedupSet::with_capacity(8),
        ];
        for i in 0..HOPS {
            clocked[i]
                .process_forward_in_place(&mut early21, &mut s_clk[i])
                .unwrap();
            assert_eq!(clocked[i].current_tick(), 20);
        }

        // Advancing the clock to 30 immediately enforces t_start >= 30 at Sphinx setup.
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
}
