// SPDX-License-Identifier: AGPL-3.0-or-later
//! `DRGSTMP2`: Post-quantum, ROS-immune, relay-bound unlinkable `$DREGG` bandwidth micro-stamps.
//!
//! ## Cryptographic Design
//! - **Zero Classical Primitives (100% Post-Quantum, ROS-Immune):**
//!   Replaces Blind RSA-2048 with a hash-based Merkle-anonymous credential backed by a
//!   single-source Lean 4 `SlabCircuit` (`PanZk.Authmesh.OnionStampSlabEmit`, embedded as
//!   [`ONION_STAMP_D16_SLBC`]) and NIST FIPS 204 `ML-DSA-44` batch-root signatures
//!   (`qsag_cred::fips204_ntt`). Because blind issuance is a single non-interactive commitment
//!   admission (`leaf = TurboSHAKE256("DRGSTMP2/LEAF/v1" || epoch || relay_tier || auth_ticks || secret)`)
//!   with zero linear interactive blind rounds, concurrent issuance has no ROS / Wagner `k`-tree
//!   problem.
//! - **Blind Relay-Binding & Public Tier Pricing (Zero Cross-Relay Spend, Zero Mint Leak):**
//!   The client commits `(epoch, relay_id, tier, auth_ticks, secret)` into `leaf` before sending
//!   only the 50-byte `leaf` digest to the mint. The mint learns `0` bits about `relay_id`,
//!   `secret`, or `nullifier`, admits `leaf` into its depth-16 (`65,536`-slot) `TurboSHAKE256`
//!   batch Merkle tree for `(epoch, tier)`, and signs
//!   `"DRGSTMP2/BATCH_ROOT/v1" || epoch || tier || authorized_ticks || batch_id || root` under
//!   that tier's distinct FIPS 204 `ML-DSA-44` key in [`TierMintKeys`] (which refuses any public
//!   key shared across tiers).
//! - **Unlinkable Zero-Knowledge Spend (128-bit QROM Soundness):**
//!   At spend time the client reveals only `(root, batch_id, root_sig, nullifier, zk_proof)` where
//!   `nullifier = TurboSHAKE256("DRGSTMP2/NULLIF/v1" || epoch || relay_tier || auth_ticks || secret)`
//!   and `zk_proof` is a `SlabCircuitProof` (`BinZkProfile::Standard128`, `ZkPcsMode::Uniform`)
//!   proving that a hidden 256-bit `secret` and 16-level Merkle path open to `root` and derive
//!   `nullifier` under the public `(epoch, relay_id, tier, auth_ticks)`. By the Lean theorems
//!   `onionStamp_batch_sound`, `onionStamp_distinct_nullifiers_collision`, and
//!   `onionStamp_cross_context_collision`, a stamp can be spent at most once, strictly at its
//!   committed `(epoch, relay_id, tier, authorized_ticks)`.
//! - **Two Spend Modes:**
//!   - **Mode A ([`EpochPass`]):** Verified once during 1-RTT post-quantum setup, authorizing up
//!     to `authorized_ticks = tier.max_authorized_ticks()` sealed inside `FS_i` (`0` asymmetric or
//!     ZK ops on steady-state conveyor ticks).
//!   - **Mode B ([`BlindStamp`]):** Stateless per-packet stamp (`auth_ticks = 0`) attached inside
//!     an onion layer for single-shot dead-drop PIR pickups or ad-hoc droplets.
//!
//! ## A spent stamp is an Authmesh grant
//!
//! What a stamp's proof proves is the public statement of an Authmesh grant ([`stamp_grant`]),
//! presented in zero knowledge:
//!
//! - **root**: the mint, as the principal of the tier's `ML-DSA-44` key
//!   ([`PqMintPublicKey::principal`], `PrincipalGenesis::of_key`);
//! - **holder**: the anonymous bearer, one fixed principal no presenter chooses
//!   ([`stamp_bearer`]). A holder derived from the nullifier would be chosen by whoever grinds
//!   secrets, and a holder equal to the root acts for the root on every object;
//! - **scope**: one object, this relay's bandwidth in this epoch ([`relay_bandwidth`]): the
//!   relay id names the bushel and the epoch the instance, so a stamp for one relay or epoch
//!   covers no other;
//! - **operations**: the bit of its tier;
//! - **slice**: `[0, authorized_ticks)` for a [`EpochPass`], `[0, 1)` (one packet) for a
//!   [`BlindStamp`];
//! - **expiry**: its epoch; no third-party caveats.
//!
//! [`RelayStampVerifier`] decides acceptance with `dregg_authmesh`, whose decisions are
//! compiled from `PanZk.Authmesh.Decision` and proved equal to the kernel
//! (`PanZk.Authmesh.DecisionSound`): `AuthCtx::of_grant` at the relay's own object and epoch,
//! then `acts_for(tier)` is the mint exactly when the stamp is for this relay, this epoch and
//! this tier (`covers64`, `permits64`, `live64`), and `Meter::debit` admits the ticks asked for
//! exactly when they are positive and within the slice (`debit64`). The relay asks those
//! questions about the statement before it pays for the proof, and accepts only when the
//! signature and the proof verify too: they are what answers for the grant's issuance. The
//! nullifier table is the consumed set of these one-shot presentations.
//!
//! What stays outside Authmesh is policy data, not authority: the tier-to-ticks price table
//! ([`StampTier::max_authorized_ticks`], a public parameter of the mint, checked as part of
//! issuance) and the relay's own ceiling on the passes it serves
//! ([`RelayStampVerifier::with_max_epoch_pass_ticks`]).

use std::collections::BTreeMap;
use std::fmt;
use std::sync::{Mutex, OnceLock};

use dregg_authmesh::{AuthCtx, AuthGrant, GrantScope, Meter, PrincipalGenesis, PrincipalId, Target, compact_index, digest50};
use dsig_binfield::BinZkProfile;
use dsig_field::keccak::{DIGEST_BYTES, turboshake256, words_to_digest50 as pub_words_to_digest50};
use dsig_field::rng::XofRng;
use dsig_slab::blinded_port::{digest50_pub_words, turboshake12_commit_trace};
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitError, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit,
};
use dsig_slab::zk::ZkPcsMode;
use qsag_cred::fips204_ntt::{
    MlDsaLevel, MlDsaSigningKey, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic, ml_dsa_verify,
};
use rand::RngCore;
use rand::rngs::OsRng;
use zeroize::Zeroize;

/// Wire protocol magic for `DRGSTMP2` post-quantum ZK-Merkle stamps.
pub const STAMP_WIRE_MAGIC: &[u8; 8] = b"DRGSTMP2";
/// Lean-emitted `SLBC` descriptor for `PanZk.Authmesh.OnionStamp.onionStampSlabCircuit`
/// (`depth = 16`, `6,234` words, `6,115` AND rows, `0` reads, `17` public words).
pub const ONION_STAMP_D16_SLBC: &[u8] = include_bytes!("../descriptors/onion_stamp_d16.slbc");
/// Pinned SHA-256 hex digest of [`ONION_STAMP_D16_SLBC`].
pub const ONION_STAMP_SLBC_SHA256_HEX: &str =
    "7caf7d88898b47b32f847c6fff5a192eb96e3c31e3cbf95227ad0c0f4375ba82";

/// Depth of one mint batch Merkle tree (`2^16 = 65,536` stamps per batch).
pub const STAMP_TREE_DEPTH: usize = 16;
/// Maximum leaves admitted in one signed batch tree (`65,536`).
pub const STAMP_BATCH_CAPACITY: usize = 1 << STAMP_TREE_DEPTH;

/// NIST FIPS 204 `ML-DSA-44` public key length (`1,312 B`).
pub const MLDSA44_PK_BYTES: usize = 1312;
/// NIST FIPS 204 `ML-DSA-44` signature length (`2,420 B`).
pub const MLDSA44_SIG_BYTES: usize = 2420;
/// 400-bit `TurboSHAKE256` digest length (`50 B`, `> 128`-bit BHT quantum collision resistance).
pub const DIGEST50_BYTES: usize = DIGEST_BYTES;
/// Serialized length of [`StampContext`]: `8 + 4 + 1 = 13 B`.
pub const STAMP_CONTEXT_BYTES: usize = 13;
/// Fixed header size of a wire [`BlindStamp`] before its `SlabCircuitProof` bytes:
/// `8 (magic) + 8 (batch_id) + 50 (root) + 2420 (ML-DSA-44 sig) + 50 (nullifier) + 4 (proof_len)`.
pub const BLIND_STAMP_HEADER_BYTES: usize =
    8 + 8 + DIGEST50_BYTES + MLDSA44_SIG_BYTES + DIGEST50_BYTES + 4;
/// Hard DoS ceiling on serialized [`BlindStamp`] wire bytes (checked before parsing/verification).
pub const MAX_BLIND_STAMP_WIRE_BYTES: usize = 448 * 1024;
/// Hard DoS ceiling on serialized [`EpochPass`] wire bytes.
pub const MAX_EPOCH_PASS_WIRE_BYTES: usize = MAX_BLIND_STAMP_WIRE_BYTES + STAMP_CONTEXT_BYTES + 4;

/// Default relay-enforced denomination ceiling for one Mode A [`EpochPass`].
pub const DEFAULT_MAX_EPOCH_PASS_TICKS: u32 = 4096;
/// Fixed tick denomination of [`StampTier::ConveyorEpochPassShort`].
pub const SHORT_EPOCH_PASS_TICKS: u32 = 64;
/// Fixed tick denomination of [`StampTier::ConveyorEpochPassMedium`].
pub const MEDIUM_EPOCH_PASS_TICKS: u32 = 512;

/// Circuit domain tags matching `PanZk.Authmesh.OnionStampSlabEmit` byte-for-byte.
const LEAF_TAG: &[u8] = b"DRGSTMP2/LEAF/v1";
const NF_TAG: &[u8] = b"DRGSTMP2/NULLIF/v1";
const NODE_TAG: &[u8] = b"DRGSTMP2/NODE/v1";
const STAMP_DOMAIN: u8 = 0x1F;

/// Mint batch-root signature message prefix and FIPS 204 context string.
const BATCH_ROOT_DST: &[u8] = b"DRGSTMP2/BATCH_ROOT/v1";
const MLDSA_CTX: &[u8] = b"DRGSTMP2/MLDSA44/v1";
const ZK_CONTEXT_TAG: &[u8] = b"DRGSTMP2/ZK/v1";

/// 128-bit QROM post-quantum soundness profile and polylogarithmic verifier PCS.
const STAMP_ZK_PROFILE: BinZkProfile = BinZkProfile::Standard128;
const STAMP_ZK_PCS_MODE: ZkPcsMode = ZkPcsMode::Uniform;

/// Circuit layout constants matching `PanZk.Authmesh.OnionStampSlabEmit`.
const LF_C: usize = 14;
const NF_C: usize = 340;
const COMMIT_WORDS: usize = 326;
const LEVELS_BASE: usize = 666;
const LVL_W: usize = 348;
const NUM_WORDS: usize = LEVELS_BASE + LVL_W * STAMP_TREE_DEPTH;
const PUB_IO_LEN: usize = 17;

/// 7-word representation of a 50-byte `TurboSHAKE256` digest (`6 * u64 + u16`).
pub type StampDigestWords = [u64; 7];

/// Bandwidth stamp service tier bound into the blinded commitment and signed under a distinct
/// per-tier FIPS 204 `ML-DSA-44` epoch key in [`TierMintKeys`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum StampTier {
    /// Mode A: full epoch pass (`4096` ticks) verified once during 1-RTT PQ setup.
    ConveyorEpochPass = 1,
    /// Mode B: stateless single-packet stamp for dead-drop PIR pickup or post.
    StatelessDeadDropPir = 2,
    /// Mode B: stateless single-packet stamp for ad-hoc coded droplet transport.
    StatelessDroplet = 3,
    /// Mode A: short epoch pass (`64` ticks), priced under its own distinct mint key.
    ConveyorEpochPassShort = 4,
    /// Mode A: medium epoch pass (`512` ticks), priced under its own distinct mint key.
    ConveyorEpochPassMedium = 5,
}

impl StampTier {
    /// Total number of distinct service tiers.
    pub const COUNT: usize = 5;

    pub fn from_u8(v: u8) -> Result<Self, StampError> {
        match v {
            1 => Ok(Self::ConveyorEpochPass),
            2 => Ok(Self::StatelessDeadDropPir),
            3 => Ok(Self::StatelessDroplet),
            4 => Ok(Self::ConveyorEpochPassShort),
            5 => Ok(Self::ConveyorEpochPassMedium),
            _ => Err(StampError::InvalidTier(v)),
        }
    }

    /// Canonical tick denomination authorized by one Mode A [`EpochPass`] signed under this tier's
    /// dedicated mint key, or `None` for Mode B stateless single-packet tiers.
    pub const fn max_authorized_ticks(self) -> Option<u32> {
        match self {
            Self::ConveyorEpochPass => Some(DEFAULT_MAX_EPOCH_PASS_TICKS),
            Self::ConveyorEpochPassShort => Some(SHORT_EPOCH_PASS_TICKS),
            Self::ConveyorEpochPassMedium => Some(MEDIUM_EPOCH_PASS_TICKS),
            Self::StatelessDeadDropPir | Self::StatelessDroplet => None,
        }
    }

    /// Circuit `authTicks` public input (`0` for Mode B stateless tiers; denomination for Mode A).
    pub const fn circuit_auth_ticks(self) -> u64 {
        match self.max_authorized_ticks() {
            Some(t) => t as u64,
            None => 0,
        }
    }

    /// Returns `true` if this tier is a Mode A [`EpochPass`] denomination.
    pub const fn is_epoch_pass(self) -> bool {
        self.max_authorized_ticks().is_some()
    }
}

/// Errors produced by `DRGSTMP2` minting, ZK proving, verification, or nullifier checking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StampError {
    InvalidWireLength { have: usize, want: usize },
    InvalidWireFormat(&'static str),
    InvalidTier(u8),
    /// A mint's batch membership is for another epoch than the client's request.
    WrongEpoch { have: u64, want: u64 },
    /// A tier of the wrong mode: an epoch-pass tier where a stateless one is asked, or the
    /// reverse.
    WrongTier { have: u8, want: u8 },
    /// The stamp's grant does not make this relay serve its tier for the mint: Authmesh's
    /// `actsFor` at this relay's bandwidth in this epoch is not the mint. The stamp is for
    /// another relay, another epoch or another tier.
    NotGranted,
    InvalidSignature,
    InvalidProof,
    DoubleSpend,
    /// The ticks asked for are none, or more than the grant's slice (`Meter::debit`); or a pass's
    /// denomination is above the relay's ceiling.
    TickCapExceeded { requested: u32, authorized: u32 },
    NullifierTableFull,
    BatchFull,
    UnknownSlot,
    BadPublicKey(&'static str),
    /// The verifier holds no mint key for this tier, so no stamp of this tier can be accepted.
    NoMintKeyForTier(u8),
    /// The same `ML-DSA-44` public key was offered for two tiers; blinding hides the leaf preimage
    /// from the mint, so a shared key would let a stamp bought at one tier's price be spent as
    /// another tier.
    MintKeySharedAcrossTiers { first: u8, second: u8 },
    Descriptor(&'static str),
    Circuit(SlabCircuitError),
    /// [`RelayStampVerifier::rotate_epoch`] may only move forward: going back would clear the
    /// nullifier set and re-admit every pass of an epoch already rotated away.
    NonMonotonicEpoch { current: u64, next: u64 },
}

impl fmt::Display for StampError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for StampError {}

// ============================================================================
// Pinned Lean Circuit & Exact TurboSHAKE256 Helpers
// ============================================================================

fn stamp_circuit() -> Result<&'static LoadedSlabCircuit, StampError> {
    static CIRCUIT: OnceLock<Result<LoadedSlabCircuit, StampError>> = OnceLock::new();
    let res = CIRCUIT.get_or_init(|| {
        if !slbc_digest_matches_pin(ONION_STAMP_D16_SLBC) {
            return Err(StampError::Descriptor("onion stamp SLBC does not match its pinned SHA-256"));
        }
        let circuit = LoadedSlabCircuit::from_slbc_bytes(ONION_STAMP_D16_SLBC)
            .map_err(StampError::Circuit)?;
        if circuit.num_words() != NUM_WORDS {
            return Err(StampError::Descriptor("onion stamp SLBC word count mismatch"));
        }
        if circuit.pub_io_len() != PUB_IO_LEN {
            return Err(StampError::Descriptor("onion stamp SLBC pub_io count mismatch"));
        }
        Ok(circuit)
    });
    res.as_ref().map_err(Clone::clone)
}

/// `true` when `slbc` hashes to [`ONION_STAMP_SLBC_SHA256_HEX`].
fn slbc_digest_matches_pin(slbc: &[u8]) -> bool {
    use sha2::{Digest, Sha256};
    let digest = Sha256::digest(slbc);
    let hex: String = digest.iter().map(|b| format!("{b:02x}")).collect();
    hex == ONION_STAMP_SLBC_SHA256_HEX
}

#[inline]
fn relay_tier_word(relay_id: u32, tier: u8) -> u64 {
    (relay_id as u64) | ((tier as u64) << 32)
}

#[inline]
fn secret_words(secret: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|j| u64::from_le_bytes(secret[8 * j..8 * j + 8].try_into().unwrap()))
}

fn tagged_preimage(tag: &[u8], words: &[u64]) -> Vec<u8> {
    let mut msg = Vec::with_capacity(tag.len() + 8 * words.len());
    msg.extend_from_slice(tag);
    for w in words {
        msg.extend_from_slice(&w.to_le_bytes());
    }
    msg
}

fn word_hash(tag: &[u8], words: &[u64]) -> StampDigestWords {
    let mut out = [0u8; DIGEST50_BYTES];
    turboshake256(&tagged_preimage(tag, words), STAMP_DOMAIN, &mut out);
    digest50_pub_words(&out)
}

fn preimage_words(epoch: u64, relay_id: u32, tier: u8, auth_ticks: u64, secret: &[u8; 32]) -> [u64; 7] {
    let s = secret_words(secret);
    [epoch, relay_tier_word(relay_id, tier), auth_ticks, s[0], s[1], s[2], s[3]]
}

fn leaf_hash_words(epoch: u64, relay_id: u32, tier: u8, auth_ticks: u64, secret: &[u8; 32]) -> StampDigestWords {
    word_hash(LEAF_TAG, &preimage_words(epoch, relay_id, tier, auth_ticks, secret))
}

fn nullifier_hash_words(epoch: u64, relay_id: u32, tier: u8, auth_ticks: u64, secret: &[u8; 32]) -> StampDigestWords {
    word_hash(NF_TAG, &preimage_words(epoch, relay_id, tier, auth_ticks, secret))
}

fn node_hash(l: &StampDigestWords, r: &StampDigestWords) -> StampDigestWords {
    let mut words = [0u64; 14];
    words[..7].copy_from_slice(l);
    words[7..].copy_from_slice(r);
    word_hash(NODE_TAG, &words)
}

fn zero_nodes() -> &'static [StampDigestWords; STAMP_TREE_DEPTH + 1] {
    static ZEROS: OnceLock<[StampDigestWords; STAMP_TREE_DEPTH + 1]> = OnceLock::new();
    ZEROS.get_or_init(|| {
        let mut z = [[0u64; 7]; STAMP_TREE_DEPTH + 1];
        for d in 0..STAMP_TREE_DEPTH {
            z[d + 1] = node_hash(&z[d], &z[d]);
        }
        z
    })
}

fn batch_root_signing_msg(
    epoch: u64,
    tier: StampTier,
    authorized_ticks: u32,
    batch_id: u64,
    root: &[u8; DIGEST50_BYTES],
) -> Vec<u8> {
    let mut out = Vec::with_capacity(BATCH_ROOT_DST.len() + 8 + 1 + 4 + 8 + DIGEST50_BYTES);
    out.extend_from_slice(BATCH_ROOT_DST);
    out.extend_from_slice(&epoch.to_le_bytes());
    out.push(tier as u8);
    out.extend_from_slice(&authorized_ticks.to_le_bytes());
    out.extend_from_slice(&batch_id.to_le_bytes());
    out.extend_from_slice(root);
    out
}

fn zk_proof_context(batch_id: u64) -> [u8; 22] {
    let mut out = [0u8; 22];
    out[..14].copy_from_slice(ZK_CONTEXT_TAG);
    out[14..22].copy_from_slice(&batch_id.to_le_bytes());
    out
}

fn stamp_pub_io(
    root: &[u8; DIGEST50_BYTES],
    epoch: u64,
    relay_id: u32,
    tier: u8,
    auth_ticks: u64,
    nullifier: &[u8; DIGEST50_BYTES],
) -> [u64; PUB_IO_LEN] {
    let r = digest50_pub_words(root);
    let nf = digest50_pub_words(nullifier);
    let mut io = [0u64; PUB_IO_LEN];
    io[0..7].copy_from_slice(&r);
    io[7] = epoch;
    io[8] = relay_tier_word(relay_id, tier);
    io[9] = auth_ticks;
    io[10..17].copy_from_slice(&nf);
    io
}

fn put_commit(w: &mut [u64], base: usize, msg: &[u8], what: &'static str) -> Result<StampDigestWords, StampError> {
    let trace = turboshake12_commit_trace(msg, STAMP_DOMAIN).ok_or(StampError::Descriptor(what))?;
    w[base..base + COMMIT_WORDS].copy_from_slice(&trace);
    Ok(core::array::from_fn(|k| if k < 6 { trace[300 + k] } else { trace[325] }))
}

// ============================================================================
// Public Context, Private Client Secret, Wire Stamp & EpochPass
// ============================================================================

/// Public spend context (`13 B`): `(epoch, relay_id, tier)`. Never contains client secrets.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StampContext {
    pub epoch: u64,
    pub relay_id: u32,
    pub tier: u8,
}

impl StampContext {
    pub fn to_bytes(&self) -> [u8; STAMP_CONTEXT_BYTES] {
        let mut b = [0u8; STAMP_CONTEXT_BYTES];
        b[0..8].copy_from_slice(&self.epoch.to_le_bytes());
        b[8..12].copy_from_slice(&self.relay_id.to_le_bytes());
        b[12] = self.tier;
        b
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, StampError> {
        if b.len() != STAMP_CONTEXT_BYTES {
            return Err(StampError::InvalidWireLength {
                have: b.len(),
                want: STAMP_CONTEXT_BYTES,
            });
        }
        let tier = b[12];
        let _ = StampTier::from_u8(tier)?;
        Ok(Self {
            epoch: u64::from_le_bytes(b[0..8].try_into().unwrap()),
            relay_id: u32::from_le_bytes(b[8..12].try_into().unwrap()),
            tier,
        })
    }
}

/// Client-side pre-issuance stamp parameters holding the private 256-bit `secret`.
///
/// The client never sends `secret` to the mint or any relay; only its blinded leaf digest enters
/// the mint's batch tree, and only the derived `nullifier` + ZK proof are revealed on spend.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StampMsg {
    pub epoch: u64,
    pub relay_id: u32,
    pub tier: u8,
    /// Private 256-bit client secret (zeroized on drop; never placed on the wire).
    pub secret: [u8; 32],
}

impl Drop for StampMsg {
    fn drop(&mut self) {
        self.secret.zeroize();
    }
}

impl StampMsg {
    /// Construct a fresh stamp request with an OS-random 256-bit secret.
    pub fn random(epoch: u64, relay_id: u32, tier: StampTier) -> Self {
        let mut secret = [0u8; 32];
        OsRng.fill_bytes(&mut secret);
        Self {
            epoch,
            relay_id,
            tier: tier as u8,
            secret,
        }
    }

    /// Construct a stamp request with a caller-supplied 256-bit secret.
    pub fn with_secret(epoch: u64, relay_id: u32, tier: StampTier, secret: [u8; 32]) -> Self {
        Self {
            epoch,
            relay_id,
            tier: tier as u8,
            secret,
        }
    }

    /// Public `(epoch, relay_id, tier)` context without the private secret.
    pub fn context(&self) -> StampContext {
        StampContext {
            epoch: self.epoch,
            relay_id: self.relay_id,
            tier: self.tier,
        }
    }

    /// Compute the 50-byte blinded leaf digest committed to the mint.
    pub fn leaf_digest(&self) -> Result<[u8; DIGEST50_BYTES], StampError> {
        let tier = StampTier::from_u8(self.tier)?;
        Ok(pub_words_to_digest50(&leaf_hash_words(
            self.epoch,
            self.relay_id,
            self.tier,
            tier.circuit_auth_ticks(),
            &self.secret,
        )))
    }

    /// Compute the deterministic 50-byte spend nullifier revealed to the target relay.
    pub fn nullifier_digest(&self) -> Result<[u8; DIGEST50_BYTES], StampError> {
        let tier = StampTier::from_u8(self.tier)?;
        Ok(pub_words_to_digest50(&nullifier_hash_words(
            self.epoch,
            self.relay_id,
            self.tier,
            tier.circuit_auth_ticks(),
            &self.secret,
        )))
    }
}

/// Client-side blinding state kept between submitting `leaf` to the mint and generating the spend
/// ZK proof; zeroized on drop.
#[derive(Clone)]
pub struct BlindFactor {
    secret: [u8; 32],
    leaf: [u8; DIGEST50_BYTES],
}

impl Drop for BlindFactor {
    fn drop(&mut self) {
        self.secret.zeroize();
        self.leaf.zeroize();
    }
}

/// One level of a depth-16 Merkle authentication path (bottom level first): `(is_right, sibling)`.
pub type MerklePathStep = (bool, StampDigestWords);

/// Public batch membership witness returned by the mint for a closed/checkpointed batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchMembership {
    pub epoch: u64,
    pub tier: StampTier,
    pub authorized_ticks: u32,
    pub batch_id: u64,
    pub slot: usize,
    pub root: [u8; DIGEST50_BYTES],
    pub root_sig: [u8; MLDSA44_SIG_BYTES],
    pub path: [MerklePathStep; STAMP_TREE_DEPTH],
}

/// Unlinkable post-quantum wire stamp (`DRGSTMP2`): batch root signed under FIPS 204 `ML-DSA-44`,
/// deterministic 50-byte `TurboSHAKE256` nullifier, and 128-bit QROM ZK `SlabCircuitProof`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlindStamp {
    pub batch_id: u64,
    pub root: [u8; DIGEST50_BYTES],
    pub root_sig: [u8; MLDSA44_SIG_BYTES],
    pub nullifier: [u8; DIGEST50_BYTES],
    pub zk_proof: SlabCircuitProof,
}

impl BlindStamp {
    /// Canonical wire serialization:
    /// `"DRGSTMP2" || batch_id_le8 || root_50 || root_sig_2420 || nullifier_50 || proof_len_le4 || proof_bytes`.
    pub fn to_bytes(&self) -> Vec<u8> {
        let proof_bytes = self.zk_proof.to_bytes();
        let mut out = Vec::with_capacity(BLIND_STAMP_HEADER_BYTES + proof_bytes.len());
        out.extend_from_slice(STAMP_WIRE_MAGIC);
        out.extend_from_slice(&self.batch_id.to_le_bytes());
        out.extend_from_slice(&self.root);
        out.extend_from_slice(&self.root_sig);
        out.extend_from_slice(&self.nullifier);
        out.extend_from_slice(&(proof_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&proof_bytes);
        out
    }

    /// Strict canonical wire deserialization enforcing the DoS byte ceiling and exact framing.
    pub fn from_bytes(b: &[u8]) -> Result<Self, StampError> {
        if b.len() < BLIND_STAMP_HEADER_BYTES || b.len() > MAX_BLIND_STAMP_WIRE_BYTES {
            return Err(StampError::InvalidWireLength {
                have: b.len(),
                want: BLIND_STAMP_HEADER_BYTES,
            });
        }
        if &b[0..8] != STAMP_WIRE_MAGIC {
            return Err(StampError::InvalidWireFormat("bad DRGSTMP2 magic"));
        }
        let batch_id = u64::from_le_bytes(b[8..16].try_into().unwrap());
        let mut root = [0u8; DIGEST50_BYTES];
        root.copy_from_slice(&b[16..66]);
        let mut root_sig = [0u8; MLDSA44_SIG_BYTES];
        root_sig.copy_from_slice(&b[66..66 + MLDSA44_SIG_BYTES]);
        let nf_off = 66 + MLDSA44_SIG_BYTES;
        let mut nullifier = [0u8; DIGEST50_BYTES];
        nullifier.copy_from_slice(&b[nf_off..nf_off + DIGEST50_BYTES]);
        let len_off = nf_off + DIGEST50_BYTES;
        let proof_len = u32::from_le_bytes(b[len_off..len_off + 4].try_into().unwrap()) as usize;
        if len_off + 4 + proof_len != b.len() {
            return Err(StampError::InvalidWireFormat("proof length framing mismatch"));
        }
        let zk_proof = SlabCircuitProof::from_bytes(&b[len_off + 4..])
            .ok_or(StampError::InvalidWireFormat("malformed SLP1 proof"))?;
        Ok(Self {
            batch_id,
            root,
            root_sig,
            nullifier,
            zk_proof,
        })
    }

    /// Exact serialized byte length on the wire.
    pub fn wire_len(&self) -> usize {
        self.to_bytes().len()
    }
}

/// Self-describing post-quantum stamp carrying its public [`StampContext`] and [`BlindStamp`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StampEnvelope {
    pub ctx: StampContext,
    pub stamp: BlindStamp,
}

impl StampEnvelope {
    pub fn to_compact(&self) -> BlindStamp {
        self.stamp.clone()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let stamp_bytes = self.stamp.to_bytes();
        let mut out = Vec::with_capacity(STAMP_CONTEXT_BYTES + stamp_bytes.len());
        out.extend_from_slice(&self.ctx.to_bytes());
        out.extend_from_slice(&stamp_bytes);
        out
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, StampError> {
        if b.len() < STAMP_CONTEXT_BYTES + BLIND_STAMP_HEADER_BYTES {
            return Err(StampError::InvalidWireLength {
                have: b.len(),
                want: STAMP_CONTEXT_BYTES + BLIND_STAMP_HEADER_BYTES,
            });
        }
        let ctx = StampContext::from_bytes(&b[..STAMP_CONTEXT_BYTES])?;
        let stamp = BlindStamp::from_bytes(&b[STAMP_CONTEXT_BYTES..])?;
        Ok(Self { ctx, stamp })
    }
}

/// Mode A circuit-setup authorization pass (`DRGSTMP2` envelope + tier-bound `authorized_ticks`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EpochPass {
    pub envelope: StampEnvelope,
    pub authorized_ticks: u32,
}

impl EpochPass {
    pub fn to_bytes(&self) -> Vec<u8> {
        let env_bytes = self.envelope.to_bytes();
        let mut out = Vec::with_capacity(4 + env_bytes.len());
        out.extend_from_slice(&self.authorized_ticks.to_le_bytes());
        out.extend_from_slice(&env_bytes);
        out
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, StampError> {
        if b.len() < 4 + STAMP_CONTEXT_BYTES + BLIND_STAMP_HEADER_BYTES
            || b.len() > MAX_EPOCH_PASS_WIRE_BYTES
        {
            return Err(StampError::InvalidWireLength {
                have: b.len(),
                want: 4 + STAMP_CONTEXT_BYTES + BLIND_STAMP_HEADER_BYTES,
            });
        }
        let authorized_ticks = u32::from_le_bytes(b[0..4].try_into().unwrap());
        let envelope = StampEnvelope::from_bytes(&b[4..])?;
        let tier = StampTier::from_u8(envelope.ctx.tier)?;
        let expected_ticks = tier.max_authorized_ticks().ok_or(StampError::WrongTier {
            have: envelope.ctx.tier,
            want: StampTier::ConveyorEpochPass as u8,
        })?;
        if authorized_ticks != expected_ticks {
            return Err(StampError::TickCapExceeded {
                requested: authorized_ticks,
                authorized: expected_ticks,
            });
        }
        Ok(Self {
            envelope,
            authorized_ticks,
        })
    }
}

// ============================================================================
// Sparse Depth-16 Mint Batch Merkle Tree
// ============================================================================

/// Sparse depth-16 `TurboSHAKE256` Merkle tree storing up to `65,536` blinded client leaves.
#[derive(Clone, Debug)]
struct StampBatchTree {
    batch_id: u64,
    next_slot: usize,
    nodes: BTreeMap<(usize, usize), StampDigestWords>,
}

impl StampBatchTree {
    fn new(batch_id: u64) -> Self {
        Self {
            batch_id,
            next_slot: 0,
            nodes: BTreeMap::new(),
        }
    }

    fn get(&self, level: usize, idx: usize) -> StampDigestWords {
        self.nodes
            .get(&(level, idx))
            .copied()
            .unwrap_or_else(|| zero_nodes()[level])
    }

    fn root_words(&self) -> StampDigestWords {
        self.get(STAMP_TREE_DEPTH, 0)
    }

    fn root_bytes(&self) -> [u8; DIGEST50_BYTES] {
        pub_words_to_digest50(&self.root_words())
    }

    fn insert_leaf(&mut self, leaf: &[u8; DIGEST50_BYTES]) -> Result<usize, StampError> {
        if self.next_slot >= STAMP_BATCH_CAPACITY {
            return Err(StampError::BatchFull);
        }
        let slot = self.next_slot;
        self.next_slot += 1;
        let mut cur = digest50_pub_words(leaf);
        let mut idx = slot;
        self.nodes.insert((0, idx), cur);
        for level in 0..STAMP_TREE_DEPTH {
            let sib = self.get(level, idx ^ 1);
            let parent = if (idx & 1) == 1 {
                node_hash(&sib, &cur)
            } else {
                node_hash(&cur, &sib)
            };
            idx >>= 1;
            self.nodes.insert((level + 1, idx), parent);
            cur = parent;
        }
        Ok(slot)
    }

    fn path(&self, slot: usize) -> Result<[MerklePathStep; STAMP_TREE_DEPTH], StampError> {
        if slot >= self.next_slot {
            return Err(StampError::UnknownSlot);
        }
        let mut out = [(false, [0u64; 7]); STAMP_TREE_DEPTH];
        let mut idx = slot;
        for (level, entry) in out.iter_mut().enumerate() {
            let is_right = (idx & 1) == 1;
            let sib = self.get(level, idx ^ 1);
            *entry = (is_right, sib);
            idx >>= 1;
        }
        Ok(out)
    }
}

// ============================================================================
// Post-Quantum Mint Public Key, Mint Signer, and Client Blinding/Proving
// ============================================================================

/// Post-quantum FIPS 204 `ML-DSA-44` epoch mint public key (`1,312 B`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PqMintPublicKey {
    pk_bytes: [u8; MLDSA44_PK_BYTES],
    principal: PrincipalId,
}

impl PqMintPublicKey {
    /// Parse a canonical `1,312 B` FIPS 204 `ML-DSA-44` public key.
    pub fn from_bytes(bytes: [u8; MLDSA44_PK_BYTES]) -> Result<Self, StampError> {
        if qsag_cred::fips204_ntt::pk_decode(&MlDsaLevel::MlDsa44.params(), &bytes).is_none() {
            return Err(StampError::BadPublicKey("invalid ML-DSA-44 public key encoding"));
        }
        Ok(Self { principal: PrincipalGenesis::of_key(&bytes).id(), pk_bytes: bytes })
    }

    pub fn as_bytes(&self) -> &[u8; MLDSA44_PK_BYTES] {
        &self.pk_bytes
    }

    /// The Authmesh principal of this key: the root of every stamp it signs a batch for.
    pub fn principal(&self) -> PrincipalId {
        self.principal
    }

    /// Client Step 1 (1-round, ROS-immune): blind `msg` into a 50-byte `TurboSHAKE256` leaf
    /// commitment sent to the mint. The mint learns `0` bits about `relay_id`, `secret`, or
    /// `nullifier`.
    pub fn client_blind(&self, msg: &StampMsg) -> Result<([u8; DIGEST50_BYTES], BlindFactor), StampError> {
        let leaf = msg.leaf_digest()?;
        Ok((
            leaf,
            BlindFactor {
                secret: msg.secret,
                leaf,
            },
        ))
    }

    /// Client Step 1 for Mode A [`EpochPass`]: validates `msg.tier` is an epoch-pass tier and
    /// produces its blinded 50-byte leaf commitment.
    pub fn client_blind_epoch_pass(
        &self,
        msg: &StampMsg,
    ) -> Result<([u8; DIGEST50_BYTES], BlindFactor), StampError> {
        let tier = StampTier::from_u8(msg.tier)?;
        if !tier.is_epoch_pass() {
            return Err(StampError::WrongTier {
                have: msg.tier,
                want: StampTier::ConveyorEpochPass as u8,
            });
        }
        self.client_blind(msg)
    }

    /// Client Step 2: given a mint-signed [`BatchMembership`] proving `factor.leaf` was admitted
    /// into `membership.root`, generate the unlinkable zero-knowledge [`StampEnvelope`].
    pub fn client_prove_stamp(
        &self,
        msg: &StampMsg,
        factor: &BlindFactor,
        membership: &BatchMembership,
    ) -> Result<StampEnvelope, StampError> {
        let tier = StampTier::from_u8(msg.tier)?;
        if tier.is_epoch_pass() {
            return Err(StampError::WrongTier {
                have: msg.tier,
                want: StampTier::StatelessDeadDropPir as u8,
            });
        }
        if membership.epoch != msg.epoch {
            return Err(StampError::WrongEpoch {
                have: membership.epoch,
                want: msg.epoch,
            });
        }
        if membership.tier != tier {
            return Err(StampError::WrongTier {
                have: membership.tier as u8,
                want: msg.tier,
            });
        }
        if membership.authorized_ticks != 0 {
            return Err(StampError::TickCapExceeded {
                requested: membership.authorized_ticks,
                authorized: 0,
            });
        }
        let stamp = self.prove_inner(msg, factor, membership, 0)?;
        let env = StampEnvelope {
            ctx: msg.context(),
            stamp,
        };
        if !self.verify_stamp(&env.ctx, &env.stamp) {
            return Err(StampError::InvalidProof);
        }
        Ok(env)
    }

    /// Client Step 2 for Mode A [`EpochPass`]: generate an unlinkable zero-knowledge [`EpochPass`]
    /// bound to `tier.max_authorized_ticks()`.
    pub fn client_prove_epoch_pass(
        &self,
        msg: &StampMsg,
        factor: &BlindFactor,
        membership: &BatchMembership,
    ) -> Result<EpochPass, StampError> {
        let tier = StampTier::from_u8(msg.tier)?;
        let authorized_ticks = tier.max_authorized_ticks().ok_or(StampError::WrongTier {
            have: msg.tier,
            want: StampTier::ConveyorEpochPass as u8,
        })?;
        if membership.epoch != msg.epoch {
            return Err(StampError::WrongEpoch {
                have: membership.epoch,
                want: msg.epoch,
            });
        }
        if membership.tier != tier {
            return Err(StampError::WrongTier {
                have: membership.tier as u8,
                want: msg.tier,
            });
        }
        if membership.authorized_ticks != authorized_ticks {
            return Err(StampError::TickCapExceeded {
                requested: membership.authorized_ticks,
                authorized: authorized_ticks,
            });
        }
        let stamp = self.prove_inner(msg, factor, membership, authorized_ticks)?;
        let pass = EpochPass {
            envelope: StampEnvelope {
                ctx: msg.context(),
                stamp,
            },
            authorized_ticks,
        };
        if !self.verify_epoch_pass(&pass) {
            return Err(StampError::InvalidProof);
        }
        Ok(pass)
    }

    fn prove_inner(
        &self,
        msg: &StampMsg,
        factor: &BlindFactor,
        membership: &BatchMembership,
        authorized_ticks: u32,
    ) -> Result<BlindStamp, StampError> {
        let tier = StampTier::from_u8(msg.tier)?;
        // Verify mint's ML-DSA-44 batch root signature before paying for ZK proof generation.
        let sign_msg = batch_root_signing_msg(
            membership.epoch,
            tier,
            authorized_ticks,
            membership.batch_id,
            &membership.root,
        );
        if !ml_dsa_verify(
            MlDsaLevel::MlDsa44,
            &self.pk_bytes,
            &sign_msg,
            MLDSA_CTX,
            &membership.root_sig,
        ) {
            return Err(StampError::InvalidSignature);
        }

        let auth_ticks_u64 = authorized_ticks as u64;
        let pre = preimage_words(msg.epoch, msg.relay_id, msg.tier, auth_ticks_u64, &factor.secret);
        let root_words = digest50_pub_words(&membership.root);

        let mut w = vec![0u64; NUM_WORDS];
        w[0..7].copy_from_slice(&root_words);
        w[7] = pre[0];
        w[8] = pre[1];
        w[9] = pre[2];
        w[10..14].copy_from_slice(&pre[3..7]);

        let mut cur = put_commit(&mut w, LF_C, &tagged_preimage(LEAF_TAG, &pre), "leaf preimage")?;
        if pub_words_to_digest50(&cur) != factor.leaf {
            return Err(StampError::InvalidProof);
        }
        let nf_words = put_commit(&mut w, NF_C, &tagged_preimage(NF_TAG, &pre), "nullifier preimage")?;
        let nullifier = pub_words_to_digest50(&nf_words);

        for (t, &(is_right, sib)) in membership.path.iter().enumerate() {
            let lv = LEVELS_BASE + LVL_W * t;
            let (l, r) = if is_right { (sib, cur) } else { (cur, sib) };
            let mut node_in = [0u64; 14];
            node_in[..7].copy_from_slice(&l);
            node_in[7..].copy_from_slice(&r);
            w[lv] = if is_right { u64::MAX } else { 0 };
            w[lv + 1..lv + 8].copy_from_slice(&sib);
            w[lv + 8..lv + 22].copy_from_slice(&node_in);
            cur = put_commit(
                &mut w,
                lv + 22,
                &tagged_preimage(NODE_TAG, &node_in),
                "node preimage",
            )?;
        }
        if cur != root_words {
            return Err(StampError::InvalidProof);
        }

        let pub_io = stamp_pub_io(
            &membership.root,
            msg.epoch,
            msg.relay_id,
            msg.tier,
            auth_ticks_u64,
            &nullifier,
        );
        let ctx = zk_proof_context(membership.batch_id);
        let circuit = stamp_circuit()?;
        let mut seed = [0u8; 32];
        OsRng.fill_bytes(&mut seed);
        let mut rng = XofRng::from_seed(seed);
        seed.zeroize();
        let zk_proof = prove_slab_circuit(
            circuit,
            &pub_io,
            &w,
            &ctx,
            STAMP_ZK_PROFILE,
            STAMP_ZK_PCS_MODE,
            &mut rng,
        )
        .map_err(StampError::Circuit)?;
        w.zeroize();

        Ok(BlindStamp {
            batch_id: membership.batch_id,
            root: membership.root,
            root_sig: membership.root_sig,
            nullifier,
            zk_proof,
        })
    }

    /// Verify a Mode B stateless [`BlindStamp`] under public `(epoch, relay_id, tier)`.
    pub fn verify_stamp(&self, ctx: &StampContext, stamp: &BlindStamp) -> bool {
        let Ok(tier) = StampTier::from_u8(ctx.tier) else {
            return false;
        };
        if tier.is_epoch_pass() {
            return false;
        }
        self.verify_inner(ctx, stamp, tier, 0)
    }

    /// Verify a Mode A [`EpochPass`], enforcing `pass.authorized_ticks == tier.max_authorized_ticks()`.
    pub fn verify_epoch_pass(&self, pass: &EpochPass) -> bool {
        let Ok(tier) = StampTier::from_u8(pass.envelope.ctx.tier) else {
            return false;
        };
        let Some(expected_ticks) = tier.max_authorized_ticks() else {
            return false;
        };
        if pass.authorized_ticks != expected_ticks {
            return false;
        }
        self.verify_inner(&pass.envelope.ctx, &pass.envelope.stamp, tier, expected_ticks)
    }

    fn verify_inner(
        &self,
        ctx: &StampContext,
        stamp: &BlindStamp,
        tier: StampTier,
        authorized_ticks: u32,
    ) -> bool {
        // 1. Cheap FIPS 204 ML-DSA-44 batch-root signature check before ZK verification.
        let sign_msg = batch_root_signing_msg(
            ctx.epoch,
            tier,
            authorized_ticks,
            stamp.batch_id,
            &stamp.root,
        );
        if !ml_dsa_verify(
            MlDsaLevel::MlDsa44,
            &self.pk_bytes,
            &sign_msg,
            MLDSA_CTX,
            &stamp.root_sig,
        ) {
            return false;
        }
        // 2. Verify 128-bit QROM ZK membership + deterministic nullifier proof against Lean SLBC.
        let Ok(circuit) = stamp_circuit() else {
            return false;
        };
        let pub_io = stamp_pub_io(
            &stamp.root,
            ctx.epoch,
            ctx.relay_id,
            ctx.tier,
            authorized_ticks as u64,
            &stamp.nullifier,
        );
        let zk_ctx = zk_proof_context(stamp.batch_id);
        verify_slab_circuit(
            circuit,
            &pub_io,
            &zk_ctx,
            STAMP_ZK_PROFILE,
            STAMP_ZK_PCS_MODE,
            &stamp.zk_proof,
        )
        .is_ok()
    }
}

/// Receipt returned when the mint admits one blinded client leaf into a batch tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdmittedLeaf {
    pub epoch: u64,
    pub tier: StampTier,
    pub batch_id: u64,
    pub slot: usize,
}

#[derive(Default)]
struct MintBatches {
    /// Active sparse Merkle tree per `(epoch, tier_u8)`.
    trees: BTreeMap<(u64, u8), StampBatchTree>,
    /// Next batch identifier allocator.
    next_batch_id: u64,
}

/// Post-quantum epoch stamp mint backed by NIST FIPS 204 `ML-DSA-44` + depth-16 `TurboSHAKE256`
/// batch Merkle trees.
pub struct PqStampMint {
    pub public: PqMintPublicKey,
    sk: MlDsaSigningKey,
    batches: Mutex<MintBatches>,
}

impl PqStampMint {
    /// Generate a fresh OS-random `ML-DSA-44` mint keypair.
    pub fn keygen() -> Self {
        let mut seed = [0u8; 32];
        OsRng.fill_bytes(&mut seed);
        let mint = Self::keygen_from_seed(seed);
        seed.zeroize();
        mint
    }

    /// Deterministic `ML-DSA-44` keygen from a 32-byte seed (for reproducible tests).
    pub fn keygen_from_seed(seed: [u8; 32]) -> Self {
        let (pk_vec, sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &seed);
        let pk_bytes: [u8; MLDSA44_PK_BYTES] =
            pk_vec.try_into().expect("FIPS 204 ML-DSA-44 public key is 1312 B");
        let public = PqMintPublicKey::from_bytes(pk_bytes).expect("valid ML-DSA-44 public key");
        Self {
            public,
            sk,
            batches: Mutex::new(MintBatches {
                trees: BTreeMap::new(),
                next_batch_id: 1,
            }),
        }
    }

    pub fn public_key(&self) -> &PqMintPublicKey {
        &self.public
    }

    /// Admit one blinded 50-byte client `leaf` into the active batch tree for `(epoch, tier)`.
    ///
    /// The mint observes ONLY `(epoch, tier, leaf)` and learns `0` bits about `relay_id`,
    /// `secret`, or `nullifier`. Multiple clients share the same batch tree and receive the same
    /// signed Merkle root once sealed.
    pub fn admit_blinded_leaf(
        &self,
        epoch: u64,
        tier: StampTier,
        leaf: &[u8; DIGEST50_BYTES],
    ) -> Result<AdmittedLeaf, StampError> {
        let mut guard = self.batches.lock().expect("mint batches lock");
        let key = (epoch, tier as u8);
        if !guard.trees.contains_key(&key) {
            let batch_id = guard.next_batch_id;
            guard.next_batch_id = batch_id.wrapping_add(1).max(1);
            guard.trees.insert(key, StampBatchTree::new(batch_id));
        }
        let tree = guard.trees.get_mut(&key).unwrap();
        let slot = tree.insert_leaf(leaf)?;
        Ok(AdmittedLeaf {
            epoch,
            tier,
            batch_id: tree.batch_id,
            slot,
        })
    }

    /// Seal/snapshot the current batch root for `(epoch, tier)`, sign it under this mint's
    /// `ML-DSA-44` key, and return the public Merkle path for `slot`.
    pub fn batch_membership(
        &self,
        epoch: u64,
        tier: StampTier,
        slot: usize,
    ) -> Result<BatchMembership, StampError> {
        let (batch_id, root, path) = {
            let guard = self.batches.lock().expect("mint batches lock");
            let tree = guard
                .trees
                .get(&(epoch, tier as u8))
                .ok_or(StampError::UnknownSlot)?;
            (tree.batch_id, tree.root_bytes(), tree.path(slot)?)
        };
        let authorized_ticks = tier.max_authorized_ticks().unwrap_or(0);
        let sign_msg = batch_root_signing_msg(epoch, tier, authorized_ticks, batch_id, &root);
        let sig_vec = ml_dsa_sign_deterministic(&self.sk, &sign_msg, MLDSA_CTX)
            .ok_or(StampError::InvalidSignature)?;
        let root_sig: [u8; MLDSA44_SIG_BYTES] =
            sig_vec.try_into().map_err(|_| StampError::InvalidSignature)?;
        Ok(BatchMembership {
            epoch,
            tier,
            authorized_ticks,
            batch_id,
            slot,
            root,
            root_sig,
            path,
        })
    }

    /// Convenience helper: blind `msg`, admit its leaf into `(msg.epoch, msg.tier)`, sign the
    /// batch root, and prove one Mode B [`StampEnvelope`].
    pub fn issue_blind_stamp(&self, msg: &StampMsg) -> Result<StampEnvelope, StampError> {
        let tier = StampTier::from_u8(msg.tier)?;
        let (leaf, factor) = self.public.client_blind(msg)?;
        let admitted = self.admit_blinded_leaf(msg.epoch, tier, &leaf)?;
        let membership = self.batch_membership(msg.epoch, tier, admitted.slot)?;
        self.public.client_prove_stamp(msg, &factor, &membership)
    }

    /// Convenience helper: blind `msg`, admit its leaf into `(msg.epoch, msg.tier)`, sign the
    /// batch root, and prove one Mode A [`EpochPass`] bound to `tier.max_authorized_ticks()`.
    pub fn issue_epoch_pass(&self, msg: &StampMsg) -> Result<EpochPass, StampError> {
        let tier = StampTier::from_u8(msg.tier)?;
        let (leaf, factor) = self.public.client_blind_epoch_pass(msg)?;
        let admitted = self.admit_blinded_leaf(msg.epoch, tier, &leaf)?;
        let membership = self.batch_membership(msg.epoch, tier, admitted.slot)?;
        self.public.client_prove_epoch_pass(msg, &factor, &membership)
    }
}

// ============================================================================
// Exact 400-Bit Open-Addressed Nullifier Table (0 Collisions, DoS-Hardened)
// ============================================================================

/// Exact open-addressed 400-bit (`50 B`) spent-nullifier table (`0` false positives, `0` collisions).
///
/// Stores the full 50-byte `TurboSHAKE256` nullifier in every slot (with an explicit flag for the
/// all-zero sentinel) and probes with a per-table OS-random keyed BLAKE3 PRF so adversarial
/// nullifier choice cannot induce hash-flooding DoS.
#[derive(Clone)]
pub struct ExactNullifierTable {
    slots: Vec<[u8; DIGEST50_BYTES]>,
    mask: usize,
    len: usize,
    max_capacity: usize,
    zero_present: bool,
    hash_key: [u8; 32],
}

impl ExactNullifierTable {
    /// Allocate a table with initial power-of-two capacity `>= initial_capacity` (minimum `64`),
    /// allowed to grow up to `max_capacity` (rounded up to a power of two).
    pub fn new(initial_capacity: usize, max_capacity: usize) -> Self {
        let cap = initial_capacity.max(64).next_power_of_two();
        let max_cap = max_capacity.max(cap).next_power_of_two();
        let mut hash_key = [0u8; 32];
        OsRng.fill_bytes(&mut hash_key);
        Self {
            slots: vec![[0u8; DIGEST50_BYTES]; cap],
            mask: cap - 1,
            len: 0,
            max_capacity: max_cap,
            zero_present: false,
            hash_key,
        }
    }

    #[inline(always)]
    fn is_zero_nf(nf: &[u8; DIGEST50_BYTES]) -> bool {
        *nf == [0u8; DIGEST50_BYTES]
    }

    #[inline(always)]
    fn start_idx_with_mask(&self, nf: &[u8; DIGEST50_BYTES], mask: usize) -> usize {
        let digest = blake3::keyed_hash(&self.hash_key, nf);
        let b = digest.as_bytes();
        let h = u64::from_le_bytes(b[0..8].try_into().unwrap());
        (h as usize) & mask
    }

    fn grow(&mut self) -> Result<(), StampError> {
        let new_cap = self
            .slots
            .len()
            .checked_mul(2)
            .ok_or(StampError::NullifierTableFull)?;
        if new_cap > self.max_capacity {
            return Err(StampError::NullifierTableFull);
        }
        let new_mask = new_cap - 1;
        let mut new_slots = vec![[0u8; DIGEST50_BYTES]; new_cap];
        for slot in &self.slots {
            if !Self::is_zero_nf(slot) {
                let mut idx = self.start_idx_with_mask(slot, new_mask);
                while !Self::is_zero_nf(&new_slots[idx]) {
                    idx = (idx + 1) & new_mask;
                }
                new_slots[idx] = *slot;
            }
        }
        self.slots = new_slots;
        self.mask = new_mask;
        Ok(())
    }

    /// Returns `true` if `nullifier` has already been spent (read-only; never mutates the table).
    #[inline]
    pub fn contains(&self, nullifier: &[u8; DIGEST50_BYTES]) -> bool {
        if Self::is_zero_nf(nullifier) {
            return self.zero_present;
        }
        let mut idx = self.start_idx_with_mask(nullifier, self.mask);
        loop {
            let cur = &self.slots[idx];
            if Self::is_zero_nf(cur) {
                return false;
            }
            if cur == nullifier {
                return true;
            }
            idx = (idx + 1) & self.mask;
        }
    }

    /// Record `nullifier` if absent (`Ok(true)`); return `Ok(false)` on double-spend, or
    /// `Err(StampError::NullifierTableFull)` if the table hit `max_capacity`.
    #[inline]
    pub fn check_and_insert(&mut self, nullifier: &[u8; DIGEST50_BYTES]) -> Result<bool, StampError> {
        if Self::is_zero_nf(nullifier) {
            if self.zero_present {
                return Ok(false);
            }
            if self.is_full() {
                return Err(StampError::NullifierTableFull);
            }
            self.zero_present = true;
            self.len += 1;
            return Ok(true);
        }
        let mut idx = self.start_idx_with_mask(nullifier, self.mask);
        loop {
            let cur = &self.slots[idx];
            if Self::is_zero_nf(cur) {
                if (self.len + 1) * 2 > self.slots.len() {
                    if self.slots.len() < self.max_capacity {
                        self.grow()?;
                        return self.check_and_insert(nullifier);
                    } else if (self.len + 1) * 8 > self.slots.len() * 7 {
                        return Err(StampError::NullifierTableFull);
                    }
                }
                self.slots[idx] = *nullifier;
                self.len += 1;
                return Ok(true);
            }
            if cur == nullifier {
                return Ok(false);
            }
            idx = (idx + 1) & self.mask;
        }
    }

    /// Record `nullifier` once `verified` says its stamp's signature and proof check, refusing a
    /// nullifier already recorded. Nothing is recorded for a stamp that does not verify.
    fn spend_verified(&mut self, nullifier: &[u8; DIGEST50_BYTES], verified: impl FnOnce() -> bool) -> Result<(), StampError> {
        if self.contains(nullifier) {
            return Err(StampError::DoubleSpend);
        }
        if self.is_full() {
            return Err(StampError::NullifierTableFull);
        }
        if !verified() {
            return Err(StampError::InvalidProof);
        }
        if !self.check_and_insert(nullifier)? {
            return Err(StampError::DoubleSpend);
        }
        Ok(())
    }

    /// Clear all recorded nullifiers (called on epoch rollover).
    pub fn clear(&mut self) {
        self.slots.fill([0u8; DIGEST50_BYTES]);
        self.zero_present = false;
        self.len = 0;
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn is_full(&self) -> bool {
        self.slots.len() >= self.max_capacity && (self.len + 1) * 8 > self.slots.len() * 7
    }

    pub fn capacity(&self) -> usize {
        self.slots.len()
    }

    pub fn bytes(&self) -> usize {
        self.slots.len() * DIGEST50_BYTES
    }
}

// ============================================================================
// The Authmesh Grant of a Stamp
// ============================================================================

/// The high word of the bushel id of a relay's bandwidth (`"STMP"`); the low word is the relay
/// id.
pub const RELAY_BANDWIDTH_BUSHEL_TAG: u64 = (u32::from_be_bytes(*b"STMP") as u64) << 32;

/// The object a stamp is spent on: the bandwidth of relay `relay_id` in `epoch`. The relay id
/// names the bushel and the epoch the instance, so two relays or two epochs are two objects.
pub fn relay_bandwidth(relay_id: u32, epoch: u64) -> Target {
    (RELAY_BANDWIDTH_BUSHEL_TAG | u64::from(relay_id), epoch)
}

/// The holder of every stamp grant: the anonymous bearer. It is one principal fixed by a label,
/// so no presenter chooses it and it is never a mint's principal unless that mint chose its own
/// key to make it so.
pub fn stamp_bearer() -> PrincipalId {
    static BEARER: OnceLock<PrincipalId> = OnceLock::new();
    *BEARER.get_or_init(|| compact_index(&digest50(b"dregg-onion.DRGSTMP2.bearer.v1", &[])))
}

/// The grant a stamp's statement makes: on [`relay_bandwidth`]`(ctx.relay_id, ctx.epoch)`, the
/// bearer may act for `mint` on the operation of tier `ctx.tier`, spending `[0, slice_len)`
/// units, until `ctx.epoch`. A stamp whose signature and proof verify under `mint`'s key for
/// `ctx` was issued with this grant.
pub fn stamp_grant(mint: PrincipalId, ctx: &StampContext, slice_len: u64) -> AuthGrant {
    let (bushel, instance) = relay_bandwidth(ctx.relay_id, ctx.epoch);
    AuthGrant {
        root: mint,
        holder: stamp_bearer(),
        scope: GrantScope::Object(bushel, instance),
        ops_mask: 1u64.checked_shl(u32::from(ctx.tier)).unwrap_or(0),
        offset: 0,
        cap: slice_len,
        expiry_era: ctx.epoch,
        caveats: Vec::new(),
    }
}

// ============================================================================
// Relay Stamp Verifier (Mode A EpochPass + Mode B Stateless Micro-Stamp)
// ============================================================================

/// Per-tier post-quantum `ML-DSA-44` mint public keys for one epoch.
///
/// No two tiers may share a public key, so stamps purchased at a lower-priced tier desk can never
/// be spent under a higher-denomination tier.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct TierMintKeys {
    keys: [Option<PqMintPublicKey>; StampTier::COUNT],
}

impl TierMintKeys {
    #[inline]
    fn slot(tier: StampTier) -> usize {
        tier as usize - 1
    }

    pub fn new() -> Self {
        Self::default()
    }

    pub fn single(tier: StampTier, pk: PqMintPublicKey) -> Self {
        let mut keys = Self::default();
        keys.keys[Self::slot(tier)] = Some(pk);
        keys
    }

    /// Add (or replace) the key for `tier`, rejecting a public key already bound to another tier.
    pub fn with(mut self, tier: StampTier, pk: PqMintPublicKey) -> Result<Self, StampError> {
        let slot = Self::slot(tier);
        for (i, existing) in self.keys.iter().enumerate() {
            if i != slot {
                if let Some(other) = existing {
                    if other.as_bytes() == pk.as_bytes() {
                        return Err(StampError::MintKeySharedAcrossTiers {
                            first: i as u8 + 1,
                            second: tier as u8,
                        });
                    }
                }
            }
        }
        self.keys[slot] = Some(pk);
        Ok(self)
    }

    pub fn get(&self, tier: StampTier) -> Option<&PqMintPublicKey> {
        self.keys[Self::slot(tier)].as_ref()
    }
}

/// One relay's acceptance of `DRGSTMP2` stamps in its current epoch. Whether a stamp is for
/// this relay, this epoch and this tier, and covers the ticks asked for, is decided by Authmesh
/// on the stamp's grant ([`stamp_grant`]); the `ML-DSA-44` batch-root signature and the ZK
/// proof answer for its issuance; the nullifier table refuses a second spend.
#[derive(Clone)]
pub struct RelayStampVerifier {
    relay_id: u32,
    epoch: u64,
    mint_keys: TierMintKeys,
    nullifiers: ExactNullifierTable,
    max_epoch_pass_ticks: u32,
}

impl RelayStampVerifier {
    pub fn new(
        relay_id: u32,
        epoch: u64,
        mint_keys: TierMintKeys,
        initial_capacity: usize,
        max_capacity: usize,
    ) -> Self {
        Self {
            relay_id,
            epoch,
            mint_keys,
            nullifiers: ExactNullifierTable::new(initial_capacity, max_capacity),
            max_epoch_pass_ticks: DEFAULT_MAX_EPOCH_PASS_TICKS,
        }
    }

    pub fn with_max_epoch_pass_ticks(mut self, max_epoch_pass_ticks: u32) -> Self {
        self.max_epoch_pass_ticks = max_epoch_pass_ticks;
        self
    }

    pub fn max_epoch_pass_ticks(&self) -> u32 {
        self.max_epoch_pass_ticks
    }

    pub fn relay_id(&self) -> u32 {
        self.relay_id
    }

    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    pub fn spent_count(&self) -> usize {
        self.nullifiers.len()
    }

    /// Move to `next_epoch` (strictly later than the current one) under `next_mint_keys`, clearing
    /// the nullifier set: passes of earlier epochs are refused by the epoch binding from now on.
    pub fn rotate_epoch(&mut self, next_epoch: u64, next_mint_keys: TierMintKeys) -> Result<(), StampError> {
        if next_epoch <= self.epoch {
            return Err(StampError::NonMonotonicEpoch { current: self.epoch, next: next_epoch });
        }
        self.epoch = next_epoch;
        self.mint_keys = next_mint_keys;
        self.nullifiers.clear();
        Ok(())
    }

    pub fn rotate_epoch_with_cap(
        &mut self,
        next_epoch: u64,
        next_mint_keys: TierMintKeys,
        max_epoch_pass_ticks: u32,
    ) -> Result<(), StampError> {
        self.rotate_epoch(next_epoch, next_mint_keys)?;
        self.max_epoch_pass_ticks = max_epoch_pass_ticks;
        Ok(())
    }

    /// Verify and spend a Mode B stateless [`BlindStamp`] presented for this relay's own
    /// `(epoch, relay_id, expected_tier)`.
    pub fn verify_and_spend_compact(
        &mut self,
        stamp: &BlindStamp,
        expected_tier: StampTier,
    ) -> Result<(), StampError> {
        let ctx = StampContext {
            epoch: self.epoch,
            relay_id: self.relay_id,
            tier: expected_tier as u8,
        };
        self.verify_and_spend_envelope(
            &StampEnvelope {
                ctx,
                stamp: stamp.clone(),
            },
            expected_tier,
        )
    }

    /// Verify and spend a self-describing Mode B [`StampEnvelope`] for one packet of
    /// `expected_tier`: Authmesh decides the stamp's grant (slice of one packet) at this relay,
    /// then the signature and the proof are checked, and only then is the nullifier recorded, so
    /// a stamp that does not verify consumes nothing.
    pub fn verify_and_spend_envelope(
        &mut self,
        env: &StampEnvelope,
        expected_tier: StampTier,
    ) -> Result<(), StampError> {
        if expected_tier.is_epoch_pass() {
            return Err(StampError::WrongTier {
                have: expected_tier as u8,
                want: StampTier::StatelessDeadDropPir as u8,
            });
        }
        let mint_pk = self
            .mint_keys
            .get(expected_tier)
            .ok_or(StampError::NoMintKeyForTier(expected_tier as u8))?;
        self.decide(stamp_grant(mint_pk.principal(), &env.ctx, 1), mint_pk.principal(), expected_tier, 1)?;
        self.nullifiers.spend_verified(&env.stamp.nullifier, || mint_pk.verify_stamp(&env.ctx, &env.stamp))
    }

    /// Verify and spend a Mode A [`EpochPass`] for `requested_ticks` ticks: the pass's tier
    /// selects the mint key and must be within the relay's ceiling, Authmesh decides the pass's
    /// grant (slice `[0, authorized_ticks)`) at this relay, then the signature and the proof are
    /// checked, and only then is the nullifier recorded.
    pub fn verify_and_spend_epoch_pass(
        &mut self,
        pass: &EpochPass,
        requested_ticks: u32,
    ) -> Result<(), StampError> {
        let env = &pass.envelope;
        let tier = StampTier::from_u8(env.ctx.tier)?;
        let tier_ticks = tier.max_authorized_ticks().ok_or(StampError::WrongTier {
            have: env.ctx.tier,
            want: StampTier::ConveyorEpochPass as u8,
        })?;
        if self.max_epoch_pass_ticks == 0 || tier_ticks > self.max_epoch_pass_ticks {
            return Err(StampError::TickCapExceeded {
                requested: tier_ticks,
                authorized: self.max_epoch_pass_ticks,
            });
        }
        let mint_pk = self
            .mint_keys
            .get(tier)
            .ok_or(StampError::NoMintKeyForTier(tier as u8))?;
        let grant = stamp_grant(mint_pk.principal(), &env.ctx, u64::from(pass.authorized_ticks));
        self.decide(grant, mint_pk.principal(), tier, requested_ticks)?;
        self.nullifiers.spend_verified(&env.stamp.nullifier, || mint_pk.verify_epoch_pass(pass))
    }

    /// Authmesh's answer for a stamp's grant at this relay: the grant must make the relay's
    /// bandwidth in its epoch serve `tier` for `mint` (`AuthCtx::of_grant`, `acts_for`), and
    /// its slice must admit `ticks` (`Meter::debit` on a fresh meter: the nullifier makes each
    /// grant one-shot).
    fn decide(&self, grant: AuthGrant, mint: PrincipalId, tier: StampTier, ticks: u32) -> Result<(), StampError> {
        let ctx = AuthCtx::of_grant(grant, relay_bandwidth(self.relay_id, self.epoch), self.epoch)
            .ok_or(StampError::NotGranted)?;
        if ctx.acts_for(u32::from(tier as u8)) != mint {
            return Err(StampError::NotGranted);
        }
        if !Meter::default().debit(ctx.grant(), u64::from(ticks)) {
            return Err(StampError::TickCapExceeded {
                requested: ticks,
                authorized: u32::try_from(ctx.grant().cap).unwrap_or(u32::MAX),
            });
        }
        Ok(())
    }

}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_mint(seed_byte: u8) -> PqStampMint {
        PqStampMint::keygen_from_seed([seed_byte; 32])
    }

    #[test]
    fn slbc_descriptor_loads_and_matches_lean_layout() {
        let circuit = stamp_circuit().expect("load onion_stamp_d16.slbc");
        assert_eq!(circuit.num_words(), NUM_WORDS);
        assert_eq!(circuit.pub_io_len(), PUB_IO_LEN);
        assert!(!ONION_STAMP_D16_SLBC.is_empty());
    }

    #[test]
    fn slbc_pin_refuses_a_descriptor_one_bit_off() {
        assert!(slbc_digest_matches_pin(ONION_STAMP_D16_SLBC));
        let mut bad = ONION_STAMP_D16_SLBC.to_vec();
        let last = bad.len() - 1;
        bad[last] ^= 1;
        assert!(!slbc_digest_matches_pin(&bad));
    }

    #[test]
    fn rotate_epoch_refuses_going_back_and_never_readmits_a_spent_pass() {
        let mint = test_mint(0x13);
        let tier = StampTier::StatelessDeadDropPir;
        let keys = || TierMintKeys::single(tier, mint.public_key().clone());
        let env = mint.issue_blind_stamp(&StampMsg::random(42, 7, tier)).expect("issue");
        let compact = env.to_compact();
        let mut verifier = RelayStampVerifier::new(7, 42, keys(), 64, 1024);
        verifier.verify_and_spend_compact(&compact, tier).expect("first spend");
        verifier.rotate_epoch(43, keys()).expect("forward rotation");
        assert_eq!(
            verifier.rotate_epoch(42, keys()),
            Err(StampError::NonMonotonicEpoch { current: 43, next: 42 })
        );
        assert_eq!(
            verifier.rotate_epoch_with_cap(43, keys(), 1),
            Err(StampError::NonMonotonicEpoch { current: 43, next: 43 })
        );
        assert_eq!(verifier.epoch(), 43);
        assert!(verifier.verify_and_spend_compact(&compact, tier).is_err(), "an epoch-42 pass stays dead");
    }

    #[test]
    fn blind_issue_verify_roundtrip_and_wire_codec() {
        let mint = test_mint(0x11);
        let msg = StampMsg::random(42, 7, StampTier::StatelessDeadDropPir);
        let env = mint.issue_blind_stamp(&msg).expect("issue blind stamp");
        assert!(mint.public_key().verify_stamp(&env.ctx, &env.stamp));

        // Wire round-trip for BlindStamp and StampEnvelope.
        let compact = env.to_compact();
        let compact_bytes = compact.to_bytes();
        assert!(compact_bytes.len() <= MAX_BLIND_STAMP_WIRE_BYTES);
        assert_eq!(BlindStamp::from_bytes(&compact_bytes).unwrap(), compact);
        let env_bytes = env.to_bytes();
        assert_eq!(StampEnvelope::from_bytes(&env_bytes).unwrap(), env);

        // Unlinkability: neither client secret nor blinded leaf appears in wire stamp bytes.
        let leaf = msg.leaf_digest().unwrap();
        assert!(!compact_bytes.windows(32).any(|w| w == msg.secret.as_slice()));
        assert!(!compact_bytes.windows(DIGEST50_BYTES).any(|w| w == leaf.as_slice()));

        let mut verifier = RelayStampVerifier::new(
            7,
            42,
            TierMintKeys::single(StampTier::StatelessDeadDropPir, mint.public_key().clone()),
            64,
            1024,
        );
        verifier
            .verify_and_spend_compact(&compact, StampTier::StatelessDeadDropPir)
            .expect("first spend succeeds");
        assert_eq!(verifier.spent_count(), 1);
        assert_eq!(
            verifier.verify_and_spend_compact(&compact, StampTier::StatelessDeadDropPir),
            Err(StampError::DoubleSpend)
        );
    }

    #[test]
    fn multi_client_shared_batch_anonymity_set_verifies_under_one_root() {
        let mint = test_mint(0x22);
        let pk = mint.public_key().clone();
        let epoch = 9u64;
        let tier = StampTier::StatelessDeadDropPir;

        // 8 distinct clients admit leaves for different relays into one shared batch tree.
        let mut clients = Vec::new();
        for i in 0u32..8 {
            let msg = StampMsg::random(epoch, 100 + i, tier);
            let (leaf, factor) = pk.client_blind(&msg).unwrap();
            let admitted = mint.admit_blinded_leaf(epoch, tier, &leaf).unwrap();
            assert_eq!(admitted.slot, i as usize);
            clients.push((msg, factor, admitted));
        }

        // Batch closes: all clients prove against the EXACT SAME signed root + root_sig.
        let mut roots = Vec::new();
        for (msg, factor, admitted) in &clients {
            let membership = mint.batch_membership(epoch, tier, admitted.slot).unwrap();
            roots.push((membership.root, membership.root_sig));
            let env = pk.client_prove_stamp(msg, factor, &membership).unwrap();
            let mut v = RelayStampVerifier::new(
                msg.relay_id,
                epoch,
                TierMintKeys::single(tier, pk.clone()),
                64,
                256,
            );
            v.verify_and_spend_envelope(&env, tier).unwrap();
        }
        assert!(roots.windows(2).all(|w| w[0] == w[1]));
    }

    #[test]
    fn a_stamp_is_refused_at_another_relay_epoch_or_tier_and_when_its_signature_differs() {
        let mint = test_mint(0x33);
        let droplet_mint = test_mint(0x34);
        let pk = mint.public_key().clone();
        let msg = StampMsg::random(10, 1001, StampTier::StatelessDeadDropPir);
        let env = mint.issue_blind_stamp(&msg).unwrap();
        let keys = || {
            TierMintKeys::single(StampTier::StatelessDeadDropPir, pk.clone())
                .with(StampTier::StatelessDroplet, droplet_mint.public_key().clone())
                .unwrap()
        };

        // Relay 2002 refuses relay 1001's stamp: as an envelope its grant covers relay 1001's
        // bandwidth only, and in compact form the proof does not verify for relay 2002.
        let mut wrong_relay = RelayStampVerifier::new(2002, 10, keys(), 64, 256);
        assert_eq!(
            wrong_relay.verify_and_spend_envelope(&env, StampTier::StatelessDeadDropPir),
            Err(StampError::NotGranted)
        );
        assert_eq!(
            wrong_relay.verify_and_spend_compact(&env.stamp, StampTier::StatelessDeadDropPir),
            Err(StampError::InvalidProof)
        );
        assert_eq!(wrong_relay.spent_count(), 0);

        // Another epoch, later or earlier, and another tier are refused by the grant, before
        // the proof is checked.
        for epoch in [9, 11] {
            let mut v = RelayStampVerifier::new(1001, epoch, keys(), 64, 256);
            assert_eq!(
                v.verify_and_spend_envelope(&env, StampTier::StatelessDeadDropPir),
                Err(StampError::NotGranted),
                "epoch {epoch}"
            );
        }
        let mut v = RelayStampVerifier::new(1001, 10, keys(), 64, 256);
        assert_eq!(v.verify_and_spend_envelope(&env, StampTier::StatelessDroplet), Err(StampError::NotGranted));
        assert_eq!(v.spent_count(), 0);

        // A root signature one bit off is refused and records no nullifier.
        let mut bad_sig = env.clone();
        bad_sig.stamp.root_sig[0] ^= 0x01;
        let mut v = RelayStampVerifier::new(
            1001,
            10,
            TierMintKeys::single(StampTier::StatelessDeadDropPir, pk.clone()),
            64,
            256,
        );
        assert_eq!(
            v.verify_and_spend_envelope(&bad_sig, StampTier::StatelessDeadDropPir),
            Err(StampError::InvalidProof)
        );
        assert_eq!(v.spent_count(), 0);
        // The stamp itself still spends after that.
        v.verify_and_spend_envelope(&env, StampTier::StatelessDeadDropPir).unwrap();
    }

    #[test]
    fn epoch_pass_denomination_tier_isolation_and_codec() {
        let mint_short = test_mint(0x41);
        let mint_full = test_mint(0x42);

        // Refuses shared ML-DSA-44 public key across tiers.
        let dup = TierMintKeys::single(StampTier::ConveyorEpochPassShort, mint_short.public_key().clone())
            .with(StampTier::ConveyorEpochPass, mint_short.public_key().clone());
        assert_eq!(
            dup,
            Err(StampError::MintKeySharedAcrossTiers {
                first: StampTier::ConveyorEpochPassShort as u8,
                second: StampTier::ConveyorEpochPass as u8,
            })
        );

        let keys = TierMintKeys::single(StampTier::ConveyorEpochPassShort, mint_short.public_key().clone())
            .with(StampTier::ConveyorEpochPass, mint_full.public_key().clone())
            .unwrap();
        let mut verifier = RelayStampVerifier::new(77, 5, keys, 64, 256);

        let short_pass = mint_short
            .issue_epoch_pass(&StampMsg::random(5, 77, StampTier::ConveyorEpochPassShort))
            .unwrap();
        assert_eq!(short_pass.authorized_ticks, SHORT_EPOCH_PASS_TICKS);

        // Round-trip wire codec.
        let pass_bytes = short_pass.to_bytes();
        assert_eq!(EpochPass::from_bytes(&pass_bytes).unwrap(), short_pass);

        // The same pass relabelled as the full tier does not verify under that tier's key.
        let mut escalated = short_pass.clone();
        escalated.envelope.ctx.tier = StampTier::ConveyorEpochPass as u8;
        escalated.authorized_ticks = DEFAULT_MAX_EPOCH_PASS_TICKS;
        assert_eq!(
            verifier.verify_and_spend_epoch_pass(&escalated, 100),
            Err(StampError::InvalidProof)
        );

        // More ticks than the pass's slice, and none, are refused by the meter.
        for requested in [SHORT_EPOCH_PASS_TICKS + 1, 0] {
            assert_eq!(
                verifier.verify_and_spend_epoch_pass(&short_pass, requested),
                Err(StampError::TickCapExceeded { requested, authorized: SHORT_EPOCH_PASS_TICKS })
            );
        }
        // Another relay, and another epoch on either side, are refused by the grant.
        let short_keys =
            || TierMintKeys::single(StampTier::ConveyorEpochPassShort, mint_short.public_key().clone());
        for (relay, epoch) in [(78, 5), (77, 4), (77, 6)] {
            let mut v = RelayStampVerifier::new(relay, epoch, short_keys(), 64, 256);
            assert_eq!(
                v.verify_and_spend_epoch_pass(&short_pass, 32),
                Err(StampError::NotGranted),
                "relay {relay} epoch {epoch}"
            );
        }
        // A relay whose ceiling is below the pass's denomination refuses it.
        let mut low = RelayStampVerifier::new(77, 5, short_keys(), 64, 256).with_max_epoch_pass_ticks(32);
        assert_eq!(
            low.verify_and_spend_epoch_pass(&short_pass, 16),
            Err(StampError::TickCapExceeded { requested: SHORT_EPOCH_PASS_TICKS, authorized: 32 })
        );
        assert_eq!(verifier.spent_count(), 0);

        // Honest spend succeeds once, then double-spend fails.
        verifier.verify_and_spend_epoch_pass(&short_pass, 32).unwrap();
        assert_eq!(
            verifier.verify_and_spend_epoch_pass(&short_pass, 32),
            Err(StampError::DoubleSpend)
        );
    }

    #[test]
    fn the_grant_of_a_stamp_is_decided_on_relay_epoch_tier_and_ticks() {
        let mint = test_mint(0x55);
        let root = mint.public_key().principal();
        assert_eq!(root, PrincipalGenesis::of_key(mint.public_key().as_bytes()).id());
        let v = RelayStampVerifier::new(7, 42, TierMintKeys::new(), 64, 256);
        let tier = StampTier::ConveyorEpochPassShort;
        let at = |epoch, relay_id, tier: StampTier| StampContext { epoch, relay_id, tier: tier as u8 };
        let grant = |ctx: StampContext| stamp_grant(root, &ctx, u64::from(SHORT_EPOCH_PASS_TICKS));

        // A stamp grant is one the mint could issue from its own authority.
        assert!(grant(at(42, 7, tier)).attenuates(&AuthGrant::own(root)));
        assert_ne!(stamp_bearer(), root);

        assert_eq!(v.decide(grant(at(42, 7, tier)), root, tier, 1), Ok(()));
        assert_eq!(v.decide(grant(at(42, 7, tier)), root, tier, SHORT_EPOCH_PASS_TICKS), Ok(()));
        let refused: [(&str, StampContext, PrincipalId, StampTier); 6] = [
            ("relay", at(42, 8, tier), root, tier),
            ("relay in the epoch word", at(7, 42, tier), root, tier),
            ("earlier epoch", at(41, 7, tier), root, tier),
            ("later epoch", at(43, 7, tier), root, tier),
            ("tier", at(42, 7, StampTier::ConveyorEpochPass), root, tier),
            ("another mint", at(42, 7, tier), root ^ 1, tier),
        ];
        for (what, ctx, mint, tier) in refused {
            assert_eq!(v.decide(grant(ctx), mint, tier, 1), Err(StampError::NotGranted), "{what}");
        }
        for ticks in [0, SHORT_EPOCH_PASS_TICKS + 1] {
            assert_eq!(
                v.decide(grant(at(42, 7, tier)), root, tier, ticks),
                Err(StampError::TickCapExceeded { requested: ticks, authorized: SHORT_EPOCH_PASS_TICKS }),
                "{ticks} ticks"
            );
        }
    }

    #[test]
    fn exact_nullifier_table_handles_zero_and_growth() {
        let mut tbl = ExactNullifierTable::new(64, 4096);
        let zero = [0u8; DIGEST50_BYTES];
        assert!(!tbl.contains(&zero));
        assert!(tbl.check_and_insert(&zero).unwrap());
        assert!(tbl.contains(&zero));
        assert!(!tbl.check_and_insert(&zero).unwrap());

        for i in 1u32..500 {
            let mut nf = [0u8; DIGEST50_BYTES];
            nf[0..4].copy_from_slice(&i.to_le_bytes());
            nf[49] = (i & 0xff) as u8;
            assert!(tbl.check_and_insert(&nf).unwrap());
            assert!(!tbl.check_and_insert(&nf).unwrap());
        }
        assert_eq!(tbl.len(), 500);
        tbl.clear();
        assert!(tbl.is_empty());
        assert!(!tbl.contains(&zero));
    }
}
