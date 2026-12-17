// SPDX-License-Identifier: AGPL-3.0-or-later
//! Block templates: `sigma` derived from the previous block, the height and a target fixed before mining.
//!
//! A [`Header`]'s `sigma` is the one input of the noise and ticket transcripts a miner cannot choose. Here it is
//! [`BlockTemplate::sigma`] = `TurboSHAKE256(prev_hash || height || target || coinbase || tx_root)`: no ticket search can
//! start before the previous block exists (a job can be committed earlier, but its noise and tickets depend on `sigma`),
//! the difficulty is committed before the first nonce, and a proof mined for one parent is worthless on another.
//! [`verify_block`] recomputes `sigma` from the template, checks the parent link and the height, requires the chain's
//! target, and verifies the winning tile at it against the registered weight.

use crate::field::Prime;
use crate::lpn_pouw::{
    denoise_lpn_short_cpu, mine_lpn_cpu, prepare_lpn_plane, prove_lpn_winning_tile,
    verify_lpn_winning_tile, LpnJob, LpnVulkanMiner, LpnWinningTileProof,
};
use crate::pouw::{DigestMode, Dims, Header, Job, TranscriptMode};
use crate::proof_freivalds::{prove_winning_tile, WinningTileProof};
use crate::vulkan_miner::{prepare_plane, Ptq1Weight, VulkanMiner, TILE};
use crate::weight_binding::{
    verify_winning_tile_ptq1, verify_winning_tile_registered, Ptq1WeightOpening, Ptq1WeightTree,
    RegisteredPtq1Weight, RegisteredWeight, WeightOpening,
};
use crate::xof::{ds, merkle_verify, Digest, Merkle, Ts};
use dregg_id::ed448::{Ed448Signature, Ed448SigningKey, Ed448VerifyingKey, PUBLIC_KEY_LEN, SIGNATURE_LEN};
use qsag_cred::{ml_dsa_sign_deterministic, ml_dsa_verify, pk_decode, MlDsaLevel, MlDsaSigningKey};
use std::collections::HashMap;

mod snapshot;

/// Everything a block commits to before mining starts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlockTemplate {
    pub prev_hash: Digest,
    pub height: u64,
    /// Ticket target: a sub-tile wins iff its ticket value is below this.
    pub target: u64,
    pub coinbase: Digest,
    pub tx_root: Digest,
}

/// A mined block: its template, the winning nonce and job root, and the proof of its winning tile.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub template: BlockTemplate,
    pub eta: u64,
    pub root: Digest,
    pub proof: WinningTileProof,
    pub opening: WeightOpening,
}

/// Hash of the genesis block's (absent) parent.
pub const GENESIS_PARENT: Digest = [0u8; 32];

/// Exact fixed-point numerator `2^96` for ASERT difficulty-weighted cumulative work:
/// `target_work(target) = floor(2^96 / target)`.
/// - At easiest target `u64::MAX`: `work = 2^32` (32 bits of fractional headroom, zero collapse).
/// - At hardest target `1`: `work = 2^96` (supports `> 2^31` max-difficulty blocks in `u128`).
pub const WORK_NUMERATOR: u128 = 1u128 << 96;

/// Default numerator of the discounted idle ticket weight `gamma = num / den < 1`.
pub const DEFAULT_IDLE_GAMMA_NUM: u64 = 1;
/// Default denominator of the discounted idle ticket weight `gamma = num / den < 1`.
pub const DEFAULT_IDLE_GAMMA_DEN: u64 = 2;

/// Canonical 32-byte miner identifier derived from a 57-byte RFC 8032 Ed448 verifying key.
pub fn miner_pk_digest(miner_pk: &[u8; PUBLIC_KEY_LEN]) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"dark-pouw/ed448-miner-pk/v1").absorb(miner_pk);
    h.digest()
}

/// FIPS 204 `ML-DSA-44` public key and signature sizes.
pub const MLDSA44_PK_LEN: usize = 1312;
pub const MLDSA44_SIG_LEN: usize = 2420;
/// FIPS 204 context string of the `ML-DSA-44` signature on a `DPWT` checkpoint.
pub const DPWT_MLDSA44_CTX: &[u8] = b"dark-pouw/dpwt-checkpoint";

/// Commitment a bonded worker pins to its `ML-DSA-44` key.
pub fn mldsa44_pk_digest(mldsa44_pk: &[u8]) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"dark-pouw/mldsa44-pk/v1").absorb(mldsa44_pk);
    h.digest()
}

/// Validate a `1312 B` `ML-DSA-44` public key encoding.
pub fn validate_mldsa44_pk(mldsa44_pk: &[u8]) -> Result<Digest, &'static str> {
    if mldsa44_pk.len() != MLDSA44_PK_LEN || pk_decode(&MlDsaLevel::MlDsa44.params(), mldsa44_pk).is_none() {
        return Err("invalid ML-DSA-44 public key");
    }
    Ok(mldsa44_pk_digest(mldsa44_pk))
}

/// Strictly validate a 57-byte Ed448 verifying key (rejecting non-canonical encodings and 4-torsion).
pub fn validate_miner_pk(miner_pk: &[u8; PUBLIC_KEY_LEN]) -> Result<Ed448VerifyingKey, &'static str> {
    Ed448VerifyingKey::from_bytes(*miner_pk).map_err(|_| "invalid or non-canonical Ed448 public key")
}

/// Strictly verify an Ed448 signature under `miner_pk`.
pub fn verify_miner_signature(
    miner_pk: &[u8; PUBLIC_KEY_LEN],
    msg: &[u8],
    signature: &[u8; SIGNATURE_LEN],
) -> bool {
    let Ok(vk) = Ed448VerifyingKey::from_bytes(*miner_pk) else {
        return false;
    };
    vk.verify_strict(msg, &Ed448Signature(*signature)).is_ok()
}

/// Exact integer ASERT difficulty-weighted work for a single useful block at `target`:
/// `floor(WORK_NUMERATOR / max(target, 1))`.
pub const fn target_work(target: u64) -> u128 {
    let t = if target == 0 { 1 } else { target } as u128;
    let w = WORK_NUMERATOR / t;
    if w == 0 { 1 } else { w }
}

/// Exact integer consensus work credited to a verified checkpoint block whose ticket met
/// `required_target` (`W = target_work(required_target)`, `gamma = gamma_num / gamma_den < 1`):
/// - every checkpoint earns the base `gamma * W`;
/// - a useful bounty checkpoint (`is_idle == false`) adds the bonus
///   `min((1 - gamma) * W, fee_burned * work_per_burned_unit)`, bought only by fees irreversibly
///   burned for it, so it reaches the full `W` only when enough fee was burned.
///
/// Idle and useful tickets verify at the same target, so with `fee_burned == 0` a useful checkpoint
/// is exactly an idle one. Paying oneself through a sockpuppet job without burning buys nothing.
/// Consensus derives `work_per_burned_unit` from [`BurnGovernor`], never from a constant.
pub fn checkpoint_block_work(
    required_target: u64,
    is_idle: bool,
    fee_burned: u64,
    work_per_burned_unit: u128,
    gamma_num: u64,
    gamma_den: u64,
) -> u128 {
    assert!(gamma_num >= 1 && gamma_num < gamma_den, "idle weight gamma must satisfy 0 < num < den");
    let full = target_work(required_target);
    let base = ((full * gamma_num as u128) / gamma_den as u128).max(1);
    if is_idle {
        return base;
    }
    base + (fee_burned as u128).saturating_mul(work_per_burned_unit).min(full - base)
}

/// Idle base work `max(1, floor(gamma * W))` of a checkpoint at `required_target`: the first summand
/// of [`checkpoint_block_work`] and the numerator of the governed burn rate.
pub fn idle_block_work(required_target: u64, gamma_num: u64, gamma_den: u64) -> u128 {
    checkpoint_block_work(required_target, true, 0, 0, gamma_num, gamma_den)
}

/// Fractional bits of the fixed-point trailing burn average [`ChainState::burn_ema_fp`].
pub const BURN_EMA_FRAC_BITS: u32 = 16;
/// Default trailing window of the burn average, in blocks (`ema' = ((n - 1) * ema + burn) / n`).
pub const DEFAULT_BURN_EMA_WINDOW: u64 = 16;
/// Default floor of the reference burn, in fee units.
pub const DEFAULT_MIN_BURN_REF: u64 = 1;
/// Largest admissible safety share `eta`, in basis points (`eta <= 1/2`).
pub const MAX_BURN_SAFETY_BPS: u16 = 5_000;
/// Default safety share `eta = 1/2`.
pub const DEFAULT_BURN_SAFETY_BPS: u16 = MAX_BURN_SAFETY_BPS;

/// Endogenous governor of the useful-work burn rate. No price input: the rate is a function of the
/// chain's own difficulty and its own trailing burn.
///
/// With reference burn `ref = max(burn_ema, min_burn_ref)` and `eta = safety_bps / 10_000`,
/// `work_per_burned_unit = floor(eta * idle_block_work / ref)`. Consequences, proved in
/// `PanZk.Layerless.DpwtForkChoice`:
/// - the rate tracks the ASERT target (through `idle_block_work`) and the fee scale (through
///   `burn_ema`), so neither can make it stale;
/// - a useful block that burned anything earns strictly more than an idle one whenever the rate is
///   positive (`governed_useful_strictly_dominates_idle`);
/// - a block burning at most `ref` gains at most `eta * idle_block_work`
///   (`governed_bonus_le_safety_share`), so burning every block at a steady level buys `eta` of an
///   idle block no matter how large the level;
/// - a miner whose cost to mine one block is `c` gets no cheaper cumulative work by burning its own
///   fees whenever `eta * c <= ref` (`governed_self_deal_no_cheaper_than_idle`, strict under strict
///   margin).
///
/// The last condition is where the trust sits. While real demand holds `burn_ema` at or above
/// `eta * c` the property is endogenous. On a chain (or private fork) with no burns the reference
/// falls to `min_burn_ref`, which is then the calibration: set it at or above `eta` times the cheapest
/// credible cost of mining one block, in fee units
/// (`governed_floor_below_cost_lets_self_dealing_undercut_idle` shows the failure below it).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BurnGovernor {
    /// Trailing window `n >= 1` in blocks.
    pub ema_window: u64,
    /// Floor of the reference burn, `> 0`, in fee units.
    pub min_burn_ref: u64,
    /// Safety share `eta` in basis points, `1..=MAX_BURN_SAFETY_BPS`.
    pub safety_bps: u16,
}

impl Default for BurnGovernor {
    fn default() -> Self {
        Self::new(DEFAULT_BURN_EMA_WINDOW, DEFAULT_MIN_BURN_REF, DEFAULT_BURN_SAFETY_BPS)
    }
}

impl BurnGovernor {
    pub fn new(ema_window: u64, min_burn_ref: u64, safety_bps: u16) -> Self {
        assert!(ema_window >= 1, "burn EMA window must be >= 1 block");
        assert!(min_burn_ref >= 1, "min_burn_ref must be > 0");
        assert!((1..=MAX_BURN_SAFETY_BPS).contains(&safety_bps), "safety share must satisfy 0 < eta <= 1/2");
        Self { ema_window, min_burn_ref, safety_bps }
    }

    /// One trailing-average step in [`BURN_EMA_FRAC_BITS`] fixed point:
    /// `floor(((n - 1) * ema + block_fee_burned * 2^16) / n)`.
    pub fn next_burn_ema_fp(&self, burn_ema_fp: u128, block_fee_burned: u64) -> u128 {
        let n = self.ema_window as u128;
        burn_ema_fp.saturating_mul(n - 1).saturating_add((block_fee_burned as u128) << BURN_EMA_FRAC_BITS) / n
    }

    /// Reference burn `max(burn_ema, min_burn_ref)` in [`BURN_EMA_FRAC_BITS`] fixed point.
    pub fn burn_ref_fp(&self, burn_ema_fp: u128) -> u128 {
        burn_ema_fp.max((self.min_burn_ref as u128) << BURN_EMA_FRAC_BITS)
    }

    /// Governed burn rate for a block whose idle base work is `idle_block_work`, given the trailing
    /// burn average of the blocks before it.
    pub fn work_per_burned_unit(&self, idle_block_work: u128, burn_ema_fp: u128) -> u128 {
        governed_work_per_burned_unit(idle_block_work, self.burn_ref_fp(burn_ema_fp), self.safety_bps)
    }
}

/// `floor(idle_block_work * safety_bps * 2^16 / (10_000 * burn_ref_fp))` with `burn_ref_fp > 0` the
/// reference burn in [`BURN_EMA_FRAC_BITS`] fixed point.
pub fn governed_work_per_burned_unit(idle_block_work: u128, burn_ref_fp: u128, safety_bps: u16) -> u128 {
    assert!(burn_ref_fp > 0, "reference burn must be > 0");
    assert!(safety_bps <= MAX_BURN_SAFETY_BPS, "safety share must be <= 1/2");
    // `idle_block_work <= 2^96`, `safety_bps < 2^13`: the numerator stays below `2^125`.
    let num = (idle_block_work * safety_bps as u128) << BURN_EMA_FRAC_BITS;
    num / burn_ref_fp.saturating_mul(10_000)
}

/// Canonical Merkle leaf hash for a registered `PTQ1_0` weight tree root inside `WeightRegistry`.
pub fn weight_registry_leaf(w: &RegisteredPtq1Weight) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"dark-pouw/weight-registry-leaf/v1")
        .absorb(&w.root)
        .absorb_u64(w.k as u64)
        .absorb_u64(w.n as u64);
    h.digest()
}

/// Stateless Merkle inclusion proof that a `RegisteredPtq1Weight` belongs to `weight_registry_root`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WeightRegistryProof {
    pub leaf_index: usize,
    pub total_weights: usize,
    pub path: Vec<Digest>,
}

/// Canonical registry of admissible `Ptq1WeightTree` roots committed under `weight_registry_root`.
pub struct WeightRegistry {
    records: Vec<RegisteredPtq1Weight>,
    tree: Merkle,
}

impl WeightRegistry {
    pub fn commit(records: Vec<RegisteredPtq1Weight>) -> Self {
        assert!(!records.is_empty(), "weight registry must contain at least one registered weight");
        let leaves: Vec<Digest> = records.iter().map(weight_registry_leaf).collect();
        let tree = Merkle::build(leaves);
        Self { records, tree }
    }

    pub fn root(&self) -> Digest {
        self.tree.root()
    }

    pub fn proof_for(&self, w: &RegisteredPtq1Weight) -> Option<WeightRegistryProof> {
        let leaf_index = self.records.iter().position(|r| r == w)?;
        Some(WeightRegistryProof {
            leaf_index,
            total_weights: self.records.len(),
            path: self.tree.path(leaf_index),
        })
    }

    pub fn contains(&self, w: &RegisteredPtq1Weight) -> bool {
        self.records.contains(w)
    }
}

/// Stateless public check that `w` is a canonical leaf of `weight_registry_root`.
pub fn verify_weight_registry_membership(
    weight_registry_root: &Digest,
    w: &RegisteredPtq1Weight,
    proof: &WeightRegistryProof,
) -> bool {
    if proof.total_weights == 0 || proof.leaf_index >= proof.total_weights {
        return false;
    }
    let leaf = weight_registry_leaf(w);
    merkle_verify(weight_registry_root, leaf, proof.leaf_index, &proof.path, proof.total_weights)
}

/// Active bonded worker record gating Sybil-proof 1-pass (`eta == 0`) mining. A worker is bonded
/// under both an Ed448 key and an `ML-DSA-44` key, and its `DPWT` checkpoints carry a signature
/// under each, so forging one needs both a classical and a post-quantum break.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BondedWorkerEntry {
    pub miner_pk: [u8; PUBLIC_KEY_LEN],
    pub miner_id: Digest,
    /// [`mldsa44_pk_digest`] of the worker's `ML-DSA-44` key, fixed at first registration.
    pub mldsa44_pk_hash: Digest,
    /// Era in which the worker's bond was registered; eligible for 1-pass tickets ONLY once
    /// `active_since_era + 1 <= current_era`.
    pub active_since_era: u64,
    pub bond: u64,
}

/// Era-gated bonded-worker set preventing ephemeral-`miner_pk` nonce grinding on 1-pass jobs.
#[derive(Clone, Debug)]
pub struct BondedWorkerSet {
    pub era_length_blocks: u64,
    pub genesis_era: u64,
    pub min_bond: u64,
    workers: HashMap<Digest, BondedWorkerEntry>,
}

impl BondedWorkerSet {
    /// Creates an era-gated bonded-worker set starting at `genesis_era = 1` (so genesis workers
    /// registered at `active_since_era = 0` satisfy `0 + 1 <= 1`, while any worker registered in
    /// `current_era = e` must wait until `e + 1`).
    pub fn new(era_length_blocks: u64, min_bond: u64) -> Self {
        assert!(era_length_blocks >= 1, "era_length_blocks must be >= 1");
        Self { era_length_blocks, genesis_era: 1, min_bond, workers: HashMap::new() }
    }

    /// Era index for block `height`: `genesis_era + height / era_length_blocks`.
    pub fn era_for_height(&self, height: u64) -> u64 {
        self.genesis_era.saturating_add(height / self.era_length_blocks)
    }

    /// Register a bonded worker at `active_since_era` under its Ed448 key (rejecting non-canonical /
    /// 4-torsion keys) and its `ML-DSA-44` key. A top-up must name the `ML-DSA-44` key already pinned.
    pub fn register_worker(
        &mut self,
        miner_pk: [u8; PUBLIC_KEY_LEN],
        mldsa44_pk: &[u8],
        bond: u64,
        active_since_era: u64,
    ) -> Result<Digest, &'static str> {
        let _ = validate_miner_pk(&miner_pk)?;
        let mldsa44_pk_hash = validate_mldsa44_pk(mldsa44_pk)?;
        let miner_id = miner_pk_digest(&miner_pk);
        if let Some(existing) = self.workers.get_mut(&miner_id) {
            if existing.mldsa44_pk_hash != mldsa44_pk_hash {
                return Err("ML-DSA-44 key differs from the one bonded with this Ed448 key");
            }
            existing.bond = existing.bond.saturating_add(bond);
            return Ok(miner_id);
        }
        self.workers.insert(miner_id, BondedWorkerEntry { miner_pk, miner_id, mldsa44_pk_hash, active_since_era, bond });
        Ok(miner_id)
    }

    /// Register a genesis worker (`active_since_era = 0`, immediately eligible at `genesis_era = 1`).
    pub fn register_genesis_worker(
        &mut self,
        miner_pk: [u8; PUBLIC_KEY_LEN],
        mldsa44_pk: &[u8],
        bond: u64,
    ) -> Result<Digest, &'static str> {
        self.register_worker(miner_pk, mldsa44_pk, bond, 0)
    }

    pub fn set_bond(&mut self, miner_id: &Digest, bond: u64) {
        if let Some(entry) = self.workers.get_mut(miner_id) {
            entry.bond = bond;
        }
    }

    pub fn entry(&self, miner_id: &Digest) -> Option<&BondedWorkerEntry> {
        self.workers.get(miner_id)
    }

    /// Enforces `bond >= min_bond` AND `active_since_era + 1 <= current_era`: an attacker cannot
    /// mint ephemeral `miner_pk`s in `current_era` to grind free `eta == 0` passes on one job.
    pub fn is_active_at_era(&self, miner_id: &Digest, current_era: u64) -> bool {
        self.workers.get(miner_id).is_some_and(|e| {
            e.bond >= self.min_bond && e.active_since_era.checked_add(1).is_some_and(|elig| elig <= current_era)
        })
    }

    /// Deterministically sorted list of active bonded miner IDs eligible at `current_era`.
    pub fn active_miners_at_era(&self, current_era: u64) -> Vec<Digest> {
        let mut out: Vec<Digest> = self
            .workers
            .values()
            .filter(|e| e.bond >= self.min_bond && e.active_since_era.checked_add(1).is_some_and(|elig| elig <= current_era))
            .map(|e| e.miner_id)
            .collect();
        out.sort_unstable();
        out
    }

    /// Canonical commitment root to the active bonded-worker set at `current_era`.
    pub fn active_set_root(&self, current_era: u64) -> Digest {
        let mut entries: Vec<BondedWorkerEntry> = self
            .workers
            .values()
            .copied()
            .filter(|e| e.bond >= self.min_bond && e.active_since_era.checked_add(1).is_some_and(|elig| elig <= current_era))
            .collect();
        entries.sort_unstable_by_key(|e| e.miner_id);
        let mut h = Ts::new(ds::NODE);
        h.absorb(b"dark-pouw/bonded-worker-set/v2")
            .absorb_u64(current_era)
            .absorb_u64(entries.len() as u64);
        for e in entries {
            h.absorb(&e.miner_pk).absorb(&e.mldsa44_pk_hash).absorb_u64(e.active_since_era).absorb_u64(e.bond);
        }
        h.digest()
    }
}

impl BlockTemplate {
    pub fn sigma(&self) -> Digest {
        let mut h = Ts::new(ds::LEAF);
        h.absorb(b"dark-pouw/block-template/v1").absorb(&self.prev_hash).absorb_u64(self.height).absorb_u64(self.target);
        h.absorb(&self.coinbase).absorb(&self.tx_root);
        h.digest()
    }

    pub fn header(&self, eta: u64, root: Digest) -> Header {
        Header { sigma: self.sigma(), eta, root }
    }

    /// The template of the block after `parent`, at the same target, coinbase and transaction root.
    pub fn child_of(parent: &Block, coinbase: Digest, tx_root: Digest, target: u64) -> Self {
        Self { prev_hash: block_hash(parent), height: parent.template.height + 1, target, coinbase, tx_root }
    }
}

/// Deterministic 1-pass seed binding `(prev_hash, height, target, job_id, payload_digest, miner_pk)`
/// for bounty-pool jobs where each miner receives at most one pass (`eta == 0`) per `(height, job_id, miner_pk)`.
pub fn derive_job_miner_sigma(
    prev_hash: &Digest,
    height: u64,
    target: u64,
    job_id: u64,
    payload_digest: &Digest,
    miner_pk: &Digest,
) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"dark-pouw/job-miner-sigma/v2")
        .absorb(prev_hash)
        .absorb_u64(height)
        .absorb_u64(target)
        .absorb_u64(job_id)
        .absorb(payload_digest)
        .absorb(miner_pk);
    h.digest()
}

/// Bind a useful-work job sigma to the exact ledger/content commitment of the chain block the
/// resulting ticket is meant to carry. This digest is placed in `BlockTemplate::tx_root`; since
/// the template's sigma derives from `tx_root`, the PoUW search itself is bound to that content.
pub fn bind_job_sigma_to_content(job_sigma: &Digest, content_commitment: &Digest) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"dark-pouw/job-miner-sigma/content/v1")
        .absorb(job_sigma)
        .absorb(content_commitment);
    h.digest()
}

/// Hash of a block: its template's `sigma`, nonce, job root and winning tile coordinates and sub-tile.
pub fn block_hash(b: &Block) -> Digest {
    let p = &b.proof;
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"dark-pouw/block/v1").absorb(&b.template.sigma()).absorb_u64(b.eta).absorb(&b.root);
    h.absorb(&[p.t as u8, p.su, p.sv]).absorb_u32(p.i as u32).absorb_u32(p.l as u32).absorb_u32(p.j as u32).absorb(&p.m_sub);
    h.digest()
}

/// `block` extends the block with hash `parent_hash` at height `parent_height`, carries the chain's `required_target`
/// for that height (the difficulty rule is the caller's: the template only commits to it, it does not set it), its
/// `sigma` is the template's, and its winning tile verifies at that target against the registered weight.
#[allow(clippy::too_many_arguments)]
pub fn verify_block(
    parent_hash: &Digest, parent_height: Option<u64>, required_target: u64, block: &Block, d: &Dims, primes: &[Prime],
    dm: DigestMode, weight: &RegisteredWeight,
) -> bool {
    if dm != DigestMode::TurboShake256 {
        return false;
    }
    let t = &block.template;
    if t.target != required_target {
        return false;
    }
    let height_ok = match parent_height {
        Some(hp) => hp.checked_add(1) == Some(t.height),
        None => t.height == 0 && *parent_hash == GENESIS_PARENT,
    };
    if !height_ok || t.prev_hash != *parent_hash {
        return false;
    }
    let h = t.header(block.eta, block.root);
    verify_winning_tile_registered(&h, d, primes, &block.proof, dm, t.target, weight, &block.opening)
}

/// Mines `template` on `job` (every plane, `ProductTile`): nonces `eta = 1, 2, ...` until a sub-tile ticket is below
/// the template's target, then proves the best one and opens its `B` strip in `weight`. Returns the block and the
/// number of nonces tried.
pub fn mine_block(
    template: &BlockTemplate, job: &crate::pouw::Job, weight: &crate::weight_binding::WeightTree, dm: DigestMode,
) -> (Block, u64) {
    use crate::cheater::mine_plane_honest;
    use crate::pouw::TranscriptMode;
    let root = job.root();
    for eta in 1u64.. {
        let h = template.header(eta, root);
        let res = crate::par::par_map(job.primes.len(), |t| mine_plane_honest(job, &h, t, TranscriptMode::ProductTile, dm, template.target, true).1);
        let Some((t, st)) = res.iter().enumerate().filter(|(_, s)| s.winners > 0).min_by_key(|(_, s)| s.best) else { continue };
        let (i, l, j, su, sv) = st.best_at;
        let proof = crate::proof_freivalds::prove_winning_tile(job, &h, t, i as usize, l as usize, j as usize, su as usize, sv as usize);
        let opening = weight.open(&proof);
        return (Block { template: *template, eta, root, proof, opening }, eta);
    }
    unreachable!()
}

// ---------------------------------------------------------------------------------------------------------
// Exact Integer ASERT Difficulty Retargeting (deterministic fixed-point shifts, zero floating point)
// ---------------------------------------------------------------------------------------------------------

/// Parameters for ASERT (`asert3-2d`) exponential difficulty retargeting:
/// `target_{h+1} = target_anchor * 2^(((t_parent - t_anchor) - target_spacing * (h_parent - h_anchor)) / halflife)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AsertParams {
    /// Target average inter-block spacing in milliseconds.
    pub target_spacing_ms: u64,
    /// Halflife in milliseconds: target doubles / halves per `halflife_ms` of cumulative schedule drift.
    pub halflife_ms: u64,
    /// Minimum allowed ticket target (hardest difficulty, `>= 1`).
    pub min_target: u64,
    /// Maximum allowed ticket target (easiest difficulty, `<= u64::MAX`).
    pub max_target: u64,
}

impl AsertParams {
    pub fn new(target_spacing_ms: u64, halflife_ms: u64, min_target: u64, max_target: u64) -> Self {
        assert!(target_spacing_ms > 0 && halflife_ms > 0);
        assert!(min_target >= 1 && min_target <= max_target);
        Self { target_spacing_ms, halflife_ms, min_target, max_target }
    }
}

/// Exact integer fixed-point evaluation of `base_target * 2^(delta_ms / halflife_ms)` using 16-bit
/// fractional radix (`R = 65536`) and degree-3 minimax polynomial `2^(f / 2^16)` (`error < 10^-6`),
/// clamped to `[min_target, max_target]`. Bit-identical across all architectures (zero float ops).
pub fn asert_scale_target(base_target: u64, delta_ms: i128, halflife_ms: u64, min_target: u64, max_target: u64) -> u64 {
    assert!(halflife_ms > 0 && min_target >= 1 && min_target <= max_target);
    const RADIX_BITS: u32 = 16;
    const RADIX: i128 = 1i128 << RADIX_BITS;
    // Signed floor division toward -infinity so `frac in [0, 65535]`.
    let exponent_fp: i128 = (delta_ms * RADIX).div_euclid(halflife_ms as i128);
    let shifts: i128 = exponent_fp >> RADIX_BITS;
    let frac: u128 = (exponent_fp - (shifts << RADIX_BITS)) as u128;
    // Cubic minimax polynomial for `2^(frac / 65536) * 65536` (ASERT3-2d standard).
    let poly: u128 = 195_766_423_245_049u128 * frac
        + 971_821_376u128 * frac * frac
        + 5_127u128 * frac * frac * frac
        + (1u128 << 47);
    let factor: u128 = (RADIX as u128) + (poly >> 48);
    let scaled: u128 = ((base_target as u128) * factor) >> RADIX_BITS;
    let shifted: u128 = if shifts >= 0 {
        if shifts >= 64 {
            max_target as u128
        } else {
            let s = shifts as u32;
            let hi = scaled.checked_shl(s).unwrap_or(u128::MAX);
            hi.min(max_target as u128)
        }
    } else {
        let rsh = (-shifts) as u32;
        if rsh >= 128 {
            min_target as u128
        } else {
            scaled >> rsh
        }
    };
    (shifted.clamp(min_target as u128, max_target as u128)) as u64
}

/// Anchor-based ASERT consensus rule (zero cumulative rounding drift): computes the exact required
/// target for block `parent_height + 1` given the anchor block and the parent block.
pub fn asert_next_target(
    params: &AsertParams,
    anchor_target: u64,
    anchor_height: u64,
    anchor_time_ms: u64,
    parent_height: u64,
    parent_time_ms: u64,
) -> u64 {
    assert!(parent_height >= anchor_height);
    let blocks_since_anchor = (parent_height - anchor_height) as i128;
    let time_elapsed = (parent_time_ms as i128) - (anchor_time_ms as i128);
    let ideal_elapsed = (params.target_spacing_ms as i128) * blocks_since_anchor;
    asert_scale_target(
        anchor_target,
        time_elapsed - ideal_elapsed,
        params.halflife_ms,
        params.min_target,
        params.max_target,
    )
}

/// Single-step ASERT update: `target_{h+1} = target_h * 2^((t_actual - t_target) / halflife)`.
pub fn asert_step(prev_target: u64, actual_dt_ms: u64, params: &AsertParams) -> u64 {
    let delta = actual_dt_ms as i128 - params.target_spacing_ms as i128;
    asert_scale_target(prev_target, delta, params.halflife_ms, params.min_target, params.max_target)
}

/// Live chain consensus state tracking tip, ASERT difficulty-weighted cumulative work (`cum_work`),
/// discounted idle weight `gamma < 1`, and anchor-based ASERT difficulty schedule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChainState {
    pub tip_hash: Digest,
    pub tip_height: Option<u64>,
    pub tip_time_ms: u64,
    /// ASERT difficulty-weighted cumulative work (consensus fork-choice metric; NEVER block count).
    pub cum_work: u128,
    /// Discounted idle ticket weight numerator (`0 < idle_gamma_num < idle_gamma_den`).
    pub idle_gamma_num: u64,
    /// Discounted idle ticket weight denominator.
    pub idle_gamma_den: u64,
    /// Governor deriving the useful-work burn rate from this state alone.
    pub burn_governor: BurnGovernor,
    /// Trailing average of the fee burned per block, over every applied block (idle blocks count
    /// `0`), in [`BURN_EMA_FRAC_BITS`] fixed point. A block's own burn never enters its own rate.
    pub burn_ema_fp: u128,
    recent_times: [u64; 11],
    time_count: usize,
    pub anchor_target: u64,
    pub anchor_height: u64,
    pub anchor_time_ms: u64,
    pub asert: AsertParams,
}

impl ChainState {
    /// Genesis chain state before block 0 is mined, anchored at `initial_target` and `genesis_time_ms`.
    pub fn new(initial_target: u64, genesis_time_ms: u64, asert: AsertParams) -> Self {
        Self {
            tip_hash: GENESIS_PARENT,
            tip_height: None,
            tip_time_ms: genesis_time_ms,
            cum_work: 0,
            idle_gamma_num: DEFAULT_IDLE_GAMMA_NUM,
            idle_gamma_den: DEFAULT_IDLE_GAMMA_DEN,
            burn_governor: BurnGovernor::default(),
            burn_ema_fp: 0,
            recent_times: [0; 11],
            time_count: 0,
            anchor_target: initial_target,
            anchor_height: 0,
            anchor_time_ms: genesis_time_ms,
            asert,
        }
    }

    /// Configure discounted idle ticket weight `gamma = num / den` (`0 < num < den`).
    pub fn with_idle_gamma(mut self, num: u64, den: u64) -> Self {
        assert!(num >= 1 && num < den, "idle gamma must satisfy 0 < num < den");
        self.idle_gamma_num = num;
        self.idle_gamma_den = den;
        self
    }

    /// Configure the burn-rate governor.
    pub fn with_burn_governor(mut self, governor: BurnGovernor) -> Self {
        self.burn_governor = governor;
        self
    }

    /// Governed consensus work one irreversibly burned fee unit buys for the next block's bonus.
    pub fn work_per_burned_unit(&self) -> u128 {
        let idle = idle_block_work(self.required_target(), self.idle_gamma_num, self.idle_gamma_den);
        self.burn_governor.work_per_burned_unit(idle, self.burn_ema_fp)
    }

    /// [`checkpoint_block_work`] at the current required target and governed burn rate.
    pub fn checkpoint_work(&self, is_idle: bool, fee_burned: u64) -> u128 {
        checkpoint_block_work(
            self.required_target(),
            is_idle,
            fee_burned,
            self.work_per_burned_unit(),
            self.idle_gamma_num,
            self.idle_gamma_den,
        )
    }

    pub fn next_height(&self) -> u64 {
        match self.tip_height {
            None => 0,
            Some(h) => h + 1,
        }
    }

    /// Required ticket target for the next block (anchored at block 0).
    pub fn required_target(&self) -> u64 {
        match self.tip_height {
            None => self.anchor_target,
            Some(h) => asert_next_target(
                &self.asert,
                self.anchor_target,
                self.anchor_height,
                self.anchor_time_ms,
                h,
                self.tip_time_ms,
            ),
        }
    }

    pub fn next_template(&self, coinbase: Digest, tx_root: Digest) -> BlockTemplate {
        BlockTemplate {
            prev_hash: self.tip_hash,
            height: self.next_height(),
            target: self.required_target(),
            coinbase,
            tx_root,
        }
    }

    /// Strict median-time-past and bounded forward drift. The parent-relative
    /// bound also applies to chains replayed with a historical genesis clock.
    pub fn timestamp_valid_at(&self, timestamp: u64, now_ms: u64) -> bool {
        let drift = self.asert.target_spacing_ms.saturating_mul(6);
        let ceiling = self.tip_time_ms.min(now_ms).saturating_add(drift);
        if timestamp > ceiling || timestamp < self.tip_time_ms { return false; }
        if self.time_count == 0 { return true; }
        let mut recent = self.recent_times;
        recent[..self.time_count].sort_unstable();
        timestamp > recent[self.time_count / 2]
    }

    /// Advance the tip after a block has been verified and settled, using the verifier's explicit
    /// clock (`now_ms`). Consensus validation must never import a producer-claimed clock implicitly.
    pub fn advance_at(&mut self, hash: Digest, height: u64, timestamp_ms: u64, now_ms: u64) -> Result<(), &'static str> {
        if height != self.next_height() || !self.timestamp_valid_at(timestamp_ms, now_ms) {
            return Err("invalid next height or timestamp");
        }
        self.apply_verified_tip(hash, height, timestamp_ms);
        Ok(())
    }

    // Pool settlement already checked the timestamp before its first accounting operation.
    pub(crate) fn apply_verified_tip(&mut self, hash: Digest, height: u64, timestamp_ms: u64) {
        let work_delta = target_work(self.required_target());
        self.apply_verified_tip_with_work(hash, height, timestamp_ms, work_delta, 0);
    }

    /// Advance the tip with an explicit verified ASERT work contribution (`work_delta`) and the fee
    /// irreversibly burned for the block (`0` for an idle block), which feeds the trailing burn
    /// average the following blocks are rated against.
    pub fn apply_verified_tip_with_work(
        &mut self,
        hash: Digest,
        height: u64,
        timestamp_ms: u64,
        work_delta: u128,
        fee_burned: u64,
    ) {
        assert_eq!(height, self.next_height());
        self.burn_ema_fp = self.burn_governor.next_burn_ema_fp(self.burn_ema_fp, fee_burned);
        if self.tip_height.is_none() {
            self.anchor_height = 0;
            self.anchor_time_ms = timestamp_ms;
        }
        self.recent_times.rotate_right(1);
        self.recent_times[0] = timestamp_ms;
        self.time_count = (self.time_count + 1).min(self.recent_times.len());
        self.tip_hash = hash;
        self.tip_height = Some(height);
        self.tip_time_ms = timestamp_ms;
        self.cum_work = self.cum_work.saturating_add(work_delta);
    }

    /// Apply a committee-free verified `DPWT` checkpoint directly to consensus state.
    pub fn apply_dpwt_checkpoint(&mut self, verified: &VerifiedDpwtCheckpoint) {
        self.apply_verified_tip_with_work(
            verified.block_hash,
            verified.height,
            verified.timestamp_ms,
            verified.work_delta,
            verified.fee_burned,
        );
    }
}

/// Committee-free consensus fork-choice rule: strictly prefers higher ASERT difficulty-weighted
/// `cum_work` (NEVER block/sub-block count), breaking exact ties by the smaller `tip_hash` read as
/// an unsigned little-endian integer, the order of `PanZk.Layerless.DpwtForkChoice.prefersChain`
/// (`tipHash.toNat`) and of `panzk_zkvm::layerless_spine::prefers_fork`.
pub fn prefers_chain(candidate: &ChainState, current: &ChainState) -> bool {
    candidate.cum_work > current.cum_work
        || (candidate.cum_work == current.cum_work
            && candidate.tip_hash.iter().rev().lt(current.tip_hash.iter().rev()))
}

// ---------------------------------------------------------------------------------------------------------
// PTQ1_0-native Multi-Plane Block & Single-Plane LPN-PoUW Block (GPU + CPU Mining & Verification)
// ---------------------------------------------------------------------------------------------------------

/// A mined 5-plane (or multi-plane) MLWE block bound directly to a `PTQ1_0` registered weight root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ptq1Block {
    pub template: BlockTemplate,
    pub timestamp_ms: u64,
    pub eta: u64,
    pub root: Digest,
    pub proof: WinningTileProof,
    pub opening: Ptq1WeightOpening,
}

pub fn ptq1_block_hash(b: &Ptq1Block) -> Digest {
    let p = &b.proof;
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"dark-pouw/ptq1-block/v1")
        .absorb(&b.template.sigma())
        .absorb_u64(b.timestamp_ms)
        .absorb_u64(b.eta)
        .absorb(&b.root)
        .absorb(&[p.t as u8, p.su, p.sv])
        .absorb_u32(p.i as u32)
        .absorb_u32(p.l as u32)
        .absorb_u32(p.j as u32)
        .absorb(&p.m_sub);
    h.digest()
}

/// Verifies a `PTQ1_0`-native block's winning tile at its own template's target: `PTQ1_0` Merkle root
/// and full-block / off-diagonal sub-block / Kronecker unfolding rank admissibility. Whether the
/// template extends the chain (parent, height, target) is the chain cell's check.
pub fn verify_ptq1_block(
    block: &Ptq1Block, d: &Dims, primes: &[Prime], dm: DigestMode, weight: &RegisteredPtq1Weight,
) -> bool {
    let t = &block.template;
    let h = t.header(block.eta, block.root);
    verify_winning_tile_ptq1(&h, d, primes, &block.proof, dm, t.target, weight, &block.opening)
}

/// Result of GPU block mining for multi-plane `PTQ1_0` MLWE.
pub struct GpuMinedPtq1Block {
    pub block: Ptq1Block,
    /// Denoised residue planes (`n_out x N` entries `< p_t` per plane) ready for CRT + lift + settlement.
    pub denoised_planes: Vec<Vec<u32>>,
    pub nonces_tried: u64,
    pub host_prep_ms: f64,
    pub gpu_upload_ms: f64,
    pub gpu_mine_ms: f64,
    pub gpu_denoise_ms: f64,
    pub tm_used: usize,
}

/// Mines `template` on `job` across every prime plane using `VulkanMiner` (`PTQ1_0`-native, automatic
/// `TM in {16, 32, 64, 128}` dispatch), denoises the winning nonce's `n_out` active rows on GPU, and opens
/// the winning `128 x 128` `PTQ1_0` block from `weight`.
#[allow(clippy::too_many_arguments)]
pub fn mine_block_gpu(
    miner: &mut VulkanMiner,
    template: &BlockTemplate,
    timestamp_ms: u64,
    job: &Job,
    weight: &Ptq1WeightTree,
    dm: DigestMode,
    n_out: usize,
) -> Result<GpuMinedPtq1Block, String> {
    let root = job.root();
    let d = &job.dims;
    let mut host_prep_ms = 0.0;
    let mut gpu_upload_ms = 0.0;
    let mut gpu_mine_ms = 0.0;
    let mut tm_used = 128;

    for eta in 1u64.. {
        let h = template.header(eta, root);
        let tp = std::time::Instant::now();
        let ops_vec: Vec<_> = crate::par::par_map(job.primes.len(), |t| {
            prepare_plane(&job.a[t], &h, t, d, &job.primes[t])
        });
        host_prep_ms += tp.elapsed().as_secs_f64() * 1e3;

        let mut c_primes = Vec::with_capacity(job.primes.len());
        let mut best = (u64::MAX, 0usize, (0u16, 0u16, 0u16, 0u8, 0u8));
        let mut total_winners = 0u64;
        for (t, ops) in ops_vec.iter().enumerate() {
            let g = miner.mine_plane(ops, d, TranscriptMode::ProductTile, dm, template.target, true, n_out)?;
            gpu_upload_ms += g.upload_ms;
            gpu_mine_ms += g.kernel_ms;
            tm_used = g.tm_used;
            total_winners += g.stats.winners;
            if g.stats.best < best.0 {
                best = (g.stats.best, t, g.stats.best_at);
            }
            c_primes.push(g.c_prime);
        }
        if total_winners == 0 {
            continue;
        }
        // Winning nonce: denoise once on GPU (`n_out` active rows) and build proof + PTQ1_0 opening.
        let td = std::time::Instant::now();
        let mut denoised_planes = Vec::with_capacity(job.primes.len());
        for t in 0..job.primes.len() {
            let (den, _kms) = miner.denoise_plane_gpu(&job.a[t], &ops_vec[t], d, &job.primes[t], &c_primes[t], n_out)?;
            denoised_planes.push(den);
        }
        let gpu_denoise_ms = td.elapsed().as_secs_f64() * 1e3;

        let (_, bt, (i, l, j, su, sv)) = best;
        let proof = prove_winning_tile(job, &h, bt, i as usize, l as usize, j as usize, su as usize, sv as usize);
        let opening = weight.open(&proof);
        let block = Ptq1Block { template: *template, timestamp_ms, eta, root, proof, opening };
        return Ok(GpuMinedPtq1Block {
            block,
            denoised_planes,
            nonces_tried: eta,
            host_prep_ms,
            gpu_upload_ms,
            gpu_mine_ms,
            gpu_denoise_ms,
            tm_used,
        });
    }
    unreachable!()
}

/// 1-pass (`eta == 0`) GPU miner for multi-plane `PTQ1_0` MLWE bounty jobs.
/// Evaluates ONLY `eta = 0` and returns `Ok(None)` if no sub-tile beats `template.target`,
/// so each miner gets at most one deterministic pass per `(height, job_id, miner_pk)`.
#[allow(clippy::too_many_arguments)]
pub fn mine_block_gpu_one_pass(
    miner: &mut VulkanMiner,
    template: &BlockTemplate,
    timestamp_ms: u64,
    job: &Job,
    weight: &Ptq1WeightTree,
    dm: DigestMode,
    n_out: usize,
) -> Result<Option<GpuMinedPtq1Block>, String> {
    let eta = 0u64;
    let root = job.root();
    let d = &job.dims;
    let h = template.header(eta, root);

    let tp = std::time::Instant::now();
    let ops_vec: Vec<_> = crate::par::par_map(job.primes.len(), |t| {
        prepare_plane(&job.a[t], &h, t, d, &job.primes[t])
    });
    let host_prep_ms = tp.elapsed().as_secs_f64() * 1e3;

    let mut gpu_upload_ms = 0.0;
    let mut gpu_mine_ms = 0.0;
    let mut tm_used = 128;
    let mut c_primes = Vec::with_capacity(job.primes.len());
    let mut best = (u64::MAX, 0usize, (0u16, 0u16, 0u16, 0u8, 0u8));
    let mut total_winners = 0u64;
    for (t, ops) in ops_vec.iter().enumerate() {
        let g = miner.mine_plane(ops, d, TranscriptMode::ProductTile, dm, template.target, true, n_out)?;
        gpu_upload_ms += g.upload_ms;
        gpu_mine_ms += g.kernel_ms;
        tm_used = g.tm_used;
        total_winners += g.stats.winners;
        if g.stats.best < best.0 {
            best = (g.stats.best, t, g.stats.best_at);
        }
        c_primes.push(g.c_prime);
    }
    if total_winners == 0 {
        return Ok(None);
    }

    let td = std::time::Instant::now();
    let mut denoised_planes = Vec::with_capacity(job.primes.len());
    for t in 0..job.primes.len() {
        let (den, _kms) = miner.denoise_plane_gpu(&job.a[t], &ops_vec[t], d, &job.primes[t], &c_primes[t], n_out)?;
        denoised_planes.push(den);
    }
    let gpu_denoise_ms = td.elapsed().as_secs_f64() * 1e3;

    let (_, bt, (i, l, j, su, sv)) = best;
    let proof = prove_winning_tile(job, &h, bt, i as usize, l as usize, j as usize, su as usize, sv as usize);
    let opening = weight.open(&proof);
    let block = Ptq1Block { template: *template, timestamp_ms, eta, root, proof, opening };
    Ok(Some(GpuMinedPtq1Block {
        block,
        denoised_planes,
        nonces_tried: 1,
        host_prep_ms,
        gpu_upload_ms,
        gpu_mine_ms,
        gpu_denoise_ms,
        tm_used,
    }))
}

/// A mined single-plane exact `LPN-PoUW` block over `GF(M31)` bound directly to a `PTQ1_0` registered weight.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LpnBlock {
    pub template: BlockTemplate,
    pub timestamp_ms: u64,
    pub eta: u64,
    pub root: Digest,
    pub proof: LpnWinningTileProof,
}

pub fn lpn_block_hash(b: &LpnBlock) -> Digest {
    let p = &b.proof;
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"dark-pouw/lpn-block/v1")
        .absorb(&b.template.sigma())
        .absorb_u64(b.timestamp_ms)
        .absorb_u64(b.eta)
        .absorb(&b.root)
        .absorb(&p.a_root)
        .absorb(&[p.su, p.sv])
        .absorb_u32(p.i as u32)
        .absorb_u32(p.l as u32)
        .absorb_u32(p.j as u32);
    for &v in &p.m_sub {
        h.absorb_u32(v);
    }
    h.digest()
}

/// Verifies a single-plane `LPN-PoUW` block's winning tile at its own template's target: job root,
/// `A`-strip proof, `PTQ1_0` weight Merkle proof, and full/off-diagonal/Kronecker admissibility over
/// `GF(M31)`. Whether the template extends the chain (parent, height, target) is the chain cell's check.
pub fn verify_lpn_block(block: &LpnBlock, d: &Dims, dm: DigestMode, weight: &RegisteredPtq1Weight) -> bool {
    let t = &block.template;
    let h = t.header(block.eta, block.root);
    verify_lpn_winning_tile(&h, d, &block.proof, dm, t.target, weight)
}

/// Result of mining a single-plane exact `LPN-PoUW` block (GPU or CPU).
pub struct MinedLpnBlock {
    pub block: LpnBlock,
    /// Denoised exact `Y = X' W mod M31` on the `job.t_tok` active rows, ready for settlement.
    pub y_denoised: Vec<u32>,
    pub nonces_tried: u64,
    pub host_prep_ms: f64,
    pub gpu_upload_ms: f64,
    pub mine_ms: f64,
    pub denoise_ms: f64,
    pub tm_used: usize,
}

/// Mines a single-plane `LPN-PoUW` block on GPU using `LpnVulkanMiner` (`dark-pouw/lpn_pouw.comp`).
pub fn mine_block_lpn_gpu(
    miner: &mut LpnVulkanMiner,
    template: &BlockTemplate,
    timestamp_ms: u64,
    job: &LpnJob,
    weight: &Ptq1WeightTree,
    dm: DigestMode,
) -> Result<MinedLpnBlock, String> {
    let root = job.root();
    let d = &job.dims;
    let mut host_prep_ms = 0.0;
    let mut gpu_upload_ms = 0.0;
    let mut mine_ms = 0.0;

    for eta in 1u64.. {
        let h = template.header(eta, root);
        let tp = std::time::Instant::now();
        let ops = prepare_lpn_plane(&job.a_pad, &h, d);
        host_prep_ms += tp.elapsed().as_secs_f64() * 1e3;

        let g = miner.mine_plane(&ops, d, TranscriptMode::ProductTile, dm, template.target, true, job.t_tok)?;
        gpu_upload_ms += g.upload_ms;
        mine_ms += g.kernel_ms;
        if g.stats.winners == 0 {
            continue;
        }
        let td = std::time::Instant::now();
        let (y_denoised, _dkms) = miner.denoise_gpu(&job.a_pad, &ops, d, &g.c_prime, job.t_tok)?;
        let denoise_ms = td.elapsed().as_secs_f64() * 1e3;

        let (i, l, j, su, sv) = g.stats.best_at;
        let proof = prove_lpn_winning_tile(job, weight, &h, i as usize, l as usize, j as usize, su as usize, sv as usize);
        let block = LpnBlock { template: *template, timestamp_ms, eta, root, proof };
        return Ok(MinedLpnBlock {
            block,
            y_denoised,
            nonces_tried: eta,
            host_prep_ms,
            gpu_upload_ms,
            mine_ms,
            denoise_ms,
            tm_used: g.tm_used,
        });
    }
    unreachable!()
}

/// 1-pass (`eta == 0`) GPU miner for single-plane `LPN-PoUW` bounty jobs.
/// Evaluates ONLY `eta = 0` and returns `Ok(None)` if no sub-tile beats `template.target`.
pub fn mine_block_lpn_gpu_one_pass(
    miner: &mut LpnVulkanMiner,
    template: &BlockTemplate,
    timestamp_ms: u64,
    job: &LpnJob,
    weight: &Ptq1WeightTree,
    dm: DigestMode,
) -> Result<Option<MinedLpnBlock>, String> {
    let eta = 0u64;
    let root = job.root();
    let d = &job.dims;
    let h = template.header(eta, root);

    let tp = std::time::Instant::now();
    let ops = prepare_lpn_plane(&job.a_pad, &h, d);
    let host_prep_ms = tp.elapsed().as_secs_f64() * 1e3;

    let g = miner.mine_plane(&ops, d, TranscriptMode::ProductTile, dm, template.target, true, job.t_tok)?;
    if g.stats.winners == 0 {
        return Ok(None);
    }

    let td = std::time::Instant::now();
    let (y_denoised, _dkms) = miner.denoise_gpu(&job.a_pad, &ops, d, &g.c_prime, job.t_tok)?;
    let denoise_ms = td.elapsed().as_secs_f64() * 1e3;

    let (i, l, j, su, sv) = g.stats.best_at;
    let proof = prove_lpn_winning_tile(job, weight, &h, i as usize, l as usize, j as usize, su as usize, sv as usize);
    let block = LpnBlock { template: *template, timestamp_ms, eta, root, proof };
    Ok(Some(MinedLpnBlock {
        block,
        y_denoised,
        nonces_tried: 1,
        host_prep_ms,
        gpu_upload_ms: g.upload_ms,
        mine_ms: g.kernel_ms,
        denoise_ms,
        tm_used: g.tm_used,
    }))
}

/// Mines a single-plane `LPN-PoUW` block on CPU (`mine_lpn_cpu` + `denoise_lpn_short_cpu`).
pub fn mine_block_lpn_cpu(
    template: &BlockTemplate,
    timestamp_ms: u64,
    job: &LpnJob,
    w_ptq: &Ptq1Weight,
    w_i8: &[i8],
    weight: &Ptq1WeightTree,
    dm: DigestMode,
) -> MinedLpnBlock {
    let root = job.root();
    let d = &job.dims;
    let mut host_prep_ms = 0.0;
    let mut mine_ms = 0.0;

    for eta in 1u64.. {
        let h = template.header(eta, root);
        let tp = std::time::Instant::now();
        let ops = prepare_lpn_plane(&job.a_pad, &h, d);
        host_prep_ms += tp.elapsed().as_secs_f64() * 1e3;

        let tm = std::time::Instant::now();
        let (c_prime, st) = mine_lpn_cpu(&ops, w_ptq, d, TranscriptMode::ProductTile, dm, template.target, true);
        mine_ms += tm.elapsed().as_secs_f64() * 1e3;
        if st.winners == 0 {
            continue;
        }
        let td = std::time::Instant::now();
        let y_denoised = denoise_lpn_short_cpu(&job.a_pad, &ops, w_i8, d, &c_prime, job.t_tok);
        let denoise_ms = td.elapsed().as_secs_f64() * 1e3;

        let (i, l, j, su, sv) = st.best_at;
        let proof = prove_lpn_winning_tile(job, weight, &h, i as usize, l as usize, j as usize, su as usize, sv as usize);
        let block = LpnBlock { template: *template, timestamp_ms, eta, root, proof };
        return MinedLpnBlock {
            block,
            y_denoised,
            nonces_tried: eta,
            host_prep_ms,
            gpu_upload_ms: 0.0,
            mine_ms,
            denoise_ms,
            tm_used: d.m.min(128),
        };
    }
    unreachable!()
}

/// 1-pass (`eta == 0`) CPU miner for single-plane `LPN-PoUW` bounty jobs.
/// Evaluates ONLY `eta = 0` and returns `None` if no sub-tile beats `template.target`.
pub fn mine_block_lpn_cpu_one_pass(
    template: &BlockTemplate,
    timestamp_ms: u64,
    job: &LpnJob,
    w_ptq: &Ptq1Weight,
    w_i8: &[i8],
    weight: &Ptq1WeightTree,
    dm: DigestMode,
) -> Option<MinedLpnBlock> {
    let eta = 0u64;
    let root = job.root();
    let d = &job.dims;
    let h = template.header(eta, root);

    let tp = std::time::Instant::now();
    let ops = prepare_lpn_plane(&job.a_pad, &h, d);
    let host_prep_ms = tp.elapsed().as_secs_f64() * 1e3;

    let tm = std::time::Instant::now();
    let (c_prime, st) = mine_lpn_cpu(&ops, w_ptq, d, TranscriptMode::ProductTile, dm, template.target, true);
    let mine_ms = tm.elapsed().as_secs_f64() * 1e3;
    if st.winners == 0 {
        return None;
    }

    let td = std::time::Instant::now();
    let y_denoised = denoise_lpn_short_cpu(&job.a_pad, &ops, w_i8, d, &c_prime, job.t_tok);
    let denoise_ms = td.elapsed().as_secs_f64() * 1e3;

    let (i, l, j, su, sv) = st.best_at;
    let proof = prove_lpn_winning_tile(job, weight, &h, i as usize, l as usize, j as usize, su as usize, sv as usize);
    let block = LpnBlock { template: *template, timestamp_ms, eta, root, proof };
    Some(MinedLpnBlock {
        block,
        y_denoised,
        nonces_tried: 1,
        host_prep_ms,
        gpu_upload_ms: 0.0,
        mine_ms,
        denoise_ms,
        tm_used: d.m.min(128),
    })
}

// ---------------------------------------------------------------------------------------------------------
// Committee-Free Public Stateless DPWT Checkpoint Verifier (Consensus Fork-Choice Work Rule)
// ---------------------------------------------------------------------------------------------------------

/// Consensus work mode of a public `DPWT` checkpoint block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DpwtTicketKind {
    /// Useful 1-pass (`eta == 0`) inference ticket bound to `(prev, height, target, job_id, payload_digest, bonded_miner_pk)`.
    UsefulBounty {
        job_id: u64,
        payload_digest: Digest,
        miner_pk: [u8; PUBLIC_KEY_LEN],
    },
    /// Idle audit ticket against a canonically registered weight root, credited the base
    /// `gamma * W` only.
    IdleAudit {
        miner_pk: [u8; PUBLIC_KEY_LEN],
    },
}

impl DpwtTicketKind {
    pub fn miner_pk(&self) -> &[u8; PUBLIC_KEY_LEN] {
        match self {
            DpwtTicketKind::UsefulBounty { miner_pk, .. } | DpwtTicketKind::IdleAudit { miner_pk } => miner_pk,
        }
    }

    pub fn is_idle(&self) -> bool {
        matches!(self, DpwtTicketKind::IdleAudit { .. })
    }
}

/// Public stateless `DPWT` winning-tile proof payload (either 1-plane `LPN-PoUW` or multi-plane `PTQ1_0`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DpwtProofPayload {
    LpnM31 {
        block: LpnBlock,
        dims: Dims,
        dm: DigestMode,
    },
    MlwePtq1 {
        block: Ptq1Block,
        dims: Dims,
        primes: Vec<Prime>,
        dm: DigestMode,
    },
}

impl DpwtProofPayload {
    pub fn template(&self) -> &BlockTemplate {
        match self {
            DpwtProofPayload::LpnM31 { block, .. } => &block.template,
            DpwtProofPayload::MlwePtq1 { block, .. } => &block.template,
        }
    }

    pub fn timestamp_ms(&self) -> u64 {
        match self {
            DpwtProofPayload::LpnM31 { block, .. } => block.timestamp_ms,
            DpwtProofPayload::MlwePtq1 { block, .. } => block.timestamp_ms,
        }
    }

    pub fn eta(&self) -> u64 {
        match self {
            DpwtProofPayload::LpnM31 { block, .. } => block.eta,
            DpwtProofPayload::MlwePtq1 { block, .. } => block.eta,
        }
    }

    pub fn block_hash(&self) -> Digest {
        match self {
            DpwtProofPayload::LpnM31 { block, .. } => lpn_block_hash(block),
            DpwtProofPayload::MlwePtq1 { block, .. } => ptq1_block_hash(block),
        }
    }
}

/// Canonical consensus proof shape for a registered `PTQ1_0` weight: one 16-row token batch,
/// the registered matrix dimensions, 128×128 tiles, exact 5-plane `Q5` for MLWE payloads, and
/// TurboSHAKE-256 ticket/leaf hashing. A prover may not substitute a weaker transcript hash,
/// a different prime tower, or looser dimensions.
pub fn canonical_dpwt_dims(weight: &RegisteredPtq1Weight) -> Dims {
    Dims { m: 16, k: weight.k, n: weight.n, r: TILE }
}

pub fn dpwt_payload_matches_consensus(payload: &DpwtProofPayload, weight: &RegisteredPtq1Weight) -> bool {
    let canonical = canonical_dpwt_dims(weight);
    match payload {
        DpwtProofPayload::LpnM31 { dims, dm, .. } => {
            *dims == canonical && *dm == DigestMode::TurboShake256
        }
        DpwtProofPayload::MlwePtq1 { dims, primes, dm, .. } => {
            *dims == canonical
                && *dm == DigestMode::TurboShake256
                && *primes == crate::bonsai_ternary_pouw::primes5()
        }
    }
}

/// Commit the exact consensus parameters into the ticket transcript, so a signed ticket cannot be
/// re-attached to the same block hash with different dimensions, primes, or digest mode metadata.
pub fn absorb_dpwt_payload_params(h: &mut Ts, payload: &DpwtProofPayload) {
    match payload {
        DpwtProofPayload::LpnM31 { dims, dm, .. } => {
            h.absorb(&[1u8, *dm as u8]);
            h.absorb_u64(dims.m as u64).absorb_u64(dims.k as u64).absorb_u64(dims.n as u64).absorb_u64(dims.r as u64);
        }
        DpwtProofPayload::MlwePtq1 { dims, primes, dm, .. } => {
            h.absorb(&[2u8, *dm as u8]);
            h.absorb_u64(dims.m as u64).absorb_u64(dims.k as u64).absorb_u64(dims.n as u64).absorb_u64(dims.r as u64);
            h.absorb_u64(primes.len() as u64);
            for prime in primes {
                h.absorb_u64(prime.p as u64);
            }
        }
    }
}

/// Self-contained public `DPWT` checkpoint block verified with ZERO custodian secret keys. It is
/// signed twice over [`dpwt_checkpoint_signing_digest`]: Ed448 under the miner key, and
/// `ML-DSA-44` (context [`DPWT_MLDSA44_CTX`]) under the key the worker bonded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DpwtCheckpointBlock {
    pub kind: DpwtTicketKind,
    pub payload: DpwtProofPayload,
    pub weight: RegisteredPtq1Weight,
    pub weight_proof: WeightRegistryProof,
    pub signature: [u8; SIGNATURE_LEN],
    /// `1312 B` `ML-DSA-44` public key; its [`mldsa44_pk_digest`] must be the bonded one.
    pub mldsa44_pk: Vec<u8>,
    /// `2420 B` `ML-DSA-44` signature.
    pub mldsa44_signature: Vec<u8>,
}

/// Result of committee-free public `DPWT` checkpoint verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedDpwtCheckpoint {
    pub block_hash: Digest,
    pub height: u64,
    pub timestamp_ms: u64,
    pub miner_id: Digest,
    pub work_delta: u128,
    pub next_cum_work: u128,
    pub is_idle: bool,
    /// Fee credited as burned for this checkpoint (`0` when idle).
    pub fee_burned: u64,
}

/// Rejection reasons for committee-free `DPWT` checkpoint verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DpwtReject {
    InvalidSignature,
    /// Missing or invalid `ML-DSA-44` signature.
    InvalidPqSignature,
    /// The `ML-DSA-44` key is not the one the worker bonded.
    PqKeyNotBonded,
    CoinbaseMismatch,
    UnregisteredWeight,
    WorkerNotActiveForEra { active_since_era: Option<u64>, current_era: u64 },
    NonZeroEtaOnOnePass { got: u64 },
    SigmaMismatch,
    PayloadBindingMismatch,
    InvalidTimestamp,
    InvalidProof,
    /// Prover-supplied dimensions/primes/digest mode are not the chain consensus parameters.
    ConsensusParamsMismatch,
}

/// Canonical digest both checkpoint signatures cover: chain ID, ticket kind, checkpoint block hash,
/// weight root, and the signer's `ML-DSA-44` key commitment (so the Ed448 signature also names
/// the post-quantum key).
pub fn dpwt_checkpoint_signing_digest(
    chain_id: &Digest,
    kind: &DpwtTicketKind,
    payload: &DpwtProofPayload,
    weight: &RegisteredPtq1Weight,
    mldsa44_pk_hash: &Digest,
) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"dark-pouw/dpwt-checkpoint-sig/v3")
        .absorb(chain_id)
        .absorb(mldsa44_pk_hash)
        .absorb(&payload.block_hash());
    absorb_dpwt_payload_params(&mut h, payload);
    h.absorb(&weight.root)
        .absorb_u64(weight.k as u64)
        .absorb_u64(weight.n as u64);
    match kind {
        DpwtTicketKind::UsefulBounty { job_id, payload_digest, miner_pk } => {
            h.absorb(&[1u8]).absorb_u64(*job_id).absorb(payload_digest).absorb(miner_pk);
        }
        DpwtTicketKind::IdleAudit { miner_pk } => {
            h.absorb(&[0u8]).absorb(miner_pk);
        }
    }
    h.digest()
}

/// Miner side: sign a `DPWT` checkpoint under both bonded keys (`mldsa44_pk` is `mldsa44_sk`'s key).
#[allow(clippy::too_many_arguments)]
pub fn sign_dpwt_checkpoint(
    chain_id: &Digest,
    kind: DpwtTicketKind,
    payload: DpwtProofPayload,
    weight: RegisteredPtq1Weight,
    weight_proof: WeightRegistryProof,
    ed448_sk: &Ed448SigningKey,
    mldsa44_sk: &MlDsaSigningKey,
    mldsa44_pk: &[u8],
) -> Result<DpwtCheckpointBlock, &'static str> {
    let digest = dpwt_checkpoint_signing_digest(chain_id, &kind, &payload, &weight, &mldsa44_pk_digest(mldsa44_pk));
    let signature = ed448_sk.sign(&digest).to_bytes();
    let mldsa44_signature =
        ml_dsa_sign_deterministic(mldsa44_sk, &digest, DPWT_MLDSA44_CTX).ok_or("ML-DSA-44 signing failed")?;
    Ok(DpwtCheckpointBlock {
        kind,
        payload,
        weight,
        weight_proof,
        signature,
        mldsa44_pk: mldsa44_pk.to_vec(),
        mldsa44_signature,
    })
}

/// Why [`LpnProducer::mine_useful`] made no checkpoint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProduceError {
    /// The one pass found no sub-tile under the target: this job buys no ticket at this height.
    NoWinner,
    Sign(&'static str),
}

/// A bonded miner's keys and its LPN job over a registered `PTQ1_0` weight: what a block producer
/// needs to turn a block's content commitment into a signed useful checkpoint.
pub struct LpnProducer<'a> {
    pub chain_id: &'a Digest,
    pub ed448_sk: &'a Ed448SigningKey,
    pub mldsa44_sk: &'a MlDsaSigningKey,
    pub mldsa44_pk: &'a [u8],
    pub job: &'a LpnJob,
    pub weight: &'a Ptq1Weight,
    pub weight_i8: &'a [i8],
    pub tree: &'a Ptq1WeightTree,
    pub registry_proof: &'a WeightRegistryProof,
}

impl LpnProducer<'_> {
    pub fn miner_pk(&self) -> [u8; PUBLIC_KEY_LEN] {
        *self.ed448_sk.verifying_key().as_bytes()
    }

    pub fn miner_id(&self) -> Digest {
        miner_pk_digest(&self.miner_pk())
    }

    /// Mine the next block of `chain` as job `job_id`, one pass (`eta = 0`), with the template's
    /// transaction root binding the job's sigma to `content` (the block's
    /// `spine_block_content_commitment`), and sign the checkpoint with both keys: the checkpoint
    /// [`verify_dpwt_checkpoint_block_with_content`] takes for that content.
    pub fn mine_useful(
        &self,
        chain: &ChainState,
        job_id: u64,
        timestamp_ms: u64,
        content: &Digest,
    ) -> Result<DpwtCheckpointBlock, ProduceError> {
        let miner_id = self.miner_id();
        let job_sigma = derive_job_miner_sigma(
            &chain.tip_hash,
            chain.next_height(),
            chain.required_target(),
            job_id,
            &self.job.a_root(),
            &miner_id,
        );
        let template = chain.next_template(miner_id, bind_job_sigma_to_content(&job_sigma, content));
        let mined = mine_block_lpn_cpu_one_pass(
            &template,
            timestamp_ms,
            self.job,
            self.weight,
            self.weight_i8,
            self.tree,
            DigestMode::TurboShake256,
        )
        .ok_or(ProduceError::NoWinner)?;
        let kind = DpwtTicketKind::UsefulBounty { job_id, payload_digest: self.job.a_root(), miner_pk: self.miner_pk() };
        let payload = DpwtProofPayload::LpnM31 { block: mined.block, dims: self.job.dims, dm: DigestMode::TurboShake256 };
        sign_dpwt_checkpoint(
            self.chain_id,
            kind,
            payload,
            self.tree.record.clone(),
            self.registry_proof.clone(),
            self.ed448_sk,
            self.mldsa44_sk,
            self.mldsa44_pk,
        )
        .map_err(ProduceError::Sign)
    }
}

/// **100% Public, Stateless, Committee-Free `DPWT` Checkpoint Verifier.**
///
/// Consensus fork-choice validity and `cum_work` accumulation depend ONLY on public state
/// (`state`, `workers`, `weight_registry_root`, `now_ms`, `fee_burned`) — NEVER on custodian
/// `LpnSettleKey` probes or any secret share! Custodian probes gate ONLY off-spine escrow/Tab payout.
///
/// `fee_burned` is the fee the caller's own verified state shows irreversibly burned for this
/// checkpoint (the era-pinned fees burned by the block's turns in the layerless spine). It only sizes
/// the useful-work bonus of
/// [`checkpoint_block_work`]; idle checkpoints ignore it.
pub fn verify_dpwt_checkpoint_block(
    chain_id: &Digest,
    state: &ChainState,
    workers: &BondedWorkerSet,
    weight_registry_root: &Digest,
    now_ms: u64,
    fee_burned: u64,
    checkpoint: &DpwtCheckpointBlock,
) -> Result<VerifiedDpwtCheckpoint, DpwtReject> {
    verify_dpwt_checkpoint_block_impl(
        chain_id,
        state,
        workers,
        weight_registry_root,
        now_ms,
        fee_burned,
        checkpoint,
        None,
    )
}

/// Verify a checkpoint whose template transaction root must additionally commit to the exact
/// ledger content of the caller's chain block. Useful tickets use
/// [`bind_job_sigma_to_content`] over their job-miner sigma; idle-audit tickets must carry the
/// content commitment directly as `tx_root`.
pub fn verify_dpwt_checkpoint_block_with_content(
    chain_id: &Digest,
    state: &ChainState,
    workers: &BondedWorkerSet,
    weight_registry_root: &Digest,
    now_ms: u64,
    fee_burned: u64,
    checkpoint: &DpwtCheckpointBlock,
    content_commitment: &Digest,
) -> Result<VerifiedDpwtCheckpoint, DpwtReject> {
    verify_dpwt_checkpoint_block_impl(
        chain_id,
        state,
        workers,
        weight_registry_root,
        now_ms,
        fee_burned,
        checkpoint,
        Some(content_commitment),
    )
}

/// What a winning ticket states once its own checks pass (`PanZk.Layerless.ChainBlock.Ticket`): the
/// template it was mined at, the nonce, the time, the kind, the block hash, and the chain, weight
/// registry root and era its weight and its miner's bond were checked against. The chain's step reads
/// only this statement; [`verify_dpwt_ticket`] is the relation that makes it true.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DpwtTicketStatement {
    pub chain_id: Digest,
    pub template: BlockTemplate,
    pub eta: u64,
    pub timestamp_ms: u64,
    /// `None` for an idle audit, `Some((job_id, payload_digest))` for one pass over a paid job.
    pub job: Option<(u64, Digest)>,
    pub block_hash: Digest,
    pub registry: Digest,
    pub era: u64,
    pub miner_id: Digest,
}

impl DpwtTicketStatement {
    pub fn is_idle(&self) -> bool {
        self.job.is_none()
    }
}

/// **The ticket's own relation** (`TicketHolds` of `PanZk.Layerless.ChainBlock`): the template names
/// the miner as coinbase, both checkpoint signatures verify over the signing digest under keys the
/// miner bonded, the proof has the chain's consensus shape, its weight is in the registry with root
/// `weight_registry_root`, the miner's bond is active at `era`, a useful ticket's job root is its
/// payload, and the winning tile verifies at the template's own target. Whether the template
/// extends the chain (parent, height, target, time, one pass, content binding) is the chain cell's
/// step, which reads the returned statement.
pub fn verify_dpwt_ticket(
    chain_id: &Digest,
    workers: &BondedWorkerSet,
    weight_registry_root: &Digest,
    era: u64,
    checkpoint: &DpwtCheckpointBlock,
) -> Result<DpwtTicketStatement, DpwtReject> {
    let miner_pk = checkpoint.kind.miner_pk();
    let miner_id = miner_pk_digest(miner_pk);
    let tmpl = checkpoint.payload.template();
    if tmpl.coinbase != miner_id {
        return Err(DpwtReject::CoinbaseMismatch);
    }
    let mldsa44_pk_hash = mldsa44_pk_digest(&checkpoint.mldsa44_pk);
    let sig_digest = dpwt_checkpoint_signing_digest(
        chain_id,
        &checkpoint.kind,
        &checkpoint.payload,
        &checkpoint.weight,
        &mldsa44_pk_hash,
    );
    if !verify_miner_signature(miner_pk, &sig_digest, &checkpoint.signature) {
        return Err(DpwtReject::InvalidSignature);
    }
    if checkpoint.mldsa44_pk.len() != MLDSA44_PK_LEN
        || checkpoint.mldsa44_signature.len() != MLDSA44_SIG_LEN
        || !ml_dsa_verify(
            MlDsaLevel::MlDsa44,
            &checkpoint.mldsa44_pk,
            &sig_digest,
            DPWT_MLDSA44_CTX,
            &checkpoint.mldsa44_signature,
        )
    {
        return Err(DpwtReject::InvalidPqSignature);
    }
    if !dpwt_payload_matches_consensus(&checkpoint.payload, &checkpoint.weight) {
        return Err(DpwtReject::ConsensusParamsMismatch);
    }
    if !verify_weight_registry_membership(weight_registry_root, &checkpoint.weight, &checkpoint.weight_proof) {
        return Err(DpwtReject::UnregisteredWeight);
    }
    if !workers.is_active_at_era(&miner_id, era) {
        let active_since_era = workers.entry(&miner_id).map(|e| e.active_since_era);
        return Err(DpwtReject::WorkerNotActiveForEra { active_since_era, current_era: era });
    }
    if workers.entry(&miner_id).map(|e| e.mldsa44_pk_hash) != Some(mldsa44_pk_hash) {
        return Err(DpwtReject::PqKeyNotBonded);
    }
    let job = match &checkpoint.kind {
        DpwtTicketKind::UsefulBounty { job_id, payload_digest, .. } => {
            let job_root = match &checkpoint.payload {
                DpwtProofPayload::LpnM31 { block, .. } => block.proof.a_root,
                DpwtProofPayload::MlwePtq1 { block, .. } => block.root,
            };
            if job_root != *payload_digest {
                return Err(DpwtReject::PayloadBindingMismatch);
            }
            Some((*job_id, *payload_digest))
        }
        DpwtTicketKind::IdleAudit { .. } => None,
    };
    let proof_ok = match &checkpoint.payload {
        DpwtProofPayload::LpnM31 { block, dims, dm } => verify_lpn_block(block, dims, *dm, &checkpoint.weight),
        DpwtProofPayload::MlwePtq1 { block, dims, primes, dm } => {
            verify_ptq1_block(block, dims, primes, *dm, &checkpoint.weight)
        }
    };
    if !proof_ok {
        return Err(DpwtReject::InvalidProof);
    }
    Ok(DpwtTicketStatement {
        chain_id: *chain_id,
        template: *tmpl,
        eta: checkpoint.payload.eta(),
        timestamp_ms: checkpoint.payload.timestamp_ms(),
        job,
        block_hash: checkpoint.payload.block_hash(),
        registry: *weight_registry_root,
        era,
        miner_id,
    })
}

#[allow(clippy::too_many_arguments)]
fn verify_dpwt_checkpoint_block_impl(
    chain_id: &Digest,
    state: &ChainState,
    workers: &BondedWorkerSet,
    weight_registry_root: &Digest,
    now_ms: u64,
    fee_burned: u64,
    checkpoint: &DpwtCheckpointBlock,
    content_commitment: Option<&Digest>,
) -> Result<VerifiedDpwtCheckpoint, DpwtReject> {
    let next_h = state.next_height();
    let ticket = verify_dpwt_ticket(chain_id, workers, weight_registry_root, workers.era_for_height(next_h), checkpoint)?;
    let tmpl = &ticket.template;
    if !state.timestamp_valid_at(ticket.timestamp_ms, now_ms) {
        return Err(DpwtReject::InvalidTimestamp);
    }
    let req_target = state.required_target();
    if let Some((job_id, payload_digest)) = &ticket.job {
        if ticket.eta != 0 {
            return Err(DpwtReject::NonZeroEtaOnOnePass { got: ticket.eta });
        }
        let job_sigma =
            derive_job_miner_sigma(&state.tip_hash, next_h, req_target, *job_id, payload_digest, &ticket.miner_id);
        let expected_tx_root = content_commitment
            .map(|content| bind_job_sigma_to_content(&job_sigma, content))
            .unwrap_or(job_sigma);
        if tmpl.tx_root != expected_tx_root {
            return Err(DpwtReject::SigmaMismatch);
        }
    } else if content_commitment.is_some_and(|content| tmpl.tx_root != *content) {
        return Err(DpwtReject::SigmaMismatch);
    }
    if tmpl.target != req_target || tmpl.height != next_h || tmpl.prev_hash != state.tip_hash {
        return Err(DpwtReject::InvalidProof);
    }
    let is_idle = ticket.is_idle();
    let work_delta = state.checkpoint_work(is_idle, fee_burned);
    Ok(VerifiedDpwtCheckpoint {
        block_hash: ticket.block_hash,
        height: next_h,
        timestamp_ms: ticket.timestamp_ms,
        miner_id: ticket.miner_id,
        work_delta,
        next_cum_work: state.cum_work.saturating_add(work_delta),
        is_idle,
        fee_burned: if is_idle { 0 } else { fee_burned },
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pouw::Job;
    use crate::proof_freivalds::verify_winning_tile;
    use crate::weight_binding::WeightTree;

    fn setup() -> (Dims, Vec<Prime>, Job, WeightTree) {
        let d = Dims { m: 32, k: 64, n: 64, r: 32 };
        let primes = crate::primes18()[..2].to_vec();
        let mut s = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = |p: u32| {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((s >> 33) % p as u64) as u8
        };
        let a: Vec<Vec<u8>> = primes.iter().map(|f| (0..d.m * d.k).map(|_| next(f.p)).collect()).collect();
        let w: Vec<Vec<u8>> = primes.iter().map(|f| (0..d.k * d.n).map(|_| next(f.p)).collect()).collect();
        let wtree = WeightTree::commit(d.k, d.n, d.r, &primes, &w);
        let job = Job::commit(d, primes.clone(), a, w);
        (d, primes, job, wtree)
    }

    fn target(d: &Dims, planes: usize) -> u64 {
        u64::MAX / ((planes * d.transcript_subtiles()) as u64 / 2).max(1)
    }

    /// A two-block chain verifies link by link; the same proofs fail on any other parent or height.
    #[test]
    fn blocks_chain_and_refuse_another_parent() {
        let (d, primes, job, wt) = setup();
        let dm = DigestMode::TurboShake256;
        let tg = target(&d, primes.len());
        let g_t = BlockTemplate { prev_hash: GENESIS_PARENT, height: 0, target: tg, coinbase: [1; 32], tx_root: [2; 32] };
        let (g, _) = mine_block(&g_t, &job, &wt, dm);
        assert!(verify_block(&GENESIS_PARENT, None, tg, &g, &d, &primes, dm, &wt.record));
        let c_t = BlockTemplate::child_of(&g, [1; 32], [3; 32], tg);
        let (c, _) = mine_block(&c_t, &job, &wt, dm);
        assert!(verify_block(&block_hash(&g), Some(0), tg, &c, &d, &primes, dm, &wt.record));
        // Wrong parent hash, wrong height, genesis rules for a non-genesis block.
        assert!(!verify_block(&[7; 32], Some(0), tg, &c, &d, &primes, dm, &wt.record));
        assert!(!verify_block(&block_hash(&g), Some(1), tg, &c, &d, &primes, dm, &wt.record));
        assert!(!verify_block(&block_hash(&g), None, tg, &c, &d, &primes, dm, &wt.record));
        // Re-parenting the child's proof onto another block: sigma changes, the noised sub-tile no longer matches.
        let other_parent = Block { eta: g.eta + 1, ..g.clone() };
        let moved = Block { template: BlockTemplate { prev_hash: block_hash(&other_parent), ..c.template }, ..c.clone() };
        assert!(!verify_block(&block_hash(&other_parent), Some(0), tg, &moved, &d, &primes, dm, &wt.record));
    }

    /// Pre-mining: work done before the parent exists, on a guessed parent hash, does not verify against the real one.
    #[test]
    fn premined_block_on_a_guessed_parent_is_rejected() {
        let (d, primes, job, wt) = setup();
        let dm = DigestMode::TurboShake256;
        let tg = target(&d, primes.len());
        let g_t = BlockTemplate { prev_hash: GENESIS_PARENT, height: 0, target: tg, coinbase: [1; 32], tx_root: [2; 32] };
        let (g, _) = mine_block(&g_t, &job, &wt, dm);
        let guess = BlockTemplate { prev_hash: [0xee; 32], height: 1, target: tg, coinbase: [1; 32], tx_root: [3; 32] };
        let (pre, _) = mine_block(&guess, &job, &wt, dm);
        let relabelled = Block { template: BlockTemplate { prev_hash: block_hash(&g), ..pre.template }, ..pre };
        assert!(!verify_block(&block_hash(&g), Some(0), tg, &relabelled, &d, &primes, dm, &wt.record));
    }

    /// The target is part of `sigma`, and `verify_block` takes the required target from the chain's rule, not from the
    /// block. A proof re-claimed under a tighter template fails (sigma changes); a block mined at a self-chosen loose
    /// target fails against the chain's target. A verifier that takes the target from the miner (the old bench set
    /// `target = best + 1`) accepts it.
    #[test]
    fn target_is_committed_before_mining() {
        let (d, primes, job, wt) = setup();
        let dm = DigestMode::TurboShake256;
        let tight = target(&d, primes.len()) / 64;
        let g_t = BlockTemplate { prev_hash: GENESIS_PARENT, height: 0, target: tight, coinbase: [1; 32], tx_root: [2; 32] };
        // One nonce under a loose target: its best ticket is usually above the tight one.
        let loose = BlockTemplate { target: u64::MAX, ..g_t };
        let (b, eta) = mine_block(&loose, &job, &wt, dm);
        assert_eq!(eta, 1);
        let h = loose.header(b.eta, b.root);
        let best = crate::pouw::single_ticket(&h, b.proof.t as usize, b.proof.i as usize, b.proof.l as usize, b.proof.j as usize, b.proof.su as usize, b.proof.sv as usize, &b.proof.m_sub, dm);
        assert!(verify_winning_tile(&h, &d, &primes, &b.proof, dm, best + 1), "an after-the-fact target accepts");
        let claimed = Block { template: g_t, ..b.clone() };
        assert!(!verify_block(&GENESIS_PARENT, None, tight, &claimed, &d, &primes, dm, &wt.record));
        // A miner may not choose its own difficulty: the loose block is rejected under the chain's tight target.
        assert!(!verify_block(&GENESIS_PARENT, None, tight, &b, &d, &primes, dm, &wt.record), "a self-chosen target is rejected");
        assert!(verify_block(&GENESIS_PARENT, None, u64::MAX, &b, &d, &primes, dm, &wt.record), "valid only where the rule says u64::MAX");
    }

    #[test]
    fn asert_integer_exact_doubles_halves_monotone_and_converges() {
        let p = AsertParams::new(1_000, 4_000, 1, u64::MAX);
        let base = 1u64 << 48;
        // Exact fixed point at zero drift.
        assert_eq!(asert_scale_target(base, 0, p.halflife_ms, p.min_target, p.max_target), base);
        // Exact doubling at +1 halflife, exact halving at -1 halflife.
        assert_eq!(asert_scale_target(base, 4_000, p.halflife_ms, p.min_target, p.max_target), base * 2);
        assert_eq!(asert_scale_target(base, -4_000, p.halflife_ms, p.min_target, p.max_target), base / 2);
        // Exact quartering at -2 halflives, quadrupling at +2 halflives.
        assert_eq!(asert_scale_target(base, 8_000, p.halflife_ms, p.min_target, p.max_target), base * 4);
        assert_eq!(asert_scale_target(base, -8_000, p.halflife_ms, p.min_target, p.max_target), base / 4);
        // Half-halflife matches sqrt(2) within standard BCH ASERT3-2d cubic error (< 1.5e-4).
        let half = asert_scale_target(base, 2_000, p.halflife_ms, p.min_target, p.max_target);
        let rel = (half as f64 / base as f64 - std::f64::consts::SQRT_2).abs() / std::f64::consts::SQRT_2;
        assert!(rel < 1.5e-4, "half-halflife relative error {rel}");
        // Strict monotonicity across negative and positive deltas.
        let mut prev = 0u64;
        for d in (-12_000i128..=12_000).step_by(250) {
            let cur = asert_scale_target(base, d, p.halflife_ms, p.min_target, p.max_target);
            assert!(cur > prev, "non-monotone at delta {d}: {cur} <= {prev}");
            prev = cur;
        }
        // Anchor-based consensus rule: constant-hashrate chain starting 4x too easy converges to equilibrium.
        let mut st = ChainState::new(base * 4, 0, p);
        // Suppose equilibrium target for 1,000 ms spacing is `base`: actual block time = 1000 * (base / target).
        let mut t = 0u64;
        st.advance_at([1u8; 32], 0, t, t + 1).unwrap();
        for h in 1..=25u64 {
            let tg = st.required_target();
            let dt = ((1_000.0 * (base as f64 / tg as f64)).round() as u64).max(1);
            t += dt;
            st.advance_at([h as u8; 32], h, t, t + 1).unwrap();
        }
        let final_tg = st.required_target();
        let err = (final_tg as f64 - base as f64).abs() / base as f64;
        assert!(err < 0.05, "ASERT did not converge within 5% after 25 blocks: err={err}");
    }

    #[test]
    fn derive_job_miner_sigma_is_deterministic_and_input_sensitive() {
        let prev = [0x11; 32];
        let pdig = [0x22; 32];
        let miner_a = [0xA1; 32];
        let miner_b = [0xB2; 32];
        let s0 = derive_job_miner_sigma(&prev, 7, u64::MAX / 2, 42, &pdig, &miner_a);
        assert_eq!(s0, derive_job_miner_sigma(&prev, 7, u64::MAX / 2, 42, &pdig, &miner_a));
        assert_ne!(s0, derive_job_miner_sigma(&[0x12; 32], 7, u64::MAX / 2, 42, &pdig, &miner_a));
        assert_ne!(s0, derive_job_miner_sigma(&prev, 8, u64::MAX / 2, 42, &pdig, &miner_a));
        assert_ne!(s0, derive_job_miner_sigma(&prev, 7, u64::MAX / 4, 42, &pdig, &miner_a));
        assert_ne!(s0, derive_job_miner_sigma(&prev, 7, u64::MAX / 2, 43, &pdig, &miner_a));
        assert_ne!(s0, derive_job_miner_sigma(&prev, 7, u64::MAX / 2, 42, &[0x23; 32], &miner_a));
        assert_ne!(s0, derive_job_miner_sigma(&prev, 7, u64::MAX / 2, 42, &pdig, &miner_b));
    }
}

#[cfg(test)]
#[test]
fn checks_median_and_future_before_acceptance() {
    let mut chain = ChainState::new(1, 1000, AsertParams::new(100, 1000, 1, 100));
    assert!(!chain.timestamp_valid_at(1601, 1000));
    chain.advance_at([1; 32], 0, 1020, 1021).unwrap();
    assert!(chain.advance_at([2; 32], 1, 1020, 1021).is_err());
    assert_eq!(chain.tip_hash, [1; 32]);
    assert!(!chain.timestamp_valid_at(1020, 1020));
    assert!(chain.timestamp_valid_at(1021, 1020));
}

#[cfg(test)]
mod dpwt_consensus_tests {
    use super::*;
    use crate::bonsai_ternary_pouw::IntWeight;
    use crate::lpn_pouw::LpnJob;
    use crate::vulkan_miner::{Ptq1Weight, TILE};
    use dregg_id::ed448::{Ed448SigningKey, SECRET_KEY_LEN};

    fn test_ed448_key(tag: u8) -> (Ed448SigningKey, [u8; PUBLIC_KEY_LEN], Digest) {
        let sk = Ed448SigningKey::from_seed([tag; SECRET_KEY_LEN]);
        let pk = *sk.verifying_key().as_bytes();
        let id = miner_pk_digest(&pk);
        (sk, pk, id)
    }

    fn test_mldsa44_key(tag: u8) -> (Vec<u8>, MlDsaSigningKey) {
        qsag_cred::ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[tag; 32])
    }

    fn test_ptq1_fixture(seed: u64) -> (IntWeight, Ptq1Weight, Ptq1WeightTree, LpnJob, Dims) {
        let (k, n) = (256usize, 128usize);
        let mut s = seed;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (s >> 33) as u32
        };
        let codes: Vec<i8> = (0..n * k).map(|_| (next() % 3) as i8 - 1).collect();
        let scales = vec![0.01f32; n * k / TILE];
        let iw = IntWeight::from_ternary("dpwt_consensus", &codes, &scales, n, k, 10);
        let ptq = Ptq1Weight::from_int_weight(&iw.w, k, n).unwrap();
        let wtree = Ptq1WeightTree::commit(&ptq);
        let dims = Dims { m: 16, k, n, r: TILE };
        let a_pad: Vec<u32> = (0..dims.m * k).map(|i| ((i as u64 * 1_000_003 + 19) % crate::lpn_mask::P31) as u32).collect();
        let job = LpnJob::commit_raw(a_pad, 16, dims, wtree.record.root);
        (iw, ptq, wtree, job, dims)
    }

    /// Committee-free `DPWT` checkpoint verification succeeds with ZERO custodian keys, rejects
    /// unregistered weights, rejects ephemeral freshly-minted `miner_pk`s until `active_since_era + 1 <= current_era`,
    /// and strictly discounts idle audit checkpoints (`gamma < 1`).
    #[test]
    fn dpwt_committee_free_era_gate_weight_registry_and_idle_discount() {
        let chain_id = [0x42u8; 32];
        let (iw, ptq, wtree, job, dims) = test_ptq1_fixture(0xCAFE_BABE);
        let (_, _, rogue_wtree, _, _) = test_ptq1_fixture(0xDEAD_BEEF);
        let registry = WeightRegistry::commit(vec![wtree.record.clone()]);
        let w_proof = registry.proof_for(&wtree.record).unwrap();

        let (sk_gen, pk_gen, id_gen) = test_ed448_key(0x11);
        let (sk_eph, pk_eph, id_eph) = test_ed448_key(0x22);
        let pq_gen = test_mldsa44_key(0x11);
        let pq_eph = test_mldsa44_key(0x22);

        let mut workers = BondedWorkerSet::new(2, 100);
        workers.register_genesis_worker(pk_gen, &pq_gen.0, 200).unwrap();
        // A top-up cannot swap the ML-DSA-44 key bonded with this Ed448 key, nor bond a malformed one.
        assert!(workers.register_genesis_worker(pk_gen, &pq_eph.0, 1).is_err());
        assert!(workers.register_worker(pk_eph, &pq_eph.0[..MLDSA44_PK_LEN - 1], 1, 0).is_err());
        // Register ephemeral attacker key IN era 1 (current era at height 0 is 1 -> 1 + 1 <= 1 is FALSE!).
        workers.register_worker(pk_eph, &pq_eph.0, 200, workers.era_for_height(0)).unwrap();

        let asert = AsertParams::new(1_000, 4_000, 1, u64::MAX);
        // A reference burn of 2^20 fee units: 3 burned units buy a bonus well under the cap.
        let mut chain = ChainState::new(u64::MAX / 2, 1_000, asert)
            .with_idle_gamma(1, 2)
            .with_burn_governor(BurnGovernor::new(16, 1 << 20, 5_000));

        // 1. Ephemeral miner registered in current_era=1 CANNOT mine 1-pass (eta=0) ticket in era 1!
        let job_id = 7u64;
        let eph_tx_root = derive_job_miner_sigma(&chain.tip_hash, 0, chain.required_target(), job_id, &job.a_root(), &id_eph);
        let eph_tmpl = chain.next_template(id_eph, eph_tx_root);
        let eph_mined = mine_block_lpn_cpu_one_pass(&eph_tmpl, 1_500, &job, &ptq, &iw.w, &wtree, DigestMode::TurboShake256).unwrap();
        let eph_kind = DpwtTicketKind::UsefulBounty { job_id, payload_digest: job.a_root(), miner_pk: pk_eph };
        let eph_payload = DpwtProofPayload::LpnM31 { block: eph_mined.block, dims, dm: DigestMode::TurboShake256 };
        let eph_cp = sign_dpwt_checkpoint(&chain_id, eph_kind, eph_payload, wtree.record.clone(), w_proof.clone(), &sk_eph, &pq_eph.1, &pq_eph.0).unwrap();
        assert_eq!(
            verify_dpwt_checkpoint_block(&chain_id, &chain, &workers, &registry.root(), 2_000, 0, &eph_cp),
            Err(DpwtReject::WorkerNotActiveForEra { active_since_era: Some(1), current_era: 1 })
        );

        // 2. Genesis bonded worker (`active_since_era = 0`, `0 + 1 <= 1`) succeeds with ZERO custodian keys!
        let gen_tx_root = derive_job_miner_sigma(&chain.tip_hash, 0, chain.required_target(), job_id, &job.a_root(), &id_gen);
        let gen_tmpl = chain.next_template(id_gen, gen_tx_root);
        let gen_mined = mine_block_lpn_cpu_one_pass(&gen_tmpl, 1_500, &job, &ptq, &iw.w, &wtree, DigestMode::TurboShake256).unwrap();
        let gen_kind = DpwtTicketKind::UsefulBounty { job_id, payload_digest: job.a_root(), miner_pk: pk_gen };
        let gen_payload = DpwtProofPayload::LpnM31 { block: gen_mined.block.clone(), dims, dm: DigestMode::TurboShake256 };
        let gen_cp = sign_dpwt_checkpoint(&chain_id, gen_kind.clone(), gen_payload.clone(), wtree.record.clone(), w_proof.clone(), &sk_gen, &pq_gen.1, &pq_gen.0).unwrap();

        // Unregistered weight root is rejected outright.
        let rogue_cp = sign_dpwt_checkpoint(&chain_id, gen_kind, gen_payload, rogue_wtree.record.clone(), w_proof.clone(), &sk_gen, &pq_gen.1, &pq_gen.0).unwrap();
        assert_eq!(
            verify_dpwt_checkpoint_block(&chain_id, &chain, &workers, &registry.root(), 2_000, 0, &rogue_cp),
            Err(DpwtReject::UnregisteredWeight)
        );

        // Conjunctive Ed448 + ML-DSA-44: a valid Ed448 signature alone carries no checkpoint.
        let verify = |cp: &DpwtCheckpointBlock| verify_dpwt_checkpoint_block(&chain_id, &chain, &workers, &registry.root(), 2_000, 0, cp);
        let mut ed448_only = gen_cp.clone();
        ed448_only.mldsa44_signature = vec![0u8; MLDSA44_SIG_LEN];
        assert_eq!(verify(&ed448_only), Err(DpwtReject::InvalidPqSignature));
        ed448_only.mldsa44_signature.clear();
        assert_eq!(verify(&ed448_only), Err(DpwtReject::InvalidPqSignature));
        let mut pq_flipped = gen_cp.clone();
        pq_flipped.mldsa44_signature[100] ^= 1;
        assert_eq!(verify(&pq_flipped), Err(DpwtReject::InvalidPqSignature));
        // A valid ML-DSA-44 signature does not rescue a forged Ed448 one.
        let mut ed_forged = gen_cp.clone();
        ed_forged.signature[5] ^= 1;
        assert_eq!(verify(&ed_forged), Err(DpwtReject::InvalidSignature));
        // Both signatures valid, but under an ML-DSA-44 key the worker never bonded.
        let pq_rogue = test_mldsa44_key(0x33);
        let swapped = sign_dpwt_checkpoint(&chain_id, gen_cp.kind.clone(), gen_cp.payload.clone(), gen_cp.weight.clone(), gen_cp.weight_proof.clone(), &sk_gen, &pq_rogue.1, &pq_rogue.0).unwrap();
        assert_eq!(verify(&swapped), Err(DpwtReject::PqKeyNotBonded));
        // The Ed448 signature names the ML-DSA-44 key, so grafting another key's valid PQ signature breaks it.
        let mut grafted = gen_cp.clone();
        grafted.mldsa44_pk = swapped.mldsa44_pk.clone();
        grafted.mldsa44_signature = swapped.mldsa44_signature.clone();
        assert_eq!(verify(&grafted), Err(DpwtReject::InvalidSignature));

        // Useful vs idle work at the same parent state. Both tickets verify at the required target;
        // the useful one earns more than the idle base only through burned fees, capped at full work.
        let full = target_work(chain.required_target());
        let at_burn = |fee: u64| verify_dpwt_checkpoint_block(&chain_id, &chain, &workers, &registry.root(), 2_000, fee, &gen_cp).unwrap();
        let unpaid = at_burn(0);
        assert!(!unpaid.is_idle);
        assert_eq!(unpaid.work_delta, full / 2, "a useful checkpoint with no burned fee earns the idle base");
        let rate = chain.work_per_burned_unit();
        assert_eq!(rate, (full / 2) / (2 << 20), "the governed rate is eta * idle work / reference burn");
        assert!(rate > 0 && 3 * rate < full - full / 2);
        assert_eq!(at_burn(3).work_delta, full / 2 + 3 * rate, "each burned fee unit buys work_per_burned_unit");
        assert_eq!(at_burn(3).fee_burned, 3);
        // Burning the whole reference buys the safety share eta of an idle block, never more.
        assert!(at_burn(1 << 20).work_delta - full / 2 <= (full / 2) / 2);
        let verified_useful = at_burn(u64::MAX);
        assert_eq!(verified_useful.work_delta, full, "the bonus is capped at (1 - gamma) * W");

        let idle_tmpl = chain.next_template(id_gen, [0x99; 32]);
        let idle_mined = mine_block_lpn_cpu(&idle_tmpl, 1_500, &job, &ptq, &iw.w, &wtree, DigestMode::TurboShake256);
        let idle_kind = DpwtTicketKind::IdleAudit { miner_pk: pk_gen };
        let idle_payload = DpwtProofPayload::LpnM31 { block: idle_mined.block, dims, dm: DigestMode::TurboShake256 };
        let idle_cp = sign_dpwt_checkpoint(&chain_id, idle_kind, idle_payload, wtree.record.clone(), w_proof.clone(), &sk_gen, &pq_gen.1, &pq_gen.0).unwrap();
        let verified_idle = verify_dpwt_checkpoint_block(&chain_id, &chain, &workers, &registry.root(), 2_000, u64::MAX, &idle_cp).unwrap();
        assert!(verified_idle.is_idle);
        assert_eq!(verified_idle.work_delta, unpaid.work_delta, "burned fees never raise an idle checkpoint");
        assert_eq!(verified_idle.work_delta * 2, verified_useful.work_delta);

        // Advance through height 0 and height 1 (both era 1) into height 2 (era 2): now `pk_eph` (`active_since_era=1`) IS eligible!
        chain.apply_dpwt_checkpoint(&verified_useful);
        // Height 1 (still era 1) by genesis worker:
        let h1_tx_root = derive_job_miner_sigma(&chain.tip_hash, 1, chain.required_target(), 8, &job.a_root(), &id_gen);
        let h1_tmpl = chain.next_template(id_gen, h1_tx_root);
        let h1_mined = mine_block_lpn_cpu_one_pass(&h1_tmpl, 2_500, &job, &ptq, &iw.w, &wtree, DigestMode::TurboShake256).unwrap();
        let h1_kind = DpwtTicketKind::UsefulBounty { job_id: 8, payload_digest: job.a_root(), miner_pk: pk_gen };
        let h1_payload = DpwtProofPayload::LpnM31 { block: h1_mined.block, dims, dm: DigestMode::TurboShake256 };
        let h1_cp = sign_dpwt_checkpoint(&chain_id, h1_kind, h1_payload, wtree.record.clone(), w_proof.clone(), &sk_gen, &pq_gen.1, &pq_gen.0).unwrap();
        let v1 = verify_dpwt_checkpoint_block(&chain_id, &chain, &workers, &registry.root(), 3_000, 0, &h1_cp).unwrap();
        chain.apply_dpwt_checkpoint(&v1);

        // Height 2 is era 2 (`1 + 2/2 = 2`): `pk_eph` now satisfies `1 + 1 <= 2`!
        assert_eq!(workers.era_for_height(2), 2);
        let h2_tx_root = derive_job_miner_sigma(&chain.tip_hash, 2, chain.required_target(), 9, &job.a_root(), &id_eph);
        let h2_tmpl = chain.next_template(id_eph, h2_tx_root);
        let h2_mined = mine_block_lpn_cpu_one_pass(&h2_tmpl, 3_500, &job, &ptq, &iw.w, &wtree, DigestMode::TurboShake256).unwrap();
        let h2_kind = DpwtTicketKind::UsefulBounty { job_id: 9, payload_digest: job.a_root(), miner_pk: pk_eph };
        let h2_payload = DpwtProofPayload::LpnM31 { block: h2_mined.block, dims, dm: DigestMode::TurboShake256 };
        let h2_cp = sign_dpwt_checkpoint(&chain_id, h2_kind, h2_payload, wtree.record.clone(), w_proof, &sk_eph, &pq_eph.1, &pq_eph.0).unwrap();
        let v2 = verify_dpwt_checkpoint_block(&chain_id, &chain, &workers, &registry.root(), 4_000, 0, &h2_cp).unwrap();
        chain.apply_dpwt_checkpoint(&v2);
        assert_eq!(chain.tip_height, Some(2));
    }

    /// ASERT difficulty-weighted `cum_work` resists forward timestamp-jump chains that have MORE
    /// blocks (higher block count) at relaxed targets!
    #[test]
    fn asert_cum_work_fork_choice_rejects_longer_timestamp_jump_chain() {
        let p = AsertParams::new(1_000, 2_000, 1, u64::MAX);
        let base_target = 1u64 << 52;
        let mut honest = ChainState::new(base_target, 0, p);
        let mut attacker = ChainState::new(base_target, 0, p);

        // Shared genesis block at height 0, t = 1_000.
        honest.apply_verified_tip([1u8; 32], 0, 1_000);
        attacker.apply_verified_tip([1u8; 32], 0, 1_000);

        // Honest chain mines 2 normal-spacing blocks (t = 2_000, 3_000) at full target `base_target`.
        honest.apply_verified_tip([2u8; 32], 1, 2_000);
        honest.apply_verified_tip([3u8; 32], 2, 3_000);

        // Attacker jumps timestamp forward by +6_000ms per step (+5_000ms drift = +2.5 halflives = ~5.65x easier!),
        // producing 4 blocks (height 4 > honest height 2!) at relaxed targets.
        attacker.apply_verified_tip([0xA1; 32], 1, 7_000);
        attacker.apply_verified_tip([0xA2; 32], 2, 13_000);
        attacker.apply_verified_tip([0xA3; 32], 3, 19_000);
        attacker.apply_verified_tip([0xA4; 32], 4, 25_000);

        assert!(attacker.tip_height.unwrap() > honest.tip_height.unwrap(), "attacker chain has more blocks");
        assert!(honest.cum_work > attacker.cum_work, "honest chain has strictly higher ASERT cumulative work");
        assert!(prefers_chain(&honest, &attacker), "fork choice must select higher cum_work, not longer block count");
        assert!(!prefers_chain(&attacker, &honest));
    }

    /// At equal `cum_work` the tie goes to the tip hash that is the smaller little-endian
    /// integer: `low` is `1`, `high` is `2^248`.
    #[test]
    fn fork_choice_ties_break_on_the_little_endian_tip_hash() {
        let p = AsertParams::new(1_000, 2_000, 1, u64::MAX);
        let mut low = ChainState::new(1u64 << 52, 0, p);
        let mut high = low;
        let mut low_hash = [0u8; 32];
        low_hash[0] = 1;
        let mut high_hash = [0u8; 32];
        high_hash[31] = 1;
        low.apply_verified_tip(low_hash, 0, 1_000);
        high.apply_verified_tip(high_hash, 0, 1_000);
        assert_eq!(low.cum_work, high.cum_work);
        assert!(prefers_chain(&low, &high));
        assert!(!prefers_chain(&high, &low));
        assert!(!prefers_chain(&low, &low));
    }
}
