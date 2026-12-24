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
use dsig_mldsa::{ml_dsa_sign_deterministic, ml_dsa_verify, pk_decode, MlDsaLevel, MlDsaSigningKey};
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

/// A worker that may mine, idle tickets and 1-pass (`eta == 0`) ones. It is registered under both an
/// Ed448 key and an `ML-DSA-44` key, and its `DPWT` checkpoints carry a signature under each, so
/// forging one needs both a classical and a post-quantum break.
///
/// `bond` is a number that whoever keeps the set writes. The one host there is fills the set from
/// its genesis file: no operation of its ledger registers a worker, moves units into a bond, or
/// takes one away. Until one does, this is a list of permitted miners.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BondedWorkerEntry {
    pub miner_pk: [u8; PUBLIC_KEY_LEN],
    pub miner_id: Digest,
    /// [`mldsa44_pk_digest`] of the worker's `ML-DSA-44` key, fixed at first registration.
    pub mldsa44_pk_hash: Digest,
    /// Era in which the worker's bond came to `min_bond`; eligible ONLY once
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
    /// 4-torsion keys) and its `ML-DSA-44` key. A top-up must name the `ML-DSA-44` key already pinned,
    /// and the era of a worker whose bond was short of `min_bond` begins with it (Lean
    /// `ConsensusTicketSound.BondedWorker.add`): keys registered with nothing do not come of age.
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
            if existing.bond < self.min_bond {
                existing.active_since_era = active_since_era;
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

    pub fn entry(&self, miner_id: &Digest) -> Option<&BondedWorkerEntry> {
        self.workers.get(miner_id)
    }

    /// Enforces `bond >= min_bond` AND `active_since_era + 1 <= current_era`: whoever is eligible had
    /// `min_bond` registered before `current_era` (Lean `eligible_was_bonded_before`), so nobody
    /// grinds free `eta == 0` passes on one job with keys that are bonded for it.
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

/// Why [`verify_dpwt_ticket`] refuses a checkpoint.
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
    PayloadBindingMismatch,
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

    /// Mine `template` as job `job_id`, one pass (`eta = 0`), and sign the checkpoint with both
    /// keys. The template is the chain's: its tip, height and required target, this miner as
    /// coinbase, and the transaction root that binds the block's content through the job's sigma
    /// over [`Self::job`]'s root, which the chain cell's ports compute
    /// (`panzk_zkvm::chain_cell::ChainClass::template`).
    pub fn mine_useful(
        &self,
        template: &BlockTemplate,
        job_id: u64,
        timestamp_ms: u64,
    ) -> Result<DpwtCheckpointBlock, ProduceError> {
        let mined = mine_block_lpn_cpu_one_pass(
            template,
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
        dsig_mldsa::ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[tag; 32])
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

    /// The ticket leaf decides a checkpoint with no custodian key: it takes a genesis-bonded
    /// worker's useful and idle tickets and states their templates, refuses an unregistered
    /// weight, a worker bonded in the current era until the next one, a missing or altered
    /// `ML-DSA-44` signature, an altered Ed448 one, and a key the worker never bonded.
    #[test]
    fn dpwt_ticket_leaf_era_gate_weight_registry_and_both_signatures() {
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
        // A key registered with too little in era 1 is not of age when its bond is made up in era 5, and
        // is an era later. More for a worker that had enough does not begin its era again.
        let mut late = workers.clone();
        late.register_worker(pk_eph, &pq_eph.0, 1, 1).unwrap();
        late.register_worker(pk_eph, &pq_eph.0, 200, 5).unwrap();
        assert!(!late.is_active_at_era(&id_eph, 5) && late.is_active_at_era(&id_eph, 6));
        late.register_worker(pk_gen, &pq_gen.0, 1, 5).unwrap();
        assert!(late.is_active_at_era(&id_gen, 5));
        // A worker bonded in era 1 is eligible from era 2.
        workers.register_worker(pk_eph, &pq_eph.0, 200, workers.era_for_height(0)).unwrap();

        let template = |coinbase: Digest, tx_root: Digest| BlockTemplate {
            prev_hash: GENESIS_PARENT,
            height: 0,
            target: u64::MAX / 2,
            coinbase,
            tx_root,
        };
        let job_id = 7u64;
        let useful = |sk: &Ed448SigningKey, pk: [u8; PUBLIC_KEY_LEN], id: Digest, pq: &(Vec<u8>, MlDsaSigningKey)| {
            let mined = mine_block_lpn_cpu_one_pass(&template(id, [0x77; 32]), 1_500, &job, &ptq, &iw.w, &wtree, DigestMode::TurboShake256).unwrap();
            let kind = DpwtTicketKind::UsefulBounty { job_id, payload_digest: job.a_root(), miner_pk: pk };
            let payload = DpwtProofPayload::LpnM31 { block: mined.block, dims, dm: DigestMode::TurboShake256 };
            sign_dpwt_checkpoint(&chain_id, kind, payload, wtree.record.clone(), w_proof.clone(), sk, &pq.1, &pq.0).unwrap()
        };
        let verify = |cp: &DpwtCheckpointBlock, era: u64| verify_dpwt_ticket(&chain_id, &workers, &registry.root(), era, cp);

        let eph_cp = useful(&sk_eph, pk_eph, id_eph, &pq_eph);
        assert_eq!(verify(&eph_cp, 1), Err(DpwtReject::WorkerNotActiveForEra { active_since_era: Some(1), current_era: 1 }));
        assert_eq!(verify(&eph_cp, 2).unwrap().miner_id, id_eph);

        let gen_cp = useful(&sk_gen, pk_gen, id_gen, &pq_gen);
        let stated = verify(&gen_cp, 1).unwrap();
        assert_eq!(stated.template, template(id_gen, [0x77; 32]));
        assert_eq!((stated.eta, stated.timestamp_ms, stated.job), (0, 1_500, Some((job_id, job.a_root()))));
        assert_eq!((stated.registry, stated.era, stated.chain_id), (registry.root(), 1, chain_id));
        assert_eq!(stated.block_hash, gen_cp.payload.block_hash());

        // An unregistered weight root is refused outright.
        let rogue_cp = sign_dpwt_checkpoint(&chain_id, gen_cp.kind.clone(), gen_cp.payload.clone(), rogue_wtree.record.clone(), w_proof.clone(), &sk_gen, &pq_gen.1, &pq_gen.0).unwrap();
        assert_eq!(verify(&rogue_cp, 1), Err(DpwtReject::UnregisteredWeight));

        // Conjunctive Ed448 + ML-DSA-44: a valid Ed448 signature alone carries no checkpoint.
        let mut ed448_only = gen_cp.clone();
        ed448_only.mldsa44_signature = vec![0u8; MLDSA44_SIG_LEN];
        assert_eq!(verify(&ed448_only, 1), Err(DpwtReject::InvalidPqSignature));
        ed448_only.mldsa44_signature.clear();
        assert_eq!(verify(&ed448_only, 1), Err(DpwtReject::InvalidPqSignature));
        let mut pq_flipped = gen_cp.clone();
        pq_flipped.mldsa44_signature[100] ^= 1;
        assert_eq!(verify(&pq_flipped, 1), Err(DpwtReject::InvalidPqSignature));
        // A valid ML-DSA-44 signature does not make up for an altered Ed448 one.
        let mut ed_altered = gen_cp.clone();
        ed_altered.signature[5] ^= 1;
        assert_eq!(verify(&ed_altered, 1), Err(DpwtReject::InvalidSignature));
        // Both signatures valid, but under an ML-DSA-44 key the worker never bonded.
        let pq_other = test_mldsa44_key(0x33);
        let swapped = sign_dpwt_checkpoint(&chain_id, gen_cp.kind.clone(), gen_cp.payload.clone(), gen_cp.weight.clone(), gen_cp.weight_proof.clone(), &sk_gen, &pq_other.1, &pq_other.0).unwrap();
        assert_eq!(verify(&swapped, 1), Err(DpwtReject::PqKeyNotBonded));
        // The Ed448 signature names the ML-DSA-44 key, so another key's valid PQ signature does not fit it.
        let mut grafted = gen_cp.clone();
        grafted.mldsa44_pk = swapped.mldsa44_pk.clone();
        grafted.mldsa44_signature = swapped.mldsa44_signature.clone();
        assert_eq!(verify(&grafted, 1), Err(DpwtReject::InvalidSignature));

        // An idle ticket states no job.
        let idle_mined = mine_block_lpn_cpu(&template(id_gen, [0x99; 32]), 1_500, &job, &ptq, &iw.w, &wtree, DigestMode::TurboShake256);
        let idle_kind = DpwtTicketKind::IdleAudit { miner_pk: pk_gen };
        let idle_payload = DpwtProofPayload::LpnM31 { block: idle_mined.block, dims, dm: DigestMode::TurboShake256 };
        let idle_cp = sign_dpwt_checkpoint(&chain_id, idle_kind, idle_payload, wtree.record.clone(), w_proof, &sk_gen, &pq_gen.1, &pq_gen.0).unwrap();
        let idle = verify(&idle_cp, 1).unwrap();
        assert!(idle.is_idle());
        assert_eq!(idle.template.tx_root, [0x99; 32]);
    }
}
