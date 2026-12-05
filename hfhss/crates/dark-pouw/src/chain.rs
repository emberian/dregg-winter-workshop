// SPDX-License-Identifier: Apache-2.0 OR MIT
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
    denoise_lpn_short_cpu, mine_lpn_cpu, prepare_lpn_plane, prove_lpn_winning_tile, verify_lpn_winning_tile,
    LpnJob, LpnVulkanMiner, LpnWinningTileProof,
};
use crate::pouw::{DigestMode, Dims, Header, Job, TranscriptMode};
use crate::proof_freivalds::{prove_winning_tile, WinningTileProof};
use crate::vulkan_miner::{prepare_plane, Ptq1Weight, VulkanMiner};
use crate::weight_binding::{
    verify_winning_tile_ptq1, verify_winning_tile_registered, Ptq1WeightOpening, Ptq1WeightTree,
    RegisteredPtq1Weight, RegisteredWeight, WeightOpening,
};
use crate::xof::{ds, Digest, Ts};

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

/// Live chain consensus state tracking tip and anchor-based ASERT difficulty schedule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChainState {
    pub tip_hash: Digest,
    pub tip_height: Option<u64>,
    pub tip_time_ms: u64,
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
            recent_times: [0; 11],
            time_count: 0,
            anchor_target: initial_target,
            anchor_height: 0,
            anchor_time_ms: genesis_time_ms,
            asert,
        }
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

    pub fn timestamp_valid(&self, timestamp: u64) -> bool {
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)
            .is_ok_and(|t| self.timestamp_valid_at(timestamp, t.as_millis() as u64))
    }

    /// Advance the tip after a block has been verified and settled.
    pub fn advance(&mut self, hash: Digest, height: u64, timestamp_ms: u64) -> Result<(), &'static str> {
        if height != self.next_height() || !self.timestamp_valid(timestamp_ms) {
            return Err("invalid next height or timestamp");
        }
        self.apply_verified_tip(hash, height, timestamp_ms);
        Ok(())
    }

    // Pool settlement already checked the timestamp before its first accounting operation.
    pub(crate) fn apply_verified_tip(&mut self, hash: Digest, height: u64, timestamp_ms: u64) {
        assert_eq!(height, self.next_height());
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
    }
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

/// Verifies a `PTQ1_0`-native block: parent hash, height, chain's `required_target`, `PTQ1_0` Merkle root,
/// and full-block / off-diagonal sub-block / Kronecker unfolding rank admissibility.
#[allow(clippy::too_many_arguments)]
pub fn verify_ptq1_block(
    parent_hash: &Digest, parent_height: Option<u64>, required_target: u64, block: &Ptq1Block, d: &Dims,
    primes: &[Prime], dm: DigestMode, weight: &RegisteredPtq1Weight,
) -> bool {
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

/// Verifies a single-plane `LPN-PoUW` block: parent hash, height, chain's `required_target`, job root,
/// `A`-strip proof, `PTQ1_0` weight Merkle proof, and full/off-diagonal/Kronecker admissibility over `GF(M31)`.
#[allow(clippy::too_many_arguments)]
pub fn verify_lpn_block(
    parent_hash: &Digest, parent_height: Option<u64>, required_target: u64, block: &LpnBlock, d: &Dims,
    dm: DigestMode, weight: &RegisteredPtq1Weight,
) -> bool {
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
    verify_lpn_winning_tile(&h, d, &block.proof, dm, t.target, weight)
}

/// Result of mining a single-plane exact `LPN-PoUW` block (GPU or CPU).
pub struct MinedLpnBlock {
    pub block: LpnBlock,
    /// Denoised exact `Y = X' W mod M31` on the `job.t_tok` active rows, ready for pair-coheld settlement.
    pub y_denoised: Vec<u32>,
    pub nonces_tried: u64,
    pub host_prep_ms: f64,
    pub gpu_upload_ms: f64,
    pub mine_ms: f64,
    pub denoise_ms: f64,
    pub tm_used: usize,
}

/// Mines a single-plane `LPN-PoUW` block on GPU using `LpnVulkanMiner` (`shaders/lpn_pouw.comp`).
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
        st.advance([1u8; 32], 0, t).unwrap();
        for h in 1..=25u64 {
            let tg = st.required_target();
            let dt = ((1_000.0 * (base as f64 / tg as f64)).round() as u64).max(1);
            t += dt;
            st.advance([h as u8; 32], h, t).unwrap();
        }
        let final_tg = st.required_target();
        let err = (final_tg as f64 - base as f64).abs() / base as f64;
        assert!(err < 0.05, "ASERT did not converge within 5% after 25 blocks: err={err}");
    }

    #[test]
    fn lpn_block_chains_and_rejects_bad_parent_or_target() {
        use crate::bonsai_ternary_pouw::IntWeight;
        let (k, n) = (256usize, 128usize);
        let mut s = 0x1234_9876u64;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (s >> 33) as u32
        };
        let codes: Vec<i8> = (0..n * k).map(|_| (next() % 3) as i8 - 1).collect();
        let scales = vec![0.01f32; n * k / 128];
        let iw = IntWeight::from_ternary("chain_lpn", &codes, &scales, n, k, 8);
        let ptq = Ptq1Weight::from_int_weight(&iw.w, k, n).unwrap();
        let wtree = Ptq1WeightTree::commit(&ptq);
        let d = Dims { m: 16, k, n, r: 128 };
        let job = LpnJob::commit_raw(vec![7u32; d.m * d.k], 16, d, wtree.record.root);
        let tg = u64::MAX / 4;
        let g_t = BlockTemplate { prev_hash: GENESIS_PARENT, height: 0, target: tg, coinbase: [1; 32], tx_root: [2; 32] };
        let g = mine_block_lpn_cpu(&g_t, 1000, &job, &ptq, &iw.w, &wtree, DigestMode::TurboShake256);
        assert!(verify_lpn_block(&GENESIS_PARENT, None, tg, &g.block, &d, DigestMode::TurboShake256, &wtree.record));
        let c_t = BlockTemplate { prev_hash: lpn_block_hash(&g.block), height: 1, target: tg, coinbase: [1; 32], tx_root: [3; 32] };
        let c = mine_block_lpn_cpu(&c_t, 2000, &job, &ptq, &iw.w, &wtree, DigestMode::TurboShake256);
        assert!(verify_lpn_block(&lpn_block_hash(&g.block), Some(0), tg, &c.block, &d, DigestMode::TurboShake256, &wtree.record));
        // Wrong parent or wrong target rejects.
        assert!(!verify_lpn_block(&[9; 32], Some(0), tg, &c.block, &d, DigestMode::TurboShake256, &wtree.record));
        assert!(!verify_lpn_block(&lpn_block_hash(&g.block), Some(0), tg / 2, &c.block, &d, DigestMode::TurboShake256, &wtree.record));
    }

    #[test]
    fn derive_job_miner_sigma_and_one_pass_lpn_miner() {
        use crate::bonsai_ternary_pouw::IntWeight;
        let prev = [0x11; 32];
        let pdig = [0x22; 32];
        let miner_a = [0xA1; 32];
        let miner_b = [0xB2; 32];
        let s0 = derive_job_miner_sigma(&prev, 7, u64::MAX / 2, 42, &pdig, &miner_a);
        // Deterministic and sensitive to every input field.
        assert_eq!(s0, derive_job_miner_sigma(&prev, 7, u64::MAX / 2, 42, &pdig, &miner_a));
        assert_ne!(s0, derive_job_miner_sigma(&[0x12; 32], 7, u64::MAX / 2, 42, &pdig, &miner_a));
        assert_ne!(s0, derive_job_miner_sigma(&prev, 8, u64::MAX / 2, 42, &pdig, &miner_a));
        assert_ne!(s0, derive_job_miner_sigma(&prev, 7, u64::MAX / 4, 42, &pdig, &miner_a));
        assert_ne!(s0, derive_job_miner_sigma(&prev, 7, u64::MAX / 2, 43, &pdig, &miner_a));
        assert_ne!(s0, derive_job_miner_sigma(&prev, 7, u64::MAX / 2, 42, &[0x23; 32], &miner_a));
        assert_ne!(s0, derive_job_miner_sigma(&prev, 7, u64::MAX / 2, 42, &pdig, &miner_b));

        let (k, n) = (256usize, 128usize);
        let mut s = 0x55aa_1357u64;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (s >> 33) as u32
        };
        let codes: Vec<i8> = (0..n * k).map(|_| (next() % 3) as i8 - 1).collect();
        let scales = vec![0.01f32; n * k / 128];
        let iw = IntWeight::from_ternary("chain_one_pass", &codes, &scales, n, k, 8);
        let ptq = Ptq1Weight::from_int_weight(&iw.w, k, n).unwrap();
        let wtree = Ptq1WeightTree::commit(&ptq);
        let d = Dims { m: 16, k, n, r: 128 };
        let job = LpnJob::commit_raw(vec![5u32; d.m * d.k], 16, d, wtree.record.root);

        let easy = u64::MAX;
        let tx_easy = derive_job_miner_sigma(&GENESIS_PARENT, 0, easy, 1, &pdig, &miner_a);
        let tmpl_easy = BlockTemplate { prev_hash: GENESIS_PARENT, height: 0, target: easy, coinbase: miner_a, tx_root: tx_easy };
        let mined = mine_block_lpn_cpu_one_pass(&tmpl_easy, 500, &job, &ptq, &iw.w, &wtree, DigestMode::TurboShake256)
            .expect("target = u64::MAX must win on eta = 0");
        assert_eq!(mined.block.eta, 0);
        assert_eq!(mined.nonces_tried, 1);
        assert!(verify_lpn_block(&GENESIS_PARENT, None, easy, &mined.block, &d, DigestMode::TurboShake256, &wtree.record));

        // Impossible target (1) returns None after exactly one pass instead of looping.
        let hard = 1u64;
        let tx_hard = derive_job_miner_sigma(&GENESIS_PARENT, 0, hard, 1, &pdig, &miner_a);
        let tmpl_hard = BlockTemplate { prev_hash: GENESIS_PARENT, height: 0, target: hard, coinbase: miner_a, tx_root: tx_hard };
        assert!(mine_block_lpn_cpu_one_pass(&tmpl_hard, 500, &job, &ptq, &iw.w, &wtree, DigestMode::TurboShake256).is_none());
    }
}

#[cfg(test)]
#[test]
fn checks_median_and_future_before_acceptance() {
    let mut chain = ChainState::new(1, 1000, AsertParams::new(100, 1000, 1, 100));
    assert!(!chain.timestamp_valid_at(1601, 1000));
    chain.advance([1; 32], 0, 1020).unwrap();
    assert!(chain.advance([2; 32], 1, 1020).is_err());
    assert_eq!(chain.tip_hash, [1; 32]);
    assert!(!chain.timestamp_valid_at(1020, 1020));
    assert!(chain.timestamp_valid_at(1021, 1020));
}
