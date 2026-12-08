// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Encrypted Inference Bounty Escrow Pool (`BountyPool`) coupled to committee-free Dark-PoUW consensus.
//!
//! Clients/custodians post encrypted `PTQ1_0` inference jobs (either 5-plane Matrix-LWE `Q5` or
//! 1-plane exact `M31` `LPN-PoUW`) with an EIP-1559 burned `base_fee`, a miner `tip`, and an expiry height.
//!
//! Consensus vs. Off-Spine Settlement Separation:
//! - **Committee-Free Consensus Fork-Choice (`accept_public_checkpoint`)**: Consensus `cum_work`
//!   (ASERT difficulty-weighted cumulative work, NEVER block count) is verified 100% publicly and
//!   statelessly via [`verify_dpwt_checkpoint_block`] against the canonical `weight_registry_root`
//!   and era-gated [`BondedWorkerSet`] (`active_since_era + 1 <= current_era`). Custodian
//!   `LpnSettleKey` probes NEVER gate fork-choice validity.
//! - **Sybil-Proof 1-Pass (`eta == 0`)**: Every bounty block binds `tx_root` to
//!   [`derive_job_miner_sigma`] and enforces `block.eta == 0` AND `active_since_era + 1 <= current_era`,
//!   so an attacker cannot mint ephemeral `miner_pk`s in `current_era` to grind free nonces on one job.
//! - **Public Verify-Before-Decrypt + Off-Spine Escrow Gate**: Off-spine bounty escrow payout runs
//!   public key-free Freivalds (`settle_q5_lift` / `settle_gemm_mod_m31`, absorbing full committed
//!   `(B, W, Y)` BEFORE deriving challenges) strictly BEFORE touching custodian secret probes
//!   (`LpnSettleKey::settle_verified`) or unmasking secret shares.
//! - **EIP-1559 Burned `base_fee` + Burn-Capped Useful-Work Bonus (`gamma < 1`)**: every block,
//!   bounty or idle audit, verifies at `required_target` and earns the base `gamma * W`. A settled
//!   bounty block burns 100% of its job's `base_fee` and adds the bonus
//!   `min((1 - gamma) * W, base_fee * work_per_burned_unit)` ([`checkpoint_block_work`], rate governed by `BurnGovernor`), so a
//!   self-posted job raises fork-choice weight only as far as its burned fee pays for.

use crate::bonsai_ternary_pouw::{settle_q5_lift, IntWeight};
pub use crate::chain::derive_job_miner_sigma;
use crate::chain::{
    checkpoint_block_work, lpn_block_hash, miner_pk_digest, ptq1_block_hash,
    validate_miner_pk, validate_mldsa44_pk, verify_dpwt_checkpoint_block, verify_lpn_block, verify_miner_signature,
    verify_ptq1_block, BlockTemplate, BondedWorkerSet, ChainState, DpwtCheckpointBlock,
    DpwtReject, LpnBlock, Ptq1Block, VerifiedDpwtCheckpoint, WeightRegistry,
};
use crate::field::Prime;
use crate::lpn_mask::{LpnReject, LpnSettleKey, MaskedMsg, SettledLpn};
use crate::lpn_pouw::add31;
use crate::pouw::{DigestMode, Dims};
use crate::proof_freivalds::{m31_operand_digest, settle_gemm_mod_m31, Settled};
use crate::weight_binding::RegisteredPtq1Weight;
use crate::xof::{ds, Digest, Ts};
use dregg_id::ed448::{PUBLIC_KEY_LEN, SIGNATURE_LEN};
use std::collections::{HashMap, HashSet};

pub const DEFAULT_PRIMARY_WINDOW_BLOCKS: u64 = 4;
pub const DEFAULT_BASE_FEE: u64 = 25;
pub const DEFAULT_MIN_BASE_FEE: u64 = 1;
pub const DEFAULT_MAX_BASE_FEE: u64 = 1_000_000_000;
pub const DEFAULT_TARGET_OPEN_JOBS: usize = 4;
pub const DEFAULT_IDLE_WEIGHT_NUM: u64 = 1;
pub const DEFAULT_IDLE_WEIGHT_DEN: u64 = 2;
pub const DEFAULT_ERA_LENGTH_BLOCKS: u64 = 8;

/// Cryptographic scheme and shape of a posted encrypted inference bounty job.
#[derive(Clone, Debug)]
pub enum BountyKind {
    /// Multi-plane (typically 5-plane `Q5`) Matrix-LWE over a registered `PTQ1_0` weight.
    Mlwe5Ptq1 {
        weight: RegisteredPtq1Weight,
        dims: Dims,
        t_tok: usize,
        primes: Vec<Prime>,
        dm: DigestMode,
    },
    /// Single-plane exact `M31` `LPN-PoUW` over a registered `PTQ1_0` weight.
    LpnM31Ptq1 {
        weight: RegisteredPtq1Weight,
        dims: Dims,
        t_tok: usize,
        dm: DigestMode,
    },
}

impl BountyKind {
    /// Total padded mining MACs across all planes (`planes * M * K * N`), used to rank jobs by `tip / macs`.
    pub fn mining_macs(&self) -> u64 {
        match self {
            BountyKind::Mlwe5Ptq1 { dims, primes, .. } => (primes.len() as u64)
                .saturating_mul(dims.m as u64)
                .saturating_mul(dims.k as u64)
                .saturating_mul(dims.n as u64),
            BountyKind::LpnM31Ptq1 { dims, .. } => (dims.m as u64)
                .saturating_mul(dims.k as u64)
                .saturating_mul(dims.n as u64),
        }
    }

    pub fn useful_macs(&self) -> u64 {
        match self {
            BountyKind::Mlwe5Ptq1 { dims, t_tok, .. } | BountyKind::LpnM31Ptq1 { dims, t_tok, .. } => {
                (*t_tok as u64).saturating_mul(dims.k as u64).saturating_mul(dims.n as u64)
            }
        }
    }

    pub fn weight(&self) -> &RegisteredPtq1Weight {
        match self {
            BountyKind::Mlwe5Ptq1 { weight, .. } | BountyKind::LpnM31Ptq1 { weight, .. } => weight,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JobStatus {
    Open,
    Settled {
        miner: Digest,
        block_hash: Digest,
        settled_height: u64,
    },
    Expired,
}

#[derive(Clone, Debug)]
pub struct BountyJob {
    pub job_id: u64,
    pub client: Digest,
    pub kind: BountyKind,
    /// EIP-1559 base fee locked at post time; 100% permanently burned on settlement.
    pub base_fee: u64,
    /// Miner priority tip paid on settlement (`reward == base_fee + tip`).
    pub tip: u64,
    /// Total escrowed fee (`base_fee + tip`).
    pub reward: u64,
    pub posted_height: u64,
    pub expiry_height: u64,
    pub mining_macs: u64,
    /// Digest binding the job to the encrypted activation payload (`B_c` or `MaskedMsg` batch).
    pub payload_digest: Digest,
    /// Epoch beacon captured at `posted_height` so HRW primary assignment stays stable across the primary window.
    pub epoch_beacon: Digest,
    primary: Option<Digest>,
    pub status: JobStatus,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PoolError {
    InvalidSignature,
    InvalidPublicKey,
    UnregisteredWeight,
    InsufficientBalance { account: Digest, need: u64, have: u64 },
    InsufficientBond { miner: Digest, need: u64, have: u64 },
    WorkerNotActiveForEra { miner: Digest, active_since_era: Option<u64>, current_era: u64 },
    InsufficientBaseFee { need: u64, have: u64 },
    InvalidExpiry { expiry: u64, current_height: u64 },
    ZeroReward,
    JobNotFound(u64),
    JobNotOpen(u64),
    JobExpired { job_id: u64, height: u64, expiry: u64 },
    NoPrimaryMinerInWindow { job_id: u64, failover_height: u64 },
    NotPrimaryMinerInWindow { job_id: u64, primary: Digest, got: Digest, failover_height: u64 },
    NonZeroEtaOnBountyJob { got: u64 },
    KindMismatch,
    TxRootMismatch,
    InvalidTimestamp { prev: u64, got: u64 },
    InvalidBlock { slashed: u64 },
    SettlementRejected { slashed: u64, detail: String },
}

fn absorb_path(h: &mut Ts, path: &[Digest]) {
    h.absorb_u64(path.len() as u64);
    for node in path {
        h.absorb(node);
    }
}

fn absorb_opening(h: &mut Ts, opening: &crate::weight_binding::Ptq1WeightOpening) {
    h.absorb_u64(opening.blocks.len() as u64).absorb(&opening.blocks);
    h.absorb_u64(opening.q.len() as u64);
    for scale in &opening.q {
        h.absorb(&scale.to_le_bytes());
    }
    absorb_path(h, &opening.path);
}

fn submission(chain: &Digest, job: u64, block: Digest, output: Digest) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"dark-pouw/bounty-submission/v2")
        .absorb(chain)
        .absorb_u64(job)
        .absorb(&block)
        .absorb(&output);
    h.digest()
}

pub fn mlwe_submission(chain: &Digest, job: u64, block: &Ptq1Block, y: &[i64], z: &[i32]) -> Digest {
    let p = &block.proof;
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"mlwe5/output-and-witness/v1").absorb_u32(p.t as u32);
    for strip in [&p.a_strip, &p.b_strip] {
        h.absorb_u64(strip.len() as u64).absorb(strip);
    }
    absorb_path(&mut h, &p.a_path);
    absorb_path(&mut h, &p.b_path);
    absorb_opening(&mut h, &block.opening);
    h.absorb_u64(y.len() as u64);
    for v in y {
        h.absorb(&v.to_le_bytes());
    }
    h.absorb_u64(z.len() as u64);
    for v in z {
        h.absorb(&v.to_le_bytes());
    }
    submission(chain, job, ptq1_block_hash(block), h.digest())
}

pub fn lpn_submission(chain: &Digest, job: u64, block: &LpnBlock, y: &[u32]) -> Digest {
    let p = &block.proof;
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"lpn/output-and-witness/v1").absorb_u64(p.a_strip.len() as u64);
    for v in &p.a_strip {
        h.absorb_u32(*v);
    }
    absorb_path(&mut h, &p.a_path);
    absorb_opening(&mut h, &p.w_opening);
    h.absorb_u64(y.len() as u64);
    for v in y {
        h.absorb_u32(*v);
    }
    submission(chain, job, lpn_block_hash(block), h.digest())
}

fn authenticate_ed448(
    miner_pk: &[u8; PUBLIC_KEY_LEN],
    expected_coinbase: Digest,
    digest: Digest,
    signature: &[u8; SIGNATURE_LEN],
) -> Result<(), PoolError> {
    if miner_pk_digest(miner_pk) != expected_coinbase {
        return Err(PoolError::InvalidSignature);
    }
    if !verify_miner_signature(miner_pk, &digest, signature) {
        return Err(PoolError::InvalidSignature);
    }
    Ok(())
}

/// Highest-Random-Weight (HRW) rendezvous score over `b"dark-pouw/hrw/v1" || epoch_beacon || job_id_le || miner_id`.
pub fn hrw_score(epoch_beacon: &Digest, job_id: u64, miner_id: &Digest) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"dark-pouw/hrw/v1")
        .absorb(epoch_beacon)
        .absorb(&job_id.to_le_bytes())
        .absorb(miner_id);
    h.digest()
}

/// Rank candidate miners for `(epoch_beacon, job_id)` in descending [`hrw_score`] order
/// with deterministic tie-breaking by ascending `miner_id` (duplicates removed).
pub fn hrw_rank_miners(epoch_beacon: &Digest, job_id: u64, miners: &[Digest]) -> Vec<Digest> {
    let mut scored: Vec<(Digest, Digest)> = miners
        .iter()
        .copied()
        .map(|m| (hrw_score(epoch_beacon, job_id, &m), m))
        .collect();
    scored.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    scored.dedup_by(|a, b| a.1 == b.1);
    scored.into_iter().map(|(_, m)| m).collect()
}

/// Mining strategies compared by [`BountyPool::expected_miner_ev`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MiningStrategy {
    /// Mining an external user's open bounty job (earns `tip + block_subsidy` on win; user pays burned `base_fee`).
    RealUserJob { tip: u64 },
    /// Self-posting a wash job (miner pays burned `base_fee`; own tip round-trips, netting `block_subsidy - base_fee`).
    SelfWashJob { base_fee: u64 },
    /// Mining an idle audit fallback block at `required_target` (earns `block_subsidy`, 0 tip, 0 burn).
    IdleAuditFallback,
}

/// Receipt emitted on a valid block + pre-decrypt settlement payout (or idle audit block with `job_id == 0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PayoutReceipt {
    pub job_id: u64,
    pub height: u64,
    pub block_hash: Digest,
    pub miner: Digest,
    pub base_fee_burned: u64,
    pub tip_paid: u64,
    /// Miner's bounty share (`== tip_paid`, after burning `base_fee_burned`).
    pub bounty_paid: u64,
    pub block_subsidy_paid: u64,
    pub next_base_fee: u64,
    pub next_target: u64,
    pub cum_work: u128,
}

/// Bounty escrow pool + live committee-free ASERT chain state + era-gated Ed448 `BondedWorkerSet`
/// + HRW sharding + EIP-1559 fee burn + bond slashing ledger.
pub struct BountyPool {
    chain_id: Digest,
    epoch_miners: Vec<Digest>,
    penalized: HashSet<Digest>,
    pub chain: ChainState,
    pub workers: BondedWorkerSet,
    weight_registry_root: Option<Digest>,
    allowed_weight_roots: HashSet<Digest>,
    pub block_subsidy: u64,
    pub min_miner_bond: u64,
    pub slash_amount: u64,
    /// Number of blocks during which only the HRW rank-1 primary miner may settle a newly posted job.
    pub primary_window_blocks: u64,
    /// Current EIP-1559 minimum burned base fee required for newly posted jobs.
    pub base_fee: u64,
    pub min_base_fee: u64,
    pub max_base_fee: u64,
    /// Target number of open jobs per block for EIP-1559 base fee adjustment.
    pub target_open_jobs: usize,
    /// Cumulative base fees permanently burned on settled bounty jobs.
    pub burned_base_fees: u64,
    /// Total idle audit blocks settled.
    pub idle_blocks_count: u64,
    next_job_id: u64,
    jobs: Vec<BountyJob>,
    balances: HashMap<Digest, u64>,
    bonds: HashMap<Digest, u64>,
    escrowed: u64,
    slashed_burn: u64,
    idle_audit: Option<(RegisteredPtq1Weight, Dims, DigestMode, Digest)>,
    minted_subsidy: u64,
    initial_supply: u64,
    pub slash_events: u64,
    pub settled_count: u64,
}

impl BountyPool {
    /// Construct a `BountyPool` whose genesis bonded workers (`genesis_workers`: Ed448 key and
    /// `ML-DSA-44` key) are registered at `active_since_era = 0` (`0 + 1 <= 1 = genesis_era`).
    pub fn new(
        chain_id: Digest,
        genesis_workers: Vec<([u8; PUBLIC_KEY_LEN], Vec<u8>)>,
        chain: ChainState,
        block_subsidy: u64,
        min_miner_bond: u64,
        slash_amount: u64,
    ) -> Self {
        assert!(slash_amount <= min_miner_bond, "slash_amount must not exceed min_miner_bond");
        let mut workers = BondedWorkerSet::new(DEFAULT_ERA_LENGTH_BLOCKS, min_miner_bond);
        let mut epoch_miners = Vec::with_capacity(genesis_workers.len());
        for (pk, mldsa44_pk) in genesis_workers {
            let id = workers
                .register_genesis_worker(pk, &mldsa44_pk, 0)
                .expect("valid genesis Ed448 and ML-DSA-44 verifying keys");
            epoch_miners.push(id);
        }
        epoch_miners.sort_unstable();
        epoch_miners.dedup();
        Self {
            chain_id,
            epoch_miners,
            penalized: Default::default(),
            chain,
            workers,
            weight_registry_root: None,
            allowed_weight_roots: HashSet::new(),
            block_subsidy,
            min_miner_bond,
            slash_amount,
            primary_window_blocks: DEFAULT_PRIMARY_WINDOW_BLOCKS,
            base_fee: DEFAULT_BASE_FEE,
            min_base_fee: DEFAULT_MIN_BASE_FEE,
            max_base_fee: DEFAULT_MAX_BASE_FEE,
            target_open_jobs: DEFAULT_TARGET_OPEN_JOBS,
            burned_base_fees: 0,
            idle_blocks_count: 0,
            next_job_id: 1,
            jobs: Vec::new(),
            balances: HashMap::new(),
            bonds: HashMap::new(),
            escrowed: 0,
            slashed_burn: 0,
            idle_audit: None,
            minted_subsidy: 0,
            initial_supply: 0,
            slash_events: 0,
            settled_count: 0,
        }
    }

    /// Configure era length (blocks per era) for `active_since_era + 1 <= current_era` Sybil gating.
    pub fn with_era_length(mut self, era_length_blocks: u64) -> Self {
        assert!(era_length_blocks >= 1, "era_length_blocks must be >= 1");
        self.workers.era_length_blocks = era_length_blocks;
        self
    }

    /// Pin a canonical `WeightRegistry` (`weight_registry_root` over `Ptq1WeightTree` roots).
    pub fn with_weight_registry(mut self, registry: &WeightRegistry, records: &[RegisteredPtq1Weight]) -> Self {
        self.weight_registry_root = Some(registry.root());
        self.allowed_weight_roots.clear();
        for w in records {
            assert!(registry.contains(w), "weight record not in WeightRegistry");
            self.allowed_weight_roots.insert(w.root);
        }
        self
    }

    pub fn weight_registry_root(&self) -> Option<Digest> {
        self.weight_registry_root
    }

    pub fn current_era(&self) -> u64 {
        self.workers.era_for_height(self.chain.next_height())
    }

    /// Configure the HRW primary exclusivity window length in blocks (0 disables exclusivity).
    pub fn with_primary_window(mut self, primary_window_blocks: u64) -> Self {
        self.primary_window_blocks = primary_window_blocks;
        self
    }

    pub fn set_primary_window(&mut self, primary_window_blocks: u64) {
        self.primary_window_blocks = primary_window_blocks;
    }

    /// Configure EIP-1559 base fee bounds and open-job utilization target.
    pub fn with_fee_config(
        mut self,
        base_fee: u64,
        min_base_fee: u64,
        max_base_fee: u64,
        target_open_jobs: usize,
    ) -> Self {
        assert!(min_base_fee >= 1, "min_base_fee must be >= 1");
        assert!(min_base_fee <= max_base_fee, "min_base_fee must not exceed max_base_fee");
        assert!(target_open_jobs >= 1, "target_open_jobs must be >= 1");
        self.min_base_fee = min_base_fee;
        self.max_base_fee = max_base_fee;
        self.base_fee = base_fee.clamp(min_base_fee, max_base_fee);
        self.target_open_jobs = target_open_jobs;
        self
    }

    /// Configure the discounted idle audit target ratio `num / den` (`1 <= num < den`).
    pub fn with_idle_weight(mut self, num: u64, den: u64) -> Self {
        self.chain = self.chain.with_idle_gamma(num, den);
        self
    }

    /// Mint genesis balance to an account (client or miner ID).
    pub fn credit(&mut self, account: Digest, amount: u64) {
        *self.balances.entry(account).or_insert(0) += amount;
        self.initial_supply += amount;
    }

    /// Register a genesis worker (Ed448 + `ML-DSA-44` keys, `active_since_era = 0`) before bonding.
    pub fn register_genesis_worker(
        &mut self,
        miner_pk: [u8; PUBLIC_KEY_LEN],
        mldsa44_pk: &[u8],
    ) -> Result<Digest, PoolError> {
        let _ = validate_miner_pk(&miner_pk).map_err(|_| PoolError::InvalidPublicKey)?;
        let id = self
            .workers
            .register_genesis_worker(miner_pk, mldsa44_pk, 0)
            .map_err(|_| PoolError::InvalidPublicKey)?;
        if !self.epoch_miners.contains(&id) {
            self.epoch_miners.push(id);
            self.epoch_miners.sort_unstable();
        }
        Ok(id)
    }

    /// Lock `amount` from `miner_pk`'s spendable balance into their slashable bond.
    /// If `miner_pk` was not previously registered (e.g. not a genesis worker), registers them at
    /// `active_since_era = self.current_era()`, requiring `active_since_era + 1 <= current_era`
    /// before they may submit 1-pass (`eta == 0`) tickets! `mldsa44_pk` is the worker's
    /// `ML-DSA-44` key: pinned at first registration, and required to match on every top-up.
    pub fn deposit_bond(
        &mut self,
        miner_pk: [u8; PUBLIC_KEY_LEN],
        mldsa44_pk: &[u8],
        amount: u64,
    ) -> Result<Digest, PoolError> {
        let _ = validate_miner_pk(&miner_pk).map_err(|_| PoolError::InvalidPublicKey)?;
        let mldsa44_pk_hash = validate_mldsa44_pk(mldsa44_pk).map_err(|_| PoolError::InvalidPublicKey)?;
        let miner = miner_pk_digest(&miner_pk);
        if self.workers.entry(&miner).is_some_and(|e| e.mldsa44_pk_hash != mldsa44_pk_hash) {
            return Err(PoolError::InvalidPublicKey);
        }
        let bal = self.balances.get(&miner).copied().unwrap_or(0);
        if bal < amount {
            return Err(PoolError::InsufficientBalance { account: miner, need: amount, have: bal });
        }
        *self.balances.entry(miner).or_insert(0) -= amount;
        let new_bond = {
            let b = self.bonds.entry(miner).or_insert(0);
            *b += amount;
            *b
        };
        let cur_era = self.current_era();
        if self.workers.entry(&miner).is_some() {
            self.workers.set_bond(&miner, new_bond);
        } else {
            self.workers
                .register_worker(miner_pk, mldsa44_pk, new_bond, cur_era)
                .map_err(|_| PoolError::InvalidPublicKey)?;
        }
        Ok(miner)
    }

    pub fn balance(&self, account: &Digest) -> u64 {
        self.balances.get(account).copied().unwrap_or(0)
    }

    pub fn bond(&self, miner: &Digest) -> u64 {
        self.bonds.get(miner).copied().unwrap_or(0)
    }

    /// Deterministically sorted list of active bonded miners eligible at `current_era`
    /// (`bond >= min_miner_bond` AND `active_since_era + 1 <= current_era`).
    pub fn active_bonded_miners(&self) -> Vec<Digest> {
        self.workers.active_miners_at_era(self.current_era())
    }

    /// Chain-derived epoch beacon for HRW rendezvous sharding at the current height.
    pub fn epoch_beacon(&self) -> Digest {
        let mut h = Ts::new(ds::LEAF);
        h.absorb(b"dark-pouw/epoch-beacon/v1")
            .absorb(&self.chain.tip_hash)
            .absorb_u64(self.chain.next_height());
        h.digest()
    }

    /// Rank-1 HRW primary miner for `job` in the eligible roster frozen with its beacon.
    pub fn primary_miner_for_job(&self, job: &BountyJob) -> Option<Digest> {
        job.primary
    }

    pub fn escrowed_total(&self) -> u64 {
        self.escrowed
    }

    pub fn slashed_total(&self) -> u64 {
        self.slashed_burn
    }

    pub fn burned_base_fees_total(&self) -> u64 {
        self.burned_base_fees
    }

    pub fn total_burned(&self) -> u64 {
        self.slashed_burn + self.burned_base_fees
    }

    /// Exact token conservation check:
    /// `sum(balances) + sum(bonds) + escrowed + slashed_burn + burned_base_fees == initial_supply + minted_subsidy`.
    pub fn conservation_holds(&self) -> bool {
        let sum_bal: u128 = self.balances.values().map(|&v| v as u128).sum();
        let sum_bond: u128 = self.bonds.values().map(|&v| v as u128).sum();
        sum_bal
            + sum_bond
            + self.escrowed as u128
            + self.slashed_burn as u128
            + self.burned_base_fees as u128
            == self.initial_supply as u128 + self.minted_subsidy as u128
    }

    /// Exact integer expected miner payoff per ticket draw (scaled by `u64::MAX`) for comparing
    /// real user bounty jobs, self-posted wash jobs, and discounted idle audit fallback blocks.
    pub fn expected_miner_ev(&self, strategy: MiningStrategy) -> i128 {
        let req_target = self.chain.required_target() as i128;
        let subsidy = self.block_subsidy as i128;
        match strategy {
            MiningStrategy::RealUserJob { tip } => req_target * (subsidy + tip as i128),
            MiningStrategy::SelfWashJob { base_fee } => req_target * (subsidy - base_fee as i128),
            MiningStrategy::IdleAuditFallback => req_target * subsidy,
        }
    }

    /// **Committee-Free Public Consensus Checkpoint Entry**: verifies and applies a `DPWT` checkpoint
    /// block directly to `self.chain` (`cum_work`, tip hash, height, ASERT schedule) with **ZERO**
    /// custodian `LpnSettleKey` probes or secret shares!
    ///
    /// This entry settles no job, so it burns no fee and the checkpoint earns the base
    /// `gamma * W` only; the burn-backed bonus is credited where a job's `base_fee` is burned
    /// (`submit_and_settle_*`).
    pub fn accept_public_checkpoint(
        &mut self,
        weight_registry_root: &Digest,
        now_ms: u64,
        checkpoint: &DpwtCheckpointBlock,
    ) -> Result<VerifiedDpwtCheckpoint, DpwtReject> {
        if self.weight_registry_root != Some(*weight_registry_root) {
            return Err(DpwtReject::UnregisteredWeight);
        }
        let verified = verify_dpwt_checkpoint_block(
            &self.chain_id,
            &self.chain,
            &self.workers,
            weight_registry_root,
            now_ms,
            0,
            checkpoint,
        )?;
        self.chain.apply_dpwt_checkpoint(&verified);
        self.epoch_miners = self.active_bonded_miners();
        self.penalized.clear();
        Ok(verified)
    }

    /// Post an encrypted `PTQ1_0` inference job with explicit EIP-1559 `base_fee` (>= current `self.base_fee`)
    /// and miner `tip`, debiting `base_fee + tip` from `client` into escrow.
    pub fn post_job_with_fee(
        &mut self,
        client: Digest,
        kind: BountyKind,
        base_fee: u64,
        tip: u64,
        expiry_height: u64,
        payload_digest: Digest,
    ) -> Result<u64, PoolError> {
        if self.weight_registry_root.is_none() {
            return Err(PoolError::UnregisteredWeight);
        }
        let (weight, dims, t_tok) = match &kind {
            BountyKind::Mlwe5Ptq1 { weight, dims, t_tok, primes, .. } => {
                if *primes != crate::bonsai_ternary_pouw::primes5() {
                    return Err(PoolError::KindMismatch);
                }
                (weight, dims, *t_tok)
            }
            BountyKind::LpnM31Ptq1 { weight, dims, t_tok, .. } => (weight, dims, *t_tok),
        };
        let canonical_dm = match &kind {
            BountyKind::Mlwe5Ptq1 { dm, .. } | BountyKind::LpnM31Ptq1 { dm, .. } => *dm,
        };
        if canonical_dm != DigestMode::TurboShake256 {
            return Err(PoolError::KindMismatch);
        }
        if self.weight_registry_root.is_none() || !self.allowed_weight_roots.contains(&weight.root) {
            return Err(PoolError::UnregisteredWeight);
        }
        if dims.m != 16
            || dims.r != 128
            || dims.k == 0
            || dims.n == 0
            || dims.k % 128 != 0
            || dims.n % 128 != 0
            || (weight.k, weight.n) != (dims.k, dims.n)
            || t_tok == 0
            || t_tok.checked_next_multiple_of(crate::pouw::SUB_R) != Some(dims.m)
            || dims.m.checked_mul(dims.k).is_none()
            || dims.k.checked_mul(dims.n).is_none()
            || dims.m.checked_mul(dims.n).is_none()
        {
            return Err(PoolError::KindMismatch);
        }
        if base_fee < self.base_fee {
            return Err(PoolError::InsufficientBaseFee { need: self.base_fee, have: base_fee });
        }
        let reward = base_fee.checked_add(tip).ok_or_else(|| PoolError::InsufficientBalance {
            account: client,
            need: u64::MAX,
            have: self.balance(&client),
        })?;
        if reward == 0 {
            return Err(PoolError::ZeroReward);
        }
        let current_height = self.chain.next_height();
        if expiry_height <= current_height {
            return Err(PoolError::InvalidExpiry { expiry: expiry_height, current_height });
        }
        let bal = self.balance(&client);
        if bal < reward {
            return Err(PoolError::InsufficientBalance { account: client, need: reward, have: bal });
        }
        *self.balances.entry(client).or_insert(0) -= reward;
        self.escrowed += reward;
        let mining_macs = kind.mining_macs().max(1);
        let epoch_beacon = self.epoch_beacon();
        let job_id = self.next_job_id;
        self.next_job_id += 1;
        self.jobs.push(BountyJob {
            job_id,
            client,
            kind,
            base_fee,
            tip,
            reward,
            posted_height: current_height,
            expiry_height,
            mining_macs,
            payload_digest,
            epoch_beacon,
            primary: hrw_rank_miners(&epoch_beacon, job_id, &self.epoch_miners).first().copied(),
            status: JobStatus::Open,
        });
        Ok(job_id)
    }

    /// Post an encrypted `PTQ1_0` inference job locking the current `self.base_fee` and `tip = reward - base_fee`.
    pub fn post_job(
        &mut self,
        client: Digest,
        kind: BountyKind,
        reward: u64,
        expiry_height: u64,
        payload_digest: Digest,
    ) -> Result<u64, PoolError> {
        if reward == 0 {
            return Err(PoolError::ZeroReward);
        }
        if reward < self.base_fee {
            return Err(PoolError::InsufficientBaseFee { need: self.base_fee, have: reward });
        }
        let base_fee = self.base_fee;
        let tip = reward - base_fee;
        self.post_job_with_fee(client, kind, base_fee, tip, expiry_height, payload_digest)
    }

    pub fn job(&self, job_id: u64) -> Option<&BountyJob> {
        self.jobs.iter().find(|j| j.job_id == job_id)
    }

    /// Expire all `Open` jobs with `expiry_height <= current_height` and refund their escrowed rewards to clients.
    pub fn expire_jobs(&mut self) -> usize {
        let h = self.chain.next_height();
        let mut count = 0usize;
        for job in &mut self.jobs {
            if job.status == JobStatus::Open && job.expiry_height <= h {
                job.status = JobStatus::Expired;
                self.escrowed -= job.reward;
                *self.balances.entry(job.client).or_insert(0) += job.reward;
                count += 1;
            }
        }
        count
    }

    /// Select the `Open`, non-expired job with the highest `tip / mining_macs` ratio.
    pub fn select_best_job(&self) -> Option<&BountyJob> {
        let h = self.chain.next_height();
        self.jobs
            .iter()
            .filter(|j| j.status == JobStatus::Open && j.expiry_height > h)
            .max_by(|a, b| {
                let lhs = (a.tip as u128) * (b.mining_macs as u128);
                let rhs = (b.tip as u128) * (a.mining_macs as u128);
                lhs.cmp(&rhs).then_with(|| b.job_id.cmp(&a.job_id))
            })
    }

    /// Select the highest `tip / mining_macs` open, non-expired job eligible for `miner` under HRW sharding
    /// and era-gated bonded registration (`active_since_era + 1 <= current_era`).
    pub fn select_job_for_miner(&self, miner: &Digest) -> Option<&BountyJob> {
        let h = self.chain.next_height();
        if self.check_bond_and_era(*miner, h).is_err() {
            return None;
        }
        self.jobs
            .iter()
            .filter(|j| {
                if j.status != JobStatus::Open || j.expiry_height <= h {
                    return false;
                }
                let failover_height = j.posted_height.saturating_add(self.primary_window_blocks);
                if h < failover_height {
                    j.primary == Some(*miner)
                } else {
                    true
                }
            })
            .max_by(|a, b| {
                let lhs = (a.tip as u128) * (b.mining_macs as u128);
                let rhs = (b.tip as u128) * (a.mining_macs as u128);
                lhs.cmp(&rhs).then_with(|| b.job_id.cmp(&a.job_id))
            })
    }

    /// Build the canonical 1-pass (`eta == 0`) `BlockTemplate` for mining `job_id` as `miner`.
    pub fn template_for_job(&self, job_id: u64, miner: Digest) -> Result<BlockTemplate, PoolError> {
        let job = self.job(job_id).ok_or(PoolError::JobNotFound(job_id))?;
        let tx_root = derive_job_miner_sigma(
            &self.chain.tip_hash,
            self.chain.next_height(),
            self.chain.required_target(),
            job.job_id,
            &job.payload_digest,
            &miner,
        );
        Ok(self.chain.next_template(miner, tx_root))
    }

    /// Select the canonical audit workload in pool configuration before mining.
    pub fn configure_idle_audit(&mut self, weight: RegisteredPtq1Weight, dims: Dims, dm: DigestMode, root: Digest) {
        self.idle_audit = Some((weight, dims, dm, root));
    }

    pub fn template_for_idle_audit(&self, miner: Digest) -> Result<BlockTemplate, PoolError> {
        let (_, _, _, root) = self.idle_audit.as_ref().ok_or(PoolError::KindMismatch)?;
        let mut h = Ts::new(ds::LEAF);
        h.absorb(b"dark-pouw/idle-audit/v1").absorb(root);
        Ok(self.chain.next_template(miner, h.digest()))
    }

    fn check_bond_and_era(&self, miner: Digest, height: u64) -> Result<(), PoolError> {
        let have = self.bond(&miner);
        if have < self.min_miner_bond {
            return Err(PoolError::InsufficientBond { miner, need: self.min_miner_bond, have });
        }
        let current_era = self.workers.era_for_height(height);
        if !self.workers.is_active_at_era(&miner, current_era) {
            let active_since_era = self.workers.entry(&miner).map(|e| e.active_since_era);
            return Err(PoolError::WorkerNotActiveForEra { miner, active_since_era, current_era });
        }
        Ok(())
    }

    fn check_primary_window(&self, job: &BountyJob, next_h: u64, miner: Digest) -> Result<(), PoolError> {
        let failover_height = job.posted_height.saturating_add(self.primary_window_blocks);
        if next_h < failover_height {
            let primary = job.primary.ok_or(PoolError::NoPrimaryMinerInWindow { job_id: job.job_id, failover_height })?;
            if miner != primary {
                return Err(PoolError::NotPrimaryMinerInWindow { job_id: job.job_id, primary, got: miner, failover_height });
            }
        }
        Ok(())
    }

    fn slash_miner(&mut self, miner: Digest, evidence: Digest) -> u64 {
        if !self.penalized.insert(evidence) {
            return 0;
        }
        let bond = self.bonds.entry(miner).or_insert(0);
        let penalty = (*bond).min(self.slash_amount);
        *bond -= penalty;
        self.workers.set_bond(&miner, *bond);
        self.slashed_burn += penalty;
        self.slash_events += 1;
        penalty
    }

    fn open_job_count_at(&self, height: u64) -> usize {
        self.jobs.iter().filter(|j| j.status == JobStatus::Open && j.expiry_height > height).count()
    }

    /// Pure-integer EIP-1559 base fee update (bounded to +/-12.5% per block, clamped to `[min_base_fee, max_base_fee]`).
    fn adjust_base_fee(&mut self, open_demand: usize, is_idle: bool) {
        let min_bf = self.min_base_fee.max(1) as u128;
        let max_bf = self.max_base_fee.max(min_bf as u64) as u128;
        let cur = (self.base_fee as u128).clamp(min_bf, max_bf);
        let next = if is_idle {
            let delta = (cur / 8).max(1);
            cur.saturating_sub(delta)
        } else {
            let target = self.target_open_jobs.max(1) as u128;
            let demand = open_demand as u128;
            if demand > target {
                let excess = (demand - target).min(target);
                let delta = ((cur * excess) / (target * 8)).max(1);
                cur.saturating_add(delta)
            } else if demand < target {
                let deficit = target - demand;
                let delta = ((cur * deficit) / (target * 8)).max(1);
                cur.saturating_sub(delta)
            } else {
                cur
            }
        };
        self.base_fee = next.clamp(min_bf, max_bf) as u64;
    }

    /// Submit a mined 5-plane MLWE `PTQ1_0` block together with the pre-decrypt quotient lift `(y5, z)`.
    /// Enforces strict Ed448 authentication, era-gated bonded registration (`active_since_era + 1 <= current_era`),
    /// HRW primary-window exclusivity, 1-pass `eta == 0`, `(job_id, miner_pk)` seed binding,
    /// `verify_ptq1_block`, and public `settle_q5_lift` (`Settled<Vec<i64>>`).
    #[allow(clippy::too_many_arguments)]
    pub fn submit_and_settle_mlwe5(
        &mut self,
        job_id: u64,
        miner_pk: &[u8; PUBLIC_KEY_LEN],
        signature: &[u8; SIGNATURE_LEN],
        block: &Ptq1Block,
        now_ms: u64,
        b_c: &[i64],
        w: &IntWeight,
        y5: &[i64],
        z: &[i32],
    ) -> Result<(PayoutReceipt, Settled<Vec<i64>>), PoolError> {
        let miner = block.template.coinbase;
        let evidence = mlwe_submission(&self.chain_id, job_id, block, y5, z);
        authenticate_ed448(miner_pk, miner, evidence, signature)?;
        if block.template.prev_hash != self.chain.tip_hash || block.template.height != self.chain.next_height() {
            return Err(PoolError::TxRootMismatch);
        }
        let next_h = self.chain.next_height();
        self.check_bond_and_era(miner, next_h)?;
        if !self.chain.timestamp_valid_at(block.timestamp_ms, now_ms) {
            return Err(PoolError::InvalidTimestamp { prev: self.chain.tip_time_ms, got: block.timestamp_ms });
        }
        let req_target = self.chain.required_target();
        let idx = self.jobs.iter().position(|j| j.job_id == job_id).ok_or(PoolError::JobNotFound(job_id))?;
        if self.jobs[idx].status != JobStatus::Open {
            return Err(PoolError::JobNotOpen(job_id));
        }
        if self.jobs[idx].expiry_height <= next_h {
            return Err(PoolError::JobExpired { job_id, height: next_h, expiry: self.jobs[idx].expiry_height });
        }
        self.check_primary_window(&self.jobs[idx], next_h, miner)?;
        if block.eta != 0 {
            return Err(PoolError::NonZeroEtaOnBountyJob { got: block.eta });
        }
        let expected_tx_root = derive_job_miner_sigma(
            &self.chain.tip_hash,
            next_h,
            req_target,
            job_id,
            &self.jobs[idx].payload_digest,
            &miner,
        );
        if block.template.tx_root != expected_tx_root {
            return Err(PoolError::TxRootMismatch);
        }
        let (weight_rec, dims, t_tok, primes, dm) = match &self.jobs[idx].kind {
            BountyKind::Mlwe5Ptq1 { weight, dims, t_tok, primes, dm } => {
                (weight.clone(), *dims, *t_tok, primes.clone(), *dm)
            }
            _ => return Err(PoolError::KindMismatch),
        };
        if self.weight_registry_root.is_none() || !self.allowed_weight_roots.contains(&weight_rec.root) {
            return Err(PoolError::UnregisteredWeight);
        }
        let ptq_root = || -> Option<Digest> {
            if w.k != dims.k || w.n != dims.n || dims.k.checked_mul(dims.n) != Some(w.w.len()) {
                return None;
            }
            let ptq = crate::vulkan_miner::Ptq1Weight::from_int_weight(&w.w, w.k, w.n).ok()?;
            Some(crate::weight_binding::Ptq1WeightTree::try_commit(&ptq).ok()?.record.root)
        };
        if block.root != self.jobs[idx].payload_digest
            || t_tok.checked_mul(dims.k) != Some(b_c.len())
            || b_c.iter().any(|v| v.unsigned_abs() > crate::bonsai_ternary_pouw::H5)
            || ptq_root() != Some(weight_rec.root)
        {
            return Err(PoolError::TxRootMismatch);
        }
        let mut planes = Vec::with_capacity(primes.len());
        for f in &primes {
            let mut plane = vec![0; dims.m * dims.k];
            for (v, &x) in plane.iter_mut().zip(b_c) {
                *v = f.from_i64(x) as u8;
            }
            planes.push(plane);
        }
        let committed = crate::pouw::Job::commit(dims, primes.clone(), planes, w.residue_planes(&primes));
        if committed.root() != block.root {
            return Err(PoolError::TxRootMismatch);
        }
        // Gate 1: Full public PTQ1_0 block consensus verification.
        if !verify_ptq1_block(
            &self.chain.tip_hash,
            self.chain.tip_height,
            req_target,
            block,
            &dims,
            &primes,
            dm,
            &weight_rec,
        ) {
            let slashed = self.slash_miner(miner, evidence);
            return Err(PoolError::InvalidBlock { slashed });
        }
        // Gate 2: Public pre-decrypt integer GEMM lift settlement (`B_c * W = Y5 + Q5 * Z`).
        let Some(settled) = settle_q5_lift(b_c, w, y5, z, t_tok, &block.root) else {
            let slashed = self.slash_miner(miner, evidence);
            return Err(PoolError::SettlementRejected {
                slashed,
                detail: "Q5 lift Freivalds settlement rejected forged output before decryption".into(),
            });
        };
        let open_demand = self.open_job_count_at(next_h);
        let bhash = ptq1_block_hash(block);
        let reward = self.jobs[idx].reward;
        let base_fee_burned = self.jobs[idx].base_fee;
        let tip_paid = self.jobs[idx].tip;
        debug_assert_eq!(base_fee_burned + tip_paid, reward);
        self.jobs[idx].status = JobStatus::Settled { miner, block_hash: bhash, settled_height: next_h };
        self.escrowed -= reward;
        self.burned_base_fees += base_fee_burned;
        self.minted_subsidy += self.block_subsidy;
        *self.balances.entry(miner).or_insert(0) += tip_paid + self.block_subsidy;
        let work = checkpoint_block_work(
            req_target,
            false,
            base_fee_burned,
            self.chain.work_per_burned_unit(),
            self.chain.idle_gamma_num,
            self.chain.idle_gamma_den,
        );
        self.chain.apply_verified_tip_with_work(bhash, next_h, block.timestamp_ms, work, base_fee_burned);
        self.epoch_miners = self.active_bonded_miners();
        self.penalized.clear();
        self.settled_count += 1;
        self.adjust_base_fee(open_demand, false);
        Ok((
            PayoutReceipt {
                job_id,
                height: next_h,
                block_hash: bhash,
                miner,
                base_fee_burned,
                tip_paid,
                bounty_paid: tip_paid,
                block_subsidy_paid: self.block_subsidy,
                next_base_fee: self.base_fee,
                next_target: self.chain.required_target(),
                cum_work: self.chain.cum_work,
            },
            settled,
        ))
    }

    /// Submit a mined single-plane exact `LPN-PoUW` block together with denoised `Y` for off-spine
    /// bounty escrow settlement.
    ///
    /// Order of verification (strict verify-before-decrypt & committee-free separation):
    /// 1. Strict Ed448 auth, era-gated bonded worker check (`active_since_era + 1 <= current_era`),
    ///    `eta == 0`, `(job_id, miner_pk)` sigma binding, and public `verify_lpn_block`;
    /// 2. Public key-free `M31` Freivalds (`settle_gemm_mod_m31`, absorbing full `(X', W, Y)` BEFORE
    ///    challenge -> `Settled<Vec<u32>>`), rejecting and slashing forged `Y` WITHOUT touching or
    ///    retiring custodians' secret `LpnSettleKey`;
    /// 3. Off-spine custodian `LpnSettleKey::settle_verified` gating ONLY escrow payout & share unmasking.
    #[allow(clippy::too_many_arguments)]
    pub fn submit_and_settle_lpn(
        &mut self,
        job_id: u64,
        miner_pk: &[u8; PUBLIC_KEY_LEN],
        signature: &[u8; SIGNATURE_LEN],
        block: &LpnBlock,
        now_ms: u64,
        settle_key: &LpnSettleKey,
        msgs: [&MaskedMsg; 3],
        y: Vec<u32>,
    ) -> Result<(PayoutReceipt, SettledLpn), PoolError> {
        let miner = block.template.coinbase;
        let evidence = lpn_submission(&self.chain_id, job_id, block, &y);
        authenticate_ed448(miner_pk, miner, evidence, signature)?;
        if block.template.prev_hash != self.chain.tip_hash || block.template.height != self.chain.next_height() {
            return Err(PoolError::TxRootMismatch);
        }
        let next_h = self.chain.next_height();
        self.check_bond_and_era(miner, next_h)?;
        if !self.chain.timestamp_valid_at(block.timestamp_ms, now_ms) {
            return Err(PoolError::InvalidTimestamp { prev: self.chain.tip_time_ms, got: block.timestamp_ms });
        }
        let req_target = self.chain.required_target();
        let idx = self.jobs.iter().position(|j| j.job_id == job_id).ok_or(PoolError::JobNotFound(job_id))?;
        if self.jobs[idx].status != JobStatus::Open {
            return Err(PoolError::JobNotOpen(job_id));
        }
        if self.jobs[idx].expiry_height <= next_h {
            return Err(PoolError::JobExpired { job_id, height: next_h, expiry: self.jobs[idx].expiry_height });
        }
        self.check_primary_window(&self.jobs[idx], next_h, miner)?;
        if block.eta != 0 {
            return Err(PoolError::NonZeroEtaOnBountyJob { got: block.eta });
        }
        let expected_tx_root = derive_job_miner_sigma(
            &self.chain.tip_hash,
            next_h,
            req_target,
            job_id,
            &self.jobs[idx].payload_digest,
            &miner,
        );
        if block.template.tx_root != expected_tx_root {
            return Err(PoolError::TxRootMismatch);
        }
        let (weight_rec, dims, t_tok, dm) = match &self.jobs[idx].kind {
            BountyKind::LpnM31Ptq1 { weight, dims, t_tok, dm } => (weight.clone(), *dims, *t_tok, *dm),
            _ => return Err(PoolError::KindMismatch),
        };
        if self.weight_registry_root.is_none() || !self.allowed_weight_roots.contains(&weight_rec.root) {
            return Err(PoolError::UnregisteredWeight);
        }
        if block.proof.a_root != self.jobs[idx].payload_digest
            || (settle_key.k, settle_key.n) != (dims.k, dims.n)
            || settle_key.registered_weight_root() != Some(weight_rec.root)
        {
            return Err(PoolError::TxRootMismatch);
        }
        let committed = crate::lpn_pouw::LpnJob::commit_from_msgs(msgs, t_tok, &weight_rec)
            .map_err(|_| PoolError::TxRootMismatch)?;
        if committed.dims != dims || committed.root() != block.root {
            return Err(PoolError::TxRootMismatch);
        }
        // Gate 1: Full public LPN-PoUW block consensus verification.
        if !verify_lpn_block(
            &self.chain.tip_hash,
            self.chain.tip_height,
            req_target,
            block,
            &dims,
            dm,
            &weight_rec,
        ) {
            let slashed = self.slash_miner(miner, evidence);
            return Err(PoolError::InvalidBlock { slashed });
        }
        // Gate 2a: Public key-free M31 Freivalds BEFORE touching custodian secret LpnSettleKey!
        let x_prime: Vec<u32> = (0..t_tok * dims.k)
            .map(|i| add31(add31(msgs[0].data[i], msgs[1].data[i]), msgs[2].data[i]))
            .collect();
        let x_prime_digest = m31_operand_digest(&x_prime, t_tok, dims.k);
        let Some(public_settled) = settle_gemm_mod_m31(
            &x_prime,
            &settle_key.weight().w,
            &y,
            t_tok,
            dims.k,
            dims.n,
            &block.root,
        ) else {
            let slashed = self.slash_miner(miner, evidence);
            return Err(PoolError::SettlementRejected {
                slashed,
                detail: "public M31 Freivalds rejected forged output before touching custodian secret probes".into(),
            });
        };
        // Gate 2b: Off-spine custodian pair-coheld settlement ONLY for escrow payout & share unmasking.
        let [a, b, c] = msgs.map(|m| settle_key.partial(m).map_err(|_| PoolError::TxRootMismatch));
        let settled = match settle_key.settle_verified(&public_settled, [&a?, &b?, &c?], &x_prime_digest, t_tok) {
            Ok(s) => s,
            Err(LpnReject::Retired) => {
                return Err(PoolError::SettlementRejected { slashed: 0, detail: "settlement key retired".into() });
            }
            Err(e) => {
                let slashed = self.slash_miner(miner, evidence);
                return Err(PoolError::SettlementRejected {
                    slashed,
                    detail: format!("pair-coheld LPN settlement rejected: {:?}", e as LpnReject),
                });
            }
        };
        let open_demand = self.open_job_count_at(next_h);
        let bhash = lpn_block_hash(block);
        let reward = self.jobs[idx].reward;
        let base_fee_burned = self.jobs[idx].base_fee;
        let tip_paid = self.jobs[idx].tip;
        debug_assert_eq!(base_fee_burned + tip_paid, reward);
        self.jobs[idx].status = JobStatus::Settled { miner, block_hash: bhash, settled_height: next_h };
        self.escrowed -= reward;
        self.burned_base_fees += base_fee_burned;
        self.minted_subsidy += self.block_subsidy;
        *self.balances.entry(miner).or_insert(0) += tip_paid + self.block_subsidy;
        let work = checkpoint_block_work(
            req_target,
            false,
            base_fee_burned,
            self.chain.work_per_burned_unit(),
            self.chain.idle_gamma_num,
            self.chain.idle_gamma_den,
        );
        self.chain.apply_verified_tip_with_work(bhash, next_h, block.timestamp_ms, work, base_fee_burned);
        self.epoch_miners = self.active_bonded_miners();
        self.penalized.clear();
        self.settled_count += 1;
        self.adjust_base_fee(open_demand, false);
        Ok((
            PayoutReceipt {
                job_id,
                height: next_h,
                block_hash: bhash,
                miner,
                base_fee_burned,
                tip_paid,
                bounty_paid: tip_paid,
                block_subsidy_paid: self.block_subsidy,
                next_base_fee: self.base_fee,
                next_target: self.chain.required_target(),
                cum_work: self.chain.cum_work,
            },
            settled,
        ))
    }

    /// Submit a discounted idle audit fallback `LPN-PoUW` block when no user job is being settled.
    /// Verifies `verify_lpn_block` against `required_target`, credits the base `gamma * W`
    /// `cum_work`, pays `block_subsidy` only (0 tip, 0 burn), and steps `base_fee` downward.
    pub fn submit_idle_audit_block_lpn(
        &mut self,
        miner_pk: &[u8; PUBLIC_KEY_LEN],
        signature: &[u8; SIGNATURE_LEN],
        block: &LpnBlock,
        now_ms: u64,
        dims: &Dims,
        dm: DigestMode,
        weight_rec: &RegisteredPtq1Weight,
    ) -> Result<PayoutReceipt, PoolError> {
        let miner = block.template.coinbase;
        let evidence = lpn_submission(&self.chain_id, 0, block, &[]);
        authenticate_ed448(miner_pk, miner, evidence, signature)?;
        if block.template.prev_hash != self.chain.tip_hash || block.template.height != self.chain.next_height() {
            return Err(PoolError::TxRootMismatch);
        }
        let next_h = self.chain.next_height();
        self.check_bond_and_era(miner, next_h)?;
        if !self.chain.timestamp_valid_at(block.timestamp_ms, now_ms) {
            return Err(PoolError::InvalidTimestamp { prev: self.chain.tip_time_ms, got: block.timestamp_ms });
        }
        let req_target = self.chain.required_target();
        let configured = self
            .idle_audit
            .as_ref()
            .is_some_and(|(w, d, mode, root)| w == weight_rec && d == dims && *mode == dm && *root == block.root);
        if !configured {
            return Err(PoolError::TxRootMismatch);
        }
        if self.template_for_idle_audit(miner)? != block.template
            || !verify_lpn_block(
                &self.chain.tip_hash,
                self.chain.tip_height,
                req_target,
                block,
                dims,
                dm,
                weight_rec,
            )
        {
            let slashed = self.slash_miner(miner, evidence);
            return Err(PoolError::InvalidBlock { slashed });
        }
        let bhash = lpn_block_hash(block);
        let idle_work = self.chain.checkpoint_work(true, 0);
        self.minted_subsidy += self.block_subsidy;
        *self.balances.entry(miner).or_insert(0) += self.block_subsidy;
        self.chain.apply_verified_tip_with_work(bhash, next_h, block.timestamp_ms, idle_work, 0);
        self.epoch_miners = self.active_bonded_miners();
        self.penalized.clear();
        self.idle_blocks_count += 1;
        self.adjust_base_fee(0, true);
        Ok(PayoutReceipt {
            job_id: 0,
            height: next_h,
            block_hash: bhash,
            miner,
            base_fee_burned: 0,
            tip_paid: 0,
            bounty_paid: 0,
            block_subsidy_paid: self.block_subsidy,
            next_base_fee: self.base_fee,
            next_target: self.chain.required_target(),
            cum_work: self.chain.cum_work,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bonsai_ternary_pouw::IntWeight;
    use crate::chain::{
        mine_block_lpn_cpu, mine_block_lpn_cpu_one_pass, sign_dpwt_checkpoint, target_work,
        AsertParams, BurnGovernor, DpwtProofPayload, DpwtTicketKind,
    };
    use crate::lpn_mask::{
        reconstruct, share_input, LpnCorrection, LpnCustodian, LpnParams, LpnPublic, LpnSettleKey,
        LpnWeightHint, MaskedMsg,
    };
    use crate::lpn_pouw::{add31, LpnJob};
    use crate::vulkan_miner::{Ptq1Weight, TILE};
    use crate::weight_binding::Ptq1WeightTree;
    use crate::xof::SeedSource;
    use dregg_id::ed448::{Ed448SigningKey, SECRET_KEY_LEN};
    use std::collections::BTreeSet;
    use std::sync::Arc;

    const TEST_CHAIN: Digest = [37; 32];

    fn test_key(seed: u8) -> Ed448SigningKey {
        Ed448SigningKey::from_seed([seed; SECRET_KEY_LEN])
    }

    fn miner_pk(seed: u8) -> [u8; PUBLIC_KEY_LEN] {
        *test_key(seed).verifying_key().as_bytes()
    }

    fn miner_id(seed: u8) -> Digest {
        miner_pk_digest(&miner_pk(seed))
    }

    fn sign_for(seed: u8, message: Digest) -> [u8; SIGNATURE_LEN] {
        test_key(seed).sign(&message).to_bytes()
    }

    fn test_pq_key(seed: u8) -> (Vec<u8>, qsag_cred::MlDsaSigningKey) {
        qsag_cred::ml_dsa_keygen_from_seed(qsag_cred::MlDsaLevel::MlDsa44, &[seed; 32])
    }

    fn pq_pk(seed: u8) -> Vec<u8> {
        test_pq_key(seed).0
    }

    fn worker(seed: u8) -> ([u8; PUBLIC_KEY_LEN], Vec<u8>) {
        (miner_pk(seed), pq_pk(seed))
    }

    fn test_weight(k: usize, n: usize, seed: u64) -> (Arc<IntWeight>, Ptq1Weight, Ptq1WeightTree) {
        let mut s = seed;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (s >> 33) as u32
        };
        let codes: Vec<i8> = (0..n * k).map(|_| (next() % 3) as i8 - 1).collect();
        let scales = vec![0.01f32; n * k / TILE];
        let iw = Arc::new(IntWeight::from_ternary("pool_test", &codes, &scales, n, k, 10));
        let ptq = Ptq1Weight::from_int_weight(&iw.w, k, n).unwrap();
        let wtree = Ptq1WeightTree::commit(&ptq);
        (iw, ptq, wtree)
    }

    struct LpnTestFixture {
        k: usize,
        n: usize,
        t_tok: usize,
        dims: Dims,
        iw: Arc<IntWeight>,
        ptq: Ptq1Weight,
        wtree: Ptq1WeightTree,
        pubm: LpnPublic,
        hint: LpnWeightHint,
        custs: [LpnCustodian; 3],
    }

    impl LpnTestFixture {
        fn new(seed_tag: &'static [u8]) -> Self {
            let (k, n, t_tok) = (256usize, 128usize, 16usize);
            let (iw, ptq, wtree) = test_weight(k, n, 0xabcd_ef01);
            let seeds = SeedSource::FixedForBenchmark(seed_tag);
            let params = LpnParams { k, n1: 32, t: 24 };
            let pubm = LpnPublic::generate(params, &seeds.draw(b"L"));
            let hint = LpnWeightHint::precompute(&pubm, iw.clone()).unwrap();
            let custs: [LpnCustodian; 3] = std::array::from_fn(|p| LpnCustodian::new(p, &seeds));
            let dims = Dims { m: 16, k, n, r: 128 };
            Self { k, n, t_tok, dims, iw, ptq, wtree, pubm, hint, custs }
        }

        fn make_job(
            &self,
            seeds: &SeedSource<'_>,
            salt: usize,
        ) -> (Vec<i8>, Vec<MaskedMsg>, Vec<LpnCorrection>, Digest, LpnJob) {
            let x: Vec<i8> = (0..self.t_tok * self.k)
                .map(|idx| ((((idx + salt * 7) * 17 + 3) % 201) as i32 - 100) as i8)
                .collect();
            let shared = share_input(&x, seeds);
            let mut msgs = Vec::with_capacity(3);
            let mut corrs = Vec::with_capacity(3);
            for c in 0..3 {
                let off = self.custs[c].offline(&self.pubm, &self.hint, self.t_tok).unwrap();
                let (m, corr) = off.mask(&shared.call, &shared.shares[c]);
                msgs.push(m);
                corrs.push(corr);
            }
            let lpn_job = LpnJob::commit_from_msgs([&msgs[0], &msgs[1], &msgs[2]], self.t_tok, &self.wtree.record).unwrap();
            (x, msgs, corrs, lpn_job.a_root(), lpn_job)
        }

        fn kind(&self) -> BountyKind {
            BountyKind::LpnM31Ptq1 {
                weight: self.wtree.record.clone(),
                dims: self.dims,
                t_tok: self.t_tok,
                dm: DigestMode::TurboShake256,
            }
        }
    }

    #[test]
    fn rejects_unauthenticated_third_party_slash() {
        let fx = LpnTestFixture::new(b"signed-idle");
        let seeds = SeedSource::FixedForBenchmark(b"signed-idle");
        let (_, _, _, _, job) = fx.make_job(&seeds, 0);
        let chain = ChainState::new(u64::MAX, 0, AsertParams::new(100, 1000, 1, u64::MAX));
        let pk = miner_pk(2);
        let id = miner_id(2);
        let mut pool = BountyPool::new(TEST_CHAIN, vec![worker(2)], chain, 20, 10, 1);
        pool.credit(id, 40);
        pool.deposit_bond(pk, &pq_pk(2), 40).unwrap();
        let mode = DigestMode::TurboShake256;
        pool.configure_idle_audit(fx.wtree.record.clone(), fx.dims, mode, job.root());
        let template = pool.template_for_idle_audit(id).unwrap();
        let mut block = mine_block_lpn_cpu(&template, 100, &job, &fx.ptq, &fx.iw.w, &fx.wtree, mode).block;
        let signed = sign_for(2, lpn_submission(&TEST_CHAIN, 0, &block, &[]));
        for bad_signature in [[0u8; SIGNATURE_LEN], sign_for(2, lpn_submission(&[19; 32], 0, &block, &[]))] {
            assert_eq!(
                pool.submit_idle_audit_block_lpn(&pk, &bad_signature, &block, u64::MAX, &fx.dims, mode, &fx.wtree.record),
                Err(PoolError::InvalidSignature)
            );
        }
        block.proof.a_strip[0] ^= 1;
        assert_eq!(
            pool.submit_idle_audit_block_lpn(&pk, &signed, &block, u64::MAX, &fx.dims, mode, &fx.wtree.record),
            Err(PoolError::InvalidSignature)
        );
        assert_eq!(pool.bond(&id), 40);
        assert_eq!(pool.slash_events, 0);
    }

    #[test]
    fn mlwe_settlement_requires_the_posted_matrix_and_weight() {
        let (w, _, tree) = test_weight(128, 128, 88);
        let dims = Dims { m: 16, k: 128, n: 128, r: 128 };
        let primes = crate::bonsai_ternary_pouw::primes5();
        let inputs = vec![vec![0; dims.m * dims.k]; primes.len()];
        let job = crate::pouw::Job::commit(dims, primes.clone(), inputs, w.residue_planes(&primes));
        let chain = ChainState::new(u64::MAX, 0, AsertParams::new(100, 1000, 1, u64::MAX));
        let pk = miner_pk(2);
        let id = miner_id(2);
        let mut pool = BountyPool::new(TEST_CHAIN, vec![worker(2)], chain, 20, 10, 1).with_primary_window(0);
        let client = [1; 32];
        pool.credit(client, 100);
        pool.credit(id, 100);
        pool.deposit_bond(pk, &pq_pk(2), 50).unwrap();
        let kind = BountyKind::Mlwe5Ptq1 { weight: tree.record.clone(), dims, primes, t_tok: 1, dm: DigestMode::TurboShake256 };
        let jid = pool.post_job(client, kind, 60, 10, job.root()).unwrap();
        let template = pool.template_for_job(jid, id).unwrap();
        let proof = crate::proof_freivalds::prove_winning_tile(&job, &template.header(0, job.root()), 0, 0, 0, 0, 0, 0);
        let block = Ptq1Block { template, timestamp_ms: 100, eta: 0, root: job.root(), opening: tree.open(&proof), proof };
        let (b, y, z) = (vec![0; dims.k], vec![0; dims.n], vec![0; dims.n]);
        let mut different = b.clone();
        different[0] = 1;
        let sig = sign_for(2, mlwe_submission(&TEST_CHAIN, jid, &block, &y, &z));
        assert!(matches!(pool.submit_and_settle_mlwe5(jid, &pk, &sig, &block, u64::MAX, &different, &w, &y, &z), Err(PoolError::TxRootMismatch)));
        let (other_w, _, _) = test_weight(128, 128, 89);
        assert!(matches!(pool.submit_and_settle_mlwe5(jid, &pk, &sig, &block, u64::MAX, &b, &other_w, &y, &z), Err(PoolError::TxRootMismatch)));
        assert_eq!(pool.chain.tip_height, None);
        assert_eq!(pool.job(jid).unwrap().status, JobStatus::Open);
        pool.submit_and_settle_mlwe5(jid, &pk, &sig, &block, u64::MAX, &b, &w, &y, &z).unwrap();
        assert_eq!(pool.chain.tip_height, Some(0));
    }

    #[test]
    fn bounty_pool_selection_settlement_slashing_public_freivalds_first_and_conservation() {
        let fx = LpnTestFixture::new(b"bounty-pool-test");
        let seeds = SeedSource::FixedForBenchmark(b"bounty-pool-test");
        let asert = AsertParams::new(1_000, 4_000, 1, u64::MAX);
        let chain = ChainState::new(u64::MAX / 2, 0, asert);
        let pk_hon = miner_pk(0xA1);
        let id_hon = miner_id(0xA1);
        let pk_bad = miner_pk(0xBA);
        let id_bad = miner_id(0xBA);
        let mut pool = BountyPool::new(TEST_CHAIN, vec![worker(0xA1), worker(0xBA)], chain, 50, 100, 40).with_primary_window(0);

        let client = [0xC1; 32];
        pool.credit(client, 1_000);
        pool.credit(id_hon, 200);
        pool.credit(id_bad, 200);
        pool.deposit_bond(pk_hon, &pq_pk(0xA1), 150).unwrap();
        pool.deposit_bond(pk_bad, &pq_pk(0xBA), 150).unwrap();
        assert!(pool.conservation_holds());

        let (x, msgs, corrs, p_dig, lpn_job) = fx.make_job(&seeds, 0);
        let base_fee = pool.base_fee;
        let j_low = pool.post_job(client, fx.kind(), 100, 10, p_dig).unwrap();
        let j_high = pool.post_job(client, fx.kind(), 250, 10, p_dig).unwrap();
        let j_exp = pool.post_job(client, fx.kind(), 50, 1, p_dig).unwrap();
        assert_eq!(pool.select_best_job().unwrap().job_id, j_high);
        assert!(j_low != j_high && j_exp != j_high);

        // Adversarial case 1: forged Y (+1 in entry 0) -> caught by PUBLIC M31 Freivalds BEFORE
        // touching custodian secret LpnSettleKey (so settle_key is NOT retired!), bond is slashed!
        let bad_tmpl = pool.template_for_job(j_high, id_bad).unwrap();
        let bad_mined = mine_block_lpn_cpu_one_pass(
            &bad_tmpl, 1_000, &lpn_job, &fx.ptq, &fx.iw.w, &fx.wtree, DigestMode::TurboShake256,
        )
        .expect("1-pass mine wins at test target");
        let settle_key = LpnSettleKey::generate(&fx.hint, &seeds);
        let mut forged_y = bad_mined.y_denoised.clone();
        forged_y[0] = add31(forged_y[0], 1);
        let bad_sig = sign_for(0xBA, lpn_submission(&TEST_CHAIN, j_high, &bad_mined.block, &forged_y));
        let err = pool.submit_and_settle_lpn(
            j_high, &pk_bad, &bad_sig, &bad_mined.block, u64::MAX, &settle_key, [&msgs[0], &msgs[1], &msgs[2]], forged_y,
        );
        assert!(matches!(err, Err(PoolError::SettlementRejected { slashed: 40, .. })));
        assert_eq!(pool.bond(&id_bad), 110);
        assert_eq!(pool.slashed_total(), 40);
        assert!(!settle_key.is_retired(), "public M31 Freivalds must reject forged Y BEFORE touching/retiring secret LpnSettleKey");
        assert!(pool.conservation_holds());

        // Adversarial case 2: tampered winning tile -> rejected & slashed before settlement runs.
        let mut bad_block = bad_mined.block.clone();
        bad_block.proof.m_sub[0] = add31(bad_block.proof.m_sub[0], 1);
        let bad_sig2 = sign_for(0xBA, lpn_submission(&TEST_CHAIN, j_high, &bad_block, &bad_mined.y_denoised));
        let err2 = pool.submit_and_settle_lpn(
            j_high, &pk_bad, &bad_sig2, &bad_block, u64::MAX, &settle_key, [&msgs[0], &msgs[1], &msgs[2]], bad_mined.y_denoised.clone(),
        );
        assert!(matches!(err2, Err(PoolError::InvalidBlock { slashed: 40 })));
        assert_eq!(pool.bond(&id_bad), 70);
        assert_eq!(pool.slashed_total(), 80);

        // Honest miner settles j_high with the STILL-UNRETIRED settle_key!
        let hon_tmpl = pool.template_for_job(j_high, id_hon).unwrap();
        let hon_mined = mine_block_lpn_cpu_one_pass(
            &hon_tmpl, 1_000, &lpn_job, &fx.ptq, &fx.iw.w, &fx.wtree, DigestMode::TurboShake256,
        )
        .expect("honest 1-pass mine wins");
        let hon_sig = sign_for(0xA1, lpn_submission(&TEST_CHAIN, j_high, &hon_mined.block, &hon_mined.y_denoised));
        let (receipt, settled) = pool
            .submit_and_settle_lpn(
                j_high, &pk_hon, &hon_sig, &hon_mined.block, u64::MAX, &settle_key, [&msgs[0], &msgs[1], &msgs[2]], hon_mined.y_denoised,
            )
            .unwrap();
        let expected_tip = 250 - base_fee;
        assert_eq!(receipt.base_fee_burned, base_fee);
        assert_eq!(receipt.tip_paid, expected_tip);
        assert_eq!(receipt.block_subsidy_paid, 50);
        assert!(receipt.cum_work > 0);
        assert_eq!(pool.balance(&id_hon), 50 + expected_tip + 50);
        assert!(pool.conservation_holds());

        let [c0, c1, c2] = corrs.try_into().ok().unwrap();
        let got = reconstruct([&c0.unmask(&settled).unwrap(), &c1.unmask(&settled).unwrap(), &c2.unmask(&settled).unwrap()]);
        for row in 0..fx.t_tok {
            for col in 0..fx.n {
                let mut want = 0i64;
                for kk in 0..fx.k {
                    want += x[row * fx.k + kk] as i64 * fx.iw.w[kk * fx.n + col] as i64;
                }
                assert_eq!(got[row * fx.n + col], want);
            }
        }
        assert_eq!(pool.expire_jobs(), 1);
        assert!(pool.conservation_holds());
    }

    #[test]
    fn ephemeral_miner_pk_grinding_blocked_and_committee_free_checkpoint_advances_chain() {
        let fx = LpnTestFixture::new(b"bounty-era-and-committee-free");
        let seeds = SeedSource::FixedForBenchmark(b"bounty-era-and-committee-free");
        let registry = WeightRegistry::commit(vec![fx.wtree.record.clone()]);
        let w_proof = registry.proof_for(&fx.wtree.record).unwrap();

        let asert = AsertParams::new(1_000, 4_000, 1, u64::MAX);
        let chain = ChainState::new(u64::MAX / 2, 0, asert);
        let pk_gen = miner_pk(0x11);
        let id_gen = miner_id(0x11);
        let pk_eph = miner_pk(0xE1);
        let id_eph = miner_id(0xE1);

        let mut pool = BountyPool::new(TEST_CHAIN, vec![worker(0x11)], chain, 50, 100, 40)
            .with_era_length(2)
            .with_primary_window(0)
            .with_weight_registry(&registry, &[fx.wtree.record.clone()]);

        let client = [0xC9; 32];
        pool.credit(client, 1_000);
        pool.credit(id_gen, 500);
        pool.credit(id_eph, 500);
        pool.deposit_bond(pk_gen, &pq_pk(0x11), 150).unwrap();
        // Attacker mints and bonds ephemeral pk_eph IN current era (era 1): active_since_era = 1!
        pool.deposit_bond(pk_eph, &pq_pk(0xE1), 150).unwrap();

        let (_, msgs, _, p_dig, lpn_job) = fx.make_job(&seeds, 5);
        let jid = pool.post_job(client, fx.kind(), 125, 10, p_dig).unwrap();

        // Ephemeral miner is REJECTED by era gate (`1 + 1 <= 1` false) on 1-pass (eta == 0) bounty submission!
        let eph_tmpl = pool.template_for_job(jid, id_eph).unwrap();
        let eph_mined = mine_block_lpn_cpu_one_pass(
            &eph_tmpl, 1_000, &lpn_job, &fx.ptq, &fx.iw.w, &fx.wtree, DigestMode::TurboShake256,
        )
        .unwrap();
        let sk = LpnSettleKey::generate(&fx.hint, &seeds);
        let eph_sig = sign_for(0xE1, lpn_submission(&TEST_CHAIN, jid, &eph_mined.block, &eph_mined.y_denoised));
        assert_eq!(
            pool.submit_and_settle_lpn(jid, &pk_eph, &eph_sig, &eph_mined.block, u64::MAX, &sk, [&msgs[0], &msgs[1], &msgs[2]], eph_mined.y_denoised).err(),
            Some(PoolError::WorkerNotActiveForEra { miner: id_eph, active_since_era: Some(1), current_era: 1 })
        );

        // Meanwhile, genesis worker advances consensus `cum_work` via 100% committee-free `accept_public_checkpoint`
        // WITHOUT any `LpnSettleKey` or custodian interaction at all!
        let gen_tmpl = pool.template_for_job(jid, id_gen).unwrap();
        let gen_mined = mine_block_lpn_cpu_one_pass(
            &gen_tmpl, 1_000, &lpn_job, &fx.ptq, &fx.iw.w, &fx.wtree, DigestMode::TurboShake256,
        )
        .unwrap();
        let kind = DpwtTicketKind::UsefulBounty { job_id: jid, payload_digest: p_dig, miner_pk: pk_gen };
        let payload = DpwtProofPayload::LpnM31 { block: gen_mined.block, dims: fx.dims, dm: DigestMode::TurboShake256 };
        let (pq_gen_pk, pq_gen_sk) = test_pq_key(0x11);
        let cp = sign_dpwt_checkpoint(&TEST_CHAIN, kind, payload, fx.wtree.record.clone(), w_proof, &test_key(0x11), &pq_gen_sk, &pq_gen_pk).unwrap();
        let verified = pool.accept_public_checkpoint(&registry.root(), 2_000, &cp).unwrap();
        assert_eq!(pool.chain.tip_height, Some(0));
        assert_eq!(pool.chain.cum_work, verified.work_delta);
        assert!(pool.chain.cum_work > 0);
    }

    #[test]
    fn tipped_user_job_dominates_idle_and_wash_mining_with_burn_capped_work() {
        let fx = LpnTestFixture::new(b"bounty-ev-dominance");
        let seeds = SeedSource::FixedForBenchmark(b"bounty-ev-dominance");
        let asert = AsertParams::new(1_000, 4_000, 1, u64::MAX);
        let pk = miner_pk(0xA2);
        let id = miner_id(0xA2);
        let base_chain = ChainState::new(u64::MAX / 2, 0, asert).with_burn_governor(BurnGovernor::new(16, 1 << 20, 5_000));
        let mut pool = BountyPool::new(TEST_CHAIN, vec![worker(0xA2)], base_chain, 100, 100, 40)
            .with_fee_config(60, 1, 10_000, 4)
            .with_idle_weight(1, 2);
        let full_work = target_work(pool.chain.required_target());
        let burn_rate = pool.chain.work_per_burned_unit();
        assert!(burn_rate > 0 && 60 * burn_rate < full_work - full_work / 2);

        let ev_real_zero_tip = pool.expected_miner_ev(MiningStrategy::RealUserJob { tip: 0 });
        let ev_real_tipped = pool.expected_miner_ev(MiningStrategy::RealUserJob { tip: 20 });
        let ev_idle = pool.expected_miner_ev(MiningStrategy::IdleAuditFallback);
        let ev_wash = pool.expected_miner_ev(MiningStrategy::SelfWashJob { base_fee: pool.base_fee });
        assert!(ev_real_tipped > ev_real_zero_tip);
        // Idle and bounty tickets verify at the same target, so only a tip makes serving a job pay more.
        assert_eq!(ev_real_zero_tip, ev_idle);
        assert!(ev_real_zero_tip > ev_wash);
        assert!(ev_idle > ev_wash);

        let client = [0xC2; 32];
        pool.credit(client, 1_000);
        pool.credit(id, 500);
        pool.deposit_bond(pk, &pq_pk(0xA2), 200).unwrap();
        let bal_before_real = pool.balance(&id);

        let (_, msgs, _, p_dig, lpn_job) = fx.make_job(&seeds, 1);
        let jid = pool.post_job_with_fee(client, fx.kind(), 60, 20, 10, p_dig).unwrap();
        let tmpl = pool.template_for_job(jid, id).unwrap();
        let mined = mine_block_lpn_cpu_one_pass(
            &tmpl, 1_000, &lpn_job, &fx.ptq, &fx.iw.w, &fx.wtree, DigestMode::TurboShake256,
        )
        .unwrap();
        let sk = LpnSettleKey::generate(&fx.hint, &seeds);
        let sig_real = sign_for(0xA2, lpn_submission(&TEST_CHAIN, jid, &mined.block, &mined.y_denoised));
        let (rec_real, _) = pool
            .submit_and_settle_lpn(jid, &pk, &sig_real, &mined.block, u64::MAX, &sk, [&msgs[0], &msgs[1], &msgs[2]], mined.y_denoised)
            .unwrap();
        assert_eq!(rec_real.base_fee_burned, 60);
        assert_eq!(rec_real.tip_paid, 20);
        assert_eq!(pool.balance(&id) - bal_before_real, 120);
        let useful_work_added = rec_real.cum_work;
        assert_eq!(useful_work_added, full_work / 2 + 60 * burn_rate, "the burned base_fee buys the bonus over gamma * W");

        let req_before_idle = pool.chain.required_target();
        pool.configure_idle_audit(fx.wtree.record.clone(), fx.dims, DigestMode::TurboShake256, lpn_job.root());

        let base_fee_before_idle = pool.base_fee;
        let idle_tmpl = pool.template_for_idle_audit(id).unwrap();
        let idle_mined = mine_block_lpn_cpu(
            &idle_tmpl, 2_000, &lpn_job, &fx.ptq, &fx.iw.w, &fx.wtree, DigestMode::TurboShake256,
        );
        let sig_idle = sign_for(0xA2, lpn_submission(&TEST_CHAIN, 0, &idle_mined.block, &[]));
        let rec_idle = pool
            .submit_idle_audit_block_lpn(&pk, &sig_idle, &idle_mined.block, u64::MAX, &fx.dims, DigestMode::TurboShake256, &fx.wtree.record)
            .unwrap();
        let idle_work_added = rec_idle.cum_work - useful_work_added;
        assert_eq!(idle_work_added, target_work(req_before_idle) / 2, "an idle audit block earns gamma * W");
        assert!(rec_idle.next_base_fee < base_fee_before_idle);
        assert_eq!(pool.idle_blocks_count, 1);
        assert!(pool.conservation_holds());
    }

    #[test]
    fn hrw_assigns_disjoint_jobs_across_miners_with_failover() {
        let fx = LpnTestFixture::new(b"bounty-hrw-failover");
        let seeds = SeedSource::FixedForBenchmark(b"bounty-hrw-failover");
        let asert = AsertParams::new(1_000, 4_000, 1, u64::MAX);
        let chain = ChainState::new(u64::MAX / 2, 0, asert);
        let seeds_m = [0x11u8, 0x22, 0x33, 0x44];
        let pks: Vec<[u8; PUBLIC_KEY_LEN]> = seeds_m.iter().map(|&s| miner_pk(s)).collect();
        let mut ids: Vec<Digest> = seeds_m.iter().map(|&s| miner_id(s)).collect();
        ids.sort();
        let genesis: Vec<([u8; PUBLIC_KEY_LEN], Vec<u8>)> = seeds_m.iter().map(|&s| worker(s)).collect();
        let mut pool = BountyPool::new(TEST_CHAIN, genesis.clone(), chain, 50, 100, 40)
            .with_primary_window(3)
            .with_fee_config(10, 1, 10_000, 4);

        let client = [0xC3; 32];
        pool.credit(client, 100_000);
        for (&s, &pk) in seeds_m.iter().zip(&pks) {
            pool.credit(miner_id(s), 500);
            pool.deposit_bond(pk, &pq_pk(s), 150).unwrap();
        }
        assert_eq!(pool.active_bonded_miners(), ids);

        let mut seen_primaries = BTreeSet::new();
        for i in 0..24u64 {
            let jid = pool.post_job_with_fee(client, fx.kind(), 10, 100 + i, 50, [i as u8; 32]).unwrap();
            seen_primaries.insert(pool.primary_miner_for_job(pool.job(jid).unwrap()).unwrap());
        }
        assert_eq!(seen_primaries.len(), 4);
        let selected: BTreeSet<u64> = ids.iter().map(|m| pool.select_job_for_miner(m).unwrap().job_id).collect();
        assert_eq!(selected.len(), 4);

        // Failover check on isolated pool
        let mut pool2 = BountyPool::new(TEST_CHAIN, genesis, ChainState::new(u64::MAX / 2, 0, asert), 50, 100, 40)
            .with_primary_window(2)
            .with_fee_config(10, 1, 10_000, 4);
        pool2.credit(client, 10_000);
        for (&s, &pk) in seeds_m.iter().zip(&pks) {
            pool2.credit(miner_id(s), 500);
            pool2.deposit_bond(pk, &pq_pk(s), 150).unwrap();
        }
        let (_, msgs, _, p_dig, lpn_job) = fx.make_job(&seeds, 3);
        let jid = pool2.post_job_with_fee(client, fx.kind(), 10, 200, 20, p_dig).unwrap();
        let job = pool2.job(jid).unwrap().clone();
        let ranked = hrw_rank_miners(&job.epoch_beacon, jid, &ids);
        let primary = ranked[0];
        let backup = ranked[1];
        let seed_of = |id: Digest| *seeds_m.iter().find(|&&s| miner_id(s) == id).unwrap();
        let s_pri = seed_of(primary);
        let s_bak = seed_of(backup);

        assert_eq!(pool2.select_job_for_miner(&primary).map(|j| j.job_id), Some(jid));
        assert!(pool2.select_job_for_miner(&backup).is_none());

        // Advance 2 idle blocks -> failover opens to backup at 1.0x target, 100% tip!
        pool2.configure_idle_audit(fx.wtree.record.clone(), fx.dims, DigestMode::TurboShake256, lpn_job.root());
        for t in [1_000u64, 2_000u64] {
            let it = pool2.template_for_idle_audit(primary).unwrap();
            let im = mine_block_lpn_cpu(&it, t, &lpn_job, &fx.ptq, &fx.iw.w, &fx.wtree, DigestMode::TurboShake256);
            let isig = sign_for(s_pri, lpn_submission(&TEST_CHAIN, 0, &im.block, &[]));
            pool2.submit_idle_audit_block_lpn(&miner_pk(s_pri), &isig, &im.block, u64::MAX, &fx.dims, DigestMode::TurboShake256, &fx.wtree.record).unwrap();
        }
        assert_eq!(pool2.select_job_for_miner(&backup).map(|j| j.job_id), Some(jid));
        let bt = pool2.template_for_job(jid, backup).unwrap();
        let bm = mine_block_lpn_cpu_one_pass(&bt, 3_000, &lpn_job, &fx.ptq, &fx.iw.w, &fx.wtree, DigestMode::TurboShake256).unwrap();
        let sk_b = LpnSettleKey::generate(&fx.hint, &seeds);
        let bsig = sign_for(s_bak, lpn_submission(&TEST_CHAIN, jid, &bm.block, &bm.y_denoised));
        let (rec, _) = pool2
            .submit_and_settle_lpn(jid, &miner_pk(s_bak), &bsig, &bm.block, u64::MAX, &sk_b, [&msgs[0], &msgs[1], &msgs[2]], bm.y_denoised)
            .unwrap();
        assert_eq!(rec.miner, backup);
        assert_eq!(rec.tip_paid, 200);
        assert!(pool2.conservation_holds());
    }
}
