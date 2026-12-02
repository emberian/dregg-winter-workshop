// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Encrypted Inference Bounty Escrow Pool (`BountyPool`) coupled to live Dark-PoUW chain consensus.
//!
//! Clients/custodians post encrypted `PTQ1_0` inference jobs (either 5-plane Matrix-LWE `Q5` or
//! 1-plane exact `M31` `LPN-PoUW`) with an EIP-1559 burned `base_fee`, a miner `tip`, and an expiry height.
//!
//! Work distribution & incentive design:
//! 1. **1-Pass `(job_id, miner_pk)` Deterministic Seed (`eta == 0`)**: Each bounty job derives its
//!    template `tx_root` from [`derive_job_miner_sigma`] and enforces `block.eta == 0`. Every miner gets
//!    at most one deterministic pass per `(height, job_id, miner_pk)` and must pull the next open job to
//!    earn additional PoW tickets.
//! 2. **HRW Rendezvous Sharding + Automatic Failover**: Open jobs are sharded disjointly across active
//!    bonded miners using Highest-Random-Weight hashing ([`hrw_rank_miners`]) keyed by the chain's
//!    `epoch_beacon` captured at `job.posted_height`. During `primary_window_blocks`, only the rank-1
//!    primary miner may settle the job (1.0x target, 100% of `tip`); after `primary_window_blocks`,
//!    automatic failover opens the job to rank-2+ bonded miners (1.0x target, 100% of `tip`).
//! 3. **EIP-1559 Burned `base_fee` + Discounted Idle Audit Fallback**: On every settled bounty block,
//!    100% of `job.base_fee` is permanently burned and the miner receives `job.tip + block_subsidy`.
//!    When no user jobs are open, miners may submit an idle audit block via [`BountyPool::submit_idle_audit_block_lpn`]
//!    at a discounted `idle_required_target()` (`idle_weight_num / idle_weight_den = 1 / 2`, i.e., 2x harder)
//!    for `block_subsidy` only (0 tip, 0 burn), stepping `base_fee` downward.
//! 4. **Pre-Decrypt Dual-Gate Settlement & Slashing**: Escrow pays out **only** when **both** consensus
//!    block verification (`verify_ptq1_block` / `verify_lpn_block`) AND pre-decrypt settlement
//!    (`settle_q5_lift` / `LpnSettleKey::settle`) pass. Any invalid proof or forged GEMM output is rejected
//!    before decryption, slashes the submitting miner's bond, leaves escrow unspent, and leaves the chain
//!    tip untouched.

use crate::bonsai_ternary_pouw::{settle_q5_lift, IntWeight};
pub use crate::chain::derive_job_miner_sigma;
use crate::chain::{
    lpn_block_hash, ptq1_block_hash, verify_lpn_block, verify_ptq1_block, BlockTemplate, ChainState, LpnBlock,
    Ptq1Block,
};
use crate::field::Prime;
use crate::lpn_mask::{LpnReject, LpnSettleKey, MaskedMsg, SettledLpn};
use crate::pouw::{DigestMode, Dims};
use crate::proof_freivalds::Settled;
use crate::weight_binding::RegisteredPtq1Weight;
use crate::xof::{ds, Digest, Ts};
use std::collections::HashMap;

pub const DEFAULT_PRIMARY_WINDOW_BLOCKS: u64 = 4;
pub const DEFAULT_BASE_FEE: u64 = 25;
pub const DEFAULT_MIN_BASE_FEE: u64 = 1;
pub const DEFAULT_MAX_BASE_FEE: u64 = 1_000_000_000;
pub const DEFAULT_TARGET_OPEN_JOBS: usize = 4;
pub const DEFAULT_IDLE_WEIGHT_NUM: u64 = 1;
pub const DEFAULT_IDLE_WEIGHT_DEN: u64 = 2;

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
            BountyKind::Mlwe5Ptq1 { dims, primes, .. } => {
                (primes.len() as u64)
                    .saturating_mul(dims.m as u64)
                    .saturating_mul(dims.k as u64)
                    .saturating_mul(dims.n as u64)
            }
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
    InsufficientBalance { account: Digest, need: u64, have: u64 },
    InsufficientBond { miner: Digest, need: u64, have: u64 },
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
    for node in path { h.absorb(node); }
}

fn absorb_opening(h: &mut Ts, opening: &crate::weight_binding::Ptq1WeightOpening) {
    h.absorb_u64(opening.blocks.len() as u64).absorb(&opening.blocks);
    h.absorb_u64(opening.q.len() as u64);
    for scale in &opening.q { h.absorb(&scale.to_le_bytes()); }
    absorb_path(h, &opening.path);
}

fn submission(chain: &Digest, job: u64, block: Digest, output: Digest) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"dark-pouw/bounty-submission/v1").absorb(chain).absorb_u64(job)
        .absorb(&block).absorb(&output);
    h.digest()
}

pub fn mlwe_submission(chain: &Digest, job: u64, block: &Ptq1Block, y: &[i64], z: &[i32]) -> Digest {
    let p = &block.proof;
    // The consensus hash omits opening witnesses. Bind them before attributing a bad proof.
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"mlwe5/output-and-witness/v1").absorb_u32(p.t as u32);
    for strip in [&p.a_strip, &p.b_strip] {
        h.absorb_u64(strip.len() as u64).absorb(strip);
    }
    absorb_path(&mut h, &p.a_path);
    absorb_path(&mut h, &p.b_path);
    absorb_opening(&mut h, &block.opening);
    h.absorb_u64(y.len() as u64);
    for v in y { h.absorb(&v.to_le_bytes()); }
    h.absorb_u64(z.len() as u64);
    for v in z { h.absorb(&v.to_le_bytes()); }
    submission(chain, job, ptq1_block_hash(block), h.digest())
}

pub fn lpn_submission(chain: &Digest, job: u64, block: &LpnBlock, y: &[u32]) -> Digest {
    let p = &block.proof;
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"lpn/output-and-witness/v1").absorb_u64(p.a_strip.len() as u64);
    for v in &p.a_strip { h.absorb_u32(*v); }
    absorb_path(&mut h, &p.a_path);
    absorb_opening(&mut h, &p.w_opening);
    h.absorb_u64(y.len() as u64);
    for v in y { h.absorb_u32(*v); }
    submission(chain, job, lpn_block_hash(block), h.digest())
}

fn authenticate(miner: Digest, digest: Digest, signature: &[u8; 64]) -> Result<(), PoolError> {
    let pk = ed25519_dalek::VerifyingKey::from_bytes(&miner).map_err(|_| PoolError::InvalidSignature)?;
    pk.verify_strict(&digest, &ed25519_dalek::Signature::from_bytes(signature))
        .map_err(|_| PoolError::InvalidSignature)
}

/// Highest-Random-Weight (HRW) rendezvous score over `b"dark-pouw/hrw/v1" || epoch_beacon || job_id_le || miner_pk`.
pub fn hrw_score(epoch_beacon: &Digest, job_id: u64, miner_pk: &Digest) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"dark-pouw/hrw/v1")
        .absorb(epoch_beacon)
        .absorb(&job_id.to_le_bytes())
        .absorb(miner_pk);
    h.digest()
}

/// Rank candidate miners for `(epoch_beacon, job_id)` in descending [`hrw_score`] order
/// with deterministic tie-breaking by ascending `miner_pk` (duplicates removed).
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
    /// Mining an idle audit fallback block at `idle_required_target()` (earns `block_subsidy`, 0 tip, 0 burn).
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
}

/// Bounty escrow pool + live ASERT chain state + HRW sharding + EIP-1559 fee burn + bond slashing ledger.
pub struct BountyPool {
    chain_id: Digest,
    epoch_miners: Vec<Digest>,
    penalized: std::collections::HashSet<Digest>,
    pub chain: ChainState,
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
    /// Numerator of idle audit block difficulty target weight (`idle_weight_num / idle_weight_den`, default `1 / 2`).
    pub idle_weight_num: u64,
    /// Denominator of idle audit block difficulty target weight (default `2`).
    pub idle_weight_den: u64,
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
    pub fn new(chain_id: Digest, genesis_miners: Vec<Digest>, chain: ChainState, block_subsidy: u64, min_miner_bond: u64, slash_amount: u64) -> Self {
        assert!(slash_amount <= min_miner_bond, "slash_amount must not exceed min_miner_bond");
        Self {
            chain_id,
            epoch_miners: genesis_miners,
            penalized: Default::default(),
            chain,
            block_subsidy,
            min_miner_bond,
            slash_amount,
            primary_window_blocks: DEFAULT_PRIMARY_WINDOW_BLOCKS,
            base_fee: DEFAULT_BASE_FEE,
            min_base_fee: DEFAULT_MIN_BASE_FEE,
            max_base_fee: DEFAULT_MAX_BASE_FEE,
            target_open_jobs: DEFAULT_TARGET_OPEN_JOBS,
            burned_base_fees: 0,
            idle_weight_num: DEFAULT_IDLE_WEIGHT_NUM,
            idle_weight_den: DEFAULT_IDLE_WEIGHT_DEN,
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

    /// Configure the discounted idle audit target ratio `num / den` (`1 <= num <= den`).
    pub fn with_idle_weight(mut self, num: u64, den: u64) -> Self {
        assert!(num >= 1 && num <= den, "idle weight must satisfy 1 <= num <= den");
        self.idle_weight_num = num;
        self.idle_weight_den = den;
        self
    }

    /// Mint genesis balance to an account (client or miner).
    pub fn credit(&mut self, account: Digest, amount: u64) {
        *self.balances.entry(account).or_insert(0) += amount;
        self.initial_supply += amount;
    }

    /// Lock `amount` from `miner`'s spendable balance into their slashable bond.
    pub fn deposit_bond(&mut self, miner: Digest, amount: u64) -> Result<(), PoolError> {
        let bal = self.balances.get(&miner).copied().unwrap_or(0);
        if bal < amount {
            return Err(PoolError::InsufficientBalance { account: miner, need: amount, have: bal });
        }
        *self.balances.entry(miner).or_insert(0) -= amount;
        *self.bonds.entry(miner).or_insert(0) += amount;
        Ok(())
    }

    pub fn balance(&self, account: &Digest) -> u64 {
        self.balances.get(account).copied().unwrap_or(0)
    }

    pub fn bond(&self, miner: &Digest) -> u64 {
        self.bonds.get(miner).copied().unwrap_or(0)
    }

    /// Deterministically sorted list of currently active bonded miners (`bond >= min_miner_bond`).
    pub fn active_bonded_miners(&self) -> Vec<Digest> {
        let mut miners: Vec<Digest> = self
            .bonds
            .iter()
            .filter_map(|(&m, &b)| (b >= self.min_miner_bond).then_some(m))
            .collect();
        miners.sort_unstable();
        miners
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

    /// Discounted difficulty target for idle audit fallback blocks (`required_target * idle_weight_num / idle_weight_den`).
    pub fn idle_required_target(&self) -> u64 {
        ((self.chain.required_target() as u128 * self.idle_weight_num as u128)
            / self.idle_weight_den.max(1) as u128)
            .max(1) as u64
    }

    /// Exact integer expected miner payoff per ticket draw (scaled by `u64::MAX`) for comparing
    /// real user bounty jobs, self-posted wash jobs, and discounted idle audit fallback blocks
    /// on identical hardware without floating-point rounding.
    pub fn expected_miner_ev(&self, strategy: MiningStrategy) -> i128 {
        let req_target = self.chain.required_target() as i128;
        let subsidy = self.block_subsidy as i128;
        match strategy {
            MiningStrategy::RealUserJob { tip } => req_target * (subsidy + tip as i128),
            MiningStrategy::SelfWashJob { base_fee } => req_target * (subsidy - base_fee as i128),
            MiningStrategy::IdleAuditFallback => (self.idle_required_target() as i128) * subsidy,
        }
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
        let (weight, dims, t_tok) = match &kind {
            BountyKind::Mlwe5Ptq1 { weight, dims, t_tok, primes, .. } => {
                if *primes != crate::bonsai_ternary_pouw::primes5() { return Err(PoolError::KindMismatch); }
                (weight, dims, *t_tok)
            }
            BountyKind::LpnM31Ptq1 { weight, dims, t_tok, .. } => (weight, dims, *t_tok),
        };
        if dims.r != 128 || dims.k == 0 || dims.n == 0 || dims.k % 128 != 0 || dims.n % 128 != 0
            || (weight.k, weight.n) != (dims.k, dims.n) || t_tok == 0
            || t_tok.checked_next_multiple_of(crate::pouw::SUB_R) != Some(dims.m)
            || dims.m.checked_mul(dims.k).is_none() || dims.k.checked_mul(dims.n).is_none() || dims.m.checked_mul(dims.n).is_none()
        { return Err(PoolError::KindMismatch); }
        if base_fee < self.base_fee {
            return Err(PoolError::InsufficientBaseFee { need: self.base_fee, have: base_fee });
        }
        let reward = base_fee
            .checked_add(tip)
            .ok_or_else(|| PoolError::InsufficientBalance { account: client, need: u64::MAX, have: self.balance(&client) })?;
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

    /// Select the `Open`, non-expired job with the highest `tip / mining_macs` ratio
    /// (exact cross-multiplied integer comparison, deterministic tie-break by smallest `job_id`).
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

    /// Select the highest `tip / mining_macs` open, non-expired job eligible for `miner` under HRW
    /// rendezvous sharding:
    /// - During a job's primary window (`current_height < job.posted_height + primary_window_blocks`),
    ///   only the HRW rank-1 primary miner (ranked against `job.epoch_beacon`) is eligible (1.0x target, 100% of `tip`).
    /// - Once `current_height >= job.posted_height + primary_window_blocks`, automatic failover opens the
    ///   job to all active bonded miners (rank 1 and rank 2+, 1.0x target, 100% of `tip`).
    /// - Deterministic tie-break by smallest `job_id`.
    pub fn select_job_for_miner(&self, miner: &Digest) -> Option<&BountyJob> {
        let h = self.chain.next_height();
        if self.check_bond(*miner).is_err() {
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

    /// Build the canonical 1-pass (`eta == 0`) `BlockTemplate` for mining `job_id` as `miner`,
    /// committing `(prev_hash, height, target, job_id, payload_digest, miner_pk)` via [`derive_job_miner_sigma`].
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
        Ok(BlockTemplate { target: self.idle_required_target(), ..self.chain.next_template(miner, h.digest()) })
    }

    fn check_bond(&self, miner: Digest) -> Result<(), PoolError> {
        let have = self.bond(&miner);
        if have < self.min_miner_bond {
            return Err(PoolError::InsufficientBond { miner, need: self.min_miner_bond, have });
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
        if !self.penalized.insert(evidence) { return 0; }
        let bond = self.bonds.entry(miner).or_insert(0);
        let penalty = (*bond).min(self.slash_amount);
        *bond -= penalty;
        self.slashed_burn += penalty;
        self.slash_events += 1;
        penalty
    }

    fn open_job_count_at(&self, height: u64) -> usize {
        self.jobs
            .iter()
            .filter(|j| j.status == JobStatus::Open && j.expiry_height > height)
            .count()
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
    /// Enforces HRW primary-window exclusivity, 1-pass `eta == 0`, `(job_id, miner_pk)` seed binding,
    /// `verify_ptq1_block`, and `settle_q5_lift`. Burns 100% of `job.base_fee`, pays `job.tip + block_subsidy`,
    /// and returns `Settled<Vec<i64>>` only when all checks pass; invalid proofs/forged outputs slash the bond.
    #[allow(clippy::too_many_arguments)]
    pub fn submit_and_settle_mlwe5(
        &mut self,
        job_id: u64,
        signature: &[u8; 64],
        block: &Ptq1Block,
        b_c: &[i64],
        w: &IntWeight,
        y5: &[i64],
        z: &[i32],
    ) -> Result<(PayoutReceipt, Settled<Vec<i64>>), PoolError> {
        let miner = block.template.coinbase;
        let evidence = mlwe_submission(&self.chain_id, job_id, block, y5, z);
        authenticate(miner, evidence, signature)?;
        if block.template.prev_hash != self.chain.tip_hash || block.template.height != self.chain.next_height() {
            return Err(PoolError::TxRootMismatch);
        }
        self.check_bond(miner)?;
        if !self.chain.timestamp_valid(block.timestamp_ms) {
            return Err(PoolError::InvalidTimestamp { prev: self.chain.tip_time_ms, got: block.timestamp_ms });
        }
        let next_h = self.chain.next_height();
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
        let ptq_root = || -> Option<Digest> {
            if w.k != dims.k || w.n != dims.n || dims.k.checked_mul(dims.n) != Some(w.w.len()) { return None; }
            let ptq = crate::vulkan_miner::Ptq1Weight::from_int_weight(&w.w, w.k, w.n).ok()?;
            Some(crate::weight_binding::Ptq1WeightTree::try_commit(&ptq).ok()?.record.root)
        };
        if block.root != self.jobs[idx].payload_digest || t_tok.checked_mul(dims.k) != Some(b_c.len())
            || b_c.iter().any(|v| v.unsigned_abs() > crate::bonsai_ternary_pouw::H5)
            || ptq_root() != Some(weight_rec.root)
        { return Err(PoolError::TxRootMismatch); }
        let mut planes = Vec::with_capacity(primes.len());
        for f in &primes {
            let mut plane = vec![0; dims.m * dims.k];
            for (v, &x) in plane.iter_mut().zip(b_c) { *v = f.from_i64(x) as u8; }
            planes.push(plane);
        }
        let committed = crate::pouw::Job::commit(dims, primes.clone(), planes, w.residue_planes(&primes));
        if committed.root() != block.root { return Err(PoolError::TxRootMismatch); }
        // Gate 1: Full PTQ1_0 block consensus verification (parent, height, ASERT target, root, full/off-diag/Kronecker rank).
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
        // Gate 2: Pre-decrypt integer GEMM lift settlement (`B_c * W = Y5 + Q5 * Z` over p61 and M61).
        let Some(settled) = settle_q5_lift(b_c, w, y5, z, t_tok, &block.root) else {
            let slashed = self.slash_miner(miner, evidence);
            return Err(PoolError::SettlementRejected {
                slashed,
                detail: "Q5 lift Freivalds settlement rejected forged output before decryption".into(),
            });
        };
        // Both gates passed: burn base_fee, release tip + block_subsidy, advance ASERT tip, adjust base_fee.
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
        self.epoch_miners = self.active_bonded_miners();
        self.penalized.clear();
        self.chain.apply_verified_tip(bhash, next_h, block.timestamp_ms);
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
            },
            settled,
        ))
    }

    /// Submit a mined single-plane exact `LPN-PoUW` block together with the denoised `Y` and the three
    /// custodians' pair-coheld probe partials. Enforces HRW primary-window exclusivity, 1-pass `eta == 0`,
    /// `(job_id, miner_pk)` seed binding, `verify_lpn_block`, and `settle_key.settle`. Burns 100% of
    /// `job.base_fee`, pays `job.tip + block_subsidy`, and slashes on invalid block or forged output.
    pub fn submit_and_settle_lpn(
        &mut self,
        job_id: u64,
        signature: &[u8; 64],
        block: &LpnBlock,
        settle_key: &LpnSettleKey,
        msgs: [&MaskedMsg; 3],
        y: Vec<u32>,
    ) -> Result<(PayoutReceipt, SettledLpn), PoolError> {
        let miner = block.template.coinbase;
        let evidence = lpn_submission(&self.chain_id, job_id, block, &y);
        authenticate(miner, evidence, signature)?;
        if block.template.prev_hash != self.chain.tip_hash || block.template.height != self.chain.next_height() {
            return Err(PoolError::TxRootMismatch);
        }
        self.check_bond(miner)?;
        if !self.chain.timestamp_valid(block.timestamp_ms) {
            return Err(PoolError::InvalidTimestamp { prev: self.chain.tip_time_ms, got: block.timestamp_ms });
        }
        let next_h = self.chain.next_height();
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
        if block.proof.a_root != self.jobs[idx].payload_digest
            || (settle_key.k, settle_key.n) != (dims.k, dims.n)
            || settle_key.registered_weight_root() != Some(weight_rec.root)
        { return Err(PoolError::TxRootMismatch); }
        let committed = crate::lpn_pouw::LpnJob::commit_from_msgs(msgs, t_tok, &weight_rec)
            .map_err(|_| PoolError::TxRootMismatch)?;
        if committed.dims != dims || committed.root() != block.root { return Err(PoolError::TxRootMismatch); }
        // Gate 1: Full LPN-PoUW block consensus verification (parent, height, ASERT target, a_root, PTQ1_0 root, GF(M31) admissibility).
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
        // Gate 2: Pair-coheld 3-custodian LPN settlement BEFORE Custodian 0 sees masked Y.
        let [a, b, c] = msgs.map(|m| settle_key.partial(m).map_err(|_| PoolError::TxRootMismatch));
        let settled = match settle_key.settle([&a?, &b?, &c?], y, t_tok) {
            Ok(s) => s,
            Err(LpnReject::Retired) => return Err(PoolError::SettlementRejected { slashed: 0, detail: "settlement key retired".into() }),
            Err(e) => {
                let slashed = self.slash_miner(miner, evidence);
                return Err(PoolError::SettlementRejected {
                    slashed,
                    detail: format!("pair-coheld LPN settlement rejected: {:?}", e as LpnReject),
                });
            }
        };
        // Both gates passed: burn base_fee, release tip + block_subsidy, advance ASERT tip, adjust base_fee.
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
        self.epoch_miners = self.active_bonded_miners();
        self.penalized.clear();
        self.chain.apply_verified_tip(bhash, next_h, block.timestamp_ms);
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
            },
            settled,
        ))
    }

    /// Submit a discounted idle audit fallback `LPN-PoUW` block when no user job is being settled.
    /// Verifies `verify_lpn_block` against `self.idle_required_target()` (2x harder under default `1 / 2` weight),
    /// pays `block_subsidy` only (0 tip, 0 burn), advances the chain tip, and adjusts `base_fee` downward.
    pub fn submit_idle_audit_block_lpn(
        &mut self,
        signature: &[u8; 64],
        block: &LpnBlock,
        dims: &Dims,
        dm: DigestMode,
        weight_rec: &RegisteredPtq1Weight,
    ) -> Result<PayoutReceipt, PoolError> {
        let miner = block.template.coinbase;
        let evidence = lpn_submission(&self.chain_id, 0, block, &[]);
        authenticate(miner, evidence, signature)?;
        if block.template.prev_hash != self.chain.tip_hash || block.template.height != self.chain.next_height() {
            return Err(PoolError::TxRootMismatch);
        }
        self.check_bond(miner)?;
        if !self.chain.timestamp_valid(block.timestamp_ms) {
            return Err(PoolError::InvalidTimestamp { prev: self.chain.tip_time_ms, got: block.timestamp_ms });
        }
        let next_h = self.chain.next_height();
        let idle_target = self.idle_required_target();
        let configured = self.idle_audit.as_ref().is_some_and(|(w, d, mode, root)|
            w == weight_rec && d == dims && *mode == dm && *root == block.root);
        if !configured { return Err(PoolError::TxRootMismatch); }
        if self.template_for_idle_audit(miner)? != block.template || !verify_lpn_block(
            &self.chain.tip_hash,
            self.chain.tip_height,
            idle_target,
            block,
            dims,
            dm,
            weight_rec,
        ) {
            let slashed = self.slash_miner(miner, evidence);
            return Err(PoolError::InvalidBlock { slashed });
        }
        let bhash = lpn_block_hash(block);
        self.minted_subsidy += self.block_subsidy;
        *self.balances.entry(miner).or_insert(0) += self.block_subsidy;
        self.epoch_miners = self.active_bonded_miners();
        self.penalized.clear();
        self.chain.apply_verified_tip(bhash, next_h, block.timestamp_ms);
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
        })
    }
}

#[cfg(test)]
mod tests {
    use ed25519_dalek::{Signer, SigningKey};

    const TEST_CHAIN: Digest = [37; 32];
    fn test_key(seed: u8) -> SigningKey { SigningKey::from_bytes(&[seed; 32]) }
    fn miner_pk(seed: u8) -> Digest { test_key(seed).verifying_key().to_bytes() }
    fn sign_fixture(miner: Digest, message: Digest) -> [u8; 64] {
        let key = [2, 0xA1, 0xBA, 0xA2, 0xD1, 0x11, 0x22, 0x33, 0x44, 0xA4, 0xB4]
            .into_iter().map(test_key).find(|k| k.verifying_key().to_bytes() == miner).unwrap();
        key.sign(&message).to_bytes()
    }

    use super::*;
    use crate::bonsai_ternary_pouw::IntWeight;
    use crate::chain::{mine_block_lpn_cpu, mine_block_lpn_cpu_one_pass, AsertParams};
    use crate::lpn_mask::{
        reconstruct, share_input, LpnCorrection, LpnCustodian, LpnParams, LpnPublic, LpnSettleKey, LpnWeightHint,
        MaskedMsg,
    };
    use crate::lpn_pouw::{add31, LpnJob};
    use crate::vulkan_miner::{Ptq1Weight, TILE};
    use crate::weight_binding::Ptq1WeightTree;
    use crate::xof::SeedSource;
    use std::collections::BTreeSet;
    use std::sync::Arc;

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
        let mut pool = BountyPool::new(TEST_CHAIN, Vec::new(), chain, 20, 10, 1);
        let miner = miner_pk(2);
        pool.credit(miner, 40);
        pool.deposit_bond(miner, 40).unwrap();
        let mode = DigestMode::TurboShake256;
        pool.configure_idle_audit(fx.wtree.record.clone(), fx.dims, mode, job.root());
        let template = pool.template_for_idle_audit(miner).unwrap();
        let mut block = mine_block_lpn_cpu(&template, 100, &job, &fx.ptq, &fx.iw.w, &fx.wtree, mode).block;
        let signed = sign_fixture(miner, lpn_submission(&TEST_CHAIN, 0, &block, &[]));
        for bad_signature in [[0; 64], sign_fixture(miner, lpn_submission(&[19; 32], 0, &block, &[]))] {
            assert_eq!(pool.submit_idle_audit_block_lpn(&bad_signature, &block, &fx.dims, mode, &fx.wtree.record),
                Err(PoolError::InvalidSignature));
        }
        block.proof.a_strip[0] ^= 1;
        assert_eq!(pool.submit_idle_audit_block_lpn(&signed, &block, &fx.dims, mode, &fx.wtree.record),
            Err(PoolError::InvalidSignature));
        assert_eq!(pool.bond(&miner), 40);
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
        let mut pool = BountyPool::new(TEST_CHAIN, Vec::new(), chain, 20, 10, 1).with_primary_window(0);
        let (client, miner) = ([1; 32], miner_pk(2));
        pool.credit(client, 100);
        pool.credit(miner, 100);
        pool.deposit_bond(miner, 50).unwrap();
        let kind = BountyKind::Mlwe5Ptq1 { weight: tree.record.clone(), dims, primes, t_tok: 1, dm: DigestMode::TurboShake256 };
        let id = pool.post_job(client, kind, 60, 10, job.root()).unwrap();
        let template = pool.template_for_job(id, miner).unwrap();
        let proof = crate::proof_freivalds::prove_winning_tile(&job, &template.header(0, job.root()), 0, 0, 0, 0, 0, 0);
        let block = Ptq1Block { template, timestamp_ms: 100, eta: 0, root: job.root(), opening: tree.open(&proof), proof };
        let (b, y, z) = (vec![0; dims.k], vec![0; dims.n], vec![0; dims.n]);
        let mut different = b.clone();
        different[0] = 1;
        assert!(matches!(pool.submit_and_settle_mlwe5(id, &sign_fixture(block.template.coinbase, mlwe_submission(&TEST_CHAIN, id, &block, &y, &z)), &block, &different, &w, &y, &z), Err(PoolError::TxRootMismatch)));
        let (other_w, _, _) = test_weight(128, 128, 89);
        assert!(matches!(pool.submit_and_settle_mlwe5(id, &sign_fixture(block.template.coinbase, mlwe_submission(&TEST_CHAIN, id, &block, &y, &z)), &block, &b, &other_w, &y, &z), Err(PoolError::TxRootMismatch)));
        assert_eq!(pool.chain.tip_height, None);
        assert_eq!(pool.job(id).unwrap().status, JobStatus::Open);
        pool.submit_and_settle_mlwe5(id, &sign_fixture(block.template.coinbase, mlwe_submission(&TEST_CHAIN, id, &block, &y, &z)), &block, &b, &w, &y, &z).unwrap();
        assert_eq!(pool.chain.tip_height, Some(0));
    }

    #[test]
    fn settlement_binds_registered_operands_and_idle_template_before_paying() {
        let seeds = SeedSource::FixedForBenchmark(b"operand-binding");
        let fx = LpnTestFixture::new(b"operand-binding");
        let chain = ChainState::new(u64::MAX, 0, AsertParams::new(100, 1000, 1, u64::MAX));
        let mut pool = BountyPool::new(TEST_CHAIN, Vec::new(), chain, 20, 10, 1).with_primary_window(0);
        let (client, miner) = ([1; 32], miner_pk(2));
        pool.credit(client, 100);
        pool.credit(miner, 100);
        pool.deposit_bond(miner, 50).unwrap();
        let (_, msgs, _, digest, job) = fx.make_job(&seeds, 0);
        let (_, other, _, _, _) = fx.make_job(&seeds, 1);
        let id = pool.post_job(client, fx.kind(), 60, 10, digest).unwrap();
        let template = pool.template_for_job(id, miner).unwrap();
        let mined = mine_block_lpn_cpu_one_pass(&template, 100, &job, &fx.ptq, &fx.iw.w, &fx.wtree, DigestMode::TurboShake256).unwrap();
        let settle_key = LpnSettleKey::generate(&fx.hint, &seeds);
        let submit = |pool: &mut BountyPool, block: &LpnBlock, input: &[crate::lpn_mask::MaskedMsg]| {
            pool.submit_and_settle_lpn(id, &sign_fixture(block.template.coinbase, lpn_submission(&TEST_CHAIN, id, block, &mined.y_denoised)), block, &settle_key, [&input[0], &input[1], &input[2]], mined.y_denoised.clone())
        };
        assert!(matches!(submit(&mut pool, &mined.block, &other), Err(PoolError::TxRootMismatch)));
        let mut mismatch = mined.block.clone();
        mismatch.root[0] ^= 1;
        assert!(matches!(submit(&mut pool, &mismatch, &msgs), Err(PoolError::TxRootMismatch)));
        let mut late = mined.block.clone();
        late.timestamp_ms = 601;
        assert!(matches!(submit(&mut pool, &late, &msgs), Err(PoolError::InvalidTimestamp { .. })));
        assert_eq!(pool.template_for_job(id, miner).unwrap(), template);
        assert_eq!(pool.balance(&miner), 50);
        assert_eq!(pool.job(id).unwrap().status, JobStatus::Open);
        assert_eq!(pool.chain.tip_height, None);

        let mode = DigestMode::TurboShake256;
        pool.configure_idle_audit(fx.wtree.record.clone(), fx.dims, mode, job.root());
        let good = pool.template_for_idle_audit(miner).unwrap();
        let idle = mine_block_lpn_cpu(&good, 100, &job, &fx.ptq, &fx.iw.w, &fx.wtree, mode).block;
        let mut wrong = fx.wtree.record.clone();
        wrong.root[0] ^= 1;
        assert!(matches!(pool.submit_idle_audit_block_lpn(&sign_fixture(idle.template.coinbase, lpn_submission(&TEST_CHAIN, 0, &idle, &[])), &idle, &fx.dims, mode, &wrong), Err(PoolError::TxRootMismatch)));
        let mut wrong_tx = good;
        wrong_tx.tx_root[0] ^= 1;
        let mismatched = mine_block_lpn_cpu(&wrong_tx, 100, &job, &fx.ptq, &fx.iw.w, &fx.wtree, mode).block;
        assert!(matches!(pool.submit_idle_audit_block_lpn(&sign_fixture(mismatched.template.coinbase, lpn_submission(&TEST_CHAIN, 0, &mismatched, &[])), &mismatched, &fx.dims, mode, &fx.wtree.record), Err(PoolError::InvalidBlock { .. })));
        assert_eq!(pool.chain.tip_height, None);
        assert_eq!(pool.balance(&miner), 50);
        assert!(pool.conservation_holds());
    }

    #[test]
    fn bounty_pool_selection_settlement_slashing_expiry_and_conservation() {
        let fx = LpnTestFixture::new(b"bounty-pool-test");
        let seeds = SeedSource::FixedForBenchmark(b"bounty-pool-test");

        let asert = AsertParams::new(1_000, 4_000, 1, u64::MAX);
        let chain = ChainState::new(u64::MAX / 2, 0, asert);
        let mut pool = BountyPool::new(TEST_CHAIN, Vec::new(), chain, 50, 100, 40).with_primary_window(0);

        let client = [0xC1; 32];
        let honest_miner = miner_pk(0xA1);
        let bad_miner = miner_pk(0xBA);
        pool.credit(client, 1_000);
        pool.credit(honest_miner, 200);
        pool.credit(bad_miner, 200);
        pool.deposit_bond(honest_miner, 150).unwrap();
        pool.deposit_bond(bad_miner, 150).unwrap();
        assert!(pool.conservation_holds());

        // Post three jobs: low tip/MAC, high tip/MAC, and an expiring job at height 1.
        let (x, msgs, corrs, p_dig, lpn_job) = fx.make_job(&seeds, 0);
        let base_fee = pool.base_fee;
        let j_low = pool.post_job(client, fx.kind(), 100, 10, p_dig).unwrap();
        let j_high = pool.post_job(client, fx.kind(), 250, 10, p_dig).unwrap();
        let j_exp = pool.post_job(client, fx.kind(), 50, 1, p_dig).unwrap();
        assert_eq!(pool.select_best_job().unwrap().job_id, j_high);
        assert!(j_low != j_high && j_exp != j_high);

        // Adversarial case 1: valid 1-pass block with forged Y (+1 in entry 0) -> rejected before decryption and slashed.
        let bad_tmpl = pool.template_for_job(j_high, bad_miner).unwrap();
        let bad_mined = mine_block_lpn_cpu_one_pass(
            &bad_tmpl,
            1_000,
            &lpn_job,
            &fx.ptq,
            &fx.iw.w,
            &fx.wtree,
            DigestMode::TurboShake256,
        )
        .expect("1-pass mine should find a winning tile at easy test target");
        let settle_key_bad = LpnSettleKey::generate(&fx.hint, &seeds);
        let mut forged_y = bad_mined.y_denoised.clone();
        forged_y[0] = add31(forged_y[0], 1);
        let err = pool.submit_and_settle_lpn(
            j_high,
            &sign_fixture(bad_mined.block.template.coinbase, lpn_submission(&TEST_CHAIN, j_high, &bad_mined.block, &forged_y)), &bad_mined.block,
            &settle_key_bad,
            [&msgs[0], &msgs[1], &msgs[2]],
            forged_y,
        );
        assert!(matches!(err, Err(PoolError::SettlementRejected { slashed: 40, .. })));
        assert_eq!(pool.bond(&bad_miner), 110);
        assert_eq!(pool.slashed_total(), 40);
        assert_eq!(pool.job(j_high).unwrap().status, JobStatus::Open, "escrow must not pay out on forged Y");
        assert!(settle_key_bad.is_retired(), "rejected settle key must retire");
        assert!(pool.conservation_holds());

        // Adversarial case 2: tampered winning tile -> rejected and slashed before settlement runs.
        let mut bad_block = bad_mined.block.clone();
        bad_block.proof.m_sub[0] = add31(bad_block.proof.m_sub[0], 1);
        let settle_key_ok = LpnSettleKey::generate(&fx.hint, &seeds);
        let err2 = pool.submit_and_settle_lpn(
            j_high,
            &sign_fixture(bad_block.template.coinbase, lpn_submission(&TEST_CHAIN, j_high, &bad_block, &bad_mined.y_denoised)), &bad_block,
            &settle_key_ok,
            [&msgs[0], &msgs[1], &msgs[2]],
            bad_mined.y_denoised.clone(),
        );
        assert!(matches!(err2, Err(PoolError::InvalidBlock { slashed: 40 })));
        assert_eq!(pool.bond(&bad_miner), 70);
        assert_eq!(pool.slashed_total(), 80);
        assert!(pool.conservation_holds());

        // Honest miner mines 1-pass (eta = 0) and settles j_high: base_fee burned, tip + subsidy paid, exact output.
        let hon_tmpl = pool.template_for_job(j_high, honest_miner).unwrap();
        let hon_mined = mine_block_lpn_cpu_one_pass(
            &hon_tmpl,
            1_000,
            &lpn_job,
            &fx.ptq,
            &fx.iw.w,
            &fx.wtree,
            DigestMode::TurboShake256,
        )
        .expect("honest 1-pass mine must win");
        let (receipt, settled) = pool
            .submit_and_settle_lpn(
                j_high,
                &sign_fixture(hon_mined.block.template.coinbase, lpn_submission(&TEST_CHAIN, j_high, &hon_mined.block, &hon_mined.y_denoised)), &hon_mined.block,
                &settle_key_ok,
                [&msgs[0], &msgs[1], &msgs[2]],
                hon_mined.y_denoised,
            )
            .unwrap();
        let expected_tip = 250 - base_fee;
        assert_eq!(receipt.base_fee_burned, base_fee);
        assert_eq!(receipt.tip_paid, expected_tip);
        assert_eq!(receipt.bounty_paid, expected_tip);
        assert_eq!(receipt.block_subsidy_paid, 50);
        assert_eq!(pool.burned_base_fees_total(), base_fee);
        assert_eq!(pool.total_burned(), 80 + base_fee);
        assert_eq!(pool.balance(&honest_miner), 50 + expected_tip + 50);
        assert!(pool.conservation_holds());

        // Unmask and verify exact integer output X * W.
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

        // Expire j_exp at height 1 and confirm full refund + exact conservation.
        assert_eq!(pool.expire_jobs(), 1);
        assert_eq!(pool.job(j_exp).unwrap().status, JobStatus::Expired);
        assert_eq!(pool.balance(&client), 1_000 - 100 - 250);
        assert!(pool.conservation_holds());
    }

    #[test]
    fn real_user_job_strictly_dominates_wash_mining_and_idle_fallback() {
        let fx = LpnTestFixture::new(b"bounty-ev-dominance");
        let seeds = SeedSource::FixedForBenchmark(b"bounty-ev-dominance");
        let asert = AsertParams::new(1_000, 4_000, 1, u64::MAX);

        // Configure block_subsidy = 100, base_fee = 60 (> subsidy / 2 = 50), idle_weight = 1 / 2.
        let base_chain = ChainState::new(u64::MAX / 2, 0, asert);
        let mut pool = BountyPool::new(TEST_CHAIN, vec![miner_pk(0xA2)], base_chain, 100, 100, 40)
            .with_fee_config(60, 1, 10_000, 4)
            .with_idle_weight(1, 2);

        // Exact integer expected-value dominance check:
        //   RealUserJob(tip=0): target * 100
        //   RealUserJob(tip=20): target * 120
        //   IdleAuditFallback: (target / 2) * 100 = target * 50
        //   SelfWashJob(base_fee=60): target * (100 - 60) = target * 40
        let ev_real_zero_tip = pool.expected_miner_ev(MiningStrategy::RealUserJob { tip: 0 });
        let ev_real_tipped = pool.expected_miner_ev(MiningStrategy::RealUserJob { tip: 20 });
        let ev_idle = pool.expected_miner_ev(MiningStrategy::IdleAuditFallback);
        let ev_wash = pool.expected_miner_ev(MiningStrategy::SelfWashJob { base_fee: pool.base_fee });
        assert!(ev_real_tipped > ev_real_zero_tip);
        assert!(ev_real_zero_tip > ev_idle, "real user job must strictly dominate idle fallback");
        assert!(ev_real_zero_tip > ev_wash, "real user job must strictly dominate wash mining");
        assert!(ev_idle > ev_wash, "when base_fee > subsidy/2, idle audit fallback strictly dominates wash mining");

        // Live settlement verification: real user job vs idle audit fallback.
        let client = [0xC2; 32];
        let miner = miner_pk(0xA2);
        pool.credit(client, 1_000);
        pool.credit(miner, 500);
        pool.deposit_bond(miner, 200).unwrap();
        let bal_before_real = pool.balance(&miner);

        let (_, msgs, _, p_dig, lpn_job) = fx.make_job(&seeds, 1);
        let jid = pool.post_job_with_fee(client, fx.kind(), 60, 20, 10, p_dig).unwrap();
        let tmpl = pool.template_for_job(jid, miner).unwrap();
        let mined = mine_block_lpn_cpu_one_pass(
            &tmpl,
            1_000,
            &lpn_job,
            &fx.ptq,
            &fx.iw.w,
            &fx.wtree,
            DigestMode::TurboShake256,
        )
        .expect("real user job 1-pass mine must win");
        let sk = LpnSettleKey::generate(&fx.hint, &seeds);
        let (rec_real, _) = pool
            .submit_and_settle_lpn(jid, &sign_fixture(mined.block.template.coinbase, lpn_submission(&TEST_CHAIN, jid, &mined.block, &mined.y_denoised)), &mined.block, &sk, [&msgs[0], &msgs[1], &msgs[2]], mined.y_denoised)
            .unwrap();
        assert_eq!(rec_real.base_fee_burned, 60);
        assert_eq!(rec_real.tip_paid, 20);
        assert_eq!(pool.balance(&miner) - bal_before_real, 120); // tip (20) + subsidy (100)
        assert!(pool.conservation_holds());

        // Idle audit fallback: a block mined at the normal (too easy) required_target is REJECTED and slashed.
        let normal_target = pool.chain.required_target();
        let idle_target = pool.idle_required_target();
        assert_eq!(idle_target, (normal_target / 2).max(1));
        pool.configure_idle_audit(fx.wtree.record.clone(), fx.dims, DigestMode::TurboShake256, lpn_job.root());
        let bad_idle_tmpl = BlockTemplate {
            prev_hash: pool.chain.tip_hash,
            height: pool.chain.next_height(),
            target: normal_target,
            coinbase: miner,
            tx_root: [0x99; 32],
        };
        let bad_idle_mined = mine_block_lpn_cpu(
            &bad_idle_tmpl,
            2_000,
            &lpn_job,
            &fx.ptq,
            &fx.iw.w,
            &fx.wtree,
            DigestMode::TurboShake256,
        );
        let err_idle = pool.submit_idle_audit_block_lpn(
            &sign_fixture(bad_idle_mined.block.template.coinbase, lpn_submission(&TEST_CHAIN, 0, &bad_idle_mined.block, &[])), &bad_idle_mined.block,
            &fx.dims,
            DigestMode::TurboShake256,
            &fx.wtree.record,
        );
        assert!(matches!(err_idle, Err(PoolError::InvalidBlock { slashed: 40 })));
        assert_eq!(pool.idle_blocks_count, 0);
        assert!(pool.conservation_holds());

        // Valid idle audit block mined at `idle_required_target()` succeeds, pays subsidy only (0 tip, 0 burn),
        // and adjusts base_fee strictly downward.
        let base_fee_before_idle = pool.base_fee;
        let bal_before_idle = pool.balance(&miner);
        let idle_tmpl = pool.template_for_idle_audit(miner).unwrap();
        assert_eq!(idle_tmpl.target, idle_target);
        let idle_mined = mine_block_lpn_cpu(
            &idle_tmpl,
            2_000,
            &lpn_job,
            &fx.ptq,
            &fx.iw.w,
            &fx.wtree,
            DigestMode::TurboShake256,
        );
        let rec_idle = pool
            .submit_idle_audit_block_lpn(&sign_fixture(idle_mined.block.template.coinbase, lpn_submission(&TEST_CHAIN, 0, &idle_mined.block, &[])), &idle_mined.block, &fx.dims, DigestMode::TurboShake256, &fx.wtree.record)
            .unwrap();
        assert_eq!(rec_idle.job_id, 0);
        assert_eq!(rec_idle.base_fee_burned, 0);
        assert_eq!(rec_idle.tip_paid, 0);
        assert_eq!(rec_idle.bounty_paid, 0);
        assert_eq!(rec_idle.block_subsidy_paid, 100);
        assert!(rec_idle.next_base_fee < base_fee_before_idle, "idle block must adjust base_fee downward");
        assert_eq!(pool.idle_blocks_count, 1);
        assert_eq!(pool.balance(&miner) - bal_before_idle, 100);
        assert!(pool.conservation_holds());
    }

    #[test]
    fn wash_mining_strictly_loses_burned_base_fee() {
        let fx = LpnTestFixture::new(b"bounty-wash-loss");
        let seeds = SeedSource::FixedForBenchmark(b"bounty-wash-loss");
        let asert = AsertParams::new(1_000, 4_000, 1, u64::MAX);
        let chain = ChainState::new(u64::MAX / 2, 0, asert);
        let mut pool = BountyPool::new(TEST_CHAIN, vec![miner_pk(0xD1)], chain, 50, 100, 40)
            .with_fee_config(80, 1, 10_000, 2);

        let wash_miner = miner_pk(0xD1);
        pool.credit(wash_miner, 2_000);
        pool.deposit_bond(wash_miner, 200).unwrap();

        let (_, msgs, _, p_dig, lpn_job) = fx.make_job(&seeds, 2);

        // Underpaying base_fee is rejected outright.
        assert_eq!(
            pool.post_job_with_fee(wash_miner, fx.kind(), 79, 500, 20, p_dig),
            Err(PoolError::InsufficientBaseFee { need: 80, have: 79 })
        );
        assert_eq!(
            pool.post_job(wash_miner, fx.kind(), 79, 20, p_dig),
            Err(PoolError::InsufficientBaseFee { need: 80, have: 79 })
        );

        // Post 4 wash jobs (> target_open_jobs = 2) so EIP-1559 base_fee also steps upward on settlement.
        let bal_before_all = pool.balance(&wash_miner);
        let j_self = pool.post_job_with_fee(wash_miner, fx.kind(), 80, 300, 20, p_dig).unwrap();
        let _j2 = pool.post_job_with_fee(wash_miner, fx.kind(), 80, 0, 20, p_dig).unwrap();
        let _j3 = pool.post_job_with_fee(wash_miner, fx.kind(), 80, 0, 20, p_dig).unwrap();
        let _j4 = pool.post_job_with_fee(wash_miner, fx.kind(), 80, 0, 20, p_dig).unwrap();
        // Escrow holds 380 + 80 + 80 + 80 = 620.
        assert_eq!(pool.escrowed_total(), 620);

        let tmpl = pool.template_for_job(j_self, wash_miner).unwrap();
        let mined = mine_block_lpn_cpu_one_pass(
            &tmpl,
            1_000,
            &lpn_job,
            &fx.ptq,
            &fx.iw.w,
            &fx.wtree,
            DigestMode::TurboShake256,
        )
        .expect("wash job 1-pass mine must win");
        let sk = LpnSettleKey::generate(&fx.hint, &seeds);
        let (rec, _) = pool
            .submit_and_settle_lpn(j_self, &sign_fixture(mined.block.template.coinbase, lpn_submission(&TEST_CHAIN, j_self, &mined.block, &mined.y_denoised)), &mined.block, &sk, [&msgs[0], &msgs[1], &msgs[2]], mined.y_denoised)
            .unwrap();

        // Wash miner's own tip (300) round-tripped, but base_fee (80) was permanently burned!
        // With block_subsidy = 50 and base_fee = 80, net balance + remaining escrow drops strictly by (80 - 50) = 30.
        assert_eq!(rec.base_fee_burned, 80);
        assert_eq!(rec.tip_paid, 300);
        assert_eq!(pool.burned_base_fees_total(), 80);
        assert_eq!(pool.total_burned(), 80);
        let net_wealth_after = pool.balance(&wash_miner) + pool.escrowed_total();
        assert_eq!(net_wealth_after, bal_before_all + 50 - 80);
        assert!(net_wealth_after < bal_before_all, "wash miner must strictly lose when base_fee > block_subsidy");
        // Excess open demand (4 > target 2) pushes base_fee strictly up (up to +12.5%: 80 -> 90).
        assert!(rec.next_base_fee > 80 && rec.next_base_fee <= 90, "expected EIP-1559 increase: got {}", rec.next_base_fee);
        assert!(pool.expected_miner_ev(MiningStrategy::SelfWashJob { base_fee: 80 }) < 0);
        assert!(pool.conservation_holds());
    }

    #[test]
    fn hrw_assigns_disjoint_jobs_across_miners_with_failover() {
        let fx = LpnTestFixture::new(b"bounty-hrw-failover");
        let seeds = SeedSource::FixedForBenchmark(b"bounty-hrw-failover");
        let asert = AsertParams::new(1_000, 4_000, 1, u64::MAX);
        let chain = ChainState::new(u64::MAX / 2, 0, asert);
        let mut miners = [0x11, 0x22, 0x33, 0x44].map(miner_pk);
        miners.sort();
        let mut pool = BountyPool::new(TEST_CHAIN, miners.to_vec(), chain, 50, 100, 40)
            .with_primary_window(3)
            .with_fee_config(10, 1, 10_000, 4);

        let client = [0xC3; 32];
        pool.credit(client, 100_000);
        for &m in &miners {
            pool.credit(m, 500);
            pool.deposit_bond(m, 150).unwrap();
        }
        assert_eq!(pool.active_bonded_miners(), miners.to_vec());

        // Verify deterministic descending score ranking and disjoint primary sharding across 24 posted jobs.
        let beacon = pool.epoch_beacon();
        let mut seen_primaries = BTreeSet::new();
        let mut jobs_by_primary: HashMap<Digest, Vec<u64>> = HashMap::new();
        for i in 0..24u64 {
            let pdig = [i as u8; 32];
            let jid = pool.post_job_with_fee(client, fx.kind(), 10, 100 + i, 50, pdig).unwrap();
            let job = pool.job(jid).unwrap();
            assert_eq!(job.epoch_beacon, beacon);
            let ranked = hrw_rank_miners(&job.epoch_beacon, jid, &miners);
            assert_eq!(ranked.len(), 4);
            for w in ranked.windows(2) {
                let s0 = hrw_score(&job.epoch_beacon, jid, &w[0]);
                let s1 = hrw_score(&job.epoch_beacon, jid, &w[1]);
                assert!(s0 > s1 || (s0 == s1 && w[0] < w[1]));
            }
            let p1 = ranked[0];
            seen_primaries.insert(p1);
            jobs_by_primary.entry(p1).or_default().push(jid);
        }
        // All 4 miners receive distinct primary jobs; no two miners share the same selected primary job.
        assert_eq!(seen_primaries.len(), 4, "HRW should shard 24 jobs across all 4 bonded miners");
        let selected: Vec<u64> = miners.iter().map(|m| pool.select_job_for_miner(m).unwrap().job_id).collect();
        let unique_selected: BTreeSet<u64> = selected.iter().copied().collect();
        assert_eq!(unique_selected.len(), 4, "each miner must select a disjoint primary job");

        // Now test strict primary-window enforcement and automatic failover on a fresh isolated pool.
        let chain2 = ChainState::new(u64::MAX / 2, 0, asert);
        let mut pool2 = BountyPool::new(TEST_CHAIN, miners.to_vec(), chain2, 50, 100, 40)
            .with_primary_window(2)
            .with_fee_config(10, 1, 10_000, 4);
        pool2.credit(client, 10_000);
        for &m in &miners {
            pool2.credit(m, 500);
            pool2.deposit_bond(m, 150).unwrap();
        }
        let (_, msgs, _, p_dig, lpn_job) = fx.make_job(&seeds, 3);
        let jid = pool2.post_job_with_fee(client, fx.kind(), 10, 200, 20, p_dig).unwrap();
        let job = pool2.job(jid).unwrap().clone();
        let ranked = hrw_rank_miners(&job.epoch_beacon, jid, &miners);
        let primary = ranked[0];
        let backup = ranked[1];

        let late = miner_pk(0xBA);
        pool2.credit(late, 500);
        pool2.deposit_bond(late, 150).unwrap();
        assert_eq!(pool2.primary_miner_for_job(&job), Some(primary));
        assert!(pool2.select_job_for_miner(&late).is_none());

        // At height 0 (inside primary window [0, 2)): primary sees job, backup sees None.
        assert_eq!(pool2.select_job_for_miner(&primary).map(|j| j.job_id), Some(jid));
        assert!(pool2.select_job_for_miner(&backup).is_none());

        // Backup attempting to submit inside primary window is rejected cleanly without slashing.
        let b_tmpl = pool2.template_for_job(jid, backup).unwrap();
        let b_mined = mine_block_lpn_cpu_one_pass(
            &b_tmpl,
            1_000,
            &lpn_job,
            &fx.ptq,
            &fx.iw.w,
            &fx.wtree,
            DigestMode::TurboShake256,
        )
        .expect("backup 1-pass mine must win");
        let sk_b = LpnSettleKey::generate(&fx.hint, &seeds);
        let err = pool2.submit_and_settle_lpn(
            jid,
            &sign_fixture(b_mined.block.template.coinbase, lpn_submission(&TEST_CHAIN, jid, &b_mined.block, &b_mined.y_denoised)), &b_mined.block,
            &sk_b,
            [&msgs[0], &msgs[1], &msgs[2]],
            b_mined.y_denoised,
        );
        assert_eq!(
            err.err(),
            Some(PoolError::NotPrimaryMinerInWindow { job_id: jid, primary, got: backup, failover_height: 2 })
        );
        assert_eq!(pool2.bond(&backup), 150, "primary-window rejection must not slash backup miner");

        // Advance chain 1 block (height -> 1, still < failover_height 2): primary stays locked to job.epoch_beacon!
        pool2.configure_idle_audit(fx.wtree.record.clone(), fx.dims, DigestMode::TurboShake256, lpn_job.root());
        let idle0 = pool2.template_for_idle_audit(primary).unwrap();
        let m_idle0 = mine_block_lpn_cpu(&idle0, 1_000, &lpn_job, &fx.ptq, &fx.iw.w, &fx.wtree, DigestMode::TurboShake256);
        pool2.submit_idle_audit_block_lpn(&sign_fixture(m_idle0.block.template.coinbase, lpn_submission(&TEST_CHAIN, 0, &m_idle0.block, &[])), &m_idle0.block, &fx.dims, DigestMode::TurboShake256, &fx.wtree.record).unwrap();
        assert_eq!(pool2.chain.next_height(), 1);
        assert_eq!(pool2.select_job_for_miner(&primary).map(|j| j.job_id), Some(jid));
        assert!(pool2.select_job_for_miner(&backup).is_none(), "primary assignment must remain stable across window");

        // Advance chain 1 more block (height -> 2 == failover_height): failover opens job to backup at 1.0x target, 100% tip!
        let idle1 = pool2.template_for_idle_audit(primary).unwrap();
        let m_idle1 = mine_block_lpn_cpu(&idle1, 2_000, &lpn_job, &fx.ptq, &fx.iw.w, &fx.wtree, DigestMode::TurboShake256);
        pool2.submit_idle_audit_block_lpn(&sign_fixture(m_idle1.block.template.coinbase, lpn_submission(&TEST_CHAIN, 0, &m_idle1.block, &[])), &m_idle1.block, &fx.dims, DigestMode::TurboShake256, &fx.wtree.record).unwrap();
        assert_eq!(pool2.chain.next_height(), 2);
        assert_eq!(pool2.select_job_for_miner(&backup).map(|j| j.job_id), Some(jid));

        let b_tmpl2 = pool2.template_for_job(jid, backup).unwrap();
        assert_eq!(b_tmpl2.target, pool2.chain.required_target(), "failover uses 1.0x target");
        let b_mined2 = mine_block_lpn_cpu_one_pass(
            &b_tmpl2,
            3_000,
            &lpn_job,
            &fx.ptq,
            &fx.iw.w,
            &fx.wtree,
            DigestMode::TurboShake256,
        )
        .expect("backup failover 1-pass mine must win");
        let (rec, _) = pool2
            .submit_and_settle_lpn(
                jid,
                &sign_fixture(b_mined2.block.template.coinbase, lpn_submission(&TEST_CHAIN, jid, &b_mined2.block, &b_mined2.y_denoised)), &b_mined2.block,
                &sk_b,
                [&msgs[0], &msgs[1], &msgs[2]],
                b_mined2.y_denoised,
            )
            .unwrap();
        assert_eq!(rec.miner, backup);
        assert_eq!(rec.tip_paid, 200, "failover backup receives 100% of tip");
        assert_eq!(rec.base_fee_burned, 10);
        assert!(pool2.conservation_holds());
    }

    #[test]
    fn rejects_nonzero_eta_on_bounty_job_and_binds_miner_sigma() {
        let fx = LpnTestFixture::new(b"bounty-eta-sigma");
        let seeds = SeedSource::FixedForBenchmark(b"bounty-eta-sigma");
        let asert = AsertParams::new(1_000, 4_000, 1, u64::MAX);
        let chain = ChainState::new(u64::MAX / 2, 0, asert);
        let mut pool = BountyPool::new(TEST_CHAIN, Vec::new(), chain, 50, 100, 40).with_primary_window(0);

        let client = [0xC4; 32];
        let miner_a = miner_pk(0xA4);
        let miner_b = miner_pk(0xB4);
        pool.credit(client, 1_000);
        pool.credit(miner_a, 500);
        pool.credit(miner_b, 500);
        pool.deposit_bond(miner_a, 150).unwrap();
        pool.deposit_bond(miner_b, 150).unwrap();

        let (_, msgs, _, p_dig, lpn_job) = fx.make_job(&seeds, 4);
        let jid = pool.post_job(client, fx.kind(), 125, 10, p_dig).unwrap();

        // Templates bind (prev_hash, height, target, job_id, payload_digest, miner_pk).
        let tmpl_a = pool.template_for_job(jid, miner_a).unwrap();
        let tmpl_b = pool.template_for_job(jid, miner_b).unwrap();
        let expected_a = derive_job_miner_sigma(
            &pool.chain.tip_hash,
            pool.chain.next_height(),
            pool.chain.required_target(),
            jid,
            &p_dig,
            &miner_a,
        );
        assert_eq!(tmpl_a.tx_root, expected_a);
        assert_ne!(tmpl_a.tx_root, tmpl_b.tx_root, "distinct miner_pk must derive distinct job-miner sigma");
        assert_ne!(tmpl_a.sigma(), tmpl_b.sigma());

        // Multi-nonce mining starts at eta = 1 -> rejected with NonZeroEtaOnBountyJob.
        let multi = mine_block_lpn_cpu(&tmpl_a, 1_000, &lpn_job, &fx.ptq, &fx.iw.w, &fx.wtree, DigestMode::TurboShake256);
        assert!(multi.block.eta >= 1);
        let sk = LpnSettleKey::generate(&fx.hint, &seeds);
        let err_eta = pool.submit_and_settle_lpn(
            jid,
            &sign_fixture(multi.block.template.coinbase, lpn_submission(&TEST_CHAIN, jid, &multi.block, &multi.y_denoised)), &multi.block,
            &sk,
            [&msgs[0], &msgs[1], &msgs[2]],
            multi.y_denoised,
        );
        assert_eq!(err_eta.err(), Some(PoolError::NonZeroEtaOnBountyJob { got: multi.block.eta }));

        // Valid 1-pass (eta = 0) block mined by miner_a cannot be stolen by miner_b:
        // 1) swapping coinbase alone fails TxRootMismatch (miner_pk is bound inside derive_job_miner_sigma);
        // 2) rewriting tx_root to miner_b's sigma while keeping miner_a's proof fails InvalidBlock and slashes miner_b.
        let one_pass = mine_block_lpn_cpu_one_pass(
            &tmpl_a,
            1_000,
            &lpn_job,
            &fx.ptq,
            &fx.iw.w,
            &fx.wtree,
            DigestMode::TurboShake256,
        )
        .expect("1-pass mine at easy target must win");
        assert_eq!(one_pass.block.eta, 0);

        let mut stolen_coinbase = one_pass.block.clone();
        stolen_coinbase.template.coinbase = miner_b;
        let err_steal = pool.submit_and_settle_lpn(
            jid,
            &sign_fixture(stolen_coinbase.template.coinbase, lpn_submission(&TEST_CHAIN, jid, &stolen_coinbase, &one_pass.y_denoised)), &stolen_coinbase,
            &sk,
            [&msgs[0], &msgs[1], &msgs[2]],
            one_pass.y_denoised.clone(),
        );
        assert_eq!(err_steal.err(), Some(PoolError::TxRootMismatch));

        let mut stolen_retagged = one_pass.block.clone();
        stolen_retagged.template = tmpl_b;
        let err_retag = pool.submit_and_settle_lpn(
            jid,
            &sign_fixture(stolen_retagged.template.coinbase, lpn_submission(&TEST_CHAIN, jid, &stolen_retagged, &one_pass.y_denoised)), &stolen_retagged,
            &sk,
            [&msgs[0], &msgs[1], &msgs[2]],
            one_pass.y_denoised.clone(),
        );
        assert_eq!(err_retag.err(), Some(PoolError::InvalidBlock { slashed: 40 }));
        assert_eq!(pool.bond(&miner_b), 110);

        // Original miner_a 1-pass (eta = 0) block settles cleanly.
        let (rec, _) = pool
            .submit_and_settle_lpn(
                jid,
                &sign_fixture(one_pass.block.template.coinbase, lpn_submission(&TEST_CHAIN, jid, &one_pass.block, &one_pass.y_denoised)), &one_pass.block,
                &sk,
                [&msgs[0], &msgs[1], &msgs[2]],
                one_pass.y_denoised,
            )
            .unwrap();
        assert_eq!(rec.miner, miner_a);
        assert_eq!(rec.base_fee_burned, DEFAULT_BASE_FEE);
        assert_eq!(rec.tip_paid, 125 - DEFAULT_BASE_FEE);
        assert!(pool.conservation_holds());
    }
}
